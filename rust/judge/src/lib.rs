//! The System One prefill client and the local answer memo.

use std::env;
use std::error::Error;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use reading::prefill::{
    ComparisonQuestion, Order, PairAnswer, PairQuestion, Reply, COMPARISON, NAME,
};
use serde_json::{json, Value};

const BASETEN: &str = "https://inference.baseten.co/v1/systemone";
const VERSION_HEADER: &str = "x-baseten-model-version-id";

type Fallible<T> = Result<T, Box<dyn Error>>;

struct Memo {
    directory: PathBuf,
}

impl Memo {
    fn path(&self, request: [u8; 32]) -> PathBuf {
        self.directory
            .join(format!("{}.json", reading::safetensors::hex(&request)))
    }

    fn read(&self, request: [u8; 32]) -> Fallible<Option<Reply>> {
        match fs::read(self.path(request)) {
            Ok(bytes) => {
                let entry: Value = serde_json::from_slice(&bytes)?;
                let version = entry["version"]
                    .as_str()
                    .ok_or("the memo omits the deployment version")?;
                if entry["request"] != reading::safetensors::hex(&request) {
                    return Err("the memo entry names a different request".into());
                }
                Ok(Some(Reply {
                    request,
                    version: version.to_owned(),
                    body: entry["body"].clone(),
                }))
            }
            Err(reason) if reason.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(reason) => Err(reason.into()),
        }
    }

    fn file(&self, reply: &Reply) -> Fallible<()> {
        let mut pending = tempfile::NamedTempFile::new_in(&self.directory)?;
        let entry = json!({
            "request": reading::safetensors::hex(&reply.request),
            "version": reply.version,
            "body": reply.body
        });
        serde_json::to_writer(&mut pending, &entry)?;
        pending.flush()?;
        match pending.persist_noclobber(self.path(reply.request)) {
            Ok(_) => Ok(()),
            Err(error) if error.error.kind() == io::ErrorKind::AlreadyExists => {
                let Some(held) = self.read(reply.request)? else {
                    return Err("the other memo writer's entry disappeared".into());
                };
                if held.version == reply.version && held.body == reply.body {
                    return Ok(());
                }
                Err("the same request and version gave different answers".into())
            }
            Err(error) => Err(error.error.into()),
        }
    }
}

struct Endpoint {
    agent: ureq::Agent,
    authorization: String,
}

impl Endpoint {
    fn baseten() -> Fallible<Endpoint> {
        let key = env::var("BASETEN_API_KEY")?;
        if key.is_empty() {
            return Err("BASETEN_API_KEY holds no key".into());
        }
        let config = ureq::Agent::config_builder()
            .max_redirects(0)
            .http_status_as_error(false)
            .build();
        Ok(Endpoint {
            agent: config.into(),
            authorization: format!("Bearer {key}"),
        })
    }

    fn ask(&self, request: &Value, digest: [u8; 32], name: &str) -> Fallible<Reply> {
        let wire = request.to_string();
        let mut response = self
            .agent
            .post(BASETEN)
            .header("Authorization", &self.authorization)
            .header("Content-Type", "application/json")
            .header("Accept", "application/json")
            .send(wire.as_bytes())?;
        let status = response.status();
        if !status.is_success() {
            let reply_after = response.headers().get("retry-after");
            return Err(format!("the model replied {status}, Retry-After {reply_after:?}").into());
        }
        let version = response
            .headers()
            .get(VERSION_HEADER)
            .ok_or("the reply does not state a deployment version")?
            .to_str()?
            .to_owned();
        let body: Value = serde_json::from_reader(response.body_mut().as_reader())?;
        // The memo holds typed probabilities and the model that computed them. Billing,
        // request tracing and the endpoint's chosen label do not change this answer.
        let answer = &body["answers"][name];
        Ok(Reply {
            request: digest,
            version,
            body: json!({
                "model": body["model"],
                "answers": { (name): {"type": answer["type"], "probabilities": answer["probabilities"]} }
            }),
        })
    }
}

fn ordered(question: &PairQuestion, memo: &Memo, order: Order) -> Fallible<Reply> {
    if let Some(reply) = memo.read(question.digest(order))? {
        question.read(order, &reply)?;
        return Ok(reply);
    }
    let reply = Endpoint::baseten()?.ask(question.request(order), question.digest(order), NAME)?;
    question.read(order, &reply)?;
    memo.file(&reply)?;
    Ok(reply)
}

/// Answer a dependency emitted by the compiler. Fabricating free-form prompts is outside
/// this interface: the typed request already carries its source versions and partition.
pub fn answer(question: &PairQuestion, directory: &Path) -> Fallible<PairAnswer> {
    fs::create_dir_all(directory)?;
    let memo = Memo {
        directory: directory.to_owned(),
    };
    let ab = ordered(question, &memo, Order::AThenB)?;
    let ba = ordered(question, &memo, Order::BThenA)?;
    Ok(question.answer(&ab, &ba)?)
}

/// Run the offline teacher on a residual comparison emitted by the compiler. No free-form
/// question or model-selected label crosses this boundary.
pub fn comparison<T: Copy>(
    question: &ComparisonQuestion<T>,
    directory: &Path,
) -> Fallible<Vec<(T, f64)>> {
    Ok(question.read(&comparison_reply(question, directory)?)?)
}

/// Keep the request-bound response alongside its entire typed partition so callers
/// can project it through several programs without re-asking or selecting an atom.
pub fn comparison_reply<T: Copy>(
    question: &ComparisonQuestion<T>,
    directory: &Path,
) -> Fallible<Reply> {
    fs::create_dir_all(directory)?;
    let memo = Memo {
        directory: directory.to_owned(),
    };
    if let Some(reply) = memo.read(question.digest())? {
        question.read(&reply)?;
        return Ok(reply);
    }
    let reply = Endpoint::baseten()?.ask(question.request(), question.digest(), COMPARISON)?;
    question.read(&reply)?;
    memo.file(&reply)?;
    Ok(reply)
}
