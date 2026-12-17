"""Secret Manager's venue keys into /run/semarb/secrets.json, the file capture's launcher binds.

/run is a tmpfs, so the file is gone after every boot: semarb-secrets.service runs this before
capture starts. It holds the key names only; the values stay in Secret Manager.
"""
import base64, json, os, urllib.request

MD = "http://metadata.google.internal/computeMetadata/v1"
H = {"Metadata-Flavor": "Google"}
SECRETS = (
    "KALSHI_API_KEY_ID",
    "KALSHI_PRIVATE_KEY",
    "PMUS_API_KEY_ID",
    "PMUS_SECRET_KEY",
    "COINBASE_API_NAME",
    "COINBASE_PRIVATE_KEY",
    "KALSHI_DEMO_API_KEY_ID",
    "KALSHI_DEMO_PRIVATE_KEY",
)

def get(url, headers):
    return urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=20).read()

tok = json.loads(get(MD + "/instance/service-accounts/default/token", H))["access_token"]
proj = get(MD + "/project/project-id", H).decode().strip()

out = {}
for name in SECRETS:
    r = json.loads(
        get(
            f"https://secretmanager.googleapis.com/v1/projects/{proj}/secrets/{name}/versions/latest:access",
            {"Authorization": "Bearer " + tok},
        )
    )
    val = base64.b64decode(r["payload"]["data"]).decode("utf-8")
    if "-----BEGIN " in val and "\\n" in val:
        val = val.replace("\\n", "\n")
    out[name] = val

os.makedirs("/run/semarb", mode=0o700, exist_ok=True)
os.chmod("/run/semarb", 0o700)
tmp = "/run/semarb/secrets.json.tmp"
fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
with os.fdopen(fd, "w") as f:
    json.dump(out, f)
os.replace(tmp, "/run/semarb/secrets.json")
os.chmod("/run/semarb/secrets.json", 0o600)
print(f"semarb-fetch-secrets: loaded {len(out)} secrets into /run/semarb/secrets.json (tmpfs)")
