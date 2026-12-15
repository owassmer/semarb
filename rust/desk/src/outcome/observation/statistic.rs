//! Order statistics on the recorded part of a fixing and the remaining
//! conditional path. Only a model in K: future observations share a random
//! level in the conditional-mean approximation. Realized observations retain
//! their own ranks and weights. A completed trimmed window uses rational sums.
use super::{f, fu, q_f64, Law, Path, Refusal};
use crate::outcome::upstream::Lognormal;
use exact::num::{Cmp, PosMag, PosQ, Sign, Q};

#[derive(Clone, Default)]
pub(super) struct Statistic {
    tail: u64,
    running_maximum: Option<bool>,
    known: Vec<Q>,
}

impl Statistic {
    pub(super) fn at(path:&Path, law:&Law, at_ms:i64, tail:u64, running_maximum:Option<bool>)->Result<Self,Refusal> {
        if tail >= law.n_window-tail.min(law.n_window) {
            return Err("trimming removes the whole fixing");
        }
        let (start,end)=law.program.window_bounds();
        let mut known=Vec::new();
        if tail>0 && start<=at_ms {
            known.extend(path.values.range(start..=end.min(at_ms)).map(|(_,p)|p.value.clone()));
            known.sort_by(|a,b|match a.compare(b){
                Cmp::Equal=>std::cmp::Ordering::Equal,
                Cmp::Less=>std::cmp::Ordering::Less,
                Cmp::Greater=>std::cmp::Ordering::Greater,
            });
        }
        Ok(Self{tail, running_maximum, known})
    }

    pub(super) fn key(&self)->(u64,Option<bool>){ (self.tail,self.running_maximum) }

    pub(super) fn arithmetic(&self)->bool {self.tail==0 && self.running_maximum.is_none()}

    pub(super) fn exact(&self,law:&Law)->Result<Option<Q>,Refusal>{
        if self.running_maximum.is_some() {return Ok(None)}
        if self.tail==0 || law.n_observed<law.n_window {return Ok(law.exact_mean())}
        let trim=usize::try_from(self.tail).map_err(|_|"trim count overflow")?;
        let sum=self.known[trim..self.known.len()-trim].iter().fold(Q::zero(),|s,x|s.add(x));
        let count=PosMag::from_u64(law.n_window-2*self.tail).ok_or("empty trimmed window")?;
        Ok(Some(sum.over(Sign::Pos,&PosQ::whole(count))))
    }

    /// With an unknown common level x the trimmed sum is a continuous
    /// piecewise-affine function. Between adjacent known values its slope
    /// is exactly the number of copies of x that survive trimming.
    fn thresholds(&self, law:&Law, c:f64)->Result<(f64,f64),Refusal>{
        let remaining=law.n_window-law.n_observed;
        if self.tail==0 || self.known.is_empty() {
            let x=(c*f(law.n_window)-law.observed_sum_f64)/f(remaining);
            return Ok((x,x))
        }
        let tail=usize::try_from(self.tail).map_err(|_|"trim count overflow")?;
        let n=usize::try_from(remaining).map_err(|_|"window length overflow")?;
        let end=self.known.len()+n-tail;
        let target=c*fu(end-tail);
        let mut y=self.known.iter().enumerate().filter(|(i,_)|(tail..end).contains(&(i+n)))
            .map(|(_,x)|q_f64(x)).sum::<f64>();
        if y>target {return Ok((0.0,0.0))}
        let mut x=0.0;
        let mut tie=None;
        for i in 0..=self.known.len() {
            if y==target && tie.is_none() {tie=Some(x)}
            let (left,right)=(i.max(tail),(i+n).min(end));
            let slope=if left<right {fu(right-left)} else {0.0};
            let next=match self.known.get(i) {Some(q)=>q_f64(q),None=>f64::INFINITY};
            if slope>0.0 {
                let cross=x+(target-y)/slope;
                if cross<next {
                    return Ok((*tie.get_or_insert(cross),cross))
                }
                y+=slope*(next-x);
            }
            x=next;
        }
        Ok((*tie.get_or_insert(x),x))
    }

    pub(super) fn forecast(&self,law:&Law, market:Option<Lognormal>, c:f64)->Result<(f64,f64),Refusal>{
        if self.arithmetic() && market.is_none() {return Ok(law.band(c))}
        let model=match market {
            Some(m)=>m,
            None=>Lognormal::new((law.reference,law.reference),(law.s2_lo,law.s2_hi))?,
        };
        let (lo,hi)=if law.n_observed==law.n_window {
            let fixed=Self{running_maximum:None,tail:self.tail,known:self.known.clone()};
            let mean=q_f64(&fixed.exact(law)?.ok_or("missing completed terminal window")?);
            (f64::from(mean<c),f64::from(mean<=c))
        }else{
            let (left,right)=self.thresholds(law,c)?;
            (model.cdf(left).0,model.cdf(right).1)
        };
        let Some(up)=self.running_maximum else{return Ok((lo,hi))};
        // Conditional on still being live: a terminal crossing suffices.
        // An excursion of the unfiltered path is necessary. If the current
        // rolling window is already in progress it can carry a prior excursion.
        let elapsed=super::fi(law.program.last_second_ms()-law.reference_ms)/1000.0;
        let hit=if law.exposure_seconds>0.0 && law.n_observed==0 {
            model.passage_ceiling(c,up,(elapsed/law.exposure_seconds).max(1.0))
        } else {1.0};
        Ok(if up {((1.0-hit).min(lo),hi)} else {(lo,hit.max(hi))})
    }
}
