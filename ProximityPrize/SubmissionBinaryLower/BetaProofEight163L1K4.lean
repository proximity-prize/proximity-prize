import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixEight163L1K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 864759*(a%2)≤482515*(8*a+20*ρ-8*τ)+172356*H-32476*a+449832*y-139874*τ+174844*max 0 (τ-8)+86176*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have pl:=f.s jl
 have boost:=s.boost rfl
 clear s f
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases corner:8*a+20*ρ-8*τ=0
 ·have ge:a≤H+3*y:=by clear * - pol mh yl corner;omega
  have odd:a%2=0:=by
   by_cases hpos:0<τ
   ·have y0:=yu hpos
    clear * - y0 az corner
    omega
   clear * - hpos do0 corner ht
   omega
  rw[corner,odd]
  by_cases zero:τ=0
  ·subst τ
   by_cases big:4≤a
   ·clear * - big ge weak yl yh mh hn mn;omega
   have aa:a=0:=by clear * - ha corner big;omega
   have rr:ρ=0:=by clear * - aa corner;omega
   omega
  have big:8≤τ:=by clear * - ht zero dv;omega
  rw[max_eq_right (show 0≤τ-8 by omega)]
  have ey:=yu (by omega)
  subst y
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - corner;omega
  subst ρ
  have ea:a=τ-5*v:=by clear * - corner;omega
  have hH:H=2*t-a:=by clear * - tt;omega
  subst H
  clear * - ea ge ha odd hn mn dv pl big weak
  by_contra bad
  have high:τ≤40:=by clear * - dv bad weak ge ha hn mn;omega
  rcases (show τ= 8∨τ= 16∨τ= 24∨τ= 32∨τ= 40 by clear * - big dv high;omega) with eqτ|eqτ|eqτ|eqτ|eqτ
  ·subst τ
   have cap:a≤8:=by clear * - bad weak ge ha hn mn;omega
   rcases (show v= 0 by clear * - ea cap ha odd;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤6:=by clear * - bad weak ge ha hn mn;omega
   rcases (show v= 2 by clear * - ea cap ha odd;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤4:=by clear * - bad weak ge ha hn mn;omega
   rcases (show v= 4 by clear * - ea cap ha odd;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤2:=by clear * - bad weak ge ha hn mn;omega
   rcases (show v= 6 by clear * - ea cap ha odd;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤0:=by clear * - bad weak ge ha hn mn;omega
   rcases (show v= 8 by clear * - ea cap ha odd;omega) with eqv
   ·subst v;subst a;omega
 by_cases lo:8*a+20*ρ-8*τ= 4
 ·rw[lo]
  by_cases zero:τ=0
  ·subst τ
   omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:8≤τ:=by clear * - dv gt;omega
  have ey:=yu gt
  subst y
  rw[max_eq_right (show 0≤τ-8 by omega)]
  have paypar:a%2=1:=by clear * - az lo;omega
  rw[paypar]
  have cap:a≤H+ 4:=by clear * - pol mh gt lo;omega
  by_contra bad
  have high:τ≤8:=by clear * - dv bad weak cap big mh hn mn;omega
  rcases (show τ= 8 by clear * - big dv high;omega) with eqτ
  ·subst τ
   have hh:H≤1:=by clear * - bad weak cap big mh hn mn;omega
   have aa:a≤4:=by clear * - lo pol hh;omega
   have rr:ρ= 3:=by clear * - ha aa lo;omega
   rcases rr with eqρ<;>omega
 have high: 8≤8*a+20*ρ-8*τ:=by clear * - d lo corner;omega
 have gg:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high yh;omega
 clear * - high gg ht mh weak hn mn dv yl
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
