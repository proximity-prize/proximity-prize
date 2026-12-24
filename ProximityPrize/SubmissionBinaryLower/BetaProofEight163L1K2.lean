import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixEight163L1K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=1):
 864759*(a%2)+(if 1≤a then 114671 else 0)≤482515*(8*a+20*ρ-8*τ)+172356*H-32476*a+449832*y-139874*τ+174844*max 0 (τ-8)+86176*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have pl:=f.s jl
 have fresh:=s.fresh rfl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have hbpar:=b.par (by omega)
  have hbstand:=b.stand (by omega)
  have hbfast:=b.fast jl
  have hbslow:=b.slow jl
  clear b s
  have bound:a+1≤H:=(pos hard).1 gt
  subst y
  rw[hard]
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ
  have ea:a=τ-5*v:=by clear * - hard;omega
  have minA:1≤a:=by clear * - az ha;omega
  have oddA:a%2=1:=by clear * - az;omega
  rw[oddA]
  have bigτ:8≤τ:=by clear * - dv gt;omega
  rw[max_eq_right (show 0≤τ-8 by omega)]
  have charged:1 ≤ i := pay minA (by omega) (by omega)
  rw[ite_eq_left minA]
  have ht0:a+1≤t:=by clear * - tt bound;omega
  have hv0:H=2*t-a-1:=by clear * - tt;omega
  subst H
  clear * - ea minA oddA dv hi charged ht0 hn mn pl hbpar hbstand hbfast hbslow
  have weak : -1≤φ:=by clear * - pl;omega
  by_contra bad
  have high:τ≤40:=by clear * - dv bad weak minA ht0 hn mn charged;omega
  rcases (show τ= 8∨τ= 16∨τ= 24∨τ= 32∨τ= 40 by clear * - hi dv high;omega) with eqτ|eqτ|eqτ|eqτ|eqτ
  ·subst τ
   have cap:a≤10:=by clear * - bad weak minA ht0 hn mn charged;omega
   rcases (show v= 1 by clear * - ea cap minA oddA;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤8:=by clear * - bad weak minA ht0 hn mn charged;omega
   rcases (show v= 3 by clear * - ea cap minA oddA;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   have cap:a≤6:=by clear * - bad weak minA ht0 hn mn charged;omega
   clear * - ea cap minA oddA;omega
  ·subst τ
   have cap:a≤4:=by clear * - bad weak minA ht0 hn mn charged;omega
   clear * - ea cap minA oddA;omega
  ·subst τ
   have cap:a≤2:=by clear * - bad weak minA ht0 hn mn charged;omega
   clear * - ea cap minA oddA;omega
 clear s
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases corner:8*a+20*ρ-8*τ=0
 ·have z0:τ=0:=by clear * - corner hrd ht;omega
  have aa:=(pos corner).2 z0
  have rr:ρ=0:=by clear * - corner z0 aa;omega
  rw[corner]
  omega
 by_cases lo:8*a+20*ρ-8*τ= 4
 ·rw[lo]
  by_cases zero:τ=0
  ·subst τ
   omega
  have gt:0<τ:=by clear * - ht zero;omega
  have big:8≤τ:=by clear * - dv gt;omega
  rw[ite_eq_left gt] at hy
  subst y
  rw[max_eq_right (show 0≤τ-8 by omega)]
  have paypar:a%2=0:=by clear * - az lo;omega
  rw[paypar]
  have cap:a≤H+ 4:=by clear * - pol mh gt lo;omega
  clear * - cap big weak mh hn mn;omega
 have high: 8≤8*a+20*ρ-8*τ:=by clear * - d lo corner;omega
 have gg:a≤8*a+20*ρ-8*τ+H+14:=by clear * - pol mh high;omega
 clear * - high gg ht mh weak hn mn dv hy
 omega
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
