import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixEight3463L4K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:8∣τ) (jl:l=4):
 864759*(a%2)≤498746*(8*a+20*ρ-8*τ)+10032*H+486638*y-10025*τ+53439*max 0 (τ-8)+40106*φ+3404929+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have fresh1:=s.fresh1 rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have uz:=f.uz (by omega)
 have pl:=f.end0 jl
 have hit:=s.hit rfl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= -8∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have hbpar:=b.par (by omega)
  have hbstand:=b.stand (by omega)
  have hbtip:=b.tip (by omega)
  have hbodd:=b.odd (by omega)
  have hbplus:=b.plus (by omega)
  have hbmore:=b.more (by omega)
  clear b s
  unfold Jet60.root2 Jet60.root1 at *
  have bound:a+1≤H:=(pos hard).2
  subst y
  rw[hard]
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ
  have ea:a=τ-5*v-1:=by clear * - hard;omega
  have minA:1≤a:=by clear * - az ha;omega
  have oddA:a%2=1:=by clear * - az;omega
  rw[oddA]
  have bigτ:8≤τ:=by clear * - dv gt;omega
  rw[max_eq_right (show 0≤τ-8 by omega)]
  have charged:2≤a→1 ≤ i := fun hA=>pay hA (by omega) (by omega)
  have ht0:a+1≤t:=by clear * - tt bound;omega
  have hv0:H=2*t-a-1:=by clear * - tt;omega
  subst H
  clear * - ea minA oddA dv hi charged ht0 hn mn pl hbpar hbstand hbtip hbodd hbplus hbmore sz rz uz
  have weak : -1≤φ:=by clear * - pl;omega
  have big:8≤τ:=by clear * - dv hi;omega
  by_cases neg:v<0
  ·have hiA:τ+9≤a:=by clear * - ea neg oddA dv;omega
   have mm:=hbstand (by omega) (by omega) (by omega)
   clear * - mm hiA charged ht0 weak big
   omega
  by_cases far:40≤τ
  ·clear * - far minA ht0 hn mn charged weak;omega
  rcases (show τ=8∨τ=16∨τ=24∨τ=32 by clear * - big dv far;omega) with eqτ|eqτ|eqτ|eqτ
  ·subst τ
   rcases (show v=0 by clear * - ea neg minA oddA;omega) with eqv
   ·subst v;subst a;omega
  ·subst τ
   rcases (show v=0∨v=2 by clear * - ea neg minA oddA;omega) with eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
  ·subst τ
   rcases (show v=0∨v=2∨v=4 by clear * - ea neg minA oddA;omega) with eqv|eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
   ·subst v;subst a;omega
  ·subst τ
   rcases (show v=0∨v=2∨v=4∨v=6 by clear * - ea neg minA oddA;omega) with eqv|eqv|eqv|eqv
   ·subst v;subst a;omega
   ·subst v;subst a;omega
   ·subst v;subst a;omega
   ·subst v;subst a;omega
 clear s
 grind -ring (liaSteps:=4800) (splits:=34)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
