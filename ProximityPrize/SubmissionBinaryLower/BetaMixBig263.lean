import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixBig263L2K0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=2):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+28319*H-28311*a+490561*y+1*τ+113245*φ+6927126+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixBig263L2K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=2):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+28319*H-28311*a+490561*y+1*τ+113245*φ+3404929+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have fresh1:=s.fresh1 rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= -8∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have hbpar:=b.par (by omega)
  have hbstand:=b.stand (by omega)
  have hbtip:=b.tip (by omega)
  have hbsecond:=b.second jl
  clear b s
  unfold Jet60.root1 at *
  have bound:a+1≤H:=(pos hard).2
  subst y
  rw[hard]
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ
  have ea:a=τ-5*v-1:=by clear * - hard;omega
  have minA:1≤a:=by clear * - az ha;omega
  have oddA:a%2=1:=by clear * - az;omega
  rw[oddA]
  have charged:2≤a→1 ≤ i := fun hA=>pay hA (by omega) (by omega)
  have ht0:a+1≤t:=by clear * - tt bound;omega
  have hv0:H=2*t-a-1:=by clear * - tt;omega
  subst H
  clear * - ea minA oddA dv hi charged ht0 hn mn pl hbpar hbstand hbtip hbsecond sz
  have large:32≤τ:=by clear * - hi dv;omega
  have jp:2∣v:=by clear * - dv oddA ea;omega
  have weak:1≤t-a+2*φ:=by
   by_cases eq:t-a=1
   ·clear * - hbpar eq ea pl;omega
   clear * - ht0 oddA sz eq pl;omega
  have fee:2≤v→8*v+1≤t-a∨(t-a+2*φ)*2≥t-a+8*v+1:=by
   intro hv
   by_cases neg:t+(a+1+2*v-2*τ)<0
   ·have pp:=hbpar neg
    have hh:=hbsecond (by omega) (by omega)
    right;clear * - pp ea hh;omega
   left;omega
  have good:1≤m∨15≤t-a+2*φ:=by
   by_cases hv:4≤v
   ·right
    have hh:=fee (by omega)
    clear * - hh hv ht0 pl;omega
   by_cases mid:v=2
   ·by_cases near:t-a≤10
    ·have mm:=hbtip (by omega) (by omega) (by omega)
     omega
    have pp:=hbpar
    have hh:=fee (by omega)
    right;clear * - hh mid near ea pp sz oddA pl;omega
   have lo:v≤0:=by omega
   by_cases late:3≤t+(a+1+2*v-2*τ)
   ·have mm:=hbstand (by omega) (by omega) late
    omega
   have mm:=hbtip (by omega) (by omega) (by omega)
   omega
  have tiny:a=1→18≤t-a+2*φ:=by
   intro eq
   have hv:6≤v:=by clear * - ea eq large;omega
   have hh:=fee (by omega)
   clear * - hh hv ht0 pl;omega
  clear * - good tiny charged weak ht0 large minA hn mn
  omega
 clear s
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixBig263L2K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=2):
 864759*(a%2)+(if 1≤a then 114671 else 0)≤499999*(8*a+20*ρ-8*τ)+28319*H-28311*a+490561*y+1*τ+113245*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 have fresh:=s.fresh rfl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have hbpar:=b.par (by omega)
  have hbstand:=b.stand (by omega)
  have hbtip:=b.tip (by omega)
  have hbsecond:=b.second jl
  clear b s
  unfold Jet60.root1 at *
  have bound:a+1≤H:=(pos hard).1 gt
  subst y
  rw[hard]
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ
  have ea:a=τ-5*v:=by clear * - hard;omega
  subst a
  clear d pol pos hard
  grind -ring (liaSteps:=4800) (splits:=34)
 clear s
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixBig263L2K3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=2):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+28319*H-28311*a+490561*y+1*τ+113245*φ-3588514+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixBig263L2K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:32∣τ) (jl:l=2):
 864759*(a%2)≤499999*(8*a+20*ρ-8*τ)+28319*H-28311*a+490561*y+1*τ+113245*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have pl:=f.r jl
 have boost:=s.boost rfl
 clear s f
 have weak : -1≤φ:=by clear * - pl;omega
 by_cases small:8*a+20*ρ-8*τ=0
 ·have ge:a≤H+3*y:=by clear * - pol mh yl small;omega
  have odd:a%2=0:=by
   by_cases hpos:0<τ
   ·have y0:=yu hpos
    clear * - y0 az small
    omega
   clear * - hpos do0 small ht
   omega
  rw[small,odd]
  by_cases yes:0<y
  ·clear * - yes ge yl yh yu ht ha mh hn mn weak
   omega
  have y0:y=0:=by omega
  subst y
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - small;omega
  subst ρ
  have ea:a=τ-5*v:=by clear * - small;omega
  have hH:H=2*t-a:=by clear * - tt;omega
  subst H
  clear * - ea ge ha odd ht hn mn dv pl weak sz
  subst a
  by_cases zero:τ=0
  ·omega
  omega
 have big:4≤8*a+20*ρ-8*τ:=by clear * - small d;omega
 have ge:a≤8*a+20*ρ-8*τ+H+3:=by clear * - pol mh yh big;omega
 clear * - big ge ht mh yl ha hn mn weak
 omega
theorem certmixBig263 {h:ℤ} {l:ℕ} (level:32∣h) (jl:l=2):
 Check ⟨499999,28319,-28311,490561,1,0,113245⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 have dw:=level.trans dv
 have cap:=row.kind
 interval_cases k
 ·have v0:=mixBig263L2K0 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixBig263L2K1 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixBig263L2K2 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixBig263L2K3 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixBig263L2K4 row dw jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
theorem paymixBig263 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:32∣h) (jl:l=2):
 Rate.paid tall 3999554 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certmixBig263 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
