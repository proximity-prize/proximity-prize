import ProximityPrize.SubmissionBinaryLower.BetaSite62
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace
set_option maxRecDepth 8000
set_option maxHeartbeats 6800000
theorem mixSixteen063L0K0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=0):
 864759*(a%2)≤496586*(8*a+20*ρ-8*τ)+27312*H+487197*y-27308*τ+51204*max 0 (τ-16)+91028*φ+6927126+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.a jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen063L0K1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=0):
 864759*(a%2)≤496586*(8*a+20*ρ-8*τ)+27312*H+487197*y-27308*τ+51204*max 0 (τ-16)+91028*φ+3404929+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hy:=s.node (by decide)
 have pay:=s.one rfl;have fresh1:=s.fresh1 rfl
 have f:=s.fl (by omega)
 have pl:=f.a jl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= -8∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inl ⟨rfl,hard⟩)
  have hbA:=b.A jl
  clear b s
  have bound:a+1≤H:=(pos hard).2
  subst y
  rw[hard]
  obtain ⟨v,hv⟩:2∣ρ:=by clear * - hard;omega
  subst ρ
  have ea:a=τ-5*v-1:=by clear * - hard;omega
  subst a
  clear d pol pos hard
  grind -ring (liaSteps:=4800) (splits:=34)
 clear s
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen063L0K2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=0):
 864759*(a%2)+(if 1≤a then 114671 else 0)≤496586*(8*a+20*ρ-8*τ)+27312*H+487197*y-27308*τ+51204*max 0 (τ-16)+91028*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hy:=s.node (by decide)
 have pay:=s.two rfl
 have f:=s.fl (by omega)
 have pl:=f.a jl
 have fresh:=s.fresh rfl
 clear f
 by_cases hrd:8*a+20*ρ-8*τ= 0∧0<τ
 ·obtain ⟨hard,gt⟩:=hrd;rw[ite_eq_left gt] at hy
  have hi:8≤τ:=by clear * - dv gt;omega
  have b:=s.hard (by omega) hi (Or.inr ⟨rfl,hard⟩)
  have hbA:=b.A jl
  clear b s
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
theorem mixSixteen063L0K3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=0):
 864759*(a%2)≤496586*(8*a+20*ρ-8*τ)+27312*H+487197*y-27308*τ+51204*max 0 (τ-16)+91028*φ-3588514+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl;have hy:=s.node (by decide)
 have f:=s.fl (by omega)
 have pl:=f.a jl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem mixSixteen063L0K4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:16∣τ) (jl:l=0):
 864759*(a%2)≤496586*(8*a+20*ρ-8*τ)+27312*H+487197*y-27308*τ+51204*max 0 (τ-16)+91028*φ+148240*i+814926*m:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt;have hn:=s.nn;have mn:=s.mn
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega)
 have pl:=f.a jl
 have boost:=s.boost rfl
 have deep:=s.deep rfl
 clear s f
 grind -ring (liaSteps:=4800) (splits:=34)
theorem certmixSixteen063 {h:ℤ} {l:ℕ} (level:h=16) (jl:l=0):
 Check ⟨496586,27312,0,487197,-27308,51204,91028⟩ tall h l:=by
 intro k a H ρ τ y t φ i m row dv
 subst h
 have cap:=row.kind
 interval_cases k
 ·have v0:=mixSixteen063L0K0 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixSixteen063L0K1 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixSixteen063L0K2 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixSixteen063L0K3 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
 ·have v0:=mixSixteen063L0K4 row dv jl
  simp[Rate.pen,Rate.node,Mix.eval,tall];omega
theorem paymixSixteen063 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=16) (jl:l=0):
 Rate.paid tall 3999554 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (certmixSixteen063 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 rcases ha with ha|ha<;>linarith only[hm,hu,hy,he,hc,hn,hb,data,ha]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
