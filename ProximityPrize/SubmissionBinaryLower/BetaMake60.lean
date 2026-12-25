import ProximityPrize.SubmissionBinaryLower.BetaExterior63
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407ExteriorHasse
namespace Jet60
variable {x:L} {A T V W J:G} {a H ρ τ y θ γ u i m:ℤ} {k l:ℕ}
set_option maxHeartbeats 3000000
theorem Hard.map {p q:Prop} (h:Hard l a u θ ρ p) (f:p→q):
 Hard l a u θ ρ q:=
 ⟨h.A,h.par,fun b c d e=>f (h.stand b c d e),h.fast,h.slow,
  fun b c d e=>f (h.tip b c d e),h.second,h.odd,fun b c d e=>f (h.plus b c d e),h.third,h.more,fun b c d e=>f (h.higher b c d e)⟩
private theorem dmid (B:BetaNodeOrders 2 a H ρ τ y θ γ u)
  (ht:τ=4) (hD:8*a+20*ρ-8*τ=4) (odd:a%2=1):1≤ H:=by
 have ha:=B.leading_nonnegative
 have hw:=B.wronskian_order
 have hc:=B.middle_wronskian_contact
 have hy:y=1:=B.source_order.trans (ite_eq_left (by omega))
 have hm:=B.third_term_alternative
 norm_num[betaContactConstant,betaWronskianConstant] at hc hm
 have hi:=B.middle_high (by decide)
 have neg:ρ≤-1:=by
  by_contra! h
  have low:0≤ρ:=by omega
  have hi:ρ≤1:=by omega
  interval_cases ρ<;>omega
 rcases hm with h|h|h<;>omega
private theorem dsmall (B:BetaNodeOrders 2 a H ρ τ y θ γ u)
 (ht:τ=2∨τ=4) (hr:ρ=0) (hd:8*a+20*ρ-8*τ=8):H≠0:=by
 have hw:=B.wronskian_order
 have hc:=B.middle_wronskian_contact
 have hy:y=1:=B.source_order.trans (ite_eq_left (by omega))
 have hm:=B.third_term_alternative
 norm_num[betaContactConstant,betaWronskianConstant] at hc hm
 rcases hm with h|h|h<;>omega
theorem makeNode (B:BetaNodeOrders k a H ρ τ y θ γ u) (hk:k≤3)
 (hL:0≤betaNodeL k a ρ τ) (h0:k=0→1≤betaNodeL k a ρ τ)
 (h3:k=3→6≤betaNodeL k a ρ τ) (s3:k=3→a=1) (hi3:k=3→2≤ H)
 (one:k=1→betaD a ρ τ= -8→a+1≤H)
 (contact:Contact64 x V a H ρ τ y)
 (D:Tape A T) (hl:l≤4→l=D.j)
 (R:0<τ→Ready x A T V W J a ρ τ y θ)
 (fl:l≤4→Floor60 l (zz a ρ τ y) (tt θ τ y) (D.fee x))
 (inn:0≤ i) (mnn:0≤ m)
 (g1:k=1→2≤a→1≤H→4≤τ→1≤ i)
 (g2:k=2→1≤a→1≤H→8≤τ→1≤ i)
 (g4:k=1→2≤a→1≤H→4≤τ→Ge x (∂ V) 1→1≤ m)
 (prim:k=2→2≤a→1≤H→Ge x (∂ V) 1→False):
 Site k l a H ρ τ y (tt θ τ y) (D.fee x) i m:=by
 have ht:=B.numerator_order
 have ha:=B.leading_nonnegative
 have hw:=B.wronskian_order
 have hy (p:0<τ):y=1:=B.source_order.trans (ite_eq_left p)
 have it:2*tt θ τ y=a+H+y:=by unfold tt;omega
 have pol:=node_polar48 B
 refine ⟨by omega,ha,ht,it,inn,mnn,g1,g2,fun _=>B.source_order,fun _=>B.middle_lower,
  B.middle_high,?_,?_,?_,?_,by omega,by omega,fl,?_,by omega,by omega,?_,by omega,?_,?_,by omega,fun _=>⟨θ,γ,u,B⟩,by omega,?_⟩
 ·intro h
  subst k
  have n:=h0 rfl
  norm_num[betaNodeL,betaNodeIndicator,betaD,betaNodePoleAllowance,betaWronskianConstant] at pol n
  exact ⟨by omega,by omega⟩
 ·intro h
  subst k
  norm_num[betaNodeL,betaNodeIndicator,betaD,betaNodePoleAllowance,betaWronskianConstant] at pol hL
  refine ⟨by omega,by omega,fun e=>⟨(k1_limit42 B e).1,one rfl e⟩,first_contact49 B,?_⟩
  intro hτ hα he bad
  have y1:=hy (by omega)
  have c:=R (by omega) 0
  have unit:=c (by unfold tt;omega) le_rfl (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  have f:=unit.parity.1 (by unfold zz;omega)
  unfold zz at f
  omega
 ·intro h
  subst k
  norm_num[betaNodeL,betaNodeIndicator,betaD,betaNodePoleAllowance,betaWronskianConstant] at pol hL
  refine ⟨by omega,by omega,fun e=>⟨fun pos=>(k2_order42 B e pos).1,fun z=>zero_two47 B e (by omega)⟩,
   dmid B,dsmall B,?_⟩
  intro he hτ hα
  have y1:=hy (by omega)
  have lo:=(k2_order42 B he (by omega)).1
  have unit:=R (by omega) 0 (by unfold tt;omega) le_rfl (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  have f:=unit.parity.1 (by unfold zz;omega)
  unfold zz at f
  omega
 ·intro h
  have n:=h3 h
  rw[h] at n
  norm_num[betaNodeL,betaNodeIndicator,betaD] at n
  have p:=hi3 h
  exact ⟨by omega,s3 h,by omega⟩
 ·intro eq eτ ea er eh da le
  have y1:=hy (by omega)
  have u:=R (by omega) 3 (by unfold tt;omega) (by decide) (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=4 by omega] at u
  exact g4 eq (by omega) (by omega) (by omega) (u.near0 D ((hl le) ▸ da))
 ·intro le big shape
  have mid:a+1≤H:=by
   rcases shape with ⟨e,b⟩|⟨e,b⟩
   ·exact one e b
   rw[e] at B
   exact (k2_order42 B b (by omega)).1
  have y1:=hy (by omega)
  have p:0< tt θ τ y:=by omega
  have w:=(R (by omega)).hard D y1 (by omega) ha p (shape.imp And.right And.right)
  rw[hl le]
  apply w.map
  intro hz
  by_cases sm:a≤1
  ·exact Or.inl sm
  rcases shape with ⟨e,_⟩|⟨e,_⟩
  ·exact Or.inr ⟨e,g4 e (by omega) (by omega) (by omega) hz⟩
  exact False.elim (prim e (by omega) (by omega) hz)

 ·intro _ eτ ea er eh le
  have y1:=hy (by omega)
  have u:=R (by omega) 0 (by unfold tt;omega) le_rfl (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=2 by omega] at u
  have lab:=hl (by omega)
  have zero:D.j=0:=by
   by_contra nz
   have d:=u.par (D.az (by omega)) (by decide)
   exact (by decide : ¬ ((2:ℤ)+(-4))%4=0) d
  rw[D.f0 zero]
  have pay:=u.logA (D.a zero)
  exact ⟨by omega,le_trans (by decide) pay⟩
 ·intro _ eτ ea er eh
  have y1:=hy (by omega)
  have u:=R (by omega) 0 (by unfold tt;omega) le_rfl (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  have d:=u.parity.1 (by unfold zz;omega)
  unfold zz at d
  omega

 ·intro le big
  rw[hl le]
  have hb:=B.middle_lower
  have y1:=hy (by omega)
  have cost:-12≤8*a+20*ρ-8*τ:=by
   interval_cases k <;>
    norm_num[betaNodeL,betaNodeIndicator,betaD] at hL h0 h3 <;>omega
  exact (R (by omega)).law64 D contact ha (by omega) big (by omega) cost (by omega)
