import ProximityPrize.SubmissionBinaryLower.FourthJetShift49
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
open Exception47
variable [Infinite L]
namespace Shift
variable {p q:BiPoly L} {x:L} (s:Shift p q x 0)
theorem dshift53 (g:Curve L) (gf:g.f=shiftBi x 0 p) (gh:g.h=shiftBi x 0 q) (r:ℕ):
  creditD53 x r (q.coeff 4) (q.coeff 2) (p.coeff 2) = creditD53 0 r g.a g.b g.v := by
 have shift (h:BiPoly L) (i:ℕ):(shiftBi x 0 h).coeff i=taylor x (h.coeff i):=by
  simp [shiftBi,taylor_apply,add_comm]
 have h4:=shift q 4
 have h2:=shift q 2
 have v2:=shift p 2
 rw [←gh] at h4 h2
 rw [←gf] at v2
 simp only [Curve.h,Curve.f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h4 h2 v2
 norm_num at h4 h2 v2
 have rot (P:L[X]):(taylor x P).rootMultiplicity 0=P.rootMultiplicity x:=by
  by_cases z:P=0
  ·simp [z]
  exact order_shift z x
 have iff0 (P:L[X]):taylor x P=0↔P=0:=
  ⟨fun e=>(taylorEquiv x).injective (by simpa using e),fun e=>by simp [e]⟩
 simp only [creditD53,h4,h2,v2,ne_eq,iff0,rot]
include s in
theorem baseD53 (B:ℕ) (big:25≤(resultant p q 5 4).rootMultiplicity x):
  ∃d:Deck L,d.cost+17766125*creditD53 x ((resultant p q 5 4).rootMultiplicity x)
   (q.coeff 4) (q.coeff 2) (p.coeff 2)≤9425^2*(resultant p q 5 4).rootMultiplicity x ∧
   ∀P:L[X],q.eval P≠0→ p.eval P=q.eval P*P.derivative→
    (q.eval P).rootMultiplicity x≤ B→
    d.reward (taylor x P)=9425*(q.eval P).rootMultiplicity x ∧
    d.count (taylor x P)≤(q.eval P).rootMultiplicity x:=by
 obtain ⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
 obtain ⟨d,v,f⟩:=rawD53 g hp B an rn (by rwa [h])
 refine ⟨d,by rwa [dshift53 g gf gh,←h],?_⟩
 intro P qn e b
 obtain ⟨t,r,u⟩:=shift_sol g gf gh P qn e b
 rw [map_zero,sub_zero] at r
 rw [←r,←u]
 exact f t
end Shift
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
