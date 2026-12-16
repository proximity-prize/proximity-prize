import ProximityPrize.SubmissionBinaryLower.PrefixBranch6407
import ProximityPrize.SubmissionBinaryLower.PrefixInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation (priority := high) "X" => Polynomial.X

variable {K : Type*} [Field K] [CharP K 2]

theorem commonEvalOrder_powers (v w : BiPoly K) (u : K[X]) (nz : v.eval u≠0) (i : ℕ) :
    i≤commonEvalOrder v w u ↔ X^i∣v.eval u ∧ X^i∣w.eval u := by
  have e (p : K[X]) (pn : p≠0) : i≤rootMultiplicity 0 p ↔ X^i∣p := by
    simpa only [C_0,sub_zero] using (le_rootMultiplicity_iff (n := i) (a := 0) pn)
  unfold commonEvalOrder
  by_cases z : w.eval u=0
  · simp [z,e _ nz]
  · rw [if_neg z,le_min_iff,e _ nz,e _ z]

theorem regular_opening_reward (f h V W : BiPoly K) (P : K[X]) (x y : K)
    (fit : P.eval x=y) (root : f.eval P=h.eval P*P.derivative)
    (nz : h.eval P≠0) (ho : OrdinaryOrder (shiftBi x y h) 3)
    (ko : OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
    (dv : blow (shiftBi x y h)=C (X:K[X])^3*V)
    (dw : blow (corrected (shiftBi x y f) (shiftBi x y h))=C (X:K[X])^5*W) :
    ∃ U : K[X], X*U=taylor x P-C y ∧ V.eval U≠0 ∧
      3+commonEvalOrder V W U=rootMultiplicity x (h.eval P) := by
  obtain ⟨_,V',W',dv',dw',U,_,u,each⟩ := chart_witness P x y fit root ho ko
  have eV : V'=V := mul_left_cancel₀ (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) (dv'.symm.trans dv)
  have eW : W'=W := mul_left_cancel₀ (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) (dw'.symm.trans dw)
  rw [eV,eW] at each
  have v : (X:K[X])^3*V.eval U=taylor x (h.eval P) := by
    have h₀ := congrArg (fun Q : BiPoly K => Q.eval U) dv
    have inner : (C (X:K[X])*X : BiPoly K).eval U=taylor x P-C y := by
      rw [eval_mul,eval_C,eval_X,u]
    simp only [blow,coe_compRingHom,eval_comp,inner,eval_mul,eval_pow,eval_C,shifted_eval] at h₀
    exact h₀.symm
  have vn : V.eval U≠0 := by
    intro hf
    rw [hf,mul_zero] at v
    exact nz ((taylorEquiv x).injective (by simpa using v.symm))
  have cond (j : ℕ) : j≤commonEvalOrder V W U ↔ j+3≤rootMultiplicity x (h.eval P) := by
    rw [commonEvalOrder_powers V W U vn,each,taylor_power_dvd]
    exact (le_rootMultiplicity_iff nz).symm
  have lo := (cond (commonEvalOrder V W U)).mp le_rfl
  have hi : rootMultiplicity x (h.eval P)≤commonEvalOrder V W U+3 := by
    by_contra! g
    exact (Nat.not_succ_le_self _) ((cond (commonEvalOrder V W U+1)).mpr (by omega))
  exact ⟨U,u,vn,by omega⟩

/-- For an uncorrected graph chart the slope equation already accounts
for the entire common evaluation order. -/
theorem graph_reward (h f : BiPoly K) (P W : K[X]) (hn : h.eval P≠0)
    (hf : f.eval P=h.eval P*W) :
    commonEvalOrder h f P=rootMultiplicity 0 (h.eval P) := by
  unfold commonEvalOrder
  split_ifs with z
  · rfl
  · rw [hf,rootMultiplicity_mul (by rwa [←hf]),min_eq_left]
    omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
