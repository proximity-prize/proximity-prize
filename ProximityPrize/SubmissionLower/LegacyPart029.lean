-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart028

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
local notation "Poly" => MvPolynomial σ (Polynomial k)
variable [Fintype σ] {w : σ → ℕ} {n m j : ℕ}
section
open Polynomial
omit [Fintype σ] in
theorem read_taylor (q : (Polynomial k)) (a : k) (D : ℕ) (hd : q.natDegree ≤ D) :
    Polynomial.C (Polynomial.eval a q) =
      ∑ j ∈ range (D+1), hasseDeriv j q * (Polynomial.C a - Polynomial.X)^j := by
  have hb : (taylor Polynomial.X (q.map Polynomial.C)).natDegree < D+1 := by
    rw [natDegree_taylor]
    exact Nat.lt_succ_of_le (natDegree_map_le.trans hd)
  have hh := eval_eq_sum_range' hb (Polynomial.C a - Polynomial.X)
  rw [taylor_eval,sub_add_cancel,eval_map_apply] at hh
  refine hh.trans (sum_congr rfl fun i _ => ?_)
  rw [taylor_coeff,hasseDeriv_map,Polynomial.eval_map,eval₂_C_X]
omit [Fintype σ] in
theorem hasse_from_iterate {j : ℕ} (hn : (j.factorial : k) ≠ 0) (q : (Polynomial k)) :
    Polynomial.C (j.factorial : k)⁻¹ * Polynomial.derivative^[j] q =
      Polynomial.hasseDeriv j q := by
  rw [← Polynomial.factorial_smul_hasseDeriv]
  change Polynomial.C _ * (j.factorial • Polynomial.hasseDeriv j q) = _
  rw [nsmul_eq_mul,←map_natCast (Polynomial.C : k →+* (Polynomial k)),←mul_assoc,
    ←map_mul,inv_mul_cancel₀ hn,map_one,one_mul]
end
end Koala73.Geometry
end
end
