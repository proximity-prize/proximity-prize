import ProximityPrize.SubmissionLower.Rise7044
import ProximityPrize.SubmissionLower.Stripping7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators
noncomputable section

variable {p R q : Poly4} {d a n D t u w A B m g : ℕ}

lemma e_fall (hc : HasCap4 q ((D,t,u,w),A)) :
    HasCap4 (pderiv 2 q) ((D,t-1,u-1,w-2),A) := by
  intro k hk
  rw [mem_support_iff,coeff_pderiv] at hk
  have h := hc _ (mem_support_iff.mpr (left_ne_zero_of_mul hk))
  simp only [Support4Cap,Set.mem_ofPred_eq,Finsupp.add_apply,Finsupp.single_apply] at h ⊢
  simp at h
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

lemma e_free_tower (Q : ℕ → ℕ → Poly4) (hp : m < p7000)
    (hbound : ∀ i j, (Q i j).degreeOf 2 < p7000)
    (h0 : ∀ j, pderiv 2 (Q 0 j) = 0)
    (hstep : ∀ i j, pderiv 3 (Q i j) = (↑(i+1 : ℕ) : Poly4) * Q (i+1) j) :
    ∀ i ≤ m, ∀ j, (Q i j).degreeOf 2 = 0 := by
  have hf (i) (hi : i ≤ m) (j) : pderiv 2 (Q i j) = 0 := by
    induction i with
    | zero => exact h0 j
    | succ i ih =>
      have h' := congrArg (pderiv (R:=BaseField) (3:Fin 4)) (ih (by omega))
      rw [pderiv_comm,hstep,pderiv_mul,(pderiv (R:=BaseField) (2:Fin 4)).map_natCast,
        zero_mul,zero_add,map_zero] at h'
      exact (mul_eq_zero.mp h').resolve_left (unit_index (by omega) (hi.trans_lt hp)).ne_zero
  exact fun i hi j => e_flat (hbound i j) (hf i hi j)

lemma lift_step {Q : ℕ → ℕ → Poly4}
    (hstep : ∀ i j, pderiv 3 (Q i j) = (↑(i+1 : ℕ) : Poly4) * Q (i+1) j) (i : ℕ) :
    pderiv 0 (assemble B (fun j => rename turn (Q i j))) =
      (↑(i+1 : ℕ) : Poly4) * assemble B (fun j => rename turn (Q (i+1) j)) := by
  unfold assemble
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h0 : pderiv 0 ((MvPolynomial.X 3 : Poly4)^j) = 0 := by
    rw [pderiv_pow,pderiv_X_of_ne (by decide : (3:Fin 4) ≠ 0),mul_zero]
  rw [pderiv_mul,h0,mul_zero,add_zero,show (0:Fin 4) = turn 3 from rfl,
    pderiv_rename turn.injective,hstep,map_mul,map_natCast,mul_assoc]

end
end Koala7039.Projection
