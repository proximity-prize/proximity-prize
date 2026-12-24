-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart198

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {m n E M b s d H k w : ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
abbrev Source (F : Type*) (M E d H : ℕ) :=
  ∀ i : Fin (M+1), Grid F (E - i.val*d) (H+1)
def supply (M E d H : ℕ) := ∑ i : Fin (M+1), (E-i.val*d)*(H+1)
def relation (v : Source F M E d H) : Aj :=
  ofFn (M+1) fun i => poly (v i)
def bend (v : Source F M E d H) (α : Bi) : Aj :=
  ofFn (M+1) fun i => poly (v i) * α^(M-i.val)
theorem source_dim : finrank F (Source F M E d H) = supply M E d H := by
  simp only [supply,Source,Grid,finrank_pi_fintype,finrank_self,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
variable {v : Source F M E d H}
theorem relation_ne (hv : v ≠ 0) : relation v ≠ 0 := by
  intro h
  apply hv
  funext i
  apply poly_zero
  have he := congrArg (fun r : Aj => r.coeff i.val) h
  change (relation v).coeff i.val = (0 : Aj).coeff i.val at he
  rwa [relation,ofFn_coeff_eq_val_of_lt _ i.isLt,coeff_zero] at he
theorem relation_small :
    (relation v).natDegree ≤ M ∧ Fit (relation v) (E-1) d ∧
      ∀ j, narrow ((relation v).coeff j) H := by
  refine ⟨Nat.lt_succ_iff.mp (ofFn_natDegree_lt (Nat.succ_pos M) _),?_,?_⟩
  · intro j hj
    by_cases h : j < M+1
    · rw [relation,ofFn_coeff_eq_val_of_lt _ h] at hj ⊢
      have hu : 1 ≤ E-j*d := by
        by_contra! hz
        have he : E-j*d = 0 := by omega
        have hv : (poly (v ⟨j,h⟩)).degree < ↑(E-j*d) := ofFn_degree_lt _
        rw [degree_eq_natDegree hj] at hv
        have ht := (Nat.cast_lt (α:=WithBot ℕ)).mp hv
        omega
      have hlt : (poly (v ⟨j,h⟩)).natDegree < E-j*d := ofFn_natDegree_lt hu _
      omega
    rw [relation,ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h)] at hj
    exact False.elim (hj rfl)
  intro j
  by_cases h : j < M+1
  · rw [relation,ofFn_coeff_eq_val_of_lt _ h]
    exact poly_narrow (Nat.succ_pos _) _
  rw [relation,ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h)]
  exact fun _ => by simp
theorem poly_plus {a h : ℕ} (v w : Grid F a h) :
    poly (v+w) = poly v + poly w := by
  unfold poly
  rw [← map_add]
  congr 1
  funext i
  exact map_add _ _ _
theorem poly_times {a h : ℕ} (v : Grid F a h) (x : F) :
    poly (x • v) = x • poly v := by
  ext i : 2
  rw [poly,poly,AddMonoidAlgebra.coeff_smul_apply]
  by_cases hi : i < a
  · rw [ofFn_coeff_eq_val_of_lt _ hi,ofFn_coeff_eq_val_of_lt _ hi]
    exact map_smul (ofFn h) _ _
  rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),
      ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),smul_zero]
end Koala73.Polar
end
end
