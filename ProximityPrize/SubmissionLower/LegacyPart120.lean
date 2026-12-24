-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart119

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Square
open Polynomial Finset Module
open scoped Polynomial Classical
variable {F : Type*} [Field F]
variable {a d e H n : ℕ} {s : Finset F}
local notation "Bi" => Polynomial (Polynomial F)
def narrow (R : Bi) (H : ℕ) : Prop := ∀ j, (R.coeff j).natDegree ≤ H
variable {R S : Polynomial (Polynomial F)}
theorem narrow.add (hR : narrow R H) (hS : narrow S H) : narrow (R+S) H := by
  intro j
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hR _) (hS _))
theorem narrow.mul (hR : narrow R H) (hS : narrow S a) : narrow (R*S) (H+a) := by
  intro j
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hR i.1) (hS i.2))
theorem narrow.zero (hR : narrow R H) (h : H < s.card)
    (he : ∀ z ∈ s, R.map (evalRingHom z) = 0) : R = 0 := by
  ext j
  suffices R.coeff j = 0 by simp [this]
  by_contra hn
  refine (h.not_ge ((card_le_natDegree_of_injOn_of_eval_eq_zero hn
    Function.injective_id.injOn ?_).trans (hR _)))
  intro z hz
  change (evalRingHom z) (R.coeff j) = 0
  simpa only [coeff_map,coeff_zero] using
    congrArg (fun P : F[X] => P.coeff j) (he z hz)
abbrev Grid (F : Type*) (d a : ℕ) := Fin d → Fin a → F
def poly (v : Grid F d a) : Bi := ofFn d (fun i => ofFn a (v i))
theorem poly_zero {v : Grid F d a} (hv : poly v = 0) : v = 0 := by
  have h : (fun i => ofFn a (v i)) = 0 :=
    injective_ofFn d (by rw [ofFn_zero];exact hv)
  funext i
  apply injective_ofFn a
  simpa using congrFun h i
theorem poly_narrow (ha : 0 < a) (v : Grid F d a) : narrow (poly v) (a-1) := by
  intro j
  unfold poly
  by_cases h : j < d
  · rw [ofFn_coeff_eq_val_of_lt _ h]
    have h' := ofFn_natDegree_lt ha (v ⟨j,h⟩)
    omega
  rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h),natDegree_zero]; omega
def atZ (z : F) (v : Grid F d a) : F[X] :=
  ofFn d fun i => eval z (ofFn a (v i))
theorem poly_at (z : F) (v : Grid F d a) :
    (poly v).map (evalRingHom z) = atZ z v := by
  ext j
  unfold poly atZ
  rw [coeff_map]
  by_cases h : j < d
  · rw [ofFn_coeff_eq_val_of_lt _ h,ofFn_coeff_eq_val_of_lt _ h];rfl
  rw [ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h),ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h),map_zero]
theorem atZ_add (z : F) (v w : Grid F d a) : atZ z (v+w) = atZ z v + atZ z w := by
  unfold atZ
  rw [← map_add]
  congr 1
  funext i
  simp [eval_add]
theorem atZ_smul (z c : F) (v : Grid F d a) : atZ z (c • v) = c • atZ z v := by
  unfold atZ
  rw [← map_smul]
  congr 1
  funext i
  simp [eval_smul]
def splice (s : Finset F) (p q : F → F[X]) (d a n : ℕ) :
    Grid F d a × Grid F d a →ₗ[F] (s → Fin n → F) where
  toFun v z i := (atZ z.val v.1 * p z.val + atZ z.val v.2 * q z.val).coeff i
  map_add' := by
    intro v w
    funext z i
    simp only [Prod.fst_add,Prod.snd_add,atZ_add,add_mul,coeff_add,Pi.add_apply]
    abel
  map_smul' := by
    intro c v
    funext z i
    simp only [Prod.smul_fst,Prod.smul_snd,atZ_smul,smul_mul_assoc,←smul_add,
      Polynomial.coeff_smul,RingHom.id_apply,Pi.smul_apply]
end Koala73.Square
end
end
