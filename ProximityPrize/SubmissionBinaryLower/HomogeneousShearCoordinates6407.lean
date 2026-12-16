import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
set_option Elab.async false

-- merged module HomogeneousShearBounds6407
section Merged_HomogeneousShearBounds6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp B6407ScaledShearPullback
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]





end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearBounds6407

-- merged module HomogeneousPieces6407
section Merged_HomogeneousPieces6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "PP" R => Polynomial (Polynomial R)

section Ring
variable {R : Type*} [CommRing R]

noncomputable def piece (d : ℕ) (P : PP R) : PP R :=
  homogenize d (∑ k∈Finset.range (d+1),monomial k ((P.coeff k).coeff (d-k)))

theorem piece_coeff (d k j : ℕ) (P : PP R) :
    ((piece d P).coeff k).coeff j=if k+j=d then (P.coeff k).coeff j else 0 := by
  unfold piece
  rw [homogenize_coeff]
  split_ifs with h
  · simp only [finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
    rw [Finset.sum_eq_single k]
    · simp [show d-k=j by omega]
    · intro i _ ne
      simp [ne]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr (by omega)))
  · rfl

theorem piece_homogeneous (d : ℕ) (P : PP R) : Homogeneous d (piece d P) :=
  homogeneous_homogenize _ _

theorem piece_of_homogeneous {P : PP R} {d : ℕ} (h : Homogeneous d P) :
    piece d P=P := by
  ext k j
  rw [piece_coeff]
  split_ifs with e
  · rfl
  · exact (h k j e).symm

theorem piece_sum (P : PP R) (T : ℕ)
    (bound : ∀ k j,k+j> T → (P.coeff k).coeff j=0) :
    (∑ d∈Finset.range (T+1),piece d P)=P := by
  ext k j
  simp only [finsetSum_coeff,piece_coeff]
  by_cases h : k+j≤ T
  · rw [Finset.sum_eq_single (k+j)]
    · simp
    · intro i _ ne
      simp [Ne.symm ne]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr (by omega)))
  · rw [bound k j (by omega)]
    apply Finset.sum_eq_zero
    intro d hd
    have le : d≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    simp [show k+j≠d by omega]

end Ring

section Contact
variable {K : Type*} [CommRing K]

theorem piece_contact (P : ContactPoly K) (d : ℕ) :
    contactDeriv (piece d P)=piece d (contactDeriv P) := by
  apply Polynomial.ext
  intro k
  apply Polynomial.ext
  intro j
  rw [piece_coeff]
  cases k with
  | zero =>
    simp only [coeff_contactDeriv,ite_true,add_zero,coeff_dXBi,piece_coeff,zero_add]
    split_ifs <;> simp [*]
  | succ k =>
    simp only [coeff_contactDeriv,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,
      coeff_add,coeff_dXBi,coeff_derivative,piece_coeff]
    have e : k+(j+1)=d ↔ k+1+j=d := by omega
    by_cases h : k+1+j=d
    · have he := e.mpr h
      rw [if_pos h,if_pos h,if_pos he]
    · have he : ¬ k+(j+1)=d := fun hh => h (e.mp hh)
      rw [if_neg h,if_neg h,if_neg he,derivative_zero,zero_mul,add_zero]

theorem piece_weight (w : ℕ) (P : ContactPoly K) (d : ℕ) :
    wdeg w (piece d P)≤ wdeg w P := by
  apply (wdeg_le_iff _ _ _).mpr
  intro k j i ne
  apply (wdeg_le_iff _ _ _).mp le_rfl k j i
  rw [piece_coeff] at ne
  split_ifs at ne
  · exact ne
  · exact (ne (coeff_zero i)).elim

theorem piece_slope (P : ContactPoly K) (d : ℕ) :
    (piece d P).natDegree≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  ext j
  rw [piece_coeff,coeff_eq_zero_of_natDegree_lt hk,coeff_zero]
  simp

end Contact

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousPieces6407

-- merged module HomogeneousShearDecompose6407
section Merged_HomogeneousShearDecompose6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
local notation "PP" R => Polynomial (Polynomial R)
local notation (priority := high) "X" => Polynomial.X

section Ring
variable {R : Type*} [CommRing R]

theorem piece_homogeneous_eq {P : PP R} {d : ℕ} (h : Homogeneous d P) (e : ℕ) :
    piece e P=if e=d then P else 0 := by
  by_cases eq : e=d
  · subst e
    rw [if_pos rfl,piece_of_homogeneous h]
  · rw [if_neg eq]
    ext k j
    rw [piece_coeff]
    split_ifs with a
    · rw [h k j (by omega)]
      simp
    · simp

theorem piece_map_sum {ι : Type*} (S : Finset ι) (f : ι→ PP R) (d : ℕ) :
    piece d (∑ i∈S,f i)=∑ i∈S,piece d (f i) := by
  ext k j
  by_cases h : k+j=d <;> simp [piece_coeff,finsetSum_coeff,h]

end Ring
section Field
variable {K : Type*} [Field K] [CharP K 2]
private noncomputable abbrev loc : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)

theorem shift_piece {P : ContactPoly K} (r : RatFunc K) (e T : ℕ) (le : e≤ T)
    (support : ∀ k j,k+j> T → (P.coeff k).coeff j=0) :
    shift r (localize (piece e P))=piece e (shift r (localize P)) := by
  conv_rhs => rw [←piece_sum P T support]
  rw [map_sum,map_sum,piece_map_sum]
  rw [Finset.sum_eq_single e]
  · exact (piece_of_homogeneous (homogeneous_shift
      (homogeneous_localize (piece_homogeneous e P)) r)).symm
  · intro d _ ne
    rw [piece_homogeneous_eq (homogeneous_shift (homogeneous_localize (piece_homogeneous d P)) r),
      if_neg (Ne.symm ne)]
  · exact fun hn => False.elim (hn (Finset.mem_range.mpr (by omega)))

theorem sheared_piece_cap {P : ContactPoly K} (r : RatFunc K) (J e T : ℕ) (le : e≤ T)
    (support : ∀ k j,k+j> T → (P.coeff k).coeff j=0)
    (cap : ∀ k,((shift r (localize P)).coeff k).natDegree≤ J) :
    ∀ k,((shift r (localize (piece e P))).coeff k).natDegree≤ J := by
  rw [shift_piece r e T le support]
  intro k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [piece_coeff,coeff_eq_zero_of_natDegree_lt ((cap k).trans_lt hj)]
  simp



end Field

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearDecompose6407

-- merged module HomogeneousShearBasis6407
section Merged_HomogeneousShearBasis6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K : Type*} [Field K] [CharP K 2]

def grade (e : ℕ×ℕ×ℕ×ℕ) : ℕ := e.1+(2*e.2.2.1+e.2.1)




end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearBasis6407

-- merged module HomogeneousShearCoordinates6407
section Merged_HomogeneousShearCoordinates6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {K : Type*} [Field K] [CharP K 2]

def cut (J d : ℕ) : ℕ := d-J

def tax (w t J d : ℕ) : ℕ := cut J d*(w-1+t)

abbrev Diagonal (w W s J t d : ℕ) :=
  KerDIdx w (W-tax w t J d) (s-cut J d)




end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearCoordinates6407
