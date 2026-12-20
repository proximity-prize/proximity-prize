import ProximityPrize.SubmissionLower.Fractional7039
set_option autoImplicit false
namespace Koala7024.Contact
open Finset K1
open scoped Classical
noncomputable section

variable (σ : Share)

def Share.bill (A : Finset K) : ℕ := ⌈σ.total A⌉₊

lemma Share.total_bill (A : Finset K) : σ.total A ≤ σ.bill A := Nat.le_ceil _

lemma Share.bill_le {A : Finset K} {n : ℕ} : σ.bill A ≤ n ↔ σ.total A ≤ n := Nat.ceil_le

lemma Share.bill_card (A : Finset K) : σ.bill A ≤ A.card :=
  σ.bill_le.mpr (σ.le_card A)

lemma Share.bill_mono {A B : Finset K} (h : A ⊆ B) : σ.bill A ≤ σ.bill B :=
  σ.bill_le.mpr ((σ.mono h).trans (σ.total_bill _))

lemma Share.bill_union (A B : Finset K) : σ.bill (A ∪ B) ≤ σ.bill A + σ.bill B := by
  rw [σ.bill_le,Nat.cast_add]
  exact (σ.union A B).trans (add_le_add (σ.total_bill _) (σ.total_bill _))

lemma Share.bill_biUnion {ι : Type*} {T : Finset ι} {G : ι → Finset K} :
    σ.bill (T.biUnion G) ≤ ∑ i ∈ T, σ.bill (G i) := by
  rw [σ.bill_le,Nat.cast_sum]
  exact (σ.cover (Finset.Subset.refl _)).trans (Finset.sum_le_sum fun i _ => σ.total_bill _)

@[simp] lemma Share.bill_empty : σ.bill ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((σ.bill_card _).trans_eq Finset.card_empty)

end
end Koala7024.Contact
