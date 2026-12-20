import ProximityPrize.SubmissionLower.ContactCharge7024
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

namespace Koala7024.Contact
open Finset K1
open scoped Classical
noncomputable section

/-- The fraction of the cost of each mark assigned to one pass. -/
structure Share where
  atMark : K → ℚ
  nn : ∀ γ, 0 ≤ atMark γ
  bound : ∀ γ, atMark γ ≤ 1

instance : CoeFun Share (fun _ => K → ℚ) := ⟨Share.atMark⟩

variable (σ : Share)

def Share.total (A : Finset K) : ℚ := ∑ γ ∈ A, σ γ

lemma Share.total_nn (A : Finset K) : 0 ≤ σ.total A := Finset.sum_nonneg fun γ _ => σ.nn γ

lemma Share.total_le {A : Finset K} {w : ℚ} (h : ∀ γ ∈ A, σ γ ≤ w) :
    σ.total A ≤ w * A.card := by
  calc
    _ ≤ ∑ _γ ∈ A, w := Finset.sum_le_sum h
    _ = _ := by simp [mul_comm]

lemma Share.le_card (A : Finset K) : σ.total A ≤ A.card := by
  simpa using σ.total_le (A:=A) (fun γ _ => σ.bound γ)

lemma Share.mono {A B : Finset K} (h : A ⊆ B) : σ.total A ≤ σ.total B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun γ _ _ => σ.nn γ)

lemma Share.union (A B : Finset K) : σ.total (A ∪ B) ≤ σ.total A + σ.total B := by
  unfold Share.total
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (σ.total_nn _)

lemma Share.sdiff (A B : Finset K) :
    σ.total (A ∩ B) + σ.total (A \ B) = σ.total A :=
  Finset.sum_inter_add_sum_sdiff A B _

lemma sum_coverQ {α ι : Type*} [DecidableEq α]
    {T : Finset ι} {G : ι → Finset α} {R : Finset α} (hcov : R ⊆ T.biUnion G)
    (w : α → ℚ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ R, w x ≤ ∑ i ∈ T, ∑ x ∈ G i, w x := by
  let F (i : ι) (x : α) := if x ∈ G i then w x else 0
  calc
    _ ≤ ∑ x ∈ R, ∑ i ∈ T, F i x := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨i, hi, hx'⟩ := Finset.mem_biUnion.mp (hcov hx)
      calc
        _ = F i x := (if_pos hx').symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => F j x)
          (fun j _ => by unfold F; split; exact hw _; exact le_rfl) hi
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [F, ← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hx => (Finset.mem_filter.mp hx).2) (fun x _ _ => hw x)

lemma Share.cover {ι : Type*} {T : Finset ι} {G : ι → Finset K} {R : Finset K}
    (hcov : R ⊆ T.biUnion G) : σ.total R ≤ ∑ i ∈ T, σ.total (G i) := sum_coverQ hcov σ σ.nn

lemma Share.mul_le (γ : K) (w : ℕ) : σ γ * w ≤ w :=
  mul_le_of_le_one_left (Nat.cast_nonneg w) (σ.bound γ)

/-- Upper-bound unassigned excess and exceptional marks at unit cost. -/
lemma Share.charge {ι : Type*} {g : ℕ}
    (G : ι → Finset K) (T : Finset ι) (W : ι → ℕ) (w : K → ℕ)
    {A E : Finset K} (hcov : A \ E ⊆ T.biUnion G)
    (hW : ∀ i ∈ T, 1 ≤ W i) (hw : ∀ x, w x ≤ g) :
    (∑ x ∈ A, σ x * (w x : ℚ)) ≤
      (g : ℚ) * (E.card : ℚ) +
      (∑ a ∈ T.sigma (fun i => Finset.range (W i)), σ.total (G a.1)) +
      ((g-1 : ℕ) : ℚ) * ∑ i ∈ T, (((G i).filter (fun x => W i < w x)).card : ℚ) := by
  have hE : ∑ x ∈ A ∩ E, σ x * (w x : ℚ) ≤ (g : ℚ) * (E.card : ℚ) := by
    calc
      _ ≤ ∑ _x ∈ A ∩ E, (g : ℚ) := Finset.sum_le_sum fun x _ => (σ.mul_le _ _).trans (Nat.cast_le.mpr (hw x))
      _ ≤ ∑ _x ∈ E, (g : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => Nat.cast_nonneg _)
      _ = _ := by simp [mul_comm]
  rw [← Finset.sum_inter_add_sum_sdiff A E, add_assoc, sum_replicated T W (fun i => σ.total (G i))]
  refine add_le_add hE ((sum_coverQ hcov (fun x => σ x * (w x : ℚ))
    (fun x => mul_nonneg (σ.nn _) (Nat.cast_nonneg _))).trans ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  calc
    _ ≤ ∑ x ∈ G i, ((W i : ℚ) * σ x + if W i < w x then ((g-1 : ℕ) : ℚ) else 0) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have := hW i hi
      have := hw x
      split
      · have hq : (w x : ℚ) ≤ W i + ((g-1:ℕ):ℚ) := by exact_mod_cast (show w x ≤ W i + (g-1) by omega)
        have he := mul_le_mul_of_nonneg_left hq (σ.nn x)
        linarith only [he,σ.mul_le x (g-1)]
      · rw [add_zero,mul_comm]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show w x ≤ W i by omega)) (σ.nn x)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
      simp only [Share.total, Finset.sum_const, nsmul_eq_mul, mul_comm]

end
end Koala7024.Contact
