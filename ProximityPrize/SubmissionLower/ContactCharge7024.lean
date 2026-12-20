import ProximityPrize.SubmissionLower.Bezout3Cap7000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-! Bookkeeping for initial strings of vanishing auxiliary equations. -/

namespace Koala7024.Contact

open Finset
open Koala7000.IsolatedJet22J (Poly4)
open scoped Classical

noncomputable section

/-- Number of consecutive initial equations that vanish modulo an ideal. -/
def weight (D : ℕ → Poly4) (g : ℕ) (S : Ideal Poly4) : ℕ :=
  Nat.findGreatest (fun r => ∀ i < r, D i ∈ S) g

variable {D : ℕ → Poly4} {g r : ℕ} {S : Ideal Poly4}

lemma weight_le (D : ℕ → Poly4) (g : ℕ) (S : Ideal Poly4) : weight D g S ≤ g :=
  Nat.findGreatest_le g

lemma weight_spec (D : ℕ → Poly4) (g : ℕ) (S : Ideal Poly4) :
    ∀ i < weight D g S, D i ∈ S :=
  Nat.findGreatest_spec (P := fun r => ∀ i < r, D i ∈ S) (Nat.zero_le g) (by simp)

lemma le_weight (hr : r ≤ g) (hm : ∀ i < r, D i ∈ S) : r ≤ weight D g S :=
  Nat.le_findGreatest hr hm

lemma weight_pos (hg : 1 ≤ g) (h : D 0 ∈ S) : 1 ≤ weight D g S := by
  apply le_weight hg
  intro i hi
  rwa [show i = 0 by omega]

lemma weight_one (h : D 0 ∈ S) : weight D 1 S = 1 :=
  le_antisymm (weight_le _ _ _) (weight_pos le_rfl h)

lemma weight_lt_iff (hr : r ≤ g) : weight D g S < r ↔ ∃ i < r, D i ∉ S := by
  constructor
  · intro h
    by_contra! he
    exact (not_le.mpr h) (le_weight hr he)
  · rintro ⟨i, hi, hn⟩
    exact lt_of_not_ge fun he => hn (weight_spec _ _ _ i (hi.trans_le he))

/-- Use maximum weight, breaking ties in favour of type II. -/
def priority {ι : Type*} (W : ι → ℕ) (A : ι → Prop) (i : ι) :=
  2 * W i + if A i then 0 else 1

lemma priority_le {ι : Type*} {W : ι → ℕ} {A : ι → Prop} {i j : ι}
    (h : priority W A i ≤ priority W A j) :
    W i ≤ W j ∧ (W j ≤ W i → A j → A i) := by
  unfold priority at h
  split_ifs at h <;> first | omega | (constructor <;> first | omega | tauto)

lemma sum_cover {α ι : Type*} [DecidableEq α]
    {T : Finset ι} {G : ι → Finset α} {R : Finset α} (hcov : R ⊆ T.biUnion G)
    (w : α → ℕ) : ∑ x ∈ R, (w x : ℚ) ≤ ∑ i ∈ T, ∑ x ∈ G i, (w x : ℚ) := by
  let F (i : ι) (x : α) := if x ∈ G i then (w x : ℚ) else 0
  calc
    _ ≤ ∑ x ∈ R, ∑ i ∈ T, F i x := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨i, hi, hx'⟩ := Finset.mem_biUnion.mp (hcov hx)
      calc
        _ = F i x := (if_pos hx').symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => F j x)
          (fun j _ => by unfold F; split <;> positivity) hi
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [F, ← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hx => (Finset.mem_filter.mp hx).2) (fun _ _ _ => Nat.cast_nonneg _)

lemma sum_replicated {ι : Type*} (T : Finset ι) (W : ι → ℕ) (f : ι → ℚ) :
    (∑ a ∈ T.sigma (fun i => Finset.range (W i)), f a.1) =
      ∑ i ∈ T, (W i : ℚ) * f i := by
  rw [Finset.sum_sigma]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Each marked point costs its component weight plus at most g−1 more
if it lies on the additional proper cut. Exceptional points cost at most g. -/
lemma charge {α ι : Type*} [DecidableEq α]
    (G : ι → Finset α) (T : Finset ι) (W : ι → ℕ) (w : α → ℕ)
    {A E : Finset α} (hcov : A \ E ⊆ T.biUnion G)
    (hW : ∀ i ∈ T, 1 ≤ W i) (hw : ∀ x, w x ≤ g) :
    (∑ x ∈ A, (w x : ℚ)) ≤
      (g : ℚ) * (E.card : ℚ) +
      (∑ a ∈ T.sigma (fun i => Finset.range (W i)), ((G a.1).card : ℚ)) +
      ((g-1 : ℕ) : ℚ) * ∑ i ∈ T, (((G i).filter (fun x => W i < w x)).card : ℚ) := by
  have hE : ∑ x ∈ A ∩ E, (w x : ℚ) ≤ (g : ℚ) * (E.card : ℚ) := by
    calc
      _ ≤ ∑ _x ∈ A ∩ E, (g : ℚ) := Finset.sum_le_sum fun x _ => by exact_mod_cast hw x
      _ ≤ ∑ _x ∈ E, (g : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => Nat.cast_nonneg _)
      _ = _ := by simp [mul_comm]
  rw [← Finset.sum_inter_add_sum_sdiff A E, add_assoc, sum_replicated T W (fun i => ((G i).card : ℚ))]
  refine add_le_add hE ((sum_cover hcov w).trans ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  calc
    _ ≤ ∑ x ∈ G i, ((W i : ℚ) + if W i < w x then ((g-1 : ℕ) : ℚ) else 0) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have := hW i hi
      have := hw x
      split
      · exact_mod_cast (show w x ≤ W i + (g-1) by omega)
      · rw [add_zero]; exact_mod_cast (show w x ≤ W i by omega)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]

end
end Koala7024.Contact
