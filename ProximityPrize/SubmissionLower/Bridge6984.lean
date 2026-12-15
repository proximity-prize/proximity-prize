import ProximityPrize.SubmissionLower.Protocol6984
import ProximityPrize.SubmissionLower.FrontBranch3

set_option autoImplicit false
set_option Elab.async false

/-!
# Closure of the 69.84 mark side at `A = 179594`, `H = 34027`

This file adapts `MasterBridge6978` and `Solution` from PR 814 (gunjoh001, 69.83) and the
earlier 69.78–69.80 lineage. It reduces `Koala6984.Protocol.MarkBound mcaCap` to four interface
propositions. The scalar list (`ScalarList6984`) is already proved.

* `AnchorStep`: the rank-direction step (`RankStep6978` retargeted: `rankFee = L + p·H`
  with `L = 48522` and `H = 34027`), composed with `from_direction` (`RefinedThin6978`
  retargeted). The output keeps the book bound in its sharp form
  `book ≤ p·s + H + n + 1`, where `s` is the amplitude degree of the anchored model.
  It does not replace `s` by `(H - w)/2`. `excluded_card_le` already gives
  `book ≤ (p+1)·s + deg U + n + 1` with `deg U + s ≤ H`, which implies this form.
* `LowWindow`: the window `[1, 2399]`, with the shape of `Koala6979.Part01.WindowBound` at
  `179594/34027`.
* `MidBound`: overhead `≥ 2400` and `deg E ≤ 2863`. Here `s ≤ deg E - overhead ≤ 463`, so the
  book costs at most `p·463 + …` (about `1.0e12`) instead of `p·15823` (about `3.37e13`).
  The anchor-reserve observation is due to the math lane (feedback `83b8bc14`).
* `FarBound`: overhead `≥ 2400` and `deg E ≥ 2864`. This is the far count with the CRT divisor
  taken at any height `d` with `overhead ≤ d ≤ deg E` (see `Far6984Chart.of_family_at`).

The fallback `mark_bound_plain` uses plain overhead windows `[1,2399]`, `[2400,2863]` and
`[2864,34027]` with the full reserve.
-/

namespace Koala6984.Closing

open P1 (K I Words ModelAt FamilyAt)

abbrev A : ℕ := 179594
abbrev H : ℕ := 34027
abbrev rankFee : ℕ := 72501547844213
abbrev anchorFee : ℕ := 72501548125891

theorem rankFee_eq : (179594 - 131072) + 2130706433 * H = rankFee := by decide
theorem anchorFee_eq : 2130706433 * H + 2 * H + 262144 + 2 = anchorFee := by decide

/-- Rank step followed by anchoring, with the book left in amplitude-degree form. -/
def AnchorStep : Prop :=
  ∀ (u : Words) (Γ : Finset K), (∀ γ ∈ Γ, Nonempty (P1.BadMarkAt A u γ)) →
    Γ.card ≤ 274891526078630700 ∨
    ∃ N : Finset K, Γ.card ≤ N.card + 72501547844213 ∧
      (N.card ≤ anchorFee ∨
        ∃ (D : Finset I) (book : Finset K) (M : ModelAt H u D) (s : ℕ),
          book ⊆ N ∧ Nonempty (FamilyAt A M (N \ book)) ∧
          M.overhead ≤ (M.E.natDegree : ℤ) - s ∧ M.E.natDegree + s ≤ 34027 ∧
          book.card ≤ 2130706433 * s + 34027 + 262144 + 1)

/-- Same shape as `Koala6979.Part01.WindowBound` with `A = 179594`, `H = 34027`. -/
def WindowBound (lo hi : ℤ) (cap : ℕ) : Prop :=
  ∀ (u : Words) (D : Finset I) (M : ModelAt H u D) (Γ : Finset K),
    FamilyAt A M Γ → lo ≤ M.overhead → M.overhead ≤ hi → Γ.card ≤ cap

theorem WindowBound.mono {lo hi : ℤ} {c d : ℕ} (hw : WindowBound lo hi c)
    (hcd : c ≤ d) : WindowBound lo hi d :=
  fun u D M Γ F hlo hhi => (hw u D M Γ F hlo hhi).trans hcd

/-- Middle models whose pole polynomial `E` has degree at most 2863. -/
def MidBound (cap : ℕ) : Prop :=
  ∀ (u : Words) (D : Finset I) (M : ModelAt H u D) (Γ : Finset K),
    FamilyAt A M Γ → 2400 ≤ M.overhead → M.E.natDegree ≤ 2863 → Γ.card ≤ cap

/-- All models with overhead at least 2400 whose pole polynomial has degree at least 2864. -/
def FarBound (cap : ℕ) : Prop :=
  ∀ (u : Words) (D : Finset I) (M : ModelAt H u D) (Γ : Finset K),
    FamilyAt A M Γ → 2400 ≤ M.overhead → 2864 ≤ M.E.natDegree → Γ.card ≤ cap

theorem overhead_le_degree {u : Words} {D : Finset I} (M : ModelAt H u D) :
    M.overhead ≤ (M.E.natDegree : ℤ) := by
  unfold P1.ModelAt.overhead
  omega

/-- An ordinary overhead window `[2400, 2863]` gives `MidBound`. -/
theorem MidBound.of_window {c : ℕ} (hw : WindowBound 2400 2863 c) : MidBound c := by
  intro u D M Γ F lo he
  have := overhead_le_degree M
  exact hw u D M Γ F lo (by omega)

/-- Exact budgets: `cap + (p·s + H + n + 1) + 72501547844213 = mcaCap` with `s = 17013, 495, 15829`. -/
theorem low_budget : 274782774821945686 + (2130706433 * 17013 + 34027 + 262144 + 1) + 72501547844213
    = 274891526078630700 := by decide
theorem mid_budget : 274817969830805980 + (2130706433 * 495 + 34027 + 262144 + 1) + 72501547844213
    = 274891526078630700 := by decide
theorem far_budget : 274785297578362358 + (2130706433 * 15829 + 34027 + 262144 + 1) + 72501547844213
    = 274891526078630700 := by decide
theorem list_budget : Koala6984.Profile.listCap + (2130706433 * 34027 + 34027 + 262144 + 1) + 72501547844213
    ≤ 274891526078630700 := by decide
theorem cheap_budget : anchorFee + 72501547844213 ≤ 274891526078630700 := by decide

/-- Shared conclusion of the positive-overhead branch. -/
private theorem total {Γ N book : Finset K} {s c sMax : ℕ} (hsub : book ⊆ N)
    (hN : Γ.card ≤ N.card + 72501547844213) (hC : (N \ book).card ≤ c)
    (hbook : book.card ≤ 2130706433 * s + 34027 + 262144 + 1) (hs : s ≤ sMax)
    (budget : c + (2130706433 * sMax + 34027 + 262144 + 1) + 72501547844213 ≤ 274891526078630700) :
    Γ.card ≤ 274891526078630700 := by
  have hpart : (N \ book).card + book.card = N.card := Finset.card_sdiff_add_card_eq_card hsub
  have hp : 2130706433 * s ≤ 2130706433 * sMax := Nat.mul_le_mul_left _ hs
  omega

theorem mark_bound (step : AnchorStep)
    (low : WindowBound 1 2399 274782774821945686)
    (mid : MidBound 274817969830805980)
    (far : FarBound 274785297578362358) :
    Koala6984.Protocol.MarkBound Koala6984.Protocol.mcaCap := by
  intro u Γ hΓ
  show Γ.card ≤ 274891526078630700
  rcases step u Γ hΓ with done | ⟨N, hN, small | ⟨D, book, M, s, hsub, ⟨F⟩, hover, hheight, hbook⟩⟩
  · exact done
  · exact (hN.trans (Nat.add_le_add_right small _)).trans cheap_budget
  · by_cases hw0 : M.overhead ≤ 0
    · have hL : (N \ book).card ≤ Koala6984.Profile.listCap :=
        P1.anchored_list_count Koala6984.ProfileList.scalar_list M (N \ book) F hw0
      exact total hsub hN hL hbook (sMax := 34027) (by omega) list_budget
    by_cases hlow : M.overhead ≤ 2399
    · exact total hsub hN (low u D M (N \ book) F (by omega) hlow) hbook
        (sMax := 17013) (by omega) low_budget.le
    by_cases he : M.E.natDegree ≤ 2863
    · exact total hsub hN (mid u D M (N \ book) F (by omega) he) hbook
        (sMax := 495) (by omega) mid_budget.le
    · exact total hsub hN (far u D M (N \ book) F (by omega) (by omega)) hbook
        (sMax := 15829) (by omega) far_budget.le

theorem protocol (step : AnchorStep)
    (low : WindowBound 1 2399 274782774821945686)
    (mid : MidBound 274817969830805980)
    (far : FarBound 274785297578362358) :
    ProximityPrize.Benchmark.ProtocolClaim 6984 319 1013 :=
  Koala6984.Protocol.claim_of_marks (mark_bound step low mid far)

/-- Fallback without the degree split: plain overhead windows, each with the full reserve. -/
theorem mark_bound_plain (step : AnchorStep)
    (low : WindowBound 1 2399 274782774821945686)
    (middle : WindowBound 2400 2863 274785297578362358)
    (high : WindowBound 2864 34027 274785297578362358) :
    Koala6984.Protocol.MarkBound Koala6984.Protocol.mcaCap := by
  intro u Γ hΓ
  show Γ.card ≤ 274891526078630700
  rcases step u Γ hΓ with done | ⟨N, hN, small | ⟨D, book, M, s, hsub, ⟨F⟩, hover, hheight, hbook⟩⟩
  · exact done
  · exact (hN.trans (Nat.add_le_add_right small _)).trans cheap_budget
  · by_cases hw0 : M.overhead ≤ 0
    · have hL : (N \ book).card ≤ Koala6984.Profile.listCap :=
        P1.anchored_list_count Koala6984.ProfileList.scalar_list M (N \ book) F hw0
      exact total hsub hN hL hbook (sMax := 34027) (by omega) list_budget
    by_cases hlow : M.overhead ≤ 2399
    · exact total hsub hN (low u D M (N \ book) F (by omega) hlow) hbook
        (sMax := 17013) (by omega) low_budget.le
    have hhi : M.overhead ≤ 34027 := by
      have := overhead_le_degree M
      omega
    by_cases hm : M.overhead ≤ 2863
    · exact total hsub hN (middle u D M (N \ book) F (by omega) hm) hbook
        (sMax := 15829) (by omega) far_budget.le
    · exact total hsub hN (high u D M (N \ book) F (by omega) hhi) hbook
        (sMax := 15829) (by omega) far_budget.le

#print axioms mark_bound
#print axioms protocol
#print axioms mark_bound_plain

end Koala6984.Closing
