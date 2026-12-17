import ProximityPrize.SubmissionLower.IsolatedJet22JSpec

namespace Koala7000.IsolatedJet22J

open K1 (K)

/-- Core Mode 0 isolated-jet multiplier scaled by `10000`:
`ceil(10000 * max(10, 4 * (1 + e) / e^2))` where `e = 1 - 8 * k * L1 / p7000`.
Valid whenever `8 * k * L1 < p7000` (so `num = p7000 - 8 * k * L1 > 0`). -/
def jetCost7004 (k L1 : ℕ) : ℕ :=
  let num : ℕ := p7000 - 8 * k * L1
  max 100000 ((10000 * (4 * p7000 * (p7000 + num)) + num * num - 1) / (num * num))

/-- **Theorem 22.J Interface (`IsolatedJetPriceSpec7004`):**
For every anchored model/family `(M, F)` at `T = 179400` with `1641 ≤ M.overhead ≤ 3290`,
every generically isolated non-vertical nonconstant-value curve `C` satisfying `IsolatedCurve22J`,
and every subset `Γ_C ⊆ Γ` of shifts whose assigned jet points lie on `C`,
`10000 * Γ_C.card ≤ jetCost7004 (131071 + M.overhead.toNat) L0.1 * deg3Cap C L0`. -/
def IsolatedJetPriceSpec7004 : Prop :=
  ∀ {u del} (M : P1.ModelAt 34415 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179400 M Γ),
    1641 ≤ M.overhead → M.overhead ≤ 3290 →
    ∀ (L0 : ℕ × ℕ × ℕ) (C : Ideal Poly4),
      IsolatedCurve22J (131071 + M.overhead.toNat) L0 C →
      ∀ (Γ_C : Finset K),
        Γ_C ⊆ Γ →
        (∀ γ ∈ Γ_C, ∀ f ∈ C, MvPolynomial.aeval (jetPoint M F γ) f = 0) →
        ((10000 * Γ_C.card : ℕ) : ℚ) ≤
          (jetCost7004 (131071 + M.overhead.toNat) L0.1 : ℚ) * deg3Cap C L0


end Koala7000.IsolatedJet22J
