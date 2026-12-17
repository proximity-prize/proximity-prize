import ProximityPrize.SubmissionLower.Anchor25QLocal

namespace Koala7000.Anchor25Q

open K1 (K)
open K1_14 (L)
open Koala6971.Order2 (Source2 evalAt2)
open Koala7000.TriNodeRank (TriRectAmbient)

/-- Terminal partners needed by the 70.04 ladder, with a single rectangle across all six windows. -/
def QuotientPartner7004 : Prop := ∀ {u del} (M : P1.ModelAt 34415 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179400 M Γ)
    (hlo : 1641 ≤ M.overhead) (hhi : M.overhead ≤ 3290)
    {θ : Source2} (hθ1 : IsOnePole θ) (hprim : IsPrimitiveX θ)
    (hirr : Irreducible (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ)))
    (hd : (exactCaps (131071 + M.overhead.toNat) θ).1 ≤ 25)
    (hr : (exactCaps (131071 + M.overhead.toNat) θ).2.1 ≤ 8)
    (hh_pos : 1 ≤ (exactCaps (131071 + M.overhead.toNat) θ).2.2.1)
    (hh : (exactCaps (131071 + M.overhead.toNat) θ).2.2.1 ≤ 3)
    (ha_pos : 1 ≤ (exactCaps (131071 + M.overhead.toNat) θ).2.2.2.1)
    (ha : (exactCaps (131071 + M.overhead.toNat) θ).2.2.2.1 ≤ 3220)
    (hH : (exactCaps (131071 + M.overhead.toNat) θ).2.2.2.2 ≤ 3480227),
    ∃ G E : Source2,
      IsOnePole G ∧ IsOnePole E ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 G)) ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 E)) ∧
      G ∈ TriRectAmbient 276 82 82 34 8000000 0 ∧
      E ∈ TriRectAmbient 25 8 8 3 3220 0 ∧
      ∀ γ ∈ Γ, evalAt2 θ (M.label γ) (F.scalar γ) = 0 →
        evalAt2 G (M.label γ) (F.scalar γ) = 0 ∨ evalAt2 E (M.label γ) (F.scalar γ) = 0

end Koala7000.Anchor25Q
