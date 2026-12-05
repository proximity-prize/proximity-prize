import ProximityPrize.SubmissionLower.Z6969Pack0836

set_option Elab.async false
set_option autoImplicit true
set_option Elab.async false
namespace Low6969Fat
noncomputable section
open K1 K1_13
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight Necessary MixedOrder PairOrders CommonPair
open scoped Polynomial BigOperators

abbrev fo71 : ℕ := 3925818
abbrev go71 : ℕ := 1765862
def Pair71 (F G : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) : Prop :=
  MixedOrder F z y fo71 ∧ MixedOrder G z y go71
structure Messages71 (w : I → K) (Γ : Finset K) (s : K → (Polynomial K)) : Prop where
  hits : ∀ γ ∈ Γ, ∃ T : Finset I, 179720 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i
def pairContacts71 : Prop :=
  ∀ w Γ s, Messages71 w Γ s →
    ∀ (P : PoleData Γ s) (L : ResidueChart P), P.H.natDegree ≤ 2307 →
      (∀ F, Source27 w P L firstBox firstCut F → ∀ γ ∈ Γ,
        MixedOrder (toGeneric F) (inclConst (P.z γ)) (trajectory (extend (s γ))) fo71) ∧
      (∀ G ∈ Necessary w P L, ∀ γ ∈ Γ,
        MixedOrder (toGeneric G) (inclConst (P.z γ)) (trajectory (extend (s γ))) go71)

abbrev fatOrder71 : ℕ := 20585
def Holds71 (E : FatEquations) (S : (Polynomial K1_13.Geom)) : Prop :=
  K1_13.atJet E.common S = 0 ∨ K1_13.OrderAt E.residual S fatOrder71

def Equations71 : Prop :=
  ∀ (w : I → K) (Γ : Finset K) (s : K → (Polynomial K)),
    (∀ γ ∈ Γ, (s γ).natDegree ≤ 133378) →
    (∀ γ ∈ Γ, ∃ T : Finset I, 179720 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i) →
    ∀ P : K1_13.PoleData Γ s, P.H.natDegree ≤ 2307 →
    ∃ (book : Finset K1.K) (E : FatEquations), book.card ≤ 59600 ∧
      ∀ γ ∈ Γ, γ ∉ book → Holds71 E (K1_13.extend (s γ))
end
end Low6969Fat
