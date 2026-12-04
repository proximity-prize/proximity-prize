import ProximityPrize.SubmissionLower.Layer6971HeightFactors
import ProximityPrize.SubmissionLower.Layer6971LayerBanks

set_option Elab.async false
namespace Koala6971.LayerPairs
noncomputable section
open K1 K1_13
open K1_13_4 hiding firstCut secondCut mixedWeight CommonPair
open HeightContact
open Low6969Fat (Messages71)
open scoped Polynomial BigOperators

def HasPair {Γ s} (P : PoleData Γ s) (h a b : ℕ) : Prop :=
  ∃ F G : GenericRow, Nonempty (Low6969Fat.CommonPair F G) ∧
    ∀ γ ∈ Γ, OrderAtHeight h F (inclConst (P.z γ)) (trajectory (extend (s γ))) a ∧
      OrderAtHeight h G (inclConst (P.z γ)) (trajectory (extend (s γ))) b

theorem of_banks {Γ s} {w : I → K} (P : PoleData Γ s) (L : ResidueChart P)
    (msgs : Messages71 w Γ s) (cfg : HeightFactors.Profile)
    (hh : P.H.natDegree ≤ cfg.height) (cut a b : ℕ)
    (hf : Low6969Fat.HasRank27 w P L firstBox cut 1)
    (hg : Low6969Fat.HasRank27 w P L secondBox cfg.cut cfg.rank)
    (ha : cut + a ≤ 5000 * 179720) (hb : cfg.cut + b ≤ 5000 * 179720) : HasPair P cfg.height a b := by
  obtain ⟨f, ind, memb⟩ := hf
  let i : Fin 1 := 0
  have src := memb i
  obtain ⟨G, hG, common⟩ := HeightFactors.select cfg w Γ s P L (f i) (ind.ne_zero i)
    ⟨src.1.1, src.2⟩ hg
  exact ⟨toGeneric (f i), toGeneric G, common, fun γ hγ =>
    ⟨source_order K1_13_4_3_2.proof msgs P L src.1 hγ hh ha,
     filtered_order msgs P L hh hb G hG hγ⟩⟩

def cfg2308 : HeightFactors.Profile :=
  ⟨2308, 896522733, 701633376270259949101, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem at2308 {Γ s w} (P : PoleData Γ s) (msgs : Messages71 w Γ s) (hh : P.H.natDegree ≤ 2308) :
    HasPair P 2308 4437929 2077267 := by
  obtain ⟨L⟩ := K1_13_4_1.proof Γ s P
  exact of_banks P L msgs cfg2308 hh 894162071 _ _
    (TrimBank.firstLayer2308 w P L hh) (TrimBank.secondLayer2308 w P L hh) (by decide) (by decide)

def cfg2329 : HeightFactors.Profile :=
  ⟨2329, 896554467, 708017388792649662676, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem at2329 {Γ s w} (P : PoleData Γ s) (msgs : Messages71 w Γ s) (hh : P.H.natDegree ≤ 2329) :
    HasPair P 2329 4427663 2045533 := by
  obtain ⟨L⟩ := K1_13_4_1.proof Γ s P
  exact of_banks P L msgs cfg2329 hh 894172337 _ _
    (TrimBank.firstLayer2329 w P L hh) (TrimBank.secondLayer2329 w P L hh) (by decide) (by decide)

def cfg2579 : HeightFactors.Profile :=
  ⟨2579, 896932242, 784017537868717681426, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem at2579 {Γ s w} (P : PoleData Γ s) (msgs : Messages71 w Γ s) (hh : P.H.natDegree ≤ 2579) :
    HasPair P 2579 4305441 1667758 := by
  obtain ⟨L⟩ := K1_13_4_1.proof Γ s P
  exact of_banks P L msgs cfg2579 hh 894294559 _ _
    (TrimBank.firstLayer2579 w P L hh) (TrimBank.secondLayer2579 w P L hh) (by decide) (by decide)

end
end Koala6971.LayerPairs
