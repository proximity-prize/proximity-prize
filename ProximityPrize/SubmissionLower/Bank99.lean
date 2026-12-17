import ProximityPrize.SubmissionLower.Link09Height
import ProximityPrize.SubmissionLower.Contact99
import ProximityPrize.SubmissionLower.Join2411Cert6993

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Koala6980.Height2415
section Banks2415
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open Koala6993.TrimBank

theorem firstLayer2415 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 2411) :
    Low6993Fat.HasRank27 w P L (Bank.first).box 900099654 1 := by
  let h := P.H.natDegree
  let loss := 901105589 + 18 * h - 900099654
  have room : loss ≤ P0_9_4_1_5032.rawBase .first + 2300 * h := by
    change 901105589 + 18 * h - 900099654 ≤ 11264571 + 2300 * h
    omega
  let W : Window .first h := ⟨loss, 10690, by decide, room⟩
  have rwBase : P0_9_4_1_5032.rawBase .first + 2300 * h - W.loss = 900099654 - 889841018 + 2282 * h := by
    change 11264571 + 2300 * h - (901105589 + 18 * h - 900099654) = _
    omega
  apply layer_physical .first w P L W 18 900099654 1 0 (by decide) (by decide) (by dsimp [W]; decide)
  · change 901105589 + 9089 * h - (901105589 + 18 * h - 900099654) ≤ 900099654 + 9071 * h
    omega
  · change 1 + 262144 * ((10690 + 1) * 10861223999654) + h * Koala6971.LayerCard.cost (Bank.first).box 18 10690 0 ≤
      (10690 + 1) * moment 6789 (P0_9_4_1_5032.rawBase .first + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase, layerFee6789, affine6789]
    exact Koala6993.BankTaxChecks2411.firstLayer_arith_2411 h hh

open Koala6993.HeightFactors
abbrev req99 (i : ℕ) : ℕ := Koala6993.BankTaxChecks2411.req99 i
abbrev rhs99 (i : ℕ) : ℕ := Koala6993.BankTaxChecks2411.rhs99_2411 i
abbrev cut99 (i : ℕ) : ℕ := Koala6993.BankTaxChecks2411.cut99_2411 i

def plan99 (cut charge : ℕ) : Profile :=
  ⟨2411, cut, 7233 * charge + 1, charge, by decide, Nat.lt_succ_self _⟩

abbrev main99 (i : ℕ) := plan99 (cut99 i) (req99 i)

abbrev Accepted (cut charge : ℕ) : Prop := Koala6993.BankTaxChecks2411.Accepted2411 cut charge

theorem second99 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 2411) {cut charge : ℕ} (ht : Accepted cut charge) :
    Low6993Fat.HasRank27 w P L (Bank.second).box cut (7233 * charge + 1) := by
  rcases ht with ⟨ha, hb, hc⟩
  let h := P.H.natDegree
  let loss := 904081950 + 0 * h - cut
  have room : loss ≤ P0_9_4_1_5032.rawBase .second + 2300 * h := by
    change 904081950 + 0 * h - cut ≤ 10177731 + 2300 * h
    omega
  let W : Window .second h := ⟨loss, 15205, by decide, room⟩
  have rwBase : P0_9_4_1_5032.rawBase .second + 2300 * h - W.loss = (cut - 893904219) + 2300 * h := by
    change 10177731 + 2300 * h - (904081950 + 0 * h - cut) = _
    omega
  apply layer_physical .second w P L W 0 cut (7233 * charge + 1) 0
    (by decide) (by decide) (by dsimp [W]; decide)
  · change 904081950 + 9120 * h - (904081950 + 0 * h - cut) ≤ cut + 9120 * h
    omega
  · change (7233 * charge + 1) + 262144 * ((15205 + 1) * 10861479166272) +
        h * Koala6971.LayerCard.cost (Bank.second).box 0 15205 0 ≤
      (15205 + 1) * moment 6820 (P0_9_4_1_5032.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase, layerFee6820, affine6820]
    change h ≤ 2411 at hh
    linarith only [hh, hc]

theorem mainRank99 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 2411) (i : ℕ) :
    Low6993Fat.HasRank27 w P L secondBox (main99 i).cut (main99 i).rank := by
  apply second99 w P L hh (cut := cut99 i) (charge := req99 i)
  by_cases hi : i < 6
  · exact Koala6993.BankTaxChecks2411.main_accepted_2411 ⟨i, hi⟩
  · have h0 : cut99 i = cut99 0 ∧ req99 i = req99 0 := by
      unfold cut99 req99 Koala6993.BankTaxChecks2411.cut99_2411
        Koala6993.BankTaxChecks2411.rhs99_2411 Koala6993.BankTaxChecks2411.req99
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      have h3 : i ≠ 3 := by omega
      have h4 : i ≠ 4 := by omega
      have h5 : i ≠ 5 := by omega
      simp [h1, h2, h3, h4, h5]
    rw [h0.1, h0.2]
    exact Koala6993.BankTaxChecks2411.main_accepted_2411 ⟨0, by decide⟩

theorem shrink99 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (i : ℕ)
    (f : GenericRow) (h : Forced99 (main99 0) (w := w) (L := L) f) :
    Forced99 (main99 i) (w := w) (L := L) f := by
  have hc : cut99 i ≤ cut99 0 := by
    by_cases hi : i < 6
    · exact Koala6993.BankTaxChecks2411.cut99_le_0 ⟨i, hi⟩
    · unfold cut99 Koala6993.BankTaxChecks2411.cut99_2411
        Koala6993.BankTaxChecks2411.rhs99_2411
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      have h3 : i ≠ 3 := by omega
      have h4 : i ≠ 4 := by omega
      have h5 : i ≠ 5 := by omega
      simp [h1, h2, h3, h4, h5]
  intro Q hQ
  apply h
  refine Submodule.span_mono (s := _) ?_ hQ
  rintro T ⟨t, F, a, hF, ht, rfl⟩
  exact ⟨t, F, a, hF, ht.trans hc, rfl⟩

end
end Banks2415
end Koala6980.Height2415
