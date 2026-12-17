import ProximityPrize.SubmissionLower.Link09Height
import ProximityPrize.SubmissionLower.Contact99
import ProximityPrize.SubmissionLower.Join2403Cert6994

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.94 (`A = 179,497`,
`H = 34,221`, `h ≤ 2403`, `g = 48428`, `M = 5160`, `B = (7003, 7025)`, `U = (10690, 15205)`).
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
    (hh : P.H.natDegree ≤ 2403) :
    Low6993Fat.HasRank27 w P L P0_9_4_1_5032.box1 923017379 1 := by
  let h := P.H.natDegree
  let loss := 923017379 + 18 * h - 923017379
  have room : loss ≤ P0_9_4_1_5032.rawBase .first + 2300 * h := by
    change 923017379 + 18 * h - 923017379 ≤ 5127167 + 2300 * h
    omega
  let W : Window .first h := ⟨loss, 10690, by decide, room⟩
  have rwBase : P0_9_4_1_5032.rawBase .first + 2300 * h - W.loss = 5127167 + 2282 * h := by
    change 5127167 + 2300 * h - (923017379 + 18 * h - 923017379) = _
    omega
  apply layer_physical .first w P L W 18 923017379 1 0 (by decide) (by decide) (by dsimp [W]; decide)
  · change 923017379 + 9303 * h - (923017379 + 18 * h - 923017379) ≤ 923017379 + 9285 * h
    omega
  · change 1 + 262144 * ((10690 + 1) * 11531056910289) + h * Koala6971.LayerCard.cost P0_9_4_1_5032.box1 18 10690 0 ≤
      (10690 + 1) * moment 7003 (P0_9_4_1_5032.rawBase .first + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase, layerFee6789, affine6789]
    exact Koala6994.BankTaxChecks2403.firstLayer_arith_2403 h hh

open Koala6993.HeightFactors
abbrev req99 (i : ℕ) : ℕ := Koala6994.BankTaxChecks2403.req99 i
abbrev rhs99 (i : ℕ) : ℕ := Koala6994.BankTaxChecks2403.rhs99_2403 i
abbrev cut99 (i : ℕ) : ℕ := Koala6994.BankTaxChecks2403.cut99_2403 i

def plan99 (cut charge : ℕ) : Profile :=
  ⟨2403, cut, 7209 * charge + 1, charge, by decide, Nat.lt_succ_self _⟩

abbrev main99 (i : ℕ) := plan99 (cut99 i) (req99 i)

abbrev Accepted (cut charge : ℕ) : Prop := Koala6994.BankTaxChecks2403.Accepted2403 cut charge

theorem second99 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 2403) {cut charge : ℕ} (ht : Accepted cut charge) :
    Low6993Fat.HasRank27 w P L P0_9_4_1_5032.box2 cut (7209 * charge + 1) := by
  rcases ht with ⟨ha, hb, hc⟩
  let h := P.H.natDegree
  let loss := 926204520 + 0 * h - cut
  have room : loss ≤ P0_9_4_1_5032.rawBase .second + 2300 * h := by
    change 926204520 + 0 * h - cut ≤ 5430746 + 2300 * h
    omega
  let W : Window .second h := ⟨loss, 15205, by decide, room⟩
  have rwBase : P0_9_4_1_5032.rawBase .second + 2300 * h - W.loss = (cut - 920773774) + 2300 * h := by
    change 5430746 + 2300 * h - (926204520 + 0 * h - cut) = _
    omega
  apply layer_physical .second w P L W 0 cut (7209 * charge + 1) 0
    (by decide) (by decide) (by dsimp [W]; decide)
  · change 926204520 + 9325 * h - (926204520 + 0 * h - cut) ≤ cut + 9325 * h
    omega
  · change (7209 * charge + 1) + 262144 * ((15205 + 1) * 11531166503735) +
        h * Koala6971.LayerCard.cost P0_9_4_1_5032.box2 0 15205 0 ≤
      (15205 + 1) * moment 7025 (P0_9_4_1_5032.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase, layerFee6820, affine6820]
    change h ≤ 2403 at hh
    linarith only [hh, hc]

theorem mainRank99 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 2403) (i : ℕ) :
    Low6993Fat.HasRank27 w P L Low93Node5032.box2 (main99 i).cut (main99 i).rank := by
  apply second99 w P L hh (cut := cut99 i) (charge := req99 i)
  by_cases hi : i < 6
  · exact Koala6994.BankTaxChecks2403.main_accepted_2403 ⟨i, hi⟩
  · have h0 : cut99 i = cut99 0 ∧ req99 i = req99 0 := by
      unfold cut99 req99 Koala6994.BankTaxChecks2403.cut99_2403
        Koala6994.BankTaxChecks2403.rhs99_2403 Koala6994.BankTaxChecks2403.req99
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      have h3 : i ≠ 3 := by omega
      have h4 : i ≠ 4 := by omega
      have h5 : i ≠ 5 := by omega
      simp [h1, h2, h3, h4, h5]
    rw [h0.1, h0.2]
    exact Koala6994.BankTaxChecks2403.main_accepted_2403 ⟨0, by decide⟩

theorem shrink99 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P) (i : ℕ)
    (f : GenericRow) (h : Forced99 (main99 0) (w := w) (L := L) f) :
    Forced99 (main99 i) (w := w) (L := L) f := by
  have hc : cut99 i ≤ cut99 0 := by
    by_cases hi : i < 6
    · exact Koala6994.BankTaxChecks2403.cut99_le_0 ⟨i, hi⟩
    · unfold cut99 Koala6994.BankTaxChecks2403.cut99_2403
        Koala6994.BankTaxChecks2403.rhs99_2403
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
