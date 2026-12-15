import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Koala6978.Mid80.Spread64
open Finset Polynomial
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open scoped Classical

def shape : Shape := ⟨2978, 4145, 900, 491000⟩
def box : Fin 2 → ℕ := ![245500, 245500]

theorem excluded_of_bound {s : Shape} {U : Fin 2 → ℕ} {A nodes moment lo hi bound e a n h : ℕ}
    (lp : 0 < lo) (lower : lo ≤ h) (upper : h ≤ hi) (hiD : hi < 131071) (narrow : s.J < 131071 - hi)
    (ep : 0 < e) (ap : 0 < a)
    (wide : s.B * (131071 - lo) ≤ s.m * A)
    (full : 2 * 131071 * SpreadInterval.maxOrder s e < s.m * A)
    (cost : Nat.ble (ZSpreadFast.costSumF s.m s.B s.J A e a n lo hi) bound = true)
    (hlo : KoalaRect.rectDebit lo nodes moment U + KoalaRect.area U * (2 * lo) * bound
        < KoalaRect.area U * HelperWindowPrefix.volume (s.m * A) s.B s.J (131071 - lo))
    (hhi : KoalaRect.rectDebit hi nodes moment U + KoalaRect.area U * (2 * hi) * bound
        < KoalaRect.area U * HelperWindowPrefix.volume (s.m * A) s.B s.J (131071 - hi)) :
    PadeCutoff.excluded A h e a n s U nodes moment := by
  have hcost : SpreadInterval.costSum s A e a n lo hi ≤ bound := ZSpreadFast.costSum_le_of_fast cost
  apply SpreadInterval.excluded lp lower upper hiD narrow ap ep wide full
  unfold SpreadInterval.Positive; dsimp only
  exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _).trans_lt hlo,
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _).trans_lt hhi⟩

def spShape_0 : Shape := ⟨2676, 3733, 826, 491000⟩
def nodes_0 : ℕ := 586252085362688
def moment_0 : ℕ := 5423483981059

private theorem node_cap_0 : P1_7_1.nodeRows spShape_0 ≤ nodes_0 := by
  have rank := P1_7_1_2.six_nodeRows spShape_0 (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (spShape_0.m - 2 * spShape_0.J) spShape_0.J = 6 * nodes_0 := by decide
  rw [closed] at rank
  omega

private theorem pole_cap_0 : P1_7_1.groupedPoleMoment spShape_0.B spShape_0.J ≤ moment_0 :=
  _root_.ZPoleFast.certified_of_fast 3733 826 5423483981059 (by decide) (by decide +kernel)

private theorem pos_0_lo1 : KoalaRect.rectDebit 2399 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2399) * 838927266
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179594) spShape_0.B spShape_0.J (131071 - 2399) := by decide +kernel
private theorem pos_0_hi1 : KoalaRect.rectDebit 2432 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2432) * 838927266
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179594) spShape_0.B spShape_0.J (131071 - 2432) := by decide +kernel

private theorem from_fee_0 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2432) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179594)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179594 e a n 2399 2432) 838927266) = true) :
    PadeCutoff.excluded 179594 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_0_lo1 pos_0_hi1

private theorem pos_1_lo1 : KoalaRect.rectDebit 2433 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2433) * 839651617
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179594) spShape_0.B spShape_0.J (131071 - 2433) := by decide +kernel
private theorem pos_1_hi1 : KoalaRect.rectDebit 2500 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2500) * 839651617
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179594) spShape_0.B spShape_0.J (131071 - 2500) := by decide +kernel

private theorem from_fee_1 {h : ℕ} (lower : 2433 ≤ h) (upper : h ≤ 2500) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179594)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179594 e a n 2433 2500) 839651617) = true) :
    PadeCutoff.excluded 179594 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_1_lo1 pos_1_hi1

theorem classify_band_0 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) (e c amax : ℕ)
    (large : 2 ≤ e) (gap : 2 * c < e)
    (left : ∀ a, amax < a → a ≤ c → PadeCutoff.excluded 179594 h e a (e - c + a) spShape_0 box nodes_0 moment_0)
    (right : ∀ a, e + 1 - (e + 1) / 2 ≤ a → a ≤ e - c → PadeCutoff.excluded 179594 h e a e spShape_0 box nodes_0 moment_0)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179594 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : e ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ amax ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) c := by
  have fits : TerminalBanks.inside spShape_0 shape := by unfold TerminalBanks.inside; decide
  have width : spShape_0.B * (131071 - h) ≤ spShape_0.m * 179594 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179594) (e:=e) (c:=c) (amax:=amax)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap_0 pole_cap_0 S live geo pass large gap left right
  · exact (Nat.not_lt_of_ge (deg.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

private theorem case64_5_48 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 5 48 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_6_49 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 6 49 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_7_50 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 7 50 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_8_51 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 8 51 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_9_52 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 9 52 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_10_53 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 10 53 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_11_54 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 11 54 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_12_55 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 12 55 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_13_56 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 13 56 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_14_57 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 14 57 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_15_58 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 15 58 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_16_59 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 16 59 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_17_60 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 17 60 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_18_61 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 18 61 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_19_62 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 19 62 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_20_63 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 20 63 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_21_64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 21 64 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_32_64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 32 64 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_33_64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 33 64 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_34_64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 34 64 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_35_64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 35 64 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_36_64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 36 64 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_37_64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 37 64 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_38_64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 38 64 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_39_64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 39 64 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_40_64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 40 64 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_41_64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 41 64 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_42_64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 42 64 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
private theorem case64_43_64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500) :
    PadeCutoff.excluded 179594 h 64 43 64 spShape_0 box nodes_0 moment_0 := by
  by_cases h0 : h ≤ 2432
  · exact from_fee_0 lower h0 _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
  · exact from_fee_1 (by omega) upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)
theorem classify64 {h : ℕ} (lower : 2399 ≤ h) (upper : h ≤ 2500)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179594 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 64 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 21 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 21) :
      PadeCutoff.excluded 179594 h 64 a (64 - 21 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case64_5_48 lower upper
    · exact case64_6_49 lower upper
    · exact case64_7_50 lower upper
    · exact case64_8_51 lower upper
    · exact case64_9_52 lower upper
    · exact case64_10_53 lower upper
    · exact case64_11_54 lower upper
    · exact case64_12_55 lower upper
    · exact case64_13_56 lower upper
    · exact case64_14_57 lower upper
    · exact case64_15_58 lower upper
    · exact case64_16_59 lower upper
    · exact case64_17_60 lower upper
    · exact case64_18_61 lower upper
    · exact case64_19_62 lower upper
    · exact case64_20_63 lower upper
    · exact case64_21_64 lower upper
  have right (a : ℕ) (lo : 32 ≤ a) (hi : a ≤ 43) :
      PadeCutoff.excluded 179594 h 64 a 64 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case64_32_64 lower upper
    · exact case64_33_64 lower upper
    · exact case64_34_64 lower upper
    · exact case64_35_64 lower upper
    · exact case64_36_64 lower upper
    · exact case64_37_64 lower upper
    · exact case64_38_64 lower upper
    · exact case64_39_64 lower upper
    · exact case64_40_64 lower upper
    · exact case64_41_64 lower upper
    · exact case64_42_64 lower upper
    · exact case64_43_64 lower upper
  exact classify_band_0 lower upper 64 21 4 (by decide) (by decide) left
    (fun a h1 h2 => right a (by omega) (by omega)) Crt word S live geo pass whole deg

end Koala6978.Mid80.Spread64
