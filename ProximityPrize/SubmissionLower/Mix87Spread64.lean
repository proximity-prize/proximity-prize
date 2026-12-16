import ProximityPrize.SubmissionLower.Mix86Refine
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

def spShape_0 : Shape := ⟨2978, 4145, 897, 491000⟩
def nodes_0 : ℕ := 792951140909056
def moment_0 : ℕ := 8100830270584

private theorem node_cap_0 : P1_7_1.nodeRows spShape_0 ≤ nodes_0 := by
  have rank := P1_7_1_2.six_nodeRows spShape_0 (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (spShape_0.m - 2 * spShape_0.J) spShape_0.J = 6 * nodes_0 := by decide
  rw [closed] at rank
  omega

private theorem pole_cap_0 : P1_7_1.groupedPoleMoment spShape_0.B spShape_0.J ≤ moment_0 :=
  _root_.ZPoleFast.certified_of_fast 4145 897 8100830270584 (by decide) (by decide +kernel)

private theorem pos_0_lo1 : KoalaRect.rectDebit 2414 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2414) * 1071499143
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179565) spShape_0.B spShape_0.J (131071 - 2414) := by decide +kernel
private theorem pos_0_hi1 : KoalaRect.rectDebit 2559 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2559) * 1071499143
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179565) spShape_0.B spShape_0.J (131071 - 2559) := by decide +kernel

private theorem from_fee_0 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179565)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179565 e a n 2414 2559) 1071499143) = true) :
    PadeCutoff.excluded 179565 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_0_lo1 pos_0_hi1

private theorem case64_6_47 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 6 47 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_7_48 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 7 48 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_8_49 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 8 49 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_9_50 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 9 50 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_10_51 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 10 51 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_11_52 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 11 52 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_12_53 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 12 53 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_13_54 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 13 54 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_14_55 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 14 55 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_15_56 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 15 56 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_16_57 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 16 57 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_17_58 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 17 58 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_18_59 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 18 59 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_19_60 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 19 60 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_20_61 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 20 61 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_21_62 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 21 62 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_22_63 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 22 63 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_23_64 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 23 64 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_33_64 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 33 64 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_34_64 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 34 64 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_35_64 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 35 64 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_36_64 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 36 64 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_37_64 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 37 64 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_38_64 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 38 64 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_39_64 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 39 64 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_40_64 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 40 64 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case64_41_64 {h : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559) :
    PadeCutoff.excluded 179565 h 64 41 64 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

theorem classify64_aux {h c amax : ℕ} (lower : 2414 ≤ h) (upper : h ≤ 2559)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179565 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 64 ≤ f.natDegree)
    (cases:∀ {f:Equation},ProjectedProduct S f → 64≤f.natDegree →
      ∀ a z:ℕ,1≤a → a≤5 → a≤z → z≤23 → (amax<a ∨ c<z) → Mix86.Blocked S 64 a z) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ amax ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) c := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 23) :
      PadeCutoff.excluded 179565 h 64 a (64 - 23 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case64_6_47 lower upper
    · exact case64_7_48 lower upper
    · exact case64_8_49 lower upper
    · exact case64_9_50 lower upper
    · exact case64_10_51 lower upper
    · exact case64_11_52 lower upper
    · exact case64_12_53 lower upper
    · exact case64_13_54 lower upper
    · exact case64_14_55 lower upper
    · exact case64_15_56 lower upper
    · exact case64_16_57 lower upper
    · exact case64_17_58 lower upper
    · exact case64_18_59 lower upper
    · exact case64_19_60 lower upper
    · exact case64_20_61 lower upper
    · exact case64_21_62 lower upper
    · exact case64_22_63 lower upper
    · exact case64_23_64 lower upper
  have right (a : ℕ) (lo : 33 ≤ a) (hi : a ≤ 41) :
      PadeCutoff.excluded 179565 h 64 a 64 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case64_33_64 lower upper
    · exact case64_34_64 lower upper
    · exact case64_35_64 lower upper
    · exact case64_36_64 lower upper
    · exact case64_37_64 lower upper
    · exact case64_38_64 lower upper
    · exact case64_39_64 lower upper
    · exact case64_40_64 lower upper
    · exact case64_41_64 lower upper
  have fits : TerminalBanks.inside spShape_0 shape := by unfold TerminalBanks.inside; decide
  have width : spShape_0.B * (131071 - h) ≤ spShape_0.m * 179565 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    Mix86.counted_packet (A:=179565) (e:=64) (c':=23) (amax':=5) (c:=c) (amax:=amax)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap_0 pole_cap_0 S live geo pass (by decide) (by decide) left
      (fun a h1 h2 => right a (by omega) (by omega)) cases
  · exact (Nat.not_lt_of_ge (deg.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

end Koala6978.Mid80.Spread64
