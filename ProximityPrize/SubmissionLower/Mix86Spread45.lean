import ProximityPrize.SubmissionLower.Mix86Refine
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Koala6978.Mid80.Spread45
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

def spShape_0 : Shape := ⟨2910, 4043, 881, 491000⟩
def nodes_0 : ℕ := 742769332322304
def moment_0 : ℕ := 7372426093216

private theorem node_cap_0 : P1_7_1.nodeRows spShape_0 ≤ nodes_0 := by
  have rank := P1_7_1_2.six_nodeRows spShape_0 (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (spShape_0.m - 2 * spShape_0.J) spShape_0.J = 6 * nodes_0 := by decide
  rw [closed] at rank
  omega

private theorem pole_cap_0 : P1_7_1.groupedPoleMoment spShape_0.B spShape_0.J ≤ moment_0 :=
  _root_.ZPoleFast.certified_of_fast 4043 881 7372426093216 (by decide) (by decide +kernel)

private theorem pos_0_lo1 : KoalaRect.rectDebit 2416 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2416) * 1025352845
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179574) spShape_0.B spShape_0.J (131071 - 2416) := by decide +kernel
private theorem pos_0_hi1 : KoalaRect.rectDebit 2539 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2539) * 1025352845
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179574) spShape_0.B spShape_0.J (131071 - 2539) := by decide +kernel

private theorem from_fee_0 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179574)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179574 e a n 2416 2539) 1025352845) = true) :
    PadeCutoff.excluded 179574 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_0_lo1 pos_0_hi1

private theorem case45_7_34 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 7 34 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_8_35 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 8 35 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_9_36 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 9 36 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_10_37 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 10 37 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_11_38 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 11 38 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_12_39 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 12 39 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_13_40 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 13 40 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_14_41 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 14 41 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_15_42 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 15 42 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_16_43 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 16 43 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_17_44 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 17 44 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_18_45 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 18 45 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_23_45 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 23 45 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_24_45 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 24 45 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_25_45 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 25 45 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_26_45 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 26 45 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case45_27_45 {h : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539) :
    PadeCutoff.excluded 179574 h 45 27 45 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

theorem classify45_aux {h c amax : ℕ} (lower : 2416 ≤ h) (upper : h ≤ 2539)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179574 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 45 ≤ f.natDegree)
    (cases:∀ {f:Equation},ProjectedProduct S f → 45≤f.natDegree →
      ∀ a z:ℕ,1≤a → a≤6 → a≤z → z≤18 → (amax<a ∨ c<z) → Mix86.Blocked S 45 a z) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ amax ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) c := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 18) :
      PadeCutoff.excluded 179574 h 45 a (45 - 18 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case45_7_34 lower upper
    · exact case45_8_35 lower upper
    · exact case45_9_36 lower upper
    · exact case45_10_37 lower upper
    · exact case45_11_38 lower upper
    · exact case45_12_39 lower upper
    · exact case45_13_40 lower upper
    · exact case45_14_41 lower upper
    · exact case45_15_42 lower upper
    · exact case45_16_43 lower upper
    · exact case45_17_44 lower upper
    · exact case45_18_45 lower upper
  have right (a : ℕ) (lo : 23 ≤ a) (hi : a ≤ 27) :
      PadeCutoff.excluded 179574 h 45 a 45 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case45_23_45 lower upper
    · exact case45_24_45 lower upper
    · exact case45_25_45 lower upper
    · exact case45_26_45 lower upper
    · exact case45_27_45 lower upper
  have fits : TerminalBanks.inside spShape_0 shape := by unfold TerminalBanks.inside; decide
  have width : spShape_0.B * (131071 - h) ≤ spShape_0.m * 179574 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    Mix86.counted_packet (A:=179574) (e:=45) (c':=18) (amax':=6) (c:=c) (amax:=amax)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap_0 pole_cap_0 S live geo pass (by decide) (by decide) left
      (fun a h1 h2 => right a (by omega) (by omega)) cases
  · exact (Nat.not_lt_of_ge (deg.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

end Koala6978.Mid80.Spread45
