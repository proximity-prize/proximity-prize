import ProximityPrize.SubmissionLower.Mix86Refine
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Koala6978.Mid80.Spread52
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

private theorem pos_0_lo1 : KoalaRect.rectDebit 2404 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2404) * 1019163673
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179545) spShape_0.B spShape_0.J (131071 - 2404) := by decide +kernel
private theorem pos_0_hi1 : KoalaRect.rectDebit 2599 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2599) * 1019163673
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179545) spShape_0.B spShape_0.J (131071 - 2599) := by decide +kernel

private theorem from_fee_0 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179545)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179545 e a n 2404 2599) 1019163673) = true) :
    PadeCutoff.excluded 179545 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_0_lo1 pos_0_hi1

private theorem case52_11_40 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 11 40 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_12_41 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 12 41 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_13_42 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 13 42 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_14_43 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 14 43 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_15_44 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 15 44 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_16_45 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 16 45 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_17_46 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 17 46 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_18_47 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 18 47 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_19_48 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 19 48 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_20_49 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 20 49 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_21_50 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 21 50 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_22_51 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 22 51 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_23_52 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 23 52 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_27_52 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 27 52 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_28_52 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 28 52 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case52_29_52 {h : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599) :
    PadeCutoff.excluded 179545 h 52 29 52 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

theorem classify52_aux {h c amax : ℕ} (lower : 2404 ≤ h) (upper : h ≤ 2599)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179545 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 52 ≤ f.natDegree)
    (cases:∀ {f:Equation},ProjectedProduct S f → 52≤f.natDegree →
      ∀ a z:ℕ,1≤a → a≤10 → a≤z → z≤23 → (amax<a ∨ c<z) → Mix86.Blocked S 52 a z) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ amax ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) c := by
  have left (a : ℕ) (lo : 10 < a) (hi : a ≤ 23) :
      PadeCutoff.excluded 179545 h 52 a (52 - 23 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case52_11_40 lower upper
    · exact case52_12_41 lower upper
    · exact case52_13_42 lower upper
    · exact case52_14_43 lower upper
    · exact case52_15_44 lower upper
    · exact case52_16_45 lower upper
    · exact case52_17_46 lower upper
    · exact case52_18_47 lower upper
    · exact case52_19_48 lower upper
    · exact case52_20_49 lower upper
    · exact case52_21_50 lower upper
    · exact case52_22_51 lower upper
    · exact case52_23_52 lower upper
  have right (a : ℕ) (lo : 27 ≤ a) (hi : a ≤ 29) :
      PadeCutoff.excluded 179545 h 52 a 52 spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case52_27_52 lower upper
    · exact case52_28_52 lower upper
    · exact case52_29_52 lower upper
  have fits : TerminalBanks.inside spShape_0 shape := by unfold TerminalBanks.inside; decide
  have width : spShape_0.B * (131071 - h) ≤ spShape_0.m * 179545 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    Mix86.counted_packet (A:=179545) (e:=52) (c':=23) (amax':=10) (c:=c) (amax:=amax)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap_0 pole_cap_0 S live geo pass (by decide) (by decide) left
      (fun a h1 h2 => right a (by omega) (by omega)) cases
  · exact (Nat.not_lt_of_ge (deg.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

end Koala6978.Mid80.Spread52
