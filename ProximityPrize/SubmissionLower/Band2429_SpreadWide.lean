import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Koala6978.Band2429.SpreadWide
open Finset Polynomial
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open scoped Classical

def shape : Shape := ⟨2978, 4145, 900, 530820⟩
abbrev box := SpreadCatalogue.box
def nodes : ℕ := 794969684312064
def moment : ℕ := 8121946626507

private theorem node_cap : P1_7_1.nodeRows shape ≤ nodes := by
  have rank := P1_7_1_2.six_nodeRows shape (by decide) (by decide)
  have closed : 262144*P1_7_1_2.sixPerNode (shape.m-2*shape.J) shape.J = 6*nodes := by decide
  rw [closed] at rank
  omega

private theorem pole_cap : P1_7_1.groupedPoleMoment shape.B shape.J ≤ moment :=
  _root_.ZPoleFast.certified_of_fast 4145 900 8121946626507 (by decide) (by decide +kernel)

private theorem from_fee {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2*131071*SpreadInterval.maxOrder shape e < shape.m*179643)
    (cost : SpreadInterval.costSum shape 179643 e a n 2449 2753 ≤ 1276559086) :
    PadeCutoff.excluded 179643 h e a n shape box nodes moment := by
  apply SpreadInterval.excluded (by decide) lower upper (by decide) (by decide)
    ap ep (by decide) full
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;>
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _).trans_lt <;>
    decide +kernel

private theorem case23_8_21 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 23 8 21 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case23_9_22 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 23 9 22 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case23_10_23 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 23 10 23 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case23_12_23 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 23 12 23 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case23_13_23 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 23 13 23 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case24_7_21 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 24 7 21 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case24_8_22 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 24 8 22 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case24_9_23 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 24 9 23 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case24_10_24 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 24 10 24 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case24_13_24 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 24 13 24 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case24_14_24 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 24 14 24 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case28_6_24 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 28 6 24 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case28_7_25 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 28 7 25 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case28_8_26 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 28 8 26 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case28_9_27 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 28 9 27 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case28_10_28 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 28 10 28 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case28_15_28 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 28 15 28 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case28_16_28 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 28 16 28 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case28_17_28 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 28 17 28 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case28_18_28 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 28 18 28 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case33_5_28 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 33 5 28 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case33_6_29 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 33 6 29 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case33_7_30 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 33 7 30 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case33_8_31 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 33 8 31 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case33_9_32 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 33 9 32 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case33_10_33 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 33 10 33 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case33_17_33 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 33 17 33 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case33_18_33 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 33 18 33 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case33_19_33 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 33 19 33 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case33_20_33 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 33 20 33 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case33_21_33 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 33 21 33 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case33_22_33 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 33 22 33 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case33_23_33 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 33 23 33 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_4_42 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 4 42 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_5_43 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 5 43 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_6_44 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 6 44 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_7_45 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 7 45 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_8_46 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 8 46 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_9_47 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 9 47 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_10_48 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 10 48 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_11_49 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 11 49 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_12_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 12 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_26_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 26 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_27_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 27 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_28_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 28 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_29_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 29 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_30_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 30 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_31_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 31 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_32_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 32 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_33_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 33 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_34_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 34 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_35_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 35 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_36_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 36 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_37_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 37 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

private theorem case50_38_50 {h : ℕ} (lower : 2449 ≤ h) (upper : h ≤ 2753) :
    PadeCutoff.excluded 179643 h 50 38 50 shape box nodes moment := by
  exact from_fee lower upper _ _ _ (by decide) (by decide) (by decide) (ZSpreadFast.costSum_le_of_fast (by decide +kernel))

theorem classify23 {h : ℕ} {D : PoleData h}
    (lower : 2449 ≤ h) (upper : h ≤ 2753) (Crt : CRTLift D) (word : K1.I → L)
    (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179643 SpreadCatalogue.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 23 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 7 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 10 := by
  have left (a : ℕ) (lo : 7 < a) (hi : a ≤ 10) :
      PadeCutoff.excluded 179643 h 23 a (23-10+a) shape box nodes moment := by
    interval_cases a
    · exact case23_8_21 lower upper
    · exact case23_9_22 lower upper
    · exact case23_10_23 lower upper
  have right (a : ℕ) (lo : 12 ≤ a) (hi : a ≤ 13) :
      PadeCutoff.excluded 179643 h 23 a 23 shape box nodes moment := by
    interval_cases a
    · exact case23_12_23 lower upper
    · exact case23_13_23 lower upper
  have fits : TerminalBanks.inside shape SpreadCatalogue.shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179643 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179643) (e:=23) (c:=10) (amax:=7)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

theorem classify24 {h : ℕ} {D : PoleData h}
    (lower : 2449 ≤ h) (upper : h ≤ 2753) (Crt : CRTLift D) (word : K1.I → L)
    (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179643 SpreadCatalogue.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 24 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 10 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 10) :
      PadeCutoff.excluded 179643 h 24 a (24-10+a) shape box nodes moment := by
    interval_cases a
    · exact case24_7_21 lower upper
    · exact case24_8_22 lower upper
    · exact case24_9_23 lower upper
    · exact case24_10_24 lower upper
  have right (a : ℕ) (lo : 13 ≤ a) (hi : a ≤ 14) :
      PadeCutoff.excluded 179643 h 24 a 24 shape box nodes moment := by
    interval_cases a
    · exact case24_13_24 lower upper
    · exact case24_14_24 lower upper
  have fits : TerminalBanks.inside shape SpreadCatalogue.shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179643 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179643) (e:=24) (c:=10) (amax:=6)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

theorem classify28 {h : ℕ} {D : PoleData h}
    (lower : 2449 ≤ h) (upper : h ≤ 2753) (Crt : CRTLift D) (word : K1.I → L)
    (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179643 SpreadCatalogue.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 28 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 10 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 10) :
      PadeCutoff.excluded 179643 h 28 a (28-10+a) shape box nodes moment := by
    interval_cases a
    · exact case28_6_24 lower upper
    · exact case28_7_25 lower upper
    · exact case28_8_26 lower upper
    · exact case28_9_27 lower upper
    · exact case28_10_28 lower upper
  have right (a : ℕ) (lo : 15 ≤ a) (hi : a ≤ 18) :
      PadeCutoff.excluded 179643 h 28 a 28 shape box nodes moment := by
    interval_cases a
    · exact case28_15_28 lower upper
    · exact case28_16_28 lower upper
    · exact case28_17_28 lower upper
    · exact case28_18_28 lower upper
  have fits : TerminalBanks.inside shape SpreadCatalogue.shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179643 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179643) (e:=28) (c:=10) (amax:=5)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

theorem classify33 {h : ℕ} {D : PoleData h}
    (lower : 2449 ≤ h) (upper : h ≤ 2753) (Crt : CRTLift D) (word : K1.I → L)
    (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179643 SpreadCatalogue.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 33 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 10 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 10) :
      PadeCutoff.excluded 179643 h 33 a (33-10+a) shape box nodes moment := by
    interval_cases a
    · exact case33_5_28 lower upper
    · exact case33_6_29 lower upper
    · exact case33_7_30 lower upper
    · exact case33_8_31 lower upper
    · exact case33_9_32 lower upper
    · exact case33_10_33 lower upper
  have right (a : ℕ) (lo : 17 ≤ a) (hi : a ≤ 23) :
      PadeCutoff.excluded 179643 h 33 a 33 shape box nodes moment := by
    interval_cases a
    · exact case33_17_33 lower upper
    · exact case33_18_33 lower upper
    · exact case33_19_33 lower upper
    · exact case33_20_33 lower upper
    · exact case33_21_33 lower upper
    · exact case33_22_33 lower upper
    · exact case33_23_33 lower upper
  have fits : TerminalBanks.inside shape SpreadCatalogue.shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179643 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179643) (e:=33) (c:=10) (amax:=4)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

theorem classify50 {h : ℕ} {D : PoleData h}
    (lower : 2449 ≤ h) (upper : h ≤ 2753) (Crt : CRTLift D) (word : K1.I → L)
    (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179643 SpreadCatalogue.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 50 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 3 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 12 := by
  have left (a : ℕ) (lo : 3 < a) (hi : a ≤ 12) :
      PadeCutoff.excluded 179643 h 50 a (50-12+a) shape box nodes moment := by
    interval_cases a
    · exact case50_4_42 lower upper
    · exact case50_5_43 lower upper
    · exact case50_6_44 lower upper
    · exact case50_7_45 lower upper
    · exact case50_8_46 lower upper
    · exact case50_9_47 lower upper
    · exact case50_10_48 lower upper
    · exact case50_11_49 lower upper
    · exact case50_12_50 lower upper
  have right (a : ℕ) (lo : 26 ≤ a) (hi : a ≤ 38) :
      PadeCutoff.excluded 179643 h 50 a 50 shape box nodes moment := by
    interval_cases a
    · exact case50_26_50 lower upper
    · exact case50_27_50 lower upper
    · exact case50_28_50 lower upper
    · exact case50_29_50 lower upper
    · exact case50_30_50 lower upper
    · exact case50_31_50 lower upper
    · exact case50_32_50 lower upper
    · exact case50_33_50 lower upper
    · exact case50_34_50 lower upper
    · exact case50_35_50 lower upper
    · exact case50_36_50 lower upper
    · exact case50_37_50 lower upper
    · exact case50_38_50 lower upper
  have fits : TerminalBanks.inside shape SpreadCatalogue.shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179643 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179643) (e:=50) (c:=12) (amax:=3)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

end Koala6978.Band2429.SpreadWide

namespace Koala6978.Band2429.Classification
noncomputable section
open Finset Polynomial
open K1_14 (L Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open Research6969.TransitionClassification (agreement)

/-- Band2429 classification table on `e ≥ 23` (5 bands, single `[2449, 2753]` interval):
  `b = 0`: `e = 23`      → `graphDegree ≤ 7`, `content = 10`
  `b = 1`: `24 ≤ e ≤ 27` → `graphDegree ≤ 6`, `content = 10`
  `b = 2`: `28 ≤ e ≤ 32` → `graphDegree ≤ 5`, `content = 10`
  `b = 3`: `33 ≤ e ≤ 49` → `graphDegree ≤ 4`, `content = 10`
  `b = 4`: `50 ≤ e`      → `graphDegree ≤ 3`, `content = 12` -/
def grade : Fin 5 → ℕ
  | ⟨0, _⟩ => 23
  | ⟨1, _⟩ => 24
  | ⟨2, _⟩ => 28
  | ⟨3, _⟩ => 33
  | ⟨4, _⟩ => 50

def content : Fin 5 → ℕ
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 10
  | ⟨4, _⟩ => 12

def maxGraph : Fin 5 → ℕ
  | ⟨0, _⟩ => 7
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 3

def band (e : ℕ) : Fin 5 :=
  if e < 24 then 0
  else if e < 28 then 1
  else if e < 33 then 2
  else if e < 50 then 3
  else 4

theorem lower_bound {e : ℕ} (h : 23 ≤ e) : grade (band e) ≤ e := by
  unfold band
  split_ifs <;> (change _ ≤ e; simp only [grade]; omega)

theorem classify {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2449 ≤ h) (hi : h ≤ 2753) (b : Fin 5) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word agreement SpreadCatalogue.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : grade b ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧
      G.graphDegree ≤ maxGraph b ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content b) := by
  fin_cases b
  · exact SpreadWide.classify23 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify24 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify28 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify33 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify50 lo hi Crt word S live geo pass whole (large.trans' (by decide))

theorem graph_above_twenty_two {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2449 ≤ h) (hi : h ≤ 2753) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word agreement SpreadCatalogue.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 23 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧
      G.graphDegree ≤ maxGraph (band f.natDegree) ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content (band f.natDegree)) :=
  classify Crt word lo hi (band f.natDegree) S live geo pass whole (lower_bound large)

end
end Koala6978.Band2429.Classification
