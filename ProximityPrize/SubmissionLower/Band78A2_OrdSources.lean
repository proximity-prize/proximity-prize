import ProximityPrize.SubmissionLower.Band78_OrdCoreS2
import ProximityPrize.SubmissionLower.Band78A2_O2Small
import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band78A2.OrdSources
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open K1_14 (Shape)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryRouteS2 (Done Region order2_small)
open Koala6978.ShaveS2Core (dueS2_zero_seed)
open Koala6978.Band78A2.O2Small (smallCap seed_zero_card_le)

abbrev env : Shape := ⟨2978, 4145, 900, 228000⟩
abbrev target : ℕ := 274794849129942271

private theorem bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega, ZPoleFast.certified_of_fast b j P jb pole, small⟩

private theorem bank_2206_3067_666 (u : ℕ) : P3_7_1.BankOK ⟨⟨2206, 3067, 666, u⟩, 323067985788928, 2436463767540⟩ :=
  bank_ok 2206 3067 666 u 323067985788928 2436463767540 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2444_3398_738 (u : ℕ) : P3_7_1.BankOK ⟨⟨2444, 3398, 738, u⟩, 439294328832000, 3670615313993⟩ :=
  bank_ok 2444 3398 738 u 439294328832000 3670615313993 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2683_3730_810 (u : ℕ) : P3_7_1.BankOK ⟨⟨2683, 3730, 810, u⟩, 580991232507904, 5327712175637⟩ :=
  bank_ok 2683 3730 810 u 580991232507904 5327712175637 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2913_4045_897 (u : ℕ) : P3_7_1.BankOK ⟨⟨2913, 4045, 897, u⟩, 754736031072256, 7488345307134⟩ :=
  bank_ok 2913 4045 897 u 754736031072256 7488345307134 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def order2Check (m : JointLedger.Book) (mWidY g eLo ct a sHi : ℕ) : Bool :=
  let off := ct - a
  decide (ct < eLo ∧ 3 ≤ g ∧ off < 64 ∧ (2 * off - 1) * m.seedMass < K1.p) &&
  decide (dueS2_zero_seed m mWidY g off eLo g true (smallCap a sHi : ℕ) 0 ≤ target)

theorem o2_seg {m : JointLedger.Book} {mWidY g eLo eHi ct a sLo sHi : ℕ}
    (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ sHi) (hs55 : sHi ≤ 55)
    (hok : order2Check m mWidY g eLo ct a sHi = true) :
    Done env 2385 2387 target m mWidY g ⟨eLo, eHi, ct, a, sLo, some sHi⟩ := by
  simp only [order2Check, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hthresh, hgc, hoffSmall, hoffChar⟩, hpaid⟩ := hok
  refine order2_small hthresh hgc hoffSmall hoffChar hpaid ?_
  intro x hx T hsub hzeros
  obtain ⟨_, _, _, hdeg, _, hupS⟩ := hx
  have hnoPole : ∀ j i, (x.poles.block j).eval (K1_14_1.nodeL i) ≠ 0 := by
    intro j i h0; apply x.nodes i
    have hmul : K1_14_1.poleProduct x.poles = x.poles.block 0 * x.poles.block 1 := rfl
    rw [hmul, Polynomial.eval_mul]; fin_cases j
    · simp [show K1_14_1.nodeL i = algebraMap K1.K K1_14.L (K1.node i) from rfl] at h0; simp [h0]
    · simp [show K1_14_1.nodeL i = algebraMap K1.K K1_14.L (K1.node i) from rfl] at h0; simp [h0]
  exact seed_zero_card_le x.family hsub x.crt x.lowHeight x.highHeight hnoPole x.residues
    ha2 ha7 hs1 hs55 (Research6969.OrdinaryCell.native_prime x.native x.primitive)
    (NativeGraphMarks.slope_degree x.native x.primitive)
    ((HelperWeightCap.native_degree x.native x.primitive).trans hdeg)
    (hupS sHi rfl) hzeros

private def req_2_16 : Request := ⟨⟨⟨2206, 3067, 666, 60000⟩, 323067985788928, 2436463767540⟩, 14, 2, 1, 257367, 19⟩
def src_2_16 : Source env 2385 2387 := .rect req_2_16 6000 ⟨bank_2206_3067_666 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_24 : Request := ⟨⟨⟨2206, 3067, 666, 60000⟩, 323067985788928, 2436463767540⟩, 18, 2, 1, 257367, 20⟩
def src_2_24 : Source env 2385 2387 := .rect req_2_24 6000 ⟨bank_2206_3067_666 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_25 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 18, 2, 1, 257367, 40⟩
def src_2_25 : Source env 2385 2387 := .tri req_2_25 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_27 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 24, 2, 1, 257367, 42⟩
def src_2_27 : Source env 2385 2387 := .tri req_2_27 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_29 : Request := ⟨⟨⟨2913, 4045, 897, 228000⟩, 754736031072256, 7488345307134⟩, 50, 2, 1, 257367, 22⟩
def src_2_29 : Source env 2385 2387 := .rect req_2_29 12000 ⟨bank_2913_4045_897 228000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_35 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 31, 2, 1, 257367, 22⟩
def src_2_35 : Source env 2385 2387 := .rect req_2_35 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_36 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 35, 2, 1, 257367, 46⟩
def src_2_36 : Source env 2385 2387 := .tri req_2_36 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_37 : Request := ⟨⟨⟨2913, 4045, 897, 28000⟩, 754736031072256, 7488345307134⟩, 30, 2, 1, 257367, 46⟩
def src_2_37 : Source env 2385 2387 := .tri req_2_37 ⟨bank_2913_4045_897 28000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_39 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 46, 2, 1, 257367, 50⟩
def src_2_39 : Source env 2385 2387 := .tri req_2_39 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_40 : Request := ⟨⟨⟨2913, 4045, 897, 28000⟩, 754736031072256, 7488345307134⟩, 40, 2, 1, 257367, 50⟩
def src_2_40 : Source env 2385 2387 := .tri req_2_40 ⟨bank_2913_4045_897 28000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_42 : Request := ⟨⟨⟨2913, 4045, 897, 228000⟩, 754736031072256, 7488345307134⟩, 73, 2, 1, 257367, 26⟩
def src_2_42 : Source env 2385 2387 := .rect req_2_42 12000 ⟨bank_2913_4045_897 228000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_47 : Request := ⟨⟨⟨2913, 4045, 897, 228000⟩, 754736031072256, 7488345307134⟩, 99, 2, 1, 257367, 32⟩
def src_2_47 : Source env 2385 2387 := .rect req_2_47 12000 ⟨bank_2913_4045_897 228000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_50 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 80, 2, 1, 257367, 32⟩
def src_2_50 : Source env 2385 2387 := .rect req_2_50 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_15 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 13, 3, 1, 386051, 34⟩
def src_3_15 : Source env 2385 2387 := .tri req_3_15 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_20 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 16, 3, 1, 386051, 35⟩
def src_3_20 : Source env 2385 2387 := .tri req_3_20 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_21 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 19, 3, 1, 386051, 36⟩
def src_3_21 : Source env 2385 2387 := .tri req_3_21 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_22 : Request := ⟨⟨⟨2913, 4045, 897, 228000⟩, 754736031072256, 7488345307134⟩, 41, 3, 1, 386051, 19⟩
def src_3_22 : Source env 2385 2387 := .rect req_3_22 12000 ⟨bank_2913_4045_897 228000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_25 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 22, 3, 1, 386051, 37⟩
def src_3_25 : Source env 2385 2387 := .tri req_3_25 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_26 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 25, 3, 1, 386051, 38⟩
def src_3_26 : Source env 2385 2387 := .tri req_3_26 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_27 : Request := ⟨⟨⟨2913, 4045, 897, 228000⟩, 754736031072256, 7488345307134⟩, 47, 3, 1, 386051, 20⟩
def src_3_27 : Source env 2385 2387 := .rect req_3_27 12000 ⟨bank_2913_4045_897 228000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_32 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 30, 3, 1, 386051, 40⟩
def src_3_32 : Source env 2385 2387 := .tri req_3_32 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_34 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 36, 3, 1, 386051, 42⟩
def src_3_34 : Source env 2385 2387 := .tri req_3_34 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_36 : Request := ⟨⟨⟨2913, 4045, 897, 228000⟩, 754736031072256, 7488345307134⟩, 59, 3, 1, 386051, 22⟩
def src_3_36 : Source env 2385 2387 := .rect req_3_36 12000 ⟨bank_2913_4045_897 228000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_41 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 46, 3, 1, 386051, 46⟩
def src_3_41 : Source env 2385 2387 := .tri req_3_41 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_45 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 55, 3, 1, 386051, 50⟩
def src_3_45 : Source env 2385 2387 := .tri req_3_45 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_49 : Request := ⟨⟨⟨2913, 4045, 897, 228000⟩, 754736031072256, 7488345307134⟩, 80, 3, 1, 386051, 26⟩
def src_3_49 : Source env 2385 2387 := .rect req_3_49 12000 ⟨bank_2913_4045_897 228000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_56 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 85, 3, 1, 386051, 32⟩
def src_3_56 : Source env 2385 2387 := .rect req_3_56 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_22 : Request := ⟨⟨⟨2913, 4045, 897, 82527⟩, 754736031072256, 7488345307134⟩, 23, 4, 1, 514735, 24⟩
def src_4_22 : Source env 2385 2387 := .tri req_4_22 ⟨bank_2913_4045_897 82527, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2385, 2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_27 : Request := ⟨⟨⟨2913, 4045, 897, 57941⟩, 754736031072256, 7488345307134⟩, 24, 4, 1, 514735, 28⟩
def src_4_27 : Source env 2385 2387 := .tri req_4_27 ⟨bank_2913_4045_897 57941, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2385, 2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_32 : Request := ⟨⟨⟨2913, 4045, 897, 57170⟩, 754736031072256, 7488345307134⟩, 28, 4, 1, 514735, 30⟩
def src_4_32 : Source env 2385 2387 := .tri req_4_32 ⟨bank_2913_4045_897 57170, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2385, 2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_37 : Request := ⟨⟨⟨2913, 4045, 897, 56776⟩, 754736031072256, 7488345307134⟩, 30, 4, 1, 514735, 31⟩
def src_4_37 : Source env 2385 2387 := .tri req_4_37 ⟨bank_2913_4045_897 56776, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2385, 2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_42 : Request := ⟨⟨⟨2913, 4045, 897, 56376⟩, 754736031072256, 7488345307134⟩, 32, 4, 1, 514735, 32⟩
def src_4_42 : Source env 2385 2387 := .tri req_4_42 ⟨bank_2913_4045_897 56376, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2385, 2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_44 : Request := ⟨⟨⟨2913, 4045, 897, 183410⟩, 754736031072256, 7488345307134⟩, 41, 4, 1, 514735, 17⟩
def src_4_44 : Source env 2385 2387 := .rect req_4_44 12000 ⟨bank_2913_4045_897 183410, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2385, 2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_47 : Request := ⟨⟨⟨2913, 4045, 897, 55970⟩, 754736031072256, 7488345307134⟩, 34, 4, 1, 514735, 33⟩
def src_4_47 : Source env 2385 2387 := .tri req_4_47 ⟨bank_2913_4045_897 55970, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2385, 2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_52 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 29, 4, 1, 514735, 34⟩
def src_4_52 : Source env 2385 2387 := .tri req_4_52 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_53 : Request := ⟨⟨⟨2913, 4045, 897, 228000⟩, 754736031072256, 7488345307134⟩, 47, 4, 1, 514735, 18⟩
def src_4_53 : Source env 2385 2387 := .rect req_4_53 12000 ⟨bank_2913_4045_897 228000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_58 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 31, 4, 1, 514735, 35⟩
def src_4_58 : Source env 2385 2387 := .tri req_4_58 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_61 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 34, 4, 1, 514735, 36⟩
def src_4_61 : Source env 2385 2387 := .tri req_4_61 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_62 : Request := ⟨⟨⟨2913, 4045, 897, 228000⟩, 754736031072256, 7488345307134⟩, 53, 4, 1, 514735, 19⟩
def src_4_62 : Source env 2385 2387 := .rect req_4_62 12000 ⟨bank_2913_4045_897 228000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_65 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 42, 4, 1, 514735, 37⟩
def src_4_65 : Source env 2385 2387 := .tri req_4_65 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_66 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 36, 4, 1, 514735, 37⟩
def src_4_66 : Source env 2385 2387 := .tri req_4_66 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_68 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 39, 4, 1, 514735, 38⟩
def src_4_68 : Source env 2385 2387 := .tri req_4_68 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_69 : Request := ⟨⟨⟨2913, 4045, 897, 228000⟩, 754736031072256, 7488345307134⟩, 58, 4, 1, 514735, 20⟩
def src_4_69 : Source env 2385 2387 := .rect req_4_69 12000 ⟨bank_2913_4045_897 228000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_73 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 43, 4, 1, 514735, 40⟩
def src_4_73 : Source env 2385 2387 := .tri req_4_73 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_75 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 48, 4, 1, 514735, 42⟩
def src_4_75 : Source env 2385 2387 := .tri req_4_75 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_77 : Request := ⟨⟨⟨2913, 4045, 897, 197068⟩, 754736031072256, 7488345307134⟩, 69, 4, 1, 514735, 22⟩
def src_4_77 : Source env 2385 2387 := .rect req_4_77 12000 ⟨bank_2913_4045_897 197068, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2385, 2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_81 : Request := ⟨⟨⟨2913, 4045, 897, 38510⟩, 754736031072256, 7488345307134⟩, 57, 4, 1, 514735, 46⟩
def src_4_81 : Source env 2385 2387 := .tri req_4_81 ⟨bank_2913_4045_897 38510, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2385, 2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_83 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 65, 4, 1, 514735, 50⟩
def src_4_83 : Source env 2385 2387 := .tri req_4_83 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_86 : Request := ⟨⟨⟨2913, 4045, 897, 228000⟩, 754736031072256, 7488345307134⟩, 87, 4, 1, 514735, 26⟩
def src_4_86 : Source env 2385 2387 := .rect req_4_86 12000 ⟨bank_2913_4045_897 228000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_93 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 91, 4, 1, 514735, 32⟩
def src_4_93 : Source env 2385 2387 := .rect req_4_93 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_16 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 43, 5, 1, 643419, 16⟩
def src_5_16 : Source env 2385 2387 := .tri req_5_16 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_24 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 47, 5, 1, 643419, 20⟩
def src_5_24 : Source env 2385 2387 := .tri req_5_24 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_25 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 34, 5, 1, 643419, 20⟩
def src_5_25 : Source env 2385 2387 := .tri req_5_25 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_33 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 41, 5, 1, 643419, 24⟩
def src_5_33 : Source env 2385 2387 := .tri req_5_33 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_41 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 47, 5, 1, 643419, 28⟩
def src_5_41 : Source env 2385 2387 := .tri req_5_41 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_46 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 51, 5, 1, 643419, 30⟩
def src_5_46 : Source env 2385 2387 := .tri req_5_46 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_52 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 52, 5, 1, 643419, 31⟩
def src_5_52 : Source env 2385 2387 := .tri req_5_52 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_59 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 54, 5, 1, 643419, 32⟩
def src_5_59 : Source env 2385 2387 := .tri req_5_59 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_66 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 55, 5, 1, 643419, 33⟩
def src_5_66 : Source env 2385 2387 := .tri req_5_66 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_73 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 57, 5, 1, 643419, 34⟩
def src_5_73 : Source env 2385 2387 := .tri req_5_73 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_79 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 59, 5, 1, 643419, 35⟩
def src_5_79 : Source env 2385 2387 := .tri req_5_79 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_81 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 46, 5, 1, 643419, 35⟩
def src_5_81 : Source env 2385 2387 := .tri req_5_81 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_86 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 60, 5, 1, 643419, 36⟩
def src_5_86 : Source env 2385 2387 := .tri req_5_86 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_88 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 48, 5, 1, 643419, 36⟩
def src_5_88 : Source env 2385 2387 := .tri req_5_88 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_93 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 50, 5, 1, 643419, 37⟩
def src_5_93 : Source env 2385 2387 := .tri req_5_93 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_100 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 52, 5, 1, 643419, 38⟩
def src_5_100 : Source env 2385 2387 := .tri req_5_100 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_105 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 66, 5, 1, 643419, 40⟩
def src_5_105 : Source env 2385 2387 := .tri req_5_105 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_107 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 56, 5, 1, 643419, 40⟩
def src_5_107 : Source env 2385 2387 := .tri req_5_107 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_114 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 60, 5, 1, 643419, 42⟩
def src_5_114 : Source env 2385 2387 := .tri req_5_114 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_121 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 67, 5, 1, 643419, 46⟩
def src_5_121 : Source env 2385 2387 := .tri req_5_121 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_125 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 75, 5, 1, 643419, 50⟩
def src_5_125 : Source env 2385 2387 := .tri req_5_125 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_133 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 96, 5, 1, 643419, 32⟩
def src_5_133 : Source env 2385 2387 := .rect req_5_133 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_135 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 110, 5, 1, 643419, 75⟩
def src_5_135 : Source env 2385 2387 := .tri req_5_135 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_146 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 142, 5, 1, 643419, 55⟩
def src_5_146 : Source env 2385 2387 := .rect req_5_146 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_154 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 159, 5, 1, 643419, 140⟩
def src_5_154 : Source env 2385 2387 := .tri req_5_154 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_168 : Request := ⟨⟨⟨2444, 3398, 738, 60000⟩, 439294328832000, 3670615313993⟩, 168, 5, 1, 643419, 140⟩
def src_5_168 : Source env 2385 2387 := .rect req_5_168 12000 ⟨bank_2444_3398_738 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_10 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 57, 6, 1, 772103, 1⟩
def src_6_10 : Source env 2385 2387 := .tri req_6_10 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_16 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 67, 6, 1, 772103, 12⟩
def src_6_16 : Source env 2385 2387 := .tri req_6_16 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_29 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 53, 6, 1, 772103, 16⟩
def src_6_29 : Source env 2385 2387 := .tri req_6_29 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_40 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 59, 6, 1, 772103, 20⟩
def src_6_40 : Source env 2385 2387 := .tri req_6_40 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_47 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 64, 6, 1, 772103, 24⟩
def src_6_47 : Source env 2385 2387 := .tri req_6_47 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_55 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 69, 6, 1, 772103, 28⟩
def src_6_55 : Source env 2385 2387 := .tri req_6_55 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_66 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 72, 6, 1, 772103, 30⟩
def src_6_66 : Source env 2385 2387 := .tri req_6_66 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_77 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 73, 6, 1, 772103, 31⟩
def src_6_77 : Source env 2385 2387 := .tri req_6_77 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_105 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 77, 6, 1, 772103, 34⟩
def src_6_105 : Source env 2385 2387 := .tri req_6_105 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_153 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 84, 6, 1, 772103, 40⟩
def src_6_153 : Source env 2385 2387 := .tri req_6_153 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_163 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 87, 6, 1, 772103, 42⟩
def src_6_163 : Source env 2385 2387 := .tri req_6_163 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_177 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 78, 6, 1, 772103, 46⟩
def src_6_177 : Source env 2385 2387 := .tri req_6_177 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_187 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 84, 6, 1, 772103, 50⟩
def src_6_187 : Source env 2385 2387 := .tri req_6_187 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_198 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 115, 6, 1, 772103, 75⟩
def src_6_198 : Source env 2385 2387 := .tri req_6_198 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_215 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 144, 6, 1, 772103, 55⟩
def src_6_215 : Source env 2385 2387 := .rect req_6_215 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_224 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 160, 6, 1, 772103, 140⟩
def src_6_224 : Source env 2385 2387 := .tri req_6_224 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_238 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 199, 6, 1, 772103, 140⟩
def src_6_238 : Source env 2385 2387 := .rect req_6_238 25000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_247 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 227, 6, 1, 772103, 350⟩
def src_6_247 : Source env 2385 2387 := .tri req_6_247 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_13 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 59, 7, 1, 900787, 1⟩
def src_7_13 : Source env 2385 2387 := .tri req_7_13 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_26 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 71, 7, 1, 900787, 12⟩
def src_7_26 : Source env 2385 2387 := .tri req_7_26 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_39 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 76, 7, 1, 900787, 16⟩
def src_7_39 : Source env 2385 2387 := .tri req_7_39 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_50 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 80, 7, 1, 900787, 20⟩
def src_7_50 : Source env 2385 2387 := .tri req_7_50 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_61 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 84, 7, 1, 900787, 24⟩
def src_7_61 : Source env 2385 2387 := .tri req_7_61 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_75 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 89, 7, 1, 900787, 28⟩
def src_7_75 : Source env 2385 2387 := .tri req_7_75 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_88 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 91, 7, 1, 900787, 30⟩
def src_7_88 : Source env 2385 2387 := .tri req_7_88 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_97 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 92, 7, 1, 900787, 31⟩
def src_7_97 : Source env 2385 2387 := .tri req_7_97 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_117 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 94, 7, 1, 900787, 33⟩
def src_7_117 : Source env 2385 2387 := .tri req_7_117 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_124 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 95, 7, 1, 900787, 34⟩
def src_7_124 : Source env 2385 2387 := .tri req_7_124 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_177 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 101, 7, 1, 900787, 40⟩
def src_7_177 : Source env 2385 2387 := .tri req_7_177 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_217 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 93, 7, 1, 900787, 50⟩
def src_7_217 : Source env 2385 2387 := .tri req_7_217 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_225 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 120, 7, 1, 900787, 75⟩
def src_7_225 : Source env 2385 2387 := .tri req_7_225 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_244 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 146, 7, 1, 900787, 55⟩
def src_7_244 : Source env 2385 2387 := .rect req_7_244 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_249 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 174, 7, 1, 900787, 140⟩
def src_7_249 : Source env 2385 2387 := .tri req_7_249 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_263 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 201, 7, 1, 900787, 140⟩
def src_7_263 : Source env 2385 2387 := .rect req_7_263 25000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2387], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_272 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 227, 7, 1, 900787, 350⟩
def src_7_272 : Source env 2385 2387 := .tri req_7_272 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_274 : Request := ⟨⟨⟨2683, 3730, 810, 60000⟩, 580991232507904, 5327712175637⟩, 207, 7, 1, 900787, 350⟩
def src_7_274 : Source env 2385 2387 := .tri req_7_274 ⟨bank_2683_3730_810 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2387], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩

end Koala6978.Band78A2.OrdSources
