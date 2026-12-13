import ProximityPrize.SubmissionLower.Band78_OrdCoreS2
import ProximityPrize.SubmissionLower.Band78B_O2Small
import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band78B.OrdSources
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open K1_14 (Shape)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryRouteS2 (Done Region order2_small)
open Koala6978.ShaveS2Core (dueS2_zero_seed)
open Koala6978.Band78B.O2Small (smallCap seed_zero_card_le)

abbrev env : Shape := ⟨2978, 4145, 900, 259000⟩
abbrev target : ℕ := 274800573636773901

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
    Done env 2352 2370 target m mWidY g ⟨eLo, eHi, ct, a, sLo, some sHi⟩ := by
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

private def req_2_24 : Request := ⟨⟨⟨2206, 3067, 666, 60000⟩, 323067985788928, 2436463767540⟩, 17, 2, 1, 257401, 20⟩
def src_2_24 : Source env 2352 2370 := .rect req_2_24 6000 ⟨bank_2206_3067_666 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_25 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 16, 2, 1, 257401, 40⟩
def src_2_25 : Source env 2352 2370 := .tri req_2_25 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_27 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 22, 2, 1, 257401, 42⟩
def src_2_27 : Source env 2352 2370 := .tri req_2_27 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_29 : Request := ⟨⟨⟨2913, 4045, 897, 259000⟩, 754736031072256, 7488345307134⟩, 49, 2, 1, 257401, 22⟩
def src_2_29 : Source env 2352 2370 := .rect req_2_29 12000 ⟨bank_2913_4045_897 259000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_34 : Request := ⟨⟨⟨2206, 3067, 666, 60000⟩, 323067985788928, 2436463767540⟩, 26, 2, 1, 257401, 22⟩
def src_2_34 : Source env 2352 2370 := .rect req_2_34 6000 ⟨bank_2206_3067_666 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_36 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 34, 2, 1, 257401, 46⟩
def src_2_36 : Source env 2352 2370 := .tri req_2_36 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_39 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 44, 2, 1, 257401, 50⟩
def src_2_39 : Source env 2352 2370 := .tri req_2_39 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_41 : Request := ⟨⟨⟨2913, 4045, 897, 28000⟩, 754736031072256, 7488345307134⟩, 38, 2, 1, 257401, 50⟩
def src_2_41 : Source env 2352 2370 := .tri req_2_41 ⟨bank_2913_4045_897 28000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_42 : Request := ⟨⟨⟨2913, 4045, 897, 259000⟩, 754736031072256, 7488345307134⟩, 72, 2, 1, 257401, 26⟩
def src_2_42 : Source env 2352 2370 := .rect req_2_42 12000 ⟨bank_2913_4045_897 259000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_47 : Request := ⟨⟨⟨2913, 4045, 897, 259000⟩, 754736031072256, 7488345307134⟩, 98, 2, 1, 257401, 32⟩
def src_2_47 : Source env 2352 2370 := .rect req_2_47 12000 ⟨bank_2913_4045_897 259000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_50 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 79, 2, 1, 257401, 32⟩
def src_2_50 : Source env 2352 2370 := .rect req_2_50 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_14 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 12, 3, 1, 386102, 34⟩
def src_3_14 : Source env 2352 2370 := .tri req_3_14 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_18 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 15, 3, 1, 386102, 35⟩
def src_3_18 : Source env 2352 2370 := .tri req_3_18 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_19 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 18, 3, 1, 386102, 36⟩
def src_3_19 : Source env 2352 2370 := .tri req_3_19 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_23 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 21, 3, 1, 386102, 37⟩
def src_3_23 : Source env 2352 2370 := .tri req_3_23 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_24 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 23, 3, 1, 386102, 38⟩
def src_3_24 : Source env 2352 2370 := .tri req_3_24 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_25 : Request := ⟨⟨⟨2913, 4045, 897, 259000⟩, 754736031072256, 7488345307134⟩, 47, 3, 1, 386102, 20⟩
def src_3_25 : Source env 2352 2370 := .rect req_3_25 12000 ⟨bank_2913_4045_897 259000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_30 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 29, 3, 1, 386102, 40⟩
def src_3_30 : Source env 2352 2370 := .tri req_3_30 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_31 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 34, 3, 1, 386102, 42⟩
def src_3_31 : Source env 2352 2370 := .tri req_3_31 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_33 : Request := ⟨⟨⟨2913, 4045, 897, 259000⟩, 754736031072256, 7488345307134⟩, 59, 3, 1, 386102, 22⟩
def src_3_33 : Source env 2352 2370 := .rect req_3_33 12000 ⟨bank_2913_4045_897 259000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_38 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 45, 3, 1, 386102, 46⟩
def src_3_38 : Source env 2352 2370 := .tri req_3_38 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_40 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 54, 3, 1, 386102, 50⟩
def src_3_40 : Source env 2352 2370 := .tri req_3_40 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_44 : Request := ⟨⟨⟨2913, 4045, 897, 259000⟩, 754736031072256, 7488345307134⟩, 79, 3, 1, 386102, 26⟩
def src_3_44 : Source env 2352 2370 := .rect req_3_44 12000 ⟨bank_2913_4045_897 259000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_51 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 84, 3, 1, 386102, 32⟩
def src_3_51 : Source env 2352 2370 := .rect req_3_51 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_21 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 22, 4, 1, 514803, 24⟩
def src_4_21 : Source env 2352 2370 := .tri req_4_21 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_9002 : Request := ⟨⟨⟨2913, 4045, 897, 45000⟩, 754736031072256, 7488345307134⟩, 29, 4, 1, 514803, 33⟩
def src_4_9002 : Source env 2352 2370 := .tri req_4_9002 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_29 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 22, 4, 1, 514803, 28⟩
def src_4_29 : Source env 2352 2370 := .tri req_4_29 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_34 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 26, 4, 1, 514803, 30⟩
def src_4_34 : Source env 2352 2370 := .tri req_4_34 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_38 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 28, 4, 1, 514803, 31⟩
def src_4_38 : Source env 2352 2370 := .tri req_4_38 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_44 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 30, 4, 1, 514803, 32⟩
def src_4_44 : Source env 2352 2370 := .tri req_4_44 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_46 : Request := ⟨⟨⟨2913, 4045, 897, 259000⟩, 754736031072256, 7488345307134⟩, 41, 4, 1, 514803, 17⟩
def src_4_46 : Source env 2352 2370 := .rect req_4_46 12000 ⟨bank_2913_4045_897 259000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_9001 : Request := ⟨⟨⟨2913, 4045, 897, 259000⟩, 754736031072256, 7488345307134⟩, 42, 4, 1, 514803, 17⟩
def src_4_9001 : Source env 2352 2370 := .rect req_4_9001 12000 ⟨bank_2913_4045_897 259000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_50 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 32, 4, 1, 514803, 33⟩
def src_4_50 : Source env 2352 2370 := .tri req_4_50 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_51 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 25, 4, 1, 514803, 33⟩
def src_4_51 : Source env 2352 2370 := .tri req_4_51 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_53 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 34, 4, 1, 514803, 34⟩
def src_4_53 : Source env 2352 2370 := .tri req_4_53 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_54 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 27, 4, 1, 514803, 34⟩
def src_4_54 : Source env 2352 2370 := .tri req_4_54 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_55 : Request := ⟨⟨⟨2913, 4045, 897, 259000⟩, 754736031072256, 7488345307134⟩, 46, 4, 1, 514803, 18⟩
def src_4_55 : Source env 2352 2370 := .rect req_4_55 12000 ⟨bank_2913_4045_897 259000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_60 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 30, 4, 1, 514803, 35⟩
def src_4_60 : Source env 2352 2370 := .tri req_4_60 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_63 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 32, 4, 1, 514803, 36⟩
def src_4_63 : Source env 2352 2370 := .tri req_4_63 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_64 : Request := ⟨⟨⟨2913, 4045, 897, 259000⟩, 754736031072256, 7488345307134⟩, 52, 4, 1, 514803, 19⟩
def src_4_64 : Source env 2352 2370 := .rect req_4_64 12000 ⟨bank_2913_4045_897 259000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_69 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 35, 4, 1, 514803, 37⟩
def src_4_69 : Source env 2352 2370 := .tri req_4_69 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_70 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 42, 4, 1, 514803, 38⟩
def src_4_70 : Source env 2352 2370 := .tri req_4_70 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_71 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 37, 4, 1, 514803, 38⟩
def src_4_71 : Source env 2352 2370 := .tri req_4_71 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_72 : Request := ⟨⟨⟨2913, 4045, 897, 259000⟩, 754736031072256, 7488345307134⟩, 58, 4, 1, 514803, 20⟩
def src_4_72 : Source env 2352 2370 := .rect req_4_72 12000 ⟨bank_2913_4045_897 259000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_76 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 42, 4, 1, 514803, 40⟩
def src_4_76 : Source env 2352 2370 := .tri req_4_76 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_78 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 46, 4, 1, 514803, 42⟩
def src_4_78 : Source env 2352 2370 := .tri req_4_78 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_80 : Request := ⟨⟨⟨2913, 4045, 897, 259000⟩, 754736031072256, 7488345307134⟩, 68, 4, 1, 514803, 22⟩
def src_4_80 : Source env 2352 2370 := .rect req_4_80 12000 ⟨bank_2913_4045_897 259000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_84 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 56, 4, 1, 514803, 46⟩
def src_4_84 : Source env 2352 2370 := .tri req_4_84 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_86 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 64, 4, 1, 514803, 50⟩
def src_4_86 : Source env 2352 2370 := .tri req_4_86 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_89 : Request := ⟨⟨⟨2913, 4045, 897, 259000⟩, 754736031072256, 7488345307134⟩, 86, 4, 1, 514803, 26⟩
def src_4_89 : Source env 2352 2370 := .rect req_4_89 12000 ⟨bank_2913_4045_897 259000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_96 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 89, 4, 1, 514803, 32⟩
def src_4_96 : Source env 2352 2370 := .rect req_4_96 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_20 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 41, 5, 1, 643504, 16⟩
def src_5_20 : Source env 2352 2370 := .tri req_5_20 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_27 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 46, 5, 1, 643504, 20⟩
def src_5_27 : Source env 2352 2370 := .tri req_5_27 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_32 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 51, 5, 1, 643504, 24⟩
def src_5_32 : Source env 2352 2370 := .tri req_5_32 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_35 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 39, 5, 1, 643504, 24⟩
def src_5_35 : Source env 2352 2370 := .tri req_5_35 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_41 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 46, 5, 1, 643504, 28⟩
def src_5_41 : Source env 2352 2370 := .tri req_5_41 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_47 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 49, 5, 1, 643504, 30⟩
def src_5_47 : Source env 2352 2370 := .tri req_5_47 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_51 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 51, 5, 1, 643504, 31⟩
def src_5_51 : Source env 2352 2370 := .tri req_5_51 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_58 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 52, 5, 1, 643504, 32⟩
def src_5_58 : Source env 2352 2370 := .tri req_5_58 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_65 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 54, 5, 1, 643504, 33⟩
def src_5_65 : Source env 2352 2370 := .tri req_5_65 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_70 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 56, 5, 1, 643504, 34⟩
def src_5_70 : Source env 2352 2370 := .tri req_5_70 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_77 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 57, 5, 1, 643504, 35⟩
def src_5_77 : Source env 2352 2370 := .tri req_5_77 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_80 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 45, 5, 1, 643504, 35⟩
def src_5_80 : Source env 2352 2370 := .tri req_5_80 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_85 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 47, 5, 1, 643504, 36⟩
def src_5_85 : Source env 2352 2370 := .tri req_5_85 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_92 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 49, 5, 1, 643504, 37⟩
def src_5_92 : Source env 2352 2370 := .tri req_5_92 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_95 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 62, 5, 1, 643504, 38⟩
def src_5_95 : Source env 2352 2370 := .tri req_5_95 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_97 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 51, 5, 1, 643504, 38⟩
def src_5_97 : Source env 2352 2370 := .tri req_5_97 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_103 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 55, 5, 1, 643504, 40⟩
def src_5_103 : Source env 2352 2370 := .tri req_5_103 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_107 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 59, 5, 1, 643504, 42⟩
def src_5_107 : Source env 2352 2370 := .tri req_5_107 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_114 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 66, 5, 1, 643504, 46⟩
def src_5_114 : Source env 2352 2370 := .tri req_5_114 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_118 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 73, 5, 1, 643504, 50⟩
def src_5_118 : Source env 2352 2370 := .tri req_5_118 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_128 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 94, 5, 1, 643504, 32⟩
def src_5_128 : Source env 2352 2370 := .rect req_5_128 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_130 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 109, 5, 1, 643504, 75⟩
def src_5_130 : Source env 2352 2370 := .tri req_5_130 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_141 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 141, 5, 1, 643504, 55⟩
def src_5_141 : Source env 2352 2370 := .rect req_5_141 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_148 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 166, 5, 1, 643504, 140⟩
def src_5_148 : Source env 2352 2370 := .tri req_5_148 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_8 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 55, 6, 1, 772205, 1⟩
def src_6_8 : Source env 2352 2370 := .tri req_6_8 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_17 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 66, 6, 1, 772205, 12⟩
def src_6_17 : Source env 2352 2370 := .tri req_6_17 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_27 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 52, 6, 1, 772205, 16⟩
def src_6_27 : Source env 2352 2370 := .tri req_6_27 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_37 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 57, 6, 1, 772205, 20⟩
def src_6_37 : Source env 2352 2370 := .tri req_6_37 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_46 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 63, 6, 1, 772205, 24⟩
def src_6_46 : Source env 2352 2370 := .tri req_6_46 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_55 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 68, 6, 1, 772205, 28⟩
def src_6_55 : Source env 2352 2370 := .tri req_6_55 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_66 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 70, 6, 1, 772205, 30⟩
def src_6_66 : Source env 2352 2370 := .tri req_6_66 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_74 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 72, 6, 1, 772205, 31⟩
def src_6_74 : Source env 2352 2370 := .tri req_6_74 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_138 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 81, 6, 1, 772205, 38⟩
def src_6_138 : Source env 2352 2370 := .tri req_6_138 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_159 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 85, 6, 1, 772205, 42⟩
def src_6_159 : Source env 2352 2370 := .tri req_6_159 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_174 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 77, 6, 1, 772205, 46⟩
def src_6_174 : Source env 2352 2370 := .tri req_6_174 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_196 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 114, 6, 1, 772205, 75⟩
def src_6_196 : Source env 2352 2370 := .tri req_6_196 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_211 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 143, 6, 1, 772205, 55⟩
def src_6_211 : Source env 2352 2370 := .rect req_6_211 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_220 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 159, 6, 1, 772205, 140⟩
def src_6_220 : Source env 2352 2370 := .tri req_6_220 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_234 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 198, 6, 1, 772205, 140⟩
def src_6_234 : Source env 2352 2370 := .rect req_6_234 25000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_242 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 225, 6, 1, 772205, 350⟩
def src_6_242 : Source env 2352 2370 := .tri req_6_242 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_9 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 83, 7, 1, 900906, 1⟩
def src_7_9 : Source env 2352 2370 := .tri req_7_9 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_24 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 70, 7, 1, 900906, 12⟩
def src_7_24 : Source env 2352 2370 := .tri req_7_24 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_37 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 74, 7, 1, 900906, 16⟩
def src_7_37 : Source env 2352 2370 := .tri req_7_37 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_52 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 79, 7, 1, 900906, 20⟩
def src_7_52 : Source env 2352 2370 := .tri req_7_52 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_66 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 83, 7, 1, 900906, 24⟩
def src_7_66 : Source env 2352 2370 := .tri req_7_66 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_80 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 87, 7, 1, 900906, 28⟩
def src_7_80 : Source env 2352 2370 := .tri req_7_80 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_106 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 90, 7, 1, 900906, 31⟩
def src_7_106 : Source env 2352 2370 := .tri req_7_106 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_137 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 93, 7, 1, 900906, 34⟩
def src_7_137 : Source env 2352 2370 := .tri req_7_137 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_185 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 99, 7, 1, 900906, 40⟩
def src_7_185 : Source env 2352 2370 := .tri req_7_185 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_227 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 92, 7, 1, 900906, 50⟩
def src_7_227 : Source env 2352 2370 := .tri req_7_227 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_236 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 119, 7, 1, 900906, 75⟩
def src_7_236 : Source env 2352 2370 := .tri req_7_236 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_254 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 145, 7, 1, 900906, 55⟩
def src_7_254 : Source env 2352 2370 := .rect req_7_254 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_259 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 173, 7, 1, 900906, 140⟩
def src_7_259 : Source env 2352 2370 := .tri req_7_259 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_276 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 199, 7, 1, 900906, 140⟩
def src_7_276 : Source env 2352 2370 := .rect req_7_276 25000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2370], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_286 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 226, 7, 1, 900906, 350⟩
def src_7_286 : Source env 2352 2370 := .tri req_7_286 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_288 : Request := ⟨⟨⟨2683, 3730, 810, 60000⟩, 580991232507904, 5327712175637⟩, 206, 7, 1, 900906, 350⟩
def src_7_288 : Source env 2352 2370 := .tri req_7_288 ⟨bank_2683_3730_810 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2370], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩

end Koala6978.Band78B.OrdSources
