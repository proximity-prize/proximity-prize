import ProximityPrize.SubmissionLower.Band78_OrdCoreS2
import ProximityPrize.SubmissionLower.Band78D_O2Small
import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band78D.OrdSources
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open K1_14 (Shape)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryRouteS2 (Done Region order2_small)
open Koala6978.ShaveS2Core (dueS2_zero_seed)
open Koala6978.Band78D.O2Small (smallCap seed_zero_card_le)

abbrev env : Shape := ⟨2978, 4145, 900, 205000⟩
abbrev target : ℕ := 274800592813131798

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
private theorem bank_2862_3979_864 (u : ℕ) : P3_7_1.BankOK ⟨⟨2862, 3979, 864, u⟩, 705103508275200, 6897814889432⟩ :=
  bank_ok 2862 3979 864 u 705103508275200 6897814889432 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bank_2913_4045_897 (u : ℕ) : P3_7_1.BankOK ⟨⟨2913, 4045, 897, u⟩, 754736031072256, 7488345307134⟩ :=
  bank_ok 2913 4045 897 u 754736031072256 7488345307134 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def order2Check (m : JointLedger.Book) (mWidY g eLo ct a sHi : ℕ) : Bool :=
  let off := ct - a
  decide (ct < eLo ∧ 3 ≤ g ∧ off < 64 ∧ (2 * off - 1) * m.seedMass < K1.p) &&
  decide (dueS2_zero_seed m mWidY g off eLo g true (smallCap a sHi : ℕ) 0 ≤ target)

theorem o2_seg {m : JointLedger.Book} {mWidY g eLo eHi ct a sLo sHi : ℕ}
    (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ sHi) (hs55 : sHi ≤ 55)
    (hok : order2Check m mWidY g eLo ct a sHi = true) :
    Done env 2371 2448 target m mWidY g ⟨eLo, eHi, ct, a, sLo, some sHi⟩ := by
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

private def req_2_22 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 20, 2, 1, 257245, 42⟩
def src_2_22 : Source env 2371 2448 := .tri req_2_22 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_24 : Request := ⟨⟨⟨2913, 4045, 897, 205000⟩, 754736031072256, 7488345307134⟩, 45, 2, 1, 257245, 22⟩
def src_2_24 : Source env 2371 2448 := .rect req_2_24 12000 ⟨bank_2913_4045_897 205000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_29 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 27, 2, 1, 257245, 22⟩
def src_2_29 : Source env 2371 2448 := .rect req_2_29 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_30 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 31, 2, 1, 257245, 46⟩
def src_2_30 : Source env 2371 2448 := .tri req_2_30 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_33 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 42, 2, 1, 257245, 50⟩
def src_2_33 : Source env 2371 2448 := .tri req_2_33 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_34 : Request := ⟨⟨⟨2913, 4045, 897, 28000⟩, 754736031072256, 7488345307134⟩, 36, 2, 1, 257245, 50⟩
def src_2_34 : Source env 2371 2448 := .tri req_2_34 ⟨bank_2913_4045_897 28000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_2_36 : Request := ⟨⟨⟨2913, 4045, 897, 205000⟩, 754736031072256, 7488345307134⟩, 68, 2, 1, 257245, 26⟩
def src_2_36 : Source env 2371 2448 := .rect req_2_36 12000 ⟨bank_2913_4045_897 205000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_2_44 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 76, 2, 1, 257245, 32⟩
def src_2_44 : Source env 2371 2448 := .rect req_2_44 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_17 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 15, 3, 1, 385868, 36⟩
def src_3_17 : Source env 2371 2448 := .tri req_3_17 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_21 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 18, 3, 1, 385868, 37⟩
def src_3_21 : Source env 2371 2448 := .tri req_3_21 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_22 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 21, 3, 1, 385868, 38⟩
def src_3_22 : Source env 2371 2448 := .tri req_3_22 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_23 : Request := ⟨⟨⟨2913, 4045, 897, 205000⟩, 754736031072256, 7488345307134⟩, 43, 3, 1, 385868, 20⟩
def src_3_23 : Source env 2371 2448 := .rect req_3_23 12000 ⟨bank_2913_4045_897 205000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_28 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 26, 3, 1, 385868, 40⟩
def src_3_28 : Source env 2371 2448 := .tri req_3_28 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_29 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 32, 3, 1, 385868, 42⟩
def src_3_29 : Source env 2371 2448 := .tri req_3_29 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_30 : Request := ⟨⟨⟨2913, 4045, 897, 205000⟩, 754736031072256, 7488345307134⟩, 55, 3, 1, 385868, 22⟩
def src_3_30 : Source env 2371 2448 := .rect req_3_30 12000 ⟨bank_2913_4045_897 205000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_3_35 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 42, 3, 1, 385868, 46⟩
def src_3_35 : Source env 2371 2448 := .tri req_3_35 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_37 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 51, 3, 1, 385868, 50⟩
def src_3_37 : Source env 2371 2448 := .tri req_3_37 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_3_43 : Request := ⟨⟨⟨2913, 4045, 897, 110000⟩, 754736031072256, 7488345307134⟩, 69, 3, 1, 385868, 26⟩
def src_3_43 : Source env 2371 2448 := .rect req_3_43 12000 ⟨bank_2913_4045_897 110000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_24 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 20, 4, 1, 514491, 28⟩
def src_4_24 : Source env 2371 2448 := .tri req_4_24 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_9002 : Request := ⟨⟨⟨2913, 4045, 897, 45000⟩, 754736031072256, 7488345307134⟩, 29, 4, 1, 514491, 33⟩
def src_4_9002 : Source env 2371 2448 := .tri req_4_9002 ⟨bank_2913_4045_897 45000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2409, 2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_29 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 24, 4, 1, 514491, 30⟩
def src_4_29 : Source env 2371 2448 := .tri req_4_29 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_34 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 26, 4, 1, 514491, 31⟩
def src_4_34 : Source env 2371 2448 := .tri req_4_34 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_38 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 28, 4, 1, 514491, 32⟩
def src_4_38 : Source env 2371 2448 := .tri req_4_38 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_43 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 30, 4, 1, 514491, 33⟩
def src_4_43 : Source env 2371 2448 := .tri req_4_43 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_46 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 32, 4, 1, 514491, 34⟩
def src_4_46 : Source env 2371 2448 := .tri req_4_46 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_48 : Request := ⟨⟨⟨2913, 4045, 897, 205000⟩, 754736031072256, 7488345307134⟩, 43, 4, 1, 514491, 18⟩
def src_4_48 : Source env 2371 2448 := .rect req_4_48 12000 ⟨bank_2913_4045_897 205000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_9001 : Request := ⟨⟨⟨2913, 4045, 897, 205000⟩, 754736031072256, 7488345307134⟩, 42, 4, 1, 514491, 17⟩
def src_4_9001 : Source env 2371 2448 := .rect req_4_9001 12000 ⟨bank_2913_4045_897 205000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2409, 2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_53 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 27, 4, 1, 514491, 35⟩
def src_4_53 : Source env 2371 2448 := .tri req_4_53 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_56 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 30, 4, 1, 514491, 36⟩
def src_4_56 : Source env 2371 2448 := .tri req_4_56 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_57 : Request := ⟨⟨⟨2913, 4045, 897, 205000⟩, 754736031072256, 7488345307134⟩, 48, 4, 1, 514491, 19⟩
def src_4_57 : Source env 2371 2448 := .rect req_4_57 12000 ⟨bank_2913_4045_897 205000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_61 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 32, 4, 1, 514491, 37⟩
def src_4_61 : Source env 2371 2448 := .tri req_4_61 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_63 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 34, 4, 1, 514491, 38⟩
def src_4_63 : Source env 2371 2448 := .tri req_4_63 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_65 : Request := ⟨⟨⟨2913, 4045, 897, 205000⟩, 754736031072256, 7488345307134⟩, 54, 4, 1, 514491, 20⟩
def src_4_65 : Source env 2371 2448 := .rect req_4_65 12000 ⟨bank_2913_4045_897 205000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_69 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 39, 4, 1, 514491, 40⟩
def src_4_69 : Source env 2371 2448 := .tri req_4_69 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_71 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 44, 4, 1, 514491, 42⟩
def src_4_71 : Source env 2371 2448 := .tri req_4_71 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_72 : Request := ⟨⟨⟨2913, 4045, 897, 205000⟩, 754736031072256, 7488345307134⟩, 64, 4, 1, 514491, 22⟩
def src_4_72 : Source env 2371 2448 := .rect req_4_72 12000 ⟨bank_2913_4045_897 205000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_76 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 54, 4, 1, 514491, 46⟩
def src_4_76 : Source env 2371 2448 := .tri req_4_76 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_78 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 61, 4, 1, 514491, 50⟩
def src_4_78 : Source env 2371 2448 := .tri req_4_78 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_4_81 : Request := ⟨⟨⟨2913, 4045, 897, 205000⟩, 754736031072256, 7488345307134⟩, 83, 4, 1, 514491, 26⟩
def src_4_81 : Source env 2371 2448 := .rect req_4_81 12000 ⟨bank_2913_4045_897 205000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_4_88 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 87, 4, 1, 514491, 32⟩
def src_4_88 : Source env 2371 2448 := .rect req_4_88 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_17 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 39, 5, 1, 643114, 16⟩
def src_5_17 : Source env 2371 2448 := .tri req_5_17 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_22 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 43, 5, 1, 643114, 20⟩
def src_5_22 : Source env 2371 2448 := .tri req_5_22 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_29 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 48, 5, 1, 643114, 24⟩
def src_5_29 : Source env 2371 2448 := .tri req_5_29 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_32 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 36, 5, 1, 643114, 24⟩
def src_5_32 : Source env 2371 2448 := .tri req_5_32 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_38 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 43, 5, 1, 643114, 28⟩
def src_5_38 : Source env 2371 2448 := .tri req_5_38 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_45 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 46, 5, 1, 643114, 30⟩
def src_5_45 : Source env 2371 2448 := .tri req_5_45 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_53 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 48, 5, 1, 643114, 31⟩
def src_5_53 : Source env 2371 2448 := .tri req_5_53 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_58 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 50, 5, 1, 643114, 32⟩
def src_5_58 : Source env 2371 2448 := .tri req_5_58 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_65 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 51, 5, 1, 643114, 33⟩
def src_5_65 : Source env 2371 2448 := .tri req_5_65 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_73 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 53, 5, 1, 643114, 34⟩
def src_5_73 : Source env 2371 2448 := .tri req_5_73 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_78 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 55, 5, 1, 643114, 35⟩
def src_5_78 : Source env 2371 2448 := .tri req_5_78 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_85 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 56, 5, 1, 643114, 36⟩
def src_5_85 : Source env 2371 2448 := .tri req_5_85 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_88 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 44, 5, 1, 643114, 36⟩
def src_5_88 : Source env 2371 2448 := .tri req_5_88 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_93 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 58, 5, 1, 643114, 37⟩
def src_5_93 : Source env 2371 2448 := .tri req_5_93 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_95 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 46, 5, 1, 643114, 37⟩
def src_5_95 : Source env 2371 2448 := .tri req_5_95 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_101 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 48, 5, 1, 643114, 38⟩
def src_5_101 : Source env 2371 2448 := .tri req_5_101 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_107 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 52, 5, 1, 643114, 40⟩
def src_5_107 : Source env 2371 2448 := .tri req_5_107 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_111 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 65, 5, 1, 643114, 42⟩
def src_5_111 : Source env 2371 2448 := .tri req_5_111 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_113 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 56, 5, 1, 643114, 42⟩
def src_5_113 : Source env 2371 2448 := .tri req_5_113 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_117 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 71, 5, 1, 643114, 46⟩
def src_5_117 : Source env 2371 2448 := .tri req_5_117 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_120 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 63, 5, 1, 643114, 46⟩
def src_5_120 : Source env 2371 2448 := .tri req_5_120 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_126 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 70, 5, 1, 643114, 50⟩
def src_5_126 : Source env 2371 2448 := .tri req_5_126 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_136 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 92, 5, 1, 643114, 32⟩
def src_5_136 : Source env 2371 2448 := .rect req_5_136 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_138 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 106, 5, 1, 643114, 75⟩
def src_5_138 : Source env 2371 2448 := .tri req_5_138 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_148 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 138, 5, 1, 643114, 55⟩
def src_5_148 : Source env 2371 2448 := .rect req_5_148 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_5_158 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 155, 5, 1, 643114, 140⟩
def src_5_158 : Source env 2371 2448 := .tri req_5_158 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_5_170 : Request := ⟨⟨⟨2206, 3067, 666, 60000⟩, 323067985788928, 2436463767540⟩, 152, 5, 1, 643114, 140⟩
def src_5_170 : Source env 2371 2448 := .rect req_5_170 12000 ⟨bank_2206_3067_666 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_17 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 63, 6, 1, 771737, 12⟩
def src_6_17 : Source env 2371 2448 := .tri req_6_17 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_30 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 49, 6, 1, 771737, 16⟩
def src_6_30 : Source env 2371 2448 := .tri req_6_30 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_39 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 55, 6, 1, 771737, 20⟩
def src_6_39 : Source env 2371 2448 := .tri req_6_39 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_49 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 60, 6, 1, 771737, 24⟩
def src_6_49 : Source env 2371 2448 := .tri req_6_49 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_59 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 65, 6, 1, 771737, 28⟩
def src_6_59 : Source env 2371 2448 := .tri req_6_59 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_116 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 74, 6, 1, 771737, 35⟩
def src_6_116 : Source env 2371 2448 := .tri req_6_116 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_144 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 78, 6, 1, 771737, 38⟩
def src_6_144 : Source env 2371 2448 := .tri req_6_144 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_163 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 83, 6, 1, 771737, 42⟩
def src_6_163 : Source env 2371 2448 := .tri req_6_163 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_194 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 111, 6, 1, 771737, 75⟩
def src_6_194 : Source env 2371 2448 := .tri req_6_194 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_207 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 140, 6, 1, 771737, 55⟩
def src_6_207 : Source env 2371 2448 := .rect req_6_207 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_214 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 167, 6, 1, 771737, 140⟩
def src_6_214 : Source env 2371 2448 := .tri req_6_214 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_217 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 156, 6, 1, 771737, 140⟩
def src_6_217 : Source env 2371 2448 := .tri req_6_217 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_230 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 195, 6, 1, 771737, 140⟩
def src_6_230 : Source env 2371 2448 := .rect req_6_230 25000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_6_240 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 222, 6, 1, 771737, 350⟩
def src_6_240 : Source env 2371 2448 := .tri req_6_240 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_241 : Request := ⟨⟨⟨2862, 3979, 864, 60000⟩, 705103508275200, 6897814889432⟩, 215, 6, 1, 771737, 350⟩
def src_6_241 : Source env 2371 2448 := .tri req_6_241 ⟨bank_2862_3979_864 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_6_242 : Request := ⟨⟨⟨2683, 3730, 810, 60000⟩, 580991232507904, 5327712175637⟩, 203, 6, 1, 771737, 350⟩
def src_6_242 : Source env 2371 2448 := .tri req_6_242 ⟨bank_2683_3730_810 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_11 : Request := ⟨⟨⟨2913, 4045, 897, 90000⟩, 754736031072256, 7488345307134⟩, 80, 7, 1, 900360, 1⟩
def src_7_11 : Source env 2371 2448 := .tri req_7_11 ⟨bank_2913_4045_897 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_24 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 67, 7, 1, 900360, 12⟩
def src_7_24 : Source env 2371 2448 := .tri req_7_24 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_36 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 72, 7, 1, 900360, 16⟩
def src_7_36 : Source env 2371 2448 := .tri req_7_36 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_72 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 85, 7, 1, 900360, 28⟩
def src_7_72 : Source env 2371 2448 := .tri req_7_72 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_203 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 102, 7, 1, 900360, 46⟩
def src_7_203 : Source env 2371 2448 := .tri req_7_203 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_229 : Request := ⟨⟨⟨2913, 4045, 897, 40000⟩, 754736031072256, 7488345307134⟩, 116, 7, 1, 900360, 75⟩
def src_7_229 : Source env 2371 2448 := .tri req_7_229 ⟨bank_2913_4045_897 40000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_246 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 142, 7, 1, 900360, 55⟩
def src_7_246 : Source env 2371 2448 := .rect req_7_246 12000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_252 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 170, 7, 1, 900360, 140⟩
def src_7_252 : Source env 2371 2448 := .tri req_7_252 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_266 : Request := ⟨⟨⟨2913, 4045, 897, 60000⟩, 754736031072256, 7488345307134⟩, 197, 7, 1, 900360, 140⟩
def src_7_266 : Source env 2371 2448 := .rect req_7_266 25000 ⟨bank_2913_4045_897 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2448], Compact.rectangleCover (by decide +kernel)⟩
private def req_7_279 : Request := ⟨⟨⟨2862, 3979, 864, 60000⟩, 705103508275200, 6897814889432⟩, 216, 7, 1, 900360, 350⟩
def src_7_279 : Source env 2371 2448 := .tri req_7_279 ⟨bank_2862_3979_864 60000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩
private def req_7_294 : Request := ⟨⟨⟨2862, 3979, 864, 90000⟩, 705103508275200, 6897814889432⟩, 265, 7, 1, 900360, 1100⟩
def src_7_294 : Source env 2371 2448 := .tri req_7_294 ⟨bank_2862_3979_864 90000, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ ⟨[2448], _root_.Opt6972FastCover.triangleCover (by decide +kernel)⟩

end Koala6978.Band78D.OrdSources
