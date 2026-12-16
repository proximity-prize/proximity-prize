import ProximityPrize.SubmissionLower.Band78_OrdCoreS2
import ProximityPrize.SubmissionLower.Direct2407
import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.OrdSources
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open K1_14 (Shape)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryRouteS2 (Done Region order2_small)
open Koala6978.ShaveS2Core (dueS2_zero_seed)
open Koala6980.Filtration (directCap direct2407)

abbrev env : Shape := ⟨2978, 4145, 900, 491000⟩
abbrev target : ℕ := 274758700000000000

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

def order2Check (m : JointLedger.Book) (mWidY g eLo ct a sHi : ℕ) : Bool :=
  let off := ct - a
  decide (ct < eLo ∧ 3 ≤ g ∧ off < 64 ∧ (2 * off - 1) * m.seedMass < K1.p) &&
  decide (dueS2_zero_seed m mWidY g off eLo g true (directCap a sHi : ℕ) 0 ≤ target)

theorem o2_seg {m : JointLedger.Book} {mWidY g eLo eHi ct a sLo sHi : ℕ}
    (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ sHi) (hs78 : sHi ≤ 78)
    (hok : order2Check m mWidY g eLo ct a sHi = true) :
    Done env 2394 2619 target m mWidY g ⟨eLo, eHi, ct, a, sLo, some sHi⟩ := by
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
  exact direct2407 x.family hsub x.crt x.lowHeight x.highHeight hnoPole x.residues
    ha2 ha7 hs1 hs78 (Research6969.OrdinaryCell.native_prime x.native x.primitive)
    (NativeGraphMarks.slope_degree x.native x.primitive)
    ((HelperWeightCap.native_degree x.native x.primitive).trans hdeg)
    (hupS sHi rfl) hzeros

private def rq_2_151 : Request := ⟨⟨⟨2870, 4002, 900, 33136⟩, 731848385495040, 7253741034396⟩, 42, 2, 1, 256903, 75⟩
private theorem ok_2_151 : P3_7_1.BankOK ⟨⟨2870, 4002, 900, 33136⟩, 731848385495040, 7253741034396⟩ :=
  bank_ok 2870 4002 900 33136 731848385495040 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_151 : Source env 2394 2619 := .oct rq_2_151 26212 26363 ⟨ok_2_151, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_2_157 : Request := ⟨⟨⟨2870, 4002, 900, 32908⟩, 731848385495040, 7253741034396⟩, 46, 2, 1, 256903, 78⟩
private theorem ok_2_157 : P3_7_1.BankOK ⟨⟨2870, 4002, 900, 32908⟩, 731848385495040, 7253741034396⟩ :=
  bank_ok 2870 4002 900 32908 731848385495040 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_157 : Source env 2394 2619 := .oct rq_2_157 25979 25979 ⟨ok_2_157, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_2_159 : Request := ⟨⟨⟨2858, 3985, 897, 32555⟩, 723177006432256, 7136418465064⟩, 47, 2, 1, 256903, 79⟩
private theorem ok_2_159 : P3_7_1.BankOK ⟨⟨2858, 3985, 897, 32555⟩, 723177006432256, 7136418465064⟩ :=
  bank_ok 2858 3985 897 32555 723177006432256 7136418465064 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_159 : Source env 2394 2619 := .oct rq_2_159 25563 25705 ⟨ok_2_159, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_2_169 : Request := ⟨⟨⟨2858, 3985, 897, 34253⟩, 723177006432256, 7136418465064⟩, 54, 2, 1, 256903, 84⟩
private theorem ok_2_169 : P3_7_1.BankOK ⟨⟨2858, 3985, 897, 34253⟩, 723177006432256, 7136418465064⟩ :=
  bank_ok 2858 3985 897 34253 723177006432256 7136418465064 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_169 : Source env 2394 2619 := .oct rq_2_169 27128 27128 ⟨ok_2_169, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_2_181 : Request := ⟨⟨⟨2905, 4050, 900, 34365⟩, 752002627010560, 7537737041692⟩, 61, 2, 1, 256903, 90⟩
private theorem ok_2_181 : P3_7_1.BankOK ⟨⟨2905, 4050, 900, 34365⟩, 752002627010560, 7537737041692⟩ :=
  bank_ok 2905 4050 900 34365 752002627010560 7537737041692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_181 : Source env 2394 2619 := .oct rq_2_181 26959 26959 ⟨ok_2_181, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_2_80 : Request := ⟨⟨⟨2819, 3930, 886, 491000⟩, 694725163614208, 6758888327250⟩, 65, 2, 1, 256903, 40⟩
private theorem ok_2_80 : P3_7_1.BankOK ⟨⟨2819, 3930, 886, 491000⟩, 694725163614208, 6758888327250⟩ :=
  bank_ok 2819 3930 886 491000 694725163614208 6758888327250 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_80 : Source env 2394 2619 := .rect rq_2_80 10919 ⟨ok_2_80, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2398, 2413, 2470, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_84 : Request := ⟨⟨⟨2905, 4050, 900, 491000⟩, 752002627010560, 7537737041692⟩, 71, 2, 1, 256903, 42⟩
private theorem ok_2_84 : P3_7_1.BankOK ⟨⟨2905, 4050, 900, 491000⟩, 752002627010560, 7537737041692⟩ :=
  bank_ok 2905 4050 900 491000 752002627010560 7537737041692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_84 : Source env 2394 2619 := .rect rq_2_84 11549 ⟨ok_2_84, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2397, 2412, 2469, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_2_90 : Request := ⟨⟨⟨2819, 3930, 886, 491000⟩, 694725163614208, 6758888327250⟩, 74, 2, 1, 256903, 45⟩
private theorem ok_2_90 : P3_7_1.BankOK ⟨⟨2819, 3930, 886, 491000⟩, 694725163614208, 6758888327250⟩ :=
  bank_ok 2819 3930 886 491000 694725163614208 6758888327250 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_2_90 : Source env 2394 2619 := .rect rq_2_90 11609 ⟨ok_2_90, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2415, 2499, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_3_121 : Request := ⟨⟨⟨2870, 4002, 900, 34467⟩, 731848385495040, 7253741034396⟩, 23, 3, 1, 385355, 60⟩
private theorem ok_3_121 : P3_7_1.BankOK ⟨⟨2870, 4002, 900, 34467⟩, 731848385495040, 7253741034396⟩ :=
  bank_ok 2870 4002 900 34467 731848385495040 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_121 : Source env 2394 2619 := .oct rq_3_121 27850 27850 ⟨ok_3_121, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_3_131 : Request := ⟨⟨⟨2858, 3985, 897, 32616⟩, 723177006432256, 7136418465064⟩, 31, 3, 1, 385355, 65⟩
private theorem ok_3_131 : P3_7_1.BankOK ⟨⟨2858, 3985, 897, 32616⟩, 723177006432256, 7136418465064⟩ :=
  bank_ok 2858 3985 897 32616 723177006432256 7136418465064 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_131 : Source env 2394 2619 := .oct rq_3_131 25809 25994 ⟨ok_3_131, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_3_141 : Request := ⟨⟨⟨2870, 4002, 900, 33123⟩, 731848385495040, 7253741034396⟩, 39, 3, 1, 385355, 70⟩
private theorem ok_3_141 : P3_7_1.BankOK ⟨⟨2870, 4002, 900, 33123⟩, 731848385495040, 7253741034396⟩ :=
  bank_ok 2870 4002 900 33123 731848385495040 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_141 : Source env 2394 2619 := .oct rq_3_141 26222 26222 ⟨ok_3_141, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_3_151 : Request := ⟨⟨⟨2858, 3985, 897, 33413⟩, 723177006432256, 7136418465064⟩, 46, 3, 1, 385355, 75⟩
private theorem ok_3_151 : P3_7_1.BankOK ⟨⟨2858, 3985, 897, 33413⟩, 723177006432256, 7136418465064⟩ :=
  bank_ok 2858 3985 897 33413 723177006432256 7136418465064 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_151 : Source env 2394 2619 := .oct rq_3_151 26300 26460 ⟨ok_3_151, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_3_159 : Request := ⟨⟨⟨2858, 3985, 897, 33254⟩, 723177006432256, 7136418465064⟩, 51, 3, 1, 385355, 79⟩
private theorem ok_3_159 : P3_7_1.BankOK ⟨⟨2858, 3985, 897, 33254⟩, 723177006432256, 7136418465064⟩ :=
  bank_ok 2858 3985 897 33254 723177006432256 7136418465064 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_159 : Source env 2394 2619 := .oct rq_3_159 26045 26196 ⟨ok_3_159, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_3_90 : Request := ⟨⟨⟨2819, 3930, 886, 491000⟩, 694725163614208, 6758888327250⟩, 74, 3, 1, 385355, 45⟩
private theorem ok_3_90 : P3_7_1.BankOK ⟨⟨2819, 3930, 886, 491000⟩, 694725163614208, 6758888327250⟩ :=
  bank_ok 2819 3930 886 491000 694725163614208 6758888327250 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_90 : Source env 2394 2619 := .rect rq_3_90 12239 ⟨ok_3_90, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2438, 2612, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_109 : Request := ⟨⟨⟨2870, 4002, 900, 36155⟩, 731848385495040, 7253741034396⟩, 19, 4, 1, 513807, 54⟩
private theorem ok_4_109 : P3_7_1.BankOK ⟨⟨2870, 4002, 900, 36155⟩, 731848385495040, 7253741034396⟩ :=
  bank_ok 2870 4002 900 36155 731848385495040 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_109 : Source env 2394 2619 := .oct rq_4_109 29326 29326 ⟨ok_4_109, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_4_121 : Request := ⟨⟨⟨2858, 3985, 897, 34251⟩, 723177006432256, 7136418465064⟩, 29, 4, 1, 513807, 60⟩
private theorem ok_4_121 : P3_7_1.BankOK ⟨⟨2858, 3985, 897, 34251⟩, 723177006432256, 7136418465064⟩ :=
  bank_ok 2858 3985 897 34251 723177006432256 7136418465064 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_121 : Source env 2394 2619 := .oct rq_4_121 27344 27344 ⟨ok_4_121, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_4_151 : Request := ⟨⟨⟨2870, 4002, 900, 34727⟩, 731848385495040, 7253741034396⟩, 51, 4, 1, 513807, 75⟩
private theorem ok_4_151 : P3_7_1.BankOK ⟨⟨2870, 4002, 900, 34727⟩, 731848385495040, 7253741034396⟩ :=
  bank_ok 2870 4002 900 34727 731848385495040 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_151 : Source env 2394 2619 := .oct rq_4_151 27294 27470 ⟨ok_4_151, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_4_157 : Request := ⟨⟨⟨2858, 3985, 897, 35686⟩, 723177006432256, 7136418465064⟩, 55, 4, 1, 513807, 78⟩
private theorem ok_4_157 : P3_7_1.BankOK ⟨⟨2858, 3985, 897, 35686⟩, 723177006432256, 7136418465064⟩ :=
  bank_ok 2858 3985 897 35686 723177006432256 7136418465064 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_157 : Source env 2394 2619 := .oct rq_4_157 28251 28251 ⟨ok_4_157, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_4_159 : Request := ⟨⟨⟨2858, 3985, 897, 35303⟩, 723177006432256, 7136418465064⟩, 56, 4, 1, 513807, 79⟩
private theorem ok_4_159 : P3_7_1.BankOK ⟨⟨2858, 3985, 897, 35303⟩, 723177006432256, 7136418465064⟩ :=
  bank_ok 2858 3985 897 35303 723177006432256 7136418465064 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_159 : Source env 2394 2619 := .oct rq_4_159 27772 27940 ⟨ok_4_159, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_4_80 : Request := ⟨⟨⟨2905, 4050, 900, 491000⟩, 752002627010560, 7537737041692⟩, 73, 4, 1, 513807, 40⟩
private theorem ok_4_80 : P3_7_1.BankOK ⟨⟨2905, 4050, 900, 491000⟩, 752002627010560, 7537737041692⟩ :=
  bank_ok 2905 4050 900 491000 752002627010560 7537737041692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_80 : Source env 2394 2619 := .rect rq_4_80 12199 ⟨ok_4_80, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2398, 2413, 2470, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_4_84 : Request := ⟨⟨⟨2819, 3930, 886, 491000⟩, 694725163614208, 6758888327250⟩, 74, 4, 1, 513807, 42⟩
private theorem ok_4_84 : P3_7_1.BankOK ⟨⟨2819, 3930, 886, 491000⟩, 694725163614208, 6758888327250⟩ :=
  bank_ok 2819 3930 886 491000 694725163614208 6758888327250 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_4_84 : Source env 2394 2619 := .rect rq_4_84 12137 ⟨ok_4_84, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2410, 2475, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_109 : Request := ⟨⟨⟨2870, 4002, 900, 38712⟩, 731848385495040, 7253741034396⟩, 28, 5, 1, 642259, 54⟩
private theorem ok_5_109 : P3_7_1.BankOK ⟨⟨2870, 4002, 900, 38712⟩, 731848385495040, 7253741034396⟩ :=
  bank_ok 2870 4002 900 38712 731848385495040 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_109 : Source env 2394 2619 := .oct rq_5_109 31282 31282 ⟨ok_5_109, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_5_125 : Request := ⟨⟨⟨2870, 4002, 900, 37626⟩, 731848385495040, 7253741034396⟩, 40, 5, 1, 642259, 62⟩
private theorem ok_5_125 : P3_7_1.BankOK ⟨⟨2870, 4002, 900, 37626⟩, 731848385495040, 7253741034396⟩ :=
  bank_ok 2870 4002 900 37626 731848385495040 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_125 : Source env 2394 2619 := .oct rq_5_125 30128 30128 ⟨ok_5_125, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_5_131 : Request := ⟨⟨⟨2870, 4002, 900, 37013⟩, 731848385495040, 7253741034396⟩, 44, 5, 1, 642259, 65⟩
private theorem ok_5_131 : P3_7_1.BankOK ⟨⟨2870, 4002, 900, 37013⟩, 731848385495040, 7253741034396⟩ :=
  bank_ok 2870 4002 900 37013 731848385495040 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_131 : Source env 2394 2619 := .oct rq_5_131 29355 29602 ⟨ok_5_131, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_5_141 : Request := ⟨⟨⟨2870, 4002, 900, 35819⟩, 731848385495040, 7253741034396⟩, 50, 5, 1, 642259, 70⟩
private theorem ok_5_141 : P3_7_1.BankOK ⟨⟨2870, 4002, 900, 35819⟩, 731848385495040, 7253741034396⟩ :=
  bank_ok 2870 4002 900 35819 731848385495040 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_141 : Source env 2394 2619 := .oct rq_5_141 28255 28255 ⟨ok_5_141, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_5_151 : Request := ⟨⟨⟨2858, 3985, 897, 35941⟩, 723177006432256, 7136418465064⟩, 56, 5, 1, 642259, 75⟩
private theorem ok_5_151 : P3_7_1.BankOK ⟨⟨2858, 3985, 897, 35941⟩, 723177006432256, 7136418465064⟩ :=
  bank_ok 2858 3985 897 35941 723177006432256 7136418465064 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_151 : Source env 2394 2619 := .oct rq_5_151 28190 28386 ⟨ok_5_151, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_5_157 : Request := ⟨⟨⟨2905, 4050, 900, 36841⟩, 752002627010560, 7537737041692⟩, 60, 5, 1, 642259, 78⟩
private theorem ok_5_157 : P3_7_1.BankOK ⟨⟨2905, 4050, 900, 36841⟩, 752002627010560, 7537737041692⟩ :=
  bank_ok 2905 4050 900 36841 752002627010560 7537737041692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_157 : Source env 2394 2619 := .oct rq_5_157 28970 28970 ⟨ok_5_157, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_5_159 : Request := ⟨⟨⟨2905, 4050, 900, 36655⟩, 752002627010560, 7537737041692⟩, 61, 5, 1, 642259, 79⟩
private theorem ok_5_159 : P3_7_1.BankOK ⟨⟨2905, 4050, 900, 36655⟩, 752002627010560, 7537737041692⟩ :=
  bank_ok 2905 4050 900 36655 752002627010560 7537737041692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_159 : Source env 2394 2619 := .oct rq_5_159 28678 28864 ⟨ok_5_159, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_5_17361 : Request := ⟨⟨⟨2867, 3993, 895, 491000⟩, 727063170383872, 7170239415192⟩, 67, 5, 1, 642259, 36⟩
private theorem ok_5_17361 : P3_7_1.BankOK ⟨⟨2867, 3993, 895, 491000⟩, 727063170383872, 7170239415192⟩ :=
  bank_ok 2867 3993 895 491000 727063170383872 7170239415192 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_17361 : Source env 2394 2619 := .rect rq_5_17361 12275 ⟨ok_5_17361, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_17381 : Request := ⟨⟨⟨2836, 3950, 885, 491000⟩, 703551093080064, 6864307648499⟩, 71, 5, 1, 642259, 38⟩
private theorem ok_5_17381 : P3_7_1.BankOK ⟨⟨2836, 3950, 885, 491000⟩, 703551093080064, 6864307648499⟩ :=
  bank_ok 2836 3950 885 491000 703551093080064 6864307648499 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_17381 : Source env 2394 2619 := .rect rq_5_17381 12311 ⟨ok_5_17381, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2398, 2413, 2470, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_17391 : Request := ⟨⟨⟨2835, 3948, 880, 491000⟩, 699985221386240, 6823023510143⟩, 73, 5, 1, 642259, 39⟩
private theorem ok_5_17391 : P3_7_1.BankOK ⟨⟨2835, 3948, 880, 491000⟩, 699985221386240, 6823023510143⟩ :=
  bank_ok 2835 3948 880 491000 699985221386240 6823023510143 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_17391 : Source env 2394 2619 := .rect rq_5_17391 12401 ⟨ok_5_17391, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2398, 2413, 2470, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_17411 : Request := ⟨⟨⟨2875, 4005, 900, 491000⟩, 734709848473600, 7271273666377⟩, 79, 5, 1, 642259, 41⟩
private theorem ok_5_17411 : P3_7_1.BankOK ⟨⟨2875, 4005, 900, 491000⟩, 734709848473600, 7271273666377⟩ :=
  bank_ok 2875 4005 900 491000 734709848473600 7271273666377 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_17411 : Source env 2394 2619 := .rect rq_5_17411 12709 ⟨ok_5_17411, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2398, 2413, 2470, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_17431 : Request := ⟨⟨⟨2874, 4003, 895, 491000⟩, 731047809515520, 7228244961112⟩, 83, 5, 1, 642259, 43⟩
private theorem ok_5_17431 : P3_7_1.BankOK ⟨⟨2874, 4003, 895, 491000⟩, 731047809515520, 7228244961112⟩ :=
  bank_ok 2874 4003 895 491000 731047809515520 7228244961112 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_17431 : Source env 2394 2619 := .rect rq_5_17431 12899 ⟨ok_5_17431, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2398, 2413, 2470, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_17481 : Request := ⟨⟨⟨2835, 3948, 880, 491000⟩, 699985221386240, 6823023510143⟩, 91, 5, 1, 642259, 48⟩
private theorem ok_5_17481 : P3_7_1.BankOK ⟨⟨2835, 3948, 880, 491000⟩, 699985221386240, 6823023510143⟩ :=
  bank_ok 2835 3948 880 491000 699985221386240 6823023510143 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_17481 : Source env 2394 2619 := .rect rq_5_17481 13151 ⟨ok_5_17481, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2397, 2409, 2455, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_17551 : Request := ⟨⟨⟨2888, 4023, 895, 491000⟩, 739051615289344, 7345212936152⟩, 104, 5, 1, 642259, 55⟩
private theorem ok_5_17551 : P3_7_1.BankOK ⟨⟨2888, 4023, 895, 491000⟩, 739051615289344, 7345212936152⟩ :=
  bank_ok 2888 4023 895 491000 739051615289344 7345212936152 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_17551 : Source env 2394 2619 := .rect rq_5_17551 14024 ⟨ok_5_17551, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_5_17601 : Request := ⟨⟨⟨2888, 4023, 895, 491000⟩, 739051615289344, 7345212936152⟩, 111, 5, 1, 642259, 60⟩
private theorem ok_5_17601 : P3_7_1.BankOK ⟨⟨2888, 4023, 895, 491000⟩, 739051615289344, 7345212936152⟩ :=
  bank_ok 2888 4023 895 491000 739051615289344 7345212936152 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_17601 : Source env 2394 2619 := .rect rq_5_17601 14459 ⟨ok_5_17601, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2397, 2409, 2455, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_121 : Request := ⟨⟨⟨2867, 3998, 900, 40830⟩, 730134342008832, 7230409005092⟩, 46, 6, 1, 770711, 60⟩
private theorem ok_6_121 : P3_7_1.BankOK ⟨⟨2867, 3998, 900, 40830⟩, 730134342008832, 7230409005092⟩ :=
  bank_ok 2867 3998 900 40830 730134342008832 7230409005092 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_121 : Source env 2394 2619 := .oct rq_6_121 32615 32615 ⟨ok_6_121, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_6_125 : Request := ⟨⟨⟨2870, 4002, 900, 41798⟩, 731848385495040, 7253741034396⟩, 49, 6, 1, 770711, 62⟩
private theorem ok_6_125 : P3_7_1.BankOK ⟨⟨2870, 4002, 900, 41798⟩, 731848385495040, 7253741034396⟩ :=
  bank_ok 2870 4002 900 41798 731848385495040 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_125 : Source env 2394 2619 := .oct rq_6_125 33523 33523 ⟨ok_6_125, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_6_131 : Request := ⟨⟨⟨2870, 4002, 900, 38368⟩, 731848385495040, 7253741034396⟩, 51, 6, 1, 770711, 65⟩
private theorem ok_6_131 : P3_7_1.BankOK ⟨⟨2870, 4002, 900, 38368⟩, 731848385495040, 7253741034396⟩ :=
  bank_ok 2870 4002 900 38368 731848385495040 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_131 : Source env 2394 2619 := .oct rq_6_131 30158 30450 ⟨ok_6_131, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_6_141 : Request := ⟨⟨⟨2858, 3985, 897, 38798⟩, 723177006432256, 7136418465064⟩, 57, 6, 1, 770711, 70⟩
private theorem ok_6_141 : P3_7_1.BankOK ⟨⟨2858, 3985, 897, 38798⟩, 723177006432256, 7136418465064⟩ :=
  bank_ok 2858 3985 897 38798 723177006432256 7136418465064 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_141 : Source env 2394 2619 := .oct rq_6_141 30692 30692 ⟨ok_6_141, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_6_151 : Request := ⟨⟨⟨2905, 4050, 900, 39472⟩, 752002627010560, 7537737041692⟩, 63, 6, 1, 770711, 75⟩
private theorem ok_6_151 : P3_7_1.BankOK ⟨⟨2905, 4050, 900, 39472⟩, 752002627010560, 7537737041692⟩ :=
  bank_ok 2905 4050 900 39472 752002627010560 7537737041692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_151 : Source env 2394 2619 := .oct rq_6_151 31024 31263 ⟨ok_6_151, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Oct86.cover (by decide +kernel)⟩
private def rq_6_17361 : Request := ⟨⟨⟨2812, 3916, 875, 491000⟩, 684363501535232, 6617133550756⟩, 70, 6, 1, 770711, 36⟩
private theorem ok_6_17361 : P3_7_1.BankOK ⟨⟨2812, 3916, 875, 491000⟩, 684363501535232, 6617133550756⟩ :=
  bank_ok 2812 3916 875 491000 684363501535232 6617133550756 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_17361 : Source env 2394 2619 := .rect rq_6_17361 12995 ⟨ok_6_17361, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2398, 2413, 2470, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_17381 : Request := ⟨⟨⟨2835, 3948, 880, 491000⟩, 699985221386240, 6823023510143⟩, 75, 6, 1, 770711, 38⟩
private theorem ok_6_17381 : P3_7_1.BankOK ⟨⟨2835, 3948, 880, 491000⟩, 699985221386240, 6823023510143⟩ :=
  bank_ok 2835 3948 880 491000 699985221386240 6823023510143 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_17381 : Source env 2394 2619 := .rect rq_6_17381 13185 ⟨ok_6_17381, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2397, 2409, 2455, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_17411 : Request := ⟨⟨⟨2875, 4005, 900, 491000⟩, 734709848473600, 7271273666377⟩, 83, 6, 1, 770711, 41⟩
private theorem ok_6_17411 : P3_7_1.BankOK ⟨⟨2875, 4005, 900, 491000⟩, 734709848473600, 7271273666377⟩ :=
  bank_ok 2875 4005 900 491000 734709848473600 7271273666377 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_17411 : Source env 2394 2619 := .rect rq_6_17411 13529 ⟨ok_6_17411, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_17481 : Request := ⟨⟨⟨2827, 3938, 880, 491000⟩, 695566707720192, 6767514237423⟩, 94, 6, 1, 770711, 48⟩
private theorem ok_6_17481 : P3_7_1.BankOK ⟨⟨2827, 3938, 880, 491000⟩, 695566707720192, 6767514237423⟩ :=
  bank_ok 2827 3938 880 491000 695566707720192 6767514237423 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_17481 : Source env 2394 2619 := .rect rq_6_17481 13775 ⟨ok_6_17481, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2397, 2409, 2454, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_17501 : Request := ⟨⟨⟨2874, 4003, 895, 491000⟩, 731047809515520, 7228244961112⟩, 99, 6, 1, 770711, 50⟩
private theorem ok_6_17501 : P3_7_1.BankOK ⟨⟨2874, 4003, 895, 491000⟩, 731047809515520, 7228244961112⟩ :=
  bank_ok 2874 4003 895 491000 731047809515520 7228244961112 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_17501 : Source env 2394 2619 := .rect rq_6_17501 14149 ⟨ok_6_17501, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2398, 2413, 2470, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_17521 : Request := ⟨⟨⟨2850, 3970, 885, 491000⟩, 711358266736640, 6976891283089⟩, 101, 6, 1, 770711, 52⟩
private theorem ok_6_17521 : P3_7_1.BankOK ⟨⟨2850, 3970, 885, 491000⟩, 711358266736640, 6976891283089⟩ :=
  bank_ok 2850 3970 885 491000 711358266736640 6976891283089 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_17521 : Source env 2394 2619 := .rect rq_6_17521 14195 ⟨ok_6_17521, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2397, 2409, 2455, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_17601 : Request := ⟨⟨⟨2897, 4035, 900, 491000⟩, 747370434527232, 7448189958362⟩, 114, 6, 1, 770711, 60⟩
private theorem ok_6_17601 : P3_7_1.BankOK ⟨⟨2897, 4035, 900, 491000⟩, 747370434527232, 7448189958362⟩ :=
  bank_ok 2897 4035 900 491000 747370434527232 7448189958362 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_17601 : Source env 2394 2619 := .rect rq_6_17601 15059 ⟨ok_6_17601, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2394, 2398, 2413, 2470, 2619], Compact.rectangleCover (by decide +kernel)⟩
private def rq_6_70 : Request := ⟨⟨⟨2905, 4050, 900, 491000⟩, 752002627010560, 7537737041692⟩, 69, 6, 1, 770711, 35⟩
private theorem ok_6_70 : P3_7_1.BankOK ⟨⟨2905, 4050, 900, 491000⟩, 752002627010560, 7537737041692⟩ :=
  bank_ok 2905 4050 900 491000 752002627010560 7537737041692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_6_70 : Source env 2394 2619 := .rect rq_6_70 13544 ⟨ok_6_70, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) ⟨[2397, 2413, 2473, 2619], Compact.rectangleCover (by decide +kernel)⟩

end Koala6978.Mid80.OrdSources
