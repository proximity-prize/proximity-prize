import ProximityPrize.SubmissionLower.Mid80_OrdSources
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
open Koala6978.Mid80.NewSmall (smallCap seed_zero_card_le)

private theorem bank_ok_ext (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega, ZPoleFast.certified_of_fast b j P jb pole, small⟩

private def rq_5_9060 : Request := ⟨⟨⟨2885, 4005, 900, 34829⟩, 740450488811520, 7271273666377⟩, 53, 5, 1, 642479, 60⟩
private theorem ok_5_9060 : P3_7_1.BankOK ⟨⟨2885, 4005, 900, 34829⟩, 740450488811520, 7271273666377⟩ :=
  bank_ok_ext 2885 4005 900 34829 740450488811520 7271273666377 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_9060 : Source env 2401 2575 := .oct rq_5_9060 27514 27514 ⟨ok_5_9060, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2438, 2564, 2575], Oct86.cover (by decide +kernel)⟩
private def rq_5_9061 : Request := ⟨⟨⟨2885, 4005, 900, 35203⟩, 740450488811520, 7271273666377⟩, 55, 5, 1, 642479, 61⟩
private theorem ok_5_9061 : P3_7_1.BankOK ⟨⟨2885, 4005, 900, 35203⟩, 740450488811520, 7271273666377⟩ :=
  bank_ok_ext 2885 4005 900 35203 740450488811520 7271273666377 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_5_9061 : Source env 2401 2575 := .oct rq_5_9061 27704 27986 ⟨ok_5_9061, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2436, 2555, 2575], Oct86.cover (by decide +kernel)⟩
private def rq_7_9402 : Request := ⟨⟨⟨2978, 4144, 900, 68207⟩, 794969684312064, 8115641892522⟩, 203, 7, 1, 899471, 402⟩
private theorem ok_7_9402 : P3_7_1.BankOK ⟨⟨2978, 4144, 900, 68207⟩, 794969684312064, 8115641892522⟩ :=
  bank_ok_ext 2978 4144 900 68207 794969684312064 8115641892522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_9402 : Source env 2401 2575 := .oct rq_7_9402 52724 52724 ⟨ok_7_9402, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2409, 2431, 2510, 2575], Oct86.cover (by decide +kernel)⟩
private def rq_7_9406 : Request := ⟨⟨⟨2978, 4144, 900, 69851⟩, 794969684312064, 8115641892522⟩, 204, 7, 1, 899471, 406⟩
private theorem ok_7_9406 : P3_7_1.BankOK ⟨⟨2978, 4144, 900, 69851⟩, 794969684312064, 8115641892522⟩ :=
  bank_ok_ext 2978 4144 900 69851 794969684312064 8115641892522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_9406 : Source env 2401 2575 := .oct rq_7_9406 54204 54204 ⟨ok_7_9406, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2422, 2476, 2575], Oct86.cover (by decide +kernel)⟩
private def rq_7_9407 : Request := ⟨⟨⟨2978, 4144, 900, 68951⟩, 794969684312064, 8115641892522⟩, 204, 7, 1, 899471, 407⟩
private theorem ok_7_9407 : P3_7_1.BankOK ⟨⟨2978, 4144, 900, 68951⟩, 794969684312064, 8115641892522⟩ :=
  bank_ok_ext 2978 4144 900 68951 794969684312064 8115641892522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_9407 : Source env 2401 2575 := .oct rq_7_9407 53368 53437 ⟨ok_7_9407, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2407, 2421, 2472, 2575], Oct86.cover (by decide +kernel)⟩
private def rq_7_9408 : Request := ⟨⟨⟨2978, 4144, 900, 68051⟩, 794969684312064, 8115641892522⟩, 204, 7, 1, 899471, 408⟩
private theorem ok_7_9408 : P3_7_1.BankOK ⟨⟨2978, 4144, 900, 68051⟩, 794969684312064, 8115641892522⟩ :=
  bank_ok_ext 2978 4144 900 68051 794969684312064 8115641892522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_7_9408 : Source env 2401 2575 := .oct rq_7_9408 52535 52535 ⟨ok_7_9408, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2406, 2417, 2457, 2575], Oct86.cover (by decide +kernel)⟩

end Koala6978.Mid80.OrdSources
