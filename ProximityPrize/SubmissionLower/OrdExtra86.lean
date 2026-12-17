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

private def rq_3_9059 : Request := ⟨⟨⟨2881, 3999, 900, 31355⟩, 738151398375424, 7236237213692⟩, 28, 3, 1, 385235, 59⟩
private theorem ok_3_9059 : P3_7_1.BankOK ⟨⟨2881, 3999, 900, 31355⟩, 738151398375424, 7236237213692⟩ :=
  bank_ok_ext 2881 3999 900 31355 738151398375424 7236237213692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
def os_3_9059 : Source env 2415 2659 := .oct rq_3_9059 24739 24958 ⟨ok_3_9059, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩ (by decide) (by decide) ⟨[2417, 2428, 2469, 2622, 2659], Oct86.cover (by decide +kernel)⟩

end Koala6978.Mid80.OrdSources
