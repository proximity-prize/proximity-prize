import ProximityPrize.SubmissionLower.Band2429_OrdCore
import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band2581.BooksSrc
open _root_.Research6969
open PhysicalWindow
open Koala6978.Band2429.OrdinaryBounds (Source)
open Koala6978.Band2429.RectPower (Positive entry)

private theorem bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega,
    ZPoleFast.certified_of_fast b j P jb pole, small⟩

private theorem bank_2000_2782_600 (u : ℕ) : P3_7_1.BankOK ⟨⟨2000,2782,600,u⟩,239647090278400,1641131699053⟩ :=
  bank_ok 2000 2782 600 u 239647090278400 1641131699053 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def req_src_0 : Request := ⟨⟨⟨2000,2782,600,24929⟩,239647090278400,1641131699053⟩,40,3,1,384749,35⟩
def src_0 : Source 2663 2821 := .tri ⟨req_src_0, ⟨bank_2000_2782_600 24929, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2820, 2821], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩

theorem rp_0 : Cover (Positive (entry 33 1 9 49 128249 515820 15000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_1 : Cover (Positive (entry 41 1 9 39 128249 515820 15000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_2 : Cover (Positive (entry 45 1 9 37 128249 515820 15000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_3 : Cover (Positive (entry 33 2 8 47 256499 515820 15000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_4 : Cover (Positive (entry 41 2 8 35 256499 515820 15000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_5 : Cover (Positive (entry 45 2 8 33 256499 515820 15000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_6 : Cover (Positive (entry 33 3 7 43 384749 515820 15000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_7 : Cover (Positive (entry 41 3 7 1 384749 430820 100000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_8 : Cover (Positive (entry 45 3 7 1 384749 470820 60000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_9 : Cover (Positive (entry 33 4 6 1 512999 470820 60000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_10 : Cover (Positive (entry 41 4 6 1 512999 500820 30000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_11 : Cover (Positive (entry 45 4 6 1 512999 500820 30000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_12 : Cover (Positive (entry 50 1 11 35 128249 515820 15000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_13 : Cover (Positive (entry 64 1 11 29 128249 515820 15000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_14 : Cover (Positive (entry 101 1 11 25 128249 515820 15000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_15 : Cover (Positive (entry 161 1 11 23 128249 515820 15000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_16 : Cover (Positive (entry 50 2 10 31 256499 515820 15000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_17 : Cover (Positive (entry 64 2 10 1 256499 265410 265410)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_18 : Cover (Positive (entry 101 2 10 1 256499 470820 60000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_19 : Cover (Positive (entry 161 2 10 1 256499 470820 60000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_20 : Cover (Positive (entry 50 3 9 1 384749 470820 60000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_21 : Cover (Positive (entry 64 3 9 1 384749 470820 60000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_22 : Cover (Positive (entry 101 3 9 1 384749 500820 30000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩
theorem rp_23 : Cover (Positive (entry 161 3 9 1 384749 500820 30000)) 2821 2663 [2820, 2821] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩

end Koala6978.Band2581.BooksSrc
