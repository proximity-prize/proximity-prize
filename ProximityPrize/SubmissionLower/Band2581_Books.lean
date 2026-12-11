import ProximityPrize.SubmissionLower.Band2429_OrdCore
import ProximityPrize.SubmissionLower.Opt6972FastCover
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969PoleFast

section Merged_Band2581_BooksRoutes

section Merged_Band2581_BooksSrc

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

private def req_src_0 : Request := ⟨⟨⟨2000,2782,600,24929⟩,239647090278400,1641131699053⟩,40,3,1,385013,35⟩
def src_0 : Source 2581 2733 := .tri ⟨req_src_0, ⟨bank_2000_2782_600 24929, by unfold Research6966.TerminalBanks.inside; decide +kernel, by decide, rfl, by decide, by decide, by decide, by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩, ⟨[2733], Opt6972FastCover.triangleCover (by decide +kernel)⟩⟩

theorem rp_0 : Cover (Positive (entry 33 1 9 49 128337 515820 15000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_1 : Cover (Positive (entry 41 1 9 39 128337 515820 15000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_2 : Cover (Positive (entry 45 1 9 37 128337 515820 15000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_3 : Cover (Positive (entry 33 2 8 47 256675 515820 15000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_4 : Cover (Positive (entry 41 2 8 35 256675 515820 15000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_5 : Cover (Positive (entry 45 2 8 33 256675 515820 15000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_6 : Cover (Positive (entry 33 3 7 43 385013 515820 15000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_7 : Cover (Positive (entry 41 3 7 1 385013 430820 100000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_8 : Cover (Positive (entry 45 3 7 1 385013 470820 60000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_9 : Cover (Positive (entry 33 4 6 1 513351 470820 60000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_10 : Cover (Positive (entry 41 4 6 1 513351 500820 30000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_11 : Cover (Positive (entry 45 4 6 1 513351 500820 30000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_12 : Cover (Positive (entry 50 1 11 35 128337 515820 15000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_13 : Cover (Positive (entry 64 1 11 29 128337 515820 15000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_14 : Cover (Positive (entry 101 1 11 25 128337 515820 15000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_15 : Cover (Positive (entry 161 1 11 23 128337 515820 15000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_16 : Cover (Positive (entry 50 2 10 31 256675 515820 15000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_17 : Cover (Positive (entry 64 2 10 1 256675 265410 265410)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_18 : Cover (Positive (entry 101 2 10 1 256675 470820 60000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_19 : Cover (Positive (entry 161 2 10 1 256675 470820 60000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_20 : Cover (Positive (entry 50 3 9 1 385013 470820 60000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_21 : Cover (Positive (entry 64 3 9 1 385013 470820 60000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_22 : Cover (Positive (entry 101 3 9 1 385013 500820 30000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩
theorem rp_23 : Cover (Positive (entry 161 3 9 1 385013 500820 30000)) 2733 2581 [2733] := ⟨by decide, by decide, by decide +kernel, rfl⟩

end Koala6978.Band2581.BooksSrc

end Merged_Band2581_BooksSrc


set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Band2581.BooksRoutes
open _root_.Research6969
open JointLedger (Book)
open Koala6978.Band2429.OrdinaryCell (Row)
open Koala6978.Band2429.OrdinaryRoute (Done Tail plain power_rect join grade_split)
open Koala6978.Band2581.BooksSrc

def b2950 : Book := ⟨215000000000000000, 2950, 91548561366000, 1920000000000⟩

namespace B2950
private theorem band0_a1_sub0 : Tail 2581 2733 b2950 260 23 23 10 1 0 :=
  (plain ⟨23, 23, 10, 1, 0, none, 128337, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a1 : Tail 2581 2733 b2950 260 23 23 10 1 0 := band0_a1_sub0
private theorem band0_a2_sub0 : Tail 2581 2733 b2950 260 23 23 10 2 0 :=
  (plain ⟨23, 23, 10, 2, 0, none, 256675, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a2 : Tail 2581 2733 b2950 260 23 23 10 2 0 := band0_a2_sub0
private theorem band0_a3_sub0 : Tail 2581 2733 b2950 260 23 23 10 3 0 :=
  (plain ⟨23, 23, 10, 3, 0, none, 385013, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a3 : Tail 2581 2733 b2950 260 23 23 10 3 0 := band0_a3_sub0
private theorem band0_a4_sub0 : Tail 2581 2733 b2950 260 23 23 10 4 0 :=
  (plain ⟨23, 23, 10, 4, 0, none, 513351, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a4 : Tail 2581 2733 b2950 260 23 23 10 4 0 := band0_a4_sub0
private theorem band0_a5_sub0 : Tail 2581 2733 b2950 260 23 23 10 5 0 :=
  (plain ⟨23, 23, 10, 5, 0, none, 641689, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a5 : Tail 2581 2733 b2950 260 23 23 10 5 0 := band0_a5_sub0
private theorem band0_a6_sub0 : Tail 2581 2733 b2950 260 23 23 10 6 0 :=
  (plain ⟨23, 23, 10, 6, 0, none, 770027, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a6 : Tail 2581 2733 b2950 260 23 23 10 6 0 := band0_a6_sub0
private theorem band0_a7_sub0 : Tail 2581 2733 b2950 260 23 23 10 7 0 :=
  (plain ⟨23, 23, 10, 7, 0, none, 898365, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band0_a7 : Tail 2581 2733 b2950 260 23 23 10 7 0 := band0_a7_sub0
private theorem band1_a1_sub0 : Tail 2581 2733 b2950 260 24 25 10 1 0 :=
  (plain ⟨24, 25, 10, 1, 0, none, 128337, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a1_sub1 : Tail 2581 2733 b2950 260 26 27 10 1 0 :=
  (plain ⟨26, 27, 10, 1, 0, none, 128337, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a1 : Tail 2581 2733 b2950 260 24 27 10 1 0 := (grade_split (middle := 26) band1_a1_sub0 band1_a1_sub1)
private theorem band1_a2_sub0 : Tail 2581 2733 b2950 260 24 25 10 2 0 :=
  (plain ⟨24, 25, 10, 2, 0, none, 256675, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a2_sub1 : Tail 2581 2733 b2950 260 26 27 10 2 0 :=
  (plain ⟨26, 27, 10, 2, 0, none, 256675, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a2 : Tail 2581 2733 b2950 260 24 27 10 2 0 := (grade_split (middle := 26) band1_a2_sub0 band1_a2_sub1)
private theorem band1_a3_sub0 : Tail 2581 2733 b2950 260 24 25 10 3 0 :=
  (plain ⟨24, 25, 10, 3, 0, none, 385013, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a3_sub1 : Tail 2581 2733 b2950 260 26 27 10 3 0 :=
  (plain ⟨26, 27, 10, 3, 0, none, 385013, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a3 : Tail 2581 2733 b2950 260 24 27 10 3 0 := (grade_split (middle := 26) band1_a3_sub0 band1_a3_sub1)
private theorem band1_a4_sub0 : Tail 2581 2733 b2950 260 24 25 10 4 0 :=
  (plain ⟨24, 25, 10, 4, 0, none, 513351, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a4_sub1 : Tail 2581 2733 b2950 260 26 27 10 4 0 :=
  (plain ⟨26, 27, 10, 4, 0, none, 513351, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a4 : Tail 2581 2733 b2950 260 24 27 10 4 0 := (grade_split (middle := 26) band1_a4_sub0 band1_a4_sub1)
private theorem band1_a5_sub0 : Tail 2581 2733 b2950 260 24 25 10 5 0 :=
  (plain ⟨24, 25, 10, 5, 0, none, 641689, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a5_sub1 : Tail 2581 2733 b2950 260 26 27 10 5 0 :=
  (plain ⟨26, 27, 10, 5, 0, none, 641689, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a5 : Tail 2581 2733 b2950 260 24 27 10 5 0 := (grade_split (middle := 26) band1_a5_sub0 band1_a5_sub1)
private theorem band1_a6_sub0 : Tail 2581 2733 b2950 260 24 25 10 6 0 :=
  (plain ⟨24, 25, 10, 6, 0, none, 770027, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
private theorem band1_a6_sub1 : Tail 2581 2733 b2950 260 26 27 10 6 0 :=
  (plain ⟨26, 27, 10, 6, 0, none, 770027, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band1_a6 : Tail 2581 2733 b2950 260 24 27 10 6 0 := (grade_split (middle := 26) band1_a6_sub0 band1_a6_sub1)
private theorem band2_a1_sub0 : Tail 2581 2733 b2950 260 28 32 10 1 0 :=
  (plain ⟨28, 32, 10, 1, 0, none, 128337, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band2_a1 : Tail 2581 2733 b2950 260 28 32 10 1 0 := band2_a1_sub0
private theorem band2_a2_sub0 : Tail 2581 2733 b2950 260 28 32 10 2 0 :=
  (plain ⟨28, 32, 10, 2, 0, none, 256675, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band2_a2 : Tail 2581 2733 b2950 260 28 32 10 2 0 := band2_a2_sub0
private theorem band2_a3_sub0 : Tail 2581 2733 b2950 260 28 32 10 3 0 :=
  (plain ⟨28, 32, 10, 3, 0, none, 385013, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band2_a3 : Tail 2581 2733 b2950 260 28 32 10 3 0 := band2_a3_sub0
private theorem band2_a4_sub0 : Tail 2581 2733 b2950 260 28 32 10 4 0 :=
  (plain ⟨28, 32, 10, 4, 0, none, 513351, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band2_a4 : Tail 2581 2733 b2950 260 28 32 10 4 0 := band2_a4_sub0
private theorem band2_a5_sub0 : Tail 2581 2733 b2950 260 28 32 10 5 0 :=
  (plain ⟨28, 32, 10, 5, 0, none, 641689, [], .marked⟩ (by decide +kernel) (by decide) (by decide))
theorem band2_a5 : Tail 2581 2733 b2950 260 28 32 10 5 0 := band2_a5_sub0
private theorem band3_a1_sub0 : Tail 2581 2733 b2950 260 33 40 10 1 0 :=
  (join (plain ⟨33, 40, 10, 1, 0, some 48, 128337, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 1, 49, none⟩ 128337 515820 15000 (by decide) (by decide) rp_0 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub1 : Tail 2581 2733 b2950 260 41 44 10 1 0 :=
  (join (plain ⟨41, 44, 10, 1, 0, some 38, 128337, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 1, 39, none⟩ 128337 515820 15000 (by decide) (by decide) rp_1 (by decide) (by decide) (by decide)))
private theorem band3_a1_sub2 : Tail 2581 2733 b2950 260 45 49 10 1 0 :=
  (join (plain ⟨45, 49, 10, 1, 0, some 36, 128337, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 1, 37, none⟩ 128337 515820 15000 (by decide) (by decide) rp_2 (by decide) (by decide) (by decide)))
theorem band3_a1 : Tail 2581 2733 b2950 260 33 49 10 1 0 := (grade_split (middle := 41) band3_a1_sub0 (grade_split (middle := 45) band3_a1_sub1 band3_a1_sub2))
private theorem band3_a2_sub0 : Tail 2581 2733 b2950 260 33 40 10 2 0 :=
  (join (plain ⟨33, 40, 10, 2, 0, some 46, 256675, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 2, 47, none⟩ 256675 515820 15000 (by decide) (by decide) rp_3 (by decide) (by decide) (by decide)))
private theorem band3_a2_sub1 : Tail 2581 2733 b2950 260 41 44 10 2 0 :=
  (join (plain ⟨41, 44, 10, 2, 0, some 34, 256675, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 2, 35, none⟩ 256675 515820 15000 (by decide) (by decide) rp_4 (by decide) (by decide) (by decide)))
private theorem band3_a2_sub2 : Tail 2581 2733 b2950 260 45 49 10 2 0 :=
  (join (plain ⟨45, 49, 10, 2, 0, some 32, 256675, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 2, 33, none⟩ 256675 515820 15000 (by decide) (by decide) rp_5 (by decide) (by decide) (by decide)))
theorem band3_a2 : Tail 2581 2733 b2950 260 33 49 10 2 0 := (grade_split (middle := 41) band3_a2_sub0 (grade_split (middle := 45) band3_a2_sub1 band3_a2_sub2))
private theorem band3_a3_sub0 : Tail 2581 2733 b2950 260 33 40 10 3 0 :=
  (join (plain ⟨33, 40, 10, 3, 0, some 34, 385013, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (join (plain ⟨33, 40, 10, 3, 35, some 42, 385013, [src_0], .marked⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 3, 43, none⟩ 385013 515820 15000 (by decide) (by decide) rp_6 (by decide) (by decide) (by decide))))
private theorem band3_a3_sub1 : Tail 2581 2733 b2950 260 41 44 10 3 0 :=
  (join (plain ⟨41, 44, 10, 3, 0, some 0, 385013, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 3, 1, none⟩ 385013 430820 100000 (by decide) (by decide) rp_7 (by decide) (by decide) (by decide)))
private theorem band3_a3_sub2 : Tail 2581 2733 b2950 260 45 49 10 3 0 :=
  (join (plain ⟨45, 49, 10, 3, 0, some 0, 385013, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 3, 1, none⟩ 385013 470820 60000 (by decide) (by decide) rp_8 (by decide) (by decide) (by decide)))
theorem band3_a3 : Tail 2581 2733 b2950 260 33 49 10 3 0 := (grade_split (middle := 41) band3_a3_sub0 (grade_split (middle := 45) band3_a3_sub1 band3_a3_sub2))
private theorem band3_a4_sub0 : Tail 2581 2733 b2950 260 33 40 10 4 0 :=
  (join (plain ⟨33, 40, 10, 4, 0, some 0, 513351, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨33, 40, 10, 4, 1, none⟩ 513351 470820 60000 (by decide) (by decide) rp_9 (by decide) (by decide) (by decide)))
private theorem band3_a4_sub1 : Tail 2581 2733 b2950 260 41 44 10 4 0 :=
  (join (plain ⟨41, 44, 10, 4, 0, some 0, 513351, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨41, 44, 10, 4, 1, none⟩ 513351 500820 30000 (by decide) (by decide) rp_10 (by decide) (by decide) (by decide)))
private theorem band3_a4_sub2 : Tail 2581 2733 b2950 260 45 49 10 4 0 :=
  (join (plain ⟨45, 49, 10, 4, 0, some 0, 513351, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨45, 49, 10, 4, 1, none⟩ 513351 500820 30000 (by decide) (by decide) rp_11 (by decide) (by decide) (by decide)))
theorem band3_a4 : Tail 2581 2733 b2950 260 33 49 10 4 0 := (grade_split (middle := 41) band3_a4_sub0 (grade_split (middle := 45) band3_a4_sub1 band3_a4_sub2))
private theorem band4_a1_sub0 : Tail 2581 2733 b2950 260 50 63 12 1 0 :=
  (join (plain ⟨50, 63, 12, 1, 0, some 34, 128337, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 1, 35, none⟩ 128337 515820 15000 (by decide) (by decide) rp_12 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub1 : Tail 2581 2733 b2950 260 64 100 12 1 0 :=
  (join (plain ⟨64, 100, 12, 1, 0, some 28, 128337, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 1, 29, none⟩ 128337 515820 15000 (by decide) (by decide) rp_13 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub2 : Tail 2581 2733 b2950 260 101 160 12 1 0 :=
  (join (plain ⟨101, 160, 12, 1, 0, some 24, 128337, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 1, 25, none⟩ 128337 515820 15000 (by decide) (by decide) rp_14 (by decide) (by decide) (by decide)))
private theorem band4_a1_sub3 : Tail 2581 2733 b2950 260 161 260 12 1 0 :=
  (join (plain ⟨161, 260, 12, 1, 0, some 22, 128337, [], .affine⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 1, 23, none⟩ 128337 515820 15000 (by decide) (by decide) rp_15 (by decide) (by decide) (by decide)))
theorem band4_a1 : Tail 2581 2733 b2950 260 50 260 12 1 0 := (grade_split (middle := 64) band4_a1_sub0 (grade_split (middle := 101) band4_a1_sub1 (grade_split (middle := 161) band4_a1_sub2 band4_a1_sub3)))
private theorem band4_a2_sub0 : Tail 2581 2733 b2950 260 50 63 12 2 0 :=
  (join (plain ⟨50, 63, 12, 2, 0, some 30, 256675, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 2, 31, none⟩ 256675 515820 15000 (by decide) (by decide) rp_16 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub1 : Tail 2581 2733 b2950 260 64 100 12 2 0 :=
  (join (plain ⟨64, 100, 12, 2, 0, some 0, 256675, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 2, 1, none⟩ 256675 265410 265410 (by decide) (by decide) rp_17 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub2 : Tail 2581 2733 b2950 260 101 160 12 2 0 :=
  (join (plain ⟨101, 160, 12, 2, 0, some 0, 256675, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 2, 1, none⟩ 256675 470820 60000 (by decide) (by decide) rp_18 (by decide) (by decide) (by decide)))
private theorem band4_a2_sub3 : Tail 2581 2733 b2950 260 161 260 12 2 0 :=
  (join (plain ⟨161, 260, 12, 2, 0, some 0, 256675, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 2, 1, none⟩ 256675 470820 60000 (by decide) (by decide) rp_19 (by decide) (by decide) (by decide)))
theorem band4_a2 : Tail 2581 2733 b2950 260 50 260 12 2 0 := (grade_split (middle := 64) band4_a2_sub0 (grade_split (middle := 101) band4_a2_sub1 (grade_split (middle := 161) band4_a2_sub2 band4_a2_sub3)))
private theorem band4_a3_sub0 : Tail 2581 2733 b2950 260 50 63 12 3 0 :=
  (join (plain ⟨50, 63, 12, 3, 0, some 0, 385013, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨50, 63, 12, 3, 1, none⟩ 385013 470820 60000 (by decide) (by decide) rp_20 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub1 : Tail 2581 2733 b2950 260 64 100 12 3 0 :=
  (join (plain ⟨64, 100, 12, 3, 0, some 0, 385013, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨64, 100, 12, 3, 1, none⟩ 385013 470820 60000 (by decide) (by decide) rp_21 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub2 : Tail 2581 2733 b2950 260 101 160 12 3 0 :=
  (join (plain ⟨101, 160, 12, 3, 0, some 0, 385013, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨101, 160, 12, 3, 1, none⟩ 385013 500820 30000 (by decide) (by decide) rp_22 (by decide) (by decide) (by decide)))
private theorem band4_a3_sub3 : Tail 2581 2733 b2950 260 161 260 12 3 0 :=
  (join (plain ⟨161, 260, 12, 3, 0, some 0, 385013, [], .surface⟩ (by decide +kernel) (by decide) (by decide)) (power_rect ⟨161, 260, 12, 3, 1, none⟩ 385013 500820 30000 (by decide) (by decide) rp_23 (by decide) (by decide) (by decide)))
theorem band4_a3 : Tail 2581 2733 b2950 260 50 260 12 3 0 := (grade_split (middle := 64) band4_a3_sub0 (grade_split (middle := 101) band4_a3_sub1 (grade_split (middle := 161) band4_a3_sub2 band4_a3_sub3)))
theorem catalogue : Koala6978.Band2429.OrdinaryComplete.Catalogue 2581 2733 b2950 260 := by
  intro b a ha hmax; fin_cases b
  · change a ≤ 7 at hmax; interval_cases a
    · exact band0_a1
    · exact band0_a2
    · exact band0_a3
    · exact band0_a4
    · exact band0_a5
    · exact band0_a6
    · exact band0_a7
  · change a ≤ 6 at hmax; interval_cases a
    · exact band1_a1
    · exact band1_a2
    · exact band1_a3
    · exact band1_a4
    · exact band1_a5
    · exact band1_a6
  · change a ≤ 5 at hmax; interval_cases a
    · exact band2_a1
    · exact band2_a2
    · exact band2_a3
    · exact band2_a4
    · exact band2_a5
  · change a ≤ 4 at hmax; interval_cases a
    · exact band3_a1
    · exact band3_a2
    · exact band3_a3
    · exact band3_a4
  · change a ≤ 3 at hmax; interval_cases a
    · exact band4_a1
    · exact band4_a2
    · exact band4_a3
end B2950

end Koala6978.Band2581.BooksRoutes

end Merged_Band2581_BooksRoutes


set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 1200000

namespace Koala6978.Band2581.Books
noncomputable section

open K1 (K I p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960
open _root_.Research6969
open Far6969RescueGeometry (Model Family)
open Koala6978.Band2581.BooksRoutes (b2950)
open scoped Classical

private theorem small_b2950 : Koala6978.Band2429.OrdinaryCell.prices b2950 22 = true := by decide +kernel

theorem count_b2950 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Prefix6969Early.Packet F Crt b2950.fee b2950.ordinateCredit
      b2950.seedCredit 260 b2950.seedMass)
    (lo : 2581 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2733)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274798000000000000 :=
  Koala6978.Band2429.OrdinaryComplete.count (by decide) (by decide)
    Koala6978.Band2581.BooksRoutes.B2950.catalogue small_b2950 (by decide) F Crt P lo hi noPole res

end
end Koala6978.Band2581.Books
