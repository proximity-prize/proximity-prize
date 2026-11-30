import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0RootAttach
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableLift
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Table4Common B6407NativePlace BetaKernel.Table
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index

def poleSlot (i : Fin 98) : ℕ :=
  if i.val < 32 then 31+i.val
  else if i.val < 54 then 181+(i.val-32)
  else if i.val < 77 then 321+(i.val-54)
  else 463+(i.val-77)

theorem poleSlot_range (i : Fin 98) : 31≤poleSlot i := by
  unfold poleSlot; split_ifs <;> omega
theorem poleSlot_injective : Function.Injective poleSlot := by
  intro i j h; apply Fin.ext; unfold poleSlot at h
  split_ifs at h <;> omega

noncomputable def poleCounts {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {es : Finset L} {ns : Finset I}
    (exterior : ExteriorAssignment data es) (nodes : NodeAssignment data ns) (i : Fin 98) : ℚ :=
  if hi : i.val<32 then count es exterior.tag ⟨i.val,hi⟩
  else count ns nodes.tag ⟨i.val-32,by rw [nodePalette_length]; have := i.isLt; omega⟩

noncomputable def withSmallBatches {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns : Finset I}
    (roots : ExteriorRootAssignment data rs) (exterior : ExteriorAssignment data es)
    (nodes : NodeAssignment data ns) (other : ℕ → ℚ) : ℕ → ℚ :=
  exteriorRootCoordinates roots (overlay poleSlot (poleCounts exterior nodes) other)

def poleRowIndex (i : Fin 98) : ℕ := ![57,415,205,252,413,49,373,94,356,477,241,316,392,183,335,195,323,99,333,216,102,375,76,199,274,143,271,83,330,90,201,213,191,234,110,404,43,88,439,403,304,146,140,416,226,180,431,147,120,260,187,446,267,266,18,255,29,473,303,69,407,231,377,160,7,451,210,334,81,257,97,343,30,105,6,408,24,186,307,203,200,37,224,454,65,401,84,82,438,170,268,265,142,108,77,464,25,218] i

private theorem checkPole0 : checkLift poleSlot (nonnegRow (0 : Fin 98)) (sourceRow BetaKernel.j0.rows 57) 1 1=true := by decide +kernel
private theorem checkPole1 : checkLift poleSlot (nonnegRow (1 : Fin 98)) (sourceRow BetaKernel.j0.rows 415) 1 1=true := by decide +kernel
private theorem checkPole2 : checkLift poleSlot (nonnegRow (2 : Fin 98)) (sourceRow BetaKernel.j0.rows 205) 1 1=true := by decide +kernel
private theorem checkPole3 : checkLift poleSlot (nonnegRow (3 : Fin 98)) (sourceRow BetaKernel.j0.rows 252) 1 1=true := by decide +kernel
private theorem checkPole4 : checkLift poleSlot (nonnegRow (4 : Fin 98)) (sourceRow BetaKernel.j0.rows 413) 1 1=true := by decide +kernel
private theorem checkPole5 : checkLift poleSlot (nonnegRow (5 : Fin 98)) (sourceRow BetaKernel.j0.rows 49) 1 1=true := by decide +kernel
private theorem checkPole6 : checkLift poleSlot (nonnegRow (6 : Fin 98)) (sourceRow BetaKernel.j0.rows 373) 1 1=true := by decide +kernel
private theorem checkPole7 : checkLift poleSlot (nonnegRow (7 : Fin 98)) (sourceRow BetaKernel.j0.rows 94) 1 1=true := by decide +kernel
private theorem checkPole8 : checkLift poleSlot (nonnegRow (8 : Fin 98)) (sourceRow BetaKernel.j0.rows 356) 1 1=true := by decide +kernel
private theorem checkPole9 : checkLift poleSlot (nonnegRow (9 : Fin 98)) (sourceRow BetaKernel.j0.rows 477) 1 1=true := by decide +kernel
private theorem checkPole10 : checkLift poleSlot (nonnegRow (10 : Fin 98)) (sourceRow BetaKernel.j0.rows 241) 1 1=true := by decide +kernel
private theorem checkPole11 : checkLift poleSlot (nonnegRow (11 : Fin 98)) (sourceRow BetaKernel.j0.rows 316) 1 1=true := by decide +kernel
private theorem checkPole12 : checkLift poleSlot (nonnegRow (12 : Fin 98)) (sourceRow BetaKernel.j0.rows 392) 1 1=true := by decide +kernel
private theorem checkPole13 : checkLift poleSlot (nonnegRow (13 : Fin 98)) (sourceRow BetaKernel.j0.rows 183) 1 1=true := by decide +kernel
private theorem checkPole14 : checkLift poleSlot (nonnegRow (14 : Fin 98)) (sourceRow BetaKernel.j0.rows 335) 1 1=true := by decide +kernel
private theorem checkPole15 : checkLift poleSlot (nonnegRow (15 : Fin 98)) (sourceRow BetaKernel.j0.rows 195) 1 1=true := by decide +kernel
private theorem checkPole16 : checkLift poleSlot (nonnegRow (16 : Fin 98)) (sourceRow BetaKernel.j0.rows 323) 1 1=true := by decide +kernel
private theorem checkPole17 : checkLift poleSlot (nonnegRow (17 : Fin 98)) (sourceRow BetaKernel.j0.rows 99) 1 1=true := by decide +kernel
private theorem checkPole18 : checkLift poleSlot (nonnegRow (18 : Fin 98)) (sourceRow BetaKernel.j0.rows 333) 1 1=true := by decide +kernel
private theorem checkPole19 : checkLift poleSlot (nonnegRow (19 : Fin 98)) (sourceRow BetaKernel.j0.rows 216) 1 1=true := by decide +kernel
private theorem checkPole20 : checkLift poleSlot (nonnegRow (20 : Fin 98)) (sourceRow BetaKernel.j0.rows 102) 1 1=true := by decide +kernel
private theorem checkPole21 : checkLift poleSlot (nonnegRow (21 : Fin 98)) (sourceRow BetaKernel.j0.rows 375) 1 1=true := by decide +kernel
private theorem checkPole22 : checkLift poleSlot (nonnegRow (22 : Fin 98)) (sourceRow BetaKernel.j0.rows 76) 1 1=true := by decide +kernel
private theorem checkPole23 : checkLift poleSlot (nonnegRow (23 : Fin 98)) (sourceRow BetaKernel.j0.rows 199) 1 1=true := by decide +kernel
private theorem checkPole24 : checkLift poleSlot (nonnegRow (24 : Fin 98)) (sourceRow BetaKernel.j0.rows 274) 1 1=true := by decide +kernel
private theorem checkPole25 : checkLift poleSlot (nonnegRow (25 : Fin 98)) (sourceRow BetaKernel.j0.rows 143) 1 1=true := by decide +kernel
private theorem checkPole26 : checkLift poleSlot (nonnegRow (26 : Fin 98)) (sourceRow BetaKernel.j0.rows 271) 1 1=true := by decide +kernel
private theorem checkPole27 : checkLift poleSlot (nonnegRow (27 : Fin 98)) (sourceRow BetaKernel.j0.rows 83) 1 1=true := by decide +kernel
private theorem checkPole28 : checkLift poleSlot (nonnegRow (28 : Fin 98)) (sourceRow BetaKernel.j0.rows 330) 1 1=true := by decide +kernel
private theorem checkPole29 : checkLift poleSlot (nonnegRow (29 : Fin 98)) (sourceRow BetaKernel.j0.rows 90) 1 1=true := by decide +kernel
private theorem checkPole30 : checkLift poleSlot (nonnegRow (30 : Fin 98)) (sourceRow BetaKernel.j0.rows 201) 1 1=true := by decide +kernel
private theorem checkPole31 : checkLift poleSlot (nonnegRow (31 : Fin 98)) (sourceRow BetaKernel.j0.rows 213) 1 1=true := by decide +kernel
private theorem checkPole32 : checkLift poleSlot (nonnegRow (32 : Fin 98)) (sourceRow BetaKernel.j0.rows 191) 1 1=true := by decide +kernel
private theorem checkPole33 : checkLift poleSlot (nonnegRow (33 : Fin 98)) (sourceRow BetaKernel.j0.rows 234) 1 1=true := by decide +kernel
private theorem checkPole34 : checkLift poleSlot (nonnegRow (34 : Fin 98)) (sourceRow BetaKernel.j0.rows 110) 1 1=true := by decide +kernel
private theorem checkPole35 : checkLift poleSlot (nonnegRow (35 : Fin 98)) (sourceRow BetaKernel.j0.rows 404) 1 1=true := by decide +kernel
private theorem checkPole36 : checkLift poleSlot (nonnegRow (36 : Fin 98)) (sourceRow BetaKernel.j0.rows 43) 1 1=true := by decide +kernel
private theorem checkPole37 : checkLift poleSlot (nonnegRow (37 : Fin 98)) (sourceRow BetaKernel.j0.rows 88) 1 1=true := by decide +kernel
private theorem checkPole38 : checkLift poleSlot (nonnegRow (38 : Fin 98)) (sourceRow BetaKernel.j0.rows 439) 1 1=true := by decide +kernel
private theorem checkPole39 : checkLift poleSlot (nonnegRow (39 : Fin 98)) (sourceRow BetaKernel.j0.rows 403) 1 1=true := by decide +kernel
private theorem checkPole40 : checkLift poleSlot (nonnegRow (40 : Fin 98)) (sourceRow BetaKernel.j0.rows 304) 1 1=true := by decide +kernel
private theorem checkPole41 : checkLift poleSlot (nonnegRow (41 : Fin 98)) (sourceRow BetaKernel.j0.rows 146) 1 1=true := by decide +kernel
private theorem checkPole42 : checkLift poleSlot (nonnegRow (42 : Fin 98)) (sourceRow BetaKernel.j0.rows 140) 1 1=true := by decide +kernel
private theorem checkPole43 : checkLift poleSlot (nonnegRow (43 : Fin 98)) (sourceRow BetaKernel.j0.rows 416) 1 1=true := by decide +kernel
private theorem checkPole44 : checkLift poleSlot (nonnegRow (44 : Fin 98)) (sourceRow BetaKernel.j0.rows 226) 1 1=true := by decide +kernel
private theorem checkPole45 : checkLift poleSlot (nonnegRow (45 : Fin 98)) (sourceRow BetaKernel.j0.rows 180) 1 1=true := by decide +kernel
private theorem checkPole46 : checkLift poleSlot (nonnegRow (46 : Fin 98)) (sourceRow BetaKernel.j0.rows 431) 1 1=true := by decide +kernel
private theorem checkPole47 : checkLift poleSlot (nonnegRow (47 : Fin 98)) (sourceRow BetaKernel.j0.rows 147) 1 1=true := by decide +kernel
private theorem checkPole48 : checkLift poleSlot (nonnegRow (48 : Fin 98)) (sourceRow BetaKernel.j0.rows 120) 1 1=true := by decide +kernel
private theorem checkPole49 : checkLift poleSlot (nonnegRow (49 : Fin 98)) (sourceRow BetaKernel.j0.rows 260) 1 1=true := by decide +kernel
private theorem checkPole50 : checkLift poleSlot (nonnegRow (50 : Fin 98)) (sourceRow BetaKernel.j0.rows 187) 1 1=true := by decide +kernel
private theorem checkPole51 : checkLift poleSlot (nonnegRow (51 : Fin 98)) (sourceRow BetaKernel.j0.rows 446) 1 1=true := by decide +kernel
private theorem checkPole52 : checkLift poleSlot (nonnegRow (52 : Fin 98)) (sourceRow BetaKernel.j0.rows 267) 1 1=true := by decide +kernel
private theorem checkPole53 : checkLift poleSlot (nonnegRow (53 : Fin 98)) (sourceRow BetaKernel.j0.rows 266) 1 1=true := by decide +kernel
private theorem checkPole54 : checkLift poleSlot (nonnegRow (54 : Fin 98)) (sourceRow BetaKernel.j0.rows 18) 1 1=true := by decide +kernel
private theorem checkPole55 : checkLift poleSlot (nonnegRow (55 : Fin 98)) (sourceRow BetaKernel.j0.rows 255) 1 1=true := by decide +kernel
private theorem checkPole56 : checkLift poleSlot (nonnegRow (56 : Fin 98)) (sourceRow BetaKernel.j0.rows 29) 1 1=true := by decide +kernel
private theorem checkPole57 : checkLift poleSlot (nonnegRow (57 : Fin 98)) (sourceRow BetaKernel.j0.rows 473) 1 1=true := by decide +kernel
private theorem checkPole58 : checkLift poleSlot (nonnegRow (58 : Fin 98)) (sourceRow BetaKernel.j0.rows 303) 1 1=true := by decide +kernel
private theorem checkPole59 : checkLift poleSlot (nonnegRow (59 : Fin 98)) (sourceRow BetaKernel.j0.rows 69) 1 1=true := by decide +kernel
private theorem checkPole60 : checkLift poleSlot (nonnegRow (60 : Fin 98)) (sourceRow BetaKernel.j0.rows 407) 1 1=true := by decide +kernel
private theorem checkPole61 : checkLift poleSlot (nonnegRow (61 : Fin 98)) (sourceRow BetaKernel.j0.rows 231) 1 1=true := by decide +kernel
private theorem checkPole62 : checkLift poleSlot (nonnegRow (62 : Fin 98)) (sourceRow BetaKernel.j0.rows 377) 1 1=true := by decide +kernel
private theorem checkPole63 : checkLift poleSlot (nonnegRow (63 : Fin 98)) (sourceRow BetaKernel.j0.rows 160) 1 1=true := by decide +kernel
private theorem checkPole64 : checkLift poleSlot (nonnegRow (64 : Fin 98)) (sourceRow BetaKernel.j0.rows 7) 1 1=true := by decide +kernel
private theorem checkPole65 : checkLift poleSlot (nonnegRow (65 : Fin 98)) (sourceRow BetaKernel.j0.rows 451) 1 1=true := by decide +kernel
private theorem checkPole66 : checkLift poleSlot (nonnegRow (66 : Fin 98)) (sourceRow BetaKernel.j0.rows 210) 1 1=true := by decide +kernel
private theorem checkPole67 : checkLift poleSlot (nonnegRow (67 : Fin 98)) (sourceRow BetaKernel.j0.rows 334) 1 1=true := by decide +kernel
private theorem checkPole68 : checkLift poleSlot (nonnegRow (68 : Fin 98)) (sourceRow BetaKernel.j0.rows 81) 1 1=true := by decide +kernel
private theorem checkPole69 : checkLift poleSlot (nonnegRow (69 : Fin 98)) (sourceRow BetaKernel.j0.rows 257) 1 1=true := by decide +kernel
private theorem checkPole70 : checkLift poleSlot (nonnegRow (70 : Fin 98)) (sourceRow BetaKernel.j0.rows 97) 1 1=true := by decide +kernel
private theorem checkPole71 : checkLift poleSlot (nonnegRow (71 : Fin 98)) (sourceRow BetaKernel.j0.rows 343) 1 1=true := by decide +kernel
private theorem checkPole72 : checkLift poleSlot (nonnegRow (72 : Fin 98)) (sourceRow BetaKernel.j0.rows 30) 1 1=true := by decide +kernel
private theorem checkPole73 : checkLift poleSlot (nonnegRow (73 : Fin 98)) (sourceRow BetaKernel.j0.rows 105) 1 1=true := by decide +kernel
private theorem checkPole74 : checkLift poleSlot (nonnegRow (74 : Fin 98)) (sourceRow BetaKernel.j0.rows 6) 1 1=true := by decide +kernel
private theorem checkPole75 : checkLift poleSlot (nonnegRow (75 : Fin 98)) (sourceRow BetaKernel.j0.rows 408) 1 1=true := by decide +kernel
private theorem checkPole76 : checkLift poleSlot (nonnegRow (76 : Fin 98)) (sourceRow BetaKernel.j0.rows 24) 1 1=true := by decide +kernel
private theorem checkPole77 : checkLift poleSlot (nonnegRow (77 : Fin 98)) (sourceRow BetaKernel.j0.rows 186) 1 1=true := by decide +kernel
private theorem checkPole78 : checkLift poleSlot (nonnegRow (78 : Fin 98)) (sourceRow BetaKernel.j0.rows 307) 1 1=true := by decide +kernel
private theorem checkPole79 : checkLift poleSlot (nonnegRow (79 : Fin 98)) (sourceRow BetaKernel.j0.rows 203) 1 1=true := by decide +kernel
private theorem checkPole80 : checkLift poleSlot (nonnegRow (80 : Fin 98)) (sourceRow BetaKernel.j0.rows 200) 1 1=true := by decide +kernel
private theorem checkPole81 : checkLift poleSlot (nonnegRow (81 : Fin 98)) (sourceRow BetaKernel.j0.rows 37) 1 1=true := by decide +kernel
private theorem checkPole82 : checkLift poleSlot (nonnegRow (82 : Fin 98)) (sourceRow BetaKernel.j0.rows 224) 1 1=true := by decide +kernel
private theorem checkPole83 : checkLift poleSlot (nonnegRow (83 : Fin 98)) (sourceRow BetaKernel.j0.rows 454) 1 1=true := by decide +kernel
private theorem checkPole84 : checkLift poleSlot (nonnegRow (84 : Fin 98)) (sourceRow BetaKernel.j0.rows 65) 1 1=true := by decide +kernel
private theorem checkPole85 : checkLift poleSlot (nonnegRow (85 : Fin 98)) (sourceRow BetaKernel.j0.rows 401) 1 1=true := by decide +kernel
private theorem checkPole86 : checkLift poleSlot (nonnegRow (86 : Fin 98)) (sourceRow BetaKernel.j0.rows 84) 1 1=true := by decide +kernel
private theorem checkPole87 : checkLift poleSlot (nonnegRow (87 : Fin 98)) (sourceRow BetaKernel.j0.rows 82) 1 1=true := by decide +kernel
private theorem checkPole88 : checkLift poleSlot (nonnegRow (88 : Fin 98)) (sourceRow BetaKernel.j0.rows 438) 1 1=true := by decide +kernel
private theorem checkPole89 : checkLift poleSlot (nonnegRow (89 : Fin 98)) (sourceRow BetaKernel.j0.rows 170) 1 1=true := by decide +kernel
private theorem checkPole90 : checkLift poleSlot (nonnegRow (90 : Fin 98)) (sourceRow BetaKernel.j0.rows 268) 1 1=true := by decide +kernel
private theorem checkPole91 : checkLift poleSlot (nonnegRow (91 : Fin 98)) (sourceRow BetaKernel.j0.rows 265) 1 1=true := by decide +kernel
private theorem checkPole92 : checkLift poleSlot (nonnegRow (92 : Fin 98)) (sourceRow BetaKernel.j0.rows 142) 1 1=true := by decide +kernel
private theorem checkPole93 : checkLift poleSlot (nonnegRow (93 : Fin 98)) (sourceRow BetaKernel.j0.rows 108) 1 1=true := by decide +kernel
private theorem checkPole94 : checkLift poleSlot (nonnegRow (94 : Fin 98)) (sourceRow BetaKernel.j0.rows 77) 1 1=true := by decide +kernel
private theorem checkPole95 : checkLift poleSlot (nonnegRow (95 : Fin 98)) (sourceRow BetaKernel.j0.rows 464) 1 1=true := by decide +kernel
private theorem checkPole96 : checkLift poleSlot (nonnegRow (96 : Fin 98)) (sourceRow BetaKernel.j0.rows 25) 1 1=true := by decide +kernel
private theorem checkPole97 : checkLift poleSlot (nonnegRow (97 : Fin 98)) (sourceRow BetaKernel.j0.rows 218) 1 1=true := by decide +kernel

theorem poleRows_hold {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns : Finset I}
    (roots : ExteriorRootAssignment data rs) (exterior : ExteriorAssignment data es)
    (nodes : NodeAssignment data ns) (other : ℕ → ℚ) (row : Fin 98) :
    BetaKernel.j0.Holds (withSmallBatches roots exterior nodes other) (poleRowIndex row) := by
  let y := poleCounts exterior nodes
  let x := withSmallBatches roots exterior nodes other
  have nn (i : Fin 98) : 0≤y i := by
    unfold y poleCounts; split_ifs <;> positivity
  have slot (i : Fin 98) : x (poleSlot i) = y i := by
    unfold x withSmallBatches exteriorRootCoordinates
    rw [dite_eq_right (by have := poleSlot_range i; omega)]
    exact overlay_slot poleSlot poleSlot_injective (fun j => by have := poleSlot_range j; omega) y other i
  have zero : x 0=1 := by
    unfold x withSmallBatches exteriorRootCoordinates
    rw [dite_eq_right (by decide)]
    exact overlay_zero poleSlot y other
  fin_cases row
  · change (sourceRow BetaKernel.j0.rows 57).Holds x
    exact checkLift_sound poleSlot (nonnegRow (0 : Fin 98)) _ 1 1 checkPole0 y x zero slot
      (nonnegRow_sat y 0 (nn 0))
  · change (sourceRow BetaKernel.j0.rows 415).Holds x
    exact checkLift_sound poleSlot (nonnegRow (1 : Fin 98)) _ 1 1 checkPole1 y x zero slot
      (nonnegRow_sat y 1 (nn 1))
  · change (sourceRow BetaKernel.j0.rows 205).Holds x
    exact checkLift_sound poleSlot (nonnegRow (2 : Fin 98)) _ 1 1 checkPole2 y x zero slot
      (nonnegRow_sat y 2 (nn 2))
  · change (sourceRow BetaKernel.j0.rows 252).Holds x
    exact checkLift_sound poleSlot (nonnegRow (3 : Fin 98)) _ 1 1 checkPole3 y x zero slot
      (nonnegRow_sat y 3 (nn 3))
  · change (sourceRow BetaKernel.j0.rows 413).Holds x
    exact checkLift_sound poleSlot (nonnegRow (4 : Fin 98)) _ 1 1 checkPole4 y x zero slot
      (nonnegRow_sat y 4 (nn 4))
  · change (sourceRow BetaKernel.j0.rows 49).Holds x
    exact checkLift_sound poleSlot (nonnegRow (5 : Fin 98)) _ 1 1 checkPole5 y x zero slot
      (nonnegRow_sat y 5 (nn 5))
  · change (sourceRow BetaKernel.j0.rows 373).Holds x
    exact checkLift_sound poleSlot (nonnegRow (6 : Fin 98)) _ 1 1 checkPole6 y x zero slot
      (nonnegRow_sat y 6 (nn 6))
  · change (sourceRow BetaKernel.j0.rows 94).Holds x
    exact checkLift_sound poleSlot (nonnegRow (7 : Fin 98)) _ 1 1 checkPole7 y x zero slot
      (nonnegRow_sat y 7 (nn 7))
  · change (sourceRow BetaKernel.j0.rows 356).Holds x
    exact checkLift_sound poleSlot (nonnegRow (8 : Fin 98)) _ 1 1 checkPole8 y x zero slot
      (nonnegRow_sat y 8 (nn 8))
  · change (sourceRow BetaKernel.j0.rows 477).Holds x
    exact checkLift_sound poleSlot (nonnegRow (9 : Fin 98)) _ 1 1 checkPole9 y x zero slot
      (nonnegRow_sat y 9 (nn 9))
  · change (sourceRow BetaKernel.j0.rows 241).Holds x
    exact checkLift_sound poleSlot (nonnegRow (10 : Fin 98)) _ 1 1 checkPole10 y x zero slot
      (nonnegRow_sat y 10 (nn 10))
  · change (sourceRow BetaKernel.j0.rows 316).Holds x
    exact checkLift_sound poleSlot (nonnegRow (11 : Fin 98)) _ 1 1 checkPole11 y x zero slot
      (nonnegRow_sat y 11 (nn 11))
  · change (sourceRow BetaKernel.j0.rows 392).Holds x
    exact checkLift_sound poleSlot (nonnegRow (12 : Fin 98)) _ 1 1 checkPole12 y x zero slot
      (nonnegRow_sat y 12 (nn 12))
  · change (sourceRow BetaKernel.j0.rows 183).Holds x
    exact checkLift_sound poleSlot (nonnegRow (13 : Fin 98)) _ 1 1 checkPole13 y x zero slot
      (nonnegRow_sat y 13 (nn 13))
  · change (sourceRow BetaKernel.j0.rows 335).Holds x
    exact checkLift_sound poleSlot (nonnegRow (14 : Fin 98)) _ 1 1 checkPole14 y x zero slot
      (nonnegRow_sat y 14 (nn 14))
  · change (sourceRow BetaKernel.j0.rows 195).Holds x
    exact checkLift_sound poleSlot (nonnegRow (15 : Fin 98)) _ 1 1 checkPole15 y x zero slot
      (nonnegRow_sat y 15 (nn 15))
  · change (sourceRow BetaKernel.j0.rows 323).Holds x
    exact checkLift_sound poleSlot (nonnegRow (16 : Fin 98)) _ 1 1 checkPole16 y x zero slot
      (nonnegRow_sat y 16 (nn 16))
  · change (sourceRow BetaKernel.j0.rows 99).Holds x
    exact checkLift_sound poleSlot (nonnegRow (17 : Fin 98)) _ 1 1 checkPole17 y x zero slot
      (nonnegRow_sat y 17 (nn 17))
  · change (sourceRow BetaKernel.j0.rows 333).Holds x
    exact checkLift_sound poleSlot (nonnegRow (18 : Fin 98)) _ 1 1 checkPole18 y x zero slot
      (nonnegRow_sat y 18 (nn 18))
  · change (sourceRow BetaKernel.j0.rows 216).Holds x
    exact checkLift_sound poleSlot (nonnegRow (19 : Fin 98)) _ 1 1 checkPole19 y x zero slot
      (nonnegRow_sat y 19 (nn 19))
  · change (sourceRow BetaKernel.j0.rows 102).Holds x
    exact checkLift_sound poleSlot (nonnegRow (20 : Fin 98)) _ 1 1 checkPole20 y x zero slot
      (nonnegRow_sat y 20 (nn 20))
  · change (sourceRow BetaKernel.j0.rows 375).Holds x
    exact checkLift_sound poleSlot (nonnegRow (21 : Fin 98)) _ 1 1 checkPole21 y x zero slot
      (nonnegRow_sat y 21 (nn 21))
  · change (sourceRow BetaKernel.j0.rows 76).Holds x
    exact checkLift_sound poleSlot (nonnegRow (22 : Fin 98)) _ 1 1 checkPole22 y x zero slot
      (nonnegRow_sat y 22 (nn 22))
  · change (sourceRow BetaKernel.j0.rows 199).Holds x
    exact checkLift_sound poleSlot (nonnegRow (23 : Fin 98)) _ 1 1 checkPole23 y x zero slot
      (nonnegRow_sat y 23 (nn 23))
  · change (sourceRow BetaKernel.j0.rows 274).Holds x
    exact checkLift_sound poleSlot (nonnegRow (24 : Fin 98)) _ 1 1 checkPole24 y x zero slot
      (nonnegRow_sat y 24 (nn 24))
  · change (sourceRow BetaKernel.j0.rows 143).Holds x
    exact checkLift_sound poleSlot (nonnegRow (25 : Fin 98)) _ 1 1 checkPole25 y x zero slot
      (nonnegRow_sat y 25 (nn 25))
  · change (sourceRow BetaKernel.j0.rows 271).Holds x
    exact checkLift_sound poleSlot (nonnegRow (26 : Fin 98)) _ 1 1 checkPole26 y x zero slot
      (nonnegRow_sat y 26 (nn 26))
  · change (sourceRow BetaKernel.j0.rows 83).Holds x
    exact checkLift_sound poleSlot (nonnegRow (27 : Fin 98)) _ 1 1 checkPole27 y x zero slot
      (nonnegRow_sat y 27 (nn 27))
  · change (sourceRow BetaKernel.j0.rows 330).Holds x
    exact checkLift_sound poleSlot (nonnegRow (28 : Fin 98)) _ 1 1 checkPole28 y x zero slot
      (nonnegRow_sat y 28 (nn 28))
  · change (sourceRow BetaKernel.j0.rows 90).Holds x
    exact checkLift_sound poleSlot (nonnegRow (29 : Fin 98)) _ 1 1 checkPole29 y x zero slot
      (nonnegRow_sat y 29 (nn 29))
  · change (sourceRow BetaKernel.j0.rows 201).Holds x
    exact checkLift_sound poleSlot (nonnegRow (30 : Fin 98)) _ 1 1 checkPole30 y x zero slot
      (nonnegRow_sat y 30 (nn 30))
  · change (sourceRow BetaKernel.j0.rows 213).Holds x
    exact checkLift_sound poleSlot (nonnegRow (31 : Fin 98)) _ 1 1 checkPole31 y x zero slot
      (nonnegRow_sat y 31 (nn 31))
  · change (sourceRow BetaKernel.j0.rows 191).Holds x
    exact checkLift_sound poleSlot (nonnegRow (32 : Fin 98)) _ 1 1 checkPole32 y x zero slot
      (nonnegRow_sat y 32 (nn 32))
  · change (sourceRow BetaKernel.j0.rows 234).Holds x
    exact checkLift_sound poleSlot (nonnegRow (33 : Fin 98)) _ 1 1 checkPole33 y x zero slot
      (nonnegRow_sat y 33 (nn 33))
  · change (sourceRow BetaKernel.j0.rows 110).Holds x
    exact checkLift_sound poleSlot (nonnegRow (34 : Fin 98)) _ 1 1 checkPole34 y x zero slot
      (nonnegRow_sat y 34 (nn 34))
  · change (sourceRow BetaKernel.j0.rows 404).Holds x
    exact checkLift_sound poleSlot (nonnegRow (35 : Fin 98)) _ 1 1 checkPole35 y x zero slot
      (nonnegRow_sat y 35 (nn 35))
  · change (sourceRow BetaKernel.j0.rows 43).Holds x
    exact checkLift_sound poleSlot (nonnegRow (36 : Fin 98)) _ 1 1 checkPole36 y x zero slot
      (nonnegRow_sat y 36 (nn 36))
  · change (sourceRow BetaKernel.j0.rows 88).Holds x
    exact checkLift_sound poleSlot (nonnegRow (37 : Fin 98)) _ 1 1 checkPole37 y x zero slot
      (nonnegRow_sat y 37 (nn 37))
  · change (sourceRow BetaKernel.j0.rows 439).Holds x
    exact checkLift_sound poleSlot (nonnegRow (38 : Fin 98)) _ 1 1 checkPole38 y x zero slot
      (nonnegRow_sat y 38 (nn 38))
  · change (sourceRow BetaKernel.j0.rows 403).Holds x
    exact checkLift_sound poleSlot (nonnegRow (39 : Fin 98)) _ 1 1 checkPole39 y x zero slot
      (nonnegRow_sat y 39 (nn 39))
  · change (sourceRow BetaKernel.j0.rows 304).Holds x
    exact checkLift_sound poleSlot (nonnegRow (40 : Fin 98)) _ 1 1 checkPole40 y x zero slot
      (nonnegRow_sat y 40 (nn 40))
  · change (sourceRow BetaKernel.j0.rows 146).Holds x
    exact checkLift_sound poleSlot (nonnegRow (41 : Fin 98)) _ 1 1 checkPole41 y x zero slot
      (nonnegRow_sat y 41 (nn 41))
  · change (sourceRow BetaKernel.j0.rows 140).Holds x
    exact checkLift_sound poleSlot (nonnegRow (42 : Fin 98)) _ 1 1 checkPole42 y x zero slot
      (nonnegRow_sat y 42 (nn 42))
  · change (sourceRow BetaKernel.j0.rows 416).Holds x
    exact checkLift_sound poleSlot (nonnegRow (43 : Fin 98)) _ 1 1 checkPole43 y x zero slot
      (nonnegRow_sat y 43 (nn 43))
  · change (sourceRow BetaKernel.j0.rows 226).Holds x
    exact checkLift_sound poleSlot (nonnegRow (44 : Fin 98)) _ 1 1 checkPole44 y x zero slot
      (nonnegRow_sat y 44 (nn 44))
  · change (sourceRow BetaKernel.j0.rows 180).Holds x
    exact checkLift_sound poleSlot (nonnegRow (45 : Fin 98)) _ 1 1 checkPole45 y x zero slot
      (nonnegRow_sat y 45 (nn 45))
  · change (sourceRow BetaKernel.j0.rows 431).Holds x
    exact checkLift_sound poleSlot (nonnegRow (46 : Fin 98)) _ 1 1 checkPole46 y x zero slot
      (nonnegRow_sat y 46 (nn 46))
  · change (sourceRow BetaKernel.j0.rows 147).Holds x
    exact checkLift_sound poleSlot (nonnegRow (47 : Fin 98)) _ 1 1 checkPole47 y x zero slot
      (nonnegRow_sat y 47 (nn 47))
  · change (sourceRow BetaKernel.j0.rows 120).Holds x
    exact checkLift_sound poleSlot (nonnegRow (48 : Fin 98)) _ 1 1 checkPole48 y x zero slot
      (nonnegRow_sat y 48 (nn 48))
  · change (sourceRow BetaKernel.j0.rows 260).Holds x
    exact checkLift_sound poleSlot (nonnegRow (49 : Fin 98)) _ 1 1 checkPole49 y x zero slot
      (nonnegRow_sat y 49 (nn 49))
  · change (sourceRow BetaKernel.j0.rows 187).Holds x
    exact checkLift_sound poleSlot (nonnegRow (50 : Fin 98)) _ 1 1 checkPole50 y x zero slot
      (nonnegRow_sat y 50 (nn 50))
  · change (sourceRow BetaKernel.j0.rows 446).Holds x
    exact checkLift_sound poleSlot (nonnegRow (51 : Fin 98)) _ 1 1 checkPole51 y x zero slot
      (nonnegRow_sat y 51 (nn 51))
  · change (sourceRow BetaKernel.j0.rows 267).Holds x
    exact checkLift_sound poleSlot (nonnegRow (52 : Fin 98)) _ 1 1 checkPole52 y x zero slot
      (nonnegRow_sat y 52 (nn 52))
  · change (sourceRow BetaKernel.j0.rows 266).Holds x
    exact checkLift_sound poleSlot (nonnegRow (53 : Fin 98)) _ 1 1 checkPole53 y x zero slot
      (nonnegRow_sat y 53 (nn 53))
  · change (sourceRow BetaKernel.j0.rows 18).Holds x
    exact checkLift_sound poleSlot (nonnegRow (54 : Fin 98)) _ 1 1 checkPole54 y x zero slot
      (nonnegRow_sat y 54 (nn 54))
  · change (sourceRow BetaKernel.j0.rows 255).Holds x
    exact checkLift_sound poleSlot (nonnegRow (55 : Fin 98)) _ 1 1 checkPole55 y x zero slot
      (nonnegRow_sat y 55 (nn 55))
  · change (sourceRow BetaKernel.j0.rows 29).Holds x
    exact checkLift_sound poleSlot (nonnegRow (56 : Fin 98)) _ 1 1 checkPole56 y x zero slot
      (nonnegRow_sat y 56 (nn 56))
  · change (sourceRow BetaKernel.j0.rows 473).Holds x
    exact checkLift_sound poleSlot (nonnegRow (57 : Fin 98)) _ 1 1 checkPole57 y x zero slot
      (nonnegRow_sat y 57 (nn 57))
  · change (sourceRow BetaKernel.j0.rows 303).Holds x
    exact checkLift_sound poleSlot (nonnegRow (58 : Fin 98)) _ 1 1 checkPole58 y x zero slot
      (nonnegRow_sat y 58 (nn 58))
  · change (sourceRow BetaKernel.j0.rows 69).Holds x
    exact checkLift_sound poleSlot (nonnegRow (59 : Fin 98)) _ 1 1 checkPole59 y x zero slot
      (nonnegRow_sat y 59 (nn 59))
  · change (sourceRow BetaKernel.j0.rows 407).Holds x
    exact checkLift_sound poleSlot (nonnegRow (60 : Fin 98)) _ 1 1 checkPole60 y x zero slot
      (nonnegRow_sat y 60 (nn 60))
  · change (sourceRow BetaKernel.j0.rows 231).Holds x
    exact checkLift_sound poleSlot (nonnegRow (61 : Fin 98)) _ 1 1 checkPole61 y x zero slot
      (nonnegRow_sat y 61 (nn 61))
  · change (sourceRow BetaKernel.j0.rows 377).Holds x
    exact checkLift_sound poleSlot (nonnegRow (62 : Fin 98)) _ 1 1 checkPole62 y x zero slot
      (nonnegRow_sat y 62 (nn 62))
  · change (sourceRow BetaKernel.j0.rows 160).Holds x
    exact checkLift_sound poleSlot (nonnegRow (63 : Fin 98)) _ 1 1 checkPole63 y x zero slot
      (nonnegRow_sat y 63 (nn 63))
  · change (sourceRow BetaKernel.j0.rows 7).Holds x
    exact checkLift_sound poleSlot (nonnegRow (64 : Fin 98)) _ 1 1 checkPole64 y x zero slot
      (nonnegRow_sat y 64 (nn 64))
  · change (sourceRow BetaKernel.j0.rows 451).Holds x
    exact checkLift_sound poleSlot (nonnegRow (65 : Fin 98)) _ 1 1 checkPole65 y x zero slot
      (nonnegRow_sat y 65 (nn 65))
  · change (sourceRow BetaKernel.j0.rows 210).Holds x
    exact checkLift_sound poleSlot (nonnegRow (66 : Fin 98)) _ 1 1 checkPole66 y x zero slot
      (nonnegRow_sat y 66 (nn 66))
  · change (sourceRow BetaKernel.j0.rows 334).Holds x
    exact checkLift_sound poleSlot (nonnegRow (67 : Fin 98)) _ 1 1 checkPole67 y x zero slot
      (nonnegRow_sat y 67 (nn 67))
  · change (sourceRow BetaKernel.j0.rows 81).Holds x
    exact checkLift_sound poleSlot (nonnegRow (68 : Fin 98)) _ 1 1 checkPole68 y x zero slot
      (nonnegRow_sat y 68 (nn 68))
  · change (sourceRow BetaKernel.j0.rows 257).Holds x
    exact checkLift_sound poleSlot (nonnegRow (69 : Fin 98)) _ 1 1 checkPole69 y x zero slot
      (nonnegRow_sat y 69 (nn 69))
  · change (sourceRow BetaKernel.j0.rows 97).Holds x
    exact checkLift_sound poleSlot (nonnegRow (70 : Fin 98)) _ 1 1 checkPole70 y x zero slot
      (nonnegRow_sat y 70 (nn 70))
  · change (sourceRow BetaKernel.j0.rows 343).Holds x
    exact checkLift_sound poleSlot (nonnegRow (71 : Fin 98)) _ 1 1 checkPole71 y x zero slot
      (nonnegRow_sat y 71 (nn 71))
  · change (sourceRow BetaKernel.j0.rows 30).Holds x
    exact checkLift_sound poleSlot (nonnegRow (72 : Fin 98)) _ 1 1 checkPole72 y x zero slot
      (nonnegRow_sat y 72 (nn 72))
  · change (sourceRow BetaKernel.j0.rows 105).Holds x
    exact checkLift_sound poleSlot (nonnegRow (73 : Fin 98)) _ 1 1 checkPole73 y x zero slot
      (nonnegRow_sat y 73 (nn 73))
  · change (sourceRow BetaKernel.j0.rows 6).Holds x
    exact checkLift_sound poleSlot (nonnegRow (74 : Fin 98)) _ 1 1 checkPole74 y x zero slot
      (nonnegRow_sat y 74 (nn 74))
  · change (sourceRow BetaKernel.j0.rows 408).Holds x
    exact checkLift_sound poleSlot (nonnegRow (75 : Fin 98)) _ 1 1 checkPole75 y x zero slot
      (nonnegRow_sat y 75 (nn 75))
  · change (sourceRow BetaKernel.j0.rows 24).Holds x
    exact checkLift_sound poleSlot (nonnegRow (76 : Fin 98)) _ 1 1 checkPole76 y x zero slot
      (nonnegRow_sat y 76 (nn 76))
  · change (sourceRow BetaKernel.j0.rows 186).Holds x
    exact checkLift_sound poleSlot (nonnegRow (77 : Fin 98)) _ 1 1 checkPole77 y x zero slot
      (nonnegRow_sat y 77 (nn 77))
  · change (sourceRow BetaKernel.j0.rows 307).Holds x
    exact checkLift_sound poleSlot (nonnegRow (78 : Fin 98)) _ 1 1 checkPole78 y x zero slot
      (nonnegRow_sat y 78 (nn 78))
  · change (sourceRow BetaKernel.j0.rows 203).Holds x
    exact checkLift_sound poleSlot (nonnegRow (79 : Fin 98)) _ 1 1 checkPole79 y x zero slot
      (nonnegRow_sat y 79 (nn 79))
  · change (sourceRow BetaKernel.j0.rows 200).Holds x
    exact checkLift_sound poleSlot (nonnegRow (80 : Fin 98)) _ 1 1 checkPole80 y x zero slot
      (nonnegRow_sat y 80 (nn 80))
  · change (sourceRow BetaKernel.j0.rows 37).Holds x
    exact checkLift_sound poleSlot (nonnegRow (81 : Fin 98)) _ 1 1 checkPole81 y x zero slot
      (nonnegRow_sat y 81 (nn 81))
  · change (sourceRow BetaKernel.j0.rows 224).Holds x
    exact checkLift_sound poleSlot (nonnegRow (82 : Fin 98)) _ 1 1 checkPole82 y x zero slot
      (nonnegRow_sat y 82 (nn 82))
  · change (sourceRow BetaKernel.j0.rows 454).Holds x
    exact checkLift_sound poleSlot (nonnegRow (83 : Fin 98)) _ 1 1 checkPole83 y x zero slot
      (nonnegRow_sat y 83 (nn 83))
  · change (sourceRow BetaKernel.j0.rows 65).Holds x
    exact checkLift_sound poleSlot (nonnegRow (84 : Fin 98)) _ 1 1 checkPole84 y x zero slot
      (nonnegRow_sat y 84 (nn 84))
  · change (sourceRow BetaKernel.j0.rows 401).Holds x
    exact checkLift_sound poleSlot (nonnegRow (85 : Fin 98)) _ 1 1 checkPole85 y x zero slot
      (nonnegRow_sat y 85 (nn 85))
  · change (sourceRow BetaKernel.j0.rows 84).Holds x
    exact checkLift_sound poleSlot (nonnegRow (86 : Fin 98)) _ 1 1 checkPole86 y x zero slot
      (nonnegRow_sat y 86 (nn 86))
  · change (sourceRow BetaKernel.j0.rows 82).Holds x
    exact checkLift_sound poleSlot (nonnegRow (87 : Fin 98)) _ 1 1 checkPole87 y x zero slot
      (nonnegRow_sat y 87 (nn 87))
  · change (sourceRow BetaKernel.j0.rows 438).Holds x
    exact checkLift_sound poleSlot (nonnegRow (88 : Fin 98)) _ 1 1 checkPole88 y x zero slot
      (nonnegRow_sat y 88 (nn 88))
  · change (sourceRow BetaKernel.j0.rows 170).Holds x
    exact checkLift_sound poleSlot (nonnegRow (89 : Fin 98)) _ 1 1 checkPole89 y x zero slot
      (nonnegRow_sat y 89 (nn 89))
  · change (sourceRow BetaKernel.j0.rows 268).Holds x
    exact checkLift_sound poleSlot (nonnegRow (90 : Fin 98)) _ 1 1 checkPole90 y x zero slot
      (nonnegRow_sat y 90 (nn 90))
  · change (sourceRow BetaKernel.j0.rows 265).Holds x
    exact checkLift_sound poleSlot (nonnegRow (91 : Fin 98)) _ 1 1 checkPole91 y x zero slot
      (nonnegRow_sat y 91 (nn 91))
  · change (sourceRow BetaKernel.j0.rows 142).Holds x
    exact checkLift_sound poleSlot (nonnegRow (92 : Fin 98)) _ 1 1 checkPole92 y x zero slot
      (nonnegRow_sat y 92 (nn 92))
  · change (sourceRow BetaKernel.j0.rows 108).Holds x
    exact checkLift_sound poleSlot (nonnegRow (93 : Fin 98)) _ 1 1 checkPole93 y x zero slot
      (nonnegRow_sat y 93 (nn 93))
  · change (sourceRow BetaKernel.j0.rows 77).Holds x
    exact checkLift_sound poleSlot (nonnegRow (94 : Fin 98)) _ 1 1 checkPole94 y x zero slot
      (nonnegRow_sat y 94 (nn 94))
  · change (sourceRow BetaKernel.j0.rows 464).Holds x
    exact checkLift_sound poleSlot (nonnegRow (95 : Fin 98)) _ 1 1 checkPole95 y x zero slot
      (nonnegRow_sat y 95 (nn 95))
  · change (sourceRow BetaKernel.j0.rows 25).Holds x
    exact checkLift_sound poleSlot (nonnegRow (96 : Fin 98)) _ 1 1 checkPole96 y x zero slot
      (nonnegRow_sat y 96 (nn 96))
  · change (sourceRow BetaKernel.j0.rows 218).Holds x
    exact checkLift_sound poleSlot (nonnegRow (97 : Fin 98)) _ 1 1 checkPole97 y x zero slot
      (nonnegRow_sat y 97 (nn 97))

theorem rootRows_of_batches {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {rs es : Finset L} {ns : Finset I}
    (roots : ExteriorRootAssignment data rs) (exterior : ExteriorAssignment data es)
    (nodes : NodeAssignment data ns) (other : ℕ → ℚ) (row : ℕ) (hr : row∈exteriorRootRows) :
    BetaKernel.j0.Holds (withSmallBatches roots exterior nodes other) row :=
  exteriorRootRows_hold roots _ row hr

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
