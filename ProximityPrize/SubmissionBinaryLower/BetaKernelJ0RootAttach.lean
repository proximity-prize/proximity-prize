import ProximityPrize.SubmissionBinaryLower.BetaKernelExteriorRoots
import ProximityPrize.SubmissionBinaryLower.BetaKernel_j1_force1
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Table4Common B6407NativePlace RowTable
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld

noncomputable def exteriorRootCoordinates {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : Fld[X]} {data : NativeFlatBetaData S p q r} {sites : Finset L}
    (A : ExteriorRootAssignment data sites) (other : ℕ → ℚ) (i : ℕ) : ℚ :=
  if h : (13 ≤ i ∧ i < 31) then
    let t := A.totals ⟨(i-13)/6,by omega⟩
    match (i-13)%6 with
    | 0 => t.tau
    | 1 => t.count
    | 2 => t.leading
    | 3 => t.middle
    | 4 => t.planePole
    | _ => t.ROrder
  else other i

private theorem row484 (x : ℕ → ℚ) (holds : ((x 14) ≤ (x 13))) : j0.Holds x 484 := by
  change r484.Holds x
  norm_num [r484, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row485 (x : ℕ → ℚ) (holds : ((0 : ℚ) ≤ ((x 15) + ((2 : ℚ) * (x 18))))) : j0.Holds x 485 := by
  change r485.Holds x
  norm_num [r485, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row486 (x : ℕ → ℚ) (holds : ((x 17) ≤ (((2 : ℚ) * (x 15)) + ((4 : ℚ) * (x 18))))) : j0.Holds x 486 := by
  change r486.Holds x
  norm_num [r486, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row487 (x : ℕ → ℚ) (holds : (((5 : ℚ) * (x 17)) ≤ ((x 15) + (x 16) + ((8 : ℚ) * (x 13))))) : j0.Holds x 487 := by
  change r487.Holds x
  norm_num [r487, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row488 (x : ℕ → ℚ) (holds : (((2 : ℚ) * (x 13)) ≤ ((x 17) + (x 18)))) : j0.Holds x 488 := by
  change r488.Holds x
  norm_num [r488, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row489 (x : ℕ → ℚ) (holds : ((x 20) ≤ (x 19))) : j0.Holds x 489 := by
  change r489.Holds x
  norm_num [r489, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row490 (x : ℕ → ℚ) (holds : ((0 : ℚ) ≤ ((x 21) + ((2 : ℚ) * (x 24))))) : j0.Holds x 490 := by
  change r490.Holds x
  norm_num [r490, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row491 (x : ℕ → ℚ) (holds : ((x 23) ≤ (((2 : ℚ) * (x 21)) + ((4 : ℚ) * (x 24))))) : j0.Holds x 491 := by
  change r491.Holds x
  norm_num [r491, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row492 (x : ℕ → ℚ) (holds : (((5 : ℚ) * (x 23)) ≤ ((x 21) + (x 22) + ((8 : ℚ) * (x 19))))) : j0.Holds x 492 := by
  change r492.Holds x
  norm_num [r492, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row493 (x : ℕ → ℚ) (holds : ((((8 : ℚ) * (x 19)) + (x 22)) ≤ (((2 : ℚ) * (x 23)) + ((4 : ℚ) * (x 24)) + (x 21)))) : j0.Holds x 493 := by
  change r493.Holds x
  norm_num [r493, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row494 (x : ℕ → ℚ) (holds : ((x 26) ≤ (x 25))) : j0.Holds x 494 := by
  change r494.Holds x
  norm_num [r494, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row495 (x : ℕ → ℚ) (holds : ((0 : ℚ) ≤ ((x 27) + ((2 : ℚ) * (x 30))))) : j0.Holds x 495 := by
  change r495.Holds x
  norm_num [r495, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row496 (x : ℕ → ℚ) (holds : ((x 29) ≤ (((2 : ℚ) * (x 27)) + ((4 : ℚ) * (x 30))))) : j0.Holds x 496 := by
  change r496.Holds x
  norm_num [r496, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row497 (x : ℕ → ℚ) (holds : (((5 : ℚ) * (x 29)) ≤ ((x 27) + (x 28) + ((8 : ℚ) * (x 25))))) : j0.Holds x 497 := by
  change r497.Holds x
  norm_num [r497, Row.Holds, Form.eval]
  linarith only [holds]

private theorem row498 (x : ℕ → ℚ) (holds : (((8 : ℚ) * (x 25)) ≤ (((4 : ℚ) * (x 30)) + (x 27)))) : j0.Holds x 498 := by
  change r498.Holds x
  norm_num [r498, Row.Holds, Form.eval]
  linarith only [holds]

def exteriorRootRows : List ℕ := [484,485,486,487,488,489,490,491,492,493,494,495,496,497,498]

theorem exteriorRootRows_hold {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} {sites : Finset L}
    (A : ExteriorRootAssignment data sites) (other : ℕ → ℚ) (row : ℕ)
    (supported : row ∈ exteriorRootRows) : j0.Holds (exteriorRootCoordinates A other) row := by
  simp only [exteriorRootRows,List.mem_cons,List.not_mem_nil,or_false] at supported
  rcases supported with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply row484
    change (((A.totals 0).count : ℚ) ≤ ((A.totals 0).tau : ℚ))
    have actual := (A.satisfies 0).1
    exact_mod_cast actual
  · apply row485
    change ((0 : ℚ) ≤ (((A.totals 0).leading : ℚ) + ((2 : ℚ) * ((A.totals 0).ROrder : ℚ))))
    have actual := (A.satisfies 0).2.1
    exact_mod_cast actual
  · apply row486
    change (((A.totals 0).planePole : ℚ) ≤ (((2 : ℚ) * ((A.totals 0).leading : ℚ)) + ((4 : ℚ) * ((A.totals 0).ROrder : ℚ))))
    have actual := (A.satisfies 0).2.2.1
    exact_mod_cast actual
  · apply row487
    change (((5 : ℚ) * ((A.totals 0).planePole : ℚ)) ≤ (((A.totals 0).leading : ℚ) + ((A.totals 0).middle : ℚ) + ((8 : ℚ) * ((A.totals 0).tau : ℚ))))
    have actual := (A.satisfies 0).2.2.2.1
    exact_mod_cast actual
  · apply row488
    change (((2 : ℚ) * ((A.totals 0).tau : ℚ)) ≤ (((A.totals 0).planePole : ℚ) + ((A.totals 0).ROrder : ℚ)))
    have actual := (A.satisfies 0).2.2.2.2
    simp only [exteriorRootClass] at actual
    exact_mod_cast actual
  · apply row489
    change (((A.totals 1).count : ℚ) ≤ ((A.totals 1).tau : ℚ))
    have actual := (A.satisfies 1).1
    exact_mod_cast actual
  · apply row490
    change ((0 : ℚ) ≤ (((A.totals 1).leading : ℚ) + ((2 : ℚ) * ((A.totals 1).ROrder : ℚ))))
    have actual := (A.satisfies 1).2.1
    exact_mod_cast actual
  · apply row491
    change (((A.totals 1).planePole : ℚ) ≤ (((2 : ℚ) * ((A.totals 1).leading : ℚ)) + ((4 : ℚ) * ((A.totals 1).ROrder : ℚ))))
    have actual := (A.satisfies 1).2.2.1
    exact_mod_cast actual
  · apply row492
    change (((5 : ℚ) * ((A.totals 1).planePole : ℚ)) ≤ (((A.totals 1).leading : ℚ) + ((A.totals 1).middle : ℚ) + ((8 : ℚ) * ((A.totals 1).tau : ℚ))))
    have actual := (A.satisfies 1).2.2.2.1
    exact_mod_cast actual
  · apply row493
    change ((((8 : ℚ) * ((A.totals 1).tau : ℚ)) + ((A.totals 1).middle : ℚ)) ≤ (((2 : ℚ) * ((A.totals 1).planePole : ℚ)) + ((4 : ℚ) * ((A.totals 1).ROrder : ℚ)) + ((A.totals 1).leading : ℚ)))
    have actual := (A.satisfies 1).2.2.2.2
    simp only [exteriorRootClass] at actual
    exact_mod_cast actual
  · apply row494
    change (((A.totals 2).count : ℚ) ≤ ((A.totals 2).tau : ℚ))
    have actual := (A.satisfies 2).1
    exact_mod_cast actual
  · apply row495
    change ((0 : ℚ) ≤ (((A.totals 2).leading : ℚ) + ((2 : ℚ) * ((A.totals 2).ROrder : ℚ))))
    have actual := (A.satisfies 2).2.1
    exact_mod_cast actual
  · apply row496
    change (((A.totals 2).planePole : ℚ) ≤ (((2 : ℚ) * ((A.totals 2).leading : ℚ)) + ((4 : ℚ) * ((A.totals 2).ROrder : ℚ))))
    have actual := (A.satisfies 2).2.2.1
    exact_mod_cast actual
  · apply row497
    change (((5 : ℚ) * ((A.totals 2).planePole : ℚ)) ≤ (((A.totals 2).leading : ℚ) + ((A.totals 2).middle : ℚ) + ((8 : ℚ) * ((A.totals 2).tau : ℚ))))
    have actual := (A.satisfies 2).2.2.2.1
    exact_mod_cast actual
  · apply row498
    change (((8 : ℚ) * ((A.totals 2).tau : ℚ)) ≤ (((4 : ℚ) * ((A.totals 2).ROrder : ℚ)) + ((A.totals 2).leading : ℚ)))
    have actual := (A.satisfies 2).2.2.2.2
    simp only [exteriorRootClass] at actual
    exact_mod_cast actual

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
