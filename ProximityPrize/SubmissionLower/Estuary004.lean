-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary003

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- SlabData71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
namespace Koala73.Slab71
open Finset Filtration
def U (d v : ℕ) : ℕ :=
  let n := if v ≤ 6000 then v else 0
  match d with
  | 0 => v
  | 1 => n*(n+1)/2
  | 2 => (((2*n+9)*n+10)*n+23)/24
  | 3 => ((((n+12)*n+46)*n+60)*n+143)/144
  | _ => 0
def V (d v : ℕ) : ℕ :=
  let n := if v ≤ 6000 then v else 0
  match d with
  | 1 => (((((6*n+105)*n+650)*n+1680)*n+1584)*n+4319)/4320
  | 2 => (((((3*n+60)*n+430)*n+1320)*n+1512+135*(n%2))*n+4319)/4320
  | 3 => (((((6*n+135)*n+1090)*n+3780)*n+4824+480*min (n%3) 1)*n+12959)/12960
  | _ => 0
end Koala73.Slab71
end
