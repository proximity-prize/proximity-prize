import ProximityPrize.SubmissionLower.Tiny7101
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
noncomputable section
namespace Koala73.Pivot7101.Tail
open Finset
open scoped Classical
def U (d v : ℕ) : ℕ :=
  let n := if v ≤ 6000 then v else 0
  match d with
  | 0 => v
  | 1 => n*(n+1)/2
  | 2 => (((2*n+9)*n+10)*n+23)/24
  | 3 => ((((n+12)*n+46)*n+60)*n+143)/144
  | _ => 0

theorem valid : TableOK U 3 3301 := tableOK_of_check (by decide +kernel)

theorem combine (f : ℕ → ℕ) (a b n x y z : ℕ) (he : n=a+b)
    (hx : sumNat f a = x) (hy : sumNat (fun j => f (a+j)) b = y) (hz : x+y=z) :
    sumNat f n = z := by
  rw [he,sumNat_eq,sum_range_add,← sumNat_eq,← sumNat_eq,hx,hy,hz]

end Koala73.Pivot7101.Tail
end
