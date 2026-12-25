import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 24000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
theorem sail7_19 : Page 19 7 6485 2918 24000 67 52814763122453910 := by
  refine run_page (i:=232) (x:=719448) (xs:=[
    ⟨259,721932⟩,
    ⟨337,745503⟩,
    ⟨468,807850⟩,
    ⟨652,914675⟩,
    ⟨888,1068922⟩,
    ⟨1176,1273843⟩,
    ⟨1517,1532175⟩,
    ⟨1910,1870170⟩,
    ⟨2356,2261827⟩,
    ⟨2854,2699305⟩,
    ⟨3404,3182565⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_19blk0 : Coverage 19 7 6485 2918 24000 67 52814763122453910 2490349 4639701 :=
  agree (xs:=[
    ⟨6406,96,3001002,67740033906242⟩,
    ⟨6437,89,3299564,71534298870615⟩,
    ⟨6533,87,3570304,75170687530879⟩,
    ⟨6576,83,3833924,78618992113698⟩,
    ⟨6651,81,4091806,82068383289199⟩,
    ⟨6671,77,4349829,85434195023812⟩,
    ⟨6705,74,4606614,88822697226625⟩,
    ⟨6719,74,4639700,89269446307369⟩]) sail7_19 (by decide +kernel)
theorem sailPlan7_19 : Plan 19 7 :=
  assemble sail7_19 sail7_19blk0
end Aster71.Swell
end
