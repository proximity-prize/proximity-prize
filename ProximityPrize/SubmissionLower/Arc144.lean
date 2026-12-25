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
theorem sail8_12 : Page 12 8 5404 2046 16000 60 15093832637779481 := by
  refine run_page (i:=154) (x:=481594) (xs:=[
    ⟨176,483923⟩,
    ⟨240,505487⟩,
    ⟨346,559367⟩,
    ⟨495,650063⟩,
    ⟨686,780148⟩,
    ⟨920,952848⟩,
    ⟨1197,1169231⟩,
    ⟨1516,1428648⟩,
    ⟨1878,1746702⟩,
    ⟨2282,2101718⟩,
    ⟨2728,2493680⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_12blk0 : Coverage 12 8 5404 2046 16000 60 15093832637779481 1572852 3383710 :=
  agree (xs:=[
    ⟨4846,73,2088854,20411636097542⟩,
    ⟨4871,69,2274656,21128280067884⟩,
    ⟨4902,67,2424304,21729559987941⟩,
    ⟨4936,66,2551751,22248663354562⟩,
    ⟨4965,65,2669542,22726260065363⟩,
    ⟨4989,64,2777230,23162485052516⟩,
    ⟨5026,64,2878809,23580743418372⟩,
    ⟨5043,63,2971931,23958207315396⟩,
    ⟨5057,62,3059513,24312807796683⟩,
    ⟨5069,61,3144162,24654907318350⟩,
    ⟨5079,60,3225737,24985813688256⟩,
    ⟨5107,60,3307648,25319662365655⟩,
    ⟨5133,60,3383709,25632635527395⟩]) sail8_12 (by decide +kernel)
theorem sail8_12blk13 : Coverage 12 8 5404 2046 16000 60 15093832637779481 3383710 3569001 :=
  agree (xs:=[
    ⟨5157,60,3453919,25922984254152⟩,
    ⟨5179,60,3518278,26190345837304⟩,
    ⟨5197,60,3569000,26409946523787⟩]) sail8_12 (by decide +kernel)
theorem sailPlan8_12 : Plan 12 8 :=
  assemble sail8_12 (Coverage.join sail8_12blk0 sail8_12blk13)
end Aster71.Swell
end
