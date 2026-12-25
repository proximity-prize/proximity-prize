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
theorem sail7_19 : Page .std 19 7 7000 3031 31500 77 67725511110798706 := by
  refine run_page (i:=251) (x:=824147) (xs:=[
    ⟨278,826676⟩,
    ⟨359,851917⟩,
    ⟨495,919309⟩,
    ⟨685,1034257⟩,
    ⟨929,1200282⟩,
    ⟨1228,1421778⟩,
    ⟨1581,1700497⟩,
    ⟨1988,2060386⟩,
    ⟨2450,2487383⟩,
    ⟨2965,2963518⟩,
    ⟨3536,3491523⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_19blk0 : Coverage 19 7 7000 3031 31500 77 67725511110798706 2490349 4639207 :=
  agree (xs:=[
    ⟨6784,100,2878547,82611503433986⟩,
    ⟨6867,97,3119235,86538192012040⟩,
    ⟨6910,93,3335607,90011488786338⟩,
    ⟨6978,91,3541033,93374703819407⟩,
    ⟨6997,87,3742667,96599507585390⟩,
    ⟨7050,85,3940770,99833515147232⟩,
    ⟨7098,83,4137686,103046712102958⟩,
    ⟨7141,81,4333328,106236756497829⟩,
    ⟨7180,79,4529831,109438067979007⟩,
    ⟨7177,77,4639206,111228316016718⟩]) sail7_19 (by decide +kernel)
theorem sail7_19Plan : ModePlan .std 19 7 :=
  assemble sail7_19 sail7_19blk0
end Aster71.Swell
end
