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
theorem sail7_15 : Page .std 15 7 7000 2843 31500 77 49258340765974328 := by
  refine run_page (i:=216) (x:=713748) (xs:=[
    ⟨241,716162⟩,
    ⟨318,741268⟩,
    ⟨446,806623⟩,
    ⟨625,917213⟩,
    ⟨856,1077292⟩,
    ⟨1138,1289701⟩,
    ⟨1471,1556432⟩,
    ⟨1855,1882627⟩,
    ⟨2291,2285703⟩,
    ⟨2777,2735103⟩,
    ⟨3316,3233572⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_15blk0 : Coverage 15 7 7000 2843 31500 77 49258340765974328 1966065 3622284 :=
  agree (xs:=[
    ⟨6477,104,2240392,63392726003301⟩,
    ⟨6539,102,2392219,65483727124727⟩,
    ⟨6572,99,2524289,67280004280575⟩,
    ⟨6613,97,2651421,69020157751627⟩,
    ⟨6659,96,2763861,70585435096943⟩,
    ⟨6687,94,2875634,72113974964052⟩,
    ⟨6712,92,2986460,73629858208684⟩,
    ⟨6750,91,3093136,75105699568040⟩,
    ⟨6787,90,3200196,76581445126460⟩,
    ⟨6804,88,3307257,78045475059911⟩,
    ⟨6857,88,3413514,79529154562041⟩,
    ⟨6870,86,3519736,80979567104108⟩,
    ⟨6920,86,3622283,82413305038458⟩]) sail7_15 (by decide +kernel)
theorem sail7_15blk13 : Coverage 15 7 7000 2843 31500 77 49258340765974328 3622284 3925483 :=
  agree (xs:=[
    ⟨6928,84,3725421,83819493806206⟩,
    ⟨6977,84,3828281,85257229354135⟩,
    ⟨6912,79,3925482,86557165524023⟩]) sail7_15 (by decide +kernel)
theorem sail7_15Plan : ModePlan .std 15 7 :=
  assemble sail7_15 (Coverage.join sail7_15blk0 sail7_15blk13)
end Aster71.Swell
end
