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
theorem sail8_11 : Page .std 11 8 7000 2639 31500 77 44728559958326712 := by
  refine run_page (i:=220) (x:=726978) (xs:=[
    ⟨247,729654⟩,
    ⟨329,757049⟩,
    ⟨465,827485⟩,
    ⟨656,946758⟩,
    ⟨901,1118175⟩,
    ⟨1201,1346096⟩,
    ⟨1555,1631739⟩,
    ⟨1964,1989394⟩,
    ⟨2427,2417445⟩,
    ⟨2945,2896443⟩,
    ⟨3518,3426361⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_11blk0 : Coverage 11 8 7000 2639 31500 77 44728559958326712 1441781 3082585 :=
  agree (xs:=[
    ⟨6176,97,1850415,54315718321249⟩,
    ⟨6224,92,2044539,56422068267986⟩,
    ⟨6275,90,2190515,58063332078829⟩,
    ⟨6312,88,2314983,59458195907602⟩,
    ⟨6339,86,2424665,60688542027687⟩,
    ⟨6387,86,2523110,61814850237025⟩,
    ⟨6402,84,2615080,62842393200226⟩,
    ⟨6443,84,2701146,63825450893851⟩,
    ⟨6467,83,2784847,64767010870066⟩,
    ⟨6487,82,2861965,65639214613832⟩,
    ⟨6506,81,2938789,66500134772781⟩,
    ⟨6540,81,3012772,67344860805118⟩,
    ⟨6537,79,3082584,68126060345167⟩]) sail8_11 (by decide +kernel)
theorem sail8_11blk13 : Coverage 11 8 7000 2639 31500 77 44728559958326712 3082585 3390190 :=
  agree (xs:=[
    ⟨6568,79,3151726,68911589349763⟩,
    ⟨6597,79,3216408,69649980691312⟩,
    ⟨6608,78,3282566,70391758439070⟩,
    ⟨6636,78,3345807,71111135571621⟩,
    ⟨6637,77,3390189,71628602431218⟩]) sail8_11 (by decide +kernel)
theorem sail8_11Plan : ModePlan .std 11 8 :=
  assemble sail8_11 (Coverage.join sail8_11blk0 sail8_11blk13)
end Aster71.Swell
end
