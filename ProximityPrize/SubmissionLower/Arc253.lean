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
theorem sail7_18 : Page .std 18 7 7000 2982 31500 77 62510218139815126 := by
  refine run_page (i:=242) (x:=796682) (xs:=[
    ⟨268,799045⟩,
    ⟨349,824460⟩,
    ⟨482,890799⟩,
    ⟨670,1005053⟩,
    ⟨910,1169024⟩,
    ⟨1205,1388366⟩,
    ⟨1552,1663227⟩,
    ⟨1954,2014594⟩,
    ⟨2408,2434226⟩,
    ⟨2917,2904835⟩,
    ⟨3479,3424533⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_18blk0 : Coverage 18 7 7000 2982 31500 77 62510218139815126 2359278 4460776 :=
  agree (xs:=[
    ⟨6732,102,2730379,77551076915622⟩,
    ⟨6771,97,2943108,80787341497138⟩,
    ⟨6821,94,3131455,83714243426410⟩,
    ⟨6879,92,3311096,86523638908008⟩,
    ⟨6931,90,3486869,89269735031301⟩,
    ⟨6977,88,3658513,91948395469478⟩,
    ⟨7019,86,3829844,94620838453021⟩,
    ⟨7057,84,4000842,97287058669399⟩,
    ⟨7091,82,4171481,99947050860409⟩,
    ⟨7146,81,4342610,102635519331864⟩,
    ⟨7100,77,4460775,104470673198406⟩]) sail7_18 (by decide +kernel)
theorem sail7_18Plan : ModePlan .std 18 7 :=
  assemble sail7_18 sail7_18blk0
end Aster71.Swell
end
