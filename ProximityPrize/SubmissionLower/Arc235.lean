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
theorem sail6_18 : Page .std 18 6 7000 3292 31500 77 64854673389352666 := by
  refine run_page (i:=200) (x:=664239) (xs:=[
    ⟨225,666905⟩,
    ⟨302,693272⟩,
    ⟨429,759818⟩,
    ⟨608,872338⟩,
    ⟨838,1034066⟩,
    ⟨1119,1248443⟩,
    ⟨1452,1518073⟩,
    ⟨1835,1842807⟩,
    ⟨2269,2244102⟩,
    ⟨2755,2693549⟩,
    ⟨3292,3190203⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_18blk0 : Coverage 18 6 7000 3292 31500 77 64854673389352666 2359278 4282345 :=
  agree (xs:=[
    ⟨6972,118,2716762,89577332044821⟩,
    ⟨7027,111,2977142,94726185870712⟩,
    ⟨7131,108,3230631,99883823072188⟩,
    ⟨7225,105,3481636,104988067891724⟩,
    ⟨7250,99,3737983,110049191729319⟩,
    ⟨7330,96,4002215,115387032059661⟩,
    ⟨7378,92,4268484,120743634846321⟩,
    ⟨7022,77,4282344,120861733713070⟩]) sail6_18 (by decide +kernel)
theorem sail6_18Plan : ModePlan .std 18 6 :=
  assemble sail6_18 sail6_18blk0
end Aster71.Swell
end
