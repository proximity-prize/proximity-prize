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
theorem sail7_21 : Page 21 7 6485 3090 24000 67 65717780785160754 := by
  refine run_page (i:=240) (x:=741153) (xs:=[
    ⟨258,742241⟩,
    ⟨309,753718⟩,
    ⟨395,787532⟩,
    ⟨515,848326⟩,
    ⟨670,938600⟩,
    ⟨859,1059625⟩,
    ⟨1082,1213157⟩,
    ⟨1339,1400492⟩,
    ⟨1631,1627554⟩,
    ⟨1957,1911688⟩,
    ⟨2318,2226504⟩,
    ⟨2713,2571088⟩,
    ⟨3142,2945413⟩,
    ⟨3605,3349462⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_21blk0 : Coverage 21 7 6485 3090 24000 67 65717780785160754 2752491 4996321 :=
  agree (xs:=[
    ⟨6601,96,3361773,82247276596179⟩,
    ⟨6620,87,3748963,87848342796557⟩,
    ⟨6706,83,4112429,93427940948402⟩,
    ⟨6772,79,4467632,98862188893417⟩,
    ⟨6850,76,4824298,104355640174057⟩,
    ⟨6896,75,4996320,107034916420986⟩]) sail7_21 (by decide +kernel)
theorem sailPlan7_21 : Plan 21 7 :=
  assemble sail7_21 sail7_21blk0
end Aster71.Swell
end
