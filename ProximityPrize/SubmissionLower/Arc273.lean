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
theorem sail8_19 : Page .std 19 8 7000 2986 31500 77 82133543326979163 := by
  refine run_page (i:=302) (x:=983079) (xs:=[
    ⟨332,985557⟩,
    ⟨423,1012410⟩,
    ⟨575,1085576⟩,
    ⟨788,1212122⟩,
    ⟨1062,1395994⟩,
    ⟨1396,1640472⟩,
    ⟨1791,1969309⟩,
    ⟨2247,2390155⟩,
    ⟨2764,2867749⟩,
    ⟨3342,3401963⟩,
    ⟨3981,3992725⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_19blk0 : Coverage 19 8 7000 2986 31500 77 82133543326979163 2490349 4817638 :=
  agree (xs:=[
    ⟨6681,91,2965011,86293739354301⟩,
    ⟨6742,87,3225623,90317212883082⟩,
    ⟨6815,85,3453197,93898232014367⟩,
    ⟨6858,82,3672164,97288131261439⟩,
    ⟨6911,80,3880755,100558303206510⟩,
    ⟨6934,77,4084451,103709729310280⟩,
    ⟨7021,77,4283470,106895657680408⟩,
    ⟨7101,77,4466476,109857346778548⟩,
    ⟨7170,77,4624319,112441250801312⟩,
    ⟨7225,77,4750135,114530524592938⟩,
    ⟨7255,77,4817637,115675813117505⟩]) sail8_19 (by decide +kernel)
theorem sail8_19Plan : ModePlan .std 19 8 :=
  assemble sail8_19 sail8_19blk0
end Aster71.Swell
end
