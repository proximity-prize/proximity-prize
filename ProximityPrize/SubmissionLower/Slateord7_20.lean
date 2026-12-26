import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord7_20 : List Node := [⟨141,800386⟩,⟨192,817451⟩,⟨258,846655⟩,⟨334,885421⟩,⟨420,933437⟩,⟨520,993389⟩,⟨561,995533⟩,⟨609,1004414⟩,⟨658,1019086⟩,⟨723,1045333⟩,⟨791,1079163⟩,⟨862,1119789⟩,⟨936,1166578⟩,⟨1028,1229609⟩,⟨1125,1300524⟩,⟨1227,1378850⟩,⟨1350,1477188⟩,⟨1480,1584622⟩,⟨1758,1846437⟩,⟨2149,2216521⟩,⟨2656,2697978⟩,⟨3502,3503226⟩]
theorem card_ord7_20 : Card 20 7 6485 3002 24000 67 63177774393899454 := by
  have hp : pageMix 20 7 6485 3002 24000 67 103 794755 ns_ord7_20=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord7_20_0 : Coverage 20 7 6485 3002 3002 3002 7 7 24000 67 63177774393899454 2621420 4816585 0 7 :=
  agree (xs:=[⟨6402,95,3022875,72193784470984,0⟩,⟨6459,90,3303307,76131100159204,0⟩,⟨6553,88,3567017,79944876535765,0⟩,⟨6597,84,3829447,83642775929696,0⟩,⟨6629,80,4091368,87339027436288,0⟩,⟨6701,78,4358730,91174099568703,0⟩,⟨6768,76,4628397,95051537233034,0⟩,⟨6831,74,4816584,98988272577180,0⟩]) (by decide +kernel)

theorem plan_ord7_20 : PlanB 20 7 :=
  ⟨6485,3002,24000,67,63177774393899454,card_ord7_20,pass_ord7_20_0⟩
end Aster71.Bevel
