import ProximityPrize.SubmissionLower.BevelPlans
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option maxRecDepth 38000
set_option maxHeartbeats 4800000
set_option linter.style.longLine false
namespace Aster71.Bevel
open Swell
private def ns_ord6_21 : List Node := [⟨98,594349⟩,⟨122,601060⟩,⟨153,612849⟩,⟨188,628586⟩,⟨227,648020⟩,⟨277,674953⟩,⟨331,705952⟩,⟨388,740415⟩,⟨409,740799⟩,⟨436,744472⟩,⟨465,751302⟩,⟨494,760605⟩,⟨525,772822⟩,⟨556,787001⟩,⟨588,803365⟩,⟨632,828243⟩,⟨678,856664⟩,⟨726,888445⟩,⟨775,922710⟩,⟨826,959973⟩,⟨878,999355⟩,⟨932,1041481⟩,⟨987,1085464⟩,⟨1059,1144398⟩,⟨1133,1206286⟩,⟨1210,1271835⟩,⟨1289,1340089⟩,⟨1371,1411820⟩,⟨1473,1502077⟩,⟨1578,1595963⟩,⟨1650,1661063⟩,⟨1954,1950582⟩,⟨2327,2306119⟩,⟨2900,2852648⟩]
theorem card_ord6_21 : Card 21 6 5858 2900 20503 70 40947047918162491 := by
  have hp : pageMix 21 6 5858 2900 20503 70 78 591761 ns_ord6_21=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_ord6_21_0 : Coverage 21 6 5858 2900 2900 2900 6 6 20503 70 40947047918162491 2752491 4816585 0 6 :=
  agree (xs:=[⟨6083,96,3253137,55286109473379,0⟩,⟨6119,88,3621965,59280082964375,0⟩,⟨6207,84,3979326,63319832377408,0⟩,⟨6279,80,4336743,67347477639356,0⟩,⟨6284,74,4699361,71335567050476,0⟩,⟨6326,70,4816584,75509612890194,0⟩]) (by decide +kernel)

theorem plan_ord6_21 : PlanB 21 6 :=
  ⟨5858,2900,20503,70,40947047918162491,card_ord6_21,pass_ord6_21_0⟩
end Aster71.Bevel
