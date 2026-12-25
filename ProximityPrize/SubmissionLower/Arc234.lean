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
theorem sail6_17 : Page .std 17 6 7000 3152 31500 77 54802500155063008 := by
  refine run_page (i:=190) (x:=633507) (xs:=[
    ⟨214,635958⟩,
    ⟨287,660796⟩,
    ⟨410,725231⟩,
    ⟨581,832814⟩,
    ⟨801,987606⟩,
    ⟨1071,1193731⟩,
    ⟨1389,1451368⟩,
    ⟨1756,1761308⟩,
    ⟨2172,2141306⟩,
    ⟨2637,2571338⟩,
    ⟨3152,3047649⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_17blk0 : Coverage 17 6 7000 3152 31500 77 54802500155063008 2228207 4103914 :=
  agree (xs:=[
    ⟨6846,119,2505283,77786991311210⟩,
    ⟨6915,115,2699441,81272135012701⟩,
    ⟨6940,109,2889819,84621270059899⟩,
    ⟨7005,106,3080562,88063062476094⟩,
    ⟨7064,103,3272016,91515676777210⟩,
    ⟨7138,101,3466552,95043950722740⟩,
    ⟨7188,98,3663151,98586401072259⟩,
    ⟨7233,95,3862744,102177131296976⟩,
    ⟨7296,93,4065524,105853648426401⟩,
    ⟨6944,77,4103913,106373463358329⟩]) sail6_17 (by decide +kernel)
theorem sail6_17Plan : ModePlan .std 17 6 :=
  assemble sail6_17 sail6_17blk0
end Aster71.Swell
end
