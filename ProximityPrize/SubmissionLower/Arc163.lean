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
theorem sail7_18 : Page 18 7 6485 2839 24000 67 46211383629905101 := by
  refine run_page (i:=213) (x:=661343) (xs:=[
    ⟨229,662271⟩,
    ⟨277,673246⟩,
    ⟨356,704812⟩,
    ⟨466,761102⟩,
    ⟨609,845023⟩,
    ⟨783,957192⟩,
    ⟨988,1099186⟩,
    ⟨1225,1272882⟩,
    ⟨1494,1478854⟩,
    ⟨1795,1729399⟩,
    ⟨2127,2018986⟩,
    ⟨2490,2335700⟩,
    ⟨2886,2681266⟩,
    ⟨3312,3053055⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail7_18blk0 : Coverage 18 7 6485 2839 24000 67 46211383629905101 2359278 4461001 :=
  agree (xs:=[
    ⟨6326,97,2822249,61711676080642⟩,
    ⟨6344,90,3078285,64711693593053⟩,
    ⟨6424,88,3308920,67583511459550⟩,
    ⟨6433,83,3527818,70219530504897⟩,
    ⟨6513,82,3742883,72908378148422⟩,
    ⟨6568,80,3957632,75563623170535⟩,
    ⟨6618,78,4171961,78215206224812⟩,
    ⟨6662,76,4383520,80834207439756⟩,
    ⟨6671,75,4461000,81804433129465⟩]) sail7_18 (by decide +kernel)
theorem sailPlan7_18 : Plan 18 7 :=
  assemble sail7_18 sail7_18blk0
end Aster71.Swell
end
