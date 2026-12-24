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
theorem sail8_19 : Page 19 8 5404 2310 16000 60 29515355539578072 := by
  refine run_page (i:=238) (x:=759124) (xs:=[
    ⟨415,820845⟩,
    ⟨593,925395⟩,
    ⟨770,1044508⟩,
    ⟨948,1173907⟩,
    ⟨1126,1310356⟩,
    ⟨1303,1456130⟩,
    ⟨1481,1622813⟩,
    ⟨1659,1789656⟩,
    ⟨1836,1955667⟩,
    ⟨2014,2122691⟩,
    ⟨2191,2288831⟩,
    ⟨2369,2455950⟩,
    ⟨2547,2623101⟩,
    ⟨2724,2789337⟩,
    ⟨2902,2956532⟩,
    ⟨3080,3123743⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail8_19blk0 : Coverage 19 8 5404 2310 16000 60 29515355539578072 2490349 4818421 :=
  agree (xs:=[
    ⟨5183,71,2996892,30965781193970⟩,
    ⟨5194,66,3253376,32332355714308⟩,
    ⟨5263,65,3489960,33671104995637⟩,
    ⟨5302,63,3709251,34896025399859⟩,
    ⟨5334,61,3922541,36081691131489⟩,
    ⟨5404,61,4124028,37241052959329⟩,
    ⟨5447,60,4318212,38337896508980⟩,
    ⟨5504,60,4484969,39314403424124⟩,
    ⟨5550,60,4619546,40109024037300⟩,
    ⟨5586,60,4724866,40734882555189⟩,
    ⟨5614,60,4806783,41225375121183⟩,
    ⟨5634,60,4865294,41579144604198⟩]) sail8_19 (by decide +kernel)
theorem sailPlan8_19 : Plan 19 8 :=
  assemble sail8_19 sail8_19blk0
end Aster71.Swell
end
