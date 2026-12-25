import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 46000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical

theorem sail6_18 : Page 18 6 8376 4041 31000 106 149095304855254531 := by
  refine run_page (i:=276) (x:=906459) (xs:=[
    ⟨283,906645⟩,
    ⟨301,908486⟩,
    ⟨331,914888⟩,
    ⟨373,928600⟩,
    ⟨427,951377⟩,
    ⟨493,984120⟩,
    ⟨572,1027874⟩,
    ⟨662,1081871⟩,
    ⟨764,1146996⟩,
    ⟨879,1224324⟩,
    ⟨1005,1312903⟩,
    ⟨1144,1414496⟩,
    ⟨1295,1528710⟩,
    ⟨1457,1654969⟩,
    ⟨1632,1794964⟩,
    ⟨1819,1947979⟩,
    ⟨2017,2113160⟩,
    ⟨2228,2292117⟩,
    ⟨2451,2483927⟩,
    ⟨2686,2701291⟩,
    ⟨2933,2931873⟩,
    ⟨3192,3173680⟩,
    ⟨3463,3426709⟩,
    ⟨3746,3690957⟩,
    ⟨4041,3966423⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail6_18blk0 : Coverage 18 6 8376 4041 31000 106 149095304855254531 2359278 4282105 :=
  agree (xs:=[
    ⟨8395,145,2708815,193806868218680⟩,
    ⟨8483,137,2982369,205670105288302⟩,
    ⟨8542,129,3249789,217252269615027⟩,
    ⟨8682,126,3524359,229516803154793⟩,
    ⟨8731,119,3805564,241729107808859⟩,
    ⟨8877,117,4091625,254590877275906⟩,
    ⟨8906,113,4282104,262907695178875⟩]) sail6_18 (by decide +kernel)

theorem sailPlan6_18 : Plan 18 6 :=
  assemble sail6_18 sail6_18blk0

end Aster71.Swell
end
