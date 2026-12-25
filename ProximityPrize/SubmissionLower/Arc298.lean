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
theorem sail10_8 : Page .std 8 10 7000 2597 31500 62 65082819470933492 := by
  refine run_page (i:=313) (x:=1019481) (xs:=[
    ⟨346,1022436⟩,
    ⟨445,1052753⟩,
    ⟨611,1134313⟩,
    ⟨843,1274061⟩,
    ⟨1142,1479559⟩,
    ⟨1507,1814009⟩,
    ⟨1938,2210811⟩,
    ⟨2436,2670288⟩,
    ⟨3000,3191215⟩,
    ⟨3631,3774358⟩,
    ⟨4328,4418702⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail10_8blk0 : Coverage 8 10 7000 2597 31500 62 65082819470933492 1048568 3211759 :=
  agree (xs:=[
    ⟨5950,80,1746015,59518547993780⟩,
    ⟨6048,77,2039173,62671219012444⟩,
    ⟨6118,75,2258426,65036038706556⟩,
    ⟨6167,73,2438895,66975175475800⟩,
    ⟨6218,72,2597611,68698132953316⟩,
    ⟨6261,71,2740909,70249206735149⟩,
    ⟨6299,70,2875679,71705504651064⟩,
    ⟨6331,69,2999005,73041298842770⟩,
    ⟨6359,68,3115562,74301548580466⟩,
    ⟨6287,62,3211758,75312119964508⟩]) sail10_8 (by decide +kernel)
theorem sail10_8Plan : ModePlan .std 8 10 :=
  assemble sail10_8 sail10_8blk0
end Aster71.Swell
end
