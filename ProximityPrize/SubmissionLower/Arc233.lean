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
theorem sail6_16 : Page .std 16 6 7000 3015 31500 77 46229666161872726 := by
  refine run_page (i:=181) (x:=603228) (xs:=[
    ⟨204,605629⟩,
    ⟨274,629589⟩,
    ⟨391,690995⟩,
    ⟨555,794279⟩,
    ⟨766,942905⟩,
    ⟨1024,1140062⟩,
    ⟨1328,1386540⟩,
    ⟨1679,1683134⟩,
    ⟨2078,2042082⟩,
    ⟨2523,2453625⟩,
    ⟨3015,2908668⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel
theorem sail6_16blk0 : Coverage 16 6 7000 3015 31500 77 46229666161872726 2097136 3912274 :=
  agree (xs:=[
    ⟨6683,119,2261822,66845856093249⟩,
    ⟨6732,116,2395759,68985252649566⟩,
    ⟨6777,113,2530485,71134855855049⟩,
    ⟨6818,110,2666063,73298026239874⟩,
    ⟨6854,107,2800913,75451276951823⟩,
    ⟨6934,107,2933084,77621447915503⟩,
    ⟨6964,104,3069220,79788616265030⟩,
    ⟨6989,101,3204617,81948649629565⟩,
    ⟨7031,99,3344598,84190793080440⟩,
    ⟨7089,98,3483396,86448709927112⟩,
    ⟨7126,96,3624256,88711065952977⟩,
    ⟨7161,94,3767291,91005490951452⟩,
    ⟨7216,93,3912273,93353862149865⟩]) sail6_16 (by decide +kernel)
theorem sail6_16blk13 : Coverage 16 6 7000 3015 31500 77 46229666161872726 3912274 3925483 :=
  agree (xs:=[
    ⟨6867,77,3925482,93430129304171⟩]) sail6_16 (by decide +kernel)
theorem sail6_16Plan : ModePlan .std 16 6 :=
  assemble sail6_16 (Coverage.join sail6_16blk0 sail6_16blk13)
end Aster71.Swell
end
