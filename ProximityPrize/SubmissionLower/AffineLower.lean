import ProximityPrize.SubmissionLower.AffinePack8R2
import ProximityPrize.SubmissionLower.AffinePack8R3
import ProximityPrize.SubmissionLower.AffinePack15R2
import ProximityPrize.SubmissionLower.AffinePack15R3
import ProximityPrize.SubmissionLower.AffinePack9R2
import ProximityPrize.SubmissionLower.AffinePack9R3
import ProximityPrize.SubmissionLower.AffinePack10R2
import ProximityPrize.SubmissionLower.AffinePack10R3
import ProximityPrize.SubmissionLower.AffinePack11R2
import ProximityPrize.SubmissionLower.AffinePack11R3
import ProximityPrize.SubmissionLower.AffinePack12R2
import ProximityPrize.SubmissionLower.AffinePack12R3
import ProximityPrize.SubmissionLower.AffinePack13R2
import ProximityPrize.SubmissionLower.AffinePack13R3
import ProximityPrize.SubmissionLower.AffinePack14R2
import ProximityPrize.SubmissionLower.AffinePack14R3
import ProximityPrize.SubmissionLower.AffineShort
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace Aster71.Swell.Affine
open Bevel.Tilt
theorem plans : All := by
  refine ⟨plan_a12_2_14,?_⟩
  intro b r χ hl hu hr hc
  interval_cases b
  · norm_num [Uses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl
    · exact plan_a8_2_15
    · exact plan_a8_2_25
    · exact plan_a8_3_15
    · exact plan_a8_3_25
  · norm_num [Uses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl
    · exact plan_a9_2_15
    · exact plan_a9_2_25
    · exact plan_a9_3_15
    · exact plan_a9_3_25
  · norm_num [Uses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl
    · exact plan_a10_2_15
    · exact plan_a10_2_25
    · exact plan_a10_3_15
    · exact plan_a10_3_25
  · norm_num [Uses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
    · exact plan_a11_2_10
    · exact plan_a11_2_11
    · exact plan_a11_2_13
    · exact plan_a11_2_20
    · exact plan_a11_2_21
    · exact plan_a11_2_23
    · exact plan_a11_3_10
    · exact plan_a11_3_11
    · exact plan_a11_3_13
    · exact plan_a11_3_20
    · exact plan_a11_3_21
    · exact plan_a11_3_23
  · norm_num [Uses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl|rfl
    · exact plan_a12_2_15
    · exact plan_a12_2_20
    · exact plan_a12_2_25
    · exact plan_a12_3_15
    · exact plan_a12_3_20
    · exact plan_a12_3_25
  · norm_num [Uses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl
    · exact plan_a13_2_15
    · exact plan_a13_2_25
    · exact plan_a13_3_15
    · exact plan_a13_3_25
  · norm_num [Uses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl
    · exact plan_a14_2_15
    · exact plan_a14_2_25
    · exact plan_a14_3_15
    · exact plan_a14_3_25
  · norm_num [Uses] at hc
    rcases hr with rfl|rfl <;> rcases hc with rfl|rfl
    · exact plan_a15_2_15
    · exact plan_a15_2_25
    · exact plan_a15_3_15
    · exact plan_a15_3_25
end Aster71.Swell.Affine

theorem Aster71.through969 : GoalPacket7101.ExcludeAt 250590000000000000 1 969 :=
  Affine7111.lower Aster71.Swell.Affine.plans
