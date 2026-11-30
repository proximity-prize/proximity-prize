import ProximityPrize.SubmissionBinaryLower.GradedShearWideNumbers6407
import ProximityPrize.SubmissionBinaryLower.GradedShearWideLocalNumbers6407
import ProximityPrize.SubmissionBinaryLower.GradedShearInterpolation6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402MixedDegree B6402RegularSystem B6402LocalMoments B6402PrimarySystem
open B6407HomogeneousShear hiding grade
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
set_option Elab.async false

private theorem finish_wide (q H h P C S L : ℕ)
    (hq : q=1 ∨ q=2) (ht : H≤106*q) (hh : h+5*q≤H)
    (heS : S+q*42116321654021148846+h*9107424646337556=13048909973721399*(wideSeed q+1))
    (heC : C+q*41979656361239374372+h*9049740949903976=13014717534018902*(wideSeed q-H+1))
    (heP : P+q*13160961767940=5707362165*(wideSeed q+1))
    (heL : L+q*13115370851108=5691753041*(wideSeed q-H+1)) :
    2097152*(P+694746*(wideSeed q+646*H+1))+C<S+2097152*L := by
  rcases hq with rfl|rfl <;> norm_num [wideSeed] at heS heC heP heL ht hh ⊢ <;> omega

private theorem flatWidth_weight_mono (w W W' s J t k r i : ℕ) (le : W≤W') :
    flatWidth w W s J t k r i≤flatWidth w W' s J t k r i := by
  unfold flatWidth
  split_ifs <;> omega

private theorem gradedCount_weight_mono (w W W' s q T J t h : ℕ) (le : W≤W') :
    gradedCount w W s q T J t h≤gradedCount w W' s q T J t h := by
  unfold gradedCount
  exact Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun i _ =>
    Nat.mul_le_mul_right _ (flatWidth_weight_mono w W W' s J t k r i le))))

attribute [local irreducible] gradedCount gradedMoment shearCount

variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]

/-- The exact seed-graded arithmetic covers every spatial denominator
through 200,878 and its allowed seed degree. -/
theorem wide_surplus (a : (Polynomial K)[X]) (F : ContactPoly (Polynomial K)) (q : ℕ)
    (hq : q=1 ∨ q=2) (nodes : Fintype.card I=2097152)
    (wf : 5510000≤wdeg 1048575 F)
    (t : a.natDegree≤200878) (h : seedDegree a+5*q≤mixed q F)
    (ht : mixed q F≤106*q) :
    GradedSurplus I a F 1048575 wideWeight 646 q (wideSeed q) (mixed q F) 3125 234 8339 := by
  let T := wideSeed q
  let H := mixed q F
  let d := a.natDegree
  let z := seedDegree a
  let S := gradedCount 1048575 wideWeight 646 q T 8339 200878 z
  let C := gradedCount 1048575 (wideWeight-5510000) 645 q (T-H) 8335 200878 z
  have hT : H≤T := by change H≤106*q at ht; unfold T wideSeed; omega
  have hz : z≤101*q := by change z+5*q≤H at h; change H≤106*q at ht; omega
  have hS : S+q*42116321654021148846+z*9107424646337556=13048909973721399*(T+1) := by
    have e := gradedCount_moment 1048575 9552409053 646 q T 8339 200878 z (by unfold T wideSeed; omega)
    rw [sourceGrade,sourcePower,sourceSize] at e
    exact e
  have hC : C+q*41979656361239374372+z*9049740949903976=13014717534018902*(T-H+1) := by
    have e := gradedCount_moment 1048575 9546899053 645 q (T-H) 8335 200878 z (by
      change H≤106*q at ht
      unfold T wideSeed
      omega)
    rw [cofactorGrade,cofactorPower,cofactorSize] at e
    exact e
  have p := B6407TotalDegree.seeds_exact 3125 646 q T (by unfold T wideSeed; omega)
  have l := B6407TotalDegree.seeds_exact 3123 645 q (T-H) (by
    change H≤106*q at ht
    unfold T wideSeed
    omega)
  rw [wide_ranks.1,primaryMoment] at p
  rw [wide_ranks.2,localCofactorMoment] at l
  change H≤106*q at ht
  change z+5*q≤H at h
  have fee := finish_wide q H z _ C S _ hq ht h hS hC p l
  have pair := gradedCount_pair_anti 1048575 wideWeight 5510000 646 q T 8339 d 200878 z H t
    (by decide) (by decide) (by decide) (by decide) (by decide) hT (by omega)
  let U := gradedCount 1048575 wideWeight 646 q T 8339 d z
  let V := gradedCount 1048575 (wideWeight-5510000) 645 q (T-H) 8335 d z
  change S+V≤U+C at pair
  let B := gradedCount 1048575 (wideWeight-wdeg 1048575 F) 645 q (T-H) 8335 d z
  have leC : B≤V := gradedCount_weight_mono 1048575 _ _ 645 q (T-H) 8335 d z
    (Nat.sub_le_sub_left wf wideWeight)
  have extra : Fintype.card (Tests 3125 646 234 8339 (T+646*H))=694746*(T+646*H+1) := by
    rw [card_tests 3125 646 234 8339 _ (by decide) (by decide)]
  unfold GradedSurplus
  rw [nodes,extra,
    gradedCount_card 1048575 (wideWeight-wdeg 1048575 F) 645 q (T-H) 8335 d z (by decide),
    gradedCount_card 1048575 wideWeight 646 q T 8339 d z (by decide)]
  change 2097152*(Fintype.card (Seeds 3125 646 q T)+694746*(T+646*H+1))+B<
    U+2097152*Fintype.card (Seeds 3123 645 q (T-H))
  omega

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
