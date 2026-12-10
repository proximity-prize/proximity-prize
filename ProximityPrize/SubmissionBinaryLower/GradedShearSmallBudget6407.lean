import ProximityPrize.SubmissionBinaryLower.GradedShearFastMoments6407
import ProximityPrize.SubmissionBinaryLower.GradedShearInterpolation6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearFast6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402QuotientSpace B6402MixedDegree B6402RegularSystem B6402Moments B6402LocalMoments B6402PrimarySystem
open B6407HomogeneousShear hiding grade
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
set_option Elab.async false
variable {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]

def smallWeight : ℕ := 160738967
def smallSeed (q : ℕ) : ℕ := 1500000000*q

private theorem source_spatial_count :
    shearCount 1048575 smallWeight 48 105 0=207665171022 := by
  rw [fastShearCount_eq _ _ _ _ _ (by decide)]
  decide +kernel

private theorem endpoint_counts :
    shearCount 1048575 smallWeight 48 105 44000=207247883406 ∧
    shearCount 1048575 (smallWeight-5510000) 47 101 44000=188319442543 := by
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide)]
  decide +kernel

private theorem local_ranks : rankKerD 48 48=76048 ∧ rankKerD 46 47=68103 := by
  rw [←B6401IntSmallCerts.rankKerDFast_eq,←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private theorem aux_moment : localMoment 46 47=3327318 := by
  decide +kernel

private theorem finish_budget (q H U c g p a : ℕ)
    (hq : q=1 ∨ q=2) (ht : H≤106*q)
    (co : c≤U*(smallSeed q+1))
    (src : U*(smallSeed q+1)+18928440863*(smallSeed q+1)-207665171022*(5001*q)≤g)
    (aC : a+q*3327318=68103*(smallSeed q-H+1))
    (sC : p≤76048*(smallSeed q+1)) :
    2097152*(p+1080*(smallSeed q+48*H+1))+c<g+2097152*a := by
  rcases hq with rfl|rfl <;> norm_num [smallSeed] at co src aC sC ht ⊢ <;> omega

attribute [local irreducible] shearCount

/-- A conservative checked seed budget for a genuinely seed-dependent
reduced denominator of spatial degree at most 48000. -/
theorem small_surplus (a : (Polynomial K)[X]) (F : ContactPoly (Polynomial K)) (q : ℕ)
    (hq : q=1 ∨ q=2) (nodes : Fintype.card I=2097152)
    (wf : 5510000≤wdeg 1048575 F)
    (t : a.natDegree≤44000) (h : seedDegree a≤101*q)
    (ht : mixed q F≤106*q) :
    GradedSurplus I a F 1048575 smallWeight 48 q (smallSeed q) (mixed q F) 48 15 105 := by
  let T := smallSeed q
  let H := mixed q F
  have direct := count_lower 1048575 smallWeight 48 q T 105 a.natDegree (seedDegree a)
    (5001*q) (by have p := Nat.mul_le_mul_right 48 h; omega) (by simp [T,smallSeed]; omega)
  let V := shearCount 1048575 smallWeight 48 105 a.natDegree
  let U := shearCount 1048575 (smallWeight-5510000) 47 101 a.natDegree
  rw [shearCount_card _ _ _ _ _ (by decide)] at direct
  change V*(T+1-5001*q)≤_ at direct
  have bS := spatial_card_compare 1048575 smallWeight smallWeight 48 105 a.natDegree 0
    (by decide) le_rfl (Nat.zero_le _)
  rw [shearCount_card _ _ _ _ _ (by decide),shearCount_card _ _ _ _ _ (by decide),
    source_spatial_count] at bS
  change V≤207665171022 at bS
  have pair := shearCount_pair_anti 1048575 smallWeight 5510000 48 105 a.natDegree 44000 t
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [endpoint_counts.1, endpoint_counts.2] at pair
  change 207247883406+U≤V+188319442543 at pair
  have bC := spatial_card_compare 1048575 (smallWeight-wdeg 1048575 F) (smallWeight-5510000)
    47 101 a.natDegree a.natDegree (by decide) (Nat.sub_le_sub_left wf _) le_rfl
  rw [shearCount_card 1048575 (smallWeight-wdeg 1048575 F) 47 101 a.natDegree (by decide),
    shearCount_card 1048575 (smallWeight-5510000) 47 101 a.natDegree (by decide)] at bC
  have co : Fintype.card (GradedSlots 1048575 (smallWeight-wdeg 1048575 F) 47 q (T-H) 101
      a.natDegree (seedDegree a))≤U*(T+1) := by
    have raw := count_upper 1048575 (smallWeight-wdeg 1048575 F) 47 q (T-H) 101
      a.natDegree (seedDegree a)
    rw [shearCount_card 1048575 (smallWeight-wdeg 1048575 F) 47 101 a.natDegree (by decide)] at raw
    have leT : T-H+1≤T+1 := by omega
    exact raw.trans (Nat.mul_le_mul bC leT)
  have src : U*(T+1)+18928440863*(T+1)-207665171022*(5001*q)≤
      Fintype.card (GradedSlots 1048575 smallWeight 48 q T 105 a.natDegree (seedDegree a)) := by
    have step := Nat.mul_le_mul_right (T+1) (show U+18928440863≤V by omega)
    rw [Nat.add_mul] at step
    have loss := Nat.mul_le_mul_right (5001*q) bS
    have decomp : V*(T+1)=V*(T+1-5001*q)+V*(5001*q) := by
      rw [←Nat.mul_add, Nat.sub_add_cancel (by unfold T smallSeed; omega)]
    omega
  have aC := B6407TotalDegree.seeds_exact 46 47 q (T-H) (by
    change H≤106*q at ht
    unfold T smallSeed
    omega)
  have sC := B6407TotalDegree.seeds_exact 48 48 q T (by unfold T smallSeed; omega)
  rw [local_ranks.2,aux_moment] at aC
  rw [local_ranks.1] at sC
  have extra : Fintype.card (Tests 48 48 15 105 (T+48*H))=1080*(T+48*H+1) := by
    rw [card_tests 48 48 15 105 _ (by decide) (by decide)]
  unfold GradedSurplus
  rw [nodes,extra]
  change H≤106*q at ht
  have sLe : Fintype.card (Seeds 48 48 q T)≤76048*(T+1) :=
    (Nat.le_add_right _ (q*localMoment 48 48)).trans sC.le
  exact finish_budget q H U _ _ _ _ hq ht co src aC sLe

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
