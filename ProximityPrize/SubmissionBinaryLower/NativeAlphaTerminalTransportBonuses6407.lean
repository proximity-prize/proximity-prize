import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSiteClass6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6401Params B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index

noncomputable def terminalTransportLogBonus (D : KerD45Data) (x : L) : ℤ :=
  terminalSiteCredit (terminalExceptional D) x+7*alphaThreeCredit D x-7*squarePolarAllowance D x

noncomputable def terminalTransportLossBonus (D : KerD45Data) (x : L) : ℤ :=
  4*terminalSiteCredit (terminalExceptional D) x-168*alphaThreeCredit D x+
    116*terminalSiteCredit (fun i => D.k i=1) x+168*terminalSiteCredit (fun i => D.k i=0) x

noncomputable def terminalTransportLogSites (D : KerD45Data) : Finset L :=
  terminalMarkedSites (terminalExceptional D) ∪ (alphaThreeSites D ∪ squarePolarLowNodes D)

theorem terminalTransportLogBonus_zero (D : KerD45Data) (x : L)
    (out : x∉terminalTransportLogSites D) : terminalTransportLogBonus D x=0 := by
  have he : x∉terminalMarkedSites (terminalExceptional D) :=
    fun h => out (Finset.mem_union_left _ h)
  have ht : x∉alphaThreeSites D :=
    fun h => out (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hl : x∉squarePolarLowNodes D :=
    fun h => out (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  simp only [terminalTransportLogBonus,terminalSiteCredit,alphaThreeCredit,
    squarePolarAllowance,he,ht,hl,ite_false,mul_zero,add_zero,sub_zero]

theorem terminalTransportLogBonus_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) :
    (B6407H16Total.nativeExceptional D:ℤ)+7*D.n3-7*((D.n0+D.n1:ℕ):ℤ)≤
      ∑ x∈terminalTransportLogSites D,terminalTransportLogBonus D x := by
  let s := terminalTransportLogSites D
  have h : terminalMarkedSites (terminalExceptional D)⊆s := Finset.subset_union_left
  have t : alphaThreeSites D⊆s := Finset.subset_union_left.trans Finset.subset_union_right
  have low := sum_allowance_le D s
  change _≤∑ x∈s,terminalTransportLogBonus D x
  unfold terminalTransportLogBonus
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    sum_terminalSiteCredit _ _ h,terminalExceptional_count,sum_three_credit D cap s t]
  linarith only [low]

private theorem one_card (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i=1) (fun _ => Classical.propDecidable _) Finset.univ).card=D.n1 := by
  unfold KerD45Data.n1
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem zero_card (D : KerD45Data) :
    (@Finset.filter I (fun i : I => D.k i=0) (fun _ => Classical.propDecidable _) Finset.univ).card=D.n0 := by
  unfold KerD45Data.n0
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

theorem terminalTransportLossBonus_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (he : terminalMarkedSites (terminalExceptional D)⊆s)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalTransportLossBonus D x)=4*(B6407H16Total.nativeExceptional D:ℤ)-
      168*(D.n3:ℤ)+116*(D.n1:ℤ)+168*(D.n0:ℤ) := by
  unfold terminalTransportLossBonus
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_terminalSiteCredit _ _ he,terminalExceptional_count,sum_three_credit D cap s ht,
    sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]

noncomputable def terminalTransportLossBonusTight (D : KerD45Data) (x : L) : ℤ :=
  -1*terminalSiteCredit (terminalExceptional D) x-27*alphaThreeCredit D x+
    16*terminalSiteCredit (fun i => D.k i=1) x+20*terminalSiteCredit (fun i => D.k i=0) x

theorem terminalTransportLossBonusTight_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (he : terminalMarkedSites (terminalExceptional D)⊆s)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalTransportLossBonusTight D x)=-(B6407H16Total.nativeExceptional D:ℤ)-
      27*(D.n3:ℤ)+16*(D.n1:ℤ)+20*(D.n0:ℤ) := by
  unfold terminalTransportLossBonusTight
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_terminalSiteCredit _ _ he,terminalExceptional_count,sum_three_credit D cap s ht,
    sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]
  ring

noncomputable def terminalLossDBonus6410 (D : KerD45Data) (x : L) : ℤ :=
  -126*alphaThreeCredit D x+141*terminalSiteCredit (fun i => D.k i=1) x+
    152*terminalSiteCredit (fun i => D.k i=0) x

theorem terminalLossDBonus6410_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalLossDBonus6410 D x)=
      -126*(D.n3:ℤ)+141*(D.n1:ℤ)+152*(D.n0:ℤ) := by
  unfold terminalLossDBonus6410
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_three_credit D cap s ht,sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]

noncomputable def terminalLossEBonus6410 (D : KerD45Data) (x : L) : ℤ :=
  -13*alphaThreeCredit D x+28*terminalSiteCredit (fun i => D.k i=1) x+
    30*terminalSiteCredit (fun i => D.k i=0) x

theorem terminalLossEBonus6410_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalLossEBonus6410 D x)=
      -13*(D.n3:ℤ)+28*(D.n1:ℤ)+30*(D.n0:ℤ) := by
  unfold terminalLossEBonus6410
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_three_credit D cap s ht,sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]

noncomputable def terminalLossFBonus6411 (D : KerD45Data) (x : L) : ℤ :=
  -13*alphaThreeCredit D x+14*terminalSiteCredit (fun i => D.k i=1) x+
    16*terminalSiteCredit (fun i => D.k i=0) x

theorem terminalLossFBonus6411_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalLossFBonus6411 D x)=
      -13*(D.n3:ℤ)+14*(D.n1:ℤ)+16*(D.n0:ℤ) := by
  unfold terminalLossFBonus6411
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_three_credit D cap s ht,sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]

noncomputable def terminalLossGBonus6412 (D : KerD45Data) (x : L) : ℤ :=
  -33*alphaThreeCredit D x+45*terminalSiteCredit (fun i => D.k i=1) x+
    42*terminalSiteCredit (fun i => D.k i=0) x

theorem terminalLossGBonus6412_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalLossGBonus6412 D x)=
      -33*(D.n3:ℤ)+45*(D.n1:ℤ)+42*(D.n0:ℤ) := by
  unfold terminalLossGBonus6412
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_three_credit D cap s ht,sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]

noncomputable def terminalLossHBonus6412 (D : KerD45Data) (x : L) : ℤ :=
  -17*alphaThreeCredit D x+26*terminalSiteCredit (fun i => D.k i=1) x+
    28*terminalSiteCredit (fun i => D.k i=0) x

theorem terminalLossHBonus6412_sum (D : KerD45Data) (cap : ∀ i,D.k i≤3) (s : Finset L)
    (ht : alphaThreeSites D⊆s)
    (ho : terminalMarkedSites (fun i => D.k i=1)⊆s)
    (hz : terminalMarkedSites (fun i => D.k i=0)⊆s) :
    (∑ x∈s,terminalLossHBonus6412 D x)=
      -17*(D.n3:ℤ)+26*(D.n1:ℤ)+28*(D.n0:ℤ) := by
  unfold terminalLossHBonus6412
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_three_credit D cap s ht,sum_terminalSiteCredit _ _ ho,sum_terminalSiteCredit _ _ hz,one_card,zero_card]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
