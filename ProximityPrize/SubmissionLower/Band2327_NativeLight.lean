import ProximityPrize.SubmissionLower.R6970Height2313Main
import ProximityPrize.SubmissionLower.R6970Height2313MainFast
import ProximityPrize.SubmissionLower.R6970Height2313Helper
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969FastCeil

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Koala6971.Band2327.NativeLight
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2313.Lower6960.Prefix6969Helper (helperBank)
open _root_.Research6969.TransitionBanks
open _root_.Research6969

def head : PhysicalWindow.Request := ⟨bank154 9140,10,3,2,385912,2⟩

def plan : Plan where
  last := 19
  reserve i := ![0, 10, 1, 8, 21, 8, 20, 41, 21, 10, 5, 25, 14, 41, 3, 65, 76, 2, 76, 76] i
  bank i := ![bank2 1526, bank61 2550, bank8 1693, bank41 3006, bank113 3746, bank48 2495, bank73 5732, bank145 8049, bank74 6640, bank42 4592, bank32 2251, bank140 4030, bank85 2922, bank119 45803, bank23 1901, bank198 9928, bank180 70295, bank14 1832, bank212 10931, bank174 199694] i
  head := head
  introIndices := [2, 17, 14, 10, 3, 9, 5, 1, 6, 8, 12, 4, 11, 7]
  historyValues := [![14052, 175470, 821430, 4606914],
    ![96292/121, 1082440/121, 4847700/49, 1625625/4],
    ![96292/121, 1082440/121, 4847700/49, 1625625/4],
    ![96292/121, 1082440/121, 4847700/49, 1625625/4],
    ![80264/121, 867485/121, 5011168/75, 14032516/49],
    ![80264/121, 867485/121, 5011168/75, 14032516/49],
    ![77324/147, 867485/121, 5011168/75, 14032516/49],
    ![1640767/3362, 22026647/3362, 49350512/841, 14032516/49],
    ![1640767/3362, 22026647/3362, 49350512/841, 14032516/49],
    ![1640767/3362, 22026647/3362, 49350512/841, 14032516/49],
    ![1640767/3362, 22026647/3362, 49350512/841, 14032516/49],
    ![1640767/3362, 22026647/3362, 49350512/841, 14032516/49],
    ![1640767/3362, 22026647/3362, 49350512/841, 14032516/49],
    ![1330489/3362, 22026647/3362, 49350512/841, 14032516/49],
    ![1330489/3362, 22026647/3362, 49350512/841, 14032516/49],
    ![1330489/3362, 2599760/441, 26289714/529, 544451520/2209],
    ![25627/74, 2599760/441, 26289714/529, 544451520/2209],
    ![25627/74, 2599760/441, 26289714/529, 544451520/2209],
    ![25627/74, 15685075/2738, 4645675/96, 139873076/605],
    ![462882/1369, 15685075/2738, 4645675/96, 139873076/605]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 6, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 20, 19, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 23, 22, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨33491/62500, 50183/62500, [373711320, 372617508, 372617508, 156044588, 372545443, 186245409, 81929316, 193906467, 387916908, 387916908, 129321324, 193906467, 78032661, 628724665, 105221489, 111800360, 775578214, 110815051, 150883784, 241845327],
    [922008, 925005, 925005, 2465655, 925202, 2035772, 4865989, 1943417, 883088, 883088, 3003186, 1943417, 5120258, 478510, 3742803, 3514489, 317571, 3548683, 2551435, 1514800], ![128376336478140, 1598306189868, 217660794300, 4222932770], 211459950927356498⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Research6970.Height2313.Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i; refine ⟨(hAB i).1, (hAB i).2, ?_⟩; fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 13 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 6 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 2 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 2 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 10 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 7 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel

private theorem head_2326 : (PhysicalWindow.Triangular head) 2326 2329 :=
  PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
private theorem head_2330 : (PhysicalWindow.Triangular head) 2330 2335 :=
  PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel)
theorem head_cover : PhysicalWindow.Cover (PhysicalWindow.Triangular head) 2335 2326 [2329, 2335] :=
  ⟨by decide, by decide, head_2326, by decide, by decide, head_2330, rfl⟩

private theorem free_0 : TransitionSources.Free 2326 0 (bank2 1526) := by
  have left : TransitionArithmetic.value (TransitionSources.request 0 (bank2 1526)) 2326 = 1331495710152 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 0 (bank2 1526)) 2327 = 1702401676896 := by decide +kernel
  refine ⟨rank2 1526, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_1 : TransitionSources.Free 2326 10 (bank61 2550) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank61 2550)) 2326 = 8029604242244 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank61 2550)) 2327 = 16727410052098 := by decide +kernel
  refine ⟨rank61 2550, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_2 : TransitionSources.Free 2326 1 (bank8 1693) := by
  have left : TransitionArithmetic.value (TransitionSources.request 1 (bank8 1693)) 2326 = 1843398911508 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 1 (bank8 1693)) 2327 = 2405678577456 := by decide +kernel
  refine ⟨rank8 1693, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_3 : TransitionSources.Free 2326 8 (bank41 3006) := by
  have left : TransitionArithmetic.value (TransitionSources.request 8 (bank41 3006)) 2326 = 9087618413108 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 8 (bank41 3006)) 2327 = 14672600347282 := by decide +kernel
  refine ⟨rank41 3006, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_4 : TransitionSources.Free 2326 21 (bank113 3746) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank113 3746)) 2326 = 891277472148 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank113 3746)) 2327 = 73365128848146 := by decide +kernel
  refine ⟨rank113 3746, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_5 : TransitionSources.Free 2326 8 (bank48 2495) := by
  have left : TransitionArithmetic.value (TransitionSources.request 8 (bank48 2495)) 2326 = 6857594460288 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 8 (bank48 2495)) 2327 = 11960323854336 := by decide +kernel
  refine ⟨rank48 2495, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_6 : TransitionSources.Free 2326 20 (bank73 5732) := by
  have left : TransitionArithmetic.value (TransitionSources.request 20 (bank73 5732)) 2326 = 26629228979262 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 20 (bank73 5732)) 2327 = 96651621641484 := by decide +kernel
  refine ⟨rank73 5732, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_7 : TransitionSources.Free 2326 41 (bank145 8049) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank145 8049)) 2326 = 23297700631100 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank145 8049)) 2327 = 768415327239700 := by decide +kernel
  refine ⟨rank145 8049, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_8 : TransitionSources.Free 2326 21 (bank74 6640) := by
  have left : TransitionArithmetic.value (TransitionSources.request 21 (bank74 6640)) 2326 = 37932181139829 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 21 (bank74 6640)) 2327 = 132947275282998 := by decide +kernel
  refine ⟨rank74 6640, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_9 : TransitionSources.Free 2326 10 (bank42 4592) := by
  have left : TransitionArithmetic.value (TransitionSources.request 10 (bank42 4592)) 2326 = 21577124826147 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 10 (bank42 4592)) 2327 = 34823777680659 := by decide +kernel
  refine ⟨rank42 4592, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_10 : TransitionSources.Free 2326 5 (bank32 2251) := by
  have left : TransitionArithmetic.value (TransitionSources.request 5 (bank32 2251)) 2326 = 4793098004784 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 5 (bank32 2251)) 2327 = 7066166852016 := by decide +kernel
  refine ⟨rank32 2251, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_11 : TransitionSources.Free 2326 25 (bank140 4030) := by
  have left : TransitionArithmetic.value (TransitionSources.request 25 (bank140 4030)) 2326 = 8637604065160 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 25 (bank140 4030)) 2327 = 167317107528116 := by decide +kernel
  refine ⟨rank140 4030, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_12 : TransitionSources.Free 2326 14 (bank85 2922) := by
  have left : TransitionArithmetic.value (TransitionSources.request 14 (bank85 2922)) 2326 = 8095291661018 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 14 (bank85 2922)) 2327 = 29781314957176 := by decide +kernel
  refine ⟨rank85 2922, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_13 : TransitionSources.Free 2326 41 (bank119 45803) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank119 45803)) 2326 = 3178778797458 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank119 45803)) 2327 = 12396092213933736 := by decide +kernel
  refine ⟨rank119 45803, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_14 : TransitionSources.Free 2326 3 (bank23 1901) := by
  have left : TransitionArithmetic.value (TransitionSources.request 3 (bank23 1901)) 2326 = 2902786818570 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 3 (bank23 1901)) 2327 = 4068927529644 := by decide +kernel
  refine ⟨rank23 1901, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_15 : TransitionSources.Free 2326 65 (bank198 9928) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank198 9928)) 2326 = 85885419875720 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank198 9928)) 2327 = 4692002695428775 := by decide +kernel
  refine ⟨rank198 9928, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_16 : TransitionSources.Free 2326 76 (bank180 70295) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank180 70295)) 2326 = 79336465021872 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank180 70295)) 2327 = 131612837549003280 := by decide +kernel
  refine ⟨rank180 70295, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_17 : TransitionSources.Free 2326 2 (bank14 1832) := by
  have left : TransitionArithmetic.value (TransitionSources.request 2 (bank14 1832)) 2326 = 2353987018695 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 2 (bank14 1832)) 2327 = 3179850801504 := by decide +kernel
  refine ⟨rank14 1832, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_18 : TransitionSources.Free 2326 76 (bank212 10931) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank212 10931)) 2326 = 307628371323456 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank212 10931)) 2327 = 9467325034813776 := by decide +kernel
  refine ⟨rank212 10931, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

private theorem free_19 : TransitionSources.Free 2326 76 (bank174 199694) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank174 199694)) 2326 = 16544722762200 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank174 199694)) 2327 = 991308974102037060 := by decide +kernel
  refine ⟨rank174 199694, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_, ?_⟩
  · rw [left]; decide
  · rw [left, right]; decide

theorem sources : plan.Sources 2326 Band.near.last helperBank 128637 2 1 257275 := by
  refine ⟨?_, rank154 9140, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel,
    by decide, by decide, by decide, rfl, rfl, rfl, by decide, by decide,
    rfl, rfl, by decide, rfl, by decide, by decide, ⟨_, head_cover⟩⟩
  intro i; fin_cases i
  · exact free_0
  · exact free_1
  · exact free_2
  · exact free_3
  · exact free_4
  · exact free_5
  · exact free_6
  · exact free_7
  · exact free_8
  · exact free_9
  · exact free_10
  · exact free_11
  · exact free_12
  · exact free_13
  · exact free_14
  · exact free_15
  · exact free_16
  · exact free_17
  · exact free_18
  · exact free_19

noncomputable section
open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet jetAt L)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues poleProduct nodeL)
open K1_14_2_2 (Active mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960.Far6969RescueGeometry (Model Family word)
open _root_.Lower6960.Prefix6969Early (Packet seed threshold lowFee ordinaryNearFee ordinaryNearOrd ordinaryNearSeed compensate)
open _root_.Lower6960 Research6966
open scoped Classical BigOperators

private def lowVotes (i : Fin 56) : ℕ := 179720 - (threshold i - 1 - 128637)
private def lowBad (i : Fin 56) : ℕ := 3 * (seed i + p * seed i)
private def lowUpper (i : Fin 56) : ℕ :=
  ((262144 - 179720) * ((2 * 133504 - 1) * seed i) + 179720) ^ 2 / (179720 - 133504) ^ 2
private theorem lowReceipt (i : Fin 56) :
    0 < lowVotes i ∧ lowBad i ≤ lowFee ∧ 262144 * lowUpper i ≤ (lowFee - lowBad i) * lowVotes i := by
  fin_cases i <;> decide +kernel
private theorem lowPerNode {d : ℕ} (hd : d ≤ 133504) (i : Fin 56) :
    ((262144 - 179720) * ((2 * d - 1) * seed i) + (179720 - d)) ^ 2 / (179720 - d) ^ 2 ≤ lowUpper i := by
  have power : (2 * d - 1) * seed i ≤ (2 * 133504 - 1) * seed i := Nat.mul_le_mul_right _ (by omega)
  have top : (262144 - 179720) * ((2 * d - 1) * seed i) + (179720 - d) ≤
      (262144 - 179720) * ((2 * 133504 - 1) * seed i) + 179720 :=
    Nat.add_le_add (Nat.mul_le_mul_left _ power) (Nat.sub_le ..)
  have bottom : (179720 - 133504) ^ 2 ≤ (179720 - d) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact (Nat.div_le_div_right (Nat.pow_le_pow_left top 2)).trans (Nat.div_le_div_left bottom (by decide))

theorem low_count {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (lo : 2326 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2335)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (ns : G.natDegree = 1) (quad : jetDegree G = 2) (i : Fin 56)
    (cap : seedDegree G ≤ seed i)
    (low : RawPhysicalDegree.weight (131071 - M.overhead.toNat)
      (131071 - M.overhead.toNat - 1) phys.raw < threshold i)
    (root : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ lowFee := by
  let h := M.overhead.toNat
  let d : ℕ := 131071 + h
  let W := RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw
  let v := 179720 - (W - (131071 - h - 1))
  have hp : 0 < h := by omega
  have hs : h ≤ 131070 := by omega
  have hd : d ≤ 133504 := by dsimp [d, h]; omega
  have sw : seed i ≤ 56 := by have := i.isLt; dsimp [seed]; omega
  have nodes (j : I) : (poleProduct D).eval (algebraMap K L (K1.node j)) ≠ 0 := by
    rw [poleProduct, eval_mul]; exact mul_ne_zero (noPole 0 j) (noPole 1 j)
  have height : 131071 + M.overhead ≤ (d : ℤ) := by dsimp [d, h]; push_cast; omega
  have cnt := PhysicalHelperTariff.price F sub hp hs phys prime ns quad (seed i) d
    ((K1_14_2_2_2_1.seedDegree_le G (seed i)).mp cap) (by change 3 * seed i < 2130706433; omega)
    height le_rfl (hd.trans_lt (by decide)) (hd.trans_lt (by decide)) nodes residues root
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)] at cnt
  change T.card * v ≤ lowBad i * v + 262144 *
    (((262144 - 179720) * ((2 * d - 1) * seed i) + (179720 - d)) ^ 2 / (179720 - d) ^ 2) at cnt
  have vv : lowVotes i ≤ v := by unfold lowVotes v W; dsimp [h]; omega
  obtain ⟨pos, feeFit, paid⟩ := lowReceipt i
  have bill : 262144 * (((262144 - 179720) * ((2 * d - 1) * seed i) + (179720 - d)) ^ 2 / (179720 - d) ^ 2)
      ≤ (lowFee - lowBad i) * v :=
    (Nat.mul_le_mul_left _ (lowPerNode hd i)).trans (paid.trans (Nat.mul_le_mul_left _ vv))
  apply Nat.le_of_mul_le_mul_right _ (pos.trans_le vv)
  apply cnt.trans
  calc _ ≤ lowBad i * v + (lowFee - lowBad i) * v := Nat.add_le_add_left bill _
       _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le feeFit]

theorem native_light_fee_exact :
    price.fee + ((ordinaryNearOrd - price.retainedCredit 0) * 338 +
      (ordinaryNearSeed - price.retainedCredit 1) * 5728) + lowFee ≤ ordinaryNearFee := by decide +kernel

theorem native_light_packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2326 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2335)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (known : PrefixRows.Common (evaluated Crt (word M) helperBank.shape
      (HelperSource.cutoffCount helperBank.shape 179720 M.overhead.toNat 10 - 1)) G)
    (slope : G.natDegree = 1) (quad : jetDegree G = 2) (i : Fin 56)
    (positive : 1 ≤ seedDegree G) (width : seedDegree G ≤ seed i)
    (low : RawPhysicalDegree.weight (131071 - M.overhead.toNat)
      (131071 - M.overhead.toNat - 1) phys.raw < threshold i) :
    Nonempty (Packet F Crt ordinaryNearFee ordinaryNearOrd ordinaryNearSeed 351 6143) := by
  have prime := Prefix6969MiddleTransfer.prime_of_irred known.1
  have lower := HelperWeightCap.weight_lower phys prime.ne_zero (131071 - M.overhead.toNat) (by omega)
  rw [quad, slope] at lower
  have floor : 257275 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat)
      (131071 - M.overhead.toNat - 1) phys.raw := by omega
  obtain ⟨R, J, C, A, same, pay, ms, mg, mo, covered⟩ := main_prefix F Crt
    plan valid Band.near price priced sources (by decide) lo hi noPole residues phys known quad.ge positive floor
  let T := Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)
  have lowPay : T.card ≤ lowFee :=
    low_count F (filter_subset _ _) lo hi noPole (fun γ h => residues γ (mem_filter.mp h).1)
      phys prime slope quad i width low (fun _ h => (mem_filter.mp h).2)
  have ma (P) (h : P ∈ J.final) : Active P := (J.kept_geom (mem_filter.mp h).1).1
  obtain ⟨f, project⟩ := JointProjection.exists_product A (fun q h => (mg q h).1)
  have measures := JointProjection.measures project J.final ma mo
  have md : mass J.final 0 ≤ 338 := by
    have q := ms 0
    change (mass J.final 0 : ℚ) ≤ 462882/1369 at q
    apply Nat.le_of_lt_succ
    exact_mod_cast q.trans_lt (by decide +kernel : (462882/1369 : ℚ) < 339)
  have mv : mass J.final 1 ≤ 5728 := by
    have q := ms 1
    change (mass J.final 1 : ℚ) ≤ 15685075/2738 at q
    apply Nat.le_of_lt_succ
    exact_mod_cast q.trans_lt (by decide +kernel : (15685075/2738 : ℚ) < 5729)
  let extra := (ordinaryNearOrd - price.retainedCredit 0) * 338 + (ordinaryNearSeed - price.retainedCredit 1) * 5728
  have adj : ordinaryNearOrd * f.natDegree + ordinaryNearSeed * K1_14_4.seedDegree f ≤
      price.charge J.final + extra := by
    have p0 := Nat.mul_le_mul_left ordinaryNearOrd measures.1
    have p1 := Nat.mul_le_mul_left ordinaryNearSeed measures.2
    have q0 := compensate ordinaryNearOrd (price.retainedCredit 0) (mass J.final 0) 338 md
    have q1 := compensate ordinaryNearSeed (price.retainedCredit 1) (mass J.final 1) 5728 mv
    unfold Pricing.charge extra
    simp only [Fin.sum_univ_four]
    omega
  have bill : price.fee + extra + lowFee ≤ ordinaryNearFee := native_light_fee_exact
  change C.paid.card + price.charge J.final ≤ price.fee at pay
  refine ⟨⟨C.paid ∪ T, A, f, project, fun q h => (mg q h).1, fun q h => (mg q h).2,
    (measures.1.trans md).trans (by decide), (measures.2.trans mv).trans (by decide), ?_, ?_⟩⟩
  · have union := card_union_le C.paid T; omega
  · intro γ hγ
    by_cases root : jetAt G (M.label γ) (F.scalar γ) = 0
    · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨hγ, root⟩))
    · have inMain : γ ∈ R.marks := mem_filter.mpr ⟨hγ, by simpa only [same] using root⟩
      rcases covered γ inMain with p | on
      · exact Or.inl (mem_union_left _ p)
      · exact Or.inr on

end
end Koala6971.Band2327.NativeLight
