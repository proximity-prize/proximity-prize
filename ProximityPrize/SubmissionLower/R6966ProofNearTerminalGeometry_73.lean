import ProximityPrize.SubmissionLower.Opt6972FastCover_73
import ProximityPrize.SubmissionLower.Z6969Pack0642_73
import ProximityPrize.SubmissionLower.Z6969Pack0560_73
import ProximityPrize.SubmissionLower.Z6969Pack0632_73
import ProximityPrize.SubmissionLower.Z6969Pack0558_73
import ProximityPrize.SubmissionLower.Z6969Pack0559_73
import ProximityPrize.SubmissionLower.Z6969Pack0590_73
import ProximityPrize.SubmissionLower.Z6969Pack0534_73
import ProximityPrize.SubmissionLower.Z6969FastCeil_73
import ProximityPrize.SubmissionLower.Z6969FastHist_73
import ProximityPrize.SubmissionLower.Z6969FastPrice_73
import ProximityPrize.SubmissionLower.R6966ProofOdeSurfaceBridge_73
import ProximityPrize.SubmissionLower.Z6969Pack0589_73
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Z6969Pack0520_73
import ProximityPrize.SubmissionLower.R6966ProofNearBook_73
import ProximityPrize.SubmissionLower.R6966ProofNativeAffineTariff_73
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts_73
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertBidegree
import ProximityPrize.SubmissionLower.R6966ProofWordSurfaceMarks
import ArkLib.ToMathlib.RingTheory.MvPolynomial.MonomialMap
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertComap
import ProximityPrize.SubmissionLower.R6966ProofPhysicalHelperTariff
import ProximityPrize.SubmissionLower.R6966ProofNativeWitnessBank
import ProximityPrize.SubmissionLower.R6966ProofSpreadInterval
import ProximityPrize.SubmissionLower.R6966ProofPadeResidualBank
set_option Elab.async false

-- merged module Z6969Pack0633
section Merged_Z6969Pack0633

set_option Elab.async false

-- Source: Research6969.PrefixMainDataHighQuadraticFinal9
section Z6969Source0809
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.HighQuadraticFinal9
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank144 4704, bank150 6517, bank120 36262, bank198 9780, bank210 11036, bank183 54742, bank174 148759, bank169 292467] i
  head := src1195
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 169611, 789260, 4134723],
    ![12303, 137663, 1244651/2, 3096562],
    ![53398/9, 596653/9, 619520, 3096562],
    ![29433/8, 640421/16, 2898574/9, 14018426/9],
    ![16211/9, 246593/12, 3371401/16, 17107361/16],
    ![24292/27, 912361/81, 4145615/36, 22797103/36],
    ![73478/121, 1185698/121, 5352251/49, 22797103/36],
    ![73478/121, 1185698/121, 5352251/49, 9465107/18],
    ![73478/121, 972637/121, 4360297/49, 19342072/49],
    ![63754/121, 3218858/441, 543881/8, 19342072/49],
    ![63754/121, 3218858/441, 543881/8, 44282362/121],
    ![61324/121, 3218858/441, 543881/8, 44282362/121],
    ![61324/121, 778469/121, 13456028/225, 56683864/225],
    ![61324/121, 778469/121, 1243349/21, 26908056/121],
    ![61324/121, 9587412/1681, 43158036/841, 26908056/121],
    ![667406/1681, 9587412/1681, 43158036/841, 26908056/121],
    ![667406/1681, 7016668/1323, 31559386/675, 10627600/49],
    ![667406/1681, 7020440/1369, 126374794/2809, 589201004/2809],
    ![954471/2738, 7020440/1369, 126374794/2809, 589201004/2809],
    ![462882/1369, 7020440/1369, 126374794/2809, 589201004/2809],
    ![459151/1369, 7020440/1369, 126374794/2809, 589201004/2809]]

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 10, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2378 (Band.near).last Prefix6969Helper.helperBank 128595 2 11 307920 := by
  refine ⟨?_, rank154 7627, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1195⟩⟩
  · intro i; fin_cases i
    · exact free4_0
    · exact free9_0
    · exact free17_0
    · exact free24_0
    · exact free32_0
    · exact free41_0
    · exact free42_2
    · exact free48_0
    · exact free61_0
    · exact free84_0
    · exact free85_0
    · exact free74_2
    · exact free113_0
    · exact free144_0
    · exact free150_0
    · exact free120_0
    · exact free198_0
    · exact free210_0
    · exact free183_0
    · exact free174_0
    · exact free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [347237618, 345737371, 346866748, 345292806, 345345864, 346411895, 345454338, 346601321, 167393660, 167913672, 168100202, 167868382, 115705130, 74375446, 67007639, 91113394, 105978186, 105482226, 127004852, 174035264, 235363704], [995690, 999805, 996707, 1001024, 1000879, 997955, 1000581, 997435, 2279648, 2270995, 2267891, 2271748, 3386480, 5382995, 6000881, 4362941, 3720836, 3738068, 3070334, 2185489, 1569886],
  ![124935761357280, 1605544152636, 211827333600, 4446368700], 191271299277004238⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3,3,3,3,3,3,3,3,7,7,7,7,9,15,16,12,10,10,9,6,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.HighQuadraticFinal9
end Z6969Source0809

-- Source: Research6969.PhysicalChecks052
section Z6969Source0810
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src504 : Request := ⟨⟨⟨2600,3628,783,264035⟩,527755772952576,4745819470168⟩,13,2,1,307784,13⟩
theorem cover504 : PhysicalWindow.Cover (PhysicalWindow.Triangular src504) 2475 2378 [2381, 2392, 2423, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src505 : Request := ⟨⟨⟨3950,5512,1189,208621⟩,1848744952463360,25255771038451⟩,16,2,1,307784,13⟩
theorem cover505 : PhysicalWindow.Cover (PhysicalWindow.Triangular src505) 2475 2378 [2380, 2388, 2411, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src506 : Request := ⟨⟨⟨4800,6698,1445,234698⟩,3317023033262080,55058665830093⟩,20,2,1,307784,13⟩
theorem cover506 : PhysicalWindow.Cover (PhysicalWindow.Triangular src506) 2475 2378 [2379, 2385, 2401, 2446, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src507 : Request := ⟨⟨⟨3950,5512,1169,422931⟩,1824966114017280,24923274283249⟩,25,2,1,307784,13⟩
theorem cover507 : PhysicalWindow.Cover (PhysicalWindow.Triangular src507) 2475 2378 [2379, 2385, 2402, 2450, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src508 : Request := ⟨⟨⟨1750,2442,527,91474⟩,161065121873920,975196209190⟩,0,2,1,307855,12⟩
theorem cover508 : PhysicalWindow.Cover (PhysicalWindow.Triangular src508) 2475 2378 [2384, 2404, 2461, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src509 : Request := ⟨⟨⟨1750,2442,527,102908⟩,161065121873920,975196209190⟩,1,2,1,307855,12⟩
theorem cover509 : PhysicalWindow.Cover (PhysicalWindow.Triangular src509) 2475 2378 [2385, 2408, 2473, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src510 : Request := ⟨⟨⟨1750,2442,527,115771⟩,161065121873920,975196209190⟩,2,2,1,307855,12⟩
theorem cover510 : PhysicalWindow.Cover (PhysicalWindow.Triangular src510) 2475 2378 [2384, 2404, 2461, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src511 : Request := ⟨⟨⟨1750,2442,527,130242⟩,161065121873920,975196209190⟩,3,2,1,307855,12⟩
theorem cover511 : PhysicalWindow.Cover (PhysicalWindow.Triangular src511) 2475 2378 [2382, 2397, 2439, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src512 : Request := ⟨⟨⟨1750,2442,527,146522⟩,161065121873920,975196209190⟩,4,2,1,307855,12⟩
theorem cover512 : PhysicalWindow.Cover (PhysicalWindow.Triangular src512) 2475 2378 [2380, 2388, 2411, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src513 : Request := ⟨⟨⟨2100,2930,632,164837⟩,278060332482560,2019119590628⟩,6,2,1,307855,12⟩
theorem cover513 : PhysicalWindow.Cover (PhysicalWindow.Triangular src513) 2475 2378 [2383, 2400, 2448, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src514 : Request := ⟨⟨⟨2600,3628,783,164837⟩,527755772952576,4745819470168⟩,8,2,1,307855,12⟩
theorem cover514 : PhysicalWindow.Cover (PhysicalWindow.Triangular src514) 2475 2378 [2381, 2393, 2426, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src515 : Request := ⟨⟨⟨3200,4465,947,185441⟩,970564165959680,10735676910569⟩,10,2,1,307855,12⟩
theorem cover515 : PhysicalWindow.Cover (PhysicalWindow.Triangular src515) 2475 2378 [2381, 2392, 2423, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src516 : Request := ⟨⟨⟨3200,4465,963,208621⟩,983050615259136,10877088344236⟩,13,2,1,307855,12⟩
theorem cover516 : PhysicalWindow.Cover (PhysicalWindow.Triangular src516) 2475 2378 [2380, 2388, 2410, 2472, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src517 : Request := ⟨⟨⟨3950,5512,1189,297039⟩,1848744952463360,25255771038451⟩,20,2,1,307855,12⟩
theorem cover517 : PhysicalWindow.Cover (PhysicalWindow.Triangular src517) 2475 2378 [2383, 2400, 2447, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src518 : Request := ⟨⟨⟨5700,7954,1716,297039⟩,5553838907981824,109473260530676⟩,25,2,1,307855,12⟩
theorem cover518 : PhysicalWindow.Cover (PhysicalWindow.Triangular src518) 2475 2378 [2380, 2388, 2410, 2471, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src519 : Request := ⟨⟨⟨1450,2023,436,102908⟩,91566841790464,459151377566⟩,0,2,1,307920,11⟩
theorem cover519 : PhysicalWindow.Cover (PhysicalWindow.Triangular src519) 2475 2378 [2382, 2396, 2437, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source0810

-- Source: Research6969.PrefixNormalDataSeed11
section Z6969Source0811
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed11
open Lower6960
open Prefix6969Rescue
open TransitionPacket
open PhysicalCatalogue TransitionBanks

def plan : Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,11⟩
  bank i := ![bank236 102908, bank244 115771, bank251 130242, bank244 146522, bank245 164837, bank270 208621, bank303 185441, bank314 264035, bank331 297039, bank303 297039, bank347 334168] i
  reserve i := ![0, 1, 3, 3, 4, 10, 10, 16, 20, 16, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307920
  seedFloor := 11

theorem sources : plan.Sources 2378 2475 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 102908
    · exact rank244 115771
    · exact rank251 130242
    · exact rank244 146522
    · exact rank245 164837
    · exact rank270 208621
    · exact rank303 185441
    · exact rank314 264035
    · exact rank331 297039
    · exact rank303 297039
    · exact rank347 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover519⟩
    · exact ⟨_, cover520⟩
    · exact ⟨_, cover522⟩
    · exact ⟨_, cover521⟩
    · exact ⟨_, cover523⟩
    · exact ⟨_, cover524⟩
    · exact ⟨_, cover525⟩
    · exact ⟨_, cover527⟩
    · exact ⟨_, cover528⟩
    · exact ⟨_, cover526⟩
    · exact ⟨_, cover529⟩

def price : NormalPrice := ⟨11, 95/100, 80/100, ![2273090674500, 220711052900, 7348298100, 668038800], 19525504448248811⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.Prefix6969MainCases.HighQuadraticFinal9 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.Prefix6969MainCases.HighQuadraticFinal9.plan Lower6960.Prefix6969MainCases.HighQuadraticFinal9.price
    plan price SmallCertificates.primary11 SmallCertificates.rescue11 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 319
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 11))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 11 ≤ seedDegree G)
    (floor : 307920 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (TransitionPacket.Pair F Crt G SmallCertificates.primary11 SmallCertificates.rescue11) :=
  TransitionPacket.of_normal F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal9.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal9.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal9.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 11))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 11 ≤ seedDegree G)
    (floor : 307920 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : TransitionPacket.Pair F Crt G SmallCertificates.primary11 SmallCertificates.rescue11,
      P.mainGrade=335 ∧ P.rescueGrade=319 :=
  TransitionPacket.of_normal_with_grades F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal9.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal9.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal9.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.NormalPrefixData.Seed11
end Z6969Source0811

-- Source: Research6969.PrefixMainDataHighQuadraticFinal10
section Z6969Source0812
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.HighQuadraticFinal10
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank23 1898, bank25 2129, bank32 2243, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank116 3644, bank168 4492, bank125 29117, bank150 6517, bank198 9780, bank183 54742, bank210 11036, bank174 148759, bank169 292467] i
  head := src1194
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![14908, 168210, 783398, 3876553],
    ![12303, 136754, 618235, 3055556],
    ![53398/9, 592714/9, 618235, 3055556],
    ![3599, 39922, 2895196/9, 14284348/9],
    ![60148/25, 693074/25, 210771, 4532641/4],
    ![16211/9, 183758/9, 1674843/8, 8440409/8],
    ![18775/16, 205865/16, 396682/3, 644809],
    ![89110/121, 957540/121, 4339504/49, 20734130/49],
    ![89110/121, 957540/121, 928879/12, 13482829/36],
    ![63754/121, 3201284/441, 543881/8, 13482829/36],
    ![63754/121, 777460/121, 4504528/75, 54849488/225],
    ![63754/121, 777460/121, 4504528/75, 25355094/121],
    ![675632/1681, 777460/121, 4504528/75, 25355094/121],
    ![675632/1681, 9519136/1681, 42853016/841, 25355094/121],
    ![675632/1681, 6967784/1323, 31341428/675, 25355094/121],
    ![954471/2738, 6967784/1323, 31341428/675, 25355094/121],
    ![954471/2738, 6970950/1369, 125491044/2809, 10969784/53],
    ![462882/1369, 6970950/1369, 125491044/2809, 10969784/53],
    ![459151/1369, 6970950/1369, 125491044/2809, 10969784/53]]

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 0, 0, 0, 7, 7, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2378 (Band.near).last Prefix6969Helper.helperBank 128595 2 12 307855 := by
  refine ⟨?_, rank154 7526, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1194⟩⟩
  · intro i; fin_cases i
    · exact free4_0
    · exact free9_0
    · exact free17_0
    · exact free23_0
    · exact free25_0
    · exact free32_0
    · exact free44_0
    · exact free54_0
    · exact free74_1
    · exact free84_0
    · exact free116_1
    · exact free168_0
    · exact free125_0
    · exact free150_0
    · exact free198_0
    · exact free183_0
    · exact free210_0
    · exact free174_0
    · exact free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [346637688, 344269577, 345619771, 344389332, 346583922, 346431214, 345948067, 148276282, 148286168, 148015580, 115204231, 72174725, 70938634, 90577119, 104163548, 103997084, 126478123, 173508536, 234961833], [997335, 1003831, 1000127, 1003502, 997483, 997902, 999227, 2597773, 2597609, 2602111, 3400494, 5558053, 5656379, 4390007, 3783884, 3789668, 3085071, 2191846, 1573193],
  ![124722440193060, 1605978237552, 211465649700, 4505821950], 189980043011717460⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3,3,3,3,3,3,3,7,7,7,9,15,15,12,10,10,9,6,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.HighQuadraticFinal10
end Z6969Source0812

-- Source: Research6969.PrefixNormalDataSeed12
section Z6969Source0813
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed12
open Lower6960
open Prefix6969Rescue
open TransitionPacket
open PhysicalCatalogue TransitionBanks

def plan : Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,12⟩
  bank i := ![bank245 91474, bank245 102908, bank245 115771, bank245 130242, bank245 146522, bank252 164837, bank270 164837, bank302 185441, bank303 208621, bank315 297039, bank347 297039] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 13, 20, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307855
  seedFloor := 12

theorem sources : plan.Sources 2378 2475 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank245 91474
    · exact rank245 102908
    · exact rank245 115771
    · exact rank245 130242
    · exact rank245 146522
    · exact rank252 164837
    · exact rank270 164837
    · exact rank302 185441
    · exact rank303 208621
    · exact rank315 297039
    · exact rank347 297039
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover508⟩
    · exact ⟨_, cover509⟩
    · exact ⟨_, cover510⟩
    · exact ⟨_, cover511⟩
    · exact ⟨_, cover512⟩
    · exact ⟨_, cover513⟩
    · exact ⟨_, cover514⟩
    · exact ⟨_, cover515⟩
    · exact ⟨_, cover516⟩
    · exact ⟨_, cover517⟩
    · exact ⟨_, cover518⟩

def price : NormalPrice := ⟨12, 95/100, 80/100, ![2479734653940, 221989487828, 8016323172, 668038800], 17521971062957074⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.Prefix6969MainCases.HighQuadraticFinal10 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.Prefix6969MainCases.HighQuadraticFinal10.plan Lower6960.Prefix6969MainCases.HighQuadraticFinal10.price
    plan price SmallCertificates.primary12 SmallCertificates.rescue12 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 319
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 12))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 12 ≤ seedDegree G)
    (floor : 307855 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (TransitionPacket.Pair F Crt G SmallCertificates.primary12 SmallCertificates.rescue12) :=
  TransitionPacket.of_normal F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal10.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal10.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal10.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 12))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 12 ≤ seedDegree G)
    (floor : 307855 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : TransitionPacket.Pair F Crt G SmallCertificates.primary12 SmallCertificates.rescue12,
      P.mainGrade=335 ∧ P.rescueGrade=319 :=
  TransitionPacket.of_normal_with_grades F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal10.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal10.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal10.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.NormalPrefixData.Seed12
end Z6969Source0813

-- Source: Research6969.PrefixMainDataHighQuadraticFinal11
section Z6969Source0814
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.HighQuadraticFinal11
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank140 3997, bank150 6517, bank120 36262, bank198 9780, bank210 11036, bank183 54742, bank174 148759, bank169 292467] i
  head := src1193
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 168947, 785812, 4106744],
    ![12303, 135854, 614185, 3014956],
    ![53398/9, 588814/9, 614185, 3014956],
    ![29433/8, 315889/8, 2859580/9, 13648988/9],
    ![16211/9, 20287, 1664093/8, 8328259/8],
    ![24292/27, 901708/81, 2048587/18, 11098157/18],
    ![73478/121, 106804/11, 5303810/49, 11098157/18],
    ![73478/121, 106804/11, 108095, 4607833/9],
    ![73478/121, 958366/121, 4296982/49, 18832336/49],
    ![63754/121, 3183884/441, 543881/8, 18832336/49],
    ![63754/121, 3183884/441, 543881/8, 43115356/121],
    ![61324/121, 3183884/441, 543881/8, 43115356/121],
    ![61324/121, 767012/121, 13252616/225, 55190032/225],
    ![61324/121, 767012/121, 13252616/225, 55190032/225],
    ![61324/121, 9451536/1681, 42551016/841, 193580968/841],
    ![667406/1681, 9451536/1681, 42551016/841, 193580968/841],
    ![667406/1681, 6919384/1323, 31125628/675, 9683504/45],
    ![667406/1681, 6921950/1369, 124616044/2809, 573673352/2809],
    ![954471/2738, 6921950/1369, 124616044/2809, 573673352/2809],
    ![462882/1369, 6921950/1369, 124616044/2809, 573673352/2809],
    ![459151/1369, 6921950/1369, 124616044/2809, 573673352/2809]]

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2378 (Band.near).last Prefix6969Helper.helperBank 128595 2 13 307784 := by
  refine ⟨?_, rank154 7426, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1193⟩⟩
  · intro i; fin_cases i
    · exact free4_0
    · exact free9_0
    · exact free17_0
    · exact free24_0
    · exact free32_0
    · exact free41_0
    · exact free42_2
    · exact free48_0
    · exact free61_0
    · exact free84_0
    · exact free85_0
    · exact free74_2
    · exact free113_0
    · exact free140_0
    · exact free150_0
    · exact free120_0
    · exact free198_0
    · exact free210_0
    · exact free183_0
    · exact free174_0
    · exact free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [343327582, 341189021, 341626312, 343212877, 341490189, 341440659, 342758902, 341873686, 166176893, 166760033, 166774755, 166775386, 82086581, 85399035, 66322186, 89606398, 103422350, 103280909, 125956610, 172987022, 234563942], [1006415, 1012281, 1011081, 1006729, 1011455, 1011590, 1007975, 1010403, 2299896, 2290192, 2289947, 2289937, 4862264, 4665402, 6063052, 4439000, 3813494, 3819469, 3099662, 2198140, 1576467],
  ![124511231692440, 1606407875728, 211107547800, 4541255390], 188763093393221843⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3,3,3,3,3,3,3,3,7,7,7,7,13,13,16,12,11,11,9,6,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.HighQuadraticFinal11
end Z6969Source0814

-- Source: Research6969.PhysicalChecks051
section Z6969Source0815
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src488 : Request := ⟨⟨⟨2100,2931,632,81311⟩,278060332482560,2021337557218⟩,1,2,1,307708,14⟩
theorem cover488 : PhysicalWindow.Cover (PhysicalWindow.Triangular src488) 2475 2378 [2379, 2385, 2402, 2450, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src489 : Request := ⟨⟨⟨2100,2930,632,91474⟩,278060332482560,2019119590628⟩,2,2,1,307708,14⟩
theorem cover489 : PhysicalWindow.Cover (PhysicalWindow.Triangular src489) 2475 2378 [2384, 2403, 2457, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src490 : Request := ⟨⟨⟨1750,2442,518,115771⟩,158964379549696,962176592398⟩,3,2,1,307708,14⟩
theorem cover490 : PhysicalWindow.Cover (PhysicalWindow.Triangular src490) 2475 2378 [2381, 2392, 2424, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src491 : Request := ⟨⟨⟨2100,2930,622,102908⟩,274699477319680,1994139134137⟩,3,2,1,307708,14⟩
theorem cover491 : PhysicalWindow.Cover (PhysicalWindow.Triangular src491) 2475 2378 [2380, 2389, 2415, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src492 : Request := ⟨⟨⟨2600,3628,770,130242⟩,521059839508480,4684185417862⟩,6,2,1,307708,14⟩
theorem cover492 : PhysicalWindow.Cover (PhysicalWindow.Triangular src492) 2475 2378 [2383, 2401, 2452, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src493 : Request := ⟨⟨⟨2600,3628,783,164837⟩,527755772952576,4745819470168⟩,10,2,1,307708,14⟩
theorem cover493 : PhysicalWindow.Cover (PhysicalWindow.Triangular src493) 2475 2378 [2380, 2389, 2414, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src494 : Request := ⟨⟨⟨3200,4465,963,146522⟩,983050615259136,10877088344236⟩,10,2,1,307708,14⟩
theorem cover494 : PhysicalWindow.Cover (PhysicalWindow.Triangular src494) 2475 2378 [2380, 2389, 2414, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src495 : Request := ⟨⟨⟨3950,5512,1189,164837⟩,1848744952463360,25255771038451⟩,13,2,1,307708,14⟩
theorem cover495 : PhysicalWindow.Cover (PhysicalWindow.Triangular src495) 2475 2378 [2379, 2385, 2402, 2449, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src496 : Request := ⟨⟨⟨5700,7954,1716,264035⟩,5553838907981824,109473260530676⟩,25,2,1,307708,14⟩
theorem cover496 : PhysicalWindow.Cover (PhysicalWindow.Triangular src496) 2475 2378 [2384, 2404, 2459, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src497 : Request := ⟨⟨⟨5700,7954,1716,334168⟩,5553838907981824,109473260530676⟩,32,2,1,307708,14⟩
theorem cover497 : PhysicalWindow.Cover (PhysicalWindow.Triangular src497) 2475 2378 [2382, 2396, 2435, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src498 : Request := ⟨⟨⟨1750,2442,527,81311⟩,161065121873920,975196209190⟩,0,2,1,307784,13⟩
theorem cover498 : PhysicalWindow.Cover (PhysicalWindow.Triangular src498) 2475 2378 [2381, 2392, 2423, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src499 : Request := ⟨⟨⟨1750,2442,527,91474⟩,161065121873920,975196209190⟩,1,2,1,307784,13⟩
theorem cover499 : PhysicalWindow.Cover (PhysicalWindow.Triangular src499) 2475 2378 [2382, 2396, 2436, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src500 : Request := ⟨⟨⟨1750,2442,527,102908⟩,161065121873920,975196209190⟩,2,2,1,307784,13⟩
theorem cover500 : PhysicalWindow.Cover (PhysicalWindow.Triangular src500) 2475 2378 [2381, 2393, 2427, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src501 : Request := ⟨⟨⟨2100,2930,632,115771⟩,278060332482560,2019119590628⟩,4,2,1,307784,13⟩
theorem cover501 : PhysicalWindow.Cover (PhysicalWindow.Triangular src501) 2475 2378 [2380, 2389, 2414, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src502 : Request := ⟨⟨⟨2100,2930,632,146522⟩,278060332482560,2019119590628⟩,6,2,1,307784,13⟩
theorem cover502 : PhysicalWindow.Cover (PhysicalWindow.Triangular src502) 2475 2378 [2381, 2392, 2424, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src503 : Request := ⟨⟨⟨3200,4465,963,164837⟩,983050615259136,10877088344236⟩,10,2,1,307784,13⟩
theorem cover503 : PhysicalWindow.Cover (PhysicalWindow.Triangular src503) 2475 2378 [2383, 2400, 2447, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source0815

-- Source: Research6969.PrefixNormalDataSeed13
section Z6969Source0816
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed13
open Lower6960
open Prefix6969Rescue
open TransitionPacket
open PhysicalCatalogue TransitionBanks

def plan : Prefix6969Rescue.Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,2,1,13⟩
  bank i := ![bank245 81311, bank245 91474, bank245 102908, bank252 115771, bank252 146522, bank303 164837, bank315 208621, bank270 264035, bank332 234698, bank314 422931] i
  reserve i := ![0, 1, 2, 4, 6, 10, 16, 13, 20, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307784
  seedFloor := 13

theorem sources : plan.Sources 2378 2475 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank245 81311
    · exact rank245 91474
    · exact rank245 102908
    · exact rank252 115771
    · exact rank252 146522
    · exact rank303 164837
    · exact rank315 208621
    · exact rank270 264035
    · exact rank332 234698
    · exact rank314 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover498⟩
    · exact ⟨_, cover499⟩
    · exact ⟨_, cover500⟩
    · exact ⟨_, cover501⟩
    · exact ⟨_, cover502⟩
    · exact ⟨_, cover503⟩
    · exact ⟨_, cover505⟩
    · exact ⟨_, cover504⟩
    · exact ⟨_, cover506⟩
    · exact ⟨_, cover507⟩

def price : NormalPrice := ⟨13, 90/100, 80/100, ![2686379164200, 223267926040, 7312870450, 562538500], 15299148381475572⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.Prefix6969MainCases.HighQuadraticFinal11 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.Prefix6969MainCases.HighQuadraticFinal11.plan Lower6960.Prefix6969MainCases.HighQuadraticFinal11.price
    plan price SmallCertificates.primary13 SmallCertificates.rescue13 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 256
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 13))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 13 ≤ seedDegree G)
    (floor : 307784 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (TransitionPacket.Pair F Crt G SmallCertificates.primary13 SmallCertificates.rescue13) :=
  TransitionPacket.of_normal F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal11.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal11.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal11.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 13))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 13 ≤ seedDegree G)
    (floor : 307784 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : TransitionPacket.Pair F Crt G SmallCertificates.primary13 SmallCertificates.rescue13,
      P.mainGrade=335 ∧ P.rescueGrade=256 :=
  TransitionPacket.of_normal_with_grades F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal11.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal11.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal11.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.NormalPrefixData.Seed13
end Z6969Source0816

-- Source: Research6969.PrefixMainDataHighQuadraticFinal12
section Z6969Source0817
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.HighQuadraticFinal12
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

def plan : Plan where
  last := 19
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 14, 13, 21, 18, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank44 2409, bank53 2871, bank62 3617, bank72 2841, bank84 5564, bank104 3359, bank137 3540, bank168 4492, bank125 29117, bank150 6517, bank198 9780, bank181 61748, bank212 10770, bank174 148759, bank169 292467] i
  head := src1192
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14876, 167196, 777376, 3825815],
    ![12303, 134954, 610135, 2974356],
    ![53398/9, 584914/9, 610135, 2974356],
    ![29433/8, 313739/8, 2840180/9, 1496132],
    ![16211/9, 181408/9, 1653343/8, 8216109/8],
    ![18775/16, 203115/16, 396682/3, 644809],
    ![86808/121, 86994/11, 4296996/49, 21032946/49],
    ![86808/121, 86994/11, 4296996/49, 21032946/49],
    ![86808/121, 86994/11, 4296996/49, 10406583/25],
    ![63754/121, 3166484/441, 543881/8, 20380932/49],
    ![63754/121, 3166484/441, 543881/8, 49216068/169],
    ![63754/121, 783924/121, 252225/4, 1152624/5],
    ![63754/121, 783924/121, 252225/4, 2243754/11],
    ![675632/1681, 783924/121, 252225/4, 2243754/11],
    ![675632/1681, 9383936/1681, 42249016/841, 2243754/11],
    ![675632/1681, 2290328/441, 10303276/225, 2243754/11],
    ![474397/1369, 2290328/441, 10303276/225, 2243754/11],
    ![474397/1369, 13767117/2738, 123585630/2809, 552307140/2809],
    ![462882/1369, 13767117/2738, 123585630/2809, 552307140/2809],
    ![459151/1369, 13767117/2738, 123585630/2809, 552307140/2809]]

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 8, 0, 0, 0, 6, 0, 0, 7, 7, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2378 (Band.near).last Prefix6969Helper.helperBank 128595 2 14 307708 := by
  refine ⟨?_, rank154 7326, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1192⟩⟩
  · intro i; fin_cases i
    · exact free4_0
    · exact free9_0
    · exact free17_0
    · exact free24_0
    · exact free32_0
    · exact free44_0
    · exact free53_0
    · exact free62_0
    · exact free72_0
    · exact free84_0
    · exact free104_0
    · exact free137_0
    · exact free168_0
    · exact free125_0
    · exact free150_0
    · exact free198_0
    · exact free181_0
    · exact free212_0
    · exact free174_0
    · exact free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [341787488, 341116563, 341144819, 341682580, 340027131, 339521361, 147288481, 147223286, 147650649, 147775109, 147178201, 113894694, 73919046, 70300188, 89071748, 101196160, 101453735, 125093474, 172432324, 234141703], [1010639, 1012479, 1012402, 1010927, 1015468, 1016855, 2614211, 2615296, 2608184, 2606113, 2616046, 3445784, 5419300, 5707165, 4465984, 3907532, 3896651, 3123811, 2204835, 1579942],
  ![124287098786460, 1606864249892, 210727532700, 4645959920], 186758362739477151⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3,3,3,3,3,3,7,7,7,7,7,10,15,15,12,11,11,9,6,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.HighQuadraticFinal12
end Z6969Source0817

-- Source: Research6969.PhysicalChecks050
section Z6969Source0818
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src472 : Request := ⟨⟨⟨3200,4465,947,130242⟩,970564165959680,10735676910569⟩,10,2,1,307536,16⟩
theorem cover472 : PhysicalWindow.Cover (PhysicalWindow.Triangular src472) 2475 2378 [2380, 2388, 2411, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src473 : Request := ⟨⟨⟨3200,4465,963,146522⟩,983050615259136,10877088344236⟩,13,2,1,307536,16⟩
theorem cover473 : PhysicalWindow.Cover (PhysicalWindow.Triangular src473) 2475 2378 [2381, 2392, 2423, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src474 : Request := ⟨⟨⟨4800,6698,1445,185441⟩,3317023033262080,55058665830093⟩,20,2,1,307536,16⟩
theorem cover474 : PhysicalWindow.Cover (PhysicalWindow.Triangular src474) 2475 2378 [2383, 2400, 2447, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src475 : Request := ⟨⟨⟨5700,7954,1716,264035⟩,5553838907981824,109473260530676⟩,32,2,1,307536,16⟩
theorem cover475 : PhysicalWindow.Cover (PhysicalWindow.Triangular src475) 2475 2378 [2380, 2388, 2410, 2471, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src476 : Request := ⟨⟨⟨1450,2023,436,72277⟩,91566841790464,459151377566⟩,0,2,1,307626,15⟩
theorem cover476 : PhysicalWindow.Cover (PhysicalWindow.Triangular src476) 2475 2378 [2381, 2393, 2427, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src477 : Request := ⟨⟨⟨1750,2442,518,81311⟩,158964379549696,962176592398⟩,1,2,1,307626,15⟩
theorem cover477 : PhysicalWindow.Cover (PhysicalWindow.Triangular src477) 2475 2378 [2381, 2392, 2424, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src478 : Request := ⟨⟨⟨1750,2442,527,102908⟩,161065121873920,975196209190⟩,3,2,1,307626,15⟩
theorem cover478 : PhysicalWindow.Cover (PhysicalWindow.Triangular src478) 2475 2378 [2384, 2405, 2465, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src479 : Request := ⟨⟨⟨2100,2930,632,91474⟩,278060332482560,2019119590628⟩,3,2,1,307626,15⟩
theorem cover479 : PhysicalWindow.Cover (PhysicalWindow.Triangular src479) 2475 2378 [2384, 2404, 2461, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src480 : Request := ⟨⟨⟨1750,2442,527,115771⟩,161065121873920,975196209190⟩,4,2,1,307626,15⟩
theorem cover480 : PhysicalWindow.Cover (PhysicalWindow.Triangular src480) 2475 2378 [2382, 2396, 2436, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src481 : Request := ⟨⟨⟨2100,2930,622,102908⟩,274699477319680,1994139134137⟩,4,2,1,307626,15⟩
theorem cover481 : PhysicalWindow.Cover (PhysicalWindow.Triangular src481) 2475 2378 [2380, 2388, 2411, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src482 : Request := ⟨⟨⟨2600,3628,783,130242⟩,527755772952576,4745819470168⟩,8,2,1,307626,15⟩
theorem cover482 : PhysicalWindow.Cover (PhysicalWindow.Triangular src482) 2475 2378 [2384, 2403, 2457, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src483 : Request := ⟨⟨⟨3200,4465,947,146522⟩,970564165959680,10735676910569⟩,10,2,1,307626,15⟩
theorem cover483 : PhysicalWindow.Cover (PhysicalWindow.Triangular src483) 2475 2378 [2382, 2396, 2436, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src484 : Request := ⟨⟨⟨3200,4465,963,164837⟩,983050615259136,10877088344236⟩,13,2,1,307626,15⟩
theorem cover484 : PhysicalWindow.Cover (PhysicalWindow.Triangular src484) 2475 2378 [2382, 2396, 2435, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src485 : Request := ⟨⟨⟨4800,6698,1445,208621⟩,3317023033262080,55058665830093⟩,20,2,1,307626,15⟩
theorem cover485 : PhysicalWindow.Cover (PhysicalWindow.Triangular src485) 2475 2378 [2385, 2407, 2468, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src486 : Request := ⟨⟨⟨5700,7954,1716,297039⟩,5553838907981824,109473260530676⟩,32,2,1,307626,15⟩
theorem cover486 : PhysicalWindow.Cover (PhysicalWindow.Triangular src486) 2475 2378 [2381, 2392, 2422, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src487 : Request := ⟨⟨⟨1450,2023,436,81311⟩,91566841790464,459151377566⟩,0,2,1,307708,14⟩
theorem cover487 : PhysicalWindow.Cover (PhysicalWindow.Triangular src487) 2475 2378 [2383, 2400, 2449, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source0818

-- Source: Research6969.PrefixNormalDataSeed14
section Z6969Source0819
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed14
open Lower6960
open Prefix6969Rescue
open TransitionPacket
open PhysicalCatalogue TransitionBanks

def plan : Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,14⟩
  bank i := ![bank236 81311, bank255 81311, bank252 91474, bank251 102908, bank244 115771, bank269 130242, bank303 146522, bank270 164837, bank315 164837, bank347 264035, bank347 334168] i
  reserve i := ![0, 1, 2, 3, 3, 6, 10, 10, 13, 25, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307708
  seedFloor := 14

theorem sources : plan.Sources 2378 2475 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 81311
    · exact rank255 81311
    · exact rank252 91474
    · exact rank251 102908
    · exact rank244 115771
    · exact rank269 130242
    · exact rank303 146522
    · exact rank270 164837
    · exact rank315 164837
    · exact rank347 264035
    · exact rank347 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover487⟩
    · exact ⟨_, cover488⟩
    · exact ⟨_, cover489⟩
    · exact ⟨_, cover491⟩
    · exact ⟨_, cover490⟩
    · exact ⟨_, cover492⟩
    · exact ⟨_, cover494⟩
    · exact ⟨_, cover493⟩
    · exact ⟨_, cover495⟩
    · exact ⟨_, cover496⟩
    · exact ⟨_, cover497⟩

def price : NormalPrice := ⟨14, 90/100, 80/100, ![2893023674460, 224546364252, 9352376748, 668038800], 14880401341710384⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.Prefix6969MainCases.HighQuadraticFinal12 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.Prefix6969MainCases.HighQuadraticFinal12.plan Lower6960.Prefix6969MainCases.HighQuadraticFinal12.price
    plan price SmallCertificates.primary14 SmallCertificates.rescue14 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 293
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 14))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 14 ≤ seedDegree G)
    (floor : 307708 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (TransitionPacket.Pair F Crt G SmallCertificates.primary14 SmallCertificates.rescue14) :=
  TransitionPacket.of_normal F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal12.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal12.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal12.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 14))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 14 ≤ seedDegree G)
    (floor : 307708 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : TransitionPacket.Pair F Crt G SmallCertificates.primary14 SmallCertificates.rescue14,
      P.mainGrade=335 ∧ P.rescueGrade=293 :=
  TransitionPacket.of_normal_with_grades F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal12.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal12.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal12.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.NormalPrefixData.Seed14
end Z6969Source0819

-- Source: Research6969.PrefixMainDataHighQuadraticFinal13
section Z6969Source0820
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.HighQuadraticFinal13
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank140 3997, bank150 6517, bank121 32187, bank198 9780, bank212 10770, bank183 54742, bank174 148759, bank169 292467] i
  head := src1191
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 168353, 782644, 4076450],
    ![12303, 134072, 606166, 2934568],
    ![53398/9, 581092/9, 606166, 2934568],
    ![29433/8, 38954, 2821168/9, 13285064/9],
    ![16211/9, 40057/2, 205351, 4053101/4],
    ![24292/27, 891214/81, 1012364/9, 5401123/9],
    ![73478/121, 105832/11, 5256092/49, 5401123/9],
    ![73478/121, 105832/11, 106632, 4484974/9],
    ![73478/121, 944308/121, 4234612/49, 18330208/49],
    ![63754/121, 3149432/441, 543881/8, 18330208/49],
    ![63754/121, 3149432/441, 543881/8, 41965768/121],
    ![61324/121, 3149432/441, 543881/8, 41965768/121],
    ![61324/121, 755726/121, 235037/4, 53718496/225],
    ![61324/121, 755726/121, 235037/4, 53718496/225],
    ![61324/121, 9317688/1681, 100415/2, 188419504/841],
    ![671521/1681, 9317688/1681, 100415/2, 188419504/841],
    ![671521/1681, 6823552/1323, 30698344/675, 9425312/45],
    ![671521/1681, 6834338/1369, 219708/5, 544918920/2809],
    ![954471/2738, 6834338/1369, 219708/5, 544918920/2809],
    ![462882/1369, 6834338/1369, 219708/5, 544918920/2809],
    ![459151/1369, 6834338/1369, 219708/5, 544918920/2809]]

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2378 (Band.near).last Prefix6969Helper.helperBank 128595 2 15 307626 := by
  refine ⟨?_, rank154 7228, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1191⟩⟩
  · intro i; fin_cases i
    · exact free4_0
    · exact free9_0
    · exact free17_0
    · exact free24_0
    · exact free32_0
    · exact free41_0
    · exact free42_2
    · exact free48_0
    · exact free61_0
    · exact free84_0
    · exact free85_0
    · exact free74_2
    · exact free113_0
    · exact free140_0
    · exact free150_0
    · exact free121_0
    · exact free198_0
    · exact free212_0
    · exact free183_0
    · exact free174_0
    · exact free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [339550930, 339238879, 338727720, 339254986, 337514555, 338518759, 338852278, 339179408, 168294376, 168699440, 168586567, 168329140, 81353571, 84522780, 72515807, 90245608, 104272541, 104306061, 125185301, 172215713, 233974394], [1016774, 1017630, 1019032, 1017586, 1022360, 1019605, 1018690, 1017793, 2264660, 2257919, 2259797, 2264081, 4905827, 4717478, 5530921, 4406739, 3780097, 3778932, 3121242, 2207449, 1581319],
  ![124198287823080, 1607044684636, 210576954600, 4494443170], 186400734774303116⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3,3,3,3,3,3,3,3,7,7,7,7,13,13,15,12,10,10,9,6,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.HighQuadraticFinal13
end Z6969Source0820

end Merged_Z6969Pack0633

-- merged module Z6969Pack0618
section Merged_Z6969Pack0618

set_option Elab.async false

-- Source: Research6969.PackedRanks360To362
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks360To362
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment9628_2118 : P1_7_1.groupedPoleMoment 9628 2118 ≤ 238575106344005 :=
  _root_.PoleAffine6970.certified 9628 2118 238575106344005 (by decide) (by decide +kernel)

theorem moment9629_2077 : P1_7_1.groupedPoleMoment 9629 2077 ≤ 235044796335102 :=
  _root_.PoleAffine6970.certified 9629 2077 235044796335102 (by decide) (by decide +kernel)

theorem moment11575_2548 : P1_7_1.groupedPoleMoment 11575 2548 ≤ 498569901356632 :=
  _root_.PoleAffine6970.certified 11575 2548 498569901356632 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks360To362

namespace Research6969.PackedRanks.PackedRanks360To362
open Research6969.TransitionBanks
theorem rank360 (u:ℕ) : P3_7_1.BankOK (bank360 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank360 u).shape (by change 2*2118≤6900;decide) (by change 6900+2118≤9628+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496:=by decide
  change 6*P1_7_1.nodeRows (bank360 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank360 u).shape=262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank360 u).shape=9997036108906496; omega, moment9628_2118,by change 9628<K1.p;decide⟩
theorem rank361 (u:ℕ) : P3_7_1.BankOK (bank361 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank361 u).shape (by change 2*2077≤6900;decide) (by change 6900+2077≤9629+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (6900-2*2077) 2077=6*9849424459857920:=by decide
  change 6*P1_7_1.nodeRows (bank361 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank361 u).shape=262144*P1_7_1_2.sixPerNode (6900-2*2077) 2077 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank361 u).shape=9849424459857920; omega, moment9629_2077,by change 9629<K1.p;decide⟩
theorem rank362 (u:ℕ) : P3_7_1.BankOK (bank362 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank362 u).shape (by change 2*2548≤8300;decide) (by change 8300+2548≤11575+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656:=by decide
  change 6*P1_7_1.nodeRows (bank362 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank362 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank362 u).shape=17399709518790656; omega, moment11575_2548,by change 11575<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks360To362

end Merged_Z6969Pack0618

-- merged module Z6969Pack0619
section Merged_Z6969Pack0619

set_option Elab.async false

-- Source: Research6969.PackedRanks363To365
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks363To365
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment11575_2615 : P1_7_1.groupedPoleMoment 11575 2615 ≤ 508734991702659 :=
  _root_.PoleAffine6970.certified 11575 2615 508734991702659 (by decide) (by decide +kernel)

theorem moment11577_2498 : P1_7_1.groupedPoleMoment 11577 2498 ≤ 491197457313663 :=
  _root_.PoleAffine6970.certified 11577 2498 491197457313663 (by decide) (by decide +kernel)

theorem moment11577_2548 : P1_7_1.groupedPoleMoment 11577 2548 ≤ 498847383098023 :=
  _root_.PoleAffine6970.certified 11577 2548 498847383098023 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks363To365

namespace Research6969.PackedRanks.PackedRanks363To365
open Research6969.TransitionBanks
theorem rank363 (u:ℕ) : P3_7_1.BankOK (bank363 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank363 u).shape (by change 2*2615≤8300;decide) (by change 8300+2615≤11575+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615=6*17745461310914560:=by decide
  change 6*P1_7_1.nodeRows (bank363 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank363 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank363 u).shape=17745461310914560; omega, moment11575_2615,by change 11575<K1.p;decide⟩
theorem rank364 (u:ℕ) : P3_7_1.BankOK (bank364 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank364 u).shape (by change 2*2498≤8300;decide) (by change 8300+2498≤11577+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056:=by decide
  change 6*P1_7_1.nodeRows (bank364 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank364 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank364 u).shape=17139238515245056; omega, moment11577_2498,by change 11577<K1.p;decide⟩
theorem rank365 (u:ℕ) : P3_7_1.BankOK (bank365 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank365 u).shape (by change 2*2548≤8300;decide) (by change 8300+2548≤11577+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656:=by decide
  change 6*P1_7_1.nodeRows (bank365 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank365 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank365 u).shape=17399709518790656; omega, moment11577_2548,by change 11577<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks363To365

end Merged_Z6969Pack0619

-- merged module Z6969Pack0620
section Merged_Z6969Pack0620

set_option Elab.async false

-- Source: Research6969.PackedRanks366To368
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks366To368
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment11577_2615 : P1_7_1.groupedPoleMoment 11577 2615 ≤ 509018341309343 :=
  _root_.PoleAffine6970.certified 11577 2615 509018341309343 (by decide) (by decide +kernel)

theorem moment11579_2498 : P1_7_1.groupedPoleMoment 11579 2498 ≤ 491470625461013 :=
  _root_.PoleAffine6970.certified 11579 2498 491470625461013 (by decide) (by decide +kernel)

theorem moment11579_2548 : P1_7_1.groupedPoleMoment 11579 2548 ≤ 499124969898998 :=
  _root_.PoleAffine6970.certified 11579 2548 499124969898998 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks366To368

namespace Research6969.PackedRanks.PackedRanks366To368
open Research6969.TransitionBanks
theorem rank366 (u:ℕ) : P3_7_1.BankOK (bank366 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank366 u).shape (by change 2*2615≤8300;decide) (by change 8300+2615≤11577+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615=6*17745461310914560:=by decide
  change 6*P1_7_1.nodeRows (bank366 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank366 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank366 u).shape=17745461310914560; omega, moment11577_2615,by change 11577<K1.p;decide⟩
theorem rank367 (u:ℕ) : P3_7_1.BankOK (bank367 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank367 u).shape (by change 2*2498≤8300;decide) (by change 8300+2498≤11579+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056:=by decide
  change 6*P1_7_1.nodeRows (bank367 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank367 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank367 u).shape=17139238515245056; omega, moment11579_2498,by change 11579<K1.p;decide⟩
theorem rank368 (u:ℕ) : P3_7_1.BankOK (bank368 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank368 u).shape (by change 2*2548≤8300;decide) (by change 8300+2548≤11579+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656:=by decide
  change 6*P1_7_1.nodeRows (bank368 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank368 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank368 u).shape=17399709518790656; omega, moment11579_2548,by change 11579<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks366To368

end Merged_Z6969Pack0620

-- merged module Z6969Pack0621
section Merged_Z6969Pack0621

set_option Elab.async false

-- Source: Research6969.PackedRanks369To371
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks369To371
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment11579_2615 : P1_7_1.groupedPoleMoment 11579 2615 ≤ 509301798386539 :=
  _root_.PoleAffine6970.certified 11579 2615 509301798386539 (by decide) (by decide +kernel)

theorem moment11580_2548 : P1_7_1.groupedPoleMoment 11580 2548 ≤ 499263802703202 :=
  _root_.PoleAffine6970.certified 11580 2548 499263802703202 (by decide) (by decide +kernel)

theorem moment11581_2498 : P1_7_1.groupedPoleMoment 11581 2498 ≤ 491743896877039 :=
  _root_.PoleAffine6970.certified 11581 2498 491743896877039 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks369To371

namespace Research6969.PackedRanks.PackedRanks369To371
open Research6969.TransitionBanks
theorem rank369 (u:ℕ) : P3_7_1.BankOK (bank369 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank369 u).shape (by change 2*2615≤8300;decide) (by change 8300+2615≤11579+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615=6*17745461310914560:=by decide
  change 6*P1_7_1.nodeRows (bank369 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank369 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank369 u).shape=17745461310914560; omega, moment11579_2615,by change 11579<K1.p;decide⟩
theorem rank370 (u:ℕ) : P3_7_1.BankOK (bank370 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank370 u).shape (by change 2*2548≤8300;decide) (by change 8300+2548≤11580+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656:=by decide
  change 6*P1_7_1.nodeRows (bank370 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank370 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank370 u).shape=17399709518790656; omega, moment11580_2548,by change 11580<K1.p;decide⟩
theorem rank371 (u:ℕ) : P3_7_1.BankOK (bank371 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank371 u).shape (by change 2*2498≤8300;decide) (by change 8300+2498≤11581+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056:=by decide
  change 6*P1_7_1.nodeRows (bank371 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank371 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank371 u).shape=17139238515245056; omega, moment11581_2498,by change 11581<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks369To371

end Merged_Z6969Pack0621

-- merged module Z6969Pack0622
section Merged_Z6969Pack0622

set_option Elab.async false

-- Source: Research6969.PackedRanks372To374
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks372To374
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment11581_2548 : P1_7_1.groupedPoleMoment 11581 2548 ≤ 499402661779949 :=
  _root_.PoleAffine6970.certified 11581 2548 499402661779949 (by decide) (by decide +kernel)

theorem moment11582_2498 : P1_7_1.groupedPoleMoment 11582 2498 ≤ 491880571317053 :=
  _root_.PoleAffine6970.certified 11582 2498 491880571317053 (by decide) (by decide +kernel)

theorem moment11582_2548 : P1_7_1.groupedPoleMoment 11582 2548 ≤ 499541547131788 :=
  _root_.PoleAffine6970.certified 11582 2548 499541547131788 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks372To374

namespace Research6969.PackedRanks.PackedRanks372To374
open Research6969.TransitionBanks
theorem rank372 (u:ℕ) : P3_7_1.BankOK (bank372 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank372 u).shape (by change 2*2548≤8300;decide) (by change 8300+2548≤11581+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656:=by decide
  change 6*P1_7_1.nodeRows (bank372 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank372 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank372 u).shape=17399709518790656; omega, moment11581_2548,by change 11581<K1.p;decide⟩
theorem rank373 (u:ℕ) : P3_7_1.BankOK (bank373 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank373 u).shape (by change 2*2498≤8300;decide) (by change 8300+2498≤11582+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056:=by decide
  change 6*P1_7_1.nodeRows (bank373 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank373 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank373 u).shape=17139238515245056; omega, moment11582_2498,by change 11582<K1.p;decide⟩
theorem rank374 (u:ℕ) : P3_7_1.BankOK (bank374 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank374 u).shape (by change 2*2548≤8300;decide) (by change 8300+2548≤11582+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656:=by decide
  change 6*P1_7_1.nodeRows (bank374 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank374 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank374 u).shape=17399709518790656; omega, moment11582_2548,by change 11582<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks372To374

end Merged_Z6969Pack0622

-- merged module Z6969Pack0623
section Merged_Z6969Pack0623

set_option Elab.async false

-- Source: Research6969.PackedRanks375To377
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks375To377
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment13948_3070 : P1_7_1.groupedPoleMoment 13948 3070 ≤ 1050983571587703 :=
  _root_.PoleAffine6970.certified 13948 3070 1050983571587703 (by decide) (by decide +kernel)

theorem moment13948_3150 : P1_7_1.groupedPoleMoment 13948 3150 ≤ 1072221490229155 :=
  _root_.PoleAffine6970.certified 13948 3150 1072221490229155 (by decide) (by decide +kernel)

theorem moment13950_3070 : P1_7_1.groupedPoleMoment 13950 3070 ≤ 1051468979452278 :=
  _root_.PoleAffine6970.certified 13950 3070 1051468979452278 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks375To377

namespace Research6969.PackedRanks.PackedRanks375To377
open Research6969.TransitionBanks
theorem rank375 (u:ℕ) : P3_7_1.BankOK (bank375 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank375 u).shape (by change 2*3070≤10000;decide) (by change 10000+3070≤13948+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480:=by decide
  change 6*P1_7_1.nodeRows (bank375 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank375 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank375 u).shape=30428373265940480; omega, moment13948_3070,by change 13948<K1.p;decide⟩
theorem rank376 (u:ℕ) : P3_7_1.BankOK (bank376 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank376 u).shape (by change 2*3150≤10000;decide) (by change 10000+3150≤13948+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150=6*31027650042265600:=by decide
  change 6*P1_7_1.nodeRows (bank376 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank376 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank376 u).shape=31027650042265600; omega, moment13948_3150,by change 13948<K1.p;decide⟩
theorem rank377 (u:ℕ) : P3_7_1.BankOK (bank377 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank377 u).shape (by change 2*3070≤10000;decide) (by change 10000+3070≤13950+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480:=by decide
  change 6*P1_7_1.nodeRows (bank377 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank377 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank377 u).shape=30428373265940480; omega, moment13950_3070,by change 13950<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks375To377

end Merged_Z6969Pack0623

-- merged module Z6969Pack0624
section Merged_Z6969Pack0624

set_option Elab.async false

-- Source: Research6969.TransitionBankChecks20
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Research6969.TransitionBanks
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)

theorem rank360 (u : ℕ) : P3_7_1.BankOK (bank360 u) :=
  PackedRanks.PackedRanks360To362.rank360 u
theorem rank361 (u : ℕ) : P3_7_1.BankOK (bank361 u) :=
  PackedRanks.PackedRanks360To362.rank361 u
theorem rank362 (u : ℕ) : P3_7_1.BankOK (bank362 u) :=
  PackedRanks.PackedRanks360To362.rank362 u
theorem rank363 (u : ℕ) : P3_7_1.BankOK (bank363 u) :=
  PackedRanks.PackedRanks363To365.rank363 u
theorem rank364 (u : ℕ) : P3_7_1.BankOK (bank364 u) :=
  PackedRanks.PackedRanks363To365.rank364 u
theorem rank365 (u : ℕ) : P3_7_1.BankOK (bank365 u) :=
  PackedRanks.PackedRanks363To365.rank365 u
theorem rank366 (u : ℕ) : P3_7_1.BankOK (bank366 u) :=
  PackedRanks.PackedRanks366To368.rank366 u
theorem rank367 (u : ℕ) : P3_7_1.BankOK (bank367 u) :=
  PackedRanks.PackedRanks366To368.rank367 u
theorem rank368 (u : ℕ) : P3_7_1.BankOK (bank368 u) :=
  PackedRanks.PackedRanks366To368.rank368 u
theorem rank369 (u : ℕ) : P3_7_1.BankOK (bank369 u) :=
  PackedRanks.PackedRanks369To371.rank369 u
theorem rank370 (u : ℕ) : P3_7_1.BankOK (bank370 u) :=
  PackedRanks.PackedRanks369To371.rank370 u
theorem rank371 (u : ℕ) : P3_7_1.BankOK (bank371 u) :=
  PackedRanks.PackedRanks369To371.rank371 u
theorem rank372 (u : ℕ) : P3_7_1.BankOK (bank372 u) :=
  PackedRanks.PackedRanks372To374.rank372 u
theorem rank373 (u : ℕ) : P3_7_1.BankOK (bank373 u) :=
  PackedRanks.PackedRanks372To374.rank373 u
theorem rank374 (u : ℕ) : P3_7_1.BankOK (bank374 u) :=
  PackedRanks.PackedRanks372To374.rank374 u
theorem rank375 (u : ℕ) : P3_7_1.BankOK (bank375 u) :=
  PackedRanks.PackedRanks375To377.rank375 u
theorem rank376 (u : ℕ) : P3_7_1.BankOK (bank376 u) :=
  PackedRanks.PackedRanks375To377.rank376 u
theorem rank377 (u : ℕ) : P3_7_1.BankOK (bank377 u) :=
  PackedRanks.PackedRanks375To377.rank377 u
end Research6969.TransitionBanks

end Merged_Z6969Pack0624

-- merged module Z6969Pack0625
section Merged_Z6969Pack0625

set_option Elab.async false

-- Source: Research6969.PackedRanks378To380
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks378To380
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment13950_3150 : P1_7_1.groupedPoleMoment 13950 3150 ≤ 1072717072025530 :=
  _root_.PoleAffine6970.certified 13950 3150 1072717072025530 (by decide) (by decide +kernel)

theorem moment13952_3010 : P1_7_1.groupedPoleMoment 13952 3010 ≤ 1035886358306578 :=
  _root_.PoleAffine6970.certified 13952 3010 1035886358306578 (by decide) (by decide +kernel)

theorem moment13952_3070 : P1_7_1.groupedPoleMoment 13952 3070 ≤ 1051954539834997 :=
  _root_.PoleAffine6970.certified 13952 3070 1051954539834997 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks378To380

namespace Research6969.PackedRanks.PackedRanks378To380
open Research6969.TransitionBanks
theorem rank378 (u:ℕ) : P3_7_1.BankOK (bank378 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank378 u).shape (by change 2*3150≤10000;decide) (by change 10000+3150≤13950+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150=6*31027650042265600:=by decide
  change 6*P1_7_1.nodeRows (bank378 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank378 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank378 u).shape=31027650042265600; omega, moment13950_3150,by change 13950<K1.p;decide⟩
theorem rank379 (u:ℕ) : P3_7_1.BankOK (bank379 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank379 u).shape (by change 2*3010≤10000;decide) (by change 10000+3010≤13952+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440:=by decide
  change 6*P1_7_1.nodeRows (bank379 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank379 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank379 u).shape=29974681586237440; omega, moment13952_3010,by change 13952<K1.p;decide⟩
theorem rank380 (u:ℕ) : P3_7_1.BankOK (bank380 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank380 u).shape (by change 2*3070≤10000;decide) (by change 10000+3070≤13952+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480:=by decide
  change 6*P1_7_1.nodeRows (bank380 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank380 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank380 u).shape=30428373265940480; omega, moment13952_3070,by change 13952<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks378To380

end Merged_Z6969Pack0625

-- merged module Z6969Pack0626
section Merged_Z6969Pack0626

set_option Elab.async false

-- Source: Research6969.PackedRanks381To383
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks381To383
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment13952_3150 : P1_7_1.groupedPoleMoment 13952 3150 ≤ 1073212809809009 :=
  _root_.PoleAffine6970.certified 13952 3150 1073212809809009 (by decide) (by decide +kernel)

theorem moment13953_3010 : P1_7_1.groupedPoleMoment 13953 3010 ≤ 1036125345444439 :=
  _root_.PoleAffine6970.certified 13953 3010 1036125345444439 (by decide) (by decide +kernel)

theorem moment13953_3070 : P1_7_1.groupedPoleMoment 13953 3070 ≤ 1052197377228338 :=
  _root_.PoleAffine6970.certified 13953 3070 1052197377228338 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks381To383

namespace Research6969.PackedRanks.PackedRanks381To383
open Research6969.TransitionBanks
theorem rank381 (u:ℕ) : P3_7_1.BankOK (bank381 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank381 u).shape (by change 2*3150≤10000;decide) (by change 10000+3150≤13952+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150=6*31027650042265600:=by decide
  change 6*P1_7_1.nodeRows (bank381 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank381 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank381 u).shape=31027650042265600; omega, moment13952_3150,by change 13952<K1.p;decide⟩
theorem rank382 (u:ℕ) : P3_7_1.BankOK (bank382 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank382 u).shape (by change 2*3010≤10000;decide) (by change 10000+3010≤13953+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440:=by decide
  change 6*P1_7_1.nodeRows (bank382 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank382 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank382 u).shape=29974681586237440; omega, moment13953_3010,by change 13953<K1.p;decide⟩
theorem rank383 (u:ℕ) : P3_7_1.BankOK (bank383 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank383 u).shape (by change 2*3070≤10000;decide) (by change 10000+3070≤13953+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480:=by decide
  change 6*P1_7_1.nodeRows (bank383 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank383 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank383 u).shape=30428373265940480; omega, moment13953_3070,by change 13953<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks381To383

end Merged_Z6969Pack0626

-- merged module Z6969Pack0627
section Merged_Z6969Pack0627

set_option Elab.async false

-- Source: Research6969.PackedRanks384To386
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks384To386
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment13954_3010 : P1_7_1.groupedPoleMoment 13954 3010 ≤ 1036364370066239 :=
  _root_.PoleAffine6970.certified 13954 3010 1036364370066239 (by decide) (by decide +kernel)

theorem moment13954_3070 : P1_7_1.groupedPoleMoment 13954 3070 ≤ 1052440252760428 :=
  _root_.PoleAffine6970.certified 13954 3070 1052440252760428 (by decide) (by decide +kernel)

theorem moment13955_3010 : P1_7_1.groupedPoleMoment 13955 3010 ≤ 1036603432174989 :=
  _root_.PoleAffine6970.certified 13955 3010 1036603432174989 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks384To386

namespace Research6969.PackedRanks.PackedRanks384To386
open Research6969.TransitionBanks
theorem rank384 (u:ℕ) : P3_7_1.BankOK (bank384 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank384 u).shape (by change 2*3010≤10000;decide) (by change 10000+3010≤13954+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440:=by decide
  change 6*P1_7_1.nodeRows (bank384 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank384 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank384 u).shape=29974681586237440; omega, moment13954_3010,by change 13954<K1.p;decide⟩
theorem rank385 (u:ℕ) : P3_7_1.BankOK (bank385 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank385 u).shape (by change 2*3070≤10000;decide) (by change 10000+3070≤13954+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480:=by decide
  change 6*P1_7_1.nodeRows (bank385 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank385 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank385 u).shape=30428373265940480; omega, moment13954_3070,by change 13954<K1.p;decide⟩
theorem rank386 (u:ℕ) : P3_7_1.BankOK (bank386 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank386 u).shape (by change 2*3010≤10000;decide) (by change 10000+3010≤13955+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440:=by decide
  change 6*P1_7_1.nodeRows (bank386 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank386 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank386 u).shape=29974681586237440; omega, moment13955_3010,by change 13955<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks384To386

end Merged_Z6969Pack0627

-- merged module Z6969Pack0628
section Merged_Z6969Pack0628

set_option Elab.async false

-- Source: Research6969.PackedRanks387To387
section Z6969Source0749
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks387To387
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment13955_3070 : P1_7_1.groupedPoleMoment 13955 3070 ≤ 1052683166434338 :=
  _root_.PoleAffine6970.certified 13955 3070 1052683166434338 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks387To387

namespace Research6969.PackedRanks.PackedRanks387To387
open Research6969.TransitionBanks
theorem rank387 (u:ℕ) : P3_7_1.BankOK (bank387 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank387 u).shape (by change 2*3070≤10000;decide) (by change 10000+3070≤13955+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480:=by decide
  change 6*P1_7_1.nodeRows (bank387 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank387 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank387 u).shape=30428373265940480; omega, moment13955_3070,by change 13955<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks387To387
end Z6969Source0749

-- Source: Research6969.TransitionBankChecks21
section Z6969Source0750
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Research6969.TransitionBanks
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)

theorem rank378 (u : ℕ) : P3_7_1.BankOK (bank378 u) :=
  PackedRanks.PackedRanks378To380.rank378 u
theorem rank379 (u : ℕ) : P3_7_1.BankOK (bank379 u) :=
  PackedRanks.PackedRanks378To380.rank379 u
theorem rank380 (u : ℕ) : P3_7_1.BankOK (bank380 u) :=
  PackedRanks.PackedRanks378To380.rank380 u
theorem rank381 (u : ℕ) : P3_7_1.BankOK (bank381 u) :=
  PackedRanks.PackedRanks381To383.rank381 u
theorem rank382 (u : ℕ) : P3_7_1.BankOK (bank382 u) :=
  PackedRanks.PackedRanks381To383.rank382 u
theorem rank383 (u : ℕ) : P3_7_1.BankOK (bank383 u) :=
  PackedRanks.PackedRanks381To383.rank383 u
theorem rank384 (u : ℕ) : P3_7_1.BankOK (bank384 u) :=
  PackedRanks.PackedRanks384To386.rank384 u
theorem rank385 (u : ℕ) : P3_7_1.BankOK (bank385 u) :=
  PackedRanks.PackedRanks384To386.rank385 u
theorem rank386 (u : ℕ) : P3_7_1.BankOK (bank386 u) :=
  PackedRanks.PackedRanks384To386.rank386 u
theorem rank387 (u : ℕ) : P3_7_1.BankOK (bank387 u) :=
  PackedRanks.PackedRanks387To387.rank387 u
end Research6969.TransitionBanks
end Z6969Source0750

-- Source: Research6969.PhysicalChecks047
section Z6969Source0751
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src416 : Request := ⟨⟨⟨1750,2442,537,45124⟩,163381988556800,989573241440⟩,2,2,1,307109,20⟩
theorem cover416 : PhysicalWindow.Cover (PhysicalWindow.Triangular src416) 2475 2378 [2380, 2389, 2414, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src417 : Request := ⟨⟨⟨1750,2442,527,50764⟩,161065121873920,975196209190⟩,3,2,1,307109,20⟩
theorem cover417 : PhysicalWindow.Cover (PhysicalWindow.Triangular src417) 2475 2378 [2380, 2388, 2411, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src418 : Request := ⟨⟨⟨2100,2930,632,64247⟩,278060332482560,2019119590628⟩,6,2,1,307109,20⟩
theorem cover418 : PhysicalWindow.Cover (PhysicalWindow.Triangular src418) 2475 2378 [2381, 2393, 2427, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src419 : Request := ⟨⟨⟨2600,3628,783,81311⟩,527755772952576,4745819470168⟩,10,2,1,307109,20⟩
theorem cover419 : PhysicalWindow.Cover (PhysicalWindow.Triangular src419) 2475 2378 [2382, 2396, 2436, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src420 : Request := ⟨⟨⟨3950,5512,1189,115771⟩,1848744952463360,25255771038451⟩,20,2,1,307109,20⟩
theorem cover420 : PhysicalWindow.Cover (PhysicalWindow.Triangular src420) 2475 2378 [2380, 2388, 2411, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src421 : Request := ⟨⟨⟨4800,6698,1445,475797⟩,3317023033262080,55058665830093⟩,40,2,1,307109,20⟩
theorem cover421 : PhysicalWindow.Cover (PhysicalWindow.Triangular src421) 2475 2378 [2381, 2392, 2422, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src422 : Request := ⟨⟨⟨6900,9629,2077,185441⟩,9849424459857920,235044796335102⟩,40,2,1,307109,20⟩
theorem cover422 : PhysicalWindow.Cover (PhysicalWindow.Triangular src422) 2475 2378 [2380, 2388, 2410, 2471, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src423 : Request := ⟨⟨⟨6900,9628,2077,1085143⟩,9849424459857920,234966243278304⟩,65,2,1,307109,20⟩
theorem cover423 : PhysicalWindow.Cover (PhysicalWindow.Triangular src423) 2475 2378 [2380, 2388, 2410, 2471, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src424 : Request := ⟨⟨⟨10000,13955,3010,297039⟩,29974681586237440,1036603432174989⟩,65,2,1,307109,20⟩
theorem cover424 : PhysicalWindow.Cover (PhysicalWindow.Triangular src424) 2475 2378 [2384, 2403, 2455, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src433 : Request := ⟨⟨⟨1450,2023,436,45124⟩,91566841790464,459151377566⟩,0,2,1,307225,19⟩
theorem cover433 : PhysicalWindow.Cover (PhysicalWindow.Triangular src433) 2475 2378 [2381, 2393, 2428, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src434 : Request := ⟨⟨⟨1750,2442,527,50764⟩,161065121873920,975196209190⟩,1,2,1,307225,19⟩
theorem cover434 : PhysicalWindow.Cover (PhysicalWindow.Triangular src434) 2475 2378 [2387, 2416, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src435 : Request := ⟨⟨⟨2100,2930,632,57109⟩,278060332482560,2019119590628⟩,3,2,1,307225,19⟩
theorem cover435 : PhysicalWindow.Cover (PhysicalWindow.Triangular src435) 2475 2378 [2383, 2400, 2449, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src436 : Request := ⟨⟨⟨2100,2930,632,64247⟩,278060332482560,2019119590628⟩,4,2,1,307225,19⟩
theorem cover436 : PhysicalWindow.Cover (PhysicalWindow.Triangular src436) 2475 2378 [2386, 2411, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src437 : Request := ⟨⟨⟨2600,3628,783,81311⟩,527755772952576,4745819470168⟩,8,2,1,307225,19⟩
theorem cover437 : PhysicalWindow.Cover (PhysicalWindow.Triangular src437) 2475 2378 [2384, 2404, 2460, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src438 : Request := ⟨⟨⟨3200,4465,963,102908⟩,983050615259136,10877088344236⟩,13,2,1,307225,19⟩
theorem cover438 : PhysicalWindow.Cover (PhysicalWindow.Triangular src438) 2475 2378 [2382, 2396, 2435, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src439 : Request := ⟨⟨⟨5700,7954,1716,185441⟩,5553838907981824,109473260530676⟩,32,2,1,307225,19⟩
theorem cover439 : PhysicalWindow.Cover (PhysicalWindow.Triangular src439) 2475 2378 [2381, 2392, 2423, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source0751

-- Source: Research6969.PhysicalChecks048
section Z6969Source0752
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src440 : Request := ⟨⟨⟨6900,9628,2077,1220785⟩,9849424459857920,234966243278304⟩,65,2,1,307225,19⟩
theorem cover440 : PhysicalWindow.Cover (PhysicalWindow.Triangular src440) 2475 2378 [2379, 2385, 2401, 2445, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src441 : Request := ⟨⟨⟨8300,11582,2498,422931⟩,17139238515245056,491880571317053⟩,65,2,1,307225,19⟩
theorem cover441 : PhysicalWindow.Cover (PhysicalWindow.Triangular src441) 2475 2378 [2380, 2388, 2410, 2471, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src442 : Request := ⟨⟨⟨10000,13955,3010,334168⟩,29974681586237440,1036603432174989⟩,65,2,1,307225,19⟩
theorem cover442 : PhysicalWindow.Cover (PhysicalWindow.Triangular src442) 2475 2378 [2381, 2392, 2423, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src443 : Request := ⟨⟨⟨1450,2023,436,50764⟩,91566841790464,459151377566⟩,0,2,1,307334,18⟩
theorem cover443 : PhysicalWindow.Cover (PhysicalWindow.Triangular src443) 2475 2378 [2380, 2389, 2415, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src444 : Request := ⟨⟨⟨1750,2442,527,57109⟩,161065121873920,975196209190⟩,1,2,1,307334,18⟩
theorem cover444 : PhysicalWindow.Cover (PhysicalWindow.Triangular src444) 2475 2378 [2386, 2412, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src445 : Request := ⟨⟨⟨1750,2442,527,64247⟩,161065121873920,975196209190⟩,2,2,1,307334,18⟩
theorem cover445 : PhysicalWindow.Cover (PhysicalWindow.Triangular src445) 2475 2378 [2386, 2411, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src446 : Request := ⟨⟨⟨2100,2930,632,64247⟩,278060332482560,2019119590628⟩,3,2,1,307334,18⟩
theorem cover446 : PhysicalWindow.Cover (PhysicalWindow.Triangular src446) 2475 2378 [2382, 2396, 2436, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src447 : Request := ⟨⟨⟨1750,2442,527,81311⟩,161065121873920,975196209190⟩,4,2,1,307334,18⟩
theorem cover447 : PhysicalWindow.Cover (PhysicalWindow.Triangular src447) 2475 2378 [2382, 2396, 2436, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src448 : Request := ⟨⟨⟨2100,2930,632,72277⟩,278060332482560,2019119590628⟩,4,2,1,307334,18⟩
theorem cover448 : PhysicalWindow.Cover (PhysicalWindow.Triangular src448) 2475 2378 [2384, 2404, 2461, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src449 : Request := ⟨⟨⟨2600,3628,783,91474⟩,527755772952576,4745819470168⟩,8,2,1,307334,18⟩
theorem cover449 : PhysicalWindow.Cover (PhysicalWindow.Triangular src449) 2475 2378 [2383, 2400, 2447, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src450 : Request := ⟨⟨⟨3200,4465,963,102908⟩,983050615259136,10877088344236⟩,10,2,1,307334,18⟩
theorem cover450 : PhysicalWindow.Cover (PhysicalWindow.Triangular src450) 2475 2378 [2387, 2415, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src451 : Request := ⟨⟨⟨3200,4465,963,115771⟩,983050615259136,10877088344236⟩,13,2,1,307334,18⟩
theorem cover451 : PhysicalWindow.Cover (PhysicalWindow.Triangular src451) 2475 2378 [2381, 2392, 2423, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src452 : Request := ⟨⟨⟨4800,6698,1445,264035⟩,3317023033262080,55058665830093⟩,32,2,1,307334,18⟩
theorem cover452 : PhysicalWindow.Cover (PhysicalWindow.Triangular src452) 2475 2378 [2381, 2392, 2422, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src453 : Request := ⟨⟨⟨5700,7954,1716,208621⟩,5553838907981824,109473260530676⟩,32,2,1,307334,18⟩
theorem cover453 : PhysicalWindow.Cover (PhysicalWindow.Triangular src453) 2475 2378 [2380, 2388, 2410, 2471, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src454 : Request := ⟨⟨⟨1750,2442,527,57109⟩,161065121873920,975196209190⟩,0,2,1,307438,17⟩
theorem cover454 : PhysicalWindow.Cover (PhysicalWindow.Triangular src454) 2475 2378 [2384, 2404, 2462, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src455 : Request := ⟨⟨⟨1750,2442,527,64247⟩,161065121873920,975196209190⟩,1,2,1,307438,17⟩
theorem cover455 : PhysicalWindow.Cover (PhysicalWindow.Triangular src455) 2475 2378 [2385, 2408, 2474, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source0752

-- Source: Research6969.PrefixRescueDataQuadraticSingletons0
section Z6969Source0753
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.QuadraticSingletons0
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,19⟩
  bank i := ![bank236 45124, bank245 50764, bank252 57109, bank252 64247, bank270 81311, bank303 102908, bank347 185441, bank373 422931, bank386 334168, bank359 1220785, bank386 334168] i
  reserve i := ![0, 1, 3, 4, 8, 13, 32, 65, 65, 65, 65] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307225
  seedFloor := 19

theorem sources : plan.Sources 2378 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 45124
    · exact rank245 50764
    · exact rank252 57109
    · exact rank252 64247
    · exact rank270 81311
    · exact rank303 102908
    · exact rank347 185441
    · exact rank373 422931
    · exact rank386 334168
    · exact rank359 1220785
    · exact rank386 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover433⟩
    · exact ⟨_, cover434⟩
    · exact ⟨_, cover435⟩
    · exact ⟨_, cover436⟩
    · exact ⟨_, cover437⟩
    · exact ⟨_, cover438⟩
    · exact ⟨_, cover439⟩
    · exact ⟨_, cover441⟩
    · exact ⟨_, cover442⟩
    · exact ⟨_, cover440⟩
    · exact ⟨_, cover442⟩

def price : EarlyPrice := ⟨2, 19, 10, 85/100, 80/100, ![9029616824310, 531103070366, 22263663660, 1171793000], 11526369890930338⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.QuadraticSingletons0
end Z6969Source0753

-- Source: Research6969.PrefixNearSavedQuadraticSingletons0
section Z6969Source0754
set_option autoImplicit true
namespace Lower6960.Prefix6969Early.NearSavedQuadraticSingletons0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4851,177,5929,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.Prefix6969MainCases.QuadraticSingletons0.plan Lower6960.Prefix6969RescueData.QuadraticSingletons0.plan Lower6960.Prefix6969RescueData.QuadraticSingletons0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 19 19 307225 :=
  ⟨Lower6960.Prefix6969MainCases.QuadraticSingletons0.plan, Lower6960.Prefix6969MainCases.QuadraticSingletons0.price, Lower6960.Prefix6969MainCases.QuadraticSingletons0.valid, Lower6960.Prefix6969MainCases.QuadraticSingletons0.priced, Lower6960.Prefix6969MainCases.QuadraticSingletons0.sources,
   Lower6960.Prefix6969RescueData.QuadraticSingletons0.plan, Lower6960.Prefix6969RescueData.QuadraticSingletons0.price, Lower6960.Prefix6969RescueData.QuadraticSingletons0.sources, Lower6960.Prefix6969RescueData.QuadraticSingletons0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 232312323158055107 := by
  rw [NearCase.fee.eq_1 data, Lower6960.Prefix6969Early.extra_eq data.exit Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel

end Lower6960.Prefix6969Early.NearSavedQuadraticSingletons0
end Z6969Source0754

-- Source: Research6969.PhysicalChecks100
section Z6969Source0755
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src1424 : Request := ⟨⟨⟨556,772,170,5081⟩,5255817068544,9968090926⟩,10,4,2,514382,40⟩
theorem cover1424 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1424) 2475 2378 [2382, 2398, 2449, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1425 : Request := ⟨⟨⟨556,772,170,5022⟩,5255817068544,9968090926⟩,10,4,2,514382,41⟩
theorem cover1425 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1425) 2475 2378 [2382, 2398, 2449, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1426 : Request := ⟨⟨⟨556,772,170,4965⟩,5255817068544,9968090926⟩,10,4,2,514382,42⟩
theorem cover1426 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1426) 2475 2378 [2382, 2398, 2449, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1427 : Request := ⟨⟨⟨400,558,123,12355⟩,1971918995456,2734096379⟩,0,5,1,642979,1⟩
theorem cover1427 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1427) 2475 2378 [2392, 2443, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1428 : Request := ⟨⟨⟨470,655,141,13899⟩,3134317133824,5085275599⟩,1,5,1,642979,1⟩
theorem cover1428 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1428) 2475 2378 [2395, 2454, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1429 : Request := ⟨⟨⟨470,655,141,15636⟩,3134317133824,5085275599⟩,2,5,1,642979,1⟩
theorem cover1429 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1429) 2475 2378 [2393, 2446, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1430 : Request := ⟨⟨⟨560,781,169,17590⟩,5316921262080,10299257375⟩,4,5,1,642979,1⟩
theorem cover1430 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1430) 2475 2378 [2392, 2440, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1431 : Request := ⟨⟨⟨690,962,212,22261⟩,10065769922560,23997864317⟩,8,5,1,642979,1⟩
theorem cover1431 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1431) 2475 2378 [2393, 2443, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1432 : Request := ⟨⟨⟨1000,1395,301,28173⟩,30103476895744,104105680031⟩,13,5,1,642979,1⟩
theorem cover1432 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1432) 2475 2378 [2393, 2441, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1433 : Request := ⟨⟨⟨1450,2022,445,40111⟩,92998964346880,465769321795⟩,25,5,1,642979,1⟩
theorem cover1433 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1433) 2475 2378 [2383, 2400, 2449, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1434 : Request := ⟨⟨⟨1450,2022,436,57109⟩,91566841790464,458421718666⟩,32,5,1,642979,1⟩
theorem cover1434 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1434) 2475 2378 [2385, 2409, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1435 : Request := ⟨⟨⟨2100,2929,645,57109⟩,282396798484480,2049139102608⟩,40,5,1,642979,1⟩
theorem cover1435 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1435) 2475 2378 [2385, 2407, 2469, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1438 : Request := ⟨⟨⟨8300,11577,2498,234698⟩,17139238515245056,491197457313663⟩,190,5,1,642979,1⟩
theorem cover1438 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1438) 2475 2378 [2380, 2389, 2414, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1439 : Request := ⟨⟨⟨400,558,120,12355⟩,1935519252480,2682384904⟩,0,5,1,642979,2⟩
theorem cover1439 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1439) 2475 2378 [2384, 2408, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1440 : Request := ⟨⟨⟨400,558,123,13899⟩,1971918995456,2734096379⟩,1,5,1,642979,2⟩
theorem cover1440 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1440) 2475 2378 [2389, 2430, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1441 : Request := ⟨⟨⟨560,781,169,13899⟩,5316921262080,10299257375⟩,2,5,1,642979,2⟩
theorem cover1441 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1441) 2475 2378 [2383, 2402, 2462, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source0755

-- Source: Research6969.PrefixMainDataRepricedHelperCases0
section Z6969Source0756
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.RepricedHelperCases0
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 20, 21, 30, 41, 41, 65, 76, 76, 76] i
  bank i := ![bank6 1414, bank13 1553, bank18 1703, bank24 1838, bank31 1925, bank37 2039, bank44 2409, bank54 2755, bank66 3528, bank91 4262, bank116 3644, bank168 4492, bank130 22726, bank166 6058, bank199 9241, bank181 61748, bank214 10456, bank170 227095] i
  head := src1426
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15985, 158302, 729995, 3200236],
    ![25417/2, 447715/4, 521808, 2411809],
    ![54680/9, 488110/9, 521808, 8455395/4],
    ![29433/8, 525955/16, 2382146/9, 3041890/3],
    ![64334/25, 112121/5, 204050, 3705625/4],
    ![17323/9, 599845/36, 2701163/16, 10123635/16],
    ![18775/16, 682605/64, 3086103/25, 2392137/5],
    ![89110/121, 791075/121, 3586570/49, 303601],
    ![89110/121, 791075/121, 3586570/49, 303601],
    ![258784/441, 2418002/441, 892889/16, 42321660/169],
    ![258784/441, 626361/121, 2707414/49, 9046230/49],
    ![258784/441, 626361/121, 2707414/49, 20178064/121],
    ![33463/82, 626361/121, 2707414/49, 20178064/121],
    ![33463/82, 7793540/1681, 4369073/98, 36699364/225],
    ![33463/82, 5674090/1323, 21050998/529, 275289390/1849],
    ![474397/1369, 5674090/1323, 21050998/529, 275289390/1849],
    ![474397/1369, 5682530/1369, 102276559/2601, 18169914/125],
    ![920087/2738, 5682530/1369, 102276559/2601, 18169914/125]]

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 8, 8, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 23, 3, 0, 0, 0, 0, 3, 26, 27, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2378 (Band.near).last Prefix6969Helper.helperBank 128595 3 41 385787 := by
  refine ⟨?_, rank154 4965, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1426⟩⟩
  · intro i; fin_cases i
    · exact free6_0
    · exact free13_0
    · exact free18_0
    · exact free24_0
    · exact free31_0
    · exact free37_0
    · exact free44_0
    · exact free54_0
    · exact free66_0
    · exact free91_0
    · exact free116_1
    · exact free168_0
    · exact free130_0
    · exact free166_0
    · exact free199_0
    · exact free181_0
    · exact free214_0
    · exact free170_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [298762479, 298625235, 297473215, 297733845, 298237450, 297990051, 297138544, 149124934, 149346789, 149369215, 99363361, 65001395, 66834179, 76861113, 90626280, 89326314, 142979734, 227399835], [1197686, 1198389, 1204287, 1202953, 1200374, 1201641, 1206001, 2583651, 2579959, 2579586, 3984952, 6189491, 6016614, 5207154, 4387526, 4453136, 2706940, 1635420],
  ![120708380414700, 1614147307980, 204659851500, 5306725440], 159982645576820281⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4,4,4,4,4,4,4,7,7,7,11,17,16,14,12,12,8,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.RepricedHelperCases0
end Z6969Source0756

-- Source: Research6969.PhysicalChecks085
section Z6969Source0757
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src1109 : Request := ⟨⟨⟨10000,13948,3150,102908⟩,31027650042265600,1072221490229155⟩,245,3,1,385787,39⟩
theorem cover1109 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1109) 2475 2378 [2387, 2414, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1110 : Request := ⟨⟨⟨400,558,123,4282⟩,1971918995456,2734096379⟩,0,3,1,385787,40⟩
theorem cover1110 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1110) 2475 2378 [2401, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1111 : Request := ⟨⟨⟨470,655,148,4282⟩,3250957582336,5279398867⟩,1,3,1,385787,40⟩
theorem cover1111 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1111) 2475 2378 [2389, 2428, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1112 : Request := ⟨⟨⟨470,655,148,4817⟩,3250957582336,5279398867⟩,2,3,1,385787,40⟩
theorem cover1112 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1112) 2475 2378 [2389, 2428, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1113 : Request := ⟨⟨⟨560,781,169,5419⟩,5316921262080,10299257375⟩,3,3,1,385787,40⟩
theorem cover1113 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1113) 2475 2378 [2390, 2431, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1114 : Request := ⟨⟨⟨560,781,176,5419⟩,5482316038144,10627925923⟩,4,3,1,385787,40⟩
theorem cover1114 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1114) 2475 2378 [2382, 2398, 2448, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1115 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,8,3,1,385787,40⟩
theorem cover1115 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1115) 2475 2378 [2397, 2459, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1116 : Request := ⟨⟨⟨825,1151,253,10983⟩,17161575202816,49010625289⟩,13,3,1,385787,40⟩
theorem cover1116 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1116) 2475 2378 [2385, 2409, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1117 : Request := ⟨⟨⟨1200,1674,368,12355⟩,52718727069696,218807905514⟩,20,3,1,385787,40⟩
theorem cover1117 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1117) 2475 2378 [2398, 2460, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1118 : Request := ⟨⟨⟨1750,2441,551,22261⟩,166595992223744,1008217465165⟩,40,3,1,385787,40⟩
theorem cover1118 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1118) 2475 2378 [2380, 2388, 2411, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1121 : Request := ⟨⟨⟨5700,7950,1750,64247⟩,5637370734182400,110980791054694⟩,145,3,1,385787,40⟩
theorem cover1121 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1121) 2475 2378 [2385, 2407, 2468, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1122 : Request := ⟨⟨⟨6900,9623,2174,91474⟩,10196763128627200,243058712908678⟩,190,3,1,385787,40⟩
theorem cover1122 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1122) 2475 2378 [2379, 2384, 2398, 2437, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1123 : Request := ⟨⟨⟨400,558,126,3807⟩,2007957766144,2785382344⟩,0,3,1,385787,41⟩
theorem cover1123 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1123) 2475 2378 [2387, 2421, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1124 : Request := ⟨⟨⟨470,655,144,4282⟩,3184589537280,5168862572⟩,1,3,1,385787,41⟩
theorem cover1124 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1124) 2475 2378 [2399, 2471, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1125 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,2,3,1,385787,41⟩
theorem cover1125 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1125) 2475 2378 [2401, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1126 : Request := ⟨⟨⟨470,655,144,5419⟩,3184589537280,5168862572⟩,3,3,1,385787,41⟩
theorem cover1126 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1126) 2475 2378 [2387, 2419, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source0757

-- Source: Research6969.PhysicalChecks086
section Z6969Source0758
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src1127 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,4,3,1,385787,41⟩
theorem cover1127 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1127) 2475 2378 [2393, 2444, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1128 : Request := ⟨⟨⟨560,781,176,6858⟩,5482316038144,10627925923⟩,6,3,1,385787,41⟩
theorem cover1128 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1128) 2475 2378 [2384, 2406, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1129 : Request := ⟨⟨⟨690,962,217,8679⟩,10244384358400,24434817260⟩,10,3,1,385787,41⟩
theorem cover1129 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1129) 2475 2378 [2382, 2398, 2447, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1130 : Request := ⟨⟨⟨1000,1395,307,9763⟩,30557599170560,105715278267⟩,16,3,1,385787,41⟩
theorem cover1130 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1130) 2475 2378 [2381, 2393, 2429, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1131 : Request := ⟨⟨⟨1450,2022,457,17590⟩,94890063298560,475487789910⟩,32,3,1,385787,41⟩
theorem cover1131 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1131) 2475 2378 [2385, 2408, 2474, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1134 : Request := ⟨⟨⟨2600,3626,798,31694⟩,535425056505856,4807957255301⟩,65,3,1,385787,41⟩
theorem cover1134 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1134) 2475 2378 [2383, 2400, 2448, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1135 : Request := ⟨⟨⟨6900,9623,2174,81311⟩,10196763128627200,243058712908678⟩,190,3,1,385787,41⟩
theorem cover1135 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1135) 2475 2378 [2385, 2407, 2468, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1164 : Request := ⟨⟨⟨556,772,170,4563⟩,5255817068544,9968090926⟩,10,3,2,421414,52⟩
theorem cover1164 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1164) 2475 2378 [2382, 2398, 2448, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1165 : Request := ⟨⟨⟨556,772,170,5104⟩,5255817068544,9968090926⟩,10,3,2,424552,42⟩
theorem cover1165 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1165) 2475 2378 [2382, 2398, 2448, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1166 : Request := ⟨⟨⟨556,772,170,5157⟩,5255817068544,9968090926⟩,10,3,2,432151,41⟩
theorem cover1166 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1166) 2475 2378 [2382, 2398, 2448, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1167 : Request := ⟨⟨⟨556,772,170,5222⟩,5255817068544,9968090926⟩,10,3,2,432385,40⟩
theorem cover1167 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1167) 2475 2378 [2382, 2398, 2448, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1168 : Request := ⟨⟨⟨556,772,170,5289⟩,5255817068544,9968090926⟩,10,3,2,432613,39⟩
theorem cover1168 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1168) 2475 2378 [2382, 2398, 2448, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1169 : Request := ⟨⟨⟨556,772,170,5358⟩,5255817068544,9968090926⟩,10,3,2,432835,38⟩
theorem cover1169 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1169) 2475 2378 [2382, 2398, 2448, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1170 : Request := ⟨⟨⟨556,772,170,5428⟩,5255817068544,9968090926⟩,10,3,2,433052,37⟩
theorem cover1170 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1170) 2475 2378 [2382, 2398, 2448, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1171 : Request := ⟨⟨⟨556,772,170,5500⟩,5255817068544,9968090926⟩,10,3,2,433262,36⟩
theorem cover1171 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1171) 2475 2378 [2382, 2398, 2448, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src1172 : Request := ⟨⟨⟨556,772,170,5573⟩,5255817068544,9968090926⟩,10,3,2,433466,35⟩
theorem cover1172 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1172) 2475 2378 [2382, 2398, 2448, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source0758

-- Source: Research6969.PrefixRescueDataRepricedHelperCases0
section Z6969Source0759
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.RepricedHelperCases0
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,56⟩
  bank i := ![bank135 3807, bank142 4282, bank142 4817, bank142 5419, bank156 5419, bank157 6858, bank194 8679, bank222 9763, bank234 17590, bank264 31694, bank352 81311] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 16, 32, 65, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385787
  seedFloor := 41

theorem sources : plan.Sources 2378 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank135 3807
    · exact rank142 4282
    · exact rank142 4817
    · exact rank142 5419
    · exact rank156 5419
    · exact rank157 6858
    · exact rank194 8679
    · exact rank222 9763
    · exact rank234 17590
    · exact rank264 31694
    · exact rank352 81311
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1123⟩
    · exact ⟨_, cover1124⟩
    · exact ⟨_, cover1125⟩
    · exact ⟨_, cover1126⟩
    · exact ⟨_, cover1127⟩
    · exact ⟨_, cover1128⟩
    · exact ⟨_, cover1129⟩
    · exact ⟨_, cover1130⟩
    · exact ⟨_, cover1131⟩
    · exact ⟨_, cover1134⟩
    · exact ⟨_, cover1135⟩

def price : EarlyPrice := ⟨3, 56, 10, 60/100, 60/100, ![1772612161778, 225699340125, 47394065252, 1692661182], 1219453123747808⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.RepricedHelperCases0
end Z6969Source0759

-- Source: Research6969.PrefixNearSavedRepricedHelperCases0
section Z6969Source0760
set_option autoImplicit true
namespace Lower6960.Prefix6969Early.NearSavedRepricedHelperCases0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4150,73,1063,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.Prefix6969MainCases.RepricedHelperCases0.plan Lower6960.Prefix6969RescueData.RepricedHelperCases0.plan Lower6960.Prefix6969RescueData.RepricedHelperCases0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 41 56 385787 :=
  ⟨Lower6960.Prefix6969MainCases.RepricedHelperCases0.plan, Lower6960.Prefix6969MainCases.RepricedHelperCases0.price, Lower6960.Prefix6969MainCases.RepricedHelperCases0.valid, Lower6960.Prefix6969MainCases.RepricedHelperCases0.priced, Lower6960.Prefix6969MainCases.RepricedHelperCases0.sources,
   Lower6960.Prefix6969RescueData.RepricedHelperCases0.plan, Lower6960.Prefix6969RescueData.RepricedHelperCases0.price, Lower6960.Prefix6969RescueData.RepricedHelperCases0.sources, Lower6960.Prefix6969RescueData.RepricedHelperCases0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 231734541126854140 := by
  rw [NearCase.fee.eq_1 data, Lower6960.Prefix6969Early.extra_eq data.exit Lower6960.Prefix6969Main.Band.near data.rp (by decide)]
  decide +kernel

end Lower6960.Prefix6969Early.NearSavedRepricedHelperCases0
end Z6969Source0760

end Merged_Z6969Pack0628

-- merged module Z6969Pack0634
section Merged_Z6969Pack0634

set_option Elab.async false

-- Source: Research6969.PrefixNormalDataSeed15
section Z6969Source0821
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed15
open Lower6960
open Prefix6969Rescue
open TransitionPacket
open PhysicalCatalogue TransitionBanks

def plan : Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,15⟩
  bank i := ![bank236 72277, bank244 81311, bank252 91474, bank245 102908, bank251 102908, bank245 115771, bank270 130242, bank302 146522, bank303 164837, bank332 208621, bank347 297039] i
  reserve i := ![0, 1, 3, 3, 4, 4, 8, 10, 13, 20, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307626
  seedFloor := 15

theorem sources : plan.Sources 2378 2475 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 72277
    · exact rank244 81311
    · exact rank252 91474
    · exact rank245 102908
    · exact rank251 102908
    · exact rank245 115771
    · exact rank270 130242
    · exact rank302 146522
    · exact rank303 164837
    · exact rank332 208621
    · exact rank347 297039
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover476⟩
    · exact ⟨_, cover477⟩
    · exact ⟨_, cover479⟩
    · exact ⟨_, cover478⟩
    · exact ⟨_, cover481⟩
    · exact ⟨_, cover480⟩
    · exact ⟨_, cover482⟩
    · exact ⟨_, cover483⟩
    · exact ⟨_, cover484⟩
    · exact ⟨_, cover485⟩
    · exact ⟨_, cover486⟩

def price : NormalPrice := ⟨15, 90/100, 80/100, ![3099668184720, 225824802464, 10020403536, 668038800], 13123052588365087⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.Prefix6969MainCases.HighQuadraticFinal13 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.Prefix6969MainCases.HighQuadraticFinal13.plan Lower6960.Prefix6969MainCases.HighQuadraticFinal13.price
    plan price SmallCertificates.primary15 SmallCertificates.rescue15 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 293
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 15))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 15 ≤ seedDegree G)
    (floor : 307626 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (TransitionPacket.Pair F Crt G SmallCertificates.primary15 SmallCertificates.rescue15) :=
  TransitionPacket.of_normal F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal13.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal13.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal13.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 15))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 15 ≤ seedDegree G)
    (floor : 307626 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : TransitionPacket.Pair F Crt G SmallCertificates.primary15 SmallCertificates.rescue15,
      P.mainGrade=335 ∧ P.rescueGrade=293 :=
  TransitionPacket.of_normal_with_grades F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal13.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal13.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal13.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.NormalPrefixData.Seed15
end Z6969Source0821

-- Source: Research6969.PrefixMainDataHighQuadraticFinal14
section Z6969Source0822
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.HighQuadraticFinal14
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank84 5564, bank85 2903, bank74 6544, bank113 3716, bank140 3997, bank150 6517, bank121 32187, bank198 9780, bank212 10770, bank183 54742, bank174 148759, bank169 292467] i
  head := src1190
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 168062, 781092, 4061609],
    ![12303, 133199, 1204475/2, 2895186],
    ![53398/9, 577309/9, 1204475/2, 2895186],
    ![29433/8, 619093/16, 2802350/9, 4368926/3],
    ![16211/9, 716467/36, 3264761/16, 15994833/16],
    ![24292/27, 886073/81, 4026079/36, 7104853/12],
    ![73478/121, 1158914/121, 5232715/49, 7104853/12],
    ![73478/121, 1158914/121, 1906475/18, 2949857/6],
    ![73478/121, 937421/121, 4204057/49, 18084216/49],
    ![63754/121, 3132554/441, 543881/8, 18084216/49],
    ![63754/121, 3132554/441, 543881/8, 41402586/121],
    ![61324/121, 3132554/441, 543881/8, 41402586/121],
    ![61324/121, 750197/121, 235037/4, 17665864/75],
    ![61324/121, 750197/121, 235037/4, 17665864/75],
    ![61324/121, 9252116/1681, 100415/2, 185890908/841],
    ![671521/1681, 9252116/1681, 100415/2, 185890908/841],
    ![671521/1681, 752956/147, 10163006/225, 3099608/15],
    ![671521/1681, 27142479/5476, 219708/5, 537606090/2809],
    ![954471/2738, 27142479/5476, 219708/5, 537606090/2809],
    ![462882/1369, 27142479/5476, 219708/5, 537606090/2809],
    ![459151/1369, 27142479/5476, 219708/5, 537606090/2809]]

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 3, 3, 0, 0, 4, 4, 0, 1, 7, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2378 (Band.near).last Prefix6969Helper.helperBank 128595 2 16 307536 := by
  refine ⟨?_, rank154 7131, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1190⟩⟩
  · intro i; fin_cases i
    · exact free4_0
    · exact free9_0
    · exact free17_0
    · exact free24_0
    · exact free32_0
    · exact free41_0
    · exact free42_2
    · exact free48_0
    · exact free61_0
    · exact free84_0
    · exact free85_0
    · exact free74_2
    · exact free113_0
    · exact free140_0
    · exact free150_0
    · exact free121_0
    · exact free198_0
    · exact free212_0
    · exact free183_0
    · exact free174_0
    · exact free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [337700752, 337181060, 336004369, 336741499, 336916566, 336411906, 336906862, 335970315, 166673743, 166697715, 167188636, 167139984, 70496896, 83794317, 72423544, 88183894, 102348147, 102432460, 125035338, 172065750, 233857527], [1021849, 1023274, 1026502, 1024480, 1024000, 1025384, 1024026, 1026595, 2291628, 2291229, 2283060, 2283869, 5691517, 4760772, 5538261, 4510794, 3858870, 3855308, 3125438, 2209259, 1582280],
  ![124136252482140, 1607171011428, 210471774300, 4597049220], 185308359007099401⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3,3,3,3,3,3,3,3,7,7,7,7,15,13,15,12,11,11,9,6,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.HighQuadraticFinal14
end Z6969Source0822

-- Source: Research6969.PhysicalChecks049
section Z6969Source0823
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src456 : Request := ⟨⟨⟨1750,2442,527,72277⟩,161065121873920,975196209190⟩,2,2,1,307438,17⟩
theorem cover456 : PhysicalWindow.Cover (PhysicalWindow.Triangular src456) 2475 2378 [2385, 2408, 2474, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src457 : Request := ⟨⟨⟨1750,2442,527,81311⟩,161065121873920,975196209190⟩,3,2,1,307438,17⟩
theorem cover457 : PhysicalWindow.Cover (PhysicalWindow.Triangular src457) 2475 2378 [2384, 2404, 2461, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src458 : Request := ⟨⟨⟨1750,2442,527,91474⟩,161065121873920,975196209190⟩,4,2,1,307438,17⟩
theorem cover458 : PhysicalWindow.Cover (PhysicalWindow.Triangular src458) 2475 2378 [2381, 2393, 2427, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src459 : Request := ⟨⟨⟨2100,2930,632,102908⟩,278060332482560,2019119590628⟩,6,2,1,307438,17⟩
theorem cover459 : PhysicalWindow.Cover (PhysicalWindow.Triangular src459) 2475 2378 [2385, 2407, 2470, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src460 : Request := ⟨⟨⟨2600,3628,783,102908⟩,527755772952576,4745819470168⟩,8,2,1,307438,17⟩
theorem cover460 : PhysicalWindow.Cover (PhysicalWindow.Triangular src460) 2475 2378 [2382, 2396, 2436, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src461 : Request := ⟨⟨⟨3200,4465,963,115771⟩,983050615259136,10877088344236⟩,10,2,1,307438,17⟩
theorem cover461 : PhysicalWindow.Cover (PhysicalWindow.Triangular src461) 2475 2378 [2387, 2415, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src462 : Request := ⟨⟨⟨3200,4465,963,130242⟩,983050615259136,10877088344236⟩,13,2,1,307438,17⟩
theorem cover462 : PhysicalWindow.Cover (PhysicalWindow.Triangular src462) 2475 2378 [2380, 2389, 2414, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src463 : Request := ⟨⟨⟨4800,6698,1445,164837⟩,3317023033262080,55058665830093⟩,20,2,1,307438,17⟩
theorem cover463 : PhysicalWindow.Cover (PhysicalWindow.Triangular src463) 2475 2378 [2383, 2399, 2444, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src464 : Request := ⟨⟨⟨5700,7954,1716,234698⟩,5553838907981824,109473260530676⟩,32,2,1,307438,17⟩
theorem cover464 : PhysicalWindow.Cover (PhysicalWindow.Triangular src464) 2475 2378 [2379, 2385, 2401, 2446, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src465 : Request := ⟨⟨⟨1450,2023,436,64247⟩,91566841790464,459151377566⟩,0,2,1,307536,16⟩
theorem cover465 : PhysicalWindow.Cover (PhysicalWindow.Triangular src465) 2475 2378 [2380, 2389, 2415, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src466 : Request := ⟨⟨⟨1750,2442,527,72277⟩,161065121873920,975196209190⟩,1,2,1,307536,16⟩
theorem cover466 : PhysicalWindow.Cover (PhysicalWindow.Triangular src466) 2475 2378 [2386, 2412, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src467 : Request := ⟨⟨⟨2100,2930,632,72277⟩,278060332482560,2019119590628⟩,2,2,1,307536,16⟩
theorem cover467 : PhysicalWindow.Cover (PhysicalWindow.Triangular src467) 2475 2378 [2379, 2385, 2402, 2450, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src468 : Request := ⟨⟨⟨2100,2930,632,81311⟩,278060332482560,2019119590628⟩,3,2,1,307536,16⟩
theorem cover468 : PhysicalWindow.Cover (PhysicalWindow.Triangular src468) 2475 2378 [2383, 2400, 2448, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src469 : Request := ⟨⟨⟨1750,2442,527,102908⟩,161065121873920,975196209190⟩,4,2,1,307536,16⟩
theorem cover469 : PhysicalWindow.Cover (PhysicalWindow.Triangular src469) 2475 2378 [2381, 2393, 2427, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src470 : Request := ⟨⟨⟨2100,2930,632,91474⟩,278060332482560,2019119590628⟩,4,2,1,307536,16⟩
theorem cover470 : PhysicalWindow.Cover (PhysicalWindow.Triangular src470) 2475 2378 [2384, 2404, 2461, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
def src471 : Request := ⟨⟨⟨2600,3628,783,115771⟩,527755772952576,4745819470168⟩,8,2,1,307536,16⟩
theorem cover471 : PhysicalWindow.Cover (PhysicalWindow.Triangular src471) 2475 2378 [2383, 2399, 2444, 2475] := _root_.Opt6972FastCover.triangleCover (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source0823

-- Source: Research6969.PrefixNormalDataSeed16
section Z6969Source0824
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed16
open Lower6960
open Prefix6969Rescue
open TransitionPacket
open PhysicalCatalogue TransitionBanks

def plan : Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,16⟩
  bank i := ![bank236 64247, bank245 72277, bank252 72277, bank252 81311, bank252 91474, bank245 102908, bank270 115771, bank302 130242, bank303 146522, bank332 185441, bank347 264035] i
  reserve i := ![0, 1, 2, 3, 4, 4, 8, 10, 13, 20, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307536
  seedFloor := 16

theorem sources : plan.Sources 2378 2475 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 64247
    · exact rank245 72277
    · exact rank252 72277
    · exact rank252 81311
    · exact rank252 91474
    · exact rank245 102908
    · exact rank270 115771
    · exact rank302 130242
    · exact rank303 146522
    · exact rank332 185441
    · exact rank347 264035
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover465⟩
    · exact ⟨_, cover466⟩
    · exact ⟨_, cover467⟩
    · exact ⟨_, cover468⟩
    · exact ⟨_, cover470⟩
    · exact ⟨_, cover469⟩
    · exact ⟨_, cover471⟩
    · exact ⟨_, cover472⟩
    · exact ⟨_, cover473⟩
    · exact ⟨_, cover474⟩
    · exact ⟨_, cover475⟩

def price : NormalPrice := ⟨16, 90/100, 80/100, ![3306312164160, 227103237392, 10688428608, 668038800], 11578013340714072⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.Prefix6969MainCases.HighQuadraticFinal14 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.Prefix6969MainCases.HighQuadraticFinal14.plan Lower6960.Prefix6969MainCases.HighQuadraticFinal14.price
    plan price SmallCertificates.primary16 SmallCertificates.rescue16 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 293
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 16))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 16 ≤ seedDegree G)
    (floor : 307536 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (TransitionPacket.Pair F Crt G SmallCertificates.primary16 SmallCertificates.rescue16) :=
  TransitionPacket.of_normal F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal14.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal14.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal14.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 16))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 16 ≤ seedDegree G)
    (floor : 307536 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : TransitionPacket.Pair F Crt G SmallCertificates.primary16 SmallCertificates.rescue16,
      P.mainGrade=335 ∧ P.rescueGrade=293 :=
  TransitionPacket.of_normal_with_grades F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal14.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal14.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal14.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.NormalPrefixData.Seed16
end Z6969Source0824

-- Source: Research6969.PrefixMainDataHighQuadraticFinal15
section Z6969Source0825
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.HighQuadraticFinal15
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

def plan : Plan where
  last := 21
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 14, 14, 21, 21, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank30 1953, bank40 2218, bank50 2450, bank54 2755, bank62 3617, bank82 2965, bank84 5564, bank74 6544, bank116 3644, bank110 3824, bank168 4492, bank125 29117, bank153 6368, bank199 9241, bank181 61748, bank212 10770, bank174 148759, bank169 292467] i
  head := src1189
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  historyValues := [![14899, 166190, 770330, 3756021],
    ![12303, 132326, 598309, 2855804],
    ![53398/9, 573526/9, 598309, 2855804],
    ![29433/8, 307461/8, 927844/3, 12928492/9],
    ![63824/25, 662608/25, 408177/2, 3814209/4],
    ![72196/49, 749862/49, 3379354/25, 15601412/25],
    ![81680/81, 838540/81, 944128/9, 4308325/9],
    ![89110/121, 925560/121, 4194856/49, 19378670/49],
    ![89110/121, 925560/121, 4194856/49, 19378670/49],
    ![89110/121, 925560/121, 4194856/49, 351649],
    ![63754/121, 3115676/441, 543881/8, 351649],
    ![61324/121, 3115676/441, 543881/8, 351649],
    ![61324/121, 748432/121, 119341/2, 51263792/225],
    ![61324/121, 741853/121, 117349/2, 51263792/225],
    ![61324/121, 741853/121, 117349/2, 5044516/25],
    ![675632/1681, 741853/121, 117349/2, 5044516/25],
    ![675632/1681, 9225904/1681, 2448496/49, 5044516/25],
    ![675632/1681, 6729280/1323, 30291556/675, 130002388/675],
    ![474397/1369, 6729280/1323, 30291556/675, 130002388/675],
    ![474397/1369, 13473803/2738, 219708/5, 530293260/2809],
    ![462882/1369, 13473803/2738, 219708/5, 530293260/2809],
    ![459151/1369, 13473803/2738, 219708/5, 530293260/2809]]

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 7, 0, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2378 (Band.near).last Prefix6969Helper.helperBank 128595 2 17 307438 := by
  refine ⟨?_, rank154 7034, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1189⟩⟩
  · intro i; fin_cases i
    · exact free4_0
    · exact free9_0
    · exact free17_0
    · exact free24_0
    · exact free30_0
    · exact free40_0
    · exact free50_0
    · exact free54_0
    · exact free62_0
    · exact free82_0
    · exact free84_0
    · exact free74_2
    · exact free116_1
    · exact free110_0
    · exact free168_0
    · exact free125_0
    · exact free153_0
    · exact free199_0
    · exact free181_0
    · exact free212_0
    · exact free174_0
    · exact free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [335802046, 334603366, 335761934, 334961960, 335691360, 333549253, 334702775, 165881465, 166211283, 163411391, 160886776, 161032276, 94700938, 112102856, 69956224, 65970644, 87755331, 99654816, 99749563, 124576937, 171915788, 233740661], [1027057, 1030345, 1027167, 1029361, 1027361, 1033236, 1030072, 2304812, 2299324, 2345916, 2387927, 2385506, 4181900, 3508039, 5734525, 6094937, 4532424, 3972640, 3968638, 3138263, 2211069, 1583242],
  ![124074217672020, 1607297341504, 210366594900, 4723372990], 183056365859605898⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3,3,3,3,3,3,3,7,7,7,7,7,11,10,15,16,12,11,11,9,6,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.HighQuadraticFinal15
end Z6969Source0825

-- Source: Research6969.PrefixNormalDataSeed17
section Z6969Source0826
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed17
open Lower6960
open Prefix6969Rescue
open TransitionPacket
open PhysicalCatalogue TransitionBanks

def plan : Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,17⟩
  bank i := ![bank245 57109, bank245 64247, bank245 72277, bank245 81311, bank245 91474, bank252 102908, bank270 102908, bank303 115771, bank303 130242, bank332 164837, bank347 234698] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 13, 20, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307438
  seedFloor := 17

theorem sources : plan.Sources 2378 2475 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank245 57109
    · exact rank245 64247
    · exact rank245 72277
    · exact rank245 81311
    · exact rank245 91474
    · exact rank252 102908
    · exact rank270 102908
    · exact rank303 115771
    · exact rank303 130242
    · exact rank332 164837
    · exact rank347 234698
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover454⟩
    · exact ⟨_, cover455⟩
    · exact ⟨_, cover456⟩
    · exact ⟨_, cover457⟩
    · exact ⟨_, cover458⟩
    · exact ⟨_, cover459⟩
    · exact ⟨_, cover460⟩
    · exact ⟨_, cover461⟩
    · exact ⟨_, cover462⟩
    · exact ⟨_, cover463⟩
    · exact ⟨_, cover464⟩

def price : NormalPrice := ⟨17, 90/100, 80/100, ![3512956674420, 228381675604, 11356455396, 668038800], 10985515095841822⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.Prefix6969MainCases.HighQuadraticFinal15 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.Prefix6969MainCases.HighQuadraticFinal15.plan Lower6960.Prefix6969MainCases.HighQuadraticFinal15.price
    plan price SmallCertificates.primary17 SmallCertificates.rescue17 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 293
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 17))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 17 ≤ seedDegree G)
    (floor : 307438 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (TransitionPacket.Pair F Crt G SmallCertificates.primary17 SmallCertificates.rescue17) :=
  TransitionPacket.of_normal F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal15.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal15.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal15.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 17))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 17 ≤ seedDegree G)
    (floor : 307438 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : TransitionPacket.Pair F Crt G SmallCertificates.primary17 SmallCertificates.rescue17,
      P.mainGrade=335 ∧ P.rescueGrade=293 :=
  TransitionPacket.of_normal_with_grades F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal15.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal15.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal15.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.NormalPrefixData.Seed17
end Z6969Source0826

-- Source: Research6969.PrefixMainDataHighQuadraticFinal16
section Z6969Source0827
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.HighQuadraticFinal16
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 16, 21, 17, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1470, bank9 1624, bank17 1760, bank24 1838, bank32 2243, bank44 2409, bank54 2755, bank74 3583, bank84 5564, bank98 3253, bank137 3540, bank168 4492, bank126 26574, bank153 6368, bank199 9241, bank185 48641, bank212 10770, bank175 125592, bank169 292467] i
  head := src1188
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![14984, 166091, 772092, 3763989],
    ![12303, 131471, 1188923/2, 2817234],
    ![53398/9, 569821/9, 1188923/2, 2817234],
    ![29433/8, 610837/16, 2765102/9, 1417098],
    ![16211/9, 707443/36, 3223481/16, 15564177/16],
    ![18775/16, 791175/64, 396682/3, 644809],
    ![89110/121, 919385/121, 4166926/49, 19116945/49],
    ![89110/121, 919385/121, 5354323/72, 12837889/36],
    ![63754/121, 3099146/441, 543881/8, 12837889/36],
    ![63754/121, 3099146/441, 543881/8, 10582009/36],
    ![63754/121, 759156/121, 252225/4, 1091736/5],
    ![63754/121, 759156/121, 9185560/147, 5044516/25],
    ![1355575/3362, 759156/121, 9185560/147, 5044516/25],
    ![1355575/3362, 9159784/1681, 2448496/49, 5044516/25],
    ![1355575/3362, 6680830/1323, 30075146/675, 4749874/25],
    ![480830/1369, 6680830/1323, 30075146/675, 4749874/25],
    ![480830/1369, 26756751/5476, 219708/5, 523131210/2809],
    ![929061/2738, 26756751/5476, 219708/5, 523131210/2809],
    ![459151/1369, 26756751/5476, 219708/5, 523131210/2809]]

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 0, 0, 0, 0, 5, 0, 0, 7, 7, 0, 0, 10, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2378 (Band.near).last Prefix6969Helper.helperBank 128595 2 18 307334 := by
  refine ⟨?_, rank154 6939, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1188⟩⟩
  · intro i; fin_cases i
    · exact free4_0
    · exact free9_0
    · exact free17_0
    · exact free24_0
    · exact free32_0
    · exact free44_0
    · exact free54_0
    · exact free74_1
    · exact free84_0
    · exact free98_0
    · exact free137_0
    · exact free168_0
    · exact free126_0
    · exact free153_0
    · exact free199_0
    · exact free185_0
    · exact free212_0
    · exact free175_0
    · exact free169_0
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [335216398, 332883294, 335134975, 333149596, 332571944, 333193919, 153760756, 153553789, 153521054, 153410196, 111163540, 72223288, 69720100, 87437547, 101419491, 101477070, 116992213, 172121095, 233626203], [1028663, 1035063, 1028887, 1034332, 1035917, 1034211, 2506508, 2509952, 2510497, 2512342, 3540675, 5554190, 5754860, 4548463, 3898098, 3895666, 3350470, 2208591, 1584184],
  ![124013461076460, 1607420963052, 210263582700, 4635437940], 182789554729757928⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3,3,3,3,3,3,7,7,7,7,10,15,16,12,11,11,9,6,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.HighQuadraticFinal16
end Z6969Source0827

-- Source: Research6969.PrefixNormalDataSeed18
section Z6969Source0828
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed18
open Lower6960
open Prefix6969Rescue
open TransitionPacket
open PhysicalCatalogue TransitionBanks

def plan : Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,18⟩
  bank i := ![bank236 50764, bank245 57109, bank245 64247, bank252 64247, bank252 72277, bank245 81311, bank270 91474, bank303 102908, bank303 115771, bank347 208621, bank332 264035] i
  reserve i := ![0, 1, 2, 3, 4, 4, 8, 10, 13, 32, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307334
  seedFloor := 18

theorem sources : plan.Sources 2378 2475 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 50764
    · exact rank245 57109
    · exact rank245 64247
    · exact rank252 64247
    · exact rank252 72277
    · exact rank245 81311
    · exact rank270 91474
    · exact rank303 102908
    · exact rank303 115771
    · exact rank347 208621
    · exact rank332 264035
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover443⟩
    · exact ⟨_, cover444⟩
    · exact ⟨_, cover445⟩
    · exact ⟨_, cover446⟩
    · exact ⟨_, cover448⟩
    · exact ⟨_, cover447⟩
    · exact ⟨_, cover449⟩
    · exact ⟨_, cover450⟩
    · exact ⟨_, cover451⟩
    · exact ⟨_, cover453⟩
    · exact ⟨_, cover452⟩

def price : NormalPrice := ⟨18, 85/100, 80/100, ![3719601184680, 229660113816, 12024482184, 668038800], 9269772403718077⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.Prefix6969MainCases.HighQuadraticFinal16 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.Prefix6969MainCases.HighQuadraticFinal16.plan Lower6960.Prefix6969MainCases.HighQuadraticFinal16.price
    plan price SmallCertificates.primary18 SmallCertificates.rescue18 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 246
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 18))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 18 ≤ seedDegree G)
    (floor : 307334 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (TransitionPacket.Pair F Crt G SmallCertificates.primary18 SmallCertificates.rescue18) :=
  TransitionPacket.of_normal F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal16.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal16.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal16.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 18))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 18 ≤ seedDegree G)
    (floor : 307334 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : TransitionPacket.Pair F Crt G SmallCertificates.primary18 SmallCertificates.rescue18,
      P.mainGrade=335 ∧ P.rescueGrade=246 :=
  TransitionPacket.of_normal_with_grades F Crt
    Lower6960.Prefix6969MainCases.HighQuadraticFinal16.valid Lower6960.Prefix6969MainCases.HighQuadraticFinal16.priced Lower6960.Prefix6969MainCases.HighQuadraticFinal16.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.NormalPrefixData.Seed18
end Z6969Source0828

-- Source: Research6969.PrefixNormalCatalogue
section Z6969Source0829
set_option autoImplicit true
namespace Research6969.TransitionPacket.NormalCatalogue
noncomputable section

open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14 (Equation)
open K1_14_3 (ProjectedProduct SeedField)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960 Research6966
open Far6969RescueGeometry (Model Family word)
open scoped Classical
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

abbrev seed (i : Fin 18) : ℕ := i.val+1
def floor (i : Fin 18) : ℕ := ![308257, 308250, 308236, 308216, 308191, 308160, 308123, 308081, 308033, 307979, 307920, 307855, 307784, 307708, 307626, 307536, 307438, 307334] i
def savedMainGrade (i : Fin 18) : ℕ := ![335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] i
def savedRescueGrade (i : Fin 18) : ℕ := ![386, 387, 387, 315, 319, 319, 371, 387, 319, 315, 319, 319, 256, 293, 293, 293, 293, 246] i
def mainBook (i : Fin 18) : JointLedger.Book := ![SmallCertificates.primary1, SmallCertificates.primary2, SmallCertificates.primary3, SmallCertificates.primary4, SmallCertificates.primary5, SmallCertificates.primary6, SmallCertificates.primary7, SmallCertificates.primary8, SmallCertificates.primary9, SmallCertificates.primary10, SmallCertificates.primary11, SmallCertificates.primary12, SmallCertificates.primary13, SmallCertificates.primary14, SmallCertificates.primary15, SmallCertificates.primary16, SmallCertificates.primary17, SmallCertificates.primary18] i
def rescueBook (i : Fin 18) : JointLedger.Book := ![SmallCertificates.rescue1, SmallCertificates.rescue2, SmallCertificates.rescue3, SmallCertificates.rescue4, SmallCertificates.rescue5, SmallCertificates.rescue6, SmallCertificates.rescue7, SmallCertificates.rescue8, SmallCertificates.rescue9, SmallCertificates.rescue10, SmallCertificates.rescue11, SmallCertificates.rescue12, SmallCertificates.rescue13, SmallCertificates.rescue14, SmallCertificates.rescue15, SmallCertificates.rescue16, SmallCertificates.rescue17, SmallCertificates.rescue18] i


theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (i : Fin 18)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (Prefix6969Rescue.graphShape 2 (seed i)))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed_lower : seed i ≤ seedDegree G)
    (physical : floor i ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (Pair F Crt G (mainBook i) (rescueBook i)) := by
  fin_cases i
  · exact NormalPrefixData.Seed1.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed2.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed3.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed4.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed5.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed6.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed7.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed8.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed9.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed10.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed11.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed12.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed13.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed14.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed15.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed16.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed17.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed18.packet F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (i : Fin 18)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (Prefix6969Rescue.graphShape 2 (seed i)))
    (known : PrefixRows.Common (evaluated Crt (word M) Prefix6969Helper.helperBank.shape
      (Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed_lower : seed i ≤ seedDegree G)
    (physical : floor i ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G (mainBook i) (rescueBook i),
      P.mainGrade=savedMainGrade i ∧ P.rescueGrade=savedRescueGrade i := by
  fin_cases i
  · exact NormalPrefixData.Seed1.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed2.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed3.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed4.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed5.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed6.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed7.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed8.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed9.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed10.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed11.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed12.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed13.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed14.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed15.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed16.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed17.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact NormalPrefixData.Seed18.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical


theorem miscFastSb (i : Fin 18) (sw : ℕ) (hs : seed i = sw)
    (h : ∀ j k : Fin 22, j.val+k.val ≤ 21 →
      JointLedger.Pass (mainBook i) (rescueBook i) (JointRouted.seedWeight 133546 sw)
      (JointRouted.ordWeight 133546 1) 274812146568280398 j.val k.val) :
    ∀ j k : Fin 22, j.val+k.val ≤ 21 →
      JointLedger.Pass (mainBook i) (rescueBook i) (JointRouted.seedWeight 133546 (seed i))
      (JointRouted.ordWeight 133546 1) 274812146568280398 j.val k.val := by
  subst hs
  exact h

theorem small_bill (i : Fin 18) :
    ∀ j k : Fin 22, j.val+k.val ≤ 21 →
      JointLedger.Pass (mainBook i) (rescueBook i) (JointRouted.seedWeight 133546 (seed i))
      (JointRouted.ordWeight 133546 1) 274812146568280398 j.val k.val := by
  fin_cases i
  · refine miscFastSb _ 1 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary1 SmallCertificates.rescue1
      (JointRouted.seedWeight 133546 1) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price1, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill1
  · refine miscFastSb _ 2 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary2 SmallCertificates.rescue2
      (JointRouted.seedWeight 133546 2) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price2, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill2
  · refine miscFastSb _ 3 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary3 SmallCertificates.rescue3
      (JointRouted.seedWeight 133546 3) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price3, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill3
  · refine miscFastSb _ 4 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary4 SmallCertificates.rescue4
      (JointRouted.seedWeight 133546 4) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price4, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill4
  · refine miscFastSb _ 5 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary5 SmallCertificates.rescue5
      (JointRouted.seedWeight 133546 5) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price5, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill5
  · refine miscFastSb _ 6 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary6 SmallCertificates.rescue6
      (JointRouted.seedWeight 133546 6) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price6, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill6
  · refine miscFastSb _ 7 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary7 SmallCertificates.rescue7
      (JointRouted.seedWeight 133546 7) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price7, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill7
  · refine miscFastSb _ 8 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary8 SmallCertificates.rescue8
      (JointRouted.seedWeight 133546 8) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price8, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill8
  · refine miscFastSb _ 9 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary9 SmallCertificates.rescue9
      (JointRouted.seedWeight 133546 9) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price9, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill9
  · refine miscFastSb _ 10 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary10 SmallCertificates.rescue10
      (JointRouted.seedWeight 133546 10) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price10, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill10
  · refine miscFastSb _ 11 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary11 SmallCertificates.rescue11
      (JointRouted.seedWeight 133546 11) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price11, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill11
  · refine miscFastSb _ 12 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary12 SmallCertificates.rescue12
      (JointRouted.seedWeight 133546 12) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price12, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill12
  · refine miscFastSb _ 13 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary13 SmallCertificates.rescue13
      (JointRouted.seedWeight 133546 13) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price13, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill13
  · refine miscFastSb _ 14 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary14 SmallCertificates.rescue14
      (JointRouted.seedWeight 133546 14) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price14, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill14
  · refine miscFastSb _ 15 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary15 SmallCertificates.rescue15
      (JointRouted.seedWeight 133546 15) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price15, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill15
  · refine miscFastSb _ 16 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary16 SmallCertificates.rescue16
      (JointRouted.seedWeight 133546 16) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price16, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill16
  · refine miscFastSb _ 17 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary17 SmallCertificates.rescue17
      (JointRouted.seedWeight 133546 17) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price17, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill17
  · refine miscFastSb _ 18 rfl ?_
    change ∀ a b : Fin 22, a.val+b.val ≤ 21 → JointLedger.Pass
      SmallCertificates.primary18 SmallCertificates.rescue18
      (JointRouted.seedWeight 133546 18) (JointRouted.ordWeight 133546 1) 274812146568280398 a.val b.val
    rw [SmallCertificates.seed_price18, SmallCertificates.ordinate_price]
    exact SmallCertificates.bill18

theorem reduce {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet}
    (i : Fin 18) (P : Pair F Crt G (mainBook i) (rescueBook i))
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (prime : Prime G) (slope : G.natDegree = 1) (degree : 2 ≤ jetDegree G)
    (caps : RowCaps G (Prefix6969Rescue.graphShape 2 (seed i))) :
    Γ.card≤274812146568280398 ∨ ∃ (f : Equation) (H : Pade.Row SeedField),
      ProjectedProduct (P.main∪P.rescue) f ∧ 22≤f.natDegree ∧ H.primitive ∧
      H.graphDegree≤TransitionClassification.maxGraph (TransitionClassification.band f.natDegree) ∧
      Pade.Controls (H.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets (P.main∪P.rescue))
        (TransitionClassification.content (TransitionClassification.band f.natDegree)) := by
  have equal : jetDegree G = 2 := Nat.le_antisymm
    ((K1_14_2_2_2_1.jetDegree_le G 2).mpr fun j k hn => (caps j k hn).1) degree
  have width (j k : ℕ) : ((G.coeff j).coeff k).totalDegree ≤ seed i := by
    by_cases zero : (G.coeff j).coeff k = 0
    · simp [zero]
    · exact (caps j k zero).2.2
  have phys : 131071+M.overhead ≤ (133546 : ℤ) := by omega
  have msmall : 41*(mainBook i).seedMass < K1.p := by fin_cases i <;> decide +kernel
  have rsmall : 41*(rescueBook i).seedMass < K1.p := by fin_cases i <;> decide +kernel
  have table : ∀ j k : Fin 22, j.val+k.val ≤ 21 →
      JointLedger.Pass (mainBook i) (rescueBook i) (JointRouted.seedWeight 133546 (seed i))
      (JointRouted.ordWeight 133546 (jetDegree G-1)) 274812146568280398 j.val k.val := by
    simpa only [equal, show 2-1=1 by decide] using small_bill i
  exact P.reduce lo (hi.trans (by decide)) prime slope degree (Nat.succ_pos i.val) width
    (by decide : 0<133546) phys (by decide) (by decide) msmall rsmall table



end
end Research6969.TransitionPacket.NormalCatalogue
end Z6969Source0829

-- Source: Research6969.PrefixNearModel
section Z6969Source0830
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

namespace Lower6960.Prefix6969Early
noncomputable section

open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family)
open Prefix6969Rescue (graphShape)
open Research6969 Research6966
open Research6969.TransitionPacket (Pair)
open Research6969.TransitionPacket.NormalCatalogue (mainBook rescueBook savedMainGrade savedRescueGrade)

abbrev NormalSeed := Research6969.TransitionPacket.NormalCatalogue.seed
abbrev NormalFloor := Research6969.TransitionPacket.NormalCatalogue.floor

inductive Outcome {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) : Type where
  | ordinary : Packet F Crt nearFee nearOrd nearSeed nearGrade nearWidth → Outcome F Crt
  | quadratic19 : Packet F Crt 232312323158055107 124136401111740 1817642895608 336 4851 → Outcome F Crt
  | cubicWide : Packet F Crt 231734541126854140 120708380414700 1818807159480 336 4150 → Outcome F Crt
  | quinticMid : Packet F Crt 230528167010674134 121629787325460 1818493958952 336 4321 → Outcome F Crt
  | normal (i : Fin 18) (G : Jet) (prime : Prime G) (slope : G.natDegree=1)
      (degree : 2≤jetDegree G) (caps : RowCaps G (graphShape 2 (NormalSeed i)))
      (seedExact : seedDegree G=NormalSeed i)
      (packet : Pair F Crt G (mainBook i) (rescueBook i))
      (mainGrade : packet.mainGrade=savedMainGrade i) (rescueGrade : packet.rescueGrade=savedRescueGrade i) : Outcome F Crt

private def into56 (i : Fin 18) : Fin 56 := ⟨i.val,i.isLt.trans (by decide)⟩
private theorem floor_dom (i : Fin 18) : NormalFloor i≤threshold (into56 i) := by
  fin_cases i <;> decide +kernel

/-- The outer helper's actual degree, seed interval, and physical weight
choose between the native light/ordinary, early, and normal packets. -/
theorem route_using
    (choose : ∀ (a : Fin 6) (j : Fin 56), UniformAllowed (a.val+2) (seed j) →
      ∃ l u w : ℕ, l≤seed j ∧ seed j≤u ∧
        w≤(if a.val=0 then threshold j else (a.val+2)*128596-1) ∧
        ∃ c : NearCase (a.val+2) l u w, c.uniform)
    {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2378 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2475)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    Nonempty (Outcome F Crt) := by
  obtain ⟨R, unit | ⟨phys, common, slope, jd, jmax, sd, smax, jbound, floor⟩⟩ :=
    Prefix6969NearOuter.split F Crt lo hi noPole residues
  · obtain ⟨P⟩:=Prefix6969NearOuter.ordinary R hi noPole residues (Or.inl unit)
    exact ⟨.ordinary P⟩
  let G := R.out.exception
  have prime : Prime G := Prefix6969MiddleTransfer.prime_of_irred common.1
  by_cases affine : jetDegree G=1
  · obtain ⟨P⟩:=Prefix6969NearOuter.ordinary R hi noPole residues (Or.inr ⟨prime,slope,affine,smax⟩)
    exact ⟨.ordinary P⟩
  change 1≤jetDegree G at jd
  change jetDegree G≤7 at jmax
  change 1≤seedDegree G at sd
  have nonlin : 2≤jetDegree G := by omega
  have sm : seedDegree G≤56 := jbound nonlin
  let a : Fin 6 := ⟨jetDegree G-2,by omega⟩
  let j : Fin 56 := ⟨seedDegree G-1,by omega⟩
  have ae : a.val+2=jetDegree G := by dsimp [a]; omega
  have se : seed j=seedDegree G := by dsimp [seed,j]; omega
  let W := RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw
  have high : jetDegree G=2 → threshold j≤W → Nonempty (Outcome F Crt) := by
    intro quad enough
    by_cases sm18 : seedDegree G≤18
    · let i : Fin 18 := ⟨seedDegree G-1,by omega⟩
      have ise : NormalSeed i=seedDegree G := by dsimp [NormalSeed,i]; omega
      have ie : into56 i=j := Fin.ext rfl
      have physical := (floor_dom i).trans (ie.symm ▸ enough)
      have shape : RowCaps G (graphShape 2 (NormalSeed i)) := by
        intro s k hn
        have h : G.coeff s≠0 := fun eq=>hn (by simp [eq])
        exact ⟨(K1_14_2_2_2_1.jetDegree_le G 2).mp quad.le s k hn,
          (le_natDegree_of_ne_zero h).trans slope.le,
          (K1_14_2_2_2_1.seedDegree_le G _).mp ise.ge s k⟩
      obtain ⟨P,mr,rr⟩ := TransitionPacket.NormalCatalogue.packet_with_grades
        F Crt i lo hi noPole residues phys prime slope common.2.2.1 shape common
        quad.ge ise.le physical
      exact ⟨.normal i G prime slope quad.ge shape ise.symm P mr rr⟩
    by_cases seed19 : seedDegree G=19
    · have j19 : j=(18:Fin 56) := by apply Fin.ext; dsimp [j]; omega
      have physical : 307225≤W := by rw [j19] at enough; exact enough
      obtain ⟨P⟩ := NearSavedQuadraticSingletons0.data.run F Crt lo hi noPole residues
        phys common slope quad (by decide) seed19.ge seed19.le physical
      rw [NearSavedQuadraticSingletons0.fee_exact] at P
      exact ⟨.quadratic19 P⟩
    have allowed : UniformAllowed (a.val+2) (seed j) := by
      rw [ae,se,quad]
      unfold UniformAllowed
      omega
    obtain ⟨l,h,w,lower,upper,physfit,c,pay⟩ := choose a j allowed
    have first : a.val=0 := by omega
    have physical : w≤W := (by simpa only [if_pos first] using physfit : w≤threshold j).trans enough
    obtain ⟨P⟩ := c.run F Crt lo hi noPole residues phys common slope ae.symm
      (by omega) (se ▸ lower) (se ▸ upper) physical
    obtain ⟨Q⟩ := P.reprice pay.1 pay.2.1 pay.2.2
    exact ⟨.ordinary Q⟩
  by_cases quad : jetDegree G=2
  · by_cases low : W<threshold j
    · obtain ⟨P⟩ := light_packet F Crt lo hi noPole residues phys common slope quad j sd se.ge low
      exact ⟨.ordinary P⟩
    · exact high quad (Nat.le_of_not_gt low)
  by_cases cubic : jetDegree G=3 ∧ 41≤seedDegree G
  · have fw : 385787≤W := by have t:=floor; change jetDegree G*128596-1≤W at t; rwa [cubic.1] at t
    obtain ⟨P⟩ := NearSavedRepricedHelperCases0.data.run F Crt lo hi noPole residues phys common slope
      cubic.1 (by decide) cubic.2 sm fw
    rw [NearSavedRepricedHelperCases0.fee_exact] at P
    exact ⟨.cubicWide P⟩
  by_cases quintic : jetDegree G=5 ∧ 26≤seedDegree G ∧ seedDegree G≤40
  · have fw : 642979≤W := by have t:=floor; change jetDegree G*128596-1≤W at t; rwa [quintic.1] at t
    obtain ⟨P⟩ := NearSavedRepricedHelperCases1.data.run F Crt lo hi noPole residues phys common slope
      quintic.1 (by decide) quintic.2.1 quintic.2.2 fw
    rw [NearSavedRepricedHelperCases1.fee_exact] at P
    exact ⟨.quinticMid P⟩
  have allowed : UniformAllowed (a.val+2) (seed j) := by
    rw [ae,se]
    unfold UniformAllowed
    omega
  obtain ⟨l,h,w,lower,upper,physfit,c,pay⟩ := choose a j allowed
  have nz : a.val≠0 := by omega
  have physical : w≤W := by
    simp only [if_neg nz,ae] at physfit
    exact physfit.trans floor
  obtain ⟨P⟩ := c.run F Crt lo hi noPole residues phys common slope ae.symm
    (by omega) (se ▸ lower) (se ▸ upper) physical
  obtain ⟨Q⟩ := P.reprice pay.1 pay.2.1 pay.2.2
  exact ⟨.ordinary Q⟩

end
end Lower6960.Prefix6969Early
end Z6969Source0830

-- Source: Research6969.TerminalLedger
section Z6969Source0831
set_option autoImplicit true
namespace Research6969.TerminalLedger

/-- Charge the two seed coordinates together. The narrower axis is also
bounded by the total seed degree, even when one of the net coefficients
is negative after applying the prefix credits. -/
theorem clipped_axes (c k v x cap narrow:ℤ) (nonneg:0≤k) (vx:x≤v)
    (vCap:v≤cap) (xCap:x≤narrow) (xn:0≤x):
    c*v+k*x ≤ max 0 c*cap + (max 0 (c+k)-max 0 c)*min narrow cap := by
  let base:=max 0 c
  let peak:=max 0 (c+k)
  have bb:0≤base:=le_max_left .. 
  have p:base≤peak:=max_le_max_left _ (by omega)
  have off:=mul_le_mul_of_nonneg_right (le_max_right 0 c) (show 0≤v-x by omega)
  have on:=mul_le_mul_of_nonneg_right (le_max_right 0 (c+k)) xn
  have main:=mul_le_mul_of_nonneg_left vCap bb
  have side:=mul_le_mul_of_nonneg_left (le_min xCap (vx.trans vCap)) (sub_nonneg.mpr p)
  dsimp [base,peak] at main side
  linarith only [off,on,main,side]

theorem choose_degree (coefficient i lo hi : ℤ) (lower : lo ≤ i) (upper : i ≤ hi) :
    coefficient * i ≤ coefficient * (if 0 ≤ coefficient then hi else lo) := by
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left upper h
  · exact mul_le_mul_of_nonpos_left lower (le_of_not_ge h)

/-- One ledger for every ordinary native, affine, surface and rectangular
tariff. Its result charges only the excess over the actual terminal degrees
already paid by the prefix. -/
theorem split_cost (marks inside outside deg offDegree v w axis:ℤ)
    (gradeLo gradeHi seedMax narrowMax totalSeed:ℤ)
    (creditDegree creditSeed rawOff offTail constant ordinate seed axisRate:ℤ)
    (split:marks=inside+outside)
    (onFee:inside≤constant+ordinate*deg+seed*v+axisRate*axis)
    (offFee:outside≤rawOff*w+offTail)
    (bounds:gradeLo≤deg ∧ deg≤gradeHi ∧ v≤seedMax ∧ axis≤narrowMax ∧ axis≤v)
    (source:v+w≤totalSeed) (wn:0≤w) (xn:0≤axis) (dn:0≤offDegree)
    (ordNonneg:0≤creditDegree) (axisNonneg:0≤axisRate):
    let off:=max 0 (rawOff-creditSeed)
    let c:=seed-creditSeed-off
    marks-creditDegree*(deg+offDegree)-creditSeed*(v+w) ≤
      off*totalSeed+offTail+constant+
      (ordinate-creditDegree)*(if 0≤ordinate-creditDegree then gradeHi else gradeLo)+
      max 0 c*seedMax+(max 0 (c+axisRate)-max 0 c)*min narrowMax seedMax := by
  intro off c
  obtain ⟨dl,dh,vc,ac,av⟩:=bounds
  have offN:0≤off:=le_max_left .. 
  have x1:=mul_le_mul_of_nonneg_right (le_max_right 0 (rawOff-creditSeed)) wn
  have x2:=mul_le_mul_of_nonneg_left source offN
  have y:=choose_degree (ordinate-creditDegree) deg gradeLo gradeHi dl dh
  have z:=clipped_axes c axisRate v axis seedMax narrowMax axisNonneg av vc ac xn
  have free:=mul_nonneg ordNonneg dn
  change (rawOff-creditSeed)*w≤off*w at x1
  dsimp only [c] at z ⊢
  linarith only [split,onFee,offFee,x1,x2,y,z,free]

end Research6969.TerminalLedger
end Z6969Source0831

-- Source: Research6969.GraphPartition
section Z6969Source0832
set_option autoImplicit true
namespace Research6969.GraphPartition
noncomputable section
open K1 (I K p)
open K1_14 (Jet Equation Seeds FX jetAt atX graphEval)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (mass Active)
open K1_14_3 (Surface SeedField Parent)
open Research6966
open NearBook (owning outside ownerSources otherSources split_mass)
open PadeNativeQuotient (Native)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

abbrev On {u deleted} {M:P1.ModelAt 33813 u deleted} {Γ} (F:P1.FamilyAt 179701 M Γ)
    (q:Surface) (z:K):Prop:=∀ P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0

structure Split {u deleted} {M:P1.ModelAt 33813 u deleted} {Γ} (F:P1.FamilyAt 179701 M Γ)
    (T:Finset K) (S:Finset Surface) (G:Jet) where
  onEq:Equation
  offEq:Equation
  onLabels:Finset K
  offLabels:Finset K
  onProduct:JointProjection.Product (owning G S) onEq
  offProduct:JointProjection.Product (outside G S) offEq
  onSub:onLabels⊆T
  offSub:offLabels⊆T
  size:onLabels.card+offLabels.card=T.card
  onMarks:∀z∈onLabels,∃q∈owning G S,On F q z
  offMarks:∀z∈offLabels,∃q∈outside G S,On F q z

theorem exists_split {u deleted} {M:P1.ModelAt 33813 u deleted} {Γ} (F:P1.FamilyAt 179701 M Γ)
    (T:Finset K) (S:Finset Surface) (G:Jet) (geo:∀q∈S,Parent q) (cover:∀z∈T,∃q∈S,On F q z):
    Nonempty (Split F T S G) := by
  classical
  obtain ⟨a,pa⟩:=JointProjection.exists_product (owning G S) (fun q h=>geo q (mem_filter.mp h).1)
  obtain ⟨b,pb⟩:=JointProjection.exists_product (outside G S) (fun q h=>geo q (mem_filter.mp h).1)
  let owned:=T.filter fun z=>∃q∈owning G S,On F q z
  have sub:owned⊆T:=filter_subset _ _
  refine ⟨⟨a,b,owned,T\owned,pa,pb,sub,sdiff_subset,?_,fun z hz=>(mem_filter.mp hz).2,?_⟩⟩
  · rw [Nat.add_comm];exact card_sdiff_add_card_eq_card sub
  · intro z hz
    obtain ⟨present,off⟩:=mem_sdiff.mp hz
    obtain ⟨q,hq,mark⟩:=cover z present
    refine ⟨q,mem_filter.mpr ⟨hq,?_⟩,mark⟩
    intro hit
    exact off (mem_filter.mpr ⟨present,q,mem_filter.mpr ⟨hq,hit⟩,mark⟩)

theorem measured {u deleted} {M:P1.ModelAt 33813 u deleted} {Γ T S G} {F:P1.FamilyAt 179701 M Γ}
    (P:Split F T S G) (sources:Finset (Ideal Ambient)) (active:∀J∈sources,Active J)
    (origins:∀q∈S,∃J∈sources,q.asIdeal=J.comap toJet):
    P.onEq.natDegree+P.offEq.natDegree≤mass sources 0 ∧
      K1_14_4.seedDegree P.onEq+K1_14_4.seedDegree P.offEq≤mass sources 1 := by
  have geomA:=JointProjection.measures P.onProduct (ownerSources G sources)
    (fun Q h=>active Q (mem_filter.mp h).1) (by
      intro q h
      obtain ⟨Q,hQ,eq⟩:=origins q (mem_filter.mp h).1
      exact ⟨Q,mem_filter.mpr ⟨hQ,by have own: G∈q.asIdeal:=(mem_filter.mp h).2;rwa [eq] at own⟩,eq⟩)
  have geomB:=JointProjection.measures P.offProduct (otherSources G sources)
    (fun Q h=>active Q (mem_filter.mp h).1) (by
      intro q h
      obtain ⟨Q,hQ,eq⟩:=origins q (mem_filter.mp h).1
      exact ⟨Q,mem_filter.mpr ⟨hQ,by have off: G∉q.asIdeal:=(mem_filter.mp h).2;rwa [eq] at off⟩,eq⟩)
  exact ⟨(Nat.add_le_add geomA.1 geomB.1).trans_eq (split_mass ..),(Nat.add_le_add geomA.2 geomB.2).trans_eq (split_mass ..)⟩

theorem labels_root {u deleted} {M:P1.ModelAt 33813 u deleted} {Γ T S G} {F:P1.FamilyAt 179701 M Γ}
    (P:Split F T S G):
    (∀z∈P.onLabels,(P.onEq.map (graphEval (M.label z))).eval (atX (F.scalar z))=0) ∧
    (∀z∈P.offLabels,(P.offEq.map (graphEval (M.label z))).eval (atX (F.scalar z))=0) := by
  constructor
  · intro z hz
    obtain ⟨q,hq,on⟩:=P.onMarks z hz
    have src:=on (C P.onEq) (P.onProduct.vanishes hq)
    simpa [jetAt,Polynomial.eval_map] using src
  · intro z hz
    obtain ⟨q,hq,on⟩:=P.offMarks z hz
    have src:=on (C P.offEq) (P.offProduct.vanishes hq)
    simpa [jetAt,Polynomial.eval_map] using src

end
end Research6969.GraphPartition
end Z6969Source0832

end Merged_Z6969Pack0634

-- merged module Z6969Pack0635
section Merged_Z6969Pack0635

set_option Elab.async false

-- Source: Research6969.OwnedTariffs
section Z6969Source0833
set_option autoImplicit true
namespace Research6969.OwnedTariffs
noncomputable section
open K1 (K p)
open K1_14 (Equation atX jetAt)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open GraphPartition (Split)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500

variable {u del} {M:P1.ModelAt 33813 u del} {Γ T:Finset K} (F:P1.FamilyAt 179701 M Γ) (sub:T⊆Γ)
variable {parents:Finset Surface} {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive)
variable (S:Split F T parents N.poly)

theorem owners:NativeAffineRows.Owned F S.onLabels (NearBook.owning N.poly parents) N:=by
  intro z hz
  obtain ⟨q,hq,on⟩:=S.onMarks z hz
  exact ⟨q,hq,(mem_filter.mp hq).2,on⟩

include sub in
theorem marked {v w:ℕ} (high:M.overhead.toNat≤2622)
    (onGrade:S.onEq.natDegree<64) (offGrade:S.offEq.natDegree<64)
    (onSeed:K1_14_4.seedDegree S.onEq≤v) (offSeed:K1_14_4.seedDegree S.offEq≤w)
    (onChar:(2*S.onEq.natDegree-1)*v<p) (offChar:(2*S.offEq.natDegree-1)*w<p) :
    S.onLabels.card≤JointMarked.price S.onEq.natDegree v ∧
    S.offLabels.card≤JointMarked.price S.offEq.natDegree w :=
  ⟨JointMarked.owned_count F (S.onSub.trans sub) high _ S.onProduct.primitive S.onProduct.separable onGrade
     onSeed onChar (GraphPartition.labels_root S).1,
   JointMarked.owned_count F (S.offSub.trans sub) high _ S.offProduct.primitive S.offProduct.separable offGrade
     offSeed offChar (GraphPartition.labels_root S).2⟩

include sub gp
theorem nonlinear {d u v:ℕ} (large:2≤G.graphDegree) (up:0<u)
    (seed:∀j i,((N.poly.coeff j).coeff i).totalDegree≤u) (bound:K1_14_4.seedDegree S.onEq≤v)
    (small:(2*G.graphDegree-1)*u<p) (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179701) (tame:d<p) :
    S.onLabels.card≤(2*G.graphDegree-1)*((p+1)*u)+S.onEq.natDegree*JointRouted.seedWeight d u^2+
      2*v*JointRouted.seedWeight d u*JointRouted.ordWeight d (G.graphDegree-1) := by
  have fit:179701≤Fintype.card K1.I:=by rw [show Fintype.card K1.I=262144 from Fintype.card_fin (2^18)];decide
  have a:=NativeSurfaceCount.price_equation F (S.onSub.trans sub) S.onProduct.primitive.ne_zero N gp large up
    seed ((K1_14_4.seedDegree_le_iff ..).mp bound) small phys dp gap fit tame (by
      intro z hz;obtain ⟨q,_,owned,atQ⟩:=owners F N S z hz
      exact NativeGraphMarks.mark_law N gp owned atQ) (fun z hz=>by
        have root:=(GraphPartition.labels_root S).1 z hz
        simpa [evaluate,NativeSurfaceCount.label,K1_14.graphEval,Polynomial.eval_map] using root)
  exact NativeSurfaceCount.round_price a

theorem affine {d width:ℕ} (linear:G.graphDegree=1) (up:0<width)
    (seed:∀j i,((N.poly.coeff j).coeff i).totalDegree≤width) (small:width<p)
    (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179701) (tame:d<p) :
    S.onLabels.card≤p*width+(3*(d*width)^2*(262144-d)^3)/(179701-d)^3 := by
  apply NativeAffineTariff.price_floor F (S.onSub.trans sub) N gp linear width up _ small d phys tame dp gap
    (by decide) (owners F N S)
  intro j i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  rw [←Finsupp.degree_eq_weight_one]
  exact (MvPolynomial.le_totalDegree hm).trans (seed j i)

end
end Research6969.OwnedTariffs
end Z6969Source0833

-- Source: Research6969.GraphLedger
section Z6969Source0834
set_option autoImplicit true
namespace Research6969.GraphLedger
noncomputable section
open Finset Polynomial
open K1 (K p)
open K1_14 (Equation)
open K1_14_3 (Surface)
open JointLedger (Book coefficient)
open GraphPartition (Split)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

theorem coefficient_mono : Monotone coefficient := by
  intro i j ij
  unfold coefficient
  apply Nat.mul_le_mul_right
  exact Nat.sub_le_sub_right (Nat.add_le_add (Near6969FactorPrice.rate_mono (max_le_max_left 3 ij))
    (Nat.mul_le_mul_left 2 ij)) _

theorem marked_fee {e n v grade:ℕ} (le:e≤n) (bound:e≤grade) (ge:3≤grade) :
    JointMarked.price e v≤(if n=0 then 0 else coefficient n)*v+grade^2 := by
  by_cases zero:e=0
  · simp [zero,JointMarked.price]
  · have npos:n≠0:=by omega
    rw [JointMarked.price,ite_eq_right zero,ite_eq_right npos,←Nat.mul_assoc]
    have tail:max 3 e-1≤grade:=(Nat.sub_le ..).trans (max_le ge bound)
    change coefficient e*v+(max 3 e-1)*e≤coefficient n*v+grade^2
    rw [pow_two]
    exact Nat.add_le_add (Nat.mul_le_mul_right v (coefficient_mono le)) (Nat.mul_le_mul tail bound)

structure Inputs (b:Book) (gradeCap offCap:ℕ) where
  onDegree:ℕ
  offDegree:ℕ
  onSeed:ℕ
  offSeed:ℕ
  axis:ℕ
  onMarks:ℕ
  offMarks:ℕ
  degreeCap:onDegree≤gradeCap
  offSmall:offDegree≤offCap
  offRoom:offDegree≤gradeCap
  seedCap:onSeed+offSeed≤b.seedMass
  axisCap:axis≤onSeed
  offCost:offMarks≤(if offCap=0 then 0 else coefficient offCap)*offSeed+gradeCap^2

/-- Construct the input to the price ledger from actual projected parents.
The filtered on-graph and off-graph sources partition their seed mass. -/
theorem inputs {u del} {M:P1.ModelAt 33813 u del} {Γ T:Finset K} {F:P1.FamilyAt 179701 M Γ}
    {A G} (S:Split F T A G) (sub:T⊆Γ) (hi:M.overhead.toNat≤2622)
    (book:Book) (gradeCap offCap:ℕ) (ge:3≤gradeCap)
    (J:Finset (Ideal K1_14_2.Ambient)) (active:∀q∈J,K1_14_2_2.Active q)
    (origins:∀q∈A,∃j∈J,q.asIdeal=j.comap K1_14_2.toJet)
    (deg:K1_14_2_2.mass J 0≤gradeCap) (seed:K1_14_2_2.mass J 1≤book.seedMass)
    (off:S.offEq.natDegree≤offCap) (small:offCap<64) (guard:(2*offCap-1)*book.seedMass<p)
    (j:Fin 2) :
    ∃ t:Inputs book gradeCap offCap,
      t.onDegree=S.onEq.natDegree ∧ t.offDegree=S.offEq.natDegree ∧
      t.onSeed=K1_14_4.seedDegree S.onEq ∧ t.offSeed=K1_14_4.seedDegree S.offEq ∧
      t.axis=KoalaRect.axisDegree S.onEq j ∧ t.onMarks=S.onLabels.card ∧ t.offMarks=S.offLabels.card := by
  obtain ⟨ds,ss⟩:=GraphPartition.measured S J active origins
  have mass:=ss.trans seed
  have g:=ds.trans deg
  have val:K1_14_4.seedDegree S.offEq≤book.seedMass:=by omega
  have actual:=JointMarked.owned_count F (S.offSub.trans sub) hi S.offEq S.offProduct.primitive S.offProduct.separable
    (off.trans_lt small) le_rfl ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 off) _) val).trans_lt guard)
    (GraphPartition.labels_root S).2
  have axis:=Research6966.NearBook.axis_total ((K1_14_4.seedDegree_le_iff S.onEq _).mp le_rfl) j
  exact ⟨⟨S.onEq.natDegree,S.offEq.natDegree,K1_14_4.seedDegree S.onEq,K1_14_4.seedDegree S.offEq,
    KoalaRect.axisDegree S.onEq j,S.onLabels.card,S.offLabels.card,by omega,off,by omega,mass,axis,
    actual.trans (marked_fee off (by omega) ge)⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def excess (b:Book) (gradeCap offCap:ℕ) (lo hi seedMax narrowMax:ℕ)
    (constant ordinate seed axisRate:ℤ) : ℤ :=
  let raw:ℤ:=((if offCap=0 then 0 else coefficient offCap):ℕ)
  let offNet:=max 0 (raw-b.seedCredit)
  let c:=seed-b.seedCredit-offNet
  offNet*b.seedMass+(gradeCap:ℤ)^2+constant+
    (ordinate-b.ordinateCredit)*(if 0≤ordinate-b.ordinateCredit then (hi:ℤ) else lo)+
    max 0 c*seedMax+(max 0 (c+axisRate)-max 0 c)*min (narrowMax:ℤ) seedMax

/-- The integer upper bound used by each terminal decision. The same
statement handles the two-axis case, including a negative net grade coefficient. -/
theorem bound {b:Book} {G off:ℕ} (t:Inputs b G off) (lo hi seedMax axisMax:ℕ)
    (constant ordinate seed axisRate:ℤ)
    (onFee:(t.onMarks:ℤ)≤constant+ordinate*t.onDegree+seed*t.onSeed+axisRate*t.axis)
    (lower:lo≤t.onDegree) (upper:t.onDegree≤hi) (seedLimit:t.onSeed≤seedMax) (axisLimit:t.axis≤axisMax)
    (nonneg:0≤axisRate) :
    (t.onMarks:ℤ)+t.offMarks-b.ordinateCredit*((t.onDegree:ℤ)+t.offDegree)-b.seedCredit*((t.onSeed:ℤ)+t.offSeed) ≤
      excess b G off lo hi seedMax axisMax constant ordinate seed axisRate := by
  let raw:ℕ:=if off=0 then 0 else coefficient off
  have oc:(t.offMarks:ℤ)≤(raw:ℤ)*t.offSeed+(G:ℤ)^2:=by exact_mod_cast t.offCost
  have value:=TerminalLedger.split_cost ((t.onMarks:ℤ)+t.offMarks) t.onMarks t.offMarks t.onDegree t.offDegree
    t.onSeed t.offSeed t.axis lo hi seedMax axisMax b.seedMass b.ordinateCredit b.seedCredit raw ((G:ℤ)^2)
    constant ordinate seed axisRate rfl onFee oc
    ⟨by exact_mod_cast lower,by exact_mod_cast upper,by exact_mod_cast seedLimit,by exact_mod_cast axisLimit,by exact_mod_cast t.axisCap⟩
    (by exact_mod_cast t.seedCap) (by positivity) (by positivity) (by positivity) (by positivity) nonneg
  simpa [excess,raw] using value

end
end Research6969.GraphLedger
end Z6969Source0834

-- Source: Research6969.OrdinaryLedger
section Z6969Source0835
set_option autoImplicit true
namespace Research6969.OrdinaryLedger
open JointLedger (Book)
open K1 (p)

def raw (off:ℕ):ℕ:=if off=0 then 0 else JointLedger.coefficient off
def due (m:Book) (gradeCap off minDegree maxOn maxSeed:ℕ) (whole:Bool) (fixed y seed:ℤ):ℤ:=
  let offNet:=max 0 ((raw off:ℤ)-m.seedCredit)
  let ord:ℤ:=if whole then 0 else m.ordinateCredit
  let full:ℤ:=if whole then (m.ordinateCredit:ℤ)*minDegree else 0
  (m.fee:ℤ)+2*(gradeCap:ℤ)^2+offNet*m.seedMass+fixed-full+
    (y-ord)*(if 0≤y-ord then (maxOn:ℤ) else ((minDegree-off:ℕ):ℤ))+
    max 0 (seed-m.seedCredit-offNet)*maxSeed

theorem counts (m:Book) (gradeCap off minDegree maxOn maxSeed:ℕ) (whole:Bool) (fixed y seed:ℤ)
    {total paid onMarks offMarks onDegree offDegree onSeed offSeed:ℕ}
    (coverage:total≤paid+(onMarks+offMarks)) (prefixBill:paid+m.ordinateCredit*(onDegree+offDegree)+
      m.seedCredit*(onSeed+offSeed)≤m.fee) (small:offDegree≤off) (large:minDegree≤onDegree+offDegree)
    (yCap:onDegree≤maxOn) (vCap:onSeed≤maxSeed) (seedBound:onSeed+offSeed≤m.seedMass)
    (onFee:(onMarks:ℤ)≤(gradeCap:ℤ)^2+fixed+y*onDegree+seed*onSeed)
    (offFee:(offMarks:ℤ)≤(raw off:ℤ)*offSeed+(gradeCap:ℤ)^2):
    (total:ℤ)≤due m gradeCap off minDegree maxOn maxSeed whole fixed y seed := by
  let ord:ℤ:=if whole then 0 else m.ordinateCredit
  let extra:ℤ:=if whole then (m.ordinateCredit:ℤ)*minDegree else 0
  have paid':(paid:ℤ)+ord*((onDegree:ℤ)+offDegree)+m.seedCredit*((onSeed:ℤ)+offSeed)+extra ≤m.fee:=by
    have p:(paid:ℤ)+m.ordinateCredit*((onDegree:ℤ)+offDegree)+m.seedCredit*((onSeed:ℤ)+offSeed)≤m.fee:=by exact_mod_cast prefixBill
    cases whole with
    | false=>simpa [ord,extra] using p
    | true=>
      have h:(m.ordinateCredit:ℤ)*minDegree≤m.ordinateCredit*((onDegree:ℤ)+offDegree):=by exact_mod_cast Nat.mul_le_mul_left m.ordinateCredit large
      simp only [ord,extra,ite_true,zero_mul,add_zero]
      linarith
  have ordN:0≤ord:=by cases whole <;> simp [ord]
  have low:minDegree-off≤onDegree:=by omega
  have z:=TerminalLedger.split_cost ((onMarks:ℤ)+offMarks) onMarks offMarks onDegree offDegree
    onSeed offSeed 0 (minDegree-off:ℕ) maxOn maxSeed 0 m.seedMass ord m.seedCredit (raw off) ((gradeCap:ℤ)^2)
    ((gradeCap:ℤ)^2+fixed) y seed 0 rfl (by simpa using onFee) offFee
    ⟨by exact_mod_cast low,by exact_mod_cast yCap,by exact_mod_cast vCap,le_rfl,by positivity⟩
    (by exact_mod_cast seedBound) (by positivity) (by decide) (by positivity) ordN (by decide)
  simp only [add_zero,sub_self,zero_mul,add_zero] at z
  have total':(total:ℤ)≤paid+((onMarks:ℤ)+offMarks):=by exact_mod_cast coverage
  unfold due
  change (total:ℤ)≤_+_+_+fixed-extra+(y-ord)*(if 0≤y-ord then (maxOn:ℤ) else ((minDegree-off:ℕ):ℤ))+_
  linarith only [paid',z,total']

end Research6969.OrdinaryLedger
end Z6969Source0835

-- Source: Research6969.OffFirst
section Z6969Source0836
set_option autoImplicit true
namespace Research6969.OffFirst
noncomputable section
open K1 (K p)
open K1_14 (Jet Equation Seeds SeedBound FX graphEval atX jetAt)
open K1_14_3 (Surface Parent SeedField ProjectedProduct)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open Finset Polynomial
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

/-- The non-native word tariffs are valid on the exclusive quotient because
a label that is not a root of the global off-graph polynomial has an actual
on-graph parent. Counting the entire specialized off factor first also gives
the exact seed credit of the original full projection. -/
structure Parts {u del} {M:P1.ModelAt 33813 u del} {Γ} (F:P1.FamilyAt 179701 M Γ) (T:Finset K)
    (parents:Finset Surface) (G:Jet) (f H J:Equation) where
  onEq:Equation
  offLabels:Finset K
  onLabels:Finset K
  full_eq:f=J*onEq
  divides:onEq∣H
  nz:onEq≠0
  primitive:onEq.IsPrimitive
  separable:(onEq.map (algebraMap Seeds SeedField)).Separable
  degree:J.natDegree+onEq.natDegree=f.natDegree
  seed:K1_14_4.seedDegree J+K1_14_4.seedDegree onEq=K1_14_4.seedDegree f
  onSub:onLabels⊆T
  offSub:offLabels⊆T
  partition:onLabels.card+offLabels.card=T.card
  onRoots:∀z∈onLabels,(onEq.map (graphEval (M.label z))).eval (atX (F.scalar z))=0
  offRoots:∀z∈offLabels,(J.map (graphEval (M.label z))).eval (atX (F.scalar z))=0
  onSurface:∀z∈onLabels,∃q∈NearBook.owning G parents,GraphPartition.On F q z

theorem parts {u del} {M:P1.ModelAt 33813 u del} {Γ} (F:P1.FamilyAt 179701 M Γ) {T:Finset K}
    (parents:Finset Surface) (G:Jet) {f H J:Equation} (full:JointProjection.Product parents f)
    (on:JointProjection.Product (NearBook.owning G parents) H) (off:JointProjection.Product (NearBook.outside G parents) J)
    (marks:∀z∈T,∃q∈parents,GraphPartition.On F q z) : Nonempty (Parts F T parents G f H J) := by
  classical
  have union:NearBook.outside G parents∪NearBook.owning G parents=parents:=by
    ext q;simp only [NearBook.outside,NearBook.owning,mem_union,mem_filter];tauto
  obtain ⟨Q,eq,dvd,nz,deg,sep⟩:=JointProjection.exclusive off on (union ▸ full)
  let val (z:K):Equation→+*FX:=eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z))
  let B:=T.filter (fun z=>val z J=0)
  let A:=T\B
  have cap:B⊆T:=filter_subset _ _
  have aSub:A⊆T:=sdiff_subset
  have miss z (hz:z∈A):val z J≠0:=fun hit=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨aSub hz,hit⟩)
  have from_mark z (q:Surface) (atQ:GraphPartition.On F q z) (s:Equation) (mem:C s∈q.asIdeal): val z s=0:=by
    simpa only [jetAt,Polynomial.eval₂_C,Polynomial.coe_eval₂RingHom,val] using atQ _ mem
  have root z (hz:z∈A): val z Q=0:=by
    obtain ⟨q,hq,atQ⟩:=marks z (aSub hz)
    have h:=from_mark z q atQ f (full.vanishes hq)
    rw [eq,map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (miss z hz)
  have read (z) (q:Equation):val z q=(q.map (graphEval (M.label z))).eval (atX (F.scalar z)):=by simp [val,Polynomial.eval_map]
  refine ⟨⟨Q,B,A,eq,dvd,nz,(JointProjection.remainder on dvd).1,sep,deg,?_,aSub,cap,card_sdiff_add_card_eq_card cap,
    fun z hz=>(read z Q).symm.trans (root z hz),fun z hz=>(read z J).symm.trans (mem_filter.mp hz).2,?_⟩⟩
  · rw [eq,K1_14_4.seedDegree_mul off.primitive.ne_zero nz]
  · intro z hz
    obtain ⟨q,hq,atQ⟩:=marks z (aSub hz)
    by_cases owner:G∈q.asIdeal
    · exact ⟨q,mem_filter.mpr ⟨hq,owner⟩,atQ⟩
    · exact (miss z hz (from_mark z q atQ J (off.vanishes (mem_filter.mpr ⟨hq,owner⟩)))).elim

end
end Research6969.OffFirst
end Z6969Source0836

-- Source: Research6969.EmbeddingDegree
section Z6969Source0837
set_option autoImplicit true
namespace Research6969.EmbeddingDegree
noncomputable section
open MvPolynomial Filter
open scoped BigOperators Topology

/-- The degree of all of one ordinate and two seeds in the fixed bidegree embedding. -/
theorem ambient {F:Type*} [Field F] {a b:ℕ} (ha:0<a) (hb:0<b) :
    affineDegree (RingHom.ker (bidegreeMap (Fin 2) F a b)) ≤ (3*a*b^2 : ℕ) := by
  let I:=RingHom.ker (bidegreeMap (Fin 2) F a b)
  have dim : (affineHilbertPolynomial I).natDegree=3 := by
    simpa [I,Nat.card_eq_fintype_card] using
      (natDegree_affineHilbertPolynomial_ker_bidegreeMap (σ:=Fin 2) (k:=F) ha hb)
  let c₃ : ℚ := (a:ℚ)*b^2/2
  let c₂ : ℚ := (3*(a:ℚ)*b+b^2)/2
  let c₁ : ℚ := (2*(a:ℚ)+3*b)/2
  let P : Polynomial ℚ := Polynomial.monomial 3 c₃ + Polynomial.monomial 2 c₂ +
    Polynomial.monomial 1 c₁ + 1
  have pd : P.natDegree≤3 := by
    dsimp [P]
    compute_degree
  have coeff : P.coeff 3=c₃ := by
    simp [P,Polynomial.coeff_one]
  have size (N:ℕ) : affineHilbertFunction I N≤(a*N+1)*(b*N+2).choose 2 := by
    rw [show I=(⊥:Ideal (MvPolynomial (Option (Fin 2)) F)).comap (bidegreeMap (Fin 2) F a b) from
      RingHom.ker_eq_comap_bot _]
    apply (affineHilbertFunction_comap_bidegreeMap_le _ a b N).trans
    apply (Submodule.finrank_map_le _ _).trans
    simpa only [finrank_restrictBidegree,Nat.card_eq_fintype_card,Fintype.card_fin] using
      (le_rfl : Module.finrank F (restrictBidegree (Fin 2) F (a*N) (b*N))≤_)
  have evaluated (N:ℕ) : P.eval (N:ℚ)=((a*N+1)*(b*N+2).choose 2:ℕ) := by
    have bin:=Nat.choose_succ_right_eq (b*N+2) 1
    rw [Nat.choose_one_right,show b*N+2-1=b*N+1 from by omega] at bin
    have castBin : (2:ℚ)*((b*N+2).choose 2:ℕ)=((b*N:ℕ)+1:ℚ)*((b*N:ℕ)+2:ℚ) := by
      exact_mod_cast (show 2*(b*N+2).choose 2=(b*N+1)*(b*N+2) by nlinarith only [bin])
    simp only [P,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    dsimp [c₁,c₂,c₃]
    push_cast at castBin ⊢
    linear_combination -((a:ℚ)*N+1)/2*castBin
  have bound:=affineDegree_le_of_eventually_affineHilbertFunction_le dim pd
    (Filter.Eventually.of_forall (fun N=>by rw [evaluated];exact_mod_cast size N))
  rw [coeff] at bound
  calc _ ≤ (Nat.factorial 3:ℚ)*c₃ := bound
    _ = _ := by dsimp [c₃];norm_num;push_cast;ring

end
end Research6969.EmbeddingDegree
end Z6969Source0837

-- Source: Research6969.AmbientWords
section Z6969Source0838
set_option autoImplicit true
namespace Research6969.AmbientWords
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Research6966.NonlinearMarkDegrees (cap)
open MarkedAdaptive (Coordinates price)
open MvPolynomial Finset
open scoped Classical Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds
set_option maxRecDepth 6000

/-- The unrestricted regular-word price in the same fixed embedding used on individual surfaces. -/
theorem count {r u d a:ℕ} (rp:1≤r) (up:0<u) (dp:0<d) (gap:d<a) (possible:a≤Fintype.card I) (tame:d<p)
    (A B:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:cap (fun _=>1) u A) (bz:cap (fun _=>1) u B)
    (W:Finset (Coordinates r u)) (words:Coordinates r u→Polynomial K)
    (params:Coordinates r u→Fin 2→FX) (recv:I→K)
    (original:∀ x∈W,x=monomialPoint (bidegreeExponents (Fin 2) r u)
      (OdeEmbedding.point (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (fixed:∀ x∈W,∀ j,Differential.deriv (params x j)=0)
    (law:∀ x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative =
      evaluate (params x) (atX (words x)) B)
    (regular:∀ x∈W,evaluate (params x) (atX (words x)) A≠0)
    (enough:∀ x∈W,a≤(univ.filter (fun i=>(words x).eval (node i)=recv i)).card) :
    (W.card:ℚ)≤((3*r*u^2:ℕ):ℚ)*price (Fintype.card I) d a^3 := by
  classical
  let M:=bidegreeMap (Fin 2) FX r u
  let Q:=RingHom.ker M
  have prime:Q.IsPrime:=RingHom.ker_isPrime M
  have dim:(affineHilbertPolynomial Q).natDegree=3:=by
    simpa [Q,M,Nat.card_eq_fintype_card] using
      (natDegree_affineHilbertPolynomial_ker_bidegreeMap (k:=FX) (σ:=Fin 2) rp up)
  have tests:=MarkedAdaptive.supplies_tests rp dp gap tame A B ay byDeg az bz W words params recv original
    distinct degree fixed law regular enough
  have nz:1≤price (Fintype.card I) d a:=by
    rw [price,le_div_iff₀ (by exact_mod_cast dp.trans gap : (0:ℚ)<a),one_mul]
    exact_mod_cast (show a≤2*Fintype.card I*d from possible.trans
      ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans (Nat.le_mul_of_pos_right _ dp)))
  have on (x) (hx:x∈W):x∈zeroLocus FX Q:=by
    intro f hf
    rw [original x hx,aeval_monomialPoint,←bidegreeMap_eq_monomialMap r u]
    change M f=0 at hf
    rw [hf,map_zero]
  have result:=AdaptiveIncidence.prime_count W nz tests Q W (fun _ h=>h) on
  rw [dim] at result
  exact result.trans (mul_le_mul_of_nonneg_right (EmbeddingDegree.ambient rp up)
    (pow_nonneg (zero_le_one.trans nz) _))

end
end Research6969.AmbientWords
end Z6969Source0838

-- Source: Research6969.NativeAmbient
section Z6969Source0839
set_option autoImplicit true
namespace Research6969.NativeAmbient
noncomputable section
open K1 (K I p)
open K1_14 (FX L Jet Equation atX seedEmbedding)
open K1_14_3 (SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open NonlinearMarkDegrees (cap)
open NativeSurfaceCount (label label_fixed)
open MarkedAdaptive (Coordinates price)
open Finset Polynomial
open scoped Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxHeartbeats 1100000
set_option maxRecDepth 9500

private theorem total_cap {u:ℕ} {Q:Equation} (bound:∀i,(Q.coeff i).totalDegree≤u):cap (fun _=>1) u Q:=by
  intro i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  rw [←Finsupp.degree_eq_weight_one]
  exact (MvPolynomial.le_totalDegree hm).trans (bound i)

theorem regular {a₀ : P1.Words} {deleted : Finset I} {maxHeight agreement d U:ℕ}
    {M:P1.ModelAt maxHeight a₀ deleted} {Γ T:Finset K} (F:P1.FamilyAt agreement M Γ)
    (sub:T⊆Γ)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree) (up:0<U)
    (hU:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (physical:(131071:ℤ)+M.overhead≤d) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (ode:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (regular:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0) :
    (T.card:ℚ) ≤ ((3*(G.graphDegree-1)*U^2:ℕ):ℚ)*price (Fintype.card I) d agreement^3 := by
  classical
  let r:=G.graphDegree-1
  have rp:1≤r:=by dsimp [r];omega
  have li : Function.Injective M.label := fun x y same=>sub_left_injective (b:=M.shift) same
  let encode (z:K):Coordinates r U:=MvPolynomial.monomialPoint
    (MvPolynomial.bidegreeExponents (Fin 2) r U) (OdeEmbedding.point (label (M.label z)) (atX (F.scalar z)))
  have inject : Function.Injective encode := by
    intro z y same
    have eq:=MvPolynomial.monomialPoint_injective (fun i=>MvPolynomial.single_mem_bidegreeExponents rp up i)
      (show encode z=encode y from same)
    exact li (seedEmbedding.injective (congrFun eq (some 0)))
  let W:=T.image encode
  let back:=Function.invFun encode
  have inverse (z:K):back (encode z)=z:=Function.leftInverse_invFun inject z
  have membership {x} (hx:x∈W) : back x∈T ∧ encode (back x)=x := by
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
    rw [inverse]
    exact ⟨hz,rfl⟩
  have fam {x} (hx:x∈W):back x∈Γ:=sub ((membership hx).1)
  obtain ⟨dy,ny⟩:=NativeGraphMarks.equation_degrees N gp
  have hdeg {x} (hx:x∈W) : (F.scalar (back x)).natDegree≤d := by
    rcases (F.mark _ (fam hx)).scalar_degree with zero|bnd
    · simp [zero]
    · change ((F.scalar (back x)).natDegree:ℤ)≤131071+M.overhead at bnd
      omega
  have counted:=AmbientWords.count rp up dp gap possible tame (den N) (rhs N) dy
    (ny.trans (by dsimp [r];omega)) (total_cap (hU 1)) (total_cap (fun i=>by
      simpa [rhs,coeff_neg] using hU 0 i))
    W (fun x=>F.scalar (back x)) (fun x=>label (M.label (back x))) M.word
    (fun _ hx=>(membership hx).2.symm) (by
      intro x hx y hy eq
      have same:=F.distinct (fam hx) (fam hy) eq
      exact (membership hx).2.symm.trans ((congrArg encode same).trans (membership hy).2))
    (fun _ hx=>hdeg hx) (fun _ _=>label_fixed _)
    (fun _ hx=>ode _ ((membership hx).1)) (fun _ hx=>regular _ (membership hx).1)
    (by
      intro x hx
      let mark:=F.mark _ (fam hx)
      refine mark.bad.agreement.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,mark.scalar_hits i hi⟩)
  rwa [show W.card=T.card from card_image_of_injective _ inject] at counted


theorem round {t r u d:ℕ} (bound:(t:ℚ)≤((3*r*u^2:ℕ):ℚ)*price (Fintype.card I) d 179701^3) :
    t≤3*JointRouted.ordWeight d r*JointRouted.seedWeight d u^2:=by
  let R:=price (Fintype.card I) d 179701
  have z:0≤R:=by unfold R price;positivity
  have xs:R*u≤(JointRouted.seedWeight d u:ℚ):=by
    unfold JointRouted.seedWeight;push_cast
    have cp:=Nat.le_ceil (R*u);linarith
  have ys:R*r≤(JointRouted.ordWeight d r:ℚ):=by
    unfold JointRouted.ordWeight
    let extra:ℚ:=((Fintype.card I-d:ℕ):ℚ)/(179701-d:ℕ)
    have en:0≤extra:=by dsimp [extra];positivity
    have cp:=Nat.le_ceil (R*r+extra)
    push_cast
    linarith
  have squared: (R*u)^2≤(JointRouted.seedWeight d u:ℚ)^2:=by
    rw [pow_two,pow_two];exact mul_le_mul xs xs (by positivity) (by positivity)
  have prod:=mul_le_mul ys squared (sq_nonneg _) (Nat.cast_nonneg _)
  have cmp:(t:ℚ)≤(3:ℚ)*JointRouted.ordWeight d r*(JointRouted.seedWeight d u:ℚ)^2:=by
    push_cast at bound
    change (t:ℚ)≤3*(r:ℚ)*u^2*R^3 at bound
    linarith only [bound,prod]
  exact_mod_cast cmp

end
end Research6969.NativeAmbient
end Z6969Source0839

-- Source: Research6969.BoxEmbedding
section Z6969Source0840
set_option autoImplicit true
namespace Research6969.BoxEmbedding
noncomputable section
open Finset MvPolynomial Module
open scoped BigOperators Pointwise
open Research6966.WordSurfaceInterpolation (rect in_rect rectangle_dimension)
variable {F σ:Type*} [Field F] [Fintype σ] [DecidableEq σ]

def exps (w:σ→ℕ) : Set (σ→₀ℕ) := {m|∀ i,m i≤w i}
instance (w:σ→ℕ) : Finite (exps w) :=
  Finite.of_injective (fun m:exps w=>fun i:σ=>(⟨m.val i,Nat.lt_succ_of_le (m.property i)⟩:Fin (w i+1)))
  (by intro a b h;apply Subtype.ext;ext i;exact congrArg Fin.val (congrFun h i))

theorem singles {w:σ→ℕ} (positive:∀ i,0<w i) (i:σ) : Finsupp.single i 1∈exps w := by
  intro j
  by_cases eq:i=j
  · subst j;simp only [Finsupp.single_eq_same];exact Nat.succ_le_of_lt (positive i)
  · simp [eq]

private theorem lift_monomial (w:σ→ℕ) (m:σ→₀ℕ) (k:ℕ) (fits:∀ i,m i≤w i*k) :
    ∃ q:MvPolynomial (exps w) F, q.totalDegree≤k ∧ monomialMap F (exps w) q=monomial m 1 := by
  classical
  induction k generalizing m with
  | zero =>
    have zero:m=0:=by ext i;simpa using fits i
    exact ⟨1,by simp,by simp [zero]⟩
  | succ k ih =>
    let first:σ→₀ℕ:=Finsupp.equivFunOnFinite.symm (fun j=>min (m j) (w j))
    have small : ∀ i,(m-first) i≤w i*k := by
      intro i
      have h:=fits i
      rw [Nat.mul_succ] at h
      change m i-min (m i) (w i)≤_
      omega
    obtain ⟨q,hq,img⟩:=ih (m-first) small
    let j:exps w:=⟨first,fun i=>min_le_right (m i) (w i)⟩
    have split : first+(m-first)=m := by
      ext i;change min (m i) (w i)+(m i-min (m i) (w i))=m i;omega
    refine ⟨MvPolynomial.X j*q,(totalDegree_mul _ _).trans ?_,?_⟩
    · rw [totalDegree_X];omega
    · rw [map_mul,img,monomialMap_X,monomial_mul_monomial,one_mul]
      exact congrArg (fun v=>monomial v (1:F)) split

theorem exists_lift (w:σ→ℕ) (k:ℕ) (f:MvPolynomial σ F)
    (bounds:∀ j,f.degreeOf j≤w j*k) :
    ∃ q:MvPolynomial (exps w) F, q.totalDegree≤k ∧ monomialMap F (exps w) q=f := by
  classical
  have get (m:f.support) := lift_monomial (F:=F) w m.val k
    (fun i=> (MvPolynomial.degreeOf_le_iff.mp (bounds i)) _ m.property)
  choose q deg im using get
  refine ⟨∑ m:f.support,C (f.coeff m.val)*q m,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add];exact deg i)
  · simp only [map_sum,map_mul,monomialMap,aeval_C,algebraMap_eq] at im ⊢
    simp_rw [im,C_mul_monomial,mul_one]
    rw [Finset.sum_coe_sort f.support (fun m=>monomial m (f.coeff m))]
    exact f.support_sum_monomial_coeff

private theorem axes_nsmul (w:σ→ℕ) (k:ℕ) {m:σ→₀ℕ} (hm:m∈k • exps w) :
    ∀ j,m j≤w j*k := by
  induction k generalizing m with
  | zero =>
    have eq:m=0:=by simpa using hm
    simp [eq]
  | succ k ih =>
    rw [succ_nsmul] at hm
    obtain ⟨u,hu,v,hv,rfl⟩:=Set.mem_add.mp hm
    intro j
    rw [Finsupp.add_apply,Nat.mul_succ]
    exact Nat.add_le_add (ih hu j) (hv j)

def imageRect (J:Ideal (MvPolynomial σ F)) (w:σ→ℕ) :=
  (rect σ F w).map (Ideal.Quotient.mkₐ F J).toLinearMap

instance (J:Ideal (MvPolynomial σ F)) (w:σ→ℕ) : Module.Finite F (imageRect J w) := by
  unfold imageRect
  infer_instance

theorem hilbert_le (J:Ideal (MvPolynomial σ F)) (w:σ→ℕ) (k:ℕ) :
    affineHilbertFunction (J.comap (monomialMap F (exps w))) k ≤ finrank F (imageRect J (fun j=>w j*k)) := by
  let g:=Ideal.quotientMapₐ J (monomialMap F (exps w)) le_rfl
  let L : quotientDegreeLE (J.comap (monomialMap F (exps w))) k →ₗ[F] imageRect J (fun j=>w j*k) :=
    (g.toLinearMap.domRestrict _).codRestrict _ (fun x=>by
      obtain ⟨q,deg,eq⟩:=mem_quotientDegreeLE.mp x.property
      rw [LinearMap.domRestrict_apply,AlgHom.toLinearMap_apply,←eq]
      refine ⟨monomialMap F (exps w) q,?_,rfl⟩
      apply in_rect.mpr
      intro j
      apply degreeOf_le_iff.mpr
      intro e he
      have h:=monomialMap_mem_restrictSupport_nsmul (R:=F) (S:=exps w)
        (show 0∈exps w from fun _=>Nat.zero_le _) deg
      exact axes_nsmul w k (h he) j)
  exact LinearMap.finrank_le_finrank_of_injective (f:=L)
    (fun x y h=>Subtype.ext (Ideal.quotientMap_injective (congrArg Subtype.val h)))

theorem box_difference (H:MvPolynomial σ F) (hn:H≠0) (v cap:σ→ℕ)
    (bounds:∀ j,H.degreeOf j≤v j) (room:∀ j,v j≤cap j) :
    finrank F (imageRect (Ideal.span {H}) cap) + ∏ j,(cap j-v j+1) ≤ ∏ j,(cap j+1) := by
  let V:=rect σ F cap
  let U:=rect σ F (fun j=>cap j-v j)
  let p:V→ₗ[F](MvPolynomial σ F ⧸ Ideal.span {H}):=(Ideal.Quotient.mkₐ F _).toLinearMap.domRestrict V
  let mul:U→ₗ[F]V:=((LinearMap.mulLeft F H).domRestrict U).codRestrict V (fun x=>by
    apply in_rect.mpr
    intro j
    exact (degreeOf_mul_le j H x.val).trans ((Nat.add_le_add (bounds j)
      (in_rect.mp x.property j)).trans (by have:=room j;omega)))
  have inject:Function.Injective mul:=fun x y eq=>Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val eq))
  have subset:mul.range≤p.ker:=by
    rintro x ⟨q,rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have rank:=p.finrank_range_add_finrank_ker
  have lower:finrank F U ≤finrank F p.ker:=(LinearMap.finrank_range_of_inj inject).symm.trans_le (Submodule.finrank_mono subset)
  have equal:p.range=imageRect (Ideal.span {H}) cap:=LinearMap.range_domRestrict ..
  rw [equal] at rank
  simp only [U,V,rectangle_dimension] at lower rank
  omega

end
end Research6969.BoxEmbedding
end Z6969Source0840

-- Source: Research6969.EmbeddedCount
section Z6969Source0841
set_option autoImplicit true
namespace Research6969.EmbeddedCount
noncomputable section
open MvPolynomial Finset
open scoped BigOperators Classical
variable {F σ τ ι:Type*} [Field F] [Finite σ] [Finite τ]

/-- The dimension induction on all components of a projected hypersurface. -/
theorem hypersurface (φ:MvPolynomial σ F →ₐ[F] MvPolynomial τ F) (onto:Function.Surjective φ)
    (h:MvPolynomial τ F) (nz:h≠0) {d:ℕ} (arity:Nat.card τ=d+1)
    {D R:ℚ} (bound:affineDegree ((Ideal.span {h}).comap φ)≤D) (one:1≤R)
    (W:Finset (σ→F)) (tests:AdaptiveIncidence.Tests (ι:=ι) W R)
    (on:∀ x∈W,x∈zeroLocus F ((Ideal.span {h}).comap φ)) :
    (W.card:ℚ)≤D*R^d := by
  classical
  let J:Ideal (MvPolynomial τ F):=Ideal.span {h}
  let K:=J.comap φ
  by_cases ht:J=⊤
  · have empty:W=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx':x∈zeroLocus F K:=on x hx
      have zero:=hx' (1:MvPolynomial σ F) (by simp [K,ht])
      simpa using zero
    rw [empty,card_empty,Nat.cast_zero]
    exact mul_nonneg ((affineDegree_nonneg _).trans bound) (pow_nonneg (zero_le_one.trans one) d)
  have dim:(affineHilbertPolynomial K).natDegree=d := by
    have t:=natDegree_affineHilbertPolynomial_comap_span_singleton_add_one_of_surjective φ onto nz ht
    change (affineHilbertPolynomial K).natDegree+1=Nat.card τ at t
    omega
  have full:=sum_affineDegree_minimalPrimes_comap_span_singleton_le_of_surjective φ onto h
  apply card_le_mul_pow_of_forall_mem_zeroLocus K.minimalPrimesFinset
    (fun Q hQ => (natDegree_affineHilbertPolynomial_le_of_le (Ideal.mem_minimalPrimesFinset.mp hQ).le).trans_eq dim)
    (full.trans bound) one W
  · intro x hx
    obtain ⟨Q,hQ,yes⟩:=exists_retainedMinimalPrime_of_mem_zeroLocus K 1 x (on x hx) (by simp)
    exact ⟨Q,Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,yes⟩
  · intro Q hQ
    have : Q.IsPrime:=(Ideal.mem_minimalPrimesFinset.mp hQ).isPrime
    rw [K1_11.ncard_inter_filter]
    exact AdaptiveIncidence.prime_count W one tests Q _ (filter_subset _ _) (fun _ hx=>(mem_filter.mp hx).2)

end
end Research6969.EmbeddedCount
end Z6969Source0841

-- Source: Research6969.OneSeed
section Z6969Source0842
set_option autoImplicit true
namespace Research6969.OneSeed
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open Research6966 Research6966.NonlinearMarkRows Research6966.NonlinearMarkDegrees
open MvPolynomial Finset
open scoped BigOperators Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

private theorem degree_one (m:Fin 1→₀ℕ) : m.degree=m 0 := by
  change m.sum (fun _ n=>n)=m 0
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_one]

def widths (r u:ℕ) (v:Option (Fin 1)):=v.elim r (fun _=>u)

private theorem exponents (r u:ℕ) :
    BoxEmbedding.exps (widths r u)=bidegreeExponents (Fin 1) r u := by
  ext m
  rw [mem_bidegreeExponents,degree_one]
  constructor
  · intro h
    exact ⟨h none,h (some 0)⟩
  · rintro ⟨hy,hs⟩ i
    cases i with
    | none=>exact hy
    | some i=>fin_cases i;exact hs

private theorem lift (r u k:ℕ) (H:MvPolynomial (Option (Fin 1)) FX)
    (fits:H∈restrictBidegree (Fin 1) FX (r*k) (u*k)) :
    ∃ Q:MvPolynomial (bidegreeExponents (Fin 1) r u) FX,
    Q.totalDegree≤k ∧ monomialMap FX (bidegreeExponents (Fin 1) r u) Q=H := by
  rw [←exponents]
  apply BoxEmbedding.exists_lift
  intro i
  apply degreeOf_le_iff.mpr
  intro m hm
  have ⟨a,b⟩:=mem_restrictBidegree.mp fits m hm
  rw [degree_one] at b
  cases i with
  | none=>exact a
  | some i=>fin_cases i;exact b

abbrev Coordinates (r u:ℕ):=bidegreeExponents (Fin 1) r u→FX

theorem tests {r u d a:ℕ} (rp:0<r) (dp:0<d) (gap:d<a) (tame:d<p)
    (A B:Eqn (Fin 1) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:cap (fun _=>1) u A) (bz:cap (fun _=>1) u B)
    (W:Finset (Coordinates r u)) (words:Coordinates r u→Polynomial K)
    (params:Coordinates r u→Fin 1→FX) (received:I→K)
    (original:∀x∈W,x=monomialPoint (bidegreeExponents (Fin 1) r u) (OdeEmbedding.point (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀x∈W,(words x).natDegree≤d)
    (fixed:∀x∈W,∀j,Differential.deriv (params x j)=0)
    (law:∀x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative=evaluate (params x) (atX (words x)) B)
    (regular:∀x∈W,evaluate (params x) (atX (words x)) A≠0)
    (enough:∀x∈W,a≤(univ.filter fun i=>(words x).eval (node i)=received i).card) :
    AdaptiveIncidence.Tests (ι:=I) W (MarkedAdaptive.price (Fintype.card I) d a) := by
  apply MarkedAdaptive.supplies_from_nodes dp gap W words received distinct degree enough
  intro sites t short td i
  obtain ⟨Q,ord,axes,detect⟩:=ShortenedOdeRows.exists_test sites received d t short (td.trans_lt tame) rp A B ay byDeg i
  have hy:(2*t-1)*r+1≤r*max 1 (2*t):=by
    cases t with
    | zero=>simpa using (show 1≤r by omega)
    | succ t=>
      rw [max_eq_right (by omega:1≤2*(t+1)),Nat.mul_comm r]
      calc _ ≤ (2*(t+1)-1)*r+r := by omega
           _ = _ := by rw [←Nat.succ_mul];exact congrArg (fun n=>n*r) (by omega)
  have hu:(2*t-1)*u≤u*max 1 (2*t):=
    (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (le_max_right 1 (2*t)))).trans_eq (Nat.mul_comm ..)
  obtain ⟨cut,fee,eq⟩:=lift r u (max 1 (2*t)) (OdeEmbedding.poly Q)
    (mem_restrictBidegree_mono (OdeEmbedding.poly_bound ord (axes _ _ az bz)) hy hu)
  refine ⟨cut,fee,?_⟩
  intro x hx common
  conv_lhs => rw [original x hx,aeval_monomialPoint,eq,OdeEmbedding.evaluate_poly]
  exact detect _ _ (fixed x hx) (degree x hx) common (law x hx) (regular x hx)

theorem curve {r u g v:ℕ} (rp:0<r) (up:0<u) (H:Eqn (Fin 1) FX) (hn:H≠0)
    (hy:H.natDegree≤g) (hz:cap (fun _=>1) v H)
    (W:Finset (Coordinates r u)) (ys:Coordinates r u→FX) (seeds:Coordinates r u→Fin 1→FX)
    (original:∀x∈W,x=monomialPoint (bidegreeExponents (Fin 1) r u) (OdeEmbedding.point (seeds x) (ys x)))
    (zero:∀x∈W,evaluate (seeds x) (ys x) H=0) {R:ℚ} (one:1≤R) (cuts:AdaptiveIncidence.Tests (ι:=I) W R) :
    (W.card:ℚ)≤((g*u+r*v:ℕ):ℚ)*R := by
  let h:=OdeEmbedding.poly H
  have nz:h≠0:=fun eq=>hn ((optionEquivLeft FX (Fin 1)).symm.injective (by simpa [h,OdeEmbedding.poly] using eq))
  have fee:=affineDegree_comap_bidegreeMap_span_singleton_le rp up nz (OdeEmbedding.poly_bound hy hz)
  have total:=EmbeddedCount.hypersurface (bidegreeMap (Fin 1) FX r u) (bidegreeMap_surjective rp up) h nz
    (by simp [Nat.card_eq_fintype_card]:Nat.card (Option (Fin 1))=1+1) fee one W cuts (by
      intro x hx f hf
      rw [original x hx,aeval_monomialPoint,←bidegreeMap_eq_monomialMap r u]
      have owned : Ideal.span {h}≤RingHom.ker (aeval (R:=FX) (OdeEmbedding.point (seeds x) (ys x))) :=
        (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ((OdeEmbedding.evaluate_poly H ..).trans (zero x hx)))
      exact RingHom.mem_ker.mp (owned hf))
  simpa [Nat.card_eq_fintype_card,Nat.mul_comm v r] using total


/-- The complete one-seed plane pays two incidences per unit of the two
Taylor degrees. This also covers a surface depending on the discarded seed. -/
theorem ambient_degree {r u:ℕ} (rp:0<r) (up:0<u) :
    affineDegree (RingHom.ker (bidegreeMap (Fin 1) FX r u))≤((2*r*u:ℕ):ℚ) := by
  let J:=RingHom.ker (bidegreeMap (Fin 1) FX r u)
  have dim:(affineHilbertPolynomial J).natDegree=2:=by
    simpa [J,Nat.card_eq_fintype_card] using (natDegree_affineHilbertPolynomial_ker_bidegreeMap (σ:=Fin 1) (k:=FX) rp up)
  let c:ℚ:=(r:ℚ)*u
  let P:Polynomial ℚ:=Polynomial.monomial 2 c+Polynomial.monomial 1 ((r:ℚ)+u)+1
  have pd:P.natDegree≤2:=by dsimp [P];compute_degree
  have pc:P.coeff 2=c:=by simp [P,Polynomial.coeff_one]
  have size (N:ℕ):affineHilbertFunction J N≤(r*N+1)*(u*N+1):=by
    rw [show J=(⊥:Ideal (MvPolynomial (Option (Fin 1)) FX)).comap (bidegreeMap (Fin 1) FX r u) from rfl]
    apply (affineHilbertFunction_comap_bidegreeMap_le _ _ _ _).trans
    apply (Submodule.finrank_map_le _ _).trans
    simp [finrank_restrictBidegree,Nat.card_eq_fintype_card]
  have evaluated (N:ℕ):P.eval (N:ℚ)=(((r*N+1)*(u*N+1):ℕ):ℚ):=by
    simp only [P,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_one]
    dsimp [c]
    push_cast
    ring
  have bound:=affineDegree_le_of_eventually_affineHilbertFunction_le dim pd
    (Filter.Eventually.of_forall (fun N=>by rw [evaluated];exact_mod_cast size N))
  rw [pc] at bound
  simpa [c,Nat.factorial,mul_assoc] using bound

theorem plane {r u:ℕ} (rp:0<r) (up:0<u) (W:Finset (Coordinates r u))
    (ys:Coordinates r u→FX) (seeds:Coordinates r u→Fin 1→FX)
    (original:∀x∈W,x=monomialPoint (bidegreeExponents (Fin 1) r u) (OdeEmbedding.point (seeds x) (ys x)))
    {R:ℚ} (one:1≤R) (cuts:AdaptiveIncidence.Tests (ι:=I) W R) :
    (W.card:ℚ)≤((2*r*u:ℕ):ℚ)*R^2 := by
  let J:=RingHom.ker (bidegreeMap (Fin 1) FX r u)
  have on (x) (hx:x∈W):x∈zeroLocus FX J:=by
    intro f hf
    rw [original x hx,aeval_monomialPoint,←bidegreeMap_eq_monomialMap r u,RingHom.mem_ker.mp hf,map_zero]
  have dim:(affineHilbertPolynomial J).natDegree=2:=by
    simpa [J,Nat.card_eq_fintype_card] using (natDegree_affineHilbertPolynomial_ker_bidegreeMap (σ:=Fin 1) (k:=FX) rp up)
  have : J.IsPrime:=RingHom.ker_isPrime _
  have total:=AdaptiveIncidence.prime_count W one cuts J W (fun _ x=>x) on
  rw [dim] at total
  exact total.trans (mul_le_mul_of_nonneg_right (ambient_degree rp up) (sq_nonneg _))

end
end Research6969.OneSeed
end Z6969Source0842

-- Source: Research6969.OneSeedSpecialization
section Z6969Source0843
set_option autoImplicit true
namespace Research6969.OneSeed
noncomputable section
open K1 (K I p)
open K1_14 (FX atX)
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Research6966.NonlinearMarkDegrees (cap)
open MvPolynomial Finset
open scoped Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

def fold (P:Eqn (Fin 2) FX):Eqn (Fin 1) FX :=
  P.map (MvPolynomial.rename (fun _:Fin 2=>(0:Fin 1))).toRingHom

def supportedOn (j:Fin 2) (P:Eqn (Fin 2) FX):Prop :=
  ∀ n k, k≠j → (P.coeff n).degreeOf k=0

theorem restored (j:Fin 2) (P:Eqn (Fin 2) FX) (support:supportedOn j P) :
    (fold P).map (MvPolynomial.rename (fun _:Fin 1=>j)).toRingHom=P := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map,fold,Polynomial.coeff_map]
  let f: MvPolynomial (Fin 2) FX →+* MvPolynomial (Fin 2) FX :=
    (MvPolynomial.rename (fun _:Fin 1=>j)).toRingHom.comp (MvPolynomial.rename (fun _:Fin 2=>(0:Fin 1))).toRingHom
  change f (P.coeff n)=(RingHom.id _) (P.coeff n)
  apply MvPolynomial.hom_congr_vars (p₁:=P.coeff n) (p₂:=P.coeff n) (by ext c;simp [f]) _ rfl
  intro k hk _
  have same:k=j:=by
    by_contra ne
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hk) (support n k ne)
  subst k
  simp [f]

theorem eval_fold (j:Fin 2) (P:Eqn (Fin 2) FX) (support:supportedOn j P) (z:Fin 2→FX) (y:FX) :
    evaluate (fun _:Fin 1=>z j) y (fold P)=evaluate z y P := by
  conv_rhs=>rw [←restored j P support]
  change _=Polynomial.eval₂ _ y (Polynomial.map _ _)
  rw [Polynomial.eval₂_map]
  have maps:(MvPolynomial.eval z).comp (MvPolynomial.rename (fun _:Fin 1=>j)).toRingHom =
      MvPolynomial.eval (fun _:Fin 1=>z j):=by ext <;>simp
  rw [maps]
  rfl

theorem fold_cap {j:Fin 2} {P:Eqn (Fin 2) FX} {u:ℕ} (support:supportedOn j P)
    (active:∀n,(P.coeff n).degreeOf j≤u) : cap (fun _=>1) u (fold P) := by
  intro n
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  have bd:(P.coeff n).totalDegree≤u:=by
    apply Finset.sup_le
    intro v hv
    have other (k:Fin 2) (ne:k≠j) : v k=0:=
      Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_le_iff.mp (le_of_eq (support n k ne))) _ hv)
    have one: v.degree=v j:=by
      change v.sum (fun _ n=>n)=v j
      rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two]
      fin_cases j
      · simp [other 1 (by decide)]
      · simp [other 0 (by decide)]
    change v.degree≤u
    rw [one]
    exact MvPolynomial.degreeOf_le_iff.mp (active n) _ hv
  have all:((fold P).coeff n).totalDegree≤u:=by
    rw [fold,Polynomial.coeff_map]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans bd
  have v:= (MvPolynomial.le_totalDegree hm).trans all
  simpa [Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum] using v

theorem fold_ne {j:Fin 2} {P:Eqn (Fin 2) FX} (support:supportedOn j P) (hn:P≠0) : fold P≠0 := by
  intro eq
  exact hn ((restored j P support).symm.trans (by rw [eq,Polynomial.map_zero]))

end
end Research6969.OneSeed
end Z6969Source0843

-- Source: Research6969.OneSeedNative
section Z6969Source0844
set_option autoImplicit true
namespace Research6969.OneSeed
noncomputable section
open K1 (K I p)
open K1_14 (FX atX)
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Research6966.NonlinearMarkDegrees (cap)
open MvPolynomial Finset
open scoped Differential Classical BigOperators
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds
set_option maxHeartbeats 1200000

/-- A genuine marked word is encoded using only its ordinate and the
single seed coordinate present in its differential equation. -/
theorem native_at {u₀:P1.Words} {del:Finset I} {height a d r U g v:ℕ}
    {M:P1.ModelAt height u₀ del} {Γ T:Finset K} (F:P1.FamilyAt a M Γ) (subset:T⊆Γ)
    (param:K→Fin 2→FX) (fixed:∀ z i,Differential.deriv (param z i)=0)
    (j:Fin 2) (rp:0<r) (up:0<U) (dp:0<d) (gap:d<a) (possible:a≤Fintype.card I) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (sa:supportedOn j A) (sb:supportedOn j B)
    (az:∀i,(A.coeff i).degreeOf j≤U) (bz:∀i,(B.coeff i).degreeOf j≤U)
    (hn:H≠0) (hy:H.natDegree≤g) (hz:∀i,(H.coeff i).degreeOf j≤v)
    (degree:∀ z∈T,(F.scalar z).natDegree≤d)
    (law:∀ z∈T,evaluate (param z) (atX (F.scalar z)) A * atX (F.scalar z).derivative=
      evaluate (param z) (atX (F.scalar z)) B)
    (regular:∀ z∈T,evaluate (param z) (atX (F.scalar z)) A≠0)
    (surface:∀ z∈T,evaluate (param z) (atX (F.scalar z)) H=0) :
    let R:=MarkedAdaptive.price (Fintype.card I) d a
    (T.card:ℚ) ≤ if supportedOn j H then ((g*U+r*v:ℕ):ℚ)*R else ((2*r*U:ℕ):ℚ)*R^2 := by
  classical
  let val (z:K):Fin 1→FX:=fun _=>param z j
  let encode (z:K):Coordinates r U:=monomialPoint (bidegreeExponents (Fin 1) r U) (OdeEmbedding.point (val z) (atX (F.scalar z)))
  have inj:Set.InjOn encode (T:Set K):=by
    intro x hx y hy eq
    have h:=monomialPoint_injective (fun i=>single_mem_bidegreeExponents rp up i) (show encode x=encode y from eq)
    exact F.distinct (subset hx) (subset hy) (K1_14_3.scalar_atX_injective (congrFun h none))
  let W:=T.image encode
  let back (x:Coordinates r U):K:=if h:x∈W then Classical.choose (mem_image.mp h) else 0
  have recover (x) (hx:x∈W):back x∈T ∧ encode (back x)=x:=by
    dsimp [back]
    rw [dif_pos hx]
    exact Classical.choose_spec (mem_image.mp hx)
  let words (x:Coordinates r U) := F.scalar (back x)
  let params (x:Coordinates r U):=val (back x)
  have original x (hx:x∈W):
      x=monomialPoint (bidegreeExponents (Fin 1) r U) (OdeEmbedding.point (params x) (atX (words x))) :=
    (recover x hx).2.symm
  have cuts:=tests rp dp gap tame (fold A) (fold B) (Polynomial.natDegree_map_le.trans ay)
    (Polynomial.natDegree_map_le.trans byDeg) (fold_cap sa az) (fold_cap sb bz) W words params M.word original
    (by intro x hx y hy eq
        have eq':back x=back y:=F.distinct (subset (recover x hx).1) (subset (recover y hy).1) eq
        exact (recover x hx).2.symm.trans ((congrArg encode eq').trans (recover y hy).2))
    (fun x hx=>degree _ (recover x hx).1)
    (fun _ _ _=>fixed _ _) (by
      intro x hx
      have e:=law _ (recover x hx).1
      rw [←eval_fold j A sa,←eval_fold j B sb] at e
      exact e) (by
      intro x hx
      have e:=regular _ (recover x hx).1
      rw [←eval_fold j A sa] at e
      exact e) (by
      intro x hx
      let mark:=F.mark _ (subset (recover x hx).1)
      refine mark.bad.agreement.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,mark.scalar_hits i hi⟩)
  have one:1≤MarkedAdaptive.price (Fintype.card I) d a:=by
    rw [MarkedAdaptive.price,le_div_iff₀ (by exact_mod_cast dp.trans gap : (0:ℚ)<a),one_mul]
    exact_mod_cast (show a≤2*Fintype.card I*d from possible.trans
      ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans (Nat.le_mul_of_pos_right _ dp)))
  rw [←show W.card=T.card from card_image_of_injOn inj]
  split_ifs with sh
  · apply curve rp up (fold H) (fold_ne sh hn) (Polynomial.natDegree_map_le.trans hy) (fold_cap sh hz)
      W (fun x=>atX (words x)) params original _ one cuts
    intro x hx
    have e:=surface _ (recover x hx).1
    rw [←eval_fold j H sh] at e
    exact e
  · exact plane rp up W (fun x=>atX (words x)) params original one cuts

theorem native {u₀:P1.Words} {del:Finset I} {height a d r U g v:ℕ}
    {M:P1.ModelAt height u₀ del} {Γ T:Finset K} (F:P1.FamilyAt a M Γ) (subset:T⊆Γ)
    (j:Fin 2) (rp:0<r) (up:0<U) (dp:0<d) (gap:d<a) (possible:a≤Fintype.card I) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (sa:supportedOn j A) (sb:supportedOn j B)
    (az:∀i,(A.coeff i).degreeOf j≤U) (bz:∀i,(B.coeff i).degreeOf j≤U)
    (hn:H≠0) (hy:H.natDegree≤g) (hz:∀i,(H.coeff i).degreeOf j≤v)
    (degree:∀ z∈T,(F.scalar z).natDegree≤d)
    (law:∀ z∈T,evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) A * atX (F.scalar z).derivative=
      evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) B)
    (regular:∀ z∈T,evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) A≠0)
    (surface:∀ z∈T,evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) H=0) :
    let R:=MarkedAdaptive.price (Fintype.card I) d a
    (T.card:ℚ) ≤ if supportedOn j H then ((g*U+r*v:ℕ):ℚ)*R else ((2*r*U:ℕ):ℚ)*R^2 :=
  native_at F subset (fun z=>NativeSurfaceCount.label (M.label z)) (fun z=>NativeSurfaceCount.label_fixed _) j
    rp up dp gap possible tame A B H ay byDeg sa sb az bz hn hy hz degree law regular surface

end
end Research6969.OneSeed
end Z6969Source0844

end Merged_Z6969Pack0635

-- merged module Z6969Pack0636
section Merged_Z6969Pack0636

set_option Elab.async false

-- Source: Research6969.ZeroSeeds
section Z6969Source0845
set_option autoImplicit true
namespace Research6969.ZeroSeeds
noncomputable section
open K1 (I K p)
open K1_14 (FX atX)
open OneSeed
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Finset MvPolynomial
open scoped Classical Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500

def coefficients (P:Eqn (Fin 2) FX):Polynomial FX:=P.map (eval (fun _=>0))

theorem source_eq (P:Eqn (Fin 2) FX) (empty:∀i,(P.coeff i).totalDegree=0) :
    (coefficients P).map MvPolynomial.C=P := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map,coefficients,Polynomial.coeff_map]
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (empty n),MvPolynomial.eval_C]

theorem read (P:Eqn (Fin 2) FX) (empty:∀i,(P.coeff i).totalDegree=0) (z:Fin 2→FX) (y:FX) :
    evaluate z y P=(coefficients P).eval y := by
  conv_lhs=>rw [←source_eq P empty]
  change Polynomial.eval₂ _ y ((coefficients P).map _)=_
  rw [Polynomial.eval₂_map]
  have h:(MvPolynomial.eval z).comp (MvPolynomial.C:FX→+*MvPolynomial (Fin 2) FX) = RingHom.id _:=by ext;simp
  rw [h,Polynomial.eval₂_id]

private theorem supported (P:Eqn (Fin 2) FX) (empty:∀i,(P.coeff i).totalDegree=0) (j:Fin 2):supportedOn j P := by
  intro n k _
  exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_le_totalDegree _ _).trans_eq (empty n))

/-- When the differential equation has no seed, every regular word lies
on the dummy zero-seed line. Its point count costs only the ordinate degree. -/
theorem line {u del} {M:P1.ModelAt 33813 u del} {Γ T:Finset K} (F:P1.FamilyAt 179701 M Γ) (sub:T⊆Γ)
    {r d:ℕ} (rp:0<r) (dp:0<d) (gap:d<179701) (tame:d<p)
    (A B:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:∀i,(A.coeff i).totalDegree=0) (bz:∀i,(B.coeff i).totalDegree=0)
    (degree:∀z∈T,(F.scalar z).natDegree≤d)
    (laws:∀z∈T,let ev:=evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z))
      (ev A*atX (F.scalar z).derivative=ev B) ∧ ev A≠0) :
    (T.card:ℚ)≤(r:ℚ)*MarkedAdaptive.price (Fintype.card I) d 179701 := by
  let H:Eqn (Fin 2) FX:=Polynomial.C (MvPolynomial.X 0)
  have hm:supportedOn 0 H:=by
    intro n k hk
    cases n with
    | zero=>simp [H,MvPolynomial.degreeOf_X,Ne.symm hk,hk]
    | succ n=>simp [H]
  have hv (i:ℕ):(H.coeff i).degreeOf 0≤1:=by
    cases i <;>simp [H,MvPolynomial.degreeOf_X]
  have size:179701≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
  have pair (z) (hz:z∈T):
      evaluate (fun _=>0) (atX (F.scalar z)) A * atX (F.scalar z).derivative =
        evaluate (fun _=>0) (atX (F.scalar z)) B ∧ evaluate (fun _=>0) (atX (F.scalar z)) A≠0:=by
    simpa only [read A az,read B bz] using laws z hz
  have bound:=OneSeed.native_at F sub (fun _ _=>0) (fun _ _=>map_zero _) 0 rp (by decide : 0<1)
    dp gap size tame A B H ay byDeg (supported A az 0) (supported B bz 0)
    (fun i=>((MvPolynomial.degreeOf_le_totalDegree _ _).trans_eq (az i)).trans (by decide:0≤1))
    (fun i=>((MvPolynomial.degreeOf_le_totalDegree _ _).trans_eq (bz i)).trans (by decide:0≤1))
    (show H≠0 by simp [H]) (show H.natDegree≤0 by simp [H]) hv degree
    (fun z hz=>(pair z hz).1) (fun z hz=>(pair z hz).2)
    (fun z _=>by simp [H,evaluate])
  simpa [hm] using bound

/-- A seed-independent retained equation has at most its degree many
distinct marked words, regardless of the number of labels. -/
theorem roots {u del} {M:P1.ModelAt 33813 u del} {Γ T:Finset K} (F:P1.FamilyAt 179701 M Γ)
    (sub:T⊆Γ) (H:Eqn (Fin 2) FX) (hn:H≠0) (empty:∀i,(H.coeff i).totalDegree=0)
    (hits:∀z∈T,evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) H=0) : T.card≤H.natDegree:=by
  classical
  have nz:coefficients H≠0:=fun zero=>hn ((source_eq H empty).symm.trans (by rw [zero,Polynomial.map_zero]))
  have inject:Set.InjOn (fun z=>atX (F.scalar z)) (T:Set K):=
    K1_14_3.scalar_atX_injective.comp_injOn (F.distinct.mono sub)
  rw [←card_image_of_injOn inject]
  apply (Polynomial.card_le_degree_of_subset_roots (p:=coefficients H) ?_).trans Polynomial.natDegree_map_le
  rintro x hx
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
  exact (Polynomial.mem_roots nz).mpr ((read H empty _ _).symm.trans (hits z hz))

end
end Research6969.ZeroSeeds
end Z6969Source0845

-- Source: Research6969.NodeBudget
section Z6969Source0846
set_option autoImplicit true
namespace Research6969.NodeBudget
open K1 (K I p)
open K1_14 (Jet L jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open Research6966
open Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

abbrev A:ℕ:=179701
abbrev n:ℕ:=262144
def num (d u:ℕ):ℕ:=(n-A)*((2*d-1)*u)+(A-d)
def linePrice (d u:ℕ):ℕ:=num d u^2/(A-d)^2
def singular (u:ℕ):ℕ:=3*(u+p*u)
def votes (h w:ℕ):ℕ:=A-(w-(131071-h-1))

theorem line_mono {x y u:ℕ} (le:x≤y) (gap:y<A) : linePrice x u≤linePrice y u:=by
  have small:0<A-y:=by omega
  have db:A-y≤A-x:=Nat.sub_le_sub_left le _
  have big:0<A-x:=small.trans_le db
  have coeff:(n-A)*((2*x-1)*u)≤(n-A)*((2*y-1)*u):=Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 le) 1))
  have frac:num x u*(A-y)≤num y u*(A-x):=by
    have l:=Nat.mul_le_mul coeff db
    unfold num;rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm (A-x) (A-y)]
    exact Nat.add_le_add_right l _
  have sq:=Nat.pow_le_pow_left frac 2
  rw [Nat.mul_pow,Nat.mul_pow] at sq
  have div:linePrice x u*(A-x)^2≤(num x u)^2:=Nat.div_mul_le_self .. 
  apply (Nat.le_div_iff_mul_le (pow_pos small _)).mpr
  apply Nat.le_of_mul_le_mul_right (c:=(A-x)^2) _ (pow_pos big _)
  calc (linePrice x u*(A-y)^2)*(A-x)^2=(linePrice x u*(A-x)^2)*(A-y)^2:=by ring
       _≤num x u^2*(A-y)^2:=Nat.mul_le_mul_right _ div
       _≤_:=sq

def Valid (last u cutoff fee:ℕ):Prop:=
  0<votes last (cutoff-1) ∧ singular u≤fee ∧ n*linePrice (131071+last) u≤(fee-singular u)*votes last (cutoff-1)

instance (last u cutoff fee:ℕ):Decidable (Valid last u cutoff fee):=by unfold Valid;infer_instance

theorem from_votes {last h u cutoff fee count wt:ℕ} (hi:h≤last) (legal:131071+last<A)
    (below:wt<cutoff) (ok:Valid last u cutoff fee)
    (bound:count*votes h wt≤singular u*votes h wt+n*linePrice (131071+h) u) : count≤fee:=by
  obtain ⟨vp,safe,price⟩:=ok
  have fit:votes last (cutoff-1)≤votes h wt:=by unfold votes;omega
  have per:=line_mono (u:=u) (Nat.add_le_add_left hi 131071) legal
  have rhs:n*linePrice (131071+h) u≤(fee-singular u)*votes h wt:=
    (Nat.mul_le_mul_left n per).trans (price.trans (Nat.mul_le_mul_left _ fit))
  apply Nat.le_of_mul_le_mul_right (c:=votes h wt) _ (vp.trans_le fit)
  exact bound.trans ((Nat.add_le_add_left rhs _).trans_eq (by rw [←Nat.add_mul,Nat.add_sub_of_le safe]))

theorem family {u del} {M:P1.ModelAt 33813 u del} {Γ T:Finset K} (F:P1.FamilyAt A M Γ) (sub:T⊆Γ)
    {h last width cutoff fee:ℕ} (hEq:h=M.overhead.toNat) (hp:0<h) (hi:h≤last) (lastFit:last≤2622)
    {D:PoleData h} {Crt:CRTLift D} {G:Jet} (phys:HelperPhysicalModel.Model Crt G) (prime:Prime G)
    (slope:G.natDegree=1) (quad:K1_14_2_2_2_1.jetDegree G=2) (char:3*width<p)
    (cap:∀j i,((G.coeff j).coeff i).totalDegree≤width)
    (nodes:∀ i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)) (belongs:∀z∈T,jetAt G (M.label z) (F.scalar z)=0)
    (low:RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw<cutoff) (ok:Valid last width cutoff fee): T.card≤fee:=by
  have hl:h≤131070:=by omega
  have primeCap:131071+h<p:=by change 131071+h<2130706433;omega
  have lastA:131071+last<A:=by change 131071+last<179701;omega
  have physical:131071+M.overhead≤(131071+h:ℕ):=by omega
  have priced:=PhysicalHelperTariff.price F sub hp hl phys prime slope quad width (131071+h) cap char
    physical le_rfl primeCap (by omega) nodes res belongs
  rw [show Fintype.card I=n from Fintype.card_fin (2^18)] at priced
  exact from_votes hi lastA low ok priced

end Research6969.NodeBudget
end Z6969Source0846

-- Source: Research6969.WordRates
section Z6969Source0847
set_option autoImplicit true
namespace Research6969.WordRates
noncomputable section
open K1 (K I p)
open K1_14 (FX Equation Jet atX jetAt)
open K1_14_3 (SeedField)
open Research6966
open Research6966.NativeGraphExceptional (den rhs)
open Research6966.NonlinearMarkRows (evaluate)
open NativeSurfaceCount (label)
open Finset Polynomial
open scoped Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 9500
set_option maxHeartbeats 1600000

variable {u del} {M:P1.ModelAt 33813 u del} {Γ T:Finset K} (F:P1.FamilyAt 179701 M Γ)
variable {G:Pade.Row SeedField} (N:Research6966.PadeNativeQuotient.Native G)

abbrev ev (z:K):Equation→+*FX:=evaluate (label (M.label z)) (atX (F.scalar z))
def regular (z:K):Prop:=ev F z (den N)≠0
def law (z:K):Prop:=ev F z (den N)*atX (F.scalar z).derivative=ev F z (rhs N)

theorem good (gp:G.primitive) {width:ℕ} (cap:∀j i,((N.poly.coeff j).coeff i).totalDegree≤width)
    (char:(2*G.graphDegree-1)*width<p) (laws:∀z∈T,law F N z) :
    ∃S:Finset K,S⊆T ∧ (∀z∈S,regular F N z) ∧ T.card≤(2*G.graphDegree-1)*((p+1)*width)+S.card:=by
  classical
  let bad:=T.filter (fun z=>ev F z (den N)=0)
  have id:Function.Injective M.label:=fun _ _ e=>sub_left_inj.mp e
  have charge:=NativeGraphExceptional.singular_count N gp (fun _=>width)
    (fun j i z=>(MvPolynomial.degreeOf_le_totalDegree ..).trans (cap j i)) char bad _ id.injOn
    (fun z=>atX (F.scalar z)) (fun z h=>(mem_filter.mp h).2) (by
      intro z hz;have e:=laws z (mem_filter.mp hz).1
      change ev F z (den N)*atX (F.scalar z).derivative=ev F z (rhs N) at e
      rw [(mem_filter.mp hz).2,zero_mul] at e;exact e.symm)
  have badBound:bad.card≤(2*G.graphDegree-1)*((p+1)*width):=by
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_comm width] using charge
  have club:(T\bad).card+bad.card=T.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
  exact ⟨T\bad,sdiff_subset,fun z hz zero=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,zero⟩),by omega⟩

private theorem degree {d:ℕ} (phys:131071+M.overhead≤(d:ℤ)) (sub:T⊆Γ) {z:K} (hz:z∈T):(F.scalar z).natDegree≤d:=by
  rcases (F.mark z (sub hz)).scalar_degree with zero|bound
  · simp [zero]
  · change ((F.scalar z).natDegree:ℤ)≤131071+M.overhead at bound;omega

theorem constant_regular {d:ℕ} (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    (empty:∀j i,((N.poly.coeff j).coeff i).totalDegree≤0) (sub:T⊆Γ) (phys:131071+M.overhead≤(d:ℤ))
    (dp:0<d) (gap:d<179701) (tame:d<p) (laws:∀z∈T,law F N z) (reg:∀z∈T,regular F N z) :
    T.card≤JointRouted.ordWeight d (G.graphDegree-1):=by
  obtain ⟨ord,rh⟩:=NativeGraphMarks.equation_degrees N gp
  have raw:=ZeroSeeds.line F sub (by omega:0<G.graphDegree-1) dp gap tame (den N) (rhs N) ord
    (rh.trans (by omega)) (fun i=>Nat.eq_zero_of_le_zero (empty 1 i))
    (fun i=>by simpa only [rhs,coeff_neg,MvPolynomial.totalDegree_neg] using Nat.eq_zero_of_le_zero (empty 0 i))
    (fun _ hz=>degree F phys sub hz) (fun z hz=>⟨laws z hz,reg z hz⟩)
  let R:=MarkedAdaptive.price (Fintype.card I) d 179701
  have ceil:=Nat.le_ceil (R*(G.graphDegree-1:ℕ)+((Fintype.card I-d:ℕ):ℚ)/(179701-d:ℕ))
  have extra:(0:ℚ)≤((Fintype.card I-d:ℕ):ℚ)/(179701-d:ℕ):=by positivity
  have bound:(T.card:ℚ)≤(JointRouted.ordWeight d (G.graphDegree-1):ℚ):=by
    change (T.card:ℚ)≤((G.graphDegree-1:ℕ):ℚ)*R at raw
    unfold JointRouted.ordWeight
    change (T.card:ℚ)≤((⌈R*(G.graphDegree-1:ℕ)+((Fintype.card I-d:ℕ):ℚ)/(179701-d:ℕ)⌉₊+4:ℕ):ℚ)
    push_cast;linarith
  exact_mod_cast bound

theorem ambient {d width:ℕ} (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    (cap:∀j i,((N.poly.coeff j).coeff i).totalDegree≤width) (char:(2*G.graphDegree-1)*width<p)
    (sub:T⊆Γ) (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179701) (tame:d<p)
    (laws:∀z∈T,law F N z) :
    T.card≤(2*G.graphDegree-1)*((p+1)*width)+3*JointRouted.ordWeight d (G.graphDegree-1)*JointRouted.seedWeight d width^2:=by
  obtain ⟨S,part,good,split⟩:=good F N gp cap char laws
  apply split.trans
  apply Nat.add_le_add_left
  by_cases zero:width=0
  · subst width
    have word:=constant_regular F N gp nonlinear cap (part.trans sub) phys dp gap tame
      (fun z hz=>laws z (part hz)) good
    rw [show JointRouted.seedWeight d 0=4 by simp [JointRouted.seedWeight]]
    exact word.trans ((Nat.le_mul_of_pos_left _ (by decide:0<3)).trans (Nat.le_mul_of_pos_right _ (by decide:0<4^2)))
  · have fit:179701≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
    exact NativeAmbient.round (NativeAmbient.regular F (part.trans sub) N gp nonlinear (Nat.pos_of_ne_zero zero)
      cap phys dp gap fit tame (fun z hz=>laws z (part hz)) good)

theorem on_surface {d width:ℕ} (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    (cap:∀j i,((N.poly.coeff j).coeff i).totalDegree≤width) (char:(2*G.graphDegree-1)*width<p)
    (sub:T⊆Γ) (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179701) (tame:d<p)
    {H:Equation} (hn:H≠0) (laws:∀z∈T,law F N z) (roots:∀z∈T,ev F z H=0) :
    T.card≤(2*G.graphDegree-1)*((p+1)*width)+H.natDegree*JointRouted.seedWeight d width^2+
      2*K1_14_4.seedDegree H*JointRouted.seedWeight d width*JointRouted.ordWeight d (G.graphDegree-1) := by
  by_cases zero:width=0
  · subst width
    rw [Nat.mul_zero,Nat.mul_zero,Nat.zero_add,show JointRouted.seedWeight d 0=4 by simp [JointRouted.seedWeight]]
    by_cases s0:K1_14_4.seedDegree H=0
    · have m:=ZeroSeeds.roots F sub H hn (fun i=>Nat.eq_zero_of_le_zero ((K1_14_4.seedDegree_le_iff ..).mp s0.le i)) roots
      simp only [s0,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
      exact m.trans (Nat.le_mul_of_pos_right _ (by decide))
    · obtain ⟨S,part,reg,split⟩:=good F N gp cap char laws
      have n:=constant_regular F N gp nonlinear cap (part.trans sub) phys dp gap tame (fun z hz=>laws z (part hz)) reg
      simp only [Nat.mul_zero,Nat.zero_add] at split
      exact (split.trans n).trans ((Nat.le_mul_of_pos_left _ (show 0<2*K1_14_4.seedDegree H*4 by positivity)).trans (Nat.le_add_left ..))
  · have fit:179701≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
    exact NativeSurfaceCount.round_price (NativeSurfaceCount.price_equation F sub hn N gp nonlinear (Nat.pos_of_ne_zero zero)
      cap ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) char phys dp gap fit tame laws roots)

end
end Research6969.WordRates
end Z6969Source0847

-- Source: Research6969.OrdinaryGeometry
section Z6969Source0848
set_option autoImplicit true
namespace Research6969.OrdinaryGeometry
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation atX jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField Surface ProjectedProduct)
open Lower6960
open Far6969RescueGeometry (Model Family OnSurface)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open JointLedger (Book)
open Finset Polynomial
open scoped Classical Differential
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat} {Crt:CRTLift D}
variable {m:Book} {gc:ℕ} (P:Prefix6969Early.Packet F Crt m.fee m.ordinateCredit m.seedCredit gc m.seedMass)
abbrev remaining:=Γ\P.paid

theorem remaining_marks : ∀z∈remaining P,∃q∈P.parents,OnSurface F q z :=
  fun z hz=>(P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2

variable {G:Pade.Row SeedField} (N:Native G) {H J:Equation}
variable (S:OffFirst.Parts F (remaining P) P.parents N.poly P.projected H J)

theorem owners:NativeAffineRows.Owned F S.onLabels (NearBook.owning N.poly P.parents) N:=by
  intro z hz
  obtain ⟨q,hq,atQ⟩:=S.onSurface z hz
  exact ⟨q,hq,(mem_filter.mp hq).2,atQ⟩

theorem laws (gp:G.primitive):∀z∈S.onLabels,WordRates.law F N z :=
  fun z hz=>by obtain ⟨_,_,hit,atQ⟩:=owners P N S z hz;exact NativeGraphMarks.mark_law N gp hit atQ

theorem invoice (hi:M.overhead.toNat≤2622) (degreeCap:3≤gc) (moff:JointProjection.Product (NearBook.outside N.poly P.parents) J)
    {off minG maxOn maxSeed:ℕ} (offDeg:J.natDegree≤off) (tiny:off<64) (safe:(2*off-1)*m.seedMass<p)
    (lower:minG≤P.projected.natDegree) (gd:S.onEq.natDegree≤maxOn) (seed:K1_14_4.seedDegree S.onEq≤maxSeed)
    (mode:Bool) (fixed y z:ℤ)
    (onCost:(S.onLabels.card:ℤ)≤(gc:ℤ)^2+fixed+y*S.onEq.natDegree+z*K1_14_4.seedDegree S.onEq):
    (Γ.card:ℤ)≤OrdinaryLedger.due m gc off minG maxOn maxSeed mode fixed y z := by
  let v:=K1_14_4.seedDegree J
  have cap:v≤m.seedMass:=((Nat.le_add_right ..).trans_eq S.seed).trans P.seed_cap
  have pay:=JointMarked.owned_count F (S.offSub.trans sdiff_subset) hi J moff.primitive moff.separable
    (offDeg.trans_lt tiny) le_rfl ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 offDeg) _) cap).trans_lt safe)
    S.offRoots
  have tail:=pay.trans (GraphLedger.marked_fee offDeg ((Nat.le_add_right ..).trans (S.degree.le.trans P.degree_cap)) degreeCap)
  have total:Γ.card≤P.paid.card+(S.onLabels.card+S.offLabels.card):=by
    rw [S.partition,Nat.add_comm]
    exact card_le_card_sdiff_add_card
  have prefixPaid:P.paid.card+m.ordinateCredit*(S.onEq.natDegree+J.natDegree)+
      m.seedCredit*(K1_14_4.seedDegree S.onEq+v)≤m.fee:=by
    rw [Nat.add_comm S.onEq.natDegree,S.degree]
    change _+m.seedCredit*(K1_14_4.seedDegree S.onEq+K1_14_4.seedDegree J)≤m.fee
    rw [Nat.add_comm (K1_14_4.seedDegree S.onEq),S.seed]
    exact P.bill
  have ground:minG≤S.onEq.natDegree+J.natDegree:=by rw [Nat.add_comm,S.degree];exact lower
  have seedCap:K1_14_4.seedDegree S.onEq+v≤m.seedMass:=by
    rw [Nat.add_comm];exact S.seed.le.trans P.seed_cap
  exact OrdinaryLedger.counts m gc off minG maxOn maxSeed mode fixed y z total prefixPaid offDeg ground gd seed seedCap
    onCost (by exact_mod_cast tail)

end
end Research6969.OrdinaryGeometry
end Z6969Source0848

-- Source: Research6969.TotalSeedWitness
section Z6969Source0849
set_option autoImplicit true
namespace Research6969.TotalSeedWitness
noncomputable section
open Polynomial Finset
open K1_14 (Jet Equation Shape L SeedBound)
open K1_14_4 (seedView seedDegree seedDegree_le_iff seedDegree_pow)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField Surface Parent)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open scoped BigOperators Classical

theorem cleared_bound (A B:Equation) (Q:Jet) (J U u:ℕ)
    (ay:SeedBound A u) (byDeg:SeedBound B u) (degree:Q.natDegree≤J)
    (caps:∀ j,SeedBound (Q.coeff j) U) :
    seedDegree (TerminalProjection.cleared A B Q J)≤U+J*u := by
  have a: (seedView A).totalDegree≤u:=(seedDegree_le_iff ..).mpr ay
  have b: (seedView B).totalDegree≤u:=(seedDegree_le_iff ..).mpr byDeg
  unfold seedDegree TerminalProjection.cleared
  rw [Polynomial.sum_def,map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  have bound:j≤J:=(le_natDegree_of_mem_supp j hj).trans degree
  have row:(seedView (Q.coeff j)).totalDegree≤U:=(seedDegree_le_iff ..).mpr (caps j)
  rw [map_mul,map_mul,map_pow,map_pow]
  calc _ ≤ ((seedView (Q.coeff j)).totalDegree+(seedView B^j).totalDegree)+
        (seedView A^(J-j)).totalDegree :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _)
    _ ≤ (U+j*u)+(J-j)*u :=
      Nat.add_le_add (Nat.add_le_add row ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ b)))
        ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ a))
    _ = _ := by rw [Nat.add_assoc,←Nat.add_mul,Nat.add_sub_of_le bound]

/-- A triangular test controls the total degree across the two seeds on
the very same native projected product used in all the other tests. -/
theorem triangular {h agreement r top:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive)
    (phys:HelperPhysicalModel.Model Crt N.poly) {parents:Finset Surface} {H:Equation}
    (chosen:NativeWitnessBank.witnessed N parents H) (bank:P1_7.Bank) {envelope:Shape}
    (u:ℕ) (seeded:K1_14_2.UsesSeed N.poly) (char:bank.shape.U<K1.p) (charB:bank.shape.B<K1.p)
    {L0 lower:ℕ} (physical:L0≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (ulo:lower≤K1_14_2_2_2_1.seedDegree N.poly) (uhi:∀ j,SeedBound (N.poly.coeff j) u)
    (wide:bank.shape.B*(131071-h)≤top) (pos:0<top)
    (nodes:P1_7_1.nodeRows bank.shape=bank.nodeRows)
    (pole:P1_7_1.groupedPoleMoment bank.shape.B bank.shape.J≤bank.poleMoment)
    (surplus:P1_7.debit h bank + ∑ W∈range top,HelperAvoidance.debitAt bank.shape h top W
      G.graphDegree 1 L0 (HelperAvoidance.triSlots bank.shape.U lower) <
      K1_14.triangle bank.shape.U*K1_14.shapeSum bank.shape (fun q j=>top+j-q*(131071-h)))
    (cut:top-1+2*h*r<bank.shape.m*agreement) (fits:TerminalBanks.inside bank.shape envelope)
    (small:r+1<K1.p) (geo:∀ q∈parents,Parent q) (pass:∀ q∈parents,TerminalBanks.Pass Crt word agreement envelope q) :
    (r+1)*seedDegree H≤bank.shape.U+bank.shape.J*u := by
  have nd:=NativeGraphMarks.slope_degree N gp
  obtain ⟨Q,mem,avoid⟩:=HelperAvoidance.triangle_avoiding hp hl Crt word bank phys (NativeWitnessBank.irreducible N gp)
    (by omega) seeded char (HelperWeightCap.native_degree N gp).ge nd.ge physical ulo charB pos wide nodes pole surplus
  have qn:Q≠0:=fun eq=>avoid (eq ▸ dvd_zero _)
  have coeff (j i:ℕ) (nz:(Q.coeff j).coeff i≠0):=
    K1_14_1.evaluated_shape Crt word mem j i nz
  have cap:Q.natDegree≤bank.shape.J := by
    have z : (Q.coeff Q.natDegree).coeff Q.leadingCoeff.natDegree≠0 := by
      rw [Polynomial.coeff_natDegree,Polynomial.coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr qn)
    exact (coeff _ _ z).2.1
  have qs (j):SeedBound (Q.coeff j) bank.shape.U:=by
    intro i
    by_cases nz:(Q.coeff j).coeff i=0
    · simp [nz]
    · exact (coeff j i nz).2.2
  let _:=UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Equation)
  let _:=UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
  have eq:=NativeProjectedWitness.graph_eq N gp
  have nz:=TerminalProjection.integral_nonzero_of_avoids (den N) (rhs N) Q bank.shape.J cap
    (NativeGraphExceptional.den_ne N gp) (eq ▸ N.primitive) (eq ▸ avoid)
  have div:=chosen.2 Q bank.shape.J (r+1) cap (fun q hq=>TerminalBanks.retained_order
    Crt word (geo q hq) (pass q hq) fits small cut mem)
  have le:=MvPolynomial.totalDegree_le_of_dvd_of_isDomain (map_dvd seedView div)
    ((map_ne_zero_iff _ seedView.injective).mpr nz)
  change seedDegree (H^(r+1))≤seedDegree (TerminalProjection.cleared _ _ Q _) at le
  rw [seedDegree_pow chosen.1.primitive.ne_zero] at le
  exact le.trans (cleared_bound (den N) (rhs N) Q _ _ _ (uhi 1)
    (fun i=>by simpa [rhs,coeff_neg] using uhi 0 i) cap qs)

end
end Research6969.TotalSeedWitness
end Z6969Source0849

-- Source: Research6969.TerminalWitness
section Z6969Source0850
set_option autoImplicit true
namespace Research6969.TerminalWitness
noncomputable section
open Research6966
open Finset
open K1_14 (L Shape Equation SeedBound)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent SeedField)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree)
open PhysicalWindow (Request Triangular Rectangle Cover agreement)
open PadeNativeQuotient (Native)
open HelperAvoidance (debitAt rectSlots)
open HelperWindowIntervals (box axis)
open HelperWindowNative (orient)
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

structure Fits (b:Request) (first last:ℕ) (env:Shape):Prop where
  rank:P3_7_1.BankOK b.bank
  shape:TerminalBanks.inside b.shape env
  narrow:b.shape.J<131071-last
  slope:b.slope=1
  seedChar:b.shape.U<K1.p
  order:b.reserve+1<K1.p
  push:2*b.reserve≤b.shape.B
  wide:Lower6960.HelperSource.WidthGuard b.bank agreement first b.reserve

private theorem room {b:Request} {first last h:ℕ} {env:Shape} (fit:Fits b first last env)
    (lo:first≤h) (hi:h≤131070) :
    b.shape.B*(131071-h)≤b.top h ∧ 0<b.top h ∧ b.top h-1+2*h*b.reserve<b.shape.m*agreement := by
  have v:=Lower6960.HelperSource.width_at_height b.bank agreement first h b.reserve lo (by omega) fit.push fit.wide
  change b.shape.B*(131071-h)<b.top h at v
  have nt:0<b.top h:=(Nat.zero_le _).trans_lt v
  refine ⟨v.le,nt,?_⟩
  change 0<b.shape.m*agreement-2*h*b.reserve at nt
  change b.shape.m*agreement-2*h*b.reserve-1+2*h*b.reserve<b.shape.m*agreement
  omega

theorem triangular {b:Request} {first last h:ℕ} {env:Shape} (fits:Fits b first last env) {ends:List ℕ}
    (checked:Cover (Triangular b) last first ends) (lo:first≤h) (hi:h≤last) (pos:0<h) (legal:h≤131070)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L) {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive)
    (phys:HelperPhysicalModel.Model Crt N.poly) {S:Finset Surface} {H:Equation} (project:NativeWitnessBank.witnessed N S H)
    (degree:G.graphDegree=b.jet) (seeded:UsesSeed N.poly)
    (physical:b.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (low:b.seed≤seedDegree N.poly) {u:ℕ} (high:∀j,SeedBound (N.poly.coeff j) u)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement env q) :
    (b.reserve+1)*H.natDegree≤b.shape.B+(G.graphDegree-1)*b.shape.J ∧
    (b.reserve+1)*K1_14_4.seedDegree H≤b.shape.U+b.shape.J*u := by
  obtain ⟨l,r,lh,hr,rt,cert⟩:=PhysicalWindow.covered checked lo hi
  have s:=PhysicalWindow.triangle_positive b pos lh hr (fits.narrow.trans_le (Nat.sub_le_sub_left rt _))
    (fits.slope ▸ Nat.zero_lt_one) cert
  rw [←degree,fits.slope] at s
  obtain ⟨wide,nt,cut⟩:=room fits lo legal
  have axisHigh (j i:ℕ) (z:Fin 2):((N.poly.coeff j).coeff i).degreeOf z≤u:=
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans (high j i)
  have d:=NativeWitnessBank.triangular pos legal Crt word N gp phys project b.bank (fun _=>u) seeded
    fits.seedChar fits.rank.moment.2 physical low axisHigh wide nt fits.rank.nodes fits.rank.moment.1
    s cut fits.shape fits.order geo pass
  exact ⟨d.1,TotalSeedWitness.triangular pos legal Crt word N gp phys project b.bank u seeded fits.seedChar
    fits.rank.moment.2 physical low high wide nt fits.rank.nodes fits.rank.moment.1 s cut fits.shape fits.order geo pass⟩

private theorem area_orient (narrow : Fin 2) (U : Fin 2 → ℕ) :
    KoalaRect.area (orient narrow U) = KoalaRect.area U := by
  fin_cases narrow
  · change (U 1+1)*(U 0+1) = (U 0+1)*(U 1+1)
    exact Nat.mul_comm _ _
  · rfl

private theorem sum_orient (narrow : Fin 2) (U : Fin 2 → ℕ) :
    orient narrow U 0+orient narrow U 1 = U 0+U 1 := by
  fin_cases narrow
  · change U 1+U 0=U 0+U 1
    exact Nat.add_comm _ _
  · rfl

private theorem slots_orient (narrow : Fin 2) (U d : Fin 2 → ℕ) :
    rectSlots (orient narrow U) (orient narrow d) = rectSlots U d := by
  funext k
  have fit : (∀ z,k*orient narrow d z ≤ orient narrow U z) ↔ (∀ z,k*d z ≤ U z) := by
    fin_cases narrow
    · constructor <;> intro h z <;> fin_cases z
      · exact h 1
      · exact h 0
      · exact h 1
      · exact h 0
    · constructor <;> intro h z <;> fin_cases z
      · exact h 0
      · exact h 1
      · exact h 0
      · exact h 1
  unfold rectSlots
  by_cases room : ∀ z,k*d z ≤ U z
  · rw [ite_eq_left (fit.mpr room),ite_eq_left room]
    have eq : (fun z => orient narrow U z-k*orient narrow d z) =
        orient narrow (fun z => U z-k*d z) := by
      funext z
      by_cases same : z=narrow <;> simp only [orient,same,ite_true,ite_false]
    rw [eq,area_orient]
  · rw [ite_eq_right (fun h => room (fit.mp h)),ite_eq_right room]


theorem rectangle {b:Request} {first last h v:ℕ} {env:Shape} (fits:Fits b first last env) {ends:List ℕ}
    (checked:Cover (Rectangle b v) last first ends) (vfit:v≤b.shape.U)
    (lo:first≤h) (hi:h≤last) (pos:0<h) (legal:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {S:Finset Surface} {H:Equation} (project:NativeWitnessBank.witnessed N S H)
    (degree:G.graphDegree=b.jet) (seeded:UsesSeed N.poly)
    (physical:b.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (j:Fin 2) (low:b.seed≤PadeNativeQuotient.axis N.poly j) (width:Fin 2→ℕ)
    (high:∀ k i z,((N.poly.coeff k).coeff i).degreeOf z≤width z)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement env q) :
    (b.reserve+1)*H.natDegree≤b.shape.B+(G.graphDegree-1)*b.shape.J ∧
    (b.reserve+1)*KoalaRect.axisDegree H j≤v+b.shape.J*width j := by
  obtain ⟨l,r,lh,hr,rt,cert⟩:=PhysicalWindow.covered checked lo hi
  have s:=PhysicalWindow.rectangle_positive b v pos lh hr (fits.narrow.trans_le (Nat.sub_le_sub_left rt _))
    (fits.slope ▸ Nat.zero_lt_one) cert
  rw [←degree,fits.slope] at s
  obtain ⟨wide,nt,cut⟩:=room fits lo legal
  let U:=orient j (box b.shape.U v)
  let lower:=orient j (axis b.seed)
  have slots:U 0+U 1≤b.shape.U:=by
    dsimp only [U];rw [sum_orient];change b.shape.U-v+v≤b.shape.U;rw [Nat.sub_add_cancel vfit]
  have low' z:lower z≤PadeNativeQuotient.axis N.poly z:=by
    by_cases eq:z=j
    · subst z;simpa [lower,orient,axis] using low
    · simp [lower,orient,axis,eq]
  have cost:KoalaRect.rectDebit h b.bank.nodeRows b.bank.poleMoment U+
      (∑ W∈range (b.top h),debitAt b.shape h (b.top h) W G.graphDegree 1 b.weight (rectSlots U lower)) <
      KoalaRect.area U*K1_14.shapeSum b.shape (fun q k=>b.top h+k-q*(131071-h)):=by
    dsimp only [U,lower]
    rw [KoalaRect.rectDebit,area_orient,sum_orient,slots_orient]
    exact s
  have d:=NativeWitnessBank.rectangle pos legal Crt word N gp phys project U lower width seeded
    fits.seedChar fits.rank.moment.2 physical low' high slots wide nt fits.rank.nodes.le fits.rank.moment.1
    cost cut fits.shape fits.order geo pass
  exact ⟨d.1,by simpa [U,orient,box] using d.2 j⟩

end
end Research6969.TerminalWitness
end Z6969Source0850

end Merged_Z6969Pack0636

-- merged module R6966ProofNearTerminalGeometry
section Merged_R6966ProofNearTerminalGeometry

set_option Elab.async false

namespace Research6966.NearTerminal
open Finset Polynomial
open K1 (p I)
open K1_14 (Jet Equation L)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (seedDegree seedDegree_le)
open K1_14_3 (Surface Parent ProjectedProduct SeedField SeedClosure)
open PadeNativeQuotient (Native axis axis_le)

open NearBook

open scoped Polynomial Classical
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

theorem axis_seed (P : Jet) (z : Fin 2) : axis P z≤seedDegree P :=
  (axis_le ..).mpr (fun j i=>
    (MvPolynomial.degreeOf_le_totalDegree ..).trans ((seedDegree_le P _).mp le_rfl j i))

theorem seeded_of_positive {P : Jet} (pos : 0<seedDegree P) : K1_14_2.UsesSeed P := by
  unfold K1_14_2.UsesSeed
  by_contra! none
  exact (Nat.not_le_of_lt pos) ((seedDegree_le P 0).mpr none)



























































































end
end Research6966.NearTerminal

end Merged_R6966ProofNearTerminalGeometry
