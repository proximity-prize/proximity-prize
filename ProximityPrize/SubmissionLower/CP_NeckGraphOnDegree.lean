import ProximityPrize.SubmissionLower.CP_NeckRescueQuart
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.CP_CubicHelperBand07
import ProximityPrize.SubmissionLower.CP_MidJoinStockLedger
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.CP_Batch_CubicHelperFree_1e15e2c3575bdc46
set_option Elab.async false

-- merge9 module CP_NeckRescueHigher
section Merged_CP_NeckRescueHigher

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
namespace Checkpoint.NeckRescue.Higher
open Checkpoint.MidJoinStockWindow
open Lower6960.EarlyJoinRescue (Plan)
open Checkpoint.LightPacket (Pricing)

private def row0 : Request := ⟨⟨⟨420,586,129,12355⟩,2279474462720,3319794917⟩,0,5,1,643689,1⟩
private theorem rank0 : P3_7_1.BankOK row0.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row0.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row0.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row0.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 586 129 3319794917 (by decide) (by decide +kernel)
private theorem covers0 : Cover (Triangular row0) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row1 : Request := ⟨⟨⟨420,586,129,13899⟩,2279474462720,3319794917⟩,1,5,1,643689,1⟩
private theorem rank1 : P3_7_1.BankOK row1.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row1.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row1.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row1.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 586 129 3319794917 (by decide) (by decide +kernel)
private theorem covers1 : Cover (Triangular row1) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row2 : Request := ⟨⟨⟨420,586,129,17590⟩,2279474462720,3319794917⟩,2,5,1,643689,1⟩
private theorem rank2 : P3_7_1.BankOK row2.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row2.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row2.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row2.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 586 129 3319794917 (by decide) (by decide +kernel)
private theorem covers2 : Cover (Triangular row2) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row3 : Request := ⟨⟨⟨420,586,129,19788⟩,2279474462720,3319794917⟩,3,5,1,643689,1⟩
private theorem rank3 : P3_7_1.BankOK row3.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row3.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row3.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row3.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 586 129 3319794917 (by decide) (by decide +kernel)
private theorem covers3 : Cover (Triangular row3) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row4 : Request := ⟨⟨⟨460,641,143,19788⟩,3019150196736,4796167620⟩,4,5,1,643689,1⟩
private theorem rank4 : P3_7_1.BankOK row4.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row4.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (460-2*143) 143=6*3019150196736 := by decide +kernel
    change 6*P1_7_1.nodeRows row4.bank.shape = 262144*P1_7_1_2.sixPerNode (460-2*143) 143 at h
    change P1_7_1.nodeRows row4.bank.shape = 3019150196736
    omega
  · exact ZPoleFast.certified_of_fast 641 143 4796167620 (by decide) (by decide +kernel)
private theorem covers4 : Cover (Triangular row4) 2333 2329 [2329, 2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row5 : Request := ⟨⟨⟨600,833,181,17590⟩,6533936840704,13362428343⟩,4,5,1,643689,1⟩
private theorem rank5 : P3_7_1.BankOK row5.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row5.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*181) 181=6*6533936840704 := by decide +kernel
    change 6*P1_7_1.nodeRows row5.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*181) 181 at h
    change P1_7_1.nodeRows row5.bank.shape = 6533936840704
    omega
  · exact ZPoleFast.certified_of_fast 833 181 13362428343 (by decide) (by decide +kernel)
private theorem covers5 : Cover (Triangular row5) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row6 : Request := ⟨⟨⟨600,837,184,19788⟩,6615717642240,13743840558⟩,6,5,1,643689,1⟩
private theorem rank6 : P3_7_1.BankOK row6.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row6.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row6.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row6.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers6 : Cover (Triangular row6) 2333 2329 [2330, 2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row7 : Request := ⟨⟨⟨600,837,184,22261⟩,6615717642240,13743840558⟩,7,5,1,643689,1⟩
private theorem rank7 : P3_7_1.BankOK row7.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row7.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row7.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row7.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers7 : Cover (Triangular row7) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row8 : Request := ⟨⟨⟨750,1042,227,25043⟩,12773446123520,32716945490⟩,10,5,1,643689,1⟩
private theorem rank8 : P3_7_1.BankOK row8.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row8.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (750-2*227) 227=6*12773446123520 := by decide +kernel
    change 6*P1_7_1.nodeRows row8.bank.shape = 262144*P1_7_1_2.sixPerNode (750-2*227) 227 at h
    change P1_7_1.nodeRows row8.bank.shape = 12773446123520
    omega
  · exact ZPoleFast.certified_of_fast 1042 227 32716945490 (by decide) (by decide +kernel)
private theorem covers8 : Cover (Triangular row8) 2333 2329 [2331, 2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row9 : Request := ⟨⟨⟨800,1116,245,31694⟩,15634922209280,43283555522⟩,13,5,1,643689,1⟩
private theorem rank9 : P3_7_1.BankOK row9.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row9.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*245) 245=6*15634922209280 := by decide +kernel
    change 6*P1_7_1.nodeRows row9.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*245) 245 at h
    change P1_7_1.nodeRows row9.bank.shape = 15634922209280
    omega
  · exact ZPoleFast.certified_of_fast 1116 245 43283555522 (by decide) (by decide +kernel)
private theorem covers9 : Cover (Triangular row9) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row10 : Request := ⟨⟨⟨1050,1465,321,35655⟩,35254032400384,128113210998⟩,18,5,1,643689,1⟩
private theorem rank10 : P3_7_1.BankOK row10.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row10.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row10.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row10.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1465 321 128113210998 (by decide) (by decide +kernel)
private theorem covers10 : Cover (Triangular row10) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row11 : Request := ⟨⟨⟨1400,1948,423,50764⟩,82729742893056,397134349195⟩,29,5,1,643689,1⟩
private theorem rank11 : P3_7_1.BankOK row11.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row11.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1400-2*423) 423=6*82729742893056 := by decide +kernel
    change 6*P1_7_1.nodeRows row11.bank.shape = 262144*P1_7_1_2.sixPerNode (1400-2*423) 423 at h
    change P1_7_1.nodeRows row11.bank.shape = 82729742893056
    omega
  · exact ZPoleFast.certified_of_fast 1948 423 397134349195 (by decide) (by decide +kernel)
private theorem covers11 : Cover (Triangular row11) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row12 : Request := ⟨⟨⟨2100,2925,634,64247⟩,278729860055040,2013005957343⟩,42,5,1,643689,1⟩
private theorem rank12 : P3_7_1.BankOK row12.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row12.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2100-2*634) 634=6*278729860055040 := by decide +kernel
    change 6*P1_7_1.nodeRows row12.bank.shape = 262144*P1_7_1_2.sixPerNode (2100-2*634) 634 at h
    change P1_7_1.nodeRows row12.bank.shape = 278729860055040
    omega
  · exact ZPoleFast.certified_of_fast 2925 634 2013005957343 (by decide) (by decide +kernel)
private theorem covers12 : Cover (Triangular row12) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row13 : Request := ⟨⟨⟨1800,2511,551,91474⟩,177448753823744,1104314562345⟩,48,5,1,643689,1⟩
private theorem rank13 : P3_7_1.BankOK row13.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row13.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1800-2*551) 551=6*177448753823744 := by decide +kernel
    change 6*P1_7_1.nodeRows row13.bank.shape = 262144*P1_7_1_2.sixPerNode (1800-2*551) 551 at h
    change P1_7_1.nodeRows row13.bank.shape = 177448753823744
    omega
  · exact ZPoleFast.certified_of_fast 2511 551 1104314562345 (by decide) (by decide +kernel)
private theorem covers13 : Cover (Triangular row13) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row14 : Request := ⟨⟨⟨2850,3976,872,91474⟩,703417311559680,6930671589232⟩,65,5,1,643689,1⟩
private theorem rank14 : P3_7_1.BankOK row14.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row14.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2850-2*872) 872=6*703417311559680 := by decide +kernel
    change 6*P1_7_1.nodeRows row14.bank.shape = 262144*P1_7_1_2.sixPerNode (2850-2*872) 872 at h
    change P1_7_1.nodeRows row14.bank.shape = 703417311559680
    omega
  · exact ZPoleFast.certified_of_fast 3976 872 6930671589232 (by decide) (by decide +kernel)
private theorem covers14 : Cover (Triangular row14) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row15 : Request := ⟨⟨⟨1750,2436,544,264035⟩,164993235681280,991695539508⟩,60,5,1,643689,1⟩
private theorem rank15 : P3_7_1.BankOK row15.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row15.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1750-2*544) 544=6*164993235681280 := by decide +kernel
    change 6*P1_7_1.nodeRows row15.bank.shape = 262144*P1_7_1_2.sixPerNode (1750-2*544) 544 at h
    change P1_7_1.nodeRows row15.bank.shape = 164993235681280
    omega
  · exact ZPoleFast.certified_of_fast 2436 544 991695539508 (by decide) (by decide +kernel)
private theorem covers15 : Cover (Triangular row15) 2333 2329 [2330, 2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

def plan : Plan where
  count := 16
  positive := by decide
  primeShape := ⟨0,7,1,44⟩
  bank i := ![row0.bank, row1.bank, row2.bank, row3.bank, row4.bank, row5.bank, row6.bank, row7.bank, row8.bank, row9.bank, row10.bank, row11.bank, row12.bank, row13.bank, row14.bank, row15.bank] i
  reserve i := ![0, 1, 2, 3, 4, 4, 6, 7, 10, 13, 18, 29, 42, 48, 65, 60] i
  reserve_zero := by decide
  reserve_small := by intro i; fin_cases i <;> decide
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide
  initial_small := by intro k; fin_cases k <;> decide
  degree := 5
  slopeFloor := 1
  physicalFloor := 643689
  seedFloor := 1

theorem sources : plan.Sources 2329 2333 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank0
    · exact rank1
    · exact rank2
    · exact rank3
    · exact rank4
    · exact rank5
    · exact rank6
    · exact rank7
    · exact rank8
    · exact rank9
    · exact rank10
    · exact rank11
    · exact rank12
    · exact rank13
    · exact rank14
    · exact rank15
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; unfold Lower6960.HelperSource.WidthGuard; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact ⟨_,covers0⟩
    · exact ⟨_,covers1⟩
    · exact ⟨_,covers2⟩
    · exact ⟨_,covers3⟩
    · exact ⟨_,covers4⟩
    · exact ⟨_,covers5⟩
    · exact ⟨_,covers6⟩
    · exact ⟨_,covers7⟩
    · exact ⟨_,covers8⟩
    · exact ⟨_,covers9⟩
    · exact ⟨_,covers10⟩
    · exact ⟨_,covers11⟩
    · exact ⟨_,covers12⟩
    · exact ⟨_,covers13⟩
    · exact ⟨_,covers14⟩
    · exact ⟨_,covers15⟩


def price : Pricing := ⟨9/20,0,[59875534, 59875534, 60369328, 61759601, 66646824, 65560191, 58277035, 61759601, 52610031, 67503627, 55343020, 69859220, 49065803, 66860648, 42192204, 80404006],[6735166, 6735166, 6678312, 6518241, 6030078, 6128579, 6920526, 6518241, 7687071, 5952411, 7297483, 5738883, 8261367, 6010696, 9634792, 4959358],![42680054464920, 2896573169264, 72363605400, 5241326912],16972785740416985⟩
private theorem priced : Priced price plan := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro k; fin_cases k <;> decide +kernel

def certificate : SlopeOne 0 5 7 44 where
  plan := plan
  price := price
  sources := sources
  priced := priced
  shape_eq := rfl
  slope_eq := rfl
  degree_eq := rfl
  seed_eq := rfl
  floor_eq := by decide
  gradeCap := 93
  seedCap := 1967
  fee := 24620984687703545
  grade_bound := by decide +kernel
  seed_bound := by decide +kernel
  closes := by decide +kernel

#print axioms certificate
end Checkpoint.NeckRescue.Higher

end Merged_CP_NeckRescueHigher

-- merge9 module CP_NeckDirectional
section Merged_CP_NeckDirectional

set_option autoImplicit false
set_option Elab.async false

namespace Checkpoint.NeckDirectional
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Equation Seeds atMark atX graphEval)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField)
open K1_14_4 (seedDegree)
open KoalaRect (axisDegree)
open CombinedPacket (Cover discount)
open DirectionalPrice (localTariff markAllowance ordinateCredit seedCredit)
open LightPacketGeometry (Family Model label_injective)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}

/-- The longer-word directional lemma pays the same tariff on the actual
neck words. It applies through ordinate degree 63 at any measured axis. -/
theorem count_factor {T : Finset K} (F : Family M Γ) (hi : M.overhead.toNat≤2333)
    (sub : T⊆Γ) (H : Equation) (prim : H.IsPrimitive)
    (sep : (H.map (algebraMap Seeds SeedField)).Separable)
    (grade : H.natDegree<64) (seed : seedDegree H≤100000)
    (roots : ∀ z∈T,atMark H (M.label z) (F.scalar z)=0) :
    T.card≤localTariff H.natDegree (seedDegree H) (axisDegree H 1) := by
  by_cases zero : H.natDegree=0
  · have unit := Research6969.JointOwnership.zero_grade_unit prim zero
    have empty : T=∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      (unit.map (eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z)))).ne_zero (roots z hz)
    simp [empty]
  have words : RetainedShortening.Word 179720 133503 M.word F.scalar Γ := by
    refine ⟨F.distinct,?_,?_⟩
    · intro z hz
      rcases (F.mark z hz).scalar_degree with eq|cap
      · simp [eq]
      · change ((F.scalar z).natDegree : ℤ) ≤ 131071+M.overhead at cap
        omega
    · intro z hz
      let mark := F.mark z hz
      exact ⟨mark.bad.support,mark.bad.agreement,mark.scalar_hits⟩
  have tame : (2*H.natDegree-1)*seedDegree H<p :=
    (Nat.mul_le_mul (show 2*H.natDegree-1≤125 by omega) seed).trans_lt (by decide)
  exact EarlyJoinMarked.count_local words sub M.label (label_injective M) H
    (Nat.pos_of_ne_zero zero) grade sep le_rfl tame le_rfl roots

/-- Close a native cover directly whenever its measured ordinate tariff
fits the discounted invoice. -/
theorem count (P : Cover F crt Γ) (hi : M.overhead.toNat≤2333) {fee : ℕ}
    (bill : P.Invoice ordinateCredit seedCredit fee)
    (grade : P.equation.natDegree<64) (seed : seedDegree P.equation≤100000)
    (fits : fee+localTariff P.equation.natDegree (seedDegree P.equation) (axisDegree P.equation 1) ≤
      markAllowance+discount ordinateCredit seedCredit P.equation) :
    Γ.card≤markAllowance := by
  let T := Γ\P.paid
  have tally := count_factor F hi (show T⊆Γ from sdiff_subset) P.equation P.projected.primitive
    P.projected.separable grade seed (fun z hz=>P.unpaid_roots (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2)
  have size : Γ.card≤T.card+P.paid.card := card_le_card_sdiff_add_card
  unfold Cover.Invoice at bill
  omega

#print axioms count_factor
#print axioms count

end
end Checkpoint.NeckDirectional

end Merged_CP_NeckDirectional

-- merge9 module CP_NeckGraph24
section Merged_CP_NeckGraph24

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace Checkpoint.NeckGraph24
open K1_14 (L Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966
open Research6969.SpreadCatalogue (shape box nodes moment node_eq pole_cap)

private theorem exclude {h a n : ℕ} (lo : 2329≤h) (hi : h≤2333) (ap : 0<a)
    (checked : SpreadInterval.costSum shape 179720 24 a n 2329 2333 ≤ 1280963110) :
    PadeCutoff.excluded 179720 h 24 a n shape box nodes moment := by
  apply SpreadInterval.excluded (by decide) lo hi (by decide) (by decide)
    ap (by decide) (by decide) (by decide)
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;> apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ checked) _).trans_lt <;> decide +kernel

private theorem first (a : ℕ) (l : 6<a) (u : a≤10) :
    SpreadInterval.costSum shape 179720 24 a (24-10+a) 2329 2333≤1280963110 := by
  interval_cases a <;> exact ZSpreadFast.costSum_le_of_fast (by decide +kernel)

private theorem second (a : ℕ) (l : 13≤a) (u : a≤14) :
    SpreadInterval.costSum shape 179720 24 a 24 2329 2333≤1280963110 := by
  interval_cases a <;> exact ZSpreadFast.costSum_le_of_fast (by decide +kernel)

/-- At the new agreement, every surviving product of ordinate degree at
least 24 admits a graph of degree at most six with off-graph bound ten.
The input is the same paid terminal envelope as in the promoted prefix. -/
theorem classify {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : K1.I→L)
    (lo : 2329≤h) (hi : h≤2333) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q∈S, Parent q) (pass : ∀ q∈S, TerminalBanks.Pass crt word 179720 shape q)
    {f : Equation} (product : ProjectedProduct S f) (large : 24≤f.natDegree) :
    ∃ G:Pade.Row SeedField, G.primitive ∧ G.graphDegree≤6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 10 := by
  have width : shape.B*(131071-h) ≤ shape.m*179720 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lo _)).trans (by decide)
  obtain ⟨g,prod,small|graph⟩ := PadeCutoff.counted_packet (A:=179720) (e:=24) (c:=10) (amax:=6)
    (by omega) (by omega) (by change h<2130706433; omega) crt word box
    (show TerminalBanks.inside shape shape by unfold TerminalBanks.inside; decide) (by decide)
    (by decide) (by decide) (by decide) width node_eq.le pole_cap S live geo pass
    (by decide) (by decide) (fun a hl hu => exclude lo hi (by omega) (first a hl hu))
    (fun a hl hu => exclude lo hi (by omega) (second a hl hu))
  · have factor := Checkpoint.SharedAxis.divides_across_orders (r:=1) product
      (H:=1) one_ne_zero prod.primitive.ne_zero (fun q hq _ => prod.vanishes q hq)
    have dvd : f ∣ g := by simpa only [pow_one,one_mul] using factor
    exact False.elim ((large.trans (Polynomial.natDegree_le_of_dvd dvd prod.primitive.ne_zero)).not_gt small)
  · exact graph

#print axioms classify
end Checkpoint.NeckGraph24

end Merged_CP_NeckGraph24

-- merge9 module CP_NeckGraphOnDegree
section Merged_CP_NeckGraphOnDegree

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

namespace Checkpoint.NeckGraphOnDegree
noncomputable section

open Finset Polynomial
open K1 (I p)
open K1_14 (Equation L triangle shapeSum)
open K1_14_1 (CRTLift PoleData)
open K1_14_2_2_2_1 (seedDegree seedDegree_le)
open K1_14_3 (Parent SeedField Surface)
open Lower6960.HelperSource (WidthGuard width_at_height)
open Research6966
open PadeNativeQuotient (Native)
open Research6969
open Research6966.NearBook (owning)
open HelperAvoidance (debitAt triSlots)
open HelperWindowIntervals (cutoff slotLimit)
open HelperWindowPrefix (volume)
open scoped Classical

/-- Index zero is graph degree one. Each floor is the minimum native
seed degree for its triangular avoiding row. -/
def seedFloor (i : Fin 6) : ℕ := ![105,148,227,395,828,2638] i

private def bank (i : Fin 6) : P1_7.Bank := ![
  ⟨⟨2820,3915,880,42286⟩,691712633077760,6641011315273⟩,
  ⟨⟨2880,3999,899,49626⟩,736956815769600,7229995401940⟩,
  ⟨⟨2880,3999,900,63094⟩,737577216245760,7236237213692⟩,
  ⟨⟨2850,3957,889,80216⟩,713791967068160,6927787389771⟩,
  ⟨⟨2900,4027,893,119691⟩,744683800887296,7355955566330⟩,
  ⟨⟨2950,4097,900,209599⟩,778340368384000,7823059143491⟩] i

private def reserve (i : Fin 6) : ℕ := ![156,195,231,264,303,343] i
private def ends (_ : Fin 6) : List ℕ := [2333]

private abbrev top (i : Fin 6) (h : ℕ) :=
  cutoff (bank i).shape 179720 h (reserve i)

private abbrev weight (i : Fin 6) := (i.val+1)*(131071-2333)-1

private theorem nodes (i : Fin 6) : P1_7_1.nodeRows (bank i).shape = (bank i).nodeRows := by
  have rank := P1_7_1_2.six_nodeRows (bank i).shape (by fin_cases i <;> decide) (by fin_cases i <;> decide)
  have exactRank :
      262144*P1_7_1_2.sixPerNode ((bank i).shape.m-2*(bank i).shape.J) (bank i).shape.J =
        6*(bank i).nodeRows := by fin_cases i <;> decide +kernel
  omega

private theorem pole (i : Fin 6) : P1_7_1.groupedPoleMoment (bank i).shape.B (bank i).shape.J ≤ (bank i).poleMoment := by
  apply ZPoleFast.certified_of_fast <;> fin_cases i <;> decide +kernel

private abbrev slots (i : Fin 6) := triSlots (bank i).shape.U (seedFloor i)

private def Positive (i : Fin 6) (lo hi : ℕ) : Prop :=
  let b := bank i
  triangle b.shape.U*b.nodeRows+hi*(2*(b.shape.U+1))*b.poleMoment+
      HelperWindowIntervals.bound b.shape 179720 (reserve i) lo hi (i.val+1) 1 (weight i)
        (slotLimit b.shape b.shape.U (seedFloor i)) (slots i) <
    triangle b.shape.U*volume (top i hi) b.shape.B b.shape.J (131071-lo)

private instance (i : Fin 6) (lo hi : ℕ) : Decidable (Positive i lo hi) := by
  unfold Positive
  infer_instance

private def Cover (i : Fin 6) (lo : ℕ) : List ℕ → Prop
  | [] => lo = 2334
  | hi :: rest => lo ≤ hi ∧ hi ≤ 2333 ∧ Positive i lo hi ∧ Cover i (hi+1) rest

private instance (i : Fin 6) (lo : ℕ) (ends : List ℕ) : Decidable (Cover i lo ends) := by
  induction ends generalizing lo with
  | nil => change Decidable (lo=2334); infer_instance
  | cons hi rest ih =>
    change Decidable (lo ≤ hi ∧ hi ≤ 2333 ∧ Positive i lo hi ∧ Cover i (hi+1) rest)
    letI := ih (hi+1)
    infer_instance

private theorem covered (i : Fin 6) {ends : List ℕ} {lo h : ℕ}
    (cert : Cover i lo ends) (lower : lo ≤ h) (upper : h ≤ 2333) :
    ∃ a b, a ≤ h ∧ h ≤ b ∧ b ≤ 2333 ∧ Positive i a b := by
  induction ends generalizing lo with
  | nil => change lo=2334 at cert; omega
  | cons hi rest ih =>
    obtain ⟨_, bound, receipt, rest⟩ := cert
    by_cases small : h ≤ hi
    · exact ⟨lo,hi,lower,small,bound,receipt⟩
    · exact ih rest (by omega)

private theorem checked (i : Fin 6) : Cover i 2329 (ends i) := by
  fin_cases i <;> decide +kernel

private theorem surplus (i : Fin 6) {h : ℕ} (lo : 2329 ≤ h) (hi : h ≤ 2333) :
    P1_7.debit h (bank i) +
      ∑ W ∈ range (top i h), debitAt (bank i).shape h (top i h) W (i.val+1) 1
        (weight i) (slots i) <
      triangle (bank i).shape.U * shapeSum (bank i).shape (fun q j => top i h+j-q*(131071-h)) := by
  obtain ⟨a,b,lower,upper,endpoint,cert⟩ := covered i (checked i) lo hi
  have maxJ : (bank i).shape.J ≤ 900 := by fin_cases i <;> decide
  have narrow : (bank i).shape.J < 131071-b := by omega
  have pos := HelperWindowIntervals.positive (bank i).shape 179720 (reserve i) a b h
    (i.val+1) 1 (weight i) (slotLimit (bank i).shape (bank i).shape.U (seedFloor i))
    (triangle (bank i).shape.U) (2*((bank i).shape.U+1)) (bank i).nodeRows (bank i).poleMoment
    (slots i) (by omega) lower upper narrow
    (HelperWindowIntervals.triangle_tail (bank i).shape (i.val+1) (bank i).shape.U (seedFloor i))
    cert
  simpa only [P1_7.debit, Nat.mul_left_comm h 2, Nat.mul_assoc] using pos

/-- The cut pays the actual witnessed factor on the graph-owning parents.
The terminal passes, physical interpolation, and numerical certificate all
use the agreement 179720. -/
theorem bound {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I → L)
    (lo : 2329 ≤ h) (hi : h ≤ 2333)
    {G : Pade.Row SeedField} (N : Native G) (gp : G.primitive) (i : Fin 6)
    (degree : G.graphDegree = i.val+1) (seed : seedFloor i ≤ seedDegree N.poly)
    {S : Finset Surface} {H : Equation} (on : NativeWitnessBank.witnessed N (owning N.poly S) H)
    (geo : ∀ q∈S, Parent q)
    (pass : ∀ q∈S, TerminalBanks.Pass crt word 179720 SpreadCatalogue.shape q) :
    H.natDegree ≤ 24 := by
  have slope := NativeGraphMarks.slope_degree N gp
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model crt (NativeWitnessBank.irreducible N gp) (by omega)
  have wt := HelperWeightCap.weight_lower phys N.primitive.ne_zero (131071-h) (by omega)
  rw [HelperWeightCap.native_degree N gp, degree, slope] at wt
  have monotoneWidth := Nat.mul_le_mul_right (i.val+1) (Nat.sub_le_sub_left hi 131071)
  have physical : weight i ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw := by
    calc
      weight i = (131071-2333)*(i.val+1)-1 := by rw [weight, Nat.mul_comm]
      _ ≤ (131071-h)*(i.val+1)-1 := Nat.sub_le_sub_right monotoneWidth _
      _ ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw := by omega
  have push : 2*reserve i ≤ (bank i).shape.B := by fin_cases i <;> decide
  have base : WidthGuard (bank i) 179720 2329 (reserve i) := by
    unfold WidthGuard
    fin_cases i <;> decide
  have width := width_at_height (bank i) 179720 2329 h (reserve i) lo (by omega) push base
  change (bank i).shape.B*(131071-h) < top i h at width
  have cut : top i h-1+2*h*reserve i < (bank i).shape.m*179720 := by
    have positive : 0 < top i h := (Nat.zero_le _).trans_lt width
    change 0 < (bank i).shape.m*179720-2*h*reserve i at positive
    change (bank i).shape.m*179720-2*h*reserve i-1+2*h*reserve i < _
    omega
  have uses : K1_14_2.UsesSeed N.poly := by
    have pos : 0 < seedDegree N.poly := (show 0 < seedFloor i by fin_cases i <;> decide).trans_le seed
    unfold K1_14_2.UsesSeed
    by_contra! none
    exact (Nat.not_le_of_lt pos) ((seedDegree_le N.poly 0).mpr none)
  have high (j k : ℕ) (axis : Fin 2) : ((N.poly.coeff j).coeff k).degreeOf axis ≤ seedDegree N.poly :=
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((seedDegree_le ..).mp le_rfl j k)
  have inside : TerminalBanks.inside (bank i).shape SpreadCatalogue.shape := by
    fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide⟩
  have positive := surplus i lo hi
  rw [←degree] at positive
  have paid := (NativeWitnessBank.triangular (agreement:=179720) (r:=reserve i) (top:=top i h) (by omega) (by omega) crt word N gp phys on (bank i)
    (fun _=>seedDegree N.poly) uses (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    physical seed high width.le ((Nat.zero_le _).trans_lt width) (nodes i) (pole i) positive cut inside
    (by fin_cases i <;> decide)
    (fun q hq=>geo q (mem_filter.mp hq).1)
    (fun q hq=>pass q (mem_filter.mp hq).1)).1
  rw [degree] at paid
  have quotient : ((bank i).shape.B+i.val*(bank i).shape.J)/(reserve i+1) ≤ 24 := by
    fin_cases i <;> decide
  have sorted : H.natDegree ≤ ((bank i).shape.B+i.val*(bank i).shape.J)/(reserve i+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos (reserve i))).mpr
    (by simpa only [Nat.add_sub_cancel, Nat.mul_comm H.natDegree] using paid)
  exact sorted.trans quotient

#print axioms bound

end
end Checkpoint.NeckGraphOnDegree

end Merged_CP_NeckGraphOnDegree
