import ProximityPrize.SubmissionLower.CP_Batch_HelperRescueCubic27_aea8d87f220aa39f
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.CP_EarlyJoinRescueBase
import ProximityPrize.SubmissionLower.CP_CubicHelperBand07
set_option Elab.async false

-- merge9 module CP_HelperRescueCubic45
section Merged_CP_HelperRescueCubic45

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Checkpoint.HelperRescue.Cubic45
open Checkpoint.MidJoinStockWindow
open Lower6960.EarlyJoinRescue (Plan)
open Checkpoint.LightPacket (Pricing)

private def row0 : Request := ⟨⟨⟨420,586,129,4282⟩,2279474462720,3319794917⟩,0,3,1,386228,45⟩
private theorem rank0 : P3_7_1.BankOK row0.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row0.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row0.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row0.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 586 129 3319794917 (by decide) (by decide +kernel)
private theorem covers0 : Cover (Triangular row0) 2328 2295 [2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row1 : Request := ⟨⟨⟨420,586,129,4817⟩,2279474462720,3319794917⟩,1,3,1,386228,45⟩
private theorem rank1 : P3_7_1.BankOK row1.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row1.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row1.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row1.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 586 129 3319794917 (by decide) (by decide +kernel)
private theorem covers1 : Cover (Triangular row1) 2328 2295 [2313, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row2 : Request := ⟨⟨⟨420,586,129,4817⟩,2279474462720,3319794917⟩,1,3,1,386228,45⟩
private theorem rank2 : P3_7_1.BankOK row2.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row2.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row2.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row2.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 586 129 3319794917 (by decide) (by decide +kernel)
private theorem covers2 : Cover (Triangular row2) 2328 2295 [2313, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row3 : Request := ⟨⟨⟨600,837,184,4817⟩,6615717642240,13743840558⟩,2,3,1,386228,45⟩
private theorem rank3 : P3_7_1.BankOK row3.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row3.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row3.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row3.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers3 : Cover (Triangular row3) 2328 2295 [2295, 2298, 2308, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row4 : Request := ⟨⟨⟨600,837,184,5419⟩,6615717642240,13743840558⟩,4,3,1,386228,45⟩
private theorem rank4 : P3_7_1.BankOK row4.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row4.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row4.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row4.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers4 : Cover (Triangular row4) 2328 2295 [2296, 2303, 2326, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row5 : Request := ⟨⟨⟨600,837,184,6096⟩,6615717642240,13743840558⟩,5,3,1,386228,45⟩
private theorem rank5 : P3_7_1.BankOK row5.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row5.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row5.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row5.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers5 : Cover (Triangular row5) 2328 2295 [2311, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row6 : Request := ⟨⟨⟨600,837,184,6858⟩,6615717642240,13743840558⟩,6,3,1,386228,45⟩
private theorem rank6 : P3_7_1.BankOK row6.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row6.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row6.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row6.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers6 : Cover (Triangular row6) 2328 2295 [2308, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row7 : Request := ⟨⟨⟨600,837,184,5419⟩,6615717642240,13743840558⟩,3,3,1,386228,45⟩
private theorem rank7 : P3_7_1.BankOK row7.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row7.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row7.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row7.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers7 : Cover (Triangular row7) 2328 2295 [2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row8 : Request := ⟨⟨⟨750,1042,233,7715⟩,13028066328576,33385391719⟩,10,3,1,386228,45⟩
private theorem rank8 : P3_7_1.BankOK row8.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row8.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (750-2*233) 233=6*13028066328576 := by decide +kernel
    change 6*P1_7_1.nodeRows row8.bank.shape = 262144*P1_7_1_2.sixPerNode (750-2*233) 233 at h
    change P1_7_1.nodeRows row8.bank.shape = 13028066328576
    omega
  · exact ZPoleFast.certified_of_fast 1042 233 33385391719 (by decide) (by decide +kernel)
private theorem covers8 : Cover (Triangular row8) 2328 2295 [2304, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row9 : Request := ⟨⟨⟨800,1116,254,6858⟩,16066453176320,44509796475⟩,8,3,1,386228,45⟩
private theorem rank9 : P3_7_1.BankOK row9.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row9.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*254) 254=6*16066453176320 := by decide +kernel
    change 6*P1_7_1.nodeRows row9.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*254) 254 at h
    change P1_7_1.nodeRows row9.bank.shape = 16066453176320
    omega
  · exact ZPoleFast.certified_of_fast 1116 254 44509796475 (by decide) (by decide +kernel)
private theorem covers9 : Cover (Triangular row9) 2328 2295 [2298, 2311, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row10 : Request := ⟨⟨⟨1050,1464,321,9763⟩,35254032400384,127832068612⟩,15,3,1,386228,45⟩
private theorem rank10 : P3_7_1.BankOK row10.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row10.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row10.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row10.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1464 321 127832068612 (by decide) (by decide +kernel)
private theorem covers10 : Cover (Triangular row10) 2328 2295 [2305, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row11 : Request := ⟨⟨⟨1050,1464,321,9763⟩,35254032400384,127832068612⟩,13,3,1,386228,45⟩
private theorem rank11 : P3_7_1.BankOK row11.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row11.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row11.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row11.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1464 321 127832068612 (by decide) (by decide +kernel)
private theorem covers11 : Cover (Triangular row11) 2328 2295 [2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row12 : Request := ⟨⟨⟨1050,1464,334,10983⟩,36327420067840,131826914522⟩,18,3,1,386228,45⟩
private theorem rank12 : P3_7_1.BankOK row12.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row12.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*334) 334=6*36327420067840 := by decide +kernel
    change 6*P1_7_1.nodeRows row12.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*334) 334 at h
    change P1_7_1.nodeRows row12.bank.shape = 36327420067840
    omega
  · exact ZPoleFast.certified_of_fast 1464 334 131826914522 (by decide) (by decide +kernel)
private theorem covers12 : Cover (Triangular row12) 2328 2295 [2301, 2322, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row13 : Request := ⟨⟨⟨1400,1948,435,15636⟩,84503562813440,405862694451⟩,29,3,1,386228,45⟩
private theorem rank13 : P3_7_1.BankOK row13.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row13.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1400-2*435) 435=6*84503562813440 := by decide +kernel
    change 6*P1_7_1.nodeRows row13.bank.shape = 262144*P1_7_1_2.sixPerNode (1400-2*435) 435 at h
    change P1_7_1.nodeRows row13.bank.shape = 84503562813440
    omega
  · exact ZPoleFast.certified_of_fast 1948 435 405862694451 (by decide) (by decide +kernel)
private theorem covers13 : Cover (Triangular row13) 2328 2295 [2304, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row14 : Request := ⟨⟨⟨2450,3413,762,28173⟩,452575913574400,3816899660281⟩,60,3,1,386228,45⟩
private theorem rank14 : P3_7_1.BankOK row14.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row14.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2450-2*762) 762=6*452575913574400 := by decide +kernel
    change 6*P1_7_1.nodeRows row14.bank.shape = 262144*P1_7_1_2.sixPerNode (2450-2*762) 762 at h
    change P1_7_1.nodeRows row14.bank.shape = 452575913574400
    omega
  · exact ZPoleFast.certified_of_fast 3413 762 3816899660281 (by decide) (by decide +kernel)
private theorem covers14 : Cover (Triangular row14) 2328 2295 [2296, 2302, 2320, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

def plan : Plan where
  count := 15
  positive := by decide
  primeShape := ⟨0,3,1,72⟩
  bank i := ![row0.bank, row1.bank, row2.bank, row3.bank, row4.bank, row5.bank, row6.bank, row7.bank, row8.bank, row9.bank, row10.bank, row11.bank, row12.bank, row13.bank, row14.bank] i
  reserve i := ![0, 1, 1, 2, 4, 5, 6, 3, 10, 8, 15, 13, 18, 29, 60] i
  reserve_zero := by decide
  reserve_small := by intro i; fin_cases i <;> decide
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide
  initial_small := by intro k; fin_cases k <;> decide
  degree := 3
  slopeFloor := 1
  physicalFloor := 386228
  seedFloor := 45

theorem sources : plan.Sources 2295 2328 := by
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

def price : Pricing := ⟨9/20, 0,
  [47881040, 35076784, 47881040, 47881040, 47881040, 47881040, 41782111, 52610031, 39623504, 49820148, 49820148, 47881040, 45821641, 63713746, 74761620],
  [8460934, 11623946, 8460934, 8460934, 8460934, 8460934, 9728119, 7682292, 10269338, 8125894, 8125894, 8460934, 8850234, 6313960, 5345820], ![39684963128400, 3083185332480, 67285458000, 4811238000], 10095502915737798⟩

theorem priced : Priced price plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro k; fin_cases k <;> decide +kernel

def certificate : CertifiedFor 0 44 3 3 72 where
  plan := plan
  price := price
  sources := sources
  priced := priced
  shape_eq := rfl
  slope_eq := rfl
  degree_eq := rfl
  seed_eq := rfl
  floor_eq := by decide
  gradeCap := 80
  seedCap := 1361
  fee := 16914206091292998
  grade_bound := by decide +kernel
  seed_bound := by decide +kernel
  closes := by decide +kernel

#print axioms certificate

end Checkpoint.HelperRescue.Cubic45

end Merged_CP_HelperRescueCubic45

-- merge9 module CP_CubicHelperAll
section Merged_CP_CubicHelperAll

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
namespace Checkpoint.CubicHelperAll
noncomputable section
open Polynomial Finset K1
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open LightPacketGeometry (Family Model word)
open HigherPinnedPrefix (Certificate)
open Lower6960.PrefixRows (Common)
open scoped Classical

theorem count {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0) (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (known : Common (LightRows.space crt (word M)) G)
    (slope : G.natDegree=1) (deg : jetDegree G=3) (upper : seedDegree G≤72) :
    Γ.card≤DirectionalPrice.markAllowance := by
  obtain ⟨j,i,sd⟩ := known.2.2.1
  have first := sd.trans_le ((K1_14_2_2_2_1.seedDegree_le G _).mp le_rfl j i)
  by_cases v6 : seedDegree G≤6
  · exact CubicHelperPrefix.Band1.count F crt lo hi nodes res known slope deg (by omega) v6
  by_cases v11 : seedDegree G≤11
  · exact CubicHelperPrefix.Band7.count F crt lo hi nodes res known slope deg (by omega) v11
  by_cases v15 : seedDegree G≤15
  · exact CubicHelperPrefix.Band12.count F crt lo hi nodes res known slope deg (by omega) v15
  by_cases v16 : seedDegree G≤16
  · exact CubicHelperPrefix.Band16.count F crt lo hi nodes res known slope deg (by omega) v16
  by_cases v17 : seedDegree G≤17
  · exact CubicHelperPrefix.Band17.count F crt lo hi nodes res known slope deg (by omega) v17
  by_cases v20 : seedDegree G≤20
  · exact CubicHelperPrefix.Band18.count F crt lo hi nodes res known slope deg (by omega) v20
  by_cases v22 : seedDegree G≤22
  · exact CubicHelperPrefix.Band21.count F crt lo hi nodes res known slope deg (by omega) v22
  by_cases v24 : seedDegree G≤24
  · exact CubicHelperPrefix.Band23.count F crt lo hi nodes res known slope deg (by omega) v24
  by_cases v25 : seedDegree G≤25
  · exact CubicHelperPrefix.Band25.count F crt lo hi nodes res known slope deg (by omega) v25
  by_cases v26 : seedDegree G≤26
  · exact CubicHelperPrefix.Band26.count F crt lo hi nodes res known slope deg (by omega) v26
  by_cases mid : seedDegree G≤44
  · apply CubicHelperJoint.count F crt lo hi nodes res known slope deg CubicHelperPrefix.Band27.certificate
      HelperRescue.Cubic27.certificate (by decide) (by change 27≤_; omega) (by omega) mid (by decide)
    all_goals apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel
  · apply CubicHelperJoint.count F crt lo hi nodes res known slope deg CubicHelperPrefix.Band45.certificate
      HelperRescue.Cubic45.certificate (by decide) (by change 45≤_; omega) (by omega) upper (by decide)
    all_goals apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel

#print axioms count
end
end Checkpoint.CubicHelperAll

end Merged_CP_CubicHelperAll

-- merge9 module CP_Batch_HigherPinnedQuart1_2be0314906889f4c
section Merged_CP_Batch_HigherPinnedQuart1_2be0314906889f4c

/- Transported from Checkpoint.HigherPinnedQuart1. -/
section PackedOriginalSource


set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000

namespace Checkpoint.HigherPinnedPrefix.Quart1
open Checkpoint.LightPacket (Pricing Band)
open P1_7_4 (Mass)

def head : HigherPinnedHead.Spec := ⟨4403,4402,10,4,1⟩

theorem head_checked : HigherPinnedHead.Checked head := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  exact ⟨[2295, 2298, 2308, 2328], by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel, rfl⟩

def history : List Mass := [
  ![14456, 183810, 856192, 4854443],
  ![21447/2, 285515/2, 2599135/4, 15100575/4],
  ![45058/9, 623818/9, 2599135/4, 15100575/4],
  ![6209/2, 334953/8, 1012777/3, 1992865],
  ![52122/25, 720692/25, 231438, 5148361/4],
  ![54715/36, 773051/36, 3533411/16, 5148361/4],
  ![31757/32, 108207/8, 440944/3, 790321],
  ![73681/121, 1014685/121, 4587250/49, 27779775/49],
  ![73681/121, 1014685/121, 4587250/49, 27779775/49],
  ![198116/441, 3479566/441, 1126499/14, 27779775/49],
  ![198116/441, 3479566/441, 1126499/14, 9740641/25],
  ![126599/300, 187462/25, 8832588/121, 9740641/25],
  ![126599/300, 69159/10, 3111735/49, 131150475/484],
  ![126599/300, 2056819/320, 5571145/98, 131150475/484],
  ![126599/300, 2056819/320, 5571145/98, 35200489/144],
  ![806735/2209, 2056819/320, 5571145/98, 35200489/144],
  ![806735/2209, 2447552/441, 3686504/75, 35200489/144],
  ![137222/441, 2447552/441, 3686504/75, 35200489/144]]

theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 4, 1, 1, 10, 0, 0, 1, 10, 9, 0, 1, 13, 0, 0, 0, 0, 11, 2, 0, 0, 0, 0, 3, 21, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨1/2,9/10,[343463636, 384096418, 386166287, 384523265, 386853593, 384612495, 386744886, 217032452, 217049591, 218380284, 145775128, 145861158, 105817732, 106079160, 75615299, 88319815, 100507421, 227634744],[1004828, 893508, 887837, 892339, 885954, 892094, 886252, 1718656, 1718515, 1707578, 2642408, 2640522, 3721915, 3712843, 5286882, 4498501, 3931876, 1631516],![120833074810080, 1613593822416, 204871269600, 3859713858],212468244700037462⟩

theorem priced : price.Valid (plan head history) Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel

def certificate : Certificate head where
  head := head_checked
  history := history
  price := price
  valid := valid
  priced := priced
  gradeCap := 311
  seedCap := 5550
  axisCap := 2774
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 213738890562005822
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate

end Checkpoint.HigherPinnedPrefix.Quart1

end PackedOriginalSource

/- Transported from Checkpoint.HigherPinnedOwned. -/
section PackedOriginalSource


set_option autoImplicit false
set_option Elab.async false

namespace Checkpoint.HigherPinnedPrefix
noncomputable section
open Finset Polynomial
open K1 (K I)
open K1_14 (Jet Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface)
open CombinedPacket (Cover)
open LightPacketGeometry (Family Model word)
open Research6966 Research6969
open scoped Classical

/-- When all rescue parents contain the same quartic helper, the terminal
quartic bank bounds the expensive axis of their actual native product. -/
theorem quartic_rescue_axis {u : P1.Words} {del : Finset I} {M : Model u del} {Γ labels : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}
    (Q : Cover F crt labels) (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    {G : Jet} (prime : Prime G) (slope : G.natDegree=1) (quartic : jetDegree G=4)
    (lower : 8≤seedDegree G) (upper : seedDegree G≤394) (owned : ∀ q∈Q.parents,G∈q.asIdeal) :
    KoalaRect.axisDegree Q.equation 1≤1437 := by
  rcases Q.projected with project | ⟨_,one⟩
  · have live : Q.parents.Nonempty := by
      by_contra! empty
      have dvd : Q.equation ∣ (1:Equation) := Q.projected.divides (by simp [empty])
      have zero := natDegree_le_of_dvd dvd one_ne_zero
      rw [natDegree_one] at zero
      exact (Nat.not_lt_of_ge zero) project.positive
    obtain ⟨H,N,gp,eq,degree⟩ := HelperGraph.of_prime prime slope
    have haveOwner (q : Surface) (hq : q∈Q.parents) : N.poly∈q.asIdeal := eq ▸ owned q hq
    obtain ⟨H',witness⟩ := NativeWitnessBank.exists_witnessed N gp live Q.geometry haveOwner
    have owners : NearBook.owning N.poly Q.parents=Q.parents := by
      ext q
      exact ⟨fun h=>(mem_filter.mp h).1, fun h=>mem_filter.mpr ⟨h,haveOwner q h⟩⟩
    have on : NativeWitnessBank.witnessed N (NearBook.owning N.poly Q.parents) H' := by
      rw [owners]
      exact witness
    have axis := GraphAxes.quart crt (word M) lo hi N gp (degree.trans quartic)
      (eq ▸ lower) (eq ▸ upper) on Q.geometry Q.terminal
    obtain ⟨d,split⟩ := Q.projected.divides (fun q hq=>witness.1.vanishes q hq)
    have nz := split ▸ witness.1.primitive.ne_zero
    rw [split,KoalaRect.axisDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at axis
    omega
  · rw [one,KoalaRect.axisDegree,map_one,MvPolynomial.degreeOf_one]
    decide

#print axioms quartic_rescue_axis
end
end Checkpoint.HigherPinnedPrefix

end PackedOriginalSource

end Merged_CP_Batch_HigherPinnedQuart1_2be0314906889f4c

-- merge9 module CP_HigherPinnedQuart4
section Merged_CP_HigherPinnedQuart4

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000

namespace Checkpoint.HigherPinnedPrefix.Quart4
open Checkpoint.LightPacket (Pricing Band)
open P1_7_4 (Mass)

def head : HigherPinnedHead.Spec := ⟨4260,4259,10,4,4⟩

theorem head_checked : HigherPinnedHead.Checked head := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  exact ⟨[2295, 2298, 2308, 2328], by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel, rfl⟩

def history : List Mass := [
  ![14456, 183810, 856192, 4854443],
  ![21447/2, 140112, 2551087/4, 14610085/4],
  ![45058/9, 612664/9, 2551087/4, 14610085/4],
  ![6209/2, 82201/2, 2982847/9, 5784401/3],
  ![52122/25, 707822/25, 231438, 5148361/4],
  ![54715/36, 84401/4, 3471921/16, 5148361/4],
  ![31757/32, 424963/32, 440944/3, 790321],
  ![73681/121, 996381/121, 4505168/49, 3839635/7],
  ![73681/121, 996381/121, 4505168/49, 3839635/7],
  ![198116/441, 1143458/147, 7775097/98, 3839635/7],
  ![198116/441, 1143458/147, 7775097/98, 9740641/25],
  ![126599/300, 554521/75, 8832588/121, 9740641/25],
  ![126599/300, 101522/15, 9137293/147, 126890505/484],
  ![126599/300, 10088471/1600, 2731018/49, 126890505/484],
  ![126599/300, 10088471/1600, 2731018/49, 202172908/841],
  ![806735/2209, 10088471/1600, 2731018/49, 202172908/841],
  ![806735/2209, 2401792/441, 5862048/121, 202172908/841],
  ![137222/441, 2401792/441, 5862048/121, 202172908/841]]

theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 4, 1, 1, 10, 0, 0, 1, 10, 9, 0, 1, 13, 0, 0, 0, 0, 12, 2, 0, 0, 0, 0, 3, 21, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨1/2,9/10,[339329220, 384096418, 386166287, 384523265, 386853593, 384612495, 386744886, 217032452, 217049591, 218380284, 145775128, 145861158, 105817732, 106079160, 73904018, 88319815, 100507421, 226657945],[1016155, 893508, 887837, 892339, 885954, 892094, 886252, 1718656, 1718515, 1707578, 2642408, 2640522, 3721915, 3712843, 5413956, 4498501, 3931876, 1639544],![120314570364900, 1614647437460, 203992150500, 3870978540],210338017586614446⟩

theorem priced : price.Valid (plan head history) Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel

def certificate : Certificate head where
  head := head_checked
  history := history
  price := price
  valid := valid
  priced := priced
  gradeCap := 311
  seedCap := 5446
  axisCap := 2722
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 211769918331033786
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate

end Checkpoint.HigherPinnedPrefix.Quart4

end Merged_CP_HigherPinnedQuart4

-- merge9 module CP_HigherPinnedQuart7
section Merged_CP_HigherPinnedQuart7

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000

namespace Checkpoint.HigherPinnedPrefix.Quart7
open Checkpoint.LightPacket (Pricing Band)
open P1_7_4 (Mass)

def head : HigherPinnedHead.Spec := ⟨4119,4119,10,4,7⟩

theorem head_checked : HigherPinnedHead.Checked head := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  exact ⟨[2295, 2298, 2308, 2328], by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel, rfl⟩

def history : List Mass := [
  ![14456, 183810, 856192, 4854443],
  ![21447/2, 550051/4, 2503879/4, 7064085/2],
  ![45058/9, 601705/9, 2503879/4, 7064085/2],
  ![6209/2, 645525/16, 976111/3, 1864534],
  ![52122/25, 695177/25, 231438, 5148361/4],
  ![54715/36, 373201/18, 1705753/8, 5148361/4],
  ![31757/32, 834471/64, 440944/3, 790321],
  ![73681/121, 978397/121, 4424521/49, 25990890/49],
  ![73681/121, 978397/121, 4424521/49, 25990890/49],
  ![198116/441, 3382042/441, 1095233/14, 25990890/49],
  ![198116/441, 3382042/441, 1095233/14, 9740641/25],
  ![126599/300, 364529/50, 8832588/121, 9740641/25],
  ![126599/300, 132459/20, 2980947/49, 61352505/242],
  ![126599/300, 9896267/1600, 10709669/196, 61352505/242],
  ![126599/300, 9896267/1600, 10709669/196, 195504216/841],
  ![806735/2209, 9896267/1600, 10709669/196, 195504216/841],
  ![806735/2209, 2356832/441, 5862048/121, 195504216/841],
  ![137222/441, 2356832/441, 5862048/121, 195504216/841]]

theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 4, 1, 1, 10, 0, 0, 1, 10, 9, 0, 1, 13, 0, 0, 0, 0, 12, 2, 0, 0, 0, 0, 3, 21, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨1/2,9/10,[335267084, 384096418, 386166287, 384523265, 386853593, 384612495, 386744886, 217032452, 217049591, 218380284, 145775128, 145861158, 105817732, 106079160, 72222654, 88319815, 100507421, 226323140],[1027284, 893508, 887837, 892339, 885954, 892094, 886252, 1718656, 1718515, 1707578, 2642408, 2640522, 3721915, 3712843, 5547540, 4498501, 3931876, 1642296],![120136849174800, 1615008754480, 203690826000, 3966491100],208490537678230719⟩

theorem priced : price.Valid (plan head history) Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel

def certificate : Certificate head where
  head := head_checked
  history := history
  price := price
  valid := valid
  priced := priced
  gradeCap := 311
  seedCap := 5344
  axisCap := 2672
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 209977709712771159
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate

end Checkpoint.HigherPinnedPrefix.Quart7

end Merged_CP_HigherPinnedQuart7

-- merge9 module CP_HigherPinnedQuart10
section Merged_CP_HigherPinnedQuart10

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000

namespace Checkpoint.HigherPinnedPrefix.Quart10
open Checkpoint.LightPacket (Pricing Band)
open P1_7_4 (Mass)

def head : HigherPinnedHead.Spec := ⟨3981,3980,10,4,10⟩

theorem head_checked : HigherPinnedHead.Checked head := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  exact ⟨[2295, 2298, 2308, 2328], by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel, rfl⟩

def history : List Mass := [
  ![14456, 183810, 856192, 4854443],
  ![21447/2, 269901/2, 2457343/4, 13653115/4],
  ![45058/9, 590902/9, 2457343/4, 13653115/4],
  ![6209/2, 316807/8, 2874595/9, 5405519/3],
  ![52122/25, 682712/25, 231438, 5148361/4],
  ![54715/36, 81487/4, 3351951/16, 1249877],
  ![31757/32, 204809/16, 440944/3, 790321],
  ![73681/121, 960669/121, 4345022/49, 25116955/49],
  ![73681/121, 960669/121, 4345022/49, 25116955/49],
  ![198116/441, 1111466/147, 7559709/98, 25116955/49],
  ![198116/441, 1111466/147, 7559709/98, 9740641/25],
  ![126599/300, 539176/75, 8832588/121, 9740641/25],
  ![126599/300, 38879/6, 8751157/147, 986049/4],
  ![126599/300, 9706799/1600, 5249159/98, 986049/4],
  ![126599/300, 9706799/1600, 5249159/98, 188930452/841],
  ![806735/2209, 9706799/1600, 5249159/98, 188930452/841],
  ![806735/2209, 2312512/441, 5862048/121, 188930452/841],
  ![137222/441, 2312512/441, 5862048/121, 188930452/841]]

theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 4, 1, 1, 10, 0, 0, 1, 10, 9, 0, 1, 13, 0, 0, 0, 0, 12, 2, 0, 0, 0, 0, 3, 21, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨1/2,9/10,[331262772, 384096418, 386166287, 384523265, 386853593, 384612495, 386744886, 217032452, 217049591, 218380284, 145775128, 145861158, 105817732, 106079160, 70972422, 88319815, 100507421, 225993102],[1038254, 893508, 887837, 892339, 885954, 892094, 886252, 1718656, 1718515, 1707578, 2642408, 2640522, 3721915, 3712843, 5646871, 4498501, 3931876, 1645009],![119961658403640, 1615365024348, 203393791800, 4037512765],206677565911233816⟩

theorem priced : price.Valid (plan head history) Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel

def certificate : Certificate head where
  head := head_checked
  history := history
  price := price
  valid := valid
  priced := priced
  gradeCap := 311
  seedCap := 5243
  axisCap := 2621
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 208219222275605016
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate

end Checkpoint.HigherPinnedPrefix.Quart10

end Merged_CP_HigherPinnedQuart10

-- merge9 module CP_HigherPinnedHigher
section Merged_CP_HigherPinnedHigher

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000

namespace Checkpoint.HigherPinnedPrefix.Higher
open Checkpoint.LightPacket (Pricing Band)
open P1_7_4 (Mass)

def head : HigherPinnedHead.Spec := ⟨3974,3973,10,5,1⟩

theorem head_checked : HigherPinnedHead.Checked head := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  exact ⟨[2295, 2298, 2308, 2328], by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel, rfl⟩

def history : List Mass := [
  ![14456, 183810, 856192, 4854443],
  ![21447/2, 134821, 2454991/4, 13629105/4],
  ![45058/9, 590356/9, 2454991/4, 13629105/4],
  ![6209/2, 158253/4, 957293/3, 1798671],
  ![52122/25, 682082/25, 231438, 5148361/4],
  ![54715/36, 732725/36, 3348941/16, 1247679],
  ![31757/32, 409233/32, 440944/3, 790321],
  ![73681/121, 959773/121, 4341004/49, 25072785/49],
  ![73681/121, 959773/121, 4341004/49, 25072785/49],
  ![198116/441, 3331990/441, 7554305/98, 25072785/49],
  ![198116/441, 3331990/441, 7554305/98, 9740641/25],
  ![126599/300, 179597/25, 8832588/121, 9740641/25],
  ![126599/300, 32363/5, 2913823/49, 986049/4],
  ![126599/300, 9697223/1600, 2621909/49, 986049/4],
  ![126599/300, 9697223/1600, 2621909/49, 188598204/841],
  ![806735/2209, 9697223/1600, 2621909/49, 188598204/841],
  ![806735/2209, 2310272/441, 5862048/121, 188598204/841],
  ![137222/441, 2310272/441, 5862048/121, 188598204/841]]

theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 4, 1, 1, 10, 0, 0, 1, 10, 9, 0, 1, 13, 0, 0, 0, 0, 12, 2, 0, 0, 0, 0, 3, 21, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨1/2,9/10,[331060388, 384096418, 386166287, 384523265, 386853593, 384612495, 386744886, 217032452, 217049591, 218380284, 145775128, 145861158, 105817732, 106079160, 70972422, 88319815, 100507421, 225976422],[1038808, 893508, 887837, 892339, 885954, 892094, 886252, 1718656, 1718515, 1707578, 2642408, 2640522, 3721915, 3712843, 5646871, 4498501, 3931876, 1645146],![119952804326040, 1615382969568, 203378779800, 4037512765],206585838363481998⟩

theorem priced : price.Valid (plan head history) Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel

def certificate : Certificate head where
  head := head_checked
  history := history
  price := price
  valid := valid
  priced := priced
  gradeCap := 311
  seedCap := 5238
  axisCap := 2619
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 208130248345986798
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate

end Checkpoint.HigherPinnedPrefix.Higher

end Merged_CP_HigherPinnedHigher

-- merge9 module CP_HelperRescueGraph
section Merged_CP_HelperRescueGraph

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

namespace Checkpoint.HelperRescue.Graph
noncomputable section
open Finset Polynomial
open K1 (I K p)
open K1_14 (Jet atX jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (UsesSeed Ambient toJet)
open K1_14_2_2 (Active RowCaps mass weight)
open K1_14_2_2_2_1 (jetDegree jetDegree_le seedDegree seedDegree_le)
open P1_7_4 (Mass dotQ dotQ_mono_mass dotQ_scale_add massQ running weightedBill)
open Lower6960.EarlyJoinRescue (Plan Run Book graphShape regular regular_cut_count singular_count)
open Lower6960.EarlyJoinRescue.Invoice (rankB rankMarks pointMarks seedMarks ordinateMarks
  singularMarks regularCutMarks cutWeight pointLimit)
open Lower6960.Mid6971RescueGeometry (beforeCuts)
open LightPacket (Pricing)
open LightPacketGeometry (Model Family)
open Research6966 Research6969
open scoped Classical BigOperators Differential

local notation "bookPaid" => Lower6960.EarlyJoinRescue.Invoice.paid
local notation "bookLoss" => Lower6960.EarlyJoinRescue.Invoice.lossMarks

abbrev seedWeight (U : ℕ) : ℕ :=
  ⌈MarkedAdaptive.price 262144 133399 179720 * U⌉₊ + 4

abbrev ordWeight (r : ℕ) : ℕ :=
  ⌈MarkedAdaptive.price 262144 133399 179720 * r +
    ((262144-133399 : ℕ) : ℚ)/(179720-133399 : ℕ)⌉₊ + 4

def exitCredit (a U : ℕ) : Fin 4 → ℕ :=
  ![(seedWeight U)^2, 2*seedWeight U*ordWeight (a-1), 0, 0]

def cut (plan : Plan) (fee : Fin 3) (i : ℕ) : Mass :=
  fun k => weight (plan.cutShape i) fee k

def cutPrice (x : Pricing) (plan : Plan) (i : ℕ) : Mass :=
  fun k => (x.degreeRate i : ℚ)*cut plan 0 i k + (x.heightRate i : ℚ)*cut plan 1 i k

def runningPrice (x : Pricing) (plan : Plan) : Mass :=
  running (beforeCuts (rankWeight x plan) (cutPrice x plan)) plan.count

def extra (x : Pricing) (plan : Plan) : Mass :=
  fun k => max 0 ((x.retainedCredit k : ℚ) - runningPrice x plan k)

def loss (x : Pricing) (plan : Plan) : ℚ :=
  weightedBill plan.count (beforeCuts (rankWeight x plan) (cutPrice x plan))
    (beforeCuts (fun k => plan.initialCap k) plan.history) + rankRound x plan +
    dotQ (extra x plan) (plan.history (plan.count-1))

def fee (x : Pricing) (plan : Plan) (a U : ℕ) : ℕ :=
  (loss x plan).ceil.toNat +
    (weightedBill (plan.count-1) (cut plan 2) (fun _ k => plan.initialCap k)).ceil.toNat +
    ((p+1)*plan.initialCap 2+plan.initialCap 3) + plan.initialCap 0 + (2*a-1)*((p+1)*U)

structure Priced (x : Pricing) (plan : Plan) (a U : ℕ) : Prop where
  nonlinear : 2 ≤ a
  seeded : 0 < U
  tame : (2*a-1)*U < p
  tau_nonneg : 0 ≤ x.tau
  tau_le_one : x.tau ≤ 1
  rank_guard : rankB plan < p ∧ 0 ≤ rankWeight x plan 1 ∧ 0 ≤ rankWeight x plan 2
  rates : ∀ i : Fin (plan.count-1),
    MarkedAdaptive.price 262144 133399 179720 * U ≤ (x.degreeRate i.val : ℚ) ∧
    MarkedAdaptive.price 262144 133399 179720 * (a-1 : ℕ) ≤ (x.heightRate i.val : ℚ)
  credit : x.retainedCredit = exitCredit a U
  fee_le : fee x plan a U ≤ x.fee

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}
  {G : Jet} {plan : Plan} {x : Pricing} {R : Run F crt G plan}

private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ) ≤ q) : a ≤ q.ceil.toNat := by
  have c : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans c)

private theorem curve_count {a U : ℕ} (B : Book R) (checked : Priced x plan a U)
    (hiM : M.overhead.toNat ≤ 2328) (steps : B.steps = plan.count-1) (shapes : B.shape = plan.cutShape)
    (slope : G.natDegree = 1) (caps : RowCaps G (graphShape a U))
    (roots : ∀ γ ∈ Γ, jetAt G (M.label γ) (F.scalar γ) = 0)
    {i : ℕ} (hi : i < B.steps) :
    ((regularCutMarks B i).card : ℚ) ≤ dotQ (cutPrice x plan i) (massQ (B.lost i)) := by
  let T := regularCutMarks B i
  have sub : T ⊆ Γ := filter_subset _ _
  have deg := LightPacketRates.fixed_word F hiM sub
  have counted := regular_cut_count F sub (B.cut i)
    (fun γ hγ => (mem_filter.mp hγ).2.2) checked.nonlinear checked.seeded slope caps
    (fun γ hγ => roots γ (sub hγ)) (fun γ hγ => (mem_filter.mp hγ).2.1)
    (by decide : 0 < 133399) (by decide) deg.degree
  have split : (T.card : ℚ) ≤ MarkedAdaptive.price 262144 133399 179720 * U * (B.cut i).cost 0 +
      MarkedAdaptive.price 262144 133399 179720 * (a-1 : ℕ) * (B.cut i).cost 1 := by
    push_cast at counted
    linarith only [counted]
  obtain ⟨r,s⟩ := checked.rates ⟨i,steps ▸ hi⟩
  have cost (j : Fin 3) : ((B.cut i).cost j : ℚ) ≤ dotQ (cut plan j i) (massQ (B.lost i)) := by
    have eq : cutWeight B j = cut plan j := by unfold cutWeight cut; rw [shapes]
    rw [← eq]
    exact Lower6960.EarlyJoinRescue.Invoice.costQ B hi j
  calc
    _ ≤ (x.degreeRate i : ℚ)*(B.cut i).cost 0 + (x.heightRate i : ℚ)*(B.cut i).cost 1 :=
      split.trans (add_le_add (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right s (Nat.cast_nonneg _)))
    _ ≤ (x.degreeRate i : ℚ)*dotQ (cut plan 0 i) (massQ (B.lost i)) +
        (x.heightRate i : ℚ)*dotQ (cut plan 1 i) (massQ (B.lost i)) :=
      add_le_add (mul_le_mul_of_nonneg_left (cost 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (cost 1) (Nat.cast_nonneg _))
    _ = _ := by rw [dotQ_scale_add]; rfl

private theorem final_count {a U : ℕ} (B : Book R) (checked : Priced x plan a U)
    (hiM : M.overhead.toNat ≤ 2328) (slope : G.natDegree = 1) (prime : Prime G)
    (low : 2 ≤ jetDegree G) (caps : RowCaps G (graphShape a U))
    (roots : ∀ γ ∈ Γ, jetAt G (M.label γ) (F.scalar γ) = 0) :
    (Γ \ bookPaid B).card ≤ ∑ k, x.retainedCredit k * mass B.final k := by
  let T := Γ \ bookPaid B
  have sub : T ⊆ Γ := sdiff_subset
  obtain ⟨S, geo, mark⟩ := Lower6960.EarlyJoinRescue.Invoice.Book.surfaces B
  have active (J : Ideal Ambient) (hJ : J ∈ B.final) : Active J :=
    (R.parent_geom (Lower6960.EarlyJoinRescue.Invoice.Book.final_initial B hJ)).1
  have belongs (z : K) (hz : z ∈ T) := (Lower6960.EarlyJoinRescue.Invoice.Book.paid_or_regular B
    (sub hz) (roots z (sub hz))).resolve_left (mem_sdiff.mp hz).2
  obtain ⟨H,N,gp,eq,degree⟩ := HelperGraph.of_prime prime slope
  have hg : jetDegree G ≤ a := (jetDegree_le G a).mpr fun j i hn => (caps j i hn).1
  have nonlinear : 2 ≤ H.graphDegree := degree.symm ▸ low
  obtain ⟨f,proj⟩ := JointProjection.exists_product S (fun q hq => (geo q hq).1)
  have measures := JointProjection.measures proj B.final active (fun q hq => (geo q hq).2)
  have width (j i : ℕ) : ((N.poly.coeff j).coeff i).totalDegree ≤ U := by
    rw [eq]
    by_cases hz : (G.coeff j).coeff i = 0
    · simp [hz]
    · exact (caps j i hz).2.2
  have fit : 179720 ≤ Fintype.card I := by rw [Fintype.card_fin]; decide
  have counted := NativeSurfaceCount.regular_equation F sub proj.primitive.ne_zero N gp nonlinear
    checked.seeded width ((K1_14_4.seedDegree_le_iff ..).mp le_rfl)
    (d := 133399) (by omega) (by decide) (by decide) fit (by decide)
    (fun z hz => by simpa only [NativeGraphExceptional.den,NativeGraphExceptional.rhs,eq] using
      Lower6960.EarlyJoinRescue.graph_law slope (roots z (sub hz)))
    (fun z hz => by
      obtain ⟨q,hq,on⟩ := mark z (sub hz) (belongs z hz).2
      have hit := on _ (proj.vanishes hq)
      simpa [jetAt,NonlinearMarkRows.evaluate,NativeSurfaceCount.label,K1_14.graphEval] using hit)
    (fun z hz => by simpa only [NativeGraphExceptional.den,eq,regular,Lower6960.EarlyJoinRescue.denominator,
      NativeLostCurve.seed,NativeSurfaceCount.label] using (belongs z hz).1)
  have rounded := NativeSurfaceCount.round_price (bad := 0) (marks := T.card) (g := f.natDegree)
    (v := K1_14_4.seedDegree f) (r := H.graphDegree-1) (u := U) (n := Fintype.card I)
    (a := 179720) (d := 133399) (by simpa using counted)
  rw [show Fintype.card I = 262144 from Fintype.card_fin _] at rounded
  simp only [Nat.zero_add] at rounded
  change T.card ≤ f.natDegree*(seedWeight U)^2 +
    2*K1_14_4.seedDegree f*seedWeight U*ordWeight (H.graphDegree-1) at rounded
  have ord : ordWeight (H.graphDegree-1) ≤ ordWeight (a-1) := by
    apply Nat.add_le_add_right
    apply Int.toNat_le_toNat
    apply Int.ceil_mono
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left
    · exact_mod_cast Nat.sub_le_sub_right (degree.trans_le hg) 1
    · unfold MarkedAdaptive.price
      positivity
  have invoice := Nat.add_le_add (Nat.mul_le_mul_right ((seedWeight U)^2) measures.1)
    (Nat.mul_le_mul (Nat.mul_le_mul_right (seedWeight U) (Nat.mul_le_mul_left 2 measures.2)) ord)
  apply rounded.trans (invoice.trans_eq ?_)
  rw [checked.credit]
  rw [Fin.sum_univ_four]
  change _ = (seedWeight U)^2 * mass B.final 0 +
    (2*seedWeight U*ordWeight (a-1))*mass B.final 1 + 0*mass B.final 2 + 0*mass B.final 3
  ring

/-- Bill the actual helper roots after the early rescue cuts, then price the
surviving surfaces directly on the same native helper graph. -/
theorem count_of_run {a U : ℕ} (R : Run F crt G plan) (checked : Priced x plan a U)
    (hiM : M.overhead.toNat ≤ 2328) (prime : Prime G) (slope : G.natDegree = 1)
    (low : 2 ≤ jetDegree G) (caps : RowCaps G (graphShape a U)) (roots : ∀ γ ∈ Γ, jetAt G (M.label γ) (F.scalar γ) = 0) :
    Γ.card ≤ x.fee := by
  obtain ⟨B,steps,final,shapes,capacity⟩ := Book.early R (plan.count-1) (by have hp := plan.positive; omega)
  have phase : B.steps+1 = plan.count := by have hp := plan.positive; omega
  have cuts := sum_le_sum (fun i (mem : i∈range B.steps) =>
    curve_count B checked hiM steps shapes slope caps roots (mem_range.mp mem))
  have tally : ((bookLoss B).card : ℚ) ≤ (rankMarks R).card +
      ∑ i∈range B.steps, ((regularCutMarks B i).card : ℚ) := by
    exact_mod_cast (show (bookLoss B).card ≤ (rankMarks R).card +
      ∑ i∈range B.steps, (regularCutMarks B i).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have subtotal := tally.trans (add_le_add (rank_count R checked.tau_nonneg checked.tau_le_one checked.rank_guard hiM) cuts)
  have joint := B.joint_bill (rankWeight x plan) (cutPrice x plan)
  rw [phase,capacity] at joint
  let T := Γ \ bookPaid B
  have later : (T.card : ℚ) ≤ dotQ (runningPrice x plan) (massQ B.final) +
      dotQ (extra x plan) (plan.history (plan.count-1)) := by
    have count : (T.card : ℚ) ≤ ((∑ k, x.retainedCredit k * mass B.final k : ℕ) : ℚ) := by
      exact_mod_cast final_count B checked hiM slope prime low caps roots
    have cap (k : Fin 4) : massQ B.final k ≤ plan.history (plan.count-1) k := by
      rw [final]
      exact R.live_mass _ (by have hp := plan.positive; omega) k
    apply count.trans
    push_cast
    unfold dotQ
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have v : (x.retainedCredit k : ℚ) ≤ runningPrice x plan k + extra x plan k := by
      have e := le_max_right 0 ((x.retainedCredit k : ℚ) - runningPrice x plan k)
      unfold extra
      linarith
    change _ ≤ runningPrice x plan k * (mass B.final k : ℚ) + extra x plan k * plan.history (plan.count-1) k
    have positive : 0 ≤ extra x plan k := le_max_left 0 _
    have e := mul_le_mul_of_nonneg_left (cap k) positive
    have c := mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℚ) (mass B.final k))
    change extra x plan k * (mass B.final k : ℚ) ≤ _ at e
    linarith only [c,e]
  have joinedLoss : (bookLoss B).card + T.card ≤ (loss x plan).ceil.toNat := by
    apply card_round
    push_cast
    unfold loss
    change _ ≤ dotQ (runningPrice x plan) (massQ B.final) + _ at later
    unfold runningPrice at later
    linarith only [subtotal,joint,later]
  have points := card_round (Lower6960.EarlyJoinRescue.Invoice.point_bill B)
  have eq : cutWeight B 2 = cut plan 2 := by unfold cutWeight cut; rw [shapes]
  unfold pointLimit at points
  rw [steps,eq] at points
  have seed := Lower6960.EarlyJoinRescue.Invoice.seed_count R
  have ord := Lower6960.EarlyJoinRescue.Invoice.ordinate_count R
  have singular : (singularMarks (M := M) (F := F) G).card ≤ (2*a-1)*((p+1)*U) :=
    singular_count F prime slope caps checked.tame (fun z hz => roots z (mem_filter.mp hz).1)
      (fun _ hz => (mem_filter.mp hz).2)
  have union₀ := card_union_le ((bookLoss B ∪ pointMarks B) ∪ (seedMarks R ∪ ordinateMarks R))
    (singularMarks (M := M) (F := F) G)
  have union₁ := card_union_le (bookLoss B ∪ pointMarks B) (seedMarks R ∪ ordinateMarks R)
  have union₂ := card_union_le (bookLoss B) (pointMarks B)
  have union₃ := card_union_le (seedMarks R) (ordinateMarks R)
  have part : Γ.card ≤ T.card + (bookPaid B).card := card_le_card_sdiff_add_card
  have cost := checked.fee_le
  unfold fee at cost
  unfold Lower6960.EarlyJoinRescue.Invoice.paid at part
  omega

/-- A checked physical schedule for an early native graph invoice. -/
structure Certified (aLo aHi seedLo seedHi : ℕ) where
  plan : Plan
  price : Pricing
  sources : plan.Sources 2295 2328
  priced : Priced price plan aHi seedHi
  shape_eq : plan.primeShape = graphShape aHi seedHi
  slope_eq : plan.slopeFloor = 1
  degree_eq : plan.degree = aLo
  seed_eq : plan.seedFloor = seedLo
  floor_eq : plan.physicalFloor = aLo*128743-1
  nonlinear : 2 ≤ aLo
  positive : 0 < seedLo

/-- Count the actual roots of a prime slope-one helper via the checked
early schedule. The remaining geometry is paid on the helper itself. -/
theorem Certified.count {aLo aHi seedLo seedHi : ℕ} (C : Certified aLo aHi seedLo seedHi)
    (F : Family M Γ) (crt : CRTLift D) (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (degreeLo : aLo ≤ jetDegree G) (degreeHi : jetDegree G ≤ aHi)
    (vLo : seedLo ≤ seedDegree G) (vHi : seedDegree G ≤ seedHi) :
    (marks F G).card ≤ C.price.fee := by
  let F' := marked_family F G
  have res' : ∀ γ ∈ marks F G, MarkResidues D (M.label γ) (F'.scalar γ) :=
    fun γ hγ => res γ (mem_filter.mp hγ).1
  have roots : ∀ γ ∈ marks F G, jetAt G (M.label γ) (F'.scalar γ) = 0 :=
    fun _ hγ => (mem_filter.mp hγ).2
  have caps : RowCaps G (graphShape aHi seedHi) := by
    intro j i nz
    refine ⟨(jetDegree_le G aHi).mp degreeHi j i nz, ?_, (seedDegree_le G seedHi).mp vHi j i⟩
    change j ≤ 1
    rw [← slope]
    exact le_natDegree_of_ne_zero (fun zero => nz (by simp [zero]))
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model crt prime.irreducible (by omega)
  have lower := HelperWeightCap.weight_lower phys prime.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [slope] at lower
  have physical : C.plan.physicalFloor ≤
      RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw := by
    rw [C.floor_eq,Nat.mul_comm]
    have w : 128743 ≤ 131071-M.overhead.toNat := by omega
    have bound := (Nat.mul_le_mul w degreeLo).trans lower
    omega
  have seeded : UsesSeed G := by
    unfold UsesSeed
    by_contra! none
    exact (Nat.not_le_of_lt (C.positive.trans_le vLo)) ((seedDegree_le G 0).mpr none)
  obtain ⟨run⟩ := C.sources.run F' crt lo hi nodes res' phys prime
    (by rw [C.slope_eq,slope]) seeded (C.shape_eq.symm ▸ caps)
    (C.degree_eq.symm ▸ degreeLo) (C.seed_eq.symm ▸ vLo) physical
  exact count_of_run run C.priced hi prime slope (C.nonlinear.trans degreeLo) caps roots

#print axioms count_of_run
#print axioms Certified.count
end
end Checkpoint.HelperRescue.Graph

end Merged_CP_HelperRescueGraph
