import ProximityPrize.SubmissionLower.CP_HigherPinnedRescueSix
import ProximityPrize.SubmissionLower.CP_HelperRescueGraph
import ProximityPrize.SubmissionLower.CP_Batch_HelperRescueCubic27_aea8d87f220aa39f
import ProximityPrize.SubmissionLower.Z6969PoleFast
set_option Elab.async false

-- merge9 module CP_HigherPinnedRescueSeven
section Merged_CP_HigherPinnedRescueSeven

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Checkpoint.HigherPinnedPrefix.RescueSeven
open Checkpoint.MidJoinStockWindow
open Lower6960.EarlyJoinRescue (Plan graphShape)
open Checkpoint.LightPacket (Pricing)

private def row0 : Request := ⟨⟨⟨320,442,97,5419⟩,1001721692160,1076914191⟩,0,7,1,901200,11⟩
private theorem rank0 : P3_7_1.BankOK row0.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row0.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (320-2*97) 97=6*1001721692160 := by decide +kernel
    change 6*P1_7_1.nodeRows row0.bank.shape = 262144*P1_7_1_2.sixPerNode (320-2*97) 97 at h
    change P1_7_1.nodeRows row0.bank.shape = 1001721692160
    omega
  · exact ZPoleFast.certified_of_fast 442 97 1076914191 (by decide) (by decide +kernel)
private theorem covers0 : Cover (Triangular row0) 2328 2295 [2303, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row1 : Request := ⟨⟨⟨320,442,97,6096⟩,1001721692160,1076914191⟩,1,7,1,901200,11⟩
private theorem rank1 : P3_7_1.BankOK row1.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row1.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (320-2*97) 97=6*1001721692160 := by decide +kernel
    change 6*P1_7_1.nodeRows row1.bank.shape = 262144*P1_7_1_2.sixPerNode (320-2*97) 97 at h
    change P1_7_1.nodeRows row1.bank.shape = 1001721692160
    omega
  · exact ZPoleFast.certified_of_fast 442 97 1076914191 (by decide) (by decide +kernel)
private theorem covers1 : Cover (Triangular row1) 2328 2295 [2301, 2327, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row2 : Request := ⟨⟨⟨320,446,98,6858⟩,1009482203136,1117315496⟩,2,7,1,901200,11⟩
private theorem rank2 : P3_7_1.BankOK row2.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row2.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (320-2*98) 98=6*1009482203136 := by decide +kernel
    change 6*P1_7_1.nodeRows row2.bank.shape = 262144*P1_7_1_2.sixPerNode (320-2*98) 98 at h
    change P1_7_1.nodeRows row2.bank.shape = 1009482203136
    omega
  · exact ZPoleFast.certified_of_fast 446 98 1117315496 (by decide) (by decide +kernel)
private theorem covers2 : Cover (Triangular row2) 2328 2295 [2303, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row3 : Request := ⟨⟨⟨420,586,129,7715⟩,2279474462720,3319794917⟩,4,7,1,901200,11⟩
private theorem rank3 : P3_7_1.BankOK row3.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row3.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row3.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row3.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 586 129 3319794917 (by decide) (by decide +kernel)
private theorem covers3 : Cover (Triangular row3) 2328 2295 [2320, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row4 : Request := ⟨⟨⟨420,585,129,8679⟩,2279474462720,3301625792⟩,5,7,1,901200,11⟩
private theorem rank4 : P3_7_1.BankOK row4.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row4.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row4.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row4.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 585 129 3301625792 (by decide) (by decide +kernel)
private theorem covers4 : Cover (Triangular row4) 2328 2295 [2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row5 : Request := ⟨⟨⟨420,585,129,9763⟩,2279474462720,3301625792⟩,6,7,1,901200,11⟩
private theorem rank5 : P3_7_1.BankOK row5.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row5.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row5.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row5.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 585 129 3301625792 (by decide) (by decide +kernel)
private theorem covers5 : Cover (Triangular row5) 2328 2295 [2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row6 : Request := ⟨⟨⟨600,833,181,10983⟩,6533936840704,13362428343⟩,10,7,1,901200,11⟩
private theorem rank6 : P3_7_1.BankOK row6.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row6.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*181) 181=6*6533936840704 := by decide +kernel
    change 6*P1_7_1.nodeRows row6.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*181) 181 at h
    change P1_7_1.nodeRows row6.bank.shape = 6533936840704
    omega
  · exact ZPoleFast.certified_of_fast 833 181 13362428343 (by decide) (by decide +kernel)
private theorem covers6 : Cover (Triangular row6) 2328 2295 [2311, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row7 : Request := ⟨⟨⟨460,637,139,13899⟩,2955225333760,4598672534⟩,10,7,1,901200,11⟩
private theorem rank7 : P3_7_1.BankOK row7.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row7.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (460-2*139) 139=6*2955225333760 := by decide +kernel
    change 6*P1_7_1.nodeRows row7.bank.shape = 262144*P1_7_1_2.sixPerNode (460-2*139) 139 at h
    change P1_7_1.nodeRows row7.bank.shape = 2955225333760
    omega
  · exact ZPoleFast.certified_of_fast 637 139 4598672534 (by decide) (by decide +kernel)
private theorem covers7 : Cover (Triangular row7) 2328 2295 [2305, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row8 : Request := ⟨⟨⟨750,1042,227,15636⟩,12773446123520,32716945490⟩,18,7,1,901200,11⟩
private theorem rank8 : P3_7_1.BankOK row8.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row8.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (750-2*227) 227=6*12773446123520 := by decide +kernel
    change 6*P1_7_1.nodeRows row8.bank.shape = 262144*P1_7_1_2.sixPerNode (750-2*227) 227 at h
    change P1_7_1.nodeRows row8.bank.shape = 12773446123520
    omega
  · exact ZPoleFast.certified_of_fast 1042 227 32716945490 (by decide) (by decide +kernel)
private theorem covers8 : Cover (Triangular row8) 2328 2295 [2300, 2319, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row9 : Request := ⟨⟨⟨600,832,187,19788⟩,6696953446400,13651278355⟩,18,7,1,901200,11⟩
private theorem rank9 : P3_7_1.BankOK row9.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row9.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*187) 187=6*6696953446400 := by decide +kernel
    change 6*P1_7_1.nodeRows row9.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*187) 187 at h
    change P1_7_1.nodeRows row9.bank.shape = 6696953446400
    omega
  · exact ZPoleFast.certified_of_fast 832 187 13651278355 (by decide) (by decide +kernel)
private theorem covers9 : Cover (Triangular row9) 2328 2295 [2295, 2298, 2308, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row10 : Request := ⟨⟨⟨1150,1599,358,19788⟩,46937775538176,184799290710⟩,29,7,1,901200,11⟩
private theorem rank10 : P3_7_1.BankOK row10.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row10.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1150-2*358) 358=6*46937775538176 := by decide +kernel
    change 6*P1_7_1.nodeRows row10.bank.shape = 262144*P1_7_1_2.sixPerNode (1150-2*358) 358 at h
    change P1_7_1.nodeRows row10.bank.shape = 46937775538176
    omega
  · exact ZPoleFast.certified_of_fast 1599 358 184799290710 (by decide) (by decide +kernel)
private theorem covers10 : Cover (Triangular row10) 2328 2295 [2301, 2322, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row11 : Request := ⟨⟨⟨2100,2924,653,35655⟩,285047505289216,2057513656183⟩,60,7,1,901200,11⟩
private theorem rank11 : P3_7_1.BankOK row11.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row11.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2100-2*653) 653=6*285047505289216 := by decide +kernel
    change 6*P1_7_1.nodeRows row11.bank.shape = 262144*P1_7_1_2.sixPerNode (2100-2*653) 653 at h
    change P1_7_1.nodeRows row11.bank.shape = 285047505289216
    omega
  · exact ZPoleFast.certified_of_fast 2924 653 2057513656183 (by decide) (by decide +kernel)
private theorem covers11 : Cover (Triangular row11) 2328 2295 [2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row12 : Request := ⟨⟨⟨1400,1947,435,64247⟩,84503562813440,405192220845⟩,60,7,1,901200,11⟩
private theorem rank12 : P3_7_1.BankOK row12.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row12.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1400-2*435) 435=6*84503562813440 := by decide +kernel
    change 6*P1_7_1.nodeRows row12.bank.shape = 262144*P1_7_1_2.sixPerNode (1400-2*435) 435 at h
    change P1_7_1.nodeRows row12.bank.shape = 84503562813440
    omega
  · exact ZPoleFast.certified_of_fast 1947 435 405192220845 (by decide) (by decide +kernel)
private theorem covers12 : Cover (Triangular row12) 2328 2295 [2313, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row13 : Request := ⟨⟨⟨2850,3974,900,50764⟩,720461581516800,7091489221092⟩,90,7,1,901200,11⟩
private theorem rank13 : P3_7_1.BankOK row13.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row13.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2850-2*900) 900=6*720461581516800 := by decide +kernel
    change 6*P1_7_1.nodeRows row13.bank.shape = 262144*P1_7_1_2.sixPerNode (2850-2*900) 900 at h
    change P1_7_1.nodeRows row13.bank.shape = 720461581516800
    omega
  · exact ZPoleFast.certified_of_fast 3974 900 7091489221092 (by decide) (by decide +kernel)
private theorem covers13 : Cover (Triangular row13) 2328 2295 [2297, 2305, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row14 : Request := ⟨⟨⟨1800,2508,551,164837⟩,177448753823744,1100073393165⟩,90,7,1,901200,11⟩
private theorem rank14 : P3_7_1.BankOK row14.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row14.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1800-2*551) 551=6*177448753823744 := by decide +kernel
    change 6*P1_7_1.nodeRows row14.bank.shape = 262144*P1_7_1_2.sixPerNode (1800-2*551) 551 at h
    change P1_7_1.nodeRows row14.bank.shape = 177448753823744
    omega
  · exact ZPoleFast.certified_of_fast 2508 551 1100073393165 (by decide) (by decide +kernel)
private theorem covers14 : Cover (Triangular row14) 2328 2295 [2295, 2298, 2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

def plan : Plan where
  count := 15
  positive := by decide
  primeShape := graphShape 7 17
  bank i := ![row0.bank, row1.bank, row2.bank, row3.bank, row4.bank, row5.bank, row6.bank, row7.bank, row8.bank, row9.bank, row10.bank, row11.bank, row12.bank, row13.bank, row14.bank] i
  reserve i := ![0, 1, 2, 4, 5, 6, 10, 10, 18, 18, 29, 60, 60, 90, 90] i
  reserve_zero := by decide
  reserve_small := by intro i; fin_cases i <;> decide
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide
  initial_small := by intro k; fin_cases k <;> decide
  degree := 7
  slopeFloor := 1
  physicalFloor := 901200
  seedFloor := 11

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

def price : Pricing := ⟨1/5, 0,
  [45377094, 44820092, 42244058, 39086487, 36873531, 47033878, 37236616, 48239792, 38171587, 44543577, 52648035, 29236327, 52483817, 32409872, 61829061],
  [8941820, 9056574, 9617199, 10409874, 11049610, 8621078, 10939992, 8398948, 10667209, 9113542, 7676877, 13985770, 7702139, 12598137, 6507070], ![32820102160020, 3657129533724, 55646154900, 6941573487], 6562738850157419⟩

theorem priced : HelperRescue.Priced price plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro k; fin_cases k <;> decide +kernel

def certificate : HelperRescue.SlopeOne 10 7 7 17 where
  plan := plan
  price := price
  sources := sources
  priced := priced
  shape_eq := rfl
  slope_eq := rfl
  degree_eq := rfl
  seed_eq := rfl
  floor_eq := by decide
  gradeCap := 63
  seedCap := 725
  fee := 12364953841915079
  grade_bound := by decide +kernel
  seed_bound := by decide +kernel
  closes := by decide +kernel

#print axioms certificate

end Checkpoint.HigherPinnedPrefix.RescueSeven

end Merged_CP_HigherPinnedRescueSeven

-- merge9 module CP_HigherPinnedMain
section Merged_CP_HigherPinnedMain

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 3100000

namespace Checkpoint.HigherPinnedPrefix
noncomputable section
open Finset Polynomial
open K1 (K I)
open K1_14 (Jet Seeds Equation)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open LightPacketGeometry (Model Family word)
open Lower6960.PrefixRows (Common)
open DirectionalPrice (markAllowance)
open CombinedPacket (Cover)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {crt : CRTLift D}

private theorem finish {c : HigherPinnedHead.Spec} (A : Certificate c)
    {seedLower degree U : ℕ} (B : HelperRescue.SlopeOne seedLower degree degree U)
    (F : Family M Γ) (crt : CRTLift D) (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (known : Common (LightRows.space crt (word M)) G) (prime : Prime G)
    (slope : G.natDegree=1) (grade : jetDegree G=degree)
    (needDegree : c.degree≤jetDegree G) (needSeed : c.seed≤seedDegree G)
    (small : seedLower+1≤seedDegree G) (large : seedDegree G≤U)
    {rescueAxis : ℕ}
    (axis : ∀ Q : Cover F crt (exceptional F G),
      KoalaRect.axisDegree Q.equation 1≤B.seedCap →
      (∀ q∈Q.parents,G∈q.asIdeal) → KoalaRect.axisDegree Q.equation 1≤rescueAxis)
    (arithmetic : CombinedTerminal.Arithmetic (A.fee+B.fee) (A.seedCap+B.seedCap) (A.axisCap+rescueAxis)) :
    Γ.card≤markAllowance := by
  obtain ⟨Q,bill,_,seeds,width,owner⟩ :=
    B.cover F crt lo hi nodes res prime slope grade.ge grade.le small large
  exact A.count_with_rescue F crt lo hi nodes res known slope needDegree needSeed Q bill seeds
    (axis Q width owner) arithmetic

/-- Count the actual marked family once the common helper has slope one
and jet degree at least four. The common-head exclusion supplies all
upper bounds used by the finite prefix certificates. -/
theorem count (F : Family M Γ) (crt : CRTLift D)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (known : Common (LightRows.space crt (word M)) G) (slope : G.natDegree=1)
    (degree : 4≤jetDegree G) : Γ.card≤markAllowance := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)
  have prime := known.1.prime
  obtain ⟨_,degreeHi,_,windows⟩ := HeadLimits.limits crt (word M) lo hi known
  have bounds := windows slope
  obtain ⟨j,i,hit⟩ := known.2.2.1
  have positive := hit.trans_le ((K1_14_2_2_2_1.seedDegree_le G _).mp le_rfl j i)
  by_cases small : seedDegree G≤12
  · exact count_small F crt lo hi nodes res known slope degree degreeHi positive small
  have large : 13≤seedDegree G := by omega
  by_cases quartic : jetDegree G=4
  · have limit := bounds.2.1 degree
    have onAxis (Q : Cover F crt (exceptional F G)) (owner : ∀ q∈Q.parents,G∈q.asIdeal) :=
      quartic_rescue_axis Q lo hi prime slope quartic (by omega) (by omega) owner
    by_cases a : seedDegree G≤14
    · apply finish Quart13.certificate RescueQuart13.certificate F crt lo hi nodes res known prime slope quartic
        degree large large a (fun Q _ owner=>onAxis Q owner)
      apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel
    by_cases b : seedDegree G≤20
    · have enough : 15≤seedDegree G := by omega
      apply finish Quart15.certificate RescueQuart15.certificate F crt lo hi nodes res known prime slope quartic
        degree enough enough b (fun Q _ owner=>onAxis Q owner)
      apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel
    by_cases c : seedDegree G≤40
    · have enough : 21≤seedDegree G := by omega
      apply finish Quart21.certificate RescueQuart21.certificate F crt lo hi nodes res known prime slope quartic
        degree enough enough c (fun Q _ owner=>onAxis Q owner)
      apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel
    have enough : 41≤seedDegree G := by omega
    apply finish Quart41.certificate RescueQuart41.certificate F crt lo hi nodes res known prime slope quartic
      degree enough enough limit (fun Q _ owner=>onAxis Q owner)
    apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel
  have atLeastFive : 5≤jetDegree G := by omega
  by_cases five : jetDegree G=5
  · have limit := bounds.2.2.1 atLeastFive
    apply finish Big.certificate RescueFive.certificate F crt lo hi nodes res known prime slope five
      atLeastFive large (by omega) limit (fun _ w _=>w)
    apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel
  by_cases six : jetDegree G=6
  · have limit := bounds.2.2.2.1 six.ge
    apply finish Big.certificate RescueSix.certificate F crt lo hi nodes res known prime slope six
      atLeastFive large (by omega) limit (fun _ w _=>w)
    apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel
  have seven : jetDegree G=7 := by omega
  have limit := bounds.2.2.2.2 seven.ge
  apply finish Big.certificate RescueSeven.certificate F crt lo hi nodes res known prime slope seven
    atLeastFive large (by omega) limit (fun _ w _=>w)
  apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel

#print axioms count
end
end Checkpoint.HigherPinnedPrefix

end Merged_CP_HigherPinnedMain
