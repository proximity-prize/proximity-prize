import ProximityPrize.SubmissionLower.CP_HelperRescueGraphDegreeFive
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.CP_HelperRescueGraph
set_option Elab.async false

-- merge9 module CP_HelperRescueGraphDegreeSixSeven
section Merged_CP_HelperRescueGraphDegreeSixSeven

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Checkpoint.HelperRescue.Graph.DegreeSixSeven
open Checkpoint.MidJoinStockWindow
open Lower6960.EarlyJoinRescue (Plan graphShape)
open Checkpoint.LightPacket (Pricing)

private def row0 : Request := ⟨⟨⟨420,586,129,8679⟩,2279474462720,3319794917⟩,0,6,1,772457,1⟩
private theorem rank0 : P3_7_1.BankOK row0.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row0.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row0.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row0.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 586 129 3319794917 (by decide) (by decide +kernel)
private theorem covers0 : Cover (Triangular row0) 2328 2295 [2299, 2316, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row1 : Request := ⟨⟨⟨420,586,129,9763⟩,2279474462720,3319794917⟩,1,6,1,772457,1⟩
private theorem rank1 : P3_7_1.BankOK row1.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row1.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row1.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row1.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 586 129 3319794917 (by decide) (by decide +kernel)
private theorem covers1 : Cover (Triangular row1) 2328 2295 [2310, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row2 : Request := ⟨⟨⟨460,637,143,12355⟩,3019150196736,4700599764⟩,4,6,1,772457,1⟩
private theorem rank2 : P3_7_1.BankOK row2.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row2.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (460-2*143) 143=6*3019150196736 := by decide +kernel
    change 6*P1_7_1.nodeRows row2.bank.shape = 262144*P1_7_1_2.sixPerNode (460-2*143) 143 at h
    change P1_7_1.nodeRows row2.bank.shape = 3019150196736
    omega
  · exact ZPoleFast.certified_of_fast 637 143 4700599764 (by decide) (by decide +kernel)
private theorem covers2 : Cover (Triangular row2) 2328 2295 [2298, 2312, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row3 : Request := ⟨⟨⟨600,837,184,15636⟩,6615717642240,13743840558⟩,7,6,1,772457,1⟩
private theorem rank3 : P3_7_1.BankOK row3.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row3.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row3.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row3.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers3 : Cover (Triangular row3) 2328 2295 [2323, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row4 : Request := ⟨⟨⟨800,1116,245,19788⟩,15634922209280,43283555522⟩,13,6,1,772457,1⟩
private theorem rank4 : P3_7_1.BankOK row4.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row4.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*245) 245=6*15634922209280 := by decide +kernel
    change 6*P1_7_1.nodeRows row4.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*245) 245 at h
    change P1_7_1.nodeRows row4.bank.shape = 15634922209280
    omega
  · exact ZPoleFast.certified_of_fast 1116 245 43283555522 (by decide) (by decide +kernel)
private theorem covers4 : Cover (Triangular row4) 2328 2295 [2296, 2302, 2321, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row5 : Request := ⟨⟨⟨1150,1599,358,35655⟩,46937775538176,184799290710⟩,29,6,1,772457,1⟩
private theorem rank5 : P3_7_1.BankOK row5.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row5.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1150-2*358) 358=6*46937775538176 := by decide +kernel
    change 6*P1_7_1.nodeRows row5.bank.shape = 262144*P1_7_1_2.sixPerNode (1150-2*358) 358 at h
    change P1_7_1.nodeRows row5.bank.shape = 46937775538176
    omega
  · exact ZPoleFast.certified_of_fast 1599 358 184799290710 (by decide) (by decide +kernel)
private theorem covers5 : Cover (Triangular row5) 2328 2295 [2296, 2302, 2320, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row6 : Request := ⟨⟨⟨2700,3761,840,57109⟩,605764266229760,5628637917726⟩,60,6,1,772457,1⟩
private theorem rank6 : P3_7_1.BankOK row6.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row6.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2700-2*840) 840=6*605764266229760 := by decide +kernel
    change 6*P1_7_1.nodeRows row6.bank.shape = 262144*P1_7_1_2.sixPerNode (2700-2*840) 840 at h
    change P1_7_1.nodeRows row6.bank.shape = 605764266229760
    omega
  · exact ZPoleFast.certified_of_fast 3761 840 5628637917726 (by decide) (by decide +kernel)
private theorem covers6 : Cover (Triangular row6) 2328 2295 [2297, 2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row7 : Request := ⟨⟨⟨1150,1599,358,102908⟩,46937775538176,184799290710⟩,42,6,1,772457,1⟩
private theorem rank7 : P3_7_1.BankOK row7.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row7.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1150-2*358) 358=6*46937775538176 := by decide +kernel
    change 6*P1_7_1.nodeRows row7.bank.shape = 262144*P1_7_1_2.sixPerNode (1150-2*358) 358 at h
    change P1_7_1.nodeRows row7.bank.shape = 46937775538176
    omega
  · exact ZPoleFast.certified_of_fast 1599 358 184799290710 (by decide) (by decide +kernel)
private theorem covers7 : Cover (Triangular row7) 2328 2295 [2297, 2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row8 : Request := ⟨⟨⟨2700,3759,840,422931⟩,605764266229760,5619002596705⟩,120,6,1,772457,1⟩
private theorem rank8 : P3_7_1.BankOK row8.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row8.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2700-2*840) 840=6*605764266229760 := by decide +kernel
    change 6*P1_7_1.nodeRows row8.bank.shape = 262144*P1_7_1_2.sixPerNode (2700-2*840) 840 at h
    change P1_7_1.nodeRows row8.bank.shape = 605764266229760
    omega
  · exact ZPoleFast.certified_of_fast 3759 840 5619002596705 (by decide) (by decide +kernel)
private theorem covers8 : Cover (Triangular row8) 2328 2295 [2295, 2298, 2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

def plan : Plan where
  count := 9
  positive := by decide
  primeShape := graphShape 7 12
  bank i := ![row0.bank, row1.bank, row2.bank, row3.bank, row4.bank, row5.bank, row6.bank, row7.bank, row8.bank] i
  reserve i := ![0, 1, 4, 7, 13, 29, 60, 42, 120] i
  reserve_zero := by decide
  reserve_small := by intro i; fin_cases i <;> decide
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide
  initial_small := by intro k; fin_cases k <;> decide
  degree := 6
  slopeFloor := 1
  physicalFloor := 772457
  seedFloor := 1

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

def price : Pricing := ⟨9/10, 4/5,
  [4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902],
  [2334956, 2334956, 2334956, 2334956, 2334956, 2334956, 2334956, 2334956], ![21807984689604, 21808031388624, 0, 0], 26460845882565620⟩

theorem priced : Priced price plan 7 12 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · funext k; fin_cases k <;> decide +kernel

def certificate : Certified 6 7 1 12 where
  plan := plan
  price := price
  sources := sources
  priced := priced
  shape_eq := rfl
  slope_eq := rfl
  degree_eq := rfl
  seed_eq := rfl
  floor_eq := by decide
  nonlinear := by decide
  positive := by decide

#print axioms certificate

end Checkpoint.HelperRescue.Graph.DegreeSixSeven

end Merged_CP_HelperRescueGraphDegreeSixSeven

-- merge9 module CP_HelperRescueGraphHigher
section Merged_CP_HelperRescueGraphHigher

set_option autoImplicit false
set_option Elab.async false

namespace Checkpoint.HelperRescue.Graph
noncomputable section
open Polynomial
open K1 (K I)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open LightPacketGeometry (Model Family)
open scoped Classical

/-- Pay the actual slope-one helper roots at all jet degrees from four
through seven and all positive seed degrees through twelve. -/
theorem higher_count {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (degreeLo : 4 ≤ jetDegree G) (degreeHi : jetDegree G ≤ 7)
    (seedLo : 1 ≤ seedDegree G) (seedHi : seedDegree G ≤ 12) :
    (marks F G).card ≤ 29603551300518614 := by
  by_cases quartic : jetDegree G = 4
  · exact quartic_count F crt lo hi nodes res prime slope quartic seedLo seedHi
  by_cases quintic : jetDegree G = 5
  · exact (DegreeFive.certificate.count F crt lo hi nodes res prime slope quintic.ge quintic.le seedLo seedHi).trans
      (by decide)
  exact (DegreeSixSeven.certificate.count F crt lo hi nodes res prime slope (by omega) degreeHi seedLo seedHi).trans
    (by decide)

#print axioms higher_count

end
end Checkpoint.HelperRescue.Graph

end Merged_CP_HelperRescueGraphHigher

-- merge9 module CP_HigherPinnedSmall
section Merged_CP_HigherPinnedSmall

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 2400000
namespace Checkpoint.HigherPinnedPrefix
noncomputable section
open Finset Polynomial
open K1 (K I)
open K1_14 (Jet Seeds Equation)
open K1_14_1 (CRTLift PoleData MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open LightPacketGeometry (Model Family word)
open Lower6960.PrefixRows (Common)
open HelperRescue.Graph
open DirectionalPrice (markAllowance)
open scoped Classical

/-- Count the full marked family when the known slope-one helper has jet
degree four through seven and at most twelve seed degrees. -/
theorem count_small {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295≤M.overhead.toNat) (hi : M.overhead.toNat≤2328)
    (nodes : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (res : ∀ z∈Γ,MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (known : Common (LightRows.space crt (word M)) G) (slope : G.natDegree=1)
    (degree : 4≤jetDegree G) (upper : jetDegree G≤7) (seed : 1≤seedDegree G) (small : seedDegree G≤12) :
    Γ.card≤markAllowance := by
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)
  have prime := known.1.prime
  by_cases quartic : jetDegree G=4
  · by_cases tiny : seedDegree G≤3
    · have roots := Quart1To3.certificate.count F crt lo hi nodes res prime slope quartic.ge quartic.le seed tiny
      apply Quart1.certificate.count_with_root_fee F crt lo hi nodes res known slope degree seed roots
      apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel
    by_cases low : seedDegree G≤6
    · have enough : 4≤seedDegree G := by omega
      have roots := Quart4To6.certificate.count F crt lo hi nodes res prime slope quartic.ge quartic.le enough low
      apply Quart4.certificate.count_with_root_fee F crt lo hi nodes res known slope degree enough roots
      apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel
    by_cases mid : seedDegree G≤9
    · have enough : 7≤seedDegree G := by omega
      have roots := Quart7To9.certificate.count F crt lo hi nodes res prime slope quartic.ge quartic.le enough mid
      apply Quart7.certificate.count_with_root_fee F crt lo hi nodes res known slope degree enough roots
      apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel
    have enough : 10≤seedDegree G := by omega
    have roots := quartic_count F crt lo hi nodes res prime slope quartic seed small
    apply Quart10.certificate.count_with_root_fee F crt lo hi nodes res known slope degree enough roots
    apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel
  have above : 5≤jetDegree G := by omega
  have roots := higher_count F crt lo hi nodes res prime slope degree upper seed small
  apply Higher.certificate.count_with_root_fee F crt lo hi nodes res known slope above seed roots
  apply CombinedTerminal.Arithmetic.of_endpoints <;> decide +kernel

#print axioms count_small
end
end Checkpoint.HigherPinnedPrefix

end Merged_CP_HigherPinnedSmall

-- merge9 module CP_HigherPinnedQuart13
section Merged_CP_HigherPinnedQuart13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000

namespace Checkpoint.HigherPinnedPrefix.Quart13
open Checkpoint.LightPacket (Pricing Band)
open P1_7_4 (Mass)

def head : HigherPinnedHead.Spec := ⟨3844,3844,10,4,13⟩

theorem head_checked : HigherPinnedHead.Checked head := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  exact ⟨[2295, 2298, 2308, 2328], by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel, rfl⟩

def history : List Mass := [
  ![14456, 183810, 856192, 4854443],
  ![21447/2, 529701/4, 2411479/4, 3296230],
  ![45058/9, 580255/9, 2411479/4, 3296230],
  ![6209/2, 621875/16, 2821633/9, 5220152/3],
  ![52122/25, 670427/25, 231438, 5148361/4],
  ![54715/36, 60046/3, 411657/2, 1207016],
  ![31757/32, 804221/64, 145927, 790321],
  ![73681/121, 943197/121, 4266671/49, 24255640/49],
  ![73681/121, 943197/121, 4266671/49, 24255640/49],
  ![198116/441, 1095814/147, 7454331/98, 24255640/49],
  ![198116/441, 1095814/147, 7454331/98, 9740641/25],
  ![126599/300, 1063337/150, 14459637/200, 9740641/25],
  ![126599/300, 380327/60, 8562241/147, 986049/4],
  ![126599/300, 9520067/1600, 738475/14, 986049/4],
  ![126599/300, 9520067/1600, 738475/14, 182451616/841],
  ![806735/2209, 9520067/1600, 738475/14, 182451616/841],
  ![806735/2209, 2268832/441, 5770266/121, 182451616/841],
  ![137222/441, 2268832/441, 5770266/121, 182451616/841]]

theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 2, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 4, 1, 1, 11, 0, 0, 1, 10, 9, 0, 1, 13, 0, 0, 0, 0, 12, 2, 0, 0, 0, 0, 3, 22, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨1/2,9/10,[327316284, 384096418, 386166287, 384523265, 386853593, 384612495, 386744886, 217032452, 217049591, 218380284, 145775128, 145861158, 105817732, 106079160, 70972422, 88319815, 100507421, 224985154],[1050216, 893508, 887837, 892339, 885954, 892094, 886252, 1718656, 1718515, 1707578, 2642408, 2640522, 3721915, 3712843, 5646871, 4498501, 3931876, 1653293],![119426619446280, 1616452235996, 202486638600, 4037512765],204659797701710471⟩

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
  seedCap := 5144
  axisCap := 2572
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 206367851181820631
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate

end Checkpoint.HigherPinnedPrefix.Quart13

end Merged_CP_HigherPinnedQuart13

-- merge9 module CP_HigherPinnedQuart15
section Merged_CP_HigherPinnedQuart15

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000

namespace Checkpoint.HigherPinnedPrefix.Quart15
open Checkpoint.LightPacket (Pricing Band)
open P1_7_4 (Mass)

def head : HigherPinnedHead.Spec := ⟨3755,3755,10,4,15⟩

theorem head_checked : HigherPinnedHead.Checked head := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  exact ⟨[2295, 2298, 2308, 2328], by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel, rfl⟩

def history : List Mass := [
  ![14456, 183810, 856192, 4854443],
  ![21447/2, 523115/4, 2381575/4, 6439825/2],
  ![45058/9, 573313/9, 2381575/4, 6439825/2],
  ![6209/2, 614221/16, 2787101/9, 5099290/3],
  ![52122/25, 662417/25, 231438, 5148361/4],
  ![54715/36, 356093/18, 1627493/8, 1179070],
  ![31757/32, 794431/64, 3604031/25, 790321],
  ![73681/121, 931805/121, 4215585/49, 23694050/49],
  ![73681/121, 931805/121, 4215585/49, 23694050/49],
  ![198116/441, 3256826/441, 150727/2, 23694050/49],
  ![198116/441, 3256826/441, 150727/2, 46877420/121],
  ![126599/300, 1053547/150, 7164003/100, 46877420/121],
  ![126599/300, 374809/60, 8439065/147, 986049/4],
  ![126599/300, 1879663/320, 738475/14, 986049/4],
  ![126599/300, 1879663/320, 738475/14, 178227320/841],
  ![806735/2209, 1879663/320, 738475/14, 178227320/841],
  ![806735/2209, 248928/49, 5698443/121, 178227320/841],
  ![137222/441, 248928/49, 5698443/121, 178227320/841]]

theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 2, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 5, 1, 1, 11, 0, 0, 1, 10, 9, 0, 1, 13, 0, 0, 0, 0, 12, 2, 0, 0, 0, 0, 3, 22, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨1/2,9/10,[324743116, 384096418, 386166287, 384523265, 386853593, 384612495, 386744886, 217032452, 217049591, 218380284, 145775128, 145861158, 105817732, 106079160, 70972422, 88319815, 100507421, 224238851],[1063376, 893508, 887837, 892339, 885954, 892094, 886252, 1718656, 1718515, 1707578, 2642408, 2640522, 3721915, 3712843, 5646871, 4498501, 3931876, 1659427],![119030466887820, 1617257426824, 201814965900, 4037512765],203323072941233274⟩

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
  seedCap := 5080
  axisCap := 2540
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 205154329867024494
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate

end Checkpoint.HigherPinnedPrefix.Quart15

end Merged_CP_HigherPinnedQuart15

-- merge9 module CP_HigherPinnedQuart21
section Merged_CP_HigherPinnedQuart21

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000

namespace Checkpoint.HigherPinnedPrefix.Quart21
open Checkpoint.LightPacket (Pricing Band)
open P1_7_4 (Mass)

def head : HigherPinnedHead.Spec := ⟨3494,3494,10,4,21⟩

theorem head_checked : HigherPinnedHead.Checked head := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  exact ⟨[2295, 2298, 2308, 2328], by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel, rfl⟩

def history : List Mass := [
  ![14456, 183810, 856192, 4854443],
  ![21447/2, 503801/4, 576240, 2996105],
  ![45058/9, 552955/9, 576240, 2996105],
  ![6209/2, 591775/16, 2685833/9, 4744852/3],
  ![52122/25, 638927/25, 231438, 5148361/4],
  ![54715/36, 171913/9, 785689/4, 1097116],
  ![31757/32, 765721/64, 138983, 18636996/25],
  ![73681/121, 898397/121, 4065771/49, 22047140/49],
  ![73681/121, 898397/121, 4065771/49, 22047140/49],
  ![198116/441, 3167042/441, 7184131/98, 22047140/49],
  ![198116/441, 3167042/441, 7184131/98, 43619096/121],
  ![126599/300, 1024837/150, 13941987/200, 43619096/121],
  ![126599/300, 358627/60, 6871560/121, 11565140/49],
  ![126599/300, 9041267/1600, 738475/14, 11565140/49],
  ![126599/300, 9041267/1600, 738475/14, 35200489/169],
  ![806735/2209, 9041267/1600, 738475/14, 35200489/169],
  ![806735/2209, 239648/49, 5487816/121, 35200489/169],
  ![137222/441, 239648/49, 5487816/121, 35200489/169]]

theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 5, 1, 1, 11, 0, 0, 1, 10, 10, 0, 1, 13, 0, 0, 0, 0, 12, 2, 0, 0, 0, 0, 3, 22, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨1/2,9/10,[317197084, 384096418, 386166287, 384523265, 386853593, 384612495, 386744886, 217032452, 217049591, 218380284, 145775128, 145861158, 105817732, 106079160, 70972422, 88319815, 100507421, 222050254],[1101966, 893508, 887837, 892339, 885954, 892094, 886252, 1718656, 1718515, 1707578, 2642408, 2640522, 3721915, 3712843, 5646871, 4498501, 3931876, 1677415],![117868715828280, 1619618464436, 199845228600, 4037512765],199425509051927338⟩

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
  seedCap := 4890
  axisCap := 2445
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 201618070557235498
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate

end Checkpoint.HigherPinnedPrefix.Quart21

end Merged_CP_HigherPinnedQuart21

-- merge9 module CP_HigherPinnedQuart41
section Merged_CP_HigherPinnedQuart41

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000

namespace Checkpoint.HigherPinnedPrefix.Quart41
open Checkpoint.LightPacket (Pricing Band)
open P1_7_4 (Mass)

def head : HigherPinnedHead.Spec := ⟨2736,2735,10,4,41⟩

theorem head_checked : HigherPinnedHead.Checked head := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  exact ⟨[2295, 2298, 2308, 2328], by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel, rfl⟩

def history : List Mass := [
  ![14456, 183810, 856192, 4854443],
  ![21447/2, 111918, 576240, 2941225],
  ![45058/9, 493792/9, 2243429/4, 10728631/4],
  ![6209/2, 32909, 2391535/9, 3714809/3],
  ![52122/25, 570662/25, 231438, 3714809/3],
  ![54715/36, 205451/12, 2816601/16, 858947],
  ![31757/32, 341143/32, 3098359/25, 14591157/25],
  ![73681/121, 801309/121, 3630392/49, 398161],
  ![73681/121, 801309/121, 3630392/49, 398161],
  ![198116/441, 322902/49, 6598569/98, 398161],
  ![198116/441, 322902/49, 6598569/98, 34149982/121],
  ![126599/300, 470701/75, 25640331/400, 34149982/121],
  ![126599/300, 15580/3, 21084231/400, 16298109/80],
  ![126599/300, 8003639/1600, 34393792/729, 16298109/80],
  ![126599/300, 8003639/1600, 34393792/729, 129837772/729],
  ![806735/2209, 8003639/1600, 34393792/729, 129837772/729],
  ![806735/2209, 1914112/441, 78011304/1849, 129837772/729],
  ![137222/441, 1914112/441, 78011304/1849, 129837772/729]]

theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 5, 1, 1, 11, 0, 0, 1, 11, 11, 0, 1, 14, 0, 0, 0, 0, 14, 2, 0, 0, 0, 0, 3, 23, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨1/2,9/10,[295267332, 384096418, 386166287, 384523265, 386853593, 384612495, 386744886, 217032452, 217049591, 218380284, 145775128, 145861158, 105817732, 106079160, 70972422, 88319815, 100507421, 217396293],[1214115, 893508, 887837, 892339, 885954, 892094, 886252, 1718656, 1718515, 1707578, 2642408, 2640522, 3721915, 3712843, 5646871, 4498501, 3931876, 1715666],![115398300250260, 1624639252332, 195656663700, 4037512765],188835213029636608⟩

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
  seedCap := 4340
  axisCap := 2170
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 191796073779708988
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate

end Checkpoint.HigherPinnedPrefix.Quart41

end Merged_CP_HigherPinnedQuart41

-- merge9 module CP_HigherPinnedBig
section Merged_CP_HigherPinnedBig

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 28000
set_option maxHeartbeats 5500000

namespace Checkpoint.HigherPinnedPrefix.Big
open Checkpoint.LightPacket (Pricing Band)
open P1_7_4 (Mass)

def head : HigherPinnedHead.Spec := ⟨3513,3513,10,5,13⟩

theorem head_checked : HigherPinnedHead.Checked head := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  exact ⟨[2295, 2298, 2308, 2328], by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel,
    by decide, by decide, by decide +kernel, rfl⟩

def history : List Mass := [
  ![14456, 183810, 856192, 4854443],
  ![21447/2, 505207/4, 576240, 6024795/2],
  ![45058/9, 554437/9, 576240, 6024795/2],
  ![6209/2, 593409/16, 299245, 1590218],
  ![52122/25, 640637/25, 231438, 5148361/4],
  ![54715/36, 344719/18, 1575463/8, 1103082],
  ![31757/32, 767811/64, 3483999/25, 18738342/25],
  ![73681/121, 900829/121, 4076677/49, 22167030/49],
  ![73681/121, 900829/121, 4076677/49, 22167030/49],
  ![198116/441, 3173578/441, 7198799/98, 22167030/49],
  ![198116/441, 3173578/441, 7198799/98, 43856292/121],
  ![126599/300, 342309/50, 1746261/25, 43856292/121],
  ![126599/300, 23987/4, 6871560/121, 11628030/49],
  ![126599/300, 9067259/1600, 738475/14, 11628030/49],
  ![126599/300, 9067259/1600, 738475/14, 35200489/169],
  ![806735/2209, 9067259/1600, 738475/14, 35200489/169],
  ![806735/2209, 2162912/441, 5503149/121, 35200489/169],
  ![137222/441, 2162912/441, 5503149/121, 35200489/169]]

theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 5, 1, 1, 11, 0, 0, 1, 10, 10, 0, 1, 13, 0, 0, 0, 0, 12, 2, 0, 0, 0, 0, 3, 22, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing :=
  ⟨1/2,9/10,[317746412, 384096418, 386166287, 384523265, 386853593, 384612495, 386744886, 217032452, 217049591, 218380284, 145775128, 145861158, 105817732, 106079160, 70972422, 88319815, 100507421, 222209577],[1099157, 893508, 887837, 892339, 885954, 892094, 886252, 1718656, 1718515, 1707578, 2642408, 2640522, 3721915, 3712843, 5646871, 4498501, 3931876, 1676105],![117953287663140, 1619446306968, 199988619300, 4037512765],199707997762948293⟩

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
  seedCap := 4904
  axisCap := 2452
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 201874257427614993
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate

end Checkpoint.HigherPinnedPrefix.Big

end Merged_CP_HigherPinnedBig
