import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBooks_b634d5ddd86726d9
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalCatalogue
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeNormalPlans1
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgeSmall
import ProximityPrize.SubmissionLower.CP_MidJoinStockWindow
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBridgeNormalPower0_1117b00e7fe1677d
set_option Elab.async false

-- merge9 module CP_EarlyJoinBridgeNormalPlans2
section Merged_CP_EarlyJoinBridgeNormalPlans2

set_option Elab.async false

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Research6969.EarlyJoinBridgeNormalData.Seed9
open Lower6960
open EarlyJoinBridgeRescue
open EarlyJoinBridgeNormalPacket
open Checkpoint.EarlyJoinBridgePhysical TransitionBanks

def plan : EarlyJoinBridgeRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,9⟩
  bank i := ![bank236 115771, bank244 130242, bank252 130242, bank252 146522, bank251 164837, bank245 185441, bank270 208621, bank302 234698, bank303 264035, bank331 334168, bank303 334168] i
  reserve i := ![0, 1, 2, 3, 4, 4, 8, 10, 13, 20, 16] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308119
  seedFloor := 9

theorem sources : plan.Sources 2412 2432 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank244 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank251 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank302 234698
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 264035
    · exact Checkpoint.EarlyJoinBridgeRanks.rank331 334168
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover541⟩
    · exact ⟨_, cover542⟩
    · exact ⟨_, cover543⟩
    · exact ⟨_, cover544⟩
    · exact ⟨_, cover546⟩
    · exact ⟨_, cover545⟩
    · exact ⟨_, cover547⟩
    · exact ⟨_, cover548⟩
    · exact ⟨_, cover549⟩
    · exact ⟨_, cover551⟩
    · exact ⟨_, cover550⟩

def price : NormalPrice := ⟨9, 95/100, 80/100, ![1859801653980, 218154176476, 4978671019, 553195300], 22441328493623586⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal7 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal7.plan Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal7.price
    plan price EarlyJoinBridgeBooks.primary9 EarlyJoinBridgeBooks.rescue9 where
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
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 9))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 9 ≤ seedDegree G)
    (floor : 308119 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary9 EarlyJoinBridgeBooks.rescue9) :=
  EarlyJoinBridgeNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal7.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal7.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal7.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 9))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 9 ≤ seedDegree G)
    (floor : 308119 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary9 EarlyJoinBridgeBooks.rescue9,
      P.mainGrade=335 ∧ P.rescueGrade=319 :=
  EarlyJoinBridgeNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal7.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal7.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal7.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinBridgeNormalData.Seed9

namespace Research6969.EarlyJoinBridgeNormalData.Seed10
open Lower6960
open EarlyJoinBridgeRescue
open EarlyJoinBridgeNormalPacket
open Checkpoint.EarlyJoinBridgePhysical TransitionBanks

def plan : EarlyJoinBridgeRescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,10⟩
  bank i := ![bank245 102908, bank245 115771, bank245 130242, bank252 146522, bank270 164837, bank252 185441, bank303 208621, bank315 234698, bank315 264035, bank270 334168, bank332 297039] i
  reserve i := ![0, 1, 2, 4, 6, 6, 10, 13, 16, 13, 20] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308065
  seedFloor := 10

theorem sources : plan.Sources 2412 2432 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank315 234698
    · exact Checkpoint.EarlyJoinBridgeRanks.rank315 264035
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 334168
    · exact Checkpoint.EarlyJoinBridgeRanks.rank332 297039
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover530⟩
    · exact ⟨_, cover531⟩
    · exact ⟨_, cover532⟩
    · exact ⟨_, cover533⟩
    · exact ⟨_, cover535⟩
    · exact ⟨_, cover534⟩
    · exact ⟨_, cover536⟩
    · exact ⟨_, cover538⟩
    · exact ⟨_, cover539⟩
    · exact ⟨_, cover537⟩
    · exact ⟨_, cover540⟩

def price : NormalPrice := ⟨10, 95/100, 80/100, ![2066446164240, 219432614688, 5625286740, 562538500], 19766146750690131⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal8 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal8.plan Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal8.price
    plan price EarlyJoinBridgeBooks.primary10 EarlyJoinBridgeBooks.rescue10 where
  main_fee := by decide +kernel
  rescue_fee := by decide +kernel
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 315
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel


open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 10))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 10 ≤ seedDegree G)
    (floor : 308065 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary10 EarlyJoinBridgeBooks.rescue10) :=
  EarlyJoinBridgeNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal8.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal8.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal8.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 10))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 10 ≤ seedDegree G)
    (floor : 308065 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary10 EarlyJoinBridgeBooks.rescue10,
      P.mainGrade=335 ∧ P.rescueGrade=315 :=
  EarlyJoinBridgeNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal8.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal8.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal8.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinBridgeNormalData.Seed10

namespace Research6969.EarlyJoinBridgeNormalData.Seed11
open Lower6960
open EarlyJoinBridgeRescue
open EarlyJoinBridgeNormalPacket
open Checkpoint.EarlyJoinBridgePhysical TransitionBanks

def plan : EarlyJoinBridgeRescue.Plan where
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
  physicalFloor := 308006
  seedFloor := 11

theorem sources : plan.Sources 2412 2432 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank244 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank251 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank244 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank314 264035
    · exact Checkpoint.EarlyJoinBridgeRanks.rank331 297039
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 297039
    · exact Checkpoint.EarlyJoinBridgeRanks.rank347 334168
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

def price : NormalPrice := ⟨11, 95/100, 80/100, ![2273090674500, 220711052900, 7348298100, 668038800], 19517367782571992⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal9 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal9.plan Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal9.price
    plan price EarlyJoinBridgeBooks.primary11 EarlyJoinBridgeBooks.rescue11 where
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
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 11))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 11 ≤ seedDegree G)
    (floor : 308006 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary11 EarlyJoinBridgeBooks.rescue11) :=
  EarlyJoinBridgeNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal9.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal9.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal9.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 11))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 11 ≤ seedDegree G)
    (floor : 308006 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary11 EarlyJoinBridgeBooks.rescue11,
      P.mainGrade=335 ∧ P.rescueGrade=319 :=
  EarlyJoinBridgeNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal9.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal9.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal9.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinBridgeNormalData.Seed11

namespace Research6969.EarlyJoinBridgeNormalData.Seed12
open Lower6960
open EarlyJoinBridgeRescue
open EarlyJoinBridgeNormalPacket
open Checkpoint.EarlyJoinBridgePhysical TransitionBanks

def plan : EarlyJoinBridgeRescue.Plan where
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
  physicalFloor := 307941
  seedFloor := 12

theorem sources : plan.Sources 2412 2432 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank302 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank315 297039
    · exact Checkpoint.EarlyJoinBridgeRanks.rank347 297039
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

def price : NormalPrice := ⟨12, 95/100, 80/100, ![2479734653940, 221989487828, 8016323172, 668038800], 17514676890249442⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal10 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal10.plan Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal10.price
    plan price EarlyJoinBridgeBooks.primary12 EarlyJoinBridgeBooks.rescue12 where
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
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 12))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 12 ≤ seedDegree G)
    (floor : 307941 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary12 EarlyJoinBridgeBooks.rescue12) :=
  EarlyJoinBridgeNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal10.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal10.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal10.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 12))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 12 ≤ seedDegree G)
    (floor : 307941 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary12 EarlyJoinBridgeBooks.rescue12,
      P.mainGrade=335 ∧ P.rescueGrade=319 :=
  EarlyJoinBridgeNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal10.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal10.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal10.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinBridgeNormalData.Seed12

end Merged_CP_EarlyJoinBridgeNormalPlans2

-- merge9 module CP_EarlyJoinBridgeNormalPlans3
section Merged_CP_EarlyJoinBridgeNormalPlans3

set_option Elab.async false

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Research6969.EarlyJoinBridgeNormalData.Seed13
open Lower6960
open EarlyJoinBridgeRescue
open EarlyJoinBridgeNormalPacket
open Checkpoint.EarlyJoinBridgePhysical TransitionBanks

def plan : EarlyJoinBridgeRescue.Plan where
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
  physicalFloor := 307870
  seedFloor := 13

theorem sources : plan.Sources 2412 2432 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank315 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 264035
    · exact Checkpoint.EarlyJoinBridgeRanks.rank332 234698
    · exact Checkpoint.EarlyJoinBridgeRanks.rank314 422931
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

def price : NormalPrice := ⟨13, 90/100, 80/100, ![2686379164200, 223267926040, 7312870450, 562538500], 15292788460501070⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal11 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal11.plan Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal11.price
    plan price EarlyJoinBridgeBooks.primary13 EarlyJoinBridgeBooks.rescue13 where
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
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 13))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 13 ≤ seedDegree G)
    (floor : 307870 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary13 EarlyJoinBridgeBooks.rescue13) :=
  EarlyJoinBridgeNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal11.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal11.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal11.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 13))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 13 ≤ seedDegree G)
    (floor : 307870 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary13 EarlyJoinBridgeBooks.rescue13,
      P.mainGrade=335 ∧ P.rescueGrade=256 :=
  EarlyJoinBridgeNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal11.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal11.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal11.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinBridgeNormalData.Seed13

namespace Research6969.EarlyJoinBridgeNormalData.Seed14
open Lower6960
open EarlyJoinBridgeRescue
open EarlyJoinBridgeNormalPacket
open Checkpoint.EarlyJoinBridgePhysical TransitionBanks

def plan : EarlyJoinBridgeRescue.Plan where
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
  physicalFloor := 307794
  seedFloor := 14

theorem sources : plan.Sources 2412 2432 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank255 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank251 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank244 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank269 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank315 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank347 264035
    · exact Checkpoint.EarlyJoinBridgeRanks.rank347 334168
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

def price : NormalPrice := ⟨14, 90/100, 80/100, ![2893023674460, 224546364252, 9352376748, 668038800], 14874216734215474⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal12 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal12.plan Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal12.price
    plan price EarlyJoinBridgeBooks.primary14 EarlyJoinBridgeBooks.rescue14 where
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
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 14))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 14 ≤ seedDegree G)
    (floor : 307794 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary14 EarlyJoinBridgeBooks.rescue14) :=
  EarlyJoinBridgeNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal12.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal12.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal12.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 14))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 14 ≤ seedDegree G)
    (floor : 307794 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary14 EarlyJoinBridgeBooks.rescue14,
      P.mainGrade=335 ∧ P.rescueGrade=293 :=
  EarlyJoinBridgeNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal12.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal12.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal12.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinBridgeNormalData.Seed14

namespace Research6969.EarlyJoinBridgeNormalData.Seed15
open Lower6960
open EarlyJoinBridgeRescue
open EarlyJoinBridgeNormalPacket
open Checkpoint.EarlyJoinBridgePhysical TransitionBanks

def plan : EarlyJoinBridgeRescue.Plan where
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
  physicalFloor := 307712
  seedFloor := 15

theorem sources : plan.Sources 2412 2432 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank244 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank251 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank302 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank332 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank347 297039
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

def price : NormalPrice := ⟨15, 90/100, 80/100, ![3099668184720, 225824802464, 10020403536, 668038800], 13117604053493418⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal13 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal13.plan Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal13.price
    plan price EarlyJoinBridgeBooks.primary15 EarlyJoinBridgeBooks.rescue15 where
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
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 15))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 15 ≤ seedDegree G)
    (floor : 307712 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary15 EarlyJoinBridgeBooks.rescue15) :=
  EarlyJoinBridgeNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal13.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal13.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal13.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 15))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 15 ≤ seedDegree G)
    (floor : 307712 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary15 EarlyJoinBridgeBooks.rescue15,
      P.mainGrade=335 ∧ P.rescueGrade=293 :=
  EarlyJoinBridgeNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal13.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal13.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal13.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinBridgeNormalData.Seed15

namespace Research6969.EarlyJoinBridgeNormalData.Seed16
open Lower6960
open EarlyJoinBridgeRescue
open EarlyJoinBridgeNormalPacket
open Checkpoint.EarlyJoinBridgePhysical TransitionBanks

def plan : EarlyJoinBridgeRescue.Plan where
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
  physicalFloor := 307622
  seedFloor := 16

theorem sources : plan.Sources 2412 2432 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank302 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank332 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank347 264035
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

def price : NormalPrice := ⟨16, 90/100, 80/100, ![3306312164160, 227103237392, 10688428608, 668038800], 11573212592562725⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal14 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal14.plan Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal14.price
    plan price EarlyJoinBridgeBooks.primary16 EarlyJoinBridgeBooks.rescue16 where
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
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 16))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 16 ≤ seedDegree G)
    (floor : 307622 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary16 EarlyJoinBridgeBooks.rescue16) :=
  EarlyJoinBridgeNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal14.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal14.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal14.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 16))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 16 ≤ seedDegree G)
    (floor : 307622 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary16 EarlyJoinBridgeBooks.rescue16,
      P.mainGrade=335 ∧ P.rescueGrade=293 :=
  EarlyJoinBridgeNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal14.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal14.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal14.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinBridgeNormalData.Seed16

end Merged_CP_EarlyJoinBridgeNormalPlans3

-- merge9 module CP_EarlyJoinBridgeNormalPlans4
section Merged_CP_EarlyJoinBridgeNormalPlans4

set_option Elab.async false

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Research6969.EarlyJoinBridgeNormalData.Seed17
open Lower6960
open EarlyJoinBridgeRescue
open EarlyJoinBridgeNormalPacket
open Checkpoint.EarlyJoinBridgePhysical TransitionBanks

def plan : EarlyJoinBridgeRescue.Plan where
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
  physicalFloor := 307524
  seedFloor := 17

theorem sources : plan.Sources 2412 2432 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank332 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank347 234698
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

def price : NormalPrice := ⟨17, 90/100, 80/100, ![3512956674420, 228381675604, 11356455396, 668038800], 10980962451608600⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal15 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal15.plan Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal15.price
    plan price EarlyJoinBridgeBooks.primary17 EarlyJoinBridgeBooks.rescue17 where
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
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 17))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 17 ≤ seedDegree G)
    (floor : 307524 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary17 EarlyJoinBridgeBooks.rescue17) :=
  EarlyJoinBridgeNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal15.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal15.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal15.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 17))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 17 ≤ seedDegree G)
    (floor : 307524 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary17 EarlyJoinBridgeBooks.rescue17,
      P.mainGrade=335 ∧ P.rescueGrade=293 :=
  EarlyJoinBridgeNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal15.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal15.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal15.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinBridgeNormalData.Seed17

namespace Research6969.EarlyJoinBridgeNormalData.Seed18
open Lower6960
open EarlyJoinBridgeRescue
open EarlyJoinBridgeNormalPacket
open Checkpoint.EarlyJoinBridgePhysical TransitionBanks

def plan : EarlyJoinBridgeRescue.Plan where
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
  physicalFloor := 307420
  seedFloor := 18

theorem sources : plan.Sources 2412 2432 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank347 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank332 264035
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

def price : NormalPrice := ⟨18, 85/100, 80/100, ![3719601184680, 229660113816, 12024482184, 668038800], 9265937573564717⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

open Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal16 (plan price valid sources priced) in
def bounds : NormalBounds Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal16.plan Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal16.price
    plan price EarlyJoinBridgeBooks.primary18 EarlyJoinBridgeBooks.rescue18 where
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
open Mid6971RescueGeometry (Model Family word)
open Research6966

theorem packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 18))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 18 ≤ seedDegree G)
    (floor : 307420 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary18 EarlyJoinBridgeBooks.rescue18) :=
  EarlyJoinBridgeNormalPacket.of_normal F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal16.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal16.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal16.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor


theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (graphShape 2 18))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed : 18 ≤ seedDegree G)
    (floor : 307420 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : EarlyJoinBridgeNormalPacket.Pair F Crt G EarlyJoinBridgeBooks.primary18 EarlyJoinBridgeBooks.rescue18,
      P.mainGrade=335 ∧ P.rescueGrade=246 :=
  EarlyJoinBridgeNormalPacket.of_normal_with_grades F Crt
    Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal16.valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal16.priced Lower6960.EarlyJoinBridgeMainCases.HighQuadraticFinal16.sources sources priced bounds lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6969.EarlyJoinBridgeNormalData.Seed18

end Merged_CP_EarlyJoinBridgeNormalPlans4

-- merge9 module CP_EarlyJoinBridgeNormalSelect
section Merged_CP_EarlyJoinBridgeNormalSelect

set_option Elab.async false

section Z6969Source0829
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue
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
open Mid6971RescueGeometry (Model Family word)
open scoped Classical
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (i : Fin 18)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (EarlyJoinBridgeRescue.graphShape 2 (seed i)))
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed_lower : seed i ≤ seedDegree G)
    (physical : floor i ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G (mainBook i) (rescueBook i),
      P.mainGrade=savedMainGrade i ∧ P.rescueGrade=savedRescueGrade i := by
  fin_cases i
  · exact EarlyJoinBridgeNormalData.Seed1.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed2.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed3.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed4.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed5.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed6.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed7.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed8.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed9.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed10.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed11.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed12.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed13.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed14.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed15.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed16.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed17.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical
  · exact EarlyJoinBridgeNormalData.Seed18.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical


end
end Research6969.EarlyJoinBridgeNormalPacket.NormalCatalogue
end Z6969Source0829

end Merged_CP_EarlyJoinBridgeNormalSelect

-- merge9 module CP_EarlyJoinBridgeMainPlans10
section Merged_CP_EarlyJoinBridgeMainPlans10

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases0
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 15, 21, 15, 25, 21, 30, 40, 40, 65, 65, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank16 1778, bank24 1838, bank33 2191, bank42 2497, bank52 2900, bank65 3612, bank83 5597, bank93 2947, bank89 8176, bank123 3616, bank168 4492, bank122 24063, bank147 6388, bank199 9241, bank158 51722, bank211 10626, bank171 201573] i
  head := src1387
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14755, 170982, 794759, 4098931],
    ![24861/2, 283387/2, 1293113/2, 6551461/2],
    ![53228/9, 621046/9, 622300, 3161284],
    ![29433/8, 331971/8, 1001564/3, 15023812/9],
    ![5468/3, 382411/18, 864259/4, 8954617/8],
    ![36739/32, 432943/32, 1203554/9, 6235009/9],
    ![86036/121, 1007962/121, 4552042/49, 23704600/49],
    ![86036/121, 1007962/121, 4552042/49, 23704600/49],
    ![254619/484, 3644285/484, 1091415/16, 22874939/49],
    ![254619/484, 3644285/484, 1091415/16, 8684809/25],
    ![254619/484, 3644285/484, 1091415/16, 8684809/25],
    ![254619/484, 819496/121, 14345632/225, 59114368/225],
    ![254619/484, 819496/121, 14345632/225, 27538206/121],
    ![41249/100, 819496/121, 14345632/225, 27538206/121],
    ![41249/100, 610711/100, 9454240/169, 27538206/121],
    ![41249/100, 7310680/1323, 21050998/441, 85396081/400],
    ![480716/1323, 7310680/1323, 21050998/441, 85396081/400],
    ![480716/1323, 28894852/5329, 2243857/48, 213444],
    ![1826342/5329, 28894852/5329, 2243857/48, 213444]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 12, 0, 0, 3, 20, 19, 3, 0, 0, 0, 0, 3, 23, 22, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 3 1 385916 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 8174, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1387⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_16_1778
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_33_2191
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_93_2947
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_25_89_8176
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_168_4492
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_147_6388
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_211_10626
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 80/100, [358647564, 356396580, 357398106, 357571189, 357751774, 358365782, 188859074, 188866086, 188900511, 125852357, 87998777, 125917758, 76864796, 73151109, 99350135, 94048835, 109203280, 151720217, 241800140], [963980, 970152, 967406, 966931, 966436, 964753, 2005722, 2005637, 2005222, 3101252, 4518204, 3099423, 5204673, 5478042, 3983806, 4212985, 3607239, 2539377, 1516273],
  ![128352350314800, 1598590944880, 217620126000, 4295383200], 201896531850468283⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 6, 6, 6, 9, 12, 9, 14, 15, 11, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases0


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases1
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 65, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank16 1778, bank24 1838, bank28 2005, bank33 2191, bank42 2497, bank52 2900, bank65 3612, bank83 5597, bank83 2752, bank123 3616, bank122 24063, bank147 6388, bank199 9241, bank158 51722, bank211 10626, bank171 201573] i
  head := src1388
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14880, 170369, 791781, 4020327],
    ![24861/2, 281641/2, 2570221/4, 12947431/4],
    ![53228/9, 617263/9, 622300, 3161284],
    ![29433/8, 659771/16, 2985874/9, 14845526/9],
    ![62542/25, 712392/25, 411025/2, 16194385/16],
    ![5468/3, 380083/18, 411025/2, 16194385/16],
    ![36739/32, 107581/8, 1203554/9, 6235009/9],
    ![86036/121, 1001851/121, 4524591/49, 23423300/49],
    ![86036/121, 1001851/121, 4524591/49, 23423300/49],
    ![254619/484, 3627407/484, 1091415/16, 45206969/98],
    ![254619/484, 3627407/484, 1091415/16, 11113952/25],
    ![254619/484, 813676/121, 4747216/75, 58412864/225],
    ![41249/100, 813676/121, 4747216/75, 58412864/225],
    ![41249/100, 1213371/200, 2727129/49, 206383504/841],
    ![41249/100, 7261210/1323, 21050998/441, 223918671/1058],
    ![480716/1323, 7261210/1323, 21050998/441, 223918671/1058],
    ![480716/1323, 28702016/5329, 2243857/48, 223918671/1058],
    ![1826342/5329, 28702016/5329, 2243857/48, 223918671/1058]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 12, 0, 3, 20, 20, 3, 0, 0, 0, 0, 3, 23, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 3 2 385916 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 8077, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1388⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_16_1778
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_28_2005
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_33_2191
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_147_6388
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_211_10626
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 80/100, [357350668, 357282902, 357279163, 357133150, 355390221, 356594952, 356888435, 162501166, 162477607, 162381925, 162428242, 78776582, 78759359, 98672379, 89848447, 103831948, 151567728, 241681304], [967536, 967722, 967732, 968132, 972911, 969608, 968803, 2360053, 2360444, 2362036, 2361266, 5072582, 5073772, 4012423, 4424890, 3794568, 2541914, 1517250],
  ![128289269789280, 1598719298596, 217513173600, 4513579560], 200613576995407072⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 14, 14, 11, 12, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases1


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases10
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 8, 12, 18, 21, 21, 40, 65, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank24 1838, bank37 2039, bank50 2450, bank63 2899, bank89 3732, bank123 3616, bank83 5597, bank147 6388, bank158 51722, bank211 10626, bank171 201573] i
  head := src1681
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15640, 166868, 770013, 3583539],
    ![24861/2, 252139/2, 1149893/2, 5160057/2],
    ![29433/8, 294647/8, 2667908/9, 3944348/3],
    ![17323/9, 168742/9, 1517767/8, 6563541/8],
    ![81680/81, 802780/81, 904196/9, 1314425/3],
    ![81680/81, 802780/81, 904196/9, 1314425/3],
    ![250508/361, 2453472/361, 11054244/169, 48053232/169],
    ![250508/361, 715336/121, 60568, 15519872/75],
    ![254619/484, 715336/121, 60568, 15519872/75],
    ![254619/484, 538667/100, 2423914/49, 15519872/75],
    ![480716/1323, 538667/100, 2423914/49, 15519872/75],
    ![480716/1323, 25443684/5329, 26926284/625, 112911876/625],
    ![1826342/5329, 25443684/5329, 26926284/625, 112911876/625]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 5 9 643194 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6438, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1681⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_12_63_2899
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_18_89_3732
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_147_6388
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_211_10626
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [332047066, 331517077, 330499655, 330435805, 148383232, 148366630, 148490619, 36646026, 68969432, 97123150, 103853873, 144629835, 236374885], [1036913, 1038366, 1041156, 1041331, 2594883, 2595159, 2593097, 11126964, 5820456, 4077837, 3793643, 2669589, 1560897],
  ![125472516455700, 1604451633560, 212737396500, 4512478810], 183436587628736007⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 7, 7, 7, 29, 16, 11, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases10


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases11
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 75, 105, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank19 1656, bank24 1838, bank28 2005, bank37 2039, bank42 2497, bank52 2900, bank65 3612, bank83 5597, bank83 2752, bank123 3616, bank122 24063, bank159 6076, bank199 9241, bank187 32183, bank230 14067, bank172 88577, bank171 201573] i
  head := src1682
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14995, 163708, 755097, 3627573],
    ![24861/2, 244039/2, 556384, 2569609],
    ![6218, 175676/3, 556384, 2479032],
    ![29433/8, 71243/2, 2580608/9, 3668648/3],
    ![62542/25, 616298/25, 411025/2, 4020025/4],
    ![17323/9, 326009/18, 366673/2, 3052383/4],
    ![36739/32, 373921/32, 1203554/9, 14952036/25],
    ![86036/121, 870244/121, 3933404/49, 17365200/49],
    ![86036/121, 870244/121, 3933404/49, 17365200/49],
    ![254619/484, 2944892/441, 3328102/49, 17365200/49],
    ![254619/484, 2944892/441, 3328102/49, 8239488/25],
    ![254619/484, 62576/11, 60568, 204304],
    ![41249/100, 62576/11, 60568, 204304],
    ![41249/100, 104041/20, 48422, 188356],
    ![41249/100, 6195820/1323, 5232894/121, 41501331/242],
    ![1960504/5329, 6195820/1323, 5232894/121, 41501331/242],
    ![1960504/5329, 231995/51, 370360/9, 1299895/8],
    ![1872696/5329, 231995/51, 370360/9, 1299895/8],
    ![1826342/5329, 231995/51, 370360/9, 1299895/8]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 4, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 5 16 643194 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 5988, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1682⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_2_19_1656
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_4_28_2005
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_13_83_2752
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_122_24063
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_159_6076
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_187_32183
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_105_230_14067
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_172_88577
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [316708766, 316345251, 315656929, 315717926, 315387921, 314963438, 316103421, 147449300, 147453511, 147289335, 147337548, 71621464, 71628157, 83000186, 88488764, 123742077, 100725873, 138974961, 233896006], [1105324, 1107185, 1110708, 1110396, 1112085, 1114257, 1108423, 2610418, 2610348, 2613079, 2612277, 5599667, 5599135, 4805911, 4493485, 3160269, 3925718, 2793624, 1581287],
  ![124156677904920, 1607129637344, 210506405400, 5370128300], 173584867816737414⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 13, 12, 9, 11, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases11


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases12
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 8, 12, 18, 21, 21, 40, 65, 75, 75] i
  bank i := ![bank3 1490, bank10 1603, bank24 1838, bank37 2039, bank50 2450, bank63 2899, bank89 3732, bank123 3616, bank83 5597, bank147 6388, bank158 51722, bank211 10626, bank171 201573] i
  head := src1760
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15640, 167084, 771237, 3594699],
    ![24861/2, 253435/2, 1155833/2, 5217765/2],
    ![29433/8, 296195/8, 2681876/9, 3988460/3],
    ![17323/9, 169660/9, 1525939/8, 6636945/8],
    ![81680/81, 807100/81, 909020/9, 1329125/3],
    ![81680/81, 807100/81, 909020/9, 1329125/3],
    ![250508/361, 2466720/361, 11113428/169, 48590640/169],
    ![250508/361, 719656/121, 60568, 3138688/15],
    ![254619/484, 719656/121, 60568, 3138688/15],
    ![254619/484, 108331/20, 2437234/49, 3138688/15],
    ![480716/1323, 108331/20, 2437234/49, 3138688/15],
    ![480716/1323, 25586820/5329, 26926284/625, 112911876/625],
    ![1826342/5329, 25586820/5329, 26926284/625, 112911876/625]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 13, 0, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 6 1 771833 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6510, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1760⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_37_2039
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_8_50_2450
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_12_63_2899
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_18_89_3732
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_123_3616
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_40_147_6388
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_211_10626
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [333511258, 333448103, 332721037, 331689630, 148946676, 148798054, 148733031, 36788937, 69206913, 97508350, 104018099, 144743022, 236463093], [1032899, 1033072, 1035065, 1037893, 2585511, 2587983, 2589065, 11083785, 5798925, 4061573, 3787317, 2667106, 1560172],
  ![125519339026260, 1604356464132, 212816783700, 4504954440], 184292032760645227⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 7, 7, 7, 29, 16, 11, 10, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases12


namespace Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases13
open Lower6960.EarlyJoinBridgeMain
open Research6969.TransitionBanks
open Checkpoint.EarlyJoinBridgePhysical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 7, 10, 15, 15, 21, 30, 65, 65, 75] i
  bank i := ![bank3 1490, bank10 1603, bank24 1838, bank36 2062, bank42 2497, bank52 2900, bank65 3612, bank93 2947, bank83 5597, bank139 4862, bank199 9241, bank158 51722, bank171 201573] i
  head := src1761
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15193, 166993, 771586, 3664518],
    ![24861/2, 252373/2, 2301931/4, 10340953/4],
    ![29433/8, 589853/16, 2670430/9, 11856938/9],
    ![34345/18, 336545/18, 3056241/16, 6650981/8],
    ![36739/32, 193211/16, 1203554/9, 16108147/25],
    ![86036/121, 899413/121, 4064433/49, 18707900/49],
    ![86036/121, 899413/121, 4064433/49, 18707900/49],
    ![86036/121, 899413/121, 4064433/49, 38022194/121],
    ![254619/484, 3025454/441, 1091415/16, 38022194/121],
    ![254619/484, 871291/150, 7817594/147, 31364762/147],
    ![694280/1323, 918850/189, 10525499/242, 119227382/675],
    ![480716/1323, 918850/189, 10525499/242, 119227382/675],
    ![1826342/5329, 918850/189, 10525499/242, 119227382/675]]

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
  · exact Checkpoint.EarlyJoinBridgeHist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 1, 7, 0, 0, 1, 10, 10, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2412 (Band.near).last EarlyJoinBridgeHelper.helperBank 128638 6 2 771833 := by
  refine ⟨?_, Checkpoint.EarlyJoinBridgeRanks.rank154 6451, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover1761⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_0_3_1490
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_1_10_1603
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_3_24_1838
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_5_36_2062
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_7_42_2497
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_10_52_2900
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_65_3612
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_15_93_2947
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_21_83_5597
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_30_139_4862
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_199_9241
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_65_158_51722
    · exact Checkpoint.EarlyJoinBridgeFreeRows.free_75_171_201573
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [329709449, 329157230, 329090072, 328302980, 329492083, 115460038, 113571836, 58791969, 86878009, 95587373, 94443752, 145486723, 237031392], [1043322, 1044836, 1045020, 1047179, 1043918, 3391886, 3455523, 6861004, 4575548, 4142683, 4193062, 2650794, 1555497],
  ![125821003501440, 1603742236188, 213328252800, 4275069900], 182979427528502676⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.EarlyJoinBridgeMain.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.near price plan [3, 3, 3, 3, 3, 9, 10, 18, 13, 11, 12, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases13

end Merged_CP_EarlyJoinBridgeMainPlans10

-- merge9 module CP_EarlyJoinBridgeRescuePlans5
section Merged_CP_EarlyJoinBridgeRescuePlans5

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons36
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,40⟩
  bank i := ![bank134 4282, bank143 4282, bank143 4817, bank155 5419, bank157 5419, bank193 7715, bank204 10983, bank228 12355, bank243 22261, bank338 64247, bank352 91474] i
  reserve i := ![0, 1, 2, 3, 4, 8, 13, 20, 40, 145, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 40

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank143 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank143 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank155 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank157 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 7715
    · exact Checkpoint.EarlyJoinBridgeRanks.rank204 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank243 22261
    · exact Checkpoint.EarlyJoinBridgeRanks.rank338 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank352 91474
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1110⟩
    · exact ⟨_, cover1111⟩
    · exact ⟨_, cover1112⟩
    · exact ⟨_, cover1113⟩
    · exact ⟨_, cover1114⟩
    · exact ⟨_, cover1115⟩
    · exact ⟨_, cover1116⟩
    · exact ⟨_, cover1117⟩
    · exact ⟨_, cover1118⟩
    · exact ⟨_, cover1121⟩
    · exact ⟨_, cover1122⟩

def price : EarlyPrice := ⟨3, 40, 10, 65/100, 60/100, ![1424406966436, 187214713668, 33852906236, 1692661182], 874459701810973⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons36


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons4
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,8⟩
  bank i := ![bank220 50764, bank227 50764, bank227 57109, bank227 72277, bank252 91474, bank270 115771, bank315 185441, bank266 375939, bank359 334168, bank384 422931] i
  reserve i := ![0, 1, 2, 4, 10, 16, 32, 32, 65, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 8

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank220 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank315 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank266 375939
    · exact Checkpoint.EarlyJoinBridgeRanks.rank359 334168
    · exact Checkpoint.EarlyJoinBridgeRanks.rank384 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover707⟩
    · exact ⟨_, cover708⟩
    · exact ⟨_, cover709⟩
    · exact ⟨_, cover710⟩
    · exact ⟨_, cover711⟩
    · exact ⟨_, cover712⟩
    · exact ⟨_, cover714⟩
    · exact ⟨_, cover713⟩
    · exact ⟨_, cover715⟩
    · exact ⟨_, cover716⟩

def price : EarlyPrice := ⟨3, 8, 9, 95/100, 80/100, ![1317153468126, 363374518707, 9374181460, 2343564930], 8781290582658251⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons4


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons5
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,9⟩
  bank i := ![bank221 45124, bank221 50764, bank221 57109, bank227 64247, bank236 72277, bank245 91474, bank269 115771, bank315 146522, bank332 208621, bank328 535271, bank382 535271] i
  reserve i := ![0, 1, 2, 4, 6, 10, 16, 25, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 9

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank269 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank315 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank332 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank328 535271
    · exact Checkpoint.EarlyJoinBridgeRanks.rank382 535271
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover717⟩
    · exact ⟨_, cover718⟩
    · exact ⟨_, cover719⟩
    · exact ⟨_, cover720⟩
    · exact ⟨_, cover721⟩
    · exact ⟨_, cover722⟩
    · exact ⟨_, cover723⟩
    · exact ⟨_, cover725⟩
    · exact ⟨_, cover727⟩
    · exact ⟨_, cover728⟩
    · exact ⟨_, cover729⟩

def price : EarlyPrice := ⟨3, 9, 10, 95/100, 80/100, ![1875396351169, 455098575280, 10545953390, 2343564930], 8366450607641330⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons5


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons6
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,10⟩
  bank i := ![bank220 45124, bank227 45124, bank227 50764, bank236 57109, bank245 72277, bank270 102908, bank332 164837, bank359 297039, bank342 857398, bank384 375939] i
  reserve i := ![0, 1, 2, 4, 8, 16, 32, 65, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 10

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank220 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank332 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank359 297039
    · exact Checkpoint.EarlyJoinBridgeRanks.rank342 857398
    · exact Checkpoint.EarlyJoinBridgeRanks.rank384 375939
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover730⟩
    · exact ⟨_, cover731⟩
    · exact ⟨_, cover732⟩
    · exact ⟨_, cover733⟩
    · exact ⟨_, cover734⟩
    · exact ⟨_, cover735⟩
    · exact ⟨_, cover736⟩
    · exact ⟨_, cover737⟩
    · exact ⟨_, cover738⟩
    · exact ⟨_, cover739⟩

def price : EarlyPrice := ⟨3, 10, 9, 95/100, 80/100, ![3337792110936, 691840404966, 11717725320, 2343564930], 9785929420789005⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons6


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons7
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,11⟩
  bank i := ![bank221 40111, bank221 45124, bank221 50764, bank227 57109, bank245 81311, bank270 102908, bank315 130242, bank332 185441, bank382 475797, bank342 857398, bank355 1545055] i
  reserve i := ![0, 1, 2, 4, 10, 16, 25, 40, 110, 85, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 11

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank315 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank332 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank382 475797
    · exact Checkpoint.EarlyJoinBridgeRanks.rank342 857398
    · exact Checkpoint.EarlyJoinBridgeRanks.rank355 1545055
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover740⟩
    · exact ⟨_, cover741⟩
    · exact ⟨_, cover742⟩
    · exact ⟨_, cover743⟩
    · exact ⟨_, cover744⟩
    · exact ⟨_, cover745⟩
    · exact ⟨_, cover746⟩
    · exact ⟨_, cover747⟩
    · exact ⟨_, cover750⟩
    · exact ⟨_, cover748⟩
    · exact ⟨_, cover749⟩

def price : EarlyPrice := ⟨3, 11, 10, 95/100, 80/100, ![6616273147375, 1235295524140, 12889497250, 2343564930], 11779913549042526⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons7


namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons8
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,12⟩
  bank i := ![bank220 40111, bank227 40111, bank227 45124, bank227 57109, bank236 72277, bank252 72277, bank270 91474, bank316 146522, bank359 264035, bank342 762132, bank384 334168] i
  reserve i := ![0, 1, 2, 4, 8, 10, 16, 32, 65, 85, 85] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 12

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank220 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank316 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank359 264035
    · exact Checkpoint.EarlyJoinBridgeRanks.rank342 762132
    · exact Checkpoint.EarlyJoinBridgeRanks.rank384 334168
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover751⟩
    · exact ⟨_, cover752⟩
    · exact ⟨_, cover753⟩
    · exact ⟨_, cover754⟩
    · exact ⟨_, cover755⟩
    · exact ⟨_, cover756⟩
    · exact ⟨_, cover757⟩
    · exact ⟨_, cover758⟩
    · exact ⟨_, cover759⟩
    · exact ⟨_, cover760⟩
    · exact ⟨_, cover761⟩

def price : EarlyPrice := ⟨3, 12, 10, 90/100, 80/100, ![3560312594244, 622522220288, 14061266170, 2343564930], 8472709775714370⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons8

end Merged_CP_EarlyJoinBridgeRescuePlans5

-- merge9 module CP_Batch_EarlyJoinBridgePhysical0_e8c2f0830db835a7
section Merged_CP_Batch_EarlyJoinBridgePhysical0_e8c2f0830db835a7

/- Transported from Checkpoint.EarlyJoinBridgePhysical0. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinBridgePhysical
open MidJoinStockWindow

def src128 : Request := ⟨⟨⟨325,453,100,3008⟩,1061047500800,1193036697⟩,0,2,1,292905,51⟩

theorem cover128 : Cover (Triangular src128) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src129 : Request := ⟨⟨⟨400,558,123,3384⟩,1971918995456,2734096379⟩,1,2,1,292905,51⟩

theorem cover129 : Cover (Triangular src129) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src130 : Request := ⟨⟨⟨400,558,120,3807⟩,1935519252480,2682384904⟩,2,2,1,292905,51⟩

theorem cover130 : Cover (Triangular src130) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src131 : Request := ⟨⟨⟨400,558,123,4282⟩,1971918995456,2734096379⟩,3,2,1,292905,51⟩

theorem cover131 : Cover (Triangular src131) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src132 : Request := ⟨⟨⟨470,655,144,4282⟩,3184589537280,5168862572⟩,4,2,1,292905,51⟩

theorem cover132 : Cover (Triangular src132) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src133 : Request := ⟨⟨⟨470,655,144,5419⟩,3184589537280,5168862572⟩,6,2,1,292905,51⟩

theorem cover133 : Cover (Triangular src133) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src134 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,8,2,1,292905,51⟩

theorem cover134 : Cover (Triangular src134) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src135 : Request := ⟨⟨⟨690,962,217,6858⟩,10244384358400,24434817260⟩,13,2,1,292905,51⟩

theorem cover135 : Cover (Triangular src135) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src136 : Request := ⟨⟨⟨1000,1394,315,10983⟩,31157463285760,107596110457⟩,25,2,1,292905,51⟩

theorem cover136 : Cover (Triangular src136) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src137 : Request := ⟨⟨⟨2100,2928,662,25043⟩,288013660979200,2088662039796⟩,65,2,1,292905,51⟩

theorem cover137 : Cover (Triangular src137) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src138 : Request := ⟨⟨⟨5700,7948,1750,64247⟩,5637370734182400,110890906752819⟩,190,2,1,292905,51⟩

theorem cover138 : Cover (Triangular src138) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src145 : Request := ⟨⟨⟨400,558,123,4817⟩,1971918995456,2734096379⟩,0,2,1,296043,41⟩

theorem cover145 : Cover (Triangular src145) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src146 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,1,2,1,296043,41⟩

theorem cover146 : Cover (Triangular src146) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src147 : Request := ⟨⟨⟨470,655,148,5419⟩,3250957582336,5279398867⟩,2,2,1,296043,41⟩

theorem cover147 : Cover (Triangular src147) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src148 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,3,2,1,296043,41⟩

theorem cover148 : Cover (Triangular src148) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src149 : Request := ⟨⟨⟨560,781,172,6096⟩,5388141854720,10440670587⟩,4,2,1,296043,41⟩

theorem cover149 : Cover (Triangular src149) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src150 : Request := ⟨⟨⟨690,962,212,8679⟩,10065769922560,23997864317⟩,8,2,1,296043,41⟩

theorem cover150 : Cover (Triangular src150) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src151 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,16,2,1,296043,41⟩

theorem cover151 : Cover (Triangular src151) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src152 : Request := ⟨⟨⟨1450,2022,445,13899⟩,92998964346880,465769321795⟩,25,2,1,296043,41⟩

theorem cover152 : Cover (Triangular src152) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src153 : Request := ⟨⟨⟨2100,2929,645,19788⟩,282396798484480,2049139102608⟩,40,2,1,296043,41⟩

theorem cover153 : Cover (Triangular src153) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src154 : Request := ⟨⟨⟨4800,6695,1474,50764⟩,3367547627110400,55837558620681⟩,110,2,1,296043,41⟩

theorem cover154 : Cover (Triangular src154) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src155 : Request := ⟨⟨⟨10000,13948,3150,102908⟩,31027650042265600,1072221490229155⟩,245,2,1,296043,41⟩

theorem cover155 : Cover (Triangular src155) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src176 : Request := ⟨⟨⟨470,655,144,4282⟩,3184589537280,5168862572⟩,0,2,1,303642,40⟩

theorem cover176 : Cover (Triangular src176) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src177 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,1,2,1,303642,40⟩

theorem cover177 : Cover (Triangular src177) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src178 : Request := ⟨⟨⟨560,781,169,5419⟩,5316921262080,10299257375⟩,2,2,1,303642,40⟩

theorem cover178 : Cover (Triangular src178) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src179 : Request := ⟨⟨⟨560,781,176,5419⟩,5482316038144,10627925923⟩,3,2,1,303642,40⟩

theorem cover179 : Cover (Triangular src179) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src180 : Request := ⟨⟨⟨560,781,172,6858⟩,5388141854720,10440670587⟩,4,2,1,303642,40⟩

theorem cover180 : Cover (Triangular src180) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src181 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,6,2,1,303642,40⟩

theorem cover181 : Cover (Triangular src181) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src182 : Request := ⟨⟨⟨825,1151,260,8679⟩,17518948515840,50057971890⟩,10,2,1,303642,40⟩

theorem cover182 : Cover (Triangular src182) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src183 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,20,2,1,303642,40⟩

theorem cover183 : Cover (Triangular src183) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src184 : Request := ⟨⟨⟨2600,3627,798,25043⟩,535425056505856,4812227595495⟩,50,2,1,303642,40⟩

theorem cover184 : Cover (Triangular src184) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src185 : Request := ⟨⟨⟨4800,6695,1512,50764⟩,3433136573644800,56953438854149⟩,110,2,1,303642,40⟩

theorem cover185 : Cover (Triangular src185) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src186 : Request := ⟨⟨⟨10000,13948,3070,115771⟩,30428373265940480,1050983571587703⟩,245,2,1,303642,40⟩

theorem cover186 : Cover (Triangular src186) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src193 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,0,2,1,303876,39⟩

theorem cover193 : Cover (Triangular src193) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src194 : Request := ⟨⟨⟨560,781,176,4817⟩,5482316038144,10627925923⟩,1,2,1,303876,39⟩

theorem cover194 : Cover (Triangular src194) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinBridgePhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgePhysical32. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinBridgePhysical
open MidJoinStockWindow

def src1444 : Request := ⟨⟨⟨690,962,208,22261⟩,9921631092736,23645774460⟩,8,5,1,643194,2⟩

theorem cover1444 : Cover (Triangular src1444) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1445 : Request := ⟨⟨⟨1000,1395,307,22261⟩,30557599170560,105715278267⟩,10,5,1,643194,2⟩

theorem cover1445 : Cover (Triangular src1445) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1446 : Request := ⟨⟨⟨1450,2022,445,40111⟩,92998964346880,465769321795⟩,25,5,1,643194,2⟩

theorem cover1446 : Cover (Triangular src1446) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1447 : Request := ⟨⟨⟨2100,2929,645,57109⟩,282396798484480,2049139102608⟩,40,5,1,643194,2⟩

theorem cover1447 : Cover (Triangular src1447) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1449 : Request := ⟨⟨⟨2100,2928,645,146522⟩,282396798484480,2046887686018⟩,65,5,1,643194,2⟩

theorem cover1449 : Cover (Triangular src1449) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1451 : Request := ⟨⟨⟨5700,7951,1750,130242⟩,5637370734182400,111025751789870⟩,110,5,1,643194,2⟩

theorem cover1451 : Cover (Triangular src1451) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1452 : Request := ⟨⟨⟨470,655,144,10983⟩,3184589537280,5168862572⟩,0,5,1,643194,4⟩

theorem cover1452 : Cover (Triangular src1452) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1453 : Request := ⟨⟨⟨470,655,144,12355⟩,3184589537280,5168862572⟩,1,5,1,643194,4⟩

theorem cover1453 : Cover (Triangular src1453) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1454 : Request := ⟨⟨⟨470,655,144,13899⟩,3184589537280,5168862572⟩,2,5,1,643194,4⟩

theorem cover1454 : Cover (Triangular src1454) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1455 : Request := ⟨⟨⟨470,655,144,15636⟩,3184589537280,5168862572⟩,3,5,1,643194,4⟩

theorem cover1455 : Cover (Triangular src1455) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1456 : Request := ⟨⟨⟨470,655,144,17590⟩,3184589537280,5168862572⟩,4,5,1,643194,4⟩

theorem cover1456 : Cover (Triangular src1456) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1457 : Request := ⟨⟨⟨690,962,212,19788⟩,10065769922560,23997864317⟩,8,5,1,643194,4⟩

theorem cover1457 : Cover (Triangular src1457) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1458 : Request := ⟨⟨⟨1200,1674,368,28173⟩,52718727069696,218807905514⟩,16,5,1,643194,4⟩

theorem cover1458 : Cover (Triangular src1458) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1459 : Request := ⟨⟨⟨1750,2441,537,45124⟩,163381988556800,988269431527⟩,32,5,1,643194,4⟩

theorem cover1459 : Cover (Triangular src1459) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1462 : Request := ⟨⟨⟨3950,5510,1189,102908⟩,1848744952463360,25226292539926⟩,85,5,1,643194,4⟩

theorem cover1462 : Cover (Triangular src1462) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1463 : Request := ⟨⟨⟨3200,4462,982,264035⟩,997767489781760,11020095796464⟩,110,5,1,643194,4⟩

theorem cover1463 : Cover (Triangular src1463) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1464 : Request := ⟨⟨⟨8300,11577,2548,208621⟩,17399709518790656,498847383098023⟩,190,5,1,643194,4⟩

theorem cover1464 : Cover (Triangular src1464) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1465 : Request := ⟨⟨⟨400,558,123,9763⟩,1971918995456,2734096379⟩,0,5,1,643194,9⟩

theorem cover1465 : Cover (Triangular src1465) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1466 : Request := ⟨⟨⟨470,655,141,10983⟩,3134317133824,5085275599⟩,1,5,1,643194,9⟩

theorem cover1466 : Cover (Triangular src1466) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1467 : Request := ⟨⟨⟨470,655,141,13899⟩,3134317133824,5085275599⟩,3,5,1,643194,9⟩

theorem cover1467 : Cover (Triangular src1467) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1468 : Request := ⟨⟨⟨690,962,212,17590⟩,10065769922560,23997864317⟩,8,5,1,643194,9⟩

theorem cover1468 : Cover (Triangular src1468) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1469 : Request := ⟨⟨⟨1200,1673,368,35655⟩,52718727069696,218387554859⟩,25,5,1,643194,9⟩

theorem cover1469 : Cover (Triangular src1469) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1470 : Request := ⟨⟨⟨2100,2929,645,45124⟩,282396798484480,2049139102608⟩,40,5,1,643194,9⟩

theorem cover1470 : Cover (Triangular src1470) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1473 : Request := ⟨⟨⟨2600,3625,798,164837⟩,535425056505856,4803689494279⟩,85,5,1,643194,9⟩

theorem cover1473 : Cover (Triangular src1473) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1474 : Request := ⟨⟨⟨4800,6692,1474,857398⟩,3367547627110400,55757027345056⟩,190,5,1,643194,9⟩

theorem cover1474 : Cover (Triangular src1474) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1475 : Request := ⟨⟨⟨10000,13948,3070,234698⟩,30428373265940480,1050983571587703⟩,245,5,1,643194,9⟩

theorem cover1475 : Cover (Triangular src1475) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1478 : Request := ⟨⟨⟨400,558,123,7715⟩,1971918995456,2734096379⟩,0,5,1,643194,16⟩

theorem cover1478 : Cover (Triangular src1478) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1479 : Request := ⟨⟨⟨470,655,141,8679⟩,3134317133824,5085275599⟩,1,5,1,643194,16⟩

theorem cover1479 : Cover (Triangular src1479) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1480 : Request := ⟨⟨⟨470,655,141,9763⟩,3134317133824,5085275599⟩,2,5,1,643194,16⟩

theorem cover1480 : Cover (Triangular src1480) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1481 : Request := ⟨⟨⟨560,781,169,10983⟩,5316921262080,10299257375⟩,4,5,1,643194,16⟩

theorem cover1481 : Cover (Triangular src1481) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1482 : Request := ⟨⟨⟨690,962,212,13899⟩,10065769922560,23997864317⟩,8,5,1,643194,16⟩

theorem cover1482 : Cover (Triangular src1482) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1483 : Request := ⟨⟨⟨1000,1395,307,19788⟩,30557599170560,105715278267⟩,16,5,1,643194,16⟩

theorem cover1483 : Cover (Triangular src1483) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1484 : Request := ⟨⟨⟨1750,2441,537,40111⟩,163381988556800,988269431527⟩,40,5,1,643194,16⟩

theorem cover1484 : Cover (Triangular src1484) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1485 : Request := ⟨⟨⟨2600,3625,798,130242⟩,535425056505856,4803689494279⟩,85,5,1,643194,16⟩

theorem cover1485 : Cover (Triangular src1485) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1486 : Request := ⟨⟨⟨5700,7950,1750,115771⟩,5637370734182400,110980791054694⟩,145,5,1,643194,16⟩

theorem cover1486 : Cover (Triangular src1486) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinBridgePhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgePhysical35. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinBridgePhysical
open MidJoinStockWindow

def src1597 : Request := ⟨⟨⟨325,453,98,7715⟩,1045036793856,1174588250⟩,1,6,1,771833,9⟩

theorem cover1597 : Cover (Triangular src1597) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1598 : Request := ⟨⟨⟨400,558,123,8679⟩,1971918995456,2734096379⟩,3,6,1,771833,9⟩

theorem cover1598 : Cover (Triangular src1598) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1599 : Request := ⟨⟨⟨470,655,144,10983⟩,3184589537280,5168862572⟩,6,6,1,771833,9⟩

theorem cover1599 : Cover (Triangular src1599) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1600 : Request := ⟨⟨⟨560,781,172,13899⟩,5388141854720,10440670587⟩,10,6,1,771833,9⟩

theorem cover1600 : Cover (Triangular src1600) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1601 : Request := ⟨⟨⟨1000,1395,301,19788⟩,30103476895744,104105680031⟩,20,6,1,771833,9⟩

theorem cover1601 : Cover (Triangular src1601) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1602 : Request := ⟨⟨⟨1450,2022,457,31694⟩,94890063298560,475487789910⟩,40,6,1,771833,9⟩

theorem cover1602 : Cover (Triangular src1602) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1603 : Request := ⟨⟨⟨1200,1673,378,102908⟩,53798525730816,222977190790⟩,50,6,1,771833,9⟩

theorem cover1603 : Cover (Triangular src1603) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1605 : Request := ⟨⟨⟨3200,4463,982,57109⟩,997767489781760,11028049925768⟩,85,6,1,771833,9⟩

theorem cover1605 : Cover (Triangular src1605) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1607 : Request := ⟨⟨⟨5700,7950,1796,91474⟩,5749327563587584,113242283843565⟩,145,6,1,771833,9⟩

theorem cover1607 : Cover (Triangular src1607) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1608 : Request := ⟨⟨⟨4800,6690,1512,857398⟩,3433136573644800,56816483122989⟩,245,6,1,771833,9⟩

theorem cover1608 : Cover (Triangular src1608) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1611 : Request := ⟨⟨⟨325,453,100,5419⟩,1061047500800,1193036697⟩,0,6,1,771833,16⟩

theorem cover1611 : Cover (Triangular src1611) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1612 : Request := ⟨⟨⟨400,558,120,6858⟩,1935519252480,2682384904⟩,2,6,1,771833,16⟩

theorem cover1612 : Cover (Triangular src1612) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1613 : Request := ⟨⟨⟨470,655,144,7715⟩,3184589537280,5168862572⟩,4,6,1,771833,16⟩

theorem cover1613 : Cover (Triangular src1613) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1614 : Request := ⟨⟨⟨560,781,172,9763⟩,5388141854720,10440670587⟩,8,6,1,771833,16⟩

theorem cover1614 : Cover (Triangular src1614) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1615 : Request := ⟨⟨⟨825,1150,253,17590⟩,17161575202816,48873782027⟩,20,6,1,771833,16⟩

theorem cover1615 : Cover (Triangular src1615) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1616 : Request := ⟨⟨⟨1450,2022,445,28173⟩,92998964346880,465769321795⟩,40,6,1,771833,16⟩

theorem cover1616 : Cover (Triangular src1616) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1617 : Request := ⟨⟨⟨1450,2021,445,164837⟩,92998964346880,465028319332⟩,65,6,1,771833,16⟩

theorem cover1617 : Cover (Triangular src1617) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1618 : Request := ⟨⟨⟨2600,3625,783,57109⟩,527755772952576,4733203574232⟩,85,6,1,771833,16⟩

theorem cover1618 : Cover (Triangular src1618) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1619 : Request := ⟨⟨⟨4800,6690,1474,762132⟩,3367547627110400,55703383755931⟩,245,6,1,771833,16⟩

theorem cover1619 : Cover (Triangular src1619) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1620 : Request := ⟨⟨⟨6900,9621,2118,146522⟩,9997036108906496,238016971510476⟩,245,6,1,771833,16⟩

theorem cover1620 : Cover (Triangular src1620) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1621 : Request := ⟨⟨⟨8300,11575,2615,130242⟩,17745461310914560,508734991702659⟩,245,6,1,771833,16⟩

theorem cover1621 : Cover (Triangular src1621) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1628 : Request := ⟨⟨⟨275,383,83,4817⟩,635228389376,603020643⟩,0,6,1,771833,26⟩

theorem cover1628 : Cover (Triangular src1628) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1629 : Request := ⟨⟨⟨325,453,100,4817⟩,1061047500800,1193036697⟩,1,6,1,771833,26⟩

theorem cover1629 : Cover (Triangular src1629) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1630 : Request := ⟨⟨⟨400,558,120,6858⟩,1935519252480,2682384904⟩,4,6,1,771833,26⟩

theorem cover1630 : Cover (Triangular src1630) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1631 : Request := ⟨⟨⟨470,655,144,8679⟩,3184589537280,5168862572⟩,8,6,1,771833,26⟩

theorem cover1631 : Cover (Triangular src1631) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1632 : Request := ⟨⟨⟨690,962,212,12355⟩,10065769922560,23997864317⟩,16,6,1,771833,26⟩

theorem cover1632 : Cover (Triangular src1632) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1633 : Request := ⟨⟨⟨1000,1394,307,22261⟩,30557599170560,105471636407⟩,32,6,1,771833,26⟩

theorem cover1633 : Cover (Triangular src1633) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1634 : Request := ⟨⟨⟨1750,2440,537,25043⟩,163381988556800,986966790957⟩,50,6,1,771833,26⟩

theorem cover1634 : Cover (Triangular src1634) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1635 : Request := ⟨⟨⟨1450,2021,445,115771⟩,92998964346880,465028319332⟩,65,6,1,771833,26⟩

theorem cover1635 : Cover (Triangular src1635) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1636 : Request := ⟨⟨⟨2600,3625,819,40111⟩,546063062138880,4901614794409⟩,85,6,1,771833,26⟩

theorem cover1636 : Cover (Triangular src1636) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1637 : Request := ⟨⟨⟨4800,6690,1512,535271⟩,3433136573644800,56816483122989⟩,245,6,1,771833,26⟩

theorem cover1637 : Cover (Triangular src1637) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1638 : Request := ⟨⟨⟨6900,9621,2118,115771⟩,9997036108906496,238016971510476⟩,245,6,1,771833,26⟩

theorem cover1638 : Cover (Triangular src1638) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1643 : Request := ⟨⟨⟨275,383,83,3384⟩,635228389376,603020643⟩,0,6,1,771833,41⟩

theorem cover1643 : Cover (Triangular src1643) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1644 : Request := ⟨⟨⟨325,453,98,3384⟩,1045036793856,1174588250⟩,1,6,1,771833,41⟩

theorem cover1644 : Cover (Triangular src1644) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src1645 : Request := ⟨⟨⟨325,453,98,3807⟩,1045036793856,1174588250⟩,2,6,1,771833,41⟩

theorem cover1645 : Cover (Triangular src1645) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinBridgePhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgePhysical2. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinBridgePhysical
open MidJoinStockWindow

def src236 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,4,2,1,304543,36⟩

theorem cover236 : Cover (Triangular src236) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src237 : Request := ⟨⟨⟨825,1151,253,8679⟩,17161575202816,49010625289⟩,6,2,1,304543,36⟩

theorem cover237 : Cover (Triangular src237) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src238 : Request := ⟨⟨⟨1000,1395,307,10983⟩,30557599170560,105715278267⟩,10,2,1,304543,36⟩

theorem cover238 : Cover (Triangular src238) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src239 : Request := ⟨⟨⟨1750,2441,551,17590⟩,166595992223744,1008217465165⟩,25,2,1,304543,36⟩

theorem cover239 : Cover (Triangular src239) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src240 : Request := ⟨⟨⟨2600,3627,819,25043⟩,546063062138880,4910333421859⟩,40,2,1,304543,36⟩

theorem cover240 : Cover (Triangular src240) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src241 : Request := ⟨⟨⟨5700,7951,1796,64247⟩,5749327563587584,113288194826317⟩,110,2,1,304543,36⟩

theorem cover241 : Cover (Triangular src241) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src242 : Request := ⟨⟨⟨10000,13950,3070,102908⟩,30428373265940480,1051468979452278⟩,190,2,1,304543,36⟩

theorem cover242 : Cover (Triangular src242) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src243 : Request := ⟨⟨⟨560,781,169,6096⟩,5316921262080,10299257375⟩,0,2,1,304753,35⟩

theorem cover243 : Cover (Triangular src243) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src244 : Request := ⟨⟨⟨690,963,217,6096⟩,10244384358400,24516657294⟩,1,2,1,304753,35⟩

theorem cover244 : Cover (Triangular src244) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src245 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,2,2,1,304753,35⟩

theorem cover245 : Cover (Triangular src245) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src246 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,3,2,1,304753,35⟩

theorem cover246 : Cover (Triangular src246) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src247 : Request := ⟨⟨⟨825,1151,253,7715⟩,17161575202816,49010625289⟩,4,2,1,304753,35⟩

theorem cover247 : Cover (Triangular src247) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src248 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,6,2,1,304753,35⟩

theorem cover248 : Cover (Triangular src248) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src249 : Request := ⟨⟨⟨1000,1395,315,12355⟩,31157463285760,107844841957⟩,10,2,1,304753,35⟩

theorem cover249 : Cover (Triangular src249) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src250 : Request := ⟨⟨⟨1450,2023,457,13899⟩,94890063298560,476245648464⟩,16,2,1,304753,35⟩

theorem cover250 : Cover (Triangular src250) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src251 : Request := ⟨⟨⟨2100,2929,645,25043⟩,282396798484480,2049139102608⟩,32,2,1,304753,35⟩

theorem cover251 : Cover (Triangular src251) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src252 : Request := ⟨⟨⟨3950,5510,1244,40111⟩,1913299978158080,26129827888718⟩,65,2,1,304753,35⟩

theorem cover252 : Cover (Triangular src252) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src253 : Request := ⟨⟨⟨10000,13950,3070,115771⟩,30428373265940480,1051468979452278⟩,190,2,1,304753,35⟩

theorem cover253 : Cover (Triangular src253) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src254 : Request := ⟨⟨⟨560,781,172,6858⟩,5388141854720,10440670587⟩,0,2,1,304957,34⟩

theorem cover254 : Cover (Triangular src254) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src255 : Request := ⟨⟨⟨690,963,212,6858⟩,10065769922560,24078187611⟩,1,2,1,304957,34⟩

theorem cover255 : Cover (Triangular src255) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src256 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,2,2,1,304957,34⟩

theorem cover256 : Cover (Triangular src256) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src257 : Request := ⟨⟨⟨825,1151,253,7715⟩,17161575202816,49010625289⟩,3,2,1,304957,34⟩

theorem cover257 : Cover (Triangular src257) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src258 : Request := ⟨⟨⟨825,1151,253,8679⟩,17161575202816,49010625289⟩,4,2,1,304957,34⟩

theorem cover258 : Cover (Triangular src258) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src259 : Request := ⟨⟨⟨1000,1395,307,9763⟩,30557599170560,105715278267⟩,6,2,1,304957,34⟩

theorem cover259 : Cover (Triangular src259) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src260 : Request := ⟨⟨⟨1000,1395,307,10983⟩,30557599170560,105715278267⟩,8,2,1,304957,34⟩

theorem cover260 : Cover (Triangular src260) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src261 : Request := ⟨⟨⟨1450,2023,445,15636⟩,92998964346880,466511127281⟩,16,2,1,304957,34⟩

theorem cover261 : Cover (Triangular src261) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src262 : Request := ⟨⟨⟨2100,2930,662,19788⟩,288013660979200,2093261903519⟩,25,2,1,304957,34⟩

theorem cover262 : Cover (Triangular src262) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src263 : Request := ⟨⟨⟨3200,4464,982,40111⟩,997767489781760,11036007960531⟩,50,2,1,304957,34⟩

theorem cover263 : Cover (Triangular src263) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src264 : Request := ⟨⟨⟨8300,11579,2615,91474⟩,17745461310914560,509301798386539⟩,145,2,1,304957,34⟩

theorem cover264 : Cover (Triangular src264) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src265 : Request := ⟨⟨⟨690,963,212,6858⟩,10065769922560,24078187611⟩,0,2,1,305155,33⟩

theorem cover265 : Cover (Triangular src265) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src266 : Request := ⟨⟨⟨690,963,212,7715⟩,10065769922560,24078187611⟩,1,2,1,305155,33⟩

theorem cover266 : Cover (Triangular src266) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src267 : Request := ⟨⟨⟨690,962,212,8679⟩,10065769922560,23997864317⟩,2,2,1,305155,33⟩

theorem cover267 : Cover (Triangular src267) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src268 : Request := ⟨⟨⟨825,1151,253,8679⟩,17161575202816,49010625289⟩,3,2,1,305155,33⟩

theorem cover268 : Cover (Triangular src268) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src269 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,4,2,1,305155,33⟩

theorem cover269 : Cover (Triangular src269) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src270 : Request := ⟨⟨⟨1000,1395,307,13899⟩,30557599170560,105715278267⟩,8,2,1,305155,33⟩

theorem cover270 : Cover (Triangular src270) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinBridgePhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgePhysical3. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinBridgePhysical
open MidJoinStockWindow

def src271 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,10,2,1,305155,33⟩

theorem cover271 : Cover (Triangular src271) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src272 : Request := ⟨⟨⟨1450,2023,445,19788⟩,92998964346880,466511127281⟩,16,2,1,305155,33⟩

theorem cover272 : Cover (Triangular src272) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src273 : Request := ⟨⟨⟨2100,2930,645,22261⟩,282396798484480,2051392203643⟩,25,2,1,305155,33⟩

theorem cover273 : Cover (Triangular src273) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src274 : Request := ⟨⟨⟨4800,6697,1474,50764⟩,3367547627110400,55891290082931⟩,65,2,1,305155,33⟩

theorem cover274 : Cover (Triangular src274) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src275 : Request := ⟨⟨⟨6900,9626,2118,81311⟩,9997036108906496,238415548481346⟩,110,2,1,305155,33⟩

theorem cover275 : Cover (Triangular src275) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src278 : Request := ⟨⟨⟨690,963,208,7715⟩,9921631092736,23724874690⟩,0,2,1,305348,32⟩

theorem cover278 : Cover (Triangular src278) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src279 : Request := ⟨⟨⟨825,1151,260,7715⟩,17518948515840,50057971890⟩,1,2,1,305348,32⟩

theorem cover279 : Cover (Triangular src279) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src280 : Request := ⟨⟨⟨825,1151,253,8679⟩,17161575202816,49010625289⟩,2,2,1,305348,32⟩

theorem cover280 : Cover (Triangular src280) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src281 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,3,2,1,305348,32⟩

theorem cover281 : Cover (Triangular src281) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src282 : Request := ⟨⟨⟨1000,1395,307,9763⟩,30557599170560,105715278267⟩,4,2,1,305348,32⟩

theorem cover282 : Cover (Triangular src282) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src283 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,6,2,1,305348,32⟩

theorem cover283 : Cover (Triangular src283) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src284 : Request := ⟨⟨⟨1200,1674,368,15636⟩,52718727069696,218807905514⟩,10,2,1,305348,32⟩

theorem cover284 : Cover (Triangular src284) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src285 : Request := ⟨⟨⟨2100,2930,645,28173⟩,282396798484480,2051392203643⟩,25,2,1,305348,32⟩

theorem cover285 : Cover (Triangular src285) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src286 : Request := ⟨⟨⟨4800,6697,1512,50764⟩,3433136573644800,57008284046562⟩,65,2,1,305348,32⟩

theorem cover286 : Cover (Triangular src286) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src287 : Request := ⟨⟨⟨6900,9626,2118,102908⟩,9997036108906496,238415548481346⟩,110,2,1,305348,32⟩

theorem cover287 : Cover (Triangular src287) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src288 : Request := ⟨⟨⟨10000,13952,3150,102908⟩,31027650042265600,1073212809809009⟩,145,2,1,305348,32⟩

theorem cover288 : Cover (Triangular src288) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src289 : Request := ⟨⟨⟨690,963,212,8679⟩,10065769922560,24078187611⟩,0,2,1,305534,31⟩

theorem cover289 : Cover (Triangular src289) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src290 : Request := ⟨⟨⟨825,1151,253,8679⟩,17161575202816,49010625289⟩,1,2,1,305534,31⟩

theorem cover290 : Cover (Triangular src290) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src291 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,2,2,1,305534,31⟩

theorem cover291 : Cover (Triangular src291) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src292 : Request := ⟨⟨⟨1000,1395,307,10983⟩,30557599170560,105715278267⟩,4,2,1,305534,31⟩

theorem cover292 : Cover (Triangular src292) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src293 : Request := ⟨⟨⟨1200,1674,368,12355⟩,52718727069696,218807905514⟩,6,2,1,305534,31⟩

theorem cover293 : Cover (Triangular src293) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src294 : Request := ⟨⟨⟨1200,1674,368,15636⟩,52718727069696,218807905514⟩,8,2,1,305534,31⟩

theorem cover294 : Cover (Triangular src294) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src295 : Request := ⟨⟨⟨1450,2023,445,15636⟩,92998964346880,466511127281⟩,10,2,1,305534,31⟩

theorem cover295 : Cover (Triangular src295) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src296 : Request := ⟨⟨⟨1750,2441,551,19788⟩,166595992223744,1008217465165⟩,16,2,1,305534,31⟩

theorem cover296 : Cover (Triangular src296) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src297 : Request := ⟨⟨⟨3200,4464,1008,40111⟩,1017717693874176,11262426748352⟩,40,2,1,305534,31⟩

theorem cover297 : Cover (Triangular src297) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src298 : Request := ⟨⟨⟨10000,13952,3070,130242⟩,30428373265940480,1051954539834997⟩,145,2,1,305534,31⟩

theorem cover298 : Cover (Triangular src298) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src301 : Request := ⟨⟨⟨690,963,212,10983⟩,10065769922560,24078187611⟩,0,2,1,305715,30⟩

theorem cover301 : Cover (Triangular src301) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src302 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,1,2,1,305715,30⟩

theorem cover302 : Cover (Triangular src302) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src303 : Request := ⟨⟨⟨1000,1395,301,12355⟩,30103476895744,104105680031⟩,3,2,1,305715,30⟩

theorem cover303 : Cover (Triangular src303) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src304 : Request := ⟨⟨⟨1000,1395,307,13899⟩,30557599170560,105715278267⟩,4,2,1,305715,30⟩

theorem cover304 : Cover (Triangular src304) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src305 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,6,2,1,305715,30⟩

theorem cover305 : Cover (Triangular src305) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src306 : Request := ⟨⟨⟨1450,2023,445,17590⟩,92998964346880,466511127281⟩,10,2,1,305715,30⟩

theorem cover306 : Cover (Triangular src306) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src307 : Request := ⟨⟨⟨1750,2441,537,25043⟩,163381988556800,988269431527⟩,16,2,1,305715,30⟩

theorem cover307 : Cover (Triangular src307) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src308 : Request := ⟨⟨⟨3200,4465,982,35655⟩,997767489781760,11043969901736⟩,32,2,1,305715,30⟩

theorem cover308 : Cover (Triangular src308) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src309 : Request := ⟨⟨⟨6900,9627,2118,81311⟩,9997036108906496,238495318333820⟩,85,2,1,305715,30⟩

theorem cover309 : Cover (Triangular src309) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinBridgePhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgePhysical4. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinBridgePhysical
open MidJoinStockWindow

def src310 : Request := ⟨⟨⟨8300,11580,2548,115771⟩,17399709518790656,499263802703202⟩,110,2,1,305715,30⟩

theorem cover310 : Cover (Triangular src310) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src311 : Request := ⟨⟨⟨10000,13952,3070,185441⟩,30428373265940480,1051954539834997⟩,145,2,1,305715,30⟩

theorem cover311 : Cover (Triangular src311) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src314 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,0,2,1,305890,29⟩

theorem cover314 : Cover (Triangular src314) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src315 : Request := ⟨⟨⟨1000,1395,307,10983⟩,30557599170560,105715278267⟩,1,2,1,305890,29⟩

theorem cover315 : Cover (Triangular src315) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src316 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,2,2,1,305890,29⟩

theorem cover316 : Cover (Triangular src316) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src317 : Request := ⟨⟨⟨1000,1395,307,13899⟩,30557599170560,105715278267⟩,3,2,1,305890,29⟩

theorem cover317 : Cover (Triangular src317) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src318 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,4,2,1,305890,29⟩

theorem cover318 : Cover (Triangular src318) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src319 : Request := ⟨⟨⟨1200,1674,368,17590⟩,52718727069696,218807905514⟩,6,2,1,305890,29⟩

theorem cover319 : Cover (Triangular src319) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src320 : Request := ⟨⟨⟨1450,2023,445,22261⟩,92998964346880,466511127281⟩,10,2,1,305890,29⟩

theorem cover320 : Cover (Triangular src320) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src321 : Request := ⟨⟨⟨2600,3628,798,35655⟩,535425056505856,4816500515660⟩,25,2,1,305890,29⟩

theorem cover321 : Cover (Triangular src321) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src322 : Request := ⟨⟨⟨5700,7953,1750,72277⟩,5637370734182400,111115710437454⟩,65,2,1,305890,29⟩

theorem cover322 : Cover (Triangular src322) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src323 : Request := ⟨⟨⟨8300,11580,2548,146522⟩,17399709518790656,499263802703202⟩,110,2,1,305890,29⟩

theorem cover323 : Cover (Triangular src323) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src324 : Request := ⟨⟨⟨10000,13953,3070,115771⟩,30428373265940480,1052197377228338⟩,110,2,1,305890,29⟩

theorem cover324 : Cover (Triangular src324) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src325 : Request := ⟨⟨⟨825,1151,253,12355⟩,17161575202816,49010625289⟩,0,2,1,306058,28⟩

theorem cover325 : Cover (Triangular src325) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src326 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,1,2,1,306058,28⟩

theorem cover326 : Cover (Triangular src326) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src327 : Request := ⟨⟨⟨1000,1395,307,13899⟩,30557599170560,105715278267⟩,2,2,1,306058,28⟩

theorem cover327 : Cover (Triangular src327) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src328 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,3,2,1,306058,28⟩

theorem cover328 : Cover (Triangular src328) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src329 : Request := ⟨⟨⟨1200,1674,368,15636⟩,52718727069696,218807905514⟩,4,2,1,306058,28⟩

theorem cover329 : Cover (Triangular src329) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src330 : Request := ⟨⟨⟨1450,2023,445,17590⟩,92998964346880,466511127281⟩,6,2,1,306058,28⟩

theorem cover330 : Cover (Triangular src330) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src331 : Request := ⟨⟨⟨1750,2442,537,22261⟩,163381988556800,989573241440⟩,10,2,1,306058,28⟩

theorem cover331 : Cover (Triangular src331) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src332 : Request := ⟨⟨⟨2100,2930,645,31694⟩,282396798484480,2051392203643⟩,16,2,1,306058,28⟩

theorem cover332 : Cover (Triangular src332) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src333 : Request := ⟨⟨⟨3950,5511,1213,57109⟩,1877062482395136,25637257621145⟩,40,2,1,306058,28⟩

theorem cover333 : Cover (Triangular src333) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src334 : Request := ⟨⟨⟨5700,7953,1750,102908⟩,5637370734182400,111115710437454⟩,65,2,1,306058,28⟩

theorem cover334 : Cover (Triangular src334) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src335 : Request := ⟨⟨⟨10000,13953,3070,130242⟩,30428373265940480,1052197377228338⟩,110,2,1,306058,28⟩

theorem cover335 : Cover (Triangular src335) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src336 : Request := ⟨⟨⟨1000,1395,307,12355⟩,30557599170560,105715278267⟩,0,2,1,306221,27⟩

theorem cover336 : Cover (Triangular src336) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src337 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,1,2,1,306221,27⟩

theorem cover337 : Cover (Triangular src337) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src338 : Request := ⟨⟨⟨1200,1674,368,15636⟩,52718727069696,218807905514⟩,2,2,1,306221,27⟩

theorem cover338 : Cover (Triangular src338) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src339 : Request := ⟨⟨⟨1200,1674,368,17590⟩,52718727069696,218807905514⟩,3,2,1,306221,27⟩

theorem cover339 : Cover (Triangular src339) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src340 : Request := ⟨⟨⟨1200,1674,368,19788⟩,52718727069696,218807905514⟩,4,2,1,306221,27⟩

theorem cover340 : Cover (Triangular src340) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src341 : Request := ⟨⟨⟨1450,2023,445,22261⟩,92998964346880,466511127281⟩,6,2,1,306221,27⟩

theorem cover341 : Cover (Triangular src341) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src342 : Request := ⟨⟨⟨1750,2442,537,28173⟩,163381988556800,989573241440⟩,10,2,1,306221,27⟩

theorem cover342 : Cover (Triangular src342) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src343 : Request := ⟨⟨⟨2600,3628,798,40111⟩,535425056505856,4816500515660⟩,20,2,1,306221,27⟩

theorem cover343 : Cover (Triangular src343) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src344 : Request := ⟨⟨⟨3950,5512,1213,50764⟩,1877062482395136,25652240151764⟩,32,2,1,306221,27⟩

theorem cover344 : Cover (Triangular src344) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src345 : Request := ⟨⟨⟨6900,9628,2118,91474⟩,9997036108906496,238575106344005⟩,65,2,1,306221,27⟩

theorem cover345 : Cover (Triangular src345) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src346 : Request := ⟨⟨⟨10000,13953,3070,164837⟩,30428373265940480,1052197377228338⟩,110,2,1,306221,27⟩

theorem cover346 : Cover (Triangular src346) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinBridgePhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgePhysical6. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinBridgePhysical
open MidJoinStockWindow

def src384 : Request := ⟨⟨⟨1750,2442,527,35655⟩,161065121873920,975196209190⟩,4,2,1,306813,23⟩

theorem cover384 : Cover (Triangular src384) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src385 : Request := ⟨⟨⟨2100,2930,632,40111⟩,278060332482560,2019119590628⟩,6,2,1,306813,23⟩

theorem cover385 : Cover (Triangular src385) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src386 : Request := ⟨⟨⟨2100,2930,645,45124⟩,282396798484480,2051392203643⟩,8,2,1,306813,23⟩

theorem cover386 : Cover (Triangular src386) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src387 : Request := ⟨⟨⟨2600,3628,798,57109⟩,535425056505856,4816500515660⟩,13,2,1,306813,23⟩

theorem cover387 : Cover (Triangular src387) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src388 : Request := ⟨⟨⟨4800,6698,1474,102908⟩,3367547627110400,55918169002031⟩,32,2,1,306813,23⟩

theorem cover388 : Cover (Triangular src388) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src389 : Request := ⟨⟨⟨6900,9628,2077,422931⟩,9849424459857920,234966243278304⟩,65,2,1,306813,23⟩

theorem cover389 : Cover (Triangular src389) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src390 : Request := ⟨⟨⟨10000,13955,3070,164837⟩,30428373265940480,1052683166434338⟩,65,2,1,306813,23⟩

theorem cover390 : Cover (Triangular src390) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src391 : Request := ⟨⟨⟨8300,11581,2498,3000000⟩,17139238515245056,491743896877039⟩,85,2,1,306813,23⟩

theorem cover391 : Cover (Triangular src391) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src392 : Request := ⟨⟨⟨1200,1674,361,31694⟩,51955677528064,215563369662⟩,0,2,1,306947,22⟩

theorem cover392 : Cover (Triangular src392) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src393 : Request := ⟨⟨⟨1450,2023,445,31694⟩,92998964346880,466511127281⟩,1,2,1,306947,22⟩

theorem cover393 : Cover (Triangular src393) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src394 : Request := ⟨⟨⟨1450,2023,445,35655⟩,92998964346880,466511127281⟩,2,2,1,306947,22⟩

theorem cover394 : Cover (Triangular src394) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src395 : Request := ⟨⟨⟨1750,2442,537,40111⟩,163381988556800,989573241440⟩,4,2,1,306947,22⟩

theorem cover395 : Cover (Triangular src395) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src396 : Request := ⟨⟨⟨2100,2930,632,45124⟩,278060332482560,2019119590628⟩,6,2,1,306947,22⟩

theorem cover396 : Cover (Triangular src396) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src397 : Request := ⟨⟨⟨2600,3628,783,57109⟩,527755772952576,4745819470168⟩,10,2,1,306947,22⟩

theorem cover397 : Cover (Triangular src397) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src398 : Request := ⟨⟨⟨3950,5512,1213,81311⟩,1877062482395136,25652240151764⟩,20,2,1,306947,22⟩

theorem cover398 : Cover (Triangular src398) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src399 : Request := ⟨⟨⟨6900,9628,2077,185441⟩,9849424459857920,234966243278304⟩,50,2,1,306947,22⟩

theorem cover399 : Cover (Triangular src399) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src400 : Request := ⟨⟨⟨6900,9628,2077,602179⟩,9849424459857920,234966243278304⟩,65,2,1,306947,22⟩

theorem cover400 : Cover (Triangular src400) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src401 : Request := ⟨⟨⟨8300,11582,2548,234698⟩,17399709518790656,499541547131788⟩,65,2,1,306947,22⟩

theorem cover401 : Cover (Triangular src401) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src402 : Request := ⟨⟨⟨10000,13955,3010,208621⟩,29974681586237440,1036603432174989⟩,65,2,1,306947,22⟩

theorem cover402 : Cover (Triangular src402) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src403 : Request := ⟨⟨⟨1750,2442,537,31694⟩,163381988556800,989573241440⟩,0,2,1,307074,21⟩

theorem cover403 : Cover (Triangular src403) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src404 : Request := ⟨⟨⟨1750,2442,527,35655⟩,161065121873920,975196209190⟩,1,2,1,307074,21⟩

theorem cover404 : Cover (Triangular src404) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src405 : Request := ⟨⟨⟨1750,2442,527,40111⟩,161065121873920,975196209190⟩,2,2,1,307074,21⟩

theorem cover405 : Cover (Triangular src405) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src406 : Request := ⟨⟨⟨1750,2442,527,50764⟩,161065121873920,975196209190⟩,4,2,1,307074,21⟩

theorem cover406 : Cover (Triangular src406) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src407 : Request := ⟨⟨⟨2100,2930,632,45124⟩,278060332482560,2019119590628⟩,4,2,1,307074,21⟩

theorem cover407 : Cover (Triangular src407) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src408 : Request := ⟨⟨⟨2600,3628,798,57109⟩,535425056505856,4816500515660⟩,8,2,1,307074,21⟩

theorem cover408 : Cover (Triangular src408) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src409 : Request := ⟨⟨⟨3200,4465,963,91474⟩,983050615259136,10877088344236⟩,16,2,1,307074,21⟩

theorem cover409 : Cover (Triangular src409) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src410 : Request := ⟨⟨⟨5700,7954,1750,130242⟩,5637370734182400,111160708353364⟩,32,2,1,307074,21⟩

theorem cover410 : Cover (Triangular src410) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src411 : Request := ⟨⟨⟨4800,6698,1445,375939⟩,3317023033262080,55058665830093⟩,40,2,1,307074,21⟩

theorem cover411 : Cover (Triangular src411) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src412 : Request := ⟨⟨⟨6900,9628,2077,857398⟩,9849424459857920,234966243278304⟩,65,2,1,307074,21⟩

theorem cover412 : Cover (Triangular src412) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src413 : Request := ⟨⟨⟨10000,13955,3070,234698⟩,30428373265940480,1052683166434338⟩,65,2,1,307074,21⟩

theorem cover413 : Cover (Triangular src413) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src414 : Request := ⟨⟨⟨1450,2023,436,40111⟩,91566841790464,459151377566⟩,0,2,1,307195,20⟩

theorem cover414 : Cover (Triangular src414) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src415 : Request := ⟨⟨⟨1450,2023,436,45124⟩,91566841790464,459151377566⟩,1,2,1,307195,20⟩

theorem cover415 : Cover (Triangular src415) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src416 : Request := ⟨⟨⟨1750,2442,537,45124⟩,163381988556800,989573241440⟩,2,2,1,307195,20⟩

theorem cover416 : Cover (Triangular src416) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src417 : Request := ⟨⟨⟨1750,2442,527,50764⟩,161065121873920,975196209190⟩,3,2,1,307195,20⟩

theorem cover417 : Cover (Triangular src417) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src418 : Request := ⟨⟨⟨2100,2930,632,64247⟩,278060332482560,2019119590628⟩,6,2,1,307195,20⟩

theorem cover418 : Cover (Triangular src418) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinBridgePhysical
end PackedOriginalSource

/- Transported from Checkpoint.EarlyJoinBridgePhysical1. -/
section PackedOriginalSource


set_option Elab.async false

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Checkpoint.EarlyJoinBridgePhysical
open MidJoinStockWindow

def src195 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,2,2,1,303876,39⟩

theorem cover195 : Cover (Triangular src195) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src196 : Request := ⟨⟨⟨560,781,172,6096⟩,5388141854720,10440670587⟩,3,2,1,303876,39⟩

theorem cover196 : Cover (Triangular src196) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src197 : Request := ⟨⟨⟨690,962,212,6096⟩,10065769922560,23997864317⟩,4,2,1,303876,39⟩

theorem cover197 : Cover (Triangular src197) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src198 : Request := ⟨⟨⟨690,962,212,7715⟩,10065769922560,23997864317⟩,6,2,1,303876,39⟩

theorem cover198 : Cover (Triangular src198) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src199 : Request := ⟨⟨⟨825,1151,260,9763⟩,17518948515840,50057971890⟩,10,2,1,303876,39⟩

theorem cover199 : Cover (Triangular src199) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src200 : Request := ⟨⟨⟨1450,2022,445,17590⟩,92998964346880,465769321795⟩,25,2,1,303876,39⟩

theorem cover200 : Cover (Triangular src200) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src201 : Request := ⟨⟨⟨2100,2929,662,22261⟩,288013660979200,2090961110089⟩,40,2,1,303876,39⟩

theorem cover201 : Cover (Triangular src201) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src202 : Request := ⟨⟨⟨3950,5510,1213,45124⟩,1877062482395136,25622281045803⟩,85,2,1,303876,39⟩

theorem cover202 : Cover (Triangular src202) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src203 : Request := ⟨⟨⟨8300,11577,2548,91474⟩,17399709518790656,498847383098023⟩,190,2,1,303876,39⟩

theorem cover203 : Cover (Triangular src203) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src204 : Request := ⟨⟨⟨470,655,144,4817⟩,3184589537280,5168862572⟩,0,2,1,304104,38⟩

theorem cover204 : Cover (Triangular src204) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src205 : Request := ⟨⟨⟨560,781,169,5419⟩,5316921262080,10299257375⟩,1,2,1,304104,38⟩

theorem cover205 : Cover (Triangular src205) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src206 : Request := ⟨⟨⟨560,781,172,6096⟩,5388141854720,10440670587⟩,2,2,1,304104,38⟩

theorem cover206 : Cover (Triangular src206) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src207 : Request := ⟨⟨⟨690,962,212,6096⟩,10065769922560,23997864317⟩,3,2,1,304104,38⟩

theorem cover207 : Cover (Triangular src207) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src208 : Request := ⟨⟨⟨690,962,208,6858⟩,9921631092736,23645774460⟩,4,2,1,304104,38⟩

theorem cover208 : Cover (Triangular src208) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src209 : Request := ⟨⟨⟨690,962,212,8679⟩,10065769922560,23997864317⟩,6,2,1,304104,38⟩

theorem cover209 : Cover (Triangular src209) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src210 : Request := ⟨⟨⟨825,1151,253,8679⟩,17161575202816,49010625289⟩,8,2,1,304104,38⟩

theorem cover210 : Cover (Triangular src210) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src211 : Request := ⟨⟨⟨1200,1674,368,12355⟩,52718727069696,218807905514⟩,16,2,1,304104,38⟩

theorem cover211 : Cover (Triangular src211) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src212 : Request := ⟨⟨⟨1750,2441,551,15636⟩,166595992223744,1008217465165⟩,25,2,1,304104,38⟩

theorem cover212 : Cover (Triangular src212) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src213 : Request := ⟨⟨⟨2600,3627,819,28173⟩,546063062138880,4910333421859⟩,50,2,1,304104,38⟩

theorem cover213 : Cover (Triangular src213) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src214 : Request := ⟨⟨⟨6900,9625,2118,72277⟩,9997036108906496,238335796784464⟩,145,2,1,304104,38⟩

theorem cover214 : Cover (Triangular src214) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src219 : Request := ⟨⟨⟨470,655,144,5419⟩,3184589537280,5168862572⟩,0,2,1,304326,37⟩

theorem cover219 : Cover (Triangular src219) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src220 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,1,2,1,304326,37⟩

theorem cover220 : Cover (Triangular src220) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src221 : Request := ⟨⟨⟨560,781,172,6858⟩,5388141854720,10440670587⟩,2,2,1,304326,37⟩

theorem cover221 : Cover (Triangular src221) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src222 : Request := ⟨⟨⟨690,962,208,6858⟩,9921631092736,23645774460⟩,3,2,1,304326,37⟩

theorem cover222 : Cover (Triangular src222) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src223 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,4,2,1,304326,37⟩

theorem cover223 : Cover (Triangular src223) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src224 : Request := ⟨⟨⟨825,1151,253,9763⟩,17161575202816,49010625289⟩,8,2,1,304326,37⟩

theorem cover224 : Cover (Triangular src224) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src225 : Request := ⟨⟨⟨1200,1674,368,13899⟩,52718727069696,218807905514⟩,16,2,1,304326,37⟩

theorem cover225 : Cover (Triangular src225) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src226 : Request := ⟨⟨⟨2100,2929,662,19788⟩,288013660979200,2090961110089⟩,32,2,1,304326,37⟩

theorem cover226 : Cover (Triangular src226) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src227 : Request := ⟨⟨⟨5700,7951,1796,57109⟩,5749327563587584,113288194826317⟩,110,2,1,304326,37⟩

theorem cover227 : Cover (Triangular src227) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src228 : Request := ⟨⟨⟨6900,9625,2174,81311⟩,10196763128627200,243221551977378⟩,145,2,1,304326,37⟩

theorem cover228 : Cover (Triangular src228) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src229 : Request := ⟨⟨⟨10000,13950,3150,91474⟩,31027650042265600,1072717072025530⟩,190,2,1,304326,37⟩

theorem cover229 : Cover (Triangular src229) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src232 : Request := ⟨⟨⟨560,781,172,5419⟩,5388141854720,10440670587⟩,0,2,1,304543,36⟩

theorem cover232 : Cover (Triangular src232) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src233 : Request := ⟨⟨⟨560,781,172,6096⟩,5388141854720,10440670587⟩,1,2,1,304543,36⟩

theorem cover233 : Cover (Triangular src233) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src234 : Request := ⟨⟨⟨690,962,217,6096⟩,10244384358400,24434817260⟩,2,2,1,304543,36⟩

theorem cover234 : Cover (Triangular src234) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

def src235 : Request := ⟨⟨⟨690,962,212,6858⟩,10065769922560,23997864317⟩,3,2,1,304543,36⟩

theorem cover235 : Cover (Triangular src235) 2432 2412 [2432] := by
  exact ⟨by decide,by decide,triangular_of_fast _ _ _ (by decide +kernel),rfl⟩

end Checkpoint.EarlyJoinBridgePhysical
end PackedOriginalSource

end Merged_CP_Batch_EarlyJoinBridgePhysical0_e8c2f0830db835a7

-- merge9 module CP_EarlyJoinBridgeRescuePlans6
section Merged_CP_EarlyJoinBridgeRescuePlans6

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks

namespace Lower6960.EarlyJoinBridgeRescueData.CubicSingletons9
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,13⟩
  bank i := ![bank221 35655, bank221 40111, bank228 40111, bank227 45124, bank236 57109, bank245 72277, bank270 102908, bank303 164837, bank332 164837, bank342 762132, bank382 422931] i
  reserve i := ![0, 1, 2, 3, 6, 10, 20, 32, 40, 85, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 13

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank228 40111
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 57109
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank332 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank342 762132
    · exact Checkpoint.EarlyJoinBridgeRanks.rank382 422931
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover762⟩
    · exact ⟨_, cover763⟩
    · exact ⟨_, cover764⟩
    · exact ⟨_, cover765⟩
    · exact ⟨_, cover766⟩
    · exact ⟨_, cover767⟩
    · exact ⟨_, cover768⟩
    · exact ⟨_, cover772⟩
    · exact ⟨_, cover774⟩
    · exact ⟨_, cover775⟩
    · exact ⟨_, cover776⟩

def price : EarlyPrice := ⟨3, 13, 10, 90/100, 80/100, ![3857005246920, 624949851436, 15233038100, 2343564930], 7846820293846941⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.CubicSingletons9


namespace Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper0
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,50⟩
  bank i := ![bank134 4817, bank142 4817, bank143 5419, bank156 5419, bank156 6096, bank193 8679, bank222 12355, bank233 13899, bank249 19788, bank324 50764, bank376 102908] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 25, 40, 110, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 296043
  seedFloor := 41

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 4817
    · exact Checkpoint.EarlyJoinBridgeRanks.rank143 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 6096
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 8679
    · exact Checkpoint.EarlyJoinBridgeRanks.rank222 12355
    · exact Checkpoint.EarlyJoinBridgeRanks.rank233 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank249 19788
    · exact Checkpoint.EarlyJoinBridgeRanks.rank324 50764
    · exact Checkpoint.EarlyJoinBridgeRanks.rank376 102908
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover145⟩
    · exact ⟨_, cover146⟩
    · exact ⟨_, cover147⟩
    · exact ⟨_, cover148⟩
    · exact ⟨_, cover149⟩
    · exact ⟨_, cover150⟩
    · exact ⟨_, cover151⟩
    · exact ⟨_, cover152⟩
    · exact ⟨_, cover153⟩
    · exact ⟨_, cover154⟩
    · exact ⟨_, cover155⟩

def price : EarlyPrice := ⟨2, 50, 10, 65/100, 60/100, ![2003067276028, 250241277918, 61313619150, 1226295000], 1200682488983155⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper0


namespace Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper1
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,56⟩
  bank i := ![bank101 3008, bank134 3384, bank133 3807, bank134 4282, bank142 4282, bank142 5419, bank156 5419, bank194 6858, bank219 10983, bank248 25043, bank336 64247] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 13, 25, 65, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 292905
  seedFloor := 51

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank101 3008
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 3384
    · exact Checkpoint.EarlyJoinBridgeRanks.rank133 3807
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 4282
    · exact Checkpoint.EarlyJoinBridgeRanks.rank142 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank156 5419
    · exact Checkpoint.EarlyJoinBridgeRanks.rank194 6858
    · exact Checkpoint.EarlyJoinBridgeRanks.rank219 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank248 25043
    · exact Checkpoint.EarlyJoinBridgeRanks.rank336 64247
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover128⟩
    · exact ⟨_, cover129⟩
    · exact ⟨_, cover130⟩
    · exact ⟨_, cover131⟩
    · exact ⟨_, cover132⟩
    · exact ⟨_, cover133⟩
    · exact ⟨_, cover134⟩
    · exact ⟨_, cover135⟩
    · exact ⟨_, cover136⟩
    · exact ⟨_, cover137⟩
    · exact ⟨_, cover138⟩

def price : EarlyPrice := ⟨2, 56, 10, 60/100, 50/100, ![1400610170306, 160130223904, 38150696500, 681275000], 694771678395594⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper1


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases0
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,1⟩
  bank i := ![bank221 64247, bank221 72277, bank220 91474, bank226 102908, bank236 102908, bank245 130242, bank245 115771, bank252 146522, bank303 185441, bank345 375939] i
  reserve i := ![0, 1, 2, 4, 6, 10, 8, 13, 20, 50] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 1

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank220 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank226 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 115771
    · exact Checkpoint.EarlyJoinBridgeRanks.rank252 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank345 375939
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover640⟩
    · exact ⟨_, cover641⟩
    · exact ⟨_, cover642⟩
    · exact ⟨_, cover643⟩
    · exact ⟨_, cover644⟩
    · exact ⟨_, cover646⟩
    · exact ⟨_, cover645⟩
    · exact ⟨_, cover647⟩
    · exact ⟨_, cover648⟩
    · exact ⟨_, cover651⟩

def price : EarlyPrice := ⟨3, 1, 9, 100/100, 80/100, ![146351924883, 295131519216, 668033652, 1336065588], 10483915907760264⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases0


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases1
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,3⟩
  bank i := ![bank220 64247, bank221 72277, bank221 81311, bank227 91474, bank245 130242, bank236 102908, bank251 146522, bank270 185441, bank303 208621, bank332 297039, bank382 762132] i
  reserve i := ![0, 1, 2, 4, 10, 6, 13, 20, 25, 40, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385916
  seedFloor := 2

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank220 64247
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 72277
    · exact Checkpoint.EarlyJoinBridgeRanks.rank221 81311
    · exact Checkpoint.EarlyJoinBridgeRanks.rank227 91474
    · exact Checkpoint.EarlyJoinBridgeRanks.rank245 130242
    · exact Checkpoint.EarlyJoinBridgeRanks.rank236 102908
    · exact Checkpoint.EarlyJoinBridgeRanks.rank251 146522
    · exact Checkpoint.EarlyJoinBridgeRanks.rank270 185441
    · exact Checkpoint.EarlyJoinBridgeRanks.rank303 208621
    · exact Checkpoint.EarlyJoinBridgeRanks.rank332 297039
    · exact Checkpoint.EarlyJoinBridgeRanks.rank382 762132
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover652⟩
    · exact ⟨_, cover653⟩
    · exact ⟨_, cover654⟩
    · exact ⟨_, cover655⟩
    · exact ⟨_, cover657⟩
    · exact ⟨_, cover656⟩
    · exact ⟨_, cover658⟩
    · exact ⟨_, cover659⟩
    · exact ⟨_, cover661⟩
    · exact ⟨_, cover663⟩
    · exact ⟨_, cover664⟩

def price : EarlyPrice := ⟨3, 3, 10, 95/100, 80/100, ![890081006556, 606170783945, 3515327830, 2343564930], 13260401000222248⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases1


namespace Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases10
open Checkpoint.EarlyJoinBridgePhysical
open Research6969.TransitionBanks
open Lower6960.EarlyJoinBridgeRescue
open Lower6960.EarlyJoinBridgeMain (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,5,1,15⟩
  bank i := ![bank134 9763, bank141 10983, bank141 13899, bank193 17590, bank224 35655, bank249 45124, bank262 164837, bank375 234698, bank319 857398, bank375 234698] i
  reserve i := ![0, 1, 3, 8, 25, 40, 85, 245, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 643194
  seedFloor := 9

theorem sources : plan.Sources 2412 (Band.near).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.EarlyJoinBridgeRanks.rank134 9763
    · exact Checkpoint.EarlyJoinBridgeRanks.rank141 10983
    · exact Checkpoint.EarlyJoinBridgeRanks.rank141 13899
    · exact Checkpoint.EarlyJoinBridgeRanks.rank193 17590
    · exact Checkpoint.EarlyJoinBridgeRanks.rank224 35655
    · exact Checkpoint.EarlyJoinBridgeRanks.rank249 45124
    · exact Checkpoint.EarlyJoinBridgeRanks.rank262 164837
    · exact Checkpoint.EarlyJoinBridgeRanks.rank375 234698
    · exact Checkpoint.EarlyJoinBridgeRanks.rank319 857398
    · exact Checkpoint.EarlyJoinBridgeRanks.rank375 234698
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1465⟩
    · exact ⟨_, cover1466⟩
    · exact ⟨_, cover1467⟩
    · exact ⟨_, cover1468⟩
    · exact ⟨_, cover1469⟩
    · exact ⟨_, cover1470⟩
    · exact ⟨_, cover1473⟩
    · exact ⟨_, cover1475⟩
    · exact ⟨_, cover1474⟩
    · exact ⟨_, cover1475⟩

def price : EarlyPrice := ⟨5, 15, 9, 85/100, 70/100, ![5006686451608, 1365591271172, 17926945720, 4780536460], 2977246770926519⟩
theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases10

end Merged_CP_EarlyJoinBridgeRescuePlans6

-- merge9 module CP_EarlyJoinBridgeCases5
section Merged_CP_EarlyJoinBridgeCases5

set_option Elab.async false

set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons8
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4961,132,4305,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons8.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons8.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons8.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 12 12 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons8.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons8.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons8.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons8.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons8.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons8.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons8.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons8.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons8.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 224945934342832432 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons8

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons9
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,4928,132,4162,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.CubicSingletons9.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons9.plan Lower6960.EarlyJoinBridgeRescueData.CubicSingletons9.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 13 13 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.CubicSingletons9.plan, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons9.price, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons9.valid, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons9.priced, Lower6960.EarlyJoinBridgeMainCases.CubicSingletons9.sources,
   Lower6960.EarlyJoinBridgeRescueData.CubicSingletons9.plan, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons9.price, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons9.sources, Lower6960.EarlyJoinBridgeRescueData.CubicSingletons9.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 225333605703160980 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedCubicSingletons9

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHighQuadraticUpper0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨336,4203,69,1058,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticUpper0.plan Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper0.plan Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 41 50 296043 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HighQuadraticUpper0.plan, Lower6960.EarlyJoinBridgeMainCases.HighQuadraticUpper0.price, Lower6960.EarlyJoinBridgeMainCases.HighQuadraticUpper0.valid, Lower6960.EarlyJoinBridgeMainCases.HighQuadraticUpper0.priced, Lower6960.EarlyJoinBridgeMainCases.HighQuadraticUpper0.sources,
   Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper0.plan, Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper0.price, Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper0.sources, Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 204102008812874711 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHighQuadraticUpper0

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHighQuadraticUpper1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨335,3998,50,849,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HighQuadraticUpper1.plan Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper1.plan Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 2 51 56 292905 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HighQuadraticUpper1.plan, Lower6960.EarlyJoinBridgeMainCases.HighQuadraticUpper1.price, Lower6960.EarlyJoinBridgeMainCases.HighQuadraticUpper1.valid, Lower6960.EarlyJoinBridgeMainCases.HighQuadraticUpper1.priced, Lower6960.EarlyJoinBridgeMainCases.HighQuadraticUpper1.sources,
   Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper1.plan, Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper1.price, Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper1.sources, Lower6960.EarlyJoinBridgeRescueData.HighQuadraticUpper1.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 192478330169843925 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHighQuadraticUpper1

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5422,223,7405,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases0.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases0.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases0.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 1 1 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases0.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases0.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases0.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases0.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases0.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases0.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases0.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases0.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases0.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 214689049446752746 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases0

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,5386,179,6947,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases1.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases1.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases1.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 3 2 3 385916 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases1.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases1.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases1.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases1.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases1.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases1.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases1.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases1.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases1.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 222392779369432720 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases1

namespace Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases10
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def terminalExit : Exit := ⟨342,4774,65,1141,false⟩

theorem exit_checked : terminalExit.Valid Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases10.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases10.plan Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases10.price := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro yes
  cases yes

def data : NearCase 5 9 15 643194 :=
  ⟨Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases10.plan, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases10.price, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases10.valid, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases10.priced, Lower6960.EarlyJoinBridgeMainCases.HigherHelperCases10.sources,
   Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases10.plan, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases10.price, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases10.sources, Lower6960.EarlyJoinBridgeRescueData.HigherHelperCases10.priced,
   rfl,rfl,rfl,rfl,terminalExit,exit_checked⟩

theorem fee_exact : data.fee = 207516757872899281 := by
  rw [NearCase.fee.eq_1 data, extra_fast data.exit EarlyJoinBridgeMain.Band.near data.rp (by decide)]
  decide +kernel

theorem uniform_checked : data.uniform := by
  unfold NearCase.uniform
  rw [fee_exact]
  decide +kernel

end Lower6960.EarlyJoinBridgePrefix.NearSavedHigherHelperCases10

end Merged_CP_EarlyJoinBridgeCases5
