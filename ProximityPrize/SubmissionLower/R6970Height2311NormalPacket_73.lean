import ProximityPrize.SubmissionLower.R6970Height2313Rescue_73
import ProximityPrize.SubmissionLower.R6970Height2313Sources_73
import ProximityPrize.SubmissionLower.R6970Height2308RankBoundedPair_73
import ProximityPrize.SubmissionLower.R6970PrimaryPointwiseBill_73
import ProximityPrize.SubmissionLower.R6970Height2308SeedTwoPrimary_73
import ProximityPrize.SubmissionLower.R6970Height2313MainFast_73
import ProximityPrize.SubmissionLower.Z6969Pack0642_73
import ProximityPrize.SubmissionLower.Bundle6970_828b5b46b549b06d_73
import ProximityPrize.SubmissionLower.R6970TransferRescuePlan_73
import ProximityPrize.SubmissionLower.Z6969Pack0589_73
import ProximityPrize.SubmissionLower.Bundle6970_0d932b1d02cdb0ad_73
import ProximityPrize.SubmissionLower.R6970ExactPrimaryBill_73
import ProximityPrize.SubmissionLower.R6970Height2308PointwiseDirectPair_73
import ProximityPrize.SubmissionLower.Bundle6970_6632846eabe9b5ce_73
import ProximityPrize.SubmissionLower.R6970Height2308PrimaryExactSeed02_73
import ProximityPrize.SubmissionLower.R6970Height2308PrimaryExactSeed01_73
import ProximityPrize.SubmissionLower.R6970Height2313Classification_73
import ProximityPrize.SubmissionLower.R6970Height2313PairState_73

section ZMerged_R6970Height2313NormalPlans01
set_option Elab.async false

namespace Research6970.Height2313

open _root_.Lower6960 _root_.Research6969

section Z6969Source0816
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed13
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open _root_.Research6969.PhysicalCatalogue _root_.Research6969.TransitionBanks

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,2,1,13⟩
  bank i := ![Physical.src498.bank, Physical.src499.bank, Physical.src500.bank, Physical.src501.bank, Physical.src502.bank, Physical.src503.bank, Physical.src505.bank, Physical.src504.bank, Physical.src506.bank, Physical.src507.bank] i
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

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Physical.rank498
    · exact Physical.rank499
    · exact Physical.rank500
    · exact Physical.rank501
    · exact Physical.rank502
    · exact Physical.rank503
    · exact Physical.rank505
    · exact Physical.rank504
    · exact Physical.rank506
    · exact Physical.rank507
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Physical.cover498⟩
    · exact ⟨_, Physical.cover499⟩
    · exact ⟨_, Physical.cover500⟩
    · exact ⟨_, Physical.cover501⟩
    · exact ⟨_, Physical.cover502⟩
    · exact ⟨_, Physical.cover503⟩
    · exact ⟨_, Physical.cover505⟩
    · exact ⟨_, Physical.cover504⟩
    · exact ⟨_, Physical.cover506⟩
    · exact ⟨_, Physical.cover507⟩

def price : NormalPrice := ⟨13, 6225506901011179/6663225626066944, 860115/1048102, ![2684999032200, 223153223640, 7309113450, 562249500], 17265386014262161⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Research6969.NormalPrefixData.Seed13
end Z6969Source0816


section Z6969Source0819
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed14
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open _root_.Research6969.PhysicalCatalogue _root_.Research6969.TransitionBanks

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,14⟩
  bank i := ![Physical.src487.bank, Physical.src488.bank, Physical.src489.bank, Physical.src491.bank, Physical.src490.bank, Physical.src492.bank, Physical.src494.bank, Physical.src493.bank, Physical.src495.bank, Physical.src496.bank, Physical.src497.bank] i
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

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Physical.rank487
    · exact Physical.rank488
    · exact Physical.rank489
    · exact Physical.rank491
    · exact Physical.rank490
    · exact Physical.rank492
    · exact Physical.rank494
    · exact Physical.rank493
    · exact Physical.rank495
    · exact Physical.rank496
    · exact Physical.rank497
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Physical.cover487⟩
    · exact ⟨_, Physical.cover488⟩
    · exact ⟨_, Physical.cover489⟩
    · exact ⟨_, Physical.cover491⟩
    · exact ⟨_, Physical.cover490⟩
    · exact ⟨_, Physical.cover492⟩
    · exact ⟨_, Physical.cover494⟩
    · exact ⟨_, Physical.cover493⟩
    · exact ⟨_, Physical.cover495⟩
    · exact ⟨_, Physical.cover496⟩
    · exact ⟨_, Physical.cover497⟩

def price : NormalPrice := ⟨14, 200918836244299/220319602180096, 865721/1039665, ![2891536847640, 224431001768, 9347570232, 667695600], 16674989877906061⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Research6969.NormalPrefixData.Seed14
end Z6969Source0819


section Z6969Source0821
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed15
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open _root_.Research6969.PhysicalCatalogue _root_.Research6969.TransitionBanks

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,15⟩
  bank i := ![Physical.src476.bank, Physical.src477.bank, Physical.src479.bank, Physical.src478.bank, Physical.src481.bank, Physical.src480.bank, Physical.src482.bank, Physical.src483.bank, Physical.src484.bank, Physical.src485.bank, Physical.src486.bank] i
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

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Physical.rank476
    · exact Physical.rank477
    · exact Physical.rank479
    · exact Physical.rank478
    · exact Physical.rank481
    · exact Physical.rank480
    · exact Physical.rank482
    · exact Physical.rank483
    · exact Physical.rank484
    · exact Physical.rank485
    · exact Physical.rank486
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Physical.cover476⟩
    · exact ⟨_, Physical.cover477⟩
    · exact ⟨_, Physical.cover479⟩
    · exact ⟨_, Physical.cover478⟩
    · exact ⟨_, Physical.cover481⟩
    · exact ⟨_, Physical.cover480⟩
    · exact ⟨_, Physical.cover482⟩
    · exact ⟨_, Physical.cover483⟩
    · exact ⟨_, Physical.cover484⟩
    · exact ⟨_, Physical.cover485⟩
    · exact ⟨_, Physical.cover486⟩

def price : NormalPrice := ⟨15, 5563322728555097/6068387176251392, 198119/238634, ![3098075193900, 225708783180, 10015253820, 667695600], 14958848125981005⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Research6969.NormalPrefixData.Seed15
end Z6969Source0821


section Z6969Source0824
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed16
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open _root_.Research6969.PhysicalCatalogue _root_.Research6969.TransitionBanks

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,16⟩
  bank i := ![Physical.src465.bank, Physical.src466.bank, Physical.src467.bank, Physical.src468.bank, Physical.src470.bank, Physical.src469.bank, Physical.src471.bank, Physical.src472.bank, Physical.src473.bank, Physical.src474.bank, Physical.src475.bank] i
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

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Physical.rank465
    · exact Physical.rank466
    · exact Physical.rank467
    · exact Physical.rank468
    · exact Physical.rank470
    · exact Physical.rank469
    · exact Physical.rank471
    · exact Physical.rank472
    · exact Physical.rank473
    · exact Physical.rank474
    · exact Physical.rank475
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Physical.cover465⟩
    · exact ⟨_, Physical.cover466⟩
    · exact ⟨_, Physical.cover467⟩
    · exact ⟨_, Physical.cover468⟩
    · exact ⟨_, Physical.cover470⟩
    · exact ⟨_, Physical.cover469⟩
    · exact ⟨_, Physical.cover471⟩
    · exact ⟨_, Physical.cover472⟩
    · exact ⟨_, Physical.cover473⟩
    · exact ⟨_, Physical.cover474⟩
    · exact ⟨_, Physical.cover475⟩

def price : NormalPrice := ⟨16, 2493245173832569/2762614100721664, 261373280092821131207941/316125164402176917372928, ![3304613540160, 226986564592, 10682937408, 667695600], 13277149078822494⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Research6969.NormalPrefixData.Seed16
end Z6969Source0824


section Z6969Source0826
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed17
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open _root_.Research6969.PhysicalCatalogue _root_.Research6969.TransitionBanks

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,17⟩
  bank i := ![Physical.src454.bank, Physical.src455.bank, Physical.src456.bank, Physical.src457.bank, Physical.src458.bank, Physical.src459.bank, Physical.src460.bank, Physical.src461.bank, Physical.src462.bank, Physical.src463.bank, Physical.src464.bank] i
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

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Physical.rank454
    · exact Physical.rank455
    · exact Physical.rank456
    · exact Physical.rank457
    · exact Physical.rank458
    · exact Physical.rank459
    · exact Physical.rank460
    · exact Physical.rank461
    · exact Physical.rank462
    · exact Physical.rank463
    · exact Physical.rank464
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Physical.cover454⟩
    · exact ⟨_, Physical.cover455⟩
    · exact ⟨_, Physical.cover456⟩
    · exact ⟨_, Physical.cover457⟩
    · exact ⟨_, Physical.cover458⟩
    · exact ⟨_, Physical.cover459⟩
    · exact ⟨_, Physical.cover460⟩
    · exact ⟨_, Physical.cover461⟩
    · exact ⟨_, Physical.cover462⟩
    · exact ⟨_, Physical.cover463⟩
    · exact ⟨_, Physical.cover464⟩

def price : NormalPrice := ⟨17, 1746890482697078306266547/1960804737984294889193472, 48379/60249, ![3511151355600, 228264342720, 11350619280, 667695600], 11662411110651981⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Research6969.NormalPrefixData.Seed17
end Z6969Source0826


section Z6969Source0828
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Research6969.NormalPrefixData.Seed18
open Research6970.Height2313.Lower6960.Prefix6969Rescue
open _root_.Research6969.PhysicalCatalogue _root_.Research6969.TransitionBanks

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,18⟩
  bank i := ![Physical.src443.bank, Physical.src444.bank, Physical.src445.bank, Physical.src446.bank, Physical.src448.bank, Physical.src447.bank, Physical.src449.bank, Physical.src450.bank, Physical.src451.bank, Physical.src453.bank, Physical.src452.bank] i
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

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Physical.rank443
    · exact Physical.rank444
    · exact Physical.rank445
    · exact Physical.rank446
    · exact Physical.rank448
    · exact Physical.rank447
    · exact Physical.rank449
    · exact Physical.rank450
    · exact Physical.rank451
    · exact Physical.rank453
    · exact Physical.rank452
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, Physical.cover443⟩
    · exact ⟨_, Physical.cover444⟩
    · exact ⟨_, Physical.cover445⟩
    · exact ⟨_, Physical.cover446⟩
    · exact ⟨_, Physical.cover448⟩
    · exact ⟨_, Physical.cover447⟩
    · exact ⟨_, Physical.cover449⟩
    · exact ⟨_, Physical.cover450⟩
    · exact ⟨_, Physical.cover451⟩
    · exact ⟨_, Physical.cover453⟩
    · exact ⟨_, Physical.cover452⟩

def price : NormalPrice := ⟨18, 3873805721900947/4479890187354112, 464054/576549, ![3717689701860, 229542124132, 12018302868, 667695600], 10361350759415493⟩
theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel

end Research6969.NormalPrefixData.Seed18
end Z6969Source0828


end Research6970.Height2313

end ZMerged_R6970Height2313NormalPlans01

section ZMerged_R6970Height2308PointwisePair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308

open _root_.Lower6960 _root_.Research6969

noncomputable section

open Finset Polynomial
open K1 (K)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated nodeL)
open K1_14_2 (UsesSeed toJet)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Parent)
open Research6970.Height2313.Lower6960
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Lower6960.Far6969RescueGeometry (Model Family word OnSurface)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open PrefixRows (Common)
open Research6966
open scoped Classical BigOperators

private theorem cap_nat_pointwise {n k : ℕ} {q : ℚ}
    (cap : (n : ℚ) ≤ q) (rounded : q < (k : ℚ)+1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast cap.trans_lt rounded

/-- Produce the native normal pair, pay both real prefixes and filter the
main parent set by exclusion of the original exceptional jet. -/
theorem of_rank_pointwise_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    {main : Research6970.Height2313.Lower6960.Prefix6969Main.Plan} {mp : Research6970.Height2313.Lower6960.Prefix6969Main.Pricing}
    (mainValid : main.Valid) (mainPrice : mp.Valid main Band.near)
    {first extra low floor : ℕ} {outer : P1_7.Bank}
    {lossCap : ℕ}
    (mainSource : main.Sources first 2377 outer extra 2 low floor)
    {rescue : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan} {rp : Research6970.Height2313.Lower6960.Prefix6969Rescue.TransferPrice}
    (rescueSource : rescue.Sources first 2377) (rescuePrice : rp.Valid rescue)
    (mainBill : Prefix6969Main.RankBill.Pointwise main mp .near lossCap)
    {m r : JointLedger.Book} (checked : RankBoundedNormalBounds main mp rescue rp m r lossCap)
    (firstPos : 0 < first)
    (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G rescue.primeShape)
    (known : Common (evaluated Crt (word M) outer.shape
      (HelperSource.cutoffCount outer.shape 179701 M.overhead.toNat 10-1)) G)
    (mainDegree : 2 ≤ jetDegree G) (mainSeed : low ≤ seedDegree G)
    (mainFloor : floor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw)
    (rescueDegree : rescue.degree ≤ jetDegree G) (rescueSeed : rescue.seedFloor ≤ seedDegree G)
    (rescueFloor : rescue.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G m r, P.mainGrade=checked.mainGrade ∧ P.rescueGrade=checked.rescueGrade := by
  classical
  obtain ⟨R, I, C, A, identity, mainCount, mainMass, mainGeom, mainOrigin, mainCover⟩ :=
    Research6970.Height2313.Lower6960.Prefix6969Main.main_prefix_rank_pointwise F Crt main mainValid Band.near mp mainPrice mainSource mainBill firstPos lo hi
      noPole residues phys known mainDegree mainSeed mainFloor
  have subRes : ∀ γ∈Research6970.Height2313.Lower6960.Prefix6969Pair.zeros F G,
      MarkResidues D (M.label γ) ((Research6970.Height2313.Lower6960.Prefix6969Pair.zeros_family F G).scalar γ) :=
    fun γ hγ => residues γ (mem_filter.mp hγ).1
  have roots : ∀ γ∈Research6970.Height2313.Lower6960.Prefix6969Pair.zeros F G,
      jetAt G (M.label γ) ((Research6970.Height2313.Lower6960.Prefix6969Pair.zeros_family F G).scalar γ) = 0 :=
    fun γ hγ => (mem_filter.mp hγ).2
  obtain ⟨Q, B, S, _, rescueCount, rescueMass, rescueGeom, rescueCover⟩ :=
    Research6970.Height2313.Lower6960.Prefix6969Rescue.normal_prefix_transferred (Research6970.Height2313.Lower6960.Prefix6969Pair.zeros_family F G) (Crt := Crt)
      rescueSource rescuePrice lo hi noPole subRes phys prime slope seeded caps
      rescueDegree rescueSeed rescueFloor roots
  let keep := A.filter (fun q => G∉q.asIdeal)
  have activeM (J) (mem : J∈I.final) : Active J := (I.kept_geom (mem_filter.mp mem).1).1
  have activeR (J) (mem : J∈B.final) : Active J :=
    (Q.parent_geom (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.Book.final_initial B mem)).1
  refine ⟨⟨C.paid ∪ Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B, keep, S, I.final, B.final, activeM, activeR,
    ?_, ?_, fun q h => mainOrigin q (mem_filter.mp h).1, fun q h => (rescueGeom q h).2.2.2,
    mp.retainedCredit, rp.credit, checked.mainOrd, checked.mainSeed, checked.rescueOrd, checked.rescueSeed,
    ?_, cap_nat_pointwise (mainMass 1) checked.mainMass, cap_nat_pointwise (rescueMass 1) checked.rescueMass,
    checked.mainGrade, checked.rescueGrade, cap_nat_pointwise (mainMass 0) checked.mainDegree,
    cap_nat_pointwise (rescueMass 0) checked.rescueDegree, ?_⟩, rfl, rfl⟩
  · intro q h
    have parent := mainGeom q (mem_filter.mp h).1
    exact ⟨parent.1, parent.2, (mem_filter.mp h).2⟩
  · intro q h
    have parent := rescueGeom q h
    exact ⟨parent.1, parent.2.1, parent.2.2.1⟩
  · have union := card_union_le C.paid (Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B)
    have mainPaid := mainCount.trans checked.main_fee
    have rescuePaid := rescueCount.trans checked.rescue_fee
    change (C.paid ∪ Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.paid B).card +
      mp.charge I.final + Research6970.Height2313.Lower6960.Prefix6969Rescue.Invoice.charge B rp.credit ≤ m.fee+r.fee
    omega
  · intro γ hγ
    by_cases root : jetAt G (M.label γ) (F.scalar γ) = 0
    · rcases rescueCover γ (mem_filter.mpr ⟨hγ,root⟩) with paid | ⟨reg,on⟩
      · exact Or.inl (mem_union_right _ paid)
      · exact Or.inr (Or.inr ⟨root,reg,on⟩)
    · have inMain : γ∈R.marks := mem_filter.mpr ⟨hγ, by simpa only [identity] using root⟩
      rcases mainCover γ inMain with paid | ⟨q,mem,on⟩
      · exact Or.inl (mem_union_left _ paid)
      · exact Or.inr (Or.inl ⟨root,q,mem_filter.mpr ⟨mem,fun owns => root (on G owns)⟩,on⟩)

end
end Research6970.Height2308

end ZMerged_R6970Height2308PointwisePair

section ZMerged_R6970Height2308SeedThreePrimary
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Research6970.Height2308.SeedThreePrimary
open Research6970.Height2313.Lower6960.Prefix6969Main
open _root_.Lower6960
open _root_.Research6969
open _root_.Research6969.PhysicalWindow

def head : Request :=
  ⟨_root_.Research6969.TransitionBanks.bank154 9594,12,3,2,436831,4⟩

private theorem headAt2308 : (Triangular head) 2372 2372 :=
  triangular_of_fast _ _ _ (by decide +kernel)
private theorem headAt2309 : (Triangular head) 2373 2373 :=
  triangular_of_fast _ _ _ (by decide +kernel)
private theorem headAt2310 : (Triangular head) 2374 2374 :=
  triangular_of_fast _ _ _ (by decide +kernel)
private theorem headAt2311 : (Triangular head) 2375 2375 :=
  triangular_of_fast _ _ _ (by decide +kernel)
private theorem headAt2312 : (Triangular head) 2376 2376 :=
  triangular_of_fast _ _ _ (by decide +kernel)
private theorem headAt2313 : (Triangular head) 2377 2377 :=
  triangular_of_fast _ _ _ (by decide +kernel)

private theorem headCover : (Cover (Triangular head) 2377 2372 [2372, 2373, 2374, 2375, 2376, 2377]) :=
  ⟨by decide, by decide, headAt2308, by decide, by decide, headAt2309, by decide, by decide, headAt2310, by decide, by decide, headAt2311, by decide, by decide, headAt2312, by decide, by decide, headAt2313, rfl⟩

def plan : Plan where
  last := 21
  reserve i := ![0, 1, 2, 3, 5, 9, 12, 9, 12, 20, 16, 23, 21, 37, 36, 64, 77, 103, 25, 27, 25, 116] i
  bank i := ![Research6970.Height2308.SeedTwoPrimary.bank0, Research6970.Height2308.SeedTwoPrimary.bank1, Research6970.Height2308.SeedTwoPrimary.bank2, Research6970.Height2308.SeedTwoPrimary.bank3, Research6970.Height2308.SeedTwoPrimary.bank4, Research6970.Height2308.SeedTwoPrimary.bank5, Research6970.Height2308.SeedTwoPrimary.bank6, Research6970.Height2308.SeedTwoPrimary.bank7, Research6970.Height2308.SeedTwoPrimary.bank8, Research6970.Height2308.SeedTwoPrimary.bank9, Research6970.Height2308.SeedTwoPrimary.bank10, Research6970.Height2308.SeedTwoPrimary.bank11, Research6970.Height2308.SeedTwoPrimary.bank12, Research6970.Height2308.SeedTwoPrimary.bank13, Research6970.Height2308.SeedTwoPrimary.bank14, Research6970.Height2308.SeedTwoPrimary.bank15, Research6970.Height2308.SeedTwoPrimary.bank16, Research6970.Height2308.SeedTwoPrimary.bank17, Research6970.Height2308.SeedTwoPrimary.bank18, Research6970.Height2308.SeedTwoPrimary.bank19, Research6970.Height2308.SeedTwoPrimary.bank20, Research6970.Height2308.SeedTwoPrimary.bank21] i
  head := head
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 14, 13]
  historyValues := [![14018, 176796, 824580, 4648537],
    ![23965/2, 155900, 705712, 8121321/2],
    ![17372/3, 676012/9, 630208, 3356224],
    ![3599, 363059/8, 3290432/9, 2026466],
    ![16211/9, 208397/9, 1900241/8, 5067001/4],
    ![40369/50, 524933/50, 4749116/49, 27304524/49],
    ![86978/169, 1265286/169, 436734/5, 27304524/49],
    ![86978/169, 1265286/169, 436734/5, 23591646/49],
    ![86978/169, 1218892/169, 1943136/25, 2950688/9],
    ![86978/169, 1218892/169, 1943136/25, 2950688/9],
    ![86978/169, 1218892/169, 1943136/25, 2950688/9],
    ![233764/529, 1218892/169, 1943136/25, 2950688/9],
    ![233764/529, 1218892/169, 15924776/225, 4350879/16],
    ![233764/529, 15437573/2738, 8596113/169, 34210801/144],
    ![42665/108, 15437573/2738, 8596113/169, 34210801/144],
    ![588235/1922, 15437573/2738, 8596113/169, 34210801/144],
    ![588235/1922, 6955971/1369, 124910004/2809, 6086860/27],
    ![2809786/9801, 6955971/1369, 124910004/2809, 6086860/27],
    ![2809786/9801, 6955971/1369, 124910004/2809, 6086860/27],
    ![2809786/9801, 6955971/1369, 124910004/2809, 6086860/27],
    ![2809786/9801, 6955971/1369, 124910004/2809, 6086860/27],
    ![2809786/9801, 6678610/1369, 135928269/3200, 72199009/324]]

theorem valid : plan.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Research6970.Height2313.ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 3, 3, 0, 0, 4, 0, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 7, 6, 0, 1, 12, 11, 1, 0, 0, 0, 3, 0, 0, 0, 0, 4, 25, 24, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 37, 35] (by decide +kernel)


theorem sources (U : ℕ) (hU : 9594 ≤ U) :
    plan.Sources 2372 (Band.near).last (_root_.Research6969.TransitionBanks.bank154 U) 128595 2 3 308236 := by
  refine {
    free := ?_
    rank := _root_.Research6969.TransitionBanks.rank154 9594
    width := ?_
    reserve_fit := by decide
    narrow := by decide
    seed_small := by decide
    same_m := rfl
    same_ord := rfl
    same_slope := rfl
    seed_le := hU
    reserve_le := by decide
    level := by decide
    slope := by decide
    weight := by decide
    seed := by decide
    extra_fit := by decide
    degree := by decide
    physical := ⟨_, headCover⟩ }
  · intro i; fin_cases i
    · exact Research6970.Height2308.SeedTwoPrimary.free0
    · exact Research6970.Height2308.SeedTwoPrimary.free1
    · exact Research6970.Height2308.SeedTwoPrimary.free2
    · exact Research6970.Height2308.SeedTwoPrimary.free3
    · exact Research6970.Height2308.SeedTwoPrimary.free4
    · exact Research6970.Height2308.SeedTwoPrimary.free5
    · exact Research6970.Height2308.SeedTwoPrimary.free6
    · exact Research6970.Height2308.SeedTwoPrimary.free7
    · exact Research6970.Height2308.SeedTwoPrimary.free8
    · exact Research6970.Height2308.SeedTwoPrimary.free9
    · exact Research6970.Height2308.SeedTwoPrimary.free10
    · exact Research6970.Height2308.SeedTwoPrimary.free11
    · exact Research6970.Height2308.SeedTwoPrimary.free12
    · exact Research6970.Height2308.SeedTwoPrimary.free13
    · exact Research6970.Height2308.SeedTwoPrimary.free14
    · exact Research6970.Height2308.SeedTwoPrimary.free15
    · exact Research6970.Height2308.SeedTwoPrimary.free16
    · exact Research6970.Height2308.SeedTwoPrimary.free17
    · exact Research6970.Height2308.SeedTwoPrimary.free18
    · exact Research6970.Height2308.SeedTwoPrimary.free19
    · exact Research6970.Height2308.SeedTwoPrimary.free20
    · exact Research6970.Height2308.SeedTwoPrimary.free21
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing :=
  ⟨3270857999921527/6181851246886912, 9337228786227734231711581/12663265364600944235380736, [381098484, 328782945, 207908708, 124001601, 71600492, 30542722, 26305018, 26305018, 44985702, 44985702, 44985702, 43589491, 61840421, 48842348, 79791675, 89864953, 136100062, 34502067, 49828593, 29832851, 120318874, 206428075], [902148, 1045542, 1794492, 3152045, 5599619, 13386422, 15573730, 15573730, 9026724, 9026724, 9026724, 9320582, 6508984, 8298763, 5000914, 4422702, 2855808, 11828033, 8128278, 13709730, 3255005, 1806667], ![109576150771500, 1636310085680, 185785267500, 4976966070], 202610606502862735⟩

theorem priced : price.Valid plan Band.near := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have bounds : RatesAB price plan := by decide +kernel
    intro i
    refine ⟨(bounds i).1, (bounds i).2, ?_⟩
    fin_cases i
    · exact Pricing.height_from_critical Band.near _ 3 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 3 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 15 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 35 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 41 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 41 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 24 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 25 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 17 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 22 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 14 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 12 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 8 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 31 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 22 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 36 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 9 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact Pricing.height_from_critical Band.near _ 5 _
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Research6970.Height2308.SeedThreePrimary

end ZMerged_R6970Height2308SeedThreePrimary

section ZMerged_R6970Height2308Seed8Rescue
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0


namespace Research6970.Height2308.Seed8Rescue

open _root_.Research6969.PhysicalWindow
open _root_.Lower6960
open Research6970.Height2313.Lower6960.Prefix6969Rescue

private abbrev src552 := _root_.Research6970.Height2313.Physical.src552
private theorem rank552 : P3_7_1.BankOK src552.bank := _root_.Research6970.Height2313.Physical.rank552
private theorem cover552 : Cover (Triangular src552) 2377 2372 _root_.Research6970.Height2313.Physical.ends552 :=
  _root_.Research6970.Height2313.Physical.cover552

private abbrev src553 := _root_.Research6970.Height2313.Physical.src553
private theorem rank553 : P3_7_1.BankOK src553.bank := _root_.Research6970.Height2313.Physical.rank553
private theorem cover553 : Cover (Triangular src553) 2377 2372 _root_.Research6970.Height2313.Physical.ends553 :=
  _root_.Research6970.Height2313.Physical.cover553

private abbrev src554 := _root_.Research6970.Height2313.Physical.src554
private theorem rank554 : P3_7_1.BankOK src554.bank := _root_.Research6970.Height2313.Physical.rank554
private theorem cover554 : Cover (Triangular src554) 2377 2372 _root_.Research6970.Height2313.Physical.ends554 :=
  _root_.Research6970.Height2313.Physical.cover554

private abbrev src555 := _root_.Research6970.Height2313.Physical.src555
private theorem rank555 : P3_7_1.BankOK src555.bank := _root_.Research6970.Height2313.Physical.rank555
private theorem cover555 : Cover (Triangular src555) 2377 2372 _root_.Research6970.Height2313.Physical.ends555 :=
  _root_.Research6970.Height2313.Physical.cover555

private abbrev src557 := _root_.Research6970.Height2313.Physical.src557
private theorem rank557 : P3_7_1.BankOK src557.bank := _root_.Research6970.Height2313.Physical.rank557
private theorem cover557 : Cover (Triangular src557) 2377 2372 _root_.Research6970.Height2313.Physical.ends557 :=
  _root_.Research6970.Height2313.Physical.cover557

private abbrev src556 := _root_.Research6970.Height2313.Physical.src556
private theorem rank556 : P3_7_1.BankOK src556.bank := _root_.Research6970.Height2313.Physical.rank556
private theorem cover556 : Cover (Triangular src556) 2377 2372 _root_.Research6970.Height2313.Physical.ends556 :=
  _root_.Research6970.Height2313.Physical.cover556

private abbrev src558 := _root_.Research6970.Height2313.Physical.src558
private theorem rank558 : P3_7_1.BankOK src558.bank := _root_.Research6970.Height2313.Physical.rank558
private theorem cover558 : Cover (Triangular src558) 2377 2372 _root_.Research6970.Height2313.Physical.ends558 :=
  _root_.Research6970.Height2313.Physical.cover558

private abbrev src559 := _root_.Research6970.Height2313.Physical.src559
private theorem rank559 : P3_7_1.BankOK src559.bank := _root_.Research6970.Height2313.Physical.rank559
private theorem cover559 : Cover (Triangular src559) 2377 2372 _root_.Research6970.Height2313.Physical.ends559 :=
  _root_.Research6970.Height2313.Physical.cover559

private abbrev src560 := _root_.Research6970.Height2313.Physical.src560
private theorem rank560 : P3_7_1.BankOK src560.bank := _root_.Research6970.Height2313.Physical.rank560
private theorem cover560 : Cover (Triangular src560) 2377 2372 _root_.Research6970.Height2313.Physical.ends560 :=
  _root_.Research6970.Height2313.Physical.cover560

private abbrev src561 := _root_.Research6970.Height2313.Physical.src561
private theorem rank561 : P3_7_1.BankOK src561.bank := _root_.Research6970.Height2313.Physical.rank561
private theorem cover561 : Cover (Triangular src561) 2377 2372 _root_.Research6970.Height2313.Physical.ends561 :=
  _root_.Research6970.Height2313.Physical.cover561

private abbrev src562 := _root_.Research6970.Height2313.Physical.src562
private theorem rank562 : P3_7_1.BankOK src562.bank := _root_.Research6970.Height2313.Physical.rank562
private theorem cover562 : Cover (Triangular src562) 2377 2372 _root_.Research6970.Height2313.Physical.ends562 :=
  _root_.Research6970.Height2313.Physical.cover562

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,8⟩
  bank f := ![src552.bank, src553.bank, src554.bank, src555.bank, src557.bank, src556.bank, src558.bank, src559.bank, src560.bank, src561.bank, src562.bank] f
  reserve f := ![0, 1, 2, 4, 6, 6, 10, 10, 13, 16, 20] f
  reserve_zero := by decide +kernel
  reserve_small := by intro f; fin_cases f <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro f; fin_cases f <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308081
  seedFloor := 8

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; fin_cases f
    · exact rank552
    · exact rank553
    · exact rank554
    · exact rank555
    · exact rank557
    · exact rank556
    · exact rank558
    · exact rank559
    · exact rank560
    · exact rank561
    · exact rank562
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; unfold HelperSource.WidthGuard; fin_cases f <;> decide +kernel
  · intro f; fin_cases f
    · exact ⟨_, cover552⟩
    · exact ⟨_, cover553⟩
    · exact ⟨_, cover554⟩
    · exact ⟨_, cover555⟩
    · exact ⟨_, cover557⟩
    · exact ⟨_, cover556⟩
    · exact ⟨_, cover558⟩
    · exact ⟨_, cover559⟩
    · exact ⟨_, cover560⟩
    · exact ⟨_, cover561⟩
    · exact ⟨_, cover562⟩

def price : TransferPrice := ⟨8, ![1652307831720, 216764319864, 4668896543, 562249500], 25597682497907735⟩

theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Research6970.Height2308.Seed8Rescue

end ZMerged_R6970Height2308Seed8Rescue

section ZMerged_R6970Height2308Seed4Rescue
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0


namespace Research6970.Height2308.Seed4Rescue

open _root_.Research6969.PhysicalWindow
open _root_.Lower6960
open Research6970.Height2313.Lower6960.Prefix6969Rescue

private abbrev src596 := _root_.Research6970.Height2313.Physical.src596
private theorem rank596 : P3_7_1.BankOK src596.bank := _root_.Research6970.Height2313.Physical.rank596
private theorem cover596 : Cover (Triangular src596) 2377 2372 _root_.Research6970.Height2313.Physical.ends596 :=
  _root_.Research6970.Height2313.Physical.cover596

private abbrev src597 := _root_.Research6970.Height2313.Physical.src597
private theorem rank597 : P3_7_1.BankOK src597.bank := _root_.Research6970.Height2313.Physical.rank597
private theorem cover597 : Cover (Triangular src597) 2377 2372 _root_.Research6970.Height2313.Physical.ends597 :=
  _root_.Research6970.Height2313.Physical.cover597

private abbrev src598 := _root_.Research6970.Height2313.Physical.src598
private theorem rank598 : P3_7_1.BankOK src598.bank := _root_.Research6970.Height2313.Physical.rank598
private theorem cover598 : Cover (Triangular src598) 2377 2372 _root_.Research6970.Height2313.Physical.ends598 :=
  _root_.Research6970.Height2313.Physical.cover598

private abbrev src599 := _root_.Research6970.Height2313.Physical.src599
private theorem rank599 : P3_7_1.BankOK src599.bank := _root_.Research6970.Height2313.Physical.rank599
private theorem cover599 : Cover (Triangular src599) 2377 2372 _root_.Research6970.Height2313.Physical.ends599 :=
  _root_.Research6970.Height2313.Physical.cover599

private abbrev src601 := _root_.Research6970.Height2313.Physical.src601
private theorem rank601 : P3_7_1.BankOK src601.bank := _root_.Research6970.Height2313.Physical.rank601
private theorem cover601 : Cover (Triangular src601) 2377 2372 _root_.Research6970.Height2313.Physical.ends601 :=
  _root_.Research6970.Height2313.Physical.cover601

private abbrev src600 := _root_.Research6970.Height2313.Physical.src600
private theorem rank600 : P3_7_1.BankOK src600.bank := _root_.Research6970.Height2313.Physical.rank600
private theorem cover600 : Cover (Triangular src600) 2377 2372 _root_.Research6970.Height2313.Physical.ends600 :=
  _root_.Research6970.Height2313.Physical.cover600

private abbrev src602 := _root_.Research6970.Height2313.Physical.src602
private theorem rank602 : P3_7_1.BankOK src602.bank := _root_.Research6970.Height2313.Physical.rank602
private theorem cover602 : Cover (Triangular src602) 2377 2372 _root_.Research6970.Height2313.Physical.ends602 :=
  _root_.Research6970.Height2313.Physical.cover602

private abbrev src604 := _root_.Research6970.Height2313.Physical.src604
private theorem rank604 : P3_7_1.BankOK src604.bank := _root_.Research6970.Height2313.Physical.rank604
private theorem cover604 : Cover (Triangular src604) 2377 2372 _root_.Research6970.Height2313.Physical.ends604 :=
  _root_.Research6970.Height2313.Physical.cover604

private abbrev src605 := _root_.Research6970.Height2313.Physical.src605
private theorem rank605 : P3_7_1.BankOK src605.bank := _root_.Research6970.Height2313.Physical.rank605
private theorem cover605 : Cover (Triangular src605) 2377 2372 _root_.Research6970.Height2313.Physical.ends605 :=
  _root_.Research6970.Height2313.Physical.cover605

private abbrev src603 := _root_.Research6970.Height2313.Physical.src603
private theorem rank603 : P3_7_1.BankOK src603.bank := _root_.Research6970.Height2313.Physical.rank603
private theorem cover603 : Cover (Triangular src603) 2377 2372 _root_.Research6970.Height2313.Physical.ends603 :=
  _root_.Research6970.Height2313.Physical.cover603

private abbrev src606 := _root_.Research6970.Height2313.Physical.src606
private theorem rank606 : P3_7_1.BankOK src606.bank := _root_.Research6970.Height2313.Physical.rank606
private theorem cover606 : Cover (Triangular src606) 2377 2372 _root_.Research6970.Height2313.Physical.ends606 :=
  _root_.Research6970.Height2313.Physical.cover606

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,4⟩
  bank f := ![src596.bank, src597.bank, src598.bank, src599.bank, src601.bank, src600.bank, src602.bank, src604.bank, src605.bank, src603.bank, src606.bank] f
  reserve f := ![0, 1, 2, 4, 6, 6, 10, 13, 16, 13, 27] f
  reserve_zero := by decide +kernel
  reserve_small := by intro f; fin_cases f <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro f; fin_cases f <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308216
  seedFloor := 4

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; fin_cases f
    · exact rank596
    · exact rank597
    · exact rank598
    · exact rank599
    · exact rank601
    · exact rank600
    · exact rank602
    · exact rank604
    · exact rank605
    · exact rank603
    · exact rank606
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; unfold HelperSource.WidthGuard; fin_cases f <;> decide +kernel
  · intro f; fin_cases f
    · exact ⟨_, cover596⟩
    · exact ⟨_, cover597⟩
    · exact ⟨_, cover598⟩
    · exact ⟨_, cover599⟩
    · exact ⟨_, cover601⟩
    · exact ⟨_, cover600⟩
    · exact ⟨_, cover602⟩
    · exact ⟨_, cover604⟩
    · exact ⟨_, cover605⟩
    · exact ⟨_, cover603⟩
    · exact ⟨_, cover606⟩

def price : TransferPrice := ⟨4, ![907900461625, 236474205175, 5647548337, 651742500], 34089677545543586⟩

theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Research6970.Height2308.Seed4Rescue

end ZMerged_R6970Height2308Seed4Rescue

section ZMerged_R6970Height2308Seed7Rescue
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0


namespace Research6970.Height2308.Seed7Rescue

open _root_.Research6969.PhysicalWindow
open _root_.Lower6960
open Research6970.Height2313.Lower6960.Prefix6969Rescue

private abbrev src563 := _root_.Research6970.Height2313.Physical.src563
private theorem rank563 : P3_7_1.BankOK src563.bank := _root_.Research6970.Height2313.Physical.rank563
private theorem cover563 : Cover (Triangular src563) 2377 2372 _root_.Research6970.Height2313.Physical.ends563 :=
  _root_.Research6970.Height2313.Physical.cover563

private abbrev src564 := _root_.Research6970.Height2313.Physical.src564
private theorem rank564 : P3_7_1.BankOK src564.bank := _root_.Research6970.Height2313.Physical.rank564
private theorem cover564 : Cover (Triangular src564) 2377 2372 _root_.Research6970.Height2313.Physical.ends564 :=
  _root_.Research6970.Height2313.Physical.cover564

private abbrev src565 := _root_.Research6970.Height2313.Physical.src565
private theorem rank565 : P3_7_1.BankOK src565.bank := _root_.Research6970.Height2313.Physical.rank565
private theorem cover565 : Cover (Triangular src565) 2377 2372 _root_.Research6970.Height2313.Physical.ends565 :=
  _root_.Research6970.Height2313.Physical.cover565

private abbrev src566 := _root_.Research6970.Height2313.Physical.src566
private theorem rank566 : P3_7_1.BankOK src566.bank := _root_.Research6970.Height2313.Physical.rank566
private theorem cover566 : Cover (Triangular src566) 2377 2372 _root_.Research6970.Height2313.Physical.ends566 :=
  _root_.Research6970.Height2313.Physical.cover566

private abbrev src568 := _root_.Research6970.Height2313.Physical.src568
private theorem rank568 : P3_7_1.BankOK src568.bank := _root_.Research6970.Height2313.Physical.rank568
private theorem cover568 : Cover (Triangular src568) 2377 2372 _root_.Research6970.Height2313.Physical.ends568 :=
  _root_.Research6970.Height2313.Physical.cover568

private abbrev src567 := _root_.Research6970.Height2313.Physical.src567
private theorem rank567 : P3_7_1.BankOK src567.bank := _root_.Research6970.Height2313.Physical.rank567
private theorem cover567 : Cover (Triangular src567) 2377 2372 _root_.Research6970.Height2313.Physical.ends567 :=
  _root_.Research6970.Height2313.Physical.cover567

private abbrev src569 := _root_.Research6970.Height2313.Physical.src569
private theorem rank569 : P3_7_1.BankOK src569.bank := _root_.Research6970.Height2313.Physical.rank569
private theorem cover569 : Cover (Triangular src569) 2377 2372 _root_.Research6970.Height2313.Physical.ends569 :=
  _root_.Research6970.Height2313.Physical.cover569

private abbrev src570 := _root_.Research6970.Height2313.Physical.src570
private theorem rank570 : P3_7_1.BankOK src570.bank := _root_.Research6970.Height2313.Physical.rank570
private theorem cover570 : Cover (Triangular src570) 2377 2372 _root_.Research6970.Height2313.Physical.ends570 :=
  _root_.Research6970.Height2313.Physical.cover570

private abbrev src571 := _root_.Research6970.Height2313.Physical.src571
private theorem rank571 : P3_7_1.BankOK src571.bank := _root_.Research6970.Height2313.Physical.rank571
private theorem cover571 : Cover (Triangular src571) 2377 2372 _root_.Research6970.Height2313.Physical.ends571 :=
  _root_.Research6970.Height2313.Physical.cover571

private abbrev src572 := _root_.Research6970.Height2313.Physical.src572
private theorem rank572 : P3_7_1.BankOK src572.bank := _root_.Research6970.Height2313.Physical.rank572
private theorem cover572 : Cover (Triangular src572) 2377 2372 _root_.Research6970.Height2313.Physical.ends572 :=
  _root_.Research6970.Height2313.Physical.cover572

private abbrev src573 := _root_.Research6970.Height2313.Physical.src573
private theorem rank573 : P3_7_1.BankOK src573.bank := _root_.Research6970.Height2313.Physical.rank573
private theorem cover573 : Cover (Triangular src573) 2377 2372 _root_.Research6970.Height2313.Physical.ends573 :=
  _root_.Research6970.Height2313.Physical.cover573

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,7⟩
  bank f := ![src563.bank, src564.bank, src565.bank, src566.bank, src568.bank, src567.bank, src569.bank, src570.bank, src571.bank, src572.bank, src573.bank] f
  reserve f := ![0, 1, 2, 3, 4, 4, 8, 10, 13, 20, 32] f
  reserve_zero := by decide +kernel
  reserve_small := by intro f; fin_cases f <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro f; fin_cases f <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308123
  seedFloor := 7

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; fin_cases f
    · exact rank563
    · exact rank564
    · exact rank565
    · exact rank566
    · exact rank568
    · exact rank567
    · exact rank569
    · exact rank570
    · exact rank571
    · exact rank572
    · exact rank573
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; unfold HelperSource.WidthGuard; fin_cases f <;> decide +kernel
  · intro f; fin_cases f
    · exact ⟨_, cover563⟩
    · exact ⟨_, cover564⟩
    · exact ⟨_, cover565⟩
    · exact ⟨_, cover566⟩
    · exact ⟨_, cover568⟩
    · exact ⟨_, cover567⟩
    · exact ⟨_, cover569⟩
    · exact ⟨_, cover570⟩
    · exact ⟨_, cover571⟩
    · exact ⟨_, cover572⟩
    · exact ⟨_, cover573⟩

def price : TransferPrice := ⟨7, ![1522334094943, 236608267119, 5259373943, 751352100], 30773443491299051⟩

theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Research6970.Height2308.Seed7Rescue

end ZMerged_R6970Height2308Seed7Rescue

section ZMerged_R6970Height2308SeedThreeRescue
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0


namespace Research6970.Height2308.SeedThreeRescue

open _root_.Research6969.PhysicalWindow
open _root_.Lower6960
open Research6970.Height2313.Lower6960.Prefix6969Rescue

private abbrev src607 := _root_.Research6970.Height2313.Physical.src607
private theorem rank607 : P3_7_1.BankOK src607.bank := _root_.Research6970.Height2313.Physical.rank607
private theorem cover607 : Cover (Triangular src607) 2377 2372 _root_.Research6970.Height2313.Physical.ends607 :=
  _root_.Research6970.Height2313.Physical.cover607

private abbrev src608 := _root_.Research6970.Height2313.Physical.src608
private theorem rank608 : P3_7_1.BankOK src608.bank := _root_.Research6970.Height2313.Physical.rank608
private theorem cover608 : Cover (Triangular src608) 2377 2372 _root_.Research6970.Height2313.Physical.ends608 :=
  _root_.Research6970.Height2313.Physical.cover608

private abbrev src609 := _root_.Research6970.Height2313.Physical.src609
private theorem rank609 : P3_7_1.BankOK src609.bank := _root_.Research6970.Height2313.Physical.rank609
private theorem cover609 : Cover (Triangular src609) 2377 2372 _root_.Research6970.Height2313.Physical.ends609 :=
  _root_.Research6970.Height2313.Physical.cover609

private abbrev src610 := _root_.Research6970.Height2313.Physical.src610
private theorem rank610 : P3_7_1.BankOK src610.bank := _root_.Research6970.Height2313.Physical.rank610
private theorem cover610 : Cover (Triangular src610) 2377 2372 _root_.Research6970.Height2313.Physical.ends610 :=
  _root_.Research6970.Height2313.Physical.cover610

private abbrev src612 := _root_.Research6970.Height2313.Physical.src612
private theorem rank612 : P3_7_1.BankOK src612.bank := _root_.Research6970.Height2313.Physical.rank612
private theorem cover612 : Cover (Triangular src612) 2377 2372 _root_.Research6970.Height2313.Physical.ends612 :=
  _root_.Research6970.Height2313.Physical.cover612

private abbrev src611 := _root_.Research6970.Height2313.Physical.src611
private theorem rank611 : P3_7_1.BankOK src611.bank := _root_.Research6970.Height2313.Physical.rank611
private theorem cover611 : Cover (Triangular src611) 2377 2372 _root_.Research6970.Height2313.Physical.ends611 :=
  _root_.Research6970.Height2313.Physical.cover611

private abbrev src613 := _root_.Research6970.Height2313.Physical.src613
private theorem rank613 : P3_7_1.BankOK src613.bank := _root_.Research6970.Height2313.Physical.rank613
private theorem cover613 : Cover (Triangular src613) 2377 2372 _root_.Research6970.Height2313.Physical.ends613 :=
  _root_.Research6970.Height2313.Physical.cover613

private abbrev src614 := _root_.Research6970.Height2313.Physical.src614
private theorem rank614 : P3_7_1.BankOK src614.bank := _root_.Research6970.Height2313.Physical.rank614
private theorem cover614 : Cover (Triangular src614) 2377 2372 _root_.Research6970.Height2313.Physical.ends614 :=
  _root_.Research6970.Height2313.Physical.cover614

private abbrev src615 := _root_.Research6970.Height2313.Physical.src615
private theorem rank615 : P3_7_1.BankOK src615.bank := _root_.Research6970.Height2313.Physical.rank615
private theorem cover615 : Cover (Triangular src615) 2377 2372 _root_.Research6970.Height2313.Physical.ends615 :=
  _root_.Research6970.Height2313.Physical.cover615

private abbrev src616 := _root_.Research6970.Height2313.Physical.src616
private theorem rank616 : P3_7_1.BankOK src616.bank := _root_.Research6970.Height2313.Physical.rank616
private theorem cover616 : Cover (Triangular src616) 2377 2372 _root_.Research6970.Height2313.Physical.ends616 :=
  _root_.Research6970.Height2313.Physical.cover616

private abbrev src617 := _root_.Research6970.Height2313.Physical.src617
private theorem rank617 : P3_7_1.BankOK src617.bank := _root_.Research6970.Height2313.Physical.rank617
private theorem cover617 : Cover (Triangular src617) 2377 2372 _root_.Research6970.Height2313.Physical.ends617 :=
  _root_.Research6970.Height2313.Physical.cover617

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,3⟩
  bank f := ![src607.bank, src608.bank, src609.bank, src610.bank, src612.bank, src611.bank, src613.bank, src614.bank, src615.bank, src616.bank, src617.bank] f
  reserve f := ![0, 1, 2, 4, 6, 6, 10, 10, 13, 16, 27] f
  reserve_zero := by decide +kernel
  reserve_small := by intro f; fin_cases f <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro f; fin_cases f <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308236
  seedFloor := 3

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; fin_cases f
    · exact rank607
    · exact rank608
    · exact rank609
    · exact rank610
    · exact rank612
    · exact rank611
    · exact rank613
    · exact rank614
    · exact rank615
    · exact rank616
    · exact rank617
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; unfold HelperSource.WidthGuard; fin_cases f <;> decide +kernel
  · intro f; fin_cases f
    · exact ⟨_, cover607⟩
    · exact ⟨_, cover608⟩
    · exact ⟨_, cover609⟩
    · exact ⟨_, cover610⟩
    · exact ⟨_, cover612⟩
    · exact ⟨_, cover611⟩
    · exact ⟨_, cover613⟩
    · exact ⟨_, cover614⟩
    · exact ⟨_, cover615⟩
    · exact ⟨_, cover616⟩
    · exact ⟨_, cover617⟩

def price : TransferPrice := ⟨3, ![714709871655, 245361687083, 5904050040, 651353400], 36436328514145476⟩

theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Research6970.Height2308.SeedThreeRescue

end ZMerged_R6970Height2308SeedThreeRescue

section ZMerged_R6970Height2308Seed9Rescue
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0


namespace Research6970.Height2308.Seed9Rescue

open _root_.Research6969.PhysicalWindow
open _root_.Lower6960
open Research6970.Height2313.Lower6960.Prefix6969Rescue

private abbrev src541 := _root_.Research6970.Height2313.Physical.src541
private theorem rank541 : P3_7_1.BankOK src541.bank := _root_.Research6970.Height2313.Physical.rank541
private theorem cover541 : Cover (Triangular src541) 2377 2372 _root_.Research6970.Height2313.Physical.ends541 :=
  _root_.Research6970.Height2313.Physical.cover541

private abbrev src542 := _root_.Research6970.Height2313.Physical.src542
private theorem rank542 : P3_7_1.BankOK src542.bank := _root_.Research6970.Height2313.Physical.rank542
private theorem cover542 : Cover (Triangular src542) 2377 2372 _root_.Research6970.Height2313.Physical.ends542 :=
  _root_.Research6970.Height2313.Physical.cover542

private abbrev src543 := _root_.Research6970.Height2313.Physical.src543
private theorem rank543 : P3_7_1.BankOK src543.bank := _root_.Research6970.Height2313.Physical.rank543
private theorem cover543 : Cover (Triangular src543) 2377 2372 _root_.Research6970.Height2313.Physical.ends543 :=
  _root_.Research6970.Height2313.Physical.cover543

private abbrev src544 := _root_.Research6970.Height2313.Physical.src544
private theorem rank544 : P3_7_1.BankOK src544.bank := _root_.Research6970.Height2313.Physical.rank544
private theorem cover544 : Cover (Triangular src544) 2377 2372 _root_.Research6970.Height2313.Physical.ends544 :=
  _root_.Research6970.Height2313.Physical.cover544

private abbrev src546 := _root_.Research6970.Height2313.Physical.src546
private theorem rank546 : P3_7_1.BankOK src546.bank := _root_.Research6970.Height2313.Physical.rank546
private theorem cover546 : Cover (Triangular src546) 2377 2372 _root_.Research6970.Height2313.Physical.ends546 :=
  _root_.Research6970.Height2313.Physical.cover546

private abbrev src545 := _root_.Research6970.Height2313.Physical.src545
private theorem rank545 : P3_7_1.BankOK src545.bank := _root_.Research6970.Height2313.Physical.rank545
private theorem cover545 : Cover (Triangular src545) 2377 2372 _root_.Research6970.Height2313.Physical.ends545 :=
  _root_.Research6970.Height2313.Physical.cover545

private abbrev src547 := _root_.Research6970.Height2313.Physical.src547
private theorem rank547 : P3_7_1.BankOK src547.bank := _root_.Research6970.Height2313.Physical.rank547
private theorem cover547 : Cover (Triangular src547) 2377 2372 _root_.Research6970.Height2313.Physical.ends547 :=
  _root_.Research6970.Height2313.Physical.cover547

private abbrev src548 := _root_.Research6970.Height2313.Physical.src548
private theorem rank548 : P3_7_1.BankOK src548.bank := _root_.Research6970.Height2313.Physical.rank548
private theorem cover548 : Cover (Triangular src548) 2377 2372 _root_.Research6970.Height2313.Physical.ends548 :=
  _root_.Research6970.Height2313.Physical.cover548

private abbrev src549 := _root_.Research6970.Height2313.Physical.src549
private theorem rank549 : P3_7_1.BankOK src549.bank := _root_.Research6970.Height2313.Physical.rank549
private theorem cover549 : Cover (Triangular src549) 2377 2372 _root_.Research6970.Height2313.Physical.ends549 :=
  _root_.Research6970.Height2313.Physical.cover549

private abbrev src551 := _root_.Research6970.Height2313.Physical.src551
private theorem rank551 : P3_7_1.BankOK src551.bank := _root_.Research6970.Height2313.Physical.rank551
private theorem cover551 : Cover (Triangular src551) 2377 2372 _root_.Research6970.Height2313.Physical.ends551 :=
  _root_.Research6970.Height2313.Physical.cover551

private abbrev src550 := _root_.Research6970.Height2313.Physical.src550
private theorem rank550 : P3_7_1.BankOK src550.bank := _root_.Research6970.Height2313.Physical.rank550
private theorem cover550 : Cover (Triangular src550) 2377 2372 _root_.Research6970.Height2313.Physical.ends550 :=
  _root_.Research6970.Height2313.Physical.cover550

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,9⟩
  bank f := ![src541.bank, src542.bank, src543.bank, src544.bank, src546.bank, src545.bank, src547.bank, src548.bank, src549.bank, src551.bank, src550.bank] f
  reserve f := ![0, 1, 2, 3, 4, 4, 8, 10, 13, 27, 16] f
  reserve_zero := by decide +kernel
  reserve_small := by intro f; fin_cases f <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro f; fin_cases f <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308033
  seedFloor := 9

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; fin_cases f
    · exact rank541
    · exact rank542
    · exact rank543
    · exact rank544
    · exact rank546
    · exact rank545
    · exact rank547
    · exact rank548
    · exact rank549
    · exact rank551
    · exact rank550
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; unfold HelperSource.WidthGuard; fin_cases f <;> decide +kernel
  · intro f; fin_cases f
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

def price : TransferPrice := ⟨9, ![1858846177980, 218042101276, 5802547223, 644738700], 26599708066718910⟩

theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Research6970.Height2308.Seed9Rescue

end ZMerged_R6970Height2308Seed9Rescue

section ZMerged_R6970Height2308SeedTwoRescue
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0


namespace Research6970.Height2308.SeedTwoRescue

open _root_.Research6969.PhysicalWindow
open _root_.Lower6960
open Research6970.Height2313.Lower6960.Prefix6969Rescue

private abbrev src618 := _root_.Research6970.Height2313.Physical.src618
private theorem rank618 : P3_7_1.BankOK src618.bank := _root_.Research6970.Height2313.Physical.rank618
private theorem cover618 : Cover (Triangular src618) 2377 2372 _root_.Research6970.Height2313.Physical.ends618 :=
  _root_.Research6970.Height2313.Physical.cover618

private abbrev src619 := _root_.Research6970.Height2313.Physical.src619
private theorem rank619 : P3_7_1.BankOK src619.bank := _root_.Research6970.Height2313.Physical.rank619
private theorem cover619 : Cover (Triangular src619) 2377 2372 _root_.Research6970.Height2313.Physical.ends619 :=
  _root_.Research6970.Height2313.Physical.cover619

private abbrev src620 := _root_.Research6970.Height2313.Physical.src620
private theorem rank620 : P3_7_1.BankOK src620.bank := _root_.Research6970.Height2313.Physical.rank620
private theorem cover620 : Cover (Triangular src620) 2377 2372 _root_.Research6970.Height2313.Physical.ends620 :=
  _root_.Research6970.Height2313.Physical.cover620

private abbrev src621 := _root_.Research6970.Height2313.Physical.src621
private theorem rank621 : P3_7_1.BankOK src621.bank := _root_.Research6970.Height2313.Physical.rank621
private theorem cover621 : Cover (Triangular src621) 2377 2372 _root_.Research6970.Height2313.Physical.ends621 :=
  _root_.Research6970.Height2313.Physical.cover621

private abbrev src623 := _root_.Research6970.Height2313.Physical.src623
private theorem rank623 : P3_7_1.BankOK src623.bank := _root_.Research6970.Height2313.Physical.rank623
private theorem cover623 : Cover (Triangular src623) 2377 2372 _root_.Research6970.Height2313.Physical.ends623 :=
  _root_.Research6970.Height2313.Physical.cover623

private abbrev src622 := _root_.Research6970.Height2313.Physical.src622
private theorem rank622 : P3_7_1.BankOK src622.bank := _root_.Research6970.Height2313.Physical.rank622
private theorem cover622 : Cover (Triangular src622) 2377 2372 _root_.Research6970.Height2313.Physical.ends622 :=
  _root_.Research6970.Height2313.Physical.cover622

private abbrev src624 := _root_.Research6970.Height2313.Physical.src624
private theorem rank624 : P3_7_1.BankOK src624.bank := _root_.Research6970.Height2313.Physical.rank624
private theorem cover624 : Cover (Triangular src624) 2377 2372 _root_.Research6970.Height2313.Physical.ends624 :=
  _root_.Research6970.Height2313.Physical.cover624

private abbrev src625 := _root_.Research6970.Height2313.Physical.src625
private theorem rank625 : P3_7_1.BankOK src625.bank := _root_.Research6970.Height2313.Physical.rank625
private theorem cover625 : Cover (Triangular src625) 2377 2372 _root_.Research6970.Height2313.Physical.ends625 :=
  _root_.Research6970.Height2313.Physical.cover625

private abbrev src626 := _root_.Research6970.Height2313.Physical.src626
private theorem rank626 : P3_7_1.BankOK src626.bank := _root_.Research6970.Height2313.Physical.rank626
private theorem cover626 : Cover (Triangular src626) 2377 2372 _root_.Research6970.Height2313.Physical.ends626 :=
  _root_.Research6970.Height2313.Physical.cover626

private abbrev src627 := _root_.Research6970.Height2313.Physical.src627
private theorem rank627 : P3_7_1.BankOK src627.bank := _root_.Research6970.Height2313.Physical.rank627
private theorem cover627 : Cover (Triangular src627) 2377 2372 _root_.Research6970.Height2313.Physical.ends627 :=
  _root_.Research6970.Height2313.Physical.cover627

private abbrev src628 := _root_.Research6970.Height2313.Physical.src628
private theorem rank628 : P3_7_1.BankOK src628.bank := _root_.Research6970.Height2313.Physical.rank628
private theorem cover628 : Cover (Triangular src628) 2377 2372 _root_.Research6970.Height2313.Physical.ends628 :=
  _root_.Research6970.Height2313.Physical.cover628

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,2⟩
  bank f := ![src618.bank, src619.bank, src620.bank, src621.bank, src623.bank, src622.bank, src624.bank, src625.bank, src626.bank, src627.bank, src628.bank] f
  reserve f := ![0, 1, 2, 4, 6, 6, 10, 10, 13, 16, 27] f
  reserve_zero := by decide +kernel
  reserve_small := by intro f; fin_cases f <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro f; fin_cases f <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308250
  seedFloor := 2

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; fin_cases f
    · exact rank618
    · exact rank619
    · exact rank620
    · exact rank621
    · exact rank623
    · exact rank622
    · exact rank624
    · exact rank625
    · exact rank626
    · exact rank627
    · exact rank628
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; unfold HelperSource.WidthGuard; fin_cases f <;> decide +kernel
  · intro f; fin_cases f
    · exact ⟨_, cover618⟩
    · exact ⟨_, cover619⟩
    · exact ⟨_, cover620⟩
    · exact ⟨_, cover621⟩
    · exact ⟨_, cover623⟩
    · exact ⟨_, cover622⟩
    · exact ⟨_, cover624⟩
    · exact ⟨_, cover625⟩
    · exact ⟨_, cover626⟩
    · exact ⟨_, cover627⟩
    · exact ⟨_, cover628⟩

def price : TransferPrice := ⟨2, ![499017450260, 254259668590, 6161563435, 651353400], 38904020440980609⟩

theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Research6970.Height2308.SeedTwoRescue

end ZMerged_R6970Height2308SeedTwoRescue

section ZMerged_R6970Height2308Seed5Rescue
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0


namespace Research6970.Height2308.Seed5Rescue

open _root_.Research6969.PhysicalWindow
open _root_.Lower6960
open Research6970.Height2313.Lower6960.Prefix6969Rescue

private abbrev src585 := _root_.Research6970.Height2313.Physical.src585
private theorem rank585 : P3_7_1.BankOK src585.bank := _root_.Research6970.Height2313.Physical.rank585
private theorem cover585 : Cover (Triangular src585) 2377 2372 _root_.Research6970.Height2313.Physical.ends585 :=
  _root_.Research6970.Height2313.Physical.cover585

private abbrev src586 := _root_.Research6970.Height2313.Physical.src586
private theorem rank586 : P3_7_1.BankOK src586.bank := _root_.Research6970.Height2313.Physical.rank586
private theorem cover586 : Cover (Triangular src586) 2377 2372 _root_.Research6970.Height2313.Physical.ends586 :=
  _root_.Research6970.Height2313.Physical.cover586

private abbrev src587 := _root_.Research6970.Height2313.Physical.src587
private theorem rank587 : P3_7_1.BankOK src587.bank := _root_.Research6970.Height2313.Physical.rank587
private theorem cover587 : Cover (Triangular src587) 2377 2372 _root_.Research6970.Height2313.Physical.ends587 :=
  _root_.Research6970.Height2313.Physical.cover587

private abbrev src588 := _root_.Research6970.Height2313.Physical.src588
private theorem rank588 : P3_7_1.BankOK src588.bank := _root_.Research6970.Height2313.Physical.rank588
private theorem cover588 : Cover (Triangular src588) 2377 2372 _root_.Research6970.Height2313.Physical.ends588 :=
  _root_.Research6970.Height2313.Physical.cover588

private abbrev src589 := _root_.Research6970.Height2313.Physical.src589
private theorem rank589 : P3_7_1.BankOK src589.bank := _root_.Research6970.Height2313.Physical.rank589
private theorem cover589 : Cover (Triangular src589) 2377 2372 _root_.Research6970.Height2313.Physical.ends589 :=
  _root_.Research6970.Height2313.Physical.cover589

private abbrev src590 := _root_.Research6970.Height2313.Physical.src590
private theorem rank590 : P3_7_1.BankOK src590.bank := _root_.Research6970.Height2313.Physical.rank590
private theorem cover590 : Cover (Triangular src590) 2377 2372 _root_.Research6970.Height2313.Physical.ends590 :=
  _root_.Research6970.Height2313.Physical.cover590

private abbrev src591 := _root_.Research6970.Height2313.Physical.src591
private theorem rank591 : P3_7_1.BankOK src591.bank := _root_.Research6970.Height2313.Physical.rank591
private theorem cover591 : Cover (Triangular src591) 2377 2372 _root_.Research6970.Height2313.Physical.ends591 :=
  _root_.Research6970.Height2313.Physical.cover591

private abbrev src592 := _root_.Research6970.Height2313.Physical.src592
private theorem rank592 : P3_7_1.BankOK src592.bank := _root_.Research6970.Height2313.Physical.rank592
private theorem cover592 : Cover (Triangular src592) 2377 2372 _root_.Research6970.Height2313.Physical.ends592 :=
  _root_.Research6970.Height2313.Physical.cover592

private abbrev src593 := _root_.Research6970.Height2313.Physical.src593
private theorem rank593 : P3_7_1.BankOK src593.bank := _root_.Research6970.Height2313.Physical.rank593
private theorem cover593 : Cover (Triangular src593) 2377 2372 _root_.Research6970.Height2313.Physical.ends593 :=
  _root_.Research6970.Height2313.Physical.cover593

private abbrev src594 := _root_.Research6970.Height2313.Physical.src594
private theorem rank594 : P3_7_1.BankOK src594.bank := _root_.Research6970.Height2313.Physical.rank594
private theorem cover594 : Cover (Triangular src594) 2377 2372 _root_.Research6970.Height2313.Physical.ends594 :=
  _root_.Research6970.Height2313.Physical.cover594

private abbrev src595 := _root_.Research6970.Height2313.Physical.src595
private theorem rank595 : P3_7_1.BankOK src595.bank := _root_.Research6970.Height2313.Physical.rank595
private theorem cover595 : Cover (Triangular src595) 2377 2372 _root_.Research6970.Height2313.Physical.ends595 :=
  _root_.Research6970.Height2313.Physical.cover595

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,5⟩
  bank f := ![src585.bank, src586.bank, src587.bank, src588.bank, src589.bank, src590.bank, src591.bank, src592.bank, src593.bank, src594.bank, src595.bank] f
  reserve f := ![0, 1, 2, 3, 4, 6, 8, 10, 13, 20, 32] f
  reserve_zero := by decide +kernel
  reserve_small := by intro f; fin_cases f <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro f; fin_cases f <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308191
  seedFloor := 5

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; fin_cases f
    · exact rank585
    · exact rank586
    · exact rank587
    · exact rank588
    · exact rank589
    · exact rank590
    · exact rank591
    · exact rank592
    · exact rank593
    · exact rank594
    · exact rank595
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; unfold HelperSource.WidthGuard; fin_cases f <;> decide +kernel
  · intro f; fin_cases f
    · exact ⟨_, cover585⟩
    · exact ⟨_, cover586⟩
    · exact ⟨_, cover587⟩
    · exact ⟨_, cover588⟩
    · exact ⟨_, cover589⟩
    · exact ⟨_, cover590⟩
    · exact ⟨_, cover591⟩
    · exact ⟨_, cover592⟩
    · exact ⟨_, cover593⟩
    · exact ⟨_, cover594⟩
    · exact ⟨_, cover595⟩

def price : TransferPrice := ⟨5, ![1208361302288, 255457930912, 3785880728, 757188600], 32529402178231563⟩

theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Research6970.Height2308.Seed5Rescue

end ZMerged_R6970Height2308Seed5Rescue

section ZMerged_R6970Height2308Seed10Rescue
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0


namespace Research6970.Height2308.Seed10Rescue

open _root_.Research6969.PhysicalWindow
open _root_.Lower6960
open Research6970.Height2313.Lower6960.Prefix6969Rescue

private abbrev src530 := _root_.Research6970.Height2313.Physical.src530
private theorem rank530 : P3_7_1.BankOK src530.bank := _root_.Research6970.Height2313.Physical.rank530
private theorem cover530 : Cover (Triangular src530) 2377 2372 _root_.Research6970.Height2313.Physical.ends530 :=
  _root_.Research6970.Height2313.Physical.cover530

private abbrev src531 := _root_.Research6970.Height2313.Physical.src531
private theorem rank531 : P3_7_1.BankOK src531.bank := _root_.Research6970.Height2313.Physical.rank531
private theorem cover531 : Cover (Triangular src531) 2377 2372 _root_.Research6970.Height2313.Physical.ends531 :=
  _root_.Research6970.Height2313.Physical.cover531

private abbrev src532 := _root_.Research6970.Height2313.Physical.src532
private theorem rank532 : P3_7_1.BankOK src532.bank := _root_.Research6970.Height2313.Physical.rank532
private theorem cover532 : Cover (Triangular src532) 2377 2372 _root_.Research6970.Height2313.Physical.ends532 :=
  _root_.Research6970.Height2313.Physical.cover532

private abbrev src533 := _root_.Research6970.Height2313.Physical.src533
private theorem rank533 : P3_7_1.BankOK src533.bank := _root_.Research6970.Height2313.Physical.rank533
private theorem cover533 : Cover (Triangular src533) 2377 2372 _root_.Research6970.Height2313.Physical.ends533 :=
  _root_.Research6970.Height2313.Physical.cover533

private abbrev src535 := _root_.Research6970.Height2313.Physical.src535
private theorem rank535 : P3_7_1.BankOK src535.bank := _root_.Research6970.Height2313.Physical.rank535
private theorem cover535 : Cover (Triangular src535) 2377 2372 _root_.Research6970.Height2313.Physical.ends535 :=
  _root_.Research6970.Height2313.Physical.cover535

private abbrev src534 := _root_.Research6970.Height2313.Physical.src534
private theorem rank534 : P3_7_1.BankOK src534.bank := _root_.Research6970.Height2313.Physical.rank534
private theorem cover534 : Cover (Triangular src534) 2377 2372 _root_.Research6970.Height2313.Physical.ends534 :=
  _root_.Research6970.Height2313.Physical.cover534

private abbrev src536 := _root_.Research6970.Height2313.Physical.src536
private theorem rank536 : P3_7_1.BankOK src536.bank := _root_.Research6970.Height2313.Physical.rank536
private theorem cover536 : Cover (Triangular src536) 2377 2372 _root_.Research6970.Height2313.Physical.ends536 :=
  _root_.Research6970.Height2313.Physical.cover536

private abbrev src538 := _root_.Research6970.Height2313.Physical.src538
private theorem rank538 : P3_7_1.BankOK src538.bank := _root_.Research6970.Height2313.Physical.rank538
private theorem cover538 : Cover (Triangular src538) 2377 2372 _root_.Research6970.Height2313.Physical.ends538 :=
  _root_.Research6970.Height2313.Physical.cover538

private abbrev src539 := _root_.Research6970.Height2313.Physical.src539
private theorem rank539 : P3_7_1.BankOK src539.bank := _root_.Research6970.Height2313.Physical.rank539
private theorem cover539 : Cover (Triangular src539) 2377 2372 _root_.Research6970.Height2313.Physical.ends539 :=
  _root_.Research6970.Height2313.Physical.cover539

private abbrev src537 := _root_.Research6970.Height2313.Physical.src537
private theorem rank537 : P3_7_1.BankOK src537.bank := _root_.Research6970.Height2313.Physical.rank537
private theorem cover537 : Cover (Triangular src537) 2377 2372 _root_.Research6970.Height2313.Physical.ends537 :=
  _root_.Research6970.Height2313.Physical.cover537

private abbrev src540 := _root_.Research6970.Height2313.Physical.src540
private theorem rank540 : P3_7_1.BankOK src540.bank := _root_.Research6970.Height2313.Physical.rank540
private theorem cover540 : Cover (Triangular src540) 2377 2372 _root_.Research6970.Height2313.Physical.ends540 :=
  _root_.Research6970.Height2313.Physical.cover540

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,10⟩
  bank f := ![src530.bank, src531.bank, src532.bank, src533.bank, src535.bank, src534.bank, src536.bank, src538.bank, src539.bank, src537.bank, src540.bank] f
  reserve f := ![0, 1, 2, 4, 6, 6, 10, 13, 16, 13, 20] f
  reserve_zero := by decide +kernel
  reserve_small := by intro f; fin_cases f <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro f; fin_cases f <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307979
  seedFloor := 10

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; fin_cases f
    · exact rank530
    · exact rank531
    · exact rank532
    · exact rank533
    · exact rank535
    · exact rank534
    · exact rank536
    · exact rank538
    · exact rank539
    · exact rank537
    · exact rank540
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; unfold HelperSource.WidthGuard; fin_cases f <;> decide +kernel
  · intro f; fin_cases f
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

def price : TransferPrice := ⟨10, ![2065383993420, 219319879404, 5622395295, 562249500], 22092298417057830⟩

theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Research6970.Height2308.Seed10Rescue

end ZMerged_R6970Height2308Seed10Rescue

section ZMerged_R6970Height2308PrimaryExactSeed03
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Research6970.Height2308.ExactPrimary.Seed03

open Research6970.ExactRank
open Research6970.Height2313.Lower6960.Prefix6969Main
open Research6970.Height2308.SeedThreePrimary (plan price)

private def prepared : Frame :=
  ⟨34982592512/179701,128696/46253,176796,824580,
    [(176796,238076495280),
    (155900,0),
    (676012/9,0),
    (363059/8,0),
    (208397/9,0),
    (524933/50,0),
    (1265286/169,0),
    (1265286/169,0),
    (1218892/169,0),
    (1218892/169,0),
    (1218892/169,0),
    (1218892/169,0),
    (1218892/169,60948882534),
    (15437573/2738,28038899340),
    (15437573/2738,161043978888),
    (15437573/2738,91072372122),
    (6955971/1369,553594163740),
    (6955971/1369,0),
    (6955971/1369,0),
    (6955971/1369,0),
    (6955971/1369,0),
    (6678610/1369,504149983336)],
    [(824580,64786742280),
    (705712,0),
    (630208,0),
    (3290432/9,0),
    (1900241/8,0),
    (4749116/49,0),
    (436734/5,0),
    (436734/5,0),
    (1943136/25,0),
    (1943136/25,0),
    (1943136/25,0),
    (1943136/25,0),
    (15924776/225,0),
    (8596113/169,0),
    (8596113/169,3036181470),
    (8596113/169,23839328310),
    (124910004/2809,93433832260),
    (124910004/2809,0),
    (124910004/2809,0),
    (124910004/2809,0),
    (124910004/2809,0),
    (135928269/3200,689183180)]⟩

private def first : Vertex := ⟨0,0,6472222532630040/8311710353⟩

private def rest : List Vertex :=
  [
   ⟨130757907/169,468629875/2738,902280139046563081252384792/1923005618980433⟩,
   ⟨2191335216/2809,468629875/2738,15156280057319080128591928216/31962856708378913⟩,
   ⟨2502727731/3200,468629875/2738,135331204077125782744440472/284468286831425⟩,
   ⟨824580,468629875/2738,5789618289923366014551640/11378731473257⟩]

private def limit : ℚ := 93513061608218255323172423561058769525341/855052776988257293208160

def lossCap : ℕ := 195160215206240238

private theorem checked' : ExactRank.checked prepared limit first rest := by decide +kernel
private theorem fit : RankBill.frame plan price .near = prepared := by decide +kernel
private theorem payLimit : limit + RankBill.commonLoss plan price + plan.seedLimit ≤ lossCap := by decide +kernel

theorem pointwise : RankBill.Pointwise plan price .near lossCap :=
  RankBill.exact_of_checked plan price .near prepared first rest limit lossCap fit checked' payLimit

theorem fee_eq : RankBill.fee plan .near lossCap = 196946530990427830 := by decide +kernel

end Research6970.Height2308.ExactPrimary.Seed03

end ZMerged_R6970Height2308PrimaryExactSeed03

section ZMerged_R6970Height2308Seed6Rescue
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0


namespace Research6970.Height2308.Seed6Rescue

open _root_.Research6969.PhysicalWindow
open _root_.Lower6960
open Research6970.Height2313.Lower6960.Prefix6969Rescue

private abbrev src574 := _root_.Research6970.Height2313.Physical.src574
private theorem rank574 : P3_7_1.BankOK src574.bank := _root_.Research6970.Height2313.Physical.rank574
private theorem cover574 : Cover (Triangular src574) 2377 2372 _root_.Research6970.Height2313.Physical.ends574 :=
  _root_.Research6970.Height2313.Physical.cover574

private abbrev src575 := _root_.Research6970.Height2313.Physical.src575
private theorem rank575 : P3_7_1.BankOK src575.bank := _root_.Research6970.Height2313.Physical.rank575
private theorem cover575 : Cover (Triangular src575) 2377 2372 _root_.Research6970.Height2313.Physical.ends575 :=
  _root_.Research6970.Height2313.Physical.cover575

private abbrev src576 := _root_.Research6970.Height2313.Physical.src576
private theorem rank576 : P3_7_1.BankOK src576.bank := _root_.Research6970.Height2313.Physical.rank576
private theorem cover576 : Cover (Triangular src576) 2377 2372 _root_.Research6970.Height2313.Physical.ends576 :=
  _root_.Research6970.Height2313.Physical.cover576

private abbrev src577 := _root_.Research6970.Height2313.Physical.src577
private theorem rank577 : P3_7_1.BankOK src577.bank := _root_.Research6970.Height2313.Physical.rank577
private theorem cover577 : Cover (Triangular src577) 2377 2372 _root_.Research6970.Height2313.Physical.ends577 :=
  _root_.Research6970.Height2313.Physical.cover577

private abbrev src578 := _root_.Research6970.Height2313.Physical.src578
private theorem rank578 : P3_7_1.BankOK src578.bank := _root_.Research6970.Height2313.Physical.rank578
private theorem cover578 : Cover (Triangular src578) 2377 2372 _root_.Research6970.Height2313.Physical.ends578 :=
  _root_.Research6970.Height2313.Physical.cover578

private abbrev src579 := _root_.Research6970.Height2313.Physical.src579
private theorem rank579 : P3_7_1.BankOK src579.bank := _root_.Research6970.Height2313.Physical.rank579
private theorem cover579 : Cover (Triangular src579) 2377 2372 _root_.Research6970.Height2313.Physical.ends579 :=
  _root_.Research6970.Height2313.Physical.cover579

private abbrev src580 := _root_.Research6970.Height2313.Physical.src580
private theorem rank580 : P3_7_1.BankOK src580.bank := _root_.Research6970.Height2313.Physical.rank580
private theorem cover580 : Cover (Triangular src580) 2377 2372 _root_.Research6970.Height2313.Physical.ends580 :=
  _root_.Research6970.Height2313.Physical.cover580

private abbrev src581 := _root_.Research6970.Height2313.Physical.src581
private theorem rank581 : P3_7_1.BankOK src581.bank := _root_.Research6970.Height2313.Physical.rank581
private theorem cover581 : Cover (Triangular src581) 2377 2372 _root_.Research6970.Height2313.Physical.ends581 :=
  _root_.Research6970.Height2313.Physical.cover581

private abbrev src582 := _root_.Research6970.Height2313.Physical.src582
private theorem rank582 : P3_7_1.BankOK src582.bank := _root_.Research6970.Height2313.Physical.rank582
private theorem cover582 : Cover (Triangular src582) 2377 2372 _root_.Research6970.Height2313.Physical.ends582 :=
  _root_.Research6970.Height2313.Physical.cover582

private abbrev src583 := _root_.Research6970.Height2313.Physical.src583
private theorem rank583 : P3_7_1.BankOK src583.bank := _root_.Research6970.Height2313.Physical.rank583
private theorem cover583 : Cover (Triangular src583) 2377 2372 _root_.Research6970.Height2313.Physical.ends583 :=
  _root_.Research6970.Height2313.Physical.cover583

private abbrev src584 := _root_.Research6970.Height2313.Physical.src584
private theorem rank584 : P3_7_1.BankOK src584.bank := _root_.Research6970.Height2313.Physical.rank584
private theorem cover584 : Cover (Triangular src584) 2377 2372 _root_.Research6970.Height2313.Physical.ends584 :=
  _root_.Research6970.Height2313.Physical.cover584

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,6⟩
  bank f := ![src574.bank, src575.bank, src576.bank, src577.bank, src578.bank, src579.bank, src580.bank, src581.bank, src582.bank, src583.bank, src584.bank] f
  reserve f := ![0, 1, 2, 3, 4, 6, 8, 10, 13, 20, 32] f
  reserve_zero := by decide +kernel
  reserve_small := by intro f; fin_cases f <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro f; fin_cases f <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308160
  seedFloor := 6

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; fin_cases f
    · exact rank574
    · exact rank575
    · exact rank576
    · exact rank577
    · exact rank578
    · exact rank579
    · exact rank580
    · exact rank581
    · exact rank582
    · exact rank583
    · exact rank584
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; unfold HelperSource.WidthGuard; fin_cases f <;> decide +kernel
  · intro f; fin_cases f
    · exact ⟨_, cover574⟩
    · exact ⟨_, cover575⟩
    · exact ⟨_, cover576⟩
    · exact ⟨_, cover577⟩
    · exact ⟨_, cover578⟩
    · exact ⟨_, cover579⟩
    · exact ⟨_, cover580⟩
    · exact ⟨_, cover581⟩
    · exact ⟨_, cover582⟩
    · exact ⟨_, cover583⟩
    · exact ⟨_, cover584⟩

def price : TransferPrice := ⟨6, ![1374932697267, 245697307824, 5137502189, 757188600], 30331418423015942⟩

theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Research6970.Height2308.Seed6Rescue

end ZMerged_R6970Height2308Seed6Rescue

section ZMerged_R6970Height2308Seed11Rescue
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0


namespace Research6970.Height2308.Seed11Rescue

open _root_.Research6969.PhysicalWindow
open _root_.Lower6960
open Research6970.Height2313.Lower6960.Prefix6969Rescue

private abbrev src519 := _root_.Research6970.Height2313.Physical.src519
private theorem rank519 : P3_7_1.BankOK src519.bank := _root_.Research6970.Height2313.Physical.rank519
private theorem cover519 : Cover (Triangular src519) 2377 2372 _root_.Research6970.Height2313.Physical.ends519 :=
  _root_.Research6970.Height2313.Physical.cover519

private abbrev src520 := _root_.Research6970.Height2313.Physical.src520
private theorem rank520 : P3_7_1.BankOK src520.bank := _root_.Research6970.Height2313.Physical.rank520
private theorem cover520 : Cover (Triangular src520) 2377 2372 _root_.Research6970.Height2313.Physical.ends520 :=
  _root_.Research6970.Height2313.Physical.cover520

private abbrev src522 := _root_.Research6970.Height2313.Physical.src522
private theorem rank522 : P3_7_1.BankOK src522.bank := _root_.Research6970.Height2313.Physical.rank522
private theorem cover522 : Cover (Triangular src522) 2377 2372 _root_.Research6970.Height2313.Physical.ends522 :=
  _root_.Research6970.Height2313.Physical.cover522

private abbrev src521 := _root_.Research6970.Height2313.Physical.src521
private theorem rank521 : P3_7_1.BankOK src521.bank := _root_.Research6970.Height2313.Physical.rank521
private theorem cover521 : Cover (Triangular src521) 2377 2372 _root_.Research6970.Height2313.Physical.ends521 :=
  _root_.Research6970.Height2313.Physical.cover521

private abbrev src523 := _root_.Research6970.Height2313.Physical.src523
private theorem rank523 : P3_7_1.BankOK src523.bank := _root_.Research6970.Height2313.Physical.rank523
private theorem cover523 : Cover (Triangular src523) 2377 2372 _root_.Research6970.Height2313.Physical.ends523 :=
  _root_.Research6970.Height2313.Physical.cover523

private abbrev src524 := _root_.Research6970.Height2313.Physical.src524
private theorem rank524 : P3_7_1.BankOK src524.bank := _root_.Research6970.Height2313.Physical.rank524
private theorem cover524 : Cover (Triangular src524) 2377 2372 _root_.Research6970.Height2313.Physical.ends524 :=
  _root_.Research6970.Height2313.Physical.cover524

private abbrev src525 := _root_.Research6970.Height2313.Physical.src525
private theorem rank525 : P3_7_1.BankOK src525.bank := _root_.Research6970.Height2313.Physical.rank525
private theorem cover525 : Cover (Triangular src525) 2377 2372 _root_.Research6970.Height2313.Physical.ends525 :=
  _root_.Research6970.Height2313.Physical.cover525

private abbrev src527 := _root_.Research6970.Height2313.Physical.src527
private theorem rank527 : P3_7_1.BankOK src527.bank := _root_.Research6970.Height2313.Physical.rank527
private theorem cover527 : Cover (Triangular src527) 2377 2372 _root_.Research6970.Height2313.Physical.ends527 :=
  _root_.Research6970.Height2313.Physical.cover527

private abbrev src528 := _root_.Research6970.Height2313.Physical.src528
private theorem rank528 : P3_7_1.BankOK src528.bank := _root_.Research6970.Height2313.Physical.rank528
private theorem cover528 : Cover (Triangular src528) 2377 2372 _root_.Research6970.Height2313.Physical.ends528 :=
  _root_.Research6970.Height2313.Physical.cover528

private abbrev src526 := _root_.Research6970.Height2313.Physical.src526
private theorem rank526 : P3_7_1.BankOK src526.bank := _root_.Research6970.Height2313.Physical.rank526
private theorem cover526 : Cover (Triangular src526) 2377 2372 _root_.Research6970.Height2313.Physical.ends526 :=
  _root_.Research6970.Height2313.Physical.cover526

private abbrev src529 := _root_.Research6970.Height2313.Physical.src529
private theorem rank529 : P3_7_1.BankOK src529.bank := _root_.Research6970.Height2313.Physical.rank529
private theorem cover529 : Cover (Triangular src529) 2377 2372 _root_.Research6970.Height2313.Physical.ends529 :=
  _root_.Research6970.Height2313.Physical.cover529

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,11⟩
  bank f := ![src519.bank, src520.bank, src522.bank, src521.bank, src523.bank, src524.bank, src525.bank, src527.bank, src528.bank, src526.bank, src529.bank] f
  reserve f := ![0, 1, 3, 3, 4, 10, 10, 16, 20, 16, 25] f
  reserve_zero := by decide +kernel
  reserve_small := by intro f; fin_cases f <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro f; fin_cases f <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307920
  seedFloor := 11

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; fin_cases f
    · exact rank519
    · exact rank520
    · exact rank522
    · exact rank521
    · exact rank523
    · exact rank524
    · exact rank525
    · exact rank527
    · exact rank528
    · exact rank526
    · exact rank529
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; unfold HelperSource.WidthGuard; fin_cases f <;> decide +kernel
  · intro f; fin_cases f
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

def price : TransferPrice := ⟨11, ![2271922339680, 220597660816, 7344521184, 667695600], 22322416482465527⟩

theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Research6970.Height2308.Seed11Rescue

end ZMerged_R6970Height2308Seed11Rescue

section ZMerged_R6970Height2308SeedOneRescue
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0


namespace Research6970.Height2308.SeedOneRescue

open _root_.Research6969.PhysicalWindow
open _root_.Lower6960
open Research6970.Height2313.Lower6960.Prefix6969Rescue

private abbrev src629 := _root_.Research6970.Height2313.Physical.src629
private theorem rank629 : P3_7_1.BankOK src629.bank := _root_.Research6970.Height2313.Physical.rank629
private theorem cover629 : Cover (Triangular src629) 2377 2372 _root_.Research6970.Height2313.Physical.ends629 :=
  _root_.Research6970.Height2313.Physical.cover629

private abbrev src630 := _root_.Research6970.Height2313.Physical.src630
private theorem rank630 : P3_7_1.BankOK src630.bank := _root_.Research6970.Height2313.Physical.rank630
private theorem cover630 : Cover (Triangular src630) 2377 2372 _root_.Research6970.Height2313.Physical.ends630 :=
  _root_.Research6970.Height2313.Physical.cover630

private abbrev src631 := _root_.Research6970.Height2313.Physical.src631
private theorem rank631 : P3_7_1.BankOK src631.bank := _root_.Research6970.Height2313.Physical.rank631
private theorem cover631 : Cover (Triangular src631) 2377 2372 _root_.Research6970.Height2313.Physical.ends631 :=
  _root_.Research6970.Height2313.Physical.cover631

private abbrev src632 := _root_.Research6970.Height2313.Physical.src632
private theorem rank632 : P3_7_1.BankOK src632.bank := _root_.Research6970.Height2313.Physical.rank632
private theorem cover632 : Cover (Triangular src632) 2377 2372 _root_.Research6970.Height2313.Physical.ends632 :=
  _root_.Research6970.Height2313.Physical.cover632

private abbrev src633 := _root_.Research6970.Height2313.Physical.src633
private theorem rank633 : P3_7_1.BankOK src633.bank := _root_.Research6970.Height2313.Physical.rank633
private theorem cover633 : Cover (Triangular src633) 2377 2372 _root_.Research6970.Height2313.Physical.ends633 :=
  _root_.Research6970.Height2313.Physical.cover633

private abbrev src634 := _root_.Research6970.Height2313.Physical.src634
private theorem rank634 : P3_7_1.BankOK src634.bank := _root_.Research6970.Height2313.Physical.rank634
private theorem cover634 : Cover (Triangular src634) 2377 2372 _root_.Research6970.Height2313.Physical.ends634 :=
  _root_.Research6970.Height2313.Physical.cover634

private abbrev src635 := _root_.Research6970.Height2313.Physical.src635
private theorem rank635 : P3_7_1.BankOK src635.bank := _root_.Research6970.Height2313.Physical.rank635
private theorem cover635 : Cover (Triangular src635) 2377 2372 _root_.Research6970.Height2313.Physical.ends635 :=
  _root_.Research6970.Height2313.Physical.cover635

private abbrev src636 := _root_.Research6970.Height2313.Physical.src636
private theorem rank636 : P3_7_1.BankOK src636.bank := _root_.Research6970.Height2313.Physical.rank636
private theorem cover636 : Cover (Triangular src636) 2377 2372 _root_.Research6970.Height2313.Physical.ends636 :=
  _root_.Research6970.Height2313.Physical.cover636

private abbrev src638 := _root_.Research6970.Height2313.Physical.src638
private theorem rank638 : P3_7_1.BankOK src638.bank := _root_.Research6970.Height2313.Physical.rank638
private theorem cover638 : Cover (Triangular src638) 2377 2372 _root_.Research6970.Height2313.Physical.ends638 :=
  _root_.Research6970.Height2313.Physical.cover638

private abbrev src639 := _root_.Research6970.Height2313.Physical.src639
private theorem rank639 : P3_7_1.BankOK src639.bank := _root_.Research6970.Height2313.Physical.rank639
private theorem cover639 : Cover (Triangular src639) 2377 2372 _root_.Research6970.Height2313.Physical.ends639 :=
  _root_.Research6970.Height2313.Physical.cover639

private abbrev src637 := _root_.Research6970.Height2313.Physical.src637
private theorem rank637 : P3_7_1.BankOK src637.bank := _root_.Research6970.Height2313.Physical.rank637
private theorem cover637 : Cover (Triangular src637) 2377 2372 _root_.Research6970.Height2313.Physical.ends637 :=
  _root_.Research6970.Height2313.Physical.cover637

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,1⟩
  bank f := ![src629.bank, src630.bank, src631.bank, src632.bank, src633.bank, src634.bank, src635.bank, src636.bank, src638.bank, src639.bank, src637.bank] f
  reserve f := ![0, 1, 2, 3, 4, 6, 10, 10, 13, 22, 13] f
  reserve_zero := by decide +kernel
  reserve_small := by intro f; fin_cases f <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro f; fin_cases f <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 308257
  seedFloor := 1

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; fin_cases f
    · exact rank629
    · exact rank630
    · exact rank631
    · exact rank632
    · exact rank633
    · exact rank634
    · exact rank635
    · exact rank636
    · exact rank638
    · exact rank639
    · exact rank637
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; unfold HelperSource.WidthGuard; fin_cases f <;> decide +kernel
  · intro f; fin_cases f
    · exact ⟨_, cover629⟩
    · exact ⟨_, cover630⟩
    · exact ⟨_, cover631⟩
    · exact ⟨_, cover632⟩
    · exact ⟨_, cover633⟩
    · exact ⟨_, cover634⟩
    · exact ⟨_, cover635⟩
    · exact ⟨_, cover636⟩
    · exact ⟨_, cover638⟩
    · exact ⟨_, cover639⟩
    · exact ⟨_, cover637⟩

def price : TransferPrice := ⟨1, ![228797207037, 230814104463, 552517740, 552522000], 40260205388679220⟩

theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Research6970.Height2308.SeedOneRescue

end ZMerged_R6970Height2308SeedOneRescue

section ZMerged_R6970Height2308Seed12Rescue
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0


namespace Research6970.Height2308.Seed12Rescue

open _root_.Research6969.PhysicalWindow
open _root_.Lower6960
open Research6970.Height2313.Lower6960.Prefix6969Rescue

private abbrev src508 := _root_.Research6970.Height2313.Physical.src508
private theorem rank508 : P3_7_1.BankOK src508.bank := _root_.Research6970.Height2313.Physical.rank508
private theorem cover508 : Cover (Triangular src508) 2377 2372 _root_.Research6970.Height2313.Physical.ends508 :=
  _root_.Research6970.Height2313.Physical.cover508

private abbrev src509 := _root_.Research6970.Height2313.Physical.src509
private theorem rank509 : P3_7_1.BankOK src509.bank := _root_.Research6970.Height2313.Physical.rank509
private theorem cover509 : Cover (Triangular src509) 2377 2372 _root_.Research6970.Height2313.Physical.ends509 :=
  _root_.Research6970.Height2313.Physical.cover509

private abbrev src510 := _root_.Research6970.Height2313.Physical.src510
private theorem rank510 : P3_7_1.BankOK src510.bank := _root_.Research6970.Height2313.Physical.rank510
private theorem cover510 : Cover (Triangular src510) 2377 2372 _root_.Research6970.Height2313.Physical.ends510 :=
  _root_.Research6970.Height2313.Physical.cover510

private abbrev src511 := _root_.Research6970.Height2313.Physical.src511
private theorem rank511 : P3_7_1.BankOK src511.bank := _root_.Research6970.Height2313.Physical.rank511
private theorem cover511 : Cover (Triangular src511) 2377 2372 _root_.Research6970.Height2313.Physical.ends511 :=
  _root_.Research6970.Height2313.Physical.cover511

private abbrev src512 := _root_.Research6970.Height2313.Physical.src512
private theorem rank512 : P3_7_1.BankOK src512.bank := _root_.Research6970.Height2313.Physical.rank512
private theorem cover512 : Cover (Triangular src512) 2377 2372 _root_.Research6970.Height2313.Physical.ends512 :=
  _root_.Research6970.Height2313.Physical.cover512

private abbrev src513 := _root_.Research6970.Height2313.Physical.src513
private theorem rank513 : P3_7_1.BankOK src513.bank := _root_.Research6970.Height2313.Physical.rank513
private theorem cover513 : Cover (Triangular src513) 2377 2372 _root_.Research6970.Height2313.Physical.ends513 :=
  _root_.Research6970.Height2313.Physical.cover513

private abbrev src514 := _root_.Research6970.Height2313.Physical.src514
private theorem rank514 : P3_7_1.BankOK src514.bank := _root_.Research6970.Height2313.Physical.rank514
private theorem cover514 : Cover (Triangular src514) 2377 2372 _root_.Research6970.Height2313.Physical.ends514 :=
  _root_.Research6970.Height2313.Physical.cover514

private abbrev src515 := _root_.Research6970.Height2313.Physical.src515
private theorem rank515 : P3_7_1.BankOK src515.bank := _root_.Research6970.Height2313.Physical.rank515
private theorem cover515 : Cover (Triangular src515) 2377 2372 _root_.Research6970.Height2313.Physical.ends515 :=
  _root_.Research6970.Height2313.Physical.cover515

private abbrev src516 := _root_.Research6970.Height2313.Physical.src516
private theorem rank516 : P3_7_1.BankOK src516.bank := _root_.Research6970.Height2313.Physical.rank516
private theorem cover516 : Cover (Triangular src516) 2377 2372 _root_.Research6970.Height2313.Physical.ends516 :=
  _root_.Research6970.Height2313.Physical.cover516

private abbrev src517 := _root_.Research6970.Height2313.Physical.src517
private theorem rank517 : P3_7_1.BankOK src517.bank := _root_.Research6970.Height2313.Physical.rank517
private theorem cover517 : Cover (Triangular src517) 2377 2372 _root_.Research6970.Height2313.Physical.ends517 :=
  _root_.Research6970.Height2313.Physical.cover517

private abbrev src518 := _root_.Research6970.Height2313.Physical.src518
private theorem rank518 : P3_7_1.BankOK src518.bank := _root_.Research6970.Height2313.Physical.rank518
private theorem cover518 : Cover (Triangular src518) 2377 2372 _root_.Research6970.Height2313.Physical.ends518 :=
  _root_.Research6970.Height2313.Physical.cover518

def plan : Research6970.Height2313.Lower6960.Prefix6969Rescue.Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,12⟩
  bank f := ![src508.bank, src509.bank, src510.bank, src511.bank, src512.bank, src513.bank, src514.bank, src515.bank, src516.bank, src517.bank, src518.bank] f
  reserve f := ![0, 1, 2, 3, 4, 6, 8, 10, 13, 20, 25] f
  reserve_zero := by decide +kernel
  reserve_small := by intro f; fin_cases f <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro f; fin_cases f <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 307855
  seedFloor := 12

theorem sources : plan.Sources 2372 2377 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; fin_cases f
    · exact rank508
    · exact rank509
    · exact rank510
    · exact rank511
    · exact rank512
    · exact rank513
    · exact rank514
    · exact rank515
    · exact rank516
    · exact rank517
    · exact rank518
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; fin_cases f <;> decide +kernel
  · intro f; unfold HelperSource.WidthGuard; fin_cases f <;> decide +kernel
  · intro f; fin_cases f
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

def price : TransferPrice := ⟨12, ![2478460685940, 221875442228, 8012204772, 667695600], 18850416117241674⟩

theorem priced : price.Valid plan := by
  refine ⟨by decide, by decide, rfl, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Research6970.Height2308.Seed12Rescue

end ZMerged_R6970Height2308Seed12Rescue

section ZMerged_R6970Height2308Seed16Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed16

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨183595229993878068,5015,124609859640900,1834723644760⟩
abbrev rescueBook : JointLedger.Book := ⟨13277149078822494,9893,3304613540160,237669502000⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal14.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal14.price _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed16.plan (directLedger _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed16.price)
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed16.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed16.fee_eq]
  rescue_fee := le_rfl
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 292
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 16))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 16 ≤ seedDegree G)
    (floor : 307536 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=292 :=
  of_rank_pointwise_with_direct_rescue F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal14.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal14.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal14.sources _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed16.sources
    _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed16.priced _root_.Research6970.Height2308.ExactPrimary.Seed16.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed16

end ZMerged_R6970Height2308Seed16Pair

section ZMerged_R6970Height2308Seed18Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed18

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨180890886962523588,4943,124484714579340,1835116752198⟩
abbrev rescueBook : JointLedger.Book := ⟨10361350759415493,8003,3717689701860,241560427000⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal16.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal16.price _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed18.plan (directLedger _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed18.price)
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed18.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed18.fee_eq]
  rescue_fee := le_rfl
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

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 18))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 18 ≤ seedDegree G)
    (floor : 307334 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=246 :=
  of_rank_pointwise_with_direct_rescue F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal16.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal16.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal16.sources _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed18.sources
    _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed18.priced _root_.Research6970.Height2308.ExactPrimary.Seed18.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed18

end ZMerged_R6970Height2308Seed18Pair

section ZMerged_R6970Height2308Seed12Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed12

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨187989964323707630,5153,125229634456500,1835280891170⟩
abbrev rescueBook : JointLedger.Book := ⟨18850416117241674,13346,2478460685940,229887647000⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal10.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal10.price _root_.Research6970.Height2308.Seed12Rescue.plan _root_.Research6970.Height2308.Seed12Rescue.price
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed12.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed12.fee_eq]
  rescue_fee := le_rfl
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

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 12))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 12 ≤ seedDegree G)
    (floor : 307855 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=319 :=
  of_rank_pointwise_with_grades F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal10.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal10.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal10.sources _root_.Research6970.Height2308.Seed12Rescue.sources
    _root_.Research6970.Height2308.Seed12Rescue.priced _root_.Research6970.Height2308.ExactPrimary.Seed12.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed12

end ZMerged_R6970Height2308Seed12Pair

section ZMerged_R6970Height2308Seed17Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed17

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨181099180695586916,4979,124546966494840,1834670642428⟩
abbrev rescueBook : JointLedger.Book := ⟨11662411110651981,8935,3511151355600,239614962000⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal15.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal15.price _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed17.plan (directLedger _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed17.price)
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed17.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed17.fee_eq]
  rescue_fee := le_rfl
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 292
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 17))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 17 ≤ seedDegree G)
    (floor : 307438 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=292 :=
  of_rank_pointwise_with_direct_rescue F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal15.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal15.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal15.sources _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed17.sources
    _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed17.priced _root_.Research6970.Height2308.ExactPrimary.Seed17.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed17

end ZMerged_R6970Height2308Seed17Pair

section ZMerged_R6970Height2308Seed5Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed5

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨197346478455922646,5416,126783414664740,1836690821418⟩
abbrev rescueBook : JointLedger.Book := ⟨32529402178231563,19116,1208361302288,259243811640⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal3.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal3.price _root_.Research6970.Height2308.Seed5Rescue.plan _root_.Research6970.Height2308.Seed5Rescue.price
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed05.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed05.fee_eq]
  rescue_fee := le_rfl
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

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 5))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 5 ≤ seedDegree G)
    (floor : 308191 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=319 :=
  of_rank_pointwise_with_grades F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal3.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal3.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal3.sources _root_.Research6970.Height2308.Seed5Rescue.sources
    _root_.Research6970.Height2308.Seed5Rescue.priced _root_.Research6970.Height2308.ExactPrimary.Seed05.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed5

end ZMerged_R6970Height2308Seed5Pair

section ZMerged_R6970Height2308Seed4Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed4

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨198684724453091434,5454,127012660428960,1836898814622⟩
abbrev rescueBook : JointLedger.Book := ⟨34089677545543586,21072,907900461625,242121753512⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal2.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal2.price _root_.Research6970.Height2308.Seed4Rescue.plan _root_.Research6970.Height2308.Seed4Rescue.price
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed04.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed04.fee_eq]
  rescue_fee := le_rfl
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 321
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 4))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 4 ≤ seedDegree G)
    (floor : 308216 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=321 :=
  of_rank_pointwise_with_grades F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal2.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal2.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal2.sources _root_.Research6970.Height2308.Seed4Rescue.sources
    _root_.Research6970.Height2308.Seed4Rescue.priced _root_.Research6970.Height2308.ExactPrimary.Seed04.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed4

end ZMerged_R6970Height2308Seed4Pair

section ZMerged_R6970Height2308Seed8Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed8

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨193667585291014370,5302,126110534493060,1836080328992⟩
abbrev rescueBook : JointLedger.Book := ⟨25597682497907735,18265,1652307831720,221433216407⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal6.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal6.price _root_.Research6970.Height2308.Seed8Rescue.plan _root_.Research6970.Height2308.Seed8Rescue.price
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed08.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed08.fee_eq]
  rescue_fee := le_rfl
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 387
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 8))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 8 ≤ seedDegree G)
    (floor : 308081 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=387 :=
  of_rank_pointwise_with_grades F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal6.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal6.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal6.sources _root_.Research6970.Height2308.Seed8Rescue.sources
    _root_.Research6970.Height2308.Seed8Rescue.priced _root_.Research6970.Height2308.ExactPrimary.Seed08.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed8

end ZMerged_R6970Height2308Seed8Pair

section ZMerged_R6970Height2308Seed7Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed7

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨193706229939270034,5339,126333412540560,1836282766952⟩
abbrev rescueBook : JointLedger.Book := ⟨30773443491299051,17346,1522334094943,241867641062⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal5.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal5.price _root_.Research6970.Height2308.Seed7Rescue.plan _root_.Research6970.Height2308.Seed7Rescue.price
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed07.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed07.fee_eq]
  rescue_fee := le_rfl
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 329
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 7))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 7 ≤ seedDegree G)
    (floor : 308123 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=329 :=
  of_rank_pointwise_with_grades F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal5.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal5.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal5.sources _root_.Research6970.Height2308.Seed7Rescue.sources
    _root_.Research6970.Height2308.Seed7Rescue.priced _root_.Research6970.Height2308.ExactPrimary.Seed07.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed7

end ZMerged_R6970Height2308Seed7Pair

section ZMerged_R6970Height2308Seed9Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed9

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨191006899441353469,5264,125887655914740,1835878417378⟩
abbrev rescueBook : JointLedger.Book := ⟨26599708066718910,16363,1858846177980,223844648499⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal7.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal7.price _root_.Research6970.Height2308.Seed9Rescue.plan _root_.Research6970.Height2308.Seed9Rescue.price
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed09.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed09.fee_eq]
  rescue_fee := le_rfl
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

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 9))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 9 ≤ seedDegree G)
    (floor : 308033 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=319 :=
  of_rank_pointwise_with_grades F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal7.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal7.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal7.sources _root_.Research6970.Height2308.Seed9Rescue.sources
    _root_.Research6970.Height2308.Seed9Rescue.priced _root_.Research6970.Height2308.ExactPrimary.Seed09.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed9

end ZMerged_R6970Height2308Seed9Pair

section ZMerged_R6970Height2308Seed6Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed6

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨195810909183178809,5377,126558413337240,1836487057358⟩
abbrev rescueBook : JointLedger.Book := ⟨30331418423015942,18200,1374932697267,250834810013⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal4.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal4.price _root_.Research6970.Height2308.Seed6Rescue.plan _root_.Research6970.Height2308.Seed6Rescue.price
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed06.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed06.fee_eq]
  rescue_fee := le_rfl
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

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 6))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 6 ≤ seedDegree G)
    (floor : 308160 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=319 :=
  of_rank_pointwise_with_grades F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal4.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal4.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal4.sources _root_.Research6970.Height2308.Seed6Rescue.sources
    _root_.Research6970.Height2308.Seed6Rescue.priced _root_.Research6970.Height2308.ExactPrimary.Seed06.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed6

end ZMerged_R6970Height2308Seed6Pair

section ZMerged_R6970Height2308Seed11Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed11

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨189699375025353446,5190,125448267536460,1835479627522⟩
abbrev rescueBook : JointLedger.Book := ⟨22322416482465527,14275,2271922339680,227942182000⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal9.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal9.price _root_.Research6970.Height2308.Seed11Rescue.plan _root_.Research6970.Height2308.Seed11Rescue.price
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed11.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed11.fee_eq]
  rescue_fee := le_rfl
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

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 11))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 11 ≤ seedDegree G)
    (floor : 307920 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=319 :=
  of_rank_pointwise_with_grades F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal9.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal9.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal9.sources _root_.Research6970.Height2308.Seed11Rescue.sources
    _root_.Research6970.Height2308.Seed11Rescue.priced _root_.Research6970.Height2308.ExactPrimary.Seed11.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed11

end ZMerged_R6970Height2308Seed11Pair

section ZMerged_R6970Height2308Seed15Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed15

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨184700584975680275,5051,124673394548340,1834777156128⟩
abbrev rescueBook : JointLedger.Book := ⟨14958848125981005,10853,3098075193900,235724037000⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal13.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal13.price _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed15.plan (directLedger _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed15.price)
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed15.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed15.fee_eq]
  rescue_fee := le_rfl
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 292
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 15))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 15 ≤ seedDegree G)
    (floor : 307626 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=292 :=
  of_rank_pointwise_with_direct_rescue F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal13.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal13.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal13.sources _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed15.sources
    _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed15.priced _root_.Research6970.Height2308.ExactPrimary.Seed15.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed15

end ZMerged_R6970Height2308Seed15Pair

section ZMerged_R6970Height2308Seed13Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed13

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨187134712521535210,5116,125015246874900,1835086391720⟩
abbrev rescueBook : JointLedger.Book := ⟨17265386014262161,13272,2684999032200,230462337090⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal11.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal11.price _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed13.plan (directLedger _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed13.price)
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed13.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed13.fee_eq]
  rescue_fee := le_rfl
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 335
  rescueGrade := 255
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 13))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 13 ≤ seedDegree G)
    (floor : 307784 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=255 :=
  of_rank_pointwise_with_direct_rescue F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal11.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal11.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal11.sources _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed13.sources
    _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed13.priced _root_.Research6970.Height2308.ExactPrimary.Seed13.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed13

end ZMerged_R6970Height2308Seed13Pair

section ZMerged_R6970Height2308Seed14Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed14

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨184475695958034538,5088,124789830446160,1834880489642⟩
abbrev rescueBook : JointLedger.Book := ⟨16674989877906061,11532,2891536847640,233778572000⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal12.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal12.price _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed14.plan (directLedger _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed14.price)
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed14.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed14.fee_eq]
  rescue_fee := le_rfl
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

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 14))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 14 ≤ seedDegree G)
    (floor : 307708 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=293 :=
  of_rank_pointwise_with_direct_rescue F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal12.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal12.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal12.sources _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed14.sources
    _root_.Research6970.Height2313.Research6969.NormalPrefixData.Seed14.priced _root_.Research6970.Height2308.ExactPrimary.Seed14.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed14

end ZMerged_R6970Height2308Seed14Pair

section ZMerged_R6970Height2308SeedThreePair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.SeedThree

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨196946530990427830,4878,109576150771500,1822095353180⟩
abbrev rescueBook : JointLedger.Book := ⟨36436328514145476,22046,714709871655,251265737123⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2308.SeedThreePrimary.plan _root_.Research6970.Height2308.SeedThreePrimary.price _root_.Research6970.Height2308.SeedThreeRescue.plan _root_.Research6970.Height2308.SeedThreeRescue.price
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed03.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed03.fee_eq]
  rescue_fee := le_rfl
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 286
  rescueGrade := 337
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 3))
    {U : ℕ} (fit : 9594 ≤ U)
    (known : Common (evaluated Crt (word M) (bank154 U).shape
      (HelperSource.cutoffCount (bank154 U).shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 3 ≤ seedDegree G)
    (floor : 308236 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=286 ∧ P.rescueGrade=337 :=
  of_rank_pointwise_with_grades F Crt _root_.Research6970.Height2308.SeedThreePrimary.valid _root_.Research6970.Height2308.SeedThreePrimary.priced (_root_.Research6970.Height2308.SeedThreePrimary.sources U fit) _root_.Research6970.Height2308.SeedThreeRescue.sources
    _root_.Research6970.Height2308.SeedThreeRescue.priced _root_.Research6970.Height2308.ExactPrimary.Seed03.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.SeedThree

end ZMerged_R6970Height2308SeedThreePair

section ZMerged_R6970Height2308SeedTwoPair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.SeedTwo

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨198419630594370532,4913,109783487471040,1822026209648⟩
abbrev rescueBook : JointLedger.Book := ⟨38904020440980609,23021,499017450260,260421232025⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2308.SeedTwoPrimary.plan _root_.Research6970.Height2308.SeedTwoPrimary.price _root_.Research6970.Height2308.SeedTwoRescue.plan _root_.Research6970.Height2308.SeedTwoRescue.price
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed02.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed02.fee_eq]
  rescue_fee := le_rfl
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 286
  rescueGrade := 337
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 2))
    {U : ℕ} (fit : 9716 ≤ U)
    (known : Common (evaluated Crt (word M) (bank154 U).shape
      (HelperSource.cutoffCount (bank154 U).shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 2 ≤ seedDegree G)
    (floor : 308250 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=286 ∧ P.rescueGrade=337 :=
  of_rank_pointwise_with_grades F Crt _root_.Research6970.Height2308.SeedTwoPrimary.valid _root_.Research6970.Height2308.SeedTwoPrimary.priced (_root_.Research6970.Height2308.SeedTwoPrimary.sources U fit) _root_.Research6970.Height2308.SeedTwoRescue.sources
    _root_.Research6970.Height2308.SeedTwoRescue.priced _root_.Research6970.Height2308.ExactPrimary.Seed02.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.SeedTwo

end ZMerged_R6970Height2308SeedTwoPair

section ZMerged_R6970Height2308SeedOnePair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.SeedOne

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨200910400829768872,4989,110458418200380,1822055956376⟩
abbrev rescueBook : JointLedger.Book := ⟨40260205388679220,25627,228797207037,231366622203⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2308.SeedOnePrimary.plan _root_.Research6970.Height2308.SeedOnePrimary.price _root_.Research6970.Height2308.SeedOneRescue.plan _root_.Research6970.Height2308.SeedOneRescue.price
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed01.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed01.fee_eq]
  rescue_fee := le_rfl
  mainOrd := rfl
  mainSeed := rfl
  rescueOrd := rfl
  rescueSeed := rfl
  mainMass := by decide +kernel
  rescueMass := by decide +kernel
  mainGrade := 286
  rescueGrade := 348
  mainDegree := by decide +kernel
  rescueDegree := by decide +kernel

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 1))
    {U : ℕ} (fit : 9838 ≤ U)
    (known : Common (evaluated Crt (word M) (bank154 U).shape
      (HelperSource.cutoffCount (bank154 U).shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 1 ≤ seedDegree G)
    (floor : 308257 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=286 ∧ P.rescueGrade=348 :=
  of_rank_pointwise_with_grades F Crt _root_.Research6970.Height2308.SeedOnePrimary.valid _root_.Research6970.Height2308.SeedOnePrimary.priced (_root_.Research6970.Height2308.SeedOnePrimary.sources U fit) _root_.Research6970.Height2308.SeedOneRescue.sources
    _root_.Research6970.Height2308.SeedOneRescue.priced _root_.Research6970.Height2308.ExactPrimary.Seed01.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.SeedOne

end ZMerged_R6970Height2308SeedOnePair

section ZMerged_R6970Height2308Seed10Pair
set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 18000

namespace Research6970.Height2308.Seed10

open _root_.Lower6960 _root_.Research6969
open Research6970.Height2313.Lower6960
open Research6970.Height2308
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Research6969.TransitionBanks (bank154)
open Far6969RescueGeometry (Model Family word)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open PrefixRows (Common)
open Research6966
open Polynomial


abbrev mainBook : JointLedger.Book := ⟨189715027136226206,5227,125666900616420,1835677831864⟩
abbrev rescueBook : JointLedger.Book := ⟨22092298417057830,16256,2065383993420,224942274699⟩

def bounds : RankBoundedNormalBounds _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal8.plan _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal8.price _root_.Research6970.Height2308.Seed10Rescue.plan _root_.Research6970.Height2308.Seed10Rescue.price
    mainBook rescueBook _root_.Research6970.Height2308.ExactPrimary.Seed10.lossCap where
  main_fee := by rw [_root_.Research6970.Height2308.ExactPrimary.Seed10.fee_eq]
  rescue_fee := le_rfl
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

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G)
    (caps : RowCaps G (_root_.Research6970.Height2313.Lower6960.Prefix6969Rescue.graphShape 2 10))
    (known : Common (evaluated Crt (word M) _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (HelperSource.cutoffCount _root_.Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape 179701 M.overhead.toNat 10-1)) G)
    (degree : 2 ≤ jetDegree G) (seed : 10 ≤ seedDegree G)
    (floor : 307979 ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G mainBook rescueBook, P.mainGrade=335 ∧ P.rescueGrade=315 :=
  of_rank_pointwise_with_grades F Crt _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal8.valid _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal8.priced _root_.Research6970.Height2313.Lower6960.Prefix6969MainCases.HighQuadraticFinal8.sources _root_.Research6970.Height2308.Seed10Rescue.sources
    _root_.Research6970.Height2308.Seed10Rescue.priced _root_.Research6970.Height2308.ExactPrimary.Seed10.pointwise bounds (by decide) lo hi noPole residues
    phys prime slope seeded caps known degree seed floor degree seed floor

end Research6970.Height2308.Seed10

end ZMerged_R6970Height2308Seed10Pair

section ZMerged_R6970Height2313PairReduce
set_option Elab.async false

namespace Research6970.Height2313

open _root_.Lower6960 _root_.Research6969

section Z6969Source0779
set_option autoImplicit true
namespace Research6969.TransitionPacket
noncomputable section
open Finset Polynomial
open K1 (K I p)
open K1_14 (Jet Equation Seeds atX jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface ProjectedProduct Parent SeedField)
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Lower6960.Far6969RescueGeometry (Model Family word OnSurface)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open scoped Classical Differential
set_option maxRecDepth 10000
set_option maxHeartbeats 2300000

theorem reduce_singleton {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat}
    {Crt:CRTLift D} {H:Jet} {m r} (P:Pair F Crt H m r)
    (lo:2372≤M.overhead.toNat) (hi:M.overhead.toNat≤2622) {d U limit:ℕ}
    (prime:Prime H) (slope:H.natDegree=1) (nonlin:2≤jetDegree H) (pos:0<U)
    (width:∀ j i,((H.coeff j).coeff i).totalDegree≤U)
    (dp:0<d) (phys:131071+M.overhead≤(d:ℤ)) (gap:d<179701) (tame:d<p)
    (mg:41*m.seedMass<p) (rg:41*r.seedMass<p)
    (table:∀ i j:Fin 22,i.val+j.val≤21→JointLedger.Pass m r (JointRouted.seedWeight d U)
      (JointRouted.ordWeight d (jetDegree H-1)) limit i.val j.val) :
    Γ.card≤limit ∨ ∃ (f:Equation) (G:Pade.Row SeedField),
      ProjectedProduct (P.main∪P.rescue) f ∧ 22≤f.natDegree ∧ G.primitive ∧
      G.graphDegree≤TransitionClassification.maxGraph (TransitionClassification.band f.natDegree) ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets (P.main∪P.rescue))
        (TransitionClassification.content (TransitionClassification.band f.natDegree)) := by
  classical
  have geom (q) (hq:q∈P.main∪P.rescue):Parent q:=((mem_union.mp hq).elim (fun h=>(P.mainGeo q h).1) (fun h=>(P.rescueGeo q h).1))
  obtain ⟨f,union⟩:=JointProjection.exists_product _ geom
  by_cases low:f.natDegree≤21
  · left
    obtain ⟨G,N,gp,eq,deg⟩:=HelperGraph.of_prime prime slope
    apply JointClosure.small F hi P.paid P.main P.rescue (fun q h=>(P.mainGeo q h).1)
      (fun q h=>(P.rescueGeo q h).1) P.aSrc P.bSrc P.mainActive P.rescueActive
      P.mainOrigin P.rescueOrigin m r P.wm P.wr P.mainOrd P.mainSeed P.rescueOrd P.rescueSeed
      P.bill P.boundsM P.boundsR N gp (deg ▸ nonlin) pos dp phys gap tame (eq ▸ width) _ union low mg rg (deg ▸ table)
    intro z hz
    rcases P.cover z hz with paid|⟨_,main⟩|⟨root,regular,rescue⟩
    · exact Or.inl paid
    · exact Or.inr (Or.inl main)
    · refine Or.inr (Or.inr ⟨?_,?_,rescue⟩)
      · simpa only [den,rhs,eq] using Prefix6969Rescue.graph_law slope root
      · simpa only [den,eq,Prefix6969Rescue.regular,Prefix6969Rescue.denominator,
          NativeLostCurve.seed] using regular
  · right
    rcases union with proj|⟨_,rfl⟩
    · have live:(P.main∪P.rescue).Nonempty:=by
        by_contra empty
        have unit:=Research6966.NativeOrdinateMass.divides_of_member (D:=1) proj (fun q h=>False.elim (empty ⟨q,h⟩))
        have small:=natDegree_le_of_dvd unit (one_ne_zero: (1:Equation)≠0)
        simp only [natDegree_one] at small
        omega
      have pass q (hq:q∈P.main∪P.rescue):TerminalBanks.Pass Crt (word M) 179701 SpreadCatalogue.shape q:=
        (mem_union.mp hq).elim (fun h=>(P.mainGeo q h).2.1) (fun h=>(P.rescueGeo q h).2.1)
      obtain ⟨G,gp,degree,control⟩:=Research6970.Height2313.Classification.graph_above_twenty_one_from2313 Crt (word M) lo hi _ live geom pass proj (by omega)
      exact ⟨f,G,proj,by omega,gp,degree,control⟩
    · simp at low


end
end Research6969.TransitionPacket
end Z6969Source0779

end Research6970.Height2313

end ZMerged_R6970Height2313PairReduce

section ZMerged_R6970Height2311NormalPacket
set_option Elab.async false

namespace Research6970.Height2313

open _root_.Lower6960 _root_.Research6969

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
open Research6966
open _root_.Research6969.TransitionPacket (Pair)
open _root_.Lower6960.Far6969RescueGeometry (Model Family word)
open scoped Classical
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

abbrev seed (i : Fin 18) : ℕ := i.val+1
def floor (i : Fin 18) : ℕ := ![308257, 308250, 308236, 308216, 308191, 308160, 308123, 308081, 308033, 307979, 307920, 307855, 307784, 307708, 307626, 307536, 307438, 307334] i
abbrev savedMainGrade := Research6970.Height2313.Research6969.BookView.savedMainGrade
abbrev savedRescueGrade := Research6970.Height2313.Research6969.BookView.savedRescueGrade
abbrev mainBook := Research6970.Height2313.Research6969.BookView.mainBook
abbrev rescueBook := Research6970.Height2313.Research6969.BookView.rescueBook


private theorem weaken_grades {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet} {m r : JointLedger.Book}
    {oldM oldR newM newR : ℕ} (growM : oldM ≤ newM) (growR : oldR ≤ newR)
    (existsPair : ∃ P : Pair F Crt G m r, P.mainGrade=oldM ∧ P.rescueGrade=oldR) :
    ∃ P : Pair F Crt G m r, P.mainGrade=newM ∧ P.rescueGrade=newR := by
  obtain ⟨P, capM, capR⟩ := existsPair
  let Q : Pair F Crt G m r := {
    P with
    mainGrade := newM
    rescueGrade := newR
    mainDegreeCap := P.mainDegreeCap.trans (capM.trans_le growM)
    rescueDegreeCap := P.rescueDegreeCap.trans (capR.trans_le growR)
  }
  exact ⟨Q,rfl,rfl⟩

theorem packet_with_grades {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) (i : Fin 18)
    (lo : 2372 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2377)
    (noPole : ∀ j k, (D.block j).eval (nodeL k) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G (_root_.Lower6960.Prefix6969Rescue.graphShape 2 (seed i)))
    (known : PrefixRows.Common (evaluated Crt (word M) Research6970.Height2313.Lower6960.Prefix6969Helper.helperBank.shape
      (Research6970.Height2313.Lower6960.Prefix6969Helper.helperCutoff M.overhead.toNat)) G)
    (degree : 2 ≤ jetDegree G) (seed_lower : seed i ≤ seedDegree G)
    (physical : floor i ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    ∃ P : Pair F Crt G (mainBook i) (rescueBook i),
      P.mainGrade=savedMainGrade i ∧ P.rescueGrade=savedRescueGrade i := by
  fin_cases i
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.SeedOne.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps (U := 10281) (by decide) known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.SeedTwo.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps (U := 10281) (by decide) known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.SeedThree.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps (U := 10281) (by decide) known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed4.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed5.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed6.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed7.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed8.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed9.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed10.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed11.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed12.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed13.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed14.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed15.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed16.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed17.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)
  · exact weaken_grades (by decide) (by decide)
      (_root_.Research6970.Height2308.Seed18.packet_with_grades F Crt lo hi noPole residues phys prime slope seeded caps known degree seed_lower physical)

def Reducer : Prop :=
  ∀ {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {G : Jet}
    (i : Fin 18) (P : Pair F Crt G (mainBook i) (rescueBook i)),
    2372 ≤ M.overhead.toNat → M.overhead.toNat ≤ 2377 →
    Prime G → G.natDegree = 1 → 2 ≤ jetDegree G →
    RowCaps G (Prefix6969Rescue.graphShape 2 (seed i)) →
    Γ.card≤274812146568280398 ∨ ∃ (f : Equation) (H : Pade.Row SeedField),
      ProjectedProduct (P.main∪P.rescue) f ∧ 22≤f.natDegree ∧ H.primitive ∧
      H.graphDegree≤TransitionClassification.maxGraph (TransitionClassification.band f.natDegree) ∧
      Pade.Controls (H.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets (P.main∪P.rescue))
        (TransitionClassification.content (TransitionClassification.band f.natDegree))

end
end Research6969.TransitionPacket.NormalCatalogue
end Z6969Source0829


end Research6970.Height2313

end ZMerged_R6970Height2311NormalPacket
