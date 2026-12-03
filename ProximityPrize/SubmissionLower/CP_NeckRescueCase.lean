import ProximityPrize.SubmissionLower.CP_NeckRegularQuart
import ProximityPrize.SubmissionLower.CP_Batch_HelperRescueCubic27_aea8d87f220aa39f
set_option Elab.async false

-- merge9 module CP_NeckRegularHigher
section Merged_CP_NeckRegularHigher

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 28000
namespace Checkpoint.NeckRegular.Higher
open NeckPrefix (Certificate plan)
open LightPacket (Band Pricing)
open P1_7_4 (Mass)

def head : NeckHead.Spec := ⟨3555,3554,10,5,1⟩
def history : List Mass := [
  ![14456, 161897, 753387, 3757372],
  ![21447/2, 481251/4, 1095395/2, 5424167/2],
  ![45058/9, 524498/9, 1095395/2, 5424167/2],
  ![6209/2, 564803/16, 2562382/9, 4293836/3],
  ![52122/25, 607192/25, 204918, 4036081/4],
  ![54715/36, 650725/36, 2974177/16, 7869663/8],
  ![31757/32, 731335/64, 1180480/9, 5664400/9],
  ![73681/121, 857664/121, 3879131/49, 20018944/49],
  ![73681/121, 857664/121, 3879131/49, 20018944/49],
  ![198116/441, 959086/147, 6521679/98, 20018944/49],
  ![198116/441, 959086/147, 6521679/98, 8479744/25],
  ![126599/300, 1861783/300, 7445286/121, 8479744/25],
  ![126599/300, 17647/3, 7946083/147, 859329/4],
  ![126599/300, 8780597/1600, 678961/14, 859329/4],
  ![126599/300, 8780597/1600, 678961/14, 159725012/841],
  ![806735/2209, 8780597/1600, 678961/14, 159725012/841],
  ![806735/2209, 2083528/441, 5298621/121, 159725012/841],
  ![137222/441, 2083528/441, 5298621/121, 159725012/841]]

private theorem valid : (plan head history).Valid := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩
  · exact ZGen.Hist.history_step_of_fast_using (plan head history) #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 8, 0, 0, 0, 0, 4, 1, 1, 10, 0, 0, 1, 10, 9, 0, 1, 13, 0, 0, 0, 0, 12, 2, 0, 0, 0, 0, 3, 22, 0, 3, 0, 0, 0] (by decide +kernel)

def price : Pricing := ⟨1/2,9/10,[293069515, 293069515, 293069515, 293069515, 293069515, 293069515, 293069515, 146534758, 146534758, 146534758, 129133696, 129133696, 96850272, 96850272, 77480218, 92288489, 92288489, 220097145],[1226117, 1226117, 1226117, 1226117, 1226117, 1226117, 1226117, 2627392, 2627392, 2627392, 3009012, 3009012, 4088716, 4088716, 5161339, 4301116, 4301116, 1694521],![116831966508900, 1622284661400, 198087430500, 3690357528],167178972976265206⟩
private theorem priced : price.Valid (plan head history) Band.early := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel

def certificate : Certificate head where
  head := ⟨by decide,by decide,by decide,by decide,⟨[2333],by decide,by decide,by decide +kernel,rfl⟩⟩
  history := history
  price := price
  valid := valid
  priced := priced
  gradeCap := 311
  seedCap := 4724
  axisCap := 2362
  stage := 16
  order := 4
  axis := ⟨by decide,by decide,by decide,by decide,by decide +kernel⟩
  fee := 169693963519900546
  grade := by decide +kernel
  seed := by decide +kernel
  bill := by decide +kernel

#print axioms certificate
end Checkpoint.NeckRegular.Higher

end Merged_CP_NeckRegularHigher

-- merge9 module CP_NeckRescueCase
section Merged_CP_NeckRescueCase

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

namespace Checkpoint.NeckRescue
noncomputable section
open Finset Polynomial
open K1 (K I)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)
open K1_14_2 (UsesSeed)
open K1_14_2_2 (RowCaps mass)
open K1_14_2_2_2_1 (jetDegree jetDegree_le seedDegree seedDegree_le)
open Lower6960.EarlyJoinRescue (Plan)
open LightPacket (Pricing)
open LightPacketGeometry (Model Family)
open DirectionalPrice (ordinateCredit seedCredit)
open Research6966
open scoped Classical

structure CertifiedFor (s : Fin 2) (seedShift aLo aHi U : ℕ) where
  plan : Plan
  price : Pricing
  sources : plan.Sources 2329 2333
  priced : Priced price plan
  shape_eq : plan.primeShape = ⟨0,aHi,s.val+1,U⟩
  slope_eq : plan.slopeFloor = s.val+1
  degree_eq : plan.degree = aLo
  seed_eq : plan.seedFloor = seedShift+1
  floor_eq : plan.physicalFloor = aLo*128738-(s.val+1)
  gradeCap : ℕ
  seedCap : ℕ
  fee : ℕ
  grade_bound : plan.history (plan.count-1) 0 < ((gradeCap+1 : ℕ) : ℚ)
  seed_bound : plan.history (plan.count-1) 1 < ((seedCap+1 : ℕ) : ℚ)
  closes : price.fee + (ordinateCredit-price.retainedCredit 0)*gradeCap +
    (seedCredit-(price.retainedCredit 1+price.retainedCredit 2))*seedCap ≤ fee

abbrev Certified := CertifiedFor 1 0
abbrev SlopeOne := CertifiedFor 0

private theorem compensate (target available n cap : ℕ) (le : n ≤ cap) :
    target*n ≤ available*n + (target-available)*cap := by
  have gap : target ≤ available+(target-available) := by omega
  exact (Nat.mul_le_mul_right n gap).trans (by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}

def marks (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)

def marked_family (F : Family M Γ) (G : Jet) : Family M (marks F G) :=
  ⟨F.scalar, fun γ hγ => F.mark γ (mem_filter.mp hγ).1, F.distinct.mono (filter_subset _ _)⟩

/-- The certified normal schedule pays actual helper roots and retains the
native projection of the surviving parents passing the shared terminal bank. -/
theorem CertifiedFor.cover {s : Fin 2} {seedShift aLo aHi U : ℕ} (C : CertifiedFor s seedShift aLo aHi U) (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2329 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2333)
    (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = s.val+1)
    (degreeLo : aLo ≤ jetDegree G) (degreeHi : jetDegree G ≤ aHi)
    (seed : seedShift+1 ≤ seedDegree G) (seedHi : seedDegree G ≤ U) :
    ∃ P : CombinedPacket.Cover F crt (marks F G),
      P.Invoice ordinateCredit seedCredit C.fee ∧
      P.equation.natDegree ≤ C.gradeCap ∧ K1_14_4.seedDegree P.equation ≤ C.seedCap ∧
      KoalaRect.axisDegree P.equation 1 ≤ C.seedCap ∧
      ∀ q ∈ P.parents, G ∈ q.asIdeal := by
  let F' := marked_family F G
  have res' : ∀ γ ∈ marks F G, MarkResidues D (M.label γ) (F'.scalar γ) :=
    fun γ hγ => res γ (mem_filter.mp hγ).1
  have roots : ∀ γ ∈ marks F G, jetAt G (M.label γ) (F'.scalar γ) = 0 :=
    fun _ hγ => (mem_filter.mp hγ).2
  have caps : RowCaps G C.plan.primeShape := by
    rw [C.shape_eq]
    intro j i nz
    refine ⟨((jetDegree_le G aHi).mp degreeHi j i nz), ?_, (seedDegree_le G U).mp seedHi j i⟩
    change j ≤ s.val+1
    rw [← slope]
    exact le_natDegree_of_ne_zero (fun zero => nz (by simp [zero]))
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model crt prime.irreducible (by omega)
  have lower := HelperWeightCap.weight_lower phys prime.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [slope] at lower
  have physical : C.plan.physicalFloor ≤
      RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw := by
    rw [C.floor_eq, Nat.mul_comm]
    have w : 128738 ≤ 131071-M.overhead.toNat := by omega
    have bound := (Nat.mul_le_mul w degreeLo).trans lower
    omega
  have seeded : UsesSeed G := by
    unfold UsesSeed
    by_contra! none
    exact (Nat.not_le_of_lt (by omega : 0<seedDegree G)) ((seedDegree_le G 0).mpr none)
  obtain ⟨R⟩ := C.sources.run F' crt lo hi nodes res' phys prime
    (by rw [C.slope_eq,slope]) seeded caps
    (by rw [C.degree_eq]; exact degreeLo) (by rw [C.seed_eq]; exact seed) physical
  obtain ⟨P,src,active,geo,bill,bounds⟩ := cover_of_run R C.priced hi nodes res' roots
  have origin := fun q hq => (geo q hq).2
  have gradeCap : mass src 0 ≤ C.gradeCap := by
    apply Nat.le_of_lt_succ
    have h : (mass src 0 : ℚ) < ((C.gradeCap+1 : ℕ) : ℚ) := (bounds 0).trans_lt C.grade_bound
    exact_mod_cast h
  have seedCap : mass src 1 ≤ C.seedCap := by
    apply Nat.le_of_lt_succ
    have h : (mass src 1 : ℚ) < ((C.seedCap+1 : ℕ) : ℚ) := (bounds 1).trans_lt C.seed_bound
    exact_mod_cast h
  obtain ⟨dg,ds⟩ := P.measure src active origin
  have gradeUse := dg.trans gradeCap
  have seedUse := ds.trans seedCap
  have invoice := P.invoice_of_sources src active origin C.price.retainedCredit le_rfl le_rfl bill
  have go := compensate ordinateCredit (C.price.retainedCredit 0) P.equation.natDegree C.gradeCap gradeUse
  have so := compensate seedCredit (C.price.retainedCredit 1+C.price.retainedCredit 2)
    (K1_14_4.seedDegree P.equation) C.seedCap seedUse
  let Q : CombinedPacket.Cover F crt (marks F G) := P.of_subfamily (fun _ _ => rfl)
  have axis : KoalaRect.axisDegree P.equation 1 ≤ C.seedCap := (KoalaRect.axisDegree_le_iff ..).mpr fun j =>
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((K1_14_4.seedDegree_le_iff ..).mp seedUse j)
  refine ⟨Q,?_,gradeUse,seedUse,axis,fun q hq => (geo q hq).1⟩
  have fee := C.closes
  unfold CombinedPacket.Cover.Invoice CombinedPacket.discount at invoice ⊢
  change P.paid.card + (ordinateCredit*P.equation.natDegree + seedCredit*K1_14_4.seedDegree P.equation) ≤ C.fee
  omega

#print axioms CertifiedFor.cover
end
end Checkpoint.NeckRescue

end Merged_CP_NeckRescueCase
