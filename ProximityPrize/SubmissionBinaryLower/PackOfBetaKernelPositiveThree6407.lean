import ProximityPrize.SubmissionBinaryLower.PackOfBetaSmall42
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBeta6407

-- Source unit BetaKernelJ0PoleLedger.lean
section UnitOfBetaKernelJ0PoleLedger
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
















end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end UnitOfBetaKernelJ0PoleLedger

-- Source unit BetaKernelPositiveThree6407.lean
section UnitOfBetaKernelPositiveThree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6401Params B6407NativePlace B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5400

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : Fld[X]}

private noncomputable def nativeThree (D : KerD45Data) : Finset I :=
  Finset.univ.filter fun i => 3≤ D.k i

private theorem nativeThree_card (D : KerD45Data) : (nativeThree D).card=D.n3 := by
  unfold nativeThree KerD45Data.n3
  refine congrArg (Finset.card : Finset I→ℕ) ?_
  apply Finset.ext
  intro i
  constructor <;> intro h <;> exact Finset.mem_filter.mpr (Finset.mem_filter.mp h)

open scoped Classical

/-- At an order-three native site the leading spatial root is simple
and the actual rational beta factor has a zero. -/
theorem native_positive_at_three (data : NativeFlatBetaData s p q r)
    (G : PlaceInputs D p q r) (i : I) (h : D.k i=3)
    (primitive : D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    nodeLeading D i=1 ∧ 0< nodeROrder data i := by
  obtain ⟨gamma,g4,form⟩ := data.rootK_form
  have gn : gamma≠0 := fun z => locator_structure.2.1 (by rw [←g4,z,zero_pow (by decide)])
  have ge : planeMap (C gamma)≠0 := fun z => C_ne_zero.mpr gn
    (IsFractionRing.injective Fld[X] E (by simpa [planeMap] using z))
  have e := beta_order_three_rational_row i h primitive G.middle p q r data.rootK
    (planeMap (C gamma)*data.R) data.rootK_ne (mul_ne_zero ge data.R_ne)
    G.pSquare G.qSquare G.rSquare data.determinant form
  obtain ⟨a,_,rho⟩ := e
  change 0< ord (BinaryIRSProfile.domain i) (planeMap (C gamma)*data.R) at rho
  rw [ord_mul _ ge data.R_ne,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero,zero_add] at rho
  rw [ord_algebraMap] at a
  exact ⟨a,rho⟩

/-- Bounded high-root columns can supply the order-three tally only if
their leading order is at most one and their rational order is positive. -/
noncomputable def eligibleThreeRoots (data : NativeFlatBetaData s p q r) : Finset I :=
  (nodeRoots data).filter fun i => 2≤ D.k i ∧ nodeLeading D i≤1 ∧ 0< nodeROrder data i

theorem mapped_zero_off_root (data : NativeFlatBetaData s p q r) (i : I)
    (off : i∉nodeRoots data) (positive : 0< nodeROrder data i) :
    nativeDomainEmbedding i∈offRootZeros data := by
  let x := nativeDomainEmbedding i
  let u := extend (algebraMap Fld L) data.R
  have un : u≠0 := (_root_.map_ne_zero (extend (algebraMap Fld L))).mpr data.R_ne
  have pn := RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr un)
  have p : 0< ord x u := by
    change 0< ROrder data (nativeDomainEmbedding i)
    rw [node_rOrder_mapped]
    exact positive
  have lm : 0<(ratModel u).num.rootMultiplicity x := by
    rw [←pos_ord_eq_num_mult]
    omega
  apply Finset.mem_sdiff.mpr
  refine ⟨Multiset.mem_toFinset.mpr ((mem_roots pn).mpr ((rootMultiplicity_pos pn).mp lm)),?_⟩
  intro root
  have hit := (mem_betaRoots data (nativeDomainEmbedding i)).mp root
  rw [node_tau_mapped] at hit
  exact off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩)

/-- The stronger order-three row of the positive-level models. Every missing
numerator root spends a positive unrepresented zero. Every bounded high
numerator root counted here has the stronger true column shape. -/
theorem native_three_eligible_tally (data : NativeFlatBetaData s p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i,D.k i≤3)
    (prim : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    (D.n3:ℤ)≤(∑ x∈offRootZeros data,ROrder data x)+(eligibleThreeRoots data).card := by
  let three := nativeThree D
  let on := three.filter fun i => i∈nodeRoots data
  let off := three.filter fun i => i∉nodeRoots data
  have counts : on.card+off.card=three.card := Finset.card_filter_add_card_filter_not
    (s:=three) (fun i => i∈nodeRoots data)
  have th : three.card=D.n3 := nativeThree_card D
  have k_of_mem (i : I) (hi : i∈three) : D.k i=3 :=
    Nat.le_antisymm (cap i) (Finset.mem_filter.mp hi).2
  have onB : on.card≤(eligibleThreeRoots data).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨ht,hr⟩ := Finset.mem_filter.mp hi
    have k := k_of_mem i ht
    obtain ⟨al,rp⟩ := native_positive_at_three data G i k (prim i k)
    exact Finset.mem_filter.mpr ⟨hr,by omega,al.le,rp⟩
  have contained : off.map nativeDomainEmbedding⊆offRootZeros data := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨ht,hr⟩ := Finset.mem_filter.mp hi
    have k := k_of_mem i ht
    exact mapped_zero_off_root data i hr (native_positive_at_three data G i k (prim i k)).2
  have cardB : (off.card:ℤ)≤∑ x∈offRootZeros data,ROrder data x := by
    have pos (x : L) (hx : x∈off.map nativeDomainEmbedding) : (1:ℤ)≤ ROrder data x := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      have k := k_of_mem i (Finset.mem_filter.mp hi).1
      have rp := (native_positive_at_three data G i k (prim i k)).2
      rw [node_rOrder_mapped]
      omega
    have lo := Finset.sum_le_sum pos
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_map] at lo
    refine lo.trans (Finset.sum_le_sum_of_subset_of_nonneg contained ?_)
    intro x hx _
    have ne : extend (algebraMap Fld L) data.R≠0 :=
      (_root_.map_ne_zero (extend (algebraMap Fld L))).mpr data.R_ne
    have nn := RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr ne)
    have h := (rootMultiplicity_pos nn).mpr
      ((mem_roots nn).mp (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1))
    rw [←pos_ord_eq_num_mult] at h
    change 0<(ROrder data x).toNat at h
    omega
  have onI : (on.card:ℤ)≤(eligibleThreeRoots data).card := by exact_mod_cast onB
  have hh : (on.card:ℤ)+off.card=(D.n3:ℤ) := by exact_mod_cast counts.trans th
  omega

/-- Passing to bounded palette columns preserves the strengthened tally.
The aggregate buckets need only cover the remaining high roots. -/
theorem native_three_packed_tally (data : NativeFlatBetaData s p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i,D.k i≤3)
    (prim : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (bounded aggregate : Finset I) (leading rho : I→ℤ)
    (cover : eligibleThreeRoots data⊆bounded∪aggregate)
    (column : ∀ i∈bounded, leading i≤ nodeLeading D i ∧ rho i=nodeROrder data i) :
    (D.n3:ℤ)≤(∑ x∈offRootZeros data,ROrder data x)+
      (bounded.filter fun i => leading i≤1 ∧ 0< rho i).card+aggregate.card := by
  let counted := bounded.filter fun i => leading i≤1 ∧ 0< rho i
  have sub : eligibleThreeRoots data⊆counted∪aggregate := by
    intro i hi
    rcases Finset.mem_union.mp (cover hi) with hb | ha
    · have h := (Finset.mem_filter.mp hi).2
      have ch := column i hb
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,ch.1.trans h.2.1,ch.2.symm ▸ h.2.2⟩)
    · exact Finset.mem_union_right _ ha
  have b : (eligibleThreeRoots data).card≤ counted.card+aggregate.card :=
    (Finset.card_le_card sub).trans (Finset.card_union_le counted aggregate)
  have z := native_three_eligible_tally data G cap prim
  have bi : ((eligibleThreeRoots data).card:ℤ)≤ counted.card+aggregate.card := by exact_mod_cast b
  change (D.n3:ℤ)≤_+counted.card+aggregate.card
  omega

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end UnitOfBetaKernelPositiveThree6407
