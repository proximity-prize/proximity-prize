import ProximityPrize.SubmissionBinaryLower.GroupOfBetaKernelNativeFrobenius
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBeta6407
import ProximityPrize.SubmissionBinaryLower.BetaKTwo43
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNativeBudgets6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceOddDegree6407
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearFast6407
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.FourthJoin47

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

noncomputable def offRootPoles (data : NativeFlatBetaData S p q r) : Finset L :=
  (ratModel (extend jK data.R)).denom.roots.toFinset \ betaRoots data

theorem mem_off_root_poles (data : NativeFlatBetaData S p q r) (x : L) :
    x∈offRootPoles data ↔ tauOrder data x=0 ∧ ROrder data x<0 := by
  let R := extend jK data.R
  have non : 0≤tauOrder data x := by unfold tauOrder; exact Int.natCast_nonneg _
  have t : x∉betaRoots data ↔ tauOrder data x=0 := by
    rw [mem_betaRoots]
    omega
  have p : x∈(ratModel R).denom.roots.toFinset ↔ ROrder data x<0 := by
    rw [Multiset.mem_toFinset,mem_roots (ratModel R).denom_ne_zero,
      ←rootMultiplicity_pos (ratModel R).denom_ne_zero,←neg_ord_eq_denom_mult]
    change 0<(-ROrder data x).toNat ↔ _
    omega
  rw [offRootPoles,Finset.mem_sdiff]
  change (x ∈ (ratModel R).denom.roots.toFinset ∧ x ∉ betaRoots data) ↔ _
  rw [p,t]
  exact and_comm

theorem off_root_zeros_nonnegative (data : NativeFlatBetaData S p q r) :
    0≤∑ x∈offRootZeros data,ROrder data x := by
  apply Finset.sum_nonneg
  intro x hx
  let R := extend jK data.R
  have ne : R≠0 := (_root_.map_ne_zero (extend jK)).mpr data.R_ne
  have nn := RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr ne)
  have h := (rootMultiplicity_pos nn).mpr
    ((mem_roots nn).mp (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1))
  rw [←pos_ord_eq_num_mult] at h
  change 0<(ROrder data x).toNat at h
  omega

theorem rho_exact_divisor (data : NativeFlatBetaData S p q r) :
    spatialDegree data.R =
      (∑ x∈betaRoots data,ROrder data x)+(∑ x∈offRootZeros data,ROrder data x)+
        ∑ x∈offRootPoles data,ROrder data x := by
  let R := extend jK data.R
  let s := betaRoots data ∪ offRootZeros data ∪ offRootPoles data
  have hn : (ratModel R).num.roots.toFinset⊆s := by
    intro x hx
    apply Finset.mem_union.mpr
    left
    by_cases h : x∈betaRoots data
    · exact Finset.mem_union.mpr (Or.inl h)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx,h⟩))
  have hd : (ratModel R).denom.roots.toFinset⊆s := by
    intro x hx
    apply Finset.mem_union.mpr
    by_cases h : x∈betaRoots data
    · exact Or.inl (Finset.mem_union.mpr (Or.inl h))
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  have disj₁ : Disjoint (betaRoots data) (offRootZeros data) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    exact (Finset.mem_sdiff.mp h).2 hx
  have disj₂ : Disjoint (betaRoots data∪offRootZeros data) (offRootPoles data) := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_sdiff.mp hp).2 hx
    · have nR : R≠0 := (_root_.map_ne_zero (extend jK)).mpr data.R_ne
      have nz := RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr nR)
      have h := (rootMultiplicity_pos nz).mpr
        ((mem_roots nz).mp (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1))
      rw [←pos_ord_eq_num_mult] at h
      have pole := ((mem_off_root_poles data x).mp hp).2
      change 0<(ROrder data x).toNat at h
      omega
  have degree := sum_ord_eq_intDegree R s hn hd
  change (∑ x∈s,ROrder data x)=spatialDegree (extend jK data.R) at degree
  rw [spatialDegree_extend jK _ data.R_ne] at degree
  rw [show s=betaRoots data∪offRootZeros data∪offRootPoles data by rfl,
    Finset.sum_union disj₂,Finset.sum_union disj₁] at degree
  exact degree.symm

theorem off_root_poles_partition (data : NativeFlatBetaData S p q r) :
    offRootPoles data =
      (exteriorPoles data true∪exteriorPoles data false)∪
        ((nodePoles data true).map nativeDomainEmbedding∪(nodePoles data false).map nativeDomainEmbedding) := by
  ext x
  simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_map,exteriorPoles,nodePoles,
    Finset.mem_univ,true_and]
  constructor
  · intro hx
    obtain ⟨zero,pole⟩ := (mem_off_root_poles data x).mp hx
    by_cases outside : Outside x
    · have h := (Finset.mem_sdiff.mp hx).1
      by_cases small : -12≤ROrder data x
      · exact Or.inl (Or.inl ⟨h,outside,zero,decide_eq_true small⟩)
      · exact Or.inl (Or.inr ⟨h,outside,zero,decide_eq_false small⟩)
    · unfold Outside at outside
      push_neg at outside
      obtain ⟨i,rfl⟩ := outside
      rw [show jK (BinaryIRSProfile.domain i)=nativeDomainEmbedding i by rfl,node_tau_mapped] at zero
      rw [show jK (BinaryIRSProfile.domain i)=nativeDomainEmbedding i by rfl,node_rOrder_mapped] at pole
      by_cases small : -12≤nodeROrder data i
      · exact Or.inr (Or.inl ⟨i,⟨zero,pole,decide_eq_true small⟩,rfl⟩)
      · exact Or.inr (Or.inr ⟨i,⟨zero,pole,decide_eq_false small⟩,rfl⟩)
  · rintro ((⟨h,out,zero,_⟩ | ⟨h,out,zero,_⟩) | (⟨i,h,rfl⟩ | ⟨i,h,rfl⟩))
    · exact Finset.mem_sdiff.mpr ⟨h,fun e => (by have := (mem_betaRoots data x).mp e; omega)⟩
    · exact Finset.mem_sdiff.mpr ⟨h,fun e => (by have := (mem_betaRoots data x).mp e; omega)⟩
    · exact (mem_off_root_poles data _).mpr ⟨(node_tau_mapped data i).trans h.1,
        (node_rOrder_mapped data i).symm ▸ h.2.1⟩
    · exact (mem_off_root_poles data _).mpr ⟨(node_tau_mapped data i).trans h.1,
        (node_rOrder_mapped data i).symm ▸ h.2.1⟩

theorem sum_off_root_poles (data : NativeFlatBetaData S p q r) (f : L → ℤ) :
    (∑ x∈offRootPoles data,f x)=
      (∑ x∈exteriorPoles data true,f x)+(∑ x∈exteriorPoles data false,f x)+
      ((∑ i∈nodePoles data true,f (nativeDomainEmbedding i))+
        ∑ i∈nodePoles data false,f (nativeDomainEmbedding i)) := by
  have ext (b : Bool) (x : L) (hx : x∈exteriorPoles data b) : Outside x :=
    (Finset.mem_filter.mp hx).2.1
  have s₁ : Disjoint (exteriorPoles data true) (exteriorPoles data false) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    have a := (Finset.mem_filter.mp h₁).2.2.2
    have b := (Finset.mem_filter.mp h₂).2.2.2
    rw [a] at b
    cases b
  have s₂ : Disjoint ((nodePoles data true).map nativeDomainEmbedding)
      ((nodePoles data false).map nativeDomainEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨k,hk,eq⟩ := Finset.mem_map.mp h₂
    have same := nativeDomainEmbedding.injective eq
    subst k
    have a := (Finset.mem_filter.mp hi).2.2.2
    have b := (Finset.mem_filter.mp hk).2.2.2
    rw [a] at b
    cases b
  have s₃ : Disjoint (exteriorPoles data true∪exteriorPoles data false)
      ((nodePoles data true).map nativeDomainEmbedding∪(nodePoles data false).map nativeDomainEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro x hx hi
    have out : Outside x := by
      rcases Finset.mem_union.mp hx with h | h
      · exact ext true _ h
      · exact ext false _ h
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
      exact out i eq
    · obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
      exact out i eq
  rw [off_root_poles_partition,Finset.sum_union s₃,Finset.sum_union s₁,Finset.sum_union s₂,
    Finset.sum_map,Finset.sum_map]

theorem sum_big_node (data : NativeFlatBetaData S p q r) (f : I → ℤ) :
    (∑ k, ∑ i∈nodeBigGroup data k,f i)=∑ i∈nodePoles data false,f i :=
  sum_palette (fun i => nodeKindIndex (D.k i)) (fun _ => f)

theorem rho_totals (data : NativeFlatBetaData S p q r)
    (ext : ExteriorRootAssignment data (exteriorRoots data))
    (node : NodeRootAssignment data (nodeRoots data))
    (esmall : ExteriorAssignment data (exteriorPoles data true))
    (nsmall : NodeAssignment data (nodePoles data true)) :
    spatialDegree data.R =
      (∑ j,(ext.totals j).ROrder)+(∑ k,∑ c,(node.totals k c).ROrder)+
      (∑ x∈offRootZeros data,ROrder data x)-
      (∑ i,(exteriorPalette i).order*(count (exteriorPoles data true) esmall.tag i:ℤ))-
      (exteriorBigTotals data).pole+
      (∑ i,NodePole.rho (nodePalette.get i).pole*(count (nodePoles data true) nsmall.tag i:ℤ))-
      (∑ k,(nodeBigTotals data k).pole) := by
  have dr := (root_totals_exact data ext node).2
  have es := esmall.budgets.2.2
  have ns := nsmall.budgets.2.2
  have nb : (∑ k,(nodeBigTotals data k).pole) = ∑ i∈nodePoles data false,-nodeROrder data i :=
    by simpa only [nodeBigTotals] using sum_big_node data (fun i => -nodeROrder data i)
  have d := rho_exact_divisor data
  rw [sum_off_root_poles] at d
  simp only [node_rOrder_mapped] at d
  dsimp only [exteriorBigTotals]
  simp only [Finset.sum_neg_distrib] at es nb ⊢
  change (∑ i,NodePole.rho (nodePalette.get i).pole*(count (nodePoles data true) nsmall.tag i:ℤ)) =
    ∑ i∈nodePoles data true,nodeROrder data i at ns
  linarith only [dr,es,ns,nb,d]

theorem leading_totals_le (data : NativeFlatBetaData S p q r)
    (ext : ExteriorRootAssignment data (exteriorRoots data))
    (node : NodeRootAssignment data (nodeRoots data))
    (esmall : ExteriorAssignment data (exteriorPoles data true))
    (nsmall : NodeAssignment data (nodePoles data true)) :
    (∑ j,(ext.totals j).leading)+(∑ k,∑ c,(node.totals k c).leading)+
      (∑ i,(exteriorPalette i).leading*(count (exteriorPoles data true) esmall.tag i:ℤ))+
      (exteriorBigTotals data).leading+
      (∑ i,(nodePalette.get i).leading*(count (nodePoles data true) nsmall.tag i:ℤ))+
      (∑ k,(nodeBigTotals data k).leading) ≤ (D.gj 2).natDegree := by
  have dr : (∑ j,(ext.totals j).leading)+(∑ k,∑ c,(node.totals k c).leading)
      = ∑ x∈betaRoots data,leadingOrder D x := by
    simp only [ExteriorRootAssignment.totals,NodeRootAssignment.totals]
    rw [ext.sum_groups (fun _ => leadingOrder D),node.sum_groups (fun _ _ => nodeLeading D),
      sum_beta_roots_split]
    simp only [node_leading_mapped]
  have es := esmall.budgets.1
  have ns := nsmall.budgets.1
  have nb : (∑ k,(nodeBigTotals data k).leading)=∑ i∈nodePoles data false,nodeLeading D i :=
    by simpa only [nodeBigTotals] using sum_big_node data (nodeLeading D)
  let all := betaRoots data∪offRootPoles data
  have disj : Disjoint (betaRoots data) (offRootPoles data) := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    exact (Finset.mem_sdiff.mp hp).2 hx
  have deg := sum_multiplicities_le_degree ((D.gj 2).map jK) all
  rw [natDegree_map_eq_of_injective (jK).injective] at deg
  have bound : (∑ x∈all,leadingOrder D x)≤(D.gj 2).natDegree := by
    simp only [leadingOrder,←Nat.cast_sum]
    exact_mod_cast deg
  rw [show all=betaRoots data∪offRootPoles data by rfl,Finset.sum_union disj,sum_off_root_poles] at bound
  simp only [node_leading_mapped] at bound
  dsimp only [exteriorBigTotals]
  change (∑ i,(nodePalette.get i).leading*(count (nodePoles data true) nsmall.tag i:ℤ)) ≤
    ∑ i∈nodePoles data true,nodeLeading D i at ns
  linarith only [dr,es,ns,nb,bound]

theorem source_count_totals_le (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (cap : ∀ i,D.k i≤4) (esmall : ExteriorAssignment data (exteriorPoles data true))
    (node : NodeRootAssignment data (nodeRoots data)) :
    (∑ i,(exteriorPalette i).sourceOrder*(count (exteriorPoles data true) esmall.tag i:ℤ))+
      (∑ k,∑ c,(node.totals k c).count)≤data.source.natDegree := by
  have es : (∑ i,(exteriorPalette i).sourceOrder*(count (exteriorPoles data true) esmall.tag i:ℤ)) =
      ∑ x∈exteriorPoles data true,sourceOrder data x := by
    rw [sum_by_palette]
    exact Finset.sum_congr rfl fun x hx => (esmall.fits x hx).2.1
  have nd : (∑ k,∑ c,(node.totals k c).count) = ∑ x∈(nodeRoots data).map nativeDomainEmbedding, sourceOrder data x := by
    have countTerm (k : Fin 3) (c : Fin 7) : (node.totals k c).count = ∑ i∈node.group k c,(1:ℤ) := by
      simp only [NodeRootAssignment.totals,Finset.sum_const,nsmul_eq_mul,mul_one]
    simp only [countTerm]
    rw [node.sum_groups (fun _ _ _ => (1:ℤ)),Finset.sum_map]
    exact Finset.sum_congr rfl fun i hi => (original_root_source_order data G cap i hi).symm
  let all := exteriorPoles data true∪(nodeRoots data).map nativeDomainEmbedding
  have disj : Disjoint (exteriorPoles data true) ((nodeRoots data).map nativeDomainEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    obtain ⟨i,_,ei⟩ := Finset.mem_map.mp hp
    exact (Finset.mem_filter.mp hx).2.1 i ei
  have deg := sum_multiplicities_le_degree (data.source.map jK) all
  rw [natDegree_map_eq_of_injective (jK).injective] at deg
  have bound : (∑ x∈all,sourceOrder data x)≤data.source.natDegree := by
    simp only [sourceOrder,←Nat.cast_sum]
    exact_mod_cast deg
  rw [es,nd,←Finset.sum_union disj]
  exact bound

def nodeKindOfIndex (k : Fin 3) : NodePole.Kind :=
  match k.val with
  | 0 => .H
  | 1 => .T
  | _ => .B

private theorem nodeKind_compatible (k : ℕ) :
    nodeKindOfIndex (nodeKindIndex k)=nodeKind k := by
  rcases k with _ | (_ | _) <;> rfl

private theorem nodeKindOfIndex_injective : Function.Injective nodeKindOfIndex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | nomatch h

/-- Original denominator roots and original poles consume distinct sites,
and the small-pole table preserves the original class of each site. -/
theorem original_count_total (data : NativeFlatBetaData S p q r)
    (node : NodeRootAssignment data (nodeRoots data)) (small : NodeAssignment data (nodePoles data true))
    (k : Fin 3) :
    (∑ c,(node.totals k c).count)+
      (∑ i, (if (nodePalette.get i).kind=nodeKindOfIndex k then (1:ℤ) else 0)*
        (count (nodePoles data true) small.tag i:ℤ))+(nodeBigTotals data k).count ≤
      ((Finset.univ : Finset I).filter fun i => nodeKindIndex (D.k i)=k).card := by
  let root := (nodeRoots data).filter fun i => nodeKindIndex (D.k i)=k
  let near := (nodePoles data true).filter fun i => nodeKindIndex (D.k i)=k
  let far := nodeBigGroup data k
  let all := (Finset.univ : Finset I).filter fun i => nodeKindIndex (D.k i)=k
  have A : (∑ c,(node.totals k c).count) = root.card := by
    have countTerm (c : Fin 7) : (node.totals k c).count=∑ i∈node.group k c,(1:ℤ) := by
      simp only [NodeRootAssignment.totals,Finset.sum_const,nsmul_eq_mul,mul_one]
    simp only [countTerm]
    have hh := sum_palette (s:=root) node.tag (fun _ _ => (1:ℤ))
    simpa only [root,NodeRootAssignment.group,Finset.filter_filter,Finset.sum_const,nsmul_eq_mul,mul_one] using hh
  have B : (∑ i, (if (nodePalette.get i).kind=nodeKindOfIndex k then (1:ℤ) else 0)*
      (count (nodePoles data true) small.tag i:ℤ)) = near.card := by
    rw [sum_by_palette]
    have eq (i : I) (hi : i∈nodePoles data true) :
        (if (nodePalette.get (small.tag i)).kind=nodeKindOfIndex k then (1:ℤ) else 0) =
          if nodeKindIndex (D.k i)=k then 1 else 0 := by
      rw [(small.fits i hi).1,←nodeKind_compatible]
      by_cases same : nodeKindIndex (D.k i)=k
      · simp only [same,ite_eq_left rfl]
      · rw [ite_eq_right (fun h => same (nodeKindOfIndex_injective h)),ite_eq_right same]
    rw [Finset.sum_congr rfl eq]
    simp only [near,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,mul_one,mul_zero,add_zero]
  have C : (nodeBigTotals data k).count=far.card := rfl
  have disj : Disjoint root near := by
    apply Finset.disjoint_left.mpr
    intro i hr hn
    have r := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    have n := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.1
    omega
  have disj' : Disjoint (root∪near) far := by
    apply Finset.disjoint_left.mpr
    intro i hr hf
    obtain ⟨zero,neg,big⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    rcases Finset.mem_union.mp hr with hr | hn
    · have positive := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      omega
    · have small := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.2.2
      rw [small] at big
      cases big
  have sub : root∪near∪far⊆all := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hi with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_filter.mp h).2
      · exact (Finset.mem_filter.mp h).2
    · exact (Finset.mem_filter.mp h).2
  have e := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj',Finset.card_union_of_disjoint disj] at e
  rw [A,B,C]
  exact_mod_cast e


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
  Finset.univ.filter fun i => 3≤D.k i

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
    nodeLeading D i=1 ∧ 0<nodeROrder data i := by
  obtain ⟨gamma,g4,form⟩ := data.rootK_form
  have gn : gamma≠0 := fun z => locator_structure.2.1 (by rw [←g4,z,zero_pow (by decide)])
  have ge : planeMap (C gamma)≠0 := fun z => C_ne_zero.mpr gn
    (IsFractionRing.injective Fld[X] E (by simpa [planeMap] using z))
  have e := beta_order_three_rational_row i h primitive G.middle p q r data.rootK
    (planeMap (C gamma)*data.R) data.rootK_ne (mul_ne_zero ge data.R_ne)
    G.pSquare G.qSquare G.rSquare data.determinant form
  obtain ⟨a,_,rho⟩ := e
  change 0<ord (BinaryIRSProfile.domain i) (planeMap (C gamma)*data.R) at rho
  rw [ord_mul _ ge data.R_ne,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero,zero_add] at rho
  rw [ord_algebraMap] at a
  exact ⟨a,rho⟩

/-- Bounded high-root columns can supply the order-three tally only if
their leading order is at most one and their rational order is positive. -/
noncomputable def eligibleThreeRoots (data : NativeFlatBetaData s p q r) : Finset I :=
  (nodeRoots data).filter fun i => 2≤D.k i ∧ nodeLeading D i≤1 ∧ 0<nodeROrder data i

theorem mapped_zero_off_root (data : NativeFlatBetaData s p q r) (i : I)
    (off : i∉nodeRoots data) (positive : 0<nodeROrder data i) :
    nativeDomainEmbedding i∈offRootZeros data := by
  let x := nativeDomainEmbedding i
  let u := extend (algebraMap Fld L) data.R
  have un : u≠0 := (_root_.map_ne_zero (extend (algebraMap Fld L))).mpr data.R_ne
  have pn := RatFunc.num_ne_zero ((_root_.map_ne_zero ratModel).mpr un)
  have p : 0<ord x u := by
    change 0<ROrder data (nativeDomainEmbedding i)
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
    have pos (x : L) (hx : x∈off.map nativeDomainEmbedding) : (1:ℤ)≤ROrder data x := by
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
    (column : ∀ i∈bounded, leading i≤nodeLeading D i ∧ rho i=nodeROrder data i) :
    (D.n3:ℤ)≤(∑ x∈offRootZeros data,ROrder data x)+
      (bounded.filter fun i => leading i≤1 ∧ 0<rho i).card+aggregate.card := by
  let counted := bounded.filter fun i => leading i≤1 ∧ 0<rho i
  have sub : eligibleThreeRoots data⊆counted∪aggregate := by
    intro i hi
    rcases Finset.mem_union.mp (cover hi) with hb | ha
    · have h := (Finset.mem_filter.mp hi).2
      have ch := column i hb
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,ch.1.trans h.2.1,ch.2.symm ▸ h.2.2⟩)
    · exact Finset.mem_union_right _ ha
  have b : (eligibleThreeRoots data).card≤counted.card+aggregate.card :=
    (Finset.card_le_card sub).trans (Finset.card_union_le counted aggregate)
  have z := native_three_eligible_tally data G cap prim
  have bi : ((eligibleThreeRoots data).card:ℤ)≤counted.card+aggregate.card := by exact_mod_cast b
  change (D.n3:ℤ)≤_+counted.card+aggregate.card
  omega

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
end UnitOfBetaKernelPositiveThree6407

-- Source unit BetaDirectInequalities6430.lean
section UnitOfBetaDirectInequalities6430
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
open BetaKernel.NativeTypes
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation "jK" => algebraMap Fld L

/-! ### Section 1: Strengthened `k = 3` node orders from raw `cp` / `cr` contacts -/

private theorem determinant_node_bounds_local (k : ℕ) (a H ρ τ yₙ θ γ m p : ℤ)
    (an : 0 ≤ a) (Hn : -1 ≤ H) (Hhigh : 2 ≤ k → 0 ≤ H) (τn : 0 ≤ τ)
    (yn : yₙ = (if 0 < τ then 1 else 0)) (det : γ = a + 2 * ρ)
    (p_lower : m + betaContactConstant k ≤ 2 * p)
    (w_lower : 5 * m + betaWronskianConstant k ≤ 2 * θ)
    (tri : min (θ - m) p ≤ 1 + γ)
    (unique : a + 3 + yₙ + 4 * ρ - 8 * τ < a - 4 * m →
      a + 3 + yₙ + 4 * ρ - 8 * τ < 1 + H - 2 * m →
      betaContactConstant k ≤ a + 3 + yₙ + 4 * ρ - 8 * τ) :
    (1 ≤ k → 0 ≤ γ) ∧ -1 ≤ γ ∧ (0 ≤ m → m ≤ 2 * γ + 2 - betaContactConstant k) := by
  have e : betaContactConstant k ≤ betaWronskianConstant k := by
    simp only [betaContactConstant, betaWronskianConstant]
    split_ifs <;> omega
  have nonneg_m (hm : 0 ≤ m) : m ≤ 2 * γ + 2 - betaContactConstant k := by omega
  have neg_m (hm : m < 0) : betaContactConstant k ≤ a + 3 + yₙ + 4 * ρ - 8 * τ := by
    have cA : betaContactConstant k ≤ a - 4 * m := by
      unfold betaContactConstant
      split_ifs <;> omega
    have cB : betaContactConstant k ≤ 1 + H - 2 * m := by
      unfold betaContactConstant
      split_ifs with hi pos
      · have := Hhigh hi; omega
      · omega
      · omega
    by_contra! low
    have := unique (by omega) (by omega)
    omega
  refine ⟨?_, ?_, nonneg_m⟩
  · intro hk
    by_cases hm : 0 ≤ m
    · have h := nonneg_m hm
      unfold betaContactConstant at h
      split_ifs at h <;> omega
    · have h := neg_m (by omega)
      unfold betaContactConstant at h
      split_ifs at h <;> split_ifs at yn <;> omega
  · by_cases hm : 0 ≤ m
    · have h := nonneg_m hm
      unfold betaContactConstant at h
      split_ifs at h <;> omega
    · have h := neg_m (by omega)
      unfold betaContactConstant at h
      split_ifs at h <;> split_ifs at yn <;> omega

private theorem min_half_le {m c p θ γ : ℤ} (hp : m + c ≤ 2 * p) (ht : min (θ - m) p ≤ 1 + γ) :
    min ((m + c + 1) / 2) (θ - m) ≤ 1 + γ := by
  omega

/-- Strengthened local node orders attached to genuine flat beta data.
Retains the raw `cp, cr` bounds from `native_mixed_wronskian_contacts` with the
same flat lift `liftY`, giving `2 ≤ H` and `m ≤ 2 * γ - 5` when `k = 3`, `a = 1`, `0 ≤ m`. -/
theorem native_beta_node_orders_k3 {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : Fld[X]} (B : NativeFlatBetaData S p q r) (i : I) (small : D.k i ≤ 4)
    (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative) :
    let x := BinaryIRSProfile.domain i
    ∃ liftY : Fld[X], liftY.derivative = 0 ∧ (X - C x) ^ 8 ∣ liftY - C (D.y i) ∧
      planeValue S + planeMap liftY ≠ 0 ∧
      BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity x)
        (ord x (planeMap (D.gj 1) / planeMap Ndom))
        (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x)
        (q.rootMultiplicity x) (ord x B.rootK) (-ord x (planeValue S + planeMap liftY)) ∧
      (D.k i = 3 → 2 ≤ ord x (planeMap (D.gj 1) / planeMap Ndom)) ∧
      (D.k i = 3 → ((D.gj 2).rootMultiplicity x : ℤ) = 1 →
        0 ≤ -ord x (planeValue S + planeMap liftY) →
        -ord x (planeValue S + planeMap liftY) ≤ 2 * ord x B.rootK - 5) := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let M := Ndom
  let k := D.k i
  let δ := S.p.comp (X ^ 2)
  have nz (P : Fld[X]) (hn : P ≠ 0) : planeMap P ≠ 0 :=
    fun y => hn ((IsFractionRing.injective Fld[X] E) (by simpa using y))
  have an := D.g2_ne_zero
  have md := locator_structure.1
  have lc := locator_structure.2.1
  have mder : M.derivative ≠ 0 := by rw [md]; exact C_ne_zero.mpr lc
  have mn : M ≠ 0 := fun y => mder (by rw [y, derivative_zero])
  have mOrder : M.rootMultiplicity x = 1 := by
    have h := (rootMultiplicity_pos mn).mpr (locator_root i)
    have u := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero M x mder
    rw [md, rootMultiplicity_C] at u
    change 0 < M.rootMultiplicity x at h
    omega
  have ordM : ord x (planeMap M) = 1 := by rw [ord_algebraMap, mOrder, Nat.cast_one]
  let v := planeValue S
  obtain ⟨liftY, flat, jets, Ve, he, pne, rne⟩ := exists_flat_quartic_lift x (D.y i)
    (planeMap a) (planeMap b) (planeMap c) (planeMap p) (planeMap q) (planeMap r) v
    (nz _ an) (nz _ qn)
  let V := v + planeMap liftY
  change V ≠ 0 at Ve
  let U := S.R + δ * liftY
  let h := D.f1.eval liftY
  let P := p + q * liftY
  let rr := r + q * liftY ^ 2
  have hf : h = a * liftY ^ 4 + b * liftY ^ 2 + c := by
    unfold h
    rw [D.f1_eq_sum, Fin.sum_univ_three]
    simp [eval_add, eval_mul, eval_pow, eval_X, eval_C, a, b, c]
    ring
  have hn : h ≠ 0 := fun y =>
    he (by simpa only [hf, map_add, map_mul, map_pow, map_zero] using congrArg planeMap y)
  have pn : P ≠ 0 := fun y =>
    pne (by simpa only [P, map_add, map_mul, map_zero] using congrArg planeMap y)
  have rn : rr ≠ 0 := fun y =>
    rne (by simpa only [rr, map_add, map_mul, map_pow, map_zero] using congrArg planeMap y)
  have dn : δ ≠ 0 := fun y => S.hp ((comp_X_sq_eq_zero_iff _).mp y)
  have Vq : V = planeMap U / planeMap δ := by
    have := nz _ dn
    unfold V U v planeValue
    simp only [map_add, map_mul]
    change planeMap S.R / planeMap δ + planeMap liftY = _
    field_simp
  have un : U ≠ 0 := fun y => Ve (by rw [Vq, y, map_zero, zero_div])
  obtain ⟨cp, cr⟩ := native_mixed_wronskian_contacts S i small p q r liftY flat jets un p2 q2 r2 pn rn
  let m := -ord x V
  let aa := (a.rootMultiplicity x : ℤ)
  let H := ord x (planeMap b / planeMap M)
  let ρ := ord x B.R
  let τ := (B.d.rootMultiplicity x : ℤ)
  let yₙ := (B.source.rootMultiplicity x : ℤ)
  let θ := (q.rootMultiplicity x : ℤ)
  let γ := ord x B.rootK
  have Hform : H = (b.rootMultiplicity x : ℤ) - 1 := by
    unfold H
    rw [ord_fraction x bn mn, mOrder, Nat.cast_one]
  have hC := (le_rootMultiplicity_iff hn).mpr (native_horizontal_slope_contact_flat_lift i small liftY jets)
  have hB := (le_rootMultiplicity_iff bn).mpr (native_middle_contact (D := D) i)
  change 2 * k - 1 ≤ h.rootMultiplicity x at hC
  change 2 * k - 3 ≤ b.rootMultiplicity x at hB
  have Hhigh : 2 ≤ k → 0 ≤ H := by rw [Hform]; omega
  have Hthree : k = 3 → 2 ≤ H := by rw [Hform]; omega
  have c0 : betaContactConstant k ≤ (h.rootMultiplicity x : ℤ) := by
    unfold betaContactConstant
    split_ifs <;> omega
  have rform : planeMap rr = planeMap q * V ^ 2 := by
    simp only [rr, V, map_add, map_mul, map_pow, add_pow_char _ _ 2]
    rw [B.centre]
    dsimp only [v]
    ring
  have ordR := congrArg (ord x) rform
  rw [ord_algebraMap, ord_mul _ (nz _ qn) (pow_ne_zero 2 Ve), ord_pow _ Ve, ord_algebraMap] at ordR
  have ordR' : (rr.rootMultiplicity x : ℤ) = θ - 2 * m := by
    rw [ordR]
    dsimp only [θ, m]
    ring
  have cp' : min (aa + 2 * (k : ℤ)) ((h.rootMultiplicity x : ℤ) + max 0 (2 * (k : ℤ) - 4)) ≤
      2 * (P.rootMultiplicity x : ℤ) - m := by
    change min (aa + 2 * (k : ℤ)) ((h.rootMultiplicity x : ℤ) + max 0 (2 * (k : ℤ) - 4)) ≤
      2 * (P.rootMultiplicity x : ℤ) + ord x V at cp
    dsimp only [m]; omega
  have cr' : min ((b.rootMultiplicity x : ℤ) + 2 * (k : ℤ))
      ((h.rootMultiplicity x : ℤ) + max 0 (2 * (k : ℤ) - 2)) ≤ 2 * θ - 5 * m := by
    change min ((b.rootMultiplicity x : ℤ) + 2 * (k : ℤ))
      ((h.rootMultiplicity x : ℤ) + max 0 (2 * (k : ℤ) - 2)) ≤
      2 * (rr.rootMultiplicity x : ℤ) + ord x V at cr
    rw [ordR'] at cr
    dsimp only [m] at cr ⊢
    omega
  have pContact : m + betaContactConstant k ≤ 2 * (P.rootMultiplicity x : ℤ) := by
    unfold betaContactConstant
    split_ifs <;> omega
  have rContact : 5 * m + betaWronskianConstant k ≤ 2 * θ := by
    unfold betaWronskianConstant
    split_ifs <;> omega
  have shiftDet : (planeMap P) ^ 2 + planeMap q * planeMap rr = (planeMap M) ^ 2 * B.rootK ^ 2 := by
    simp only [P, rr, map_add, map_mul, map_pow, add_pow_char _ _ 2, mul_pow]
    linear_combination B.determinant +
      CharTwo.two_eq_zero (R := E) * (planeMap q) ^ 2 * (planeMap liftY) ^ 2
  have knLine : planeMap q * V + planeMap P = planeMap M * B.rootK := by
    rw [rform] at shiftDet
    have eq : (planeMap q * V + planeMap P) ^ 2 = (planeMap M * B.rootK) ^ 2 := by
      rw [add_pow_char _ _ 2, mul_pow, mul_pow]
      linear_combination shiftDet
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun z => z.trans (CharTwo.neg_eq _))
  have tri := (ord_triangle_of_add x (mul_ne_zero (nz _ qn) Ve) (nz _ pn)
    (mul_ne_zero (nz _ mn) B.rootK_ne) knLine).1
  rw [ord_mul _ (nz _ qn) Ve, ord_mul _ (nz _ mn) B.rootK_ne, ordM,
    ord_algebraMap, ord_algebraMap] at tri
  have tri' : min (θ - m) (P.rootMultiplicity x : ℤ) ≤ 1 + γ := by
    dsimp only [θ, m, γ]
    omega
  have k3Pole : k = 3 → aa = 1 → 0 ≤ m → m ≤ 2 * γ - 5 := by
    intro hk ha hm
    have hC5 : (5 : ℤ) ≤ (h.rootMultiplicity x : ℤ) := by omega
    have hB3 : (3 : ℤ) ≤ (b.rootMultiplicity x : ℤ) := by omega
    have hp7 : m + 7 ≤ 2 * (P.rootMultiplicity x : ℤ) := by omega
    have hr9 : 5 * m + 9 ≤ 2 * θ := by omega
    omega
  obtain ⟨gc, gc4, rootForm⟩ := B.rootK_form
  have gcne : gc ≠ 0 := fun z => lc (by rw [← gc4, z, zero_pow (by decide)])
  have gammaEq : γ = aa + 2 * ρ := by
    unfold γ
    rw [rootForm,
      ord_mul _ (nz _ an) (pow_ne_zero 2 (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne)),
      ord_pow _ (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne),
      ord_mul _ (nz _ (C_ne_zero.mpr gcne)) B.R_ne,
      ord_algebraMap, ord_algebraMap, rootMultiplicity_C]
    simp only [aa, a, ρ, Nat.cast_zero, Nat.cast_ofNat, zero_add]
  have srcEq : yₙ = (if 0 < τ then 1 else 0) := by
    have cl := beta_source_root_classification M B.d B.e B.source (Ndom.coeff 1) lc B.coprime
      B.source_form B.source_derivative x
    by_cases hd : B.d.eval x = 0
    · have pos := (rootMultiplicity_pos B.d_ne).mpr hd
      have vv := ((cl.1 hd).2.2 (locator_root i))
      have tpos : 0 < τ := by
        change (0 : ℤ) < (B.d.rootMultiplicity x : ℤ)
        exact_mod_cast pos
      have y₁ : yₙ = 1 := by change ((B.source.rootMultiplicity x) : ℤ) = 1; rw [vv, Nat.cast_one]
      rw [y₁, ite_eq_left tpos]
    · have ev : B.source.eval x ≠ 0 := by
        rw [B.source_form, eval_add, eval_mul, eval_pow, eval_pow, locator_root i, zero_mul, zero_add]
        exact pow_ne_zero 8 hd
      have t0 : τ = 0 := by
        change ((B.d.rootMultiplicity x) : ℤ) = 0; rw [rootMultiplicity_eq_zero hd, Nat.cast_zero]
      have y₀ : yₙ = 0 := by
        change ((B.source.rootMultiplicity x) : ℤ) = 0; rw [rootMultiplicity_eq_zero ev, Nat.cast_zero]
      rw [y₀, ite_eq_right (by omega)]
  have srcNe : B.source ≠ 0 := by
    intro z
    have d := B.source_derivative
    rw [z, derivative_zero] at d
    exact mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero 8 B.e_ne) d.symm
  let f₁ := rationalOdd (nativeBetaCoefficient D) / (planeMap B.e) ^ 4
  have f₁n : f₁ ≠ 0 := div_ne_zero B.odd_ne (pow_ne_zero 4 (nz _ B.e_ne))
  have f₁ord := congrArg (ord x) B.wronskian_form
  change ord x (planeMap q) = ord x (f₁ * (planeMap B.d) ^ 4) at f₁ord
  rw [ord_mul _ f₁n (pow_ne_zero 4 (nz _ B.d_ne)), ord_pow _ (nz _ B.d_ne),
    ord_algebraMap, ord_algebraMap] at f₁ord
  have fb : nativeBetaCoefficient D = planeMap a * (planeMap b / planeMap M) := by
    unfold nativeBetaCoefficient a b M
    rw [map_mul, mul_div_assoc]
  have ff := congrArg (ord x) B.coefficient_form
  change ord x (planeMap (C (Ndom.coeff 1)) * nativeBetaCoefficient D) =
    ord x (f₁ ^ 2 * planeMap B.source) at ff
  rw [fb, ord_mul _ (nz _ (C_ne_zero.mpr lc)) (mul_ne_zero (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn))),
    ord_mul _ (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn)), ord_mul _ (pow_ne_zero 2 f₁n) (nz _ srcNe),
    ord_pow _ f₁n, ord_algebraMap, rootMultiplicity_C, ord_algebraMap, ord_algebraMap] at ff
  have orderSum : 2 * θ = aa + H - yₙ + 8 * τ := by
    norm_num only [Nat.cast_ofNat] at f₁ord ff
    change θ = ord x f₁ + 4 * τ at f₁ord
    change 0 + (aa + H) = 2 * ord x f₁ + yₙ at ff
    omega
  let A₁ := planeMap a * V ^ 4
  let A₂ := planeMap b * V ^ 2
  let A₃ := planeMap a * (planeMap M) ^ 3 * planeMap B.source * B.R ^ 4 / (planeMap B.d) ^ 8
  have A₁n : A₁ ≠ 0 := mul_ne_zero (nz _ an) (pow_ne_zero 4 Ve)
  have A₂n : A₂ ≠ 0 := mul_ne_zero (nz _ bn) (pow_ne_zero 2 Ve)
  have A₃n : A₃ ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe))
      (pow_ne_zero 4 B.R_ne))
    (pow_ne_zero 8 (nz _ B.d_ne))
  have sum : planeMap h = A₁ + A₂ + A₃ := by
    simp only [hf, map_add, map_mul, map_pow]
    rw [B.quartic_value]
    unfold A₁ A₂ A₃
    rw [show V ^ 4 = v ^ 4 + (planeMap liftY) ^ 4 from add_pow_char_pow v (planeMap liftY) 2 2,
      show V ^ 2 = v ^ 2 + (planeMap liftY) ^ 2 from add_pow_char v (planeMap liftY) 2]
    dsimp only [a, b, M, v]
    ring
  have aone : ord x A₁ = aa - 4 * m := by
    unfold A₁
    rw [ord_mul _ (nz _ an) (pow_ne_zero 4 Ve), ord_pow _ Ve, ord_algebraMap]
    dsimp only [aa, m]
    ring
  have atwo : ord x A₂ = 1 + H - 2 * m := by
    unfold A₂
    rw [ord_mul _ (nz _ bn) (pow_ne_zero 2 Ve), ord_pow _ Ve, ord_algebraMap, Hform]
    dsimp only [m]
    ring
  have athree : ord x A₃ = aa + 3 + yₙ + 4 * ρ - 8 * τ := by
    unfold A₃
    rw [ord_div _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn)))
        (nz _ srcNe)) (pow_ne_zero 4 B.R_ne)) (pow_ne_zero 8 (nz _ B.d_ne)),
      ord_mul _ (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe))
        (pow_ne_zero 4 B.R_ne),
      ord_mul _ (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe),
      ord_mul _ (nz _ an) (pow_ne_zero 3 (nz _ mn)),
      ord_pow _ (nz _ mn), ord_pow _ B.R_ne, ord_pow _ (nz _ B.d_ne),
      ordM, ord_algebraMap, ord_algebraMap, ord_algebraMap]
    dsimp only [aa, yₙ, ρ, τ]
    ring
  have low (u : ℤ) (low : betaUniqueMinimum u (aa - 4 * m) (1 + H - 2 * m) (aa + 3 + yₙ + 4 * ρ - 8 * τ)) :
      ord x (planeMap h) = u := by
    rw [← aone, ← atwo, ← athree] at low
    rcases low with ⟨rfl, e₁, e₂⟩ | ⟨rfl, e₁, e₂⟩ | ⟨rfl, e₁, e₂⟩
    · rw [sum, ord_sum_three_unique_least x A₁n A₂n A₃n e₁ e₂]
    · rw [sum, add_comm A₁ A₂, ord_sum_three_unique_least x A₂n A₁n A₃n e₁ e₂]
    · rw [sum, show A₁ + A₂ + A₃ = A₃ + A₁ + A₂ by ring, ord_sum_three_unique_least x A₃n A₁n A₂n e₁ e₂]
  have deriv (P : Fld[X]) (Pn : P ≠ 0) (n : ℕ) (divides : (X - C x) ^ n * δ ∣ (P * U).derivative)
      (odd : (ord x (planeMap P * V)) % 2 = 1) : (n : ℤ) ≤ ord x (planeMap P * V) - 1 := by
    have der := rational_derivative_odd_order x (mul_ne_zero (nz _ Pn) Ve) odd
    have f : planeMap P * V = planeMap (P * U) / planeMap δ := by rw [Vq, map_mul, mul_div_assoc]
    rw [f] at der ⊢
    have cb := rational_derivative_contact_of_dvd x (P * U) δ dn (derivative_comp_square _) n divides
    exact cb.elim (fun z => (der.1 z).elim) (fun le => by rw [der.2] at le; exact le)
  obtain ⟨dc, db, da⟩ := native_derivative_contacts_of_flat_lift S i small liftY flat jets
  have unique (u : ℤ) (least : betaUniqueMinimum u (aa - 4 * m) (1 + H - 2 * m) (aa + 3 + yₙ + 4 * ρ - 8 * τ)) :
      betaContactConstant k ≤ u ∧ ((u - m) % 2 = 1 → (betaDerivativeConstant k : ℤ) ≤ u - m - 1) := by
    have mu := low u least
    refine ⟨by rw [ord_algebraMap] at mu; omega, ?_⟩
    intro odd
    have prod := ord_mul x (nz _ hn) Ve
    rw [mu] at prod
    have prod' : ord x (planeMap h * V) = u - m := by
      rw [prod]; dsimp only [m]; ring
    have nle : betaDerivativeConstant k ≤ 2 * k := by unfold betaDerivativeConstant; split_ifs <;> omega
    have cb := deriv h hn (betaDerivativeConstant k) ((mul_dvd_mul_right (pow_dvd_pow _ nle) δ).trans dc)
      (by rw [prod']; exact odd)
    rw [prod'] at cb
    exact cb
  have aVOrder : ord x (planeMap a * V) = aa - m := by
    rw [ord_mul x (nz _ an) Ve, ord_algebraMap]; dsimp only [aa, m]; ring
  have bVOrder : ord x (planeMap b * V) = 1 + H - m := by
    rw [ord_mul x (nz _ bn) Ve, ord_algebraMap, Hform]; dsimp only [m]; ring
  have ap : aa - m < 0 → (aa - m) % 2 = 0 := by
    intro lt; by_contra! contra
    have odd : (aa - m) % 2 = 1 := by omega
    have hh := deriv a an (2 * k - 4) da (by rw [aVOrder]; exact odd)
    rw [aVOrder] at hh; omega
  have bp : 1 + H - m < 0 → (1 + H - m) % 2 = 0 := by
    intro lt; by_contra! contra
    have odd : (1 + H - m) % 2 = 1 := by omega
    have hh := deriv b bn (2 * k - 2) db (by rw [bVOrder]; exact odd)
    rw [bVOrder] at hh; omega
  have bh : 2 ≤ k → (1 + H - m) % 2 = 1 → 2 ≤ H - m := by
    intro hi odd
    have hh := deriv b bn (2 * k - 2) db (by rw [bVOrder]; exact odd)
    rw [bVOrder] at hh; omega
  have aaNon : 0 ≤ aa := Int.natCast_nonneg _
  have τNon : 0 ≤ τ := Int.natCast_nonneg _
  have θNon : 0 ≤ θ := Int.natCast_nonneg _
  have hlo : -1 ≤ H := by rw [Hform]; omega
  have bounds := determinant_node_bounds_local k aa H ρ τ yₙ θ γ m (P.rootMultiplicity x)
    aaNon hlo Hhigh τNon srcEq gammaEq pContact rContact tri'
    (fun h₁ h₂ => (unique _ (Or.inr (Or.inr ⟨rfl, h₁, h₂⟩))).1)
  have signed : min ((m + betaContactConstant k + 1) / 2) (θ - m) ≤ 1 + γ :=
    min_half_le pContact tri'
  have source : planeMap B.source = planeMap M * (planeMap B.e) ^ 8 + (planeMap B.d) ^ 8 := by
    simpa only [M, map_add, map_mul, map_pow] using congrArg planeMap B.source_form
  have full : planeMap h = planeMap a * V ^ 4 + planeMap b * V ^ 2 +
      planeMap a * (planeMap M) ^ 3 * (planeMap M * (planeMap B.e) ^ 8 + (planeMap B.d) ^ 8) *
        B.R ^ 4 / (planeMap B.d) ^ 8 := by
    simpa only [A₁, A₂, A₃, source] using sum
  have co : betaContactConstant k ≤ ord x (planeMap h) := by rw [ord_algebraMap]; exact c0
  have offRoot (order0 : τ = 0) (pole : ρ < 0) : 20 * (-ρ) ≤ 7 * aa + betaNodePoleAllowance k := by
    have yo : yₙ = 0 := by simp [srcEq, order0]
    have wr : 5 * (-ord x V) + betaWronskianConstant k ≤ ord x (planeMap a) + ord x (planeMap b) - 1 := by
      rw [ord_algebraMap, ord_algebraMap]
      change 5 * m + betaWronskianConstant k ≤ aa + (b.rootMultiplicity x : ℤ) - 1
      omega
    have both := beta_original_off_numerator_pole x (planeMap a) (planeMap b) (planeMap h) V
      (planeMap M) (planeMap B.d) (planeMap B.e) B.R (betaContactConstant k) (betaWronskianConstant k)
      (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.d_ne) B.R_ne ordM co full wr
    rw [ord_algebraMap, ord_algebraMap] at both
    change 4 * (-ρ) + betaContactConstant k - 3 ≤ aa ∨
      20 * (-ρ) ≤ 7 * aa - 3 * ((b.rootMultiplicity x : ℤ) - 1) + 10 - 2 * betaWronskianConstant k at both
    rw [← Hform] at both
    unfold betaContactConstant betaWronskianConstant at both
    unfold betaNodePoleAllowance
    split_ifs at both ⊢ with high one
    · have := Hhigh high; omega
    · omega
    · omega
  exact ⟨liftY, flat, jets, Ve,
    ⟨aaNon, hlo, Hhigh, τNon, srcEq, θNon, orderSum, gammaEq,
      bounds.1, bounds.2.1, bounds.2.2, signed, rContact, ap, bp, bh, unique, offRoot⟩,
    Hthree, k3Pole⟩

/-! ### Section 2: Local integer inequalities for `L_min`, `4 ∣ H`, and `H ≤ 2` -/

theorem local_node_lower {k : ℕ} {a H ρ τ yₙ θ γ m : ℤ}
    (B : BetaNodeOrders k a H ρ τ yₙ θ γ m) (hk : k ≤ 3)
    (hk3_pos : k = 3 → a = 1 ∧ 0 < ρ)
    (hk3_H : k = 3 → 2 ≤ H)
    (hk3_pole : k = 3 → a = 1 → 0 ≤ m → m ≤ 2 * γ - 5) :
    0 ≤ betaNodeL k a ρ τ ∧
    (k = 0 → 1 ≤ betaNodeL k a ρ τ) ∧
    (k = 3 → 6 ≤ betaNodeL k a ρ τ) ∧
    (τ = 0 → a % 2 = 1 → 1 ≤ betaNodeL k a ρ τ) := by
  have ha := B.leading_nonnegative
  have hH := B.middle_lower
  have hτ := B.numerator_order
  have hy := B.source_order
  have hθ := B.wronskian_order
  have hγ := B.determinant_order
  have hw := B.middle_wronskian_contact
  unfold betaNodeL betaD betaNodeIndicator
  by_cases hτ0 : τ = 0
  · subst hτ0
    have hy0 : yₙ = 0 := by simpa using hy
    interval_cases k
    · by_cases hρ : ρ < 0
      · have hp := B.off_numerator_pole rfl hρ
        norm_num [betaNodePoleAllowance] at hp
        by_cases ha5 : 5 ≤ a
        · omega
        · interval_cases a <;> omega
      · omega
    · by_cases hρ : ρ < 0
      · have hp := B.off_numerator_pole rfl hρ
        norm_num [betaNodePoleAllowance] at hp
        by_cases ha5 : 5 ≤ a
        · omega
        · interval_cases a <;> omega
      · omega
    · by_cases hρ : ρ < 0
      · have hp := B.off_numerator_pole rfl hρ
        norm_num [betaNodePoleAllowance] at hp
        by_cases ha5 : 5 ≤ a
        · omega
        · interval_cases a <;> omega
      · omega
    · obtain ⟨ha1, hρp⟩ := hk3_pos rfl
      omega
  · have hτp : 0 < τ := by omega
    have hy1 : yₙ = 1 := by rw [hy, ite_eq_left hτp]
    have halt := B.third_term_alternative
    rw [hy1] at halt hθ
    interval_cases k
    · norm_num [betaContactConstant, betaWronskianConstant] at halt hw
      rcases halt with h1 | h2 | h3
      · by_cases hm : 0 ≤ m
        · have hp := B.plane_pole hm
          norm_num [betaContactConstant] at hp
          omega
        · omega
      · omega
      · omega
    · norm_num [betaContactConstant, betaWronskianConstant] at halt hw
      rcases halt with h1 | h2 | h3
      · by_cases hm : 0 ≤ m
        · have hp := B.plane_pole hm
          norm_num [betaContactConstant] at hp
          omega
        · omega
      · omega
      · omega
    · have hH0 : 0 ≤ H := B.middle_high (by omega)
      norm_num [betaContactConstant, betaWronskianConstant] at halt hw
      rcases halt with h1 | h2 | h3
      · by_cases hm : 0 ≤ m
        · have hp := B.plane_pole hm
          norm_num [betaContactConstant] at hp
          omega
        · omega
      · omega
      · omega
    · obtain ⟨ha1, hρp⟩ := hk3_pos rfl
      have hH2 : 2 ≤ H := hk3_H rfl
      norm_num [betaContactConstant, betaWronskianConstant] at halt hw
      rcases halt with h1 | h2 | h3
      · by_cases hm : 0 ≤ m
        · have hp := hk3_pole rfl ha1 hm
          omega
        · omega
      · omega
      · omega

theorem local_exterior_lower {a H ρ τ yₙ θ γ m : ℤ}
    (B : BetaExteriorOrders a H ρ τ yₙ θ γ m)
    (hpole : τ = 0 → ρ < 0 → BetaExteriorPoleClass a H ρ yₙ) :
    0 ≤ betaD a ρ τ ∧
    (τ = 0 → a % 2 = 1 → 1 ≤ betaD a ρ τ) ∧
    (0 < τ → betaD a ρ τ = 0 → a % 2 = 1 → ρ ≤ -2 ∧ 7 ≤ a ∧ (4 ∣ τ → 19 ≤ a)) := by
  have ha := B.leading_nonnegative
  have hH := B.middle_nonnegative
  have hτ := B.numerator_nonnegative
  have hy := B.source_order
  have hγ := B.determinant_order
  have hθ := B.wronskian_order
  have hm := B.pole_nonnegative
  have hγ0 := B.determinant_regular
  have hp := B.plane_pole
  have hw := B.middle_wronskian_contact
  have halt := B.minimum_alternative
  unfold betaD
  by_cases hτ0 : τ = 0
  · subst hτ0
    refine ⟨?_, ?_, fun h => by omega⟩
    · by_cases hρ : ρ < 0
      · rcases hpole rfl hρ with h1 | ⟨_, h2⟩ | ⟨_, h3⟩ <;> omega
      · omega
    · intro _ hodd
      by_cases hρ : ρ < 0
      · rcases hpole rfl hρ with h1 | ⟨_, h2⟩ | ⟨_, h3⟩ <;> omega
      · omega
  · have hτp : 0 < τ := by omega
    have hy0 : yₙ = 0 := B.source_unit_at_denominator_root hτp
    rw [hy0] at hθ halt
    have hD0 : 0 ≤ 8 * a + 20 * ρ - 8 * τ := by
      rcases halt with h1 | h2 | h3 <;> omega
    refine ⟨hD0, fun h => by omega, ?_⟩
    intro _ heq hodd
    have hcase1 : 2 * τ - ρ ≤ m := by
      rcases halt with h1 | h2 | h3
      · exact h1
      · omega
      · omega
    have hm_eq : m = 2 * a + 4 * ρ := by omega
    have ha_ge : m + 1 ≤ a := by
      by_contra! hlt
      have hne : a ≠ m := by omega
      have hpar := B.leading_parity (by omega)
      omega
    have hρ_le : ρ ≤ -2 := by omega
    have ha7 : 7 ≤ a := by omega
    refine ⟨hρ_le, ha7, ?_⟩
    rintro ⟨q, hq⟩
    by_cases hρ6 : ρ ≤ -6
    · omega
    · interval_cases ρ <;> omega

theorem local_node_4dvd {k : ℕ} {a H ρ τ yₙ θ γ m : ℤ}
    (B : BetaNodeOrders k a H ρ τ yₙ θ γ m) (hk : k ≤ 3)
    (hk3_pos : k = 3 → a = 1 ∧ 0 < ρ)
    (hk3_H : k = 3 → 2 ≤ H)
    (hk3_pole : k = 3 → a = 1 → 0 ≤ m → m ≤ 2 * γ - 5) :
    19 * (a % 2) ≤ 18 * betaNodeL k a ρ τ + 18 * yₙ + a := by
  obtain ⟨hL0, _, _, hLodd⟩ := local_node_lower B hk hk3_pos hk3_H hk3_pole
  have ha := B.leading_nonnegative
  have hτ := B.numerator_order
  have hy := B.source_order
  by_cases hτ0 : τ = 0
  · by_cases hodd : a % 2 = 1
    · have := hLodd hτ0 hodd; rw [hy, ite_eq_right (by omega)]; omega
    · rw [hy, ite_eq_right (by omega)]; omega
  · rw [hy, ite_eq_left (by omega)]; omega

theorem local_exterior_4dvd {a H ρ τ yₙ θ γ m : ℤ}
    (B : BetaExteriorOrders a H ρ τ yₙ θ γ m)
    (hpole : τ = 0 → ρ < 0 → BetaExteriorPoleClass a H ρ yₙ)
    (hdvd : 4 ∣ τ) :
    19 * (a % 2) ≤ 18 * betaD a ρ τ + 18 * yₙ + a := by
  obtain ⟨hD0, hDodd, hDeq⟩ := local_exterior_lower B hpole
  have ha := B.leading_nonnegative
  have hτ := B.numerator_nonnegative
  have hy := B.source_order
  by_cases hodd : a % 2 = 1
  · by_cases hτ0 : τ = 0
    · have := hDodd hτ0 hodd; omega
    · by_cases hDe : betaD a ρ τ = 0
      · have h19 := (hDeq (by omega) hDe hodd).2.2 hdvd
        omega
      · omega
  · omega

theorem local_node_Hle2 {k : ℕ} {a H ρ τ yₙ θ γ m H0 : ℤ}
    (B : BetaNodeOrders k a H ρ τ yₙ θ γ m) (hk : k ≤ 3)
    (hk3_pos : k = 3 → a = 1 ∧ 0 < ρ)
    (hk3_H : k = 3 → 2 ≤ H)
    (hk3_pole : k = 3 → a = 1 → 0 ≤ m → m ≤ 2 * γ - 5)
    (hH1 : 1 ≤ H0) (hH2 : H0 ≤ 2) (hdvd : H0 ∣ τ) :
    5 * ρ - 4 * max 0 (τ - H0) ≤ 10 * betaNodeL k a ρ τ + 9 * yₙ - 9 * (a % 2) := by
  obtain ⟨hL0, hk0, hk3, hLodd⟩ := local_node_lower B hk hk3_pos hk3_H hk3_pole
  have ha := B.leading_nonnegative
  have hτ := B.numerator_order
  have hy := B.source_order
  rcases hdvd with ⟨q, hq⟩
  by_cases hρ : ρ ≤ 0
  · by_cases hτ0 : τ = 0
    · rw [hy, ite_eq_right (by omega)]
      by_cases hodd : a % 2 = 1
      · have := hLodd hτ0 hodd; omega
      · omega
    · rw [hy, ite_eq_left (by omega)]
      omega
  · by_cases hbig : 2 * H0 ≤ τ
    · have hτp : 0 < τ := by omega
      rw [hy, ite_eq_left hτp]
      by_cases hk3e : k = 3
      · obtain ⟨ha1, _⟩ := hk3_pos hk3e
        have hL6 := hk3 hk3e
        unfold betaNodeL betaD betaNodeIndicator at hL6 ⊢
        rw [hk3e] at hL6 ⊢
        norm_num at hL6 ⊢
        omega
      · have hDL : betaD a ρ τ ≤ betaNodeL k a ρ τ := by
          unfold betaNodeL betaNodeIndicator
          interval_cases k <;> omega
        unfold betaD at hDL
        omega
    · have hτle : τ = 0 ∨ τ = H0 := by
        have hq0 : 0 ≤ q := by nlinarith
        have hq1 : q ≤ 1 := by nlinarith
        interval_cases q <;> omega
      rcases hτle with hτ0 | hτH
      · rw [hy, ite_eq_right (by omega)]
        unfold betaNodeL betaD betaNodeIndicator at hL0 hk0 hk3 ⊢
        interval_cases k
        · omega
        · omega
        · omega
        · obtain ⟨ha1, _⟩ := hk3_pos rfl
          omega
      · have hτp : 0 < τ := by omega
        rw [hy, ite_eq_left hτp]
        unfold betaNodeL betaD betaNodeIndicator at hL0 hk0 hk3 ⊢
        interval_cases k
        · omega
        · omega
        · omega
        · obtain ⟨ha1, _⟩ := hk3_pos rfl
          have hL6 := hk3 rfl
          omega

theorem local_exterior_Hle2 {a H ρ τ yₙ θ γ m H0 : ℤ}
    (B : BetaExteriorOrders a H ρ τ yₙ θ γ m)
    (hpole : τ = 0 → ρ < 0 → BetaExteriorPoleClass a H ρ yₙ)
    (hH1 : 1 ≤ H0) (hH2 : H0 ≤ 2) (hdvd : H0 ∣ τ) :
    5 * ρ - 4 * max 0 (τ - H0) ≤ 10 * betaD a ρ τ + 9 * yₙ - 9 * (a % 2) := by
  obtain ⟨hD0, hDodd, hDeq⟩ := local_exterior_lower B hpole
  have ha := B.leading_nonnegative
  have hτ := B.numerator_nonnegative
  have hy := B.source_order
  rcases hdvd with ⟨q, hq⟩
  by_cases hρ : ρ ≤ 0
  · by_cases hodd : a % 2 = 1
    · by_cases hτ0 : τ = 0
      · have := hDodd hτ0 hodd; omega
      · by_cases hDe : betaD a ρ τ = 0
        · have hρ2 := (hDeq (by omega) hDe hodd).1
          omega
        · omega
    · omega
  · by_cases hbig : 2 * H0 ≤ τ
    · by_cases hodd : a % 2 = 1
      · by_cases hDe : betaD a ρ τ = 0
        · have hρ2 := (hDeq (by omega) hDe hodd).1
          omega
        · unfold betaD at hD0 hDe ⊢
          omega
      · unfold betaD at hD0 ⊢
        omega
    · have hτle : τ = 0 ∨ τ = H0 := by
        have hq0 : 0 ≤ q := by nlinarith
        have hq1 : q ≤ 1 := by nlinarith
        interval_cases q <;> omega
      rcases hτle with hτ0 | hτH
      · unfold betaD at hD0 ⊢
        omega
      · unfold betaD at hD0 ⊢
        omega

/-! ### Section 3: Exact scalar elimination (`U = 8α + 20r + Y - 8e ≤ 8t - 24`) -/

/-- Excess weight `t = W_F - 5242874` (definitionally equal to `betaWeight D`). -/
abbrev betaWeight (D : KerD45Data) : ℤ := (D.W_F : ℤ) - 5242874

private theorem signed_degree_links {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (p0 : S.P0 = 0) (m21 : S.M21 ≠ 0) :
    let kd := mkKerD45KData S p0 m21
    1048576 + (betaFirstDegree data : ℚ) + 4 * data.e.natDegree =
      5 * (S.p.natDegree : ℚ) - 2 * S.D1.natDegree + kd.K1.natDegree + kd.Lam1.natDegree ∧
    ((D.gj 2).natDegree : ℚ) + 2 * (spatialDegree data.R : ℚ) =
      S.p.natDegree + kd.Lam1.natDegree + kd.M0s.natDegree - 2097152 := by
  have w := native_beta_table4B_signed_degree_links data p0 m21 G.qNonzero G.pSquare G.qSquare G.rSquare
  dsimp only at w ⊢
  rw [natDegree_comp_X_sq, show 2 * S.p.natDegree / 2 = S.p.natDegree by omega, ← S.D1_natDegree] at w
  have qI : (q.natDegree : ℤ) = 1048576 + betaFirstDegree data + 4 * data.e.natDegree := data.degree_wronskian
  have qQ := congrArg (fun x : ℤ => (x : ℚ)) qI
  have qL : (q.natDegree : ℚ) + 2 * S.D1.natDegree =
      5 * (S.p.natDegree : ℚ) + (mkKerD45KData S p0 m21).K1.natDegree +
        (mkKerD45KData S p0 m21).Lam1.natDegree := by exact_mod_cast w.1
  have rL := congrArg (fun x : ℤ => (x : ℚ)) w.2
  have rQ := congrArg (fun x : ℤ => (x : ℚ)) data.degree_rootK
  push_cast at qQ rL rQ
  exact ⟨by linarith only [qQ, qL], by linarith only [rQ, rL]⟩

theorem beta_scalar_U_bound {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (p0 : S.P0 = 0) (m21 : S.M21 ≠ 0) :
    8 * ((D.gj 2).natDegree : ℤ) + 20 * spatialDegree data.R +
      (data.source.natDegree : ℤ) - 8 * (data.e.natDegree : ℤ) ≤ 8 * betaWeight D - 24 ∧
    ((D.gj 2).natDegree : ℤ) ≤ betaWeight D := by
  let kd := mkKerD45KData S p0 m21
  obtain ⟨hlink1, hlink2⟩ := signed_degree_links data G p0 m21
  have hcsInt := data.degree_coefficient_source G.middle
  have hcsQ : ((D.gj 2).natDegree : ℚ) + (D.gj 1).natDegree - 2097152 =
      2 * (betaFirstDegree data : ℚ) + data.source.natDegree := by
    have := congrArg (fun x : ℤ => (x : ℚ)) hcsInt
    push_cast at this
    exact this
  have hg1Q : ((D.gj 1).natDegree : ℚ) = 2 * (kd.K1.natDegree : ℚ) + kd.g2t.natDegree := by
    exact_mod_cast kd.natDegree_g1_eq
  have hResY_eqQ : (D.ResY.natDegree : ℚ) =
      4 * (S.D1.natDegree : ℚ) + 8 * (kd.Lam1.natDegree : ℚ) +
        10 * (kd.M0s.natDegree : ℚ) + kd.g2t.natDegree := by
    exact_mod_cast kd.natDegree_ResY_eq
  have h5 : 5 * wY ≤ D.W_F + 1 := by
    have h := D.hWF_lo
    change 5242875 ≤ D.W_F + 1 at h
    norm_num [wY]
    omega
  have h20 : 20 * wY ≤ 8 * D.W_F := by
    norm_num [wY] at h5 ⊢
    omega
  have hResY_hiZ : (D.ResY.natDegree : ℤ) ≤ 8 * (D.W_F : ℤ) - 20 * (wY : ℤ) + 4 + ((D.gj 2).natDegree : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).mpr D.natDegree_ResY_le_col1
    simp only [Nat.cast_add, Nat.cast_sub h20, Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  have hResY_hiQ : (D.ResY.natDegree : ℚ) ≤ 8 * (D.W_F : ℚ) - 20971500 + 4 + ((D.gj 2).natDegree : ℚ) := by
    have := (Int.cast_le (R := ℚ)).mpr hResY_hiZ
    push_cast [show wY = 1048575 by rfl] at this
    exact this
  have hUQ : 8 * ((D.gj 2).natDegree : ℚ) + 20 * (spatialDegree data.R : ℚ) +
      (data.source.natDegree : ℚ) - 8 * (data.e.natDegree : ℚ) ≤
      8 * ((D.W_F : ℚ) - 5242874) - 24 := by
    change 1048576 + (betaFirstDegree data : ℚ) + 4 * data.e.natDegree =
      5 * (S.p.natDegree : ℚ) - 2 * S.D1.natDegree + kd.K1.natDegree + kd.Lam1.natDegree at hlink1
    change ((D.gj 2).natDegree : ℚ) + 2 * (spatialDegree data.R : ℚ) =
      S.p.natDegree + kd.Lam1.natDegree + kd.M0s.natDegree - 2097152 at hlink2
    linarith only [hlink1, hlink2, hcsQ, hg1Q, hResY_eqQ, hResY_hiQ]
  have hU : 8 * ((D.gj 2).natDegree : ℤ) + 20 * spatialDegree data.R +
      (data.source.natDegree : ℤ) - 8 * (data.e.natDegree : ℤ) ≤ 8 * betaWeight D - 24 := by
    unfold betaWeight
    exact_mod_cast hUQ
  have hα : ((D.gj 2).natDegree : ℤ) ≤ betaWeight D := by
    have h := D.natDegree_gj_le 2
    change (D.gj 2).natDegree ≤ D.W_F + 1 - 5 * 1048575 at h
    unfold betaWeight
    have hlo : 5242875 ≤ D.W_F + 1 := D.hWF_lo
    omega
  exact ⟨hU, hα⟩

/-! ### Section 4: Global finite-set summation & main Beta inequalities -/

private noncomputable def betaPlaceSet {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) : Finset L :=
  (Finset.univ : Finset I).map nativeDomainEmbedding ∪
  betaRoots data ∪
  ((D.gj 2).map jK).roots.toFinset ∪
  (data.source.map jK).roots.toFinset ∪
  (ratModel (extend jK data.R)).num.roots.toFinset ∪
  (ratModel (extend jK data.R)).denom.roots.toFinset

private theorem betaPlaceSet_sums {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) :
    let s := betaPlaceSet data
    (∑ x ∈ s, leadingOrder D x) = ((D.gj 2).natDegree : ℤ) ∧
    (∑ x ∈ s, ROrder data x) = spatialDegree data.R ∧
    (∑ x ∈ s, tauOrder data x) = 262144 + (data.e.natDegree : ℤ) ∧
    (∑ x ∈ s, sourceOrder data x) ≤ (data.source.natDegree : ℤ) ∧
    (∑ x ∈ s, leadingOrder D x % 2) = ((denominator (D.gj 2)).natDegree : ℤ) := by
  intro s
  have hlead_sub : ((D.gj 2).map jK).roots.toFinset ⊆ s := by
    intro x hx
    simp only [s, betaPlaceSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
  have hbeta_sub : betaRoots data ⊆ s := by
    intro x hx
    simp only [s, betaPlaceSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hnum_sub : (ratModel (extend jK data.R)).num.roots.toFinset ⊆ s := by
    intro x hx
    simp only [s, betaPlaceSet, Finset.mem_union]
    exact Or.inl (Or.inr hx)
  have hden_sub : (ratModel (extend jK data.R)).denom.roots.toFinset ⊆ s := by
    intro x hx
    simp only [s, betaPlaceSet, Finset.mem_union]
    exact Or.inr hx
  have hsum_a : (∑ x ∈ s, leadingOrder D x) = ((D.gj 2).natDegree : ℤ) := by
    have h := sum_multiplicities_eq_degree ((D.gj 2).map jK) s hlead_sub
    rw [natDegree_map_eq_of_injective (jK).injective] at h
    simp only [leadingOrder, ← Nat.cast_sum]
    exact_mod_cast h
  have hsum_r : (∑ x ∈ s, ROrder data x) = spatialDegree data.R := by
    have h := sum_ord_eq_intDegree (extend jK data.R) s hnum_sub hden_sub
    change (∑ x ∈ s, ROrder data x) = spatialDegree (extend jK data.R) at h
    rw [spatialDegree_extend jK _ data.R_ne] at h
    exact h
  have hsum_τ : (∑ x ∈ s, tauOrder data x) = 262144 + (data.e.natDegree : ℤ) := by
    have hsub : ∑ x ∈ betaRoots data, tauOrder data x = ∑ x ∈ s, tauOrder data x := by
      apply Finset.sum_subset hbeta_sub
      intro x _ hnb
      have h0 : ¬ 0 < tauOrder data x := fun hp => hnb ((mem_betaRoots data x).mpr hp)
      have hnn : 0 ≤ tauOrder data x := by unfold tauOrder; exact Int.natCast_nonneg _
      omega
    rw [← hsub, tau_exact_degree data]
    exact_mod_cast data.degree_d
  have hsum_y : (∑ x ∈ s, sourceOrder data x) ≤ (data.source.natDegree : ℤ) := by
    have h := sum_multiplicities_le_degree (data.source.map jK) s
    rw [natDegree_map_eq_of_injective (jK).injective] at h
    simp only [sourceOrder, ← Nat.cast_sum]
    exact_mod_cast h
  have hsum_o : (∑ x ∈ s, leadingOrder D x % 2) = ((denominator (D.gj 2)).natDegree : ℤ) := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero s hlead_sub
    have hcast : ∀ x : L, leadingOrder D x % 2 = (((((D.gj 2).map jK).rootMultiplicity x % 2 : ℕ) : ℤ)) := by
      intro x
      unfold leadingOrder
      exact (Int.natCast_emod _ 2).symm
    simp_rw [hcast]
    rw [← Nat.cast_sum, ← h]
  exact ⟨hsum_a, hsum_r, hsum_τ, hsum_y, hsum_o⟩

private theorem sum_node_indicator (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) :
    (∑ i : I, betaNodeIndicator (D.k i)) = 13 * (D.n0 : ℤ) + 8 * (D.n1 : ℤ) - 10 * (D.n3 : ℤ) := by
  have hterm (i : I) : betaNodeIndicator (D.k i) =
      (if D.k i = 0 then (13 : ℤ) else 0) +
      (if D.k i = 1 then (8 : ℤ) else 0) +
      (if 3 ≤ D.k i then (-10 : ℤ) else 0) := by
    have := cap i
    unfold betaNodeIndicator
    interval_cases h : D.k i <;> decide
  have hc0 : (Finset.univ.filter fun i : I => D.k i = 0).card = D.n0 := by
    unfold KerD45Data.n0; congr 1
  have hc1 : (Finset.univ.filter fun i : I => D.k i = 1).card = D.n1 := by
    unfold KerD45Data.n1; congr 1
  have hc3 : (Finset.univ.filter fun i : I => 3 ≤ D.k i).card = D.n3 := by
    unfold KerD45Data.n3; congr 1
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, hc0, hc1, hc3]
  simp only [nsmul_eq_mul]
  ring

private theorem node_source_mapped {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (i : I) :
    sourceOrder data (nativeDomainEmbedding i) = (data.source.rootMultiplicity (BinaryIRSProfile.domain i) : ℤ) := by
  unfold sourceOrder
  rw [show nativeDomainEmbedding i = jK (BinaryIRSProfile.domain i) from rfl,
    ← eq_rootMultiplicity_map (jK).injective]

private theorem derivative_excess_int {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data) :
    8 * (∑ x ∈ betaPlaceSet data, max 0 (tauOrder data x - (F.order : ℤ))) ≤
      8 * (data.e.natDegree : ℤ) + (data.source.natDegree : ℤ) := by
  have hbeta_sub : betaRoots data ⊆ betaPlaceSet data := by
    intro x hx
    simp only [betaPlaceSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hsum_eq : (∑ x ∈ betaPlaceSet data, max 0 (tauOrder data x - (F.order : ℤ))) =
      ∑ x ∈ betaRoots data, (tauOrder data x - (F.order : ℤ)) := by
    rw [← Finset.sum_subset hbeta_sub]
    · apply Finset.sum_congr rfl
      intro x hx
      have hpos : 0 < tauOrder data x := (mem_betaRoots data x).mp hx
      rcases F.order_divides x with ⟨q, hq⟩
      have hHpos : (0 : ℤ) < F.order := by exact_mod_cast F.order_pos
      have hq1 : 1 ≤ q := by nlinarith
      have hge : (F.order : ℤ) ≤ tauOrder data x := by nlinarith
      exact max_eq_right (by omega)
    · intro x _ hnb
      have h0 : ¬ 0 < tauOrder data x := fun hp => hnb ((mem_betaRoots data x).mpr hp)
      have hnn : 0 ≤ tauOrder data x := by unfold tauOrder; exact Int.natCast_nonneg _
      have hHpos : (0 : ℤ) < F.order := by exact_mod_cast F.order_pos
      exact max_eq_left (by omega)
  rw [hsum_eq]
  have hbud := F.derivative_excess_budget
  have hHpos : (0 : ℚ) < (F.order : ℚ) := by exact_mod_cast F.order_pos
  have hHne : (F.order : ℚ) ≠ 0 := ne_of_gt hHpos
  have h8H : (0 : ℚ) < 8 * (F.order : ℚ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbud h8H.le
  have hlhs : 8 * (F.order : ℚ) * (∑ x ∈ betaRoots data, ((tauOrder data x : ℚ) / (F.order : ℚ) - 1)) =
      8 * (∑ x ∈ betaRoots data, ((tauOrder data x : ℚ) - (F.order : ℚ))) := by
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    field_simp [hHne]
  have hrhs : 8 * (F.order : ℚ) *
      ((data.e.natDegree : ℚ) / (F.order : ℚ) + (data.source.natDegree : ℚ) / (8 * (F.order : ℚ))) =
      8 * (data.e.natDegree : ℚ) + (data.source.natDegree : ℚ) := by
    field_simp [hHne]
  rw [hlhs, hrhs] at hmul
  have hcast : (8 * (∑ x ∈ betaRoots data, (tauOrder data x - (F.order : ℤ))) : ℚ) ≤
      (8 * (data.e.natDegree : ℤ) + (data.source.natDegree : ℤ) : ℚ) := by
    push_cast
    exact hmul
  exact_mod_cast hcast

private theorem middle_sum40 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (cap : ∀ i, D.k i ≤ 3) :
    (∑ x ∈ betaPlaceSet data, middleOrder D x) ≤ betaWeight D - 2 := by
  let s := betaPlaceSet data
  have eq (x : L) : 2*(((q.map jK).rootMultiplicity x):ℤ) =
      leadingOrder D x + middleOrder D x - sourceOrder data x + 8*tauOrder data x := by
    rcases native_beta_geometric_rows data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
        (fun i => (cap i).trans (by decide)) x with
      ⟨i,hi,m,hm,row,shape⟩ | ⟨out,m,row,poles⟩
    · exact row.wronskian_order
    · exact row.wronskian_order
  have sum := Finset.sum_congr (rfl : s=s) (fun x _ => eq x)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at sum
  have deg := sum_multiplicities_le_degree (q.map jK) s
  rw [natDegree_map_eq_of_injective (jK).injective] at deg
  have bound : (∑ x∈s, (((q.map jK).rootMultiplicity x):ℤ)) ≤ q.natDegree := by exact_mod_cast deg
  have wr : (q.natDegree:ℤ)=1048576+betaFirstDegree data+4*data.e.natDegree := data.degree_wronskian
  unfold betaFirstDegree at wr
  have cs := data.degree_coefficient_source G.middle
  obtain ⟨hsa, _, hsτ, hsy, _⟩ := betaPlaceSet_sums data
  have e := D.natDegree_gj_le 1
  change (D.gj 1).natDegree ≤ D.W_F + 1 - 3145725 at e
  have w0 : 5242874 ≤ D.W_F := by have h := D.hWF_lo; change 5242875 ≤ D.W_F + 1 at h; omega
  unfold s at sum bound
  unfold betaWeight
  have hi : ((D.gj 1).natDegree:ℤ) + 2 ≤ (D.W_F:ℤ) - 5242874 + 2097152 := by omega
  linarith only [sum,bound,wr,cs,hsa,hsτ,hsy,hi]

private theorem bonus41_lower {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (x : L)
    (dl : rationalDerivative data.logBase41≠0) :
    -((leadingOrder D x+sourceOrder data x+ROrder data x)%2) ≤
      ord x (extend jK (rationalDerivative data.logBase41/data.logBase41)) := by
  have b := (_root_.map_ne_zero (extend jK)).mpr data.logBase41_ne
  have h := terminal_log_lower x b (by
    rw [rationalDerivative_extend]; exact (_root_.map_ne_zero (extend jK)).mpr dl)
  rw [data.logBase41_ord,rationalDerivative_extend,←map_div₀] at h
  exact h

private theorem sum_joint42 (D : KerD45Data) (cap : ∀ i, D.k i ≤ 3) :
    (∑ i : I, jointIndicator42 (D.k i)) = 7662000 * (D.n0 : ℤ) + 3826800 * (D.n1 : ℤ) - 4000000 * (D.n3 : ℤ) := by
  have hterm (i : I) : jointIndicator42 (D.k i) =
      (if D.k i = 0 then (7662000 : ℤ) else 0) +
      (if D.k i = 1 then (3826800 : ℤ) else 0) +
      (if 3 ≤ D.k i then (-4000000 : ℤ) else 0) := by
    have := cap i
    unfold jointIndicator42
    interval_cases h : D.k i <;> decide
  have hc0 : (Finset.univ.filter fun i : I => D.k i = 0).card = D.n0 := by
    unfold KerD45Data.n0; congr 1
  have hc1 : (Finset.univ.filter fun i : I => D.k i = 1).card = D.n1 := by
    unfold KerD45Data.n1; congr 1
  have hc3 : (Finset.univ.filter fun i : I => 3 ≤ D.k i).card = D.n3 := by
    unfold KerD45Data.n3; congr 1
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, hc0, hc1, hc3]
  simp only [nsmul_eq_mul]
  ring


private noncomputable def betaLocal42 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (F : NativeRootLevel data) (x : L) : ℤ :=
  if F.j ≤ 2 then
    small42 F.order (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
  else if F.j=3 then
    if rationalDerivative data.logBase41=0 then
      constant8 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
    else
      active8 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
        (ord x (extend jK (rationalDerivative data.logBase41/data.logBase41)))

  else
    if rationalDerivative data.logBase41=0 then
      constant16 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
    else if F.j=4 then
      active16 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
        (ord x (extend jK (rationalDerivative data.logBase41/data.logBase41)))
    else
      active32 (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x)
        (ord x (extend jK (rationalDerivative data.logBase41/data.logBase41)))


private theorem small_order42 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data) (h : F.j≤2) :
    (F.order:ℤ)=1 ∨ (F.order:ℤ)=2 ∨ (F.order:ℤ)=4 := by
  unfold NativeRootLevel.order
  interval_cases F.j <;> decide

private theorem high_order42 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data) (h : ¬ F.j≤2) :
    (8:ℤ) ∣ (F.order:ℤ) := by
  have hh : 8 ∣ F.order := by
    unfold NativeRootLevel.order
    exact pow_dvd_pow 2 (show 3 ≤ F.j by omega)
  exact_mod_cast hh

private theorem tall_order43 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data) (h : ¬ F.j≤2) (n : F.j≠3) :
    (16:ℤ) ∣ (F.order:ℤ) := by
  have hh : 16 ∣ F.order := by
    unfold NativeRootLevel.order
    exact pow_dvd_pow 2 (show 4 ≤ F.j by omega)
  exact_mod_cast hh

private theorem tall_order44 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (F : NativeRootLevel data) (h : ¬ F.j≤2) (n : F.j≠3) (m : F.j≠4) :
    (32:ℤ) ∣ (F.order:ℤ) := by
  have hh : 32 ∣ F.order := by
    unfold NativeRootLevel.order
    exact pow_dvd_pow 2 (show 5 ≤ F.j by omega)
  exact_mod_cast hh

private theorem locator_simple44 (i : I) :
    Ndom ≠ 0 ∧ Ndom.rootMultiplicity (BinaryIRSProfile.domain i) = 1 := by
  obtain ⟨line, mu, _⟩ := locator_structure
  have dn : Ndom.derivative ≠ 0 := by rw [line]; exact C_ne_zero.mpr mu
  have nn : Ndom ≠ 0 := fun z => dn (by rw [z, derivative_zero])
  have d := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom
    (BinaryIRSProfile.domain i) dn
  rw [line, rootMultiplicity_C] at d
  have p := (rootMultiplicity_pos nn).mpr (locator_root i)
  exact ⟨nn, by omega⟩

private theorem middle_mult44 {D : KerD45Data} (i : I) (bn : D.gj 1≠0)
    (hi : 1≤ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom)) :
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) := by
  obtain ⟨mn,ms⟩ := locator_simple44 i
  have nz (P : Fld[X]) (hn : P ≠ 0) : planeMap P ≠ 0 :=
    fun y => hn ((IsFractionRing.injective Fld[X] E) (by simpa using y))
  rw [ord_div _ (nz _ bn) (nz _ mn),ord_algebraMap,ord_algebraMap,ms,Nat.cast_one] at hi
  omega

theorem beta_direct_common42 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (p0 : S.P0 = 0) (m21 : S.M21 ≠ 0)
    (cap : ∀ i, D.k i ≤ 3)
    (J : Finset I) (hit : ∀ i, ((D.k i=1 ∧ 2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)) ∨
      (D.k i=2 ∧ 1≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))) →
        2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) →
        32≤q.rootMultiplicity (BinaryIRSProfile.domain i) → i∈J)
    (prim : ∀ i, D.k i = 3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) :
    3982200*262144+10000000+700400*((denominator (D.gj 2)).natDegree:ℤ) ≤
      4000000*betaWeight D+7662000*(D.n0:ℤ)+3826800*(D.n1:ℤ)-4000000*(D.n3:ℤ)+124000*J.card-
        6200*((nativeExceptionalTwoSites D).card:ℤ) := by
  obtain ⟨F⟩ := native_root_level_exists data
  let s := betaPlaceSet data
  let nodes : Finset L := (Finset.univ : Finset I).map nativeDomainEmbedding
  let ext : Finset L := s \ nodes
  have hnodes_sub : nodes ⊆ s := by
    intro x hx
    simp only [s, betaPlaceSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hs_union : nodes ∪ ext = s := Finset.union_sdiff_of_subset hnodes_sub
  have hdisj : Disjoint nodes ext := Finset.disjoint_sdiff

  let credit (i : I) : ℤ := if i∈J then 124000 else 0
  have total : (∑ i:I, credit i)=124000*J.card := by
    simp only [credit,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,nsmul_eq_mul]
    ring
  have penalty :
      (∑ i:I, penalty47 (D.k i) (leadingOrder D (nativeDomainEmbedding i))) =
        6200*((nativeExceptionalTwoSites D).card:ℤ) := by
    have pt (i : I) :
        penalty47 (D.k i) (leadingOrder D (nativeDomainEmbedding i)) =
          if D.k i=2 ∧ (D.gj 2).eval (BinaryIRSProfile.domain i)=0 then 6200 else 0 := by
      rw [node_leading_mapped]
      have mult := rootMultiplicity_pos (x:=BinaryIRSProfile.domain i) D.g2_ne_zero
      unfold penalty47 nodeLeading
      simp only [Polynomial.IsRoot] at mult
      by_cases k : D.k i=2
      · have cond : 1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ) ↔
            (D.gj 2).eval (BinaryIRSProfile.domain i)=0 := by
          refine Iff.trans ?_ mult
          omega
        simp only [k, true_and, cond]
      simp [k]
    simp only [pt,←Finset.sum_filter,nativeExceptionalTwoSites,Finset.sum_const,nsmul_eq_mul]
    ring
  have hnode_pt (i : I) :
      700400*(leadingOrder D (nativeDomainEmbedding i)%2)+
        penalty47 (D.k i) (leadingOrder D (nativeDomainEmbedding i)) ≤
      betaLocal42 data F (nativeDomainEmbedding i)+jointIndicator42 (D.k i) + credit i := by
    have nc : 0 ≤ credit i := by unfold credit; split_ifs <;> decide
    obtain ⟨liftY, _, _, _, row, hH3, hpole3⟩ :=
      native_beta_node_orders_k3 data i ((cap i).trans (by decide))
        G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
    have hk3_pos (hk : D.k i = 3) :
        ((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i) : ℤ) = 1 ∧
        0 < ord (BinaryIRSProfile.domain i) data.R :=
      native_positive_at_three data G i hk (prim i hk)
    obtain ⟨hL, h0, h3, ho⟩ := local_node_lower row (cap i) hk3_pos hH3 hpole3

    have gain : ((D.k i=1 ∧ 2≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ)) ∨
        (D.k i=2 ∧ 1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ))) →
      1≤ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom) →
      8≤(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ) → 124000≤credit i := by
      intro hk h ht
      have deep := hit i (by omega) (middle_mult44 i G.middle h) (by
        have sy := row.source_order
        have wr := row.wronskian_order
        split_ifs at sy <;> omega)
      simp [credit, deep]
    have one := data.k1_lower42 i liftY G.middle row
    rw [node_leading_mapped]
    unfold betaLocal42
    rw [node_leading_mapped,node_rOrder_mapped,node_tau_mapped,node_source_mapped,node_middle_mapped D G.middle]
    have div := F.order_divides (nativeDomainEmbedding i)
    rw [node_tau_mapped] at div
    by_cases sm : F.j≤2
    · rw [ite_eq_left sm]
      apply le_trans _ (le_add_of_nonneg_right nc)
      exact small_node42 row (cap i) (small_order42 F sm) div hL h0 h3 ho one
    rw [ite_eq_right sm]
    by_cases lev : F.j=3
    · rw [ite_eq_left lev]
      apply node8 row (cap i) ((high_order42 F sm).trans div) hL h0 h3 ho one (credit i) nc gain
      by_cases dl : rationalDerivative data.logBase41=0
      · left
        refine ⟨by rw [ite_eq_left dl]; rfl,?_,?_⟩
        · have even : ord (nativeDomainEmbedding i) (extend jK data.logBase41)%2=0 := by
            by_contra h
            have nz := (_root_.map_ne_zero (extend jK)).mpr data.logBase41_ne
            have bad := (rational_derivative_odd_order (nativeDomainEmbedding i) nz (by omega)).1
            exact bad (by rw [rationalDerivative_extend,dl,map_zero])
          rw [data.logBase41_ord] at even
          change ((leadingOrder D (nativeDomainEmbedding i) + sourceOrder data (nativeDomainEmbedding i) + ROrder data (nativeDomainEmbedding i))%2=0) at even
          rw [node_leading_mapped,node_source_mapped,node_rOrder_mapped] at even
          exact even
        intro two hr hard
        exact data.k2_deep47 i liftY G.middle row two hr hard dl
      right
      have low := bonus41_lower data (nativeDomainEmbedding i) dl
      rw [node_leading_mapped,node_rOrder_mapped,node_source_mapped] at low
      refine ⟨_,?_,low,data.logBase41_local _ liftY dl⟩
      rw [ite_eq_right dl]; rfl
    rw [ite_eq_right lev]
    by_cases four : F.j=4
    · simp only [ite_eq_left four]
      apply node16 row (cap i) ((tall_order43 F sm lev).trans div) hL h0 h3 ho one (credit i) nc gain
      by_cases dl : rationalDerivative data.logBase41=0
      · left
        rw [ite_eq_left dl]; rfl
      right
      have low := bonus41_lower data (nativeDomainEmbedding i) dl
      rw [node_leading_mapped,node_rOrder_mapped,node_source_mapped] at low
      refine ⟨_,?_,low,data.logBase41_local _ liftY dl⟩
      rw [ite_eq_right dl]; rfl
    simp only [ite_eq_right four]
    apply node32 row (cap i) ((tall_order44 F sm lev four).trans div) hL h0 h3 ho one (credit i) nc gain
    by_cases dl : rationalDerivative data.logBase41=0
    · left
      rw [ite_eq_left dl]; rfl
    right
    have low := bonus41_lower data (nativeDomainEmbedding i) dl
    rw [node_leading_mapped,node_rOrder_mapped,node_source_mapped] at low
    refine ⟨_,?_,low,data.logBase41_local _ liftY dl⟩
    rw [ite_eq_right dl]; rfl
  have hext_pt (x : L) (hx : x ∈ ext) :
      700400*(leadingOrder D x%2) ≤ betaLocal42 data F x := by
    have hout : Outside x := by
      intro i hi
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    obtain ⟨liftY, _, row, hpole⟩ :=
      native_beta_exterior_orders_and_poles data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x hout
    have hpole' : tauOrder data x = 0 → ROrder data x < 0 →
        BetaExteriorPoleClass (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) (sourceOrder data x) := by
      intro ht hr
      have ht0 : (data.d.map jK).rootMultiplicity x = 0 := by
        unfold tauOrder at ht; exact_mod_cast ht
      exact hpole ht0 hr
    obtain ⟨hD, ho, he⟩ := local_exterior_lower row hpole'

    unfold betaLocal42
    rw [exterior_middle_eq D G.middle x hout]
    by_cases sm : F.j≤2
    · rw [ite_eq_left sm]
      exact small_ext42 row (small_order42 F sm) (F.order_divides x) hD ho (fun i j k => (he i j k).1)
    rw [ite_eq_right sm]
    by_cases lev : F.j=3
    · rw [ite_eq_left lev]
      apply ext8 row ((high_order42 F sm).trans (F.order_divides x)) hD ho (fun i j k => (he i j k).1)
      by_cases dl : rationalDerivative data.logBase41=0
      · left
        refine ⟨by rw [ite_eq_left dl]; rfl,?_⟩
        have even : ord x (extend jK data.logBase41)%2=0 := by
          by_contra h
          have nz := (_root_.map_ne_zero (extend jK)).mpr data.logBase41_ne
          have n := (rational_derivative_odd_order x nz (by omega)).1
          exact n (by rw [rationalDerivative_extend,dl,map_zero])
        rw [data.logBase41_ord] at even
        exact even

      right
      exact ⟨_,by rw [ite_eq_right dl]; rfl,bonus41_lower data x dl⟩
    rw [ite_eq_right lev]
    by_cases four : F.j=4
    · simp only [ite_eq_left four]
      apply ext16 row ((tall_order43 F sm lev).trans (F.order_divides x)) hD ho (fun i j k => (he i j k).1)
      by_cases dl : rationalDerivative data.logBase41=0
      · left
        refine ⟨by rw [ite_eq_left dl]; rfl,?_⟩
        have even : ord x (extend jK data.logBase41)%2=0 := by
          by_contra h
          have nz := (_root_.map_ne_zero (extend jK)).mpr data.logBase41_ne
          have n := (rational_derivative_odd_order x nz (by omega)).1
          exact n (by rw [rationalDerivative_extend,dl,map_zero])
        rw [data.logBase41_ord] at even
        exact even
  
      right
      refine ⟨_,by rw [ite_eq_right dl]; rfl,bonus41_lower data x dl,?_⟩
      intro ha hr ht
      change (((D.gj 2).map jK).rootMultiplicity x:ℤ)=6 at ha
      change ord x (extend jK data.R)=4 at hr
      change ((data.d.map jK).rootMultiplicity x:ℤ)=16 at ht
      exact data.logBase46_outside x liftY dl ha hr ht
        (row.source_unit_at_denominator_root (by omega)) (by
          have hd := row.determinant_order
          have hp := row.plane_pole
          omega)
    simp only [ite_eq_right four]
    apply ext32 row ((tall_order44 F sm lev four).trans (F.order_divides x)) hD ho (fun i j k => (he i j k).1)
    by_cases dl : rationalDerivative data.logBase41=0
    · left
      refine ⟨by rw [ite_eq_left dl]; rfl,?_⟩
      have even : ord x (extend jK data.logBase41)%2=0 := by
        by_contra h
        have nz := (_root_.map_ne_zero (extend jK)).mpr data.logBase41_ne
        have n := (rational_derivative_odd_order x nz (by omega)).1
        exact n (by rw [rationalDerivative_extend,dl,map_zero])
      rw [data.logBase41_ord] at even
      exact even

    right
    exact ⟨_,by rw [ite_eq_right dl]; rfl,bonus41_lower data x dl⟩
  have hsum_nodes := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hnode_pt i)
  have hsum_ext := Finset.sum_le_sum (s := ext) hext_pt
  have hsum_all :
      (∑ x ∈ s, 700400*(leadingOrder D x%2)) ≤
        (∑ x ∈ s, betaLocal42 data F x) + (∑ i : I, jointIndicator42 (D.k i)) + 124000*J.card -
          6200*((nativeExceptionalTwoSites D).card:ℤ) := by
    rw [← hs_union, Finset.sum_union hdisj, Finset.sum_union hdisj,
      Finset.sum_map, Finset.sum_map]
    simp only [Finset.sum_add_distrib,total,penalty] at hsum_nodes
    linarith only [hsum_nodes,hsum_ext]
  obtain ⟨hsa, hsr, hsτ, hsy, hso⟩ := betaPlaceSet_sums data
  have hind := sum_joint42 D cap
  have hU := (beta_scalar_U_bound data G p0 m21).1
  have hm := middle_sum40 data G cap
  have he : 8 * (data.e.natDegree : ℤ) ≤ (data.source.natDegree : ℤ) := by
    have := data.degree_source
    omega
  unfold s at hsum_all
  rw [← Finset.mul_sum,hso,hind] at hsum_all
  by_cases sm : F.j≤2
  · have hc := derivative_excess_int F
    by_cases four : (F.order : ℤ)=4
    · simp only [betaLocal42,ite_eq_left sm,small42,ite_eq_left four,smallFour47,betaD,mul_add,mul_sub,
        Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
      rw [hsa,hsr,hsτ] at hsum_all
      linarith only [hm,hU,hsy,he,hc,hsum_all]
    simp only [betaLocal42,ite_eq_left sm,small42,ite_eq_right four,smallTwo47,betaD,mul_add,mul_sub,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
    rw [hsa,hsr,hsτ] at hsum_all
    linarith only [hm,hU,hsy,he,hc,hsum_all]
  by_cases dl : rationalDerivative data.logBase41=0
  · by_cases lev : F.j=3
    ·
      have hc := derivative_excess_int F
      have level : F.order=8 := by unfold NativeRootLevel.order; rw [lev]; rfl
      rw [level] at hc
      change 8 * (∑ x ∈ betaPlaceSet data, max 0 (tauOrder data x - 8)) ≤
          8 * (data.e.natDegree : ℤ) + (data.source.natDegree : ℤ) at hc
      simp only [betaLocal42,ite_eq_right sm,ite_eq_left lev,ite_eq_left dl,constant8,betaD,mul_add,mul_sub,Finset.sum_add_distrib,
        Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
      rw [hsa,hsr,hsτ] at hsum_all
      linarith only [hm,hU,hsy,he,hc,hsum_all]
    simp only [betaLocal42,ite_eq_right sm,ite_eq_right lev,ite_eq_left dl,constant16,betaD,mul_add,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
    rw [hsa,hsr,hsτ] at hsum_all
    linarith only [hm,hU,hsy,he,hsum_all]
  have support (x : L) (hx : x∉betaPlaceSet data) : ord x (extend jK data.logBase41)=0 := by
    have miss (f : L[X]) (cover : f.roots.toFinset⊆betaPlaceSet data) :
        f.rootMultiplicity x=0 := by
      rw [←count_roots]
      exact Multiset.count_eq_zero.mpr (fun h => hx (cover (Multiset.mem_toFinset.mpr h)))
    rw [data.logBase41_ord]
    unfold ord
    rw [miss,miss,miss,miss]
    · simp
    all_goals intro y hy; clear * - hy; simp only [betaPlaceSet,Finset.mem_union]; tauto
  have log := log_base_sum41 data.logBase41 data.logBase41_ne dl (betaPlaceSet data) support

  by_cases lev : F.j=3
  ·
    have hc := derivative_excess_int F
    have level : F.order=8 := by unfold NativeRootLevel.order; rw [lev]; rfl
    rw [level] at hc
    change 8 * (∑ x ∈ betaPlaceSet data, max 0 (tauOrder data x - 8)) ≤
        8 * (data.e.natDegree : ℤ) + (data.source.natDegree : ℤ) at hc
    simp only [betaLocal42,ite_eq_right sm,ite_eq_left lev,ite_eq_right dl,active8,betaD,mul_add,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
    rw [hsa,hsr,hsτ] at hsum_all
    linarith only [hm,hU,hsy,he,log,hc,hsum_all]

  by_cases four : F.j=4
  · have hc := derivative_excess_int F
    have level : F.order=16 := by unfold NativeRootLevel.order; rw [four]; rfl
    rw [level] at hc
    change 8 * (∑ x ∈ betaPlaceSet data, max 0 (tauOrder data x - 16)) ≤
        8 * (data.e.natDegree : ℤ) + (data.source.natDegree : ℤ) at hc
    simp only [betaLocal42,ite_eq_right sm,ite_eq_right lev,ite_eq_right dl,ite_eq_left four,active16,betaD,mul_add,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
    rw [hsa,hsr,hsτ] at hsum_all
    linarith only [hm,hU,hsy,he,log,hc,hsum_all]
  simp only [betaLocal42,ite_eq_right sm,ite_eq_right lev,ite_eq_right dl,ite_eq_right four,active32,betaD,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum] at hsum_all
  rw [hsa,hsr,hsτ] at hsum_all
  linarith only [hm,hU,hsy,he,log,hsum_all]

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end UnitOfBetaDirectInequalities6430

-- Source unit BetaDirectHigh6436.lean
section UnitOfBetaDirectHigh6436

end UnitOfBetaDirectHigh6436

-- Source unit BetaDirectPayers6430.lean
section UnitOfBetaDirectPayers6430
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open P64LineOrder B6402HardFactor B6402MixedDegree B6407Table4Common B6407NativePlace
open B6407NativeLabelAssembly B6407GradedShear B6407ScaledShearPullback
open B6401FactorBound (G_val)
open B6407MixedTotal (three)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open BetaKernel.NativeTypes
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem reduced_den_le_weight {u₀ u₁ : I → Fld} {q : ℕ}
    (f : Model u₀ u₁ q) (den : Fld[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) :
    (den.natDegree : ℤ) ≤ (f.WF : ℤ) - 5242874 := by
  have part := factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red
  have w := part.2.1
  rw [f.fw] at w
  change den.natDegree + 4 * 1048575 + (1048575 - 1) ≤ f.WF at w
  omega

/-- We only request the credit on the sites that use a high multiplicity of Q.
The degree budget then fits inside the fixed cap selected before specialization. -/
private theorem credit_limit46 {D : KerD45Data} {p Q r : Fld[X]}
    (G : PlaceInputs D p Q r) (wf : D.W_F ≤ 5607000) (J : Finset I)
    (many : ∀ i∈J,32≤Q.rootMultiplicity (BinaryIRSProfile.domain i)) : J.card ≤ 45000 := by
  have limits := sum_multiplicities_le_degree Q (J.map BinaryIRSProfile.domain)
  rw [Finset.sum_map] at limits
  have points : J.card * 32 ≤ Q.natDegree := by
    have low := Finset.sum_le_sum (s:=J) (fun i hi => many i hi)
    rw [Finset.sum_const, nsmul_eq_mul] at low
    exact low.trans limits
  have qdeg : 2*Q.natDegree ≤ (D.gj 2).natDegree + (D.gj 1).natDegree := by
    rw [← natDegree_pow, G.qSquare]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  have f2 := D.natDegree_gj_le 2
  have f1 := D.natDegree_gj_le 1
  change (D.gj 2).natDegree ≤ D.W_F + 1 - 5242875 at f2
  change (D.gj 1).natDegree ≤ D.W_F + 1 - 3145725 at f1
  omega

/-- Direct payment for each of the three height classes. -/
theorem beta_direct_close_6430 {u₀ u₁ : I → Fld} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q)
    (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5607000) (height : mixed q f.F ≤ 41 * q)
    (cap : ∀ i, f.k i ≤ 3)
    (plane : f.WF - 5242874 + 2*(count f.k 0 + count f.k 1) ≤ 467199)
    (middle38 : 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤ 306700000+1051*count f.k 3)
    (ev38 : exceptionalCount f + 3 * (three f).card ≤ 179967)
    (deriv : 3*(f.WF - 5242874) + 4*(count f.k 0 + count f.k 1) < 1048576 + count f.k 3)
    (h01 : count f.k 0 + count f.k 1 ≤ 234000)
    (hEn3 : exceptionalCount f + (three f).card ≤ 179967)
    (hn3 : (three f).card ≤ 59989)
    (den : Fld[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den)
    (S : Finset Fld) (P : Fld → Fld[X]) (Az : Fld → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 62001)
    {z : Fld} (d : NativeAt f z (P z) (Az z))
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0) (m21 : s.M21 ≠ 0)
    {p Q r : Fld[X]} (data : NativeFlatBetaData s p Q r) (G : PlaceInputs d.D p Q r)
    (stable : (denominator (d.D.gj 2)).natDegree = den.natDegree) :
    FamilyPayment u₀ u₁ q S P Az
      (5640000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
  have capD : ∀ i, d.D.k i ≤ 3 := fun i => d.orders.symm ▸ cap i
  have sc := same_counts d cap
  have hwt : betaWeight d.D = (f.WF : ℤ) - 5242874 := by
    unfold betaWeight; rw [d.weight]
  have hn0_eq : (d.D.n0 : ℤ) = (count f.k 0 : ℤ) := by exact_mod_cast sc.1
  have hn1_eq : (d.D.n1 : ℤ) = (count f.k 1 : ℤ) := by exact_mod_cast sc.2.1
  have hn3_eq : (d.D.n3 : ℤ) = (count f.k 3 : ℤ) := by exact_mod_cast sc.2.2.2
  have htau_le : (den.natDegree : ℤ) ≤ (f.WF : ℤ) - 5242874 := reduced_den_le_weight f den red
  have hthree_eq : (three f).card = count f.k 3 := rfl
  let J := (eligible46 f).filter (fun i => 32 ≤ Q.rootMultiplicity (BinaryIRSProfile.domain i))
  have card : J.card ≤ (selected46 f).card := by
    rw [selected46_card]
    refine le_min (credit_limit46 G (by rw [d.weight]; exact wfHi) J ?_) (Finset.card_le_card (Finset.filter_subset _ _))
    exact fun _ h => (Finset.mem_filter.mp h).2
  have raw := beta_direct_common42 data G p0 m21 capD J
    (fun i k b t => by
      refine Finset.mem_filter.mpr ⟨?_,t⟩
      rcases k with ⟨k,a⟩|⟨k,a⟩
      · exact Finset.mem_union_right _ (hit_shallowOnes45 d i k G.middle a (by omega))
      · exact Finset.mem_union_left _ (hit_thinTwos46 d i k G.middle a b)) (fun i _ => d.primitiveFibre i)
  have exc : (nativeExceptionalTwoSites d.D).card = exceptionalCount f := by
    rw [nativeExceptionalTwoSites_fibre, B6407H16Total.exceptional_eq_native d]
    rfl
  rw [hwt,hn0_eq,hn1_eq,hn3_eq,stable,exc] at raw
  have common := raw.trans (sub_le_sub (add_le_add_right
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr card) (by decide : (0:ℤ) ≤ 124000)) _) (le_refl _))
  have hpass : UnifiedPayer42.AffinePassFor f den.natDegree false :=
    UnifiedPayer42.affinePass_of_common q hq (by omega) (by omega)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega)
      (by rw [← hthree_eq]; exact_mod_cast hEn3) htau_le (Int.natCast_nonneg _) (by omega) (by omega) common
  exact UnifiedPayer42.payment_6430_of_surplus hq f wfLo wfHi height den red cap ev38 (by omega) S P Az native gap
    (UnifiedPayer42.surplus_of_affine hq f wfLo height cap den red hpass)

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430
end UnitOfBetaDirectPayers6430

-- Source unit Large0X42Arithmetic6430.lean
section UnitOfLarge0X42Arithmetic6430
/-!
The large-gap interpolation certificate from the Astra 4 round-three analysis.
The moment calculations adapt the proof in `StrongFourthGates6430`.
-/
namespace ProximityPrize.SubmissionBinaryLower.BLarge0X42

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402PrimarySystem B6402LocalMoments B6402DimensionBudget
open B6407TotalDegree B6407GradedShear
open B6407HomogeneousShear (cut)
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "I" => BinaryIRSProfile.Index

def depth (k : ℕ) : ℕ :=
  if k = 0 then 5174 else if k = 1 then 4278 else if k = 2 then 3382 else 3948

def sourceWeight (t v : ℕ) : ℕ := 10278300827 + 2924 * v - 896 * t

noncomputable def orderCount (k : I → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i => k i = j).card

theorem sourceWeight_cast (t v : ℕ) (ht : t ≤ 629145) :
    (sourceWeight t v : ℤ) = 10278300827 - 896 * (t : ℤ) + 2924 * (v : ℤ) := by
  unfold sourceWeight
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem moments_eq_affineMoments (w s n : ℕ) :
    moments w s n =
      (affineMoments w s n n 0, affineMoments w s n n 1,
        affineMoments w s n n 3, affineMoments w s n n 4) := by
  have hterm : ∀ d ∈ Finset.range n,
      momentsAt w s d =
        (affineMomentAt w s n d 0, affineMomentAt w s n d 1,
          affineMomentAt w s n d 3, affineMomentAt w s n d 4) := by
    intro d hd
    have hlt : d < n := Finset.mem_range.mp hd
    have hcut : cut n d = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    have hdw : diagonalWidth s n d = gradeCount s d := by
      simp [diagonalWidth, gradeCount, hcut]
    have hch : diagonalChargeSum w s n d = gradeCharge w s d := by
      simp [diagonalChargeSum, diagonalIndexSum, gradeCharge, hcut, hdw, gradeCount,
        Nat.mul_comm]
    simp [momentsAt, affineMomentAt, hdw, hch]
  have h1 : (moments w s n).1 = affineMoments w s n n 0 := by
    unfold moments affineMoments
    change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h2 : (moments w s n).2.1 = affineMoments w s n n 1 := by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
      (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h3 : (moments w s n).2.2.1 = affineMoments w s n n 3 := by
    unfold moments affineMoments
    change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  have h4 : (moments w s n).2.2.2 = affineMoments w s n n 4 := by
    unfold moments affineMoments
    change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d ∈ Finset.range n, momentsAt w s d) = _
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun d hd => by rw [hterm d hd]; rfl)
  ext <;> assumption

private theorem source_rank0 :
    rankKerD 5174 1322 = 31270926924 ∧ localMoment 5174 1322 = 122250722222202 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem source_rank1 :
    rankKerD 4278 1322 = 20853054732 ∧ localMoment 4278 1322 = 69159045335674 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem source_rank2 :
    rankKerD 3382 1322 = 12558630860 ∧ localMoment 3382 1322 = 34235592275066 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem source_rank3 :
    rankKerD 3948 1322 = 17551172247 ∧ localMoment 3948 1322 = 54385034105234 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank0 :
    rankKerD 5174 1321 = 31250118321 ∧ localMoment 5174 1321 = 122157991580634 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank1 :
    rankKerD 4277 1321 = 20829097932 ∧ localMoment 4277 1321 = 69058100361363 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank2 :
    rankKerD 3380 1321 = 12534659130 ∧ localMoment 3380 1321 = 34148988037290 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem cofactor_rank3 :
    rankKerD 3945 1321 = 17511251450 ∧ localMoment 3945 1321 = 54220124778415 :=
  fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def localCost (q T H k : ℕ) : ℤ :=
  (rankKerD (depth k) 1322 : ℤ) * ((T : ℤ) + 1) - q * localMoment (depth k) 1322 -
    ((rankKerD (depth k - k) 1321 : ℤ) * ((T : ℤ) - H + 1) -
      q * localMoment (depth k - k) 1321)

private def groupedCost (q T H : ℕ) (n₀ n₁ v : ℤ) : ℤ :=
  let c := localCost q T H 2
  2097152 * c + n₀ * (localCost q T H 0 - c) + n₁ * (localCost q T H 1 - c) +
    v * (localCost q T H 3 - c)

private theorem grouped_cost (q T H : ℕ) (k : I → ℕ) (cap : ∀ i, k i ≤ 3) :
    (∑ i, localCost q T H (k i)) =
      groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3) := by
  let c := localCost q T H 2
  have term (i : I) :
      localCost q T H (k i) =
      c + (if k i = 0 then localCost q T H 0 - c else 0) +
        (if k i = 1 then localCost q T H 1 - c else 0) +
        (if k i = 3 then localCost q T H 3 - c else 0) := by
    have hk := cap i
    interval_cases k i <;> simp [c]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BinaryIRSProfile.card_index,
    orderCount, groupedCost, c]
  rfl

namespace Low35

private theorem source_early :
    affineMoments 1048575 1322 9555 1323 =
      ![875826, 771894648, 0, 809389044579276, 802711584961496973, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem source_full :
    affineMoments 1048575 1322 9555 9555 =
      ![11762646, 59979867276, 0, 62893381749517032, 402912412072581543153, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1322 9555 1323 4116 0 1322 0 1323 0 0 (by decide) _ _ source_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem source_moments :
    moments 1048575 1322 9555 =
      (11762646, 59979867276, 62893381749517032, 402912412072581543153) := by
  rw [moments_eq_affineMoments, source_full]
  rfl

private theorem cofactor_early :
    affineMoments 1048575 1321 9550 1322 =
      ![874503, 770145642, 0, 807555081487329, 800287085753943039, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactor_full :
    affineMoments 1048575 1321 9550 9550 =
      ![11747805, 59871980720, 0, 62780254619302505, 401976199165625119815, 0, 0, 0] := by
  apply extendPairReceipt 1048575 1321 9550 1322 4114 0 1321 0 1322 0 0 (by decide) _ _ cofactor_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactor_moments :
    moments 1048575 1321 9550 =
      (11747805, 59871980720, 62780254619302505, 401976199165625119815) := by
  rw [moments_eq_affineMoments, cofactor_full]
  rfl

private def sourceDimension (q T : ℕ) (W : ℤ) : ℤ :=
  (W + 1) * (((T : ℤ) + 1) * 11762646 - q * 59979867276) -
    (((T : ℤ) + 1) * 62893381749517032 - q * 402912412072581543153)

private def cofactorDimension (q T H : ℕ) (W WF : ℤ) : ℤ :=
  (W - WF + 2) * (((T : ℤ) - H + 1) * 11747805 - q * 59871980720) -
    (((T : ℤ) - H + 1) * 62780254619302505 - q * 401976199165625119815)

private def margin (q H : ℕ) (W WF n₀ n₁ v : ℤ) : ℤ :=
  let T := 61916000 * q
  sourceDimension q T W - cofactorDimension q T H W WF - 2 * groupedCost q T H n₀ n₁ v

private theorem endpoint_positive (q : ℕ) (hq : q = 1 ∨ q = 2) (upper : Bool)
    (t n₀ n₁ v : ℕ) (tHigh : t ≤ 290000) (lower : 0 ≤ t) (gap : 305124 + 2 * v ≤ t + 4 * n₀ + 2 * n₁) :
    0 < margin q ((if upper then 41 else 0) * q)
      (10278300827 - 896 * (t : ℤ) + 2924 * (v : ℤ)) ((t : ℤ) + 5242874) n₀ n₁ v := by
  have hhigh : (t : ℤ) ≤ 290000 := by exact_mod_cast tHigh
  have hl : (0 : ℤ) ≤ (t : ℤ) := by exact_mod_cast lower
  have hg : 305124 + 2 * (v : ℤ) ≤ (t : ℤ) + 4 * (n₀ : ℤ) + 2 * (n₁ : ℤ) := by
    exact_mod_cast gap
  have hn₀ : 0 ≤ (n₀ : ℤ) := by positivity
  have hn₁ : 0 ≤ (n₁ : ℤ) := by positivity
  have hv : 0 ≤ (v : ℤ) := by positivity
  rcases hq with rfl | rfl <;> cases upper <;>
    norm_num [margin, sourceDimension, cofactorDimension, groupedCost, localCost, depth,
      source_rank0.1, source_rank0.2, source_rank1.1, source_rank1.2, source_rank2.1,
      source_rank2.2, source_rank3.1, source_rank3.2, cofactor_rank0.1, cofactor_rank0.2,
      cofactor_rank1.1, cofactor_rank1.2, cofactor_rank2.1, cofactor_rank2.2,
      cofactor_rank3.1, cofactor_rank3.2] <;>
    linarith only [hl, hhigh, hg, hn₀, hn₁, hv]

private theorem margin_positive (q H : ℕ) (hq : q = 1 ∨ q = 2) (height : H ≤ 41 * q)
    (t n₀ n₁ v : ℕ) (ht : t ≤ 629145) (tHigh : t ≤ 290000) (lower : 0 ≤ t) (gap : 305124 + 2 * v ≤ t + 4 * n₀ + 2 * n₁) :
    0 < margin q H (sourceWeight t v) (t + 5242874 : ℕ) n₀ n₁ v := by
  let M := fun H => margin q H (sourceWeight t v) (t + 5242874 : ℕ) n₀ n₁ v
  have p0 : 0 < M 0 := by
    simpa only [M, sourceWeight_cast t v ht, Nat.cast_add, Nat.cast_ofNat, Bool.false_eq_true,
      ite_false, zero_mul] using endpoint_positive q hq false t n₀ n₁ v tHigh lower gap
  have p1 : 0 < M (41 * q) := by
    simpa only [M, sourceWeight_cast t v ht, Nat.cast_add, Nat.cast_ofNat, ite_true] using
      endpoint_positive q hq true t n₀ n₁ v tHigh lower gap
  have eq : (41 * (q : ℤ)) * M H =
      (41 * (q : ℤ) - H) * M 0 + (H : ℤ) * M (41 * q) := by
    unfold M margin sourceDimension cofactorDimension groupedCost localCost
    push_cast
    ring
  have h₀ : 0 ≤ 41 * (q : ℤ) - H := by omega
  have h₁ : 0 ≤ (H : ℤ) := by positivity
  have hp : 0 < 41 * (q : ℤ) := by omega
  have hR : 0 < (41 * (q : ℤ) - H) * M 0 + (H : ℤ) * M (41 * q) := by
    rcases (show 0 < (H : ℤ) ∨ 0 < 41 * (q : ℤ) - H by omega) with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
    · exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
  have hpM : 0 < (41 * (q : ℤ)) * M H := by rw [eq]; exact hR
  exact pos_of_mul_pos_right hpM hp.le

private theorem source_linear (W q T : ℕ) (hW : 1048575 * 9554 ≤ W) (r : q * 9554 ≤ T + 1) :
    (linearDimension 1048575 W 1322 q T 9554 1 : ℤ) = sourceDimension q T W := by
  have h := dimension_eq_moments 1048575 W 1322 q T 9554 1 (by decide) (by decide) hW r
  dsimp only at h
  rw [source_moments] at h
  dsimp only at h
  zify at h
  unfold sourceDimension
  linear_combination h

private theorem cofactor_linear (W WF q T H : ℕ) (hWF : WF ≤ W) (hT : H ≤ T)
    (hW : 1048575 * 9549 ≤ W - WF) (r : q * 9549 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 1321 q (T - H) 9549 2 : ℤ) =
      cofactorDimension q T H W WF := by
  have h := dimension_eq_moments 1048575 (W - WF) 1321 q (T - H) 9549 2
    (by decide) (by decide) hW r
  dsimp only at h
  rw [cofactor_moments] at h
  dsimp only at h
  zify [hWF, hT] at h
  unfold cofactorDimension
  linear_combination h

/-- With the large-gap profile inequality, the source has strictly more
columns than the local tests and the possible multiples of the model. -/
theorem slot_surplus (q H WF : ℕ) (hq : q = 1 ∨ q = 2) (height : H ≤ 41 * q)
    (lo : 5242874 ≤ WF) (hl : 5242874 ≤ WF) (hi : WF < 5532875) (k : I → ℕ) (cap : ∀ i, k i ≤ 3)
    (gap : 305124 + 2 * orderCount k 3 ≤ WF - 5242874 + 4 * orderCount k 0 + 2 * orderCount k 1) :
    let W := sourceWeight (WF - 5242874) (orderCount k 3)
    let T := 61916000 * q
    (∑ i, Fintype.card (Seeds (depth (k i)) 1322 q T)) +
        Fintype.card (TotalSlots wY (W - WF) 1321 q (T - H) 9549) <
      Fintype.card (TotalSlots wY W 1322 q T 9554) +
        ∑ i, Fintype.card (Seeds (depth (k i) - k i) 1321 q (T - H)) := by
  dsimp only
  let W := sourceWeight (WF - 5242874) (orderCount k 3)
  let T := 61916000 * q
  change (∑ i, Fintype.card (Seeds (depth (k i)) 1322 q T)) +
      Fintype.card (TotalSlots wY (W - WF) 1321 q (T - H) 9549) <
    Fintype.card (TotalSlots wY W 1322 q T 9554) +
      ∑ i, Fintype.card (Seeds (depth (k i) - k i) 1321 q (T - H))
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hsW : 1048575 * 9554 ≤ W := by dsimp [W, sourceWeight]; omega
  have hcW : 1048575 * 9549 ≤ W - WF := by dsimp [W, sourceWeight]; omega
  have hWF : WF ≤ W := by omega
  have hsT : q * 9554 ≤ T + 1 := by unfold T; rcases hq with rfl | rfl <;> decide
  have hcT : q * 9549 ≤ T - H + 1 := by unfold T; rcases hq with rfl | rfl <;> omega
  have hloc (i : I) :
      localCost q T H (k i) =
        (Fintype.card (Seeds (depth (k i)) 1322 q T) : ℤ) -
          Fintype.card (Seeds (depth (k i) - k i) 1321 q (T - H)) := by
    have hd : depth (k i) ≤ 5174 := by unfold depth; split_ifs <;> decide
    have hc := Nat.sub_le (depth (k i)) (k i)
    have hrs : q * (1322 + 2 * depth (k i)) ≤ T + 1 := by
      unfold T; rcases hq with rfl | rfl <;> omega
    have hrc : q * (1321 + 2 * (depth (k i) - k i)) ≤ T - H + 1 := by
      unfold T; rcases hq with rfl | rfl <;> omega
    have a := seeds_exact _ _ _ _ hrs
    have b := seeds_exact _ _ _ _ hrc
    unfold localCost
    zify [hT] at a b
    linarith only [a, b]
  have low := (linearDimension_bounds 1048575 W 1322 q T 9554 (by decide) hsW).1
  have high := (linearDimension_bounds 1048575 (W - WF) 1321 q (T - H) 9549 (by decide) hcW).2
  have hp := margin_positive q H hq height (WF - 5242874) (orderCount k 0) (orderCount k 1)
    (orderCount k 3) (by omega) (by omega) (by omega) gap
  rw [Nat.sub_add_cancel lo] at hp
  change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
  have hlin : (linearDimension 1048575 (W - WF) 1321 q (T - H) 9549 2 : ℤ) +
      2 * (∑ i, localCost q T H (k i)) < (linearDimension 1048575 W 1322 q T 9554 1 : ℤ) := by
    rw [source_linear W q T hsW hsT, cofactor_linear W WF q T H hWF hT hcW hcT,
      grouped_cost q T H k cap]
    unfold margin at hp
    dsimp only [T]
    linarith only [hp]
  simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
  change (∑ i, Fintype.card (Seeds (depth (k i)) 1322 q T)) +
      Fintype.card (TotalSlots 1048575 (W - WF) 1321 q (T - H) 9549) <
    Fintype.card (TotalSlots 1048575 W 1322 q T 9554) +
      ∑ i, Fintype.card (Seeds (depth (k i) - k i) 1321 q (T - H))
  omega

end Low35

end ProximityPrize.SubmissionBinaryLower.BLarge0X42
end UnitOfLarge0X42Arithmetic6430

-- Source unit Large0X42Profiles6430.lean
section UnitOfLarge0X42Profiles6430
/-! Fit-profile identities for the Large depths from the Astra 4
round-three analysis, using the pinned definition of `G_val`. -/
namespace ProximityPrize.SubmissionBinaryLower.BLarge0X42

open B6401Params (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401FactorBound (G_val)
open B6402ResidualGap (charge)
open B6407MixedGradedShear (resultantOrder)
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxRecDepth 6500

local notation "I" => BinaryIRSProfile.Index

private theorem sum_indicator (k : I → ℕ) (Az : Finset I) (j : ℕ) (c : ℤ) :
    (∑ i ∈ Az, if k i = j then c else 0) = ((Az.filter fun i => k i = j).card : ℤ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem third_filter (k : I → ℕ) (Az : Finset I) (forced : ∀ i, k i = 3 → i ∈ Az) :
    Az.filter (fun i => k i = 3) = Finset.univ.filter (fun i => k i = 3) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨forced i h, h⟩⟩

theorem gap_eq_charge (WF : ℕ) (k : I → ℕ) (Az : Finset I) :
    G_val WF k Az = (WF : ℤ) - 1048574 - ∑ i ∈ Az, charge (k i) := by
  have hsum : (∑ i ∈ Az, charge (k i)) =
      (((Az.filter fun i => k i = 1).card + 3 * (Az.filter fun i => k i = 2).card +
        5 * (Az.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((Az.filter fun i => k i = 0).card : ℤ) := by
    have term (i : I) : charge (k i) = (if k i = 1 then (1 : ℤ) else 0) +
        (if k i = 2 then 3 else 0) + (if 3 ≤ k i then 5 else 0) - (if k i = 0 then 1 else 0) := by
      unfold charge
      split_ifs <;> omega
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  unfold G_val
  rw [hsum, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide]
  ring

/-- The fitted order-zero and order-one counts are bounded by their global
counts. This gives the profile inequality used in the column surplus. -/
theorem profile_room (WF : ℕ) (lo : 5242874 ≤ WF) (k : I → ℕ) (cap : ∀ i, k i ≤ 3)
    (Az : Finset I) (many : 1479141 ≤ Az.card) (forced : ∀ i, k i = 3 → i ∈ Az)
    (gap : 62001 ≤ G_val WF k Az) :
    305124 + 2 * orderCount k 3 ≤ WF - 5242874 + 4 * orderCount k 0 + 2 * orderCount k 1 := by
  have term (i : I) : charge (k i) = 3 - (if k i = 0 then 4 else 0) -
      (if k i = 1 then 2 else 0) + (if k i = 3 then 2 else 0) := by
    have h := cap i
    interval_cases hki : k i <;> norm_num [charge]
  have hsum : (∑ i ∈ Az, charge (k i)) =
      3 * (Az.card : ℤ) - 4 * ((Az.filter fun i => k i = 0).card : ℤ) -
        2 * ((Az.filter fun i => k i = 1).card : ℤ) + 2 * (orderCount k 3 : ℤ) := by
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      sum_indicator, third_filter k Az forced, orderCount]
    ring
  have count_le (j : ℕ) : (Az.filter fun i => k i = j).card ≤ orderCount k j := by
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have h₀ := count_le 0
  have h₁ := count_le 1
  rw [gap_eq_charge, hsum] at gap
  omega

/-- The interpolation weight is strictly below the available primary load. -/
theorem profileUpper43 (WF : ℕ) (lo : 5242874 ≤ WF) (k : I → ℕ) (cap : ∀ i, k i ≤ 3)
    (Az : Finset I) (many : 1479141 ≤ Az.card) (forced : ∀ i, k i = 3 → i ∈ Az)
    (narrow43 : WF - 5242874 + 4 * orderCount k 0 + 2 * orderCount k 1 < 432000) :
    G_val WF k Az ≤ 189000 := by
  have term (i : I) : charge (k i) = 3 - (if k i = 0 then 4 else 0) -
      (if k i = 1 then 2 else 0) + (if k i = 3 then 2 else 0) := by
    have h := cap i
    interval_cases hki : k i <;> norm_num [charge]
  have hsum : (∑ i ∈ Az, charge (k i)) =
      3 * (Az.card : ℤ) - 4 * ((Az.filter fun i => k i = 0).card : ℤ) -
        2 * ((Az.filter fun i => k i = 1).card : ℤ) + 2 * (orderCount k 3 : ℤ) := by
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      sum_indicator, third_filter k Az forced, orderCount]
    ring
  have count_le (j : ℕ) : (Az.filter fun i => k i = j).card ≤ orderCount k j := by
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have h₀ := count_le 0
  have h₁ := count_le 1
  rw [gap_eq_charge, hsum]
  omega

theorem fit_load (WF : ℕ) (lo : 5242874 ≤ WF) (hi : WF < 5872020)
    (k : I → ℕ) (cap : ∀ i, k i ≤ 3)
    (Az : Finset I) (many : 1479141 ≤ Az.card) (forced : ∀ i, k i = 3 → i ∈ Az)
    (gap : 62001 ≤ G_val WF k Az) :
    sourceWeight (WF - 5242874) (orderCount k 3) < ∑ i ∈ Az, 2 * depth (k i) := by
  have term (i : I) : ((2 * depth (k i) : ℕ) : ℤ) =
      9452 - 896 * charge (k i) + (if k i = 3 then 2924 else 0) := by
    have h := cap i
    interval_cases hki : k i <;> norm_num [charge, depth]
  have hsum : ((∑ i ∈ Az, 2 * depth (k i) : ℕ) : ℤ) =
      9452 * (Az.card : ℤ) - 896 * (∑ i ∈ Az, charge (k i)) + 2924 * (orderCount k 3 : ℤ) := by
    rw [Nat.cast_sum]
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, sum_indicator, third_filter k Az forced, orderCount]
    ring
  have hW := sourceWeight_cast (WF - 5242874) (orderCount k 3) (by omega)
  rw [gap_eq_charge] at gap
  omega

private theorem gap_le (WF : ℕ) (hi : WF < 5872020) (k : I → ℕ) (Az : Finset I) :
    G_val WF k Az ≤ 5872020 - 1048574 + 2097152 := by
  have h := Finset.sum_le_sum (s := Az) (fun i (_ : i ∈ Az) => show -1 ≤ charge (k i) by
    unfold charge; omega)
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  have hc := Finset.card_le_card (Finset.subset_univ Az)
  rw [Finset.card_univ, BinaryIRSProfile.card_index] at hc
  rw [gap_eq_charge]
  omega

/-- Order surplus at the four Large depths, summed on an actual fit set. -/
theorem fit_order (k : I → ℕ) (cap : ∀ i, k i ≤ 3)
    (Az : Finset I) (forced : ∀ i, k i = 3 → i ∈ Az) (ord : I → ℕ)
    (hord : ∀ i, resultantOrder (depth (k i)) (k i) 1322 ≤ ord i) :
    9452 * (Az.card : ℤ) + 426 * (∑ i ∈ Az, charge (k i)) + 2924 * (orderCount k 3 : ℤ) ≤
      ∑ i ∈ Az, (ord i : ℤ) := by
  have term (i : I) : 9452 + 426 * charge (k i) + (if k i = 3 then 2924 else 0) ≤
      (ord i : ℤ) := by
    have h : (resultantOrder (depth (k i)) (k i) 1322 : ℤ) ≤ (ord i : ℤ) := by
      exact_mod_cast hord i
    have hk := cap i
    interval_cases hki : k i <;> norm_num [charge, depth, resultantOrder] at h ⊢ <;> exact h
  have h := Finset.sum_le_sum (s := Az) (fun i _ => term i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    sum_indicator, third_filter k Az forced] at h
  rw [orderCount, mul_comm 9452 (Az.card : ℤ), mul_comm 2924]
  exact h

theorem weight_cap (WF v W : ℕ) (hi : WF < 5872020) (hv : v ≤ 59988)
    (hW : W ≤ sourceWeight (WF - 5242874) v + 1322 * (WF - (wY - 1))) :
    W ≤ 16266586109 := by
  change W ≤ sourceWeight (WF - 5242874) v + 1322 * (WF - 1048574) at hW
  unfold sourceWeight at hW
  omega

theorem deficit (WF W : ℕ) (lo : 5242874 ≤ WF) (hi : WF < 5872020)
    (k : I → ℕ) (Az : Finset I) (ord : I → ℕ)
    (hW : W ≤ sourceWeight (WF - 5242874) (orderCount k 3) + 1322 * (WF - (wY - 1)))
    (bounded : G_val WF k Az ≤ 189000)
    (hord : 9452 * (Az.card : ℤ) + 426 * (∑ i ∈ Az, charge (k i)) + 2924 * (orderCount k 3 : ℤ) ≤
      ∑ i ∈ Az, (ord i : ℤ)) :
    (W : ℤ) - (∑ i ∈ Az, (ord i : ℤ)) + 2 * (4726 : ℤ) * ((Az.card : ℤ) - 1479141) ≤
      136066896 := by
  have hg := bounded
  rw [gap_eq_charge] at hg
  have hWs := sourceWeight_cast (WF - 5242874) (orderCount k 3) (by omega)
  change W ≤ _ + 1322 * (WF - 1048574) at hW
  omega

end ProximityPrize.SubmissionBinaryLower.BLarge0X42
end UnitOfLarge0X42Profiles6430
