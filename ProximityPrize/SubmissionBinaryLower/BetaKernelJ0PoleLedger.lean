import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0BigPoles
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0RootLedger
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
