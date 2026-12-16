import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0NodeTotals
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0DivisorBudgets
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407TerminalResultant
open B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 3300000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
local notation "J" => algebraMap L[X] (FractionRing L[X])

theorem sum_palette {T : Type*} {s : Finset T} {n : ℕ}
    (tag : T → Fin n) (f : Fin n → T → ℤ) :
    (∑ k, ∑ x∈s.filter (fun x => tag x=k), f k x) = ∑ x∈s, f (tag x) x := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [eq_comm]

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}

theorem NodeRootAssignment.sum_groups {data : NativeFlatBetaData S p q r} {s : Finset I}
    (a : NodeRootAssignment data s) (f : Fin 3 → Fin 7 → I → ℤ) :
    (∑ k, ∑ c, ∑ i∈a.group k c, f k c i)=∑ i∈s, f (nodeKindIndex (D.k i)) (a.tag i) i := by
  have inner (k : Fin 3) : (∑ c, ∑ i∈a.group k c, f k c i)=
      ∑ i∈s.filter (fun i => nodeKindIndex (D.k i)=k), f k (a.tag i) i := by
    simp only [NodeRootAssignment.group,Finset.filter_filter]
    simpa only [Finset.filter_filter] using
      (sum_palette (s:=s.filter fun i => nodeKindIndex (D.k i)=k) a.tag (f k))
  simp only [inner]
  exact sum_palette (fun i => nodeKindIndex (D.k i)) (fun k i => f k (a.tag i) i)

theorem ExteriorRootAssignment.sum_groups {data : NativeFlatBetaData S p q r} {s : Finset L}
    (a : ExteriorRootAssignment data s) (f : Fin 3 → L → ℤ) :
    (∑ k, ∑ x∈a.group k, f k x)=∑ x∈s, f (a.tag x) x :=
  sum_palette a.tag f

theorem sum_beta_roots_split (data : NativeFlatBetaData S p q r) (f : L → ℤ) :
    (∑ x∈betaRoots data,f x) =
      (∑ x∈exteriorRoots data,f x)+(∑ i∈nodeRoots data,f (nativeDomainEmbedding i)) := by
  have disj : Disjoint (exteriorRoots data) ((nodeRoots data).map nativeDomainEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨i,_,ei⟩ := Finset.mem_map.mp h
    exact exteriorRoots_outside data x hx i ei
  rw [betaRoots_partition,Finset.sum_union disj,Finset.sum_map]

theorem node_leading_mapped (D : KerD45Data) (i : I) :
    leadingOrder D (nativeDomainEmbedding i)=nodeLeading D i := by
  unfold leadingOrder nodeLeading
  change (((D.gj 2).map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)=_
  rw [←eq_rootMultiplicity_map (jK).injective]

theorem node_middle_mapped (D : KerD45Data) (bn : D.gj 1≠0) (i : I) :
    middleOrder D (nativeDomainEmbedding i)=nodeMiddle D i := by
  have Mn : Ndom≠0 := fun z => by have e := locator_degree; rw [z,natDegree_zero] at e; omega
  have mapNe (t : Fld[X]) (tn : t≠0) : planeMap t≠0 := by
    intro z
    exact tn ((IsFractionRing.injective Fld[X] (FractionRing Fld[X])) (by simpa using z))
  have h := div_ne_zero (mapNe _ bn) (mapNe _ Mn)
  unfold middleOrder nodeMiddle
  change ord (jK (BinaryIRSProfile.domain i)) (J ((D.gj 1).map jK)/J (Ndom.map jK))=_
  rw [←extend_algebraMap jK (D.gj 1),←extend_algebraMap jK Ndom,←map_div₀]
  exact ord_extend jK _ _ h

theorem exterior_middle_eq (D : KerD45Data) (bn : D.gj 1≠0) (x : L) (out : Outside x) :
    middleOrder D x=middleExteriorOrder D x := by
  have unit := map_locator_at x out
  have mn : Ndom.map jK≠0 := fun z => unit (by rw [z,eval_zero])
  have bn' := (Polynomial.map_ne_zero_iff (jK).injective).mpr bn
  unfold middleOrder middleExteriorOrder
  rw [ord_fraction _ bn' mn,rootMultiplicity_eq_zero unit,Nat.cast_zero,sub_zero]

theorem original_root_source_order (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i,D.k i≤4) (i : I) (hi : i∈nodeRoots data) :
    sourceOrder data (nativeDomainEmbedding i)=1 := by
  obtain ⟨_,_,_,_,row⟩ := native_beta_node_orders data i (cap i) G.middle G.qNonzero
    G.pSquare G.qSquare G.rSquare
  have pos := (Finset.mem_filter.mp hi).2
  unfold sourceOrder
  change ((data.source.map jK).rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ)=1
  rw [←eq_rootMultiplicity_map (jK).injective]
  have h := row.source_order
  change 0<(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ) at pos
  rw [if_pos pos] at h
  exact h

theorem exterior_root_source_order (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (x : L) (hx : x∈exteriorRoots data) : sourceOrder data x=0 := by
  obtain ⟨_,_,row⟩ := native_beta_exterior_orders data G.middle G.qNonzero
    G.pSquare G.qSquare G.rSquare x (exteriorRoots_outside data x hx)
  exact row.source_unit_at_denominator_root ((mem_betaRoots data x).mp (Finset.mem_sdiff.mp hx).1)

theorem root_determinant_order (data : NativeFlatBetaData S p q r)
    (G : PlaceInputs D p q r) (cap : ∀ i,D.k i≤4) (x : L) :
    ord x (extend jK data.rootK)=leadingOrder D x+2*ROrder data x := by
  rcases native_beta_geometric_rows data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare cap x with
    ⟨i,hi,m,hm,row,shape⟩ | ⟨out,m,row,poles⟩
  · exact row.determinant_order
  · exact row.determinant_order

theorem level_zero_allowance_outside (D : KerD45Data) (x : L) (out : Outside x) :
    betaLevelZeroPlaceAllowance D x=0 := by
  unfold betaLevelZeroPlaceAllowance
  rw [dif_neg (fun ⟨i,h⟩ => out i h)]

theorem level_zero_allowance_node (D : KerD45Data) (i : I) :
    betaLevelZeroPlaceAllowance D (nativeDomainEmbedding i)=betaLevelZeroNodeAllowance (D.k i) := by
  unfold betaLevelZeroPlaceAllowance
  have e : ∃ k : I,jK (BinaryIRSProfile.domain k)=nativeDomainEmbedding i := ⟨i,rfl⟩
  rw [dif_pos e]
  have ei : Classical.choose e=i := nativeDomainEmbedding.injective (Classical.choose_spec e)
  rw [ei]

theorem node_allowance_kind (k : ℕ) :
    betaLevelZeroNodeAllowance k=(nodeKindIndex k : ℕ)+1 := by
  unfold betaLevelZeroNodeAllowance nodeKindIndex
  split_ifs <;> decide

/-- The complete numerator multiplicity and signed R-order are unchanged
when passing from native places to the exterior and original groups. -/
theorem root_totals_exact (data : NativeFlatBetaData S p q r)
    (ext : ExteriorRootAssignment data (exteriorRoots data))
    (node : NodeRootAssignment data (nodeRoots data)) :
    (∑ j, (ext.totals j).tau)+(∑ k,∑ c,(node.totals k c).tau)=data.d.natDegree ∧
    (∑ j, (ext.totals j).ROrder)+(∑ k,∑ c,(node.totals k c).ROrder)=
      ∑ x∈betaRoots data,ROrder data x := by
  constructor
  · simp only [ExteriorRootAssignment.totals,NodeRootAssignment.totals]
    rw [ext.sum_groups (fun _ => tauOrder data),node.sum_groups (fun _ _ => nodeTau data)]
    rw [←tau_exact_degree data,sum_beta_roots_split]
    simp only [node_tau_mapped]
  · simp only [ExteriorRootAssignment.totals,NodeRootAssignment.totals]
    rw [ext.sum_groups (fun _ => ROrder data),node.sum_groups (fun _ _ => nodeROrder data),
      sum_beta_roots_split]
    simp only [node_rOrder_mapped]

theorem root_phi_sums (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (cap : ∀ i,D.k i≤4)
    (ext : ExteriorRootAssignment data (exteriorRoots data))
    (node : NodeRootAssignment data (nodeRoots data)) :
    (∑ j, ((ext.totals j).leading+(ext.totals j).middle))+
      (∑ k,∑ c,((node.totals k c).leading+(node.totals k c).middle-
        (nodeShift k+1)*(node.totals k c).count)) ≤ 2*betaFirstDegree data := by
  have exactExt (x : L) (hx : x∈exteriorRoots data) :
      leadingOrder D x+middleOrder D x-sourceOrder data x=leadingOrder D x+middleExteriorOrder D x := by
    rw [exterior_middle_eq D G.middle x (exteriorRoots_outside data x hx),
      exterior_root_source_order data G x hx,sub_zero]
  have exactNode (i : I) (hi : i∈nodeRoots data) :
      leadingOrder D (nativeDomainEmbedding i)+middleOrder D (nativeDomainEmbedding i)-
      sourceOrder data (nativeDomainEmbedding i)=nodeLeading D i+nodeMiddle D i-1 := by
    rw [node_leading_mapped,node_middle_mapped D G.middle,
      original_root_source_order data G cap i hi]
  have extTerm (b : Fin 3) : (ext.totals b).leading+(ext.totals b).middle =
      ∑ x∈ext.group b,(leadingOrder D x+middleExteriorOrder D x) := by
    simp only [ExteriorRootAssignment.totals,Finset.sum_add_distrib]
  have nodeTerm (k : Fin 3) (c : Fin 7) : (node.totals k c).leading+(node.totals k c).middle-
      (nodeShift k+1)*(node.totals k c).count =
      ∑ i∈node.group k c,(nodeLeading D i+nodeMiddle D i-1) := by
    simp only [NodeRootAssignment.totals,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,nsmul_eq_mul]
    ring
  simp only [extTerm,nodeTerm]
  rw [ext.sum_groups (fun _ x => leadingOrder D x+middleExteriorOrder D x),
    node.sum_groups (fun _ _ i => nodeLeading D i+nodeMiddle D i-1)]
  have h := beta_level_zero_first_budget data G cap
  rw [sum_beta_roots_split] at h
  rw [Finset.sum_congr rfl exactExt,Finset.sum_congr rfl exactNode] at h
  exact h

theorem root_theta_sums (data : NativeFlatBetaData S p q r) (G : PlaceInputs D p q r)
    (cap : ∀ i,D.k i≤4) (diff : (data.d*data.e).derivative≠0)
    (ext : ExteriorRootAssignment data (exteriorRoots data))
    (node : NodeRootAssignment data (nodeRoots data)) :
    2*(data.d.natDegree:ℚ) ≤ 8*(data.e.natDegree:ℚ)+
      ((data.source.natDegree:ℚ)-8*data.e.natDegree)/2+
      ((∑ j,((ext.totals j).leading+2*(ext.totals j).ROrder)):ℤ)+
      ((∑ k,∑ c,((node.totals k c).leading+2*(node.totals k c).ROrder+
        ((k.val:ℤ)+1)*(node.totals k c).count)):ℤ) := by
  have extTerm (b : Fin 3) : (ext.totals b).leading+2*(ext.totals b).ROrder =
      ∑ x∈ext.group b,(leadingOrder D x+2*ROrder data x) := by
    simp only [ExteriorRootAssignment.totals,Finset.sum_add_distrib,Finset.mul_sum]
  have nodeTerm (k : Fin 3) (c : Fin 7) :
      (node.totals k c).leading+2*(node.totals k c).ROrder+
      ((k.val:ℤ)+1)*(node.totals k c).count =
      ∑ i∈node.group k c,(nodeLeading D i+2*nodeROrder data i+((k.val:ℤ)+1)) := by
    simp only [NodeRootAssignment.totals,Finset.sum_add_distrib,Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul]
    ring
  have ex : (∑ x∈betaRoots data,
       (ord x (extend jK data.rootK)+betaLevelZeroPlaceAllowance D x)) =
       (∑ b,((ext.totals b).leading+2*(ext.totals b).ROrder))+
       (∑ k,∑ c,((node.totals k c).leading+2*(node.totals k c).ROrder+
         ((k.val:ℤ)+1)*(node.totals k c).count)) := by
    simp only [extTerm,nodeTerm]
    rw [ext.sum_groups (fun _ x => leadingOrder D x+2*ROrder data x),
      node.sum_groups (fun k _ i => nodeLeading D i+2*nodeROrder data i+((k.val:ℤ)+1)),
      sum_beta_roots_split]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro x hx
      rw [root_determinant_order data G cap,level_zero_allowance_outside D x (exteriorRoots_outside data x hx),add_zero]
    · apply Finset.sum_congr rfl
      intro i _
      rw [root_determinant_order data G cap, node_leading_mapped,node_rOrder_mapped,
        level_zero_allowance_node,node_allowance_kind]
  have h := beta_level_zero_theta_budget data G cap diff
  rw [Finset.sum_add_distrib] at ex
  have eq := congrArg (fun z : ℤ => (z:ℚ)) ex
  push_cast at eq ⊢
  linarith only [h,eq]


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
