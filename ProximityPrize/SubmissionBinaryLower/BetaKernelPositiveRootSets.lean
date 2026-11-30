import ProximityPrize.SubmissionBinaryLower.BetaKernelLevelOneRootBoxH16UniformPart3
import ProximityPrize.SubmissionBinaryLower.BetaKernelNativeFrobenius
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0BigPoles
set_option Elab.async false

-- merged module BetaKernelLevelOneNodeAggregates
section Merged_BetaKernelLevelOneNodeAggregates
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open B6407NativePlace

set_option maxRecDepth 5500

inductive PositiveRootBucket
  | bounded
  | remainder
  | highPole
  | largeOrder

/-- The four unforced buckets used at each positive Frobenius level. -/
def positiveRootBucket (size : PositiveRootBucket) (H tau a middle rho : ℤ) : Prop :=
  match size with
  | .bounded => tau=H ∧ a+middle≤2*H+16 ∧ rho≤H/2+4
  | .remainder => tau=H ∧ 2*H+17≤a+middle
  | .highPole => tau=H ∧ H/2+5≤rho
  | .largeOrder => 2*H≤tau

theorem positive_root_bucket_exists (H tau a middle rho : ℤ)
    (pos : 0<H) (root : 0<tau) (divides : H∣tau) :
    ∃ b, positiveRootBucket b H tau a middle rho := by
  by_cases same : tau=H
  · by_cases width : a+middle≤2*H+16
    · by_cases pole : rho≤H/2+4
      · exact ⟨.bounded,same,width,pole⟩
      · exact ⟨.highPole,same,by omega⟩
    · exact ⟨.remainder,same,by omega⟩
  · obtain ⟨v,eq⟩ := divides
    have vp : 0<v := (mul_pos_iff.mp (eq ▸ root)).resolve_right (fun a => (not_lt_of_ge pos.le) a.1) |>.2
    have v2 : 2≤v := by
      have v1 : v≠1 := fun one => same (by rw [eq,one,mul_one])
      omega
    refine ⟨.largeOrder,?_⟩
    change 2*H≤tau
    rw [eq,mul_comm 2]
    exact mul_le_mul_of_nonneg_left v2 pos.le


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneNodeAggregates

-- merged module BetaKernelPositiveRootSets
section Merged_BetaKernelPositiveRootSets
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
open scoped BigOperators

set_option maxRecDepth 6400
set_option maxHeartbeats 3000000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
variable {data : NativeFlatBetaData S p q r}

noncomputable def boundedPositiveNodes (F : NativeRootLevel data) : Finset I :=
  (nodeRoots data).filter fun i =>
    positiveRootBucket .bounded F.modeledOrder (nodeTau data i) (nodeLeading D i)
      (nodeMiddle D i) (nodeROrder data i)

noncomputable def boundedPositiveExterior (F : NativeRootLevel data) : Finset L :=
  (exteriorRoots data).filter fun x =>
    positiveRootBucket .bounded F.modeledOrder (tauOrder data x) (leadingOrder D x)
      (middleExteriorOrder D x) (ROrder data x)

theorem native_positive_node_bucket (F : NativeRootLevel data) (i : I) (hi : i∈nodeRoots data) :
    ∃ b, positiveRootBucket b F.modeledOrder (nodeTau data i) (nodeLeading D i)
      (nodeMiddle D i) (nodeROrder data i) := by
  have divides := F.modeled_root_divides (nativeDomainEmbedding i)
  rw [node_tau_mapped] at divides
  exact positive_root_bucket_exists _ _ _ _ _ (by exact_mod_cast F.modeled_order_pos)
    (Finset.mem_filter.mp hi).2 divides

theorem native_positive_exterior_bucket (F : NativeRootLevel data) (x : L) (hx : x∈exteriorRoots data) :
    ∃ b, positiveRootBucket b F.modeledOrder (tauOrder data x) (leadingOrder D x)
      (middleExteriorOrder D x) (ROrder data x) :=
  positive_root_bucket_exists _ _ _ _ _ (by exact_mod_cast F.modeled_order_pos)
    ((mem_betaRoots data x).mp (Finset.mem_sdiff.mp hx).1) (F.modeled_root_divides x)

/-- The bounded original-root inputs are the actual numerator, leading,
and middle orders. Normalization at original order zero preserves the
local geometric constraints. -/
theorem native_positive_node_box (F : NativeRootLevel data) (G : PlaceInputs D p q r)
    (cap : ∀ i,D.k i≤4) (i : I) (hi : i∈boundedPositiveNodes F) :
    ∃ m : ℤ, LevelOneNodeBox (nodeKind (D.k i)) (2*(F.modeledOrder:ℤ)+16)
      ((F.modeledOrder:ℤ)/2+4) F.modeledOrder
      (nodeLeading D i) (nodeMiddle D i) (nodeROrder data i) m
      (q.rootMultiplicity (BinaryIRSProfile.domain i)) := by
  let x := BinaryIRSProfile.domain i
  have slot : nodeTau data i=F.modeledOrder ∧
      nodeLeading D i+nodeMiddle D i≤2*(F.modeledOrder:ℤ)+16 ∧
      nodeROrder data i≤(F.modeledOrder:ℤ)/2+4 := (Finset.mem_filter.mp hi).2
  have positive : 0<nodeTau data i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  obtain ⟨liftY,_,_,_,row,shape⟩ := native_beta_node_orders_and_root_shape data i (cap i)
    G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
  let m := -ord x (planeValue S+planeMap liftY)
  have rows : BetaNodeOrders (D.k i) (nodeLeading D i) (nodeMiddle D i) (nodeROrder data i)
      (nodeTau data i) (data.source.rootMultiplicity x) (q.rootMultiplicity x) (ord x data.rootK) m := row
  have win : ∃ value : ℤ, (D.k i=0 → 0≤value) ∧
      BetaNodeOrders (D.k i) (nodeLeading D i) (nodeMiddle D i) (nodeROrder data i)
        (nodeTau data i) (data.source.rootMultiplicity x) (q.rootMultiplicity x) (ord x data.rootK) value := by
    by_cases zero : D.k i=0
    · have rr : BetaNodeOrders 0 (nodeLeading D i) (nodeMiddle D i) (nodeROrder data i)
          (nodeTau data i) (data.source.rootMultiplicity x) (q.rootMultiplicity x) (ord x data.rootK) m := by
        simpa only [zero] using rows
      exact ⟨max 0 m,fun _ => le_max_left _ _,by simpa only [zero] using rr.zero_contact_truncate⟩
    · exact ⟨m,fun e => (zero e).elim,rows⟩
  obtain ⟨v,v0,wr⟩ := win
  have h := levelOneNodeBox_of_native (width:=2*(F.modeledOrder:ℤ)+16)
    (poleCap:=(F.modeledOrder:ℤ)/2+4) wr positive slot.2.1 slot.2.2 v0
  rw [slot.1] at h
  exact ⟨v,h⟩

theorem native_positive_exterior_box (F : NativeRootLevel data) (G : PlaceInputs D p q r)
    (x : L) (hx : x∈boundedPositiveExterior F) :
    ∃ m : ℤ, PositiveExteriorRootBox (2*(F.modeledOrder:ℤ)+16)
      ((F.modeledOrder:ℤ)/2+4) F.modeledOrder
      (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) m
      ((q.map jK).rootMultiplicity x) := by
  have slot : tauOrder data x=F.modeledOrder ∧
      leadingOrder D x+middleExteriorOrder D x≤2*(F.modeledOrder:ℤ)+16 ∧
      ROrder data x≤(F.modeledOrder:ℤ)/2+4 := (Finset.mem_filter.mp hx).2
  have root := (Finset.mem_filter.mp hx).1
  have positive := (mem_betaRoots data x).mp (Finset.mem_sdiff.mp root).1
  obtain ⟨liftY,_,rows⟩ := native_beta_exterior_orders data G.middle G.qNonzero
    G.pSquare G.qSquare G.rSquare x (exteriorRoots_outside data x root)
  let m := -ord x (extend jK (planeValue S)+algebraMap L[X] (FractionRing L[X]) liftY)
  have wr : BetaExteriorOrders (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x)
      (tauOrder data x) ((data.source.map jK).rootMultiplicity x) ((q.map jK).rootMultiplicity x)
      (ord x (extend jK data.rootK)) m := rows
  have h := positiveExteriorRootBox_of_native (width:=2*(F.modeledOrder:ℤ)+16)
    (poleCap:=(F.modeledOrder:ℤ)/2+4) wr positive slot.2.1 slot.2.2
  rw [slot.1] at h
  exact ⟨m,h⟩

noncomputable def positiveNodeTag (F : NativeRootLevel data) (i : I) : PositiveRootBucket :=
  if hi : i∈nodeRoots data then Classical.choose (native_positive_node_bucket F i hi)
  else .bounded

noncomputable def positiveExteriorTag (F : NativeRootLevel data) (x : L) : PositiveRootBucket :=
  if hx : x∈exteriorRoots data then Classical.choose (native_positive_exterior_bucket F x hx)
  else .bounded

noncomputable def positiveNodeGroup (F : NativeRootLevel data) (bucket : PositiveRootBucket) : Finset I :=
  (nodeRoots data).filter fun i => positiveNodeTag F i=bucket

noncomputable def positiveExteriorGroup (F : NativeRootLevel data) (bucket : PositiveRootBucket) : Finset L :=
  (exteriorRoots data).filter fun x => positiveExteriorTag F x=bucket

theorem positive_node_group_spec (F : NativeRootLevel data) (bucket : PositiveRootBucket)
    (i : I) (hi : i∈positiveNodeGroup F bucket) :
    positiveRootBucket bucket F.modeledOrder (nodeTau data i) (nodeLeading D i)
      (nodeMiddle D i) (nodeROrder data i) := by
  obtain ⟨root,eq⟩ := Finset.mem_filter.mp hi
  unfold positiveNodeTag at eq
  rw [dite_eq_left root] at eq
  rw [←eq]
  exact Classical.choose_spec (native_positive_node_bucket F i root)

theorem positive_exterior_group_spec (F : NativeRootLevel data) (bucket : PositiveRootBucket)
    (x : L) (hx : x∈positiveExteriorGroup F bucket) :
    positiveRootBucket bucket F.modeledOrder (tauOrder data x) (leadingOrder D x)
      (middleExteriorOrder D x) (ROrder data x) := by
  obtain ⟨root,eq⟩ := Finset.mem_filter.mp hx
  unfold positiveExteriorTag at eq
  rw [dite_eq_left root] at eq
  rw [←eq]
  exact Classical.choose_spec (native_positive_exterior_bucket F x root)

theorem bounded_positive_node_group (F : NativeRootLevel data) :
    positiveNodeGroup F .bounded=boundedPositiveNodes F := by
  ext i
  constructor
  · intro h
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,positive_node_group_spec F .bounded i h⟩
  · intro h
    obtain ⟨root,bounds⟩ := Finset.mem_filter.mp h
    have pos : 0<(F.modeledOrder:ℤ) := by exact_mod_cast F.modeled_order_pos
    have r : positiveRootBucket .bounded F.modeledOrder (nodeTau data i) (nodeLeading D i)
        (nodeMiddle D i) (nodeROrder data i) := bounds
    obtain ⟨tau,cut,pole⟩ := r
    apply Finset.mem_filter.mpr
    refine ⟨root,?_⟩
    cases eq : positiveNodeTag F i
    · rfl
    all_goals
      have other := positive_node_group_spec F _ i (Finset.mem_filter.mpr ⟨root,eq⟩)
      dsimp only [positiveRootBucket] at other
      omega

theorem bounded_positive_exterior_group (F : NativeRootLevel data) :
    positiveExteriorGroup F .bounded=boundedPositiveExterior F := by
  ext x
  constructor
  · intro h
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,positive_exterior_group_spec F .bounded x h⟩
  · intro h
    obtain ⟨root,bounds⟩ := Finset.mem_filter.mp h
    have pos : 0<(F.modeledOrder:ℤ) := by exact_mod_cast F.modeled_order_pos
    have r : positiveRootBucket .bounded F.modeledOrder (tauOrder data x) (leadingOrder D x)
        (middleExteriorOrder D x) (ROrder data x) := bounds
    obtain ⟨tau,cut,pole⟩ := r
    apply Finset.mem_filter.mpr
    refine ⟨root,?_⟩
    cases eq : positiveExteriorTag F x
    · rfl
    all_goals
      have other := positive_exterior_group_spec F _ x (Finset.mem_filter.mpr ⟨root,eq⟩)
      dsimp only [positiveRootBucket] at other
      omega


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelPositiveRootSets
