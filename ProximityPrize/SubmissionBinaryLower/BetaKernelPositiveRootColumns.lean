import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveRootSets
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0RootLedger
set_option Elab.async false

-- merged module BetaKernelPositiveRootTotals
section Merged_BetaKernelPositiveRootTotals
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 3100000

local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index

def PositiveRootBucket.index : PositiveRootBucket → Fin 4
  | .bounded => 0
  | .remainder => 1
  | .highPole => 2
  | .largeOrder => 3

def positiveRootBucketAt (i : Fin 4) : PositiveRootBucket :=
  match i.val with
  | 0 => .bounded
  | 1 => .remainder
  | 2 => .highPole
  | _ => .largeOrder

theorem bucket_at_index (b : PositiveRootBucket) : positiveRootBucketAt b.index=b := by cases b <;> rfl

theorem index_bucket_at (i : Fin 4) : (positiveRootBucketAt i).index=i := by fin_cases i <;> rfl

private theorem bucket_index_iff (b : PositiveRootBucket) (i : Fin 4) :
    b.index=i ↔ b=positiveRootBucketAt i :=
  ⟨fun h => by rw [←h,bucket_at_index],fun h => by rw [h,index_bucket_at]⟩

def bucketTotals (bucket : PositiveRootBucket) (H n tau a middle rho : ℤ) : Prop :=
  match bucket with
  | .bounded => tau=H*n ∧ a+middle≤(2*H+16)*n ∧ rho≤(H/2+4)*n
  | .remainder => tau=H*n ∧ (2*H+17)*n≤a+middle
  | .highPole => tau=H*n ∧ (H/2+5)*n≤rho
  | .largeOrder => 2*H*n≤tau

theorem sum_bucket_totals {T₀ : Type*} (s : Finset T₀) (bucket : PositiveRootBucket)
    (H : ℤ) (tau a middle rho : T₀ → ℤ)
    (fits : ∀ x∈s, positiveRootBucket bucket H (tau x) (a x) (middle x) (rho x)) :
    bucketTotals bucket H s.card (∑ x∈s,tau x) (∑ x∈s,a x) (∑ x∈s,middle x) (∑ x∈s,rho x) := by
  cases bucket <;> dsimp only [bucketTotals,positiveRootBucket] at fits ⊢
  · have t := Finset.sum_congr (rfl : s=s) (fun x hx => (fits x hx).1)
    have le := Finset.sum_le_sum (fun x hx => (fits x hx).2.1)
    have h := Finset.sum_le_sum (fun x hx => (fits x hx).2.2)
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at t le h
    exact ⟨by linarith only [t,mul_comm (s.card:ℤ) H],
      by linarith only [le,mul_comm (s.card:ℤ) (2*H+16)],
      by linarith only [h,mul_comm (s.card:ℤ) (H/2+4)]⟩
  · have t := Finset.sum_congr (rfl : s=s) (fun x hx => (fits x hx).1)
    have le := Finset.sum_le_sum (fun x hx => (fits x hx).2)
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at t le
    exact ⟨by linarith only [t,mul_comm (s.card:ℤ) H],
      by linarith only [le,mul_comm (s.card:ℤ) (2*H+17)]⟩
  · have t := Finset.sum_congr (rfl : s=s) (fun x hx => (fits x hx).1)
    have le := Finset.sum_le_sum (fun x hx => (fits x hx).2)
    simp only [Finset.sum_const,nsmul_eq_mul] at t le
    exact ⟨by linarith only [t,mul_comm (s.card:ℤ) H],
      by linarith only [le,mul_comm (s.card:ℤ) (H/2+5)]⟩
  · have le := Finset.sum_le_sum fits
    simp only [Finset.sum_const,nsmul_eq_mul] at le
    linarith only [le,mul_comm (s.card:ℤ) (2*H)]

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
variable {data : NativeFlatBetaData S p q r}

def NodeRootAssignment.restrict {s v : Finset I} (A : NodeRootAssignment data s)
    (sub : v⊆s) : NodeRootAssignment data v :=
  ⟨A.tag,A.m,fun i hi => A.fits i (sub hi)⟩

def ExteriorRootAssignment.restrict {s v : Finset L} (A : ExteriorRootAssignment data s)
    (sub : v⊆s) : ExteriorRootAssignment data v :=
  ⟨A.tag,A.m,fun x hx => A.positive x (sub hx),fun x hx => A.shape x (sub hx)⟩

noncomputable def NodeRootAssignment.positivePart (A : NodeRootAssignment data (nodeRoots data))
    (F : NativeRootLevel data) (bucket : PositiveRootBucket) :
    NodeRootAssignment data (positiveNodeGroup F bucket) :=
  A.restrict (Finset.filter_subset _ _)

noncomputable def ExteriorRootAssignment.positivePart (A : ExteriorRootAssignment data (exteriorRoots data))
    (F : NativeRootLevel data) (bucket : PositiveRootBucket) :
    ExteriorRootAssignment data (positiveExteriorGroup F bucket) :=
  A.restrict (Finset.filter_subset _ _)

theorem NodeRootAssignment.positivePart_sizes (A : NodeRootAssignment data (nodeRoots data))
    (F : NativeRootLevel data) (bucket : PositiveRootBucket) (k : Fin 3) (c : Fin 7) :
    let t := (A.positivePart F bucket).totals k c
    bucketTotals bucket F.modeledOrder t.count t.tau t.leading (t.middle-nodeShift k*t.count) t.ROrder := by
  let s := (A.positivePart F bucket).group k c
  have actual (i : I) (hi : i∈s) :=
    positive_node_group_spec F bucket i (Finset.mem_filter.mp hi).1
  have budget := sum_bucket_totals s bucket (F.modeledOrder:ℤ) (nodeTau data) (nodeLeading D)
    (nodeMiddle D) (nodeROrder data) actual
  have mid : (∑ i∈s,(nodeMiddle D i+nodeShift k))-nodeShift k*s.card=∑ i∈s,nodeMiddle D i := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    ring
  dsimp only [NodeRootAssignment.totals]
  change bucketTotals bucket _ _ _ _ ((∑ i∈s,(nodeMiddle D i+nodeShift k))-nodeShift k*s.card) _
  rw [mid]
  exact budget

theorem ExteriorRootAssignment.positivePart_sizes (A : ExteriorRootAssignment data (exteriorRoots data))
    (F : NativeRootLevel data) (bucket : PositiveRootBucket) (c : Fin 3) :
    let t := (A.positivePart F bucket).totals c
    bucketTotals bucket F.modeledOrder t.count t.tau t.leading t.middle t.ROrder := by
  apply sum_bucket_totals
  intro x hx
  exact positive_exterior_group_spec F bucket x (Finset.mem_filter.mp hx).1

theorem sum_positive_nodes (F : NativeRootLevel data) (f : I → ℤ) :
    (∑ b : Fin 4,∑ i∈positiveNodeGroup F (positiveRootBucketAt b), f i)=∑ i∈nodeRoots data,f i := by
  simp only [positiveNodeGroup,←bucket_index_iff]
  exact sum_palette (fun i => (positiveNodeTag F i).index) (fun _ => f)

theorem sum_positive_exterior (F : NativeRootLevel data) (f : L → ℤ) :
    (∑ b : Fin 4,∑ x∈positiveExteriorGroup F (positiveRootBucketAt b), f x)=
      ∑ x∈exteriorRoots data,f x := by
  simp only [positiveExteriorGroup,←bucket_index_iff]
  exact sum_palette (fun x => (positiveExteriorTag F x).index) (fun _ => f)

theorem NodeRootAssignment.sum_fixed_kind {s : Finset I} (A : NodeRootAssignment data s)
    (k : Fin 3) (f : I → ℤ) :
    (∑ c,∑ i∈A.group k c,f i)=(∑ i∈s.filter (fun i => nodeKindIndex (D.k i)=k),f i) := by
  simpa only [NodeRootAssignment.group,Finset.filter_filter] using
    sum_palette (s:=s.filter fun i => nodeKindIndex (D.k i)=k) A.tag (fun _ => f)

theorem NodeRootAssignment.sum_counts_for_kind {s : Finset I} (A : NodeRootAssignment data s)
    (k : Fin 3) :
    (∑ c,(A.totals k c).count)=∑ i∈s, if nodeKindIndex (D.k i)=k then (1:ℤ) else 0 := by
  have f (c : Fin 7) : (A.totals k c).count=∑ x∈A.group k c,(1:ℤ) := by
    simp only [NodeRootAssignment.totals,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp only [f]
  rw [A.sum_fixed_kind]
  exact Finset.sum_filter ..


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelPositiveRootTotals

-- merged module BetaKernelPositiveRootColumns
section Merged_BetaKernelPositiveRootColumns
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open scoped Classical BigOperators

set_option maxRecDepth 5500

/-- Assign a finite set of actual bounded places to certified table columns.
The R order is preserved and the leading and middle orders may decrease. -/
structure PositiveColumnAssignment {T C : Type*} (columns : List C) (sites : Finset T)
    (a H rho : T → ℤ) (aCol HCol rhoCol : C → ℤ) where
  tag : T → Fin columns.length
  fits : ∀ x∈sites, let c := columns.get (tag x)
    rhoCol c=rho x ∧ aCol c≤a x ∧ HCol c≤H x

noncomputable def positiveColumnAssignment {T C : Type*} (columns : List C) (sites : Finset T)
    (a H rho : T → ℤ) (aCol HCol rhoCol : C → ℤ)
    (existsCol : ∀ x∈sites, ∃ c∈columns,rhoCol c=rho x ∧ aCol c≤a x ∧ HCol c≤H x)
    (existsIndex : Nonempty (Fin columns.length)) :
    PositiveColumnAssignment columns sites a H rho aCol HCol rhoCol := by
  have pick (x : T) (hx : x∈sites) : ∃ i : Fin columns.length,
      let c := columns.get i
      rhoCol c=rho x ∧ aCol c≤a x ∧ HCol c≤H x := by
    obtain ⟨c,hc,fit⟩ := existsCol x hx
    obtain ⟨i,eq⟩ := List.get_of_mem hc
    exact ⟨i,by simpa only [eq] using fit⟩
  let assign (x : T) : Fin columns.length :=
    if hx : x∈sites then Classical.choose (pick x hx) else Classical.choice existsIndex
  refine ⟨assign,?_⟩
  intro x hx
  dsimp only [assign]
  rw [dite_eq_left hx]
  exact Classical.choose_spec (pick x hx)

namespace PositiveColumnAssignment

variable {T C : Type*} {columns : List C} {sites : Finset T}
variable {a H rho : T → ℤ} {aCol HCol rhoCol : C → ℤ}
variable (A : PositiveColumnAssignment columns sites a H rho aCol HCol rhoCol)

noncomputable def tally (i : Fin columns.length) : ℤ := count sites A.tag i

theorem total_count : (∑ i,A.tally i)=sites.card := by
  have h := sum_by_palette sites A.tag (fun _ => (1:ℤ))
  simpa only [tally,one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] using h










end PositiveColumnAssignment


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelPositiveRootColumns
