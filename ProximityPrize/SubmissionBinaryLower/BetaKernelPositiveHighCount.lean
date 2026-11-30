import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveRootFold
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveThree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositiveLedger

open Polynomial B6407NativePlace B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

set_option maxRecDepth 6500

variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
variable {data : NativeFlatBetaData S p q r} (A : PositiveLedger data)

private theorem high_kind (n : ℕ) : nodeKind n=NodePole.Kind.H ↔ 2≤n := by
  rcases n with _ | (_ | n)
  · simp [nodeKind]
  · simp [nodeKind]
  · constructor <;> intro h
    · omega
    · rfl

private theorem high_index (n : ℕ) : nodeKindIndex n=0 ↔ 2≤n := by
  rcases n with _ | (_ | n)
  · decide
  · decide
  · constructor <;> intro h
    · omega
    · rfl

noncomputable def eligibleBoundedColumns : ℤ :=
  ∑ i,if ((boundedOriginalPalette A.mode .H).get i).leading≤1 ∧
    0<((boundedOriginalPalette A.mode .H).get i).order then (A.boundedNode .H).tally i else 0

noncomputable def highAggregateCount : ℤ :=
  (∑ c,(A.originalBucket .remainder 0 c).count)+
    (∑ c,(A.originalBucket .highPole 0 c).count)+
    (∑ c,(A.originalBucket .largeOrder 0 c).count)

theorem eligible_high_budget (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    (D.n3:ℤ)≤(∑ x∈offRootZeros data,ROrder data x)+A.eligibleBoundedColumns+A.highAggregateCount := by
  let bounded := boundedOriginalSites A.level .H
  let high := (nodeRoots data).filter fun i => 2≤D.k i
  let agg := high\bounded
  let T := A.boundedNode .H
  let lead : I→ℤ := fun i => ((boundedOriginalPalette A.mode .H).get (T.tag i)).leading
  let rho : I→ℤ := fun i => ((boundedOriginalPalette A.mode .H).get (T.tag i)).order
  have subset : bounded⊆high := by
    intro i hi
    obtain ⟨h,k⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(high_kind _).mp k⟩
  have cover : eligibleThreeRoots data⊆bounded∪agg := by
    intro i hi
    by_cases b : i∈bounded
    · exact Finset.mem_union_left _ b
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.1⟩,b⟩)
  have col (i : I) (hi : i∈bounded) : lead i≤nodeLeading D i ∧ rho i=nodeROrder data i :=
    ⟨(T.fits i hi).2.1,(T.fits i hi).1⟩
  have tally := native_three_packed_tally data A.base.inputs cap primitive bounded agg lead rho cover col
  have eligible : A.eligibleBoundedColumns=(bounded.filter fun i => lead i≤1 ∧ 0<rho i).card := by
    have h := sum_by_palette bounded T.tag (fun i =>
      if ((boundedOriginalPalette A.mode .H).get i).leading≤1 ∧
        0<((boundedOriginalPalette A.mode .H).get i).order then (1:ℤ) else 0)
    unfold eligibleBoundedColumns
    simp only [PositiveColumnAssignment.tally,ite_mul,one_mul,zero_mul]
    have one : (∑ i∈bounded.filter (fun i => lead i≤1 ∧ 0<rho i),(1:ℤ))=
        ((bounded.filter fun i => lead i≤1 ∧ 0<rho i).card:ℤ) := by
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [←one,Finset.sum_filter]
    simpa only [ite_mul,one_mul,zero_mul,lead,rho] using h
  have count : A.originalRootCount 0=high.card := by
    rw [A.original_root_count_exact,A.base.node.sum_counts_for_kind]
    unfold high
    simp only [high_index,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have decomp : A.originalRootCount 0=(bounded.card:ℤ)+A.highAggregateCount := by
    unfold originalRootCount highAggregateCount
    rw [show nodeKindOfIndex (0:Fin 3)=NodePole.Kind.H by rfl,(A.boundedNode .H).total_count]
  have card : (agg.card:ℤ)=(high.card:ℤ)-bounded.card := by
    unfold agg
    rw [Finset.card_sdiff_of_subset subset,Nat.cast_sub (Finset.card_le_card subset)]
  linarith only [tally,eligible,count,decomp,card]


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositiveLedger
