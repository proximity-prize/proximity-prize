import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6407Table4Common B6407NativePlace.Fourth47
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable (D:KerD45Data) (P Q T:K[X])

noncomputable def oneFits51 :=
  (fitsProjective47 D P Q T).filter fun i=>D.k i=1

noncomputable def misses51 :=
  D.n1-Tloss47 D T-(oneFits51 D P Q T).card

set_option maxRecDepth 6000 in
theorem oneFits_count51 :
    misses51 D P Q T+Tloss47 D T+(oneFits51 D P Q T).card=D.n1:=by
  let denZeros:=Finset.univ.filter fun i:I=>D.k i=1 ∧ T.eval (BinaryIRSProfile.domain i)=0
  have ds:Disjoint denZeros (oneFits51 D P Q T):=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.1 (Finset.mem_filter.mp hi).2.2
  have sub:denZeros ∪ oneFits51 D P Q T ⊆ Finset.univ.filter fun i=>D.k i=1:=by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hi with h|h
    · exact (Finset.mem_filter.mp h).2.1
    · exact (Finset.mem_filter.mp h).2
  have b:=Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint ds] at b
  have split (m a k : ℕ) (h : a + k ≤ m) : m - a - k + a + k = m := by omega
  unfold misses51 Tloss47 KerD45Data.n1
  apply split
  unfold denZeros at b
  exact b

theorem marked51 {R:Finset I} {l:ℕ} (sub:fitsProjective47 D P Q T⊆R)
    (fit:1478821≤(fitsProjective47 D P Q T \ (Finset.univ.filter fun i=>D.k i=0)).card+
       l+Tloss47 D T):
    1478821+misses51 D P Q T≤(R.filter fun i=>2≤D.k i).card+l+D.n1 ∧
    1478821≤(R.filter fun i=>D.k i≠0).card+l+Tloss47 D T:=by
  let F:=fitsProjective47 D P Q T \ (Finset.univ.filter fun i=>D.k i=0)
  have inc:F⊆R.filter fun i=>D.k i≠0:=by
    intro i hi
    obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hi
    exact Finset.mem_filter.mpr ⟨sub a,fun e=>b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)⟩
  have hi:F⊆(R.filter fun i=>2≤D.k i) ∪ oneFits51 D P Q T:=by
    intro i h
    obtain ⟨a,b⟩:=Finset.mem_filter.mp (inc h)
    by_cases e:D.k i=1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1,e⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a,by omega⟩)
  have:=oneFits_count51 D P Q T
  have b:=(Finset.card_le_card hi).trans (Finset.card_union_le _ _)
  have c:=Finset.card_le_card inc
  change 1478821≤F.card+l+Tloss47 D T at fit
  omega
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
