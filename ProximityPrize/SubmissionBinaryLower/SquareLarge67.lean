import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
theorem uAD7 (f:Model u₀ u₁ q):
  ∃ S ⊆ umK f,S.card=min 241132 (umK f).card /\
   min 241132 (utI f).card<=(S ∩ utI f).card:=by
 have h:utI f⊆umK f:=by
  intro i hi
  exact Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 obtain ⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 241132 (utI f).card)
 obtain ⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card<=min 241132 (umK f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact ⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def uns {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (uAD7 f).choose
theorem uAlg:uns f ⊆ umK f:=(uAD7 f).choose_spec.1
theorem uBFp:(uns f).card=min 241132 (umK f).card:=
 (uAD7 f).choose_spec.2.1
noncomputable def uri {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uns f ∩ utI f
noncomputable def uy3 {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uns f ∩ shallowOnes f
noncomputable def urV {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uns f ∩ udc f
noncomputable def uze {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uy3 f \ uri f
theorem uDiw:uri f ⊆ uy3 f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem uD1k:(uy3 f).card=(uze f).card+(uri f).card:=
 (Finset.card_sdiff_add_card_eq_card uDiw).symm
theorem uAEW:
  uns f=urV f ∪ uy3 f:=by
 rw[urV,uy3,<-Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr uAlg).symm
theorem uBjK:
  (uns f).card=(urV f).card+(uy3 f).card:=by
 rw[uAEW]
 apply Finset.card_union_of_disjoint
 refine Finset.disjoint_left.mpr ?_
 intro i hi hj
 have two:=(ukj.mp (Finset.mem_inter.mp hi).2).1
 have one:=(uir.mp (Finset.mem_inter.mp hj).2).1
 omega
end ProximityPrize.SubmissionBinaryLower.ucb
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q}
theorem uASe (f:Model u₀ u₁ q):
  ∃ S ⊆ umK f,S.card=min 285945 (umK f).card /\
   min 285945 (udc f).card<=(S ∩ udc f).card:=by
 have h:udc f⊆umK f:=by
  intro i hi
  exact Finset.mem_union_left _ hi
 obtain ⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 285945 (udc f).card)
 obtain ⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card<=min 285945 (umK f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact ⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def uoD {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (uASe f).choose
theorem uAlh:uoD f ⊆ umK f:=(uASe f).choose_spec.1
theorem uBFq:(uoD f).card=min 285945 (umK f).card:=
 (uASe f).choose_spec.2.1
noncomputable def usc {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uoD f ∩ utI f
noncomputable def uy4 {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uoD f ∩ shallowOnes f
noncomputable def upS {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uoD f ∩ udc f
noncomputable def uzf {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uy4 f \ usc f
theorem uDix:usc f ⊆ uy4 f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem uD1l:(uy4 f).card=(uzf f).card+(usc f).card:=
 (Finset.card_sdiff_add_card_eq_card uDix).symm
theorem uAEX:
  uoD f=upS f ∪ uy4 f:=by
 rw[upS,uy4,<-Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr uAlh).symm
theorem uBjL:
  (uoD f).card=(upS f).card+(uy4 f).card:=by
 rw[uAEX]
 apply Finset.card_union_of_disjoint
 refine Finset.disjoint_left.mpr ?_
 intro i hi hj
 have two:=(ukj.mp (Finset.mem_inter.mp hi).2).1
 have one:=(uir.mp (Finset.mem_inter.mp hj).2).1
 omega
end ProximityPrize.SubmissionBinaryLower.ucb
