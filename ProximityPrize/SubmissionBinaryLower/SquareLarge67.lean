import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
theorem jHw (f:Model u₀ u₁ q):
  ∃ S ⊆ umK f,S.card=min 241132 (umK f).card/\
   min 241132 (utI f).card<=(S ∩ utI f).card:=by
 have h:utI f⊆umK f:=by
  intro i hi
  exact Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 obtain ⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 241132 (utI f).card)
 obtain ⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card<=min 241132 (umK f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact ⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def uns {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (jHw f).choose
theorem kMO:uns f ⊆ umK f:=(jHw f).choose_spec.1
theorem kMQ:(uns f).card=min 241132 (umK f).card:=
 (jHw f).choose_spec.2.1
noncomputable def uri {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uns f ∩ utI f
noncomputable def uy3 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uns f ∩ knT f
noncomputable def urV {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uns f ∩ udc f
noncomputable def uze {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uy3 f \ uri f
theorem jIb:uri f ⊆ uy3 f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem kMS:(uy3 f).card=(uze f).card+(uri f).card:=
 (Finset.card_sdiff_add_card_eq_card jIb).symm
theorem kMK:
  uns f=urV f ∪ uy3 f:=by
 rw[urV,uy3,←Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr kMO).symm
theorem kMT:
  (uns f).card=(urV f).card+(uy3 f).card:=by
 rw[kMK]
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
variable {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
theorem kMN (f:Model u₀ u₁ q):
  ∃ S ⊆ umK f,S.card=min 279039 (umK f).card/\
   min 279039 (udc f).card<=(S ∩ udc f).card:=by
 have h:udc f⊆umK f:=by
  intro i hi
  exact Finset.mem_union_left _ hi
 obtain ⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 279039 (udc f).card)
 obtain ⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card<=min 279039 (umK f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact ⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def uoD {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (kMN f).choose
theorem kMP:uoD f ⊆ umK f:=(kMN f).choose_spec.1
theorem kMR:(uoD f).card=min 279039 (umK f).card:=
 (kMN f).choose_spec.2.1
noncomputable def usc {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uoD f ∩ utI f
noncomputable def uy4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uoD f ∩ knT f
noncomputable def upS {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uoD f ∩ udc f
noncomputable def uzf {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uy4 f \ usc f
theorem jIc:usc f ⊆ uy4 f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem kMU:(uy4 f).card=(uzf f).card+(usc f).card:=
 (Finset.card_sdiff_add_card_eq_card jIc).symm
theorem kMM:
  uoD f=upS f ∪ uy4 f:=by
 rw[upS,uy4,←Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr kMP).symm
theorem kMV:
  (uoD f).card=(upS f).card+(uy4 f).card:=by
 rw[kMM]
 apply Finset.card_union_of_disjoint
 refine Finset.disjoint_left.mpr ?_
 intro i hi hj
 have two:=(ukj.mp (Finset.mem_inter.mp hi).2).1
 have one:=(uir.mp (Finset.mem_inter.mp hj).2).1
 omega
end ProximityPrize.SubmissionBinaryLower.ucb
