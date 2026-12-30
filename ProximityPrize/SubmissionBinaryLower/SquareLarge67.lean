import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
theorem G1F (f:Model Kc Kl q):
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
noncomputable def uns {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 (G1F f).choose
theorem RWD:uns f ⊆ umK f:=(G1F f).choose_spec.1
theorem JtU:(uns f).card=min 241132 (umK f).card:=
 (G1F f).choose_spec.2.1
noncomputable def uri {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 uns f ∩ utI f
noncomputable def uy3 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 uns f ∩ Ccd f
noncomputable def urV {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 uns f ∩ oX f
noncomputable def uze {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 uy3 f \ uri f
theorem S2l:uri f ⊆ uy3 f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem Se4:(uy3 f).card=(uze f).card+(uri f).card:=
 (Finset.card_sdiff_add_card_eq_card S2l).symm
theorem MsK:
  uns f=urV f ∪ uy3 f:=by
 rw[urV,uy3,<-Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr RWD).symm
theorem RsB:
  (uns f).card=(urV f).card+(uy3 f).card:=by
 rw[MsK]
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
variable {Kc Kl:I->K} {q:ℕ} {f:Model Kc Kl q}
theorem IA0 (f:Model Kc Kl q):
  ∃ S ⊆ umK f,S.card=min 289413 (umK f).card/\
   min 289413 (oX f).card<=(S ∩ oX f).card:=by
 have h:oX f⊆umK f:=by
  intro i hi
  exact Finset.mem_union_left _ hi
 obtain ⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 289413 (oX f).card)
 obtain ⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card<=min 289413 (umK f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact ⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def uoD {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 (IA0 f).choose
theorem RWE:uoD f ⊆ umK f:=(IA0 f).choose_spec.1
theorem M46:(uoD f).card=min 289413 (umK f).card:=
 (IA0 f).choose_spec.2.1
noncomputable def usc {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 uoD f ∩ utI f
noncomputable def uy4 {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 uoD f ∩ Ccd f
noncomputable def upS {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 uoD f ∩ oX f
noncomputable def uzf {Kc Kl:I->K} {q:ℕ} (f:Model Kc Kl q):Finset I:=
 uy4 f \ usc f
theorem S2m:usc f ⊆ uy4 f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem Se5:(uy4 f).card=(uzf f).card+(usc f).card:=
 (Finset.card_sdiff_add_card_eq_card S2m).symm
theorem MsL:
  uoD f=upS f ∪ uy4 f:=by
 rw[upS,uy4,<-Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr RWE).symm
theorem RsC:
  (uoD f).card=(upS f).card+(uy4 f).card:=by
 rw[MsL]
 apply Finset.card_union_of_disjoint
 refine Finset.disjoint_left.mpr ?_
 intro i hi hj
 have two:=(ukj.mp (Finset.mem_inter.mp hi).2).1
 have one:=(uir.mp (Finset.mem_inter.mp hj).2).1
 omega
end ProximityPrize.SubmissionBinaryLower.ucb
