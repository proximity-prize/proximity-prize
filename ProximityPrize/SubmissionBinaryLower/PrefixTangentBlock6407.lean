import ProximityPrize.SubmissionBinaryLower.PrefixEraseOrigin6407
import ProximityPrize.SubmissionBinaryLower.PrefixSpecialBlocks6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark
open B6407Prefix B6401ContactKerD
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field

variable {L : Type} [Field L] [CharP L 2]

private theorem two_key (y r : L) (P : L[X]) :
    keyMatches [y,r] P ↔ keyMatches [y] P ∧ P.coeff 1=r := by
  have one (a : L) (Q : L[X]) : keyMatches [a] Q ↔ Q.eval 0=a := by
    constructor
    · intro h
      have e := h ⟨0,by change 0<(1:ℕ); decide⟩
      exact (coeff_zero_eq_eval_zero _).symm.trans e
    · intro h i
      have d : i.val<1 := i.isLt
      have e : i=⟨0,by change 0<(1:ℕ); decide⟩ := Fin.ext (by change i.val=0; omega)
      subst i
      exact (coeff_zero_eq_eval_zero _).trans h
  have e : (sectionTail P).eval 0=P.coeff 1 := by
    rw [←coeff_zero_eq_eval_zero,sectionTail_coeff]
  rw [matches_cons,one r, e,one y]
  exact ⟨fun ⟨h,z⟩ => ⟨h.symm,z⟩,fun ⟨h,z⟩ => ⟨h.symm,z⟩⟩

private theorem sum_subtype_filter {J : Type*} [DecidableEq J] (s T : Finset J) (g : J→ℕ) (sub : T⊆s) :
    (∑ i∈Finset.univ.filter (fun i : s => i.val∈T),g i.val)=∑ i∈T,g i := by
  rw [Finset.sum_filter]
  rw [subtype_weight_sum s (fun i => if i∈T then g i else 0)]
  rw [←Finset.sum_filter]
  have e : s.filter (fun i => i∈T)=T := by
    apply Finset.ext
    intro i
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun t => ⟨sub t,t⟩⟩
  rw [e]

/-- Transfer one unit of the raw received-root order to each offered
fitting tangent; the resulting shifted center has the certified cost. -/
theorem tangent_patch_block (S : Finset (K[X])) (sec : K[X] → L[X]) (upper : Bool)
    (cost : ℕ) (evalOrd fit : K[X] → ℕ) (y : L)
    {B cap : ℕ} {a b : BiPoly L} (E : ExtractionRoots B a b cap) (capHi : cap≤5)
    (present : [y]∈eventKeys E.flat) (originW : E.weight [y]=(if upper then 4 else 2))
    (sq : eventCost E.flat≤cost)
    (earn : ∀ P∈S,eventReward E.flat (sec P)=evalOrd P)
    (bit : ∀ P∈S,fit P=if keyMatches [y] (sec P) then 1 else 0)
    (A : Finset L) (non : A.Nonempty) (acap : A.card≤(if upper then 5 else 3))
    (covers : ∀ P∈S,keyMatches [y] (sec P) → (sec P).coeff 1∈A) :
    ∃ blk : CenterBlock S sec (some (if upper then 2 else 1)) cost evalOrd fit,
      ∃ o : blk.keys,o.val=[y] ∧ 0<blk.center o := by
  classical
  let S0 := eventKeys E.flat
  let S1 := S0.erase [y]
  let old (z : List L) := if z=[y] then 0 else E.weight z
  let offered := A.image (fun r => [y,r])
  let tail := S1∪offered
  let K0 := insert [y] tail
  let origin : K0 := ⟨[y],Finset.mem_insert_self _ _⟩
  let m := if upper then 4 else 2
  let alpha := if upper then 3 else 1
  let new (z : List L) := old z+(if z∈offered then 1 else 0)
  let w (z : List L) := if z=[y] then alpha else new z
  have og : w [y]=alpha := by simp [w]
  have away : [y]∉offered := by
    intro hz
    obtain ⟨r,_,e⟩ := Finset.mem_image.mp hz
    simp at e
  have awayTail : [y]∉tail := by simp [tail,S1,away]
  have digits : offered.card=A.card := Finset.card_image_of_injective _ (fun _ _ eq =>
    (List.cons.inj (List.cons.inj eq).2).1)
  have outside (z : List L) (hz : z∉S1) : old z=0 := by
    by_cases zz : z=[y]
    · simp [old,zz]
    · have e : z∉S0 := fun h => hz (Finset.mem_erase.mpr ⟨zz,h⟩)
      rw [show old z=E.weight z from if_neg zz]
      exact eventWeight_out E.flat E.flat_distinct _ e
  have num : (∑ i∈offered,old i)≤m := by
    let common := offered∩S1
    have eq : (∑ z∈offered,old z)=∑ z∈common,old z := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro z zo zn
      exact outside _ (fun hz => zn (Finset.mem_inter.mpr ⟨zo,hz⟩))
    rw [eq]
    have e : common⊆S0.filter (fun k => k.length=2 ∧ k.head?=some y) := by
      intro z hz
      obtain ⟨oz,sz⟩ := Finset.mem_inter.mp hz
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp oz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp sz).2,by simp⟩
    have de : (∑ z∈common,old z)=∑ z∈common,E.weight z := by
      apply Finset.sum_congr rfl
      intro z hz
      exact if_neg (Finset.mem_erase.mp (Finset.mem_inter.mp hz).2).1
    rw [de]
    have i := Finset.sum_le_sum_of_subset_of_nonneg (f := E.weight) e (fun _ _ _ => Nat.zero_le _)
    exact i.trans ((E.second_mass y present).trans_eq originW)
  have wtEq (z : List L) (zh : z∈tail) : w z=new z := by
    have e : z≠[y] := fun h => awayTail (h ▸ zh)
    exact if_neg e
  have baseEq (z : List L) (zh : z∈S1) : old z=E.weight z := if_neg (Finset.mem_erase.mp zh).1
  have genuine (z : List L) (hz : z∈S0) : (z,E.weight z)∈E.flat :=
    eventWeight_cover E.flat E.flat_distinct z hz
  have positive0 (z : List L) (hz : z∈S0) : 0<E.weight z := by
    obtain ⟨T,ht,hi⟩ := List.mem_flatMap.mp (genuine z hz)
    exact T.entries_pos (E.core.admissible T ht) _ hi
  have cap0 (z : List L) (hz : z∈S0) : E.weight z≤5 := by
    obtain ⟨T,ht,hi⟩ := List.mem_flatMap.mp (genuine z hz)
    have tm : T.mass≤(E.core.trees.map JetTree.mass).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨T,ht,rfl⟩)
    exact (T.entries_weight_le (E.core.admissible T ht) _ hi).trans (tm.trans (E.core.mass.trans capHi))
  have capNew (z : K0) : w z.val≤6 := by
    rcases Finset.mem_insert.mp z.property with h | h
    · rw [h,og]; cases upper <;> decide
    · rw [wtEq _ h]
      have capped : old z.val≤5 := by
        by_cases he : z.val∈S1
        · rw [baseEq _ he]
          exact cap0 _ (Finset.mem_erase.mp he).2
        · rw [outside _ he]; decide
      unfold new
      split <;> omega
  have nonempty (z : K0) : 0 < z.val.length := by
    rcases Finset.mem_insert.mp z.property with h|h
    · rw [h]; change 0<(1:ℕ); decide
    · rcases Finset.mem_union.mp h with hh|hh
      · obtain ⟨T,ht,hi⟩ := List.mem_flatMap.mp (genuine z.val (Finset.mem_erase.mp hh).2)
        exact List.length_pos_iff.mpr (T.entries_nonempty_key _ hi)
      · obtain ⟨r,_,e⟩ := Finset.mem_image.mp hh
        rw [←e]; change 0<(2:ℕ); decide
  have hitCount (P : K[X]) (hp : P∈S) :
      (offered.filter fun z => keyMatches z (sec P)).card=fit P := by
    by_cases h : keyMatches [y] (sec P)
    · let r := (sec P).coeff 1
      have eq : offered.filter (fun z => keyMatches z (sec P))={[y,r]} := by
        ext z
        simp only [Finset.mem_filter,Finset.mem_singleton]
        constructor
        · rintro ⟨here,fitj⟩
          obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp here
          exact congrArg (fun q => [y,q]) ((two_key _ _ _).mp fitj).2.symm
        · rintro rfl
          exact ⟨Finset.mem_image.mpr ⟨r,covers P hp h,rfl⟩,(two_key _ _ _).mpr ⟨h,rfl⟩⟩
      simp [eq,bit P hp,h]
    · have eq : offered.filter (fun z => keyMatches z (sec P))=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨here,fitj⟩ := Finset.mem_filter.mp hz
        obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp here
        exact h ((two_key _ _ _).mp fitj).1
      simp [eq,bit P hp,h]
  have rawBudget : (∑ z∈S0,(E.weight z)^2)≤cost := (eventWeight_cost E.flat E.flat_distinct).trans_le sq
  have rootEq : (∑ z∈S1,(E.weight z)^2)+m^2=∑ z∈S0,(E.weight z)^2 := by
    rw [←show E.weight [y]=m from originW]
    exact (remove_origin_weight S0 [y] E.weight (fun _ => True) present).1
  have pay : m^2≤cost := by omega
  have spend : (∑ z∈tail,(new z)^2)≤cost-m^2+2*m+offered.card := by
    have e := (bump_weight S1 offered old (fun _ => True) outside).1
    have eq : (∑ z∈S1,(old z)^2)=∑ z∈S1,(E.weight z)^2 := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [baseEq z hz]
    change (∑ z∈tail,(new z)^2)=_ at e
    rw [eq] at e
    omega
  have tailDim : tail.card≤cost-m^2+offered.card := by
    have v := positive_support_card S1 E.weight (fun z hz => positive0 _ (Finset.mem_erase.mp hz).2)
    have c : tail.card≤S1.card+offered.card := Finset.card_union_le _ _
    omega
  let tag := Finset.univ.filter fun z : K0 => z.val∈offered
  have sub : offered⊆K0 := fun z hz => Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)
  have no : origin∉tag := by simp [tag,origin,away]
  have tagcard : tag.card=offered.card := by
    have h : (∑ i∈tag,(1:ℕ))=∑ k∈offered,(1:ℕ) := sum_subtype_filter K0 offered (fun _ => 1) sub
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using h
  have tagMass : (∑ i∈tag,w i.val)≤m+offered.card := by
    have sumEq : (∑ i∈tag,w i.val)=∑ k∈offered,w k := sum_subtype_filter K0 offered w sub
    have e : (∑ z∈offered,w z)=(∑ z∈offered,old z)+offered.card := by
      calc
        _ = ∑ z∈offered,(old z+1) := by
          apply Finset.sum_congr rfl
          intro z hz
          rw [wtEq _ (Finset.mem_union_right _ hz)]
          simp [new,hz]
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [sumEq,e]
    omega
  have recReward (P : K[X]) (hp : P∈S) :
      (∑ z : K0,if keyMatches z.val (sec P) then w z.val else 0)=evalOrd P := by
    rw [subtype_weight_sum K0 (fun k => if keyMatches k (sec P) then w k else 0)]
    unfold K0
    rw [Finset.sum_insert awayTail,og]
    have oldEq : (∑ z∈S1,if keyMatches z (sec P) then old z else 0)=
        ∑ z∈S1,if keyMatches z (sec P) then E.weight z else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [baseEq _ hz]
    have tailEq : (∑ z∈tail,if keyMatches z (sec P) then w z else 0)=
        ∑ z∈tail,if keyMatches z (sec P) then new z else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [wtEq z hz]
    rw [tailEq]
    have e := (bump_weight S1 offered old (fun z => keyMatches z (sec P)) outside).2
    change (∑ z∈tail,if keyMatches z (sec P) then new z else 0)=_ at e
    rw [e,oldEq,hitCount P hp]
    have ee := (remove_origin_weight S0 [y] E.weight (fun z => keyMatches z (sec P)) present).2
    have raw : (∑ z∈S0,if keyMatches z (sec P) then E.weight z else 0)=evalOrd P :=
      (eventWeight_reward E.flat E.flat_distinct (sec P)).trans (earn P hp)
    rw [raw,originW] at ee
    change (∑ i∈S1,if keyMatches i (sec P) then E.weight i else 0)+_=_ at ee
    rw [bit P hp]
    by_cases h : keyMatches [y] (sec P) <;>
      simp only [h,if_true,if_false] at ee ⊢ <;>
      cases upper <;> norm_num [alpha] at ee ⊢ <;> omega
  have tagReward (P : K[X]) (hp : P∈S) :
      (tag.filter fun z => keyMatches z.val (sec P)).card=fit P := by
    let OT := offered.filter (fun z => keyMatches z (sec P))
    have sub' : OT⊆K0 := (Finset.filter_subset _ _).trans sub
    have e := sum_subtype_filter K0 OT (fun _ => 1) sub'
    have eq : tag.filter (fun z => keyMatches z.val (sec P))=
        Finset.univ.filter (fun z : K0 => z.val∈OT) := by
      ext z
      simp [tag,OT]
    rw [eq]
    have ea : ((Finset.univ.filter (fun z : K0 => z.val∈OT)).card)=OT.card := by
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using e
    exact ea.trans (hitCount P hp)
  have ec : (∑ i∈Finset.univ.erase origin,(w i.val)^2)+(if upper then 11 else 1)≤
      cost+(if upper then 8 else 4) := by
    have he : (∑ i∈Finset.univ.erase origin,(w i.val)^2)=∑ i∈K0.erase origin.val,(w i)^2 :=
      subtype_erase_sum K0 (fun k => (w k)^2) origin
    have e : K0.erase origin.val=tail := by simp [K0,origin,awayTail]
    rw [e] at he
    have g : (∑ z∈tail,(w z)^2)=∑ z∈tail,(new z)^2 := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [wtEq _ hz]
    rw [g] at he
    rw [he]
    rw [digits] at spend
    cases upper <;> norm_num [m] at acap pay spend ⊢ <;> omega
  have dim : K0.card+(if upper then 11 else 1)≤cost+1 := by
    rw [Finset.card_insert_of_notMem awayTail]
    rw [digits] at tailDim
    cases upper <;> norm_num [m] at acap pay tailDim ⊢ <;> omega
  obtain ⟨blk,e,pos⟩ := tangent_center_block S sec upper cost evalOrd fit K0 origin (fun z => w z.val)
    tag no (by rw [tagcard,digits]; exact Finset.card_pos.mpr non)
    (by rwa [tagcard,digits]) (by
      rw [digits] at tagMass
      cases upper <;> norm_num [m] at tagMass acap ⊢ <;> omega)
    og capNew nonempty recReward (fun P hp => by exact_mod_cast (bit P hp).symm)
    tagReward ec dim
  have inv {T U : Finset (List L)} (eq : T=U) (u : U) : (eq.symm ▸ u : T).val=u.val := by
    subst T
    rfl
  exact ⟨blk,e.symm ▸ origin,inv e origin,pos⟩

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile
