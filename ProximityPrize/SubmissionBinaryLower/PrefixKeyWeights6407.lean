import ProximityPrize.SubmissionBinaryLower.PrefixProfileSiteSum6407
import ProximityPrize.SubmissionBinaryLower.PrefixLocalReceipt6407
import ProximityPrize.SubmissionBinaryLower.PrefixRootFeatures6407
set_option Elab.async false

-- merged module PrefixWeightEdit6407
section Merged_PrefixWeightEdit6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {J : Type*} [DecidableEq J]

private theorem sum_adjoin_zero (S R : Finset J) (f : J→ℕ)
    (out : ∀ j,j∉S → f j=0) : ∑ j∈S∪R,f j = ∑ j∈S,f j := by
  symm
  apply Finset.sum_subset Finset.subset_union_left
  intro j _ h
  exact out j h

/-- Add one unit to every allowed tangent key, adjoining the previously
absent keys at weight zero before the addition. -/
theorem bump_weight (S offered : Finset J) (w : J→ℕ) (hit : J→Prop) [DecidablePred hit]
    (support : ∀ j,j∉S→w j=0) :
    let w' (j : J) := w j+(if j∈offered then 1 else 0)
    (∑ j∈S∪offered,(w' j)^2)=(∑ j∈S,(w j)^2)+2*(∑ j∈offered,w j)+offered.card ∧
    (∑ j∈S∪offered,if hit j then w' j else 0)=
      (∑ j∈S,if hit j then w j else 0)+(offered.filter hit).card := by
  intro w'
  have en j : (w' j)^2=(w j)^2+(if j∈offered then 2*w j+1 else 0) := by
    simp only [w']
    split <;> ring
  have rw' j : (if hit j then w' j else 0)=
      (if hit j then w j else 0)+(if j∈offered ∧ hit j then 1 else 0) := by
    simp only [w']
    split_ifs <;> simp_all
  have is : offered⊆S∪offered := Finset.subset_union_right
  constructor
  · simp_rw [en,Finset.sum_add_distrib]
    rw [sum_adjoin_zero _ _ _ (fun j hj => by rw [support j hj,zero_pow (by decide)])]
    rw [←Finset.sum_filter]
    have eq : (S∪offered).filter (fun j => j∈offered)=offered := by
      apply Finset.ext
      intro j
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨is h,h⟩⟩
    rw [eq,Finset.sum_add_distrib,←Finset.mul_sum]
    simp [Nat.add_assoc]
  · simp_rw [rw',Finset.sum_add_distrib]
    rw [sum_adjoin_zero _ _ _ (fun j hj => by rw [support j hj]; split <;> rfl)]
    have eq : (S∪offered).filter (fun j => j∈offered ∧ hit j)=offered.filter hit := by
      apply Finset.ext
      intro j
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨is h.1,h⟩⟩
    have count : (∑ j∈S∪offered,if j∈offered ∧ hit j then (1:ℕ) else 0)=(offered.filter hit).card := by
      rw [←Finset.sum_filter,eq]
      simp
    rw [count]

/-- Remove the received key before installing its separate fit coordinate. -/
theorem remove_origin_weight (S : Finset J) (j : J) (w : J→ℕ) (hit : J→Prop) [DecidablePred hit]
    (here : j∈S) :
    (∑ i∈S.erase j,w i^2)+w j^2=∑ i∈S,w i^2 ∧
    (∑ i∈S.erase j,if hit i then w i else 0)+(if hit j then w j else 0)=
      ∑ i∈S,if hit i then w i else 0 :=
  ⟨Finset.sum_erase_add _ _ here,Finset.sum_erase_add _ _ here⟩

theorem positive_support_card (S : Finset J) (w : J→ℕ) (pos : ∀ j∈S,0<w j) :
    S.card≤∑ j∈S,w j^2 := by
  have h := Finset.sum_le_sum (s := S) (fun j hj => show (1:ℕ)≤w j^2 by have := pos j hj; nlinarith)
  simpa using h

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixWeightEdit6407

-- merged module PrefixKeyWeights6407
section Merged_PrefixKeyWeights6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option Elab.async false

variable {L : Type*} [Field L] [CharP L 2]

noncomputable def eventKeys (es : List (Event L)) : Finset (List L) := es.toFinset.image Prod.fst

private theorem eventKeys_nth (es : List (Event L)) (i : Fin es.length) :
    (es.get i).1∈eventKeys es := by
  exact Finset.mem_image.mpr ⟨es.get i,List.mem_toFinset.mpr (List.get_mem _ _),rfl⟩

noncomputable def eventIndex (es : List (Event L))
    (dis : es.Pairwise (fun a b => a.1≠b.1)) : Fin es.length≃eventKeys es := by
  let F (i : Fin es.length) : eventKeys es := ⟨(es.get i).1,eventKeys_nth es i⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro i j h
    by_contra ne
    have kj : (es.get i).1=(es.get j).1 := congrArg Subtype.val h
    rcases lt_or_gt_of_ne ne with p | p
    · exact (List.pairwise_iff_get.mp dis _ _ p) kj
    · exact (List.pairwise_iff_get.mp dis _ _ p) kj.symm
  · intro k
    obtain ⟨e,he,ek⟩ := Finset.mem_image.mp k.property
    obtain ⟨i,iE⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp he)
    exact ⟨i,Subtype.ext ((congrArg Prod.fst iE).trans ek)⟩

noncomputable def eventWeight (es : List (Event L))
    (dis : es.Pairwise (fun a b => a.1≠b.1)) (k : List L) : ℕ :=
  if h : k∈eventKeys es then (es.get ((eventIndex es dis).symm ⟨k,h⟩)).2 else 0

theorem eventWeight_out (es : List (Event L)) (dis : es.Pairwise (fun a b => a.1≠b.1))
    (k : List L) (out : k∉eventKeys es) : eventWeight es dis k=0 := by
  rw [eventWeight,dif_neg out]

theorem eventWeight_at (es : List (Event L)) (dis : es.Pairwise (fun a b => a.1≠b.1)) (i : Fin es.length) :
    eventWeight es dis (es.get i).1=(es.get i).2 := by
  rw [eventWeight,dif_pos (eventKeys_nth es i)]
  have e : (⟨(es.get i).1,eventKeys_nth es i⟩ : eventKeys es)=(eventIndex es dis) i := rfl
  rw [e,Equiv.symm_apply_apply]

theorem eventWeight_mem (es : List (Event L)) (dis : es.Pairwise (fun a b => a.1≠b.1))
    (e : Event L) (mem : e∈es) : eventWeight es dis e.1=e.2 := by
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp mem
  rw [←eq]
  exact eventWeight_at es dis i

theorem eventWeight_cover (es : List (Event L)) (dis : es.Pairwise (fun a b => a.1≠b.1))
    (k : List L) (inKeys : k∈eventKeys es) : (k,eventWeight es dis k)∈es := by
  obtain ⟨e,he,ke⟩ := Finset.mem_image.mp inKeys
  have mem := List.mem_toFinset.mp he
  rw [←ke,eventWeight_mem es dis e mem]
  exact mem

private theorem mapped_list_sum {A : Type*} (l : List A) (g : A→ℕ) :
    (∑ i : Fin l.length,g (l.get i))=(l.map g).sum := by
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l g)

theorem eventWeight_sum (es : List (Event L)) (dis : es.Pairwise (fun a b => a.1≠b.1))
    (g : List L→ℕ→ℕ) :
    (∑ k∈eventKeys es,g k (eventWeight es dis k))=(es.map (fun e => g e.1 e.2)).sum := by
  let w := eventWeight es dis
  rw [←Finset.sum_attach (eventKeys es) (fun k => g k (w k)),←Finset.univ_eq_attach]
  have e : (∑ k : eventKeys es,g k.val (w k.val))=∑ i : Fin es.length,g (es.get i).1 (es.get i).2 := by
    symm
    apply Fintype.sum_equiv (eventIndex es dis)
    intro i
    change g (es.get i).1 (es.get i).2 = g (es.get i).1 (w (es.get i).1)
    exact congrArg (g (es.get i).1) (eventWeight_at es dis i).symm
  rw [e]
  exact mapped_list_sum es (fun e => g e.1 e.2)

theorem eventWeight_cost (es : List (Event L)) (dis : es.Pairwise (fun a b => a.1≠b.1)) :
    (∑ k∈eventKeys es,(eventWeight es dis k)^2)=eventCost es :=
  eventWeight_sum es dis (fun _ wt => wt^2)

theorem eventWeight_reward (es : List (Event L)) (dis : es.Pairwise (fun a b => a.1≠b.1)) (P : L[X]) :
    (∑ k∈eventKeys es,if keyMatches k P then eventWeight es dis k else 0)=eventReward es P :=
  eventWeight_sum es dis (fun k wt => if keyMatches k P then wt else 0)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix

end Merged_PrefixKeyWeights6407
