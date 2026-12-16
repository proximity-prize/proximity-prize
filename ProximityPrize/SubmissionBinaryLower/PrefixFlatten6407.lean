import ProximityPrize.SubmissionBinaryLower.PrefixExtract6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {K : Type*} [Field K] [CharP K 2]

abbrev Event (K : Type*) := List K × ℕ

noncomputable def JetTree.entries : {h : ℕ}→JetTree K[X] h→List (Event K)
  | 0,t => [([t.1.eval 0],t.2)]
  | _+1,t =>
    ([t.1.eval 0],t.2.1)::
      t.2.2.flatMap (fun child => child.entries.map (fun e => (t.1.eval 0::e.1,e.2)))

def keyMatches (c : List K) (s : K[X]) : Prop :=
  ∀ i : Fin c.length,s.coeff i.val=c.get i

theorem sectionTail_coeff (s : K[X]) (i : ℕ) :
    (sectionTail s).coeff i=s.coeff (i+1) := by
  conv_rhs => rw [sectionTail_eq s]
  simp [coeff_add,coeff_X_mul]

theorem matches_cons (y : K) (c : List K) (s : K[X]) :
    keyMatches (y::c) s ↔ y=s.eval 0 ∧ keyMatches c (sectionTail s) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa [keyMatches,coeff_zero_eq_eval_zero] using (h 0).symm
    · intro i
      rw [sectionTail_coeff]
      exact h i.succ
  · rintro ⟨hy,h⟩ i
    induction i using Fin.cases with
    | zero => simpa [coeff_zero_eq_eval_zero] using hy.symm
    | succ i => simpa [sectionTail_coeff] using h i

private theorem list_sum_map_flatMap {A B : Type*} (f : A→List B) (g : B→ℕ) (L : List A) :
    ((L.flatMap f).map g).sum=(L.map (fun a => ((f a).map g).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

/-- Flattening the tree preserves the square cost of every node. -/
theorem JetTree.entries_squareMass {h : ℕ} (t : JetTree K[X] h) :
    (t.entries.map (fun e => e.2^2)).sum=t.squareMass := by
  induction h with
  | zero => simp [JetTree.entries,JetTree.squareMass]
  | succ h ih =>
    simp only [JetTree.entries,JetTree.squareMass,List.map_cons,List.sum_cons,list_sum_map_flatMap]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro c _
    rw [List.map_map]
    exact ih c

/-- The total weight of matched flattened keys is the recursive reward. -/
theorem JetTree.entries_reward {h : ℕ} (t : JetTree K[X] h) (s : K[X]) :
    (t.entries.map (fun e => if keyMatches e.1 s then e.2 else 0)).sum=t.reward s := by
  classical
  induction h generalizing s with
  | zero => simp [JetTree.entries,JetTree.reward,keyMatches,coeff_zero_eq_eval_zero,eq_comm]
  | succ h ih =>
    simp only [JetTree.entries,JetTree.reward,List.map_cons,List.sum_cons,list_sum_map_flatMap]
    have em : keyMatches [t.1.eval 0] s ↔ t.1.eval 0=s.eval 0 := by
      simp [keyMatches,coeff_zero_eq_eval_zero,eq_comm]
    rw [em]
    let g (e : Event K) := if keyMatches (t.1.eval 0::e.1) s then e.2 else 0
    have gc (c : JetTree K[X] h) :
        (List.map (fun e => if keyMatches e.1 s then e.2 else 0)
          (List.map (fun e => (t.1.eval 0::e.1,e.2)) c.entries)).sum=(c.entries.map g).sum := by
      rw [List.map_map]
      rfl
    simp only [gc]
    by_cases e : t.1.eval 0=s.eval 0
    · rw [if_pos e,if_pos e]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro c _
      have ge : g = fun v => if keyMatches v.1 (sectionTail s) then v.2 else 0 := by
        funext v
        simp [g,matches_cons,e]
      rw [ge]
      exact ih c (sectionTail s)
    · rw [if_neg e,if_neg e,zero_add]
      have ge : g = fun _ => 0 := by
        funext v
        simp [g,matches_cons,e]
      simp [ge]

theorem JetTree.entries_nonempty_key {h : ℕ} (t : JetTree K[X] h) :
    ∀ e∈t.entries,e.1≠[] := by
  cases h
  · simp [JetTree.entries]
  · intro e he
    change e ∈ _ :: _ at he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp he
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
      simp

/-- Two sections matching a common key agree through its last coefficient. -/
theorem common_key_dvd (c : List K) (p q : K[X]) (mp : keyMatches c p) (mq : keyMatches c q) :
    Polynomial.X^c.length∣p-q := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub,mp ⟨i,hi⟩,mq ⟨i,hi⟩,sub_self]

theorem JetTree.entries_head {h : ℕ} (t : JetTree K[X] h) (e : Event K)
    (he : e∈t.entries) : ∃ rest,e.1=t.center.eval 0::rest := by
  cases h with
  | zero =>
    change e∈[([t.1.eval 0],t.2)] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨[],rfl⟩
  | succ h =>
    change e ∈ _ :: _ at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨[],rfl⟩
    · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp he
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
      exact ⟨v.1,rfl⟩

theorem JetTree.entries_pos {h : ℕ} (t : JetTree K[X] h)
    (good : t.admissible (evalRingHom 0 : K[X]→+*K)) :
    ∀ e∈t.entries,0<e.2 := by
  induction h with
  | zero =>
    intro e he
    change e∈[([t.1.eval 0],t.2)] at he
    obtain rfl := List.mem_singleton.mp he
    exact good
  | succ h ih =>
    intro e he
    change e ∈ _ :: _ at he
    rcases List.mem_cons.mp he with rfl | he
    · exact good.1
    · obtain ⟨c,ct,hc⟩ := List.mem_flatMap.mp he
      obtain ⟨v,vc,rfl⟩ := List.mem_map.mp hc
      exact ih c (good.2.2.2 _ ct) v vc

private theorem pairwise_concat {A B : Type*} (rel : B→B→Prop)
    (L : List A) (f : A→List B) (inner : ∀ a∈L,(f a).Pairwise rel)
    (cross : L.Pairwise (fun a b => ∀ x∈f a,∀ y∈f b,rel x y)) :
    (L.flatMap f).Pairwise rel := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨inner _ (by simp),ih (fun c hc => inner c (by simp [hc])) (List.pairwise_cons.mp cross).2,?_⟩
    intro x hx y hy
    obtain ⟨c,cl,cy⟩ := List.mem_flatMap.mp hy
    exact (List.pairwise_cons.mp cross).1 c cl x hx y cy

private theorem different_heads {h : ℕ} (t u : JetTree K[X] h)
    (d : t.center.eval 0≠u.center.eval 0) (e : Event K) (ee : e∈t.entries)
    (f : Event K) (ff : f∈u.entries) : e.1≠f.1 := by
  obtain ⟨L,eL⟩ := t.entries_head e ee
  obtain ⟨M,fM⟩ := u.entries_head f ff
  rw [eL,fM]
  intro es
  exact d (List.cons.inj es).1

theorem JetTree.entries_distinct {h : ℕ} (t : JetTree K[X] h)
    (good : t.admissible (evalRingHom 0 : K[X]→+*K)) :
    t.entries.Pairwise (fun a b => a.1≠b.1) := by
  induction h with
  | zero => simp [JetTree.entries]
  | succ h ih =>
    change (_ :: _).Pairwise _
    rw [List.pairwise_cons]
    constructor
    · intro e he
      obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp he
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
      intro eq
      exact c.entries_nonempty_key v hv (List.cons.inj eq).2.symm
    · refine pairwise_concat _ _ _ ?_ ?_
      · intro c hc
        apply List.pairwise_map.mpr
        apply List.Pairwise.imp _ (ih c (good.2.2.2 c hc))
        intro a b d e
        exact d (List.cons.inj e).2
      · apply List.Pairwise.imp _ good.2.2.1
        intro c d ne e he f hf
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
        intro eq
        exact different_heads c d ne v hv w hw (List.cons.inj eq).2

theorem forest_entries_distinct {h : ℕ} (L : List (JetTree K[X] h))
    (good : ∀ t∈L,t.admissible (evalRingHom 0 : K[X]→+*K))
    (distinct : L.Pairwise (fun t u => t.center.eval 0≠u.center.eval 0)) :
    (L.flatMap JetTree.entries).Pairwise (fun a b => a.1≠b.1) := by
  apply pairwise_concat
  · exact fun t ht => t.entries_distinct (good t ht)
  · exact List.Pairwise.imp (fun {t u} d => different_heads t u d) distinct

theorem matched_keys_same_depth (c d : List K) (s : K[X]) (mc : keyMatches c s) (md : keyMatches d s)
    (len : c.length=d.length) : c=d := by
  apply List.ext_getElem len
  intro i hi hj
  exact (mc ⟨i,hi⟩).symm.trans (md ⟨i,hj⟩)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
