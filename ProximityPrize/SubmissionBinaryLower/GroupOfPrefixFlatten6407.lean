import ProximityPrize.SubmissionBinaryLower.PrefixExtract6407
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixResultantPadding6407

-- Source unit PrefixExtractBudget6407.lean
section UnitOfPrefixExtractBudget6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
local notation (priority := high) "X" => Polynomial.X

variable {K : Type*} [Field K] [CharP K 2]

private abbrev red : PowerSeries K →+* K := PowerSeries.constantCoeff
private abbrev φ : K[X] →+* PowerSeries K := coeToPowerSeries.ringHom

private theorem red_phi : (red : PowerSeries K→+*K).comp φ=evalRingHom 0 := by
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply,coeToPowerSeries.ringHom_apply,Polynomial.constantCoeff_coe,
    coe_evalRingHom,coeff_zero_eq_eval_zero]

private theorem ps_unit (a : PowerSeries K) (h : red a≠0) : IsUnit a :=
  PowerSeries.isUnit_iff_constantCoeff.mpr h.isUnit

theorem localForest_resultant_budget_left {B : ℕ} {p q : BiPoly K} {d e : ℕ}
    (trees : List (JetTree K[X] B))
    (adm : ∀ t∈trees,t.admissible (evalRingHom 0 : K[X]→+*K))
    (dist : trees.Pairwise (fun t u => t.center.eval 0≠u.center.eval 0))
    (mass : (trees.map JetTree.mass).sum≤ e)
    (left : ∀ t∈trees,t.satisfies (X:K[X]) p)
    (right : ∀ t∈trees,t.satisfies (X:K[X]) q)
    (dp : 0< d) (ep : 0< e)
    (pd : p.natDegree≤ d) (qd : q.natDegree≤ e) (pn : p≠0)
    (c : K) (reg : (residue q).eval c≠0) :
    (X : K[X])^((trees.map JetTree.squareMass).sum)∣resultant p q d e := by
  classical
  let F (i : Fin trees.length) := (trees.get i).map (φ : K[X]→+*PowerSeries K)
  have mem (i : Fin trees.length) : trees.get i∈trees := List.get_mem _ _
  have ad (i : Fin trees.length) : (F i).admissible red :=
    JetTree.map_admissible (φ : K[X]→+*PowerSeries K) (red : PowerSeries K→+*K)
      (trees.get i) (by rw [red_phi]; exact adm _ (mem i))
  have sep : Pairwise fun i j => red (F i).center≠red (F j).center := by
    intro i j ne
    have h (i : Fin trees.length) : red (F i).center=(trees.get i).center.eval 0 := by
      rw [JetTree.map_center,←RingHom.comp_apply,red_phi]
      rfl
    rw [h,h]
    rcases lt_or_gt_of_ne ne with l | l
    · exact List.pairwise_iff_get.mp dist _ _ l
    · exact Ne.symm (List.pairwise_iff_get.mp dist _ _ l)
  have ms : (∑ i,(F i).mass)=(trees.map JetTree.mass).sum := by
    simp only [F,JetTree.map_mass]
    rw [←List.sum_ofFn]
    congr 1
    exact (List.ofFn_getElem_eq_map trees JetTree.mass)
  have sq : (∑ i,(F i).squareMass)=(trees.map JetTree.squareMass).sum := by
    simp only [F,JetTree.map_squareMass]
    rw [←List.sum_ofFn]
    congr 1
    exact (List.ofFn_getElem_eq_map trees JetTree.squareMass)
  have hπ : φ (X:K[X])=PowerSeries.X := Polynomial.coe_X
  have pF (i : Fin trees.length) : (F i).satisfies PowerSeries.X (p.map φ) := by
    rw [←hπ]
    exact JetTree.map_satisfies φ _ _ _ (left _ (mem i))
  have qF (i : Fin trees.length) : (F i).satisfies PowerSeries.X (q.map φ) := by
    rw [←hπ]
    exact JetTree.map_satisfies φ _ _ _ (right _ (mem i))
  have n : p.map φ≠0 := fun z => pn ((Polynomial.map_injective φ (Polynomial.coe_injective K))
      (by simpa only [Polynomial.map_zero] using z))
  have eQ : red ((q.map (φ : K[X]→+*PowerSeries K)).eval (PowerSeries.C c)) =
      (residue q).eval c := by
    rw [←eval₂_at_apply (p := q.map (φ : K[X]→+*PowerSeries K)) red,eval₂_map,red_phi,←eval_map]
    simp
  have H := forest_resultant_budget_pad_left PowerSeries.X PowerSeries.X_ne_zero red
    (by simp) ps_unit F ad sep _ _ d e dp ep (natDegree_map_le.trans pd)
    (natDegree_map_le.trans qd) n (PowerSeries.C c) (ps_unit _ (eQ ▸ reg))
    (by rw [ms]; exact mass) pF qF
  rw [resultant_map_map,sq] at H
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  simpa only [coeToPowerSeries.ringHom_apply,Polynomial.coeff_coe] using
    (PowerSeries.X_pow_dvd_iff.mp H) j hj

theorem Extraction.resultant_budget_left {B : ℕ} {p q : BiPoly K} {d e : ℕ}
    (E : Extraction B p q e) (dp : 0< d) (ep : 0< e)
    (pd : p.natDegree≤ d) (qd : q.natDegree≤ e) (pn : p≠0)
    (c : K) (reg : (residue q).eval c≠0) :
    (X : K[X])^((E.trees.map JetTree.squareMass).sum)∣resultant p q d e :=
  localForest_resultant_budget_left E.trees E.admissible E.distinct E.mass E.left E.right
    dp ep pd qd pn c reg

theorem Extraction.resultant_budget_right {B : ℕ} {p q : BiPoly K} {d e : ℕ}
    (E : Extraction B p q d) (dp : 0< d) (ep : 0< e)
    (pd : p.natDegree≤ d) (qd : q.natDegree≤ e) (qn : q≠0)
    (c : K) (reg : (residue p).eval c≠0) :
    (X : K[X])^((E.trees.map JetTree.squareMass).sum)∣resultant p q d e := by
  have H := localForest_resultant_budget_left E.trees E.admissible E.distinct E.mass E.right E.left
    ep dp qd pd qn c reg
  rw [resultant_comm q p e d] at H
  exact (IsUnit.dvd_mul_left (isUnit_one.neg.pow _)).mp H


theorem extract_local_budget_roots [Infinite K] (B : ℕ) (p q : BiPoly K) (d e : ℕ)
    (dp : 0< d) (ep : 0< e) (pd : p.natDegree≤ d) (qd : q.natDegree≤ e)
    (pn : p≠0) (qn : q≠0) (prim : residue p≠0 ∨ residue q≠0) :
    ∃ cap,cap≤ max d e ∧ ∃ E : ExtractionRoots B p q cap,
      (X:K[X])^((E.core.trees.map JetTree.squareMass).sum)∣resultant p q d e := by
  have site (s : K[X]) (ne : s≠0) : ∃ c,s.eval c≠0 := by
    by_contra! all
    exact ne (zero_of_eval_zero _ all)
  rcases prim with h | h
  · let E := extractForestRoots B p q d pn qn (Or.inl ⟨h,natDegree_map_le.trans pd⟩)
    obtain ⟨c,reg⟩ := site (residue p) h
    exact ⟨d,le_max_left _ _,E,E.core.resultant_budget_right dp ep pd qd qn c reg⟩
  · let E := extractForestRoots B p q e pn qn (Or.inr ⟨h,natDegree_map_le.trans qd⟩)
    obtain ⟨c,reg⟩ := site (residue q) h
    exact ⟨e,le_max_right _ _,E,E.core.resultant_budget_left dp ep pd qd pn c reg⟩

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfPrefixExtractBudget6407

-- Source unit PrefixFlatten6407.lean
section UnitOfPrefixFlatten6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {K : Type*} [Field K] [CharP K 2]

abbrev Event (K : Type*) := List K × ℕ

noncomputable def JetTree.entries : {h : ℕ}→ JetTree K[X] h→ List (Event K)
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

private theorem list_sum_map_flatMap {A B : Type*} (f : A→ List B) (g : B→ℕ) (L : List A) :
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
    ∀ e∈t.entries,0< e.2 := by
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

private theorem pairwise_concat {A B : Type*} (rel : B→ B→ Prop)
    (L : List A) (f : A→ List B) (inner : ∀ a∈L,(f a).Pairwise rel)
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
end UnitOfPrefixFlatten6407
