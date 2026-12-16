import ProximityPrize.SubmissionBinaryLower.PrefixExtractBudget6407
import ProximityPrize.SubmissionBinaryLower.PrefixFlatten6407
import ProximityPrize.SubmissionBinaryLower.PrefixRootFeatures6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3400000

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def eventCost (L : List (Event K)) : ℕ := (L.map (fun e => e.2^2)).sum
noncomputable def eventReward (L : List (Event K)) (P : K[X]) : ℕ :=
  (L.map (fun e => if keyMatches e.1 P then e.2 else 0)).sum

private theorem sum_map_flatMap {A B : Type*} (L : List A) (f : A→List B) (g : B→ℕ) :
    ((L.flatMap f).map g).sum=(L.map (fun a => ((f a).map g).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

structure LocalReceipt (B : ℕ) (p q : BiPoly K) (d e : ℕ) where
  events : List (Event K)
  distinct : events.Pairwise (fun x y => x.1≠y.1)
  positive : ∀ x∈events,0<x.2
  nonemptyKey : ∀ x∈events,x.1≠[]
  spend : (Polynomial.X:K[X])^(eventCost events)∣resultant p q d e
  earn : ∀ s : K[X],p.eval s≠0 → commonEvalOrder p q s≤B →
    eventReward events s=commonEvalOrder p q s
  weightUpper : ∀ j∈events,j.2≤max d e

theorem local_receipt [Infinite K] (B : ℕ) (p q : BiPoly K) (d e : ℕ)
    (dp : 0<d) (ep : 0<e) (pd : p.natDegree≤d) (qd : q.natDegree≤e)
    (pn : p≠0) (qn : q≠0) (prim : residue p≠0 ∨ residue q≠0) :
    Nonempty (LocalReceipt B p q d e) := by
  obtain ⟨cap,hcap,Er,spend⟩ := extract_local_budget_roots B p q d e dp ep pd qd pn qn prim
  let E := Er.core
  let L := E.trees.flatMap JetTree.entries
  refine ⟨⟨L,forest_entries_distinct E.trees E.admissible E.distinct,?_,?_,?_,?_,?_⟩⟩
  · intro x mem
    obtain ⟨t,ht,xt⟩ := List.mem_flatMap.mp mem
    exact t.entries_pos (E.admissible t ht) x xt
  · intro x mem
    obtain ⟨t,_,xt⟩ := List.mem_flatMap.mp mem
    exact t.entries_nonempty_key x xt
  · unfold eventCost
    rw [sum_map_flatMap]
    have eq : (E.trees.map (fun t => (t.entries.map (fun e => e.2^2)).sum))=
        E.trees.map JetTree.squareMass := by
      apply List.map_congr_left
      intro c _
      exact c.entries_squareMass
    rw [eq]
    exact spend
  · intro s sn le
    unfold eventReward
    rw [sum_map_flatMap]
    have eq : (E.trees.map (fun t => (t.entries.map (fun e => if keyMatches e.1 s then e.2 else 0)).sum))=
        E.trees.map (fun t => t.reward s) := by
      apply List.map_congr_left
      intro c _
      exact c.entries_reward s
    rw [eq]
    exact E.earns s sn le
  · intro j hj
    obtain ⟨tree,ht,he⟩ := List.mem_flatMap.mp hj
    have tm : tree.mass≤(E.trees.map JetTree.mass).sum := by
      apply List.le_sum_of_mem
      exact List.mem_map.mpr ⟨tree,ht,rfl⟩
    exact (tree.entries_weight_le (E.admissible tree ht) j he).trans
      (tm.trans (E.mass.trans hcap))


theorem prepended_event_reward (L : List (Event K)) (P U : K[X]) (y : K)
    (h : P=C y+Polynomial.X*U) :
    eventReward (L.map (fun e => (y::e.1,e.2))) P=eventReward L U := by
  have val : P.eval 0=y := by rw [h]; simp
  have tail : sectionTail P=U := by
    have e := sectionTail_eq P
    rw [val] at e
    have z : (Polynomial.X:K[X])*sectionTail P=Polynomial.X*U :=
      add_left_cancel (e.symm.trans h)
    exact mul_left_cancel₀ X_ne_zero z
  unfold eventReward
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  simp [Function.comp_def,matches_cons,val,tail]

theorem prepended_event_no_reward (L : List (Event K)) (P : K[X]) (y : K)
    (h : P.eval 0≠y) :
    eventReward (L.map (fun e => (y::e.1,e.2))) P=0 := by
  unfold eventReward
  rw [List.map_map]
  have k : ((fun e : Event K => if keyMatches e.1 P then e.2 else 0) ∘
      (fun e : Event K => (y::e.1,e.2)))=fun _ => 0 := by
    funext e
    simp [Function.comp_def,matches_cons,Ne.symm h]
  rw [k]
  simp

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
