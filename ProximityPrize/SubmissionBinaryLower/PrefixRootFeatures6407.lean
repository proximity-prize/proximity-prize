import ProximityPrize.SubmissionBinaryLower.PrefixFlatten6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {K : Type*} [Field K] [CharP K 2]

theorem JetTree.entries_singleton_weight {h : ℕ} (t : JetTree K[X] h) :
    ∀ e∈t.entries,e.1.length=1 → e=([t.center.eval 0],t.mass) := by
  cases h with
  | zero =>
    intro e mem _
    exact List.mem_singleton.mp mem
  | succ h =>
    intro e mem one
    change e ∈ _ :: _ at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp mem
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      have p := entries_nonempty_key c d hd
      have l : 0<d.1.length := List.length_pos_iff.mpr p
      simp only [List.length_cons] at one
      omega

private theorem list_sum_map_flatMap {A B : Type*} (f : A→List B) (g : B→ℕ) (l : List A) :
    ((l.flatMap f).map g).sum=(l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private theorem singleton_entries {h : ℕ} (t : JetTree K[X] h) :
    (t.entries.map (fun e => if e.1.length=1 then e.2 else 0)).sum=t.mass := by
  cases h with
  | zero => simp [JetTree.entries,JetTree.mass]
  | succ h =>
    simp only [JetTree.entries,JetTree.mass,List.map_cons,List.sum_cons,List.length_cons,List.length_nil,
      Nat.zero_add,if_true,list_sum_map_flatMap]
    suffices g : (t.2.2.map (fun a =>
        ((a.entries.map fun e => (t.1.eval 0::e.1,e.2)).map
          (fun e => if e.1.length=1 then e.2 else 0)).sum)).sum=0 by
          exact (congrArg (t.2.1 + ·) g).trans (Nat.add_zero _)
    have z (c : JetTree K[X] h) :
        ((c.entries.map fun e => (t.1.eval 0::e.1,e.2)).map
          (fun e => if e.1.length=1 then e.2 else 0)).sum=0 := by
      rw [List.map_map]
      have e : (c.entries.map
          ((fun e : Event K => if e.1.length=1 then e.2 else 0) ∘
            fun e => (t.1.eval 0::e.1,e.2)))=c.entries.map (fun _ => 0) := by
        apply List.map_congr_left
        intro e he
        have ne := JetTree.entries_nonempty_key c e he
        have l : 0<e.1.length := List.length_pos_iff.mpr ne
        change (if e.1.length+1=1 then e.2 else 0)=0
        rw [if_neg (by omega)]
      rw [e]
      simp
    simp only [List.map_map] at z
    simp [z]

theorem JetTree.second_key_mass {h : ℕ} (t : JetTree K[X] h)
    (ad : t.admissible (evalRingHom 0 : K[X]→+*K)) :
    (t.entries.map (fun e => if e.1.length=2 then e.2 else 0)).sum≤t.mass := by
  cases h with
  | zero => simp [JetTree.entries,JetTree.mass]
  | succ h =>
    simp only [JetTree.entries,JetTree.mass,List.map_cons,List.sum_cons,List.length_cons,List.length_nil,
      Nat.zero_add,show (1:ℕ)≠2 by decide,if_false,zero_add,list_sum_map_flatMap]
    have e : (t.2.2.map (fun a =>
        ((a.entries.map fun e => (t.1.eval 0::e.1,e.2)).map
          (fun e => if e.1.length=2 then e.2 else 0)).sum))=t.2.2.map JetTree.mass := by
      apply List.map_congr_left
      intro c _
      rw [List.map_map]
      have ee : ((fun e : Event K => if e.1.length=2 then e.2 else 0) ∘
          (fun e : Event K => (t.1.eval 0::e.1,e.2)))=
          (fun e : Event K => if e.1.length=1 then e.2 else 0) := by
        funext e
        change (if e.1.length+1=2 then e.2 else 0)=_
        have iff : e.1.length+1=2 ↔ e.1.length=1 := by omega
        simp [iff]
      rw [ee]
      exact singleton_entries c
    rw [e]
    exact ad.2.1

theorem JetTree.entries_weight_le {h : ℕ} (t : JetTree K[X] h)
    (ad : t.admissible (evalRingHom 0 : K[X]→+*K)) :
    ∀ e∈t.entries,e.2≤t.mass := by
  induction h with
  | zero =>
    intro e he
    change e∈[([t.1.eval 0],t.2)] at he
    obtain rfl := List.mem_singleton.mp he
    exact le_rfl
  | succ h ih =>
    intro e he
    change e ∈ _ :: _ at he
    rcases List.mem_cons.mp he with rfl | he
    · exact le_rfl
    · obtain ⟨c,ct,ce⟩ := List.mem_flatMap.mp he
      obtain ⟨v,vc,rfl⟩ := List.mem_map.mp ce
      have cMass : c.mass≤(t.2.2.map JetTree.mass).sum := by
        apply List.le_sum_of_mem
        exact List.mem_map.mpr ⟨c,ct,rfl⟩
      exact (ih c (ad.2.2.2 _ ct) v vc).trans (cMass.trans ad.2.1)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
