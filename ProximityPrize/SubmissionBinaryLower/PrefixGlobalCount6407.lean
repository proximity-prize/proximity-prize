import ProximityPrize.SubmissionBinaryLower.PrefixNativeCount6407
import ProximityPrize.SubmissionBinaryLower.PrefixLocalReceipt6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407HardScalarResidual (fits)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

variable {L : Type*} [Field L] [CharP L 2]

noncomputable def chartSection (ι : K→+*L) (P : K[X]) (place : Option L) : L[X] :=
  place.elim (reflect 1048575 (P.map ι)) (fun x => taylor x (P.map ι))

private theorem mapped_list_sum {A : Type*} (l : List A) (g : A→ℕ) :
    (∑ i : Fin l.length,g (l.get i))=(l.map g).sum := by
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l g)

/-- Assemble the finite chart and infinity lists into the exact scalar
combinatorial count. -/
theorem native_prefix_count_from_places (ι : K→+*L) (u : I→K) (S : Finset (K[X]))
    (WF : ℕ) (lower : 5504993≤WF) (upper : WF≤5511879)
    (degree : ∀ P∈S,P.natDegree≤1048575)
    (shell : ∀ P∈S,1482269≤(fits u P).card ∧ (fits u P).card≤1482749)
    (places : Finset (Option L)) (events : places→List (Event L))
    (distinct : ∀ b,(events b).Pairwise (fun a c => a.1≠c.1))
    (pos : ∀ b,∀ e∈events b,0<e.2)
    (nonempty : ∀ b,∀ e∈events b,e.1≠[])
    (apart : ∀ i : I,∀ b : places,b.val=some (ι (BinaryIRSProfile.domain i)) →
      ∀ e∈events b,1<e.1.length)
    (budget : (∑ b,eventCost (events b))≤B6407WeightedPrefix.squaredBudget WF)
    (reward : ∀ P∈S,(∑ b,eventReward (events b) (chartSection ι P b.val))+
      3*(fits u P).card=WF-1048575+1) :
    S.card≤19124761562659934 := by
  classical
  let E := (b : places) × Fin (events b).length
  let bp (e : E) : Option L := e.1.val
  let ev (e : E) := (events e.1).get e.2
  have at_event (e : E) : ev e∈events e.1 := List.get_mem _ _
  have inj : Function.Injective (fun e : E => (bp e,(ev e).1)) := by
    rintro ⟨b,i⟩ ⟨c,j⟩ eq
    have e : b=c := Subtype.ext (congrArg Prod.fst eq)
    subst c
    have k : ((events b).get i).1=((events b).get j).1 := congrArg Prod.snd eq
    by_cases h : i=j
    · exact congrArg (Sigma.mk b) h
    · rcases lt_or_gt_of_ne h with h | h
      · exact False.elim ((List.pairwise_iff_get.mp (distinct b) _ _ h) k)
      · exact False.elim ((List.pairwise_iff_get.mp (distinct b) _ _ h) k.symm)
  have kp (e : E) : 0<(ev e).1.length :=
    List.length_pos_iff.mpr (nonempty _ _ (at_event e))
  have ap (i : I) (e : E) (h : bp e=some (ι (BinaryIRSProfile.domain i))) :
      1<(ev e).1.length := apart i e.1 h _ (at_event e)
  have wc (e : E) : 1≤(ev e).2 := pos _ _ (at_event e)
  have sq : (∑ e : E,(ev e).2^2)≤B6407WeightedPrefix.squaredBudget WF := by
    rw [Fintype.sum_sigma]
    apply le_trans _ budget
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro b _
    unfold ev eventCost
    exact mapped_list_sum (events b) (fun e => e.2^2)
  apply native_prefix_count_from_events ι u S WF lower upper degree shell bp (fun e => (ev e).1)
    (fun e => (ev e).2) inj kp ap wc sq
  intro P hP
  have e : (∑ e : E,if eventMatches ι 1048575 bp (fun j => (ev j).1) P e then (ev e).2 else 0)=
      ∑ b,eventReward (events b) (chartSection ι P b.val) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro b _
    unfold eventReward
    rw [←mapped_list_sum]
    apply Finset.sum_congr rfl
    intro j _
    have t : eventMatches ι 1048575 bp (fun j => (ev j).1) P ⟨b,j⟩ ↔
        keyMatches ((events b).get j).1 (chartSection ι P b.val) := by
      unfold eventMatches chartSection
      change (match b.val with
        | none => keyMatches ((events b).get j).1 (reflect 1048575 (P.map ι))
        | some x => keyMatches ((events b).get j).1 (taylor x (P.map ι))) ↔ _
      cases b.val <;> rfl
    simp only [t,ev]
  rw [e]
  exact reward P hP

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
