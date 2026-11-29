import ProximityPrize.SubmissionBinaryLower.PrefixIncidence6407
import ProximityPrize.SubmissionBinaryLower.WeightedPrefixArithmetic6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407HardScalarResidual (fits)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

variable {L J : Type*} [Field L] [CharP L 2] [Fintype J] [DecidableEq J]

def eventMatches (ι : K→+*L) (w : ℕ) (places : J→Option L) (keys : J→List L)
    (P : K[X]) (j : J) : Prop :=
  match places j with
  | none => keyMatches (keys j) (reflect w (P.map ι))
  | some x => keyMatches (keys j) (taylor x (P.map ι))

/-- Unpack native fit incidence and canonical finite-place/infinity prefix
keys for the checked scalar counting inequality. -/
theorem native_prefix_count_from_events (ι : K→+*L) (u : I→K) (S : Finset (K[X]))
    (WF : ℕ) (lower : 5504993≤WF) (upper : WF≤5511879)
    (degree : ∀ P∈S,P.natDegree≤1048575)
    (shell : ∀ P∈S,1482349≤(fits u P).card ∧ (fits u P).card≤1482749)
    (places : J→Option L) (keys : J→List L) (wt : J→ℕ)
    (inject : Function.Injective (fun j => (places j,keys j)))
    (keypos : ∀ j,0<(keys j).length)
    (apart : ∀ i : I,∀ j,places j=some (ι (BinaryIRSProfile.domain i)) →
      1<(keys j).length)
    (wpos : ∀ j,1≤wt j)
    (budget : (∑ j,wt j^2)≤B6407WeightedPrefix.squaredBudget WF)
    (reward : ∀ P∈S,
      (∑ j,if eventMatches ι 1048575 places keys P j then wt j else 0)+
        3*(fits u P).card=WF-1048575+1) :
    S.card≤19124761562659934 := by
  classical
  let extra (P : S) : Finset J := Finset.univ.filter (eventMatches ι 1048575 places keys P.val)
  apply B6407WeightedPrefix.native_prefix_count u S WF lower upper extra wt wpos budget
  · intro P
    exact shell P.val P.property
  · intro P
    have h := reward P.val P.property
    have hx := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast at hx
    have e : (∑ j,(wt j:ℝ)*B6407ExteriorIncidence.indicator (extra P) j)=
        (∑ j,if eventMatches ι 1048575 places keys P.val j then (wt j:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : eventMatches ι 1048575 places keys P.val j <;>
        simp [B6407ExteriorIncidence.indicator,extra,h]
    rw [e]
    have lo : 1048575≤WF := by omega
    rw [Nat.cast_sub lo] at hx
    rw [Nat.cast_add,Nat.cast_sub lo,Nat.cast_one]
    linarith only [hx]
  · intro P Q ne
    let T : I↪L := ⟨fun i => ι (BinaryIRSProfile.domain i),
      ι.injective.comp BinaryIRSProfile.domain.injective⟩
    have mp : (P.val.map ι).natDegree≤1048575 := natDegree_map_le.trans (degree P.val P.property)
    have mq : (Q.val.map ι).natDegree≤1048575 := natDegree_map_le.trans (degree Q.val Q.property)
    have mn : P.val.map ι≠Q.val.map ι := fun h =>
      ne (Subtype.ext (Polynomial.map_injective ι ι.injective h))
    apply matched_incidence_pair (P.val.map ι) (Q.val.map ι) _ mp mq mn
      (fits u P.val∩fits u Q.val) T ?_ (extra P∩extra Q) places keys
      inject.injOn (fun j _ => keypos j) (fun i _ j _ h => apart i j h)
    swap
    · intro i hi
      obtain ⟨p,q⟩ := Finset.mem_inter.mp hi
      have ep := (Finset.mem_filter.mp p).2
      have eq := (Finset.mem_filter.mp q).2
      change (P.val.map ι).eval (ι (BinaryIRSProfile.domain i))=
        (Q.val.map ι).eval (ι (BinaryIRSProfile.domain i))
      rw [eval_map,eval_map,eval₂_at_apply,eval₂_at_apply,ep,eq]
    · intro j hj
      obtain ⟨hp,hq⟩ := Finset.mem_inter.mp hj
      have hp := (Finset.mem_filter.mp hp).2
      have hq := (Finset.mem_filter.mp hq).2
      unfold eventMatches at hp hq
      cases h : places j <;> rw [h] at hp hq <;> exact ⟨hp,hq⟩

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
