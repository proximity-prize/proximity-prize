import ProximityPrize.SubmissionBinaryLower.PrefixOverlap6407
import ProximityPrize.SubmissionBinaryLower.PrefixFlatten6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
local notation (priority := high) "X" => Polynomial.X

variable {L I J : Type*} [Field L] [CharP L 2]

/-- Raw agreements and all matched higher prefix events obey one degree budget.
The extra key is represented in the original Taylor chart, including the
received coefficient as its first entry when the regular opening was used. -/
theorem matched_incidence_pair (P Q : L[X]) (w : ℕ)
    (pd : P.natDegree≤w) (qd : Q.natDegree≤w) (ne : P≠Q)
    (raw : Finset I) (point : I↪L)
    (rawFits : ∀ i∈raw,P.eval (point i)=Q.eval (point i))
    (events : Finset J) (places : J→Option L) (keys : J→List L)
    (keyInj : Set.InjOn (fun j => (places j,keys j)) (events : Set J))
    (pos : ∀ j∈events,0<(keys j).length)
    (apart : ∀ i∈raw,∀ j∈events,places j=some (point i) → 1<(keys j).length)
    (both : ∀ j∈events, match places j with
      | some x => keyMatches (keys j) (taylor x P) ∧ keyMatches (keys j) (taylor x Q)
      | none => keyMatches (keys j) (reflect w P) ∧ keyMatches (keys j) (reflect w Q)) :
    raw.card+events.card≤w := by
  classical
  let all := raw.disjSum events
  let chart : I⊕J→Option L := Sum.elim (some ∘ point) places
  let depth : I⊕J→ℕ := Sum.elim (fun _ => 0) (fun j => (keys j).length-1)
  have seen : Set.InjOn (fun c => (chart c,depth c)) (all : Set (I⊕J)) := by
    intro c hc d hd eq
    rcases c with a | a <;> rcases d with b | b
    · have e : some (point a)=some (point b) := congrArg Prod.fst eq
      exact congrArg Sum.inl (point.injective (Option.some.inj e))
    · have ha : a∈raw := by simpa [all] using hc
      have hb : b∈events := by simpa [all] using hd
      have e : some (point a)=places b := congrArg Prod.fst eq
      have l : 0=(keys b).length-1 := congrArg Prod.snd eq
      have k := apart a ha b hb e.symm
      omega
    · have ha : a∈events := by simpa [all] using hc
      have hb : b∈raw := by simpa [all] using hd
      have e : places a=some (point b) := congrArg Prod.fst eq
      have l : (keys a).length-1=0 := congrArg Prod.snd eq
      have k := apart b hb a ha e
      omega
    · have ha : a∈events := by simpa [all] using hc
      have hb : b∈events := by simpa [all] using hd
      have e : places a=places b := congrArg Prod.fst eq
      have l : (keys a).length-1=(keys b).length-1 := congrArg Prod.snd eq
      have aa := pos a ha
      have bb := pos b hb
      have len : (keys a).length=(keys b).length := by omega
      have ma := (both a ha)
      have mb := (both b hb)
      rw [←e] at mb
      have keyEq : keys a=keys b := by
        cases h : places a with
        | none =>
          rw [h] at ma mb
          exact matched_keys_same_depth _ _ _ ma.1 mb.1 len
        | some x =>
          rw [h] at ma mb
          exact matched_keys_same_depth _ _ _ ma.1 mb.1 len
      exact congrArg Sum.inr (keyInj ha hb (Prod.ext e keyEq))
  have same (c : I⊕J) (hc : c∈all) : match chart c with
      | some x => X^(depth c+1)∣taylor x (P-Q)
      | none => X^(depth c+1)∣reflect w (P-Q) := by
    cases c with
    | inl i =>
      have h : i∈raw := by simpa [all] using hc
      change X^1∣taylor (point i) (P-Q)
      rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,taylor_eval,zero_add,eval_sub,rawFits i h,sub_self]

    | inr j =>
      have h : j∈events := by simpa [all] using hc
      have b := both j h
      change match places j with
        | some x => X^((keys j).length-1+1)∣taylor x (P-Q)
        | none => X^((keys j).length-1+1)∣reflect w (P-Q)
      rw [Nat.sub_add_cancel (pos j h)]
      cases e : places j with
      | none =>
        rw [e] at b
        rw [reflect_sub]
        exact common_key_dvd _ _ _ b.1 b.2
      | some x =>
        rw [e] at b
        change X^(keys j).length∣(taylorAlgHom x) (P-Q)
        rw [map_sub]
        exact common_key_dvd _ _ _ b.1 b.2
  have h := shared_prefix_count P Q w pd qd ne all chart depth seen same
  rwa [Finset.card_disjSum] at h

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
