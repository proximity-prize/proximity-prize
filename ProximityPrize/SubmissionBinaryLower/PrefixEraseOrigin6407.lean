import ProximityPrize.SubmissionBinaryLower.PrefixAdjustedBlock6407
import ProximityPrize.SubmissionBinaryLower.PrefixRawFrame6407
set_option Elab.async false

-- merged module PrefixChartBlock6407
section Merged_PrefixChartBlock6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark
open B6407Prefix B6407SphericalTensor
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field

variable {L : Type} [Field L] [CharP L 2]

theorem subtype_weight_sum {T : Type*} (s : Finset T) (f : T→ℕ) :
    (∑ i : s,f i.val)=∑ i∈s,f i := by
  rw [Finset.univ_eq_attach (s := s),Finset.sum_attach s f]

theorem subtype_erase_sum {T : Type*} [DecidableEq T] (s : Finset T) (f : T→ℕ) (o : s) :
    (∑ i∈Finset.univ.erase o,f i.val)=∑ i∈s.erase o.val,f i := by
  have e := Finset.sum_erase_add Finset.univ (fun i : s => f i.val) (Finset.mem_univ o)
  have u := Finset.sum_erase_add s f o.property
  rw [subtype_weight_sum] at e
  exact Nat.add_right_cancel (e.trans u.symm)

theorem ordinary_chart_block (S : Finset (K[X])) (sec : K[X] → L[X])
    (rawOrd : K[X] → ℕ) (spent : ℕ) (es : List (Event L))
    (dis : es.Pairwise (fun a b => a.1≠b.1))
    (pos : ∀ e∈es,0<e.2) (ub : ∀ e∈es,e.2≤5)
    (nonempty : ∀ e∈es,e.1≠[])
    (cost : eventCost es≤spent)
    (earn : ∀ P∈S,eventReward es (sec P)=rawOrd P) :
    ∃ blk : CenterBlock S sec none spent rawOrd (fun _ => 0),blk.keys=eventKeys es := by
  classical
  let keys := eventKeys es
  let w (i : keys) := eventWeight es dis i.val
  have m (i : keys) : (i.val,w i)∈es := eventWeight_cover es dis _ i.property
  exact no_origin_block S sec spent rawOrd keys w
    (fun i => pos _ (m i)) (fun i => ub _ (m i))
    (fun i => List.length_pos_iff.mpr (nonempty _ (m i)))
    (fun P hP => (subtype_weight_sum _ _).trans ((eventWeight_reward es dis (sec P)).trans (earn P hP)))
    (by
      have a := subtype_weight_sum keys (fun k => (eventWeight es dis k)^2)
      rw [eventWeight_cost] at a
      exact a.trans_le cost)

/-- Add the original received singleton to an unpatched chart.
This covers order zero, a simple order-one root, the two pure openings,
and the all-fit center adjustment at order three. -/
theorem pure_chart_block (S : Finset (K[X])) (sec : K[X] → L[X]) (j : Fin 4)
    (rawOrd fit : K[X] → ℕ) (spent : ℕ) (es : List (Event L))
    (y : L) (dis : es.Pairwise (fun a b => a.1≠b.1))
    (noOrig : [y]∉eventKeys es)
    (pos : ∀ e∈es,0<e.2) (ub : ∀ e∈es,e.2≤5) (nonempty : ∀ e∈es,e.1≠[])
    (cost : eventCost es+orderDebit j≤spent)
    (earn : ∀ P∈S,eventReward es (sec P)+orderWeight j*fit P=rawOrd P)
    (bit : ∀ P∈S,fit P=if keyMatches [y] (sec P) then 1 else 0)
    (forced : j=3 → ∀ P∈S,keyMatches [y] (sec P)) :
    ∃ B : CenterBlock S sec (some j) spent rawOrd fit,∃ o : B.keys,
      o.val=[y] ∧ 0<B.center o := by
  classical
  let ks := eventKeys es
  let keys := insert [y] ks
  let w (i : List L) := if i=[y] then orderWeight j else eventWeight es dis i
  let orig : keys := ⟨[y],Finset.mem_insert_self _ _⟩
  have wOrig : w orig.val=orderWeight j := by simp [w,orig]
  have other (i : keys) (ne : i≠orig) :
      i.val∈ks ∧ w i.val=eventWeight es dis i.val := by
    have zz : i.val≠[y] := fun e => ne (Subtype.ext e)
    exact ⟨(Finset.mem_insert.mp i.property).resolve_left zz,if_neg zz⟩
  have win (i : List L) (h : i∈ks) : w i=eventWeight es dis i :=
    by
      have ne : i≠[y] := fun e => noOrig (e ▸ h)
      exact if_neg ne
  have mem (i : List L) (h : i∈ks) : (i,eventWeight es dis i)∈es :=
    eventWeight_cover es dis i h
  have all (i : keys) : w i.val≤5 := by
    by_cases eq : i=orig
    · rw [eq,wOrig]
      fin_cases j <;> decide
    · rw [(other i eq).2]
      exact ub _ (mem _ (other i eq).1)
  have long (i : keys) : 0 < i.val.length := by
    by_cases eq : i=orig
    · rw [eq]; change 0<(1:ℕ); decide
    · exact List.length_pos_iff.mpr (nonempty _ (mem _ (other i eq).1))
  have erase : keys.erase orig.val=ks := by
    simp [keys,orig,ks,noOrig]
  have energy : (∑ i∈Finset.univ.erase orig,(w i.val)^2)+orderDebit j≤spent := by
    have eq : (∑ i∈ks,(w i)^2)=eventCost es := by
      calc
        _ = ∑ k∈ks,(eventWeight es dis k)^2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [win i hi]
        _ = eventCost es := eventWeight_cost es dis
    have de : (∑ i∈Finset.univ.erase orig,(w i.val)^2)=∑ i∈keys.erase orig.val,(w i)^2 :=
      subtype_erase_sum keys (fun k => (w k)^2) orig
    rw [erase,eq] at de
    exact (congrArg (fun n : ℕ => n+orderDebit j) de).trans_le cost
  have reward (P : K[X]) (hp : P∈S) :
      (∑ i : keys,if keyMatches i.val (sec P) then w i.val else 0)=rawOrd P := by
    rw [subtype_weight_sum keys (fun k => if keyMatches k (sec P) then w k else 0)]
    unfold keys
    rw [Finset.sum_insert noOrig]
    have qa : (∑ i∈ks,if keyMatches i (sec P) then w i else 0)=eventReward es (sec P) := by
      calc
        _ = ∑ i∈ks,if keyMatches i (sec P) then eventWeight es dis i else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [win i hi]
        _ = _ := eventWeight_reward es dis (sec P)
    rw [qa,show w [y]=orderWeight j from wOrig]
    have fitEq : (if keyMatches [y] (sec P) then orderWeight j else 0)=orderWeight j*fit P := by
      rw [bit P hp]
      split <;> simp_all
    rw [fitEq,add_comm]
    exact earn P hp
  obtain ⟨B,e,cp⟩ := plain_origin_block S sec j spent rawOrd fit keys orig (fun i => w i.val)
    wOrig (fun i h => by rw [(other i h).2]; exact pos _ (mem _ (other i h).1))
    all long reward (fun P hp => by exact_mod_cast (bit P hp).symm) forced energy
  have castVal {T U : Finset (List L)} (eq : T=U) (u : U) :
      (eq.symm ▸ u : T).val=u.val := by subst T; rfl
  exact ⟨B,e.symm ▸ orig,castVal e orig,cp⟩

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixChartBlock6407

-- merged module PrefixEraseOrigin6407
section Merged_PrefixEraseOrigin6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark
open B6407Prefix
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field

variable {L : Type} [Field L] [CharP L 2]

/-- Replace the raw first node by the received fit coordinate without
changing reward or pair incidence. -/
theorem drop_root_chart_block (S : Finset (K[X])) (sec : K[X] → L[X]) (j : Fin 4)
    (rawOrd fit : K[X] → ℕ) (spent : ℕ) (es : List (Event L))
    (y : L) (dis : es.Pairwise (fun a b => a.1≠b.1))
    (root : ([y],orderWeight j)∈es)
    (pos : ∀ e∈es,0<e.2) (ub : ∀ e∈es,e.2≤5) (nonempty : ∀ e∈es,e.1≠[])
    (cost : eventCost es+orderDebit j≤spent+(orderWeight j)^2)
    (earn : ∀ P∈S,eventReward es (sec P)=rawOrd P)
    (bit : ∀ P∈S,fit P=if keyMatches [y] (sec P) then 1 else 0)
    (forced : j=3 → ∀ P∈S,keyMatches [y] (sec P)) :
    ∃ B : CenterBlock S sec (some j) spent rawOrd fit,∃ o : B.keys,
      o.val=[y] ∧ 0<B.center o := by
  classical
  let e : Event L := ([y],orderWeight j)
  let tail := es.erase e
  have perm : es.Perm (e::tail) := List.perm_cons_erase root
  have dis' : (e::tail).Pairwise (fun a b => a.1≠b.1) :=
    (perm.pairwise_iff (fun {a b} h => Ne.symm h)).mp dis
  have no : [y]∉eventKeys tail := by
    intro h
    obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp h
    exact (List.pairwise_cons.mp dis').1 _ (List.mem_toFinset.mp hd) eq.symm
  have mem (d : Event L) (hd : d∈tail) : d∈es := perm.mem_iff.mpr (by simp [hd])
  have spentEq : eventCost es=(orderWeight j)^2+eventCost tail := by
    unfold eventCost
    exact (perm.map (fun e => e.2^2)).sum_eq
  have paid : eventCost tail+orderDebit j≤spent := by rw [spentEq] at cost; omega
  have reward (P : K[X]) (hp : P∈S) :
      eventReward tail (sec P)+orderWeight j*fit P=rawOrd P := by
    have p := (perm.map fun e => if keyMatches e.1 (sec P) then e.2 else 0).sum_eq
    change eventReward es (sec P)=(if keyMatches [y] (sec P) then orderWeight j else 0)+eventReward tail (sec P) at p
    rw [earn P hp] at p
    rw [bit P hp]
    by_cases h : keyMatches [y] (sec P) <;> simp [h] at p ⊢ <;> omega
  exact pure_chart_block S sec j rawOrd fit spent tail y (List.pairwise_cons.mp dis').2 no
    (fun d hd => pos d (mem d hd)) (fun d hd => ub d (mem d hd))
    (fun d hd => nonempty d (mem d hd)) paid reward bit forced

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

end Merged_PrefixEraseOrigin6407
