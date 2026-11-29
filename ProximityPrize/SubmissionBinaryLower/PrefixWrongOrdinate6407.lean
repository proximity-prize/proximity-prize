import ProximityPrize.SubmissionBinaryLower.PrefixEraseOrigin6407
import ProximityPrize.SubmissionBinaryLower.PrefixSpecialBlocks6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile

open Polynomial ProximityPrize.Benchmark
open B6407Prefix B6407SphericalTensor B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5800
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field

variable {L : Type} [Field L] [CharP L 2]

private theorem singleton_match (y : L) (P : L[X]) :
    keyMatches [y] P ↔ P.eval 0=y := by simp [keyMatches,coeff_zero_eq_eval_zero]

/-- The exceptional order-two node of weight three. The two wrong ordinates
remain ordinary first keys and use the exclusive-symbol center adjustment. -/
theorem order_two_wrong_block (S : Finset (K[X])) (sec : K[X] → L[X])
    (cost : ℕ) (evalOrd fit : K[X] → ℕ) (y : L)
    {B cap : ℕ} {a b : BiPoly L} (E : ExtractionRoots B a b cap) (capHi : cap≤5)
    (present : [y]∈eventKeys E.flat) (three : E.weight [y]=3)
    (primitive : residue b≠0) (deg : (residue b).natDegree≤5)
    (square : eventCost E.flat≤cost)
    (earn : ∀ P∈S,eventReward E.flat (sec P)=evalOrd P)
    (bit : ∀ P∈S,fit P=if keyMatches [y] (sec P) then 1 else 0)
    (land : ∀ P∈S,[(sec P).eval 0]∈eventKeys E.flat) :
    ∃ blk : CenterBlock S sec (some 2) cost evalOrd fit,∃ o : blk.keys,
      o.val=[y] ∧ 0<blk.center o := by
  classical
  let keys := eventKeys E.flat
  let w (i : keys) := E.weight i.val
  let origin : keys := ⟨[y],present⟩
  let tag : Finset keys := Finset.univ.filter (fun i => i.val.length=1 ∧ i≠origin)
  have no : origin∉tag := by simp [tag]
  have singleton (i : tag) : ∃ q : L,i.val.val=[q] := by
    have l : i.val.val.length=1 := (Finset.mem_filter.mp i.property).2.1
    exact List.length_eq_one_iff.mp l
  choose ordinate key using singleton
  let f : tag↪L := ⟨ordinate,fun i j e => Subtype.ext (Subtype.ext (by rw [key,key,e]))⟩
  let others : Finset L := Finset.univ.map f
  have away : y∉others := by
    intro h
    obtain ⟨i,_,ji⟩ := Finset.mem_map.mp h
    exact (Finset.mem_filter.mp i.property).2.2 (Subtype.ext (by rw [key,show ordinate i=y from ji]))
  have sumOther : (∑ z∈others,E.weight [z])=∑ i∈tag,w i := by
    rw [Finset.sum_map]
    have h (i : tag) : E.weight [f i]=w i.val := by
      change E.weight [ordinate i]=E.weight i.val.val
      rw [key]
    simp_rw [h]
    exact subtype_weight_sum _ w
  have root := (E.first_exact y present).2.2
  rw [three] at root
  have other (z : L) (hz : z∈others) : OrdinaryOrder (shiftBi 0 z b) (E.weight [z]) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    apply (E.first_exact _ _).2.2
    change [ordinate i]∈keys
    rw [←key i]
    exact i.val.property
  have sBound := other_root_mass_le b y 3 others (fun z => E.weight [z]) away primitive root other
  rw [sumOther] at sBound
  have mass : (∑ i∈tag,w i)≤2 := by omega
  have aux (i : keys) : (i.val,w i)∈E.flat := eventWeight_cover E.flat E.flat_distinct _ i.property
  have wp (i : keys) : 0<w i := by
    obtain ⟨T,ht,hi⟩ := List.mem_flatMap.mp (aux i)
    exact T.entries_pos (E.core.admissible T ht) _ hi
  have wUp (i : keys) : w i≤6 := by
    obtain ⟨T,ht,hi⟩ := List.mem_flatMap.mp (aux i)
    have tm : T.mass≤(E.core.trees.map JetTree.mass).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨T,ht,rfl⟩)
    exact (T.entries_weight_le (E.core.admissible T ht) _ hi).trans
      (tm.trans (E.core.mass.trans (capHi.trans (by decide))))
  have card : tag.card≤2 := by
    have e := Finset.sum_le_sum (s:=tag) (fun i _ => show (1:ℕ)≤w i from wp i)
    exact (by simpa using e : tag.card≤∑ j∈tag,w j).trans mass
  have positive (i : keys) : 0 < i.val.length := by
    obtain ⟨T,ht,hi⟩ := List.mem_flatMap.mp (aux i)
    exact List.length_pos_iff.mpr (T.entries_nonempty_key _ hi)
  have wr (P : K[X]) (hp : P∈S) :
      (∑ i : keys,if keyMatches i.val (sec P) then w i else 0)=evalOrd P := by
    rw [subtype_weight_sum keys (fun k => if keyMatches k (sec P) then E.weight k else 0)]
    exact (eventWeight_reward E.flat E.flat_distinct (sec P)).trans (earn P hp)
  have fitR (P : K[X]) (hp : P∈S) :
      (if keyMatches origin.val (sec P) then (1:ℝ) else 0)=fit P := by
    exact_mod_cast (bit P hp).symm
  have matchCount (P : K[X]) (hp : P∈S) :
      (tag.filter fun i => keyMatches i.val (sec P)).card+fit P=1 := by
    let z := (sec P).eval 0
    rw [bit P hp]
    by_cases h : z=y
    · have em : (tag.filter fun i => keyMatches i.val (sec P))=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨tid,matchr⟩ := Finset.mem_filter.mp hi
        let j : tag := ⟨i,tid⟩
        rw [key j,singleton_match] at matchr
        have eq : i.val=[y] := (key j).trans (congrArg (fun t => [t]) (matchr.symm.trans h))
        exact (Finset.mem_filter.mp tid).2.2 (Subtype.ext eq)
      rw [em,Finset.card_empty,if_pos ((singleton_match y (sec P)).mpr h)]
    · let i : keys := ⟨[z],land P hp⟩
      have ie : i∈tag := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        refine ⟨rfl,?_⟩
        intro e
        exact h ((List.cons.inj (congrArg Subtype.val e)).1)⟩
      have singleton : (tag.filter fun j => keyMatches j.val (sec P))={i} := by
        apply Finset.ext
        intro j
        simp only [Finset.mem_filter,Finset.mem_singleton]
        constructor
        · rintro ⟨t,m⟩
          let v : tag := ⟨j,t⟩
          rw [key v,singleton_match] at m
          exact Subtype.ext ((key v).trans (by rw [←m]))
        · rintro rfl
          exact ⟨ie,(singleton_match z (sec P)).mpr rfl⟩
      rw [singleton,Finset.card_singleton,if_neg (fun e => h ((singleton_match _ _).mp e)),add_zero]
  have sumSquare : (∑ i : keys,(w i)^2)=eventCost E.flat := by
    rw [subtype_weight_sum keys (fun k => (E.weight k)^2)]
    exact eventWeight_cost E.flat E.flat_distinct
  have remove := Finset.sum_erase_add Finset.univ (fun i : keys => (w i)^2) (Finset.mem_univ origin)
  change _+E.weight [y]^2=_ at remove
  rw [three,sumSquare] at remove
  have en : (∑ i∈Finset.univ.erase origin,(w i)^2)+11≤cost+2 := by omega
  have sz := Finset.sum_le_sum (s:=Finset.univ.erase origin) (fun i _ =>
    show 1≤(w i)^2 by have h := wp i; nlinarith)
  simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ origin),Finset.card_univ,
    Fintype.card_coe,nsmul_eq_mul,mul_one,Nat.cast_id] at sz
  have nonzero : 0<keys.card := Finset.card_pos.mpr ⟨_,origin.property⟩
  have bound : keys.card+11≤cost+3 := by omega
  obtain ⟨B,e,op⟩ := wrong_center_block S sec cost evalOrd fit keys origin w tag no card mass three
    wUp positive wr fitR matchCount en bound
  have inv {T U : Finset (List L)} (eq : T=U) (u : U) : (eq.symm ▸ u : T).val=u.val := by
    subst T
    rfl
  exact ⟨B,e.symm ▸ origin,inv e origin,op⟩

end ProximityPrize.SubmissionBinaryLower.B6407PrefixProfile
