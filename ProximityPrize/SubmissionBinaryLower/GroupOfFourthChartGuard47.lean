import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearEquiv47
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
import ProximityPrize.SubmissionBinaryLower.P64C6Res
import ProximityPrize.SubmissionBinaryLower.GroupOfP64Light
import ProximityPrize.SubmissionBinaryLower.B6401KerD2

-- Source unit FourthLinearEquivalence47.lean
section UnitOfFourthLinearEquivalence47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

theorem linear_equiv47 (hq:q=1∨q=2) (sz:100000000≤ S.card) (hard:f.Hard) (wide:f.Wider)
    (lin:f.Linear) : ∃ U:Finset K,∃sub:U⊆S,S.card≤ U.card+30000000 ∧ ∃j:(f.restrict sub).LinearJet,∃p:j.Pencil,
      ∃v:p.Reduced,∀w:(f.restrict sub).Rich, Nonempty (v.Equiv w) := by
  obtain ⟨U,sub,s,loss,⟨j⟩⟩ := f.linearJet hq sz lin
  obtain ⟨p⟩ := j.pencil (hard.restrict sub) (by omega)
  obtain ⟨u⟩ := p.flatFamily (hard.restrict sub) hq s
  obtain ⟨v⟩ := p.reduced
  exact ⟨U,sub,loss,j,p,v,fun w => v.equiv w (wide.restrict sub) hq u⟩

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearEquivalence47

-- Source unit FourthDeck47.lean
section UnitOfFourthDeck47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000

structure Deck (L : Type*) where
  keys : Finset (List L)
  wt : List L → ℕ
  pos : ∀e∈keys,e≠[]
  unit : ∀e∈keys,9000≤ wt e

variable {L:Type*} [Field L] [CharP L 2]

noncomputable def Deck.cost (d : Deck L) : ℕ := ∑k∈d.keys,(d.wt k)^2

noncomputable def Deck.reward (d : Deck L) (P : L[X]) : ℕ :=
  ∑k∈d.keys,if keyMatches k P then d.wt k else 0

noncomputable def Deck.count (d : Deck L) (P : L[X]) : ℕ :=
  ∑k∈d.keys,if keyMatches k P then 1 else 0

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthDeck47

-- Source unit FourthRawDeck47.lean
section UnitOfFourthRawDeck47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

variable {L:Type*} [Field L] [CharP L 2]

theorem raw_deck47 (E:List (Event L)) (distinct:E.Pairwise (fun x y=>x.1≠y.1))
    (pos:∀e∈E,0< e.2) (nonempty:∀e∈E,e.1≠[]) :
    ∃ d:Deck L, d.cost=9425^2*eventCost E ∧
      (∀P:L[X],d.reward P=9425*eventReward E P ∧ d.count P ≤ eventReward E P) ∧
      (∀k, k∈d.keys ↔ ∃ n,(k,n)∈E) ∧ (∀e∈E,d.wt e.1=9425*e.2) := by
  induction E with
  | nil =>
    refine ⟨⟨∅,fun _=>0,by simp,by simp⟩,?_⟩
    simp [Deck.cost,Deck.count,Deck.reward,eventReward,eventCost]
  | cons e E ih =>
    obtain ⟨diff, rest⟩ := List.pairwise_cons.mp distinct
    obtain ⟨d,c,r,key,wt⟩ := ih rest (fun j hj => pos j (List.mem_cons_of_mem _ hj))
      (fun j hj => nonempty j (List.mem_cons_of_mem _ hj))
    have no : e.1 ∉ d.keys := by
      intro h
      obtain ⟨n,hn⟩ := (key e.1).mp h
      exact diff _ hn rfl
    let w (k:List L) := if k=e.1 then 9425*e.2 else d.wt k
    have old (k:List L) (hk:k∈d.keys) : w k=d.wt k := by
      exact if_neg (by rintro rfl; exact no hk)
    have new : w e.1 = 9425*e.2 := if_pos rfl
    have base := pos e (List.mem_cons_self ..)
    let d' : Deck L := {
      keys := insert e.1 d.keys
      wt := w
      pos := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact nonempty _ (List.mem_cons_self ..)
        · exact d.pos _ hk
      unit := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [new]
          omega
        · rw [old k hk]
          exact d.unit _ hk }
    refine ⟨d',?_,?_,?_,?_⟩
    · have h : (∑k∈d.keys,(w k)^2)=d.cost :=
        Finset.sum_congr rfl fun k hk => by rw [old k hk]
      change (∑k∈insert e.1 d.keys,(w k)^2)=_
      rw [Finset.sum_insert no,h,new,c]
      simp only [eventCost,List.map_cons,List.sum_cons]
      ring
    · intro P
      have h : (∑k∈d.keys,if keyMatches k P then w k else 0)=d.reward P :=
        Finset.sum_congr rfl fun k hk => by rw [old k hk]
      obtain ⟨rr,dc⟩ := r P
      have z : eventReward (e::E) P=(if keyMatches e.1 P then e.2 else 0)+eventReward E P := rfl
      constructor
      · change (∑k∈insert e.1 d.keys,if keyMatches k P then w k else 0)=_
        rw [Finset.sum_insert no,h,new,rr,z]
        split_ifs <;> ring
      · change (∑k∈insert e.1 d.keys,if keyMatches k P then 1 else 0)≤_
        rw [Finset.sum_insert no,z]
        unfold Deck.count at dc
        split_ifs <;> omega
    · intro k
      change k∈insert e.1 d.keys ↔ _
      rw [Finset.mem_insert,key]
      constructor
      · rintro (rfl | ⟨n,hn⟩)
        · exact ⟨e.2,List.mem_cons_self ..⟩
        · exact ⟨n,List.mem_cons_of_mem _ hn⟩
      · rintro ⟨n,hn⟩
        rcases List.mem_cons.mp hn with he | hn
        · exact Or.inl (congrArg Prod.fst he)
        · exact Or.inr ⟨n,hn⟩
    · intro j hj
      change w j.1=_
      rcases List.mem_cons.mp hj with rfl | hj
      · exact new
      · exact (old _ ((key j.1).mpr ⟨j.2,hj⟩)).trans (wt _ hj)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthRawDeck47

-- Source unit FourthOverlay47.lean
section UnitOfFourthOverlay47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

variable {L:Type*} [Field L] [CharP L 2]

namespace Deck

noncomputable def overlay (d e:Deck L) : Deck L where
  keys := d.keys ∪ e.keys
  wt := fun k => (if k∈d.keys then d.wt k else 0)+(if k∈e.keys then e.wt k else 0)
  pos := by
    intro k hk
    rcases Finset.mem_union.mp hk with h|h
    · exact d.pos _ h
    · exact e.pos _ h
  unit := by
    intro k hk
    rcases Finset.mem_union.mp hk with h|h
    · rw [if_pos h]
      exact (d.unit _ h).trans (Nat.le_add_right _ _)
    · rw [if_pos h]
      exact (e.unit _ h).trans (Nat.le_add_left _ _)

theorem sum_extend {J:Type*} {s t:Finset J} (h:s⊆t) (f:J→ℕ) :
    (∑k∈t,if k∈s then f k else 0)=∑k∈s,f k := by
  rw [← Finset.sum_filter]
  have u : t.filter (fun k=> k∈s)=s := by
    ext k
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun x=>h x)
  rw [u]

theorem overlay_cost (d e:Deck L) :
    (d.overlay e).cost=d.cost+e.cost+2*(∑ k∈e.keys, if k∈d.keys then d.wt k*e.wt k else 0) := by
  unfold cost
  let t := d.keys ∪ e.keys
  have a : d.keys⊆t := Finset.subset_union_left
  have b : e.keys⊆t := Finset.subset_union_right
  conv_rhs =>
    rw [←sum_extend a (fun k=>(d.wt k)^2), ←sum_extend b (fun k=>(e.wt k)^2),
      ←sum_extend b (fun k=>if k∈d.keys then d.wt k*e.wt k else 0),Finset.mul_sum,
      ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [overlay]
  split_ifs <;> ring

theorem overlay_reward (d e:Deck L) (P:L[X]) :
    (d.overlay e).reward P=d.reward P+e.reward P := by
  unfold reward
  let t := d.keys ∪ e.keys
  have a : d.keys⊆t := Finset.subset_union_left
  have b : e.keys⊆t := Finset.subset_union_right
  conv_rhs =>
    rw [←sum_extend a (fun k=>if keyMatches k P then d.wt k else 0),
      ←sum_extend b (fun k=>if keyMatches k P then e.wt k else 0),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [overlay]
  split_ifs <;> ring

theorem overlay_count (d e:Deck L) (P:L[X]) :
    (d.overlay e).count P≤ d.count P+e.count P := by
  unfold count
  let t := d.keys ∪ e.keys
  have a : d.keys⊆t := Finset.subset_union_left
  have b : e.keys⊆t := Finset.subset_union_right
  conv_rhs =>
    rw [←sum_extend a (fun k=>if keyMatches k P then 1 else 0),
      ←sum_extend b (fun k=>if keyMatches k P then 1 else 0),←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  rcases Finset.mem_union.mp hk with h|h
  · rw [if_pos h]
    exact Nat.le_add_right _ _
  · rw [if_pos h]
    exact Nat.le_add_left _ _

end Deck

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthOverlay47

-- Source unit FourthTip47.lean
section UnitOfFourthTip47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

variable {L:Type*} [Field L] [CharP L 2]

namespace Deck

noncomputable def tip (y:L) (a:ℕ) (U:Finset L) (b:ℕ) (ha:9000≤ a) (hb:9000≤ b) : Deck L where
  keys := insert [y] (U.image (fun z=>[y,z]))
  wt := fun k => if k=[y] then a else b
  pos := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simp
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hk
      simp
  unit := by
    intro k _
    split_ifs
    · exact ha
    · exact hb

variable (y:L) (a:ℕ) (U:Finset L) (b:ℕ) (ha:9000≤ a) (hb:9000≤ b)

theorem tip_cost : (tip y a U b ha hb).cost ≤ a^2+U.card*b^2 := by
  let V := U.image fun z=>[y,z]
  have no : [y]∉V := by simp [V]
  change (∑k∈insert [y] V,(if k=[y] then a else b)^2)≤_
  rw [Finset.sum_insert no,if_pos rfl]
  apply Nat.add_le_add_left
  have f : (∑k∈V,(if k=[y] then a else b)^2)=∑_k∈V,b^2 := by
    exact Finset.sum_congr rfl fun k hk=>by rw [if_neg (by rintro rfl;exact no hk)]
  rw [f,Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ Finset.card_image_le

theorem tip_earn (P:L[X]) :
    (tip y a U b ha hb).reward P =
      (if P.eval 0=y then a else 0)+(if P.eval 0=y ∧ P.coeff 1∈U then b else 0) ∧
    (tip y a U b ha hb).count P ≤ 2 := by
  have first : keyMatches [y] P ↔ P.eval 0=y := by
    simp [keyMatches,coeff_zero_eq_eval_zero]
  let V := U.image fun z=>[y,z]
  have no : [y]∉V := by simp [V]
  have second : V.filter (fun k=>keyMatches k P)=if P.eval 0=y ∧ P.coeff 1∈U then {[y,P.coeff 1]} else ∅ := by
    have H (z:L) : keyMatches [y,z] P ↔ P.eval 0=y ∧ P.coeff 1=z := by
      rw [matches_cons]
      simp only [keyMatches,List.length_singleton,Fin.forall_fin_one,Fin.val_zero,
        sectionTail_coeff,zero_add]
      simp [eq_comm]
    ext k
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hk,matchk⟩
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨eq,rfl⟩ := (H _).mp matchk
      rw [if_pos ⟨eq,hz⟩]
      exact Finset.mem_singleton_self _
    · split_ifs with h
      · intro hk
        obtain rfl := Finset.mem_singleton.mp hk
        exact ⟨Finset.mem_image_of_mem _ h.2,(H _).mpr ⟨h.1,rfl⟩⟩
      · simp
  constructor
  · change (∑k∈insert [y] V,if keyMatches k P then (if k=[y] then a else b) else 0)=_
    rw [Finset.sum_insert no,first,if_pos rfl,←Finset.sum_filter,second]
    split_ifs <;> simp
  · change (∑k∈insert [y] V,if keyMatches k P then 1 else 0)≤_
    rw [Finset.sum_insert no,←Finset.sum_filter,second]
    split_ifs <;> simp

end Deck

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthTip47

-- Source unit FourthRawSum47.lean
section UnitOfFourthRawSum47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

variable {L:Type*} [Field L] [CharP L 2]

namespace Deck

theorem raw_sum {E : List (Event L)} (d:Deck L)
    (distinct:E.Pairwise (fun x y=>x.1≠y.1)) (key:∀k,k∈d.keys ↔ ∃ n,(k,n)∈E)
    (wt:∀e∈E,d.wt e.1=9425*e.2) (F : List L → ℕ → ℕ) :
    (∑k∈d.keys,F k (d.wt k))=(E.map (fun e => F e.1 (9425*e.2))).sum := by
  have eq : d.keys=(E.map Prod.fst).toFinset := by
    ext k
    rw [key,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨n,h⟩
      exact ⟨(k,n),h,rfl⟩
    · rintro ⟨⟨j,n⟩,h,rfl⟩
      exact ⟨n,h⟩
  have nd : (E.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact distinct
  rw [eq,List.sum_toFinset _ nd,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  exact congrArg (F e.1) (wt _ he)

end Deck

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthRawSum47

-- Source unit FourthTipSpend47.lean
section UnitOfFourthTipSpend47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

variable {L:Type*} [Field L] [CharP L 2]

namespace Deck

theorem tip_spend [Infinite L] {r:L[X]} (E:ChartEvents r 0) (y:L) (m:ℕ)
    (first:∀e∈E.entries,e.1=[y]→e.2≤ m)
    (second:(E.entries.map (fun e => if e.1.length=2 ∧ e.1.head?=some y then e.2 else 0)).sum≤ m)
    (d:Deck L) (cost:d.cost=9425^2*eventCost E.entries)
    (key:∀k,k∈d.keys ↔ ∃ n,(k,n)∈E.entries)
    (wt:∀e∈E.entries,d.wt e.1=9425*e.2)
    (a:ℕ) (U:Finset L) (b:ℕ) (ha:9000≤ a) (hb:9000≤ b) :
    (d.overlay (tip y a U b ha hb)).cost≤9425^2*eventCost E.entries+
      (a^2+U.card*b^2+2*(9425*m*a+(if U=∅ then 0 else 9425*m*b))) := by
  let V := U.image fun z=>[y,z]
  have no : [y]∉V := by simp [V]
  let F (k:List L) := if k∈d.keys then d.wt k*(if k=[y] then a else b) else 0
  have F1 : F [y]≤9425*m*a := by
    simp only [F,if_pos rfl]
    split_ifs with h
    · obtain ⟨n,hn⟩ := (key _).mp h
      rw [wt ([y],n) hn]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (first _ hn rfl))
    · exact Nat.zero_le _
  have F2 : (∑k∈V,F k)≤(if U=∅ then 0 else 9425*m*b) := by
    split_ifs with hu
    · simp [V,hu]
    let G (k:List L) (j:ℕ) := if k.length=2 ∧ k.head?=some y then j*b else 0
    have lk : (∑k∈V,F k) = ∑k∈V.filter (·∈d.keys),G k (d.wt k) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hk
      simp [F,G]
    rw [lk]
    have sub : V.filter (·∈d.keys) ⊆ d.keys := fun _ h => (Finset.mem_filter.mp h).2
    refine le_trans (Finset.sum_le_sum_of_subset sub) ?_
    rw [raw_sum d E.distinct key wt G]
    have eq (es:List (Event L)) : (es.map (fun e => G e.1 (9425*e.2))).sum=
        9425*(es.map (fun e => if e.1.length=2 ∧ e.1.head?=some y then e.2 else 0)).sum*b := by
      induction es with
      | nil => simp
      | cons e l ih =>
        rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
        unfold G
        split_ifs <;> ring
    rw [eq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ second)
  rw [overlay_cost,cost]
  have h := tip_cost y a U b ha hb
  rw [add_assoc]
  apply Nat.add_le_add_left
  apply Nat.add_le_add h
  apply Nat.mul_le_mul_left
  change (∑k∈insert [y] V,F k)≤_
  rw [Finset.sum_insert no]
  exact Nat.add_le_add F1 F2

end Deck

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthTipSpend47

-- Source unit FourthLowBoost47.lean
section UnitOfFourthLowBoost47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500

variable {L:Type*} [Field L] [CharP L 2]

theorem low_boost47 [Infinite L] {r:L[X]} (E:ChartEvents r 0) (y:L) (k m:ℕ)
    (low:k≤1) (shape:m=2*k-1 ∨ m=2*k)
    (first:∀e∈E.entries,e.1=[y]→e.2≤ m)
    (second:(E.entries.map (fun e => if e.1.length=2 ∧ e.1.head?=some y then e.2 else 0)).sum≤ m)
    (U:Finset L) (size:U.card≤ m+1) :
    ∃ d:Deck L,d.cost ≤ 9425^2*eventCost E.entries+(if k=0 then 42256^2/2 else 42256^2+4*42256*9425-42256^2/4) ∧
    ∀ P:L[X], (m≠1 → P.eval 0=y→P.coeff 1∈U) →
      9425*eventReward E.entries P+(if P.eval 0=y then 42256 else 0)≤ d.reward P ∧ d.count P ≤ eventReward E.entries P+2 := by
  obtain ⟨d,c,rwds,keys,wts⟩:=raw_deck47 E.entries E.distinct E.positive E.nonemptyKey
  let a := if m=0 then 21128 else if m=1 then 42256 else 31692
  let b := if m=0 then 21128 else 10564
  let V := if m=1 then ∅ else U
  have ha : 9000≤ a := by unfold a;split_ifs <;> decide
  have hb : 9000≤ b := by unfold b;split_ifs <;> decide
  refine ⟨d.overlay (Deck.tip y a V b ha hb),?_,?_⟩
  · refine (Deck.tip_spend E y m first second d c keys wts a V b ha hb).trans ?_
    apply Nat.add_le_add_left
    have choices : (k=0 ∧ m=0) ∨ (k=1 ∧ m=1) ∨ (k=1 ∧ m=2) := by omega
    rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [V,a,b] <;> (try split_ifs) <;> omega
  · intro P sl
    have z := Deck.tip_earn y a V b ha hb P
    obtain ⟨earn,count⟩ := rwds P
    refine ⟨?_,(Deck.overlay_count _ _ _).trans (Nat.add_le_add count z.2)⟩
    rw [Deck.overlay_reward,earn,z.1]
    apply Nat.add_le_add_left
    by_cases h : P.eval 0=y
    · by_cases j : m=1
      · simp [a,j,h]
      · have mem : P.coeff 1 ∈ V := by simpa [V,j] using sl j h
        simp only [h,mem,true_and,if_true]
        unfold a b
        split_ifs <;> omega
    · simp [h]

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthLowBoost47

-- Source unit FourthLowRaw47.lean
section UnitOfFourthLowRaw47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L : Type*} [Field L] [CharP L 2] [Infinite L]
private theorem sum_map_flatMap {A B : Type*} (L : List A) (f : A→List B) (g : B→ℕ) :
    ((L.flatMap f).map g).sum=(L.map (fun a => ((f a).map g).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

private noncomputable def pair47 (y:L) (e:Event L) : ℕ :=
  if e.1.length=2 ∧ e.1.head?=some y then e.2 else 0

private theorem sec47 {B:ℕ} (y:L) (m:ℕ) (T : List (JetTree L[X] B))
    (ok : ∀ t∈T,t.admissible (evalRingHom 0 : L[X]→+*L))
    (unique : T.Pairwise (fun t u => t.center.eval 0≠u.center.eval 0))
    (bounded : ∀t∈T, t.center.eval 0=y → t.mass≤ m) :
    ((T.flatMap JetTree.entries).map (pair47 y)).sum≤ m := by
  classical
  have none (t:JetTree L[X] B) (h : t.center.eval 0≠y) :
      (t.entries.map (pair47 y)).sum=0 := by
    have z : t.entries.map (pair47 y)=t.entries.map (fun _=>0) := by
      apply List.map_congr_left
      intro e he
      obtain ⟨r,er⟩ := t.entries_head _ he
      simp [pair47,er,h]
    simp [z]
  rw [sum_map_flatMap]
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [List.pairwise_cons] at unique
    rw [List.map_cons,List.sum_cons]
    by_cases h : t.center.eval 0=y
    · have z : T.map (fun a => (a.entries.map (pair47 y)).sum) = T.map (fun _ => 0) := by
        apply List.map_congr_left
        intro a ha
        exact none a (fun aa => unique.1 a ha (h.trans aa.symm))
      have u : t.entries.map (pair47 y) =
          t.entries.map (fun e => if e.1.length=2 then e.2 else 0) := by
        apply List.map_congr_left
        intro e he
        obtain ⟨r,er⟩ := t.entries_head _ he
        simp [pair47,er,h]
      rw [z,u]
      simpa using (t.second_key_mass (ok t (by simp))).trans (bounded t (by simp) h)
    · rw [none t h,zero_add]
      exact ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) unique.2
        (fun a ha => bounded a (List.mem_cons_of_mem _ ha))

private theorem joinShift47 (x y:L) (p:BiPoly L) :
    shiftBi 0 y (shiftBi x 0 p)=shiftBi x y p := by
  have e : compRingHom (C (0:L)+X)=RingHom.id (L[X]) := by
    apply RingHom.ext
    intro q
    change q.comp (C (0:L)+X)=q
    simp
  unfold shiftBi
  rw [e,Polynomial.map_id]
  simp

private theorem low_rec47 (B : ℕ) (p q : BiPoly L) (d e : ℕ)
    (dp : 0< d) (ep : 0< e) (pd : p.natDegree≤ d) (qd : q.natDegree≤ e)
    (pn : p≠0) (qn : q≠0) (prim : residue p≠0 ∨ residue q≠0) :
    ∀ (y:L) (m:ℕ), (¬OrdinaryOrder (shiftBi 0 y p) (m+1) ∨ ¬OrdinaryOrder (shiftBi 0 y q) (m+1)) →
    ∃ R : LocalReceipt B p q d e, (∀e∈R.events,e.1=[y]→e.2≤ m) ∧
      (R.events.map (pair47 y)).sum≤ m := by
  obtain ⟨cap,hcap,Er,spend⟩ := extract_local_budget_roots B p q d e dp ep pd qd pn qn prim
  let E := Er.core
  let events := E.trees.flatMap JetTree.entries
  intro y m higher
  have bound : ∀ t∈E.trees, t.center.eval 0=y → t.mass≤ m := by
    intro t ht ey
    obtain ⟨y',cy,op,oq,_⟩ := Er.exactRoots t ht
    rw [cy,eval_C] at ey
    subst y'
    by_contra! h
    exact higher.elim (fun a => a (ordinaryOrder_mono _ h op)) (fun b => b (ordinaryOrder_mono _ h oq))
  refine ⟨⟨events,forest_entries_distinct E.trees E.admissible E.distinct,?_,?_,?_,?_,?_⟩,?_,?_⟩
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

  · intro e he first
    obtain ⟨t,ht,et⟩ := List.mem_flatMap.mp he
    have eq := t.entries_singleton_weight e et (by rw [first]; rfl)
    rw [eq] at first ⊢
    exact bound t ht (by simpa using first)
  · exact sec47 y m E.trees E.admissible E.distinct bound

private theorem resultant_swappedLow47 (f h : BiPoly L) : resultant h f 4 5=resultant f h 5 4 := by
  simpa only [show (-1 : L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
    (resultant_comm h f 4 5)

private theorem nonzero_of_resultantLow47 (f h : BiPoly L) (hz : resultant f h 5 4≠0) :
    f≠0 ∧ h≠0 := by
  constructor
  · intro e
    apply hz
    rw [e,resultant_zero_left]
    simp
  · intro e
    apply hz
    rw [e,resultant_zero_right]
    simp

theorem rootMultiplicity_taylorLow47 (p : L[X]) (x : L) (pn : p≠0) :
    rootMultiplicity 0 (taylor x p)=rootMultiplicity x p := by
  have tn : taylor x p≠0 := fun z => pn ((taylorEquiv x).injective (by simpa using z))
  have e (m : ℕ) : m≤ rootMultiplicity 0 (taylor x p) ↔ m≤ rootMultiplicity x p := by
    rw [le_rootMultiplicity_iff tn,le_rootMultiplicity_iff pn,C_0,sub_zero]
    exact taylor_power_dvd _ _ _
  exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)

theorem low_chart47 (B : ℕ) (f h : BiPoly L) (x : L)
    (fc : f.natDegree≤5) (hc : h.natDegree=4)
    (prim : residue (shiftBi x 0 f) ≠ 0 ∨ residue (shiftBi x 0 h) ≠ 0) (rn : resultant f h 5 4≠0)
    (y:L) (m:ℕ)
    (hm:¬OrdinaryOrder (shiftBi x y f) (m+1) ∨ ¬OrdinaryOrder (shiftBi x y h) (m+1)) :
    ∃ E : ChartEvents (taylor x (resultant f h 5 4)) 0,
    (∀e∈E.entries,e.1=[y]→e.2≤ m) ∧
    (E.entries.map (fun e => if e.1.length=2 ∧ e.1.head?=some y then e.2 else 0)).sum≤ m ∧ ∀ P : L[X],
      h.eval P≠0 → f.eval P=h.eval P*P.derivative → rootMultiplicity x (h.eval P)≤ B →
      eventReward E.entries (taylor x P)=rootMultiplicity x (h.eval P) := by
  let fₓ := shiftBi x 0 f
  let hₓ := shiftBi x 0 h
  have hd : hₓ.natDegree=4 := (shift_degree h x 0).trans hc
  have fd : fₓ.natDegree≤5 := (shift_degree f x 0).le.trans fc
  have en : resultant hₓ fₓ 4 5=taylor x (resultant f h 5 4) := by
    rw [shift_resultant_exact_left h f x 0 4 5 hc fc,resultant_swappedLow47]
    simp [taylor_apply,add_comm]
  have nz : resultant fₓ hₓ 5 4≠0 := by
    rw [←resultant_swappedLow47,en]
    exact fun z => rn ((taylorEquiv x).injective (by simpa using z))
  obtain ⟨fne,hne⟩ := nonzero_of_resultantLow47 _ _ nz
  have hh : h≠0 := (nonzero_of_resultantLow47 _ _ rn).2
  obtain ⟨E,one,two⟩ := low_rec47 B hₓ fₓ 4 5 (by decide) (by decide) hd.le fd hne fne
    prim.symm y m (by unfold hₓ fₓ; rw [joinShift47,joinShift47]; exact hm.symm)
  refine ⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,one,two,?_⟩
  · simpa only [zero_add,←en] using E.spend
  · intro P hn graph bound
    have he : hₓ.eval (taylor x P)=taylor x (h.eval P) := by
      simpa only [C_0,sub_zero] using shifted_eval P h x 0
    have fe : fₓ.eval (taylor x P)=taylor x (f.eval P) := by
      simpa only [C_0,sub_zero] using shifted_eval P f x 0
    have hn' : hₓ.eval (taylor x P)≠0 := by
      rw [he]
      exact fun z => hn ((taylorEquiv x).injective (by simpa using z))
    have eq : fₓ.eval (taylor x P)=hₓ.eval (taylor x P)*(taylor x P).derivative := by
      rw [he,fe,graph,taylor_mul,taylor_derivative]
    have er : commonEvalOrder hₓ fₓ (taylor x P)=rootMultiplicity x (h.eval P) := by
      rw [graph_reward hₓ fₓ _ _ hn' eq,he]
      exact rootMultiplicity_taylorLow47 _ _ hn
    exact (E.earn _ hn' (by rw [er]; exact bound)).trans er

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthLowRaw47

-- Source unit FourthLowTangent47.lean
section UnitOfFourthLowTangent47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L : Type*} [Field L] [CharP L 2] [Infinite L]
theorem low_slopes47 (f h : BiPoly L) (x y : L)
    (k m:ℕ) (low : k≤1) (shape : m=2*k-1 ∨ m=2*k)
    (fo : OrdinaryOrder (shiftBi x y f) m) (ho : OrdinaryOrder (shiftBi x y h) m)
    (exactm : ¬OrdinaryOrder (shiftBi x y f) (m+1) ∨ ¬OrdinaryOrder (shiftBi x y h) (m+1))
    (hodd : ∀j:ℕ,j%2=1→ (shiftBi x y h).coeff j=0)
    (fodd : ∀a b:ℕ,a%2=1→b%2=1→((shiftBi x y f).coeff b).coeff a=0) :
    ∃ U:Finset L, U.card≤ m+1 ∧ ∀ P : L[X], f.eval P=h.eval P*P.derivative →
      m≠1 → (taylor x P).eval 0=y → (taylor x P).coeff 1∈U := by
  classical
  by_cases one : m=1
  · exact ⟨∅,by simp,fun _ _ h => (h one).elim⟩
  have even : m%2=0 := by omega
  obtain ⟨v,dv⟩ := blow_divisible _ _ fo
  obtain ⟨w,dw⟩ := blow_divisible _ _ ho
  have ve := residual_even _ _ _ (fun j odd le => fodd _ j (by omega) odd) dv
  have we := residual_even _ _ _ (fun j odd _ => by rw [hodd j odd,coeff_zero]) dw
  have prim : residue v≠0 ∨ residue w≠0 := exactm.imp
    (fun p => reduced_nonzero_of_exact _ _ _ fo p dv)
    (fun p => reduced_nonzero_of_exact _ _ _ ho p dw)
  obtain ⟨G,gn,gd,hit⟩ := fitting_tangent_polynomial m f h v w x y dv dw ve we prim
  refine ⟨G.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans gd),?_⟩
  intro P graph _ atzero
  apply Multiset.mem_toFinset.mpr
  rw [mem_roots gn]
  apply hit P _ graph
  simpa [taylor_apply] using atzero

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthLowTangent47

-- Source unit FourthLowDeck47.lean
section UnitOfFourthLowDeck47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X

variable {L : Type*} [Field L] [CharP L 2] [Infinite L]
theorem finite_low_deck47 (B : ℕ) (f h : BiPoly L) (x y : L)
    (fc : f.natDegree≤5) (hc : h.natDegree=4)
    (prim : residue (shiftBi x 0 f) ≠ 0 ∨ residue (shiftBi x 0 h) ≠ 0) (rn : resultant f h 5 4≠0)
    (k m:ℕ) (low : k≤1) (shape : m=2*k-1 ∨ m=2*k)
    (fo : OrdinaryOrder (shiftBi x y f) m) (ho : OrdinaryOrder (shiftBi x y h) m)
    (exactm : ¬OrdinaryOrder (shiftBi x y f) (m+1) ∨ ¬OrdinaryOrder (shiftBi x y h) (m+1))
    (hodd : ∀j:ℕ,j%2=1→ (shiftBi x y h).coeff j=0)
    (fodd : ∀a b:ℕ,a%2=1→b%2=1→((shiftBi x y f).coeff b).coeff a=0) :
    ∃ d:Deck L, d.cost ≤ 9425^2*(rootMultiplicity x (resultant f h 5 4)) +
      (if k=0 then 42256^2/2 else 42256^2 + 4*42256*9425 - 42256^2/4) ∧
    ∀ P : L[X], h.eval P≠0 → f.eval P=h.eval P*P.derivative →
      rootMultiplicity x (h.eval P)≤ B →
      9425*rootMultiplicity x (h.eval P)+(if P.eval x=y then 42256 else 0)≤ d.reward (taylor x P) ∧
        d.count (taylor x P)≤ rootMultiplicity x (h.eval P)+2 := by
  obtain ⟨E,one,two,earn⟩ := low_chart47 B f h x fc hc prim rn y m exactm
  obtain ⟨U,sz,slope⟩ := low_slopes47 f h x y k m low shape fo ho exactm hodd fodd
  obtain ⟨d,cost,reward⟩ := low_boost47 E y k m low shape one two U sz
  refine ⟨d,?_,?_⟩
  · have tn : taylor x (resultant f h 5 4)≠0 :=
      fun z => rn ((taylorEquiv x).injective (by simpa using z))
    have cap : eventCost E.entries ≤ rootMultiplicity x (resultant f h 5 4) := by
      rw [←rootMultiplicity_taylorLow47 _ _ rn,le_rootMultiplicity_iff tn,C_0,sub_zero]
      simpa only [zero_add] using E.spend
    exact cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _)
  · intro P pn eq b
    have r := reward _ (slope P eq)
    rw [earn P pn eq b,show (taylor x P).eval 0=P.eval x by simp [taylor_apply]] at r
    exact r

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthLowDeck47

-- Source unit FourthChartNative47.lean
section UnitOfFourthChartNative47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

namespace N47
noncomputable abbrev ι : K →+* L := algebraMap K L
noncomputable abbrev x (i:I) := ι (BinaryIRSProfile.domain i)
noncomputable abbrev y (D:KerD45Data) (i:I) := ι (D.y i)
noncomputable abbrev a (D:KerD45Data) (i:I) := ι ((D.gj 2).eval (BinaryIRSProfile.domain i))
noncomputable abbrev f (D:KerD45Data) : BiPoly L := D.f0.map (mapRingHom ι)
noncomputable abbrev h (D:KerD45Data) : BiPoly L := D.f1.map (mapRingHom ι)
abbrev H (D:KerD45Data) := D.W_F-1048574
abbrev R (D:KerD45Data) := 4*D.W_F+5*H D-20*1048575

noncomputable abbrev sf (D:KerD45Data) (i:I) := shiftBi (x i) (y D i) (f D)
noncomputable abbrev sh (D:KerD45Data) (i:I) := shiftBi (x i) (y D i) (h D)
end N47
open N47

structure ChartNative47 (D:KerD45Data) : Prop where
  fc : (f D).natDegree≤5
  hc : (h D).natDegree=4
  rn : resultant (f D) (h D) 5 4≠0
  rd : (resultant (f D) (h D) 5 4).natDegree≤ R D
  fw : WeightedCap 1048575 D.W_F (f D)
  hw : WeightedCap 1048575 (H D) (h D)
  inf : residue (infinityChart 1048575 D.W_F (f D))≠0 ∨ residue (infinityChart 1048575 (H D) (h D))≠0
  prim : ∀z:L, residue (shiftBi z 0 (f D))≠0 ∨ residue (shiftBi z 0 (h D))≠0
  low : ∀i:I, D.k i≤1 → ∃m:ℕ, (m=2*D.k i-1 ∨ m=2*D.k i) ∧
    OrdinaryOrder (sf D i) m ∧ OrdinaryOrder (sh D i) m ∧
    (¬OrdinaryOrder (sf D i) (m+1) ∨ ¬OrdinaryOrder (sh D i) (m+1))
  hodd : ∀(i:I) (j:ℕ), j%2=1 → (sh D i).coeff j=0
  fodd : ∀(i:I) (a b:ℕ), a%2=1 → b%2=1 → ((sf D i).coeff b).coeff a=0
  two : ∀i:I, D.k i=2 → residue (sh D i)=monomial 4 (a D i) ∧
    OrdinaryOrder (sf D i) 3 ∧ OrdinaryOrder (sh D i) 3 ∧
    OrdinaryOrder (corrected (sf D i) (sh D i)) 5 ∧
    (¬OrdinaryOrder (sf D i) 5 ∨ ¬OrdinaryOrder (sh D i) 5)
  fr : ∀i:I, residue (sh D i)=0 → residue (sf D i)≠0
  fe : ∀(i:I) (j:ℕ), (sf D i).coeff (2*j+1)=((sh D i).coeff (2*j)).derivative
  ec : ∀(i:I) (j:ℕ), ((sf D i).coeff (2*j)).derivative=0
  three : ∀i:I, D.k i=3 → OrdinaryOrder (sh D i) 5 ∧ ¬OrdinaryOrder (sh D i) 6 ∧
    OrdinaryOrder (corrected (sf D i) (sh D i)) 7
  force : ∀i:I, D.k i=3 → ∀P:L[X], (f D).eval P=(h D).eval P*P.derivative →
    P.eval (x i)=y D i

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthChartNative47

-- Source unit FourthTickets47.lean
section UnitOfFourthTickets47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X




open B6407NativeLabelAssembly BCHKSSubstitutionVanish
open B6407HybridP64 (arklibBoundPowQ)
namespace Pay47

private theorem cost {q:ℕ} (hq : q=1 ∨ q=2) :
    max (q:ℚ) (arklibBoundPowQ q 1 q) ≤ ((6200000*q:ℕ):ℚ) := by
  rcases hq with rfl|rfl <;>
    norm_num [max_le_iff, arklibBoundPowQ, B6401Params.N,B6401Params.wY,B6407HybridP64.A]

private theorem ordinary47 {u₀ u₁ : I→K} {q : ℕ} {S : Finset K}
    {P : K→K[X]} {Az : K→Finset I} (hq : q=1 ∨ q=2)
    (R D E : K[X]) (rn : R ≠ 0)
    (fits : ∀z∈S, R*P z=D+C (z^q)*E) : SliceTicket u₀ u₁ q S P Az (6200000*q) := by
  let T : K[X][X] := D.map C + C (X^q)* E.map C
  let Q : K[X][X][X] := C (R.map C)*X-C T
  have one : Q.coeff 1 = R.map C := by simp [Q,coeff_sub,coeff_C]
  have zero : Q.coeff 0 = -T := by simp [Q,coeff_sub]
  refine .ordinary Q 1 q ?_ ?_ ?_ ?_ (cost hq)
  · intro l
    rw [l,coeff_zero] at one
    exact rn ((Polynomial.map_eq_zero_iff (RingHom.injective _) ).mp one.symm)
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_mul_le.trans (by simp))
    · simp
  · intro j x
    rcases Nat.eq_zero_or_pos j with rfl|jp
    · rw [zero, coeff_neg, natDegree_neg]
      dsimp only [T]
      rw [coeff_add, coeff_C_mul, coeff_map, coeff_map]
      apply (natDegree_add_le _ _).trans
      apply max_le
      · simp
      · exact natDegree_mul_le.trans (by simp)
    · by_cases eq : j=1
      · rw [eq, one,coeff_map]
        simp
      · have d : Q.natDegree≤1 := (natDegree_sub_le _ _).trans
          (max_le (natDegree_mul_le.trans (by simp)) (by simp))
        rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j)]
        simp
  · intro z hz
    have comp : ((Polynomial.evalRingHom z).comp (C : K →+* K[X])) = RingHom.id K := by
      ext k
      simp
    simp [triEval,specializeZ,Q,T,Polynomial.map_map,comp,fits z hz]


theorem pool_curve47 {α:Type} [DecidableEq α] {u₀ u₁ : I→K} {q : ℕ} {S V : Finset K}
    {P : K→K[X]} {Az : K→Finset I} (hq : q=1 ∨ q=2)
    (sub:V⊆S) (loss:S.card≤ V.card+1900000000000000000)
    (index:K→α) (size:(V.image index).card≤90000010000)
    (hit:∀y∈V,∃R D E:K[X],R≠0 ∧ ∀z∈V,index z=index y→R*P z=D+C (z^q)*E) :
    FamilyPayment u₀ u₁ q S P Az (2490000000000000000*q) := by
  classical
  let J := V.image index
  let e := (Fintype.equivFin (↥J)).symm
  let part := fun i => V.filter (fun z => index z = (e i).val)
  refine ⟨S\V,_,part,fun _=>6200000*q,?_,?_,?_,?_⟩
  · intro i
    exact (Finset.filter_subset _ _).trans sub
  · intro z hz
    by_cases v : z∈V
    · let j : J := ⟨index z,Finset.mem_image_of_mem index v⟩
      have eq : e (e.symm j)=j := e.apply_symm_apply _
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e.symm j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨v,?_⟩⟩)
      rw [eq]
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,v⟩)
  · intro i
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp (e i).property
    obtain ⟨R,D,E,rn,fit⟩ := hit y hy
    apply ordinary47 hq R D E rn
    intro z hz
    obtain ⟨vz,ez⟩ := Finset.mem_filter.mp hz
    exact fit z vz (ez.trans eq.symm)
  · have j := Finset.card_sdiff_add_card_eq_card sub
    have sz : Fintype.card (↥J)≤90000010000 := by simpa using size
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    rcases hq with rfl|rfl <;> omega

end Pay47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTickets47

-- Source unit FourthChartGuard47.lean
section UnitOfFourthChartGuard47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

open B6401KerD2 B6401QuotInterp B6402HardFactor B6407GradedShear B6407NativeLabelAssembly
open B6401Params (wY)
namespace N47
variable {u₀ u₁:I→K} {q:ℕ} (g:Model u₀ u₁ q)
local notation "Q" => K[X][X]
local notation "CP" => ContactPoly (Polynomial K)

private theorem sep47 (p:Q) (ip:Irreducible p) : ∃ k j, ¬p ∣ (g.F.coeff k).coeff j := by
  by_contra! h
  have div : C (C p) ∣ g.F := (C_dvd_iff_dvd_coeff _ _).mpr
    (fun k => (C_dvd_iff_dvd_coeff _ _).mpr (h k))
  obtain ⟨r,rr⟩ := div
  have ur := (g.irreducible.isUnit_or_isUnit rr).resolve_left
    (fun u => ip.not_isUnit (isUnit_C.mp (isUnit_C.mp u)))
  have ht := g.slope
  rw [rr] at ht
  have l := natDegree_mul_le (p := (C (C p) : CP)) (q:=r)
  rw [ht, natDegree_C,natDegree_eq_zero_of_isUnit ur] at l
  exact (by omega)

theorem boundCoeffs47 (cap:g.WF≤5607000) (k j : ℕ) :
    ((g.F.coeff k).coeff j).natDegree ≤ 5607000 ∧ seedDegree ((g.F.coeff k).coeff j)≤1811 := by
  let r := (g.F.coeff k).coeff j
  constructor
  · by_cases eq : r=0
    · change r.natDegree≤_
      simp [eq]
    have t := (wdeg_le_iff _ _ _).mp g.fw.le k j r.natDegree
      (by change r.coeff r.natDegree≠0; rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr eq)
    exact le_trans (Nat.le.intro (by simp [Nat.add_assoc] : r.natDegree+(j*wY+k*(wY-1))=r.natDegree+j*wY+k*(wY-1))) (t.trans cap)
  · apply (seedDegree_le _ _).mpr
    intro i
    by_cases hz : r.coeff i=0
    · change (r.coeff i).natDegree≤_
      simp [hz]
    exact (Nat.le_add_right _ _).trans ((wYZ_le_iff _ _ _).mp g.qz k j i hz)

private theorem seedW47 (p:Q) : wdegBi 0 p≤ seedDegree p := by
  apply (wdegBi_le_iff _ _ _).mpr
  intro j i nz
  rw [mul_zero,add_zero]
  exact (le_natDegree_of_ne_zero nz).trans ((seedDegree_le p _).mp le_rfl _)

noncomputable def spec47 (z:K) : K[X] →+* L := ι.comp (evalRingHom z)
noncomputable def bad47 (z:K) (v:L) : Prop :=
  ∀ k j:ℕ, (((g.F.coeff k).coeff j).map (spec47 z)).eval v=0

private def Guard (p:Q) : Prop := ∃b:K[X], b≠0 ∧
  b.natDegree ≤ 5607000*seedDegree p+p.natDegree*1811 ∧
  ∀ (z:K) (v:L), (p.map (spec47 z))≠0 → (p.map (spec47 z)).eval v=0 → bad47 g z v → b.eval z=0

private theorem avoidConst47 (p:Q) (dp:p.natDegree=0) : Guard g p := by
  refine ⟨1,one_ne_zero,by simp,?_⟩
  intro z v nz ev _
  have de := natDegree_map_le (p:=p) (f:=spec47 z)
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (de.trans dp.le))
  rw [he,eval_C] at ev
  exact (nz (he.trans (by rw [ev,C_0]))).elim

private theorem avoidPrime47 (cap:g.WF≤5607000) (p:Q) (ip:Irreducible p) : Guard g p := by
  by_cases dz : p.natDegree=0
  · exact avoidConst47 g p dz
  obtain ⟨k,j,nd⟩ := sep47 g p ip
  let r := (g.F.coeff k).coeff j
  have rn := P64C6Res.resultant_ne_zero_of_irreducible p r ip (by omega) nd
  refine ⟨_,rn,?_,?_⟩
  · obtain ⟨rd,s⟩ := boundCoeffs47 g cap k j
    have d := natDegree_resultant_le_wdegBi 0 _ 1811 p.natDegree r.natDegree p r
      (seedW47 p) ((seedW47 r).trans s) le_rfl le_rfl
    rw [mul_zero,Nat.sub_zero] at d
    exact d.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ rd) _)
  · intro z v _ ev all
    have h := P64Resultant.fixed_resultant_eq_zero_of_common_root
      (natDegree_map_le (p:=p) (f:=spec47 z)) (natDegree_map_le (p:=r) (f:=spec47 z))
      (by omega) ev (all k j)
    rw [resultant_map_map] at h
    exact ι.injective (h.trans (map_zero ι).symm)

private theorem avoid47 (cap:g.WF≤5607000) (p:Q) : Guard g p := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact avoidConst47 g 0 natDegree_zero
  | unit u hu => exact avoidConst47 g u (natDegree_eq_zero_of_isUnit hu)
  | mul u i un ip ih =>
    obtain ⟨b,bn,bd,bz⟩ := avoidPrime47 g cap i ip
    obtain ⟨a,an,ad,az⟩ := ih
    refine ⟨b*a,mul_ne_zero bn an,?_,?_⟩
    · rw [natDegree_mul bn an,natDegree_mul ip.ne_zero un,seedDegree_mul ip.ne_zero un]
      omega
    · intro z v nz ev all
      rw [Polynomial.map_mul,mul_ne_zero_iff] at nz
      rw [Polynomial.map_mul,eval_mul,mul_eq_zero] at ev
      rw [eval_mul]
      exact ev.elim (fun e => mul_eq_zero_of_left (bz z v nz.1 e all) _)
        (fun e => mul_eq_zero_of_right _ (az z v nz.2 e all))

def Clean (z:K) : Prop :=
  (∀v:L, ¬bad47 g z v) ∧ wdeg wY (evalZContact g.F z)=g.WF

theorem clean47 (l:5242874≤ g.WF) (cap:g.WF≤5607000) :
    ∃A:Finset K,A.card≤21000000000 ∧ ∀z:K,z∉A→Clean g z := by
  classical
  have hw := (wdeg_le_iff _ _ _).mp g.fw.le
  have top : ∃k j i:ℕ, ((g.F.coeff k).coeff j).coeff i≠0 ∧ i+j*wY+k*(wY-1)=g.WF := by
    by_contra! no
    have d : wdeg wY g.F ≤ g.WF-1 := by
      apply (wdeg_le_iff _ _ _).mpr
      intro k j i n
      have := hw k j i n
      have := no k j i n
      omega
    rw [g.fw] at d
    omega
  obtain ⟨k,j,i,n,e⟩ := top
  let p := (g.F.coeff k).coeff j
  obtain ⟨b,bn,bd,bz⟩ := avoid47 g cap p
  have bn' : b*p.coeff i≠0 := mul_ne_zero bn n
  refine ⟨(b*p.coeff i).roots.toFinset,?_,?_⟩
  · have c := ((wYZ_le_iff _ _ _).mp g.qz k j i n)
    have h := boundCoeffs47 g cap k j
    apply (Multiset.toFinset_card_le _).trans
    apply (card_roots' _).trans
    rw [natDegree_mul bn n]
    unfold p at *
    omega
  intro z nz
  have none : (b*p.coeff i).eval z ≠ 0 :=
    fun h => nz (Multiset.mem_toFinset.mpr ((mem_roots bn').mpr h))
  rw [eval_mul,mul_ne_zero_iff] at none
  constructor
  · intro v bad
    apply none.1 (bz z v _ (bad k j) bad)
    intro zp
    have le : (p.map (spec47 z)).coeff i=(0:L[X]).coeff i := congrArg (fun t:L[X] => t.coeff i) zp
    rw [coeff_map,coeff_zero] at le
    exact none.2 (ι.injective (le.trans (map_zero ι).symm))
  · apply le_antisymm
    · apply (wdeg_le_iff _ _ _).mpr
      intro c a d nd
      apply hw c a d
      intro eq
      apply nd
      simp [evalZContact,coeff_map,eq]
    · have h : ((evalZContact g.F z).coeff k |>.coeff j).coeff i≠0 := by
        simpa only [evalZContact,coeff_map,coe_mapRingHom,coe_evalRingHom] using none.2
      exact e.ge.trans ((wdeg_le_iff _ _ _).mp le_rfl _ _ _ h)

end N47

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthChartGuard47
