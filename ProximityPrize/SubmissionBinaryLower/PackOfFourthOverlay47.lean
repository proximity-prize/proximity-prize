import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant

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
