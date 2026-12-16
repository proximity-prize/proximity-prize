import ProximityPrize.SubmissionLower.Finish14Joint
import ProximityPrize.SubmissionLower.Solve14Bank

/-!
The small heads use the uniform resultant. For larger heads we can pay
the seed set once and restrict to the labels on the given component before
choosing the residual equation. This yields a pair on a restricted family
with an empty additional exceptional set.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala6979.Finish14
noncomputable section
open P1 (K)
open Polynomial Finset
open Proof04 (idx)
open Low6969Fat (commonTotalAt commonIndexAt)
open K1_13 (extend jet)
open K1_13_6 (GenericField)
open scoped Classical Polynomial

variable {Γ E : Finset K} {s : K → K[X]}

def Supply87 (Γ E : Finset K) (s : K → K[X]) : Prop :=
  ∀ (f : Solve14.Four), Irreducible f → 8*f.totalDegree+20*f.degreeOf 3≤364 →
    (MvPolynomial.weightedTotalDegree Fin.val f≤11 ∨ f.totalDegree≤12) →
    MvPolynomial.weightedTotalDegree Fin.val f ≤ 12 → 0 < f.degreeOf 3 →
    ∀ D ⊆ Γ \ E,
      (∀ a ∈ D, MvPolynomial.eval (fun i : Fin 4 =>
        algebraMap (Polynomial K1_13.Geom) GenericField (jet (extend (s a)) i)) f = 0) →
      ∃ moving : Bool,
        let b := f.totalDegree
        let j := idx f
        letI : ContactRegime87 := pricedRegime87 b moving
        ∃ A : Solve14.Pair D ∅ s,
          A.r.totalDegree ≤ 166649800 ∧ idx A.r ≤ 56350000 ∧
          A.h.totalDegree ≤ commonTotalAt (tier88 b) b j moving ∧
          idx A.h ≤ commonIndexAt (tier88 b) j moving

theorem supply87 (weak : Contact Γ s 8728)
    (mid : Strong87 Γ s 1 13 11421) (high : Strong87 Γ s 2 17 12116)
    (last : Strong87 Γ s 3 21 12364) (short : Strong87 Γ s 4 9 10804) :
    ∃ E, E.card ≤ 298000 ∧ Supply87 Γ E s := by
  obtain ⟨W,H,F,G,J,_,hw,nh,ht,hi,_,order⟩ := weak
  obtain ⟨L,_,hl,ord1⟩ := mid
  obtain ⟨N,_,hn,ord2⟩ := high
  obtain ⟨P,_,hp,ord3⟩ := last
  obtain ⟨E0,_,he0,ord4⟩ := short
  refine ⟨W ∪ L ∪ N ∪ P ∪ E0,?_,?_⟩
  · have a := card_union_le W L
    have b := card_union_le (W ∪ L) N
    have d := card_union_le (W ∪ L ∪ N) P
    have e0 := card_union_le (W ∪ L ∪ N ∪ P) E0
    omega
  intro f irr ft tiny fj top D sub vanish
  have off (a : K) (ha : a ∈ D) :
      a ∈ Γ ∧ a ∉ W ∧ a ∉ L ∧ a ∉ N ∧ a ∉ P ∧ a ∉ E0 := by
    have ax := sub ha
    simpa only [mem_sdiff,mem_union,not_or,and_assoc] using ax
  by_cases h3 : 21 ≤ f.totalDegree
  · obtain ⟨Q,R,nq,nr,qt,qi,rt,ri,⟨moving,bt,jt⟩,orders⟩ :=
      ord3 f irr h3 ft tiny fj top
    letI : ContactRegime87 := pricedRegime87 f.totalDegree moving
    have tierEq : tier88 f.totalDegree = 3 := by simp [tier88, h3]
    have eq : contactOrder87 = 12364 := by
      change newContactOrder87 (tier88 f.totalDegree) = _
      rw [tierEq]
      decide
    refine ⟨moving,⟨R,Q,nr,nq,rt.trans (by decide),ri.trans (by decide),qt,qi,?_⟩,rt,ri,?_,?_⟩
    swap
    · simpa only [tierEq, Proof04.idx] using bt
    swap
    · simpa only [tierEq, Proof04.idx] using jt
    intro a ha hQ
    have d := (mem_sdiff.mp ha).1
    have hs := off a d
    rw [Solve14.mark3_eq] at hQ ⊢
    rw [eq]
    have ho := (orders a hs.1 hs.2.2.2.2.1 (vanish a d)).resolve_left
      (fun z => hQ (RingHom.mem_ker.mpr z))
    generalize (12364:ℕ) = n at ho ⊢
    exact lower_order_mem ho
  by_cases h2 : 17 ≤ f.totalDegree
  · obtain ⟨Q,R,nq,nr,qt,qi,rt,ri,⟨moving,bt,jt⟩,orders⟩ :=
      ord2 f irr h2 ft tiny fj top
    letI : ContactRegime87 := pricedRegime87 f.totalDegree moving
    have tierEq : tier88 f.totalDegree = 2 := by simp [tier88, h3, h2]
    have eq : contactOrder87 = 12116 := by
      change newContactOrder87 (tier88 f.totalDegree) = _
      rw [tierEq]
      decide
    refine ⟨moving,⟨R,Q,nr,nq,rt.trans (by decide),ri.trans (by decide),qt,qi,?_⟩,rt,ri,?_,?_⟩
    swap
    · simpa only [tierEq, Proof04.idx] using bt
    swap
    · simpa only [tierEq, Proof04.idx] using jt
    intro a ha hQ
    have d := (mem_sdiff.mp ha).1
    have hs := off a d
    rw [Solve14.mark3_eq] at hQ ⊢
    rw [eq]
    have ho := (orders a hs.1 hs.2.2.2.1 (vanish a d)).resolve_left
      (fun z => hQ (RingHom.mem_ker.mpr z))
    generalize (12116:ℕ) = n at ho ⊢
    exact lower_order_mem ho
  by_cases h1 : 13 ≤ f.totalDegree
  · obtain ⟨Q,R,nq,nr,qt,qi,rt,ri,⟨moving,bt,jt⟩,orders⟩ :=
      ord1 f irr h1 ft tiny fj top
    letI : ContactRegime87 := pricedRegime87 f.totalDegree moving
    have tierEq : tier88 f.totalDegree = 1 := by simp [tier88, h3, h2, h1]
    have eq : contactOrder87 = 11421 := by
      change newContactOrder87 (tier88 f.totalDegree) = _
      rw [tierEq]
      decide
    refine ⟨moving,⟨R,Q,nr,nq,rt.trans (by decide),ri.trans (by decide),qt,qi,?_⟩,rt,ri,?_,?_⟩
    swap
    · simpa only [tierEq, Proof04.idx] using bt
    swap
    · simpa only [tierEq, Proof04.idx] using jt
    intro a ha hQ
    have d := (mem_sdiff.mp ha).1
    have hs := off a d
    rw [Solve14.mark3_eq] at hQ ⊢
    rw [eq]
    have ho := (orders a hs.1 hs.2.2.1 (vanish a d)).resolve_left
      (fun z => hQ (RingHom.mem_ker.mpr z))
    generalize (11421:ℕ) = n at ho ⊢
    exact lower_order_mem ho
  by_cases h4 : 9 ≤ f.totalDegree
  · obtain ⟨Q,R,nq,nr,qt,qi,rt,ri,⟨moving,bt,jt⟩,orders⟩ :=
      ord4 f irr h4 ft tiny fj top
    letI : ContactRegime87 := pricedRegime87 f.totalDegree moving
    have tierEq : tier88 f.totalDegree = 4 := by simp [tier88, h3, h2, h1, h4]
    have eq : contactOrder87 = 10804 := by
      change newContactOrder87 (tier88 f.totalDegree) = _
      rw [tierEq]
      decide
    refine ⟨moving,⟨R,Q,nr,nq,rt.trans (by decide),ri.trans (by decide),qt,qi,?_⟩,rt,ri,?_,?_⟩
    swap
    · simpa only [tierEq, Proof04.idx] using bt
    swap
    · simpa only [tierEq, Proof04.idx] using jt
    intro a ha hQ
    have d := (mem_sdiff.mp ha).1
    have hs := off a d
    rw [Solve14.mark3_eq] at hQ ⊢
    rw [eq]
    have ho := (orders a hs.1 hs.2.2.2.2.2 (vanish a d)).resolve_left
      (fun z => hQ (RingHom.mem_ker.mpr z))
    generalize (10804:ℕ) = n at ho ⊢
    exact lower_order_mem ho
  letI : ContactRegime87 := pricedRegime87 f.totalDegree false
  have eq : contactOrder87 = 8728 := by
    change newContactOrder87 (tier88 f.totalDegree) = _
    simp [newContactOrder87, tier88, h3, h2, h1, h4]
  let R := Low6969Fat.seedResultant27 (K1_13_4.pad F J.a) (K1_13_4.pad G J.b)
  have hj : idx R ≤ 56350000 := (K1_13_4_5.lowerIndex_eq_weighted R).symm.le.trans J.index
  refine ⟨false,⟨R,H,J.nonzero,nh,J.total.trans (by decide),hj.trans (by decide),
    ht.trans (by decide),hi.trans (by decide),?_⟩,J.total,hj,ht,hi⟩
  intro a ha hH
  have hs := off a (mem_sdiff.mp ha).1
  rw [Solve14.mark3_eq] at hH ⊢
  rw [eq]
  have ho := (order a hs.1 hs.2.1).resolve_left
    (fun z => hH (RingHom.mem_ker.mpr z))
  generalize (8728:ℕ) = n at ho ⊢
  exact lower_order_mem ho

end
end Koala6979.Finish14

