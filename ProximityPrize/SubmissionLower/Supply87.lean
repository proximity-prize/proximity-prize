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
/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactSupply8787 : ContactRegime87 := ⟨false⟩

namespace Koala6979.Finish14
noncomputable section
open P1 (K)
open Polynomial Finset
open Proof04 (idx)
open K1_13 (extend jet)
open K1_13_6 (GenericField)
open scoped Classical Polynomial

variable {Γ E : Finset K} {s : K → K[X]}

def Supply87 (Γ E : Finset K) (s : K → K[X]) : Prop :=
  ∀ (f : Solve14.Four), Irreducible f → f.totalDegree ≤ 52 →
    MvPolynomial.weightedTotalDegree Fin.val f ≤ 12 → 0 < f.degreeOf 3 →
    ∀ D ⊆ Γ \ E,
      (∀ a ∈ D, MvPolynomial.eval (fun i : Fin 4 =>
        algebraMap (Polynomial K1_13.Geom) GenericField (jet (extend (s a)) i)) f = 0) →
      letI : ContactRegime87 := ⟨decide (7 ≤ f.totalDegree)⟩
      Nonempty (Solve14.Pair D ∅ s)

theorem supply87 (weak : Contact Γ s 12110) (strong : Strong87 Γ s) :
    ∃ E, E.card ≤ 119200 ∧ Supply87 Γ E s := by
  obtain ⟨W,H,F,G,J,_,hw,nh,ht,hi,_,order⟩ := weak
  obtain ⟨L,_,hl,large⟩ := strong
  refine ⟨W ∪ L,(card_union_le W L).trans (by omega),?_⟩
  intro f irr ft fj top D sub vanish
  letI c : ContactRegime87 := ⟨decide (7 ≤ f.totalDegree)⟩
  by_cases big : 7 ≤ f.totalDegree
  · have eq : contactOrder87 = 13444 := by
      change (if decide (7 ≤ f.totalDegree) then (13444:ℕ) else 12110) = 13444
      simp [big]
    obtain ⟨Q,R,nq,nr,qt,qi,rt,ri,orders⟩ := large f irr big ft fj top
    refine ⟨⟨R,Q,nr,nq,rt,ri,qt.trans (by decide),qi,?_⟩⟩
    intro a ha hQ
    have d := (mem_sdiff.mp ha).1
    obtain ⟨hg,hne⟩ := mem_sdiff.mp (sub d)
    rw [Solve14.mark3_eq] at hQ ⊢
    rw [eq]
    have ho := (orders a hg (fun x => hne (mem_union_right W x)) (vanish a d)).resolve_left
      (fun z => hQ (RingHom.mem_ker.mpr z))
    generalize (13444:ℕ) = n at ho ⊢
    exact lower_order_mem ho
  · have eq : contactOrder87 = 12110 := by
      change (if decide (7 ≤ f.totalDegree) then (13444:ℕ) else 12110) = 12110
      simp [big]
    let R := Low6969Fat.seedResultant27 (K1_13_4.pad F J.a) (K1_13_4.pad G J.b)
    have hj : idx R ≤ 65780000 := (K1_13_4_5.lowerIndex_eq_weighted R).symm.le.trans J.index
    refine ⟨⟨R,H,J.nonzero,nh,J.total,hj,ht.trans (by decide),hi,?_⟩⟩
    intro a ha hH
    obtain ⟨hg,hne⟩ := mem_sdiff.mp (sub (mem_sdiff.mp ha).1)
    rw [Solve14.mark3_eq] at hH ⊢
    rw [eq]
    have ho := (order a hg (fun x => hne (mem_union_left L x))).resolve_left
      (fun z => hH (RingHom.mem_ker.mpr z))
    generalize (12110:ℕ) = n at ho ⊢
    exact lower_order_mem ho

end
end Koala6979.Finish14

