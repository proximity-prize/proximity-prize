import ProximityPrize.SubmissionBinaryLower.HomogeneousShearConverse6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp B6407ScaledShearPullback
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

private noncomputable abbrev loc : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)

def legal (w W s J t d : ℕ) (e : Diagonal w W s J t d) : Prop :=
  grade e.val=d-cut J d ∧ tax w t J d≤W ∧ cut J d≤s

abbrev ShearSlots (w W s J t : ℕ) :=
  Σ d : Fin (W+1),{e : Diagonal w W s J t d.val // legal w W s J t d.val e}

noncomputable instance (w W s J t : ℕ) : Fintype (ShearSlots w W s J t) := inferInstance

noncomputable def packCoords {w W s J t : ℕ} (u : ShearSlots w W s J t→K)
    (d : Fin (W+1)) (e : Diagonal w W s J t d.val) : K :=
  if h : legal w W s J t d.val e then u ⟨d,⟨e,h⟩⟩ else 0

theorem packCoords_illegal {w W s J t : ℕ} (u : ShearSlots w W s J t→K)
    (d : Fin (W+1)) (e : Diagonal w W s J t d.val)
    (bad : grade e.val≠d.val-cut J d.val ∨ W<tax w t J d.val ∨ s<cut J d.val) :
    packCoords u d e=0 := by
  rw [packCoords,dif_neg]
  intro hn
  rcases bad with bad|bad|bad
  · exact bad hn.1
  · exact (Nat.not_le_of_lt bad) hn.2.1
  · exact (Nat.not_le_of_lt bad) hn.2.2

noncomputable def shearedSource (a : K[X]) (w W s J : ℕ) :
    (ShearSlots w W s J a.natDegree→K)→ₗ[K]ContactPoly K where
  toFun u := ∑ d : Fin (W+1),nativeLine a a.derivative^(cut J d.val)*
    nativeCombination w (W-tax w a.natDegree J d.val) (s-cut J d.val) (packCoords u d)
  map_add' u v := by
    have e (d : Fin (W+1)) (k : Diagonal w W s J a.natDegree d.val) :
        packCoords (u+v) d k=packCoords u d k+packCoords v d k := by
      unfold packCoords
      split_ifs <;> simp
    simp only [nativeCombination,e,cC,map_add,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' r u := by
    have e (d : Fin (W+1)) (k : Diagonal w W s J a.natDegree d.val) :
        packCoords (r • u) d k=r*packCoords u d k := by
      unfold packCoords
      split_ifs <;> simp
    simp only [RingHom.id_apply,nativeCombination,e]
    simp only [Algebra.smul_def,cC,map_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro j _
    change _=C (C (C r))*_
    ring

/-- Precisely the native, invariant, bounded polynomials satisfying the
rational shear cap lie in the span of the finite taxed source columns. -/
theorem shearedSource_complete {a : K[X]} (an : a≠0) (ab : IsCoprime a a.derivative)
    {w W s J : ℕ} (hw : 1<w) {P : ContactPoly K}
    (inv : contactDeriv P=0) (wt : wdeg w P≤W) (sl : P.natDegree≤s)
    (cap : ∀ k,((shift (loc a.derivative / loc a) (localize P)).coeff k).natDegree≤J) :
    ∃ u, shearedSource a w W s J u=P := by
  obtain ⟨c,⟨h,e⟩,_⟩ := native_sheared_coords an ab w W s J hw inv wt sl cap
  let u : ShearSlots w W s J a.natDegree→K := fun i => c i.1 i.2.val
  have back (d : Fin (W+1)) : packCoords u d=c d := by
    funext i
    unfold packCoords
    split_ifs with good
    · rfl
    · symm
      apply h d i
      by_contra ho
      push_neg at ho
      exact good ⟨ho.1,by omega,by omega⟩
  use u
  change (∑ d : Fin (W+1),_ * nativeCombination _ _ _ (packCoords u d))=P
  simp_rw [back]
  exact e.symm

theorem shearedSource_bounds {a : K[X]} (an : a≠0) (ab : IsCoprime a a.derivative)
    {w W s J : ℕ} (hw : 1<w) (u : ShearSlots w W s J a.natDegree→K) :
    let P := shearedSource a w W s J u
    contactDeriv P=0 ∧ P.natDegree≤s ∧ wdeg w P≤W ∧
      ∀ k,((shift (loc a.derivative / loc a) (localize P)).coeff k).natDegree≤J := by
  let F (d : Fin (W+1)) := nativeLine a a.derivative^(cut J d.val)*
    nativeCombination w (W-tax w a.natDegree J d.val) (s-cut J d.val) (packCoords u d)
  have each (d : Fin (W+1)) := native_sheared_piece_caps an ab w W s J d.val hw
    (packCoords u d) (packCoords_illegal u d)
  change contactDeriv (∑ d,F d)=0 ∧ (∑ d,F d).natDegree≤s ∧ wdeg w (∑ d,F d)≤W ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · have aux (S : Finset (Fin (W+1))) : contactDeriv (∑ d∈S,F d)=0 := by
      induction S using Finset.induction_on with
      | empty => simp [contactDeriv]
      | @insert d S h ih => rw [Finset.sum_insert h,contactDeriv_add,(each d).1,ih,add_zero]
    exact aux _
  · exact natDegree_sum_le_of_forall_le _ _ (fun d _ => (each d).2.1)
  · exact sum_weight _ _ _ _ (fun d _ => (each d).2.2.1)
  · intro k
    change (((shift (loc a.derivative / loc a)) (localize (∑ d,F d))).coeff k).natDegree≤J
    rw [map_sum,map_sum,finsetSum_coeff]
    exact natDegree_sum_le_of_forall_le _ _ (fun d _ => (each d).2.2.2 k)

theorem shearedSource_injective {a : K[X]} (an : a≠0) (ab : IsCoprime a a.derivative)
    {w W s J : ℕ} (hw : 1<w) : Function.Injective (shearedSource a w W s J) := by
  intro u v hp
  obtain ⟨i,sl,wt,cap⟩ := shearedSource_bounds an ab hw u
  obtain ⟨c,_,uniq⟩ := native_sheared_coords an ab w W s J hw i wt sl cap
  have eu : packCoords u=c := uniq _ ⟨packCoords_illegal u,rfl⟩
  have ev : packCoords v=c := uniq _ ⟨packCoords_illegal v,hp⟩
  have same := eu.trans ev.symm
  funext j
  obtain ⟨d,e⟩ := j
  have x := congrFun (congrFun same d) e.val
  simpa [packCoords,e.property] using x

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear
