import ProximityPrize.SubmissionLower.Sharp87
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala6987
open K1_13 K1_13_4 MvPolynomial
open scoped Polynomial BigOperators
open Elim (sd asPoly res jetWeight)

abbrev Four := MvPolynomial (Fin 4) GenericX
def Read (g:Four) (S:Polynomial Geom) := eval (fun i => inclX (jet S i)) g = 0

private theorem coarse (f:GenericRow) :
    f.weightedTotalDegree (jetWeight (1:Fin 3 → ℕ)) ≤ f.totalDegree := by
  rw [← weightedTotalDegree_one]
  apply Finset.sup_le
  intro m hm
  refine le_trans ?_ (le_weightedTotalDegree 1 hm)
  simp only [Finsupp.weight_apply,Finsupp.sum]
  exact Finset.sum_le_sum fun i _ => by cases i <;> simp [jetWeight]

private theorem join (f q:GenericRow) (hf:Irreducible f)
    (cap:8*f.totalDegree+20*sd f≤364) (hj:f.weightedTotalDegree iv ≤ 12)
    (ht:0 < sd f) (qh:q.totalDegree ≤ 20) (qj:q.weightedTotalDegree iv ≤ 40) (qt:sd q ≤ 8)
    (hp:¬f∣q) (tiny : f.weightedTotalDegree iv ≤11 ∨ q.weightedTotalDegree iv ≤25 ∧ sd q≤5):
    res f q ≠ 0 ∧ (res f q).totalDegree ≤ 364 ∧
    (res f q).weightedTotalDegree Fin.val ≤ 136 := by
  refine ⟨Elim.actual_resultant_ne_zero hf ht (hf.isRelPrime_iff_not_dvd.mpr hp),?_,index_bound hj qj qt tiny⟩
  rw [←weightedTotalDegree_one]
  refine (Elim.weighted_resultant_le 1 f q (sd f) (sd q)).trans ?_
  refine (Nat.add_le_add (Nat.mul_le_mul qt (coarse f)) (Nat.mul_le_mul_left _ ((coarse q).trans qh))).trans ?_
  omega

/-- For each large irreducible head, the moving graph forces a separate
equation in just the lower three coordinates. -/
theorem shadow {n:ℕ} (lim:n≤10) (g:Four) (hg:Irreducible g) (gl:2*n+1 ≤ g.totalDegree) (gb:8*g.totalDegree+20*g.degreeOf 3≤364)
    (tiny:g.weightedTotalDegree Fin.val≤11 ∨ g.totalDegree≤12) (big:4<g.totalDegree)
    (gj:g.weightedTotalDegree Fin.val ≤ 12) (gt:0 < g.degreeOf 3)
    (f:GenericRow) (hf:Irreducible f) (hn:0 < f.degreeOf (some 2))
    (hb:jetTotal f * seedDegree f ≤ n ∨ (jetTotal f≤2 ∧ seedDegree f=5))
    (fs:n≤5 → seedDegree f≤5) (hj:jetIndex f ≤ 2) (hu:0 < seedDegree f) (hu':seedDegree f ≤ 8) :
    ∃ Q:Lower, Q ≠ 0 ∧ Q.totalDegree ≤ 364 ∧ Q.weightedTotalDegree Fin.val ≤ 136 ∧
      Q.totalDegree ≤ seedDegree f*g.totalDegree + 2*(jetTotal f*seedDegree f)*g.degreeOf 3 ∧
      Q.weightedTotalDegree Fin.val ≤ seedDegree f*(g.weightedTotalDegree Fin.val+2*(g.degreeOf 3)) ∧
      ∀ (z:Geom) (S:Polynomial Geom), Read g S →
        eval (atPoint (inclConst z) (trajectory S)) f = 0 → eval (trajectory S) Q = 0 := by
  obtain ⟨q,_,qb,qj,qt,qs,qbExact,qjExact,qtExact,avoid,hh⟩ := curve f hf hn hb lim fs hj hu hu'
  let e : Fin 4 ≃ SeedVar := finSuccEquivLast
  let G := rename e g
  have Gi : Irreducible G := (MulEquiv.irreducible_iff (renameEquiv GenericX e)).mpr hg
  have Ge : G.totalDegree = g.totalDegree := by
    rw [← weightedTotalDegree_one,← weightedTotalDegree_one,
      weightedTotalDegree_rename_of_injective e.injective]
    rfl
  have Gj : G.weightedTotalDegree iv = g.weightedTotalDegree Fin.val := by
    rw [weightedTotalDegree_rename_of_injective e.injective]
    congr 1
    funext i; fin_cases i <;> rfl
  have Gt : sd G = g.degreeOf 3 := degreeOf_rename_of_injective (p:=g) e.injective 3
  have hz:=iv_top G
  have Gp:0<sd G:=gt.trans_eq Gt.symm
  have hm:sd G≤4:=by omega
  have hp:=avoid G Gi Gp hm (by omega) (by omega)
  have st : G.weightedTotalDegree iv ≤ 11 ∨ q.weightedTotalDegree iv ≤ 25 ∧ sd q ≤ 5:=by
    rcases tiny with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (qs (by omega))
  obtain ⟨ne,b,j⟩ := join G q Gi (by omega) (Gj.trans_le gj) Gp qb qj qt hp st
  have bd : (res G q).totalDegree ≤ seedDegree f*g.totalDegree +
      2*(jetTotal f*seedDegree f)*g.degreeOf 3 := by
    rw [← weightedTotalDegree_one, ← Ge, ← Gt]
    refine (Elim.weighted_resultant_le 1 G q (sd G) (sd q)).trans ?_
    exact Nat.add_le_add (Nat.mul_le_mul qtExact (coarse G))
      (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (sd G) ((coarse q).trans qbExact))
  have jd : (res G q).weightedTotalDegree Fin.val ≤ seedDegree f*(g.weightedTotalDegree Fin.val+2*(g.degreeOf 3)) := by
    rw [← Gj, ← Gt]
    have hv := resultant_weight Fin.val 3 (asPoly G) (asPoly q) (sd G) (sd q)
      (G.weightedTotalDegree iv) (5*seedDegree f) (coeff_iv G)
      (fun i hi => (coeff_iv q i hi).trans qjExact)
    change (res G q).weightedTotalDegree Fin.val + 3*(sd G*sd q) ≤
      sd q * G.weightedTotalDegree iv + sd G * (5*seedDegree f) at hv
    have hm := Nat.mul_le_mul_right (G.weightedTotalDegree iv - 3*sd G) qtExact
    have hsum : G.weightedTotalDegree iv - 3*sd G + 3*sd G = G.weightedTotalDegree iv :=
      Nat.sub_add_cancel (iv_top G)
    have he : sd q * G.weightedTotalDegree iv =
        sd q*(G.weightedTotalDegree iv - 3*sd G)+3*(sd G*sd q) := by
      rw [show 3*(sd G*sd q) = sd q*(3*sd G) by ring, ← Nat.mul_add, hsum]
    have hx : seedDegree f * (G.weightedTotalDegree iv+2*sd G) =
        seedDegree f*(G.weightedTotalDegree iv - 3*sd G)+sd G*(5*seedDegree f) := by
      calc
        _ = seedDegree f*((G.weightedTotalDegree iv - 3*sd G)+3*sd G+2*sd G) := by rw [hsum]
        _ = _ := by ring
    rw [he] at hv
    rw [hx]
    omega
  refine ⟨res G q,ne,b,j,bd,jd,?_⟩
  intro z S hS H
  refine Elim.actual_resultant_vanishes (z:=inclX (Polynomial.hasseDeriv 3 S)) Gp ?_ (hh z S H)
  unfold G
  rw [eval_rename]
  have eq : v3 S ∘ e = fun i => inclX (jet S i) := by
    funext i; fin_cases i <;> rfl
  change eval (v3 S ∘ e) g = 0
  rw [eq]; exact hS
end Koala6987
end
