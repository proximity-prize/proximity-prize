import ProximityPrize.SubmissionLower.Projection90
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala6987
open K1_13 K1_13_4 MvPolynomial
open scoped Polynomial BigOperators
open P0_9_4 (coefficientDerivative coeff_coefficientDerivative polynomialPoint
  eval_map_point clear_denominators inclX_injective)
open Elim (sd res jetWeight)

def iv (i:SeedVar) := i.elim 3 Fin.val
def tv : SeedVar → ℕ := Pi.single none 1

theorem curve {n:ℕ} (f:GenericRow) (hf:Irreducible f) (hn:0 < f.degreeOf (some 2))
    (hb:jetTotal f * seedDegree f ≤ n ∨ (jetTotal f ≤ 2 ∧ seedDegree f=5))
    (lim:n≤10) (tiny:n≤5 → seedDegree f ≤5) (hj:jetIndex f ≤ 2) (hu:0 < seedDegree f) (hu':seedDegree f ≤ 8) :
    ∃ q:GenericRow, q ≠ 0 ∧ q.totalDegree ≤ 20 ∧ q.weightedTotalDegree iv ≤ 40 ∧ sd q ≤ 8 ∧
      (n≤5 → q.weightedTotalDegree iv ≤ 25 ∧ sd q ≤ 5) ∧
      q.totalDegree ≤ 2*(jetTotal f*seedDegree f) ∧
      q.weightedTotalDegree iv ≤ 5*seedDegree f ∧ sd q ≤ seedDegree f ∧
      (∀ H:GenericRow, Irreducible H → 0<sd H → sd H≤4 → 4<H.totalDegree →
        2*n+1≤H.totalDegree → ¬H ∣ q) ∧
      ∀ (z:Geom) (S:Polynomial Geom), eval (atPoint (inclConst z) (trajectory S)) f = 0 →
        eval (v3 S) q = 0 := by
  obtain ⟨d,P,hd,hs,hP⟩ := clear_denominators f
  let r := MvPolynomial.map inclX (coefficientDerivative P)
  let A := MvPolynomial.map inclX P
  have hA : A.support = f.support := (support_map_of_injective P inclX_injective).trans hs
  have hr : r.support ⊆ A.support := by
    intro m hm
    rw [hA,← hs,MvPolynomial.mem_support_iff]
    rw [MvPolynomial.mem_support_iff,coeff_map,coeff_coefficientDerivative] at hm
    intro hz
    exact hm (by rw [hz,map_zero,map_zero])
  have ha : inclX d ≠ 0 := (map_ne_zero_iff inclX inclX_injective).mpr hd
  have hl : f.degreeOf (some 2) ≤ 1 := by
    obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup
      f.support (MvPolynomial.support_nonempty.mpr hf.ne_zero) (fun u => u (some 2))
    have cap : m (some 1) + 2 * m (some 2) ≤ jetIndex f := by
      simpa [jetIndex,Finsupp.weight_apply,Finsupp.sum_fintype,Fintype.sum_option,
        Fin.sum_univ_succ,Nat.nsmul_eq_mul,Nat.mul_comm] using
          (le_weightedTotalDegree (fun i:SeedVar => i.elim 0 Fin.val) hm)
    rw [MvPolynomial.degreeOf_eq_sup,he]
    omega
  let F := up f
  let G := diff r A
  have hrel : IsRelPrime F G := by
    unfold G
    rw [show A = C (inclX d)*f from hP]
    exact diff_prim hf hn hl _ ha
  have sdF : sd F = seedDegree f := up_deg f none
  have sF : sd F ≤ seedDegree f := sdF.le
  have move (w:V → ℕ) (d0:ℕ)
      (h0:w (ρ (some 1)) ≤ w (ρ (some 0)) + d0)
      (h1:w (ρ (some 2)) ≤ w (ρ (some 1)) + d0)
      (h2:w y ≤ w (ρ (some 2)) + d0) :
      G.weightedTotalDegree w ≤ F.weightedTotalDegree w + d0 := by
    have H := diff_weight w r A d0 hr h0 h1 h2
    rw [weightedTotalDegree_rename_of_injective inj] at H
    unfold F
    rw [weightedTotalDegree_rename_of_injective inj]
    exact H.trans_eq (by rw [weightedTotalDegree,hA]; rfl)
  have sG : sd G ≤ seedDegree f := by
    have h := move (Pi.single none 1) 0 (by decide) (by decide) (by decide)
    rw [weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,add_zero] at h
    exact h.trans sF
  have charge (w:SeedVar → ℕ) (b c:ℕ)
      (left:F.weightedTotalDegree (jetWeight w) ≤ b)
      (right:G.weightedTotalDegree (jetWeight w) ≤ c) :
      (res F G).weightedTotalDegree w ≤ seedDegree f*b + seedDegree f*c :=
    (Elim.weighted_resultant_le w F G (sd F) (sd G)).trans
      (Nat.add_le_add (Nat.mul_le_mul sG left) (Nat.mul_le_mul sF right))
  have pos : 0 < sd F := hu.trans_eq sdF.symm
  have qn := Elim.actual_resultant_ne_zero (up_irr f hf) pos hrel
  have l : F.weightedTotalDegree (jetWeight 1) ≤ jetTotal f := by
    unfold F
    rw [weightedTotalDegree_rename_of_injective inj]
    have h : jetWeight (1:SeedVar → ℕ) ∘ ρ = fun i:SeedVar => i.elim 0 (fun _ => 1) := by
      funext i; cases i <;> rfl
    rw [h]; exact le_rfl
  have rj : G.weightedTotalDegree (jetWeight 1) ≤ jetTotal f :=
    (move _ 0 (by decide) (by decide) (by decide)).trans l
  have total : (res F G).totalDegree ≤ 2*(jetTotal f * seedDegree f) := by
    rw [←weightedTotalDegree_one]
    refine (charge 1 _ _ l rj).trans ?_
    rw [Nat.mul_comm (seedDegree f)]
    omega
  have index : (res F G).weightedTotalDegree iv ≤ 5*seedDegree f := by
    have d : F.weightedTotalDegree (jetWeight iv) ≤ 2 := by
      unfold F
      rw [weightedTotalDegree_rename_of_injective inj]
      have h : jetWeight iv ∘ ρ = fun i:SeedVar => i.elim 0 Fin.val := by
        funext i; cases i <;> rfl
      rw [h]; exact hj
    refine (charge iv 2 3 d ((move _ 1 (by decide) (by decide) (by decide)).trans (Nat.add_le_add_right d _))).trans ?_
    omega
  have top : sd (res F G) ≤ seedDegree f := by
    have d : F.weightedTotalDegree (jetWeight tv) ≤ 0 := by
      unfold F
      rw [weightedTotalDegree_rename_of_injective inj]
      have h : jetWeight tv ∘ ρ = 0 := by
        funext i; cases i <;> simp [jetWeight,tv,ρ]
      rw [h]; simp [weightedTotalDegree,Finsupp.weight_apply]
    rw [sd,←weightedTotalDegree_piSingle]
    refine (charge tv 0 1 d ((move _ 1 (by decide) (by decide) (by decide)).trans (Nat.add_le_add_right d _))).trans ?_
    omega
  refine ⟨res F G,qn,?_,by omega,by omega,?_,total,index,top,?_,?_⟩
  · rcases hb with h|⟨b,t⟩
    · omega
    · rw [t] at total;omega
  · intro h
    have:=tiny h
    omega
  · intro H hi ht hs b el
    rcases hb with h|⟨fb,s⟩
    · intro hd
      have hh:=weightedTotalDegree_le_of_dvd 1 hd qn
      rw [weightedTotalDegree_one,weightedTotalDegree_one] at hh
      omega
    · exact Koala6990.five H f hi ht hs b hf s G (sG.trans s.le) hrel (l.trans fb) (rj.trans fb)
  · intro z S hz
    refine Elim.actual_resultant_vanishes (z:=inclConst z) pos ?_ ?_
    · exact (eval_up _ _ _).trans hz
    · have hzs : eval (polynomialPoint z S) P = 0 := by
        apply inclX_injective
        rw [map_zero,← eval_map_point,hP,map_mul,hz,mul_zero]
      exact (eval_diff _ _ _).trans (by rw [hzs,map_zero,map_zero])
end Koala6987
end
