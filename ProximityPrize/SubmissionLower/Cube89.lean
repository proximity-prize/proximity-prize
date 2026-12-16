import ProximityPrize.SubmissionLower.Skin89
/-! An anisotropic version of the positive cube in Fast054.
Fix the first coordinate and grow the four remaining coordinates. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2300000
namespace Koala6989
noncomputable section
open Contact83Low48BentLattice Contact83Low48BentCycle
open K1_13_6 K1_13_6_2 MvPolynomial
open K1_13_6_2_4 (ambient_dim)
open K1_13_6_2_4_1 (Grade Form unitGrade squarefree squarefree_apply piece
  gradedHilbert Represents positiveDiagonal forms_of_counts squarefree_degree positiveDiagonal_apply)
open K1_13_6_2_4_3 (monomial_hilbert_count)
open scoped Pointwise

attribute [local instance] MvPolynomial.weightedGradedAlgebra
abbrev allI:Finset (Fin 5):=Finset.univ
def sc (x n:ℕ) (i:Fin 5):ℕ:=if i=0 then x else n
def g (x n:ℕ) (J:Finset (Fin 5)):Grade :=
    Finsupp.equivFunOnFinite.symm fun i => sc x n i * positiveDiagonal J i
theorem g_apply (x n:ℕ) (J:Finset (Fin 5)) (i:Fin 5):
    g x n J i = sc x n i * positiveDiagonal J i :=rfl

theorem poly (c:Fin 5→Cap):
    ∃ (p:Form) (N:ℕ), p.totalDegree≤5 ∧
      mixedDegree (capFamily c) ⊥ allI = p.coeff (squarefree allI) / 32 ∧
      ∀ t:Grade, (∀j,N≤t j) → eval (fun j=>(t j:ℚ)) p =
        ((diagonalExponents (capFamily c) t).ncard:ℚ) := by
  let B:= capFamily c
  have h0 (i:Fin 5): 0∈ B i:=zero_mem _
  have htop : (⊤ : Ideal (SlotRing B)).IsHomogeneous (piece (slot B)) := by
    intro _ _ _
    trivial
  obtain ⟨p,q,hp,_,_⟩:= forms_of_counts K1_13_6_2_4_1_1.proof
    (Generator B) (slot B) (gradedIdeal B ⊥) ⊤ (gradedIdeal_homogeneous B ⊥) htop le_top
  have hdiag (t:Grade) (_:∀j,0<t j) (n:ℕ):=diagonal_hilbert B h0 ⊥ t n
  have hd:=gradedIdeal_degree_le B ⊥ ambient_dim hp hdiag
  have hm:=mixedDegree_eq B ⊥ allI hp hdiag
  obtain ⟨N,hN⟩:=hp
  refine ⟨p,N,hd,by norm_num [allI] at hm; exact hm,?_⟩
  intro t ht
  have hz : 0 ∈ diagonalExponents B t:=⟨fun _ _=>0,fun i _=>h0 i,by simp⟩
  have hl:=diagonal_hilbert B h0 ⊥ t 1
  rw [one_smul, diagonalIdeal,monomial_hilbert_count _ hz,one_smul] at hl
  rw [hN t ht]
  exact congrArg Nat.cast hl

-- inclusion-exclusion from Fast054, evaluated at different scales on each axis
private theorem cube_prod (I : Finset (Fin 5)) (f : Fin 5 → ℚ) :
    (∑ J ∈ I.powerset, (-1 : ℚ) ^ (I.card - J.card) * ∏ j ∈ J, f j) =
      ∏ j ∈ I, (f j - 1) := by
  classical
  rw [Finset.prod_sub f (fun _ => (1 : ℚ))]
  refine Finset.sum_bij (fun J _ => I \ J) ?_ ?_ ?_ ?_
  · intro J hJ
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro J hJ K hK h
    simpa [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ),
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hK)] using
      congrArg (fun U => I \ U) h
  · intro J hJ
    exact ⟨I \ J, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)⟩
  · intro J hJ
    simp [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ),
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ)]

private theorem cube_monomial (x n:ℕ) (a:Grade) (r:ℚ) :
    (∑ J∈allI.powerset,(-1:ℚ)^(allI.card-J.card) *
        eval (fun i=>(g x n J i:ℚ)) (monomial a r)) =
      (r * ∏ j,(sc x n j:ℚ)^a j) * ∏ j∈allI,((2:ℚ)^a j-1) := by
  rw [← cube_prod,Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _=>?_
  rw [eval_monomial,Finsupp.prod_pow]
  have he (j:Fin 5) : ((positiveDiagonal J j:ℕ):ℚ)^a j=
      if j∈J then (2:ℚ)^a j else 1:=by
    by_cases h:j∈J <;> simp [positiveDiagonal_apply,h]
  simp only [g_apply,Nat.cast_mul,mul_pow,he]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.univ_inter]
  ring

private theorem top (x n:ℕ) {a:Grade} (ha:a.degree≤5) (r:ℚ) :
    (∑ J∈allI.powerset,(-1:ℚ)^(allI.card-J.card) *
        eval (fun i=>(g x n J i:ℚ)) (monomial a r)) =
      (x:ℚ)*n^4 * (monomial a r).coeff (squarefree allI) := by
  classical
  rw [cube_monomial]
  by_cases h:squarefree allI ≤ a
  · have he : squarefree allI = a := by
      obtain ⟨b,hab⟩:=le_iff_exists_add.mp h
      have hd:=congrArg Finsupp.degree hab
      rw [map_add,squarefree_degree] at hd
      have hc:allI.card=5:=by decide
      have hb:b.degree=0:=by omega
      rw [hab,(Finsupp.degree_eq_zero_iff _).mp hb,add_zero]
    subst a
    simp [squarefree_apply,allI,Fin.prod_univ_five,sc]
    ring
  · obtain ⟨j,hj⟩:=not_forall.mp h
    have hm:a j=0:=by simpa [allI,squarefree_apply] using hj
    rw [Finset.prod_eq_zero (f:=fun i=> (2:ℚ)^a i-1) (s:=allI) (Finset.mem_univ j) (by simp [hm]),mul_zero,coeff_monomial]
    rw [ite_eq_right (fun he=>h he.ge),mul_zero]

theorem scaled_cube (x n:ℕ) (p:Form) (hp:p.totalDegree≤5) :
    (∑ J∈allI.powerset,(-1:ℚ)^(allI.card-J.card) *
        eval (fun i=>(g x n J i:ℚ)) p) =
      (x:ℚ)*n^4 * p.coeff (squarefree allI) := by
  classical
  rw [p.as_sum]
  simp only [map_sum,Finset.mul_sum,coeff_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha=>top x n ?_ _
  exact (le_totalDegree ha).trans hp

end
end Koala6989

