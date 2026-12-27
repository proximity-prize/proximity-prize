import ProximityPrize.SubmissionLower.SurfaceTrace
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open Polynomial
open scoped Classical
variable {E R : Type} [Field E] [CommRing R] [Nontrivial R] [Algebra E R] {S : Subalgebra E R}
  {P : Ideal R} {x : R} {A B : Derivation ℤ R R}

private theorem drop_term {L : Type} [CommRing L] [Nontrivial L] {p q : Polynomial L} {n : ℕ}
    (hn : 0 < n) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hc : p.coeff n = q.coeff n) : (p-q).natDegree < n := by
  suffices hh : (p-q).natDegree ≤ n-1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub,sub_eq_zero]
  rcases eq_or_ne n i with rfl|h
  · exact hc
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega),
    coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega)]

private theorem pseudo_drop {L : Type} [CommRing L] [Nontrivial L] {p q : Polynomial L}
    (h : p.natDegree ≤ q.natDegree) (hn : 0 < q.natDegree) :
    (C p.leadingCoeff*q - C q.leadingCoeff*(p*Polynomial.X^(q.natDegree-p.natDegree))).natDegree <
      q.natDegree := by
  apply drop_term hn (natDegree_C_mul_le _ _)
    ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_))
  · rw [coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (by omega),
      Nat.sub_sub_self h,coeff_natDegree,coeff_natDegree,mul_comm]
  rw [natDegree_X_pow];omega

private theorem erase_drop {L : Type} [CommRing L] [Nontrivial L] {p : Polynomial L}
    (hn : 0 < p.natDegree) : (p-C p.leadingCoeff*Polynomial.X^p.natDegree).natDegree < p.natDegree := by
  apply drop_term hn le_rfl ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le)
  rw [coeff_C_mul,coeff_X_pow_self,mul_one,coeff_natDegree]

theorem two_derivations (hp : P.IsPrime)
    (ha : ∀ y ∈ S, y ∈ P → A y ∈ P) (hb : ∀ y ∈ S, y ∈ P → B y ∈ P)
    (p q : Polynomial S) (hf : aeval x p ∈ P) (hg : aeval x q ∈ P) :
    A (aeval x p)*B (aeval x q) - A (aeval x q)*B (aeval x p) ∈ P := by
  let e : Polynomial S →ₐ[S] R := aeval x
  let φ := Ideal.Quotient.mk P
  have he (p : Polynomial S) : e (C p.leadingCoeff) ∈ S := by
    rw [show e = aeval x from rfl,aeval_C];exact p.leadingCoeff.property
  let good (p q : Polynomial S) := φ (A (e p))*φ (B (e q)) = φ (A (e q))*φ (B (e p))
  have hprod (D : Derivation ℤ R R) (v w : R) (hw : w ∈ P) :
      φ (D (v*w)) = φ v*φ (D w) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
      show φ w = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hw,zero_mul,add_zero]
  have aux (n : ℕ) (u v : Polynomial S) (hu : e u ∈ P) (hv : e v ∈ P)
      (hn : u.natDegree+v.natDegree ≤ n) : good u v := by
    induction n using Nat.strong_induction_on generalizing u v with
    | ind n ih =>
      have step (f g : Polynomial S) (hf : e f ∈ P) (hg : e g ∈ P)
          (hl : f.natDegree+g.natDegree ≤ n) (hle : f.natDegree ≤ g.natDegree) :
          good f g := by
        by_cases hf₀ : f.natDegree = 0
        · have hfs : e f ∈ S := by
            rw [eq_C_of_natDegree_eq_zero hf₀,show e = aeval x from rfl,aeval_C]
            exact (f.coeff 0).property
          unfold good
          rw [show φ (A (e f)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (ha _ hfs hf),
              show φ (B (e f)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hb _ hfs hf),
              zero_mul,mul_zero]
        let c := C f.leadingCoeff
        by_cases hlead : e c ∈ P
        · let f' := f-c*Polynomial.X^f.natDegree
          have hdeg : f'.natDegree < f.natDegree := erase_drop (by omega)
          have hf' : e f' ∈ P := by
            unfold f'
            rw [map_sub,map_mul]
            exact Ideal.sub_mem _ hf (Ideal.mul_mem_right _ _ hlead)
          have hh := ih (f'.natDegree+g.natDegree) (by omega) f' g hf' hg le_rfl
          have heq (D : Derivation ℤ R R) (hD : D (e c) ∈ P) :
              φ (D (e f')) = φ (D (e f)) := by
            unfold f'
            rw [map_sub,map_mul,map_sub,map_sub,mul_comm (e c),hprod _ _ _ hlead,
              show φ (D (e c)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hD,mul_zero,sub_zero]
          unfold good at hh ⊢
          rwa [heq A (ha _ (he f) hlead),heq B (hb _ (he f) hlead)] at hh
        let b := C g.leadingCoeff * Polynomial.X^(g.natDegree-f.natDegree)
        let g' := c*g-b*f
        have hdeg : g'.natDegree < g.natDegree := by
          unfold g' b c
          rw [mul_assoc,mul_comm (Polynomial.X^_) f]
          exact pseudo_drop hle (by omega)
        have hg' : e g' ∈ P := by
          unfold g'
          rw [map_sub,map_mul,map_mul]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hg) (Ideal.mul_mem_left _ _ hf)
        have hh := ih (f.natDegree+g'.natDegree) (by omega) f g' hf hg' le_rfl
        have heq (D : Derivation ℤ R R) :
            φ (D (e g')) = φ (e c)*φ (D (e g)) - φ (e b)*φ (D (e f)) := by
          unfold g'
          rw [map_sub,map_mul,map_mul,map_sub,map_sub,hprod _ _ _ hg,hprod _ _ _ hf]
        unfold good at hh ⊢
        rw [heq A,heq B] at hh
        have hn : φ (e c) ≠ 0 := fun h => hlead (Ideal.Quotient.eq_zero_iff_mem.mp h)
        haveI := hp
        apply mul_left_cancel₀ hn
        linear_combination hh
      rcases le_total u.natDegree v.natDegree with h|h
      · exact step u v hu hv hn h
      exact (step v u hv hu (by omega) h).symm
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,map_mul,map_mul,sub_eq_zero]
  exact aux _ p q hf hg le_rfl

end Aster71.Trace
end
