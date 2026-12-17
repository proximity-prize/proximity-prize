import ProximityPrize.SubmissionLower.Jet91Build
import ProximityPrize.SubmissionLower.Jet91Caps

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

open Polynomial MvPolynomial
open K1_13 (Geom Row InBox shape indexDegree)
open K1_13_1 (indexDegree_eq)
open K1_13_6 K1_13_6_2 K1_13_6_2_2
open K1_13_6_2_2_1 (topWeight fifthWeight)
noncomputable section


variable {p : Shape} {g : Row 4} {P Q : Row 5} {b j t h k : ℤ}

def atom (g : Row 4) (m : Exponent) (r s : ℕ) : GeoJets5 :=
  MvPolynomial.monomial m 1 * generic5 (sep g)^r * generic5 (second g)^s

def Fee (p : Shape) (m : Exponent) (r s : ℕ) (b j t h k : ℤ) : Prop :=
  (m 0:ℤ)+m 1+m 2+m 3+m 4+r*((p.b:ℤ)-1)+s*((p.b:ℤ)-2) ≤ b ∧
  (m 1:ℤ)+2*m 2+3*m 3+4*m 4+r*((p.j:ℤ)-3)+s*((p.j:ℤ)-6) ≤ j ∧
  (m 3:ℤ)+2*m 4+r*((p.t:ℤ)-1)+s*((p.t:ℤ)-2) ≤ t ∧
  (m 4:ℤ) ≤ h ∧ 2*(m 4:ℤ) ≤ k+2*r+s

def fuel (p : Shape) (g : Row 4) (b j t h k : ℤ) : Set GeoJets5 :=
  {z | ∃ m r s, Fee p m r s b j t h k ∧ z=atom g m r s}

theorem atom_mul (g : Row 4) (m n : Exponent) (r s r' s' : ℕ) :
    atom g m r s * atom g n r' s' = atom g (m+n) (r+r') (s+s') := by
  simp only [atom,pow_add]
  have e : (MvPolynomial.monomial (m+n) 1 : GeoJets5) =
      MvPolynomial.monomial m 1 * MvPolynomial.monomial n 1 := by
    rw [MvPolynomial.monomial_mul_monomial,one_mul]
  rw [e]
  ring

theorem Fee.add {m n : Exponent} {r s r' s' : ℕ} {b' j' t' h' k' : ℤ}
    (hm : Fee p m r s b j t h k) (hn : Fee p n r' s' b' j' t' h' k') :
    Fee p (m+n) (r+r') (s+s') (b+b') (j+j') (t+t') (h+h') (k+k') := by
  simp only [Fee,Finsupp.add_apply,Nat.cast_add,add_mul] at hm hn ⊢
  omega

theorem Fits.terms (hp : Fits P b j t h) {m : Exponent} (hm : m ∈ (generic5 P).support) :
    (m 0:ℤ)+m 1+m 2+m 3+m 4 ≤ b ∧ (m 1:ℤ)+2*m 2+3*m 3+4*m 4 ≤ j ∧
    (m 3:ℤ)+2*m 4 ≤ t ∧ (m 4:ℤ) ≤ h := by
  have hm' := MvPolynomial.support_map_subset genericCoeffs P hm
  have hb' := le_weightedTotalDegree (1 : Fin 5 → ℕ) hm'
  have hj' := le_weightedTotalDegree Fin.val hm'
  have ht' := le_weightedTotalDegree topWeight hm'
  have hd' := le_weightedTotalDegree fifthWeight hm'
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_castSucc] at hb' hj' ht' hd'
  simp only [Fin.sum_univ_four, Pi.one_apply, smul_eq_mul, mul_one] at hb'
  simp only [Fin.sum_univ_four, Fin.val_castSucc, smul_eq_mul, Fin.val_last] at hj'
  simp only [topWeight, Fin.lastCases_last, Fin.lastCases_castSucc] at ht'
  simp [Pi.single_apply] at ht'
  have hzero (i : Fin 4) : fifthWeight i.castSucc = 0 := by
    simp only [fifthWeight, Pi.single_apply, Fin.castSucc_ne_last, ite_false]
  simp only [hzero, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add,
    show fifthWeight (Fin.last 4) = 1 by decide, mul_one] at hd'
  have eb : m 0+m 1+m 2+m 3+m 4 ≤ MvPolynomial.weightedTotalDegree 1 P := hb'
  have ej : m 1+2*m 2+3*m 3+4*m 4 ≤ MvPolynomial.weightedTotalDegree Fin.val P := by
    simpa [Nat.mul_comm] using hj'
  have et : m 3+2*m 4 ≤ MvPolynomial.weightedTotalDegree topWeight P := by
    simpa [Nat.mul_comm] using ht'
  have eh : m 4 ≤ MvPolynomial.weightedTotalDegree fifthWeight P := hd'
  unfold Fits at hp
  omega

theorem Build.expand (hp : Build p g P b j t h k) :
    generic5 P ∈ Submodule.span GeoField (fuel p g b j t h k) := by
  induction hp with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | @plain V b j t h hx =>
    rw [MvPolynomial.as_sum (generic5 V)]
    apply Submodule.sum_mem
    intro m hm
    have hu := hx.terms hm
    have hf : Fee p m 0 0 b j t h (2*h) := by
      exact show Fee p m 0 0 b j t h (2*h) from by
        simp only [Fee,Nat.cast_zero,zero_mul,add_zero]
        omega
    have hmem := Submodule.subset_span (R:=GeoField) (s:=fuel p g b j t h (2*h))
      (a:=atom g m 0 0) ⟨m,0,0,hf,rfl⟩
    simpa only [atom,pow_zero,mul_one,MvPolynomial.smul_monomial,smul_eq_mul] using
      (Submodule.smul_mem _ ((generic5 V).coeff m) hmem)
  | small =>
    apply Submodule.subset_span
    exact ⟨0,1,0,by simp [Fee],by simp [atom,MvPolynomial.monomial_zero']⟩
  | tiny =>
    apply Submodule.subset_span
    exact ⟨0,0,1,by simp [Fee],by simp [atom,MvPolynomial.monomial_zero']⟩
  | add _ _ u v =>
    rw [map_add]
    exact Submodule.add_mem _ u v
  | mul _ _ u v =>
    rw [map_mul]
    have uv := Submodule.mul_mem_mul u v
    rw [Submodule.span_mul_span] at uv
    refine Submodule.span_mono ?_ uv
    rintro _ ⟨_,⟨m,r,s,hm,rfl⟩,_,⟨n,r',s',hn,rfl⟩,rfl⟩
    exact ⟨m+n,r+r',s+s',hm.add hn,atom_mul _ _ _ _ _ _ _⟩
  | weaken _ _ _ _ _ _ u =>
    refine Submodule.span_mono ?_ u
    rintro _ ⟨m,r,s,hm,rfl⟩
    exact ⟨m,r,s,by unfold Fee at hm ⊢; omega,rfl⟩

end

end Jet91
