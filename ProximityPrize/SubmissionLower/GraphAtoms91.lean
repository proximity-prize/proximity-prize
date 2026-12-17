import ProximityPrize.SubmissionLower.GraphBuild91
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
open Koala6979.Proof04 (rowMap)
open Koala6978.Jet4 (polyToGeneric)
abbrev R5 := MvPolynomial (Fin 5) GenericField



variable {p : Shape} {g : Row 4} {P Q : Row 5} {b j t h k : ℤ}

def atomG (g : Row 4) (m : Exponent) (r s : ℕ) : R5 :=
  MvPolynomial.monomial m 1 * rowMap (sep g)^r * rowMap (second g)^s

def fuelG (p : Shape) (g : Row 4) (b j t h k : ℤ) : Set R5 :=
  {z | ∃ m r s, Fee p m r s b j t h k ∧ z=atomG g m r s}

theorem atom_mulG (g : Row 4) (m n : Exponent) (r s r' s' : ℕ) :
    atomG g m r s * atomG g n r' s' = atomG g (m+n) (r+r') (s+s') := by
  simp only [atomG,pow_add]
  have e : (MvPolynomial.monomial (m+n) 1 : R5) =
      MvPolynomial.monomial m 1 * MvPolynomial.monomial n 1 := by
    rw [MvPolynomial.monomial_mul_monomial,one_mul]
  rw [e]
  ring

theorem Fits.termsG (hp : Fits P b j t h) {m : Exponent} (hm : m ∈ (rowMap P).support) :
    (m 0:ℤ)+m 1+m 2+m 3+m 4 ≤ b ∧ (m 1:ℤ)+2*m 2+3*m 3+4*m 4 ≤ j ∧
    (m 3:ℤ)+2*m 4 ≤ t ∧ (m 4:ℤ) ≤ h := by
  have hm' := MvPolynomial.support_map_subset polyToGeneric P hm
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

theorem Build.expandG (hp : Build p g P b j t h k) :
    rowMap P ∈ Submodule.span GenericField (fuelG p g b j t h k) := by
  induction hp with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | @plain V b j t h hx =>
    rw [MvPolynomial.as_sum (rowMap V)]
    apply Submodule.sum_mem
    intro m hm
    have hu := hx.termsG hm
    have hf : Fee p m 0 0 b j t h (2*h) := by
      exact show Fee p m 0 0 b j t h (2*h) from by
        simp only [Fee,Nat.cast_zero,zero_mul,add_zero]
        omega
    have hmem := Submodule.subset_span (R:=GenericField) (s:=fuelG p g b j t h (2*h))
      (a:=atomG g m 0 0) ⟨m,0,0,hf,rfl⟩
    simpa only [atomG,pow_zero,mul_one,MvPolynomial.smul_monomial,smul_eq_mul] using
      (Submodule.smul_mem _ ((rowMap V).coeff m) hmem)
  | small =>
    apply Submodule.subset_span
    exact ⟨0,1,0,by simp [Fee],by simp [atomG,MvPolynomial.monomial_zero']⟩
  | tiny =>
    apply Submodule.subset_span
    exact ⟨0,0,1,by simp [Fee],by simp [atomG,MvPolynomial.monomial_zero']⟩
  | add _ _ u v =>
    rw [map_add]
    exact Submodule.add_mem _ u v
  | mul _ _ u v =>
    rw [map_mul]
    have uv := Submodule.mul_mem_mul u v
    rw [Submodule.span_mul_span] at uv
    refine Submodule.span_mono ?_ uv
    rintro _ ⟨_,⟨m,r,s,hm,rfl⟩,_,⟨n,r',s',hn,rfl⟩,rfl⟩
    exact ⟨m+n,r+r',s+s',hm.add hn,atom_mulG _ _ _ _ _ _ _⟩
  | weaken _ _ _ _ _ _ u =>
    refine Submodule.span_mono ?_ u
    rintro _ ⟨m,r,s,hm,rfl⟩
    exact ⟨m,r,s,by unfold Fee at hm ⊢; omega,rfl⟩
theorem remove_sepG {m z : Exponent} {r s : ℕ} (hm : Fee p m (r+1) s b j t h k)
    (hz : z ∈ (rowMap (sep g)).support) (hs : Spec p g) (ht : m 4=0) (hk : 0 ≤ k) :
    Fee p (m+z) r s b j t h k := by
  have hh := hs.bounds.1.termsG hz
  simp only [Fee,Finsupp.add_apply,Nat.cast_succ,Nat.cast_add,add_mul,one_mul] at hm ⊢
  omega

theorem remove_graphG {m z : Exponent} {r s : ℕ}
    (hm : Fee p (m+Finsupp.single 4 1) (r+1) s b j t h k)
    (hz : z ∈ (rowMap (lower g)).support) (hs : Spec p g) :
    Fee p (m+z) r s b j t h k := by
  have hh := hs.bounds.2.termsG hz
  simp only [Fee,Finsupp.add_apply,Nat.cast_succ,Nat.cast_add,add_mul,one_mul] at hm ⊢
  simp [Finsupp.single_apply] at hm
  omega

theorem prod_auxG (D : Submodule GenericField R5) (g : Row 4)
    (m : Exponent) (r s : ℕ) (Q : R5) (hq : ∀ z ∈ Q.support, atomG g (m+z) r s ∈ D) :
    atomG g m r s * Q ∈ D := by
  have e : atomG g m r s * Q =
      ∑ z ∈ Q.support, Q.coeff z • atomG g (m+z) r s := by
    conv_lhs => rhs; rw [MvPolynomial.as_sum Q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro z _
    rw [atomG,atomG]
    have em : (MvPolynomial.monomial (m+z) 1 : R5) =
        MvPolynomial.monomial m 1 * MvPolynomial.monomial z 1 := by
      rw [MvPolynomial.monomial_mul_monomial,one_mul]
    rw [em,←smul_mul_assoc,←smul_mul_assoc,←mul_smul_comm]
    simp only [MvPolynomial.smul_monomial,smul_eq_mul,mul_one]
    ring
  rw [e]
  exact Submodule.sum_mem _ (fun z hz => Submodule.smul_mem _ _ (hq z hz))

theorem graph_relG (g : Row 4) (m : Exponent) (r s : ℕ) :
    (4:GenericField) • atomG g (m+Finsupp.single 4 1) (r+1) s =
    atomG g m r s * rowMap (rawGraph g) - atomG g m r s * rowMap (lower g) := by
  have ec : MvPolynomial.C (4:GenericField) = (4:R5) := by
    simpa only [Nat.cast_ofNat] using map_natCast (MvPolynomial.C : GenericField →+* R5) 4
  have en : polyToGeneric (4:Polynomial Geom) = (4:GenericField) := by
    simpa only [Nat.cast_ofNat] using map_natCast polyToGeneric 4
  have eg : rowMap (rawGraph g) = rowMap (lower g) +
      (4:R5) * rowMap (sep g) * MvPolynomial.X 4 := by
    unfold rawGraph lower sep
    simp only [map_add,map_mul,rowMap,MvPolynomial.map_X,MvPolynomial.map_C]
    rw [en,ec]; rfl
  rw [eg,Algebra.smul_def]
  change MvPolynomial.C (4:GenericField) * _ = _
  rw [ec]
  simp only [atomG, MvPolynomial.monomial_add_single,pow_succ]
  ring


end
end Jet91
