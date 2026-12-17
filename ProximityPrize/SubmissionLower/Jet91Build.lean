import ProximityPrize.SubmissionLower.Jet91Flow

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
local notation "W" => MvPolynomial.weightedTotalDegree

private theorem coord_deriv (P : Row 5) (m : Exponent) :
    (coefficientDerivative5 P).coeff m = derivative (P.coeff m) := by
  classical
  rw [coefficientDerivative5,MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]

private theorem coord_add (P Q : Row 5) :
    coefficientDerivative5 (P+Q) = coefficientDerivative5 P + coefficientDerivative5 Q := by
  ext m
  simp only [coord_deriv,MvPolynomial.coeff_add,map_add]

private theorem coord_mul (P Q : Row 5) :
    coefficientDerivative5 (P*Q) = coefficientDerivative5 P*Q + P*coefficientDerivative5 Q := by
  ext m
  simp only [coord_deriv,MvPolynomial.coeff_add,MvPolynomial.coeff_mul,map_sum,
    Polynomial.derivative_mul,Finset.sum_add_distrib]

private theorem fixed_add (P Q : Row 5) :
    fixedFlow (P+Q) = fixedFlow P + fixedFlow Q := by
  simp only [fixedFlow,coord_add,map_add,mul_add,Finset.sum_add_distrib]
  ring

private theorem fixed_mul (P Q : Row 5) :
    fixedFlow (P*Q) = fixedFlow P*Q + P*fixedFlow Q := by
  have hh (A : Row 5) (i : Fin 5) : A * MvPolynomial.pderiv i (P*Q) =
      (A * MvPolynomial.pderiv i P)*Q + P*(A * MvPolynomial.pderiv i Q) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  simp only [fixedFlow,coord_mul,hh,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
  ring

private theorem slow_eq (P : Row 5) :
    fixedFlow P = tailFlow P +
      MvPolynomial.C (Polynomial.C (4:Geom)) * MvPolynomial.X (4 : Fin 5) * MvPolynomial.pderiv 3 P := by
  unfold fixedFlow tailFlow
  rw [add_assoc, ←Finset.sum_erase_add _ _ (Finset.mem_univ (3:Fin 4))]
  simp

inductive Build (p : Shape) (g : Row 4) : Row 5 → ℤ → ℤ → ℤ → ℤ → ℤ → Prop
 | zero (b j t h k : ℤ) : Build p g 0 b j t h k
 | plain {P b j t h} (hp : Fits P b j t h) : Build p g P b j t h (2*h)
 | small : Build p g (sep g) ((p.b : ℤ)-1) ((p.j : ℤ)-3) ((p.t : ℤ)-1) 0 (-2)
 | tiny : Build p g (second g) ((p.b : ℤ)-2) ((p.j : ℤ)-6) ((p.t : ℤ)-2) 0 (-1)
 | add {P Q b j t h k} (hp : Build p g P b j t h k) (hq : Build p g Q b j t h k) :
    Build p g (P+Q) b j t h k
 | mul {P Q b j t h k b' j' t' h' k'} (hp : Build p g P b j t h k)
    (hq : Build p g Q b' j' t' h' k') :
    Build p g (P*Q) (b+b') (j+j') (t+t') (h+h') (k+k')
 | weaken {P b j t h k b' j' t' h' k'} (hp : Build p g P b j t h k)
    (eb : b≤b') (ej : j≤j') (et : t≤t') (eh : h≤h') (ek : k≤k') :
    Build p g P b' j' t' h' k'

variable {p : Shape} {g : Row 4} {P Q : Row 5} {b j t h k : ℤ}

theorem Build.const (a : Polynomial Geom) : Build p g (MvPolynomial.C a) 0 0 0 0 0 := by
  apply Build.plain (h:=0)
  simp [Fits]

theorem Build.var (i : Fin 5) :
    Build p g (MvPolynomial.X i) 1 i.val (topWeight i) (fifthWeight i) (2*fifthWeight i) := by
  apply Build.plain
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast var_bound 1 i
  · exact_mod_cast var_bound Fin.val i
  · exact_mod_cast var_bound topWeight i
  · exact_mod_cast var_bound fifthWeight i

theorem Build.cmul (hp : Build p g P b j t h k) (a : Polynomial Geom) :
    Build p g (MvPolynomial.C a * P) b j t h k := by
  simpa only [zero_add] using (Build.const a).mul hp

theorem Build.sub (hp : Build p g P b j t h k) (hq : Build p g Q b j t h k) :
    Build p g (P-Q) b j t h k := by
  have hx := hp.add (hq.cmul (-1))
  have he : MvPolynomial.C (-1 : Polynomial Geom)*Q = -Q := by rw [map_neg,map_one]; ring
  rw [he,←sub_eq_add_neg] at hx
  exact hx

theorem Spec.fits_second (hs : Spec p g) :
    Fits (second g) ((p.b : ℤ)-2) ((p.j : ℤ)-6) ((p.t : ℤ)-2) 0 := by
  by_cases hn : MvPolynomial.pderiv 3 (sep g) = 0
  · have := hs.hb
    have := hs.hj
    have := hs.ht
    simp [second,hn,Fits,MvPolynomial.weightedTotalDegree]
    omega
  · have hh := hs.bounds.1.dir hn
    simp only [Fits,show (3:Fin 5).val = 3 by decide,
      show topWeight 3 = 1 by decide,show fifthWeight 3 = 0 by decide] at hh
    unfold Fits second
    omega

theorem Build.flow (hp : Build p g P b j t h k) (hs : Spec p g) :
    Build p g (fixedFlow P) b (j+1) (t+1) (h+1) (k+3) := by
  induction hp with
  | zero =>
    have he : fixedFlow 0 = 0 := by simp [fixedFlow,coefficientDerivative5]
    rw [he]; apply Build.zero
  | plain hx => exact (Build.plain hx.flow).weaken le_rfl le_rfl le_rfl le_rfl (by omega)
  | small =>
    rw [slow_eq]
    apply Build.add
    · exact (Build.plain hs.bounds.1.tail).weaken le_rfl le_rfl le_rfl (by decide) (by decide)
    · rw [mul_assoc]
      have hv := (Build.var (p:=p) (g:=g) 4).mul Build.tiny
      rw [show (4:Fin 5).val = 4 by decide, show topWeight 4 = 2 by decide,
        show fifthWeight 4 = 1 by decide] at hv
      apply Build.cmul
      exact hv.weaken (by omega) (by omega) (by omega) (by omega) (by omega)
  | tiny =>
    exact (Build.plain hs.fits_second.flow).weaken le_rfl le_rfl le_rfl le_rfl (by decide)
  | add _ _ u v => rw [fixed_add]; exact u.add v
  | mul hx hy u v =>
    rw [fixed_mul]
    exact ((u.mul hy).weaken (by omega) (by omega) (by omega) (by omega) (by omega)).add
      ((hx.mul v).weaken (by omega) (by omega) (by omega) (by omega) (by omega))
  | weaken _ _ _ _ _ _ u => exact u.weaken (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem nofour (hp : Fits P b j t 0) : MvPolynomial.pderiv 4 P = 0 := by
  by_contra hn
  have hh := hp.dir hn
  rw [show fifthWeight 4 = 1 by decide] at hh
  unfold Fits at hh
  omega

theorem Build.dir (hp : Build p g P b j t h k) (hs : Spec p g) :
    Build p g (MvPolynomial.pderiv 4 P) (b-1) (j-4) (t-2) (h-1) (k-2) := by
  induction hp with
  | zero => rw [map_zero]; apply Build.zero
  | @plain V _ _ _ _ hx =>
    by_cases hn : MvPolynomial.pderiv 4 V = 0
    · rw [hn]; apply Build.zero
    have hh := hx.dir hn
    rw [show (4:Fin 5).val = 4 by decide, show topWeight 4 = 2 by decide,
        show fifthWeight 4 = 1 by decide] at hh
    exact (Build.plain hh).weaken le_rfl (by omega) (by omega) (by omega) (by omega)
  | small => rw [nofour hs.bounds.1]; apply Build.zero
  | tiny => rw [nofour hs.fits_second]; apply Build.zero
  | add _ _ u v => rw [map_add]; exact u.add v
  | mul hx hy u v =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact ((hx.mul v).weaken (by omega) (by omega) (by omega) (by omega) (by omega)).add
      ((hy.mul u).weaken (by omega) (by omega) (by omega) (by omega) (by omega))
  | weaken _ _ _ _ _ _ u => exact u.weaken (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Build.raw (hs : Spec p g) :
    Build p g (rawGraph g) p.b ((p.j : ℤ)+1) ((p.t : ℤ)+1) 1 0 := by
  unfold rawGraph
  apply Build.add
  · exact (Build.plain hs.bounds.2).weaken le_rfl le_rfl le_rfl (by decide) (by decide)
  · rw [mul_assoc]
    have hv := (Build.small (p:=p) (g:=g)).mul (Build.var 4)
    rw [show (4:Fin 5).val = 4 by decide, show topWeight 4 = 2 by decide,
        show fifthWeight 4 = 1 by decide] at hv
    apply Build.cmul
    exact hv.weaken (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Build.step (hp : Build p g P b j t h k) (hs : Spec p g) (n : ℕ) :
    Build p g (sep g*fixedFlow P + fifthFlow g*MvPolynomial.pderiv (Fin.last 4) P -
      (n:Row 5)*fixedFlow (sep g)*P) (b+(p.b:ℤ)-1) (j+(p.j:ℤ)-2) (t+p.t) (h+1) (k+1) := by
  apply Build.sub
  · apply Build.add
    · exact (Build.small.mul (hp.flow hs)).weaken (by omega) (by omega) (by omega) (by omega) (by omega)
    · have hF := ((Build.raw hs).flow hs).cmul (Polynomial.C (-(4 : Geom)⁻¹))
      exact (hF.mul (hp.dir hs)).weaken (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hs' := (Build.small.flow hs).cmul (n : Polynomial Geom)
    rw [map_natCast] at hs'
    exact (hs'.mul hp).weaken (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Build.num (hs : Spec p g) (n : ℕ) :
    Build p g (K1_13_6_2_2.numerator g n) (1+n*((p.b:ℤ)-1)) (4+n*((p.j:ℤ)-2))
      (2+n*(p.t:ℤ)) (1+n) (2+n) := by
  induction n with
  | zero =>
    rw [K1_13_6_2_2.numerator]
    apply Build.cmul
    have hv := Build.var (p:=p) (g:=g) 4
    rw [show (4:Fin 5).val = 4 by decide, show topWeight 4 = 2 by decide,
        show fifthWeight 4 = 1 by decide] at hv
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact hv.weaken (by omega) (by omega) (by omega) (by omega) (by omega)
  | succ n ih =>
    rw [K1_13_6_2_2.numerator]
    simp only [Nat.cast_succ,add_mul,one_mul]
    exact (ih.step hs n).weaken (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Build.den (p : Shape) (g : Row 4) (n : ℕ) :
    Build p g (K1_13_6_2_2.denominator g n) (n*((p.b:ℤ)-1)) (n*((p.j:ℤ)-3))
      (n*((p.t:ℤ)-1)) 0 (n*(-2:ℤ)) := by
  unfold K1_13_6_2_2.denominator
  induction n with
  | zero =>
    simpa using Build.const (p:=p) (g:=g) (1:Polynomial Geom)
  | succ n ih =>
    rw [pow_succ]
    simp only [Nat.cast_succ,add_mul,one_mul]
    exact (ih.mul Build.small).weaken (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Build.pad (hs : Spec p g) (n i : ℕ) (hi : i ≤ n+4) :
    Build p g (padded g n i) (1+n*((p.b:ℤ)-1)) (4+n*((p.j:ℤ)-2))
      (2+n*(p.t:ℤ)) (1+n) (2+n) := by
  unfold padded
  split_ifs with h
  · rw [lift4,MvPolynomial.rename_X]
    have hv := Build.var (p:=p) (g:=g) (Fin.castSucc ⟨i,h⟩)
    have ht : topWeight (Fin.castSucc (⟨i,h⟩:Fin 4)) ≤ 1 := by
      generalize (⟨i,h⟩:Fin 4) = v
      fin_cases v <;> decide
    rw [Fin.val_castSucc, show fifthWeight (Fin.castSucc (⟨i,h⟩:Fin 4)) = 0 by
      generalize (⟨i,h⟩:Fin 4) = v
      fin_cases v <;> decide] at hv
    have hm := (hv.cmul (Polynomial.C (i.factorial:Geom))).mul (Build.den p g n)
    simp only [mul_sub,mul_one] at hm ⊢
    exact hm.weaken (by omega) (by omega) (by omega) (by omega) (by omega)
  · let d := i-4
    have hd : d ≤ n := by unfold d;omega
    have hm := (Build.num hs d).mul (Build.den p g (n-d))
    rw [Nat.cast_sub hd] at hm
    simp only [mul_sub,sub_mul,mul_one] at hm ⊢
    exact hm.weaken (by omega) (by omega) (by omega) (by omega) (by omega)

end

end Jet91
