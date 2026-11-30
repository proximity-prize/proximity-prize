import ProximityPrize.SubmissionBinaryLower.SphericalHarmonic26407
import ProximityPrize.SubmissionBinaryLower.SphericalHarmonic36407
import ProximityPrize.SubmissionBinaryLower.SphericalHarmonic46407
import ProximityPrize.SubmissionBinaryLower.SphericalHarmonic56407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {I U : Type*} [Fintype I] [Fintype U]

noncomputable def dot (x y : I→ℝ) : ℝ := ∑ i,x i*y i
noncomputable def g2 (z : ℝ) : ℝ := z^2-1
noncomputable def g3 (d z : ℝ) : ℝ := z^3-3*d/(d+2)*z
noncomputable def g4 (d z : ℝ) : ℝ := z^4-6*d/(d+4)*z^2+3*d^2/((d+4)*(d+2))
noncomputable def g5 (d z : ℝ) : ℝ := z^5-10*d/(d+6)*z^3+15*d^2/((d+6)*(d+4))*z
noncomputable def lpPolynomial (z : ℝ) : ℝ := (z-33/20)*z^2*(z+17/10)^2

theorem scaledMoments (x : U→I→ℝ) (unit : ∀ u,dot (x u) (x u)=1)
    (q : ℝ) (qp : 0≤q) (q2 : q^2=Fintype.card I) (dp : (0:ℝ)<Fintype.card I) :
    let d : ℝ := Fintype.card I
    let z (u v : U) := q*dot (x u) (x v)
    (0≤∑ u,∑ v,z u v) ∧ (0≤∑ u,∑ v,g2 (z u v)) ∧
    (0≤∑ u,∑ v,g3 d (z u v)) ∧ (0≤∑ u,∑ v,g4 d (z u v)) ∧
    (0≤∑ u,∑ v,g5 d (z u v)) := by
  let d : ℝ := Fintype.card I
  let z (u v : U) := q*dot (x u) (x v)
  change (0≤∑ u,∑ v,z u v) ∧ (0≤∑ u,∑ v,g2 (z u v)) ∧
    (0≤∑ u,∑ v,g3 d (z u v)) ∧ (0≤∑ u,∑ v,g4 d (z u v)) ∧
    (0≤∑ u,∑ v,g5 d (z u v))
  have q3 : q^3=q*d := by rw [pow_succ,q2]; ring
  have q4 : q^4=d^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,q2]
  have q5 : q^5=q*d^2 := by rw [pow_succ,q4]; ring
  have he1 (u v : U) : z u v=q*tensorDot (pure 1 (x u)) (pure 1 (x v)) := by
    rw [pure_dot,pow_one]
    rfl
  have he2 (u v : U) : g2 (z u v)=q^2*tensorDot (H2 (x u)) (H2 (x v)) := by
    rw [kernel2 _ _ (unit u) (unit v)]
    unfold z g2 dot
    rw [mul_pow,q2]
    field_simp
    <;> ring
  have he3 (u v : U) : g3 d (z u v)=q^3*tensorDot (H3 (x u)) (H3 (x v)) := by
    rw [kernel3 _ _ (unit u) (unit v)]
    unfold z g3 dot
    rw [mul_pow,q3]
    ring
  have he4 (u v : U) : g4 d (z u v)=q^4*tensorDot (H4 (x u)) (H4 (x v)) := by
    rw [kernel4 _ _ (unit u) (unit v)]
    unfold z g4 dot
    rw [mul_pow,mul_pow,q4,q2]
    ring
  have he5 (u v : U) : g5 d (z u v)=q^5*tensorDot (H5 (x u)) (H5 (x v)) := by
    rw [kernel5 _ _ (unit u) (unit v)]
    unfold z g5 dot
    rw [mul_pow,mul_pow,q5,q3]
    ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp_rw [he1,←Finset.mul_sum]
    exact mul_nonneg qp (gram_nonnegative (fun u => pure 1 (x u)))
  · simp_rw [he2,←Finset.mul_sum]
    exact mul_nonneg (pow_nonneg qp _) (gram_nonnegative (fun u => H2 (x u)))
  · simp_rw [he3,←Finset.mul_sum]
    exact mul_nonneg (pow_nonneg qp _) (gram_nonnegative (fun u => H3 (x u)))
  · simp_rw [he4,←Finset.mul_sum]
    exact mul_nonneg (pow_nonneg qp _) (gram_nonnegative (fun u => H4 (x u)))
  · simp_rw [he5,←Finset.mul_sum]
    exact mul_nonneg (pow_nonneg qp _) (gram_nonnegative (fun u => H5 (x u)))

private noncomputable def c4 : ℝ := 7/4
private noncomputable def c3 (d : ℝ) : ℝ := -(68/25)+10*d/(d+6)
private noncomputable def c2 (d : ℝ) : ℝ := -(9537/2000)+c4*(6*d/(d+4))
private noncomputable def c1 (d : ℝ) : ℝ := c3 d*(3*d/(d+2))-15*d^2/((d+6)*(d+4))
private noncomputable def c0 (d : ℝ) : ℝ := c2 d-c4*(3*d^2/((d+4)*(d+2)))

private theorem lp_expansion (d z : ℝ) :
    lpPolynomial z=g5 d z+c4*g4 d z+c3 d*g3 d z+c2 d*g2 z+c1 d*z+c0 d := by
  unfold lpPolynomial g2 g3 g4 g5 c0 c1 c2 c3 c4
  ring

private theorem lp_coeffs (d : ℝ) (large : 2097152≤d) :
    0≤c4 ∧ 0≤c3 d ∧ 0≤c2 d ∧ 0≤c1 d ∧ (12:ℝ)/25≤c0 d := by
  have rat (i : ℝ) (i0 : 0 ≤ i) (hi : i≤6) :
      (999997:ℝ)/1000000≤d/(d+i) ∧ d/(d+i)≤1 := by
    have pos : 0<d+i := by linarith
    constructor
    · apply (le_div_iff₀ pos).mpr
      linarith
    · apply (div_le_iff₀ pos).mpr
      linarith
  have r2 := rat 2 (by norm_num) (by norm_num)
  have r4 := rat 4 (by norm_num) (by norm_num)
  have r6 := rat 6 (by norm_num) (by norm_num)
  have phys (a b : ℝ) (p : a≤1) (q : b≤1) (bn : 0≤b) : a*b≤1 :=
    (mul_le_mul_of_nonneg_right p bn).trans (by simpa using q)
  have c3lo : (727:ℝ)/100≤c3 d := by
    unfold c3
    rw [mul_div_assoc]
    linarith [r6.1]
  have c2lo : (5731:ℝ)/1000≤c2 d := by
    unfold c2 c4
    rw [mul_div_assoc]
    linarith [r4.1]
  have e (a b : ℝ) : d^2/((d+a)*(d+b))=(d/(d+a))*(d/(d+b)) := by
    rw [div_mul_div_comm,pow_two]
  have h64 : d^2/((d+6)*(d+4))≤1 := by
    rw [e]
    exact phys _ _ r6.2 r4.2 (by linarith [r4.1])
  have h42 : d^2/((d+4)*(d+2))≤1 := by
    rw [e]
    exact phys _ _ r4.2 r2.2 (by linarith [r2.1])
  refine ⟨by norm_num [c4],by linarith,by linarith,?_,?_⟩
  · unfold c1
    rw [mul_div_assoc, mul_div_assoc]
    have lower : (727:ℝ)/100*(3*(999:ℝ)/1000)≤c3 d*(3*(d/(d+2))) := by
      apply mul_le_mul c3lo (by linarith [r2.1]) (by norm_num) (by linarith)
    linarith
  · unfold c0 c4
    rw [mul_div_assoc]
    linarith

private theorem lp_diag (q B : ℝ) (qlo : (33:ℝ)/20≤q) (qhi : q+17/10≤B) :
    lpPolynomial q≤B^5 := by
  unfold lpPolynomial
  have q0 : 0≤q := by linarith
  have B0 : 0≤B := by linarith
  have h₁ : q-33/20≤B := by linarith
  have h₂ : q^2≤B^2 := pow_le_pow_left₀ q0 (by linarith) 2
  have h₃ : (q+17/10)^2≤B^2 := pow_le_pow_left₀ (by linarith) qhi 2
  have a := mul_le_mul h₁ h₂ (sq_nonneg _) B0
  have b := mul_le_mul a h₃ (sq_nonneg _) (mul_nonneg B0 (sq_nonneg B))
  exact b.trans_eq (by ring)

private theorem sphere_bound_of_diag (x : U→I→ℝ) (unit : ∀ u,dot (x u) (x u)=1)
    (large : 2097152≤Fintype.card I) (B : ℝ)
    (diag : Real.sqrt (Fintype.card I)+17/10≤B)
    (pair : ∀ u v,u≠v → Real.sqrt (Fintype.card I)*dot (x u) (x v)≤33/20)
    (cap : ℕ) (priceCap : B^5/(12/25:ℝ)≤cap) : Fintype.card U≤cap := by
  let d : ℝ := Fintype.card I
  let q := Real.sqrt d
  let z (u v : U) := q*dot (x u) (x v)
  have dl : (2097152:ℝ)≤d := by dsimp only [d]; exact_mod_cast large
  have dp : 0<d := by linarith
  have qp : 0≤q := Real.sqrt_nonneg _
  have q2 : q^2=d := Real.sq_sqrt dp.le
  have qlo : (33:ℝ)/20≤q := by nlinarith
  obtain ⟨a1,a2,a3,a4,a5⟩ := scaledMoments x unit q qp q2 dp
  obtain ⟨b4,b3,b2,b1,b0⟩ := lp_coeffs d dl
  have lower : c0 d*(Fintype.card U:ℝ)^2≤∑ u,∑ v,lpPolynomial (z u v) := by
    simp_rw [lp_expansion d,Finset.sum_add_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have m1 := mul_nonneg b1 a1
    have m2 := mul_nonneg b2 a2
    have m3 := mul_nonneg b3 a3
    have m4 := mul_nonneg b4 a4
    nlinarith [a5]
  have row (u : U) : (∑ v,lpPolynomial (z u v))≤B^5 := by
    calc
      _ ≤ ∑ v : U,if v=u then B^5 else 0 := by
        apply Finset.sum_le_sum
        intro v _
        by_cases h : v=u
        · subst v
          simpa [z,unit u] using lp_diag q B qlo diag
        · rw [if_neg h]
          unfold lpPolynomial
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pair _ _ (Ne.symm h))) (sq_nonneg _))
            (sq_nonneg _)
      _ = _ := by simp
  have up : (∑ u,∑ v,lpPolynomial (z u v))≤(Fintype.card U:ℝ)*B^5 := by
    exact (Finset.sum_le_sum fun u _ => row u).trans_eq (by simp)
  by_cases hU : Fintype.card U=0
  · simp [hU]
  have lp := lower.trans up
  have count : (0:ℝ)<Fintype.card U := by exact_mod_cast Nat.pos_of_ne_zero hU
  have hmul : (Fintype.card U:ℝ)*(c0 d*Fintype.card U)≤(Fintype.card U:ℝ)*B^5 := by
    simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using lp
  have linear := (mul_le_mul_iff_right₀ count).mp hmul
  have price : (12:ℝ)/25*Fintype.card U≤B^5 :=
    (mul_le_mul_of_nonneg_right b0 count.le).trans linear
  have exactBound : (Fintype.card U:ℝ)≤cap := by
    calc
      _ ≤ B^5/(12/25:ℝ) := (le_div_iff₀ (by norm_num : (0:ℝ)<12/25)).mpr (by rwa [mul_comm])
      _ ≤ _ := priceCap
  exact_mod_cast exactBound

/-- The original degree-five bound at the exterior cutoff dimensions. -/
theorem finiteSphere_bound (x : U→I→ℝ) (unit : ∀ u,dot (x u) (x u)=1)
    (large : 2097152≤Fintype.card I) (small : Fintype.card I≤2364278)
    (pair : ∀ u v,u≠v → Real.sqrt (Fintype.card I)*dot (x u) (x v)≤33/20) :
    Fintype.card U≤19248242894222223 := by
  apply sphere_bound_of_diag x unit large 1540 _ pair _ (by norm_num)
  have dh : (Fintype.card I:ℝ)≤2364278 := by exact_mod_cast small
  have q0 := Real.sqrt_nonneg (Fintype.card I:ℝ)
  have q2 := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))
  nlinarith

/-- The same upper overlap cutoff works for the larger weighted-prefix
ambient dimension using the stronger constant harmonic coefficient. -/
theorem finiteSphere_prefix_bound (x : U→I→ℝ) (unit : ∀ u,dot (x u) (x u)=1)
    (large : 2097152≤Fintype.card I) (small : Fintype.card I≤2421021)
    (pair : ∀ u v,u≠v → Real.sqrt (Fintype.card I)*dot (x u) (x v)≤33/20) :
    Fintype.card U≤19124761562659934 := by
  apply sphere_bound_of_diag x unit large 1558 _ pair _ (by norm_num)
  have dh : (Fintype.card I:ℝ)≤2421021 := by exact_mod_cast small
  have q0 := Real.sqrt_nonneg (Fintype.card I:ℝ)
  have q2 := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))
  nlinarith

end ProximityPrize.SubmissionBinaryLower.B6407SphericalTensor
