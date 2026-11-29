import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407UniformEscape
open Polynomial B6401Params B6407Table4Common
open B6401KerDOrders
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index




private noncomputable def shifted (p c b : K[X]) (x y : K) : K[X] := b+C x*c+C y*p

/-- The shifted syzygy identity does not require a nonzero witness evaluation. -/
private theorem shifted_syzygy (D : KerD45Data) (p c b : K[X])
    (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) (x y : K) (j : Fin 3) :
    p*D.A0sh y j+c*D.A1sh x y j+shifted p c b x y*D.Bsh y j=0 := by
  have h0 := syz 0; have h1 := syz 1; have h2 := syz 2
  fin_cases j
  · simp only [KerD45Data.A0sh,KerD45Data.A1sh,KerD45Data.Bsh,shifted,Fin.val_zero]
    have hz1 := CharTwo.add_self_eq_zero (C y*p*(D.Bj 0+C (y^2)*D.Bj 1+C (y^4)*D.Bj 2))
    have hz2 := CharTwo.add_self_eq_zero (C x*c*(D.Bj 0+C (y^2)*D.Bj 1+C (y^4)*D.Bj 2))
    linear_combination h0+C (y^2)*h1+C (y^4)*h2+hz1+hz2
  · simp only [KerD45Data.A0sh,KerD45Data.A1sh,KerD45Data.Bsh,shifted,Fin.val_one]
    have hz1 := CharTwo.add_self_eq_zero (C y*p*D.Bj 1)
    have hz2 := CharTwo.add_self_eq_zero (C x*c*D.Bj 1)
    linear_combination h1+hz1+hz2
  · simp only [KerD45Data.A0sh,KerD45Data.A1sh,KerD45Data.Bsh,shifted,Fin.val_two]
    have hz1 := CharTwo.add_self_eq_zero (C y*p*D.Bj 2)
    have hz2 := CharTwo.add_self_eq_zero (C x*c*D.Bj 2)
    linear_combination h2+hz1+hz2

private theorem res_at_miss (D : KerD45Data) (p c b : K[X])
    (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0)
    (i : I) (h : (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0) :
    (X-C (BinaryIRSProfile.domain i))^KerD45Data.resOrdU1 (D.k i) ∣ D.ResY := by
  simpa only [one_ne_zero,↓reduceIte] using D.pow_dvd_ResY_general i 1 (by decide) (by
    intro j
    have hc : IsCoprime ((X-C (BinaryIRSProfile.domain i^2))^(D.k i-j.val))
        (shifted p c b (BinaryIRSProfile.domain i) (D.y i)) := by
      apply IsCoprime.pow_left
      exact (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp h)
    have exactDvd : (X-C (BinaryIRSProfile.domain i^2))^(D.k i-j.val) ∣
        shifted p c b (BinaryIRSProfile.domain i) (D.y i)*D.Bsh (D.y i) j := by
      have hsyz := shifted_syzygy D p c b syz (BinaryIRSProfile.domain i) (D.y i) j
      have eq : shifted p c b (BinaryIRSProfile.domain i) (D.y i)*D.Bsh (D.y i) j =
          p*D.A0sh (D.y i) j+c*D.A1sh (BinaryIRSProfile.domain i) (D.y i) j := by
        have hsum := CharTwo.add_self_eq_zero (shifted p c b (BinaryIRSProfile.domain i) (D.y i)*D.Bsh (D.y i) j)
        linear_combination hsum-hsyz
      rw [eq]
      exact dvd_add (dvd_mul_of_dvd_right (D.local_shifted_ords i j).1 p)
        (dvd_mul_of_dvd_right (D.local_shifted_ords i j).2.1 c)
    simpa only [Nat.sub_self,Nat.sub_zero] using hc.dvd_of_dvd_mul_left exactDvd)

private theorem p_nonzero_at (D : KerD45Data) (p c b : K[X])
    (coprime : ∀ d : K[X],d∣p → d∣c → d∣b → IsUnit d)
    (escape : p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0) (x : K) :
    p.eval (x^2)≠0 := by
  have deriv := congrArg Polynomial.derivative escape
  simp only [derivative_add,derivative_mul,derivative_comp_X_sq_char2,zero_mul,zero_add,
    derivative_X,one_mul,mul_zero,add_zero,derivative_zero] at deriv
  intro hp
  have c0 := congrArg (Polynomial.eval x) deriv
  simp only [eval_add,eval_mul,eval_comp,eval_pow,eval_X,eval_zero,hp,zero_mul,zero_add] at c0
  have b0 := congrArg (Polynomial.eval x) escape
  simp only [eval_add,eval_mul,eval_comp,eval_pow,eval_X,eval_zero,hp,zero_mul,zero_add,c0,mul_zero,add_zero] at b0
  exact (not_isUnit_X_sub_C (x^2)) (coprime _ (dvd_iff_isRoot.mpr hp) (dvd_iff_isRoot.mpr c0) (dvd_iff_isRoot.mpr b0))

private theorem nonzero_shifted_of_miss (D : KerD45Data) (p c b : K[X])
    (coprime : ∀ d : K[X],d∣p → d∣c → d∣b → IsUnit d)
    (escape : p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0)
    (i : I) (miss : D.P.eval (BinaryIRSProfile.domain i)≠D.y i) :
    (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0 := by
  let x := BinaryIRSProfile.domain i
  have p0 := p_nonzero_at D p c b coprime escape x
  have use := congrArg (Polynomial.eval x) escape
  simp only [eval_add,eval_mul,eval_comp,eval_pow,eval_X,eval_zero] at use
  intro hz
  change (shifted p c b x (D.y i)).eval (x^2)=0 at hz
  simp only [shifted,eval_add,eval_mul,eval_C] at hz
  have eq : p.eval (x^2)*(D.P.eval x-D.y i)=0 := by linear_combination use-hz
  exact miss (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left p0))

private theorem fit_dvd (D : KerD45Data) (i : I)
    (hit : D.P.eval (BinaryIRSProfile.domain i)=D.y i) :
    (X - C (BinaryIRSProfile.domain i)) ^ (2 * D.k i - 1) ∣ D.f1.eval D.P := by
  set x0 := BinaryIRSProfile.domain i
  set y0 := D.y i
  have hP0 : D.P.eval x0 = y0 := hit
  have ⟨_, hm1⟩ := D.local_biMult_f0_f1 i
  apply pow_dvd_of_shift_coeff_zero _ x0 _
  have hsh : (D.f1.eval D.P).comp (C x0 + X) =
      (shiftBi x0 y0 D.f1).eval (D.P.comp (C x0 + X) - C y0) := by
    unfold shiftBi
    rw [Polynomial.eval_comp, eval_add, eval_C, eval_X, add_sub_cancel]
    exact (Polynomial.eval_map_apply (f := Polynomial.compRingHom (C x0 + X)) (x := D.P) (p := D.f1)).symm
  rw [hsh]
  have hPsh_dvd : X ∣ (D.P.comp (C x0 + X) - C y0) := by
    rw [X_dvd_iff, coeff_sub, coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_C, eval_X, add_zero,
      coeff_C_zero, hP0, sub_self]
  set Q := D.P.comp (C x0 + X) - C y0
  have hdvd_tot : X ^ (2 * D.k i - 1) ∣ (shiftBi x0 y0 D.f1).eval Q := by
    rw [eval_eq_sum_range]
    apply Finset.dvd_sum; intro j _
    have hcj : X ^ (2 * D.k i - 1 - j) ∣ (shiftBi x0 y0 D.f1).coeff j := by
      simpa only [one_mul] using (biMultGE_iff_weightedOrdGE_one x0 y0 D.f1 (2 * D.k i - 1)).mp hm1 j
    have hQj : X ^ j ∣ Q ^ j := pow_dvd_pow_of_dvd hPsh_dvd j
    exact (pow_dvd_pow X (show 2 * D.k i - 1 ≤ (2 * D.k i - 1 - j) + j by omega)).trans
      (by rw [pow_add]; exact mul_dvd_mul hcj hQj)
  exact X_pow_dvd_iff.mp hdvd_tot

private theorem sum_exponents {E : Type*} [DecidableEq E] (J U : Finset E) (sub : U⊆J) :
    (∑ i∈J,if i∈U then (11:ℕ) else 16)+5*U.card=16*J.card := by
  have e : J.filter (·∈U)=U := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
  have five : (∑ i∈J,if i∈U then (5:ℕ) else 0)=5*U.card := by
    rw [←Finset.sum_filter,e]
    simp [Nat.mul_comm]
  rw [←five,←Finset.sum_add_distrib]
  trans ∑ _ ∈ J,(16:ℕ)
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : i∈U <;> simp [h]
  · simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

private theorem const_bound {E : Type*} [DecidableEq E] (axis : E ↪ K) (U : Finset E)
    (P : K[X]) (hn : P≠0) (h : ∀ i∈U,(X-C (axis i))^3∣P) :
    3*U.card≤P.natDegree := by
  have bound := sum_ord_le_natDegree_of_dvd U axis axis.injective P hn (fun _ => 3) h
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm 3] using bound

/-- Escape has a stronger affine weight bound obtained by summing only over order-two sites. -/
theorem escape_affine (D : KerD45Data) (escape : EscapeUZero D) :
    48*D.n2+80*wY≤32*D.W_F+20 := by
  classical
  obtain ⟨p,c,b,_,coprime,syz,ident⟩ := escape
  let J : Finset I := Finset.univ.filter fun i => D.k i=2
  let U : Finset I := J.filter fun i => D.P.eval (BinaryIRSProfile.domain i)=D.y i
  have jcard : J.card=D.n2 := by unfold J KerD45Data.n2; rfl
  have order (i : I) (hi : i∈J) : D.k i=2 := (Finset.mem_filter.mp hi).2
  have sub : U⊆J := Finset.filter_subset _ _
  have agree (i : I) (hi : i∈U) : D.P.eval (BinaryIRSProfile.domain i)=D.y i :=
    (Finset.mem_filter.mp hi).2
  have orders (i : I) (hi : i∈U) : (X-C (BinaryIRSProfile.domain i))^3 ∣ D.f1.eval D.P := by
    have e : 2*D.k i-1=3 := by rw [order i (sub hi)] <;> decide
    simpa only [e] using fit_dvd D i (agree i hi)
  have fitBound : 3*U.card≤D.W_F-wY+1 :=
    (const_bound BinaryIRSProfile.domain U (D.f1.eval D.P) D.f1_eval_P_ne_zero orders).trans D.natDegree_f1_eval_P_le
  have rdvd (i : I) (hi : i∈J) :
      (X-C (BinaryIRSProfile.domain i))^(if i∈U then 11 else 16) ∣ D.ResY := by
    by_cases h : i∈U
    · rw [if_pos h]
      have e : KerD45Data.resOrdU0 (D.k i)=11 := by rw [order i hi] <;> decide
      simpa only [e] using D.pow_dvd_ResY_U0 i
    · have hm : D.P.eval (BinaryIRSProfile.domain i)≠D.y i := fun e => h (Finset.mem_filter.mpr ⟨hi,e⟩)
      have w := res_at_miss D p c b syz i (nonzero_shifted_of_miss D p c b coprime ident i hm)
      rw [if_neg h]
      have e : KerD45Data.resOrdU1 (D.k i)=16 := by rw [order i hi] <;> decide
      simpa only [e] using w
  have rBound : (∑ i∈J,if i∈U then (11:ℕ) else 16)≤9*D.W_F-25*wY+5 :=
    (sum_ord_le_natDegree_of_dvd J BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
      D.ResY D.ResY_ne_zero (fun i => if i∈U then 11 else 16) rdvd).trans D.natDegree_ResY_le
  have sum := sum_exponents J U sub
  rw [jcard] at sum
  have wlo := D.hWF_lo
  have w : wY=1048575 := rfl
  omega

theorem escape_weight (D : KerD45Data) (uniform : D.n2=N) (escape : EscapeUZero D) :
    5767165≤D.W_F := by
  have b := escape_affine D escape
  rw [uniform] at b
  change 48*2097152+80*1048575≤32*D.W_F+20 at b
  omega

end ProximityPrize.SubmissionBinaryLower.B6407UniformEscape
