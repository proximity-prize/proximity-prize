import ProximityPrize.SubmissionBinaryLower.NativePlaceParity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]

private theorem terminal_derivative_square (p : F[X]) : (p^2).derivative=0 := by
  rw [pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _

private theorem terminal_poly_square (p : F[X]) (pd : p.derivative=0) :
    ∃ q : F[X],p=q^2 := by
  obtain ⟨a,b,h⟩ := polynomial_square_parity p
  rw [h,derivative_add,terminal_derivative_square,derivative_mul,derivative_X,terminal_derivative_square,
    one_mul,mul_zero,add_zero,zero_add] at pd
  use a
  rw [h,pd,mul_zero,add_zero]

private theorem derivative_divisible_at_even_contact (p q : F[X]) (x : F) (b : ℕ)
    (congruent : (X-C x)^(2*b)∣p-q^2) :
    (X-C x)^(2*b)∣p.derivative := by
  obtain ⟨u,h⟩ := congruent
  have eq := congrArg derivative h
  rw [derivative_sub,terminal_derivative_square,sub_zero,show 2*b=b*2 by omega,pow_mul,derivative_mul,terminal_derivative_square,
    zero_mul,zero_add] at eq
  refine ⟨u.derivative,?_⟩
  rw [show 2*b=b*2 by omega,pow_mul]
  exact eq

private theorem derivative_zero_of_even_contacts (p : F[X]) (s : Finset F)
    (b : F→ℕ) (q : F→F[X])
    (st : ∀ x∈s, (X-C x)^(2*b x)∣p-(q x)^2)
    (budget : p.natDegree≤∑ x∈s,2*b x) :
    p.derivative=0 := by
  by_contra nz
  have n := natDegree_derivative_lt (fun z => nz (derivative_of_natDegree_zero z))
  have d (x : F) (hx : x∈s) : 2*b x≤p.derivative.rootMultiplicity x :=
    (le_rootMultiplicity_iff nz).mpr (derivative_divisible_at_even_contact p (q x) x (b x) (st x hx))
  exact (not_lt_of_ge (budget.trans ((Finset.sum_le_sum d).trans
    (sum_multiplicities_le_degree p.derivative s)))) n

/-- A sum of fourth-order contacts reaching the degree of a polynomial
forces it to be a fourth power. The local lifts need not agree. -/
theorem fourth_of_terminal_contacts (p : F[X]) (s : Finset F)
    (b : F→ℕ) (q : F→F[X])
    (st : ∀ x∈s, (X-C x)^(4*b x)∣p-(q x)^4)
    (budget : p.natDegree≤∑ x∈s,4*b x) :
    ∃ a : F[X],p=a^4 := by
  have d : p.derivative=0 := by
    apply derivative_zero_of_even_contacts p s (fun x => 2*b x) (fun x => (q x)^2)
    · intro x hx
      rw [←pow_mul,←mul_assoc]
      exact st x hx
    · simpa only [←mul_assoc,show 2*2=4 by decide] using budget
  obtain ⟨a,ae⟩ := terminal_poly_square p d
  have st₂ (x : F) (hx : x∈s) : (X-C x)^(2*b x)∣a-(q x)^2 := by
    by_cases z : a-(q x)^2=0
    · rw [z]
      exact dvd_zero _
    have sq : (a-(q x)^2)^2=p-(q x)^4 := by
      simp only [ae,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2,←pow_mul]
    have h := st x hx
    rw [←sq] at h
    have lo := (le_rootMultiplicity_iff (pow_ne_zero 2 z)).mpr h
    rw [pow_two,rootMultiplicity_mul (mul_ne_zero z z)] at lo
    exact (le_rootMultiplicity_iff z).mp (by omega)
  have ab : a.natDegree≤∑ x∈s,2*b x := by
    rw [ae,natDegree_pow] at budget
    have e : (∑ x∈s,4*b x)=2*(∑ x∈s,2*b x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      omega
    omega
  obtain ⟨c,h⟩ := terminal_poly_square a (derivative_zero_of_even_contacts a s b q st₂ ab)
  exact ⟨c,by rw [ae,h,←pow_mul]⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
