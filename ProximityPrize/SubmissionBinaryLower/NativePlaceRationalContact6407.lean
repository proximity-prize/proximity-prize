import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNormal6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]

local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E

theorem rationalDerivative_fraction (p q : F[X]) (qn : ι q≠0) :
    rationalDerivative (ι p/ι q)=ι (p*q).derivative/(ι q)^2 := by
  rw [rationalDerivative_div _ _ qn,rationalDerivative_algebraMap,rationalDerivative_algebraMap,
    derivative_mul,map_add,map_mul,map_mul]

/-- The characteristic-two derivative drops any odd signed finite order by
one, including odd pole orders. -/
theorem rational_derivative_odd_order (x : F) {v : E} (vn : v≠0) (h : ord x v%2=1) :
    rationalDerivative v≠0 ∧ ord x (rationalDerivative v)=ord x v-1 := by
  obtain ⟨p,q,qreg,repr⟩ := IsFractionRing.div_surjective F[X] v
  have qn := nonZeroDivisors.ne_zero qreg
  have pn : p≠0 := fun z => vn (by rw [← repr,z,map_zero,zero_div])
  have nz (p : F[X]) (pn : p≠0) : ι p≠0 := fun z => pn
    ((IsFractionRing.injective F[X] E) (by simpa using z))
  have or := ord_eq_of_fraction (x := x) pn qn repr.symm
  rw [or] at h
  have hm : (p*q).rootMultiplicity x%2=1 := by
    rw [rootMultiplicity_mul (mul_ne_zero pn qn)]
    omega
  obtain ⟨nzD,ordD⟩ := (derivative_local_orders x (p*q) (mul_ne_zero pn qn)).1 hm
  have rationalD : rationalDerivative v=ι (p*q).derivative/(ι q)^2 := by
    rw [← repr,rationalDerivative_fraction _ _ (nz _ qn)]
  refine ⟨rationalD ▸ div_ne_zero (nz _ nzD) (pow_ne_zero 2 (nz _ qn)),?_⟩
  rw [rationalD,ord_div x (nz _ nzD) (pow_ne_zero 2 (nz _ qn))]
  rw [ord_pow _ (nz _ qn),ord_algebraMap,ord_algebraMap,or,ordD,rootMultiplicity_mul (mul_ne_zero pn qn)]
  omega

theorem rational_derivative_lower_order (x : F) {v : E} (vn : v≠0) (dn : rationalDerivative v≠0) :
    ord x v-ord x v%2≤ ord x (rationalDerivative v) := by
  obtain ⟨p,q,qn,repr⟩ := IsFractionRing.div_surjective F[X] v
  have qne := nonZeroDivisors.ne_zero qn
  have pne : p≠0 := fun z => vn (by rw [← repr,z,map_zero,zero_div])
  have nz (f : F[X]) (hn : f≠0) : ι f≠0 := fun z => hn ((IsFractionRing.injective F[X] E) (by simpa using z))
  have dp : (p*q).derivative≠0 := fun z => dn (by
    rw [← repr,rationalDerivative_fraction _ _ (nz _ qne),z,map_zero,zero_div])
  have d := (derivative_order_at_place x (p*q) (mul_ne_zero pne qne) dp).1
  rw [rootMultiplicity_mul (mul_ne_zero pne qne)] at d
  rw [← repr,rationalDerivative_fraction _ _ (nz _ qne),ord_div x (nz _ dp) (pow_ne_zero 2 (nz _ qne)),
    ord_pow x (nz _ qne),ord_algebraMap,ord_algebraMap,ord_fraction _ pne qne]
  omega

theorem rationalDerivative_square (v : E) : rationalDerivative (v^2)=0 := by
  rw [pow_two,rationalDerivative_mul,mul_comm (rationalDerivative v) v]
  exact CharTwo.add_self_eq_zero _

theorem rationalDerivative_fourth (v : E) : rationalDerivative (v^4)=0 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,rationalDerivative_square]

theorem rationalDerivative_cube (v : E) : rationalDerivative (v^3)=v^2*rationalDerivative v := by
  rw [show (3:ℕ)=2+1 by decide,pow_add,pow_one,rationalDerivative_mul,rationalDerivative_square,zero_mul,zero_add]

/-- A differentiated contact divisible by a fixed denominator gives the
corresponding rational lower order, or the differentiated row is zero. -/
theorem rational_derivative_contact_of_dvd (x : F) (p q : F[X]) (qne : q≠0)
    (flat : q.derivative=0) (n : ℕ) (divides : (X-C x)^n*q ∣ p.derivative) :
    rationalDerivative (ι p/ι q)=0 ∨ (n : ℤ)≤ ord x (rationalDerivative (ι p/ι q)) := by
  have qn : ι q≠0 := fun z => qne ((IsFractionRing.injective F[X] E) (by simpa using z))
  have d : rationalDerivative (ι p/ι q)=ι p.derivative/ι q := by
    rw [rationalDerivative_div _ _ qn,rationalDerivative_algebraMap,rationalDerivative_algebraMap,flat,
      map_zero,mul_zero,add_zero]
    field_simp
  by_cases pn : p.derivative=0
  · exact Or.inl (by rw [d,pn,map_zero,zero_div])
  refine Or.inr ?_
  obtain ⟨U,hU⟩ := divides
  have Un : U≠0 := fun z => pn (by rw [hU,z,mul_zero])
  have h := congrArg (Polynomial.rootMultiplicity x) hU
  have zn := pow_ne_zero n (X_sub_C_ne_zero x)
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero zn qne) Un),
    rootMultiplicity_mul (mul_ne_zero zn qne),rootMultiplicity_X_sub_C_pow] at h
  rw [d,ord_fraction x pn qne]
  omega

omit [PerfectRing F 2] in
/-- A uniquely least term controls the finite order of a three-term sum,
even if the two higher-order terms cancel each other exactly. -/
theorem ord_sum_three_unique_least (x : F) {a b c : E} (an : a≠0) (bn : b≠0) (cn : c≠0)
    (h₁ : ord x a < ord x b) (h₂ : ord x a < ord x c) : ord x (a+b+c)=ord x a := by
  rw [add_assoc]
  by_cases z : b+c=0
  · rw [z,add_zero]
  have h := min_le_ord_add x bn cn z
  exact (ord_add_of_lt x an z (by omega)).2


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
