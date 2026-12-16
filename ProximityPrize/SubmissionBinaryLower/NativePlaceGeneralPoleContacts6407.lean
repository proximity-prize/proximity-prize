import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanion6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareMass6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceNonzeroSquareContacts6407
set_option Elab.async false

-- merged module NativePlaceGeneralPoleArithmetic6407
section Merged_NativePlaceGeneralPoleArithmetic6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 2300000

/-- Scalar summation at an exterior or low point. The local derivative
arguments below distinguish the diagonal θ=m, where the parity matters. -/
theorem general_pole_low_arithmetic (e m θ d h : ℤ)
    (e01 : e=0 ∨ e=1) (m0 : 0≤ m) (q0 : 0≤θ)
    (quot : min (-2*e) (θ-2*m-2*e)≤ h)
    (fast : θ< m → 2*m-θ-2*e≤ d)
    (slow : m≤θ → θ-1-e≤ d)
    (diag : e=0 → θ=m → θ≤ d) :
    -4*e≤ d+h := by
  by_cases hf : θ< m
  · have df := fast hf
    rw [min_eq_right (by omega)] at quot
    omega
  have ds := slow (by omega)
  rcases e01 with he | he
  · by_cases hd : θ=m
    · have dg := diag he hd
      rcases le_total (-2*e) (θ-2*m-2*e) with h₁|h₁
      · rw [min_eq_left h₁] at quot
        omega
      · rw [min_eq_right h₁] at quot
        omega
    · rcases le_total (-2*e) (θ-2*m-2*e) with h₁|h₁
      · rw [min_eq_left h₁] at quot
        omega
      · rw [min_eq_right h₁] at quot
        omega
  · rcases le_total (-2*e) (θ-2*m-2*e) with h₁|h₁
    · rw [min_eq_left h₁] at quot
      omega
    · rw [min_eq_right h₁] at quot
      omega

/-- The two high-site Wronskian alternatives give regularity with no loss. -/
theorem general_pole_high_arithmetic (m θ d h : ℤ) (m0 : 0≤ m) (q0 : 0≤θ)
    (quot : min 0 (θ-2*m-2)≤ h)
    (fast : θ≤ m → 2*m+2-θ≤ d)
    (slow : m<θ → m+1≤ d) :
    0≤ d+h := by
  by_cases f : θ≤ m
  · have b := fast f
    rw [min_eq_right (by omega)] at quot
    omega
  have b := slow (by omega)
  rcases le_total (0:ℤ) (θ-2*m-2) with h₁|h₁
  · rw [min_eq_left h₁] at quot
    omega
  · rw [min_eq_right h₁] at quot
    omega

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

/-- A derivative with a finite lower order still has a lower order
when the leading exponent is even. -/
theorem rational_derivative_lower_of_bound (x : F) {f : E}
    (fn : f≠0) (dn : rationalDerivative f≠0) (m : ℤ) (h : m≤ ord x f) :
    m-m%2≤ ord x (rationalDerivative f) := by
  have d := rational_derivative_lower_order x fn dn
  omega

/-- A regular product derivative detects a zero of its polynomial
coefficient at an odd pole of the rational factor. -/
theorem odd_pole_forces_positive_order (x : F) {a v : E}
    (an : a≠0) (vn : v≠0) (a0 : 0≤ ord x a)
    {m : ℤ} (mpos : 0< m) (odd : m%2=1) (vord : ord x v= -m)
    (reg : rationalDerivative (a*v)=0 ∨ 0≤ ord x (rationalDerivative (a*v))) :
    1≤ ord x a := by
  by_contra h
  have aeq : ord x a=0 := by omega
  obtain ⟨dn,ordD⟩ := rational_derivative_odd_order x (mul_ne_zero an vn) (by
    rw [ord_mul x an vn,aeq,vord]
    omega)
  have regD := reg.resolve_left dn
  rw [ordD,ord_mul x an vn,aeq,vord] at regD
  omega

/-- At an exterior odd pole, the two native regular derivatives force the
odd part of the leading-middle product divided by the locator to vanish. -/
theorem general_exterior_odd_part (x : F) {a b v M f O : E}
    (an : a≠0) (bn : b≠0) (vn : v≠0) (Mn : M≠0) (On : O≠0)
    (a0 : 0≤ ord x a) (b0 : 0≤ ord x b)
    (regA : rationalDerivative (a*v)=0 ∨ 0≤ ord x (rationalDerivative (a*v)))
    (regB : rationalDerivative (b*v)=0 ∨ 0≤ ord x (rationalDerivative (b*v)))
    {m : ℤ} (mpos : 0< m) (odd : m%2=1) (vord : ord x v= -m)
    (Munit : ord x M=0) (frep : f=a*b/M) (of : rationalDerivative f=O^2) :
    1≤ ord x O := by
  have aa := odd_pole_forces_positive_order x an vn a0 mpos odd vord regA
  have bb := odd_pole_forces_positive_order x bn vn b0 mpos odd vord regB
  have fn : f≠0 := frep.symm ▸ div_ne_zero (mul_ne_zero an bn) Mn
  have fd : rationalDerivative f≠0 := of.symm ▸ pow_ne_zero _ On
  have h : 2≤ ord x f := by
    rw [frep,ord_div x (mul_ne_zero an bn) Mn,ord_mul x an bn,Munit,sub_zero]
    omega
  have d := rational_derivative_lower_of_bound x fn fd 2 h
  rw [of,ord_pow x On] at d
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceGeneralPoleArithmetic6407

-- merged module NativePlaceGeneralPoleLow6407
section Merged_NativePlaceGeneralPoleLow6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6600

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

theorem general_ord_zero (x : F) : ord x (0:E)=0 :=
  square_polar_ord_zero x

theorem general_derivative_zero : rationalDerivative (0:E)=0 := by
  rw [←map_zero (algebraMap F[X] E),rationalDerivative_algebraMap,derivative_zero,map_zero]

/-- Additive finite-order bounds with arbitrary zero summands. -/
theorem general_ord_add_lower (x : F) {a b : E} (hn : a+b≠0) {u v : ℤ}
    (au : a=0 ∨ u≤ ord x a) (bv : b=0 ∨ v≤ ord x b) :
    min u v≤ ord x (a+b) := by
  by_cases az : a=0
  · rw [az,zero_add] at hn ⊢
    exact (min_le_right _ _).trans (bv.resolve_left hn)
  by_cases bz : b=0
  · rw [bz,add_zero] at hn ⊢
    exact (min_le_left _ _).trans (au.resolve_left hn)
  exact (min_le_min (au.resolve_left az) (bv.resolve_left bz)).trans (min_le_ord_add x az bz hn)

theorem general_ord_polar (x : F) {q v p M a g R : E}
    (qn : q≠0) (vn : v≠0) (Mn : M≠0) (an : a≠0) (gn : g≠0)
    (gu : ord x g=0) (line : q*v+p=M*a*(g*R)^2)
    (dominates : p=0 ∨ ord x q+ord x v< ord x p) :
    R≠0 ∧ ord x q+ord x v=ord x M+ord x a+2*ord x R := by
  have qvn := mul_ne_zero qn vn
  have h : q*v+p≠0 ∧ ord x (q*v+p)=ord x q+ord x v := by
    by_cases pz : p=0
    · rw [pz,add_zero,ord_mul x qn vn]
      exact ⟨qvn,rfl⟩
    have lead := dominates.resolve_left pz
    rw [←ord_mul x qn vn] at lead
    have r := ord_add_of_lt x qvn pz lead
    exact ⟨r.1,r.2.trans (ord_mul x qn vn)⟩
  have Rn : R≠0 := fun z => h.1 (by
    rw [line,z,mul_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  have e := congrArg (ord x) line
  rw [h.2,ord_mul x (mul_ne_zero Mn an) (pow_ne_zero _ (mul_ne_zero gn Rn)),
    ord_mul x Mn an,ord_pow x (mul_ne_zero gn Rn),ord_mul x gn Rn,gu,zero_add] at e
  exact ⟨Rn,by simpa only [Nat.cast_ofNat] using e⟩

theorem general_quotient_order (x : F) {q v r M U : E}
    (qn : q≠0) (Mn : M≠0) (Un : U≠0) (rep : M^2*U=r+q*v^2)
    (valuation : -ord x v≤ max 0 (-ord x v)) (rmin : r=0 ∨ 0≤ ord x r) :
    min 0 (ord x q-2*max 0 (-ord x v))-2*ord x M≤ ord x U := by
  have n : r+q*v^2≠0 := rep ▸ mul_ne_zero (pow_ne_zero _ Mn) Un
  have qv : q*v^2=0 ∨ ord x q-2*max 0 (-ord x v)≤ ord x (q*v^2) := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
    rw [ord_mul x qn (pow_ne_zero _ z),ord_pow x z]
    exact Or.inr (by omega)
  have lower := general_ord_add_lower x n rmin qv
  rw [←rep,ord_mul x (pow_ne_zero _ Mn) Un,ord_pow x Mn] at lower
  omega

/-- At every exterior point and at every order-zero/one original point,
the actual differentiated Wronskians bound the nonsquare polar price. -/
theorem general_pole_off_high (x : F) {a b p q r v M f O g R k U : E}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (Mn : M≠0) (gn : g≠0)
    (kn : k≠0) (Un : U≠0) (gu : ord x g=0)
    (ds : rationalDerivative (q*O)≠0)
    (line : q*v+p=M*a*(g*R)^2) (det : M^2*k=p^2+q*r)
    (der : rationalDerivative k=rationalDerivative (q*O)*R^2)
    (quot : M^2*U=r+q*v^2) (frep : f=a*b/M) (of : rationalDerivative f=O^2)
    (e : ℤ) (eh : ord x M=e) (e01 : e=0 ∨ e=1)
    (a0 : 0≤ ord x a) (b0 : 0≤ ord x b) (p0 : 0≤ ord x p)
    (q0 : 0≤ ord x q) (r0 : 0≤ ord x r) (Omin : -e≤ ord x O)
    (p2v : 0≤ ord x (p^2*v)) (q2v : 0≤ ord x (q^2*v)) (r2v : 0≤ ord x (r^2*v))
    (aD : rationalDerivative (a*v)=0 ∨ 0≤ ord x (rationalDerivative (a*v)))
    (bD : rationalDerivative (b*v)=0 ∨ 0≤ ord x (rationalDerivative (b*v))) :
    -4*e≤ ord x (rationalDerivative (q*O)*U) := by
  let θ := ord x q
  let m := max 0 (-ord x v)
  let d := ord x (rationalDerivative (q*O))
  let h := ord x U
  have On : O≠0 := fun z => ds (by rw [z,mul_zero,general_derivative_zero])
  have qOn := mul_ne_zero qn On
  have ordO := rational_derivative_lower_order x qOn ds
  rw [ord_mul x qn On] at ordO
  have m0 : 0≤ m := le_max_left _ _
  have vm : -ord x v≤ m := le_max_right _ _
  have vn (mp : 0< m) : v≠0 := fun z => by
    unfold m at mp
    rw [z,general_ord_zero,neg_zero,max_self] at mp
    omega
  have vord (mp : 0< m) : ord x v= -m := by
    unfold m at mp ⊢
    have neg : ord x v < 0 := by
      by_contra! h
      rw [max_eq_left (by omega)] at mp
      omega
    rw [max_eq_right (by omega),neg_neg]
  have quotB := general_quotient_order x qn Mn Un quot vm (Or.inr r0)
  rw [eh] at quotB
  have hb : min (-2*e) (θ-2*m-2*e)≤ h := by
    change min 0 (θ-2*m)-2*e≤ h at quotB
    rcases le_total (0:ℤ) (θ-2*m) with hi|hi
    · rw [min_eq_left hi] at quotB
      rw [min_eq_left (by omega)]
      omega
    · rw [min_eq_right hi] at quotB
      rw [min_eq_right (by omega)]
      omega
  have fast (f : θ< m) : 2*m-θ-2*e≤ d := by
    have mp : 0< m := by change 0≤θ at q0; omega
    have vn' := vn mp
    have vo := vord mp
    have jp := general_ord_polar x qn vn' Mn an gn gu line (Or.inr (by
      rw [vo]
      change θ-m< ord x p
      omega))
    have form := jp.2
    rw [vo,eh] at form
    change θ + -m=e+ord x a+2*ord x R at form
    have p2B : p^2=0 ∨ m≤ ord x (p^2) := by
      by_cases z : p=0
      · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
      rw [ord_mul x (pow_ne_zero _ z) vn',vo] at p2v
      exact Or.inr (by omega)
    have qrB : q*r=0 ∨ m≤ ord x (q*r) := by
      by_cases z : r=0
      · exact Or.inl (by rw [z,mul_zero])
      rw [ord_mul x (pow_ne_zero _ qn) vn',ord_pow x qn,vo] at q2v
      rw [ord_mul x (pow_ne_zero _ z) vn',ord_pow x z,vo] at r2v
      rw [ord_mul x qn z]
      exact Or.inr (by omega)
    have b := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) p2B qrB
    rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn,eh] at b
    have dk := rational_derivative_lower_of_bound x kn (der.symm ▸ mul_ne_zero ds (pow_ne_zero _ jp.1))
      (m-2*e) (by omega)
    rw [der,ord_mul x ds (pow_ne_zero _ jp.1),ord_pow x jp.1] at dk
    change (m-2*e)-(m-2*e)%2≤ d+2*ord x R at dk
    rcases e01 with e0 | e1
    · by_cases od : m%2=1
      · have ap := odd_pole_forces_positive_order x an vn' a0 mp od vo aD
        omega
      · omega
    · omega
  have slow (_ : m≤θ) : θ-1-e≤ d := by
    unfold θ d
    omega
  have diag (e0 : e=0) (qeq : θ=m) : θ≤ d := by
    by_cases even : m%2=0
    · have d0 := rational_derivative_lower_of_bound x qOn ds m (by
        rw [ord_mul x qn On]
        change θ+ord x O≥ m
        omega)
      change m-m%2≤ d at d0
      omega
    · have odd : m%2=1 := by omega
      have mp : 0< m := by omega
      have Bo := general_exterior_odd_part x an bn (vn mp) Mn On a0 b0 aD bD mp odd
        (vord mp) (eh.trans e0) frep of
      unfold θ d at *
      omega
  rw [ord_mul x ds Un]
  exact general_pole_low_arithmetic e m θ d h e01 m0 q0 hb fast slow diag


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceGeneralPoleLow6407

-- merged module NativePlaceGeneralPoleHigh6407
section Merged_NativePlaceGeneralPoleHigh6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6900

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

/-- The high-site diagonal forces a single zero of f from the two-term
Wronskian identity. -/
private theorem diagonal_coefficient_order (x : F) {a b q M f O lam : E}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (Mn : M≠0) (On : O≠0) (ln : lam≠0)
    (mO : ord x M=1) (o0 : ord x O=0) (l0 : ord x lam=0)
    (qpos : 1≤ ord x q) (bpos : 1≤ ord x b)
    (qf : q^2=lam*f+M*O^2) (frep : f=a*b/M) :
    ord x a≤1 := by
  have e : lam*f=M*O^2+q^2 := by
    rw [qf]
    linear_combination -(M*O^2)*CharTwo.two_eq_zero (R:=E)
  have lFn : f≠0 := frep.symm ▸ div_ne_zero (mul_ne_zero an bn) Mn
  have oe : ord x (M*O^2)=1 := by
    rw [ord_mul x Mn (pow_ne_zero _ On),ord_pow x On,mO,o0]
    norm_num
  have qe : ord x (q^2)=2*ord x q := by rw [ord_pow x qn]; rfl
  have lt : ord x (M*O^2)< ord x (q^2) := by rw [oe,qe]; omega
  have z := ord_add_of_lt x (mul_ne_zero Mn (pow_ne_zero _ On)) (pow_ne_zero _ qn) lt
  have zz := z.2
  rw [←e,ord_mul x ln lFn,l0,zero_add,frep,ord_div x (mul_ne_zero an bn) Mn,
    ord_mul x an bn,mO,oe] at zz
  omega

/-- All translated high-site cases clear the finite differentiated pole,
including coincidence, finite mismatch, and a pole of the plane itself. -/
theorem general_pole_high (x : F) {a b p q r V M f O g R k U lam : E}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (Mn : M≠0) (gn : g≠0) (ln : lam≠0)
    (kn : k≠0) (Un : U≠0) (gu : ord x g=0) (l0 : ord x lam=0)
    (ds : rationalDerivative (q*O)≠0)
    (line : q*V+p=M*a*(g*R)^2) (det : M^2*k=p^2+q*r)
    (der : rationalDerivative k=rationalDerivative (q*O)*R^2)
    (quot : M^2*U=r+q*V^2) (frep : f=a*b/M) (qf : q^2=lam*f+M*O^2)
    (mO : ord x M=1) (a0 : 0≤ ord x a) (b1 : 1≤ ord x b)
    (q0 : 0≤ ord x q) (O0 : 0≤ ord x O) (r2 : r=0 ∨ 2≤ ord x r)
    (pqr : V≠0 → ord x V≤0 →
      (p=0 ∨ 3≤2*ord x p+ord x V) ∧ (1≤2*ord x q+ord x V) ∧
      (r=0 ∨ 5≤2*ord x r+ord x V)) :
    0≤ ord x (rationalDerivative (q*O)*U) := by
  let θ := ord x q
  let d := ord x (rationalDerivative (q*O))
  let h := ord x U
  have On : O≠0 := fun z => ds (by rw [z,mul_zero,general_derivative_zero])
  have qOn := mul_ne_zero qn On
  have ordO := rational_derivative_lower_order x qOn ds
  rw [ord_mul x qn On] at ordO
  change θ+ord x O-(θ+ord x O)%2≤ d at ordO
  rw [ord_mul x ds Un]
  change 0≤ d+h
  have n : r+q*V^2≠0 := quot ▸ mul_ne_zero (pow_ne_zero _ Mn) Un
  have close : (V=0 ∨ 1≤ ord x V) → 0≤ d+h := by
    intro e
    have qV : q*V^2=0 ∨ 2≤ ord x (q*V^2) := by
      by_cases z : V=0
      · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
      rw [ord_mul x qn (pow_ne_zero _ z),ord_pow x z]
      exact Or.inr (by have h := e.resolve_left z; omega)
    have o := general_ord_add_lower x n r2 qV
    rw [min_self,←quot,ord_mul x (pow_ne_zero _ Mn) Un,ord_pow x Mn,mO] at o
    have qz : 0≤θ := q0
    change 2≤2+h at o
    omega
  by_cases z : V=0
  · exact close (Or.inl z)
  by_cases o : 1≤ ord x V
  · exact close (Or.inr o)
  let m := -ord x V
  have vo : ord x V= -m := by simp only [m,neg_neg]
  have m0 : 0≤ m := by unfold m; omega
  obtain ⟨pp,qq,rr⟩ := pqr z (by omega)
  rw [vo] at pp qq rr
  change 1≤2*θ+ -m at qq
  have qv : q*V^2=0 ∨ θ-2*m≤ ord x (q*V^2) := by
    rw [ord_mul x qn (pow_ne_zero _ z),ord_pow x z,vo]
    exact Or.inr (by unfold θ; omega)
  have h0 := general_ord_add_lower x n r2 qv
  rw [←quot,ord_mul x (pow_ne_zero _ Mn) Un,ord_pow x Mn,mO] at h0
  have hb : min 0 (θ-2*m-2)≤ h := by
    change min 2 (θ-2*m)≤2+h at h0
    rcases le_total (2:ℤ) (θ-2*m) with p|p
    · rw [min_eq_left p] at h0
      rw [min_eq_left (by omega)]
      omega
    · rw [min_eq_right p] at h0
      rw [min_eq_right (by omega)]
      omega
  have kmin (extra : ℤ)
      (pPay : p=0 ∨ m+3+extra≤2*ord x p)
      (rPay : r=0 ∨ m+3+extra≤θ+ord x r) :
      m+1+extra≤ ord x k := by
    have a : p^2=0 ∨ m+3+extra≤ ord x (p^2) := by
      by_cases pz : p=0
      · exact Or.inl (by rw [pz,zero_pow (by decide : (2:ℕ)≠0)])
      rw [ord_pow x pz]
      exact Or.inr (by simpa only [Nat.cast_ofNat] using pPay.resolve_left pz)
    have b : q*r=0 ∨ m+3+extra≤ ord x (q*r) := by
      by_cases rz : r=0
      · exact Or.inl (by rw [rz,mul_zero])
      rw [ord_mul x qn rz]
      exact Or.inr (rPay.resolve_left rz)
    have e := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) a b
    rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn,mO] at e
    omega
  have kd (Rn : R≠0) : m+1≤ d+2*ord x R := by
    have dz : rationalDerivative k≠0 := der.symm ▸ mul_ne_zero ds (pow_ne_zero _ Rn)
    by_cases even : m%2=0
    · have e := kmin 1 (pp.imp_right (by omega)) (rr.imp_right (by omega))
      have u := rational_derivative_lower_of_bound x kn dz (m+2) (by omega)
      rw [der,ord_mul x ds (pow_ne_zero _ Rn),ord_pow x Rn] at u
      change (m+2)-(m+2)%2≤ d+2*ord x R at u
      omega
    · have e := kmin 0 (pp.imp_right (by omega)) (rr.imp_right (by omega))
      have u := rational_derivative_lower_of_bound x kn dz (m+1) (by omega)
      rw [der,ord_mul x ds (pow_ne_zero _ Rn),ord_pow x Rn] at u
      change (m+1)-(m+1)%2≤ d+2*ord x R at u
      omega
  have fast (r : θ≤ m) : 2*m+2-θ≤ d := by
    have dominates : p=0 ∨ ord x q+ord x V< ord x p := by
      rw [vo]
      change p=0 ∨ θ+ -m< ord x p
      exact pp.imp_right (by omega)
    obtain ⟨Rn,eq⟩ := general_ord_polar x qn z Mn an gn gu line dominates
    rw [vo,mO] at eq
    change θ + -m=1+ord x a+2*ord x R at eq
    have k := kd Rn
    omega
  have slow (r : m<θ) : m+1≤ d := by
    by_cases gap : m+2≤θ
    · omega
    have near : θ=m+1 := by omega
    by_cases one : 1≤ ord x O
    · omega
    have oeq : ord x O=0 := by omega
    by_cases even : θ%2=0
    · omega
    have la := diagonal_coefficient_order x an bn qn Mn On ln mO oeq l0 (by change 1≤θ; omega) b1 qf frep
    have dominates : p=0 ∨ ord x q+ord x V< ord x p := by
      rw [vo]
      change p=0 ∨ θ+ -m< ord x p
      exact pp.imp_right (by omega)
    obtain ⟨Rn,eq⟩ := general_ord_polar x qn z Mn an gn gu line dominates
    rw [vo,mO] at eq
    change θ+ -m=1+ord x a+2*ord x R at eq
    have k := kd Rn
    omega
  exact general_pole_high_arithmetic m θ d h m0 q0 hb fast slow


theorem general_pole_high_three (x : F) {a b p q r V M f O g R k U lam : E}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (Mn : M≠0) (gn : g≠0) (ln : lam≠0)
    (kn : k≠0) (Un : U≠0) (gu : ord x g=0) (l0 : ord x lam=0)
    (ds : rationalDerivative (q*O)≠0)
    (line : q*V+p=M*a*(g*R)^2) (det : M^2*k=p^2+q*r)
    (der : rationalDerivative k=rationalDerivative (q*O)*R^2)
    (quot : M^2*U=r+q*V^2) (frep : f=a*b/M) (qf : q^2=lam*f+M*O^2)
    (mO : ord x M=1) (a0 : 0≤ ord x a) (b1 : 1≤ ord x b)
    (q0 : 1≤ ord x q) (O0 : 1≤ ord x O) (r2 : r=0 ∨ 2≤ ord x r)
    (pqr : V≠0 → ord x V≤0 →
      (p=0 ∨ 7≤2*ord x p+ord x V) ∧ (5≤2*ord x q+ord x V) ∧
      (r=0 ∨ 9≤2*ord x r+ord x V)) :
    1≤ ord x (rationalDerivative (q*O)*U) := by
  let θ := ord x q
  let d := ord x (rationalDerivative (q*O))
  let h := ord x U
  have On : O≠0 := fun z => ds (by rw [z,mul_zero,general_derivative_zero])
  have qOn := mul_ne_zero qn On
  have ordO := rational_derivative_lower_order x qOn ds
  rw [ord_mul x qn On] at ordO
  change θ+ord x O-(θ+ord x O)%2≤ d at ordO
  rw [ord_mul x ds Un]
  change 1≤ d+h
  have n : r+q*V^2≠0 := quot ▸ mul_ne_zero (pow_ne_zero _ Mn) Un
  have close : (V=0 ∨ 1≤ ord x V) → 1≤ d+h := by
    intro e
    have qV : q*V^2=0 ∨ 2≤ ord x (q*V^2) := by
      by_cases z : V=0
      · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
      rw [ord_mul x qn (pow_ne_zero _ z),ord_pow x z]
      exact Or.inr (by have h := e.resolve_left z; omega)
    have o := general_ord_add_lower x n r2 qV
    rw [min_self,←quot,ord_mul x (pow_ne_zero _ Mn) Un,ord_pow x Mn,mO] at o
    have qz : 1≤θ := q0
    change 2≤2+h at o
    omega
  by_cases z : V=0
  · exact close (Or.inl z)
  by_cases o : 1≤ ord x V
  · exact close (Or.inr o)
  let m := -ord x V
  have vo : ord x V= -m := by simp only [m,neg_neg]
  have m0 : 0≤ m := by unfold m; omega
  obtain ⟨pp,qq,rr⟩ := pqr z (by omega)
  rw [vo] at pp qq rr
  change 5≤2*θ+ -m at qq
  have qv : q*V^2=0 ∨ θ-2*m≤ ord x (q*V^2) := by
    rw [ord_mul x qn (pow_ne_zero _ z),ord_pow x z,vo]
    exact Or.inr (by unfold θ; omega)
  have h0 := general_ord_add_lower x n r2 qv
  rw [←quot,ord_mul x (pow_ne_zero _ Mn) Un,ord_pow x Mn,mO] at h0
  have hb : min 0 (θ-2*m-2)≤ h := by
    change min 2 (θ-2*m)≤2+h at h0
    rcases le_total (2:ℤ) (θ-2*m) with p|p
    · rw [min_eq_left p] at h0
      rw [min_eq_left (by omega)]
      omega
    · rw [min_eq_right p] at h0
      rw [min_eq_right (by omega)]
      omega
  have kmin (extra : ℤ)
      (pPay : p=0 ∨ m+3+extra≤2*ord x p)
      (rPay : r=0 ∨ m+3+extra≤θ+ord x r) :
      m+1+extra≤ ord x k := by
    have a : p^2=0 ∨ m+3+extra≤ ord x (p^2) := by
      by_cases pz : p=0
      · exact Or.inl (by rw [pz,zero_pow (by decide : (2:ℕ)≠0)])
      rw [ord_pow x pz]
      exact Or.inr (by simpa only [Nat.cast_ofNat] using pPay.resolve_left pz)
    have b : q*r=0 ∨ m+3+extra≤ ord x (q*r) := by
      by_cases rz : r=0
      · exact Or.inl (by rw [rz,mul_zero])
      rw [ord_mul x qn rz]
      exact Or.inr (rPay.resolve_left rz)
    have e := general_ord_add_lower x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) a b
    rw [min_self,←det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn,mO] at e
    omega
  have kd (Rn : R≠0) : m+4≤ d+2*ord x R := by
    have dz : rationalDerivative k≠0 := der.symm ▸ mul_ne_zero ds (pow_ne_zero _ Rn)
    have e := kmin 4 (pp.imp_right (by omega)) (rr.imp_right (by omega))
    have u := rational_derivative_lower_of_bound x kn dz (m+5) (by omega)
    rw [der,ord_mul x ds (pow_ne_zero _ Rn),ord_pow x Rn] at u
    change (m+5)-(m+5)%2≤ d+2*ord x R at u
    omega
  by_cases small : θ≤ m+1
  · have dominates : p=0 ∨ ord x q+ord x V< ord x p := by
      rw [vo]
      change p=0 ∨ θ+ -m< ord x p
      exact pp.imp_right (by omega)
    obtain ⟨Rn,eq⟩ := general_ord_polar x qn z Mn an gn gu line dominates
    rw [vo,mO] at eq
    change θ + -m=1+ord x a+2*ord x R at eq
    have k1 := kd Rn
    omega
  · omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceGeneralPoleHigh6407

-- merged module NativePlaceGeneralPoleContacts6407
section Merged_NativePlaceGeneralPoleContacts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407ExteriorHasse B6407TerminalResultant
open B6407HighThreeProfile B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem bound_on_product (x : K) (a b : E) (an : a≠0)
    (n m : ℤ) (h : n≤ ord x a) (k : b=0 ∨ m≤ ord x b) :
    a*b=0 ∨ n+m≤ ord x (a*b) := by
  by_cases bn : b=0
  · exact Or.inl (by rw [bn,mul_zero])
  rw [ord_mul x an bn]
  exact Or.inr (add_le_add h (k.resolve_left bn))

theorem native_high_shifted_r_order_two {D : KerD45Data} (i : I) (hi : 2≤ D.k i)
    (bn : D.gj 1≠0) (p q r : K[X]) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    let x := BinaryIRSProfile.domain i
    let r_y := r+q*(C (D.y i))^2
    r_y=0 ∨ 2≤ r_y.rootMultiplicity x := by
  let x := BinaryIRSProfile.domain i
  let y := C (D.y i)
  let r_y := r+q*y^2
  let c := D.f1.eval y
  have eq : r_y^2=(D.gj 1*c).derivative := (native_shifted_wronskians p q r y p2 q2 r2).2
  by_cases rn : r_y=0
  · exact Or.inl rn
  have dn : (D.gj 1*c).derivative≠0 := fun e => pow_ne_zero _ rn (eq.trans e)
  have cn : c≠0 := fun z => dn (by rw [z,mul_zero,derivative_zero])
  have br : 0<(D.gj 1).rootMultiplicity x :=
    (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site i hi)
  have cmin : 2*D.k i-1≤ c.rootMultiplicity x :=
    (le_rootMultiplicity_iff cn).mpr (native_shifted_slope_contact i)
  have d := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 1*c) x dn
  rw [rootMultiplicity_mul (mul_ne_zero bn cn),←eq,pow_two,rootMultiplicity_mul (mul_ne_zero rn rn)] at d
  exact Or.inr (by change 2≤ r_y.rootMultiplicity x; omega)

/-- The genuine ordinary mixed derivatives give all three high-site
orders used by the differentiated pole estimate. -/
theorem native_high_shifted_three_wronskians {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (hi : 2≤ D.k i) (cap : D.k i≤3) (bn : D.gj 1≠0)
    (p q r : K[X]) (qn : q≠0) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Vn : planeValue S+planeMap (C (D.y i))≠0) :
    let x := BinaryIRSProfile.domain i
    let V := planeValue S+planeMap (C (D.y i))
    let P := planeMap (p+q*C (D.y i))
    let Q := planeMap q
    let R := planeMap (r+q*(C (D.y i))^2)
    (P=0 ∨ 3≤2*ord x P+ord x V) ∧
    (1≤2*ord x Q+ord x V) ∧
    (R=0 ∨ 5≤2*ord x R+ord x V) := by
  let x := BinaryIRSProfile.domain i
  let y := C (D.y i)
  let δ := S.p.comp (X^2)
  let U := S.R+δ*y
  let V := planeValue S+planeMap y
  let P := p+q*y
  let R := r+q*y^2
  let c := D.f1.eval y
  have dn : δ≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have v : V=planeMap U/planeMap δ := by
    unfold V U
    change planeMap S.R/planeMap δ+planeMap y=_
    rw [map_add,map_mul,add_div]
    field_simp [nz _ dn] <;> ring
  have un : U≠0 := fun z => Vn (by change V=0; rw [v,z,map_zero,zero_div])
  have jets : (X-C x)^8∣y-C (D.y i) := by
    unfold y
    rw [sub_self]
    exact dvd_zero _
  obtain ⟨dc,db,da⟩ := native_derivative_contacts_of_flat_lift S i (by omega) y derivative_C jets
  obtain ⟨ps,rs⟩ := native_shifted_wronskians p q r y p2 q2 r2
  have bs : 0<(D.gj 1).rootMultiplicity x :=
    (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site i hi)
  have cn (a u : K[X]) (un : u≠0) (u2 : u^2=(a*c).derivative) : c≠0 :=
    fun z => pow_ne_zero _ un (by rw [u2,z,mul_zero,derivative_zero])
  have cmin (cn : c≠0) : 2*D.k i-1≤ c.rootMultiplicity x :=
    (le_rootMultiplicity_iff cn).mpr (native_shifted_slope_contact i)
  have pCost : planeMap P=0 ∨ 3≤2*ord x (planeMap P)+ord x V := by
    by_cases pn : P=0
    · exact Or.inl (by rw [pn,map_zero])
    have m := mixed_wronskian_contact x (D.gj 2) c U δ P (2*D.k i-4) (2*D.k i)
      un dn pn ps da dc
    rw [←v] at m
    have h := cmin (cn (D.gj 2) P pn ps)
    right
    rw [ord_algebraMap]
    apply le_trans _ m
    apply le_min <;> omega
  have rCost : planeMap R=0 ∨ 5≤2*ord x (planeMap R)+ord x V := by
    by_cases rn : R=0
    · exact Or.inl (by rw [rn,map_zero])
    have m := mixed_wronskian_contact x (D.gj 1) c U δ R (2*D.k i-2) (2*D.k i)
      un dn rn rs db dc
    rw [←v] at m
    have h := cmin (cn (D.gj 1) R rn rs)
    right
    rw [ord_algebraMap]
    apply le_trans _ m
    apply le_min <;> omega
  have qCost : 1≤2*ord x (planeMap q)+ord x V := by
    let a := planeMap (D.gj 2)
    let b := planeMap (D.gj 1)
    let aD := rationalDerivative (a*V)
    let bD := rationalDerivative (b*V)
    have eq : (planeMap q)^2*V=a*bD+b*aD := native_square_plane_q_product S q q2 (D.y i)
    have en : (planeMap q)^2*V≠0 := mul_ne_zero (pow_ne_zero _ (nz _ qn)) Vn
    obtain ⟨ac,bc⟩ := native_high_shifted_contacts S i cap
    have aa : 0≤ ord x a := by change 0≤ ord x (planeMap (D.gj 2)); rw [ord_algebraMap]; positivity
    have bb : 1≤ ord x b := by change 1≤ ord x (planeMap (D.gj 1)); rw [ord_algebraMap]; omega
    have abnd : aD=0 ∨ 0≤ ord x aD :=
      ac.imp_right ((by positivity : (0:ℤ)≤↑(2*D.k i-4:ℕ)).trans ·)
    have bbnd : bD=0 ∨ 2≤ ord x bD := by
      have r : (2:ℤ)≤↑(2*D.k i-2:ℕ) := by omega
      exact bc.imp_right (r.trans ·)
    have cost := general_ord_add_lower x (eq ▸ en)
      (bound_on_product x a bD (nz _ D.g2_ne_zero) 0 2 aa bbnd)
      (bound_on_product x b aD (nz _ bn) 1 0 bb abnd)
    rw [←eq,ord_mul x (pow_ne_zero _ (nz _ qn)) Vn,ord_pow x (nz _ qn)] at cost
    exact cost
  exact ⟨pCost,qCost,rCost⟩

theorem native_high_shifted_r_order_four_three {D : KerD45Data} (i : I) (hk3 : D.k i=3)
    (bn : D.gj 1≠0) (p q r : K[X]) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    let x := BinaryIRSProfile.domain i
    let r_y := r+q*(C (D.y i))^2
    r_y=0 ∨ 4≤ r_y.rootMultiplicity x := by
  let x := BinaryIRSProfile.domain i
  let y := C (D.y i)
  let r_y := r+q*y^2
  let c := D.f1.eval y
  have eq : r_y^2=(D.gj 1*c).derivative := (native_shifted_wronskians p q r y p2 q2 r2).2
  by_cases rn : r_y=0
  · exact Or.inl rn
  have dn : (D.gj 1*c).derivative≠0 := fun e => pow_ne_zero _ rn (eq.trans e)
  have cn : c≠0 := fun z => dn (by rw [z,mul_zero,derivative_zero])
  have br : 3≤(D.gj 1).rootMultiplicity x := by
    have h := (le_rootMultiplicity_iff bn).mpr (B6407HighThreeProfile.native_middle_contact i)
    change 2*D.k i-3≤(D.gj 1).rootMultiplicity x at h
    omega
  have cmin : 5≤ c.rootMultiplicity x := by
    have h := (le_rootMultiplicity_iff cn).mpr (native_shifted_slope_contact i)
    change 2*D.k i-1≤ c.rootMultiplicity x at h
    omega
  have d := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 1*c) x dn
  rw [rootMultiplicity_mul (mul_ne_zero bn cn),←eq,pow_two,rootMultiplicity_mul (mul_ne_zero rn rn)] at d
  exact Or.inr (by change 4≤ r_y.rootMultiplicity x; omega)

theorem native_high_shifted_three_wronskians_three {D : KerD45Data} (S : KerD45Syzygy D)
    (i : I) (hk3 : D.k i=3) (bn : D.gj 1≠0)
    (p q r : K[X]) (qn : q≠0) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Vn : planeValue S+planeMap (C (D.y i))≠0) :
    let x := BinaryIRSProfile.domain i
    let V := planeValue S+planeMap (C (D.y i))
    let P := planeMap (p+q*C (D.y i))
    let Q := planeMap q
    let R := planeMap (r+q*(C (D.y i))^2)
    (P=0 ∨ 7≤2*ord x P+ord x V) ∧
    (5≤2*ord x Q+ord x V) ∧
    (R=0 ∨ 9≤2*ord x R+ord x V) := by
  let x := BinaryIRSProfile.domain i
  let y := C (D.y i)
  let δ := S.p.comp (X^2)
  let U := S.R+δ*y
  let V := planeValue S+planeMap y
  let P := p+q*y
  let R := r+q*y^2
  let c := D.f1.eval y
  have dn : δ≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have v : V=planeMap U/planeMap δ := by
    unfold V U
    change planeMap S.R/planeMap δ+planeMap y=_
    rw [map_add,map_mul,add_div]
    field_simp [nz _ dn]
  have un : U≠0 := fun z => Vn (by change V=0; rw [v,z,map_zero,zero_div])
  have jets : (X-C x)^8∣y-C (D.y i) := by
    unfold y
    rw [sub_self]
    exact dvd_zero _
  obtain ⟨dc,db,da⟩ := native_derivative_contacts_of_flat_lift S i (by omega) y derivative_C jets
  obtain ⟨ps,rs⟩ := native_shifted_wronskians p q r y p2 q2 r2
  have a_rm : 1≤(D.gj 2).rootMultiplicity x := by
    have h := (le_rootMultiplicity_iff D.g2_ne_zero).mpr (D.pow_dvd_g2_of_k i)
    change 2*D.k i-5≤(D.gj 2).rootMultiplicity x at h
    omega
  have b_rm : 3≤(D.gj 1).rootMultiplicity x := by
    have h := (le_rootMultiplicity_iff bn).mpr (B6407HighThreeProfile.native_middle_contact i)
    change 2*D.k i-3≤(D.gj 1).rootMultiplicity x at h
    omega
  have cn (a u : K[X]) (un : u≠0) (u2 : u^2=(a*c).derivative) : c≠0 :=
    fun z => pow_ne_zero _ un (by rw [u2,z,mul_zero,derivative_zero])
  have cmin (cn : c≠0) : 5≤ c.rootMultiplicity x := by
    have h := (le_rootMultiplicity_iff cn).mpr (native_shifted_slope_contact i)
    change 2*D.k i-1≤ c.rootMultiplicity x at h
    omega
  have pCost : planeMap P=0 ∨ 7≤2*ord x (planeMap P)+ord x V := by
    by_cases pn : P=0
    · exact Or.inl (by rw [pn,map_zero])
    have m := mixed_wronskian_contact x (D.gj 2) c U δ P (2*D.k i-4) (2*D.k i)
      un dn pn ps da dc
    rw [←v] at m
    have h := cmin (cn (D.gj 2) P pn ps)
    right
    rw [ord_algebraMap]
    apply le_trans _ m
    apply le_min <;> omega
  have rCost : planeMap R=0 ∨ 9≤2*ord x (planeMap R)+ord x V := by
    by_cases rn : R=0
    · exact Or.inl (by rw [rn,map_zero])
    have m := mixed_wronskian_contact x (D.gj 1) c U δ R (2*D.k i-2) (2*D.k i)
      un dn rn rs db dc
    rw [←v] at m
    have h := cmin (cn (D.gj 1) R rn rs)
    right
    rw [ord_algebraMap]
    apply le_trans _ m
    apply le_min <;> omega
  have qCost : 5≤2*ord x (planeMap q)+ord x V := by
    let a := planeMap (D.gj 2)
    let b := planeMap (D.gj 1)
    let aD := rationalDerivative (a*V)
    let bD := rationalDerivative (b*V)
    have eq : (planeMap q)^2*V=a*bD+b*aD := native_square_plane_q_product S q q2 (D.y i)
    have en : (planeMap q)^2*V≠0 := mul_ne_zero (pow_ne_zero _ (nz _ qn)) Vn
    obtain ⟨ac,bc⟩ := native_high_shifted_contacts S i (by omega)
    have aa : 1≤ ord x a := by change 1≤ ord x (planeMap (D.gj 2)); rw [ord_algebraMap]; omega
    have bb : 3≤ ord x b := by change 3≤ ord x (planeMap (D.gj 1)); rw [ord_algebraMap]; omega
    have abnd : aD=0 ∨ 2≤ ord x aD := by
      have r : (2:ℤ)≤↑(2*D.k i-4:ℕ) := by omega
      exact ac.imp_right (r.trans ·)
    have bbnd : bD=0 ∨ 4≤ ord x bD := by
      have r : (4:ℤ)≤↑(2*D.k i-2:ℕ) := by omega
      exact bc.imp_right (r.trans ·)
    have cost := general_ord_add_lower x (eq ▸ en)
      (bound_on_product x a bD (nz _ D.g2_ne_zero) 1 4 aa bbnd)
      (bound_on_product x b aD (nz _ bn) 3 2 bb abnd)
    rw [←eq,ord_mul x (pow_ne_zero _ (nz _ qn)) Vn,ord_pow x (nz _ qn)] at cost
    exact cost
  exact ⟨pCost,qCost,rCost⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceGeneralPoleContacts6407
