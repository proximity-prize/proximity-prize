import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlaneGeometry6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
set_option Elab.async false
/-!
Second-order constraint supplied by the square root of the corrected
quartic. We keep the pole order of the translated representative and
differentiate only after clearing the leading coefficient.
-/
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom

private theorem polar_square41 (a b c M γ R T q p V g y d f : G)
    (an : a≠0)
    (ab : a*b=M*(f^2*y))
    (locator : M*d^4=γ^4*y+g^4)
    (wr : q=f*g^2)
    (norm : (a*V^4+b*V^2+c)/a=M^3*R^4+M^4*T^4)
    (line : q*V+p=M*a*(γ*R)^2) :
    (γ^2*a*(V+M*T)^2+(M*f)*d^2*V)^2=γ^4*a*c+M*p^2 := by
  have h := (div_eq_iff an).mp norm
  have sh : (V+M*T)^4=V^4+(M*T)^4 := add_pow_char_pow V (M*T) 2 2
  have pr : q^2*V^2+p^2=M^2*a^2*(γ*R)^4 := by
    have r := congrArg (fun w : G => w^2) line
    rw [add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,←pow_mul] at r
    exact r
  have ax : (M*f)^2*d^4=γ^4*a*b+M*q^2 := by
    rw [mul_assoc (γ^4) a b,ab,wr]
    linear_combination M*f^2*locator
  have out : γ^4*a^2*(V^4+(M*T)^4)+((M*f)^2*d^4)*V^2 =
      γ^4*a*c+M*p^2 := by
    rw [ax]
    linear_combination γ^4*a*h + M*pr + (γ^4*a^2*M^4*T^4+γ^4*a^2*M^3*R^4-
      γ^4*a*c-M*p^2)*CharTwo.two_eq_zero (R:=G)
  rw [add_pow_char _ _ 2]
  calc
    _ = γ^4*a^2*(V+M*T)^4+((M*f)^2*d^4)*V^2 := by ring
    _ = _ := by rw [sh]; exact out

private theorem nonnegative_derivative41 (x : L) {u : G} (h : 0≤ord x u) :
    0≤ord x (∂ u) := by
  by_cases z : u=0
  · rw [z,general_derivative_zero,general_ord_zero]
  by_cases dn : ∂ u=0
  · rw [dn,general_ord_zero]
  have lo := rational_derivative_lower_order x z dn
  omega
private theorem nonnegative_mul41 (x : L) {a b : G}
    (ha : 0≤ord x a) (hb : 0≤ord x b) : 0≤ord x (a*b) := by
  by_cases za : a=0
  · rw [za,zero_mul,general_ord_zero]
  by_cases zb : b=0
  · rw [zb,mul_zero,general_ord_zero]
  rw [ord_mul _ za zb]
  omega
private theorem nonnegative_add41 (x : L) {a b : G}
    (ha : 0≤ord x a) (hb : 0≤ord x b) : 0≤ord x (a+b) := by
  by_cases z : a+b=0
  · rw [z,general_ord_zero]
  simpa using general_ord_add_lower x z (Or.inr ha) (Or.inr hb)
private theorem nonnegative_square41 (x : L) {a : G} (ha : 0≤ord x a) : 0≤ord x (a^2) := by
  rw [pow_two]
  exact nonnegative_mul41 x ha ha

theorem polar_second_order41 (x : L) (a b c M γ R T q p V g y d f Q : G)
    (an : a≠0) (Mn : M≠0) (fn : f≠0) (dn : d≠0) (qn : Q≠0)
    (ab : a*b=M*(f^2*y))
    (locator : M*d^4=γ^4*y+g^4)
    (wr : q=f*g^2)
    (norm : (a*V^4+b*V^2+c)/a=M^3*R^4+M^4*T^4)
    (line : q*V+p=M*a*(γ*R)^2)
    (dq : ∂ (M*f)=Q^2)
    (a0 : 0≤ord x a) (m0 : 0≤ord x M) (g0 : 0≤ord x γ)
    (c0 : 0≤ord x c) (p0 : 0≤ord x p) (d0 : 0≤ord x d)
    (mf0 : 0≤ord x M+ord x f) (da : 0≤ord x (∂ (a*V))) (vn : V≠0) :
    -ord x V ≤ ord x a+2*ord x d+2*ord x Q := by
  let root := γ^2*a*(V+M*T)^2+(M*f)*d^2*V
  let aux := M*f*d^2
  have eq : root^2=γ^4*a*c+M*p^2 := polar_square41 a b c M γ R T q p V g y d f an ab locator wr norm line
  have nonneg : 0≤ord x root := by
    have hg : 0≤ord x (γ^4) := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul]
      exact nonnegative_square41 x (nonnegative_square41 x g0)
    have h : 0≤ord x (root^2) := by
      rw [eq]
      exact nonnegative_add41 x (nonnegative_mul41 x (nonnegative_mul41 x hg a0) c0)
        (nonnegative_mul41 x m0 (nonnegative_square41 x p0))
    by_cases rn : root=0
    · rw [rn,general_ord_zero]
    rw [ord_pow x rn] at h
    omega
  have du : ∂ aux=Q^2*d^2 := by
    dsimp only [aux]
    rw [rationalDerivative_mul,rationalDerivative_square,mul_zero,add_zero,dq]
  have d0' : 0≤ord x aux := by
    dsimp only [aux]
    rw [ord_mul _ (mul_ne_zero Mn fn) (pow_ne_zero _ dn),ord_mul _ Mn fn,ord_pow _ dn]
    omega
  have auxid : a*root=(γ*a*(V+M*T))^2+aux*(a*V) := by
    dsimp only [root,aux]
    ring
  have id : Q^2*d^2*(a*V)=∂ (a*root)+aux*∂ (a*V) := by
    rw [auxid,rationalDerivative_add,rationalDerivative_square,zero_add,rationalDerivative_mul,
      du,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have h := nonnegative_add41 x (nonnegative_derivative41 x (nonnegative_mul41 x a0 nonneg))
    (nonnegative_mul41 x d0' da)
  rw [← id,ord_mul _ (mul_ne_zero (pow_ne_zero _ qn) (pow_ne_zero _ dn)) (mul_ne_zero an vn),
    ord_mul _ (pow_ne_zero _ qn) (pow_ne_zero _ dn),ord_pow _ qn,ord_pow _ dn,ord_mul _ an vn] at h
  omega


theorem polar_den_unit41 (x : L) (M γ y d g : G)
    (Mn : M≠0) (cn : γ≠0) (yn : y≠0) (dn : d≠0) (gn : g≠0)
    (locator : M*d^4=γ^4*y+g^4)
    (m0 : 0≤ord x M) (g0 : ord x γ=0) (d0 : 0≤ord x d)
    (y0 : ord x y=0 ∨ ord x y=1) (pos : 0<ord x g) : ord x d=0 := by
  have cmp : ord x (γ^4*y)<ord x (g^4) := by
    rw [ord_mul _ (pow_ne_zero _ cn) yn,ord_pow _ cn,ord_pow _ gn]
    omega
  have h := (ord_add_of_lt x (mul_ne_zero (pow_ne_zero _ cn) yn) (pow_ne_zero _ gn) cmp).2
  rw [←locator,ord_mul _ Mn (pow_ne_zero _ dn),ord_pow _ dn,
      ord_mul _ (pow_ne_zero _ cn) yn,ord_pow _ cn] at h
  omega

theorem right_quartic_order41 (x : L) (M R T : G)
    (Mn : M≠0) (Rn : R≠0) (Tn : T≠0) (e piBound : ℤ)
    (me : ord x M=e) (eh : e≤1) (wn : R^4+M*T^4≠0)
    (wl : -piBound ≤ ord x (R^4+M*T^4))
    (to1 : -(piBound+1) ≤ 4*ord x T) : -piBound-1+e ≤ 4*ord x R := by
  have eq : R^4+M*T^4+M*T^4=R^4 := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have low := min_le_ord_add x wn (mul_ne_zero Mn (pow_ne_zero _ Tn))
    (show R^4+M*T^4+M*T^4≠0 from eq.symm ▸ pow_ne_zero _ Rn)
  rw [eq,ord_mul _ Mn (pow_ne_zero _ Tn),ord_pow _ Tn,ord_pow _ Rn] at low
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
