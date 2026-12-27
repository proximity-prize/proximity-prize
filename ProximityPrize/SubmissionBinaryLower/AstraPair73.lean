import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaPoleForms6407

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial
set_option maxHeartbeats 1200000
variable {F : Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]

-- In characteristic two the quotient rule has numerator (p*q)'.
-- This definition also works over imperfect fields.
local notation "ι₇₃" => algebraMap F[X] E
noncomputable def derivative73 (v : E) : E :=
  let R := ratModel v
  ι₇₃ (R.num*R.denom).derivative / (ι₇₃ R.denom)^2

omit [CharP F 2] in
private theorem inj73 {p : F[X]} (pn : p ≠ 0) : ι₇₃ p ≠ 0 := fun h =>
  pn ((IsFractionRing.injective F[X] E) (by simpa using h))

theorem derivative73_eq [PerfectRing F 2] (v : E) : derivative73 v = rationalDerivative v := by
  let R := ratModel v
  have rep : ι₇₃ R.num / ι₇₃ R.denom = v := by
    apply ratModel.injective
    rw [map_div₀,AlgEquiv.commutes,AlgEquiv.commutes,RatFunc.num_div_denom]
  exact (rationalDerivative_fraction _ _ (inj73 R.denom_ne_zero)).symm.trans
    (congrArg rationalDerivative rep)

theorem lower73 (x : F) {v : E} (vn : v ≠ 0) (dn : derivative73 v ≠ 0) :
    ord x v - ord x v % 2 ≤ ord x (derivative73 v) := by
  let R := ratModel v
  have rn : R ≠ 0 := (map_ne_zero_iff ratModel ratModel.injective).mpr vn
  have pq := mul_ne_zero (RatFunc.num_ne_zero rn) R.denom_ne_zero
  have dp : (R.num*R.denom).derivative ≠ 0 := by
    intro z
    apply dn
    change ι₇₃ (R.num*R.denom).derivative / (ι₇₃ R.denom)^2 = 0
    rw [z,map_zero,zero_div]
  have low := (derivative_order_at_place x _ pq dp).1
  rw [rootMultiplicity_mul pq] at low
  change (R.num.rootMultiplicity x : ℤ) - R.denom.rootMultiplicity x -
    (((R.num.rootMultiplicity x : ℤ) - R.denom.rootMultiplicity x) % 2) ≤
    ord x (ι₇₃ (R.num*R.denom).derivative / (ι₇₃ R.denom)^2)
  rw [ord_div x (inj73 dp) (pow_ne_zero _ (inj73 R.denom_ne_zero)),
      ord_pow x (inj73 R.denom_ne_zero),ord_algebraMap,ord_algebraMap]
  omega

theorem pair73_general {x : F} {δ H B A : E}
    (dn : δ ≠ 0) (hn : H ≠ 0) (bn : B ≠ 0)
    (lo : 1 ≤ ord x δ) (hh : ord x H = 4) (bb : ord x B = 0)
    (aa : A = 0 ∨ 0 ≤ ord x A)
    (eq : derivative73 (δ*H) + B*δ^2 + A*δ^4 = 0) :
    3 ≤ ord x δ := by
  have mid := mul_ne_zero bn (pow_ne_zero 2 dn)
  have om : ord x (B*δ^2) = 2*ord x δ := by
    rw [ord_mul x bn (pow_ne_zero 2 dn), bb, ord_pow x dn]; simp
  by_contra! h
  have ltD (d : derivative73 (δ*H) ≠ 0) :
      ord x (B*δ^2) < ord x (derivative73 (δ*H)) := by
    have low := lower73 x (mul_ne_zero dn hn) d
    rw [ord_mul x dn hn, hh] at low
    omega
  have first : derivative73 (δ*H) + B*δ^2 ≠ 0 ∧
      ord x (derivative73 (δ*H) + B*δ^2) = ord x (B*δ^2) := by
    by_cases zero : derivative73 (δ*H) = 0
    · simpa only [zero, zero_add, and_true] using And.intro mid (rfl : ord x (B*δ^2) = _)
    rw [add_comm]
    exact ord_add_of_lt x mid zero (ltD zero)
  rcases aa with az|an
  · rw [az, zero_mul, add_zero] at eq
    exact first.1 eq
  have last : A*δ^4 ≠ 0 := by
    intro z
    rw [z, add_zero] at eq
    exact first.1 eq
  have nz : A ≠ 0 := left_ne_zero_of_mul last
  have cmp := congrArg (ord x) (eq_neg_of_add_eq_zero_left eq)
  rw [first.2, om, ord_neg x last, ord_mul x nz (pow_ne_zero 4 dn), ord_pow x dn] at cmp
  norm_num at cmp
  omega

-- The rational derivative in B6407NativePlace has a PerfectRing argument.
theorem pair73 [PerfectRing F 2] {x : F} {δ H B A : E}
    (dn : δ ≠ 0) (hn : H ≠ 0) (bn : B ≠ 0)
    (lo : 1 ≤ ord x δ) (hh : ord x H = 4) (bb : ord x B = 0)
    (aa : A = 0 ∨ 0 ≤ ord x A)
    (eq : rationalDerivative (δ*H) + B*δ^2 + A*δ^4 = 0) :
    3 ≤ ord x δ := by
  exact pair73_general dn hn bn lo hh bb aa (by rw [derivative73_eq]; exact eq)

namespace Astra73
def H (a b c t : F) := a*t^4+b*t^2+c
variable (d : F → F) (plus : ∀ x y, d (x+y) = d x + d y)
  (prod : ∀ x y, d (x*y) = d x*y+x*d y)
  (a b c P U V Z L δ : F)
include prod in
theorem syzygy : a*d (b*c)+b*d (a*c)+c*d (a*b) = 0 := by
  simp only [prod]
  grind

theorem determinant (Q R S : F) (s : a*S+b*R+c*Q = 0) :
    Q^2*H a b c P + a*(R^2+Q*S) = (Q*P^2+R)*(a*(Q*P^2+R)+b*Q) := by
  unfold H
  grind

-- (3), cleared of the denominator a.
theorem exceptional (Q R S : F) (s : a*S+b*R+c*Q = 0) :
    let J := Q*V^2+R
    J*(a*J+Q*b) = a*(R^2+Q*S)+Q^2*H a b c V := by
  dsimp only
  rw [add_comm (a*(R^2+Q*S)), mul_comm Q b]
  exact (determinant a b c V Q R S s).symm

theorem center (p q r N K : F) (qn : q ≠ 0)
    (s : a*r^2+b*p^2+c*q^2 = 0) (det : p^2+q*r=(N*K)^2) :
    H a b c (p/q) = a*(N*K/q)^4 := by
  have sq := congrArg (fun z : F => z^2) det
  rw [CharTwo.add_sq, mul_pow] at sq
  have h := determinant a b c (p/q) (q^2) (p^2) (r^2) s
  rw [show q^2*(p/q)^2+p^2=0 by
        rw [← mul_pow, mul_div_cancel₀ _ qn, CharTwo.add_self_eq_zero],
      zero_mul, sq] at h
  rw [div_pow, ← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero 4 qn)).2
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, pow_mul]
  grind

theorem exceptional_div (Q R S W : F) (an : a ≠ 0) (s : a*S+b*R+c*Q = 0)
    (det : R^2+Q*S=W^4) :
    let J := Q*V^2+R
    J*(J+Q*b/a) = W^4+Q^2*H a b c V/a := by
  dsimp only
  have e := exceptional a b c V Q R S s
  dsimp only at e
  rw [det] at e
  field_simp
  grind

include prod
theorem sq_zero (x : F) : d (x^2) = 0 := by
  rw [pow_two, prod, mul_comm (d x), CharTwo.add_self_eq_zero]
theorem fourth_zero (x : F) : d (x^4) = 0 := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_zero d prod]

theorem contact_expand (h : F) :
    a*d (U*h) = d (a*U)*h + U*d (a*h) := by
  simp only [prod]
  grind

include plus
theorem derivative_H : d (a*H a b c P) = d (a*b)*P^2+d (a*c) := by
  simp only [H, prod, plus, sq_zero d prod, fourth_zero d prod]
  grind

-- (1)
theorem contact (q p : F) (hq : d (a*b) = q^2) (hp : d (a*c) = p^2)
    (h : d ((P+V)*H a b c P) = 0) :
    (q*P+p)^2*(P+V) = H a b c P*d (a*(P+V)) := by
  have eq := contact_expand d prod a (P+V) (H a b c P)
  rw [h, mul_zero, derivative_H d plus prod, hq, hp] at eq
  rw [CharTwo.add_sq, mul_pow]
  grind

-- (2), including its un-specialized identity.
theorem normalized :
    let T := Z^4+L^4
    let h := b*Z^2+a*T
    d (b*U)*h + d (a*b)*U*T = b*d (U*h) := by
  dsimp only
  simp only [prod, plus, sq_zero d prod, fourth_zero d prod]
  grind

theorem normalized_contact (h0 : d (U*(b*Z^2+a*(Z^4+L^4))) = 0) :
    d (b*U)*(b*Z^2+a*(Z^4+L^4)) = d (a*b)*U*(Z^4+L^4) := by
  have e := normalized d plus prod a b U Z L
  dsimp only at e
  rw [h0, mul_zero] at e
  grind

-- (4)
theorem difference :
    d ((U+δ)*H a b c (P+δ)) + d (U*H a b c P) =
      d (δ*H a b c (P+δ)) + d (b*U)*δ^2 + d (a*U)*δ^4 := by
  have add4 : (P+δ)^4 = P^4+δ^4 := by
    simp only [show (4:ℕ) = 2*2 by decide, pow_mul, CharTwo.add_sq]
  simp only [H, plus, prod, fourth_zero d prod, sq_zero d prod, add4, CharTwo.add_sq]
  grind

theorem pair_equation (h₁ : d ((U+δ)*H a b c (P+δ)) = 0)
    (h₂ : d (U*H a b c P) = 0) :
    d (δ*H a b c (P+δ)) + d (b*U)*δ^2 + d (a*U)*δ^4 = 0 := by
  rw [← difference d plus prod, h₁, h₂, add_zero]
omit plus prod in
theorem costOut : (20000:ℕ)^2+10000^2+10000^2+200000000 ≤ 100000000*8 := by decide
omit plus prod in
theorem costGrid : (70500:ℕ)^2+20000^2+10000^2+10000^2+200000000 ≤
    100000000*19+3870250000 := by decide
omit plus prod in
theorem costExceptional : (70500:ℕ)^2+10000^2+20000^2+10000^2+10000^2+200000000 ≤
    100000000*20+3870250000 := by decide
end Astra73
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
