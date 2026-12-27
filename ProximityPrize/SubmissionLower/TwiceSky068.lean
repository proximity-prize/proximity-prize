-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky067
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzStamp -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Stamp
def tint : Polynomial L →+* Row := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)
def dye : Polynomial L →+* Wall := Polynomial.C.comp tint
theorem tint_C (a : L) : tint (Polynomial.C a) = MvPolynomial.C a := Polynomial.eval₂_C ..
theorem tint_X : tint Polynomial.X = MvPolynomial.X 1 := Polynomial.eval₂_X ..
theorem tint_ne {P : Polynomial L} (hn : P ≠ 0) : tint P ≠ 0 := by
  let E : Row →+* Polynomial L := MvPolynomial.eval₂Hom Polynomial.C ![0,Polynomial.X]
  have he : E.comp tint = RingHom.id (Polynomial L) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,tint_C,RingHom.id_apply]
      exact MvPolynomial.eval₂Hom_C ..
    · rw [RingHom.comp_apply,tint_X,RingHom.id_apply]
      exact MvPolynomial.eval₂Hom_X' ..
  intro hz
  apply hn
  rw [← RingHom.id_apply (α := Polynomial L) P,← he,RingHom.comp_apply,hz,map_zero]
theorem tint_degree (P : Polynomial L) (i : Fin 2) :
    degreeOf i (tint P) ≤ P.natDegree * degreeOf i (MvPolynomial.X 1 : Row) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  rw [map_mul,tint_C,map_pow,tint_X]
  refine (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_C,zero_add]
  exact (degreeOf_pow_le ..).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp hd)))
theorem tint_zero (P : Polynomial L) : degreeOf 0 (tint P) = 0 := by
  have h := tint_degree P 0
  rw [degreeOf_X_of_ne (by decide),mul_zero] at h
  exact Nat.eq_zero_of_le_zero h
theorem dye_band {P : Polynomial L} {n : ℕ} (hd : P.natDegree ≤ n) :
    Band 0 0 n (dye P) := by
  have h := tint_degree P 1
  rw [degreeOf_X_self,mul_one] at h
  exact Band.C (tint_zero P).le (h.trans hd)
theorem dye_coeff (P : Polynomial L) : (dye P).coeff 0 = tint P := Polynomial.coeff_C_zero
theorem dye_read (P u : Polynomial L) (z : L) :
    pour u z (dye P) = Polynomial.C (P.eval z) := by
  rw [dye,RingHom.comp_apply,pour_C]
  have he : (fall u z).comp tint = Polynomial.C.comp (Polynomial.evalRingHom z) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,tint_C,RingHom.comp_apply,Polynomial.coe_evalRingHom,
        Polynomial.eval_C]
      exact MvPolynomial.eval₂Hom_C ..
    · rw [RingHom.comp_apply,tint_X,RingHom.comp_apply,Polynomial.coe_evalRingHom,
        Polynomial.eval_X]
      exact MvPolynomial.eval₂Hom_X' ..
  exact DFunLike.congr_fun he P
theorem time_band : Band 0 0 0 Polynomial.X := by
  intro j
  rw [Polynomial.coeff_X]
  split <;> simp
end Stamp
end Sheet
end Quartz71
end
end

/- QuartzRigidData -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open K1_14 (L liftPoly)
open scoped Classical Polynomial
namespace Rigid
open Polynomial
structure Data (R : Type) where
  k : R
  l : R
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R
  h : R
namespace Data
variable {R S : Type} [CommRing R] [CommRing S]
def map (φ : R →+* S) (D : Data R) : Data S :=
  ⟨φ D.k,φ D.l,φ D.a,φ D.b,φ D.c,φ D.d,φ D.e,φ D.f,φ D.g,φ D.h⟩
def alpha (D : Data R) := D.a*D.l^2 - D.c*D.k*D.l - D.d*D.k^2
def beta (D : Data R) :=
  5*D.alpha^2 + 2*(-D.a*D.l^2 + (D.b+3*D.c)*D.k*D.l+4*D.d*D.k^2)*D.alpha +
    4*D.k*D.l*(D.e*D.l^3 + D.f*D.k*D.l^2 + D.g*D.k^2*D.l + D.h*D.k^3)
def lower (D : Data R) (u : R) := u^3*(D.l*u-D.k)
def first (D : Data R) (u v : R) := -D.a*u^2 + D.c*u^3 + D.d*u^4 + D.k*u^2*v
def next (D : Data R) (u v : R) :=
  D.e*u + D.f*u^2 + D.g*u^3 + D.h*u^4 + (D.a*u+D.b*u^2)*v
def residual (D : Data R) (t u v : R) := D.lower u+t*D.first u v+t^2*D.next u v
def one (D : Data R) (U M : R) := D.l*U-D.k*M
def two (D : Data R) (T U M : R) := 2*D.k*D.l*D.one U M-T*D.alpha*M
def three (D : Data R) (T U M : R) := 6*D.k^2*D.l*D.two T U M+T^2*D.beta*M
theorem map_alpha (φ : R →+* S) (D : Data R) : φ D.alpha = (D.map φ).alpha := by
  simp only [alpha,map,map_sub,map_mul,map_pow]
theorem map_beta (φ : R →+* S) (D : Data R) : φ D.beta = (D.map φ).beta := by
  simp only [beta,map_alpha,map,map_add,map_mul,map_pow,map_neg,map_ofNat]
theorem map_one (φ : R →+* S) (D : Data R) (U M : R) :
    φ (D.one U M) = (D.map φ).one (φ U) (φ M) := by
  simp only [one,map,map_sub,map_mul]
theorem map_two (φ : R →+* S) (D : Data R) (T U M : R) :
    φ (D.two T U M) = (D.map φ).two (φ T) (φ U) (φ M) := by
  simp only [two,map_alpha,map_one,map,map_sub,map_mul,map_ofNat]
theorem map_three (φ : R →+* S) (D : Data R) (T U M : R) :
    φ (D.three T U M) = (D.map φ).three (φ T) (φ U) (φ M) := by
  simp only [three,map_beta,map_two,map,map_add,map_mul,map_pow,map_ofNat]
end Data
end Rigid
end Quartz71
end
end

/- QuartzStampBand -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
open Rigid
variable {P Q : Wall} {u w n : ℕ}
theorem Band.sub (hp : Band 0 u v P) (hq : Band 0 u v Q) : Band 0 u v (P-Q) := by
  intro j
  rw [Polynomial.coeff_sub]
  exact ⟨(degreeOf_sub_le ..).trans (max_le (hp j).1 (hq j).1),
    (degreeOf_sub_le ..).trans (max_le (hp j).2 (hq j).2)⟩
theorem Band.neg (hp : Band 0 u v P) : Band 0 u v (-P) := by
  intro j
  rw [Polynomial.coeff_neg,degreeOf_neg,degreeOf_neg]
  exact hp _
theorem Band.numeral (n : ℕ) : Band 0 0 0 (n : Wall) := by
  rw [← map_natCast Polynomial.C,← map_natCast (MvPolynomial.C : L →+* Row)]
  exact Band.C (by rw [degreeOf_C]) (by rw [degreeOf_C])
namespace Stamp
structure Sized (D : Data Wall) (n : ℕ) : Prop where
  k : Band 0 0 n D.k
  l : Band 0 0 n D.l
  a : Band 0 0 n D.a
  b : Band 0 0 n D.b
  c : Band 0 0 n D.c
  d : Band 0 0 n D.d
  e : Band 0 0 n D.e
  f : Band 0 0 n D.f
  g : Band 0 0 n D.g
  h : Band 0 0 n D.h
variable {D : Data Wall}
theorem Sized.alpha (hd : Sized D n) : Band 0 0 (3*n) D.alpha := by
  refine Band.sub (Band.sub ?_ ?_) ?_
  · exact (hd.a.mul (hd.l.pow 2)).mono le_rfl (by omega)
  · exact ((hd.c.mul hd.k).mul hd.l).mono le_rfl (by omega)
  · exact (hd.d.mul (hd.k.pow 2)).mono le_rfl (by omega)
theorem Sized.beta (hd : Sized D n) : Band 0 0 (6*n) D.beta := by
  have h₂ : Band 0 0 0 (2 : Wall) := Band.numeral 2
  have h₃ : Band 0 0 0 (3 : Wall) := Band.numeral 3
  have h₄ : Band 0 0 0 (4 : Wall) := Band.numeral 4
  have h₅ : Band 0 0 0 (5 : Wall) := Band.numeral 5
  have hs : Band 0 0 (3*n)
      (-D.a*D.l^2+(D.b+3*D.c)*D.k*D.l+4*D.d*D.k^2) := by
    refine Band.add (Band.add ?_ ?_) ?_
    · exact (hd.a.neg.mul (hd.l.pow 2)).mono le_rfl (by omega)
    · exact (((hd.b.add ((h₃.mul hd.c).mono le_rfl (by omega))).mul hd.k).mul hd.l).mono
        le_rfl (by omega)
    · exact ((h₄.mul hd.d).mul (hd.k.pow 2)).mono le_rfl (by omega)
  have ht : Band 0 0 (4*n)
      (D.e*D.l^3 + D.f*D.k*D.l^2 + D.g*D.k^2*D.l + D.h*D.k^3) := by
    refine Band.add (Band.add (Band.add ?_ ?_) ?_) ?_
    · exact (hd.e.mul (hd.l.pow 3)).mono le_rfl (by omega)
    · exact ((hd.f.mul hd.k).mul (hd.l.pow 2)).mono le_rfl (by omega)
    · exact ((hd.g.mul (hd.k.pow 2)).mul hd.l).mono le_rfl (by omega)
    · exact (hd.h.mul (hd.k.pow 3)).mono le_rfl (by omega)
  refine Band.add (Band.add ?_ ?_) ?_
  · exact (h₅.mul (hd.alpha.pow 2)).mono le_rfl (by omega)
  · exact ((h₂.mul hs).mul hd.alpha).mono le_rfl (by omega)
  · exact (((h₄.mul hd.k).mul hd.l).mul ht).mono le_rfl (by omega)
variable {U M : Wall}
theorem Sized.one (hd : Sized D n) (hy : Band 0 1 1 U) (hm : Band 0 0 0 M) :
    Band 0 1 (n+2) (D.one U M) :=
  ((hd.l.mul hy).mono (by decide) (by omega)).sub ((hd.k.mul hm).mono (by decide) (by omega))
theorem Sized.two (hd : Sized D n) (hy : Band 0 1 1 U) (hm : Band 0 0 0 M) :
    Band 0 1 (3*(n+2)) (D.two Polynomial.X U M) := by
  have h₂ : Band 0 0 0 (2 : Wall) := Band.numeral 2
  exact ((((h₂.mul hd.k).mul hd.l).mul (hd.one hy hm)).mono (by decide) (by omega)).sub
    (((time_band.mul hd.alpha).mul hm).mono (by decide) (by omega))
theorem Sized.three (hd : Sized D n) (hy : Band 0 1 1 U) (hm : Band 0 0 0 M) :
    Band 0 1 (6*(n+2)) (D.three Polynomial.X U M) := by
  have h₆ : Band 0 0 0 (6 : Wall) := Band.numeral 6
  exact ((((h₆.mul (hd.k.pow 2)).mul hd.l).mul (hd.two hy hm)).mono (by decide) (by omega)).add
    ((((time_band.pow 2).mul hd.beta).mul hm).mono (by decide) (by omega))
end Stamp
end Sheet
end Quartz71
end
end

/- QuartzStampForce -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Stamp
open Rigid
structure Ground (U M : Wall) : Prop where
  up : Band 0 1 1 U
  down : Band 0 0 0 M
  level : degreeOf 0 (U.eval 0) = 1
  nz : M.eval 0 ≠ 0
variable {U M : Wall}
theorem Ground.top (h : Ground U M) : U.eval 0 ≠ 0 := by
  intro he
  have ht := h.level
  rw [he,degreeOf_zero] at ht
  exact Nat.zero_ne_one ht
theorem Ground.bottom (h : Ground U M) : degreeOf 0 (M.eval 0) = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact Nat.eq_zero_of_le_zero (h.down 0).1
theorem Ground.one_ne (h : Ground U M) {a b : Polynomial L} (hn : a ≠ 0 ∨ b ≠ 0) :
    tint b*U.eval 0-tint a*M.eval 0 ≠ 0 := by
  intro he
  have ht := sub_eq_zero.mp he
  by_cases hb : b = 0
  · rw [hb,map_zero,zero_mul] at ht
    exact mul_ne_zero (tint_ne (hn.resolve_right (not_not.mpr hb))) h.nz ht.symm
  have hu := congrArg (degreeOf 0) ht
  rw [degreeOf_mul_eq (tint_ne hb) h.top,tint_zero,h.level] at hu
  have hv := degreeOf_mul_le 0 (tint a) (M.eval 0)
  rw [tint_zero,h.bottom] at hv
  omega
def quad {R : Type} [CommRing R] (a b c U M : R) := c*U^2 + (b*U*M+a*M^2)
theorem Ground.quad_ne (h : Ground U M) {a b c : Polynomial L}
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    quad (tint a) (tint b) (tint c) (U.eval 0) (M.eval 0) ≠ 0 := by
  have h₀ : degreeOf 0 (tint a*M.eval 0^2) ≤ 0 := by
    refine (degreeOf_mul_le ..).trans ?_
    rw [tint_zero,degreeOf_pow_eq _ _ _ h.nz,h.bottom]
  unfold quad
  by_cases hc : c = 0
  · rw [hc,map_zero,zero_mul,zero_add]
    by_cases hb : b = 0
    · rw [hb,map_zero,zero_mul,zero_mul,zero_add]
      exact mul_ne_zero (tint_ne (by tauto : a ≠ 0)) (pow_ne_zero _ h.nz)
    have h₁ : degreeOf 0 (tint b*U.eval 0*M.eval 0) = 1 := by
      rw [degreeOf_mul_eq (mul_ne_zero (tint_ne hb) h.top) h.nz,
        degreeOf_mul_eq (tint_ne hb) h.top,h.bottom,h.level,tint_zero]
    intro hz
    have he := degreeOf_add_eq_of_degreeOf_lt (h₀.trans_lt (show 0 < degreeOf 0 (tint b*U.eval 0*M.eval 0) by rw [h₁]; decide))
    rw [hz,degreeOf_zero,h₁] at he
    exact Nat.zero_ne_one he
  have h₁ : degreeOf 0 (tint b*U.eval 0*M.eval 0) ≤ 1 := by
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_mul_le ..) le_rfl).trans ?_)
    rw [tint_zero,h.level,h.bottom]
  have h₂ : degreeOf 0 (tint c*U.eval 0^2) = 2 := by
    rw [degreeOf_mul_eq (tint_ne hc) (pow_ne_zero _ h.top),degreeOf_pow_eq _ _ _ h.top,
      tint_zero,h.level]
  intro hz
  have h₃ : degreeOf 0 (tint b*U.eval 0*M.eval 0+tint a*M.eval 0^2) ≤ 1 :=
    (degreeOf_add_le ..).trans (max_le h₁ (h₀.trans (by decide)))
  have he := degreeOf_add_eq_of_degreeOf_lt (h₃.trans_lt (show 1 < degreeOf 0 (tint c*U.eval 0^2) by rw [h₂]; decide))
  rw [hz,degreeOf_zero,h₂] at he
  exact (by decide : (0 : ℕ) ≠ 2) he
end Stamp
end Sheet
end Quartz71
end
end

/- QuartzRigid -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open K1_14 (L liftPoly)
open scoped Classical
namespace Rigid
open Polynomial
theorem double_nz : (2 : L) ≠ 0 := by
  change ((2 : ℕ) : L) ≠ 0
  rw [Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
theorem six_nz : (6 : L) ≠ 0 := by
  change ((6 : ℕ) : L) ≠ 0
  rw [Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
theorem deriv₁ (u : Polynomial L) : u.derivative.eval 0 = u.coeff 1 := by
  rw [← coeff_zero_eq_eval_zero,coeff_derivative]
  simp
theorem deriv₂ (u : Polynomial L) : u.derivative.derivative.eval 0 = u.coeff 2 * 2 := by
  rw [deriv₁,coeff_derivative]
  norm_num
theorem cut₃ {u v w : Polynomial L} (hn : Polynomial.X^3 ∣ u + Polynomial.X*v + Polynomial.X^2*w) :
    u.eval 0 = 0 ∧ u.derivative.eval 0 + v.eval 0 = 0 ∧
      u.derivative.derivative.eval 0 + 2*v.derivative.eval 0 + 2*w.eval 0 = 0 := by
  have h₀ := X_pow_dvd_iff.mp hn 0 (by decide)
  have h₁ := X_pow_dvd_iff.mp hn 1 (by decide)
  have h₂ := X_pow_dvd_iff.mp hn 2 (by decide)
  rw [pow_two,mul_assoc Polynomial.X] at h₀ h₁ h₂
  simp only [coeff_add,coeff_X_mul,coeff_X_mul_zero,add_zero] at h₀ h₁ h₂
  rw [deriv₂,deriv₁,deriv₁,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero]
  refine ⟨?_,h₁,?_⟩
  · simpa using h₀
  · linear_combination 2*h₂
theorem join₃ {u : Polynomial L} (h₀ : u.eval 0 = 0) (h₁ : u.derivative.eval 0 = 0)
    (h₂ : u.derivative.derivative.eval 0 = 0) : Polynomial.X^3 ∣ u := by
  rw [ X_pow_dvd_iff]
  intro j hj
  interval_cases j
  · exact (coeff_zero_eq_eval_zero _).trans h₀
  · exact (deriv₁ _).symm.trans h₁
  · rw [deriv₂] at h₂
    exact (mul_eq_zero.mp h₂).resolve_right double_nz
end Rigid
end Quartz71
end
end

/- QuartzRigidJet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open K1_14 (L liftPoly)
open scoped Classical
namespace Rigid
open Polynomial
namespace Data
variable (D : Data L) (u : Polynomial L)
structure Step (D : Data L) (y w v : L) : Prop where
  root : D.l*y = D.k
  slope : 2*D.k*w - D.a + D.c*y + D.d*y^2 = 0
  second : 3*D.k*y*v + 10*D.k*w^2 + 2*(-D.a+(D.b+3*D.c)*y+4*D.d*y^2)*w +
    2*(D.e + D.f*y + D.g*y^2 + D.h*y^3) = 0
theorem firstJet (hy : u.eval 0 ≠ 0) (hs : D.l * u.eval 0 = D.k)
    (h : ((D.map C).lower u).derivative.eval 0 + ((D.map C).first u u.derivative).eval 0 = 0) :
    2*D.k*u.derivative.eval 0 - D.a + D.c*u.eval 0 + D.d*(u.eval 0)^2 = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hy)
  rw [mul_zero]
  simp only [lower,first,map,pow_succ,pow_zero,derivative_mul,derivative_C,
    map_sub,eval_mul,eval_add,eval_sub,eval_neg,eval_C,eval_zero,one_mul,
    zero_mul,zero_add] at h
  rw [← hs] at h ⊢
  linear_combination h
theorem secondJet (hy : u.eval 0 ≠ 0) (hs : D.l * u.eval 0 = D.k)
    (h : ((D.map C).lower u).derivative.derivative.eval 0 +
       2*((D.map C).first u u.derivative).derivative.eval 0 +
       2*((D.map C).next u u.derivative).eval 0 = 0) :
    3*D.k*u.eval 0*u.derivative.derivative.eval 0 + 10*D.k*(u.derivative.eval 0)^2 +
    2*(-D.a+(D.b+3*D.c)*u.eval 0+4*D.d*(u.eval 0)^2)*u.derivative.eval 0 +
    2*(D.e + D.f*u.eval 0 + D.g*(u.eval 0)^2 + D.h*(u.eval 0)^3) = 0 := by
  apply mul_left_cancel₀ hy
  rw [mul_zero]
  simp only [lower,first,next,map,pow_succ,pow_zero,derivative_mul,derivative_C,
    _root_.map_add,_root_.map_zero,_root_.map_sub,_root_.map_neg,eval_mul,eval_add,eval_sub,eval_neg,eval_C,eval_zero,
    one_mul,zero_mul,zero_add] at h
  rw [← hs] at h ⊢
  linear_combination h
theorem extract (hy : u.eval 0 ≠ 0)
    (h : Polynomial.X^3 ∣ (D.map C).residual Polynomial.X u u.derivative) :
    D.Step (u.eval 0) (u.derivative.eval 0) (u.derivative.derivative.eval 0) := by
  obtain ⟨h₀,h₁,h₂⟩ := cut₃ h
  simp only [lower,map,eval_mul,eval_pow,eval_sub,eval_C] at h₀
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ hy))
  exact ⟨hs,D.firstJet u hy hs h₁,D.secondJet u hy hs h₂⟩
variable {D} {y w v : L}
theorem Step.alpha_eq (hs : D.Step y w v) : D.alpha = 2*D.k*D.l^2*w := by
  have h := hs.slope
  rw [alpha,← hs.root]
  rw [← hs.root] at h
  linear_combination - D.l^2*h
theorem Step.beta_eq (hs : D.Step y w v) :
    12*D.k^3*D.l^3*v + 2*D.beta = 0 := by
  have h := hs.second
  rw [beta,hs.alpha_eq,← hs.root]
  rw [← hs.root] at h
  linear_combination 4*(D.l*y)*D.l^4*h
end Data
end Rigid
end Quartz71
end
end

/- QuartzRigidTest -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open K1_14 (L liftPoly)
open scoped Classical
namespace Rigid
open Polynomial
namespace Data
variable {D : Data L} {u : Polynomial L}
theorem join₂ {p : Polynomial L} (h₀ : p.eval 0 = 0) (h₁ : p.derivative.eval 0 = 0) :
    Polynomial.X^2 ∣ p := by
  rw [ X_pow_dvd_iff]
  intro j hj
  interval_cases j
  · exact (coeff_zero_eq_eval_zero _).trans h₀
  · exact (deriv₁ _).symm.trans h₁
def TrueAt (D : Data L) (u : Polynomial L) :=
  D.Step (u.eval 0) (u.derivative.eval 0) (u.derivative.derivative.eval 0)
theorem TrueAt.first (h : D.TrueAt u) : Polynomial.X ∣ (D.map C).one u 1 := by
  rw [ X_dvd_iff,coeff_zero_eq_eval_zero]
  simp only [one,map,eval_sub,eval_mul,eval_C,eval_one,mul_one]
  exact sub_eq_zero.mpr (Step.root h)
theorem TrueAt.second (h : D.TrueAt u) : Polynomial.X^2 ∣ (D.map C).two Polynomial.X u 1 := by
  apply join₂
  · simp only [two,one,map,eval_sub,eval_mul,eval_C,eval_one,mul_one,
      eval_X,Step.root h,sub_self,mul_zero,zero_mul]
  · rw [two,← map_alpha]
    simp only [one,map,map_sub,derivative_mul,derivative_one,derivative_X,derivative_C,
      derivative_ofNat,eval_sub,eval_mul,eval_C,eval_zero,eval_one,eval_ofNat,
      mul_zero,zero_mul,one_mul,mul_one,zero_add,add_zero,sub_zero]
    rw [Step.alpha_eq h]
    ring
theorem TrueAt.third (h : D.TrueAt u) : Polynomial.X^3 ∣ (D.map C).three Polynomial.X u 1 := by
  let t := (D.map C).two Polynomial.X u 1
  have h₀ : t.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact X_pow_dvd_iff.mp h.second 0 (by decide)
  have h₁ : t.derivative.eval 0 = 0 := by
    rw [deriv₁]
    exact X_pow_dvd_iff.mp h.second 1 (by decide)
  have h₂ : t.derivative.derivative.eval 0 = 2*D.k*D.l^2*u.derivative.derivative.eval 0 := by
    unfold t
    rw [two,← map_alpha]
    simp only [one,map,map_sub,map_add,map_zero,derivative_mul,derivative_one,derivative_X,
      derivative_C,derivative_ofNat,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero,
      eval_mul,eval_C,eval_ofNat]
    ring
  rw [three,← map_beta]
  change Polynomial.X^3 ∣ 6*C D.k^2*C D.l*t+Polynomial.X^2*C D.beta*1
  apply join₃
  · simp [h₀]
  · simp [derivative_mul,h₀,h₁,pow_two]
  · simp only [pow_two,map_add,map_zero,derivative_mul,derivative_one,derivative_X,
      derivative_C,derivative_ofNat,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,
      eval_add,eval_mul,eval_C,eval_one,eval_ofNat,h₂]
    linear_combination Step.beta_eq h
theorem TrueAt.measures (h : D.TrueAt u) (M : Polynomial L) :
    Polynomial.X^1 ∣ (D.map C).one (M*u) M ∧ Polynomial.X^2 ∣ (D.map C).two Polynomial.X (M*u) M ∧
      Polynomial.X^3 ∣ (D.map C).three Polynomial.X (M*u) M := by
  refine ⟨?_,?_,?_⟩
  · rw [pow_one,show (D.map C).one (M*u) M = M*(D.map C).one u 1 by unfold one; ring]
    exact dvd_mul_of_dvd_right h.first _
  · rw [show (D.map C).two Polynomial.X (M*u) M = M*(D.map C).two Polynomial.X u 1 by unfold two one; ring]
    exact dvd_mul_of_dvd_right h.second _
  · rw [show (D.map C).three Polynomial.X (M*u) M = M*(D.map C).three Polynomial.X u 1 by unfold three two one; ring]
    exact dvd_mul_of_dvd_right h.third _
end Data
end Rigid
end Quartz71
end
end

/- QuartzApex -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
theorem vector_ext {a b c t i j k r : ℕ} :
    vector a b c t = vector i j k r ↔ a = i ∧ b = j ∧ c = k ∧ t = r := by
  constructor
  · intro h
    exact ⟨DFunLike.congr_fun h 0,DFunLike.congr_fun h 1,
      DFunLike.congr_fun h 2,DFunLike.congr_fun h 3⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl
theorem vector_repr (d : Exp) : d = vector (d 0) (d 1) (d 2) (d 3) := by
  ext i
  fin_cases i <;> rfl
namespace Apex
variable {u x z i j k r : ℕ} {P : Panel} {d : Exp}
theorem scale₀ (a : L) :
    scale (monomial (vector u 0 x z) a) = monomial (vector u 0 (x+u) z) a := by
  simp only [monomial4,map_mul,map_pow,scale_C,scale_u,scale_x,scale_z,map_one,
    vector₀,vector₁,vector₂,vector₃,pow_zero,pow_add,mul_pow]
  ring
theorem scale₁ (a : L) :
    scale (monomial (vector u 1 x z) a) =
      monomial (vector (u+1) 0 (x+u) z) a + monomial (vector u 1 (x+u+1) z) a := by
  simp only [monomial4,map_mul,map_pow,scale_C,scale_u,scale_v,scale_x,scale_z,
    vector₀,vector₁,vector₂,vector₃,pow_zero,pow_add,pow_one,mul_pow]
  ring
theorem cvec (a b c t i j k r : ℕ) (e : L) :
    (monomial (vector a b c t) e).coeff (vector i j k r) =
      if a = i ∧ b = j ∧ c = k ∧ t = r then e else 0 := by
  rw [coeff_monomial]
  split_ifs <;> first | rfl | simp_all only [vector_ext,not_true_eq_false]
theorem leading_one (hd : d 1 ≤ 1) (a : L) (i r : ℕ) :
    (scale (monomial d a)).coeff (vector (i+1) 0 i r) =
      (monomial d a).coeff (vector i 1 0 r) := by
  rw [vector_repr d]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h|h
  · rw [h,scale₀,cvec,cvec]
    rw [ite_eq_right (show ¬(d 0 = i+1 ∧ 0=0 ∧ d 2+d 0=i ∧ d 3=r) by
      rintro ⟨h₀,_,h₂,_⟩; omega), ite_eq_right (show ¬(d 0=i ∧ 0=1 ∧ d 2=0 ∧ d 3=r) from fun hc => Nat.zero_ne_one hc.2.1)]
  · rw [h,scale₁,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,cvec,cvec,cvec]
    have he : (d 0+1=i+1 ∧ 0=0 ∧ d 2+d 0=i ∧ d 3=r) ↔
        (d 0=i ∧ 1=1 ∧ d 2=0 ∧ d 3=r) := by
      constructor <;> rintro ⟨ha,_,hb,hc⟩ <;> exact ⟨by omega,rfl,by omega,hc⟩
    rw [ite_eq_right (show ¬(d 0=i+1 ∧ 1=0 ∧ d 2+d 0+1=i ∧ d 3=r)
        from fun hc => Nat.one_ne_zero hc.2.1),add_zero]
    split
    · rename_i hc; rw [ite_eq_left (he.mp hc)]
    · rename_i hc; rw [ite_eq_right (mt he.mpr hc)]
theorem border_one (hd : d 1 ≤ 1) (a : L) (i k r : ℕ) :
    (scale (monomial d a)).coeff (vector (i+1) 0 (k+i+1) r) =
      (monomial d a).coeff (vector (i+1) 0 k r) + (monomial d a).coeff (vector i 1 (k+1) r) := by
  rw [vector_repr d]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h|h
  · rw [h,scale₀,cvec,cvec,cvec]
    have he : (d 0=i+1 ∧ 0=0 ∧ d 2+d 0=k+i+1 ∧ d 3=r) ↔
        (d 0=i+1 ∧ 0=0 ∧ d 2=k ∧ d 3=r) := by
      constructor <;> rintro ⟨ha,_,hb,hc⟩ <;> exact ⟨ha,rfl,by omega,hc⟩
    rw [ite_eq_right (show ¬(d 0=i ∧ 0=1 ∧ d 2=k+1 ∧ d 3=r)
        from fun hc => Nat.zero_ne_one hc.2.1),add_zero]
    split
    · rename_i hc; rw [ite_eq_left (he.mp hc)]
    · rename_i hc; rw [ite_eq_right (mt he.mpr hc)]
  · rw [h,scale₁,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,cvec,cvec,cvec,cvec]
    have he : (d 0+1=i+1 ∧ 0=0 ∧ d 2+d 0=k+i+1 ∧ d 3=r) ↔
        (d 0=i ∧ 1=1 ∧ d 2=k+1 ∧ d 3=r) := by
      constructor <;> rintro ⟨ha,_,hb,hc⟩ <;> exact ⟨by omega,rfl,by omega,hc⟩
    rw [ite_eq_right (show ¬(d 0=i+1 ∧ 1=0 ∧ d 2+d 0+1=k+i+1 ∧ d 3=r)
        from fun hc => Nat.one_ne_zero hc.2.1),add_zero,
      ite_eq_right (show ¬(d 0=i+1 ∧ 1=0 ∧ d 2=k ∧ d 3=r)
        from fun hc => Nat.one_ne_zero hc.2.1),zero_add]
    split
    · rename_i hc; rw [ite_eq_left (he.mp hc)]
    · rename_i hc; rw [ite_eq_right (mt he.mpr hc)]
theorem lead (hv : degreeOf 1 P ≤ 1) (hq : xVar^(i+1) ∣ scale P) (r : ℕ) :
    P.coeff (vector i 1 0 r) = 0 := by
  have h : (scale P).coeff (vector (i+1) 0 i r) = 0 := by
    by_contra hn
    exact (Nat.not_succ_le_self i) (divide_iff.mp hq _ (mem_support_iff.mpr hn))
  refine Eq.trans ?_ h
  rw [P.as_sum,map_sum,coeff_sum,coeff_sum]
  exact sum_congr rfl fun d hd => (leading_one (degreeOf_le_iff.mp hv _ hd) _ _ _).symm
theorem border (hv : degreeOf 1 P ≤ 1) (hq : xVar^(k+i+2) ∣ scale P) (r : ℕ) :
    P.coeff (vector (i+1) 0 k r) + P.coeff (vector i 1 (k+1) r) = 0 := by
  have h : (scale P).coeff (vector (i+1) 0 (k+i+1) r) = 0 := by
    by_contra hn
    exact (Nat.not_succ_le_self _) (divide_iff.mp hq _ (mem_support_iff.mpr hn))
  refine Eq.trans ?_ h
  rw [P.as_sum,map_sum,coeff_sum,coeff_sum,coeff_sum,← sum_add_distrib]
  exact sum_congr rfl fun d hd => (border_one (degreeOf_le_iff.mp hv _ hd) _ _ _ _).symm
end Apex
end Pressure
end Quartz71
end
end

/- QuartzApexPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Apex
variable {i j k r u v : ℕ} {P : Panel} {d : Exp}
def face (P : Panel) (i j k : ℕ) : Polynomial L :=
  ∑ t ∈ range (degreeOf 3 P+1), Polynomial.monomial t (P.coeff (vector i j k t))
theorem face_degree (P : Panel) (i j k : ℕ) : (face P i j k).natDegree ≤ degreeOf 3 P := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp ht))
theorem face_coeff (P : Panel) (i j k t : ℕ) :
    (face P i j k).coeff t = P.coeff (vector i j k t) := by
  rw [face,Polynomial.finsetSum_coeff,sum_eq_single t,Polynomial.coeff_monomial_same]
  · intro b _ hb
    exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hb)
  · intro he
    rw [Polynomial.coeff_monomial_same]
    by_contra hn
    have hd : t ≤ degreeOf 3 P := le_degreeOf_of_mem_support 3 (mem_support_iff.mpr hn)
    exact he (mem_range.mpr (Nat.lt_succ_of_le hd))
theorem face_ne (hd : d ∈ P.support) : face P (d 0) (d 1) (d 2) ≠ 0 := by
  intro hh
  have he := face_coeff P (d 0) (d 1) (d 2) (d 3)
  rw [hh,Polynomial.coeff_zero,← vector_repr] at he
  exact mem_support_iff.mp hd he.symm
theorem face_zero (he : ∀ d ∈ P.support, d 0 = i → d 1 = j → d 2 = k → False) :
    face P i j k = 0 := by
  ext t
  rw [face_coeff,Polynomial.coeff_zero]
  by_contra hn
  exact he _ (mem_support_iff.mpr hn) rfl rfl rfl
theorem lead_face (hv : degreeOf 1 P ≤ 1) (hq : xVar^(i+1) ∣ scale P) :
    face P i 1 0 = 0 := by
  ext t
  rw [face_coeff,Polynomial.coeff_zero]
  exact lead hv hq _
theorem border_face (hv : degreeOf 1 P ≤ 1) (hq : xVar^(k+i+2) ∣ scale P) :
    face P (i+1) 0 k = -face P i 1 (k+1) := by
  apply eq_neg_of_add_eq_zero_left
  ext t
  rw [Polynomial.coeff_add,face_coeff,face_coeff,Polynomial.coeff_zero]
  exact border hv hq _
def film (P : Panel) (n : ℕ) :=
  ∑ i ∈ range 5, ∑ j ∈ range 2, ∑ k ∈ range n,
    ∑ t ∈ range (degreeOf 3 P+1), monomial (vector i j k t) (P.coeff (vector i j k t))
theorem film_coeff (P : Panel) (n i j k t : ℕ) :
    (film P n).coeff (vector i j k t) =
      if i < 5 ∧ j < 2 ∧ k < n ∧ t < degreeOf 3 P+1 then P.coeff (vector i j k t) else 0 := by
  simp only [film,coeff_sum,cvec,ite_and,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_range]
theorem truncate (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (n : ℕ) :
    xVar^n ∣ P-film P n := by
  refine divide_iff.mpr fun d hd => ?_
  by_contra! hk
  have h := mem_support_iff.mp hd
  rw [coeff_sub,vector_repr d,film_coeff] at h
  split at h
  · exact h (sub_self _)
  · rename_i he
    rw [sub_zero,← vector_repr] at h
    have hd' := mem_support_iff.mpr h
    have h₀ := jdeg_le.mp hu d hd'
    have h₁ := degreeOf_le_iff.mp hv d hd'
    have h₂ := le_degreeOf_of_mem_support 3 hd'
    omega
theorem film_insert (P : Panel) (n : ℕ) (u v : Polynomial L) (z : L) :
    insert u v z (film P n) = ∑ i ∈ range 5, ∑ j ∈ range 2, ∑ k ∈ range n,
      Polynomial.C ((face P i j k).eval z) * (u^i * v^j * Polynomial.X^k) := by
  simp only [film,map_sum,insert_monomial,vector₀,vector₁,vector₂,vector₃,
    face,Polynomial.eval_finsetSum,Polynomial.eval_monomial,map_mul,map_pow,sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun t _ => ?_
  ring
end Apex
end Pressure
end Quartz71
end
end

/- QuartzApexContact -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Apex
variable {i j k r u v : ℕ} {P : Panel} {d : Exp}
theorem slope_index (hd : d ∈ P.support) (hh : d 1 = 1) :
    d 0 ≤ degreeOf 0 (slope P) := by
  let m := d - Finsupp.single 1 1
  have hm : m + Finsupp.single 1 1 = d := by
    ext i
    by_cases hi : i = 1
    · subst i; simp [m,hh]
    · simp [m,hi]
  have hm' : m ∈ (slope P).support := by
    rw [slope,mem_support_iff,coeff_pderiv,hm]
    simpa [m,hh] using mem_support_iff.mp hd
  simpa [m] using le_degreeOf_of_mem_support 0 hm'
theorem slope_move (A : Frame) (P : Panel) : slope (A.move P) = A.move (slope P) := by
  unfold slope
  induction P using MvPolynomial.induction_on with
  | C a => rw [A.move_C,pderiv_C,map_zero]
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X P i hp =>
    have hu : pderiv 1 (A.move (MvPolynomial.X i)) = A.move (pderiv 1 (MvPolynomial.X i)) := by
      fin_cases i <;> simp [Frame.move_X,Frame.center,uVar,vVar,xVar,zVar,pderiv_X]
    rw [map_mul,pderiv_mul,pderiv_mul,hp,hu,map_add,map_mul,map_mul]
theorem slope_bound (A : Frame) (hv : degreeOf 1 P ≤ 1) (hb : degreeOf 0 (slope P) ≤ 2) :
    degreeOf 0 (slope (A.move P)) ≤ 2 := by
  rw [slope_move]
  refine (degree0 _).trans ((A.move_jdeg _).trans (jdeg_le.mpr fun d hd => ?_))
  have h₀ := degreeOf_le_iff.mp hb d hd
  have h₁ := degreeOf_le_iff.mp (slope_low hv).le d hd
  omega
theorem apex_order (A : Frame) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) ≤ 2) :
    ¬ xVar^5 ∣ A.shift P := by
  intro hq
  obtain ⟨d,hd,hx⟩ := A.boundary hi hv
  have hd' := A.boundary_order₄ (n := 4) hu hv hq hd hx
  have h₀ : d 0 = 4 := by omega
  have h₁ : d 1 = 0 := by omega
  have hs := (A.move_slope P).trans hv.le
  have hz : face (A.move P) 3 1 1 = 0 := by
    refine face_zero fun j hj hj₀ hj₁ _ => ?_
    have hn := (slope_index hj hj₁).trans (slope_bound A hv.le hb)
    omega
  rw [A.shift_scale] at hq
  have ht := border_face (k := 0) (i := 3) hs hq
  rw [hz,neg_zero] at ht
  exact face_ne hd (by rw [h₀,h₁,hx]; exact ht)
theorem vanish_high (hv : degreeOf 1 P ≤ 1) (hq : xVar^(r+1) ∣ scale P)
    (hl : i+k < r) : face P i j k = 0 := by
  refine face_zero fun d hd hd₀ hd₁ hd₂ => ?_
  have hs := scale_bottom hv hq hd
  have hh := degreeOf_le_iff.mp hv _ hd
  omega
theorem vanish_slope (hb : degreeOf 0 (slope P) ≤ 2) (hl : 2 < i) :
    face P i 1 k = 0 := by
  refine face_zero fun d hd hd₀ hd₁ _ => ?_
  exact hl.not_ge (hd₀ ▸ (slope_index hd hd₁).trans hb)
end Apex
end Pressure
end Quartz71
end
end

/- QuartzApexLocal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Apex
variable {i j k r u v : ℕ} {P : Panel} {d : Exp}
structure LocalData (P : Panel) (n : ℕ) : Prop where
  jet : jdeg P ≤ 4
  slope : degreeOf 1 P ≤ 1
  low : degreeOf 0 (Pressure.slope P) ≤ 2
  visible : ∃ d ∈ P.support, d 2 = 0
  order : xVar^n ∣ scale P
variable {n : ℕ}
theorem localData (A : Frame) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) ≤ 2) (hq : xVar^n ∣ A.shift P) :
    LocalData (A.move P) n := by
  rw [A.shift_scale] at hq
  exact ⟨(A.move_jdeg P).trans hu,(A.move_slope P).trans hv.le,slope_bound A hv.le hb,
    A.boundary hi hv,hq⟩
theorem three_level (h : LocalData P 3) (hd : d ∈ P.support) (hx : d 2 = 0) :
    d 1 = 0 ∧ 2 ≤ d 0 ∧ d 0 ≤ 4 := by
  have h₀ := jdeg_le.mp h.jet _ hd
  have h₁ := degreeOf_le_iff.mp h.slope _ hd
  have ht := scale_bottom (n := 2) h.slope h.order hd
  have hv : d 1 ≠ 1 := by
    intro hv
    have ha := (slope_index hd hv).trans h.low
    have hb : d 0 = 2 := by omega
    exact face_ne hd (by rw [hb,hv,hx]; exact lead_face (i := 2) h.slope h.order)
  omega
theorem three_ne (h : LocalData P 3) :
    face P 2 0 0 ≠ 0 ∨ face P 3 0 0 ≠ 0 ∨ face P 4 0 0 ≠ 0 := by
  obtain ⟨d,hd,hx⟩ := h.visible
  obtain ⟨hv,h₀,h₁⟩ := three_level h hd hx
  have hn := face_ne hd
  rw [hv,hx] at hn
  rcases show d 0 = 2 ∨ d 0 = 3 ∨ d 0 = 4 by omega with he|he|he
  · exact Or.inl (he ▸ hn)
  · exact Or.inr (Or.inl (he ▸ hn))
  · exact Or.inr (Or.inr (he ▸ hn))
theorem four_ne (h : LocalData P 4) :
    face P 2 1 1 ≠ 0 ∨ face P 4 0 0 ≠ 0 := by
  have h' : LocalData P 3 := {h with order := (pow_dvd_pow _ (by decide : 3 ≤ 4)).trans h.order}
  have he := border_face (i := 2) (k := 0) h.slope h.order
  have hh := three_ne h'
  rw [vanish_high (r := 3) (i := 2) (k := 0) (j := 0) h.slope h.order (by decide),
    he,neg_ne_zero] at hh
  exact hh.resolve_left (fun hh => hh rfl)
theorem equation {u v : Polynomial L} {z : L} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hs : insert u v z P = 0) (n : ℕ) :
    Polynomial.X^n ∣ ∑ i ∈ range 5, ∑ j ∈ range 2, ∑ k ∈ range n,
      Polynomial.C ((face P i j k).eval z) * (u^i * v^j * Polynomial.X^k) := by
  have hx := map_dvd (insert u v z) (truncate hu hv n)
  rw [map_pow,insert_X,map_sub,hs,zero_sub,dvd_neg] at hx
  rwa [film_insert] at hx
end Apex
end Pressure
end Quartz71
end
end

/- QuartzApexRead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Apex
variable {i j k r u v : ℕ} {P : Panel} {d : Exp}
open Rigid
variable {U : Polynomial L} {z : L}
theorem three_read (h : LocalData P 3) (hs : sample U z P = 0) (hy : U.eval 0 ≠ 0) :
    (face P 2 0 0).eval z + (face P 3 0 0).eval z*U.eval 0 +
      (face P 4 0 0).eval z*(U.eval 0)^2 = 0 := by
  have h000 : face P 0 0 0 = 0 := vanish_high (r := 2) h.slope h.order (by decide)
  have h010 : face P 0 1 0 = 0 := vanish_high (r := 2) h.slope h.order (by decide)
  have h100 : face P 1 0 0 = 0 := vanish_high (r := 2) h.slope h.order (by decide)
  have h110 : face P 1 1 0 = 0 := vanish_high (r := 2) h.slope h.order (by decide)
  have h210 : face P 2 1 0 = 0 := lead_face (i := 2) h.slope h.order
  have h310 : face P 3 1 0 = 0 := vanish_slope h.low (by decide)
  have h410 : face P 4 1 0 = 0 := vanish_slope h.low (by decide)
  have he := equation h.jet h.slope hs 1
  rw [pow_one,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero] at he
  simp only [sum_range_succ,range_zero,sum_empty,h000,h010,h100,h110,h210,h310,h410,Polynomial.eval_zero,
    map_zero,pow_zero,pow_one,one_mul,mul_one,zero_mul,add_zero,zero_add,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hy)
  rw [mul_zero]
  linear_combination he
def table (P : Panel) : Data (Polynomial L) :=
  ⟨face P 2 1 1, face P 4 0 0, face P 1 1 2, face P 2 1 2,
    face P 3 0 1, face P 4 0 1, face P 1 0 2, face P 2 0 2,
    face P 3 0 2, face P 4 0 2⟩
theorem four_read (h : LocalData P 4) (hs : sample U z P = 0) :
    Polynomial.X^3 ∣ (((table P).map (Polynomial.evalRingHom z)).map Polynomial.C).residual
      Polynomial.X U U.derivative := by
  have h000 : face P 0 0 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h001 : face P 0 0 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h002 : face P 0 0 2 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h010 : face P 0 1 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h011 : face P 0 1 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h012 : face P 0 1 2 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h100 : face P 1 0 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h101 : face P 1 0 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h110 : face P 1 1 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h111 : face P 1 1 1 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h200 : face P 2 0 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h210 : face P 2 1 0 = 0 := vanish_high (r := 3) h.slope h.order (by decide)
  have h310 : face P 3 1 0 = 0 := vanish_slope h.low (by decide)
  have h311 : face P 3 1 1 = 0 := vanish_slope h.low (by decide)
  have h312 : face P 3 1 2 = 0 := vanish_slope h.low (by decide)
  have h410 : face P 4 1 0 = 0 := vanish_slope h.low (by decide)
  have h411 : face P 4 1 1 = 0 := vanish_slope h.low (by decide)
  have h412 : face P 4 1 2 = 0 := vanish_slope h.low (by decide)
  have h300 := border_face (i := 2) (k := 0) h.slope h.order
  have h201 := border_face (i := 1) (k := 1) h.slope h.order
  have he := equation h.jet h.slope hs 3
  simp only [sum_range_succ,range_zero,sum_empty,h000,h001,h002,h010,h011,h012,h100,h101,h110,h111,h200,h210,h310,h311,h312,h410,h411,h412,h300,h201,
    Polynomial.eval_zero,map_zero,pow_zero,pow_one,one_mul,mul_one,zero_mul,add_zero,zero_add,
    Polynomial.eval_neg,map_neg] at he
  refine he.trans (dvd_of_eq ?_)
  simp only [Data.residual,Data.next,Data.first,Data.lower,Data.map,table,
    Polynomial.coe_evalRingHom]
  ring
end Apex
end Pressure
end Quartz71
end
end

/- QuartzStampSolve -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Stamp
open Rigid Pressure Pressure.Apex Bundle
variable {x y : L} {S : Polynomial L → L → Prop} {P : Panel} {U M : Wall} {n : ℕ}
def Samples (P : Panel) (x y : L) (U M : Wall) (S : Polynomial L → L → Prop) : Prop :=
  ∀ f z, S f z → f.eval x ≠ y → ∃ u : Polynomial L, u.eval 0 ≠ 0 ∧ sample u z P = 0 ∧
    pour (Polynomial.taylor x f) z U = pour (Polynomial.taylor x f) z M * u
theorem observe (D : Data (Polynomial L)) (u : Polynomial L) (z : L) :
    (D.map dye).map (pour u z) = (D.map (Polynomial.evalRingHom z)).map Polynomial.C := by
  simp only [Data.map,dye_read,Polynomial.coe_evalRingHom]
theorem hidden {R : Polynomial L} (hn : R ≠ 0) (hd : R.natDegree ≤ n)
    (hs : ∀ f z, S f z → f.eval x ≠ y → R.eval z = 0) :
    Possible x y (n+2) 4 S := by
  let t : Test x y S 1 0 n := ⟨dye R,by rw [dye_coeff]; exact tint_ne hn,
    dye_band hd,by
      intro f z hf hm
      rw [dye_read R,hs f z hf hm,map_zero]
      exact dvd_zero _⟩
  exact possible_four (t.weaken (by decide) (by omega))
    ((t.pow 2).weaken (by decide) (by omega))
    ((t.pow 3).weaken (by decide) (by omega))
theorem local_three (h : LocalData P 3) (hh : Samples P x y U M S)
    (hu : Ground U M) (he : degreeOf 3 P ≤ n) : Possible x y (n+2) 3 S := by
  let a := face P 2 0 0
  let b := face P 3 0 0
  let c := face P 4 0 0
  refine possible_three ⟨quad (dye a) (dye b) (dye c) U M,?_,?_,?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero,quad]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero,dye_coeff]
    simp only [Polynomial.coeff_zero_eq_eval_zero]
    exact hu.quad_ne (three_ne h)
  · have ha := dye_band ((face_degree P 2 0 0).trans he)
    have hb := dye_band ((face_degree P 3 0 0).trans he)
    have hc := dye_band ((face_degree P 4 0 0).trans he)
    refine Band.add ?_ (Band.add ?_ ?_)
    · exact (hc.mul (hu.up.pow 2)).mono (by decide) (by omega)
    · exact ((hb.mul hu.up).mul hu.down).mono (by decide) (by omega)
    · exact (ha.mul (hu.down.pow 2)).mono (by decide) (by omega)
  · intro f z hf hm
    obtain ⟨u,hy,hs,hp⟩ := hh f z hf hm
    have ht := three_read h hs hy
    rw [pow_one,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
    simp only [quad,map_add,map_mul,map_pow,dye_read,hp,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,a,b,c]
    linear_combination ((pour (Polynomial.taylor x f) z M).eval 0)^2*ht
theorem table_size (he : degreeOf 3 P ≤ n) : Sized ((table P).map dye) n := by
  constructor <;> exact dye_band ((face_degree P _ _ _).trans he)
end Stamp
end Sheet
end Quartz71
end
end

/- QuartzStampFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Stamp
open Rigid Pressure Pressure.Apex Bundle
variable {x y : L} {S : Polynomial L → L → Prop} {P : Panel} {U M : Wall} {n : ℕ}
variable {D : Data (Polynomial L)}
theorem dye_value (R : Polynomial L) : (dye R).eval 0 = tint R := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,dye_coeff]
theorem Ground.nonempty (hu : Ground U M) (hk : D.k ≠ 0) (hl : D.l ≠ 0) :
    let T := D.map dye
    (T.one U M).coeff 0 ≠ 0 ∧ (T.two Polynomial.X U M).coeff 0 ≠ 0 ∧
      (T.three Polynomial.X U M).coeff 0 ≠ 0 := by
  let T := D.map dye
  have h₂ : (2 : Row) ≠ 0 := by
    rw [← map_ofNat (MvPolynomial.C : L →+* Row) 2]
    exact MvPolynomial.C_ne_zero.mpr double_nz
  have h₆ : (6 : Row) ≠ 0 := by
    rw [← map_ofNat (MvPolynomial.C : L →+* Row) 6]
    exact MvPolynomial.C_ne_zero.mpr six_nz
  have hn : (T.one U M).eval 0 ≠ 0 := by
    rw [Data.one,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul]
    rw [show T.l.eval 0 = tint D.l from dye_value _,show T.k.eval 0 = tint D.k from dye_value _]
    exact hu.one_ne (a := D.k) (b := D.l) (.inr hl)
  have hk' : T.k.eval 0 ≠ 0 := by rw [show T.k.eval 0 = tint D.k from dye_value _]; exact tint_ne hk
  have hl' : T.l.eval 0 ≠ 0 := by rw [show T.l.eval 0 = tint D.l from dye_value _]; exact tint_ne hl
  have hn' : (T.two Polynomial.X U M).eval 0 ≠ 0 := by
    simp only [Data.two,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
      zero_mul,sub_zero,Polynomial.eval_ofNat]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ hk') hl') hn
  simp only [Polynomial.coeff_zero_eq_eval_zero]
  refine ⟨hn,hn',?_⟩
  simp only [Data.three,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_ofNat,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₆ (pow_ne_zero _ hk')) hl') hn'
theorem local_four (h : LocalData P 4) (hh : Samples P x y U M S)
    (hu : Ground U M) (he : degreeOf 3 P ≤ n) : Possible x y (n+2) 4 S := by
  let D := table P
  have hd : D.k ≠ 0 ∨ D.l ≠ 0 := four_ne h
  by_cases hk : D.k = 0
  · refine hidden (hd.resolve_left (not_not.mpr hk)) ((face_degree P _ _ _).trans he) ?_
    intro f z hf hm
    obtain ⟨u,hy,hs,_⟩ := hh f z hf hm
    have ht := Data.extract _ u hy (four_read h hs)
    have hw : D.l.eval z * u.eval 0 = D.k.eval z := ht.root
    rw [hk,Polynomial.eval_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_right hy
  by_cases hl : D.l = 0
  · refine hidden hk ((face_degree P _ _ _).trans he) ?_
    intro f z hf hm
    obtain ⟨u,hy,hs,_⟩ := hh f z hf hm
    have ht := Data.extract _ u hy (four_read h hs)
    have hw : D.l.eval z * u.eval 0 = D.k.eval z := ht.root
    rw [hl,Polynomial.eval_zero,zero_mul] at hw
    exact hw.symm
  let T := D.map dye
  have ht : Sized T n := table_size he
  obtain ⟨hn₁,hn₂,hn₃⟩ := hu.nonempty hk hl
  have read (f : Polynomial L) (z : L) (hf : S f z) (hm : f.eval x ≠ y) :
      let ρ := pour (Polynomial.taylor x f) z
      Polynomial.X^1 ∣ ρ (T.one U M) ∧
      Polynomial.X^2 ∣ ρ (T.two Polynomial.X U M) ∧
      Polynomial.X^3 ∣ ρ (T.three Polynomial.X U M) := by
    obtain ⟨u,hy,hs,hp⟩ := hh f z hf hm
    have hw : (D.map (Polynomial.evalRingHom z)).TrueAt u := Data.extract _ u hy (four_read h hs)
    dsimp only
    rw [Data.map_one,Data.map_two,Data.map_three,hp,pour_X]
    unfold T
    rw [observe]
    exact hw.measures _
  exact possible_four
    ⟨T.one U M,hn₁,ht.one hu.up hu.down,fun f z hf hm => (read f z hf hm).1⟩
    ⟨T.two Polynomial.X U M,hn₂,ht.two hu.up hu.down,fun f z hf hm => (read f z hf hm).2.1⟩
    ⟨T.three Polynomial.X U M,hn₃,ht.three hu.up hu.down,fun f z hf hm => (read f z hf hm).2.2⟩
end Stamp
end Sheet
end Quartz71
end
end

/- QuartzGerm -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
namespace Germ
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {A : Frame}
def post (A : Frame) (P : Polynomial K) : Wall :=
  (Polynomial.taylor A.α (Sheet.lift P)).map MvPolynomial.C
def fixed (c : L) : Wall := Polynomial.C (MvPolynomial.C c)
def prefixF (A : Frame) (F : Decoders) : Wall :=
  post A (F 0) + Sheet.label*post A (F 1-F 0)
def prefixR (A : Frame) (B V : Polynomial K) (w : K) : Wall :=
  (Sheet.label - fixed (label w))*post A (V%B) -
    post A B*(fixed A.c₀ + fixed A.c₁ * Sheet.label)
def head (A : Frame) (B V : Polynomial K) (F : Decoders) (w : K) :=
  prefixF A F * axis + prefixR A B V w
theorem post_band (A : Frame) (P : Polynomial K) : Band 0 0 0 (post A P) :=
  scalar_band _ _
theorem fixed_band (c : L) : Band 0 0 0 (fixed c) :=
  Band.C (by simp) (by simp)
theorem prefixF_band (A : Frame) (F : Decoders) : Band 0 0 1 (prefixF A F) := by
  exact ((post_band _ _).mono le_rfl (by decide)).add
    (((label_band (s := 0)).mul (post_band _ _)).mono le_rfl le_rfl)
theorem prefixR_band (A : Frame) (B V : Polynomial K) (w : K) :
    Band 0 0 1 (prefixR A B V w) := by
  have hc (c : L) := (fixed_band c).mono le_rfl (by decide : 0 ≤ 1)
  exact ((label_band.sub (hc _)).mul (post_band _ _)).sub
    (((post_band _ _).mul ((hc _).add (((fixed_band _).mul label_band).mono le_rfl
      (by decide)))).mono le_rfl (by decide))
theorem head_band (A : Frame) (B V : Polynomial K) (F : Decoders) (w : K) :
    Band 0 1 1 (head A B V F w) := by
  exact (((prefixF_band _ _).mul axis_band).mono (by decide) le_rfl).add
    ((prefixR_band _ _ _ _).mono (by decide) le_rfl)
theorem pour_post (A : Frame) (P : Polynomial K) (u : Polynomial L) (z : L) :
    pour u z (post A P) = Polynomial.taylor A.α (Sheet.lift P) := pour_scalar ..
theorem pour_fixed (c : L) (u : Polynomial L) (z : L) :
    pour u z (fixed c) = Polynomial.C c := by
  rw [fixed,pour_C,fall,eval₂Hom_C]
theorem pour_prefixF (A : Frame) (h : Input r g t B V F a w) (u : Polynomial L) (z : K) :
    pour u (label z) (prefixF A F) = Polynomial.taylor A.α (Sheet.lift (F z)) := by
  rw [prefixF,map_add,map_mul,pour_label,pour_post,pour_post]
  conv_rhs => rw [h.affine z,map_add,map_mul,lift_C,map_add,
    Polynomial.taylor_mul,Polynomial.taylor_C]
theorem pour_head (A : Frame) (h : Input r g t B V F a w)
    (ho : Output B V F g f w t) (hz : z ∈ t) :
    pour (Polynomial.taylor A.α (raw g z)) (label z) (head A B V F w) =
      pour (Polynomial.taylor A.α (raw g z)) (label z) (post A B) *
        (Polynomial.taylor A.α (raw f z) - Polynomial.C (A.c (label z))) := by
  rw [head,map_add,map_mul,pour_axis,pour_prefixF A h,prefixR]
  simp only [map_sub,map_add,map_mul,pour_label,pour_fixed,pour_post,Frame.c]
  have he := congrArg (fun G => Polynomial.taylor A.α (Sheet.lift G)) (ho z hz)
  rw [map_mul Sheet.lift,map_add Sheet.lift,map_mul Sheet.lift,map_mul Sheet.lift,lift_C,
    Polynomial.taylor_mul,map_add,
    Polynomial.taylor_mul,Polynomial.taylor_mul,Polynomial.taylor_C,map_sub,map_sub] at he
  change _ = _ * (Polynomial.taylor A.α (Sheet.lift (f z)) - _)
  rw [mul_sub,he]
  change _ * Polynomial.taylor A.α (Sheet.lift (g z)) + _ = _
  unfold label
  ring
end Germ
end Pressure
end Quartz71
end
end

/- QuartzGermFit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
namespace Germ
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {A : Frame}
theorem base_eval (T : Wall) (u : Polynomial L) (z : L) :
    (pour u z T).eval 0 = eval ![u.eval 0,z] (T.eval 0) := by
  induction T using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add,Polynomial.eval_add,Polynomial.eval_add,map_add,hP,hQ]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,pour_X,pour_C,
      Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,fall_base]
    cases n with
    | zero => simp
    | succ n => simp
theorem post_nz (h : Input r g t B V F a w) (i : I) :
    (post (frame r B V F w i) B).eval 0 ≠ 0 := by
  intro hz
  have he := base_eval (post (frame r B V F w i) B) 0 0
  rw [hz,map_zero,pour_post,taylor_0] at he
  exact lift_clean h.sites i he
theorem prefixF_nz (h : Input r g t B V F a w) (i : I) :
    (prefixF (frame r B V F w i) F).eval 0 ≠ 0 := by
  intro hz
  have he := base_eval (prefixF (frame r B V F w i) F) 0 (label w)
  rw [hz,map_zero,pour_prefixF _ h,taylor_0] at he
  exact lift_clean (h.safe w h.anchor) i he
theorem first_level {T : Wall} (ht : Band 0 0 1 T) : degreeOf 0 (T.eval 0) = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact Nat.eq_zero_of_le_zero (ht 0).1
theorem ground (h : Input r g t B V F a w) (i : I) :
    let A := frame r B V F w i
    Stamp.Ground (head A B V F w) (post A B) := by
  let A := frame r B V F w i
  refine ⟨head_band A B V F w,post_band A B,?_,post_nz h i⟩
  have ht : degreeOf 0 ((prefixF A F).eval 0 * MvPolynomial.X 0) = 1 := by
    rw [degreeOf_mul_eq (prefixF_nz h i) (X_ne_zero _),first_level (prefixF_band A F),
      degreeOf_X_self]
  have hb : degreeOf 0 ((prefixR A B V w).eval 0) < degreeOf 0 ((prefixF A F).eval 0 *
      MvPolynomial.X 0) := by rw [ht,first_level (prefixR_band A B V w)]; decide
  rw [head,Polynomial.eval_add,Polynomial.eval_mul,axis,Polynomial.eval_C]
  exact (degreeOf_add_eq_of_degreeOf_lt hb).trans ht
def delta (A : Frame) (u : Polynomial L) (z : L) :=
  Polynomial.taylor A.α u - Polynomial.C (A.c z)
theorem moved (A : Frame) (u : Polynomial L) (z : L) (P : Panel) :
    sample (delta A u z) z (A.move P) = Polynomial.taylor A.α (sample u z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [A.move_C,sample,insert_C,sample,insert_C,Polynomial.taylor_C]
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X P i hp =>
    rw [map_mul,map_mul,map_mul,Polynomial.taylor_mul,hp]
    congr 1
    fin_cases i
    · change sample _ _ (A.move uVar) = Polynomial.taylor _ (sample _ _ uVar)
      rw [A.move_u,map_add,sample,sample,insert_U,A.insert_center,insert_U,delta,sub_add_cancel]
    · change sample _ _ (A.move vVar) = Polynomial.taylor _ (sample _ _ vVar)
      rw [A.move_v,sample,sample,insert_V,insert_V,delta,map_sub,Polynomial.derivative_C,
        sub_zero,Polynomial.taylor_derivative]
    · change sample _ _ (A.move xVar) = Polynomial.taylor _ (sample _ _ xVar)
      rw [A.move_x,map_add,sample,sample,insert_X,insert_C,insert_X,Polynomial.taylor_X]
    · change sample _ _ (A.move zVar) = Polynomial.taylor _ (sample _ _ zVar)
      rw [A.move_z,sample,sample,insert_Z,insert_Z,Polynomial.taylor_C]
end Germ
end Pressure
end Quartz71
end
end
end Twice
