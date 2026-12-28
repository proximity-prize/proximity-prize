-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.RevisedNorth051
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzPour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h : ℕ}
def fall (u : Polynomial L) (z : L) : Row →+* Polynomial L :=
  eval₂Hom Polynomial.C ![u,Polynomial.C z]
def pour (u : Polynomial L) (z : L) : Wall →+* Polynomial L :=
  Polynomial.eval₂RingHom (fall u z) Polynomial.X
theorem pour_C (u : Polynomial L) (z : L) (R : Row) :
    pour u z (Polynomial.C R) = fall u z R := Polynomial.eval₂_C ..
theorem pour_X (u : Polynomial L) (z : L) :
    pour u z Polynomial.X = Polynomial.X := Polynomial.eval₂_X ..
theorem pour_axis (u : Polynomial L) (z : L) : pour u z axis = u := by
  rw [axis,pour_C,fall,eval₂Hom_X']
  rfl
theorem pour_label (u : Polynomial L) (z : L) : pour u z label = Polynomial.C z := by
  rw [label,pour_C,fall,eval₂Hom_X']
  rfl
theorem pour_tangent (u : Polynomial L) (z c : L) :
    pour u z (tangent c) = Polynomial.C c + u * Polynomial.X := by
  rw [tangent,map_add,map_mul,pour_axis,pour_X,pour_C,fall,eval₂Hom_C]
theorem pour_scalar (u : Polynomial L) (z : L) (P : Polynomial L) :
    pour u z (P.map MvPolynomial.C) = P := by
  have hh : (fall u z).comp MvPolynomial.C = Polynomial.C :=
    RingHom.ext fun a => eval₂Hom_C ..
  rw [pour,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_map,hh,Polynomial.eval₂_C_X]
theorem pour_site (Q : Series B C D h) (u f : Polynomial L) (z α : L) (t : Wall)
    (ht : pour u z t = Polynomial.taylor α f) :
    pour u z (site α t Q) = Polynomial.taylor α (read Q f z) := by
  rw [site,read,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_mul,map_pow,map_pow,pour_label,pour_scalar,ht,
    Polynomial.taylor_mul,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_pow,
    Polynomial.taylor_C]
theorem fall_base (u : Polynomial L) (z : L) (P : Row) :
    (fall u z P).eval 0 = eval ![u.eval 0,z] P := by
  have ht : (Polynomial.evalRingHom (0:L)).comp Polynomial.C = RingHom.id L :=
    RingHom.ext fun a => Polynomial.eval_C
  have hw : (fun i => Polynomial.evalRingHom (0:L) (![u,Polynomial.C z] i)) =
      ![u.eval 0,z] := by
    funext i
    fin_cases i
    · rfl
    · exact Polynomial.eval_C
  change (Polynomial.evalRingHom (0:L)) (fall u z P) = _
  rw [fall,map_eval₂Hom,ht,hw]
  rfl
theorem fall_dvd {u : Polynomial L} {z : L} {P : Row}
    (hh : eval ![u.eval 0,z] P = 0) : Polynomial.X ∣ fall u z P := by
  rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,fall_base]
  exact hh
theorem pour_order {u : Polynomial L} {z : L} {m : ℕ} {P : Wall}
    (ht : ∀ j < m, Polynomial.X ^ (m-j) ∣ fall u z (P.coeff j)) :
    Polynomial.X ^ m ∣ pour u z P := by
  rw [P.as_sum_range_C_mul_X_pow,map_sum]
  refine Finset.dvd_sum fun j _ => ?_
  rw [map_mul,map_pow,pour_C,pour_X]
  by_cases hj : j < m
  · have he := mul_dvd_mul (ht j hj) (dvd_refl (Polynomial.X ^ j))
    rwa [← pow_add,Nat.sub_add_cancel hj.le] at he
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (le_of_not_gt hj)) _
end Sheet
end Quartz72
end
end

/- QuartzStation -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e s r : ℕ}
structure Station (s r e : ℕ) where
  x : L
  y : L
  slope : Bool
  G : Row
  nz : G ≠ 0
  dx : degreeOf 0 G ≤ if slope then s else r
  dz : degreeOf 1 G ≤ e
def offset (y : L) : Row := MvPolynomial.X 0 - MvPolynomial.C y
theorem offset_ne (y : L) : offset y ≠ 0 := by
  intro he
  have h : (MvPolynomial.X 0 : Row) = MvPolynomial.C y := sub_eq_zero.mp he
  have ht := degreeOf_X_self (R := L) (0 : Fin 2)
  rw [h,degreeOf_C] at ht
  exact Nat.zero_ne_one ht
theorem offset_deg₀ (y : L) : degreeOf 0 (offset y) ≤ 1 := by
  exact (degreeOf_sub_le ..).trans (max_le (degreeOf_X_self _).le (by simp))
theorem offset_deg₁ (y : L) : degreeOf 1 (offset y) ≤ 0 := by
  exact (degreeOf_sub_le ..).trans (max_le (degreeOf_X_of_ne (by decide)).le (by simp))
namespace Station
variable (A : Station s r e)
def covers (f : Polynomial L) (z : L) : Prop :=
  if A.slope then
    f.eval A.x = A.y → eval ![f.derivative.eval A.x,z] A.G = 0
  else
    f.eval A.x ≠ A.y → eval ![f.eval A.x,z] A.G = 0
def extra (v : ℕ) : ℕ := if A.slope then 0 else v
def orders (m v : ℕ) := m + A.extra v
def width (B j : ℕ) := if A.slope then j + 1 else B + 1
def power (m v j : ℕ) := if A.slope then m-j else v-j
def charge (m v j : ℕ) :=
  if A.slope then s*(m-j) else (m+v-j)+r*(v-j)
def factor (m v j : ℕ) : Row :=
  if A.slope then A.G ^ (m-j) else offset A.y ^ (m+v-j) * A.G ^ (v-j)
theorem factor_ne (m v j : ℕ) : A.factor m v j ≠ 0 := by
  unfold factor
  split
  · exact pow_ne_zero _ A.nz
  · exact mul_ne_zero (pow_ne_zero _ (offset_ne A.y)) (pow_ne_zero _ A.nz)
theorem factor_degree0 (m v j : ℕ) :
    degreeOf 0 (A.factor m v j) ≤ A.charge m v j := by
  unfold factor charge
  have ha := A.dx
  split
  · rename_i hA
    rw [ite_eq_left hA] at ha
    exact (degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _ ha).trans_eq (Nat.mul_comm ..))
  · rename_i hA
    rw [ite_eq_right hA] at ha
    refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_ ?_)
    · exact (degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _ (offset_deg₀ A.y)).trans_eq
        (Nat.mul_one _))
    · exact (degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _ ha).trans_eq (Nat.mul_comm ..))
theorem factor_degree1 (m v j : ℕ) :
    degreeOf 1 (A.factor m v j) ≤ A.power m v j * e := by
  unfold factor power
  split
  · exact (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ A.dz)
  · refine (degreeOf_mul_le ..).trans ?_
    have hv := (degreeOf_pow_le 1 (offset A.y) (m+v-j)).trans
      (Nat.mul_le_mul_left _ (offset_deg₁ A.y))
    rw [mul_zero] at hv
    exact (Nat.add_le_add hv ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ A.dz))).trans_eq
      (Nat.zero_add _)
def base : Wall := if A.slope then tangent A.y else axis
def clause (B C D h m v j : ℕ) : Clause (Series B C D h) where
  width := A.width B j
  height := C + 1
  cols := A.width B j - A.charge m v j
  rows := C + 1 - A.power m v j * e
  factor := A.factor m v j
  ne := A.factor_ne m v j
  horizontal := by have := A.factor_degree0 m v j; omega
  vertical := by have := A.factor_degree1 m v j; omega
  lhs := row A.x A.base j
  shape := by
    intro Q
    unfold base width
    split
    · exact row_slope _ _ _ _
    · exact row_value _ _ _
def satisfies (m v : ℕ) (Q : Series B C D h) : Prop :=
  ∀ j < A.orders m v, A.factor m v j ∣ (site A.x A.base Q).coeff j
end Station
end Sheet
end Quartz72
end
end

/- QuartzOrder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e s r : ℕ}
theorem remove_taylor {f : Polynomial L} {x : L}
    (hd : Polynomial.X^m ∣ Polynomial.taylor x f) :
    (Polynomial.X - Polynomial.C x)^m ∣ f := by
  obtain ⟨g,hg⟩ := hd
  refine ⟨Polynomial.taylor (-x) g,Polynomial.taylor_injective x ?_⟩
  rw [Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
    Polynomial.taylor_taylor,add_neg_cancel,Polynomial.taylor_zero]
  exact hg
theorem taylor_slope {f : Polynomial L} {x y : L} (h : f.eval x = y) :
    ∃ u : Polynomial L, Polynomial.C y + u * Polynomial.X = Polynomial.taylor x f ∧
      u.eval 0 = f.derivative.eval x := by
  have hd : Polynomial.X ∣ Polynomial.taylor x f - Polynomial.C y := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.taylor_coeff_zero,
      Polynomial.coeff_C_zero,h,sub_self]
  obtain ⟨u,hu⟩ := hd
  rw [mul_comm] at hu
  refine ⟨u,?_,?_⟩
  · rw [← hu,add_sub_cancel]
  · have hh := congrArg (fun P : Polynomial L => P.coeff 1) hu
    change (Polynomial.taylor x f - Polynomial.C y).coeff 1 = (u * Polynomial.X).coeff 1 at hh
    rw [Polynomial.coeff_sub,Polynomial.taylor_coeff_one,Polynomial.coeff_C,
      Polynomial.coeff_mul_X,Polynomial.coeff_zero_eq_eval_zero] at hh
    simpa using hh.symm
theorem taylor_0 (x : L) (f : Polynomial L) : (Polynomial.taylor x f).eval 0 = f.eval x := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.taylor_coeff_zero]
namespace Station
variable {A : Station s r e} {Q : Series B C D h} {f : Polynomial L} {z : L}
theorem slope_hit (hs : A.slope = true) (ht : A.covers f z)
    (hq : A.satisfies m v Q) (hh : f.eval A.x = A.y) :
    (Polynomial.X - Polynomial.C A.x)^m ∣ read Q f z := by
  obtain ⟨u,hu,hv⟩ := taylor_slope hh
  have hp : pour u z A.base = Polynomial.taylor A.x f := by
    rw [base,ite_eq_left hs,pour_tangent]
    exact hu
  have hc : Polynomial.X ∣ fall u z A.G := by
    apply fall_dvd
    rw [hv]
    rw [covers,ite_eq_left hs] at ht
    exact ht hh
  apply remove_taylor
  rw [← pour_site Q u f z A.x A.base hp]
  apply pour_order
  intro j hj
  have he := hq j (by simpa [orders,extra,hs] using hj)
  rw [factor,ite_eq_left hs] at he
  have hm := map_dvd (fall u z) he
  rw [map_pow] at hm
  exact (pow_dvd_pow_of_dvd hc _).trans hm
theorem value_hit (hs : A.slope = false) (hq : A.satisfies m v Q) (hh : f.eval A.x = A.y)
    (z : L) :
    (Polynomial.X - Polynomial.C A.x)^(m+v) ∣ read Q f z := by
  let u := Polynomial.taylor A.x f
  have hp : pour u z A.base = Polynomial.taylor A.x f := by
    simp only [base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
  have hc : Polynomial.X ∣ fall u z (offset A.y) := by
    apply fall_dvd
    rw [offset,map_sub,eval_X,eval_C]
    change u.eval 0 - A.y = 0
    exact sub_eq_zero.mpr ((taylor_0 _ _).trans hh)
  apply remove_taylor
  rw [← pour_site Q u f z A.x A.base hp]
  apply pour_order
  intro j hj
  have he := hq j (by simpa [orders,extra,hs] using hj)
  simp only [factor,hs,Bool.false_eq_true,ite_false] at he
  have hm := map_dvd (fall u z) he
  rw [map_mul,map_pow] at hm
  exact (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc _) _).trans hm
theorem value_miss (hs : A.slope = false) (ht : A.covers f z)
    (hq : A.satisfies m v Q) (hh : f.eval A.x ≠ A.y) :
    (Polynomial.X - Polynomial.C A.x)^v ∣ read Q f z := by
  let u := Polynomial.taylor A.x f
  have hp : pour u z A.base = Polynomial.taylor A.x f := by
    simp only [base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
  have hc : Polynomial.X ∣ fall u z A.G := by
    apply fall_dvd
    rw [show u.eval 0 = f.eval A.x from taylor_0 ..]
    simp only [covers,hs,Bool.false_eq_true,ite_false] at ht
    exact ht hh
  apply remove_taylor
  rw [← pour_site Q u f z A.x A.base hp]
  apply pour_order
  intro j hj
  have he := hq j (by simp only [orders,extra,hs,Bool.false_eq_true,ite_false]; omega)
  simp only [factor,hs,Bool.false_eq_true,ite_false] at he
  have hm := map_dvd (fall u z) he
  rw [map_mul,map_pow,map_pow] at hm
  exact (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hc _) _).trans hm
def contact (A : Station s r e) (m v : ℕ) (f : Polynomial L) :=
  (if f.eval A.x = A.y then m else 0) + A.extra v
theorem vanish (ht : A.covers f z) (hq : A.satisfies m v Q) :
    (Polynomial.X - Polynomial.C A.x)^(A.contact m v f) ∣ read Q f z := by
  unfold contact extra
  cases hs : A.slope <;> by_cases hh : f.eval A.x = A.y
  · simpa only [hh,ite_true,Bool.false_eq_true,ite_false] using value_hit hs hq hh z
  · simpa only [hh,ite_false,zero_add,Bool.false_eq_true] using value_miss hs ht hq hh
  · simpa only [hh,ite_true,add_zero] using slope_hit hs ht hq hh
  · simp [hh]
end Station
end Sheet
end Quartz72
end
end

/- QuartzSample -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def insert (u v : Polynomial L) (z : L) : Panel →+* Polynomial L :=
  eval₂Hom Polynomial.C ![u,v,Polynomial.X,Polynomial.C z]
def sample (f : Polynomial L) (z : L) := insert f f.derivative z
theorem insert_monomial (u v : Polynomial L) (z : L) (d : Exp) (a : L) :
    insert u v z (monomial d a) = Polynomial.C a *
      (u^(d 0) * v^(d 1) * Polynomial.X^(d 2) * Polynomial.C z^(d 3)) := by
  rw [insert,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
  rfl
theorem insert_C (u v : Polynomial L) (z a : L) :
    insert u v z (MvPolynomial.C a) = Polynomial.C a := eval₂Hom_C ..
theorem insert_X (u v : Polynomial L) (z : L) :
    insert u v z xVar = Polynomial.X := eval₂Hom_X' ..
theorem insert_Z (u v : Polynomial L) (z : L) :
    insert u v z zVar = Polynomial.C z := eval₂Hom_X' ..
theorem insert_U (u v : Polynomial L) (z : L) : insert u v z uVar = u := eval₂Hom_X' ..
theorem insert_V (u v : Polynomial L) (z : L) : insert u v z vVar = v := eval₂Hom_X' ..
theorem sample_degree {f : Polynomial L} (hf : f.natDegree ≤ d₀) (z : L) (P : Panel) :
    (sample f z P).natDegree ≤ ht P := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [sample,insert_monomial]
  refine (Polynomial.natDegree_C_mul_le ..).trans
    (Polynomial.natDegree_mul_le.trans (le_trans ?_ (height_index hd)))
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_C,mul_zero,add_zero,grade]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_X_pow]
  refine Nat.add_le_add_right (Polynomial.natDegree_mul_le.trans ?_) _
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow,Nat.mul_add,Nat.mul_comm d₀,
    Nat.mul_comm d₀]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hf) (Nat.mul_le_mul_left _
    ((Polynomial.natDegree_derivative_le f).trans ((Nat.sub_le ..).trans hf)))
theorem sample_fixed {P : Panel} (hp : jdeg P = 0) (f g : Polynomial L) (z : L) :
    sample f z P = sample g z P := by
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have h := (jdeg_index hd).trans hp.le
  rw [sample,sample,insert_monomial,insert_monomial,show d 0 = 0 by omega,show d 1 = 0 by omega]
  simp
namespace Frame
variable (A : Frame)
def hit (f : Polynomial L) (z : L) := f.eval A.α = A.c z
theorem insert_center (u v : Polynomial L) (z : L) :
    insert u v z A.center = Polynomial.C (A.c z) := by
  rw [center,c,map_add,map_mul,insert_C,insert_C,insert_Z,map_add,map_mul]
theorem at_hit {f : Polynomial L} {z : L} (hh : A.hit f z) :
    ∃ u v : Polynomial L, ∀ P : Panel,
      insert u v z (A.shift P) = Polynomial.taylor A.α (sample f z P) := by
  obtain ⟨u,hu,_⟩ := Sheet.taylor_slope (show f.eval A.α = A.c z from hh)
  let v := u.derivative
  have hv : u + Polynomial.X * v = Polynomial.taylor A.α f.derivative := by
    rw [Polynomial.taylor_derivative,← hu,map_add,Polynomial.derivative_C,
      Polynomial.derivative_mul,Polynomial.derivative_X,mul_one,zero_add,add_comm,mul_comm]
  have he : (insert u v z).comp A.shift.toRingHom =
      (Polynomial.taylorAlgHom A.α).toRingHom.comp (sample f z) := by
    apply ringHom_ext
    · intro a
      change insert u v z (A.shift (MvPolynomial.C a)) =
        Polynomial.taylor A.α (sample f z (MvPolynomial.C a))
      rw [shift_C,insert_C,sample,insert_C,Polynomial.taylor_C]
    · intro i
      change insert u v z (A.shift (MvPolynomial.X i)) = Polynomial.taylor A.α (sample f z (MvPolynomial.X i))
      fin_cases i
      · change insert u v z (A.shift uVar) = Polynomial.taylor A.α (sample f z uVar)
        rw [shift_u,map_add,map_mul,insert_center,insert_X,insert_U,sample,insert_U,mul_comm,hu]
      · change insert u v z (A.shift vVar) = Polynomial.taylor A.α (sample f z vVar)
        rw [shift_v,map_add,map_mul,insert_U,insert_X,insert_V,sample,insert_V,hv]
      · change insert u v z (A.shift xVar) = Polynomial.taylor A.α (sample f z xVar)
        rw [shift_x,map_add,insert_X,insert_C,sample,insert_X,Polynomial.taylor_X]
      · change insert u v z (A.shift zVar) = Polynomial.taylor A.α (sample f z zVar)
        rw [shift_z,insert_Z,sample,insert_Z,Polynomial.taylor_C]
  exact ⟨u,v,fun P => DFunLike.congr_fun he P⟩
theorem contact_at {f : Polynomial L} {z : L} (hh : A.hit f z) {P : Panel} {m : ℕ}
    (hp : xVar^m ∣ A.shift P) :
    (Polynomial.X - Polynomial.C A.α)^m ∣ sample f z P := by
  obtain ⟨u,v,hu⟩ := A.at_hit hh
  apply Sheet.remove_taylor
  rw [← hu]
  have hm := map_dvd (insert u v z) hp
  rwa [map_pow,insert_X] at hm
theorem contact_fixed {f : Polynomial L} {z : L} {P : Panel} {m : ℕ}
    (hp : xVar^m ∣ A.shift P) (hj : jdeg P = 0) :
    (Polynomial.X - Polynomial.C A.α)^m ∣ sample f z P := by
  rw [sample_fixed hj f (Polynomial.C (A.c z))]
  exact A.contact_at Polynomial.eval_C hp
end Frame
end Pressure
end Quartz72
end
end

/- QuartzMerit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Plan
variable {a b x₀ x₁ x₂ t₀ t₁ t₂ n₀ n₁ n₂ r : ℤ} (p : Plan)
theorem time_i (ht : interpolate a b t₀ t₁ t₂) :
    interpolate a b (p.time t₀) (p.time t₁) (p.time t₂) :=
  (interpolate.const ..).add ((ht.sub (interpolate.const ..)).mul _)
theorem big_i (ht : interpolate a b t₀ t₁ t₂) :
    interpolate a b (p.big t₀) (p.big t₁) (p.big t₂) :=
  (((p.time_i ht).mul _).sub (interpolate.const ..)).sub
    ((((interpolate.const ..).sub ht).mulR _).add (ht.mulR _))
theorem bill_i (hx : interpolate a b x₀ x₁ x₂) (ht : interpolate a b t₀ t₁ t₂)
    (hn : interpolate a b n₀ n₁ n₂) :
    interpolate a b (p.bill x₀ t₀ n₀) (p.bill x₁ t₁ n₁) (p.bill x₂ t₂ n₂) :=
  (((((interpolate.const ..).sub hn).mulR _).add ((hn.sub hx).mulR _)).add
    ((hx.sub ht).mulR _)).add (ht.mulR _)
theorem small_c (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : interpolate a b x₀ x₁ x₂)
    (ht : interpolate a b t₀ t₁ t₂) :
    (a+b)*p.small x₂ t₂ ≤ a*p.small x₀ t₀ + b*p.small x₁ t₁ :=
  active_convex _ _ ha hb (((p.time_i ht).sub (interpolate.const ..)).sub hx)
theorem pass {p : Plan} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b)
    (hx : interpolate a b x₀ x₁ x₂) (ht : interpolate a b t₀ t₁ t₂)
    (hn : interpolate a b n₀ n₁ n₂)
    (h₀ : 100 ≤ p.merit r x₀ t₀ n₀) (h₁ : 100 ≤ p.merit r x₁ t₁ n₁) :
    100 ≤ p.merit r x₂ t₂ n₂ := by
  have hu := (p.big_i ht).mul p.k
  have hv := (p.bill_i hx ht hn).mul r
  have hw := mul_le_mul_of_nonneg_left (p.small_c ha hb hx ht) hr
  apply le_of_mul_le_mul_left _ hab
  have hq := add_le_add (mul_le_mul_of_nonneg_left h₀ ha) (mul_le_mul_of_nonneg_left h₁ hb)
  unfold merit at hq ⊢
  unfold interpolate at hu hv
  linarith only [hu,hv,hw,hq]
theorem area_mono {B w m n : ℕ} (h : m ≤ n) : area B w m ≤ area B w n :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => by omega
theorem merit_mono (hr : 0 ≤ r) {x t j k : ℤ} (hk : j ≤ k) :
    p.merit r x t k ≤ p.merit r x t j := by
  unfold merit
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ hr
  apply sub_le_sub_left
  have hh : area (p.B-3) (p.w-1) (p.m-2) ≤ area (p.B-3) (p.w-1) (p.m-1) :=
    area_mono (by omega)
  have ht := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (sub_nonneg.mpr hk)
  unfold bill
  linarith only [ht]
theorem between {l u z : ℤ} : interpolate (u-z) (z-l) l u z := by
  unfold interpolate
  ring
def ends (p : Plan) (r x : ℤ) : Prop :=
  100 ≤ p.merit r x 0 (min sites (far+x)) ∧ 100 ≤ p.merit r x x far ∧
    (slack ≤ x → 100 ≤ p.merit r x (x-slack) sites)
instance (r x : ℤ) : Decidable (p.ends r x) := by unfold ends; infer_instance
theorem ends_pass (hr : 0 ≤ r) {l u x : ℤ} (hl : l ≤ x) (hu : x ≤ u)
    (hs : u ≤ slack ∨ slack ≤ l) (ha : p.ends r l) (hb : p.ends r u) : p.ends r x := by
  by_cases he : l = u
  · rwa [show x = u by omega]
  have hp : 0 < u-x+(x-l) := by omega
  have main {a b c : ℤ} (ht : interpolate (u-x) (x-l) a b c) {e f g : ℤ}
      (hn : interpolate (u-x) (x-l) e f g) :=
    pass (p := p) hr (sub_nonneg.mpr hu) (sub_nonneg.mpr hl) hp
      (between (l := l) (u := u) (z := x)) ht hn
  have hmid := main between (interpolate.const _ _ far) ha.2.1 hb.2.1
  rcases hs with hs|hs
  · have h₀ := main (interpolate.const _ _ 0) ((interpolate.const _ _ far).add between)
    have h₁ := ha.1
    have h₂ := hb.1
    rw [min_eq_right (by unfold sites far slack at *; omega)] at h₁ h₂
    refine ⟨?_,hmid,?_⟩
    · rw [min_eq_right (by unfold sites far slack at *; omega)]
      exact h₀ h₁ h₂
    · intro hx
      rw [show x = u by omega]
      exact hb.2.2 (by omega)
  · have h₀ := main (interpolate.const _ _ 0) (interpolate.const _ _ sites)
    have h₁ := ha.1
    have h₂ := hb.1
    rw [min_eq_left (by unfold sites far slack at *; omega)] at h₁ h₂
    refine ⟨?_,hmid,fun _ => ?_⟩
    · rw [min_eq_left (by unfold sites far slack at *; omega)]
      exact h₀ h₁ h₂
    · exact main (between.sub (interpolate.const _ _ slack)) (interpolate.const _ _ sites)
        (ha.2.2 hs) (hb.2.2 (by omega))
end Plan
end Pressure
end Quartz72
end
end

/- QuartzVertices -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Plan
variable {x t n r : ℤ} {p : Plan}
theorem ends.pass_t (hr : 0 ≤ r) (he : p.ends r x) (ht : 0 ≤ t) (hx : t ≤ x)
    (hn : n ≤ sites) (hb : n+t ≤ far+x) : 100 ≤ p.merit r x t n := by
  have zero : 100 ≤ p.merit r x 0 n := he.1.trans (p.merit_mono hr (le_min hn (by omega)))
  by_cases ht₀ : t = 0
  · exact ht₀.symm ▸ zero
  have heq : (far : ℤ) + slack = sites := by decide
  by_cases h : x ≤ slack
  · refine le_trans (b := p.merit r x t (far+x-t)) ?_ (p.merit_mono hr (by omega))
    refine pass hr (show 0 ≤ x-t by omega) (show 0 ≤ t-0 by omega) (by omega)
      (interpolate.const ..) between ?_ he.1 he.2.1
    rw [min_eq_right (by omega)]
    unfold interpolate
    ring
  have hm := he.2.2 (by omega)
  by_cases h' : t ≤ x-slack
  · refine le_trans (b := p.merit r x t sites) ?_ (p.merit_mono hr hn)
    have h₀ := he.1
    rw [min_eq_left (by omega)] at h₀
    exact pass hr (show 0 ≤ x-slack-t by omega) (show 0 ≤ t-0 by omega) (by omega)
      (interpolate.const ..) between (interpolate.const ..) h₀ hm
  · refine le_trans (b := p.merit r x t (far+x-t)) ?_ (p.merit_mono hr (by omega))
    refine pass hr (show 0 ≤ x-t by omega) (show 0 ≤ t-(x-slack) by omega) (by
      unfold slack; omega) (interpolate.const ..) between ?_ hm he.2.1
    rw [← heq]
    unfold interpolate
    ring
def checked (p : Plan) (x : ℤ) := p.ends (p.k-1 : ℤ) x ∧ p.ends p.k x
instance (x : ℤ) : Decidable (p.checked x) := by unfold checked; infer_instance
theorem checked_pass {l u : ℤ} (hp : p.regular) (hl : l ≤ x) (hu : x ≤ u)
    (hs : u ≤ slack ∨ slack ≤ l) (ha : p.checked l) (hb : p.checked u) : p.checked x := by
  have hk := hp.2.2.2.2.2.2.2.2.1
  exact ⟨p.ends_pass (by omega) hl hu hs ha.1 hb.1,p.ends_pass (by omega) hl hu hs ha.2 hb.2⟩
theorem checked.margin (hc : p.checked x) (hp : p.regular)
    (ht : 0 ≤ t) (hx : t ≤ x) (hn : n ≤ sites) (hb : n+t ≤ far+x)
    {E R : ℤ} (hE : 0 ≤ E) (hr₀ : (p.k-1 : ℤ)*E ≤ R) (hr₁ : R ≤ p.k * E) :
    100*E ≤ (p.k*E) * p.big t - R * (p.small x t - p.bill x t n) := by
  have hk := hp.2.2.2.2.2.2.2.2.1
  have h₀ := mul_le_mul_of_nonneg_right (hc.1.pass_t (by omega) ht hx hn hb) hE
  have h₁ := mul_le_mul_of_nonneg_right (hc.2.pass_t (by omega) ht hx hn hb) hE
  unfold merit at h₀ h₁
  by_cases hu : 0 ≤ p.small x t - p.bill x t n
  · have hh := mul_le_mul_of_nonneg_right hr₁ hu
    linarith only [h₁,hh]
  · have hh := mul_le_mul_of_nonpos_right hr₀ (le_of_not_ge hu)
    linarith only [h₀,hh]
def first : Plan := ⟨36,7,26,17,11⟩
def second : Plan := ⟨32,5,22,15,16⟩
def third : Plan := ⟨28,4,19,13,21⟩
def middle170 : Plan := ⟨31,4,21,14,19⟩
theorem middle170_ok : middle170.regular := by decide
def fourth : Plan := ⟨25,3,17,11,26⟩
theorem first_ok : first.regular := by decide
theorem second_ok : second.regular := by decide
theorem third_ok : third.regular := by decide
theorem fourth_ok : fourth.regular := by decide
end Plan
end Pressure
end Quartz72
end
end

/- QuartzCertificate -/
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Plan
def middle146 : Plan := ⟨31,6,21,16,15⟩
theorem middle146_ok : middle146.regular := by decide
theorem middle146_lo : middle146.checked 145000 := by decide +kernel
theorem middle146_hi : middle146.checked 148000 := by decide +kernel
theorem first_0 : first.checked 0 := by decide +kernel
theorem first_slack : first.checked slack := by decide +kernel
theorem first_115 : first.checked 113330 := by decide +kernel
theorem second_115 : second.checked 113330 := by decide +kernel
theorem second_155 : second.checked 145000 := by decide +kernel
theorem third_155 : third.checked 148000 := by decide +kernel
theorem third_180 : third.checked 172000 := by decide +kernel
theorem mid_low : middle170.checked 172000 := by decide +kernel
theorem mid_high : middle170.checked 180000 := by decide +kernel
theorem fourth_180 : fourth.checked 180000 := by decide +kernel
theorem fourth_cap : fourth.checked cap := by decide +kernel
theorem choose {x : ℤ} (hx : 0 ≤ x) (hc : x ≤ cap) : ∃ p : Plan, p.regular ∧ p.checked x := by
  by_cases h₀ : x ≤ slack
  · exact ⟨first,first_ok,checked_pass first_ok hx h₀ (.inl le_rfl) first_0 first_slack⟩
  by_cases h₁ : x ≤ 113330
  · exact ⟨first,first_ok,checked_pass first_ok (le_of_not_ge h₀) h₁
      (.inr le_rfl) first_slack first_115⟩
  by_cases h₂ : x ≤ 145000
  · exact ⟨second,second_ok,checked_pass second_ok (le_of_not_ge h₁) h₂
      (.inr (by decide)) second_115 second_155⟩
  by_cases hm : x ≤ 148000
  · exact ⟨middle146,middle146_ok,checked_pass middle146_ok (le_of_not_ge h₂) hm
      (.inr (by decide)) middle146_lo middle146_hi⟩
  by_cases h₃ : x ≤ 172000
  · exact ⟨third,third_ok,checked_pass third_ok (le_of_not_ge hm) h₃
      (.inr (by decide)) third_155 third_180⟩
  by_cases h₄ : x ≤ 180000
  · exact ⟨middle170,middle170_ok,checked_pass middle170_ok (le_of_not_ge h₃) h₄
      (.inr (by decide)) mid_low mid_high⟩
  exact ⟨fourth,fourth_ok,checked_pass fourth_ok (le_of_not_ge h₄) hc
    (.inr (by decide)) fourth_180 fourth_cap⟩
end Plan
end Pressure
end Quartz72
end
end

/- QuartzTally -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def cnt (q : I → ℕ) (n : ℕ) := (univ.filter fun i => n ≤ q i).card
theorem indicator (q : I → ℕ) (n : ℕ) (j : ℤ) :
    (∑ i, if n ≤ q i then j else 0) = cnt q n * j := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl
theorem area_bound (B w m : ℕ) : area B w m ≤ (B+1)*((w+1)*m) := by
  calc
    _ ≤ ∑ _l ∈ range (B+1), (w+1)*m := by
      refine sum_le_sum fun l _ => ?_
      calc
        _ ≤ ∑ _j ∈ range (min l w+1), m := sum_le_sum fun j _ => by omega
        _ ≤ _ := by
          rw [sum_const,smul_eq_mul,card_range]
          exact Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [sum_const,smul_eq_mul,card_range]
namespace Plan
variable (p : Plan) (q : I → ℕ)
def timeNat (t : ℕ) := p.m*target + p.u*t - p.u*misses
def need (d : ℕ) := if 4 ≤ d then p.m+p.u else p.m
def fullFee (q : I → ℕ) := ∑ i, area p.B p.w (p.need (q i))
def subFee (q : I → ℕ) := ∑ i, area (p.B-3) (p.w-1) (p.need (q i)-q i)
theorem limits (hp : p.regular) : p.B ≤ 36 ∧ p.w ≤ 7 ∧ p.u ≤ 26 ∧ 17 ≤ p.m ∧ p.m+p.u ≤ 43 := by
  unfold regular at hp
  omega
theorem time_nat (hp : p.regular) (t : ℕ) : (p.timeNat t : ℤ) = p.time t := by
  obtain ⟨_,_,hu,hm,_⟩ := p.limits hp
  have hv : p.u*misses ≤ p.m*target + p.u*t := by unfold misses target; omega
  rw [timeNat,Int.ofNat_sub hv,time]
  push_cast
  ring
theorem upper_helper (hp : p.regular) {ι : Type} [Fintype ι] (q : ι → ℕ)
    (hc : Fintype.card ι = 262144) :
    (∑ i, area p.B p.w (p.need (q i))) ≤ 3336568832 ∧
    (∑ i, area (p.B-3) (p.w-1) (p.need (q i)-q i)) ≤ 3336568832 := by
  have bound (f : ι → ℕ) (hf : ∀ i, f i ≤ 37*(8*43)) : ∑ i, f i ≤ 3336568832 := by
    have h₀ := sum_le_sum (s := univ) (fun i _ => hf i)
    rw [sum_const,card_univ,hc,smul_eq_mul] at h₀
    exact h₀
  obtain ⟨hb,hw,_,_,hu⟩ := p.limits hp
  have hn (v : ℕ) : p.need v ≤ 43 := by unfold need; split <;> omega
  constructor
  · refine bound _ fun i => (area_bound p.B p.w (p.need (q i))).trans ?_
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (hn _))
  · refine bound _ fun i => (area_bound (p.B-3) (p.w-1) (p.need (q i)-q i)).trans ?_
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans (hn _)))
theorem fee_upper (hp : p.regular) :
    p.fullFee q ≤ 3336568832 ∧ p.subFee q ≤ 3336568832 :=
  p.upper_helper hp q (by rw [IRSProfile.card_index])
theorem full_sum :
    (p.fullFee q : ℤ) =
    (sites - (cnt q 4 : ℤ)) * area p.B p.w p.m +
      (cnt q 4 : ℤ) * area p.B p.w (p.m+p.u) := by
  let a : ℤ := area p.B p.w p.m
  let b : ℤ := area p.B p.w (p.m+p.u)
  have hs (i : I) : (area p.B p.w (p.need (q i)) : ℤ) =
      a + (if 4 ≤ q i then b-a else 0) := by
    unfold need
    split <;> simp [a,b]
  rw [fullFee,Nat.cast_sum]
  simp_rw [hs]
  rw [sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,nsmul_eq_mul,indicator]
  unfold a b sites
  ring
theorem sub_lower (hq : ∀ i, q i ≤ 4) :
    p.bill (cnt q 3) (cnt q 4) (cnt q 2) ≤ (p.subFee q : ℤ) := by
  let a : ℤ := area (p.B-3) (p.w-1) (p.m-1)
  let b : ℤ := area (p.B-3) (p.w-1) (p.m-2)
  let c : ℤ := area (p.B-3) (p.w-1) (p.m-3)
  let d : ℤ := area (p.B-3) (p.w-1) (p.m+p.u-4)
  have hs (i : I) : a + (if 2 ≤ q i then b-a else 0) + (if 3 ≤ q i then c-b else 0) +
      (if 4 ≤ q i then d-c else 0) ≤ (area (p.B-3) (p.w-1) (p.need (q i)-q i) : ℤ) := by
    rcases show q i = 0 ∨ q i = 1 ∨ q i = 2 ∨ q i = 3 ∨ q i = 4 by
      have := hq i; omega with h|h|h|h|h
    · simp only [h,need,show ¬4 ≤ 0 by decide,show ¬2 ≤ 0 by decide,show ¬3 ≤ 0 by decide,
        ite_false,add_zero,Nat.sub_zero]
      exact Int.ofNat_le.mpr (area_mono (by omega))
    · simp [h,need,a]
    · simp [h,need,b]
    · simp [h,need,c]
    · simp [h,need,d]
  have ht := sum_le_sum (s := univ) (fun i _ => hs i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,
    IRSProfile.card_index,nsmul_eq_mul,indicator,indicator,indicator] at ht
  rw [subFee,Nat.cast_sum]
  unfold a b c d at ht
  unfold bill sites
  push_cast at ht ⊢
  linarith only [ht]
end Plan
end Pressure
end Quartz72
end
end

/- QuartzCount -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def layers (B w L₀ : ℕ) := ∑ l ∈ range (B+1), (min l w+1)*(L₀-d₀*l)
theorem layers_eq (B w L₀ gap : ℕ) :
    (layers B w (L₀-gap) : ℤ) = active B w ((L₀:ℤ)-gap) := by
  rw [layers,Nat.cast_sum,active]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul]
  congr 1
  have hd : ((d₀*i : ℕ) : ℤ) = (d₀:ℤ)*i := Nat.cast_mul ..
  omega
theorem layers_lower (B w L₀ : ℕ) :
    (cols B w : ℤ)*L₀ - (d₀ : ℤ)*weights B w ≤ layers B w L₀ := by
  rw [cols,weights,layers,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,sum_mul,mul_sum,
    ← sum_sub_distrib]
  refine sum_le_sum fun l _ => ?_
  have hu : (L₀ : ℤ) - d₀*(l:ℤ) ≤ ((L₀-d₀*l : ℕ) : ℤ) := by
    have : ((d₀*l : ℕ) : ℤ) = (d₀:ℤ)*l := by norm_cast
    omega
  have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ ((min l w+1 : ℕ):ℤ) by positivity)
  rw [Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
namespace Plan
variable (p : Plan) {q : I → ℕ}
theorem bill_mono {x y t n : ℤ} (h : y ≤ x) : p.bill x t n ≤ p.bill y t n := by
  have hh : area (p.B-3) (p.w-1) (p.m-3) ≤ area (p.B-3) (p.w-1) (p.m-2) :=
    area_mono (by omega)
  have ht := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (sub_nonneg.mpr h)
  unfold bill
  linarith only [ht]
theorem small_fee (hq : ∀ i, q i ≤ 4) {x : ℕ} (hx : cnt q 3 ≤ x) :
    p.bill x (cnt q 4) (cnt q 2) ≤ (p.subFee q : ℤ) :=
  (p.bill_mono (Int.ofNat_le.mpr hx)).trans (p.sub_lower q hq)
theorem big_fee (hp : p.regular) (q : I → ℕ) :
    p.big (cnt q 4) ≤ (layers p.B p.w (p.timeNat (cnt q 4)) : ℤ) - p.fullFee q := by
  rw [big,← p.time_nat hp,← p.full_sum]
  exact sub_le_sub (layers_lower ..) le_rfl
theorem small_fee_exact (hp : p.regular) (x t : ℕ) :
    p.small x t = (layers (p.B-3) (p.w-1) (p.timeNat t - (3*d₀+x)) : ℤ) := by
  rw [layers_eq,small,p.time_nat hp]
  push_cast
  rw [sub_add_eq_sub_sub]
end Plan
end Pressure
end Quartz72
end
end

/- QuartzBalance -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Plan
variable {E R x : ℕ} {p : Plan} {q : I → ℕ}
theorem checked.balance (hp : p.regular) (hc : p.checked x) (hq : ∀ i, q i ≤ 4)
    (hn : cnt q 2 + cnt q 4 ≤ far+x) (hx : cnt q 3 ≤ x)
    (hE : 42614129160 ≤ E) (hr : (p.k-1)*E ≤ R) (hR : R ≤ p.k*E) :
    R*layers (p.B-3) (p.w-1) (p.timeNat (cnt q 4) - (3*d₀+x)) +
      (p.k*E+p.B)*p.fullFee q <
    p.k*E*layers p.B p.w (p.timeNat (cnt q 4)) + (R-p.B)*p.subFee q := by
  have hx' : cnt q 4 ≤ x := by
    refine le_trans (b := cnt q 3) ?_ hx
    apply card_le_card
    intro i hi
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h₀,le_trans (by decide : 3 ≤ 4) h₁⟩
  have hc₂ : cnt q 2 ≤ sites := by
    refine le_trans (card_filter_le ..) ?_
    rw [card_univ,IRSProfile.card_index]
  have hk := hp.2.2.2.2.2.2.2.2.1
  have hkb : (p.k:ℤ)-1 = (↑(p.k-1):ℤ) := by omega
  have hrg : R ≥ p.B := by
    have hu : p.B ≤ 36 := hp.2.1
    have ht := Nat.mul_le_mul_right E (show 1 ≤ p.k-1 by omega)
    rw [one_mul] at ht
    omega
  have hmar := hc.margin hp (t := (cnt q 4 : ℤ)) (n := (cnt q 2 : ℤ))
    (E := (E:ℤ)) (R := (R:ℤ)) (by positivity) (by exact_mod_cast hx')
    (by exact_mod_cast hc₂) (by exact_mod_cast hn) (by positivity)
    (by rw [hkb]; exact_mod_cast hr) (by exact_mod_cast hR)
  rw [p.small_fee_exact hp] at hmar
  have hbig := mul_le_mul_of_nonneg_left (p.big_fee hp q)
    (show 0 ≤ (p.k:ℤ)*E by positivity)
  have hs := mul_le_mul_of_nonneg_left (p.small_fee hq hx) (Int.natCast_nonneg R)
  have hpay : (p.B:ℤ)*(p.fullFee q + (p.subFee q:ℤ)) < 100*E := by
    obtain ⟨h₀,h₁⟩ := p.fee_upper q hp
    have hb := hp.2.1
    have ht : p.B * (p.fullFee q + p.subFee q) < 100*E :=
      (Nat.mul_le_mul hb (Nat.add_le_add h₀ h₁)).trans_lt (by omega)
    exact_mod_cast ht
  apply Int.ofNat_lt.mp
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Int.ofNat_sub hrg]
  linarith only [hmar,hbig,hs,hpay]
end Plan
end Pressure
end Quartz72
end
end

/- QuartzPlanCost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
theorem cnt_le (q : I → ℕ) (j : ℕ) : cnt q j ≤ sites := by
  refine le_trans (card_filter_le ..) ?_
  rw [card_univ,IRSProfile.card_index]
theorem layers_mono {B w h₁ h₂ : ℕ} (h : h₁ ≤ h₂) : layers B w h₁ ≤ layers B w h₂ :=
  sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by omega)
theorem admissible_plan {E e s : ℕ} {q : I → ℕ}
    (hE : 42614129160 ≤ E) (he : e ≤ E) (hq : ∀ i, q i ≤ 4)
    (hn : cnt q 2 + cnt q 4 ≤ far+s) (hx : cnt q 3 ≤ s) :
    ∃ p : Plan, p.regular ∧
      let L₀ := p.timeNat (cnt q 4)
      let S := p.k*E
      let R := S-e
      R*layers (p.B-3) (p.w-1) (L₀ - (3*d₀+s)) + (S+p.B)*p.fullFee q <
        S*layers p.B p.w L₀ + (R-p.B)*p.subFee q := by
  let x := min s cap
  obtain ⟨p,hp,hc⟩ := Plan.choose (x := x) (by positivity)
    (Int.ofNat_le.mpr (min_le_right ..))
  refine ⟨p,hp,?_⟩
  have hn' : cnt q 2 + cnt q 4 ≤ far+x := by
    have := cnt_le q 2
    have := cnt_le q 4
    unfold x sites far cap at *
    omega
  have hx' : cnt q 3 ≤ x := le_min hx ((cnt_le q 3).trans (by decide))
  have hk := hp.2.2.2.2.2.2.2.2.1
  have hr : (p.k-1)*E ≤ p.k*E-e := by rw [Nat.sub_mul,one_mul]; omega
  have ht := hc.balance hp hq hn' hx' hE hr (Nat.sub_le ..)
  have hl : p.timeNat (cnt q 4) - (3*d₀+s) ≤ p.timeNat (cnt q 4) - (3*d₀+x) :=
    Nat.sub_le_sub_left (Nat.add_le_add_left (min_le_left ..) _) _
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ (layers_mono hl)) _) ht
namespace Plan
theorem regular.degree_limits {p : Plan} (hp : p.regular) : 2 ≤ p.degree ∧ p.degree ≤ 50 := by
  unfold degree regular at *
  omega
theorem regular.price {p : Plan} (hp : p.regular) {E M : ℕ}
    (hE : 42614129160 ≤ E) (hc : 10000*M ≤ 10000*p.degree +
      10000*((p.k+p.w)*E+p.degree)+89000*(p.degree-1)*((p.k+p.w)*E+p.degree)) :
    M ≤ 7910*E := by
  have hh := hp.degree_limits
  have ht := hp.2.2.2.2.2.2.2.2.2.2
  have hu := Nat.mul_le_mul_right E ht
  have hv : (10+89*(p.degree-1))*p.degree ≤ (10+89*49)*50 :=
    Nat.mul_le_mul (by omega) hh.2
  linarith only [hc,hu,hv,hh.2,hE]
end Plan
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem count_resultant (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {p : Plan} (hp : p.regular) {E : ℕ} (hE : 42614129160 ≤ E) {R : Law}
    (hn : R ≠ 0) (hv : degreeOf 1 R = 0) (hc : degreeOf 2 R = 0)
    (hu : degreeOf 0 R ≤ p.degree) (hz : degreeOf 3 R ≤ (p.k+p.w)*E+p.degree)
    (he : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) R = 0) : Γ.card ≤ 7910*E :=
  hp.price hE (h.scalar_small hΓ hn hv hc hu hz hp.degree_limits.1
    (hp.degree_limits.2.trans (by decide)) he)
end Pressure
end Quartz72
end
end

/- QuartzMarks -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
structure Profile (A : I → Frame) (P : Panel) (q : I → ℕ) : Prop where
  cap : ∀ i, q i ≤ 4
  vanish : ∀ i, xVar^(q i) ∣ (A i).shift P
  exactOrder : ∀ i, ¬ xVar^(q i+1) ∣ (A i).shift P
def score (A : I → Frame) (f : Polynomial L) (z : L) :=
  (univ.filter fun i => (A i).hit f z).card
def lost (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) :=
  (univ.filter fun i => 4 ≤ q i ∧ ¬(A i).hit f z).card
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : Polynomial L} {z : L}
theorem degree_floor (ha : Function.Injective fun i => (A i).α) (hf : f.natDegree ≤ d₀)
    (hn : sample f z P ≠ 0) (m : I → ℕ)
    (hm : ∀ i, (Polynomial.X - Polynomial.C (A i).α)^(m i) ∣ sample f z P) :
    ∑ i, m i ≤ ht P := by
  let b (i : I) := (Polynomial.X - Polynomial.C (A i).α)^m i
  have hd : (∏ i, b i) ∣ sample f z P :=
    Fintype.prod_dvd_of_coprime (fun i j hij =>
      (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
  have hd' := (Polynomial.natDegree_le_of_dvd hd hn).trans (sample_degree hf _ _)
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)] at hd'
  simpa only [b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hd'
theorem tip_cap (hh : Profile A P q) (ha : Function.Injective fun i => (A i).α)
    (hf : f.natDegree ≤ d₀) (hn : sample f z (tip P) ≠ 0)
    (hx : jdeg P ≤ 3) (hv : degreeOf 1 P ≤ 1) :
    cnt q 3 ≤ ht P - 3*d₀ := by
  have hz := Nat.eq_zero_of_le_zero ((tip_deg P).trans (by omega))
  refine le_trans ?_ (tip_ht P)
  unfold cnt
  rw [Finset.card_filter]
  apply degree_floor ha hf hn
  intro i
  split
  · rename_i hi
    exact (A i).contact_fixed ((A i).tip_dvd₃ hv
      ((pow_dvd_pow _ hi).trans (hh.vanish i))) hz
  · rw [pow_zero]
    exact one_dvd _
def strength (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) (i : I) :=
  if (A i).hit f z then (if 2 ≤ q i then 1 else 0) + (if 4 ≤ q i then 1 else 0) else 0
theorem strength_generic {ι : Type} [Fintype ι] (q : ι → ℕ) (h : ι → Prop)
    [DecidablePred h] :
    (univ.filter fun i => 2 ≤ q i).card + (univ.filter fun i => 4 ≤ q i).card +
    (univ.filter h).card ≤
    (∑ i, if h i then (if 2 ≤ q i then 1 else 0) + (if 4 ≤ q i then 1 else 0) else 0) +
    Fintype.card ι + (univ.filter fun i => 4 ≤ q i ∧ ¬h i).card := by
  have ht : Fintype.card ι = (∑ _ : ι, 1 : ℕ) := by rw [sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,Finset.card_filter,ht,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : h i <;>
    simp only [hi,not_true_eq_false,not_false_eq_true,and_false,and_true,↓reduceIte] <;>
    split_ifs <;> omega
theorem strength_sum (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) :
    cnt q 2 + cnt q 4 + score A f z ≤ (∑ i, strength A f z q i) + sites + lost A f z q := by
  have he := strength_generic q (fun i => (A i).hit f z)
  rw [IRSProfile.card_index] at he
  exact he
theorem mixed_cap (hh : Profile A P q) (ha : Function.Injective fun i => (A i).α)
    (hf : f.natDegree ≤ d₀) (hn : sample f z (mixed P) ≠ 0)
    (hv : degreeOf 1 P ≤ 1) (hs : target ≤ score A f z) (hl : lost A f z q ≤ misses) :
    cnt q 2 + cnt q 4 ≤ far + (ht P - 3*d₀) := by
  have hu : ∑ i, strength A f z q i ≤ ht (mixed P) := by
    apply degree_floor ha hf hn
    intro i
    by_cases hi : (A i).hit f z
    · refine (A i).contact_at hi ?_
      rw [strength,ite_eq_left hi]
      by_cases h₄ : 4 ≤ q i
      · rw [ite_eq_left (show 2 ≤ q i by omega),ite_eq_left h₄]
        exact (A i).mixed_dvd₄ hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
      · rw [ite_eq_right h₄,add_zero]
        split
        · rename_i h₂
          exact (A i).mixed_dvd₂ hv ((pow_dvd_pow _ h₂).trans (hh.vanish i))
        · rw [pow_zero]; exact one_dvd _
    · rw [strength,ite_eq_right hi,pow_zero]; exact one_dvd _
  have he := strength_sum A f z q
  have hm := hu.trans (mixed_ht P)
  unfold d₀ sites target misses far at *
  omega
end Pressure
end Quartz72
end
end

/- QuartzBoundary -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {d : Exp}
theorem deg_dvd (i : Fin 4) (h : P ∣ Q) (hn : Q ≠ 0) : degreeOf i P ≤ degreeOf i Q := by
  obtain ⟨R,rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right ..
namespace Frame
variable (A : Frame)
theorem move_nonzero (hn : P ≠ 0) : A.move P ≠ 0 := by
  intro hh
  have he := congrArg A.reverse.move hh
  rw [A.move_back,map_zero] at he
  exact hn he
theorem boundary (hi : Irreducible P) (hv : degreeOf 1 P = 1) :
    ∃ d ∈ (A.move P).support, d 2 = 0 := by
  by_contra! hn
  have hh : xVar ^ 1 ∣ A.move P := divide_iff.mpr fun d hd => Nat.pos_of_ne_zero (hn d hd)
  rw [pow_one] at hh
  have hc := map_dvd A.reverse.move hh
  rw [A.move_back] at hc
  rcases hi.dvd_iff.mp hc with hu|hu
  · have hx := hu.map A.move
    have he : A.move (A.reverse.move xVar) = xVar := by
      simpa only [reverse_reverse] using A.reverse.move_back xVar
    rw [he] at hx
    exact (prime_X (i := (2 : Fin 4))).not_isUnit hx
  · have hz := (deg_dvd 1 hu.dvd (A.reverse.move_nonzero (X_ne_zero 2))).trans
      (A.reverse.move_slope xVar)
    rw [hv,xVar] at hz
    simp [degreeOf_X] at hz
theorem boundary_order {n : ℕ} (hu : jdeg P ≤ 3) (hv : degreeOf 1 P = 1)
    (hq : xVar^(n+1) ∣ A.shift P) (hd : d ∈ (A.move P).support) (hx : d 2 = 0) :
    n ≤ d 0 + d 1 ∧ (d 1 = 1 → n ≤ d 0) ∧ d 0 + d 1 ≤ 3 ∧ d 1 ≤ 1 := by
  have hs := (A.move_slope P).trans hv.le
  rw [A.shift_scale] at hq
  obtain ⟨h₀,h₁⟩ := scale_bottom hs hq hd
  rw [hx,zero_add] at h₀ h₁
  exact ⟨h₀,h₁,(jdeg_index hd).trans ((A.move_jdeg P).trans hu),degreeOf_le_iff.mp hs _ hd⟩
theorem order_cap (hi : Irreducible P) (hu : jdeg P ≤ 3) (hv : degreeOf 1 P = 1) :
    ¬xVar^5 ∣ A.shift P := by
  intro hh
  obtain ⟨d,hd,hx⟩ := A.boundary hi hv
  have h := A.boundary_order (n := 4) hu hv hh hd hx
  omega
theorem boundary_cubic (hu : jdeg P ≤ 3) (hv : degreeOf 1 P = 1) (hq : xVar^4 ∣ A.shift P)
    (hd : d ∈ (A.move P).support) (hx : d 2 = 0) : d 0 = 3 ∧ d 1 = 0 := by
  have h := A.boundary_order (n := 3) hu hv hq hd hx
  omega
end Frame
theorem exists_profile (A : I → Frame) (hi : Irreducible P) (hu : jdeg P ≤ 3)
    (hv : degreeOf 1 P = 1) : ∃ q, Profile A P q := by
  have hh (i : I) : ∃ n, ¬xVar^(n+1) ∣ (A i).shift P := ⟨4,(A i).order_cap hi hu hv⟩
  refine ⟨fun i => Nat.find (hh i),fun i => Nat.find_min' (hh i) ((A i).order_cap hi hu hv),?_,
    fun i => Nat.find_spec (hh i)⟩
  intro i
  cases he : Nat.find (hh i) with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n => exact not_not.mp (Nat.find_min (hh i) (show n < Nat.find (hh i) by omega))
end Pressure
end Quartz72
end
end

/- QuartzEdge -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Frame
variable (A : Frame) {P : Panel} {d : Exp} {f : Polynomial L} {z : L}
def layer (P : Panel) := (A.move P).support.filter fun d => d 2 = 0
def edge (P : Panel) := ∑ d ∈ A.layer P, Polynomial.monomial (d 3) ((A.move P).coeff d)
theorem edge_degree (P : Panel) : (A.edge P).natDegree ≤ degreeOf 3 P + jdeg P := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  exact (Polynomial.natDegree_monomial_le _).trans
    ((le_degreeOf_of_mem_support 3 (mem_filter.mp hd).1).trans (A.move_seed P))
theorem edge_ne (hi : Irreducible P) (hu : jdeg P ≤ 3) (hv : degreeOf 1 P = 1)
    (hq : xVar^4 ∣ A.shift P) : A.edge P ≠ 0 := by
  obtain ⟨d,hd,hx⟩ := A.boundary hi hv
  have hb := A.boundary_cubic hu hv hq hd hx
  have hc : (A.edge P).coeff (d 3) = (A.move P).coeff d := by
    have hh : d ∈ A.layer P := mem_filter.mpr ⟨hd,hx⟩
    rw [edge,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hh,
      Polynomial.coeff_monomial_same]
    intro e he hne
    obtain ⟨he,hy⟩ := mem_filter.mp he
    have hg := A.boundary_cubic hu hv hq he hy
    apply Polynomial.coeff_monomial_of_ne
    intro heq
    apply hne
    ext i
    fin_cases i
    · exact hg.1.trans hb.1.symm
    · exact hg.2.trans hb.2.symm
    · exact hy.trans hx.symm
    · exact heq.symm
  intro hz
  rw [hz,Polynomial.coeff_zero] at hc
  exact mem_support_iff.mp hd hc.symm
theorem edge_eval (hu : jdeg P ≤ 3) (hv : degreeOf 1 P = 1) (hq : xVar^4 ∣ A.shift P)
    (u v z : L) : eval ![u,v,0,z] (A.move P) = u^3 * (A.edge P).eval z := by
  rw [eval_eq',edge,layer,Polynomial.eval_finsetSum,mul_sum,Finset.sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [Fin.prod_univ_four]
  by_cases hx : d 2 = 0
  · obtain ⟨h₀,h₁⟩ := A.boundary_cubic hu hv hq hd hx
    simp [h₀,h₁,hx,Polynomial.eval_monomial]
    ring
  · simp [hx,zero_pow hx]
def reader (f : Polynomial L) (z : L) : Fin 4 → L :=
  ![f.eval A.α - A.c z,f.derivative.eval A.α,0,z]
theorem read_sample (P : Panel) (f : Polynomial L) (z : L) :
    eval (A.reader f z) (A.move P) = (sample f z P).eval A.α := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [move_C,eval_C,sample,insert_C,Polynomial.eval_C]
  | add P Q hP hQ =>
    rw [map_add,map_add,hP,hQ,map_add,Polynomial.eval_add]
  | mul_X P i hP =>
    rw [map_mul,map_mul,hP,map_mul,Polynomial.eval_mul]
    congr 1
    fin_cases i <;> simp [reader,move_X,center,c,vVar,zVar,xVar,uVar,sample,insert]
theorem edge_miss (hu : jdeg P ≤ 3) (hv : degreeOf 1 P = 1) (hq : xVar^4 ∣ A.shift P)
    (hf : sample f z P = 0) (hh : ¬A.hit f z) : (A.edge P).eval z = 0 := by
  have he := A.read_sample P f z
  rw [hf,Polynomial.eval_zero,reader,A.edge_eval hu hv hq] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hh))
end Frame
end Pressure
end Quartz72
end
end

/- QuartzLoss -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
theorem charge_generic {ι β : Type} [Fintype ι] (Γ : Finset β)
    (R : β → ι → Prop) [∀ z, DecidablePred (R z)] [∀ i, DecidablePred fun z => R z i]
    {m E : ℕ} (hb : ∀ i, (Γ.filter fun z => R z i).card ≤ E) :
    (m+1)*(Γ.filter fun z => m < (univ.filter (R z)).card).card ≤ Fintype.card ι * E := by
  let S := Γ.filter fun z => m < (univ.filter (R z)).card
  calc
    _ = ∑ _ ∈ S, (m+1) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ z ∈ S, (univ.filter (R z)).card :=
      sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ ≤ ∑ z ∈ Γ, (univ.filter (R z)).card :=
      sum_le_sum_of_subset (filter_subset ..)
    _ = ∑ i, (Γ.filter fun z => R z i).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ : ι, E := sum_le_sum fun i _ => hb i
    _ = _ := by rw [sum_const,smul_eq_mul,card_univ]
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : K → Polynomial L}
    {Γ : Finset K} {E : ℕ}
abbrev label : K →+* L := algebraMap K L
def bad (A : I → Frame) (q : I → ℕ) (f : K → Polynomial L) (Γ : Finset K) :=
  Γ.filter fun z => misses < lost A (f z) (label z) q
theorem bad_price (hh : Profile A P q) (hi : Irreducible P) (hu : jdeg P ≤ 3)
    (hv : degreeOf 1 P = 1) (he : degreeOf 3 P + 3 ≤ E)
    (hf : ∀ z ∈ Γ, sample (f z) (label z) P = 0) :
    (bad A q f Γ).card ≤ 1359*E := by
  let R (z : K) (i : I) := 4 ≤ q i ∧ ¬(A i).hit (f z) (label z)
  have hbound (i : I) : (Γ.filter fun z => R z i).card ≤ E := by
    by_cases hq : 4 ≤ q i
    · have hc := (pow_dvd_pow _ hq).trans (hh.vanish i)
      refine le_trans (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
        ((A i).edge_ne hi hu hv hc) label.injective.injOn ?_)
        (((A i).edge_degree P).trans ((Nat.add_le_add_left hu _).trans he))
      intro z hz
      obtain ⟨hz,_,hm⟩ := mem_filter.mp hz
      exact (A i).edge_miss hu hv hc (hf z hz) hm
    · simp [R,hq]
  have hl : (misses+1)*(bad A q f Γ).card ≤ Fintype.card I * E :=
    charge_generic Γ R hbound
  rw [IRSProfile.card_index] at hl
  unfold misses at hl
  omega
theorem need_generic {ι : Type} [Fintype ι] (h : ι → Prop) [DecidablePred h] (q : ι → ℕ)
    (p : Plan) :
    p.m * (univ.filter h).card + p.u*(univ.filter fun i => 4 ≤ q i).card =
      (∑ i, if h i then p.need (q i) else 0) +
        p.u*(univ.filter fun i => 4 ≤ q i ∧ ¬h i).card := by
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : h i <;> by_cases hq : 4 ≤ q i <;> simp [Plan.need,hi,hq]
theorem need_floor {f : Polynomial L} {z : L} (hs : target ≤ score A f z)
    (hl : lost A f z q ≤ misses) (p : Plan) :
    p.timeNat (cnt q 4) ≤ ∑ i, if (A i).hit f z then p.need (q i) else 0 := by
  have hh := need_generic (fun i => (A i).hit f z) q p
  have he := Nat.mul_le_mul_left p.m hs
  have hc := Nat.mul_le_mul_left p.u hl
  unfold Plan.timeNat cnt
  unfold score at he
  unfold lost at hc
  omega
end Pressure
end Quartz72
end
end

/- QuartzSlots -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def vector (u v x z : ℕ) : Exp := Finsupp.equivFunOnFinite.symm ![u,v,x,z]
@[simp] theorem vector₀ (u v x z : ℕ) : vector u v x z 0 = u := rfl
@[simp] theorem vector₁ (u v x z : ℕ) : vector u v x z 1 = v := rfl
@[simp] theorem vector₂ (u v x z : ℕ) : vector u v x z 2 = x := rfl
@[simp] theorem vector₃ (u v x z : ℕ) : vector u v x z 3 = z := rfl
def depth (h l _j : ℕ) := h - d₀*l
def spanAt (w m l j : ℕ) := m + min l w - l - 2*j
@[ext] structure Slot (B w S : ℕ) (f : ℕ → ℕ → ℕ) where
  l : ℕ
  j : ℕ
  a : ℕ
  k : ℕ
  hl : l ≤ B
  hj : j ≤ min l w
  ha : a < f l j
  hk : k < S
abbrev Global (B w S h : ℕ) := Slot B w S (depth h)
abbrev Local (B w S m : ℕ) := Slot B w S (spanAt w m)
namespace Slot
variable {B w S h m : ℕ} {f : ℕ → ℕ → ℕ}
def bundle (B w S : ℕ) (f : ℕ → ℕ → ℕ) :
    Slot B w S f ≃ ((l : Fin (B+1)) × (j : Fin (min l.val w+1)) × Fin (f l j) × Fin S) where
  toFun i := ⟨⟨i.l,Nat.lt_succ_of_le i.hl⟩,⟨i.j,Nat.lt_succ_of_le i.hj⟩,⟨i.a,i.ha⟩,⟨i.k,i.hk⟩⟩
  invFun i := ⟨i.1,i.2.1,i.2.2.1,i.2.2.2,Nat.le_of_lt_succ i.1.isLt,
    Nat.le_of_lt_succ i.2.1.isLt,i.2.2.1.isLt,i.2.2.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance (B w S : ℕ) (f : ℕ → ℕ → ℕ) : Fintype (Slot B w S f) :=
  Fintype.ofEquiv _ (bundle B w S f).symm
theorem card (B w S : ℕ) (f : ℕ → ℕ → ℕ) : Fintype.card (Slot B w S f) =
    S*(∑ l ∈ range (B+1), ∑ j ∈ range (min l w+1), f l j) := by
  rw [Fintype.card_congr (bundle B w S f)]
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,← sum_mul]
  rw [mul_comm S]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => Fin.sum_univ_eq_sum_range _ _
theorem global_card (B w S h : ℕ) : Fintype.card (Global B w S h) = S*layers B w h := by
  rw [card,layers]
  simp [depth]
theorem local_card (B w S m : ℕ) : Fintype.card (Local B w S m) = S*area B w m :=
  card B w S (spanAt w m)
def jet (i : Slot B w S f) := vector (i.l-i.j) i.j i.a i.k
theorem jl (i : Slot B w S f) : i.j ≤ i.l := i.hj.trans (min_le_left ..)
theorem jw (i : Slot B w S f) : i.j ≤ w := i.hj.trans (min_le_right ..)
theorem jet_inj : Function.Injective (jet (B := B) (w := w) (S := S) (f := f)) := by
  intro i j he
  have h₀ := DFunLike.congr_fun he 0
  have h₁ := DFunLike.congr_fun he 1
  simp only [jet,vector₀,vector₁] at h₀ h₁
  have := i.jl
  have := j.jl
  exact Slot.ext (by omega) h₁ (DFunLike.congr_fun he 2) (DFunLike.congr_fun he 3)
theorem mem_global {d : Exp} :
    d ∈ Set.range (jet : Global B w S h → Exp) ↔
    d 0+d 1 ≤ B ∧ d 1 ≤ w ∧ d 3 < S ∧ grade d < h := by
  constructor
  · rintro ⟨i,rfl⟩
    simp only [jet,vector₀,vector₁,vector₂,vector₃,grade,Nat.sub_add_cancel i.jl]
    refine ⟨i.hl,i.jw,i.hk,?_⟩
    have he := i.ha
    unfold depth at he
    omega
  · rintro ⟨hu,hv,hz,hx⟩
    unfold grade at hx
    refine ⟨⟨d 0+d 1,d 1,d 2,d 3,hu,le_min (Nat.le_add_left ..) hv,?_,hz⟩,?_⟩
    · unfold depth; omega
    · ext i
      fin_cases i <;> simp [jet]
end Slot
end Pressure
end Quartz72
end
end
