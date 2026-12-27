-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky077
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzBiformCenter -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (radius knot)
variable (W : Root P (label y))
def axis : Band := Polynomial.C W.N + Polynomial.C W.Q*Polynomial.X
theorem axis_eval (u : Poly) : (axis W).eval u = W.adjust u := by
  simp [axis,Root.adjust]
def project (n : ℕ) (M : Band) : Poly :=
  ∑ i ∈ M.support, M.coeff i*(-W.N)^i * W.Q^(n-i)
theorem project_bound (hM : M.natDegree ≤ n) (h : Small M m) :
    (project W n M).natDegree ≤ m+n*radius W := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hx := h i (Polynomial.mem_support_iff.mp hi)
  have hi' := (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hM
  obtain ⟨h₁,h₂⟩ := Link.radius_eq W
  refine Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans ?_)
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow,Polynomial.natDegree_neg]
  have hu := Nat.mul_le_mul_left i h₁
  have hv := Nat.mul_le_mul_left (n-i) h₂
  rw [Nat.mul_add] at hu
  have he : i*radius W+(n-i)*radius W = n*radius W := by
    rw [← Nat.add_mul,Nat.add_sub_of_le hi']
  omega
theorem axis_term (u : Poly) (hi : j ≤ n) :
    axis W ∣ Polynomial.C W.Q^n * (Polynomial.C u*Polynomial.X^j) -
      Polynomial.C (u*(-W.N)^j*W.Q^(n-j)) := by
  have hh : axis W ∣ (Polynomial.C W.Q * Polynomial.X)^j -
      (Polynomial.C (-W.N) : Band)^j := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
    rw [map_neg,sub_neg_eq_add,add_comm]
    exact dvd_refl _
  have hm : (Polynomial.C W.Q : Band)^n = Polynomial.C W.Q^j*Polynomial.C W.Q^(n-j) := by
    rw [← pow_add,Nat.add_sub_of_le hi]
  rw [hm,map_mul,map_mul,map_pow,map_pow]
  convert dvd_mul_of_dvd_right hh (Polynomial.C u * Polynomial.C W.Q^(n-j)) using 1
  rw [mul_pow]
  ring
theorem axis_remainder (hM : M.natDegree ≤ n) :
    axis W ∣ Polynomial.C W.Q^n * M - Polynomial.C (project W n M) := by
  unfold project
  conv_rhs => lhs; rhs; rw [M.as_sum_support_C_mul_X_pow]
  rw [map_sum,mul_sum,← sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => axis_term W _ ?_
  exact (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hM
end Biform
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformDivide -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (radius knot)
variable (W : Root P (label y))
theorem coprime_axis : IsRelPrime (axis W) (Polynomial.C W.Q) := by
  intro D ha hd
  have hs := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr W.q_ne)
  rw [Polynomial.natDegree_C] at hs
  have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hs)
  rw [he] at ha hd ⊢
  apply IsUnit.map
  refine W.primitive ?_ ?_
  · simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd 0
  · simpa [axis] using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp ha 0
theorem axis_degree : (axis W).natDegree = 1 := by
  rw [axis,Polynomial.natDegree_add_eq_right_of_natDegree_lt,Polynomial.natDegree_C_mul_X _ W.q_ne]
  rw [Polynomial.natDegree_C,Polynomial.natDegree_C_mul_X _ W.q_ne]
  decide
theorem axis_nonzero : axis W ≠ 0 := by
  intro h
  have he := axis_degree W
  rw [h,Polynomial.natDegree_zero] at he
  contradiction
theorem axis_dvd (hM : M.natDegree ≤ n) (h : project W n M = 0) : axis W ∣ M := by
  have he := axis_remainder W hM
  rw [h,map_zero,sub_zero] at he
  exact (coprime_axis W).pow_right.dvd_of_dvd_mul_left he
theorem project_mod (hM : M.natDegree ≤ n) (u : Poly) :
    W.adjust u ∣ W.Q^n*M.eval u-project W n M := by
  have he := map_dvd (Polynomial.evalRingHom u) (axis_remainder W hM)
  simpa only [Polynomial.coe_evalRingHom,axis_eval,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C] using he
theorem project_good {A : Frame} (hM : M.natDegree ≤ n) (hg : W.Good A)
    (hk : 1 ≤ k) (h : ∀ f, A.hit f (label y) → knot A^k ∣ M.eval f) :
    knot A^k ∣ project W n M := by
  obtain ⟨f,hf,hh⟩ := W.right_lift A hg hk
  apply (dvd_sub_right (dvd_mul_of_dvd_right (h f hf) (W.Q^n))).mp
  exact hh.trans (project_mod W hM f)
theorem project_vertical {t : Poly} (hd : Polynomial.C t ∣ M) :
    t ∣ project W n M := by
  refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
  exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd i
end Biform
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformQuotient -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (radius knot)
variable (W : Root P (label y))
theorem Low.useFactor (h : Low u (j+k) n) (hv : v.natDegree ≤ k) : Low (v*u) j n := by
  intro he
  have := h (right_ne_zero_of_mul he)
  exact (Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans (by omega)
theorem Low.dropFactor (h : Low (v*u) j n) (hv : v ≠ 0) : Low u (j+v.natDegree) n := by
  intro he
  have hh := h (mul_ne_zero hv he)
  rw [Polynomial.natDegree_mul hv he] at hh
  omega
theorem axis_coeff (M : Band) (i : ℕ) :
    (axis W * M).coeff (i+1) = W.N*M.coeff (i+1) + W.Q*M.coeff i := by
  rw [axis,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_mul]
theorem axis_const (M : Band) :
    (axis W * M).coeff 0 = W.N*M.coeff 0 := by
  rw [axis,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_mul_zero,mul_zero,add_zero]
theorem divide_small (h : Small (axis W*M) n) (i : ℕ) :
    Low (M.coeff i) (i*d₀+(d₀+radius W)) n := by
  let Ok (j : ℕ) := Low (M.coeff j) (j*d₀+(d₀+radius W)) n
  let S := M.support.filter fun j => ¬Ok j
  have hh (j : ℕ) (hj : ¬Ok j) : j ∈ S := mem_filter.mpr
    ⟨Polynomial.mem_support_iff.mpr (fun he => hj (fun hn => (hn he).elim)),hj⟩
  by_contra hi
  have hs : S.Nonempty := ⟨i,hh i hi⟩
  obtain ⟨hN,hQ⟩ := Link.radius_eq W
  by_cases he : W.Q.natDegree = radius W
  · let j := S.max' hs
    have hj' : Ok (j+1) := by
      by_contra hn
      exact Nat.not_succ_le_self j (le_max' S _ (hh _ hn))
    have h₁ := h (j+1)
    rw [axis_coeff] at h₁
    have h₂ := h₁.sub (Low.useFactor hj' hN)
    rw [add_sub_cancel_left] at h₂
    have h₃ := h₂.dropFactor W.q_ne
    rw [Nat.add_mul,one_mul,he,Nat.add_assoc] at h₃
    exact (mem_filter.mp (S.max'_mem hs)).2 h₃
  · have hv : W.N.natDegree = d₀+radius W := by
      unfold Link.radius at *
      omega
    have hn : W.N ≠ 0 := by
      intro hn
      rw [hn,Polynomial.natDegree_zero] at hv
      unfold d₀ at hv
      omega
    obtain ⟨j,hj,hj'⟩ := S.exists_min_image id hs
    have h₁ := h j
    have h₂ : Low (W.N*M.coeff j) (j*d₀) n := by
      cases j with
      | zero => rw [axis_const] at h₁; exact h₁
      | succ j =>
        have hj₀ : Ok j := by
          by_contra hne
          exact Nat.not_succ_le_self j (hj' j (hh j hne))
        have hj₁ : Low (M.coeff j) ((j+1)*d₀+radius W) n := by
          rw [Nat.add_mul,one_mul,Nat.add_assoc]
          exact hj₀
        rw [axis_coeff] at h₁
        have h₃ := h₁.sub (hj₁.useFactor hQ)
        rw [add_sub_cancel_right] at h₃
        exact h₃
    have h₃ := h₂.dropFactor hn
    rw [hv] at h₃
    exact (mem_filter.mp hj).2 h₃
theorem quotient (hM : M.natDegree ≤ j+1) (hn : M ≠ 0) (hs : Small M n)
    (h : project W (j+1) M = 0) : ∃ J, M = axis W*J ∧ J ≠ 0 ∧
      J.natDegree ≤ j ∧ Small J (n-(d₀+radius W)) ∧ d₀+radius W ≤ n := by
  obtain ⟨J,hJ⟩ := axis_dvd W hM h
  have hne := right_ne_zero_of_mul (hJ.symm.trans_ne hn)
  rw [hJ,Polynomial.natDegree_mul (axis_nonzero W) hne,axis_degree] at hM
  rw [hJ] at hs
  refine ⟨J,hJ,hne,by omega,fun i hi => ?_,?_⟩
  · exact Nat.le_sub_of_add_le (by rw [Nat.add_assoc]; exact divide_small W hs i hi)
  · have := divide_small W hs _ (Polynomial.leadingCoeff_ne_zero.mpr hne)
    omega
end Biform
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformVertical -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (knot)
variable {A D : Frame} {z : L}
def Vertical (A : Frame) (n : ℕ) (M : Band) := Polynomial.C (knot A^n) ∣ M
theorem vertical_iff : Vertical A n M ↔ ∀ i, knot A^n ∣ M.coeff i :=
  Polynomial.C_dvd_iff_dvd_coeff ..
theorem Vertical.eval (h : Vertical A n M) (f : Poly) : knot A^n ∣ M.eval f := by
  simpa only [Polynomial.coe_evalRingHom,Polynomial.eval_C] using
    (map_dvd (Polynomial.evalRingHom f) (show Polynomial.C _ ∣ M from h))
theorem Vertical.projected (h : Vertical A n M) (W : Root P (label y)) (j : ℕ) :
    knot A^n ∣ project W j M := project_vertical W h
theorem Vertical.weak (h : Vertical A n M) (hj : j ≤ n) : Vertical A j M :=
  (map_dvd Polynomial.C (pow_dvd_pow (knot A) hj)).trans h
theorem vertical_base (h : ∀ x : L, knot A ∣ M.eval (Polynomial.C x)) :
    Polynomial.C (knot A) ∣ M := by
  have hm : M.map (Polynomial.evalRingHom A.α) = 0 := by
    apply Polynomial.funext
    intro x
    have he := Polynomial.eval_map_apply (p := M) (Polynomial.evalRingHom A.α) (Polynomial.C x)
    simp only [Polynomial.coe_evalRingHom,Polynomial.eval_C] at he
    rw [he,Polynomial.eval_zero]
    exact Polynomial.dvd_iff_isRoot.mp (h x)
  refine (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr fun i => Polynomial.dvd_iff_isRoot.mpr ?_
  have hh := congrArg (fun p : Poly => p.coeff i) hm
  simpa only [Polynomial.IsRoot.def,Polynomial.coeff_map,Polynomial.coe_evalRingHom,Polynomial.coeff_zero] using hh
theorem vertical_of_eval (h : ∀ x : L, knot A^n ∣ M.eval (Polynomial.C x)) : Vertical A n M := by
  induction n generalizing M with
  | zero => simp [Vertical]
  | succ n ih =>
    have hh := vertical_base (A := A) (M := M) (fun x =>
      (dvd_pow_self (knot A) (Nat.succ_ne_zero n)).trans (h x))
    obtain ⟨N,hn⟩ := hh
    rw [hn,Vertical,pow_succ',map_mul]
    refine mul_dvd_mul (dvd_refl _) (ih ?_)
    intro x
    have he := h x
    rw [hn,pow_succ',Polynomial.eval_mul,Polynomial.eval_C] at he
    exact (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero A.α)).mp he
def localize (A : Frame) (z : L) (M : Band) :=
  (Polynomial.taylor (Polynomial.C (A.c z)) M).comp (Polynomial.C (knot A)*Polynomial.X)
def Thick (A : Frame) (z : L) (n : ℕ) (M : Band) := Vertical A n (localize A z M)
theorem thick (h : ∀ f, A.hit f z → knot A^n ∣ M.eval f) : Thick A z n M := by
  apply vertical_of_eval
  intro x
  rw [localize,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.taylor_eval]
  apply h
  simp [Frame.hit,knot]
theorem Thick.hit (h : Thick A z n M) (hf : A.hit u z) : knot A^n ∣ M.eval u := by
  have hs : knot A ∣ u-Polynomial.C (A.c z) := by
    rw [knot,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,
      Polynomial.eval_C,show u.eval A.α = A.c z from hf,sub_self]
  obtain ⟨v,hv⟩ := hs
  have he := Vertical.eval h v
  rwa [localize,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.taylor_eval,← hv,sub_add_cancel] at he
end Biform
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformThick -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (knot)
variable {A D : Frame} {z : L}
theorem strip {S : Type} [CommRing S] [IsDomain S] {a b t : S} (ht : Prime t)
    (ha : ¬t^(n+1) ∣ a) (h : t^(m+n) ∣ a*b) : t^m ∣ b := by
  induction n generalizing a with
  | zero =>
    rw [pow_one] at ha
    exact ht.pow_dvd_of_dvd_mul_left _ ha h
  | succ n ih =>
    by_cases he : t ∣ a
    · obtain ⟨c,rfl⟩ := he
      apply ih (a := c) (fun hd => ha (by rw [pow_succ']; exact mul_dvd_mul_left _ hd))
      rw [← Nat.add_assoc,pow_succ',mul_assoc] at h
      exact (mul_dvd_mul_iff_left ht.ne_zero).mp h
    · exact ht.pow_dvd_of_dvd_mul_left _ he ((pow_dvd_pow _ (Nat.le_add_right ..)).trans h)
theorem vertical_strip (ha : ¬Vertical A (n+1) M) (h : Vertical A (m+n) (M*N)) :
    Vertical A m N := by
  unfold Vertical at *
  rw [map_pow] at ha h ⊢
  exact strip (Polynomial.prime_C_iff.mpr (Polynomial.prime_X_sub_C _)) ha h
theorem axis_local (A : Frame) (z : L) (W : Root P (label y)) :
    localize A z (axis W) =
      Polynomial.C (W.adjust (Polynomial.C (A.c z))) +
      Polynomial.C (W.Q*knot A)*Polynomial.X := by
  rw [localize,axis,Root.adjust,map_add,Polynomial.taylor_mul,Polynomial.taylor_C,
    Polynomial.taylor_C,Polynomial.taylor_X,Polynomial.add_comp,Polynomial.C_comp,
    Polynomial.mul_comp,Polynomial.C_comp,Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp,
    map_add,map_mul,map_mul]
  ring
theorem Thick.drop {W : Root P (label y)} (h : Thick A (label y) (m+n) (axis W*N))
    (hn : (W.Good A ∧ n=1) ∨ (¬W.Good A ∧ n=0)) : Thick A (label y) m N := by
  have he : ¬Vertical A (n+1) (localize A (label y) (axis W)) := by
    rw [axis_local,vertical_iff]
    rintro hh
    rcases hn with ⟨hg,rfl⟩|⟨hg,rfl⟩
    · have h₁ := hh 1
      simp only [Polynomial.coeff_add,Polynomial.coeff_C,one_ne_zero,ite_false,
        Polynomial.coeff_mul_X,Polynomial.coeff_C_zero,zero_add] at h₁
      rw [pow_succ] at h₁
      have h₂ := (mul_dvd_mul_iff_right (Polynomial.X_sub_C_ne_zero A.α)).mp h₁
      rw [pow_one] at h₂
      exact W.good_ne A hg (Polynomial.dvd_iff_isRoot.mp h₂)
    · apply hg
      apply Polynomial.dvd_iff_isRoot.mp
      simpa [knot] using hh 0
  apply vertical_strip he
  unfold Thick localize at h
  rw [Polynomial.taylor_mul,Polynomial.mul_comp] at h
  exact h
theorem Thick.weak (h : Thick A z n M) (hj : j ≤ n) : Thick A z j M :=
  Vertical.weak h hj
theorem Thick.terms (h : Thick A z n M) (i : ℕ) (hk : k+i ≤ n) :
    knot A^k ∣ (Polynomial.taylor (Polynomial.C (A.c z)) M).coeff i := by
  have hh := vertical_iff.mp h i
  rw [localize,Polynomial.comp_C_mul_X_coeff] at hh
  have he := (pow_dvd_pow _ hk).trans hh
  rw [pow_add] at he
  exact (mul_dvd_mul_iff_right (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero A.α))).mp he
theorem vertical_translate (u : Poly) (h : Vertical A n (Polynomial.taylor u M)) :
    Vertical A n M := by
  apply vertical_of_eval
  intro x
  have hd := h.eval (Polynomial.C x-u)
  rwa [Polynomial.taylor_eval,sub_add_cancel] at hd
theorem Thick.vertical (h : Thick A z n M) (hM : M.natDegree ≤ j) (hk : k+j ≤ n) :
    Vertical A k M := by
  apply vertical_translate (Polynomial.C (A.c z))
  rw [vertical_iff]
  intro i
  by_cases hi : i ≤ j
  · exact h.terms i (by omega)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_taylor]; omega)]
  exact dvd_zero _
end Biform
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformLeading -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (knot)
variable {A D : Frame} {z : L}
theorem top_taylor (hM : M.natDegree ≤ j) (u : Poly) :
    (Polynomial.taylor u M).coeff j = M.coeff j := by
  rcases hM.eq_or_lt with rfl|h
  · exact Polynomial.coeff_taylor_natDegree ..
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt h,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_taylor]; exact h)]
def highest (u : Poly) (j : ℕ) (M : Band) :=
  Polynomial.C (M.coeff j)*(Polynomial.X-Polynomial.C u)^j
theorem Thick.highest_term (h : Thick A z n M) (hM : M.natDegree ≤ j) (hk : k+j ≤ n) :
    Vertical A (k+1) (M - highest (Polynomial.C (A.c z)) j M) := by
  apply vertical_translate (Polynomial.C (A.c z))
  rw [vertical_iff,highest,map_sub,Polynomial.taylor_mul,Polynomial.taylor_C,
    Polynomial.taylor_pow,map_sub,Polynomial.taylor_X,Polynomial.taylor_C,add_sub_cancel_right]
  intro i
  rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul_X_pow]
  split
  · subst i
    rw [top_taylor hM,sub_self]
    exact dvd_zero _
  · rename_i hi
    rw [sub_zero]
    by_cases hl : i < j
    · exact h.terms i (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_taylor]; omega)]
    exact dvd_zero _
theorem Thick.boost (h : Thick A z n M) (hM : M.natDegree ≤ j) (hk : k+j ≤ n)
    (u : Poly) (hd : u.eval A.α ≠ A.c z) (he : knot A^(k+1) ∣ M.eval u) :
    Vertical A (k+1) M := by
  let t := Polynomial.C (A.c z)
  have hh := h.highest_term hM hk
  have hv := hh.eval u
  rw [highest,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hv
  have hu := (dvd_sub_right he).mp hv
  have hc : IsCoprime (knot A) (u-t) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun hh => hd (by
      have he := Polynomial.dvd_iff_isRoot.mp hh
      rw [Polynomial.IsRoot.def,Polynomial.eval_sub,show t.eval A.α = A.c z from Polynomial.eval_C,
        sub_eq_zero] at he
      exact he)
  have hm := hc.pow.dvd_of_dvd_mul_right hu
  unfold Vertical at *
  exact (dvd_sub_left (dvd_mul_of_dvd_left (map_dvd Polynomial.C hm)
    ((Polynomial.X-Polynomial.C t)^j))).mp hh
theorem Vertical.sub {J : Band} (h : Vertical A k (M-J)) (hj : Vertical A k J) :
    Vertical A k M := (dvd_sub_left hj).mp h
theorem Vertical.divide {W : Root P (label y)} (h : Vertical A k (axis W*M)) :
    Vertical A k M := by
  have h₀ : ¬Vertical A (0+1) (axis W) := by
    rw [vertical_iff]
    intro hh
    apply Polynomial.not_isUnit_X_sub_C A.α
    apply W.primitive
    · simpa [axis,knot] using hh 1
    · simpa [axis,knot] using hh 0
  exact vertical_strip h₀ h
end Biform
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformStation -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
structure Station (D : Mate W) (R : Entry P A q) : Prop where
  main : xVar^q ∣ A.shift P
  line : Flank.line (A.move P) ≠ 0 → (Flank.line (A.move P)).eval (label y) ≠ 0
namespace Station
variable (S : Station D R)
include S
theorem action : xVar^R.tag.main ∣ A.shift P := by rw [R.main]; exact S.main
theorem secondary (hs : R.tag.simple) :
    R.D.c (label y) ≠ A.c (label y) ∧
      knot A^(R.tag.second+1) ∣ D.form.eval (Polynomial.C (R.D.c (label y))) := by
  have b := R.branch hs
  have h₄ : xVar^4 ∣ A.shift P := by
    have he : R.tag.main = 4 := by rcases hs with h|h <;> rw [h] <;> rfl
    have h := S.action
    rwa [he] at h
  have hd := D.shares₄ h₄
  have hk : knot R.D = knot A := by rw [knot,knot,R.same]
  have hh : D.Shares R.D 1 := by rwa [Mate.Shares,hk]
  refine ⟨?_,?_⟩
  · exact sub_ne_zero.mp (right_ne_zero_of_mul ((b.root (label y)).trans_ne (S.line b.active)))
  · rw [← hk]
    exact D.hit_order hh R.action Polynomial.eval_C
omit S in
theorem fourth (ht : xVar^4 ∣ A.shift P) :
    Thick A (label y) 5 D.form ∧ Vertical A 1 D.form := by
  have hh : Thick A (label y) 5 D.form :=
    thick (fun _ => D.hit_order (D.shares₄ ht) ht)
  exact ⟨hh,hh.vertical D.degree (by decide)⟩
theorem twin (hs : R.tag.simple) : Vertical A 2 D.form := by
  have h₄ : xVar^4 ∣ A.shift P := by
    have he : R.tag.main = 4 := by rcases hs with h|h <;> rw [h] <;> rfl
    have h := S.action
    rwa [he] at h
  obtain ⟨hd,hm⟩ := S.secondary hs
  refine (fourth (D := D) h₄).1.boost D.degree (by decide) _
    (by rwa [Polynomial.eval_C]) ?_
  refine (pow_dvd_pow _ ?_).trans hm
  rcases hs with h|h <;> rw [h] <;> decide
omit S in
theorem third (ht : xVar^3 ∣ A.shift P) (hg : ¬ W.Good A) :
    Thick A (label y) 4 D.form ∧ Vertical A 1 D.form := by
  have hs := D.shares₃ hg ht
  refine ⟨thick (fun _ => D.hit_order hs ht),?_⟩
  exact dvd_sub (dvd_mul_of_dvd_left (map_dvd Polynomial.C hs.1) _)
    (dvd_mul_of_dvd_left (map_dvd Polynomial.C hs.2) _)
omit S in
theorem fifth (ht : xVar^5 ∣ A.shift P) (hg : ¬ W.Good A) :
    Thick A (label y) 7 D.form ∧ Vertical A 3 D.form := by
  have hh : Thick A (label y) 7 D.form :=
    thick (fun _ => D.hit_order (D.shares₅ hg ht) ht)
  exact ⟨hh,hh.vertical D.degree (by decide)⟩
end Station
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformOrdinary -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
def pTest (D : Mate W) := W.R^3 * Biform.project W 4 D.form
def pWeight : Tag → ℕ
  | .n₃ => 3 | .mobile => 4 | .forced => 4 | .once => 5 | .twice => 5 | .five => 9 | _ => 0
theorem pTest_bound (D : Mate W) : (pTest D).natDegree ≤ 4*d₀+5*(ht P-4*d₀) := by
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_pow]
  have h₀ := Biform.project_bound W D.degree D.small
  have h₁ := Link.radius_le W
  omega
namespace Station
variable (S : Station D R)
include S
theorem p_four (hh : R.tag.main = 4) :
    knot A^(if R.tag.simple then 5 else 4) ∣ pTest D := by
  have ht := S.action
  rw [hh] at ht
  have h₀ : knot A^(1*3) ∣ W.R^3 := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (D.shares₄ ht).1 _
  split
  · rename_i hs
    rw [show 5=1*3+2 by decide,pow_add]
    exact mul_dvd_mul h₀ ((S.twin hs).projected W 4)
  · have hm := mul_dvd_mul h₀ ((fourth (D := D) ht).2.projected W 4)
    rw [← pow_add] at hm
    exact hm
theorem p_local : knot A^(pWeight R.tag) ∣ pTest D := by
  have ht := S.action
  by_cases hs : R.tag.main = 4
  · have hw : pWeight R.tag = if R.tag.simple then 5 else 4 := by
      revert hs
      generalize R.tag = v
      cases v <;> simp [Tag.simple,Tag.main,pWeight]
    rw [hw]
    exact S.p_four hs
  by_cases hs' : R.tag.main = 5
  · have hw : pWeight R.tag = 9 := by
      revert hs' hs
      generalize R.tag = v
      cases v <;> decide
    rw [hw]
    rw [hs'] at ht
    by_cases hg : W.Good A
    · have hd := D.shares₄ ((pow_dvd_pow _ (by decide : 4 ≤ 5)).trans ht)
      rw [show 9=1*3+6 by decide,pow_add,pow_mul]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd hd.1 _) (project_good W D.degree hg (by decide)
        (fun _ => D.hit_order hd ht))
    · rw [show 9=2*3+3 by decide,pow_add,pow_mul]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd (D.shares₅ hg ht).1 _)
        ((fifth (D := D) ht hg).2.projected W 4)
  by_cases h₃ : R.tag.main = 3
  · have hw : pWeight R.tag = 3 := by
      revert h₃ hs' hs
      generalize R.tag = v
      cases v <;> decide
    rw [hw]
    rw [h₃] at ht
    by_cases hg : W.Good A
    · exact dvd_mul_of_dvd_right (project_good W D.degree hg (by decide)
        (fun _ => D.hit_order (D.shares₀ A) ht)) _
    · have h := (D.shares₃ hg ht).1
      rw [pow_one] at h
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 3) _
  have hw : pWeight R.tag = 0 := by
    revert h₃ hs' hs
    generalize R.tag = v
    cases v <;> decide
  rw [hw,pow_zero]
  exact one_dvd _
end Station
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformPrice -/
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
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
def Ordinary : Prop :=
  (∑ i, pWeight (R.tags i)) + 6*B.natDegree ≤ 4*d₀+5*(ht C₀.P-4*d₀)
namespace Witness
variable {C₀} (U : Witness C₀) (D : Mate U.T) (R : Cards C₀.P (frame r B V F w) C₀.q)
theorem station (i : I) : Station D (R i) := ⟨C₀.exact_order.vanish i,U.regular i⟩
theorem ordinary (hn : Biform.project U.T 4 D.form ≠ 0) : Ordinary C₀ R := by
  have hp : pTest D ≠ 0 := mul_ne_zero (pow_ne_zero _ U.T.r_ne) hn
  have hh : Sheet.lift B^6 ∣ pTest D := by
    rw [show 6=2*3 by decide,pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd U.square _) _
  exact (debit hp hh (fun i => pWeight (R.tags i)) (fun i => (U.station D R i).p_local)
    C₀.grid.injective (lift_clean h.sites)).trans (pTest_bound D)
end Witness
theorem first_extension (hs : 1000000000 ≤ degreeOf 3 C₀.P) :
    Ordinary C₀ R ∨ ∃ (U : Witness C₀) (D : Mate U.T) (M : Band),
      D.form = Biform.axis U.T*M ∧ M ≠ 0 ∧ M.natDegree ≤ 3 ∧
      Biform.Small M (3*d₀+2*(ht C₀.P-4*d₀)-2*Link.radius U.T) := by
  obtain ⟨U⟩ := C₀.witness hs
  obtain ⟨D⟩ := U.mate
  by_cases he : Biform.project U.T 4 D.form = 0
  · obtain ⟨M,hm,hn,ha,hb,hc⟩ := Biform.quotient (j := 3) U.T D.degree D.form_ne D.small he
    exact Or.inr ⟨U,D,M,hm,hn,ha,hb.extend (by omega)⟩
  exact Or.inl (U.ordinary D R he)
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformResidue -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (radius knot)
variable (W : Root P (label y))
theorem highest_degree (u : Poly) (M : Band) (j : ℕ) : (highest u j M).natDegree ≤ j := by
  refine (Polynomial.natDegree_C_mul_le ..).trans ?_
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
theorem project_sub (W : Root P (label y)) (M N : Band) (n : ℕ) :
    project W n (M-N) = project W n M - project W n N := by
  have h (J : Band) (hJ : J.support ⊆ M.support ∪ N.support) :
      project W n J =
        ∑ i ∈ M.support ∪ N.support, J.coeff i*(-W.N)^i * W.Q^(n-i) := by
    refine Finset.sum_subset hJ fun i _ hi => ?_
    rw [Polynomial.notMem_support_iff.mp hi,zero_mul,zero_mul]
  have hr : (M-N).support ⊆ M.support ∪ N.support := by
    intro i hi
    rw [Finset.mem_union]
    by_contra! hn
    exact (Polynomial.mem_support_iff.mp hi) (by rw [Polynomial.coeff_sub,
      Polynomial.notMem_support_iff.mp hn.1,Polynomial.notMem_support_iff.mp hn.2,sub_zero])
  rw [h _ hr,h M subset_union_left,h N subset_union_right,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [Polynomial.coeff_sub,sub_mul,sub_mul]
theorem project_highest (u : Poly) (M : Band) (j : ℕ) :
    project W j (highest u j M) = M.coeff j * (-W.adjust u)^j := by
  have he : axis W ∣ (Polynomial.C W.Q * (Polynomial.X-Polynomial.C u))^j -
      (Polynomial.C (-W.adjust u) : Band)^j := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
    rw [Root.adjust,map_neg,map_add,map_mul]
    convert dvd_refl (axis W) using 1
    unfold axis
    ring
  have h := dvd_mul_of_dvd_left he (Polynomial.C (M.coeff j))
  have hh := dvd_sub h (axis_remainder W (highest_degree u M j))
  have hc : axis W ∣ Polynomial.C (project W j (highest u j M) -
      M.coeff j*(-W.adjust u)^j) := by
    convert hh using 1
    rw [highest,map_sub,map_mul,map_pow,mul_pow]
    ring
  by_contra hn
  have := Polynomial.natDegree_le_of_dvd hc (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hn))
  rw [axis_degree,Polynomial.natDegree_C] at this
  omega
variable {A : Frame}
theorem top_residue (h : Thick A (label y) n M) (hM : M.natDegree ≤ j) (hk : k+j ≤ n) :
    knot A^(k+1) ∣ project W j M - M.coeff j*(-W.adjust (Link.near A y))^j := by
  have hh := (h.highest_term hM hk).projected W j
  rw [project_sub,project_highest] at hh
  exact hh
theorem initial_residue (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^(k+1+1) ∣ A.shift P) :
    knot A^k ∣ W.I₀ - W.R*(2*W.adjust (Link.near A y)^3) := by
  have hh : A.hit (Link.near A y) (label y) := Polynomial.eval_C
  have hs : knot A^k ∣ sample (Link.near A y) (label y) (slope P) :=
    A.contact_at hh ((pow_dvd_pow _ (Nat.le_succ k)).trans (Root.slope_contact A ht))
  have hm := A.contact_at hh (Root.mixed_contact A hv ht)
  rw [W.identity hu hv (Link.near A y),add_sub_cancel_right]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm _) _)
end Biform
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformCubic -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
open Link (knot)
variable {M : Band} {n m j k : ℕ}
structure Cubic (D : Mate W) where
  M : Band
  eqn : D.form = Biform.axis W*M
  nz : M ≠ 0
  degree : M.natDegree ≤ 3
  small : Small M (3*d₀+2*(ht P-4*d₀)-2*Link.radius W)
theorem initial_bound (W : Root P (label y)) (hu : jdeg P = 4) :
    W.I₀.natDegree ≤ 3*d₀+(ht P-4*d₀)+2*Link.radius W := by
  have h₆ : (6 : Poly).natDegree ≤ 0 := by simp
  have h₂ : (2 : Poly).natDegree ≤ 0 := by simp
  have hN := (Link.radius_eq W).1
  have hQ := (radius_eq W).2
  have hR := radius_le W
  have hh := quartic_ht hu
  have hI : W.I₀.natDegree ≤ 3*d₀+(ht P-4*d₀)+2*Link.radius W := by
    unfold Root.I₀
    apply deg_more
    · exact deg_both
        ((deg_mul (deg_mul h₆ (deg_pow hQ 2)) (coeff_slope hh (label y))).trans (by omega))
        ((deg_mul (deg_mul (deg_mul h₆ hQ) hN) (coeff_mixed hh (label y))).trans (by omega))
    · exact (deg_mul (deg_mul h₂ (le_refl _)) (deg_pow hN 3)).trans (by omega)
  exact hI
namespace Cubic
variable (J : Cubic D)
def p := J.M.coeff 3
def middle := Biform.project W 3 J.M
def test := 2*W.R*J.middle + J.p*W.I₀
theorem top_degree : J.p.natDegree ≤ 2*(ht P-4*d₀)-2*Link.radius W := by
  by_cases hh : J.p = 0
  · rw [hh,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  unfold p at *
  have h := J.small 3 hh
  unfold d₀ at *
  omega
theorem mid_degree : J.middle.natDegree ≤ 3*d₀+2*(ht P-4*d₀)+Link.radius W := by
  have := Link.radius_le W
  exact (Biform.project_bound W J.degree J.small).trans (by omega)
theorem test_degree (hu : jdeg P = 4) :
    J.test.natDegree ≤ 3*d₀+3*(ht P-4*d₀) := by
  have h₂ : (2 : Poly).natDegree ≤ 0 := by simp
  have hR := Link.radius_le W
  exact Link.deg_more ((Link.deg_mul (Link.deg_mul h₂ (le_refl _)) J.mid_degree).trans (by omega))
    ((Link.deg_mul J.top_degree (initial_bound W hu)).trans (by omega))
theorem thick_of_good (ht : xVar^n ∣ A.shift P) (hs : D.Shares A k)
    (hg : W.Good A) (hl : j+1 ≤ n+k) : Thick A (label y) j J.M := by
  have hh := thick (M := D.form) (A := A) (z := label y) (fun _ => D.hit_order hs ht)
  rw [J.eqn] at hh
  exact (hh.weak hl).drop (Or.inl ⟨hg,rfl⟩)
theorem thick_of_bad (ht : xVar^n ∣ A.shift P) (hs : D.Shares A k)
    (hg : ¬ W.Good A) : Thick A (label y) (n+k) J.M := by
  have hh := thick (M := D.form) (A := A) (z := label y) (fun _ => D.hit_order hs ht)
  rw [J.eqn] at hh
  exact Thick.drop (n := 0) hh (Or.inr ⟨hg,rfl⟩)
end Cubic
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformCancellation -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
open Link (knot)
variable {M : Band} {n m j k : ℕ}
namespace Cubic
variable (J : Cubic D)
theorem top_div (h : Vertical A k J.M) : knot A^k ∣ J.p := vertical_iff.mp h 3
theorem middle_good (ht : xVar^n ∣ A.shift P) (hs : D.Shares A k)
    (hg : W.Good A) (hl : j+1 ≤ n+k) (hj : 1 ≤ j) : knot A^j ∣ J.middle :=
  Biform.project_good W J.degree hg hj (fun _ => (J.thick_of_good ht hs hg hl).hit)
theorem test_good (ht : xVar^(n+1) ∣ A.shift P) (hs : D.Shares A k)
    (hg : W.Good A) (hn : 1 ≤ n) (hj : j=0 ∨ j+3 ≤ n+k)
    (hm : m ≤ k+(n+k)) (hm' : m ≤ j+n) : knot A^m ∣ J.test := by
  have hx : knot A^(k+(n+k)) ∣ 2*W.R*J.middle := by
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right hs.1 _) (J.middle_good ht hs hg (by omega) (by omega))
  have hp : knot A^j ∣ J.p := by
    rcases hj with rfl|h
    · rw [pow_zero]; exact one_dvd _
    exact J.top_div ((J.thick_of_good (j := n+k) ht hs hg (by omega)).vertical J.degree h)
  refine dvd_add ((pow_dvd_pow _ hm).trans hx) ((pow_dvd_pow _ hm').trans ?_)
  rw [pow_add]
  exact mul_dvd_mul hp (W.contact A hg hn D.jet D.slope_cap ht)
theorem test_bad (ht : xVar^(n+1+1) ∣ A.shift P) (hs : D.Shares A k)
    (hg : ¬ W.Good A) (hj : j+3 ≤ n+1+1+k)
    (hm : m ≤ k+(j+1)) (hm' : m ≤ j+n) : knot A^m ∣ J.test := by
  have hh := J.thick_of_bad ht hs hg
  have hp := J.top_div (hh.vertical J.degree hj)
  have h₁ := Biform.top_residue W hh J.degree hj
  have h₂ := Biform.initial_residue W D.jet D.slope_cap ht
  let a := W.adjust (Link.near A y)
  have hx : J.test =
      2 * W.R * (J.middle-J.p*(-a)^3) + J.p * (W.I₀-W.R*(2*a^3)) := by
    unfold test
    ring
  rw [hx]
  refine dvd_add ((pow_dvd_pow _ hm).trans ?_) ((pow_dvd_pow _ hm').trans ?_)
  · rw [pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right hs.1 _) h₁
  · rw [pow_add]
    exact mul_dvd_mul hp h₂
theorem test_three (ht : xVar^3 ∣ A.shift P) : knot A^2 ∣ J.test := by
  by_cases hg : W.Good A
  · exact J.test_good (n := 2) (j := 0) ht (D.shares₀ A) hg (by decide)
      (Or.inl rfl) (by decide) (by decide)
  · exact J.test_bad (n := 1) (j := 1) ht (D.shares₃ hg ht) hg (by decide)
      (by decide) (by decide)
theorem test_four (ht : xVar^4 ∣ A.shift P) : knot A^4 ∣ J.test := by
  by_cases hg : W.Good A
  · exact J.test_good (n := 3) (j := 1) ht (D.shares₄ ht) hg (by decide)
      (Or.inr (by decide)) (by decide) (by decide)
  · exact J.test_bad (n := 2) (j := 2) ht (D.shares₄ ht) hg (by decide)
      (by decide) (by decide)
theorem test_five (ht : xVar^5 ∣ A.shift P) : knot A^6 ∣ J.test := by
  by_cases hg : W.Good A
  · exact J.test_good (n := 4) (j := 2) ht
      (D.shares₄ ((pow_dvd_pow _ (by decide : 4 ≤ 5)).trans ht)) hg (by decide)
      (Or.inr (by decide)) (by decide) (by decide)
  · exact J.test_bad (n := 3) (j := 4) ht (D.shares₅ hg ht) hg (by decide)
      (by decide) (by decide)
end Cubic
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformPressure -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
open Link (knot)
variable {M : Band} {n m j k : ℕ}
namespace Cubic
variable (J : Cubic D)
def charge (q : ℕ) :=
  (if 3 ≤ q then 2 else 0) + (if 4 ≤ q then 2 else 0) + (if 5 ≤ q then 2 else 0)
theorem charge_sum {ι : Type} [Fintype ι] (q : ι → ℕ) :
    ∑ i, charge (q i) = 2*(univ.filter fun i => 3 ≤ q i).card +
      2*(univ.filter fun i => 4 ≤ q i).card + 2*(univ.filter fun i => 5 ≤ q i).card := by
  simp only [charge,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm 2]
theorem test_order (ht : xVar^n ∣ A.shift P) : knot A^(charge n) ∣ J.test := by
  by_cases h₅ : 5 ≤ n
  · have hs : charge n = 6 := by unfold charge; split_ifs <;> omega
    rw [hs]
    exact J.test_five ((pow_dvd_pow _ h₅).trans ht)
  by_cases h₄ : 4 ≤ n
  · have hs : charge n = 4 := by unfold charge; split_ifs <;> omega
    rw [hs]
    exact J.test_four ((pow_dvd_pow _ h₄).trans ht)
  by_cases h₃ : 3 ≤ n
  · have hs : charge n = 2 := by unfold charge; split_ifs <;> omega
    rw [hs]
    exact J.test_three ((pow_dvd_pow _ h₃).trans ht)
  have hs : charge n = 0 := by unfold charge; split_ifs <;> omega
  rw [hs,pow_zero]
  exact one_dvd _
end Cubic
namespace Shared.Fixed
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E : ℕ} {h : Input r g t B V F a w} (C₀ : Fixed h E)
def Balanced : Prop :=
  2*cnt C₀.q 3 + 2*cnt C₀.q 4 + 2*cnt C₀.q 5 + 2*B.natDegree ≤
    3*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable {C₀} (U : Witness C₀) {D : Mate U.T} (J : Cubic D)
theorem balanced (hn : J.test ≠ 0) : Balanced C₀ := by
  have hh : Sheet.lift B^2 ∣ J.test := dvd_add
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right U.square _) _) (dvd_mul_of_dvd_right U.phase _)
  unfold Balanced cnt
  rw [← Cubic.charge_sum]
  exact (debit hn hh _ (fun i => J.test_order (C₀.exact_order.vanish i))
    C₀.grid.injective (lift_clean h.sites)).trans (J.test_degree C₀.jet)
end Witness
theorem second_extension (hs : 1000000000 ≤ degreeOf 3 C₀.P)
    (R : Cards C₀.P (frame r B V F w) C₀.q) :
    Ordinary C₀ R ∨ Balanced C₀ ∨
      ∃ (U : Witness C₀) (D : Mate U.T) (J : Cubic D), J.test = 0 := by
  rcases C₀.first_extension R hs with h₀|⟨U,D,M,hm,hn,ha,hb⟩
  · exact Or.inl h₀
  let J : Cubic D := ⟨M,hm,hn,ha,hb⟩
  by_cases he : J.test = 0
  · exact Or.inr (Or.inr ⟨U,D,J,he⟩)
  exact Or.inr (Or.inl (U.balanced J he))
end Shared.Fixed
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformAlternate -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
open Link (knot)
variable {M : Band} {n m j k : ℕ}
namespace Cubic
variable (J : Cubic D)
theorem primary (ht : xVar^n ∣ A.shift P) (hs : D.Shares A k)
    (hg : ¬ W.Good A) (hj : j+3 ≤ n+k) : Vertical A j J.M :=
  (J.thick_of_bad ht hs hg).vertical J.degree hj
theorem alternate (S : Station D R) (ht : R.tag = .twice) :
    ¬ W.Good R.D := by
  have hs : R.tag.simple := Or.inr ht
  have b := R.branch hs
  have hn := S.line b.active
  have h₄ := S.action
  rw [ht,show Tag.twice.main = 4 from rfl] at h₄
  have h₂ := R.action
  rw [ht,Tag.second] at h₂
  have he := b.pulse (n := 0) h₂ hn
  push_cast at he
  intro hg
  unfold Root.Good at hg
  rw [b.same] at hg
  have ho := Flank.overlap W D.jet D.slope_cap h₄ b.ready hg
  rw [Polynomial.eval_C] at ho
  have h₅ : (5:L) ≠ 0 := by
    change ((5:ℕ):L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  apply hn
  apply (mul_eq_zero.mp (show 5 * (Flank.line (A.move P)).eval (label y) = 0 from ?_)).resolve_left h₅
  linear_combination 3*he-ho
theorem twice (S : Station D R) (ht : R.tag = .twice) (hg : ¬ W.Good A) :
    Vertical A 3 J.M := by
  have h₄ := S.action
  rw [ht,show Tag.twice.main = 4 from rfl] at h₄
  obtain ⟨hd,hm⟩ := S.secondary (Or.inr ht)
  rw [ht,Tag.second,J.eqn,Polynomial.eval_mul,axis_eval] at hm
  have hc : IsCoprime (knot A) (W.adjust (Polynomial.C (R.D.c (label y)))) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun hh =>
      alternate S ht (by rw [Root.Good,R.same]; exact Polynomial.dvd_iff_isRoot.mp hh)
  exact (J.thick_of_bad h₄ (D.shares₄ h₄) hg).boost J.degree (by decide) _
    (by rwa [Polynomial.eval_C]) (hc.pow_left.dvd_of_dvd_mul_left hm)
def row : Tag → ℕ
  | .n₃ => 2 | .mobile => 3 | .forced => 3 | .once => 3 | .twice => 4 | .five => 6 | _ => 0
def probe := W.R * J.middle
theorem probe_degree : J.probe.natDegree ≤ 3*d₀+3*(ht P-4*d₀) := by
  have := Link.radius_le W
  exact (Link.deg_mul (le_refl _) J.mid_degree).trans (by omega)
theorem probe_three (ht : xVar^3 ∣ A.shift P) : knot A^2 ∣ J.probe := by
  by_cases hg : W.Good A
  · exact dvd_mul_of_dvd_right (J.middle_good ht (D.shares₀ A) hg (by decide) (by decide)) _
  · have hs := D.shares₃ hg ht
    have he := mul_dvd_mul hs.1 ((J.primary (j := 1) ht hs hg (by decide)).projected W 3)
    rw [← pow_add] at he
    exact he
theorem probe_four (ht : xVar^4 ∣ A.shift P) : knot A^3 ∣ J.probe := by
  have hs := D.shares₄ ht
  rw [show 3=1+2 by decide,pow_add]
  apply mul_dvd_mul hs.1
  by_cases hg : W.Good A
  · exact J.middle_good ht hs hg (by decide) (by decide)
  · exact (J.primary ht hs hg (by decide)).projected W 3
theorem probe_five (ht : xVar^5 ∣ A.shift P) : knot A^6 ∣ J.probe := by
  by_cases hg : W.Good A
  · have hs := D.shares₄ ((pow_dvd_pow _ (by decide : 4 ≤ 5)).trans ht)
    rw [show 6=1+5 by decide,pow_add]
    exact mul_dvd_mul hs.1 (J.middle_good ht hs hg (by decide) (by decide))
  · have hs := D.shares₅ hg ht
    rw [show 6=2+4 by decide,pow_add]
    exact mul_dvd_mul hs.1 ((J.primary (j := 4) ht hs hg (by decide)).projected W 3)
end Cubic
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformDivisor -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
namespace Biform
variable {M N : Band} {u v : Poly} {j k n m : ℕ}
open Link (knot)
variable {A D : Frame} {z : L}
theorem spread_dvd (Δ : Finset K) (hl : M.natDegree < Δ.card)
    (h : ∀ y ∈ Δ, u ∣ M.eval (Polynomial.C (label y))) :
    Polynomial.C u ∣ M := by
  induction Δ using Finset.induction_on generalizing M with
  | empty => simp at hl
  | @insert y Δ hy ih =>
    let c := Polynomial.C (label y)
    have hd : u ∣ M.eval c := h y (mem_insert_self ..)
    have hv := map_dvd (Polynomial.C : Poly →+* Band) hd
    by_cases hc : M = Polynomial.C (M.eval c)
    · exact hc.symm ▸ hv
    have hh : M - Polynomial.C (M.eval c) ≠ 0 := sub_ne_zero.mpr hc
    obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr
      (show (M-Polynomial.C (M.eval c)).IsRoot c by
        rw [Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_C,sub_self])
    have hn := right_ne_zero_of_mul (hQ.symm.trans_ne hh)
    have hdeg := (Polynomial.natDegree_sub_le M (Polynomial.C (M.eval c)))
    rw [hQ,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hn,
      Polynomial.natDegree_X_sub_C,Polynomial.natDegree_C] at hdeg
    rw [card_insert_of_notMem hy] at hl
    apply (dvd_sub_left hv).mp
    rw [hQ]
    apply dvd_mul_of_dvd_right
    apply ih (by omega)
    intro z hz
    have hu : IsUnit (Polynomial.C (label z)-c) := by
      rw [show c = Polynomial.C (label y) from rfl,← map_sub]
      exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (label.injective.ne
        (show z ≠ y by rintro rfl; contradiction)))).map Polynomial.C
    have he := congrArg (Polynomial.eval (Polynomial.C (label z))) hQ
    rw [Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C] at he
    apply hu.dvd_mul_left.mp
    rw [← he]
    exact dvd_sub (h _ (mem_insert_of_mem hz)) hd
theorem high_dvd (hv : Polynomial.C u ∣ M + Polynomial.X^n*N) (hm : M.natDegree < n) :
    Polynomial.C u ∣ N := by
  rw [Polynomial.C_dvd_iff_dvd_coeff] at hv ⊢
  intro i
  have hh := hv (i+n)
  rw [Polynomial.coeff_add,Polynomial.coeff_X_pow_mul,Polynomial.coeff_eq_zero_of_natDegree_lt
    (show M.natDegree < i+n by omega),zero_add] at hh
  exact hh
theorem split_inherits {Q : Panel} (hs : Split P Q)
    (hd : Polynomial.C u ∣ Projection.expand 0 (crown P)) : Polynomial.C u ∣ Projection.expand 0 (crown Q) := by
  obtain ⟨b,R,hr,hk⟩ := hs
  have hv := dvd_mul_of_dvd_right hd (Projection.expand 0 (Miss.zp b))
  rw [← map_mul,← gate_crown.pure,hr,gate_crown.simple,← Miss.zp_X,← map_pow,
    gate_crown.pure,map_add,map_mul,map_pow,Miss.zp_X,map_pow,
    show Projection.expand 0 zVar = Polynomial.X from eval₂Hom_X' ..] at hv
  exact high_dvd hv ((expand_degree ..).trans_lt ((gate_crown.degree _).trans_lt (by omega)))
end Biform
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformSquare -/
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
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
variable {C₀} (U : Witness C₀) {D : Mate U.T}
theorem Witness.splitMate : ∃ D : Mate U.T, Split C₀.P D.G := by
  have he := C₀.tip_relation U.split (label U.y)
  rw [← U.center,← C₀.sameQ,← U.same] at he
  have hd : U.T.Q ∣ sample 0 (label U.y) (crown U.J.Q) := by
    apply U.T.primitive.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_right ..
  obtain ⟨R,hr⟩ := hd
  have ht : R*U.T.Q = sample 0 (label U.y) (crown U.J.Q) := (mul_comm ..).trans hr.symm
  refine ⟨⟨U.J.Q,R,C₀.jet.le,C₀.slope_deg.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.contact,?_,
    raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩,U.split⟩
  · apply mul_left_cancel₀ U.T.q_ne
    rw [he,hr]
    ring
  · intro u
    have hh := C₀.slope_relation U.split (label U.y) u
    rw [sample_fixed (crown_fixed C₀.jet.le) u 0,sample_fixed (crown_fixed U.J.jet) u 0,
      ← U.T.lead,← ht] at hh
    apply mul_left_cancel₀ U.T.q_ne
    linear_combination hh
theorem Witness.den : Sheet.lift B ∣ U.T.Q := by
  rw [U.same,C₀.sameQ]
  exact C₀.denominator
theorem Witness.scaled (hs : Split C₀.P D.G) : Sheet.lift B^2 ∣ D.R := by
  have hh : Polynomial.C (Sheet.lift B^2*U.T.Q) ∣ Projection.expand 0 (crown C₀.P) := by
    apply Biform.spread_dvd C₀.Ω
    · have h₁ := C₀.square_cost
      have h₂ := C₀.seed
      have h₃ := C₀.size
      have h₄ := C₀.lower
      exact (expand_degree ..).trans_lt ((gate_crown.degree _).trans_lt (by omega))
    intro y hy
    obtain ⟨T,hT,_,hd⟩ := C₀.paid hy
    rw [expand_eval,← T.lead,hT,U.same]
    exact mul_dvd_mul hd (dvd_refl _)
  have ht := map_dvd (Polynomial.evalRingHom (Polynomial.C (label U.y))) (Biform.split_inherits hs hh)
  rw [Polynomial.coe_evalRingHom,Polynomial.eval_C,expand_eval,← D.lead] at ht
  exact (mul_dvd_mul_iff_right U.T.q_ne).mp ht
theorem Witness.form_scaled (hs : Split C₀.P D.G) : Polynomial.C (Sheet.lift B^2) ∣ D.form :=
  dvd_sub (dvd_mul_of_dvd_left (map_dvd Polynomial.C U.square) _)
    (dvd_mul_of_dvd_left (map_dvd Polynomial.C (U.scaled hs)) _)
theorem Witness.divide {M : Band}
    (hd : Polynomial.C (Sheet.lift B^2) ∣ Biform.axis U.T * M) :
    Polynomial.C (Sheet.lift B^2) ∣ M := by
  have hh : IsRelPrime (Polynomial.C (Sheet.lift B) : Band) (Biform.axis U.T) :=
    (Biform.coprime_axis U.T).symm.of_dvd_left (map_dvd Polynomial.C U.den)
  rw [map_pow] at hd ⊢
  exact hh.pow_left.dvd_of_dvd_mul_left hd
theorem Witness.cubic_scaled (hs : Split C₀.P D.G) (J : Cubic D) :
    Polynomial.C (Sheet.lift B^2) ∣ J.M := U.divide (J.eqn ▸ U.form_scaled hs)
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformFirst -/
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
namespace Axis
open Shared Projection
variable {P : Panel} {y : K} {W : Root P (label y)}
open Biform Deck Link Alternate
variable {A : Frame} {q : ℕ} {R : Entry P A q} {D : Mate W}
open Link (knot)
variable {M : Band} {n m j k : ℕ}
namespace Cubic
variable (J : Cubic D)
theorem probe_twice (S : Station D R) (ht : R.tag = .twice) : knot A^4 ∣ J.probe := by
  have h₄ := S.action
  rw [ht,show Tag.twice.main = 4 from rfl] at h₄
  by_cases hg : W.Good A
  · exact dvd_mul_of_dvd_right (J.middle_good h₄ (D.shares₄ h₄) hg (by decide) (by decide)) _
  have he := mul_dvd_mul (D.shares₄ h₄).1 ((J.twice S ht hg).projected W 3)
  rw [← pow_add] at he
  exact he
theorem probe_local (S : Station D R) : knot A^(row R.tag) ∣ J.probe := by
  have h := S.action
  cases he : R.tag <;> rw [he] at h
  · simp [row]
  · simp [row]
  · simp [row]
  · exact J.probe_three h
  · exact J.probe_four h
  · exact J.probe_four h
  · exact J.probe_twice S he
  · exact J.probe_four h
  · exact J.probe_five h
theorem thin (hi : W.I₀ ≠ 0) (ht : J.test = 0) (hm : J.middle = 0) :
    J.M.natDegree ≤ 2 := by
  rw [test,hm,mul_zero,zero_add] at ht
  have hp := (mul_eq_zero.mp ht).resolve_right hi
  have := J.degree
  by_contra hn
  unfold p at hp
  rw [← show J.M.natDegree = 3 by omega] at hp
  exact (Polynomial.leadingCoeff_ne_zero.mpr J.nz) hp
theorem lift_middle (h : J.M.natDegree ≤ 2) :
    J.middle = Biform.project W 2 J.M * W.Q := by
  rw [middle,Biform.project,Biform.project,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hs := (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans h
  rw [mul_assoc (_*_),← pow_succ,show 2-i+1 = 3-i by omega]
end Cubic
structure LinearPart (D : Mate W) where
  J : Cubic D
  N : Band
  eqn : J.M = Biform.axis W * N
  nz : N ≠ 0
  degree : N.natDegree ≤ 1
  small : Small N (2*d₀+2*(ht P-4*d₀)-3*Link.radius W)
  room : 3*Link.radius W ≤ 2*d₀+2*(ht P-4*d₀)
theorem Cubic.linear (J : Cubic D) (hi : W.I₀ ≠ 0) (ht : J.test = 0)
    (hm : J.middle = 0) : Nonempty (LinearPart D) := by
  have h := J.thin hi ht hm
  rw [J.lift_middle h] at hm
  obtain ⟨N,hn,h₀,h₁,h₂,h₃⟩ := Biform.quotient (j := 1) W h J.nz J.small
    ((mul_eq_zero.mp hm).resolve_right W.q_ne)
  exact ⟨⟨J,N,hn,h₀,h₁,h₂.extend (by omega),by unfold d₀ at *; omega⟩⟩
end Axis
end Pressure
end Quartz71
end
end
end Twice
