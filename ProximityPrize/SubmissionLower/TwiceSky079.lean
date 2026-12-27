-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky078
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzBiformPhase -/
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
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
variable {J}
theorem radius_change (h : J.Size a b) (hf : J.f ≠ 0) (he : J.f.natDegree = a) :
    radius J.W ≤ radius J.Y₀ := by
  have hQ := (radius_eq J.Y₀).2
  have hN := (radius_eq J.Y₀).1
  rw [J.same] at hQ
  have hs : J.W.N.natDegree ≤ d₀ + radius J.Y₀ := by
    by_cases hn : J.W.N = 0
    · rw [hn,Polynomial.natDegree_zero]
      exact Nat.zero_le _
    have hx := J.gluing
    rw [mul_sub,sub_eq_iff_eq_add] at hx
    have hh := deg_more ((deg_mul hQ h.bias).trans
      (show _ ≤ b + (a+(d₀+radius J.Y₀)) by omega)) (deg_mul h.base.le (deg_mul h.down hN))
    rw [← hx,Polynomial.natDegree_mul J.bn (mul_ne_zero hf hn),Polynomial.natDegree_mul hf hn,
      h.base,he] at hh
    omega
  exact max_le hQ (Nat.sub_le_iff_le_add.mpr (by omega))
end Link
namespace Fixed
open Projection Deck
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E : ℕ} {h : Input r g t B V F a w} (C₀ : Fixed h E)
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
def CubicBound : Prop :=
  (∑ i, Cubic.row (R.tags i)) + 4*B.natDegree ≤ 3*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable {C₀} (U : Witness C₀) {D : Mate U.T} (J : Cubic D)
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
theorem row (hs : Split C₀.P D.G) (hn : J.middle ≠ 0) : CubicBound C₀ R := by
  have hp : J.probe ≠ 0 := mul_ne_zero U.T.r_ne hn
  have hh : Sheet.lift B^4 ∣ J.probe := by
    rw [show Sheet.lift B^4 = Sheet.lift B^2 * Sheet.lift B^2 from pow_add _ 2 2]
    exact mul_dvd_mul U.square (Biform.project_vertical U.T (U.cubic_scaled hs J))
  exact (debit hp hh (fun i => Cubic.row (R.tags i)) (fun i => J.probe_local (U.station D R i))
    C₀.grid.injective (lift_clean h.sites)).trans J.probe_degree
theorem radius : Link.radius C₀.U ≤ Link.radius U.T := by
  have hz := C₀.sub C₀.chosen
  have hy := (C₀.pairs U.y U.hy).1
  have hw := C₀.match_all C₀.z hz U.y hy
  have hf : Sheet.lift (F U.y) ≠ 0 := by
    intro he
    have hh := lift_clean (h.safe U.y hy) 0
    rw [he,Polynomial.eval_zero] at hh
    exact hh rfl
  have he : (Sheet.lift (F U.y)).natDegree = a := by rw [lift_degree,h.height _ hy]
  exact Link.radius_change (Link.join_size h U.same hw hz hy) hf he
theorem good (i : I) (hg : U.T.Good (frame r B V F w i)) : C₀.U.Good (frame r B V F w i) := by
  have hz := C₀.sub C₀.chosen
  have hy := (C₀.pairs U.y U.hy).1
  have hw := C₀.match_all C₀.z hz U.y hy
  have hl : IsCoprime (Link.knot (frame r B V F w i)) (Sheet.lift (F U.y)) :=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      (fun hd => lift_clean (h.safe U.y hy) i (Polynomial.dvd_iff_isRoot.mp hd))
  exact of_not_not (fun hu => Link.back (Link.at_join h U.same hw i)
    (Link.base_at h U.same hw i) hl hu hg)
end Witness
theorem force_ne : Link.force C₀.U ≠ 0 := by
  have hq := C₀.force
  rw [Link.force_eq C₀.U C₀.jet.le C₀.slope_deg.le] at hq
  exact right_ne_zero_of_mul hq
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformSecond -/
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
namespace LinearPart
variable (L₀ : LinearPart D)
def probe := Biform.project W 1 L₀.N
theorem probe_degree : L₀.probe.natDegree ≤ 2*d₀+2*(ht P-4*d₀)-2*Link.radius W := by
  have := L₀.room
  exact (Biform.project_bound W L₀.degree L₀.small).trans (by omega)
theorem good_part (ht : xVar^n ∣ A.shift P) (hg : W.Good A) (hs : D.Shares A k)
    (hj : j+2 ≤ n+k) : Thick A (label y) j L₀.N := by
  have he := L₀.J.thick_of_good (j := j+1) ht hs hg hj
  rw [L₀.eqn] at he
  exact he.drop (Or.inl ⟨hg,rfl⟩)
theorem bad_part (ht : xVar^n ∣ A.shift P) (hg : ¬ W.Good A) (hs : D.Shares A k) :
    Thick A (label y) (n+k) L₀.N := by
  have he := L₀.J.thick_of_bad ht hs hg
  rw [L₀.eqn] at he
  exact Thick.drop (n := 0) he (Or.inr ⟨hg,rfl⟩)
variable {f : Poly}
theorem paid_good (ht : xVar^n ∣ A.shift P) (hg : W.Good A) (hs : D.Shares A k)
    (hf : knot A^n ∣ f) (hj : j+2 ≤ n+k) (hj' : 1 ≤ j) (hm : m ≤ j*2+n) :
    knot A^m ∣ L₀.probe^2*f := by
  have hd : knot A^j ∣ L₀.probe := Biform.project_good W L₀.degree hg hj'
    (fun _ => (L₀.good_part ht hg hs hj).hit)
  refine (pow_dvd_pow _ hm).trans ?_
  rw [pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hd _) hf
theorem paid_bad (ht : xVar^n ∣ A.shift P) (hg : ¬ W.Good A) (hs : D.Shares A k)
    (hj : j+1 ≤ n+k) (hm : m ≤ j*2) (f : Poly) :
    knot A^m ∣ L₀.probe^2*f := by
  have hd : knot A^j ∣ L₀.probe := ((L₀.bad_part ht hg hs).vertical L₀.degree hj).projected W 1
  refine (pow_dvd_pow _ hm).trans ?_
  rw [pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
def cost (n : ℕ) :=
  (if 3 ≤ n then 5 else 0)+(if 4 ≤ n then 3 else 0)+(if 5 ≤ n then 4 else 0)
theorem cost_sum {ι : Type} [Fintype ι] (q : ι → ℕ) :
    ∑ i, cost (q i) = 5*(univ.filter fun i => 3 ≤ q i).card +
      3*(univ.filter fun i => 4 ≤ q i).card + 4*(univ.filter fun i => 5 ≤ q i).card := by
  simp only [cost,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm 5,mul_comm 3,mul_comm 4]
theorem local_pay (ht : xVar^n ∣ A.shift P) (hf : W.Good A → knot A^n ∣ f) :
    knot A^(cost n) ∣ L₀.probe^2*f := by
  have hs (j : ℕ) (hj : j ≤ n) := (pow_dvd_pow _ hj).trans ht
  have hp (j : ℕ) (hj : j ≤ n) (hg : W.Good A) := (pow_dvd_pow _ hj).trans (hf hg)
  by_cases h₅ : 5 ≤ n
  · rw [show cost n = 12 by unfold cost; split_ifs <;> omega]
    by_cases hg : W.Good A
    · exact L₀.paid_good (hs 5 h₅) hg (D.shares₄ (hs 4 (by omega))) (hp 5 h₅ hg)
        (j := 4) (by decide) (by decide) (by decide)
    · exact L₀.paid_bad (hs 5 h₅) hg (D.shares₅ hg (hs 5 h₅)) (j := 6)
        (by decide) (by decide) _
  by_cases h₄ : 4 ≤ n
  · rw [show cost n = 8 by unfold cost; split_ifs <;> omega]
    by_cases hg : W.Good A
    · exact L₀.paid_good (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (hp 4 h₄ hg)
        (j := 3) (by decide) (by decide) (by decide)
    · exact L₀.paid_bad (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (j := 4)
        (by decide) (by decide) _
  by_cases h₃ : 3 ≤ n
  · rw [show cost n = 5 by unfold cost; split_ifs; omega]
    by_cases hg : W.Good A
    · exact L₀.paid_good (hs 3 h₃) hg (D.shares₀ A) (hp 3 h₃ hg)
        (j := 1) (by decide) (by decide) (by decide)
    · exact L₀.paid_bad (hs 3 h₃) hg (D.shares₃ hg (hs 3 h₃)) (j := 3)
        (by decide) (by decide) _
  rw [show cost n = 0 by unfold cost; split_ifs; omega,pow_zero]
  exact one_dvd _
end LinearPart
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformThird -/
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
structure ScalarPart (D : Mate W) where
  H : LinearPart D
  p : Poly
  eqn : H.N = Biform.axis W * Polynomial.C p
  nz : p ≠ 0
  degree : p.natDegree + 4*Link.radius W ≤ d₀ + 2*(ht P-4*d₀)
theorem LinearPart.scalar (L₀ : LinearPart D) (h : L₀.probe = 0) : Nonempty (ScalarPart D) := by
  obtain ⟨M,he,hn,hd,hs,hk⟩ := Biform.quotient (j := 0) W L₀.degree L₀.nz L₀.small h
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
  rw [hc] at he hn
  refine ⟨⟨L₀,_,he,Polynomial.C_ne_zero.mp hn,?_⟩⟩
  have hh := hs 0 (Polynomial.C_ne_zero.mp hn)
  rw [zero_mul,add_zero] at hh
  exact (show ∀ d x u p : ℕ, 3*u ≤ 2*d+2*x → d+u ≤ 2*d+2*x-3*u →
    p ≤ 2*d+2*x-3*u-(d+u) → p+4*u ≤ d+2*x by intros; omega) d₀ _ _ _ L₀.room hk hh
namespace ScalarPart
variable (L₀ : ScalarPart D)
variable {f : Poly}
theorem paid_good (ht : xVar^n ∣ A.shift P) (hg : W.Good A) (hs : D.Shares A k)
    (hf : knot A^n ∣ f) (hj : j+3 ≤ n+k) (hm : m ≤ j+n) :
    knot A^m ∣ L₀.p*f := by
  have he := L₀.H.good_part (j := j+1) ht hg hs hj
  rw [L₀.eqn] at he
  have hx := he.drop (Or.inl ⟨hg,rfl⟩)
  have hd := hx.hit (u := Link.near A y) Polynomial.eval_C
  rw [Polynomial.eval_C] at hd
  refine (pow_dvd_pow _ hm).trans ?_
  rw [pow_add]
  exact mul_dvd_mul hd hf
theorem paid_bad (ht : xVar^n ∣ A.shift P) (hg : ¬ W.Good A) (hs : D.Shares A k)
    (hm : m ≤ n+k) (f : Poly) : knot A^m ∣ L₀.p*f := by
  have he := L₀.H.bad_part ht hg hs
  rw [L₀.eqn] at he
  have hx := Thick.drop (n := 0) he (Or.inr ⟨hg,rfl⟩)
  have hd := hx.hit (u := Link.near A y) Polynomial.eval_C
  rw [Polynomial.eval_C] at hd
  exact dvd_mul_of_dvd_left ((pow_dvd_pow _ hm).trans hd) _
def cost (n : ℕ) :=
  (if 3 ≤ n then 3 else 0)+(if 4 ≤ n then 2 else 0)+(if 5 ≤ n then 2 else 0)
theorem cost_sum {ι : Type} [Fintype ι] (q : ι → ℕ) :
    ∑ i, cost (q i) = 3*(univ.filter fun i => 3 ≤ q i).card +
      2*(univ.filter fun i => 4 ≤ q i).card + 2*(univ.filter fun i => 5 ≤ q i).card := by
  simp only [cost,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm 3,mul_comm 2]
theorem local_pay (ht : xVar^n ∣ A.shift P) (hf : W.Good A → knot A^n ∣ f) :
    knot A^(cost n) ∣ L₀.p*f := by
  have hs (j : ℕ) (hj : j ≤ n) := (pow_dvd_pow _ hj).trans ht
  have hp (j : ℕ) (hj : j ≤ n) (hg : W.Good A) := (pow_dvd_pow _ hj).trans (hf hg)
  by_cases h₅ : 5 ≤ n
  · rw [show cost n = 7 by unfold cost; split_ifs <;> omega]
    by_cases hg : W.Good A
    · exact L₀.paid_good (hs 5 h₅) hg (D.shares₄ (hs 4 (by omega))) (hp 5 h₅ hg)
        (j := 3) (by decide) (by decide)
    · exact L₀.paid_bad (hs 5 h₅) hg (D.shares₅ hg (hs 5 h₅)) (by decide) _
  by_cases h₄ : 4 ≤ n
  · rw [show cost n = 5 by unfold cost; split_ifs <;> omega]
    by_cases hg : W.Good A
    · exact L₀.paid_good (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (hp 4 h₄ hg)
        (j := 2) (by decide) (by decide)
    · exact L₀.paid_bad (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (by decide) _
  by_cases h₃ : 3 ≤ n
  · rw [show cost n = 3 by unfold cost; split_ifs; omega]
    by_cases hg : W.Good A
    · exact L₀.paid_good (hs 3 h₃) hg (D.shares₀ A) (hp 3 h₃ hg)
        (j := 0) (by decide) (by decide)
    · exact L₀.paid_bad (hs 3 h₃) hg (D.shares₃ hg (hs 3 h₃)) (by decide) _
  rw [show cost n = 0 by unfold cost; split_ifs; omega,pow_zero]
  exact one_dvd _
end ScalarPart
end Axis
end Pressure
end Quartz71
end
end

/- QuartzBiformLimits -/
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
def SecondBound : Prop :=
  5*cnt C₀.q 3+3*cnt C₀.q 4+4*cnt C₀.q 5+4*B.natDegree ≤
    8*d₀+5*(ht C₀.P-4*d₀)
def ThirdBound : Prop :=
  3*cnt C₀.q 3+2*cnt C₀.q 4+2*cnt C₀.q 5+2*B.natDegree ≤
    5*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable {C₀} (U : Witness C₀) {D : Mate U.T}
theorem scaled_linear (L₀ : LinearPart D) (hs : Split C₀.P D.G) :
    Polynomial.C (Sheet.lift B^2) ∣ L₀.N := U.divide (L₀.eqn ▸ U.cubic_scaled hs L₀.J)
theorem scaled_scalar (L₀ : ScalarPart D) (hs : Split C₀.P D.G) :
    Sheet.lift B^2 ∣ L₀.p := by
  have hx := U.divide (L₀.eqn ▸ U.scaled_linear L₀.H hs)
  simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hx 0
theorem second (L₀ : LinearPart D) (hs : Split C₀.P D.G) (hp : L₀.probe ≠ 0) :
    SecondBound C₀ := by
  have hf := C₀.force_ne
  have hn := mul_ne_zero (pow_ne_zero 2 hp) hf
  have hd : Sheet.lift B^2 ∣ L₀.probe := Biform.project_vertical U.T (U.scaled_linear L₀ hs)
  have hh : Sheet.lift B^4 ∣ L₀.probe^2*Link.force C₀.U := by
    rw [show Sheet.lift B^4 = (Sheet.lift B^2)^2 from pow_mul _ 2 2]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
  unfold SecondBound cnt
  rw [← LinearPart.cost_sum]
  refine (debit hn hh _ ?_ C₀.grid.injective (lift_clean h.sites)).trans ?_
  · exact fun i => L₀.local_pay (C₀.exact_order.vanish i) fun hg =>
      Link.force_good C₀.U C₀.jet.le C₀.slope_deg.le (U.good i hg) (C₀.exact_order.vanish i)
  · have := L₀.room
    have := U.radius
    exact (Link.deg_mul (Link.deg_pow L₀.probe_degree 2)
      (Link.force_degree C₀.U C₀.jet C₀.slope_deg.le)).trans (by omega)
theorem third (L₀ : ScalarPart D) (hs : Split C₀.P D.G) : ThirdBound C₀ := by
  have hn := mul_ne_zero L₀.nz C₀.force_ne
  have hh := dvd_mul_of_dvd_left (U.scaled_scalar L₀ hs) (Link.force C₀.U)
  unfold ThirdBound cnt
  rw [← ScalarPart.cost_sum]
  refine (debit hn hh _ ?_ C₀.grid.injective (lift_clean h.sites)).trans ?_
  · exact fun i => L₀.local_pay (C₀.exact_order.vanish i) fun hg =>
      Link.force_good C₀.U C₀.jet.le C₀.slope_deg.le (U.good i hg) (C₀.exact_order.vanish i)
  · have := L₀.degree
    have := U.radius
    exact (Link.deg_mul (le_refl _)
      (Link.force_degree C₀.U C₀.jet C₀.slope_deg.le)).trans (by omega)
end Witness
theorem limits (hs : 1000000000 ≤ degreeOf 3 C₀.P) :
    Ordinary C₀ R ∨ Balanced C₀ ∨ CubicBound C₀ R ∨ SecondBound C₀ ∨ ThirdBound C₀ := by
  obtain ⟨U⟩ := C₀.witness hs
  obtain ⟨D,hd⟩ := U.splitMate
  by_cases h₀ : Biform.project U.T 4 D.form = 0
  · obtain ⟨M,hm,hn,ha,hb,hc⟩ := Biform.quotient (j := 3) U.T D.degree D.form_ne D.small h₀
    let J : Cubic D := ⟨M,hm,hn,ha,hb.extend (by omega)⟩
    right
    by_cases ht : J.test = 0
    · right
      by_cases hh : J.middle = 0
      · right
        obtain ⟨L₀⟩ := J.linear U.inert ht hh
        by_cases he : L₀.probe = 0
        · obtain ⟨L₁⟩ := L₀.scalar he
          exact Or.inr (U.third L₁ hd)
        exact Or.inl (U.second L₀ hd he)
      exact Or.inl (U.row J R hd hh)
    exact Or.inl (U.balanced J ht)
  exact Or.inl (U.ordinary D R h₀)
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzScalarDense -/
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
def richSet (J : Companion C₀.P) :=
  (C₀.Ω ∩ C₀.Φ) \ (C₀.Exc J ∪ univ.biUnion C₀.Reject)
private theorem blocks {ι : Type} [Fintype ι] (D : ι → Finset K) (j : ι) {y : K}
    (hy : y ∈ D j) (S : Finset K) (hd : y ∉ S ∪ univ.biUnion D) : False :=
  hd (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hy⟩))
theorem rich (J : Companion C₀.P) : 2*E < (C₀.richSet J).card := by
  have hi : (C₀.Exc J ∪ univ.biUnion C₀.Reject).card + 2*E < (C₀.Ω ∩ C₀.Φ).card := by
    have hu : C₀.Ω ∪ C₀.Φ ⊆ C₀.Δ := union_subset (filter_subset ..) (filter_subset ..)
    have := card_le_card hu
    have := card_union_add_card_inter C₀.Ω C₀.Φ
    have := C₀.many_squares
    have := C₀.many_phases
    have := C₀.reduction
    have := C₀.lower
    have := C₀.size
    have := h.cap
    have := (card_union_le ..).trans (Nat.add_le_add (C₀.exc_budget J) C₀.reject_budget)
    omega
  unfold richSet
  have hr := Finset.le_card_sdiff (C₀.Exc J ∪ univ.biUnion C₀.Reject) (C₀.Ω ∩ C₀.Φ)
  omega
theorem realize {J : Companion C₀.P} (hJ : Split C₀.P J.Q) (hv : y ∈ C₀.richSet J) :
    ∃ U : Witness C₀, U.y = y ∧ U.J = J := by
  obtain ⟨hy,hr⟩ := mem_sdiff.mp hv
  obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
  obtain ⟨T,hT,hN,hd⟩ := C₀.paid hy₁
  obtain ⟨hy,hp⟩ := mem_filter.mp hy₂
  have hn := C₀.phase_ne hy
  rw [C₀.phase_eq T hT hN] at hp hn
  refine ⟨⟨J,hJ,y,hy,?_,T,hT,hN,hd,hp,hn,?_⟩,rfl,rfl⟩
  · exact fun hf => hr (mem_union_left _ (mem_filter.mpr ⟨C₀.subset hy,hf⟩))
  · intro i hi h₀
    have hh : y ∈ C₀.Reject i := mem_filter.mpr ⟨C₀.subset hy,hi,h₀⟩
    exact blocks C₀.Reject i hh (C₀.Exc J) hr
variable {C₀} (U : Witness C₀)
theorem Witness.exactMate : ∃ D : Mate U.T, D.G = U.J.Q := by
  have he := C₀.tip_relation U.split (label U.y)
  rw [← U.center,← C₀.sameQ,← U.same] at he
  have hd : U.T.Q ∣ sample 0 (label U.y) (crown U.J.Q) := by
    apply U.T.primitive.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_right ..
  obtain ⟨R,hr⟩ := hd
  have ht : R*U.T.Q = sample 0 (label U.y) (crown U.J.Q) := (mul_comm ..).trans hr.symm
  refine ⟨⟨U.J.Q,R,C₀.jet.le,C₀.slope_deg.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.contact,?_,
    raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩,rfl⟩
  · apply mul_left_cancel₀ U.T.q_ne
    rw [he,hr]
    ring
  · intro u
    have hh := C₀.slope_relation U.split (label U.y) u
    rw [sample_fixed (crown_fixed C₀.jet.le) u 0,sample_fixed (crown_fixed U.J.jet) u 0,
      ← U.T.lead,← ht] at hh
    apply mul_left_cancel₀ U.T.q_ne
    linear_combination hh
theorem Witness.regime (R : Cards C₀.P (frame r B V F w) C₀.q)
    (ho : ¬ Ordinary C₀ R) (hb : ¬ Balanced C₀) (hc : ¬ CubicBound C₀ R) (hk : ¬ SecondBound C₀) :
    ∃ (D : Mate U.T), D.G = U.J.Q ∧ Nonempty (ScalarPart D) := by
  obtain ⟨D,hd⟩ := U.exactMate
  have hs : Split C₀.P D.G := hd.symm ▸ U.split
  have he : Biform.project U.T 4 D.form = 0 := Classical.byContradiction (fun h => ho (U.ordinary D R h))
  obtain ⟨M,hm,hn,ha,hb',hc'⟩ := Biform.quotient (j := 3) U.T D.degree D.form_ne D.small he
  let J : Cubic D := ⟨M,hm,hn,ha,hb'.extend (by omega)⟩
  have ht : J.test = 0 := Classical.byContradiction (fun h => hb (U.balanced J h))
  have hj : J.middle = 0 := Classical.byContradiction (fun h => hc (U.row J R hs h))
  obtain ⟨L₀⟩ := J.linear U.inert ht hj
  have hf : L₀.probe = 0 := Classical.byContradiction (fun h => hk (U.second L₀ hs h))
  exact ⟨D,hd,L₀.scalar hf⟩
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzScalarDet -/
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
namespace ScalarPart
variable (L₀ : ScalarPart D)
include L₀ in
theorem determinant (ht : xVar^4 ∣ A.shift P) (hh : Flank.Ready (A.move P))
    (hl : (Flank.line (A.move P)).eval (label y) ≠ 0) (u f : Poly) :
    knot A^5 ∣ sample u (label y) (tip P)*sample f (label y) D.G -
      sample u (label y) (tip D.G)*sample f (label y) P := by
  have hg : ¬ W.Good A := by
    intro he
    have ho := Flank.overlap W D.jet D.slope_cap ht hh (u := Polynomial.C (A.c (label y))) he
    rw [Polynomial.eval_C,sub_self,mul_zero,add_zero] at ho
    exact hl ho
  have h₅ : knot A^5 ∣ L₀.p := by
    simpa only [mul_one] using L₀.paid_bad ht hg (D.shares₄ ht) (by decide : 5 ≤ 4+1) 1
  have h₆ : knot A^5 ∣ D.form.eval f := by
    rw [L₀.H.J.eqn,L₀.H.eqn,L₀.eqn,Polynomial.eval_mul,Polynomial.eval_mul,
      Polynomial.eval_mul,Polynomial.eval_C]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₅ _) _) _
  rw [D.form_eval] at h₆
  rw [W.line D.jet D.slope_cap,tip_affine D.width D.bound,← D.low,← D.lead]
  convert dvd_mul_of_dvd_left h₆ (W.adjust u) using 1
  unfold Root.adjust
  ring
theorem tip_formula (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (u : Poly) (z : L) :
    sample u z (tip P) = sample (u+1) z (slope P) + sample (u-1) z (slope P) -
      2*sample u z (slope P) := by
  have ht := Root.cubic ((slope_deg P).trans (by omega)) (slope_low hv)
  apply mul_left_cancel₀ Root.six_ne
  rw [tip_affine hu hv]
  unfold crown tip mixed
  unfold slope at *
  linear_combination -ht (u+1) z - ht (u-1) z + 2*(ht u z)
theorem tip_simple (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (h : Flank.Ready (A.move P)) (z : L) (hl : (Flank.line (A.move P)).eval z ≠ 0) :
    ¬knot A^2 ∣ sample (Polynomial.C (A.c z)) z (tip P) := by
  have hh : (sample (Polynomial.C (A.c z)) z (tip P)).derivative.eval A.α =
      2*(Flank.line (A.move P)).eval z := by
    rw [tip_formula hu hv,two_mul,Polynomial.derivative_sub,Polynomial.derivative_add,
      Polynomial.derivative_add,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_add,
      Flank.slope_derivative h,Flank.slope_derivative h,Flank.slope_derivative h,
      Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_C]
    ring
  rintro ⟨g,hg⟩
  have hx : 2*(Flank.line (A.move P)).eval z = 0 := by
    rw [← hh,hg,pow_two]
    simp [Polynomial.derivative_mul,knot]
  exact mul_ne_zero Rigid.double_nz hl hx
end ScalarPart
end Axis
end Pressure
end Quartz71
end
end

/- QuartzScalarSpread -/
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
open Link (knot)
structure Exceptional : Prop where
  first : ¬ Ordinary C₀ R
  second : ¬ Balanced C₀
  third : ¬ CubicBound C₀ R
  fourth : ¬ SecondBound C₀
theorem spread_tip {J : Companion C₀.P} (hJ : Split C₀.P J.Q) (he : Exceptional C₀ R)
    (i : I) (ht : xVar^4 ∣ (frame r B V F w i).shift C₀.P)
    (hl : Flank.line ((frame r B V F w i).move C₀.P) ≠ 0) (u f : Poly) (z : L) :
    knot (frame r B V F w i)^5 ∣ sample u z (tip C₀.P)*sample f z J.Q -
      sample u z (tip J.Q)*sample f z C₀.P := by
  let A₀ := frame r B V F w i
  let H := expand u (tip C₀.P)*expand f J.Q - expand u (tip J.Q)*expand f C₀.P
  have hs : degreeOf 3 C₀.P ≤ E := (Nat.le_add_right ..).trans C₀.seed
  have hs' := J.seed.le.trans hs
  have hd : H.natDegree ≤ 2*E := by
    rw [two_mul]
    exact (Polynomial.natDegree_sub_le ..).trans (max_le
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        ((expand_degree ..).trans ((gate_tip.degree _).trans hs)) ((expand_degree ..).trans hs')))
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        ((expand_degree ..).trans ((gate_tip.degree _).trans hs')) ((expand_degree ..).trans hs))))
  have hh : Polynomial.C (knot A₀^5) ∣ H := by
    apply Biform.spread_dvd (C₀.richSet J) (hd.trans_lt (C₀.rich J))
    intro y hy
    obtain ⟨U,rfl,rfl⟩ := C₀.realize hJ hy
    obtain ⟨D,hD,⟨L₀⟩⟩ := U.regime R he.first he.second he.third he.fourth
    have hv := L₀.determinant ht (Flank.ready C₀.irr C₀.jet.le C₀.slope_deg ht) (U.regular i hl) u f
    rw [hD] at hv
    simp only [H,Polynomial.eval_sub,Polynomial.eval_mul,expand_eval]
    exact hv
  have hv := map_dvd (Polynomial.evalRingHom (Polynomial.C z)) hh
  simp only [H,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_sub,
    Polynomial.eval_mul,expand_eval] at hv
  exact hv
theorem sweep {J : Companion C₀.P} (hJ : Split C₀.P J.Q) (he : Exceptional C₀ R)
    (i : I) (ht : xVar^4 ∣ (frame r B V F w i).shift C₀.P)
    {z : L} {f : Poly} (hp : sample f z C₀.P = 0)
    (hl : (Flank.line ((frame r B V F w i).move C₀.P)).eval z ≠ 0) :
    knot (frame r B V F w i)^4 ∣ sample f z J.Q := by
  have hh := Flank.ready C₀.irr C₀.jet.le C₀.slope_deg ht
  have hs := ScalarPart.tip_simple C₀.jet.le C₀.slope_deg.le hh z hl
  refine Biform.strip (n := 1) (Polynomial.prime_X_sub_C _) hs ?_
  have hx := C₀.spread_tip R hJ he i ht (fun h => hl (by rw [h,Polynomial.eval_zero]))
    (Polynomial.C ((frame r B V F w i).c z)) f z
  rw [hp,mul_zero,sub_zero] at hx
  exact hx
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzSlopeRead -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
abbrev Poly := Polynomial L
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
def tap (P : Panel) (c : L) : Poly :=
  ∑ d ∈ P.support, Polynomial.monomial (d 3)
    (if d 2 = 1 then P.coeff d * (c^d 0 * (0:L)^d 1) else 0)
theorem tap_degree (P : Panel) (c : L) : (tap P c).natDegree ≤ degreeOf 3 P :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hd =>
    (Polynomial.natDegree_monomial_le _).trans (le_degreeOf_of_mem_support _ hd)
theorem tap_value (P : Panel) (c z : L) :
    (tap P c).eval z = (insert (Polynomial.C c) 0 z P).coeff 1 := by
  conv_rhs => rw [P.as_sum,map_sum,Polynomial.finsetSum_coeff]
  rw [tap,Polynomial.eval_finsetSum]
  refine sum_congr rfl fun d hd => ?_
  rw [insert_monomial,Polynomial.eval_monomial]
  have he (t : L) : (Polynomial.C t * (Polynomial.X : Poly)^d 2).coeff 1 =
      if d 2 = 1 then t else 0 := by
    rw [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,Finsupp.single_apply]
  rw [show Polynomial.C (P.coeff d) * (Polynomial.C c^d 0 * (0:Poly)^d 1 *
      Polynomial.X^d 2 * Polynomial.C z^d 3) =
      Polynomial.C (P.coeff d * (c^d 0 * 0^d 1) * z^d 3) * Polynomial.X^d 2 by
        rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_zero Polynomial.C,map_pow]; ring,he]
  split <;> simp
def grad (P : Panel) := tap P 1 - tap P 0
def bias (P : Panel) := tap P 0
theorem grad_degree (P : Panel) : (grad P).natDegree ≤ degreeOf 3 P :=
  (Polynomial.natDegree_sub_le ..).trans (max_le (tap_degree ..) (tap_degree ..))
theorem bias_degree (P : Panel) : (bias P).natDegree ≤ degreeOf 3 P := tap_degree ..
theorem move_to (e : D.α = A.α) (u v : Poly) (z : L) (P : Panel) :
    insert u v z (D.move P) =
    insert (u + Polynomial.C (D.c z - A.c z)) v z (A.move P) := by
  have h : (insert u v z).comp D.move.toRingHom =
      (insert (u + Polynomial.C (D.c z - A.c z)) v z).comp A.move.toRingHom := by
    apply ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        Frame.move_C,insert_C]
    · intro i
      fin_cases i
      · change insert u v z (D.move uVar) = insert (u + Polynomial.C (D.c z - A.c z)) v z (A.move uVar)
        rw [Frame.move_u,Frame.move_u,map_add,map_add,insert_U,insert_U,
          Frame.insert_center,Frame.insert_center,map_sub]
        ring
      · change insert u v z (D.move vVar) = insert (u + Polynomial.C (D.c z - A.c z)) v z (A.move vVar)
        rw [Frame.move_v,Frame.move_v,insert_V,insert_V]
      · change insert u v z (D.move xVar) = insert (u + Polynomial.C (D.c z - A.c z)) v z (A.move xVar)
        rw [Frame.move_x,Frame.move_x,map_add,map_add,insert_X,insert_X,insert_C,insert_C,e]
      · change insert u v z (D.move zVar) = insert (u + Polynomial.C (D.c z - A.c z)) v z (A.move zVar)
        rw [Frame.move_z,Frame.move_z,insert_Z,insert_Z]
  exact DFunLike.congr_fun h P
theorem shifted (D : Frame) (u v : Poly) (z : L) (P : Panel) :
    insert u v z (D.shift P) =
      insert (Polynomial.X*u) (u+Polynomial.X*v) z (D.move P) := by
  rw [D.shift_scale]
  have h : (insert u v z).comp scale.toRingHom = insert (Polynomial.X*u) (u+Polynomial.X*v) z := by
    apply ringHom_ext
    · intro c
      simp [insert_C]
    · intro i
      fin_cases i <;> simp [insert,uVar,xVar,vVar,zVar]
  exact DFunLike.congr_fun h _
end Slope
end Pressure
end Quartz71
end
end

/- QuartzSlopeAffine -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
theorem lower_at (e : (top P).eval z * c = (line P).eval z) (u : Poly) :
    (lower P z (Polynomial.X*u + Polynomial.C c)).coeff 1 =
      c^2 * (line P).eval z * u.eval 0 := by
  have h : lower P z (Polynomial.X*u + Polynomial.C c) =
      Polynomial.X * ((Polynomial.X*u + Polynomial.C c)^3 *
        Polynomial.C ((top P).eval z) * u) := by
    rw [lower,← e,map_mul]
    ring
  rw [h,Polynomial.coeff_X_mul,Polynomial.coeff_zero_eq_eval_zero,← e]
  simp only [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_C]
  ring
theorem first (j : Branch P A D) (u v : Poly) (z : L) :
    (insert u v z (D.shift P)).coeff 1 =
      (D.c z-A.c z)^2*(2*(line (A.move P)).eval z +
        (turn (A.move P)).eval z*(D.c z-A.c z))*u.eval 0 +
      (small (A.move P) z (Polynomial.C (D.c z-A.c z))).eval 0 := by
  rw [shifted,move_to j.same,first_coefficient j.ready,lower_at (j.root z)]
  simp only [small,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_X,zero_mul,zero_add,add_zero]
  ring
theorem linear (j : Branch P A D) (u v : Poly) (z : L) :
    (insert u v z (D.shift P)).coeff 1 =
      (grad (D.shift P)).eval z * u.eval 0 + (bias (D.shift P)).eval z := by
  rw [grad,bias,Polynomial.eval_sub,tap_value,tap_value,first j,first j,first j,
    Polynomial.eval_C,Polynomial.eval_C]
  ring
theorem determine (j : Branch P A D) (hs : sample f z P = 0) (hd : D.hit f z) :
    (grad (D.shift P)).eval z * (delta D f z).derivative.eval 0 +
      (bias (D.shift P)).eval z = 0 := by
  have hx : Polynomial.X ∣ delta D f z := Polynomial.X_dvd_iff.mpr (by
    rw [Polynomial.coeff_zero_eq_eval_zero,delta_zero,sub_eq_zero]; exact hd)
  obtain ⟨u,hu⟩ := hx
  have ht := Germ.moved D f z P
  rw [hs,map_zero,sample,hu,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
    ← shifted] at ht
  have he := linear j u u.derivative z
  rw [ht,Polynomial.coeff_zero] at he
  rw [hu,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero]
  exact he.symm
end Slope
end Pressure
end Quartz71
end
end

/- QuartzSlopePick -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
theorem read_zero (P : Panel) (p : Fin 4 → L) :
    eval p (zeroX P) = (insert (Polynomial.C (p 0)) (Polynomial.C (p 1)) (p 3) P).eval 0 := by
  let right := (Polynomial.evalRingHom 0).comp (insert (Polynomial.C (p 0))
    (Polynomial.C (p 1)) (p 3))
  have he : (eval p).comp zeroX.toRingHom = right := by
    apply ringHom_ext
    · intro a
      simp [right,insert_C,zeroX]
    · intro i
      fin_cases i <;> simp [right,insert,zeroX,uVar,vVar,xVar,zVar]
  exact DFunLike.congr_fun he P
theorem visible (j : Branch P A D) (hn : ¬xVar^2 ∣ D.shift P) :
    grad (D.shift P) ≠ 0 ∨ bias (D.shift P) ≠ 0 := by
  by_contra! he
  obtain ⟨Q,hQ⟩ := j.lower
  rw [pow_one] at hQ
  have hz : zeroX Q = 0 := by
    apply MvPolynomial.funext
    intro p
    rw [read_zero,map_zero]
    have h := linear j (Polynomial.C (p 0)) (Polynomial.C (p 1)) (p 3)
    rw [he.1,he.2,Polynomial.eval_zero,zero_mul,add_zero,hQ,map_mul,insert_X,
      Polynomial.coeff_X_mul,Polynomial.coeff_zero_eq_eval_zero] at h
    exact h
  have hx := remainder Q
  rw [hz,sub_zero] at hx
  exact hn (by rw [hQ,pow_two]; exact mul_dvd_mul_left _ hx)
def key (P : Panel) : Poly := if grad P = 0 then bias P else grad P
theorem key_ne (j : Branch P A D) (hn : ¬xVar^2 ∣ D.shift P) :
    key (D.shift P) ≠ 0 := by
  unfold key
  split
  · exact (visible j hn).resolve_left (not_not.mpr ‹_›)
  · assumption
theorem key_degree (P : Panel) : (key P).natDegree ≤ degreeOf 3 P := by
  unfold key
  split
  · exact bias_degree _
  · exact grad_degree _
theorem key_live (j : Branch P A D) (hs : sample f z P = 0) (hd : D.hit f z)
    (hk : (key (D.shift P)).eval z ≠ 0) : (grad (D.shift P)).eval z ≠ 0 := by
  intro he
  have h := determine j hs hd
  rw [he,zero_mul,zero_add] at h
  unfold key at hk
  split at hk <;> contradiction
end Slope
end Pressure
end Quartz71
end
end

/- QuartzSlopeChart -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
def ordinate (t : Poly) : Panel := -zp t*xVar + xVar^2*vVar + xVar^3*uVar
def tangent (t : Poly) : Panel := -zp t + MvPolynomial.C 2*xVar*vVar
def term (s t : Poly) (w : ℕ) (d : Exp) :=
  zp s^(w-d 1) * ordinate t^d 0 * tangent t^d 1 * (zp s*xVar)^d 2 * zVar^d 3
def chart (s t : Poly) (w : ℕ) : Panel →ₗ[L] Panel :=
  (MvPolynomial.basisMonomials (Fin 4) L).constr L (term s t w)
theorem mono (s t : Poly) (w : ℕ) (d : Exp) (c : L) :
    chart s t w (monomial d c) = MvPolynomial.C c * term s t w d := by
  have hh : chart s t w (monomial d 1) = term s t w d := by
    simpa only [chart,coe_basisMonomials] using
      (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L (term s t w) d
  have he : monomial d c = c • (monomial d 1 : Panel) := by
    rw [smul_monomial,smul_eq_mul,mul_one]
  rw [he,map_smul,hh,smul_eq_C_mul]
def dial (a : L) : Poly := Polynomial.C (a⁻¹) * Polynomial.X
def read (u v : Poly) (z a : L) : Panel →+* Poly :=
  eval₂Hom Polynomial.C ![u,v,dial a,Polynomial.C z]
theorem read_C (u v : Poly) (z a c : L) :
    read u v z a (MvPolynomial.C c) = Polynomial.C c := eval₂Hom_C ..
theorem read_X (u v : Poly) (z a : L) : read u v z a xVar = dial a := eval₂Hom_X' ..
theorem read_Z (u v : Poly) (z a : L) : read u v z a zVar = Polynomial.C z := eval₂Hom_X' ..
theorem read_U (u v : Poly) (z a : L) : read u v z a uVar = u := eval₂Hom_X' ..
theorem read_V (u v : Poly) (z a : L) : read u v z a vVar = v := eval₂Hom_X' ..
theorem read_zp (u v : Poly) (z a : L) (p : Poly) :
    read u v z a (zp p) = Polynomial.C (p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,Polynomial.eval_add,map_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_C,zp_X,
      map_mul,map_pow,read_C,read_Z,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow]
theorem read_power (h : xVar^n ∣ P) (u v : Poly) (z a : L) :
    Polynomial.X^n ∣ read u v z a P := by
  have hh := map_dvd (read u v z a) h
  rw [map_pow,read_X,dial,mul_pow] at hh
  exact (dvd_mul_left ..).trans hh
end Slope
end Pressure
end Quartz71
end
end

/- QuartzSlopeWarp -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
def liftU (u v : Poly) (a b : L) : Poly :=
  -Polynomial.C b * dial a + dial a^2*v + dial a^3*u
def liftV (v : Poly) (a b : L) : Poly := -Polynomial.C b + 2*dial a*v
theorem dial_inv (ha : a ≠ 0) :
    Polynomial.C a*dial a = Polynomial.X := by
  rw [dial,← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
theorem read_chart (hw : degreeOf 1 P ≤ w) (ha : s.eval z ≠ 0) {g : Poly}
    (hv : liftV v (s.eval z) (t.eval z) = Polynomial.C (s.eval z) * g) (u : Poly) :
    read u v z (s.eval z) (chart s t w P) =
      Polynomial.C (s.eval z)^w * insert (liftU u v (s.eval z) (t.eval z)) g z P := by
  have hU : read u v z (s.eval z) (ordinate t) = liftU u v (s.eval z) (t.eval z) := by
    simp only [ordinate,liftU,map_add,map_mul,map_pow,map_neg,read_zp,read_X,read_V,read_U]
  have hV : read u v z (s.eval z) (tangent t) = Polynomial.C (s.eval z)*g := by
    rw [← hv,tangent,liftV,map_add,map_mul,map_mul,map_neg,read_zp,read_C,map_ofNat,
      read_X,read_V]
  rw [P.as_sum,map_sum,map_sum,map_sum,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have h := degreeOf_le_iff.mp hw d hd
  rw [mono,term,map_mul,read_C,map_mul,map_mul,map_mul,map_mul,map_pow,read_zp,map_pow,hU,
    map_pow,hV,map_pow,map_mul,read_zp,read_X,dial_inv ha,map_pow,read_Z,insert_monomial,mul_pow]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel h,pow_add]
  ring
theorem split (hf : f.eval 0 = 0) :
    ∃ p : Poly, f = Polynomial.X * (Polynomial.C (f.derivative.eval 0) + Polynomial.X*p) := by
  obtain ⟨g,hg⟩ := Polynomial.X_dvd_iff.mpr
    (show f.coeff 0 = 0 by rwa [Polynomial.coeff_zero_eq_eval_zero])
  have h : f.derivative.eval 0 = g.eval 0 := by
    rw [hg,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero]
  obtain ⟨p,hp⟩ := Polynomial.X_dvd_iff.mpr
    (show (g-Polynomial.C (f.derivative.eval 0)).coeff 0 = 0 by
      rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_sub,Polynomial.eval_C,h,sub_self])
  refine ⟨p,?_⟩
  rw [← hp,add_sub_cancel, hg]
end Slope
end Pressure
end Quartz71
end
end

/- QuartzSlopeTangent -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
theorem lift (ha : a ≠ 0) (hf : f.eval 0 = 0) (he : a*f.derivative.eval 0+b = 0) :
    ∃ u v, liftU u v a b = f ∧ liftV v a b = Polynomial.C a * f.derivative := by
  obtain ⟨p,hp⟩ := split hf
  obtain ⟨q,hq⟩ : (2:Poly) ∣ p.derivative := by
    refine ⟨Polynomial.C (2:L)⁻¹ * p.derivative,?_⟩
    rw [← mul_assoc,← show Polynomial.C (2:L) = (2:Poly) from map_ofNat _ _,
      ← map_mul,mul_inv_cancel₀ Rigid.double_nz,map_one,one_mul]
  let s := Polynomial.C a
  have hx : s*dial a = Polynomial.X := dial_inv ha
  have hb : -Polynomial.C b = s * Polynomial.C (f.derivative.eval 0) := by
    rw [← map_neg,show -b = _ from (eq_neg_of_add_eq_zero_left he).symm,map_mul]
  refine ⟨-s^3*q,s^2*(p+Polynomial.X*q),?_,?_⟩
  · conv_rhs => rw [hp]
    rw [liftU,hb,← hx]
    ring
  · have hd : f.derivative = Polynomial.C (f.derivative.eval 0) +
        2*Polynomial.X*p + Polynomial.X^2*(2*q) := by
      conv_lhs => rw [hp]
      rw [Polynomial.derivative_mul,Polynomial.derivative_X,map_add,Polynomial.derivative_C,
        Polynomial.derivative_mul,Polynomial.derivative_X,hq]
      ring
    conv_rhs => rw [hd]
    rw [liftV,hb,← hx]
    change _ = s * _
    ring
theorem transfer (hw : degreeOf 1 Q ≤ w)
    (ha : s.eval z ≠ 0) (hf : f.eval 0 = 0)
    (he : s.eval z * f.derivative.eval 0 + t.eval z = 0)
    (hp : sample f z P = 0) (hv : degreeOf 1 P ≤ 1) (R : Panel)
    (ht : xVar^n ∣ chart s t w Q - chart s t 1 P * R) :
    Polynomial.X^n ∣ sample f z Q := by
  obtain ⟨u,v,hu,hv'⟩ := lift ha hf he
  have hh := read_power ht u v z (s.eval z)
  unfold sample at hp
  rw [map_sub,map_mul,read_chart hw ha hv',read_chart hv ha hv',hu,
    hp,mul_zero,zero_mul,sub_zero] at hh
  exact (((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).pow w).dvd_mul_left.mp hh
theorem contact (j : Branch P A D) (hw : degreeOf 1 Q ≤ w)
    (hv : degreeOf 1 P ≤ 1) (hs : sample f z P = 0) (hd : D.hit f z)
    (hk : (key (D.shift P)).eval z ≠ 0)
    (R : Panel) (ht : xVar^n ∣
      chart (grad (D.shift P)) (bias (D.shift P)) w (D.move Q) -
      chart (grad (D.shift P)) (bias (D.shift P)) 1 (D.move P)*R) :
    (Polynomial.X - Polynomial.C D.α)^n ∣ sample f z Q := by
  apply Sheet.remove_taylor
  rw [← moved]
  refine transfer ((D.move_slope _).trans hw) (key_live j hs hd hk) ?_
    (determine j hs hd) ?_ ((D.move_slope _).trans hv) R ht
  · rw [delta_zero,sub_eq_zero]; exact hd
  · rw [moved,hs,map_zero]
end Slope
end Pressure
end Quartz71
end
end

/- QuartzSlopeDifference -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
theorem insert_congr {d : Poly} (hu : d ∣ u-v) (f : Poly)
    (Q : Panel) (z : L) :
    d ∣ insert u f z Q - insert v f z Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [insert_C,insert_C,sub_self]; exact dvd_zero _
  | add P Q hP hQ =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P i hP =>
    rw [map_mul,map_mul]
    apply sub_product hP
    fin_cases i
    · change d ∣ insert u f z uVar - insert v f z uVar
      rw [insert_U,insert_U]
      exact hu
    · change d ∣ insert u f z vVar - insert v f z vVar
      rw [insert_V,insert_V,sub_self]
      exact dvd_zero _
    · change d ∣ insert u f z xVar - insert v f z xVar
      rw [insert_X,insert_X,sub_self]
      exact dvd_zero _
    · change d ∣ insert u f z zVar - insert v f z zVar
      rw [insert_Z,insert_Z,sub_self]
      exact dvd_zero _
theorem residue (h : Ready P) (hu : Polynomial.X^3 ∣ u-v)
    (hf : Polynomial.X^4 ∣ insert u f z P - insert v f z P) :
    Polynomial.X^4 ∣ (u-v)*difference P z u v := by
  obtain ⟨Q,hQ⟩ := h.form
  have hc : Polynomial.X^4 ∣ Polynomial.X^2*(insert u f z Q - insert v f z Q) := by
    rw [show (Polynomial.X:Poly)^4 = Polynomial.X^2*Polynomial.X^2 from pow_add _ 2 2]
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans (insert_congr hu f Q z))
  have hx : Polynomial.X^4 ∣ Polynomial.X *
      (small P z u + ramp P z u*f - (small P z v + ramp P z v*f)) := by
    rw [pow_succ',add_sub_add_comm,← sub_mul]
    exact mul_dvd_mul_left _ (dvd_add (small_congr hu _ _) (dvd_mul_of_dvd_left (ramp_congr hu _ _) _))
  rw [hQ,hQ,add_sub_add_comm,add_sub_add_comm,← mul_sub,← mul_sub,lower_diff] at hf
  exact (dvd_add_left hx).mp ((dvd_add_left hc).mp hf)
theorem distinguished (h : Ready P) (hl : (line P).eval z ≠ 0)
    (ht : (top P).eval z*c = (line P).eval z) (hu : u.eval 0 = c) (hv : v.eval 0 = c)
    (hd : u-v = Polynomial.X^3) (f : Poly) :
    ¬ Polynomial.X^4 ∣ insert u f z P - insert v f z P := by
  intro hh
  have hr := residue h (show Polynomial.X^3 ∣ u-v by rw [hd]) hh
  rw [hd,pow_succ (Polynomial.X:Poly) 3] at hr
  have hg := (mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)).mp hr
  rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero] at hg
  simp only [difference,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_pow,Polynomial.eval_C,hu,hv,ht,sub_self,mul_zero,add_zero] at hg
  exact mul_ne_zero (pow_ne_zero 3 (right_ne_zero_of_mul (ht.trans_ne hl)))
    (left_ne_zero_of_mul (ht.trans_ne hl)) hg
end Slope
end Pressure
end Quartz71
end
end

/- QuartzSlopeSharp -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
theorem test_order (j : Branch P A D) (hv : degreeOf 1 P ≤ 1)
    (ha : s.eval z ≠ 0) (hl : (line (A.move P)).eval z ≠ 0)
    (t : Poly) : ¬ xVar^4 ∣ chart s t 1 (D.move P) := by
  intro hd
  let a := s.eval z
  let b := t.eval z
  let shift := D.c z - A.c z
  let g : Poly := -Polynomial.C (b/a)
  let rep (u : Poly) := liftU u 0 a b + Polynomial.C shift
  have he : liftV 0 (s.eval z) (t.eval z) = Polynomial.C (s.eval z)*g := by
    unfold liftV g
    rw [mul_zero,add_zero,mul_neg,← map_mul,mul_div_cancel₀ _ ha]
  have hh (u : Poly) : Polynomial.X^4 ∣ insert (rep u) g z (A.move P) := by
    have hx := read_power hd u 0 z (s.eval z)
    rw [read_chart ((D.move_slope P).trans hv) ha he,move_to j.same] at hx
    exact (((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).pow 1).dvd_mul_left.mp hx
  have hn (u : Poly) : (rep u).eval 0 = shift := by simp [rep,liftU,dial]
  have hm : rep (Polynomial.C a^3) - rep 0 = Polynomial.X^3 := by
    rw [← dial_inv (show a ≠ 0 from ha)]
    unfold rep liftU
    ring
  exact distinguished j.ready hl (j.root z) (hn _) (hn _) hm g (dvd_sub (hh _) (hh _))
theorem sharp (j : Branch P A D) (hv : degreeOf 1 P ≤ 1) (hs : s ≠ 0) (t : Poly) :
    ¬ xVar^4 ∣ chart s t 1 (D.move P) := by
  obtain ⟨z,hz⟩ : ∃ z, (s * line (A.move P)).eval z ≠ 0 := by
    by_contra! hn
    exact mul_ne_zero hs j.active (Polynomial.funext (fun z => by rw [hn,Polynomial.eval_zero]))
  rw [Polynomial.eval_mul] at hz
  exact test_order j hv (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz) t
theorem free (j : Branch P A D) (hv : degreeOf 1 P ≤ 1)
    (hs : s ≠ 0) (t : Poly) (h : xVar^n ∣ chart s t 1 (D.move P)*Q) :
    xVar^(n-3) ∣ Q := by
  by_cases hn : n ≤ 3
  · rw [Nat.sub_eq_zero_of_le hn,pow_zero]
    exact one_dvd _
  exact Axis.Biform.strip (n := 3) (prime_X (i := (2:Fin 4))) (sharp j hv hs t)
    (by rwa [Nat.sub_add_cancel (by omega : 3 ≤ n)])
end Slope
end Pressure
end Quartz71
end
end

/- QuartzSlopeShape -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
variable {H J : ℕ}
def fits (E H : ℕ) (d : Exp) :=
  d 1+3*d 0 ≤ d 2 ∧ d 3+E*(2*d 1+3*d 0) ≤ H+E*d 2
def Shape (E H : ℕ) (P : Panel) := ∀ d ∈ P.support, fits E H d
namespace Shape
theorem extend (p : Shape E H P) (h : H ≤ J) : Shape E J P :=
  fun d hd => ⟨(p d hd).1,(p d hd).2.trans (Nat.add_le_add_right h _)⟩
theorem add (p : Shape E H P) (q : Shape E H Q) : Shape E H (P+Q) := by
  intro d hd
  exact (mem_union.mp (support_add hd)).elim (p d) (q d)
theorem mul (p : Shape E H P) (q : Shape E J Q) : Shape E (H+J) (P*Q) := by
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  obtain ⟨h₁,h₂⟩ := p a ha
  obtain ⟨h₃,h₄⟩ := q b hb
  simp only [fits,Finsupp.add_apply,Nat.mul_add] at *
  omega
theorem pow (p : Shape E H P) (n : ℕ) : Shape E (n*H) (P^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro d hd
    rw [support_one,mem_singleton] at hd
    simp [fits,hd]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul p
theorem sum {ι : Type} {s : Finset ι} {f : ι → Panel}
    (h : ∀ i ∈ s, Shape E H (f i)) : Shape E H (∑ i ∈ s, f i) := by
  intro d hd
  obtain ⟨i,hi,hf⟩ := mem_biUnion.mp (support_sum hd)
  exact h i hi _ hf
theorem neg (p : Shape E H P) : Shape E H (-P) := by
  intro d hd
  rw [support_neg] at hd
  exact p d hd
theorem constant (c : L) : Shape E 0 (MvPolynomial.C c) := by
  intro d hd
  have h : d = 0 := by
    rw [MvPolynomial.C_apply,support_monomial] at hd
    split at hd
    · exact (notMem_empty _ hd).elim
    exact mem_singleton.mp hd
  simp [h,fits]
theorem variableZ : Shape E 1 zVar := by
  intro d hd
  rw [zVar,support_X,mem_singleton] at hd
  simp [hd,fits]
theorem seed (h : s.natDegree ≤ H) : Shape E H (zp s) := by
  intro d hd
  have h₁ := jdeg_le.mp (zp_jdeg s).le d hd
  have h₂ := (le_degreeOf_of_mem_support 3 hd).trans ((zp_degree _).trans h)
  have h₃ : d 0 = 0 := by omega
  have h₄ : d 1 = 0 := by omega
  simp only [fits,h₃,h₄,Nat.mul_zero]
  omega
theorem later (p : Shape E E P) : Shape E 0 (P*xVar) := by
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [xVar,support_X,mem_singleton] at hb
  obtain ⟨h₁,h₂⟩ := p a ha
  simp [fits,hb,Nat.mul_add]
  rw [Nat.mul_add] at h₂
  omega
theorem atom {i : Fin 4} {k : ℕ}
    (hh : fits E H (Finsupp.single 2 k + Finsupp.single i 1)) :
    Shape E H (xVar^k * MvPolynomial.X i) := by
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [xVar,X_pow_eq_monomial,support_monomial,ite_eq_right one_ne_zero,mem_singleton] at ha
  rw [support_X,mem_singleton] at hb
  rwa [ha,hb]
theorem ordinary (h : t.natDegree ≤ E) : Shape E 0 (ordinate t) := by
  refine ((seed h).neg.later.add (atom ?_)).add (atom ?_) <;> simp [fits] <;> omega
theorem differential (h : t.natDegree ≤ E) : Shape E E (tangent t) := by
  rw [tangent,mul_assoc]
  apply (seed h).neg.add
  have hc : Shape E E (xVar*vVar) := by
    simpa only [pow_one] using (atom (k := 1) (H := E) (E := E) (i := 1)
      (by simp [fits]; omega))
  simpa only [zero_add] using (constant 2).mul hc
end Shape
end Slope
end Pressure
end Quartz71
end
end

/- QuartzSlopeCap -/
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
namespace Slope
open Axis Axis.Flank Alternate Germ Miss
variable {P Q : Panel} {A D : Frame} {z c a b : L} {n w B E S h : ℕ}
variable {u v f : Poly}
variable {s t : Poly} {d : Exp}
variable {H J : ℕ}
theorem term_shape (hs : s.natDegree ≤ E) (ht : t.natDegree ≤ E) (hv : d 1 ≤ w)
    (hz : d 3 ≤ H) : Shape E (H+w*E) (term s t w d) := by
  have h := (((((Shape.seed (E := E) hs).pow (w-d 1)).mul ((Shape.ordinary ht).pow (d 0))).mul
    ((Shape.differential ht).pow (d 1))).mul ((Shape.seed (E := E) hs).later.pow (d 2))).mul
      ((Shape.variableZ (E := E)).pow (d 3))
  refine h.extend ?_
  rw [Nat.sub_mul,Nat.mul_zero,Nat.mul_zero,Nat.mul_one]
  have := Nat.mul_le_mul_right E hv
  omega
theorem chart_shape (hs : s.natDegree ≤ E) (ht : t.natDegree ≤ E)
    (hv : degreeOf 1 P ≤ w) (hz : degreeOf 3 P ≤ H) :
    Shape E (H+w*E) (chart s t w P) := by
  rw [P.as_sum,map_sum]
  apply Shape.sum
  intro d hd
  rw [mono]
  simpa only [zero_add] using (Shape.constant (E := E) (P.coeff d)).mul (term_shape (d := d) hs ht
    (degreeOf_le_iff.mp hv d hd) ((le_degreeOf_of_mem_support 3 hd).trans hz))
theorem seed_shift (D : Frame) (hu : jdeg P ≤ 4) (he : degreeOf 3 P + 4 ≤ E) :
    degreeOf 3 (D.shift P) ≤ E := by
  rw [D.shift_scale]
  exact (Projection.seed_scale _).trans
    ((D.move_seed _).trans ((Nat.add_le_add_left hu _).trans he))
def project (D : Frame) (P : Panel) (w : ℕ) :=
  (chart (grad (D.shift P)) (bias (D.shift P)) w).comp D.move.toLinearMap
theorem law_shape (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (he : degreeOf 3 P+4 ≤ E) (D : Frame) :
    Shape E (2*E) (project D P 1 P) := by
  have hs := seed_shift D hu he
  have hz := (D.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
  rw [show 2*E = E+1*E by omega]
  exact chart_shape (s := grad (D.shift P)) (t := bias (D.shift P)) ((grad_degree _).trans hs) ((bias_degree _).trans hs)
    ((D.move_slope P).trans hv) hz
theorem report_shape (hu : jdeg P ≤ 4) (he : degreeOf 3 P+4 ≤ E) (D : Frame)
    (hp : Q ∈ box B w S h) :
    Shape E (S+B+w*E) (project D P w Q) := by
  have hs := seed_shift D hu he
  by_cases hn : Q = 0
  · rw [hn,map_zero]
    intro d hd
    rw [support_zero] at hd
    exact (notMem_empty d hd).elim
  obtain ⟨hu',hv',hz,_⟩ := box_caps hp hn
  exact chart_shape (s := grad (D.shift P)) (t := bias (D.shift P)) ((grad_degree _).trans hs) ((bias_degree _).trans hs)
    ((D.move_slope Q).trans hv') ((D.move_seed _).trans (Nat.add_le_add hz.le hu'))
end Slope
end Pressure
end Quartz71
end
end
end Twice
