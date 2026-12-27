-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky069
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzAxisExist -/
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
variable {P Q : Panel} {d : Exp} {E : ℕ}
theorem find_value (hv : degreeOf 0 P = 1) :
    ∃ Q : Panel, Q ∣ P ∧ Irreducible Q ∧ degreeOf 0 Q = 1 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hv
  | unit u hu =>
    have he := deg_dvd 0 (hu.dvd : u ∣ (1 : Panel)) one_ne_zero
    simp [hv] at he
  | mul Q J hQ hJ ih =>
    rw [degreeOf_mul_eq hJ.ne_zero hQ] at hv
    by_cases he : degreeOf 0 J = 1
    · exact ⟨J,dvd_mul_right ..,hJ,he⟩
    obtain ⟨R,hR,hi,hr⟩ := ih (by omega)
    exact ⟨R,dvd_mul_of_dvd_right hR _,hi,hr⟩
theorem tip_exact (hu : jdeg P ≤ 4) (hb : degreeOf 0 (slope P) = 3) :
    degreeOf 0 (tip P) = 1 := by
  have hh := (degree0 _).trans ((tip_deg P).trans (show jdeg P-3 ≤ 1 by omega))
  by_contra hn
  exact crown_ne hb (pderiv_eq_zero_of_degreeOf_eq_zero
    (show degreeOf 0 (tip P) = 0 by omega))
theorem erase_ne (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3) :
    erase P (slope P) ≠ 0 ∨ erase P (negBias P) ≠ 0 := by
  by_contra! hn
  obtain ⟨J,hj,hi',hd⟩ := find_value (tip_exact hu hb)
  have hlead : ¬ J ∣ crown P := by
    intro h
    have he := (deg_dvd 0 h (crown_ne hb)).trans
      ((degree0 _).trans (crown_fixed hu).le)
    omega
  have step {Q : Panel} (hu' : degreeOf 0 Q ≤ 4) (hv' : degreeOf 1 Q = 0)
      (hz : erase P Q = 0) : J ∣ Q := by
    have hf := hj.trans (erase_divide P hu' hv')
    rw [hz,sub_zero] at hf
    exact (hi'.prime.dvd_or_dvd hf).resolve_left fun h =>
      hlead (hi'.prime.dvd_of_dvd_pow h)
  have h₁ := step (by omega) (slope_low hv.le) hn.1
  have h₂ := step ((bias_degree (by decide) P).trans ((degree0 _).trans hu))
    (bias_low hv.le) hn.2
  have hp : J ∣ P := (dvd_sub_right (dvd_mul_of_dvd_right h₁ vVar)).mp h₂
  have hs := (hi'.associated_of_dvd hi hp).symm.dvd
  have ht := (deg_dvd 1 hs hi'.ne_zero).trans
    ((deg_dvd 1 hj (fun hz => crown_ne hb (by rw [crown,hz,map_zero]))).trans (tip_low hv.le).le)
  omega
theorem choose_label {A : I → Frame} {f : K → Polynomial L} {Γ : Finset K}
    (hg : GridData A f Γ) (hE : 2130706434 ≤ E)
    (he : degreeOf 3 P ≤ E) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hb : degreeOf 0 (slope P) = 3) (hi : Irreducible P) :
    Γ.card ≤ 60*E ∨ ∃ z : L, sample 0 z (crown P) ≠ 0 ∧
      (sample 0 z (erase P (slope P)) ≠ 0 ∨ sample 0 z (erase P (negBias P)) ≠ 0) := by
  have step {Q : Panel} (hu' : degreeOf 0 Q ≤ 4) (hv' : degreeOf 1 Q = 0)
      (he' : degreeOf 3 Q ≤ degreeOf 3 P) (hz : erase P Q ≠ 0) :
      Γ.card ≤ 60*E ∨ ∃ z : L, sample 0 z (crown P) ≠ 0 ∧ sample 0 z (erase P Q) ≠ 0 := by
    let H := crown P*erase P Q
    have hfix : jdeg H = 0 := Nat.eq_zero_of_le_zero ((weightedTotalDegree_mul_le ..).trans
      (Nat.add_le_add (crown_fixed hu).le (erase_fixed hu hv.le Q).le))
    have hdeg : degreeOf 3 H ≤ 6*E := by
      have ht := crown_seed P
      have hr := erase_seed P hu' hv' he'
      exact (degreeOf_mul_le ..).trans (by omega)
    by_cases hs : Solves f Γ H
    · have hc := hg.values (Subset.refl _) (mul_ne_zero (crown_ne hb) hz)
        (Nat.eq_zero_of_le_zero ((degree1 _).trans hfix.le))
        ((degree0 _).trans (hfix.le.trans (show 0 ≤ 2 by decide))) hdeg (by decide) (by decide) hs
      left
      omega
    unfold Solves at hs
    push Not at hs
    obtain ⟨z,hz,hs⟩ := hs
    rw [sample_fixed hfix (f z) 0] at hs
    unfold H at hs
    rw [map_mul] at hs
    exact Or.inr ⟨label z,left_ne_zero_of_mul hs,right_ne_zero_of_mul hs⟩
  rcases erase_ne hi hu hv hb with ha|ha
  · rcases step (by omega) (slope_low hv.le) (slope_seed P) ha with hl|⟨z,hz,ht⟩
    · exact Or.inl hl
    exact Or.inr ⟨z,hz,.inl ht⟩
  · rcases step ((bias_degree (by decide) P).trans ((degree0 _).trans hu))
        (bias_low hv.le) (bias_degree (by decide) P) ha with hl|⟨z,hz,ht⟩
    · exact Or.inl hl
    exact Or.inr ⟨z,hz,.inr ht⟩
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisBridge -/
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
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
theorem six_ne : (6 : Polynomial L) ≠ 0 := by
  have hs : (6 : L) ≠ 0 := by
    change ((6 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  rw [← show Polynomial.C (6 : L) = 6 from map_ofNat _ _]
  exact Polynomial.C_ne_zero.mpr hs
theorem zero_of_adjust {R : Polynomial L} (h : ∀ u, W.adjust u ∣ R) : R = 0 := by
  by_contra hn
  let d := R.natDegree+W.N.natDegree+1
  have hh := Polynomial.natDegree_le_of_dvd (h (Polynomial.X^d)) hn
  have ht : W.N.natDegree < (W.Q*Polynomial.X^d).natDegree := by
    rw [Polynomial.natDegree_mul W.q_ne (pow_ne_zero _ Polynomial.X_ne_zero),
      Polynomial.natDegree_X_pow]
    unfold d
    omega
  rw [adjust,Polynomial.natDegree_add_eq_right_of_natDegree_lt ht,
    Polynomial.natDegree_mul W.q_ne (pow_ne_zero _ Polynomial.X_ne_zero),
    Polynomial.natDegree_X_pow] at hh
  unfold d at hh
  omega
theorem residual {Q : Panel} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (h₀ : degreeOf 0 Q ≤ 4) (h₁ : degreeOf 1 Q = 0) (u : Polynomial L) :
    W.R*W.adjust u ∣ (W.R*W.Q)^4*sample u z Q - sample 0 z (erase P Q) := by
  have h := map_dvd (sample u z) (erase_divide P h₀ h₁)
  rw [W.line hu hv,map_sub,map_mul,map_pow,sample_fixed (crown_fixed hu) u 0,
    ← W.lead,sample_fixed (erase_fixed hu hv Q) u 0] at h
  exact h
theorem slope_annihilate (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hi : W.I₀ = 0) : sample 0 z (erase P (slope P)) = 0 := by
  apply (mul_eq_zero.mp (show (6:Polynomial L)*sample 0 z (erase P (slope P)) = 0 from ?_)).resolve_left six_ne
  apply W.zero_of_adjust
  intro u
  have ht := W.residual hu hv ((slope_deg P).trans (by omega)) (slope_low hv) u
  have hr := dvd_trans (dvd_mul_left _ _) ht
  have ha : W.adjust u ∣ W.Q^2*(6*sample u z (slope P)) := by
    have hh := W.moment_eq hu hv u
    rw [hi,eq_comm,sub_eq_zero] at hh
    rw [hh]
    exact dvd_mul_right ..
  have he : W.adjust u ∣ 6*((W.R*W.Q)^4*sample u z (slope P)) := by
    rw [show 6*((W.R*W.Q)^4*sample u z (slope P)) =
      W.R^4*W.Q^2*(W.Q^2*(6*sample u z (slope P))) by ring]
    exact dvd_mul_of_dvd_right ha _
  have hz := dvd_mul_of_dvd_right hr 6
  rw [mul_sub] at hz
  exact (dvd_sub_right he).mp hz
theorem fourth_factor {Q : Panel}
    (h₀ : degreeOf 0 Q ≤ 4) (h₁ : degreeOf 1 Q = 0) :
    W.R^4 ∣ sample 0 z (erase P Q) := by
  unfold erase Map2.lift
  rw [map_sum]
  refine Finset.dvd_sum fun d hd => ?_
  have hx := degreeOf_le_iff.mp h₀ _ hd
  have hz := Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₁.le _ hd)
  have hh : sample 0 z (stem P) = W.R*(-W.N) := by
    rw [stem,map_sub,map_mul,sample,insert_U,zero_mul,zero_sub,mul_neg,W.low]
    rfl
  rw [erase_mono P _ hz,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hh,← W.lead]
  conv_lhs => rw [← Nat.add_sub_of_le hx,pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_right ..) _) _) _) _)
    (pow_dvd_pow_of_dvd (dvd_mul_right ..) _)
end Root
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisResidue -/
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
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
variable (A : Frame)
theorem bias_good {n r : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hi : W.I₀ = 0) (hg : W.Good A) (hn : 1 ≤ n) (ht : xVar^n ∣ A.shift P)
    (hr : (Polynomial.X - Polynomial.C A.α)^r ∣ W.R) :
    (Polynomial.X - Polynomial.C A.α)^(n+4*r) ∣ sample 0 z (erase P (negBias P)) := by
  let T := Polynomial.X - Polynomial.C A.α
  obtain ⟨u,hh,hd⟩ := W.right_lift A hg (show 1 ≤ n+4*r by omega)
  have hd' : T^n ∣ W.adjust u := (pow_dvd_pow _ (Nat.le_add_right ..)).trans hd
  have hs : T^n ∣ W.Q^2 * 6 * sample u z (slope P) := by
    have hh' := W.moment_eq hu hv u
    rw [hi,eq_comm,sub_eq_zero] at hh'
    rw [mul_assoc,hh']
    exact dvd_mul_of_dvd_left hd' _
  have hc : IsCoprime T (W.Q^2 * 6) := by
    apply (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    intro h
    have he := Polynomial.dvd_iff_isRoot.mp h
    change (W.Q^2 * 6).eval A.α = 0 at he
    rw [Polynomial.eval_mul,Polynomial.eval_pow,
      ← show Polynomial.C (6:L) = 6 from map_ofNat _ _,Polynomial.eval_C] at he
    have h6 : (6 : L) ≠ 0 := by
      intro hh
      exact six_ne (by rw [← show Polynomial.C (6:L) = 6 from map_ofNat _ _,hh,map_zero])
    exact mul_ne_zero (pow_ne_zero _ (W.good_ne A hg)) h6 he
  have ha : T^n ∣ sample u z (slope P) := hc.pow_left.dvd_of_dvd_mul_left hs
  have hb : T^n ∣ sample u z (negBias P) := by
    rw [negBias,map_sub,map_mul]
    exact dvd_sub (dvd_mul_of_dvd_right ha _) (A.contact_at hh ht)
  have hr' : T^(n+4*r) ∣ (W.R*W.Q)^4 * sample u z (negBias P) := by
    rw [add_comm n, Nat.mul_comm 4, pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left hr _) _) hb
  have hu' := (bias_degree (by decide : (0 : Fin 4) ≠ 1) P).trans ((degree0 P).trans hu)
  have he := W.residual hu hv hu' (bias_low hv) u
  exact (dvd_sub_right hr').mp ((dvd_mul_of_dvd_right hd _).trans he)
theorem bias_bad {r : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hr : (Polynomial.X - Polynomial.C A.α)^r ∣ W.R) :
    (Polynomial.X - Polynomial.C A.α)^(4*r) ∣ sample 0 z (erase P (negBias P)) := by
  rw [Nat.mul_comm,pow_mul]
  exact (pow_dvd_pow_of_dvd hr _).trans (W.fourth_factor
    ((bias_degree (by decide) P).trans ((degree0 _).trans hu)) (bias_low hv))
theorem bias₃ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hi : W.I₀ = 0) (ht : xVar^3 ∣ A.shift P) :
    (Polynomial.X - Polynomial.C A.α)^3 ∣ sample 0 z (erase P (negBias P)) := by
  by_cases hg : W.Good A
  · exact W.bias_good A (r := 0) hu hv hi hg (by decide) ht (by rw [pow_zero]; exact one_dvd _)
  · have hr := W.irregular A hu hv (A.tip_dvd₃ hv ht) hg
    exact (pow_dvd_pow _ (show 3 ≤ 4*1 by decide)).trans (W.bias_bad A hu hv hr)
theorem bias₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hi : W.I₀ = 0) (ht : xVar^4 ∣ A.shift P) :
    (Polynomial.X - Polynomial.C A.α)^8 ∣ sample 0 z (erase P (negBias P)) := by
  by_cases hg : W.Good A
  · exact W.bias_good A (r := 1) hu hv hi hg (by decide) ht (by rw [pow_one]; exact W.trace₄ A hu hv ht)
  · exact W.bias_bad A (r := 2) hu hv (W.irregular_power A hu hv ht hg hi)
theorem bias₅ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hi : W.I₀ = 0) (ht : xVar^5 ∣ A.shift P) :
    (Polynomial.X - Polynomial.C A.α)^9 ∣ sample 0 z (erase P (negBias P)) := by
  by_cases hg : W.Good A
  · exact W.bias_good A (r := 1) hu hv hi hg (by decide) ht (by
      rw [pow_one]
      exact W.trace₄ A hu hv ((pow_dvd_pow _ (by decide : 4 ≤ 5)).trans ht))
  · exact (pow_dvd_pow _ (show 9 ≤ 4*3 by decide)).trans
      (W.bias_bad A hu hv (W.irregular_power A hu hv ht hg hi))
end Root
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisBias -/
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
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
def bend (n : ℕ) := (if 3 ≤ n then 3 else 0) + (if 4 ≤ n then 5 else 0) +
  (if 5 ≤ n then 1 else 0)
theorem bend_sum {ι : Type} [Fintype ι] (q : ι → ℕ) :
    ∑ i, bend (q i) = 3*(univ.filter fun i => 3 ≤ q i).card +
      5*(univ.filter fun i => 4 ≤ q i).card + (univ.filter fun i => 5 ≤ q i).card := by
  simp only [bend,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm 3,mul_comm 5]
theorem bias_index {A : I → Frame} {q : I → ℕ}
    (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1) (hi : W.I₀ = 0)
    (hn : sample 0 z (erase P (negBias P)) ≠ 0) :
    3*cnt q 3 + 5*cnt q 4 + cnt q 5 ≤ 4*d₀ + 5*(ht P-4*d₀) := by
  unfold cnt
  rw [← bend_sum]
  refine (divisibility_bound ha hn _ ?_).trans ((sample_degree (f := 0) (by simp) z _).trans
    (erase_ht P ((bias_degree (by decide) P).trans ((degree0 _).trans hu.le)) (bias_low hv)
      (neg_weight P (by have := quartic_ht hu; unfold d₀ at *; omega))))
  intro i
  by_cases h₅ : 5 ≤ q i
  · have he : bend (q i) = 9 := by unfold bend; split_ifs <;> omega
    rw [he]
    exact W.bias₅ (A i) hu.le hv hi ((pow_dvd_pow _ h₅).trans (hh.vanish i))
  by_cases h₄ : 4 ≤ q i
  · have he : bend (q i) = 8 := by unfold bend; split_ifs <;> omega
    rw [he]
    exact W.bias₄ (A i) hu.le hv hi ((pow_dvd_pow _ h₄).trans (hh.vanish i))
  by_cases h₃ : 3 ≤ q i
  · have he : bend (q i) = 3 := by unfold bend; split_ifs <;> omega
    rw [he]
    exact W.bias₃ (A i) hu.le hv hi ((pow_dvd_pow _ h₃).trans (hh.vanish i))
  · have he : bend (q i) = 0 := by unfold bend; split_ifs <;> omega
    rw [he,pow_zero]
    exact one_dvd _
end Root
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisSharp -/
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
namespace Wide
theorem sharp_lower {d : ℕ} (hd : d ≤ 5) :
    49000 ≤ area 96 23 (75-d) + (if 3 ≤ d then 1476 else 0) +
      (if 4 ≤ d then 1452 else 0) + (if 5 ≤ d then 1428 else 0) := by
  by_cases hv : d ≤ 2
  · have h : area 96 23 73 ≤ area 96 23 (75-d) := Plan.area_mono (by omega)
    rw [area₂] at h
    exact h.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _))
  rcases show d = 3 ∨ d = 4 ∨ d = 5 by omega with rfl|rfl|rfl
  · rw [show 75-3 = 72 by decide,area₃]; decide
  · rw [show 75-4 = 71 by decide,area₄]; decide
  · rw [show 75-5 = 70 by decide,area₅]; decide
theorem sharp_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = 262144)
    {q : ι → ℕ} (hq : ∀ i, q i ≤ 5) :
    12845056000 ≤ (∑ i, area 96 23 (75-q i)) +
      ((univ.filter fun i => 3 ≤ q i).card * 1476 + (univ.filter fun i => 4 ≤ q i).card * 1452 +
        (univ.filter fun i => 5 ≤ q i).card * 1428) := by
  have h := sum_le_sum (s := univ) fun i _ => sharp_lower (hq i)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_univ,hi] at h
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact h
theorem sharp_fee {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    12845056000 ≤ plan.subFee q + (cnt q 3*1476+cnt q 4*1452+cnt q 5*1428) :=
  sharp_generic (by rw [IRSProfile.card_index]) hq
theorem sharp_bound {q : I → ℕ} {E e H : ℕ} (hE : 2130706434 ≤ E) (he : e ≤ E)
    (hq : ∀ i, q i ≤ 5) (hh : 4*d₀ ≤ H)
    (hc : cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
      205367*1476 + 2052*min (H-4*d₀) 270125) :
    (192*E-e)*layers (plan.B-4) (plan.w-1) (depth-H) + (192*E+plan.B)*plan.fullFee <
      192*E*layers plan.B plan.w depth + (192*E-e-plan.B)*plan.subFee q := by
  let x := min (H-4*d₀) 270125
  have hd := depth_linear (x := x) (min_le_right ..)
  have ht : layers 96 23 (depth-H) ≤ layers 96 23 (depth-(4*d₀+x)) :=
    layers_mono (Nat.sub_le_sub_left (by unfold x; omega) _)
  have ht' := sharp_fee hq
  change _ ≤ 205367*1476 + 2052*x at hc
  rw [total_fee,show plan.B = 100 by rfl,show plan.w = 24 by rfl,depth_large,
    show 100-4=96 by decide,show 24-1=23 by decide]
  exact comparison hE he (ht.trans (by omega)) (by omega)
end Wide
theorem GridData.wide_sharp {A : I → Frame} {f : K → Polynomial L} {Γ : Finset K}
    {E : ℕ} {P : Panel} {q : I → ℕ}
    (hg : GridData A f Γ) (hi : Irreducible P) (hu : jdeg P = 4)
    (hv : degreeOf 1 P = 1) (hh : Exact A P q) (hz : Solves f Γ P)
    (hE : 2130706434 ≤ E) (he : degreeOf 3 P ≤ E)
    (hq : ∀ i, q i ≤ 5)
    (hc : cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
      205367*1476 + 2052*min (ht P-4*d₀) 270125) :
    Γ.card ≤ 328947*E := by
  have h := hg.reach hi hu hv hh hz he (p := Wide.plan) (by exact ⟨by decide,by decide⟩)
    (by decide) (fun z hz => Wide.floor (hg.hits z hz))
    (Wide.sharp_bound hE he hq (quartic_ht hu) hc)
  change 10000*Γ.card ≤ 10000*172+10000*(192*E+24*E+172)+89000*171*(192*E+24*E+172) at h
  omega
end Pressure
end Quartz71
end
end

/- QuartzAxisNarrow -/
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
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : K → Polynomial L}
    {Γ : Finset K} {E : ℕ}
theorem bias_cut {a b k x : ℕ} (hk : k ≤ b) (hb : b ≤ x)
    (ht : d₀ + 3*x < a+k+b+b) (hs : 3*a + 5*b + k ≤ 4*d₀ + 5*x) :
    a*1476+b*1452+k*1428 ≤ 205367*1476 + 2052*min x 270125 := by
  unfold d₀ at *
  omega
theorem index_cut {a b k x : ℕ} (ha : a ≤ sites) (hk : k ≤ b) (hb : b ≤ 5902)
    (hs : 2*a + b + 2*k ≤ 3*d₀ + 3*x) :
    a*1476+b*1452+k*1428 ≤ 205367*1476 + 2052*min x 270125 := by
  unfold sites d₀ at *
  omega
theorem index_or_price (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hf : Solves f Γ P) (hq : ∀ i, q i ≤ 5) (hh : Exact A P q)
    (ht : d₀ + 3*(Pressure.ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4) :
    Γ.card ≤ 339972*E ∨
      (5902 < cnt q 4 ∧ cnt q 4 ≤ Pressure.ht P-4*d₀ ∧
        2*cnt q 3 + cnt q 4 + 2*cnt q 5 ≤ 3*d₀ + 3*(Pressure.ht P-4*d₀) ∧
        ∃ (z : L) (W : Root P z), W.I₀ ≠ 0) := by
  rcases choose_label hg hE (show degreeOf 3 P ≤ E by omega) hu.le hv hb hi with hs|⟨z,hz,hn⟩
  · left
    omega
  obtain ⟨W⟩ := obtain_root hz
  have hk : cnt q 5 ≤ cnt q 4 :=
    card_le_card fun i hil => mem_filter.mpr ⟨mem_univ _,
      (show 4 ≤ 5 by decide).trans (mem_filter.mp hil).2⟩
  have hd := crown_cap hh hg.injective (f := 0) (by simp) hz hu.le hv.le
  have hc : cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
      205367*1476+2052*min (Pressure.ht P-4*d₀) 270125 → Γ.card ≤ 339972*E :=
    fun h => (hg.wide_sharp hi hu hv hh hf hE (by omega) hq h).trans
      (Nat.mul_le_mul_right _ (by decide))
  by_cases hi₀ : W.I₀ = 0
  · have hne := hn.resolve_left (not_not.mpr (W.slope_annihilate hu.le hv.le hi₀))
    exact Or.inl (hc (bias_cut hk hd ht (W.bias_index hh hg.injective hu hv.le hi₀ hne)))
  have hi' := W.index hh hg.injective hu hv.le hi₀
  by_cases hx : cnt q 4 ≤ 5902
  · exact Or.inl (hc (index_cut (cnt_le ..) hk hx hi'))
  exact Or.inr ⟨Nat.lt_of_not_ge hx,hd,hi',z,W,hi₀⟩
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisWedge -/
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
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K}
def datum (B V : Polynomial K) (w z : K) :=
  Polynomial.C (label (z-w)) * Sheet.lift (V%B)
def rawTip (B V : Polynomial K) (w : K) (P : Panel) (z : K) :=
  Sheet.lift B * sample 0 (label z) (tip P) + datum B V w z * sample 0 (label z) (crown P)
def rawLead (F : Decoders) (P : Panel) (z : K) :=
  Sheet.lift (F z) * sample 0 (label z) (crown P)
def wedge (B V : Polynomial K) (F : Decoders) (w : K) (P : Panel) (z y : K) :=
  rawTip B V w P z * rawLead F P y - rawTip B V w P y * rawLead F P z
theorem rawTip_height (h : Input r g t B V F a w) (P : Panel) (z : K) :
    (rawTip B V w P z).natDegree ≤ B.natDegree + d₀ + (ht P-4*d₀) := by
  have hh := h.width
  have hm := Polynomial.natDegree_mod_lt V (show B.natDegree ≠ 0 by omega)
  have hs := (sample_degree (f := 0) (by simp) (label z) _).trans (crown_ht P)
  have hu := (sample_degree (f := 0) (by simp) (label z) _).trans (tip_ht P)
  apply Polynomial.natDegree_add_le_of_degree_le
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [lift_degree]
    unfold d₀ at *
    omega
  · refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ hs)
    exact (Polynomial.natDegree_C_mul_le ..).trans (by rw [lift_degree]; omega)
theorem rawLead_height (h : Input r g t B V F a w) (P : Panel) (hz : z ∈ t) :
    (rawLead F P z).natDegree ≤ a + (ht P-4*d₀) := by
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [lift_degree,h.height z hz]
  exact Nat.add_le_add_left ((sample_degree (f := 0) (by simp) (label z) _).trans (crown_ht P)) _
theorem wedge_height (h : Input r g t B V F a w) (P : Panel) (hz : z ∈ t) (hy : y ∈ t) :
    (wedge B V F w P z y).natDegree ≤ d₀+B.natDegree+a+2*(ht P-4*d₀) := by
  refine (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add (rawTip_height h P z) (rawLead_height h P hy)).trans ?_)
    omega
  · refine Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add (rawTip_height h P y) (rawLead_height h P hz)).trans ?_)
    omega
theorem touching (h : Input r g t B V F a w) (z : K) (i : I) :
    Polynomial.X - Polynomial.C (frame r B V F w i).α ∣
      datum B V w z + Polynomial.C (label (r i)) * Sheet.lift (F z) -
        Sheet.lift B * Polynomial.C ((frame r B V F w i).c (label z)) := by
  apply Polynomial.dvd_iff_isRoot.mpr
  change ((Polynomial.C (label (z-w)) * (V%B).map label +
      Polynomial.C (label (r i)) * (F z).map label - B.map label * Polynomial.C
        (label (((F 0).eval (P1.node i) * r i - w*(V%B).eval (P1.node i)) /
          B.eval (P1.node i)) + label (((F 1-F 0).eval (P1.node i) * r i +
          (V%B).eval (P1.node i))/B.eval (P1.node i))*label z))).eval
      (label (P1.node i)) = 0
  rw [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_C,
    Polynomial.eval_map_apply,Polynomial.eval_map_apply,Polynomial.eval_map_apply]
  have hs : B.eval (P1.node i) ≠ 0 := h.sites i
  rw [← map_mul,← map_mul,← map_add,← map_mul,← map_add,← map_mul,← map_sub]
  suffices hh : (z-w) * (V%B).eval (P1.node i) + r i * (F z).eval (P1.node i) -
      B.eval (P1.node i) * (((F 0).eval (P1.node i) * r i - w*(V%B).eval (P1.node i)) /
        B.eval (P1.node i) + ((F 1-F 0).eval (P1.node i) * r i + (V%B).eval (P1.node i)) /
          B.eval (P1.node i) * z) = 0 by rw [hh,map_zero]
  rw [h.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  field_simp
  ring
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisRawCap -/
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
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K}
def rawOrder (n : ℕ) :=
  ((if 3 ≤ n then 1 else 0) + (if 5 ≤ n then 1 else 0)) + (if 4 ≤ n then 1 else 0)
theorem rawLead_local (A : Frame) {n : ℕ} (hq : xVar^n ∣ A.shift P)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (l : L) :
    (Polynomial.X - Polynomial.C A.α)^(if 4 ≤ n then 1 else 0) ∣
      sample 0 l (crown P) := by
  split
  · rename_i ht
    exact A.contact_fixed (A.crown_dvd hv ((pow_dvd_pow _ ht).trans hq)) (crown_fixed hu)
  · rw [pow_zero]
    exact one_dvd _
theorem rawTip_local (h : Input r g t B V F a w) (i : I) {n : ℕ}
    (hq : xVar^n ∣ (frame r B V F w i).shift P)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (z : K) :
    (Polynomial.X - Polynomial.C (frame r B V F w i).α)^
        ((if 3 ≤ n then 1 else 0) + (if 5 ≤ n then 1 else 0)) ∣
      rawTip B V w P z + Polynomial.C (label (r i)) * rawLead F P z := by
  let A := frame r B V F w i
  have h₁ : xVar^((if 3 ≤ n then 1 else 0) + (if 5 ≤ n then 1 else 0)) ∣ A.shift (tip P) := by
    by_cases hh : 5 ≤ n
    · rw [ite_eq_left (show 3 ≤ n by omega),ite_eq_left hh]
      exact A.tip_dvd₅ hv ((pow_dvd_pow _ hh).trans hq)
    rw [ite_eq_right hh,add_zero]
    split
    · rename_i ht
      exact A.tip_dvd₃ hv ((pow_dvd_pow _ ht).trans hq)
    · rw [pow_zero]; exact one_dvd _
  have h₂ : ((if 3 ≤ n then 1 else 0) + (if 5 ≤ n then 1 else 0) : ℕ) ≤
      1+(if 4 ≤ n then 1 else 0) := by split_ifs <;> omega
  have he : rawTip B V w P z + Polynomial.C (label (r i)) * rawLead F P z =
      Sheet.lift B * sample (Polynomial.C (A.c (label z))) (label z) (tip P) +
      (datum B V w z + Polynomial.C (label (r i)) * Sheet.lift (F z) -
        Sheet.lift B * Polynomial.C (A.c (label z))) * sample 0 (label z) (crown P) := by
    rw [tip_affine hu hv]
    unfold rawTip rawLead
    ring
  rw [he]
  apply dvd_add
  · exact dvd_mul_of_dvd_right (A.contact_at Polynomial.eval_C h₁) _
  · refine (pow_dvd_pow _ h₂).trans ?_
    rw [pow_add,pow_one]
    exact mul_dvd_mul (touching h z i) (rawLead_local A hq hu hv _)
theorem wedge_local (h : Input r g t B V F a w) (i : I) {n : ℕ}
    (hq : xVar^n ∣ (frame r B V F w i).shift P)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (z y : K) :
    (Polynomial.X - Polynomial.C (frame r B V F w i).α)^(rawOrder n) ∣
      wedge B V F w P z y := by
  have he : wedge B V F w P z y =
      (rawTip B V w P z + Polynomial.C (label (r i)) * rawLead F P z) * rawLead F P y -
      (rawTip B V w P y + Polynomial.C (label (r i)) * rawLead F P y) * rawLead F P z := by
    unfold wedge
    ring
  rw [he,rawOrder,pow_add]
  exact dvd_sub (mul_dvd_mul (rawTip_local h i hq hu hv z)
    (dvd_mul_of_dvd_right (rawLead_local _ hq hu hv _) _))
    (mul_dvd_mul (rawTip_local h i hq hu hv y)
    (dvd_mul_of_dvd_right (rawLead_local _ hq hu hv _) _))
theorem raw_sum (q : I → ℕ) :
    ∑ i, rawOrder (q i) = cnt q 3 + cnt q 5 + cnt q 4 := by
  unfold rawOrder cnt
  rw [sum_add_distrib,sum_add_distrib]
  simp only [Finset.card_filter]
theorem wedge_cap (h : Input r g t B V F a w) (hh : Exact (frame r B V F w) P q)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hz : z ∈ t) (hy : y ∈ t)
    (hn : wedge B V F w P z y ≠ 0) :
    cnt q 3 + cnt q 5 + cnt q 4 ≤ d₀+B.natDegree+a+2*(ht P-4*d₀) := by
  rw [← raw_sum]
  refine (divisibility_bound (A := frame r B V F w)
    ((algebraMap K L).injective.comp P1.node.injective) hn _ ?_).trans
      (wedge_height h P hz hy)
  intro i
  exact wedge_local h i (hh.vanish i) hu hv _ _
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFraction -/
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
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K}
structure Fraction (H T : Polynomial L) where
  J : Polynomial L
  R : Polynomial L
  clean : IsCoprime J R
  divides : J ∣ H
  cross : H * R = T * J
namespace Fraction
variable {H T U : Polynomial L}
theorem of_ne (h : H ≠ 0) (T : Polynomial L) : Nonempty (Fraction H T) := by
  obtain ⟨J,R,G,hc,hj,hr⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ h T
  refine ⟨⟨J,R,hc.isCoprime,⟨G,?_⟩,?_⟩⟩
  · rw [mul_comm,hj]
  · rw [← hj,← hr]
    ring
theorem prime (W : Fraction H T) (U' : Fraction H U) (hh : H ≠ 0)
    {M A D : Polynomial L} (hM : IsCoprime H M)
    (he : H * (A * T - D * U) = M * (T * U)) :
    IsCoprime W.J U'.J := by
  have hx : M * (W.R * U'.R) = A * W.R * U'.J - D * U'.R * W.J := by
    apply mul_left_cancel₀ (mul_ne_zero hh hh)
    calc
      (H * H) * (M * (W.R * U'.R)) = M * ((H*W.R) * (H*U'.R)) := by ring
      _ = M * (T * U) * W.J * U'.J := by rw [W.cross,U'.cross]; ring
      _ = H * (A * (T * W.J) * U'.J - D * (U * U'.J) * W.J) := by rw [← he]; ring
      _ = _ := by rw [← W.cross,← U'.cross]; ring
  apply IsRelPrime.isCoprime
  intro p hp hq
  have h₁ := hM.of_isCoprime_of_dvd_left (hp.trans W.divides)
  have h₂ := W.clean.of_isCoprime_of_dvd_left hp
  have h₃ := U'.clean.of_isCoprime_of_dvd_left hq
  apply (h₁.mul_right (h₂.mul_right h₃)).isUnit_of_dvd
  rw [hx]
  exact dvd_sub (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hp _)
theorem many {ι : Type} [Fintype ι] {T : ι → Polynomial L} (W : ∀ i, Fraction H (T i))
    (hh : H ≠ 0) (hm : H.natDegree < Fintype.card ι)
    (hp : Pairwise fun i j => IsCoprime (W i).J (W j).J) : ∃ i, H ∣ T i := by
  by_contra! he
  have hd : (∏ i, (W i).J) ∣ H :=
    Fintype.prod_dvd_of_coprime hp (fun i => (W i).divides)
  have hdeg := Polynomial.natDegree_le_of_dvd hd hh
  have hn (i : ι) : (W i).J ≠ 0 := by
    intro hz
    have h := (W i).divides
    rw [hz,zero_dvd_iff] at h
    exact hh h
  rw [Polynomial.natDegree_prod _ _ (fun i _ => hn i)] at hdeg
  have h₁ (i : ι) : 1 ≤ (W i).J.natDegree := by
    by_contra! hz
    have hu : IsUnit (W i).J := by
      have hi := Polynomial.eq_C_of_natDegree_eq_zero (show (W i).J.natDegree = 0 by omega)
      have hn' := hn i
      rw [hi] at hn' ⊢
      exact (isUnit_iff_ne_zero.mpr (Polynomial.C_ne_zero.mp hn')).map Polynomial.C
    have hh' : H ∣ T i * (W i).J := ⟨(W i).R,(W i).cross.symm⟩
    exact he i ((hu.dvd_mul_right).mp hh')
  have h₂ := (sum_le_sum (s := univ) (fun i _ => h₁ i)).trans hdeg
  simpa using hm.not_ge (by simpa using h₂)
end Fraction
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisPair -/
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
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K}
theorem datum_pair (h : Input r g t B V F a w) (hne : z ≠ y) :
    IsCoprime (Sheet.lift B) (datum B V w z * Sheet.lift (F y) -
      datum B V w y * Sheet.lift (F z)) := by
  have hv : IsCoprime B (V%B) := by
    apply IsCoprime.of_add_mul_left_right (z := V/B)
    rw [EuclideanDomain.mod_add_div]
    exact h.slope
  have hu : IsUnit (Polynomial.C (z-y)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map Polynomial.C
  have hc : IsCoprime B (Polynomial.C (z-y) * (V%B) * F w) :=
    (((isCoprime_zero_left.mpr hu).of_isCoprime_of_dvd_left (dvd_zero B)).mul_right hv).mul_right (h.clean w h.anchor)
  have he : datum B V w z * Sheet.lift (F y) - datum B V w y * Sheet.lift (F z) =
      Sheet.lift (Polynomial.C (z-y) * (V%B) * F w) := by
    change Polynomial.C (algebraMap K L (z-w)) * Sheet.lift (V%B) * Sheet.lift (F y) -
      Polynomial.C (algebraMap K L (y-w)) * Sheet.lift (V%B) * Sheet.lift (F z) = _
    rw [← lift_C,← lift_C,← map_mul,← map_mul,← map_mul,← map_mul,← map_sub]
    congr 1
    rw [h.affine y,h.affine z,h.affine w,map_sub,map_sub,map_sub]
    ring
  rw [he]
  exact hc.map Sheet.lift
theorem wedge_prime (h : Input r g t B V F a w) (hne : z ≠ y)
    (he : wedge B V F w P z y = 0)
    (U : Root P (label z)) (T : Root P (label y))
    (W : Fraction (Sheet.lift B) U.Q) (W' : Fraction (Sheet.lift B) T.Q) :
    IsCoprime W.J W'.J := by
  have hn : Sheet.lift B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  apply W.prime W' hn (datum_pair h hne) (A := T.N * Sheet.lift (F z))
    (D := U.N * Sheet.lift (F y))
  apply mul_left_cancel₀ (mul_ne_zero U.r_ne T.r_ne)
  unfold wedge rawTip rawLead at he
  rw [← U.low,← T.low,← U.lead,← T.lead] at he
  linear_combination -he
theorem wedge_divisor (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hw : ∀ z ∈ t, ∀ y ∈ t, wedge B V F w P z y = 0)
    (hl : B.natDegree < Γ.card) (hm : ∀ z ∈ Γ, sample 0 (label z) (crown P) ≠ 0) :
    ∃ (z : K) (_ : z ∈ Γ) (W : Root P (label z)), Sheet.lift B ∣ W.Q := by
  have hn : Sheet.lift B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  let U : ∀ z : Γ, Root P (label z.val) :=
    fun z => Classical.choice (obtain_root (hm z.val z.property))
  let J : ∀ z : Γ, Fraction (Sheet.lift B) (U z).Q :=
    fun z => Classical.choice (Fraction.of_ne hn _)
  have hp : Pairwise fun z y : Γ => IsCoprime (J z).J (J y).J :=
    fun z y hne => wedge_prime h (fun e => hne (Subtype.ext e))
      (hw z.val (hΓ z.property) y.val (hΓ y.property)) (U z) (U y) (J z) (J y)
  obtain ⟨z,hz⟩ := Fraction.many J hn (by rw [lift_degree,Fintype.card_coe]; exact hl) hp
  exact ⟨z.val,z.property,U z,hz⟩
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFixed -/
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
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K}
variable {E : ℕ} {f : K → Polynomial L}
theorem Root.trace_cap {A : I → Frame} (W : Root P (label z))
    (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) :
    cnt q 4 ≤ W.R.natDegree := by
  have hs : ∑ i, (if 4 ≤ q i then 1 else 0) = cnt q 4 := by
    simp only [cnt,Finset.card_filter]
  rw [← hs]
  refine divisibility_bound ha W.r_ne _ ?_
  intro i
  split
  · rename_i hi
    rw [pow_one]
    exact W.trace₄ (A i) hu hv ((pow_dvd_pow _ hi).trans (hh.vanish i))
  · rw [pow_zero]
    exact one_dvd _
theorem fixed_cap (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hg : GridData (frame r B V F w) f Γ) (hh : Exact (frame r B V F w) P q)
    (he : degreeOf 3 P ≤ E) (hE : 2130706434 ≤ E)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hb : degreeOf 0 (slope P) = 3)
    (hw : ∀ z ∈ t, ∀ y ∈ t, wedge B V F w P z y = 0) :
    Γ.card ≤ 11*E ∨ cnt q 4 + B.natDegree ≤ ht P-4*d₀ := by
  let Δ := Γ.filter fun z => sample (f z) (label z) (crown P) = 0
  let Ω := Γ.filter fun z => ¬sample (f z) (label z) (crown P) = 0
  have hs : Δ ⊆ Γ := filter_subset ..
  have hsize : Δ.card + Ω.card = Γ.card := card_filter_add_card_filter_not _
  by_cases hm : B.natDegree < Ω.card
  · have hn (z : K) (hz : z ∈ Ω) : sample 0 (label z) (crown P) ≠ 0 := by
      rw [sample_fixed (crown_fixed hu) 0 (f z)]
      exact (mem_filter.mp hz).2
    obtain ⟨z,hz,W,hW⟩ := wedge_divisor h (Subset.trans (filter_subset ..) hΓ) hw hm hn
    have hd := Polynomial.natDegree_le_of_dvd hW W.q_ne
    rw [lift_degree] at hd
    exact Or.inr ((Nat.add_le_add (W.trace_cap hh hg.injective hu hv) hd).trans W.degQ)
  have hz : degreeOf 3 (crown P) ≤ E := (degreeOf_pderiv_le ..).trans
    ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans (by omega))))
  have hc := hg.values hs (crown_ne hb)
    (Nat.eq_zero_of_le_zero ((degree1 _).trans (crown_fixed hu).le))
    ((degree0 _).trans ((crown_fixed hu).le.trans (show 0 ≤ 2 by decide))) hz
    (by decide) (by decide) (fun _ h => (mem_filter.mp h).2)
  left
  have hc' := h.cap
  omega
theorem moving_cut {m n k x : ℕ}
    (hh : m+k+n ≤ d₀+B.natDegree+a+2*x)
    (he : 1476*(B.natDegree+a)+900*x ≤ 1476*74296 + 24*n + 48*k)
    (hn : n ≤ sites) (hk : k ≤ sites) :
    m*1476+n*1452+k*1428 ≤ 205367*1476 + 2052*min x 270125 := by
  unfold d₀ sites at *
  omega
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFlow -/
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
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
def velocity := W.N * W.Q.derivative - W.Q * W.N.derivative
def flow :=
  W.R^4 * (W.I₀ * W.velocity) - 6 * sample 0 z (erase P (negBias P))
theorem degree_velocity :
    (W.R^2 * W.velocity).natDegree ≤ d₀ + 2*(ht P-4*d₀) := by
  have hq := W.degQ
  have hn := W.degN
  have hs : W.velocity.natDegree ≤ W.N.natDegree + W.Q.natDegree := by
    refine (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left
        ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le ..)) _)
    · rw [add_comm]
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left
        ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le ..)) _)
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_pow]
  omega
theorem degree_flow (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1) :
    W.flow.natDegree ≤ 4*d₀ + 5*(ht P-4*d₀) := by
  have hh := quartic_ht hu
  refine (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
  · rw [show W.R^4 * (W.I₀ * W.velocity) = W.test * (W.R^2 * W.velocity) by
      unfold test; ring]
    refine Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add (W.degree_test hh) W.degree_velocity).trans ?_)
    omega
  · have he := (sample_degree (f := 0) (by simp) z _).trans
      (erase_ht P ((bias_degree (by decide) P).trans ((degree0 _).trans hu.le)) (bias_low hv)
        (neg_weight P (by unfold d₀ at *; omega)))
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [show (6:Polynomial L).natDegree = 0 by simp,zero_add]
    exact he
theorem approximate_velocity {u T : Polynomial L} {n : ℕ} (hd : T^(n+1) ∣ W.adjust u) :
    T^n ∣ W.velocity - W.Q^2 * u.derivative := by
  have h₁ := (pow_dvd_pow _ (Nat.le_succ n)).trans hd
  have h₂ := Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hd
  rw [Nat.add_sub_cancel] at h₂
  rw [show W.velocity - W.Q^2 * u.derivative =
      W.adjust u * W.Q.derivative - W.Q * (W.adjust u).derivative by
    unfold velocity adjust
    rw [Polynomial.derivative_add,Polynomial.derivative_mul]
    ring]
  exact dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)
theorem approximate_flow {u T : Polynomial L} {n : ℕ}
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hd : T^(n+1) ∣ W.adjust u)
    (hh : T^n ∣ sample u z P) :
    T^n ∣ W.I₀ * W.velocity - 6 * W.Q^4 * sample u z (negBias P) := by
  have hq : T^n ∣ W.I₀ - W.Q^2*(6*sample u z (slope P)) := by
    rw [W.moment_eq hu hv u,sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.le_succ n)).trans hd) _)
  have he : sample u z (negBias P) = u.derivative * sample u z (slope P) - sample u z P := by
    rw [negBias,map_sub,map_mul,show sample u z vVar = _ from insert_V u u.derivative z]
  rw [he]
  have hvel := dvd_mul_of_dvd_right (W.approximate_velocity hd) W.I₀
  have hm := dvd_mul_of_dvd_right hq (W.Q^2 * u.derivative)
  have hp := dvd_mul_of_dvd_right hh (6 * W.Q^4)
  convert dvd_add (dvd_add hvel hm) hp using 1
  ring
end Root
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFlowLocal -/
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
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
variable (A : Frame)
theorem flow_good {n r : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hg : W.Good A) (ht : xVar^n ∣ A.shift P)
    (hr : (Polynomial.X - Polynomial.C A.α)^r ∣ W.R) :
    (Polynomial.X - Polynomial.C A.α)^(n+4*r) ∣ W.flow := by
  let T := Polynomial.X - Polynomial.C A.α
  obtain ⟨u,hh,hd⟩ := W.right_lift A hg (show 1 ≤ n+4*r+1 by omega)
  have h₁ : T^(n+1) ∣ W.adjust u := (pow_dvd_pow _ (by omega)).trans hd
  have h₂ : T^(n+4*r) ∣ W.adjust u := (pow_dvd_pow _ (Nat.le_succ _)).trans hd
  have h₃ : T^(n+4*r) ∣ W.R^4 * (W.I₀ * W.velocity -
      6 * W.Q^4 * sample u z (negBias P)) := by
    rw [add_comm n,Nat.mul_comm 4,pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hr _)
      (W.approximate_flow hu hv h₁ (A.contact_at hh ht))
  have he := W.residual hu hv ((bias_degree (by decide) P).trans
    ((degree0 _).trans hu)) (bias_low hv) u
  have h₄ := dvd_mul_of_dvd_right ((dvd_mul_of_dvd_right h₂ _).trans he) 6
  unfold flow
  convert dvd_add h₃ h₄ using 1
  ring
theorem flow_bad {r : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hr : (Polynomial.X - Polynomial.C A.α)^r ∣ W.R) :
    (Polynomial.X - Polynomial.C A.α)^(4*r) ∣ W.flow := by
  refine dvd_sub (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_right (W.bias_bad A hu hv hr) _)
  rw [Nat.mul_comm,pow_mul]
  exact pow_dvd_pow_of_dvd hr _
theorem flow₃ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^3 ∣ A.shift P) :
    (Polynomial.X - Polynomial.C A.α)^3 ∣ W.flow := by
  by_cases hg : W.Good A
  · exact W.flow_good A (r := 0) hu hv hg ht (by rw [pow_zero]; exact one_dvd _)
  · have hr := W.irregular A hu hv (A.tip_dvd₃ hv ht) hg
    exact (pow_dvd_pow _ (show 3 ≤ 4*1 by decide)).trans (W.flow_bad A hu hv hr)
theorem flow₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^4 ∣ A.shift P) :
    (Polynomial.X - Polynomial.C A.α)^4 ∣ W.flow :=
  W.flow_bad A (r := 1) hu hv (by rw [pow_one]; exact W.trace₄ A hu hv ht)
theorem flow₅ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^5 ∣ A.shift P) :
    (Polynomial.X - Polynomial.C A.α)^8 ∣ W.flow := by
  by_cases hg : W.Good A
  · refine (pow_dvd_pow _ (show 8 ≤ 5+4*1 by decide)).trans
      (W.flow_good A hu hv hg ht ?_)
    rw [pow_one]
    exact W.trace₄ A hu hv ((pow_dvd_pow _ (by decide : 4 ≤ 5)).trans ht)
  · exact W.flow_bad A (r := 2) hu hv (W.irregular A hu hv (A.tip_dvd₅ hv ht) hg)
end Root
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFlowCount -/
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
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
def charge (n : ℕ) := (if 3 ≤ n then 3 else 0) + (if 4 ≤ n then 1 else 0) +
  (if 5 ≤ n then 4 else 0)
theorem charge_sum {ι : Type} [Fintype ι] (q : ι → ℕ) :
    ∑ i, charge (q i) = 3*(univ.filter fun i => 3 ≤ q i).card +
      (univ.filter fun i => 4 ≤ q i).card + 4*(univ.filter fun i => 5 ≤ q i).card := by
  simp only [charge,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm 3,mul_comm 4]
theorem flow_index {A : I → Frame} {q : I → ℕ}
    (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1)
    (hn : W.flow ≠ 0) :
    3*cnt q 3 + cnt q 4 + 4*cnt q 5 ≤ 4*d₀ + 5*(ht P-4*d₀) := by
  unfold cnt
  rw [← charge_sum]
  refine (divisibility_bound ha hn _ ?_).trans (W.degree_flow hu hv)
  intro i
  by_cases h₅ : 5 ≤ q i
  · have he : charge (q i) = 8 := by unfold charge; split_ifs <;> omega
    rw [he]
    exact W.flow₅ (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.vanish i))
  by_cases h₄ : 4 ≤ q i
  · have he : charge (q i) = 4 := by unfold charge; split_ifs <;> omega
    rw [he]
    exact W.flow₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
  by_cases h₃ : 3 ≤ q i
  · have he : charge (q i) = 3 := by unfold charge; split_ifs <;> omega
    rw [he]
    exact W.flow₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.vanish i))
  · have he : charge (q i) = 0 := by unfold charge; split_ifs <;> omega
    rw [he,pow_zero]
    exact one_dvd _
end Root
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisStrong -/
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
namespace Root
variable {P : Panel} {z : L} (W : Root P z)
theorem index_dvd (A : Frame) {n : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (ht : xVar^(n+1+1) ∣ A.shift P) (hr : (Polynomial.X - Polynomial.C A.α)^n ∣ W.R) :
    (Polynomial.X - Polynomial.C A.α)^n ∣ W.I₀ := by
  let u := Polynomial.C (A.c z)
  let T := Polynomial.X - Polynomial.C A.α
  have hh : A.hit u z := Polynomial.eval_C
  have hs : T^n ∣ sample u z (slope P) :=
    A.contact_at hh ((pow_dvd_pow _ (Nat.le_succ n)).trans (slope_contact A ht))
  have hm : T^n ∣ sample u z (mixed P) := A.contact_at hh (mixed_contact A hv ht)
  rw [W.identity hu hv u]
  exact dvd_add (dvd_sub
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm _) _)) (dvd_mul_of_dvd_left hr _)
theorem test_six (A : Frame) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hq : xVar^5 ∣ A.shift P) : (Polynomial.X - Polynomial.C A.α)^6 ∣ W.test := by
  have h₄ := (pow_dvd_pow _ (by decide : 4 ≤ 5)).trans hq
  by_cases hg : W.Good A
  · rw [show 6 = 2 + 4 by decide,pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (W.trace₄ A hu hv h₄) _)
      (W.contact A hg (by decide : 1 ≤ 4) hu hv hq)
  · have hr := W.irregular A hu hv (A.tip_dvd₅ hv hq) hg
    rw [show 6 = 2*2 + 2 by decide,pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hr _) (W.index_dvd A hu hv h₄ hr)
def stars (n : ℕ) := (if 3 ≤ n then 2 else 0) + (if 4 ≤ n then 1 else 0) +
  (if 5 ≤ n then 3 else 0)
theorem star_sum {ι : Type} [Fintype ι] (q : ι → ℕ) :
    ∑ i, stars (q i) = 2*(univ.filter fun i => 3 ≤ q i).card +
      (univ.filter fun i => 4 ≤ q i).card + 3*(univ.filter fun i => 5 ≤ q i).card := by
  simp only [stars,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm 2,mul_comm 3]
theorem strong_index {A : I → Frame} {q : I → ℕ}
    (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1) (hi : W.I₀ ≠ 0) :
    2*cnt q 3 + cnt q 4 + 3*cnt q 5 ≤ 3*d₀ + 3*(ht P-4*d₀) := by
  unfold cnt
  rw [← star_sum]
  refine (divisibility_bound ha (W.test_ne hi) _ ?_).trans (W.degree_test (quartic_ht hu))
  intro i
  by_cases h₅ : 5 ≤ q i
  · have he : stars (q i) = 6 := by unfold stars; split_ifs <;> omega
    rw [he]
    exact W.test_six (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.vanish i))
  by_cases h₄ : 4 ≤ q i
  · have he : stars (q i) = 3 := by unfold stars; split_ifs <;> omega
    rw [he]
    exact W.test₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
  by_cases h₃ : 3 ≤ q i
  · have he : stars (q i) = 2 := by unfold stars; split_ifs <;> omega
    rw [he]
    exact W.test₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.vanish i))
  · have he : stars (q i) = 0 := by unfold stars; split_ifs <;> omega
    rw [he,pow_zero]
    exact one_dvd _
end Root
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisForcedPlan -/
section
set_option maxHeartbeats 4600000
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
namespace Forced
open Plate
def rack : Plate := ⟨129,30,93,66,122,180,5902,262144,3565,255440,3345,232190,101711,209684,94550,2295,2265,192950⟩
def extra (d : Plate) :=
  area (d.B-4) (d.w-1) (d.m+d.u-4) + d.v + d.y = d.F+d.p+d.c ∧
    d.f+d.e+d.F+d.p+d.c ≤ 10000000
def account (d : Plate) (r a b k x h : ℕ) : Prop :=
  d.s*(d.total b+d₀*d.H) + r*(d.c*h + a*d.v + b*d.y + k*d.c) + 1000000 ≤
  d.s*(d.C*h) + r*(d.small b + b*d.c + d₀*d.t + d.c*(4*d₀+x))
def fits (d : Plate) : Prop :=
  ∀ (a b k x h : ℕ), d.lo ≤ b → b ≤ d.hi → k ≤ b → a ≤ sites →
    b ≤ x → x ≤ 43693 + 2*b → 2*a+b+3*k ≤ 3*d₀+3*x →
    d.m*target+d.u*b ≤ h+d.u*d.μ →
    d₀*d.B+x ≤ h ∧ account d d.s a b k x h ∧ account d (d.s-1) a b k x h
theorem rack_safe : rack.Safe := by unfold Plate.Safe; decide +kernel
theorem rack_match : rack.Match := by unfold Plate.Match; decide +kernel
theorem rack_extra : extra rack := by unfold extra; decide +kernel
theorem rack_fits : fits rack := by
  simp only [fits,account,Plate.total,Plate.small,sites,d₀,target,rack]
  intro a b k x h hlo hhi hk ha hb hx hc hh
  omega
end Forced
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisForcedFee -/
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
namespace Forced
open Plate
variable (d : Plate)
def bump (q : I → ℕ) (i : I) := q i+1
theorem bump_eq (q : I → ℕ) : cnt (bump q) 5 = cnt q 4 := by
  simp only [cnt,bump,show 5 = 4+1 by decide,Nat.add_le_add_iff_right]
theorem low (hm : d.Match) (he : extra d) {i : ℕ} (hi : i ≤ 5) :
    d.F + (if 4 ≤ i then d.p else 0) + (if 4 ≤ i then d.c else 0) ≤
      area (d.B-4) (d.w-1) (d.m + (if 4 ≤ i then d.u else 0) - i) +
      (if 3 ≤ i then d.v else 0) + (if 4 ≤ i then d.y else 0) +
      (if 5 ≤ i then d.c else 0) := by
  have hs := d.sub_at hm hi
  by_cases hh : i < 4
  · simpa only [ite_eq_right (show ¬4 ≤ i by omega),ite_eq_right (show ¬5 ≤ i by omega),
      Nat.add_zero] using hs
  rcases show i = 4 ∨ i = 5 by omega with rfl|rfl
  · simpa using he.1.ge
  · simpa using Nat.add_le_add_right hs d.c
theorem top (hs : d.Safe) (hm : d.Match) (he : extra d) {i : ℕ} (hi : i ≤ 5) :
    area d.B d.w (d.m + if 4 ≤ i then d.u else 0) +
      area (d.B-4) (d.w-1) (d.m + (if 4 ≤ i then d.u else 0) - i) ≤ 10000000 := by
  by_cases hh : i = 4
  · subst i
    simp only [le_refl,ite_true,hm.2.2.2.2.2.1]
    unfold extra at he
    omega
  simpa only [show (4 ≤ i) = (5 ≤ i) by apply propext; omega] using d.max_at hs hm hi
theorem total_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = 262144) (hs : d.Safe) (hm : d.Match) (he : extra d) {q : ι → ℕ} (hq : ∀ i, q i ≤ 5) :
    (∑ i, area d.B d.w (d.m + if 4 ≤ q i then d.u else 0)) +
    (∑ i, area (d.B-4) (d.w-1) (d.m + (if 4 ≤ q i then d.u else 0) - q i)) ≤
      262144 * 10000000 := by
  rw [← hi]
  exact sum_abstract _ _ (fun i => top d hs hm he (hq i))
theorem total_bound (hs : d.Safe) (hm : d.Match) (he : extra d) {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    (d.plan (bump q)).fullFee + (d.plan (bump q)).subFee q ≤ 262144*10000000 := by
  simp only [Scheme.fullFee,Scheme.subFee,plan,boost,bump,show 5 = 4+1 by decide,Nat.add_le_add_iff_right]
  exact total_generic d (by rw [IRSProfile.card_index]) hs hm he hq
theorem slim_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = sites) (hm : d.Match) (he : extra d) {q : ι → ℕ}
    (hq : ∀ i, q i ≤ 5) :
    sites*d.F + (univ.filter fun i => 4 ≤ q i).card * d.p +
      (univ.filter fun i => 4 ≤ q i).card * d.c ≤
      (∑ i, area (d.B-4) (d.w-1) (d.m + (if 4 ≤ q i then d.u else 0) - q i)) +
      (univ.filter fun i => 3 ≤ q i).card * d.v +
      (univ.filter fun i => 4 ≤ q i).card * d.y + (univ.filter fun i => 5 ≤ q i).card * d.c := by
  have hh := sum_le_sum (s := univ) fun i _ => low d hm he (hq i)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_univ] at hh
  rw [hi] at hh
  exact hh
theorem slim (hm : d.Match) (he : extra d) {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    d.small (cnt q 4) + cnt q 4*d.c ≤ (d.plan (bump q)).subFee q + cnt q 3*d.v + cnt q 4*d.y + cnt q 5*d.c := by
  simp only [small,cnt,Scheme.subFee,plan,boost,bump,show 5 = 4+1 by decide,Nat.add_le_add_iff_right]
  exact slim_generic d (by rw [IRSProfile.card_index]) hm he hq
end Forced
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisForcedCheck -/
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
namespace Forced
open Plate
variable (d : Plate)
theorem main (hs : d.Safe) (hm : d.Match) (he : extra d)
    {q : I → ℕ} (hq : ∀ i, q i ≤ 5) {H x h r : ℕ}
    (hd : d₀*d.B+x ≤ h) (hh : 4*d₀+x ≤ H)
    (hb : account d r (cnt q 3) (cnt q 4) (cnt q 5) x h) :
    d.s*(d.plan (bump q)).fullFee + r*layers (d.B-4) (d.w-1) (h-H) + 1000000 ≤
    d.s*layers d.B d.w h + r*(d.plan (bump q)).subFee q := by
  have hc := cut hs.1 hs.2.2.1 hd (Nat.zero_le d₀) hh
  rw [hm.2.2.1,hm.2.2.2.1] at hc
  have hl := linear (w := d.w) ((Nat.le_add_right _ _).trans hd)
  rw [hm.1,hm.2.1] at hl
  have hm' := slim d hm he hq
  rw [d.fee hm,bump_eq]
  simp only [Nat.mul_zero,Nat.add_zero] at hc
  unfold account at hb
  linarith only [hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
    congrArg (d.s * ·) hl]
theorem cut_x {a b k H : ℕ} (ha : a ≤ sites) (hk : k ≤ b) (hb : b ≤ H)
    (hi : 2*a+b+3*k ≤ 3*d₀+3*H) :
    ∃ x, x ≤ H ∧ b ≤ x ∧ x ≤ 43693+2*b ∧ 2*a+b+3*k ≤ 3*d₀+3*x := by
  refine ⟨min H (43693+2*b),?_⟩
  unfold sites d₀ at *
  omega
theorem budget {q : I → ℕ} {E e H : ℕ} (hs : d.Safe) (hm : d.Match) (he : extra d)
    (hv : fits d) (hq : ∀ i, q i ≤ 5) (hl : d.lo ≤ cnt q 4) (hh : cnt q 4 ≤ d.hi)
    (hE : 2130706434 ≤ E) (he' : e ≤ E) (hH : 4*d₀ ≤ H)
    (ha : 2*cnt q 3+cnt q 4+3*cnt q 5 ≤ 3*d₀+3*(H-4*d₀))
    (hb : cnt q 4 ≤ H-4*d₀) :
    let h := d.depth (cnt q 4)
    (d.s*E-e)*layers (d.B-4) (d.w-1) (h-H) + (d.s*E+d.B)*(d.plan (bump q)).fullFee <
      d.s*E*layers d.B d.w h + (d.s*E-e-d.B)*(d.plan (bump q)).subFee q := by
  have hk : cnt q 5 ≤ cnt q 4 :=
    card_le_card fun i hil => mem_filter.mpr ⟨mem_univ _,
      (show 4 ≤ 5 by decide).trans (mem_filter.mp hil).2⟩
  obtain ⟨x,hx,hb',hc,ha'⟩ := cut_x (cnt_le ..) hk hb ha
  have hh' : 4*d₀+x ≤ H := by omega
  have hh'' : d.m*target+d.u*cnt q 4 ≤ d.depth (cnt q 4)+d.u*d.μ := by
    unfold Plate.depth
    rw [Nat.mul_sub,Nat.add_assoc]
    exact Nat.add_le_add_left (rebate _ _) _
  obtain ⟨hd,h₁,h₂⟩ := hv _ _ _ _ _ hl hh hk (cnt_le ..) hb' hc ha' hh''
  exact combine hs.2.2.2.1 hE he' hs.2.1 (total_bound d hs hm he hq)
    (main d hs hm he hq hd hh' h₁) (main d hs hm he hq hd hh' h₂)
end Forced
end Axis
end Pressure
end Quartz71
end
end
end Twice
