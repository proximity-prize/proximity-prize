import ProximityPrize.SubmissionLower.QuadFinePack
import ProximityPrize.SubmissionLower.QuadFineDivide
import ProximityPrize.SubmissionLower.QuadEulerGrid
import ProximityPrize.SubmissionLower.QuadReliefGrade
import ProximityPrize.SubmissionLower.QuadThinTags
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import ProximityPrize.SubmissionLower.QuadArrowRow
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.GCDMonoid.Basic
import ProximityPrize.SubmissionLower.QuadArrowDPair
import Mathlib.Algebra.Polynomial.Bivariate
import ProximityPrize.SubmissionLower.QuadPoleCancel
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
section
variable {k K : Type} [Field k] [Field K]
    {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
    {ι : k →+* K} {ξ y s α : K}
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
section
open MvPolynomial
private theorem side_top (P : Form k) :
    degreeOf 2 (Rank.side P) ≤ degreeOf 2 P + 1 := by
  have d (j : Fin 4) : degreeOf 2 (pderiv j P) ≤ degreeOf 2 P := by
    apply degreeOf_le_iff.mpr
    intro m hm
    have h := MvPolynomial.mem_support_iff.mp hm
    rw [coeff_pderiv] at h
    have h' := monomial_le_degreeOf 2 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h))
    rw [Finsupp.add_apply] at h'
    omega
  apply (degreeOf_add_le ..).trans
  apply max_le ((d 0).trans (by omega))
  refine (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_X_self]
  have := d 1
  omega
end

private theorem derivative_three [CharP K 2130706433] {V : K[X]} (h : V.natDegree = 3) :
    V.derivative.natDegree = 2 := by
  have hv : V.coeff 3≠0 := by
    rw [←h,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun e => by simp [e] at h)
  have hc : (2:K)+1 ≠ 0 := by
    have hn : (↑(3:ℕ):K) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff K 2130706433]
      decide
    norm_num at hn ⊢; exact hn
  refine le_antisymm ((natDegree_derivative_le _).trans (by omega))
    (le_natDegree_of_ne_zero ?_)
  rw [coeff_derivative]
  exact mul_ne_zero hv hc

theorem Ticket.cubic_W [CharP K 2130706433] (p : Ticket ι ξ y s α P Q H)
    (hP : MvPolynomial.degreeOf 2 P≤3) (hQ : MvPolynomial.degreeOf 2 Q=0)
    (hc : (curve ι ξ y 0 s P).natDegree=3) :
    p.point.W.natDegree=5 := by
  let ω := curve ι ξ y 0 s
  have hp : (ω (Rank.side P)).natDegree ≤ 4 :=
    (curve_width ..).trans ((side_top _).trans (by omega))
  have hq : (ω (Rank.side Q)).natDegree ≤ 1 :=
    (curve_width ..).trans ((side_top _).trans (by omega))
  have h₁ : (ω P * ω (MvPolynomial.pderiv 2 P)).natDegree = 5 := by
    rw [show ω (MvPolynomial.pderiv 2 P) = (ω P).derivative from curve_diff ..,
      natDegree_mul,derivative_three hc,hc]
    · exact fun h => by change (ω P).natDegree=3 at hc; simp [h] at hc
    · have := derivative_three hc
      exact fun h => by change (ω P).derivative.natDegree=2 at this; simp [h] at this
  have h₂ : (ω P * ω (Rank.side Q)).natDegree ≤ 4 :=
    (natDegree_mul_le ..).trans (Nat.add_le_add hc.le hq)
  have h₃ : (ω Q * ω (Rank.side P)).natDegree ≤ 4 := by
    rw [show ω Q=C α from p.chart]
    exact (natDegree_C_mul_le ..).trans hp
  have ht : (ω (pulse P Q)).natDegree=5 := by
    rw [pulse,map_sub,map_add,map_mul,map_mul,map_mul,
      natDegree_sub_eq_left_of_natDegree_lt,
      natDegree_add_eq_right_of_natDegree_lt (h₃.trans_lt (by omega))]
    · exact h₁
    rw [natDegree_add_eq_right_of_natDegree_lt (h₃.trans_lt (by omega))]
    omega
  change (C α⁻¹^3*ω (Ray.chartJetFull P Q)).natDegree=5
  rw [pulse_eq _ hQ,map_mul,show ω Q=C α from p.chart,←map_pow,
    natDegree_C_mul (pow_ne_zero 3 (inv_ne_zero p.nq)), natDegree_C_mul p.nq,ht]

theorem cubic_E {c : Coef K[X]} (h : Low c) (p : Point c) (he : c.e≠0)
    (hV : p.V.natDegree = 3) (hW : p.W.natDegree = 5) : c.E.natDegree=1 := by
  obtain ⟨⟨he',hp,hq,hr,hs,ht,hl⟩,hE⟩ := h
  have hv : p.V ≠ 0 := fun e => by simp [e] at hV
  have hw : p.W ≠ 0 := fun e => by simp [e] at hW
  have h₀ : (c.e*p.V^2).natDegree=6 := by
    rw [natDegree_mul he (pow_ne_zero _ hv),natDegree_pow,hV]
    omega
  have h₁ : (c.p*p.V).natDegree≤5 := (natDegree_mul_le ..).trans (by omega)
  have hz : (c.Z p.V).natDegree=6 := by
    rw [Coef.Z,natDegree_add_eq_left_of_natDegree_lt,
      natDegree_add_eq_left_of_natDegree_lt (h₁.trans_lt (by omega))]
    · exact h₀
    rw [natDegree_add_eq_left_of_natDegree_lt (h₁.trans_lt (by omega))]
    omega
  have hz' : c.Z p.V≠0 := fun e => by simp [e] at hz
  have hmain : (c.Z p.V*p.W).natDegree=11 := by
    rw [natDegree_mul hz' hw,hz,hW]
  have hr' : (c.r*p.V^3).natDegree≤10 :=
    (natDegree_mul_le ..).trans (by rw [natDegree_pow,hV];omega)
  have hs' : (c.s*p.V^2).natDegree≤10 :=
    (natDegree_mul_le ..).trans (by rw [natDegree_pow,hV];omega)
  have ht' : (c.t*p.V).natDegree≤10 := (natDegree_mul_le ..).trans (by omega)
  have hrest : (c.r*p.V^3+c.s*p.V^2+c.t*p.V+c.l).natDegree ≤ 10 :=
    (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
      (max_le ((natDegree_add_le ..).trans (max_le hr' hs')) ht')) (by omega))
  by_contra hh
  have hE' : (c.E*p.W^2).natDegree≤10 :=
    (natDegree_mul_le ..).trans (by rw [natDegree_pow,hW];omega)
  have hh' := congrArg natDegree p.honest
  rw [Coef.R,natDegree_zero,natDegree_add_eq_left_of_natDegree_lt,
    natDegree_add_eq_right_of_natDegree_lt (hE'.trans_lt (by omega))] at hh'
  · omega
  rw [natDegree_add_eq_right_of_natDegree_lt (hE'.trans_lt (by omega))]
  omega
end
section
open MvPolynomial (degreeOf eval₂Hom)
variable {k K : Type} [Field k] [Field K]
    {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
    {ι : k →+* K} {ξ y s x : K} {σ : k →+* k} {τ : K →+* K}
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
theorem Clash.cubic_order {c : Coef K[X]} {r : Roots c} {p q : Point c} {d : K}
    (f : Clash r p q τ d x) (hd : d≠0) (he : c.E.map τ = C d*c.E)
    (hE : c.E.natDegree=1) (hb : c.E∣f.B) (hp : p.N.natDegree=3) :
    f.A.natDegree=1 ∧ f.A'.natDegree=1 ∧ f.B.natDegree=3 := by
  have hi := f.nonzero.2
  have hB : 2≤f.B.natDegree := by
    by_contra! h
    obtain ⟨L,hL⟩ := hb
    have hu := show c.E*L ≠ 0 from hL ▸ hi
    have hl := right_ne_zero_of_mul hu
    rw [hL,natDegree_mul (left_ne_zero_of_mul hu) hl] at h
    have h₀ := eq_C_of_natDegree_eq_zero (show L.natDegree=0 by omega)
    let b := L.coeff 0
    have hb₀ : b≠0 := by
      intro hx
      exact hl (h₀.trans (by rw [show L.coeff 0=0 from hx,map_zero]))
    have h₁ : f.B=c.E*C b := by rw [hL];exact congrArg _ h₀
    have hh := congrArg (Polynomial.map τ) h₁
    rw [f.shiftB,Polynomial.map_mul,Polynomial.map_C,he] at hh
    apply f.altB
    refine ⟨(d^2)⁻¹*d*τ b*b⁻¹,?_⟩
    have hu₁ : C (d^2)⁻¹*C (d^2)=1 := by rw [←map_mul,inv_mul_cancel₀ (pow_ne_zero 2 hd),map_one]
    have hu₂ : C b⁻¹*C b=1 := by rw [←map_mul,inv_mul_cancel₀ hb₀,map_one]
    calc
      f.B' = C (d^2)⁻¹*(C (d^2)*f.B')*(C b⁻¹*C b) := by rw [hu₂,mul_one,←mul_assoc,hu₁,one_mul]
      _ = _ := by rw [hh,h₁,map_mul,map_mul,map_mul];ring
  obtain ⟨ha,_,hs⟩ := f.order
  have hdN : 3 ≤ max (max r.D.natDegree f.A.natDegree) f.B.natDegree := by
    rw [←hp,f.left.2.1]
    exact (natDegree_add_le ..).trans (max_le_max_right f.B.natDegree (natDegree_add_le ..))
  have := r.dw
  have := f.degA
  omega

local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ι₀" => (algebraMap K[X] L)
local notation "D₀" => (Label.strand ι ξ y 0 Q)
local notation "c₀" => (coef H (curve ι ξ y 0 0))

theorem Contest.cubic_sides [CharP K 2130706433] (c : Contest ι ξ y s x σ τ P Q H)
    (hP : degreeOf 2 P≤3) (hc : (curve ι ξ y 0 s P).natDegree=3) :
    c.f.A.natDegree=1 ∧ c.f.A'.natDegree=1 ∧ c.f.B.natDegree=3 := by
  have hne : (c₀).e ≠0 := by
    intro h
    apply c.he
    have heq : curve ι ξ y 0 s (part H 2 1)=0 := by rw [curve_part ι ξ y 0 s 0]; exact h
    rw [←add_zero c.v,←curve_eval,heq,eval_zero]
  have hlow := low_curve ι ξ y 0 0 c.p.weight
  have hv : c.p.point.V.natDegree=3 := by
    change (Polynomial.C c.α⁻¹*curve ι ξ y 0 s P).natDegree=3
    rw [natDegree_C_mul (inv_ne_zero c.p.nq),hc]
  have hN₀ : c.p.point.N.natDegree=3 := by
    rw [Point.N,natDegree_mul (pow_ne_zero _ hne) (show c.p.point.V≠0 from fun h => by simp [h] at hv),
      natDegree_pow,Nat.eq_zero_of_le_zero hlow.he,hv]
  have hE := cubic_E hlow c.p.point hne hv (c.p.cubic_W hP c.hq hc)
  apply c.f.cubic_order c.hd (congrArg Coef.E c.hc) hE _ hN₀
  let V := C (ι₀ D₀)⁻¹*generic ι ξ y P
  let W := C (ι₀ D₀)⁻¹^3*generic ι ξ y (Ray.chartJetFull P Q)
  have hN : goldN ι ξ y P Q H = c.r.D.map cc + c.f.A.map cc * C c.l + c.f.B.map cc * C c.l⁻¹ :=
    c.rep.1.1
  have hY : goldY ι ξ y P Q H =
      (goldN ι ξ y P Q H - c.r.w.map cc)*(c.f.A.map cc * C c.l - c.f.B.map cc * C c.l⁻¹) :=
    c.rep.1.2
  have hv' : goldN ι ξ y P Q H = (c₀).e.map cc^2*V := rfl
  have hw : goldY ι ξ y P Q H =
      (c₀).e.map cc^3*(2*(c₀).E.map cc*W+((c₀).e.map cc*V^2+(c₀).p.map cc*V+(c₀).q.map cc)) := rfl
  exact linear_factor c.rep.2.2.2.1 hN hY hv' hw hE

theorem Contest.packed_sides [CharP K 2130706433] {m : Form k →+* K}
    (c : Contest (m.comp MvPolynomial.C) (m (MvPolynomial.X 0)) (m (MvPolynomial.X 1))
      (m (MvPolynomial.X 2)) x σ τ P Q H)
    (hm : Function.Injective m) (hP : degreeOf 2 P≤3) (hc : (pack 2 P).coeff 3 ≠0) :
    c.f.A.natDegree=1 ∧ c.f.A'.natDegree=1 ∧ c.f.B.natDegree=3 := by
  apply c.cubic_sides hP
  have he : (mapRingHom m).comp (pack 2)=curve (m.comp MvPolynomial.C)
      (m (MvPolynomial.X 0)) (m (MvPolynomial.X 1)) 0 (m (MvPolynomial.X 2)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [pack,curve]
    intro j;fin_cases j <;> simp [pack,curve]
  apply le_antisymm ((curve_width ..).trans hP)
  apply le_natDegree_of_ne_zero
  rw [←he]
  change ((pack 2 P).map m).coeff 3≠0
  rw [coeff_map]
  exact fun h => hc (hm (h.trans (map_zero m).symm))
end
end Aster71.Plane.QuadTaylor.Singular.Fine
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.LabelLog
section
open Polynomial UniqueFactorizationMonoid
variable {F : Type} [Field F]
variable {p q z u w p₀ q₀ : F[X]} {a d e f b r t : F}
set_option maxHeartbeats 1500000
theorem sq_add {x y : F[X]} (h : q ∣ x^2) (k : q ∣ y^2) : q ∣ (x+y)^2 := by
  have hxy : q ∣ x*y := by
    apply (pow_dvd_pow_iff_dvd (n := 2) (by decide)).mp
    rw [pow_two q, mul_pow]
    exact mul_dvd_mul h k
  rw [add_sq, mul_assoc 2]
  exact dvd_add (dvd_add h (dvd_mul_of_dvd_right hxy _)) k

private theorem sq_sub {x y : F[X]} (h : q ∣ x^2) (k : q ∣ y^2) : q ∣ (x-y)^2 := by
  rw [sub_eq_add_neg]
  exact sq_add h (by rwa [neg_sq])

theorem sq_mul {x : F[X]} (y : F[X]) (h : q ∣ x^2) : q ∣ (y*x)^2 := by
  rw [mul_pow]
  exact dvd_mul_of_dvd_right h _

private theorem sq_cancel {x y : F[X]} (hc : IsCoprime q y) (h : q ∣ (y*x)^2) : q ∣ x^2 := by
  rw [mul_pow] at h
  exact hc.pow_right.dvd_of_dvd_mul_left h

private theorem sq_base (h : z^2 = C d*p*q + C a*q^2) : q ∣ z^2 := by
  rw [h]
  exact dvd_add (dvd_mul_left ..) (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)

theorem sq_derivative (hc : IsCoprime q p) (hd : d ≠ 0)
    (h : z^2 = C d*p*q + C a*q^2) : q ∣ q.derivative^2 := by
  have h₁ := congrArg derivative h
  simp only [pow_two,derivative_mul,derivative_add,derivative_C,zero_mul,zero_add] at h₁
  have h₂ : C d*p*q.derivative =
      (2*z.derivative)*z - (C d*p.derivative + 2*C a*q.derivative)*q := by
    linear_combination -h₁
  apply sq_cancel ((isCoprime_mul_unit_left_right ((isUnit_iff_ne_zero.mpr hd).map C) q p).mpr hc)
  rw [h₂]
  exact sq_sub (sq_mul _ (sq_base h)) (sq_mul _ (dvd_pow_self _ (by decide)))

theorem finite (hc : IsCoprime q p) (hq : q ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (h₀ : q ∣ q₀^2) (hZ : z^2 = C d*p*q + C a*q^2)
    (hY : C e*p*u = (p-q*C r)*z + C e*p*q₀ - (C e*p₀+C f*p+C b*q)*q)
    (hW : z*w = q*(C d^2*u+C t*q)) : q ∣ w := by
  have hu : q ∣ u^2 := by
    apply sq_cancel ((isCoprime_mul_unit_left_right ((isUnit_iff_ne_zero.mpr he).map C) q p).mpr hc)
    rw [hY]
    exact sq_sub (sq_add (sq_mul _ (sq_base hZ)) (sq_mul _ h₀))
      (sq_mul _ (dvd_pow_self _ (by decide)))
  have h₂ : q^2 ∣ (C d*p+C a*q) * w^2 := by
    apply (mul_dvd_mul_iff_left hq).mp
    rw [←mul_assoc, show q*(C d*p+C a*q) = z^2 by rw [hZ]; ring, ←mul_pow, hW, mul_pow,
      mul_comm q]
    exact mul_dvd_mul dvd_rfl (sq_add (sq_mul _ hu) (sq_mul _ (dvd_pow_self _ (by decide))))
  have hp : IsCoprime q (C d*p) :=
    (isCoprime_mul_unit_left_right ((isUnit_iff_ne_zero.mpr hd).map C) q p).mpr hc
  exact (pow_dvd_pow_iff_dvd (n := 2) (by decide)).mp
    ((hp.add_mul_right_right (C a)).pow_left.dvd_of_dvd_mul_left h₂)

end
section
open Polynomial
variable {F : Type} [Field F]
variable {p q z u w p₀ q₀ : F[X]} {a d e f b r t : F}
set_option maxHeartbeats 1500000
private theorem at_infinity (he : e ≠ 0)
    (hp₀ : p₀.natDegree ≤ p.natDegree) (hq₀ : q₀.natDegree ≤ q.natDegree)
    (hw : w.natDegree ≤ z.natDegree)
    (hZ : z^2 = C d*p*q + C a*q^2)
    (hY : C e*p*u = (p-q*C r)*z + C e*p*q₀ - (C e*p₀+C f*p+C b*q)*q)
    (hW : z*w = q*(C d^2*u+C t*q)) : w.natDegree ≤ q.natDegree := by
  by_contra! h
  have hz := h.trans_le hw
  have hzp : z.natDegree ≤ p.natDegree := by
    have ht := natDegree_add_le (C d*p*q) (C a*q^2)
    rw [←hZ,natDegree_pow] at ht
    have h₁ := (natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_C_mul_le d p) (le_refl q.natDegree)))
    have h₂ := natDegree_C_mul_le a (q^2)
    rw [natDegree_pow] at h₂
    omega
  have hq := hz.le.trans hzp
  have hu : u.natDegree ≤ z.natDegree := by
    by_cases hu : u = 0
    · simp [hu]
    have hp : p ≠ 0 := by intro he; rw [he,natDegree_zero] at hzp; omega
    have h₁ : ((p-q*C r)*z).natDegree ≤ p.natDegree + z.natDegree := by
      refine natDegree_mul_le.trans (Nat.add_le_add ?_ le_rfl)
      exact (natDegree_sub_le ..).trans (max_le le_rfl ((natDegree_mul_C_le ..).trans hq))
    have h₂ : (C e*p*q₀).natDegree ≤ p.natDegree + z.natDegree :=
      natDegree_mul_le.trans (Nat.add_le_add (natDegree_C_mul_le ..) (hq₀.trans hz.le))
    have h₃ : ((C e*p₀+C f*p+C b*q)*q).natDegree ≤ p.natDegree + z.natDegree := by
      refine natDegree_mul_le.trans (Nat.add_le_add ?_ hz.le)
      refine (natDegree_add_le ..).trans (max_le ?_ ((natDegree_C_mul_le ..).trans hq))
      exact (natDegree_add_le ..).trans
        (max_le ((natDegree_C_mul_le ..).trans hp₀) (natDegree_C_mul_le ..))
    have hh : (C e*p*u).natDegree ≤ p.natDegree + z.natDegree := by
      rw [hY]
      exact (natDegree_sub_le ..).trans
        (max_le ((natDegree_add_le ..).trans (max_le h₁ h₂)) h₃)
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr he) hp) hu,natDegree_C_mul he] at hh
    omega
  have hZ' : z ≠ 0 := by intro he; simp [he] at hz
  have hW' : w ≠ 0 := by intro he; simp [he] at h
  have hh : (z*w).natDegree ≤ q.natDegree + z.natDegree := by
    rw [hW,←map_pow]
    refine natDegree_mul_le.trans (Nat.add_le_add le_rfl ?_)
    exact (natDegree_add_le ..).trans
      (max_le ((natDegree_C_mul_le ..).trans hu) ((natDegree_C_mul_le ..).trans hz.le))
  rw [natDegree_mul hZ' hW'] at hh
  omega

theorem constant (hc : IsCoprime q p) (hq : q ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (h₀ : q ∣ q₀^2)
    (hp₀ : p₀.natDegree ≤ p.natDegree) (hq₀ : q₀.natDegree ≤ q.natDegree)
    (hw : w.natDegree ≤ z.natDegree)
    (hZ : z^2 = C d*p*q + C a*q^2)
    (hY : C e*p*u = (p-q*C r)*z + C e*p*q₀ - (C e*p₀+C f*p+C b*q)*q)
    (hW : z*w = q*(C d^2*u+C t*q)) : ∃ c : F, w = C c * q := by
  have h := at_infinity he hp₀ hq₀ hw hZ hY hW
  obtain ⟨v,hv⟩ := finite hc hq hd he h₀ hZ hY hW
  have hn : v.natDegree = 0 := by
    by_cases h' : v = 0
    · simp [h']
    rw [hv,natDegree_mul hq h'] at h
    omega
  exact ⟨v.coeff 0,by rw [hv,←eq_C_of_natDegree_eq_zero hn,mul_comm]⟩

end
section
open MvPolynomial Arrow
open scoped Polynomial
variable {k K : Type} [Field k] [Field K]
local notation "Λ₀" => MvPolynomial (Fin 4) k
variable {m : MvPolynomial (Fin 4) k →+* K} {G Q H : MvPolynomial (Fin 4) k}
set_option maxHeartbeats 1500000
theorem inj_row (hm : Function.Injective m) (i : Fin 4) :
    Function.Injective (Arrow.row m i) := by
  have h : (Polynomial.evalRingHom (m («X» i))).comp (Arrow.row m i) = m := by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [Arrow.row]
    intro j
    by_cases hj : j = i <;> simp [Arrow.row,hj]
  rw [← h] at hm
  intro x y he
  apply hm
  rw [RingHom.comp_apply,RingHom.comp_apply,he]

private theorem derive_row (m : Λ₀ →+* K) (Q : Λ₀) :
    Arrow.row m 3 (pderiv 3 Q) = (Arrow.row m 3 Q).derivative := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [Arrow.row]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P i hp =>
    have hi : Arrow.row m 3 (pderiv 3 («X» i : Λ₀)) = (Arrow.row m 3 («X» i : Λ₀)).derivative := by
      by_cases h : i=3
      · subst i; simp [Arrow.row]
      · simp [pderiv_X_of_ne h,Arrow.row,h]
    rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,Polynomial.derivative_mul,hp,hi]

private theorem factor_bound {F : Λ₀} (hG : G ≠ 0) (hf : F ∣ G) :
    degreeOf 3 F ≤ degreeOf 3 G := by
  obtain ⟨H,rfl⟩ := hf
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hG) (right_ne_zero_of_mul hG)]
  exact Nat.le_add_right ..

variable [CharP K 2130706433]

private theorem derivative_unit {f : Polynomial K} (hf : f ≠ 0)
    (hd : f.natDegree ≤ 359) (h : f ∣ f.derivative) : IsUnit f := by
  have hz := Polynomial.eq_zero_of_dvd_of_degree_lt h (Polynomial.degree_derivative_lt hf)
  have hn : f.natDegree = 0 := by
    by_contra hn
    obtain ⟨n,h₁⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have he := congrArg (fun g : Polynomial K => g.coeff n) hz
    rw [Polynomial.coeff_derivative,Polynomial.coeff_zero,←Nat.cast_succ,←h₁,show n+1 = f.natDegree from h₁.symm,
      Polynomial.coeff_natDegree] at he
    have hp := Nat.pos_of_ne_zero hn
    have hh := (mul_eq_zero.mp he).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hf)
    have hle := Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff K 2130706433 _).mp hh)
    omega
  have he := Polynomial.eq_C_of_natDegree_eq_zero hn
  rw [he] at hf ⊢
  exact (isUnit_iff_ne_zero.mpr (Polynomial.C_ne_zero.mp hf)).map Polynomial.C

private theorem transfer (hm : Function.Injective m) (hH : H ≠ 0) (j : Fin 4)
    (hn : G ≠ 0) (hd : degreeOf 3 G ≤ 359) (h : G ∣ pderiv 3 G * H) :
    Arrow.row m 3 G ∣ Arrow.row m 3 (pderiv j G * H) := by
  revert hn hd h
  refine (wellFounded_dvdNotUnit (α := Λ₀)).induction
    (C := fun G => G ≠ 0 → degreeOf 3 G ≤ 359 → G ∣ pderiv 3 G * H →
      Arrow.row m 3 G ∣ Arrow.row m 3 (pderiv j G * H)) G ?_
  intro G ih hn hd h
  by_cases hc : IsRelPrime G H
  · have hf := map_dvd (Arrow.row m 3) (hc.dvd_of_dvd_mul_right h)
    rw [derive_row] at hf
    exact (derivative_unit ((map_ne_zero_iff _ (inj_row hm 3)).mpr hn)
      ((row_width_eq m hm 3 G).le.trans hd) hf).dvd
  unfold IsRelPrime at hc
  push Not at hc
  obtain ⟨q,⟨W,hW⟩,hq,hu⟩ := hc
  have hw : W ≠ 0 := fun e => hn (by simp [hW,e])
  have hq' := ne_zero_of_dvd_ne_zero hH hq
  have hp (i : Fin 4) : q*W ∣ pderiv i q * W * H := by
    rw [mul_right_comm,mul_comm _ H]
    exact mul_dvd_mul (dvd_mul_of_dvd_left hq _) dvd_rfl
  have h' : W ∣ pderiv 3 W * H := by
    rw [hW,pderiv_mul,add_mul,mul_assoc q] at h
    exact (mul_dvd_mul_iff_left hq').mp ((dvd_add_right (hp 3)).mp h)
  have hw' := factor_bound hn (show W ∣ G by rw [hW]; exact dvd_mul_left ..)
  have hi := ih W ⟨hw,q,hu,hW.trans (mul_comm ..)⟩ hw (hw'.trans hd) h'
  rw [hW,pderiv_mul,add_mul,mul_assoc q,map_add]
  refine dvd_add (map_dvd _ (hp j)) ?_
  rw [map_mul,map_mul]
  exact mul_dvd_mul dvd_rfl hi

theorem sq_partial (hm : Function.Injective m) (hq : Q ≠ 0) (hd : degreeOf 3 Q ≤ 359)
    (h : Arrow.row m 3 Q ∣ (Arrow.row m 3 Q).derivative^2) (j : Fin 4) :
    Arrow.row m 3 Q ∣ Arrow.row m 3 (pderiv j Q)^2 := by
  let _ : NormalizedGCDMonoid Λ₀ := Classical.choice inferInstance
  let G := gcd Q (pderiv 3 Q)
  have hg : G ≠ 0 := ne_zero_of_dvd_ne_zero hq (gcd_dvd_left ..)
  obtain ⟨a,ha⟩ : G ∣ Q := gcd_dvd_left ..
  obtain ⟨b,hb⟩ : G ∣ pderiv 3 Q := gcd_dvd_right ..
  have han := right_ne_zero_of_mul (ha ▸ hq : G*a ≠ 0)
  have hc : IsRelPrime a b := by
    intro x hx hy
    have hh : G*x ∣ G := dvd_gcd (ha.symm ▸ mul_dvd_mul dvd_rfl hx)
      (by rw [hb]; exact mul_dvd_mul dvd_rfl hy)
    apply isUnit_of_dvd_one
    apply (mul_dvd_mul_iff_left hg).mp
    rwa [mul_one]
  have hh := row_relPrime han hc m hm 3
  have hgn := (map_ne_zero_iff _ (inj_row hm 3)).mpr hg
  rw [←derive_row,hb,ha,map_mul,map_mul,mul_pow,pow_two,mul_assoc] at h
  have hdv := hh.pow_right.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left hgn).mp h)
  have he : Arrow.row m 3 Q ∣ Arrow.row m 3 G^2 := by
    rw [ha,map_mul,pow_two]
    exact mul_dvd_mul dvd_rfl hdv
  apply he.trans
  apply pow_dvd_pow_of_dvd
  have ht : G ∣ pderiv 3 G * a := by
    have hd' : G ∣ pderiv 3 Q := ⟨b,hb⟩
    rw [ha,pderiv_mul] at hd'
    exact (dvd_add_left (dvd_mul_right ..)).mp hd'
  have h₁ := transfer hm han j hg ((factor_bound hq ⟨a,ha⟩).trans hd) ht
  rw [ha,pderiv_mul,map_add]
  exact dvd_add h₁ (map_dvd _ (dvd_mul_right ..))

end
end Aster71.Plane.QuadTaylor.Singular.Fine.LabelLog
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Polynomial
open Submodule (span)
variable {K : Type} [Field K] {l : RatFunc K}
local notation "ip" => algebraMap (Polynomial K) (RatFunc K)
local notation "cc" => RatFunc.C (K:=K)
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000
theorem row_basis_square {a b u v q p₁ p₂ : K[X]} {D₁ A₁ B₁ D₂ A₂ B₂ : K}
    (hl : ¬IsAlgebraic K l) (hu : ip u≠0) (hlv : l*ip u=ip v)
    (hua : u∈span K ({a,b}:Set K[X])) (hvb : v∈span K ({a,b}:Set K[X]))
    (hq : ip q≠0)
    (h₁ : ip p₁=ip q*(cc D₁+cc A₁*l+cc B₁*l^2))
    (h₂ : ip p₂=ip q*(cc D₂+cc A₂*l+cc B₂*l^2)) (hd : A₁*B₂≠A₂*B₁) :
    let W := span K ({q,p₁,p₂}:Set K[X])
    let T := span K ({a^2,a*b,b^2}:Set K[X])
    Module.finrank K W=3 ∧ ∃ r : RatFunc K, r≠0 ∧
      (∀ s ∈ W, ∃ t ∈ T, ip s=r*ip t) ∧
      (∀ t ∈ T, ∃ s ∈ W, ip s=r*ip t) := by
  let Δ := A₁*B₂-A₂*B₁
  let r₁ := p₁-D₁ • q
  let r₂ := p₂-D₂ • q
  let q₁ := Δ⁻¹ • (B₂ • r₁-B₁ • r₂)
  let q₂ := Δ⁻¹ • (A₁ • r₂-A₂ • r₁)
  let W := span K ({q,p₁,p₂}:Set K[X])
  let T := span K ({a^2,a*b,b^2}:Set K[X])
  let W' := span K ({q₁,q₂,q}:Set K[X])
  have hΔ : Δ≠0 := sub_ne_zero.mpr hd
  have hΔ' : cc Δ≠0 := (map_ne_zero_iff cc (RatFunc.C (K:=K)).injective).mpr hΔ
  have hinv : (cc Δ)⁻¹*cc Δ=1 := inv_mul_cancel₀ hΔ'
  have hmul : cc Δ=cc A₁*cc B₂-cc A₂*cc B₁ := by simp only [Δ,map_sub,map_mul]
  have hq₁ : ip q₁=ip q*l := by
    calc
      ip q₁ = (cc Δ)⁻¹*cc Δ*(ip q*l) := by
        simp only [q₁,r₁,r₂,smul_eq_C_mul,map_mul,map_sub,RatFunc.algebraMap_C,map_inv₀,h₁,h₂]
        rw [hmul]
        ring
      _ = ip q*l := by rw [hinv,one_mul]
  have hq₂ : ip q₂=ip q*l^2 := by
    calc
      ip q₂ = (cc Δ)⁻¹*cc Δ*(ip q*l^2) := by
        simp only [q₂,r₁,r₂,smul_eq_C_mul,map_mul,map_sub,RatFunc.algebraMap_C,map_inv₀,h₁,h₂]
        rw [hmul]
        ring
      _ = ip q*l^2 := by rw [hinv,one_mul]
  have he₁ : p₁=D₁ • q+A₁ • q₁+B₁ • q₂ := by
    apply RatFunc.algebraMap_injective K
    simp only [smul_eq_C_mul,map_add,map_mul,RatFunc.algebraMap_C,h₁,hq₁,hq₂]
    ring
  have he₂ : p₂=D₂ • q+A₂ • q₁+B₂ • q₂ := by
    apply RatFunc.algebraMap_injective K
    simp only [smul_eq_C_mul,map_add,map_mul,RatFunc.algebraMap_C,h₂,hq₁,hq₂]
    ring
  have hqq : q∈W := Submodule.subset_span (by simp)
  have hp₁ : p₁∈W := Submodule.subset_span (by simp)
  have hp₂ : p₂∈W := Submodule.subset_span (by simp)
  have hr₁ : r₁∈W := W.sub_mem hp₁ (W.smul_mem _ hqq)
  have hr₂ : r₂∈W := W.sub_mem hp₂ (W.smul_mem _ hqq)
  have he : W=W' := by
    apply le_antisymm <;> apply Submodule.span_le.mpr <;> intro f hf
    · have hq : q∈W' := Submodule.subset_span (by simp)
      have hq₁ : q₁∈W' := Submodule.subset_span (by simp)
      have hq₂ : q₂∈W' := Submodule.subset_span (by simp)
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
      rcases hf with rfl|rfl|rfl
      · exact hq
      · rw [he₁]
        exact W'.add_mem (W'.add_mem (W'.smul_mem _ hq) (W'.smul_mem _ hq₁)) (W'.smul_mem _ hq₂)
      · rw [he₂]
        exact W'.add_mem (W'.add_mem (W'.smul_mem _ hq) (W'.smul_mem _ hq₁)) (W'.smul_mem _ hq₂)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
      rcases hf with rfl|rfl|rfl
      · exact W.smul_mem _ (W.sub_mem (W.smul_mem _ hr₁) (W.smul_mem _ hr₂))
      · exact W.smul_mem _ (W.sub_mem (W.smul_mem _ hr₂) (W.smul_mem _ hr₁))
      · exact hqq
  have hl₀ : l≠0 := by
    intro e
    apply hl
    rw [e]
    exact isAlgebraic_zero
  have h₁' : ip q₂ = ip q₁ * (cc 0 + cc 1*l + cc 0*l⁻¹) := by
    simp only [hq₂,hq₁,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,pow_two,mul_assoc]
  have h₂' : ip q = ip q₁ * (cc 0 + cc 0*l + cc 1*l⁻¹) := by
    simp only [hq₁,map_zero,map_one,zero_mul,zero_add,add_zero,one_mul,mul_assoc,
      mul_inv_cancel₀ hl₀,mul_one]
  have hr := row_basis hl hu hlv hua hvb (hq₁ ▸ mul_ne_zero hq hl₀) h₁' h₂'
    (show (1:K)*1≠0*0 by simp)
  change Module.finrank K W=3 ∧ ∃ r : RatFunc K, r≠0 ∧
      (∀ s ∈ W, ∃ t ∈ T, ip s=r*ip t) ∧
      (∀ t ∈ T, ∃ s ∈ W, ip s=r*ip t)
  rw [he]
  exact hr

end
section
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "R₁" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* R₁)
local notation "ip" => (algebraMap K[X] R₁)
variable {m : Form k →+* K} {i j : Fin 4} {L : (Form k)[X]} {R S : Form k}
local notation "ι₁" => (m.comp c₀)
local notation "ξ₁" => (m (y₀ 0))
local notation "γ₁" => (m (y₀ 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem row_project_square {q u v A B : Form k} {l : RatFunc K} {r s : K[X]}
    {d₁ a₁ b₁ d₂ a₂ b₂ : K}
    (hm : Function.Injective m) (hc : IsCoprime (row m i A) (row m i B))
    (hl : ¬IsAlgebraic K l) (hr : ip r≠0) (hrs : l*ip r=ip s)
    (hra : r ∈ Submodule.span K {row m i A,row m i B})
    (hsa : s ∈ Submodule.span K {row m i A,row m i B})
    (hq : ip (row m i q)≠0)
    (h₁ : ip (row m i u)=ip (row m i q)*(cc d₁+cc a₁*l+cc b₁*l^2))
    (h₂ : ip (row m i v)=ip (row m i q)*(cc d₂+cc a₂*l+cc b₂*l^2))
    (hd : a₁*b₂≠a₂*b₁) {W : Submodule K K[X]}
    [Module.Finite K W] (hw : Module.finrank K W ≤ 3)
    (hQ : row m i q ∈ W ∧ ∀ j,j≠i → row m i (pderiv j q) ∈ W)
    (hU : row m i u ∈ W ∧ ∀ j,j≠i → row m i (pderiv j u) ∈ W)
    (hV : row m i v ∈ W ∧ ∀ j,j≠i → row m i (pderiv j v) ∈ W) :
    RowStable m i A B := by
  obtain ⟨hf,t,hn,he,ht⟩ := row_basis_square hl hr hrs hra hsa hq h₁ h₂ hd
  have hh : Submodule.span K {row m i q,row m i u,row m i v}=W := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) (by rw [hf];exact hw)
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl
    · exact hQ.1
    · exact hU.1
    · exact hV.1
  intro j hj
  rw [hh] at he ht
  exact stream hm hj hc hn hh.symm (hQ.2 _ hj) (hU.2 _ hj) (hV.2 _ hj) he ht

theorem row_square_polynomial [Infinite k]
    (hm : Function.Injective m) (hi : i=2 ∨ i=3)
    (hpr : Irreducible L) (hL : L.natDegree=1)
    (hw : three_space m i P Q) {D A : K[X]} {b : K} {l : RatFunc K}
    (hQ : ip (row m i (loom i 0 Q))≠0)
    (hA : 0<A.natDegree) (hb : b≠0)
    (hP : ∀ z : k, ip (row m i (loom i z P)) =
      ip (row m i (loom i 0 Q))*(cc (D.eval (ι₁ z))+cc (A.eval (ι₁ z))*l+cc b*l^2))
    (hl : ¬IsAlgebraic K l)
    {r s : K[X]} (hr : ip r≠0) (hrs : l*ip r=ip s)
    (hra : r ∈ Submodule.span K {row m i (pair L).1,row m i (pair L).2})
    (hsa : s ∈ Submodule.span K {row m i (pair L).1,row m i (pair L).2}) :
    RowStable m i (pair L).1 (pair L).2 := by
  have hd : ∃ a j : ℕ, A.coeff a*(C b).coeff j≠A.coeff j*(C b).coeff a := by
    refine ⟨A.natDegree,0,?_⟩
    rw [coeff_C_zero,coeff_C,if_neg hA.ne',mul_zero,coeff_natDegree]
    have ha₀ : A≠0 := fun e => hA.not_ge (by rw [e,natDegree_zero])
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr ha₀) hb
  obtain ⟨v,w,hvw⟩ := inspect ι₁ hd
  have hd' : A.eval (ι₁ v)*b≠A.eval (ι₁ w)*b := by simpa only [eval_C] using hvw
  obtain ⟨W,hf,hk,hs⟩ := hw
  letI : Module.Finite K W := hf
  exact row_project_square hm (row_coprime hpr hL m hm i).symm hl hr hrs hra hsa hQ
    (hP v) (hP w) hd' hk (hs Q (by simp) 0) (hs P (by simp) v) (hs P (by simp) w)

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial
set_option maxHeartbeats 1150000
set_option maxRecDepth 14000
theorem strandOfRows_swap (K : Type) [Field K] (F : (K[X])[X]) :
    strandOfRows K F=(Bivariate.swap F).map (algebraMap K[X] (RatFunc K)) := by
  let ψ := algebraMap K[X] (RatFunc K)
  let τ : (K[X])[X] ≃ₐ[K] (K[X])[X] := Bivariate.swap
  suffices strandOfRows K=(mapRingHom ψ).comp τ.toRingEquiv.toRingHom from DFunLike.congr_fun this F
  apply Polynomial.ringHom_ext
  · intro q
    change strandOfRows K (C q) = (Bivariate.swap (C q)).map ψ
    rw [Bivariate.swap_C,Polynomial.map_map]
    simp only [strandOfRows,coe_eval₂RingHom,eval₂_C,coe_mapRingHom]
    have h : ψ.comp (C : K →+* K[X])=RatFunc.C := by
      ext c
      exact RatFunc.algebraMap_C _
    rw [h]
  · change strandOfRows K «X»=(Bivariate.swap «X»).map ψ
    simp [strandOfRows,Bivariate.swap_Y,ψ,RatFunc.algebraMap_X]

theorem strandOfRows_injective (K : Type) [Field K] :
    Function.Injective (strandOfRows K) := by
  intro x y h
  rw [strandOfRows_swap,strandOfRows_swap] at h
  exact Bivariate.swap.injective (map_injective _ (RatFunc.algebraMap_injective K) h)

variable {K : Type} [Field K]

theorem strandOfRows_eval (s : K) (F : (K[X])[X]) :
    (strandOfRows K F).eval (RatFunc.C s)=algebraMap K[X] (RatFunc K) (onLabel s F) := by
  let ψ := algebraMap K[X] (RatFunc K)
  suffices (evalRingHom (RatFunc.C s)).comp (strandOfRows K)=ψ.comp (onLabel s) from
    DFunLike.congr_fun this F
  apply Polynomial.ringHom_ext
  · intro q
    change (strandOfRows K (C q)).eval (RatFunc.C s)=ψ (onLabel s (C q))
    simp only [strandOfRows,coe_eval₂RingHom,eval₂_C,coe_mapRingHom,eval_map,eval₂_hom,onLabel,
      map_C,coe_evalRingHom,RatFunc.algebraMap_C]
    exact (RatFunc.algebraMap_C _).symm
  · change (strandOfRows K «X»).eval (RatFunc.C s)=ψ (onLabel s «X»)
    simp [strandOfRows,onLabel,ψ,RatFunc.algebraMap_X]

theorem strandOfRows_descend {F : (K[X])[X]} {q : K[X]} {b : RatFunc K} {s : K}
    (hq : q.eval s≠0)
    (h : strandOfRows K F=C b*strandOfRows K (C q)) :
    ∃ B : K[X], F=B.map C*C q := by
  let ψ := algebraMap K[X] (RatFunc K)
  let B := layerQuotient s (q.eval s) F
  have hB := layerQuotient_num (s:=s) hq F
  have he := congrArg (eval (RatFunc.C s)) h
  simp only [strandOfRows_eval,eval_mul,eval_C,onLabel,coe_mapRingHom,map_C,coe_evalRingHom] at he
  have hb : b=ψ B := by
    apply mul_right_cancel₀ (RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hq))
    have hφ := congrArg ψ hB
    simp only [map_mul] at hφ
    change ψ (onLabel s F)=b*ψ (C (q.eval s)) at he
    change ψ (C (q.eval s))*ψ B=ψ (onLabel s F) at hφ
    exact he.symm.trans (hφ.symm.trans (mul_comm _ _))
  refine ⟨B,strandOfRows_injective K ?_⟩
  rw [h,hb,map_mul,strandOfRows_constants]

end Aster71.Plane.QuadTaylor.Singular.Fine
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
open Polynomial FormalFlow Vertical
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
 {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
 {m : Form k →+* K}
 {d a R : K[X]} {«Z» : (K[X])[X]}
local notation "ι₀" => (m.comp MvPolynomial.C)
local notation "ξ₀" => (m (MvPolynomial.X 0))
local notation "y₀" => (m (MvPolynomial.X 1))
local notation "L₀" => doubleCurve ι₀ ξ₀ y₀
local notation "ip" => (algebraMap K[X] (RatFunc K))
local notation "m₂" => (RingHom.comp ip (Arrow.row m 2))
local notation "ρ" => (Arrow.row m₂ 3)
namespace LabelLog
theorem row_strand (F : Form k) :
    strandOfRows K (L₀ F) = ρ F := by
  suffices (strandOfRows K).comp L₀ = ρ from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro c; simp [Arrow.row,strandOfRows,doubleCurve,RatFunc.algebraMap_C]
  intro j
  fin_cases j <;> simp [Arrow.row,strandOfRows,doubleCurve,RatFunc.algebraMap_X,RatFunc.algebraMap_C]

theorem slope (F : Form k) :
    L₀ (pderiv 2 F) = (L₀ F).derivative := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [doubleCurve]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P i hp =>
    have hi : L₀ (pderiv 2 (MvPolynomial.X i : Form k)) =
        (L₀ (MvPolynomial.X i : Form k)).derivative := by
      fin_cases i <;> simp [doubleCurve,MvPolynomial.pderiv_X]
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,map_mul,Polynomial.derivative_mul,hp,hi]

theorem side_width (F : Form k) : degreeOf 3 (Rank.side F) ≤ degreeOf 3 F := by
  refine (MvPolynomial.degreeOf_add_le ..).trans
    (max_le (PoleChart.partial_degree 3 0 F) ((MvPolynomial.degreeOf_mul_le ..).trans ?_))
  simp only [MvPolynomial.degreeOf_X,show (3:Fin 4)≠2 by decide,if_false,zero_add]
  exact PoleChart.partial_degree 3 1 F

theorem swap_coeff («Z» : (K[X])[X]) (n : ℕ) :
    (Bivariate.swap «Z».derivative).coeff n = derivative ((Bivariate.swap «Z»).coeff n) := by
  induction «Z» using Polynomial.induction_on with
  | C c => simp [Bivariate.swap_C,coeff_map]
  | add F G hf hg => simp only [map_add,coeff_add,hf,hg]
  | monomial i c h =>
    rw [pow_succ,←mul_assoc]
    generalize C c * «X» ^ i = F at h ⊢
    simp only [derivative_mul,derivative_X,mul_one,map_add,map_mul,Bivariate.swap_Y,
      coeff_add,coeff_mul_C,h]

theorem strand_slope («Z» : (K[X])[X]) :
    (strandOfRows K «Z».derivative).natDegree ≤ (strandOfRows K «Z»).natDegree := by
  rw [strandOfRows_swap,strandOfRows_swap,natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K),
    natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K)]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [swap_coeff,coeff_eq_zero_of_natDegree_lt hn,map_zero]

theorem w_width («Z» : (K[X])[X]) (d : K[X]) :
    (strandOfRows K (2*d.map C*«Z».derivative - d.derivative.map C*«Z»)).natDegree ≤
      (strandOfRows K «Z»).natDegree := by
  rw [map_sub,map_mul,map_mul,map_mul,strandOfRows_constants,strandOfRows_constants,
    map_ofNat,←map_ofNat C 2,←map_mul]
  exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans (strand_slope «Z»))
    (natDegree_C_mul_le ..))
end LabelLog

namespace LabelLog
private theorem jet {p q z D A : (K[X])[X]} (hq : q.derivative = 0)
    (hz : z^2 = D*p*q + A*q^2) :
    z*(2*D*z.derivative-D.derivative*z) =
      q*(D^2*p.derivative + (D*A.derivative - D.derivative*A)*q) := by
  have h := congrArg derivative hz
  simp only [pow_two,derivative_mul,derivative_add,hq] at h
  linear_combination D*h - D.derivative*hz

theorem jet_row (hqd : degreeOf 2 Q = 0)
    (hz : «Z»^2 = d.map C*L₀ P*L₀ Q + a.map C*(L₀ Q)^2) :
    strandOfRows K «Z» * strandOfRows K (2*d.map C*«Z».derivative - d.derivative.map C*«Z») =
      ρ Q * (C (ip d)^2*ρ (pderiv 2 P) + C (ip (d*a.derivative - d.derivative*a))*ρ Q) := by
  have hn : pderiv 2 Q = 0 :=
    MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hv =>
      (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hv) hqd
  have h := jet (by rw [←slope,hn,map_zero]) hz
  rw [←slope,derivative_map,derivative_map] at h
  have h' := congrArg (strandOfRows K) h
  simp only [map_mul,map_sub,map_add,map_pow,strandOfRows_constants,row_strand] at h' ⊢
  exact h'
end LabelLog

namespace LabelLog
local notation "v" => (fun (s : K) (i j : ℕ) => ip (curve ι₀ ξ₀ y₀ 0 s (part H i j)))
theorem echo_row (s : K) (hzero : part H 2 1 = 0)
    (hY : L₀ (echo H P Q) = (L₀ P - L₀ Q * R.map C)*«Z») :
    C (2*v s 0 2)*ρ P*ρ (pderiv 2 P) = (ρ P-ρ Q*C (ip R))*strandOfRows K «Z» +
      C (2*v s 0 2)*ρ P*ρ (Rank.side Q) -
        (C (2*v s 0 2)*ρ (Rank.side P)+C (v s 1 1)*ρ P+C (v s 0 1)*ρ Q)*ρ Q := by
  have h (i j : ℕ) : L₀ (part H i j) = (curve ι₀ ξ₀ y₀ 0 s (part H i j)).map C :=
    doubleCurve_constant _ _ _ s _ (part_free ..)
  simp only [echo,pulse,hzero,map_zero,zero_mul,add_zero,map_mul,map_add,map_sub,map_pow,
    map_ofNat,h] at hY
  have hy := congrArg (strandOfRows K) hY
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,strandOfRows_constants,row_strand] at hy ⊢
  linear_combination hy
end LabelLog

open LabelLog
variable [CharP k 2130706433] [CharP K 2130706433]

theorem cubic_log_constant (hm : Function.Injective m) (hc : IsRelPrime P Q)
    (hzero : part H 2 1 = 0) (hqd : degreeOf 2 Q = 0) (hqz : degreeOf 3 Q ≤ 359)
    (s : K) (hE : curve ι₀ ξ₀ y₀ 0 s (part H 0 2) ≠ 0)
    (hq : curve ι₀ ξ₀ y₀ 0 s Q ≠ 0) (hd : d ≠ 0)
    (hY : L₀ (echo H P Q) = (L₀ P - L₀ Q * R.map C)*«Z»)
    (hZ : «Z»^2 = d.map C * L₀ P * L₀ Q + (a+2*d*R).map C*(L₀ Q)^2) :
    ∃ b : RatFunc K, strandOfRows K (2*d.map C*«Z».derivative - d.derivative.map C*«Z») =
       C b * strandOfRows K (L₀ Q) := by
  have hm₂ : Function.Injective m₂ :=
    (RatFunc.algebraMap_injective K).comp (inj_row hm 2)
  have hn : Q ≠ 0 := fun h => hq (by rw [h,map_zero])
  have hρ : ρ Q ≠ 0 := (map_ne_zero_iff _ (inj_row hm₂ 3)).mpr hn
  have hc' := Arrow.row_relPrime hn hc.symm m₂ hm₂ 3
  have hd' := RatFunc.algebraMap_ne_zero hd
  have h₂ : (2:RatFunc K) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff (RatFunc K) 2130706433 2).mp (by decide))
  have hZ' : strandOfRows K «Z» ^ 2 = C (ip d) * ρ P * ρ Q + C (ip (a+2*d*R)) * (ρ Q)^2 := by
    simpa only [map_pow,map_add,map_mul,strandOfRows_constants,row_strand] using
      congrArg (strandOfRows K) hZ
  have h₀ : ρ Q ∣ ρ (Rank.side Q)^2 := by
    have h := sq_partial hm₂ hn hqz (sq_derivative hc' hd' hZ')
    rw [Rank.side,map_add,map_mul]
    exact sq_add (h 0) (sq_mul _ (h 1))
  have hwidth (F : Form k) : (ρ (Rank.side F)).natDegree ≤ (ρ F).natDegree := by
    rw [Arrow.row_width_eq _ hm₂,Arrow.row_width_eq _ hm₂]
    exact side_width F
  rw [row_strand]
  exact LabelLog.constant hc' hρ hd' (mul_ne_zero h₂ (RatFunc.algebraMap_ne_zero hE))
    h₀ (hwidth P) (hwidth Q) (w_width «Z» d) hZ' (echo_row s hzero hY) (jet_row hqd hZ)

end Aster71.Plane.QuadTaylor.Singular.Fine
end
