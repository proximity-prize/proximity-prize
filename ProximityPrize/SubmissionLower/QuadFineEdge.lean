import ProximityPrize.SubmissionLower.QuadFineVaried

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


variable {c : Coef K[X]}
structure Point (c : Coef K[X]) where
  V : K[X]
  W : K[X]
  honest : c.R V W=0

namespace Point
def N (p : Point c) := c.e^2*p.V
def Y (p : Point c) := c.e^3*(2*c.E*p.W + (c.e*p.V^2+c.p*p.V+c.q))
def J (p : Point c) := c.e^3*c.E*p.W

theorem meeting {p q : Point c} (x : K) (hV : p.V.eval x=q.V.eval x)
    (hW : p.W.eval x=q.W.eval x) :
    p.N.eval x=q.N.eval x ∧ p.Y.eval x=q.Y.eval x := by
  simp only [N,Y,eval_mul,eval_add,eval_pow,hV,hW,and_self]

theorem on_roots (p : Point c) (r : Roots c) :
    p.Y^2=(p.N-r.w)^2*((p.N-r.D)^2-4*r.g) := by
  have h₁ : ((normal c).map (RingHom.id _)).eqn 1 p.N p.J :=
    transformed c p.V p.W p.honest
  have h := r.on_curve (RingHom.id _) h₁
  change ((normal c).spectral 1 (c.e^2*p.V) (c.e^3*c.E*p.W))^2 = _ at h
  rw [value] at h
  exact h

theorem factorize [CharP K 2130706433] (p : Point c) (r : Roots c)
    (hy : p.Y≠0) : ∃ A B, factors r.w r.D r.g p.N p.Y A B := by
  have he := p.on_roots r
  apply make_factors (K:=K) _ he
  intro h
  rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
  exact pow_ne_zero 2 hy he

theorem both [CharP K 2130706433] {p q : Point c} (x : K)
    (hV : p.V.eval x=q.V.eval x) (hW : p.Y.eval x=q.Y.eval x)
    (hy : p.Y.eval x≠0) (r : Roots c) (h : p.V≠q.V) :
    ∃ A B A' B', factors r.w r.D r.g p.N p.Y A B ∧
      factors r.w r.D r.g q.N q.Y A' B' ∧
      (¬ ∃ u : K, A'=C u*A) ∧ (¬ ∃ u : K, B'=C u*B) := by
  have hh : p.Y ≠ 0 := fun he => hy (by rw [he,eval_zero])
  have hn : p.N.eval x=q.N.eval x := by rw [N,N,eval_mul,eval_mul,hV]
  have hz := hW
  have hh' : q.Y ≠ 0 := fun he => hy (by rw [hz,he,eval_zero])
  obtain ⟨A,B,hab⟩ := p.factorize r hh
  obtain ⟨A',B',hab'⟩ := q.factorize r hh'
  have he : c.e≠0 := fun e => hh (by simp only [Y,e,zero_pow (by decide : 3 ≠ 0),zero_mul])
  exact ⟨A,B,A',B',hab,hab',not_or.mp fun ha =>
    h (mul_left_cancel₀ (pow_ne_zero 2 he) (proportional r.ne hab hab' x hy hn hz ha))⟩

end Point

structure Ticket (ι : k →+* K) (ξ y s α : K) (P Q : Form k) (H : Frm) : Prop where
  flow : FormalFlow P Q H
  weight : weightedTotalDegree Fin.val H ≤ 7
  nq : α≠0
  chart : curve ι ξ y 0 s Q=C α

namespace Ticket
variable {ι : k →+* K} {ξ y s α : K} (p : Ticket ι ξ y s α P Q H)
include p

def point : Point (coef H (curve ι ξ y 0 0)) where
  V := C α⁻¹*curve ι ξ y 0 s P
  W := C α⁻¹^3*curve ι ξ y 0 s (Ray.chartJetFull P Q)
  honest := by
    rw [coef_shift ι ξ y 0 0 s]
    have hm : C α*C α⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ p.nq,map_one]
    refine divide_through _ hm rfl ⟨_,rfl,?_⟩
    have hg := (p.flow.scaled p.weight (curve ι ξ y 0 s)).1
    rw [p.chart] at hg
    exact hg

theorem values (x V W : K)
    (hV : (curve ι ξ y 0 s Q).eval x*V=(curve ι ξ y 0 s P).eval x)
    (hW : (curve ι ξ y 0 s (Ray.chartJetFull P Q)).eval x =
      (curve ι ξ y 0 s Q).eval x^3*W) :
    p.point.V.eval x=V ∧ p.point.W.eval x=W := by
  have hα := p.nq
  simp only [point,eval_mul,eval_C,eval_pow,←hV,hW,p.chart,eval_X]
  constructor <;> field_simp

theorem at_point {x V W : K} (hV : p.point.V.eval x=V) (hW : p.point.W.eval x=W)
    (hn : 2*(curve ι ξ y 0 s (part H 0 2)).eval x*W+
        ((curve ι ξ y 0 s (part H 2 1)).eval x*V^2+
        (curve ι ξ y 0 s (part H 1 1)).eval x*V+(curve ι ξ y 0 s (part H 0 1)).eval x) ≠ 0)
    (he : curve ι ξ y 0 s (part H 2 1) ≠ 0) :
    p.point.Y.eval x ≠ 0 := by
  have hw : (curve ι ξ y 0 s (part H 2 1)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (small_curve ι ξ y 0 s p.weight).he
  have he₀ : (curve ι ξ y 0 s (part H 2 1)).eval x ≠ 0 := by
    rw [eq_C_of_natDegree_eq_zero hw] at he ⊢
    rw [eval_C];exact C_ne_zero.mp he
  simp only [Point.Y,eval_mul,eval_add,eval_pow,hV,hW,coef,curve_part ι ξ y 0 0 s,eval_ofNat]
  exact mul_ne_zero (pow_ne_zero 3 he₀) hn

theorem cross {R S : Form k} {t β : K} (q : Ticket ι ξ y t β R S H)
    (h : p.point.V=q.point.V) :
    curve ι ξ y 0 s P * curve ι ξ y 0 t S = curve ι ξ y 0 t R * curve ι ξ y 0 s Q := by
  have hα : C α*C α⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ p.nq,map_one]
  have hβ : C β*C β⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ q.nq,map_one]
  change C α⁻¹*curve ι ξ y 0 s P=C β⁻¹*curve ι ξ y 0 t R at h
  rw [p.chart,q.chart]
  linear_combination (C α*C β)*h - (curve ι ξ y 0 s P*C β)*hα +
    (curve ι ξ y 0 t R*C α)*hβ

end Ticket

end Fine

end Aster71.Plane.QuadTaylor.Singular
end
