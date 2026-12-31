import ProximityPrize.SubmissionLower.QuadFineCompare
import ProximityPrize.SubmissionLower.QuadFineDivide
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import ProximityPrize.SubmissionLower.QuadTriple
import Mathlib.RingTheory.TensorProduct.Nontrivial
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 620000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
section
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)


def physicalF (σ : k →+* k) (P Q : Form k) :=
  offset P Q (MvPolynomial.map σ P) (MvPolynomial.map σ Q)

def physicalG (σ : k →+* k) (P Q : Form k) (H : Frm) :=
  twin (echo H P Q) Q (echo H (MvPolynomial.map σ P) (MvPolynomial.map σ Q)) (MvPolynomial.map σ Q)

variable {σ : k →+* k} {g : k[X]} {z : k}

theorem Special.ratio [CharP k 2130706433] (c : Special P Q H σ z g)
    (hs : eval₂Hom ι ![Ξ,ιp g,c.v,ι z] (sensor P)≠0) :
    RatioAt ((physicalF σ P Q).map ((ιp).comp (run g z (σ z))))
      ((physicalG σ P Q H).map ((ιp).comp (run g z (σ z)))) (ιp g.derivative) := by
  letI : CharP F₀ 2130706433 := charP_of_injective_ringHom (ι).injective _
  obtain ⟨h₁,h₂,-⟩ := c.divide hs
  have hr := c.f.ratioAt c.hyx h₁ h₂
  let b := coef H (curve ι Ξ (ιp g) 0 0)
  have hb : b.e=C (b.e.coeff 0) :=
    eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (small_curve ι Ξ (ιp g) 0 0 c.p.weight).he)
  have he : b.e.coeff 0≠0 := by
    have hn : (curve ι Ξ (ιp g) 0 0 (part H 2 1)).eval c.v≠0 := by
      rw [curve_part ι Ξ (ιp g) 0 0 (ι z),curve_eval,add_zero]
      exact c.he
    change b.e.eval c.v≠0 at hn
    rwa [hb,eval_C] at hn
  have ha := mul_ne_zero c.p.nq c.q.nq
  have hS : degreeOf 2 (MvPolynomial.map σ Q)=0 := by rw [mapped_width,c.hq]
  obtain ⟨hF,hG⟩ := c.p.align c.q c.hq hS
  have ht : Label.contact σ (ι z)=ι (σ z) := Label.contact_C σ z
  have hm (A : Form k) := (map_pack g z (σ z) A).1
  have hn (A : Form k) := (map_pack g z (σ z) A).2
  refine hr.rescale ha (pow_ne_zero 2 he) (pow_ne_zero 2 ha) (pow_ne_zero 3 he) ?_ ?_
  · rw [map_pow C (b.e.coeff 0),←hb]
    simp only [physicalF,offset,Polynomial.map_sub,Polynomial.map_mul,hm,hn]
    rw [←ht];exact hF
  · rw [map_pow C (b.e.coeff 0),←hb]
    simp only [physicalG,twin,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,hm,hn]
    rw [←ht];exact hG
end Fine
end
section
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)

local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)


def published (σ : k →+* k) (P Q : Form k) (H : Frm) (v : k) : Form k × Form k :=
  rPair (physicalF σ P Q) (physicalG σ P Q H) (MvPolynomial.C v)

def Solves (g : k[X]) (s t : k) (o : Form k × Form k) : Prop :=
  run g s t o.2 ≠ 0 ∧ run g s t o.1=run g s t o.2*g.derivative

theorem Setup.first [Infinite k] [CharP k 2130706433]
    (h : Setup P Q H) (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k)
    (hg : Set.InjOn g ↑Λ) (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H) ≠ 0) :
    ∃ Γ ⊆ Λ, Λ.card ≤ Γ.card+1800000000000000 ∧
      ∃ v : k, ∀ z∈Γ, Solves (g z) z (σ z) (published σ P Q H v) := by
  obtain ⟨Γ,hΓ,hc,ht⟩ := h.many h.sensor_shield σ hσ ha Λ g hg hfix he hn
  let φ (z : k) := (ιp).comp (run (g z) z (σ z))
  obtain ⟨v,hv⟩ := rPair_extract Γ ι φ (fun z => ιp (g z).derivative)
    (physicalF σ P Q) (physicalG σ P Q H) (by
      intro z _ b
      simp [φ,run,RatFunc.algebraMap_C]) (by
      intro z hz
      obtain ⟨c,hs⟩ := ht z hz
      have hr := Special.ratio c hs
      exact ⟨hr.offset,hr.center,hr.divide,hr.unit,hr.cap⟩)
  refine ⟨Γ,hΓ,hc,v,?_⟩
  intro z hz
  obtain ⟨hN,hV⟩ := hv z hz
  constructor
  · intro hzero
    apply hN
    change ιp (run (g z) z (σ z) (published σ P Q H v).2)=0
    rw [hzero,map_zero]
  · apply RatFunc.algebraMap_injective k
    rw [mul_comm,map_mul]
    exact hV.symm

end Fine
end
end Aster71.Plane.QuadTaylor.Singular
end
