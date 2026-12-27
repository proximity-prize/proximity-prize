-- SlopeCharge
import ProximityPrize.SubmissionLower.Arc119
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Sprig
open Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {g : ℕ} {A B P D W : Polynomial k} {L M : ℤ}
variable {δ ε γ : ℕ}

variable {ι : Type} {pin msg : ι → k}
variable {J : Finset ι} {μ : ι → ℕ} {Z₀ : Polynomial k}
open Banner
variable {v₀ : Coord → Form k} {T : Labels k} {S : Axis k} {z : k}

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

variable {Φ : Type} [Field Φ] [Algebra E Φ] {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {U V : Polynomial Φ} {y₀ : Coord → E} {ζ : Φ}


def supplement (m e v j : ℕ) := m + v*(j-9)-e*j

theorem excess_count {L : ℕ} (hs : (∑ i ∈ J, μ i)+δ=L+γ)
    (hr : (∑ i ∈ J,(min (μ i) 9-3))+4*d ≤ L)
    (hc : J.card=178363) (hd : d+γ=178363) (h₀ : 131071≤d) :
    36449 ≤ (∑ i∈J,(μ i-9))+δ := by
  have hsum : (∑ i∈J,μ i) ≤ (∑ i∈J,(μ i-9))+(∑ i∈J,(min (μ i) 9-3))+∑ _i∈J,(3:ℕ) := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by omega)
  rw [sum_const,hc,smul_eq_mul] at hsum
  omega

theorem credit_total {L : ℕ} (hs : (∑ i ∈ J, μ i)+δ=L+γ)
    (hr : 36449 ≤ (∑ i∈J,(μ i-9))+δ)
    (hb : b+e*(L+γ)=m*J.card+h*a+v*36449)
    (hv : v≤e) :
    b+(e-v)*δ ≤ h*a+∑ i∈J, supplement m e v (μ i) := by
  have hsum : (∑ _i∈J,m)+(∑ i∈J,v*(μ i-9)) ≤
      (∑ i∈J,supplement m e v (μ i))+∑ i∈J,e*μ i := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold supplement;omega)
  rw [sum_const,smul_eq_mul,mul_comm J.card,←mul_sum,←mul_sum] at hsum
  have hh := Nat.mul_le_mul_left v hr
  rw [mul_add] at hh
  rw [←hs,mul_add] at hb
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right δ hv
  omega

theorem credit_contra {y q₀ r₀ : ℕ}
    (hb : b+(e-v)*δ ≤ h*a+y)
    (hf : h*(a-i)+y≤q₀) (ht : q₀+r<b+(g+ε*δ)*r₀)
    (hj : g*r₀+h*i≤r) (hi : ε*r₀≤e-v) : False := by
  rw [add_mul,mul_right_comm ε] at ht
  have h₁ := Nat.mul_le_mul_right δ hi
  have h₂ : h*a≤h*(a-i)+h*i := by
    rw [←mul_add]
    exact Nat.mul_le_mul_left h (by omega)
  omega

variable {σ : ι → ℕ}
namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem cancel_paid (hl : Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
    (hd : D≠0) (hz : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ layer (archive pin msg (fun i=>σ i) H D (S.swap l) l a w d b) H l a w d b r)
    (hb : b+(e-v)*δ ≤ D.natDegree*a+∑ j∈J,σ j)
    (hx : x.degree≤n) (h₁ : g*x.degree+D.natDegree*i≤r) (h₂ : ε*x.degree≤e-v) :
    (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0 := by
  by_contra he
  have ht := trial_height hl.depth hx
    (hl.height_all ctx.degree ctx.reach (by rw [locator_degree,ctx.count])) hp.2 z i he
  have hg := label_grid hp.1 z i
  have hv := pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp.1 i
  have hu (j) (hj:j∈J) : localX (pin j)^(σ j) ∣
      (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x := by
    obtain ⟨G,hG⟩ := hg j
    exact trial_grid hl.depth hx
      (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
  exact credit_contra hb (trial_roots hd ctx.inj hs he hu hv) ht h₁ h₂

theorem here_paid (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ layer (archive pin msg (fun i=>σ i) H D (S.swap l) l a w d b) H l a w d b r)
    (hb : b+(e-v)*δ ≤ D.natDegree*a+∑ j∈J,σ j)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e-v) :
    Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)) := by
  obtain ⟨A,Q,hl⟩ := ctx.lift hh he j
  refine hl.local_order hz ctx.regular hφ (deep_iff.mpr fun x hx => ?_)
  have hu := Nat.le_of_lt_succ hx
  exact ctx.cancel_paid hl hd hz' hs hc hr hp hb hu
    ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
    ((Nat.mul_le_mul_left ε hu).trans h₂)
theorem triangle_paid (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hb : b+(e-v)*δ ≤ D.natDegree*a+∑ j∈J,σ j)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e-v) :
    towerSpace φ pin msg (fun i=>σ i) H D (S.swap l) l a w d b r ≤
      touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨T,hT,rfl⟩
  rw [SetLike.mem_coe,touch_iff,label_coeff,germ_iff]
  exact ctx.here_paid hz hφ hh he hd hz' hs hc hr hT hb h₁ h₂

end Hit
end Aster71.Sprig
end
