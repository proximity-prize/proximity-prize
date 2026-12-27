-- PairLayer
import ProximityPrize.SubmissionLower.BevelRows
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

variable {η : ι → ℕ} {t : ℕ}
namespace Hit
variable [CharP k 2130706433] (ctx : Hit pin msg J μ H P Z₀ d γ δ g)
include ctx

theorem stair_cancel (hl : Lift P Z₀ (locator pin J) H γ g (ε*δ) n A Q)
    (hd : D≠0) (hz : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b) (hhp : T ∈ retain H l a w d b r)
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (hx : x.degree≤n) (h₁ : g*x.degree+D.natDegree*i≤r) (h₂ : ε*x.degree≤e) :
    (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x=0 := by
  by_contra he
  have ht := trial_height hl.depth hx
    (hl.height_all ctx.degree ctx.reach (by rw [locator_degree,ctx.count])) hhp z i he
  have hg := label_grid hp z i
  have hv := pole_dvd hl.depth hx hc hr (corrected_pole hz _ _ _ _) hp i
  have hu (j) (hj:j∈J) : localX (pin j)^(m-e*(μ j+η j)) ∣
      (aeval (corrected P Z₀ A (locator pin J) Q) (atLabel z i T)).coeff x := by
    obtain ⟨G,hG⟩ := hg j
    exact trial_grid hl.depth hx
      (corrected_moves (ctx.hits j hj) (ctx.zero j hj) (local_factor hj) A Q) hG
  let ϑ := δ+(t-∑ i ∈ J,η i)
  have hx₀ : (∑ i ∈ J,(μ i+η i))+ϑ=altitude d H+t+γ := by
    have hh := ctx.mass
    rw [sum_add_distrib]
    unfold ϑ
    omega
  have hh := Nat.mul_le_mul_left ε (show δ≤ϑ by unfold ϑ;omega)
  have hv' := Nat.mul_le_mul_right x.degree (Nat.add_le_add_left hh g)
  exact root_credit _ _ _ _ _ _ _ _ _ _ hx₀ hb
    (sum_shortfall J (fun i => μ i+η i) e m)
    (trial_roots hd ctx.inj hs he hu hv) (ht.trans_le (Nat.add_le_add_left hv' _)) h₁ h₂

theorem stair_here (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b) (hhp : T ∈ retain H l a w d b r)
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e) :
    Near φ.toRingHom (point E P) (j+1) (toE (atLabel z i T)) := by
  obtain ⟨A,Q,hl⟩ := ctx.lift hh he j
  refine hl.local_order hz ctx.regular (φ:=φ.toRingHom) hφ (deep_iff.mpr fun x hx => ?_)
  have hu := Nat.le_of_lt_succ hx
  exact ctx.stair_cancel hl hd hz' hs hc hr hp hhp hm hb hu
    ((Nat.add_le_add_right (Nat.mul_le_mul_left g hu) _).trans h₁)
    ((Nat.mul_le_mul_left ε hu).trans h₂)
theorem stair_triangle (hz : Z₀ ≠ 0) (hφ : φ (toE H)=0)
    (hh : Raw.index H≤8) (he : ε=1 ∧ Raw.index H≤5 ∨ ε=2)
    (hd : D≠0) (hz' : D∣Z₀) (hs : ∀ i∈J,IsCoprime D (localX (pin i)))
    (hc : IsCoprime D S.determinant) (hr : S.residue D z P)
    (hp : T ∈ archive pin msg (fun i=>m-e*(μ i+η i)) H D (S.swap l) l a w d b) (hhp : T ∈ retain H l a w d b r)
    (hm : (∑ i ∈ J,η i)≤t)
    (hb : b+e*(altitude d H+t+γ)=m*J.card+D.natDegree*a)
    (h₁ : g*j+D.natDegree*i≤r) (h₂ : ε*j≤e) :
    project k φ T ∈ touch φ (point E P) (algebraMap E Φ (ν (Polynomial.C z))) i (j+1) := by
  rw [touch_iff,label_coeff,germ_iff]
  exact ctx.stair_here hz hφ hh he hd hz' hs hc hr hp hhp hm hb h₁ h₂

end Hit
end Aster71.Sprig
end
