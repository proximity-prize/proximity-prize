import ProximityPrize.SubmissionLower.Arc027
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Derivation.Lie

set_option linter.all false
set_option Elab.async false

section UnitArc028
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterDeckAsymptotic71 -/
section
/-! Clearing reduced coefficient spaces before taking arbitrary powers costs only an additive constant. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

def Asymptotic (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ w₂ : Coord → ℕ) (a b : ℕ)
    (S : Submodule E Φ) :=
  ∃ y c,y≠0 ∧ ∀ n,∀ x∈S^n,y*x∈sheet φ w₁ w₂ (n*a+c) (n*b+c)

theorem Asymptotic.of_bound (h : S≤sheet φ w₁ w₂ a b) : Asymptotic φ w₁ w₂ a b S :=
  ⟨1,0,one_ne_zero,fun n x hx => by rw [one_mul,add_zero,add_zero];exact pow h n hx⟩

theorem bound_supplied (h : T≤sheet φ w₁ w₂ a b) (hu : ∀ x∈U,z*x∈sheet φ w₁ w₂ c d)
    (hx : x∈T*U) : z*x∈sheet φ w₁ w₂ (a+c) (b+d) := by
  refine Submodule.mul_induction_on hx (fun t ht u hu' => ?_) (fun p q hp hq => ?_)
  · rw [mul_left_comm z t]
    exact combine (h ht) (hu u hu')
  rw [mul_add]
  exact add_mem hp hq

theorem Asymptotic.of_reduction (hφ : Fractions φ.toRingHom) (hS : S.FG)
    (hs : Reduces S T) (h : T≤sheet φ w₁ w₂ a b) (hx : x∈T) (hn : x≠0) :
    Asymptotic φ w₁ w₂ a b S := by
  obtain ⟨d,hd,he⟩ := hs.clear hx hn
  obtain ⟨c,z,hz,_,hu⟩ := clears (w₁:=w₁) (w₂:=w₂) hφ (hS.pow d)
  refine ⟨z*x^d,c,mul_ne_zero hz hd,fun n y hy => ?_⟩
  rw [mul_assoc]
  exact bound_supplied (pow h n) hu (he n y hy)

theorem Asymptotic.mul (hx : Asymptotic φ w₁ w₂ a b S) (hy : Asymptotic φ w₁ w₂ c d T) :
    Asymptotic φ w₁ w₂ (a+c) (b+d) (S*T) := by
  obtain ⟨x,p,hx,hs⟩ := hx
  obtain ⟨y,q,hy,ht⟩ := hy
  refine ⟨x*y,p+q,mul_ne_zero hx hy,fun n z hz => ?_⟩
  rw [mul_pow] at hz
  rw [Nat.mul_add,Nat.mul_add,add_add_add_comm (n*a),add_add_add_comm (n*b)]
  refine Submodule.mul_induction_on hz (fun s hs' t ht' => ?_) (fun i j hi hj => ?_)
  · rw [mul_mul_mul_comm]
    exact combine (hs _ _ hs') (ht _ _ ht')
  rw [mul_add]
  exact add_mem hi hj

theorem Asymptotic.pow (hx : Asymptotic φ w₁ w₂ a b S) (n : ℕ) :
    Asymptotic φ w₁ w₂ (n*a) (n*b) (S^n) := by
  obtain ⟨x,p,hx,hs⟩ := hx
  refine ⟨x,p,hx,fun j y hy => ?_⟩
  rw [←pow_mul,mul_comm n j] at hy
  rw [←mul_assoc j,←mul_assoc j n b]
  exact hs _ _ hy

theorem asymptotic_spread (hφ : Fractions φ.toRingHom) (hh : h≠0)
    (hp : cloud E h≤sheet φ w₁ w₂ a b) :
    Asymptotic φ w₁ w₂ a b (spread E h) :=
  Asymptotic.of_reduction hφ (finite_spread _ _) (tight _ _) hp
    (cloud_coeff E _ h.natDegree) (leadingCoeff_ne_zero.mpr hh)

end Aster71.Deck
end
end

/- AsterDeckCount71 -/
section
/-! The local order of every nonzero section is summable over any regular subset. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

structure Setting (B₀ : Box Coord) (H : MvPolynomial Coord E)
    (φ : MvPolynomial Coord E →ₐ[E] Φ) (b₀ u₀ l₀ : ℕ)
    (I₀ : Finset J) (j₀ : J → Coord → E) (v₀ : J → Scale Φ) (A₀ C₀ : ℚ) : Prop where
  size : 0 < l₀
  model : Census.Model B₀ H b₀ u₀
  scene : Box.Scene B₀ H I₀ j₀ (fun _ => 1) (A₀/(l₀:ℚ)^2) C₀
  ker : RingHom.ker φ.toRingHom = Ideal.span {H}
  points : ∀ z∈I₀,Local (v₀ z) φ.toRingHom (j₀ z)

theorem Setting.order_bound (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hp : x∈sheet φ B₀.S B₀.T a b) (hx : x≠0) (hs : I₁⊆I₀) :
    (∑ z∈I₁,(v₀ z).val x) ≤ A₀/720 * charge B₀ l₀ b₀ u₀ a b := by
  obtain ⟨P,hP,rfl⟩ := frame.mp hp
  have hn : φ.toRingHom P≠0 := hx
  have hn' : P∉Ideal.span {H} := by
    rw [←hb.ker,RingHom.mem_ker]
    exact hn
  have ho := fun z (hz : z∈I₀) => (hb.points z hz).order hn
  choose! m hm he using ho
  unfold Near at he
  rw [hb.ker] at he
  have hu := hb.scene.proper hn' hP (hb.model.cost a b) he
  simp only [mul_one,Nat.cast_sum,renormalize hb.size] at hu
  calc
    _ = ∑ z∈I₁,(m z:ℚ) := Finset.sum_congr rfl fun z hz => hm z (hs hz)
    _ ≤ ∑ z∈I₀,(m z:ℚ) := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ _ := hu

theorem coefficient_le {a b c d : ℚ} (h : ∀ n : ℕ,c+n*a ≤ n*b+d) : a≤b := by
  by_contra! hr
  obtain ⟨n,hn⟩ := exists_nat_gt ((d-c)/(a-b))
  rw [div_lt_iff₀ (sub_pos.mpr hr)] at hn
  linarith only [h n,hn]

end Aster71.Deck
end
end

/- AsterDeckTrail71 -/
section
/-! Subtracting the multiplicity against both resultant factors bounds the total moving cost. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

theorem trail_sum (hl : h.natDegree≤l) (δ : Derivation ℤ Φ Φ) (a s k : ℕ) :
    (∑ f∈parts h,f.natDegree*quota δ h k f*(a+copies h f*s)) ≤ l*a+(k*l)*s := by
  calc
    _ ≤ ∑ f∈parts h,copies h f*f.natDegree*(a+k*s) := by
      refine Finset.sum_le_sum fun f _ => ?_
      obtain ⟨hm,hk⟩ := quota_le δ h k f
      rw [mul_add,mul_add]
      refine Nat.add_le_add ?_ ?_
      · rw [mul_comm f.natDegree]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
      calc
        _ = copies h f*f.natDegree*(quota δ h k f*s) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
    _ = h.natDegree*(a+k*s) := by rw [←Finset.sum_mul,budget]
    _ ≤ l*(a+k*s) := Nat.mul_le_mul_right _ hl
    _ = _ := by ring

theorem trail_cost (hl : h.natDegree≤l) (k : ℕ)
    (hg : ∀ n,cloud E (turn δ n h)≤sheet φ w₁ w₂ (a+n*s) (b+n*t)) :
    trail E δ h k≤sheet φ w₁ w₂ (l*a+(k*l)*s) (l*b+(k*l)*t) := by
  exact (prod (I:=parts h) (fun f _ => pow (hg (copies h f)) (f.natDegree*quota δ h k f))).trans
    (wider (trail_sum hl δ a s k) (trail_sum hl δ b t k))

theorem moving_cost (hφ : Fractions φ.toRingHom) (hh : h≠0) (hl : h.natDegree≤l) (k : ℕ)
    (hp : cloud E h≤sheet φ w₁ w₂ a b)
    (hg : ∀ n,cloud E (turn δ n h)≤sheet φ w₁ w₂ (a+n*s) (b+n*t)) :
    Asymptotic φ w₁ w₂ (2*l*a+(k*l)*s) (2*l*b+(k*l)*t)
      (spread E h^l*trail E δ h k) := by
  rw [show 2*l*a+(k*l)*s=l*a+(l*a+(k*l)*s) by ring,
    show 2*l*b+(k*l)*t=l*b+(l*b+(k*l)*t) by ring]
  exact ((asymptotic_spread hφ hh hp).pow l).mul
    (Asymptotic.of_bound (trail_cost hl k hg))

end Aster71.Deck
end
end

/- AsterDeckPairs71 -/
section
/-! Two aggregate resultants charge the samples that are not constant label roots. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

def ticket (B₀ : Box Coord) (l₀ b₀ u₀ : ℕ) (A₀ : ℚ) (a b : ℕ) :=
  A₀/720 * charge B₀ l₀ b₀ u₀ a b

def toll (l k : ℕ) (μ τ M N : ℚ) :=
  (l:ℚ)+2*l*M/(μ*τ*(τ-k))+(2*l*M+(k+1:ℚ)*l*N)/(k+1:ℚ)^2

end Aster71.Deck
end
end

/- AsterDeckShift71 -/
section
/-! One partial clears the differential equation for each successive coefficient derivative. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

variable {d₀ : Derivation ℤ E E}
open Koala73.Loom

theorem main_cap (hB : B₀.Standard) (hp : h∈Banner.roof φ l a b n) :
    cloud E h≤sheet φ B₀.S B₀.T a b := by
  rw [hB.first,hB.second]
  refine cloud_le.mpr fun i => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 i
  refine ⟨P,fun x hx => ?_,fun x hx => ?_,he⟩
  · rw [←Finsupp.degree_eq_weight_one]
    exact (Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).1
  exact (Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).2.1

theorem last_cap (hp : h∈Banner.roof φ l a b (n+1)) :
    cloud E h≤sheet φ Banner.scale Banner.scale n n := by
  refine cloud_le.mpr fun i => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 i
  have hv : WeightCap Banner.scale n P := fun x hx =>
    Nat.le_of_lt_succ (Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).2.2
  exact ⟨P,hv,hv,he⟩

def shift (d₀ : Derivation ℤ E E) (H : MvPolynomial Coord E) :=
  Implicit.delta d₀ (after 3) H 3

def Follows (φ : MvPolynomial Coord E →ₐ[E] Φ) (H : MvPolynomial Coord E)
    (d₀ : Derivation ℤ E E) (δ : Derivation ℤ Φ Φ) :=
  ∀ P,δ (φ P)=φ (shift d₀ H P)

theorem Follows.constant (hd : Follows φ H d₀ δ) {e : E} (he : d₀ e=0) :
    δ (algebraMap E Φ e)=0 := by
  rw [←φ.commutes,show algebraMap E (MvPolynomial Coord E) e=MvPolynomial.C e by rfl,hd,shift,Implicit.delta,dr_C,he,map_zero,mul_zero,map_zero]

theorem shift_site (ha : Aligned d₀ u 3) (he : MvPolynomial.eval u H=0) (m : ℕ) :
    Tangent (shift d₀ H) (thick u m) := by
  have hi : ∀ j : Coord,j≠3 → MvPolynomial.eval u (after 3 j)=d₀ (u j) := by
    simpa only [freeze_full] using ha.trimmed
  refine Tangent.thickened (d:=d₀) (A:=pderiv 3 H) (V:=Implicit.W d₀ (after 3) H 3) ?_ m
  intro j
  by_cases hj : j=3
  · subst j
    rw [Implicit.W,ite_eq_left rfl,MvPolynomial.eval_sub,MvPolynomial.eval_mul,Implicit.correction d₀ _ _ _ u hi he]
    ring
  rw [Implicit.W,ite_eq_right hj,sub_zero,MvPolynomial.eval_mul,hi j hj]

theorem Follows.growth (hd : Follows φ H d₀ δ) (hB : B₀.Standard) (hH : Law H 3 b₀ u₀)
    (hs : b₀-1≤s) (ht : u₀-3+1≤t)
    (hp : cloud E h≤sheet φ B₀.S B₀.T a b) (n : ℕ) :
    cloud E (turn δ n h)≤sheet φ B₀.S B₀.T (a+n*s) (b+n*t) := by
  rw [hB.first,hB.second] at hp ⊢
  refine cloud_le.mpr fun i => ?_
  rw [turn_coeff]
  induction n with
  | zero => simpa using hp (cloud_coeff E h i)
  | succ n ih =>
    obtain ⟨P,hP,hP',he⟩ := ih
    rw [Function.iterate_succ_apply',←he,hd,Nat.succ_mul,Nat.succ_mul,←add_assoc,←add_assoc]
    exact ⟨shift d₀ H P,(Implicit.weight_delta d₀ _ _ _ (after_one 3)
      (WeightCap.of_total hH.ordinary) hP).mono (Nat.add_le_add_left (by simpa using hs) _),
      (Implicit.weight_delta d₀ _ _ _ (after_index 3) hH.index hP').mono
        (Nat.add_le_add_left ht _),rfl⟩

end Aster71.Deck
end
end

/- AsterDeckSetting71 -/
section
/-! Pass from a regular collection of jets to a single upper bound for an interpolated polynomial. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

variable {d₀ : Derivation ℤ E E}
open Koala73.Loom

theorem ker_span (hp : Banner.principal φ H) :
    RingHom.ker φ.toRingHom = Ideal.span {H} := by
  ext P
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  exact hp P

theorem has_shift (hp : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (d₀ : Derivation ℤ E E) : ∃ δ,Follows φ H d₀ δ := by
  refine hf.extend (D:=shift d₀ H) ?_
  rw [ker_span hp]
  refine Tangent.principal ?_
  rw [shift,Implicit.delta_Q]
  exact Ideal.zero_mem _

theorem has_setting (hp : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (hm : Census.Model B₀ H b₀ u₀) (hl : 0<l₀)
    (hc : B₀.Scene H I₀ j₀ (fun _ => 1) (A₀/(l₀:ℚ)^2) C₀)
    (he : ∀ z∈I₀,MvPolynomial.eval (j₀ z) (pderiv 3 H)≠0) :
    ∃ v₀,Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀ := by
  have ho (z : J) (hz : z∈I₀) : ∃ v,Local v φ.toRingHom (j₀ z) := by
    apply has_local hf
    rw [ker_span hp]
    apply Aster71.marked hm.prime _ (he z hz)
    have hh := hc.orders z hz
    rw [thick_one,aeval_eq_eval] at hh
    exact hh
  obtain ⟨z,hz⟩ := Finset.nonempty_of_ne_empty (s:=I₀) (fun h => by
    have ht := hc.weight
    rw [h,sum_empty] at ht
    exact lt_irrefl _ ht)
  haveI : Nonempty (Scale Φ) := ⟨(ho z hz).choose⟩
  choose! v₀ hv using ho
  exact ⟨v₀,hl,hm,hc,ker_span hp,hv⟩

end Aster71.Deck
end
end

/- AsterPlaneLead71 -/
section
/-! A nonzero first derivative of a vanishing polynomial gives a leading monomial relation. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

abbrev Cell (a b r : ℕ) := {ij : ℕ × ℕ // ij.1*a+ij.2*b≤r}

def Prior (a b i j c d : ℕ) :=
  i*a+j*b<c*a+d*b ∨ i*a+j*b=c*a+d*b ∧ i<c

def Lower (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (a b c d : ℕ) :=
  Submodule.span K {z | ∃ i j,Prior a b i j c d ∧ z=x^i*y^j}

structure Lead (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (a b q c d : ℕ) : Prop where
  fits : c*a+d*b≤q
  lower : x^c*y^d ∈ Lower K x y a b c d

def dot (x y : Φ) (i j : ℕ) : Φ × Φ :=
  (x^i*y^j,x^i*(j*y^(j-1)))

def trace (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (a b q : ℕ) :=
  Submodule.span K (Set.range (fun ij : Cell a b q => dot x y ij.val.1 ij.val.2))

theorem maximal (hb : 0<b) {I : Finset (Cell a b q)} (hi : I.Nonempty) :
    ∃ p∈I,∀ t∈I,t≠p → Prior a b t.val.1 t.val.2 p.val.1 p.val.2 := by
  let wt (t : Cell a b q) := t.val.1*a+t.val.2*b
  obtain ⟨u,hu,hw⟩ := exists_max_image I wt hi
  obtain ⟨p,hp,hf⟩ := exists_max_image (I.filter fun t => wt t=wt u) (fun t => t.val.1)
    ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  refine ⟨p,hp,fun t ht hn => ?_⟩
  rcases (hw t ht).lt_or_eq with hw'|hw'
  · exact Or.inl (hw'.trans_eq he.symm)
  refine Or.inr ⟨hw'.trans he.symm,lt_of_le_of_ne (hf t (mem_filter.mpr ⟨ht,hw'⟩)) ?_⟩
  intro h
  have h' : t.val.1*a+t.val.2*b=p.val.1*a+p.val.2*b := hw'.trans he.symm
  rw [h] at h'
  exact hn (Subtype.ext (Prod.ext h (Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel h'))))

theorem lead (hb : 0<b) (hz : z≠0) (ht : (0,z)∈trace K x y a b q) :
    ∃ c d,Lead K x y a b q c d := by
  obtain ⟨v,hv⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ht
  unfold Finsupp.sum at hv
  have hi : v.support.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty] at hv
    exact hz (congrArg Prod.snd hv.symm)
  have he : ∑ p∈v.support,v p • (x^p.val.1*y^p.val.2)=0 := by
    simpa only [Prod.fst_sum,Prod.smul_fst,dot] using congrArg Prod.fst hv
  obtain ⟨p,hp,hh⟩ := maximal hb hi
  refine ⟨p.val.1,p.val.2,p.property,?_⟩
  rw [←Submodule.smul_mem_iff _ (Finsupp.mem_support_iff.mp hp)]
  rw [←sum_erase_add _ _ hp,add_eq_zero_iff_neg_eq] at he
  rw [←he]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun t ht' => ?_))
  obtain ⟨hne,hmem⟩ := mem_erase.mp ht'
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,_,hh t hmem hne,rfl⟩)

end Aster71.Plane
end
end

/- AsterPlaneRows71 -/
section
/-! A single leading relation reduces all monomials to two boundary strips. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

abbrev Strips (a b c d r : ℕ) := (Fin c × Fin (r/b+1)) ⊕ (Fin (r/a+1) × Fin d)

def value (x y : Φ) (a b c d r : ℕ) : Strips a b c d r → Φ :=
  Sum.elim (fun ij => x^ij.1.val*y^ij.2.val) (fun ij => x^ij.1.val*y^ij.2.val)

def rows (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (a b c d r : ℕ) :=
  Submodule.span K (Set.range (value x y a b c d r))

instance : Module.Finite K (rows K x y a b c d r) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem count (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (a b c d r : ℕ) :
    finrank K (rows K x y a b c d r) ≤ c*(r/b+1)+(r/a+1)*d := by
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  refine (Fintype.card_range_le _).trans ?_
  simp [Strips]

theorem Prior.shift (h : Prior a b i j c d) (m n : ℕ) :
    Prior a b (i+m) (j+n) (c+m) (d+n) := by
  unfold Prior at *
  simp only [add_mul]
  omega

theorem Lead.recur (h : Lead K x y a b q c d) (hc : c≤ i) (hd : d≤j)
    (V : Submodule K Φ) (hr : ∀ u v,Prior a b u v i j → x^u*y^v∈V) :
    x^i*y^j∈V := by
  let L := LinearMap.mul K Φ (x^(i-c)*y^(j-d))
  have hh : Lower K x y a b c d ≤ V.comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,v,hp,rfl⟩
    change x^(i-c)*y^(j-d)*(x^u*y^v)∈V
    rw [mul_comm,mul_mul_mul_comm,←pow_add,←pow_add]
    have ht := hp.shift (i-c) (j-d)
    rw [Nat.add_sub_of_le hc,Nat.add_sub_of_le hd] at ht
    exact hr _ _ ht
  have hx : x^(i-c)*y^(j-d)*(x^c*y^d)∈V := hh h.lower
  rwa [mul_comm,mul_mul_mul_comm,←pow_add,←pow_add,Nat.add_sub_of_le hc,Nat.add_sub_of_le hd] at hx

theorem Lead.row (h : Lead K x y a b q c d) (ha : 0<a) (hb : 0<b)
    (hr : i*a+j*b≤r) : x^i*y^j∈rows K x y a b c d r := by
  suffices hh : ∀ n i j,n≤r → i*a+j*b=n → x^i*y^j∈rows K x y a b c d r from
    hh _ i j hr rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n hn =>
    intro i
    induction i using Nat.strong_induction_on with
    | ind i hi =>
      intro j hn' he
      rcases lt_or_ge i c with hc|hc
      · have hj : j≤r/b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
        exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inl
          (⟨i,hc⟩,⟨j,Nat.lt_succ_of_le hj⟩),rfl⟩)
      rcases lt_or_ge j d with hd|hd
      · have hj : i≤r/a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
        exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr
          (⟨i,Nat.lt_succ_of_le hj⟩,⟨j,hd⟩),rfl⟩)
      refine h.recur hc hd _ fun u v hv => ?_
      rcases hv with hlt|⟨he',hu⟩
      · exact hn _ (hlt.trans_eq he) _ _ (hlt.le.trans (he.le.trans hn')) rfl
      exact hi _ hu _ hn' (he'.trans he)

end Aster71.Plane
end
end

/- AsterPlaneProjection71 -/
section
/-! Project the polynomial and its last partial onto a plane over the other coordinates. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

def axis (φ : MvPolynomial Coord E →ₐ[E] Φ) (ι : Coord) := φ (MvPolynomial.X ι)

def outside (ι : Coord) := {i : Coord | i ≠ ι ∧ i≠3}

def base (φ : MvPolynomial Coord E →ₐ[E] Φ) (ι : Coord) :=
  IntermediateField.adjoin E (axis φ '' outside ι)

theorem base_axis (φ : MvPolynomial Coord E →ₐ[E] Φ) {j : Coord} (hj : j∈outside ι) :
    axis φ j∈base φ ι := IntermediateField.subset_adjoin _ _ ⟨j,hj,rfl⟩

theorem base_coeff (φ : MvPolynomial Coord E →ₐ[E] Φ)
    (hι : ν ι=0) (h₃ : ν 3=0) (e : E) :
    φ (monomial ν e) ∈ base φ ι := by
  rw [monomial_eq,Finsupp.prod,map_mul,map_prod]
  refine (base φ ι).mul_mem ((φ.commutes e).symm ▸ (base φ ι).algebraMap_mem e) ?_
  refine (base φ ι).prod_mem fun j hj => ?_
  rw [map_pow]
  have hn := Finsupp.mem_support_iff.mp hj
  exact pow_mem (base_axis (ι:=ι) (j:=j) φ ⟨fun h => hn (h.symm ▸ hι),fun h => hn (h.symm ▸ h₃)⟩) (ν j)

theorem split_weight (hi : ι ≠ 3) (w₁ : Coord → ℕ) (ν : Coord →₀ ℕ) :
    ν ι*w₁ ι+ν 3*w₁ 3≤ Finsupp.weight w₁ ν := by
  have h : Finsupp.single ι (ν ι)+Finsupp.single 3 (ν 3)+(ν.erase 3).erase ι=ν := by
    rw [add_assoc,add_comm (Finsupp.single 3 _),←add_assoc,
      ←Finsupp.erase_ne hi (f:=ν),Finsupp.single_add_erase,add_comm,Finsupp.single_add_erase]
  have he := congrArg (Finsupp.weight w₁) h
  rw [map_add,map_add,Finsupp.weight_single,Finsupp.weight_single,smul_eq_mul,smul_eq_mul] at he
  exact (Nat.le_add_right _ _).trans_eq he

theorem split_axis (φ : MvPolynomial Coord E →ₐ[E] Φ)
    (hi : ι≠3) (ν : Coord →₀ ℕ) (e : E) :
    ∃ k : base φ ι,
      (φ (monomial ν e),φ (pderiv 3 (monomial ν e))) =
      k • dot (axis φ ι) (axis φ 3) (ν ι) (ν 3) := by
  let P := monomial ((ν.erase 3).erase ι) e
  have h₃ : ((ν.erase 3).erase ι) 3=0 := by rw [Finsupp.erase_ne hi.symm,Finsupp.erase_same]
  have hp : pderiv 3 P = 0 := by simp [P,pderiv_monomial,h₃]
  have he : monomial ν e=P*(MvPolynomial.X ι^(ν ι)*MvPolynomial.X 3^(ν 3)) := by
    rw [←mul_assoc,mul_comm P,mul_comm _ (MvPolynomial.X 3 ^ _),
      X_pow_eq_monomial,X_pow_eq_monomial]
    unfold P
    rw [monomial_mul_monomial,monomial_mul_monomial,one_mul,one_mul,
      ←Finsupp.erase_ne hi (f:=ν),Finsupp.single_add_erase,Finsupp.single_add_erase]
  refine ⟨⟨φ P,base_coeff φ (Finsupp.erase_same ..) h₃ _⟩,?_⟩
  rw [he,pderiv_mul,pderiv_mul,pderiv_pow,pderiv_pow,hp]
  simp [pderiv_X,hi,dot,axis,Algebra.smul_def]


theorem into_trace (φ : MvPolynomial Coord E →ₐ[E] Φ)
    (hi : ι≠3) (hp : WeightCap w₁ r P) :
    (φ P,φ (pderiv 3 P)) ∈ trace (base φ ι) (axis φ ι) (axis φ 3) (w₁ ι) (w₁ 3) r := by
  have he : (φ P,φ (pderiv 3 P)) = ∑ ν∈P.support,
      (φ (monomial ν (P.coeff ν)),φ (pderiv 3 (monomial ν (P.coeff ν)))) := by
    conv_lhs => rw [as_sum P,map_sum,map_sum,map_sum]
    ext <;> simp [Prod.fst_sum,Prod.snd_sum]
  rw [he]
  refine Submodule.sum_mem _ fun ν hν => ?_
  obtain ⟨k,hk⟩ := split_axis φ hi ν (P.coeff ν)
  rw [hk]
  exact Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨(ν ι,ν 3),(split_weight hi w₁ ν).trans (hp ν hν)⟩,rfl⟩))

theorem exists_lead (hi : ι≠3) (hb : 0<w₁ 3) (hp : WeightCap w₁ q H)
    (he : φ H=0) (hn : φ (pderiv 3 H)≠0) :
    ∃ c d,Lead (base φ ι) (axis φ ι) (axis φ 3) (w₁ ι) (w₁ 3) q c d := by
  have hh := into_trace φ hi hp
  rw [he] at hh
  exact lead hb hn hh

end Aster71.Plane
end
end

/- AsterPlaneMatroid71 -/
section
/-! Every independent coordinate hyperplane can be used for testing algebraic constancy. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

def first (φ : MvPolynomial Coord E →ₐ[E] Φ) (i : Fin 3) := axis φ i.castSucc

theorem independent (hp : Banner.principal φ H) (hn : φ (pderiv 3 H)≠0) :
    AlgebraicIndependent E (first φ) := by
  have he : MvPolynomial.aeval (first φ) = φ.comp (Projection.lower E) := by
    ext i
    simp [first,axis,Projection.lower]
  rw [algebraicIndependent_iff,he]
  intro F hF
  by_contra h
  have h₀ : Projection.lower E F≠0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr h
  exact Projection.independent h₀ (Projection.lower_degree3 _)
    (show pderiv 3 H≠0 by intro e;exact hn (by rw [e,map_zero]))
    (Ideal.mem_span_singleton.mpr ((hp _).mp hF))

theorem base_eq (φ : MvPolynomial Coord E →ₐ[E] Φ) (i : Fin 3) :
    base φ i.castSucc = IntermediateField.adjoin E (first φ '' ({i}ᶜ : Set (Fin 3))) := by
  unfold base
  congr 1
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨hji,hj₃⟩ := hj
    let k : Fin 3 := ⟨j.val,by omega⟩
    have he : k.castSucc=j := Fin.ext rfl
    refine ⟨k,fun h => hji (he.symm.trans (congrArg Fin.castSucc h)),?_⟩
    rw [first,he]
  rintro ⟨j,hj,rfl⟩
  exact ⟨j.castSucc,⟨fun h => hj (Fin.castSucc_injective 3 h),by fin_cases j <;> decide⟩,rfl⟩

theorem axis_trans (hi : AlgebraicIndependent E (first φ)) (i : Fin 3) :
    Transcendental (base φ i.castSucc) (axis φ i.castSucc) := by
  rw [base_eq,IntermediateField.transcendental_adjoin_iff]
  exact hi.transcendental_adjoin (i:=i) (by simp)

open AlgebraicIndependent in
theorem intersect {I : Type} [Nonempty I] {u : I → Φ} (hu : AlgebraicIndependent E u)
    (hz : ∀ i,IsAlgebraic (IntermediateField.adjoin E (u '' ({i}ᶜ : Set I))) z) :
    IsAlgebraic E z := by
  let B (i : I) := u '' ({i}ᶜ : Set I)
  have hb : (matroid E Φ).Indep (⋃ i,B i) :=
    (matroid_indep_iff.mpr hu.to_subtype_range).subset
      (Set.iUnion_subset fun _ => Set.image_subset_range _ _)
  have he : (⋂ i,B i)=∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨j,_,rfl⟩ := Set.mem_iInter.mp hx (Classical.arbitrary I)
    obtain ⟨k,hk,he⟩ := Set.mem_iInter.mp hx j
    exact hk (hu.injective he)
  have hc : z∈ (matroid E Φ).closure (⋂ i,B i) := by
    rw [Matroid.closure_iInter_eq_iInter_closure_of_iUnion_indep B hb]
    refine Set.mem_iInter.mpr fun i => ?_
    rw [matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (hz i)
  rw [he,matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,Algebra.adjoin_empty] at hc
  exact Subalgebra.isAlgebraic_of_isAlgebraic_bot hc

theorem descend (hi : AlgebraicIndependent E (first φ))
    (hz : ∀ i : Fin 3,IsAlgebraic (base φ i.castSucc) z) : IsAlgebraic E z := by
  exact intersect hi (fun i => by rw [←base_eq];exact hz i)

end Aster71.Plane
end
end

/- AsterPlaneCapacity71 -/
section
/-! Over the remaining coordinates, a filtered section has at most linear dimension. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

structure Cut (φ : MvPolynomial Coord E →ₐ[E] Φ) (ι : Coord) (w₁ : Coord → ℕ) (q : ℕ) : Prop where
  diff : ι≠3
  pos₁ : 0<w₁ ι
  pos₂ : 0<w₁ 3
  leads : ∃ c d,Lead (base φ ι) (axis φ ι) (axis φ 3) (w₁ ι) (w₁ 3) q c d

theorem make_cut (hi : ι≠3) (ha : 0<w₁ ι) (hb : 0<w₁ 3) (hp : WeightCap w₁ q H)
    (he : φ H=0) (hn : φ (pderiv 3 H)≠0) : Cut φ ι w₁ q :=
  ⟨hi,ha,hb,exists_lead hi hb hp he hn⟩

theorem Lead.rows (h : Lead K x y a b q c d) (ha : 0<a) (hb : 0<b)
    {z z' : Φ} (hz : (z,z')∈trace K x y a b r) : z∈Plane.rows K x y a b c d r := by
  have hs : trace K x y a b r ≤ (Plane.rows K x y a b c d r).comap (LinearMap.fst K Φ Φ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ij,rfl⟩
    exact h.row ha hb ij.property
  exact hs hz

theorem strip_bound (ha : 0<a) (hb : 0<b) (hq : c*a+d*b≤q) (r : ℕ) :
    (c*(r/b+1)+(r/a+1)*d)*(a*b) ≤ q*(r+a*b) := by
  have h₁ : r/b*b+b ≤ r+a*b := Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.le_mul_of_pos_left _ ha)
  have h₂ : r/a*a+a ≤ r+a*b := Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.le_mul_of_pos_right _ hb)
  calc
    _ = c*a*(r/b*b+b)+d*b*(r/a*a+a) := by ring
    _ ≤ c*a*(r+a*b)+d*b*(r+a*b) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
    _ ≤ _ := by rw [←add_mul];exact Nat.mul_le_mul_right _ hq

theorem Cut.capacity {J : Type} [Fintype J] {u : J → Φ}
    (hc : Cut φ ι w₁ q) (hl : LinearIndependent (base φ ι) u)
    (hu : ∀ j,u j∈sheet φ w₁ w₂ r s) :
    Fintype.card J*(w₁ ι*w₁ 3) ≤ q*(r+w₁ ι*w₁ 3) := by
  obtain ⟨c,d,h⟩ := hc.leads
  have hs : Submodule.span (base φ ι) (Set.range u) ≤
      rows (base φ ι) (axis φ ι) (axis φ 3) (w₁ ι) (w₁ 3) c d r := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    obtain ⟨P,hP,_,he⟩ := hu j
    rw [←he]
    exact h.rows hc.pos₁ hc.pos₂ (into_trace φ hc.diff hP)
  have ht := (Submodule.finrank_mono hs).trans (count ..)
  rw [finrank_span_eq_card hl] at ht
  exact (Nat.mul_le_mul_right _ ht).trans (strip_bound hc.pos₁ hc.pos₂ h.fits r)

end Aster71.Plane
end
end

/- AsterPlaneRibbon71 -/
section
/-! Bound independent products by passing to large powers with one shared denominator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

def Ribbon (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ : Coord → ℕ) (z : Φ) (m t : ℕ) :=
  ∃ c,∀ n : ℕ,∃ d : Φ,d≠0 ∧ ∀ i≤n*m,d*z^i∈sheet φ w₁ w₁ (n*t+c) (n*t+c)

theorem ribbon_axis (φ : MvPolynomial Coord E →ₐ[E] Φ) (w₁ : Coord → ℕ) (ι : Coord) :
    Ribbon φ w₁ (axis φ ι) 1 (w₁ ι) := by
  refine ⟨0,fun n => ⟨1,one_ne_zero,fun i hi => ?_⟩⟩
  rw [Nat.mul_one] at hi
  rw [one_mul,add_zero]
  have hc : WeightCap w₁ (n*w₁ ι) (MvPolynomial.X ι^i : MvPolynomial Coord E) :=
    ((WeightCap.var ι).pow i).mono (Nat.mul_le_mul_right _ hi)
  exact ⟨_,hc,hc,map_pow ..⟩

theorem natural_coeff (hc : ∀ n : ℕ,n*a ≤ n*b+c) : a≤b := by
  by_contra! he
  have hh := Nat.mul_le_mul_left (c+1) (show b+1≤a from he)
  rw [Nat.mul_succ] at hh
  have hh' := hh.trans (hc (c+1))
  omega

theorem independent_times {J : Type} {u : J → Φ} (hu : LinearIndependent K u) (hx : x≠0) :
    LinearIndependent K (fun j => x*u j) :=
  hu.map' (LinearMap.mul K Φ x) (LinearMap.ker_eq_bot.mpr
    (fun _ _ he => mul_left_cancel₀ hx he))

theorem Cut.width_bound (hc : Cut φ ι w₁ q) (hφ : Fractions φ.toRingHom)
    (hz : Ribbon φ w₁ z m t) {u : Fin l → Φ}
    (hi : ∀ r,LinearIndependent (base φ ι) (fun p : Fin l × Fin r => u p.1*z^p.2.val)) :
    l*m*(w₁ ι*w₁ 3) ≤ q*t := by
  obtain ⟨c,hs⟩ := hz
  obtain ⟨a,y,hy,_,hu⟩ := clears (w₁:=w₁) (w₂:=w₁) hφ
    (S:=Submodule.span E (Set.range u)) (Submodule.fg_span (Set.finite_range _))
  apply natural_coeff (c:=q*(a+c+w₁ ι*w₁ 3))
  intro n
  obtain ⟨d,hd,hv⟩ := hs n
  have he := hc.capacity (w₂:=w₁) (r:=a+(n*t+c)) (s:=a+(n*t+c))
    (independent_times (hi (n*m)) (mul_ne_zero hy hd)) (fun p => by
      change y*d*(u p.1*z^p.2.val)∈_
      rw [mul_mul_mul_comm]
      exact combine (hu _ (Submodule.subset_span (Set.mem_range_self p.1))) (hv _ p.2.isLt.le))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
  convert he using 1 <;> ring

end Aster71.Plane
end
end

/- AsterPlaneSpread71 -/
section
/-! A coefficient of a monic factor supplies a ribbon whose length is the factor multiplicity. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

theorem factor_member (E : Type) [Field E] [Algebra E Φ] (hh : h≠0) (hf : f∈parts h)
    (i n j : ℕ) (hj : j≤n*copies h f) :
    h.leadingCoeff^n*f.coeff i^j ∈ spread E h^n := by
  unfold Pool.spread
  rw [mul_pow,←prod_pow]
  refine Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) _) ?_
  rw [←Finset.prod_erase_mul _ _ hf]
  have he : (1:Φ) ∈ ∏ g∈(parts h).erase f,(cloud E g ^ copies h g)^n := by
    refine product_one fun g hg => ?_
    have hm := monic_cloud E (good hh (mem_of_mem_erase hg)).2.1
    simpa using Submodule.pow_mem_pow _ (Submodule.pow_mem_pow _ hm (copies h g)) n
  have ht : f.coeff i^j∈ (cloud E f ^ copies h f)^n := by
    rw [←pow_mul,mul_comm (copies h f)]
    exact one_up (monic_cloud E (good hh hf).2.1) hj
      (Submodule.pow_mem_pow _ (cloud_coeff E f i) j)
  simpa only [one_mul] using Submodule.mul_mem_mul he ht

theorem ribbon_factor (hφ : Fractions φ.toRingHom) (hh : h≠0) (hf : f∈parts h)
    (hp : cloud E h≤sheet φ w₁ w₁ t t) (i : ℕ) :
    Ribbon φ w₁ (f.coeff i) (copies h f) t := by
  obtain ⟨y,c,hy,hs⟩ := asymptotic_spread hφ hh hp
  refine ⟨c,fun n => ⟨y*h.leadingCoeff^n,mul_ne_zero hy
    (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hh)),fun j hj => ?_⟩⟩
  rw [mul_assoc]
  exact hs n _ (factor_member E hh hf i n j hj)

theorem ribbon_total (hφ : Fractions φ.toRingHom) (hh : h≠0) (hf : f∈parts h)
    (hp : h∈Banner.roof φ l a b n) (i : ℕ) :
    Ribbon φ (fun _ => 1) (f.coeff i) (copies h f) a := by
  apply ribbon_factor hφ hh hf _ i
  refine cloud_le.mpr fun j => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 j
  have hv : WeightCap (fun _ => 1) a P := by
    intro x hx
    rw [←Finsupp.degree_eq_weight_one]
    exact (Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).1
  exact ⟨P,hv,hv,he⟩

end Aster71.Plane
end
end

/- AsterPlaneTensor71 -/
section
/-! Independent powers over a field remain independent blocks over a smaller field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

theorem trans_powers (hx : Transcendental K x) (r : ℕ) :
    LinearIndependent K (fun i : Fin r => x^i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have he : ∑ j : Fin r,Polynomial.C (f j)*Polynomial.X^j.val=0 := by
    apply transcendental_iff_injective.mp hx
    simpa only [map_sum,map_mul,map_pow,map_zero,Polynomial.aeval_C,Polynomial.aeval_X]
      using (show (Polynomial.aeval x) (∑ j : Fin r,Polynomial.C (f j)*Polynomial.X^j.val)=
        (Polynomial.aeval x) (0:Polynomial K) by
          simpa only [map_sum,map_mul,map_pow,map_zero,Polynomial.aeval_C,Polynomial.aeval_X,
            Algebra.smul_def] using hf)
  have ht := congrArg (fun p : Polynomial K => p.coeff i.val) he
  simpa [Polynomial.coeff_sum,Polynomial.coeff_C_mul_X_pow,Fin.val_inj] using ht

theorem tensor {I J : Type} [Fintype I] [Fintype J] {u : I → Φ} {v : J → Φ}
    {L : IntermediateField K Φ} (hu : LinearIndependent L u) (hv : LinearIndependent K v)
    (hm : ∀ j,v j∈L) :
    LinearIndependent K (fun ij : I×J => u ij.1*v ij.2) := by
  rw [Fintype.linearIndependent_iff] at hu hv ⊢
  intro f hf ij
  have h (i : I) : (∑ j : J,f (i,j) • v j)∈L :=
    L.sum_mem (fun j _ => by
      rw [Algebra.smul_def]
      exact L.mul_mem (L.algebraMap_mem _) (hm j))
  let d (i : I) : L := ⟨_,h i⟩
  have hd : ∑ i,d i • u i=0 := by
    rw [Fintype.sum_prod_type] at hf
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) hf
    change (∑ j : J,f (i,j) • v j)*u i=_
    rw [sum_mul]
    exact sum_congr rfl (fun j _ => by rw [smul_mul_assoc,mul_comm])
  have he : ∑ j : J,f (ij.1,j) • v j=0 := congrArg Subtype.val (hu d hd ij.1)
  exact hv _ he ij.2

theorem tensor_reverse {I J : Type} [Fintype I] [Fintype J] {u : I → Φ} {v : J → Φ}
    {L : IntermediateField K Φ} (hu : LinearIndependent L u) (hv : LinearIndependent K v)
    (hm : ∀ j,v j∈L) :
    LinearIndependent K (fun ij : J×I => v ij.1*u ij.2) := by
  simpa only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,mul_comm]
    using (tensor hu hv hm).comp Prod.swap (Equiv.prodComm J I).injective

end Aster71.Plane
end
end

/- AsterPlaneDerive71 -/
section
/-! A derivative killing the base separates the first characteristic-many powers of a moving element. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

def Quiet (K : Type) [Field K] [Algebra K Φ] (δ : Derivation ℤ Φ Φ) :=
  ∀ k,δ (algebraMap K Φ k)=0

theorem Quiet.adjoin (hd : Quiet K δ) {s : Set Φ} (hs : ∀ y∈s,δ y=0) :
    Quiet (IntermediateField.adjoin K s) δ := by
  intro z
  change δ z.val=0
  refine IntermediateField.adjoin_induction (F:=K) (motive:=fun v _ => δ v=0)
    hs hd ?_ ?_ ?_ z.property
  · intro x y _ _ hx hy
    rw [map_add,hx,hy,add_zero]
  · intro x _ hx
    rw [Derivation.leibniz_inv,hx]
    simp
  intro x y _ _ hx hy
  rw [δ.leibniz,hx,hy,smul_zero,smul_zero,add_zero]

theorem Quiet.step (hd : Quiet K δ) (c : K) (i : ℕ) (x : Φ) :
    δ (c • (x^(i+1))) = δ x * ((c*(↑(i+1:ℕ):K)) • x^i) := by
  rw [Algebra.smul_def,Algebra.smul_def,δ.leibniz,δ.leibniz_pow,hd,map_mul,map_natCast,
    smul_zero,add_zero,smul_eq_mul,nsmul_eq_mul,smul_eq_mul,Nat.add_sub_cancel]
  ring

theorem Quiet.powers [CharP Φ p] (hd : Quiet K δ) (hx : δ x≠0)
    (hn : n≤p) : LinearIndependent K (fun i : Fin n => x^i.val) := by
  induction n with
  | zero => rw [Fintype.linearIndependent_iff];intro _ _ i;exact Fin.elim0 i
  | succ n ih =>
    rw [Fintype.linearIndependent_iff]
    intro f hf
    let g (i : Fin n) : K := f i.succ * (↑(i.val+1:ℕ):K)
    rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero] at hf
    have he : ∑ i : Fin n,g i • x^i.val=0 := by
      apply mul_left_cancel₀ hx
      rw [mul_zero,Finset.mul_sum]
      have h := congrArg δ hf
      rw [map_add,map_sum,map_zero,Algebra.smul_def,mul_one,hd,zero_add] at h
      exact Eq.trans (sum_congr rfl fun i _ => (hd.step (f i.succ) i.val x).symm) h
    have hg := Fintype.linearIndependent_iff.mp (ih (by omega)) g he
    have hs (i : Fin n) : f i.succ=0 := by
      have h₀ : (↑(i.val+1:ℕ):K)≠0 := by
        intro h
        have h' := congrArg (algebraMap K Φ) h
        rw [map_natCast,map_zero] at h'
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          ((CharP.cast_eq_zero_iff Φ p _).mp h')
      exact (mul_eq_zero.mp (hg i)).resolve_right h₀
    exact Fin.cases (by simpa [hs,Algebra.smul_def] using hf) hs

end Aster71.Plane
end
end

/- AsterPlaneVariation71 -/
section
/-! Derivatives detect variations larger than the permitted filtered dimension in characteristic p. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

theorem trans_block {u : Fin l → Φ} (hx : Transcendental K x)
    (hu : LinearIndependent (IntermediateField.adjoin K {x}) u) (r : ℕ) :
    LinearIndependent K (fun p : Fin l × Fin r => u p.1*x^p.2.val) :=
  tensor hu (trans_powers hx r)
    (fun i => pow_mem (IntermediateField.mem_adjoin_simple_self K x) i.val)

theorem algebraic_block [CharP Φ p] (hx : Transcendental K x)
    (hz : IsAlgebraic K z) (hd : Quiet K δ) (hv : δ z≠0)
    (hl : l≤p) (r : ℕ) :
    LinearIndependent K (fun p : Fin l × Fin r => z^p.1.val*x^p.2.val) := by
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {z}) :=
    IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
  exact tensor_reverse (trans_powers (hx.extendScalars (IntermediateField.adjoin K {z})) r)
    (hd.powers hv hl) (fun i => pow_mem (IntermediateField.mem_adjoin_simple_self K z) i.val)

theorem Cut.fixed [CharP Φ p] (hc : Cut φ ι w₁ q) (hφ : Fractions φ.toRingHom)
    (ht : Transcendental (base φ ι) (axis φ ι)) (hq : q<p)
    (hd : Quiet (base φ ι) δ) (hz : IsAlgebraic (base φ ι) z) : δ z=0 := by
  by_contra hv
  have hh := hc.width_bound hφ (ribbon_axis φ w₁ ι) (u:=fun i : Fin p => z^i.val)
    (algebraic_block ht hz hd hv le_rfl)
  have he := Nat.mul_lt_mul_of_pos_right hq hc.pos₁
  rw [Nat.mul_one,←Nat.mul_assoc] at hh
  exact he.not_ge ((Nat.le_mul_of_pos_right _ hc.pos₂).trans hh)

theorem Cut.algebraic [CharP Φ p] (hc : Cut φ ι w₁ q)
    (hφ : Fractions φ.toRingHom) (hr : Ribbon φ w₁ z m t) (hm : 0<m) (hq : q*t<p)
    (hd : Quiet (base φ ι) δ) (hz : δ z=0) (hx : δ x≠0) :
    IsAlgebraic (base φ ι) z := by
  by_contra ht
  have hv : Quiet (IntermediateField.adjoin (base φ ι) {z}) δ :=
    hd.adjoin (by rintro _ rfl;exact hz)
  have hh := hc.width_bound hφ hr (u:=fun i : Fin p => x^i.val)
    (trans_block ht (hv.powers hx le_rfl))
  exact hq.not_ge ((Nat.le_mul_of_pos_right _ hm).trans
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos hc.pos₁ hc.pos₂)).trans hh))

end Aster71.Plane
end
end

/- AsterPlanePartial71 -/
section
/-! A free partial derivative and the normalized jet derivative extend to the section field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

structure Partial (φ : MvPolynomial Coord E →ₐ[E] Φ) (ι : Coord) (δ : Derivation ℤ Φ Φ) : Prop where
  quiet : Quiet E δ
  own : δ (axis φ ι)=1
  rest : ∀ i∈outside ι,δ (axis φ i)=0

theorem Partial.base (hd : Partial φ ι δ) : Quiet (Plane.base φ ι) δ :=
  hd.quiet.adjoin (by rintro _ ⟨i,hi,rfl⟩;exact hd.rest i hi)

def transverse (H : MvPolynomial Coord E) :
    Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E) :=
  pderiv 3 H • (pderiv (R:=E) (σ:=Coord) 2).restrictScalars ℤ - pderiv 2 H • (pderiv (R:=E) (σ:=Coord) 3).restrictScalars ℤ

theorem transverse_apply (H P : MvPolynomial Coord E) :
    transverse H P=pderiv 3 H*pderiv 2 P-pderiv 2 H*pderiv 3 P := rfl

theorem last_partial (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) : ∃ δ,Partial φ 2 δ := by
  have ht : Tangent (transverse H) (RingHom.ker φ.toRingHom) := by
    rw [ker_span hp]
    apply Tangent.principal
    rw [transverse_apply,mul_comm,sub_self]
    exact Ideal.zero_mem _
  obtain ⟨D,hD⟩ := hφ.extend ht
  let z := φ (pderiv 3 H)
  have he (P : MvPolynomial Coord E) :
      (z⁻¹ • D) (φ P)=z⁻¹ * φ (transverse H P) := congrArg (z⁻¹ * ·) (hD P)
  refine ⟨z⁻¹ • D,?_,?_,?_⟩
  · intro c
    rw [←φ.commutes,he,transverse_apply]
    change z⁻¹*φ (pderiv 3 H*pderiv 2 (C c)-pderiv 2 H*pderiv 3 (C c))=0
    simp
  · rw [axis,he,transverse_apply]
    simpa [pderiv_X,z] using inv_mul_cancel₀ hn
  intro i hi
  obtain ⟨hi,hj⟩ := hi
  rw [axis,he,transverse_apply]
  simp [pderiv_X,hi,hj]

structure Flow (φ : MvPolynomial Coord E →ₐ[E] Φ) (d₀ : Derivation ℤ E E)
    (D₀ : Derivation ℤ Φ Φ) : Prop where
  start : ∀ c,D₀ (algebraMap E Φ c)=algebraMap E Φ (d₀ c)
  next : ∀ i : Coord,∀ h : i<3,D₀ (axis φ i)=axis φ ⟨i.val+1,by omega⟩

theorem has_flow (hd : Follows φ H d₀ δ) (hn : φ (pderiv 3 H)≠0) :
    ∃ D₀,Flow φ d₀ D₀ ∧ ∀ z,δ z=0 → D₀ z=0 := by
  let z := φ (pderiv 3 H)
  have he (P : MvPolynomial Coord E) :
      (z⁻¹ • δ) (φ P)=z⁻¹*φ (Deck.shift d₀ H P) := congrArg (z⁻¹ * ·) (hd P)
  refine ⟨z⁻¹ • δ,⟨?_,?_⟩,fun x hx => by rw [smul_apply,hx,smul_zero]⟩
  · intro c
    rw [←φ.commutes,←φ.commutes,he,Deck.shift,Implicit.delta]
    change z⁻¹*φ (dr d₀ _ _ (C c))=φ (C (d₀ c))
    rw [dr_C,map_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
  intro i hi
  rw [axis,he,Deck.shift,Implicit.delta,dr_X,Implicit.W,ite_eq_right hi.ne,sub_zero,
    after,dite_eq_left hi,map_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
  rfl

end Aster71.Plane
end
end

end
end UnitArc028

section UnitJointToll
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

theorem jump_score (hf : f ≠ 0) {x : Φ} (hs : score v 0 f < v.val x) :
    score v 0 f + 1 ≤ v.val x := by
  obtain ⟨j,_,he,_⟩ := v.first 0 hf
  rw [zero_mul, add_zero] at he
  rw [←he] at hs ⊢
  exact v.jump hs

theorem discrete_shift (hz : Holds v z 0) (hμ : 0 < μ) (hf : f ≠ 0)
    (he : 0 ≤ η) (ht : η*lift v μ z f ≤ 1) :
    Prices v η (taylor z f) f.natDegree (score v 0 f) (lift v μ z f) := by
  have hp := price_shift hz hμ hf
  refine ⟨hp.low,hp.high,hp.plain,fun i hi => ?_⟩
  rcases le_or_gt (lift v μ z f) (i:ℚ) with h|h
  · linarith only [hp.plain i hi,mul_le_mul_of_nonneg_left h he]
  have hj := jump_score hf (show score v 0 f < v.val ((taylor z f).coeff i) by
    linarith only [hp.tilt i hi,mul_lt_mul_of_pos_left h hμ])
  linarith only [hj,ht,mul_nonneg he (Nat.cast_nonneg (α:=ℚ) i)]

theorem moving_gain_capped (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hu : 0≤score v 0 h) (hh : h≠0) (hf : f∈parts h) (hl : h.natDegree≤l)
    (ha : 0<lift v μ z f) (he : coeffDer δ f≠0) :
    Holds v (moving δ h l a) (((min a (copies h f):ℕ):ℚ)*copies h f) := by
  have step (g) (hg : g ∈ parts h) :
      Holds v (trial δ h g l^quota δ h a g)
        (l*(copies h g*score v 0 g)+(if g=f then ((min a (copies h f):ℕ):ℚ)*copies h f else 0)) := by
    by_cases hgf : g=f
    · subst g
      rw [quota,ite_eq_left he,ite_eq_left rfl]
      refine ((strong_trial hv hz hc hμ hu hh hf hl ha).pow (min a (copies h f))).mono ?_
      have h₁ : ((min a (copies h f):ℕ):ℚ)≤copies h f := Nat.cast_le.mpr (min_le_right ..)
      have h₃ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
        (monic_nonpos v (good hh hf).2.1)
      have h₄ := mul_le_mul_of_nonpos_right h₁ h₃
      linarith only [h₄]
    rw [ite_eq_right hgf,add_zero]
    refine ((basic_trial hv hu g l).pow (quota δ h a g)).mono ?_
    have h₁ : (quota δ h a g:ℚ)≤copies h g := by exact_mod_cast (quota_le δ h a g).1
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
      (monic_nonpos v (good hh hg).2.1)
    rw [mul_left_comm (l:ℚ)]
    exact mul_le_mul_of_nonpos_right h₁ h₂
  have hs := Holds.prod step
  rw [sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left hf] at hs
  refine (((Holds.self v h.leadingCoeff).pow l).mul hs).mono ?_
  have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
  rw [score_sum _ hh] at h₁
  linarith only [h₁]

/-- The integral valuation upgrades any positive lift to a matching order of
the derivation resultant.  Below the unit threshold we rescale the tilt. -/
theorem paired_lift (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hf : f≠0) (ha : 0<lift v μ z f) :
    Holds v (resultant f (coeffDer δ f) f.natDegree f.natDegree)
      (2*f.natDegree*score v 0 f+lift v μ z f) := by
  rw [←resultant_shift f (show (coeffDer δ f).natDegree≤f.natDegree from turn_degree δ 1 _) z,
    shift_fixed hc]
  have aux {r : ℚ} (hp : Prices v r (taylor z f) f.natDegree (score v 0 f) (lift v μ z f))
      (hr : 0≤r) (h : 1≤r*lift v μ z f) :
      Holds v (resultant (taylor z f) (coeffDer δ (taylor z f)) f.natDegree f.natDegree)
        (2*f.natDegree*score v 0 f+lift v μ z f) := by
    refine (resultant_price hp (hp.steady hv) hr).mono ?_
    linarith only [mul_le_mul_of_nonneg_right h ha.le]
  rcases le_total 1 (μ*lift v μ z f) with he|_
  · exact aux (price_shift hz hμ hf) hμ.le he
  have hi := inv_mul_cancel₀ ha.ne'
  exact aux (discrete_shift hz hμ hf (inv_nonneg.mpr ha.le) hi.le) (inv_nonneg.mpr ha.le) hi.ge

theorem trial_lift (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hu : 0≤score v 0 h) (hh : h≠0) (hf : f∈parts h) (hl : h.natDegree≤l) :
    Holds v (trial δ h f l) (l*score v 0 f+copies h f*lift v μ z f) := by
  rcases (lift_nonneg hz hμ (good hh hf).1.ne_zero).eq_or_lt with he|ha
  · rw [←he,mul_zero,add_zero]
    exact basic_trial hv hu f l
  have h₁ := paired_lift hv hz hc hμ (good hh hf).1.ne_zero ha
  rw [trial_identity hh hf hl]
  refine ((((Holds.nat v _).pow _).mul (h₁.pow _)).mul (simple_price _ _ _)).mono ?_
  obtain ⟨hd,hs⟩ := rest_formula v hh hf
  rw [hd,hs]
  have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) f.natDegree) hu
  have h₃ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (monic_nonpos v (good hh hf).2.1)
  linarith only [h₂,h₃]

theorem trial_sum (hv : Steady v δ) (hz : Holds v z 0) (hc : δ z=0) (hμ : 0<μ)
    (hu : 0≤score v 0 h) (hh : h≠0) (hl : h.natDegree≤l) (a : ℕ) :
    Holds v (moving δ h l a)
      (∑ f∈parts h,(quota δ h a f:ℚ)*(copies h f*lift v μ z f)) := by
  have step (f) (hf : f ∈ parts h) :
      Holds v (trial δ h f l^quota δ h a f)
        (l*(copies h f*score v 0 f)+(quota δ h a f:ℚ)*(copies h f*lift v μ z f)) := by
    refine ((trial_lift hv hz hc hμ hu hh hf hl).pow (quota δ h a f)).mono ?_
    have h₁ : (quota δ h a f:ℚ)≤copies h f := by exact_mod_cast (quota_le δ h a f).1
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) l)
      (monic_nonpos v (good hh hf).2.1)
    linarith only [mul_le_mul_of_nonpos_right h₁ h₂]
  have hs := Holds.prod step
  rw [sum_add_distrib,←mul_sum] at hs
  refine (((Holds.self v h.leadingCoeff).pow l).mul hs).mono ?_
  have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) l) hu
  rw [score_sum _ hh] at h₁
  linarith only [h₁]

theorem collision_diagonal (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0) (hl : h.natDegree≤l) :
    Holds v (collision h l) (2*l*score v 0 h+μ*((lift v μ z h)^2-
      ∑ f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f))) := by
  have hp : Holds v (cluster h)
      (∑ f∈parts h,∑ g∈parts h,((copies h f*copies h g:ℕ):ℚ)*price v μ z f g) := by
    unfold cluster
    refine Holds.prod fun f hf => Holds.prod fun g hg => ?_
    exact (pulse_price hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
  rw [total_price _ _ _ hh] at hp
  refine (((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
  have h₂ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (total_nonpos v hh)
  push_cast
  linarith only [h₂]

theorem charge_joint (hμ : 0<μ) (ha : 0≤α) (ht : α<τ)
    (hy : τ*β≤τ*α*γ+(τ-α)*η)
    (hx : 2*κ*ω+μ*(γ^2-β)≤q₀)
    (hs : μ*τ*(τ-α)≤2*κ*ω+μ*(γ^2-α*γ)) :
    1 ≤ q₀/(μ*τ*(τ-α)) + η/(τ*τ) := by
  have ht' := ha.trans_lt ht
  have hp := sub_pos.mpr ht
  have hc : τ*μ*τ*(τ-α) ≤ τ*q₀+μ*(τ-α)*η := by
    linarith only [mul_le_mul_of_nonneg_left hy hμ.le,
      mul_le_mul_of_nonneg_left hx ht'.le,mul_le_mul_of_nonneg_left hs ht'.le]
  field_simp
  <;> linarith only [hc]

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

theorem Local.combined (hv : Local v φ.toRingHom u) (hd : Steady v δ) (hc : δ z=0)
    (hz : Holds v z 0) (hz' : IsAlgebraic E z) (hμ : 0<μ) (hh : h≠0)
    (hu : 0≤score v 0 h) (hl : h.natDegree≤l) (he : h.eval z≠0)
    (hm : Guarded E δ h a) (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : slanted φ u μ τ z h) :
    ∀ (x y : ℚ), 0 ≤ x → 0 ≤ y →
      v.val (collision h l) ≤ x → v.val (moving δ h l ⌈τ⌉₊) ≤ y →
      collision h l ≠ 0 → moving δ h l ⌈τ⌉₊ ≠ 0 →
      (a:ℚ) < τ → 1 ≤ x/(μ*τ*(τ-a)) + y/(τ*τ) := by
  intro x y hx hy hxy hyx hn₁ hn₂ hlt
  have ht := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
  have h₁ := mul_pos (mul_pos hμ ht) (sub_pos.mpr hlt)
  have h₂ := mul_pos ht ht
  by_cases hy' : τ*τ ≤ y
  · exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr hy')
  have h₃ := hv.sloped hz hh hu hs
  let A := ⌈τ⌉₊
  have hA : τ ≤ (A:ℚ) := Nat.le_ceil _
  have hy₀ := (trial_sum hd hz hc hμ hu hh hl A hn₂).trans hyx
  have hx₀ := (collision_diagonal hz hμ hh hl hn₁).trans hxy
  have hsup := supporting hu hμ.le (Nat.cast_nonneg _) ha hl' (β:=lift v μ z h)
    (by rw [gain_eq hμ,gain,add_sub_cancel];exact h₃)
  apply charge_joint hμ (Nat.cast_nonneg _) hlt _ hx₀ hsup
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy₀ (sub_nonneg.mpr hlt.le)))
  rw [lift_sum _ _ _ hh,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun f hf => ?_
  have hg := lift_nonneg hz hμ (good hh hf).1.ne_zero
  rcases hg.eq_or_lt with hz₀|hp
  · simp [←hz₀]
  have hpos := mul_nonneg (Nat.cast_nonneg (α:=ℚ) (copies h f)) hp.le
  rcases le_or_gt (copies h f) a with hba|hb
  · have hb' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hba : (copies h f:ℚ)≤a) ht.le
    have hq := mul_nonneg (sub_nonneg.mpr hlt.le) (mul_nonneg
      (Nat.cast_nonneg (α:=ℚ) (quota δ h A f)) hpos)
    linarith only [mul_le_mul_of_nonneg_right hb' hpos,hq]
  have hd' : coeffDer δ f≠0 := by
    intro hd₀
    have he' : f.eval z≠0 := by
      obtain ⟨r,hr⟩ := (good hh hf).2.2
      intro he₀
      exact he (by rw [hr,Polynomial.eval_mul,he₀,zero_mul])
    exact hp.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb))
  have hb' : (copies h f:ℚ) ≤ τ := by
    by_contra! hbig
    have hm' := (moving_gain_capped (a:=A) hd hz hc hμ hu hh hf hl hp hd' hn₂).trans hyx
    rw [Nat.cast_min] at hm'
    exact hy' ((mul_le_mul (le_min hA hbig.le) hbig.le ht.le
      (ht.le.trans (le_min hA hbig.le))).trans hm')
  rw [quota,ite_eq_left hd',Nat.cast_min,min_eq_right (hb'.trans hA)]
  have hq := mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α:=ℚ) a)
  linarith only [mul_le_mul_of_nonneg_right hq hpos]

end Aster71.Gauge
end
end UnitJointToll

section UnitJointDeck
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

theorem Setting.totalOrder (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hp : Asymptotic φ B₀.S B₀.T a b S) (hm : x∈S) (hx : x≠0)
    (hs : I₁⊆I₀) :
    (∑ z∈I₁,(v₀ z).val x) ≤ A₀/720 * charge B₀ l₀ b₀ u₀ a b := by
  obtain ⟨y,c,hy,hp⟩ := hp
  refine coefficient_le (c:=∑ z∈I₁,(v₀ z).val y) (d:=A₀/720 * charge B₀ l₀ b₀ u₀ c c) ?_
  intro n
  have hn := mul_ne_zero hy (pow_ne_zero n hx)
  have hu := hb.order_bound (hp n _ (Submodule.pow_mem_pow _ hm n)) hn hs
  rw [charge_add,charge_mul] at hu
  have hv' : (∑ z∈I₁,((v₀ z).val y+n*(v₀ z).val x)) ≤ ∑ z∈I₁,(v₀ z).val (y*x^n) :=
    Finset.sum_le_sum fun z hz => ((Holds.self _ _).mul ((Holds.self (v₀ z) x).pow n)) hn
  rw [sum_add_distrib,←mul_sum] at hv'
  linarith only [hu,hv']

theorem Setting.sumPlus (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hp : Asymptotic φ B₀.S B₀.T a b S) (hm : x∈S) (hx : x≠0)
    (hs : I₁⊆I₀) :
    (∑ z∈I₁,max 0 ((v₀ z).val x)) ≤ A₀/720 * charge B₀ l₀ b₀ u₀ a b := by
  have ht := hb.totalOrder hp hm hx
    ((filter_subset (fun z => 0 ≤ (v₀ z).val x) I₁).trans hs)
  rw [sum_filter] at ht
  simpa only [max_def] using ht

def shared (l k : ℕ) (μ τ M N : ℚ) :=
  (l:ℚ)+2*l*M/(μ*τ*(τ-k))+(2*l*M+(⌈τ⌉₊:ℚ)*l*N)/(τ*τ)

variable {d₀ : Derivation ℤ E E}

theorem Setting.combined [CharP Φ 2130706433]
    (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hf : Fractions φ.toRingHom) (hd : Follows φ H d₀ δ)
    (hi : Function.Injective ζ) (hz : ∀ z,d₀ (ζ z)=0)
    (ha : ∀ z∈I₀,Aligned d₀ (j₀ z) 3) (hs : b₀-1≤s) (ht : u₀-3+1≤t)
    (hh : h≠0) (hp : h∈Banner.roof φ l a b n) (hl : l<2130706433)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hguard : Guarded E δ h k)
    (hslant : ∀ z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h) :
    (I₀.card:ℚ) ≤ shared l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t) := by
  have hcap := main_cap hb.scene.standard hp
  have hlen := (Banner.mem_palette.mp hp).1
  let I := I₀.filter fun z => h.eval (algebraMap E Φ (ζ z))≠0
  let J₀ := I₀.filter fun z => h.eval (algebraMap E Φ (ζ z))=0
  have hsI : I ⊆ I₀ := filter_subset ..
  have ht₀ : J₀.card ≤ l := by
    have hg := (algebraMap E Φ).injective.comp hi
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
      (fun z hz => (mem_filter.mp hz).2)).trans hlen
  have hsplit : J₀.card + I.card = I₀.card :=
    card_filter_add_card_filter_not (s:=I₀) _
  have hg := hd.growth hb.scene.standard hb.model.law hs ht hcap
  have he := collision_ne hh (hlen.trans_lt hl) l
  have he' := moving_ne hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
  have hx := hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
    (collision_space E hh hlen) he hsI
  have hy := hb.sumPlus (moving_cost hf hh hlen ⌈τ⌉₊ hcap hg)
    (moving_space E hh δ l ⌈τ⌉₊) he' hsI
  rw [charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
  rw [charge_add,charge_mul,charge_mul] at hy
  push_cast at hy
  let L := collision h l
  let R := moving δ h l ⌈τ⌉₊
  let x := fun z => max 0 ((v₀ z).val L)
  let y := fun z => max 0 ((v₀ z).val R)
  have h₁ : (∑ z∈I,x z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b := by
    unfold ticket x L
    linarith only [hx]
  have h₂ : (∑ z∈I,y z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
      (⌈τ⌉₊:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t := by
    unfold ticket y R
    linarith only [hy]
  have h₃ : ∀ z ∈ I, 1 ≤ x z/(μ*τ*(τ-k)) + y z/(τ*τ) := by
    intro z hI
    obtain ⟨hZ,hne⟩ := mem_filter.mp hI
    have hv := hb.points z hZ
    have hh₀ := hb.scene.orders z hZ
    rw [thick_one,aeval_eq_eval] at hh₀
    exact hv.combined (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
      (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
      hguard hk.le hτ (hslant z hZ) (x z) (y z)
      (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk
  have h₄ := sum_le_sum h₃
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
  have hpτ := lt_of_le_of_lt (Nat.cast_nonneg _) hk
  rw [←hsplit,Nat.cast_add,shared,add_assoc]
  refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
  · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
  exact div_le_div_of_nonneg_right h₂ (by positivity)

end Aster71.Deck
end
end UnitJointDeck

section UnitFacetToll
set_option autoImplicit false

section DiscretePulse
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

/-! A coefficient strictly above the minimum is at least one whole
valuation step above it. This permits rescaling the shifted prices until
the gain reaches one, separately for every pair of factors. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {Φ : Type} [Field Φ] {f g h : Polynomial Φ} {a b i k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {μ τ α β η : ℚ}

private theorem pulse_shift_discrete (f g : Polynomial Φ) (z : Φ) :
    pulse f g = resultant (taylor z f) (taylor z (if f = g then derivative g else g))
      f.natDegree g.natDegree :=
  (resultant_shift f (partner_degree f g) z).symm

theorem lift_second (hz : Holds v z 0) (hμ : 0 < μ) (hc : μ ≤ 1/46)
    (hf : f ≠ 0) (h : 1 < lift v μ z f) : 2 ≤ lift v μ z f := by
  obtain ⟨i,hi,he,_⟩ := v.first μ (taylor_ne z hf)
  have he' := gain_eq hμ v z f
  rw [gain,←he] at he'
  have hv := (price_shift hz hμ hf).plain i hi
  by_cases hu : 2 ≤ i
  · apply le_of_mul_le_mul_left _ hμ
    have hu' : (2:ℚ) ≤ i := by exact_mod_cast hu
    linarith only [mul_le_mul_of_nonneg_left hu' hμ.le,hv,he']
  have hi' : (i:ℚ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
  have hg := jump_score hf (show score v 0 f < v.val ((taylor z f).coeff i) by
    linarith only [mul_lt_mul_of_pos_left (hi'.trans_lt h) hμ,he'])
  apply le_of_mul_le_mul_left _ hμ
  linarith only [hg,hc,he',mul_nonneg hμ.le (Nat.cast_nonneg (α:=ℚ) i)]

def smallPart (x : ℚ) : ℚ := if x ≤ 1 then x else 0

theorem small_limits (hx : 0 ≤ α) :
    0 ≤ smallPart α ∧ smallPart α ≤ α ∧ smallPart α ≤ 1 := by
  unfold smallPart
  split <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem discrete_diag (hz : Holds v z 0) (hμ : 0 < μ) (hc : μ ≤ 1/46)
    (hf : f ≠ 0) :
    Holds v (pulse f f)
      (price v μ z f f + μ*(smallPart (lift v μ z f) * smallPart (lift v μ z f)) +
        μ*(lift v μ z f - 2*(smallPart (lift v μ z f))^2 -
          (lift v μ z f - smallPart (lift v μ z f))^2/40)) := by
  rcases le_or_gt (lift v μ z f) 1 with h|h
  · refine (pulse_plain hz hμ hf).mono ?_
    rw [smallPart,ite_eq_left h,price,ite_eq_left rfl]
    exact le_of_eq (by ring)
  rw [smallPart,ite_eq_right (not_le.mpr h)]
  rcases le_or_gt (lift v μ z f) 40 with ht|ht
  · have hl := lift_second hz hμ hc hf h
    have hl' := (lt_trans zero_lt_one h)
    have hp := discrete_shift hz hμ hf (inv_nonneg.mpr hl'.le) (inv_mul_cancel₀ hl'.ne').le
    have hd := hp.derivative_form (inv_pos.mpr hl')
    rw [max_eq_right (sub_nonneg.mpr h.le)] at hd
    rw [pulse_shift_discrete f f z,ite_eq_left rfl,taylor_derivative]
    refine (resultant_price hp hd (inv_nonneg.mpr hl'.le)).mono ?_
    rw [price,ite_eq_left rfl,←mul_assoc (lift v μ z f)⁻¹,inv_mul_cancel₀ hl'.ne']
    have hh := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)
    have hh' := mul_le_mul_of_nonneg_right hc (sq_nonneg (lift v μ z f))
    linarith only [hh,hh',hl]
  refine (pulse_price hz hμ hf hf).mono ?_
  rw [zero_mul,mul_zero,add_zero]
  refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hμ.le ?_)
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤lift v μ z f by linarith)]

theorem discrete_pair (hz : Holds v z 0) (hμ : 0 < μ) (hc : μ ≤ 1/46)
    (hf : f ≠ 0) (hg : g ≠ 0) (hne : g ≠ f) :
    Holds v (pulse f g)
      (price v μ z f g + μ*(smallPart (lift v μ z f)*smallPart (lift v μ z g))) := by
  by_cases hx : lift v μ z f ≤ 1
  · by_cases hy : lift v μ z g ≤ 1
    · have hp := discrete_shift hz hμ hf (zero_le_one : (0:ℚ) ≤ 1) (by simpa using hx)
      have hq := discrete_shift hz hμ hg (zero_le_one : (0:ℚ) ≤ 1) (by simpa using hy)
      rw [pulse_shift_discrete f g z,ite_eq_right (Ne.symm hne)]
      refine (resultant_price hp hq zero_le_one).mono ?_
      rw [price,ite_eq_right hne,smallPart,ite_eq_left hx,smallPart,ite_eq_left hy]
      have hn := mul_nonneg (lift_nonneg hz hμ hf) (lift_nonneg hz hμ hg)
      linarith only [mul_le_mul_of_nonneg_right hc hn,hn]
    simpa only [smallPart,ite_eq_right hy,mul_zero,add_zero] using pulse_price hz hμ hf hg
  simpa only [smallPart,ite_eq_right hx,zero_mul,mul_zero,add_zero] using pulse_price hz hμ hf hg

end Aster71.Gauge
end
end DiscretePulse

section DiscreteLoss
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false

/-! Sum the extra orders for distinct small lifts before paying for
the diagonal. The remaining loss is bounded by a completed square. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {Φ : Type} [Field Φ] {f g h : Polynomial Φ} {a b i k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {μ τ α β η : ℚ}

theorem small_loss {ι : Type} (I : Finset ι) (liftSum S : ι → ℚ) (q : ℚ)
    (h : ∀ i ∈ I, 0 ≤ S i ∧ S i ≤ liftSum i ∧ S i ≤ q) :
    (∑ i∈I, (2*(S i)^2 + (liftSum i - S i)^2/40)) - (∑ i∈I, S i)^2 ≤
      q^2 + ((∑ i∈I, liftSum i)-q)^2/39 := by
  classical
  let U := ∑ i∈I, S i
  let V := ∑ i∈I, (liftSum i - S i)
  have hv : V = (∑ i∈I, liftSum i) - U := sum_sub_distrib liftSum S
  have hn (i) (hi : i∈I) : 0 ≤ liftSum i - S i := sub_nonneg.mpr (h i hi).2.1
  have hs : (∑ i∈I, (2*(S i)^2 + (liftSum i - S i)^2/40)) ≤
      ∑ i∈I, (2*q*S i + V*(liftSum i-S i)/40) := by
    refine sum_le_sum fun i hi => ?_
    have h₁ := mul_le_mul_of_nonneg_right (h i hi).2.2 (h i hi).1
    have h₂ := mul_le_mul_of_nonneg_right (show liftSum i - S i ≤ V from single_le_sum hn hi) (hn i hi)
    nlinarith only [h₁,h₂]
  conv_rhs at hs => rw [sum_add_distrib,←sum_div,←mul_sum,←mul_sum]
  change _ ≤ 2*q*U+V*V/40 at hs
  have he : (∑ i∈I, liftSum i) = U+V := by linarith only [hv]
  rw [he]
  change _ - U^2 ≤ q^2 + (U+V-q)^2/39
  nlinarith only [hs,sq_nonneg (40*(U-q)+V)]

theorem discrete_base (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ)
    (hc : μ ≤ 1/46) (hh : h≠0) (hl : h.natDegree≤l) :
    Holds v (collision h l) (2*l*score v 0 h +
      μ*((lift v μ z h)^2-(a:ℚ)^2-(lift v μ z h-a)^2/39)) := by
  let liftSum := fun f => (copies h f:ℚ)*lift v μ z f
  let S := fun f => (copies h f:ℚ)*smallPart (lift v μ z f)
  let T := fun f => 2*(S f)^2+(liftSum f-S f)^2/40
  let D := fun f => (copies h f:ℚ)*liftSum f-T f
  have hp : Holds v (cluster h)
      (∑ f∈parts h,∑ g∈parts h,(((copies h f*copies h g:ℕ):ℚ)*price v μ z f g+
        μ*(S f*S g)+(if g=f then μ*D f else 0))) := by
    unfold cluster
    refine Holds.prod fun f hf => Holds.prod fun g hg => ?_
    by_cases he : g=f
    · subst g
      rw [ite_eq_left rfl]
      refine ((discrete_diag hz hμ hc (good hh hf).1.ne_zero).pow _).mono ?_
      unfold D T S liftSum
      push_cast
      exact le_of_eq (by ring)
    rw [ite_eq_right he,add_zero]
    refine ((discrete_pair hz hμ hc (good hh hf).1.ne_zero (good hh hg).1.ne_zero he).pow _).mono ?_
    unfold S
    push_cast
    exact le_of_eq (by ring)
  have hd (f) (hf : f∈parts h) :
      (∑ g∈parts h,if g=f then μ*D f else 0)=μ*D f := by rw [sum_ite_eq',ite_eq_left hf]
  have hS : (∑ f∈parts h,∑ g∈parts h,μ*(S f*S g)) = μ*(∑ f∈parts h,S f)^2 := by
    simp_rw [←mul_sum]
    rw [←sum_mul,pow_two]
  simp only [sum_add_distrib] at hp
  rw [sum_congr rfl hd,total_price _ _ _ hh,hS,←mul_sum] at hp
  have hD : (∑ f∈parts h,D f) = (∑ f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f)) -
      (∑ f∈parts h,T f) := sum_sub_distrib (fun f => (copies h f:ℚ)*liftSum f) T
  rw [hD] at hp
  refine (((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
  have hT : (∑ f∈parts h,T f) - (∑ f∈parts h,S f)^2 ≤
      (a:ℚ)^2 + (lift v μ z h-a)^2/39 := by
    rw [lift_sum v μ z hh]
    apply small_loss (parts h) liftSum S a
    intro f hf
    have hx := lift_nonneg hz hμ (good hh hf).1.ne_zero
    obtain ⟨h₁,h₂,h₃⟩ := small_limits hx
    refine ⟨mul_nonneg (Nat.cast_nonneg _) h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _),?_⟩
    rcases hx.eq_or_lt with he|he
    · unfold S
      rw [←he,smallPart,ite_eq_left zero_le_one,mul_zero]
      positivity
    have ha : (copies h f:ℚ) ≤ a := by exact_mod_cast ht f hf he
    exact (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) (copies h f))).trans
      (by simpa using ha)
  have h₂ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (total_nonpos v hh)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hT hμ.le,h₂]

def discreteWidth (τ k : ℚ) := (38*τ+40*k)/39

theorem discreteRetained (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ)
    (hc : μ ≤ 1/46) (hh : h≠0) (hl : h.natDegree≤l) (hu : 0≤score v 0 h)
    (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : μ*τ≤score v μ (taylor z h)) :
    Holds v (collision h l) (μ*discreteWidth τ a*(τ-a)) := by
  refine (discrete_base ht hz hμ hc hh hl).mono ?_
  have hw : μ*τ≤score v 0 h+μ*lift v μ z h := by rw [gain_eq hμ,gain,add_sub_cancel]; exact hs
  have hn := (Nat.cast_nonneg (α:=ℚ) a).trans ha
  have h₁ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 76*τ+2*a by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (show 76*τ+2*a ≤ 78*(l:ℚ) by linarith only [ha,hl']) hu
  have h₃ := mul_nonneg hμ.le (sq_nonneg (lift v μ z h-τ))
  unfold discreteWidth
  linarith only [h₁,h₂,h₃]

end Aster71.Gauge
end
end DiscreteLoss

section FacetToll
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

def shiftWidth (μ τ k : ℚ) :=
  if μ ≤ 1/46 then discreteWidth τ k else 2*k

theorem shiftWidth_pos (μ : ℚ) (ht : 0 < τ) (ha : 0 < α) :
    0 < shiftWidth μ τ α := by
  unfold shiftWidth discreteWidth
  split <;> positivity

theorem shiftWidth_mono (μ τ : ℚ) (ha : α ≤ β) :
    shiftWidth μ τ α ≤ shiftWidth μ τ β := by
  unfold shiftWidth discreteWidth
  split <;> linarith only [ha]

theorem shiftedRetained (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ)
    (hh : h≠0) (hl : h.natDegree≤l) (hu : 0≤score v 0 h)
    (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : μ*τ≤score v μ (taylor z h)) :
    Holds v (collision h l) (μ*shiftWidth μ τ a*(τ-a)) := by
  unfold shiftWidth
  split
  next hc => exact discreteRetained ht hz hμ hc hh hl hu ha hl' hs
  exact strongRetained ht hz hμ hh hl hu ha hl' hs

/-- The local retention ratio dominates the difference of the two squared multiplicities. -/
theorem width_ratio (hμ : 0<μ) (hk : 0<α) (ha : α≤β) (hb : β≤τ) :
    (τ*τ-β*β)*(μ*shiftWidth μ τ α*(τ-α)) ≤
      μ*shiftWidth μ τ β*(τ-β)*(τ*τ) := by
  have hτ := hk.trans_le (ha.trans hb)
  have hw : (τ+β)*shiftWidth μ τ α ≤ shiftWidth μ τ β*(τ+α) := by
    unfold shiftWidth discreteWidth
    split <;> nlinarith only [mul_le_mul_of_nonneg_left ha hτ.le]
  have h := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (ha.trans hb))
  have h' : (τ+α)*(τ-α) ≤ τ*τ := by nlinarith only [sq_nonneg α]
  have hc := mul_le_mul_of_nonneg_left h' (shiftWidth_pos μ hτ (hk.trans_le ha)).le
  rw [mul_assoc (shiftWidth μ τ β)] at h
  have hh := mul_le_mul_of_nonneg_left (h.trans hc) (sub_nonneg.mpr hb)
  linarith only [mul_le_mul_of_nonneg_left hh hμ.le]

theorem Local.facet (hv : Local v φ.toRingHom u) (hd : Steady v δ) (hc : δ z=0)
    (hz : Holds v z 0) (hz' : IsAlgebraic E z) (hμ : 0<μ) (hh : h≠0)
    (hu : 0≤score v 0 h) (hl : h.natDegree≤l) (he : h.eval z≠0)
    (hm : Guarded E δ h a) (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : slanted φ u μ τ z h) :
    ∀ (x y : ℚ), 0 ≤ x → 0 ≤ y →
      v.val (collision h l) ≤ x → v.val (moving δ h l ⌈τ⌉₊) ≤ y →
      collision h l ≠ 0 → moving δ h l ⌈τ⌉₊ ≠ 0 →
      0<a → (a:ℚ) < τ → 1 ≤ x/(μ*shiftWidth μ τ a*(τ-a)) + y/(τ*τ) := by
  intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
  have ht := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
  have h₁ := mul_pos (mul_pos hμ (shiftWidth_pos μ ht (by exact_mod_cast ha₀ : (0:ℚ)<a))) (sub_pos.mpr hlt)
  have h₂ : 0 < τ*τ := by positivity
  have h₃ := hv.sloped hz hh hu hs
  by_cases ht' : free v μ z h a
  · have hr := (shiftedRetained ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
    exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂.le)
  let F := (parts h).filter (fun f => 0 < lift v μ z f)
  have ha' : ∃ f ∈ F, a < copies h f := by
    unfold free at ht'
    push Not at ht'
    obtain ⟨f,hf,hg,hb⟩ := ht'
    exact ⟨f,mem_filter.mpr ⟨hf,hg⟩,hb⟩
  obtain ⟨g,hg,hb⟩ := ha'
  obtain ⟨f,hf,hmax⟩ := exists_max_image F (copies h) ⟨g,hg⟩
  have hb' := hb.trans_le (hmax g hg)
  obtain ⟨hf,hg⟩ := mem_filter.mp hf
  have hfree : free v μ z h (copies h f) := fun j hj pos =>
    hmax j (mem_filter.mpr ⟨hj,pos⟩)
  have hd' : coeffDer δ f≠0 := by
    intro hd₀
    have he' : f.eval z≠0 := by
      obtain ⟨r,hr⟩ := (good hh hf).2.2
      intro he₀
      exact he (by rw [hr,Polynomial.eval_mul,he₀,zero_mul])
    exact hg.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb'))
  have hm' := (moving_gain_capped (a:=⌈τ⌉₊) hd hz hc hμ hu hh hf hl hg hd' hn₂).trans hyx
  have hcast : τ ≤ (⌈τ⌉₊:ℚ) := Nat.le_ceil _
  rw [Nat.cast_min] at hm'
  by_cases ht'' : (copies h f:ℚ)≤τ
  · rw [min_eq_right (ht''.trans hcast)] at hm'
    have hr := (shiftedRetained hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
    have hq := width_ratio hμ (show 0<(a:ℚ) by exact_mod_cast ha₀)
      (by exact_mod_cast hb'.le : (a:ℚ) ≤ copies h f) ht''
    have hz₂ : (τ*τ-(copies h f:ℚ)*copies h f)/(τ*τ) ≤ x/(μ*shiftWidth μ τ a*(τ-a)) := by
      rw [div_le_div_iff₀ h₂ h₁]
      exact hq.trans (mul_le_mul_of_nonneg_right hr h₂.le)
    refine le_trans ?_ (add_le_add hz₂ (div_le_div_of_nonneg_right hm' h₂.le))
    rw [← add_div,sub_add_cancel,div_self h₂.ne']
  have hh' := le_of_not_ge ht''
  exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr
    ((mul_le_mul (le_min hcast hh') hh' ht.le (ht.le.trans (le_min hcast hh'))).trans hm'))

end Aster71.Gauge
end
end FacetToll

section FacetDeck
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

def sharpened (l k : ℕ) (μ τ M N : ℚ) :=
  (l:ℚ)+2*l*M/(μ*shiftWidth μ τ k*(τ-k))+(2*l*M+(⌈τ⌉₊:ℚ)*l*N)/(τ*τ)

variable {d₀ : Derivation ℤ E E}

theorem Setting.facet [CharP Φ 2130706433]
    (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hf : Fractions φ.toRingHom) (hd : Follows φ H d₀ δ)
    (hi : Function.Injective ζ) (hz : ∀ z,d₀ (ζ z)=0)
    (ha : ∀ z∈I₀,Aligned d₀ (j₀ z) 3) (hs : b₀-1≤s) (ht : u₀-3+1≤t)
    (hh : h≠0) (hp : h∈Banner.roof φ l a b n) (hl : l<2130706433)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hguard : Guarded E δ h k)
    (hslant : ∀ z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h) :
    (I₀.card:ℚ) ≤ sharpened l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t) := by
  have hcap := main_cap hb.scene.standard hp
  have hlen := (Banner.mem_palette.mp hp).1
  let I := I₀.filter fun z => h.eval (algebraMap E Φ (ζ z))≠0
  let J₀ := I₀.filter fun z => h.eval (algebraMap E Φ (ζ z))=0
  have hsI : I ⊆ I₀ := filter_subset ..
  have ht₀ : J₀.card ≤ l := by
    have hg := (algebraMap E Φ).injective.comp hi
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
      (fun z hz => (mem_filter.mp hz).2)).trans hlen
  have hsplit : J₀.card + I.card = I₀.card :=
    card_filter_add_card_filter_not (s:=I₀) _
  have hg := hd.growth hb.scene.standard hb.model.law hs ht hcap
  have he := collision_ne hh (hlen.trans_lt hl) l
  have he' := moving_ne hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
  have hx := hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
    (collision_space E hh hlen) he hsI
  have hy := hb.sumPlus (moving_cost hf hh hlen ⌈τ⌉₊ hcap hg)
    (moving_space E hh δ l ⌈τ⌉₊) he' hsI
  rw [charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
  rw [charge_add,charge_mul,charge_mul] at hy
  push_cast at hy
  let L := collision h l
  let R := moving δ h l ⌈τ⌉₊
  let x := fun z => max 0 ((v₀ z).val L)
  let y := fun z => max 0 ((v₀ z).val R)
  have h₁ : (∑ z∈I,x z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b := by
    unfold ticket x L
    linarith only [hx]
  have h₂ : (∑ z∈I,y z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
      (⌈τ⌉₊:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t := by
    unfold ticket y R
    linarith only [hy]
  have h₃ : ∀ z ∈ I, 1 ≤ x z/(μ*shiftWidth μ τ k*(τ-k)) + y z/(τ*τ) := by
    intro z hI
    obtain ⟨hZ,hne⟩ := mem_filter.mp hI
    have hv := hb.points z hZ
    have hh₀ := hb.scene.orders z hZ
    rw [thick_one,aeval_eq_eval] at hh₀
    exact hv.facet (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
      (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
      hguard hk.le hτ (hslant z hZ) (x z) (y z)
      (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ hk
  have h₄ := sum_le_sum h₃
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
  have hpτ := lt_of_le_of_lt (Nat.cast_nonneg _) hk
  have hW := shiftWidth_pos μ hpτ (by exact_mod_cast hk₀ : (0:ℚ)<k)
  rw [←hsplit,Nat.cast_add,sharpened,add_assoc]
  refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
  · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
  exact div_le_div_of_nonneg_right h₂ (by positivity)

end Aster71.Deck
end
end FacetDeck
end UnitFacetToll
