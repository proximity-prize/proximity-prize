import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Lie
import ProximityPrize.SubmissionLower.FS16FastScalar27
set_option Elab.async false

/- Arc028 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.





set_option linter.all false
set_option Elab.async false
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
namespace FS16Aster71.Deck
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

end FS16Aster71.Deck
end
end

/- AsterDeckCount71 -/
section
/-! The local order of every nonzero section is summable over any regular subset. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Deck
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

end FS16Aster71.Deck
end
end

/- AsterDeckTrail71 -/
section
/-! Subtracting the multiplicity against both resultant factors bounds the total moving cost. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Deck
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

end FS16Aster71.Deck
end
end

/- AsterDeckPairs71 -/
section
/-! Two aggregate resultants charge the samples that are not constant label roots. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Deck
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

end FS16Aster71.Deck
end
end

/- AsterDeckShift71 -/
section
/-! One partial clears the differential equation for each successive coefficient derivative. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Deck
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

end FS16Aster71.Deck
end
end

/- AsterDeckSetting71 -/
section
/-! Pass from a regular collection of jets to a single upper bound for an interpolated polynomial. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Deck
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
    apply FS16Aster71.marked hm.prime _ (he z hz)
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

end FS16Aster71.Deck
end
end

/- AsterPlaneLead71 -/
section
/-! A nonzero first derivative of a vanishing polynomial gives a leading monomial relation. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Plane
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

end FS16Aster71.Plane
end
end

/- AsterPlaneRows71 -/
section
/-! A single leading relation reduces all monomials to two boundary strips. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Plane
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

end FS16Aster71.Plane
end
end

/- AsterPlaneProjection71 -/
section
/-! Project the polynomial and its last partial onto a plane over the other coordinates. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Plane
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

end FS16Aster71.Plane
end
end

/- AsterPlaneMatroid71 -/
section
/-! Every independent coordinate hyperplane can be used for testing algebraic constancy. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Plane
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

end FS16Aster71.Plane
end
end

/- AsterPlaneCapacity71 -/
section
/-! Over the remaining coordinates, a filtered section has at most linear dimension. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Plane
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

end FS16Aster71.Plane
end
end

/- AsterPlaneRibbon71 -/
section
/-! Bound independent products by passing to large powers with one shared denominator. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Plane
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

end FS16Aster71.Plane
end
end

/- AsterPlaneSpread71 -/
section
/-! A coefficient of a monic factor supplies a ribbon whose length is the factor multiplicity. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Plane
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

end FS16Aster71.Plane
end
end

/- AsterPlaneTensor71 -/
section
/-! Independent powers over a field remain independent blocks over a smaller field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Plane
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

end FS16Aster71.Plane
end
end

/- AsterPlaneDerive71 -/
section
/-! A derivative killing the base separates the first characteristic-many powers of a moving element. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Plane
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

end FS16Aster71.Plane
end
end

/- AsterPlaneVariation71 -/
section
/-! Derivatives detect variations larger than the permitted filtered dimension in characteristic p. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Plane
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

end FS16Aster71.Plane
end
end

/- AsterPlanePartial71 -/
section
/-! A free partial derivative and the normalized jet derivative extend to the section field. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Plane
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

end FS16Aster71.Plane
end
end

end
end

/- JointToll -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
noncomputable section
namespace FS16Aster71.Gauge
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

end FS16Aster71.Gauge
end
end

/- JointDeck -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace FS16Aster71.Deck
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

end FS16Aster71.Deck
end
end

/- ScalarGrid -/
set_option linter.all false
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.






set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000


open FS16Aster71

section

noncomputable section
namespace FS16Scalar7109.Biv
open FS16Aster71.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

theorem trunc_columns (hd : 0<d) (a w n : ℕ) :
    Contact.columns a w w d n=Contact.columns (min a (n/d)) w w d n := by
  unfold Contact.columns
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
    exact Contact.entry.mpr ⟨h₁.trans (min_le_left _ _),h₂⟩
  intro x hx he
  obtain ⟨h₁,h₂⟩ := Contact.entry.mp hx
  apply Nat.sub_eq_zero_of_le
  by_contra! h
  apply he
  exact Contact.entry.mpr ⟨le_min h₁ ((Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_comm];exact h.le)),h₂⟩

def columnsFast (a w d n : ℕ) :=
  let k := min a (n/d)
  n*massFast k w-d*degFast k w

theorem columns_fast (hd : 0<d) (ha : w≤a) (hw : d*w≤n) :
    Contact.columns a w w d n=columnsFast a w d n := by
  have hh := (Nat.le_div_iff_mul_le hd).mpr (show w*d≤n by rw [mul_comm];exact hw)
  rw [trunc_columns hd,linear_fast (le_min ha hh)
    (show d*min a (n/d)≤n from (Nat.mul_le_mul_left d (min_le_right _ _)).trans
      (Nat.mul_div_le n d))]
  rfl

theorem sources : Contact.TwoSurpluses := by
  constructor
  · rewrite [primary_cost,linear_fast (by decide) (by decide)]
    decide +kernel
  rewrite [cost_fast (by decide : 63000 ≤ 148213) 110060,
    linear_fast (a:=148213) (w:=20813) (by decide) (by decide),
    linear_fast (a:=146311) (w:=18851) (by decide) (by decide),
    linear_fast (a:=144293) (w:=16757) (by decide) (by decide),
    linear_fast (a:=142131) (w:=14495) (by decide) (by decide),
    linear_fast (a:=139780) (w:=12003) (by decide) (by decide),
    linear_fast (a:=137166) (w:=9164) (by decide) (by decide),
    linear_fast (a:=134148) (w:=5673) (by decide) (by decide),
    linear_fast (a:=146311) (w:=20813) (by decide) (by decide),
    linear_fast (a:=144293) (w:=18851) (by decide) (by decide),
    linear_fast (a:=142131) (w:=16757) (by decide) (by decide),
    linear_fast (a:=139780) (w:=14495) (by decide) (by decide),
    linear_fast (a:=137166) (w:=12003) (by decide) (by decide),
    linear_fast (a:=134148) (w:=9164) (by decide) (by decide),
    linear_fast (a:=130356) (w:=5673) (by decide) (by decide),
    linear_fast (a:=148213) (w:=63000) (by decide) (by decide)]
  decide +kernel

end FS16Scalar7109.Biv
end
end

section
noncomputable section
namespace FS16Aster71.Bevel.Flat
open FS16Aster71.Bevel FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {Y₀ : ℕ}

structure Plain (a w z p Y₀ m : ℕ) : Prop extends Fit a w z p Y₀ where
  third_full : w ≤ z
  pair_full : w ≤ p
  bound : 3*m+5*Y₀ ≤ 3*a+w

/-- Truncation only has to bound the effective gain, up to the remaining demand. -/
theorem edge_plain {A B C D T P W Z₀ J : ℕ}
    (hJ : J=C+2*D) (hS : B+2*C+3*D+s=W)
    (hA : T = min A s)
    (hw : 0 < m → 3*(m+s)+8*J ≤ 4*W)
    (hp : W ≤ P) (hz : W ≤ Z₀) :
    m-Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) = m-edge T (Z₀-D) := by
  rcases Nat.eq_zero_or_pos m with he|he
  · simp [he]
  let U := min m (edge T (Z₀-D))
  have h₁ : U ≤ m := min_le_left ..
  have h₂ : U ≤ 3*T := (min_le_right ..).trans (min_le_left ..)
  have h₃ := hw he
  have h₄ : U ≤ Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) := by
    have h₀ : U+2*J ≤ W := by omega
    unfold Tickets.pairedGain Tickets.gain Tickets.limit
    dsimp only
    repeat' first | apply le_min | rw [Nat.le_div_iff_mul_le (by decide)]
    all_goals omega
  have h₅ : Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) ≤ edge T (Z₀-D) := by
    let e := min (Z₀-D) (P-(C+D))
    have he : Tickets.pairedGain A B C s (Z₀-D) (P-(C+D)) ≤ Tickets.gain A B C s e := min_le_left ..
    have ht : Tickets.gain A B C s e ≤ edge T e := by
      rw [hA]
      rcases le_total A s with h|h
      · rw [min_eq_left h]
        exact min_le_left ..
      rw [min_eq_right h]
      exact (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
    refine (he.trans ht).trans ?_
    exact min_le_min le_rfl (Nat.add_le_add_left (min_le_left ..) _)
  unfold U at h₄
  omega

theorem wide_split (hn : h+3*q ≤ 3*n) (e : ℕ) :
    (∑ s ∈ range n,(h-level e s)) =
      (∑ s ∈ range n,spent e q h s) + rowGain e h q := by
  have ha := row_split (show h ≤ n+h by omega) (show q ≤ n+h by omega) e
  rw [sum_range_add,sum_range_add] at ha
  have hl : (∑ s ∈ range h, (h-level e (n+s))) = 0 := by
    refine sum_eq_zero fun s _ => ?_
    unfold level;omega
  have hr : (∑ s ∈ range h,spent e q h (n+s)) = 0 := by
    refine sum_eq_zero fun s _ => ?_
    unfold spent level
    split <;> omega
  rwa [hl,hr,add_zero,add_zero] at ha

theorem on_row (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1)
    (ht : t ≤ a-w-i+s+j)
    (ht' : min (a-w-i+s+j-t) s = q) :
    Tickets.Joint.fee w z p (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
      height a w i j m - (s+edge q (z-d)) := by
  have ha := h.tall
  have hw := h.narrow
  have h₀ := h.bound
  have h₁ := h.pair_full
  have h₂ := h.third_full
  have hm : w+d-2*j-s+2*(j-2*d)+3*d+s=w := by omega
  have hs' : w-(w+d-2*j-s+2*(j-2*d)+3*d)=s := by omega
  rw [Tickets.Joint.fee,Tickets.Joint.saved,hs',←Nat.sub_sub]
  rw [edge_plain (W:=w) (P:=p) (Z₀:=z) (J:=j) (by omega) hm ht'.symm
    (by omega) h₁ h₂]
  unfold height
  omega

theorem release_eq (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    Hinge.charge w z p m (point a w i j d s) = height a w i j m - ridge (z-d) s := by
  have hh := on_row h hi hj hd hs (t:=0) (q:=s) (by omega) (by omega)
  simp only [Nat.sub_zero] at hh
  exact hh

theorem take_eq (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) (hs : s < w+d-2*j+1) :
    paid a w z p Y₀ m (point a w i j d s) =
      if Y₀-i-j ≤ s then height a w i j m - ((Y₀-i-j)+ridge (z-d) (s-(Y₀-i-j))) else 0 := by
  have ha := h.tall
  have hw := h.narrow
  simp only [paid,kept_iff h.toFit hi hj hd hs]
  split
  next hv =>
    have hdg := (info h.toFit hi hj hd hs).1
    let r := offset (a+w-Y₀) (a-i)
    have hr : a-w-i+s+j-r=s-(Y₀-i-j) := by unfold r offset;omega
    rw [charge,hdg]
    have hh := on_row h hi hj hd hs (t:=r) (q:=s-(Y₀-i-j)) (by unfold r offset;omega)
      (by omega)
    unfold ridge
    rw [←add_assoc,Nat.add_sub_of_le hv]
    exact hh
  rfl

theorem point_sum (h : Plain a w z p Y₀ m) (hi : i < Y₀) (hj : j < Y₀-i)
    (hd : d < j/2+1) :
    (∑ s ∈ range (w+d-2*j+1), Hinge.charge w z p m (point a w i j d s)) =
      (∑ s ∈ range (w+d-2*j+1), paid a w z p Y₀ m (point a w i j d s)) +
        rowGain (z-d) (height a w i j m) (Y₀-i-j) := by
  have hh := h.bound
  have hw := h.narrow
  have he := wide_split (n:=w+d-2*j+1) (h:=height a w i j m) (q:=Y₀-i-j)
    (by unfold height;omega) (z-d)
  refine (sum_congr rfl fun s hs => release_eq h hi hj hd (mem_range.mp hs)).trans
    (he.trans (congrArg (fun n => n+rowGain (z-d) (height a w i j m) (Y₀-i-j)) ?_))
  exact sum_congr rfl fun s hs => (take_eq h hi hj hd (mem_range.mp hs)).symm

theorem displayed (h : Plain a w z p Y₀ m) :
    (∑ x ∈ (board w Y₀).image (display a w), Hinge.charge w z p m x) =
      (∑ x ∈ (board w Y₀).image (display a w), paid a w z p Y₀ m x) +
      savings a w z Y₀ m := by
  rw [sum_image (display_inj h.toFit),sum_image (display_inj h.toFit)]
  unfold board savings
  simp only [sum_sigma,display]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun d hd => point_sum h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd)

/-- Identity for the full top-degree correction. The two sides use the same
basis outside the listed rows. -/
theorem charge_sum (h : Plain a w z p Y₀ m) :
    (∑ x ∈ Hinge.pool a w z p,Hinge.charge w z p m x) =
      bill a w z p (a+w-Y₀) m + savings a w z Y₀ m := by
  have hs : tiles a w z p (a+w-Y₀) ⊆ Hinge.pool a w z p := by
    rw [tiles];exact filter_subset _ _
  have hp : ∑ x ∈ Hinge.pool a w z p,paid a w z p Y₀ m x = bill a w z p (a+w-Y₀) m := by
    rw [←sum_subset hs (f:=paid a w z p Y₀ m) (fun x _ hx => by rw [paid,if_neg hx])]
    exact sum_congr rfl fun x hx => by rw [paid,if_pos hx]
  have hv := board_inside h.toFit
  rw [←hp,←sum_sdiff hv,←sum_sdiff hv (f:=paid a w z p Y₀ m),displayed h,add_assoc]
  exact congrArg (fun n => n+_) (sum_congr rfl fun x hx => off_board h.toFit
    (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)

end FS16Aster71.Bevel.Flat
end
end

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
open FS16Aster71

section
noncomputable section
namespace FS16Aster71.Bevel.Flat
open FS16Aster71.Bevel FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {Y₀ : ℕ}

open FS16Aster71.Biv
variable {Y₁ δ : ℕ}

theorem Plain.lower (h : Plain a w z p Y₀ m) (hh : n ≤ m) : Plain a w z p Y₀ n := by
  have := h.bound
  exact ⟨h.toFit,h.third_full,h.pair_full,by omega⟩

theorem Plain.exact (h : Plain a w z p Y₀ m) :
    bulk a w z p m = bill a w z p (a+w-Y₀) m + fastLine a w Y₀ m := by
  have hz : surplus a w z Y₀ m = 0 := by
    refine sum_eq_zero ?_
    rintro ⟨i,j,d,r⟩ hv
    have ht := h.third_full
    have hr := h.bound
    have hw := h.narrow
    obtain ⟨hi,hj,hd,hh⟩ := mem_pocket.mp hv
    have hl : corner a w z m ⟨i,j,d,r⟩ = 0 := by
      change height a w i j m-r-4*(z-d) = 0
      unfold height; omega
    rw [hl];rfl
  unfold bulk
  rw [Flat.charge_sum h,split_gain,hz,add_zero,fastLine_eq]

def easy (a w y m : ℕ) := 2*w≤a ∧ 2*y≤w ∧ 3*m+5*y≤3*a+w
instance : Decidable (easy a w Y₀ m) := by unfold easy;infer_instance

theorem plain_of (h : easy a w Y₀ m) : Plain a w w w Y₀ m := by
  obtain ⟨ha,hy,hm⟩ := h
  exact ⟨⟨ha,hy,by omega,by omega⟩,le_rfl,le_rfl,hm⟩

def check (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && check p n

theorem checked {p : ℕ → Bool} (h : check p n = true) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
    · exact h.1
    exact ih h.2 he

def hotTest (a w m : ℕ) :=
  let n := max m (a+2*w)
  decide (w≤a ∧ costFast a w n ≤ n*massFast a w-degFast a w)
theorem hotTest_sound (h : hotTest a w m = true) :
    ∃ n,m≤n ∧ DoubleCut.BalancedC a w w w n := by
  simp only [hotTest,decide_eq_true_eq] at h
  refine ⟨max m (a+2*w),le_max_left ..,full_balance (by omega) le_rfl (z:=w) ?_⟩
  refine ⟨le_max_right ..,?_⟩
  rw [cost_fast h.1,linear_fast h.1 (show 1*a≤max m (a+2*w) by omega),one_mul]
  exact h.2

def bulkTest (b u a w m j δ : ℕ) :=
  decide (w≤a ∧ w-u≤a-b ∧ costFast a w m ≤ δ + costFast (a-b) (w-u) (m-j))
theorem bulkTest_sound (h : bulkTest b u a w m j δ=true) :
    bulk a w w w m ≤ δ + bulk (a-b) (w-u) (w-u) (w-u) (m-j) := by
  simp only [bulkTest,decide_eq_true_eq] at h
  rw [full_bulk (by omega) le_rfl,full_bulk (by omega) le_rfl,cost_fast h.1,cost_fast h.2.1]
  exact h.2.2

def step (b u a w Y₀ Y₁ m j δ : ℕ) :=
  let out := fastLine (a-b) (w-u) Y₁ (m-j)
  let income := fastLine a w Y₀ m + δ
  decide (out ≤ income) && bulkTest b u a w m j (income-out)

theorem step_sound (h : Plain a w w w Y₀ m)
    (h' : Plain (a-b) (w-u) (w-u) (w-u) Y₁ (m-j))
    (he : step b u a w Y₀ Y₁ m j δ=true) :
    bill a w w w (a+w-Y₀) m ≤
    δ + bill (a-b) (w-u) (w-u) (w-u) (a-b+(w-u)-Y₁) (m-j) := by
  simp only [step,Bool.and_eq_true,decide_eq_true_eq] at he
  have hb := bulkTest_sound he.2
  rw [h.exact,h'.exact] at hb
  omega

/-- The global slope cutoff can be tightened beyond the range of the
closed local formula. At each contact order use the smallest enlarged frame
allowed by the two local estimates. The quotient map for that order uses
the same enlargement in its space of multiples. -/
def localTrim (b u a w y t : ℕ) := min y ((3*(a-b)+(w-u)-3*t)/5)
def localCap (b u a w y t : ℕ) := a+w-localTrim b u a w y t

def testOrder (b u a w y l t j δ : ℕ) :=
  let z := localTrim b u a w y t
  let v := z+l-(b+u)
  decide (b+u≤l+z ∧ easy a w z t ∧ easy (a-b) (w-u) v (t-j)) &&
    step b u a w z v t j δ

def meter (b u a w y l m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ l≤a+w-y) && hotTest (a-b) (w-u) m &&
  check (fun j => testOrder b u a w y l (m-e*j) j δ) (b+u+1)

theorem local_fee [CharP k 2130706433] (hH : H ∈ frame k b u u u l)
    (h : meter b u a w Y₀ l m e δ=true)
    (hp : Precision α β H j) (hj : j≤b+u) (d n : ℕ) :
    finrank k ((stock k a w w w (a+w-Y₀) d n).map
      (modTestC H α β (a-b) (w-u) (w-u) (w-u)
        (localCap b u a w Y₀ (m-e*j)-l) (m-e*j))) ≤ δ := by
  simp only [meter,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hl⟩,ht⟩,hs⟩ := h
  obtain ⟨t,ht,hB⟩ := hotTest_sound ht
  have he := checked hs (Nat.lt_succ_of_le hj)
  simp only [testOrder,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hz,hi,hv⟩,hs⟩ := he
  let z := localTrim b u a w Y₀ (m-e*j)
  have hc : a+w-Y₀ ≤ localCap b u a w Y₀ (m-e*j) :=
    Nat.sub_le_sub_left (min_le_left ..) _
  have hl' : stock k a w w w (a+w-Y₀) d n ≤
      frame k a w w w (localCap b u a w Y₀ (m-e*j)) := by
    intro P hP
    obtain ⟨h0,h1,h2,h3,h4⟩ := joint_box.mp (stock_le hP)
    exact joint_box.mpr ⟨h0,h1,h2,h3,h4.trans hc⟩
  have hx := modTest_boundC hH hb hu hu hu (hl.trans hc) hp hB
    (show m-e*j-j ≤ t by omega) _ hl'
  apply Nat.le_of_add_le_add_right
  refine hx.trans ?_
  have ea := plain_of hi
  have ev := plain_of hv
  unfold localCap
  rw [show a+w-z-l=a-b+(w-u)-(z+l-(b+u)) by omega]
  exact step_sound ea ev hs

end FS16Aster71.Bevel.Flat
end
end

section
noncomputable section
namespace FS16Aster71.Bevel.Flat
open FS16Aster71.Bevel FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {Y₀ : ℕ}

variable {Y₁ δ : ℕ}
theorem column_identity (ha : d*a≤n) (hb : easy a w (a+w-L) m) :
    volume a w w w L d n + d*valueDegree a w w w L =
    n*valueCount a w w w L := by
  have hf := (plain_of hb).toFit
  have hm : Model a w w w := .plain (by have := hf.tall; omega) (by omega) le_rfl
  rw [valueDegree_eq hf hm,valueCount_eq hf hm,degree,count,volume,mul_sum,←sum_add_distrib]
  have he := sum_congr (s₁:=tiles a w w w L) (s₂:=tiles a w w w L) rfl
    (f:=fun x : Shape => n-d*x.degree+d*x.degree) (g:=fun _ => n)
    (fun x hx => Nat.sub_add_cancel ((Nat.mul_le_mul_left d (tile.mp hx).1).trans ha))
  rw [he,sum_const,smul_eq_mul,mul_comm]

def volumeTest (b u a w y l d n i δ : ℕ) :=
  let r := a+w-y
  decide (d*a≤n ∧ d*(a-b)≤n-i ∧
    easy a w (a+w-r) 0 ∧ easy (a-b) (w-u) (a-b+(w-u)-(r-l)) 0 ∧
    262144*δ+(n-i)*valueCount (a-b) (w-u) (w-u) (w-u) (r-l)+d*valueDegree a w w w r <
    n*valueCount a w w w r + d*valueDegree (a-b) (w-u) (w-u) (w-u) (r-l))

def advantage (b u a w y l d n i δ : ℕ) :=
  262144*δ+volume (a-b) (w-u) (w-u) (w-u) (a+w-y-l) d (n-i) < volume a w w w (a+w-y) d n

theorem volume_sound (h : volumeTest b u a w Y₀ l d n i δ=true) :
    advantage b u a w Y₀ l d n i δ := by
  simp only [volumeTest,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hf,hg,h⟩ := h
  have h₁ := column_identity ha hf
  have h₂ := column_identity hb hg
  unfold advantage
  omega

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
  [CharP k 2130706433]

theorem separate (hh : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144)
    (hm : meter H.totalDegree (Raw.index H) a w Y₀ (topSlope H) m e δ=true)
    (hg : advantage H.totalDegree (Raw.index H) a w Y₀ (topSlope H) d n (altitude d H) δ) :
    ∃ F ∈ physical k a w w d n,¬H ∣ F ∧ congruent pin msg (fun i => m-e*μ i) H F := by
  have hf : H ∈ frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H) (topSlope H) :=
    joint_box.mpr ⟨le_rfl,le_rfl,(index_caps H).1,(index_caps H).2,le_rfl⟩
  have h₀ : volume a w w w (a+w-Y₀) d n ≤ 262144*δ +
      finrank k (reserveC pin msg (fun i => m-e*μ i) H a w w w (a+w-Y₀) d n) := by
    let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-topSlope H) (m-e*μ i)
    let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
      (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (localCap H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-topSlope H) (m-e*μ i)
    let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
    let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
    have ht := simultaneous (V:=stock k a w w w (a+w-Y₀) d n)
      (W:=reserveC pin msg (fun i => m-e*μ i) H a w w w (a+w-Y₀) d n) (P:=T) f (by
        intro F hF hh
        refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
        obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
        exact ⟨G,hg⟩)
    rw [stock_dim] at ht
    refine ht.trans (Nat.add_le_add_right ?_ _)
    rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun i _ => local_fee hf hm (hp i) (contact_bound hh (hp i).divides) d n
  by_contra! h
  have he : reserveC pin msg (fun i => m-e*μ i) H a w w w (a+w-Y₀) d n ≤
      multipleC H a w w w (a+w-Y₀) (Raw.index H) (Raw.index H) (topSlope H) d n := by
    intro F hF
    obtain ⟨hs,hu⟩ := in_reserveC.mp hF
    apply factor_physicalC (.inr le_rfl) (.inr le_rfl) (.inl rfl) hs
    by_contra hn
    exact h F (stock_full hs) hn hu
  have h₁ := (Submodule.finrank_mono (R:=k) (M:=Form k) he).trans (multiple_dimC ..)
  exact hg.not_ge (h₀.trans (Nat.add_le_add_left h₁ _))

end FS16Aster71.Bevel.Flat
end
end

open FS16Aster71
section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]

structure Source (ρ : K →+* k) (fam : Family) (R : Form k) (E : Type)
    [Field E] [Algebra (Polynomial k) E] : Prop where
  seed : Seed fam (fieldJet E ρ fam) R
  fits : accepts (grid ρ) (word ρ fam) 72 R
  table : Nonempty (Concrete k fam (fieldJet E ρ fam))

end FS16Scalar7109.Contact
end
end

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

theorem regular_section (h : Rich fam jets R H n) (g : Setup fam jets)
    (hb : F ∈ box k a w w) (hn : ¬ H ∣ F)
    (hz : ∀ z ∈ fam.labels,eval (state ((fam.g z).map ρ)) H = 0 →
      eval (state ((fam.g z).map ρ)) (pderiv 3 H) ≠ 0 →
      eval (state ((fam.g z).map ρ)) F = 0) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  have hf : toE F ∈ flat.frame E a w := by
    rw [flat_mem,base_degree,base_index]
    exact full_box.mp hb
  have hH : toE H ∈ flat.frame E H.totalDegree (Raw.index H) := by
    rw [flat_mem,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hd := flat.mem_frame.mp hH
  have hp : pderiv 3 (toE H) ∈ flat.frame E H.totalDegree (Raw.index H) :=
    flat.mem_frame.mpr ⟨(hd.1.pd 3).mono (Nat.sub_le ..),(hd.2.pd 3).mono (Nat.sub_le ..)⟩
  refine lt_of_lt_of_le (Nat.cast_lt.mpr h.large) (h.full.intersection g
    (flat.frame_mul hf hp) ?_ ?_)
  · intro he
    rcases h.full.prime.dvd_or_dvd he with h₁|h₂
    · exact hn ((local_dvd h.prime h.degree_pos).mp h₁)
    exact partial_out h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
  intro z hz'
  obtain ⟨hl,he⟩ := mem_filter.mp hz'
  rw [map_mul,mul_eq_zero,pderiv_map]
  exact or_iff_not_imp_right.mpr fun ht =>
    read_zero.mpr (hz z hl (read_zero.mp he) (mt read_zero.mpr ht))

end FS16Scalar7109.Contact
end
end

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} {pin msg : ι → k}

variable [CharP k 2130706433]

theorem remove_tall (hH : Atom R H) (hh : (H.totalDegree+Raw.index H)*178315 ≤ altitude d H)
    (hf : F ≠ 0) (ha : altitude d F < m*178315) (hp : accepts pin msg m F)
    (hb : F ∈ box k a w w) :
    ∃ G ∈ box k a w w,¬H ∣ G ∧ ∃ n,altitude d G < n*178315 ∧ accepts pin msg n G := by
  suffices ∀ q,∀ F ∈ box k a w w,F.totalDegree < q → F ≠ 0 →
      ∀ m,altitude d F < m*178315 → accepts pin msg m F →
      ∃ G ∈ box k a w w,¬H ∣ G ∧ ∃ n,altitude d G < n*178315 ∧ accepts pin msg n G from
    this (F.totalDegree+1) F hb (Nat.lt_succ_self _) hf m ha hp
  intro q
  induction q with
  | zero => exact fun _ _ h => False.elim (Nat.not_lt_zero _ h)
  | succ q ih =>
    intro F hb hq hf m ha hp
    by_cases he : H ∣ F
    · obtain ⟨G,rfl⟩ := he
      have hn := right_ne_zero_of_mul hf
      have hr := hH.prime.ne_zero
      rw [full_box,totalDegree_mul_of_isDomain hr hn,FS16Aster71.Raw.index_mul hr hn] at hb
      rw [totalDegree_mul_of_isDomain hr hn] at hq
      rw [altitude_mul hr hn] at ha
      have hd := hH.degree_pos
      refine ih G (full_box.mpr ⟨by omega,by omega⟩) (by omega) hn
        (m-(H.totalDegree+Raw.index H)) ?_ ?_
      · rw [Nat.sub_mul]
        omega
      intro i
      obtain ⟨j,hj⟩ := precision_exists hH.native (pin i) (msg i)
      exact (pow_dvd_pow _ (Nat.sub_le_sub_left (contact_bound hH.native hj.divides) _)).trans
        (hj.cancel.mp (hp i))
    exact ⟨F,hb,he,m,ha,hp⟩

end FS16Scalar7109.Contact
end
end

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

def Fits (fam : Family) (d : ℕ) :=
  ∀ z ∈ fam.labels,(fam.g z).natDegree ≤ d

theorem chosen (ρ : K →+* k) (fam : Family) (hz : z ∈ fam.labels) :
    ∃ s : Finset I,s.card=178315 ∧
      ∀ i ∈ s,((fam.g z).map ρ).eval (grid ρ i) = word ρ fam i := by
  obtain ⟨s,hs,hc⟩ := fam.choose_hits hz
  refine ⟨s,hc,fun i hi => ?_⟩
  rw [grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
  rfl

theorem tall_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hh : (H.totalDegree+Raw.index H)*178315 ≤ altitude d H)
    (hd : d ≤ 131071) (ht : Fits fam d) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (97+H.totalDegree) (39+Raw.index H) := by
  obtain ⟨G,hb,hn,t,hg,ha⟩ := remove_tall h.toAtom hh g.seed.ne
    ((altitude_mono hd R).trans_lt g.seed.height) g.fits
    (full_box.mpr ⟨g.seed.degree,g.seed.order⟩)
  obtain ⟨table⟩ := g.table
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ _
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  apply read_congruent (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
    hs (μ:=fun _ => t) (H:=H) _ h₁
  · rw [sum_const,smul_eq_mul,hc,mul_comm]
    exact hg
  exact fun i => ⟨0,by rw [mul_zero,sub_zero];exact ha i⟩

theorem grid_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hd : Fits fam d) (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom.native (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩ := hm.pick h.toAtom.native hμ IRSProfile.card_index hg
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

end FS16Scalar7109.Contact
end
end

section

noncomputable section
namespace FS16Scalar7109.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open FS16Aster71.Layers (Prior flat flat_mem flat_standard)
open FS16Aster71.Census
open FS16Scalar7109.Layers FS16Scalar7109.Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests

structure GridCertificate (d b u n : ℕ) : Prop where
  tall : Below b u (97+b) (39+u) n
  supply : ∀ L : ℕ,d*b ≤ L → L ≤ (b+u)*178315 →
    ∃ a w m e δ,Meter b u a w m e δ ∧ Gain d L b u a w m e δ ∧ Below b u (a+b) (w+u) n

theorem grid_reject (g : Source ρ fam R E) (h : Rich fam jets R H n)
    (hh : GridCertificate d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 131071) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  obtain ⟨a,w,m,e,δ,hm,hg,hc⟩ :=
    hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
  exact hc.sound.not_ge (grid_cost h g hf hm hg).le

end FS16Scalar7109.Contact
end
end

open FS16Aster71 (Family lifted)
section

section

noncomputable section
namespace FS16Scalar7109.Biv
open Finset
open scoped Classical
variable {a b c d e f g h i j l m n p q r s t u v w : ℕ}

variable {δ : ℕ}

def hot (a w m : ℕ) :=
  let n := max m (a+2*w)
  decide (costFast a w n ≤ n*massFast a w-degFast a w)

def meterTest (b u a w m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b) &&
    hot (a-b) (w-u) m &&
    Tests.check (fun j => decide (costFast a w (m-e*j) ≤
      δ + costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)

theorem hot_sound (ha : w≤a) (h : hot a w m=true) :
    ∃ n,m≤n ∧ Contact.Balanced a w n := by
  let n := max m (a+2*w)
  refine ⟨n,le_max_left ..,le_max_right ..,?_⟩
  have hd : 1*a≤n := by unfold n;omega
  rw [cost_fast ha,linear_fast ha hd,one_mul]
  exact of_decide_eq_true h

theorem meter_sound (h : meterTest b u a w m e δ=true) :
    Contact.Meter b u a w m e δ := by
  simp only [meterTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hw,ht⟩,hg⟩,hj⟩ := h
  refine ⟨hb,hu,hot_sound ht hg,fun j h => ?_⟩
  rw [cost_fast hw,cost_fast ht]
  exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))

end FS16Scalar7109.Biv
end
end

end
end
