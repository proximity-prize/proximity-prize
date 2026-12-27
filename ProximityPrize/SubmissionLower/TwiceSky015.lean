-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky013
import ProximityPrize.SubmissionLower.TwiceSky014
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisPhysical -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J
open Bezoutian3Cap7000 (isLocalization_poly3Z poly4SubmonoidZ toPoly3Z_C toPoly3Z_X_lt)
open Quartz71.Census
open MvPolynomial (aeval aeval_X aeval_C monomial)
open Iris71.Descent
variable {E : Type*} [Field E] [Algebra RatZ E]
variable (y : Fin 3 → E)
def seed (E : Type*) [Field E] [Algebra RatZ E] : E :=
  algebraMap RatZ E (algebraMap (Polynomial BaseField) RatZ Polynomial.X)
def coords : Fin 4 → E := ![y 0,y 1,y 2,seed E]
def curve : Ideal Poly4 := (RingHom.ker (aeval (R:=RatZ) y)).comap toPoly3Z
theorem generic :
    (curve y).map toPoly3Z = RingHom.ker (aeval (R:=RatZ) y) := by
  letI : Algebra Poly4 Poly3Z := toPoly3Z.toAlgebra
  letI : IsLocalization poly4SubmonoidZ Poly3Z := isLocalization_poly3Z
  exact IsLocalization.map_under poly4SubmonoidZ Poly3Z _
abbrev Payload := Poly3Z ⧸ (curve y).map toPoly3Z
def inclusion : Payload y →ₐ[RatZ] E :=
  Ideal.Quotient.liftₐ _ (aeval y) fun p hp => RingHom.mem_ker.mp (by rwa [← generic y])
@[simp] theorem inclusion_apply (p : Poly3Z) :
    inclusion y (Ideal.Quotient.mk ((curve y).map toPoly3Z) p) = aeval y p := rfl
theorem inclusion_injective : Function.Injective (inclusion y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [inclusion_apply,Ideal.Quotient.eq_zero_iff_mem,generic,RingHom.mem_ker]
  exact id
def image (S : Set (Fin 3 →₀ ℕ)) : Submodule RatZ E :=
  span RatZ ((fun m => aeval y (monomial m (1:RatZ))) '' S)
theorem spans {S : Set (Fin 3 →₀ ℕ)} (hs : ∀ p : Poly3Z, aeval y p ∈ image y S) :
    Spans (curve y) S := by
  apply Submodule.map_injective_of_injective (f:=(inclusion y).toLinearMap) (inclusion_injective y)
  rw [Submodule.map_top,Submodule.map_span,Set.image_image]
  change image y S = LinearMap.range (inclusion y).toLinearMap
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨m,_,rfl⟩
    exact ⟨Ideal.Quotient.mk _ (monomial m (1:RatZ)),rfl⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hs p
variable [Algebra BaseField E] [IsScalarTower BaseField RatZ E]
theorem eval (p : Poly4) : aeval y (toPoly3Z p) = aeval (coords y) p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [toPoly3Z_C,aeval_C,aeval_C,← IsScalarTower.algebraMap_apply]
  | add p q h h' => rw [map_add,map_add,map_add,h,h']
  | mul_X p i h =>
    rw [map_mul,map_mul,map_mul,h,aeval_X]
    congr 1
    fin_cases i
    · exact (congrArg (aeval y) (toPoly3Z_X_lt 0)).trans (aeval_X y 0)
    · exact (congrArg (aeval y) (toPoly3Z_X_lt 1)).trans (aeval_X y 1)
    · exact (congrArg (aeval y) (toPoly3Z_X_lt 2)).trans (aeval_X y 2)
    · unfold toPoly3Z
      rw [MvPolynomial.eval₂Hom_X']
      change aeval y (MvPolynomial.C (algebraMap (Polynomial BaseField) RatZ Polynomial.X)) = seed E
      rw [aeval_C]; rfl
theorem curve_iff {p : Poly4} : p ∈ curve y ↔ aeval (coords y) p = 0 := by
  rw [curve,Ideal.mem_comap,RingHom.mem_ker,eval]
theorem dom {i : Fin 4} (hi : Transcendental BaseField (coords y i))
    (p : Polynomial BaseField) (hp : p ≠ 0) :
    Polynomial.aeval (MvPolynomial.X i) p ∉ curve y := by
  rw [curve_iff,← Polynomial.aeval_algHom_apply,aeval_X]
  exact fun h => hp ((transcendental_iff.mp hi) _ h)
theorem seed_transcendental : Transcendental BaseField (seed E) := by
  rw [transcendental_iff]
  intro p hp
  rw [seed,parameter_eval] at hp
  exact (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial BaseField) RatZ)).mp
    ((map_eq_zero_iff _ (algebraMap RatZ E).injective).mp hp)
theorem core {W : Submodule RatZ E} (h0 : Transcendental BaseField (y 0))
    (hf : W.FG) (hn : finrank RatZ W < p7000) (hy : ∀ p : Poly3Z, aeval y p ∈ W) :
    Core (curve y) := by
  have hmem : ∀ z, inclusion y z ∈ W := by
    intro z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hy p
  let h := (inclusion y).toLinearMap.codRestrict W hmem
  have hin : Function.Injective h := fun _ _ he => inclusion_injective y (congrArg Subtype.val he)
  letI := Module.Finite.iff_fg.mpr hf
  have hf' := Module.Finite.of_injective h hin
  have hn' := (LinearMap.finrank_le_finrank_of_injective hin).trans_lt hn
  letI : Nontrivial (Payload y) := ⟨0,1,fun e => by
    have he := congrArg (inclusion y) e
    rw [map_zero,map_one] at he
    exact zero_ne_one he⟩
  refine ⟨?_,dom y seed_transcendental,dom y h0,hf',Module.finrank_pos,hn'⟩
  letI := RingHom.ker_isPrime (aeval (R:=RatZ) y)
  exact Ideal.comap_isPrime _ _
end Iris71.Physical
end
end

/- IrisPhysicalReady -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open MvPolynomial (aeval aeval_X aeval_C)
open Iris71.Descent
variable {E Ω : Type*} [Field E] [Field Ω]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {y : Fin 3 → E} {S : Set (Fin 3 →₀ ℕ)} {n : ℕ}
structure Ready (Ω : Type*) [Field Ω] [Algebra BaseField Ω] [Algebra Ω E]
    [IsScalarTower BaseField Ω E] (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) : Prop where
  core : Core (curve y)
  spans : Spans (curve y) S
  direct : ∀ V : Submodule BaseField Poly4, V.FG →
    Direct Ω (V.map (aeval (coords y)).toLinearMap)
theorem aeval_mem {F σ : Type*} [Field F] [Algebra F E] (A : Subalgebra F E)
    (y : σ → E) (hy : ∀ i, y i ∈ A) (p : MvPolynomial σ F) : aeval y p ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C];exact A.algebraMap_mem c
  | add _ _ h h' => rw [map_add]; exact A.add_mem h h'
  | mul_X _ i h => rw [map_mul,aeval_X];exact A.mul_mem h (hy i)
theorem ready [Normal BaseField Ω] {B : Submodule BaseField E} {b : Fin n → E} {m : ℕ}
    (h0 : Transcendental BaseField (y 0)) (hn : n < p7000)
    (h1 : (1:E) ∈ B) (hf : B.FG) (hy : ∀ i, y i ∈ B) (hi : ∀ x ∈ B, x ∈ image y S)
    (hb : LinearIndependent RatZ b) (hm : ∀ i, b i ∈ B)
    (hs : Free Ω (seed E) B n) (hu : Tight Ω (seed E) (B^2) n)
    (hp : 0 < m) (hr : finrank BaseField ↥(B^3 * seg BaseField (seed E) m) < 2 * (m*n)) :
    Ready Ω y S := by
  have ht : ∀ t, 0 < t → Direct Ω (B^2 * seg BaseField (seed E) t) :=
    fun _ h _ hmem hzero => small hs h1 hf hp hr h hmem hzero
  have hc := forced ht hu (parameter_transcendental (k:=BaseField) (D:=RatZ)) rfl hb hm h1
  let A := algebra h1 hm hc
  have hYA : ∀ i, y i ∈ A := fun i => hc _ (single_square h1 (hy i))
  have hspan : span RatZ (Set.range b) ≤ image y S :=
    span_le.mpr fun _ ⟨i,hi'⟩ => hi' ▸ hi _ (hm i)
  have hrank : finrank RatZ (span RatZ (Set.range b)) < p7000 := by
    rw [finrank_span_eq_card hb,Fintype.card_fin]
    exact hn
  refine ⟨core y h0 (fg_span (Set.finite_range b)) hrank (aeval_mem A y hYA),
    spans y (fun p => hspan (aeval_mem A y hYA p)),?_⟩
  intro V hv
  apply algebra_direct (parameter_fractions (k:=BaseField) (D:=RatZ)) ht h1 hm hc (hv.map _)
  rintro _ ⟨p,_,rfl⟩
  apply aeval_mem (A.restrictScalars BaseField) (coords y) _ p
  intro i
  fin_cases i
  · exact hYA 0
  · exact hYA 1
  · exact hYA 2
  · exact A.algebraMap_mem (algebraMap (Polynomial BaseField) RatZ Polynomial.X)
theorem segment_choice (H : ℕ) (hn : 0 < n) :
    let m := 3*H/n + 1
    3*H+(m-1)*n ≤ 6*H ∧ 3*H+(m-1)*n+1 < 2*(m*n) := by
  dsimp
  have hl := Nat.div_mul_le_self (3*H) n
  have hh := Nat.mod_lt (3*H) hn
  have he := Nat.mod_add_div (3*H) n
  rw [Nat.mul_comm n] at he
  rw [Nat.succ_mul (3*H/n) n]
  omega
end Iris71.Physical
end
end

/- IrisPhysicalSamples -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open MvPolynomial (aeval)
open Iris71.Descent
variable {E Ω D ι : Type*} [Field E] [Field Ω] [Field D]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {y : Fin 3 → E} {S : Set (Fin 3 →₀ ℕ)} {n H : ℕ}
variable {V A : Submodule BaseField Poly4} {t : Finset ι}
def Recorded (y : Fin 3 → E) (V : Submodule BaseField Poly4) :=
  V.map (aeval (coords y)).toLinearMap
def Census (y : Fin 3 → E) (V A : Submodule BaseField Poly4)
    (H n : ℕ) (t : Finset ι) (g : ι → Poly4 →ₐ[BaseField] BaseField) : Prop :=
  ∀ d, ∀ u ⊆ t, 3*H+d*n+1 ≤ u.card → ∀ f ∈ V^3 * A^d,
    (∀ i ∈ u, g i f = 0) → aeval (coords y) f = 0
theorem from_census [Normal BaseField Ω] {b : Fin n → E} (h0 : Transcendental BaseField (y 0))
    (hn : 0 < n) (hn' : n < p7000) (hV : V.FG) (h1 : (1:Poly4) ∈ V)
    (hA : A.FG) (ha : (1:Poly4) ∈ A) (hx : MvPolynomial.X 3 ∈ A)
    (hy : ∀ i, y i ∈ Recorded y V) (hi : ∀ x ∈ Recorded y V, x ∈ image y S)
    (hb : LinearIndependent RatZ b) (hm : ∀ i, b i ∈ Recorded y V)
    (hs : Free Ω (seed E) (Recorded y V) n) (hu : Tight Ω (seed E) ((Recorded y V)^2) n)
    {g : ι → Poly4 →ₐ[BaseField] BaseField} (hc : Census y V A H n t g) :
    t.card ≤ 6*H ∨ Ready Ω y S := by
  by_cases hl : t.card ≤ 6*H
  · exact .inl hl
  right
  let m := 3*H/n+1
  obtain ⟨hle,hlt⟩ := segment_choice H hn
  have ht : 3*H+(m-1)*n+1 ≤ t.card := Nat.succ_le_of_lt (hle.trans_lt (lt_of_not_ge hl))
  have hg := rank_window (aeval (coords y)) g hV hA ha hx ht (hc (m-1))
  rw [MvPolynomial.aeval_X] at hg
  have h1' : (1:E) ∈ Recorded y V := ⟨1,h1,map_one (aeval (coords y))⟩
  exact ready h0 hn' h1' (hV.map _) hy hi hb hm hs hu (Nat.succ_pos _)
    (lt_of_le_of_lt hg hlt)
variable [Algebra Ω D] [Algebra D E] [IsScalarTower Ω D E]
variable [Algebra RatZ D] [IsScalarTower RatZ D E]
theorem from_basis [Normal BaseField Ω] {b : Fin n → E} (h0 : Transcendental BaseField (y 0))
    (hn : 0 < n) (hn' : n < p7000) (hV : V.FG) (h1 : (1:Poly4) ∈ V)
    (hA : A.FG) (ha : (1:Poly4) ∈ A) (hx : MvPolynomial.X 3 ∈ A)
    (hy : ∀ i, y i ∈ Recorded y V) (hi : ∀ x ∈ Recorded y V, x ∈ image y S)
    (hb : LinearIndependent D b) (hm : ∀ i, b i ∈ Recorded y V)
    (hgen : ∀ x ∈ (Recorded y V)^2, x ∈ span D (Set.range b))
    {d : D} (hs : algebraMap D E d = seed E) (hd : Transcendental Ω d)
    (hfrac : Fractions Ω D (seed E))
    {g : ι → Poly4 →ₐ[BaseField] BaseField} (hc : Census y V A H n t g) :
    t.card ≤ 6*H ∨ Ready Ω y S := by
  have hfree := free_basis hd hb hm
  rw [hs] at hfree
  have hf : (Recorded y V).FG := hV.map _
  exact from_census h0 hn hn' hV h1 hA ha hx hy hi (hb.restrict_scalars' RatZ) hm hfree
    (tight (hf.pow 2) hfrac hgen) hc
end Iris71.Physical
end
end

/- IrisPhysicalHeight -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Quartz71.Census
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open Koala7014.Bezout4Cap (Cap4 Chamber4 deg4Cap zero_mem_Support4Cap)
open MvPolynomial (aeval restrictSupport)
open Iris71.Height
variable {E Ω σ : Type*} [Field E] [Field Ω] [Finite σ] [Infinite Ω]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {y : Fin 3 → E} {S : Set (Fin 3 →₀ ℕ)}
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
local instance : Infinite BaseField :=
  Infinite.of_injective (algebraMap (Polynomial K1_14.L) BaseField)
    (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
structure Chart (J : Ideal (MvPolynomial σ Ω)) (g : MvPolynomial σ Ω →ₐ[Ω] E)
    (y : Fin 3 → E) : Prop where
  vanish : ∀ x, x ∈ J ↔ g x = 0
  small : dim J ≤ 1
  linear : ∀ i, coords y i ∈ (standard σ Ω).map g.toLinearMap
theorem Chart.standard (c : Chart J g y) :
    Realize (aeval (coords y)) g (Atlas71.Multi.standard (Fin 4) BaseField)
      (Atlas71.Multi.standard σ Ω) := by
  apply realize_standard
  · rw [map_one]
    exact ⟨1,(standard_good σ Ω).1,map_one g⟩
  · intro i
    rw [MvPolynomial.aeval_X]
    exact c.linear i
theorem Ready.transfer (h : Ready Ω y S) (c : Chart J g y) :
    dim (curve y) ≤ 1 ∧ ∀ U V, Good U → Good V → Realize (aeval (coords y)) g U V →
      mixed (curve y) [U] ≤ mixed J [V] :=
  projection (fun _ => curve_iff y) c.vanish c.standard h.direct c.small
theorem Ready.cap (h : Ready Ω y S) (c : Chart J g y) {s : Cap4} (hs : Chamber4 s)
    {V : Submodule Ω (MvPolynomial σ Ω)} (hv : Good V)
    (ht : Realize (aeval (coords y)) g (restrictSupport BaseField (flat s)) V) :
    deg4Cap (curve y) s ≤ mixed J [V] := by
  obtain ⟨hd,hm⟩ := h.transfer c
  rw [cap_four hd hs]
  exact hm _ _ (support_good (zero_mem_Support4Cap ..)) hv ht
theorem pole_zero {I : Ideal Poly4} {H : ℕ} (h : deg4Cap I (1,0,0,0) ≤ H) :
    PoleBound I 0 H := by
  intro D hC
  rw [Window.jet_weight hC (by unfold Chamber4;decide) (by decide)] at h
  unfold Window.weight Window.pole at h
  rw [← Bezoutian4Cap7014.poleDivOfSet_congr hC flat_single]
  exact_mod_cast h
theorem Ready.pole (h : Ready Ω y S) (c : Chart J g y)
    {V : Submodule Ω (MvPolynomial σ Ω)} (hv : Good V) (ht : y 0 ∈ V.map g.toLinearMap)
    {H : ℕ} (hle : mixed J [V] ≤ H) : PoleBound (curve y) 0 H := by
  apply pole_zero
  apply LE.le.trans _ hle
  apply h.cap c (by unfold Chamber4;decide) hv
  apply realize_support
  rw [flat_single]
  rintro d (rfl|hd)
  · simp only [MvPolynomial.monomial_zero',map_one]
    exact ⟨1,hv.1,map_one g⟩
  · rw [Set.mem_singleton_iff] at hd
    rw [hd,← MvPolynomial.X,MvPolynomial.aeval_X]
    exact ht
end Iris71.Physical
end
end

/- IrisCurveProject -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Parameter
open MvPolynomial («X» C aeval aeval_X aeval_C)
open Iris71.Descent
variable {k Ω E σ : Type} [Field k] [Field Ω] [Field E] [Algebra Ω E]
theorem direct_self (U : Submodule Ω E) : Direct Ω U := by
  intro g hg h
  apply (TensorProduct.lid Ω E).injective
  rw [map_zero]
  suffices (TensorProduct.lid Ω E) g = descend Ω Ω E g from this.trans h
  clear h hg
  induction g using TensorProduct.inductionOn with
  | tmul a b => rw [TensorProduct.lid_tmul,descend_tmul]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
theorem varied_sub {R : Type} [CommRing R] [Algebra k R] (x : R) (c : k) :
    varied k (x-algebraMap k R c) = varied k x := by
  have hc (t : R) : algebraMap k R c ∈ varied k t := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ c (varied_good t).1
  apply le_antisymm
  · apply span_le.mpr
    rintro _ (rfl|hd)
    · exact (varied_good x).1
    · rw [Set.mem_singleton_iff] at hd
      rw [hd]
      exact sub_mem (subset_span (by simp)) (hc _)
  · apply span_le.mpr
    rintro _ (rfl|hd)
    · exact (varied_good _).1
    · rw [Set.mem_singleton_iff] at hd
      rw [hd]
      simpa [varied] using add_mem (subset_span (R:=k)
        (show x-algebraMap k R c ∈ ({1,x-algebraMap k R c}: Set R) by simp)) (hc _)
variable [Infinite Ω] [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
variable {y : Fin 3 → E} {v : Fin 4 → E}
theorem degree_shifted (w : Ω) (hv : v = ![y 0,y 1,y 2,src E w])
    (hd : dim (RingHom.ker (aeval (R:=Ω) v)) ≤ 1) :
    mixed (RingHom.ker (aeval (R:=Ω) v)) [varied Ω («X» 3 : MvPolynomial (Fin 4) Ω)] =
      finrank (FieldOf Ω) (aeval (R:=FieldOf Ω) y).range := by
  let D := FieldOf Ω
  let : Infinite D := Infinite.of_injective _ (algebraMap Ω D).injective
  let G := MvPolynomial (Fin 3) D
  let π : MvPolynomial (Fin 4) Ω →ₐ[Ω] G :=
    aeval ![«X» 0,«X» 1,«X» 2,algebraMap D G (parameter w)]
  let g : G →ₐ[D] E := aeval y
  let J := RingHom.ker g
  let z := fun _ : Fin 1 => («X» 3 - C w : MvPolynomial (Fin 4) Ω)
  have hz (i : Fin 1) : π (z i) = algebraMap D G (coeffMap Ω (Fin 1) («X» i)) := by
    rw [Subsingleton.elim i (0:Fin 1)]
    unfold π z
    rw [map_sub,aeval_X,aeval_C]
    change algebraMap D G (parameter w) - algebraMap Ω G w = _
    rw [parameter,map_add,← IsScalarTower.algebraMap_apply Ω D G,add_sub_cancel_right]
  have hπ (i : Fin 3) : ∃ j, π («X» j) = «X» i :=
    ⟨i.castSucc,by unfold π; rw [aeval_X]; fin_cases i <;> rfl⟩
  have hg : (g.restrictScalars Ω).comp π = aeval v := by
    ext i
    rw [AlgHom.comp_apply,hv,aeval_X]
    rw [aeval_X]
    change g _ = _
    fin_cases i
    · exact aeval_X y 0
    · exact aeval_X y 1
    · exact aeval_X y 2
    · exact g.commutes (parameter w)
  have he : RingHom.ker (aeval (R:=Ω) v) = J.comap π := by
    rw [← hg]
    rfl
  rw [he] at hd ⊢
  have hj : J.IsPrime := RingHom.ker_isPrime _
  have hm := fraction_model Ω (Fin 1)
  have hd' := project_dimension hm hz hπ hj (parameter_trdeg Ω (Fin 1))
  rw [Fintype.card_fin] at hd'
  have h0 : dim J = 0 := by omega
  have h := project_mixed hm hz hπ hj (l:=[]) (by simp [ProperList])
    (by simpa only [List.length_append,directions_length,Fintype.card_fin,List.length_nil]
      using hd) h0.le
  rw [List.append_nil,List.map_nil,directions_single,zero_rank h0] at h
  change mixed (J.comap π) [varied Ω ((«X» 3 : MvPolynomial (Fin 4) Ω)-algebraMap Ω _ w)] = _ at h
  rw [varied_sub] at h
  exact h.trans (congrArg Nat.cast (Ideal.quotientKerEquivRange g).toLinearEquiv.finrank_eq)
end Iris71.Height
end
end

/- IrisPointCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
variable {k σ ι : Type} [Field k] [Infinite k] [Finite σ]
variable {I : Ideal (MvPolynomial σ k)}
variable {A : Submodule k (MvPolynomial σ k)} {f : MvPolynomial σ k}
variable {u : Finset ι} {z : ι → σ → k}
theorem point_cut (hp : I.IsPrime) (hd : dim I ≤ 1) (hA : Good A)
    (hf : f ∉ I) (ha : f ∈ A) (hi : Function.Injective z)
    (hu : ∀ i ∈ u, ∀ a ∈ I, aeval (z i) a = 0) (hz : ∀ i ∈ u, aeval (z i) f = 0) :
    (u.card : ℚ) ≤ mixed I [A] := by
  classical
  let P : ι → Ideal _ := fun i => RingHom.ker (aeval (R:=k) (z i))
  have hi' : Function.Injective P := by
    intro i j h
    apply hi
    funext a
    have hh : MvPolynomial.X a - C (z j a) ∈ P i := by
      rw [h]
      change aeval (R:=k) (z j) _ = 0
      simp
    change aeval (R:=k) (z i) _ = 0 at hh
    simpa [sub_eq_zero] using hh
  have hp' (i : ι) : (P i).IsPrime := RingHom.ker_isPrime _
  have ht (i : ι) (h : i ∈ u) : I < P i :=
    lt_of_le_not_ge (fun _ ha => hu i h _ ha) (fun hn => hf (hn (hz i h)))
  rcases u.eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,Finset.card_empty,Nat.cast_zero]
    exact mixed_nonneg (by simpa [ProperList] using hA) hd
  have hd' : dim I = 0+1 := by
    have := dim_strict hp (ht i hi) (hp' i).ne_top
    omega
  obtain ⟨S,hS⟩ := proper_cut hp hf hd'
  have hs : u.image P ⊆ S.toFinset := by
    intro Q h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    apply List.mem_toFinset.mpr
    apply hS.full _ (hp' j) (ht j hj).le (hz j hj)
    have := dim_strict hp (ht j hj) (hp' j).ne_top
    omega
  have hc := (Finset.card_le_card hs).trans (List.toFinset_card_le S)
  rw [Finset.card_image_of_injective _ hi'] at hc
  have hm (s : List (Ideal (MvPolynomial σ k))) (hh : ∀ J ∈ s, 1 ≤ mixed J []) :
      (s.length : ℚ) ≤ (s.map (fun J => mixed J [])).sum := by
    induction s with
    | nil => simp
    | cons a l ih =>
      have := hh a (by simp)
      have h' := ih (fun _ h => hh _ (List.mem_cons_of_mem _ h))
      rw [List.length_cons,Nat.cast_succ,List.map_cons,List.sum_cons,add_comm]
      exact add_le_add this h'
  refine le_trans (Nat.cast_le.mpr hc) (le_trans (hm S ?_) ?_)
  · intro J hj
    obtain ⟨h₁,_,_,h₂⟩ := hS.has _ hj
    exact zero_positive h₁ h₂
  · exact hS.globals [] A (by simp [ProperList]) rfl hA ha
end Iris71.Height
end
end

/- IrisPhysicalCut -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open MvPolynomial (aeval)
variable {Ω E σ ι : Type} [Field Ω] [Infinite Ω] [Field E] [Finite σ]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {V : Submodule BaseField Poly4} {B : Submodule Ω (MvPolynomial σ Ω)}
def extend (Ω : Type) [Field Ω] [Algebra BaseField Ω] :
    Poly4 →ₐ[BaseField] MvPolynomial (Fin 4) Ω := aeval MvPolynomial.X
omit [Infinite Ω] [Algebra RatZ E] [IsScalarTower BaseField RatZ E] in
theorem extend_apply (v : Fin 4 → E) (f : Poly4) :
    aeval (R:=Ω) v (extend Ω f) = aeval v f := by
  have hh : ((aeval (R:=Ω) v).restrictScalars BaseField).comp (extend Ω) = aeval v := by
    ext i
    unfold extend
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact MvPolynomial.aeval_X (R:=Ω) v i
  exact DFunLike.congr_fun hh f
omit [Infinite Ω] [Finite σ] [IsScalarTower BaseField RatZ E] in
theorem realize_extend (h : Realize (aeval (coords y)) g V B) :
    Realize (aeval (R:=Ω) (coords y)) g (liftSystem Ω (extend Ω) V) B := by
  let a := aeval (R:=Ω) (coords y)
  have hh : liftSystem Ω (extend Ω) V ≤ (B.map g.toLinearMap).comap a.toLinearMap := by
    rw [liftSystem,span_le]
    rintro _ ⟨f,hf,rfl⟩
    change aeval (R:=Ω) (coords y) (extend Ω f) ∈ B.map g.toLinearMap
    rw [extend_apply]
    exact h f hf
  exact fun _ hf => hh hf
omit [IsScalarTower BaseField RatZ E] in
theorem Chart.geometric (c : Chart J g y) :
    let P := RingHom.ker (aeval (R:=Ω) (coords y))
    dim P ≤ 1 ∧ ∀ U W, Good U → Good W →
      Realize (aeval (R:=Ω) (coords y)) g U W → mixed P [U] ≤ mixed J [W] := by
  apply projection (fun _ => RingHom.mem_ker) c.vanish _ (fun _ _ => direct_self _) c.small
  apply realize_standard
  · rw [map_one]
    exact ⟨1,(standard_good σ Ω).1,map_one g⟩
  · intro i
    rw [MvPolynomial.aeval_X]
    exact c.linear i
variable [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
def lifted (Ω : Type) [Field Ω] [Algebra BaseField Ω] (z : ι → Fin 4 → BaseField)
    (i : ι) : Fin 4 → Ω := algebraMap BaseField Ω ∘ z i
omit [Infinite Ω] in
theorem extend_point (z : ι → Fin 4 → BaseField) (i : ι) (f : Poly4) :
    aeval (R:=Ω) (lifted Ω z i) (extend Ω f) =
      algebraMap BaseField Ω (aeval (z i) f) := by
  rw [extend_apply]
  have hh : aeval (R:=BaseField) (lifted Ω z i) =
      (Algebra.ofId BaseField Ω).comp (aeval (z i)) := by
    ext a
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun hh f
omit [Infinite Ω] in
theorem lifted_injective {z : ι → Fin 4 → BaseField} (hz : Function.Injective z) :
    Function.Injective (lifted Ω z) := by
  intro i j hij
  apply hz
  funext a
  exact (algebraMap BaseField Ω).injective (congrFun hij a)
omit [IsScalarTower BaseField RatZ E] in
theorem Chart.census (c : Chart J g y) {z : ι → Fin 4 → BaseField} {t : Finset ι}
    {H n : ℕ} {w : Ω} (hw : seed E = src E w)
    (hz : Function.Injective z)
    (hP : ∀ i ∈ t, ∀ f : MvPolynomial (Fin 4) Ω, aeval (coords y) f = 0 →
      aeval (lifted Ω z i) f = 0)
    (hV : Good V) (hB : Good B) (hv : Realize (aeval (coords y)) g V B)
    (hH : mixed J [B] ≤ H) (hn : finrank (FieldOf Ω) (aeval (R:=FieldOf Ω) y).range = n) :
    Census y V (varied BaseField (MvPolynomial.X 3)) H n t (fun i => aeval (z i)) := by
  intro d u hu hc f hf hf'
  let a := aeval (R:=Ω) (coords y)
  let P := RingHom.ker a
  let W := liftSystem Ω (extend Ω) V
  let Zwin := varied Ω (MvPolynomial.X 3 : MvPolynomial (Fin 4) Ω)
  have hW : Good W := hV.change_system Ω _
  have hZ : Good Zwin := varied_good _
  obtain ⟨hd,hm⟩ := c.geometric
  have hh : mixed P [W] ≤ H := le_trans (hm _ _ hW hB (realize_extend hv)) hH
  have hs : mixed P [Zwin] = n := by
    rw [← hn]
    apply degree_shifted w _ hd
    unfold coords
    rw [hw]
  have hf₀ : extend Ω f ∈ W^3*Zwin^d := by
    have h := change_mem Ω (extend Ω) hf
    have he : liftSystem Ω (extend Ω) (varied BaseField (MvPolynomial.X 3)) = Zwin := by
      rw [varied,change_span,Set.image_insert_eq,Set.image_singleton,map_one]
      unfold extend
      rw [MvPolynomial.aeval_X]
      rfl
    rw [change_mul,change_pow,change_pow,he] at h
    exact h
  by_contra hnz
  have hnz' : extend Ω f ∉ P := by
    change ¬ a (extend Ω f) = 0
    rw [show a _ = _ from extend_apply (Ω:=Ω) (coords y) f]
    exact hnz
  have hh' := point_cut (u:=u) (RingHom.ker_isPrime a) hd ((hW.pow 3).mul (hZ.pow d))
    hnz' hf₀ (lifted_injective (Ω:=Ω) hz)
    (fun i hi _ h => hP i (hu hi) _ h) (fun i hi => by rw [extend_point,hf' i hi,map_zero])
  have hl : ProperList ([] : List (Submodule Ω (MvPolynomial (Fin 4) Ω))) := by simp [ProperList]
  rw [mixed_mul hl hd (hW.pow 3) (hZ.pow d),mixed_pow hl hd hW,mixed_pow hl hd hZ,hs] at hh'
  have hu' : (3:ℚ)*H+d*(n:ℚ)+1 ≤ u.card := by exact_mod_cast hc
  norm_num at hh'
  linarith
end Iris71.Physical
end
end

/- IrisPhysicalChart -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open MvPolynomial (aeval)
variable {Ω E σ ι : Type} [Field Ω] [Field E] [Finite σ]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {B : Submodule Ω (MvPolynomial σ Ω)}
variable {z : ι → Fin 4 → BaseField} {t : Finset ι}
structure Data (J : Ideal (MvPolynomial σ Ω)) (g : MvPolynomial σ Ω →ₐ[Ω] E)
    (y : Fin 3 → E) (z : ι → Fin 4 → BaseField) (t : Finset ι)
    : Prop extends Chart J g y where
  injective : Function.Injective z
  samples : ∀ i ∈ t, ∀ f : MvPolynomial (Fin 4) Ω, aeval (coords y) f = 0 →
      aeval (lifted Ω z i) f = 0
omit [IsScalarTower BaseField RatZ E] [Algebra BaseField E] [IsScalarTower BaseField Ω E] in
theorem Data.of_projection (h : ∀ f, f ∈ J ↔ g f = 0) (hd : dim J ≤ 1)
    (v : Fin 4 → MvPolynomial σ Ω) (hv : ∀ i, g (v i) = coords y i)
    (hl : ∀ i, v i ∈ standard σ Ω) (hz : Function.Injective z)
    (p : ι → σ → Ω) (hp : ∀ i ∈ t, ∀ f ∈ J, aeval (p i) f = 0)
    (hr : ∀ i ∈ t, ∀ j, aeval (p i) (v j) = lifted Ω z i j) : Data J g y z t := by
  have hh : g.comp (aeval v) = aeval (coords y) := by
    ext i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hv]
  refine ⟨⟨h,hd,fun i => ⟨v i,hl i,hv i⟩⟩,hz,?_⟩
  intro i hi f hf
  have h' : (aeval (R:=Ω) (p i)).comp (aeval v) = aeval (lifted Ω z i) := by
    ext j
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X,hr i hi]
  rw [← h',AlgHom.comp_apply]
  apply hp i hi
  rw [h,← AlgHom.comp_apply g,hh]
  exact hf
theorem Data.evaluation (h : Data J g y z t) :
    ∀ i ∈ t, ∀ f ∈ curve y, MvPolynomial.eval (z i) f = 0 := by
  intro i hi f hf
  have hh := h.samples i hi (extend Ω f) (by rw [extend_apply]; exact (curve_iff y).mp hf)
  rw [extend_point,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at hh
  exact hh
end Iris71.Physical
end
end

/- IrisGeoCharts -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep point4)
open Quartz71.Census (rectPoint)
open Koala7000.IsolatedJet22J (RatZ)
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
def jet (f : R →ₐ[Ω] E) (keep : Keep) : Fin 3 → E :=
  ![f (MvPolynomial.X 0),if keep.first then f (MvPolynomial.X 1) else 0,
    if keep.second then f (MvPolynomial.X 2) else 0]
def conjugate (f : R →ₐ[Ω] E) (w : K) :=
  f (MvPolynomial.X 4) + algebraMap Ω E (label (σ w))
def pair (f : R →ₐ[Ω] E) (w : K) : Fin 3 → E :=
  ![f (MvPolynomial.X 0),conjugate f w,0]
theorem conjugate_trans (hf : ∀ x, x ∈ J ↔ f x = 0) (ht : Nonconstant J 4) (w : K) :
    Transcendental Ω (conjugate f w) := by
  intro ha
  have hx := ha.sub (isAlgebraic_algebraMap (A:=E) (label (σ w)))
  apply coordinate_trans hf ht
  simpa only [conjugate,add_sub_cancel_right] using hx
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E]
theorem Fibre.shift (hf : Fibre J f) (w : K) :
    f (MvPolynomial.X 3 + MvPolynomial.C (label w)) = src E (label w) := by
  rw [map_add,hf.seed,src_eq]
  exact congrArg (_ + ·) (f.commutes _)
variable [Algebra RatZ E]
theorem Fibre.jet_data (hf : Fibre J f) (hd : dim J ≤ 1) (hz : On G w J Γ)
    (hs : Physical.seed E = src E (label w)) (keep : Keep) :
    Data J f (jet f keep) (point4 keep G) Γ := by
  apply Data.of_projection hf.vanish hd (jetMap keep w) _ (jet_linear w keep)
    (jet_injective G keep) (point G w) hz (fun z _ => jet_actual G w z keep)
  intro i
  fin_cases i
  · rfl
  · by_cases h : keep.first = true <;> simp [jetMap,Physical.coords,jet,h]
  · by_cases h : keep.second = true <;> simp [jetMap,Physical.coords,jet,h]
  · exact (hf.shift w).trans hs.symm
theorem Fibre.rect_data (hf : Fibre J f) (hd : dim J ≤ 1) (hz : On G w J Γ)
    (hs : Physical.seed E = src E (label w)) :
    Data J f (pair f w) (rectPoint G) Γ := by
  apply Data.of_projection hf.vanish hd (rectMap w) _ (rect_linear w)
    (rect_injective G) (point G w) hz (fun z _ => rect_actual G w z)
  intro i
  fin_cases i
  · rfl
  · change f (MvPolynomial.X 4 + MvPolynomial.C (label (σ w))) = conjugate f w
    rw [map_add,conjugate]
    exact congrArg (_ + ·) (f.commutes _)
  · exact map_zero f
  · exact (hf.shift w).trans hs.symm
end Iris71.Geo
end
end

/- IrisPhysicalProject -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open MvPolynomial (aeval)
variable {Ω E σ ι D : Type} [Field Ω] [Infinite Ω] [Field E] [Finite σ] [Field D]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {V : Submodule BaseField Poly4} {B : Submodule Ω (MvPolynomial σ Ω)}
variable {S : Set (Fin 3 →₀ ℕ)}
theorem recorded_range (D : Type) [Field D] [Algebra D E] [Algebra RatZ D] [IsScalarTower RatZ D E]
    (y : Fin 3 → E) (V : Submodule BaseField Poly4) :
    ∀ x ∈ Recorded y V, x ∈ (aeval (R:=D) y).range := by
  let A := (aeval (R:=D) y).range
  let A' := (A.restrictScalars RatZ).restrictScalars BaseField
  have hc (i : Fin 4) : coords y i ∈ A' := by
    fin_cases i
    · exact ⟨MvPolynomial.X 0,MvPolynomial.aeval_X y 0⟩
    · exact ⟨MvPolynomial.X 1,MvPolynomial.aeval_X y 1⟩
    · exact ⟨MvPolynomial.X 2,MvPolynomial.aeval_X y 2⟩
    · exact (A.restrictScalars RatZ).algebraMap_mem (algebraMap (Polynomial BaseField) RatZ Polynomial.X)
  rintro _ ⟨f,_,rfl⟩
  exact aeval_mem A' _ hc f
variable [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
variable [Algebra RatZ (FieldOf Ω)] [IsScalarTower RatZ (FieldOf Ω) E] [Module.Finite (FieldOf Ω) E]
theorem Chart.dichotomy [Normal BaseField Ω] (c : Chart J g y)
    {z : ι → Fin 4 → BaseField} {t : Finset ι} {H : ℕ} {w : Ω} (hw : seed E = src E w)
    (hz : Function.Injective z)
    (hP : ∀ i ∈ t, ∀ f : MvPolynomial (Fin 4) Ω, aeval (coords y) f = 0 →
      aeval (lifted Ω z i) f = 0)
    (hV : Good V) (hB : Good B) (hv : Realize (aeval (coords y)) g V B)
    (hH : mixed J [B] ≤ H) (hn : finrank (FieldOf Ω) E < p7000)
    (h0 : Transcendental BaseField (y 0))
    (hy : ∀ i, y i ∈ Recorded y V) (hi : ∀ x ∈ Recorded y V, x ∈ image y S)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ span (FieldOf Ω) (Recorded y V : Set E)) :
    t.card ≤ 6*H ∨ Ready Ω y S := by
  let D := FieldOf Ω
  let A := (aeval (R:=D) y).range
  let U := span D (Recorded y V : Set E)
  have ha : U = A.toSubmodule := by
    apply le_antisymm
    · exact span_le.mpr (fun _ hx => recorded_range D y V _ hx)
    · rintro _ ⟨p,rfl⟩
      exact hspan p
  have hdim : finrank D A = finrank D U := by rw [ha,Subalgebra.finrank_toSubmodule]
  obtain ⟨b,hb,hs,hl⟩ := exists_fun_fin_finrank_span_eq D (Recorded y V : Set E)
  have hp : 0 < finrank D U := by rw [← hdim]; exact finrank_pos
  have hn' : finrank D U < p7000 := (Submodule.finrank_le _).trans_lt hn
  have hg : ∀ x ∈ (Recorded y V)^2, x ∈ span D (Set.range b) := by
    intro x hx
    rw [hs]
    change x ∈ U
    rw [ha]
    rw [sq] at hx
    exact Submodule.mul_induction_on hx
      (fun _ h _ h' => A.mul_mem (recorded_range D y V _ h) (recorded_range D y V _ h'))
      (fun _ _ h h' => A.add_mem h h')
  have hf := fractions (E:=E) w
  rw [← hw] at hf
  have hZ := varied_good (K:=BaseField) (MvPolynomial.X 3 : Poly4)
  exact from_basis (D:=D) (Ω:=Ω) h0 hp hn' (Module.Finite.iff_fg.mp hV.2) hV.1
    (Module.Finite.iff_fg.mp hZ.2) hZ.1 (subset_span (by simp)) hy hi hl hb hg
    hw.symm (trans w) hf (c.census hw hz hP hV hB hv hH hdim)
end Iris71.Physical
end
end

/- IrisPhysicalSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open Bezoutian3Cap7000 (embed3 proj3 toPoly3Z_monomial_embed3)
open Koala7014.Bezout4Cap (Cap4 Support4Cap Support4Cap3)
open Quartz71.Census (Slice Rectangle)
open MvPolynomial (aeval monomial restrictSupport)
def window (S : Set (Fin 3 →₀ ℕ)) : Submodule BaseField Poly4 :=
  restrictSupport BaseField (embed3 '' S)
def value {E : Type} [Field E] (y : Fin 3 → E) (m : Fin 3 →₀ ℕ) :=
  y 0 ^ m 0 * y 1 ^ m 1 * y 2 ^ m 2
def space {E : Type} [Field E] (D : Type) [Field D] [Algebra D E]
    (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) : Submodule D E := span D (value y '' S)
variable {E D : Type} [Field E] [Field D] [Algebra D E]
variable {S : Set (Fin 3 →₀ ℕ)} {y : Fin 3 → E}
theorem eval_jet (D : Type) [Field D] [Algebra D E] (y : Fin 3 → E) (m : Fin 3 →₀ ℕ) :
    aeval y (monomial m (1 : D)) = value y m := by
  rw [MvPolynomial.monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three,map_mul,map_mul,map_pow,map_pow,map_pow]
  simp [value]
theorem window_good (h₀ : 0 ∈ S) (h : S.Finite) : Good (window S) := by
  let : Finite (embed3 '' S) := (h.image _).to_subtype
  exact support_good ⟨0,h₀,by simp [embed3]⟩
theorem slice_flat (s : Cap4) : embed3 '' Slice s = flat s := by
  ext m
  constructor
  · rintro ⟨a,ha,rfl⟩
    simp [flat,Support4Cap,embed3]
    simpa [Quartz71.Census.Slice,Support4Cap3] using ha
  · intro hm
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hm
    refine ⟨proj3 m,?_,?_⟩
    · simpa [Quartz71.Census.Slice,Support4Cap3,proj3] using And.intro h₁ (And.intro h₂ (And.intro h₃ h₄))
    · ext i
      fin_cases i <;> simp [embed3,proj3] <;> omega
variable [Algebra BaseField E] [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
theorem window_eval (y : Fin 3 → E) (m : Fin 3 →₀ ℕ) :
    aeval (coords y) (monomial (embed3 m) (1:BaseField)) = value y m := by
  rw [← eval,toPoly3Z_monomial_embed3,eval_jet]
theorem record_eq (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) :
    Recorded y (window S) = space BaseField y S := by
  rw [Recorded,window,MvPolynomial.restrictSupport_eq_span,Submodule.map_span,
    Set.image_image,Set.image_image,space]
  simp only [AlgHom.toLinearMap_apply,window_eval]
theorem image_eq (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) :
    image y S = space RatZ y S := by simp only [image,eval_jet,space]
theorem record_image (y : Fin 3 → E) (S : Set (Fin 3 →₀ ℕ)) :
    ∀ x ∈ Recorded y (window S), x ∈ image y S := by
  rw [record_eq,image_eq]
  exact fun _ hx => (span_le_restrictScalars (R:=BaseField) (S:=RatZ) _) hx
theorem record_coords (h : ∀ i, y i = 0 ∨ Finsupp.single i 1 ∈ S) :
    ∀ i, y i ∈ Recorded y (window S) := by
  intro i
  rcases h i with he|hi
  · rw [he]; exact zero_mem _
  · rw [record_eq]
    apply subset_span
    exact ⟨_,hi,by fin_cases i <;> simp [value]⟩
variable [Algebra RatZ D] [IsScalarTower RatZ D E]
theorem record_span (h : ∀ p, aeval (R:=D) y p ∈ space D y S) :
    ∀ p, aeval (R:=D) y p ∈ span D (Recorded y (window S) : Set E) := by
  rw [record_eq,space]
  let : Algebra BaseField D := ((algebraMap RatZ D).comp (algebraMap BaseField RatZ)).toAlgebra
  let : IsScalarTower BaseField D E := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply BaseField RatZ E,IsScalarTower.algebraMap_apply RatZ D E]
    rfl
  rw [span_span_of_tower]
  exact h
end Iris71.Physical
end
end

/- IrisPhysicalSwap -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open MvPolynomial (aeval monomial rename renameEquiv)
open Iris71.Descent
variable {E Ω σ : Type*} [Field E] [Field Ω] [Finite σ] [Infinite Ω]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {S : Set (Fin 3 →₀ ℕ)}
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable (y : Fin 3 → E)
def s3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def s4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
def flipped : Fin 3 → E := y ∘ s3
theorem flipped_coords : coords (flipped y) = coords y ∘ s4 := by
  funext i
  fin_cases i <;> rfl
def exchange : Poly3Z ≃ₐ[RatZ] Poly3Z := renameEquiv RatZ s3
theorem exchange_ideal :
    (curve (flipped y)).map toPoly3Z =
      ((curve y).map toPoly3Z).map (exchange : Poly3Z →+* Poly3Z) := by
  rw [generic,generic]
  refine Eq.trans ?_ (Ideal.map_comap_of_equiv (I:=RingHom.ker (aeval (R:=RatZ) y))
    exchange.toRingEquiv).symm
  ext p
  rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
  change aeval (flipped y) p = 0 ↔ aeval y (rename s3.symm p) = 0
  rw [MvPolynomial.aeval_rename]
  rfl
def swapPayload : Payload y ≃ₐ[RatZ] Payload (flipped y) :=
  Ideal.quotientEquivAlg _ _ exchange (exchange_ideal y)
theorem swap_payload_mk (p : Poly3Z) :
    swapPayload y (Ideal.Quotient.mk _ p) =
    Ideal.Quotient.mk _ (rename s3 p) := rfl
theorem spans_all : Spans (curve y) Set.univ := by
  apply spans
  intro p
  rw [MvPolynomial.as_sum p,map_sum]
  apply sum_mem
  intro d hd
  have he : monomial d (p.coeff d) = p.coeff d • (monomial d (1:RatZ)) :=
    by simp [MvPolynomial.smul_monomial]
  rw [he,map_smul]
  exact smul_mem _ _ (subset_span ⟨d,Set.mem_univ _,rfl⟩)
variable {y}
theorem flip_core (hc : Core (curve y)) (ht : Transcendental BaseField (y 1)) :
    Core (curve (flipped y)) := by
  letI := hc.fin_over_z
  let e := swapPayload y
  have he := e.toLinearEquiv.finrank_eq
  have hf : Module.Finite RatZ (Payload (flipped y)) :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  have hp : 1 ≤ finrank RatZ (Payload (flipped y)) := hc.deg_pos.trans_eq he
  have hn : finrank RatZ (Payload (flipped y)) < p7000 := he.symm.trans_lt hc.deg_lt_p
  refine ⟨?_,dom _ seed_transcendental,dom _ ht,hf,hp,hn⟩
  letI := RingHom.ker_isPrime (aeval (R:=RatZ) (flipped y))
  exact Ideal.comap_isPrime _ _
theorem Ready.flip (h : Ready Ω y S) (ht : Transcendental BaseField (y 1)) :
    Ready Ω (flipped y) Set.univ := by
  refine ⟨flip_core h.core ht,spans_all _,?_⟩
  intro V hv
  apply Direct.mono (h.direct _ (hv.map (rename s4).toLinearMap))
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨_,⟨p,hp,rfl⟩,?_⟩
  change aeval (coords y) (rename s4 p) = aeval (coords (flipped y)) p
  rw [MvPolynomial.aeval_rename,flipped_coords]
theorem Chart.flip (h : Chart J g y) : Chart J g (flipped y) :=
  ⟨h.vanish,h.small,fun i => by rw [flipped_coords];exact h.linear (s4 i)⟩
end Iris71.Physical
end
end

/- IrisPhysicalPlaces -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 Bezoutian4Cap7014
open Bezoutian3Cap7000 (baseFieldEquivRatFunc toPoly3Z_X_lt)
variable {C : Ideal Poly4} {a d : ℕ}
abbrev FieldX (hC : Witness C a) := FiberX L (CurveK4 C hC)
def underlying (hC : Witness C a) : FieldX hC ≃+* (Poly3Z ⧸ C.map toPoly3Z) :=
  (toFX L (CurveK4 C hC)).symm.trans (CurveK4.ringEquivQuot C hC)
theorem underlying_base (hC : Witness C a) (r : BaseField) :
    underlying hC (algebraMap (RatFunc L) (FieldX hC) (baseFieldEquivRatFunc r)) =
      algebraMap RatZ (Poly3Z ⧸ C.map toPoly3Z) (algebraMap BaseField RatZ r) := by
  rw [← evalFX_C]
  change CurveK4.ringEquivQuot C hC (CurveK4.fromPoly4 C hC (MvPolynomial.C r)) = _
  rw [CurveK4.fromPoly4_C]
  rfl
theorem underlying_coord (hC : Witness C a) (i : Fin 3) :
    underlying hC (evalFX hC (MvPolynomial.X i.castSucc)) =
      Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  change Ideal.Quotient.mk _ (toPoly3Z (MvPolynomial.X i.castSucc)) = _
  rw [toPoly3Z_X_lt]
variable {E : Type*} [Field E] [Algebra RatZ E] [Algebra BaseField E]
variable [IsScalarTower BaseField RatZ E] {y : Fin 3 → E}
variable (hc : Witness (curve y) a) (hd : Witness (curve (flipped y)) d)
def exchangeFX : FieldX hc ≃ₐ[RatFunc L] FieldX hd where
  __ := ((underlying hc).trans (swapPayload y).toRingEquiv).trans (underlying hd).symm
  commutes' r := by
    obtain ⟨u,rfl⟩ := baseFieldEquivRatFunc.surjective r
    apply (underlying hd).injective
    change underlying hd ((underlying hd).symm (swapPayload y (underlying hc (algebraMap (RatFunc L) (FieldX hc) (baseFieldEquivRatFunc u))))) = _
    rw [RingEquiv.apply_symm_apply,underlying_base,underlying_base,AlgEquiv.commutes]
theorem exchangeFX_coordinate :
    exchangeFX hc hd (evalFX hc (MvPolynomial.X 1)) = evalFX hd (MvPolynomial.X 0) := by
  apply (underlying hd).injective
  change underlying hd ((underlying hd).symm (swapPayload y
    (underlying hc (evalFX hc (MvPolynomial.X (Fin.castSucc 1)))))) =
      underlying hd (evalFX hd (MvPolynomial.X (Fin.castSucc 0)))
  rw [RingEquiv.apply_symm_apply,underlying_coord,underlying_coord,swap_payload_mk,
    MvPolynomial.rename_X]
  rfl
end Iris71.Physical
end
end

/- IrisPhysicalPole -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz71.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 Bezoutian4Cap7014
variable {C : Ideal Poly4} {a d : ℕ}
def simple (hc : Witness C a) (i : Fin 4) :=
  poleDivOfSet hc ({0,Finsupp.single i 1} : Set (Fin 4 →₀ ℕ))
theorem simple_at (hc : Witness C a) (i : Fin 4) (v : Place (RatFunc L) (FieldX hc)) :
    simple hc i v =
      ((max 0 (-Place.ord (RatFunc L) (FieldX hc) v (evalFX hc (MvPolynomial.X i)))).toNat : ℤ) := by
  classical
  let S := ({0,Finsupp.single i 1} : Set (Fin 4 →₀ ℕ))
  have hs : S.toFinite.toFinset = {0,Finsupp.single i 1} := by ext; simp [S]
  have ho : Place.ord (RatFunc L) (FieldX hc) v 1 = 0 := by simp [Place.ord]
  unfold simple
  rw [poleDivOfSet_apply,hs,Finset.sup_insert,Finset.sup_singleton]
  simp [MvPolynomial.monomial_zero',MvPolynomial.X,ho]
variable {E : Type*} [Field E] [Algebra RatZ E] [Algebra BaseField E]
variable [IsScalarTower BaseField RatZ E] {y : Fin 3 → E}
theorem simple_swap (hc : Witness (curve y) a) (hd : Witness (curve (flipped y)) d) :
    Divisor.deg (RatFunc L) (FieldX hd) (simple hd 0) =
    Divisor.deg (RatFunc L) (FieldX hc) (simple hc 1) := by
  obtain ⟨e,_,ho,he⟩ := exists_place_equiv_of_ringEquiv (exchangeFX hc hd)
  have hv (P : Place (RatFunc L) (FieldX hc)) : simple hd 0 (e P) = simple hc 1 P := by
    rw [simple_at,simple_at,← exchangeFX_coordinate hc hd,ho]
  have hs : (simple hd 0).support = (simple hc 1).support.map e.toEmbedding := by
    ext Q
    simp only [Finsupp.mem_support_iff,Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨e.symm Q,?_,e.apply_symm_apply Q⟩
      rwa [← hv,e.apply_symm_apply]
    · rintro ⟨P,hP,rfl⟩
      rwa [hv]
  unfold Divisor.deg
  rw [Finsupp.sum,Finsupp.sum,hs,Finset.sum_map]
  exact Finset.sum_congr rfl fun P _ => by simp only [Equiv.toEmbedding_apply,hv,he]
variable {Ω σ : Type*} [Field Ω] [Finite σ] [Infinite Ω]
variable [Algebra BaseField Ω] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable {S : Set (Fin 3 →₀ ℕ)}
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
open Atlas71.Multi
theorem Ready.pole_one (h : Ready Ω y S) (c : Chart J g y)
    (ht : Transcendental BaseField (y 1))
    {V : Submodule Ω (MvPolynomial σ Ω)} (hv : Good V) (hx : y 1 ∈ V.map g.toLinearMap)
    {H : ℕ} (hle : mixed J [V] ≤ H) : PoleBound (curve y) 1 H := by
  have h' := h.flip ht
  obtain ⟨d,hd⟩ := h'.core.witness
  have hp := h'.pole c.flip hv hx hle d hd
  intro a hc
  exact (simple_swap hc hd).symm.trans_le hp
end Iris71.Physical
end
end

/- IrisPhysicalPrice -/
section
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3 Support4Cap3_finite zero_mem_Support4Cap3)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open MvPolynomial (aeval)
variable {Ω E σ : Type} [Field Ω] [Infinite Ω] [Field E] [Finite σ]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E] [Normal BaseField Ω]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {W : Submodule Ω (MvPolynomial σ Ω)}
variable {S : Set (Fin 3 →₀ ℕ)}
variable [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
variable [Algebra RatZ (FieldOf Ω)] [IsScalarTower RatZ (FieldOf Ω) E] [Module.Finite (FieldOf Ω) E]
variable {r : I → K} {G F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Data.alternative {z : K → Fin 4 → BaseField} (c : Data J g y z Γ)
    {v : Ω} (hv : seed E = src E v) (hn : finrank (FieldOf Ω) E < p7000)
    (h0 : Transcendental BaseField (y 0))
    (hS : 0 ∈ S) (hf : S.Finite) (hy : ∀ i, y i = 0 ∨ Finsupp.single i 1 ∈ S)
    (hW : Good W) (hw : ∀ m ∈ S, value y m ∈ W.map g.toLinearMap)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ space (FieldOf Ω) y S) :
    (Γ.card : ℚ) ≤ 6 * mixed J [W] ∨ Ready Ω y S := by
  have he : Realize (aeval (coords y)) g (window S) W := by
    apply realize_support
    rintro _ ⟨m,hm,rfl⟩
    rw [window_eval]
    exact hw _ hm
  have hh : mixed J [W] = ((symbol J [W]).toNat : ℚ) := by
    have hh := symbol_lower (l:=[W]) (I:=J) (by simpa [ProperList] using hW) c.small
    unfold mixed
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hh]
  rcases c.toChart.dichotomy hv c.injective c.samples (window_good hS hf) hW he hh.le hn h0
    (record_coords hy) (record_image y S) (record_span hspan) with hl|hr
  · left;rw [hh];exact_mod_cast hl
  · exact .inr hr
theorem Data.jet {keep : Keep} {s : Cap4} (c : Data J g y (point4 keep G) Γ)
    (h : Quartz71.Input r G t B V F a w) (hΓ : Γ ⊆ t)
    {v : Ω} (hv : seed E = src E v) (hn : finrank (FieldOf Ω) E < p7000)
    (h0 : Transcendental BaseField (y 0))
    (hk : Admissible keep s) (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178363 (131071 + (B.natDegree-a)) s < 129*p7000)
    (hy : ∀ i, y i = 0 ∨ Finsupp.single i 1 ∈ Quartz71.Census.Slice s)
    (hW : Good W) (hw : ∀ m ∈ Quartz71.Census.Slice s, value y m ∈ W.map g.toLinearMap)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ space (FieldOf Ω) y (Quartz71.Census.Slice s)) :
    (10000 : ℚ) * Γ.card ≤ (Kcost1 178363 (131071 + (B.natDegree-a)) s : ℚ) * mixed J [W] := by
  rcases c.alternative hv hn h0 (zero_mem_Support4Cap3 ..) (Support4Cap3_finite ..) hy hW hw hspan
    with hl|hr
  · have hmin : (89000:ℚ) ≤ Kcost1 178363 (131071 + (B.natDegree-a)) s := by
      exact_mod_cast (le_max_left _ _ : 89000 ≤ Kcost1 178363 (131071 + (B.natDegree-a)) s)
    have hh := mixed_nonneg (l:=[W]) (I:=J) (by simpa [ProperList] using hW) c.small
    linarith only [hl,hh,mul_le_mul_of_nonneg_right hmin hh]
  · have he := h.spanning hΓ keep hk hch hp heps hr.core hr.spans c.evaluation
    push_cast at he
    refine he.trans (mul_le_mul_of_nonneg_left (hr.cap c.toChart hch hW ?_) (Nat.cast_nonneg _))
    apply realize_support
    rw [← slice_flat]
    rintro _ ⟨m,hm,rfl⟩
    rw [window_eval]
    exact hw _ hm
end Iris71.Physical
end
end

/- IrisPhysicalRect -/
section
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3 Support4Cap3_finite zero_mem_Support4Cap3)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open MvPolynomial (aeval)
variable {Ω E σ : Type} [Field Ω] [Infinite Ω] [Field E] [Finite σ]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E] [Normal BaseField Ω]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {W : Submodule Ω (MvPolynomial σ Ω)}
variable {S : Set (Fin 3 →₀ ℕ)}
variable [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
variable [Algebra RatZ (FieldOf Ω)] [IsScalarTower RatZ (FieldOf Ω) E] [Module.Finite (FieldOf Ω) E]
variable {r : I → K} {G F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open _root_.Twice.Atlas71 (pow_inc)
theorem rectangle_finite (d a : ℕ) : (Rectangle d a).Finite := by
  apply (Support4Cap3_finite (d+a) a 0 a).subset
  rintro m ⟨h₀,h₁,h₂⟩
  exact ⟨by omega,by omega,by omega,by omega⟩
theorem mixed_nat (hW : Good W) (hd : dim J ≤ 1) : ∃ H : ℕ, mixed J [W] = H := by
  have hh := symbol_lower (l:=[W]) (I:=J) (by simpa [ProperList] using hW) hd
  refine ⟨(symbol J [W]).toNat,?_⟩
  unfold mixed
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hh]
theorem rectangle_system (d₁ b : ℕ) {U T : Submodule Ω (MvPolynomial σ Ω)}
    (hd : dim J ≤ 1)
    (hU : Good U) (hu : y 0 ∈ U.map g.toLinearMap) (hT : Good T) (ht : y 1 ∈ T.map g.toLinearMap) :
    ∃ M, Good M ∧ mixed J [M] = d₁*mixed J [U] + b*mixed J [T] ∧
      ∀ m ∈ Rectangle d₁ b, value y m ∈ M.map g.toLinearMap := by
  let M := U^d₁*T^b
  have hm : Good M := (hU.pow d₁).mul (hT.pow b)
  have hw (m : Fin 3 →₀ ℕ) (h : m ∈ Rectangle d₁ b) : value y m ∈ M.map g.toLinearMap := by
    obtain ⟨d,e,f⟩ := h
    rw [value,f,pow_zero,mul_one]
    unfold M
    rw [Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
    have hu' : (1:E) ∈ U.map g.toLinearMap := ⟨1,hU.1,map_one g⟩
    have ht' : (1:E) ∈ T.map g.toLinearMap := ⟨1,hT.1,map_one g⟩
    exact mul_mem_mul (pow_inc hu' d (Submodule.pow_mem_pow _ hu _))
      (pow_inc ht' e (Submodule.pow_mem_pow _ ht _))
  refine ⟨M,hm,?_,hw⟩
  have hh : ProperList ([] : List (Submodule Ω (MvPolynomial σ Ω))) := by simp [ProperList]
  unfold M
  rw [mixed_mul hh hd (hU.pow d₁) (hT.pow b),mixed_pow hh hd hU,
    mixed_pow hh hd hT]
theorem Data.rectangle {U T : Submodule Ω (MvPolynomial σ Ω)} {b : ℕ}
    (c : Data J g y (rectPoint G) Γ) (h : Quartz71.Input r G t B V F a w) (hΓ : Γ ⊆ t)
    {v : Ω} (hv : seed E = src E v) (hn : finrank (FieldOf Ω) E < p7000) (hb : 1 ≤ b)
    (h0 : Transcendental BaseField (y 0)) (h1 : Transcendental BaseField (y 1)) (h2 : y 2 = 0)
    (hU : Good U) (hu : y 0 ∈ U.map g.toLinearMap) (hT : Good T) (ht : y 1 ∈ T.map g.toLinearMap)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ space (FieldOf Ω) y (Rectangle 1000 b)) :
    (10000 : ℚ)*Γ.card ≤ 89000 * (1000*mixed J [U] + b*mixed J [T]) := by
  obtain ⟨M,hm,he,hw⟩ := rectangle_system 1000 b c.small hU hu hT ht
  have hy (i : Fin 3) : y i = 0 ∨ Finsupp.single i 1 ∈ Rectangle 1000 b := by
    fin_cases i
    · exact .inr (by simp [Rectangle])
    · exact .inr (by simp [Rectangle,hb])
    · exact .inl h2
  rcases c.alternative hv hn h0 (by simp [Rectangle]) (rectangle_finite 1000 b) hy hm hw hspan
    with hl|hr
  · rw [he] at hl
    norm_num at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℚ) Γ.card]
  · obtain ⟨H,hH⟩ := mixed_nat hU c.small
    obtain ⟨n,hn⟩ := mixed_nat hT c.small
    rw [hH,hn]
    exact_mod_cast h.rectangle hΓ hr.core hr.spans (hr.pole c.toChart hU hu hH.le)
      (hr.pole_one c.toChart h1 hT ht hn.le) c.evaluation
end Iris71.Physical
end
end
end Twice
