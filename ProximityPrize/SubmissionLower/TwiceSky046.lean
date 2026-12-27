-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky045
import ProximityPrize.SubmissionLower.TwiceNorth046
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoValue -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open Quartz71 (physical seed XField)
open Quartz71.Curve (toBase_point scalarPoint point4 value)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc)
open scoped Polynomial.Bivariate
variable {w : K} {G : Decoders} {Γ t : Finset K} {h d u : ℕ}
theorem to_labels {P : Polynomial (Polynomial Ω)} (hP : P ≠ 0) (hg : Iris71.Rect.Grid P d u)
    (hv : ∀ z ∈ Γ, Polynomial.aevalAeval (label z) (point G w z 0) P = 0) :
    ∃ c : ↥(shape d u) → XField, (∃ i, c i ≠ 0) ∧ ∀ z ∈ Γ,
      ∑ j, c j * ((seed z)^j.val.2 * (physical (G z))^j.val.1) = 0 := by
  obtain ⟨c,hc,h⟩ := hg.transfer baseFieldEquivRatFunc.toRingEquiv hP
  refine ⟨c,hc,?_⟩
  intro z hz
  have hh := h (point4 value G z 3) (point4 value G z 0) (hv z hz)
  have ht (i : Fin 4) : baseFieldEquivRatFunc.toRingEquiv (point4 value G z i) =
      scalarPoint G z i := by
    rw [← toBase_point];exact baseFieldEquivRatFunc.apply_symm_apply _
  simp only [ht] at hh
  exact hh
theorem law_le {n u d : ℕ} (hu : 2 ≤ u)
    (hn : 10000 * n ≤ 10000 * u + 10000 * d + 89000 * (u-1) * d) :
    (n:ℚ) ≤ 89/10*u*d+u := by
  have hh : (10000:ℚ)*n ≤ 10000*u+10000*d+89000*((u:ℚ)-1)*d := by
    have hh : (10000:ℚ)*n ≤ 10000*u+10000*d+89000*((u-1:ℕ):ℚ)*d := by exact_mod_cast hn
    rwa [Nat.cast_sub (show 1 ≤ u by omega),Nat.cast_one] at hh
  linarith only [hh,show (0:ℚ) ≤ d from Nat.cast_nonneg _]
theorem Packet.value_price (p : Packet G w t h) (hl : 980 ≤ h) (hh : h ≤ 5433)
    (hΓ : Γ ⊆ t) {P : Polynomial (Polynomial Ω)} (hP : P ≠ 0) (hg : Iris71.Rect.Grid P d u)
    (hd : 1 ≤ d) (hu : 1 ≤ u) (ht : u ≤ 448)
    (hv : ∀ z ∈ Γ, Polynomial.aevalAeval (label z) (point G w z 0) P = 0) :
    (Γ.card:ℚ) ≤ 89/10*u*d+u := by
  obtain ⟨r,B,V,F,a,hI,_⟩ := p.input hl hh
  obtain ⟨c,hc,h⟩ := to_labels hP hg hv
  rcases eq_or_lt_of_le hu with he|he
  · subst u
    have hd' := (build_grid c).1
    have hn := hI.linear_value hΓ hd ((horizontal_coeff _ 1).trans hd')
      ((horizontal_coeff _ 0).trans hd') (linear_ne hc)
      (fun z hz => (linear_eval (c:=c) _ _).trans (h z hz))
    have h₁ : (Γ.card:ℚ) < 7*d := by exact_mod_cast hn
    rw [Nat.cast_one]
    linarith only [h₁,show (0:ℚ) ≤ d from Nat.cast_nonneg _]
  · obtain ⟨h₀,h₁,h₂,h₃⟩ := pack_degree c
    apply law_le he
    apply hI.scalar_small hΓ (pack_ne hc) h₁ h₂ h₀ h₃ he ht
    intro z hz
    rw [pack_eval]
    exact h z hz
end Iris71.Geo
end
end

/- IrisPairRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Pair
open Module Submodule Polynomial
variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
theorem rank_grid (e : F →ₐ[k] E) (x y : F) (a b : ℕ) :
    finrank k (Rect.evalGrid k (e x) (e y) a b).range = finrank k (Rect.evalGrid k x y a b).range := by
  have he : Rect.evalGrid k (e x) (e y) a b = e.toLinearMap.comp (Rect.evalGrid k x y a b) := by
    apply LinearMap.ext
    intro p
    exact (eval_pair e x y _).symm
  rw [he,LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm
theorem minpoly_shift [Module.Finite k E] (x : E) (c : k) :
    (minpoly k (x+algebraMap k E c)).natDegree = (minpoly k x).natDegree := by
  have h : IntermediateField.adjoin k ({x+algebraMap k E c} : Set E) =
      IntermediateField.adjoin k ({x} : Set E) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      exact add_mem (IntermediateField.subset_adjoin k _ (by simp)) (IntermediateField.algebraMap_mem _ _)
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      let A := IntermediateField.adjoin k ({x+algebraMap k E c} : Set E)
      have hx : x + algebraMap k E c ∈ A := IntermediateField.subset_adjoin k _ (by simp)
      change x ∈ A
      simpa using A.sub_mem hx (A.algebraMap_mem c)
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite k (x+algebraMap k E c)),
    ← IntermediateField.adjoin.finrank (IsIntegral.of_finite k x),h]
end Iris71.Pair
namespace Iris71.Census
variable {n m u n' H : ℚ}
theorem bill_mono (h : m ≤ n) : bill u m n' H ≤ bill u n n' H := by
  have hm : 0 ≤ μ u := (μ_pos _).le
  unfold bill error
  linarith only [h,mul_le_mul_of_nonneg_left h (mul_nonneg hm p_pos.le)]
end Iris71.Census
end
end

/- IrisGeoBilling -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Polynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
def RelationPrice (k : Type) [Field k] [Algebra k E] (x y : E) (n' H N : ℚ) : Prop :=
  ∀ P : (Polynomial (Polynomial k)), Prime P → aevalAeval x y P = 0 →
    0 < P.natDegree → P.natDegree ≤ 111 → 0 < horizontal P →
    finrank k (evalGrid k x y (horizontal P) P.natDegree).range =
      horizontal P*P.natDegree+horizontal P+P.natDegree →
    ∃ δ : ℚ, 0 ≤ δ ∧ δ*finrank k E ≤
      ((horizontal P : ℚ)*P.natDegree+horizontal P+P.natDegree)*
        ((horizontal P : ℚ)*n'+(P.natDegree : ℚ)*H) ∧
      N ≤ 89/10*P.natDegree*(Census.p*horizontal P+δ)+P.natDegree
theorem conjugate_degree (f : R →ₐ[Ω] E) (w : K) :
    (minpoly (Generic 1) (conjugate f w)).natDegree =
      (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree := by
  rw [conjugate,IsScalarTower.algebraMap_apply Ω (Generic 1) E]
  exact Pair.minpoly_shift ..
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
variable {u : ℚ}
theorem Marked.receipt (h : Marked J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hg : Algebra.adjoin (Generic 1) ({x,y} : Set F) = ⊤)
    (hd : lineR J < (p7000:ℚ)*lineN J)
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    Census.Receipt (Generic 1) x y (lineR J) (lineH J) Γ.card := by
  refine ⟨hg,h.small_price hf hy,?_,h.rect_price hf hx hy,?_,?_⟩
  · intro P hp he hz _ hle
    apply h.scalar_price hf
    rw [← hy,minpoly.algHom_eq _ e.injective]
    exact (Pair.value_degree hp.ne_zero he hz).trans (hle.trans (by decide))
  · intro P hp he hz
    left
    have hl := (hf.seed_price h.size.le h.samples).resolve_right (not_le.mpr hd)
    have ha : (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree ≤ horizontal P := by
      rw [← conjugate_degree f w,← hx,minpoly.algHom_eq _ e.injective]
      exact Pair.seed_degree hp.ne_zero he hz
    have ha' : ((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree : ℚ) ≤ horizontal P :=
      Nat.cast_le.mpr ha
    change (Γ.card : ℚ) ≤ lineR J + Census.p*_ at hl
    linarith only [hl,mul_le_mul_of_nonneg_left ha' Census.p_pos.le]
  · intro P hp he hj ha hn hg
    have hj' : P.natDegree ≤ 111 := by
      have ht := hn.vertical
      have hu : (P.natDegree : ℚ) < 112 := by linarith only [ht]
      exact Nat.le_of_lt_succ (by exact_mod_cast hu)
    rw [← hx,← hy] at hr
    obtain ⟨δ,hδ,h₁,h₂⟩ := hr P hp (by rw [← Pair.eval_pair e,he,map_zero]) hj hj' ha
      (by rw [Pair.rank_grid e];exact hg)
    have hm : finrank (Generic 1) F ≤ finrank (Generic 1) E :=
      LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
    exact ⟨δ,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hδ).trans h₁,h₂⟩
theorem Marked.bound (h : Marked J G w Γ) (hf : Fibre J f)
    (hc : Census.Caps u (lineN J) (lineR J) (lineH J))
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    (Γ.card : ℚ) ≤ Census.bill u (lineN J) (lineR J) (lineH J) := by
  rcases lt_or_ge (lineR J) ((p7000:ℚ)*lineN J) with hd|hd
  · apply Pair.via (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
    intro F _ _ _ e x y hx hy hg
    have hm : (finrank (Generic 1) F : ℚ) ≤ lineN J := by
      rw [hf.degree]
      exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
        (f:=e.toLinearMap) e.injective)
    apply le_trans _ (Census.bill_mono hm)
    apply (h.receipt hf hx hy hg hd hr).bound
    exact ⟨hc.time,Nat.cast_pos.mpr finrank_pos,hc.reverse,hc.height,hc.cap⟩
  · have hn : (finrank (Generic 1) E : ℚ) ≤ 1000 := by
      have hh := (mul_le_mul_of_nonneg_right hc.time hc.reverse).trans hc.cap
      rw [hf.degree] at hd
      unfold Census.p at hh
      norm_num [p7000] at hd
      linarith only [hd,hh]
    exact (h.small_price hf (e:=AlgHom.id (Generic 1) E) (y:=f (MvPolynomial.X 0)) rfl
      (by exact_mod_cast hn)).trans hc.value
end Iris71.Geo
end
end

/- IrisGeoCensus -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Marked.relation (h : Marked J G w Γ) (hf : Fibre J f) :
    RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card := by
  intro P hP hz hj hj' ha hr
  have hg : Iris71.Rect.Grid P (horizontal P) P.natDegree := ⟨le_rfl,le_rfl⟩
  obtain ⟨t,Q,δ,ht,hQ,hb,hh⟩ := h.delta hf hP.ne_zero hg hz hr
  refine ⟨δ,Nat.cast_nonneg _,hh,?_⟩
  have hn := specialize_ne_zero p7000 hg hP hj ht hQ
  have hm := hf.member P hg hz hQ
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  have he : 1 ≤ p7000 * horizontal P + δ :=
    le_trans (Nat.mul_pos (by decide) ha) (Nat.le_add_right _ _)
  have hv := p.value_price hl hh hΓ hn (specialize_grid _ hb) he hj (hj'.trans (by decide))
    (fun z hz => (sampleLaw w z Q G).symm.trans (h.samples z hz _ hm))
  rw [Nat.cast_add,Nat.cast_mul,show (p7000:ℚ) = Census.p by norm_num [p7000,Census.p]] at hv
  exact hv
theorem Marked.census (h : Marked J G w Γ) {u : ℚ}
    (hc : Census.Caps u (lineN J) (lineR J) (lineH J)) :
    (Γ.card : ℚ) ≤ Census.bill u (lineN J) (lineR J) (lineH J) := by
  apply via_line h.prime h.size h.seed
  intro E _ _ _ _ _ f hf
  exact h.bound hf hc (h.relation hf)
end Iris71.Geo
end
end

/- AtlasPanel71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
theorem step_size (hn : middle ≤ τ) : 65/10000 ≤ τ-start := by
  unfold middle start at *
  norm_num [Dual.val,Dual.unit,Certificate.rat] at hn ⊢
  linarith
theorem Schedule.upper (sd : Schedule p c E) (hm : τ ≤ stopAt) : τ-start ≤ childCap (val p.gap) := by
  refine le_min ?_ ((sub_le_sub hm (le_refl start)).trans (by norm_num [start,stopAt,Dual.val,Dual.unit,Certificate.rat]))
  refine (sub_le_sub hm (le_refl start)).trans (le_trans ?_ sd.first)
  norm_num [start,stopAt,Dual.val,Dual.unit,Certificate.rat]
theorem Survey.individual (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hp : Child J k) (hl : Later N C J k start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ) :
    l.payment E Dual.gap (τ-start) J k ≤ (7994/200) := by
  have hh := l.pressure (U₀:=univ (α:=Unit)) (M:=fun _ => J) (d₀:=fun _ => k)
    (t:=fun _ => τ-start) ss.weights ss.scale ss.recipe.gap Dual.gap_pos.le hf
    (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hp) (fun _ _ => hl)
    (fun _ _ => le_trans (by norm_num) (step_size hn)) (fun _ _ => sd.upper hm)
  apply sd.cap (rows:=tab)
  simpa only [sum_const,card_univ,Fintype.card_unit,one_smul] using hh
theorem Survey.sizes (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Surface J) (hl : Later N C J 1 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ) :
    surfaceJ J ≤ 3490000 ∧ surfaceN J < p7000 := by
  have h := ss.individual sd secondPane ss.right (.inr ⟨rfl,hp⟩) hl hm hn
  change (τ-start)*((surfaceJ J+Dual.A*surfaceN J)/(4*Dual.A*Dual.V*E)) ≤ (7994/200) at h
  rw [← mul_div_assoc,div_le_iff₀ (show 0 < 4*Dual.A*Dual.V*E by
    have := Dual.A_pos;have := Dual.V_pos;have := ss.scale.large;positivity)] at h
  have hj : 0 ≤ surfaceJ J := secondPane.surf_nn hp
  have hz : 0 ≤ surfaceN J := mixed_nonneg seeds_proper hp.size.le
  have h' := (mul_le_mul_of_nonneg_right (step_size hn)
    (add_nonneg hj (mul_nonneg Dual.A_pos.le hz))).trans h
  have he := sd.high
  norm_num [Dual.A,Dual.V,Dual.E₁,p7000] at h' he ⊢
  constructor <;> linarith only [hj,hz,h',he]
theorem Survey.panel (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Surface J) (hl : Later N C J 1 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle < τ)
    (hg : On g w₀ J Γ') (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hΓ : Γ' ⊆ Γ) :
    Panel J c g w₀ Γ' := by
  obtain ⟨hj,hz⟩ := ss.sizes sd hp hl hm hn.le
  exact hp.panel (ss.reading sd hp hl hm hn) hj hz hg pk ht hΓ sd.price sd.high hn
end Iris71.Geo
end
end

/- AtlasLine71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
def lastAt : ℚ := 9/20000
def timeL (τ : ℚ) := τ-lastAt
theorem timeL_eq (τ : ℚ) : timeL τ = τ-start+Dual.gap := by
  norm_num [timeL,lastAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.gap]
  ring
theorem timeL_lo (hn : middle ≤ τ) : 171/20000 ≤ timeL τ := by
  rw [timeL_eq,Dual.gap]
  linarith only [step_size hn]
theorem line_capacity (l : Pane) (he : 0 < E)
    (hc : l.payment E Dual.gap (τ-start) P 0 ≤ (7994/200)) :
    timeL τ * l.count P * Dual.gap ≤ (7994/200)*(4*l.β*Dual.V*E)*E := by
  have hh := l.β_pos
  have hv := Dual.V_pos
  change (τ-start+Dual.gap)*Dual.gap*(l.count P/(4*l.β*Dual.V*E^2)) ≤ (7994/200) at hc
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hc
  rw [timeL_eq]
  linarith only [hc]
theorem Survey.line_caps (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Line J) (hl : Later N C J 0 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ) :
    lineN J < p7000 ∧ Census.Caps (timeL τ) (lineN J) (lineR J) (lineH J) := by
  have q : Child J 0 := .inl ⟨rfl,hp⟩
  have h₁ := line_capacity firstPane ss.scale.large (ss.individual sd firstPane ss.left q hl hm hn)
  have h₂ := line_capacity secondPane ss.scale.large (ss.individual sd secondPane ss.right q hl hm hn)
  have hleft : timeL τ*lineN J ≤ 17/2000*Census.p :=
    le_of_mul_le_mul_right (h₁.trans sd.frame.forward) Dual.gap_pos
  have hright : timeL τ*lineR J ≤ 583/10000*Census.p :=
    le_of_mul_le_mul_right (h₂.trans sd.frame.cap) Dual.gap_pos
  have he : 0 < lineN J := lt_of_lt_of_le (by norm_num) (lineN_pos hp.prime hp.size hp.seed)
  have hr : 0 ≤ lineR J := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hp.size.le
  refine ⟨?_,timeL_lo hn,he,hr,lineH_nn hp.size.le,hright⟩
  have hh := (mul_le_mul_of_nonneg_right (timeL_lo hn) he.le).trans hleft
  norm_num [Census.p,p7000] at hh ⊢
  linarith only [hh]
def curveSheet (J : Ideal R) (hd : dim J ≤ 1) (τ N : ℚ) : Dual.Curve :=
  ⟨Dual.main (timeL τ) (lineN J) (lineR J) (lineH J) N, lineN J, le_max_left _ _, lineN_nn hd⟩
def curveLoss (J : Ideal R) (τ : ℚ) :=
  Census.error (timeL τ) (lineN J) (lineR J) (lineH J)
theorem curve_count (J : Ideal R) (hd : dim J ≤ 1) (τ N : ℚ) :
    N ≤ (curveSheet J hd τ N).N*Census.scale + curveLoss J τ := by
  rw [← sub_le_iff_le_add]
  exact (div_le_iff₀ Census.scale_pos).mp (le_max_right (0:ℚ) ((N-curveLoss J τ)/Census.scale))
theorem Survey.curve (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Line J) (hl : Later N C J 0 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ)
    (hg : On g w₀ J Γ') (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hΓ : Γ' ⊆ Γ) :
    (curveSheet J hp.size.le τ Γ'.card).Main τ := by
  obtain ⟨hj,hz⟩ := ss.line_caps sd hp hl hm hn
  have ht' : Marked J g w₀ Γ' := ⟨hp.prime,hp.size,hp.seed,hp.value,hp.other,hj,hg,
    Γ,h,pk,ht.low,ht.high,hΓ⟩
  apply max_le
  · exact div_nonneg (mul_nonneg (mul_nonneg (Census.μ_pos _).le Census.p_pos.le) hz.degree.le)
      Census.scale_pos.le
  apply div_le_div_of_nonneg_right _ Census.scale_pos.le
  exact sub_le_iff_le_add.mpr (ht'.census hz)
end Iris71.Geo
end
end

/- AtlasSpace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
theorem Focus.bottom (h : Focus N π e lim Λ n rows) :
    μ ≤ height N π Λ ⊥ := by
  have hh : rows.Width (Iris71.strip 1 0) (height N π Λ ⊥) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) h.clock.unit.le,?_⟩
    intro i hi hr
    rw [Iris71.strip,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,hq⟩ := h.layer _ hi hr
    rw [←he]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Stage.high hq.stage ht)) h.clock.unit.le
  simpa using rows.integrate (N:=1) (by decide) (x:=fun _ => height N π Λ ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem Focus.full (h : Focus N π e lim Λ n rows) (hm : 0 < μ) :
    (0:ℚ) < spaceMass n lim ∧ Fintype.card τ = n ∧
    deg ⊥ (paddedBox e F lim) = (spaceMass n lim:ℚ) := by
  have hr := (mul_pos hm rows.pos).trans_le rows.total
  have he : ∃ i ∈ range rows.n, 0 < rows.R i := by
    by_contra! hn
    exact hr.not_ge (sum_nonpos hn)
  obtain ⟨i,hi,hp⟩ := he
  obtain ⟨t,d,ht,he,hq⟩ := h.layer _ (mem_range.mp hi) hp
  have hs : d 0 = spaceMass n lim := hq.volume
  rw [← hs]
  exact ⟨Nat.cast_pos.mpr (hq.stage.positive 0 (Nat.zero_le _)),hq.size,hq.stage.dim_deg.2⟩
theorem Focus.total (h : Focus N π e lim Λ n rows) (hm : 0 < μ)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass n lim) n (L i) (z i) (q i) (k i) (low i))
    (hd : ∀ i ∈ U, ∀ j < n, k i ≤ j → z i ≤ low i (j+1))
    (hy : ∀ i ∈ U, low i n ≤ μ)
    (ha : ∀ i ∈ U, z i ≤ a) :
    ∑ i ∈ U, rise a (z i) (low i) (q i) (k i) n ≤ 1 := by
  obtain ⟨hW,hcard,hdeg⟩ := h.full hm
  have ht := h.clock.inside (g:=1) hW (padded_good ..) (show (⊥ : Ideal B).IsPrime from inferInstance)
    (by rw [dim_zero_ideal,hcard]) (le_refl n) hcard hn hh
    (by
      intro i hi
      obtain ⟨m,⟨Q⟩,hb⟩ := (hh i hi).probe
      exact ⟨m,Q,hb,Q.initial.ge⟩)
    hd (fun i hi => (hy i hi).trans h.bottom) ha
  rw [tsub_self,pow_zero,div_one,mul_one,hdeg] at ht
  exact le_of_mul_le_mul_right (ht.trans_eq (one_mul _).symm) hW
end Atlas71.Multi
end
end

/- AtlasCeiling71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
def minCut : ℚ := start + val 5947341
def minTime : ℚ := val 12480600
theorem minCut_le : minCut ≤ minTime := by
  norm_num [minCut,minTime,start,Dual.val,Dual.unit,Certificate.rat]
theorem stop_lt : stopAt < minCut := by
  norm_num [minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat]
theorem minTime_pos : 0 < minTime := Dual.val_pos (by decide)
theorem middle_lt : middle < stopAt := by
  norm_num [middle,stopAt,Dual.val,Dual.unit,Certificate.rat]
theorem start_lt : start < middle := by
  norm_num [middle,start,Dual.val,Dual.unit,Certificate.rat]
theorem Early.minCut (ht : Early N C P start (val p.gap) τ) (sd : Schedule p c E) :
    Early N C P start (val 5947341) τ :=
  ⟨ht.1,fun J hj hl hd => (add_le_add_right sd.first _).trans (ht.2 J hj hl hd)⟩
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem Survey.parents (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (ax i))
    (ht : ∀ i ∈ U₀, Early N C (M i) start (val p.gap) τ) (hm : τ ≤ stopAt) :
    (∑ i ∈ U₀, l.actual E (ax i) (M i))*((minTime-τ)*(minCut-τ)) ≤ E*Dual.V := by
  have hs : τ ≤ minCut := hm.trans stop_lt.le
  have ha := hs.trans minCut_le
  have he := hf.total (L:=fun i => l.image (M i)) (z:=fun _ => τ) (k:=fun _ => 2)
    (q:=fun i => l.actual E (ax i) (M i)/(E*Dual.V)) (a:=minTime)
    (low:=fun _ => parentFloor minTime start (val 5947341))
    (minTime_pos.trans_le sd.minimum)
    (U:=U₀)
    (by
      intro i hi j hj h
      have h₁ := hp i hi
      have h₂ := hp j hj
      have h₃ := l.compare h₁.prime (l.ind h₁.prime h₁.seeds) h₂.prime (l.ind h₂.prime h₂.seeds) h
      exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw [h₁.size,h₂.size])))
    (fun i hi => l.site_parent ss.weights ss.scale (hp i hi) ((ht i hi).minCut sd) _)
    (fun _ _ j hj hk => by interval_cases j;exact hs;exact ha)
    (fun _ _ => sd.minimum) (fun _ _ => ha)
  simp only [parent_rise,show min minTime (start+val 5947341) = minCut from min_eq_right minCut_le,
    ← sum_mul,← sum_div,div_mul_eq_mul_div] at he
  exact (div_le_one (mul_pos ss.scale.large Dual.V_pos)).mp he
theorem Survey.ceiling (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hp : Parent P axis) (ht : Early N C P start (val p.gap) τ) (hm : τ ≤ stopAt) :
    l.actual E axis P ≤ 6150 := by
  have hh := ss.parents sd l hf (U₀:=univ (α:=Unit)) (M:=fun _ => P) (ax:=fun _ => axis)
    (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hp)
    (fun _ _ => ⟨ht.1.trans hm,ht.2⟩) (le_refl stopAt)
  have he := sd.high
  norm_num [minTime,minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.V,Dual.E₁] at hh he
  linarith only [hh,he]
end Iris71.Geo
end
end

/- AtlasBoardSource71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
theorem invoice_equal {Q Q' : Motion} (h : Lens.Invoices Q U₀ M count)
    (hL : Q'.L = Q.L) (hA : Q'.A = Q.A) : Lens.Invoices Q' U₀ M count := by
  intro F hf hx hb
  rw [hL,hA]
  exact h _ hf hx hb
theorem Stated.priceG {f : ℚ} (h : Stated N C E s P axis ρ)
    (hf : 2*f ≤ smallFront) (he : ρ.family ≠ .base) : f*ρ.G ≤ ρ.N := by
  have hv := mul_le_mul_of_nonneg_right hf h.basic.degree
  have ha := mul_le_mul_of_nonneg_left h.front (show 0 ≤ smallFront from Dual.val_nn _)
  linarith only [hv,ha,(h.required he).1]
theorem Stated.priceH {f : ℚ} (h : Stated N C E s P axis ρ)
    (hf : f ≤ smallBack) (he : ρ.family ≠ .base) : f*ρ.H ≤ ρ.N :=
  (mul_le_mul_of_nonneg_right (hf.trans (by norm_num [smallBack,smallFront,Dual.val,
    Dual.unit,Certificate.rat])) h.basic.height).trans (h.required he).1
theorem Stated.priceJ {f : ℚ} (h : Stated N C E s P axis ρ)
    (hf : f ≤ smallBack) (he : ρ.family ≠ .base) : f*ρ.J ≤ ρ.N :=
  (mul_le_mul_of_nonneg_right hf h.basic.reverse).trans (h.required he).2
theorem Board.moment {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
    (h : Board N C E (val p.gap) U₀ M ax u) (ss : Survey N G C E p tab) (l₀ : Lens τ ι ν)
    {Q : Motion} (hc : l₀.Compatible Q E)
    (hF : Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) tab)
    (hz : Lens.Invoices Q U₀ M (fun i => (u i).N))
    (filter : Family → Bool) (f : Entry → ℚ) (hb : filter .base = false)
    (hn : ∀ i ∈ U₀, 0 ≤ f (u i))
    (ha : ∀ i ∈ U₀, M i ≠ ⊥ → f (u i) = l₀.bill E (ax i) (M i))
    (hp : ∀ i ∈ U₀, (u i).family ≠ .base → Q.f * f (u i) ≤ (u i).N)
    (hg : ∀ i ∈ U₀, filter (u i).family → l₀.Screen Q (M i)) :
    Q.Source ℕ tab U₀ (fun i => if filter (u i).family then f (u i) else 0)
      (fun i => (u i).t) (fun i => (u i).N) := by
  have hne (i : κ) (hi : i ∈ U₀) (he : filter (u i).family) : M i ≠ ⊥ := by
    intro h₀
    rw [((h.has i hi).zero h₀).1,hb] at he
    contradiction
  apply l₀.source (M:=M) (ax:=ax) ss.weights ss.scale hc hF ss.box _ _ _ _ _ hz
  · intro i hi; split;exact hn i hi;exact le_rfl
  · exact fun i hi => (Dual.val_nn _).trans (h.has i hi).basic.time
  · intro i hi
    split
    next he => exact hp i hi (by intro he';rw [he',hb] at he;contradiction)
    rw [mul_zero]
    exact (h.has i hi).basic.samples
  · intro i hi hn' j hj hm
    split at hn' <;> [skip;contradiction]
    split at hm <;> [skip;contradiction]
    exact h.inj (mem_filter.mpr ⟨hi,hne i hi (by assumption)⟩)
      (mem_filter.mpr ⟨hj,hne j hj (by assumption)⟩)
  intro i hi hn'
  split at hn' <;> [skip;contradiction]
  have he : filter (u i).family := by assumption
  have hm := hne i hi he
  rw [ite_eq_left he]
  exact ⟨(h.has i hi).parent hm,ha i hi hm,hg i hi he,((h.has i hi).early hm).1⟩
end Iris71.Geo
end
end

/- AtlasBoard71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
theorem Board.sources (h : Board N C E (val p.gap) U₀ M ax u)
    (ss : Survey N G C E p tab)
    (hs : Lens.Invoices p.G U₀ M (fun i => (u i).N))
    (hL : ∀ i ∈ U₀, Dual.Local c D₁ (u i))
    (htot : (∑ i ∈ U₀, (u i).Q) ≤ x)
    (hr : Pressure tab (val 250000) (val p.gap) (val 205000) x) :
    Dual.Sources ℕ p c D₁ U₀ u tab x := by
  have r := ss.recipe
  have hH := invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
  have hg := invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
  have hh := invoice_equal (Q':=p.h) hs (r.L.2.2.2.trans r.L.1.symm) r.A.2.2
  refine ⟨fun i hi => (h.has i hi).basic,hL,htot,hr,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.moment ss baseLens r.G ss.base hs Family.strongG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg) (fun i hi => (h.has i hi).kind.sG r)
  · exact h.moment ss firstPane.lens (r.H firstPane) ss.left hH Family.strongH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh) (fun i hi => (h.has i hi).kind.sH r)
  · exact h.moment ss secondPane.lens (r.H secondPane) ss.right hH Family.strongJ Entry.J rfl
      (fun i hi => (h.has i hi).basic.reverse) (fun i hi => (h.has i hi).reverse)
      (fun i hi => (h.has i hi).priceJ r.fh) (fun i hi => (h.has i hi).kind.sJ r)
  · exact h.moment ss baseLens r.g ss.base hg Family.useG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg') (fun i hi => (h.has i hi).kind.g r)
  · exact h.moment ss firstPane.lens r.h ss.left hh Family.useH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh') (fun i hi => (h.has i hi).kind.h r)
  · exact h.coarse ss firstPane ss.left (fun i hi => (h.has i hi).basic.height)
      (fun i hi => (h.has i hi).height) (fun i hi he => ((h.has i hi).zero he).2.2.1)
  exact h.coarse ss secondPane ss.right (fun i hi => (h.has i hi).basic.reverse)
    (fun i hi => (h.has i hi).reverse) (fun i hi he => ((h.has i hi).zero he).2.2.2)
end Iris71.Geo
end
end

/- AtlasDesk71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Certificate (Bin Table PayTable Prefix)
variable {b₀ : Bin}
def Designed (p : Parameters) := ∃ b₀ : Bin,
  Bin.Valid.{0,0,0,0,0,0,0,0,0} b₀ p ∧ b₀.table.H (b₀.table.size-1) ≤ 525*100000000 ∧ b₀.table.B (b₀.table.size-1) ≤ 1496*100000000 ∧ ∀ L : Layers (val p.mass), PayTable L 1024 100000000 b₀.X
theorem designed880 : Designed params880 := ⟨bin880 0,validBin880_0,by decide +kernel,by decide +kernel,fun _ => X880_0pay⟩
theorem designedBase : Designed paramsBase := ⟨binBase 0,validBinBase_0,by decide +kernel,by decide +kernel,fun _ => XBase_0pay⟩
theorem designed1080 : Designed params1080 := ⟨bin1080 0,validBin1080_0,by decide +kernel,by decide +kernel,fun _ => X1080_0pay⟩
theorem end_sum {T : Certificate.Table} {f : ℕ → ℕ} (hT : T.Valid)
    (hw : Prefix U₀ w t 100000000 T.size T.right f)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) (hf : ∀ i < T.size, f i ≤ n*100000000) :
    (∑ i ∈ U₀, w i) ≤ (n:ℚ) := by
  have hn := Nat.sub_lt hT.pos (show 0 < 1 by decide)
  have hh := hw _ hn
  change (∑ j ∈ U₀ with t j ≤ val (T.right (T.size-1)), w j) ≤ val (f (T.size-1)) at hh
  rw [filter_true_of_mem (fun i hi => (ht i hi).trans (Dual.val_le.mpr hT.last))] at hh
  exact hh.trans ((Dual.val_le.mpr (hf _ hn)).trans_eq (Dual.val_whole n))
theorem Designed.coarse (h : Designed p) (hm : Mass U₀ w t start stopAt)
    (hh : CoarseSource tab start (val p.gap) (p.G.E*p.G.V) U₀ w t) :
    (∑ i ∈ U₀, w i) ≤ 1496 := by
  obtain ⟨b,hv,_,hb,hx⟩ := h
  have q := hv.coarse (hx tab) hh hm
  have hn := Nat.sub_lt hv.grid.pos (show 0 < 1 by decide)
  have hs := q.pref _ hn
  change (∑ j ∈ U₀ with t j ≤ val (b.table.right (b.table.size-1)), w j) ≤
    val (b.table.B (b.table.size-1)) at hs
  rw [filter_true_of_mem (fun i hi => (hm.hi i hi).trans (Dual.val_le.mpr hv.grid.last))] at hs
  exact_mod_cast hs.trans ((Dual.val_le.mpr hb).trans_eq (Dual.val_whole 1496))
theorem Designed.strongG (h : Designed p) (hh : p.G.Source ℕ tab U₀ w t count)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, w i) ≤ 413 := by
  obtain ⟨b,hv,_,_,hx⟩ := h
  have q := hv.strongG (hx tab) hh
  exact_mod_cast end_sum (n:=413) hv.grid q ht (fun i hi => (hv.grid.row i hi).2.2.2.2.1)
theorem Designed.strongH (h : Designed p) (hh : p.H.Source ℕ tab U₀ w t count)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, w i) ≤ 525 := by
  obtain ⟨b,hv,hc,_,hx⟩ := h
  have q := hv.strongH (hx tab) hh
  have hn := Nat.sub_lt hv.grid.pos (show 0 < 1 by decide)
  have hm := q _ hn
  change (∑ j ∈ U₀ with t j ≤ val (b.table.right (b.table.size-1)), w j) ≤
    val (b.table.H (b.table.size-1)) at hm
  rw [filter_true_of_mem (fun i hi => (ht i hi).trans (Dual.val_le.mpr hv.grid.last))] at hm
  exact_mod_cast hm.trans ((Dual.val_le.mpr hc).trans_eq (Dual.val_whole 525))
theorem Designed.weakG (h : Designed p) (hh : p.g.Source ℕ tab U₀ w t count)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) (hl : ∀ i ∈ U₀, start ≤ t i) :
    (∑ i ∈ U₀, w i) ≤ 831 := by
  obtain ⟨b,hv,_,_,hx⟩ := h
  have q := hv.weakG (hx tab) hh ⟨hh.nonneg,hl,ht⟩
  exact_mod_cast end_sum (n:=831) hv.grid q.pref ht (fun i hi => (hv.grid.row i hi).2.2.2.2.2.2.1)
theorem Survey.aggregate (ss : Survey N G C E p tab) (hd : Designed p)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (ax i))
    (ht : ∀ i ∈ U₀, Early N C (M i) start (val p.gap) (t i))
    (hz : ∀ i ∈ U₀, start ≤ t i) (hm : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, l.actual E (ax i) (M i)) ≤ 1496 := by
  apply hd.coarse (tab:=tab) ⟨fun i hi => l.actual_nn ss.scale.large (hp i hi),hz,hm⟩
  rw [ss.recipe.G.heavy,ss.recipe.G.volume]
  exact l.coarse ss.weights ss.scale (Dual.val_nn _) ss.recipe.gap hf hn hp ht hz
theorem Survey.peak (ss : Survey N G C E p tab) (hd : Designed p)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hp : Parent P axis) (ht : Early N C P start (val p.gap) τ) (hz : start ≤ τ)
    (hm : τ ≤ stopAt) : l.actual E axis P ≤ 1500 := by
  apply le_trans (b:=(1496:ℚ)) _ (by norm_num)
  simpa using ss.aggregate hd l hf (U₀:=univ (α:=Unit)) (M:=fun _ => P) (ax:=fun _ => axis)
    (t:=fun _ => τ) (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hp)
    (fun _ _ => ht) (fun _ _ => hz) (fun _ _ => hm)
end Iris71.Geo
end
end
end Twice
