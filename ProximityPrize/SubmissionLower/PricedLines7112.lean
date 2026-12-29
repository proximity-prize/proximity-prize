import ProximityPrize.SubmissionLower.LinesPhysical7112
import ProximityPrize.SubmissionLower.RevisedLineFees
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Census (Rectangle)
open MvPolynomial (aeval)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
structure Marked72 (J : Ideal R) (G : Decoders) (w : K) (Γ : Finset K) : Prop where
  prime : J.IsPrime
  size : dim J = 1
  seed : Nonconstant J 3
  value : Nonconstant J 0
  reverse : Nonconstant J 4
  small : lineN J < p7000
  samples : On G w J Γ
  input : ∃ t h, Packet72 G w t h ∧ 1008 ≤ h ∧ h ≤ 5464 ∧ Γ ⊆ t
theorem Marked72.nonnegative (h : Marked72 J G w Γ) :
    0 ≤ lineH J ∧ 0 ≤ lineR J := by
  constructor
  · exact div_nonneg (mixed_nonneg (l:=[«Y»])
      (by simpa [ProperList] using (show Good «Y» from box_good ..)) h.size.le) (by norm_num)
  · exact mixed_nonneg (l:=[T]) (by simpa [ProperList] using (show Good T from box_good ..)) h.size.le
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Marked72.scalar_price (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hs : (minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree ≤ 1001) :
    (Γ.card : ℚ) ≤ 8900*lineH J := by
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  exact hf.scalar_price72 h.size.le h.value h.samples p hl hh hΓ h.small hs
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
theorem Marked72.small_price (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hy : e y = f (MvPolynomial.X 0)) (hs : finrank (Generic 1) F ≤ 1000) :
    (Γ.card : ℚ) ≤ 8900*lineH J := by
  apply h.scalar_price hf
  rw [← hy,minpoly.algHom_eq _ e.injective]
  exact (minpoly.natDegree_le y).trans (hs.trans (by decide))
theorem Marked72.rect_price (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hs : Rect.support (Generic 1) x y (Rect.breadth 11 (finrank (Generic 1) F) 1000) 1000 = ⊤) :
    let b := Rect.breadth 11 (finrank (Generic 1) F) 1000
    (Γ.card : ℚ) ≤ 8900/1000 * (b*lineR J+1000*lineH J) := by
  intro b
  obtain ⟨h₀,h₁⟩ := h.nonnegative
  have hb : 0 ≤ (b:ℚ)*lineR J := mul_nonneg (Nat.cast_nonneg _) h₁
  by_cases he : b = 0
  · have hn := Certificate.Corridor.Auction.Lines.test.cap (J:=1000) (by decide) (finrank (Generic 1) F)
    change _ ≤ ((b:ℚ)+2)*_ at hn
    rw [he] at hn
    have hh : (finrank (Generic 1) F : ℚ) ≤ 1000 := by norm_num at hn;linarith only [hn]
    linarith only [h.small_price hf hy (by exact_mod_cast hh),hb]
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  have hh' := rectangle_span e hs
  rw [hx,hy] at hh'
  have hh'' := hf.rectangle_price72 h.size.le h.value h.reverse h.samples p hl hh hΓ h.small
    (Nat.pos_of_ne_zero he) hh'
  linarith only [hh'',value_le h.size.le,hb,h₀]
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Marked72.delta (h : Marked72 J G w Γ) (hf : Fibre J f)
    {P : Polynomial (Polynomial (Generic 1))} {a j : ℕ} (hP : P ≠ 0)
    (hg : Iris71.Rect.Grid P a j) (hz : Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P = 0)
    (hr : finrank (Generic 1) (evalGrid (Generic 1) (conjugate f w) (f (MvPolynomial.X 0)) a j).range =
      a*j+a+j) :
    ∃ (t : Generic 1) (Q : ↥(shape a j) → Polynomial Ω) (δ : ℕ), t ≠ 0 ∧
      (∀ i, Polynomial.aeval (parameter (label w)) (Q i) = t*sample a j 0 0 P i) ∧
      (∀ i, (Q i).natDegree ≤ δ) ∧
      (δ:ℚ)*finrank (Generic 1) E ≤ ((a:ℚ)*j+a+j)*((a:ℚ)*lineR J+j*lineH J) := by
  let : CharP (Generic 1) p7000 := generic_char 1
  have hn := h.small
  rw [hf.degree] at hn
  let : Algebra.IsSeparable (Generic 1) E := finite_separable (p:=p7000) (by exact_mod_cast hn)
  have hfrac : Descent.Fractions Ω (Generic 1) (parameter (label w)) := by
    exact fractions (E:=Generic 1) (label w)
  obtain ⟨m,hm,hm'⟩ := hf.rect_growth h.size.le a j
  obtain ⟨t,Q,δ,ht,hQ,hb,hh⟩ := hm.equation (trans (label w)) hfrac hP hg hz hr
    (rectangular_mem f w a j)
  refine ⟨t,Q,δ,ht,hQ,hb,?_⟩
  exact le_trans (by exact_mod_cast hh)
    (mul_le_mul_of_nonneg_left hm' (show 0 ≤ (a:ℚ)*j+a+j by positivity))
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Polynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
variable {a u : ℚ}
theorem Marked72.receipt (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hg : Algebra.adjoin (Generic 1) ({x,y} : Set F) = ⊤)
    (hd : lineR J < (p7000:ℚ)*lineN J)
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    Certificate.Corridor.Auction.Lines.Receipt (Generic 1) x y (lineR J) (lineH J) Γ.card := by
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
    change (Γ.card:ℚ) ≤ Census.p*horizontal P+lineR J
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
theorem Marked72.bound (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hc : Certificate.Corridor.Auction.Lines.Caps a u (lineN J) (lineR J) (lineH J))
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    (Γ.card : ℚ) ≤ Certificate.Corridor.Auction.Lines.bill a u (lineN J) (lineR J) (lineH J) := by
  rcases lt_or_ge (lineR J) ((p7000:ℚ)*lineN J) with hd|hd
  · apply Pair.via (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
    intro F _ _ _ e x y hx hy hg
    have hm : (finrank (Generic 1) F : ℚ) ≤ lineN J := by
      rw [hf.degree]
      exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
        (f:=e.toLinearMap) e.injective)
    obtain ⟨hsmall,hbill⟩ := hc.lift (Nat.cast_pos.mpr finrank_pos) hm
    exact ((h.receipt hf hx hy hg hd hr).bound hsmall).trans hbill
  · have hn : (finrank (Generic 1) E : ℚ) ≤ 1000 := by
      rw [← hf.degree]
      exact hc.small hd
    exact (h.small_price hf (e:=AlgHom.id (Generic 1) E) (y:=f (MvPolynomial.X 0)) rfl
      (by exact_mod_cast hn)).trans hc.value
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Marked72.relation (h : Marked72 J G w Γ) (hf : Fibre J f) :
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
theorem Marked72.census (h : Marked72 J G w Γ) {a u : ℚ}
    (hc : Certificate.Corridor.Auction.Lines.Caps a u (lineN J) (lineR J) (lineH J)) :
    (Γ.card : ℚ) ≤ Certificate.Corridor.Auction.Lines.bill a u (lineN J) (lineR J) (lineH J) := by
  apply via_line h.prime h.size h.seed
  intro E _ _ _ _ _ f hf
  exact h.bound hf hc (h.relation hf)
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Atlas71.Multi Koala73.Geometry Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {E : ℚ}
variable {M G C f : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ r : ℚ}
theorem Children.bothList {ls : List Bin} (c : Children N C i j)
    (s : Selection N G C E L f ls i j) :
    max (c.due firstProjection E) (c.due secondProjection E) < rat 200 i.hi := by
  apply max_lt
  · exact s.located.payment (Or.inl rfl) s.survey.left s.survey.weights s.survey.scale
      c.separate c.valid c.later c.nonneg c.stop
  exact s.located.payment (Or.inr rfl) s.survey.right s.survey.weights s.survey.scale
    c.separate c.valid c.later c.nonneg c.stop

namespace Lines
def due (P : Projection) (E τ : ℚ) (J : Ideal R) :=
  P.payment E (value 170000) τ J 0
def charge (J : Ideal R) (τ : ℚ) := tax (τ+gap) (lineN J) (lineR J) (lineH J)
def adjusted (J : Ideal R) (τ : ℚ) (Γ : Finset K) :=
  max 0 (((Γ.card:ℚ)-charge J τ)/scale)
theorem value_eq : value 170000 = gap := by norm_num [value,rat,gap]
theorem regular (hr : Ready p.sheet.law E) (hp : Packet72 g w t h)
    (lo : 1008 ≤ h) (hi : h ≤ 5464) (hg : Γ ⊆ t)
    (hl : Line J) (hon : On g w J Γ) (ht : value 900000 ≤ τ+value 215000)
    (hf : due firstProjection E τ J ≤ rat 200 p.sheet.law.hi)
    (hb : due secondProjection E τ J ≤ rat 200 p.sheet.law.hi)
    (hr₀ : 0 < r) (hr₁ : r ≤ τ) :
    p.sheet.law.limit r * adjusted J τ Γ ≤ due firstProjection E τ J := by
  have hu : 171/20000 ≤ τ+gap := by
    norm_num [value,rat] at ht
    unfold gap
    linarith only [ht]
  have hn : 0 < lineN J := lt_of_lt_of_le (by norm_num) (lineN_pos hl.prime hl.size hl.seed)
  have hn' : 0 ≤ lineR J := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hl.size.le
  unfold due at hf hb ⊢
  rw [value_eq] at hf hb ⊢
  change (τ+gap)*gap*(lineN J/(4*B*V*E^2)) ≤ _ at hf
  change (τ+gap)*gap*(lineR J/(4*A*V*E^2)) ≤ _ at hb
  change _ ≤ (τ+gap)*gap*(lineN J/(4*B*V*E^2))
  obtain ⟨hs,hc⟩ := hr.financed hu hn hn' (lineH_nn hl.size.le) hf hb
  have small : lineN J < p7000 := by norm_num [p7000,field] at hs ⊢; exact hs
  have hmarked : Marked72 J g w Γ := ⟨hl.prime,hl.size,hl.seed,hl.value,hl.other,
    small,hon,t,h,hp,lo,hi,hg⟩
  have hbill := hmarked.census hc
  unfold adjusted charge
  rcases le_total (((Γ.card:ℚ)-tax (τ+gap) (lineN J) (lineR J) (lineH J))/scale) 0 with hz|hz
  · rw [max_eq_left hz,mul_zero]
    have hh : 0 < τ+gap := hc.live
    have he := hr.1
    have hg' : 0 < gap := by norm_num [gap]
    have hd : 0 < 4*B*V*E^2 := by unfold B V; positivity
    positivity
  rw [max_eq_right hz]
  exact hr.adjust hr₀ (add_le_add_left hr₁ _) hn.le hbill

def LinePaid (g : Decoders) (w : K) (t : Finset K) (N : Net Ω (Fin 5)) (C : ℕ)
    (i j : Bin) (E : ℚ) (p : QuotePanel) : Prop :=
  ∀ (c : Children N C i j) (J : Ideal R), J ∈ c.nodes → c.dim J = 0 →
    ∀ Γ ⊆ t, On g w J Γ → value 900000 ≤ c.hours J + value 215000 →
    ∀ r, 0 < r → r ≤ c.hours J →
    p.sheet.law.limit r * adjusted J (c.hours J) Γ ≤ due firstProjection E (c.hours J) J

theorem pricedList {ls : List Bin} (hp : Packet72 g w t h) (lo : 1008 ≤ h) (hi : h ≤ 5464)
    (s : Selection N G C E L f ls i j) (hh : p.sheet.law.hi = i.hi) (hr : Ready p.sheet.law E) :
    LinePaid g w t N C i j E p := by
  intro c J hj hd Γ hg hon ht r hr₀ hr₁
  have hc := c.valid J hj
  rw [hd] at hc
  have hl : Line J := (hc.resolve_right (by simp)).2
  have bound (P : Projection) (hq : c.due P E < rat 200 i.hi) :
      due P E (c.hours J) J ≤ rat 200 p.sheet.law.hi := by
    rw [hh]
    unfold due
    apply le_trans _ hq.le
    unfold Children.due
    have hnn (a) (ha : a ∈ c.nodes) :=
      P.pay_nn hr.1 (show 0 ≤ value 170000 by norm_num [value,rat]) (c.nonneg a ha) (c.valid a ha)
    have hy := single_le_sum hnn hj
    rw [hd] at hy
    exact hy
  obtain ⟨hf,hb⟩ := max_lt_iff.mp (c.bothList s)
  exact regular hr hp lo hi hg hl hon ht (bound _ hf) (bound _ hb) hr₀ hr₁

theorem priced (hp : Packet72 g w t h) (lo : 1008 ≤ h) (hi : h ≤ 5464)
    (s : Selection N G C E L f (Settlement.lane laneNo) i j) (fit : Fitted p i base E) :
    LinePaid g w t N C i j E p := by
  obtain ⟨hh,_,_,_,_,_,hr,_⟩ := fit
  exact pricedList hp lo hi s hh hr
end Lines
end Iris71.Certificate.Corridor.Auction
end
