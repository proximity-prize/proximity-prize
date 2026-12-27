import ProximityPrize.SubmissionLower.TwiceLift964
import ProximityPrize.SubmissionLower.TwiceSky106
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
/- IrisRadialEnvelope -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit


def Site (g : Decoders) (w : K) (t : Finset K) (h : ℕ) : Prop :=
  Packet g w t (h+19) ∧ Atlas71.Lift.HasLift g w t (h+19) (47313+h) (3*h)
def liftSpace (g : Decoders) (w : K) (t : Finset K) (h A B i : ℕ) : System :=
  Atlas71.Lift.liftLayers g w t (h+19) A B i (47313+h) (3*h)
def rayRadius (h d m : ℕ) : ℚ := (9939+h)*d / ((129/1000)*p7000*m:ℚ)
def WideValue : Prop :=
  ∀ {g : Decoders} {w : K} {t Γ : Finset K} {h d e m : ℕ}
    {f : MvPolynomial (Fin 2) Ω},
  Site g w t h → 961 ≤ h → h ≤ 5414 → Γ ⊆ t →
  0 < m → rayRadius h d m < 1 → f ≠ 0 → degreeOf 0 f ≤ e → degreeOf 1 f ≤ d →
  (∀ z ∈ Γ, f ∈ thick ![point g w z 3,point g w z 0] m) →
  (Γ.card:ℚ)*m^2 ≤ cost (rayRadius h d m)*d*e + (e+(d:ℚ))*m
def weight134 (h : ℕ) : ℚ := (9939+h)/((134/1000)*p7000:ℚ)
def TightValue : Prop :=
  ∀ {g : Decoders} {w : K} {t Γ : Finset K} {h d e m : ℕ}
    {f : MvPolynomial (Fin 2) Ω},
  Site g w t h → 961 ≤ h → h ≤ 5414 → Γ ⊆ t →
  0 < m → weight134 h*d ≤ (1/2:ℚ)*m → f ≠ 0 → degreeOf 0 f ≤ e → degreeOf 1 f ≤ d →
  (∀ z ∈ Γ, f ∈ thick ![point g w z 3,point g w z 0] m) →
  (Γ.card:ℚ)*m^2 ≤ cost (max knee134 (weight134 h*d/m))*d*e + (e+(d:ℚ))*m
structure Tangent where
  μ : ℚ
  α : ℚ
  β : ℚ
  L : ℚ
  c : ℚ
  t : ℚ
  e : ℚ
structure Fits (r : Tangent) (q : Tray) (h : ℕ) : Prop where
  a : 0 < q.a
  b : 0 < q.b
  A : 0 < q.A
  B : 0 < q.B
  first : q.a*(q.y*q.A+28892+(2*q.y-1)*14446) < p7000
  second : q.b*q.B < p7000
  Lpos : 0 < r.L
  Lbound : (9939+h:ℚ) ≤ r.L*((129/1000)*p7000) ∨
    ((9939+h:ℚ) ≤ r.L*((134/1000)*p7000) ∧ r.L ≤ r.α ∧
      10000001 ≤ 4000000*(r.μ*r.β-1)*(r.α+r.L))
  ebound : (47313+h:ℚ) ≤ r.e*(3*h)
  α : 0 ≤ r.α
  β : 0 < r.β
  c : 0 ≤ r.c
  t : 0 ≤ r.t
  leading : 1 ≤ r.μ*r.β
  square : r.c-2*(r.μ*r.β-1)*r.t ≤ (r.μ*r.L-1/(p7000:ℚ))*r.β+r.α-8001/1000
  linear : (r.μ*r.β-1)*r.t^2-2*r.c*r.t ≤ 8001/1000*r.α-4*r.L
  base : r.c*r.t^2 ≤ 4*r.L*r.α
  disc : 89 ≤ 40*(r.μ*r.β-1)*(r.α+r.L)
  pole : r.β/p7000 ≤ r.α+r.L
def envelope (r : Tangent) (q : Tray) (i j τ : ℕ) : ℚ :=
  let x : ℚ := q.x
  let y : ℚ := q.y
  let k := (τ:ℚ)-j
  let d := y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*k
  let v := y*q.B+28892+1-2*y*i-2*j+(2*y-1)*k
  i+(j:ℚ)+r.e*((r.L+r.α)*d+r.β*v)
def OrderPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h n i A B d : ℕ}
    {P : Ideal R} {F Q : R} {G : Root F} {H : Raw} {r : Tangent},
    Site g s t h → 961 ≤ h → h ≤ 5414 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    Fits r (tray F A B) h →
    (∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z)) →
    r.μ*p7000*planeB F < (Γ.card:ℚ) →
    Q ∈ successive (liftSpace g s t h (planeA F*A) (planeB F*B) n) F i →
    ¬F ∣ Q → (n+1:ℚ) ≤ (3*h:ℚ)*envelope r (tray F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree)
def BadPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h d : ℕ}
    {P : Ideal R} {F : R} {G : Root F} {H : Raw} {L : ℚ},
    Site g s t h → 961 ≤ h → h ≤ 5414 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    TwoLight P → On g s P Γ → (∀ z ∈ Γ, ¬Regular F (jetH H) (botH H) (point g s z)) →
    6*planeY F*planeA F < p7000 → (9939+h:ℚ) ≤ L*((129/1000)*p7000) →
    L*badDegree (planeX F) (planeY F) < 1 →
    let m : ℚ := badDegree (planeX F) (planeY F)
    let k : ℚ := badHeight (planeY F) (planeA F) (planeB F)
    (Γ.card:ℚ) ≤ (cost (L*m)*m+1)*k + m
end Iris71.Geo.Radial.Hill
end
end

/- AtlasRayCubic71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
variable {x y v : ℚ}
theorem Fits.flat_bound (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x)
    (he : (r.μ*x-y/p7000)*x ≤ (89/10*y+x)*v) :
    x ≤ (r.L+r.α)*y+r.β*v := by
  have ha := add_pos_of_pos_of_nonneg p.Lpos p.α
  have hd : 89/10 ≤ 4*(r.μ*r.β-1)*(r.L+r.α) := by
    linarith only [p.disc]
  have hb : 89/10*x*y ≤ (r.μ*r.β-1)*x^2 + 89/10*(r.L+r.α)*y^2 := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
  have hq := mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
  have he' := mul_le_mul_of_nonneg_right he p.β.le
  apply le_of_mul_le_mul_left _ (show 0 < 89/10*y+x by positivity)
  simp only [div_eq_mul_inv] at hq he' hb ⊢
  linarith only [hb,hq,he']
theorem Fits.flat_balanced (p : Fits r q h)
    (hp : 10000001 ≤ 4000000*(r.μ*r.β-1)*(r.α+r.L)) (hy : 0 ≤ y) (hx : 0 < x)
    (he : (r.μ*x-y/p7000)*x ≤ (10000001/1000000*y+x)*v) :
    x ≤ (r.L+r.α)*y+r.β*v := by
  have ha := add_pos_of_pos_of_nonneg p.Lpos p.α
  have hd : 10000001/1000000 ≤ 4*(r.μ*r.β-1)*(r.L+r.α) := by
    linarith only [hp]
  have hb : 10000001/1000000*x*y ≤ (r.μ*r.β-1)*x^2 + 10000001/1000000*(r.L+r.α)*y^2 := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
  have hq := mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
  have he' := mul_le_mul_of_nonneg_right he p.β.le
  apply le_of_mul_le_mul_left _ (show 0 < 10000001/1000000*y+x by positivity)
  simp only [div_eq_mul_inv] at hq he' hb ⊢
  linarith only [hb,hq,he']
theorem Fits.cubic (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x) :
    0 ≤ (r.μ*(x+r.L*y)-y/p7000)*x^2*r.β -
      ((8001/1000*x+4*r.L*y)*y+x^2)*(x-r.α*y) := by
  have ha : 0 ≤ ((r.μ*r.β-1)*x + r.c*y)*(x-r.t*y)^2 :=
    mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr p.leading) hx.le)
      (mul_nonneg p.c hy)) (sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_right p.square (show 0 ≤ y*x^2 by positivity)
  have hc := mul_le_mul_of_nonneg_right p.linear (show 0 ≤ y^2*x by positivity)
  have hd := mul_le_mul_of_nonneg_right p.base (show 0 ≤ y^3 by positivity)
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [ha,hb,hc,hd]
theorem Fits.ceiling (p : Fits r q h) (hy : 0 ≤ y) (hx : 0 < x)
    (he : (r.μ*(x+r.L*y)-y/p7000)*x^2 ≤ ((8001/1000*x+4*r.L*y)*y+x^2)*v) :
    x ≤ r.α*y + r.β*v := by
  have hu : 0 < (8001/1000*x+4*r.L*y)*y+x^2 := by have := p.Lpos; positivity
  apply le_of_mul_le_mul_left _ hu
  linarith only [p.cubic hy hx,mul_le_mul_of_nonneg_right he p.β.le]
end Iris71.Geo.Radial.Hill
end
end

/- AtlasRayBad71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Hill
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem radius_cap {u : ℚ} (hp : 0 < m)
    (hu : (9939+h:ℚ) ≤ u*((129/1000)*p7000)) :
    rayRadius h d m ≤ u*d/m := by
  have h₀ : 0 < (129/1000:ℚ)*p7000 := by unfold p7000;norm_num
  have h₁ : 0 < (m:ℚ) := by positivity
  rw [rayRadius,div_le_div_iff₀ (mul_pos h₀ h₁) h₁]
  linarith only [mul_le_mul_of_nonneg_right hu
    (show 0 ≤ (d:ℚ)*m by positivity)]
theorem bad_price (v : WideValue) : BadPrice := by
  intro g s t Γ h d P F G H u pk hl hh hs p ig l ht on₀ nz ha hu hm
  obtain ⟨f,hf,he,hd,hz⟩ := exception_bound p ig ht l ha
  have hr : rayRadius h (badDegree (planeX F) (planeY F)) 1 ≤
      u * badDegree (planeX F) (planeY F) := by
    simpa using radius_cap (d:=badDegree (planeX F) (planeY F)) (m:=1) (by decide) hu
  have hc := v pk hl hh hs (by decide : 0 < 1) (hr.trans_lt hm) hf he hd
    (fun z he => hz _ (seeds_eq g s z) (on₀ z he F p.mem) (on₀ z he (jetH H) ig.graph.law) (nz z he))
  simp only [Nat.cast_one,one_pow,mul_one] at hc
  dsimp only
  have hk := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hr hm)
      (Nat.cast_nonneg (α:=ℚ) (badDegree (planeX F) (planeY F))))
    (Nat.cast_nonneg (α:=ℚ) (badHeight (planeY F) (planeA F) (planeB F)))
  linarith only [hc,hk]
end Iris71.Geo.Radial.Hill
end
end
end Twice
