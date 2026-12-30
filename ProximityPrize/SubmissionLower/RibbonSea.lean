import ProximityPrize.SubmissionLower.RibbonTiny
import ProximityPrize.SubmissionLower.RibbonPort
import ProximityPrize.SubmissionLower.QuinticSupply
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Iris71.Geo.Radial.Sea
class Mode where
  start : ℕ
  shift : ℕ
  tip : ℕ
  low : 910 ≤ start
  long : 40000 ≤ tip
  small : shift ≤ 114
variable [band : Mode]
def principal (l : ℕ) := 779906530890254092*l-267237557546895514066
def opening := band.start+band.shift
def baseCost := opening*15246162770275635472368
noncomputable def density (_h a b : ℕ) : ℚ :=
  ((principal opening:ℚ) - (baseCost:ℚ)*(1/a+1/b))/(band.start*88021*15356474362984:ℚ)
end Iris71.Geo.Radial.Sea


set_option autoImplicit false
set_option linter.unusedSectionVars false
/- IrisRadialEnvelope -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit


def Site (g : Decoders) (w : K) (t : Finset K) (h : ℕ) : Prop :=
  Packet72 g w t (h+band.shift) ∧ 1004 ≤ h+band.shift ∧ h+band.shift ≤ 5505 ∧
    band.start ≤ h ∧ 2*(h+band.shift) ≤ 3*h ∧
    Atlas71.Lift.HasMixedLift g w t (h+band.shift) (band.tip+h) (3*h)
def liftSpace (g : Decoders) (w : K) (t : Finset K) (h A B i : ℕ) : System :=
  Atlas71.Physical.Mixed.bundle g w t A B 88021 28892 (band.tip+h) (3*h) (3*h) i
def rayRadius (h d m : ℕ) : ℚ := (9961+quoteHeight71 (h+band.shift))*d / ((129/1000)*p7000*m:ℚ)
def WideValue : Prop :=
  ∀ {g : Decoders} {w : K} {t Γ : Finset K} {h d e m : ℕ}
    {f : MvPolynomial (Fin 2) Ω},
  Site g w t h → 910 ≤ h → h ≤ 5505 → Γ ⊆ t →
  0 < m → rayRadius h d m < 1 → f ≠ 0 → degreeOf 0 f ≤ e → degreeOf 1 f ≤ d →
  (∀ z ∈ Γ, f ∈ thick ![point g w z 3,point g w z 0] m) →
  (Γ.card:ℚ)*m^2 ≤ cost (rayRadius h d m)*d*e + (e+(d:ℚ))*m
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
  Lbound : (9961+quoteHeight71 (h+band.shift):ℚ) ≤ r.L*((129/1000)*p7000)
  ebound : (band.tip+h:ℚ) ≤ r.e*(3*h)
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
    Site g s t h → 910 ≤ h → h ≤ 5505 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    Fits r (tray F A B) h →
    (∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z)) →
    r.μ*p7000*planeB F < (Γ.card:ℚ) →
    Q ∈ successive (liftSpace g s t h (planeA F*A) (planeB F*B) n) F i →
    ¬F ∣ Q → (n+1:ℚ) ≤ (3*h:ℚ)*envelope r (tray F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree)
def BadPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h d : ℕ}
    {P : Ideal R} {F : R} {G : Root F} {H : Raw} {L : ℚ},
    Site g s t h → 910 ≤ h → h ≤ 5505 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    TwoLight P → On g s P Γ → (∀ z ∈ Γ, ¬Regular F (jetH H) (botH H) (point g s z)) →
    6*planeY F*planeA F < p7000 → (9961+quoteHeight71 (h+band.shift):ℚ) ≤ L*((129/1000)*p7000) →
    L*badDegree (planeX F) (planeY F) < 1 →
    let m : ℚ := badDegree (planeX F) (planeY F)
    let k : ℚ := badHeight (planeY F) (planeA F) (planeB F)
    (Γ.card:ℚ) ≤ (cost (L*m)*m+1)*k + m
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayCubic71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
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
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayBad71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem radius_cap {u : ℚ} (hp : 0 < m)
    (hu : (9961+quoteHeight71 (h+band.shift):ℚ) ≤ u*((129/1000)*p7000)) :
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
end Iris71.Geo.Radial.Sea
end
end


set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def SupplyPrice7101 : Prop :=
  ∀ {g : Decoders} {w : K} {t : Finset K} {h A B : ℕ},
  Site g w t h → 910 ≤ h → h ≤ 5505 → 0 < A → A < p7000 → 0 < B → B < p7000 →
  density h A B * (h*88021) * (A*B*15356474362984) ≤
   ∑ i ∈ Finset.range (Atlas71.Physical.Mixed.altitude 64474 88021 28892 (h+band.shift)), (Module.finrank Ω (liftSpace g w t h A B i) : ℚ)
end Iris71.Geo.Radial.Sea
end
/- AtlasRayScale71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
variable {M C v μ D E b l x : ℚ}
theorem cost_scale (hM : 0 < M) (hx : 0 < x) (he : M = x + l*D) :
    (4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*x^2 = (8001/1000*x+4*l*D)*M := by
  have h : 1-l*D/M = x/M := by
    field_simp
    linarith
  rw [h]
  field_simp
  linarith only [he]
theorem adjust (hd : 0 ≤ D) (hb : 1 ≤ b) (hM : 0 < M) (he : E ≤ p7000*b*v)
    (ht : μ*p7000*b*M^2 ≤ C*D*E+(E+D)*M) (hc : 0 ≤ C) :
    (μ*M-D/p7000)*M ≤ (C*D+M)*v := by
  have hp : (0:ℚ) < p7000 := by unfold p7000;norm_num
  have hp' : 0 < (p7000:ℚ)*b := mul_pos hp (by linarith)
  have hv : C*D*E+(E+D)*M ≤ C*D*(p7000*b*v)+(p7000*b*v+D*b)*M :=
    add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hc hd))
      (mul_le_mul_of_nonneg_right (add_le_add he (le_mul_of_one_le_right hd hb)) hM.le)
  apply le_of_mul_le_mul_left _ hp'
  have hq : (p7000:ℚ)*(D/p7000) = D := by field_simp
  calc
    _ = μ*p7000*b*M^2 - (p7000:ℚ)*(D/p7000)*b*M := by ring
    _ ≤ C*D*(p7000*b*v)+(p7000*b*v+D*b)*M - D*b*M := by
      rw [hq]
      exact sub_le_sub (ht.trans hv) le_rfl
    _ = _ := by ring
theorem unscale (hM : 0 < M) (hx : 0 < x) (he : M = x + l*D)
    (ht : (μ*M-D/p7000)*M ≤ ((4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*D+M)*v) :
    (μ*(x+l*D)-D/p7000)*x^2 ≤ ((8001/1000*x+4*l*D)*D+x^2)*v := by
  apply le_of_mul_le_mul_right _ hM
  rw [← he]
  have hh := cost_scale hM hx he
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg x),
    congrArg (fun z : ℚ => z*D*v) hh]
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayLimit71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
variable {f : MvPolynomial (Fin 2) Ω} {E b : ℕ} {v : ℚ}
theorem Fits.measure (p : Fits r q h) (v₀ : WideValue)
    (pk : Site g s t h) (hl : 910 ≤ h) (hh : h ≤ 5505) (hs : Γ ⊆ t)
    (hp : 0 < m) (hf : f ≠ 0) (he : degreeOf 0 f ≤ E) (hd : degreeOf 1 f ≤ d)
    (hc : ∀ z ∈ Γ, f ∈ thick ![point g s z 3,point g s z 0] m)
    (hb : 0 < b) (ht : r.μ*p7000*b < (Γ.card:ℚ)) (hk : (E:ℚ) ≤ p7000*b*v) :
    (m:ℚ) ≤ (r.L+r.α)*d+r.β*v := by
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hv : 0 ≤ v := nonneg_of_mul_nonneg_right (le_trans (Nat.cast_nonneg E) hk)
    (by have h₁ : 0 < (p7000:ℚ) := by norm_num [p7000]
        positivity)
  have hm : (0:ℚ) < m := by positivity
  by_cases ha : (m:ℚ) ≤ r.L*d
  · linarith only [ha,mul_nonneg p.α (Nat.cast_nonneg (α:=ℚ) d),mul_nonneg p.β.le hv]
  have hx : 0 < (m:ℚ)-r.L*d := sub_pos.mpr (lt_of_not_ge ha)
  have hu : r.L*d/m < 1 := (div_lt_one hm).mpr (lt_of_not_ge ha)
  have hOld := p.Lbound
  have hr := radius_cap (d:=d) hp hOld
  have hz := v₀ pk hl hh hs hp (hr.trans_lt hu) hf he hd hc
  have h₀ := mul_le_mul_of_nonneg_right ht.le (sq_nonneg (m:ℚ))
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hr hu) (Nat.cast_nonneg (α:=ℚ) d))
    (Nat.cast_nonneg (α:=ℚ) E)
  have h₂ := (h₀.trans hz).trans (add_le_add h₁ le_rfl)
  have h₃ := adjust (Nat.cast_nonneg d) hb' hm hk h₂ (cost_pos hu).le
  rcases le_total (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) (89/10:ℚ) with hflat|hcurve
  · rw [cost,max_eq_left hflat] at h₃
    have h₄ := p.flat_bound (Nat.cast_nonneg d) hm h₃
    linarith only [h₄]
  rw [cost,max_eq_right hcurve] at h₃
  have h₄ := unscale hm hx (by ring) h₃
  have h₅ := p.ceiling (Nat.cast_nonneg d) hx h₄
  linarith only [h₅]
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayLayer71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem Fits.layers_le (u : Fits r q h) :
    liftSpace g s t h (q.a*q.A) (q.b*q.B) n ≤ bin q 0 0 := by
  intro Q hQ
  have hu := mixedSections_le _ _ _ _ _ _ _ hQ
  rw [boxSpace,mem_restrictSupport_iff] at hu
  apply mem_bin.mpr
  intro e he
  obtain ⟨hd,hw,hs⟩ := hu he
  change e 0+e 1+e 2 ≤ 88021 at hd
  change e 1+2*e 2 ≤ 28892 at hw
  have ha : e 3 ≤ q.a*q.A-1 := hs 0
  have hb : e 4 ≤ q.b*q.B-1 := hs 1
  have hp := Nat.mul_pos u.a u.A
  have hp' := Nat.mul_pos u.b u.B
  simp only [allowed,mul_zero,add_zero]
  omega
structure LayerCaps (q : Tray) (i j d w A B τ : ℕ) : Prop where
  rank_le : j ≤ τ
  degree_le : τ ≤ w/2
  pos : 0 < q.y
  le : q.y ≤ q.x
  jd : j ≤ d
  jw : 2*j ≤ w
  total : d + q.x*i = 88021
  index : w + q.y*i = 28892
  left : A + q.a*i < q.a*q.A
  right : B + q.b*i < q.b*q.B
variable {A₀ B₀ : ℕ}
theorem Law.sizes (l : Law F J N D G) (hn : ¬F ∣ Q)
    (hj : (vertical F Q).rootMultiplicity G = j) (hq : Q ∈ bin (tray F A₀ B₀) i 0) :
    ∃ d w A B, LayerCaps (tray F A₀ B₀) i j d w A B (vertical F Q).natDegree ∧ Dims Q d w A B := by
  have hn' : Q ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  let q := tray F A₀ B₀
  have hd := mem_bin.mp hq
  obtain ⟨e,he⟩ := support_nonempty.mpr hn'
  have hu : allowed q i 0 e := hd e he
  unfold allowed at hu
  let d := 88021-q.x*i
  let w := 28892-q.y*i
  let A := q.a*q.A-q.a*i-1
  let B := q.b*q.B-q.b*i-1
  have hD : Dims Q d w A B := by
    intro a ha
    have h₀ : allowed q i 0 a := hd a ha
    unfold allowed at h₀
    unfold d w A B
    omega
  have hj' : j ≤ degreeOf 2 Q := hj ▸ l.root_le hn
  have h₂ : degreeOf 2 Q ≤ d := degreeOf_le_iff.mpr fun a ha => by
    have := (hD a ha).1
    omega
  have h₃ : degreeOf 2 Q ≤ w/2 := hD.bound
  refine ⟨d,w,A,B,?_,hD⟩
  change LayerCaps q i j d w A B (vertical F Q).natDegree
  have hs : j ≤ (vertical F Q).natDegree := hj ▸ l.root_degree hn
  have hc : (vertical F Q).natDegree ≤ degreeOf 2 Q :=
    Polynomial.natDegree_map_le.trans (unpack_degree 2 Q)
  refine ⟨hs,hc.trans h₃,l.balance.positive,l.balance.ordered,by omega,by omega,?_,?_,?_,?_⟩ <;>
    dsimp only [d,w,A,B] <;> omega
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayCaps71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
def boundK (q : Tray) (i j τ : ℕ) : ℚ :=
  (τ:ℚ) - j
def boundX (q : Tray) (i j τ : ℕ) : ℚ :=
  let x : ℚ := q.x
  let y : ℚ := q.y
  y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*boundK q i j τ
def boundV (q : Tray) (i j τ : ℕ) : ℚ :=
  let y : ℚ := q.y
  y*q.B+28892+1-2*y*i-2*j+(2*y-1)*boundK q i j τ
def sizesAt (q : Tray) (d w A B j τ : ℕ) : Fin 3 → ℕ :=
  verticalLimits q.x q.y q.a q.b d w A B j τ
theorem LayerCaps.k (a : LayerCaps q i j d w A B τ) :
    ((τ-j:ℕ):ℚ) ≤ boundK q i j τ := by
  rw [boundK,Nat.cast_sub a.rank_le]
theorem LayerCaps.first_bound (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    sizesAt q d w A B j τ 1 < p7000 := by
  have hw : w ≤ 28892 := by have := a.index;omega
  have hs : (τ-j) ≤ 14446 := by have := a.degree_le;omega
  have ht : A ≤ q.a*q.A := by have := a.left;omega
  have hy : 1 ≤ q.y := a.pos
  change q.y*(A+q.a*(τ-j))+q.a*(w-2*j+(q.y-1)*(τ-j)) < p7000
  refine lt_of_le_of_lt ?_ p.first
  calc
    _ ≤ q.y*(q.a*q.A+q.a*14446)+q.a*(28892+(q.y-1)*14446) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add ht (Nat.mul_le_mul_left _ hs)))
        (Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hs)))
    _ = _ := by
      rw [show 2*q.y-1=q.y+(q.y-1) by omega]
      ring
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayWidth71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem LayerCaps.width (a : LayerCaps q i j d w A B τ) :
    (sizesAt q d w A B j τ 0:ℚ) ≤ boundX q i j τ := by
  have ht : (d:ℚ)+q.x*i = 88021 := by exact_mod_cast a.total
  have hw : (w:ℚ)+q.y*i = 28892 := by exact_mod_cast a.index
  have hx : 1 ≤ q.x := a.pos.trans_le a.le
  have hy : 1 ≤ q.y := a.pos
  have h₀ : 0 ≤ (q.x:ℚ)-q.y := sub_nonneg.mpr (by exact_mod_cast a.le)
  have h₁ : 0 ≤ (q.x:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hx)
  have h₂ : 0 ≤ (q.y:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hy)
  have h₃ : 0 ≤ (2:ℚ)*q.x*q.y-(q.y:ℚ)^2-q.x := by
    linarith only [mul_nonneg h₀ h₂,mul_nonneg (Nat.cast_nonneg (α:=ℚ) q.y) h₁]
  change ((q.y*(d-j+(q.x-1)*(τ-j))+(q.x-q.y)*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ) ≤ _
  dsimp only [boundX]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub a.jd,Nat.cast_sub hx,Nat.cast_sub a.le,Nat.cast_sub a.jw,Nat.cast_sub hy]
  have he := mul_le_mul_of_nonneg_left a.k h₃
  linarith only [he,congrArg (fun z : ℚ => q.y*z) ht,congrArg (fun z : ℚ => ((q.x:ℚ)-q.y)*z) hw]
theorem LayerCaps.height (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    (sizesAt q d w A B j τ 2:ℚ)+1 ≤ q.b*boundV q i j τ := by
  have hw : (w:ℚ)+q.y*i = 28892 := by exact_mod_cast a.index
  have hB : (B:ℚ)+q.b*i ≤ q.b*q.B := by exact_mod_cast a.right.le
  have hy : 1 ≤ q.y := a.pos
  have h₁ : 1 ≤ (q.b:ℚ) := by exact_mod_cast p.b
  have h₂ : 1 ≤ (q.y:ℚ) := by exact_mod_cast hy
  have h₃ : 0 ≤ (q.b:ℚ)*(2*q.y-1) := mul_nonneg (by positivity) (by linarith)
  change ((q.y*(B+q.b*(τ-j))+q.b*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)+1 ≤ _
  dsimp only [boundV]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub a.jw,Nat.cast_sub hy]
  have he := mul_le_mul_of_nonneg_left a.k h₃
  linarith only [he,h₁,congrArg (fun z : ℚ => q.b*z) hw,
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg q.y)]
theorem LayerCaps.combined (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    ((sizesAt q d w A B j τ 1 + p7000*sizesAt q d w A B j τ 2:ℕ):ℚ) ≤ p7000*q.b*boundV q i j τ := by
  have hp : 0 < (p7000:ℚ) := by norm_num [p7000]
  have ht : (sizesAt q d w A B j τ 1:ℚ) ≤ p7000 := by exact_mod_cast (a.first_bound p).le
  rw [Nat.cast_add,Nat.cast_mul]
  linarith only [ht,mul_le_mul_of_nonneg_left (a.height p) hp.le]
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayMean71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem cover_steps (h n i j : ℕ) :
    ∃ m : ℕ, n+1 ≤ 3*h*(i+j)+(band.tip+h)*m ∧
      (0 < m → 3*h*(i+j)+(band.tip+h)*(m-1) < n+1) := by
  have ex : ∃ m : ℕ, n+1 ≤ 3*h*(i+j)+(band.tip+h)*m := by
    exact ⟨n+1,le_trans (Nat.le_mul_of_pos_left _ (show 0 < band.tip+h by have := band.long; omega))
      (Nat.le_add_left ..)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  intro h₀
  exact lt_of_not_ge (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega))
theorem LayerCaps.vpos (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    0 ≤ boundV q i j τ := by
  have hp : 0 < (q.b:ℚ) := by exact_mod_cast p.b
  exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.height p)) hp
theorem LayerCaps.finish (a : LayerCaps q i j d w A B τ) (p : Fits r q h)
    (hc : n+1 ≤ 3*h*(i+j)+(band.tip+h)*m)
    (hm : 0 < m → (m:ℚ) ≤ (r.L+r.α)*sizesAt q d w A B j τ 0 + r.β*boundV q i j τ) :
    (n+1:ℚ) ≤ (3*h:ℚ)*envelope r q i j τ := by
  have h₀ : (n+1:ℚ) ≤ (3*h:ℚ)*(i+j)+(band.tip+h:ℚ)*m := by exact_mod_cast hc
  have hp := a.vpos p
  have hs : 0 ≤ r.L+r.α := add_nonneg p.Lpos.le p.α
  have h₁ : (m:ℚ) ≤ (r.L+r.α)*boundX q i j τ+r.β*boundV q i j τ := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a.width hs) le_rfl)
    rcases Nat.eq_zero_or_pos m with h|h
    · rw [h,Nat.cast_zero]
      exact add_nonneg (mul_nonneg hs (by positivity)) (mul_nonneg p.β.le hp)
    exact hm h
  have h₂ := mul_le_mul_of_nonneg_right p.ebound (Nat.cast_nonneg (α:=ℚ) m)
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ r.e*(3*h) by exact (le_trans (by positivity) p.ebound))
  change (n+1:ℚ) ≤ (3*h:ℚ)*(i+(j:ℚ)+r.e*((r.L+r.α)*boundX q i j τ+r.β*boundV q i j τ))
  linarith only [h₀,h₂,h₃]
end Iris71.Geo.Radial.Sea
end
end

/- AtlasRayOrder71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem order_price (v : WideValue) : OrderPrice := by
  intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn
  let j := (vertical F Q).rootMultiplicity G
  obtain ⟨d',w,A',B',c,hD⟩ := Law.sizes l hn (show (vertical F Q).rootMultiplicity G = j from rfl)
    (success_le p u.layers_le i hq)
  obtain ⟨m,hm,hstep⟩ := cover_steps h n i j
  apply LayerCaps.finish c u hm
  intro hpos
  have hw : w/2 < p7000 := by have := c.index;unfold p7000;omega
  obtain ⟨f,hf,hb,hV⟩ := l.vertical_sweep hD hn hw (show (vertical F Q).rootMultiplicity G = j from rfl)
    (show 3*h ≤ band.tip+h by have := band.long; omega) (hstep hpos)
  have h₀ : ∀ k, degreeOf k f ≤ sizesAt (tray F A B) d' w A' B' j (vertical F Q).natDegree k := hb
  obtain ⟨hc,he,hd⟩ := collapse_bounds hf ((h₀ 1).trans_lt (c.first_bound u))
  refine u.measure v pk hl hh hs hpos hc
    (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
    (hd.trans (h₀ 0)) ?_ u.b ht (c.combined u)
  intro z he'
  apply collapse_order (seeds_eq g s z)
  apply hV _ (hz z he')
  change F^i*Q ∈ liftSpace g s t h (planeA F*A) (planeB F*B) n at hq
  exact hq.2 _ ⟨z,hs he',rfl⟩
end Iris71.Geo.Radial.Sea
end
end




set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
namespace Radial
variable [band : Sea.Mode]
def smallCost (lo x y b : ℕ) : ℕ :=
  Quartz72.Pressure.Tiny.whole x y
    (2130706433*(min b (if lo = 1627 then 120 else 2000))+11010+2000000*y)

theorem small_mono {b B : ℕ} (lo x y : ℕ) (hb : b ≤ B) :
    smallCost lo x y b ≤ smallCost lo x y B := by
  apply Quartz72.Pressure.Tiny.whole_mono
  split <;> omega

def Ticket.validSea (r : Ticket) (lo hi : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K}
    {t Γ : Finset K} {h : ℕ} {N : ℚ},
    Sea.Site g s t h → lo ≤ h → h ≤ hi → Γ ⊆ t → On g s P Γ →
    PlaneLaw P F 1 → InGraph P F H → TwoLight P →
    planeX F = r.x → planeY F = r.y →
    r.al ≤ planeA F → planeA F ≤ r.ah → r.bl ≤ planeB F → planeB F ≤ r.bh →
    0 ≤ N → N ≤ 265 → N*Census.scale ≤ Γ.card →
    (planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100)) →
    (3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost lo (planeX F) (planeY F) (planeB F)) →
    N ≤ val r.rate
def Book.validSea (b : Book) (lo hi : ℕ) : Prop := ∀ i < b.size, (b.row i).validSea lo hi
end Radial
end Iris71.Geo
/- IrisAxisCue -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
structure Cue where
  A : ℕ
  B : ℕ
  μ : ℕ
  α : ℕ
  β : ℕ
  c : ℕ
  t : ℕ
  step : ℕ
  num : ℕ
  alt : Bool := false
/-- Rescale the existing tangents at the new height cap. Each resulting
entry is verified independently by the cubic and counting inequalities. -/
def Cue.reprice (u : Cue) (d a : ℕ) : Cue :=
  let m := u.μ-d
  { u with μ := m, α := u.α+a, β := (u.μ*u.β+m-1)/m }

def scale12 : ℕ := 1000000000000
def finalQuote71 (l : ℕ) := if l = 5505 then 5517 else quoteHeight71 l
def capL (hi : ℕ) := (9961+finalQuote71 (hi+band.shift))*1000*scale12/(129*p7000)+1
def Cue.slope (_u : Cue) (hi : ℕ) := capL hi
def capE (lo : ℕ) := (band.tip+lo)*scale12/(3*lo)+1
def Cue.tangent (u : Cue) (lo hi : ℕ) : Tangent :=
  ⟨u.μ,rat scale12 u.α,rat scale12 u.β,rat scale12 (u.slope hi),
    rat scale12 u.c,rat scale12 u.t,rat scale12 (capE lo)⟩
def Cue.box (u : Cue) (r : Ticket) (a b : ℕ) : Tray := ⟨r.x,r.y,a,b,u.A,u.B⟩
def Cue.basic (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  decide (910 ≤ lo ∧ hi ≤ 5505 ∧ 0 < r.y ∧ r.y ≤ r.x ∧ 0 < r.al ∧ 0 < r.bl ∧
    0 < u.A ∧ 0 < u.B ∧ 0 < u.β ∧ 6*r.y*r.ah < p7000 ∧
    r.ah * (r.y*u.A+28892+(2*r.y-1)*14446) < p7000 ∧ r.bh*u.B < p7000)
def Cue.cubic (u : Cue) (hi : ℕ) : Bool :=
  let lead := u.μ*u.β-scale12
  decide (scale12 ≤ u.μ*u.β ∧
    1000*(u.c*p7000*scale12+u.β*scale12)+8001*p7000*scale12^2 ≤
      1000*(2*lead*u.t*p7000+u.μ*(u.slope hi)*u.β*p7000+u.α*scale12*p7000) ∧
    1000*(lead*u.t^2+4*(u.slope hi)*scale12^2) ≤ 8001*u.α*scale12^2+2000*u.c*u.t*scale12 ∧
    u.c*u.t^2 ≤ 4*(u.slope hi)*u.α*scale12 ∧
    89*scale12^2 ≤ 40*lead*(u.α+u.slope hi) ∧
    u.β ≤ p7000*(u.α+u.slope hi))
def Cue.fees (u : Cue) (r : Ticket) (hi : ℕ) : Bool :=
  let d := badDegree r.x r.y
  let k := badHeight r.y r.ah r.bh
  let v := scale12-(capL hi)*d
  decide ((capL hi)*d < scale12 ∧
    ((4*scale12^2+5*scale12*v)*d+v^2)*k + (d+u.μ*p7000*r.bh)*v^2
      ≤ r.rate*10000000*v^2)
def lnS {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn x (f 0) (fun n => f n.succ)
theorem lnS_eq {α : Type} (x : ℕ) (f : ℕ → α) : lnS x f = f x := by cases x <;> rfl
def withTicket {α : Type} (r : Ticket) (f : Ticket → α) : α :=
  match r with
  | ⟨x, y, al, ah, bl, bh, rate⟩ =>
    lnS x fun x => lnS y fun y => lnS al fun al => lnS ah fun ah =>
    lnS bl fun bl => lnS bh fun bh => lnS rate fun rate => f ⟨x, y, al, ah, bl, bh, rate⟩
theorem withTicket_eq {α : Type} (r : Ticket) (f : Ticket → α) : withTicket r f = f r := by
  rcases r with ⟨x, y, al, ah, bl, bh, rate⟩; simp only [withTicket, lnS_eq]
def withCue {α : Type} (u : Cue) (f : Cue → α) : α :=
  match u with
  | ⟨A, B, μ, α, β, c, t, step, num, alt⟩ =>
    lnS A fun A => lnS B fun B => lnS μ fun μ => lnS α fun α => lnS β fun β =>
    lnS c fun c => lnS t fun t => lnS step fun step => lnS num fun num =>
    f ⟨A, B, μ, α, β, c, t, step, num, alt⟩
theorem withCue_eq {α : Type} (u : Cue) (f : Cue → α) : withCue u f = f u := by
  rcases u with ⟨A, B, μ, α, β, c, t, step, num, alt⟩; simp only [withCue, lnS_eq]

def Cue.buildStrict (r : Ticket) (A B a t s num : ℕ) : Cue :=
  withTicket r fun r =>
  lnS A fun A => lnS B fun B => lnS a fun a => lnS t fun t => lnS num fun num =>
  lnS (r.y*(3*r.x-1)+(r.x-r.y)*(3*r.y)) fun d =>
  lnS (6*r.y*(r.ah+2130706433*r.bh)) fun w =>
  lnS (1000000000000-s*d) fun v =>
  lnS (v*v) fun vv =>
  lnS (((r.rate*10000000-d)*vv-((4000000000000000000000000+5000000000000*v)*d+vv)*w)/(2130706433*r.bh*vv)) fun m =>
  lnS (4*s*a*1000000000000/(t*t)) fun c =>
  lnS ((c+8001000000000-a+2*t)*1000000000000) fun u =>
  lnS (m*(2*t+s)*2130706433-1000000000000) fun z =>
  lnS (40*(a+s)*m) fun e =>
  lnS (max ((u*2130706433+z-1)/z) ((89000000000000000000000000+40000000000000*(a+s)+e-1)/e)) fun b =>
  lnS (min (min A B) (min ((88021+r.x)/r.x) ((28892+r.y)/r.y))) fun n =>
  lnS (max 3 (2*((n+num-1)/num/2)+1)) fun step =>
  ⟨A,B,m,a,b,c,t,step,num,false⟩

def Cue.pre (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  u.basic r lo hi && u.cubic hi && u.fees r hi

def Cue.preFast (u : Cue) (r : Ticket) (lo hi sL : ℕ) : Bool :=
  u.basic r lo hi &&
  (lnS (u.μ*u.β) fun mb => lnS (mb - scale12) fun lead =>
   lnS (u.α + sL) fun asL => lnS (u.t * u.t) fun tt =>
   decide (scale12 ≤ mb ∧
     1000*(u.c*p7000*scale12+u.β*scale12)+8001*p7000*scale12^2 ≤
       1000*(2*lead*u.t*p7000+u.μ*sL*u.β*p7000+u.α*scale12*p7000) ∧
     1000*(lead*tt+4*sL*scale12^2) ≤ 8001*u.α*scale12^2+2000*u.c*u.t*scale12 ∧
     u.c*tt ≤ 4*sL*u.α*scale12 ∧
     89*scale12^2 ≤ 40*lead*asL ∧
     u.β ≤ p7000*asL)) &&
  (lnS (badDegree r.x r.y) fun d => lnS (badHeight r.y r.ah r.bh) fun k =>
   lnS (sL*d) fun ld => lnS (scale12 - ld) fun v => lnS (v*v) fun vv =>
   decide (ld < scale12 ∧
     ((4*scale12^2+5*scale12*v)*d+vv)*k + (d+u.μ*p7000*r.bh)*vv
       ≤ r.rate*10000000*vv))

theorem Cue.preFast_eq (u : Cue) (r : Ticket) (lo hi : ℕ) :
    u.preFast r lo hi (capL hi) = u.pre r lo hi := by
  unfold Cue.preFast Cue.pre Cue.cubic Cue.fees Cue.slope
  simp only [lnS_eq, sq]
def Covered (r : Ticket) (a b : ℕ) : Prop := r.al ≤ a ∧ a ≤ r.ah ∧ r.bl ≤ b ∧ b ≤ r.bh
def Coherent (u : Cue) (r : Ticket) (lo hi : ℕ) : Prop :=
  910 ≤ lo ∧ hi ≤ 5505 ∧ 0 < r.y ∧ r.y ≤ r.x ∧ 0 < r.al ∧ 0 < r.bl ∧ 0 < u.A ∧ 0 < u.B ∧
  ∀ a b h, Covered r a b → lo ≤ h → h ≤ hi →
    Fits (u.tangent lo hi) (u.box r a b) h ∧ a*u.A < p7000 ∧ 6*r.y*a < p7000 ∧
    (let d : ℚ := badDegree r.x r.y
     let k : ℚ := badHeight r.y a b
     let t := u.tangent lo hi
     rat scale12 (capL hi)*d < 1 ∧
     t.μ*p7000*b + ((cost (rat scale12 (capL hi)*d)*d+1)*k+d) ≤ Dual.val r.rate*Census.scale)
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialCount -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def Shelf (d w : ℕ) :=
  Σ z : Fin d, Σ v : Fin (min (d-z.val) (w-2*z.val)), Fin (d-z.val-v.val)
instance (d w : ℕ) : Fintype (Shelf d w) := by unfold Shelf; infer_instance
def triRow (d w : ℕ) := ∑ v ∈ range (min d w), (d-v)
def jets (d w : ℕ) := ∑ z ∈ range d, triRow (d-z) (w-2*z)
theorem shelf_card (d w : ℕ) : Fintype.card (Shelf d w) = jets d w := by
  unfold Shelf jets triRow
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun z => ∑ v : Fin (min (d-z) (w-2*z)), (d-z-v.val))]
  apply sum_congr rfl
  intro z _
  rw [Fin.sum_univ_eq_sum_range (fun v => d-z-v)]
theorem triRow_formula (d w : ℕ) :
    2*triRow d w = min d w * (2*d+1-min d w) := by
  set n := min d w
  have hh : triRow d w + ∑ v ∈ range n, v = n*d := by
    unfold triRow;rw [← sum_add_distrib]
    trans ∑ _ ∈ range n, d
    · exact sum_congr rfl fun v hv => Nat.sub_add_cancel
        ((mem_range.mp hv).le.trans (min_le_left _ _))
    simp
  by_cases hn : n = 0
  · simp [triRow,← show n = min d w from rfl,hn]
  have he := sum_range_id_mul_two n
  have hx : 2*d+1-min d w+(n-1)=2*d := by omega
  change 2*triRow d w = n*(2*d+1-min d w)
  have : 2*triRow d w + n*(n-1) = n*(2*d+1-min d w)+n*(n-1) := by
    rw [← mul_add,hx,← he];nlinarith
  exact Nat.add_right_cancel this
theorem jets_next (d w : ℕ) :
    jets (d+1) w = triRow (d+1) w + jets d (w-2) := by
  unfold jets
  rw [sum_range_succ',add_comm]
  simp only [Nat.sub_zero,Nat.mul_zero]
  congr 1
  exact sum_congr rfl fun z _ => by
    rw [show d+1-(z+1)=d-z by omega,show w-2*(z+1)=w-2-2*z by omega]
def three (d : ℕ) := d*(d+1)*(d+2)
def jets6 (d w : ℕ) :=
  if 2*d ≤ w then three d
  else 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)+three (w-d-1)
theorem three_step (n : ℕ) : three n = three (n-1)+3*n*(n+1) := by
  cases n with
  | zero => rfl
  | succ n => rw [Nat.add_sub_cancel];unfold three;ring
def triBody (d w : ℕ) := 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)
theorem body_step (d w : ℕ) : triBody (d+1) w =
    triBody d (w-2)+3*w*(2*(d+1)+1-w) := by
  unfold triBody
  by_cases h : w ≤ 1
  · interval_cases w <;> simp <;> ring
  obtain ⟨u,hu⟩ : ∃ u, (w+1)/2=u+1 := ⟨(w+1)/2-1,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, (w+2)/2=v+1 := ⟨(w+2)/2-1,by omega⟩
  rw [hu,hv,show (w-2+1)/2=u by omega, show (w-2+2)/2=v by omega,
    show 2*d+1-(w-2)=2*(d+1)+1-w by omega,show w=u+v+1 by omega]
  ring
theorem jets6_formula (d w : ℕ) : jets6 d w = 6*jets d w := by
  induction d generalizing w with
  | zero => simp [jets6,three,jets]
  | succ d ih =>
    rw [jets_next,Nat.mul_add,show 6*triRow (d+1) w = 3*(2*triRow (d+1) w) by ring,
      triRow_formula,← ih]
    unfold jets6
    by_cases h : 2*(d+1) ≤ w
    · rw [ite_eq_left h,ite_eq_left (show 2*d ≤ w-2 by omega),min_eq_left (by omega),
        show 2*(d+1)+1-(d+1)=d+2 by omega]
      unfold three;ring
    rw [ite_eq_right h]
    by_cases hd : d = 0
    · subst d; interval_cases w <;> decide
    rw [ite_eq_right (show ¬2*d ≤ w-2 by omega)]
    change triBody (d+1) w + three _ = _ + (triBody d (w-2)+three _)
    rw [body_step]
    by_cases hw : w ≤ d+1
    · rw [min_eq_right hw,show w-(d+1)-1=0 by omega,show w-2-d-1=0 by omega]
      ring
    rw [min_eq_left (by omega)]
    obtain ⟨r,hr⟩ : ∃ r, w=d+r+2 := ⟨w-2-d,by omega⟩
    obtain ⟨t,ht⟩ : ∃ t, d=r+t := ⟨d-r,by omega⟩
    rw [show w-(d+1)-1=r by omega,show w-2-d-1=r-1 by omega,three_step r,
      show 2*(d+1)+1-w=t+1 by omega,show 2*(d+1)+1-(d+1)=d+2 by omega,hr,ht]
    ring
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialMass -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def rawMass (x y A B i j : ℕ) :=
  jets6 (88022-x*i-j) (28893-y*i-2*j) * (A-i)*(B-i)
def mass (q : Tray) (i j : ℕ) : ℚ := rawMass q.x q.y q.A q.B i j
def ShelfBox (q : Tray) (i j : ℕ) :=
  Shelf (88022-q.x*i-j) (28893-q.y*i-2*j) × Fin (q.a*(q.A-i)) × Fin (q.b*(q.B-i))
instance (q : Tray) (i j : ℕ) : Fintype (ShelfBox q i j) := by
  unfold ShelfBox; infer_instance
def toShelf (q : Tray) (i j : ℕ) (e : ↥({e | allowed q i j e} : Set Vector5)) : ShelfBox q i j := by
  have h : allowed q i j e.val := e.property
  unfold allowed at h
  refine ⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
    ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
  · rw [Nat.mul_sub];omega
  rw [Nat.mul_sub];omega
def ofShelf (q : Tray) (i j : ℕ) (z : ShelfBox q i j) : ↥({e | allowed q i j e} : Set Vector5) := by
  rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  refine ⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
  change u+v+w+q.x*i+j ≤ 88021 ∧ v+2*w+q.y*i+2*j ≤ 28892 ∧
    a+q.a*i < q.a*q.A ∧ b+q.b*i < q.b*q.B
  rw [Nat.mul_sub] at ha hb
  dsimp only at hv hu
  omega
def shelfEquiv (q : Tray) (i j : ℕ) :
    ↥({e | allowed q i j e} : Set Vector5) ≃ ShelfBox q i j where
  toFun := toShelf q i j
  invFun := ofShelf q i j
  left_inv := by
    intro e
    apply Subtype.ext
    ext k
    fin_cases k <;> rfl
  right_inv := by
    rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
    rfl
theorem bin_six (q : Tray) (i j : ℕ) :
    6*finrank Ω (bin q i j) = rawMass q.x q.y q.A q.B i j*q.a*q.b := by
  let := Fintype.ofEquiv _ (shelfEquiv q i j).symm
  rw [bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
    Fintype.card_congr (shelfEquiv q i j)]
  unfold ShelfBox
  rw [Fintype.card_prod,shelf_card,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,rawMass,jets6_formula]
  ring
theorem mass_six (q : Tray) (i j : ℕ) :
    6*(finrank Ω (bin q i j):ℚ) = mass q i j*q.a*q.b := by
  unfold mass
  exact_mod_cast bin_six q i j
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialGrid -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
variable {k l : ℕ}
def first (m : ℕ → ℕ → ℚ) (i j : ℕ) := m i j - m (i+1) j
def second (m : ℕ → ℕ → ℚ) (i j : ℕ) := m i j - m i (j+1)
def cellMass (m : ℕ → ℕ → ℚ) (i j : ℕ) := first m i j - first m i (j+1)
structure Grid (m : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ i j, 0 ≤ m i j
  anti : ∀ {i j k l}, i ≤ k → j ≤ l → m k l ≤ m i j
  horizontal : ∀ {i j k l}, i ≤ k → j ≤ l → first m k l ≤ first m i j
  vertical : ∀ {i j k l}, i ≤ k → j ≤ l → second m k l ≤ second m i j
theorem bin_anti (q : Tray) (hi : i ≤ k) (hj : j ≤ l) : bin q k l ≤ bin q i j := by
  intro Q hQ
  refine mem_bin.mpr ?_
  intro e he
  obtain ⟨hx,hy,ha,hb⟩ := mem_bin.mp hQ _ he
  have hx' := Nat.mul_le_mul_left q.x hi
  have hy' := Nat.mul_le_mul_left q.y hi
  have ha' := Nat.mul_le_mul_left q.a hi
  have hb' := Nat.mul_le_mul_left q.b hi
  unfold allowed
  omega
theorem bin_next :
    MvPolynomial.X 2 * Q ∈ bin q i j ↔ Q ∈ bin q i (j+1) := by
  rw [mem_bin,mem_bin,support_X_mul,forall_mem_map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  change allowed q i j (Finsupp.single 2 1 + e) ↔ _
  simp [allowed]
  omega
theorem strip_rank {U V U' V' : System} [Module.Finite Ω U] [Module.Finite Ω V]
    [Module.Finite Ω U'] [Module.Finite Ω V']
    (hf : F ≠ 0) (h : V ≤ U) (hu : ∀ Q, F*Q ∈ U ↔ Q ∈ U')
    (hv : ∀ Q, F*Q ∈ V ↔ Q ∈ V') :
    finrank Ω V + finrank Ω U' ≤ finrank Ω U + finrank Ω V' := by
  have he : V ⊓ times F U' = times F V' := by
    ext Q
    constructor
    · rintro ⟨hv',R',_,rfl⟩
      exact ⟨_,(hv R').mp hv',rfl⟩
    rintro ⟨R',hR,rfl⟩
    have hp := (hv R').mpr hR
    exact ⟨hp,_,(hu R').mp (h hp),rfl⟩
  have hl : V ⊔ times F U' ≤ U := by
    refine sup_le h ?_
    rintro _ ⟨R',hR,rfl⟩
    exact (hu R').mpr hR
  have hh := Submodule.finrank_sup_add_finrank_inf_eq V (times F U')
  rw [he,rank_times hf,rank_times hf] at hh
  exact hh.symm.trans_le (Nat.add_le_add_right (Submodule.finrank_mono hl) _)
theorem mass_add {s t : ℕ} (ha : 0 < q.a) (hb : 0 < q.b)
    (hr : finrank Ω (bin q i j)+finrank Ω (bin q k l) ≤
      finrank Ω (bin q s t)+finrank Ω (bin q A B)) :
    mass q i j+mass q k l ≤ mass q s t+mass q A B := by
  apply le_of_mul_le_mul_right _ (show 0 < (q.b:ℚ) by exact_mod_cast hb)
  apply le_of_mul_le_mul_right _ (show 0 < (q.a:ℚ) by exact_mod_cast ha)
  rw [mul_right_comm _ (q.b:ℚ),mul_right_comm _ (q.b:ℚ)]
  simp only [add_mul,← mass_six,← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by norm_num)
theorem mass_grid (p : PlaneLaw P F d) (ha : 0 < planeA F) (hb : 0 < planeB F) :
    Grid (mass (tray F A B)) := by
  let q := tray F A B
  have sub_le_sub_iff_add_le_add (a b c d : ℚ) : a-b ≤ c-d ↔ a+d ≤ c+b := by
    constructor <;> intro <;> linarith
  refine ⟨fun _ _ => Nat.cast_nonneg _,?_,?_,?_⟩
  · intro i j k l hi hj
    exact le_of_add_le_add_right (mass_add (q:=q) (k:=0) (l:=0) (A:=0) (B:=0) ha hb
      (Nat.add_le_add_right (Submodule.finrank_mono (bin_anti q hi hj)) _))
  · intro i j k l hi hj
    rw [first,first,sub_le_sub_iff_add_le_add]
    exact mass_add ha hb (strip_rank p.prime.ne_zero (bin_anti q hi hj)
      (fun _ => mul_bin p) (fun _ => mul_bin p))
  · intro i j k l hi hj
    rw [second,second,sub_le_sub_iff_add_le_add]
    exact mass_add ha hb (strip_rank (X_ne_zero 2) (bin_anti q hi hj)
      (fun _ => bin_next) (fun _ => bin_next))
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialGate -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
abbrev Form := ℕ → ℕ → ℚ
variable {m W : Form} {k t : ℕ}
theorem grid_zero_at (q : Tray) (h : q.x*i+j ≥ 88022 ∨ q.y*i+2*j ≥ 28893 ∨
    q.A ≤ i ∨ q.B ≤ i) : mass q i j = 0 := by
  unfold mass rawMass
  rcases h with h|h|h|h
  · rw [show 88022-q.x*i-j = 0 by omega];simp [jets6,three]
  · rw [show 28893-q.y*i-2*j = 0 by omega]
    generalize 88022-q.x*i-j = l
    cases l <;> simp [jets6,three]
  · simp [Nat.sub_eq_zero_of_le h]
  simp [Nat.sub_eq_zero_of_le h]
theorem last_column (q : Tray) (i : ℕ) (hj : 14447 ≤ j) : first (mass q) i j = 0 := by
  have hf (l : ℕ) : mass q l j = 0 := grid_zero_at _ (Or.inr (Or.inl (by omega)))
  rw [first,hf,hf,sub_zero]
theorem Grid.cell_nonneg (h : Grid m) (i j : ℕ) : 0 ≤ cellMass m i j :=
  sub_nonneg.mpr (h.horizontal le_rfl (Nat.le_succ _))
theorem sum_backward (f : ℕ → ℚ) (k t : ℕ) :
    ∑ j ∈ range t, (f (k+j) - f (k+j+1)) = f k-f (k+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih,show k+t.succ=k+t+1 by omega];ring
def paid (m W : Form) (n i : ℕ) :=
  ∑ j ∈ range 14447, if (n+1:ℚ) ≤ W i j then cellMass m i j else 0
theorem paid_le (hg : Grid (mass q)) (hw : Monotone (W i))
    (hk : k = 14447 ∨ (n+1:ℚ) ≤ W i k) : first (mass q) i k ≤ paid (mass q) W n i := by
  have hp (j : ℕ) : 0 ≤ if (n+1:ℚ) ≤ W i j then cellMass (mass q) i j else 0 :=
    ite_nonneg (hg.cell_nonneg ..) le_rfl
  by_cases hl : 14447 ≤ k
  · rw [last_column q i hl]
    exact sum_nonneg (fun j _ => hp j)
  have hk' := hk.resolve_left (fun h => hl h.ge)
  have he : 14447 = k + (14447-k) := (Nat.add_sub_of_le (by omega)).symm
  unfold paid
  rw [he,sum_range_add]
  apply le_add_of_nonneg_of_le (sum_nonneg fun j _ => hp j)
  trans ∑ j ∈ range (14447-k), cellMass (mass q) i (k+j)
  · unfold cellMass
    rw [sum_backward,←he,last_column q i le_rfl,sub_zero]
  apply sum_le_sum
  intro j _
  rw [ite_eq_left (hk'.trans (hw (Nat.le_add_right _ _)))]
theorem steps_le {t : ℕ} {c w : ℚ} (hc : 0 ≤ c) (hw : 0 ≤ w) :
    (∑ n ∈ range t, if (n+1:ℚ) ≤ w then c else 0) ≤ w*c := by
  by_cases h : (t : ℚ) ≤ w
  · exact (sum_le_sum (s:=range t) (g:=fun _ => c)
      (fun _ _ => by split <;> first | exact le_rfl | exact hc)).trans (by
        rw [sum_const,card_range,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right h hc)
  cases t with
  | zero => simp;exact mul_nonneg hw hc
  | succ t =>
    rw [sum_range_succ,ite_eq_right (show ¬ (t+1:ℚ) ≤ w by simpa using h),add_zero]
    exact steps_le hc hw
def mean (m W : Form) (k : ℕ) := ∑ i ∈ range k, ∑ j ∈ range 14447, W i j * cellMass m i j
theorem payments (hg : Grid m) (hw : ∀ i < k, ∀ j, 0 ≤ W i j) :
    (∑ n ∈ range t, ∑ i ∈ range k, paid m W n i) ≤ mean m W k := by
  unfold paid mean
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  exact sum_le_sum fun j _ => steps_le (hg.cell_nonneg ..) (hw _ (mem_range.mp hi) _)
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialAverage -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
structure Placed (m : Form) (n : ℕ) : Prop extends Grid m where
  right : ∀ i j, n ≤ i → m i j = 0
  top : ∀ i j, 14447 ≤ j → m i j = 0
def flag (a b : ℕ) : Form := fun i j => if a ≤ i ∧ b ≤ j then 1 else 0
theorem sum_tail (f : ℕ → ℚ) (a n : ℕ) (ht : ∀ i, n ≤ i → f i = 0) :
    ∑ i ∈ range n, (if a ≤ i then f i-f (i+1) else 0) = f a := by
  by_cases h : a ≤ n
  · rw [← Nat.add_sub_of_le h,sum_range_add]
    have hl : ∑ i ∈ range a, (if a ≤ i then f i-f (i+1) else 0) = 0 := by
      exact sum_eq_zero fun i hi => ite_eq_right (mem_range.mp hi).not_ge
    rw [hl,zero_add,←sub_zero (f a)]
    trans ∑ i ∈ range (n-a), (f (a+i)-f (a+i+1))
    · exact sum_congr rfl fun i _ => ite_eq_left (Nat.le_add_right ..)
    rw [sum_backward,Nat.add_sub_of_le h,ht n le_rfl]
  rw [ht _ (le_of_not_ge h)]
  exact sum_eq_zero fun i hi => ite_eq_right (fun hx => h (hx.trans (mem_range.mp hi).le))
theorem Placed.flag_sum (p : Placed m n) (a b : ℕ) : mean m (flag a b) n = m a b := by
  unfold mean
  rw [← sum_tail (fun i => m i b) a n (fun i => p.right i b)]
  apply sum_congr rfl
  intro i _
  by_cases h : a ≤ i
  · rw [ite_eq_left h]
    change _ = first m i b
    rw [← sum_tail (first m i) b 14447 (fun j hj => by rw [first,p.top i j hj,p.top (i+1) j hj,sub_zero])]
    apply sum_congr rfl
    intro j _
    simp [flag,h,cellMass,ite_mul]
  simp [flag,h]
theorem Grid.mean_le (p : Grid m) (h : ∀ i < n, ∀ j < 14447, W i j ≤ V i j) :
    mean m W n ≤ mean m V n := by
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (h i (mem_range.mp hi) j (mem_range.mp hj)) (p.cell_nonneg i j)
theorem mean_add (m W V : Form) (n : ℕ) :
    mean m (fun i j => W i j + V i j) n = mean m W n + mean m V n := by
  simp only [mean,add_mul,sum_add_distrib]
theorem mean_mul (m W : Form) (c : ℚ) (n : ℕ) :
    mean m (fun i j => c * W i j) n = c * mean m W n := by
  simp only [mean,mul_assoc,Finset.mul_sum]
theorem mean_series (m : Form) (f : ℕ → Form) (k n : ℕ) :
    mean m (fun i j => ∑ a ∈ range k, f a i j) n = ∑ a ∈ range k, mean m (f a) n := by
  induction k with
  | zero => simp [mean]
  | succ k ih =>
    simp only [sum_range_succ]
    rw [mean_add,ih]
def series (n : ℕ) (f : ℕ → ℚ) := ∑ i ∈ range n, f (i+1)
theorem tally (i n : ℕ) (hi : i ≤ n) :
    ∑ j ∈ range n, (if j+1 ≤ i then (1:ℚ) else 0) = i := by
  rw [← Nat.add_sub_of_le hi,sum_range_add]
  have h : ∑ j ∈ range i, (if j+1 ≤ i then (1:ℚ) else 0) = ∑ _ ∈ range i, (1:ℚ) :=
    sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)
  rw [h,sum_const,card_range,nsmul_eq_mul,mul_one]
  apply add_eq_left.mpr
  exact sum_eq_zero fun j _ => ite_eq_right (by omega)
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialColumn -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
def squareSum (n : ℕ) := n*(n-1)*(2*n-1)
def column (A B j : ℕ) := A*B*73576*squareSum (14447-j)
theorem squares6 (n : ℕ) : ∑ i ∈ range n, 6*(n-(i+1))^2 = squareSum n := by
  induction n with
  | zero => simp [squareSum]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
    cases n with
    | zero => rfl
    | succ n =>
      unfold squareSum
      rw [Nat.add_sub_cancel,Nat.add_sub_cancel,show 2*(n+1+1)-1=2*n+3 by omega,
        show 2*(n+1)-1=2*n+1 by omega]
      ring
theorem initial_jets (j : ℕ) :
    jets6 (88022-j) (28893-2*j) = 6*(14447-j)^2*73576 := by
  by_cases h : j ≤ 14446
  · rw [jets6,ite_eq_right (by omega),show (28893-2*j+1)/2=14447-j by omega,
      show (28893-2*j+2)/2=14447-j by omega,show 2*(88022-j)+1-(28893-2*j)=147152 by omega,
      show 28893-2*j-(88022-j)-1=0 by omega]
    unfold three;ring
  rw [show 28893-2*j=0 by omega,show 14447-j=0 by omega]
  cases 88022-j <;> simp [jets6,three]
theorem first_mass (q : Tray) :
    mass q 0 0 = 6*(q.A:ℚ)*q.B*15356474362984 := by
  unfold mass rawMass
  simp only [Nat.mul_zero,Nat.sub_zero]
  rw [show jets6 88022 28893 = 6*15356474362984 by decide]
  push_cast
  ring
theorem first_column (q : Tray) (k : ℕ) :
    series (14447-k) (fun j => mass q 0 (k+j)) = column q.A q.B k := by
  unfold series column
  rw [← squares6,Finset.mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  unfold mass rawMass
  simp only [Nat.mul_zero,Nat.sub_zero,initial_jets]
  simp only [← Nat.sub_sub]
  push_cast
  ring
theorem first_full (q : Tray) : series 14447 (mass q 0) = column q.A q.B 0 := by
  simpa only [Nat.sub_zero,Nat.zero_add] using first_column q 0
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialRoof -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
structure Roof where
  c : ℚ
  u : ℚ
  v : ℚ
  t : ℚ
  z : ℚ
  y : ℕ
def Roof.tail (r : Roof) (i j : ℕ) :=
  max (0:ℚ) (r.t*j - r.z*(28892-r.y*(i:ℚ)))
def Roof.value (r : Roof) (i j : ℕ) := r.c + r.u*i + r.v*j + r.tail i j
structure Stable (r : Roof) (n : ℕ) : Prop where
  c : 0 ≤ r.c
  endPt : 0 ≤ r.c+r.u*n
  v : 0 ≤ r.v
  t : 0 ≤ r.t
  z : 0 ≤ r.z
def Stops (r : Roof) (L : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i ≤ n, L i = 0 ∨ r.t*(L i) ≤ r.z*(28892-r.y*(i:ℚ))
variable {r : Roof} {L : ℕ → ℕ}
theorem Stable.mono (p : Stable r n) (i : ℕ) : Monotone (r.value i) := by
  intro a b h
  have hh : (a:ℚ) ≤ b := by exact_mod_cast h
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh p.v))
    (max_le_max le_rfl (sub_le_sub_left_or_right (mul_le_mul_of_nonneg_left hh p.t)))
  where sub_le_sub_left_or_right {a b c : ℚ} (h : a ≤ b) : a-c ≤ b-c := by linarith
theorem Stable.nonneg (p : Stable r n) (hi : i ≤ n) (j : ℕ) : 0 ≤ r.value i j := by
  refine add_nonneg (add_nonneg ?_ (mul_nonneg p.v (Nat.cast_nonneg _))) (le_max_left ..)
  rcases le_total 0 r.u with h|h
  · exact add_nonneg p.c (mul_nonneg h (Nat.cast_nonneg _))
  exact p.endPt.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left (by exact_mod_cast hi) h))
theorem Stable.baseline (p : Stable r n) (h : Stops r L n) (hj : j ≤ 14447) :
    r.tail 0 j ≤ r.t * (∑ b ∈ range (14447-L 0), flag 0 (L 0+(b+1)) i j) := by
  have he : ∑ b ∈ range (14447-L 0), flag 0 (L 0+(b+1)) i j = ((j-L 0:ℕ):ℚ) := by
    rw [← tally (j-L 0) (14447-L 0) (by omega)]
    apply sum_congr rfl
    intro b _
    have hb : L 0+(b+1) ≤ j ↔ b+1 ≤ j-L 0 := by omega
    simp [flag,hb]
  rw [he,Roof.tail,Nat.cast_zero,mul_zero,sub_zero]
  apply max_le (mul_nonneg p.t (Nat.cast_nonneg _))
  have he' : r.t*L 0 ≤ r.z*28892 := by
    rcases h 0 (Nat.zero_le _) with hl|hl
    · rw [hl,Nat.cast_zero,mul_zero];exact mul_nonneg p.z (by norm_num)
    simpa using hl
  have hj' : (j:ℚ) ≤ L 0 + ((j-L 0:ℕ):ℚ) := by exact_mod_cast (show j ≤ L 0+(j-L 0) by omega)
  linarith only [he',mul_le_mul_of_nonneg_left hj' p.t]
theorem Stable.advance (p : Stable r n) (h : Stops r L n)
    (hi : i+1 ≤ n) (j : ℕ) :
    r.tail (i+1) j ≤ r.tail i j + r.z*r.y * flag (i+1) (L (i+1)) (i+1) j := by
  have hz := mul_nonneg p.z (Nat.cast_nonneg (α:=ℚ) r.y)
  unfold Roof.tail flag
  split
  next =>
    rw [mul_one,Nat.cast_add,Nat.cast_one]
    apply max_le (add_nonneg (le_max_left ..) hz)
    linarith only [le_max_right (0:ℚ) (r.t*j-r.z*(28892-r.y*(i:ℚ)))]
  next hh =>
    rw [mul_zero,add_zero]
    have hl : j < L (i+1) := by omega
    have hd := (h (i+1) hi).resolve_left (by omega)
    have hm := mul_le_mul_of_nonneg_left (show (j:ℚ) ≤ L (i+1) by exact_mod_cast hl.le) p.t
    exact max_le (le_max_left ..) ((sub_nonpos.mpr (hm.trans hd)).trans (le_max_left ..))
theorem Stable.tails (p : Stable r n) (h : Stops r L n)
    (hi : i ≤ n) (j : ℕ) :
    r.tail i j ≤ r.tail 0 j + r.z*r.y*(∑ a ∈ range i, flag (a+1) (L (a+1)) i j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,mul_add,←add_assoc]
    refine (p.advance h hi j).trans (add_le_add ?_ le_rfl)
    have he : (∑ a ∈ range i, flag (a+1) (L (a+1)) (i+1) j) =
        ∑ a ∈ range i, flag (a+1) (L (a+1)) i j := by
      exact sum_congr rfl fun a ha => by
        have := mem_range.mp ha
        simp [flag,show a+1 ≤ i by omega,show a+1 ≤ i+1 by omega]
    rw [he]
    exact ih (by omega)
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialMoment -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
variable {r : Roof} {L : ℕ → ℕ}
def counter (r : Roof) (n : ℕ) (L : ℕ → ℕ) : Form := fun i j =>
  r.c*flag 0 0 i j +
  r.u*(∑ a ∈ range n, flag (a+1) 0 i j) +
  r.v*(∑ b ∈ range 14447, flag 0 (b+1) i j) +
  (r.t*(∑ b ∈ range (14447-L 0), flag 0 (L 0+(b+1)) i j) +
   r.z*r.y*(∑ a ∈ range n, flag (a+1) (L (a+1)) i j))
def ledger (r : Roof) (m : Form) (n : ℕ) (L : ℕ → ℕ) :=
  r.c*m 0 0 +
  r.u*series n (fun i => m i 0) +
  r.v*series 14447 (m 0) +
  (r.t*series (14447-L 0) (fun j => m 0 (L 0+j)) +
   r.z*r.y*series n (fun i => m i (L i)))
private theorem tally_column (i j m : ℕ) (hj : j ≤ m) :
    ∑ b ∈ range m, flag 0 (b+1) i j = j := by
  simpa only [flag, Nat.zero_le, true_and] using tally j m hj
theorem Stable.to_counter (p : Stable r n) (h : Stops r L n)
    (hi : i ≤ n) (hj : j ≤ 14447) : r.value i j ≤ counter r n L i j := by
  have he : ∑ a ∈ range n, flag (a+1) 0 i j = i := by
    simpa [flag] using tally _ _ hi
  have hf : ∑ b ∈ range 14447, flag 0 (b+1) i j = j := by
    exact tally_column i j _ hj
  unfold counter Roof.value
  rw [he,hf,show flag 0 0 i j = 1 by simp [flag],mul_one]
  refine add_le_add le_rfl ((p.tails h hi j).trans (add_le_add (p.baseline h hj)
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.z (Nat.cast_nonneg _)))))
  exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun a _ _ => by simp [flag];split <;> norm_num
theorem flags_mean (p : Placed m n) (a b : ℕ → ℕ) (k : ℕ) :
    mean m (fun i j => ∑ t ∈ range k, flag (a t) (b t) i j) n =
    ∑ t ∈ range k, m (a t) (b t) := by
  rw [mean_series m (fun t => flag (a t) (b t))]
  exact sum_congr rfl (fun t _ => p.flag_sum ..)
theorem Stable.to_ledger (p : Stable r n) (h : Stops r L n)
    (g : Placed m n) : mean m r.value n ≤ ledger r m n L := by
  refine (g.mean_le (fun i hi j hj => p.to_counter h hi.le hj.le)).trans_eq ?_
  unfold counter ledger series
  simp only [mean_add,mean_mul,flags_mean g,g.flag_sum]
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisPitch -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
def denRoof := 2*scale12^2
structure Pitch where
  c : ℕ
  u : ℕ
  v : ℕ
  t : ℕ
  z : ℕ
  y : ℕ
def Cue.pitch (u : Cue) (r : Ticket) (lo hi : ℕ) : Pitch :=
  let x := r.x
  let y := r.y
  let e := capE lo
  let d := 2*x*y-y^2
  let α := u.slope hi + u.α
  let z := e*(α*(d-x)+u.β*(2*y-1))
  let c := 2*e*(α*(y*88021+(x-y)*28892)+u.β*(y*u.B+28893))
  let b := 2*e*(α*d+2*u.β*y)
  let v₀ := denRoof-2*e*(α*(2*x-y)+2*u.β)
  let v := max v₀ (2*z)
  ⟨c,b,v,1,0,y⟩
def Pitch.roof (d : Pitch) : Roof :=
  ⟨d.c,(denRoof:ℚ)-d.u,d.v,d.t,d.z,d.y⟩
def Pitch.stop (d : Pitch) (i : ℕ) := d.z*(28892-d.y*i)/d.t
def Pitch.good (d : Pitch) (q : Tray) (p k : ℕ) : Bool :=
  let n := p*k
  decide (0 < d.t ∧ 3 ≤ p ∧ p%2=1 ∧ d.u*n ≤ d.c+denRoof*n ∧
    (88022 ≤ q.x*n ∨ 28893 ≤ q.y*n ∨ q.A ≤ n ∨ q.B ≤ n))
def ink (q : Tray) : ℕ → ℕ → ℕ := rawMass q.x q.y q.A q.B
def flatUnits (q : Tray) (p l : ℕ) (up : Bool) : ℕ :=
  if up then 2*((p-1)*ink q l 0+(p+1)*ink q (l+p) 0)
  else 4*p*ink q (l+(p+1)/2) 0
def diagUnits (q : Tray) (p l a b : ℕ) : ℕ :=
  (p-2)*ink q l a+(p+2)*ink q (l+p) b+p*(ink q l b+ink q (l+p) a)
def withPitch {α : Type} (d : Pitch) (f : Pitch → α) : α :=
  match d with
  | ⟨c, u, v, t, z, y⟩ =>
    lnS c fun c => lnS u fun u => lnS v fun v => lnS t fun t => lnS z fun z => lnS y fun y =>
    f ⟨c, u, v, t, z, y⟩
theorem withPitch_eq {α : Type} (d : Pitch) (f : Pitch → α) : withPitch d f = f d := by
  rcases d with ⟨c, u, v, t, z, y⟩; simp only [withPitch, lnS_eq]

def Cue.pitchFast (u : Cue) (r : Ticket) (e sL : ℕ) : Pitch :=
  lnS (2*r.x*r.y - r.y*r.y) fun d =>
  lnS (sL + u.α) fun α =>
  lnS (e*(α*(d-r.x)+u.β*(2*r.y-1))) fun z =>
  lnS (2*e*(α*(r.y*88021+(r.x-r.y)*28892)+u.β*(r.y*u.B+28893))) fun c =>
  lnS (2*e*(α*d+2*u.β*r.y)) fun b =>
  lnS (denRoof - 2*e*(α*(2*r.x-r.y)+2*u.β)) fun v₀ =>
  lnS (max v₀ (2*z)) fun v =>
  ⟨c,b,v,1,0,r.y⟩
theorem Cue.pitchFast_eq (u : Cue) (r : Ticket) (lo hi : ℕ) :
    u.pitchFast r (capE lo) (capL hi) = u.pitch r lo hi := by
  unfold Cue.pitchFast Cue.pitch Cue.slope; simp only [lnS_eq, sq]

def jets6F (d w : ℕ) : ℕ :=
  lnS d fun d => lnS w fun w =>
  if Nat.ble (2*d) w then d*(d+1)*(d+2)
  else
    lnS (w - d - 1) fun r =>
    3*((w+1)/2)*((w+2)/2)*(2*d+1-w) + r*(r+1)*(r+2)
theorem jets6F_eq (d w : ℕ) : jets6F d w = jets6 d w := by
  unfold jets6F jets6 three; simp only [lnS_eq, Nat.ble_eq]

def ink0F (q : Tray) (i : ℕ) : ℕ :=
  lnS (q.A - i) fun ai => if Nat.beq ai 0 then 0 else
  lnS (q.B - i) fun bi => if Nat.beq bi 0 then 0 else
  lnS (88022 - q.x*i) fun dd => if Nat.beq dd 0 then 0 else
  lnS (28893 - q.y*i) fun ww => if Nat.beq ww 0 then 0 else
  jets6F dd ww * ai * bi
theorem ink0F_eq (q : Tray) (i : ℕ) : ink0F q i = ink q i 0 := by
  unfold ink0F ink rawMass
  simp only [lnS_eq, Nat.beq_eq, Nat.sub_zero, Nat.mul_zero]
  split
  · rename_i h; rw [h, Nat.mul_zero, Nat.zero_mul]
  split
  · rename_i _ h; rw [h, Nat.mul_zero]
  split
  · rename_i _ _ h; rw [h]; simp [jets6, three]
  split
  · rename_i _ _ _ h; rw [h]
    by_cases hd : 2 * (88022 - q.x * i) ≤ 0
    · have hd0 : 88022 - q.x * i = 0 := by omega
      simp [jets6, three, hd0]
    · simp [jets6, three, hd]
  rw [jets6F_eq]

def flatUpLoop (q : Tray) (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k+1, l, prev, acc =>
    lnS (l + p) fun l' =>
    lnS (ink0F q l') fun nxt =>
    lnS (acc + 2*((p-1)*prev + (p+1)*nxt)) fun acc' =>
    flatUpLoop q p k l' nxt acc'

theorem flatUpLoop_eq (q : Tray) (p k l acc : ℕ) :
    flatUpLoop q p k l (ink q l 0) acc = acc + sumN k (fun i => flatUnits q p (l + p*i) true) := by
  induction k generalizing l acc with
  | zero => simp [flatUpLoop, sumN]
  | succ k ih =>
    simp only [flatUpLoop, lnS_eq, ink0F_eq]
    rw [ih, sumN_eq, sumN_eq, Finset.sum_range_succ']
    have hs : ∑ x ∈ Finset.range k, flatUnits q p (l + p + p * x) true =
        ∑ x ∈ Finset.range k, flatUnits q p (l + p * (x + 1)) true :=
      Finset.sum_congr rfl fun x _ => by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm p (p * x)]
    rw [hs]
    simp only [Nat.mul_zero, Nat.add_zero, flatUnits, ite_true]; omega

def flatDnLoop (q : Tray) (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k+1, l, acc =>
    lnS (acc + 4*p*ink0F q l) fun acc' =>
    lnS (l + p) fun l' =>
    flatDnLoop q p k l' acc'

theorem flatDnLoop_eq (q : Tray) (p k l acc : ℕ) :
    flatDnLoop q p k l acc = acc + sumN k (fun i => 4*p*ink q (l + p*i) 0) := by
  induction k generalizing l acc with
  | zero => simp [flatDnLoop, sumN]
  | succ k ih =>
    simp only [flatDnLoop, lnS_eq, ink0F_eq]
    rw [ih, sumN_eq, sumN_eq, Finset.sum_range_succ']
    simp only [Nat.mul_zero, Nat.add_zero]
    have hs : ∑ x ∈ Finset.range k, 4*p*ink q (l + p + p*x) 0 =
        ∑ x ∈ Finset.range k, 4*p*ink q (l + p*(x+1)) 0 :=
      Finset.sum_congr rfl fun x _ => by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm p (p * x)]
    rw [hs]; omega

def Pitch.flat (d : Pitch) (q : Tray) (p k : ℕ) :=
  if Nat.ble d.u denRoof then flatUpLoop q p k 0 (ink0F q 0) 0
  else flatDnLoop q p k ((p+1)/2) 0

theorem Pitch.flat_eq (d : Pitch) (q : Tray) (p k : ℕ) :
    d.flat q p k = sumN k (fun i => flatUnits q p (p*i) (decide (d.u ≤ denRoof))) := by
  unfold Pitch.flat
  by_cases h : d.u ≤ denRoof
  · simp only [Nat.ble_eq, h, ite_true, decide_true, ink0F_eq, flatUpLoop_eq, Nat.zero_add]
  · simp only [Nat.ble_eq, h, ite_false, decide_false, flatDnLoop_eq, Nat.zero_add, sumN_eq]
    exact Finset.sum_congr rfl fun i _ => by simp only [flatUnits, Bool.false_eq_true, ite_false, Nat.add_comm]

def Pitch.diag (d : Pitch) (q : Tray) (p k : ℕ) :=
  sumN k fun i =>
    let l := p*i
    let j := d.stop (l+p)
    diagUnits q p l (if j = 0 then 0 else d.stop l-1) (j-1)
def wall (q : Tray) := 6*q.A*q.B*15356474362984
def Pitch.units (d : Pitch) (q : Tray) (p k : ℕ) :=
  lnS (d.flat q p k) fun fl =>
  lnS (if Nat.beq d.z 0 then 0 else d.z*d.y*d.diag q p k) fun dg =>
  lnS (d.stop 0) fun s0 =>
  lnS (column q.A q.B 0) fun c0 =>
  lnS (if Nat.beq s0 0 then c0 else column q.A q.B s0) fun cs =>
  4*d.c*wall q + denRoof*fl + 4*d.v*c0 + 4*d.t*cs + dg - d.u*fl

theorem Pitch.units_box (d : Pitch) (u : Cue) (r : Ticket) (a b a' b' p k : ℕ) :
    d.units (u.box r a b) p k = d.units (u.box r a' b') p k := by
  unfold Pitch.units
  simp only [lnS_eq, Pitch.flat_eq]
  rfl

theorem Pitch.units_eq (d : Pitch) (q : Tray) (p k : ℕ) :
    d.units q p k = 4*d.c*wall q + denRoof*d.flat q p k +
      4*d.v*column q.A q.B 0 + 4*d.t*column q.A q.B (d.stop 0) +
      d.z*d.y*d.diag q p k - d.u*d.flat q p k := by
  unfold Pitch.units
  simp only [lnS_eq, Nat.beq_eq]
  have hz : (if d.z = 0 then 0 else d.z*d.y*d.diag q p k) = d.z*d.y*d.diag q p k := by
    split
    · rename_i h; simp [h]
    · rfl
  have hs : (if d.stop 0 = 0 then column q.A q.B 0 else column q.A q.B (d.stop 0)) = column q.A q.B (d.stop 0) := by
    split
    · rename_i h; rw [h]
    · rfl
  rw [hz, hs]

def costCheck (lo A B cap wall : ℕ) : Bool :=
  lnS (4*denRoof*wall) fun w =>
  lnS (A*B) fun ab =>
  Nat.blt (3*cap*ab*band.start*15356474362984 + w*(A+B)*baseCost) (w*ab*principal opening)

theorem costCheck_eq (lo A B cap wall : ℕ) :
    costCheck lo A B cap wall =
      decide (3*cap*A*B*band.start*15356474362984 + (4*denRoof*wall)*(A+B)*baseCost <
        (4*denRoof*wall)*A*B*principal opening) := by
  unfold costCheck; simp only [lnS_eq]
  exact Bool.eq_iff_iff.mpr (by rw [Nat.blt_eq, decide_eq_true_eq]; simp only [Nat.mul_assoc])

def Cue.test (u : Cue) (r : Ticket) (lo hi : ℕ) : Bool :=
  withTicket r fun r => withCue u fun u =>
  lnS (capL hi) fun sL => lnS (capE lo) fun e =>
  let q := u.box r r.al r.bl
  u.preFast r lo hi sL &&
  withPitch (u.pitchFast r e sL) fun d =>
  d.good q u.step u.num &&
    lnS (wall q) fun wq =>
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) wq

theorem Cue.test_eq (u : Cue) (r : Ticket) (lo hi : ℕ) :
    u.test r lo hi = (u.pre r lo hi && (u.pitch r lo hi).good (u.box r r.al r.bl) u.step u.num &&
      costCheck lo (r.al*u.A) (r.bl*u.B) ((u.pitch r lo hi).units (u.box r r.al r.bl) u.step u.num) (wall (u.box r r.al r.bl))) := by
  unfold Cue.test
  simp only [withTicket_eq, withCue_eq, lnS_eq, Cue.preFast_eq, withPitch_eq, Cue.pitchFast_eq, Bool.and_assoc]
def easyCheck (lo : ℕ) (r : Ticket) : Bool :=
  decide (265*Dual.unit ≤ r.rate) ||
  decide (r.x = 4 ∧ r.y = 1 ∧ r.bh ≤ 30 ∧
    392000*(2130706433*r.bh+30100) ≤ r.rate*10000000) ||
  decide (3 ≤ r.y ∧ 0 < tinyFee r.x r.y ∧
    smallCost lo r.x r.y r.bh ≤ r.rate*10000000)
def checkBook (v : Book) (w : ℕ → Cue) (lo hi i : ℕ) : Bool :=
  let r := v.row i
  easyCheck lo r || (w i).test r lo hi
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialConvex -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
variable {f : ℕ → ℚ} {l p : ℕ}
def ConvexSeq (f : ℕ → ℚ) := Antitone (fun i => f i - f (i+1))
theorem ConvexSeq.lower (h : ConvexSeq f) (i j : ℕ) :
    f i + ((i:ℚ)-j)*(f i - f (i+1)) ≤ f j := by
  rcases le_total i j with h₁|h₁
  · have hh : ∑ s ∈ range (j-i), (f (i+s)-f (i+s+1)) ≤
        ∑ _ ∈ range (j-i), (f i-f (i+1)) :=
      sum_le_sum fun s _ => h (Nat.le_add_right ..)
    rw [sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
    linarith only [hh]
  have hh : ∑ _ ∈ range (i-j), (f i-f (i+1)) ≤
      ∑ s ∈ range (i-j), (f (j+s)-f (j+s+1)) :=
    sum_le_sum fun s hs => h (show j+s ≤ i from by have := mem_range.mp hs;omega)
  rw [sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
  linarith only [hh]
theorem ConvexSeq.chord (h : ConvexSeq f) (ha : Antitone f) (hk : k ≤ p)
    (hh : ((p:ℚ)-k)*i + (k:ℚ)*j ≤ (p:ℚ)*l) :
    (p:ℚ)*f l ≤ ((p:ℚ)-k)*f i + (k:ℚ)*f j := by
  have ht := sub_nonneg.mpr (show (k:ℚ) ≤ p by exact_mod_cast hk)
  have h₁ := mul_le_mul_of_nonneg_left (h.lower l i) ht
  have h₂ := mul_le_mul_of_nonneg_left (h.lower l j) (Nat.cast_nonneg (α:=ℚ) k)
  have h₃ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (ha (Nat.le_succ l)))
  linarith only [h₁,h₂,h₃]
theorem Grid.xconvex (g : Grid m) (j : ℕ) : ConvexSeq (fun i => m i j) :=
  fun _ _ hi => g.horizontal hi le_rfl
theorem Grid.yconvex (g : Grid m) (i : ℕ) : ConvexSeq (m i) :=
  fun _ _ hj => g.vertical le_rfl hj
theorem Grid.cross (g : Grid m) (l p : ℕ) (h : b ≤ a) :
    0 ≤ m l b + m (l+p) a - m l a - m (l+p) b := by
  have hh : ∑ k ∈ range p, (m (l+k) a - m (l+k+1) a) ≤
      ∑ k ∈ range p, (m (l+k) b - m (l+k+1) b) :=
    sum_le_sum fun _ _ => g.horizontal le_rfl h
  rw [sum_backward (fun i => m i a),sum_backward (fun i => m i b)] at hh
  linarith only [hh]
theorem Grid.line_bound (g : Grid m) (l : ℕ) (hk : k ≤ p) (j : ℕ) :
    (p:ℚ)*m (l+k) j ≤ ((p:ℚ)-k)*m l j + (k:ℚ)*m (l+p) j := by
  apply (g.xconvex j).chord (fun i k hi => g.anti hi le_rfl) hk
  push_cast;exact le_of_eq (by ring)
theorem Grid.diagonal (g : Grid m) (hp : 0 < p) (hk : k ≤ p)
    (l : ℕ) (hab : b ≤ a) (hj : ((p:ℚ)-k)*a + (k:ℚ)*b ≤ (p:ℚ)*j) :
    4*(p:ℚ)*m (l+k) j ≤ 4*((p:ℚ)-k)*m l a + 4*(k:ℚ)*m (l+p) b +
      p*(m l b + m (l+p) a - m l a - m (l+p) b) := by
  have h₁ := g.line_bound l hk j
  have h₂ (i : ℕ) := (g.yconvex i).chord (fun a b ha => g.anti le_rfl ha) hk hj
  have ht := sub_nonneg.mpr (show (k:ℚ) ≤ p by exact_mod_cast hk)
  have he := mul_nonneg (sq_nonneg ((p:ℚ)-2*k)) (g.cross l p hab)
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℚ) by exact_mod_cast hp)
  linarith only [he,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) p),
    mul_le_mul_of_nonneg_left (h₂ l) ht,mul_le_mul_of_nonneg_left (h₂ (l+p)) (Nat.cast_nonneg (α:=ℚ) k)]
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialPanel -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
variable {m W V : Form} {k l n i j a b : ℕ}
variable {f : ℕ → ℚ} {l p : ℕ}
theorem sum_inc (p : ℕ) : 2*(∑ i ∈ range p, ((i+1:ℕ):ℚ)) = (p:ℚ)*(p+1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    linarith only [ih]
def segment (f : ℕ → ℚ) (l p : ℕ) := ∑ i ∈ range p, f (l+(i+1))
theorem segment_le (hp : 0 < p) {a b c : ℚ}
    (hs : ∀ k, 1 ≤ k → k ≤ p → 4*(p:ℚ)*f (l+k) ≤
        4*((p:ℚ)-k)*a + 4*(k:ℚ)*b + p*c) :
    4*segment f l p ≤ 2*(((p:ℚ)-1)*a + (p+1)*b) + p*c := by
  have h := sum_le_sum (s:=range p) fun i hi => hs (i+1) (Nat.succ_pos _) (mem_range.mp hi)
  simp only [← Finset.mul_sum,sum_add_distrib,← Finset.sum_mul,sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < p by exact_mod_cast hp)
  unfold segment
  linarith only [h,congrArg (· * a) (sum_inc p),congrArg (· * b) (sum_inc p)]
theorem flat_segment (g : Grid m) (hp : 0 < p) (l : ℕ) :
    4*segment (fun i => m i 0) l p ≤
      2*(((p:ℚ)-1)*m l 0 + (p+1)*m (l+p) 0) := by
  refine (segment_le (a:=m l 0) (b:=m (l+p) 0) (c:=0) hp ?_).trans_eq (by ring)
  intro k _ hk
  linarith only [g.line_bound l hk 0]
theorem low_segment (h : ConvexSeq f) (hp : p % 2 = 1) (l : ℕ) :
    4*p*f (l+(p+1)/2) ≤ 4*segment f l p := by
  let c := l+(p+1)/2
  have hs := sum_le_sum (s:=range p) fun i _ => h.lower c (l+(i+1))
  simp only [sum_add_distrib,← Finset.sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hs
  have ht : (∑ i ∈ range p, ((l+(i+1):ℕ):ℚ)) = (p:ℚ)*c := by
    have he : 2*c=2*l+(p+1) := by unfold c;omega
    have he' : 2*(c:ℚ) = 2*l+(p+1) := by exact_mod_cast he
    simp only [Nat.cast_add l,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    linarith only [sum_inc p,congrArg (· * (p:ℚ)) he']
  rw [ht,sub_self,zero_mul,add_zero] at hs
  change 4*(p:ℚ)*f c ≤ _
  unfold segment
  linarith only [hs]
theorem diagonal_segment (g : Grid m) (hp : 0 < p) (hab : b ≤ a) {L : ℕ → ℕ}
    (hj : ∀ k, 1 ≤ k → k ≤ p → ((p:ℚ)-k)*a + (k:ℚ)*b ≤ (p:ℚ)*L (l+k)) :
    4*segment (fun i => m i (L i)) l p ≤
      ((p:ℚ)-2)*m l a + (p+2)*m (l+p) b + p*(m l b+m (l+p) a) := by
  refine (segment_le (a:=m l a) (b:=m (l+p) b)
    (c:=m l b + m (l+p) a - m l a - m (l+p) b) hp ?_).trans_eq (by ring)
  intro k hk hk'
  exact g.diagonal hp hk' l hab (hj k hk hk')
theorem total_segments (f : ℕ → ℚ) (p n : ℕ) :
    ∑ j ∈ range n, segment f (p*j) p = series (p*n) f := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,series,series,sum_range_add]
    simp only [segment,Nat.add_assoc]
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisStop -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem Pitch.stable (h : d.good q p n = true) : Stable d.roof (p*n) := by
  obtain ⟨_,_,_,he,_⟩ := of_decide_eq_true h
  refine ⟨Nat.cast_nonneg _,?_,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  have h' := Nat.cast_le (α:=ℚ) |>.mpr he
  simp only [roof,Nat.cast_mul,Nat.cast_add] at h' ⊢
  linarith only [h']
theorem Pitch.stop_anti (d : Pitch) : Antitone d.stop := by
  intro i j h
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
    (Nat.mul_le_mul_left d.y h) _))
theorem Pitch.stop_cap (h : d.stop i ≠ 0) : d.y*i ≤ 28892 := by
  by_contra! hh
  exact h (by simp [stop,Nat.sub_eq_zero_of_le hh.le])
theorem Pitch.left_stop (hi : d.y*i ≤ 28892) :
    (d.t:ℚ)*d.stop i ≤ d.z*(28892-d.y*(i:ℚ)) := by
  have h : d.t*d.stop i ≤ d.z*(28892-d.y*i) := Nat.mul_div_le _ _
  have hh := Nat.cast_le (α:=ℚ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat] at hh
  exact hh
theorem Pitch.stops (d : Pitch) (n : ℕ) : Stops d.roof d.stop n := by
  intro i _
  by_cases h : d.stop i = 0
  · exact .inl h
  exact .inr (left_stop (stop_cap h))
theorem Pitch.right_stop (ht : 0 < d.t) (hi : d.y*i ≤ 28892) :
    d.z*(28892-d.y*(i:ℚ)) ≤ (d.t:ℚ)*(d.stop i+1) := by
  have h : d.z*(28892-d.y*i) < (d.stop i+1)*d.t :=
    (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
  have hh := Nat.cast_le (α:=ℚ) |>.mpr h.le
  rw [Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,mul_comm (d.stop i+1:ℚ)] at hh
  exact hh
theorem Pitch.chord (ht : 0 < d.t) (l : ℕ) (hk : k ≤ p) :
    ((p:ℚ)-k)*((if d.stop (l+p) = 0 then 0 else d.stop l-1:ℕ):ℚ) +
    (k:ℚ)*((d.stop (l+p)-1:ℕ):ℚ) ≤ (p:ℚ)*d.stop (l+k) := by
  by_cases h : d.stop (l+p) = 0
  · simp [h];positivity
  have hp := stop_cap h
  have hl := (Nat.mul_le_mul_left d.y (Nat.le_add_right l p)).trans hp
  have hs := (Nat.mul_le_mul_left d.y (Nat.add_le_add_left hk l)).trans hp
  have ha : 1 ≤ d.stop (l+p) := Nat.pos_of_ne_zero h
  have hb := ha.trans (d.stop_anti (Nat.le_add_right l p))
  rw [ite_eq_right h,Nat.cast_sub hb,Nat.cast_sub ha,Nat.cast_one]
  have he := sub_nonneg.mpr (show (k:ℚ) ≤ p by exact_mod_cast hk)
  have h₁ := mul_le_mul_of_nonneg_left (left_stop hl) he
  have h₂ := mul_le_mul_of_nonneg_left (left_stop hp) (Nat.cast_nonneg (α:=ℚ) k)
  have h₃ := mul_le_mul_of_nonneg_left (right_stop ht hs) (Nat.cast_nonneg (α:=ℚ) p)
  apply le_of_mul_le_mul_left _ (show 0 < (d.t:ℚ) by exact_mod_cast ht)
  rw [Nat.cast_add l p] at h₂
  rw [Nat.cast_add l k] at h₃
  linarith only [h₁,h₂,h₃]
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisArea -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem Pitch.placed (h : d.good q p n = true) (g : Grid (mass q)) :
    Placed (mass q) (p*n) := by
  obtain ⟨_,_,_,_,hz⟩ := of_decide_eq_true h
  refine ⟨g,?_,fun i j hj => grid_zero_at _ (Or.inr (Or.inl (by omega)))⟩
  intro i j hi
  have he : mass q (p*n) 0 = 0 := grid_zero_at _ (by simpa using hz)
  exact le_antisymm ((g.anti hi (Nat.zero_le j)).trans_eq he) (g.nonneg ..)
theorem Pitch.flat_segment (h : d.good q p n = true) (g : Grid (mass q)) (l : ℕ) :
    d.roof.u*(4*segment (fun i => mass q i 0) l p) ≤
      d.roof.u * flatUnits q p l (decide (d.u ≤ denRoof)) := by
  obtain ⟨_,hp,hp',_,_⟩ := of_decide_eq_true h
  by_cases hd : d.u ≤ denRoof
  · have hs : 0 ≤ d.roof.u := sub_nonneg.mpr (by exact_mod_cast hd)
    apply mul_le_mul_of_nonneg_left _ hs
    have hh := Sea.flat_segment g (by omega : 0 < p) l
    simp only [flatUnits,decide_eq_true hd,ite_true,Nat.cast_mul,Nat.cast_add,Nat.cast_sub
      (show 1 ≤ p by omega),Nat.cast_one,Nat.cast_ofNat]
    exact hh
  have hs : d.roof.u ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hd))
  apply mul_le_mul_of_nonpos_left _ hs
  have hh := low_segment (g.xconvex 0) hp' l
  simp only [flatUnits,decide_eq_false hd,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]
  exact hh
theorem Pitch.flat_sum (h : d.good q p n = true) (g : Grid (mass q)) :
    d.roof.u*(4*series (p*n) (fun i => mass q i 0)) ≤ d.roof.u*d.flat q p n := by
  have hh := sum_le_sum (s:=range n) fun i _ => flat_segment h g (p*i)
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,total_segments] at hh
  rw [flat_eq,sumN_eq,Nat.cast_sum]
  exact hh
theorem Pitch.diag_segment (h : d.good q p n = true) (g : Grid (mass q)) (l : ℕ) :
    4*segment (fun i => mass q i (d.stop i)) l p ≤
      diagUnits q p l (if d.stop (l+p)=0 then 0 else d.stop l-1) (d.stop (l+p)-1) := by
  obtain ⟨ht,hp,_,_,_⟩ := of_decide_eq_true h
  have hl : d.stop (l+p)-1 ≤ if d.stop (l+p)=0 then 0 else d.stop l-1 := by
    have he := d.stop_anti (Nat.le_add_right l p)
    split <;> omega
  have hh := diagonal_segment (L:=d.stop) (l:=l) g (by omega : 0 < p) hl
    (fun k _ hk => chord ht l hk)
  rw [diagUnits]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 2 ≤ p by omega),Nat.cast_ofNat]
  exact hh
theorem Pitch.diag_sum (h : d.good q p n = true) (g : Grid (mass q)) :
    4*series (p*n) (fun i => mass q i (d.stop i)) ≤ d.diag q p n := by
  rw [diag,sumN_eq,Nat.cast_sum,← total_segments,Finset.mul_sum]
  exact sum_le_sum fun i _ => diag_segment h g (p*i)
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisMean -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem nat_sub_up (a b : ℕ) : (a:ℚ)-b ≤ ((a-b:ℕ):ℚ) := by
  rcases le_total a b with h|h
  · exact (sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)
  rw [Nat.cast_sub h]
theorem Pitch.mean_bound (h : d.good q p n = true) (g : Grid (mass q)) :
    4*mean (mass q) d.roof.value (p*n) ≤ d.units q p n := by
  have hm := (stable h).to_ledger (d.stops _) (placed h g)
  have hi := flat_sum h g
  have hj := mul_le_mul_of_nonneg_left (diag_sum h g)
    (show (0:ℚ) ≤ d.z*(d.y:ℚ) by positivity)
  rw [units_eq]
  apply le_trans _ (nat_sub_up _ _)
  refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℚ) ≤ 4)).trans ?_
  rw [ledger,first_mass,first_full,first_column]
  unfold wall
  simp only [roof,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hi ⊢
  linarith only [hi,hj]
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisLine -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
def Cue.origin (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  2*capE lo*((u.slope hi+u.α)*(r.y*88021+(r.x-r.y)*28892)+u.β*(r.y*u.B+28893))
def Cue.horiz (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  2*capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2)+2*u.β*r.y)
def Cue.vert (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  2*capE lo*((u.slope hi+u.α)*(2*r.x-r.y)+2*u.β)
def Cue.bend (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2-r.x)+u.β*(2*r.y-1))
theorem area_width {x y : ℕ} (hy : 0 < y) (hxy : y ≤ x) : y^2+x ≤ 2*x*y := by
  nlinarith only [Nat.mul_le_mul_right y hxy,Nat.mul_le_mul_left x hy]
theorem Cue.line (u : Cue) (lo hi a b i j τ : ℕ) (hy : 0 < r.y) (hxy : r.y ≤ r.x) :
    (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ =
      u.origin r lo hi + ((denRoof:ℚ)-u.horiz r lo hi)*i +
      ((denRoof:ℚ)-u.vert r lo hi)*j + 2*u.bend r lo hi*((τ:ℚ)-j) := by
  have h₀ := area_width hy hxy
  have h₁ : r.y^2 ≤ 2*r.x*r.y := by omega
  have h₂ : r.x ≤ 2*r.x*r.y-r.y^2 := by omega
  have h₃ : r.y ≤ 2*r.x := by omega
  have h₄ : 1 ≤ 2*r.y := by omega
  unfold origin horiz vert bend denRoof
  simp only [tangent,envelope,box,rat,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h₁,
    Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄,Nat.cast_sub hxy,Nat.cast_one,Nat.cast_ofNat]
  have hs : (scale12:ℚ) ≠ 0 := by norm_num [scale12]
  field_simp
  ring
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisRise -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
/- A vertical polynomial of degree τ has root multiplicity j ≤ τ.
The two nonnegative lengths j and τ-j pay the two slopes separately. -/
theorem pitch_rise (a b c z y i j τ : ℕ) (hj : j ≤ τ) :
    let v := max (denRoof-c) (2*z)
    let d : Pitch := ⟨a,b,v,1,0,y⟩
    (a:ℚ)+((denRoof:ℚ)-b)*i+((denRoof:ℚ)-c)*j+(2*(z:ℚ))*((τ:ℚ)-j)
       ≤ d.roof.value i τ := by
  intro v d
  have ha : (denRoof:ℚ)-c ≤ v :=
    (nat_sub_up _ _).trans (by exact_mod_cast (le_max_left (denRoof-c) (2*z)))
  have hb : 2*(z:ℚ) ≤ v := by exact_mod_cast (le_max_right (denRoof-c) (2*z))
  have hc : (j:ℚ) ≤ τ := by exact_mod_cast hj
  have htail : 0 ≤ d.roof.tail i τ := le_max_left ..
  have hv : ((denRoof:ℚ)-c)*j+2*(z:ℚ)*((τ:ℚ)-j) ≤ v*(τ:ℚ) := by
    linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℚ) j),
      mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hc)]
  change _ ≤ (a:ℚ)+((denRoof:ℚ)-b)*i+(v:ℚ)*τ+d.roof.tail i τ
  linarith only [hv,htail]
theorem Cue.rise (u : Cue) (lo hi a b i j τ : ℕ) (hj : j ≤ τ) (hy : 0 < r.y) (hxy : r.y ≤ r.x) :
    (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ ≤
      (u.pitch r lo hi).roof.value i τ := by
  rw [u.line lo hi a b i j τ hy hxy]
  exact pitch_rise (u.origin r lo hi) (u.horiz r lo hi) (u.vert r lo hi)
    (u.bend r lo hi) r.y i j τ hj
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisDensity -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
variable {d : Pitch} {q : Tray} {l p k n : ℕ}
theorem density_compare {A B c w : ℕ} (hl : 0 < lo) (ha : 0 < A) (hb : 0 < B)
    (hc : costCheck lo A B c w = true) :
    3*(c:ℚ) < 4*denRoof*88021*(w:ℚ)*density lo A B := by
  rw [costCheck_eq] at hc
  have hx := Nat.cast_lt (α:=ℚ) |>.mpr (of_decide_eq_true hc)
  push_cast at hx
  unfold density
  have hl' : 0 < (lo:ℚ) := by exact_mod_cast hl
  have ha' : 0 < (A:ℚ) := by exact_mod_cast ha
  have hb' : 0 < (B:ℚ) := by exact_mod_cast hb
  have hp : 0 < (band.start:ℚ) := by exact_mod_cast (show 0 < band.start by have := band.low;omega)
  field_simp
  linarith only [hx]
theorem density_mono {A B : ℕ} (_hl : 0 < lo) (ha : 0 < A) (hb : 0 < B)
    (_hh : lo ≤ h) (ha' : A ≤ a) (hb' : B ≤ b) : density lo A B ≤ density h a b := by
  unfold density
  gcongr
theorem denRoof_pos : 0 < (denRoof:ℚ) := by norm_num [denRoof,scale12]
theorem Pitch.deficit {a b : ℕ}
    (he : d.good q p n = true) (hg : Grid (mass q))
    (hl : 0 < lo) (ha : 0 < a) (hb : 0 < b)
    (hc : costCheck lo a b (d.units q p n) (wall q) = true)
    (htt : lo ≤ h) (ha' : a ≤ q.a*q.A) (hb' : b ≤ q.b*q.B) :
    mean (mass q) (fun i j => (3*h:ℚ)/denRoof*d.roof.value i j) (p*n) <
      density h (q.a*q.A) (q.b*q.B)*h*88021*wall q := by
  have hh := density_compare hl ha hb hc
  have hm := d.mean_bound he hg
  have ht := density_mono hl ha hb htt ha' hb'
  have hw := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (4:ℚ)*denRoof*88021*wall q by positivity)
  have hf : 3*mean (mass q) d.roof.value (p*n) <
      (denRoof:ℚ)*88021*wall q*density h (q.a*q.A) (q.b*q.B) := by
    linarith only [hh,hm,hw]
  rw [mean_mul,div_mul_eq_mul_div]
  apply (div_lt_iff₀ denRoof_pos).mpr
  linarith only [mul_lt_mul_of_pos_left hf (show 0 < (h:ℚ) by exact_mod_cast hl.trans_le htt)]
end Iris71.Geo.Radial.Sea
end
end

/- IrisRadialFilter -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
variable {m W : Form} {k : ℕ}
theorem Law.paid_step (p : Law F J N D G) (l : PlaneLaw P F d)
    (hu : U ≤ bin (tray F A B) 0 0)
    (hg : Grid (mass (tray F A B))) (hw : Monotone (W i))
    (ho : ∀ Q ∈ successive U F i, ¬F ∣ Q → (n+1:ℚ) ≤ W i ((vertical F Q).natDegree)) :
    6*((finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1))) ≤
      paid (mass (tray F A B)) W n i * planeA F * planeB F := by
  obtain ⟨k,hk,hg'⟩ : ∃ k, (k = 14447 ∨ (n+1:ℚ) ≤ W i k) ∧
      ∀ Q ∈ successive U F i, ¬F ∣ Q → k ≤ (vertical F Q).natDegree := by
    by_cases hx : ∃ k, (n+1:ℚ) ≤ W i k
    · exact ⟨Nat.find hx,Or.inr (Nat.find_spec hx),fun Q hQ hn => Nat.find_min' hx (ho Q hQ hn)⟩
    exact ⟨14447,Or.inl rfl,fun Q hQ hn => (hx ⟨_,ho Q hQ hn⟩).elim⟩
  let q := tray F A B
  have hh : 6*((finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1))) ≤
      6*(finrank Ω (bin q i k):ℚ)-6*(finrank Ω (bin q (i+1) k):ℚ) := by
    have h := Nat.cast_le (α:=ℚ) |>.mpr (p.success_rank l hu hg')
    rw [Nat.cast_add,Nat.cast_add] at h
    change _ ≤ 6*(finrank Ω (bin (tray F A B) i k):ℚ)-6*(finrank Ω (bin (tray F A B) (i+1) k):ℚ)
    linarith only [h]
  rw [mass_six,mass_six,← sub_mul,← sub_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (paid_le hg hw hk) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
theorem Law.paid_all (p : Law F J N D G) (l : PlaneLaw P F d)
    (hu : U ≤ bin (tray F A B) 0 0)
    (hg : Grid (mass (tray F A B))) (hw : ∀ i < k, Monotone (W i))
    (ht : mass (tray F A B) k 0 = 0)
    (ho : ∀ i < k, ∀ Q ∈ successive U F i, ¬F ∣ Q → (n+1:ℚ) ≤ W i ((vertical F Q).natDegree)) :
    6*(finrank Ω U:ℚ) ≤ (∑ i ∈ range k, paid (mass (tray F A B)) W n i) * planeA F * planeB F := by
  have hr := sum_le_sum (s:=range k) (fun i hi => Law.paid_step p l hu hg
    (hw i (mem_range.mp hi)) (ho i (mem_range.mp hi)))
  have h₁ := mass_six (tray F A B) k 0
  rw [ht,zero_mul,zero_mul] at h₁
  have hn := Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (success_le l hu k))
  have hz : (finrank Ω (successive U F k):ℚ) = 0 :=
    le_antisymm (by linarith only [h₁,hn]) (Nat.cast_nonneg _)
  let f (j : ℕ) := (finrank Ω (successive U F j):ℚ)
  have hb := sum_backward f 0 k
  have hzx27 : f k = 0 := hz
  have hf : f 0 = (finrank Ω U : ℚ) := by unfold f; rw [success_zero]
  simp only [zero_add,hzx27,hf,sub_zero] at hb
  rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_mul] at hr
  rw [← hb]
  exact hr
theorem Law.integrate (p : Law F J N D G) (l : PlaneLaw P F d)
    (ha : 0 < planeA F) (hb : 0 < planeB F) {V : ℕ → System}
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (hw : ∀ i < k, Monotone (W i)) (hw' : ∀ i < k, ∀ j, 0 ≤ W i j)
    (ht : mass (tray F A B) k 0 = 0)
    (ho : ∀ n, ∀ i < k, ∀ Q ∈ successive (V n) F i, ¬F ∣ Q →
      (n+1:ℚ) ≤ W i ((vertical F Q).natDegree)) (t : ℕ) :
    6*(∑ n ∈ range t, (finrank Ω (V n):ℚ)) ≤ mean (mass (tray F A B)) W k * planeA F * planeB F := by
  have hg := mass_grid (A:=A) (B:=B) l ha hb
  rw [Finset.mul_sum]
  refine (sum_le_sum (s:=range t) (fun n _ => Law.paid_all p l (hu n) hg hw ht (ho n))).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (payments hg hw') (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisVolume -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}
theorem layer_bin (ha : 0 < q.a*q.A) (hb : 0 < q.b*q.B) (n : ℕ) :
    liftSpace g s t h (q.a*q.A) (q.b*q.B) n ≤ bin q 0 0 := by
  intro Q hQ
  apply mem_bin.mpr
  intro e he
  have hb' := sections_le slots ![q.a*q.A-1,q.b*q.B-1] (marks5 g s t)
    (loadWeights (band.tip+h) (3*h)) (n+1) hQ
  rw [boxSpace,MvPolynomial.mem_restrictSupport_iff] at hb'
  obtain ⟨hx,hy,hs⟩ := hb' he
  have hs₀ : e 3 ≤ q.a*q.A-1 := hs 0
  have hs₁ : e 4 ≤ q.b*q.B-1 := hs 1
  simp only [allowed,Nat.mul_zero,Nat.add_zero]
  exact ⟨hx,hy,by omega,by omega⟩
def layerRank (g : Decoders) (s : K) (t : Finset K) (h : ℕ) (q : Tray) :=
  ∑ n ∈ range (Atlas71.Physical.Mixed.altitude 64474 88021 28892 (h+band.shift)), (finrank Ω (liftSpace g s t h (q.a*q.A) (q.b*q.B) n):ℚ)
theorem layer_lower (sp : SupplyPrice7101) (pk : Site g s t h) (hl : 910 ≤ h) (hh : h ≤ 5505)
    (ha : 0 < q.a*q.A) (ha' : q.a*q.A < p7000)
    (hb : 0 < q.b*q.B) (hb' : q.b*q.B < p7000) :
    density h (q.a*q.A) (q.b*q.B)*h*88021*wall q*q.a*q.b ≤ 6*layerRank g s t h q := by
  have he := sp pk hl hh ha ha' hb hb'
  change density h (q.a*q.A) (q.b*q.B)*(h*88021)*(((q.a*q.A:ℕ):ℚ)*((q.b*q.B:ℕ):ℚ)*15356474362984)
    ≤ layerRank g s t h q at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℚ) ≤ 6))
  unfold wall
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  ring
def load (d : Pitch) (h : ℕ) : Form := fun i j => (3*h:ℚ)/denRoof*d.roof.value i j
theorem Law.layer_upper (p : Law F J N D G) (l : PlaneLaw P F 1)
    (ha : 0 < planeA F) (hb : 0 < planeB F) (hA : 0 < A) (hB : 0 < B)
    (hd : d.good (tray F A B) u.step u.num = true)
    (hu : ∀ n i, ∀ Q ∈ successive (liftSpace g s t h (planeA F*A) (planeB F*B) n) F i,
       ¬ F ∣ Q → (n+1:ℚ) ≤ load d h i ((vertical F Q).natDegree)) :
    6*layerRank g s t h (tray F A B) ≤
      mean (mass (tray F A B)) (load d h) (u.step*u.num) * planeA F * planeB F := by
  have he := Pitch.stable hd
  have hh := Pitch.placed hd (mass_grid l ha hb)
  have hn : (0:ℚ) ≤ (3*h:ℚ)/denRoof := div_nonneg (by positivity) denRoof_pos.le
  exact Law.integrate p l ha hb (layer_bin (q:=tray F A B) (Nat.mul_pos ha hA) (Nat.mul_pos hb hB))
    (fun i _ j k hj => mul_le_mul_of_nonneg_left (he.mono i hj) hn)
    (fun i hi j => mul_nonneg hn (he.nonneg hi.le j))
    (hh.right _ 0 le_rfl) (fun n i _ => hu n i) (Atlas71.Physical.Mixed.altitude 64474 88021 28892 (h+band.shift))
end Iris71.Geo.Radial.Sea
end
end


set_option autoImplicit false
set_option linter.unusedSectionVars false
/- IrisAxisRegular -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}
theorem Cue.ceiling (u : Cue) (lo hi h i j τ a b : ℕ) (hj : j ≤ τ)
    (hy : 0 < r.y) (hxy : r.y ≤ r.x) :
    (3*h:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ ≤
      load (u.pitch r lo hi) h i τ := by
  rw [load,div_mul_eq_mul_div]
  apply (le_div_iff₀ denRoof_pos).mpr
  rw [mul_assoc,mul_comm _ (denRoof:ℚ)]
  exact mul_le_mul_of_nonneg_left (u.rise lo hi a b i j τ hj hy hxy) (by positivity)
theorem Cue.regular (op : OrderPrice) (sp : SupplyPrice7101) (pk : Site g s t h)
    (ht : Γ ⊆ t) (hl : lo ≤ h) (hh : h ≤ hi)
    (l : PlaneLaw P F 1) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hx : planeX F = r.x) (hy : planeY F = r.y)
    (hc : Covered r (planeA F) (planeB F)) (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (ok : u.test r lo hi = true) (he : Coherent u r lo hi) :
    (Γ.card:ℚ) ≤ (u.tangent lo hi).μ*p7000*planeB F := by
  by_contra! hbig
  obtain ⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩ := he
  obtain ⟨fit,ha',_⟩ := coh _ _ _ hc hl hh
  simp only [test_eq,Bool.and_eq_true] at ok
  obtain ⟨⟨_,hgood⟩,hcost⟩ := ok
  let q := tray F u.A u.B
  let d := u.pitch r lo hi
  have ha := h₂.trans_le hc.1
  have hb := h₃.trans_le hc.2.2.1
  have eq : q = u.box r (planeA F) (planeB F) := by simp only [q,box,tray,hx,hy]
  have hg : d.good q u.step u.num = true := eq.symm ▸
    (show d.good (u.box r (planeA F) (planeB F)) u.step u.num = true from hgood)
  have hv : costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q) = true := by
    rw [eq, d.units_box u r (planeA F) (planeB F) r.al r.bl]; exact hcost
  have hl' := h₀.trans hl
  have hh' := hh.trans h₁
  have hr := d.deficit hg (mass_grid l ha hb) (by omega : 0 < lo)
    (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB) hv hl
    (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
  have hw := layer_lower (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
  have ht' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hr
    (show 0 < (planeA F:ℚ) by exact_mod_cast ha)) (show 0 < (planeB F:ℚ) by exact_mod_cast hb)
  refine ht'.not_ge (hw.trans (Law.layer_upper p l ha hb hA hB hg ?_))
  intro n i Q hQ hd
  have fit' : Fits (u.tangent lo hi) (tray F u.A u.B) h := by change Fits _ q _;rw [eq];exact fit
  have hx' := op pk hl' hh' ht l gr p fit' hs hbig hQ hd
  change (n+1:ℚ) ≤ (3*h:ℚ)*envelope (u.tangent lo hi) q i _ _ at hx'
  rw [eq] at hx'
  exact hx'.trans (u.ceiling lo hi h i _ _ _ _ (p.root_degree hd) hy₀ hxy)
end Iris71.Geo.Radial.Sea
end
end

/- AtlasCueBounds71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
theorem scale_pos : 0 < (scale12:ℚ) := by norm_num [scale12]
theorem capL_pos (hi : ℕ) : 0 < rat scale12 (capL hi) :=
  div_pos (by unfold capL; positivity) scale_pos
theorem capL_bound (hh : h ≤ hi) :
    (9961+quoteHeight71 (h+band.shift):ℚ) ≤ rat scale12 (capL hi) * ((129/1000)*p7000) := by
  have hp : 0 < 129*p7000 := by decide
  have hm : quoteHeight71 (h+band.shift) ≤ finalQuote71 (hi+band.shift) := by
    apply (quoteMono71 (Nat.add_le_add_right hh band.shift)).trans
    unfold finalQuote71
    split
    · exact (quoteLe71 _).trans (by omega)
    exact le_rfl
  have hn : (9961+quoteHeight71 (h+band.shift))*1000*scale12 ≤ (129*p7000)*capL hi :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hm _))).trans
      (Nat.lt_mul_div_succ _ hp).le
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hn
  push_cast at ht
  unfold rat
  have hs := scale_pos
  field_simp
  norm_num [p7000]
  linarith only [ht]
theorem capE_bound (hl : 910 ≤ lo) (hm : lo ≤ h) :
    (band.tip+h:ℚ) ≤ rat scale12 (capE lo) * (3*h) := by
  have hp : 0 < 3*lo := by omega
  have hn : (band.tip+lo)*scale12 ≤ (3*lo)*capE lo := (Nat.lt_mul_div_succ _ hp).le
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hn
  push_cast at ht
  have hs := scale_pos
  have he : (lo:ℚ) ≤ h := by exact_mod_cast hm
  have hl₀ : (0:ℚ) < lo := by exact_mod_cast (show 0 < lo by omega)
  unfold rat
  field_simp
  apply le_of_mul_le_mul_left _ hl₀
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℚ) h),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) band.tip)) hs.le]
end Iris71.Geo.Radial.Sea
end
end

/- AtlasCueFit71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
theorem Cue.as_fit (hb : u.basic r lo hi = true) (hc : u.cubic hi = true)
    (hx : Covered r a b) (hl : lo ≤ h) (hh : h ≤ hi) :
    Fits (u.tangent lo hi) (u.box r a b) h := by
  obtain ⟨hlo,_,_,_,ha,hb,hA,hB,hu,_,hf,hs⟩ := of_decide_eq_true hb
  obtain ⟨hp,hsq,hline,hbase,hdisc,hpole⟩ := of_decide_eq_true hc
  obtain ⟨ha',ha'',hb',hb''⟩ := hx
  have hd := scale_pos
  have hm := Nat.cast_le (α:=ℚ) |>.mpr hp
  have h₂ := Nat.cast_le (α:=ℚ) |>.mpr hsq
  have h₁ := Nat.cast_le (α:=ℚ) |>.mpr hline
  have h₀ := Nat.cast_le (α:=ℚ) |>.mpr hbase
  have hdisc' := Nat.cast_le (α:=ℚ) |>.mpr hdisc
  have hpole' := Nat.cast_le (α:=ℚ) |>.mpr hpole
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hp] at hm h₂ h₁ h₀ hdisc' hpole'
  have hpos : 0 < rat scale12 (u.slope hi) := by
    exact capL_pos hi
  refine ⟨ha.trans_le ha',hb.trans_le hb',hA,hB,
    (Nat.mul_le_mul_right _ ha'').trans_lt hf,(Nat.mul_le_mul_right _ hb'').trans_lt hs,
    hpos,?_,capE_bound hlo hl,rat_nonneg ..,?_,rat_nonneg ..,rat_nonneg ..,
    ?_,?_,?_,?_,?_,?_⟩
  · exact capL_bound hh
  · exact div_pos (by exact_mod_cast hu : (0:ℚ) < u.β) hd
  · dsimp only [Cue.tangent,rat]
    field_simp
    linarith only [hm]
  · dsimp only [Cue.tangent,rat]
    have hpp : 0 < (p7000:ℚ) := by norm_num [p7000]
    field_simp
    rw [show (p7000:ℚ) = 2130706433 by norm_num [p7000]]
    linarith only [h₂]
  · dsimp only [Cue.tangent,rat]
    field_simp
    linarith only [h₁]
  · dsimp only [Cue.tangent,rat]
    field_simp
    linarith only [h₀]
  · dsimp only [Cue.tangent,rat]
    field_simp
    linarith only [hdisc']
  · dsimp only [Cue.tangent,rat]
    have hpp : 0 < (p7000:ℚ) := by norm_num [p7000]
    field_simp
    rw [show (p7000:ℚ) = 2130706433 by norm_num [p7000]]
    linarith only [hpole']
end Iris71.Geo.Radial.Sea
end
end

/- AtlasCueFee71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
theorem scaled_fee {S L d k m n : ℕ} (h : L*d < S)
    (ht : ((4*S^2+5*S*(S-L*d))*d+(S-L*d)^2)*k + (d+m)*(S-L*d)^2 ≤
      n*10000000*(S-L*d)^2) :
    rat S L*d < 1 ∧
    (m:ℚ)+((cost (rat S L*d)*d+1)*k+d) ≤ Dual.val n*Census.scale := by
  have hs : 0 < (S:ℚ) := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have hl : (L:ℚ)*d < S := by exact_mod_cast h
  have hv := sub_pos.mpr hl
  have hr : 1-rat S L*d = (S-L*(d:ℚ))/S := by unfold rat;field_simp
  have hc : cost (rat S L*d)*(S-L*(d:ℚ))^2 ≤ 4*(S:ℚ)^2+5*S*(S-L*(d:ℚ)) := by
    have hi : 0 ≤ rat S L*d := mul_nonneg (rat_nonneg ..) (Nat.cast_nonneg _)
    have hj : rat S L*d < 1 := sub_pos.mp (hr.symm ▸ (div_pos hv hs))
    have hk := cost_legacy hi hj
    rw [hr] at hk
    field_simp at hk
    linarith only [hk]
  have ht' := Nat.cast_le (α:=ℚ) |>.mpr ht
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h.le,Nat.cast_ofNat] at ht'
  have hn : Dual.val n*Census.scale = (n:ℚ)*10000000 := by
    unfold Dual.val Dual.unit rat Census.scale
    push_cast
    ring
  refine ⟨sub_pos.mp (hr.symm ▸ (div_pos hv hs)),?_⟩
  rw [hn]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
  linarith only [ht',mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) d)) (Nat.cast_nonneg (α:=ℚ) k)]
end Iris71.Geo.Radial.Sea
end
end

/- AtlasCueCoherent71 -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
theorem coherent (h : u.pre r lo hi = true) : Coherent u r lo hi := by
  simp only [Cue.pre,Bool.and_eq_true] at h
  obtain ⟨⟨hd,hc⟩,hf⟩ := h
  obtain ⟨hl,hh,hy,hxy,ha,hb,hA,hB,_,hs,_,_⟩ := of_decide_eq_true hd
  refine ⟨hl,hh,hy,hxy,ha,hb,hA,hB,?_⟩
  intro a b h h₁ h₂ h₃
  have fit := Cue.as_fit hd hc h₁ h₂ h₃
  obtain ⟨_,ha',_,hb'⟩ := h₁
  have hU : u.A ≤ r.y*u.A+28892+(2*r.y-1)*14446 :=
    (Nat.le_mul_of_pos_left _ hy).trans (by omega)
  refine ⟨fit,(Nat.mul_le_mul_left a hU).trans_lt fit.first,
    (Nat.mul_le_mul_left _ ha').trans_lt hs,?_⟩
  obtain ⟨hc₀,hcost⟩ := of_decide_eq_true hf
  obtain ⟨hr,ht⟩ := scaled_fee hc₀ hcost
  have hm : (u.μ:ℚ)*p7000*b ≤ ↑(u.μ*p7000*r.bh) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb') (by positivity)
  have hk : (badHeight r.y a b:ℚ) ≤ badHeight r.y r.ah r.bh :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add ha' (Nat.mul_le_mul_left _ hb')))
  have hu := cost_pos hr
  refine ⟨hr,le_trans (add_le_add hm (add_le_add (mul_le_mul_of_nonneg_left hk ?_) le_rfl)) ht⟩
  exact add_nonneg (mul_nonneg hu.le (Nat.cast_nonneg _)) zero_le_one
end Iris71.Geo.Radial.Sea
end
end

/- IrisAxisTicketProof -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}
theorem Cue.valid (op : OrderPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : u.test r lo hi = true) : r.validSea lo hi := by
  intro P F H g s t Γ h N pk hl hh ht hz l gr light hx hy ha ha' hb hb' _ _ hn _ _
  have hpre := ok
  simp only [Cue.test_eq,Bool.and_eq_true] at hpre
  have he := coherent hpre.1.1
  have hc : Covered r (planeA F) (planeB F) := ⟨ha,ha',hb,hb'⟩
  obtain ⟨G,p⟩ := make_law l gr (he.2.2.1.trans_eq hy.symm)
  let test (z : K) : Prop := Regular F (jetH H) (botH H) (point g s z)
  let reg := Γ.filter test
  let bad := Γ.filter fun z => ¬test z
  have hr : reg ⊆ Γ := Finset.filter_subset ..
  have hb₁ : bad ⊆ Γ := Finset.filter_subset ..
  have hh₀ := regular op sp pk (hr.trans ht) hl hh l gr p hx hy hc
    (fun z h => (mem_filter.mp h).2) ok he
  obtain ⟨lo₀,hi₀,_,_,_,_,_,_,he'⟩ := he
  obtain ⟨fit,_,hsa,hd,hpay⟩ := he' _ _ _ hc hl hh
  rw [← hy] at hsa
  rw [← hx,← hy] at hd hpay
  have hh₁ := bp pk (lo₀.trans hl) (hh.trans hi₀) (hb₁.trans ht) l gr p light
    (fun z h => hz z (hb₁ h)) (fun z h => (mem_filter.mp h).2) hsa (capL_bound hh) hd
  have hm : (reg.card:ℚ)+bad.card = Γ.card := by exact_mod_cast card_filter_add_card_filter_not test
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < Census.scale by norm_num [Census.scale])
  exact hn.trans (hm.symm.trans_le ((add_le_add hh₀ hh₁).trans hpay))
theorem easy_scale {N : ℚ} {k : ℕ} (h : N*Census.scale ≤ k) (hr : k ≤ r.rate*10000000) :
    N ≤ Dual.val r.rate := by
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hr
  norm_num [Census.scale,Dual.val,Dual.unit,rat] at h ht ⊢
  linarith only [h,ht]
theorem easy_valid (h : easyCheck lo r = true) : r.validSea lo hi := by
  intro P F H g s t Γ h₁ N _ _ _ _ _ _ _ _ hx hy _ _ _ hb _ hn hm h₄ h₃
  simp only [easyCheck,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|⟨h₁,h₂,h₃',hc⟩)|⟨h₁,h₂,hc⟩
  · apply hn.trans
    unfold Dual.val Dual.unit rat
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast h
  · exact easy_scale hm ((h₄ (hx.trans h₁) (hy.trans h₂) (hb.trans h₃')).trans
      ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _)).trans hc))
  have h' := h₃ (h₁.trans_eq hy.symm) (by rwa [hx,hy])
  rw [hx,hy] at h'
  exact easy_scale hm (h'.trans ((small_mono _ _ _ hb).trans hc))
end Iris71.Geo.Radial.Sea
end
end


/- Filter the two final coordinate degrees jointly.  In the normal coefficient
of order j only vertical coefficients numbered j and above can contribute. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Gauss
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {a b u w : K} {f g : K[X]} {i j n : ℕ}

theorem trim_high (hf : ∀ k, j ≤ k → ((Polynomial.X-C u)^j*g).coeff k ∈ V)
    (hn : g.natDegree ≤ n) (hb : b ∈ V) (hb' : b*u ∈ V) :
    b^n*g.eval u ∈ V := by
  let p := (Polynomial.X-C u)^j*g
  have hh : Within V ((Polynomial.X-C u)^0*hasseDeriv j p) := by
    rw [pow_zero,one_mul]
    intro k
    rw [hasseDeriv_coeff]
    exact mul_mem (natCast_mem V _) (hf _ (Nat.le_add_left _ _))
  have hd : (hasseDeriv j p).natDegree ≤ 0+n := by
    refine (natDegree_hasseDeriv_le p j).trans ?_
    have hz : p.natDegree ≤ j+n := by
      exact (natDegree_mul_le).trans (Nat.add_le_add (by rw [natDegree_pow,natDegree_X_sub_C,mul_one]) hn)
    omega
  have hv := trim hh hd hb hb'
  have he : (hasseDeriv j p).eval u = g.eval u := by
    rw [← taylor_coeff]
    unfold p
    rw [taylor_mul,taylor_pow,taylor_X_sub_C,show j = 0+j by omega]
    simpa only [zero_add,coeff_zero_eq_eval_zero,taylor_eval,zero_add] using
      coeff_X_pow_mul (taylor u g) j 0
  rwa [he] at hv

theorem shrink_high (ha : a ≠ 0)
    (hf : ∀ k, j ≤ k → (C w*shrink a ((Polynomial.X-C u)^j*g)).coeff k ∈ V)
    (hn : g.natDegree ≤ n) (hb : b ∈ V) (hb' : b*(a*u) ∈ V) :
    b^n*(w*a⁻¹^j*g.eval u) ∈ V := by
  let r := C (w*a⁻¹^j)*shrink a g
  have hr : r.natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans ((shrink_natDegree a g).trans hn)
  have he : ∀ k, j ≤ k → ((Polynomial.X-C (a*u))^j*r).coeff k ∈ V := by
    rw [map_mul,map_pow,shrink_linear ha,mul_pow,←C_pow] at hf
    unfold r
    rw [map_mul C w (a⁻¹^j),show (Polynomial.X-C (a*u))^j*
      (C w * C (a⁻¹^j) * shrink a g) = C w *
      (C (a⁻¹^j)*(Polynomial.X-C (a*u))^j*shrink a g) from by ring]
    exact hf
  have hx := trim_high he hr hb hb'
  unfold r at hx
  rwa [eval_mul,eval_C,shrink_eval ha] at hx
end Iris71.Gauss
end
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71.Multi Gauss
open Polynomial (C)
open scoped Classical
variable {F Q : R} {d w a b i j : ℕ}
def Higher (F : R) (d w a b j : ℕ) : Prop :=
  ∀ e ∈ F.support, j ≤ e 2 → e 0 + e 1 + e 2 ≤ d ∧ e 1 + 2*e 2 ≤ w ∧ e 3 ≤ a ∧ e 4 ≤ b
theorem Higher.unpackW (h : Higher F d w a b j) (hi : j ≤ i) :
    Dims ((unpack 2 F).coeff i) (d-i) (w-2*i) a b := by
  intro e he
  obtain ⟨g,hg,rfl,rfl⟩ := unpack_support he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h g hg hi
  simp only [Finsupp.erase_same,Finsupp.erase_ne (by decide : (0 : Fin 5) ≠ 2),
    Finsupp.erase_ne (by decide : (1 : Fin 5) ≠ 2),Finsupp.erase_ne (by decide : (3 : Fin 5) ≠ 2),
    Finsupp.erase_ne (by decide : (4 : Fin 5) ≠ 2)]
  exact ⟨by omega,by omega,h₃,h₄⟩

variable {L : Type} [Field L] [Algebra Ω L] {χ : Scalar →ₐ[Ω] L} {V : ValuationSubring L}
variable {α : Fin 3 → L} {q : L} {τ : Root F →ₐ[Ω] L}
theorem Higher.scale (h : Higher Q d w a b j) (hc : Scale χ V α)
    (ht : ∀ c, τ (AdjoinRoot.of (plane F) c) = χ c)
    (hq : Normal V (α 0*τ (AdjoinRoot.root (plane F))) q) :
    ∀ i, j ≤ i → (C (Gauss.cost α a b d * q^w) *
      shrink (α 0*q^2) ((vertical F Q).map τ.toRingHom)).coeff i ∈ V := by
  intro i hi
  rw [Polynomial.coeff_C_mul,shrink_coeff,Polynomial.coeff_map,vertical_coeff]
  by_cases he : (unpack 2 Q).coeff i = 0
  · rw [he,map_zero,map_zero,zero_mul,mul_zero];exact V.zero_mem
  obtain ⟨e,he'⟩ := MvPolynomial.support_nonempty.mpr he
  obtain ⟨g,hg,hgi,_⟩ := unpack_support he'
  obtain ⟨h₀,h₁,_⟩ := h g hg (by omega)
  rw [mul_comm (τ.toRingHom _),←mul_assoc,
    rescale_cost (hc.nonzero 0) hq.nonzero (by omega) (by omega)]
  exact (h.unpackW hi).atRoot hc ht hq

variable {G : Root F} {Q' : Polynomial (Root F)} {D N : R} {x y r A B : ℕ}
theorem Balance.cap_high (p : Balance F N D x y a b G) (h : Higher Q d w A B j)
    (hf : vertical F Q = (Polynomial.X-C G)^j*Q') (hi : j ≤ d) (hj : 2*j ≤ w)
    (hn : Q'.natDegree ≤ r) :
    RootCap (plane F) (residue F D ^ r * Q'.eval G)
      (A+a*r) (B+b*r) (d-j+(x-1)*r) (w-2*j+(y-1)*r) := by
  intro L _ _ χ V α hc τ ht q hq
  have hb := p.bottom.atRoot hc ht hq
  have hb' : (Gauss.cost α a b (x-1)*q^(y-1)*τ (residue F D)) *
      ((α 0*q^2)*τ G) ∈ V := by
    rw [scale_shift (p.positive.trans_le p.ordered) p.positive,←map_mul,p.equation,
      map_neg,mul_neg]
    exact neg_mem (p.top.atRoot hc ht hq)
  have he := h.scale hc ht hq
  rw [hf,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C] at he
  have hu := shrink_high (mul_ne_zero (hc.nonzero 0) (pow_ne_zero _ hq.nonzero))
    he (Polynomial.natDegree_map_le.trans hn) hb hb'
  rw [rescale_cost (hc.nonzero 0) hq.nonzero hi hj,
    Polynomial.eval_map_apply,scale_balance] at hu
  rw [map_mul,map_pow]
  exact hu

open MvPolynomial Koala73.Geometry Atlas71.Physical
variable {J : R} {k m n s u : ℕ}
theorem Law.high_sweep (p : Law F J N D G) (h : Dims Q d w A B)
    {Q₀ : R} {b : ℕ} (hh : Higher Q₀ d w A b j) (heq : vertical F Q₀ = vertical F Q) (hn : ¬F ∣ Q)
    (hsmall : w / 2 < p7000)
    (hj : (vertical F Q).rootMultiplicity G = j) (hu : s ≤ u)
    (hm : s*(i+j)+u*(m-1) < n) :
    ∃ f : MvPolynomial (Fin 3) Ω, f ≠ 0 ∧
      (∀ l, degreeOf l f ≤ verticalLimits (planeX F) (planeY F) (planeA F) (planeB F) d w A b j (vertical F Q).natDegree l) ∧
      ∀ z, Regular F J D z → WOrd (loadWeights u s) z (F^i*Q) n →
        f ∈ thick (basePoint z) m := by
  let _ : Fact (Irreducible (plane F)) := ⟨p.irred⟩
  have hv : vertical F Q ≠ 0 := fun h => hn (vertical_dvd p.prime p.free p.balance.positive h)
  have hd : degreeOf 2 Q ≤ d := MvPolynomial.degreeOf_le_iff.mpr fun e he => by
    have := (h e he).1
    omega
  have hk : (vertical F Q).natDegree ≤ min (w/2) d :=
    Polynomial.natDegree_map_le.trans ((unpack_degree 2 Q).trans (le_min h.bound hd))
  obtain ⟨q,hq,he,hq'⟩ := normal_coeff hv (le_refl _) hj
  have hr := Balance.cap_high p.balance hh (heq.trans hq) (by omega) (by omega)
    (show q.natDegree ≤ ((vertical F Q).natDegree-j) by omega)
  have hc := sweep_bound p.irred.ne_zero (plane_degree p.free) p.balance.ordered (plane_cap p.free) hr
  obtain ⟨f,hf,hd,ho⟩ := hc.eliminate (sweep_ne _ p.irred
    (mul_ne_zero (pow_ne_zero _ p.bottom_ne) he))
  refine ⟨f,hf,hd,?_⟩
  intro z hz hl
  exact ho _ _ (sweep_order p.irred.ne_zero (plane_cap p.free) hr
    (p.visit hz h.bound hq (by omega) (factorial_ne (by omega))
      (hz.order p.prime.ne_zero hu hl hm _) _))

end Iris71.Geo.Radial.Sea
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise

/-- Linear filtration in the vertical and final variables. -/
structure Tilt where
  v : ℕ
  s : ℕ
  c : ℚ
  h : ℚ
  scale : ℚ

namespace Tilt
variable {P : Ideal R} {d A B i j n k : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System} {w : Tilt} {x : ℚ}

def key (w : Tilt) (e : Vector5) := w.v*e 2 + w.s*e 4
def pay (w : Tilt) (i : ℕ) (e : Vector5) := w.c+w.h*i+w.scale*w.key e
def sublevel (w : Tilt) (q : Tray) (i : ℕ) (r : ℚ) : System :=
  restrictSupport Ω {e | allowed q i 0 e ∧ w.pay i e < r}

theorem mem_sublevel {r : ℚ} :
    Q ∈ w.sublevel q i r ↔ Q ∈ bin q i 0 ∧ ∀ e ∈ Q.support, w.pay i e < r := by
  rw [sublevel,mem_restrictSupport_iff,mem_bin]
  exact ⟨fun h => ⟨fun _ he => (h he).1, fun _ he => (h he).2⟩,fun h _ he => ⟨h.1 _ he,h.2 _ he⟩⟩
theorem sublevel_le (w : Tilt) (q : Tray) (i : ℕ) (r : ℚ) :
    w.sublevel q i r ≤ bin q i 0 := fun _ h => (mem_sublevel.mp h).1
instance (w : Tilt) (q : Tray) (i : ℕ) (r : ℚ) : Module.Finite Ω (w.sublevel q i r) :=
  Submodule.finiteDimensional_of_le (w.sublevel_le q i r)
theorem key_add (w : Tilt) (a b : Vector5) : w.key (a+b) = w.key a + w.key b := by
  simp only [key,Finsupp.add_apply];ring

theorem mul_sublevel (l : PlaneLaw P F d) (sc : 0 ≤ w.scale)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x) {r : ℚ} :
    F*Q ∈ w.sublevel (tray F A B) i r →
      Q ∈ w.sublevel (tray F A B) (i+1) (r+x) := by
  intro h
  rw [mem_sublevel] at h ⊢
  refine ⟨(mul_bin l).mp h.1,?_⟩
  intro e he
  have hQ := support_nonempty.mp (show Q.support.Nonempty from ⟨e,he⟩)
  have hu : w.s*planeB F ≤ F.support.sup w.key := by
    obtain ⟨a,ha,heq⟩ := exists_mem_eq_sup _ (support_nonempty.mpr l.prime.ne_zero) (fun e : Vector5 => e 4)
    unfold planeB
    rw [degreeOf_eq_sup,heq]
    exact (Nat.le_add_left _ _).trans (le_sup (f:=w.key) ha)
  obtain ⟨a,ha,heq⟩ := exists_mem_eq_sup _ (support_nonempty.mpr (mul_ne_zero l.prime.ne_zero hQ)) w.key
  rw [sup_weight_mul_field _ w.key_add l.prime.ne_zero hQ] at heq
  have h₂ : w.s*planeB F+w.key e ≤ w.key a :=
    (Nat.add_le_add hu (le_sup he)).trans_eq heq
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr h₂) sc
  have hx := h.2 a ha
  unfold pay at hx ⊢
  rw [Nat.cast_add] at h₃
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hs,hx,h₃]

def excludes (w : Tilt) (F : R) (U : System) (q : Tray) (i n : ℕ) :=
  ∀ Q ∈ successive U F i, ¬ F ∣ Q →
    ∀ Q₀ ∈ bin q i 0, vertical F Q₀ = vertical F Q →
      ∃ e ∈ Q₀.support, (n+1:ℚ) ≤ w.pay i e

theorem rank_step (l : PlaneLaw P F d) (sc : 0 ≤ w.scale)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x)
    (hu : U ≤ bin (tray F A B) 0 0)
    (ho : w.excludes F U (tray F A B) i n) :
    finrank Ω (successive U F i) + finrank Ω (w.sublevel (tray F A B) i (n+1)) +
        finrank Ω (bin (tray F A B) (i+1) 0) ≤
      finrank Ω (successive U F (i+1)) + finrank Ω (bin (tray F A B) i 0) +
        finrank Ω (w.sublevel (tray F A B) (i+1) (n+1+x)) := by
  let q := tray F A B
  let T := w.sublevel q i (n+1)
  let V := bin q (i+1) 0
  let L := T ⊔ times F V
  have hu₀ := Submodule.finiteDimensional_of_le (success_le l hu i)
  have hu₁ := Submodule.finiteDimensional_of_le (success_le l hu (i+1))
  have a : L ⊔ successive U F i ≤ bin q i 0 := by
    refine sup_le (sup_le (sublevel_le ..) ?_) (success_le l hu i)
    rintro _ ⟨Q,hQ,rfl⟩
    exact (mul_bin l).mpr hQ
  have b : L ⊓ successive U F i ≤ times F (successive U F (i+1)) := by
    rintro Q ⟨h,hQ⟩
    by_cases hd : F ∣ Q
    · obtain ⟨Z₀,rfl⟩ := hd
      exact ⟨_,success_step.mpr hQ,rfl⟩
    obtain ⟨Z₀,hZ,_,⟨Y₀,_,rfl⟩,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨hz,hh⟩ := mem_sublevel.mp hZ
    have hf : vertical F F = 0 := by
      have hr : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
      rw [vertical_free F l.free,hr,map_zero]
    have heq : vertical F Z₀ = vertical F Q := by
      change Z₀+F*Y₀=Q at he
      rw [←he,map_add,map_mul,hf,zero_mul,add_zero]
    obtain ⟨e,he',hv⟩ := ho _ hQ hd _ hz heq
    exact ((hh e he').not_ge hv).elim
  have c : T ⊓ times F V ≤ times F (w.sublevel q (i+1) (n+1+x)) := by
    rintro _ ⟨h,R',_,rfl⟩
    exact ⟨_,mul_sublevel l sc hs h,rfl⟩
  have ha := Submodule.finrank_mono a
  have hb := Submodule.finrank_mono b
  have hc := Submodule.finrank_mono c
  have hd := Submodule.finrank_sup_add_finrank_inf_eq L (successive U F i)
  have he := Submodule.finrank_sup_add_finrank_inf_eq T (times F V)
  rw [rank_times l.prime.ne_zero] at hb hc he
  dsimp only [L,T,V,q] at *
  omega
end Tilt
end Iris71.Geo.Radial.Sea
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System} {w : Tilt} {x : ℚ}

abbrev Slice (q : Tray) (i : ℕ) := ↥({e | allowed q i 0 e} : Set Vector5)
instance sliceFintype (q : Tray) (i : ℕ) : Fintype (Slice q i) :=
  Fintype.ofEquiv _ (shelfEquiv q i 0).symm

theorem slice_card (q : Tray) (i : ℕ) :
    Fintype.card (Slice q i) = finrank Ω (bin q i 0) := by
  rw [bin,finrank_eq_card_basis (basisRestrictSupport Ω _)]

def hits (w : Tilt) (q : Tray) (i : ℕ) (s : ℚ) :=
  ∑ a : Slice q i, if s ≤ w.pay i a.val then (1:ℚ) else 0

theorem hits_eq (w : Tilt) (q : Tray) (i : ℕ) (s : ℚ) :
    w.hits q i s = (finrank Ω (bin q i 0):ℚ) - finrank Ω (w.sublevel q i s) := by
  let u := fun e : Vector5 => allowed q i 0 e
  let v := fun e : Vector5 => w.pay i e < s
  let e : {a : Slice q i // v a.val} ≃ {a // u a ∧ v a} := Equiv.subtypeSubtypeEquivSubtypeInter u v
  let inst : Fintype {a // u a ∧ v a} := Fintype.ofEquiv {a : Slice q i // v a.val} e
  have hc : finrank Ω (w.sublevel q i s) = Fintype.card {a : Slice q i // v a.val} := by
    rw [sublevel,finrank_eq_card_basis (basisRestrictSupport Ω _)]
    exact Fintype.card_congr e.symm
  rw [hits,←slice_card,hc,Fintype.card_subtype (fun a : Slice q i => v a.val)]
  rw [eq_sub_iff_add_eq]
  have he : ((univ.filter fun a : Slice q i => v a.val).card:ℚ) =
      ∑ a : Slice q i, if v a.val then (1:ℚ) else 0 := by rw [sum_boole]
  rw [he,←sum_add_distrib]
  have h : ∀ a : Slice q i, (if s ≤ w.pay i a.val then (1:ℚ) else 0) +
      (if v a.val then 1 else 0) = 1 := by
    intro a
    dsimp only [v]
    split <;> split <;> linarith
  simp_rw [h]
  simp

theorem integer_steps (t : ℕ) (s : ℚ) :
    (∑ n ∈ range t, if (n+1:ℚ) ≤ s then (1:ℚ) else 0) = (min t ⌊s⌋₊:ℕ) := by
  have h : (range t).filter (fun n : ℕ => (n+1:ℚ) ≤ s) = range (min t ⌊s⌋₊) := by
    ext n
    simp only [mem_filter,mem_range,lt_min_iff]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hn;exact Nat.le_floor (by push_cast;exact hn)
    intro hn
    have hs : 0 ≤ s := by
      by_contra! he
      rw [Nat.floor_of_nonpos he.le] at hn
      omega
    have hn' : n+1 ≤ ⌊s⌋₊ := hn
    exact le_trans (by exact_mod_cast hn' : (n+1:ℚ) ≤ ⌊s⌋₊) (Nat.floor_le hs)
  rw [sum_boole,h,card_range]

theorem rise (r x : ℚ) (t : ℕ) (hx : 0 ≤ x) :
    ((min t ⌊r⌋₊:ℕ):ℚ) - (min t ⌊r-x⌋₊:ℕ) ≤ x+1 := by
  by_cases hr : r ≤ 0
  · rw [Nat.floor_of_nonpos hr,_root_.min_zero,Nat.cast_zero]
    linarith [Nat.cast_nonneg (α:=ℚ) (min t ⌊r-x⌋₊)]
  have ha := Nat.floor_le (lt_of_not_ge hr).le
  have hb := Nat.lt_floor_add_one (r-x)
  simp only [Nat.cast_min]
  rw [sub_le_iff_le_add]
  by_cases h : (t:ℚ) ≤ ⌊r-x⌋₊
  · rw [min_eq_left h]
    linarith [min_le_left (t:ℚ) (⌊r⌋₊:ℚ)]
  rw [min_eq_right (le_of_not_ge h)]
  linarith [min_le_right (t:ℚ) (⌊r⌋₊:ℚ)]

theorem hits_diff (w : Tilt) (q : Tray) (i t : ℕ) (hx : 0 ≤ x) :
    (∑ n ∈ range t, (w.hits q i (n+1)-w.hits q i (n+1+x))) ≤
      (x+1)*finrank Ω (bin q i 0) := by
  have hh := sum_le_sum (s:=univ) (fun a (_:a ∈ (@univ (Slice q i) _)) => rise (w.pay i a.val) x t hx)
  rw [sum_const,card_univ,nsmul_eq_mul,slice_card,mul_comm] at hh
  have hm (a b : ℚ) : a+x ≤ b ↔ a ≤ b-x := by constructor <;> intro <;> linarith
  simp only [hits,←sum_sub_distrib,hm]
  rw [sum_comm]
  simp_rw [sum_sub_distrib,integer_steps]
  rwa [sum_sub_distrib] at hh

theorem hits_first (w : Tilt) (q : Tray) (t : ℕ) (hc : 0 ≤ w.c) (hs : 0 ≤ w.scale) :
    (∑ n ∈ range t, w.hits q 0 (n+1)) ≤ ∑ a : Slice q 0, w.pay 0 a.val := by
  unfold hits
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [integer_steps,Nat.cast_min]
  exact min_le_of_right_le (Nat.floor_le (by unfold pay;rw [Nat.cast_zero,mul_zero,add_zero];positivity))
theorem one_layer (l : PlaneLaw P F d) (sc : 0 ≤ w.scale)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x)
    (hu : U ≤ bin (tray F A B) 0 0)
    (ho : ∀ i < k, w.excludes F U (tray F A B) i n)
    (hk : mass (tray F A B) k 0 = 0) :
    (finrank Ω U:ℚ) ≤ w.hits (tray F A B) 0 (n+1) +
    ∑ i ∈ range k, (w.hits (tray F A B) (i+1) (n+1)-w.hits (tray F A B) (i+1) (n+1+x)) := by
  let q := tray F A B
  let f (i : ℕ) := (finrank Ω (successive U F i):ℚ) - w.hits q i (n+1)
  have hstep (i : ℕ) (hi : i ∈ range k) :
      f i - f (i+1) ≤ w.hits q (i+1) (n+1) - w.hits q (i+1) (n+1+x) := by
    have h := Nat.cast_le (α:=ℚ) |>.mpr (rank_step l sc hs hu (ho i (mem_range.mp hi)))
    simp only [Nat.cast_add] at h
    simp only [f,hits_eq,q]
    linarith only [h]
  have he := sum_le_sum hstep
  have hb := sum_backward f 0 k
  simp only [zero_add] at hb
  rw [hb] at he
  have hz := mass_six q k 0
  have hk' : mass q k 0 = 0 := hk
  rw [hk',zero_mul,zero_mul] at hz
  have hl : f k ≤ 0 := by
    have h₀ := Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (success_le l hu k))
    have h₁ : 0 ≤ w.hits q k (n+1) := by
      unfold hits
      apply sum_nonneg; intro a _;split <;> norm_num
    unfold f
    dsimp only [q] at *
    linarith only [hz,h₀,h₁]
  have h0 : f 0 = (finrank Ω U:ℚ) - w.hits q 0 (n+1) := by unfold f;rw [success_zero]
  rw [h0] at he
  dsimp only [q] at *
  linarith only [he,hl]

theorem tally (l : PlaneLaw P F d) (sc : 0 ≤ w.scale) (hc : 0 ≤ w.c)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x) (hx : 0 ≤ x) {V : ℕ → System}
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < k, w.excludes F (V n) (tray F A B) i n)
    (hk : mass (tray F A B) k 0 = 0) (t : ℕ) :
    (∑ n ∈ range t, (finrank Ω (V n):ℚ)) ≤
      (∑ a : Slice (tray F A B) 0, w.pay 0 a.val) +
      (x+1)*series k (fun j => (finrank Ω (bin (tray F A B) j 0):ℚ)) := by
  have hf := sum_le_sum (s:=range t) fun n _ => one_layer l sc hs (hu n) (ho n) hk
  rw [sum_add_distrib] at hf
  refine hf.trans (add_le_add (hits_first w _ t hc sc) ?_)
  rw [sum_comm,series,mul_sum]
  exact sum_le_sum fun i _ => hits_diff w _ (i+1) t hx
end Tilt
end Iris71.Geo.Radial.Sea
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System} {w : Tilt} {x : ℚ}

private def bar : Tilt := ⟨1,0,0,0,1⟩

theorem high_card (q : Tray) (j : ℕ) :
    (∑ a : Slice q 0, if j ≤ a.val 2 then (1:ℚ) else 0) = (finrank Ω (bin q 0 j):ℚ) := by
  have he : bar.sublevel q 0 j = fringe q 0 j := by
    apply Submodule.ext
    intro Q
    rw [mem_sublevel,fringe,Submodule.mem_inf,mem_restrictSupport_iff]
    simp only [pay,bar,key,zero_mul,one_mul,add_zero,zero_add,Nat.cast_lt]
    exact ⟨fun h => ⟨h.1,fun _ he => h.2 _ he⟩,fun h => ⟨h.1,fun _ he => h.2 he⟩⟩
  have hh := hits_eq bar q 0 j
  rw [he] at hh
  simp only [hits,pay,key,bar,zero_mul,one_mul,add_zero,zero_add,Nat.cast_le] at hh
  rw [hh]
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (fringe q 0 j)
    (times (MvPolynomial.X 2 ^ j) (bin q 0 j))
  have hx : (MvPolynomial.X 2 : R)^j ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [split_jet,cut_disjoint,finrank_bot,add_zero,rank_times hx] at hr
  rw [hr,Nat.cast_add]
  ring

theorem vertical_sum (q : Tray) :
    6*(∑ a : Slice q 0, (a.val 2:ℚ)) = (column q.A q.B 0:ℚ)*q.a*q.b := by
  rw [←first_full,series,Finset.sum_mul,Finset.sum_mul]
  simp_rw [←mass_six,←high_card]
  rw [←Finset.mul_sum,sum_comm (s:=range 14447)]
  refine congrArg (fun z : ℚ => 6*z) ?_
  apply sum_congr rfl
  intro a _
  have hu : allowed q 0 0 a.val := a.property
  have hl : a.val 2 ≤ 14447 := by unfold allowed at hu; omega
  have he : (range 14447).filter (fun j : ℕ => j+1 ≤ a.val 2) = range (a.val 2) := by
    ext j; simp only [mem_filter,mem_range];omega
  rw [sum_boole,he,card_range]

theorem side_sum (q : Tray) :
    2*(∑ a : Slice q 0, (a.val 4:ℚ)) ≤ (q.b:ℚ)*q.B*finrank Ω (bin q 0 0) := by
  let f (z : ShelfBox q 0 0) := (z.2.2.val:ℚ)
  have he : (∑ a : Slice q 0, (a.val 4:ℚ)) = ∑ z, f z :=
    Fintype.sum_equiv (shelfEquiv q 0 0) _ f (fun _ => rfl)
  let flip : ShelfBox q 0 0 ≃ ShelfBox q 0 0 :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) Fin.revPerm)
  have hh : (∑ z, f z) = ∑ z, f (flip z) := (Fintype.sum_equiv flip _ f (fun _ => rfl)).symm
  have hl (z : ShelfBox q 0 0) : f z+f (flip z) ≤ (q.b:ℚ)*q.B := by
    change (z.2.2.val:ℚ) + (z.2.2.rev.val:ℚ) ≤ _
    exact_mod_cast (show z.2.2.val + z.2.2.rev.val ≤ q.b*q.B by
      have := z.2.2.isLt
      simp only [Fin.val_rev,Nat.sub_zero] at *
      omega)
  rw [he,two_mul,←slice_card,Fintype.card_congr (shelfEquiv q 0 0)]
  nth_rw 2 [hh]
  rw [←sum_add_distrib]
  refine (sum_le_sum (s:=univ) fun z _ => hl z).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

end Tilt
end Iris71.Geo.Radial.Sea
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Tilt
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System} {w : Tilt} {x : ℚ}
variable {p : Pitch} {m : ℚ} {r : ℕ}

theorem intercept (w : Tilt) (q : Tray) (sc : 0 ≤ w.scale)
    (hc : w.c+w.scale*w.s*((q.b:ℚ)*q.B)/2 ≤ m*p.c)
    (hv : w.scale*w.v ≤ m*p.v) :
    6*(∑ a : Slice q 0, w.pay 0 a.val) ≤
      m*(p.c*(wall q:ℚ)+p.v*(column q.A q.B 0:ℚ))*q.a*q.b := by
  have h : ∀ a : Slice q 0, w.pay 0 a.val =
      w.c+w.scale*w.v*(a.val 2)+w.scale*w.s*(a.val 4) := by
    intro a
    unfold pay key
    push_cast
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_const,
    card_univ,nsmul_eq_mul,slice_card]
  have hh := mul_le_mul_of_nonneg_left (side_sum q) (show 0 ≤ w.scale*w.s by positivity)
  have ha := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℚ) (finrank Ω (bin q 0 0)))
  have hb := mul_le_mul_of_nonneg_right hv
    (show (0:ℚ) ≤ ∑ a : Slice q 0, (a.val 2:ℚ) by positivity)
  have h0 : 6*(finrank Ω (bin q 0 0):ℚ) = (wall q:ℚ)*q.a*q.b := by
    rw [mass_six,first_mass,wall]
    push_cast;ring
  linarith only [hh,ha,hb,congrArg (fun z : ℚ => m*p.c*z) h0,
    congrArg (fun z : ℚ => m*p.v*z) (vertical_sum q)]

theorem raw (p : Pitch) (q : Tray) (r k : ℕ) (g : Grid (mass q))
    (hg : p.good q r k = true) :
    4*(p.c*(wall q:ℚ)+p.v*(column q.A q.B 0:ℚ)+
      ((denRoof:ℚ)-p.u)*series (r*k) (fun i => mass q i 0)) ≤ (p.units q r k:ℚ) := by
  have h := p.flat_sum hg g
  simp only [Pitch.roof] at h
  rw [Pitch.units_eq]
  apply le_trans _ (nat_sub_up _ _)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,show 0 ≤ (4:ℚ)*p.t*column q.A q.B (p.stop 0) by positivity,
    show 0 ≤ (p.z:ℚ)*p.y*p.diag q r k by positivity]

theorem bound (l : PlaneLaw P F d) (ha : 0 < planeA F) (hb : 0 < planeB F)
    (sc : 0 ≤ w.scale) (hc : 0 ≤ w.c)
    (hs : w.h ≤ w.scale*(w.s*planeB F:ℕ)+x) (hx : 0 ≤ x) {V : ℕ → System}
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < r*k, w.excludes F (V n) (tray F A B) i n)
    (hm : 0 ≤ m) (h₀ : w.c+w.scale*w.s*((planeB F:ℚ)*B)/2 ≤ m*p.c)
    (h₁ : w.scale*w.v ≤ m*p.v) (h₂ : x+1 ≤ m*((denRoof:ℚ)-p.u))
    (hg : p.good (tray F A B) r k = true) (t : ℕ) :
    4*(6*(∑ n ∈ range t, (finrank Ω (V n):ℚ))) ≤
      m*(p.units (tray F A B) r k:ℚ)*planeA F*planeB F := by
  let q := tray F A B
  have g := mass_grid (A:=A) (B:=B) l ha hb
  have hz : mass q (r*k) 0 = 0 := by
    obtain ⟨_,_,_,_,hh⟩ := of_decide_eq_true hg
    exact grid_zero_at _ (by simpa [q] using hh)
  have he := tally l sc hc hs hx hu ho hz t
  have hi := intercept w q sc h₀ h₁
  have hj := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ series (r*k) (fun i => (finrank Ω (bin q i 0):ℚ)) by unfold series;positivity)
  have hs' : 6*series (r*k) (fun i => (finrank Ω (bin q i 0):ℚ)) =
      series (r*k) (fun i => mass q i 0)*q.a*q.b := by
    simp only [series,Finset.mul_sum,Finset.sum_mul,mass_six]
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (raw p q r k g hg) hm) (Nat.cast_nonneg q.a)) (Nat.cast_nonneg q.b)
  have hs'' := congrArg (fun z : ℚ => m*((denRoof:ℚ)-p.u)*z) hs'
  dsimp only [q,tray] at *
  linarith only [he,hi,hj,hs'',ht]
end Tilt
end Iris71.Geo.Radial.Sea
end

section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}

def clipped (r : Tangent) (q : Tray) (i j τ B : ℕ) :=
  envelope r q i j τ-r.e*r.β*q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)
theorem LayerCaps.height_clip (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    (sizesAt q d w A B j τ 2:ℚ)+1 ≤ q.b*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)) := by
  have hw : (w:ℚ)+q.y*i = 28892 := by exact_mod_cast a.index
  have hb : (q.b:ℚ) ≠ 0 := by exact_mod_cast p.b.ne'
  have hy : 1 ≤ q.y := a.pos
  have h₁ : 1 ≤ (q.b:ℚ) := by exact_mod_cast p.b
  have h₂ : 1 ≤ (q.y:ℚ) := by exact_mod_cast hy
  have h₃ : 0 ≤ (q.b:ℚ)*(2*q.y-1) := mul_nonneg (by positivity) (by linarith)
  change ((q.y*(B+q.b*(τ-j))+q.b*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)+1 ≤ _
  have heq : (q.b:ℚ)*((B:ℚ)/q.b) = B := mul_div_cancel₀ _ hb
  dsimp only [boundV]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub a.jw,Nat.cast_sub hy]
  have he := mul_le_mul_of_nonneg_left a.k h₃
  linarith only [he,h₁,congrArg (fun z : ℚ => q.b*z) hw,
    congrArg (fun z : ℚ => q.y*z) heq]
theorem LayerCaps.combined_clip (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    ((sizesAt q d w A B j τ 1 + p7000*sizesAt q d w A B j τ 2:ℕ):ℚ) ≤ p7000*q.b*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)) := by
  have hp : 0 < (p7000:ℚ) := by norm_num [p7000]
  have ht : (sizesAt q d w A B j τ 1:ℚ) ≤ p7000 := by exact_mod_cast (a.first_bound p).le
  rw [Nat.cast_add,Nat.cast_mul]
  calc
    _ ≤ (p7000:ℚ) + p7000*sizesAt q d w A B j τ 2 := add_le_add ht le_rfl
    _ = (p7000:ℚ)*((sizesAt q d w A B j τ 2:ℚ)+1) := by ring
    _ ≤ _ := by
      rw [mul_assoc (p7000:ℚ) (q.b:ℚ)]
      exact mul_le_mul_of_nonneg_left (a.height_clip p) hp.le
theorem LayerCaps.vpos_clip (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    0 ≤ (boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)) := by
  have hp : 0 < (q.b:ℚ) := by exact_mod_cast p.b
  exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.height_clip p)) hp
theorem LayerCaps.finish_clip (a : LayerCaps q i j d w A B τ) (p : Fits r q h)
    (hc : n+1 ≤ 3*h*(i+j)+(band.tip+h)*m)
    (hm : 0 < m → (m:ℚ) ≤ (r.L+r.α)*sizesAt q d w A B j τ 0 + r.β*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b))) :
    (n+1:ℚ) ≤ (3*h:ℚ)*clipped r q i j τ B := by
  have h₀ : (n+1:ℚ) ≤ (3*h:ℚ)*(i+j)+(band.tip+h:ℚ)*m := by exact_mod_cast hc
  have hp := a.vpos_clip p
  have hs : 0 ≤ r.L+r.α := add_nonneg p.Lpos.le p.α
  have h₁ : (m:ℚ) ≤ (r.L+r.α)*boundX q i j τ+r.β*(boundV q i j τ-q.y*((q.B:ℚ)-i-(B:ℚ)/q.b)) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a.width hs) le_rfl)
    rcases Nat.eq_zero_or_pos m with h|h
    · rw [h,Nat.cast_zero]
      exact add_nonneg (mul_nonneg hs (by positivity)) (mul_nonneg p.β.le hp)
    exact hm h
  have h₂ := mul_le_mul_of_nonneg_right p.ebound (Nat.cast_nonneg (α:=ℚ) m)
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ r.e*(3*h) by exact (le_trans (by positivity) p.ebound))

  dsimp only [clipped,envelope,boundX,boundK,boundV] at h₃ ⊢
  linarith only [h₀,h₂,h₃]
def TrimPrice : Prop :=
  ∀ {g : Decoders} {s : K} {t Γ : Finset K} {h n i A B d : ℕ}
    {P : Ideal R} {F Q : R} {G : Root F} {H : Raw} {r : Tangent},
    Site g s t h → 910 ≤ h → h ≤ 5505 → Γ ⊆ t →
    PlaneLaw P F d → InGraph P F H → Law F (jetH H) (topH H) (botH H) G →
    Fits r (tray F A B) h →
    (∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z)) →
    r.μ*p7000*planeB F < (Γ.card:ℚ) →
    Q ∈ successive (liftSpace g s t h (planeA F*A) (planeB F*B) n) F i →
    ¬F ∣ Q → ∀ Q₀ ∈ bin (tray F A B) i 0, vertical F Q₀ = vertical F Q →
    ∃ e ∈ Q₀.support, (vertical F Q).rootMultiplicity G ≤ e 2 ∧
      (n+1:ℚ) ≤ (3*h:ℚ)*clipped r (tray F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree) (e 4)
theorem trim_price (v : WideValue) : TrimPrice := by
  intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn Q₀ h₀ heq
  let j := (vertical F Q).rootMultiplicity G
  obtain ⟨d',w,A',B',c₀,hD⟩ := Law.sizes l hn (show (vertical F Q).rootMultiplicity G = j from rfl)
    (success_le p u.layers_le i hq)
  have hne : ¬F ∣ Q₀ := by
    rintro ⟨a,rfl⟩
    apply hn
    apply vertical_dvd l.prime l.free l.balance.positive
    have hv : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [←heq,map_mul,vertical_free F l.free,hv,map_zero,zero_mul]
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup _ (support_nonempty.mpr
    (show Q₀ ≠ 0 by rintro rfl;exact hne (dvd_zero _))) (fun e : Vector5 => e 2)
  have ha' : j ≤ a 2 := by
    have hx := l.root_le (G:=G) hne
    rw [heq,degreeOf_eq_sup,ea] at hx
    exact hx
  let top := Q₀.support.filter (fun e => j ≤ e 2)
  obtain ⟨e,he,ee⟩ := exists_mem_eq_sup _ (show top.Nonempty from
    ⟨a,mem_filter.mpr ⟨ha,ha'⟩⟩) (fun u : Vector5 => u 4)
  obtain ⟨he₀,hj⟩ := mem_filter.mp he
  refine ⟨e,he₀,hj,?_⟩
  have hB := (mem_bin.mp h₀ e he₀).2.2.2
  let big := planeA F*A-planeA F*i-1
  have hleft : A' ≤ big := by
    have hl' := c₀.left
    dsimp only [tray] at hl'
    unfold big
    omega
  have hD' : Dims Q d' w big B' := by
    intro a ha
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hD a ha
    exact ⟨h₁,h₂,h₃.trans hleft,h₄⟩
  have c : LayerCaps (tray F A B) i j d' w big (e 4) (vertical F Q).natDegree :=
    { c₀ with
      right := hB
      left := by
        have hl' := c₀.left
        dsimp only [tray,big] at *
        omega }
  have hh' : Higher Q₀ d' w big (e 4) j := by
    intro u hu hv
    have ⟨hd,hw,ha,_⟩ := mem_bin.mp h₀ u hu
    have hd' := c.total
    have hw' := c.index
    have left := c₀.left
    refine ⟨by omega,by omega,?_,(le_sup (s:=top) (f:=fun u : Vector5 => u 4)
      (mem_filter.mpr ⟨hu,hv⟩)).trans_eq ee⟩
    dsimp only [tray,big] at left ha ⊢
    omega
  obtain ⟨m,hm,hstep⟩ := cover_steps h n i j
  apply c.finish_clip u hm
  intro hpos
  have hw : w/2 < p7000 := by have := c.index;unfold p7000;omega
  obtain ⟨f,hf,hb,hV⟩ := Law.high_sweep l hD' hh' heq hn hw (show (vertical F Q).rootMultiplicity G = j from rfl)
    (show 3*h ≤ band.tip+h by have := band.long; omega) (hstep hpos)
  have h₀ : ∀ k, degreeOf k f ≤ sizesAt (tray F A B) d' w big (e 4) j (vertical F Q).natDegree k := hb
  obtain ⟨hc,he,hd⟩ := collapse_bounds hf ((h₀ 1).trans_lt (c.first_bound u))
  refine u.measure v pk hl hh hs hpos hc
    (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
    (hd.trans (h₀ 0)) ?_ u.b ht (c.combined_clip u)
  intro z he'
  apply collapse_order (seeds_eq g s z)
  apply hV _ (hz z he')
  change F^i*Q ∈ liftSpace g s t h (planeA F*A) (planeB F*B) n at hq
  exact hq.2 _ ⟨z,hs he',rfl⟩
end Iris71.Geo.Radial.Sea
end
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
open Iris71.Certificate

structure Beam where
  c : ℕ
  u : ℕ
  v : ℕ
  z : ℕ
  s : ℕ
  g : ℕ
def withBeam {α : Type} (t : Beam) (f : Beam → α) : α :=
  match t with
  | ⟨c, u, v, z, s, g⟩ =>
    lnS c fun c => lnS u fun u => lnS v fun v => lnS z fun z => lnS s fun s => lnS g fun g =>
    f ⟨c, u, v, z, s, g⟩
theorem withBeam_eq {α : Type} (t : Beam) (f : Beam → α) : withBeam t f = f t := by
  rcases t with ⟨c, u, v, z, s, g⟩; simp only [withBeam, lnS_eq]

def Cue.beam (u : Cue) (r : Ticket) (lo hi : ℕ) : Beam :=
  let v := denRoof-u.vert r lo hi
  let z := 2*u.bend r lo hi
  let s := 2*capE lo*u.β*r.y
  ⟨u.origin r lo hi,u.horiz r lo hi,v,z,s+(s*z+(v-z)-1)/(v-z),s⟩

def Cue.beamFast (u : Cue) (r : Ticket) (e sL : ℕ) : Beam :=
  lnS (sL + u.α) fun α =>
  lnS (2*r.x*r.y - r.y*r.y) fun d =>
  lnS (2*e*(α*(r.y*88021+(r.x-r.y)*28892)+u.β*(r.y*u.B+28893))) fun org =>
  lnS (2*e*(α*d+2*u.β*r.y)) fun hor =>
  lnS (denRoof - 2*e*(α*(2*r.x-r.y)+2*u.β)) fun v =>
  lnS (2*(e*(α*(d-r.x)+u.β*(2*r.y-1)))) fun z =>
  lnS (2*e*u.β*r.y) fun s =>
  lnS (v - z) fun vz =>
  lnS (s + (s*z + vz - 1)/vz) fun ss =>
  ⟨org, hor, v, z, ss, s⟩

theorem Cue.beamFast_eq (u : Cue) (r : Ticket) (lo hi : ℕ) :
    u.beamFast r (capE lo) (capL hi) = u.beam r lo hi := by
  unfold Cue.beamFast Cue.beam Cue.origin Cue.horiz Cue.vert Cue.bend Cue.slope
  simp only [lnS_eq, sq]
namespace Beam
def pad : ℕ := 740740740740740740741
def mulAt (h : ℕ) := (3*h:ℚ)/denRoof
def slope (p : Beam) (h : ℕ) := mulAt h*((denRoof:ℚ)-↑(p.u+(p.s-p.g):ℕ))
def tilt (p : Beam) (h b B : ℕ) : Tilt :=
  ⟨p.v*b,p.s,mulAt h*((p.c:ℚ)-p.g*B),mulAt h*((denRoof:ℚ)-p.u+p.g),mulAt h/b⟩
def pitch (p : Beam) (B : ℕ) : Pitch :=
  ⟨p.c-(2*p.g-p.s)*B/2,p.u+(p.s-p.g)-pad,p.v,1,0,1⟩
def check (p : Beam) (B : ℕ) := decide (pad ≤ p.u+(p.s-p.g) ∧ p.u+(p.s-p.g) ≤ denRoof ∧
  0 < p.v ∧ p.z ≤ p.v ∧ p.g*p.v ≤ (p.v-p.z)*p.s ∧ p.g ≤ p.s ∧
  p.s ≤ 2*p.g ∧ p.g*B ≤ p.c)
variable {p : Beam} {B b h i j τ : ℕ} {e : Vector5} {u : Cue} {r : Ticket}
theorem mul_pos (h : ℕ) : 0 ≤ mulAt h :=
  div_nonneg (by positivity) denRoof_pos.le
theorem tilt_eq (p : Beam) (h B i : ℕ) (hb : 0 < b) (e : Vector5) :
    (p.tilt h b B).pay i e = mulAt h*((p.c:ℚ)+((denRoof:ℚ)-p.u)*i+
      (p.v*e 2+p.s*((e 4:ℚ)/b))-p.g*((B:ℚ)-i)) := by
  have hb' : (b:ℚ) ≠ 0 := by positivity
  simp only [tilt,Tilt.pay,Tilt.key,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

theorem splice (v z s g j τ m B a : ℚ)
    (hv : 0 < v) (hz : 0 ≤ z) (h₀ : z ≤ v)
    (hg : g*v ≤ (v-z)*s) (hb : 0 ≤ a)
    (ht : v*τ ≤ m) (hj : v*j+s*a ≤ m) :
    v*j+z*(τ-j)-g*(B-a) ≤ m-g*B := by
  apply le_of_mul_le_mul_left _ hv
  linarith only [mul_le_mul_of_nonneg_left ht hz,
    mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr h₀),
    mul_le_mul_of_nonneg_right hg hb]
theorem cut (ok : p.check B = true) (hb : 0 < b) (_he : e 4+b*i < b*B)
    (hj : j ≤ e 2) {f : Vector5}
    (ht : p.v*b*τ ≤ p.v*b*f 2+p.s*f 4)
    (hm : p.v*b*e 2+p.s*e 4 ≤ p.v*b*f 2+p.s*f 4) :
    mulAt h*((p.c:ℚ)+((denRoof:ℚ)-p.u)*i+p.v*j+p.z*((τ:ℚ)-j)-
      p.g*((B:ℚ)-i-(e 4:ℚ)/b)) ≤ (p.tilt h b B).pay i f := by
  obtain ⟨_,_,hv,hz,hg,_,_,_⟩ := of_decide_eq_true ok
  have h₀ : (p.g:ℚ)*p.v ≤ ((p.v:ℚ)-p.z)*p.s := by
    rw [← Nat.cast_sub hz]
    exact_mod_cast hg
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  let m : ℚ := p.v*f 2+p.s*((f 4:ℚ)/b)
  have ht' : (p.v:ℚ)*τ ≤ m := by
    have h₁ := Nat.cast_le (α:=ℚ) |>.mpr ht
    push_cast at h₁
    unfold m
    field_simp
    linarith only [h₁]
  have hj' : (p.v:ℚ)*j+p.s*((e 4:ℚ)/b) ≤ m := by
    have h₁ := Nat.cast_le (α:=ℚ) |>.mpr ((Nat.add_le_add_right (Nat.mul_le_mul_left (p.v*b) hj) (p.s*e 4)).trans hm)
    push_cast at h₁
    unfold m
    field_simp
    linarith only [h₁]
  have hcut := splice _ _ _ _ _ _ _ ((B:ℚ)-i) _ (by exact_mod_cast hv) (by positivity)
    (by exact_mod_cast hz) h₀ (by positivity) ht' hj'
  rw [tilt_eq p _ _ _ hb]
  apply mul_le_mul_of_nonneg_left _ (mul_pos h)
  dsimp only [m] at hcut
  linarith only [hcut]
end Beam
open Beam Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : Ticket} {u : Cue} {lo hi h i j τ a b : ℕ}
theorem Cue.short (hy : 0 < r.y) (hx : r.y ≤ r.x)
    (ok : (u.beam r lo hi).check u.B = true) (a b i j τ B : ℕ) :
    let p := u.beam r lo hi
    (denRoof:ℚ)*clipped (u.tangent lo hi) (u.box r a b) i j τ B =
      (p.c:ℚ)+((denRoof:ℚ)-p.u)*i+p.v*j+p.z*((τ:ℚ)-j)-p.g*((u.B:ℚ)-i-(B:ℚ)/b) := by
  obtain ⟨_,_,hv,_⟩ := of_decide_eq_true ok
  change 0 < denRoof-u.vert r lo hi at hv
  have he : u.vert r lo hi ≤ denRoof := by omega
  dsimp only [clipped]
  rw [mul_sub,u.line lo hi a b i j τ hy hx]
  simp only [beam,Nat.cast_sub he,Nat.cast_mul,Nat.cast_ofNat]
  simp only [tangent,box,rat,denRoof,scale12]
  norm_num
  ring

theorem Cue.beam_excludes {P : Ideal R} {F : R} {G : Root F} {H : Raw}
    {g : Decoders} {s : K} {t Γ : Finset K} {d n : ℕ}
    (tp : TrimPrice) (pk : Site g s t h) (hl : 910 ≤ h) (hh : h ≤ 5505)
    (ht : Γ ⊆ t) (l : PlaneLaw P F d) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (fit : Fits (u.tangent lo hi) (tray F u.A u.B) h)
    (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (hbig : (u.tangent lo hi).μ*p7000*planeB F < (Γ.card:ℚ))
    (eq : tray F u.A u.B = u.box r (planeA F) (planeB F))
    (hy : 0 < r.y) (hx : r.y ≤ r.x) (ok : (u.beam r lo hi).check u.B = true) (i : ℕ) :
    ((u.beam r lo hi).tilt h (planeB F) u.B).excludes F
      (liftSpace g s t h (planeA F*u.A) (planeB F*u.B) n) (tray F u.A u.B) i n := by
  intro Q hQ hd Q₀ h₀ he
  have hne : ¬F ∣ Q₀ := by
    rintro ⟨a,rfl⟩
    apply hd
    apply vertical_dvd p.prime p.free p.balance.positive
    have hv : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [←he,map_mul,vertical_free F p.free,hv,map_zero,zero_mul]
  obtain ⟨e,he',hj,ht'⟩ := tp pk hl hh ht l gr p fit hs hbig hQ hd Q₀ h₀ he
  let q := u.beam r lo hi
  let key := fun e : Vector5 => q.v*planeB F*e 2+q.s*e 4
  have hQ₀ := support_nonempty.mpr (show Q₀ ≠ 0 by rintro rfl;exact hne (dvd_zero _))
  obtain ⟨f,hf,ef⟩ := exists_mem_eq_sup _ hQ₀ key
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup _ hQ₀ (fun e : Vector5 => e 2)
  have hd' : (vertical F Q).natDegree ≤ a 2 := by
    rw [←he,←ea,←degreeOf_eq_sup]
    exact Polynomial.natDegree_map_le.trans (unpack_degree 2 Q₀)
  have hm : q.v*planeB F*(vertical F Q).natDegree ≤ key f :=
    (Nat.mul_le_mul_left _ hd').trans ((Nat.le_add_right _ _).trans ((le_sup (f:=key) ha).trans_eq ef))
  refine ⟨f,hf,ht'.trans (le_trans (le_of_eq ?_) (Beam.cut (h:=h) ok fit.b
    ((mem_bin.mp h₀ e he').2.2.2) hj hm ((le_sup (f:=key) he').trans_eq ef)))⟩
  rw [eq,← Cue.short hy hx ok (planeA F)]
  unfold mulAt
  field_simp [denRoof_pos.ne']
  rfl
end Iris71.Geo.Radial.Sea
end

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
namespace Beam
variable {p : Beam} {h b B : ℕ} {F : R}

theorem prop (ok : p.check B = true) (hb : 0 < b) (hh : 901 ≤ h) :
    let w := p.tilt h b B
    let d := p.pitch B
    0 ≤ w.scale ∧ 0 ≤ w.c ∧ w.h ≤ w.scale*(w.s*b:ℕ)+p.slope h ∧ 0 ≤ p.slope h ∧
    w.c+w.scale*w.s*((b:ℚ)*B)/2 ≤ mulAt h*d.c ∧ w.scale*w.v ≤ mulAt h*d.v ∧
    p.slope h+1 ≤ mulAt h*((denRoof:ℚ)-d.u) := by
  obtain ⟨hl,hu,_,_,_,hs,hd,hc⟩ := of_decide_eq_true ok
  have hb' : (b:ℚ) ≠ 0 := by positivity
  have hm := mul_pos h
  have h₀ : (p.g:ℚ)*B ≤ p.c := by exact_mod_cast hc
  have h₂ : (↑(p.u+(p.s-p.g):ℕ):ℚ) ≤ denRoof := by exact_mod_cast hu
  dsimp only [tilt,pitch,slope]
  refine ⟨by positivity,mul_nonneg hm (sub_nonneg.mpr h₀),?_,
    mul_nonneg hm (sub_nonneg.mpr h₂),?_,?_,?_⟩
  · rw [Nat.cast_mul,show mulAt h/(b:ℚ)*((p.s:ℚ)*b) = mulAt h*p.s by field_simp]
    rw [Nat.cast_add,Nat.cast_sub hs]
    exact le_of_eq (by ring)
  · have hl' : ((2*p.g-p.s)*B/2:ℕ)*2 ≤ (2*p.g-p.s)*B := Nat.div_mul_le_self _ _
    have hl'' := Nat.cast_le (α:=ℚ) |>.mpr hl'
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_ofNat] at hl''
    have hl₀ := nat_sub_up p.c ((2*p.g-p.s)*B/2)
    have he : (p.c:ℚ)-p.g*B+p.s*B/2 ≤ (↑(p.c-(2*p.g-p.s)*B/2:ℕ):ℚ) := by
      linarith only [hl'',hl₀]
    rw [show mulAt h/b*p.s*((b:ℚ)*B)/2 = mulAt h*(p.s*B/2) by field_simp,
      ←mul_add]
    exact mul_le_mul_of_nonneg_left he hm
  · rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)
  · rw [Nat.cast_sub hl]
    have hmin : 1 ≤ mulAt h*pad := by
      have hh' : (901:ℚ) ≤ h := by exact_mod_cast hh
      norm_num [mulAt,pad,denRoof,scale12]
      linarith
    linarith only [hmin]

theorem under {a b lo h : ℕ} {V : ℕ → System} {P : Ideal R}
    {r k A : ℕ} (l : PlaneLaw P F 1)
    (hl : 0 < lo) (ht : lo ≤ h) (hh : 901 ≤ h)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ planeA F*A) (hb' : b ≤ planeB F*B)
    (pa : 0 < planeA F) (pb : 0 < planeB F)
    (ok : p.check B = true) (hg : (p.pitch B).good (tray F A B) r k = true)
    (hc : costCheck lo a b ((p.pitch B).units (tray F A B) r k) (wall (tray F A B)) = true)
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < r*k, (p.tilt h (planeB F) B).excludes F (V n) (tray F A B) i n)
    (t : ℕ) :
    6*(∑ n ∈ range t, (finrank Ω (V n):ℚ)) <
      density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)*planeA F*planeB F := by
  obtain ⟨sc,hcp,hs,hx,h₀,h₁,h₂⟩ := prop ok pb hh
  have ht' := Tilt.bound l pa pb sc hcp hs hx hu ho (mul_pos h) h₀ h₁ h₂ hg t
  have hd := density_compare hl ha hb hc
  have hw := mul_le_mul_of_nonneg_left (density_mono hl ha hb ht ha' hb')
    (show 0 ≤ (4:ℚ)*denRoof*88021*wall (tray F A B) by positivity)
  have hp : 0 < (h:ℚ) := by exact_mod_cast hl.trans_le ht
  have he : mulAt h*((p.pitch B).units (tray F A B) r k:ℚ) <
      4*(density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)) := by
    rw [mulAt,div_mul_eq_mul_div]
    apply (div_lt_iff₀ denRoof_pos).mpr
    linarith only [mul_lt_mul_of_pos_left hd hp,mul_le_mul_of_nonneg_left hw hp.le]
  have hu' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he
    (show (0:ℚ) < planeA F by exact_mod_cast pa)) (show (0:ℚ) < planeB F by exact_mod_cast pb)
  linarith only [hu',ht']
end Beam
end Iris71.Geo.Radial.Sea
end

/- IrisAxisRegular -/
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sea
variable [band : Mode]
open Finset
open scoped Classical
open Iris71.Certificate
variable {r : Ticket} {u : Cue} {lo hi h i j a b : ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {F J D N : R} {G : Root F} {H : Raw} {A B n : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {q : Tray} {d : Pitch}

def Cue.tiltTest (u : Cue) (r : Ticket) (lo hi : ℕ) :=
  withTicket r fun r => withCue u fun u =>
  lnS (capL hi) fun sL => lnS (capE lo) fun e =>
  let q := u.box r r.al r.bl
  u.preFast r lo hi sL &&
  withBeam (u.beamFast r e sL) fun t =>
  t.check u.B &&
  withPitch (t.pitch u.B) fun d =>
  d.good q u.step u.num &&
    lnS (wall q) fun wq =>
    costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) wq

theorem Cue.tiltTest_eq (u : Cue) (r : Ticket) (lo hi : ℕ) :
    u.tiltTest r lo hi =
      (u.pre r lo hi && (u.beam r lo hi).check u.B &&
       ((u.beam r lo hi).pitch u.B).good (u.box r r.al r.bl) u.step u.num &&
       costCheck lo (r.al*u.A) (r.bl*u.B) (((u.beam r lo hi).pitch u.B).units (u.box r r.al r.bl) u.step u.num) (wall (u.box r r.al r.bl))) := by
  unfold Cue.tiltTest
  simp only [withTicket_eq, withCue_eq, lnS_eq, Cue.preFast_eq, withBeam_eq, Cue.beamFast_eq, withPitch_eq, Bool.and_assoc]
theorem Cue.tilt_regular (tp : TrimPrice) (sp : SupplyPrice7101) (pk : Site g s t h)
    (ht : Γ ⊆ t) (hl : lo ≤ h) (hh : h ≤ hi)
    (l : PlaneLaw P F 1) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hx : planeX F = r.x) (hy : planeY F = r.y)
    (hc : Covered r (planeA F) (planeB F)) (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (ok : u.tiltTest r lo hi = true) (he : Coherent u r lo hi) :
    (Γ.card:ℚ) ≤ (u.tangent lo hi).μ*p7000*planeB F := by
  by_contra! hbig
  obtain ⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩ := he
  obtain ⟨fit,ha',_⟩ := coh _ _ _ hc hl hh
  simp only [tiltTest_eq,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨_,hok⟩,hgood⟩,hcost⟩ := ok
  let q := tray F u.A u.B
  let d := (u.beam r lo hi).pitch u.B
  have ha := h₂.trans_le hc.1
  have hb := h₃.trans_le hc.2.2.1
  have eq : q = u.box r (planeA F) (planeB F) := by simp only [q,box,tray,hx,hy]
  have hg : d.good q u.step u.num = true := eq.symm ▸
    (show d.good (u.box r (planeA F) (planeB F)) u.step u.num = true from hgood)
  have hv : costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q) = true := by
    rw [eq, d.units_box u r (planeA F) (planeB F) r.al r.bl]; exact hcost
  have hl' := h₀.trans hl
  have hh' := hh.trans h₁

  have fit' : Fits (u.tangent lo hi) (tray F u.A u.B) h := by change Fits _ q _;rw [eq];exact fit
  have hw := layer_lower (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
  have he := Beam.under (V:=liftSpace g s t h (planeA F*u.A) (planeB F*u.B)) l
    (by omega : 0 < lo) hl (by omega) (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB)
    (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
    ha hb hok hg hv (fun _ => fit'.layers_le)
    (fun _ i _ => beam_excludes tp pk hl' hh' ht l gr p fit' hs hbig eq hy₀ hxy hok i)
    (Atlas71.Physical.Mixed.altitude 64474 88021 28892 (h+band.shift))
  exact he.not_ge hw
theorem Cue.tilt_valid (tp : TrimPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : u.tiltTest r lo hi = true) : r.validSea lo hi := by
  intro P F H g s t Γ h N pk hl hh ht hz l gr light hx hy ha ha' hb hb' _ _ hn _ _
  have hpre := ok
  simp only [Cue.tiltTest_eq,Bool.and_eq_true] at hpre
  have he := coherent hpre.1.1.1
  have hc : Covered r (planeA F) (planeB F) := ⟨ha,ha',hb,hb'⟩
  obtain ⟨G,p⟩ := make_law l gr (he.2.2.1.trans_eq hy.symm)
  let test (z : K) : Prop := Regular F (jetH H) (botH H) (point g s z)
  let reg := Γ.filter test
  let bad := Γ.filter fun z => ¬test z
  have hr : reg ⊆ Γ := Finset.filter_subset ..
  have hb₁ : bad ⊆ Γ := Finset.filter_subset ..
  have hh₀ := tilt_regular tp sp pk (hr.trans ht) hl hh l gr p hx hy hc
    (fun z h => (mem_filter.mp h).2) ok he
  obtain ⟨lo₀,hi₀,_,_,_,_,_,_,he'⟩ := he
  obtain ⟨fit,_,hsa,hd,hpay⟩ := he' _ _ _ hc hl hh
  rw [← hy] at hsa
  rw [← hx,← hy] at hd hpay
  have hh₁ := bp pk (lo₀.trans hl) (hh.trans hi₀) (hb₁.trans ht) l gr p light
    (fun z h => hz z (hb₁ h)) (fun z h => (mem_filter.mp h).2) hsa (capL_bound hh) hd
  have hm : (reg.card:ℚ)+bad.card = Γ.card := by exact_mod_cast card_filter_add_card_filter_not test
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < Census.scale by norm_num [Census.scale])
  exact hn.trans (hm.symm.trans_le ((add_le_add hh₀ hh₁).trans hpay))

end Iris71.Geo.Radial.Sea
end
end


section
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical Atlas71.Lift Atlas71.Crop Koala7000.Plucker Koala7054.Columns Koala7000.TriNodeRank
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (nodeL)
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Module Finset
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h τ C : ℕ} {w : K}

def credit (A B h : ℕ) : ℤ :=
  36*((A:ℤ)*B*(779906530890254092*h-267237557546895514066) -
    ((A:ℤ)+B)*h*15246162770275635472368)

theorem full_credit (A B h : ℕ) (ha : 0 < A) (hb : 0 < B) (hh : 2*h ≤ 131071+h) :
    credit A B h ≤ 36*balance h 64474 178315 (131071+h) 88021 28892 28892 (28892/2) 0 0 (A-1) (B-1) +
      (((A-1:ℕ):ℤ)+1)*(((B-1:ℕ):ℤ)+1)*rebate 64474 88021 28892 4836 (131071+h-2*h) (64474*178315) 0 := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  have hx := valid88021_64474
  obtain ⟨ct,cd,ci,cg,cr,_⟩ := hx
  unfold x88021_64474 at ct cd ci cg cr
  dsimp only at ct cd ci cg cr
  unfold credit balance rebate locBase ambBase
  rw [units,ct,cd,ci,cr,hc]
  push_cast [Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_sub hb]
  have hl := mul_le_mul_of_nonneg_left cg (show 0 ≤ 36*((A:ℤ)+B)*h by positivity)
  change 36 * ((A:ℤ)+B)*h*↑(pluckerG 88021 28892 28892 14446 116913 0) ≤ 36 * ((A:ℤ)+B)*h*15246162770275635472368 at hl
  linarith only [hl,show 0 ≤ (A:ℤ)*B by positivity]

theorem obtain_full (A₀ B₀ : ℕ) (ha : 0 < A₀) (hb : 0 < B₀) (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h) (hlift : HasMixedLift g w t h τ C)
    (hlo : 1004 ≤ h) (hhi : h ≤ 5505) :
    ∃ nh ≤ h, ∃ U, Donor 88021 28892 (altitude 64474 88021 28892 nh) (A₀-1) (B₀-1) g w t (2*nh-h) τ C C
      (credit A₀ B₀ h) U := by
  obtain ⟨low,hcap,nh,hd,hh,hlower,hdegAll,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hsplit⟩ := hlift
  have hshift : 131071+(2*nh-h)-2*nh = 131071+h-2*h := by omega
  obtain ⟨m₀⟩ := (hsplit 0).motion
  obtain ⟨m₁⟩ := (hsplit 1).motion
  let word : I → L := fun i => algebraMap K L (r i)
  have hi : altitude 64474 88021 28892 nh ≤ 6*K1.p := by
    unfold altitude
    change _ ≤ 6*2130706433
    omega
  refine ⟨nh,hd,impose Crt word 64474 88021 28892 0 0,low,le_rfl,hcap,hi,?_,?_⟩
  · have hp : nh < K1.p := by change nh < 2130706433; omega
    have hr := Diag.physical_rank_up (by omega : 0 < nh) hp Dpole Crt word 64474 178315
      (131071+(2*nh-h)) 88021 28892 0 0 (A₀-1) (B₀-1) 4836 (by decide) (by decide) (by decide)
      (by omega) (by omega)
    rw [hshift] at hr
    refine (full_credit A₀ B₀ h ha hb (by omega)).trans (le_trans ?_ hr)
    exact add_le_add (mul_le_mul_of_nonneg_left
      (balance_trim hd hh 64474 178315 88021 28892 (A₀-1) (B₀-1))
      (by decide : (0:ℤ) ≤ 36)) le_rfl
  intro i ih P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+(2*nh-h) := by
    rw [liftPoly,Polynomial.natDegree_map]
    exact hdegAll z hz
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,hj']
  obtain ⟨ha',⟨hp,h₀⟩,h₁⟩ := hP
  exact order_motion m₀ m₁ ha' (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
    hit (hres z hz) hnode h₀ h₁ hsize low hcap (ih.trans_le hi)
    (Nat.sub_add_cancel ih.le).le (by rw [mul_add,←add_assoc];exact hm)
end Atlas71.Physical.Mixed.Numeric

namespace Iris71.Geo.Radial.Sea
open Atlas71.Physical.Mixed.Numeric
variable [band : Mode]

theorem cover_price {h A B : ℕ} (hh : band.start ≤ h) (ha : 0 < A) (hb : 0 < B) :
    36*(density h A B * (h*88021) * (A*B*15356474362984)) ≤ (credit A B (h+band.shift):ℚ) := by
  have h0 := band.low
  have hd := band.small
  have hp : 267237557546895514066 ≤ 779906530890254092*opening := by unfold opening;omega
  have hi : (band.start:ℚ) ≤ h := by exact_mod_cast hh
  have ha' : (0:ℚ) < A := by exact_mod_cast ha
  have hb' : (0:ℚ) < B := by exact_mod_cast hb
  have hl' : (0:ℚ) < band.start := by exact_mod_cast (show 0 < band.start by omega)
  have hc : 0 ≤ 267237557546895514066 - 779906530890254092*(band.shift:ℚ) := by
    have : (band.shift:ℚ) ≤ 114 := by exact_mod_cast hd
    linarith
  unfold density baseCost principal credit
  push_cast [Nat.cast_sub hp]
  unfold opening
  push_cast
  field_simp
  have v := mul_nonneg (sub_nonneg.mpr hi) (add_nonneg
    (mul_nonneg (mul_pos ha' hb').le hc)
    (show 0 ≤ ((A:ℚ)+B)*band.shift*15246162770275635472368 by positivity))
  linarith only [v]

theorem donor_price : SupplyPrice7101 := by
  intro g w t h A B pk _ _ ha _ hb _
  obtain ⟨⟨r,B₀,V,F,a,c,agree,he⟩,lo,hi,hs,_,hlift⟩ := pk
  obtain ⟨nh,hd,U,hu⟩ := obtain_full A B ha hb c agree he hlift lo hi
  exact le_of_mul_le_mul_left ((cover_price hs ha hb).trans (hu.sum_rank_upper (Atlas71.Physical.Mixed.altitude_le 64474 88021 28892 hd))) (by norm_num : (0:ℚ) < 36)
end Iris71.Geo.Radial.Sea
end
end
noncomputable section
namespace Iris71.Geo.Radial.Sea
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable [band : Mode]
theorem wide_price : WideValue := by
  intro g w t Γ h d e m f pk _ _ hs hp hl hf ha hd hv
  obtain ⟨⟨r,B,V,F,a,ch,agree,eq⟩,lo,hi,_⟩ := pk
  refine repeat_bound (pair_injective g w).injOn (samples72 ch agree eq (by omega) hi hs)
    (weight_nn72 _) hp hl ?_ hf ha hd hv
  unfold weight72 rayRadius
  push_cast
  have hm : (0:ℚ) < m := by exact_mod_cast hp
  have hp₀ : (0:ℚ) < p7000 := by norm_num [p7000]
  field_simp
  linarith
end Iris71.Geo.Radial.Sea
end

namespace Iris71.Geo.Radial.Sea
open Iris71.Certificate
variable [band : Mode]

def fiveCheck (peak : Bool) (r : Ticket) : Bool :=
  decide (r.x=5 ∧ r.y=1 ∧ 0 < r.al ∧ r.ah ≤ 11000 ∧ 0 < r.bl ∧ r.bh ≤ 100 ∧
    Quintic.Catalog.charge peak r.ah r.bh * 10000000 ≤ r.rate)

def verify (peak : Bool) (r : Ticket) (u : Cue) (tilt : Bool) (hi : ℕ) : Bool :=
  easyCheck band.start r || fiveCheck peak r ||
  (if tilt then u.tiltTest r band.start hi else u.test r band.start hi)

end Iris71.Geo.Radial.Sea
end

section
namespace Iris71.Certificate.Corridor.Auction.Port
open Iris71.Geo Iris71.Geo.Radial
set_option maxHeartbeats 90000000
set_option maxRecDepth 65000
abbrev rowMode0 : Sea.Mode := ⟨1129,0,45459,by decide,by decide,by decide⟩

-- Each row selects a box, one of sixteen tangents and a tilt bit.
private def boxA0 (i : ℕ) : ℕ :=
  (entry 31 0xfdfead6ca952b02c911f47f8b8af99e10ed9c5a1963c13c259be518386732706587f720acc556410ead19021d3493032bcedc0656f4700a2514980caa620010de79801946a8802865c400237691001a108e0028b444004d4ff0007a49f0006110600092d68000a5e9800122350001da7e0002de6400042830000788b0000daf600010e38000208180003e310000663000008c300000f2880001d190000389200006e4c0000d7b80001a8f000034ea0000696c0000cc580001909000030a60000607c0000bdb8000173500002dce0000592c0000b188000161700002bc6000055ec0000a89800014df0000294c0000510c0000a14800013db0000274e00004dcc00009ac800013250000261600004bc4000096b800012a3000024aa000048ec000091080001207000023da0000474c00008dc8000119f0000230a000045ac00008a8800011370000223a0000440c0000874800010cf000021360000420400008198000101900001f6200003e5c00007b180000f4900001e2a00003bec000076380000e7900001cbe00003504000067980000c3d0000181200002eec00005a980000b05000015a200002a74000054180000a35000014360000279c00004e6800009b3000012ca0000252c000049880000917000011fa0000238c0000464800008af0000112a000021ec0000430800008470000105a0000204c00003fc800007df00000f8a00001eac00003c88000077700000eba00001d0c00003948000070f00000db600001b0400003538000068d00000cb2000018fc0000305800005f100000bae000016f400002d18000058900000ace00001554000029080000507000009da0000134c000025c8000049f000008d6000010dc000020e80000403000007d200000f3c00001cd80000381000006ce00000d7c00001a680000319000005fe00000b940000165800002b10000052e000009f400001318000026100000492000008bc000010a800001fb000003c20000071c00000d680000193000002f20000057c00000a280000000 (i-0))
private def boxB0 (i : ℕ) : ℕ :=
  (entry 19 B16.x10 (i-0))
private def alphaAt0 (i : ℕ) : ℕ :=
  (entry 31 B16.x53 (i-0))
private def pivotAt0 (i : ℕ) : ℕ :=
  (entry 32 B16.x67 (i-0))
private def pickCue0 (i : ℕ) : ℕ :=
  (if i < 2436 then (if i < 1218 then (if i < 609 then (entry 20 0xcafbac30bac30bac30bac31bac31bac31bac32bac32babb3babb3babb4babb4babb5bab36bab37bab38bab39baababaabebaac0baac2baac4baac6baac8baacabaa4dbaa4fbaa52baa55baa59baa5dbaa62baa69baa74ba00000e9b9be9d9be9e9bea09bea29be249be269b000000000000000000000000000000000000000000000000000000000000e9b9be9d9be9e9bea09bea29be249be269b000000000000000000000000000000000000000000000000000000000000e9baae9caae9eaaea09bea29be249be269b000000000000000000000000000000000000000000000000000000000000e9bace9cace9eace9face21ace24ace25ac000000000000000000000000000000000000000000000000000000000000e9ab2e9cb2e9eb2ea0b2ea1b2e24b2e25b200000000000000000000000000000000000000000000000000000000000000000e9ab4e9cb4e9eb4ea0b4ea1b4e24b4e25b400000000000000000000000000000000000000000000000000000000000000000e9ab6e9cb6e9eb6ea0b6ea1b6e24b6e25b600000000000000000000000000000000000000000000000000000000000000000e9ab8e9cb8e9eb8ea0b8ea1b8e24b8e25b800000000000000000000000000000000000000000000000000000000000000000e9ab9e9cb9e9eb9ea0b9ea1b9e24b9e25b90000000000000000000000000000000000000000000000000000000000000000000000e98bae9abae9bbae9dbae9ebaea0baea1bae24bae25ba0000000000000000000000000000000000000000000000000000000000000000000000e98bbe9abbe9bbbe9dbbe9ebbea0bbea1bbe24bbe25bb0000000000000000000000000000000000000000000000000000000000000000000000e98bce9abce9bbce9dbce9ebcea0bcea1bce24bce25bc0000000000000000000000000000000000000000000000000000000000000000000000e98bde9abde9bbde9dbde9ebdea0bdea1bde24bde25bd0000000000000000000000000000000000000000000000000000000000000000000000e98bee9abee9bbee9dbee9ebeea0beea1bee24bee25be0000000000000000000000000000000000000000000000000000000000000000000000e98bfe9abfe9bbfe9dbfe9ebfea0bfea1bfe24bfe25bf0000000000000000000000000000000000000000000000000000000000000000000000f979bf189bf1a9bf1c9bf1d9bf1f9bea19bea39bfad03fae03f3003f3003f3103f3103f3103f3203f3203f3203f3203f3303f3302f3303f3403f3402f3402f3502f3502f3502f3602f3602f3702f3702f3702f3702f3702f3702f3802f3802f3802f3902f3902f3902f3902f3a02f3a02f3a02f3b02f3b020000000000000000000000000000000000000000000000000000000000000000000000000000000000000f17a7f18a7f1aa7f1ba7f1da7f1ea7ea1a7ea2a7ea3a7ea4a7ea6a7e26a7e26a7e27a7e27a7e27a7e27a7e27a7e28a7e28a7e28a7e28a7e29a7e29a7e29a7e2aa7daaa7daaa7daba7daba7daba7daba7daba7daca7daca7daca7daca7daca7d2da7d2da7d2da7d2ea7d2ea7d2ea7d2ea7d2fa7d2fa7cafa70000000000000000000000000000000000000000000000000000000000000000000000000000000000000f17b2f18b2f19b2f1bb2f1db2f1eb2ea1b2ea2b2ea3b2ea4b2ea5b2e26b2e26b2e26b2e27b2e27b2e27b2e28b2e28b2e28b2e28b2e28b2e29b2e29b2e29b2e2ab2daab2daab2dabb2dabb2dabb2dabb2dabb2dacb2dacb2dacb2dacb2dacb2d2db2d2db2d2db2d2db2d2eb2d2eb2d2eb2d2eb2d2fb2cafb20000000000000000000000000000000000000000000000000000000000000000000000000000000000000f17baf18baf19baf1bbaf1dbaf1ebaea1baea2baea3baea4baea5bae26bae26bae26bae27bae27bae27bae28bae28bae28bae28bae28bae29bae29bae29bae2abadaabadaabadabbadabbadabbadabbadabbadacbadacbadacbadacbadacbad2dbad2dbad2dbad2dbad2ebad2ebad2ebad2ebad2fbacafba000000000000000000000000000000000000000000000000000000000000000000000000000 (i-0)) else
    (entry 20 0xb4e9badc9baed9b0000000000d21b2d22b2ca4b2ca5b2ca7b2caab2c2ab2c2cb2c2eb2bb1b2bb4b2bb8b2b43b2b4db2adcb2aedb200000d219bd229bd249bca79bcac9bcad9bc309bc339bbbd9bb479bb509badd9ba6e9b00000d20a7d22a7d23a7d25a7d27a7ca7a7ca9a7caba7caba7c2da7c30a7bbd9bb479bb509badd9ba6e9b00000d20b2d23b2d25b2d26b2ca7b2ca9b2cabb2cabb2c2db2c30b2bb9b2b46b2ad0b2addb2aefb200000e1b9bd9d9bd9e9bda09bda39bda59bd279be2f04e2f04e2f04e2f04e2f04e2f04e3004e3004e3004e3104e3104e3104e3104e3204e3204e3204e3204e3304d2c9bcac9bcad9bcad9bcad9bcad9bcad9bcae9bcae9bcae9bcae9bcaf9bcaf9bcaf9bcb09bcb09bcb09bcb09bcb19bcb19bcb29bcb29bcb29bc339bc339bc349bc349bc359bc359bc369bc379bc379bcbf16cc016cc016c4116c4116c4216c4216c4316c4316c4416c4516c4516c4616c4716c4816c4916c4a16bcb16bcc16bcd16bcf16bd016b5816b6216aec1600000d9ba7d9da7d9fa7da0a7da2a7da4a7d26a7d26a7d26a7d27a7d27a7d27a7d27a7d27a7d28a7d28a7d28a7d28a7d29a7d29a7d29a7d29a7d2aa7d2aa7caaa7caba7caba7caba7caba7caba7caba7caca7caca7caca7caca7caca7cada7cada7cada7cada7cada7caea7caea7caea7cafa7c2fa7c2fa7c2fa7c30a7c30a7c30a7c31a7c31a7c31a7c32a7c32a7bb3a7c3e7fc3e7ec3f7cc3f7ac4079c4078c4177c4277c4275c4374c4471c4470c456ec466cc476bc4869c4968bca67bcb66bcd65bce64bd064b5861b625db6c5c00000d9bb2d9db2d9fb2da0b2da2b2da4b2d26b2d26b2d26b2d27b2d27b2d27b2d27b2d27b2d27b2d28b2d28b2d28b2d28b2d29b2d29b2d29b2d2ab2d2ab2caab2caab2cabb2cabb2cabb2cabb2cabb2cabb2cacb2cacb2cacb2cacb2cacb2cadb2cadb2cadb2cadb2caeb2caeb2caeb2caeb2c2fb2c2fb2c2fb2c30b2c30b2c30b2c30b2c31b2c31b2c32b2c32b2bb3b2bb3b2bb4b2bb4b2bb5b2bb6b2bb6b2bb7b2b39b2b3ab2b3cb2b3eb2b3fb2b41b2b42b2b44b2b45b2b47b2b49b2acab2accb2aceb2ad1b2adab2ae6b2a71b200000e1a9be1c9be1d9be1f9be219be229be239beac04eae04eae04eae04eae04eaf04eaf04eaf04eb004eb004eb104e3104eb104eb104e3204e3204e3203e3303e3303e3303e3403d2d9bd2d9bd2d9bd2e9bd2e9bd2e9bd2e9bd2f9bd2f9bcaf9bcb09bcb09bcb09bcb19bcb19bcb19bcb29be3902e3902e3a02e3a02e3a02e3a02e3b02e3b02e3c02e3d02dbd02dbe02dbe02dbe02dbf02dbf02cc416cc416cc516dc202dc302dc302dc401c4916c4a16c4b16c4c16d4a01d4b01bd116bd316bd616a5d9ba629b9e99b9f49b00000e1ba7e1ca7e1ea7e20a7e22a7da3a7da4a7da5a7da5a7da5a7da6a7da6a7da7a7da7a7da7a7da8a7da8a7da8a7da8a7d28a7d29a7d29a7d29a7d29a7d2aa7d2aa7d2aa7d2ba7d2ba7d2ba7d2ca7d2ca7d2ca7caca7cada7cada7cada7cada7caea7caea7caea7caea7caea7cafa7cafa7cafa7cb0a7c30a7c30a7c31a7c31a7c32a7c359ec369ecbf73cc071cc06fcc16fcc26dcc26bc4369c4469c4468c4567c4667c4766c4865c4964c4a64c4b63c4c62c4e61bcf61bd161bd35ebd65da5d9ba629b9e99b9f49b00000e1bb2e1cb2e1eb2e20b2e22b2da2b2da4b2da5b2da5b2da5b2da6b2da6b2da6b2da7b2da7b2da7b2da8b2da8b2da8b2d28b2d29b2d29b2d29b2d29b2d2ab2d2ab2d2ab2d2bb2d2bb2d2bb2d2cb2d2cb2d2cb2cacb2cadb2cadb2cadb2cadb2cadb2caeb2caeb2caeb2caeb2cafb2cafb2cafb2c30b2c30b2c30b2c31b2c31b2c31b2c32b2c32b2bb3b2bb3b2bb4b2bb4b2bb5b2b36b2b37b2b38b2b39b2abab2abeb2ac0b2ac2b2ac4b2ac6b2ac8b2acab2a4db2a4fb2a52b2a55b2a59b2a5db2a629b9e99b9f49b0000000000e19bae1bbae1dbae1ebae20bae22bada2bada4bada5bada5bada5bada6bada6bada6bada7bada7bada7bada8bada8bada8bad28bad29bad29bad29bad29bad2abad2abad2abad2bbad2bbad2bbad2cbad2cbad2cbacacbacadbacadbacadbacadbacadbacaebacaebacaebacaebacafbacafba (i-609))) else
    (if i < 1827 then (entry 20 0xd29a3d2aa3d2aa3d2aa3caaa3caaa3caba3c2ba3c2ba3c2ba3c2ca3c2ca3c2ca3c2da3c2da3c2da3bada3baea3baea3baea3baea3bafa3bafa3bafa3bb0a3bb0a3bb0a3bb1a3b31a3bb1a3bb2a3bb2a3bb3a3bb3a3bb4a3bb4a3bb5a3bb5a3bb6a3b37a3bbc96bbd92bbe90bbf8ebc08cbc188bc287bc385bc482bc680bc77fb497bb4a78b4c76b516dad967adf64aea63000000000059bb051db051eb0520b0522b04a4b04a4b04a4b04a4b04a4b04a5b04a5b04a5b04a6b04a6b04a6b04a7b0da9b0da9b0d2ab0d2ab0d2ab0d2ab0caab0caab0cabb0c2bb0c2bb0c2cb0c2cb0c2cb0c2cb0c2db0badb0badb0badb0baeb0baeb0baeb0baeb0bafb0bafb0bafb0bb0b0bb0b0bb0b0b31b0bb1b0bb1b0bb2b0bb2b0bb3b0bb3b0bb4b0bb4b0b35b0b36b0b36b0b37b0b38b0b39b0b3ab0b3bb0b3eb0abfb0ac1b0ac2b0ac4b0ac6b0ac8b0acab0acdb0acfb0ad7b0a5bb0a62b0a6eb0000000000051cb751db751fb7520b7522b74a3b74a4b74a4b74a4b74a4b74a5b74a5b74a5b74a6b74a6b74a6b74a7b7da9b7da9b7d2ab7d2ab7d2ab7d2ab7caab7cabb7cabb7c2bb7c2bb7c2cb7c2cb7c2cb7c2cb7c2db7badb7badb7badb7baeb7baeb7baeb7bafb7bafb7bafb7bafb7bb0b7bb0b7bb0b7b31b7bb1b7bb1b7bb2b7bb2b7bb3b7bb3b7bb4b7bb4b7b35b7b36b7b36b7b37b7b38b7b39b7b3ab7b3bb7b3eb7abfb7ac1b7ac2b7ac4b7ac6b7ac8b7acab7acdb7acfb7ad7b7a5bb7a62b7a6eb7000000000059b8359d8359e835a08352283523835a7065a9065aa065ac05e2e09db007db206db405db704dba03d3e03d4202d4602bcd16cce01b5616b5a16ae016aeb160000059aa559ca559da559fa5521a5522a5e26a5da7a5d28a5ca9a5caaa5c2ca5c2da5bafa5c30a5bb4a5c3e88bc37fbc57abc875bc971bcd6ab4f67b5266b5564b5a63b6060aeb5f0000059ab059cb059db059fb0521b0522b0e26b0e27b0d28b0ca9b0caab0c2bb0c2db0bafb0c30b0bb4b0b39b0abfb0ac2b0ac6b0acab0acdb0a50b0a53b0a57b0a5db0a63b0a6fb0000000000059ab759cb759db759fb7521b7522b7e26b7da7b7d28b7ca9b7caab7c2bb7c2db7bafb7c30b7bb4b7b39b7abfb7ac2b7ac6b7acab7acdb7a50b7a53b7a57b7a5db7a63b7a6fb700000b28a6b2aa6b2da6ab0a6ab3a6ab6a6ab7a6ab9a6abda6ac0a6a42a6a45a6a48a6a4ba69e8a600000b28b2b2ab2b2db2ab0b2ab3b2ab6b2ab7b2ab9b2abdb2ac0b2a42b2a45b2a48b2a4bb29e8b200000b2aa6b2ca6b30a6b32a6b35a6ab8a6ab9a6abca6abfa6ac2a6ac4a6a47a6a4aa6a4da69e8a600000b2cb2b2fb2b32b2b35b2ab8b2abbb2abcb2abfb2ac2b2ac4b2a47b2a4ab2a4db29e8b200000b29a6b2ca6b2fa6b32a6b35a6b38a6b3aa6abea6acfa6a69a600000ba4b2ba6b2ba8b2b2bb2b2cb2b2fb2b32b2b35b2b38b2b3ab2abeb2acfb2a69b200000ba59bba79bbaa9bbac9bbaf9bb3e9bad29ba699b00000ba4a7ba6a7ba8a7baba7baea7baea7b32a7b35a7b38a7b3ba7b3ea7b41a7ad2a7a69a700000ba4b2ba6b2ba9b2babb2baeb2b31b2b32b2b35b2b38b2b3bb2b3eb2b41b2ad2b2a69b200000c23a6c25a6c26a6ba8a6baaa6baca6bada6bb0a6b33a6b37a6b38a6b3ca6b3fa6b42a6b45a6ad69ba6a9b0000000000c23b2c25b2c26b2ba8b2baab2bacb2bacb2bb0b2b33b2b37b2b38b2b3cb2b3fb2b42b2b45b2ad6b2a6ab20000000000c24a6c26a6c28a6c28a6baba6bada6bb0a6bb1a6bb5a6bb8a6b3ca6b489bad69ba6a9b0000000000c24b2c26b2c28b2c28b2babb2badb2bb0b2bb1b2bb5b2bb8b2b3cb2b48b2ad6b2a6bb20000000000ca19bca39bca49bca69bc289bc2a9bc2b9bc2e9bc2e9bc319bbb59bbbd9bb499bad79ba6b9b0000000000ca0a7ca2a7ca4a7ca5a7c27a7c29a7c2aa7c2ca7c2ca7bafa7bb3a7bbca7b499bad79ba6b9b0000000000ca0b2ca2b2ca4b2ca5b2c27b2c29b2c2ab2c2cb2c2cb2bafb2bb2b2bbbb2b48b2ad7b2aecb20000000000d219bd239bca49bca69bca89bcab9bc319bc349bbb79bbbb9bb449bb4e9badc9baed9b0000000000d20a7d22a7ca4a7ca5a7ca7a7caaa7c2aa7c2ca7c2ea7bb1a7bb4a7bbb9bb449b (i-1218)) else
    (entry 20 0x330b02b3b0ab6b0ab8b0a43b0a4ab0a52b09ddb09e8b000000000003a78332c8333183ab883abf83a4a839d7839e8830000000000000003a4a53a5a53a6a53a8a53a8a532ba532da532fa5ab3a5ab9a5a41a5a4aa5a57929e88a00000000003a3b03a4b03a5b03a6b03a8b03a8b032ab032db032fb0ab2b0ab9b0a41b0a4ab0a57b0a69b00000000000421a3423a3425a33a5a33a5a33a5a33a5a33a5a33a6a33a6a33a6a33a6a33a6a33a7a33a7a33a7a33a7a33a8a33a8a33a8a33a8a33a9a33a9a33a9a33a9a33a9a33a9a3329a332aa332aa332aa332aa332aa332ba332ba332ba332ba332ba332ba332ca332ca332ca332ca332da332da332da332da332ea332ea332ea332ea332fa332fa332fa3330a3330a3330a3b31a3b32a3b32a3ab3a3ab4a3ab4a3ab5a3ab5a3ab6a3ab7a3ab7a3ab8a3ab9a3ab9a3abaa3abba3abba3abca3abda3abea3abfa3ac1a3ac2a3ac3a3ac5a3ac7a3ac8a3acaa1a4d93a58889e9840000000000421b0423b03a3b03a3b03a3b03a3b03a4b03a4b03a4b03a4b03a5b03a5b03a5b03a6b03a6b03a6b03a6b03a7b03a7b03a7b03a7b03a7b03a8b03a8b03a8b03a9b03a9b03a9b03a9b03aab032ab032bb032bb032bb032bb032bb032bb032cb032cb032cb032cb032db032db032db032db032eb032eb032eb032eb032fb032fb0330b0330b0b31b0b31b0b32b0b32b0ab3b0ab3b0ab4b0ab4b0ab5b0ab6b0ab6b0ab7b0ab8b0ab9b0ab9b0abab0abab0abbb0abcb0abdb0abeb0abfb0ac0b0ac2b0ac3b0a45b0ac7b0ac9b0acab0acdb0a58b0a69b00000049ea341fa3421a3422a3424a3426a33a8a33aaa33aca33ada3b30a3b32a3ab4a3ab7a3abfa3acb8da5882a69780000049eb049fb0421b0422b0424b0426b0428b03aab03abb03adb0b30b0b32b0ab6b0abfb0acbb0a59b0a6ab00000049eb749fb7421b7422b7424b7426b7428b73aab73acb73adb7b30b7b32b7ab7b7abfb7acbb7a59b7a6ab70000049ea349fa34a1a34a3a3424a3426a3428a342aa33aba3baea3b30a3b32a3b38a3b4198aca89ad47da5e74a696f0000049eb049fb04a1b04a2b0424b0426b0428b042ab03abb0baeb0b30b0b32b0b34b0ab6b0ab9b0abfb0ac9b0ad5b0a60b0a6bb00000049eb749fb74a1b74a2b7424b7426b7428b742ab73abb7baeb7b30b7b32b7b34b7ab6b7ab9b7abfb7ac9b7ad5b7a60b7a6bb70000051da351fa34a1a34a2a34a2a34a3a34a3a34a3a34a3a34a4a34a4a34a4a34a4a34a5a34a5a34a5a34a6a34a6a3426a3427a3427a3427a3427a3428a3428a3428a3428a3429a3429a3d2ca3d2ca3caca3c2ca3c2ca3c2da3bada3bada3bada3bada3baea3baea3baea3baea3bafa3bafa3bafa3bb0a3bb0a3bb0a3b31a3b31a3b32a3bb1a3bb2a3bb2a3bb3a3bb3a3bb4a3bb5a3b35a3b36a3b37a3b37a3b38a3b39a3bbd99bbe97bbf95b4091b418fb438db448bb4589b4786b4884b4a81b4c7dad474adf6aaea670000051db051fb04a1b04a2b04a2b04a3b04a3b04a3b04a3b04a4b04a4b04a4b04a4b04a4b04a5b04a5b04a5b04a6b04a6b0427b0427b0427b0427b0427b0428b0428b0428b0428b0429b0429b042ab0d2cb0cacb0c2cb0c2db0c2db0badb0badb0badb0badb0baeb0baeb0baeb0baeb0bafb0bafb0bafb0bb0b0b30b0b30b0b31b0b31b0bb1b0bb2b0bb2b0bb3b0bb3b0bb4b0bb4b0b35b0b36b0b36b0b37b0b38b0b39b0b3ab0b3bb0b3cb0b3eb0b3fb0ac1b0ac2b0ac4b0ac6b0ac7b0acab0accb0ad6b0a61b0a6cb00000051db751fb74a1b74a2b74a2b74a3b74a3b74a3b74a3b74a3b74a4b74a4b74a4b74a4b74a5b74a5b74a5b74a6b74a6b7427b7427b7427b7427b7427b7428b7428b7428b7428b7429b7429b742ab7d2cb7cacb7c2cb7c2db7c2db7badb7badb7badb7badb7baeb7baeb7baeb7baeb7bafb7bafb7bafb7bb0b7b30b7b30b7b31b7b31b7bb1b7bb2b7bb2b7bb3b7bb3b7bb4b7bb4b7b35b7b36b7b36b7b37b7b38b7b39b7b3ab7b3bb7b3cb7b3eb7b3fb7ac1b7ac2b7ac4b7ac6b7ac7b7acab7accb7ad6b7a61b7a6cb7000000000051ba351da351ea3520a3522a34a4a34a4a34a4a34a4a34a5a34a5a34a5a34a6a34a6a34a6a34a7a3da9a3da9a3 (i-1827)))) else
    (if i < 3654 then (if i < 3045 then (entry 20 0x327af327af328af328af328af329af329af329af329af32aaf32aaf32baf32baf32baf32baf32caf32caf32caf32daf32daf2adaf2adaf2aeaf2aeaf2aeaf2afaf2afaf2b0af2b0af2b0af2b1af2b1af2b2af2b2afb34afab4afab5afa36afa36afa37afa38afa39afa3aafa3bafa3cafa3eaf9bfafa3eafa40afa41afa43afa45afa47afa49afa52af9ddaf9e8af00000000004a1b5422b5424b5325b53a5b53a5b5326b5326b5326b5327b5327b5327b5328b5328b5328b5328b5329b5329b5329b532ab532ab532bb532bb532bb532cb532cb532cb532cb52adb52adb52adb52adb52aeb52aeb52aeb52afb52afb52b0b52b0b52b0b52b1b52b1b52b2b52b2b5b34b5ab4b5a35b5a36b5a36b5a37b5a38b5a39b5a3ab5a3bb5a3cb5a3eb59bfb5a3eb5a40b5a41b5a43b5a45b5a47b5a49b5a52b59ddb59e8b5000000000000000000003a2a03a3a03a3a03a4a03a4a03a4a03a4a03a5a03a5a03a5a03a5a03a5a03a6a03a6a03a6a03a7a03a7a03a7a03a7a03a8a03a8a03aa553aa513ab503ab4f3ab4e3ab4c3ac4b3ac4b3ac493ac483ad463ad453ad443ad433ae413ae3f3ae403ae3d3af3c3af3b3af393b03a3b0373b0363b1353b1353b1343b2333b2333b3323b3303b4303b4303b52ebb53cbb63abb738bb735bb834b3932b3a30b3a2fbbb30b3b30b3d2eb3e2db3f2cb402bb412ab4228b4428b4626b4725b4a25acf22ada20ae41f000000000000000000003a1ab3a3ab3a3ab3a4ab3a4ab3a4ab3a4ab3a5ab3a5ab3a5ab3a5ab3a5ab3a6ab3a6ab3a6ab3a6ab3a7ab3a7ab3a7ab3a8ab328ab328ab328ab329ab329ab329ab329ab32aab32aab32aab32aab32aab32bab32bab32bab32bab32cab32cab32cab32dab32dab32dab32dab32eab32eab2aeab2afab2afab2b0abbb2abb32abb32abab2abab3abab3abab4abab5abab6aba36aba37aba38aba39aba3aababaababbababcababdababfabac0abac1aba43aba45aba47aba49aba4caba52a49dd8b9e886000000000000000420af3a2af3a3af3a3af3a4af3a4af3a4af3a4af3a5af3a5af3a5af3a5af3a5af3a6af3a6af3a6af3a6af3a7af3a7af327af328af328af328af329af329af329af329af329af32aaf32aaf32aaf32aaf32baf32baf32baf32baf32baf32caf32caf32caf32caf32daf32daf32daf2aeaf2aeaf2aeaf2afaf2afafbb2afbb2afb32afb32afab2afab3afab3afab4afab5afab6afa36afa37afab7afab8afab9afabaafabbafabcafabdafabfafac0afa42afa43afa45afa47afa49afa4cafa52afa5dafa69af000000000049fb5421b53a2b53a3b53a4b53a4b53a4b53a4b53a5b53a5b53a5b53a6b53a6b53a6b53a6b53a7b53a7b5327b5327b53a8b5328b5328b5328b5329b5329b532ab532ab532ab532ab532ab532bb532bb532bb532bb532cb532cb532cb532cb532db532db532db52aeb52aeb52aeb52afb52afb5bb2b5bb2b5b32b5b32b5ab2b5ab3b5ab3b5ab4b5ab5b5ab6b5a36b5a37b5ab7b5ab8b5ab9b5abab5abbb5abcb5abdb5abfb5ac0b5a42b5a43b5a45b5a47b5a49b5a4cb5a52b5a5db5a69b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000951839678300000000002b4a5237a59b9a5a3ca59c0a59d1a5967a500000000002b4b0237b09b9b0a3cb09c0b09d1b0967b0000002b1832b383a38839c5839d6839678300000327a5329a532ba52ada52b0a52b3a5a37a5a45a59d6a5967a500000329b032bb02adb02afb02b2b02b5b0a37b0a45b09d6b0967b00000000000000009c4839d1839dc839678300000328a532aa532ba532da52afa52b2a52b5a5a38a5a39a5a3ca5a3fa5a43a59d2a59dca59e7a5000003a5b0327b0328b032ab032cb032db02afb02b2b02b5b0a37b0a45b09d2b09dcb09e7b000000000003a88332a8332c8332f83331832b483ab783ab983a4383a4a839d2839dd839e78300000000003a7a5329a532ba532da5330a52b3a5ab6a5ab8a5a43a5a4aa5a52a59dda59e8a500000000003a7b0329b032bb032db0 (i-2436)) else
    (entry 20 0x228ae229ae229ae22aae22aae22aae22bae22bae22bae22bae22cae22cae22cae22dae22dae22dae22eae22eae22eae22fae22fae230ae230ae230ae231ae232aeb35aeab4aea34aea35aea35aea36aea37ae9b8ae9b9ae9baae9bbae9bcae9beaea3daea3fae9c0ae9c2ae9c4ae9c6ae9c8ae9caae9d1ae9d5ae95cae967ae00000000000000000000324b33a5b3325b3325b3325b32a6b32a6b32a6b32a6b32a7b32a7b32a7b3228b3228b32a8b3228b3229b3229b322ab322ab322ab322bb322bb322bb322bb322cb322cb322cb322db322db322db322eb322eb322eb322fb322fb3230b3230b3230b3231b3232b3b35b3ab5b3a34b3a35b3a35b39b6b3a37b39b8b39b9b39bab39bbb3a3bb3a3cb3a3eb3a3fb39c0b39c2b39c4b39c6b39c8b39cab39d1b39d5b395cb3967b300000000000000000000000000000000000000000000000000000008c4518c6518c9518cb51954518e5510000022ba222ea2230a2231a2233a2236a2239a223ba28c3a28c6a28c9a294da295ba2966a20000022eaf230af231af233af236af239af23baf8c3af8c6af8c8af94daf95baf966af000002aa512ad512af51232512345193b519bb519be51948519515195b5196651000002aaa222ca222ea2231a2233a2236a293ca29bba29bea29c2a2947a2950a295ba2966a2000002acaf22eaf230af233af236af239af9bbaf9beaf9c2af947af950af95baf966af000000000000000000009ba519c25194a519515195c5196651000002a9a22aba22aba22aea2230a2233a2236a2238a29bba29bda29c1a294aa29d1a295ca2967a2000003a6af328af2a9af2abaf2abaf2adaf2b0af233af234af238af9bbaf9bcaf9c0af949af9d1af95caf967af0000000000000002ab512b0512b551a3a519c1519c8519d15195c519675100000000003a6a2327a2327a22a9a22aba22aca22aea22b0a2233a2236a29bba29c1a29c4a29c8a29d1a29dca29e7a200000000003a6af327af327af329af2abaf2abaf2aeaf2aeaf2b0af233af236afa39afa3cafa3faf9c4af9c8af9d1af9dcaf9e7af00000000003a3a0325a02a5a02a5a02a5a02a6a02a6a02a6a02a7a02a7a02a7a02a7a02a8a02a8a02a8a02a8a02a9a02a9a02aaa02aaa02aaa02aba02aba02aba02aba02aca02aca02aca02aca02ada02ada02ada02ada02aea02aea02aea02afa02afa02afa02b0a02b0a02b0a02b1a02b1a02b2a02b2a02b3a02b3a02b4a02b4a02b5a0a36a0a36a0a37a0a38a0a39a0a3aa0a3ba0a3ca09bea09bfa0a3fa0a40a0a41a0a43a0a45a0a46a0a48a09d1a09dca09e7a0000000000000000423af3a3af3a5af2a5af2a5af2a5af2a6af2a6af2a6af2a7af2a7af2a7af2a7af2a7af2a8af2a8af2a8af2a9af2a9af2a9af2aaaf2aaaf2aaaf2abaf2abaf2abaf2abaf2acaf2acaf2acaf2acaf2adaf2adaf2adaf2adaf2aeaf2aeaf2aeaf2afaf2afaf2afaf2b0af2b0af2b0af2b1af2b1af2b2af2b2af2b3af2b3af2b4af2b4afab6afa36afa37afa38afa39afa39afa3bafa3caf9bdaf9beafa3eafa40afa41afa43afa44afa46afa48af9d1af9ddaf9e8af000000000000000423b53a3b53a5b52a5b52a5b52a5b52a6b52a6b52a6b52a7b52a7b52a7b52a7b52a8b52a8b52a8b52a8b52a9b52a9b52a9b52aab52aab52aab52abb52abb52abb52abb52acb52acb52acb52acb52adb52adb52adb52adb52aeb52aeb52aeb52afb52afb52afb52b0b52b0b52b0b52b1b52b1b52b2b52b2b52b3b52b3b52b4b52b4b5ab6b5a36b5a37b5a38b5a39b5a39b5a3bb5a3cb59bdb59beb5a3eb5a40b5a41b5a43b5a44b5a46b5a48b59d1b59ddb59e8b50000000000421a0000003a3a0325a0325a0325a0326a0326a0327a0327a0327a0327a0328a0328a0328a0329a0329a0329a032aa032aa032aa032ba032ba032ca02aca02aca02aca02ada02ada02ada02aea02aea02aea02aea02afa02afa02b0a02b0a02b0a02b1a02b1a02b2a02b2a0b34a0ab4a0ab4a0a35a0a36a0a37a0a38a0a38a0a39a0a3aa0a3ba0a3da0a3ea0a3fa0a3fa0a40a0a41a0a43a0a45a0a47a0a49a0a52a09dd949e88f00000000004a1af422af423af325af3a5af3a5af326af326af326af327af (i-3045))) else
    (if i < 4263 then (entry 20 0x1af9c1b29c1b59c1b89c93e9c9419c9439c9469c9479c94d9c9559c95b9c9669c00000329ae229ae22bae22cae22fae1b2ae1b5ae939ae93dae940ae942ae945ae947ae94cae955ae95bae966ae000002279c2299c22b9c22d9c1af9c1b29c1b59c93a9c93d9c9409c9439c9479c94d9c9509c9559c95c9c9679c00000327ae2a8ae22aae22cae22fae1b2ae1b5ae939ae93bae93fae942ae9c5ae949ae950ae955ae95bae966ae000003a6b3327b32a8b322ab322cb322fb31b2b31b5b31b7b39bab393fb3942b3945b39c7b3949b3950b3955b395bb3966b30000000000000000000000000000002a6272a7272a7272a7272a8272a8272a8272a9272a9272292722a2722a2722b2722b2722b2722c2722c2722d2722d2722d2722d2722e2722e2722e2722e2722f2722f2722f272302723027230272312723127231272322723227233272332723327234272342723527235272362723627a3727a3827a3927a3927a3a27a3b27a3d279be279bf279c027a4027a42279c4279c5279c7279cc279542795c2796627000000000000000000003259f3269f3269f2a69f2269f2269f2269f2279f2279f2279f2289f2289f2289f2299f2299f22a9f1aa9f1aa9f1ab9f1ab9f1ab9f1ab9f1ac9f1ac9f1ac9f1ac9f1ad9f1ad9f1ae9f1ae9f1ae9f1af9f1af9f1af9f1b09f1b09f1b09f1b19f1b19f1b29f1b29f1b39f1b39f1b49f1b49fa369f9b69f9b79f9b79f9b89f9b99f9ba9f9bb9f9bc9f9be9f93f9f9409f9c09f9c29f9c49f9c59f9c79f9cd9f9509f9559f95c9f9679f000000000000000000003a5ae325ae326ae326ae326ae326ae226ae226ae226ae227ae227ae227ae227ae228ae228ae229ae229ae229ae22aae1aaae1aaae1abae1abae1abae1abae1acae1acae1acae1acae1adae1adae1aeae1aeae1aeae1afae1afae1afae1b0ae1b0ae1b0ae1b1ae1b1ae1b2ae1b2ae1b3ae1b3ae1b4ae1b4aea36ae9b6ae9b7ae9b8ae9b8ae9b9ae9baae9bcae9bdae9beae9c0ae9c0ae9c2ae9c3ae9c5ae9c7ae9caae950ae955ae95bae967ae000000000000000000003a5b3325b3326b3326b3326b3326b3326b32a6b32a7b32a7b32a7b32a7b3227b3228b3228b3228b3229b3229b3229b31aab31aab31abb31abb31abb31abb31acb31acb31acb31acb31adb31adb31aeb31aeb31aeb31afb31afb31afb31b0b31b0b31b0b31b1b31b1b31b2b31b2b31b3b31b3b31b4b31b4b3a36b39b6b39b7b39b8b39b8b39b9b39bab39bcb39bdb39bfb3940b39c0b39c2b39c3b39c5b39c7b39cab3950b3955b395bb3967b30000000000000003a51f3a51f3251f3261f3261e3261e3271b3271c3271a32819328173281532914329133291332a1232a1132a1032b1032b0f32c0e32c0e32c0e32c0d32d0d32d0d32d0b32e0b32e0b32e0a32e0a32f0a32f0933009330093300933108331082b2082b2072b2072b3072b3062b4062b4062b5062b6062b6052b7052b805b3908aba07abb06abd05abd06abe05abf05ac104a4303ac404ac603a4b02a52029d9019e401000000000000000000003a39f3a49f3a49f3a49f3a49f3259f3259f3259f3259f2a69f2a69f2a69f2a69f2a79f2a79f2a79f2a89f2a89f2a89f2a89f2a99f2299f22a9f2ab7222a9f2ac5b2ac592ac582ad562ad542ad532ae502ae4f2ae4e2af4b2af492af472b0452b0422b1402b13f2b13d2b23b2b2392b3382b3362b4352b4342b533b3740ab742ab73eab83aab937aba35abb32abb34abd31abe30abf2eac02ea422ca432aa4528a4728a4b25a4f24a53239d9219e420000000000000000000003a3a93a4a93a4a93a4a93a4a9325a9325a9325a9325a92a5a92a6a92a6a92a6a92a7a92a7a92a7a92a7a92a8a92a8a92a8a9229a9229a922aa922aa922aa922ba922ba922ba922ba922ca922ca922ca922da922da922da922ea922ea922ea922fa922fa9230a9230a9230a9231a9232a9232a9ab5a9ab5a9a35a9a35a9a36a9a37a99b8a99b9a99baa99bba9a3ba9a3ca9a3da9a3fa9a40a99c2a99c3a99c5a99c8a99cda99d1a99d5a99dca9967a900000000000000000000324ae3a5ae325ae325ae325ae2a6ae2a6ae2a6ae2a6ae2a7ae2a7ae2a7ae228ae228ae2a8ae (i-3654)) else
    (entry 20 0x9420c9440c9480c94b0c8d30c85b0c8660c0000012a9d12c9d12d9d1309d1339d1369d9399d93d9d000009439d9479d94c9d8d09d8d49d8db9d8e69d000001acad12fad132ad135ad138ad93cad941ad944ad947ad94cad950ad954ad8dbad8e6ad000001acb112fb1132b1135b1138b193cb1941b1944b1947b194cb1950b1954b18dbb18e6b1000000000000000000009be0c9410c9c20c9460c94c0c9530c95a0c8e40c000001aa9d12d9d1309d1339d1369d93a9d93f9d9409d9439d9459d9479d94a9d94d9d9509d9559d95b9d8e69d000001a9ad1abad12ead131ad134ad137ad93aad93ead941ad943ad947ad94cad950ad954ad95bad966ad0000000000000000000000000a360ca390c9bc0ca3d0c9c00c9c50c9c90c94c0c94f0c9540c95a0c9650c00000000001a79d1a99d1ac9d12e9d1319d9b59d9b79d93b9d9bd9d9409d9439d9459d9489d94a9d94d9d9519d9559d95b9d9669d00000000001a7ad1a9ad1abad1aead131ada35ad9b7ad93aad9bdad940ad943ad945ad947ad94aad94dad950ad955ad95bad966ad00000000001a7b11a9b11abb11aeb1131b1a35b19b7b193ab19bdb1940b1943b1945b1947b194ab194db1950b1955b195bb1966b1000000000000000000000000000000000000000000000000002a5252a5262a5252a6242a6222a61d2a71a2a7192a71a2a8182a8152a8142a9132a9122aa102aa0f2aa0f2ab0f2ab0e2ab0e2ac0d2ac0d2ac0d22c0b22d0b22d0a22d0a22e0a22e0922e0922f0922f0822f082300823007231072310723206232062330623306ab509ab608ab608ab707ab807ab906ab906aba06abb06abc05abd05abe04ac004a4104a4203a4403a4603a4b02a4e029d2019d8019e301000002a39d2a49d2a49d2a49d2a49d2a59d2a59d2a59d2a59d2259d2269d2269d2269d2269d2279d1a79d1a79d1a89d1a89d1a89d1a89d1a99d1a99d1a99d1a99d1aa9d1aa9d1aa9d1aa9d1ab9d1ab9d1ab9a1ac5a1ad571ad561ad5222e5222e4f22f4c22f4a22f4723044230422313f2313dab34fab44fa344da3548a3545a363fa373ea373da383ba3939a3a35a3a34a3b32a3d30a3e2fa3f2ea402ca422ba4329a45289c7269c9269cc259cf249d3229d92196420000002a3a82a4a82a4a82a4a82a4a82a5a82a5a82a5a82a5a8225a8226a8226a8226a8226a81a6a81a7a81a7a81a8a81a8a81a8a81a8a81a8a81a9a81a9a81a9a81a9a81aaa81aaa81aaa81aaa81aba81aba81aba81aca81aca81ada81ada81ada81ada81aea81aea81afa81afa8ab2a8ab2a8a33a8a33a89b3a89b4a89b4a89b5a89b5a8a36a89b7a89b8a89b9a89b9a89baa89bca89bda89bfa89c0a89c1a89c3a8945a8947a894aa894da8950a8955a895ca8967a8000000000000000000000000000000224ad224ad224ad224ad224ad225ad1a5ad1a5ad1a5ad225ad226ad226ad1a6ad1a7ad1a7ad1a7ad1a7ad1a8ad1a8ad1a8ad1a9ad1a9ad1a9ad1a9ad1aaad1aaad1aaad1aaad1abad1abad1abad1acad1acad1acad1adad1adad1aead1aead12eadb32adab2adab2ada32ada33ad9b3ad9b3ad9b4ad9b4ad9b5ad9b6ad9b7ad9b8ad9b9ad9b8ad9b9ad9baad9bcad9bdad9bfad9c0ad9c1ad9c3ad9c5ad947ad94aad94dad951ad955ad95cad967ad000000000000000000000000000000224b1224b1224b1224b1224b1225b11a5b11a5b11a5b11a5b1226b1226b1226b11a6b11a7b11a7b11a7b11a8b11a8b11a9b11a9b11a9b11a9b11aab11aab11aab11aab11abb11abb11abb11acb11acb11acb11adb11adb11adb11aeb11aeb1b32b1ab2b1ab2b1ab2b1a33b1a33b19b3b19b4b19b4b19b5b19b6b19b7b19b8b19b8b19b9b19bab19bbb19bcb19bdb19bfb19c0b19c1b19c3b19c5b1947b194ab194db1951b1955b195cb1967b1000001ab9c1ad9c1ae9c1b09c1b49c1b59c1b79c1ba9c93e9c8c39c8c79c8c99c8cb9c94c9c9559c8db9c8e69c000001acae1aeae1afae1b2ae1b5ae1b7ae1baae93eae8c3ae8c7ae8caae8ccae950ae95bae966ae000001acb31aeb31afb31b2b31b5b31b7b31bab393eb38c3b38c7b38cab38ccb3950b395bb3966b3000002289c1aa9c1ac9c1ae9c (i-4263)))))

def cap0_9 (i : ℕ) : ℕ := pickCue0 i / 524288
def tilt0 (i : ℕ) : Bool := decide (cap0_9 i = 1)

def note0 (i : ℕ) : Sea.Cue :=
  Sea.lnS (pickCue0 i) fun code =>
  Sea.lnS ((code/32768)%16) fun j =>
  Sea.Cue.buildStrict (desk0.book.row i) (boxA0 (code%256)) (boxB0 ((code/256)%128)) (alphaAt0 j) (pivotAt0 j) 40344010 13
def rawNote0 (i : ℕ) : Sea.Cue := note0 i

def inspect0 (j : ℕ) : Bool :=
  @Sea.verify rowMode0 true (desk0.book.row j) (note0 j) (decide (cap0_9 j = 1)) 1165
private theorem extend0 (p n : ℕ)
    (u : allN p inspect0 = true) (v : allN n (fun j => inspect0 (p+j)) = true) :
    allN (p+n) inspect0 = true := by
  refine allN_eq.mpr ?_
  intro j hj
  by_cases h : j < p
  · exact allN_eq.mp u j h
  have hx := allN_eq.mp v (j-p) (by omega)
  rwa [show p+(j-p) = j by omega] at hx
private theorem batch0_0 : allN 224 (fun i => inspect0 (0+i)) = true := by decide +kernel
private theorem upto0_224 : allN 224 inspect0 = true :=
  extend0 0 224 (by rfl) batch0_0
private theorem batch0_224 : allN 224 (fun i => inspect0 (224+i)) = true := by decide +kernel
private theorem upto0_448 : allN 448 inspect0 = true :=
  extend0 224 224 upto0_224 batch0_224
private theorem batch0_448 : allN 224 (fun i => inspect0 (448+i)) = true := by decide +kernel
private theorem upto0_672 : allN 672 inspect0 = true :=
  extend0 448 224 upto0_448 batch0_448
private theorem batch0_672 : allN 224 (fun i => inspect0 (672+i)) = true := by decide +kernel
private theorem upto0_896 : allN 896 inspect0 = true :=
  extend0 672 224 upto0_672 batch0_672
private theorem batch0_896 : allN 224 (fun i => inspect0 (896+i)) = true := by decide +kernel
private theorem upto0_1120 : allN 1120 inspect0 = true :=
  extend0 896 224 upto0_896 batch0_896
private theorem batch0_1120 : allN 224 (fun i => inspect0 (1120+i)) = true := by decide +kernel
private theorem upto0_1344 : allN 1344 inspect0 = true :=
  extend0 1120 224 upto0_1120 batch0_1120
private theorem batch0_1344 : allN 224 (fun i => inspect0 (1344+i)) = true := by decide +kernel
private theorem upto0_1568 : allN 1568 inspect0 = true :=
  extend0 1344 224 upto0_1344 batch0_1344
private theorem batch0_1568 : allN 224 (fun i => inspect0 (1568+i)) = true := by decide +kernel
private theorem upto0_1792 : allN 1792 inspect0 = true :=
  extend0 1568 224 upto0_1568 batch0_1568
private theorem batch0_1792 : allN 224 (fun i => inspect0 (1792+i)) = true := by decide +kernel
private theorem upto0_2016 : allN 2016 inspect0 = true :=
  extend0 1792 224 upto0_1792 batch0_1792
private theorem batch0_2016 : allN 224 (fun i => inspect0 (2016+i)) = true := by decide +kernel
private theorem upto0_2240 : allN 2240 inspect0 = true :=
  extend0 2016 224 upto0_2016 batch0_2016
private theorem batch0_2240 : allN 224 (fun i => inspect0 (2240+i)) = true := by decide +kernel
private theorem upto0_2464 : allN 2464 inspect0 = true :=
  extend0 2240 224 upto0_2240 batch0_2240
private theorem batch0_2464 : allN 224 (fun i => inspect0 (2464+i)) = true := by decide +kernel
private theorem upto0_2688 : allN 2688 inspect0 = true :=
  extend0 2464 224 upto0_2464 batch0_2464
private theorem batch0_2688 : allN 224 (fun i => inspect0 (2688+i)) = true := by decide +kernel
private theorem upto0_2912 : allN 2912 inspect0 = true :=
  extend0 2688 224 upto0_2688 batch0_2688
private theorem batch0_2912 : allN 224 (fun i => inspect0 (2912+i)) = true := by decide +kernel
private theorem upto0_3136 : allN 3136 inspect0 = true :=
  extend0 2912 224 upto0_2912 batch0_2912
private theorem batch0_3136 : allN 224 (fun i => inspect0 (3136+i)) = true := by decide +kernel
private theorem upto0_3360 : allN 3360 inspect0 = true :=
  extend0 3136 224 upto0_3136 batch0_3136
private theorem batch0_3360 : allN 224 (fun i => inspect0 (3360+i)) = true := by decide +kernel
private theorem upto0_3584 : allN 3584 inspect0 = true :=
  extend0 3360 224 upto0_3360 batch0_3360
private theorem batch0_3584 : allN 224 (fun i => inspect0 (3584+i)) = true := by decide +kernel
private theorem upto0_3808 : allN 3808 inspect0 = true :=
  extend0 3584 224 upto0_3584 batch0_3584
private theorem batch0_3808 : allN 224 (fun i => inspect0 (3808+i)) = true := by decide +kernel
private theorem upto0_4032 : allN 4032 inspect0 = true :=
  extend0 3808 224 upto0_3808 batch0_3808
private theorem batch0_4032 : allN 224 (fun i => inspect0 (4032+i)) = true := by decide +kernel
private theorem upto0_4256 : allN 4256 inspect0 = true :=
  extend0 4032 224 upto0_4032 batch0_4032
private theorem batch0_4256 : allN 224 (fun i => inspect0 (4256+i)) = true := by decide +kernel
private theorem upto0_4480 : allN 4480 inspect0 = true :=
  extend0 4256 224 upto0_4256 batch0_4256
private theorem batch0_4480 : allN 224 (fun i => inspect0 (4480+i)) = true := by decide +kernel
private theorem upto0_4704 : allN 4704 inspect0 = true :=
  extend0 4480 224 upto0_4480 batch0_4480
private theorem batch0_4704 : allN 169 (fun i => inspect0 (4704+i)) = true := by decide +kernel
private theorem upto0_4873 : allN 4873 inspect0 = true :=
  extend0 4704 169 upto0_4704 batch0_4704
theorem paid0 : allN desk0.book.size inspect0 = true := upto0_4873
end Iris71.Certificate.Corridor.Auction.Port
end

section
namespace Iris71.Certificate.Corridor.Auction.Port
open Iris71.Geo Iris71.Geo.Radial
set_option maxHeartbeats 90000000
set_option maxRecDepth 65000
abbrev rowMode1 : Sea.Mode := ⟨1045,43,45732,by decide,by decide,by decide⟩

-- Each row selects a box, one of sixteen tangents and a tilt bit.
private def boxA1 (i : ℕ) : ℕ :=
  (entry 31 0x3f7fab5b2a54ac0b2447d1fe2e2be67843b67168658f04f0966f9460e19cc9c1961fdc82b31559043ab4640874d24c0caf3b70195bd1c02894526032a988004379e600651aa200a19710008dda440068423800a2d11001353fc001e927c001844180024b5a000297a60003b4fc0005bcc8000788b0000daf60001756c00021c70000410300007c620000cc60000118600001e1d00003b6a000071240000daf80001add00003482000068340000cc5800018ef000030a60000607c0000be88000174f00002e36000059fc0000b0b800015e300002ac2000053e40000a6f800014a6000028860000503c00009d38000138d000026e600004d6400009928000130b000025ae00004af4000095180001289000024aa000048ec0000903800011ed000023a6000046e400008cf80001185000022d600004544000089b8000111d00002206000043a40000867800010b500002136000042040000833800010330000203200003f2c00007d880000f7d00001ec600003b84000073c80000ddd00001b520000363c000064580000c09000017de00002f5400005c380000b530000163e00002c14000057580000ad100001506000029a4000051a80000a1b0000139a000026cc00004b28000094b000012620000245c000047e800008e30000115e00002254000043d800008610000108e000020b400003fc800007df00000f8a00001eac00003c88000077700000eba00001d0c00003948000070f00000dea00001b6c0000360800006a700000d1a000018fc0000305800005d700000b7a0000162400002b78000056700000aaa000014ec000029080000507000009a6000012e4000024f80000485000008d600001144000021b80000403000007d200000ed400001cd80000381000006ce00000d7c000019980000319000005fe00000b940000165800002b10000052e000009f400001318000026100000492000008bc000010a800001fb000003c20000071c00000d680000193000002f20000057c00000a280000000 (i-0))
private def boxB1 (i : ℕ) : ℕ :=
  (entry 19 B16.x10 (i-0))
private def alphaAt1 (i : ℕ) : ℕ :=
  (entry 31 B16.x53 (i-0))
private def pivotAt1 (i : ℕ) : ℕ :=
  (entry 32 B16.x67 (i-0))
private def pickCue1 (i : ℕ) : ℕ :=
  (if i < 2291 then (if i < 1145 then (if i < 572 then (entry 20 0xe9d9ae9f9aea09aea29ae259ae269a000000000000000000000000000000000000000000000000000000000000e9b9ae9d9ae9f9aea09aea29ae259ae269a000000000000000000000000000000000000000000000000000000000000e9ba8e9da8e9ea8ea09aea29ae259ae269a000000000000000000000000000000000000000000000000000000000000e9baae9daae9eaaea0aaea2aae24aae25aa000000000000000000000000000000000000000000000000000000000000e9bb0e9db0e9eb0ea0b0ea1b0e24b0e25b000000000000000000000000000000000000000000000000000000000000000000e9bb2e9db2e9eb2ea0b2ea1b2e24b2e25b200000000000000000000000000000000000000000000000000000000000000000e9bb4e9db4e9eb4ea0b4ea1b4e24b4e25b400000000000000000000000000000000000000000000000000000000000000000e9bb6e9db6e9eb6ea0b6ea1b6e24b6e25b600000000000000000000000000000000000000000000000000000000000000000e9bb7e9db7e9eb7ea0b7ea1b7e24b7e25b70000000000000000000000000000000000000000000000000000000000000000000000f18b8e9ab8e9bb8e9db8e9eb8ea0b8ea1b8e24b8e25b80000000000000000000000000000000000000000000000000000000000000000000000f18b9e9ab9e9bb9e9db9e9eb9ea0b9ea1b9e24b9e25b90000000000000000000000000000000000000000000000000000000000000000000000f18bae9abae9bbae9dbae9ebaea0baea1bae24bae25ba0000000000000000000000000000000000000000000000000000000000000000000000f18bbe9abbe9bbbe9dbbe9ebbea0bbea1bbe24bbe25bb0000000000000000000000000000000000000000000000000000000000000000000000f18bce9abce9bbce9dbce9ebcea0bcea1bce24bce25bc0000000000000000000000000000000000000000000000000000000000000000000000f18bde9abde9bbde9dbde9ebdea0bdea1bde24bde25bd0000000000000000000000000000000000000000000000000000000000000000000000f979af999af1a9af1c9af1d9af1f9af229aea39afad04fae04fb004f3003f3003f3103f3103f3203f3203f3203f3203f3303f3303f3303f3303f3403f3403f3503f3503f3503f3603f3603f3603f3603f3702f3702f3702f3702f3802f3802f3802f3802f3902f3902f3902f3a02f3a02f3a02f3a02f3b020000000000000000000000000000000000000000000000000000000000000000000000000000000000000f97a5f18a5f1aa5f1ba5f1da5f1ea5f21a5ea2a5ea3a5ea4a5ea6a5ea6a5ea6a5ea7a5e27a5e27a5e28a5e28a5e28a5e28a5e28a5e29a5e29a5e29a5e2aa5e2aa5e2aa5e2ba5daba5daba5daba5daca5daca5daca5daca5daca5daca5dada5dada5dada5daea5daea5d2ea5d2ea5d2fa5d2fa5d2fa5d2fa50000000000000000000000000000000000000000000000000000000000000000000000000000000000000f97b0f98b0f1ab0f1bb0f1db0f1eb0f21b0ea2b0ea3b0ea4b0ea6b0ea6b0ea7b0ea7b0ea7b0e27b0e28b0e28b0e28b0e28b0e28b0e29b0e29b0e29b0e2ab0e2ab0e2ab0e2ab0e2bb0dabb0dabb0dabb0dacb0dacb0dacb0dacb0dacb0dadb0dadb0dadb0dadb0daeb0d2eb0d2eb0d2eb0d2fb0d2fb0d2fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000f97b8f98b8f1ab8f1bb8f1db8f1eb8f21b8ea2b8ea3b8ea4b8ea6b8ea6b8ea7b8ea7b8ea7b8e27b8e28b8e28b8e28b8e28b8e28b8e29b8e29b8e29b8e2ab8e2ab8e2ab8e2bb8e2bb8dabb8dabb8dabb8dacb8dacb8dacb8dacb8dacb8dadb8dadb8dadb8dadb8daeb8d2eb8d2eb8d2eb8d2fb8d2fb8d2fb8000000000000000000000000000000000000000000000000000000000000000000000000000 (i-0)) else
    (entry 20 0xda39ada59ada79ae2e05e2e05e2e05e2f05e2f05e2f05e2f05e3005e3004e3004e3004e3104e3104e3104e3204e3204e3204e3204d2d9ad2d9ad2d9ad2d9ad2d9ad2d9ad2e9ad2e9ad2e9acae9acaf9acaf9acaf9acb09acb09acb09acb09acb19acb19acb19acb29acb29acb39acb39acb39acb49acb49acb59ac359ac369ac379ac379acbf16cbf16cc016cc016cc116cc116cc216cc216cc316c4316c4416c4516c4616c4616c4716c4816c4916c4a16c4b16bcd16bce16bd016bd716b6116b6b1600000e1ca5d9da5d9fa5da1a5da2a5da4a5d26a5d26a5d27a5d27a5d27a5d27a5d27a5d28a5d28a5d28a5d28a5d29a5d29a5d29a5d29a5d2aa5d2aa5d2aa5d2ba5d2ba5d2ba5d2ba5d2ba5d2ba5d2ca5caca5caca5caca5cada5cada5cada5cada5cada5cada5caea5caea5caea5cafa5cafa5cafa5cafa5cb0a5cb0a5c30a5c31a5c31a5c31a5c32a5c32a5c33a5c33a5cbd85cbe83cbe83cbf81cbf81c4080c407ec417cc427bc427ac4377c4477c4575c4674c4672c4770c496ec4a6cc4b6abcc68bce67bd066bd761b615fb6c5e00000e1cb0d9db0d9fb0da1b0da2b0da4b0d26b0d26b0d27b0d27b0d27b0d27b0d27b0d28b0d28b0d28b0d28b0d28b0d29b0d29b0d29b0d2ab0d2ab0d2ab0d2bb0d2bb0d2bb0d2bb0d2bb0d2bb0d2cb0cacb0cacb0cacb0cacb0cacb0cadb0cadb0cadb0cadb0caeb0caeb0caeb0caeb0cafb0cafb0cafb0cb0b0cb0b0c30b0c30b0c31b0c31b0c31b0c32b0c32b0c33b0c33b0c34b0c35b0bb5b0bb6b0bb7b0bb8b0bb9b0bbbb0bbcb0bbeb0bbfb0bc0b0b42b0b43b0b45b0b46b0b48b0b4ab0b4cb0b4eb0b50b0ad9b0ae5b0af0b000000e1a9ae1c9ae1e9ae1f9ae219ae229ae249aeac05ead05ead05eae05eae05eae05eaf04eaf04eb004eb004eb004eb104eb104eb104eb104eb204e3204eb204e3304e3304e3304d2d9ad2d9ad2d9ad2e9ad2e9ad2e9ad2f9ad2f9ad2f9ad309ad309ad309ad319ad319acb19acb29acb29ae3903e3903e3903e3a03e3a03e3a03e3b03e3b03e3b03e3c02e3d02e3d02e3e02e3e02e3f02e3f02cc316cc416cc516dc202dc302dc302dc402c4916c4a16c4b16c4c16d4a01d4b01bd116bd316bd516a5c9aa619aa679aa729a00000e1ba5e1da5e1ea5e20a5e22a5e23a5e24a5da5a5da6a5da6a5da6a5da7a5da7a5da7a5da7a5da8a5da8a5da8a5da8a5da9a5da9a5da9a5da9a5daaa5d2aa5d2aa5d2ba5d2ba5d2ba5d2ca5d2ca5d2ca5d2ca5d2da5d2da5d2da5d2da5d2ea5d2ea5caea5caea5cafa5cafa5cafa5cafa5cb0a5cb0a5cb0a5cb1a5cb1a5c32a5c32a5c32a5c369dcbf7acbf78cc077cc076cc175cc273cc271cc370cc46fcc46dcc56ccc66ac4768c4867c4966c4a64c4c63c4d62c4f61c5160bd35fbd55fa5c9aa619aa679aa729a00000e1bb0e1db0e1eb0e20b0e22b0da3b0e24b0da5b0da6b0da6b0da6b0da6b0da7b0da7b0da7b0da8b0da8b0da8b0da8b0da9b0da9b0da9b0da9b0daab0d2ab0d2ab0d2bb0d2bb0d2bb0d2cb0d2cb0d2cb0d2cb0d2db0d2db0d2db0d2db0d2db0d2eb0caeb0caeb0caeb0cafb0cafb0cafb0cb0b0cb0b0cb0b0cb1b0cb1b0c31b0c32b0c32b0c33b0c33b0c34b0c34b0bb5b0bb5b0bb6b0bb7b0bb8b0b39b0b3bb0b3eb0b3fb0b41b0b43b0b45b0ac7b0acab0accb0aceb0ad1b0ad4b0ad7b0adbb0a60b0a67b0a729a0000000000e1ab8e1bb8e1db8e1eb8e20b8e22b8da3b8e24b8da5b8da5b8da6b8da6b8da6b8da7b8da7b8da7b8da7b8da8b8da8b8da8b8da9b8da9b8da9b8da9b8daab8d2ab8d2ab8d2ab8d2bb8d2bb8d2cb8d2cb8d2cb8d2cb8d2db8d2db8d2db8d2db8d2db8d2eb8caeb8caeb8caeb8cafb8cafb8cafb8cb0b8cb0b8cb0b8cb1b8cb1b8c31b8c32b8c32b8c33b8c33b8c34b8c34b8bb5b8bb5b8bb6b8bb7b8bb8b8b39b8b3bb8b3eb8b3fb8b41b8b43b8b45b8ac7b8acab8accb8aceb8ad1b8ad4b8ad7b8adbb8a60b8a67b8a73b800000e9b9a (i-572))) else
    (if i < 1718 then (entry 20 0x3aeb5bafb5bafb5bafb5bb0b5bb0b5bb0b5bb1b5bb1b5bb1b5bb1b5bb2b5bb2b5bb3b5bb3b5bb4b5bb5b5bb5b5bb6b5bb7b5b38b5b38b5b39b5b3ab5b3cb5b3db5b3fb5b40b5b42b5b43b5b45b5ac7b5ac9b5acbb5ad5b5ae0b5aecb5000000000059ba251da251ea2520a2522a2524a2524a2524a24a5a24a5a24a5a24a5a24a6a24a6a24a6a24a7a24a7a24a7a24a7a24a8a24a8a24a8a24a8a2daba2daba252ca24aca24aca24aca242ca242ca242da242da2c2da2c2da2c2ea2c2ea2c2ea2c2ea2c2fa2bafa2bafa2bb0a2bb0a2bb0a2bb1a2bb1a2c31a2c31a2c32a2c32a2bb3a2bb3a2bb4a2bb5a2bb5a2bb6a2bb7a2bb8a2bbc97bbd95bbe93bbf90bc08ebc18cbc389bc488bc586bc783bc881bca7fb4c7bb5174b596bb5f67aea63000000000059bae59dae51eae520ae522ae524ae524ae524ae524ae4a5ae4a5ae4a5ae4a6ae4a6ae4a6ae4a7ae4a7ae4a7ae4a7ae4a8ae4a8ae4a8ae4a8ae4a9ae4a9aedacae52cae4acae4acae4acae42cae42cae42dae42daec2daec2daec2daec2eaec2eaec2eaebafaebafaebafaebb0aebb0aebb0aebb1aec31aec31aec32aebb2aebb3aebb3aebb4aebb4aebb5aebb6aebb6aebb7aeb38aeb39aeb3aaeb3baeb3daeb3faeb40aeb42aeb43aeb45aeac7aeac9aeaccaeacfaead6aeadbaeae1aeaedae000000000059cb551db551fb5520b5522b5524b5524b5524b5524b54a5b54a5b54a5b54a6b54a6b54a6b54a7b54a7b54a7b54a7b54a8b54a8b54a8b54a8b54a9b54a9b5dacb552cb54acb54acb54acb542cb542cb542db542db5c2db5c2db5c2eb5c2eb5c2eb5c2eb5bafb5bafb5bafb5bb0b5bb0b5bb0b5bb1b5c31b5c31b5c32b5bb2b5bb3b5bb3b5bb4b5bb4b5bb5b5bb6b5bb6b5bb7b5b38b5b39b5b3ab5b3bb5b3db5b3fb5b40b5b42b5b43b5b45b5ac7b5ac9b5accb5acfb5ad6b5adbb5ae1b5aedb5000000000059b8459d8459e845a0845a284523845a7085a8075aa065ab065ad0562f09db107db306db705dba04d3e03d4202d4602bcd16cce01b5516b5916b5f16aea160000059aa359ca359ea359fa3521a3522a3523a3525a3e28a3529a34aaa3caca3c2da3c2fa3c30a3bb4a3c3e8dc4285bc481bc77bbc977bcc71bcf6dbd269b5565b5963b6061b6a5f0000059aae59cae59eae59fae5a1ae522ae523ae525ae526ae5a9ae4aaaecabaec2daec2faec30aebb4aeb38aeb3eaeb42aeac5aeacaaeaccaeacfaead3aead7aeadcaeae3aeaeeae000000000059ab559cb559eb559fb55a1b5522b5523b5524b5e28b55a9b54aab5cacb5c2db5c2fb5c30b5bb4b5b38b5b3eb5b42b5ac5b5acab5accb5acfb5ad3b5ad7b5adcb5ae3b5aeeb500000ab5a4a4aa49e7a400000ab5b0a4ab09e7b000000b37a4acca49e8a400000b3ab0accb09e8b000000b3da4acfa4a68a400000babb0b3db0acfb0a68b000000baf9ab3e9aad19aa699a00000baea5b40a5ad1a5a69a500000bb1b0b40b0ad2b0a69b000000c25a4baca4bb6a4b45a4ad5a4a699a0000000000c25b0bacb0bb6b0b45b0ad5b0a69b00000000000c28a4bb0a4bbca4b47a4ad69aaea9a0000000000c28b0bb0b0bbcb0b47b0ad6b0aeab00000000000ca19aca39aca49ac289acaa9ac2e9ac359abbd9ab489aad69aaeb9a0000000000ca0a5ca2a5ca4a5c27a5c29a5c2ca5bb3a5bbba5b489aad69aaeb9a0000000000ca0b0ca2b0ca4b0c27b0c29b0c2cb0bb2b0bbbb0b47b0b56b0aebb00000000000d219ad239aca89acab9ac319abba9abc49ab4d9aadb9aaec9a0000000000d21a5d22a5ca7a5caaa5c2fa5bb8a5bc49ab4d9aadb9aaec9a0000000000d21b0d22b0d24b0ca7b0caab0c2fb0bb8b0bc3b0b4db0b5bb0aecb000000da19ad249ad289acad9ac339ac3c9abc69ab509aadc9aaed9a00000da0a5d23a5d27a5caba5c30a5c3c9abc69ab509aadc9aaed9a00000da0b0d23b0d27b0cabb0c30b0bb9b0bc5b0b4fb0b5cb0aedb000000e1b9ae1d9ad9e9ada09a (i-1145)) else
    (entry 20 0x328ae32cae2b2ae93baea45aea51ae9dcae9e7ae00000000003ac842b284a3a84ac284a4984a52849dc849e784000000000032ba32b1a3a39a3ac2a3a49a3a52a3a5ca39e7a300000000002abae2b0aea39aeac2aea49aea52aea5cae9e7ae00000000003a7843ac8433184b3784abe84ac984a56849e7840000000000000003a5a33a9a332ba332da3332a3ab9a3a40a3ac9a3a57a39e78d00000000003a3ae3a4ae3a8ae32bae32dae332aeab9aea40aeac9aea57aea68ae0000000000421a2425a23a5a23a5a23a5a23a5a23a6a23a6a23a6a23a6a23a7a23a7a23a7a23a7a23a7a23a7a23a8a23a8a23a8a23a8a23a9a23a9a23a9a23a9a23a9a23a9a23aaa23aaa23aaa23aaa23aaa23aaa23aba23aba23aba23aba23aba23aba23aca23aca23aca23aca23ada23ada23ada23ada23aea23aea23aea23aea232fa232fa232fa2330a2330a2330a2331a2331a2331a2ab3a2ab3a2ab4a2ab4a2ab5a2ab6a2ab6a2ab7a2ab7a2ab8a2ab9a2abaa2abaa2abba2abca2abda2abea2abfa2ac0a2ac1a2ac3a2ac5a2ac6a2ac8a2acaa2acca2a578ba68870000000000421ae423ae3a3ae3a3ae3a3ae3a4ae3a4ae3a4ae3a4ae3a5ae3a5ae3a5ae3a5ae3a6ae3a6ae3a6ae3a7ae3a7ae3a7ae3a7ae3a7ae3a8ae3a8ae3a8ae3a8ae3a9ae3a9ae3a9ae3aaae3aaae3aaae3abae3abae3abae3abae3abae3acae3acae3acae3acae3adae32dae32dae32dae32dae32eae32eae32eae32fae32fae32fae330ae330ae330ae331ae331ae331ae332ae332ae333aeb34aeab5aeab5aeab6aeab7aeab7aeab8aeab9aeab9aeabaaeabbaeabcaeabdaeabeaeabfaeac0aeac1aeac3aeac5aeac6aeac8aeacaaeaccaea57aea69ae0000049ea249fa24a1a2423a2424a2426a2428a23aaa23aca23ada23afa2332a2b34a2b36a2b3fa2acb91ad785a687d0000049eae4a0ae4a1ae423ae424ae426ae428ae42aae3acae3adae3afae332aeb36aeb3faeacaaead8aea6aae0000049eb54a0b54a1b5423b5424b5426b5428b542ab53abb53adb53afb5332b5b36b5b3fb5acab5ad8b5a6ab50000049ea24a0a24a1a24a3a24a4a2427a2428a242aa242ba23ada23b0a2b32a2b37a2b3fa2b498cad382ade79a69740000049eae49fae4a1ae4a3ae4a4ae426ae428ae42aae42bae3adae3b0aeb31aeb33aeb36aeab8aeb3faeac9aead4aeadfaeaebae0000049eb549fb54a1b54a3b54a4b5426b5428b542ab542bb53adb53b0b5b31b5b33b5b36b5ab8b5b3fb5ac9b5ad4b5adfb5aebb50000051ea251fa2521a24a2a24a3a24a3a24a3a24a3a24a4a24a4a24a4a24a4a24a4a24a5a24a5a24a5a24a6a24a6a24a6a24a7a24a7a24a7a24a8a24a8a2428a2428a2428a2429a2429a2429a242aa242aa242ba242ba242ba242ba24aea24aea24aea242ea242ea242ea23aea23afa2bafa2bafa2bb0a2bb0a2bb0a2bb1a2bb1a2bb1a2bb1a2bb2a2bb2a2bb3a2bb3a2bb4a2bb4a2bb5a2bb6a2bb6a2bb7a2bb8a2b39a2b3aa2b3ba2bbf98bc096bc194bc291bc38fb458cb468ab4888b4986b4b83b5479ade70ae96a0000051eae51fae521ae4a2ae4a3ae4a3ae4a3ae4a3ae4a3ae4a4ae4a4ae4a4ae4a4ae4a5ae4a5ae4a5ae4a6ae4a6ae4a6ae4a7ae4a7ae4a7ae4a7ae4a8ae4a8ae4a8ae428ae429ae429ae429ae42aae42aae42aae42bae42bae42bae52eae4aeae4aeae4aeae42eae42eae3aeae3aeaebafaebafaebafaebb0aebb0aebb0aebb1aebb1aebb1aebb1aebb2aebb2aebb3aebb3aebb4aebb5aebb5aebb6aebb7aeb38aeb38aeb39aeb3aaeb3caeb3daeb3faeb40aeb42aeb43aeb45aeac7aeac9aeacbaead5aeae0aeaecae0000051eb551fb5521b54a2b54a3b54a3b54a3b54a3b54a3b54a4b54a4b54a4b54a4b54a5b54a5b54a5b54a6b54a6b54a6b54a7b54a7b54a7b54a7b54a8b54a8b54a8b5428b5429b5429b5429b542ab542ab542ab542bb542bb542bb54aeb54aeb54aeb542eb542eb542eb53aeb5 (i-1718)))) else
    (if i < 3436 then (if i < 2863 then (entry 20 0x2b2a02b2a02b3a02b3a02b4a02b4a02b5a0ab6a0ab7a0a38a0a39a0a3aa0a3ba0a3ca0a3da0a3ea0abea0ac0a0a41a0a43a0a44a0a46a0a48a0a51a0a5ca09e79200000000004a1ad4a3ad424ad3a5ad3a6ad3a6ad3a6ad3a6ad3a6ad3a7ad327ad327ad328ad328ad328ad328ad329ad329ad329ad32aad32aad32bad32bad32bad32bad32cad32cad32cad32dad32dad32dad32dad32ead32ead32ead32fad32fad2afad2b0ad2b0ad2b1ad2b1ad2b2ad2b2ad2b3ad2b3ad2b4ad2b5adab6adab7adab7ada38ada39ada3aada3bada3dada3eadabeadabfada41ada42ada44ada46ada48ada51ada5cad9e8ad00000000004a1b34a3b3424b33a5b33a6b33a6b33a6b33a6b33a6b33a7b3327b3327b3328b3328b3328b3329b3329b3329b3329b332ab332ab332bb332bb332bb332bb332cb332cb332cb332db332db332db332db332eb332eb332eb332fb332fb32afb32b0b32b0b32b1b32b1b32b2b32b2b32b3b32b3b32b4b32b5b3ab6b3ab7b3ab7b3a38b3a39b3a3ab3a3bb3a3db3a3eb3abeb3abfb3a41b3a42b3a44b3a46b3a48b3a51b3a5cb39e8b300000000000000000000422a0423a03a4a0424a0424a03a4a03a5a03a5a03a5a03a5a03a5a03a6a03a6a03a6a03a6a03a7a03a7a03a7a03a7a03a8a03a8a03a8a03a9a03aa593ab563ab553ab533ab513ac503ac4e3ac4c3ac4c3ad4b3ad4a3ad493ad483ae463ae443ae433af423af413af3f3af3f3b03d3b03c3b13a3b1393b13a3b2373b2363b2343b3343b3323b4313b4303b52f3b52f4373b3b73cbb739bb836bb933b3a31bba32bbb31bbc2fb3d2eb3e2eb402db412db422bb442ab452ab4727b4925acf24ad922ae41f00000000000000000000422a9423a93a4a9424a9424a93a4a93a5a93a5a93a5a93a5a93a5a93a5a93a6a93a6a93a6a93a7a93a7a93a7a93a7a93a8a93a8a93a8a93a8a93a9a93a9a93a9a9329a932aa932aa932aa932aa932aa932ba932ba932ba932ba932ca932ca932ca932ca932da932da932da932ea932ea932ea932fa932fa9330a9330a9330a92b1a92b1a93b4a9334a92b4a9ab4a9ab5a9ab6a9ab7a9ab8a9ab9a9a3aa9ab9a9abaa9abba9abda9abea9abfa9ac1a9ac3a9ac4a9ac6a9a49a9a4ba9a52a9a5d8e9e7890000000000000004a1ad422ad424ad424ad424ad424ad424ad3a4ad3a5ad3a5ad3a5ad3a5ad3a6ad3a6ad3a6ad3a6ad3a7ad3a7ad3a7ad3a7ad3a8ad3a8ad3a8ad3a9ad329ad3a9ad3a9ad329ad32aad32aad32aad32aad32bad32bad32bad32bad32bad32cad32cad32cad32cad32dad32dad32dad32ead32ead32ead32fad32fad330ad330ad2b0ad2b1ad2b1ad3b4ad334ad2b4adab4adab5adab6adab7adab7adab7adab8adab9adabaadabbadabdadabeadac0adac1adac3adac4ada46ada49ada4bada52ada5dada68ad0000000000520b34a1b3422b3424b3424b3424b3424b33a5b33a5b33a5b33a5b33a6b33a6b33a6b33a6b33a7b33a7b33a7b33a7b33a8b33a8b33a8b33a8b33a9b3329b332ab332ab332ab332ab332ab332bb332bb332bb332bb332cb332cb332cb332db332db332db332db332eb332eb332eb332fb332fb3330b3330b3330b32b1b32b1b33b4b3334b32b4b3ab4b3ab5b3ab6b3ab7b3ab7b3ab7b3ab8b3ab9b3abab3abbb3abdb3abeb3ac0b3ac1b3ac3b3ac4b3a46b3a49b3a4bb3a52b3a5db3a68b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009508496684000002b1a39c0a39d1a3966a3000002b1ae9c0ae9d0ae966ae000002b3842b884a45849d584966840000032da32b2a32b7a3a45a39d5a39e6a30000032dae2afae2b2ae93baea45ae9d5ae9e6ae000000000000000a43849d1849dc849e6840000032aa332fa39baa3a43a3a51a39dca39e7a3 (i-2291)) else
    (entry 20 0x230a7231a7231a7232a7232a7233a7234a72b6a7236a7a36a7a37a7a38a7a39a79baa7a3aa7a3ba7a3da7a3ea7a40a7a41a7a43a79c5a79c7a79cda79d0a79d5a79dba79e6a7000000000000000000003a5ac3a5ac3a5ac3a6ac3a6ac3a6ac326ac326ac2a7ac2a7ac2a7ac2a7ac2a7ac2a8ac2a8ac2a8ac2a9ac2a9ac2aaac22aac2aaac2aaac2abac22bac22bac22cac22cac22cac22cac22dac22dac22dac22eac22eac22fac22fac22fac230ac230ac231ac231ac232ac232ac233ac336ac2b6ac236aca36aca37aca38aca39ac9baac9bcac9bdaca3daca3eaca40aca42ac9c3ac9c5ac9c7ac9caac9d0ac9d5ac9dbac9e6ac000000000000000000003a5b13a5b13a5b13a6b13a6b13a6b1326b1326b12a7b12a7b12a7b12a7b12a7b12a8b12a8b12a8b12a9b12a9b12aab122ab12aab12aab12abb122bb122bb122cb122cb122cb122cb122db122db122db122eb122eb122fb122fb122fb1230b1230b1231b1231b1232b1232b1233b1336b12b6b1236b1a36b1a37b1a38b1a39b19bab1a3ab1a3bb1a3db1a3eb1a40b1a42b19c3b19c5b19c7b19cab19d0b19d5b19dbb19e6b100000000000000000000000000000000000000000000000000000008c34f8c54f8c84f8cb4f9544f9654f00000230a1236a1239a123ba18c3a18c5a18c8a194ca195ba1965a100000230ad236ad239ad23bad8c3ad8c5ad8c8ad94cad95bad966ad000002af4f2344f93a4f9414f9474f9504f95b4f9654f000002aea1233a1938a193ba1941a1947a1950a195ba1966a1000002aead2b0ad1b5ad93aad941ad947ad950ad95bad966ad000000000000000000001ba4f9c24f9494f9504f95b4f9664f000002aba12b0a11b7a19bca19c2a1949a19d0a195ba1966a100000328ad32aad2abad2adad1b1ad1b4ad9bbad9c2ad949ad9d0ad95bad966ad0000000000000002ab4f2b04f2b44f2ba4fa404fa474f9d04f95b4f9664f00000000003a8a12aba1231a1236a1a3aa19c0a19c3a19c7a19d0a19dba19e6a100000000002a7ad2abad22ead233ad2b9ad9c0ad9c3ad9c7ad9d0ad9dbad9e6ad0000000000424a03a5a02a5a02a5a02a5a02a6a02a6a02a6a02a7a02a7a02a7a02a7a02a8a02a8a02a8a02a8a02a9a02a9a02aaa02aaa02aaa02aba02aba02aba02aba02aca02aca02aca02aca02ada02ada02ada02ada02aea02aea02aea02afa02afa02afa02b0a02b0a02b0a02b1a02b1a02b1a02b2a02b2a02b3a02b3a02b4a02b5a02b5a02b6a02b7a0237a0a38a0a39a0a3aa0a3ba0a3da0a3ea0a3ea0a3fa0a41a0a42a0a44a0a46a0a48a09d1a09dca09e7a0000000000000000423ad424ad325ad2a5ad2a5ad2a5ad2a6ad2a6ad2a6ad2a7ad2a7ad2a7ad2a7ad2a8ad2a8ad2a8ad2a8ad2a9ad2a9ad2a9ad2aaad2aaad2aaad2abad2abad2abad2abad2acad2acad2acad2acad2adad2adad2adad2adad2aead2aead2aead2afad2afad2afad2b0ad2b0ad2b0ad2b1ad2b1ad2b2ad2b2ad2b3ad2b3ad2b4ad2b4ad2b5ad2b6ad2b6ad2b7ada38ada39ada3aada3bada3cada3eada3eada3fada40ada42ada44ada46ada48ada51ad9dcad9e7ad000000000000000423b3424b3325b32a5b32a5b32a5b32a6b32a6b32a6b32a7b32a7b32a7b32a7b32a7b32a8b32a8b32a8b32a9b32a9b32a9b32aab32aab32aab32abb32abb32abb32abb32acb32acb32acb32acb32adb32adb32adb32adb32aeb32aeb32aeb32afb32afb32afb32b0b32b0b32b0b32b1b32b1b32b2b32b2b32b3b32b3b32b4b32b4b32b5b32b6b32b6b32b7b3a38b3a39b3a3ab3a3bb3a3cb3a3eb3a3eb3a3fb3a40b3a42b3a44b3a46b3a48b3a51b39dcb39e7b300000000004a1a000000424a03a5a03a5a03a6a03a6a0326a0327a0327a0327a0327a0328a0328a0328a0329a0329a0329a032aa032aa032aa032ba032ba032ca032ca032ca032ca032da032da032da032da032ea032ea032ea02afa02afa02afa02b0a02b0a02b1a02b1a0 (i-2863))) else
    (if i < 4009 then (entry 20 0x8c6ac8c9ac8ccac94fac95aac965ac0000022eb11b5b11bab11beb18c3b18c6b18c9b18ccb194fb195ab1965b10000022a9b22e9b1b29b1b59b1b89b93d9b9409b9429b9459b9479b94c9b9549b95b9b9669b0000022bac22fac231ac1b5ac139ac93cac93fac942ac945ac946ac94cac954ac95aac965ac000002299b22d9b22f9b1b29b1b69b9399b93b9b93f9b9c39b9479b94c9b9509b9559b95b9b9669b00000329ac2aaac22cac22fac1b2ac1b5ac1b8ac93aac93eac941ac9c4ac9c9ac94fac954ac95bac966ac00000328b122ab122cb122fb11b2b11b5b19bab193eb1941b1944b19c6b19c9b194fb1954b195bb1966b1000000000000000000000000000000327282a7282a7282a7282a7282a8282a8282a8282a9282a9282aa282aa282aa282ab282ab2822c2822c2822c2822c2822d2822d2822d2822d2822e2822e2822f2822f2822f2822f282302823028230282312823128232282322823228233282332823328234282342823528235282362823728237282382823928a3a28a3b28a3c28a3d28a3e289c028a4028a41289c4289c5289c7289cc289542895b2896628000000000000000000003a69f3269f3269f3279f2a69f2a79f2a79f2a79f2279f2279f2289f2289f2289f2299f2299f22a9f22a9f22a9f22b9f22b9f22b9f22b9f22b9f22c9f22c9f22c9f22d9f1ad9f1ad9f1ae9f1ae9f1ae9f1af9f1af9f1af9f1b09f1b09f1b19f1b19f1b29f1b29f1b29f1b39f1b39f1b49f1b49f1b59f1b69f2379f1b89f9b89f9b99f9ba9f9bb9f9bd9f9be9f9c09f9c09f9c19f9c39f9c59f9c79f9cc9f9d09f9549f95b9f9669f000000000000000000003a6ac3a6ac3a6ac3a6ac3a7ac3a7ac327ac327ac2a7ac2a7ac2a7ac2a7ac227ac228ac228ac229ac229ac229ac22aac22aac22aac22aac22bac22bac22bac22bac22cac22cac22cac1adac1adac1adac1aeac1aeac1aeac1afac1afac1b0ac1b0ac1b0ac1b1ac1b1ac1b2ac1b2ac1b3ac1b3ac1b4ac1b4ac1b5ac1b6ac1b6ac238ac238ac9b9ac9baac9bbac9bcac9beac9bfac9c0ac9c1ac9c3ac9c5ac9c7ac9c9ac9d0ac9d4ac95bac966ac000000000000000000003a6b13a6b13a6b13a6b13a7b13a7b1327b1327b1327b1327b1328b1328b1328b1328b12a8b12a8b12a9b12a9b12a9b122ab122ab122ab122bb122bb122bb122bb122cb122cb122cb11adb11adb11aeb11aeb11aeb11aeb11afb11afb11b0b11b0b11b0b11b1b11b1b11b2b11b2b11b3b11b3b11b4b11b4b11b5b11b6b11b6b1238b1238b19b9b19bab19bbb19bcb19beb19bfb19c0b19c1b19c3b19c5b19c7b19c9b19d0b19d4b195bb1966b10000000000000003a51f3a6203a61f3a61f3a61f3a71f3271f3271e3271e3271e3281d3281c3281b32918329183291732a1532a1332b1332b1232b1132c1032c1032c0f32d0f32d0f32d0e32d0e32e0d32e0d32e0d32f0b32f0b32f0b3300a3300a3300933109331093320833208333082b3072b4072b4072b5072b5062b6062b7062b7062b80533a08abb07abc06abd06abe06abf06ac105ac304ac404ac604a4a03a52029d9019e301000000000000000000003a49f3a49f3a49f3a59f3a59f3a59f3a59f3a69f3a69f3269f3269f3279f3279f3279f2a79f2a79f2a89f2a89f2a89f2a89f2a99f2a99f2aa9f2aa9f2aa9f2ab9f2ab9f2ab9e2ab9f2ac5d2ad5a2ad592ae582ae542ae522af4f2af4c2af4a2b0492b0472b1452b1432b1412b23f2b23e2b33c2b33a2b4382b5362b5352b6342b7312b842ab93eaba3aaba37abb37abc34abe32abf2fac02fac12ea432da452ca462aa4b27a4f25a53249d9239e322000000000000000000003a4a73a4a73a4a73a5a73a5a73a5a73a5a73a6a73a6a7326a7326a7327a7327a7327a72a7a72a7a72a7a72a8a72a8a72a8a72a9a72a9a72aaa72aaa72aaa72aaa72aba72aba722ba722ba722ca722ca722ca722da722da722da722ea722ea722fa722fa722fa7230a7 (i-3436)) else
    (entry 20 0x9410c9440c9480c94b0c9530c8db0c8650c000001ac9c12f9c1329c1359c1399c93c9c000009439c9479c94c9c94f9c8d49c8db9c8e69c000001acab12fab132ab138ab13bab940ab943ab946ab94cab94fab954ab95aab8e5ab000001acaf12faf132af138af13baf940af943af946af94caf94faf954af95aaf8e5af000000000000000000009bd0c9400c9c20c9460c94b0c9530c9590c9640c000001aa9c1ad9c1309c1339c1369c93a9c93e9c9409c9439c9459c9479c9499c94c9c9509c9549c95b9c9669c000001a9ab1abab1aeab131ab133ab136ab139ab93dab941ab942ab947ab94cab94fab954ab95aab965ab00000000000000000000000002360ca380c9bc0ca3d0ca400c9c40c9c90c9cb0c94f0c9530c95a0c9640c000001a69c1a79c1a99c1ab9c1ae9c1319c1349c9b79c93a9c9bd9c9c09c9439c9459c9479c94a9c94d9c9509c9559c95b9c9669c000002a6ab227ab1a9ab1abab1aeab1b0ab133ab1b7ab9baab9bcab9bfab9c2ab944ab947ab949ab94cab950ab954ab95bab966ab000002a6af227af1a9af1abaf1aeaf1b0af133af1b7af9baaf9bcaf9bfaf9c2af944af947af949af94caf950af954af95baf966af000000000000000000000000000000000000000000000000002a52a2a6292a6272a6272a6262a6252a6252a7262a7272a7212a81d2a81a2a9192a9152a9142aa122aa122aa122ab102ab102ab102ac0f2ac0f2ac0e2ac0d2ad0d2ad0b2ad0b2ae0b2ae0b2ae0a22f0a2af092b0092300923008231082310823207232072330723406234062b609ab709ab708ab907ab907aba07abb06abc06abd05abe05abf05ac104a4204a4403a4603a4a02a4e029d2029d8019e201000003249c3249c2a49c2a49c2a59c2a59c2a59c2a59c2a69c2a69c2a69c2a69c2a69c2279c2279c1a79c1a79c1a89c1a89c1a89c1a89c1a89c1a99c1a99c1a99c1a99c1aa9c1aa9c1aa9c1aa9c1ab9c1ab9c1ab9c1ac9c1ac9922d5c22d5b22e5722e5422f4d22f4d2304a230492314523143232402323e2333a23338ab54ba3649a373ea373ea383fa383da393aa3a37a3b35a3c32a3e30a3f2fa402ea412da432ca452ba462a9c9279cb259cf259d3249d9239632100000324a6324a62a4a62a4a62a5a62a5a62a5a62a5a62a6a62a6a62a6a62a6a62a6a6227a6227a6227a6227a61a7a6228a61a8a61a8a61a8a61a8a61a9a61a9a61a9a61a9a61aaa61aaa61aaa61aba61aba61aba61aca61aca61aca61ada61ada61ada61aea61aea61afa61afa61b0a61b0a61b1a62b3a61b2a61b2a6234a69b5a69b5a69b6a6a37a6a37a69b8a69b9a69baa69bba69bda69bea69c0a69c1a69c3a69c5a69c7a6949a694ca6950a6954a695ba6966a60000000000000000000000000000002a4ab2a4ab2a4ab2a5ab2a5ab2a5ab225ab225ab225ab2a6ab2a6ab2a6ab226ab227ab227ab227ab1a7ab1a8ab1a8ab1a8ab1a8ab1a9ab1a9ab1a9ab1aaab1aaab1aaab1aaab1abab1abab1abab1acab1acab1acab1adab1adab1adab1aeab1aeab1afab1afab1b0ab1b0ab2b3ab2b3ab1b2ab234ab234ab9b5ab9b6ab9b6ab9b7ab9b8aba38ab9b9ab9baab9bbab9bdab9beab9c0ab9c1ab9c3ab9c5ab9c7ab949ab94cab950ab955ab95bab966ab0000000000000000000000000000002a4af2a4af2a4af2a5af2a5af2a5af225af225af225af226af2a6af2a6af226af227af227af227af227af1a8af1a8af1a8af1a9af1a9af1a9af1a9af1aaaf1aaaf1aaaf1abaf1abaf1abaf1abaf1acaf1acaf1adaf1adaf1adaf1aeaf1aeaf1afaf1afaf1b0af1b0af1b1af2b3af234af234af1b4af9b5af9b6af9b6af9b7afa37af9b8af9b9af9baaf9bbaf9bdaf9beaf9c0af9c1af9c3af9c5af9c7af949af94caf950af955af95baf966af000001ad9b1b09b1b39b1b59b1b79b1ba9b1be9b8c39b8c69b8c89b8ca9b94c9b9549b95a9b8e59b0000022eac1b5ac1baac1beac8c3ac (i-4009)))))

def cap1_9 (i : ℕ) : ℕ := pickCue1 i / 524288
def tilt1 (i : ℕ) : Bool := decide (cap1_9 i = 1)

def note1 (i : ℕ) : Sea.Cue :=
  Sea.lnS (pickCue1 i) fun code =>
  Sea.lnS ((code/32768)%16) fun j =>
  Sea.Cue.buildStrict (desk1.book.row i) (boxA1 (code%256)) (boxB1 ((code/256)%128)) (alphaAt1 j) (pivotAt1 j) 40344010 13
def inspect1 (j : ℕ) : Bool :=
  @Sea.verify rowMode1 false (desk1.book.row j) (note1 j) (tilt1 j) 1122
private theorem extend1 (p n : ℕ)
    (u : allN p inspect1 = true) (v : allN n (fun j => inspect1 (p+j)) = true) :
    allN (p+n) inspect1 = true := by
  refine allN_eq.mpr ?_
  intro j hj
  by_cases h : j < p
  · exact allN_eq.mp u j h
  have hx := allN_eq.mp v (j-p) (by omega)
  rwa [show p+(j-p) = j by omega] at hx
private theorem batch1_0 : allN 224 (fun i => inspect1 (0+i)) = true := by decide +kernel
private theorem upto1_224 : allN 224 inspect1 = true :=
  extend1 0 224 (by rfl) batch1_0
private theorem batch1_224 : allN 224 (fun i => inspect1 (224+i)) = true := by decide +kernel
private theorem upto1_448 : allN 448 inspect1 = true :=
  extend1 224 224 upto1_224 batch1_224
private theorem batch1_448 : allN 224 (fun i => inspect1 (448+i)) = true := by decide +kernel
private theorem upto1_672 : allN 672 inspect1 = true :=
  extend1 448 224 upto1_448 batch1_448
private theorem batch1_672 : allN 224 (fun i => inspect1 (672+i)) = true := by decide +kernel
private theorem upto1_896 : allN 896 inspect1 = true :=
  extend1 672 224 upto1_672 batch1_672
private theorem batch1_896 : allN 224 (fun i => inspect1 (896+i)) = true := by decide +kernel
private theorem upto1_1120 : allN 1120 inspect1 = true :=
  extend1 896 224 upto1_896 batch1_896
private theorem batch1_1120 : allN 224 (fun i => inspect1 (1120+i)) = true := by decide +kernel
private theorem upto1_1344 : allN 1344 inspect1 = true :=
  extend1 1120 224 upto1_1120 batch1_1120
private theorem batch1_1344 : allN 224 (fun i => inspect1 (1344+i)) = true := by decide +kernel
private theorem upto1_1568 : allN 1568 inspect1 = true :=
  extend1 1344 224 upto1_1344 batch1_1344
private theorem batch1_1568 : allN 224 (fun i => inspect1 (1568+i)) = true := by decide +kernel
private theorem upto1_1792 : allN 1792 inspect1 = true :=
  extend1 1568 224 upto1_1568 batch1_1568
private theorem batch1_1792 : allN 224 (fun i => inspect1 (1792+i)) = true := by decide +kernel
private theorem upto1_2016 : allN 2016 inspect1 = true :=
  extend1 1792 224 upto1_1792 batch1_1792
private theorem batch1_2016 : allN 224 (fun i => inspect1 (2016+i)) = true := by decide +kernel
private theorem upto1_2240 : allN 2240 inspect1 = true :=
  extend1 2016 224 upto1_2016 batch1_2016
private theorem batch1_2240 : allN 224 (fun i => inspect1 (2240+i)) = true := by decide +kernel
private theorem upto1_2464 : allN 2464 inspect1 = true :=
  extend1 2240 224 upto1_2240 batch1_2240
private theorem batch1_2464 : allN 224 (fun i => inspect1 (2464+i)) = true := by decide +kernel
private theorem upto1_2688 : allN 2688 inspect1 = true :=
  extend1 2464 224 upto1_2464 batch1_2464
private theorem batch1_2688 : allN 224 (fun i => inspect1 (2688+i)) = true := by decide +kernel
private theorem upto1_2912 : allN 2912 inspect1 = true :=
  extend1 2688 224 upto1_2688 batch1_2688
private theorem batch1_2912 : allN 224 (fun i => inspect1 (2912+i)) = true := by decide +kernel
private theorem upto1_3136 : allN 3136 inspect1 = true :=
  extend1 2912 224 upto1_2912 batch1_2912
private theorem batch1_3136 : allN 224 (fun i => inspect1 (3136+i)) = true := by decide +kernel
private theorem upto1_3360 : allN 3360 inspect1 = true :=
  extend1 3136 224 upto1_3136 batch1_3136
private theorem batch1_3360 : allN 224 (fun i => inspect1 (3360+i)) = true := by decide +kernel
private theorem upto1_3584 : allN 3584 inspect1 = true :=
  extend1 3360 224 upto1_3360 batch1_3360
private theorem batch1_3584 : allN 224 (fun i => inspect1 (3584+i)) = true := by decide +kernel
private theorem upto1_3808 : allN 3808 inspect1 = true :=
  extend1 3584 224 upto1_3584 batch1_3584
private theorem batch1_3808 : allN 224 (fun i => inspect1 (3808+i)) = true := by decide +kernel
private theorem upto1_4032 : allN 4032 inspect1 = true :=
  extend1 3808 224 upto1_3808 batch1_3808
private theorem batch1_4032 : allN 224 (fun i => inspect1 (4032+i)) = true := by decide +kernel
private theorem upto1_4256 : allN 4256 inspect1 = true :=
  extend1 4032 224 upto1_4032 batch1_4032
private theorem batch1_4256 : allN 224 (fun i => inspect1 (4256+i)) = true := by decide +kernel
private theorem upto1_4480 : allN 4480 inspect1 = true :=
  extend1 4256 224 upto1_4256 batch1_4256
private theorem batch1_4480 : allN 102 (fun i => inspect1 (4480+i)) = true := by decide +kernel
private theorem upto1_4582 : allN 4582 inspect1 = true :=
  extend1 4480 102 upto1_4480 batch1_4480
theorem paid1 : allN desk1.book.size inspect1 = true := upto1_4582
end Iris71.Certificate.Corridor.Auction.Port
end

section
namespace Iris71.Certificate.Corridor.Auction.Port
open Iris71.Geo Iris71.Geo.Radial
set_option maxHeartbeats 90000000
set_option maxRecDepth 65000
abbrev rowMode3 : Sea.Mode := ⟨1166,0,47275,by decide,by decide,by decide⟩

-- Each row selects a box, one of sixteen tangents and a tilt bit.
private def boxA3 (i : ℕ) : ℕ :=
  (entry 31 0x3f7fab5b2a54ac0b2447d1fe2e2be67843b67168658f04f0966f9460e19cc9c1961fdc82b31559043ab4640874d24c0caf3b70195bd1c02894526032a988004379e600651aa200a19710008dda440068423800a2d11001353fc001e927c001844180024b5a00048b5000052f4c000911a8000ed3f00016f320002d39c0003c4580006d7b0000871c0001040c0001f188000376c0000663000007dbc0000f0e80001c49000036be00006cac0000d4780001a0d0000327a000063540000c298000181f00002f6e00005d3c0000b9a800016b300002cfe0000585c0000ae480001513000029be000052980000a218000140f0000274e00004e3400009b9800013590000267e00004c2c0000978800012d70000257a00004a2400009378000125500002476000048840000903800011ed000023a6000046e400008cf80001185000022d600004544000089b8000111d00002206000043a40000867800010b500002136000042040000833800010330000203200003f9400007e580000fb100001f2e00003d8c00007a480000f1500001df600003b84000076380000e9300001cf20000363c00006a080000cbf0000181200002e8400005c380000b530000160a00002b44000055b80000a83000014d2000028d4000050d80000a01000013ce0000273400004d98000097f00001296000024c4000048b800008fd000011c600002324000045780000895000010f60000218400004238000082d0000102600001fe400003ef800007c500000f5600001e4400003bb8000075d00000e8600001ca40000387800006f500000db600001b0400003538000068d00000cb2000018fc0000305800005d700000b7a0000168c00002c48000056700000aaa000014840000283800004ed000009720000127c00002428000046b000008a2000010dc000020e800004030000079e00000ed400001c080000367000006be00000d34000019980000319000005fe00000b940000165800002b10000052e000009f400001318000026100000492000008bc000010a800001fb000003c20000071c00000d680000193000002f20000057c00000a280000000 (i-0))
private def boxB3 (i : ℕ) : ℕ :=
  (entry 19 B16.x10 (i-0))
private def alphaAt3 (i : ℕ) : ℕ :=
  (entry 31 B16.x53 (i-0))
private def pivotAt3 (i : ℕ) : ℕ :=
  (entry 32 0xa0a4b0008cf5d0007bb930006ca0f0005f68d00053d5100049b1500040cfc00039083000323790002c3f000027039000226d90001e4300001a8fa00017519000 (i-0))
private def pickCue3 (i : ℕ) : ℕ :=
  (if i < 2291 then (if i < 1145 then (if i < 572 then (entry 20 0xe9da3e9ea3ea0a3ea2a3e24a3e26a3000000000000000000000000000000000000000000000000000000000000e9ba3e9da3e9ea3ea0a3ea2a3e24a3e26a3000000000000000000000000000000000000000000000000000000000000e9ab4e9cb4e9eb4ea0a3ea2a3e24a3e26a3000000000000000000000000000000000000000000000000000000000000e9ab6e9cb6e9eb6ea0b6ea1b6e24b6e25b6000000000000000000000000000000000000000000000000000000000000e9abce9cbce9ebcea0bcea1bce24bce25bc00000000000000000000000000000000000000000000000000000000000000000e9abee9cbee9ebeea0beea1bee24bee25be00000000000000000000000000000000000000000000000000000000000000000e9ac0e9cc0e9ec0ea0c0ea1c0e24c0e25c000000000000000000000000000000000000000000000000000000000000000000e9ac2e9cc2e9ec2ea0c2ea1c2e24c2e25c200000000000000000000000000000000000000000000000000000000000000000e9ac3e9cc3e9ec3ea0c3ea1c3e24c3e25c30000000000000000000000000000000000000000000000000000000000000000000000f18c4e9ac4e9bc4e9dc4e9ec4ea0c4ea1c4e24c4e25c40000000000000000000000000000000000000000000000000000000000000000000000f18c5e9ac5e9bc5e9dc5e9ec5ea0c5ea1c5e24c5e25c50000000000000000000000000000000000000000000000000000000000000000000000f18c6e9ac6e9bc6e9dc6e9ec6ea0c6ea1c6e24c6e25c60000000000000000000000000000000000000000000000000000000000000000000000f18c7e9ac7e9bc7e9dc7e9ec7ea0c7ea1c7e24c7e25c70000000000000000000000000000000000000000000000000000000000000000000000f18c8e9ac8e9bc8e9dc8e9ec8ea0c8ea1c8e24c8e25c80000000000000000000000000000000000000000000000000000000000000000000000f18c9e9ac9e9bc9e9dc9e9ec9ea0c9ea1c9e24c9e25c90000000000000000000000000000000000000000000000000000000000000000000000f97a3f98a3f1aa3f1ca3f1da3f1fa3f22a3ea3a3fad04fae03fb003f3003f3003f3103f3103f3203f3203f3203f3203f3303f3303f3303f3303f3403f3402f3502f3502f3502f3602f3602f3602f3602f3702f3702f3702f3702f3802f3802f3802f3802f3902f3902f3902f3a02f3a02f3a02f3b02f3b020000000000000000000000000000000000000000000000000000000000000000000000000000000000000f97b1f18b1f19b1f1bb1f1db1f1eb1f21b1ea2b1ea3b1ea4b1ea6b1ea6b1ea6b1ea7b1e27b1e27b1e27b1e28b1e28b1e28b1e28b1e28b1e29b1e29b1e29b1e2ab1e2ab1e2ab1dabb1dabb1dabb1dabb1dacb1dacb1dacb1dacb1dacb1dadb1dadb1dadb1dadb1d2eb1d2eb1d2eb1d2eb1d2fb1d2fb1d2fb10000000000000000000000000000000000000000000000000000000000000000000000000000000000000f97bcf98bcf1abcf1bbcf1dbcf1ebcf21bcea2bcea3bcea4bcea5bcea6bcea6bcea7bce27bce27bce27bce27bce28bce28bce28bce28bce29bce29bce29bce2abce2abce2abcdabbcdabbcdabbcdabbcdabbcdacbcdacbcdacbcdacbcdacbcdadbcdadbcdadbcdadbcd2ebcd2ebcd2ebcd2ebcd2fbcd2fbc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000f97c4f98c4f1ac4f1bc4f1dc4f1ec4f21c4ea2c4ea3c4ea4c4ea5c4ea6c4ea6c4ea7c4e27c4e27c4e27c4e27c4e28c4e28c4e28c4e28c4e29c4e29c4e29c4e2ac4e2ac4e2ac4dabc4dabc4dabc4dabc4dabc4dacc4dacc4dacc4dacc4dacc4dadc4dadc4dadc4d2dc4d2ec4d2ec4d2ec4d2ec4d2fc4d2fc4000000000000000000000000000000000000000000000000000000000000000000000000000 (i-0)) else
    (entry 20 0xda3a3da5a3da7a3e2e04e2e04e2f04e2f04e2f04e2f04e3004e3004e3004e3004e3104e3104e3104e3104e3204e3204e3204e3304d2ca3d2ca3d2da3d2da3d2da3d2da3d2da3caea3caea3caea3caea3cafa3cafa3cafa3cafa3cb0a3cb0a3cb0a3cb1a3cb1a3cb1a3cb2a3cb2a3cb3a3cb3a3cb4a3cb4a3c35a3c35a3c36a3c36a3c37a3cbf17cbf17cc017cc017cc117cc117cc217cc217c4317c4417c4417c4517c4617c4617c4717c4817c4917c4a17c4b17bcd17bce17bd017bd717b6117aeb1700000e1bb1d9db1d9fb1da0b1da2b1da4b1d26b1d26b1d26b1d27b1d27b1d27b1d27b1d27b1d28b1d28b1d28b1d28b1d29b1d29b1d29b1d29b1d2ab1d2ab1d2ab1d2bb1d2bb1d2bb1d2bb1cabb1cabb1cacb1cacb1cacb1cacb1cacb1cadb1cadb1cadb1cadb1caeb1caeb1caeb1caeb1cafb1cafb1cafb1cafb1c30b1c30b1c30b1c31b1c31b1c31b1c32b1c32b1c33b1cbd8ccbe8bcbe8acbf88cbf86c4085c4183c4182c4281c437fc437dc447bc4579c4677c4775c4874c4972c4a70c4b6fbcd6ebce6cbd06bbd765b6162b6c6000000e1bbcd9dbcd9fbcda0bcda2bcda4bcd26bcd26bcd26bcd27bcd27bcd27bcd27bcd27bcd28bcd28bcd28bcd28bcd28bcd29bcd29bcd29bcd2abcd2abcd2abcd2abcd2bbcd2bbcd2bbccabbccabbccabbccacbccacbccacbccacbccacbccadbccadbccadbccadbccaebccaebccaebccaebccafbccafbccafbcc30bcc30bcc30bcc30bcc31bcc31bcc32bcc32bcc33bcc33bcc34bcbb4bcbb5bcbb5bcbb6bcbb7bcbb8bcbbabcbbcbcbbdbcb3fbcb40bcb42bcb43bcb45bcb46bcb48bcb4abcb4cbcb4ebcb50bcadabcae5bcaf0bc00000e1aa3e1ca3e1da3e1fa3e21a3e22a3e24a3eac05ead04eae04eae04eae04eaf04eaf04eaf04eb004eb004eb004eb104eb104eb104eb204eb204e3203eb204eb303e3303e3303d2da3d2da3d2da3d2ea3d2ea3d2ea3d2ea3d2fa3d2fa3d2fa3d30a3d30a3d30a3cb1a3cb1a3cb1a3cb2a3e3902e3902e3902e3a02e3a02e3a02e3b02e3b02e3b02e3c02e3d02e3d02e3e02e3e02e3f02e3f02cc417cc417cc517dc202dc302dc302dc402c4917c4a17c4b17c4c17d4a01d4b01bd117bd317bd617a5ca3a61a3a68a3a73a300000e1bb1e1cb1e1eb1e20b1e22b1e23b1da4b1da5b1da5b1da6b1da6b1da6b1da7b1da7b1da7b1da8b1da8b1da8b1da8b1da8b1da9b1da9b1da9b1d29b1d2ab1d2ab1d2ab1d2bb1d2bb1d2bb1d2cb1d2cb1d2cb1d2cb1d2db1d2db1d2db1d2db1caeb1caeb1caeb1caeb1cafb1cafb1cafb1cb0b1cb0b1cb0b1cb0b1cb1b1c31b1c32b1c32b1c36a7cbf7fcbf7ecc07bcc17acc178cc276cc374cc374cc473cc571cc56fcc66fc476ec486cc496bc4a6ac4c68c4d67c4f65bd166bd363bd561a5ca3a61a3a68a3a73a300000e1bbce1cbce1ebce20bce22bcda3bce24bcda5bcda5bcda6bcda6bcda6bcda6bcda7bcda7bcda7bcda8bcda8bcda8bcda8bcda9bcda9bcda9bcd29bcd2abcd2abcd2abcd2bbcd2bbcd2bbcd2cbcd2cbcd2cbcd2cbcd2dbcd2dbcd2dbcd2dbccadbccaebccaebccaebccaebccafbccafbccafbccb0bccb0bccb0bccb1bcc31bcc31bcc32bcc32bcc33bcc33bcc34bcbb4bcbb5bcbb6bcbb7bcb38bcb39bcb3abcb3cbcb3fbcb41bcac3bcac5bcac7bcacabcaccbcacfbcad1bcad4bca58bca5cbca61bca68a3a73a30000000000e1ac4e1bc4e1dc4e1ec4e20c4e22c4da3c4e24c4da5c4da5c4da5c4da6c4da6c4da6c4da7c4da7c4da7c4da8c4da8c4da8c4da8c4da9c4da9c4da9c4d29c4d2ac4d2ac4d2ac4d2bc4d2bc4d2bc4d2cc4d2cc4d2cc4d2cc4d2dc4d2dc4d2dc4d2dc4cadc4caec4caec4caec4caec4cafc4cafc4cafc4cb0c4cb0c4cb0c4cb1c4c31c4c31c4c32c4c32c4c33c4c33c4c34c4bb4c4bb5c4bb6c4bb7c4b38c4b39c4b3ac4b3cc4b3fc4b41c4ac3c4ac5c4ac7c4acac4accc4acfc4ad1c4ad4c4a58c4a5cc4a61c4a68c4a73c400000e9ba3 (i-572))) else
    (if i < 1718 then (entry 20 0xbaec1bafc1bafc1bafc1bb0c1bb0c1bb0c1bb1c1bb1c1bb1c1bb1c1bb2c1bb2c1bb3c1bb3c1bb4c1bb5c1bb5c1bb6c1b37c1b38c1b38c1b39c1b3ac1b3cc1b3ec1b3fc1b40c1b42c1b43c1ac5c1ac7c1ac9c1acbc1ad5c1ae1c1aecc1000000000059bac51dac51eac520ac522ac524ac524ac4a4ac4a4ac4a4ac4a5ac4a5ac4a5ac4a6ac4a6ac4a7ac4a7ac4a7ac4a7ac4a7ac4a8acdaaacd2aacd2baccabaccabaccabacc2bacc2cacc2cacc2cacc2cacc2dacc2dacc2dacc2dacc2eacc2eacbaeacbafacbafacbafacbb0acbb0acbb0acbb1acbb1acc31acc31acc32acbb2acbb3acbb3acbb4acbb5acbb5acbb6acbb7acbb8acbbc9fbbd9cbbe9abbf97bc095bc292bc391bc48fbc58dbc78bbc889bca84b4c81b5178b596fadf6caea69000000000059bba59dba51eba520ba522ba524ba524ba524ba4a4ba4a4ba4a5ba4a5ba4a5ba4a6ba4a6ba4a6ba4a7ba4a7ba4a7ba4a7ba4a7ba4a8ba4a8bad2bbad2bbad2bbacabbacabbac2cbac2cbac2cbac2cbac2cbac2dbac2dbac2dbac2ebac2ebac2ebabaebabafbabafbabafbabb0babb0babb0babb1bac31bac31babb2babb2babb3babb3babb4babb4babb5babb6babb6bab37bab38bab39bab3abab3bbab3dbab3fbab40bab42baac3baac5baac7baac9baaccbaacfbaad6baadbbaae2baaedba000000000059cc151dc151fc1520c1522c1523c1524c1524c14a4c14a4c14a5c14a5c14a6c14a6c14a6c14a6c14a7c14a7c14a7c14a7c14a7c14a8c14a8c1d2bc1d2bc1d2bc1cabc1cabc1c2cc1c2cc1c2cc1c2cc1c2cc1c2dc1c2dc1c2dc1c2dc1c2ec1c2ec1baec1bafc1bafc1bafc1bb0c1bb0c1bb0c1bb1c1c31c1c31c1bb2c1bb2c1bb3c1bb3c1bb4c1bb4c1bb5c1bb6c1bb6c1b37c1b38c1b39c1b3ac1b3bc1b3dc1b3fc1b40c1b42c1ac3c1ac5c1ac7c1ac9c1accc1acfc1ad6c1adbc1ae2c1aedc1000000000059b8e59d8e59e8e5a08e5a28e5238e5a7075a9065aa065ab055ad05e2f08db106db306db704dba04d3e03d4202d4602bcd17cce01b5517b5917b6017aea170000059aae59cae59dae59fae521ae522ae523ae524aeda8aed29aecaaaecacaec2daec2faec30aebb4aec3e93c428dbc487bc780bc97cbcd75bcf71bd26db556bb5968b6066b6a640000059aba59cba59dba59fba5a1ba522ba523ba524bada8bad29bacaabacabbac2dbac2fbac30babb4bab38bab3ebaac2baac5baacabaaccbaacfbaad3baad7baadcbaae3baaeeba000000000059ac159cc159dc159fc15a0c1522c1523c1524c1da8c1d29c1caac1cabc1c2dc1c2fc1c30c1bb4c1b38c1b3ec1ac2c1ac5c1acac1accc1acfc1ad3c1ad7c1adcc1ae3c1aeec100000ab5b0a4bb09e7b000000ab5bca4bbc9e7bc00000b38b0a4db09e8b000000ababca4dbc9e8bc00000b3db0acfb0a68b000000babbcb3dbcacfbca68bc00000bafa3b3ea3ad2a3a69a300000baeb1b40b1ad2b1a69b100000bb1bcb40bcad2bca69bc00000c25b0bacb0bb6b0b45b0ad5afa69a30000000000c25bcbacbcbb6bcb45bcad5bca69bc0000000000c28b0bb0b0bbcb0b47aaad6a3aeaa30000000000c28bcbb0bcbbcbcb47bcad6bcaeabc0000000000ca1a3ca3a3ca4a3c28a3c2aa3c2ea3c35a3bbda3b48a3ad6a3aeba30000000000ca0b1ca2b1ca4b1c27b1c29b1c2cb1bb2b1bbbb1b48a3ad6a3aeba30000000000ca0bcca2bcca4bcc27bcc29bcc2cbcbb2bcbbbbcb48bcad6bcaebbc0000000000d21a3d23a3ca8a3caba3c31a3bbaa3bc4a3b4da3adba3aeca30000000000d21b1d22b1ca7b1caab1c2eb1bb8b1bc4a3b4da3adba3aeca30000000000d21bcd22bcd24bcca7bccaabcc2ebcbb8bcbc3bcb4dbcadbbcaecbc00000da1a3d24a3d27a3caca3c33a3bbca3bc6a3b50a3adda3aeda300000da0b1d23b1ca6b1cabb1c30b1bbca3bc6a3b50a3adda3aeda300000da0bcd23bcca6bccabbcc30bcbb9bcb45bcb4fbcaddbcaeebc00000e1ba3e1da3d9ea3da0a3 (i-1145)) else
    (entry 20 0x328ba32cba2b2ba9bbbaa45baa51ba9dcba9e7ba000000000032c8ea338ea3b8eac38ea498ea528e9dc8e9e78e000000000032baea31aea3aaeac2aea49aea52aea5cae9e7ae00000000002abbaa31baa39baac2baa49baa52baa5dba9e7ba00000000003a78e32c8e3318eb388eabf8eaca8ea578e9e88e0000000000000003a4ae328ae32bae32dae332aeab9aea40aeacaaea57ae9e89400000000003a3ba3a4ba3a8ba32bba32dba332baab9baa40baacabaa57baa68ba0000000000421ac424ac3a5ac3a5ac3a5ac3a5ac3a5ac3a6ac3a6ac3a6ac3a6ac3a7ac3a7ac3a7ac3a7ac3a7ac3a8ac3a8ac3a8ac3a8ac3a8ac3a9ac3a9ac3a9ac3a9ac3a9ac3a9ac3aaac3aaac3aaac3aaac3aaac3aaac3abac3abac3abac3abac3abac3acac3acac3acac3acac3acac3adac32dac3adac3aeac32eac32eac32eac32fac32fac32fac330ac330ac330ac331ac331ac331acab3acab3acab4acab5acab5acab6acab6acab7acab8acab8acab9acabaacabaacabbacabcacabdacabeacabfacac0acac1acac3acac5acac7acac8acacaacacd9ea57939e8900000000000421ba423ba3a3ba3a3ba3a3ba3a3ba3a4ba3a4ba3a4ba3a4ba3a5ba3a5ba3a5ba3a5ba3a6ba3a6ba3a6ba3a7ba3a7ba3a7ba3a7ba3a7ba3a8ba3a8ba3a8ba3a9ba3a9ba3a9ba3a9ba3aaba3aaba3abba32bba32bba32bba32bba32bba32cba32cba32cba32cba32dba32dba32dba32dba32eba32eba32eba32eba32fba32fba32fba330ba330ba330ba331babb2bab32bab33bab33bab34baab5baab5baab6baab7baab7baab8baab9baab9baababaabbbaabcbaabdbaabebaabfbaac0baac1baac3baac5baac7baac8baacabaaccbaa57baa69ba0000049eac49fac4a1ac422ac424ac426ac428ac3aaac3acac3adac3afacb32acb34acab6acb3facacb98a578da68830000049eba49fba4a1ba422ba424ba426ba428ba3aaba3abba3adba3afbab32baab6bab3fbaacabaad8baa6aba0000049ec149fc14a1c1422c1424c1426c1428c13aac13abc13adc13afc1b32c1ab6c1b3fc1acac1ad8c1a6ac10000049eac49fac4a1ac4a3ac4a4ac426ac428ac42aac42baccafacbb0acb32acb37acb40a2b4993ad389ade7fa69780000049eba49fba4a1ba4a2ba4a4ba426ba428ba42aba42bba3adbabb0bab31bab33bab36baab8bab3fbaac9baad4baae0baaebba0000049ec149fc14a1c14a2c14a4c1426c1428c142ac142bc13adc1bb0c1b31c1b33c1b36c1ab8c1b3fc1ac9c1ad4c1ae0c1aebc10000051dac51fac4a1ac4a2ac4a2ac4a3ac4a3ac4a3ac4a3ac4a4ac4a4ac4a4ac4a4ac4a5ac4a5ac4a5ac4a6ac4a6ac4a6ac4a7ac4a7ac4a7ac4a7ac428ac428ac428ac428ac429ac429ac429ac42aac42aacd2daccadaccadaccadacc2dacc2dacc2dacbadacbaeacbaeacbaeacbafacbafacbafacbb0acbb0acbb0acbb1acbb1acbb1acbb1acbb2acbb2acbb3acbb3acbb4acbb4acbb5acbb6acbb6acbb7acb38acb39acb3aacbbea1bbfa0bc09dbc19bbc298b4396b4593b4691b4890b4a8db4c8bb547fade74ae96f0000051dba51fba520ba4a2ba4a2ba4a3ba4a3ba4a3ba4a3ba4a4ba4a4ba4a4ba4a4ba4a4ba4a5ba4a5ba4a5ba4a6ba4a6ba4a7ba4a7ba4a7ba4a7ba4a7ba428ba428ba428ba428ba429ba429ba42aba42aba42abad2dbacadbacadbacadbac2dbac2dbac2dbabadbabaebabaebabaebabafbabafbabafbabb0babb0babb0babb1babb1babb1babb1babb2babb2babb3babb3babb4babb5babb5babb6bab37bab38bab38bab39bab3abab3cbab3ebab3fbab40bab42bab43baac5baac7baac9baacbbaad5baae1baaecba0000051dc151fc1520c14a2c14a2c14a3c14a3c14a3c14a3c14a3c14a4c14a4c14a4c14a4c14a5c14a5c14a5c14a6c14a6c14a7c14a7c14a7c14a7c14a7c1428c1428c1428c1428c1429c1429c142ac142ac142ac1d2dc1cadc1cadc1cadc1c2dc1c2dc1c2dc1badc1baec1baec1 (i-1718)))) else
    (if i < 3436 then (if i < 2863 then (entry 20 0x2b2a92b2a92b3a92b3a9b35a9ab5a9ab5a9ab6a9a37a9a38a9a39a9a3aa9a3ba9a3ca9a3da9a3fa9abea9ac0a9a41a9a43a9a44a9a46a9a48a9a51a9a5ca99e79900000000004a1b9422b9424b93a5b93a5b93a5b93a6b93a6b93a6b93a7b9327b9327b9327b9328b9328b9328b9329b9329b9329b932ab932ab932ab932bb932bb932bb932cb932cb932cb932cb932db932db932db932eb932eb932eb932fb92afb92afb92b0b92b0b92b1b92b1b92b2b92b2b92b3b92b3b9b35b9ab5b9ab6b9a37b9a37b9a38b9a39b9a3ab9a3cb9a3db9a3eb9abeb9abfb9a41b9a42b9a44b9a46b9a48b9a51b9a5db99e8b900000000004a1bf422bf424bf3a5bf3a5bf3a5bf3a6bf3a6bf3a6bf327bf327bf327bf327bf328bf328bf328bf329bf329bf329bf32abf32abf32abf32bbf32bbf32bbf32cbf32cbf32cbf32cbf32dbf32dbf32dbf32ebf32ebf32ebf32fbf2afbf2afbf2b0bf2b0bf2b1bf2b1bf2b2bf2b2bf2b3bf2b3bfab5bfab5bfab6bfa37bfa37bfa38bfa39bfa3abfa3cbfa3dbfa3ebfabebfabfbfa41bfa42bfa44bfa46bfa48bfa51bfa5dbf9e8bf00000000000000000000422a93a3a93a3a93a4a93a4a93a4a93a4a93a5a93a5a93a5a93a5a93a5a93a6a93a6a93a6a93a7a93a7a93a7a93a7a93a8a93a8a93a8a93aa5a3aa573ab563ab533ab513ab503ac4f3ac4d3ac4c3ac4b3ad4a3ad483ad473ad453ae443ae423ae413af403af3e3af3d3b03c3b03b3b03b3b1383b1373b1363b2353b2343b2333b3323b3313b4303b4303b530bb63cbb63bbb739bb836bb833b3931b3a30bba32bbb30bbc2eb3e2eb3f2db402cb412bb4229b4429b4527b4726b4926acf24ad922ae42100000000000000000000422b53a3b53a3b53a4b53a4b53a4b53a4b53a5b53a5b53a5b53a5b53a5b53a6b53a6b53a6b53a6b53a7b53a7b53a7b53a7b53a8b53a8b53a8b53a9b53a9b5329b5329b532ab532ab532ab532ab532ab532bb532bb532bb532bb532cb532cb532cb532cb532db532db532db532eb532eb532eb532fb532fb532fb5330b52b0b5bb3b5b33b5b33b5ab3b5ab4b5ab4b5ab5b5ab6b5ab7b5ab8b5a39b5a3ab5ab9b5abab5abbb5abdb5abeb5ac0b5ac1b5ac3b5ac4b5ac6b5a49b5a4bb5a52ada5d959e8910000000000000004a1b9422b9423b9423b93a4b93a4b93a4b93a4b93a5b93a5b93a5b93a5b93a5b93a6b93a6b93a6b93a6b93a7b93a7b93a7b93a7b93a8b93a8b9328b9329b9329b9329b9329b932ab932ab932ab932ab932ab932bb932bb932bb932bb932bb932cb932cb932cb932db932db932db932eb932eb932eb932fb932fb92afb9330b92b0b9bb3b9b33b9b33b9ab3b9ab4b9ab4b9ab5b9ab6b9ab7b9ab7b9ab7b9ab8b9ab9b9abab9abbb9abdb9abeb9ac0b9ac1b9ac3b9ac5b9a47b9a49b9a4bb9a52b9a5db9a68b900000000004a0bf4a1bf3a2bf3a3bf3a4bf3a4bf3a4bf3a4bf3a5bf3a5bf3a5bf3a5bf3a6bf3a6bf3a6bf3a7bf3a7bf3a7bf3a7bf3a7bf3a8bf3a8bf3a8bf329bf329bf32abf32abf32abf32abf32abf32bbf32bbf32bbf32bbf32cbf32cbf32cbf32cbf32dbf32dbf32dbf32ebf32ebf32ebf32fbf32fbf330bf2b0bf2b0bfbb3bfb33bfb33bfab3bfab4bfab4bfab5bfab6bfab7bfab7bfab7bfab8bfab9bfababfabbbfabdbfabebfac0bfac1bfac3bfac5bfa47bfa49bfa4bbfa52bfa5dbfa68bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d18e9668e000002b1ae9c0ae9d1ae9e6ae000002b1ba9c0ba9d1ba9e6ba000002b38e2b88ea458e9d58e9e68e0000032dae2b2ae2b7aea45ae9d5ae9e6ae0000032dba2afba2b2ba93cbaa45ba9d5ba9e6ba000000000000000a438e9d18e9dc8e9e78e0000032aae32fae9baaea43aea51ae9dcae9e7ae (i-2291)) else
    (entry 20 0x230b3231b3231b3232b3232b3b35b3ab5b3a35b3a36b3a37b3a37b3a38b39b9b39bbb3a3ab3a3cb3a3db3a3fb3a40b3a41b39c3b39c5b39c7b39cdb39d0b39d5b39dbb39e6b300000000000000000000324b83a5b83a5b83a5b8326b8326b8326b82a6b82a6b82a7b82a7b82a7b82a7b82a8b82a8b82a8b82a9b82a9b822ab822ab822ab822ab822bb822bb822bb822bb822cb822cb822cb822db822db822db822eb822eb822fb822fb822fb8230b8230b8231b8231b8232b8232b8b35b8ab5b8a35b8a36b8a37b8a37b8a38b89b9b89bab89bcb89bdb8a3db8a3fb8a40b89c2b89c3b89c5b89c7b89cab89d0b89d5b89dbb89e7b800000000000000000000324bd3a5bd3a5bd325bd326bd326bd326bd2a6bd2a6bd2a7bd2a7bd2a7bd2a7bd2a8bd2a8bd2a8bd2a9bd2a9bd22abd22abd2aabd22abd22bbd22bbd22bbd22bbd22cbd22cbd22cbd22dbd22dbd22dbd22ebd22ebd22fbd22fbd22fbd230bd230bd231bd231bd232bd232bdb35bdab5bda35bda36bda37bda38bda38bd9b9bd9bbbda3abda3bbda3dbda3fbda40bd9c2bd9c3bd9c5bd9c7bd9cabd9d0bd9d5bd9dbbd9e7bd00000000000000000000000000000000000000000000000000000008c3548c6548c8548cb54954549655400000230ab236ab239ab23bab8c3ab8c6ab8c8ab9ccab95bab966ab00000230b9236b9239b923bb98c3b98c6b98c8b99ccb995bb9966b9000002af54234549bb5494254947549505495b5496654000002aeab233ab938ab93cab941ab948ab9d0ab9dbab9e6ab000002aeb92b0b91b5b993ab9941b99c7b99d0b99dbb99e6b9000000000000000000009ba549c2549c9549d05495b5496654000002abab2b0ab9b7ab9bcab9c2ab9c9ab9d0ab9dbab9e6ab00000328b92a9b92abb92adb91b1b91b4b99bbb99c2b99c9b99d0b99dbb99e6b90000000000000002ab542b0542b5542ba54a40549c7549d0549db549e6540000000000327ab2abab231ab236aba3bab9c0ab9c3ab9c8ab9d1ab9dbab9e6ab00000000002a7b92abb922eb9233b9a39b99c0b99c3b99c8b99d1b99dcb99e7b900000000003a4a9324a92a5a92a5a92a5a92a6a92a6a92a6a92a7a92a7a92a7a92a7a92a8a92a8a92a8a92a8a92a9a92a9a92a9a92aaa92aaa92aba92aba92aba92aba92aca92aca92aca92aca92ada92ada92ada92ada92aea92aea92aea92afa92afa92afa92b0a92b0a92b0a92b1a92b1a92b1a92b2a92b2a92b3a92b3a92b4a92b5a92b5a92b6a9a37a9a38a9a38a9a39a9a3aa9a3ba9a3da9a3ea9a3ea9a3fa9a41a9a42a9a44a9a46a9a48a99d1a99dca99e7a9000000000000000423b9424b9324b92a5b92a5b92a5b92a6b92a6b92a6b92a7b92a7b92a7b92a7b92a7b92a8b92a8b92a8b92a9b92a9b92a9b92aab92aab92aab92abb92abb92abb92abb92abb92acb92acb92acb92adb92adb92adb92adb92aeb92aeb92aeb92afb92afb92afb92b0b92b0b92b0b92b1b92b1b92b2b92b2b92b3b92b3b92b4b92b4b92b5b92b6b92b6b9a37b9a38b9a39b9a3ab9a3bb9a3db9a3eb9a3eb9a3fb9a41b9a42b9a44b9a46b9a48b9a51b99dcb99e7b9000000000000000423bf3a4bf324bf2a5bf2a5bf2a5bf2a5bf2a6bf2a6bf2a7bf2a7bf2a7bf2a7bf2a7bf2a8bf2a8bf2a8bf2a8bf2a9bf2a9bf2aabf2aabf2aabf2abbf2abbf2abbf2abbf2acbf2acbf2acbf2acbf2acbf2adbf2adbf2adbf2aebf2aebf2aebf2afbf2afbf2afbf2b0bf2b0bf2b0bf2b1bf2b1bf2b2bf2b2bf2b3bf2b3bf2b4bf2b4bf2b5bf2b6bf2b6bfa37bfa38bfa39bfa3abfa3bbfa3dbfa3ebfa3ebfa3fbfa41bfa42bfa44bfa46bfa48bfa51bf9dcbf9e7bf0000000000421a9000003a4a93a5a93a5a93a5a93a6a9326a9326a9327a9327a9327a9328a9328a9328a9329a9329a9329a9329a932aa932aa932ba932ba932ba932ca932ca932ca932ca932da932da92ada92aea932ea92aea92afa92afa92afa92b0a92b0a92b1a92b1a9 (i-2863))) else
    (if i < 4009 then (entry 20 0x8c6b88c9b88ccb894fb895ab8965b80000022ebd1b5bd1babd1bebd8c3bd8c6bd8c9bd8ccbd94fbd95abd965bd0000022aa522ea51b2a51b5a51b8a593da5940a5942a5945a59c7a594ca5954a595ba5966a50000022bb822fb8231b81b5b8939b893cb8940b8942b8945b8947b89ccb8954b895bb8966b800000229a522da522fa51b2a51b6a59b9a59bca59bfa59c3a59c7a59cda59d0a59d5a595ba5966a5000002a8b822ab822cb822fb81b2b81b5b89b8b89bbb89bfb89c1b89c4b89c9b89d0b89d4b89dbb8966b800000327bd22abd22cbd22fbd1b2bd1b5bd9babd9bfbd9c1bd9c4bd9c6bd9c9bd9d0bd9d4bd9dbbd966bd0000000000000000000000000000002a6282a6282a7282a7282a7282a8282a8282a8282a9282a9282aa282aa282aa282ab282ab2822c2822c2822c2822d2822d2822d2822d2822e2822e2822e2822f2822f2822f2823028230282302823028231282312823228232282322823328233282342823428234282352823628236282372823728a3828a3928a3a28a3b28a3c28a3d28a3f289c028a4028a41289c4289c5289c7289cc289d42895b289662800000000000000000000326a8326a8326a8326a82a6a8226a8226a8227a8227a8227a8227a8228a8228a8229a8229a8229a822aa81aaa81aaa81aba81aba81aba81aba81aca81aca81aca81aca81ada81ada81aea81aea81aea81afa81afa81afa81b0a81b0a81b1a81b1a81b2a81b2a81b2a81b3a81b3a81b4a81b5a8a36a89b6a89b7a89b8a89b8a89b9a89baa89bca89bda89bea89c0a89c0a89c1a89c3a89c5a89c7a89cca89d0a89d5a89dba89e6a8000000000000000000003a5b83a5b83a6b8326b8326b8326b82a6b82a6b82a6b82a7b8227b8227b8227b8228b8228b8228b8229b8229b822ab822ab822ab822ab822bb822bb822bb822bb822cb822cb822cb81adb81adb81adb81aeb81aeb81aeb81afb81afb81b0b81b0b81b0b81b1b81b1b81b2b81b2b81b3b81b3b81b4b81b4b81b5b8ab7b8a37b89b7b89b8b89b9b89bab89bbb89bdb89beb89bfb89c0b89c1b89c3b89c5b89c7b89c9b89d0b89d5b89dbb89e6b8000000000000000000003a5bd3a5bd3a6bd326bd326bd326bd326bd327bd327bd327bd327bd2a7bd2a7bd2a8bd2a8bd2a8bd2a8bd229bd229bd22abd22abd22abd22bbd22bbd22bbd22bbd22cbd22cbd22cbd1adbd1adbd1adbd1aebd1aebd1aebd1afbd1afbd1b0bd1b0bd1b0bd1b1bd1b1bd1b2bd1b2bd1b3bd1b3bd1b4bd1b4bd1b5bdab7bda37bd9b7bd9b8bd9b9bd9babd9bbbd9bdbd9bebd9bfbd9c0bd9c1bd9c3bd9c5bd9c7bd9c9bd9d0bd9d5bd9dbbd9e6bd0000000000000003a5203a5203a6203a61f3261f3261f3271e3271d3271e3271c3281a328193281832915329163291432a1332a1132b1032b1032c0f32c0f32c0f32c0e32d0e32d0d32d0d32d0b32e0b32e0b32e0b32f0a32f0a32f0a33009330093300933108331083320833208333072b3072b4072b4062b5062b5062b6062b7052b705b3908b3a07abb06abd05abd06abe05abf05ac105a4304ac404ac603a4a03a52029d9019e301000000000000000000003a4a83a4a83a4a83a4a83a5a83a5a83a5a8325a8325a8326a8326a8326a82a6a82a7a82a7a82a7a82a7a82a8a82a8a82a8a82a9a82a9a82aaa82aaa82aaa82aaa82aba82ac5f2ac5d2ad5c2ad5b2ad582ae562ae542ae512af4d2af4c2af4a2b0472b0442b1432b1412b2402b23d2b23b2b3392b3382b4362b5352b5332b632ab742ab840ab93baba37abb35abb35abc32abe30abf2fac02eac12da432ca452aa4729a4b26a4f25a53249d9239e322000000000000000000003a4b33a4b33a4b33a4b33a5b33a5b33a5b33a5b3325b3326b3326b3326b32a6b32a7b32a7b32a7b32a7b32a8b32a8b32a8b32a9b32a9b32a9b322ab32aab32aab322bb322bb322bb322bb322cb322cb322cb322db322db322db322eb322eb322fb322fb322fb3230b3 (i-3436)) else
    (entry 20 0x9410c9c40c9480c94b0c9530c8db0c8660c000001aca61b0a61b3a61b6a61b9a693ca600000943a6947a694ca6950a68d4a68dba68e6a6000001acb71afb71b2b71b8b793cb7940b7944b7946b794cb794fb7954b795ab78e5b7000001acbb1afbb1b2bb1b8bb93cbb940bb944bb946bb94cbb94fbb954bb95abb8e5bb000000000000000000009bd0c9c00c9c20c9c60c9cb0c9530c9590c9640c000001aaa61ada61b0a61b3a61b6a69baa693fa69c0a6943a6945a6947a694aa694ca6950a6954a695ba6966a6000001a9b71abb71aeb71b1b71b4b71b6b79bab793eb7941b79c3b7947b794cb7950b7954b795bb7966b70000000000000000000000000a360ca380c9bc0ca3d0ca400c9c40c9c90c9cb0c9cf0c9d40c95a0c9640c000001a6a61a7a61a9a61aba61aea61b1a6a35a69b7a69bba69bda69c0a69c3a69c5a69c7a69caa694da6950a6955a695ba6966a6000002a6b71a7b71a9b71abb71aeb71b0b71b3b79b7b79bab79bcb79bfb79c3b79c5b79c7b79cab79ccb7950b7954b795bb7966b7000002a6bb1a7bb1a9bb1abbb1aebb1b0bb1b3bb9b7bb9babb9bcbb9bfbb9c3bb9c5bb9c7bb9cabb9ccbb950bb954bb95bbb966bb000000000000000000000000000000000000000000000000002a5252a5272a5272a6272a6262a6252a6212a71e2a71d2a71b2a8192a8162a9152a9132a9122aa102aa102aa102ab0f2ab0f2ab0e2ac0d2ac0d2ac0d2ad0d2ad0b2ad0b2ad0a2ae0a2ae0a2ae092af092af092b008230082300823107231072320723206233062340623405ab609ab708ab707ab906ab906aba06abb06abc05abd05abe04abf04ac104a4203a4403a4603a4a02a4e029d2019d8019e201000002a3a62a4a62a4a62a4a62a4a62a5a62a5a62a5a62a5a62a6a62a6a62a6a6226a6226a6227a61a7a61a7a61a8a61a8a61a8a61a8a61a8a61a9a61a9a61a9a61a9a61aaa61aaa61aaa61aaa61aba61aba61aba61aca422d5e22d5a22d5922e5522e5222f4c22f4c230492304623143231412323e2323b23338ab44ea3549a3644a373fa373da383ca383aa3937a3a36a3b33a3c31a3e30a3f2ea402da412da432ba45299c7299c9279cb269cf259d3249d9239e42200000323b22a4b22a4b22a4b22a4b22a5b22a5b22a5b22a5b22a6b22a6b22a6b2226b2226b2227b2227b21a7b21a7b21a8b21a8b21a8b21a8b21a8b21a9b21a9b21a9b21a9b21aab21aab21aab21abb21abb21abb21acb21acb21acb21adb21adb21adb21aeb21aeb21afb21afb21b0b21b0b2ab3b2a33b2a33b2a33b29b4b29b5b29b5b29b6b2a37b2a37b29b8b29b9b29bab29bbb29bdb29beb29c0b29c1b29c3b29c5b29c7b29cab29cdb29d0b29d5b295bb2966b20000000000000000000000000000002a4b72a4b72a4b7224b7224b7225b7225b7225b7225b72a6b7226b7226b7226b7226b71a7b71a7b71a7b71a8b71a8b71a8b71a8b71a9b71a9b71a9b71a9b71aab71aab71aab71abb71abb71abb71acb71acb71acb71adb71adb71adb71aeb71aeb71afb71afb71b0b7ab3b7ab3b7a33b7a33b7a33b79b4b79b5b79b6b79b7b79b7b79b8b79b8b79b9b79bab79bbb79bdb79beb79c0b79c1b79c3b79c5b79c7b79cab79cdb79d0b79d5b795bb7966b70000000000000000000000000000002a4bb2a4bb2a4bb224bb224bb225bb225bb225bb225bb225bb2a6bb226bb226bb226bb227bb227bb1a7bb1a8bb1a8bb1a8bb1a9bb1a9bb1a9bb1a9bb1aabb1aabb1aabb1abbb1abbb1abbb1abbb1acbb1acbb1adbb1adbb1adbb1aebb1aebb1afbb1afbbb33bb1b0bbab3bba33bba33bb9b3bb9b4bb9b5bb9b6bb9b7bb9b7bb9b7bb9b8bb9b9bb9babb9bbbb9bdbb9bebb9c0bb9c1bb9c3bb9c5bb9c7bb9cabb9cdbb9d0bb9d5bb95bbb966bb000001ada51b0a51b3a51b5a51b7a51baa593ea58c3a58c6a58c8a58caa594ca5954a595ba58e6a50000022eb81b5b81bab81beb88c3b8 (i-4009)))))

def cap3_9 (i : ℕ) : ℕ := pickCue3 i / 524288
def tilt3 (i : ℕ) : Bool := decide (cap3_9 i = 1)

def note3 (i : ℕ) : Sea.Cue :=
  Sea.lnS (pickCue3 i) fun code =>
  Sea.lnS ((code/32768)%16) fun j =>
  Sea.Cue.buildStrict (desk3.book.row i) (boxA3 (code%256)) (boxB3 ((code/256)%128)) (alphaAt3 j) (pivotAt3 j) 42021220 13
def inspect3 (j : ℕ) : Bool :=
  @Sea.verify rowMode3 false (desk3.book.row j) (note3 j) (decide (cap3_9 j = 1)) 1626
private theorem extend3 (p n : ℕ)
    (u : allN p inspect3 = true) (v : allN n (fun j => inspect3 (p+j)) = true) :
    allN (p+n) inspect3 = true := by
  refine allN_eq.mpr ?_
  intro j hj
  by_cases h : j < p
  · exact allN_eq.mp u j h
  have hx := allN_eq.mp v (j-p) (by omega)
  rwa [show p+(j-p) = j by omega] at hx
private theorem batch3_0 : allN 224 (fun i => inspect3 (0+i)) = true := by decide +kernel
private theorem upto3_224 : allN 224 inspect3 = true :=
  extend3 0 224 (by rfl) batch3_0
private theorem batch3_224 : allN 224 (fun i => inspect3 (224+i)) = true := by decide +kernel
private theorem upto3_448 : allN 448 inspect3 = true :=
  extend3 224 224 upto3_224 batch3_224
private theorem batch3_448 : allN 224 (fun i => inspect3 (448+i)) = true := by decide +kernel
private theorem upto3_672 : allN 672 inspect3 = true :=
  extend3 448 224 upto3_448 batch3_448
private theorem batch3_672 : allN 224 (fun i => inspect3 (672+i)) = true := by decide +kernel
private theorem upto3_896 : allN 896 inspect3 = true :=
  extend3 672 224 upto3_672 batch3_672
private theorem batch3_896 : allN 224 (fun i => inspect3 (896+i)) = true := by decide +kernel
private theorem upto3_1120 : allN 1120 inspect3 = true :=
  extend3 896 224 upto3_896 batch3_896
private theorem batch3_1120 : allN 224 (fun i => inspect3 (1120+i)) = true := by decide +kernel
private theorem upto3_1344 : allN 1344 inspect3 = true :=
  extend3 1120 224 upto3_1120 batch3_1120
private theorem batch3_1344 : allN 224 (fun i => inspect3 (1344+i)) = true := by decide +kernel
private theorem upto3_1568 : allN 1568 inspect3 = true :=
  extend3 1344 224 upto3_1344 batch3_1344
private theorem batch3_1568 : allN 224 (fun i => inspect3 (1568+i)) = true := by decide +kernel
private theorem upto3_1792 : allN 1792 inspect3 = true :=
  extend3 1568 224 upto3_1568 batch3_1568
private theorem batch3_1792 : allN 224 (fun i => inspect3 (1792+i)) = true := by decide +kernel
private theorem upto3_2016 : allN 2016 inspect3 = true :=
  extend3 1792 224 upto3_1792 batch3_1792
private theorem batch3_2016 : allN 224 (fun i => inspect3 (2016+i)) = true := by decide +kernel
private theorem upto3_2240 : allN 2240 inspect3 = true :=
  extend3 2016 224 upto3_2016 batch3_2016
private theorem batch3_2240 : allN 224 (fun i => inspect3 (2240+i)) = true := by decide +kernel
private theorem upto3_2464 : allN 2464 inspect3 = true :=
  extend3 2240 224 upto3_2240 batch3_2240
private theorem batch3_2464 : allN 224 (fun i => inspect3 (2464+i)) = true := by decide +kernel
private theorem upto3_2688 : allN 2688 inspect3 = true :=
  extend3 2464 224 upto3_2464 batch3_2464
private theorem batch3_2688 : allN 224 (fun i => inspect3 (2688+i)) = true := by decide +kernel
private theorem upto3_2912 : allN 2912 inspect3 = true :=
  extend3 2688 224 upto3_2688 batch3_2688
private theorem batch3_2912 : allN 224 (fun i => inspect3 (2912+i)) = true := by decide +kernel
private theorem upto3_3136 : allN 3136 inspect3 = true :=
  extend3 2912 224 upto3_2912 batch3_2912
private theorem batch3_3136 : allN 224 (fun i => inspect3 (3136+i)) = true := by decide +kernel
private theorem upto3_3360 : allN 3360 inspect3 = true :=
  extend3 3136 224 upto3_3136 batch3_3136
private theorem batch3_3360 : allN 224 (fun i => inspect3 (3360+i)) = true := by decide +kernel
private theorem upto3_3584 : allN 3584 inspect3 = true :=
  extend3 3360 224 upto3_3360 batch3_3360
private theorem batch3_3584 : allN 224 (fun i => inspect3 (3584+i)) = true := by decide +kernel
private theorem upto3_3808 : allN 3808 inspect3 = true :=
  extend3 3584 224 upto3_3584 batch3_3584
private theorem batch3_3808 : allN 224 (fun i => inspect3 (3808+i)) = true := by decide +kernel
private theorem upto3_4032 : allN 4032 inspect3 = true :=
  extend3 3808 224 upto3_3808 batch3_3808
private theorem batch3_4032 : allN 224 (fun i => inspect3 (4032+i)) = true := by decide +kernel
private theorem upto3_4256 : allN 4256 inspect3 = true :=
  extend3 4032 224 upto3_4032 batch3_4032
private theorem batch3_4256 : allN 224 (fun i => inspect3 (4256+i)) = true := by decide +kernel
private theorem upto3_4480 : allN 4480 inspect3 = true :=
  extend3 4256 224 upto3_4256 batch3_4256
private theorem batch3_4480 : allN 102 (fun i => inspect3 (4480+i)) = true := by decide +kernel
private theorem upto3_4582 : allN 4582 inspect3 = true :=
  extend3 4480 102 upto3_4480 batch3_4480
theorem paid3 : allN desk3.book.size inspect3 = true := upto3_4582
end Iris71.Certificate.Corridor.Auction.Port
end

section
namespace Iris71.Certificate.Corridor.Auction.Port
open Iris71.Geo Iris71.Geo.Radial
set_option maxHeartbeats 90000000
set_option maxRecDepth 65000
abbrev rowMode2 : Sea.Mode := ⟨928,96,46005,by decide,by decide,by decide⟩

-- Each row selects a box, one of sixteen tangents and a tilt bit.
private def boxA2 (i : ℕ) : ℕ :=
  (entry 31 0x7eff56b654a95816488fa3fc5c57ccf0876ce2d0cb1e09e12cdf28c1c33993832c3fb905662ab2087568c810e9a498195e76e032b7a3805128a4c06553100086f3cc00ca354401432e20011bb48800d084700145a220026a7f8003d24f80030883000496b400052f4c000769f8000b7990000f1160001b5ec000208180003e310000663000007e8c0000f9d80001d6700003a32000073940000da280001af70000351e000067640000cdf800018d5000030a60000607c0000bdb800016e700002cfe000058c40000b0b800015e300002b92000055ec0000a7c800014df0000294c0000510c0000a07800013f5000027b600004e9c00009c6800013730000261600004b5c000095e800012a30000251200004954000091d80001207000023da000046e400008c28000116b000022a2000044dc000088e80001103000021d20000426c00008198000101900001f9600003e5c00007b180000f4900001c220000363c00006a080000cd90000194a000031c4000061180000bef0000174200002d4c000058280000ad10000156e00002a0c000053480000a4f000014360000279c00004d98000096500001296000024c4000048b800008e300001192000022bc000044a8000087b000010c20000211c00004168000081300000ff200001f7c00003e2800007ab00000f2200001d7400003a18000072900000e1e00001bd4000036d800006c100000d1a00001964000031f8000060b00000be20000175c00002de800005a300000b12000015bc00002b38000055500000a76000014840000283800004ed000009a6000012e4000024f80000485000008d600001144000021b800004030000079e00000ed400001c080000367000006be00000d34000019980000319000005fe00000b940000165800002b10000052e000009f400001318000026100000492000008bc000010a800001fb000003c20000071c00000d680000193000002f20000057c00000a280000000 (i-0))
private def boxB2 (i : ℕ) : ℕ :=
  (entry 19 B16.x10 (i-0))
private def alphaAt2 (i : ℕ) : ℕ :=
  (entry 31 B16.x53 (i-0))
private def pivotAt2 (i : ℕ) : ℕ :=
  (entry 32 B16.x67 (i-0))
private def pickCue2 (i : ℕ) : ℕ :=
  (if i < 2291 then (if i < 1145 then (if i < 572 then (entry 20 0xe9d97e9f97ea197ea297e2597e2797000000000000000000000000000000000000000000000000000000000000e9b97e9d97e9f97ea197ea297e2597e2797000000000000000000000000000000000000000000000000000000000000e9ba3e9da3e9ea3ea0a3ea297e2597e2797000000000000000000000000000000000000000000000000000000000000e9ba5e9da5e9ea5ea0a5ea2a5e24a5e25a5000000000000000000000000000000000000000000000000000000000000e9babe9dabe9eabea0abea2abe24abe26ab00000000000000000000000000000000000000000000000000000000000000000e9bade9dade9eadea0adea2ade24ade26ad00000000000000000000000000000000000000000000000000000000000000000e9bafe9dafe9eafea0afea2afe24afe26af00000000000000000000000000000000000000000000000000000000000000000e9bb1e9db1e9eb1ea0b1ea2b1e24b1e26b100000000000000000000000000000000000000000000000000000000000000000e9bb2e9db2e9eb2ea0b2ea2b2e24b2e26b20000000000000000000000000000000000000000000000000000000000000000000000e99b3e9ab3e9cb3e9db3e9fb3ea0b3ea2b3e24b3e26b30000000000000000000000000000000000000000000000000000000000000000000000e99b4e9ab4e9cb4e9db4e9fb4ea0b4ea2b4e24b4e26b40000000000000000000000000000000000000000000000000000000000000000000000e99b5e9ab5e9cb5e9db5e9fb5ea0b5ea2b5e24b5e26b50000000000000000000000000000000000000000000000000000000000000000000000e99b6e9ab6e9cb6e9db6e9fb6ea0b6ea2b6e24b6e26b60000000000000000000000000000000000000000000000000000000000000000000000e99b7e9ab7e9cb7e9db7e9fb7ea0b7ea2b7e24b7e26b70000000000000000000000000000000000000000000000000000000000000000000000e99b8e9ab8e9cb8e9db8e9fb8ea0b8ea2b8e24b8e26b80000000000000000000000000000000000000000000000000000000000000000000000f9897f1997f1b97f1c97f1e97f1f97f2297ea397fac05fae04f2f04f3004f3004f3004f3104f3104f3104f3104f3204f3204f3204f3304f3304f3304f3404f3403f3403f3503f3503f3603f3603f3603f3603f3603f3703f3703f3703f3703f3803f3803f3803f3803f3903f3903f3903f3a03f3a03f3a030000000000000000000000000000000000000000000000000000000000000000000000000000000000000f97a0f19a0f1aa0f1ca0f1da0f1fa0f22a0ea3a0ea4a0ea5a0ea6a0ea7a0ea7a0ea7a0ea7a0ea8a0e28a0e28a0e28a0e29a0e29a0e29a0e29a0e2aa0e2aa0e2aa0e2ba0e2ba0e2ba0e2ca0e2ca0daca0daca0daca0dada0dada0dada0dada0dada0daea0daea0daea0dafa0dafa0dafa0d2fa0d30a0d30a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000f97abf19abf1aabf1cabf1dabf1fabf22abea2abea4abea5abea6abea7abea7abea7abea7abea8abe28abe28abe28abe29abe29abe29abe29abe2aabe2aabe2aabe2babe2babe2babe2babe2cabdacabdacabdacabdadabdadabdadabdadabdadabdadabdaeabdaeabdaeabdafabdafabd2fabd2fabd30ab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000f97b3f19b3f1ab3f1cb3f1db3f1fb3f22b3ea2b3ea4b3ea5b3ea6b3ea7b3ea7b3ea7b3ea7b3ea8b3e28b3e28b3e28b3e29b3e29b3e29b3e29b3e2ab3e2ab3e2ab3e2ab3e2bb3e2bb3e2bb3e2cb3dacb3dacb3dacb3dacb3dadb3dadb3dadb3dadb3dadb3daeb3daeb3daeb3dafb3dafb3d2fb3d2fb3d30b3000000000000000000000000000000000000000000000000000000000000000000000000000 (i-0)) else
    (entry 20 0xda397da597da897e2e06e2e06e2e06e2e06e2e06e2f06e2f06e2f06e2f06e3006e3005e3005e3005e3105e3105e3105e3205e3205d2d97d2d97d2d97d2d97d2d97d2e97d2e97d2e97d2e97d2f97d2f97d2f97d2f97cb097cb097cb097cb197cb197cb197cb197cb297cb297cb397cb397cb397cb497cb497cb597cb597cb697cb797cb797cbe17cbe17cbf17cbf17cc017cc017cc117cc217cc217cc317cc317c4417c4517c4617c4617c4717c4817c4917c4b17c4c17c4d17bcf17bd717b6017b6b170000069ca059ea0d9fa0da1a0da3a0da4a0da7a0d27a0d27a0d27a0d27a0d28a0d28a0d28a0d28a0d29a0d29a0d29a0d29a0d29a0d2aa0d2aa0d2aa0d2ba0d2ba0d2ba0d2ba0d2ba0d2ca0d2ca0d2ca0d2ca0d2ca0d2da0cada0cada0cada0cada0cada0caea0caea0caea0cafa0cafa0cafa0cafa0cb0a0cb0a0cb0a0cb1a0cb1a0cb1a0cb2a0c32a0c33a0c33a0c33a0cbc87cbd85cbd83cbe82cbf81cbf80cc07ecc07ecc17ec427ac427ac4378c4477c4576c4674c4772c4871c4970c4a6ec4c6cc4d6abcf68bd765b6162b6b610000069cab61eabd9fabda1abda3abda4abda7abda7abd27abd27abd27abd27abd28abd28abd28abd28abd29abd29abd29abd29abd2aabd2aabd2aabd2babd2babd2babd2babd2babd2babd2cabd2cabd2cabd2cabd2cabcadabcadabcadabcadabcaeabcaeabcaeabcaeabcaeabcafabcafabcafabcafabcb0abcb0abcb0abcb1abcb1abc31abc32abc32abc33abc33abc34abc34abc35abc36abc36abc37abbb8abbb9abbbbabbbcabbbdabbbfabbc0abbc1abbc3abbc4abbc6abbc7abb49abb4babb4dabb4fabb58abae3abaeeab0000069b9761c97e1e97e1f97e2197e2397e2497eab06ead06ead06ead06eae06eae06eae06eaf05eaf05eaf05eb005e3005eb005eb105eb105e3105e3205e3205e3205e3205e3304d2d97d2d97d2e97d2e97d2e97d2f97d2f97d2f97d3097d3097d3097d3097d3197d3197d3197d3297d3297e3803e3903e3903e3903e3a03e3a03e3a03e3b03e3b03e3c03dbc03dbd03dbd03dbe03dbe03dbf03cc317cc317cc417dc102dc202dc302dc402cc817cc917c4a17c4b17d4902d4b01c5017bd217bd517adb97adf97ae697a71970000061ba0e1da0e1fa0e20a0e22a0e23a0e24a0da6a0da6a0da6a0da6a0da7a0da7a0da7a0da8a0da8a0da8a0da9a0da9a0da9a0da9a0daaa0daaa0daaa0daaa0d2aa0d2ba0d2ba0d2ca0d2ca0d2ca0d2da0d2da0d2da0d2da0d2da0d2ea0d2ea0d2ea0d2ea0d2fa0d2fa0cafa0cb0a0cb0a0cb0a0cb0a0cb1a0cb1a0cb2a0cb2a0cb2a0cb3a0c33a0cbe7bcbe7acbf79cc078cc077cc176cc274cc272cc372cc470cc46fcc56ecc66dcc76bc4869c4a67c4b66c4c66c4e65c5064bd263bd562adb97adf97ae697a71970000061babe1dabe1fabe20abe22abda3abe24abda6abda6abda6abda6abda7abda7abda7abda8abda8abda8abda9abda9abda9abda9abdaaabdaaabdaaabdaaabdaaabd2babd2babd2cabd2cabd2cabd2dabd2dabd2dabd2dabd2dabd2eabd2eabd2eabd2eabd2eabd2fabcafabcafabcb0abcb0abcb0abcb1abcb1abcb1abcb2abcb2abcb3abc33abc33abc34abc35abc35abc36abc37abbb7abbb8abbb9abbbbabbbeabbbfabb41abb43abb45abb47abb49abb4babb4dabb50abad3abad6abadaabadfabae6abaf1ab000000000069ab361cb3e1db3e1fb3e20b3e22b3da3b3e24b3da6b3da6b3da6b3da6b3da7b3da7b3da7b3da8b3da8b3da8b3da9b3da9b3da9b3da9b3daab3daab3daab3daab3daab3d2bb3d2bb3d2cb3d2cb3d2cb3d2db3d2db3d2db3d2db3d2db3d2eb3d2eb3d2eb3d2eb3d2eb3d2fb3cafb3cafb3cb0b3cb0b3cb0b3cb1b3cb1b3cb1b3cb2b3cb2b3cb3b3c33b3c33b3c34b3c35b3c35b3c36b3c37b3bb7b3bb8b3bb9b3bbbb3bbeb3bbfb3b41b3b43b3b45b3b47b3b49b3b4bb3b4db3b50b3ad3b3ad6b3adab3adfb3ae6b3af1b300000e9b97 (i-572))) else
    (if i < 1718 then (entry 20 0x42db042eb04b0b04b0b0430b0430b03b0b03b1b0bb1b0bb1b0bb2b0bb2b0bb2b0bb3b0bb3b0bb4b0bb4b0bb5b0bb6b0bb6b0bb7b0bb8b0b39b0b3ab0b3bb0b3db0b3eb0b3fb0b41b0b42b0b44b0b46b0b48b0acab0ad4b0adfb0aebb0000000000059b9d51d9d51f9d5209d5229d5249d5249d5249d5259d4a59d4a59d4a69d4a69d4a69d4a79d4a79d4a79d4a79d4a89d4a89d4a89d4a89d4a99d4a99d4a99d4aa9d4aa9d4aa9d4ab9d42b9d42b9ddae9d52e9d4ae9d4ae9d4ae9d4ae9d42e9d42e9d42f9d42f9dc2f9dc309dc309dbb09dbb19dbb19dc319dc319dc329dc329dc339dc339dc349dbb49dbb59dbb69dbb79dbb79dbb89dbb99dbbd95bbe92bbf91bc18ebc28bbc389bc488bc686bc781bc97ebcb7db5076b586eb5e69ae966000000000059ca951da951fa9520a9522a9524a9524a9524a9525a9525a94a5a94a6a94a6a94a6a94a7a94a7a94a7a94a7a94a7a94a8a94a8a94a8a94a8a94a9a94a9a94a9a94aaa94aaa94aba94aba942ba942ba952ea952ea94aea94aea94aea94aea942ea942fa942fa942fa9c2fa9c30a9bb0a9bb0a9bb1a9c31a9c31a9c32a9c32a9c32a9c33a9bb4a9bb4a9bb5a9bb5a9bb6a9bb7a9bb8a9bb9a9bbaa9b3ba9b3ca9b3ea9b3fa9b41a9b43a9b44a9b46a9b48a9b4ba9acea9ad5a9adaa9ae0a9aeca9000000000051cb051eb051fb0521b0522b0524b0524b0524b0525b0525b04a5b04a5b04a6b04a6b04a7b04a7b04a7b04a7b04a7b04a8b04a8b04a8b04a8b04a9b04a9b04a9b04aab04aab04abb04abb042bb042bb052eb052eb04aeb04aeb04aeb04aeb042eb042eb042fb042fb0c2fb0c30b0bb0b0bb0b0bb1b0c31b0c31b0c32b0c32b0c32b0c33b0bb4b0bb4b0bb5b0bb5b0bb6b0bb7b0bb8b0bb9b0bbab0b3bb0b3cb0b3eb0b3fb0b41b0b43b0b44b0b46b0b48b0b4bb0aceb0ad5b0adab0ae0b0aecb0000000000059b7f59d7f59e7f5a07f5a27f5237f5a7095a8085aa085ab075ad065ae065b005db308db705d3a05d3e04d4203d4502bcc17ccd02b5417b5917b5f17ae9170000059a9e59c9e59e9e59f9e5219e5229e5249e5259e5269e5279e52b9e4ac9ecad9ec2f9ec309ec349ec3d90c4187c4481bc67cbc878bcc73bce70bd16db5469b5966b5f65b6a630000059aa959ca959ea959fa95a1a9522a9524a9525a9526a9527a9daba952ca942da9c2fa9c30a9c34a9bb8a9b3ea9b41a9b45a9b49a9acba9acea9ad2a9ad6a9adba9ae1a9aeda9000000000059bb059cb059eb05a0b05a1b0522b0524b0525b0526b0527b0dabb052cb042db0c2fb0c30b0c34b0bb8b0b3eb0b41b0b45b0b49b0acbb0aceb0ad2b0ad6b0adbb0ae1b0aedb000000ab59fa4a9f9e79f00000ab5aba4aab9e7ab00000b379facc9f9e79f00000b39abaccab9e7ab00000b3c9face9fa679f00000bababb3cabaceaba67ab00000bae97b3d97ad197a689700000baea0b40a0ad1a0a68a000000bb1abb40abad1aba68ab00000c269fbad9fbb69fb449fad49fa68970000000000c26abbacabbb6abb44abad4abae8ab0000000000c289fbb09fbbb9fb479fad597ae9970000000000c28abbb0abbbbabb47abad5abae9ab00000000004a0974a397ca597c2897caa97c2e97c3497bbc97b4797b5597aea97000000000049fa04a2a0ca4a0c27a0ca9a0c2ca0c33a0bbba0b4797b5597aea97000000000049fab4a2abca4abc27abca9abc2cabc32abbbbabb47abb55abaeaab0000000000d2297d2397ca997cab97c3197c3a97bc397b4c97b5a97aeb970000000000d21a0d23a0ca8a0caaa0c2fa0c38a0bc397b4c97b5a97aeb970000000000d21abd23abd24abca8abcaaabc2fabbb8abbc2abb4cabb5aabaebab00000d2197d2497d2897cad97cb397c3b97bc697b4f97b5b97aec9700000d21a0d24a0d27a0caba0c30a0c3b97bc697b4f97b5b97aec9700000d21abd24abd27abcababc30abc39abbc4abb4eabb5babb6cab0000061a9761d9759f97da097 (i-1145)) else
    (entry 20 0x329a932da92b2a99baa9a44a99d0a99dba99e6a900000000003ac7f2b27fab97fac27fa487fa517f9db7f9e67f000000000032b9e2b19ea389eac19ea489ea519ea5c9e9e69e00000000002aba92b0a9238a9ac1a9a48a9a51a9a5ca99e6a900000000003a77f3ac7f3317f3377fabd7fac97fa567f9e77f0000000000000003a59e3a99e32b9e32d9e3329e2b89eabf9eac99ea569e9e78d0000000000424a93a5a93a9a932ba932da9332a92b8a9abfa9ac9a9a56a9a67a900000000004a29d4259d3a59d3a59d3a59d3a69d3a69d3a69d3a69d3a69d3a79d3a79d3a79d3a79d3a79d3a89d3a89d3a89d3a89d3a99d3a99d3a99d3a99d3a99d3a99d3aa9d3aa9d3aa9d3aa9d3aa9d3aa9d3ab9d3ab9d3ab9d3ab9d3ab9d3ab9d3ac9d3ac9d3ac9d3ac9d3ad9d3ad9d3ad9d3ad9d3ad9d3ae9d3ae9d3ae9d3ae9d3af9d3af9d3af9d3b09d3b09d3b09d3319d3319d3319d3329d3339d3339d3349d3349d3359d2b59dab69dab79dab79dab89dab99daba9daba9dabb9dabc9dabd9dabe9dabf9dac09dac29dac49dac69dac79dac99dacb9da568da678500000000004a2a9423a9423a9423a9424a9424a93a4a93a4a93a5a93a5a93a5a93a5a93a6a93a6a93a6a93a7a93a7a93a7a93a7a93a7a93a8a93a8a93a8a93a8a93a9a93a9a93a9a93a9a93aaa93aaa93aaa93aba93aba93aba93aba93aca93aca93aca93aca93aca93ada93ada93ada93ada93aea93aea93aea93aea93afa93afa93afa93b0a9330a9330a9331a9331a9331a9332a9332a9333a9333a9334a9334a92b5a9ab6a9ab6a9ab7a9ab8a9ab9a9abaa9abaa9abba9abca9abda9abea9abfa9ac0a9ac2a9ac4a9ac6a9ac7a9ac9a9acba9a56a9a68a90000051f9d5219d4a29d4239d4259d4269d4289d42a9d3ac9d3ad9d3af9d3b19d3339db369db3e9daca93ad785a677b0000051fa9520a94a2a9423a9425a9426a9428a942aa93aca93ada93afa93b1a9b35a9b3ea9acaa9ad7a9a69a90000051fb0520b04a2b0423b0425b0426b0428b042ab03acb03adb03afb03b1b0b35b0b3eb0acab0ad7b0a69b00000051f9d4a09d4a19d4a39d4a59d4279d4299d42a9d42c9d3ad9d3af9d4329dbb79db3f9db488ead381add79a68750000051fa94a0a94a1a94a3a94a5a94a7a9429a942aa942ba942da93afa93b0a9b33a9b35a9b38a9b3ea9ac8a9ad3a9adfa9aeaa90000051fb04a0b04a1b04a3b04a5b0427b0428b042ab042bb042db03afb03b0b0b33b0b35b0b38b0b3eb0ac8b0ad3b0adfb0aeab00000051e9d51f9d5219d4a39d4a39d4a39d4a39d4a49d4a49d4a49d4a49d4a49d4a59d4a59d4a59d4a69d4a69d4a69d4a79d4a79d4a79d4a79d4a89d4a89d4a89d4a89d4299d4299d4299d42a9d42a9d42a9d42b9d42b9d42b9d42c9d42c9d42c9d42c9d42c9d42d9d42d9d42d9d42e9d42e9d4b09d4309d4309d4309d3b09dbb19dbb19dbb29dbb29dbb29dbb39dbb39dbb49dbb49dbb59dbb59dbb69dbb79dbb79dbb89db3a9db3a9db3b9db3d9dbc096bc194bc291bc48eb458cb4789b4988b4b84b537aade71ae86d0000051ea951fa9521a94a3a94a3a94a3a94a3a94a4a94a4a94a4a94a4a94a4a94a5a94a5a94a5a94a6a94a6a94a6a94a7a94a7a94a7a94a7a94a8a94a8a94a8a94a8a94a9a94a9a9429a942aa942aa942aa942ba942ba942ba942ba942ca942ca942ca942ca942da942da942da942da942ea94b0a94b0a9430a9430a93b0a93b1a9bb1a9bb1a9bb2a9bb2a9bb2a9bb3a9bb3a9bb4a9bb4a9bb5a9bb6a9bb6a9bb7a9bb8a9b39a9b3aa9b3ba9b3da9b3ea9b3fa9b41a9b42a9b44a9b46a9b48a9acaa9ad4a9adfa9aeba90000051eb051fb0521b04a3b04a3b04a3b04a3b04a3b04a4b04a4b04a4b04a4b04a5b04a5b04a5b04a5b04a6b04a6b04a7b04a7b04a7b04a7b04a8b04a8b04a8b04a8b04a9b04a9b0429b042ab042ab042ab042bb042bb042bb042bb042cb042cb042cb042cb042db042db042db0 (i-1718)))) else
    (if i < 3436 then (if i < 2863 then (entry 20 0x2b19b2b29b2b29b2b39b2b39b2b49b2b59b2b59b2b69b2b79b2b89ba399ba3a9ba3b9ba3c9ba3e9babe9babf9bac09ba429ba449ba469ba489ba519ba5c9b9e79b00000000004a2a84a3a8425a8426a8426a8427a8427a8427a8427a83a8a83a8a83a8a83a8a83a8a8328a8329a8329a8329a8329a832aa832aa832ba832ba832ba832ba832ca832ca832ca832ca832da832da832da832ea832ea832ea832fa832fa832fa8330a82b0a82b1a82b1a82b1a82b2a82b2a82b3a82b4a82b4a82b5a82b6a82b6a82b7a8ab8a8a39a8a3ba8a3ca8a3da8abda8abfa8ac0a8a42a8a43a8a45a8a48a8a51a8a5ca89e7a800000000004a2ae4a3ae425ae426ae426ae427ae427ae427ae427ae3a8ae3a8ae3a8ae3a8ae3a8ae328ae329ae329ae329ae329ae32aae32aae32bae32bae32bae32bae32cae32cae32cae32dae32dae32dae32dae32eae32eae32eae32fae32fae32fae330ae2b0ae2b1ae2b1ae2b1ae2b2ae2b2ae2b3ae2b4ae2b4ae2b5ae2b6ae2b6ae2b7aeab8aea39aea3baea3caea3daeabdaeabfaeac0aea42aea43aea45aea48aea51aea5cae9e7ae000000000000000000004a39b4249b4249b4259b4259b4259b4259b4259b4259b3a69b3a69b3a69b3a69b3a69b3a79b3a79b3a79b3a79b3a79b3a89b3a89b3a89b3a99b3a99b3a99b3a99b3aa9b3aa9b32a9b3ab5e3ac5c3ac5a3ac583ac573ad563ad553ad523ae523ae503ae4e3ae4d3af4c3af4b3af493b0483b0463b1443b1433b1413b2423b23e3b23c3b33b3b33a3b4393b4383b537336353363433733337333b83eb393bb3a38b3b38b3c38b3d34b3e34b3f32b4031b4230b4330b452db472bb492bacf26ad923a6321000000000000000000004a3a4424a4424a4425a4425a4425a4425a4425a4425a4426a43a6a43a6a43a6a43a6a43a7a43a7a43a7a43a7a43a7a43a8a43a8a43a8a43a9a43a9a43a9a43a9a43a9a43aaa43aaa432aa432aa432ba432ba432ba432ba432ba432ca432ca432ca432ca432da432da432da432ea432ea432ea432fa432fa432fa4330a4330a4331a4331a42b2a42b2a42b3a42b3a43b6a4336a4ab6a4ab7a4ab8a4ab9a4ab9a4abaa4abba4abca4abea4abfa4ac0a4ac2a4ac4a4ac6a4ac8a4a4aa4a51a4a5c8f9e78a0000000000000004a2a84a3a84a4a84a4a8425a8425a8425a8425a8426a8426a8426a8426a8426a8426a83a6a83a7a83a7a83a7a83a7a83a7a83a8a83a8a83a8a83a9a83a9a83a9a83a9a83a9a83aaa832aa832aa832aa832ba832ba832ba832ba832ba832ca832ca832ca832ca832da832da832da832ea832ea832ea832fa832fa832fa8330a8330a8331a8331a82b2a82b2a82b3a82b3a83b6a8336a8ab6a8ab7a8ab7a8ab8a8ab9a8abaa8abba8abca8abea8abfa8ac0a8ac2a8ac4a8ac6a8a48a8a4aa8a51a8a5ca8a67a800000000004a0ae4a2ae4a3ae424ae425ae425ae425ae425ae425ae426ae426ae426ae426ae3a7ae3a7ae3a7ae3a7ae3a7ae3a8ae3a8ae3a8ae3a8ae3a9ae3a9ae3a9ae32aae32aae32aae32aae32bae32bae32bae32bae32bae32cae32cae32cae32cae32dae32dae32dae32eae32eae32eae32fae32fae32fae330ae330ae331ae331ae2b2ae2b2ae2b3ae2b3ae3b6ae336aeab6aeab7aeab7aeab8aeab9aeabaaeabbaeabcaeabeaeabfaeac0aeac2aeac4aeac6aea48aea4aaea51aea5caea67ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009507f9657f000002b19e9be9e9d09e9659e000002b1a99bea99d0a9965a9000002b37f2b87f9c47f9d47f9657f0000032d9e2b29e2b79ea449e9d49e9659e0000032da932fa92b2a993aa9a44a99d4a99e5a9000000000000000a427f9d07f9db7f9667f0000032b9e32f9e9b99ea429e9d09e9db9e9e69e (i-2291)) else
    (entry 20 0x230a2231a2231a2232a2232a2233a2233a2234a2235a2235a22b8a2238a2a38a2a3aa2a3aa2a3ba2a3ca2a3ea2a3fa2a41a2a43a29c4a29c7a29cca29d0a29d4a29daa29e5a2000000000000000000003a5a7426a73a6a73a6a73a7a73a7a73a7a73a7a73a7a7328a7328a7328a7328a72a8a7328a72a9a72a9a72a9a72a9a72aaa72aaa72aaa72aba72aba72aba722ba722ca722ca722ca722da722da722da722ea722ea722ea722fa722fa7230a7230a7231a7231a7232a7232a7233a7233a7234a7235a7235a72b8a7238a7a38a7a3aa7a3ba79bca7a3ca7a3ea7a3fa7a41a79c3a79c5a79c7a79c9a79d0a79d4a79dba7966a7000000000000000000003a5ac426ac3a6ac3a6ac3a7ac3a7ac3a7ac3a7ac3a7ac328ac328ac328ac328ac2a8ac328ac2a9ac2a9ac2a9ac2a9ac2aaac2aaac2aaac2abac2abac22bac22bac22cac22cac22cac22dac22dac22dac22eac22eac22eac22fac22fac230ac230ac231ac231ac232ac232ac233ac233ac234ac235ac235ac2b8ac238aca39aca3aaca3aaca3baca3caca3eaca3faca41ac9c3ac9c5ac9c7ac9c9ac9cfac9d4ac9dbac966ac00000000000000000000000000000000000000000000000000000008c2528c5528c7528ca52953528e452000002309c2359c2389c23b9c8c29c8c59c8c79c94b9c95a9c9659c00000230a8235a8238a823ba88c2a88c5a88c7a894ba895aa8965a8000002af52233521ba52941529465294f5295a5296552000002ae9c2339c1b89c93b9c9409c9469c94f9c95a9c9659c000002aea82b0a81b4a81baa8940a8946a894fa895aa8965a80000000000000000000023a529c1529485294f5295a5296552000002ab9c2b09c1b79c23b9c9c19c9489c9cf9c95a9c9659c00000328a832aa82aba82ada81b1a81b4a823ba89c1a8948a89cfa895aa8965a80000000000000002ab522af522b4522b952a3f529c7529d05295a529655200000000003a89c2ab9c2b19c2b69c2ba9c9bf9c9c29c9c79c9d09c9db9c9e69c00000000003a8a82aba822ea82b3a82b9a89bfa89c2a89c7a89d0a89dba89e6a800000000004249b3a69b3259b3269b3269b3269b3269b2a79b2a79b2a79b2a79b2a79b2a89b2a89b2a89b2a99b2a99b2a99b2aa9b2aa9b2aa9b2ab9b2ab9b2ab9b2ab9b2ac9b2ac9b2ac9b2ac9b2ad9b2ad9b2ad9b2ad9b2ae9b2ae9b2ae9b2ae9b2af9b2af9b2af9b2b09b2b09b2b19b2b19b2b19b2b29b2b29b2b39b2b39b2b49b2b49b2b59b2b59b2b69b2b79b2b89b2b99b23a9ba3a9ba3b9ba3d9ba3e9ba3f9ba409ba419ba449ba459ba479b9d09b9db9b9e69b000000000000000423a8424a83a6a8325a82a5a82a5a82a6a82a6a82a6a82a7a82a7a82a7a82a7a82a8a82a8a82a8a82a8a82a9a82a9a82a9a82aaa82aaa82aaa82aba82aba82aba82aba82aca82aca82aca82aca82ada82ada82ada82ada82aea82aea82aea82aea82afa82afa82afa82b0a82b0a82b1a82b1a82b1a82b2a82b2a82b3a82b3a82b4a82b5a82b5a82b6a82b7a82b8a82b8a82b9a823aa8a3ba8a3da8a3da8a3ea8a40a8a41a8a43a8a45a8a47a8a50a89dba89e6a8000000000000000423ae424ae3a6ae2a5ae2a5ae2a5ae2a6ae2a6ae2a6ae2a7ae2a7ae2a7ae2a7ae2a8ae2a8ae2a8ae2a8ae2a9ae2a9ae2a9ae2aaae2aaae2aaae2abae2abae2abae2abae2acae2acae2acae2acae2adae2adae2adae2adae2aeae2aeae2aeae2afae2afae2afae2b0ae2b0ae2b0ae2b1ae2b1ae2b1ae2b2ae2b2ae2b3ae2b3ae2b4ae2b5ae2b5ae2b6ae2b7ae2b8ae2b8ae2b9ae23aaea3baea3daea3daea3eaea40aea41aea43aea45aea47aea50ae9dbae9e6ae00000000004a29b000004259b4269b4269b4269b3a79b3a79b3a79b3a79b3a89b3a89b3289b3289b3289b3299b3299b3299b32a9b32a9b32a9b32b9b32b9b32b9b32c9b32c9b32c9b32d9b32d9b32d9b32d9b32e9b32e9b32e9b32f9b32f9b2af9b2b09b2b09b2b09b2b19b (i-2863))) else
    (if i < 4009 then (entry 20 0x8c5a78c8a78cba794ea7959a78e4a7000001aeac1b4ac1b9ac1bdac8c2ac8c5ac8c8ac8cbac94eac959ac8e4ac000002ab981ae981b2981b5981b79893c9893f9894198944989469894c989549895a9896598000002ada722fa7231a71b4a7138a713ba793fa7941a7944a7945a794ba7953a795aa7965a7000002aa9822d9822f981b2981b5981b89893b9893e989c2989469894c9894f989549895a98965980000032aa732ba722ca722ea71b2a71b5a71b8a71baa793da7940a79c3a79c8a794fa7953a795aa7965a700000328ac32bac22cac22eac1b2ac1b5ac1baac93dac940ac943ac9c6ac948ac94fac953ac95aac965ac0000000000000000000000000000003a8293a8293282932829328292a8292a8292a8292a8292a9292a9292aa292aa292aa292ab2922b2922c2922c2922c2922c2922d2922d2922d2922d2922e2922e2922f2922f2922f2922f29230292302923029231292312923229232292322923329233292342923429235292352923629236292372923729238292392923a2923b29a3c29a3d29a3f29a3f29a41299c3299c4299c6299cb299532995a2996529000000000000000000003a79a3a79a3a79a3a79a3a79a3289a3289a3289a3289a3289a2a89a2289a2289a2299a2299a2299a22a9a22a9a22a9a22b9a22b9a22b9a22b9a22c9a22c9a22c9a22c9a1ad9a1ad9a1ae9a1ae9a1ae9a1af9a1af9a1af9a1b09a1b09a1b09a1b19a1b19a1b29a1b29a1b39a1b39a1b49a1b49a1b59a1b69a1b69a1b79a1b89a1b89a2399a9bb9a9bc9a9bd9a9bf9a9bf9a9c19a9c39a9c49a9c69a9cc9a9cf9a9549a95a9a9659a000000000000000000003a6a73a6a73a7a73a7a73a7a73a7a73a8a73a8a73a8a73a8a73a8a7328a7329a72a8a7228a7229a7229a7229a722aa722aa722aa722aa722ba722ba722ba722ba722ba722ca722ca71ada71ada71ada71aea71aea71aea71afa71afa71afa71b0a71b0a71b1a71b1a71b1a71b2a71b2a71b3a71b3a71b4a71b5a71b5a71b6a71b7a7237a7238a7239a71baa79bba79bda79bea79bfa79c0a79c2a79c4a79c6a79c9a79cfa7954a795aa7965a7000000000000000000003a6ac3a6ac3a7ac3a7ac3a7ac3a7ac3a8ac3a8ac3a8ac3a8ac3a8ac3a9ac329ac329ac329ac329ac32aac32aac32aac22aac22aac22aac22bac22bac22bac22bac22bac22cac22cac1adac1adac1adac1aeac1aeac1aeac1afac1afac1afac1b0ac1b0ac1b1ac1b1ac1b1ac1b2ac1b2ac1b3ac1b3ac1b4ac1b5ac1b5ac1b6ac1b7ac237ac238ac239ac1baac9bbac9bdac9beac9bfac9c0ac9c2ac9c4ac9c6ac9c9ac9cfac954ac95aac965ac00000000000000042623426223a7203a7213a7203a7203a8203a8203a8203a81f3281f328203291e3291e3291e3291e3291d32a1b32a1a32b1832b1832b1632c1432c1432c1332d1232d1232d1132d1032e1032e1032e0f32f0f32f0e32f0e3300d3300d3310b2b10b2b10a2b20a2b20a2b3092b3082b4082b5082b5082b6072b6072b7062b8062b906abb07abc07abd07abe07abf06ac006a4305ac305ac504a4a03a51029d8029e301000000000000000000004259a4259a4259a4259a4269a4269a3a69a3a69a3a79a3a79a3a79a3a79a3a79a3a89a3289a3289a2a89a2a89a2a89a2a99a2a99a2a99a2aa9a2aa9a2aa9a2aa9a2ab9a2ab9a2ab9a2ac9a22c9a22c9a22c9a22d9a2ae602ae5f2af5b2af592af562b0542b0512b14f2b14d2b24c2b2492b3472b3452b4422b4412b53d2b53b2b63a2b7382b8362b8352ba44abb3cabc3cabd3aabe38abf35a4133a4232a4431a4630a4b2ba4e289d2269d8259e32300000000000000000000425a2425a2425a2425a2426a2426a23a6a23a6a23a7a23a7a23a7a23a7a23a7a23a8a2328a2328a2328a2328a2329a2329a22a9a22a9a22a9a22aaa22aaa22aaa22aba22aba22aba22aba222ca222ca222ca222da222da222da222ea222ea222ea222fa222fa2230a2 (i-3436)) else
    (entry 20 0x9400c9430c9480c94a0c8d20c8da0c8650c0000012c9912f9913299135991389913c9900000942999469994b998cf998d3998da998e5990000012ca61aea6131a6137a613ba693fa6942a6946a694ba694fa6953a68d9a68e4a60000012caa1aeaa131aa137aa13baa93faa942aa946aa94baa94faa953aa8d9aa8e4aa000000000000000000001bc0c9bf0c9c10c9450c94b0c9530c9590c8e30c0000012a991ac9912f9913299135991399993d9993f999429994499946999499994c9994f999549995a998e599000001aaa61aba61ada6130a6133a6136a6138a693ca6940a6942a6946a694ba694fa6953a695aa6965a600000000000000000000000001b50c2380c9bb0ca3c0ca3f0c9c40c9c80c94b0c94e0c9530c9590c9640c00000227991a8991a9991ab991ae9913199133999b7999ba999bc999bf999429994499947999499994c99950999549995a999659900000327a62a8a61a9a61aba61ada61b0a61b3a6136a69b9a69bba69bfa69c2a6944a6946a6949a694ca694fa6954a695aa6965a600000327aa2a8aa1a9aa1abaa1adaa1b0aa1b3aa136aa9b9aa9bbaa9bfaa9c2aa944aa946aa949aa94caa94faa954aa95aaa965aa000000000000000000000000000000000000000000000000003262c3262e3262a3262d3262b2a72a2a7282a72a2a7282a7262a8272a82722827229222291c22a1a22a1922a1822a1822b1522b1422b1322c1222c1222c1122d1022d1022d0f22d0e22e0d22e0d22f0d22f0b22f0b2300b2300a23109231092320923209233082330823407234072350623606ab907ab907aba07aba07abb06abd06abe06abf05a4005a4204a4304a4504a4a03a4d029d1029d8029e201000003249932499325993259932599325992a6992a6992a6992a6992a6992a7992a7992a7992a7992279922899228992289922899228991a8991a9991a9991a9991a9991aa991aa991aa991aa991ab991ab991ab991ac991ac991ac991ac991ad991ad991ae991af5d1af59230551b0532314f2314d2324a1b2461b3431b3401b43da3747a3746a3845a3844a3941a3a3fa3b3da3c3aa3d37a3e35a4033a4132a4331a44309c62f9c82b9cb2b9ce289d2269d8249632200000324a1324a1325a1325a1325a1325a12a6a12a6a12a6a12a6a12a6a12a7a12a7a12a7a12a7a12a7a1228a1228a1228a1228a1228a1228a1229a1229a11a9a11a9a11a9a11aaa11aaa11aaa11aaa11aba11aba11aba11aca11aca11aca11ada11ada11ada11aea11aea11afa11afa11b0a11b0a11b1a11b1a11b2a11b3a11b3a19b6a19b6a19b7a19b7a19b8a19b9a19baa19bba19bca19bea19bfa19c1a19c2a19c4a19c6a1949a194ca194fa1954a195ba1966a1000000000000000000000000000000325a6325a6325a6325a6325a62a5a62a6a62a6a62a6a6326a62a7a62a7a62a7a62a7a62a7a6228a6228a6228a61a8a6228a6229a61a9a61a9a61a9a61a9a61aaa61aaa61aaa61aaa61aba61aba61aba61aca61aca61aca61ada61ada61ada61aea61aea61afa61afa61b0a61b0a61b1a61b1a61b2a61b3a61b3a6235a61b6a69b7a69b8a6a38a69b9a69baa69bba69bca69bea69bfa69c1a69c2a69c4a69c6a6949a694ca6950a6954a695ba6966a6000000000000000000000000000000325aa325aa325aa325aa325aa2a5aa2a6aa2a6aa2a6aa2a6aa2a6aa2a7aa2a7aa2a7aa2a7aa2a8aa228aa228aa228aa229aa229aa1a9aa1a9aa1a9aa1aaaa1aaaa1aaaa1aaaa1abaa1abaa1abaa1acaa1acaa1acaa1adaa1adaa1adaa1aeaa1aeaa1afaa1afaa1b0aa1b0aa1b1aa1b1aa1b2aa1b3aa235aa235aaa36aa9b7aa9b7aaa38aa9b9aa9baaa9bbaa9bcaa9beaa9bfaa9c1aa9c2aa9c4aa9c6aa949aa94caa950aa954aa95baa966aa000001ad981b0981b3981b5981b7981ba981bd988c2988c5988c7988c99894b98953988da988e598000001aea71b4a71b9a71bda78c2a7 (i-4009)))))

def cap2_9 (i : ℕ) : ℕ := pickCue2 i / 524288
def tilt2 (i : ℕ) : Bool := decide (cap2_9 i = 1)

def note2 (i : ℕ) : Sea.Cue :=
  Sea.lnS (pickCue2 i) fun code =>
  Sea.lnS ((code/32768)%16) fun j =>
  Sea.Cue.buildStrict (desk2.book.row i) (boxA2 (code%256)) (boxB2 ((code/256)%128)) (alphaAt2 j) (pivotAt2 j) 40344010 13
def inspect2 (j : ℕ) : Bool :=
  @Sea.verify rowMode2 false (desk2.book.row j) (note2 j) (tilt2 j) 1069
private theorem extend2 (p n : ℕ)
    (u : allN p inspect2 = true) (v : allN n (fun j => inspect2 (p+j)) = true) :
    allN (p+n) inspect2 = true := by
  refine allN_eq.mpr ?_
  intro j hj
  by_cases h : j < p
  · exact allN_eq.mp u j h
  have hx := allN_eq.mp v (j-p) (by omega)
  rwa [show p+(j-p) = j by omega] at hx
private theorem batch2_0 : allN 224 (fun i => inspect2 (0+i)) = true := by decide +kernel
private theorem upto2_224 : allN 224 inspect2 = true :=
  extend2 0 224 (by rfl) batch2_0
private theorem batch2_224 : allN 224 (fun i => inspect2 (224+i)) = true := by decide +kernel
private theorem upto2_448 : allN 448 inspect2 = true :=
  extend2 224 224 upto2_224 batch2_224
private theorem batch2_448 : allN 224 (fun i => inspect2 (448+i)) = true := by decide +kernel
private theorem upto2_672 : allN 672 inspect2 = true :=
  extend2 448 224 upto2_448 batch2_448
private theorem batch2_672 : allN 224 (fun i => inspect2 (672+i)) = true := by decide +kernel
private theorem upto2_896 : allN 896 inspect2 = true :=
  extend2 672 224 upto2_672 batch2_672
private theorem batch2_896 : allN 224 (fun i => inspect2 (896+i)) = true := by decide +kernel
private theorem upto2_1120 : allN 1120 inspect2 = true :=
  extend2 896 224 upto2_896 batch2_896
private theorem batch2_1120 : allN 224 (fun i => inspect2 (1120+i)) = true := by decide +kernel
private theorem upto2_1344 : allN 1344 inspect2 = true :=
  extend2 1120 224 upto2_1120 batch2_1120
private theorem batch2_1344 : allN 224 (fun i => inspect2 (1344+i)) = true := by decide +kernel
private theorem upto2_1568 : allN 1568 inspect2 = true :=
  extend2 1344 224 upto2_1344 batch2_1344
private theorem batch2_1568 : allN 224 (fun i => inspect2 (1568+i)) = true := by decide +kernel
private theorem upto2_1792 : allN 1792 inspect2 = true :=
  extend2 1568 224 upto2_1568 batch2_1568
private theorem batch2_1792 : allN 224 (fun i => inspect2 (1792+i)) = true := by decide +kernel
private theorem upto2_2016 : allN 2016 inspect2 = true :=
  extend2 1792 224 upto2_1792 batch2_1792
private theorem batch2_2016 : allN 224 (fun i => inspect2 (2016+i)) = true := by decide +kernel
private theorem upto2_2240 : allN 2240 inspect2 = true :=
  extend2 2016 224 upto2_2016 batch2_2016
private theorem batch2_2240 : allN 224 (fun i => inspect2 (2240+i)) = true := by decide +kernel
private theorem upto2_2464 : allN 2464 inspect2 = true :=
  extend2 2240 224 upto2_2240 batch2_2240
private theorem batch2_2464 : allN 224 (fun i => inspect2 (2464+i)) = true := by decide +kernel
private theorem upto2_2688 : allN 2688 inspect2 = true :=
  extend2 2464 224 upto2_2464 batch2_2464
private theorem batch2_2688 : allN 224 (fun i => inspect2 (2688+i)) = true := by decide +kernel
private theorem upto2_2912 : allN 2912 inspect2 = true :=
  extend2 2688 224 upto2_2688 batch2_2688
private theorem batch2_2912 : allN 224 (fun i => inspect2 (2912+i)) = true := by decide +kernel
private theorem upto2_3136 : allN 3136 inspect2 = true :=
  extend2 2912 224 upto2_2912 batch2_2912
private theorem batch2_3136 : allN 224 (fun i => inspect2 (3136+i)) = true := by decide +kernel
private theorem upto2_3360 : allN 3360 inspect2 = true :=
  extend2 3136 224 upto2_3136 batch2_3136
private theorem batch2_3360 : allN 224 (fun i => inspect2 (3360+i)) = true := by decide +kernel
private theorem upto2_3584 : allN 3584 inspect2 = true :=
  extend2 3360 224 upto2_3360 batch2_3360
private theorem batch2_3584 : allN 224 (fun i => inspect2 (3584+i)) = true := by decide +kernel
private theorem upto2_3808 : allN 3808 inspect2 = true :=
  extend2 3584 224 upto2_3584 batch2_3584
private theorem batch2_3808 : allN 224 (fun i => inspect2 (3808+i)) = true := by decide +kernel
private theorem upto2_4032 : allN 4032 inspect2 = true :=
  extend2 3808 224 upto2_3808 batch2_3808
private theorem batch2_4032 : allN 224 (fun i => inspect2 (4032+i)) = true := by decide +kernel
private theorem upto2_4256 : allN 4256 inspect2 = true :=
  extend2 4032 224 upto2_4032 batch2_4032
private theorem batch2_4256 : allN 224 (fun i => inspect2 (4256+i)) = true := by decide +kernel
private theorem upto2_4480 : allN 4480 inspect2 = true :=
  extend2 4256 224 upto2_4256 batch2_4256
private theorem batch2_4480 : allN 102 (fun i => inspect2 (4480+i)) = true := by decide +kernel
private theorem upto2_4582 : allN 4582 inspect2 = true :=
  extend2 4480 102 upto2_4480 batch2_4480
theorem paid2 : allN desk2.book.size inspect2 = true := upto2_4582
end Iris71.Certificate.Corridor.Auction.Port
end

section
namespace Iris71.Certificate.Corridor.Auction.Port
open Iris71.Geo Iris71.Geo.Radial
set_option maxHeartbeats 90000000
set_option maxRecDepth 65000
abbrev rowMode4 : Sea.Mode := ⟨1627,0,47275,by decide,by decide,by decide⟩

-- Each row selects a box, one of sixteen tangents and a tilt bit.
private def boxA4 (i : ℕ) : ℕ :=
  (entry 31 0xfdfead6ca952b02c911f47f8b8af99e10ed9c5a1963c13c259be518386732706587f720acc556410ead19021d3493032bcedc0656f4700a2514980caa620010de79801946a8802865c400237691001a108e0028b444004d4ff0007a49f00061106000c1fe000125ad00014bd30001da7e0003abb40005bcc8000788b0000daf60001a60c0002ead80005cb00000a6cc00010e5800021c70000410300007c620000cc6000010dd80001d4d000036be00006c440000d7b80001a5b00003316000065c40000c9e800019230000303e00005cd40000b738000169900002c620000585c0000ae48000157b000029f20000537c0000a53000014430000281e0000500c00009fa800013a70000271a00004dcc00009ac8000133f0000261600004b5c000095e800012a300002512000049bc000092a8000123b0000240e000047b400008dc8000119f0000230a000045ac00008a8800011370000223a0000440c00008678000109b00002102000040cc000080c80000fcb00001f6200003df400007b180000ec7000018ae000030f4000060480000bef000017aa00002eec00005c380000b6d0000167200002c14000057580000ab70000153a00002a0c000050d800009b300001262000023f40000464800008af0000112a000021ec00004238000082d0000102600001f1400003d58000079100000eee00001d7400003948000070f00000db600001b0400003468000067300000cb2000018fc0000305800005f100000b7a0000168c00002c48000056f00000ace00001554000029080000507000009da0000134c000025c8000049f000008d60000114400001f4800003cf0000076a00000e6c00001c080000367000006be00000d34000019980000319000005fe00000b940000165800002b10000052e000009f400001318000026100000492000008bc000010a800001fb000003c20000071c00000d680000193000002f20000057c00000a280000000 (i-0))
private def boxB4 (i : ℕ) : ℕ :=
  (entry 19 B16.x10 (i-0))
private def alphaAt4 (i : ℕ) : ℕ :=
  (entry 31 0xdeebdf018cc034e6c220f9c4e8c0da28bcbe4cef8ce8bfdbad239d3141fb9a57aafc009c078e3515b2b4f9ee3dc1e36fa3e7661d90bbcae25c4f135f1b40 (i-0))
private def pivotAt4 (i : ℕ) : ℕ :=
  (entry 32 0xd6959000bf4e1000aa9680009826800087bdd000792330006c23b000609200005645c0004d1b100044f1f0003dae00003735d0003172f0002c4da00027802000 (i-0))
private def pickCue4 (i : ℕ) : ℕ :=
  (if i < 2296 then (if i < 1148 then (if i < 574 then (entry 20 0xe9b8ee9d8ee9e8eea08eea28eea48eea68e000000000000000000000000000000000000000000000000000000000000e9b8ee9d8ee9e8eea08eea28eea48eea68e000000000000000000000000000000000000000000000000000000000000e9ba2e9ca2e9ea2ea08eea28eea48eea68e000000000000000000000000000000000000000000000000000000000000e9ba4e9ca4e9ea4ea0a4ea1a4ea4a4e25a4000000000000000000000000000000000000000000000000000000000000e9aaae9caae9eaaea0aaea1aaea4aae25aa00000000000000000000000000000000000000000000000000000000000000000e9aace9cace9eacea0acea1acea4ace25ac00000000000000000000000000000000000000000000000000000000000000000e9aaee9caee9eaeea0aeea1aeea4aee25ae00000000000000000000000000000000000000000000000000000000000000000e9ab0e9cb0e9eb0ea0b0ea1b0ea4b0e25b000000000000000000000000000000000000000000000000000000000000000000e9ab1e9cb1e9eb1ea0b1ea1b1ea4b1e25b10000000000000000000000000000000000000000000000000000000000000000000000e98b2e99b2e9bb2e9db2e9eb2ea0b2ea1b2ea4b2e25b20000000000000000000000000000000000000000000000000000000000000000000000e98b3e99b3e9bb3e9db3e9eb3ea0b3ea1b3ea4b3e25b30000000000000000000000000000000000000000000000000000000000000000000000e98b4e99b4e9bb4e9db4e9eb4ea0b4ea1b4ea4b4e25b40000000000000000000000000000000000000000000000000000000000000000000000e98b5e99b5e9bb5e9db5e9eb5ea0b5ea1b5ea4b5e25b50000000000000000000000000000000000000000000000000000000000000000000000e98b6e99b6e9bb6e9db6e9eb6ea0b6ea1b6ea4b6e25b60000000000000000000000000000000000000000000000000000000000000000000000e98b7e99b7e9bb7e9db7e9eb7ea0b7ea1b7ea4b7e25b70000000000000000000000000000000000000000000000000000000000000000000000f978ef988ef9a8ef1b8ef1d8ef1f8ef228ef238efad03fae03fb003fb003fb003fb103fb103fb203fb203fb203fb203fb203fb303fb303fb303fb403fb403fb403fb503fb503fb503fb602fb602fb602fb602fb702fb702fb702fb702fb702fb802fb802fb802fb802f3902f3902f3902f3a02f3a02f3a020000000000000000000000000000000000000000000000000000000000000000000000000000000000000f979ff989ff199ff1b9ff1d9ff1e9ff219ff229ff239ff249ff269ff269ff279ff279ff279ff279ff289ff289ff289ff289fea89fea99fea99fea99feaa9feaa9feaa9feab9feab9feab9feab9feac9feac9feac9feac9feac9feac9fead9fead9fead9fead9feae9feae9feae9fe2f9fe2f9fe2f9fe309f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000f97aaf98aaf99aaf1baaf1daaf1eaaf21aaf22aaf23aaf24aaf26aaf26aaf27aaf27aaf27aaf27aaf28aaf28aaf28aaf28aaea8aaea9aaea9aaea9aaeaaaaeaaaaeaaaaeabaaeabaaeabaaeabaaeabaaeacaaeacaaeacaaeacaaeacaaeadaaeadaaeadaaeadaaeaeaaeaeaaeaeaae2eaae2faae2faae2faa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000f97b2f98b2f19b2f1bb2f1db2f1eb2f21b2f22b2f23b2f24b2f26b2f26b2f27b2f27b2f27b2f27b2f28b2f28b2f28b2f28b2ea8b2ea9b2ea9b2ea9b2eaab2eaab2eaab2eaab2eabb2eabb2eabb2eabb2eacb2eacb2eacb2eacb2eacb2eadb2eadb2eadb2eadb2eaeb2eaeb2eaeb2e2eb2e2fb2e2fb2e2fb2000000000000000000000000000000000000000000000000000000000000000000000000000 (i-0)) else
    (entry 20 0x69b8e69d8eda08eda38eda58eda78edaf04daf04daf04e2f04e3004e3004e3004e3004e3004e3104e3104e3104e3104e3204e3204e3204e3204e3304d2c8ed2c8edad8edad8edad8edad8edad8edad8edae8edae8edae8edae8edaf8edaf8edaf8edaf8edb08edb08edb08edb08edb18edb18ed328ed328ed328ed338ed338ed348ed348ed358ed358ed368edbc17d3c17d3d17d3d17d3e17d3f17d3f17d4017d4017d4117d4217d4317cc317cc417cc517cc617cc717cc817cc917c4b17c4c17c4e17c5517bdf17b69170000069a9f69c9fd9f9fda09fda29fda49fda69fda69fda69fda79fda79fda79fda79fda79fda89fda89fda89fda89fda99fda99fda99fdaa9fdaa9fdaa9fdab9fd2b9fd2b9fd2b9fd2b9fd2b9fd2b9fd2c9fd2c9fd2c9fd2c9fd2d9fd2d9fd2d9fd2d9fd2d9fd2d9fdae9fdae9fdae9fdaf9fdaf9fdaf9fd2f9fd309fd309fd309fd319fd319fd319fd329fd329fd339fcb39fcb49fcb49fcb59fcb793cb991d3e7bd3f7ad3f78d4078cc174cc272cc370cc36ecc46ccc56acc667cc766cc963c4a60ccc5fc4d5dc5559bdf55be9540000069aaa69caad9faada0aada2aada4aada6aada6aada6aada7aada7aada7aada7aada7aada8aada8aada8aada8aada9aada9aada9aada9aadaaaadaaaadaaaad2baad2baad2baad2baad2baad2baad2caad2caad2caad2caad2caad2daad2daad2daad2daad2daad2eaad2eaadaeaadaeaadafaadafaad2faad30aad30aad30aad31aad31aad31aad32aad32aad33aad33aad33aad34aacb4aacb5aacb6aacb7aacb7aacb8aacb9aacbbaacbcaac3eaac3faac40aac42aac43aac45aac47aac49aabcbaabcdaabd6aab61aab6caa000007198e71a8ee1d8ee1f8ee218ee228ee248eeac04eae04eae04eae04eaf04eaf04eaf04eb004eb004eb004eb004eb104eb104eb104eb204eb204eb204eb204eb303eb303eb303e2c8ee2d8ee2d8ee2d8ee2e8ee2e8ee2e8ee2e8ee2f8ee2f8ee2f8edb08edb08edb08edb18edb18edb18ee3903e3903e3903e3903e3a03e3a03e3a03e3a03e3b03e3c02e3c02e3d02e3d02e3e02e3e02e3f02dc117d4117d4217dc202dc202dc302dc402d4717cc817cc917cca17d4a01d4b01c4f17c5117c5417b588eb5d8eb638eaee8e000007199fe1d9fe1e9fe209fe229fe239fe249fe259fe259fe269fe269fe269fe279fe279fe279fe289fe289fe289fe289fe299fe299fe299fe299fe2a9fe2a9fe2a9fe2b9fdab9fe2b9fe2c9fe2c9fdac9fdac9fdad9fdad9fdad9fdad9fdad9fdae9fdae9fdae9fdaf9fdaf9fdaf9fdaf9fdb09fdb09fdb09fdb19fd319fd319fd329fd329fd339fd339fd339fd349ed3791dbe74dbf73d406fd406ed416bd4268d4366d4464d4562d4660cc75ecc85ccca5bccb5accd59c4f57c5156c5355b588eb5d8eb638eaee8e00000719aae1daae1eaae20aae22aaea3aae24aae25aae25aae26aae26aae26aae27aae27aae27aae28aae28aae28aae28aae29aae29aae29aae29aae29aae2aaae2aaae2aaadabaae2baae2caae2caadacaadacaadadaadadaadadaadadaadadaadaeaadaeaadaeaadaeaadaeaadafaadafaadafaadb0aadb0aadb1aad31aad31aad31aad32aad32aad33aad33aad34aad34aad35aacb6aacb6aacb7aacb8aacb9aac3baac3caac3faac40aac42aabc4aabc6aabc8aabcbaabcdaabd0aabd3aab57aab5caab63aaaee8e0000000000718b271ab2e1db2e1eb2e20b2e22b2ea3b2e24b2e25b2e25b2e26b2e26b2e26b2e27b2e27b2e27b2e27b2e28b2e28b2e28b2e29b2e29b2e29b2e29b2e29b2e2ab2e2ab2e2ab2dabb2e2bb2e2cb2e2cb2dacb2dacb2dadb2dadb2dadb2dadb2dadb2daeb2daeb2daeb2daeb2daeb2dafb2dafb2dafb2db0b2db0b2db1b2d31b2d31b2d31b2d32b2d32b2d33b2d33b2d34b2d34b2d35b2cb6b2cb6b2cb7b2cb8b2cb9b2c3ab2c3cb2c3fb2c40b2c42b2c44b2bc6b2bc8b2bcbb2bcdb2bd0b2bd3b2b57b2b5cb2b63b2b6eb2 (i-574))) else
    (if i < 1722 then (entry 20 0x4acaf4adaf4adaf4adaf4adaf4aeaf4aeaf4aeaf4afaf4afafb31afb32afb32afb32afb33afb33afb34afb34afb35afb36afb36afb37afbb7afbb8afbb9afbb9afbbbafbbcafbbeafbbfafbc1afbc2afb44afb46afb48afb52afb5dafb68af000000000059b9b59d9b59e9b5a09b5a29b5a39b5a49b5a49b5a49b5a49b5a59b5259b5259b5269b5269b5269b5279b5279b5279b5279b5279b5289b5289b5289b5299b5299b5299b52a9b52a9b52a9b52a9b52b9b52b9b52b9b52b9b52b9b52c9b52c9b52c9b4ac9b4ad9b4ad9b4ad9b4ae9b4ae9b4ae9b4af9bbb19bbb29bbb29bbb29bbb39bbb39bbb49bbb49bbb59bbb59bbb69bbb79bbb79bbb89bbb99bbba9bbbb9ac3f8bc4086c4183c4381c447ec467cbc77abca77bce6dbd662b5c5db675a000000000059ba859da859ea85a0a85a2a85a3a85a4a85a4a85a4a85a4a85a5a85a5a85a5a85a6a85a6a8526a8526a8527a8527a8527a8527a8528a8528a8528a8528a8529a8529a852aa852aa852aa852aa852ba852ba852ba852ba852ba852ca852ca852ca852ca852da84ada84ada84aea84aea84aea84aea8bb1a8bb1a8bb2a8bb2a8bb2a8bb3a8bb3a8bb4a8bb5a8bb5a8bb6a8bb6a8bb7a8bb7a8bb8a8bb9a8bbaa8bbca8bbea8bbfa8bc1a8bc2a8bc4a8b46a8b49a8b4ba8b52a8b57a8b5ea8b69a8000000000059caf59daf59faf5a0af5a2af5a3af5a4af5a4af5a4af5a4af5a5af525af525af526af526af526af526af527af527af527af527af528af528af528af528af529af529af52aaf52aaf52aaf52aaf52baf52baf52baf52baf52baf52caf52caf52caf52caf4adaf4adaf4adaf4adaf4aeaf4aeaf4aeafbb1afbb1afbb2afbb2afbb2afbb3afbb3afbb4afbb5afbb5afbb6afbb6afbb7afbb7afbb8afbb9afbbaafbbcafbbeafbbfafbc1afbc2afbc4afb46afb49afb4bafb52afb57afb5eafb69af000000000061b7961d7961e7962079621796237962609628086290762b0762c0662e0662f0563105d3803d3b03d3f03d4202d4602c4b17ccd01bd317bd717b5d17b68170000061a9c61c9c61d9c61f9c6219c5a29c5a39c5a49c5a69c5a79c5a89c52a9c52b9cdae9cc309cc349cc379cc4081c427cc4575c4672c4a69c4c65bcf61bd35dbd75bbdd58b68550000061aa861ca861da861fa8621a8622a85a3a85a4a85a6a85a7a85a8a85a9a852ba8daea8c30a8bb3a8c37a8bbba8bbfa8bc2a8b47a8b49a8b4ca8b4fa8b53a8b58a8b5fa8b6aa8000000000061aaf61caf61daf61faf621af622af5a3af5a4af5a6af5a7af5a8af529af52bafdaeafc30afbb3afc37afbbbafbbfafbc2afb47afb49afb4cafb4fafb53afb58afb5fafb6aaf000003ab9da359dac89d9e59d000003abaaa35aaac8aa9e5aa00000b359daca9da659d00000b38aaacaaaa65aa00000b3a9dacc9da659d00000425aabaaaab3aaaaccaaa65aa00000bae8ebbb8eb4f8eae68e00000bad9fbbe9fb4f9fae69f00000bb0aabbeaab4faaae6aa00000ba59dbac9dc349dbc29db529dae68e0000000000ba5aabacaac34aabc2aab52aaae6aa0000000000c289dc2f9dc399dbc59db538eae78e0000000000c28aac2faac39aabc5aab53aab67aa000000000059f8e5a18eca48e5268ecaa8ecad8ecb38ec3a8ec458ebd38eb678e000000000059f9f5a09fca49f5259fca99fcac9fcb19fc399fc4591bd38eb678e000000000059faa5a0aaca4aa525aaca9aacacaacb1aac39aac45aabd3aab67aa0000000000d218ed238eca88ecab8ecb08ecb88ec418ec4a8ebd88eb688e0000000000d209fd229fca79fcaa9fcae9fcb69fc4191c4a8ebd88eb688e0000000000d21aad22aaca4aad27aacaaaacaeaacb6aac40aac49aabd8aab68aa00000d218ed248eda78ed2c8ed328ecb98ec438ec4c8ebd98eb698e00000d209fd239fda79fd2b9fd309fcb79fc438ec4c8ebd98eb698e00000d20aad23aada7aad2baad30aacb7aac42aac4caabd9aabe9aa0000069a8e (i-1148)) else
    (entry 20 0x9d99c9e39c00000428a842ca82b1a89b7a8a42a8a4ea89d9a89e4a800000000004ab793317933879ac079ac679a4f79a59799e47900000000002ab9c32f9c3379cabf9cac69ca4f9ca599ca649c00000000003aaa832fa8337a8abfa8ac6a8a4fa8a59a8a64a800000000004a77942b793b0793b5793bb79ac679a5379a64790000000000000004a59c4a99c3aa9c3ac9c3b19c3b69cb3b9cac69cad39ca648400000000004a3a84a5a8428a83aaa83aca83b1a83b6a8b3ba8ac6a8ad3a8a64a800000000005229b4a59b4249b4259b4259b4259b4259b4259b4269b4269b4269b4269b4279b4279b4279b4279b4279b4289b4289b4289b4289b4289b4289b4299b4299b4299b4299b4299b4299b42a9b42a9b42a9b42a9b42a9b42a9b42b9b42b9b42b9b42b9b42b9b42b9b42c9b42c9b42c9b42c9b3ad9b3ad9b42d9b42d9b42e9b42e9b42e9b42e9b42f9b42f9b42f9b4309b4309b4309b3b19b3b29b3b29b3b29b3b39b3b39b3b49b3b49b3b59b3b59b3b69bab89bab99baba9baba9babb9bb3c9bb3d9bb3e9bb3f9bb409bac39bac49bac69bac79bb499bad488a657d0000000000522a8524a84a4a84a4a84a4a84a4a84a4a84a5a84a5a84a5a84a5a84a5a84a6a84a6a84a6a84a6a8426a8427a8427a8427a8427a8427a8428a8428a8428a8428a8429a8429a8429a8429a842aa842aa83aaa83aba83aba83aba83aba83aba83aba83aca83aca83aca83aca842da842da842da842da842da842ea842ea842ea842fa83afa83afa83b0a83b0a83b0a83b1a83b1a83b1a83b2a83b3a83b3a83b4a83b4a83b5a83b5a83b6a8ab8a8ab9a8ab9a8abaa8abba8b3ba8b3ca8b3ea8b3fa8b40a8ac3a8ac4a8ac6a8ac7a8b49a8ad4a8ae5a80000051e9b5209b5229b4a39b4a49b4a69b4a89b42a9b42b9b42d9b42e9b4309b4329b3b49bb3c9bb479bad47eae5710000059ea8520a8522a8523a84a4a84a6a84a8a842aa842ba842da842ea8430a83b3a8b3ca8b48a8ad5a8ae6a80000059eaf520af522af523af4a4af4a6af4a8af42aaf42baf42daf42eaf430af3b3afb3cafb48afad5afae6af0000059f9b5209b4a19b4a29b4a49b4a69b4a89b4a99b4ab9b4ac9b4ae9b4309bb379bbbd9bb4689b517cadb70ae6690000059fa85a0a8521a84a3a84a4a84a6a84a8a84a9a84aba84aca84aea842fa8431a8433a8bb6a8bbca8b46a8b51a8adca8ae7a80000059faf5a0af4a1af4a3af4a4af4a6af4a8af4a9af4abaf4acaf4aeaf42faf431af433afbb6afbbcafb46afb51afadcafae7af0000051e9b51f9b5219b5229b5229b5239b5239b5239b5239b5249b5249b5249b5249b5259b5259b5259b5259b5269b5269b5269b5279b5279b5279b5279b5289b5289b5289b5289b5299b5299b4a99b4aa9b4aa9b4aa9b4ab9b4ab9b4ab9b4ab9b4ab9b4ac9b4ac9b4ac9b4ad9b4ad9b4ad9b4ad9b4ae9b4ae9b4ae9b4ae9b4af9b4af9bb329bb329bb329bb339bb339bb349bb349bbb59bb359bbb69bbb69bbb79bbb89bbb89bbb99bbba9bbbb9bbbc9bbbe9bbc18cbc28abc485bc583bc782bc97fb5171b5c66ae65f0000059ea851fa8521a8522a8522a8523a8523a8523a8523a8524a8524a8524a8524a8524a8525a8525a8525a8526a8526a8526a8527a8527a8527a8527a8528a8528a8528a8528a8529a8529a84a9a84aaa84aaa84aaa84aaa84aba84aba84aba84aba84aca84aca84aca84aca84ada84ada84ada84ada84aea84aea84aea84afa84afa8b31a8b32a8b32a8b33a8b33a8b33a8b34a8b34a8b35a8b36a8b36a8b37a8bb7a8bb8a8bb9a8bbaa8bbba8bbca8bbea8bbfa8bc1a8bc2a8b44a8b46a8b48a8b52a8b5da8b68a80000059eaf51faf521af522af522af523af523af523af523af523af524af524af524af524af525af525af525af526af526af526af527af527af527af527af528af528af528af528af529af529af4a9af4aaaf4aaaf4aaaf4aaaf4abaf4abaf4abaf4abaf4acaf4acaf4acaf (i-1722)))) else
    (if i < 3444 then (if i < 2870 then (entry 20 0x32f9833098330983309833198331983329833398333983349833498335983369833798338982b998aba98abb98a3d98abe98abf98ac098ac298ac498a4698a4f98a5a98a659600000000004a1a74a3a74a4a74a6a74a6a74a6a74a7a74a7a74a7a74a8a74a8a74a8a74a8a7428a7429a7429a7429a73a9a73a9a73a9a73aaa73aaa73aaa732ba732ba732ba732ba732ba732ca732ca732ca732ca732da732da732da732ea732ea732ea732fa732fa732fa7330a7330a7331a7331a7331a7332a7333a7333a7334a7335a7336a7336a7337a7338a72b9a7abaa7a3da7a3ea7abfa7ac0a7ac2a7ac4a7a46a7a4fa7a5aa7a65a700000000004a1ad4a3ad4a4ad4a6ad4a6ad4a6ad4a7ad4a7ad4a7ad4a8ad4a8ad4a8ad428ad428ad429ad429ad429ad3a9ad3a9ad3a9ad3aaad3aaad3aaad3abad3abad3abad3abad3abad3acad3acad3acad3acad32dad32dad32dad32ead32ead32ead32fad32fad32fad330ad330ad331ad331ad331ad332ad333ad333ad334ad335ad336ad336ad337ad338ad2b9adabaada3dada3eadabfadac0adac2adac4ada46ada4fada5aada65ad00000000000000000000523984a49842498424984249842598425984259842598425983a5983a6983a6983a6983a6983a6983a7983a7983a7983a7983a8983a8983a8983a9983a9983a9983a9983a9983aa983aa983aa983aa983aa983ab943ab923ac513ac4f3ad4c3ad4b3ad4b3ad4b3ae493ae483ae473af463af463af463b0463b0463b1403b13f3b13e3b23d3b23b3b3393b3383b4373b4353b5353b6343b6323b7303b82fabb2eb3c2eb3d2eb3e2eb3e2eb3f2eb402db412db432bb4429b4629b4826ace24ad821a621f00000000000000000000523a34a4a3424a3424a3424a3425a3425a3425a3425a3425a33a5a33a5a33a6a33a6a33a6a33a6a33a7a33a7a33a7a33a7a33a7a33a8a33a8a33a8a33a9a33a9a33a9a33a9a33a9a33aaa33aaa33aaa33aaa33aaa33aba33aba33aba33aba33aba33aca33aca33aca33aca33ada332da33ada332ea33aea33aea33afa33afa33afa33b0a3330a3331a3331a3332a3333a3333a3334a3335a3335a3336a3a39a3abaa3abba3abba3abda3abea3abfa3ac0a3ac2a3ac4a3ac6a3ac9a3acfa3a5a87a6580000000000000000521a7523a7524a74a4a74a4a74a5a74a5a74a5a74a5a7425a7425a7426a7426a7426a7426a7426a7427a7427a7427a73a7a73a7a73a7a73a8a73a8a73a8a73a9a73a9a73a9a73a9a73a9a73a9a73aaa73aaa73aaa73aaa73aaa73aba73aba73aba73aba73aca73aca73aca73aca73ada73ada73ada73aea73aea73aea73afa73afa73afa73b0a7330a7331a7331a7332a7332a7333a7334a7a37a7a38a7a38a7a39a7abaa7abba7abba7abda7abea7abfa7ac1a7ac2a7ac4a7ac6a7ac9a7acfa7a5aa7a65a70000000000520ad521ad523ad4a4ad4a4ad4a4ad4a5ad4a5ad425ad425ad426ad426ad426ad426ad426ad427ad427ad427ad427ad3a7ad3a7ad3a8ad3a8ad3a8ad3a9ad3a9ad3a9ad3a9ad3aaad3aaad3aaad3aaad3aaad3abad3abad3abad3abad3acad3acad3acad3acad3adad3adad3adad3aead3aead3aead32fad3afad3afad3b0ad330ad331ad331ad332ad332ad333ad334ada37ada38ada38ada39adabaadabbadabbadabdadabeadabfadac1adac2adac4adac6adac9adacfada5aada65ad00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094e79963790000032a9c2b09c2bd9c9ce9c9639c0000032aa82b0a82bda89cea8963a8000003b0793b579a42799d279963790000032c9c2329c3b59ca429c9d29c9e39c0000032ca822fa8233a8238a8a42a89d2a89e3a8000000000000000abf79a4e799d9799e3790000042a9c2af9c2b79ca3f9ca4e9c (i-2296)) else
    (entry 20 0x2ada12aea12aea12afa12afa12b0a12b0a12b1a12b1a1232a1232a1233a1234a1235a1235a1236a1237a19bba19bba19bda19bea19bfa1a40a1a41a19c3a19c5a19cba19cea19d2a19d9a19e4a1000000000000000000004a5a6425a6426a6426a6426a6427a6427a63a7a63a7a63a7a63a8a63a8a63a8a63a8a63a8a6329a6329a6329a6329a632aa62aaa62aaa62aaa62aaa62aaa62aba62aba62aba62aba62aca62aca62aca62aca62ada62ada62ada62aea62aea62afa62afa62b0a62b0a62b1a62b1a62b2a6232a6233a6234a6235a6235a6236a6237a6ab9a6a3aa69bca69bea69bfa6a40a69c2a69c3a69c5a69c8a69cea69d3a69d9a69e4a6000000000000000000004a5ab426ab426ab426ab426ab427ab427ab3a7ab3a7ab3a7ab3a8ab3a8ab3a8ab3a8ab3a8ab329ab329ab329ab329ab32aab2aaab2aaab2aaab2aaab2aaab2abab2abab2abab2abab2acab2acab2acab2acab2adab2adab2adab2aeab2aeab2afab2afab2b0ab2b0ab2b1ab2b1ab232ab232ab233ab234ab235ab235ab236ab237ab9bbab9bbab9bcab9beab9bfaba40ab9c2ab9c3ab9c5ab9c8ab9ceab9d3ab9d9ab9e4ab00000000000000000000000000000000000000000000000000000008bf468c2468c4468c7468d1468e246000002af99235992b599338998bf998c2998c499949998d7998e2990000022fa7235a72b5a7337a78bfa78c2a78c4a7949a78d7a78e2a70000032d5133146238461be469434694d468d7468e2460000032d99232991b6991b9991be999439994d9995899962990000032da7230a7232a7238a71bea7943a794da7958a7962a7000000000000000000002b84623f469c54694d46958468e2460000032b99230992359923a992bf999c5999cd999589996399000003a8a73a9a732ba73ada722fa7232a72b9a72bfa79c5a79cda7958a7963a70000000000000003aa4632e4633246337462bd46a45469cd46958469634600000000004279942b992af992b4992b8992bd999bf99a45999ce999d8999e39900000000003a7a732ba72ada72b1a72b7a72bda7a3fa7a45a79cda79d8a79e3a7000000000042498425984269842698426984269842798427983a7983a7983a7983a79832898328983289832898328983299832998329983299832a9832a9832a9832b9832b9832b9832b9832b9832c9832c9832c9832c9832d9832d9832d9832d9832e9832e9832e9832f9832f9832f9833098330983309833198331983329833298333983339833498335982b5982b698337982b8982b9982ba982bb98a3d98a3e98a3f98a4098a4298a4498a4598a4e98a59989e498000000000000000423a7424a7425a7426a7426a7426a7426a7427a7427a7427a7427a7428a7428a7428a7428a73a8a73a9a73a9a7328a7329a7329a7329a732aa732aa732aa732aa732ba732ba732ba732ba732ba732ca732ca732ca732ca732da732da732da732da732ea732ea732ea732fa732fa732fa7330a7330a7330a7331a7331a7332a7332a7333a7334a7334a72b5a7336a7337a72b8a72b8a72baa72baa7a3da7a3ea7a3fa7a40a7a42a7a43a7a45a7a4ea7a59a79e4a7000000000000000423ad424ad425ad426ad426ad426ad426ad427ad427ad427ad3a7ad3a7ad3a8ad3a8ad3a8ad3a8ad3a8ad3a9ad328ad329ad329ad329ad32aad32aad32aad32aad32bad32bad32bad32bad32bad32cad32cad32cad32dad32dad32dad32dad32dad32ead32ead32ead32fad32fad32fad330ad330ad330ad331ad331ad332ad332ad333ad334ad334ad2b5ad336ad337ad2b8ad2b8ad2baad2baada3dada3eada3fada40ada42ada43ada45ada4eada59ad9e4ad00000000004a198000004a4984a6984a6984a7984a7984279842798427984289842898428983a8983a8983a8983a99832998329983299832a9832a9832b9832b9832b9832b9832b9832c9832c9832c9832c9832d9832d9832d9832e9832e9832e9832f9832f98 (i-2870))) else
    (if i < 4018 then (entry 20 0x8c6a68c8a68cca68d7a68e2a6000002aeab2b2ab1b8ab13dab140ab8c3ab8c6ab8c8ab8ccab8d7ab8e2ab000003298f2ab8f2ae8f2308f2b28f2b48f13a8f13d8f1bf8f9418f9448f9498f8d18f8d88f8e28f00000329a62aca62afa61b1a6332a61b6a61b9a61bca61bfa61c1a6942a6949a6951a68d7a68e2a6000003a88f32a8f2ac8f1af8f1b18f1b38f1b68f1b98f1bc8f9418f9458f94a8f94d8f9528f9588f9638f000003a9a632ba632ca622ea61b1a61b3a61b5a61b8a623ba623ea69c2a69c6a694da6951a6958a6962a6000003a6ab3a7ab3a9ab32bab32cab22eab1b1ab1b3ab238ab23bab23eab9c0ab9c4ab9c6ab94dab951ab958ab962ab00000000000000000000000000000042753427483a72a3a8293a8283a8273a8273a9273a9273a9273aa273aa273aa273aa273ab272aa272aa272aa272aa272ab272ab272ab272ab272ac272ac272ad272ad272ad272ad272ae272ae272ae272ae2722f27230272b0272b0272b1272b1272b1272b2272b2272b3272b32723427235272b5272b6272b6272b7272b8272392723a2723b2723c279bf279c0279c2279c3279c5279ca279d127958279632700000000000000000000426974269742697427973a7973a7973a7973a8973a8973a8973a8973a9973a9973a9973aa973aa973aa972aa972aa972aa972aa972aa972aa972ab972ab972ab972ab9722c9722c9722c9722c9722d9722d9722d9722e9722e9722f9722f9722f9723097230972319723197231972329723297233972349723597235972369723797237972399723a9723b97a3c979bf979c0979c1979c3979c5979ca979cd979d2979589796397000000000000000000003a5a63a6a63a6a63a6a63a7a63a7a6427a6427a6427a6428a6428a6428a6428a63a9a63a9a63a9a63aaa63aaa63aaa632aa632aa632aa632aa632ba632ba632ba632ba632ba632ba622ba622ca622ca622ca622da622da622da622da622ea622ea622fa622fa622fa6230a6230a6231a6231a6232a6232a6233a6234a6234a6235a6236a6236a6237a6238a6239a623ba623ca69bfa69c0a69c1a69c2a69c5a69c7a69cda69d2a69d8a6963a6000000000000000000003a5ab3a6ab3a6ab3a6ab3a7ab3a7ab3a7ab3a7ab3a8ab3a8ab3a8ab3a8ab3a9ab3a9ab3a9ab3a9ab3aaab3aaab3aaab32aab32aab32aab32aab32bab32bab32bab32bab32bab32bab1acab1acab22cab22dab22dab22dab22dab22eab22eab22eab22fab22fab22fab230ab230ab231ab231ab232ab232ab233ab234ab234ab235ab236ab236ab237ab238ab239ab23bab23cab9bfab9c0ab9c1ab9c2ab9c5ab9c7ab9cdab9d2ab9d8ab963ab0000000000000004262742627426274262742727427273a7273a7273a7273a82732827328273282732827328272a9272a9272a92732a2732a2732a2732b2732b1832b1632c1532c1532c1432c1432d1332d1132d1132e1032e1032e1032f0f32f0f32f0e3300d3300d3300d3310d3310b3320a3320a3330933309334092b5082b507336072b7062b806a3c05a3d05a3e05a3f05a4005a4005a4204a4304a4504a4903a51029d7019e2010000000000000000000042497424974259742597425974269742697426974279742797427973a7973a7973a7973a79732897328973289732897328972a9972a9972a9972a9972aa972aa972aa972aa972aa972ab972ab972ab972ab972ac972ac972ac972ad972ad972ad972ae952ae8d2af522b04e2b04d2b1492b1472b2452b2442b3432b3412b43e2b53a2b6382b6362b7352b834a3c31a3d31a3e31a3f31a402ea412ea422ea442da452ba4a299cd259d1249d7239e22100000000000000000000424a1424a1425a1425a1425a1426a1426a1426a1426a1427a1427a13a7a13a7a13a7a13a8a13a8a13a8a13a8a1328a1328a1329a1329a1329a12aaa12aaa12aaa12aaa12aaa12aaa12aba12aba12aba12aba12aca12aca12aca12ada12ada12ada1 (i-3444)) else
    (entry 20 0x1be0c8c20c8c60c8c90c8d00c8580c8630c0000032b902ad902ae902b190232901369013a901bc908c0908c4908c9908cd908d2908d8908e3900000032ca532ea52b0a51b5a51b8a513da5140a58c3a58c9a58cda58d1a58d8a58e2a5000002ada932ea92b0a91b5a91b8a913da9140a98c3a98c9a98cda98d1a98d8a98e2a9000000000000000000001ba0c1bd0c9410c9440c9490c8d10c8d70c8e10c0000032b9022c9032e9022f90232901b79013a908bf9094190943908c5908c7908ca908cd908d2908d8908e3900000032aa532ca522da52afa5230a51b4a51b6a51baa593da5941a5944a58c9a58cda58d1a58d7a58e2a500000000000000000000000002330c9b80c9b90c93d0c9bf0c9c30c9c70c9490c94d0c9510c9570c8e20c0000042790227901299012b900ae9022e90230908b8901379093d9093f909419094390945909479094a9094d90952908d8908e39000000426a5428a542aa522ba51aca51aea51b1a51b4a51b6a593ca593fa5941a5943a5945a5947a594aa594da5952a5958a58e3a500000426a9428a93aaa922ba91aca91aea91b1a91b4a91b6a993ca993fa9941a9943a9945a9947a994aa994da9952a9958a98e3a90000000000000000000000000000000000000000000000000032528326282a62a2a6262a6282a6262a6262a7262a7262a7252a723227242282422825228202291e2291d2291c22a1b22a1b22a1a22a1922b1922b1622b1422c1322c122ac122ac122ad112ad1022e0f22e0f2ae0e2af0d2af0d2af0d2300b2b00b2b10a2b10a23209233072330723407235079ba059ba059bb059bc059bd049be04a3e04a3f04a4004a4204a4304a45039ca029cd029d1029d7019610100000324902a4902a4902a4902a5902a5902a5902a5902a5902a6902a6902a6902a6902a7902a7902279022790228901a8901a8901a8901a8901a8901a8901a8901a9901a9901a9901a9901aa901aa901aa901aa901ab901ab901ab901ac901ac901ac901ad901ad901ad901ae901ae901af76230502304a1b1421b2411b23e1b33c93833939339393293a3293b319bb319bc319bd2f9be2e9bf2e9c02e9c12e9c22d9c42c9c6299c8299ca269cd259d224957229622000000324a02a4a02a4a02a4a02a5a02a5a02a5a02a5a02a5a02a6a02a6a02a6a02a6a02a7a02a7a02a7a02a7a0228a0228a0228a0228a0228a0228a0228a0228a01a9a01a9a01a9a01a9a01a9a01aaa01aaa01aaa01aaa01aba01aba01aba01aca01aca01aca01ada01ada01aea01aea01aea01afa01afa01b0a01b1a01b1a01b2a08b7a08b7a08b8a0938a0939a093aa093ba093ca093da093ea093fa09c0a0942a0943a0945a0948a094ba094ea0952a0959a0964a00000000000000000000000000000004a5a54a5a54a5a54a5a54a5a54a6a54a6a54a6a54a6a52a6a52a6a52a6a52a7a52a7a52a7a52a7a52a7a52a8a5228a5228a5228a5228a5228a5229a5229a51a9a51a9a51a9a51aaa51aaa51aaa51aaa51aba51aba51aba51aca51aca51aca51ada51ada51ada51aea51aea51afa51afa51b0a51b1a51b1a51b2a51b2a51b3a51b4a51b5a5939a593aa593aa593ba593ca593ea59bfa59c0a59c1a59c3a5945a5948a594ba594ea5952a5959a58e4a50000000000000000000000000000004a5a94a5a94a5a94a5a94a5a94a6a94a6a94a6a94a6a92a6a92a6a92a6a92a6a92a7a92a7a9227a9227a9228a9228a9228a9228a9228a91a9a91a9a91a9a91a9a91a9a91aaa91aaa91aaa91aaa91aba91aba91aba91aca91aca91aca91ada91ada91ada91aea91aea91afa91afa91b0a91b0a91b1a91b2a91b2a91b3a91b4a9938a9939a993aa993aa993ba993ca993ea99bfa99c0a99c1a9943a9945a9948a994ba994ea9952a9959a98e4a9000002ad8f2af8f2b18f2b28f2b48f1398f13d8f13f8f8c28f8c58f8c78f8c98f8d18f8d88f8e38f000002aea62b2a61b8a62b9a6140a68c3a6 (i-4018)))))

def cap4_9 (i : ℕ) : ℕ := pickCue4 i / 524288
def tilt4 (i : ℕ) : Bool := decide (cap4_9 i = 1)

def note4 (i : ℕ) : Sea.Cue :=
  Sea.lnS (pickCue4 i) fun code =>
  Sea.lnS ((code/32768)%16) fun j =>
  Sea.Cue.buildStrict (desk4.book.row i) (boxA4 (code%256)) (boxB4 ((code/256)%128)) (alphaAt4 j) (pivotAt4 j) 56312073 13
def inspect4 (j : ℕ) : Bool :=
  @Sea.verify rowMode4 false (desk4.book.row j) (note4 j) (decide (cap4_9 j = 1)) 5505
private theorem extend4 (p n : ℕ)
    (u : allN p inspect4 = true) (v : allN n (fun j => inspect4 (p+j)) = true) :
    allN (p+n) inspect4 = true := by
  refine allN_eq.mpr ?_
  intro j hj
  by_cases h : j < p
  · exact allN_eq.mp u j h
  have hx := allN_eq.mp v (j-p) (by omega)
  rwa [show p+(j-p) = j by omega] at hx
private theorem batch4_0 : allN 224 (fun i => inspect4 (0+i)) = true := by decide +kernel
private theorem upto4_224 : allN 224 inspect4 = true :=
  extend4 0 224 (by rfl) batch4_0
private theorem batch4_224 : allN 224 (fun i => inspect4 (224+i)) = true := by decide +kernel
private theorem upto4_448 : allN 448 inspect4 = true :=
  extend4 224 224 upto4_224 batch4_224
private theorem batch4_448 : allN 224 (fun i => inspect4 (448+i)) = true := by decide +kernel
private theorem upto4_672 : allN 672 inspect4 = true :=
  extend4 448 224 upto4_448 batch4_448
private theorem batch4_672 : allN 224 (fun i => inspect4 (672+i)) = true := by decide +kernel
private theorem upto4_896 : allN 896 inspect4 = true :=
  extend4 672 224 upto4_672 batch4_672
private theorem batch4_896 : allN 224 (fun i => inspect4 (896+i)) = true := by decide +kernel
private theorem upto4_1120 : allN 1120 inspect4 = true :=
  extend4 896 224 upto4_896 batch4_896
private theorem batch4_1120 : allN 224 (fun i => inspect4 (1120+i)) = true := by decide +kernel
private theorem upto4_1344 : allN 1344 inspect4 = true :=
  extend4 1120 224 upto4_1120 batch4_1120
private theorem batch4_1344 : allN 224 (fun i => inspect4 (1344+i)) = true := by decide +kernel
private theorem upto4_1568 : allN 1568 inspect4 = true :=
  extend4 1344 224 upto4_1344 batch4_1344
private theorem batch4_1568 : allN 224 (fun i => inspect4 (1568+i)) = true := by decide +kernel
private theorem upto4_1792 : allN 1792 inspect4 = true :=
  extend4 1568 224 upto4_1568 batch4_1568
private theorem batch4_1792 : allN 224 (fun i => inspect4 (1792+i)) = true := by decide +kernel
private theorem upto4_2016 : allN 2016 inspect4 = true :=
  extend4 1792 224 upto4_1792 batch4_1792
private theorem batch4_2016 : allN 224 (fun i => inspect4 (2016+i)) = true := by decide +kernel
private theorem upto4_2240 : allN 2240 inspect4 = true :=
  extend4 2016 224 upto4_2016 batch4_2016
private theorem batch4_2240 : allN 224 (fun i => inspect4 (2240+i)) = true := by decide +kernel
private theorem upto4_2464 : allN 2464 inspect4 = true :=
  extend4 2240 224 upto4_2240 batch4_2240
private theorem batch4_2464 : allN 224 (fun i => inspect4 (2464+i)) = true := by decide +kernel
private theorem upto4_2688 : allN 2688 inspect4 = true :=
  extend4 2464 224 upto4_2464 batch4_2464
private theorem batch4_2688 : allN 224 (fun i => inspect4 (2688+i)) = true := by decide +kernel
private theorem upto4_2912 : allN 2912 inspect4 = true :=
  extend4 2688 224 upto4_2688 batch4_2688
private theorem batch4_2912 : allN 224 (fun i => inspect4 (2912+i)) = true := by decide +kernel
private theorem upto4_3136 : allN 3136 inspect4 = true :=
  extend4 2912 224 upto4_2912 batch4_2912
private theorem batch4_3136 : allN 224 (fun i => inspect4 (3136+i)) = true := by decide +kernel
private theorem upto4_3360 : allN 3360 inspect4 = true :=
  extend4 3136 224 upto4_3136 batch4_3136
private theorem batch4_3360 : allN 224 (fun i => inspect4 (3360+i)) = true := by decide +kernel
private theorem upto4_3584 : allN 3584 inspect4 = true :=
  extend4 3360 224 upto4_3360 batch4_3360
private theorem batch4_3584 : allN 224 (fun i => inspect4 (3584+i)) = true := by decide +kernel
private theorem upto4_3808 : allN 3808 inspect4 = true :=
  extend4 3584 224 upto4_3584 batch4_3584
private theorem batch4_3808 : allN 224 (fun i => inspect4 (3808+i)) = true := by decide +kernel
private theorem upto4_4032 : allN 4032 inspect4 = true :=
  extend4 3808 224 upto4_3808 batch4_3808
private theorem batch4_4032 : allN 224 (fun i => inspect4 (4032+i)) = true := by decide +kernel
private theorem upto4_4256 : allN 4256 inspect4 = true :=
  extend4 4032 224 upto4_4032 batch4_4032
private theorem batch4_4256 : allN 224 (fun i => inspect4 (4256+i)) = true := by decide +kernel
private theorem upto4_4480 : allN 4480 inspect4 = true :=
  extend4 4256 224 upto4_4256 batch4_4256
private theorem batch4_4480 : allN 113 (fun i => inspect4 (4480+i)) = true := by decide +kernel
private theorem upto4_4593 : allN 4593 inspect4 = true :=
  extend4 4480 113 upto4_4480 batch4_4480
theorem paid4 : allN desk4.book.size inspect4 = true := upto4_4593
end Iris71.Certificate.Corridor.Auction.Port
end
