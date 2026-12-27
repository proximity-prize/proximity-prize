-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky102
import ProximityPrize.SubmissionLower.CropPole
import ProximityPrize.SubmissionLower.TwiceNorth046
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def SupplyPrice7101 : Prop :=
  ∀ {g : Decoders} {w : K} {t : Finset K} {h A B : ℕ},
  Packet g w t h → 980 ≤ h → h ≤ 5433 → 0 < A → A < p7000 → 0 < B → B < p7000 →
  ((57711357/100000000:ℚ) - 162749920/(1000000*h) -
    (12814346/100000000)*(88021/A+88021/B)) * (h*88021) * (A*B*15356474362984) ≤
   ∑ i ∈ Finset.range (horizon h), (Module.finrank Ω (layers g w t h A B i) : ℚ)
end Iris71.Geo.Radial
end
/- AtlasRayScale71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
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
end Iris71.Geo.Radial
end
end

/- AtlasRayLimit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
variable {f : MvPolynomial (Fin 2) Ω} {E b : ℕ} {v : ℚ}
theorem Fits.measure (p : Fits r q h) (v₀ : ValuePrice) (v₁ : NarrowValue)
    (pk : Packet g s t h) (hl : 980 ≤ h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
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
  rcases p.Lbound with hOld | ⟨hNew,hα,hdisc⟩
  case inr =>
    by_cases hbnd : (m:ℚ) ≤ (r.L+r.α)*d
    · exact hbnd.trans (le_add_of_nonneg_right (mul_nonneg p.β.le hv))
    have hq : weight134 h ≤ r.L :=
      (div_le_iff₀ (by unfold p7000; norm_num : (0:ℚ) < 134/1000*p7000)).mpr hNew
    have hd₀ : (0:ℚ) ≤ d := Nat.cast_nonneg _
    have hlim : weight134 h*d ≤ 1/2 * (m:ℚ) := by
      linarith only [mul_le_mul_of_nonneg_right hq hd₀,mul_le_mul_of_nonneg_right hα hd₀,hbnd]
    have hmd : weight134 h*d/m ≤ r.L*d/m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq hd₀) hm.le
    have hz := v₁ pk hl hh hs hp hlim hf he hd hc
    have hm₁ := mul_le_mul_of_nonneg_right ht.le (sq_nonneg (m:ℚ))
    have hknee : cost knee134 ≤ 10000001/1000000 := by norm_num [cost,knee134]
    have hc' : cost (max knee134 (weight134 h*d/m)) ≤
        max (10000001/1000000) (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) := by
      rcases le_total (weight134 h*d/m) knee134 with h₀|h₀
      · rw [max_eq_left h₀]
        exact hknee.trans (le_max_left ..)
      rw [max_eq_right h₀]
      apply (cost_mono hmd hu).trans
      exact max_le_max (by norm_num : (89/10:ℚ) ≤ 10000001/1000000) le_rfl
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hd₀) (Nat.cast_nonneg (α:=ℚ) E)
    have h₂ := (hm₁.trans hz).trans (add_le_add h₁ le_rfl)
    have hnn := (cost_pos ((max_lt (by norm_num [knee134]) (hmd.trans_lt hu)) :
      max knee134 (weight134 h*d/m) < 1)).le.trans hc'
    have h₃ := adjust hd₀ hb' hm hk h₂ hnn
    rcases le_total (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) (10000001/1000000:ℚ) with hflat|hcurve
    · rw [max_eq_left hflat] at h₃
      exact p.flat_balanced hdisc hd₀ hm h₃
    rw [max_eq_right hcurve] at h₃
    have h₄ := unscale hm hx (by ring) h₃
    have h₅ := p.ceiling hd₀ hx h₄
    linarith only [h₅]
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
end Iris71.Geo.Radial
end
end

/- AtlasRayLayer71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem Fits.layers_le (u : Fits r q h) :
    layers g s t h (q.a*q.A) (q.b*q.B) n ≤ bin q 0 0 := by
  intro Q hQ
  have hu := sections_le _ _ _ _ _ hQ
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
end Iris71.Geo.Radial
end
end

/- AtlasRayCaps71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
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
end Iris71.Geo.Radial
end
end

/- AtlasRayWidth71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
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
end Iris71.Geo.Radial
end
end

/- AtlasRayMean71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem cover_steps (h n i j : ℕ) :
    ∃ m : ℕ, n+1 ≤ 3*h*(i+j)+(47294+h)*m ∧
      (0 < m → 3*h*(i+j)+(47294+h)*(m-1) < n+1) := by
  have ex : ∃ m : ℕ, n+1 ≤ 3*h*(i+j)+(47294+h)*m := by
    exact ⟨n+1,le_trans (Nat.le_mul_of_pos_left _ (show 0 < 47294+h by omega))
      (Nat.le_add_left ..)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  intro h₀
  exact lt_of_not_ge (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega))
theorem LayerCaps.vpos (a : LayerCaps q i j d w A B τ) (p : Fits r q h) :
    0 ≤ boundV q i j τ := by
  have hp : 0 < (q.b:ℚ) := by exact_mod_cast p.b
  exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.height p)) hp
theorem LayerCaps.finish (a : LayerCaps q i j d w A B τ) (p : Fits r q h)
    (hc : n+1 ≤ 3*h*(i+j)+(47294+h)*m)
    (hm : 0 < m → (m:ℚ) ≤ (r.L+r.α)*sizesAt q d w A B j τ 0 + r.β*boundV q i j τ) :
    (n+1:ℚ) ≤ (3*h:ℚ)*envelope r q i j τ := by
  have h₀ : (n+1:ℚ) ≤ (3*h:ℚ)*(i+j)+(47294+h:ℚ)*m := by exact_mod_cast hc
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
end Iris71.Geo.Radial
end
end

/- AtlasRayOrder71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n τ : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {s : K} {t Γ : Finset K} {h m : ℕ}
variable {H : Raw} {r : Tangent}
theorem order_price (v : ValuePrice) (v₁ : NarrowValue) : OrderPrice := by
  intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn
  let j := (vertical F Q).rootMultiplicity G
  obtain ⟨d',w,A',B',c,hD⟩ := l.sizes hn (show (vertical F Q).rootMultiplicity G = j from rfl)
    (success_le p u.layers_le i hq)
  obtain ⟨m,hm,hstep⟩ := cover_steps h n i j
  apply c.finish u hm
  intro hpos
  have hw : w/2 < p7000 := by have := c.index;unfold p7000;omega
  obtain ⟨f,hf,hb,hV⟩ := l.vertical_sweep hD hn hw (show (vertical F Q).rootMultiplicity G = j from rfl)
    (show 3*h ≤ 47294+h by omega) (hstep hpos)
  have h₀ : ∀ k, degreeOf k f ≤ sizesAt (tray F A B) d' w A' B' j (vertical F Q).natDegree k := hb
  obtain ⟨hc,he,hd⟩ := collapse_bounds hf ((h₀ 1).trans_lt (c.first_bound u))
  refine u.measure v v₁ pk hl hh hs hpos hc
    (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
    (hd.trans (h₀ 0)) ?_ u.b ht (c.combined u)
  intro z he'
  apply collapse_order (seeds_eq g s z)
  apply hV _ (hz z he')
  change F^i*Q ∈ layers g s t h (planeA F*A) (planeB F*B) n at hq
  exact hq.2 _ ⟨z,hs he',rfl⟩
end Iris71.Geo.Radial
end
end

/- AtlasWide71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Free
open _root_.Atlas71.Physical
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable {h i j : ℕ} {U : Submodule L Source2}
variable {A₀ B₀ : ℕ}
def layer (A₀ B₀ : ℕ) (U : Submodule L Source2) (h i : ℕ) : Submodule L Source2 :=
  TriWeightedAmbient 88021 28892 28892 (28892/2) A₀ B₀ (131071+h) (horizon h - i) ⊓ U
instance finite_layer (A₀ B₀ : ℕ) (U : Submodule L Source2) (h i : ℕ) : Module.Finite L (layer A₀ B₀ U h i) := by
  unfold layer
  have hf : Module.Finite L (TriWeightedAmbient 88021 28892 28892 (28892/2) A₀
    B₀ (131071+h) (horizon h - i)) := (triWeightedAmbient_finite_and_finrank 88021 28892 28892 (28892/2) A₀
    B₀ (131071+h) (horizon h - i)).1
  exact Submodule.finiteDimensional_of_le (K:=L) (V:=Source2)
    (S₂:=TriWeightedAmbient 88021 28892 28892 (28892/2) A₀ B₀ (131071+h) (horizon h-i)) inf_le_left
theorem layer_le (hij : i ≤ j) : layer A₀ B₀ U h j ≤ layer A₀ B₀ U h i := by
  exact inf_le_inf_right _ (down_amb (Nat.sub_le_sub_left hij _))
theorem vanish (U : Submodule L Source2) (h : ℕ) : layer A₀ B₀ U h (horizon h) = ⊥ := by
  apply le_bot_iff.mp
  intro P hp
  apply (Submodule.mem_bot _).mpr
  have ht := hp.1
  rw [Nat.sub_self] at ht
  exact empty_amb (by omega) ht
def drop (A₀ B₀ : ℕ) (U : Submodule L Source2) (h i : ℕ) :=
  finrank L (layer A₀ B₀ U h i) - finrank L (layer A₀ B₀ U h (i+1))
theorem drops (U : Submodule L Source2) (h n : ℕ) :
    (∑ i ∈ range n, drop A₀ B₀ U h i) + finrank L (layer A₀ B₀ U h n) = finrank L (layer A₀ B₀ U h 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
    exact Submodule.finrank_mono (layer_le (Nat.le_succ _))
theorem full_sum (U : Submodule L Source2) (h : ℕ) :
    ∑ i ∈ range (horizon h), drop A₀ B₀ U h i = finrank L (layer A₀ B₀ U h 0) := by
  have hx := drops (A₀:=A₀) (B₀:=B₀) U h (horizon h)
  rw [vanish, finrank_bot,add_zero] at hx
  exact hx
theorem choose_layer (hi : i < horizon h) :
    ∃ f : Fin (drop A₀ B₀ U h i) → Source2, (∀ a, f a ∈ layer A₀ B₀ U h i) ∧
      LinearIndependent BaseField (fun a (j l : ℕ) => slice (f a) j l) := by
  let W := horizon h - (i+1)
  let T := Amb 88021 28892 A₀ B₀ (131071+h)
  have le : layer A₀ B₀ U h i ≤ T (W+1) := by
    rw [show W+1 = horizon h-i by unfold W; omega]
    exact inf_le_left
  obtain ⟨n,f,hn,hf,ht⟩ := split_basis (E:=L) (M:=Source2) (layer A₀ B₀ U h i) (T W)
  have li := free_layer (fun a => le (hf a)) ht
  have eq : layer A₀ B₀ U h i ⊓ T W = layer A₀ B₀ U h (i+1) := by
    apply le_antisymm
    · exact fun _ h => ⟨h.2,h.1.2⟩
    · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
  rw [eq] at hn
  rw [show drop A₀ B₀ U h i = n by unfold drop; omega]
  exact ⟨f,hf,li⟩
open MvPolynomial (mem_restrictSupport_iff)
open Iris71.Geo (slots)
open Koala7000.FloorBeforeFrob (sourceToPoly5_caps)
variable {P : Source2}
theorem entry_box (hp : P ∈ layer A₀ B₀ U h i) :
    entry P ∈ boxSpace slots BaseField 88021 28892 ![A₀,B₀] := by
  have hh := sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hp.1)
  apply (mem_restrictSupport_iff _).mpr
  intro r hr
  obtain ⟨hd,_,hw,ha,hb⟩ := box5 (d:=88021) (w:=28892) (t:=28892)
    (u:=28892/2) (a:=A₀) (b:=B₀) hh hr
  refine ⟨hd,hw,?_⟩
  intro j; fin_cases j
  · exact ha
  · exact hb
end Atlas71.Physical.Free
end
end

/- AtlasWideSupply71 -/
section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Free
open _root_.Atlas71.Physical
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (two_order specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h : ℕ} {w : K} {U : Submodule L Source2}
variable {A₀ B₀ : ℕ}
-- Include the gain from omitting terms near the boundary of the ambient support.
def fund (A₀ B₀ h : ℕ) : ℤ :=
  balance h 64489 178363 (131071+h) 88021 28892 28892 (28892/2) 0 0 A₀ B₀ +
    ((A₀:ℤ)+1)*(B₀+1)*(6844299300705246703-3055804369439330*h)
theorem crop_value (h : ℕ) (hi : h ≤ 5433) :
    Atlas71.Crop.rebate 64489 88021 28892 4747 (131071+h-2*h) (64489*178363) 0 =
    36 * (6844299300705246703-3055804369439330*(h:ℤ)) + 12 := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold Atlas71.Crop.rebate Atlas71.Crop.locBase Atlas71.Crop.ambBase
  rw [hc]
  push_cast [Nat.cast_sub (show 2*h ≤ 131071+h by omega)]
  ring
structure Donor (A₀ B₀ : ℕ) (g : Decoders) (w : K) (t : Finset K) (h : ℕ) (U : Submodule L Source2) : Prop where
  lo : 980 ≤ h
  hi : h ≤ 5433
  rank : fund A₀ B₀ h ≤ (finrank L (layer A₀ B₀ U h 0) : ℤ)
  contact : ∀ i < horizon h, ∀ P ∈ layer A₀ B₀ U h i, ∀ z ∈ t,
    ∀ a b m : ℕ, (47294+h)*m + 3*h*(a+b) ≤ i →
      OrderAt (specialize (mixed a b P) (z-w)) (liftPoly (g z)) (m+1)
theorem obtain_donor (A₀ B₀ : ℕ) (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178363 ≤ (marks r (g z)).card)
    (ha₀ : A₀ < K1.p) (hb₀ : B₀ < K1.p)
    (lo : a+980 ≤ B.natDegree) (hi : B.natDegree ≤ a+5433) :
    ∃ U, Donor A₀ B₀ g w t (B.natDegree-a) U := by
  let h := B.natDegree-a
  have hlo : 980 ≤ h := by unfold h; omega
  have hhi : h ≤ 5433 := by unfold h; omega
  obtain ⟨Dpole,⟨Crt⟩,hnode,hres⟩ := Paired7101.charts c (c:=h) (Nat.sub_le _ _)
  let word : I → L := fun i => algebraMap K L (r i)
  refine ⟨allowed Crt word,hlo,hhi,?_,?_⟩
  · have hbound := Atlas71.Crop.Diag.physical_rank_up (by omega : 0 < h)
      (by change h < 2130706433; omega) Dpole Crt word 64489 178363 (131071+h)
      88021 28892 0 0 A₀ B₀ 4747
      (by decide) (by decide) (by decide) (by omega) (by omega)
    have hr := crop_value h hhi
    rw [hr] at hbound
    change fund A₀ B₀ h ≤ (finrank L (layer A₀ B₀ (allowed Crt word) h 0) : ℤ)
    unfold fund layer allowed horizon
    rw [Nat.sub_zero]
    linarith only [hbound,show 0 ≤ ((A₀:ℤ)+1)*(B₀+1) by positivity]
  intro i hi P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+h := by
    rw [liftPoly,Polynomial.natDegree_map]
    have hh := c.degree z hz
    unfold h
    omega
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have he := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,he]
  obtain ⟨ha,⟨hp,h₀⟩,h₁⟩ := hP
  apply two_order (τ:=47294+h) (a:=u) (b:=v) (v:=i) (r:=0) (l:=0) ha
    (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz) hit (hres z hz)
    hnode h₀ h₁ le_rfl le_rfl
  · omega
  · exact (Nat.sub_add_cancel hi.le).le
  · exact hm
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Iris71.Geo (physicalPoint slots Ω)
open scoped Classical
variable {i m b : ℕ} {P : Source2} {z : K} {d : Fin 5 →₀ ℕ}
theorem Donor.tag_support (s : Donor A₀ B₀ g w t h U) (hi : i < horizon h) (hp : P ∈ layer A₀ B₀ U h i)
    (hz : z ∈ t) (ht : tailSize d = m)
    (hm : (47294+h)*headSize d + 3*h*(m+a+b) ≤ i)
    (hd : d ∈ (around (physicalPoint g w z) (entry (mixed a b P))).support) : False := by
  have hx : i < 6*p7000 := hi.trans (small_height s.hi)
  have hh : 6 ≤ 3*h := by have := s.lo;omega
  induction m generalizing a b d with
  | zero =>
    have hm' : headSize d < p7000 := by
      have h₀ := Nat.mul_le_mul_right (headSize d) (by omega : 6 ≤ 47294+h)
      omega
    exact jet_support ht rfl hm' (s.contact i hi P hp z hz a b _ (by simpa using hm)) hd
  | succ m ih =>
    have hc : m+1 < p7000 := by
      have h₀ := Nat.mul_le_mul_left (3*h) (by omega : m+1 ≤ m+1+a+b)
      have h₁ := Nat.mul_le_mul_right (m+1) hh
      omega
    unfold tailSize at ht
    by_cases hz₃ : 0 < d 3
    · have hd' := remove_support hd hz₃ (by omega)
      rw [z_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize];omega
      · simp [headSize] at hm ⊢
        rw [show m+(a+1)=m+1+a by omega];exact hm
    · have hd' := remove_support hd (by omega : 0 < d 4) (by omega)
      rw [v_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize];omega
      · simp [headSize] at hm ⊢
        rw [show m+a+(b+1)=m+1+a+b by omega];exact hm
theorem Donor.level_order (s : Donor A₀ B₀ g w t h U) (hi : i < horizon h) (hp : P ∈ layer A₀ B₀ U h i)
    (hz : z ∈ t) :
    WOrd (loadWeights (47294+h) (3*h)) (physicalPoint g w z) (entry P) (i+1) := by
  intro d hd
  rw [weight_formula]
  by_contra! hc
  exact s.tag_support (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end Atlas71.Physical.Free
end
end

/- AtlasWideTotal71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Free
open _root_.Atlas71.Physical
open Atlas71.Multi Iris71.Geo
open Koala7054.Columns Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open Koala73.Slices Koala73.Slices.Orbit
open Module Finset
open scoped Classical
variable {A B h i : ℕ} {U : Submodule L Source2}
variable {g : Decoders} {w : K} {t : Finset K}
def estimate (h A B : ℕ) : ℤ :=
  A * (B:ℤ)*(780079934180017378*h-219987801041508516925) -
    ((A:ℤ)+B)*h*15246162770275635472367
theorem earned (h A B : ℕ) :
    estimate h (A+1) (B+1) ≤ fund A B h := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold estimate fund balance
  rw [units,count,degree,income,rank,hc]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left loss
    (show 0 ≤ ((A:ℤ)+1+(B+1))*h by positivity)]
theorem estimate_rat (hh : 0 < h) (ha : 0 < A) (hb : 0 < B) :
    ((57711357/100000000:ℚ) - 162749920/(1000000*h) -
      (12814346/100000000)*(88021/A+88021/B)) * (h*88021) * (A*B*15356474362984) ≤
       (estimate h A B:ℚ) := by
  unfold estimate
  push_cast
  field_simp
  <;> ring_nf
  <;> linarith only [show 0 ≤ (A:ℚ) * B * h by positivity,show 0 ≤ (A:ℚ) * B by positivity,
      show 0 ≤ (A:ℚ) * h by positivity,show 0 ≤ (B:ℚ) * h by positivity]
theorem Donor.grade (s : Donor (A-1) (B-1) g w t h U) (hi : i < horizon h) :
    drop (A-1) (B-1) U h i ≤ finrank Ω (Radial.layers g w t h A B i) := by
  obtain ⟨p,hp,li⟩ := choose_layer (A₀:=A-1) (B₀:=B-1) (U:=U) hi
  refine sections_rank slots ![A-1,B-1] (marks5 g w t) MonomialOrder.lex _ (entry ∘ p)
    (entry_independent li) (fun j => entry_box (hp j)) ?_
  rintro j _ ⟨z,hz,rfl⟩
  exact ⟨physicalPoint g w z,rfl,s.level_order hi (hp j) hz⟩
theorem supply_price : Radial.SupplyPrice7101 := by
  intro g w t h A B pk lo hi ha ha' hb hb'
  obtain ⟨r,B₁,V,F,a,c,hc,he,_⟩ := pk
  obtain ⟨U,s⟩ := obtain_donor (A-1) (B-1) c hc (by exact (Nat.sub_le _ _).trans_lt ha')
    (by exact (Nat.sub_le _ _).trans_lt hb') (by omega) (by omega)
  rw [show B₁.natDegree-a=h by omega] at s
  have hx := earned h (A-1) (B-1)
  rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at hx
  have he' := hx.trans s.rank
  rw [← full_sum] at he'
  refine (estimate_rat (by omega : 0 < h) ha hb).trans ?_
  have he'' := Int.cast_le (R:=ℚ) |>.mpr he'
  rw [Int.cast_natCast,Nat.cast_sum] at he''
  exact he''.trans (sum_le_sum (fun i hi => Nat.cast_le.mpr (s.grade (mem_range.mp hi))))
end Atlas71.Physical.Free
end
end

/- AtlasRadClip71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
def meter (c b x : ℚ) := min b x * (min b x - c*b)
theorem Band.meter_upper (h₀ : Band u c) (hb : 0 ≤ b) (r : ℚ) :
    meter c b r ≤ r*(r-c*b) := by
  unfold meter
  rcases le_total r b with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  have hc : 0 ≤ b-c*b := by nlinarith only [mul_le_mul_of_nonneg_right h₀.peak.le hb]
  exact mul_le_mul h (by linarith) hc (hb.trans h)
theorem Band.combine (h₀ : Band u c) (hb : 0 ≤ b) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    meter c b (v+r) ≤ meter c b v + meter c b r + 2*v*r := by
  have hx : min b (v+r) = min b (min b v + min b r) := by
    rcases le_total v b with a|a
    · rw [min_eq_right a]
      rcases le_total r b with h|h
      · rw [min_eq_right h]
      rw [min_eq_left h,min_eq_left (by linarith : b ≤ v+r),min_eq_left (by linarith : b ≤ v+b)]
    rw [min_eq_left a,min_eq_left (by linarith : b ≤ v+r),
      min_eq_left (le_add_of_nonneg_right (le_min hb hr))]
  have hm : meter c b (v+r) = meter c b (min b v+min b r) := by unfold meter;rw [hx]
  rw [hm]
  refine (h₀.meter_upper hb _).trans ?_
  unfold meter
  linarith only [mul_le_mul (min_le_right b v) (min_le_right b r) (le_min hb hr) hv]
theorem Band.light (h₀ : Band u c) (hb : 0 ≤ b) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hl : a ≤ c*b) :
    meter c b (a*v) ≤ a^2*(v*(v-1)) := by
  refine (h₀.meter_upper hb _).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg ha hv)]
theorem Band.heavy (h₀ : Band u c) (hb : 0 < b) (hk : a ≤ b) (hl : c*b < a) (n : ℕ) :
    meter c b (a*(n:ℚ)) ≤ (if 0 < n then a*(a-c*b) else 0) +
      b*(b-a)*((n:ℚ)*(n-1)) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [meter,min_eq_right hb.le]
  rw [ite_eq_left hn]
  rcases (show 1 ≤ n from hn).eq_or_lt with h|h
  · rw [←h,Nat.cast_one,mul_one,meter,min_eq_right hk]
    simp
  have ha := (mul_pos h₀.pos hb).trans hl
  have ht : 2 ≤ (n:ℚ) := by exact_mod_cast h
  have hx : b ≤ a*n := by
    linarith only [mul_le_mul_of_nonneg_right h₀.base hb.le,hl,
      mul_le_mul_of_nonneg_left ht ha.le,hb]
  rw [meter,min_eq_left hx]
  have hh : 2 ≤ (n:ℚ)*(n-1) := by nlinarith
  have hv : 0 ≤ c*b := (mul_pos h₀.pos hb).le
  have he := mul_le_mul_of_nonneg_left hh (mul_nonneg hb.le (sub_nonneg.mpr hk))
  linarith only [he,mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ b-a+c*b by linarith)]
theorem reduce_power (hb : 0 < b) (ha : 0 ≤ a) (c : ℚ) (n : ℕ) :
    meter c b (a*n) = meter c b (min b a * n) := by
  rcases le_total a b with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  have hh : 1 ≤ (n:ℚ) := by exact_mod_cast hn
  have hn₁ := le_mul_of_one_le_right ha hh
  have hn₂ := le_mul_of_one_le_right hb.le hh
  unfold meter
  rw [min_eq_left (h.trans hn₁),min_eq_left hn₂]
end Iris71.Geo.Radial
end
end

/- AtlasRadOrd71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
open MvPolynomial (mem_support_iff degreeOf_le_iff)
def ord (x : Fin 2 → Ω) (f : W₂) := lowest (fun _ => 1) (around x f)
theorem thick_ord (hf : f ≠ 0) : f ∈ thick x i ↔ i ≤ ord x f := by
  rw [in_thick,ord,← WOrd.iff_lowest hf]
  unfold WOrd
  simp only [← Finsupp.degree_eq_weight_one]
  constructor
  · exact fun h a ha => le_of_not_gt fun hh => mem_support_iff.mp ha (h a hh)
  exact fun h a ha => Classical.byContradiction fun hh => ha.not_ge (h a (mem_support_iff.mpr hh))
theorem ord_pos (hf : f ≠ 0) : 0 < ord x f ↔ aeval x f = 0 := by
  rw [← thick_one,thick_ord hf]
  rfl
theorem ord_prod (hf : f ≠ 0) (hq : q ≠ 0) (x : Fin 2 → Ω) :
    ord x (f*q) = ord x f + ord x q := by
  unfold ord
  rw [map_mul]
  exact lowest_mul _ ((map_ne_zero_iff _ (around_injective x)).mpr hf)
    ((map_ne_zero_iff _ (around_injective x)).mpr hq)
theorem ord_pow (hf : f ≠ 0) (x : Fin 2 → Ω) (k : ℕ) :
    ord x (f^k) = k * ord x f := by
  induction k with
  | zero =>
    rw [pow_zero,zero_mul]
    exact Nat.eq_zero_of_not_pos fun h => one_ne_zero
      ((map_one _).symm.trans ((ord_pos one_ne_zero).mp h))
  | succ k ih => rw [pow_succ,ord_prod (pow_ne_zero _ hf) hf,ih,Nat.succ_mul]
def entry (f : W₂) : G (Fin 2) := fun i => degreeOf i f
theorem rectangle (f : W₂) : f ∈ cube Ω (entry f) :=
  (MvPolynomial.mem_restrictSupport_iff Ω).mpr fun _ hv i => degreeOf_le_iff.mp le_rfl _ hv
def length (f : W₂) : ℚ := degreeOf 0 f
def depth (f : W₂) : ℚ := degreeOf 1 f
def area (f : W₂) : ℚ := length f * depth f
theorem cross (hi : Set.InjOn X₀ (Δ:Set K)) (hf : f ≠ 0) (hh : q ≠ 0) (hq : IsRelPrime f q) :
    ∑ z ∈ Δ, (ord (X₀ z) f:ℚ)*ord (X₀ z) q ≤ length f*depth q+depth f*length q := by
  have hx := box_intersection (r:=fun z => ord (X₀ z) f) (s:=fun z => ord (X₀ z) q) hi hf hq (rectangle f) (rectangle q)
    (fun _ _ => (thick_ord hf).mpr le_rfl)
    (fun _ _ => (thick_ord hh).mpr le_rfl)
  simpa only [entry,length,depth] using hx
theorem has_deriv (hf : Prime f) : ∃ i, pderiv i f ≠ 0 := by
  by_contra! hv
  obtain ⟨q,hq⟩ := extract_power (p:=p7000) hv
  exact not_irreducible_pow (by decide : p7000 ≠ 1) (hq.symm ▸ hf.irreducible : Irreducible (q^p7000))
theorem diagonal (hi : Set.InjOn X₀ (Δ:Set K)) (hf : Prime f) :
    ∑ z ∈ Δ, (ord (X₀ z) f:ℚ)*((ord (X₀ z) f:ℚ)-1) ≤ 2*area f := by
  obtain ⟨i,hi'⟩ := has_deriv hf
  have hn : ¬ f ∣ pderiv i f := fun h =>
    (partial_smaller hi').not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain h hi')
  have he : pderiv i f ∈ cube Ω (entry f) := by
    apply (MvPolynomial.mem_restrictSupport_iff Ω).mpr
    intro m hm j
    exact (show m j ≤ (m+Finsupp.single i 1 : Fin 2 →₀ ℕ) j by simp).trans
      (degreeOf_le_iff.mp le_rfl _ (support_partial hm))
  have hd (x : Fin 2 → Ω) : pderiv i f ∈ thick x (ord x f-1) := by
    rw [thick_ord hi']
    unfold ord
    rw [← WOrd.iff_lowest hi']
    exact ((WOrd.iff_lowest (x:=x) (w:=fun _ => 1) hf.ne_zero).mpr le_rfl).partial i
  have hh := box_intersection hi hf.ne_zero (hf.irreducible.isRelPrime_iff_not_dvd.mpr hn) (rectangle f) he (r:=fun z => ord (X₀ z) f)
    (s:=fun z => ord (X₀ z) f-1) (fun _ _ => (thick_ord hf.ne_zero).mpr le_rfl) (fun z _ => hd _)
  refine le_trans (sum_le_sum fun z hz => ?_) (hh.trans_eq ?_)
  · exact mul_le_mul_of_nonneg_left (by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show ord (X₀ z) f ≤ ord (X₀ z) f-1+1 by omega)) (Nat.cast_nonneg _)
  unfold area length depth entry
  ring
end Iris71.Geo.Radial
end
end

/- AtlasRadScore71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
theorem length_nn (f : W₂) : 0 ≤ length f := Nat.cast_nonneg _
theorem depth_nn (f : W₂) : 0 ≤ depth f := Nat.cast_nonneg _
theorem area_nn (f : W₂) : 0 ≤ area f := mul_nonneg (length_nn f) (depth_nn f)
theorem length_mul (hf : f ≠ 0) (hq : q ≠ 0) : length (f*q) = length f + length q := by
  rw [length,MvPolynomial.degreeOf_mul_eq hf hq,Nat.cast_add];rfl
theorem depth_mul (hf : f ≠ 0) (hq : q ≠ 0) : depth (f*q) = depth f + depth q := by
  rw [depth,MvPolynomial.degreeOf_mul_eq hf hq,Nat.cast_add];rfl
theorem power_size (hf : f ≠ 0) (k : ℕ) :
    length (f^k) = k*length f ∧ depth (f^k) = k*depth f := by
  induction k with
  | zero => simp [length,depth]
  | succ k ih =>
    rw [pow_succ,length_mul (pow_ne_zero _ hf) hf,depth_mul (pow_ne_zero _ hf) hf,ih.1,ih.2]
    push_cast
    constructor <;> ring
def PointPrice (X₀ : K → Fin 2 → Ω) (Δ : Finset K) (μ : ℚ) :=
  ∀ f : W₂, Prime f → μ*depth f < 1 →
    ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then (1:ℚ) else 0) ≤
      cost (μ*depth f)*area f + (length f+depth f)
def score (X₀ : K → Fin 2 → Ω) (Δ : Finset K) (c b : ℚ) (f : W₂) :=
  ∑ z ∈ Δ, meter c b (ord (X₀ z) f)
def bill (c b : ℚ) (f : W₂) := 2*area f + (1-c)*b*(length f+depth f)
theorem score_unit (h₀ : Band u c) (hb : 0 ≤ b) (hf : IsUnit f) :
    score X₀ Δ c b f ≤ bill c b f := by
  have he (z : K) : ord (X₀ z) f = 0 := by
    apply Nat.eq_zero_of_not_pos
    rw [ord_pos hf.ne_zero]
    exact (hf.map (aeval (X₀ z))).ne_zero
  simp only [score,he,Nat.cast_zero,meter,min_eq_right hb,zero_mul,sum_const_zero]
  exact add_nonneg (mul_nonneg (by norm_num) (area_nn f)) (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb) (add_nonneg (length_nn f) (depth_nn f)))
theorem score_product (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 ≤ b) (hf : f ≠ 0) (hq : q ≠ 0) (hn : IsRelPrime f q)
    (h₁ : score X₀ Δ c b f ≤ bill c b f) (h₂ : score X₀ Δ c b q ≤ bill c b q) :
    score X₀ Δ c b (f*q) ≤ bill c b (f*q) := by
  have hx := cross hi hf hq hn
  have hu (z : K) (_ : z ∈ Δ) :
      meter c b (ord (X₀ z) (f*q)) ≤ meter c b (ord (X₀ z) f) +
        meter c b (ord (X₀ z) q) + 2*((ord (X₀ z) f:ℚ)*ord (X₀ z) q) := by
    rw [ord_prod hf hq,Nat.cast_add,← mul_assoc]
    exact h₀.combine hb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (sum_le_sum hu).trans ?_
  simp only [sum_add_distrib,← mul_sum]
  unfold score bill area at *
  rw [length_mul hf hq,depth_mul hf hq]
  linarith only [h₁,h₂,hx]
end Iris71.Geo.Radial
end
end

/- AtlasRadPower71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
def allowance (c b a : ℚ) (f : W₂) := 2*a^2*area f + (1-c)*b*a*(length f+depth f)
theorem allowance_mono (h₀ : Band u c) (hb : 0 < b) (ha : 0 ≤ a) (hk : a ≤ r) (f : W₂) :
    allowance c b a f ≤ allowance c b r f := by
  have := area_nn f
  have := length_nn f
  have := depth_nn f
  have := sub_nonneg.mpr h₀.peak.le
  unfold allowance
  gcongr
theorem allowance_of_power (hf : f ≠ 0) (k : ℕ) :
    allowance c b k f = bill c b (f^k) := by
  unfold allowance bill area
  rw [(power_size hf k).1,(power_size hf k).2]
  ring
theorem prime_meter (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 < b) (hc : PointPrice X₀ Δ μ) (hf : Prime f)
    (ha : 0 ≤ a) (hk : a ≤ b) (hd : μ*depth f*a ≤ u*b) :
    (∑ z ∈ Δ, meter c b (a*(ord (X₀ z) f:ℚ))) ≤ allowance c b a f := by
  have hL := add_nonneg (length_nn f) (depth_nn f)
  have hD := diagonal hi hf
  have hA := area_nn f
  rcases le_or_gt a (c*b) with hl|hl
  · refine (sum_le_sum (fun z (_ : z ∈ Δ) => h₀.light hb.le ha
      (Nat.cast_nonneg (α:=ℚ) (ord (X₀ z) f)) hl)).trans ?_
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left hD (sq_nonneg a)).trans ?_
    unfold allowance
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb.le) ha) hL]
  obtain ⟨hu,he⟩ := h₀.power hb hk hl hd
  have hp := hc _ hf hu
  have h₁ (z : K) (_ : z ∈ Δ) := h₀.heavy hb hk hl (ord (X₀ z) f)
  refine (sum_le_sum h₁).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have hs : ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then a*(a-c*b) else 0) =
      a*(a-c*b) * ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then (1:ℚ) else 0) := by
    rw [mul_sum]
    simp
  rw [hs]
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg ha (sub_nonneg.mpr hl.le)))
    (mul_le_mul_of_nonneg_left hD (mul_nonneg hb.le (sub_nonneg.mpr hk)))).trans ?_
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right he hA,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ha) hL]
theorem power_meter (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 < b) (hc : PointPrice X₀ Δ μ) (hf : Prime f) (hm : 0 ≤ μ)
    (hd : μ*depth (f^k) ≤ u*b) : score X₀ Δ c b (f^k) ≤ bill c b (f^k) := by
  rw [← allowance_of_power hf.ne_zero]
  let a := min b (k:ℚ)
  have ha : 0 ≤ a := le_min hb.le (Nat.cast_nonneg _)
  have hk : a ≤ k := min_le_right _ _
  rw [(power_size hf.ne_zero k).2,← mul_assoc,mul_right_comm] at hd
  have he := (mul_le_mul_of_nonneg_left hk (mul_nonneg hm (depth_nn f))).trans hd
  refine le_trans ?_ (allowance_mono h₀ hb ha hk f)
  refine le_trans (le_of_eq ?_) (prime_meter hi h₀ hb hc hf ha (min_le_left _ _) he)
  apply sum_congr rfl
  intro z _
  rw [ord_pow hf.ne_zero,Nat.cast_mul]
  exact reduce_power hb (Nat.cast_nonneg _) _ _
end Iris71.Geo.Radial
end
end

/- AtlasRadBill71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
theorem score_bound (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 < b) (hc : PointPrice X₀ Δ μ) (hm : 0 ≤ μ)
    (hf : f ≠ 0) (hd : μ*depth f ≤ u*b) : score X₀ Δ c b f ≤ bill c b f := by
  induction f using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact (hf rfl).elim
  | h1 hx => exact score_unit h₀ hb.le hx
  | hpr i hp => exact power_meter hi h₀ hb hc hp hm hd
  | @hcp x y hq hx hy =>
    have h₁ := left_ne_zero_of_mul hf
    have h₂ := right_ne_zero_of_mul hf
    rw [depth_mul h₁ h₂, mul_add] at hd
    exact score_product hi h₀ hb.le h₁ h₂ hq
      (hx h₁ (le_trans (le_add_of_nonneg_right (mul_nonneg hm (depth_nn y))) hd))
      (hy h₂ (le_trans (le_add_of_nonneg_left (mul_nonneg hm (depth_nn x))) hd))
theorem repeat_bound (hi : Set.InjOn X₀ (Δ:Set K)) (hc : PointPrice X₀ Δ μ)
    (hm : 0 ≤ μ) (hp : 0 < m) (hl : u < 1) (hu : μ*d ≤ u*m)
    (hf : f ≠ 0) (ha : degreeOf 0 f ≤ e) (hd : degreeOf 1 f ≤ d)
    (hq : ∀ z ∈ Δ, f ∈ thick (X₀ z) m) :
    (Δ.card:ℚ)*m^2 ≤ cost u*d*e + (e+(d:ℚ))*m := by
  have hb : (0:ℚ) < m := by exact_mod_cast hp
  obtain ⟨c,h₀⟩ := band (nonneg_of_mul_nonneg_left
    ((mul_nonneg hm (Nat.cast_nonneg _)).trans hu) hb) hl
  have hh : length f ≤ (e:ℚ) := Nat.cast_le.mpr ha
  have hv : depth f ≤ (d:ℚ) := Nat.cast_le.mpr hd
  have hz := score_bound hi h₀ hb hc hm hf ((mul_le_mul_of_nonneg_left hv hm).trans hu)
  have he : score X₀ Δ c m f = Δ.card * ((1-c)*(m:ℚ)^2) := by
    unfold score
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro z hz
    simp only [meter,min_eq_left (Nat.cast_le (α:=ℚ) |>.mpr ((thick_ord hf).mp (hq z hz)))]
    ring
  rw [he] at hz
  have hr : area f ≤ (d:ℚ)*e := by
    rw [mul_comm]; exact mul_le_mul hh hv (depth_nn f) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h₀.peak)
  unfold bill at hz
  linarith only [hz,hr,congrArg (fun t => t*(d:ℚ)*e) h₀.ratio,
    mul_le_mul_of_nonneg_left (add_le_add hh hv) (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb.le)]
end Iris71.Geo.Radial
end
end

/- AtlasRadCeil71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
open Koala7014.IsolatedJet22J (Kcost1 lamMode1 n7014)
def weight (h : ℕ) : ℚ := (9920+h)/((129/1000)*p7000:ℚ)
theorem weight_nn (h : ℕ) : 0 ≤ weight h := by unfold weight; positivity
theorem radius_eq (h d m : ℕ) : radius h d m = weight h * d / m := by
  rw [radius,weight,div_mul_eq_mul_div,div_div_eq_mul_div]
  ring
theorem lam_d (lo : 980 ≤ h) (hi : h ≤ 5433) (d : ℕ) :
    lamMode1 178363 (131071+h) (d,0,0,0) ≤ max 18720360 ((9920+h)*d) := by
  simpa using Koala7014.IsolatedJet22J.lam_upper (s:=(d,0,0,0)) (Nat.zero_le d) lo hi
theorem weight_eps (hl : weight h*d < 1) :
    1000*((9920+h)*d) < 129 * p7000 := by
  rw [weight,div_mul_eq_mul_div] at hl
  have hp : (0:ℚ) < p7000 := by norm_num [p7000]
  have hr : (1000:ℚ)*((9920+h)*d) < 129*p7000 := by
    have hv := (div_lt_iff₀ (by positivity)).mp hl
    norm_num [p7000] at hv ⊢
    linarith
  exact_mod_cast hr
theorem eps (lo : 980 ≤ h) (hi : h ≤ 5433) (hl : weight h*d < 1) :
    1000 * lamMode1 178363 (131071+h) (d,0,0,0) < 129 * p7000 := by
  have ha := lam_d lo hi d
  have hb := weight_eps hl
  unfold p7000 at *
  omega
theorem below_p (hl : weight h*d < 1) : d < p7000 := by
  have hx := weight_eps hl
  nlinarith
theorem ceil_price {D N : ℕ} (hn : 0 < N) (hd : N ≤ D) (hu : u < 1)
    (he : (N:ℚ) = (1-u)*D) :
    (((40000 * D * (D + N) + N * N - 1) / (N * N) : ℕ):ℚ) ≤ 10000*cost u := by
  let A := (40000 * D * (D + N) + N * N - 1) / (N * N)
  have ha : A * (N*N) ≤ 40000*D*(D+N)+N*N :=
    le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
  have hb : (A:ℚ)*((N:ℚ)*N) ≤ 40000*(D:ℚ)*(D+N)+N*N := by exact_mod_cast ha
  have hc : (N:ℚ)*N ≤ (D:ℚ)*N :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)
  have hj : 4*D^2+4001/1000*(D:ℚ)*N ≤ cost u * ((N:ℚ)*N) := by
    rw [he,←sq,mul_pow,← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right (cost_curve hu) (sq_nonneg (D:ℚ))]
  have hx : (0:ℚ) < N := Nat.cast_pos.mpr hn
  apply le_of_mul_le_mul_right _ (mul_pos hx hx)
  change (A:ℚ)*_ ≤ _
  linarith only [hb,hc,hj,mul_nonneg (Nat.cast_nonneg (α:=ℚ) D) hx.le]
theorem ceil_price_of {D l : ℕ} (hx : 1000*l < D) (hu : u < 1)
    (hval : (1000:ℚ)*l ≤ u*D) :
    let N := D-1000*l
    (((40000 * D * (D + N) + N * N - 1) / (N * N) : ℕ):ℚ) ≤ 10000*cost u := by
  have hp : (0:ℚ) < D := by exact_mod_cast Nat.zero_lt_of_lt hx
  have he : (1000:ℚ)*l/D ≤ u := (div_le_iff₀ hp).mpr hval
  apply le_trans _ (mul_le_mul_of_nonneg_left (cost_mono he hu) (by norm_num : (0:ℚ) ≤ 10000))
  refine ceil_price (Nat.sub_pos_of_lt hx) (Nat.sub_le _ _) (he.trans_lt hu) ?_
  rw [Nat.cast_sub hx.le]
  push_cast
  field_simp
  <;> ring
theorem val_price (lo : 980 ≤ h) (hi : h ≤ 5433) (hl : weight h*d < 1) :
    (Kcost1 178363 (131071+h) (d,0,0,0):ℚ) ≤ 10000*cost (weight h*d) := by
  have hx := eps lo hi hl
  have hm := cost_lower (mul_nonneg (weight_nn h) (Nat.cast_nonneg d)) hl
  have hr := lam_d lo hi d
  rcases le_max_iff.mp hr with hd|hd
  · have hc := (Quartz71.Curve.cost_low hd).2
    exact (Nat.cast_le.mpr hc).trans (by push_cast; linarith only [hm])
  unfold Kcost1
  dsimp only
  rw [Nat.cast_max]
  refine max_le ?_ (ceil_price_of hx hl ?_)
  · push_cast
    linarith only [hm]
  · have hd' := Nat.cast_le (α:=ℚ) |>.mpr hd
    rw [weight]
    push_cast at hd' ⊢
    norm_num [p7000]
    linarith only [hd']
end Iris71.Geo.Radial
end
end

/- AtlasRadExtract71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
open MvPolynomial
local notation "Raw" => MvPolynomial (Fin 2) BaseField
local notation "Poly" => MvPolynomial (Fin 4) BaseField
def extract (l : Ω →ₗ[BaseField] BaseField) (F : W₂) : Raw :=
  ∑ m ∈ F.support, monomial m (l (F.coeff m))
theorem extract_support (l : Ω →ₗ[BaseField] BaseField) (F : W₂) (m : Fin 2 →₀ ℕ) :
    (extract l F).coeff m = l (F.coeff m) := by
  classical
  rw [extract,coeff_sum,Finset.sum_eq_single m,coeff_monomial,ite_eq_left rfl]
  · intro n _ h
    simp [coeff_monomial,h]
  · intro h
    simp [notMem_support_iff.mp h]
theorem extract_eval (l : Ω →ₗ[BaseField] BaseField) (F : W₂) (y : Fin 2 → BaseField) :
    eval (y) (extract l F) = l (aeval ((algebraMap BaseField Ω) ∘ y) F) := by
  rw [extract,map_sum,aeval_eq_eval,eval_eq,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hh := map_smul l
    (∏ i ∈ m.support, y i ^ m i) (F.coeff m)
  rw [Algebra.smul_def,smul_eq_mul,map_prod] at hh
  simp only [map_pow] at hh
  rw [eval_monomial,mul_comm (F.coeff m),mul_comm (l (F.coeff m))]
  exact hh.symm
def vmap : Fin 2 → Fin 4 := ![3,0]
theorem vmap_inj : Function.Injective vmap := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : vmap _ ≠ vmap _) h)
theorem descend (hf : f ≠ 0) : ∃ F : Poly, F ≠ 0 ∧ degreeOf 1 F = 0 ∧
    degreeOf 2 F = 0 ∧ degreeOf 0 F ≤ degreeOf 1 f ∧ degreeOf 3 F ≤ degreeOf 0 f ∧
    ∀ y : Fin 4 → BaseField, aeval ((algebraMap BaseField Ω) ∘ y ∘ vmap) f = 0 →
      eval y F = 0 := by
  obtain ⟨a,ha⟩ := support_nonempty.mpr hf
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero BaseField (MvPolynomial.mem_support_iff.mp ha)
  have hn : extract l f ≠ 0 := by
    intro hz
    exact hl (by rw [← extract_support,hz];rfl)
  have he (i : Fin 2) : degreeOf (vmap i) (rename vmap (extract l f)) ≤ degreeOf i f := by
    rw [degreeOf_rename_of_injective vmap_inj]
    apply degreeOf_le_iff.mpr
    intro b hb
    rw [MvPolynomial.mem_support_iff,extract_support] at hb
    exact le_degreeOf_of_mem_support i (MvPolynomial.mem_support_iff.mpr
      (fun h => hb (by rw [h,map_zero])))
  have ho (i : Fin 4) (hi : ∀ j, vmap j ≠ i) :
      degreeOf i (rename vmap (extract l f)) = 0 := by
    by_contra hh
    obtain ⟨j,_,hj⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hh)
    exact hi j hj
  refine ⟨rename vmap (extract l f), (map_ne_zero_iff _ (rename_injective vmap vmap_inj)).mpr hn,
    ho 1 (by intro j;fin_cases j <;> decide),
    ho 2 (by intro j;fin_cases j <;> decide), he 1,he 0,?_⟩
  intro y hy
  rw [← aeval_eq_eval,aeval_rename,aeval_eq_eval,extract_eval,hy,map_zero]
end Iris71.Geo.Radial
end
end

/- AtlasRadLabel71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
def pair (g : Decoders) (w z : K) : Fin 2 → Ω := ![point g w z 3,point g w z 0]
theorem pair_injective (g : Decoders) (w : K) : Function.Injective (pair g w) := by
  intro a b h
  have hx : point g w a 3 = point g w b 3 := congrFun h 0
  rw [third,third] at hx
  exact label_injective (sub_left_inj.mp hx)
open MvPolynomial
theorem horizontal (hf : f ≠ 0) (hd : degreeOf 1 f = 0)
    (hs : ∀ z ∈ Δ, aeval (pair g w z) f = 0) : (Δ.card:ℚ) ≤ length f := by
  let j : K → Fin 2 → Ω := fun z => ![point g w z 3,0]
  have hi : Set.InjOn j (Δ:Set K) := by
    intro a _ b _ h
    have hx : point g w a 3 = point g w b 3 := congrFun h 0
    rw [third,third] at hx
    exact label_injective (sub_left_inj.mp hx)
  have hz (z : K) (hz : z ∈ Δ) : aeval (j z) f = 0 := by
    rw [← hs z hz,aeval_eq_eval,aeval_eq_eval,eval_eq',eval_eq']
    apply sum_congr rfl
    intro a ha
    have he := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 ha).trans hd.le)
    simp [Fin.prod_univ_two,he,pair,j]
  have hn : ¬ MvPolynomial.X 1 ∣ f := by
    intro he
    have := var_dvd 1 he hf
    simp [hd] at this
  have ht := cross hi (X_ne_zero 1) hf (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hn)
  have hl (z : K) (hz' : z ∈ Δ) : (1:ℚ) ≤
      (ord (j z) (MvPolynomial.X 1):ℚ)*ord (j z) f := by
    have ha : 1 ≤ ord (j z) (MvPolynomial.X 1) :=
      (ord_pos (X_ne_zero 1)).mpr (by rw [aeval_X];rfl)
    have hb : 1 ≤ ord (j z) f := (ord_pos hf).mpr (hz z hz')
    exact_mod_cast (show 1 ≤ ord (j z) (MvPolynomial.X 1)*ord (j z) f from Nat.mul_pos ha hb)
  simpa [length,depth,hd] using (sum_le_sum hl).trans ht
end Iris71.Geo.Radial
end
end

/- AtlasRadSimple71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
open Quartz71.Curve (Model Family selectedJet value)
open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
theorem num_bound (lo : 980 ≤ h) (hi : h ≤ 5433) (hl : weight h*d < 1)
    (h₀ : 10000 * Δ.card ≤ 10000*d + 10000*e + Kcost1 178363 (131071+h) (d,0,0,0)*d*e) :
    (Δ.card:ℚ) ≤ cost (weight h*d)*(e*(d:ℚ)) + (e+(d:ℚ)) := by
  have hn : 10000 * (Δ.card:ℚ) ≤ 10000*d + 10000*e +
      (Kcost1 178363 (131071+h) (d,0,0,0):ℚ)*d*e := by exact_mod_cast h₀
  have hd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (val_price lo hi hl)
    (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
  linarith only [hd,hn]
theorem simple_bound (pk : Packet g w Γ h) (lo : 980 ≤ h) (hi : h ≤ 5433)
    (hs : Δ ⊆ Γ) (hf : f ≠ 0) (hl : weight h*depth f < 1)
    (hv : ∀ z ∈ Δ, aeval (pair g w z) f = 0) :
    (Δ.card:ℚ) ≤ cost (weight h*depth f)*area f + (length f+depth f) := by
  rcases Nat.eq_zero_or_pos (degreeOf 1 f) with he|he
  · simpa [area,depth,he] using horizontal hf he hv
  obtain ⟨r,B,V,Q,a,q,hq⟩ := pk.input lo hi
  let M : Model := ⟨r,h,w⟩
  let G : Family M Γ := ⟨g,fun z hz =>
    { bad := ⟨marks r (g z),q.hits z hz⟩
      scalar_degree := by
        right
        have h₀ := q.degree z hz
        have h₁ := q.lower
        simp only [M]
        omega
      scalar_hits := fun i hi => (Finset.mem_filter.mp hi).2 },q.inj⟩
  obtain ⟨F,hn,h₁,h₂,hd,ha,hf⟩ := descend hf
  have hy (z : K) : ((algebraMap BaseField Ω) ∘ selectedJet value M G z ∘ vmap) = pair g w z := by
    funext i
    fin_cases i <;> rfl
  refine num_bound (d:=degreeOf 1 f) (e:=degreeOf 0 f) lo hi hl ?_
  have hp : 1000 * lamMode1 178363 (131071 + M.overhead.toNat) (degreeOf 1 f,0,0,0) < 129*p7000 := by
    simpa only [M,Int.toNat_natCast] using eps (d:=degreeOf 1 f) lo hi hl
  have ht := Quartz71.Curve.value_plane M G (by simp [M]) (by simp [M]; omega) hs hn h₁ h₂ hd ha
    he (Nat.le_succ _) (below_p hl) hp le_rfl (fun z hz => hf _ (by rw [hy];exact hv z hz))
  simpa only [M,Int.toNat_natCast] using ht
end Iris71.Geo.Radial
end
end
end Twice
