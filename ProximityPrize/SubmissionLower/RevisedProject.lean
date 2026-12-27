import ProximityPrize.SubmissionLower.RevisedEdges
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
variable {l₀ : Projection} {j₁ : Bin}
open MvPolynomial (pderiv)
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
namespace Projected
variable (l₀)
variable {s r₁ : ℚ} {n : ℕ}
theorem surface_probe (q : Weigh N G C) (hp : P.IsPrime) (hi : independent l₀.e P)
    (hd : dim P = 2) (h : OneLight P) : Nonempty (Probe N l₀.π (l₀.image P) 4 (C*G^2)) := by
  letI := (l₀.prime hp hi).comap l₀.π
  obtain ⟨f,hf,hg⟩ := h
  obtain ⟨i,hi',hw⟩ : ∃ i, pderiv i f ∉ P ∧ N.w i = C := by
    rcases hg with ht|ht
    · exact ⟨3,ht,q.first⟩
    · exact ⟨4,ht,q.second⟩
  have he : (univ.erase i).card = 4 := by simp
  have hc := l₀.center hp hi
  refine get_probe (u:=univ.erase i) l₀.direct (l₀.prime hp hi) q.valid ?_
    (fun j _ => q.high j) (by rw [he,hc,hd];decide) (r:=1) (by rw [hc];exact l₀.dimension hp hi) rfl ?_
  · apply exp_one (f:=f) N.bound
    · rwa [ker_geomPoint,hc]
    · rwa [ker_geomPoint,hc]
  erw [exp_erase N.w (mem_univ i)]
  rw [he,hc,hd,hw,show normalProduct N.w univ = 1 by simp [normalProduct],one_mul]
theorem surface_depth {M₁ : Ideal (MvPolynomial (Fin 4) (Generic 1))}
    (hp : P.IsPrime) (hi : independent l₀.e P) (hd : dim P = 2)
    (ht : Later N C P 1 z s b r₁) (a : ℚ)
    (hm : M₁.IsPrime) (h : M₁ < l₀.image P) (hu : dim M₁ < 4) :
    childFloor a z s r₁ (dim M₁) ≤ height N l₀.π (unitC C) M₁ := by
  have hl := l₀.lift_strict hp hi h
  have hh := dim_strict (hm.comap l₀.π) hl hp.ne_top
  rw [hd,l₀.shift hm] at hh
  have h₀ : 2 ≤ dim M₁ := by omega
  interval_cases he : dim M₁
  · exact ht.2.2.1 _ (hm.comap _) hl (by rw [l₀.shift hm,he])
  exact ht.2.1 _ (hm.comap _) hl (by rw [l₀.shift hm,he])
theorem edge_eq (hp : P.IsPrime) (hi : independent l₀.e P) (hd : dim P = 2)
    (hw : stageBox = «Y» * l₀.v^l₀.m * l₀.u^n) (hs : mixed P [l₀.u,l₀.u] = 0) :
    deg (l₀.image P) l₀.D = 88024 * edgeCost l₀.u P 1 := by
  have he := l₀.dimension hp hi
  rw [hd] at he
  have hj : dim (l₀.image P) = 1 := Nat.succ.inj he
  have hf := jet_good.mul (l₀.gv.pow l₀.m)
  have hh := l₀.proj hp hi (L:=[«Y» * l₀.v^l₀.m]) (by simpa [ProperList] using hf) hd.le
  rw [deg,hj,Projection.D,l₀.frame,edgeCost,List.replicate_one,List.replicate_one,hw]
  rw [mixed_perm (repeat_pair l₀.gu (hf.mul (l₀.gu.pow n))) hd.le (List.Perm.swap ..),
    mixed_plus (L:=[l₀.u]) (by simpa [ProperList] using l₀.gu) hd.le hf l₀.gu,
    hs,mixed_perm (repeat_pair hf l₀.gu) hd.le (List.Perm.swap ..),hh,List.map_cons,List.map_nil]
  unfold Projection.image
  ring
end Projected
def sideCost (l : Projection) (E : ℚ) (P : Ideal R) := edgeCost l.u P 1 / (4*l.β*Dual.V*E^2)
def sideRent (l : Projection) (E : ℚ) (P : Ideal R) := (median-beginAt)*sideCost l E P
structure Side (N : Net Ω (Fin 5)) (C : ℕ) (j₁ : Bin) (l : Projection) (P : Ideal R) : Prop where
  pick : Pick N C (gateTime j₁) P
  size : dim P = 2
  light : OneLight P
  free : independent l.e P
  edge : deg (l.image P) l.D = 88024 * edgeCost l.u P 1
theorem side_left (h : Pick N C (gateTime j₁) P) (hd : dim P = 2) (hs : Nonconstant P 3)
    (hh : OneLight P) : Side N C j₁ firstProjection P := by
  have hi : independent firstProjection.e P := independent_slotsS h.prime hs
  exact ⟨h,hd,hh,hi,Projected.edge_eq firstProjection h.prime hi hd (n:=3120000) other_face (first_square h.prime hd hs)⟩
theorem side_right (h : Pick N C (gateTime j₁) P) (hd : dim P = 2) (hs : Nonconstant P 4)
    (hh : OneLight P) : Side N C j₁ secondProjection P := by
  have hi : independent secondProjection.e P := independent_slotsT h.prime hs
  exact ⟨h,hd,hh,hi,Projected.edge_eq secondProjection h.prime hi hd (n:=276800) full_face (T_square h.prime hd hs)⟩
namespace Side
variable (q₀ : Side N C j₁ l₀ P)
include q₀
theorem cost_nn (he : 0 < E) : 0 ≤ sideCost l₀ E P := by
  have := l₀.β_pos
  have := Dual.V_pos
  exact div_nonneg (edge_nn l₀.gu q₀.size) (by positivity)
theorem rent_nn (he : 0 < E) : 0 ≤ sideRent l₀ E P :=
  mul_nonneg (sub_nonneg.mpr begin_lt.le) (q₀.cost_nn he)
theorem price_eq (hs : ScaleEq G C E) :
    sideCost l₀ E P * (l₀.W:ℚ) / unitC C ^ (4-1) * (↑(C*G^2:ℕ):ℚ) =
      deg (l₀.image P) l₀.D := by
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have he := hs.large
  have hb := l₀.β_pos
  have hv := Dual.V_pos
  rw [q₀.edge,l₀.W_expr,sideCost,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  field_simp
theorem site (q : Weigh N G C) (hs : ScaleEq G C E) (a : ℚ) :
    Site N l₀.π l₀.D (unitC C) l₀.W 4 (l₀.image P) (baseTime beginAt (value 170000) 1)
      (sideCost l₀ E P) 1 (childFloor a beginAt (value j₁.gap) (median-beginAt)) := by
  have ht := q₀.pick.later (by rw [q₀.size];decide) q₀.size.le (q₀.pick.over 3 (by decide))
  rw [rankKid,q₀.size,show 2-1=1 from rfl] at ht
  have hp := q₀.pick.prime
  exact ⟨Nat.succ.inj ((l₀.dimension hp q₀.free).trans q₀.size),q₀.cost_nn hs.large,
    ⟨_,Projected.surface_probe l₀ q hp q₀.free q₀.size q₀.light,(q₀.price_eq hs).le⟩,
    (l₀.height_eq hp q₀.free).le.trans ht.1,fun _ => Projected.surface_depth l₀ hp q₀.free q₀.size ht a⟩
end Side
end Iris71.Certificate.Corridor.Section
end
end
