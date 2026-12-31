import ProximityPrize.SubmissionLower.MassOrdinary
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable (q : Live72 g w t Γ h P r)
include q


theorem reverseTrial910auto (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (ha : 1 ≤ planeA F) (hb : planeB F = 0) (hy : 1 ≤ planeY F)
    (hn : ParentProbe P F) {b : Tariff} (cfg : Numbers72 b) (ht : Tuning72 b.phase h)
    (hg : r.G ≤ 910) (hg0 : 900 < r.G) :
    ∃ Γ', DrowsyTrial b.phase (mapped72 r) P F d Γ' := by
  have hp : Parent P false := by simpa only [axis] using q.parent
  have hJ := q.ordinary axis
  have hj := hJ.2.2.trans (right72 r).symm
  have hi : degreeI P = 0 := by
    have h₀ := p.linked_ratio hp
    rw [hb,Nat.cast_zero,zero_mul] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have hv' : 0 < degreeJ P := (mul_pos (show 0 < 2*θ-θ^2 by norm_num [θ])
    (mul_pos (show (0:ℚ) < d by exact_mod_cast p.pos)
      (show (0:ℚ) < planeA F by exact_mod_cast ha))).trans_le (p.lowerJ hp.prime hp.size hv)
  have hu := q.second
  norm_num [Lines.A] at hu
  have hm : degreeJ P ≤ 142*r.J := by linarith only [hu,q.degrees.1,q.degrees.2.2.2]
  have h₁ : degreeJ P ≤ 170400 := by linarith only [hu,hg0,q.right]
  have h₂ : (planeX F:ℚ)*degreeJ P ≤ 570000000 := by
    have hx := (depth_width hp.size p).trans (depth_global p hp.size (q.base.trans hg))
    have hv₀ : (planeX F:ℚ) ≤ 2776 := hx.trans (by norm_num [θ])
    exact (mul_le_mul hv₀ h₁ hv'.le (by norm_num)).trans (by norm_num)
  have hd : planeA F < p7000 := by
    exact_mod_cast (show (planeA F:ℚ) ≤ 450000 by
      linarith only [(q.cuts hv p).2.1,q.right,q.degrees.1]).trans_lt
      (show (450000:ℚ) < p7000 by norm_num [p7000])
  obtain ⟨f,a,l,hf⟩ := jet_law hp
  have data : Packet72 g w t h := q.data
  obtain ⟨Γ',hs,hr,hc⟩ := clear_second hp hf (last_second hf p ha) hv'
    (h₁.trans (by norm_num)) data ht q.subset
  refine ⟨Γ',hp,hv,p,hy.trans p.xy,hb,hJ.1,hi,hj,hj.ge.trans (h₁.trans (by norm_num)),.inr ?_,?_⟩
  · change r.N*Settlement.scale + Flow.curveLoss r.G ≤ Γ'.card
    have hs' := mul_le_mul h₁ hm hv'.le (show (0:ℚ) ≤ 170400 by decide)
    have he := mul_le_mul hg (show r.G ≤ 2*r.H by linarith only [q.front]) q.degrees.1
      (show (0:ℚ) ≤ 910 by decide)
    norm_num [Flow.curveLoss,Link.c,θ] at hc ⊢
    linarith only [q.reserve,hc,he,hs',q.degrees.2.2.1,q.degrees.2.2.2]
  intro k u l fare
  exact drowsy_paid p hp hv (hy.trans p.xy) hd ha hJ.1 (hg.trans (by norm_num))
    (h₁.trans (by norm_num)) h₂ hn data ht cfg.balance (hs.trans q.subset)
    (fun _ hm => q.cover _ (hs hm)) hr fare

theorem reverseSmall910auto (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (ha : 1 ≤ planeA F) (hb : planeB F = 0) (hy : 1 ≤ planeY F)
    (hn : ParentProbe P F) {b : Tariff} (cfg : Numbers72 b) (ht : Tuning72 b.phase h)
    (hg : r.G ≤ 910) : False := by
  by_cases hg0 : r.G ≤ 900
  · exact q.reverseSmall axis hv p ha hb hy hn cfg ht hg0
  obtain ⟨Γ',u⟩ := q.reverseTrial910auto axis hv p ha hb hy hn cfg ht hg (not_le.mp hg0)
  have hm := depth_width q.parent.size p
  have hh := depth_height p
  have he := (graph_fee q.parent.size).trans (q.ordinary axis).1
  have hi := graph_index q.parent.size
  have hv₀ : 1 ≤ depthN P := le_trans (by exact_mod_cast hy) hh
  obtain ⟨M,hM⟩ := depth_nat q.parent.size
  obtain ⟨N,hN⟩ := depth_nat' p
  have hu := u.bill (.high hv₀ M N hM hN) (Link.high_pos Dual.slope _).le
    (high_direct hi hm hh (depth_order q.parent.size) hv₀ he.le)
  rw [right72] at hu
  have hk : (1:ℚ)/650 ≤ reciprocal (b.phase.L₂*r.G) := by
    apply le_trans _ (reciprocal_anti (mul_le_mul
      (show (b.phase.L₂:ℚ) ≤ 276686 by exact_mod_cast cfg.limit) hg q.degrees.1 (by norm_num)))
    norm_num [reciprocal,max_def,min_def]
  have hn₀ := (mul_nonneg (Dual.val_nn _) q.degrees.2.2.1).trans q.high.le
  have hn₁ := mul_nonneg (show 0 ≤ 4*Lines.A by norm_num [Lines.A]) (sub_nonneg.mpr q.back)
  have hu' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hn₀)
    Census.scale_pos.le).trans (hu.trans (mul_le_mul_of_nonneg_left
      (high_cost q.degrees.1 hg) hn₁))
  have hw := q.wide
  norm_num [Census.scale,areaCost,max_def,Dual.val,unit,rat,Lines.A] at hu' hw
  linarith only [q.degrees.1,q.degrees.2.2.2,hu',hw,hg0,q.right]
end Iris71.Certificate.Corridor.Section.Live72
end
end

section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
structure WideData (P : Ideal R) (F : R) : Prop where
  host : Parent P false
  base : dim (Last.base P) = 2
  plane : dim (planeIdeal P) = 3
  law : PlaneLaw P F 1
  first : 1 ≤ planeA F
  second : planeB F = 0
  slope : 1 ≤ planeY F
  small : planeX F ≤ 2800
  budget : (planeX F:ℚ)*degreeJ P ≤ 570000000
variable {J M : Ideal R}
theorem WideData.proper (e : WideData P F) (hm : M.IsPrime) (hl : P ⊔ image twist P ≤ M)
    (hs : dim M = 2) : pEquation ∉ M :=
  avoids e.host e.base e.plane e.law e.first e.second e.budget hm (sup_le_iff.mp hl).1
    ((sup_le_iff.mp hl).2 ((mem_image _ _ _).mpr e.law.mem)) hs
theorem WideData.horizontal (e : WideData P F) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : P ⊔ image twist P ≤ J) (he : pEquation ∈ J) :
    (∃ M, M.IsPrime ∧ Nonconstant M 3 ∧ Branch M F ∧ M ≤ J) ∧
      lineN J ≤ Plane.area (planeX F) (planeY F) ∧ lineN J < p7000 := by
  obtain ⟨L,hL⟩ := proper_cut e.host.prime (graph_proper e.host.seeds)
    (show dim P = 2+1 from e.host.size)
  obtain ⟨M,hm,h₀⟩ := div_hit hL e.host.prime e.host.size (graph_proper e.host.seeds) hj
    (sup_le_iff.mp hl).1 he
  obtain ⟨hp,hu,hg,hs⟩ := hL.has M hm
  obtain ⟨b,h⟩ := read_branch e.host e.base hp hu hs hg e.law e.second
  have hn : twist F ∉ M := fun hz =>
    avoids e.host e.base e.plane e.law e.first e.second e.budget hp hu hz hs hg
  have hh := line_budget e.host e.law hL hm hj hd h₀
    ((sup_le_iff.mp hl).2 ((mem_image _ _ _).mpr e.law.mem)) h hn
  refine ⟨⟨M,hp,h,b,h₀⟩,hh,hh.trans_lt ?_⟩
  have hx : (planeX F:ℚ) ≤ 2800 := by exact_mod_cast e.small
  have hy : (planeY F:ℚ) ≤ 2800 := by exact_mod_cast e.law.xy.trans e.small
  norm_num [p7000,Plane.area]
  linarith only [sq_nonneg (planeY F:ℚ),mul_le_mul hx hy (Nat.cast_nonneg _) (by norm_num)]
theorem WideData.price (e : WideData P F) : Plane.fee θ (planeX F) (planeY F) ≤ degreeG P := by
  simpa only [Plane.fee,Nat.cast_one,one_mul] using e.law.lowerG e.host.size
end Iris71.Geo.Echo
end
end

/- IrisEchoRoom -/
section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
theorem WideData.one (e : WideData P F) : 1 ≤ degreeG P := e.law.one_le e.host.size e.slope
theorem WideData.room (e : WideData P F) {n : ℚ} (hn : n ≤ Plane.area (planeX F) (planeY F)) :
    Plane.Room θ (planeX F) (planeY F) n ((Plane.fee θ (planeX F) (planeY F)) / Plane.a θ) := by
  have hx := Nat.cast_nonneg (α:=ℚ) (planeX F)
  have hy := Nat.cast_nonneg (α:=ℚ) (planeY F)
  have hv : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast e.law.xy
  have hf := hy.trans (Dual.slope.le_fee hv)
  have hp := Dual.slope.ap
  have hd : (Plane.fee θ (planeX F) (planeY F)) ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * Plane.a θ := le_of_eq (div_mul_cancel₀ _ hp.ne').symm
  refine ⟨Dual.slope.horizontal hx hy hd,Dual.slope.vertical hv hy hd,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hp
    linarith only [Plane.area_square θ (planeX F) (planeY F),
      mul_le_mul_of_nonneg_right hd hf,mul_le_mul_of_nonneg_right hn hp.le,
      mul_nonneg hx hp.le,mul_nonneg hy hp.le]
  intro _
  apply le_of_mul_le_mul_right _ hp
  linarith only [Dual.slope.area_gap hx hy,mul_le_mul_of_nonneg_right hd hx,
    mul_le_mul_of_nonneg_right hn hp.le,mul_nonneg hx hp.le]
theorem WideData.allowed (e : WideData P F) : 1 ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ := by
  rw [le_div_iff₀ Dual.slope.ap,one_mul]
  have hh : (1:ℚ) ≤ planeY F := by exact_mod_cast e.slope
  have hx : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast e.law.xy
  exact Dual.slope.a_le.trans (Dual.slope.lt.le.trans (hh.trans (Dual.slope.le_fee hx)))
theorem WideData.rate (e : WideData P F) {c : Phase} (hl : (c.L:ℚ) ≤ c.L₂ * Plane.a θ) :
    reciprocal (c.L₂ * degreeG P) ≤ reciprocal (c.L * ((Plane.fee θ (planeX F) (planeY F)) / Plane.a θ)) := by
  apply reciprocal_anti
  rw [←mul_div_assoc,div_le_iff₀ Dual.slope.ap]
  have ht := mul_le_mul_of_nonneg_left e.price (Nat.cast_nonneg (α:=ℚ) c.L)
  linarith only [ht,mul_le_mul_of_nonneg_right hl ((by norm_num : (0:ℚ) ≤ 1).trans e.one)]
end Iris71.Geo.Echo
end
end

/- IrisEchoPrice -/
section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Module
variable {J : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem WideData.line (e : WideData P F) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : P ⊔ image twist P ≤ J) (he : pEquation ∈ J)
    (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On g s J Γ) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ) :
    reciprocal (c.L₂ * degreeG P) * Γ.card ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J := by
  obtain ⟨⟨M,hm,h₀,b,h₁⟩,hn,hp⟩ := e.horizontal hj hd hl he
  obtain ⟨A,hA,hy,hx,ha⟩ := b.over hm h₀
  apply via_line hj hd hs
  intro E _ _ _ _ _ f hf
  apply via_line (show (projected true J).IsPrime from hj.comap _)
    (projected_line hj hd hs true) (projected_varies hs true)
  intro E' _ _ _ _ _ f' hf'
  have hr : Plane.Room θ (Plane.total A) A.natDegree (finrank (Generic 1) E')
      ((Plane.fee θ (planeX F) (planeY F)) / Plane.a θ) := by
    rw [hx,hy,←hf'.degree]
    exact e.room ((line_projection_le hj hd hs true).trans hn)
  obtain ⟨l,w,hL,hW,hfit⟩ := hr.span hA (hf'.plane_zero (h₁ b.mem) b.free ha)
    (by rw [hy];exact e.slope) (hf'.adjoin_pair he)
  have htop : lifted f' (max 1 l) w = ⊤ :=
    top_unique (hfit.ge.trans ((lift_plane f').trans (lifted_order (le_max_right _ _) le_rfl)))
  refine (mul_le_mul_of_nonneg_right (e.rate hw) (Nat.cast_nonneg _)).trans
    (hf.flat_price72 hd.le hu hz pk ht hΓ hp (le_max_left _ _) ?_ ?_ hf' htop)
  · rw [Nat.cast_max,Nat.cast_one]
    exact max_le e.allowed hL
  norm_num [θ] at hW ⊢
  linarith only [hW]
end Iris71.Geo.Echo
end
end
section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
theorem anchor910 (e : WideData P F) : ∃ f : JetRing, fromJet f ∉ P ∧
    fromJet f ∈ slab (planeX F) (planeX F) 0 0 ∧
    ∀ J : Ideal R, F ∈ J → Last.cyl (jetIdeal J) = Last.base J → f ∈ jetIdeal J := by
  obtain ⟨w,rfl⟩ := to_base e.second
  have hn : w ≠ 0 := fun h => e.law.prime.ne_zero (by rw [h,map_zero])
  have hh : Last.roll Ω 3 w ≠ 0 :=
    (map_ne_zero_iff _ (Last.roll Ω 3).injective).mpr hn
  let i := (Last.roll Ω 3 w).natDegree
  let f := (Last.roll Ω 3 w).coeff i
  have hf : f ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh
  have h₀ : fromJet f ≠ 0 := (map_ne_zero_iff _ (rename_injective _ jet_inj)).mpr hf
  obtain ⟨hu,hx⟩ := anchor_zero w i e.law.free
  refine ⟨f,?_,?_,?_⟩
  · intro h
    have ht := var_dvd 3 ((e.law.test _ hu).mp h) h₀
    rw [(fixed_jet f).1] at ht
    exact (not_le_of_gt e.first) ht
  · have hv : planeY (fromJet f) ≤ planeX (fromJet f) := by
      apply degreeOf_le_iff.mpr
      intro m hm
      exact (show m 1 ≤ m 0+m 1+m 2 by omega).trans (Finset.le_sup (f:=jetF slots) hm)
    exact slab_mem hx (hv.trans hx) hu (fixed_jet f).1.le (fixed_jet f).2.le
  intro J hj hJ
  have he : w ∈ Last.base J := hj
  rw [← hJ,Last.cylinder_mem] at he
  exact he i
end Iris71.Geo.Echo
end
end
section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Finset
open scoped Classical
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem WideData.excluded (e : WideData P F) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t) :
    ((Echo.excluded P g s Γ).card:ℚ) ≤ (planeX F:ℚ)^2 := by
  obtain ⟨f,hf,hc,hu⟩ := anchor910 e
  obtain ⟨L,hL⟩ := proper_cut e.host.prime hf (show dim P = 2+1 from e.host.size)
  have hh := hL.globals [S,T] _ (repeat_pair S_good T_good) rfl (slab_good ..) hc
  rw [slab_mixed (repeat_pair S_good T_good) e.host.size.le le_rfl,e.law.total] at hh
  have hm : ((Echo.excluded P g s Γ).card:ℚ) ≤ (L.map (fun M => mixed M [S,T])).sum := by
    rw [←one_mul (((Echo.excluded P g s Γ).card:ℚ))]
    refine list_count (f:=marked g s Γ) ?_ zero_le_one ?_
    · intro z hz
      obtain ⟨hz,J,hj,hd,hl,hg,hs,hv,ha⟩ := mem_filter.mp hz
      obtain ⟨hp,hn,hr,he,h₀,h₁⟩ := to_anchor e.host e.base hj hl hd hg hv hs
      have hw : fromJet f ∈ Last.cyl (Last.base J) := by
        change f ∈ jetIdeal (Last.cyl (Last.base J))
        rw [←twice,Last.cyl_comap,twice]
        exact hu J (hl e.law.mem) (fixed_cyl hj hd hg hv).1
      refine ⟨_,hL.full _ hp hn hw he,?_⟩
      rw [marked,ite_eq_left ⟨h₀,h₁⟩]
      exact mem_filter.mpr ⟨hz,fun _ h => ha _ (hr h)⟩
    intro M hm
    rw [one_mul]
    exact single_payment (hL.has _ hm).2.2.2 pk ht hΓ
  norm_num at hh
  linarith only [hh,hm]
end Iris71.Geo.Echo
end
end
section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem WideData.curve (e : WideData P F) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : P ⊔ image twist P ≤ J) (he : pEquation ∈ J)
    (hz : On g s J Γ) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (h₀ : ∀ z ∈ Γ, ∀ J : Ideal R, J.IsPrime → dim J = 1 → P ≤ J → pEquation ∈ J →
      Nonconstant J 3 → atPrime g s J z → ¬Stationary J) :
    reciprocal (c.L₂ * degreeG P) * Γ.card ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J := by
  have hh (hx : (Γ.card:ℚ) ≤ 7*lineH J) :
      reciprocal (c.L₂ * degreeG P) * Γ.card ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J := by
    have hu := lineH_nn hd.le
    linarith only [hx,hu,mul_le_mul_of_nonneg_right e.allowed hu,
      mul_le_mul_of_nonneg_right (reciprocal_eighth (c.L₂*degreeG P)) (Nat.cast_nonneg (α:=ℚ) Γ.card)]
  by_cases hs : Nonconstant J 3
  · by_cases hu : Nonconstant J 0
    · exact e.line hj hd hl he hs hu hz pk ht hΓ hw
    apply hh
    rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
    · rw [h,Finset.card_empty,Nat.cast_zero]
      exact mul_nonneg (by norm_num) (lineH_nn hd.le)
    exact vertical_jet hj hd hz (constant_value72 hz hu pk ht hΓ)
      (h₀ z hz' J hj hd (sup_le_iff.mp hl).1 he hs (hz z hz'))
  exact hh (vertical hj hd he hs hz)
end Iris71.Geo.Echo
end
end

/- IrisEchoSurface -/
section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem WideData.surface (e : WideData P F) (hm : M.IsPrime) (hd : dim M = 2)
    (hl : P ⊔ image twist P ≤ M)
    (hz : On g s M Γ) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (h₀ : ∀ z ∈ Γ, ∀ J : Ideal R, J.IsPrime → dim J = 1 → P ≤ J → pEquation ∈ J →
      Nonconstant J 3 → atPrime g s J z → ¬Stationary J) :
    reciprocal (c.L₂ * degreeG P) * Γ.card ≤
      (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * (Census.p * surfaceH M + surfaceJ M) := by
  have hp := e.proper hm hl hd
  obtain ⟨L,hL⟩ := proper_cut hm hp (show dim M = 1+1 from hd)
  have he (l : List (Ideal R)) :
      (l.map (fun J => (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J)).sum =
        (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * ((l.map (fun J => mixed J [«Y»])).sum/88024) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold lineH
      ring
  apply le_trans (div_sum hL hm hd hp hz (fun z _ => pEquation_zero g s z)
    (reciprocal_nn _) (price:=fun J => (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J) ?_)
  · rw [he]
    apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one e.allowed)
    unfold surfaceH surfaceJ
    rw [←p_eq,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (graph_mixed hL hd jet_good) (by norm_num)
  intro J hj Γ' hsub h'
  obtain ⟨hJ,hj₁,hj₂,hj₃⟩ := hL.has J hj
  exact e.curve hJ hj₃ (hl.trans hj₁) hj₂ h' pk ht (hsub.trans hΓ) hw
    (fun z hz => h₀ z (hsub hz))
end Iris71.Geo.Echo
end
end
section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
open Finset
theorem wide_cross_total {C : Finset (Ideal R)}
    (has : ∀ J ∈ C, J.IsPrime ∧ P ≤ J ∧ image twist P ≤ J ∧ dim J = 1)
    (hN : (∑ J ∈ C, lineN J) ≤ degreeG P * degreeJ P / Link.c θ)
    (hR : (∑ J ∈ C, lineR J) ≤ degreeG P * degreeJ P / Link.c θ)
    (hY : (∑ J ∈ C, mixed J [«Y»]) ≤ 88024*degreeJ P*degreeJ P / Link.c θ)
    (hg : degreeG P ≤ 910) (hj : degreeG P * degreeJ P ≤ 668*(142*(1460-668/2))) (hr : 0 ≤ degreeJ P)
    (g : Decoders) (s : K) (Γ : Finset K) :
    (∑ J ∈ C, ((taken g s Γ J).card:ℚ)) ≤
      (Census.p+1)*degreeG P * degreeJ P / Link.c θ + 7*degreeJ P^2 / Link.c θ := by
  have h₀ : degreeG P * degreeJ P / Link.c θ < Census.p := by
    have hu := hj
    norm_num [Link.c,θ,Census.p]
    linarith only [hu]
  have h (J : Ideal R) (h : J ∈ C) : ((taken g s Γ J).card:ℚ) ≤
      Census.p*lineN J+lineR J + 7*lineH J := by
    obtain ⟨hp,_,_,hd⟩ := has J h
    exact cross hp hd ((single_le_sum (f:=lineR)
      (fun j h' => opposite_nn (has j h').2.2.2) h).trans_lt (hR.trans_lt h₀))
      (taken_on g s Γ J)
  apply (sum_le_sum h).trans
  simp only [sum_add_distrib,←mul_sum,lineH,←sum_div]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hN
    (show 0 ≤ Census.p by norm_num [Census.p])) hR)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hY
      (show (0:ℚ) ≤ 88024 by norm_num)) (show (0:ℚ) ≤ 7 by norm_num))).trans
  exact le_of_eq (by ring)
theorem WideData.sheet_total {U : Finset (Ideal R)} (e : WideData P F)
    (b : Ledger P (image twist P) a U)
    (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (h₀ : ∀ z ∈ Γ, ∀ J : Ideal R, J.IsPrime → dim J = 1 → P ≤ J → pEquation ∈ J →
      Nonconstant J 3 → atPrime g s J z → ¬Stationary J) :
    reciprocal (c.L₂ * degreeG P) * (∑ M ∈ U, ((taken g s Γ M).card:ℚ)) ≤
      (Census.p+1)*degreeG P*(Plane.fee θ (planeX F) (planeY F))*a / Plane.a θ := by
  rw [mul_sum]
  have h (M : Ideal R) (hm : M ∈ U) :
      reciprocal (c.L₂ * degreeG P) * (taken g s Γ M).card ≤
        (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * (Census.p * surfaceH M + surfaceJ M) := by
    obtain ⟨hM,h₁,h₂⟩ := b.has M hm
    exact e.surface hM h₂ h₁ (taken_on g s Γ M) pk ht ((taken_sub ..).trans hΓ) hw
      (fun z hz => h₀ z (taken_sub _ _ _ _ hz))
  apply (sum_le_sum h).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum]
  have h' := add_le_add (mul_le_mul_of_nonneg_left b.left
    (show 0 ≤ Census.p by norm_num [Census.p])) b.right
  apply (mul_le_mul_of_nonneg_left h' (zero_le_one.trans e.allowed)).trans
  exact le_of_eq (by ring)
end Iris71.Geo.Echo
end
end
section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
open Finset
open scoped Classical
theorem WideData.incidence (e : WideData P F) (hi : degreeI P = 0)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a)
    (hg : degreeG P ≤ 910) (hj : degreeG P * degreeJ P ≤ 668*(142*(1460-668/2))) (hr : 0 ≤ degreeJ P)
    (hz : On g s P Γ) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (h₀ : ∀ z ∈ Γ, ∀ J : Ideal R, J.IsPrime → dim J = 1 → P ≤ J → pEquation ∈ J →
      Nonconstant J 3 → atPrime g s J z → ¬Stationary J) :
    reciprocal (c.L₂ * degreeG P) * ((Γ.card:ℚ) -
      ((Census.p+1)*degreeG P * degreeJ P / Link.c θ + 7*degreeJ P^2 / Link.c θ)) ≤
      (Census.p+1)*degreeG P*(Plane.fee θ (planeX F) (planeY F))*a / Plane.a θ := by
  have hp := e.host
  obtain ⟨U,hU⟩ := ledger hp e.base hi j
  have hq := parent hp
  obtain ⟨C,hC,covers,hN,hR,hY⟩ := Pairing.incidence hp hq hi ((degree_j hp.size).trans hi)
  rw [degree_i hp.size] at hN hY
  rw [degree_g hp.size] at hR
  have hd := wide_cross_total hC hN hR hY hg hj hr g s Γ
  apply le_trans _ (e.sheet_total hU pk ht hΓ hw h₀)
  apply mul_le_mul_of_nonneg_left _ (reciprocal_nn _)
  have hs := samples hp e.base pk ht hΓ hz
  have hu : Γ ⊆ C.biUnion (taken g s Γ) ∪ U.biUnion (taken g s Γ) := by
    intro z hzg
    rcases covers (point g s z) (mem_zeroLocus_iff.mpr (hz z hzg))
      (mem_zeroLocus_iff.mpr (hs z hzg)) with ⟨J,hj,hj'⟩|⟨M,h₁,h₂,h₃,h₄,h₅⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨J,hj,mem_filter.mpr
        ⟨hzg,mem_zeroLocus_iff.mp hj'⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨M,hU.all M ⟨h₁,sup_le h₂ h₃,h₄⟩,
      mem_filter.mpr ⟨hzg,mem_zeroLocus_iff.mp h₅⟩⟩)
  have hcard : (Γ.card:ℚ) ≤ (∑ J ∈ C, ((taken g s Γ J).card:ℚ)) +
      (∑ M ∈ U, ((taken g s Γ M).card:ℚ)) := by
    exact_mod_cast (card_le_card hu).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  linarith only [hd,hcard]
theorem WideData.charge (e : WideData P F) (hi : degreeI P = 0)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a)
    (hg : degreeG P ≤ 910) (hj : degreeG P * degreeJ P ≤ 668*(142*(1460-668/2))) (hr : 0 ≤ degreeJ P)
    (hz : On g s P Γ) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ) :
    reciprocal (c.L₂ * degreeG P) * ((Γ.card:ℚ) - (planeX F:ℚ)^2 -
      ((Census.p+1)*degreeG P * degreeJ P / Link.c θ + 7*degreeJ P^2 / Link.c θ)) ≤
      (Census.p+1)*degreeG P*(Plane.fee θ (planeX F) (planeY F))*a / Plane.a θ := by
  let Λ := Echo.excluded P g s Γ
  have hs : Γ \ Λ ⊆ Γ := sdiff_subset
  apply le_trans _ (e.incidence hi j hg hj hr (fun z hx => hz z (hs hx)) pk ht (hs.trans hΓ) hw ?_)
  · apply mul_le_mul_of_nonneg_left _ (reciprocal_nn _)
    refine sub_le_sub ?_ le_rfl
    have hh : (Γ.card:ℚ) ≤ ((Γ \ Λ).card:ℚ)+Λ.card := by
      exact_mod_cast (card_le_card (show Γ ⊆ (Γ \ Λ) ∪ Λ by
        intro z hz; by_cases hu : z ∈ Λ <;> simp [hu,hz])).trans (card_union_le _ _)
    exact sub_le_iff_le_add.mpr (hh.trans (add_le_add_right (e.excluded pk ht hΓ) _))
  intro z hz J hj hd hl he hn hu hst
  exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hs hz,J,hj,hd,hl,he,hn,hst,hu⟩)
end Iris71.Geo.Echo
end
end
section
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
open Module Submodule
variable {κ₀ : ℕ}
theorem Dues.billWide {r : ℚ} {c : Phase} {z : Entry} {u v : ℚ} (q : Dues κ₀ c z u v r)
    (hc : Loose72 z) (hne : 1 ≤ u) (hcap : z.N ≤ 265) (hL : c.L₂ ≤ 276686)
    (hk : κ₀ = 65894 ∨ κ₀ = 65000) : DormantBill72 κ₀ c z := by
  by_cases hG : z.G ≤ 668
  · exact q.bill hc hG hL hk
  have hwide : 668 ≤ z.G := le_of_not_ge hG
  let L := (Census.p+1)*z.G*z.reverse72/Link.c θ
  let M := max 0 (z.N*Census.scale - L)
  have hm : 0 ≤ M := le_max_left _ _
  have hr := hc.R_nn
  have hg := hc.degree
  have hh := Census.p_pos
  have ha := Link.c_pos Dual.slope
  have h₀ : 0 ≤ L := by unfold L; positivity
  have hv := q.static
  have hu := q.order
  have hc' : 0 ≤ Tuned.staticCoeff72 κ₀ := by unfold Tuned.staticCoeff72 V; positivity
  have h₂ : M*reciprocal (c.L₂*z.G) ≤ (Census.p+1)*z.G^2*u/Plane.a θ := by
    have hp := Dual.slope.ap
    rw [mul_comm]
    rcases le_total (z.N*Census.scale-L) 0 with he|he
    · rw [show M = 0 from max_eq_left he,mul_zero]
      positivity
    rw [show M = _ from max_eq_right he]
    apply q.incidence.trans
    rw [sq,←mul_assoc (Census.p+1)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q.rate (by positivity)) hu) hp.le
  -- Keep the linear term when bounding the residual payment.
  have h₁ : M ≤ 650/651 * Tuned.staticCoeff72 κ₀*v^3 := by
    apply max_le (by positivity)
    rcases lt_or_ge v 11 with hv'|hv'
    · have ht : 16/10000*Census.scale ≤ 650/651*Tuned.staticCoeff72 κ₀ := by
        rcases hk with rfl|rfl <;> norm_num [Census.scale,Tuned.staticCoeff72,V]
      linarith only [mul_le_mul_of_nonneg_right (q.trimmed hv') Census.scale_pos.le,
        mul_le_mul_of_nonneg_right ht (pow_nonneg hv 3),h₀]
    have large : (Census.p+1)*668*v/Link.c θ ≤ L := by
      unfold L
      rw [q.product]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hwide (by positivity))
          (le_mul_of_one_le_left hv hne) hv (by positivity)) ha.le
    have saving : z.N*Census.scale ≤ 651*L := by
      rcases le_total 16 v with hv16|hv16
      · norm_num [Census.p,Link.c,θ,Census.scale] at large ⊢
        linarith only [hcap,hv16,large]
      have ht := q.cubic.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hv16 3) hc')
      rcases hk with rfl|rfl <;>
        norm_num [Census.p,Link.c,θ,Tuned.staticCoeff72,V] at large ht <;>
        linarith only [large,ht,hv']
    linarith only [saving,q.cubic]
  refine ⟨M,hm,?_,?_⟩
  · rw [show (Census.p+1)*z.reverse72*z.G/Link.c θ = L from by unfold L;ring]
    exact (sub_le_iff_le_add'.mp (le_max_right _ _))
  have h₃ := mul_le_mul h₁
    (pow_le_pow_left₀ (mul_nonneg hm (reciprocal_nn _)) h₂ 3)
    (pow_nonneg (mul_nonneg hm (reciprocal_nn _)) 3) (by positivity)
  rw [q.product]
  convert h₃ using 1 <;> ring
end Iris71.Geo.Echo
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {b : QuotePanel} {H : Raw}
structure Lids910 (r : Entry) (P : Ideal R) : Prop where
  full : Iris71.Geo.Classified .full P → r.G ≤ 910
  front : Iris71.Geo.Classified .front P → r.H ≤ 595
  back : Iris71.Geo.Classified .back P → r.J ≤ 595
variable (q : Live72 g w t Γ h P r)
include q

theorem narrowGraph910 (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) (v : InGraph P F H) (lid : Lids910 r P) (hy : planeY F = 1)
    (hx : planeX F ≤ 5) : False := by
  have hp : Parent P false := by simpa only [axis] using q.parent
  have hu : (planeB F:ℚ) ≤ 15907 := by
    by_cases hh : 18 ≤ planeB F
    · have hl := lid.front (p.front hy.ge (.inl ⟨hy.ge.trans p.xy,hh⟩))
      have hc := (plane_base hp hv p).trans q.first
      norm_num [Plane.a,θ,Lines.B] at hc
      linarith only [hc,hl,q.degrees.1]
    exact_mod_cast (show planeB F ≤ 15907 by omega)
  have hx' : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hx
  have hl : 2*planeX F*(planeB F:ℚ) < p7000 := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx' (by norm_num)) hu
      (Nat.cast_nonneg _) (by norm_num)).trans_lt (by norm_num [p7000])
  have hh := Pin.slice_price72 hp hv p v hy.ge hb hl q.data q.span q.subset q.cover
  have hm := Pin.pin_cap72 hp hv p v hy hx hu
  have hi := q.first
  have h₀ := q.high
  have hc := q.reserve
  norm_num [Dual.val,Dual.unit,rat] at h₀
  norm_num [Lines.B] at hi
  unfold Settlement.scale at hc
  linarith only [q.degrees.2.2.1,q.degrees.2.2.2,(p.one_le hp.size hy.ge).trans q.base,
    h₀,hi,hm,hc,hh,pow_le_pow_left₀ (Nat.cast_nonneg _) hx' 2]

theorem graphRoute910 (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) (v : InGraph P F H) (lid : Lids910 r P)
    (cfg : Numbers72 b.sheet.law) (ht : Tuning72 b.sheet.law.phase h)
    (hy : 1 ≤ planeY F) : Outlet72 b P r := by
  by_cases hx : planeX F ≤ 5 ∧ planeY F = 1
  · exact (q.narrowGraph910 axis hv p hb v lid hx.2 hx.1).elim
  have hp : Parent P false := by simpa only [axis] using q.parent
  have hg := (q.cuts hv p).2.2.2.2.2.2
  have fg : FixedGraph P :=
    ⟨F,_,_,_,d,_,_,p,(v.lift.fits p.free).polar p.xy hy,v.graph.law,v.graph.live⟩
  refine ⟨.full,p.full (by omega),by simp,ParentCase.curve (k:=13)
    ⟨axis,hv,by decide,by decide,rfl,hg,fun h => by omega,fun h => by omega,
      fun h => by omega,?_,fun h => by omega,fun h => by omega,fun h => by omega,fun _ => fg⟩⟩
  intro _
  have hg' : 0 < r.G := lt_of_lt_of_le (by norm_num [Dual.val,Dual.unit,rat]) hg
  have hy' : 0 < b.sheet.law.tax.g₁ := by rcases cfg.tier with ⟨_,e⟩|e <;> omega
  refine ⟨hy',graphPay (r:=r) cfg hg' q.front ?_⟩
  have hl : ∃ κ₀, Accurate72 κ₀ b.sheet.law.tax.g₁ ∧ (κ₀ = 65894 ∨ κ₀ = 65000 ∧ h ≤ 1686) := by
    rcases cfg.tier with ⟨hu,hq⟩|hq
    · exact ⟨65000,.inr ⟨rfl,hq⟩,.inr ⟨rfl,by have hu := ht.value;unfold jetCeiling71 at hu;split_ifs at hu <;> omega⟩⟩
    exact ⟨65894,.inl ⟨rfl,hq⟩,.inl rfl⟩
  obtain ⟨κ₀,t₀,hf⟩ := hl
  have hx₀ : planeX F < p7000 := by
    exact_mod_cast ((q.cuts hv p).1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < p7000 by norm_num [p7000])
  obtain ⟨hi,hu,_,_,he⟩ := q.headroom axis hv p hb
  have hh := graph_count72 t₀ hf hx₀ hp hv p hy hb v.graph v.lift hi hu q.data q.span q.subset q.cover
  rw [(q.ordinary axis).1] at hh
  rw [←(q.ordinary axis).2.1]
  linarith only [hh,he]
end Iris71.Certificate.Corridor.Section.Live72
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {b : QuotePanel} {H : Raw}
variable (q : Live72 g w t Γ h P r)
include q
open Echo Iris71.Height

theorem echoDues910 (axis : isAxis P = false) (total : 264940000000000000 = t.card)
    (e : Echo.WideData P F) (v : InGraph P F H) (hg : r.G ≤ 910) (hj800 : r.J ≤ 800)
    {c : Tariff} (ht : Tuning72 c.phase h) (cfg : Numbers72 c)
    {κ₀ : ℕ} (hf : κ₀ = 65894 ∨ κ₀ = 65000 ∧ h ≤ 1686) :
    ∃ i j, 1 ≤ i ∧ Echo.Dues κ₀ c.phase r i j (Plane.fee θ (planeX F) (planeY F)) := by
  have hi : degreeI P = 0 := by
    have h₀ := e.law.linked_ratio e.host
    rw [e.second,Nat.cast_zero,zero_mul] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt e.first))
  have hr : 0 < degreeJ P := (mul_pos (show 0 < 2*θ-θ^2 by norm_num [θ])
    (mul_pos (show (0:ℚ) < (↑(1:ℕ):ℚ) by norm_num)
      (show (0:ℚ) < planeA F by exact_mod_cast e.first))).trans_le (e.law.lowerJ e.host.prime e.host.size e.plane)
  have hu := q.second
  norm_num [Lines.A] at hu
  have hm : degreeJ P ≤ 142*r.J := by linarith only [hu,q.degrees.1,q.degrees.2.2.2]
  have hj : degreeJ P ≤ 247000 := by linarith only [hm,q.right]
  obtain ⟨f,i,j,A,k,he⟩ := graph_jet_exists e.host v.graph
  have hs : 0 ≤ staticFee slots (fromJet f) := area_pos ..
  have h₁ : 1 ≤ j := by
    by_contra! h'
    rw [k.degreeJ_eq,show j = 0 by omega,Nat.cast_zero,zero_mul] at hr
    exact lt_irrefl _ hr
  have h₂ : staticFee slots (fromJet f) ≤ 247000 := by
    rw [k.degreeJ_eq] at hj
    exact (le_mul_of_one_le_left hs (show 1 ≤ (j:ℚ) by exact_mod_cast h₁)).trans hj
  have hl : degreeJ P = r.reverse72 := (q.ordinary axis).2.2
  refine ⟨j,_,by exact_mod_cast h₁,e.price.trans (q.ordinary axis).1.le,hs,Nat.cast_nonneg _,hl.symm.trans k.degreeJ_eq,?_,?_,?_⟩
  · exact q.count.trans (Tuned.large_static72 hf e.host k he (last_second k e.law e.first) h₂
      q.data q.span.high q.subset q.cover)
  · intro hsmall
    have h₀ := Tuned.static_tuned q.data total q.span k.prime (fixed_jet _) hsmall q.subset
      (fun z hz => q.cover z hz _ k.mem)
    have hb : Tuned.trimRate 84286 ≤ 16/10000 * Census.scale := by
      norm_num [Tuned.trimRate,V,Census.scale]
    have h₁ := (q.count.trans h₀).trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hs 3))
    apply le_of_mul_le_mul_right _ Census.scale_pos
    rw [mul_right_comm (16/10000:ℚ)]
    exact h₁
  have hjg : degreeG P * degreeJ P ≤ 668*(142*(1460-668/2)) := by
    have hu' : degreeJ P ≤ 142*(800-r.G/2) := by
      linarith only [hu,hj800,q.back]
    rw [(q.ordinary axis).1]
    nlinarith only [mul_le_mul_of_nonneg_left hu' q.degrees.1,sq_nonneg (r.G-800)]
  have ha := e.charge hi k ((q.ordinary axis).1.le.trans hg) hjg hr.le q.cover q.data ht q.subset cfg.weight
  rw [(q.ordinary axis).1,hl] at ha
  apply le_trans _ ha
  apply mul_le_mul_of_nonneg_left _ (reciprocal_nn _)
  have hx : (planeX F:ℚ) ≤ 61/20*r.G := by
    have h := e.price.trans q.base
    norm_num [Plane.fee,θ] at h
    linarith only [h,Nat.cast_nonneg (α:=ℚ) (planeY F),q.degrees.1]
  have hx' := mul_le_mul hx (hx.trans (mul_le_mul_of_nonneg_left hg (by norm_num)))
    (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.1)
  have hj' := mul_le_mul hm hj hr.le (hr.le.trans hm)
  rw [hl] at hj'
  have hres := q.reserve
  norm_num [Link.c,θ,Settlement.scale,Census.scale] at hres ⊢
  linarith only [hx',hj',hres,q.front,q.degrees.2.2.1,q.degrees.2.2.2]
end Iris71.Certificate.Corridor.Section.Live72
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {b : QuotePanel} {H : Raw}
variable (q : Live72 g w t Γ h P r)
include q

theorem echoRoute910 (axis : isAxis P = false) (total : 264940000000000000 = t.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (ha : 1 ≤ planeA F)
    (hb : planeB F = 0) (hy : 1 ≤ planeY F) (v : InGraph P F H) (lid : Lids910 r P)
    (cfg : Numbers72 b.sheet.law) (ht : Tuning72 b.sheet.law.phase h)
    (hj800 : r.J ≤ 800) (hl2 : b.sheet.law.phase.L₂ ≤ 267816) (hcount : r.N ≤ 265) :
    Outlet72 b P r := by
  have hp : Parent P false := by simpa only [axis] using q.parent
  obtain rfl := Pin.graph_one hp p v hy
  have hl : ∃ κ₀, SleepFee72 κ₀ b.sheet.law.tax.d₂ ∧ (κ₀ = 65894 ∨ κ₀ = 65000 ∧ h ≤ 1686) := by
    rcases cfg.quiet with ⟨hu,hq⟩|hq
    · exact ⟨65000,.inr ⟨rfl,hq⟩,.inr ⟨rfl,by have hu := ht.value;unfold jetCeiling71 at hu;split_ifs at hu <;> omega⟩⟩
    exact ⟨65894,.inl ⟨rfl,hq⟩,.inl rfl⟩
  obtain ⟨κ₀,t₀,hf⟩ := hl
  have sn (hn : ¬ Iris71.Geo.Classified .full P) : planeY F = 1 ∧ planeX F ≤ 5 := by
    by_contra hx
    exact hn (p.full (by omega))
  have small (hn : ¬ Iris71.Geo.Classified .full P) : r.G ≤ 3 :=
    (q.ordinary axis).1.symm.le.trans (Pin.G_cap hp p v (sn hn).1 (sn hn).2)
  have hg : r.G ≤ 910 := by
    by_cases hh : Iris71.Geo.Classified .full P
    · exact lid.full hh
    exact (small hh).trans (by norm_num)
  have hx : (planeX F:ℚ) ≤ 2800 := by
    have ht := (p.fee_le hp.size).trans q.base
    norm_num [Plane.fee,θ] at ht
    linarith only [hg,ht,Nat.cast_nonneg (α:=ℚ) (planeY F)]
  have hu := q.second
  norm_num [Lines.A] at hu
  have hj : degreeJ P ≤ 114000 := by linarith only [hu,q.degrees.1,hj800]
  have e : Echo.WideData P F := ⟨hp,Echo.base_dim hp p v hb,hv,p,ha,hb,hy,by exact_mod_cast hx,
    (mul_le_mul hx hj (by rw [(q.ordinary axis).2.2];exact mul_nonneg (by norm_num [Lines.A]) (sub_nonneg.mpr q.back)) (by norm_num)).trans (by norm_num)⟩
  obtain ⟨i,j,hone,hh⟩ := q.echoDues910 axis total e v hg hj800 ht cfg hf
  have loose : Loose72 r := ⟨q.degrees.1,(mul_nonneg (Dual.val_nn _) q.degrees.2.2.1).trans q.high.le,q.back⟩
  by_cases hf' : Iris71.Geo.Classified .full P
  · have fg : FixedGraph P :=
      ⟨F,_,_,_,1,_,_,p,(v.lift.fits p.free).polar p.xy hy,v.graph.law,v.graph.live⟩
    exact ⟨.full,hf',by simp,ParentCase.curve (k:=14)
      ⟨axis,hv,by decide,by decide,rfl,(q.cuts hv p).2.2.2.2.2.2,fun h => by omega,fun h => by omega,
        fun h => by omega,fun h => by omega,fun _ => (hh.billWide loose hone hcount cfg.limit (hf.imp_right And.left)).price loose t₀ cfg.linear,
        fun h => by omega,fun h => by omega,fun _ => fg⟩⟩
  exfalso
  refine (not_lt_of_ge (hh.low loose cfg.limit (e.one.trans (q.ordinary axis).1.le) (small hf') ?_)) q.wide
  have hx' : (planeX F:ℚ) ≤ 5 := by exact_mod_cast (sn hf').2
  norm_num [Plane.fee,θ,(sn hf').1]
  linarith only [hx']

theorem ordinaryRoute910 (axis : isAxis P = false) (total : 264940000000000000 = t.card)
    (lid : Lids910 r P) (cfg : Numbers72 b.sheet.law) (ht : Tuning72 b.sheet.law.phase h)
    (hj800 : r.J ≤ 800) (hl2 : b.sheet.law.phase.L₂ ≤ 267816) (hcount : r.N ≤ 265) :
    Outlet72 b P r := by
  obtain ⟨hv,F,d,p⟩ := q.plane
  have hc := q.cuts hv p
  have hp : Parent P false := by simpa only [axis] using q.parent
  have hx₀ : planeX F < p7000 := by
    exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < p7000 by norm_num [p7000])
  have br := p.branch hp.prime (p.xy.trans_lt hx₀)
  by_cases hb : 1 ≤ planeB F
  · by_cases hy : 0 < planeY F
    · rcases br with hn|⟨H,v⟩
      · exact q.generalRoute axis hv p hb hn cfg ht
      exact q.graphRoute910 axis hv p hb v lid cfg ht hy
    exact q.generalRoute axis hv p hb (fun hn => (hy hn).elim) cfg ht
  have hz : planeB F = 0 := by omega
  obtain ⟨ha,hy⟩ := hc.2.2.2.1.resolve_left hb
  rcases br with hn|⟨H,v⟩
  · exfalso
    by_cases hg : r.G ≤ 910
    · exact q.reverseSmall910auto axis hv p ha hz hy hn cfg ht hg
    have hw : planeY F = 1 ∧ planeX F ≤ 5 := by
      by_contra h'
      exact hg ((lid.full (p.full (by omega))))
    exact q.narrowDormant hv p ha hz hw.1 hw.2 ((le_of_not_ge hg).trans' (by norm_num))
  exact q.echoRoute910 axis total hv p ha hz hy v lid cfg ht hj800 hl2 hcount
end Iris71.Certificate.Corridor.Section.Live72
end
end
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {b : QuotePanel} {H : Raw}
variable (q : Live72 g w t Γ h P r)
include q

private theorem zeroSecond (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (ha : 1 ≤ planeA F) (hb : planeB F = 0)
    (hy : planeY F = 1) (hx : planeX F ≤ 6) (v : InGraph P F H) : r.H ≤ 35 := by
  have hp : Parent P false := by simpa only [axis] using q.parent
  have hi : degreeI P = 0 := by
    have h₀ := p.linked_ratio hp
    rw [hb,Nat.cast_zero,zero_mul] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha))
  have hg : degreeG P ≤ 4 := by
    have h₁ := p.invariant_price hp.prime hp.size hp.seeds
      ((v.lift.fits p.free).polar p.xy hy.ge) v.graph.law v.graph.live
    have hd := p.degree_one hp.prime hp.size ((v.lift.fits p.free).polar p.xy hy.ge) v.graph.law v.graph.live
    have hx' : (planeX F:ℚ) ≤ 6 := by exact_mod_cast hx
    rw [p.exactG hp.size]
    norm_num [Plane.curveFee,Plane.fee,Plane.area,θ,hy,hd] at h₁ ⊢
    linarith only [h₁,hx']
  have hf := (q.ordinary axis).2.1
  norm_num [Lines.B] at hf
  linarith only [hi,hg,hf,(q.ordinary axis).1]

/-- Keep the fifth-degree probe on the weak route. On the other routes
    expose the height cap before the change of grade. -/
theorem poolRoute910 (axis : isAxis P = false) (total : 264940000000000000 = t.card)
    (lid : Lids910 r P) (cfg : Numbers72 b.sheet.law) (ht : Tuning72 b.sheet.law.phase h)
    (hj800 : r.J ≤ 800) (hl2 : b.sheet.law.phase.L₂ ≤ 267816) (hcount : r.N ≤ 265) :
    ∃ v : Family, Admissible72 v P ∧ (v = .back → Iris71.Geo.Classified .back P) ∧
      ParentCase b (WithGrade r v) P ∧
      (PoolCap P r.H → (v = .front → r.H ≤ 98) ∧ (v = .full → r.H ≤ 35)) := by
  obtain ⟨v,hv,hb,cert⟩ := q.ordinaryRoute910 axis total lid cfg ht hj800 hl2 hcount
  by_cases ok : PoolCap P r.H → (v = .front → r.H ≤ 98) ∧ (v = .full → r.H ≤ 35)
  · exact ⟨v,hv,hb,cert,ok⟩
  have high : 35 < r.H := lt_of_not_ge (fun hz => ok (fun _ => ⟨fun _ => by linarith,fun _ => hz⟩))
  have cap : PoolCap P r.H := by by_contra h₀; exact ok (fun h₁ => (h₀ h₁).elim)
  obtain ⟨hd,F,d,p⟩ := q.plane
  obtain ⟨hy,hx,_,_,pos⟩ := q.escapeShape hd p (cap.resolve_left high.not_ge)
  have hp : Parent P false := by simpa only [axis] using q.parent
  have br := p.branch hp.prime (p.xy.trans_lt (hx.trans_lt (by decide)))
  have hc := q.cuts hd p
  by_cases hbp : 1 ≤ planeB F
  · have hn : ParentProbe P F := br.resolve_right (by
      rintro ⟨_,j⟩
      exact q.narrowGraph910 axis hd p hbp j lid hy (pos hbp))
    by_cases hx' : planeX F ≤ 4
    · exfalso
      apply ok
      refine fun _ => ⟨fun _ => q.smallPlane hd p hx' hbp cap,?_⟩
      intro he
      subst v
      rcases (show Iris71.Geo.Classified .full P from hv) with he|⟨f,e,pe,hf⟩
      · contradiction
      have h₀ : topRate ≤ intrinsic f := hf
      have h₁ := h₀.trans (intrinsic_dvd ((pe.test F p.free).mp p.mem) p.prime.ne_zero)
      have h₂ : (planeX F:ℚ) ≤ 4 := by exact_mod_cast hx'
      rw [p.intrinsic_eq,hy,topRate,Dual.V] at h₁
      linarith only [h₁,h₂]
    obtain ⟨_,c⟩ := q.trial axis hd p hbp hn cfg ht
    have h₀ := (mul_nonneg (Dual.val_nn _) q.degrees.2.2.1).trans q.high.le
    refine ⟨.weak,⟨F,d,p,hy.ge,by omega,hbp⟩,by simp,ParentCase.curve (k:=10)
      ⟨axis,hd,by decide,by decide,rfl,hc.2.2.2.2.2.2,?_,fun h => by omega,
        fun h => by omega,fun h => by omega,fun h => by omega,
        fun _ => ⟨F,d,p,hn,hy,hx⟩,fun h => by omega,fun h => by omega⟩,by simp⟩
    exact fun _ _ hl => cfg.low_bound_5 h₀ q.front (c.cut_5 (pos hbp) hy) hl
  have hb' : planeB F = 0 := by omega
  obtain ⟨ha,_⟩ := hc.2.2.2.1.resolve_left hbp
  exfalso
  rcases br with hn|⟨H,j⟩
  · by_cases hg : r.G ≤ 910
    · exact q.reverseSmall910auto axis hd p ha hb' hy.ge hn cfg ht hg
    have hw : planeX F ≤ 5 := by
      by_contra h'
      exact hg ((lid.full (p.full (by omega))))
    exact q.narrowDormant hd p ha hb' hy hw ((le_of_not_ge hg).trans' (by norm_num))
  exact high.not_ge (q.zeroSecond axis hd p ha hb' hy hx j)
end Iris71.Certificate.Corridor.Section.Live72
end
