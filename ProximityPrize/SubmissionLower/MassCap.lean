import ProximityPrize.SubmissionLower.RibbonParents
import ProximityPrize.SubmissionLower.MassGuard

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Auction Iris71.Dual
open MvPolynomial (degreeOf aeval)
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable (q : Live72 g w t Γ h P r)
include q

/-- On the low planes, all active labels belong to the first slope.
    The sextic can occur only at zero second seed degree. -/
theorem escapeShape (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (he : PlaneEscape P) :
    planeY F = 1 ∧ planeX F ≤ 6 ∧ planeB F ≤ 19 ∧
      (planeX F = 4 → planeB F ≤ 7) ∧ (1 ≤ planeB F → planeX F ≤ 5) := by
  obtain ⟨B,hB,hd,hn,hmag⟩ := he
  have hh : firstProjection.rate F < 16/5 :=
    lt_of_le_of_lt (firstProjection.lens.dvd ((p.test B hd).mp hB) hn) hmag
  rw [first_new,p.intrinsic_eq,Dual.V] at hh
  have hx : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast p.xy
  have hb : (0:ℚ) ≤ planeB F := Nat.cast_nonneg _
  have hy : planeY F = 1 := by
    by_cases hy : 2 ≤ planeY F
    · have h₂ : (2:ℚ) ≤ planeY F := by exact_mod_cast hy
      linarith only [hh,hb,hx,h₂]
    by_contra hh'
    have h₀ : planeY F = 0 := by omega
    have h₂ : (137:ℚ) ≤ planeX F := by exact_mod_cast (q.cuts hv p).2.2.2.2.1 h₀
    rw [h₀] at hh
    linarith only [hh,hb,h₂]
  rw [hy,Nat.cast_one] at hh hx
  refine ⟨hy,?_,?_,?_,?_⟩
  · by_contra! hz
    have h₂ : (7:ℚ) ≤ planeX F := by exact_mod_cast (show 7 ≤ planeX F by omega)
    linarith only [hh,hb,h₂]
  · by_contra! hz
    have h₂ : (20:ℚ) ≤ planeB F := by exact_mod_cast (show 20 ≤ planeB F by omega)
    linarith only [hh,hx,h₂]
  · intro hz
    rw [hz] at hh
    have h₂ : (planeB F:ℚ) < 8 := by linarith only [hh]
    exact Nat.le_of_lt_succ (by exact_mod_cast h₂)
  intro hz
  have h₂ : (1:ℚ) ≤ planeB F := by exact_mod_cast hz
  have h₃ : (planeX F:ℚ) < 6 := by linarith only [hh,h₂]
  exact Nat.le_of_lt_succ (by exact_mod_cast h₃)

theorem lowCap (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hx : planeX F ≤ 4) (hy : planeY F = 1) (hb : 1 ≤ planeB F)
    (h₂ : planeB F ≤ 20) (h₃ : planeX F = 4 → planeB F ≤ 7) :
    r.H ≤ 98 := by
  have ha : planeA F ≤ 450000 := by
    have hd := (q.planar hv p).2.1
    exact_mod_cast (show (planeA F:ℚ) ≤ 450000 by linarith only [hd,q.right,q.degrees.1])
  have ht : Γ.card ≤ 392000*(p7000*7+450100) := by
    obtain ⟨H,l⟩ := Flow.choose_lift p.prime.ne_zero
    by_cases he : F ∣ Flow.includeRaw H
    · obtain ⟨G,j⟩ := Slope.represent l he p q.cover
      obtain ⟨u,B,V,J,a,i⟩ := q.input72
      by_cases h₁ : planeX F = 4
      · exact (i.wide_quartic q.subset j.irred (j.width.trans_le hx) (j.slope.trans hy)
          (j.first.trans_le ha) (j.second.symm ▸ hb) (j.second.trans_le (h₃ h₁)) j.samples).trans
          (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by have := j.first;omega) _))
      have hq : Quartz72.seedDegree G + 7 ≤ 42614578667 := by
        have h₄ := j.second.trans_le h₂
        have h₅ := j.first.trans_le ha
        unfold Quartz72.seedDegree Soft.Twist.p
        omega
      exact (i.general_cubic q.subset (by decide) j.irred.ne_zero
        (j.first.trans_le ha |>.trans_lt (by decide)) (j.width.trans_le (by omega))
        (j.slope.trans hy).le hq j.samples).trans (by decide)
    exact (q.dropLift p hy (hx.trans (by decide)) ha (h₂.trans (by decide)) l he).trans (by decide)
  have hh := q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr ht)
  have hh' := q.high
  norm_num [Settlement.scale,p7000,Dual.val,Dual.unit,rat] at hh hh'
  linarith only [hh,hh']

theorem smallPlane (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hx : planeX F ≤ 4) (hb : 1 ≤ planeB F) (cap : PoolCap P r.H) : r.H ≤ 98 := by
  rcases cap with ok|he
  · linarith only [ok]
  obtain ⟨hy,_,hh,hb',_⟩ := q.escapeShape hv p he
  exact q.lowCap hv p hx hy hb (by omega) hb'

theorem clearPlane (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (high : 2 ≤ planeY F ∨ 6 ≤ planeX F)
    (hb : 1 ≤ planeB F) (cap : PoolCap P r.H) : r.H ≤ 35 := by
  refine cap.resolve_right ?_
  intro he
  obtain ⟨hy,_,_,_,hh⟩ := q.escapeShape hv p he
  have := hh hb
  omega

theorem axisCap (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) (cap : PoolCap P r.H) :
    let fam := Radial.family (planeX F) (planeY F) (planeB F)
    (fam = .front → r.H ≤ 98) ∧ (fam = .full → r.H ≤ 35) := by
  dsimp only [Radial.family]
  split_ifs with h₁ h₂ h₃
  · exact ⟨by simp, fun _ => q.clearPlane hv p h₁ hb cap⟩
  · simp
  · exact ⟨fun _ => q.smallPlane hv p (by omega) hb cap,by simp⟩
  · simp

end Iris71.Certificate.Corridor.Section.Live72
end
