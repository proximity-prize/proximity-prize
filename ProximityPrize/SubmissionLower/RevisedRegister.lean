import ProximityPrize.SubmissionLower.RevisedOwners
import ProximityPrize.SubmissionLower.QuinticScene
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M : ℕ} {E : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}
namespace Regular
variable (q : Regular N C i j g w Γ Δ cut)
include q

def children : Auction.Children N C i j where
  nodes := kids Δ cut
  dim := rankKid
  hours := fun a => closeTime i N C (seating N C i a) - value 215000
  separate := fun a ha b hb => (q.kid ha).1.antichain (q.kid hb).1
  valid := fun _ ha => (q.kid ha).2.2.2
  later := by
    intro a ha
    obtain ⟨h,h₁,h₂,_⟩ := q.kid ha
    exact (seated N C i a).later h h₁ h₂
  nonneg := by
    intro a ha
    obtain ⟨h,_,h₂,_⟩ := q.kid ha
    have ht := (seated N C i a).low q.time h h₂
    exact sub_nonneg.mpr ((show value 215000 ≤ value 900000 by norm_num [value,rat]).trans ht.le)
  stop := by
    intro a _
    have hc : 215000 ≤ i.stop := by
      have ht := q.time
      norm_num [value,rat] at ht
      by_contra! hh
      have hm : (i.stop:ℚ) < 215000 := by exact_mod_cast hh
      linarith
    refine (sub_le_sub ((seated N C i a).high q.time) le_rfl).trans ?_
    unfold value rat
    rw [Nat.cast_sub hc,sub_div]

theorem node_paid (E : ℚ) :
    (∑ a ∈ kids Δ cut, firstProjection.payment E (value 170000)
      (closeTime i N C (seating N C i a)-value 215000) a (rankKid a)) =
      q.children.due firstProjection E := rfl

theorem count_bags :
    (∑ a ∈ sponsors N C i Δ cut, ((fiber Δ (home N C i cut) a).card:ℚ)) = Δ.card := by
  exact fiber_sum _ _ fun _ hv => mem_insert_of_mem (mem_image_of_mem _ hv)
end Regular
end Iris71.Certificate.Corridor.Section
end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {g : Decoders} {w : K} {t : Finset K} {h m : ℕ}
variable {N : Net Ω (Fin 5)} {rows : Layers (Dual.val (panel h m).mass)} {i j : Bin}
theorem audit_panel (h m : ℕ) (hl : 1004 ≤ h) :
    Settlement.audit (panel h m).mass (panel h m).slope
      (Settlement.price (band h m)) (Settlement.lane (band h m)) = true := by
  unfold band panel
  split_ifs
  · exact Settlement.audited0
  · exact Settlement.audited1
  · exact Settlement.audited2
  · exact Settlement.audited3
  · exact Settlement.audited4
theorem Scene.safe (s : Scene g w t h m N rows i j) :
    (Settlement.mkFrame (panel h m).mass (panel h m).slope i j).safe (Settlement.price (band h m) i) :=
  Settlement.audit.safe (audit_panel h m (by have := s.low; omega)) s.sel.located.row s.sel.located.chosen s.sel.located.adjacent
theorem Scene.assignment (s : Scene g w t h m N rows i j) :
    ∃ cut, Section.Assignment N ((panel h m).cost h*1000) (Section.gateTime j) g w t cut :=
  Section.chooseCut _ _ s.hits
end Atlas71.Physical.Mixed.Numeric
end
end
