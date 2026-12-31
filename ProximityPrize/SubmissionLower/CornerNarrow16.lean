import ProximityPrize.SubmissionLower.CornerPanel7117
import ProximityPrize.SubmissionLower.CornerWindow16
import ProximityPrize.SubmissionLower.RevisedClosing
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71 Iris71.Geo Iris71.Certificate.Corridor
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m nh : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module

namespace View
def CornerPickedNarrow (g : Decoders) (w : K) (t : Finset K) (c : ℕ) :=
  ∃ (N : Net Ω (Fin 5)) (rows : Layers (Dual.val 11130545)) (i j : Bin),
    Selection N (c*14977) (c*1000) (14977/1000:ℚ) rows 3000000 (cb0::cornerLane) i j ∧
    (Settlement.mkFrame 11130545 14977 i j).safeFor (tightCorner i) (Settlement.cornerCost i) ∧
    CornerBands i rows ∧
    NarrowWhen (tightCorner i) N (c*1000) j ∧
    ∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0

theorem selectCornerNarrow (r : View peakCorner16 h m nh) (u : peakCorner16.Works g w t h (bill h m) nh U) :
    CornerPickedNarrow g w t (peakCorner16.cost h) := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := boundsCorner (r.meter u)
    ⟨g,w,t,peakCorner16.cost h*peakCorner16.slope,limits,
      (by change 2*(3*(h-0)*1000) ≤ 3*(h-0)*14977;omega),fun _ _ => Iff.rfl⟩ (G:=(peakCorner16.cost h*peakCorner16.slope))
    (by change 3*(h-0)*14977 ≤ 1000*(47*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl.located,hb⟩,
    Settlement.tierSafe hl.track hl.located.adjacent,
    hl.band,hl.narrow,fun _ hz => r.sample hz⟩
theorem selectTopNarrow (r : Flex.View Flex.ridgeCorner16 h m nh) (u : Flex.ridgeCorner16.Works g w t h (Flex.bill h m) nh U) :
    CornerPickedNarrow g w t (Flex.ridgeCorner16.cost h) := by
  have hx := r.read u
  have met := r.meter u
  have hp := met.pos
  change 0 < 3*h at hp
  have normal : Meter (r.net g w t) h 1000 (M:=11130545) (r.rowsOf u) :=
    ⟨by omega,met.step,met.scale,met.box,met.ceiling,met.rank⟩
  obtain ⟨i,j,hl,hb⟩ := boundsCorner normal
    ⟨g,w,t,Flex.ridgeCorner16.cost h*Flex.ridgeCorner16.slope,limits,
      (by change 2*(3*h*1000) ≤ 3*h*14977;omega),fun _ _ => Iff.rfl⟩ (G:=(Flex.ridgeCorner16.cost h*Flex.ridgeCorner16.slope))
    (by change 3*h*14977 ≤ 1000*(47*h);omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl.located,hb⟩,
    Settlement.tierSafe hl.track hl.located.adjacent,
    hl.band,hl.narrow,fun _ hz => r.sample hz⟩
end View
end Atlas71.Physical.Mixed.Numeric
end
