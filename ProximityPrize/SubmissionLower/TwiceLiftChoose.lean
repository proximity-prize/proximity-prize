import ProximityPrize.SubmissionLower.LiftPrereq
import ProximityPrize.SubmissionLower.TwiceSky050
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Lift
open _root_.Atlas71.Lift
open _root_.Twice.Atlas71 Atlas71.Multi Iris71.Geo Koala73.Geometry
open _root_.Twice.Atlas71.Physical (marks5 loadWeights)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)

theorem chooseLift {g : Decoders} {w : K} {t : Finset K} {h : ℕ}
    (pk : Packet g w t h) (lo : 3 ≤ h) (hi : h ≤ 5433) (m : ℕ) (hm : m ≤ h) :
    HasLift g w t h (47294+h-2*m) (3*h) ∨ HasLift g w t h (47294+h) (2*h+m) := by
  obtain ⟨r,B,V,F,a,c,_,he,_⟩ := pk
  obtain ⟨D,hc,hn,hr,hs⟩ := lift_charts c (by omega : h ≤ B.natDegree) m
  rcases hs with hs | hs
  · exact Or.inl ⟨by omega,by omega,D,hc,hn,hr,h-m,by omega,hs⟩
  · exact Or.inr ⟨by omega,by omega,D,hc,hn,hr,h,by omega,hs⟩

def liftLayers (g : Decoders) (w : K) (t : Finset K) (h A B i τ C : ℕ) : System :=
  sections slots ![A-1,B-1] (marks5 g w t) (loadWeights τ C) (i+1)

end Atlas71.Lift
end
end Twice
