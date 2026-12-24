import ProximityPrize.SubmissionLower.UltraPhysicalSound
import ProximityPrize.SubmissionLower.FractionRatesExact7063
import ProximityPrize.SubmissionLower.BookRectMetricRouteIso7054

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 570000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Koala7000.IsolatedJet22J (p7000)
open scoped Classical
noncomputable section
namespace Rect
namespace Ladder
namespace Route

variable {s : Suite} {ss tt : ℕ}

structure SoundFracExact (s : Suite) (hi ss tt : ℕ) : Prop where
  base : BaseOKFrac s ss tt
  fees : RateListExact s ss tt
  main : IsoOK s.p hi s.w₃ s.marks s.surface
  col : IsoOK s.p hi s.col s.marksCol s.pillar
  windGuard : s.dmax = 0 ∨ (s.dmax < p7000 ∧ 1000 * s.windLam hi < 129 * p7000)
  big : s.W ≤ s.D
  reach : s.p.D ≤ s.D
  width : s.p.w ≤ s.W
  even : s.W = 2*(s.W/2)
  d : s.num hi*s.surface.D ≤ s.den*s.D
  w : s.num hi*s.surface.W ≤ s.den*s.W
  a : s.num hi ≤ s.den*s.p.a
  fpos : 0 < s.df
  fhi : s.df < p7000
  tpos : 0 < s.dt
  thi : s.dt < p7000
  tlim : 542000*s.dt ≤ p7000
  ample : 6*(s.dt*s.p.quad 1+p7000*s.thin) < box3 s.dt*(p7000*s.thin)
  flex : 6*(s.df*s.p.tri index 0+s.col*(2*index)) < box3 s.df*(s.col*(2*index))

def SoundFracExact.run (s : Suite) (hi ss tt : ℕ) : Bool :=
  ((((BaseOKFrac.run s ss tt &&
    RateListExact.run s ss tt) &&
    (IsoOK.run s.p hi s.w₃ s.marks s.surface &&
    (IsoOK.run s.p hi s.col s.marksCol s.pillar &&
    decide (s.dmax = 0 ∨ (s.dmax < p7000 ∧ 1000 * s.windLam hi < 129 * p7000))))) &&
    ((decide (s.W ≤ s.D) &&
    decide (s.p.D ≤ s.D)) &&
    (decide (s.p.w ≤ s.W) &&
    (decide (s.W = 2*(s.W/2)) &&
    decide (s.num hi*s.surface.D ≤ s.den*s.D))))) &&
    (((decide (s.num hi*s.surface.W ≤ s.den*s.W) &&
    decide (s.num hi ≤ s.den*s.p.a)) &&
    (decide (0 < s.df) &&
    decide (s.df < p7000))) &&
    ((decide (0 < s.dt) &&
    decide (s.dt < p7000)) &&
    (decide (542000*s.dt ≤ p7000) &&
    (decide (6*(s.dt*s.p.quad 1+p7000*s.thin) < box3 s.dt*(p7000*s.thin)) &&
    decide (6*(s.df*s.p.tri index 0+s.col*(2*index)) < box3 s.df*(s.col*(2*index))))))))

lemma SoundFracExact.ok (s : Suite) (hi ss tt : ℕ) (h : SoundFracExact.run s hi ss tt = true) : SoundFracExact s hi ss tt := by
  simp only [SoundFracExact.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨base,fees⟩,⟨main,⟨col,wg⟩⟩⟩,⟨⟨big,reach⟩,⟨width,⟨even,d⟩⟩⟩⟩,⟨⟨⟨w,a⟩,⟨fpos,fhi⟩⟩,⟨⟨tpos,thi⟩,⟨tlim,⟨ample,flex⟩⟩⟩⟩⟩ := h
  exact ⟨BaseOKFrac.ok _ _ _ base,RateListExact.ok _ _ _ fees,IsoOK.ok _ _ _ _ _ main,IsoOK.ok _ _ _ _ _ col,wg,big,reach,width,even,d,w,a,fpos,fhi,tpos,thi,tlim,ample,flex⟩


end Route
end Ladder
end Rect
end
end Koala7054
