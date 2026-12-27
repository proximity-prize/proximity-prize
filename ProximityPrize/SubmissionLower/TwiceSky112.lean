import ProximityPrize.SubmissionLower.TwiceSky108
import ProximityPrize.SubmissionLower.TwiceSky059
set_option linter.all false
set_option Elab.async false

namespace Twice
section Sky112Proof
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzTinyReady -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71
open Iris71.Geo Iris71.Geo.Radial
open MvPolynomial
theorem tiny_small {d y : ℕ} (h : 0 < tinyFee d y) : Pressure.Tiny.Small d y := by
  unfold Pressure.Tiny.Small
  unfold tinyFee at h
  split at h <;> omega
theorem tinyLinear : Iris71.Geo.Radial.TinyLinear := by
  intro P c z E F H g s Γ t h ι κ I D sh cv host _ _ q b _ hb ha _ hp
  obtain ⟨G,l⟩ := Slope.represent b.lift b.proportional q host.labels
  obtain ⟨_,_,_,_,_,u,_⟩ := host.packet.input host.tuning.low host.tuning.high
  have hs : Pressure.Tiny.Small (jetDegree G) (degreeOf 1 G) := by
    rw [l.width,l.slope];exact tiny_small hp
  have hc := Pressure.Tiny.direct Iris71.Line.line_law u host.sample l.irred hs
    (l.first.trans_le ha) hb l.second.le l.samples
  rw [l.slope] at hc
  exact hc
end Quartz71
end
end Sky112Proof

section
set_option autoImplicit false
/- AtlasAssembly71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open ProximityPrize.Benchmark
open Iris71.Dual.Data Iris71.Certificate.Data
def FirstParents : Prop :=
  ∀ {g w Γ h}, Packet g w Γ h → Tuning Dual.first h →
    ParentPrices Dual.first catalog880 Dual.E₁ g w Γ h
def SecondParents : Prop :=
  ∀ {g w Γ h}, Packet g w Γ h → Tuning Dual.second h → 1515 ≤ h →
    ParentPrices Dual.second catalog1080 Dual.E₂ g w Γ h
theorem finish (l : FirstParents) (l' : SecondParents) :
    GoalPacket7101.ExcludeHill 250500000000000000 980 5433 := by
  refine DivisorBox.high ?_ ?_ Quill.slender close880 closeBase
  · intro g w Γ h pk ht _
    exact ⟨Ruling.static_first pk ht,l pk ht⟩
  intro g w Γ h pk ht hm
  exact ⟨Ruling.static_second pk ht,l' pk ht (hm.resolve_left (by decide))⟩
end Iris71.Geo
end

/- AtlasProof71 -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace Iris71.Geo
open ProximityPrize.Benchmark
open Iris71.Dual.Data
open Radial
theorem claim (l : book880.Valid 980 1514) (u : book1080.Valid 1515 5433)
    (tn : TinyLinear) : GoalPacket7101.ExcludeHill 250500000000000000 980 5433 := by
  apply finish
  · intro g w Γ h _ ht
    have hu : h ≤ 1514 := by
      have hm := ht.value
      change 9920+h ≤ 11434 at hm
      omega
    intro P axis z Γ' ι κ I D sh cv q hd
    exact parents (A₀:=catalog880) (.inl ⟨rfl,rfl⟩) ht.low hu (first_vote l) radial_value Quartz71.quarticPrice tn q hd
  intro g w Γ h _ ht hm
  intro P axis z Γ' ι κ I D sh cv q hd
  exact parents (A₀:=catalog1080) (.inr ⟨rfl,rfl⟩) hm ht.high (second_vote u) radial_value Quartz71.quarticPrice tn q hd
end Iris71.Geo
end

/- AtlasBook71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
namespace Iris71.Geo
open ProximityPrize.Benchmark
theorem claim_of_tiny (tn : Radial.TinyLinear) : GoalPacket7101.ExcludeHill 250500000000000000 980 5433 :=
  claim Radial.book880_valid Radial.book1080_valid tn
end Iris71.Geo
end

theorem Iris71.Geo.high891 : GoalPacket7101.ExcludeHill 250500000000000000 980 5433 :=
  Iris71.Geo.claim_of_tiny Quartz71.tinyLinear

theorem Iris71.Geo.high7101 : GoalPacket7101.ExcludeHill 250500000000000000 980 5433 := by
  intro r g t B V F a w h hn hm hl hu hlift
  exact Iris71.Geo.high891 h hn hm (by omega) hu hlift
end
end Twice
