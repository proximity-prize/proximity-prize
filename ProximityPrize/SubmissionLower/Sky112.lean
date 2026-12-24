import ProximityPrize.SubmissionLower.Sky111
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
  ∀ {g w Γ h}, Packet g w Γ h → Tuning Dual.second h → 1155 ≤ h →
    ParentPrices Dual.second catalog1080 Dual.E₂ g w Γ h
theorem finish (l : FirstParents) (l' : SecondParents) :
    GoalPacket7101.Exclude 891 5310 := by
  refine DivisorBox.high ?_ ?_ Quill.slender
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
theorem claim (l : book880.Valid 891 1154) (u : book1080.Valid 1155 5310)
    (tn : TinyLinear) : GoalPacket7101.Exclude 891 5310 := by
  apply finish
  · intro g w Γ h _ ht
    have hu : h ≤ 1154 := by
      have hm := ht.value
      change 36295+h ≤ 37449 at hm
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
set_option maxRecDepth 26000
namespace Iris71.Geo
open ProximityPrize.Benchmark
theorem claim_of_tiny (tn : Radial.TinyLinear) : GoalPacket7101.Exclude 891 5310 :=
  claim Radial.book880_valid Radial.book1080_valid tn
end Iris71.Geo
end

theorem Iris71.Geo.high891 : GoalPacket7101.Exclude 891 5310 :=
  Iris71.Geo.claim_of_tiny Quartz71.tinyLinear

theorem Iris71.Geo.high7101 : GoalPacket7101.Exclude 941 5310 := by
  intro r g t B V F a w h hn hm hl hu
  exact Iris71.Geo.high891 h hn hm (by omega) hu
