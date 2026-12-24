-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Shore003

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasTarget71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Koala71.Slices
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit
open scoped Classical
theorem claim_given_high (h : GoalPacket71.High) :
    ProtocolClaim 7100 143 448 := by
  apply Koala71.Protocol.claim_of_mere_cap
  intro u s hs
  by_contra! big
  obtain ⟨f,hf⟩ := family_of_marks u s hs
  obtain ⟨r,g,t,B,V,F,a,w,H,nt,hm⟩ := mere_chord_large71 hf big
  have lo := Moss71.floor H.toPacket (by omega) hm
  have hi := H.dobby_tight71 nt hm
  exact GoalPacket71.exclude_large (GoalPacket71.split (b:=880) Aster71.positive h)
    H nt hm (by omega) (by omega)
end Koala71.Slices
end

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
  ∀ {g w Γ h}, Packet g w Γ h → Tuning Dual.second h → 1080 ≤ h →
    ParentPrices Dual.second catalog1080 Dual.E₂ g w Γ h
theorem finish (l : FirstParents) (l' : SecondParents) :
    ProtocolClaim 7100 143 448 := by
  apply Koala71.Slices.claim_given_high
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
theorem claim (l : book880.Valid 880 1080) (u : book1080.Valid 1080 5209)
    (tn : TinyLinear) : ProtocolClaim 7100 143 448 := by
  apply finish
  · intro g w Γ h _ ht
    have hu : h ≤ 1080 := by
      have hm := ht.value
      change 36277+h ≤ 37357 at hm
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
theorem claim_of_tiny (tn : Radial.TinyLinear) : ProtocolClaim 7100 143 448 :=
  claim Radial.book880_valid Radial.book1080_valid tn
end Iris71.Geo
end
