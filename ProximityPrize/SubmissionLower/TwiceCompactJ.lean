import ProximityPrize.SubmissionLower.TwiceJointMotion
set_option Elab.async false
set_option linter.all false

namespace Twice
set_option autoImplicit false
namespace Iris71.Motion

/-- The bound for the other pane also applies when the two residuals
coincide, since the extra factor reduces to one. -/
theorem Linked.asRight {ι κ : Type*} {F : Motion} {m t₀ s b Q : ℚ}
    {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
    (h : F.Linked κ 4 L I weight t N t₀ s b Q) :
    F.Linked κ 5 L I weight t N t₀ s b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro J hJ hp i hi hR
  obtain ⟨P,U,hP,hs,ha,hl⟩ := h.layer J hJ hp i hi hR
  cases ha with
  | left =>
    refine ⟨P,P.toResidual3,hP,hs,.right P ?_,hl⟩
    simpa using P.rank₄

end Iris71.Motion
end Twice
