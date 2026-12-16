import ProximityPrize.SubmissionLower.TopTrade
import ProximityPrize.SubmissionLower.TopReplace

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 24
set_option backward.isDefEq.respectTransparency false

namespace Research6966.TopSlope
open Polynomial Finset
open K1_14 (Jet L Shape FX)
open K1_14_1 (SeedPoly SeedField Source RawSource PoleData CRTLift centerEval jetConstant
  atPhysical rawBlock forward poleProduct nodeL seedWeight coeffAt)
open K1_14_1_4 (doubleMap evalRaw centerBase)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open KoalaRect (rectEvaluated rectComplete)
open scoped Polynomial
noncomputable section
theorem lower {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {G : Jet}
    (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (pos : 0 < G.natDegree)
    (small : jetDegree G ≤ 2 * G.natDegree) (hp : 0 < h) (hi : h ≤ 2619)
    {word : K1.I → L} {s : Shape} {W : ℕ} {u : Fin 2 → ℕ}
    (nz : ∃ Q ∈ rectEvaluated Crt word s W u, Q ≠ 0)
    (common : ∀ Q ∈ rectEvaluated Crt word s W u, G ∣ Q) :
    2 * G.natDegree * (131070+h) <
      RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw + 4 * h * jetDegree G := by
  have _hpos : h ≠ 0 := hp.ne'
  by_contra! low
  obtain ⟨P,mem,ne,minimal⟩ := find_row nz
  obtain ⟨F,pr,assoc,ds,desc⟩ := native irr pos
  have pos' := ds.symm ▸ pos
  have div : G ∣ centerEval P :=
    common _ (Submodule.subset_span ⟨P,mem,rfl⟩)
  obtain ⟨Q,rfl⟩ := desc P div
  obtain ⟨z,U,γ,nr,hw,model,dv⟩ := find_repair hi M irr.ne_zero pr assoc pos' ds low
  have small' : depth F ≤ 2 * F.natDegree := by
    rwa [depth_origin irr.ne_zero assoc,ds]
  obtain ⟨inside,nz',smaller⟩ := decrease ne mem small' pos' z U nr hw model M.primitive dv
  exact smaller.not_ge (minimal _ inside nz')

end
end Research6966.TopSlope
