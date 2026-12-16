import ProximityPrize.SubmissionLower.ThinMobius
import ProximityPrize.SubmissionLower.ThinKernel
import ProximityPrize.SubmissionLower.ThinTransfer
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2

noncomputable section

open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock otherBlock
  seedWeight)
open K1_14_1_7 (Seed SeedFrac Exponent residue SimplePoles Parameter GenericField
  specialPoint genericPoint liftAt RegularDeformation SeedWindow seedWindow_read
  specialization_rank_le)
open P0_10_1_1 (regular_deformation)
open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (canonical_C canonical_X canonical_support probe grade_probe_iff)
open scoped Polynomial BigOperators
open Oct86
theorem simple_rank_leN {F ι : Type} [Field F] [Fintype ι] {xcap:ℕ} {h B J U : ℕ}
    {H : Polynomial F} {lift : Polynomial (SeedFrac F)} (G : SimplePoles h H lift)
    (P : ι → TrueSource2 F) (hP : ∀ k, Shaped2 B J U (P k)) (hx : xcap ≤ U) (hc : ∀k,Clipped2 xcap (P k)) {n : ℕ}
    (M : Matrix (Fin n) ι F)
    (hM : ∀ v, M.mulVec v = 0 ↔ PoleTest2 B J H lift (Fintype.linearCombination F P v)) :
    M.rank ≤ 2*h*poleRows2 B J*area3 U xcap xcap + 2*h*(xcap+1)*momentN B J := by
  classical
  let g : JetPolys2 (SeedFrac F) := MvPolynomial.C (Polynomial.X ^ (B+J))
  let I := Ideal.span ({g} : Set (JetPolys2 (SeedFrac F)))
  let φ := Ideal.Quotient.mkₐ F I
  have ht : Thin.tau φ ^ (B+J) = 0 := by
    unfold Thin.tau
    rw [← map_pow, ← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem (I:=I) (a:=g)).mpr
      (Ideal.mem_span_singleton.mpr dvd_rfl)
  let z (k : Fin (2*h)) := residue (G.side k) (G.a k) (G.b k) (G.c k)
  let L (k : Fin (2*h)) :=
    (Thin.norm φ (G.root k) (z k)).toLinearMap.comp (Fintype.linearCombination F P)
  let D := poleRows2 B J * area3 U xcap xcap + (xcap+1)*momentN B J
  have hL (k : Fin (2*h)) : Thin.Priced (L k).range D := by
    obtain ⟨V, hv, hm⟩ := Thin.norm_price φ (G.root k) (G.side k) (G.a k) (G.b k) (G.c k)
      (G.b_ne k) hx ht
    refine hv.down ?_
    rintro _ ⟨v,rfl⟩
    exact hm _ (shaped2_combination hP v) (clipped2_combination hc v)
  have hk (v : ι → F) (hv : ∀ k, L k v = 0) : M.mulVec v = 0 := by
    apply (hM v).mpr
    apply poleTest2_of_local B J G
    intro k
    apply tri_transfer H lift _ (z k) _ _ (G.vanishes k) (G.centre k)
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
    exact hv k
  refine (Thin.combine M L hL hk).trans ?_
  unfold D
  exact le_of_eq (by ring)

end
end Koala6971.Order2
