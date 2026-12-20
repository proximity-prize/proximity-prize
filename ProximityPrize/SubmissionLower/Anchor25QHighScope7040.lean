import ProximityPrize.SubmissionLower.Anchor25Q

set_option autoImplicit false

namespace Koala7000.Anchor25Q

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet LocalTri localShear localTrunc
  coeff_localTrunc localOrdContact triOrdContact_finrank_eq localCenter)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedAmbient_le_rect triWeightedAmbient_finite_and_finrank
  singleBlockPoleSpace singleSlice_pole_codim_le_of_simple)
open Koala7000.Anchor25QCert (T7014 n7014 b7014 p7014 aMax7014 mLoLo mHiLo hMaxLo
  mLoHi mHiHi hMaxHi BankSpec lamStartExact cofactorLossDirect CertWitness
  Quote QuoteWithin quoteWithin_of_quote b7000 p7000 n7000)
open scoped Polynomial BigOperators

theorem anchor_25q_hi_scoped_7040 {cap : Koala7000.Anchor25QCert.Ceiling} {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179050 M Γ)
    (hlo : 2601 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    {θ : Source2} (hθ1 : IsOnePole θ) (hprim : IsPrimitiveX θ)
    (hcancel : CancelSource θ)
    (hd : (exactCaps (b7000 + M.overhead.toNat) θ).1 ≤ 46)
    (hr : (exactCaps (b7000 + M.overhead.toNat) θ).2.1 ≤ 14)
    (hh_pos : 1 ≤ (exactCaps (b7000 + M.overhead.toNat) θ).2.2.1)
    (hh : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.1 ≤ 7)
    (ha_pos : 1 ≤ (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.1)
    (ha : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.1 ≤ 398)
    (qc : Koala7000.Anchor25QCert.QuoteWithin true M.overhead.toNat
      (exactCaps (b7000 + M.overhead.toNat) θ).1 (exactCaps (b7000 + M.overhead.toNat) θ).2.1 (exactCaps (b7000 + M.overhead.toNat) θ).2.2.1
      (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.2 cap) :
    let (d, r, h, a, _) := exactCaps (b7000 + M.overhead.toNat) θ
    let (D_t, w_t, u_t, A_t) := cap
    ∃ (Vs : Finset Source2) (G : Source2),
      Vs.card ≤ (if r = 2 ∧ h = 1 ∧ d ≤ 5 then 2 else 0) ∧
      (∀ V ∈ Vs, V ≠ 0 ∧ IsOnePole V ∧
        ∀ e b s, coeffAt2 V e b s ≠ 0 → e 0 ≤ d ∧ e 1 = 0 ∧ e 2 = 0 ∧ s 0 ≤ a) ∧
      G ≠ 0 ∧ IsOnePole G ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 G)) ∧
      PartnerFactors θ G D_t w_t u_t A_t ∧
      ∀ γ ∈ Γ, evalAt2 θ (M.label γ) (F.scalar γ) = 0 →
        (∃ V ∈ Vs, evalAt2 V (M.label γ) (F.scalar γ) = 0) ∨
        evalAt2 G (M.label γ) (F.scalar γ) = 0 := by
  classical
  set m := M.overhead.toNat
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  obtain ⟨Vs, G, hVs_card, hVs_spec, hGne, hG1p, hGndvd, hGamb, hGvan⟩ :=
    anchor_25q_of_poleData_within true Dpole Crt wordL (hnode 0) hθ1 hprim hcancel hd hr hh_pos hh ha_pos ha qc
  simp only [true_and] at hVs_card
  refine ⟨Vs, G, hVs_card, hVs_spec, hGne, hG1p, hGndvd, hGamb, fun γ hγ hθ0 => ?_⟩
  have hdeg : (liftPoly (F.scalar γ)).natDegree ≤ b7000 + m := by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits : ∀ j ∈ (F.mark γ hγ).bad.support, (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro j hj; dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]
  exact hGvan (M.label γ) (F.scalar γ) (F.mark γ hγ).bad.support (hres γ hγ) hdeg
    (F.mark γ hγ).bad.agreement hhits hθ0

#print axioms anchor_25q_hi_scoped_7040

end
end Koala7000.Anchor25Q
