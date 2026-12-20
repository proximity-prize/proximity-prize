import ProximityPrize.SubmissionLower.Partition7029
import ProximityPrize.SubmissionLower.SourcePrices7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Cascade26A
open Finset
open K1 (K)
open K1_14_1 (PoleData MarkResidues)
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)
open Koala7000.IsolatedJet22J (Poly4 p7000 jetPoint)
open Koala7000.FloorBeforeFrob (Poly5 hasseZ4 hasseZ5 sourceToPoly5 sourceToPoly5_ne_zero
  sourceToPoly5_caps sourceToPoly5_hasseZ sourceToPoly5_hasseV specFrob aeval_jetPoint_specFrob)
open Koala7000.MiddleBanks (BankRow WindowCert)
open Koala7000.StaticDiff (T7000 b7000)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.Plucker (TriWeightedAmbient triWeightedAmbient_le_rect)
open Koala7014.CascadePair (LastCut lastCut_of_coefficient lastCut_of_symmetric)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open scoped Classical

noncomputable section

variable {u del} {M : P1.ModelAt 34921 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7000 M Γ} {W : WindowCert} {A : Finset K}

lemma price_source (hlo : 859 ≤ M.overhead) (hhi : M.overhead ≤ 3747)
    (hW_lo : W.lo ≤ M.overhead.toNat) (hW_hi : M.overhead.toNat ≤ W.hi)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    {d w t v a b wt j : ℕ} {P : Source2}
    (hP : P ∈ TriWeightedAmbient d w t v a b (b7000 + M.overhead.toNat) wt)
    (hlt : wt < p7000) (hA : A ⊆ Γ) :
    startingPrice W A (fun γ => pointKer4 (jetPoint M F γ)) ((sourceToPoly5 P).coeff j) := by
  intro V hl hh B hs D hG f
  exact source_prices M F hlo hhi V (hl.symm ▸ hW_lo) (hh.symm ▸ hW_hi) Dpole hres
    hP hlt (hs.trans hA) D hG f

theorem helper_source {r : BankRow} {n wt : ℕ} {P : Source2}
    (hP : P ≠ 0)
    (hmem : P ∈ TriWeightedAmbient r.D r.w r.t r.u 25000 r.A (b7000 + M.overhead.toNat) wt)
    (hv : ∀ γ ∈ Γ, ∀ i ≤ n, ∀ k ≤ r.g,
      evalAt2 (sourceHasse2 1 k (sourceHasse2 0 i P)) (M.label γ) (F.scalar γ) = 0) :
    ∃ (a : Helper r n) (j : ℕ), a.q = (sourceToPoly5 P).coeff j ∧
      ∀ B ⊆ Γ, Survives n a.q B (fun γ => pointKer4 (jetPoint M F γ)) →
        LastCut M F B (rowClass4 r).1 r.A r.g := by
  have hn : ∃ j, (sourceToPoly5 P).coeff j ≠ 0 := by
    by_contra! h
    exact sourceToPoly5_ne_zero hP (Polynomial.ext fun j => by rw [h, Polynomial.coeff_zero])
  obtain ⟨j,hj⟩ := hn
  obtain ⟨hd,hc⟩ := sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hmem)
  refine ⟨⟨_,hj,hc j⟩, j, rfl, ?_⟩
  intro B hs hsurv
  refine lastCut_of_coefficient (n := n) (j := j) hd hc ?_ ?_
  · intro γ hγ i hi k hk
    rw [← sourceToPoly5_hasseZ, ← sourceToPoly5_hasseV]
    change MvPolynomial.aeval (jetPoint M F γ)
      (specFrob (sourceToPoly5 (sourceHasse2 1 k (sourceHasse2 0 i P)))) = 0
    rw [aeval_jetPoint_specFrob, hv γ (hs hγ) i hi k hk, map_zero]
  · intro γ hγ
    by_contra! h
    exact hsurv γ hγ (fun i hi => RingHom.mem_ker.mpr (h i hi))

end
end Koala7000.Cascade26A
