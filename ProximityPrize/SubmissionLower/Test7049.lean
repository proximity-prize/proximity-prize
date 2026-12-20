import ProximityPrize.SubmissionLower.Probe7049
import ProximityPrize.SubmissionLower.OriginProof7049
import ProximityPrize.SubmissionLower.Supply7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7000.Cascade26A
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Classical BigOperators

noncomputable section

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
open Koala7024 Koala7039 Koala7014.CascadePair.Surface
open scoped Classical
variable {u del} {M : P1.ModelAt 35289 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7000 M Γ} {W : WindowCert} {A : Finset K}
lemma probe_of_tested (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 4143)
    (hW_lo : W.lo ≤ M.overhead.toNat) (hW_hi : M.overhead.toNat ≤ W.hi)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (hA : A ⊆ Γ) (src : Koala7000.MiddleBanks.Tested M F W)
    {s : Probe} (hs : s.ready W) : ∃ q, GoodProbe M F A W s q := by
  obtain ⟨ht,hlt,hdeg⟩ := hs
  obtain ⟨P,hP,hmem,hv⟩ := src s.m s.r ht
  have hn : ∃ j, (sourceToPoly5 P).coeff j ≠ 0 := by
    by_contra! h
    exact sourceToPoly5_ne_zero hP (Polynomial.ext fun j => by rw [h, Polynomial.coeff_zero])
  obtain ⟨j,hj⟩ := hn
  obtain ⟨hd,hc⟩ := sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hmem)
  have hlt' : s.r.S * T7000 + 2 * M.overhead.toNat * (s.r.D + s.r.w) < p7000 :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW_hi)) _) hlt
  have ho := price_origin M F hlo hhi hW_hi Dpole hres hmem hlt' (j := j)
    (G := (sourceToPoly5 P).coeff j) rfl hj (x := s.lot.cap) (hc j) hdeg
    (show 25000 < p7000 by decide)
  refine ⟨_,hj,hc j,ho.reduce hA (dvd_refl _),?_⟩
  intro S hS hex
  obtain ⟨γ,hγ,hs⟩ := hex
  have hnz : ¬ jetZero s.m (kernels M F) ((sourceToPoly5 P).coeff j) γ := (Finset.mem_filter.mp hγ).2
  unfold jetZero at hnz
  push Not at hnz
  obtain ⟨i,hi,hn⟩ := hnz
  let H := sourceToPoly5 P
  refine ⟨hasseZ5 i H,?_,?_,⟨j,?_⟩,?_⟩
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun a ha => ?_
    rw [Koala7000.FloorBeforeFrob.coeff_hasseZ5, Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt ha), map_zero]
  · intro a
    rw [Koala7000.FloorBeforeFrob.coeff_hasseZ5]
    exact hasCap4_mono (c1 := ((rowClass4 s.r).1,25000-i)) ⟨leCap4_refl _,Nat.sub_le _ _⟩ (Koala7000.FloorBeforeFrob.hasCap4_hasseZ4 i (hc a))
  · rw [Koala7000.FloorBeforeFrob.coeff_hasseZ5]
    exact fun hm => hn (hs hm)
  · intro β hb _ k hk
    unfold H
    rw [← sourceToPoly5_hasseZ, ← sourceToPoly5_hasseV]
    change MvPolynomial.aeval (jetPoint M F β)
      (specFrob (sourceToPoly5 (sourceHasse2 1 k (sourceHasse2 0 i P)))) = 0
    rw [aeval_jetPoint_specFrob, hv β (hA hb) i hi k hk, map_zero]


end
end Koala7049
