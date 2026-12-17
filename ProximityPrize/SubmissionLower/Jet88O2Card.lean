import ProximityPrize.SubmissionLower.Jet88O2
import ProximityPrize.SubmissionLower.Jet88CrossPrice
import ProximityPrize.SubmissionLower.Order2Small6978

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78.Order2Small

open Koala6971.Order2
open Koala6974.Order2Peel
open ProximityPrize.SubmissionLower.PeelRankLB
open Koala6978.Order2Upper (evalJet2 evalJet2_centerEval2 evaluated2_le_jet2Filt6978Upper)
open Koala6978.Order2Upper.Cross124 (cross)
noncomputable section

open K1 (I K p node)
open K1_14 (L FX Seeds Equation Jet atX liftPoly seedEmbedding jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues SeedPoly nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open Research6966.NonlinearMarkRows (evaluate)
open Research6969
open scoped Polynomial BigOperators Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

theorem caseA_zero_card_le_cross {m B J U hi : ℕ}
    (hhi_max : hi ≤ 2703)
    {u del} {M : P1.ModelAt 34221 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179497 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hhi : M.overhead.toNat ≤ hi)
    (hnoPole : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    (hres : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs55 : s ≤ 80)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s)
    (hesc : ∃ W < m * 179497,
      ∃ Q ∈ complete2 Crt (Lower6960.Far6969RescueGeometry.word M) m B J U W,
        substEval2 G (centerEval2 Q) ≠ 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    (T.card : ℚ) ≤ (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      (((Jet88.rateCross (a-1) s J (B+(J/2)*(a-1)) (U+(J/2)*s) : ℕ) : ℚ)) *
        Jet88.price (Fintype.card I) (131071 + hi) 179497 ^ 2 := by
  let word : I → L := Lower6960.Far6969RescueGeometry.word M
  obtain ⟨W, hW_lt, Q, hQ_mem, hQ_esc⟩ := hesc
  have hG1 : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  let P : Jet2 := centerEval2 Q
  have hP_eval : P ∈ evaluated2 Crt word m B J U W :=
    Submodule.subset_span ⟨Q, hQ_mem, rfl⟩
  have hP_filt := evaluated2_le_jet2Filt6978Upper Crt word hP_eval
  have hP_supp : ∀ e ∈ P.support, grade2 e ≤ B ∧ jetOrder2 e ≤ J ∧
      (P.coeff e).totalDegree ≤ U := by
    intro e he
    have hcoeff_ne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have ⟨u0, hu0⟩ : ∃ u0, (P.coeff e).coeff u0 ≠ 0 := by
      by_contra! h0; apply hcoeff_ne; apply MvPolynomial.ext; intro u; simpa using h0 u
    have hf0 := hP_filt e u0 hu0
    have hord := hf0.2.1
    have htd : (P.coeff e).totalDegree ≤ U := by
      apply Finset.sup_le; intro u hu
      have hfu := hP_filt e u (MvPolynomial.mem_support_iff.mp hu)
      exact hfu.2.2.1
    exact ⟨hf0.1, hord, htd⟩
  let H := cross G (J/2) P
  have height : ∀ e∈P.support,e 2 ≤ J/2 := by
    intro e he
    have := (hP_supp e he).2.1
    unfold jetOrder2 at this
    omega
  have hbox := Koala6978.Order2Upper.Cross124.bound ha2 hjet.le hseed hP_supp
  have avoid := Koala6978.Order2Upper.Cross124.avoids G (J/2) P hG1 height hQ_esc
  have hH_on : ∀ γ ∈ T, MvPolynomial.eval
      (Jet88.node88 (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ))) H = 0 := by
    intro γ hγ
    rw [Koala6978.Order2Upper.Cross124.node hslope (M.label γ) (F.scalar γ) (hzeros γ hγ)
      (J/2) P height, evalJet2_centerEval2]
    have hmark := F.mark γ (sub hγ)
    have hdeg_L : (liftPoly (F.scalar γ)).natDegree ≤ 131071 + M.overhead.toNat := by
      have h1 : (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat := by
        rcases hmark.scalar_degree with h0 | hle
        · simp [h0]
        · change ((F.scalar γ).natDegree : ℤ) ≤ (131072 : ℤ) - 1 + M.overhead at hle
          omega
      exact Polynomial.natDegree_map_le.trans h1
    have hhits_L : ∀ k ∈ hmark.bad.support,
        (liftPoly (F.scalar γ)).eval (nodeL k) = word k := by
      intro k hk
      dsimp only [liftPoly, nodeL, word, Lower6960.Far6969RescueGeometry.word]
      rw [Polynomial.eval_map_apply, hmark.scalar_hits k hk]
    have hev0 : evalAt2 Q (M.label γ) (F.scalar γ) = 0 :=
      contact_vanish2 Crt word hnoPole
        (M.label γ) (F.scalar γ) (hres γ hγ) hdeg_L hmark.bad.support hmark.bad.agreement
        hhits_L (by omega) hQ_mem
    rw [hev0, map_zero, mul_zero]
  obtain ⟨row, N, gp, hN_eq, hdeg_eq⟩ := HelperGraph.of_prime hprime hslope
  have hgd : row.graphDegree = a := hdeg_eq.trans hjet
  have hphys : (131071 : ℤ) + M.overhead ≤ ((131071 + hi : ℕ) : ℤ) := by omega
  have hposI : 179497 ≤ Fintype.card I := by
    rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide
  have hsmall_s : (2 * row.graphDegree - 1) * s < p := by
    rw [hgd]; change (2 * a - 1) * s < 2130706433
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : 2 * a - 1 ≤ 13) hs55) (by decide)
  have hh : ¬ Jet88.cylinder (Research6966.NativeGraphExceptional.den N)
      (Research6966.NativeGraphExceptional.rhs N) ∣ H := by
    simpa only [Research6966.NativeGraphExceptional.den,
      Research6966.NativeGraphExceptional.rhs, hN_eq] using avoid
  have hprice := Jet88.price_cross F sub N gp (by omega)
    (by omega : 0 < s) (hN_eq ▸ (seedDegree_le G s).mp hseed) hh hbox hsmall_s
    hphys (by omega) (by omega) hposI (by change 131071 + hi < 2130706433; omega)
    (fun γ hγ => by
      simpa only [Research6966.NativeGraphExceptional.den, Research6966.NativeGraphExceptional.rhs,
        hN_eq, Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
        NativeLostCurve.seed, NativeSurfaceCount.label] using
        Lower6960.Prefix6969Rescue.graph_law hslope (hzeros γ hγ))
    (fun z hz _ => hH_on z hz)
  rw [hgd] at hprice
  exact hprice

end
end Koala6978.Band78.Order2Small
