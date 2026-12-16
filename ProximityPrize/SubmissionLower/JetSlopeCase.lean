import ProximityPrize.SubmissionLower.Band78_O2SmallSubst
import ProximityPrize.SubmissionLower.JetSlopeSubst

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
open Koala6978.Order2Upper (clearedSubstGen liftFX3 substEval2_liftFX3 clearedSubstGen_ne_zero
  clearedSubstGen_seedDegree_le evaluate_clearedSubstGen evalJet2 evalJet2_liftFX3
  evalJet2_centerEval2 evaluated2_le_jet2Filt6978Upper)

noncomputable section

open K1 (I K p node)
open K1_14 (L FX Seeds Equation Jet atX liftPoly seedEmbedding jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues SeedPoly nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open Research6966.NonlinearMarkRows (evaluate)
open Research6969
open scoped Polynomial BigOperators Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

theorem caseA_zero_card_le_slope74 {m B J U hi : ℕ}
    (hhi_max : hi ≤ 2599)
    {u del} {M : P1.ModelAt 34163 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179526 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hhi : M.overhead.toNat ≤ hi)
    (hnoPole : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    (hres : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs74 : s ≤ 74)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s)
    (hesc : ∃ W < m * 179526,
      ∃ Q ∈ complete2 Crt ((fun i => algebraMap K L (M.word i))) m B J U W,
        substEval2 G (centerEval2 Q) ≠ 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    (T.card : ℚ) ≤ (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      (((Jet88.rateSlope (a-1) s (B+J/2*(a-1)) (U+J/2*s) J : ℕ) : ℚ)) *
        Jet88.price (Fintype.card I) (131071 + hi) 179526 ^ 2 := by
  let word : I → L := (fun i => algebraMap K L (M.word i))
  obtain ⟨W, hW_lt, Q, hQ_mem, hQ_esc⟩ := hesc
  have hG1 : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  let P : Jet2 := centerEval2 Q
  have hP_eval : P ∈ evaluated2 Crt word m B J U W :=
    Submodule.subset_span ⟨Q, hQ_mem, rfl⟩
  have hP_filt := evaluated2_le_jet2Filt6978Upper Crt word hP_eval
  let Kdeg := J + J / 2
  have hP_supp : ∀ e ∈ P.support, grade2 e ≤ B ∧ e 1 + 3 * e 2 ≤ Kdeg ∧ jetOrder2 e ≤ J ∧
      (P.coeff e).totalDegree ≤ U := by
    intro e he
    have hcoeff_ne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have ⟨u0, hu0⟩ : ∃ u0, (P.coeff e).coeff u0 ≠ 0 := by
      by_contra! h0; apply hcoeff_ne; apply MvPolynomial.ext; intro u; simpa using h0 u
    have hf0 := hP_filt e u0 hu0
    have hord : e 1 + 3 * e 2 ≤ Kdeg := by
      have := hf0.2.1; unfold jetOrder2 at this; dsimp only [Kdeg]; omega
    have htd : (P.coeff e).totalDegree ≤ U := by
      apply Finset.sup_le; intro u hu
      have hfu := hP_filt e u (MvPolynomial.mem_support_iff.mp hu)
      exact hfu.2.2.1
    exact ⟨hf0.1, hord, hf0.2.1, htd⟩
  let H : Equation := clearedSubstGen G Kdeg P
  have hH_ne : H ≠ 0 :=
    clearedSubstGen_ne_zero G Kdeg P hG1 (fun e he => (hP_supp e he).2.1) hQ_esc
  have hH_on : ∀ γ ∈ T, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by
    intro γ hγ
    rw [evaluate_clearedSubstGen hslope (M.label γ) (F.scalar γ) (hzeros γ hγ) Kdeg P
      (fun e he => (hP_supp e he).2.1), evalJet2_centerEval2]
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
      dsimp only [liftPoly, nodeL, word]
      rw [Polynomial.eval_map_apply, hmark.scalar_hits k hk]
    have hev0 : evalAt2 Q (M.label γ) (F.scalar γ) = 0 :=
      contact_vanish2 Crt word hnoPole
        (M.label γ) (F.scalar γ) (hres γ hγ) hdeg_L hmark.bad.support hmark.bad.agreement
        hhits_L (by omega) hQ_mem
    rw [hev0, map_zero, mul_zero]
  obtain ⟨row, N, gp, hN_eq, hdeg_eq⟩ := HelperGraph.of_prime hprime hslope
  have hgd : row.graphDegree = a := hdeg_eq.trans hjet
  have hphys : (131071 : ℤ) + M.overhead ≤ ((131071 + hi : ℕ) : ℤ) := by omega
  have hposI : 179526 ≤ Fintype.card I := by
    rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]; decide
  have hsmall_s : (2 * row.graphDegree - 1) * s < p := by
    rw [hgd]; change (2 * a - 1) * s < 2130706433
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : 2 * a - 1 ≤ 13) hs74) (by decide)
  have shape : Jet88.slopeShape (Research6966.NativeGraphExceptional.den N)
      (Research6966.NativeGraphExceptional.rhs N) H J (B+J/2*(a-1)) (U+J/2*s) := by
    unfold Research6966.NativeGraphExceptional.den Research6966.NativeGraphExceptional.rhs
    rw [hN_eq]
    exact Jet88.slopeClear_shape ha2 hjet.le hseed (fun e he => (hP_supp e he).1)
      (fun e he => (hP_supp e he).2.2.1) (fun e he => (hP_supp e he).2.2.2)
  have hprice := Jet88.price_slope F sub hH_ne N gp (by omega)
    (by omega : 0 < s) (hN_eq ▸ (seedDegree_le G s).mp hseed) shape hsmall_s
    hphys (by omega) (by omega) hposI (by change 131071 + hi < 2130706433; omega)
    (fun γ hγ => by
      simpa only [Research6966.NativeGraphExceptional.den, Research6966.NativeGraphExceptional.rhs,
        hN_eq, Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
        NativeLostCurve.seed, NativeSurfaceCount.label] using
        Lower6960.Prefix6969Rescue.graph_law hslope (hzeros γ hγ))
    hH_on
  rw [hgd] at hprice
  exact hprice

theorem caseA_zero_card_le_slope {m B J U hi : ℕ}
    (hhi_max : hi ≤ 2599)
    {u del} {M : P1.ModelAt 34163 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179526 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hhi : M.overhead.toNat ≤ hi)
    (hnoPole : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    (hres : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs55 : s ≤ 55)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s)
    (hesc : ∃ W < m * 179526,
      ∃ Q ∈ complete2 Crt ((fun i => algebraMap K L (M.word i))) m B J U W,
        substEval2 G (centerEval2 Q) ≠ 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    (T.card : ℚ) ≤ (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      (((Jet88.rateSlope (a-1) s (B+J/2*(a-1)) (U+J/2*s) J : ℕ) : ℚ)) *
        Jet88.price (Fintype.card I) (131071 + hi) 179526 ^ 2 :=
  caseA_zero_card_le_slope74 hhi_max F sub Crt hhi hnoPole hres ha2 ha7 hs1 (by omega) hprime hslope hjet hseed hesc hzeros

end
end Koala6978.Band78.Order2Small
