import ProximityPrize.SubmissionLower.Band78_O2SmallSubst

set_option maxHeartbeats 2900000
set_option maxRecDepth 18000

namespace Koala6980.Filtration

open K1 (p I)
open Research6969

def extra (a s : ℕ) : ℚ :=
  (((2 * a - 1) * ((p + 1) * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2 : ℕ) : ℚ) +
    (((2 * a * s) ^ 2 + a ^ 2 : ℕ) : ℚ) * MarkedAdaptive.price (Fintype.card I) 133690 179516 +
    ((2 * (a - 1) * s + a ^ 3 : ℕ) : ℚ) * MarkedAdaptive.price (Fintype.card I) 133690 179516 ^ 2

theorem extra_nonneg (a s : ℕ) : 0 ≤ extra a s := by
  have hp : (0 : ℚ) ≤ MarkedAdaptive.price (Fintype.card I) 133690 179516 := by
    rw [MarkedAdaptive.price,show Fintype.card I = 262144 from Fintype.card_fin (2^18)]
    norm_num
  unfold extra
  positivity
end Koala6980.Filtration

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

theorem caseA_rowH {m B J U hi : ℕ}
    (_hhi_max : hi ≤ 2619)
    {u del} {M : P1.ModelAt 34183 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179516 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (_hhi : M.overhead.toNat ≤ hi)
    (hnoPole : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    (hres : ∀ γ ∈ T, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) 
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s)
    (hesc : ∃ W < m * 179516,
      ∃ Q ∈ complete2 Crt ((fun i => algebraMap K L (M.word i))) m B J U W,
        substEval2 G (centerEval2 Q) ≠ 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    ∃ H : Equation, H ≠ 0 ∧ H.natDegree ≤ B+(J+J/2)*(a-1) ∧
      (∀ i, (H.coeff i).totalDegree ≤ U+(J+J/2)*s) ∧
      ∀ γ ∈ T, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by
  let word : I → L := (fun i => algebraMap K L (M.word i))
  obtain ⟨W, hW_lt, Q, hQ_mem, hQ_esc⟩ := hesc
  have hG1 : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  let P : Jet2 := centerEval2 Q
  have hP_eval : P ∈ evaluated2 Crt word m B J U W :=
    Submodule.subset_span ⟨Q, hQ_mem, rfl⟩
  have hP_filt := evaluated2_le_jet2Filt6978Upper Crt word hP_eval
  let Kdeg := J + J / 2
  have hP_supp : ∀ e ∈ P.support, grade2 e ≤ B ∧ e 1 + 3 * e 2 ≤ Kdeg ∧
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
    exact ⟨hf0.1, hord, htd⟩
  let H : Equation := clearedSubstGen G Kdeg P
  have hH_ne : H ≠ 0 :=
    clearedSubstGen_ne_zero G Kdeg P hG1 (fun e he => (hP_supp e he).2.1) hQ_esc
  have hH_deg : H.natDegree ≤ B + Kdeg * (a - 1) := by
    have := clearedSubstGen_natDegree_le_gen ha2 (le_of_eq hjet)
      (fun e he => (hP_supp e he).1) (fun e he => (hP_supp e he).2.1)
    dsimp only [H]
    linarith
  have hH_seed : ∀ i, (H.coeff i).totalDegree ≤ U + Kdeg * s :=
    clearedSubstGen_seedDegree_le hseed (fun e he => (hP_supp e he).2.2)
      (fun e he => (hP_supp e he).2.1)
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
  exact ⟨H,hH_ne,hH_deg,hH_seed,hH_on⟩

theorem separant_rowH {u del} {M : P1.ModelAt 34183 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179516 M Γ) 

    {G : Jet} {a s D d2 : ℕ} (ha2 : 2 ≤ a) 
    (hKpos : 0 < D + 2 * d2)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s)
    (S₀ : MvPolynomial (Fin 3) FX) (hS_tot : S₀.totalDegree ≤ D) (hS_d2 : S₀.degreeOf 2 ≤ d2)
    (hS_ne : evalQ0 G S₀ ≠ 0)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0)
    (hsep : ∀ γ ∈ T,
      evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) (G.coeff 1) = 0 ∨
      MvPolynomial.aeval ![atX (F.scalar γ), atX (F.scalar γ).derivative,
        atX (hasse2 (F.scalar γ))] S₀ = 0) :
    ∃ H : Equation, H ≠ 0 ∧ H.natDegree ≤ (a-1)*(D+2*d2)+D ∧
      (∀ i, (H.coeff i).totalDegree ≤ (D+2*d2)*s) ∧
      ∀ γ ∈ T, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by
  have hG1 : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  let P : Jet2 := liftFX3 S₀
  have hP_supp : ∀ e ∈ P.support, grade2 e ≤ D ∧ e 1 + 3 * e 2 ≤ D + 2 * d2 ∧
      (P.coeff e).totalDegree ≤ 0 := by
    intro e he
    have heS : e ∈ S₀.support := by
      by_contra hnot
      exact MvPolynomial.mem_support_iff.mp he (by
        dsimp only [P, liftFX3]
        rw [MvPolynomial.coeff_map, MvPolynomial.notMem_support_iff.mp hnot, map_zero])
    have htot : e 0 + e 1 + e 2 ≤ D := by
      have := (MvPolynomial.le_totalDegree heS).trans hS_tot
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at this; exact this
    have hd2 : e 2 ≤ d2 := by
      have := (Finset.le_sup (f := fun d : Fin 3 →₀ ℕ => d 2) heS).trans_eq
        (MvPolynomial.degreeOf_eq_sup 2 S₀).symm
      exact this.trans hS_d2
    refine ⟨htot, by omega, ?_⟩
    dsimp only [P, liftFX3]; rw [MvPolynomial.coeff_map, MvPolynomial.totalDegree_C]
  let Kdeg := D + 2 * d2
  let H : Equation := clearedSubstGen G Kdeg P
  have hH_ne : H ≠ 0 := clearedSubstGen_ne_zero G Kdeg P hG1
    (fun e he => (hP_supp e he).2.1) (by rw [substEval2_liftFX3]; exact hS_ne)
  have hH_deg : H.natDegree ≤ (a - 1) * Kdeg + D :=
    clearedSubstGen_natDegree_le_gen ha2 (le_of_eq hjet)
      (fun e he => (hP_supp e he).1) (fun e he => (hP_supp e he).2.1)
  have hH_seed : ∀ i, (H.coeff i).totalDegree ≤ Kdeg * s := fun i => by
    simpa [zero_add] using clearedSubstGen_seedDegree_le hseed
      (fun e he => (hP_supp e he).2.2) (fun e he => (hP_supp e he).2.1) i
  have hH_on : ∀ γ ∈ T, evaluate (NativeSurfaceCount.label (M.label γ)) (atX (F.scalar γ)) H = 0 := by
    intro γ hγ
    rw [evaluate_clearedSubstGen hslope (M.label γ) (F.scalar γ) (hzeros γ hγ) Kdeg P
      (fun e he => (hP_supp e he).2.1), evalJet2_liftFX3]
    rcases hsep γ hγ with h1 | h2
    · rw [h1, mul_zero, zero_pow (by omega), zero_mul]
    · rw [h2, mul_zero]
  exact ⟨H,hH_ne,hH_deg,hH_seed,hH_on⟩

#print axioms caseA_rowH
#print axioms separant_rowH

end
end Koala6978.Band78.Order2Small
