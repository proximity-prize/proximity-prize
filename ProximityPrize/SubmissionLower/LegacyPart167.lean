-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.PluckerBlocks
import ProximityPrize.SubmissionLower.PluckerMobius
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
section SimplePoleKerSec
variable {F : Type} [Field F]
set_option maxSynthPendingDepth 16 in
private lemma linearIndependent_simplePoleKer_iff {F : Type} [Field F] {i : Fin 2}
    {B L D w t u g : ℕ} {a b c' : F} {ι : Type*} [Fintype ι]
    (v : ι → SimplePoleKer F i B L D w t u g a b c') :
    LinearIndependent F v ↔ ∀ f : ι → F, ∑ x : ι, f x • v x = 0 → ∀ x, f x = 0 :=
  Fintype.linearIndependent_iff
private theorem simple_pole_grade_kernel_ge (F : Type) [Field F] (i : Fin 2)
    (B L D w t u g : ℕ) (a b c' : F) (hb : b ≠ 0) (k : Fin (w + L)) :
    ∃ (m : ℕ) (vecs : Fin m → SimplePoleKer F i B L D w t u g a b c'),
      (B + 1) * gradeU D w t u L g k.1 - gradeG D w t u L g k.1 ≤ m ∧
      LinearIndependent F vecs ∧
      ∀ idx e aX s, sourceCoeff2 (vecs idx).1.1 e aX s ≠ 0 →
        aX + w = k.1 + (e 1 + 2 * e 2) := by
  classical
  let colsOf (q : ℕ) :=
    ((Finset.range (min q t + 1)) ×ˢ (Finset.range (u + 1))).filter
      (fun ji => ji.2 ≤ ji.1 ∧ ji.1 + ji.2 ≤ w ∧ w ≤ k.1 + ji.1 + ji.2 ∧ k.1 + ji.1 + ji.2 < w + L)
  have hblk (q : Fin (D + 1)) := exists_block_centered_kernel (F := F) w t u L g q.1 k.1
  choose vblk hvblk_li hvblk_ker using hblk
  let SigIdx := Σ q : Fin (D + 1), Fin (uCount w t u L g q.1 k.1)
  let s := gradeU D w t u L g k.1
  have hcardSig : Fintype.card SigIdx = s := by
    simp only [SigIdx, s, gradeU, Fintype.card_sigma, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun q => uCount w t u L g q k.1) (D + 1)
  let eqvSig : Fin s ≃ SigIdx := (Fintype.equivFinOfCardEq hcardSig).symm
  let V (idx : Fin s) : LocalJet F :=
    let q := (eqvSig idx).1
    let jx := (eqvSig idx).2
    ∑ ji : colsOf q.1, vblk q jx ji •
      MvPolynomial.monomial (jetMon3 (q.1 - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2)
        (Polynomial.monomial (k.1 + ji.1.1 + ji.1.2 - w) (1 : F))
  let degV (idx : Fin s) : ℕ := (eqvSig idx).1.1

  have hV_supp (idx : Fin s) (e : Fin 3 →₀ ℕ) (aX : ℕ) (hnz : ((V idx).coeff e).coeff aX ≠ 0) :
      TriSupport D w t u e ∧ e 0 + e 1 + e 2 = degV idx ∧ aX < L ∧ aX + w = k.1 + (e 1 + 2 * e 2) := by
    set q := (eqvSig idx).1
    set jx := (eqvSig idx).2
    change ((∑ ji : colsOf q.1, vblk q jx ji •
      (MvPolynomial.monomial (jetMon3 (q.1 - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2)
        (Polynomial.monomial (k.1 + ji.1.1 + ji.1.2 - w) (1 : F)) : LocalJet F)).coeff e).coeff aX ≠ 0 at hnz
    rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff] at hnz
    obtain ⟨ji, _, hji_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have hji := ji.2
    simp only [colsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hji_nz
    split_ifs at hji_nz with heq
    · subst heq
      rw [Polynomial.coeff_smul, Polynomial.coeff_monomial, Finsupp.single_apply] at hji_nz
      split_ifs at hji_nz with haeq
      · subst haeq
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
          (try simp only [jetMon3_zero, jetMon3_one, jetMon3_two, degV]) <;> omega
      · simp at hji_nz
    · simp at hji_nz

  have hV_li : LinearIndependent F V := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    set q := (eqvSig idx).1
    have hq_sum : ∑ jx : Fin (uCount w t u L g q.1 k.1), c (eqvSig.symm ⟨q, jx⟩) • vblk q jx = 0 := by
      ext ji
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hji := ji.2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji
      let e0 := jetMon3 (q.1 - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2
      let a0 := k.1 + ji.1.1 + ji.1.2 - w
      have hval := congrArg (fun H : LocalJet F => (H.coeff e0).coeff a0) hc
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
        show ((0 : LocalJet F).coeff e0).coeff a0 = 0 from by simp] at hval
      rw [← hval]
      rw [← Equiv.sum_comp eqvSig.symm, Fintype.sum_sigma]
      rw [Finset.sum_eq_single q]
      · apply Finset.sum_congr rfl; intro jx _
        rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
        congr 1
        dsimp only [V]
        rw [Equiv.apply_symm_apply, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single ji]
        · simp [e0, a0]
        · intro ji' _ hjine
          have hene : jetMon3 (q.1 - ji'.1.1) (ji'.1.1 - ji'.1.2) ji'.1.2 ≠ e0 := by
            intro h; apply hjine; apply Subtype.ext
            have h1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) h
            have h2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) h
            simp only [e0, jetMon3_one, jetMon3_two] at h1 h2
            have hji' := ji'.2
            simp only [colsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji'
            exact Prod.ext (by omega) h2
          simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hene]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro q' _ hqne
        apply Finset.sum_eq_zero; intro jx _
        rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
        have h0 : ((V (eqvSig.symm ⟨q', jx⟩)).coeff e0).coeff a0 = 0 := by
          by_contra hnz
          have hs := hV_supp (eqvSig.symm ⟨q', jx⟩) e0 a0 hnz
          have hdeg_e0 : e0 0 + e0 1 + e0 2 = q.1 := by
            simp only [e0, jetMon3_zero, jetMon3_one, jetMon3_two]; omega
          have : q'.1 = q.1 := by simpa [degV, hdeg_e0] using hs.2.1.symm
          exact hqne (Fin.ext this)
        rw [h0, mul_zero]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have h0 := Fintype.linearIndependent_iff.mp (hvblk_li q) _ hq_sum (eqvSig idx).2
    rw [show (⟨q, (eqvSig idx).2⟩ : SigIdx) = eqvSig idx from Sigma.eta _, Equiv.symm_apply_apply] at h0
    exact h0

  by_cases ha0 : a = 0
  ·
    let m := (B + 1) * s
    let eqvM : Fin m ≃ Fin (B + 1) × Fin s := (finProdFinEquiv).symm
    let toSrc (p : Fin (B + 1)) (idx : Fin s) : TrueSource2 F :=
      MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := F))) (V idx) *
        MvPolynomial.C (Polynomial.C (MvPolynomial.X i ^ p.1))
    have hcoeff_toSrc (p : Fin (B + 1)) (idx : Fin s) (e : Fin 3 →₀ ℕ) (aX : ℕ) (sv : Fin 2 →₀ ℕ) :
        sourceCoeff2 (toSrc p idx) e aX sv =
          if sv = Finsupp.single i p.1 then ((V idx).coeff e).coeff aX else 0 := by
      simp only [sourceCoeff2, toSrc, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul',
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      by_cases h : Finsupp.single i p.1 = sv
      · rw [if_pos h, if_pos h.symm, mul_one]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    let vecs : Fin m → SimplePoleKer F i B L D w t u g a b c' := fun t_idx =>
      let p := (eqvM t_idx).1
      let idx := (eqvM t_idx).2
      ⟨⟨toSrc p idx, fun e aX sv hnz => by
          rw [hcoeff_toSrc] at hnz
          split_ifs at hnz with hsv
          · subst hsv
            have hs := hV_supp idx e aX hnz
            refine ⟨hs.1, hs.2.2.1, by simp; omega, ?_⟩
            fin_cases i <;> simp [otherBlock]
          · exact (hnz rfl).elim⟩,
        fun r hr => by
          have hhasse : sourceHasse2Gen i r (toSrc p idx) =
              if r ≤ p.1 then
                (p.1.choose r : F) • (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := F))) (V idx) *
                  MvPolynomial.C (Polynomial.C (MvPolynomial.X i ^ (p.1 - r))))
              else 0 := by
            apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX; apply MvPolynomial.ext; intro sv
            change (((sourceHasse2Gen i r (toSrc p idx)).coeff e).coeff aX).coeff sv = _
            rw [coeff_sourceHasse2Gen]
            have hsc : (((toSrc p idx).coeff e).coeff aX) =
                (((V idx).coeff e).coeff aX) • (MvPolynomial.X i ^ p.1 : Seed F) := by
              apply MvPolynomial.ext; intro sv'
              change sourceCoeff2 (toSrc p idx) e aX sv' = _
              rw [hcoeff_toSrc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_smul,
                MvPolynomial.coeff_monomial, smul_eq_mul]
              by_cases h : sv' = Finsupp.single i p.1
              · rw [if_pos h, if_pos h.symm, mul_one]
              · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
            rw [hsc, map_smul, MvPolynomial.coeff_smul]
            have hseed_pow : K1_14_1_3.seedCoeff (R := F) i r (MvPolynomial.X i ^ p.1) =
                if r ≤ p.1 then (p.1.choose r : F) • (MvPolynomial.X i ^ (p.1 - r) : Seed F) else 0 := by
              change (K1_14_1_3.translation i (MvPolynomial.X i ^ p.1)).coeff r = _
              have htr : K1_14_1_3.translation i (MvPolynomial.X i ^ p.1 : Seed F) =
                  (Polynomial.C (MvPolynomial.X i) + Polynomial.X) ^ p.1 := by
                simp [K1_14_1_3.translation]
              rw [htr, add_comm, add_pow, Polynomial.finsetSum_coeff]
              by_cases hrp : r ≤ p.1
              · rw [if_pos hrp, Finset.sum_eq_single r]
                · rw [← map_pow Polynomial.C,
                    show (p.1.choose r : Polynomial (Seed F)) = Polynomial.C (p.1.choose r : Seed F) from by simp,
                    mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ r), Polynomial.coeff_C_mul_X_pow,
                    if_pos rfl, MvPolynomial.smul_eq_C_mul, mul_comm]
                  simp
                · intro j _ hjne
                  rw [← map_pow Polynomial.C,
                    show (p.1.choose j : Polynomial (Seed F)) = Polynomial.C (p.1.choose j : Seed F) from by simp,
                    mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul_X_pow,
                    if_neg (Ne.symm hjne)]
                · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
              · rw [if_neg hrp]
                apply Finset.sum_eq_zero; intro j hj
                rw [Finset.mem_range] at hj
                rw [← map_pow Polynomial.C,
                  show (p.1.choose j : Polynomial (Seed F)) = Polynomial.C (p.1.choose j : Seed F) from by simp,
                  mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul_X_pow,
                  if_neg (by omega)]
            rw [hseed_pow]
            split_ifs with hrp
            · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, Polynomial.coeff_smul,
                MvPolynomial.coeff_smul, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
                Polynomial.coeff_C_mul, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom,
                Polynomial.coeff_map, mul_comm (MvPolynomial.X i ^ (p.1 - r)) (MvPolynomial.C _),
                MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul,
                smul_eq_mul, smul_eq_mul, smul_eq_mul]
              ring
            · simp
          rw [hhasse]
          split_ifs with hrp
          · rw [map_smul, map_mul, Algebra.smul_def]
            refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
            have hres0 : residue i a b c' = 0 := by simp [ha0, residue]
            rw [hres0, map_zero, forward2Gen_zero_map_localJet]
            have h0ker := hvblk_ker (eqvSig idx).1 (eqvSig idx).2 0 (Nat.zero_le g)
            have hhasse0 : hasseY 0 (V idx) = V idx := by
              conv_lhs => rw [(V idx).as_sum, map_sum]
              conv_rhs => rw [(V idx).as_sum]
              apply Finset.sum_congr rfl; intro e _
              rw [hasseY_monomial]; simp [Finsupp.single_zero]
            rw [hhasse0] at h0ker
            exact fwdX_C_dvd_of_localTrunc_zero (algebraMap F (SeedFrac F)) L (V idx) h0ker
          · simp⟩
    refine ⟨m, vecs, by dsimp only [m, s]; omega, ?_, ?_⟩
    · rw [linearIndependent_simplePoleKer_iff]
      intro cf hc' t_idx
      set p := (eqvM t_idx).1

      have hV0 : ∑ idx : Fin s, cf (eqvM.symm (p, idx)) • V idx = 0 := by
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
          show ((0 : LocalJet F).coeff e).coeff aX = 0 from by simp]
        have hval := congrArg (fun P : SimplePoleKer F i B L D w t u g a b c' =>
          sourceCoeff2 P.1.1 e aX (Finsupp.single i p.1)) hc'
        simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, sourceCoeff2,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff,
          Polynomial.coeff_smul, smul_eq_mul] at hval
        rw [show (((0 : TrueSource2 F).coeff e).coeff aX).coeff (Finsupp.single i p.1) = 0 from by simp] at hval
        rw [← hval, ← Equiv.sum_comp eqvM.symm, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single p]
        · apply Finset.sum_congr rfl; intro idx _
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
          congr 1
          change ((V idx).coeff e).coeff aX =
            sourceCoeff2 (toSrc (eqvM (eqvM.symm (p, idx))).1 (eqvM (eqvM.symm (p, idx))).2) e aX (Finsupp.single i p.1)
          rw [Equiv.apply_symm_apply, hcoeff_toSrc, if_pos rfl]
        · intro p' _ hpne
          apply Finset.sum_eq_zero; intro idx _
          change cf (eqvM.symm (p', idx)) *
            sourceCoeff2 (toSrc (eqvM (eqvM.symm (p', idx))).1 (eqvM (eqvM.symm (p', idx))).2) e aX (Finsupp.single i p.1) = 0
          rw [Equiv.apply_symm_apply, hcoeff_toSrc]
          have hne : Finsupp.single i p.1 ≠ Finsupp.single i p'.1 := fun h =>
            hpne (Fin.ext (by simpa using (congrArg (fun f : Fin 2 →₀ ℕ => f i) h).symm))
          rw [if_neg hne, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      have h0 := Fintype.linearIndependent_iff.mp hV_li _ hV0 (eqvM t_idx).2
      rw [show (p, (eqvM t_idx).2) = eqvM t_idx from Prod.eta _, Equiv.symm_apply_apply] at h0
      exact h0
    · intro t_idx e aX sv hnz
      change sourceCoeff2 (toSrc (eqvM t_idx).1 (eqvM t_idx).2) e aX sv ≠ 0 at hnz
      rw [hcoeff_toSrc] at hnz
      split_ifs at hnz with hsv
      · exact (hV_supp (eqvM t_idx).2 e aX hnz).2.2.2
      · exact (hnz rfl).elim
  ·

    let GradeRows : Finset ((Fin 3 →₀ ℕ) × ℕ) :=
      ((triSupportFinset D w t u) ×ˢ (Finset.range L)).filter
        (fun ea => ea.2 + w = k.1 + (ea.1 1 + 2 * ea.1 2))
    let M : Fin s → GradeRows → Polynomial F := fun idx r =>
      translateYNegCoeff (V idx) r.1.1 r.1.2

    have hnzM : ∃ σ : Fin s ↪ GradeRows, (Matrix.of fun idx j => M idx (σ j)).det ≠ 0 := by

      have hli0 : LinearIndependent F (fun idx : Fin s => fun r : GradeRows => (M idx r).eval 0) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        apply Fintype.linearIndependent_iff.mp hV_li c
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
          show ((0 : LocalJet F).coeff e).coeff aX = 0 from by simp]
        by_cases hmem : (e, aX) ∈ GradeRows
        · have h0 := congrFun hc ⟨(e, aX), hmem⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, M,
            translateYNegCoeff_eval_zero] at h0
          simpa [MvPolynomial.coeff_smul, Polynomial.coeff_smul] using h0
        · apply Finset.sum_eq_zero; intro idx _
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
          have h0 : ((V idx).coeff e).coeff aX = 0 := by
            by_contra hnz
            have hs := hV_supp idx e aX hnz
            exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨mem_triSupportFinset.mpr hs.1, Finset.mem_range.mpr hs.2.2.1⟩, hs.2.2.2⟩)
          rw [h0, mul_zero]
      obtain ⟨σ, hσ⟩ := exists_det_ne_zero_of_linearIndependent _ hli0
      refine ⟨σ, fun h0 => hσ ?_⟩
      have hmap := RingHom.map_det (Polynomial.evalRingHom (0 : F)) (Matrix.of fun idx j => M idx (σ j))
      rw [h0, map_zero] at hmap
      simpa [Matrix.map] using hmap.symm

    have hM_deg (idx : Fin s) (r : GradeRows) :
        (M idx r).natDegree ≤ degV idx - (r.1.1 0 + r.1.1 1 + r.1.1 2) ∧
        (degV idx < r.1.1 0 + r.1.1 1 + r.1.1 2 → M idx r = 0) := by
      unfold M translateYNegCoeff
      constructor
      · refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun d hd => ?_⟩
        dsimp only [Function.comp_apply]
        split_ifs with h
        · by_cases hnz : ((V idx).coeff d).coeff r.1.2 = 0
          · simp [hnz]
          · have hs := hV_supp idx d r.1.2 hnz
            have hsub : d 0 - r.1.1 0 = degV idx - (r.1.1 0 + r.1.1 1 + r.1.1 2) := by omega
            rw [hsub]
            exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
        · simp
      · intro hlt
        apply Finset.sum_eq_zero; intro d hd
        split_ifs with h
        · by_cases hnz : ((V idx).coeff d).coeff r.1.2 = 0
          · simp [hnz]
          · have hs := hV_supp idx d r.1.2 hnz; omega
        · rfl
    have hdegM (σ : Fin s ↪ GradeRows) :
        (Matrix.of fun idx j => M idx (σ j)).det.natDegree ≤ gradeG D w t u L g k.1 := by
      rw [Matrix.det_apply]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun π _ => ?_⟩
      dsimp only [Function.comp_apply]
      rw [Units.smul_def, zsmul_eq_mul,
        show ((π.sign : ℤ) : Polynomial F) = Polynomial.C ((π.sign : ℤ) : F) from by simp]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      by_cases hvalid : ∀ j : Fin s, (σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2 ≤ degV (π j)
      · have hprod_le : (∏ j : Fin s, M (π j) (σ j)).natDegree ≤
            ∑ j : Fin s, (degV (π j) - ((σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2)) :=
          (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => (hM_deg (π j) (σ j)).1)

        have hsum_degV : ∑ j : Fin s, degV (π j) = gradeNum D w t u L g k.1 := by
          rw [Equiv.sum_comp π degV, ← Equiv.sum_comp eqvSig.symm]
          simp only [degV, Equiv.apply_symm_apply]
          rw [Fintype.sum_sigma]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          exact Fin.sum_univ_eq_sum_range (fun q => q * uCount w t u L g q k.1) (D + 1)

        have hsum_degR : greedyFill (fun q => cCount w t u L q k.1) D s ≤
            ∑ j : Fin s, ((σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2) := by
          apply greedyFill_le_inj D (fun r : GradeRows => r.1.1 0 + r.1.1 1 + r.1.1 2)
          · intro r
            have hr := (Finset.mem_product.mp (Finset.mem_filter.mp r.2).1).1
            exact (mem_triSupportFinset.mp hr).1
          · intro q hqD

            let proj : GradeRows → ℕ × ℕ := fun r => (r.1.1 1 + r.1.1 2, r.1.1 2)
            have hcard_le : (Finset.univ.filter (fun r : GradeRows => r.1.1 0 + r.1.1 1 + r.1.1 2 = q)).card ≤
                (colsOf q).card := by
              refine Finset.card_le_card_of_injOn proj ?_ ?_
              · intro r hr
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
                have hr2 := r.2
                simp only [GradeRows, Finset.mem_filter, Finset.mem_product, mem_triSupportFinset,
                  TriSupport, Finset.mem_range] at hr2
                simp only [Finset.mem_coe, colsOf, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_range, proj]
                refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
              · intro r1 hr1 r2 hr2 hproj
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
                have h1 := (Finset.mem_filter.mp r1.2).2
                have h2 := (Finset.mem_filter.mp r2.2).2
                have hp1 := congrArg Prod.fst hproj
                have hp2 := congrArg Prod.snd hproj
                dsimp only [proj] at hp1 hp2
                apply Subtype.ext; apply Prod.ext
                · ext idx'; fin_cases idx'
                  · change r1.1.1 0 = r2.1.1 0; omega
                  · change r1.1.1 1 = r2.1.1 1; omega
                  · change r1.1.1 2 = r2.1.1 2; omega
                · omega
            exact hcard_le
        have hsub_sum : ∑ j : Fin s, (degV (π j) - ((σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2)) +
            ∑ j : Fin s, ((σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2) =
            ∑ j : Fin s, degV (π j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hvalid j)
        unfold gradeG
        dsimp only [Matrix.of_apply, s] at hprod_le hsum_degV hsum_degR hsub_sum ⊢
        omega
      · push Not at hvalid
        obtain ⟨j0, hj0⟩ := hvalid
        have h0 : ∏ j : Fin s, M (π j) (σ j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j0) ((hM_deg (π j0) (σ j0)).2 hj0)
        simp [h0]

    obtain ⟨N, hNspan, hNli, hNdeg⟩ := poly_column_reduction M hnzM hdegM
    choose cN hcN using hNspan


    let ShiftIdx := Σ idx : Fin s, Fin (B + 1 - colDeg (N idx))
    let m := Fintype.card ShiftIdx
    let eqvM : Fin m ≃ ShiftIdx := (Fintype.equivFinOfCardEq rfl).symm
    have hm_ge : (B + 1) * s - gradeG D w t u L g k.1 ≤ m := by
      have h1 := nat_sub_sum_ge B (fun idx : Fin s => colDeg (N idx))
      rw [mul_comm s (B + 1)] at h1
      have hcard : m = ∑ idx : Fin s, (B + 1 - colDeg (N idx)) := by
        simp [m, ShiftIdx, Fintype.card_sigma]
      omega
    let polyEntryOf (x : ShiftIdx) (e : Fin 3 →₀ ℕ) (aX : ℕ) : Polynomial F :=
      if h : (e, aX) ∈ GradeRows then Polynomial.X ^ (x.2 : ℕ) * N x.1 ⟨(e, aX), h⟩ else 0
    have hpoly_deg (x : ShiftIdx) (e : Fin 3 →₀ ℕ) (aX : ℕ) : (polyEntryOf x e aX).natDegree ≤ B := by
      dsimp only [polyEntryOf]
      split_ifs with h
      · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X ^ (x.2 : ℕ)) (q := N x.1 ⟨(e, aX), h⟩)
        have h2 := Polynomial.natDegree_X_pow_le (R := F) (x.2 : ℕ)
        have h3 := natDegree_le_colDeg (N x.1) ⟨(e, aX), h⟩
        have h4 : (x.2 : ℕ) < B + 1 - colDeg (N x.1) := x.2.2
        omega
      · simp
    let toSrc (x : ShiftIdx) : TrueSource2 F :=
      ∑ r ∈ GradeRows,
        MvPolynomial.monomial r.1 (Polynomial.monomial r.2
          (embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x r.1 r.2))))
    have htoSrc_coeff (x : ShiftIdx) (e : Fin 3 →₀ ℕ) (aX : ℕ) :
        ((toSrc x).coeff e).coeff aX = embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x e aX)) := by
      dsimp only [toSrc]
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases h : (e, aX) ∈ GradeRows
      · rw [Finset.sum_eq_single (e, aX)]
        · simp
        · intro r _ hrne
          by_cases h1 : r.1 = e
          · have h2 : r.2 ≠ aX := fun h2 => hrne (Prod.ext h1 h2)
            simp [MvPolynomial.coeff_monomial, h1, Polynomial.coeff_monomial, h2]
          · simp [MvPolynomial.coeff_monomial, h1]
        · intro h'; exact (h' h).elim
      · rw [Finset.sum_eq_zero]
        · simp [polyEntryOf, h, mobiusHomog, embedUnivarSeed]
        · intro r hr
          have hrne : r ≠ (e, aX) := fun heq => h (heq ▸ hr)
          by_cases h1 : r.1 = e
          · have h2 : r.2 ≠ aX := fun h2 => hrne (Prod.ext h1 h2)
            simp [MvPolynomial.coeff_monomial, h1, Polynomial.coeff_monomial, h2]
          · simp [MvPolynomial.coeff_monomial, h1]
    have htoSrc_slice (x : ShiftIdx) : toSrc x ∈ SingleSeedSlice F i B L D w t u := by
      intro e aX sv hnz
      change (((toSrc x).coeff e).coeff aX).coeff sv ≠ 0 at hnz
      rw [htoSrc_coeff, embedUnivarSeed_coeff] at hnz
      split_ifs at hnz with ho
      · have hmem : (e, aX) ∈ GradeRows := by
          by_contra hnot
          simp [polyEntryOf, hnot, mobiusHomog] at hnz
        have hdeg_mob := mobiusHomog_natDegree_le B a b c' (polyEntryOf x e aX)
        have hsv : sv i ≤ B := by
          by_contra hgt; push Not at hgt
          exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_mob hgt))
        have hgr := Finset.mem_filter.mp hmem
        have hp := Finset.mem_product.mp hgr.1
        exact ⟨mem_triSupportFinset.mp hp.1, Finset.mem_range.mp hp.2, hsv, ho⟩
      · exact (hnz rfl).elim
    have htoSrc_ker (x : ShiftIdx) :
        (⟨toSrc x, htoSrc_slice x⟩ : SingleSeedSlice F i B L D w t u) ∈ SimplePoleKer F i B L D w t u g a b c' := by
      apply mobius_centered_mem_ker i B L D g a b c' hb V
        (fun idx e he => by
          obtain ⟨aX, haX⟩ : ∃ aX, ((V idx).coeff e).coeff aX ≠ 0 := by
            by_contra! hall; apply MvPolynomial.mem_support_iff.mp he
            apply Polynomial.ext; intro aX; simpa using hall aX
          have hs := hV_supp idx e aX haX
          have hD := (eqvSig idx).1.2; dsimp only [degV] at hs; omega)
        (fun idx r hr => hvblk_ker (eqvSig idx).1 (eqvSig idx).2 r hr)
        (fun idx => Polynomial.X ^ (x.2 : ℕ) * cN x.1 idx)
        (polyEntryOf x)
        (hpoly_deg x)
        (toSrc x)
        (htoSrc_coeff x)
      intro R _ _ u0 y z v base hbase

      have hsum_GR :
          ∑ e ∈ (toSrc x).support, ∑ aX ∈ ((toSrc x).coeff e).support,
            Polynomial.aeval u0 (polyEntryOf x e aX) * base (Polynomial.monomial aX 1) * y ^ e 0 * z ^ e 1 * v ^ e 2 =
          ∑ r ∈ GradeRows,
            Polynomial.aeval u0 (polyEntryOf x r.1 r.2) * base (Polynomial.monomial r.2 1) * y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2 := by
        let S_sup := (toSrc x).support.biUnion fun e => ((toSrc x).coeff e).support.image fun aX => (e, aX)
        have hsub : S_sup ⊆ GradeRows := by
          intro r hr
          simp only [S_sup, Finset.mem_biUnion, Finset.mem_image] at hr
          obtain ⟨e, _, aX, haX, rfl⟩ := hr
          by_contra hnot
          apply Polynomial.mem_support_iff.mp haX
          rw [htoSrc_coeff]; simp [polyEntryOf, hnot, mobiusHomog, embedUnivarSeed]
        have hL : ∑ e ∈ (toSrc x).support, ∑ aX ∈ ((toSrc x).coeff e).support,
            Polynomial.aeval u0 (polyEntryOf x e aX) * base (Polynomial.monomial aX 1) * y ^ e 0 * z ^ e 1 * v ^ e 2 =
            ∑ r ∈ S_sup,
              Polynomial.aeval u0 (polyEntryOf x r.1 r.2) * base (Polynomial.monomial r.2 1) * y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2 := by
          unfold S_sup
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro e _
            rw [Finset.sum_image]
            intro a1 _ a2 _ h; exact congrArg Prod.snd h
          · intro e1 _ e2 _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro r h1 h2; simp only [Finset.mem_image] at h1 h2
            obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
            exact hne (congrArg Prod.fst heq).symm
        rw [hL]
        refine Finset.sum_subset hsub fun r hr hnot => ?_
        have h0 : ((toSrc x).coeff r.1).coeff r.2 = 0 := by
          by_contra hnz
          apply hnot
          simp only [S_sup, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨r.1, MvPolynomial.mem_support_iff.mpr fun h => hnz (by simp [h]),
            r.2, Polynomial.mem_support_iff.mpr hnz, rfl⟩
        rw [htoSrc_coeff] at h0
        have hp0 : polyEntryOf x r.1 r.2 = 0 := by
          have hmob0 : mobiusHomog B a b c' (polyEntryOf x r.1 r.2) = mobiusHomog B a b c' 0 := by
            apply embedUnivarSeed_injective i
            rw [h0]; simp [mobiusHomog, embedUnivarSeed]
          exact mobiusHomog_injective B ha0 hb c' (hpoly_deg x r.1 r.2) (by simp) hmob0
        rw [hp0, map_zero, zero_mul, zero_mul, zero_mul, zero_mul]
      rw [hsum_GR]

      have hterm (r : (Fin 3 →₀ ℕ) × ℕ) (hr : r ∈ GradeRows) :
          Polynomial.aeval u0 (polyEntryOf x r.1 r.2) * base (Polynomial.monomial r.2 1) * y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2 =
          ∑ idx : Fin s,
            Polynomial.aeval u0 (Polynomial.X ^ (x.2 : ℕ) * cN x.1 idx) *
              (Polynomial.aeval u0 (translateYNegCoeff (V idx) r.1 r.2) *
                base (Polynomial.monomial r.2 1) * y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2) := by
        simp only [polyEntryOf, dif_pos hr, hcN x.1 ⟨r, hr⟩, Finset.mul_sum, map_sum,
          map_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro idx _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro idx _
      rw [← Finset.mul_sum]
      congr 1
      apply translateYNegCoeff_eval_identity (V idx) GradeRows _ u0 y z v base hbase
      intro d hd aX haX m hm
      have hs := hV_supp idx d aX (Polynomial.mem_support_iff.mp haX)
      simp only [GradeRows, Finset.mem_filter, Finset.mem_product, mem_triSupportFinset,
        TriSupport, Finset.mem_range, jetMon3_zero, jetMon3_one, jetMon3_two]
      have hdTri := hs.1; unfold TriSupport at hdTri
      exact ⟨⟨⟨by omega, hdTri.2.1, hdTri.2.2.1, hdTri.2.2.2⟩, hs.2.2.1⟩, hs.2.2.2⟩
    let vecs : Fin m → SimplePoleKer F i B L D w t u g a b c' := fun t_idx =>
      ⟨⟨toSrc (eqvM t_idx), htoSrc_slice (eqvM t_idx)⟩, htoSrc_ker (eqvM t_idx)⟩
    refine ⟨m, vecs, hm_ge, ?_, ?_⟩
    ·
      have hli_shift := reduced_shifts_linearIndependent (B := B) N hNli
      rw [linearIndependent_simplePoleKer_iff]
      intro cf hc' t_idx
      have hrel : ∑ x : ShiftIdx, cf (eqvM.symm x) • (fun r : GradeRows => Polynomial.X ^ (x.2 : ℕ) * N x.1 r) = 0 := by
        funext r
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
        have hdeg_sum : (∑ x : ShiftIdx, cf (eqvM.symm x) • (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)).natDegree ≤ B := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun x _ => ?_⟩
          dsimp only [Function.comp_apply]
          have h1 := Polynomial.natDegree_smul_le (cf (eqvM.symm x)) (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)
          have h2 := hpoly_deg x r.1.1 r.1.2
          simp only [polyEntryOf, dif_pos r.2] at h2
          exact h1.trans h2
        apply mobiusHomog_injective B ha0 hb c' hdeg_sum (by simp)
        apply embedUnivarSeed_injective i
        have hval := congrArg (fun P : SimplePoleKer F i B L D w t u g a b c' =>
          ((P.1.1.coeff r.1.1).coeff r.1.2)) hc'
        simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul] at hval
        rw [show ((0 : TrueSource2 F).coeff r.1.1).coeff r.1.2 = 0 from by simp] at hval
        have hmob_sum : mobiusHomog B a b c' (∑ x : ShiftIdx, cf (eqvM.symm x) • (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)) =
            ∑ x : ShiftIdx, cf (eqvM.symm x) • mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2) := by
          have hadd : ∀ s0 : Finset ShiftIdx,
              mobiusHomog B a b c' (∑ x ∈ s0, cf (eqvM.symm x) • (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)) =
                ∑ x ∈ s0, cf (eqvM.symm x) • mobiusHomog B a b c' (Polynomial.X ^ (x.2 : ℕ) * N x.1 r) := by
            intro s0; induction s0 using Finset.induction_on with
            | empty => simp [mobiusHomog]
            | insert x s0 hx ih =>
              rw [Finset.sum_insert hx, mobiusHomog_add, mobiusHomog_smul, ih, Finset.sum_insert hx]
          rw [hadd]
          apply Finset.sum_congr rfl; intro x _; simp [polyEntryOf, dif_pos r.2]
        rw [hmob_sum, show mobiusHomog B a b c' 0 = 0 from by simp [mobiusHomog],
          show embedUnivarSeed i (0 : Polynomial F) = 0 from by simp [embedUnivarSeed],
          show embedUnivarSeed i (∑ x : ShiftIdx, cf (eqvM.symm x) • mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2)) =
            ∑ x : ShiftIdx, cf (eqvM.symm x) • embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2)) from by
            simp only [embedUnivarSeed, map_sum, map_smul]]
        rw [← hval, ← Equiv.sum_comp eqvM.symm]
        apply Finset.sum_congr rfl; intro x _
        congr 1
        change embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2)) =
          ((toSrc (eqvM (eqvM.symm x))).coeff r.1.1).coeff r.1.2
        rw [Equiv.apply_symm_apply, htoSrc_coeff]
      have h0 := Fintype.linearIndependent_iff.mp hli_shift _ hrel (eqvM t_idx)
      rw [Equiv.symm_apply_apply] at h0
      exact h0
    · intro t_idx e aX sv hnz
      change (((toSrc (eqvM t_idx)).coeff e).coeff aX).coeff sv ≠ 0 at hnz
      rw [htoSrc_coeff] at hnz
      have hmem : (e, aX) ∈ GradeRows := by
        by_contra hnot; simp [polyEntryOf, hnot, mobiusHomog, embedUnivarSeed] at hnz
      exact (Finset.mem_filter.mp hmem).2
set_option maxSynthPendingDepth 16 in
theorem simple_pole_kernel_finrank_ge (F : Type) [Field F] (i : Fin 2)
    (B L D w t u g : ℕ) (a b c' : F) (hb : b ≠ 0) :
    (B + 1) * pluckerU D w t u L g - pluckerG D w t u L g ≤
      Module.finrank F (SimplePoleKer F i B L D w t u g a b c') := by
  classical

  choose mG vecsG hmG hliG hsuppG using fun k : Fin (w + L) =>
    simple_pole_grade_kernel_ge F i B L D w t u g a b c' hb k
  let AllIdx := Σ k : Fin (w + L), Fin (mG k)
  let allVecs : AllIdx → SimplePoleKer F i B L D w t u g a b c' := fun p => vecsG p.1 p.2
  let toAmb : SimplePoleKer F i B L D w t u g a b c' →ₗ[F] TrueSource2 F :=
    (SingleSeedSlice F i B L D w t u).subtype.comp (SimplePoleKer F i B L D w t u g a b c').subtype
  have hli_amb : LinearIndependent F (toAmb ∘ allVecs) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p

    have hk0 : ∑ j : Fin (mG p.1), c ⟨p.1, j⟩ • toAmb (vecsG p.1 j) = 0 := by
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX; apply MvPolynomial.ext; intro sv
      rw [show (((∑ j : Fin (mG p.1), c ⟨p.1, j⟩ • toAmb (vecsG p.1 j)).coeff e).coeff aX).coeff sv =
          ∑ j : Fin (mG p.1), c ⟨p.1, j⟩ * sourceCoeff2 (vecsG p.1 j).1.1 e aX sv from by
        simp only [toAmb, LinearMap.comp_apply, Submodule.coe_subtype, sourceCoeff2, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]]
      rw [show (((0 : TrueSource2 F).coeff e).coeff aX).coeff sv = 0 from by simp]
      by_cases hgr : aX + w = p.1.1 + (e 1 + 2 * e 2)
      · have hval := congrArg (fun P : TrueSource2 F => sourceCoeff2 P e aX sv) hc
        rw [show sourceCoeff2 (∑ q : AllIdx, c q • (toAmb ∘ allVecs) q) e aX sv =
            ∑ q : AllIdx, c q * sourceCoeff2 (vecsG q.1 q.2).1.1 e aX sv from by
          simp only [sourceCoeff2, Function.comp_apply, toAmb, LinearMap.comp_apply,
            Submodule.coe_subtype, allVecs, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
            Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]] at hval
        rw [show sourceCoeff2 (0 : TrueSource2 F) e aX sv = 0 from by simp [sourceCoeff2]] at hval
        rw [Fintype.sum_sigma] at hval
        rw [Finset.sum_eq_single p.1] at hval
        · exact hval
        · intro k' _ hkne
          apply Finset.sum_eq_zero; intro j _
          have h0 : sourceCoeff2 (vecsG k' j).1.1 e aX sv = 0 := by
            by_contra hnz
            exact hkne (Fin.ext (by have := hsuppG k' j e aX sv hnz; omega))
          rw [h0, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · apply Finset.sum_eq_zero; intro j _
        have h0 : sourceCoeff2 (vecsG p.1 j).1.1 e aX sv = 0 := by
          by_contra hnz; exact hgr (hsuppG p.1 j e aX sv hnz)
        rw [h0, mul_zero]
    have hker_toAmb : LinearMap.ker toAmb = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y h; exact Subtype.ext (Subtype.ext h)
    have hliG_amb : LinearIndependent F (fun j => toAmb (vecsG p.1 j)) :=
      (hliG p.1).map' toAmb hker_toAmb
    exact Fintype.linearIndependent_iff.mp hliG_amb (fun j => c ⟨p.1, j⟩) hk0 p.2
  have hli_all : LinearIndependent F allVecs := hli_amb.of_comp toAmb
  haveI : Module.Finite F (SingleSeedSlice F i B L D w t u) :=
    finite_singleSeedSlice F i B L D w t u
  haveI : IsNoetherian F (SingleSeedSlice F i B L D w t u) :=
    isNoetherian_of_isNoetherianRing_of_finite F _
  haveI : Module.Finite F (SimplePoleKer F i B L D w t u g a b c') :=
    Module.Finite.of_injective (SimplePoleKer F i B L D w t u g a b c').subtype Subtype.val_injective
  have hcard_le : Fintype.card AllIdx ≤ Module.finrank F (SimplePoleKer F i B L D w t u g a b c') :=
    hli_all.fintype_card_le_finrank
  have hsum_ge : (B + 1) * pluckerU D w t u L g - pluckerG D w t u L g ≤ Fintype.card AllIdx := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h1 : ∑ k : Fin (w + L), ((B + 1) * gradeU D w t u L g k.1 - gradeG D w t u L g k.1) ≤
        ∑ k : Fin (w + L), mG k :=
      Finset.sum_le_sum fun k _ => hmG k
    have h2 : ∑ k : Fin (w + L), ((B + 1) * gradeU D w t u L g k.1) ≤
        (∑ k : Fin (w + L), ((B + 1) * gradeU D w t u L g k.1 - gradeG D w t u L g k.1)) +
        ∑ k : Fin (w + L), gradeG D w t u L g k.1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => by omega
    have hU : ∑ k : Fin (w + L), ((B + 1) * gradeU D w t u L g k.1) = (B + 1) * pluckerU D w t u L g := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]; rfl
    have hG : ∑ k : Fin (w + L), gradeG D w t u L g k.1 = pluckerG D w t u L g := by
      rw [Fin.sum_univ_eq_sum_range]; rfl
    omega
  exact hsum_ge.trans hcard_le
end SimplePoleKerSec
end
end Koala7000.Plucker
end
