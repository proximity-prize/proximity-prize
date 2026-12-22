import ProximityPrize.SubmissionLower.GraphCount7044

/- We reuse the separant and invariant trajectory arguments of
StaticSurface7000.static_surface_irred_count. The regular noninvariant
points are instead charged on the graph of the third derivative. -/
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Graph

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (OfDim sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal positiveDiagonal_apply)
open Low48BentCycle (diagonalExponents mixedDegree)
open Koala6971.Order2 (Source2 hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Bezout3Cap (toGeo5 ext5 ext5_colon ext5_sup_span LengthAt4 DimLE4 OfDim4
  dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7000.StaticDiff
open Koala7000.StaticSurface
open scoped Polynomial BigOperators Pointwise

noncomputable section
/-- If `I : Ideal (MvPolynomial σ F)` has `natDegree (affineHilbertPolynomial I) ≤ r` (`1 ≤ r`) and `H`
avoids every minimal prime `P` of `I`, then `natDegree (affineHilbertPolynomial (I ⊔ ⟨H⟩)) ≤ r - 1`. -/
private lemma natDegree_cut_le_pred_of_not_mem_minimalPrimes {F σ : Type*} [Field F] [Finite σ]
    {I : Ideal (MvPolynomial σ F)} {r : ℕ} (hr : 1 ≤ r)
    (hI : (MvPolynomial.affineHilbertPolynomial I).natDegree ≤ r)
    {H : MvPolynomial σ F} (hH : ∀ P ∈ I.minimalPrimes, H ∉ P) :
    (MvPolynomial.affineHilbertPolynomial (I ⊔ Ideal.span {H})).natDegree ≤ r - 1 := by
  classical
  let J := I ⊔ Ideal.span {H}
  by_cases hJ : J = ⊤
  · change (MvPolynomial.affineHilbertPolynomial J).natDegree ≤ r - 1
    rw [hJ, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero]; exact Nat.zero_le _
  let S := J.minimalPrimesFinset
  -- Every minimal prime `Q` of `J` has `natDegree (affineHilbertPolynomial Q) ≤ r - 1`.
  have hQ_deg : ∀ Q ∈ S, (MvPolynomial.affineHilbertPolynomial Q).natDegree ≤ r - 1 := fun Q hQ => by
    have hQm : J.IsMinimalPrime Q := Ideal.mem_minimalPrimesFinset.mp hQ
    have : Q.IsPrime := hQm.1.1
    obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le (show I ≤ Q from le_sup_left.trans hQm.1.2)
    have hPH_le : P ⊔ Ideal.span {H} ≤ Q :=
      sup_le hPQ ((Ideal.span_singleton_le_iff_mem _).mpr (hQm.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self H))))
    have hP_deg : (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ r :=
      (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hPmin.1.2).trans hI
    have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hPmin.1.1 (hH P hPmin) (b := H.totalDegree) le_rfl).1
    exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hPH_le).trans (by omega)
  -- Express `J.radical = ⨅ Q ∈ S, Q` and bound `affineHilbertFunction J.radical N ≤ ∑ Q ∈ S, affineHilbertFunction Q N`.
  have hrad_eq : J.radical = ⨅ Q ∈ S, Q := by
    apply le_antisymm
    · refine le_iInf₂ fun Q hQ => ?_
      have hQm := Ideal.mem_minimalPrimesFinset.mp hQ
      exact hQm.1.1.radical_le_iff.mpr hQm.1.2
    · rw [Ideal.radical_eq_sInf]
      refine le_sInf fun Q hQ => ?_
      have : Q.IsPrime := hQ.2
      obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le hQ.1
      exact (iInf₂_le P (Ideal.mem_minimalPrimesFinset.mpr hPmin)).trans hPQ
  have hfunc_le : ∀ N : ℕ, MvPolynomial.affineHilbertFunction J.radical N ≤
      ∑ Q ∈ S, MvPolynomial.affineHilbertFunction Q N := fun N => by
    let φ : MvPolynomial.quotientDegreeLE J.radical N →ₗ[F] (Q : S) → MvPolynomial.quotientDegreeLE Q.1 N :=
      { toFun := fun x Q =>
          ⟨Ideal.Quotient.factor (hrad_eq ▸ iInf₂_le Q.1 Q.2) x.1, by
            obtain ⟨p, hp, hpx⟩ := x.2
            exact ⟨p, hp, by rw [← hpx]; rfl⟩⟩
        map_add' := fun x y => by ext Q; exact map_add _ _ _
        map_smul' := fun c x => by
          ext Q
          change Ideal.Quotient.factor _ (c • x.1) = c • Ideal.Quotient.factor _ x.1
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl }
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      obtain ⟨px, hpx⟩ := Ideal.Quotient.mk_surjective x.1
      obtain ⟨py, hpy⟩ := Ideal.Quotient.mk_surjective y.1
      rw [← hpx, ← hpy, Ideal.Quotient.eq, hrad_eq, Ideal.mem_iInf]
      intro Q
      rw [Ideal.mem_iInf]
      intro hQ
      have hQeq := congrArg (fun f : (Q : S) → MvPolynomial.quotientDegreeLE Q.1 N => (f ⟨Q, hQ⟩).1) hxy
      change Ideal.Quotient.factor _ x.1 = Ideal.Quotient.factor _ y.1 at hQeq
      rw [← hpx, ← hpy] at hQeq
      exact Ideal.Quotient.eq.mp hQeq
    haveI : ∀ Q : S, Module.Free F (MvPolynomial.quotientDegreeLE Q.1 N) :=
      fun _ => Module.Free.of_divisionRing _ _
    have hfin := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rw [Module.finrank_pi_fintype] at hfin
    exact hfin.trans_eq (Finset.sum_coe_sort S (fun Q => Module.finrank F (MvPolynomial.quotientDegreeLE Q N)))
  -- Compare Hilbert polynomials for large `N`: `P_rad(N) ≤ (∑ Q ∈ S, P_Q)(N)` forces `natDegree P_rad ≤ r - 1`!
  rw [← MvPolynomial.natDegree_affineHilbertPolynomial_radical J]
  have hrad_ne_top : J.radical ≠ ⊤ := fun htop => hJ (Ideal.radical_eq_top.mp htop)
  let PR := MvPolynomial.affineHilbertPolynomial J.radical
  let PS := ∑ Q ∈ S, MvPolynomial.affineHilbertPolynomial Q
  have hPS_deg : PS.natDegree ≤ r - 1 :=
    (Polynomial.natDegree_sum_le S _).trans (Finset.sup_le fun Q hQ => hQ_deg Q hQ)
  have hev_PR := MvPolynomial.eventually_eval_affineHilbertPolynomial J.radical
  have hev_PS : ∀ᶠ N : ℕ in Filter.atTop,
      PS.eval (N : ℚ) = ∑ Q ∈ S, (MvPolynomial.affineHilbertFunction Q N : ℚ) := by
    have hall : ∀ᶠ N : ℕ in Filter.atTop, ∀ Q ∈ S,
        (MvPolynomial.affineHilbertPolynomial Q).eval (N : ℚ) = (MvPolynomial.affineHilbertFunction Q N : ℚ) :=
      Filter.eventually_all_finset S |>.mpr fun Q _ => MvPolynomial.eventually_eval_affineHilbertPolynomial Q
    filter_upwards [hall] with N hN
    dsimp only [PS]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun Q hQ => hN Q hQ
  have hev_le : ∀ᶠ N : ℕ in Filter.atTop, PR.eval (N : ℚ) ≤ PS.eval (N : ℚ) := by
    filter_upwards [hev_PR, hev_PS] with N hPR hPS
    rw [hPR, hPS]
    exact_mod_cast hfunc_le N
  by_contra hgt
  push Not at hgt
  change r - 1 < PR.natDegree at hgt
  have hlt_deg : PS.degree < PR.degree := Polynomial.degree_lt_degree (by omega)
  have hdiff_lc : (PR - PS).leadingCoeff = PR.leadingCoeff := Polynomial.leadingCoeff_sub_of_degree_lt hlt_deg
  have hdiff_pos : 0 < (PR - PS).leadingCoeff := hdiff_lc ▸ MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos hrad_ne_top
  have hdiff_natDeg : (PR - PS).natDegree = PR.natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)
  have htend : Filter.Tendsto (fun N : ℕ => (PR - PS).eval (N : ℚ)) Filter.atTop Filter.atTop :=
    (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := PR - PS) (by
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.leadingCoeff_zero] at hdiff_pos; linarith),
        hdiff_natDeg]; exact_mod_cast (show 1 ≤ PR.natDegree by omega)) hdiff_pos.le).comp
      (Filter.tendsto_atTop_atTop.mpr fun q : ℚ => ⟨Nat.ceil q, fun n hn => (Nat.le_ceil q).trans (by exact_mod_cast hn)⟩)
  have hev_pos : ∀ᶠ N : ℕ in Filter.atTop, (0 : ℚ) < (PR - PS).eval (N : ℚ) :=
    htend.eventually (Filter.eventually_gt_atTop 0)
  obtain ⟨N, hNle, hNpos⟩ := (hev_le.and hev_pos).exists
  rw [Polynomial.eval_sub] at hNpos
  linarith

/-- Over any infinite field `F`, given a finite set of proper ideals `Ps` and an affine family `f a = L - C a * s`
where `s ∉ P` for every `P ∈ Ps`, the set of bad scalars `{ a | ∃ P ∈ Ps, L - C a * s ∈ P }` is finite
(at most one scalar per prime `P ∈ Ps`). -/
private lemma exists_scalar_avoiding_primes {F σ : Type*} [Field F] [Infinite F]
    (Ps : Finset (Ideal (MvPolynomial σ F))) (hPs : ∀ P ∈ Ps, P.IsPrime)
    (L s : MvPolynomial σ F) (hs : ∀ P ∈ Ps, s ∉ P) :
    ∃ bad : Finset F, ∀ a : F, a ∉ bad → ∀ P ∈ Ps, L - MvPolynomial.C a * s ∉ P := by
  classical
  have huniq : ∀ P ∈ Ps, ∀ a1 a2 : F, L - MvPolynomial.C a1 * s ∈ P → L - MvPolynomial.C a2 * s ∈ P → a1 = a2 := by
    intro P hP a1 a2 h1 h2
    have hdiff : MvPolynomial.C (a2 - a1) * s ∈ P := by
      have : MvPolynomial.C (a2 - a1) * s = (L - MvPolynomial.C a1 * s) - (L - MvPolynomial.C a2 * s) := by
        rw [map_sub]; ring
      rw [this]; exact Ideal.sub_mem P h1 h2
    rcases (hPs P hP).mem_or_mem hdiff with hC | hsP
    · by_contra hne
      have hu : IsUnit (MvPolynomial.C (a2 - a1) : MvPolynomial σ F) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))).map MvPolynomial.C
      exact (hPs P hP).ne_top (Ideal.eq_top_of_isUnit_mem P hC hu)
    · exact (hs P hP hsP).elim
  let pick (P : Ideal (MvPolynomial σ F)) : Finset F :=
    if h : ∃ a : F, L - MvPolynomial.C a * s ∈ P then {Classical.choose h} else ∅
  refine ⟨Ps.biUnion pick, fun a ha P hP hmem => ha ?_⟩
  refine Finset.mem_biUnion.mpr ⟨P, hP, ?_⟩
  have hex : ∃ b : F, L - MvPolynomial.C b * s ∈ P := ⟨a, hmem⟩
  dsimp only [pick]
  rw [dite_eq_left hex, Finset.mem_singleton]
  exact huniq P hP a (Classical.choose hex) hmem (Classical.choose_spec hex)

def total (P : Cap4) (k : ℕ) : ℚ :=
  5 * (Cstat k : ℚ) * (J4 P : ℚ) + ((k : ℚ)+1) * k * (mix P : ℚ)

/-- Generic proper static curve cut on an irreducible `z`-free surface `R = 0` cut by `S ∉ SR`:
`|Γ_sep| ≤ Cstat k * M4 P P PS`. -/
theorem graph_separant_boundS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_lo : b7000 ≤ k) (hk_hi : k ≤ b7000 + 4431)
    {P PS : Cap4} (hCh : Chamber4 P) (hChS : Chamber4 PS) (hu1 : 1 ≤ P.2.2.1) (hPlt : P.1 < p7000)
    {R S : Poly4} (hRirr : Irreducible R) (hRcap : HasCap4 R (P, 0))
    (hS_cap : HasCap4 S (PS, 0)) (hS_not_SR : S ∉ staticSurfaceIdeal R)
    {Γ_sep : Finset α} (hsub : Γ_sep ⊆ Γ)
    (honR : ∀ γ ∈ Γ_sep, MvPolynomial.eval (staticJetPointS F γ) R = 0)
    (honS : ∀ γ ∈ Γ_sep, MvPolynomial.eval (staticJetPointS F γ) S = 0) :
    (Γ_sep.card : ℚ) ≤ (Cstat k : ℚ) * (M4 P P PS : ℚ) := by
  classical
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hd1 : 1 ≤ P.1 := by rcases P with ⟨d, t, u, w⟩; unfold Chamber4 at hCh; dsimp only at hu1 hCh ⊢; omega
  have ht1 : 1 ≤ P.2.1 := by rcases P with ⟨d, t, u, w⟩; unfold Chamber4 at hCh; dsimp only at hu1 hCh ⊢; omega
  have hw2 : 2 ≤ P.2.2.2 := by rcases P with ⟨d, t, u, w⟩; unfold Chamber4 at hCh; dsimp only at hu1 hCh ⊢; omega
  have hw1 : 1 ≤ P.2.2.2 := by omega
  have hCstat_nonneg : (0 : ℚ) ≤ (Cstat k : ℚ) := Nat.cast_nonneg _
  obtain ⟨hSR_prime, hSR_dim, hSR_dimLE, _⟩ := staticSurfaceIdeal_isPrime_and_dim hRirr hRZ
  let SR := staticSurfaceIdeal R
  have honSR : ∀ γ ∈ Γ_sep, SR ≤ pointKer4 (staticJetPointS F γ) := fun γ hγ => by
    dsimp only [SR]
    rw [staticSurfaceIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact RingHom.mem_ker.mpr (honR γ hγ)
    · exact RingHom.mem_ker.mpr (by simp [staticJetPointS, polyJetPoint])
  let Jsep := SR ⊔ Ideal.span {S}
  let Ts := Jsep.minimalPrimesFinset
  have hcov : Γ_sep ⊆ Ts.biUnion fun C => Γ_sep.filter fun γ => C ≤ pointKer4 (staticJetPointS F γ) := by
    intro γ hγ
    have hle : Jsep ≤ pointKer4 (staticJetPointS F γ) :=
      sup_le (honSR γ hγ) ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (honS γ hγ)))
    have : (pointKer4 (staticJetPointS F γ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨C, hCmin, hCle⟩ := Ideal.exists_minimalPrimes_le hle
    exact Finset.mem_biUnion.mpr ⟨C, Ideal.mem_minimalPrimesFinset.mpr hCmin, Finset.mem_filter.mpr ⟨hγ, hCle⟩⟩
  have hcard_le : (Γ_sep.card : ℚ) ≤
      ∑ C ∈ Ts, ((Γ_sep.filter fun γ => C ≤ pointKer4 (staticJetPointS F γ)).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  let cs : Fin 4 → Class4 := ![(P, 0), (P, 0), (PS, 0), UClass4]
  have hcs_ch : ∀ i, Chamber4 (cs i).1 := fun i => by fin_cases i <;> [exact hCh; exact hCh; exact hChS; exact chamber4_U]
  have hcs_cov : CoversCoords4 cs := by
    refine ⟨⟨0, hd1⟩, ⟨0, ht1, hw1, hd1⟩, ⟨0, hu1, ht1, hw1, hd1⟩, ⟨3, by simp [cs, UClass4]⟩⟩
  have hdiv := divisorBound4_poly4 hcs_cov SR {1} 2 hSR_prime (by decide) (by simpa using hSR_dimLE)
    S (by simpa [cs] using hS_cap) hS_not_SR Ts id (fun _ => 1) (Set.injOn_id _)
    (fun C hC => ⟨Ideal.mem_minimalPrimesFinset.mp hC, one_le_lengthAt4 (Ideal.mem_minimalPrimesFinset.mp hC)⟩)
  have hsurf := mixedDeg4_staticSurfaceIdeal_le hcs_ch hRirr hRZ (by simpa [cs] using hRcap)
    (by simpa [cs] using hasCap4_X_3)
  have hI4 : (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) = (M4 P P PS : ℚ) := by
    have h1 : I4 (P, 0) (P, 0) (PS, 0) UClass4 = M4 P P PS := by
      unfold I4 UClass4; simp
    exact_mod_cast h1
  have hsum_deg : ∑ C ∈ Ts, curveDeg4 C (P, 0) ≤ (M4 P P PS : ℚ) := by
    have h1 : ∑ C ∈ Ts, ((1 : ℕ) : ℚ) * mixedDeg4 cs C {1} = ∑ C ∈ Ts, curveDeg4 C (P, 0) := by
      refine Finset.sum_congr rfl fun C hC => ?_
      have hCm := Ideal.mem_minimalPrimesFinset.mp hC
      have hdimC : DimLE4 C 1 := by
        have hcut := natDegree_ext5_principalCut hSR_prime hS_not_SR hCm
        rw [natDegree_affineHilbertPolynomial_ext5_eq SR, hSR_dim] at hcut
        exact (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by omega)
      rw [Nat.cast_one, one_mul, mixedDeg4_curve_eq_curveDeg4_at hdimC hcs_ch (i := 1) (by
        simp only [cs, Equiv.swap_apply_def, Fin.reduceEq, ite_true, ite_false, leClass4, leCap4,
          addClass4, addCap4, unitClass4, unitCap4, UClass4, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩)]; rfl
    simp only [id_eq] at hdiv
    rw [h1] at hdiv
    have hset : insert (2 : Fin 4) ({1} : Finset (Fin 4)) = {1, 2} := by decide
    rw [hset] at hdiv
    exact hdiv.trans (hsurf.trans (le_of_eq hI4))
  refine hcard_le.trans ?_
  calc ∑ C ∈ Ts, ((Γ_sep.filter fun γ => C ≤ pointKer4 (staticJetPointS F γ)).card : ℚ)
      ≤ ∑ C ∈ Ts, (Cstat k : ℚ) * curveDeg4 C (P, 0) := by
        refine Finset.sum_le_sum fun C hC => ?_
        have hCm := Ideal.mem_minimalPrimesFinset.mp hC
        have hcut := natDegree_ext5_principalCut hSR_prime hS_not_SR hCm
        rw [natDegree_affineHilbertPolynomial_ext5_eq SR, hSR_dim] at hcut
        have hdimC : DimLE4 C 1 := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by omega)
        have hnd0 : ¬ DimLE4 C 0 := fun h0 => by
          have := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 0).mp h0; omega
        let Γ_C := Γ_sep.filter fun γ => C ≤ pointKer4 (staticJetPointS F γ)
        by_cases hemp : Γ_C = ∅
        · change (Γ_C.card : ℚ) ≤ _
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg hCstat_nonneg (mixedDeg4_nonneg _ C {0} (by simpa using hdimC))
        · obtain ⟨γ0, hγ0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hdeg1 : 1 ≤ curveDeg4 C (P, 0) := by
            have hJ0 : 1 ≤ curveDeg4 C J0Class4 :=
              one_le_curveDeg4_J0_of_vertical hCm.isPrime hdimC hnd0 (Finset.mem_filter.mp hγ0).2 (by
                have hX3 : MvPolynomial.X 3 ∈ C :=
                  hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
                simpa [staticJetPointS, polyJetPoint] using hX3)
            exact hJ0.trans (curveDeg4_mono hdimC chamber4_J0 hCh (leClass4_mk hd1 ht1 hu1 hw2 le_rfl))
          exact static_curve_count_of_memS F hk_lo hk_hi hCm.isPrime hdimC hCh hPlt hdeg1 hRirr.ne_zero
            hRcap (hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))))
            ((Finset.filter_subset _ _).trans hsub)
            (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    _ = (Cstat k : ℚ) * ∑ C ∈ Ts, curveDeg4 C (P, 0) := (Finset.mul_sum _ _ _).symm
    _ ≤ (Cstat k : ℚ) * (M4 P P PS : ℚ) := mul_le_mul_of_nonneg_left hsum_deg hCstat_nonneg

theorem graph_surface_boundS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_lo : b7000 ≤ k) (hk_hi : k ≤ b7000 + 4431)
    {P : Cap4} (hCh : Chamber4 P) (hu1 : 1 ≤ P.2.2.1) (hPlt : P.1 < p7000)
    {R : Poly4} (hRirr : Irreducible R) (hRcap : HasCap4 R (P, 0))
    (hRE : 1 ≤ R.degreeOf 2) (hwt : TrueWeightLT R k p7000)
    {Γ_R : Finset α} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPointS F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ total P k := by
  classical
  have hk3 : 3 ≤ k := by dsimp only [b7000] at hk_lo; omega
  have hkp : k < p7000 := by dsimp only [b7000, p7000] at hk_hi ⊢; omega
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hd1 : 1 ≤ P.1 := by rcases P with ⟨d, t, u, w⟩; unfold Chamber4 at hCh; dsimp only at hu1 hCh ⊢; omega
  have ht1 : 1 ≤ P.2.1 := by rcases P with ⟨d, t, u, w⟩; unfold Chamber4 at hCh; dsimp only at hu1 hCh ⊢; omega
  have hw2 : 2 ≤ P.2.2.2 := by rcases P with ⟨d, t, u, w⟩; unfold Chamber4 at hCh; dsimp only at hu1 hCh ⊢; omega
  have hw1 : 1 ≤ P.2.2.2 := by omega
  have hJ4_pos : (1 : ℚ) ≤ (J4 P : ℚ) := by
    have hle : leCap4 ray3 P := ⟨hd1, ht1, hu1, hw2⟩
    have hmono := J4_mono chamber4_ray3 hCh hle
    have hray3 : J4 ray3 = 1 := by decide
    rw [hray3] at hmono
    exact_mod_cast hmono
  have h4k_le : (4 * k : ℚ) ≤ (Cstat k : ℚ) := by
    have : 4 * k ≤ Cstat k := le_max_left _ _
    exact_mod_cast this
  have hCstat_nonneg : (0 : ℚ) ≤ (Cstat k : ℚ) := Nat.cast_nonneg _
  have hdeg_le : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ k := fun γ hγ => by
    rw [liftPoly, Polynomial.natDegree_map]; exact F.deg_le γ hγ
  obtain ⟨hSR_prime, hSR_dim, hSR_dimLE, hSR_ofDim⟩ := staticSurfaceIdeal_isPrime_and_dim hRirr hRZ
  let SR := staticSurfaceIdeal R
  let S := sepH 2 R
  have hS_cap : HasCap4 S (P, 0) := by
    rcases P with ⟨d, t, u, w⟩
    exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hRcap)
  have hS_not_SR : S ∉ SR := by
    have hRdeg2_lt : R.degreeOf 2 < p7000 := by
      have hle : R.degreeOf 2 ≤ P.2.2.1 := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro m hm; exact (hRcap m hm).2.1
      have : P.2.2.1 ≤ P.1 := by rcases P with ⟨d, t, u, w⟩; unfold Chamber4 at hCh; dsimp only at *; omega
      omega
    have hcharB : CharP BaseField p7000 := by
      have hK : CharP K p7000 := by unfold p7000; infer_instance
      have hL : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
      have hLP : CharP (Polynomial L) p7000 := inferInstance
      exact charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial L) BaseField) p7000
    have hp2_ne : MvPolynomial.pderiv 2 R ≠ 0 := by
      have hne_s : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hRirr.ne_zero
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun m : Fin 4 →₀ ℕ => m 2)
      have hm2 : m 2 = R.degreeOf 2 := by rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]; exact hmax.symm
      intro h0
      have hc := congrArg (fun p : Poly4 => p.coeff (m - Finsupp.single 2 1)) h0
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at hc
      have hsub : m - Finsupp.single 2 1 + Finsupp.single 2 1 = m := by
        ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : (2 : Fin 4) = j
        · subst hj; rw [ite_eq_left rfl]; omega
        · rw [ite_eq_right hj]; omega
      rw [hsub] at hc
      have hm2_cast : ((m 2 : ℕ) : BaseField) ≠ 0 := by
        intro hz
        have hdvd := (CharP.cast_eq_zero_iff BaseField p7000 (m 2)).mp hz
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hne_m : R.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hmul0 : R.coeff m * (((m - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2 + 1 : ℕ) : BaseField) = 0 := by
        simpa using hc
      have hstep : (m - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2 + 1 = m 2 := by simp; omega
      rw [hstep] at hmul0
      exact (mul_eq_zero.mp hmul0).elim hne_m hm2_cast
    have hS_ne : S ≠ 0 := by
      dsimp only [S, sepH]; rw [ite_eq_right (by decide)]
      intro h0
      have := congrArg (MvPolynomial.C (2 : BaseField) * ·) h0
      rw [mul_zero, ← mul_assoc, ← map_mul, mul_inv_cancel₀ two_ne_zero_baseField, map_one, one_mul] at this
      exact hp2_ne this
    have hS_deg2 : S.degreeOf 2 < R.degreeOf 2 := by
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff (show (0 : ℕ) < R.degreeOf 2 by omega)]
      intro m hm
      dsimp only [S, sepH] at hm; rw [ite_eq_right (by decide)] at hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv] at hm
      have hmem : m + Finsupp.single 2 1 ∈ R.support := MvPolynomial.mem_support_iff.mpr fun h0 => hm (by simp [h0])
      have hle : (m + Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2 ≤ R.degreeOf 2 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hmem
      simp at hle; omega
    intro hS_in
    let ev3 : Poly4 →ₐ[BaseField] Poly4 := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
    have hev3_zf : ∀ f : Poly4, IsZFree f → ev3 f = f := fun f hf => by
      conv_rhs => rw [← f.support_sum_monomial_coeff]
      conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm3 : m 3 = 0 := hf m hm
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_four, hm3, pow_zero, mul_one]; simp [ev3]
    dsimp only [SR] at hS_in
    rw [staticSurfaceIdeal, Ideal.mem_span_pair] at hS_in
    obtain ⟨a, b, hab⟩ := hS_in
    have hdiv := congrArg ev3 hab
    rw [hev3_zf S (isZFree_sepH 2 hRZ), map_add, map_mul, map_mul, hev3_zf R hRZ,
      show ev3 (MvPolynomial.X 3) = 0 by simp [ev3], mul_zero, add_zero] at hdiv
    have ha_ne : ev3 a ≠ 0 := fun h0 => hS_ne (by rw [← hdiv, h0, zero_mul])
    have hmul := MvPolynomial.degreeOf_mul_eq (n := (2 : Fin 4)) ha_ne hRirr.ne_zero
    rw [hdiv] at hmul; omega
  have honSR : ∀ γ ∈ Γ_R, SR ≤ pointKer4 (staticJetPointS F γ) := fun γ hγ => by
    dsimp only [SR]
    rw [staticSurfaceIdeal, Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact RingHom.mem_ker.mpr (honR γ hγ)
    · exact RingHom.mem_ker.mpr (by simp [staticJetPointS, polyJetPoint])
  let Γ_sep := Γ_R.filter fun γ => MvPolynomial.eval (staticJetPointS F γ) S = 0
  let Γ_reg := Γ_R.filter fun γ => MvPolynomial.eval (staticJetPointS F γ) S ≠ 0
  have hpart : Γ_R.card = Γ_sep.card + Γ_reg.card := by
    have := Finset.card_filter_add_card_filter_not (s := Γ_R)
      (p := fun γ => MvPolynomial.eval (staticJetPointS F γ) S = 0)
    exact this.symm
  have hsep_bound : (Γ_sep.card : ℚ) ≤ (Cstat k : ℚ) * (J4 P : ℚ) := by
    have h := graph_separant_boundS F hk_lo hk_hi hCh hCh hu1 hPlt hRirr hRcap hS_cap hS_not_SR
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => honR γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    rwa [M4_diag] at h
  -- Step 2: Regular locus `Γ_reg`! Split on whether `B_{k-1} = numH 2 R (k - 1) ∈ SR`!
  let Bk1 := numH 2 R (k - 1)
  have hBk1_cap : HasCap4 Bk1 (scaleClass4 (2 * (k - 1)) (P, 0)) := by
    rcases P with ⟨d, t, u, w⟩
    dsimp only at hd1 ht1 hu1 hw1
    have h2sub : 2 * (k - 1) - 1 + 1 = 2 * (k - 1) := by omega
    exact hasCap4_mono
      (leClass4_mk (by dsimp [scaleClass4, scaleCap4]; nlinarith)
        (by dsimp [scaleClass4, scaleCap4]; nlinarith)
        (by dsimp [scaleClass4, scaleCap4]; nlinarith)
        (by dsimp [scaleClass4, scaleCap4]; nlinarith) le_rfl)
      (hasCap4_numH_2 hd1 ht1 hu1 hw1 hRcap (k - 1) (by omega))

  have hmpos : 0 ≤ (mix P : ℚ) := by
    have hn : (0:ℚ) ≤ M4 P P ray3 := by exact_mod_cast M4_nonneg hCh hCh chamber4_ray3
    unfold mix
    push_cast
    linarith
  have hmix : 0 ≤ ((k:ℚ)+1) * k * (mix P : ℚ) := by positivity
  have hreg_bound : (Γ_reg.card : ℚ) ≤ 4 * (Cstat k : ℚ) * (J4 P : ℚ) +
      ((k : ℚ)+1) * k * (mix P : ℚ) := by
    by_cases hBk1_in : Bk1 ∈ SR
    · -- **CASE 2 (`B_{k-1} ∈ SR`):** Unified `r = 2` trajectory + two generic linear cuts + `surface_family_count`!
      obtain ⟨A_L, hA_prime, hA_dim, hS_not_A, honA, _, hfin_cut2⟩ :=
        invariant_trajectory_char_pS F hk_lo hk_hi hRirr hRZ hwt hSR_prime le_rfl hS_not_SR hBk1_in
          (flowH_preserves_staticSurfaceIdeal R) (Or.inr rfl) hSR_dim (fun h => by omega)
      let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
      let LX : MvPolynomial (Fin (k + 1)) BaseField :=
        ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
      let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
      have hLX_hom : LX.IsHomogeneous 1 := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
        simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (xB ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
      have hInf_B : Infinite BaseField :=
        Infinite.of_injective (algebraMap L BaseField)
          ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)
      -- First cut `a1 : BaseField` avoiding minimal primes of `A ⊔ ⟨φP S⟩` and `SR ⊔ ⟨S⟩`!
      have hX0_not_SR : ∀ a1 : BaseField, MvPolynomial.X 0 - MvPolynomial.C a1 ∉ SR := by
        intro a1 hmem
        let ev3 : Poly4 →ₐ[BaseField] Poly4 := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
        have hev3_zf : ∀ f : Poly4, IsZFree f → ev3 f = f := fun f hf => by
          conv_rhs => rw [← f.support_sum_monomial_coeff]
          conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm3 : m 3 = 0 := hf m hm
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_four, hm3, pow_zero, mul_one]; simp [ev3]
        dsimp only [SR] at hmem
        rw [staticSurfaceIdeal, Ideal.mem_span_pair] at hmem
        obtain ⟨a, b, hab⟩ := hmem
        have hdiv := congrArg ev3 hab
        have hX0_zf : IsZFree (MvPolynomial.X 0 - MvPolynomial.C a1) :=
          isZFree_sub (fun m hm => by rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm; simp) (isZFree_C _)
        rw [hev3_zf _ hX0_zf, map_add, map_mul, map_mul, hev3_zf R hRZ,
          show ev3 (MvPolynomial.X 3) = 0 by simp [ev3], mul_zero, add_zero] at hdiv
        have hX0_ne : (MvPolynomial.X 0 - MvPolynomial.C a1 : Poly4) ≠ 0 := fun h0 => by
          have hc := congrArg (fun p : Poly4 => p.coeff (Finsupp.single 0 1)) h0
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', MvPolynomial.coeff_C, ite_eq_left rfl,
            ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), sub_zero,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          exact one_ne_zero hc
        have ha_ne : ev3 a ≠ 0 := fun h0 => hX0_ne (by rw [← hdiv, h0, zero_mul])
        have hmul := MvPolynomial.degreeOf_mul_eq (n := (2 : Fin 4)) ha_ne hRirr.ne_zero
        have hdeg0 : (MvPolynomial.X 0 - MvPolynomial.C a1 : Poly4).degreeOf 2 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro m hm
          by_contra hm2
          have hm_neX : m ≠ Finsupp.single 0 1 := fun h => hm2 (by rw [h]; simp)
          have hm_ne0 : m ≠ 0 := fun h => hm2 (by rw [h]; simp)
          exact MvPolynomial.mem_support_iff.mp hm (by
            rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', MvPolynomial.coeff_C,
              ite_eq_right (Ne.symm hm_neX), ite_eq_right (Ne.symm hm_ne0), sub_self])
        rw [hdiv, hdeg0] at hmul; omega
      -- Put `A` itself together with minimal primes of `A ⊔ ⟨φP S⟩` into `PsA1`.
      let PsA1 : Finset (Ideal (MvPolynomial (Fin (k + 1)) BaseField)) :=
        insert A (A ⊔ Ideal.span {jetCoeffAlgHom k S}).minimalPrimesFinset
      obtain ⟨badA1, hbadA1⟩ := exists_scalar_avoiding_primes PsA1
        (fun Q hQ => by
          rcases Finset.mem_insert.mp hQ with rfl | hQm
          · exact hA_prime
          · exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime)
        LX 1 (fun Q hQ h1 => (by
          rcases Finset.mem_insert.mp hQ with rfl | hQm
          · exact hA_prime.ne_top (Ideal.eq_top_of_isUnit_mem A h1 isUnit_one)
          · exact (Ideal.mem_minimalPrimesFinset.mp hQm).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)))
      obtain ⟨a1, ha1⟩ := Set.Infinite.nonempty (Set.infinite_univ.sdiff badA1.finite_toSet)
      have ha1_not : a1 ∉ badA1 := ha1.2
      have hLX_nA : LX - MvPolynomial.C a1 ∉ A := by
        simpa [mul_one] using hbadA1 a1 ha1_not A (Finset.mem_insert_self _ _)
      have hLX_nAS : ∀ Q ∈ (A ⊔ Ideal.span {jetCoeffAlgHom k S}).minimalPrimes, LX - MvPolynomial.C a1 ∉ Q :=
        fun Q hQ => by simpa [mul_one] using hbadA1 a1 ha1_not Q (Finset.mem_insert_of_mem (Ideal.mem_minimalPrimesFinset.mpr hQ))
      -- First cut on `A`: `A1 = A ⊔ ⟨LX - C a1⟩` has `dim = 1` and `affineDegree A ≤ affineDegree A1`!
      obtain ⟨D1_LX, hnzd_LX⟩ := mccoy_nzd_LX k A_L
      let A1 := A ⊔ Ideal.span {LX - MvPolynomial.C a1}
      have hA1_drop : (MvPolynomial.affineHilbertPolynomial A1).natDegree ≤ 1 := by
        have hdeg1 : (LX - MvPolynomial.C a1).totalDegree ≤ 1 := by
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
          exact hLX_hom.totalDegree_le
        have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
          hA_prime hLX_nA hdeg1).1
        rw [show (MvPolynomial.affineHilbertPolynomial A).natDegree = 2 from hA_dim] at hcut
        dsimp only [A1]; omega
      obtain ⟨hA1_dim, hA_le_A1⟩ := affineDegree_le_linear_cut_of_nzd hA_prime.ne_top hLX_hom a1
        (by rw [hA_dim]; exact hA1_drop) hnzd_LX (by rw [hA_dim]; omega)
      rw [hA_dim] at hA1_dim
      have hA1_dim1 : (MvPolynomial.affineHilbertPolynomial A1).natDegree = 1 := hA1_dim
      -- `A1 ⊔ ⟨φP S⟩` is 0-dimensional, hence `Module.Finite BaseField`!
      have hA1S_dim0 : (MvPolynomial.affineHilbertPolynomial (A1 ⊔ Ideal.span {jetCoeffAlgHom k S})).natDegree = 0 := by
        have hAS_le1 : (MvPolynomial.affineHilbertPolynomial (A ⊔ Ideal.span {jetCoeffAlgHom k S})).natDegree ≤ 1 := by
          have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
            hA_prime hS_not_A (b := (jetCoeffAlgHom k S).totalDegree) le_rfl).1
          dsimp only [A, S] at hcut hA_dim ⊢; omega
        have heq_sup : A1 ⊔ Ideal.span {jetCoeffAlgHom k S} =
            (A ⊔ Ideal.span {jetCoeffAlgHom k S}) ⊔ Ideal.span {LX - MvPolynomial.C a1} := by
          dsimp only [A1]; rw [sup_assoc, sup_comm (Ideal.span {LX - MvPolynomial.C a1}), ← sup_assoc]
        rw [heq_sup]
        exact Nat.eq_zero_of_le_zero (natDegree_cut_le_pred_of_not_mem_minimalPrimes (r := 1) le_rfl hAS_le1 hLX_nAS)
      have hfin_A1S : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A1 ⊔ Ideal.span {jetCoeffAlgHom k S})) :=
        MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA1S_dim0
      -- Second cut (`t2, a2`): pick `t2` by `exists_t2_nzd_Lt k A1` and `a2` by `exists_scalar_making_unit`!
      obtain ⟨t2, D1_Lt2, hnzd_Lt2⟩ := exists_t2_nzd_Lt k A1
      let Lt2 : MvPolynomial (Fin (k + 1)) BaseField :=
        ∑ j : Fin (k + 1), MvPolynomial.C (t2 ^ (j : ℕ)) * MvPolynomial.X j
      have hLt2_hom : Lt2.IsHomogeneous 1 := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
        simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (t2 ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
      -- Saturate `SR ⊔ ⟨X 0 - C a1⟩` by `S`: `I1 = satBy (SR ⊔ ⟨X 0 - C a1⟩) S`!
      let I01 := SR ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
      let I1 := satBy I01 S
      have hAss_fin : (associatedPrimes Poly4 (Poly4 ⧸ I1)).Finite := associatedPrimes.finite Poly4 (Poly4 ⧸ I1)
      let AssI1 : Finset (Ideal Poly4) := hAss_fin.toFinset
      obtain ⟨badA2_A, hbadA2_A⟩ := exists_scalar_avoiding_primes A1.minimalPrimesFinset
        (fun Q hQ => (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime) Lt2 1
        (fun Q hQ h1 => (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one))
      let T0 := ∑ r ∈ Finset.range (k + 1),
        MvPolynomial.C ((t2 - xB) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv 2 R k r
      obtain ⟨badA2_I, hbadA2_I⟩ := exists_scalar_avoiding_primes AssI1
        (fun Q hQ => (hAss_fin.mem_toFinset.mp hQ).1) T0 (S ^ (2 * (k - 2) - 1))
        (fun Q hQ hpow =>
          not_mem_associatedPrimes_satBy I01 S (hAss_fin.mem_toFinset.mp hQ)
            ((hAss_fin.mem_toFinset.mp hQ).1.mem_of_pow_mem _ hpow))
      obtain ⟨a2, ha2_not, huS_A2⟩ := exists_scalar_making_unit A1 (jetCoeffAlgHom k S) Lt2 hfin_A1S (badA2_A ∪ badA2_I)
      have ha2_A : a2 ∉ badA2_A := fun h => ha2_not (Finset.mem_union_left _ h)
      have ha2_I : a2 ∉ badA2_I := fun h => ha2_not (Finset.mem_union_right _ h)
      -- Second cut drops `A1` (`dim 1`) to `A2` (`dim 0`), with `affineDegree A1 ≤ affineDegree A2 = finrank`!
      let A2 := A1 ⊔ Ideal.span {Lt2 - MvPolynomial.C a2}
      have hA2_eq : A2 = A ⊔ Ideal.span {LX - MvPolynomial.C a1, Lt2 - MvPolynomial.C a2} := by
        dsimp only [A2, A1]; rw [sup_assoc, ← Ideal.span_union, Set.union_singleton, Set.pair_comm]
      have hA2_dim0 : (MvPolynomial.affineHilbertPolynomial A2).natDegree = 0 :=
        Nat.eq_zero_of_le_zero (natDegree_cut_le_pred_of_not_mem_minimalPrimes (r := 1) le_rfl (le_of_eq hA1_dim1)
          (fun Q hQ => by simpa [mul_one] using hbadA2_A a2 ha2_A Q (Ideal.mem_minimalPrimesFinset.mpr hQ)))
      have hA1_ne_top : A1 ≠ ⊤ := fun htop => by
        rw [htop, MvPolynomial.affineHilbertPolynomial_top, Polynomial.natDegree_zero] at hA1_dim1; omega
      have hA1_le_A2 : MvPolynomial.affineDegree A1 ≤ MvPolynomial.affineDegree A2 :=
        (affineDegree_le_linear_cut_of_nzd hA1_ne_top hLt2_hom a2
          (by rw [hA1_dim1, hA2_dim0]) hnzd_Lt2 (by rw [hA1_dim1])).2
      have : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) :=
        MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA2_dim0
      have hA2_deg_eq : MvPolynomial.affineDegree A2 =
          (Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) : ℚ) :=
        MvPolynomial.affineDegree_eq_finrank A2
      -- On `Poly4`, `taylorCutB 2 R k t2 a2` is `IsLeftRegular` mod `I1`, so `I2 = I1 ⊔ ⟨taylorCutB⟩` has `finrank ≤ 2 * k * J3 P`!
      have htay_reg : IsLeftRegular (Ideal.Quotient.mk I1 (taylorCutB 2 R k t2 a2)) := by
        intro u v huv
        dsimp only at huv
        have hsub0 : Ideal.Quotient.mk I1 (taylorCutB 2 R k t2 a2) * (u - v) = 0 := by rw [mul_sub, huv, sub_self]
        by_contra hne
        have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr hne
        have hzd : taylorCutB 2 R k t2 a2 ∈ ⋃ Q ∈ associatedPrimes Poly4 (Poly4 ⧸ I1), (Q : Set Poly4) := by
          rw [biUnion_associatedPrimes_eq_zero_divisors]
          exact ⟨u - v, hsub_ne, hsub0⟩
        obtain ⟨Q, hQ, hmem⟩ := Set.mem_iUnion₂.mp hzd
        exact hbadA2_I a2 ha2_I Q (hAss_fin.mem_toFinset.mpr hQ) hmem
      have hX0_reg : IsLeftRegular (Ideal.Quotient.mk SR (MvPolynomial.X 0 - MvPolynomial.C a1)) := by
        have : IsDomain (Poly4 ⧸ SR) := Ideal.Quotient.isDomain SR
        intro a b hab
        exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp (hX0_not_SR a1)) hab
      have hdim_I01 : DimLE4 I01 1 := dimLE4_after_section hX0_reg hSR_dimLE
      have hdim_I1 : DimLE4 I1 1 := dimLE4_of_le (le_satBy I01 S) hdim_I01
      let I2 := I1 ⊔ Ideal.span {taylorCutB 2 R k t2 a2}
      have hdim_I2 : DimLE4 I2 0 := dimLE4_after_section htay_reg hdim_I1
      have hfin_I2 : Module.Finite BaseField (Poly4 ⧸ I2) := by
        by_cases htop : I2 = ⊤
        · rw [htop]; have : Subsingleton (Poly4 ⧸ (⊤ : Ideal Poly4)) := Ideal.Quotient.subsingleton_iff.mpr rfl
          infer_instance
        · have h0 := (dimLE4_iff_hilbert_le htop 0).mp hdim_I2
          rw [natDegree_affineHilbertPolynomial_ext5_eq] at h0
          exact MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (Nat.eq_zero_of_le_zero h0)
      let cs2 : Fin 4 → Class4 := ![(P, 0), (P, 0), scaleClass4 (2 * k) (P, 0), UClass4]
      have hcs2_ch : ∀ i, Chamber4 (cs2 i).1 := fun i => by
        fin_cases i
        · exact hCh
        · exact hCh
        · exact chamber4_scale hCh (2 * k)
        · exact chamber4_U
      have hcs2_cov : CoversCoords4 cs2 := ⟨⟨0, hd1⟩, ⟨0, ht1, hw1, hd1⟩, ⟨0, hu1, ht1, hw1, hd1⟩, ⟨3, by simp [cs2, UClass4]⟩⟩
      have hX0_cap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C a1) (P, 0) :=
        hasCap4_sub (hasCap4_mono (leClass4_mk hd1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0) (hasCap4_C _ _)
      have htay_cap : HasCap4 (taylorCutB 2 R k t2 a2) (scaleClass4 (2 * k) (P, 0)) :=
        hasCap4_taylorCutB hCh 2 (Or.inr rfl) ⟨fun h => by omega, fun _ => hu1⟩ hRcap k hk3 t2 a2
      have hI2_deg : (Module.finrank BaseField (Poly4 ⧸ I2) : ℚ) ≤ (2 * k : ℚ) * (J4 P : ℚ) := by
        rw [← mixedDeg4_empty_eq_finrank hcs2_cov hdim_I2]
        have hcut2 := properCut4_poly4 cs2 I1 ∅ 2 (by decide) (by simpa using hdim_I1)
          (taylorCutB 2 R k t2 a2) (by simpa [cs2] using htay_cap) htay_reg
        have hsat := mixedDeg4_satBy_le hcs2_cov (S := {2}) (by simpa using hdim_I01) S
        have hcut1 := properCut4_poly4 cs2 SR {2} 1 (by decide) (by simpa using hSR_dimLE)
          (MvPolynomial.X 0 - MvPolynomial.C a1) (by simpa [cs2] using hX0_cap) hX0_reg
        have hsurf := mixedDeg4_staticSurfaceIdeal_le hcs2_ch hRirr hRZ (by simpa [cs2] using hRcap)
          (by simpa [cs2] using hasCap4_X_3)
        have hI4_eq : (I4 (cs2 0) (cs2 1) (cs2 2) (cs2 3) : ℚ) = (2 * k : ℚ) * (J4 P : ℚ) := by
          have h1 := I4_static_U P (2 * k)
          change (I4 (P, 0) (P, 0) (scaleClass4 (2 * k) (P, 0)) UClass4 : ℚ) = (2 * k : ℚ) * (J4 P : ℚ)
          exact_mod_cast h1
        have hset1 : insert (1 : Fin 4) ({2} : Finset (Fin 4)) = {1, 2} := by decide
        rw [hset1] at hcut1
        exact hcut2.trans (hsat.trans (hcut1.trans (hsurf.trans (le_of_eq hI4_eq))))
      have hfin_cmp : Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) ≤
          Module.finrank BaseField (Poly4 ⧸ I2) := by
        have h := hfin_cut2 a1 t2 a2 I1 (le_satBy I01 S) le_rfl (hA2_eq ▸ huS_A2) hfin_I2
        rwa [← hA2_eq] at h
      have hA_deg_le : MvPolynomial.affineDegree A ≤ (2 * k : ℚ) * (J4 P : ℚ) := by
        calc MvPolynomial.affineDegree A
            ≤ MvPolynomial.affineDegree A1 := hA_le_A1
          _ ≤ MvPolynomial.affineDegree A2 := hA1_le_A2
          _ = (Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A2) : ℚ) := hA2_deg_eq
          _ ≤ (Module.finrank BaseField (Poly4 ⧸ I2) : ℚ) := by exact_mod_cast hfin_cmp
          _ ≤ (2 * k : ℚ) * (J4 P : ℚ) := hI2_deg
      have hcnt := surface_family_countS F hk_hi hA_prime hA_dim
        ((Finset.filter_subset _ _).trans hsub)
        (fun γ hγ => honA γ (hsub (Finset.mem_filter.mp hγ).1) (honSR γ (Finset.mem_filter.mp hγ).1)
          (Finset.mem_filter.mp hγ).2)
      have hk4 : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show 4 ≤ k by dsimp only [b7000] at hk_lo; omega)
      nlinarith [mul_le_mul_of_nonneg_right h4k_le (show (0:ℚ) ≤ J4 P by linarith)]
    · let j := k-2
      have hj : j+2 = k := by dsimp [j]; omega
      have hj' : j+1 = k-1 := by omega
      let bad := fun γ => exceptional R j (staticJetPointS F γ)
      let T := Γ_reg.filter (fun γ => ¬ bad γ)
      let E := Γ_reg.filter bad
      have hTE : (Γ_reg.card : ℚ) = (E.card : ℚ) + (T.card : ℚ) := by
        exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Γ_reg) (p := bad)).symm
      have hT : T ⊆ Γ_reg := Finset.filter_subset _ _
      have hsT : T ⊆ Γ_R := hT.trans (Finset.filter_subset _ _)
      have hcnt := graph_countS F hk_lo hk_hi hCh hu1 hRirr hRcap hS_not_SR hj
        (by rw [hj']; exact hBk1_in) (hsT.trans hsub)
        (fun γ hγ => hdeg_le _ (hsub (hsT hγ))) (fun γ hγ => honR _ (hsT hγ))
        (fun γ hγ => (Finset.mem_filter.mp (hT hγ)).2) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      rw [hTE]
      refine add_le_add ?_ hcnt
      let Jb := SR ⊔ Ideal.span {Bk1}
      let Tb := Jb.minimalPrimesFinset.filter fun C => ∀ f ∈ C, flowH 2 R f ∈ C
      have hcov : E ⊆ Tb.biUnion fun C => Γ_reg.filter fun γ => C ≤ pointKer4 (staticJetPointS F γ) := by
        intro γ hγ
        obtain ⟨hγ',C,hCm,hflow,hpt⟩ := Finset.mem_filter.mp hγ
        rw [oldLocus,hj'] at hCm
        exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr
          ⟨Ideal.mem_minimalPrimesFinset.mpr hCm,hflow⟩,Finset.mem_filter.mpr ⟨hγ',hpt⟩⟩
      have hcard_le : (E.card : ℚ) ≤
          ∑ C ∈ Tb, ((Γ_reg.filter fun γ => C ≤ pointKer4 (staticJetPointS F γ)).card : ℚ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      let wC := fun _ : Ideal Poly4 => (1:ℕ)
      let cs1 : Fin 4 → Class4 := ![(P, 0), (P, 0), scaleClass4 (2 * (k - 1)) (P, 0), UClass4]
      have hcs1_ch : ∀ i, Chamber4 (cs1 i).1 := fun i => by
        fin_cases i
        · exact hCh
        · exact hCh
        · exact chamber4_scale hCh (2 * (k - 1))
        · exact chamber4_U
      have hcs1_cov : CoversCoords4 cs1 := ⟨⟨0, hd1⟩, ⟨0, ht1, hw1, hd1⟩, ⟨0, hu1, ht1, hw1, hd1⟩, ⟨3, by simp [cs1, UClass4]⟩⟩
      have hdiv := divisorBound4_poly4 hcs1_cov SR {1} 2 hSR_prime (by decide) (by simpa using hSR_dimLE)
        Bk1 (by simpa [cs1] using hBk1_cap) hBk1_in Tb id wC (Set.injOn_id _)
        (fun C hC => by
          have hCm : Jb.IsMinimalPrime C := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
          refine ⟨hCm, ?_⟩
          exact one_le_lengthAt4 hCm)
      have hsurf := mixedDeg4_staticSurfaceIdeal_le hcs1_ch hRirr hRZ (by simpa [cs1] using hRcap)
        (by simpa [cs1] using hasCap4_X_3)
      have hI4_eq : (I4 (cs1 0) (cs1 1) (cs1 2) (cs1 3) : ℚ) = ((2 * (k - 1) : ℕ) : ℚ) * (J4 P : ℚ) := by
        have h1 := I4_static_U P (2 * (k - 1))
        change (I4 (P, 0) (P, 0) (scaleClass4 (2 * (k - 1)) (P, 0)) UClass4 : ℚ) = ((2 * (k - 1) : ℕ) : ℚ) * (J4 P : ℚ)
        exact_mod_cast h1
      have hsum_w : ∑ C ∈ Tb, (wC C : ℚ) * curveDeg4 C (P, 0) ≤ ((2 * (k - 1) : ℕ) : ℚ) * (J4 P : ℚ) := by
        have h1 : ∑ C ∈ Tb, (wC C : ℚ) * mixedDeg4 cs1 C {1} = ∑ C ∈ Tb, (wC C : ℚ) * curveDeg4 C (P, 0) := by
          refine Finset.sum_congr rfl fun C hC => ?_
          have hCm := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
          have hcut := natDegree_ext5_principalCut hSR_prime hBk1_in hCm
          rw [natDegree_affineHilbertPolynomial_ext5_eq SR, hSR_dim] at hcut
          have hdimC : DimLE4 C 1 := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by omega)
          rw [mixedDeg4_curve_eq_curveDeg4_at hdimC hcs1_ch (i := 1) (by
            simp only [cs1, Equiv.swap_apply_def, Fin.reduceEq, ite_true, ite_false, leClass4, leCap4,
              addClass4, addCap4, unitClass4, unitCap4, UClass4, scaleClass4, scaleCap4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩)]; rfl
        simp only [id_eq] at hdiv
        rw [h1] at hdiv
        have hset : insert (2 : Fin 4) ({1} : Finset (Fin 4)) = {1, 2} := by decide
        rw [hset] at hdiv
        exact hdiv.trans (hsurf.trans (le_of_eq hI4_eq))
      refine hcard_le.trans ?_
      calc ∑ C ∈ Tb, ((Γ_reg.filter fun γ => C ≤ pointKer4 (staticJetPointS F γ)).card : ℚ)
          ≤ ∑ C ∈ Tb, (3:ℚ) * ((wC C : ℚ) * curveDeg4 C (P, 0)) := by
            refine Finset.sum_le_sum fun C hC => ?_
            have hCm : Jb.IsMinimalPrime C := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
            have hcut := natDegree_ext5_principalCut hSR_prime hBk1_in hCm
            rw [natDegree_affineHilbertPolynomial_ext5_eq SR, hSR_dim] at hcut
            have hC_dim1 : (MvPolynomial.affineHilbertPolynomial C).natDegree = 1 := by
              rw [natDegree_affineHilbertPolynomial_ext5_eq C] at hcut; omega
            have hdimC : DimLE4 C 1 := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 1).mpr (by rw [natDegree_affineHilbertPolynomial_ext5_eq]; omega)
            have hnd0 : ¬ DimLE4 C 0 := fun h0 => by
              have := (dimLE4_iff_hilbert_le hCm.isPrime.ne_top 0).mp h0
              rw [natDegree_affineHilbertPolynomial_ext5_eq] at this; omega
            let Γ_C := Γ_reg.filter fun γ => C ≤ pointKer4 (staticJetPointS F γ)
            by_cases hemp : Γ_C = ∅
            · change (Γ_C.card : ℚ) ≤ _
              rw [hemp, Finset.card_empty, Nat.cast_zero]
              exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mixedDeg4_nonneg _ C {0} (by simpa using hdimC)))
            · obtain ⟨γ0, hγ0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
              have hS_nC : S ∉ C := fun hSC =>
                (Finset.mem_filter.mp (Finset.mem_filter.mp hγ0).1).2
                  (RingHom.mem_ker.mp ((Finset.mem_filter.mp hγ0).2 hSC))
              have hdeg1 : 1 ≤ curveDeg4 C (P, 0) := by
                have hJ0 : 1 ≤ curveDeg4 C J0Class4 :=
                  one_le_curveDeg4_J0_of_vertical hCm.isPrime hdimC hnd0 (Finset.mem_filter.mp hγ0).2 (by
                    have hX3 : MvPolynomial.X 3 ∈ C :=
                      hCm.1.2 (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
                    simpa [staticJetPointS, polyJetPoint] using hX3)
                exact hJ0.trans (curveDeg4_mono hdimC chamber4_J0 hCh (leClass4_mk hd1 ht1 hu1 hw2 le_rfl))
              have hw : (wC C : ℚ) = 1 := by simp [wC]
              rw [hw,one_mul]
              have hflowC := (Finset.mem_filter.mp hC).2
              by_cases hconstY : ∃ c0 : BaseField, MvPolynomial.X 0 - MvPolynomial.C c0 ∈ C
              · obtain ⟨c0, hc0⟩ := hconstY
                have hcnt := static_curve_count_constYS F hc0 (staticJetPointS F) (fun _ _ => rfl)
                  (fun γ (hγ : γ ∈ Γ_C) => hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
                  (fun γ (hγ : γ ∈ Γ_C) => (Finset.mem_filter.mp hγ).2)
                have hq : (Γ_C.card : ℚ) ≤ 1 := by exact_mod_cast hcnt
                linarith
              · push Not at hconstY
                obtain ⟨A_L, hA_prime, hA_dim, hS_not_A, honA, hfin_cut1, _⟩ :=
                  invariant_trajectory_char_pS F hk_lo hk_hi hRirr hRZ hwt hCm.isPrime
                    (le_sup_left.trans hCm.1.2) hS_nC
                    (hCm.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
                    hflowC (Or.inl rfl) hC_dim1 (fun _ => hBk1_in)
                let xB : BaseField := algebraMap (Polynomial L) BaseField Polynomial.X
                let LX : MvPolynomial (Fin (k + 1)) BaseField :=
                  ∑ j : Fin (k + 1), MvPolynomial.C (xB ^ (j : ℕ)) * MvPolynomial.X j
                let A := A_L.map (MvPolynomial.map (algebraMap L BaseField))
                have hLX_hom : LX.IsHomogeneous 1 := by
                  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
                  simpa using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (xB ^ (j : ℕ))).mul (MvPolynomial.isHomogeneous_X BaseField j)
                have hInf_B : Infinite BaseField :=
                  Infinite.of_injective (algebraMap L BaseField)
                    ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)
                have hAS_dim0 : (MvPolynomial.affineHilbertPolynomial (A ⊔ Ideal.span {jetCoeffAlgHom k S})).natDegree = 0 := by
                  have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
                    hA_prime hS_not_A (b := (jetCoeffAlgHom k S).totalDegree) le_rfl).1
                  rw [show (MvPolynomial.affineHilbertPolynomial A).natDegree = 1 from hA_dim] at hcut
                  dsimp only [A, S] at hcut ⊢; omega
                have hfin_AS : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ (A ⊔ Ideal.span {jetCoeffAlgHom k S})) :=
                  MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hAS_dim0
                obtain ⟨bad1, hbad1⟩ := exists_scalar_avoiding_primes ({A} : Finset _)
                  (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact hA_prime) LX 1
                  (fun Q hQ h1 => by rcases Finset.mem_singleton.mp hQ with rfl; exact hA_prime.ne_top (Ideal.eq_top_of_isUnit_mem A h1 isUnit_one))
                obtain ⟨a1, ha1_not, huS_A1⟩ := exists_scalar_making_unit A (jetCoeffAlgHom k S) LX hfin_AS bad1
                have hLX_nA : LX - MvPolynomial.C a1 ∉ A := by
                  simpa [mul_one] using hbad1 a1 ha1_not A (Finset.mem_singleton_self _)
                obtain ⟨D1_LX, hnzd_LX⟩ := mccoy_nzd_LX k A_L
                let A1 := A ⊔ Ideal.span {LX - MvPolynomial.C a1}
                have hA1_dim0 : (MvPolynomial.affineHilbertPolynomial A1).natDegree = 0 := by
                  have hdeg1 : (LX - MvPolynomial.C a1).totalDegree ≤ 1 :=
                    (MvPolynomial.totalDegree_sub _ _).trans (max_le hLX_hom.totalDegree_le (by simp))
                  have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
                    hA_prime hLX_nA hdeg1).1
                  rw [show (MvPolynomial.affineHilbertPolynomial A).natDegree = 1 from hA_dim] at hcut
                  dsimp only [A1, A]; omega
                have hA_le_A1 : MvPolynomial.affineDegree A ≤ MvPolynomial.affineDegree A1 :=
                  (affineDegree_le_linear_cut_of_nzd hA_prime.ne_top hLX_hom a1
                    (by rw [hA_dim, hA1_dim0]) hnzd_LX (by rw [hA_dim])).2
                have : Module.Finite BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A1) :=
                  MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hA1_dim0
                let I1 := C ⊔ Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a1}
                have hX0_reg : IsLeftRegular (Ideal.Quotient.mk C (MvPolynomial.X 0 - MvPolynomial.C a1)) := by
                  haveI := hCm.isPrime
                  have : IsDomain (Poly4 ⧸ C) := Ideal.Quotient.isDomain C
                  intro a b hab
                  exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp (hconstY a1)) hab
                have hdim_I1 : DimLE4 I1 0 := dimLE4_after_section hX0_reg hdimC
                have hfin_I1 : Module.Finite BaseField (Poly4 ⧸ I1) := by
                  by_cases htop : I1 = ⊤
                  · rw [htop]; have : Subsingleton (Poly4 ⧸ (⊤ : Ideal Poly4)) := Ideal.Quotient.subsingleton_iff.mpr rfl
                    infer_instance
                  · have h0 := (dimLE4_iff_hilbert_le htop 0).mp hdim_I1
                    rw [natDegree_affineHilbertPolynomial_ext5_eq] at h0
                    exact MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (Nat.eq_zero_of_le_zero h0)
                let cs0 : Fin 4 → Class4 := ![(P, 0), unitClass4, unitClass4, unitClass4]
                have hcs0_cov : CoversCoords4 cs0 := coversCoords4_of_unit (i := 1) (by simp [cs0, leClass4, leCap4, unitClass4, unitCap4])
                have hX0_cap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C a1) (P, 0) :=
                  hasCap4_sub (hasCap4_mono (leClass4_mk hd1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0) (hasCap4_C _ _)
                have hI1_deg : (Module.finrank BaseField (Poly4 ⧸ I1) : ℚ) ≤ curveDeg4 C (P, 0) := by
                  rw [← mixedDeg4_empty_eq_finrank hcs0_cov hdim_I1]
                  have hcut1 := properCut4_poly4 cs0 C ∅ 0 (by decide) (by simpa using hdimC)
                    (MvPolynomial.X 0 - MvPolynomial.C a1) (by simpa [cs0] using hX0_cap) hX0_reg
                  simpa [cs0, curveDeg4] using hcut1
                have hA_deg_le : MvPolynomial.affineDegree A ≤ curveDeg4 C (P, 0) := by
                  calc MvPolynomial.affineDegree A
                      ≤ MvPolynomial.affineDegree A1 := hA_le_A1
                    _ = (Module.finrank BaseField (MvPolynomial (Fin (k + 1)) BaseField ⧸ A1) : ℚ) :=
                        MvPolynomial.affineDegree_eq_finrank A1
                    _ ≤ (Module.finrank BaseField (Poly4 ⧸ I1) : ℚ) := by
                        exact_mod_cast hfin_cut1 a1 huS_A1 hfin_I1
                    _ ≤ curveDeg4 C (P, 0) := hI1_deg
                have hcnt := curve_family_countS F hk_hi hA_prime (le_of_eq hA_dim)
                  (fun γ (hγ : γ ∈ Γ_C) => hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
                  (fun γ (hγ : γ ∈ Γ_C) => honA γ (hsub (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
                    (Finset.mem_filter.mp hγ).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
                linarith
        _ = (3:ℚ) * ∑ C ∈ Tb, (wC C : ℚ) * curveDeg4 C (P, 0) := (Finset.mul_sum _ _ _).symm
        _ ≤ (3:ℚ) * (((2 * (k - 1) : ℕ) : ℚ) * (J4 P : ℚ)) := mul_le_mul_of_nonneg_left hsum_w (by positivity)
        _ ≤ 4 * (Cstat k : ℚ) * (J4 P : ℚ) := by
            have hle : ((2 * (k - 1) : ℕ) : ℚ) ≤ (2 * k : ℚ) := by
              exact_mod_cast (show 2*(k-1) ≤ 2*k by omega)
            nlinarith [mul_le_mul_of_nonneg_right h4k_le (show (0:ℚ) ≤ J4 P by linarith),
              mul_le_mul_of_nonneg_right hle (show (0:ℚ) ≤ J4 P by linarith)]
  have hpartQ : (Γ_R.card : ℚ) = (Γ_sep.card : ℚ) + (Γ_reg.card : ℚ) := by exact_mod_cast hpart
  unfold total
  linarith

theorem graph_surface_bound {u del} (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (_hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4431)
    {P : Cap4} (hCh : Chamber4 P) (hu1 : 1 ≤ P.2.2.1) (hPlt : P.1 < p7000)
    {R : Poly4} (hRirr : Irreducible R) (hRcap : HasCap4 R (P, 0))
    (hRE : 1 ≤ R.degreeOf 2) (hwt : TrueWeightLT R (b7000 + M.overhead.toNat) p7000)
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ total P (b7000 + M.overhead.toNat) :=
  graph_surface_boundS (ScalarFam.ofModel M F) (Nat.le_add_right _ _) (by omega)
    hCh hu1 hPlt hRirr hRcap hRE hwt hsub honR

end
end Koala7044.Graph
