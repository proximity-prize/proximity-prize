import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import ProximityPrize.SubmissionLower.CurveRR7000
import ProximityPrize.SubmissionLower.LocalSurface2D7000
import ProximityPrize.SubmissionLower.SurfaceAtlas7000
import ProximityPrize.SubmissionLower.SurfaceBlowup7000
import ProximityPrize.SubmissionLower.SurfaceInter7000
import ProximityPrize.SubmissionLower.SurfaceCanonical7000
import ProximityPrize.SubmissionLower.SmoothAdjunction7000
import ProximityPrize.SubmissionLower.ProjNoetherP27000
import ProximityPrize.SubmissionLower.P2CechSerre7000
import ProximityPrize.SubmissionLower.SurfaceAsympRR7000
import ProximityPrize.SubmissionLower.SerreVanish7000

set_option Elab.async false
set_option autoImplicit false

/-!
# Completion-Free Local Smoothness at a Contracted `(-1)`-Curve Point (`CastelnuovoLocal7000`)

Provides the complete, completion-free local commutative algebra engine proving that the image
point `Q_E` of a contracted smooth rational `(-1)`-curve `E` on a smooth projective surface `S`
is a smooth 2D local point (`IsSmoothLocal2D O_{S', Q_E}`) and preserves basepoint-freeness of
`X0` and `z0`:

1. **Algebraic Independence & Smooth Local Base (`AlgIndepSmoothBase`)**:
   - `algIndep_uv_of_blowup_dvr`: `ord_E(u) = 1`, `ord_E(v) = 1`, and `res_E(v/u) ∉ C` imply
     `AlgebraicIndependent C ![u, v]`.
   - `isSmoothLocal2D_locSubalgebra_uv`: `A_loc = C[u, v]_{(u, v)}` is a 2D smooth local ring
     with maximal ideal `Ideal.span {u, v}` and fraction field `K_0 = C(u, v)`.
2. **Separability from Nonzero Jacobian (`SeparabilityFromJac`)**:
   - `isSeparable_of_jac_ne_zero`: `jac u v ≠ 0` implies `Algebra.IsSeparable K_0 K` via a
     purely inseparable step derivation + Cramer's rule on `(derX, derZ)`.
   - `jac_uv_ne_zero_of_simple_zero`: constructs regular parameters `(u, v/u)` at a simple zero
     `P_v ∈ E` of `v/u`, yielding `jac u v ≠ 0`.
3. **Valuation Criterion, Blowup DVR `V_0`, and Nakayama (`BlowupDVRAndNakayama`)**:
   - `integral_chart0_of_empty_triple_inter`: if `Z(s_0) ∩ Z(s_1) ∩ Z(s_2) = ∅` on `S`, then
     `S'.affineChart 0` is integral over `C[u, v]`.
   - `finrank_R1_mod_uv_eq_one` and `O_S'_Q_E_eq_R1`: via the blowup DVR `V_0 = C(t)[u]_{(u)}`
     (`t = v / u`), `finrank_{C(t)}` cancellation on `C_{0, 1} ≤ E.1`, Gauss's non-zerodivisor
     lemma over the local Artinian ring `R_1 / (u, v) R_1`, and Nakayama's lemma, proves
     `O_{S', Q_E} = R_1` (normal!) with `maximalIdeal O_{S', Q_E} = Ideal.span {u, v}`.
4. **Height-1 Primes Meet `E` & Master Smoothness Theorem (`MasterContractedSmoothness`)**:
   - `exists_closedPt_onDiv_not_onDiv`: every prime divisor `D ≠ E` has a closed point off `E`
     (via `IsJacobsonRing`).
   - `height_one_prime_of_R1_is_primeDiv_meeting_E`: every height-1 prime of `O_{S', Q_E}` is a
     prime divisor `D_p ≠ E` of `S` meeting `E` (via `Ideal.image_subset_nonunits_valuationSubring`).
   - `isSmoothLocal2D_contracted_pt`: Serre `S_2` (`mem_span_of_mem_localization_height_one`) shows
     `Ideal.span {u}` is prime, and `IsDiscreteValuationRing.TFAE` yields `IsSmoothLocal2D O_{S', Q_E}`!
   - `mem_contracted_pt_of_poleDiv_inter_zero`: Serre `S_2` transfers `NoBasePt` to `Q_E`.
-/

namespace CastelnuovoLocal7000

noncomputable section

open scoped BigOperators Classical Polynomial
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 SurfaceInter7000
open SmoothAdjunction7000 ProjNoetherP27000 P2CechSerre7000 SurfaceAsympRR7000

/-! ## Section 1: Algebraic Independence of `(u, v)` and Smoothness of `C[u, v]_{(u, v)}` -/

section AlgIndepSmoothBase

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

private lemma exists_eq_algebraMap_of_isAlgebraic_field {C L : Type*} [Field C] [IsAlgClosed C]
    [Field L] [Algebra C L] {t : L} (ht : IsAlgebraic C t) :
    ∃ c : C, algebraMap C L c = t := by
  have hint : IsIntegral C t := ht.isIntegral
  have hdeg : (minpoly C t).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hint)
  have hndeg : (minpoly C t).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hmon : (minpoly C t).Monic := minpoly.monic hint
  have hlin : minpoly C t = Polynomial.X + Polynomial.C ((minpoly C t).coeff 0) := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hndeg)]
    rw [← hndeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, map_one, one_mul]
  have hev := minpoly.aeval C t
  rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev
  exact ⟨-(minpoly C t).coeff 0, by rw [map_neg]; linear_combination -hev⟩

private lemma eq_maximalIdeal_of_length_one {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hlen : Module.length R (R ⧸ I) = 1) :
    I = maximalIdeal R := by
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have hsub : Subsingleton (R ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr htop
    have hlen0 : Module.length R (R ⧸ I) = 0 := Module.length_eq_zero_iff.mpr hsub
    rw [hlen0] at hlen; exact zero_ne_one hlen
  have hI_le : I ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hI_ne_top
  by_contra hne
  have hlt : I < maximalIdeal R := lt_of_le_of_ne hI_le hne
  let M : Submodule R (R ⧸ I) := Submodule.map I.mkQ (maximalIdeal R)
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    obtain ⟨z, hz_max, hz_notI⟩ := IsConcreteLE.not_le_iff_exists.mp hlt.not_ge
    have hz_mem : I.mkQ z ∈ M := Submodule.mem_map_of_mem hz_max
    rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz_mem
    exact hz_notI hz_mem
  have hM_ne_top : M ≠ ⊤ := by
    intro htop
    have h1 : I.mkQ 1 ∈ M := htop.symm ▸ Submodule.mem_top
    obtain ⟨z, hz_max, hz1⟩ := Submodule.mem_map.mp h1
    have hsub : 1 - z ∈ I := by
      have h0 : I.mkQ (1 - z) = 0 := by rw [map_sub, hz1, sub_self]
      exact (Submodule.Quotient.mk_eq_zero I).mp h0
    exact (maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ (by simpa using (maximalIdeal R).add_mem (hI_le hsub) hz_max) isUnit_one)
  have hlen_ge2 : (2 : ℕ∞) ≤ Module.length R (R ⧸ I) := by
    have hadd := Module.length_eq_add_of_exact (f := M.subtype) (g := M.mkQ)
      M.injective_subtype M.mkQ_surjective (LinearMap.exact_subtype_mkQ M)
    have h1 : (1 : ℕ∞) ≤ Module.length R M :=
      Order.one_le_iff_pos.mpr (Module.length_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hM_ne_bot))
    have hnt2 : Nontrivial ((R ⧸ I) ⧸ M) := by
      have hex : ∃ y : R ⧸ I, y ∉ M := by
        by_contra hall; push Not at hall
        exact hM_ne_top (eq_top_iff.mpr fun y _ => hall y)
      obtain ⟨y, hy⟩ := hex
      exact ⟨⟨M.mkQ y, 0, fun h => hy ((Submodule.Quotient.mk_eq_zero M).mp h)⟩⟩
    have h2 : (1 : ℕ∞) ≤ Module.length R ((R ⧸ I) ⧸ M) :=
      Order.one_le_iff_pos.mpr (Module.length_pos_iff.mpr hnt2)
    rw [hadd]
    calc (2 : ℕ∞) = 1 + 1 := rfl
      _ ≤ Module.length R M + Module.length R ((R ⧸ I) ⧸ M) := add_le_add h1 h2
  rw [hlen] at hlen_ge2
  exact absurd hlen_ge2 (by decide)

/-- Every prime divisor `D ≠ E` on a smooth projective surface `S` has a closed point `P`
lying on `D` and NOT lying on `E` (via `IsJacobsonRing` on the affine chart of `D`). -/
lemma exists_closedPt_onDiv_not_onDiv (S : SmoothProjSurface C K)
    {D E : S.toProjModel.PrimeDiv} (hDE : D ≠ E) :
    ∃ P : S.toProjModel.ClosedPt, P.onDiv D ∧ ¬ P.onDiv E := by
  obtain ⟨j, pD, hpD_prime, _, hpD_nmax, hDO⟩ := D.2
  have : pD.IsPrime := hpD_prime
  let A := S.affineChart j
  have : Algebra.FiniteType C A := S.affineChart_finiteType j
  have hjac : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := C) (B := A)
  let F : Finset S.toProjModel.ClosedPt := (finite_common_closedPt S hDE).toFinset
  have hAjD : A ≤ D.1 := hDO.symm ▸ fun z hz => le_locSubalgebra A pD hz
  -- For each `P ∈ F` with `A ≤ P.1`, pick `a_P ∈ m_P \ pD`:
  have hex_a : ∀ P : S.toProjModel.ClosedPt,
      ∃ a : A, a ∉ pD ∧ (∀ (hAP : A ≤ P.1), a ∈ (maximalIdeal P.1).comap (Subalgebra.inclusion hAP).toRingHom) := by
    intro P
    by_cases hAP : A ≤ P.1
    · let mP : Ideal A := (maximalIdeal P.1).comap (Subalgebra.inclusion hAP).toRingHom
      have hmP_not_le : ¬ (mP ≤ pD) := by
        intro hle
        have hmP_max : mP.IsMaximal := (P.eq_locSubalgebra_of_le j hAP).1
        exact hpD_nmax ((hmP_max.eq_of_le hpD_prime.ne_top hle) ▸ hmP_max)
      obtain ⟨a, ha_mP, ha_not⟩ := IsConcreteLE.not_le_iff_exists.mp hmP_not_le
      exact ⟨a, ha_not, fun _ => ha_mP⟩
    · exact ⟨1, fun h1 => hpD_prime.ne_top (Ideal.eq_top_of_isUnit_mem pD h1 isUnit_one),
        fun h => absurd h hAP⟩
  choose aP haP_not haP_mem using hex_a
  let prodA : A := ∏ P ∈ F, aP P
  have hprod_not : prodA ∉ pD := by
    have hprod_not' : ∀ T : Finset S.toProjModel.ClosedPt, (∏ P ∈ T, aP P) ∉ pD := fun T => by
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]
        exact fun h1 => hpD_prime.ne_top (Ideal.eq_top_of_isUnit_mem pD h1 isUnit_one)
      | insert P T hPT ih =>
        rw [Finset.prod_insert hPT]
        intro hmem
        rcases hpD_prime.mem_or_mem hmem with h1 | h2
        · exact haP_not P h1
        · exact ih h2
    exact hprod_not' F
  have hrad_eq : pD.jacobson = pD := hjac.out hpD_prime.isRadical
  have hnot_jac : prodA ∉ pD.jacobson := hrad_eq.symm ▸ hprod_not
  rw [Ideal.jacobson, Ideal.mem_sInf] at hnot_jac
  push Not at hnot_jac
  obtain ⟨m, ⟨hpD_le_m, hm_max⟩, hprod_notm⟩ := hnot_jac
  have : m.IsPrime := hm_max.isPrime
  let Q : S.toProjModel.ClosedPt := ⟨locSubalgebra A m, j, m, hm_max, rfl⟩
  have : IsLocalRing Q.1 := locSubalgebra_isLocalRing A m
  have hAQ : A ≤ Q.1 := fun z hz => le_locSubalgebra A m hz
  have hQD : Q.onDiv D := by
    change Q.1 ≤ D.1
    rw [hDO]
    rintro z ⟨r, s, hs, rfl⟩
    exact ⟨r, s, fun h => hs (hpD_le_m h), rfl⟩
  refine ⟨Q, hQD, fun hQE => ?_⟩
  have hQ_memF : Q ∈ F := (finite_common_closedPt S hDE).mem_toFinset.mpr ⟨hQD, hQE⟩
  have haQ_mem_comap : aP Q ∈ (maximalIdeal Q.1).comap (Subalgebra.inclusion hAQ).toRingHom := haP_mem Q hAQ
  have hm_eq : m = (maximalIdeal Q.1).comap (Subalgebra.inclusion hAQ).toRingHom := by
    apply hm_max.eq_of_le (Q.eq_locSubalgebra_of_le j hAQ).1.ne_top
    intro z hz
    change (⟨z.1, hAQ z.2⟩ : Q.1) ∈ maximalIdeal Q.1
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (mem_prime_iff_not_isUnit_locSubalgebra A m z).mp hz hu
  have haQ_m : aP Q ∈ m := hm_eq.symm ▸ haQ_mem_comap
  have hdiv : aP Q ∣ prodA := Finset.dvd_prod_of_mem aP hQ_memF
  obtain ⟨c, hc⟩ := hdiv
  exact hprod_notm (hc ▸ m.mul_mem_right c haQ_m)

/-- **8-line Algebraic Independence Criterion**: if `E` is a prime divisor of `S` with
`ord_E(u) = 1`, `ord_E(v) = 1`, and `res_E(v / u) ∉ range (algebraMap C (ResidueField E.1))`,
then `u` and `v` are algebraically independent over `C`! -/
theorem algIndep_uv_of_blowup_dvr (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    {u v : K} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu1 : S.ordVal E u = 1) (hv1 : S.ordVal E v = 1)
    (ht_nc : IsLocalRing.residue E.1 ⟨v / u, (ordVal_nonneg_iff S E (div_ne_zero hv0 hu0)).mp (by
      rw [SurfaceCanonical7000.ordVal_div S E hv0 hu0, hv1, hu1]; omega)⟩ ∉
      Set.range (algebraMap C (IsLocalRing.ResidueField E.1))) :
    AlgebraicIndependent C ![u, v] := by
  rw [algebraicIndependent_iff]
  intro P hPev
  by_contra hP0
  have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
  -- Minimum total degree `m = min_{e ∈ P.support} (e 0 + e 1)`:
  obtain ⟨e₀, he₀_mem, he₀_min⟩ := Finset.exists_min_image P.support (fun e : Fin 2 →₀ ℕ => e 0 + e 1) hsupp_ne
  let m : ℕ := e₀ 0 + e₀ 1
  have hu_mem : u ∈ E.1 := (ordVal_nonneg_iff S E hu0).mp (by omega)
  have ht_mem : v / u ∈ E.1 := (ordVal_nonneg_iff S E (div_ne_zero hv0 hu0)).mp (by
    rw [SurfaceCanonical7000.ordVal_div S E hv0 hu0, hv1, hu1]; omega)
  have hu_res0 : IsLocalRing.residue E.1 ⟨u, hu_mem⟩ = 0 := by
    have hpos : 0 < dvrOrd E.1 u := by change 0 < S.ordVal E u; omega
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((dvrOrd_pos_iff E.1 hu0).mp hpos).2
  -- Divide `P(u, v) = 0` by `u^m`:
  have hdiv0 : (∑ e ∈ P.support, algebraMap C K (P.coeff e) * u ^ (e 0 + e 1 - m) * (v / u) ^ (e 1)) = 0 := by
    have h1 : (MvPolynomial.aeval (![u, v] : Fin 2 → K) P) / u ^ m = 0 := by rw [hPev, zero_div]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', div_eq_mul_inv, Finset.sum_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hle : m ≤ e 0 + e 1 := he₀_min e he
    have hv_eq : v = u * (v / u) := (mul_div_cancel₀ v hu0).symm
    have hpow : u ^ e 0 * v ^ e 1 = u ^ m * (u ^ (e 0 + e 1 - m) * (v / u) ^ e 1) := by
      conv_lhs => rw [hv_eq, mul_pow]
      rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
    rw [← div_eq_mul_inv, hpow]
    field_simp [pow_ne_zero m hu0]
  -- Reduce modulo `m_E` to obtain a nonzero univariate polynomial in `t = res_E(v/u)` vanishing!
  let t : IsLocalRing.ResidueField E.1 := IsLocalRing.residue E.1 ⟨v / u, ht_mem⟩
  let Q : C[X] := ∑ e ∈ P.support.filter (fun e => e 0 + e 1 = m), Polynomial.monomial (e 1) (P.coeff e)
  have hQ_eval : Polynomial.aeval t Q = 0 := by
    have hterm_mem : ∀ e ∈ P.support,
        algebraMap C K (P.coeff e) * u ^ (e 0 + e 1 - m) * (v / u) ^ (e 1) ∈ E.1 := fun e _ =>
      E.1.mul_mem (E.1.mul_mem (E.1.algebraMap_mem _) (E.1.pow_mem hu_mem _)) (E.1.pow_mem ht_mem _)
    have hsum_mem : (∑ e ∈ P.support, algebraMap C K (P.coeff e) * u ^ (e 0 + e 1 - m) * (v / u) ^ (e 1)) ∈ E.1 :=
      E.1.sum_mem hterm_mem
    have hres_sum : IsLocalRing.residue E.1 ⟨_, hsum_mem⟩ = 0 := by
      have : (⟨_, hsum_mem⟩ : E.1) = 0 := Subtype.ext hdiv0
      rw [this, map_zero]
    have hres_expand : IsLocalRing.residue E.1 ⟨_, hsum_mem⟩ =
        ∑ e ∈ P.support,
          algebraMap C (IsLocalRing.ResidueField E.1) (P.coeff e) *
            (IsLocalRing.residue E.1 ⟨u, hu_mem⟩) ^ (e 0 + e 1 - m) * t ^ (e 1) := by
      have h1 : (⟨∑ e ∈ P.support, algebraMap C K (P.coeff e) * u ^ (e 0 + e 1 - m) * (v / u) ^ (e 1), hsum_mem⟩ : E.1) =
          ∑ e ∈ P.support, algebraMap C E.1 (P.coeff e) * ⟨u, hu_mem⟩ ^ (e 0 + e 1 - m) * ⟨v / u, ht_mem⟩ ^ (e 1) := by
        apply Subtype.ext
        change _ = (Subalgebra.val E.1) (∑ e ∈ P.support, _)
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow]; rfl
    rw [hres_expand] at hres_sum
    rw [← hres_sum]
    dsimp only [Q]
    rw [map_sum, ← Finset.sum_filter_add_sum_filter_not P.support (fun e => e 0 + e 1 = m)]
    have hrest0 : ∑ e ∈ P.support.filter (fun e => ¬ e 0 + e 1 = m),
        algebraMap C (IsLocalRing.ResidueField E.1) (P.coeff e) *
          (IsLocalRing.residue E.1 ⟨u, hu_mem⟩) ^ (e 0 + e 1 - m) * t ^ (e 1) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      obtain ⟨heS, hne⟩ := Finset.mem_filter.mp he
      have hle : m ≤ e 0 + e 1 := he₀_min e heS
      have hpos : 0 < e 0 + e 1 - m := by omega
      rw [hu_res0, zero_pow (Nat.ne_of_gt hpos), mul_zero, zero_mul]
    rw [hrest0, add_zero]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨_, hdeg⟩ := Finset.mem_filter.mp he
    rw [hdeg, Nat.sub_self, pow_zero, mul_one, Polynomial.aeval_monomial]
  have hQ_ne0 : Q ≠ 0 := by
    intro hQ0
    have hcoeff0 : Q.coeff (e₀ 1) = 0 := by rw [hQ0, Polynomial.coeff_zero]
    change Polynomial.lcoeff C (e₀ 1) Q = 0 at hcoeff0
    dsimp only [Q] at hcoeff0
    rw [map_sum] at hcoeff0
    have hsingle : (∑ e ∈ P.support.filter (fun e => e 0 + e 1 = m),
          Polynomial.lcoeff C (e₀ 1) (Polynomial.monomial (e 1) (P.coeff e))) =
        Polynomial.lcoeff C (e₀ 1) (Polynomial.monomial (e₀ 1) (P.coeff e₀)) :=
      Finset.sum_eq_single_of_mem e₀ (Finset.mem_filter.mpr ⟨he₀_mem, rfl⟩) fun e he hne => by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
        have h1ne : e 1 ≠ e₀ 1 := fun h1 => hne (by
          ext i; fin_cases i
          · have hdeg := (Finset.mem_filter.mp he).2; dsimp [m] at hdeg
            change e 0 = e₀ 0; omega
          · exact h1)
        simp [h1ne]
    rw [hsingle, Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same] at hcoeff0
    exact (MvPolynomial.mem_support_iff.mp he₀_mem) hcoeff0
  have ht_alg : IsAlgebraic C t := ⟨Q, hQ_ne0, hQ_eval⟩
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_isAlgebraic_field ht_alg
  exact ht_nc ⟨c, hc⟩

omit [IsAlgClosed C] in
/-- For algebraically independent `u, v ∈ K` over `C`, the localization `A_loc = C[u, v]_{(u, v)}`
inside `K` is a 2D smooth local ring (`IsSmoothLocal2D A_loc`) with maximal ideal `(u, v)`
and fraction field `K_0 = IntermediateField.adjoin C {u, v}`! -/
theorem isSmoothLocal2D_locSubalgebra_uv {u v : K} (hind : AlgebraicIndependent C ![u, v]) :
    let A0 : Subalgebra C K := Algebra.adjoin C ({u, v} : Set K)
    let uA : A0 := ⟨u, Algebra.subset_adjoin (Set.mem_insert u {v})⟩
    let vA : A0 := ⟨v, Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
    let m0 : Ideal A0 := Ideal.span ({uA, vA} : Set A0)
    ∃ (hm0 : m0.IsMaximal),
      letI : m0.IsPrime := hm0.isPrime
      let Aloc : Subalgebra C K := locSubalgebra A0 m0
      letI : IsLocalRing Aloc := locSubalgebra_isLocalRing A0 m0
      LocalSurface2D7000.IsSmoothLocal2D Aloc ∧
      maximalIdeal Aloc = Ideal.span ({⟨u, le_locSubalgebra A0 m0 uA.2⟩,
        ⟨v, le_locSubalgebra A0 m0 vA.2⟩} : Set Aloc) ∧
      (∀ z : Aloc, ∃ c : C, z - algebraMap C Aloc c ∈ maximalIdeal Aloc) ∧
      (∀ (K0 : IntermediateField C K), K0 = IntermediateField.adjoin C ({u, v} : Set K) →
        Aloc.toSubring ≤ K0.toSubring) := by
  intro A0 uA vA m0
  -- Ring isomorphism `MvPolynomial (Fin 2) C ≃ₐ[C] A0`:
  have hrange : (MvPolynomial.aeval (![u, v] : Fin 2 → K)).range = A0 := by
    rw [MvPolynomial.aeval_range]
    congr 1
    rw [Set.range_eq_iff]
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i
      · exact Set.mem_insert u {v}
      · exact Set.mem_insert_of_mem u (Set.mem_singleton v)
    · rintro x (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  let ePoly : MvPolynomial (Fin 2) C ≃ₐ[C] A0 :=
    (AlgEquiv.ofInjective (MvPolynomial.aeval (![u, v] : Fin 2 → K))
      (algebraicIndependent_iff_injective_aeval.mp hind)).trans (Subalgebra.equivOfEq _ _ hrange)
  have hePoly_X0 : ePoly (MvPolynomial.X 0) = uA := Subtype.ext (by simp [ePoly, uA])
  have hePoly_X1 : ePoly (MvPolynomial.X 1) = vA := Subtype.ext (by simp [ePoly, vA])
  -- Evaluation at `(0, 0)` gives `A0 →ₐ[C] C` with kernel `m0`:
  let ev0 : A0 →ₐ[C] C := (MvPolynomial.aeval (0 : Fin 2 → C)).comp ePoly.symm.toAlgHom
  have hev0_ker : RingHom.ker ev0.toRingHom = m0 := by
    apply le_antisymm
    · intro a ha
      let P := ePoly.symm a
      have ha_eq : a = ePoly P := (ePoly.apply_symm_apply a).symm
      have hP0 : MvPolynomial.aeval (0 : Fin 2 → C) P = 0 := ha
      have hconst0 : P.coeff 0 = 0 := by
        rw [← MvPolynomial.constantCoeff_eq]; simpa [MvPolynomial.aeval_zero] using hP0
      have hP_mem : P ∈ Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) C)) := by
        rw [P.as_sum]
        refine Ideal.sum_mem _ fun e he => ?_
        have he_ne0 : e ≠ 0 := fun h0 => by
          rw [h0] at he; exact (MvPolynomial.mem_support_iff.mp he) hconst0
        have hex : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
          by_contra h; push Not at h; apply he_ne0; ext i; fin_cases i
          · exact h.1
          · exact h.2
        rcases hex with h0 | h1
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
          have hmul : MvPolynomial.monomial e (P.coeff e) =
              MvPolynomial.X 0 * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![k, e 1]) (P.coeff e) := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
            refine congr_arg (fun d => MvPolynomial.monomial d (P.coeff e)) ?_
            ext i; fin_cases i
            · simp [hk, Nat.add_comm]
            · simp
          rw [hmul]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1
          have hmul : MvPolynomial.monomial e (P.coeff e) =
              MvPolynomial.X 1 * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![e 0, k]) (P.coeff e) := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
            refine congr_arg (fun d => MvPolynomial.monomial d (P.coeff e)) ?_
            ext i; fin_cases i
            · simp
            · simp [hk, Nat.add_comm]
          rw [hmul]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      rw [ha_eq]
      have hmap : Ideal.map ePoly.toRingHom (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set _)) = m0 := by
        rw [Ideal.map_span, Set.image_pair]
        change Ideal.span {ePoly (MvPolynomial.X 0), ePoly (MvPolynomial.X 1)} = m0
        rw [hePoly_X0, hePoly_X1]
      rw [← hmap]
      exact Ideal.mem_map_of_mem _ hP_mem
    · rw [Ideal.span_le]
      rintro a (rfl | rfl)
      · change MvPolynomial.aeval (0 : Fin 2 → C) (ePoly.symm uA) = 0
        rw [← hePoly_X0, ePoly.symm_apply_apply]; simp
      · change MvPolynomial.aeval (0 : Fin 2 → C) (ePoly.symm vA) = 0
        rw [← hePoly_X1, ePoly.symm_apply_apply]; simp
  have hev0_surj : Function.Surjective ev0.toRingHom := fun c => ⟨algebraMap C A0 c, ev0.commutes c⟩
  have hm0 : m0.IsMaximal := by
    rw [← hev0_ker]
    exact RingHom.ker_isMaximal_of_surjective ev0.toRingHom hev0_surj
  have : m0.IsPrime := hm0.isPrime
  let Aloc : Subalgebra C K := locSubalgebra A0 m0
  let : Algebra A0 Aloc := (Subalgebra.inclusion (le_locSubalgebra A0 m0)).toRingHom.toAlgebra
  have hnoethA0 : IsNoetherianRing A0 := Algebra.FiniteType.isNoetherianRing C A0
  have hloc_isLoc : IsLocalization.AtPrime Aloc m0 := locSubalgebra_isLocalization A0 m0
  have : IsNoetherianRing Aloc := locSubalgebra_isNoetherianRing A0 m0
  have : IsLocalRing Aloc := locSubalgebra_isLocalRing A0 m0
  let uL : Aloc := ⟨u, le_locSubalgebra A0 m0 uA.2⟩
  let vL : Aloc := ⟨v, le_locSubalgebra A0 m0 vA.2⟩
  have hmax : maximalIdeal Aloc = Ideal.span ({uL, vL} : Set Aloc) := by
    have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := Aloc) m0
    rw [← hmap, Ideal.map_span, Set.image_pair]; rfl
  have hresC : ∀ z : Aloc, ∃ c : C, z - algebraMap C Aloc c ∈ maximalIdeal Aloc := by
    intro z
    obtain ⟨r, s, hs, hz⟩ := z.2
    have hsc0 : ev0 s ≠ 0 := fun h0 => hs (hev0_ker ▸ h0)
    let c : C := ev0 r / ev0 s
    refine ⟨c, ?_⟩
    have hnum_m0 : r - algebraMap C A0 c * s ∈ m0 := by
      rw [← hev0_ker, RingHom.mem_ker]
      change ev0 (r - algebraMap C A0 c * s) = 0
      rw [map_sub, map_mul, ev0.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        div_mul_cancel₀ _ hsc0, sub_self]
    have hsub : z - algebraMap C Aloc c =
        (⟨(r - algebraMap C A0 c * s).1, le_locSubalgebra A0 m0 (r - algebraMap C A0 c * s).2⟩ : Aloc) *
          ⟨(s.1)⁻¹, ⟨1, s, hs, (one_div s.1).symm⟩⟩ := by
      apply Subtype.ext
      change z.1 - algebraMap C K c = (r.1 - algebraMap C K c * s.1) * s.1⁻¹
      have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact m0.zero_mem)
      rw [hz]; field_simp [hs0]
    rw [hsub]
    have hmem_max : (⟨(r - algebraMap C A0 c * s).1, le_locSubalgebra A0 m0 (r - algebraMap C A0 c * s).2⟩ : Aloc) ∈
        maximalIdeal Aloc := by
      have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := Aloc) m0
      rw [← hmap]
      exact Ideal.mem_map_of_mem (algebraMap A0 Aloc) hnum_m0
    exact (maximalIdeal Aloc).mul_mem_right _ hmem_max
  -- Prove `Aloc ⧸ (uL)` is a DVR via `Aloc →+* Localization.AtPrime (Ideal.span {X})` (`C[X]_{(X)}`)!
  let pX : Ideal C[X] := Ideal.span ({Polynomial.X} : Set C[X])
  have hpX_prime : pX.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  have : pX.IsPrime := hpX_prime
  -- Ring homomorphism `A0 →+* C[X]` sending `u ↦ 0, v ↦ X`:
  let projV : A0 →+* C[X] := (MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → C[X])).toRingHom.comp ePoly.symm.toRingHom
  have hprojV_u : projV uA = 0 := by
    change MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → C[X]) (ePoly.symm uA) = 0
    rw [← hePoly_X0, ePoly.symm_apply_apply]; simp
  have hprojV_v : projV vA = Polynomial.X := by
    change MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → C[X]) (ePoly.symm vA) = Polynomial.X
    rw [← hePoly_X1, ePoly.symm_apply_apply]; simp
  have hprojV_surj : Function.Surjective projV := by
    intro q
    let P : MvPolynomial (Fin 2) C := Polynomial.aeval (MvPolynomial.X 1) q
    refine ⟨ePoly P, ?_⟩
    change MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → C[X]) (ePoly.symm (ePoly P)) = q
    rw [ePoly.symm_apply_apply]
    dsimp only [P]
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        map_mul, map_pow, AlgHom.commutes, MvPolynomial.aeval_X]; rfl
  have hprojV_ker : RingHom.ker projV = Ideal.span ({uA} : Set A0) := by
    apply le_antisymm
    · intro a ha
      let P := ePoly.symm a
      have ha_eq : a = ePoly P := (ePoly.apply_symm_apply a).symm
      have hP0 : MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → C[X]) P = 0 := ha
      -- Every monomial in `P` with `e 0 = 0` must have coefficient `0` since `X^(e 1)` are linearly independent!
      have he0_pos : ∀ e ∈ P.support, e 0 ≠ 0 := by
        intro e he h0
        have hcoeff0 : Polynomial.lcoeff C (e 1) (MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → C[X]) P) = 0 := by
          rw [hP0, map_zero]
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum] at hcoeff0
        rw [Finset.sum_eq_single e
          (fun e' he' hne => by
            rw [Fin.prod_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.lcoeff_apply]
            by_cases h0' : e' 0 = 0
            · rw [h0', pow_zero, one_mul]
              change (Polynomial.C (P.coeff e') * Polynomial.X ^ e' 1).coeff (e 1) = 0
              rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
              have h1ne : e' 1 ≠ e 1 := fun h1 => hne (by ext i; fin_cases i <;> [exact h0'.trans h0.symm; exact h1])
              simp [h1ne]
            · rw [zero_pow h0', zero_mul, mul_zero, Polynomial.coeff_zero])
          (fun h => absurd he h)] at hcoeff0
        rw [Fin.prod_univ_two] at hcoeff0
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, pow_zero, one_mul, Polynomial.lcoeff_apply] at hcoeff0
        change (Polynomial.C (P.coeff e) * Polynomial.X ^ e 1).coeff (e 1) = 0 at hcoeff0
        rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_same] at hcoeff0
        exact (MvPolynomial.mem_support_iff.mp he) hcoeff0
      have hP_mem : P ∈ Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) C)) := by
        rw [P.as_sum]
        refine Ideal.sum_mem _ fun e he => ?_
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (he0_pos e he)
        have hmul : MvPolynomial.monomial e (P.coeff e) =
            MvPolynomial.X 0 * MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![k, e 1]) (P.coeff e) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          refine congr_arg (fun d => MvPolynomial.monomial d (P.coeff e)) ?_
          ext i; fin_cases i
          · simp [hk, Nat.add_comm]
          · simp
        rw [hmul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      rw [ha_eq]
      have hmap : Ideal.map ePoly.toRingHom (Ideal.span ({MvPolynomial.X 0} : Set _)) = Ideal.span ({uA} : Set A0) := by
        rw [Ideal.map_span, Set.image_singleton]
        change Ideal.span {ePoly (MvPolynomial.X 0)} = Ideal.span {uA}
        rw [hePoly_X0]
      rw [← hmap]
      exact Ideal.mem_map_of_mem _ hP_mem
    · rw [Ideal.span_singleton_le_iff_mem]; exact hprojV_u
  -- Lift `projV` to `Aloc →+* Localization.AtPrime pX` with kernel `Ideal.span {uL}`:
  have hprojV_m0 : ∀ s : m0.primeCompl, IsUnit (algebraMap C[X] (Localization.AtPrime pX) (projV s.1)) := by
    intro ⟨s, hs⟩
    apply IsLocalization.map_units (Localization.AtPrime pX) (⟨projV s, ?_⟩ : pX.primeCompl)
    intro hp
    have hp' : projV s ∈ Ideal.span ({Polynomial.X} : Set C[X]) := hp
    rw [Ideal.mem_span_singleton] at hp'
    obtain ⟨q, hq⟩ := hp'
    have hev_s : ev0 s = (projV s).coeff 0 := by
      let P := ePoly.symm s
      have hs_eq : s = ePoly P := (ePoly.apply_symm_apply s).symm
      rw [hs_eq]
      change MvPolynomial.aeval (0 : Fin 2 → C) (ePoly.symm (ePoly P)) =
        (MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → C[X]) (ePoly.symm (ePoly P))).coeff 0
      rw [ePoly.symm_apply_apply]
      induction P using MvPolynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, Polynomial.coeff_add, ha, hb]
      | monomial e c =>
        rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, Fin.prod_univ_two]
        simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply]
        by_cases h0 : e 0 = 0
        · by_cases h1 : e 1 = 0
          · simp [h0, h1]
          · simp [h0, zero_pow h1, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Ne.symm h1]
        · simp [zero_pow h0]
    have hcoeff0 : (projV s).coeff 0 = 0 := by rw [hq]; simp
    exact hs (hev0_ker ▸ (hev_s.trans hcoeff0))
  let φLoc : Aloc →+* Localization.AtPrime pX :=
    IsLocalization.lift (M := m0.primeCompl) (g := (algebraMap C[X] (Localization.AtPrime pX)).comp projV) hprojV_m0
  have hφLoc_surj : Function.Surjective φLoc := by
    intro y
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hy⟩ := IsLocalization.mk'_surjective pX.primeCompl y
    dsimp only at hy; subst hy
    obtain ⟨ra, rfl⟩ := hprojV_surj a
    obtain ⟨rb, rfl⟩ := hprojV_surj b
    have hrb_notm0 : rb ∉ m0 := fun hm => by
      have h0 : ev0 rb = 0 := by change rb ∈ RingHom.ker ev0.toRingHom; rw [hev0_ker]; exact hm
      have hcoeff : (projV rb).coeff 0 = 0 := by
        let P := ePoly.symm rb
        have hrb_eq : rb = ePoly P := (ePoly.apply_symm_apply rb).symm
        rw [hrb_eq] at h0 ⊢
        have h1 : (MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → C[X]) P).coeff 0 =
            MvPolynomial.aeval (0 : Fin 2 → C) P := by
          induction P using MvPolynomial.induction_on' with
          | add f g hf hg => rw [map_add, map_add, Polynomial.coeff_add, hf, hg]
          | monomial e c =>
            rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_two, Fin.prod_univ_two]
            simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply]
            by_cases h0' : e 0 = 0
            · by_cases h1' : e 1 = 0
              · simp [h0', h1']
              · simp [h0', zero_pow h1', Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Ne.symm h1']
            · simp [zero_pow h0']
        change (MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → C[X]) (ePoly.symm (ePoly P))).coeff 0 = 0
        rw [ePoly.symm_apply_apply, h1]
        simpa [ev0] using h0
      exact hb (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr hcoeff))
    refine ⟨IsLocalization.mk' Aloc ra (⟨rb, hrb_notm0⟩ : m0.primeCompl), ?_⟩
    rw [IsLocalization.lift_mk'_spec]
    change algebraMap C[X] (Localization.AtPrime pX) (projV ra) =
      algebraMap C[X] (Localization.AtPrime pX) (projV rb) *
        IsLocalization.mk' (Localization.AtPrime pX) (projV ra) ⟨projV rb, hb⟩
    exact (IsLocalization.mk'_spec' (Localization.AtPrime pX) (projV ra) ⟨projV rb, hb⟩).symm
  have hφLoc_ker : RingHom.ker φLoc = Ideal.span ({uL} : Set Aloc) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨⟨r, ⟨s, hs⟩⟩, hzeq⟩ := IsLocalization.mk'_surjective m0.primeCompl z
      dsimp only at hzeq; subst hzeq
      have h0 : algebraMap C[X] (Localization.AtPrime pX) (projV r) = 0 := by
        have h1 := (IsLocalization.lift_mk'_spec (S := Aloc) (M := m0.primeCompl)
          (g := (algebraMap C[X] (Localization.AtPrime pX)).comp projV) hprojV_m0
          r (φLoc (IsLocalization.mk' Aloc r ⟨s, hs⟩)) (⟨s, hs⟩ : m0.primeCompl)).mp rfl
        rw [RingHom.mem_ker.mp hz, mul_zero] at h1
        exact h1
      have hpr0 : projV r = 0 :=
        IsLocalization.injective (M := pX.primeCompl) (Localization.AtPrime pX)
          (fun _ hx => mem_nonZeroDivisors_of_ne_zero fun h => hx (h ▸ pX.zero_mem))
          (h0.trans (map_zero _).symm)
      have hr_u : r ∈ Ideal.span ({uA} : Set A0) := hprojV_ker ▸ hpr0
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hr_u
      have hz_eq : IsLocalization.mk' Aloc r ⟨s, hs⟩ = uL * IsLocalization.mk' Aloc a ⟨s, hs⟩ := by
        rw [ha, show IsLocalization.mk' Aloc (uA * a) ⟨s, hs⟩ =
          algebraMap A0 Aloc uA * IsLocalization.mk' Aloc a ⟨s, hs⟩ from by
            rw [← IsLocalization.mk'_one (M := m0.primeCompl) Aloc uA, ← IsLocalization.mk'_mul, one_mul]]
        rfl
      rw [hz_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change φLoc (algebraMap A0 Aloc uA) = 0
      rw [IsLocalization.lift_eq, RingHom.comp_apply, hprojV_u, map_zero]
  let eQuot : (Aloc ⧸ Ideal.span ({uL} : Set Aloc)) ≃+* Localization.AtPrime pX :=
    (Ideal.quotEquivOfEq hφLoc_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφLoc_surj)
  have : IsDomain (Aloc ⧸ Ideal.span ({uL} : Set Aloc)) := eQuot.toMulEquiv.isDomain (Localization.AtPrime pX)
  have hDVR_pX : IsDiscreteValuationRing (Localization.AtPrime pX) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C[X]
      (fun h => Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp h)) (Localization.AtPrime pX)
  have hDVR_quot : IsDiscreteValuationRing (Aloc ⧸ Ideal.span ({uL} : Set Aloc)) :=
    LocalSurface2D7000.IsSmoothLocal2D.dvr_of_ringEquiv eQuot.symm
  have huL_ne0 : uL ≠ 0 := fun h0 => by
    have hu0 : u = 0 := congr_arg Subtype.val h0
    have := (algebraicIndependent_iff.mp hind) (MvPolynomial.X 0) (by simp [hu0])
    exact MvPolynomial.X_ne_zero 0 this
  have hsmooth : LocalSurface2D7000.IsSmoothLocal2D Aloc :=
    ⟨⟨uL, vL, huL_ne0, hmax, inferInstance, hDVR_quot⟩⟩
  refine ⟨hm0, hsmooth, hmax, hresC, fun K0 hK0 => ?_⟩
  subst hK0
  rintro x ⟨r, s, _, rfl⟩
  have hA0_le : A0.toSubring ≤ (IntermediateField.adjoin C ({u, v} : Set K)).toSubring := by
    intro y hy
    refine Algebra.adjoin_induction ?_ (fun c => IntermediateField.algebraMap_mem _ c)
      (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun _ _ _ _ h1 h2 => mul_mem h1 h2) hy
    intro z hz; exact IntermediateField.subset_adjoin C _ hz
  exact IntermediateField.div_mem _ (hA0_le r.2) (hA0_le s.2)

end AlgIndepSmoothBase

/-! ## Section 2: Separability of `K / C(u, v)` from Nonzero Jacobian `jac u v ≠ 0` -/

section SeparabilityFromJac

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]
variable [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
variable [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K]

omit [IsAlgClosed C] in
/-- Every `C`-derivation `D : Derivation C K K` is determined by its values on `X0` and `z0`:
`D x = D X0 * derX x + D z0 * derZ x` for all `x ∈ K`! -/
private lemma derivation_eq_linComb_derX_derZ (D : Derivation C K K) (x : K) :
    D x = D (algebraMap (K0Field C) K (K0Field.X0 C)) * SurfaceCanonical7000.derX C K x +
      D (algebraMap (K0Field C) K (K0Field.z0 C)) * SurfaceCanonical7000.derZ C K x := by
  let Δ : Derivation C K K :=
    D - D (algebraMap (K0Field C) K (K0Field.X0 C)) • SurfaceCanonical7000.derX C K -
        D (algebraMap (K0Field C) K (K0Field.z0 C)) • SurfaceCanonical7000.derZ C K
  suffices hΔ : ∀ y : K, Δ y = 0 by
    have h := hΔ x
    change D x - D (algebraMap (K0Field C) K (K0Field.X0 C)) * SurfaceCanonical7000.derX C K x -
      D (algebraMap (K0Field C) K (K0Field.z0 C)) * SurfaceCanonical7000.derZ C K x = 0 at h
    linear_combination h
  have hΔX : Δ (algebraMap (K0Field C) K (K0Field.X0 C)) = 0 := by
    change D _ - D _ * SurfaceCanonical7000.derX C K _ - D _ * SurfaceCanonical7000.derZ C K _ = 0
    rw [SurfaceCanonical7000.derX_X0, SurfaceCanonical7000.derZ_X0]; ring
  have hΔZ : Δ (algebraMap (K0Field C) K (K0Field.z0 C)) = 0 := by
    change D _ - D _ * SurfaceCanonical7000.derX C K _ - D _ * SurfaceCanonical7000.derZ C K _ = 0
    rw [SurfaceCanonical7000.derX_z0, SurfaceCanonical7000.derZ_z0]; ring
  -- `Δ` vanishes on `K0Field C = RatFunc (RatFunc C)`:
  have hΔ_RatX : ∀ r : RatFunc C, Δ (algebraMap (K0Field C) K (algebraMap (RatFunc C) (K0Field C) r)) = 0 := by
    have hpolyX : ∀ p : C[X], Δ (algebraMap (K0Field C) K (algebraMap (RatFunc C) (K0Field C) (algebraMap C[X] (RatFunc C) p))) = 0 := fun p => by
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, add_zero]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
          Derivation.leibniz, Derivation.leibniz_pow]
        have hc : algebraMap (K0Field C) K (algebraMap (RatFunc C) (K0Field C) (algebraMap C[X] (RatFunc C) (Polynomial.C c))) =
            algebraMap C K c := by
          have h1 : algebraMap C[X] (RatFunc C) (Polynomial.C c) = algebraMap C (RatFunc C) c := rfl
          rw [h1, ← IsScalarTower.algebraMap_apply C (RatFunc C) (K0Field C),
            ← IsScalarTower.algebraMap_apply C (K0Field C) K]
        have hX : algebraMap (K0Field C) K (algebraMap (RatFunc C) (K0Field C) (algebraMap C[X] (RatFunc C) Polynomial.X)) =
            algebraMap (K0Field C) K (K0Field.X0 C) := rfl
        rw [hc, Derivation.map_algebraMap, hX, hΔX]; simp
    intro r
    obtain ⟨num, den, _, rfl⟩ := IsFractionRing.div_surjective (A := C[X]) r
    rw [map_div₀, map_div₀, Derivation.leibniz_div, hpolyX num, hpolyX den]; simp
  have hΔ_K0 : ∀ a : K0Field C, Δ (algebraMap (K0Field C) K a) = 0 := by
    let φ : RatFunc (RatFunc C) →+* K := (algebraMap (K0Field C) K).comp (K0Field.equivRatFunc C).symm.toRingHom
    have hpolyZ : ∀ p : (RatFunc C)[X],
        Δ (φ (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) p)) = 0 := fun p => by
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
      | monomial n r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          Derivation.leibniz, Derivation.leibniz_pow]
        have hr : φ (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) (Polynomial.C r)) =
            algebraMap (K0Field C) K (algebraMap (RatFunc C) (K0Field C) r) := by
          change algebraMap (K0Field C) K ((K0Field.equivRatFunc C).symm (algebraMap (RatFunc C) (RatFunc (RatFunc C)) r)) = _
          rw [(K0Field.equivRatFunc C).symm.commutes]
        have hZ : φ (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) Polynomial.X) =
            algebraMap (K0Field C) K (K0Field.z0 C) := rfl
        rw [hr, hΔ_RatX r, hZ, hΔZ]; simp
    intro a
    obtain ⟨num, den, _, hdiv⟩ := IsFractionRing.div_surjective (A := (RatFunc C)[X]) (K0Field.equivRatFunc C a)
    have ha_eq : algebraMap (K0Field C) K a =
        φ (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) num) /
        φ (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) den) := by
      rw [← map_div₀, hdiv]
      change algebraMap (K0Field C) K a = algebraMap (K0Field C) K ((K0Field.equivRatFunc C).symm (K0Field.equivRatFunc C a))
      rw [AlgEquiv.symm_apply_apply]
    rw [ha_eq, Derivation.leibniz_div, hpolyZ num, hpolyZ den]; simp
  -- Since `K / K0Field C` is finite separable, `Δ` vanishes on all of `K`:
  intro y
  let p : Polynomial (K0Field C) := minpoly (K0Field C) y
  have hp_sep : p.Separable := Algebra.IsSeparable.isSeparable (K0Field C) y
  have hpy0 : Polynomial.aeval y p = 0 := minpoly.aeval (K0Field C) y
  have hΔ_aeval : ∀ q : Polynomial (K0Field C),
      Δ (Polynomial.aeval y q) = Polynomial.aeval y q.derivative * Δ y := fun q => by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, Polynomial.derivative_add, map_add, hf, hg, add_mul]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow,
        map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Derivation.leibniz, hΔ_K0 c, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        Derivation.leibniz_pow]
      cases n with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          map_mul, map_natCast]
        simp only [nsmul_eq_mul, smul_eq_mul]; ring
  have hmul0 : Polynomial.aeval y p.derivative * Δ y = 0 := by
    rw [← hΔ_aeval p, hpy0, map_zero]
  have hder_ne0 : Polynomial.aeval y p.derivative ≠ 0 := by
    intro h0
    have hdvd : p ∣ p.derivative := minpoly.dvd (K0Field C) y h0
    have hcop : IsCoprime p p.derivative := hp_sep
    obtain ⟨a, b, hab⟩ := hcop
    obtain ⟨c, hc⟩ := hdvd
    have hunit : IsUnit p := isUnit_iff_exists_inv.mpr ⟨a + b * c, by linear_combination hab - b * hc⟩
    exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral y)).not_isUnit hunit
  exact (mul_eq_zero.mp hmul0).resolve_left hder_ne0

omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Step 1 of `exists_nontrivial_derivation_of_not_isSeparable`: if `K / K0` is finite and
not separable, there exists a prime `p = char K`, an intermediate field `F : IntermediateField K0 K`,
and `β ∈ K` such that `F(β) = ⊤`, `β^p ∈ F`, and `minpoly F β = X^p - β^p`. -/
private lemma exists_p_power_step_of_not_isSeparable
    (K0 : IntermediateField C K) [FiniteDimensional K0 K]
    (hnot : ¬ Algebra.IsSeparable K0 K) :
    let p : ℕ := ringChar K
    ∃ (_ : Nat.Prime p) (_ : CharP K p) (F : IntermediateField K0 K) (β : K) (hβp : β ^ p ∈ F),
      minpoly F β = (Polynomial.X : Polynomial F) ^ p - Polynomial.C (⟨β ^ p, hβp⟩ : F) ∧
      IntermediateField.adjoin F ({β} : Set K) = ⊤ := by
  have hchar_pos : 0 < ringChar K := by
    by_contra h0; push Not at h0
    have hrc0 : ringChar K = 0 := Nat.le_zero.mp h0
    have hcp0 : CharP K 0 := hrc0 ▸ ringChar.charP K
    have hc0 : CharZero K := CharP.charP_to_charZero K
    have : CharZero K0 := charZero_of_injective_algebraMap (algebraMap ℚ K0).injective
    exact hnot inferInstance
  let p : ℕ := ringChar K
  have hp_char : CharP K p := ringChar.charP K
  have : NeZero p := ⟨Nat.ne_of_gt hchar_pos⟩
  have : Fact (Nat.Prime p) := CharP.char_is_prime_of_pos K p
  have hp_prime : Nat.Prime p := Fact.out
  let Ks := separableClosure K0 K
  have hKs_lt : Ks < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => hnot ⟨fun x => ?_⟩
    have hx : x ∈ Ks := htop.symm ▸ trivial
    exact mem_separableClosure_iff.mp hx
  let S_sub : Set ℕ := {n | ∃ F : IntermediateField K0 K, Ks ≤ F ∧ F < ⊤ ∧ Module.finrank K0 F.toSubmodule = n}
  have hS_ne : S_sub.Nonempty := ⟨Module.finrank K0 Ks.toSubmodule, Ks, le_rfl, hKs_lt, rfl⟩
  have hS_bdd : BddAbove S_sub := ⟨Module.finrank K0 K, by
    rintro n ⟨F, _, _, rfl⟩; exact Submodule.finrank_le F.toSubmodule⟩
  let nmax := sSup S_sub
  obtain ⟨F, hKs_F, hF_lt, hF_dim⟩ :
      ∃ F : IntermediateField K0 K, Ks ≤ F ∧ F < ⊤ ∧ Module.finrank K0 F.toSubmodule = nmax :=
    Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨γ, hγ_notF⟩ : ∃ γ : K, γ ∉ F := by
    by_contra hall; push Not at hall
    exact hF_lt.ne (eq_top_iff.mpr fun x _ => hall x)
  have hγ_pinsep : ∃ k : ℕ, γ ^ (p ^ k) ∈ F := by
    have : IsPurelyInseparable Ks K := inferInstance
    obtain ⟨k, ⟨a, ha⟩⟩ := IsPurelyInseparable.pow_mem Ks p γ
    exact ⟨k, hKs_F (ha ▸ a.2)⟩
  let kmin := Nat.find hγ_pinsep
  have hkmin_spec : γ ^ (p ^ kmin) ∈ F := Nat.find_spec hγ_pinsep
  have hkmin_pos : 0 < kmin := by
    by_contra h0; push Not at h0
    have hk0 : kmin = 0 := Nat.le_zero.mp h0
    rw [hk0, pow_zero, pow_one] at hkmin_spec
    exact hγ_notF hkmin_spec
  let β : K := γ ^ (p ^ (kmin - 1))
  have hβ_notF : β ∉ F := Nat.find_min hγ_pinsep (by omega)
  have hβp_memF : β ^ p ∈ F := by
    have heq : β ^ p = γ ^ (p ^ kmin) := by
      dsimp only [β]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hkmin_pos]
    rw [heq]; exact hkmin_spec
  let Fβ : IntermediateField K0 K := IntermediateField.adjoin K0 ((F : Set K) ∪ {β})
  have hF_le_Fβ : F ≤ Fβ := fun x hx => IntermediateField.subset_adjoin K0 _ (Set.mem_union_left _ hx)
  have hF_lt_Fβ : F.toSubmodule < Fβ.toSubmodule := by
    refine lt_of_le_of_ne hF_le_Fβ fun hEq => hβ_notF ?_
    have hβ_mem : β ∈ Fβ.toSubmodule := IntermediateField.subset_adjoin K0 _ (Set.mem_union_right _ rfl)
    rw [← hEq] at hβ_mem; exact hβ_mem
  have hFβ_top : Fβ = ⊤ := by
    by_contra hne_top
    have hlt_top : Fβ < ⊤ := lt_top_iff_ne_top.mpr hne_top
    have hdim_gt : Module.finrank K0 F.toSubmodule < Module.finrank K0 Fβ.toSubmodule :=
      Submodule.finrank_lt_finrank_of_lt hF_lt_Fβ
    have hle_max : Module.finrank K0 Fβ.toSubmodule ≤ nmax :=
      le_csSup hS_bdd ⟨Fβ, le_trans hKs_F hF_le_Fβ, hlt_top, rfl⟩
    omega
  let aF : F := ⟨β ^ p, hβp_memF⟩
  let q : Polynomial F := Polynomial.X ^ p - Polynomial.C aF
  have hq_mon : q.Monic := Polynomial.monic_X_pow_sub_C aF hp_prime.ne_zero
  have hq_eval : Polynomial.aeval β q = 0 := by simp [q, aF]
  have hq_irred : Irreducible q := by
    by_contra hred
    have hmin_dvd : minpoly F β ∣ q := minpoly.dvd F β hq_eval
    have hmin_mon : (minpoly F β).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral β)
    have hmin_lt : (minpoly F β).natDegree < p := by
      have hle := Polynomial.natDegree_le_of_dvd hmin_dvd hq_mon.ne_zero
      rw [Polynomial.natDegree_X_pow_sub_C] at hle
      refine lt_of_le_of_ne hle fun heq => hred ?_
      have hEq : minpoly F β = q := Polynomial.eq_of_monic_of_associated hmin_mon hq_mon
        (associated_of_dvd_dvd hmin_dvd (by
          obtain ⟨r, hr⟩ := hmin_dvd
          have hr_deg : r.natDegree = 0 := by
            have := congr_arg Polynomial.natDegree hr
            rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_mul hmin_mon.ne_zero (fun h0 => hq_mon.ne_zero (by rw [hr, h0, mul_zero])), heq] at this
            omega
          have hr_mon : r.Monic := by
            have := congr_arg Polynomial.leadingCoeff hr
            rw [hq_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hmin_mon.leadingCoeff, one_mul] at this
            exact this.symm
          have hr1 : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr_mon hr_deg
          rw [hr, hr1, mul_one]))
      rw [← hEq]; exact minpoly.irreducible (Algebra.IsIntegral.isIntegral β)
    have hq_map : q.map (algebraMap F K) = (Polynomial.X - Polynomial.C β) ^ p := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      have hchar_pow := sub_pow_char (R := K[X]) Polynomial.X (Polynomial.C β)
      rw [hchar_pow]
      change Polynomial.X ^ p - Polynomial.C (β ^ p) = Polynomial.X ^ p - Polynomial.C β ^ p
      rw [map_pow]
    have hmin_map_dvd : (minpoly F β).map (algebraMap F K) ∣ (Polynomial.X - Polynomial.C β) ^ p := by
      rw [← hq_map]; exact Polynomial.map_dvd (algebraMap F K) hmin_dvd
    have hirr_lin : Irreducible (Polynomial.X - Polynomial.C β) := Polynomial.irreducible_X_sub_C β
    obtain ⟨d, _, hassoc⟩ := (dvd_prime_pow hirr_lin.prime p).mp hmin_map_dvd
    have hEq_map : (minpoly F β).map (algebraMap F K) = (Polynomial.X - Polynomial.C β) ^ d :=
      Polynomial.eq_of_monic_of_associated (hmin_mon.map _) ((Polynomial.monic_X_sub_C β).pow d) hassoc
    have hd_eq : d = (minpoly F β).natDegree := by
      have h1 := congr_arg Polynomial.natDegree hEq_map
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
      exact h1.symm
    have hd_pos : 0 < d := by rw [hd_eq]; exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral β)
    have hd_lt_p : d < p := by omega
    have hcoeff_mem : ((minpoly F β).map (algebraMap F K)).coeff (d - 1) ∈ F := by
      rw [Polynomial.coeff_map]; exact ((minpoly F β).coeff (d - 1)).2
    have hbinom : ((Polynomial.X - Polynomial.C β) ^ d).coeff (d - 1) = -((d : K) * β) := by
      change Polynomial.lcoeff K (d - 1) ((Polynomial.X - Polynomial.C β) ^ d) = -((d : K) * β)
      rw [sub_eq_add_neg, add_pow, map_sum, Finset.sum_eq_single (d - 1)
        (fun i _ hne => by
          rw [Polynomial.lcoeff_apply, mul_assoc, ← Polynomial.C_neg, ← map_pow, mul_comm (Polynomial.X ^ i),
            ← Polynomial.C_eq_natCast, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
          simp [hne])
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
      rw [Polynomial.lcoeff_apply, mul_assoc, ← Polynomial.C_neg, ← map_pow, mul_comm (Polynomial.X ^ (d - 1)),
        ← Polynomial.C_eq_natCast, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_same]
      have hsub : d - (d - 1) = 1 := by omega
      rw [← Nat.choose_symm (by omega : d - 1 ≤ d), hsub, pow_one, Nat.choose_one_right]; ring
    rw [hEq_map, hbinom] at hcoeff_mem
    have hd_ne0 : (d : K) ≠ 0 := by
      intro h0
      have hdvd_p : p ∣ d := (CharP.cast_eq_zero_iff K p d).mp h0
      exact Nat.not_lt.mpr (Nat.le_of_dvd hd_pos hdvd_p) hd_lt_p
    have hβ_eq : β = (-(d : K))⁻¹ * (-((d : K) * β)) := by
      rw [show -((d : K) * β) = -(d : K) * β from by ring, inv_mul_cancel_left₀ (neg_ne_zero.mpr hd_ne0)]
    exact hβ_notF (hβ_eq ▸ F.mul_mem (F.inv_mem (F.neg_mem (F.natCast_mem d))) hcoeff_mem)
  have hmin_eq : minpoly F β = q := Polynomial.eq_of_monic_of_associated
    (minpoly.monic (Algebra.IsIntegral.isIntegral β)) hq_mon
    (associated_of_dvd_dvd (minpoly.dvd F β hq_eval)
      ((minpoly.irreducible (Algebra.IsIntegral.isIntegral β)).dvd_symm hq_irred (minpoly.dvd F β hq_eval)))
  have hF_adjoin : IntermediateField.adjoin F ({β} : Set K) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x ∈ Fβ := hFβ_top.symm ▸ trivial
    change x ∈ IntermediateField.adjoin K0 ((F : Set K) ∪ {β}) at hx
    let M : IntermediateField K0 K :=
      { carrier := (IntermediateField.adjoin F ({β} : Set K) : Set K)
        mul_mem' := fun {a b} ha hb => IntermediateField.mul_mem _ ha hb
        add_mem' := fun {a b} ha hb => IntermediateField.add_mem _ ha hb
        inv_mem' := fun {a} ha => IntermediateField.inv_mem _ ha
        algebraMap_mem' := fun a => IntermediateField.algebraMap_mem _ (algebraMap K0 F a) }
    have hFβ_le_M : Fβ ≤ M := IntermediateField.adjoin_le_iff.mpr (by
      rintro z (hzF | rfl)
      · exact IntermediateField.algebraMap_mem _ (⟨z, hzF⟩ : F)
      · exact IntermediateField.subset_adjoin F _ rfl)
    exact hFβ_le_M hx
  exact ⟨hp_prime, hp_char, F, β, hβp_memF, hmin_eq, hF_adjoin⟩

omit [IsAlgClosed C] [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K] [Algebra.IsSeparable (K0Field C) K] in
/-- Step 2 of `exists_nontrivial_derivation_of_not_isSeparable`: given `F(β) = K` with
`minpoly F β = X^p - β^p` in characteristic `p`, lift `d/dX` to a `C`-derivation `D` vanishing on `K0` with `D β = 1`. -/
private lemma exists_nontrivial_derivation_of_not_isSeparable
    (K0 : IntermediateField C K) [FiniteDimensional K0 K]
    (hnot : ¬ Algebra.IsSeparable K0 K) :
    ∃ D : Derivation C K K, (∀ a : K0, D a.1 = 0) ∧ ∃ β : K, D β ≠ 0 := by
  let p : ℕ := ringChar K
  obtain ⟨hp_prime, hp_char, F, β, hβp_memF, hmin_eq, hF_adjoin⟩ :=
    exists_p_power_step_of_not_isSeparable K0 hnot
  let aF : F := ⟨β ^ p, hβp_memF⟩
  let q : Polynomial F := Polynomial.X ^ p - Polynomial.C aF
  have hq_eval : Polynomial.aeval β q = 0 := by simp [q, aF]
  let pb : PowerBasis F K :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) β)).map
      ((IntermediateField.equivOfEq hF_adjoin).trans IntermediateField.topEquiv)
  have hpb_gen : pb.gen = β := rfl
  have hker_eval : ∀ r : Polynomial F, Polynomial.aeval β r = 0 → Polynomial.aeval β r.derivative = 0 := by
    intro r hr0
    obtain ⟨s, rfl⟩ := minpoly.dvd F β hr0
    rw [hmin_eq, Polynomial.derivative_mul, map_add, map_mul, map_mul, hq_eval, zero_mul, add_zero]
    have hq_der : q.derivative = 0 := by
      dsimp only [q]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
      have hpF : (p : F) = 0 := Subtype.ext (CharP.cast_eq_zero K p)
      rw [hpF, map_zero, zero_mul]
    rw [hq_der, map_zero, zero_mul]
  have hsurj_eval : Function.Surjective (Polynomial.aeval (R := F) β) := fun x => by
    have hrepr := pb.basis.sum_repr x
    refine ⟨∑ i : Fin pb.dim, Polynomial.C (pb.basis.repr x i) * Polynomial.X ^ i.1, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← hrepr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, PowerBasis.coe_basis, hpb_gen, Algebra.smul_def]
  let Dfun : K → K := fun x => Polynomial.aeval β (hsurj_eval x).choose.derivative
  have hDfun_aeval : ∀ r : Polynomial F, Dfun (Polynomial.aeval β r) = Polynomial.aeval β r.derivative := fun r => by
    dsimp only [Dfun]
    let r' := (hsurj_eval (Polynomial.aeval β r)).choose
    have hr' : Polynomial.aeval β r' = Polynomial.aeval β r := (hsurj_eval (Polynomial.aeval β r)).choose_spec
    have hdiff : Polynomial.aeval β (r' - r) = 0 := by rw [map_sub, hr', sub_self]
    have hder := hker_eval (r' - r) hdiff
    rw [Polynomial.derivative_sub, map_sub, sub_eq_zero] at hder
    exact hder
  let D : Derivation C K K :=
    { toFun := Dfun
      map_add' := fun x y => by
        obtain ⟨rx, rfl⟩ := hsurj_eval x
        obtain ⟨ry, rfl⟩ := hsurj_eval y
        rw [← map_add, hDfun_aeval, hDfun_aeval, hDfun_aeval, Polynomial.derivative_add, map_add]
      map_smul' := fun c x => by
        obtain ⟨rx, rfl⟩ := hsurj_eval x
        have hcF : algebraMap C K c = algebraMap F K (algebraMap C F c) := rfl
        have hsm : c • Polynomial.aeval β rx = Polynomial.aeval β (Polynomial.C (algebraMap C F c) * rx) := by
          rw [Algebra.smul_def, map_mul, Polynomial.aeval_C, hcF]
        rw [hsm, hDfun_aeval, hDfun_aeval, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          map_mul, Polynomial.aeval_C, ← hcF, ← Algebra.smul_def]; rfl
      map_one_eq_zero' := by
        change Dfun 1 = 0
        rw [show (1 : K) = Polynomial.aeval β (1 : Polynomial F) from (map_one _).symm, hDfun_aeval,
          Polynomial.derivative_one, map_zero]
      leibniz' := fun x y => by
        change Dfun (x * y) = x * Dfun y + y * Dfun x
        obtain ⟨rx, rfl⟩ := hsurj_eval x
        obtain ⟨ry, rfl⟩ := hsurj_eval y
        rw [← map_mul, hDfun_aeval, hDfun_aeval, hDfun_aeval, Polynomial.derivative_mul, map_add,
          map_mul, map_mul]; ring }
  refine ⟨D, fun a => ?_, β, ?_⟩
  · have haF : a.1 = Polynomial.aeval β (Polynomial.C (algebraMap K0 F a)) := by simp
    change Dfun a.1 = 0
    rw [haF, hDfun_aeval, Polynomial.derivative_C, map_zero]
  · change Dfun β ≠ 0
    rw [show β = Polynomial.aeval β (Polynomial.X : Polynomial F) from (Polynomial.aeval_X _).symm,
      hDfun_aeval, Polynomial.derivative_X, map_one]
    exact one_ne_zero

omit [IsAlgClosed C] in
/-- **Separability Criterion from Nonzero Jacobian**: if `jac u v ≠ 0` and `K / K0` is finite
(where `K0 = C(u, v)`), then `K / K0` is SEPARABLE (`Algebra.IsSeparable K0 K`)! -/
theorem isSeparable_of_jac_ne_zero {u v : K}
    (hjac : SurfaceCanonical7000.jac (C := C) u v ≠ 0)
    (K0 : IntermediateField C K) (huK0 : u ∈ K0) (hvK0 : v ∈ K0)
    [FiniteDimensional K0 K] :
    Algebra.IsSeparable K0 K := by
  by_contra hnot
  obtain ⟨D, hDK0, β, hDβ⟩ := exists_nontrivial_derivation_of_not_isSeparable K0 hnot
  have hDu : D u = 0 := hDK0 ⟨u, huK0⟩
  have hDv : D v = 0 := hDK0 ⟨v, hvK0⟩
  have heq_u := derivation_eq_linComb_derX_derZ D u
  have heq_v := derivation_eq_linComb_derX_derZ D v
  rw [hDu] at heq_u
  rw [hDv] at heq_v
  -- Cramer's rule with determinant `jac u v = derX u * derZ v - derZ u * derX v ≠ 0`:
  have hDX0 : D (algebraMap (K0Field C) K (K0Field.X0 C)) = 0 := by
    have hmul : D (algebraMap (K0Field C) K (K0Field.X0 C)) * SurfaceCanonical7000.jac (C := C) u v = 0 := by
      unfold SurfaceCanonical7000.jac
      linear_combination -(SurfaceCanonical7000.derZ C K v) * heq_u + (SurfaceCanonical7000.derZ C K u) * heq_v
    exact (mul_eq_zero.mp hmul).resolve_right hjac
  have hDZ0 : D (algebraMap (K0Field C) K (K0Field.z0 C)) = 0 := by
    have hmul : D (algebraMap (K0Field C) K (K0Field.z0 C)) * SurfaceCanonical7000.jac (C := C) u v = 0 := by
      unfold SurfaceCanonical7000.jac
      linear_combination (SurfaceCanonical7000.derX C K v) * heq_u - (SurfaceCanonical7000.derX C K u) * heq_v
    exact (mul_eq_zero.mp hmul).resolve_right hjac
  have hDβ0 : D β = 0 := by
    rw [derivation_eq_linComb_derX_derZ D β, hDX0, hDZ0, zero_mul, zero_mul, add_zero]
  exact hDβ hDβ0

/-- If at a closed point `P_v` on `E`, `u ∈ P_v.1` generates `E` locally (`Ideal.span {u} = Ideal.span {localEq E}`)
and `t = v / u ∈ P_v.1` has `localInterLength P_v t (localEq E) = 1`, then `jac u v ≠ 0`! -/
theorem jac_uv_ne_zero_of_simple_zero (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    {P : S.toProjModel.ClosedPt} {u v : K} (hu0 : u ≠ 0)
    (huP : u ∈ P.1) (htP : v / u ∈ P.1)
    (hu_span : Ideal.span ({⟨u, huP⟩} : Set P.1) = Ideal.span ({localEq S P E} : Set P.1))
    (hlen1 : LocalSurface2D7000.localInterLength P.1 ⟨v / u, htP⟩ (localEq S P E) = 1) :
    SurfaceCanonical7000.jac (C := C) u v ≠ 0 := by
  let uP : P.1 := ⟨u, huP⟩
  let tP : P.1 := ⟨v / u, htP⟩
  have hspan_eq : Ideal.span ({uP, tP} : Set P.1) = Ideal.span ({tP, localEq S P E} : Set P.1) := by
    have h1 : Ideal.span ({uP} : Set P.1) ⊔ Ideal.span ({tP} : Set P.1) =
        Ideal.span ({localEq S P E} : Set P.1) ⊔ Ideal.span ({tP} : Set P.1) := by rw [hu_span]
    rw [← Ideal.span_union, ← Ideal.span_union, Set.singleton_union, Set.singleton_union] at h1
    rw [h1, Set.pair_comm]
  have hmax : maximalIdeal P.1 = Ideal.span ({uP, tP} : Set P.1) := by
    rw [hspan_eq]
    let I : Ideal P.1 := Ideal.span ({tP, localEq S P E} : Set P.1)
    have hlen_I : Module.length P.1 (P.1 ⧸ I) = 1 := by
      have htoNat : (Module.length P.1 (P.1 ⧸ I)).toNat = 1 := hlen1
      have hne_top : Module.length P.1 (P.1 ⧸ I) ≠ ⊤ := by
        intro htop; rw [htop] at htoNat; simp at htoNat
      rw [← ENat.natCast_toNat hne_top, htoNat]; rfl
    exact (eq_maximalIdeal_of_length_one hlen_I).symm
  have hjac_ut : SurfaceCanonical7000.jac (C := C) u (v / u) ≠ 0 :=
    (SurfaceCanonical7000.jac_params_ne_zero_and_div_mem S P hmax).1
  have hv_eq : v = u * (v / u) := (mul_div_cancel₀ v hu0).symm
  have hjac_uv : SurfaceCanonical7000.jac (C := C) u v = u * SurfaceCanonical7000.jac (C := C) u (v / u) := by
    conv_lhs => rw [hv_eq]
    unfold SurfaceCanonical7000.jac
    rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hjac_uv]
  exact mul_ne_zero hu0 hjac_ut

end SeparabilityFromJac

/-! ## Section 3: Valuation Criterion, Blowup DVR `V_0`, Rank-1 Reduction, and `O_{S', Q_E} = R_1` -/

section BlowupDVRAndNakayama

variable {C K : Type*} [Field C] [IsAlgClosed C] [Field K] [Algebra C K]

/-- Every global section `f ∈ divSpace S H'` satisfies `f / localDivEq S P H' ∈ P.1` at every closed point `P`! -/
lemma div_localDivEq_mem_of_mem_divSpace (S : SmoothProjSurface C K) (P : S.toProjModel.ClosedPt)
    (H' : S.Div) {f : K} (hf : f ∈ divSpace S H') :
    f / localDivEq S P H' ∈ P.1 := by
  refine mem_closedPt_of_ordVal_nonneg S P ?_
  by_cases hf0 : f = 0
  · left; rw [hf0, zero_div]
  · right; intro D' hPD'
    rw [div_eq_mul_inv, ordVal_mul S D' hf0 (inv_ne_zero (localDivEq_ne_zero S P H')),
      ordVal_inv S D' (localDivEq S P H'), ordVal_localDivEq S P H' D' hPD']
    have h1 := hf.resolve_left hf0 D'
    omega

/-- **Valuation Criterion of Integrality (`S'.affineChart 0` integral over `C[u, v]`)**:
If `S' : ProjModel C K` has all coordinates in `divSpace S H'`, `s_0 = S'.coords 0`,
`s_1 = S'.coords 1`, `s_2 = S'.coords 2`, and `Z(s_0) ∩ Z(s_1) ∩ Z(s_2) = ∅` on `S`, then
every element of `S'.affineChart 0` is integral over `A_0 = Algebra.adjoin C {s_1/s_0, s_2/s_0}`! -/
theorem integral_chart0_of_empty_triple_inter (S : SmoothProjSurface C K) (S' : ProjModel C K)
    (H' : S.Div) (hcoords_mem : ∀ i, S'.coords i ∈ divSpace S H')
    (h_no_common : ∀ P : S.toProjModel.ClosedPt,
      IsUnit (⟨S'.coords 0 / localDivEq S P H', div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 0)⟩ : P.1) ∨
      IsUnit (⟨S'.coords 1 / localDivEq S P H', div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 1)⟩ : P.1) ∨
      IsUnit (⟨S'.coords 2 / localDivEq S P H', div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem 2)⟩ : P.1)) :
    let A0 : Subalgebra C K := Algebra.adjoin C ({S'.coords 1 / S'.coords 0, S'.coords 2 / S'.coords 0} : Set K)
    ∀ x ∈ S'.affineChart 0, IsIntegral A0 x := by
  intro A0 x hx
  -- By `iInf_valuationSubring_superset`, it suffices to show `x ∈ V` for every `V : ValuationSubring K` with `A0 ≤ V`!
  suffices hval : ∀ V : ValuationSubring K, A0.toSubring ≤ V.toSubring → x ∈ V by
    have hmem_inf : x ∈ (⨅ V : {V : ValuationSubring K // (A0 : Set K) ⊆ V.toSubring}, V.1.toSubring) := by
      rw [Subring.mem_iInf]
      rintro ⟨V, hV⟩
      exact hval V (fun y hy => hV hy)
    rw [iInf_valuationSubring_superset] at hmem_inf
    have hcl : Subring.closure (A0 : Set K) = A0.toSubring := Subring.closure_eq A0.toSubring
    rw [hcl] at hmem_inf
    exact hmem_inf
  intro V hAV
  have hC_V : ∀ c : C, algebraMap C K c ∈ V := fun c => hAV (A0.algebraMap_mem c)
  -- Helper: if `O ≤ V` is a local subring of `K` with `IsLocalHom (O → V)` and `P` is a closed point with `P.1 ≤ O`,
  -- then `S'.affineChart 0 ≤ V`!
  have hcenter_mem : ∀ (P : S.toProjModel.ClosedPt) (O : Subalgebra C K) [IsLocalRing O]
      (hPO : P.1 ≤ O) (hOV : O.toSubring ≤ V.toSubring)
      (hloc : IsLocalHom (Subring.inclusion hOV)),
      (S'.affineChart 0).toSubring ≤ V.toSubring := by
    intro P O _ hPO hOV hloc
    let hP := localDivEq S P H'
    have hP0 : hP ≠ 0 := localDivEq_ne_zero S P H'
    have hmem_P : ∀ i, S'.coords i / hP ∈ P.1 := fun i =>
      div_localDivEq_mem_of_mem_divSpace S P H' (hcoords_mem i)
    -- Show `S'.coords 0 / hP` is a UNIT in `O` (else it lies in `m_O ⊆ m_V`, contradicting `u, v ∈ V`!):
    have h0_unit : IsUnit (⟨S'.coords 0 / hP, hPO (hmem_P 0)⟩ : O) := by
      by_contra hnu
      have h0_mO : (⟨S'.coords 0 / hP, hPO (hmem_P 0)⟩ : O) ∈ maximalIdeal O :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have h0_mV : (⟨S'.coords 0 / hP, hOV (hPO (hmem_P 0))⟩ : V) ∈ maximalIdeal V :=
        (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
          hnu (IsLocalHom.map_nonunit (f := Subring.inclusion hOV) (⟨S'.coords 0 / hP, hPO (hmem_P 0)⟩ : O) hu)
      have hnu_P : ¬ IsUnit (⟨S'.coords 0 / hP, hmem_P 0⟩ : P.1) := fun hu =>
        hnu (hu.map (Subalgebra.inclusion hPO).toRingHom)
      have hor := (h_no_common P).resolve_left hnu_P
      have hcontra : ∀ (a : Fin (S'.numCoords + 1)),
          S'.coords a / S'.coords 0 ∈ V →
          IsUnit (⟨S'.coords a / hP, hmem_P a⟩ : P.1) → False := fun a haV haU => by
        have haU_V : IsUnit (⟨S'.coords a / hP, hOV (hPO (hmem_P a))⟩ : V) :=
          (haU.map (Subalgebra.inclusion hPO).toRingHom).map (Subring.inclusion hOV)
        obtain ⟨w, hw⟩ := haU_V
        have ha0 : S'.coords a / hP ≠ 0 := div_ne_zero (S'.coords_ne_zero a) hP0
        have hw1 : (w⁻¹ : Vˣ).1.1 = (S'.coords a / hP)⁻¹ := by
          have h1 := congr_arg Subtype.val w.mul_inv
          have h2 : w.1.1 = S'.coords a / hP := congr_arg Subtype.val hw
          apply mul_left_cancel₀ ha0
          rw [mul_inv_cancel₀ ha0, ← h2]; exact h1
        have hinv_mem : S'.coords 0 / S'.coords a ∈ V := by
          have heq : S'.coords 0 / S'.coords a = (S'.coords 0 / hP) * (w⁻¹ : Vˣ).1.1 := by
            rw [hw1]; field_simp [hP0, S'.coords_ne_zero a]
          rw [heq]; exact V.toSubring.mul_mem (hOV (hPO (hmem_P 0))) (w⁻¹ : Vˣ).1.2
        have hinv_mV : (⟨S'.coords 0 / S'.coords a, hinv_mem⟩ : V) ∈ maximalIdeal V := by
          have heq : (⟨S'.coords 0 / S'.coords a, hinv_mem⟩ : V) =
              ⟨S'.coords 0 / hP, hOV (hPO (hmem_P 0))⟩ * (w⁻¹ : Vˣ).1 := by
            apply Subtype.ext
            change S'.coords 0 / S'.coords a = (S'.coords 0 / hP) * (w⁻¹ : Vˣ).1.1
            rw [hw1]; field_simp [hP0, S'.coords_ne_zero a]
          rw [heq]; exact (maximalIdeal V).mul_mem_right _ h0_mV
        have hprod1 : (⟨S'.coords 0 / S'.coords a, hinv_mem⟩ : V) * ⟨S'.coords a / S'.coords 0, haV⟩ = 1 := by
          apply Subtype.ext; change (S'.coords 0 / S'.coords a) * (S'.coords a / S'.coords 0) = 1
          field_simp [S'.coords_ne_zero 0, S'.coords_ne_zero a]
        exact (maximalIdeal.isMaximal V).ne_top
          (Ideal.eq_top_of_isUnit_mem _ (hprod1 ▸ (maximalIdeal V).mul_mem_right _ hinv_mV) isUnit_one)
      rcases hor with h1U | h2U
      · exact hcontra 1 (hAV (Algebra.subset_adjoin (Set.mem_insert _ _))) h1U
      · exact hcontra 2 (hAV (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl))) h2U
    -- Since `S'.coords 0 / hP` is a unit in `O ≤ V`, every generator `S'.coords i / S'.coords 0` lies in `O ≤ V`!
    intro y hy
    refine Algebra.adjoin_induction ?_ hC_V
      (fun _ _ _ _ h1 h2 => V.toSubring.add_mem h1 h2)
      (fun _ _ _ _ h1 h2 => V.toSubring.mul_mem h1 h2) hy
    rintro _ ⟨i, rfl⟩
    obtain ⟨w, hw⟩ := h0_unit
    have h0ne : S'.coords 0 / hP ≠ 0 := div_ne_zero (S'.coords_ne_zero 0) hP0
    have hw_inv : (w⁻¹ : Oˣ).1.1 = (S'.coords 0 / hP)⁻¹ := by
      have h1 := congr_arg Subtype.val w.mul_inv
      have h2 : w.1.1 = S'.coords 0 / hP := congr_arg Subtype.val hw
      apply mul_left_cancel₀ h0ne; rw [mul_inv_cancel₀ h0ne, ← h2]; exact h1
    have hmemO : S'.coords i / S'.coords 0 ∈ O := by
      have heq : S'.coords i / S'.coords 0 = (S'.coords i / hP) * (w⁻¹ : Oˣ).1.1 := by
        rw [hw_inv]; field_simp [hP0, S'.coords_ne_zero 0]
      rw [heq]; exact O.mul_mem (hPO (hmem_P i)) (w⁻¹ : Oˣ).1.2
    exact hOV hmemO
  -- Now find the center of `V` on `S`: pick `i₀` maximizing `V.valuation (S.coords i)`:
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (S.coords i))
    ⟨0, Finset.mem_univ 0⟩
  have hAi0_V : (S.affineChart i₀).toSubring ≤ V.toSubring := by
    intro y hy
    refine Algebra.adjoin_induction ?_ hC_V
      (fun _ _ _ _ h1 h2 => V.toSubring.add_mem h1 h2)
      (fun _ _ _ _ h1 h2 => V.toSubring.mul_mem h1 h2) hy
    rintro _ ⟨j, rfl⟩
    change S.coords j / S.coords i₀ ∈ V
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hi₀_max j (Finset.mem_univ j)) zero_le
  let pV : Ideal (S.affineChart i₀) := (maximalIdeal V).comap (Subring.inclusion hAi0_V)
  have hpV_prime : pV.IsPrime := Ideal.IsPrime.comap _
  by_cases hpV_bot : pV = ⊥
  · -- `pV = ⊥`: every nonzero element of `S.affineChart i₀` is a unit in `V`, so `V = ⊤`!
    have hV_top : ∀ y : K, y ∈ V := fun y => by
      have : IsFractionRing (S.affineChart i₀) K := S.affineChart_isFractionRing i₀
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S.affineChart i₀) y
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      have hb_unit : IsUnit (⟨b.1, hAi0_V b.2⟩ : V) := by
        by_contra hnu
        have : b ∈ pV := (IsLocalRing.mem_maximalIdeal _).mpr hnu
        rw [hpV_bot, Ideal.mem_bot] at this
        exact hb0 this
      obtain ⟨w, hw⟩ := hb_unit
      have hwinv : (w⁻¹ : Vˣ).1.1 = b.1⁻¹ := by
        have h1 := congr_arg Subtype.val w.mul_inv
        have h2 : w.1.1 = b.1 := congr_arg Subtype.val hw
        apply mul_left_cancel₀ (Subtype.coe_ne_coe.mpr hb0)
        rw [mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hb0), ← h2]; exact h1
      change a.1 / b.1 ∈ V
      rw [div_eq_mul_inv, ← hwinv]
      exact V.toSubring.mul_mem (hAi0_V a.2) (w⁻¹ : Vˣ).1.2
    exact hV_top x
  · by_cases hpV_max : pV.IsMaximal
    · -- Closed point center `P`!
      let P : S.toProjModel.ClosedPt := ⟨locSubalgebra (S.affineChart i₀) pV, i₀, pV, hpV_max, rfl⟩
      have : IsLocalRing P.1 := locSubalgebra_isLocalRing (S.affineChart i₀) pV
      have hPV : P.1.toSubring ≤ V.toSubring := by
        rintro y ⟨r, s, hs, rfl⟩
        have hs_unit : IsUnit (⟨s.1, hAi0_V s.2⟩ : V) := by
          by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        obtain ⟨w, hw⟩ := hs_unit
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact pV.zero_mem)
        have hwinv : (w⁻¹ : Vˣ).1.1 = s.1⁻¹ := by
          have h1 := congr_arg Subtype.val w.mul_inv
          have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
          apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
        rw [div_eq_mul_inv, ← hwinv]; exact V.toSubring.mul_mem (hAi0_V r.2) (w⁻¹ : Vˣ).1.2
      have hloc : IsLocalHom (Subring.inclusion hPV) := ⟨fun ⟨y, hy⟩ hyU => by
        obtain ⟨r, s, hs, rfl⟩ := hy
        have hr_not : r ∉ pV := fun hrp => by
          have hs_unit : IsUnit (⟨s.1, hAi0_V s.2⟩ : V) := by
            by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
          have hr_mV : (⟨r.1, hAi0_V r.2⟩ : V) ∈ maximalIdeal V := hrp
          have hmul : (⟨r.1 / s.1, hPV ⟨r, s, hs, rfl⟩⟩ : V) * ⟨s.1, hAi0_V s.2⟩ = ⟨r.1, hAi0_V r.2⟩ := by
            apply Subtype.ext; exact div_mul_cancel₀ r.1 (fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact pV.zero_mem))
          exact (maximalIdeal.isMaximal V).ne_top
            (Ideal.eq_top_of_isUnit_mem _ (hmul ▸ hr_mV) (hyU.mul hs_unit))
        exact isUnit_iff_exists_inv.mpr ⟨⟨s.1 / r.1, ⟨s, r, hr_not, rfl⟩⟩, Subtype.ext (by
          have hr0 : r.1 ≠ 0 := fun h0 => hr_not (by rw [show r = 0 from Subtype.ext h0]; exact pV.zero_mem)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact pV.zero_mem)
          change (r.1 / s.1) * (s.1 / r.1) = 1; field_simp [hr0, hs0])⟩⟩
      exact hcenter_mem P P.1 le_rfl hPV hloc hx
    · -- Prime divisor center `D`!
      let D : S.toProjModel.PrimeDiv := ⟨locSubalgebra (S.affineChart i₀) pV, i₀, pV, hpV_prime, hpV_bot, hpV_max, rfl⟩
      have : IsLocalRing D.1 := locSubalgebra_isLocalRing (S.affineChart i₀) pV
      obtain ⟨m, hm_max, hpV_m⟩ := Ideal.exists_le_maximal pV hpV_prime.ne_top
      have : m.IsPrime := hm_max.isPrime
      let P : S.toProjModel.ClosedPt := ⟨locSubalgebra (S.affineChart i₀) m, i₀, m, hm_max, rfl⟩
      have hPD : P.1 ≤ D.1 := by
        rintro y ⟨r, s, hs, rfl⟩; exact ⟨r, s, fun h => hs (hpV_m h), rfl⟩
      have hDV : D.1.toSubring ≤ V.toSubring := by
        rintro y ⟨r, s, hs, rfl⟩
        have hs_unit : IsUnit (⟨s.1, hAi0_V s.2⟩ : V) := by
          by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
        obtain ⟨w, hw⟩ := hs_unit
        have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact pV.zero_mem)
        have hwinv : (w⁻¹ : Vˣ).1.1 = s.1⁻¹ := by
          have h1 := congr_arg Subtype.val w.mul_inv
          have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
          apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
        rw [div_eq_mul_inv, ← hwinv]; exact V.toSubring.mul_mem (hAi0_V r.2) (w⁻¹ : Vˣ).1.2
      have hloc : IsLocalHom (Subring.inclusion hDV) := ⟨fun ⟨y, hy⟩ hyU => by
        obtain ⟨r, s, hs, rfl⟩ := hy
        have hr_not : r ∉ pV := fun hrp => by
          have hs_unit : IsUnit (⟨s.1, hAi0_V s.2⟩ : V) := by
            by_contra hnu; exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
          have hmul : (⟨r.1 / s.1, hDV ⟨r, s, hs, rfl⟩⟩ : V) * ⟨s.1, hAi0_V s.2⟩ = ⟨r.1, hAi0_V r.2⟩ := by
            apply Subtype.ext; exact div_mul_cancel₀ r.1 (fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact pV.zero_mem))
          exact (maximalIdeal.isMaximal V).ne_top
            (Ideal.eq_top_of_isUnit_mem _ (hmul ▸ hrp) (hyU.mul hs_unit))
        exact isUnit_iff_exists_inv.mpr ⟨⟨s.1 / r.1, ⟨s, r, hr_not, rfl⟩⟩, Subtype.ext (by
          have hr0 : r.1 ≠ 0 := fun h0 => hr_not (by rw [show r = 0 from Subtype.ext h0]; exact pV.zero_mem)
          have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact pV.zero_mem)
          change (r.1 / s.1) * (s.1 / r.1) = 1; field_simp [hr0, hs0])⟩⟩
      exact hcenter_mem P D.1 hPD hDV hloc hx

/-- **Gauss's Content / Non-Zerodivisor Lemma over a Noetherian Local Ring `A`**:
If `A` is a Noetherian local ring, `S(T) ∈ A[T]` has at least one unit coefficient (i.e.,
does not vanish modulo `maximalIdeal A`), and `S(T) * W(T) = 0`, then `W(T) = 0`! -/
lemma gauss_nonzerodivisor_local {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {S W : A[X]} (hS : ∃ i, IsUnit (S.coeff i)) (hSW : S * W = 0) : W = 0 := by
  by_contra hW0
  -- Consider the nonzero finitely generated ideal `I` of `A` generated by all coefficients of `W`:
  let I : Ideal A := Ideal.span (Set.range W.coeff)
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    apply hW0; ext n
    have : W.coeff n ∈ I := Ideal.subset_span ⟨n, rfl⟩
    rw [hbot, Ideal.mem_bot] at this; exact this
  -- By Nakayama, `maximalIdeal A * I < I`:
  have hMI_lt : maximalIdeal A * I < I := by
    refine lt_of_le_of_ne Ideal.mul_le_right fun heq => hI_ne_bot ?_
    exact Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal A) I
      (IsNoetherian.noetherian I) (by rw [smul_eq_mul, heq])
      (by
        rw [Ring.jacobson, Module.jacobson]
        refine le_sInf fun N hN => ?_
        have hN_max : (N : Ideal A).IsMaximal := Ideal.isMaximal_def.mpr hN
        exact (IsLocalRing.eq_maximalIdeal hN_max).ge)
  -- Pick maximal index `k` with `W.coeff k ∉ maximalIdeal A * I`, and maximal index `j` with `IsUnit (S.coeff j)`:
  have hex_k : ∃ n ∈ W.support, W.coeff n ∉ maximalIdeal A * I := by
    by_contra hall; push Not at hall
    have hI_le : I ≤ maximalIdeal A * I := by
      rw [Ideal.span_le]; rintro _ ⟨n, rfl⟩
      by_cases hn : n ∈ W.support
      · exact hall n hn
      · rw [Polynomial.notMem_support_iff.mp hn]; exact Ideal.zero_mem _
    exact hMI_lt.not_ge hI_le
  let badW := W.support.filter (fun n => W.coeff n ∉ maximalIdeal A * I)
  have hbadW_ne : badW.Nonempty := by
    obtain ⟨n, hn1, hn2⟩ := hex_k; exact ⟨n, Finset.mem_filter.mpr ⟨hn1, hn2⟩⟩
  let k := badW.max' hbadW_ne
  have hk_not : W.coeff k ∉ maximalIdeal A * I := (Finset.mem_filter.mp (Finset.max'_mem badW hbadW_ne)).2
  have hk_max : ∀ n, k < n → W.coeff n ∈ maximalIdeal A * I := fun n hkn => by
    by_cases hn : n ∈ W.support
    · by_contra hnot
      have hmem : n ∈ badW := Finset.mem_filter.mpr ⟨hn, hnot⟩
      exact absurd (Finset.le_max' badW n hmem) (not_le.mpr hkn)
    · rw [Polynomial.notMem_support_iff.mp hn]; exact Ideal.zero_mem _
  let badS := S.support.filter (fun n => IsUnit (S.coeff n))
  have hbadS_ne : badS.Nonempty := by
    obtain ⟨i, hi⟩ := hS
    exact ⟨i, Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hi.ne_zero, hi⟩⟩
  let j := badS.max' hbadS_ne
  have hj_unit : IsUnit (S.coeff j) := (Finset.mem_filter.mp (Finset.max'_mem badS hbadS_ne)).2
  have hj_max : ∀ n, j < n → S.coeff n ∈ maximalIdeal A := fun n hjn => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hmem : n ∈ badS := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hu.ne_zero, hu⟩
    exact absurd (Finset.le_max' badS n hmem) (not_le.mpr hjn)
  -- Look at coefficient `(j + k)` of `S * W = 0`: every term except `(j, k)` lies in `maximalIdeal A * I`!
  have hcoeff0 : (S * W).coeff (j + k) = 0 := by rw [hSW, Polynomial.coeff_zero]
  rw [Polynomial.coeff_mul] at hcoeff0
  have hrest_mem : ∑ p ∈ (Finset.antidiagonal (j + k)).erase (j, k), S.coeff p.1 * W.coeff p.2 ∈ maximalIdeal A * I := by
    refine Ideal.sum_mem _ fun p hp => ?_
    obtain ⟨hne, hant⟩ := Finset.mem_erase.mp hp
    have hsum : p.1 + p.2 = j + k := Finset.mem_antidiagonal.mp hant
    have hlt_or : j < p.1 ∨ k < p.2 := by
      by_contra h; push Not at h
      exact hne (Prod.ext (by omega) (by omega))
    rcases hlt_or with hj1 | hk2
    · exact Ideal.mul_mem_mul (hj_max p.1 hj1) (Ideal.subset_span ⟨p.2, rfl⟩)
    · exact Ideal.mul_mem_left _ _ (hk_max p.2 hk2)
  have hsplit : S.coeff j * W.coeff k +
      ∑ p ∈ (Finset.antidiagonal (j + k)).erase (j, k), S.coeff p.1 * W.coeff p.2 = 0 := by
    have h1 := Finset.add_sum_erase (Finset.antidiagonal (j + k))
      (fun p : ℕ × ℕ => S.coeff p.1 * W.coeff p.2)
      (a := (j, k)) (Finset.mem_antidiagonal.mpr rfl)
    rw [hcoeff0] at h1; exact h1
  have hjk_mem : S.coeff j * W.coeff k ∈ maximalIdeal A * I := by
    have heq : S.coeff j * W.coeff k = -(∑ p ∈ (Finset.antidiagonal (j + k)).erase (j, k), S.coeff p.1 * W.coeff p.2) :=
      eq_neg_of_add_eq_zero_left hsplit
    rw [heq]; exact (maximalIdeal A * I).neg_mem hrest_mem
  obtain ⟨u, hu⟩ := hj_unit
  have hk_mem : W.coeff k ∈ maximalIdeal A * I := by
    have heq : W.coeff k = (u⁻¹ : Aˣ).1 * (S.coeff j * W.coeff k) := by
      rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [heq]; exact Ideal.mul_mem_left _ _ hjk_mem
  exact hk_not hk_mem

/-- Packaged data for the blowup DVR `V_0 = C(t)[u]_{(u)}` inside `K_0 = C(u, v)` (`t = v / u`). -/
structure BlowupDVRData (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    (u v : K) (Aloc : Subalgebra C K) where
  K0 : IntermediateField C K
  Kt : IntermediateField C K
  hK0 : K0 = IntermediateField.adjoin C ({u, v} : Set K)
  hKt : Kt = IntermediateField.adjoin C ({v / u} : Set K)
  V0 : Subalgebra C K
  hDVR : IsDiscreteValuationRing V0
  hAloc_le : Aloc ≤ V0
  hV0_le_E : V0 ≤ E.1
  hKt_le_V0 : Kt.toSubalgebra ≤ V0
  hV0_le_K0 : V0.toSubring ≤ K0.toSubring
  hu_mem : u ∈ V0
  hfrac : ∀ x : K0, ∃ (a b : V0), b ≠ 0 ∧ x.1 = a.1 / b.1
  hmax_eq : maximalIdeal V0 = Ideal.span ({⟨u, hu_mem⟩} : Set V0)
  hres_Kt : ∀ z : V0, ∃ c : Kt, z - ⟨c.1, hKt_le_V0 c.2⟩ ∈ Ideal.span ({⟨u, hu_mem⟩} : Set V0)
  /-- `R_tu = Kt[u]` sits inside `V0` and every element of `V0` is `r / s` with `r, s ∈ R_tu`, `s ∉ (u)`. -/
  hdenom_Kt : ∀ z : V0, ∃ (f g : Polynomial Kt),
    g.coeff 0 ≠ 0 ∧ z.1 = Polynomial.aeval u f / Polynomial.aeval u g

omit [IsAlgClosed C] in
/-- Helper: if `AlgebraicIndependent C ![u, v]` and `u ≠ 0`, then `t = v / u` is transcendental
over `C`, and `u` is transcendental over `K_t = C(v / u)`. -/
private lemma aeval_u_injective_over_Kt {u v : K} (hu0 : u ≠ 0)
    (hind : AlgebraicIndependent C ![u, v]) :
    let Kt : IntermediateField C K := IntermediateField.adjoin C ({v / u} : Set K)
    Function.Injective (Polynomial.aeval (R := Kt) u) := by
  intro Kt
  -- Step 1: `t = v / u` is transcendental over `C` (`Polynomial.aeval (v / u)` is injective on `C[X]`).
  have ht_inj : Function.Injective (Polynomial.aeval (R := C) (v / u)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp0
    by_contra hp_ne0
    let N := p.natDegree
    let F : MvPolynomial (Fin 2) C :=
      ∑ j ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 (N - j) + Finsupp.single 1 j) (p.coeff j)
    have hF_ev : MvPolynomial.aeval (![u, v] : Fin 2 → K) F = 0 := by
      dsimp only [F]
      rw [map_sum]
      have hmul : u ^ N * Polynomial.aeval (v / u) p = 0 := by rw [hp0, mul_zero]
      rw [← hmul, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      have hjle : j ≤ N := Polynomial.le_natDegree_of_mem_supp j hj
      rw [div_pow, mul_left_comm (u ^ N), ← mul_div_assoc, mul_comm (u ^ N), mul_div_assoc]
      have hpow : u ^ N / u ^ j = u ^ (N - j) := by
        rw [div_eq_mul_inv, ← pow_sub₀ u hu0 hjle]
      rw [hpow]; ring
    have hF0 : F = 0 := (algebraicIndependent_iff.mp hind) F hF_ev
    obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr (mt Polynomial.support_eq_empty.mp hp_ne0)
    have hcoeff := congr_arg (fun G : MvPolynomial (Fin 2) C =>
      G.coeff (Finsupp.single 0 (N - j₀) + Finsupp.single 1 j₀)) hF0
    rw [AddMonoidAlgebra.coeff_zero] at hcoeff
    dsimp only [F] at hcoeff
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j₀
      (fun j _ hne => by
        rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
        intro heq
        have h1 := congr_arg (fun e : Fin 2 →₀ ℕ => e 1) heq
        simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
        norm_num at h1
        exact absurd h1 hne)
      (fun h => absurd hj₀ h), MvPolynomial.coeff_monomial] at hcoeff
    simp only [↓reduceIte, Finsupp.zero_apply] at hcoeff
    exact (Polynomial.mem_support_iff.mp hj₀) hcoeff
  -- Step 2: Every element of `Kt` is a quotient `p(t) / q(t)` with `p, q ∈ C[X]`, `q(t) ≠ 0`.
  have hKt_frac : ∀ c : Kt, ∃ p q : C[X], Polynomial.aeval (v / u) q ≠ 0 ∧
      c.1 = Polynomial.aeval (v / u) p / Polynomial.aeval (v / u) q := by
    let S_frac : IntermediateField C K :=
      { carrier := {x : K | ∃ p q : C[X], Polynomial.aeval (v / u) q ≠ 0 ∧
          x = Polynomial.aeval (v / u) p / Polynomial.aeval (v / u) q}
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := by
          rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
          refine ⟨p1 * q2 + p2 * q1, q1 * q2, ?_, ?_⟩
          · rw [map_mul]; exact mul_ne_zero hq1 hq2
          · rw [map_add, map_mul, map_mul, map_mul]; field_simp [hq1, hq2]
        mul_mem' := by
          rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
          refine ⟨p1 * p2, q1 * q2, ?_, ?_⟩
          · rw [map_mul]; exact mul_ne_zero hq1 hq2
          · rw [map_mul, map_mul]; ring
        inv_mem' := by
          rintro x ⟨p, q, hq, rfl⟩
          by_cases hp : Polynomial.aeval (v / u) p = 0
          · rw [hp, zero_div, inv_zero]; exact ⟨0, 1, by simp, by simp⟩
          · exact ⟨q, p, hp, by rw [inv_div]⟩
        algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, by simp, by simp⟩ }
    have hle : Kt ≤ S_frac := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ rfl; exact ⟨Polynomial.X, 1, by simp, by simp⟩)
    intro c; exact hle c.2
  -- Step 3: Now show `Polynomial.aeval u P = 0 → P = 0` for `P ∈ Polynomial Kt`!
  rw [injective_iff_map_eq_zero]
  intro P hP0
  by_contra hP_ne0
  choose numP denP hden_ne hcoeff_eq using fun i : ℕ => hKt_frac (P.coeff i)
  let D : C[X] := ∏ i ∈ P.support, denP i
  have hD_ne0 : Polynomial.aeval (v / u) D ≠ 0 := by
    dsimp only [D]; rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hden_ne i
  let H : ℕ → C[X] := fun i => numP i * ∏ k ∈ P.support.erase i, denP k
  have hH_ev : ∀ i ∈ P.support,
      Polynomial.aeval (v / u) (H i) = Polynomial.aeval (v / u) D * (P.coeff i).1 := fun i hi => by
    dsimp only [H, D]
    rw [map_mul, map_prod, map_prod, ← Finset.mul_prod_erase P.support (fun k => Polynomial.aeval (v / u) (denP k)) hi,
      hcoeff_eq i]
    field_simp [hden_ne i]
  have hH_ne0 : ∀ i ∈ P.support, H i ≠ 0 := fun i hi h0 => by
    have hev := hH_ev i hi
    rw [h0, map_zero] at hev
    have hc0 : (P.coeff i).1 = 0 := (mul_eq_zero.mp hev.symm).resolve_left hD_ne0
    exact (Polynomial.mem_support_iff.mp hi) (Subtype.ext hc0)
  let N : ℕ := P.support.sup (fun i => (H i).natDegree)
  let F : MvPolynomial (Fin 2) C :=
    ∑ i ∈ P.support, ∑ j ∈ (H i).support,
      MvPolynomial.monomial (Finsupp.single 0 (N - j + i) + Finsupp.single 1 j) ((H i).coeff j)
  have hF_ev : MvPolynomial.aeval (![u, v] : Fin 2 → K) F = 0 := by
    have hmul : (u ^ N * Polynomial.aeval (v / u) D) * Polynomial.aeval u P = 0 := by rw [hP0, mul_zero]
    rw [← hmul]
    rw [Polynomial.aeval_def (x := u), Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    dsimp only [F]; rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_sum]
    have hterm : u ^ N * Polynomial.aeval (v / u) D * (algebraMap Kt K (P.coeff i) * u ^ i) =
        u ^ N * Polynomial.aeval (v / u) (H i) * u ^ i := by
      change u ^ N * Polynomial.aeval (v / u) D * ((P.coeff i).1 * u ^ i) = _
      rw [hH_ev i hi]; ring
    rw [hterm, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
    have hjle : j ≤ N := le_trans (Polynomial.le_natDegree_of_mem_supp j hj)
      (Finset.le_sup (f := fun k => (H k).natDegree) hi)
    rw [pow_add, div_pow]
    have hpow : u ^ N / u ^ j = u ^ (N - j) := by rw [div_eq_mul_inv, ← pow_sub₀ u hu0 hjle]
    calc algebraMap C K ((H i).coeff j) * (u ^ (N - j) * u ^ i * v ^ j)
        = algebraMap C K ((H i).coeff j) * ((u ^ N / u ^ j) * u ^ i * v ^ j) := by rw [hpow]
      _ = u ^ N * (algebraMap C K ((H i).coeff j) * (v ^ j / u ^ j)) * u ^ i := by ring
  have hF0 : F = 0 := (algebraicIndependent_iff.mp hind) F hF_ev
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr (mt Polynomial.support_eq_empty.mp hP_ne0)
  obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr (mt Polynomial.support_eq_empty.mp (hH_ne0 i₀ hi₀))
  let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (N - j₀ + i₀) + Finsupp.single 1 j₀
  have hcoeff := congr_arg (fun G : MvPolynomial (Fin 2) C => G.coeff e₀) hF0
  rw [AddMonoidAlgebra.coeff_zero] at hcoeff
  dsimp only [F] at hcoeff
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i₀
    (fun i hi hne => by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      have h1 : j = j₀ := by
        have := congr_arg (fun e : Fin 2 →₀ ℕ => e 1) heq
        simp only [e₀, Finsupp.add_apply, Finsupp.single_apply] at this
        norm_num at this; exact this
      have h0 : N - j + i = N - j₀ + i₀ := by
        have := congr_arg (fun e : Fin 2 →₀ ℕ => e 0) heq
        simp only [e₀, Finsupp.add_apply, Finsupp.single_apply] at this
        norm_num at this; exact this
      rw [h1] at h0; exact absurd (Nat.add_left_cancel h0) hne)
    (fun h => absurd hi₀ h),
    MvPolynomial.coeff_sum, Finset.sum_eq_single j₀
    (fun j _ hne => by
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro heq
      have h1 : j = j₀ := by
        have := congr_arg (fun e : Fin 2 →₀ ℕ => e 1) heq
        simp only [e₀, Finsupp.add_apply, Finsupp.single_apply] at this
        norm_num at this; exact this
      exact absurd h1 hne)
    (fun h => absurd hj₀ h),
    MvPolynomial.coeff_monomial] at hcoeff
  simp only [e₀, ↓reduceIte, Finsupp.zero_apply] at hcoeff
  exact (Polynomial.mem_support_iff.mp hj₀) hcoeff

/-- Helper: if `ord_E(u) = 1`, `ord_E(v) = 1`, and `res_E(v/u) ∉ C`, then `K_t = C(v/u) ≤ E.1`! -/
private lemma blowupDVR_Kt_le_E (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    {u v : K} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu1 : S.ordVal E u = 1) (hv1 : S.ordVal E v = 1)
    (ht_nc : IsLocalRing.residue E.1 ⟨v / u, (ordVal_nonneg_iff S E (div_ne_zero hv0 hu0)).mp (by
      rw [SurfaceCanonical7000.ordVal_div S E hv0 hu0, hv1, hu1]; omega)⟩ ∉
      Set.range (algebraMap C (IsLocalRing.ResidueField E.1))) :
    (IntermediateField.adjoin C ({v / u} : Set K)).toSubalgebra ≤ E.1 := by
  have ht_mem_E : v / u ∈ E.1 := (ordVal_nonneg_iff S E (div_ne_zero hv0 hu0)).mp (by
    rw [SurfaceCanonical7000.ordVal_div S E hv0 hu0, hv1, hu1]; omega)
  have ht_poly_mem_E : ∀ f : C[X], Polynomial.aeval (v / u) f ∈ E.1 := fun f => by
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact E.1.add_mem ha hb
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact E.1.mul_mem (E.1.algebraMap_mem c) (E.1.pow_mem ht_mem_E n)
  have hres_aeval : ∀ g : C[X], IsLocalRing.residue E.1 ⟨Polynomial.aeval (v / u) g, ht_poly_mem_E g⟩ =
      Polynomial.aeval (IsLocalRing.residue E.1 ⟨v / u, ht_mem_E⟩) g := fun g => by
    induction g using Polynomial.induction_on' with
    | add a b ha hb =>
      have h1 : (⟨Polynomial.aeval (v / u) (a + b), ht_poly_mem_E (a + b)⟩ : E.1) =
          ⟨Polynomial.aeval (v / u) a, ht_poly_mem_E a⟩ + ⟨Polynomial.aeval (v / u) b, ht_poly_mem_E b⟩ :=
        Subtype.ext (map_add _ a b)
      rw [h1, map_add, map_add, ha, hb]
    | monomial n c =>
      have h1 : (⟨Polynomial.aeval (v / u) (Polynomial.monomial n c), ht_poly_mem_E _⟩ : E.1) =
          algebraMap C E.1 c * ⟨v / u, ht_mem_E⟩ ^ n := by
        apply Subtype.ext
        change Polynomial.aeval (v / u) (Polynomial.monomial n c) = algebraMap C K c * (v / u) ^ n
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rw [h1, map_mul, map_pow, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]; rfl
  have ht_poly_unit : ∀ f : C[X], f ≠ 0 → IsUnit (⟨Polynomial.aeval (v / u) f, ht_poly_mem_E f⟩ : E.1) := by
    intro f hf0
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have hres0 : IsLocalRing.residue E.1 ⟨Polynomial.aeval (v / u) f, ht_poly_mem_E f⟩ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hres_aeval f] at hres0
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_isAlgebraic_field ⟨f, hf0, hres0⟩
    exact ht_nc ⟨c, hc⟩
  let S_frac : IntermediateField C K :=
    { carrier := {x : K | ∃ p q : C[X], q ≠ 0 ∧
        x = Polynomial.aeval (v / u) p / Polynomial.aeval (v / u) q}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        have hq1_ev : Polynomial.aeval (v / u) q1 ≠ 0 :=
          Subtype.coe_ne_coe.mpr (ht_poly_unit q1 hq1).ne_zero
        have hq2_ev : Polynomial.aeval (v / u) q2 ≠ 0 :=
          Subtype.coe_ne_coe.mpr (ht_poly_unit q2 hq2).ne_zero
        refine ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul]; field_simp [hq1_ev, hq2_ev]
      mul_mem' := by
        rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
        exact ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, by rw [map_mul, map_mul]; ring⟩
      inv_mem' := by
        rintro x ⟨p, q, hq, rfl⟩
        by_cases hp : p = 0
        · rw [hp, map_zero, zero_div, inv_zero]; exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩ }
  have hle : IntermediateField.adjoin C ({v / u} : Set K) ≤ S_frac := IntermediateField.adjoin_le_iff.mpr (by
    rintro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩)
  intro x hx
  obtain ⟨p, q, hq0, rfl⟩ := hle hx
  obtain ⟨w, hw⟩ := ht_poly_unit q hq0
  have hq_ev : Polynomial.aeval (v / u) q ≠ 0 := Subtype.coe_ne_coe.mpr (ht_poly_unit q hq0).ne_zero
  have hwinv : (w⁻¹ : E.1ˣ).1.1 = (Polynomial.aeval (v / u) q)⁻¹ := by
    have h1 := congr_arg Subtype.val w.mul_inv
    have h2 : w.1.1 = Polynomial.aeval (v / u) q := congr_arg Subtype.val hw
    apply mul_left_cancel₀ hq_ev; rw [mul_inv_cancel₀ hq_ev, ← h2]; exact h1
  rw [div_eq_mul_inv, ← hwinv]
  exact E.1.mul_mem (ht_poly_mem_E p) (w⁻¹ : E.1ˣ).1.2

/-- **Constructive Blowup DVR `V_0 = C(t)[u]_{(u)}` inside `K_0 = C(u, v)` (`t = v / u`)**:
Builds `BlowupDVRData` completely without `sorry`! -/
def mkBlowupDVRData (S : SmoothProjSurface C K) (E : S.toProjModel.PrimeDiv)
    {u v : K} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu1 : S.ordVal E u = 1) (hv1 : S.ordVal E v = 1)
    (ht_nc : IsLocalRing.residue E.1 ⟨v / u, (ordVal_nonneg_iff S E (div_ne_zero hv0 hu0)).mp (by
      rw [SurfaceCanonical7000.ordVal_div S E hv0 hu0, hv1, hu1]; omega)⟩ ∉
      Set.range (algebraMap C (IsLocalRing.ResidueField E.1)))
    (hind : AlgebraicIndependent C ![u, v])
    (hm0 : (Ideal.span ({⟨u, Algebra.subset_adjoin (Set.mem_insert u {v})⟩,
      ⟨v, Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩} :
      Set (Algebra.adjoin C ({u, v} : Set K)))).IsMaximal) :
    letI : (Ideal.span ({⟨u, Algebra.subset_adjoin (Set.mem_insert u {v})⟩,
      ⟨v, Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩} :
      Set (Algebra.adjoin C ({u, v} : Set K)))).IsPrime := hm0.isPrime
    BlowupDVRData S E u v (locSubalgebra (Algebra.adjoin C ({u, v} : Set K))
      (Ideal.span ({⟨u, Algebra.subset_adjoin (Set.mem_insert u {v})⟩,
        ⟨v, Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩} :
        Set (Algebra.adjoin C ({u, v} : Set K))))) := by
  let A0 : Subalgebra C K := Algebra.adjoin C ({u, v} : Set K)
  let uA : A0 := ⟨u, Algebra.subset_adjoin (Set.mem_insert u {v})⟩
  let vA : A0 := ⟨v, Algebra.subset_adjoin (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
  let m0 : Ideal A0 := Ideal.span ({uA, vA} : Set A0)
  have : m0.IsPrime := hm0.isPrime
  let Aloc : Subalgebra C K := locSubalgebra A0 m0
  let K0 : IntermediateField C K := IntermediateField.adjoin C ({u, v} : Set K)
  let Kt : IntermediateField C K := IntermediateField.adjoin C ({v / u} : Set K)
  -- `R_tu = Kt[u]` as a subalgebra of `K`, isomorphic to `Polynomial Kt` via `aeval u`!
  let Rtu_Kt : Subalgebra Kt K := Algebra.adjoin Kt ({u} : Set K)
  let Rtu : Subalgebra C K := Rtu_Kt.restrictScalars C
  have hinj_u : Function.Injective (Polynomial.aeval (R := Kt) u) := aeval_u_injective_over_Kt hu0 hind
  have hrange_u : (Polynomial.aeval (R := Kt) u).range = Rtu_Kt :=
    (Algebra.adjoin_singleton_eq_range_aeval Kt u).symm
  let ePolyU : Polynomial Kt ≃ₐ[Kt] Rtu_Kt :=
    (AlgEquiv.ofInjective (Polynomial.aeval (R := Kt) u) hinj_u).trans (Subalgebra.equivOfEq _ _ hrange_u)
  have hePolyU_X : (ePolyU Polynomial.X).1 = u := by simp [ePolyU]
  have hePolyU_val : ∀ f : Polynomial Kt, (ePolyU f).1 = Polynomial.aeval u f := fun f => rfl
  let eRingU : Polynomial Kt ≃+* Rtu :=
    ePolyU.toRingEquiv.trans
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
  have hu_Rtu : u ∈ Rtu := Algebra.subset_adjoin (R := Kt) (s := ({u} : Set K)) rfl
  let uR : Rtu := ⟨u, hu_Rtu⟩
  have heRingU_X : eRingU Polynomial.X = uR := Subtype.ext hePolyU_X
  let pu : Ideal Rtu := Ideal.span ({uR} : Set Rtu)
  have hpu_map : Ideal.map eRingU.toRingHom (Ideal.span ({Polynomial.X} : Set (Polynomial Kt))) = pu := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {eRingU Polynomial.X} = pu
    rw [heRingU_X]
  have hpX_prime : (Ideal.span ({Polynomial.X} : Set (Polynomial Kt))).IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  have hpu_prime : pu.IsPrime := by
    rw [← hpu_map]
    exact Ideal.map_isPrime_of_equiv eRingU
  have : pu.IsPrime := hpu_prime
  -- Define `V0 = locSubalgebra Rtu pu`:
  let V0 : Subalgebra C K := locSubalgebra Rtu pu
  let : Algebra Rtu V0 := (Subalgebra.inclusion (le_locSubalgebra Rtu pu)).toRingHom.toAlgebra
  have hV0_isLoc : IsLocalization.AtPrime V0 pu := locSubalgebra_isLocalization Rtu pu
  let pX : Ideal (Polynomial Kt) := Ideal.span ({Polynomial.X} : Set (Polynomial Kt))
  have : pX.IsPrime := hpX_prime
  have hDVR_pX : IsDiscreteValuationRing (Localization.AtPrime pX) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial Kt)
      (fun h => Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp h)) (Localization.AtPrime pX)
  have hmap_units : ∀ s : pX.primeCompl, IsUnit ((algebraMap Rtu V0).comp eRingU.toRingHom s.1) := by
    rintro ⟨s, hs⟩
    apply IsLocalization.map_units V0 (⟨eRingU s, ?_⟩ : pu.primeCompl)
    intro hmem
    have hmem' : eRingU s ∈ Ideal.map eRingU.toRingHom pX := hpu_map.symm ▸ hmem
    rw [Ideal.mem_map_iff_of_surjective eRingU.toRingHom eRingU.surjective] at hmem'
    obtain ⟨s', hs', heq⟩ := hmem'
    exact hs ((eRingU.injective heq) ▸ hs')
  let φ_fwd : Localization.AtPrime pX →+* V0 := IsLocalization.lift hmap_units
  have hmap_units_inv : ∀ s : pu.primeCompl,
      IsUnit ((algebraMap (Polynomial Kt) (Localization.AtPrime pX)).comp eRingU.symm.toRingHom s.1) := by
    rintro ⟨s, hs⟩
    apply IsLocalization.map_units (Localization.AtPrime pX) (⟨eRingU.symm s, ?_⟩ : pX.primeCompl)
    intro hmem
    have : s ∈ pu := by
      rw [← hpu_map]; exact (eRingU.apply_symm_apply s) ▸ Ideal.mem_map_of_mem _ hmem
    exact hs this
  let φ_bwd : V0 →+* Localization.AtPrime pX := IsLocalization.lift hmap_units_inv
  have hcomp_left : φ_bwd.comp φ_fwd = RingHom.id (Localization.AtPrime pX) :=
    IsLocalization.ringHom_ext pX.primeCompl (RingHom.ext fun x => by
      simp [φ_fwd, φ_bwd])
  have hcomp_right : φ_fwd.comp φ_bwd = RingHom.id V0 :=
    IsLocalization.ringHom_ext pu.primeCompl (RingHom.ext fun x => by
      simp [φ_fwd, φ_bwd])
  let eLoc : Localization.AtPrime pX ≃+* V0 :=
    { toFun := φ_fwd
      invFun := φ_bwd
      left_inv := fun x => DFunLike.congr_fun hcomp_left x
      right_inv := fun x => DFunLike.congr_fun hcomp_right x
      map_mul' := φ_fwd.map_mul
      map_add' := φ_fwd.map_add }
  have hDVR_V0 : IsDiscreteValuationRing V0 :=
    LocalSurface2D7000.IsSmoothLocal2D.dvr_of_ringEquiv (A := Localization.AtPrime pX) (B := V0) eLoc
  have : IsDiscreteValuationRing V0 := hDVR_V0
  have hKt_le_Rtu : Kt.toSubalgebra ≤ Rtu := fun x hx => Rtu_Kt.algebraMap_mem ⟨x, hx⟩
  have hKt_le_V0 : Kt.toSubalgebra ≤ V0 := fun x hx => le_locSubalgebra Rtu pu (hKt_le_Rtu hx)
  have hA0_le_Rtu : A0 ≤ Rtu := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · rw [hx]; exact hu_Rtu
    · rw [Set.mem_singleton_iff.mp hx]
      have hv_eq : v = (v / u) * u := (div_mul_cancel₀ v hu0).symm
      rw [hv_eq]
      exact Rtu.mul_mem (hKt_le_Rtu (IntermediateField.subset_adjoin C _ rfl)) hu_Rtu
  have hm0_le_pu : ∀ a : A0, a ∈ m0 → (⟨a.1, hA0_le_Rtu a.2⟩ : Rtu) ∈ pu := by
    intro a ha
    have hm0_sub : Ideal.map (Subalgebra.inclusion hA0_le_Rtu).toRingHom m0 ≤ pu := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rcases hx with hx | hx
      · rw [hx]; exact Ideal.subset_span rfl
      · rw [Set.mem_singleton_iff.mp hx]
        have hveq : (⟨v, hA0_le_Rtu vA.2⟩ : Rtu) =
            ⟨v / u, hKt_le_Rtu (IntermediateField.subset_adjoin C _ rfl)⟩ * uR :=
          Subtype.ext (div_mul_cancel₀ v hu0).symm
        change (⟨v, hA0_le_Rtu vA.2⟩ : Rtu) ∈ pu
        rw [hveq]; exact pu.mul_mem_left _ (Ideal.subset_span rfl)
    exact hm0_sub (Ideal.mem_map_of_mem _ ha)
  have hAloc_le_V0 : Aloc ≤ V0 := by
    rintro x ⟨r, s, hs, rfl⟩
    refine ⟨⟨r.1, hA0_le_Rtu r.2⟩, ⟨s.1, hA0_le_Rtu s.2⟩, ?_, rfl⟩
    intro hs_pu
    have hex_c : ∃ c : C, s - algebraMap C A0 c ∈ m0 := by
      have hsub : A0 ≤ {z : K | ∃ (hz : z ∈ A0) (c : C), (⟨z, hz⟩ : A0) - algebraMap C A0 c ∈ m0} := by
        intro z hz
        refine Algebra.adjoin_induction ?_ (fun c => ⟨A0.algebraMap_mem c, c, by simp⟩)
          (fun x y hx hy ⟨_, c1, h1⟩ ⟨_, c2, h2⟩ => ⟨A0.add_mem hx hy, c1 + c2, by
            have heq : (⟨x + y, A0.add_mem hx hy⟩ : A0) - algebraMap C A0 (c1 + c2) =
                (⟨x, hx⟩ - algebraMap C A0 c1) + (⟨y, hy⟩ - algebraMap C A0 c2) := by
              apply Subtype.ext; simp; ring
            rw [heq]; exact m0.add_mem h1 h2⟩)
          (fun x y hx hy ⟨_, c1, h1⟩ ⟨_, c2, h2⟩ => ⟨A0.mul_mem hx hy, c1 * c2, by
            have heq : (⟨x * y, A0.mul_mem hx hy⟩ : A0) - algebraMap C A0 (c1 * c2) =
                (⟨x, hx⟩ - algebraMap C A0 c1) * ⟨y, hy⟩ + algebraMap C A0 c1 * (⟨y, hy⟩ - algebraMap C A0 c2) := by
              apply Subtype.ext; simp; ring
            rw [heq]; exact m0.add_mem (m0.mul_mem_right _ h1) (m0.mul_mem_left _ h2)⟩) hz
        rintro z (hz | hz)
        · rw [hz]; exact ⟨uA.2, 0, by simp [m0, uA]; exact Ideal.subset_span (Set.mem_insert uA {vA})⟩
        · rw [Set.mem_singleton_iff.mp hz]
          exact ⟨vA.2, 0, by simp [m0, vA]; exact Ideal.subset_span (Set.mem_insert_of_mem uA rfl)⟩
      obtain ⟨_, c, hc⟩ := hsub s.2
      exact ⟨c, hc⟩
    obtain ⟨c, hc⟩ := hex_c
    have hc0 : c ≠ 0 := fun h0 => hs (by simpa [h0] using hc)
    have hdiff_pu : (⟨s.1, hA0_le_Rtu s.2⟩ : Rtu) - algebraMap C Rtu c ∈ pu := hm0_le_pu _ hc
    have hc_pu : algebraMap C Rtu c ∈ pu := by
      have heq : algebraMap C Rtu c = ⟨s.1, hA0_le_Rtu s.2⟩ - (⟨s.1, hA0_le_Rtu s.2⟩ - algebraMap C Rtu c) := by ring
      rw [heq]; exact pu.sub_mem hs_pu hdiff_pu
    exact hpu_prime.ne_top (Ideal.eq_top_of_isUnit_mem pu hc_pu ((IsUnit.mk0 c hc0).map (algebraMap C Rtu)))
  have hu_mem_E : u ∈ E.1 := (ordVal_nonneg_iff S E hu0).mp (by omega)
  have hu_mE : (⟨u, hu_mem_E⟩ : E.1) ∈ maximalIdeal E.1 :=
    ((dvrOrd_pos_iff E.1 hu0).mp (show 0 < S.ordVal E u by omega)).2
  have hKt_le_E : Kt.toSubalgebra ≤ E.1 := blowupDVR_Kt_le_E S E hu0 hv0 hu1 hv1 ht_nc
  have hRtu_le_E : Rtu ≤ E.1 := by
    intro x hx
    change x ∈ Algebra.adjoin Kt ({u} : Set K) at hx
    refine Algebra.adjoin_induction ?_ (fun c => hKt_le_E c.2)
      (fun _ _ _ _ h1 h2 => E.1.add_mem h1 h2) (fun _ _ _ _ h1 h2 => E.1.mul_mem h1 h2) hx
    rintro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hu_mem_E
  have hV0_le_E : V0 ≤ E.1 := by
    rintro x ⟨r, s, hs, rfl⟩
    let q : Polynomial Kt := eRingU.symm s
    have hsq : s = eRingU q := (eRingU.apply_symm_apply s).symm
    have hq0 : q.coeff 0 ≠ 0 := fun h0 => hs (by
      rw [hsq, ← hpu_map]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0)))
    have hdivX : q - Polynomial.C (q.coeff 0) ∈ pX :=
      Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr (by simp))
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hdivX
    have hs_eq : s.1 = (q.coeff 0).1 + u * (eRingU g).1 := by
      have h1 : q = Polynomial.C (q.coeff 0) + Polynomial.X * g := by linear_combination hg
      have h2 := congr_arg (fun f => (eRingU f).1) h1
      rw [← hsq, map_add, map_mul, Subalgebra.coe_add, Subalgebra.coe_mul, heRingU_X] at h2
      simpa [eRingU, ePolyU] using h2
    have hq0_unit : IsUnit (⟨(q.coeff 0).1, hKt_le_E (q.coeff 0).2⟩ : E.1) :=
      isUnit_iff_exists_inv.mpr ⟨⟨((q.coeff 0)⁻¹).1, hKt_le_E ((q.coeff 0)⁻¹).2⟩,
        Subtype.ext (mul_inv_cancel₀ (Subtype.coe_ne_coe.mpr hq0))⟩
    have hs_unit : IsUnit (⟨s.1, hRtu_le_E s.2⟩ : E.1) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hs_mE
      have hu_term : (⟨u * (eRingU g).1, E.1.mul_mem hu_mem_E (hRtu_le_E (eRingU g).2)⟩ : E.1) ∈ maximalIdeal E.1 :=
        (maximalIdeal E.1).mul_mem_right ⟨(eRingU g).1, hRtu_le_E (eRingU g).2⟩ hu_mE
      have hc_mE : (⟨(q.coeff 0).1, hKt_le_E (q.coeff 0).2⟩ : E.1) ∈ maximalIdeal E.1 := by
        have heq : (⟨(q.coeff 0).1, hKt_le_E (q.coeff 0).2⟩ : E.1) =
            ⟨s.1, hRtu_le_E s.2⟩ - ⟨u * (eRingU g).1, E.1.mul_mem hu_mem_E (hRtu_le_E (eRingU g).2)⟩ := by
          apply Subtype.ext
          change (q.coeff 0).1 = s.1 - u * (eRingU g).1
          linear_combination -hs_eq
        rw [heq]; exact (maximalIdeal E.1).sub_mem hs_mE hu_term
      exact (IsLocalRing.notMem_maximalIdeal.mpr hq0_unit) hc_mE
    have hs0 : s.1 ≠ 0 := Subtype.coe_ne_coe.mpr hs_unit.ne_zero
    obtain ⟨w, hw⟩ := hs_unit
    have hwinv : (w⁻¹ : E.1ˣ).1.1 = s.1⁻¹ := by
      have h1 := congr_arg Subtype.val w.mul_inv
      have h2 : w.1.1 = s.1 := congr_arg Subtype.val hw
      apply mul_left_cancel₀ hs0; rw [mul_inv_cancel₀ hs0, ← h2]; exact h1
    rw [div_eq_mul_inv, ← hwinv]
    exact E.1.mul_mem (hRtu_le_E r.2) (w⁻¹ : E.1ˣ).1.2
  have hKt_le_K0 : Kt ≤ K0 := IntermediateField.adjoin_le_iff.mpr (by
    rintro z hz; rw [Set.mem_singleton_iff.mp hz]
    exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem u rfl))
      (IntermediateField.subset_adjoin C _ (Set.mem_insert u {v})))
  have hRtu_le_K0 : Rtu.toSubring ≤ K0.toSubring := by
    intro x hx
    change x ∈ Algebra.adjoin Kt ({u} : Set K) at hx
    refine Algebra.adjoin_induction ?_ (fun c => hKt_le_K0 c.2)
      (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun _ _ _ _ h1 h2 => mul_mem h1 h2) hx
    rintro z hz; rw [Set.mem_singleton_iff.mp hz]
    exact IntermediateField.subset_adjoin C _ (Set.mem_insert u {v})
  have hV0_le_K0 : V0.toSubring ≤ K0.toSubring := by
    rintro x ⟨r, s, _, rfl⟩; exact IntermediateField.div_mem _ (hRtu_le_K0 r.2) (hRtu_le_K0 s.2)
  have hfrac : ∀ x : K0, ∃ (a b : V0), b ≠ 0 ∧ x.1 = a.1 / b.1 := by
    let F_frac : IntermediateField C K :=
      { carrier := {x : K | ∃ a b : V0, b ≠ 0 ∧ x = a.1 / b.1}
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a1, b1, hb1, rfl⟩ ⟨a2, b2, hb2, rfl⟩
          have hb10 : b1.1 ≠ 0 := Subtype.coe_ne_coe.mpr hb1
          have hb20 : b2.1 ≠ 0 := Subtype.coe_ne_coe.mpr hb2
          refine ⟨a1 * b2 + a2 * b1, b1 * b2, mul_ne_zero hb1 hb2, ?_⟩
          simp only [Subalgebra.coe_add, Subalgebra.coe_mul]; field_simp [hb10, hb20]
        mul_mem' := by
          rintro _ _ ⟨a1, b1, hb1, rfl⟩ ⟨a2, b2, hb2, rfl⟩
          exact ⟨a1 * a2, b1 * b2, mul_ne_zero hb1 hb2, by simp only [Subalgebra.coe_mul]; ring⟩
        inv_mem' := by
          rintro _ ⟨a, b, hb, rfl⟩
          by_cases ha : a = 0
          · rw [ha]; exact ⟨0, 1, one_ne_zero, by simp⟩
          · exact ⟨b, a, ha, by rw [inv_div]⟩
        algebraMap_mem' := fun c => ⟨algebraMap C V0 c, 1, one_ne_zero, by simp⟩ }
    have hK0_le : K0 ≤ F_frac := IntermediateField.adjoin_le_iff.mpr (by
      rintro z (hz | hz)
      · rw [hz]; exact ⟨⟨u, le_locSubalgebra Rtu pu hu_Rtu⟩, 1, one_ne_zero, by simp⟩
      · rw [Set.mem_singleton_iff.mp hz]
        exact ⟨⟨v, le_locSubalgebra Rtu pu (hA0_le_Rtu vA.2)⟩, 1, one_ne_zero, by simp⟩)
    intro x; exact hK0_le x.2
  have hu_V0 : u ∈ V0 := le_locSubalgebra Rtu pu hu_Rtu
  have hmax_V0 : maximalIdeal V0 = Ideal.span ({⟨u, hu_V0⟩} : Set V0) := by
    have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := V0) pu
    rw [← hmap, Ideal.map_span, Set.image_singleton]; rfl
  have hres_Kt : ∀ z : V0, ∃ c : Kt, z - ⟨c.1, hKt_le_V0 c.2⟩ ∈ Ideal.span ({⟨u, hu_V0⟩} : Set V0) := by
    intro z
    obtain ⟨r, s, hs, hz⟩ := z.2
    let fr := eRingU.symm r
    let fs := eRingU.symm s
    have hfr : r = eRingU fr := (eRingU.apply_symm_apply r).symm
    have hfs : s = eRingU fs := (eRingU.apply_symm_apply s).symm
    have hfs0 : fs.coeff 0 ≠ 0 := fun h0 => hs (by
      rw [hfs, ← hpu_map]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0)))
    let c : Kt := fr.coeff 0 / fs.coeff 0
    refine ⟨c, ?_⟩
    have hsub_pX : fr - Polynomial.C c * fs ∈ pX := by
      rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
      simp [c, div_mul_cancel₀ _ hfs0]
    have hsub_pu : r - ⟨c.1, hKt_le_Rtu c.2⟩ * s ∈ pu := by
      rw [← hpu_map]
      have h1 : eRingU (fr - Polynomial.C c * fs) = r - ⟨c.1, hKt_le_Rtu c.2⟩ * s := by
        rw [map_sub, map_mul, ← hfr, ← hfs]
        congr 1; apply Subtype.ext; simp [eRingU, ePolyU]
      rw [← h1]
      exact Ideal.mem_map_of_mem _ hsub_pX
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hsub_pu
    have hz_sub : z - ⟨c.1, hKt_le_V0 c.2⟩ =
        ⟨u, hu_V0⟩ * ⟨a.1 / s.1, ⟨a, s, hs, rfl⟩⟩ := by
      apply Subtype.ext
      change z.1 - c.1 = u * (a.1 / s.1)
      have haval : r.1 - c.1 * s.1 = u * a.1 := congr_arg Subtype.val ha
      have hs0 : s.1 ≠ 0 := fun h0 => hs (by rw [show s = 0 from Subtype.ext h0]; exact pu.zero_mem)
      rw [hz]; field_simp [hs0]; linear_combination haval
    rw [hz_sub]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hdenom_Kt : ∀ z : V0, ∃ (f g : Polynomial Kt),
      g.coeff 0 ≠ 0 ∧ z.1 = Polynomial.aeval u f / Polynomial.aeval u g := by
    intro z
    obtain ⟨r, s, hs, hz⟩ := z.2
    refine ⟨eRingU.symm r, eRingU.symm s, ?_, ?_⟩
    · intro h0
      exact hs (by
        rw [← eRingU.apply_symm_apply s, ← hpu_map]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0)))
    · rw [hz, ← hePolyU_val, ← hePolyU_val]
      have hr : (ePolyU (eRingU.symm r)).1 = r.1 := congr_arg Subtype.val (eRingU.apply_symm_apply r)
      have hs' : (ePolyU (eRingU.symm s)).1 = s.1 := congr_arg Subtype.val (eRingU.apply_symm_apply s)
      rw [hr, hs']
  exact
    { K0 := K0
      Kt := Kt
      hK0 := rfl
      hKt := rfl
      V0 := V0
      hDVR := hDVR_V0
      hAloc_le := hAloc_le_V0
      hV0_le_E := hV0_le_E
      hKt_le_V0 := hKt_le_V0
      hV0_le_K0 := hV0_le_K0
      hu_mem := hu_V0
      hfrac := hfrac
      hmax_eq := hmax_V0
      hres_Kt := hres_Kt
      hdenom_Kt := hdenom_Kt }

end BlowupDVRAndNakayama

end

end CastelnuovoLocal7000
