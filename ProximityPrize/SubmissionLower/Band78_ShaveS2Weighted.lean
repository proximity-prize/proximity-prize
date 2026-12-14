import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Band78_ShaveS2Core
import ProximityPrize.SubmissionLower.Fast074
import ProximityPrize.SubmissionLower.HighCore82258PrefixProcess
import ProximityPrize.SubmissionLower.R6960HelperPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Weighted Vertical-Slice Bidegree Bezout & `paired_stage_axis` for Centered Fixed-Square (`![U / 2, U / 2]`)

Extends `Band78_ShaveS2Core` with:
1. Elementary closure lemmas for `(axisRowMap ax P).degreeOf 0` under divisibility, powers,
   addition, `FX`-scalar multiplication, and `KoalaRect.rectEvaluated ... (squareBox U)`.
2. `axis_colength_bound_weighted`: weighted local-colength bound
   `d * ∑ I ∈ S, axisLength ax I ≤ u1 * J2 + u2 * J1` via `K1_14_3_4_4.weighted_lengths`
   and flatness of `axisPlaneMap ax`.
3. `axis_high_graph_mass`: high-multiplicity ordinary-factor bound
   `r * ∑ I ∈ S, axisLength ax I ≤ KoalaRect.axisDegree H ax`.
4. `paired_stage_axis`: exact 1/2-factor stage bound
   `2 * ∑ I ∈ S, axisLength ax I ≤ P1_7_4.pairedCap s t reserve true 1`
   whenever `P` and `Q` have axis degrees bounded by `s.U / 2` and `t.U / 2`.
5. `projected_product_axisDegree_union`: splits `KoalaRect.axisDegree f ax` over `A ∪ B`
   into `(∑ J ∈ J_main, axisLength ax J) + mass J_piece 1`, leaving `NormalPiece` unchanged.
6. `rect_nonzero_of_even_simplex`: derives a nonzero row in
   `KoalaRect.rectEvaluated Crt word s W (squareBox s.U)` directly from an even-`U`
   simplex surplus inequality via `KoalaRect.rectRankFloor`.
-/

namespace Koala6978.ShaveS2Weighted
noncomputable section

open Finset Polynomial
open Koala6978.ShaveS2Core
open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet Shape)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient toJet SeedField FibreRing)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2_2_4 (Plane PlaneProper ColengthAtMost)
open K1_14_2_2_4 (HighOn pairCap residualShape highCap highScale cancel_fixed)
open K1_14_3 (Surface Parent ProjectedProduct NoMovingCommon)
open P1_7_4 (pairedCap sharedBound cornerBound pairMinSeed pairMinOrdinate)
open scoped Classical BigOperators

/-! ## Section 1: Elementary Closure Lemmas for `(axisRowMap ax P).degreeOf 0` -/

theorem axisRowMap_ne_zero {ax : Fin 2} {P : Jet} (hP : P ≠ 0) : axisRowMap ax P ≠ 0 :=
  fun hz => hP (axisRowMap_injective ax (hz.trans (map_zero _).symm))

theorem axisRowMap_deg0_of_rect {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {s : Shape} {W U : ℕ} {P : Jet}
    (hP : P ∈ KoalaRect.rectEvaluated Crt word s W (squareBox U)) (ax : Fin 2) :
    (axisRowMap ax P).degreeOf 0 ≤ U / 2 :=
  (axisRowMap_caps ax P (u := U / 2) (J := P.natDegree)
    (fun j i => rectEvaluated_square_axis Crt word hP j i ax) le_rfl).1

theorem axisRowMap_deg0_le_seedDegree (ax : Fin 2) (P : Jet) {u : ℕ}
    (hP : ∀ j i, ((P.coeff j).coeff i).totalDegree ≤ u) :
    (axisRowMap ax P).degreeOf 0 ≤ u :=
  (axisRowMap_caps ax P (u := u) (J := P.natDegree)
    (fun j i => (MvPolynomial.degreeOf_le_totalDegree _ ax).trans (hP j i)) le_rfl).1

theorem axisRowMap_deg0_of_rowCaps (ax : Fin 2) {P : Jet} {s : Shape} (hP : RowCaps P s) :
    (axisRowMap ax P).degreeOf 0 ≤ s.U := by
  refine axisRowMap_deg0_le_seedDegree ax P fun j i => ?_
  by_cases hz : (P.coeff j).coeff i = 0
  · simp [hz]
  · exact (hP j i hz).2.2

theorem axisRowMap_deg1_of_rowCaps (ax : Fin 2) {P : Jet} {s : Shape} (hP : RowCaps P s) :
    (axisRowMap ax P).degreeOf 1 ≤ s.J := by
  have hJ : P.natDegree ≤ s.J := by
    by_cases h0 : P = 0
    · simp [h0]
    · have hne : (P.coeff P.natDegree).coeff P.leadingCoeff.natDegree ≠ 0 := by
        rw [Polynomial.coeff_natDegree, Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr h0)
      exact (hP _ _ hne).2.1
  exact (axisRowMap_caps ax P (u := s.U) (J := s.J) (fun j i => by
    by_cases hz : (P.coeff j).coeff i = 0
    · simp [hz]
    · exact (MvPolynomial.degreeOf_le_totalDegree _ ax).trans (hP j i hz).2.2) hJ).2

theorem axisRowMap_deg0_dvd {ax : Fin 2} {A B : Jet} {u : ℕ}
    (hdvd : A ∣ B) (hB : B ≠ 0) (hu : (axisRowMap ax B).degreeOf 0 ≤ u) :
    (axisRowMap ax A).degreeOf 0 ≤ u := by
  rcases hdvd with ⟨C, rfl⟩
  have hA := left_ne_zero_of_mul hB
  have hC := right_ne_zero_of_mul hB
  rw [map_mul, MvPolynomial.degreeOf_mul_eq (axisRowMap_ne_zero hA) (axisRowMap_ne_zero hC)] at hu
  omega

theorem axisRowMap_deg0_mul_le {ax : Fin 2} {A B : Jet} {uA uB : ℕ}
    (hA : (axisRowMap ax A).degreeOf 0 ≤ uA) (hB : (axisRowMap ax B).degreeOf 0 ≤ uB) :
    (axisRowMap ax (A * B)).degreeOf 0 ≤ uA + uB := by
  rw [map_mul]
  exact (MvPolynomial.degreeOf_mul_le 0 _ _).trans (Nat.add_le_add hA hB)

theorem axisRowMap_deg0_pow {ax : Fin 2} {H : Jet} {u : ℕ}
    (hH : (axisRowMap ax H).degreeOf 0 ≤ u) (c : ℕ) :
    (axisRowMap ax (H ^ c)).degreeOf 0 ≤ c * u := by
  rw [map_pow]
  exact (MvPolynomial.degreeOf_pow_le 0 _ _).trans (Nat.mul_le_mul_left c hH)

theorem axisRowMap_deg0_pow_half {ax : Fin 2} {H : Jet} {U : ℕ}
    (hH : (axisRowMap ax H).degreeOf 0 ≤ U / 2) (c : ℕ) :
    (axisRowMap ax (H ^ c)).degreeOf 0 ≤ (c * U) / 2 := by
  refine (axisRowMap_deg0_pow hH c).trans ?_
  have h1 : 2 * (U / 2) ≤ U := Nat.mul_div_le U 2
  have h2 : 2 * (c * (U / 2)) ≤ c * U := by
    calc
      2 * (c * (U / 2)) = c * (2 * (U / 2)) := by ring
      _ ≤ c * U := Nat.mul_le_mul_left c h1
  omega

theorem axisRowMap_deg0_add {ax : Fin 2} {P Q : Jet} {uP uQ : ℕ}
    (hP : (axisRowMap ax P).degreeOf 0 ≤ uP) (hQ : (axisRowMap ax Q).degreeOf 0 ≤ uQ) :
    (axisRowMap ax (P + Q)).degreeOf 0 ≤ max uP uQ := by
  rw [map_add]
  exact (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le_max hP hQ)

theorem axisRowMap_deg0_smul {ax : Fin 2} (f : FX) {Q : Jet} {uQ : ℕ}
    (hQ : (axisRowMap ax Q).degreeOf 0 ≤ uQ) :
    (axisRowMap ax (f • Q)).degreeOf 0 ≤ uQ := by
  have hsmul : f • Q = Polynomial.C (Polynomial.C (MvPolynomial.C f)) * Q := by
    rw [Algebra.smul_def]
    rfl
  rw [hsmul, map_mul]
  refine (MvPolynomial.degreeOf_mul_le 0 _ _).trans ?_
  have hC : (axisRowMap ax (Polynomial.C (Polynomial.C (MvPolynomial.C f)))).degreeOf 0 = 0 := by
    have := axisRowMap_caps ax (Polynomial.C (Polynomial.C (MvPolynomial.C f))) (u := 0) (J := 0)
      (fun j i => by
        cases j with
        | zero =>
          rw [Polynomial.coeff_C_zero]
          cases i with
          | zero => simp [MvPolynomial.degreeOf_C]
          | succ i => simp
        | succ j => simp) (by simp)
    omega
  omega

/-! ## Section 2: Weighted Axis-Slice Colength Bound (`axis_colength_bound_weighted`) -/

theorem properPair_of_relPrime {P Q : Jet} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hrel : IsRelPrime (toJet P) (toJet Q)) : K1_14_3_2.ProperPair P Q := by
  refine ⟨hP, hQ, fun G hG hGP hGQ => ?_⟩
  exact hG.not_isUnit ((toJet_isUnit_iff G).mp (hrel (map_dvd toJet hGP) (map_dvd toJet hGQ)))

theorem axis_rowMap_proper_of_relPrime (ax : Fin 2) {P Q : Jet} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hrel : IsRelPrime (toJet P) (toJet Q)) :
    PlaneProper (axisRowMap ax P) (axisRowMap ax Q) :=
  axis_rowMap_proper ax P Q (properPair_of_relPrime hP hQ hrel)

theorem axis_finite_of_mem_pair (ax : Fin 2) {P Q : Jet}
    (hp : PlaneProper (axisRowMap ax P) (axisRowMap ax Q))
    {I : Ideal Ambient} (hP : toJet P ∈ I) (hQ : toJet Q ∈ I) :
    Module.Finite SeedField (AxisQuotient ax I) := by
  have hB : ColengthAtMost (axisRowMap ax P) (axisRowMap ax Q)
      ((axisRowMap ax P).degreeOf 0 * (axisRowMap ax Q).degreeOf 1 +
       (axisRowMap ax Q).degreeOf 0 * (axisRowMap ax P).degreeOf 1) :=
    K1_14_2_2_2_4_3.proof SeedField (axisRowMap ax P) (axisRowMap ax Q)
      _ _ _ _ hp le_rfl le_rfl le_rfl le_rfl
  let L := Ideal.span ({axisRowMap ax P, axisRowMap ax Q} : Set (Plane SeedField))
  let : Module.Finite SeedField (Plane SeedField ⧸ L) := hB.1
  have hcont : L ≤ I.map (axisPlaneMap ax) := by
    change Ideal.span ({axisRowMap ax P, axisRowMap ax Q} : Set (Plane SeedField)) ≤ I.map (axisPlaneMap ax)
    rw [Ideal.span_insert, sup_le_iff]
    exact ⟨(Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hP),
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hQ)⟩
  exact Module.Finite.of_surjective
    (Ideal.Quotient.factorₐ SeedField hcont).toLinearMap
    (Ideal.Quotient.factor_surjective hcont)

private theorem minimal_of_axis_gen {F : Type} [Field F] (φ : Ambient →+* Plane F)
    (hprime : ∀ I : Ideal Ambient, I.IsPrime → I.map φ ≠ ⊤ →
      (I.map φ).IsPrime ∧ (I.map φ).comap φ = I)
    {J I : Ideal Ambient} [Module.Finite F (Plane F ⧸ J.map φ)]
    (hI : I.IsPrime) (hIJ : J ≤ I) (hsurv : I.map φ ≠ ⊤) :
    I ∈ J.minimalPrimes := by
  refine ⟨⟨hI, hIJ⟩, ?_⟩
  intro H hH hHI
  have hmap : H.map φ ≤ I.map φ := Ideal.map_mono hHI
  have hHsurv : H.map φ ≠ ⊤ := ne_top_of_le_ne_top hsurv hmap
  obtain ⟨hHprime, hHcomap⟩ := hprime H hH.1 hHsurv
  have hIcomap := (hprime I hI hsurv).2
  have hle : J.map φ ≤ H.map φ := Ideal.map_mono hH.2
  let : Module.Finite F (Plane F ⧸ H.map φ) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ F hle).toLinearMap
      (Ideal.Quotient.factor_surjective hle)
  let : (H.map φ).IsPrime := hHprime
  let : IsArtinianRing (Plane F ⧸ H.map φ) := IsArtinianRing.of_finite F _
  have hmax : (H.map φ).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain _)
  have heq : H.map φ = I.map φ := hmax.eq_of_le hsurv hmap
  exact ((hIcomap.symm.trans (congrArg (Ideal.comap φ) heq.symm)).trans hHcomap).le

private theorem weighted_plane_bound {F : Type} [Field F] (φ : Ambient →+* Plane F)
    (hflat : @Module.Flat Ambient (Plane F) _ _ (@Algebra.toModule _ _ _ _ φ.toAlgebra))
    (hprime : ∀ I : Ideal Ambient, I.IsPrime → I.map φ ≠ ⊤ →
      (I.map φ).IsPrime ∧ (I.map φ).comap φ = I)
    (P Q : Jet) (S : Finset (Ideal Ambient)) (d : ℕ)
    (hfinJ : Module.Finite F (Plane F ⧸ (K1_14_2_2_4_5.RowIdeal P Q).map φ))
    (hd : 0 < d)
    (hlocal : ∀ I ∈ S, ∃ hA : Active I,
      Module.finrank F (Plane F ⧸ I.map φ) ≠ 0 →
        (d : ℕ∞) ≤ K1_14_2_2_4.localLength P Q I hA.prime) :
    d * (∑ I ∈ S, Module.finrank F (Plane F ⧸ I.map φ)) ≤
      Module.finrank F (Plane F ⧸ (K1_14_2_2_4_5.RowIdeal P Q).map φ) := by
  classical
  let : Algebra Ambient (Plane F) := φ.toAlgebra
  let : Module.Flat Ambient (Plane F) := hflat
  let J : Ideal Ambient := K1_14_2_2_4_5.RowIdeal P Q
  let : Module.Finite F (Plane F ⧸ J.map φ) := hfinJ
  let T := S.filter fun I => Module.finrank F (Plane F ⧸ I.map φ) ≠ 0
  have active (I : T) : Active (I : Ideal Ambient) :=
    (hlocal I (Finset.mem_filter.mp I.property).1).choose
  let point : T ↪ PrimeSpectrum Ambient :=
    ⟨fun I => ⟨I, (active I).prime⟩, fun _ _ h => Subtype.ext (congrArg PrimeSpectrum.asIdeal h)⟩
  have length_ge (I : T) : (d : ℕ∞) ≤ K1_14_3_4_4.localColength (point I) J :=
    (hlocal I (Finset.mem_filter.mp I.property).1).choose_spec
      (Finset.mem_filter.mp I.property).2
  have survives (I : T) : (I : Ideal Ambient).map φ ≠ ⊤ := by
    intro htop
    let : Subsingleton (Plane F ⧸ (I : Ideal Ambient).map φ) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact (Finset.mem_filter.mp I.property).2 (Module.finrank_eq_zero_of_subsingleton F _)
  have hle_J (I : T) : J ≤ (point I).asIdeal := by
    by_contra hn
    have h := length_ge I
    rw [K1_14_3_4_4.localColength_eq_zero_of_not_le hn] at h
    exact hd.not_ge (ENat.natCast_le_natCast.mp (show (d : ℕ∞) ≤ (0 : ℕ) from h))
  have minimal (I : T) : (point I).asIdeal ∈ J.minimalPrimes :=
    minimal_of_axis_gen φ hprime (active I).prime (hle_J I) (survives I)
  let qs := T.attach.map point
  have hmin (q : PrimeSpectrum Ambient) (hq : q ∈ qs) : q.asIdeal ∈ J.minimalPrimes := by
    obtain ⟨I, _, rfl⟩ := Finset.mem_map.mp hq
    exact minimal I
  have hweighted := K1_14_3_4_4.weighted_lengths
    (S := Plane F) (k := F) J qs hmin J le_rfl
  change (∑ q ∈ qs, K1_14_3_4_4.localColength q J *
    Module.length F (Plane F ⧸ q.asIdeal.map φ)) ≤
      Module.length F (Plane F ⧸ J.map φ) at hweighted
  rw [Module.length_eq_finrank F (Plane F ⧸ J.map φ),
    show qs = T.attach.map point from rfl, Finset.sum_map] at hweighted
  have hsum : (∑ I ∈ T.attach, (d : ℕ∞) * (Module.finrank F (Plane F ⧸ (I : Ideal Ambient).map φ) : ℕ∞)) ≤
      (Module.finrank F (Plane F ⧸ J.map φ) : ℕ∞) := by
    refine (Finset.sum_le_sum fun I _ => ?_).trans hweighted
    change _ ≤ K1_14_3_4_4.localColength (point I) J * Module.length F (Plane F ⧸ (I : Ideal Ambient).map φ)
    let : Module.Finite F (Plane F ⧸ (I : Ideal Ambient).map φ) :=
      Module.Finite.of_surjective
        (Ideal.Quotient.factorₐ F (Ideal.map_mono (hle_J I))).toLinearMap
        (Ideal.Quotient.factor_surjective (Ideal.map_mono (hle_J I)))
    rw [Module.length_eq_finrank]
    exact mul_le_mul_left (length_ge I) _
  rw [Finset.sum_attach T (fun I => (d : ℕ∞) * (Module.finrank F (Plane F ⧸ I.map φ) : ℕ∞)),
    ← Finset.mul_sum] at hsum
  have hmass : (∑ I ∈ T, Module.finrank F (Plane F ⧸ I.map φ)) =
      ∑ I ∈ S, Module.finrank F (Plane F ⧸ I.map φ) :=
    Finset.sum_filter_ne_zero _
  rw [← Nat.cast_sum, hmass, ← Nat.cast_mul] at hsum
  exact ENat.natCast_le_natCast.mp hsum

/-- Weighted vertical-slice bidegree colength bound on `ax : Fin 2` (mirror of `K1_14_2_2_4_5_1.proof`). -/
theorem axis_colength_bound_weighted (ax : Fin 2) (P Q : Jet)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hrel : IsRelPrime (toJet P) (toJet Q))
    {u1 J1 u2 J2 : ℕ}
    (hPu : (axisRowMap ax P).degreeOf 0 ≤ u1) (hPJ : (axisRowMap ax P).degreeOf 1 ≤ J1)
    (hQu : (axisRowMap ax Q).degreeOf 0 ≤ u2) (hQJ : (axisRowMap ax Q).degreeOf 1 ≤ J2)
    (S : Finset (Ideal Ambient)) (d : ℕ) (hd : 0 < d)
    (hlocal : ∀ I ∈ S, ∃ hA : Active I,
      axisLength ax I ≠ 0 →
        (d : ℕ∞) ≤ K1_14_2_2_4.localLength P Q I hA.prime) :
    d * (∑ I ∈ S, axisLength ax I) ≤ u1 * J2 + u2 * J1 := by
  have hmapJ : (K1_14_2_2_4_5.RowIdeal P Q).map (axisPlaneMap ax) =
      Ideal.span ({axisRowMap ax P, axisRowMap ax Q} : Set (Plane SeedField)) := by
    simp [K1_14_2_2_4_5.RowIdeal, Ideal.map_span, axisRowMap]
  have hB : ColengthAtMost (axisRowMap ax P) (axisRowMap ax Q) (u1 * J2 + u2 * J1) :=
    K1_14_2_2_2_4_3.proof SeedField (axisRowMap ax P) (axisRowMap ax Q) u1 J1 u2 J2
      (axis_rowMap_proper_of_relPrime ax hP hQ hrel) hPu hPJ hQu hQJ
  have hfinJ : Module.Finite SeedField (Plane SeedField ⧸ (K1_14_2_2_4_5.RowIdeal P Q).map (axisPlaneMap ax)) := by
    rw [hmapJ]; exact hB.1
  have hbd := weighted_plane_bound (axisPlaneMap ax) (axis_flat ax)
    (fun I hI hne => (axis_prime_transport ax I hI).resolve_left hne)
    P Q S d hfinJ hd hlocal
  have hfin_le : Module.finrank SeedField (Plane SeedField ⧸ (K1_14_2_2_4_5.RowIdeal P Q).map (axisPlaneMap ax)) ≤
      u1 * J2 + u2 * J1 := by
    rw [hmapJ]; exact hB.2
  exact hbd.trans hfin_le

/-! ## Section 3: High-Multiplicity Ordinary-Factor Axis Bound (`axis_high_graph_mass`) -/

private theorem order_one_aux {I : Ideal Ambient} {P : Jet} (hi : I.IsPrime) (h : toJet P ∈ I) :
    orderOn I P 1 := by
  refine ⟨1, hi.one_notMem, ?_⟩
  rw [one_mul, pow_one]
  exact Ideal.mem_sup_left h

private theorem axis_graph_mass (ax : Fin 2)
    {P Q : Jet} {f : Equation} (hf : Irreducible f) (hpos : 0 < f.natDegree)
    (hsmall : f.natDegree < p) (hP : Polynomial.C f ∣ P) (hQ : Polynomial.C f ∣ Q)
    (S : Finset (Ideal Ambient))
    (hS : ∀ I ∈ S, Active I ∧ K1_14_2_2R.chainCompatible P Q I ∧ toJet (Polynomial.C f) ∈ I) :
    (∀ I ∈ S, Module.Finite SeedField (AxisQuotient ax I)) ∧
    (∑ I ∈ S, axisLength ax I) ≤ KoalaRect.axisDegree f ax := by
  obtain ⟨g, a, ha, hp, _⟩ := K1_14_3R.ordinary_graph f hf hpos hsmall
  have hrel : IsRelPrime (toJet (Polynomial.C f)) (toJet (K1_14_3R.chainCutter g)) :=
    K1_14_2_2R.toJet_relPrime_of_properPair hp
  have hdeg0 : (axisRowMap ax (Polynomial.C f)).degreeOf 0 ≤ KoalaRect.axisDegree f ax :=
    (axisRowMap_C_deg0_eq ax f).le
  have hdeg1 : (axisRowMap ax (Polynomial.C f)).degreeOf 1 ≤ 0 :=
    (axisRowMap_C_deg1 ax f).le
  have hq_caps : RowCaps (K1_14_3R.chainCutter g) ⟨1, f.natDegree, 1, K1_14_2_2_2_1.seedDegree (Polynomial.C f)⟩ := by
    have hf_caps : RowCaps (Polynomial.C f) ⟨1, f.natDegree, 1, K1_14_2_2_2_1.seedDegree (Polynomial.C f)⟩ := by
      intro j i hne
      cases j with
      | zero =>
        rw [Polynomial.coeff_C_zero] at hne
        exact ⟨by simpa using Polynomial.le_natDegree_of_ne_zero hne,
          Nat.zero_le _,
          (K1_14_2_2_2_1.seedDegree_le (Polynomial.C f) _).mp le_rfl 0 i⟩
      | succ j => simp [Polynomial.coeff_C_succ] at hne
    exact K1_14_3R.chainCutter_caps_of_dvd hp.left_ne hf_caps le_rfl (dvd_refl _) ha
  have hqJ : (axisRowMap ax (K1_14_3R.chainCutter g)).degreeOf 1 ≤ 1 :=
    axisRowMap_deg1_of_rowCaps ax hq_caps
  have hfin : ∀ I ∈ S, Module.Finite SeedField (AxisQuotient ax I) := fun I hI => by
    obtain ⟨_, comp, hon⟩ := hS I hI
    have hc' := comp f hf hpos hP hQ hon g a ha
    exact axis_finite_of_mem_pair ax (axis_rowMap_proper ax _ _ hp) hon hc'
  refine ⟨hfin, ?_⟩
  have hbd := axis_colength_bound_weighted ax (Polynomial.C f) (K1_14_3R.chainCutter g)
    hp.left_ne hp.right_ne hrel hdeg0 hdeg1 le_rfl hqJ S 1 (by decide) (by
      intro I hI
      obtain ⟨active, comp, hon⟩ := hS I hI
      have hc' := comp f hf hpos hP hQ hon g a ha
      refine ⟨active, fun _ => ?_⟩
      simpa using K1_14_2_2_4_4.proof _ _ I active 1 (by decide)
        (order_one_aux active.prime hon) (order_one_aux active.prime hc'))
  simpa using hbd

private theorem residual_power_aux {e f T : Equation} {r : ℕ} (h : IsRelPrime e f)
    (hd : e ^ r ∣ f ^ r * T) : e ^ r ∣ T := by
  let : UniqueFactorizationMonoid FX := PrincipalIdealRing.to_uniqueFactorizationMonoid
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid
  exact h.pow.dvd_of_dvd_mul_left hd

theorem axis_high_graph_mass (ax : Fin 2)
    (H : Equation) (P Q : Jet) (S : Finset (Ideal Ambient)) (r : ℕ)
    (hH : H ≠ 0) (hp : H.natDegree < p) (hr : 0 < r)
    (hP : Polynomial.C H ∣ P) (hQ : Polynomial.C H ∣ Q)
    (hS : ∀ I ∈ S, Active I ∧ K1_14_2_2R.chainCompatible P Q I ∧ HighOn H r I) :
    (∀ I ∈ S, Module.Finite SeedField (AxisQuotient ax I)) ∧
    r * (∑ I ∈ S, axisLength ax I) ≤ KoalaRect.axisDegree H ax := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨I, hI⟩ := hs
    obtain ⟨f, hf, hpos, hpow, _⟩ := (hS I hI).2.2
    obtain ⟨T, hfac⟩ := hpow
    have hT : T ≠ 0 := fun hz => hH (by simp [hfac, hz])
    have hdeg : H.natDegree = r * f.natDegree + T.natDegree := by
      rw [hfac, natDegree_mul (pow_ne_zero _ hf.ne_zero) hT, natDegree_pow]
    have hax : KoalaRect.axisDegree H ax = r * KoalaRect.axisDegree f ax + KoalaRect.axisDegree T ax := by
      rw [hfac, KoalaRect.axisDegree_mul (pow_ne_zero _ hf.ne_zero) hT ax,
        KoalaRect.axisDegree_pow hf.ne_zero r ax]
    have hfd : f ∣ H := (dvd_pow_self f hr.ne').trans ⟨T, hfac⟩
    have hTd : T ∣ H := ⟨f ^ r, hfac.trans (mul_comm _ _)⟩
    let on (J : Ideal Ambient) := toJet (Polynomial.C f) ∈ J
    have hg := axis_graph_mass ax hf hpos ((natDegree_le_of_dvd hfd hH).trans_lt hp)
      ((_root_.map_dvd (Polynomial.C : Equation →+* Jet) hfd).trans hP)
      ((_root_.map_dvd (Polynomial.C : Equation →+* Jet) hfd).trans hQ)
      (S.filter on) (fun J hJ => by
        obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hJ
        exact ⟨(hS J hm).1, (hS J hm).2.1, ho⟩)
    have ht := axis_high_graph_mass ax T P Q (S.filter fun J => ¬ on J) r hT
      ((natDegree_le_of_dvd hTd hH).trans_lt hp) hr
      ((_root_.map_dvd (Polynomial.C : Equation →+* Jet) hTd).trans hP)
      ((_root_.map_dvd (Polynomial.C : Equation →+* Jet) hTd).trans hQ) (by
        intro J hJ
        obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hJ
        obtain ⟨active, comp, e, he, hy, hd, hmem⟩ := hS J hm
        have hcop : IsRelPrime e f := he.isRelPrime_iff_not_dvd.mpr (by
          rintro ⟨b, hb⟩
          apply ho
          change toJet (Polynomial.C f) ∈ J
          rw [hb, map_mul, map_mul]
          exact J.mul_mem_right _ hmem)
        refine ⟨active, comp, e, he, hy, residual_power_aux hcop ?_, hmem⟩
        simpa only [← hfac] using hd)
    refine ⟨fun J hJ => ?_, ?_⟩
    · by_cases hon : on J
      · exact hg.1 J (Finset.mem_filter.mpr ⟨hJ, hon⟩)
      · exact ht.1 J (Finset.mem_filter.mpr ⟨hJ, hon⟩)
    · have hadd : (∑ J ∈ S.filter on, axisLength ax J) +
          (∑ J ∈ S.filter fun J => ¬ on J, axisLength ax J) = ∑ J ∈ S, axisLength ax J :=
        Finset.sum_filter_add_sum_filter_not S on (axisLength ax)
      rw [← hadd, Nat.mul_add, hax]
      exact Nat.add_le_add (Nat.mul_le_mul_left r hg.2) ht.2
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
termination_by H.natDegree
decreasing_by
  have hpos' := Nat.mul_pos hr hpos
  omega

/-! ## Section 4: `paired_stage_axis` (Exact 1/2 Factor on `pairedCap s t reserve true 1`) -/

private theorem mem_of_orderOn_pos {I : Ideal Ambient} (hI : I.IsPrime) (hd : dual I)
    {R : Jet} {n : ℕ} (hn : 0 < n) (hord : orderOn I R n) : toJet R ∈ I := by
  obtain ⟨u, hu, hmem⟩ := hord
  rw [ite_eq_left_iff.mpr (fun h => (h hd).elim), sup_bot_eq] at hmem
  have hpow : I ^ n ≤ I := Ideal.pow_le_self hn.ne'
  rcases hI.mem_or_mem (hpow hmem) with h | h
  · exact (hu h).elim
  · exact h

private theorem scaled_le_div_aux {d m c : ℕ} (hd : 0 < d) (h : d * m ≤ c) :
    (m : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℚ) < (d : ℚ))).mpr
  rw [mul_comm]
  exact_mod_cast h

private theorem le_foldMin_aux (v : ℚ) (f : ℕ → ℚ) (L : List ℕ) (init : ℚ)
    (hi : v ≤ init) (h : ∀ j ∈ L, v ≤ f j) :
    v ≤ L.foldl (fun a j => min a (f j)) init := by
  induction L generalizing init with
  | nil => exact hi
  | cons j L ih =>
    exact ih _ (le_min hi (h j (List.mem_cons_self ..)))
      (fun i hii => h i (List.mem_cons_of_mem _ hii))

/-- Exact 1/2-factor square-box stage bound for axis `ax : Fin 2`:
if `(axisRowMap ax P).degreeOf 0 ≤ s.U / 2` and `(axisRowMap ax Q).degreeOf 0 ≤ t.U / 2`,
then `2 * ∑ I ∈ S, axisLength ax I ≤ pairedCap s t reserve true 1`, and every `I ∈ S`
has finite `AxisQuotient ax I`. -/
theorem paired_stage_axis (ax : Fin 2) (s t : Shape) (reserve : ℕ) (P Q : Jet)
    (hsB : s.B < p) (hsU : s.U < p) (hsJ : s.J ≤ s.B) (htJ : t.J ≤ t.B)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPs : RowCaps P s) (hQt : RowCaps Q t)
    (hP_ax : (axisRowMap ax P).degreeOf 0 ≤ s.U / 2)
    (hQ_ax : (axisRowMap ax Q).degreeOf 0 ≤ t.U / 2)
    (hno : NoMovingCommon P Q) (A : FixedPart P s) (B : FixedPart Q t)
    (S : Finset (Ideal Ambient)) (hdual : ∀ I ∈ S, dual I)
    (hpass : ∀ I ∈ S, Active I ∧ K1_14_2_2R.chainCompatible P Q I ∧
      ¬ fixedOn A.equation I ∧ ¬ fixedOn B.equation I ∧
      orderOn I P (reserve + 1) ∧ orderOn I Q (reserve + 1)) :
    (∀ I ∈ S, Module.Finite SeedField (AxisQuotient ax I)) ∧
    2 * ((∑ I ∈ S, axisLength ax I : ℕ) : ℚ) ≤ pairedCap s t reserve true 1 := by
  let m := reserve + 1
  have hm_pos : 0 < m := Nat.succ_pos reserve
  obtain ⟨G⟩ := P0_10R_2.sharedGcd A B hP hQ hPs hQt hno
  obtain ⟨_, hB_t, _⟩ := K1_14_2_2_4_1.factor_caps hQ G.ordinary_ne hQt G.right_factor
  -- Residual axis degrees for `G.left` and `G.right`
  set x_ax : ℕ := KoalaRect.axisDegree G.ordinary ax
  set z : ℕ := G.ordinary.natDegree
  have hFixA_ne : K1_14_2_2.fixedIncl A.equation ≠ 0 :=
    left_ne_zero_of_mul (G.left_factor ▸ hP)
  have hFixB_ne : K1_14_2_2.fixedIncl B.equation ≠ 0 :=
    left_ne_zero_of_mul (G.right_factor ▸ hQ)
  have hCG_ne : Polynomial.C G.ordinary ≠ 0 := Polynomial.C_ne_zero.mpr G.ordinary_ne
  have hP_sum : x_ax + (axisRowMap ax G.left).degreeOf 0 ≤ s.U / 2 := by
    have hmul : (axisRowMap ax P).degreeOf 0 =
        (axisRowMap ax (K1_14_2_2.fixedIncl A.equation)).degreeOf 0 +
        (x_ax + (axisRowMap ax G.left).degreeOf 0) := by
      conv_lhs => rw [G.left_factor]
      rw [map_mul, map_mul,
        MvPolynomial.degreeOf_mul_eq (axisRowMap_ne_zero hFixA_ne)
          (mul_ne_zero (axisRowMap_ne_zero hCG_ne) (axisRowMap_ne_zero G.left_ne)),
        MvPolynomial.degreeOf_mul_eq (axisRowMap_ne_zero hCG_ne) (axisRowMap_ne_zero G.left_ne),
        axisRowMap_C_deg0_eq]
    omega
  have hQ_sum : x_ax + (axisRowMap ax G.right).degreeOf 0 ≤ t.U / 2 := by
    have hmul : (axisRowMap ax Q).degreeOf 0 =
        (axisRowMap ax (K1_14_2_2.fixedIncl B.equation)).degreeOf 0 +
        (x_ax + (axisRowMap ax G.right).degreeOf 0) := by
      conv_lhs => rw [G.right_factor]
      rw [map_mul, map_mul,
        MvPolynomial.degreeOf_mul_eq (axisRowMap_ne_zero hFixB_ne)
          (mul_ne_zero (axisRowMap_ne_zero hCG_ne) (axisRowMap_ne_zero G.right_ne)),
        MvPolynomial.degreeOf_mul_eq (axisRowMap_ne_zero hCG_ne) (axisRowMap_ne_zero G.right_ne),
        axisRowMap_C_deg0_eq]
    omega
  have hx_le_s : 2 * x_ax ≤ s.U := by omega
  have hx_le_t : 2 * x_ax ≤ t.U := by omega
  have hx'_le : 2 * x_ax ≤ pairMinSeed s t := le_min hx_le_s hx_le_t
  have hz_le : z ≤ pairMinOrdinate s t := le_min G.ordinate_le hB_t
  have hz_lt_p : z < p := G.ordinate_le.trans_lt hsB
  have hcancel : K1_14_2_2_4.c3 :=
    K1_14_2_2_4_3.of_children K1_14_2_2_4_3_1.proof K1_14_2_2_4_3_2.proof
  -- Stage bound for any `1 ≤ r ≤ m`
  have stage_r (r : ℕ) (hr : 0 < r) (hrm : r ≤ m) :
      (∀ I ∈ S, Module.Finite SeedField (AxisQuotient ax I)) ∧
      2 * ((∑ I ∈ S, axisLength ax I : ℕ) : ℚ) ≤ sharedBound s t (2 * x_ax) z r m true 1 := by
    let n := m + 1 - r
    have hn : 0 < n := by omega
    have hd : 0 < n ^ 2 := Nat.pow_pos hn
    have hHigh := axis_high_graph_mass ax G.ordinary P Q
      (S.filter (HighOn G.ordinary r)) r G.ordinary_ne hz_lt_p hr
      ⟨K1_14_2_2.fixedIncl A.equation * G.left, G.left_factor.trans (by ring)⟩
      ⟨K1_14_2_2.fixedIncl B.equation * G.right, G.right_factor.trans (by ring)⟩
      (fun I hI => by
        obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hI
        exact ⟨(hpass I hm).1, (hpass I hm).2.1, hf⟩)
    have hLeft_J : (axisRowMap ax G.left).degreeOf 1 ≤ (residualShape s (2 * x_ax) z).J := by
      have hc := axisRowMap_deg1_of_rowCaps ax G.left_caps
      simpa [residualShape] using hc
    have hRight_J : (axisRowMap ax G.right).degreeOf 1 ≤ (residualShape t (2 * x_ax) z).J := by
      have hc := axisRowMap_deg1_of_rowCaps ax G.right_caps
      simpa [residualShape] using hc
    have hLow_fin : ∀ I ∈ S.filter (fun I => ¬ HighOn G.ordinary r I),
        Module.Finite SeedField (AxisQuotient ax I) := fun I hI => by
      obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hI
      obtain ⟨ha, _, hA, hB, hPI, hQI⟩ := hpass I hm
      rw [G.left_factor] at hPI
      rw [G.right_factor] at hQI
      have hlP := hcancel G.ordinary G.left I m r G.ordinary_ne (G.seed_le.trans_lt hsU) hz_lt_p ha hr hrm hf
        (cancel_fixed ha.prime _ _ m hA hPI)
      have hlQ := hcancel G.ordinary G.right I m r G.ordinary_ne (G.seed_le.trans_lt hsU) hz_lt_p ha hr hrm hf
        (cancel_fixed ha.prime _ _ m hB hQI)
      exact axis_finite_of_mem_pair ax
        (axis_rowMap_proper_of_relPrime ax G.left_ne G.right_ne G.relativelyPrime)
        (mem_of_orderOn_pos ha.prime (hdual I hm) hn hlP)
        (mem_of_orderOn_pos ha.prime (hdual I hm) hn hlQ)
    have hLow := axis_colength_bound_weighted ax G.left G.right
      G.left_ne G.right_ne G.relativelyPrime
      (by omega : (axisRowMap ax G.left).degreeOf 0 ≤ s.U / 2 - x_ax) hLeft_J
      (by omega : (axisRowMap ax G.right).degreeOf 0 ≤ t.U / 2 - x_ax) hRight_J
      (S.filter fun I => ¬ HighOn G.ordinary r I) (n ^ 2) hd (by
        intro I hI
        obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hI
        obtain ⟨ha, _, hA, hB, hPI, hQI⟩ := hpass I hm
        rw [G.left_factor] at hPI
        rw [G.right_factor] at hQI
        have hlP := hcancel G.ordinary G.left I m r G.ordinary_ne (G.seed_le.trans_lt hsU) hz_lt_p ha hr hrm hf
          (cancel_fixed ha.prime _ _ m hA hPI)
        have hlQ := hcancel G.ordinary G.right I m r G.ordinary_ne (G.seed_le.trans_lt hsU) hz_lt_p ha hr hrm hf
          (cancel_fixed ha.prime _ _ m hB hQI)
        have hlen := K1_14_2_2_4_4.proof G.left G.right I ha n hn hlP hlQ
        refine ⟨ha, fun _ => ?_⟩
        simpa [hdual I hm] using hlen)
    refine ⟨fun I hI => ?_, ?_⟩
    · by_cases hf : HighOn G.ordinary r I
      · exact hHigh.1 I (Finset.mem_filter.mpr ⟨hI, hf⟩)
      · exact hLow_fin I (Finset.mem_filter.mpr ⟨hI, hf⟩)
    · have h2High : r * (2 * ∑ I ∈ S.filter (HighOn G.ordinary r), axisLength ax I) ≤ 2 * x_ax := by
        have := Nat.mul_le_mul_left 2 hHigh.2
        linarith
      have h2Low : n ^ 2 * (2 * ∑ I ∈ S.filter (fun I => ¬ HighOn G.ordinary r I), axisLength ax I) ≤
          pairCap (residualShape s (2 * x_ax) z) (residualShape t (2 * x_ax) z) 1 := by
        have h2s : 2 * (s.U / 2 - x_ax) ≤ s.U - 2 * x_ax := by omega
        have h2t : 2 * (t.U / 2 - x_ax) ≤ t.U - 2 * x_ax := by omega
        have hmul := Nat.mul_le_mul_left 2 hLow
        have hcap_eq : pairCap (residualShape s (2 * x_ax) z) (residualShape t (2 * x_ax) z) 1 =
            (residualShape s (2 * x_ax) z).U * (residualShape t (2 * x_ax) z).J +
            (residualShape t (2 * x_ax) z).U * (residualShape s (2 * x_ax) z).J := by
          simp [pairCap]
        rw [hcap_eq]
        change _ ≤ (s.U - 2 * x_ax) * (residualShape t (2 * x_ax) z).J +
          (t.U - 2 * x_ax) * (residualShape s (2 * x_ax) z).J
        calc
          n ^ 2 * (2 * ∑ I ∈ S.filter (fun I => ¬ HighOn G.ordinary r I), axisLength ax I)
              = 2 * (n ^ 2 * ∑ I ∈ S.filter (fun I => ¬ HighOn G.ordinary r I), axisLength ax I) := by ring
          _ ≤ 2 * ((s.U / 2 - x_ax) * (residualShape t (2 * x_ax) z).J +
                   (t.U / 2 - x_ax) * (residualShape s (2 * x_ax) z).J) := hmul
          _ = (2 * (s.U / 2 - x_ax)) * (residualShape t (2 * x_ax) z).J +
              (2 * (t.U / 2 - x_ax)) * (residualShape s (2 * x_ax) z).J := by ring
          _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ h2s) (Nat.mul_le_mul_right _ h2t)
      have hadd : (∑ I ∈ S.filter (HighOn G.ordinary r), axisLength ax I) +
          (∑ I ∈ S.filter (fun I => ¬ HighOn G.ordinary r I), axisLength ax I) =
            ∑ I ∈ S, axisLength ax I :=
        Finset.sum_filter_add_sum_filter_not S (HighOn G.ordinary r) (axisLength ax)
      have hqHigh := scaled_le_div_aux hr h2High
      have hqLow := scaled_le_div_aux hd h2Low
      have hshared : sharedBound s t (2 * x_ax) z r m true 1 =
          ((2 * x_ax : ℕ) : ℚ) / (r : ℚ) +
          ((pairCap (residualShape s (2 * x_ax) z) (residualShape t (2 * x_ax) z) 1 : ℕ) : ℚ) /
            ((n ^ 2 : ℕ) : ℚ) := by
        simp [sharedBound, highCap, highScale, n]
      rw [hshared, ← hadd]
      push_cast at hqHigh hqLow ⊢
      linarith
  refine ⟨(stage_r 1 (by decide) hm_pos).1, ?_⟩
  have bound (j : ℕ) (hj : j < m) :
      2 * ((∑ I ∈ S, axisLength ax I : ℕ) : ℚ) ≤ cornerBound s t (j + 1) m true 1 :=
    (stage_r (j + 1) (Nat.succ_pos _) hj).2.trans
      (P1_7_4_2.shared_le_corner s t true 1 hx'_le hz_le hsJ htJ)
  unfold pairedCap
  exact le_foldMin_aux _ _ _ _ (bound 0 hm_pos)
    (fun j hj => bound j (List.mem_range.mp hj))

/-! ## Section 5: Union Projection Splitting (`projected_product_axisDegree_union`) -/

/-- Splits `KoalaRect.axisDegree f ax` for `ProjectedProduct (A ∪ B) f` into the square-box
axis sum on `J_main` (covering `A`) plus the classical seed mass on `J_piece` (covering `B`). -/
theorem projected_product_axisDegree_union (ax : Fin 2)
    {A B : Finset Surface} {f : Equation} (proj : ProjectedProduct (A ∪ B) f)
    (hgeoA : ∀ q ∈ A, Parent q) (hgeoB : ∀ q ∈ B, Parent q)
    (J_main J_piece : Finset (Ideal Ambient))
    (hfinMain : ∀ J ∈ J_main, Module.Finite SeedField (AxisQuotient ax J))
    (horgA : ∀ q ∈ A, ∃ J ∈ J_main, q.asIdeal = J.comap toJet)
    (hactB : ∀ J ∈ J_piece, Active J)
    (horgB : ∀ q ∈ B, ∃ J ∈ J_piece, q.asIdeal = J.comap toJet) :
    KoalaRect.axisDegree f ax ≤ (∑ J ∈ J_main, axisLength ax J) + mass J_piece 1 := by
  obtain ⟨fA, projA⟩ := Research6969.JointProjection.exists_product A hgeoA
  obtain ⟨fB, projB⟩ := Research6969.JointProjection.exists_product B hgeoB
  have hB_meas := Research6969.JointProjection.measures projB J_piece hactB horgB
  have hB_ax : KoalaRect.axisDegree fB ax ≤ mass J_piece 1 :=
    (axisDegree_le_seedDegree fB ax).trans hB_meas.2
  rcases projA with projA | ⟨rfl, rfl⟩
  · have hA_ax : KoalaRect.axisDegree fA ax ≤ ∑ J ∈ J_main, axisLength ax J :=
      projected_axisDegree_le ax projA J_main hfinMain horgA
    rcases projB with projB | ⟨rfl, rfl⟩
    · have hdiv : f ∣ fA * fB := by
        apply Research6966.NativeOrdinateMass.divides_of_member proj
        intro q hq
        rw [Polynomial.C_mul]
        rcases Finset.mem_union.mp hq with hqA | hqB
        · exact q.asIdeal.mul_mem_right _ (projA.vanishes q hqA)
        · exact q.asIdeal.mul_mem_left _ (projB.vanishes q hqB)
      have hne : fA * fB ≠ 0 := mul_ne_zero projA.primitive.ne_zero projB.primitive.ne_zero
      have hle := axisDegree_le_of_dvd hdiv hne ax
      rw [KoalaRect.axisDegree_mul projA.primitive.ne_zero projB.primitive.ne_zero ax] at hle
      exact hle.trans (Nat.add_le_add hA_ax hB_ax)
    · have hdiv : f ∣ fA := by
        apply Research6966.NativeOrdinateMass.divides_of_member proj
        intro q hq
        rw [Finset.union_empty] at hq
        exact projA.vanishes q hq
      exact (axisDegree_le_of_dvd hdiv projA.primitive.ne_zero ax).trans (hA_ax.trans (Nat.le_add_right _ _))
  · rcases projB with projB | ⟨rfl, rfl⟩
    · have hdiv : f ∣ fB := by
        apply Research6966.NativeOrdinateMass.divides_of_member proj
        intro q hq
        rw [Finset.empty_union] at hq
        exact projB.vanishes q hq
      exact (axisDegree_le_of_dvd hdiv projB.primitive.ne_zero ax).trans (hB_ax.trans (Nat.le_add_left _ _))
    · have hdiv : f ∣ (1 : Equation) := by
        apply Research6966.NativeOrdinateMass.divides_of_member proj
        intro q hq
        simp at hq
      have hle := axisDegree_le_of_dvd hdiv one_ne_zero ax
      have h1 : KoalaRect.axisDegree (1 : Equation) ax = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [KoalaRect.axisDegree_le_iff]
        intro i
        cases i with
        | zero => simp
        | succ i => simp [Polynomial.coeff_one]
      omega

/-! ## Section 6: Even-`U` Square-Box Nonzero Row from Simplex Surplus -/

theorem rect_nonzero_of_even_simplex {h : ℕ} (hpos : 0 < h) (hraw : h ≤ 131070) (hchar : h < p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (s : Shape) (W nodes moment : ℕ)
    (hUeven : s.U % 2 = 0) (hs : s.B < p) (hw : K1_14_1.rawWidthCond h s W)
    (hnodes : P1_7_1.nodeRows s ≤ nodes) (hmoment : P1_7_1.groupedPoleMoment s.B s.J ≤ moment)
    (hsurplus : P1_7.debit h ⟨s, nodes, moment⟩ <
      K1_14.triangle s.U * K1_14.shapeSum s (fun q j => W + 1 + j - q * (131071 - h))) :
    ∃ P ∈ KoalaRect.rectEvaluated Crt word s W (squareBox s.U), P ≠ 0 := by
  let u := s.U / 2
  have hUeq : s.U = 2 * u := by omega
  have hbox : squareBox s.U 0 + squareBox s.U 1 ≤ s.U := squareBox_sum_le s.U
  have hfloor := KoalaRect.rectRankFloor hpos hraw hchar Crt word s W (squareBox s.U)
    hbox hs hw hnodes hmoment
  have htri : K1_14.triangle s.U = (2 * u + 1) * (u + 1) := by
    rw [K1_14.triangle, hUeq]
    have : (2 * u + 1) * (2 * u + 2) = 2 * ((2 * u + 1) * (u + 1)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  have harea : KoalaRect.area (squareBox s.U) = (u + 1) * (u + 1) := by
    simp [KoalaRect.area, squareBox, u]
  have hdeb_tri : P1_7.debit h ⟨s, nodes, moment⟩ =
      (2 * u + 1) * ((u + 1) * nodes + 2 * h * moment) := by
    unfold P1_7.debit
    dsimp only
    rw [htri, hUeq]
    ring
  have hdeb_sq : KoalaRect.rectDebit h nodes moment (squareBox s.U) =
      (u + 1) * ((u + 1) * nodes + 2 * h * moment) := by
    unfold KoalaRect.rectDebit
    rw [harea]
    simp only [squareBox_zero, squareBox_one]
    change (u + 1) * (u + 1) * nodes + h * (u + u + 2) * moment = _
    ring
  have hsq_lt : KoalaRect.rectDebit h nodes moment (squareBox s.U) <
      KoalaRect.area (squareBox s.U) *
        K1_14.shapeSum s (fun q j => W + 1 + j - q * (131071 - h)) := by
    rw [hdeb_tri, htri] at hsurplus
    rw [hdeb_sq, harea]
    have h1 : (2 * u + 1) * ((u + 1) * nodes + 2 * h * moment) <
        (2 * u + 1) * ((u + 1) * K1_14.shapeSum s (fun q j => W + 1 + j - q * (131071 - h))) := by
      simpa [mul_assoc] using hsurplus
    have h2 := Nat.lt_of_mul_lt_mul_left h1
    simpa [mul_assoc] using Nat.mul_lt_mul_of_pos_left h2 (Nat.succ_pos u)
  have hsum_pos : 0 < ∑ t ∈ range (W + 1),
      Module.finrank FX (KoalaRect.rectEvaluated Crt word s t (squareBox s.U)) := by
    omega
  obtain ⟨t, ht, hpos_t⟩ : ∃ t ∈ range (W + 1),
      0 < Module.finrank FX (KoalaRect.rectEvaluated Crt word s t (squareBox s.U)) := by
    by_contra hno
    push Not at hno
    have h0 : ∑ t ∈ range (W + 1),
        Module.finrank FX (KoalaRect.rectEvaluated Crt word s t (squareBox s.U)) = 0 :=
      Finset.sum_eq_zero fun t ht => Nat.eq_zero_of_le_zero (hno t ht)
    omega
  have hnt : Nontrivial (KoalaRect.rectEvaluated Crt word s t (squareBox s.U)) :=
    Module.nontrivial_of_finrank_pos hpos_t
  obtain ⟨⟨P, hP⟩, hPne⟩ := exists_ne (0 : KoalaRect.rectEvaluated Crt word s t (squareBox s.U))
  have hP0 : P ≠ 0 := fun h0 => hPne (Subtype.ext h0)
  have ht_le : t ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hmono : KoalaRect.rectEvaluated Crt word s t (squareBox s.U) ≤
      KoalaRect.rectEvaluated Crt word s W (squareBox s.U) := by
    apply Submodule.span_mono
    apply Set.image_mono
    intro Q hQ
    exact ⟨K1_14_1.complete_mono Crt word rfl rfl rfl le_rfl ht_le hQ.1, hQ.2⟩
  exact ⟨P, hmono hP, hP0⟩

end
end Koala6978.ShaveS2Weighted
