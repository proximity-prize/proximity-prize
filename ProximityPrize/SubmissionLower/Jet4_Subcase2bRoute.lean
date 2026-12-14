import ProximityPrize.SubmissionLower.Jet4_Subcase2bGeom
private theorem residueFinite102 {k : Type*} [Field k] (P : Ideal (MvPolynomial (Fin 4) k)) [P.IsPrime] :
    Algebra.EssFiniteType k (IsLocalRing.ResidueField (Localization.AtPrime P)) := by
  let L := Localization.AtPrime P
  have : Algebra.EssFiniteType (MvPolynomial (Fin 4) k) L := .of_isLocalization L P.primeCompl
  have : Algebra.EssFiniteType k L := .comp k (MvPolynomial (Fin 4) k) L
  change Algebra.EssFiniteType k (L ⧸ (IsLocalRing.maximalIdeal L : Submodule L L))
  infer_instance

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 2000

/-!
# Section 4B Routing & Full `jet4_descent_bound_2370_aux` (`Jet4_Subcase2bRoute`)

Module Group 4, File 3b:
1. `mem_symPow_comap_of_vanishesTo`: for any height-2 prime `ZP : Ideal GeoJets` with
   `cycleLength ((ZP.comap genToGeo).map genToGeo) ZP < K1.p`, proves `x ∉ E^p` via the 7-line
   Frobenius + `K'`-basis argument, deduces `Algebra.FormallySmooth GenericField E`, and lifts
   `VanishesTo ZP (genToGeo Q) r → MemSymbolicPower (ZP.comap genToGeo) r Q`!
2. `subcase2b_global_pool_bound_mixed`: extends `subcase2b_global_pool_bound` to a mixed pool
   of height-1 persistent primes `T1 : Finset GenJets` and height-2 `GoodSurface2b` primes
   `T2 : Finset (Ideal GeoJets)`, proving `∑ T1 + ∑ T2 ≤ PERS_TARGET * CAP_UNIT = 274.50e15`.
3. `bkk_4cut_5D_bound_gen` & `bkk_case2a_4cut_bound`: 5D BKK 4-cut bounds for `Row 4` (arbitrary
   `(B₁, J₁)` and `(B₃, J₃)`) and `Case 2a` (`1 ≤ F.degreeOf 4`, `Q₁, Q₂, Q₃ ∈ Box_8000`).
4. Universal deduplicated `Row 4` + `Case 2a` + `Row 1/2/3` + `Γ_lead` routing and assembly of
   `jet4_descent_bound_2370_aux : Γ.card ≤ 274798000000000000`.
-/

namespace Koala6978.Jet4.Subcase2bRoute

noncomputable section

open Polynomial MvPolynomial Finset
open K1 K1_13 K1_13_6
open Koala6978.Jet4.Case2C (maxPersistentB totalPrice78 BJHCap bjhAdd bjhScale bjhMix
  Allowed3 Chamber3 capFamily6 zero_mem6 pow_support_cap6 ambient_budget6
  mixedDegree6 divisorBound6 properCut6 cycleComparison6)
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Subcase2b
open Koala6978.Jet4.Row4Bank8000 (maxOrder8000 layerNeed8000 symCount8000 jetColumns8000
  row4_8000_generic_layers_77)
open Koala6978.Jet4.Descent (Messages6977 bankDegree6977 errors6977 incidenceGap6977
  pr714_generic_layers_77 continued_marks_global_bound ContinuedMark77 subcase2c_row1_bound
  cutCycle_bounds_77 cycleLength_intersection_ge_of_vanishesTo hasseDeriv_comp_vanishesTo
  allowed3Row5_liftRow4To5 allowed3Row5_flowRow4To5 allowed3_valueCut5 allowed3_hasseDeriv
  toAlg5_toGenericField5_liftRow4To5)
open Koala6978.Jet4.AlgGeo (VanishesTo hasseDeriv multiOrder exists_minimal_proper_hasse_cut
  taylorAlgHom taylorAlgHom_apply_coeff)
open scoped BigOperators Classical

/-! ## Section 6.1: `VanishesTo → MemSymbolicPower` on `ZP.comap genToGeo` -/

section VanishesToSymPow

/-- Helper: `(∑ i ∈ s, f i) ^ q = ∑ i ∈ s, (f i) ^ q` in char `q`. -/
private lemma sum_pow_char_finset {R ι : Type*} {q : ℕ} [Fact q.Prime] [CommRing R] [CharP R q]
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, (f i) ^ q := by
  classical
  have hp : Nat.Prime q := Fact.out
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow hp.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

/-- Helper: `Polynomial.X` mapped into `GenericField = FractionRing (Polynomial Geom)`. -/
private abbrev xGen : GenericField :=
  algebraMap (Polynomial Geom) GenericField Polynomial.X

/-- `xGen` is NOT a `q`-th power in `GenericField` for any `2 ≤ q` (by `natDegree` mod `q`). -/
private theorem xGen_not_pPow_generic_aux {q : ℕ} (hq2 : 2 ≤ q) : ∀ a : GenericField, a ^ q ≠ xGen := by
  intro a ha
  obtain ⟨⟨num, den⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) a
  have hden0 : (den : Polynomial Geom) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den.2
  have hmul : algebraMap (Polynomial Geom) GenericField (num ^ q) =
      algebraMap (Polynomial Geom) GenericField (Polynomial.X * (den : Polynomial Geom) ^ q) := by
    have h0 : algebraMap (Polynomial Geom) GenericField den.1 * a =
        algebraMap (Polynomial Geom) GenericField num := by
      rw [← hmk]; exact IsLocalization.mk'_spec' GenericField num den
    have h1 := congrArg (· ^ q) h0
    rw [mul_pow, ← map_pow, ← map_pow, ha, mul_comm, ← map_mul] at h1
    exact h1.symm
  have heq : num ^ q = Polynomial.X * (den : Polynomial Geom) ^ q :=
    IsFractionRing.injective (Polynomial Geom) GenericField hmul
  have hnum0 : num ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega : q ≠ 0)] at heq
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero q hden0) heq.symm
  have hdeg := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero q hden0),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  have hmod := congrArg (· % q) hdeg
  rw [Nat.mul_mod_right, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod
  exact absurd hmod (by decide)

/-- Over a field `F` of char `q` (`Prime q`), if `c ∈ F` is NOT a `q`-th power in `F`, then
    `X^q - C c ∈ Polynomial F` is irreducible. -/
private theorem xPow_sub_C_irreducible {q : ℕ} [Fact q.Prime] {F : Type*} [Field F] [CharP F q]
    {c : F} (hnc : ∀ u : F, u ^ q ≠ c) :
    Irreducible (Polynomial.X ^ q - Polynomial.C c : Polynomial F) := by
  have hp : Nat.Prime q := Fact.out
  set f : Polynomial F := Polynomial.X ^ q - Polynomial.C c
  have hf_monic : f.Monic := by
    apply Polynomial.monic_X_pow_sub
    exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.pos)
  have hf_deg : f.natDegree = q := Polynomial.natDegree_X_pow_sub_C c
  let Ω := AlgebraicClosure F
  haveI : CharP Ω q := charP_of_injective_algebraMap (algebraMap F Ω).injective q
  have hdeg_pos : 0 < (Polynomial.X ^ q - Polynomial.C (algebraMap F Ω c) : Polynomial Ω).natDegree := by
    rw [Polynomial.natDegree_X_pow_sub_C]; exact hp.pos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ q - Polynomial.C (algebraMap F Ω c) : Polynomial Ω)
    (by rw [Polynomial.degree_eq_natDegree (Polynomial.X_pow_sub_C_ne_zero hp.pos _)]; exact_mod_cast hdeg_pos.ne')
  have hrp : r ^ q = algebraMap F Ω c := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hr
    exact hr
  have hf_split : f.map (algebraMap F Ω) = (Polynomial.X - Polynomial.C r) ^ q := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hrp,
      sub_pow_char (R := Polynomial Ω), ← Polynomial.C_pow]
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · have hu0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hf_deg] at hu0; exact hp.ne_zero hu0
  · have hg0 : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hf_monic.ne_zero)
    have hh0 : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hf_monic.ne_zero)
    by_contra hnu; push_neg at hnu
    have hgd : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 =>
      hnu.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hg0, h0]; rfl))
    have hhd : 0 < h.natDegree := Nat.pos_of_ne_zero fun h0 =>
      hnu.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hh0, h0]; rfl))
    have hsum : g.natDegree + h.natDegree = q := by
      rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hf_deg]
    have hglt : g.natDegree < q := by omega
    have hdvd : g.map (algebraMap F Ω) ∣ (Polynomial.X - Polynomial.C r) ^ q := by
      rw [← hf_split, hgh, Polynomial.map_mul]; exact dvd_mul_right _ _
    have hlin_irr : Irreducible (Polynomial.X - Polynomial.C r : Polynomial Ω) :=
      Polynomial.irreducible_X_sub_C r
    obtain ⟨d, _, hd_assoc⟩ := (dvd_prime_pow hlin_irr.prime q).mp hdvd
    obtain ⟨u, hu⟩ := hd_assoc.symm
    have hu_deg0 : (u : Polynomial Ω).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hd_eq : d = g.natDegree := by
      have h1 := congrArg Polynomial.natDegree hu
      rw [Polynomial.natDegree_mul (pow_ne_zero d (Polynomial.X_sub_C_ne_zero r)) u.ne_zero,
        hu_deg0, add_zero, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
        Polynomial.natDegree_map_eq_of_injective (algebraMap F Ω).injective] at h1
      exact h1
    set lc := g.leadingCoeff
    have hlc0 : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
    have hlc_eq : (u : Polynomial Ω) = Polynomial.C (algebraMap F Ω lc) := by
      have h1 : (u : Polynomial Ω) = Polynomial.C ((u : Polynomial Ω).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
      have h2 := congrArg Polynomial.leadingCoeff hu
      rw [Polynomial.leadingCoeff_mul, ((Polynomial.monic_X_sub_C r).pow d).leadingCoeff, one_mul,
        Polynomial.leadingCoeff_map_of_injective (algebraMap F Ω).injective] at h2
      rw [h1, Polynomial.leadingCoeff_C] at h2
      rw [h1, h2]
    have hcoeff : (g.map (algebraMap F Ω)).coeff (d - 1) =
        -(algebraMap F Ω lc * (d : Ω) * r) := by
      rw [← hu, hlc_eq, mul_comm, Polynomial.coeff_C_mul]
      have hsub_pow : (Polynomial.X - Polynomial.C r : Polynomial Ω) ^ d =
          ∑ k ∈ Finset.range (d + 1), Polynomial.C ((d.choose k : Ω) * (-r) ^ (d - k)) * Polynomial.X ^ k := by
        rw [sub_eq_add_neg, add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul]
        ring
      rw [hsub_pow, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (d - 1)]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
          show d - (d - 1) = 1 by omega, pow_one, Nat.choose_symm_of_eq_add (by omega : d = (d - 1) + 1),
          Nat.choose_one_right]
        ring
      · intro k hk hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
      · intro hnot; exfalso; apply hnot; exact Finset.mem_range.mpr (by omega)
    have hd_ne0 : ((d : F)) ≠ 0 := by
      intro h0
      have hdvd_p : q ∣ d := (CharP.cast_eq_zero_iff F q d).mp h0
      have := Nat.le_of_dvd (by omega) hdvd_p
      omega
    set w : F := -(g.coeff (d - 1)) / (lc * (d : F))
    have hrw : r = algebraMap F Ω w := by
      have h1 : algebraMap F Ω (g.coeff (d - 1)) = -(algebraMap F Ω lc * (d : Ω) * r) := by
        rw [← Polynomial.coeff_map, hcoeff]
      have hden_ne : algebraMap F Ω (lc * (d : F)) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F Ω).injective).mpr (mul_ne_zero hlc0 hd_ne0)
      apply mul_left_cancel₀ hden_ne
      rw [← map_mul, show lc * (d : F) * w = -(g.coeff (d - 1)) by
        dsimp only [w]; field_simp [hlc0, hd_ne0]]
      rw [map_neg, h1, map_mul, map_natCast]; ring
    apply hnc w
    apply (algebraMap F Ω).injective
    rw [map_pow, ← hrw, hrp]

/-- Abstract characteristic-`q` core of `xGen_not_pPow_of_length_lt_p` (keeps `q` opaque to the kernel!). -/
private theorem xGen_not_pPow_of_length_lt_p_aux {q : ℕ} [Fact q.Prime] [CharP Geom q]
    {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (hlen : K1_13_6.cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZ < (q : ℕ∞))
    [hP : (ZP.comap genToGeo).IsPrime] :
    ∀ u : IsLocalRing.ResidueField (Localization.AtPrime (ZP.comap genToGeo)),
      u ^ q ≠ algebraMap GenericField _ xGen := by
  classical
  have hp : Nat.Prime q := Fact.out
  haveI : CharP GenericField q :=
    charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial Geom) GenericField) q
  let P := ZP.comap genToGeo
  haveI : ZP.IsPrime := hZ
  intro u hu
  let L := Localization.AtPrime P
  let E := IsLocalRing.ResidueField L
  haveI : CharP E q := charP_of_injective_algebraMap (algebraMap GenericField E).injective q
  have hres_surj : Function.Surjective (IsLocalRing.residue L) := IsLocalRing.residue_surjective
  obtain ⟨r0, rfl⟩ := hres_surj u
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r0
  have hbP : b.1 ∉ P := b.2
  let resP : GenJets →+* E := (IsLocalRing.residue L).comp (algebraMap GenJets L)
  have hresP_zero : ∀ f : GenJets, resP f = 0 ↔ f ∈ P := fun f => by
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal L) (algebraMap GenJets L f) = 0 ↔ f ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalization.AtPrime.to_map_mem_maximal_iff L P f]
  have hresP_C (c : GenericField) : resP (MvPolynomial.C c) = algebraMap GenericField E c := by
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal L) (algebraMap GenJets L (MvPolynomial.C c)) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal L) (algebraMap GenericField L c)
    congr 1
  have hbE : resP b.1 ≠ 0 := fun h => hbP ((hresP_zero b.1).mp h)
  have hu_mul : IsLocalRing.residue L (IsLocalization.mk' L a b) * resP b.1 = resP a := by
    change IsLocalRing.residue L (IsLocalization.mk' L a b) *
      IsLocalRing.residue L (algebraMap GenJets L b.1) = _
    rw [← map_mul, mul_comm, IsLocalization.mk'_spec']; rfl
  have hrelP : a ^ q - MvPolynomial.C xGen * b.1 ^ q ∈ P := by
    rw [← hresP_zero, map_sub, map_pow, map_mul, map_pow, hresP_C, ← hu_mul, mul_pow, hu, mul_comm, sub_self]
  haveI : CharP GeoField q := charP_of_injective_algebraMap (algebraMap GenericField GeoField).injective q
  haveI : CharP GeoJets q := charP_of_injective_algebraMap (MvPolynomial.C_injective (R := GeoField) (σ := Fin 4)) q
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ q - Polynomial.C (algebraMap GenericField GeoField xGen) : Polynomial GeoField)
    (by rw [Polynomial.degree_eq_natDegree (Polynomial.X_pow_sub_C_ne_zero hp.pos _),
          Polynomial.natDegree_X_pow_sub_C]; exact_mod_cast hp.pos.ne')
  have hyp : y ^ q = algebraMap GenericField GeoField xGen := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hy
    exact hy
  let z : GeoJets := genToGeo a - MvPolynomial.C y * genToGeo b.1
  have hzp : z ^ q ∈ P.map genToGeo := by
    have hEq : z ^ q = genToGeo (a ^ q - MvPolynomial.C xGen * b.1 ^ q) := by
      dsimp only [z]
      rw [sub_pow_char, mul_pow, ← MvPolynomial.C_pow, hyp]
      simp only [map_sub, map_pow, map_mul, genToGeo, MvPolynomial.map_C]
    rw [hEq]; exact Ideal.mem_map_of_mem genToGeo hrelP
  have hzZ : z ∈ ZP := hZ.mem_of_pow_mem q (Ideal.map_comap_le hzp)
  let K' : IntermediateField GenericField GeoField := IntermediateField.adjoin GenericField {y}
  have hy_int : IsIntegral GenericField y :=
    IsAlgebraic.isIntegral ⟨Polynomial.X ^ q - Polynomial.C xGen, Polynomial.X_pow_sub_C_ne_zero hp.pos _, by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hyp, sub_self]⟩
  let pb : PowerBasis GenericField K' := IntermediateField.adjoin.powerBasis hy_int
  have hminpoly : minpoly GenericField y = Polynomial.X ^ q - Polynomial.C xGen := by
    have hirr := xPow_sub_C_irreducible (q := q) (xGen_not_pPow_generic_aux hp.two_le)
    have hmon : (Polynomial.X ^ q - Polynomial.C xGen : Polynomial GenericField).Monic := by
      apply Polynomial.monic_X_pow_sub
      exact (Polynomial.degree_C_le).trans_lt (by exact_mod_cast hp.pos)
    have haev : Polynomial.aeval y (Polynomial.X ^ q - Polynomial.C xGen) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hyp, sub_self]
    exact (minpoly.eq_of_irreducible_of_monic hirr haev hmon).symm
  have hpb_dim : pb.dim = q := by
    change (minpoly GenericField y).natDegree = q
    rw [hminpoly, Polynomial.natDegree_X_pow_sub_C]
  have hpb_gen : (pb.gen : GeoField) = y := rfl
  let yK' : K' := pb.gen
  haveI : CharP K' q := charP_of_injective_algebraMap (algebraMap GenericField K').injective q
  haveI : CharP (MvPolynomial (Fin 4) K') q :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective (R := K') (σ := Fin 4)) q
  let gK' : GenJets →+* MvPolynomial (Fin 4) K' := MvPolynomial.map (algebraMap GenericField K')
  let iK' : MvPolynomial (Fin 4) K' →+* GeoJets := MvPolynomial.map (algebraMap K' GeoField)
  have hcomp_K' : iK'.comp gK' = genToGeo := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.map (algebraMap K' GeoField) (MvPolynomial.map (algebraMap GenericField K') (MvPolynomial.C c)) =
        MvPolynomial.map (algebraMap GenericField GeoField) (MvPolynomial.C c)
      rw [MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C]; rfl
    · intro i
      change MvPolynomial.map (algebraMap K' GeoField) (MvPolynomial.map (algebraMap GenericField K') (MvPolynomial.X i)) =
        MvPolynomial.map (algebraMap GenericField GeoField) (MvPolynomial.X i)
      rw [MvPolynomial.map_X, MvPolynomial.map_X, MvPolynomial.map_X]
  let zK' : MvPolynomial (Fin 4) K' := gK' a - MvPolynomial.C yK' * gK' b.1
  have hz_eq : iK' zK' = z := by
    change MvPolynomial.map (algebraMap K' GeoField) (MvPolynomial.map (algebraMap GenericField K') a -
      MvPolynomial.C yK' * MvPolynomial.map (algebraMap GenericField K') b.1) = z
    simp only [map_sub, map_mul, MvPolynomial.map_C, MvPolynomial.map_map]
    rfl
  -- Build `φ : MvPolynomial (Fin 4) K' →+* Polynomial E ⧸ Ideal.span {(X - C u)^q}`!
  set u0 : E := IsLocalRing.residue L (IsLocalization.mk' L a b)
  let Iu : Ideal (Polynomial E) := Ideal.span {(Polynomial.X - Polynomial.C u0) ^ q}
  let Qring := Polynomial E ⧸ Iu
  let mkQ : Polynomial E →+* Qring := Ideal.Quotient.mk Iu
  let cQ : E →+* Qring := mkQ.comp Polynomial.C
  letI : Algebra GenericField Qring := (cQ.comp (algebraMap GenericField E)).toAlgebra
  have hX_min : Polynomial.aeval (mkQ Polynomial.X) (minpoly GenericField pb.gen) = 0 := by
    have hmp : minpoly GenericField pb.gen = Polynomial.X ^ q - Polynomial.C xGen := by
      have hirr := xPow_sub_C_irreducible (q := q) (xGen_not_pPow_generic_aux hp.two_le)
      have hmon : (Polynomial.X ^ q - Polynomial.C xGen : Polynomial GenericField).Monic :=
        Polynomial.monic_X_pow_sub ((Polynomial.degree_C_le).trans_lt (by exact_mod_cast hp.pos))
      have haev : Polynomial.aeval pb.gen (Polynomial.X ^ q - Polynomial.C xGen) = 0 := by
        apply Subtype.ext
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        change y ^ q - algebraMap GenericField GeoField xGen = 0
        rw [hyp, sub_self]
      exact (minpoly.eq_of_irreducible_of_monic hirr haev hmon).symm
    rw [hmp, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change mkQ Polynomial.X ^ q - mkQ (Polynomial.C (algebraMap GenericField E xGen)) = 0
    have hCp : Polynomial.C (u0 ^ q) = (Polynomial.C u0) ^ q := map_pow Polynomial.C u0 q
    rw [← map_pow, ← map_sub, ← hu, hCp, ← sub_pow_char]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let ψK' : K' →ₐ[GenericField] Qring := pb.lift (mkQ Polynomial.X) hX_min
  let φ : MvPolynomial (Fin 4) K' →+* Qring :=
    MvPolynomial.eval₂Hom ψK'.toRingHom (fun i => cQ (resP (MvPolynomial.X i)))
  have hφ_gK' (f : GenJets) : φ (gK' f) = cQ (resP f) := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      change MvPolynomial.eval₂Hom ψK'.toRingHom (fun i => cQ (resP (MvPolynomial.X i)))
        (MvPolynomial.map (algebraMap GenericField K') (MvPolynomial.C c)) = cQ (resP (MvPolynomial.C c))
      rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ψK'.commutes, hresP_C]
      rfl
    | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X f i ih =>
      rw [map_mul, map_mul, ih, map_mul, map_mul]
      congr 1
      change φ (MvPolynomial.map (algebraMap GenericField K') (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X]; simp [φ]
  have hφ_P : ∀ f ∈ P.map gK', φ f = 0 := by
    intro f hf
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hf
    rintro _ ⟨p, hpP, rfl⟩
    rw [hφ_gK', (hresP_zero p).mpr hpP, map_zero]
  have hφ_ker_iff (f : MvPolynomial (Fin 4) K') : φ f = 0 ↔ f ∈ P.map gK' := by
    constructor
    · intro hf0
      let coeffF (j : Fin pb.dim) : GenJets :=
        ∑ m ∈ f.support, MvPolynomial.monomial m (pb.basis.repr (f.coeff m) j)
      have hf_eq : f = ∑ j : Fin pb.dim, MvPolynomial.C (pb.gen ^ j.val) * gK' (coeffF j) := by
        apply MvPolynomial.ext; intro m
        rw [MvPolynomial.coeff_sum]
        have h1 : ∀ j : Fin pb.dim,
            (MvPolynomial.C (pb.gen ^ j.val) * gK' (coeffF j)).coeff m =
              (pb.basis.repr (f.coeff m) j) • (pb.gen ^ j.val) := by
          intro j
          rw [MvPolynomial.coeff_C_mul]
          change pb.gen ^ j.val * (MvPolynomial.map (algebraMap GenericField K') (coeffF j)).coeff m = _
          rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff, ite_not]
          split_ifs with h0
          · rw [h0, LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply, map_zero, mul_zero, zero_smul]
          · rw [mul_comm, Algebra.smul_def]
        simp_rw [h1]
        have hsum := pb.basis.sum_repr (f.coeff m)
        simpa only [PowerBasis.coe_basis] using hsum.symm
      have hφ_poly : φ f = mkQ (∑ j : Fin pb.dim, Polynomial.C (resP (coeffF j)) * Polynomial.X ^ j.val) := by
        conv_lhs => rw [hf_eq]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hψ : φ (MvPolynomial.C (pb.gen ^ j.val)) = mkQ Polynomial.X ^ j.val := by
          dsimp only [φ]
          rw [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
          congr 1; exact pb.lift_gen _ _
        rw [map_mul, hφ_gK', hψ, map_mul, map_pow, mul_comm]; rfl
      rw [hφ_poly] at hf0
      have hdvd : (Polynomial.X - Polynomial.C u0) ^ q ∣
          ∑ j : Fin pb.dim, Polynomial.C (resP (coeffF j)) * Polynomial.X ^ j.val :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hf0)
      have hpoly0 : (∑ j : Fin pb.dim, Polynomial.C (resP (coeffF j)) * Polynomial.X ^ j.val) = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd hne
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle
        have hlt : (∑ j : Fin pb.dim, Polynomial.C (resP (coeffF j)) * Polynomial.X ^ j.val).natDegree < q := by
          have hle' : (∑ j : Fin pb.dim, Polynomial.C (resP (coeffF j)) * Polynomial.X ^ j.val).natDegree ≤ q - 1 :=
            Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
              (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (hpb_dim ▸ j.isLt))
          have := hp.pos; omega
        omega
      rw [hf_eq]
      refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem gK' ?_)
      rw [← hresP_zero]
      have hc0 := congrArg (fun p0 : Polynomial E => p0.coeff j.val) hpoly0
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc0
      rw [Finset.sum_eq_single j] at hc0
      · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self] using hc0
      · intro j' _ hj'
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Fin.val_ne_of_ne hj'.symm), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    · exact hφ_P f
  -- Core claim: NO `s ∈ GeoJets \ ZP` can satisfy `s * z^k ∈ P.map genToGeo` for `k < q`!
  have hnot_kill : ∀ (k : ℕ), k < q → ∀ s : GeoJets, s * z ^ k ∈ P.map genToGeo → s ∈ ZP := by
    intro k hk s hsz
    let B := Module.Basis.ofVectorSpace K' GeoField
    let projK' (α : Module.Basis.ofVectorSpaceIndex K' GeoField) (f : GeoJets) : MvPolynomial (Fin 4) K' :=
      ∑ m ∈ f.support, MvPolynomial.monomial m (B.repr (f.coeff m) α)
    have hproj_coeff (α) (f : GeoJets) (m : Fin 4 →₀ ℕ) : (projK' α f).coeff m = B.repr (f.coeff m) α := by
      simp only [projK', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
        MvPolynomial.mem_support_iff, ite_not]
      split_ifs with h0
      · rw [h0, LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply]
      · rfl
    have hproj_add (α) (f g : GeoJets) : projK' α (f + g) = projK' α f + projK' α g := by
      apply MvPolynomial.ext; intro m
      rw [MvPolynomial.coeff_add, hproj_coeff, hproj_coeff, hproj_coeff, MvPolynomial.coeff_add,
        LinearEquiv.map_add, Finsupp.coe_add, Pi.add_apply]
    have hproj_mul_left (α) (c : MvPolynomial (Fin 4) K') (f : GeoJets) :
        projK' α (iK' c * f) = c * projK' α f := by
      apply MvPolynomial.ext; intro m
      rw [hproj_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      change (B.repr.toLinearMap (∑ uv ∈ Finset.antidiagonal m, (iK' c).coeff uv.1 * f.coeff uv.2)) α = _
      rw [map_sum]
      have hfs : ∀ (S : Finset ((Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ)))
          (g : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) → (Module.Basis.ofVectorSpaceIndex K' GeoField →₀ K')),
          (∑ x ∈ S, g x) α = ∑ x ∈ S, g x α := by
        intro S g; induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => simp [Finset.sum_insert ha, ih]
      rw [hfs]
      refine Finset.sum_congr rfl fun uv _ => ?_
      change B.repr ((MvPolynomial.map (algebraMap K' GeoField) c).coeff uv.1 * f.coeff uv.2) α = _
      rw [MvPolynomial.coeff_map, hproj_coeff,
        show algebraMap K' GeoField (c.coeff uv.1) * f.coeff uv.2 = (c.coeff uv.1) • f.coeff uv.2 from rfl,
        LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hproj_map (α) : ∀ f ∈ P.map genToGeo, projK' α f ∈ P.map gK' := by
      intro f hf
      rw [Ideal.map, Submodule.mem_span_set] at hf
      obtain ⟨c, hc_supp, rfl⟩ := hf
      have hsum_proj : ∀ (S : Finset GeoJets) (g : GeoJets → GeoJets),
          projK' α (∑ x ∈ S, g x) = ∑ x ∈ S, projK' α (g x) := by
        intro S g; induction S using Finset.induction_on with
        | empty =>
          apply MvPolynomial.ext; intro m
          rw [Finset.sum_empty, Finset.sum_empty, hproj_coeff]
          change (B.repr ((0 : GeoJets).coeff m)) α = (0 : MvPolynomial (Fin 4) K').coeff m
          rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finsupp.zero_apply,
            LinearEquiv.map_zero]
          rfl
        | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hproj_add, ih]
      change projK' α (∑ x ∈ c.support, c x * x) ∈ P.map gK'
      rw [hsum_proj]
      refine Ideal.sum_mem _ fun x hx => ?_
      obtain ⟨p, hpP, rfl⟩ := hc_supp (Finset.mem_coe.mpr hx)
      rw [mul_comm, show genToGeo p = iK' (gK' p) from (RingHom.congr_fun hcomp_K' p).symm,
        hproj_mul_left]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem gK' hpP)
    have hpow_mem (α) : (projK' α s) ^ q ∈ P.map gK' := by
      have h1 : projK' α s * zK' ^ k ∈ P.map gK' := by
        have := hproj_map α (s * z ^ k) hsz
        rwa [mul_comm s, ← hz_eq, ← map_pow, hproj_mul_left, mul_comm] at this
      have hφ0 := hφ_P _ h1
      rw [map_mul, map_pow] at hφ0
      have hφz : φ zK' = -(cQ (resP b.1)) * mkQ (Polynomial.X - Polynomial.C u0) := by
        have h1z : φ zK' = φ (gK' a) - φ (MvPolynomial.C yK') * φ (gK' b.1) := by
          simp only [zK', map_sub, map_mul]
        rw [h1z, hφ_gK', hφ_gK']
        have hyK : φ (MvPolynomial.C yK') = mkQ Polynomial.X := by
          dsimp only [φ]
          rw [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          exact pb.lift_gen _ _
        rw [hyK, ← hu_mul]
        change mkQ (Polynomial.C (u0 * resP b.1)) - mkQ Polynomial.X * mkQ (Polynomial.C (resP b.1)) =
          -(mkQ (Polynomial.C (resP b.1))) * mkQ (Polynomial.X - Polynomial.C u0)
        rw [map_mul, map_mul, map_sub]; ring
      rw [hφz, mul_pow] at hφ0
      obtain ⟨qE, hqE⟩ := Ideal.Quotient.mk_surjective (φ (projK' α s))
      rw [← hqE] at hφ0
      have hdvd_prod : (Polynomial.X - Polynomial.C u0) ^ q ∣
          qE * (Polynomial.C (-(resP b.1)) ^ k * (Polynomial.X - Polynomial.C u0) ^ k) := by
        apply Ideal.mem_span_singleton.mp
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        simpa only [map_mul, map_pow, map_neg, cQ, RingHom.comp_apply, mkQ] using hφ0
      have hdvd_lin : (Polynomial.X - Polynomial.C u0) ∣ qE := by
        have hpk : (Polynomial.X - Polynomial.C u0) ^ (q - k) * (Polynomial.X - Polynomial.C u0) ^ k ∣
            qE * Polynomial.C (-(resP b.1)) ^ k * (Polynomial.X - Polynomial.C u0) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk.le, mul_assoc]; exact hdvd_prod
        have hdvd1 : (Polynomial.X - Polynomial.C u0) ^ (q - k) ∣ qE * Polynomial.C (-(resP b.1)) ^ k :=
          (mul_dvd_mul_iff_right (pow_ne_zero k (Polynomial.X_sub_C_ne_zero u0))).mp hpk
        have hdvd2 : (Polynomial.X - Polynomial.C u0) ∣ qE * Polynomial.C (-(resP b.1)) ^ k :=
          (dvd_pow_self _ (by omega : q - k ≠ 0)).trans hdvd1
        have hunit : IsUnit (Polynomial.C (-(resP b.1)) ^ k) :=
          ((Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hbE))).pow k)
        exact (hunit.dvd_mul_right).mp hdvd2
      rw [← hφ_ker_iff, map_pow, ← hqE, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd hdvd_lin q))
    let S : Finset (Module.Basis.ofVectorSpaceIndex K' GeoField) :=
      s.support.biUnion fun m => (B.repr (s.coeff m)).support
    have hs_eq : s = ∑ α ∈ S, MvPolynomial.C (B α) * iK' (projK' α s) := by
      apply MvPolynomial.ext; intro m
      rw [MvPolynomial.coeff_sum]
      have h1 : ∀ α, (MvPolynomial.C (B α) * iK' (projK' α s)).coeff m =
          (B.repr (s.coeff m) α) • (B α) := by
        intro α
        rw [MvPolynomial.coeff_C_mul]
        change B α * (MvPolynomial.map (algebraMap K' GeoField) (projK' α s)).coeff m = _
        rw [MvPolynomial.coeff_map, hproj_coeff, mul_comm, Algebra.smul_def]
      simp_rw [h1]
      have hsub : (B.repr (s.coeff m)).support ⊆ S := by
        intro α hα
        have hm : m ∈ s.support := by
          by_contra hm0
          have hc0 : s.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm0
          rw [hc0, LinearEquiv.map_zero, Finsupp.support_zero] at hα; exact Finset.notMem_empty _ hα
        exact Finset.mem_biUnion.mpr ⟨m, hm, hα⟩
      rw [← Finset.sum_subset hsub (fun α _ hα => by
        rw [Finsupp.notMem_support_iff.mp hα, zero_smul])]
      have htot := B.linearCombination_repr (s.coeff m)
      rw [Finsupp.linearCombination_apply] at htot
      exact htot.symm
    have hsp : s ^ q ∈ P.map genToGeo := by
      rw [hs_eq, sum_pow_char_finset]
      refine Ideal.sum_mem _ fun α _ => ?_
      rw [mul_pow, ← map_pow]
      refine Ideal.mul_mem_left _ _ ?_
      have h2 : iK' ((projK' α s) ^ q) ∈ (P.map gK').map iK' := Ideal.mem_map_of_mem iK' (hpow_mem α)
      rw [Ideal.map_map, hcomp_K', map_pow] at h2
      exact h2
    exact hZ.mem_of_pow_mem q (Ideal.map_comap_le hsp)
  let LocZ := Localization.AtPrime ZP
  let JZ : Ideal LocZ := (P.map genToGeo).map (algebraMap GeoJets LocZ)
  let QZ := LocZ ⧸ JZ
  let mkZ : LocZ →+* QZ := Ideal.Quotient.mk JZ
  let zZ : LocZ := algebraMap GeoJets LocZ z
  let chain : Fin (q + 1) → Ideal LocZ := fun i =>
    JZ ⊔ Ideal.span {zZ ^ (q - i.val)}
  have hstrict : StrictMono chain := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    have hle : chain i.castSucc ≤ chain i.succ := by
      refine sup_le le_sup_left ?_
      rw [Ideal.span_singleton_le_iff_mem]
      have hpow : q - i.val = (q - (i.val + 1)) + 1 := by omega
      rw [show (i.castSucc : ℕ) = i.val from rfl, hpow, pow_succ]
      exact Ideal.mem_sup_right (Ideal.mul_mem_right zZ _ (Ideal.subset_span rfl))
    refine lt_of_le_of_ne hle fun heq => ?_
    have hmem : zZ ^ (q - (i.val + 1)) ∈ chain i.castSucc :=
      heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)
    obtain ⟨j, hj, y, hy, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨rL, rfl⟩ := Ideal.mem_span_singleton.mp hy
    have hpow : q - i.val = (q - (i.val + 1)) + 1 := by omega
    rw [show (i.castSucc : ℕ) = i.val from rfl, hpow, pow_succ] at hsum
    have hzk : zZ ^ (q - (i.val + 1)) ∈ JZ := by
      have h1 : zZ ^ (q - (i.val + 1)) * (1 - zZ * rL) ∈ JZ := by
        have heq1 : zZ ^ (q - (i.val + 1)) * (1 - zZ * rL) = j := by linear_combination -hsum
        rwa [heq1]
      have hunit : IsUnit (1 - zZ * rL) := by
        have hzM : zZ ∈ IsLocalRing.maximalIdeal LocZ :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff LocZ ZP z).mpr hzZ
        have hzrM : zZ * rL ∈ IsLocalRing.maximalIdeal LocZ := Ideal.mul_mem_right rL _ hzM
        refine IsLocalRing.notMem_maximalIdeal.mp fun h1sub => ?_
        have h1mem : (1 : LocZ) ∈ IsLocalRing.maximalIdeal LocZ := by
          have hadd1 := Ideal.add_mem _ h1sub hzrM; simp at hadd1
        exact (IsLocalRing.maximalIdeal.isMaximal LocZ).ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)
      obtain ⟨uL, huL⟩ := hunit
      have h2 := Ideal.mul_mem_right ((uL⁻¹ : LocZˣ) : LocZ) _ h1
      rwa [mul_assoc, ← huL, Units.mul_inv, mul_one] at h2
    rcases (IsLocalization.mem_map_algebraMap_iff ZP.primeCompl LocZ).mp hzk with ⟨⟨⟨f, hf⟩, s⟩, hfs⟩
    have hmul_eq : algebraMap GeoJets LocZ (s.1 * z ^ (q - (i.val + 1))) = algebraMap GeoJets LocZ f := by
      rw [map_mul, map_pow]
      change algebraMap GeoJets LocZ s.1 * zZ ^ (q - (i.val + 1)) = algebraMap GeoJets LocZ f
      rw [mul_comm, ← hfs]
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists ZP.primeCompl LocZ).mp hmul_eq
    have hst_not : t.1 * s.1 ∉ ZP := fun h =>
      (hZ.mem_or_mem h).elim t.2 s.2
    have hmem_ts : (t.1 * s.1) * z ^ (q - (i.val + 1)) ∈ P.map genToGeo := by
      rw [mul_assoc, ht]; exact Ideal.mul_mem_left _ _ hf
    exact hst_not (hnot_kill (q - (i.val + 1)) (by omega) (t.1 * s.1) hmem_ts)
  have hseries : (q : ℕ∞) ≤ Module.length LocZ QZ := by
    rw [Module.length_quotient]
    let rs : LTSeries (Ideal LocZ) :=
      { length := q, toFun := chain, step := fun i => hstrict i.castSucc_lt_succ }
    have hhead : JZ ≤ rs.head := le_sup_left
    exact Order.length_le_coheight (x := JZ) hhead
  exact not_lt_of_ge hseries hlen

/-- Key 7-line Frobenius + `K'`-basis lemma: if `cycleLength (P.map genToGeo) ZP < K1.p`,
    then `xGen` is NOT a `K1.p`-th power in `ResidueField (Localization.AtPrime P)`! -/
theorem xGen_not_pPow_of_length_lt_p {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (hlen : K1_13_6.cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZ < (K1.p : ℕ∞)) :
    let P := ZP.comap genToGeo
    letI : P.IsPrime := Ideal.comap_isPrime genToGeo ZP
    ∀ u : IsLocalRing.ResidueField (Localization.AtPrime P),
      u ^ K1.p ≠ algebraMap GenericField _ xGen := by
  letI : (ZP.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo ZP
  exact xGen_not_pPow_of_length_lt_p_aux (q := K1.p) hZ hlen

/-- `q`-th root in the algebraically closed field `Geom`. -/
private def rootPGeom {q : ℕ} [Fact q.Prime] (a : Geom) : Geom :=
  Classical.choose <| IsAlgClosed.exists_root (Polynomial.X ^ q - Polynomial.C a : Polynomial Geom) <| by
    have hp : Nat.Prime q := Fact.out
    rw [Polynomial.degree_eq_natDegree (Polynomial.X_pow_sub_C_ne_zero hp.pos a),
      Polynomial.natDegree_X_pow_sub_C]
    exact_mod_cast hp.pos.ne'

private theorem rootPGeom_pow {q : ℕ} [Fact q.Prime] (a : Geom) : (rootPGeom (q := q) a) ^ q = a := by
  have hp : Nat.Prime q := Fact.out
  have h := Classical.choose_spec <| IsAlgClosed.exists_root (Polynomial.X ^ q - Polynomial.C a : Polynomial Geom) <| by
    rw [Polynomial.degree_eq_natDegree (Polynomial.X_pow_sub_C_ne_zero hp.pos a),
      Polynomial.natDegree_X_pow_sub_C]
    exact_mod_cast hp.pos.ne'
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at h
  exact h

/-- Clear denominators of any `f : MvPolynomial (Fin n) GenericField` to `MvPolynomial (Fin n) (Polynomial Geom)`. -/
private theorem clear_denom_mv {n : ℕ} (f : MvPolynomial (Fin n) GenericField) :
    ∃ (c : Polynomial Geom) (F : MvPolynomial (Fin n) (Polynomial Geom)),
      c ≠ 0 ∧ MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) F =
        MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * f := by
  classical
  have hsupp : ∀ (S : Finset (Fin n →₀ ℕ)) (g : MvPolynomial (Fin n) GenericField),
      g.support ⊆ S → ∃ (c : Polynomial Geom) (F : MvPolynomial (Fin n) (Polynomial Geom)),
        c ≠ 0 ∧ MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) F =
          MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * g := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro g hg
      have hg0 : g = 0 := MvPolynomial.support_eq_empty.mp (Finset.subset_empty.mp hg)
      exact ⟨1, 0, one_ne_zero, by simp [hg0]⟩
    | insert m S hm ih =>
      intro g hg
      let g' := g - MvPolynomial.monomial m (g.coeff m)
      have hg' : g'.support ⊆ S := by
        intro u hu
        have hsub : g'.support ⊆ g.support ∪ (MvPolynomial.monomial m (g.coeff m)).support :=
          MvPolynomial.support_sub (Fin n) g (MvPolynomial.monomial m (g.coeff m))
        have hu1 := Finset.mem_insert.mp (hg (by
          rcases Finset.mem_union.mp (hsub hu) with h1 | h2
          · exact h1
          · rw [MvPolynomial.mem_support_iff] at h2
            have : u = m := by by_contra hne; apply h2; rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)]
            subst this
            exfalso; apply (MvPolynomial.mem_support_iff.mp hu); simp [g']))
        rcases hu1 with rfl | hS
        · exfalso; apply (MvPolynomial.mem_support_iff.mp hu); simp [g']
        · exact hS
      obtain ⟨c₁, F₁, hc₁, hF₁⟩ := ih g' hg'
      obtain ⟨⟨num, den⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (g.coeff m)
      have hden0 : (den : Polynomial Geom) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den.2
      refine ⟨c₁ * den.1, MvPolynomial.C den.1 * F₁ + MvPolynomial.C c₁ * MvPolynomial.monomial m num,
        mul_ne_zero hc₁ hden0, ?_⟩
      rw [map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_monomial, hF₁]
      have hden_spec : algebraMap (Polynomial Geom) GenericField den.1 * g.coeff m =
          algebraMap (Polynomial Geom) GenericField num := by
        rw [← hmk, IsLocalization.mk'_spec']
      have hterm : MvPolynomial.C (algebraMap (Polynomial Geom) GenericField (c₁ * den.1)) *
          MvPolynomial.monomial m (g.coeff m) =
          MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c₁) *
          MvPolynomial.monomial m (algebraMap (Polynomial Geom) GenericField num) := by
        rw [map_mul, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_assoc, hden_spec]
      have hsplit : g = g' + MvPolynomial.monomial m (g.coeff m) := by simp [g']
      conv_rhs => rw [hsplit, mul_add]
      rw [hterm, map_mul, map_mul]
      ring
  exact hsupp f.support f Finset.Subset.rfl

/-- Abstract characteristic-`q` `exists_pderiv_not_mem_of_minDeg` (keeps `q` opaque to the kernel!). -/
private theorem exists_pderiv_not_mem_of_minDeg {q : ℕ} [Fact q.Prime] [CharP Geom q]
    {n : ℕ} {E : Type*} [Field E] [Algebra GenericField E]
    (hnp : ∀ u : E, u ^ q ≠ algebraMap GenericField E xGen)
    (Q : Ideal (MvPolynomial (Fin n) GenericField)) [Q.IsPrime]
    (ev : MvPolynomial (Fin n) GenericField →ₐ[GenericField] E)
    (hker : ∀ g, ev g = 0 ↔ g ∈ Q)
    {f : MvPolynomial (Fin n) GenericField} (hf0 : f ≠ 0) (hfQ : f ∈ Q)
    (hmin : ∀ g ∈ Q, g ≠ 0 → f.totalDegree ≤ g.totalDegree) :
    ∃ i : Fin n, MvPolynomial.pderiv i f ∉ Q := by
  classical
  haveI : CharP GenericField q := charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial Geom) GenericField) q
  haveI : CharP E q := charP_of_injective_algebraMap (algebraMap GenericField E).injective q
  have hp : Nat.Prime q := Fact.out
  have hf_deg_pos : 0 < f.totalDegree := by
    by_contra h0
    have hd0 : f.totalDegree = 0 := by omega
    have hfC : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    have hc0 : f.coeff 0 ≠ 0 := fun h => hf0 (by rw [hfC, h, map_zero])
    exact (‹Q.IsPrime›).ne_top (Ideal.eq_top_of_isUnit_mem Q (hfC ▸ hfQ)
      ((isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C))
  by_contra hall; push_neg at hall
  have hpd0 : ∀ i : Fin n, MvPolynomial.pderiv i f = 0 := by
    intro i
    by_contra hne
    have hlt : (MvPolynomial.pderiv i f).totalDegree < f.totalDegree := by
      rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hf_deg_pos]
      intro m hm
      have hm' : m + Finsupp.single i 1 ∈ f.support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
        rw [MvPolynomial.mem_support_iff]; intro hc; exact hm (by rw [hc, zero_mul])
      have hle : (m + Finsupp.single i 1).sum (fun _ c => c) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm'
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
      omega
    exact not_lt_of_ge (hmin _ (hall i) hne) hlt
  obtain ⟨c, F, hc0, hF_eq⟩ := clear_denom_mv f
  have hF0 : F ≠ 0 := by
    intro h0; rw [h0, map_zero] at hF_eq
    have hc_ne : MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) ≠ (0 : MvPolynomial (Fin n) GenericField) :=
      fun h => hc0 (IsFractionRing.injective (Polynomial Geom) GenericField ((MvPolynomial.C_eq_zero.mp h).trans (map_zero _).symm))
    exact mul_ne_zero hc_ne hf0 hF_eq.symm
  have hF_deg : F.totalDegree = f.totalDegree := by
    have h1 : (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) F).totalDegree = F.totalDegree := by
      simp only [MvPolynomial.totalDegree,
        MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)]
    have hc_ne_g : algebraMap (Polynomial Geom) GenericField c ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ GenericField)).mpr hc0
    have h2 : (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * f).totalDegree = f.totalDegree := by
      have hsupp_eq : (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * f).support = f.support := by
        ext m; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, hc_ne_g]
      simp only [MvPolynomial.totalDegree, hsupp_eq]
    rw [← h1, hF_eq, h2]
  have hF_div : ∀ m ∈ F.support, ∀ i : Fin n, q ∣ m i := by
    intro m hm i
    by_cases hmi : m i = 0
    · simp [hmi]
    · have hpdF : MvPolynomial.pderiv i F = 0 := by
        apply MvPolynomial.map_injective (algebraMap (Polynomial Geom) GenericField)
          (IsFractionRing.injective _ GenericField)
        rw [map_zero, ← MvPolynomial.pderiv_map, hF_eq, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero,
          add_zero, hpd0 i, smul_zero]
      have hc := congrArg (fun g => g.coeff (m - Finsupp.single i 1)) hpdF
      simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hc
      have hadd : (m - Finsupp.single i 1 : Fin n →₀ ℕ) + Finsupp.single i 1 = m := by
        ext j; by_cases hj : j = i
        · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hj)]; omega
      rw [hadd] at hc
      have hcoeff0 : ((m i : ℕ) : Polynomial Geom) = 0 := by
        have hmi' : (m - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 = m i := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        rw [← Nat.cast_add_one, hmi'] at hc
        exact (mul_eq_zero.mp hc).resolve_left (MvPolynomial.mem_support_iff.mp hm)
      exact (CharP.cast_eq_zero_iff (Polynomial Geom) q (m i)).mp hcoeff0
  let polySlice (r : ℕ) (p0 : Polynomial Geom) : Polynomial Geom :=
    ∑ k ∈ p0.support.filter (fun k => k % q = r), Polynomial.monomial (k / q) (rootPGeom (q := q) (p0.coeff k))
  have hpolySlice_sum (p0 : Polynomial Geom) :
      ∑ r ∈ Finset.range q, Polynomial.X ^ r * (polySlice r p0) ^ q = p0 := by
    have hpow (r : ℕ) : (polySlice r p0) ^ q =
        ∑ k ∈ p0.support.filter (fun k => k % q = r), Polynomial.monomial (k / q * q) (p0.coeff k) := by
      dsimp only [polySlice]
      rw [sum_pow_char_finset]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.monomial_pow, rootPGeom_pow]
    simp_rw [hpow, Finset.mul_sum]
    have hterm (r k : ℕ) (hk : k % q = r) :
        Polynomial.X ^ r * Polynomial.monomial (k / q * q) (p0.coeff k) = Polynomial.monomial k (p0.coeff k) := by
      rw [Polynomial.X_pow_eq_monomial, Polynomial.monomial_mul_monomial, one_mul]
      have hdm : r + k / q * q = k := by
        have h1 := Nat.div_add_mod k q
        rw [hk, mul_comm q (k / q)] at h1; omega
      rw [hdm]
    have hcongr : ∑ r ∈ Finset.range q, ∑ k ∈ p0.support.filter (fun k => k % q = r),
        Polynomial.X ^ r * Polynomial.monomial (k / q * q) (p0.coeff k) =
        ∑ r ∈ Finset.range q, ∑ k ∈ p0.support.filter (fun k => k % q = r),
          Polynomial.monomial k (p0.coeff k) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k hk =>
        hterm r k (Finset.mem_filter.mp hk).2
    rw [hcongr]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun k => k % q) (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hp.pos))]
    exact p0.as_sum_support.symm
  let A (r : ℕ) : MvPolynomial (Fin n) (Polynomial Geom) :=
    ∑ m ∈ F.support, MvPolynomial.monomial (m.mapRange (· / q) (Nat.zero_div _)) (polySlice r (F.coeff m))
  have hF_split : ∑ r ∈ Finset.range q, MvPolynomial.C (Polynomial.X ^ r) * (A r) ^ q = F := by
    have hApow (r : ℕ) : (A r) ^ q =
        ∑ m ∈ F.support, MvPolynomial.monomial m ((polySlice r (F.coeff m)) ^ q) := by
      dsimp only [A]
      rw [sum_pow_char_finset]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.monomial_pow]
      have hm_eq : q • m.mapRange (· / q) (Nat.zero_div _) = m := by
        ext j; change q * (m j / q) = m j; exact Nat.mul_div_cancel' (hF_div m hm j)
      rw [hm_eq]
    simp_rw [hApow, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [MvPolynomial.C_mul_monomial]
    have hms : (∑ r ∈ Finset.range q, MvPolynomial.monomial m (Polynomial.X ^ r * polySlice r (F.coeff m) ^ q)) =
        MvPolynomial.monomial m (∑ r ∈ Finset.range q, Polynomial.X ^ r * polySlice r (F.coeff m) ^ q) :=
      (map_sum (MvPolynomial.monomial m) _ _).symm
    rw [hms, hpolySlice_sum]
  let aE (r : ℕ) : E := ev (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (A r))
  have hsumE : ∑ r ∈ Finset.range q, (algebraMap GenericField E xGen) ^ r * (aE r) ^ q = 0 := by
    have h1 : ev (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) F) = 0 := by
      rw [hF_eq, map_mul, (hker f).mpr hfQ, mul_zero]
    rw [← hF_split, map_sum, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, MvPolynomial.map_C]
    have hX : ev (MvPolynomial.C ((algebraMap (Polynomial Geom) GenericField) (Polynomial.X ^ r))) =
        (algebraMap GenericField E xGen) ^ r := by
      rw [map_pow, map_pow, map_pow]; congr 1; exact ev.commutes xGen
    rw [hX, map_pow, map_pow]
  let Ep : Subfield E := (frobenius E q).fieldRange
  haveI : CharP Ep q := (RingHom.charP_iff_charP Ep.subtype q).mpr inferInstance
  let xE : E := algebraMap GenericField E xGen
  let xEp : Ep := ⟨xE ^ q, ⟨xE, rfl⟩⟩
  have hxEp_not : ∀ u : Ep, u ^ q ≠ xEp := by
    rintro ⟨_, ⟨v, rfl⟩⟩ hu
    have h1 : (v ^ q) ^ q = xE ^ q := congrArg Subtype.val hu
    exact hnp v (frobenius_inj E q h1)
  have hirr_Ep : Irreducible (Polynomial.X ^ q - Polynomial.C xEp : Polynomial Ep) :=
    xPow_sub_C_irreducible (q := q) hxEp_not
  let qEp : Polynomial Ep := ∑ r ∈ Finset.range q, Polynomial.monomial r ⟨(aE r) ^ q, ⟨aE r, rfl⟩⟩
  have hqEp_eval : Polynomial.aeval xE qEp = 0 := by
    dsimp only [qEp]
    rw [map_sum]
    refine (Finset.sum_congr rfl fun r _ => ?_).trans hsumE
    rw [Polynomial.aeval_monomial, mul_comm]; rfl
  have hqEp_zero : qEp = 0 := by
    by_contra hne
    have hmp : minpoly Ep xE = Polynomial.X ^ q - Polynomial.C xEp := by
      have hmon : (Polynomial.X ^ q - Polynomial.C xEp : Polynomial Ep).Monic :=
        Polynomial.monic_X_pow_sub (Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.pos))
      have haev : Polynomial.aeval xE (Polynomial.X ^ q - Polynomial.C xEp) = 0 := by
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        exact sub_self (xE ^ q)
      exact (minpoly.eq_of_irreducible_of_monic hirr_Ep haev hmon).symm
    have hdvd : minpoly Ep xE ∣ qEp := minpoly.dvd Ep xE hqEp_eval
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [hmp, Polynomial.natDegree_X_pow_sub_C] at hle
    have hlt : qEp.natDegree < q := by
      dsimp only [qEp]
      have hle' : (∑ r ∈ Finset.range q,
          Polynomial.monomial r (⟨(aE r) ^ q, ⟨aE r, rfl⟩⟩ : Ep)).natDegree ≤ q - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr =>
          (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hr))
      have := hp.pos; omega
    omega
  have hex_r : ∃ r ∈ Finset.range q, A r ≠ 0 := by
    by_contra hall0; push_neg at hall0
    apply hF0; rw [← hF_split]
    exact Finset.sum_eq_zero fun r hr => by rw [hall0 r hr, zero_pow hp.ne_zero, mul_zero]
  obtain ⟨r, hr, hAr0⟩ := hex_r
  have haE0 : aE r = 0 := by
    have hc0 := congrArg (fun g : Polynomial Ep => g.coeff r) hqEp_zero
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc0
    rw [Finset.sum_eq_single r] at hc0
    · rw [Polynomial.coeff_monomial] at hc0
      have h1 : (if r = r then (⟨(aE r) ^ q, ⟨aE r, rfl⟩⟩ : Ep) else 0) = 0 := by
        simpa [Finsupp.single_apply] using hc0
      rw [if_pos rfl] at h1
      have hpow0 : (aE r) ^ q = 0 := congrArg Subtype.val h1
      exact eq_zero_of_pow_eq_zero hpow0
    · intro r' _ hr'
      rw [Polynomial.coeff_monomial]; simp [Finsupp.single_apply, hr']
    · intro hnot; exact absurd hr hnot
  have hAr_inQ : MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (A r) ∈ Q :=
    (hker _).mp haE0
  have hAr_ne : MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (A r) ≠ 0 :=
    fun h => hAr0 (MvPolynomial.map_injective _ (IsFractionRing.injective _ GenericField) (h.trans (map_zero _).symm))
  have hAr_deg : (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (A r)).totalDegree < f.totalDegree := by
    have hmap_td : (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (A r)).totalDegree = (A r).totalDegree := by
      simp only [MvPolynomial.totalDegree,
        MvPolynomial.support_map_of_injective _ (IsFractionRing.injective _ GenericField)]
    rw [hmap_td, ← hF_deg]
    rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (hF_deg ▸ hf_deg_pos)]
    intro u hu
    have hex_m : ∃ m ∈ F.support, m.mapRange (· / q) (Nat.zero_div _) = u := by
      by_contra hno; push_neg at hno
      apply MvPolynomial.mem_support_iff.mp hu
      dsimp only [A]; rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun m hm => by rw [MvPolynomial.coeff_monomial, if_neg (hno m hm)]
    obtain ⟨m, hmF, rfl⟩ := hex_m
    have hm_le : m.sum (fun _ a => a) ≤ F.totalDegree := MvPolynomial.le_totalDegree hmF
    have hsum_eq : (m.mapRange (· / q) (Nat.zero_div _)).sum (fun _ a => a) * q = m.sum (fun _ a => a) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finsupp.mapRange_apply]
      exact Nat.div_mul_cancel (hF_div m hmF i)
    have hp2 : 2 ≤ q := hp.two_le
    have hFpos : 0 < F.totalDegree := hF_deg ▸ hf_deg_pos
    have hmul_le : (m.mapRange (· / q) (Nat.zero_div _)).sum (fun _ a => a) * 2 ≤
        (m.mapRange (· / q) (Nat.zero_div _)).sum (fun _ a => a) * q := Nat.mul_le_mul_left _ hp2
    omega
  exact not_lt_of_ge (hmin _ hAr_inQ hAr_ne) hAr_deg

/-- Local Hasse vanishing lemma (cloned from `Jet4_HasseOrder.local_mem_pow_of_hasse` for any `[Algebra.FormallySmooth k (ResidueField A)]`). -/
private theorem local_mem_pow_of_hasse_gen {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    {n : ℕ} (loc : MvPolynomial (Fin n) k →ₐ[k] A) (F : MvPolynomial (Fin n) k) (d : ℕ)
    (h : ∀ α : Fin n →₀ ℕ, multiOrder α < d → loc (hasseDeriv α F) ∈ IsLocalRing.maximalIdeal A) :
    loc F ∈ IsLocalRing.maximalIdeal A ^ d := by
  classical
  by_cases hd : d = 0
  · simp [hd, Ideal.one_eq_top]
  let m := IsLocalRing.maximalIdeal A
  have hm : m ^ d ≤ m := Ideal.pow_le_self hd
  let ρ : (A ⧸ m ^ d) →ₐ[k] IsLocalRing.ResidueField A := Ideal.Quotient.factorₐ k hm
  have hρ : Function.Surjective ρ := Ideal.Quotient.factor_surjective hm
  have hJ : RingHom.ker ρ.toRingHom ^ d = ⊥ := by
    change (RingHom.ker (Ideal.Quotient.factor hm)) ^ d = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
  let φ := (Ideal.Quotient.mkₐ k (m ^ d)).comp loc
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  let J := RingHom.ker ρ.toRingHom
  have hnil : IsNilpotent J := ⟨d, hJ⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k (IsLocalRing.ResidueField A)) ρ hρ hnil
  have hs (x : IsLocalRing.ResidueField A) : ρ (s x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k _) ρ hρ hnil x
  let r := ρ.comp φ
  let t (i : Fin n) : A ⧸ m ^ d := φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))
  have ht (i : Fin n) : t i ∈ J := by
    change ρ (φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))) = 0
    rw [map_sub, hs]
    exact sub_self (r (MvPolynomial.X i))
  let ev : MvPolynomial (Fin n) (MvPolynomial (Fin n) k) →+* A ⧸ m ^ d :=
    MvPolynomial.eval₂Hom (s.toRingHom.comp r.toRingHom) t
  have heval : ev.comp (Koala6978.Jet4.AlgGeo.taylorAlgHom n k).toRingHom = φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ev (Koala6978.Jet4.AlgGeo.taylorAlgHom n k (MvPolynomial.C c)) = φ (MvPolynomial.C c)
      have htc : Koala6978.Jet4.AlgGeo.taylorAlgHom n k (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
        simp [Koala6978.Jet4.AlgGeo.taylorAlgHom]
      rw [htc]
      simp only [ev, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, r.commutes, s.commutes, φ.commutes]
    · intro i; simp [ev, Koala6978.Jet4.AlgGeo.taylorAlgHom, t]
  have hzero : ev (Koala6978.Jet4.AlgGeo.taylorAlgHom n k F) = 0 := by
    conv_lhs => rw [MvPolynomial.as_sum (Koala6978.Jet4.AlgGeo.taylorAlgHom n k F), map_sum]
    apply Finset.sum_eq_zero
    intro α _
    have he : ev (MvPolynomial.monomial α ((Koala6978.Jet4.AlgGeo.taylorAlgHom n k F).coeff α)) =
        s (r ((Koala6978.Jet4.AlgGeo.taylorAlgHom n k F).coeff α)) * (α.prod fun i c => t i ^ c) :=
      MvPolynomial.eval₂Hom_monomial _ _ _ _
    rw [he]
    by_cases hα : multiOrder α < d
    · have hr : r (hasseDeriv α F) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h α hα)
      rw [taylorAlgHom_apply_coeff, hr, map_zero, zero_mul]
    · have hprod0 : (α.prod fun i c => t i ^ c) = 0 := by
        apply Ideal.mem_bot.mp
        rw [← hJ]
        apply Ideal.pow_le_pow_right (le_of_not_gt hα)
        have hp := Ideal.prod_mem_prod (s := α.support)
          (I := fun i => J ^ α i) (x := fun i => t i ^ α i)
          (fun i _ => Ideal.pow_mem_pow (ht i) (α i))
        rwa [Finset.prod_pow_eq_pow_sum] at hp
      rw [hprod0, mul_zero]
  exact (RingHom.congr_fun heval F).symm.trans hzero

/-- Clear denominators of a univariate polynomial over `FractionRing R`. -/
private lemma clear_denom_poly {R : Type*} [CommRing R] [IsDomain R]
    (p : Polynomial (FractionRing R)) :
    ∃ (d : R), d ≠ 0 ∧ ∃ q : Polynomial R,
      q.map (algebraMap R (FractionRing R)) = Polynomial.C (algebraMap R (FractionRing R) d) * p := by
  classical
  let ι := algebraMap R (FractionRing R)
  have hex : ∀ n : ℕ, ∃ a b : R, b ≠ 0 ∧ ι b * p.coeff n = ι a := fun n => by
    obtain ⟨⟨a, b, hb⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) (p.coeff n)
    exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, by rw [mul_comm]; exact h⟩
  choose num den hden0 hden_eq using hex
  let d : R := ∏ n ∈ p.support, den n
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hden0 n
  let q : Polynomial R := ∑ n ∈ p.support,
    Polynomial.monomial n ((∏ m ∈ p.support.erase n, den m) * num n)
  refine ⟨d, hd0, q, ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hn : n ∈ p.support
  · have hq_n : q.coeff n = (∏ m ∈ p.support.erase n, den m) * num n := by
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn; simp [hmn]
      · intro h; exact absurd hn h
    rw [hq_n, map_mul]
    have hd_split : d = (∏ m ∈ p.support.erase n, den m) * den n := by
      rw [mul_comm]; exact (Finset.mul_prod_erase p.support den hn).symm
    rw [hd_split, map_mul, mul_assoc, hden_eq n]
  · have hp0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    have hq0 : q.coeff n = 0 := by
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      exact Finset.sum_eq_zero fun m hm => Finsupp.single_eq_of_ne (fun (h : n = m) => hn (h ▸ hm))
    rw [hp0, hq0, map_zero, mul_zero]

/-- In `R[X]` (with `R` a domain), any prime ideal `Q` with `Q ∩ R = ⊥` has `Q.height ≤ 1`. -/
private lemma height_le_one_of_comap_C_eq_bot {R : Type*} [CommRing R] [IsDomain R]
    (Q : Ideal (Polynomial R)) [hQ : Q.IsPrime] (hQcomap : Q.comap Polynomial.C = ⊥) :
    Q.height ≤ 1 := by
  classical
  let K := FractionRing R
  let ι := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  let locR : Polynomial R →+* Polynomial K := Polynomial.mapRingHom ι
  have hloc_inj : Function.Injective locR := Polynomial.map_injective ι hι_inj
  suffices hno : ∀ I : Ideal (Polynomial R), I.IsPrime → I < Q → I = ⊥ by
    by_contra hgt
    have hlt1 : (1 : ℕ∞) < Q.height := lt_of_not_ge hgt
    rw [PrimeSpectrum.height_eq_orderHeight ⟨Q, hQ⟩, Order.height] at hlt1
    obtain ⟨s, hs⟩ := lt_iSup_iff.mp hlt1
    obtain ⟨hslast, hlen⟩ := lt_iSup_iff.mp hs
    have hlen2 : 2 ≤ s.length := by
      have h1 : (1 : ℕ) < s.length := by exact_mod_cast hlen
      omega
    let I := (s ⟨1, by omega⟩).asIdeal
    have hIprime : I.IsPrime := (s ⟨1, by omega⟩).isPrime
    have h0ltI : (s ⟨0, by omega⟩).asIdeal < I :=
      s.strictMono (show (⟨0, by omega⟩ : Fin (s.length + 1)) < ⟨1, by omega⟩ from by simp [Fin.lt_def])
    have hIltQ : I < Q := by
      have h1 : (⟨1, by omega⟩ : Fin (s.length + 1)) < Fin.last s.length := by
        simp [Fin.lt_def]; omega
      exact lt_of_lt_of_le (s.strictMono h1) hslast
    have hIbot := hno I hIprime hIltQ
    rw [hIbot] at h0ltI
    exact not_lt_bot h0ltI
  intro I hIprime hIlt
  by_contra hIne
  haveI : I.IsPrime := hIprime
  have hIcomap : I.comap Polynomial.C = ⊥ :=
    le_bot_iff.mp (hQcomap ▸ Ideal.comap_mono hIlt.le)
  have hex_I : ∃ d : ℕ, ∃ f : Polynomial R, f ∈ I ∧ f ≠ 0 ∧ f.natDegree = d := by
    obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne
    exact ⟨f.natDegree, f, hfI, hf0, rfl⟩
  obtain ⟨f, hfI, hf0, hfd⟩ := Nat.find_spec hex_I
  have hfmin : ∀ h ∈ I, h ≠ 0 → f.natDegree ≤ h.natDegree := fun h hhI hh0 =>
    hfd.symm ▸ Nat.find_min' hex_I ⟨h, hhI, hh0, rfl⟩
  have hf_deg_pos : 0 < f.natDegree := by
    by_contra h0; push_neg at h0
    have hC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0)
    have hcI : f.coeff 0 ∈ I.comap Polynomial.C := by rwa [Ideal.mem_comap, ← hC]
    have hc0 : f.coeff 0 = 0 := Ideal.mem_bot.mp (hIcomap ▸ hcI)
    exact hf0 (by rw [hC, hc0, map_zero])
  -- Pick `g ∈ Q \ I`!
  have hg_ex : ∃ g ∈ Q, g ∉ I := by
    by_contra hno; push_neg at hno
    exact hIlt.ne (le_antisymm hIlt.le hno)
  obtain ⟨g, hgQ, hgI⟩ := hg_ex
  -- `locR f` is nonzero and `d_gcd := EuclideanDomain.gcd (locR f) (locR g)` divides `locR f` in `K[X]`!
  have hlocf_ne : locR f ≠ 0 := fun h => hf0 (hloc_inj (h.trans (map_zero locR).symm))
  have hlocf_deg : (locR f).natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj f
  let d_gcd : Polynomial K := EuclideanDomain.gcd (locR f) (locR g)
  have hdvd_f : d_gcd ∣ locR f := EuclideanDomain.gcd_dvd_left _ _
  have hdvd_g : d_gcd ∣ locR g := EuclideanDomain.gcd_dvd_right _ _
  have hdgcd_ne : d_gcd ≠ 0 := fun h => hlocf_ne (zero_dvd_iff.mp (h ▸ hdvd_f))
  obtain ⟨q_K, hq_K⟩ := hdvd_f
  have hqK_ne : q_K ≠ 0 := fun h => hlocf_ne (by rw [hq_K, h, mul_zero])
  have hdeg_add : d_gcd.natDegree + q_K.natDegree = f.natDegree := by
    rw [← Polynomial.natDegree_mul hdgcd_ne hqK_ne, ← hq_K, hlocf_deg]
  by_cases hd0 : d_gcd.natDegree = 0
  · -- `d_gcd` is a nonzero constant in `K[X]` → Bézout gives `C d = a * f + b * g ∈ Q`!
    have hdC : d_gcd = Polynomial.C (d_gcd.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : d_gcd.coeff 0 ≠ 0 := fun h => hdgcd_ne (by rw [hdC, h, map_zero])
    let a_K := Polynomial.C (d_gcd.coeff 0)⁻¹ * EuclideanDomain.gcdA (locR f) (locR g)
    let b_K := Polynomial.C (d_gcd.coeff 0)⁻¹ * EuclideanDomain.gcdB (locR f) (locR g)
    have hbez : a_K * locR f + b_K * locR g = 1 := by
      have h1 := EuclideanDomain.gcd_eq_gcd_ab (locR f) (locR g)
      calc a_K * locR f + b_K * locR g
          = Polynomial.C (d_gcd.coeff 0)⁻¹ * (locR f * EuclideanDomain.gcdA (locR f) (locR g) +
              locR g * EuclideanDomain.gcdB (locR f) (locR g)) := by ring
        _ = Polynomial.C (d_gcd.coeff 0)⁻¹ * d_gcd := by rw [← h1]
        _ = Polynomial.C ((d_gcd.coeff 0)⁻¹ * d_gcd.coeff 0) := by
            conv_lhs => arg 2; rw [hdC]
            rw [← Polynomial.C_mul]
        _ = 1 := by rw [inv_mul_cancel₀ hc0, map_one]
    obtain ⟨d₁, hd₁0, a, ha⟩ := clear_denom_poly a_K
    obtain ⟨d₂, hd₂0, b, hb⟩ := clear_denom_poly b_K
    have hd12 : d₁ * d₂ ≠ 0 := mul_ne_zero hd₁0 hd₂0
    have heq_loc : locR (Polynomial.C d₂ * a * f + Polynomial.C d₁ * b * g) =
        locR (Polynomial.C (d₁ * d₂)) := by
      change (Polynomial.C d₂ * a * f + Polynomial.C d₁ * b * g).map ι = (Polynomial.C (d₁ * d₂)).map ι
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, ha, hb, map_mul]
      calc Polynomial.C (ι d₂) * (Polynomial.C (ι d₁) * a_K) * f.map ι +
            Polynomial.C (ι d₁) * (Polynomial.C (ι d₂) * b_K) * g.map ι
          = Polynomial.C (ι d₁) * Polynomial.C (ι d₂) * (a_K * locR f + b_K * locR g) := by
            change _ = Polynomial.C (ι d₁) * Polynomial.C (ι d₂) * (a_K * f.map ι + b_K * g.map ι); ring
        _ = Polynomial.C (ι d₁ * ι d₂) := by rw [hbez, mul_one, ← map_mul]
    have heq : Polynomial.C (d₁ * d₂) = Polynomial.C d₂ * a * f + Polynomial.C d₁ * b * g :=
      (hloc_inj heq_loc).symm
    have hmemQ : Polynomial.C (d₁ * d₂) ∈ Q := by
      rw [heq]; exact Q.add_mem (Q.mul_mem_left _ (hIlt.le hfI)) (Q.mul_mem_left _ hgQ)
    exact hd12 (Ideal.mem_bot.mp (hQcomap ▸ hmemQ))
  · -- `0 < d_gcd.natDegree`! Either `q_K.natDegree = 0` (`locR f ∣ locR g` → `g ∈ I`!) or `0 < q_K.natDegree` (splits `f` in `I`!).
    by_cases hq0 : q_K.natDegree = 0
    · have hqC : q_K = Polynomial.C (q_K.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
      have hqc0 : q_K.coeff 0 ≠ 0 := fun h => hqK_ne (by rw [hqC, h, map_zero])
      obtain ⟨r_K, hr_K⟩ := hdvd_g
      let t_K := Polynomial.C (q_K.coeff 0)⁻¹ * r_K
      have hmul_g : locR g = locR f * t_K := by
        rw [hr_K, hq_K, hqC]
        calc d_gcd * r_K = d_gcd * (Polynomial.C (q_K.coeff 0) * Polynomial.C (q_K.coeff 0)⁻¹) * r_K := by
              rw [← Polynomial.C_mul, mul_inv_cancel₀ hqc0, map_one, mul_one]
          _ = d_gcd * Polynomial.C (q_K.coeff 0) * t_K := by simp only [t_K]; ring
      obtain ⟨d, hd0', t, ht⟩ := clear_denom_poly t_K
      have heq_loc : locR (Polynomial.C d * g) = locR (f * t) := by
        change (Polynomial.C d * g).map ι = (f * t).map ι
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, ht]
        have hg_eq : g.map ι = f.map ι * t_K := hmul_g
        rw [hg_eq]; ring
      have hCg : Polynomial.C d * g ∈ I := by
        rw [hloc_inj heq_loc]; exact I.mul_mem_right _ hfI
      rcases hIprime.mem_or_mem hCg with hCd | hg_in
      · exact hd0' (Ideal.mem_bot.mp (hIcomap ▸ hCd))
      · exact hgI hg_in
    · -- Both `d_gcd.natDegree > 0` and `q_K.natDegree > 0` → split `f` into two smaller-degree factors, contradicting `hfmin`!
      obtain ⟨d₁, hd₁0, u, hu⟩ := clear_denom_poly d_gcd
      obtain ⟨d₂, hd₂0, v, hv⟩ := clear_denom_poly q_K
      have heq_loc : locR (u * v) = locR (Polynomial.C (d₁ * d₂) * f) := by
        change (u * v).map ι = (Polynomial.C (d₁ * d₂) * f).map ι
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hu, hv, map_mul]
        have hf_eq : f.map ι = d_gcd * q_K := hq_K
        rw [hf_eq, map_mul]; ring
      have huvI : u * v ∈ I := by
        rw [hloc_inj heq_loc]; exact I.mul_mem_left _ hfI
      have hu_ne : u ≠ 0 := fun h => by
        have h0 : Polynomial.C (ι d₁) * d_gcd = 0 := by rw [← hu, h, Polynomial.map_zero]
        rcases mul_eq_zero.mp h0 with hC | hd
        · exact hd₁0 (hι_inj (by rw [map_zero]; exact Polynomial.C_eq_zero.mp hC))
        · exact hdgcd_ne hd
      have hv_ne : v ≠ 0 := fun h => by
        have h0 : Polynomial.C (ι d₂) * q_K = 0 := by rw [← hv, h, Polynomial.map_zero]
        rcases mul_eq_zero.mp h0 with hC | hq
        · exact hd₂0 (hι_inj (by rw [map_zero]; exact Polynomial.C_eq_zero.mp hC))
        · exact hqK_ne hq
      have hu_deg : u.natDegree = d_gcd.natDegree := by
        have h1 : (u.map ι).natDegree = u.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj u
        rw [← h1, hu, Polynomial.natDegree_C_mul (fun h => hd₁0 (hι_inj (h.trans (map_zero ι).symm)))]
      have hv_deg : v.natDegree = q_K.natDegree := by
        have h1 : (v.map ι).natDegree = v.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj v
        rw [← h1, hv, Polynomial.natDegree_C_mul (fun h => hd₂0 (hι_inj (h.trans (map_zero ι).symm)))]
      rcases hIprime.mem_or_mem huvI with huI | hvI
      · have := hfmin u huI hu_ne; omega
      · have := hfmin v hvI hv_ne; omega

/-- If `Q : Ideal (Polynomial R)` is prime and `∃ f ∈ Q, f.derivative ∉ Q`, then
    `(Q.comap Polynomial.C).height + 1 ≤ Q.height`. -/
private lemma height_comap_C_add_one_le {R : Type*} [CommRing R]
    (Q : Ideal (Polynomial R)) [hQ : Q.IsPrime]
    (f : Polynomial R) (hfQ : f ∈ Q) (hfd : f.derivative ∉ Q) :
    (Q.comap Polynomial.C).height + 1 ≤ Q.height := by
  classical
  let liftP (J : Ideal R) : Ideal (Polynomial R) :=
    RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk J))
  have hlift_mem (J : Ideal R) (p : Polynomial R) :
      p ∈ liftP J ↔ ∀ n, p.coeff n ∈ J := by
    change Polynomial.map (Ideal.Quotient.mk J) p = 0 ↔ ∀ n, p.coeff n ∈ J
    rw [Polynomial.ext_iff]
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
  have hlift_prime (J : Ideal R) [J.IsPrime] : (liftP J).IsPrime := by
    haveI : IsDomain (R ⧸ J) := Ideal.Quotient.isDomain J
    exact RingHom.ker_isPrime _
  have hlift_strict {J₁ J₂ : Ideal R} (hlt : J₁ < J₂) : liftP J₁ < liftP J₂ := by
    refine lt_of_le_of_ne (fun p hp => (hlift_mem J₂ p).mpr fun n => hlt.le ((hlift_mem J₁ p).mp hp n)) ?_
    intro heq
    have hex : ∃ x ∈ J₂, x ∉ J₁ := by
      by_contra h; push_neg at h; exact hlt.ne (le_antisymm hlt.le h)
    obtain ⟨x, hx2, hx1⟩ := hex
    have hCx2 : Polynomial.C x ∈ liftP J₂ := (hlift_mem J₂ _).mpr fun n => by
      cases n with
      | zero => simpa using hx2
      | succ k => simp
    have hCx1 : Polynomial.C x ∈ liftP J₁ := heq ▸ hCx2
    exact hx1 (by simpa using (hlift_mem J₁ _).mp hCx1 0)
  have hlift_le_Q : liftP (Q.comap Polynomial.C) ≤ Q := by
    intro p hp
    rw [p.as_sum_support_C_mul_X_pow]
    refine Q.sum_mem fun n _ => Q.mul_mem_right _ ?_
    exact (hlift_mem _ p).mp hp n
  have hlift_lt_Q : liftP (Q.comap Polynomial.C) < Q := by
    refine lt_of_le_of_ne hlift_le_Q fun heq => hfd ?_
    have hf_in : f ∈ liftP (Q.comap Polynomial.C) := heq.symm ▸ hfQ
    refine hlift_le_Q ((hlift_mem _ f.derivative).mpr fun n => ?_)
    rw [Polynomial.coeff_derivative]
    exact (Q.comap Polynomial.C).mul_mem_right _ ((hlift_mem _ f).mp hf_in (n + 1))
  -- Lift an `LTSeries` achieving `(Q.comap C).height` (or any finite chain if `height = ⊤`)!
  haveI : (Q.comap Polynomial.C).IsPrime := Ideal.comap_isPrime Polynomial.C Q
  have hchain (l : LTSeries (PrimeSpectrum R))
      (hl : l.last.asIdeal ≤ Q.comap Polynomial.C) :
      (l.length : ℕ∞) + 1 ≤ Q.height := by
    let l' : LTSeries (PrimeSpectrum (Polynomial R)) :=
      { length := l.length + 1
        toFun := fun i =>
          if h : (i : ℕ) ≤ l.length then
            ⟨liftP (l ⟨i, Nat.lt_succ_of_le h⟩).asIdeal,
              @hlift_prime _ (l ⟨i, Nat.lt_succ_of_le h⟩).isPrime⟩
          else ⟨Q, hQ⟩
        step := fun i => by
          have hi : (i : ℕ) ≤ l.length := Nat.le_of_lt_succ i.isLt
          have hl_step : (if h : (i : ℕ) ≤ l.length then
              (⟨liftP (l ⟨i, Nat.lt_succ_of_le h⟩).asIdeal,
                @hlift_prime _ (l ⟨i, Nat.lt_succ_of_le h⟩).isPrime⟩ : PrimeSpectrum (Polynomial R))
            else ⟨Q, hQ⟩) <
            (if h : (i : ℕ) + 1 ≤ l.length then
              (⟨liftP (l ⟨(i : ℕ) + 1, Nat.lt_succ_of_le h⟩).asIdeal,
                @hlift_prime _ (l ⟨(i : ℕ) + 1, Nat.lt_succ_of_le h⟩).isPrime⟩ : PrimeSpectrum (Polynomial R))
            else ⟨Q, hQ⟩) := by
            rw [dif_pos hi]
            by_cases hi1 : (i : ℕ) + 1 ≤ l.length
            · rw [dif_pos hi1]
              have hstep : (l ⟨(i : ℕ), Nat.lt_succ_of_le hi⟩).asIdeal < (l ⟨(i : ℕ) + 1, Nat.lt_succ_of_le hi1⟩).asIdeal :=
                l.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i : ℕ)))
              exact hlift_strict hstep
            · rw [dif_neg hi1]
              have hieq : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (l.length + 1)) = Fin.last l.length := by
                ext; simp; omega
              change liftP (l ⟨i, Nat.lt_succ_of_le hi⟩).asIdeal < Q
              rw [hieq]
              have hle_lift : liftP l.last.asIdeal ≤ liftP (Q.comap Polynomial.C) :=
                fun p hp => (hlift_mem _ p).mpr fun n => hl ((hlift_mem _ p).mp hp n)
              exact lt_of_le_of_lt hle_lift hlift_lt_Q
          exact hl_step }
    have hl'_last : l'.last = ⟨Q, hQ⟩ := by
      apply PrimeSpectrum.ext; change (l' (Fin.last (l.length + 1))).asIdeal = Q; simp [l']
    rw [PrimeSpectrum.height_eq_orderHeight ⟨Q, hQ⟩]
    exact Order.length_le_height (x := (⟨Q, hQ⟩ : PrimeSpectrum (Polynomial R))) hl'_last.le
  by_contra hlt
  have hQlt : Q.height < (Q.comap Polynomial.C).height + 1 := lt_of_not_ge hlt
  have hQfin : Q.height ≠ ⊤ := ne_top_of_lt hQlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hQfin
  rw [← hk] at hQlt
  have hQ1 : (1 : ℕ∞) ≤ Q.height := by
    have := hchain (RelSeries.singleton _ ⟨Q.comap Polynomial.C, inferInstance⟩) le_rfl
    simpa using this
  have hk_pos : 1 ≤ k := by rw [← hk] at hQ1; exact_mod_cast hQ1
  have hsub_lt : ((k - 1 : ℕ) : ℕ∞) < (Q.comap Polynomial.C).height := by
    cases h : (Q.comap Polynomial.C).height with
    | top => exact ENat.natCast_lt_top (k - 1)
    | coe m =>
      rw [h] at hQlt
      have : k < m + 1 := by exact_mod_cast hQlt
      have : k - 1 < m := by omega
      exact_mod_cast this
  rw [PrimeSpectrum.height_eq_orderHeight ⟨Q.comap Polynomial.C, inferInstance⟩, Order.height] at hsub_lt
  obtain ⟨l, hl⟩ := lt_iSup_iff.mp hsub_lt
  obtain ⟨hl_le, hlen⟩ := lt_iSup_iff.mp hl
  have hge := hchain l hl_le
  rw [← hk] at hge
  have h1 : k - 1 < l.length := by exact_mod_cast hlen
  have h2 : l.length + 1 ≤ k := by exact_mod_cast hge
  omega

/-- Relating `MvPolynomial.pderiv i` to `Polynomial.derivative` under `optionEquivLeft ∘ renameEquiv eIso`. -/
private lemma optionEquivLeft_rename_pderiv {k : Type*} [CommRing k] {n : ℕ}
    (i : Fin (n + 1)) (eIso : Fin (n + 1) ≃ Option (Fin n)) (he : eIso i = none)
    (f : MvPolynomial (Fin (n + 1)) k) :
    ((MvPolynomial.renameEquiv k eIso).trans (MvPolynomial.optionEquivLeft k (Fin n))) (MvPolynomial.pderiv i f) =
      (((MvPolynomial.renameEquiv k eIso).trans (MvPolynomial.optionEquivLeft k (Fin n))) f).derivative := by
  set eqv : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
    (MvPolynomial.renameEquiv k eIso).trans (MvPolynomial.optionEquivLeft k (Fin n)) with heqv_def
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.pderiv_C, map_zero, show eqv (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) by
      simp [heqv_def], Polynomial.derivative_C]
  | add a b iha ihb => rw [map_add, map_add, map_add, Polynomial.derivative_add, iha, ihb]
  | mul_X a j ih =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ih,
      map_mul, Polynomial.derivative_mul]
    have hX_der : eqv (MvPolynomial.pderiv i (MvPolynomial.X j)) = (eqv (MvPolynomial.X j)).derivative := by
      by_cases hji : j = i
      · subst hji
        rw [MvPolynomial.pderiv_X_self, map_one]
        have hX : eqv (MvPolynomial.X j) = Polynomial.X := by simp [heqv_def, he]
        rw [hX, Polynomial.derivative_X]
      · rw [MvPolynomial.pderiv_X_of_ne hji, map_zero]
        have hne_none : eIso j ≠ none := fun h => hji (eIso.injective (h.trans he.symm))
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne_none
        have hX : eqv (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X m) := by simp [heqv_def, hm]
        rw [hX, Polynomial.derivative_C]
    rw [hX_der]; ring

/-- If `x : E` is a simple root of a polynomial `p : Polynomial F` (`aeval x p = 0` and
    `aeval x p.derivative ≠ 0`), then `IsSeparable F x`. -/
private lemma isSeparable_of_aeval_deriv_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    (x : E) (p : Polynomial F) (hroot : Polynomial.aeval x p = 0)
    (hderiv : Polynomial.aeval x p.derivative ≠ 0) :
    IsSeparable F x := by
  have hp0 : p ≠ 0 := fun h => hderiv (by rw [h, Polynomial.derivative_zero, map_zero])
  have hx_int : IsIntegral F x := IsAlgebraic.isIntegral ⟨p, hp0, hroot⟩
  obtain ⟨q, hq⟩ := minpoly.dvd F x hroot
  have hmd_ne : (minpoly F x).derivative ≠ 0 := by
    intro h0
    have h1 : p.derivative = (minpoly F x).derivative * q + minpoly F x * q.derivative := by
      rw [hq, Polynomial.derivative_mul]
    rw [h1, h0, zero_mul, zero_add, map_mul, minpoly.aeval F x, zero_mul] at hderiv
    exact hderiv rfl
  have hirr : Irreducible (minpoly F x) := minpoly.irreducible hx_int
  have hdeg_lt : (minpoly F x).derivative.natDegree < (minpoly F x).natDegree := by
    have hpos : 0 < (minpoly F x).natDegree := minpoly.natDegree_pos hx_int
    exact (Polynomial.natDegree_derivative_le _).trans_lt (Nat.sub_lt hpos Nat.zero_lt_one)
  -- `g := gcd (minpoly F x) (minpoly F x).derivative` divides `minpoly F x` (irreducible) and has `deg < deg (minpoly F x)`!
  let m := minpoly F x
  let g := EuclideanDomain.gcd m m.derivative
  have hg_dvd_m : g ∣ m := EuclideanDomain.gcd_dvd_left m m.derivative
  have hg_dvd_d : g ∣ m.derivative := EuclideanDomain.gcd_dvd_right m m.derivative
  have hg_unit : IsUnit g := by
    obtain ⟨k, hk⟩ := hg_dvd_m
    rcases hirr.isUnit_or_isUnit hk with hu | hu
    · exact hu
    · exfalso
      obtain ⟨u, rfl⟩ := hu
      have hm_dvd_d : m ∣ m.derivative := by
        have hmg : m ∣ g := ⟨u⁻¹.val, by rw [hk, mul_assoc]; simp⟩
        exact hmg.trans hg_dvd_d
      have hle := Polynomial.natDegree_le_of_dvd hm_dvd_d hmd_ne
      exact not_lt_of_ge hle hdeg_lt
  obtain ⟨u, hu⟩ := hg_unit
  change Polynomial.Separable m
  refine ⟨u⁻¹.val * EuclideanDomain.gcdA m m.derivative, u⁻¹.val * EuclideanDomain.gcdB m m.derivative, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab m m.derivative
  calc (u⁻¹.val * EuclideanDomain.gcdA m m.derivative) * m +
        (u⁻¹.val * EuclideanDomain.gcdB m m.derivative) * m.derivative
      = u⁻¹.val * (m * EuclideanDomain.gcdA m m.derivative +
          m.derivative * EuclideanDomain.gcdB m m.derivative) := by ring
    _ = u⁻¹.val * g := by rw [← hbez]
    _ = u⁻¹.val * u.val := by rw [hu]
    _ = 1 := by exact_mod_cast Units.inv_mul u

/-- Abstract helper: if `E` is generated as a field over `k` by `ev (X i)` (`i : Fin 4`),
    where `ev (X (σ (τ a)))` (`a : Fin 2`) are algebraically independent over `k`,
    `ev (X (σ j₂))` is separable over `k(v)` via `f₂`, and `ev (X i₁)` is separable over `k(v, α₂)` via `f₁`,
    then `Algebra.FormallySmooth k E`. -/
private lemma formallySmooth_of_two_separable_steps
    {k E : Type*} [Field k] [Field E] [Algebra k E] [Algebra.EssFiniteType k E]
    (ev : MvPolynomial (Fin 4) k →ₐ[k] E)
    (hgen : ∀ x : E, ∃ g s : MvPolynomial (Fin 4) k, ev s ≠ 0 ∧ x = ev g / ev s)
    (i₁ : Fin 4) (eIso₁ : Fin 4 ≃ Option (Fin 3))
    (heIso₁_none : eIso₁ i₁ = none)
    (heIso₁_some : ∀ m : Fin 3, eIso₁ (i₁.succAbove m) = some m)
    (j₂ : Fin 3) (eIso₂ : Fin 3 ≃ Option (Fin 2))
    (heIso₂_none : eIso₂ j₂ = none)
    (heIso₂_some : ∀ a : Fin 2, eIso₂ (j₂.succAbove a) = some a)
    (hv_indep : AlgebraicIndependent k (fun a : Fin 2 => ev (MvPolynomial.X (i₁.succAbove (j₂.succAbove a)))))
    (f₁ : MvPolynomial (Fin 4) k) (hf₁0 : ev f₁ = 0) (hf₁d : ev (MvPolynomial.pderiv i₁ f₁) ≠ 0)
    (f₂ : MvPolynomial (Fin 3) k)
    (hf₂0 : ev (MvPolynomial.rename i₁.succAbove f₂) = 0)
    (hf₂d : ev (MvPolynomial.rename i₁.succAbove (MvPolynomial.pderiv j₂ f₂)) ≠ 0) :
    Algebra.FormallySmooth k E := by
  classical
  let σ : Fin 3 → Fin 4 := i₁.succAbove
  let τ : Fin 2 → Fin 3 := j₂.succAbove
  let renσ : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 4) k := MvPolynomial.rename σ
  let renτ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k := MvPolynomial.rename τ
  let ev₃ : MvPolynomial (Fin 3) k →ₐ[k] E := ev.comp renσ
  let eqv₁ : MvPolynomial (Fin 4) k ≃ₐ[k] Polynomial (MvPolynomial (Fin 3) k) :=
    (MvPolynomial.renameEquiv k eIso₁).trans (MvPolynomial.optionEquivLeft k (Fin 3))
  let eqv₂ : MvPolynomial (Fin 3) k ≃ₐ[k] Polynomial (MvPolynomial (Fin 2) k) :=
    (MvPolynomial.renameEquiv k eIso₂).trans (MvPolynomial.optionEquivLeft k (Fin 2))
  let v : Fin 2 → E := fun a => ev (MvPolynomial.X (σ (τ a)))
  let K₂ : IntermediateField k E := IntermediateField.adjoin k (Set.range v)
  let α₂ : E := ev (MvPolynomial.X (σ j₂))
  let α₁ : E := ev (MvPolynomial.X i₁)
  -- 5a: `IsSeparable K₂ α₂` via `eqv₂ f₂`
  let ev₂_K₂ : MvPolynomial (Fin 2) k →ₐ[k] K₂ :=
    MvPolynomial.aeval fun a => (⟨v a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩ : K₂)
  have hev₂_val (g : MvPolynomial (Fin 2) k) : ((ev₂_K₂ g : K₂) : E) = ev₃ (renτ g) := by
    induction g using MvPolynomial.induction_on with
    | C c => simp [ev₂_K₂, ev₃, renτ, renσ]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a r ih => simp [map_mul, ih, ev₂_K₂, ev₃, renτ, renσ, v]
  have haeval₂ (g : MvPolynomial (Fin 3) k) :
      Polynomial.aeval α₂ ((eqv₂ g).map ev₂_K₂.toRingHom) = ev₃ g := by
    let Φ : MvPolynomial (Fin 3) k →ₐ[k] E :=
      ((Polynomial.aeval α₂).restrictScalars k).comp
        ((Polynomial.mapAlgHom ev₂_K₂).comp eqv₂.toAlgHom)
    have hΦ : Φ = ev₃ := by
      apply MvPolynomial.algHom_ext; intro r
      change Polynomial.aeval α₂ ((eqv₂ (MvPolynomial.X r)).map ev₂_K₂.toRingHom) = ev₃ (MvPolynomial.X r)
      by_cases hr : r = j₂
      · subst hr
        have hX : eqv₂ (MvPolynomial.X r) = Polynomial.X := by simp [eqv₂, heIso₂_none]
        rw [hX, Polynomial.map_X, Polynomial.aeval_X]; simp [α₂, ev₃, renσ]
      · have hne : eIso₂ r ≠ none := fun h => hr (eIso₂.injective (h.trans heIso₂_none.symm))
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
        have hr_eq : r = τ m := eIso₂.injective (hm.trans (heIso₂_some m).symm)
        have hX : eqv₂ (MvPolynomial.X r) = Polynomial.C (MvPolynomial.X m) := by simp [eqv₂, hm]
        rw [hX, Polynomial.map_C, Polynomial.aeval_C]
        change ((ev₂_K₂ (MvPolynomial.X m) : K₂) : E) = ev₃ (MvPolynomial.X r)
        rw [hev₂_val, hr_eq]; simp [renτ]
    exact AlgHom.congr_fun hΦ g
  have hsep_α₂ : IsSeparable K₂ α₂ := by
    refine isSeparable_of_aeval_deriv_ne_zero α₂ ((eqv₂ f₂).map ev₂_K₂.toRingHom) ?_ ?_
    · rw [haeval₂]; exact hf₂0
    · rw [Polynomial.derivative_map, ← optionEquivLeft_rename_pderiv j₂ eIso₂ heIso₂_none f₂, haeval₂]
      exact hf₂d
  -- 5b: `K₃ := K₂⟮α₂⟯`, `Algebra.IsSeparable K₂ K₃`, and `IsSeparable K₃ α₁` via `eqv₁ f₁`
  let K₃ : IntermediateField K₂ E := IntermediateField.adjoin K₂ {α₂}
  haveI : IsScalarTower k K₃ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI hsep_23 : Algebra.IsSeparable K₂ K₃ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K₂ E).mpr hsep_α₂
  let ev₃_K₃ : MvPolynomial (Fin 3) k →ₐ[k] K₃ :=
    MvPolynomial.aeval fun r =>
      if h : r = j₂ then ⟨α₂, IntermediateField.subset_adjoin K₂ {α₂} (Set.mem_singleton α₂)⟩
      else ⟨ev₃ (MvPolynomial.X r), by
        have hne : eIso₂ r ≠ none := fun hh => h (eIso₂.injective (hh.trans heIso₂_none.symm))
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
        have hr_eq : r = τ m := eIso₂.injective (hm.trans (heIso₂_some m).symm)
        have hmem2 : ev₃ (MvPolynomial.X r) ∈ K₂ := by
          rw [hr_eq]; exact IntermediateField.subset_adjoin k (Set.range v) ⟨m, by simp [v, ev₃, renσ]⟩
        exact IntermediateField.algebraMap_mem K₃ ⟨ev₃ (MvPolynomial.X r), hmem2⟩⟩
  have hev₃_val (g : MvPolynomial (Fin 3) k) : ((ev₃_K₃ g : K₃) : E) = ev₃ g := by
    induction g using MvPolynomial.induction_on with
    | C c => simp [ev₃_K₃, ev₃]; rfl
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a r ih =>
      simp only [map_mul, Subring.coe_mul, IntermediateField.coe_mul, ih]
      congr 1
      by_cases h : r = j₂
      · subst h; simp [ev₃_K₃, α₂, ev₃, renσ]
      · simp [ev₃_K₃, h]
  have haeval₁ (g : MvPolynomial (Fin 4) k) :
      Polynomial.aeval α₁ ((eqv₁ g).map ev₃_K₃.toRingHom) = ev g := by
    let Φ : MvPolynomial (Fin 4) k →ₐ[k] E :=
      ((Polynomial.aeval α₁).restrictScalars k).comp
        ((Polynomial.mapAlgHom ev₃_K₃).comp eqv₁.toAlgHom)
    have hΦ : Φ = ev := by
      apply MvPolynomial.algHom_ext; intro r
      change Polynomial.aeval α₁ ((eqv₁ (MvPolynomial.X r)).map ev₃_K₃.toRingHom) = ev (MvPolynomial.X r)
      by_cases hr : r = i₁
      · subst hr
        have hX : eqv₁ (MvPolynomial.X r) = Polynomial.X := by simp [eqv₁, heIso₁_none]
        rw [hX, Polynomial.map_X, Polynomial.aeval_X]
      · have hne : eIso₁ r ≠ none := fun h => hr (eIso₁.injective (h.trans heIso₁_none.symm))
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
        have hr_eq : r = σ m := eIso₁.injective (hm.trans (heIso₁_some m).symm)
        have hX : eqv₁ (MvPolynomial.X r) = Polynomial.C (MvPolynomial.X m) := by simp [eqv₁, hm]
        rw [hX, Polynomial.map_C, Polynomial.aeval_C]
        change ((ev₃_K₃ (MvPolynomial.X m) : K₃) : E) = ev (MvPolynomial.X r)
        rw [hev₃_val, hr_eq]; simp [ev₃, renσ]
    exact AlgHom.congr_fun hΦ g
  have hsep_α₁ : IsSeparable K₃ α₁ := by
    refine isSeparable_of_aeval_deriv_ne_zero α₁ ((eqv₁ f₁).map ev₃_K₃.toRingHom) ?_ ?_
    · rw [haeval₁]; exact hf₁0
    · rw [Polynomial.derivative_map, ← optionEquivLeft_rename_pderiv i₁ eIso₁ heIso₁_none f₁, haeval₁]
      exact hf₁d
  -- 5c: `K₄ := K₃⟮α₁⟯ = ⊤`
  let K₄ : IntermediateField K₃ E := IntermediateField.adjoin K₃ {α₁}
  haveI hsep_34 : Algebra.IsSeparable K₃ K₄ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K₃ E).mpr hsep_α₁
  have hK₄_top : K₄ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hev_mem (g : MvPolynomial (Fin 4) k) : ev g ∈ K₄ := by
      induction g using MvPolynomial.induction_on with
      | C c =>
        have hc : ev (MvPolynomial.C c) = algebraMap k E c := ev.commutes c
        rw [hc]; exact K₄.algebraMap_mem (algebraMap k K₃ c)
      | add a b iha ihb => rw [map_add]; exact K₄.add_mem iha ihb
      | mul_X a r ih =>
        rw [map_mul]
        refine K₄.mul_mem ih ?_
        by_cases hr : r = i₁
        · subst hr; exact IntermediateField.subset_adjoin K₃ {α₁} (Set.mem_singleton α₁)
        · have hne : eIso₁ r ≠ none := fun h => hr (eIso₁.injective (h.trans heIso₁_none.symm))
          obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
          have hr_eq : r = σ m := eIso₁.injective (hm.trans (heIso₁_some m).symm)
          have hmem3 : ev (MvPolynomial.X r) ∈ K₃ := by
            rw [hr_eq, show ev (MvPolynomial.X (σ m)) = ev₃ (MvPolynomial.X m) from by simp [ev₃, renσ],
              ← hev₃_val]
            exact (ev₃_K₃ (MvPolynomial.X m)).2
          exact K₄.algebraMap_mem ⟨ev (MvPolynomial.X r), hmem3⟩
    obtain ⟨g, s, hs0, rfl⟩ := hgen x
    exact K₄.div_mem (hev_mem g) (hev_mem s)
  haveI hsep_3E : Algebra.IsSeparable K₃ E := by
    haveI : Algebra.IsSeparable K₃ (⊤ : IntermediateField K₃ E) := hK₄_top ▸ hsep_34
    let eTop : (⊤ : IntermediateField K₃ E) ≃ₐ[K₃] E := IntermediateField.topEquiv
    exact Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl K₃) eTop.toRingEquiv
      (by ext x; exact (eTop.commutes x).symm)
  haveI hsep_K₂ : Algebra.IsSeparable K₂ E := Algebra.IsSeparable.trans K₂ K₃ E
  exact @Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable k E _ _ _ _ inferInstance v hv_indep hsep_K₂

/-- Equivalence `Fin (n + 1) ≃ Option (Fin n)` sending `i ↦ none` and `i.succAbove m ↦ some m`. -/
private def finSuccAboveEquiv {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) ≃ Option (Fin n) where
  toFun j :=
    if h : j.val < i.val then some ⟨j.val, by omega⟩
    else if h2 : j.val = i.val then none
    else some ⟨j.val - 1, by omega⟩
  invFun := Option.elim' i i.succAbove
  left_inv j := by
    dsimp only
    by_cases h : j.val < i.val
    · rw [dite_eq_left h]; simp only [Option.elim'_some, Fin.succAbove]
      have hlt : (⟨j.val, by omega⟩ : Fin n).castSucc < i := h
      ext; rw [if_pos hlt]; rfl
    · by_cases h2 : j.val = i.val
      · rw [dite_eq_right h, dite_eq_left h2]; simp only [Option.elim'_none]; exact Fin.ext h2.symm
      · rw [dite_eq_right h, dite_eq_right h2]; simp only [Option.elim'_some, Fin.succAbove]
        have hge : ¬ (⟨j.val - 1, by omega⟩ : Fin n).castSucc < i := by
          simp only [Fin.lt_def, Fin.val_castSucc]; omega
        ext; rw [if_neg hge]; simp only [Fin.val_succ]; omega
  right_inv o := by
    cases o with
    | none => simp only [Option.elim'_none, lt_irrefl, ↓reduceDIte]
    | some k =>
      change (if h : (i.succAbove k).val < i.val then some ⟨(i.succAbove k).val, by omega⟩
        else if h2 : (i.succAbove k).val = i.val then none
        else some ⟨(i.succAbove k).val - 1, by omega⟩) = some k
      by_cases hk : k.val < i.val
      · have hval : (i.succAbove k).val = k.val := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, ite_eq_left hk]
        have hlt : (i.succAbove k).val < i.val := hval ▸ hk
        rw [dite_eq_left hlt]; congr 1; exact Fin.ext hval
      · have hval : (i.succAbove k).val = k.val + 1 := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, ite_eq_right hk, Fin.val_succ]
        have h1 : ¬ (i.succAbove k).val < i.val := by omega
        have h2 : ¬ (i.succAbove k).val = i.val := by omega
        rw [dite_eq_right h1, dite_eq_right h2]; congr 1; exact Fin.ext (by dsimp only; omega)

private lemma finSuccAboveEquiv_self {n : ℕ} (i : Fin (n + 1)) : finSuccAboveEquiv i i = none := by
  simp [finSuccAboveEquiv]

private lemma finSuccAboveEquiv_succAbove {n : ℕ} (i : Fin (n + 1)) (m : Fin n) :
    finSuccAboveEquiv i (i.succAbove m) = some m :=
  (finSuccAboveEquiv i).right_inv (some m)

/-- Projection height-drop lemma: if `P` is a prime ideal of `k[X Fin (n+1)]` containing `f` with `pderiv i f ∉ P`,
    then `(P.comap (rename i.succAbove)).height + 1 ≤ P.height` and if `P.height ≥ 2` then `P.comap ≠ ⊥`. -/
private lemma height_comap_rename_succAbove_add_one_le {k : Type*} [Field k] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin (n + 1)) k)) [hP : P.IsPrime]
    (i : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) k)
    (hfP : f ∈ P) (hpd : MvPolynomial.pderiv i f ∉ P) :
    (P.comap (MvPolynomial.rename i.succAbove).toRingHom).height + 1 ≤ P.height ∧
      (P.comap (MvPolynomial.rename i.succAbove).toRingHom = ⊥ → P.height ≤ 1) := by
  classical
  let eIso := finSuccAboveEquiv i
  let ren : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n + 1)) k := MvPolynomial.rename i.succAbove
  let eqv : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
    (MvPolynomial.renameEquiv k eIso).trans (MvPolynomial.optionEquivLeft k (Fin n))
  have hcomp_C (g : MvPolynomial (Fin n) k) : eqv (ren g) = Polynomial.C g := by
    induction g using MvPolynomial.induction_on with
    | C c => simp [eqv, ren]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a m ih =>
      have hek : eIso (i.succAbove m) = some m := finSuccAboveEquiv_succAbove i m
      dsimp only [ren]
      rw [map_mul, MvPolynomial.rename_X, map_mul, ih, map_mul]
      congr 1
      change (MvPolynomial.optionEquivLeft k (Fin n))
        ((MvPolynomial.renameEquiv k eIso) (MvPolynomial.X (i.succAbove m))) = Polynomial.C (MvPolynomial.X m)
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hek, MvPolynomial.optionEquivLeft_X_some]
  let Q : Ideal (Polynomial (MvPolynomial (Fin n) k)) := P.map eqv.toRingEquiv.toRingHom
  haveI hQprime : Q.IsPrime := Ideal.map_isPrime_of_equiv eqv.toRingEquiv
  have hQht : Q.height = P.height := eqv.toRingEquiv.height_map P
  have hQcomap : Q.comap Polynomial.C = P.comap ren.toRingHom := by
    ext g
    simp only [Ideal.mem_comap, Q, ← hcomp_C g]
    change eqv.toRingEquiv.toRingHom (ren g) ∈ Ideal.map eqv.toRingEquiv.toRingHom P ↔ ren g ∈ P
    rw [Ideal.mem_map_iff_of_surjective eqv.toRingEquiv.toRingHom eqv.toRingEquiv.surjective]
    exact ⟨fun ⟨x, hxP, hx⟩ => by rwa [eqv.injective hx] at hxP, fun hg => ⟨ren g, hg, rfl⟩⟩
  refine ⟨?_, ?_⟩
  · rw [← hQcomap, ← hQht]
    refine height_comap_C_add_one_le Q (eqv f) (Ideal.mem_map_of_mem _ hfP) ?_
    rw [← optionEquivLeft_rename_pderiv i eIso (finSuccAboveEquiv_self i) f]
    intro hmem
    obtain ⟨x, hxP, hx⟩ := (Ideal.mem_map_iff_of_surjective _ eqv.surjective).mp hmem
    exact hpd (eqv.injective hx ▸ hxP)
  · intro hbot
    rw [← hQht]
    exact height_le_one_of_comap_C_eq_bot Q (hQcomap.trans hbot)

/-- Steps 1–4: Given a height-2 prime `P = ZP.comap genToGeo` with `xGen` not a `q`-th power in `E = ResidueField(Loc_P)`,
    find `i₁ : Fin 4`, `f₁ ∈ P` (`pderiv i₁ f₁ ∉ P`), `j₂ : Fin 3`, `f₂ ∈ P₃` (`pderiv j₂ f₂ ∉ P₃`)
    such that the remaining 2 coordinates vanish trivially in `P`. -/
theorem exists_sep_pair_of_height_two {q : ℕ} [Fact q.Prime] [CharP Geom q]
    {ZP : Ideal GeoJets} (hZ : ZP.IsPrime) (hZht : ZP.height = 2)
    (hlen : K1_13_6.cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZ < (q : ℕ∞))
    [hP : (ZP.comap genToGeo).IsPrime] :
    let P : Ideal GenJets := ZP.comap genToGeo
    ∃ (i₁ : Fin 4) (f₁ : GenJets) (j₂ : Fin 3) (f₂ : MvPolynomial (Fin 3) GenericField),
      f₁ ∈ P ∧ MvPolynomial.pderiv i₁ f₁ ∉ P ∧
      MvPolynomial.rename i₁.succAbove f₂ ∈ P ∧
      MvPolynomial.rename i₁.succAbove (MvPolynomial.pderiv j₂ f₂) ∉ P ∧
      (P.comap (MvPolynomial.rename i₁.succAbove).toRingHom).comap
        (MvPolynomial.rename j₂.succAbove).toRingHom = ⊥ := by
  classical
  dsimp only
  let P : Ideal GenJets := ZP.comap genToGeo
  have hPht : P.height = 2 := (height_comap_genToGeo_eq hZ).trans hZht
  let L := Localization.AtPrime P
  let E := IsLocalRing.ResidueField L
  have hnp : ∀ u : E, u ^ q ≠ algebraMap GenericField E xGen :=
    xGen_not_pPow_of_length_lt_p_aux (q := q) hZ hlen
  let ev : GenJets →ₐ[GenericField] E :=
    { toRingHom := (IsLocalRing.residue L).comp (algebraMap GenJets L)
      commutes' := fun c => rfl }
  have hker (g : GenJets) : ev g = 0 ↔ g ∈ P := by
    change IsLocalRing.residue L (algebraMap GenJets L g) = 0 ↔ g ∈ P
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff L P g]
  -- Step 1: Pick a minimum-total-degree nonzero `f₁ ∈ P`, get `i₁ : Fin 4` with `pderiv i₁ f₁ ∉ P`!
  have hPne : ∃ g : GenJets, g ∈ P ∧ g ≠ 0 := by
    by_contra hbot; push Not at hbot
    have hPe : P = ⊥ := (Submodule.eq_bot_iff P).mpr fun x hx => hbot x hx
    rw [hPe, Ideal.height_bot] at hPht; exact absurd hPht (by decide)
  have hex_deg : ∃ d, ∃ g : GenJets, g ∈ P ∧ g ≠ 0 ∧ g.totalDegree = d := by
    obtain ⟨g, hgP, hg0⟩ := hPne; exact ⟨g.totalDegree, g, hgP, hg0, rfl⟩
  obtain ⟨f₁, hf₁P, hf₁0, hf₁d⟩ := Nat.find_spec hex_deg
  have hf₁min : ∀ g ∈ P, g ≠ 0 → f₁.totalDegree ≤ g.totalDegree := fun g hgP hg0 =>
    hf₁d.symm ▸ Nat.find_min' hex_deg ⟨g, hgP, hg0, rfl⟩
  obtain ⟨i₁, hi₁⟩ := exists_pderiv_not_mem_of_minDeg (q := q) hnp P ev hker hf₁0 hf₁P hf₁min
  -- Step 2: Project `P` onto the remaining 3 variables `σ := Fin.succAbove i₁ : Fin 3 → Fin 4`!
  let σ : Fin 3 → Fin 4 := i₁.succAbove
  let renσ : MvPolynomial (Fin 3) GenericField →ₐ[GenericField] GenJets := MvPolynomial.rename σ
  let P₃ : Ideal (MvPolynomial (Fin 3) GenericField) := P.comap renσ.toRingHom
  haveI : P₃.IsPrime := Ideal.comap_isPrime renσ.toRingHom P
  let ev₃ : MvPolynomial (Fin 3) GenericField →ₐ[GenericField] E := ev.comp renσ
  have hker₃ (g : MvPolynomial (Fin 3) GenericField) : ev₃ g = 0 ↔ g ∈ P₃ := hker (renσ g)
  have hstep2 := height_comap_rename_succAbove_add_one_le P i₁ f₁ hf₁P hi₁
  have hP₃_ht_add : P₃.height + 1 ≤ 2 := hPht ▸ hstep2.1
  have hP₃_ne : P₃ ≠ ⊥ := fun hbot => absurd (hPht ▸ hstep2.2 hbot) (by decide)
  -- Step 3: Pick minimum-total-degree nonzero `f₂ ∈ P₃`, get `j₂ : Fin 3` with `pderiv j₂ f₂ ∉ P₃`!
  have hP₃_ex : ∃ d, ∃ g : MvPolynomial (Fin 3) GenericField, g ∈ P₃ ∧ g ≠ 0 ∧ g.totalDegree = d := by
    obtain ⟨g, hgP, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP₃_ne
    exact ⟨g.totalDegree, g, hgP, hg0, rfl⟩
  obtain ⟨f₂, hf₂P, hf₂0, hf₂d⟩ := Nat.find_spec hP₃_ex
  have hf₂min : ∀ g ∈ P₃, g ≠ 0 → f₂.totalDegree ≤ g.totalDegree := fun g hgP hg0 =>
    hf₂d.symm ▸ Nat.find_min' hP₃_ex ⟨g, hgP, hg0, rfl⟩
  obtain ⟨j₂, hj₂⟩ := exists_pderiv_not_mem_of_minDeg (q := q) hnp P₃ ev₃ hker₃ hf₂0 hf₂P hf₂min
  -- Step 4: Project `P₃` onto the remaining 2 variables `τ := j₂.succAbove : Fin 2 → Fin 3`!
  let τ : Fin 2 → Fin 3 := j₂.succAbove
  let renτ : MvPolynomial (Fin 2) GenericField →ₐ[GenericField] MvPolynomial (Fin 3) GenericField := MvPolynomial.rename τ
  have hP₂_ht_add : (P₃.comap renτ.toRingHom).height + 1 ≤ P₃.height :=
    (height_comap_rename_succAbove_add_one_le P₃ j₂ f₂ hf₂P hj₂).1
  have hP₂_bot : P₃.comap renτ.toRingHom = ⊥ := by
    by_contra hne
    have h1 : (1 : ℕ∞) ≤ (P₃.comap renτ.toRingHom).height := by
      haveI : (P₃.comap renτ.toRingHom).IsPrime := Ideal.comap_isPrime renτ.toRingHom P₃
      have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (MvPolynomial (Fin 2) GenericField)) <
          ⟨P₃.comap renτ.toRingHom, inferInstance⟩ :=
        show (⊥ : Ideal (MvPolynomial (Fin 2) GenericField)) < P₃.comap renτ.toRingHom from
          bot_lt_iff_ne_bot.mpr hne
      let rs : LTSeries (PrimeSpectrum (MvPolynomial (Fin 2) GenericField)) :=
        { length := 1
          toFun := Fin.cons ⟨⊥, Ideal.isPrime_bot⟩ (Fin.cons ⟨P₃.comap renτ.toRingHom, inferInstance⟩ finZeroElim)
          step := fun i => by fin_cases i; exact hbot_lt }
      have hlast : rs.last = ⟨P₃.comap renτ.toRingHom, inferInstance⟩ := rfl
      rw [PrimeSpectrum.height_eq_orderHeight ⟨P₃.comap renτ.toRingHom, inferInstance⟩]
      exact Order.length_le_height (x := (⟨P₃.comap renτ.toRingHom, inferInstance⟩ :
        PrimeSpectrum (MvPolynomial (Fin 2) GenericField))) hlast.le
    have h2 : (2 : ℕ∞) ≤ P₃.height := by
      calc (2 : ℕ∞) = 1 + 1 := rfl
        _ ≤ (P₃.comap renτ.toRingHom).height + 1 := add_le_add h1 le_rfl
        _ ≤ P₃.height := hP₂_ht_add
    have h3 : (3 : ℕ∞) ≤ 2 := by
      calc (3 : ℕ∞) = 2 + 1 := rfl
        _ ≤ P₃.height + 1 := add_le_add h2 le_rfl
        _ ≤ 2 := hP₃_ht_add
    exact absurd h3 (by decide)
  exact ⟨i₁, f₁, j₂, f₂, hf₁P, hi₁, hf₂P, hj₂, hP₂_bot⟩

/-- Step 5: Residue field `E = Frac(GenJets / P)` is `FormallySmooth` over `GenericField`. -/
theorem formallySmooth_residueField_of_height_two {q : ℕ} [Fact q.Prime] [CharP Geom q]
    {ZP : Ideal GeoJets} (hZ : ZP.IsPrime) (hZht : ZP.height = 2)
    (hlen : K1_13_6.cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZ < (q : ℕ∞))
    [hP : (ZP.comap genToGeo).IsPrime] :
    Algebra.FormallySmooth GenericField
      (IsLocalRing.ResidueField (Localization.AtPrime (ZP.comap genToGeo))) := by
  classical
  obtain ⟨i₁, f₁, j₂, f₂, hf₁P, hi₁, hf₂P, hj₂, hP₂_bot⟩ :=
    exists_sep_pair_of_height_two (q := q) hZ hZht hlen
  let P : Ideal GenJets := ZP.comap genToGeo
  let L := Localization.AtPrime P
  let E := IsLocalRing.ResidueField L
  let ev : GenJets →ₐ[GenericField] E :=
    { toRingHom := (IsLocalRing.residue L).comp (algebraMap GenJets L)
      commutes' := fun c => rfl }
  have hker (g : GenJets) : ev g = 0 ↔ g ∈ P := by
    change IsLocalRing.residue L (algebraMap GenJets L g) = 0 ↔ g ∈ P
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff L P g]
  let σ : Fin 3 → Fin 4 := i₁.succAbove
  let τ : Fin 2 → Fin 3 := j₂.succAbove
  let v : Fin 2 → E := fun a => ev (MvPolynomial.X (σ (τ a)))
  have hv_indep : AlgebraicIndependent GenericField v := by
    rw [algebraicIndependent_iff]
    intro h h0
    have hEqHom : MvPolynomial.aeval v =
        ev.comp ((MvPolynomial.rename σ).comp (MvPolynomial.rename τ)) :=
      MvPolynomial.algHom_ext fun a => by simp [v]
    have heq : MvPolynomial.aeval v h = ev (MvPolynomial.rename σ (MvPolynomial.rename τ h)) :=
      AlgHom.congr_fun hEqHom h
    rw [heq, hker] at h0
    exact Ideal.mem_bot.mp (hP₂_bot ▸ h0)
  have hgen : ∀ x : E, ∃ g s : GenJets, ev s ≠ 0 ∧ x = ev g / ev s := by
    intro x
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨⟨g, ⟨s, hs⟩⟩, hz⟩ := IsLocalization.surj P.primeCompl z
    have hmul : IsLocalRing.residue L z * ev s = ev g := by
      change IsLocalRing.residue L z * IsLocalRing.residue L (algebraMap GenJets L s) =
        IsLocalRing.residue L (algebraMap GenJets L g)
      rw [← map_mul, hz]
    have hs0 : ev s ≠ 0 := fun h => hs ((hker s).mp h)
    exact ⟨g, s, hs0, eq_div_of_mul_eq hs0 hmul⟩
  haveI : Algebra.EssFiniteType GenericField E := residueFinite102 P
  exact formallySmooth_of_two_separable_steps ev hgen i₁ (finSuccAboveEquiv i₁) (finSuccAboveEquiv_self i₁)
    (finSuccAboveEquiv_succAbove i₁) j₂ (finSuccAboveEquiv j₂) (finSuccAboveEquiv_self j₂)
    (finSuccAboveEquiv_succAbove j₂) hv_indep f₁ ((hker f₁).mpr hf₁P)
    (fun h => hi₁ ((hker _).mp h)) f₂ ((hker _).mpr hf₂P)
    (fun h => hj₂ ((hker _).mp h))

/-- Opaque-`q` core of `mem_symPow_comap_of_vanishesTo`. -/
private theorem mem_symPow_comap_of_vanishesTo_aux {q : ℕ} [Fact q.Prime] [CharP Geom q]
    {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (hZht : ZP.height = 2)
    (hlen : K1_13_6.cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZ < (q : ℕ∞))
    {Q : GenJets} {r : ℕ} (hvan : VanishesTo ZP (genToGeo Q) r)
    [hP : (ZP.comap genToGeo).IsPrime] :
    MemSymbolicPower (ZP.comap genToGeo) r Q := by
  let P : Ideal GenJets := ZP.comap genToGeo
  let L := Localization.AtPrime P
  have hFS : Algebra.FormallySmooth GenericField (IsLocalRing.ResidueField L) :=
    formallySmooth_residueField_of_height_two (q := q) hZ hZht hlen
  let loc : GenJets →ₐ[GenericField] L := IsScalarTower.toAlgHom GenericField GenJets L
  have hmem_L : loc Q ∈ IsLocalRing.maximalIdeal L ^ r :=
    @local_mem_pow_of_hasse_gen GenericField L _ _ _ _ hFS 4 loc Q r fun α hα =>
      (IsLocalization.AtPrime.to_map_mem_maximal_iff L P (hasseDeriv α Q)).mpr (by
        change MvPolynomial.map (algebraMap GenericField GeoField) (hasseDeriv α Q) ∈ ZP
        rw [Koala6978.Jet4.AlgGeo.hasseDeriv_map (algebraMap GenericField GeoField) α Q]
        exact hvan α hα)
  unfold MemSymbolicPower
  simpa only [loc, IsScalarTower.coe_toAlgHom'] using hmem_L

/-- **Main Section 6.1 Export (`mem_symPow_comap_of_vanishesTo`):**
    For ANY height-2 prime `ZP : Ideal GeoJets` with `cycleLength ((ZP.comap genToGeo).map genToGeo) ZP < K1.p`,
    the residue field `E = Frac(GenJets / P)` is separably generated (hence `FormallySmooth`) over `GenericField`,
    so **`VanishesTo ZP (genToGeo Q) r → MemSymbolicPower (ZP.comap genToGeo) r Q`** for EVERY `Q : GenJets` and `r : ℕ`! -/
theorem mem_symPow_comap_of_vanishesTo {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (hZht : ZP.height = 2)
    (hlen : K1_13_6.cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZ < (K1.p : ℕ∞))
    {Q : GenJets} {r : ℕ} (hvan : VanishesTo ZP (genToGeo Q) r) :
    let P := ZP.comap genToGeo
    letI : P.IsPrime := Ideal.comap_isPrime genToGeo ZP
    MemSymbolicPower P r Q := by
  letI : ZP.IsPrime := hZ
  letI : (ZP.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo ZP
  exact mem_symPow_comap_of_vanishesTo_aux (q := K1.p) hZ hZht hlen hvan

end VanishesToSymPow

/-! ## Section 6.1b: Height-1 DVR Multiplicativity & Mixed `T1 ⊕ T2` Global Pool Bound -/

section MixedGlobalPool

/-- Characterization of symbolic powers of a principal prime `(F)` in `GenJets` (UFD):
    `algebraMap f ∈ m_P^r ↔ F ^ r ∣ f`. -/
theorem mem_maxPow_span_irred_iff {F : GenJets} (hF : Irreducible F)
    [hP : (Ideal.span ({F} : Set GenJets)).IsPrime] (r : ℕ) (f : GenJets) :
    algebraMap GenJets (Localization.AtPrime (Ideal.span ({F} : Set GenJets))) f ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span ({F} : Set GenJets)))) ^ r ↔
    F ^ r ∣ f := by
  let P : Ideal GenJets := Ideal.span ({F} : Set GenJets)
  let L := Localization.AtPrime P
  have hmax : IsLocalRing.maximalIdeal L = Ideal.span ({algebraMap GenJets L F} : Set L) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L, Ideal.map_span, Set.image_singleton]
  have hpow : (IsLocalRing.maximalIdeal L) ^ r = Ideal.span ({algebraMap GenJets L (F ^ r)} : Set L) := by
    rw [hmax, Ideal.span_singleton_pow, map_pow]
  rw [hpow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨a, ⟨s, hs⟩⟩, hzs⟩ := IsLocalization.surj P.primeCompl z
    have hmulL : algebraMap GenJets L (f * s) = algebraMap GenJets L (F ^ r * a) := by
      calc algebraMap GenJets L (f * s)
          = algebraMap GenJets L f * algebraMap GenJets L s := map_mul _ _ _
        _ = algebraMap GenJets L (F ^ r) * (z * algebraMap GenJets L s) := by rw [hz, mul_assoc]
        _ = algebraMap GenJets L (F ^ r) * algebraMap GenJets L a := by rw [hzs]
        _ = algebraMap GenJets L (F ^ r * a) := (map_mul _ _ _).symm
    have hmul : f * s = F ^ r * a :=
      IsLocalization.injective L P.primeCompl_le_nonZeroDivisors hmulL
    have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
    have hndvd_s : ¬ F ∣ s := fun hd => hs (Ideal.mem_span_singleton.mpr hd)
    have hdvd_ind : ∀ (n : ℕ) (x a' : GenJets), x * s = F ^ n * a' → F ^ n ∣ x := by
      intro n
      induction n with
      | zero => intro x _ _; simp
      | succ n ih =>
        intro x a' hEq
        have hF_mul : F ∣ x * s := ⟨F ^ n * a', by rw [hEq, pow_succ', mul_assoc]⟩
        have hF_x : F ∣ x := (hFprime.dvd_or_dvd hF_mul).resolve_right hndvd_s
        obtain ⟨x', rfl⟩ := hF_x
        have hEq' : x' * s = F ^ n * a' := mul_left_cancel₀ hF.ne_zero (by
          calc F * (x' * s) = F * x' * s := (mul_assoc _ _ _).symm
            _ = F ^ (n + 1) * a' := hEq
            _ = F * (F ^ n * a') := by rw [pow_succ', mul_assoc])
        obtain ⟨q, hq⟩ := ih x' a' hEq'
        exact ⟨q, by rw [hq, pow_succ', mul_assoc]⟩
    exact hdvd_ind r f a hmul
  · rintro ⟨q, rfl⟩
    exact ⟨algebraMap GenJets L q, map_mul _ _ _⟩

/-- **Height-1 DVR Multiplicativity:** for irreducible `F : GenJets` and nonzero `f₁, f₂`,
    `orderAtPrimeGen (Ideal.span {F}) (f₁ * f₂) = orderAtPrimeGen (Ideal.span {F}) f₁ + orderAtPrimeGen (Ideal.span {F}) f₂`. -/
theorem orderAtPrimeGen_mul_span_irred {F : GenJets} (hF : Irreducible F)
    [hP : (Ideal.span ({F} : Set GenJets)).IsPrime]
    {f₁ f₂ : GenJets} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    orderAtPrimeGen (Ideal.span ({F} : Set GenJets)) (f₁ * f₂) =
      orderAtPrimeGen (Ideal.span ({F} : Set GenJets)) f₁ +
      orderAtPrimeGen (Ideal.span ({F} : Set GenJets)) f₂ := by
  let P : Ideal GenJets := Ideal.span ({F} : Set GenJets)
  set v₁ := orderAtPrimeGen P f₁
  set v₂ := orderAtPrimeGen P f₂
  have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
  obtain ⟨g₁, hg₁⟩ := (mem_maxPow_span_irred_iff hF v₁ f₁).mp (mem_maxPow_orderAtPrimeGen P hf₁)
  obtain ⟨g₂, hg₂⟩ := (mem_maxPow_span_irred_iff hF v₂ f₂).mp (mem_maxPow_orderAtPrimeGen P hf₂)
  have hge : v₁ + v₂ ≤ orderAtPrimeGen P (f₁ * f₂) := by
    refine le_orderAtPrimeGen_of_mem_maxPow P (mul_ne_zero hf₁ hf₂) ?_
    rw [mem_maxPow_span_irred_iff hF]
    exact ⟨g₁ * g₂, by rw [hg₁, hg₂, pow_add]; ring⟩
  have hlt : orderAtPrimeGen P (f₁ * f₂) < v₁ + v₂ + 1 := by
    by_contra hnot; push_neg at hnot
    have hdvd : F ^ (v₁ + v₂ + 1) ∣ f₁ * f₂ := by
      have hmem := mem_maxPow_orderAtPrimeGen P (mul_ne_zero hf₁ hf₂)
      have hpow_le : (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ orderAtPrimeGen P (f₁ * f₂) ≤
          (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ (v₁ + v₂ + 1) :=
        Ideal.pow_le_pow_right hnot
      exact (mem_maxPow_span_irred_iff hF (v₁ + v₂ + 1) (f₁ * f₂)).mp (hpow_le hmem)
    obtain ⟨q, hq⟩ := hdvd
    have hF_g12 : F ∣ g₁ * g₂ := by
      refine ⟨q, mul_left_cancel₀ (pow_ne_zero (v₁ + v₂) hF.ne_zero) ?_⟩
      calc F ^ (v₁ + v₂) * (g₁ * g₂)
          = (F ^ v₁ * g₁) * (F ^ v₂ * g₂) := by rw [pow_add]; ring
        _ = f₁ * f₂ := by rw [← hg₁, ← hg₂]
        _ = F ^ (v₁ + v₂ + 1) * q := hq
        _ = F ^ (v₁ + v₂) * (F * q) := by rw [pow_succ, mul_assoc]
    rcases hFprime.dvd_or_dvd hF_g12 with ⟨r₁, hr₁⟩ | ⟨r₂, hr₂⟩
    · have h1 : F ^ (v₁ + 1) ∣ f₁ := ⟨r₁, by rw [hg₁, hr₁, pow_succ]; ring⟩
      exact not_mem_maxPow_orderAtPrimeGen_succ P hf₁ ((mem_maxPow_span_irred_iff hF (v₁ + 1) f₁).mpr h1)
    · have h2 : F ^ (v₂ + 1) ∣ f₂ := ⟨r₂, by rw [hg₂, hr₂, pow_succ]; ring⟩
      exact not_mem_maxPow_orderAtPrimeGen_succ P hf₂ ((mem_maxPow_span_irred_iff hF (v₂ + 1) f₂).mpr h2)
  exact le_antisymm (Nat.lt_succ_iff.mp hlt) hge

/-- Principal prime `(F)` in `GenJets` has height `≤ 1` (Krull's principal ideal theorem). -/
theorem height_span_irred_le_one {F : GenJets} (hF : Irreducible F) :
    (Ideal.span ({F} : Set GenJets)).height ≤ 1 := by
  have hP : (Ideal.span ({F} : Set GenJets)).IsPrime :=
    (Ideal.span_singleton_prime hF.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF)
  have hmin : (Ideal.span ({F} : Set GenJets)) ∈ (Ideal.span ({F} : Set GenJets)).minimalPrimes :=
    ⟨⟨hP, le_rfl⟩, fun _ hQ _ => hQ.2⟩
  exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin

/-- Associated polynomials in `GenJets` have identical `shape4`. -/
theorem shape4_of_associated {a b : GenJets} (hab : Associated a b) : shape4 a = shape4 b := by
  obtain ⟨u, rfl⟩ := hab
  have hu : (u : GenJets) ≠ 0 := Units.ne_zero u
  have hub : (shape4 (u : GenJets)).b = 0 ∧ (shape4 (u : GenJets)).j = 0 ∧ (shape4 (u : GenJets)).t = 0 := by
    have hinv : (u : GenJets) * (u⁻¹ : GenJetsˣ) = 1 := Units.mul_inv u
    obtain ⟨hb, hj, ht⟩ := shape4_mul_eq (k := GenericField) hu (Units.ne_zero u⁻¹)
    rw [hinv] at hb hj ht
    have h1b : (shape4 (1 : GenJets)).b = 0 := by
      change (1 : GenJets).totalDegree = 0; exact MvPolynomial.totalDegree_one
    have h1j : (shape4 (1 : GenJets)).j = 0 := by
      change (1 : GenJets).weightedTotalDegree (fun i : Fin 4 => i.val) = 0
      simp [MvPolynomial.weightedTotalDegree, MvPolynomial.support_one]
    have h1t : (shape4 (1 : GenJets)).t = 0 := by
      change (1 : GenJets).degreeOf 3 = 0; exact MvPolynomial.degreeOf_one _
    omega
  by_cases ha : a = 0
  · subst ha; simp
  · obtain ⟨hb, hj, ht⟩ := shape4_mul_eq (k := GenericField) ha hu
    have h1 : (shape4 a).b = (shape4 (a * (u : GenJets))).b := by omega
    have h2 : (shape4 a).j = (shape4 (a * (u : GenJets))).j := by omega
    have h3 : (shape4 a).t = (shape4 (a * (u : GenJets))).t := by omega
    cases hEq1 : shape4 a
    cases hEq2 : shape4 (a * (u : GenJets))
    rw [hEq1, hEq2] at h1 h2 h3
    dsimp only at h1 h2 h3
    subst h1; subst h2; subst h3; rfl


end MixedGlobalPool

/-! ## Section 6.2: Sub-Box Pigeonhole, `1*L` `bvpPoly` / `enextPoly`, and Generalized 5D BKK 4-Cut -/

section SubboxPigeonhole

/-- General linear-algebra sub-box pigeonhole in 4D (`GenJets`):
    if `U` is supported in `cols` and `cols.card - subCols.card < finrank U` (`subCols ⊆ cols`),
    then `∃ P ∈ U, P ≠ 0 ∧ P.support ⊆ subCols`. -/
theorem exists_subbox_poly_4D {cols subCols : Finset K1_13_2_2.JetExp}
    (hsub : subCols ⊆ cols)
    (U : Submodule GenericField GenJets)
    (hsupp : ∀ P ∈ U, P.support ⊆ cols)
    (hgt : cols.card - subCols.card < Module.finrank GenericField U) :
    ∃ P ∈ U, P ≠ 0 ∧ P.support ⊆ subCols := by
  classical
  let outSet : Finset K1_13_2_2.JetExp := cols \ subCols
  have hout_card : outSet.card = cols.card - subCols.card := Finset.card_sdiff_of_subset hsub
  let evAll : U →ₗ[GenericField] (cols → GenericField) :=
    { toFun := fun P m => P.val.coeff m.val
      map_add' := fun _ _ => by ext m; simp
      map_smul' := fun _ _ => by ext m; simp }
  have hevAll : Function.Injective evAll := fun a b h => by
    apply Subtype.ext; ext m
    by_cases hm : m ∈ cols
    · exact congrFun h ⟨m, hm⟩
    · have h1 : a.val.coeff m = 0 := MvPolynomial.notMem_support_iff.mp fun hs => hm (hsupp a.val a.property hs)
      have h2 : b.val.coeff m = 0 := MvPolynomial.notMem_support_iff.mp fun hs => hm (hsupp b.val b.property hs)
      exact h1.trans h2.symm
  haveI : Module.Finite GenericField U := Module.Finite.of_injective evAll hevAll
  let projOut : U →ₗ[GenericField] (outSet → GenericField) :=
    { toFun := fun P m => P.val.coeff m.val
      map_add' := fun _ _ => by ext m; simp
      map_smul' := fun _ _ => by ext m; simp }
  have hrk_all : ∀ {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
      {α : Type} [Fintype α] (L : V →ₗ[F] (α → F)),
      Module.finrank F V ≤ Fintype.card α + Module.finrank F (LinearMap.ker L) := by
    intro F _ V _ _ _ α _ L
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank F (LinearMap.range L) ≤ Fintype.card α := by
      have h3 := Submodule.finrank_le (LinearMap.range L)
      rwa [Module.finrank_pi (R := F)] at h3
    omega
  have hker_pos : 0 < Module.finrank GenericField (LinearMap.ker projOut) := by
    have h1 := hrk_all (F := GenericField) (V := U) (α := outSet) projOut
    rw [Fintype.card_coe] at h1
    omega
  obtain ⟨⟨P, hPU⟩, hker, hPne⟩ : ∃ x : U, x ∈ LinearMap.ker projOut ∧ x ≠ 0 := by
    by_contra hno; push_neg at hno
    have hbot : LinearMap.ker projOut = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun hx => hno x hx, fun hx => by rw [hx]; exact Submodule.zero_mem _⟩
    rw [hbot, finrank_bot] at hker_pos
    omega
  refine ⟨P, hPU, fun h0 => hPne (Subtype.ext h0), fun m hm => ?_⟩
  have hm_col : m ∈ cols := hsupp P hPU hm
  by_contra hnot
  have hz : P.coeff m = 0 := congrFun hker ⟨m, Finset.mem_sdiff.mpr ⟨hm_col, hnot⟩⟩
  exact MvPolynomial.mem_support_iff.mp hm hz

/-- Layer-sum sub-box pigeonhole: if `∑ r ∈ s, (cols.card - (subCols r).card) < ∑ r ∈ s, finrank (U r)`,
    then `∃ r ∈ s, ∃ P ∈ U r, P ≠ 0 ∧ P.support ⊆ subCols r`. -/
theorem exists_layer_subbox_4D {s : Finset ℕ} {cols : Finset K1_13_2_2.JetExp}
    (subCols : ℕ → Finset K1_13_2_2.JetExp) (hsub : ∀ r ∈ s, subCols r ⊆ cols)
    (U : ℕ → Submodule GenericField GenJets)
    (hsupp : ∀ r ∈ s, ∀ P ∈ U r, P.support ⊆ cols)
    (hgt : (∑ r ∈ s, (cols.card - (subCols r).card)) < ∑ r ∈ s, Module.finrank GenericField (U r)) :
    ∃ r ∈ s, ∃ P ∈ U r, P ≠ 0 ∧ P.support ⊆ subCols r := by
  obtain ⟨r, hrs, hrgt⟩ := Finset.exists_lt_of_sum_lt hgt
  obtain ⟨P, hPU, hP0, hPsub⟩ := exists_subbox_poly_4D (hsub r hrs) (U r) (hsupp r hrs) hrgt
  exact ⟨r, hrs, P, hPU, hP0, hPsub⟩

end SubboxPigeonhole

section BVPAndEnext

open K1_13_6_2_4 (OfDim DimLE LengthAt sectionIdeal oldEmbedding cylinder pointIdeal)
open Koala6978.Jet4 (GeoJets5Alg toGenericField5 polyToGeneric)
open Koala6978.Jet4.Descent (jetPoint5Alg evalAlg5 flowRow4To5 liftRow4To5 toAlg5
  atJet_flowRow4To5 regularAt5_flowRow4To5 allowed3_mono allowed3Row5_mono nodeCapacity_count_77)

/-- `1 * L` lifted value-section polynomial in `GeoJets5Alg` (cap `bjhLiftedCap p k`),
    matching `Jet4_Case2C.branchValuePoly`. -/
def bvpPoly (M : ℕ) (g : Row 4) (k : ℕ) (x a : K) : GeoJets5Alg :=
  (∑ i ∈ Finset.range M, MvPolynomial.C (K1_13_6_2_2.taylorScalar (embed x) i) *
      K1_13_6_2_2.generic5 (K1_13_6_2_2.padded g k i)) -
    MvPolynomial.C (K1_13_6_2_2.const (embed a)) *
      K1_13_6_2_2.generic5 (K1_13_6_2_2.denominator g k)

/-- `1 * L` lifted `taylorLength`-th derivative test polynomial in `GeoJets5Alg`
    (`K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (K1_13.taylorLength - 4))`, matching `membershipTest g`!). -/
def enextPoly (g : Row 4) : GeoJets5Alg :=
  K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (K1_13.taylorLength - 4))

private theorem allowed3_of_bent_lifted_route {p : Shape} {k : ℕ} {D : GeoJets5Alg}
    (hD : Low48BentSupport.Box (Low48BentSupport.lifted p k) D) :
    ∀ m ∈ D.support, Allowed3 (Koala6978.Jet4.Case2C.bjhLiftedCap p k) m := by
  intro m hm
  have h := hD m hm
  simp only [Low48BentLattice.Allowed, Low48BentSupport.lifted] at h
  simp only [Allowed3, Koala6978.Jet4.Case2C.bjhLiftedCap]
  refine ⟨h.1.trans (le_max_left _ _), h.2.1, le_min h.2.2.2 ?_⟩
  omega

/-- Support cap for `enextPoly g` (`Allowed3 (bjhLiftedCap p (K1_13.taylorLength - 4))`). -/
theorem enextPoly_allowed3 {p : Shape} {g : Row 4}
    (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t) (hG : InBox (K1_13.shape g) p) :
    ∀ m ∈ (enextPoly g).support, Allowed3 (Koala6978.Jet4.Case2C.bjhLiftedCap p (K1_13.taylorLength - 4)) m := by
  have hcs := Low48BentSupport.chart_support ⟨hp.1, hp.2⟩ ht hG
  have hE_eq : K1_13_6_2_2.padded g (K1_13.taylorLength - 4) K1_13.taylorLength =
      K1_13_6_2_2.numerator g (K1_13.taylorLength - 4) := by
    have := K1_13_6_2_2.padded_last g (K1_13.taylorLength - 4)
    simpa only [show K1_13.taylorLength - 4 + 4 = K1_13.taylorLength by decide] using this
  have hp' := (hcs.2 (K1_13.taylorLength - 4)).2 K1_13.taylorLength (by decide)
  rw [hE_eq] at hp'
  exact allowed3_of_bent_lifted_route hp'

/-- Support cap for `bvpPoly M g k x a` (`Allowed3 (bjhLiftedCap p k)`). -/
theorem bvpPoly_allowed3 {p : Shape} {g : Row 4}
    (hp : K1_13_7_1.Chamber p) (ht : 1 ≤ p.t) (hG : InBox (K1_13.shape g) p)
    {M k : ℕ} (hk : M ≤ k + 5) (x a : K) :
    ∀ m ∈ (bvpPoly M g k x a).support, Allowed3 (Koala6978.Jet4.Case2C.bjhLiftedCap p k) m := by
  have hcs := Low48BentSupport.chart_support ⟨hp.1, hp.2⟩ ht hG
  have hden := allowed3_of_bent_lifted_route (hcs.2 k).1
  have hpad (i : ℕ) (hi : i ≤ k + 4) := allowed3_of_bent_lifted_route ((hcs.2 k).2 i hi)
  have hmulC (c : GeoField) (D : GeoJets5Alg)
      (hD : ∀ m ∈ D.support, Allowed3 (Koala6978.Jet4.Case2C.bjhLiftedCap p k) m) :
      ∀ m ∈ (MvPolynomial.C c * D).support, Allowed3 (Koala6978.Jet4.Case2C.bjhLiftedCap p k) m := fun m hm => by
    have hs : (MvPolynomial.C c * D).support ⊆ D.support := fun u hu => by
      by_contra hnu; apply MvPolynomial.mem_support_iff.mp hu
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnu, mul_zero]
    exact hD m (hs hm)
  intro m hm
  unfold bvpPoly at hm
  rw [sub_eq_add_neg] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hs | hd
  · obtain ⟨i, hi, him⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    exact hmulC _ _ (hpad i (by have := Finset.mem_range.mp hi; omega)) m him
  · rw [MvPolynomial.support_neg] at hd
    exact hmulC _ _ hden m hd

/-- Helper: `hasseDeriv 4 S = -(1/4) * partialFlow g / separant g` over `GeoField` when `atJet g S = 0`. -/
private theorem evalAlg5_hasseDeriv4_eq {g : Row 4} {S : Polynomial Geom}
    (hg : K1_13.atJet g S = 0) (hsep : K1_13.atJet (K1_13_6.separant g) S ≠ 0) :
    K1_13_6.genericCoeffs (Polynomial.hasseDeriv 4 S) =
      -(4 : GeoField)⁻¹ * K1_13_6.genericCoeffs (K1_13.atJet (K1_13_6.partialFlow g) S) *
        (K1_13_6.genericCoeffs (K1_13.atJet (K1_13_6.separant g) S))⁻¹ := by
  have hinj : Function.Injective K1_13_6.genericCoeffs :=
    (algebraMap GenericField GeoField).injective.comp
      (IsFractionRing.injective (Polynomial Geom) GenericField)
  set sv : GeoField := K1_13_6.genericCoeffs (K1_13.atJet (K1_13_6.separant g) S)
  have hsv0 : sv ≠ 0 := fun h0 => hsep (hinj (h0.trans (map_zero _).symm))
  have hfn := K1_13_6.eval_flowNumerator g (MvPolynomial.X 3) S hg
  have hpf3 : K1_13_6.partialFlow (MvPolynomial.X 3) = 0 := by
    unfold K1_13_6.partialFlow
    have hcd : K1_13_6.coefficientDerivative (MvPolynomial.X 3 : Row 4) = 0 := by
      unfold K1_13_6.coefficientDerivative
      simp [MvPolynomial.support_X, MvPolynomial.coeff_X, Polynomial.derivative_one]
    rw [hcd, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : (3 : Fin 4) ≠ i.castSucc := by fin_cases i <;> decide
    simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne]
  have hsep3 : K1_13_6.separant (MvPolynomial.X 3) = 1 := by
    unfold K1_13_6.separant; simp [MvPolynomial.pderiv_X]
  have hfn_lhs : K1_13_6.flowNumerator g (MvPolynomial.X 3) = - K1_13_6.partialFlow g := by
    unfold K1_13_6.flowNumerator; rw [hpf3, hsep3, mul_zero, mul_one, zero_sub]
  rw [hfn_lhs] at hfn
  have hfn' : - K1_13.atJet (K1_13_6.partialFlow g) S =
      K1_13.atJet (K1_13_6.separant g) S * (K1_13.atJet (MvPolynomial.X (3 : Fin 4)) S).derivative := by
    simpa only [K1_13.atJet, map_neg] using hfn
  have hderiv3 : (K1_13.atJet (MvPolynomial.X (3 : Fin 4)) S).derivative =
      (4 : Polynomial Geom) * Polynomial.hasseDeriv 4 S := by
    have hx3 : K1_13.atJet (MvPolynomial.X (3 : Fin 4)) S = Polynomial.hasseDeriv 3 S := by
      simp [K1_13.atJet, K1_13.jet]
    have hcomp13 := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := Geom) 1 3) S
    simp only [LinearMap.comp_apply, Polynomial.hasseDeriv_one, LinearMap.smul_apply] at hcomp13
    rw [hx3, hcomp13]
    change ((Nat.choose 4 1 : ℕ) : ℕ) • Polynomial.hasseDeriv 4 S = (4 : Polynomial Geom) * Polynomial.hasseDeriv 4 S
    rw [show Nat.choose 4 1 = 4 by decide, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hderiv3] at hfn'
  have hmap := congrArg K1_13_6.genericCoeffs hfn'
  simp only [map_neg, map_mul, map_ofNat] at hmap
  have h4 : (4 : GeoField) ≠ 0 := K1_13_6_2_4_5.four_ne_zero
  apply mul_left_cancel₀ h4
  apply mul_left_cancel₀ hsv0
  let u := K1_13_6.genericCoeffs (K1_13.atJet (K1_13_6.partialFlow g) S)
  have hcalc : sv * (4 * (-(4 : GeoField)⁻¹ * u * sv⁻¹)) = -u := by
    rw [neg_mul, neg_mul, mul_neg, mul_neg]
    congr 1
    calc sv * (4 * ((4 : GeoField)⁻¹ * u * sv⁻¹))
        = (4 * (4 : GeoField)⁻¹) * (sv * sv⁻¹) * u := by ac_rfl
      _ = u := by rw [mul_inv_cancel₀ h4, mul_inv_cancel₀ hsv0, one_mul, one_mul]
  change sv * (4 * K1_13_6.genericCoeffs (Polynomial.hasseDeriv 4 S)) = sv * (4 * (-(4 : GeoField)⁻¹ * u * sv⁻¹))
  rw [hcalc]
  exact hmap.symm

private noncomputable def evRowAlg (S : Polynomial Geom) : Row 4 →+* GeoField :=
  (MvPolynomial.eval (K1_13_6_2.actualPoint S)).comp (MvPolynomial.map K1_13_6.genericCoeffs)

private theorem evRowAlg_apply (S : Polynomial Geom) (P : Row 4) :
    evRowAlg S P = K1_13_6.genericCoeffs (K1_13.atJet P S) := by
  change MvPolynomial.eval (K1_13_6_2.actualPoint S) (toGeneric P) = _
  exact (MvPolynomial.map_eval K1_13_6.genericCoeffs (K1_13.jet S) P).symm

private theorem evRowAlg_separant_isUnit {g : Row 4} {S : Polynomial Geom}
    (hsep : K1_13.atJet (K1_13_6.separant g) S ≠ 0) :
    IsUnit (evRowAlg S (K1_13_6.separant g)) := by
  have hinj : Function.Injective K1_13_6.genericCoeffs :=
    (algebraMap GenericField GeoField).injective.comp
      (IsFractionRing.injective (Polynomial Geom) GenericField)
  rw [evRowAlg_apply]
  exact isUnit_iff_ne_zero.mpr (fun h0 => hsep (hinj (h0.trans (map_zero _).symm)))

private noncomputable def chartEvAlg {g : Row 4} {S : Polynomial Geom}
    (hsep : K1_13.atJet (K1_13_6.separant g) S ≠ 0) :
    K1_13_6_2_2_2.Chart g →+* GeoField :=
  IsLocalization.Away.lift (K1_13_6.separant g) (evRowAlg_separant_isUnit hsep)

private theorem chartEvAlg_incl {g : Row 4} {S : Polynomial Geom}
    (hsep : K1_13.atJet (K1_13_6.separant g) S ≠ 0) (P : Row 4) :
    chartEvAlg hsep (K1_13_6_2_2_2.incl g P) = K1_13_6.genericCoeffs (K1_13.atJet P S) := by
  rw [chartEvAlg, IsLocalization.Away.lift_eq]
  exact evRowAlg_apply S P

private theorem chartEvAlg_inv {g : Row 4} {S : Polynomial Geom}
    (hsep : K1_13.atJet (K1_13_6.separant g) S ≠ 0) :
    chartEvAlg hsep (K1_13_6_2_2_2.invS g) =
      (K1_13_6.genericCoeffs (K1_13.atJet (K1_13_6.separant g) S))⁻¹ := by
  have hinj : Function.Injective K1_13_6.genericCoeffs :=
    (algebraMap GenericField GeoField).injective.comp
      (IsFractionRing.injective (Polynomial Geom) GenericField)
  have hsv0 : K1_13_6.genericCoeffs (K1_13.atJet (K1_13_6.separant g) S) ≠ 0 :=
    fun h0 => hsep (hinj (h0.trans (map_zero _).symm))
  apply mul_left_cancel₀ hsv0
  rw [mul_inv_cancel₀ hsv0]
  have hm := congrArg (chartEvAlg hsep) (K1_13_6_2_2_2.S_mul_invS g)
  simpa only [K1_13_6_2_2_2.S, map_mul, chartEvAlg_incl, map_one] using hm

private theorem chartEvAlg_graph {g : Row 4} {S : Polynomial Geom}
    (hg : K1_13.atJet g S = 0) (hsep : K1_13.atJet (K1_13_6.separant g) S ≠ 0) (P : Row 5) :
    chartEvAlg hsep (K1_13_6_2_2_2.graphMap g P) =
      evalAlg5 S (K1_13_6_2_2.generic5 P) := by
  have hrel4 := evalAlg5_hasseDeriv4_eq hg hsep
  have hcomp : (chartEvAlg hsep).comp (K1_13_6_2_2_2.graphMap g) =
      (MvPolynomial.eval (jetPoint5Alg S)).comp K1_13_6_2_2.generic5 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have ha : K1_13_6_2_2.lift4 (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.rename_C _ _
      change chartEvAlg hsep (K1_13_6_2_2_2.graphMap g (MvPolynomial.C a)) =
        MvPolynomial.eval (jetPoint5Alg S) (K1_13_6_2_2.generic5 (MvPolynomial.C a))
      rw [← ha, K1_13_6_2_2_2.graphMap_lift, chartEvAlg_incl, ha]
      simp [K1_13.atJet, K1_13_6_2_2.generic5]
    · intro i
      refine Fin.lastCases ?_ (fun r => ?_) i
      · have hq : K1_13_6.genericCoeffs (Polynomial.C K1_13_6_2_2_2.negQuarter) = -(4 : GeoField)⁻¹ := by
          change (K1_13_6.genericCoeffs.comp Polynomial.C) K1_13_6_2_2_2.negQuarter = _
          rw [K1_13_6_2_2_2.negQuarter, map_neg, map_inv₀, map_ofNat]
        change chartEvAlg hsep (K1_13_6_2_2_2.graphMap g (MvPolynomial.X (Fin.last 4))) =
          MvPolynomial.eval (jetPoint5Alg S) (K1_13_6_2_2.generic5 (MvPolynomial.X (Fin.last 4)))
        rw [K1_13_6_2_2_2.graphMap_X_last]
        simp only [K1_13_6_2_2_2.W, K1_13_6_2_2_2.q, K1_13_6_2_2_2.constants, RingHom.comp_apply,
          map_mul, chartEvAlg_incl, chartEvAlg_inv, K1_13.atJet, MvPolynomial.eval_C, hq]
        rw [show K1_13_6_2_2.generic5 (MvPolynomial.X (Fin.last 4)) = MvPolynomial.X (Fin.last 4) by
          simp [K1_13_6_2_2.generic5], MvPolynomial.eval_X]
        exact hrel4.symm
      · have hx : K1_13_6_2_2.lift4 (MvPolynomial.X r) = MvPolynomial.X r.castSucc := MvPolynomial.rename_X _ _
        change chartEvAlg hsep (K1_13_6_2_2_2.graphMap g (MvPolynomial.X r.castSucc)) =
          MvPolynomial.eval (jetPoint5Alg S) (K1_13_6_2_2.generic5 (MvPolynomial.X r.castSucc))
        rw [← hx, K1_13_6_2_2_2.graphMap_lift, chartEvAlg_incl, hx]
        rw [show K1_13_6_2_2.generic5 (MvPolynomial.X r.castSucc) = MvPolynomial.X r.castSucc by
          simp [K1_13_6_2_2.generic5], MvPolynomial.eval_X, K1_13.atJet, MvPolynomial.eval_X]
        unfold K1_13_6.genericCoeffs jetPoint5Alg Koala6978.Jet4.Descent.genericToAlg
          Koala6978.Jet4.jetPoint5 K1_13.jet polyToGeneric
        simp only [RingHom.comp_apply, Fin.val_castSucc]
  exact DFunLike.congr_fun hcomp P

/-- Direct evaluation of `K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g j)` at `jetPoint5Alg S`
    whenever `atJet g S = 0` and `atJet (separant g) S ≠ 0` (ZERO `Branch` needed!). -/
theorem evalAlg5_numerator_eq {g : Row 4} {S : Polynomial Geom}
    (hg : K1_13.atJet g S = 0) (hsep : K1_13.atJet (K1_13_6.separant g) S ≠ 0) (j : ℕ) :
    evalAlg5 S (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g j)) =
      K1_13_6_2_2.ordinary S (j + 4) * (K1_13_6.genericCoeffs (K1_13.atJet (K1_13_6.separant g) S)) ^ j := by
  have hinj : Function.Injective K1_13_6.genericCoeffs :=
    (algebraMap GenericField GeoField).injective.comp
      (IsFractionRing.injective (Polynomial Geom) GenericField)
  set sv : GeoField := K1_13_6.genericCoeffs (K1_13.atJet (K1_13_6.separant g) S)
  have hsv0 : sv ≠ 0 := fun h0 => hsep (hinj (h0.trans (map_zero _).symm))
  have hcn := congrArg (chartEvAlg hsep) (K1_13_6_2_2_2.compare_numerators g j)
  simp only [map_mul, map_pow, chartEvAlg_graph hg hsep, K1_13_6_2_2_2.S, chartEvAlg_incl] at hcn
  rw [K1_13_6.eval_jetNumerator g S hg (j + 4), map_mul, map_pow] at hcn
  have h2p : sv ^ (2 * (j + 4)) = sv ^ j * sv ^ (j + 8) := by
    rw [show 2 * (j + 4) = j + (j + 8) by omega, pow_add]
  change evalAlg5 S (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g j)) * sv ^ (j + 8) =
    sv ^ (2 * (j + 4)) * K1_13_6.genericCoeffs ((Polynomial.derivative^[j + 4]) S) at hcn
  rw [h2p] at hcn
  apply mul_right_cancel₀ (pow_ne_zero (j + 8) hsv0)
  unfold K1_13_6_2_2.ordinary
  rw [hcn]
  calc sv ^ j * sv ^ (j + 8) * K1_13_6.genericCoeffs ((Polynomial.derivative^[j + 4]) S)
      = (K1_13_6.genericCoeffs ((Polynomial.derivative^[j + 4]) S) * sv ^ j) * sv ^ (j + 8) := by
          rw [mul_right_comm, mul_comm (sv ^ j)]

/-- `flowRow4To5 g = liftRow4To5 (partialFlow g) + 4 * liftRow4To5 (separant g) * X 4`. -/
private theorem flowRow4To5_eq (g : Row 4) :
    flowRow4To5 g = liftRow4To5 (K1_13_6.partialFlow g) +
      MvPolynomial.C ((4 : ℕ) : Polynomial Geom) * liftRow4To5 (K1_13_6.separant g) *
        MvPolynomial.X (Fin.last 4) := by
  have hpderiv_lift : ∀ (i : Fin 4) (P : Row 4),
      MvPolynomial.pderiv i.castSucc (liftRow4To5 P) = liftRow4To5 (MvPolynomial.pderiv i P) := by
    intro i P
    induction P using MvPolynomial.induction_on with
    | C c => simp [liftRow4To5]
    | add P Q ihP ihQ => simp only [liftRow4To5, map_add] at ihP ihQ ⊢; rw [ihP, ihQ]
    | mul_X P j ih =>
      simp only [liftRow4To5, map_mul, MvPolynomial.rename_X, Derivation.leibniz, smul_eq_mul,
        MvPolynomial.pderiv_X] at ih ⊢
      rw [ih]
      by_cases hji : j = i
      · subst hji; simp [Pi.single_eq_same]
      · have hne : j.castSucc ≠ i.castSucc := mt (Fin.castSucc_injective 4).eq_iff.mp hji
        simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]
  have hcd_lift : Koala6978.Jet4.AlgGeo.coeffDerivRow (liftRow4To5 g) =
      liftRow4To5 (K1_13_6.coefficientDerivative g) := by
    have hcd_add (p q : Row 4) : K1_13_6.coefficientDerivative (p + q) =
        K1_13_6.coefficientDerivative p + K1_13_6.coefficientDerivative q := by
      apply MvPolynomial.ext; intro m
      have hcoeff_cd (r : Row 4) : (K1_13_6.coefficientDerivative r).coeff m = (r.coeff m).derivative := by
        unfold K1_13_6.coefficientDerivative
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        by_cases hm : m ∈ r.support
        · rw [Finset.sum_eq_single m (fun _ _ h => if_neg h) (fun h => absurd hm h), if_pos rfl]
        · rw [Finset.sum_eq_zero (fun s hs => if_neg (by rintro rfl; exact hm hs)),
            MvPolynomial.notMem_support_iff.mp hm, Polynomial.derivative_zero]
      rw [MvPolynomial.coeff_add, hcoeff_cd, hcoeff_cd, hcoeff_cd, MvPolynomial.coeff_add, Polynomial.derivative_add]
    have hcd_mul_X (p : Row 4) (i : Fin 4) : K1_13_6.coefficientDerivative (p * MvPolynomial.X i) =
        K1_13_6.coefficientDerivative p * MvPolynomial.X i := by
      apply MvPolynomial.ext; intro m
      have hcoeff_cd (r : Row 4) (u : Fin 4 →₀ ℕ) : (K1_13_6.coefficientDerivative r).coeff u = (r.coeff u).derivative := by
        unfold K1_13_6.coefficientDerivative
        rw [MvPolynomial.coeff_sum]
        simp only [MvPolynomial.coeff_monomial]
        by_cases hm : u ∈ r.support
        · rw [Finset.sum_eq_single u (fun _ _ h => if_neg h) (fun h => absurd hm h), if_pos rfl]
        · rw [Finset.sum_eq_zero (fun s hs => if_neg (by rintro rfl; exact hm hs)),
            MvPolynomial.notMem_support_iff.mp hm, Polynomial.derivative_zero]
      rw [hcoeff_cd (p * MvPolynomial.X i) m, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
      split_ifs with h
      · rw [hcoeff_cd p (m - Finsupp.single i 1)]
      · simp
    induction g using MvPolynomial.induction_on with
    | C c =>
      unfold liftRow4To5 K1_13_6.coefficientDerivative
      rw [MvPolynomial.rename_C, Koala6978.Jet4.AlgGeo.coeffDerivRow_C]
      by_cases hc0 : c = 0
      · subst hc0; simp
      · have hCeq : (MvPolynomial.C c : Row 4) = MvPolynomial.monomial 0 c := rfl
        rw [hCeq, MvPolynomial.support_monomial, if_neg hc0, Finset.sum_singleton,
          MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.rename_monomial, Finsupp.mapDomain_zero]
        rfl
    | add p q ihp ihq =>
      simp only [liftRow4To5, map_add, Koala6978.Jet4.AlgGeo.coeffDerivRow_add] at ihp ihq ⊢
      rw [hcd_add, map_add, ihp, ihq]
    | mul_X p i ih =>
      simp only [liftRow4To5, map_mul, MvPolynomial.rename_X, Koala6978.Jet4.AlgGeo.coeffDerivRow_mul,
        Koala6978.Jet4.AlgGeo.coeffDerivRow_X, mul_zero, add_zero] at ih ⊢
      rw [hcd_mul_X, map_mul, MvPolynomial.rename_X, ih]
  unfold flowRow4To5 Koala6978.Jet4.AlgGeo.partialFlow5 K1_13_6.partialFlow
  rw [hcd_lift, Fin.sum_univ_castSucc, ← add_assoc]
  have hlift_add : liftRow4To5 (K1_13_6.coefficientDerivative g +
      ∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
        MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc g) =
      liftRow4To5 (K1_13_6.coefficientDerivative g) +
      ∑ i : Fin 3, liftRow4To5 (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
        MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc g) := by
    unfold liftRow4To5; rw [map_add, map_sum]
  rw [hlift_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold liftRow4To5
    rw [map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
      ← liftRow4To5, hpderiv_lift, Polynomial.C_eq_natCast]
    change _ * (MvPolynomial.X i.castSucc.succ) = _
    have hsucc : i.castSucc.succ = i.succ.castSucc := by ext; simp
    rw [hsucc, mul_right_comm]; simp only [Fin.val_castSucc]; rfl
  · rw [hpderiv_lift]; rfl

private noncomputable def quotRow5 {C : Ideal GeoJets5Alg} [C.IsPrime] :
    Row 4 →+* FractionRing (GeoJets5Alg ⧸ C) :=
  ((algebraMap (GeoJets5Alg ⧸ C) (FractionRing (GeoJets5Alg ⧸ C))).comp (Ideal.Quotient.mk C)).comp
    (oldEmbedding.comp (MvPolynomial.map K1_13_6.genericCoeffs))

private theorem quotRow5_apply {C : Ideal GeoJets5Alg} [C.IsPrime] (P : Row 4) :
    quotRow5 (C := C) P =
      algebraMap (GeoJets5Alg ⧸ C) (FractionRing (GeoJets5Alg ⧸ C))
        (Ideal.Quotient.mk C (oldEmbedding (toGeneric P))) := rfl

private theorem quotRow5_sep_isUnit {g : Row 4} {C : Ideal GeoJets5Alg} [C.IsPrime]
    (hsep : oldEmbedding (toGeneric (K1_13_6.separant g)) ∉ C) :
    IsUnit (quotRow5 (C := C) (K1_13_6.separant g)) := by
  rw [quotRow5_apply, isUnit_iff_ne_zero]
  intro h0
  have h1 : Ideal.Quotient.mk C (oldEmbedding (toGeneric (K1_13_6.separant g))) = 0 :=
    IsFractionRing.injective (GeoJets5Alg ⧸ C) (FractionRing (GeoJets5Alg ⧸ C))
      (h0.trans (map_zero _).symm)
  exact hsep (Ideal.Quotient.eq_zero_iff_mem.mp h1)

private noncomputable def chartQuotAlg {g : Row 4} {C : Ideal GeoJets5Alg} [C.IsPrime]
    (hsep : oldEmbedding (toGeneric (K1_13_6.separant g)) ∉ C) :
    K1_13_6_2_2_2.Chart g →+* FractionRing (GeoJets5Alg ⧸ C) :=
  IsLocalization.Away.lift (K1_13_6.separant g) (quotRow5_sep_isUnit hsep)

private theorem chartQuotAlg_incl {g : Row 4} {C : Ideal GeoJets5Alg} [C.IsPrime]
    (hsep : oldEmbedding (toGeneric (K1_13_6.separant g)) ∉ C) (P : Row 4) :
    chartQuotAlg hsep (K1_13_6_2_2_2.incl g P) =
      algebraMap (GeoJets5Alg ⧸ C) (FractionRing (GeoJets5Alg ⧸ C))
        (Ideal.Quotient.mk C (oldEmbedding (toGeneric P))) := by
  rw [chartQuotAlg, IsLocalization.Away.lift_eq]; rfl

private theorem chartQuotAlg_inv {g : Row 4} {C : Ideal GeoJets5Alg} [C.IsPrime]
    (hsep : oldEmbedding (toGeneric (K1_13_6.separant g)) ∉ C) :
    chartQuotAlg hsep (K1_13_6_2_2_2.invS g) =
      (algebraMap (GeoJets5Alg ⧸ C) (FractionRing (GeoJets5Alg ⧸ C))
        (Ideal.Quotient.mk C (oldEmbedding (toGeneric (K1_13_6.separant g)))))⁻¹ := by
  have hsv0 : algebraMap (GeoJets5Alg ⧸ C) (FractionRing (GeoJets5Alg ⧸ C))
      (Ideal.Quotient.mk C (oldEmbedding (toGeneric (K1_13_6.separant g)))) ≠ 0 :=
    isUnit_iff_ne_zero.mp (quotRow5_sep_isUnit hsep)
  apply mul_left_cancel₀ hsv0
  rw [mul_inv_cancel₀ hsv0]
  have hm := congrArg (chartQuotAlg hsep) (K1_13_6_2_2_2.S_mul_invS g)
  simpa only [K1_13_6_2_2_2.S, map_mul, chartQuotAlg_incl, map_one] using hm

/-- **Exact Bridge (`enextPoly ↔ membershipTest`):** on any prime `C : Ideal GeoJets5Alg` containing
    `flowRow4To5 g` and not `separant g`, `enextPoly g ∈ C ↔ toGeneric (membershipTest g) ∈ C.comap oldEmbedding`! -/
theorem enextPoly_mem_iff_membershipTest_mem {g : Row 4} {C : Ideal GeoJets5Alg} [C.IsPrime]
    (hflow : toAlg5 (toGenericField5 (flowRow4To5 g)) ∈ C)
    (hsep : oldEmbedding (toGeneric (K1_13_6.separant g)) ∉ C) :
    enextPoly g ∈ C ↔ toGeneric (K1_13_6.membershipTest g) ∈ C.comap oldEmbedding := by
  let qC : GeoJets5Alg →+* FractionRing (GeoJets5Alg ⧸ C) :=
    (algebraMap (GeoJets5Alg ⧸ C) (FractionRing (GeoJets5Alg ⧸ C))).comp (Ideal.Quotient.mk C)
  have hqC_zero (D : GeoJets5Alg) : qC D = 0 ↔ D ∈ C := by
    constructor
    · intro h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp
        (IsFractionRing.injective (GeoJets5Alg ⧸ C) (FractionRing (GeoJets5Alg ⧸ C)) (h0.trans (map_zero _).symm))
    · intro hD
      change algebraMap (GeoJets5Alg ⧸ C) (FractionRing (GeoJets5Alg ⧸ C)) (Ideal.Quotient.mk C D) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hD, map_zero]
  have hmap_lift (P : Row 4) :
      toAlg5 (toGenericField5 (liftRow4To5 P)) = oldEmbedding (toGeneric P) := by
    change MvPolynomial.map _ (MvPolynomial.map _ (MvPolynomial.rename Fin.castSucc P)) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.map _ P)
    rw [MvPolynomial.map_rename, MvPolynomial.map_rename, MvPolynomial.map_map]
    rfl
  have hgen5_eq (P : Row 5) :
      K1_13_6_2_2.generic5 P = toAlg5 (toGenericField5 P) := by
    change MvPolynomial.map K1_13_6.genericCoeffs P = MvPolynomial.map _ (MvPolynomial.map _ P)
    rw [MvPolynomial.map_map]; rfl
  have hsv0 : qC (oldEmbedding (toGeneric (K1_13_6.separant g))) ≠ 0 :=
    fun h0 => hsep ((hqC_zero _).mp h0)
  have h4ne : (4 : FractionRing (GeoJets5Alg ⧸ C)) ≠ 0 := by
    have h4g : (4 : GeoField) ≠ 0 := K1_13_6_2_4_5.four_ne_zero
    intro h0
    have h4c : MvPolynomial.C (4 : GeoField) ∈ C := (hqC_zero _).mp (by simpa only [map_ofNat] using h0)
    have h1c : (1 : GeoJets5Alg) ∈ C := by
      have : (1 : GeoJets5Alg) = MvPolynomial.C (4 : GeoField)⁻¹ * MvPolynomial.C (4 : GeoField) := by
        rw [← map_mul, inv_mul_cancel₀ h4g, map_one]
      rw [this]; exact C.mul_mem_left _ h4c
    exact Ideal.IsPrime.ne_top ‹C.IsPrime› (Ideal.eq_top_of_isUnit_mem C h1c isUnit_one)
  have hX4 : qC (MvPolynomial.X (Fin.last 4)) =
      -(4 : FractionRing (GeoJets5Alg ⧸ C))⁻¹ *
        qC (oldEmbedding (toGeneric (K1_13_6.partialFlow g))) *
        (qC (oldEmbedding (toGeneric (K1_13_6.separant g))))⁻¹ := by
    have hfl0 : qC (toAlg5 (toGenericField5 (flowRow4To5 g))) = 0 := (hqC_zero _).mpr hflow
    rw [flowRow4To5_eq, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      hmap_lift, hmap_lift] at hfl0
    have hC4 : toAlg5 (toGenericField5 (MvPolynomial.C ((4 : ℕ) : Polynomial Geom))) = (4 : GeoJets5Alg) := by
      rw [toAlg5, toGenericField5, MvPolynomial.map_C, MvPolynomial.map_C, map_natCast, map_natCast,
        map_natCast, Nat.cast_ofNat]
    have hX4' : toAlg5 (toGenericField5 (MvPolynomial.X (Fin.last 4))) = MvPolynomial.X (Fin.last 4) := by
      simp [toAlg5, toGenericField5]
    rw [hC4, hX4', map_add, map_mul, map_mul, map_ofNat] at hfl0
    apply mul_left_cancel₀ h4ne
    apply mul_left_cancel₀ hsv0
    have h1 : qC (oldEmbedding (toGeneric (K1_13_6.separant g))) * (4 * qC (MvPolynomial.X (Fin.last 4))) =
        - qC (oldEmbedding (toGeneric (K1_13_6.partialFlow g))) := by
      have := eq_neg_of_add_eq_zero_right hfl0
      calc qC (oldEmbedding (toGeneric (K1_13_6.separant g))) * (4 * qC (MvPolynomial.X (Fin.last 4)))
          = 4 * qC (oldEmbedding (toGeneric (K1_13_6.separant g))) * qC (MvPolynomial.X (Fin.last 4)) := by
              rw [mul_left_comm, mul_assoc]
        _ = - qC (oldEmbedding (toGeneric (K1_13_6.partialFlow g))) := this
    rw [h1]
    set u := qC (oldEmbedding (toGeneric (K1_13_6.partialFlow g)))
    set s := qC (oldEmbedding (toGeneric (K1_13_6.separant g)))
    rw [neg_mul, neg_mul, mul_neg, mul_neg]
    congr 1
    calc u = (4 * (4 : FractionRing (GeoJets5Alg ⧸ C))⁻¹) * (s * s⁻¹) * u := by
            rw [mul_inv_cancel₀ h4ne, mul_inv_cancel₀ hsv0, one_mul, one_mul]
      _ = s * (4 * ((4 : FractionRing (GeoJets5Alg ⧸ C))⁻¹ * u * s⁻¹)) := by ac_rfl
  have hcomp : (chartQuotAlg hsep).comp (K1_13_6_2_2_2.graphMap g) = qC.comp K1_13_6_2_2.generic5 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have ha : K1_13_6_2_2.lift4 (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.rename_C _ _
      change chartQuotAlg hsep (K1_13_6_2_2_2.graphMap g (MvPolynomial.C a)) =
        qC (K1_13_6_2_2.generic5 (MvPolynomial.C a))
      rw [← ha, K1_13_6_2_2_2.graphMap_lift, chartQuotAlg_incl, ha]
      simp [qC, oldEmbedding, toGeneric, K1_13_6_2_2.generic5]
    · intro i
      refine Fin.lastCases ?_ (fun r => ?_) i
      · have hq : qC (oldEmbedding (toGeneric (MvPolynomial.C (Polynomial.C K1_13_6_2_2_2.negQuarter)))) =
            -(4 : FractionRing (GeoJets5Alg ⧸ C))⁻¹ := by
          have h1 : K1_13_6.genericCoeffs (Polynomial.C K1_13_6_2_2_2.negQuarter) = -(4 : GeoField)⁻¹ := by
            change (K1_13_6.genericCoeffs.comp Polynomial.C) K1_13_6_2_2_2.negQuarter = _
            rw [K1_13_6_2_2_2.negQuarter, map_neg, map_inv₀, map_ofNat]
          have h2 : oldEmbedding (toGeneric (MvPolynomial.C (Polynomial.C K1_13_6_2_2_2.negQuarter))) =
              MvPolynomial.C (-(4 : GeoField)⁻¹) := by
            rw [toGeneric, MvPolynomial.map_C, h1]
            exact MvPolynomial.rename_C _ _
          rw [h2]
          change (qC.comp MvPolynomial.C) (-(4 : GeoField)⁻¹) = _
          rw [map_neg, map_inv₀, map_ofNat]
        change chartQuotAlg hsep (K1_13_6_2_2_2.graphMap g (MvPolynomial.X (Fin.last 4))) =
          qC (K1_13_6_2_2.generic5 (MvPolynomial.X (Fin.last 4)))
        rw [K1_13_6_2_2_2.graphMap_X_last]
        simp only [K1_13_6_2_2_2.W, K1_13_6_2_2_2.q, K1_13_6_2_2_2.constants, RingHom.comp_apply,
          map_mul, chartQuotAlg_incl, chartQuotAlg_inv]
        change qC (oldEmbedding (toGeneric (MvPolynomial.C (Polynomial.C K1_13_6_2_2_2.negQuarter)))) *
          qC (oldEmbedding (toGeneric (K1_13_6.partialFlow g))) *
          (qC (oldEmbedding (toGeneric (K1_13_6.separant g))))⁻¹ = _
        rw [hq, show K1_13_6_2_2.generic5 (MvPolynomial.X (Fin.last 4)) = MvPolynomial.X (Fin.last 4) by
          simp [K1_13_6_2_2.generic5]]
        exact hX4.symm
      · have hx : K1_13_6_2_2.lift4 (MvPolynomial.X r) = MvPolynomial.X r.castSucc := MvPolynomial.rename_X _ _
        change chartQuotAlg hsep (K1_13_6_2_2_2.graphMap g (MvPolynomial.X r.castSucc)) =
          qC (K1_13_6_2_2.generic5 (MvPolynomial.X r.castSucc))
        rw [← hx, K1_13_6_2_2_2.graphMap_lift, chartQuotAlg_incl, hx]
        simp [qC, oldEmbedding, toGeneric, K1_13_6_2_2.generic5]
  have hcn := congrArg (chartQuotAlg hsep) (K1_13_6_2_2_2.compare_numerators g (K1_13.taylorLength - 4))
  simp only [map_mul, map_pow, K1_13_6_2_2_2.S, chartQuotAlg_incl] at hcn
  have h0 := DFunLike.congr_fun hcomp (K1_13_6_2_2.numerator g (K1_13.taylorLength - 4))
  dsimp only [RingHom.comp_apply] at h0
  rw [h0] at hcn
  have htl : K1_13.taylorLength - 4 + 4 = K1_13.taylorLength := by decide
  rw [htl] at hcn
  change qC (enextPoly g) * (qC (oldEmbedding (toGeneric (K1_13_6.separant g)))) ^ (K1_13.taylorLength - 4 + 8) =
    qC (oldEmbedding (toGeneric (K1_13_6.membershipTest g))) at hcn
  rw [Ideal.mem_comap, ← hqC_zero, ← hqC_zero, ← hcn, mul_eq_zero]
  exact ⟨Or.inl, fun h => h.resolve_right (pow_ne_zero _ hsv0)⟩

/-- `evalAlg5 (extend S) (enextPoly g) = 0` for every `S` of degree `< K1_13.taylorLength` on `g = 0, separant g ≠ 0`! -/
theorem evalAlg5_enextPoly_eq_zero {g : Row 4} {S : Polynomial K} (hS : S.natDegree < K1_13.taylorLength)
    (hg : K1_13.atJet g (extend S) = 0) (hsep : K1_13.atJet (K1_13_6.separant g) (extend S) ≠ 0) :
    evalAlg5 (extend S) (enextPoly g) = 0 := by
  unfold enextPoly
  rw [evalAlg5_numerator_eq hg hsep]
  have hzero : K1_13_6_2_2.ordinary (extend S) (K1_13.taylorLength - 4 + 4) = 0 := by
    unfold K1_13_6_2_2.ordinary
    rw [show K1_13.taylorLength - 4 + 4 = K1_13.taylorLength by decide,
      Polynomial.iterate_derivative_eq_zero (by rw [Polynomial.natDegree_map]; exact hS), map_zero]
  rw [hzero, zero_mul]

/-- Value-section iff for `bvpPoly 133439 g 133442 x a` (ZERO `Branch` needed!). -/
theorem evalAlg5_bvpPoly_iff {g : Row 4} {S : Polynomial K} (hS : S.natDegree < 133439)
    (hg : K1_13.atJet g (extend S) = 0) (hsep : K1_13.atJet (K1_13_6.separant g) (extend S) ≠ 0)
    (x a : K) :
    evalAlg5 (extend S) (bvpPoly 133439 g 133442 x a) = 0 ↔ S.eval x = a := by
  have hinj : Function.Injective K1_13_6.genericCoeffs :=
    (algebraMap GenericField GeoField).injective.comp
      (IsFractionRing.injective (Polynomial Geom) GenericField)
  let sv : GeoField := K1_13_6.genericCoeffs (K1_13.atJet (K1_13_6.separant g) (extend S))
  have hsv0 : sv ≠ 0 := fun h0 => hsep (hinj (h0.trans (map_zero _).symm))
  have hev_lift4 (P : Row 4) :
      evalAlg5 (extend S) (K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 P)) =
        K1_13_6.genericCoeffs (K1_13.atJet P (extend S)) := by
    change MvPolynomial.eval (jetPoint5Alg (extend S))
        (MvPolynomial.map K1_13_6.genericCoeffs (MvPolynomial.rename Fin.castSucc P)) = _
    rw [MvPolynomial.map_rename]
    have hpt : ∀ Q : GeoJets, MvPolynomial.eval (jetPoint5Alg (extend S)) (oldEmbedding Q) =
        MvPolynomial.eval (K1_13_6_2.actualPoint (extend S)) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp [oldEmbedding]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, map_mul, hp]; congr 1
        change MvPolynomial.eval (jetPoint5Alg (extend S)) (MvPolynomial.rename Fin.castSucc (MvPolynomial.X i)) =
          MvPolynomial.eval (K1_13_6_2.actualPoint (extend S)) (MvPolynomial.X i)
        rw [MvPolynomial.rename_X, MvPolynomial.eval_X, MvPolynomial.eval_X]
        rfl
    change MvPolynomial.eval (jetPoint5Alg (extend S)) (oldEmbedding (toGeneric P)) = _
    rw [hpt]
    exact (MvPolynomial.map_eval K1_13_6.genericCoeffs (K1_13.jet (extend S)) P).symm
  have hev_den (m : ℕ) :
      evalAlg5 (extend S) (K1_13_6_2_2.generic5 (K1_13_6_2_2.denominator g m)) = sv ^ m := by
    rw [K1_13_6_2_2.denominator, map_pow, map_pow, hev_lift4]
  have hev_pad (i : ℕ) (hi : i ≤ 133442 + 4) :
      evalAlg5 (extend S) (K1_13_6_2_2.generic5 (K1_13_6_2_2.padded g 133442 i)) =
        K1_13_6_2_2.ordinary (extend S) i * sv ^ 133442 := by
    by_cases hi4 : i < 4
    · rw [K1_13_6_2_2.padded, dite_eq_left hi4]
      simp only [map_mul, MvPolynomial.map_C, MvPolynomial.eval_C, hev_lift4, hev_den]
      have hx : K1_13.atJet (MvPolynomial.X ⟨i, hi4⟩) (extend S) = Polynomial.hasseDeriv i (extend S) := by
        simp [K1_13.atJet, K1_13.jet]
      rw [hx, K1_13_6_2_2.ordinary, K1_13_6_2_2.ordinary_eq_hasse, map_mul]
      simp [Polynomial.C_eq_natCast]
    · rw [K1_13_6_2_2.padded, dite_eq_right hi4]
      simp only [map_mul, hev_den]
      let j := i - 4
      have hj : j + 4 = i := by dsimp only [j]; omega
      have hjk : j ≤ 133442 := by omega
      rw [evalAlg5_numerator_eq hg hsep j, hj, mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
  have hsum :
      (∑ i ∈ Finset.range 133439,
        evalAlg5 (extend S) (MvPolynomial.C (K1_13_6_2_2.taylorScalar (embed x) i) *
          K1_13_6_2_2.generic5 (K1_13_6_2_2.padded g 133442 i))) =
        K1_13_6_2_2.const ((extend S).eval (embed x)) * sv ^ 133442 := by
    have hd : (Polynomial.taylor K1_13_6_2_2.centre ((extend S).map K1_13_6_2_2.const)).natDegree < 133439 := by
      rw [Polynomial.natDegree_taylor, Polynomial.natDegree_map]
      exact Polynomial.natDegree_map_le.trans_lt hS
    have htay :
        (∑ i ∈ Finset.range 133439,
          K1_13_6_2_2.taylorScalar (embed x) i * K1_13_6_2_2.ordinary (extend S) i) =
          K1_13_6_2_2.const ((extend S).eval (embed x)) := by
      rw [← Polynomial.eval_map_apply K1_13_6_2_2.const (embed x),
        ← Polynomial.taylor_eval_sub K1_13_6_2_2.centre, Polynomial.eval_eq_sum_range' hd]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hcent (P : Polynomial Geom) :
          (P.map K1_13_6_2_2.const).eval K1_13_6_2_2.centre = K1_13_6.genericCoeffs P := by
        rw [Polynomial.eval_map]
        simpa only [Polynomial.eval₂_C_X] using
          (Polynomial.hom_eval₂ P Polynomial.C K1_13_6.genericCoeffs Polynomial.X).symm
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, hcent]
      have hord : K1_13_6_2_2.ordinary (extend S) i =
          (i.factorial : GeoField) * K1_13_6.genericCoeffs (Polynomial.hasseDeriv i (extend S)) := by
        unfold K1_13_6_2_2.ordinary
        rw [K1_13_6_2_2.ordinary_eq_hasse, map_mul, Polynomial.C_eq_natCast, map_natCast]
      have hn : i < K1.p := (Finset.mem_range.mp hi).trans_le (by decide : 133439 ≤ K1.p)
      rw [hord, K1_13_6_2_2.taylorScalar]
      calc _ = ((i.factorial : GeoField)⁻¹ * (i.factorial : GeoField)) *
            (K1_13_6.genericCoeffs (Polynomial.hasseDeriv i (extend S)) *
              (K1_13_6_2_2.const (embed x) - K1_13_6_2_2.centre) ^ i) := by ac_rfl
        _ = _ := by rw [inv_mul_cancel₀ (K1_13_6_2_2.factorial_ne_zero hn), one_mul]
    rw [← htay, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hki : i ≤ 133442 + 4 := by have := Finset.mem_range.mp hi; omega
    rw [map_mul, hev_pad i hki, evalAlg5, MvPolynomial.eval_C, mul_assoc]
  have hsub_ev : evalAlg5 (extend S) (bvpPoly 133439 g 133442 x a) =
      (K1_13_6_2_2.const ((extend S).eval (embed x)) - K1_13_6_2_2.const (embed a)) * sv ^ 133442 := by
    unfold bvpPoly
    rw [map_sub, map_sum, hsum, map_mul, hev_den, evalAlg5, MvPolynomial.eval_C, sub_mul]
  rw [hsub_ev, Polynomial.eval_map_apply, mul_eq_zero,
    or_iff_left (pow_ne_zero 133442 hsv0), sub_eq_zero]
  exact ⟨fun he => embed.injective (K1_13_6_2_2.const.injective he),
    fun he => congrArg (K1_13_6_2_2.const.comp embed) he⟩

end BVPAndEnext

section BKK4Cut5DGen

open K1_13_6_2_4 (OfDim DimLE LengthAt sectionIdeal oldEmbedding cylinder pointIdeal)
open Koala6978.Jet4 (GeoJets5Alg toGenericField5 polyToGeneric)
open Koala6978.Jet4.AlgGeo (mem_maximalIdeal_pow_of_vanishesTo principalCut_cycleLength_ge)
open Koala6978.Jet4.Descent (jetPoint5Alg evalAlg5 flowRow4To5 liftRow4To5 toAlg5
  atJet_flowRow4To5 regularAt5_flowRow4To5 allowed3_mono allowed3Row5_mono nodeCapacity_count_77)

open Koala6978.Jet4.Case2C (mixedDegree6_nonneg)

private theorem atJet_eq_zero_of_orderAt_r {n : ℕ} {P : K1_13.Row n} {S : Polynomial Geom} {r : ℕ}
    (hord : K1_13.OrderAt P S r) (hr : 0 < r) : K1_13.atJet P S = 0 := by
  have h0 : (0 : Fin n →₀ ℕ) ∉ (K1_13.shiftJet P S).support := by
    intro hm
    have hle := hord 0 hm
    have hz : (0 : Fin n →₀ ℕ).sum (fun _ c => c) = 0 := by simp
    omega
  have hc0 : (K1_13.shiftJet P S).coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
  have hev : K1_13.atJet P S = (K1_13.shiftJet P S).coeff 0 := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    clear h0 hc0 hord
    induction P using MvPolynomial.induction_on with
    | C c => simp [K1_13.shiftJet, K1_13.atJet]
    | add p q ihp ihq =>
      simp only [K1_13.shiftJet, K1_13.atJet, MvPolynomial.eval₂_add, map_add] at ihp ihq ⊢
      rw [ihp, ihq]
    | mul_X p i ih =>
      simp only [K1_13.shiftJet, K1_13.atJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Pi.zero_apply, zero_add] at ih ⊢
      rw [ih]
  rw [hev, hc0]

private theorem mapDomain_castSucc_apply_r (m : Fin 4 →₀ ℕ) (i : Fin 4) :
    (m.mapDomain Fin.castSucc) i.castSucc = m i := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
    Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact Finsupp.single_eq_of_ne (fun h => hji (Fin.castSucc_injective 4 h.symm))
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private theorem mapDomain_castSucc_last_r (m : Fin 4 →₀ ℕ) :
    (m.mapDomain Fin.castSucc) (4 : Fin 5) = 0 := by
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

private theorem support_rename_castSucc_subset_r {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin 4) R) :
    (MvPolynomial.rename Fin.castSucc P).support ⊆ P.support.image (Finsupp.mapDomain Fin.castSucc) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  by_cases hm4 : m (4 : Fin 5) = 0
  · let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
    have hmu : u.mapDomain Fin.castSucc = m := by
      ext i; fin_cases i
      · exact mapDomain_castSucc_apply_r u 0
      · exact mapDomain_castSucc_apply_r u 1
      · exact mapDomain_castSucc_apply_r u 2
      · exact mapDomain_castSucc_apply_r u 3
      · change (u.mapDomain Fin.castSucc) (4 : Fin 5) = m (4 : Fin 5)
        rw [mapDomain_castSucc_last_r]; exact hm4.symm
    rw [← hmu, MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4)] at hm
    exact Finset.mem_image.mpr ⟨u, MvPolynomial.mem_support_iff.mpr hm, hmu⟩
  · exfalso; apply hm
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, if_neg]
    intro heq
    have h4 := congrArg (fun e : Fin 5 →₀ ℕ => e (4 : Fin 5)) heq
    rw [mapDomain_castSucc_last_r] at h4
    exact hm4 h4.symm

private theorem oldEmbedding_hasseDeriv_r (α : Fin 4 →₀ ℕ) (P : GeoJets) :
    oldEmbedding (hasseDeriv α P) =
      hasseDeriv (α.mapDomain Fin.castSucc) (oldEmbedding P) := by
  ext m
  rw [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv]
  by_cases hm4 : m (4 : Fin 5) = 0
  · let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
    have hmu : u.mapDomain Fin.castSucc = m := by
      ext i; fin_cases i
      · exact mapDomain_castSucc_apply_r u 0
      · exact mapDomain_castSucc_apply_r u 1
      · exact mapDomain_castSucc_apply_r u 2
      · exact mapDomain_castSucc_apply_r u 3
      · change (u.mapDomain Fin.castSucc) (4 : Fin 5) = m (4 : Fin 5)
        rw [mapDomain_castSucc_last_r]; exact hm4.symm
    have hmuα : (u + α).mapDomain Fin.castSucc = m + α.mapDomain Fin.castSucc := by
      rw [Finsupp.mapDomain_add, hmu]
    rw [← hmu]
    have hm1 : (oldEmbedding (hasseDeriv α P)).coeff (u.mapDomain Fin.castSucc) = (hasseDeriv α P).coeff u :=
      MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4) _ _
    have hm2 : (oldEmbedding P).coeff (u.mapDomain Fin.castSucc + α.mapDomain Fin.castSucc) = P.coeff (u + α) := by
      rw [← Finsupp.mapDomain_add]
      exact MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4) _ _
    rw [hm1, hm2, Koala6978.Jet4.AlgGeo.coeff_hasseDeriv]
    congr 1
    have hnat : (∏ i : Fin 4, (u i + α i).choose (α i)) =
        ∏ i : Fin 5, ((u.mapDomain Fin.castSucc) i + (α.mapDomain Fin.castSucc) i).choose
          ((α.mapDomain Fin.castSucc) i) := by
      rw [Fin.prod_univ_four, Fin.prod_univ_five]
      have hu0 : (u.mapDomain Fin.castSucc) (0 : Fin 5) = u 0 := mapDomain_castSucc_apply_r u 0
      have hu1 : (u.mapDomain Fin.castSucc) (1 : Fin 5) = u 1 := mapDomain_castSucc_apply_r u 1
      have hu2 : (u.mapDomain Fin.castSucc) (2 : Fin 5) = u 2 := mapDomain_castSucc_apply_r u 2
      have hu3 : (u.mapDomain Fin.castSucc) (3 : Fin 5) = u 3 := mapDomain_castSucc_apply_r u 3
      have hα0 : (α.mapDomain Fin.castSucc) (0 : Fin 5) = α 0 := mapDomain_castSucc_apply_r α 0
      have hα1 : (α.mapDomain Fin.castSucc) (1 : Fin 5) = α 1 := mapDomain_castSucc_apply_r α 1
      have hα2 : (α.mapDomain Fin.castSucc) (2 : Fin 5) = α 2 := mapDomain_castSucc_apply_r α 2
      have hα3 : (α.mapDomain Fin.castSucc) (3 : Fin 5) = α 3 := mapDomain_castSucc_apply_r α 3
      rw [hu0, hu1, hu2, hu3, hα0, hα1, hα2, hα3, mapDomain_castSucc_last_r, mapDomain_castSucc_last_r]
      simp only [Nat.add_zero, Nat.choose_zero_right, mul_one]
    have hnat' : (∏ i : Fin 4, ((u + α) i).choose (α i)) =
        ∏ i : Fin 5, (((u.mapDomain Fin.castSucc) + (α.mapDomain Fin.castSucc)) i).choose
          ((α.mapDomain Fin.castSucc) i) := by
      simpa only [Finsupp.add_apply] using hnat
    exact congrArg (Nat.cast : ℕ → GeoField) hnat'
  · have hzero (Q : GeoJets) (e : Fin 5 →₀ ℕ) (he : e (4 : Fin 5) ≠ 0) : (oldEmbedding Q).coeff e = 0 := by
      by_contra hne
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (support_rename_castSucc_subset_r Q (MvPolynomial.mem_support_iff.mpr hne))
      have h4 := congrArg (fun f : Fin 5 →₀ ℕ => f (4 : Fin 5)) hu
      rw [mapDomain_castSucc_last_r] at h4
      exact he h4.symm
    rw [hzero (hasseDeriv α P) m hm4,
      hzero P (m + α.mapDomain Fin.castSucc) (by simp [Finsupp.add_apply, mapDomain_castSucc_last_r, hm4]),
      mul_zero]

private theorem point_degree6_r (B : Low48BentCycle.Family) [∀ i, Finite (B i)]
    (z : Fin 5 → GeoField) : mixedDegree6 B (pointIdeal z) ∅ = 1 := by
  rw [Koala6978.Jet4.Case2C.mixedDegree6_empty]
  let A := Low48BentCycle.diagonalExponents B (K1_13_6_2_4_1.positiveDiagonal ∅)
  let φ := (MvPolynomial.aeval z).comp (MvPolynomial.monomialMap GeoField A)
  have hφ : Function.Surjective φ := fun a => ⟨MvPolynomial.C a, φ.commutes a⟩
  have heq : (pointIdeal z).comap (MvPolynomial.monomialMap GeoField A) = RingHom.ker φ := rfl
  let e := Ideal.quotientKerAlgEquivOfSurjective hφ
  let _ := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  unfold Low48BentCycle.mixedDegree
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, tsub_self,
    pow_zero, one_mul, div_one]
  change (MvPolynomial.affineHilbertPolynomial
    ((pointIdeal z).comap (MvPolynomial.monomialMap GeoField A))).coeff 0 = 1
  rw [heq, MvPolynomial.affineHilbertPolynomial_eq_C_finrank, Polynomial.coeff_C_zero,
    e.toLinearEquiv.finrank_eq, Module.finrank_self, Nat.cast_one]

private theorem point_bound6_cut_r {caps : Fin 5 → BJHCap}
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 caps i)
    {P : Ideal GeoJets5Alg} (hP : P.IsPrime) (hdim : OfDim P 1)
    (U : Finset (Fin 5 → GeoField))
    (hU : ∀ z ∈ U, P ≤ pointIdeal z)
    (D : GeoJets5Alg) (hD : ∀ m ∈ D.support, Allowed3 (caps 4) m)
    (hprop : D ∉ P) (hvan : ∀ z ∈ U, MvPolynomial.eval z D = 0) :
    (U.card : ℚ) ≤ mixedDegree6 (capFamily6 caps) P {4} := by
  have h0 (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  have hb := divisorBound6 (capFamily6 caps) h0 hcoords P ∅ 4 hP (by simp)
    (by simpa using hdim) D (fun k _ hk => pow_support_cap6 hD k hk) hprop
    U pointIdeal (fun _ => 1) K1_13_6_2_4.pointIdeal_injective.injOn
    (fun z hz => K1_13_6_2_4.point_component hP hdim (hU z hz) hprop (hvan z hz))
  simpa [point_degree6_r] using hb

private theorem point_bound6_local_r {caps : Fin 5 → BJHCap}
    (hcoords : ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 caps i)
    (hlast : ∀ v : Fin 5, Allowed3 (caps 4) (Finsupp.single v 1))
    {P : Ideal GeoJets5Alg} (hP : P.IsPrime) (hdim : OfDim P 1)
    (U : Finset (Fin 5 → GeoField))
    (hU : ∀ z ∈ U, P ≤ pointIdeal z)
    (hcut : U.card ≤ 1 ∨ ∃ D : GeoJets5Alg,
      (∀ m ∈ D.support, Allowed3 (caps 4) m) ∧ D ∉ P ∧
      ∀ z ∈ U, MvPolynomial.eval z D = 0) :
    (U.card : ℚ) ≤ mixedDegree6 (capFamily6 caps) P {4} := by
  classical
  have cut_bound := point_bound6_cut_r hcoords hP hdim U hU
  rcases hcut with hsmall | ⟨D, hD, hprop, hvan⟩
  · by_cases hempty : U = ∅
    · apply cut_bound (MvPolynomial.C 1) (fun m hm => by
        have hm0 : m = 0 := by simpa [MvPolynomial.support_one] using hm
        subst hm0; simp [Allowed3])
      · rw [map_one]; exact (Ideal.ne_top_iff_one P).mp hP.ne_top
      · simp [hempty]
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hlt : P < pointIdeal z := by
      refine lt_of_le_of_ne (hU z hz) ?_
      intro h
      rw [h, OfDim, pointIdeal] at hdim
      have e := (MvPolynomial.eval z).quotientKerEquivOfSurjective (K1_13_6_2_4.eval_surjective z)
      rw [e.ringKrullDim, ringKrullDim_eq_zero_of_field] at hdim
      exact (by decide : (0 : WithBot ℕ∞) ≠ 1) hdim
    obtain ⟨v, hv⟩ := K1_13_6_2_4.exists_coordinate_cut hlt
    have hDv : ∀ m ∈ (MvPolynomial.X v - MvPolynomial.C (z v) : GeoJets5Alg).support,
        Allowed3 (caps 4) m := by
      intro m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hm) with hX | hC
      · rw [MvPolynomial.support_X, Finset.mem_singleton] at hX
        exact hX ▸ hlast v
      · by_cases hzv : z v = 0
        · simp [hzv] at hC
        · rw [MvPolynomial.support_C, ite_eq_right hzv, Finset.mem_singleton] at hC
          subst hC; simp [Allowed3]
    apply cut_bound _ hDv hv
    intro y hy
    have hyz := Finset.card_le_one.mp hsmall y hy z hz
    subst y; simp
  · exact cut_bound D hD hprop hvan

private theorem flowRow4To5_not_mem_cylinder_r {f : Row 4} {ZP : Ideal GeoJets}
    (hsep : toGeneric (K1_13_6.separant f) ∉ ZP) :
    toAlg5 (toGenericField5 (flowRow4To5 f)) ∉ cylinder ZP := by
  intro hmem
  let φ (c : GeoField) : GeoJets5Alg →+* GeoJets :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases (MvPolynomial.C c) MvPolynomial.X)
  have hφ_old (c : GeoField) (g : GeoJets) : φ c (oldEmbedding g) = g := by
    induction g using MvPolynomial.induction_on with
    | C a => simp [φ, oldEmbedding]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a i ih =>
      rw [map_mul, map_mul, ih]; congr 1
      change φ c (MvPolynomial.rename Fin.castSucc (MvPolynomial.X i)) = MvPolynomial.X i
      rw [MvPolynomial.rename_X]; simp [φ]
  have hφ_mem (c : GeoField) {D : GeoJets5Alg} (hD : D ∈ cylinder ZP) : φ c D ∈ ZP := by
    have hle : (cylinder ZP).map (φ c) ≤ ZP := by
      rw [cylinder, Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro g hg; change φ c (oldEmbedding g) ∈ ZP; rw [hφ_old]; exact hg
    exact hle (Ideal.mem_map_of_mem (φ c) hD)
  -- Express `toAlg5 (toGenericField5 (flowRow4To5 f))` as `oldEmbedding (toGeneric (partialFlow f)) + C 4 * oldEmbedding (toGeneric (separant f)) * X 4`!
  have hGeq : toAlg5 (toGenericField5 (flowRow4To5 f)) =
      oldEmbedding (toGeneric (K1_13_6.partialFlow f)) +
      MvPolynomial.C (4 : GeoField) * oldEmbedding (toGeneric (K1_13_6.separant f)) * MvPolynomial.X (4 : Fin 5) := by
    have hdecomp : flowRow4To5 f =
        liftRow4To5 (K1_13_6.partialFlow f) +
        MvPolynomial.C ((4 : ℕ) : Polynomial Geom) * liftRow4To5 (K1_13_6.separant f) * MvPolynomial.X (4 : Fin 5) := by
      unfold flowRow4To5 Koala6978.Jet4.AlgGeo.partialFlow5 K1_13_6.partialFlow
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (3 : Fin 4))]
      have hpderiv_lift : ∀ (i : Fin 4) (P : Row 4),
          MvPolynomial.pderiv i.castSucc (liftRow4To5 P) = liftRow4To5 (MvPolynomial.pderiv i P) := by
        intro i P
        induction P using MvPolynomial.induction_on with
        | C c => simp [liftRow4To5]
        | add p q ihp ihq =>
          simp only [liftRow4To5, map_add] at ihp ihq ⊢
          rw [ihp, ihq]
        | mul_X p j ih =>
          simp only [liftRow4To5, map_mul, MvPolynomial.rename_X, Derivation.leibniz,
            MvPolynomial.pderiv_X, smul_eq_mul] at ih ⊢
          rw [ih]
          by_cases hji : j = i
          · subst hji; simp
          · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_injective 4 h)
            simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]
      have hcd : Koala6978.Jet4.AlgGeo.coeffDerivRow (liftRow4To5 f) =
          liftRow4To5 (K1_13_6.coefficientDerivative f) := by
        apply MvPolynomial.ext; intro m
        by_cases hm4 : m (4 : Fin 5) = 0
        · let u : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 2, m 3]
          have hmu : u.mapDomain Fin.castSucc = m := by
            ext i; fin_cases i
            · exact mapDomain_castSucc_apply_r u 0
            · exact mapDomain_castSucc_apply_r u 1
            · exact mapDomain_castSucc_apply_r u 2
            · exact mapDomain_castSucc_apply_r u 3
            · change (u.mapDomain Fin.castSucc) (4 : Fin 5) = m (4 : Fin 5)
              rw [mapDomain_castSucc_last_r]; exact hm4.symm
          rw [← hmu]
          have hc1 : (Koala6978.Jet4.AlgGeo.coeffDerivRow (liftRow4To5 f)).coeff (u.mapDomain Fin.castSucc) =
              ((liftRow4To5 f).coeff (u.mapDomain Fin.castSucc)).derivative :=
            Koala6978.Jet4.AlgGeo.coeff_coeffDerivRow _ _
          have hc2 : (liftRow4To5 (K1_13_6.coefficientDerivative f)).coeff (u.mapDomain Fin.castSucc) =
              (K1_13_6.coefficientDerivative f).coeff u :=
            MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4) _ _
          have hc3 : (liftRow4To5 f).coeff (u.mapDomain Fin.castSucc) = f.coeff u :=
            MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 4) _ _
          have hc4 : (K1_13_6.coefficientDerivative f).coeff u = (f.coeff u).derivative := by
            unfold K1_13_6.coefficientDerivative
            rw [MvPolynomial.coeff_sum]
            by_cases hu : u ∈ f.support
            · rw [Finset.sum_eq_single u]
              · simp
              · intro b _ hbu; rw [MvPolynomial.coeff_monomial, if_neg hbu]
              · intro h; exact (h hu).elim
            · rw [Finset.sum_eq_zero fun b hb => by
                rw [MvPolynomial.coeff_monomial, ite_eq_right (fun (h : b = u) => hu (h ▸ hb))]]
              rw [MvPolynomial.notMem_support_iff.mp hu, Polynomial.derivative_zero]
          rw [hc1, hc2, hc3, hc4]
        · have hzero (P : Row 4) : (liftRow4To5 P).coeff m = 0 := by
            by_contra hne
            obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (support_rename_castSucc_subset_r P (MvPolynomial.mem_support_iff.mpr hne))
            have h4 := congrArg (fun e : Fin 5 →₀ ℕ => e (4 : Fin 5)) hu
            rw [mapDomain_castSucc_last_r] at h4; exact hm4 h4.symm
          rw [Koala6978.Jet4.AlgGeo.coeff_coeffDerivRow, hzero, hzero, Polynomial.derivative_zero]
      have h3 : MvPolynomial.C (((3 : Fin 4).val + 1 : ℕ) : Polynomial Geom) *
          MvPolynomial.pderiv (3 : Fin 4).castSucc (liftRow4To5 f) * MvPolynomial.X (3 : Fin 4).succ =
          MvPolynomial.C ((4 : ℕ) : Polynomial Geom) * liftRow4To5 (K1_13_6.separant f) * MvPolynomial.X (4 : Fin 5) := by
        rw [hpderiv_lift 3 f]; rfl
      have hsum3 : (∑ i ∈ (Finset.univ : Finset (Fin 4)).erase (3 : Fin 4),
          MvPolynomial.C ((i.val + 1 : ℕ) : Polynomial Geom) *
            MvPolynomial.pderiv i.castSucc (liftRow4To5 f) * MvPolynomial.X i.succ) =
          ∑ i : Fin 3, liftRow4To5 (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
            MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc f) := by
        symm
        refine Finset.sum_nbij Fin.castSucc
          (fun i _ => Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.castSucc_injective 3 h)
          (fun j hj => by
            have hne := (Finset.mem_erase.mp hj).1
            exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ => ?_)
        have hx : (Fin.castSucc i.succ : Fin 5) = (Fin.castSucc i).succ := Fin.ext rfl
        rw [hpderiv_lift i.castSucc f]
        simp only [liftRow4To5, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X,
          Polynomial.C_eq_natCast, Fin.val_castSucc, hx]
        ring
      have hmap_add : liftRow4To5 (K1_13_6.coefficientDerivative f +
          ∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
            MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc f) =
          liftRow4To5 (K1_13_6.coefficientDerivative f) +
          ∑ i : Fin 3, liftRow4To5 (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
            MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc f) := by
        simp only [liftRow4To5, map_add, map_sum]
      rw [hmap_add, hcd, h3, hsum3]; ring
    rw [hdecomp, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      toAlg5_toGenericField5_liftRow4To5, toAlg5_toGenericField5_liftRow4To5]
    simp only [toAlg5, toGenericField5, polyToGeneric, MvPolynomial.map_C, MvPolynomial.map_X,
      Nat.cast_ofNat, map_ofNat]
  have h1 := hφ_mem 1 hmem
  have h0 := hφ_mem 0 hmem
  have hsub : φ 1 (toAlg5 (toGenericField5 (flowRow4To5 f))) -
      φ 0 (toAlg5 (toGenericField5 (flowRow4To5 f))) ∈ ZP := ZP.sub_mem h1 h0
  have hsub_eq : φ 1 (toAlg5 (toGenericField5 (flowRow4To5 f))) -
      φ 0 (toAlg5 (toGenericField5 (flowRow4To5 f))) =
      MvPolynomial.C (4 : GeoField) * toGeneric (K1_13_6.separant f) := by
    rw [hGeq, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      hφ_old, hφ_old, hφ_old, hφ_old]
    have hφC (c a : GeoField) : φ c (MvPolynomial.C a) = MvPolynomial.C a := by
      simp [φ]
    have hφX4 (c : GeoField) : φ c (MvPolynomial.X (4 : Fin 5)) = MvPolynomial.C c := by
      change MvPolynomial.eval₂Hom MvPolynomial.C _ (MvPolynomial.X (Fin.last 4)) = _
      rw [MvPolynomial.eval₂Hom_X', Fin.lastCases_last]
    rw [hφC, hφC, hφX4, hφX4, map_one, map_zero]
    ring
  rw [hsub_eq] at hsub
  have hmul : MvPolynomial.C (4 : GeoField)⁻¹ * (MvPolynomial.C (4 : GeoField) * toGeneric (K1_13_6.separant f)) ∈ ZP :=
    ZP.mul_mem_left _ hsub
  rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ K1_13_6_2_4_5.four_ne_zero, map_one, one_mul] at hmul
  exact hsep hmul

private theorem comap_graph_eq_r {f : Row 4} {ZP S : Ideal GeoJets5Alg}
    {Z4 : Ideal GeoJets} (hZ4p : Z4.IsPrime) (hZ : ZP = cylinder Z4) (hZdim : OfDim ZP 3)
    (hsepZ : toGeneric (K1_13_6.separant f) ∉ Z4)
    (hSmin : (sectionIdeal ZP (toAlg5 (toGenericField5 (flowRow4To5 f)))).IsMinimalPrime S)
    (hsepS : oldEmbedding (toGeneric (K1_13_6.separant f)) ∉ S) :
    S.comap oldEmbedding = Z4 := by
  subst hZ
  have hZp : (cylinder Z4).IsPrime := @Koala6978.Jet4.AlgGeo.map_rename_castSucc_isPrime 4 GeoField _ Z4 hZ4p
  have hSp : S.IsPrime := hSmin.isPrime
  have hZ4le : Z4 ≤ S.comap oldEmbedding := fun g hg =>
    hSmin.1.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem oldEmbedding hg))
  by_contra hne
  have hlt : Z4 < S.comap oldEmbedding := lt_of_le_of_ne hZ4le (Ne.symm hne)
  let P' := S.comap oldEmbedding
  have hP'p : P'.IsPrime := hSp.comap oldEmbedding
  have hcylP'p : (cylinder P').IsPrime := @Koala6978.Jet4.AlgGeo.map_rename_castSucc_isPrime 4 GeoField _ P' hP'p
  have hcyl_le : cylinder P' ≤ S := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hcyl_lt : cylinder Z4 < cylinder P' := by
    refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
    have hc := congrArg (Ideal.comap oldEmbedding) heq
    dsimp only [cylinder, oldEmbedding] at hc
    rwa [Koala6978.Jet4.AlgGeo.comap_map_rename_castSucc, Koala6978.Jet4.AlgGeo.comap_map_rename_castSucc] at hc
  have hcyl_eq : cylinder P' = S := by
    by_contra hne'
    have hcyl_lt2 : cylinder P' < S := lt_of_le_of_ne hcyl_le hne'
    let mk := Ideal.Quotient.mk (cylinder Z4)
    have _ : (cylinder Z4).IsPrime := hZp
    have _ : (cylinder P').IsPrime := hcylP'p
    have _ : S.IsPrime := hSp
    let Sbar := S.map mk
    let Pbar := (cylinder P').map mk
    have hSbar_p : Sbar.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hcyl_lt.le.trans hcyl_le)
    have hPbar_p : Pbar.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hcyl_lt.le)
    have hbot_lt_P : (⊥ : Ideal (GeoJets5Alg ⧸ cylinder Z4)) < Pbar :=
      bot_lt_iff_ne_bot.mpr fun hbot => hcyl_lt.ne (le_antisymm hcyl_lt.le fun x hx =>
        Ideal.Quotient.eq_zero_iff_mem.mp (by have hm : mk x ∈ Pbar := Ideal.mem_map_of_mem mk hx; rwa [hbot, Ideal.mem_bot] at hm))
    have hP_lt_S : Pbar < Sbar :=
      lt_of_le_of_ne (Ideal.map_mono hcyl_le) fun heq => hcyl_lt2.ne (le_antisymm hcyl_le fun x hx => by
        have hm : mk x ∈ Pbar := by
          have hmS : mk x ∈ Sbar := Ideal.mem_map_of_mem mk hx
          exact heq ▸ hmS
        obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp hm
        have hdiff : x - y ∈ cylinder Z4 := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hxy, sub_self])
        rw [show x = (x - y) + y by ring]; exact (cylinder P').add_mem (hcyl_lt.le hdiff) hy)
    have hSbar_min : (Ideal.span ({mk (toAlg5 (toGenericField5 (flowRow4To5 f)))} : Set _)).IsMinimalPrime Sbar := by
      refine ⟨⟨hSbar_p, (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem mk
        (hSmin.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))))⟩, ?_⟩
      intro Q hQ hQle
      have hcomap_ge : sectionIdeal (cylinder Z4) (toAlg5 (toGenericField5 (flowRow4To5 f))) ≤ Q.comap mk :=
        sup_le (fun x hx => by change mk x ∈ Q; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact Q.zero_mem)
          ((Ideal.span_singleton_le_iff_mem _).mpr (hQ.2 (Ideal.subset_span rfl)))
      have hcomap_le : Q.comap mk ≤ S := fun x hx => by
        obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp (hQle hx)
        have hdiff : x - y ∈ cylinder Z4 := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hxy, sub_self])
        rw [show x = (x - y) + y by ring]; exact S.add_mem (hcyl_lt.le.trans hcyl_le hdiff) hy
      have hS_le : S ≤ Q.comap mk := hSmin.2 ⟨hQ.1.comap mk, hcomap_ge⟩ hcomap_le
      intro z hz
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp hz
      exact hS_le hx
    have hht1 : Sbar.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Sbar hSbar_min
    have hht2 : (2 : ℕ∞) ≤ Sbar.height := by
      have _ : Sbar.IsPrime := hSbar_p
      have _ : Pbar.IsPrime := hPbar_p
      rw [PrimeSpectrum.height_eq_orderHeight ⟨Sbar, hSbar_p⟩]
      let rs : LTSeries (PrimeSpectrum (GeoJets5Alg ⧸ cylinder Z4)) :=
        { length := 2
          toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨Pbar, hPbar_p⟩, ⟨Sbar, hSbar_p⟩]
          step := fun i => by fin_cases i; exact hbot_lt_P; exact hP_lt_S }
      exact Order.length_le_height (p := rs) (x := ⟨Sbar, hSbar_p⟩) le_rfl
    exact not_lt_of_ge hht1 (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hht2)
  have hGmem : toAlg5 (toGenericField5 (flowRow4To5 f)) ∈ cylinder P' :=
    hcyl_eq.symm ▸ hSmin.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
  exact flowRow4To5_not_mem_cylinder_r (ZP := P') hsepS hGmem

/-- **Generalized 5D BKK 4-Cut Core (`bkk_4cut_5D_gen`):**
    Works for ANY irreducible `f : Row 4` (`InBox (shape f) p`), ANY proper cut `Q₁` (`InBox (shape Q₁) q₁`,
    `OrderAt Q₁ l₁`), and ANY non-kept surface cuts `Q_Z` (`InBox (shape Q_Z) q₃`, `OrderAt Q_Z l_Z`) —
    producing BOTH:
    - **`1.0000×` (`ZERO errors/gap`!)** on curves where `enextPoly f ∉ C` (`useEnext = true`), and
    - **`1.7845×` unconditional** (`bvpPoly 133439 f 133442`, `1 * L`)! -/
theorem bkk_4cut_5D_gen {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (f : Row 4) (hf : Irreducible f) (ht : 0 < (K1_13.shape f).t)
    {p : Shape} (hp : K1_13_7_1.Chamber p) (hpt : 1 ≤ p.t) (hf_box : InBox (K1_13.shape f) p)
    (hon : ∀ γ ∈ Γ, K1_13.atJet f (extend (s γ)) = 0)
    (hreg : ∀ γ ∈ Γ, K1_13.atJet (K1_13_6.separant f) (extend (s γ)) ≠ 0)
    (Q₁ : Row 4) (hproper₁ : ¬ f ∣ Q₁)
    {q₁ : Shape} (hq₁_ch : q₁.j ≤ q₁.b) (hQ₁_box : InBox (K1_13.shape Q₁) q₁)
    {l₁ : ℕ} (hl₁ : 1 ≤ l₁)
    (hQ₁ord : ∀ γ ∈ Γ, K1_13.OrderAt Q₁ (extend (s γ)) l₁)
    (S_keep : Finset (Ideal GeoJets))
    (hnot_keep : ∀ γ ∈ Γ, ∀ ZP ∈ S_keep, ¬ (ZP ≤ K1_13_6.markIdeal (extend (s γ))))
    {q₃ : Shape} (hq₃_ch : q₃.j ≤ q₃.b)
    {l_Z : ℕ} (hl_Z : 1 ≤ l_Z)
    (hcut_bad : ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset,
      ZP ∉ S_keep → VanishesTo ZP (toGeneric Q₁) l₁ →
      ∃ Q_Z : Row 4, InBox (K1_13.shape Q_Z) q₃ ∧
        toGeneric Q_Z ∉ ZP ∧ ∀ γ ∈ Γ, ZP ≤ K1_13_6.markIdeal (extend (s γ)) →
          K1_13.OrderAt Q_Z (extend (s γ)) l_Z)
    {denom : ℕ} (hdenom1 : denom ≤ l₁ * l_Z)
    (hcase2_ok : (∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset,
        ZP ∉ S_keep → (∃ γ ∈ Γ, ZP ≤ K1_13_6.markIdeal (extend (s γ))) → VanishesTo ZP (toGeneric Q₁) l₁) ∨
      (q₁.b ≤ q₃.b ∧ q₁.j ≤ q₃.j ∧ denom ≤ max 1 (l₁ - 1)))
    (useEnext : Bool)
    (henext_not : useEnext = true →
      ∀ ZP ∈ (intersectionIdeal f Q₁).minimalPrimesFinset,
        ZP ∉ S_keep →
        ∀ S ∈ (sectionIdeal (cylinder ZP) (toAlg5 (toGenericField5 (flowRow4To5 f)))).minimalPrimesFinset,
          oldEmbedding (toGeneric (K1_13_6.separant f)) ∉ S →
          ∀ QZ : GeoJets,
            ∀ C ∈ (sectionIdeal S (oldEmbedding QZ)).minimalPrimesFinset,
              (∃ γ ∈ Γ, C ≤ pointIdeal (jetPoint5Alg (extend (s γ)))) →
              enextPoly f ∉ C) :
    let bf' := max p.b (max (p.j + 1) 5)
    let jf' := max p.j 4
    let db := max bf' (jf' + 1)
    let dj := jf' + 1
    let c0 : BJHCap := (bf', jf', 0)
    let c1 : BJHCap := (q₁.b, q₁.j, 0)
    let c2 : BJHCap := (db, dj, 1)
    let c3 : BJHCap := (q₃.b, q₃.j, 0)
    let c4Main : BJHCap := if useEnext then Koala6978.Jet4.Case2C.bjhLiftedCap p (K1_13.taylorLength - 4)
      else Koala6978.Jet4.Case2C.bjhLiftedCap p 133442
    let capsMain : Fin 5 → BJHCap := ![c0, c1, c2, c3, c4Main]
    let capsZero1 : Fin 5 → BJHCap := ![c0, c1, c2, c3, c1]
    let capsZero3 : Fin 5 → BJHCap := ![c0, c1, c2, c3, c3]
    let capsCnt  : Fin 5 → BJHCap := ![c0, c1, c2, c3, (4, 4, 1)]
    if useEnext then
      13824 * denom * Γ.card ≤
        bjhMix capsMain + denom * bjhMix capsZero1 + denom * bjhMix capsZero3
    else
      13824 * denom * incidenceGap6977 * Γ.card ≤
        errors6977 * bjhMix capsMain + incidenceGap6977 * bjhMix capsCnt +
        denom * incidenceGap6977 * bjhMix capsZero1 + denom * incidenceGap6977 * bjhMix capsZero3 := by
  classical
  dsimp only
  let bf' := max p.b (max (p.j + 1) 5)
  let jf' := max p.j 4
  let db := max bf' (jf' + 1)
  let dj := jf' + 1
  let c0 : BJHCap := (bf', jf', 0)
  let c1 : BJHCap := (q₁.b, q₁.j, 0)
  let c2 : BJHCap := (db, dj, 1)
  let c3 : BJHCap := (q₃.b, q₃.j, 0)
  let c4Main : BJHCap := if useEnext then Koala6978.Jet4.Case2C.bjhLiftedCap p (K1_13.taylorLength - 4)
    else Koala6978.Jet4.Case2C.bjhLiftedCap p 133442
  let capsMain : Fin 5 → BJHCap := ![c0, c1, c2, c3, c4Main]
  let capsZero1 : Fin 5 → BJHCap := ![c0, c1, c2, c3, c1]
  let capsZero3 : Fin 5 → BJHCap := ![c0, c1, c2, c3, c3]
  let capsCnt  : Fin 5 → BJHCap := ![c0, c1, c2, c3, (4, 4, 1)]
  let G : GeoJets5Alg := toAlg5 (toGenericField5 (flowRow4To5 f))
  let J0 := sectionIdeal (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric f))
  let J1 := sectionIdeal J0 (oldEmbedding (toGeneric Q₁))
  have hch_base : Chamber3 c0 ∧ Chamber3 c1 ∧ Chamber3 c2 ∧ Chamber3 c3 :=
    ⟨⟨by simp only [c0]; omega, by simp only [c0, bf', jf']; omega⟩,
     ⟨by simp only [c1]; omega, hq₁_ch⟩,
     ⟨by simp only [c2, dj, jf']; omega, by simp only [c2, db, dj, bf', jf']; omega⟩,
     ⟨by simp only [c3]; omega, hq₃_ch⟩⟩
  have hch_lifted (k : ℕ) : Chamber3 (Koala6978.Jet4.Case2C.bjhLiftedCap p k) := by
    unfold Koala6978.Jet4.Case2C.bjhLiftedCap Chamber3
    dsimp only
    exact ⟨by have := min_le_right (min (1 + k) ((2 + k * p.t) / 2)) ((4 + k * (p.j - 2)) / 4); omega,
      le_max_right _ _⟩
  have hchMain : ∀ i, Chamber3 (capsMain i) := fun i => by
    fin_cases i
    · exact hch_base.1
    · exact hch_base.2.1
    · exact hch_base.2.2.1
    · exact hch_base.2.2.2
    · change Chamber3 c4Main; unfold c4Main; split_ifs <;> exact hch_lifted _
  have hchZero1 : ∀ i, Chamber3 (capsZero1 i) := fun i => by
    fin_cases i; exact hch_base.1; exact hch_base.2.1; exact hch_base.2.2.1; exact hch_base.2.2.2; exact hch_base.2.1
  have hchZero3 : ∀ i, Chamber3 (capsZero3 i) := fun i => by
    fin_cases i; exact hch_base.1; exact hch_base.2.1; exact hch_base.2.2.1; exact hch_base.2.2.2; exact hch_base.2.2.2
  have hchCnt : ∀ i, Chamber3 (capsCnt i) := fun i => by
    fin_cases i
    · exact hch_base.1
    · exact hch_base.2.1
    · exact hch_base.2.2.1
    · exact hch_base.2.2.2
    · change Chamber3 (4, 4, 1); exact ⟨by decide, by decide⟩
  have hcoords_of (c4 : BJHCap) :
      ∀ v : Fin 5, ∃ i, Finsupp.single v 1 ∈ capFamily6 ![c0, c1, c2, c3, c4] i := fun v => by
    refine ⟨2, ?_⟩
    change Allowed3 (bjhScale 6 c2) (Finsupp.single v 1)
    fin_cases v <;> simp [Allowed3, bjhScale, c2, db, dj, bf', jf'] <;> omega
  have h0_of (caps : Fin 5 → BJHCap) (i : Fin 5) : 0 ∈ capFamily6 caps i := zero_mem6 (caps i)
  have hf_box' : InBox (K1_13.shape f) ⟨bf', jf', jf'⟩ := by
    refine ⟨hf_box.1.trans (le_max_left _ _), hf_box.2.1.trans (le_max_left _ _), ?_⟩
    have ht_le : (K1_13.shape f).t ≤ K1_13.indexDegree f := by
      change f.degreeOf 3 ≤ K1_13.indexDegree f
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      have h2 : m.sum (fun i a => i.val * a) ≤ K1_13.indexDegree f :=
        Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) hm
      rw [Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four] at h2
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h2; omega
    exact ht_le.trans (hf_box.2.1.trans (le_max_left _ _))
  have hrow_allowed (P : Row 4) (q : Shape) (hP : InBox (K1_13.shape P) q) :
      ∀ m ∈ (oldEmbedding (toGeneric P)).support, Allowed3 (q.b, q.j, 0) m := fun m hm => by
    rw [← toAlg5_toGenericField5_liftRow4To5] at hm
    have hm' : m ∈ (liftRow4To5 P).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro hc; apply hm
      change (MvPolynomial.map (algebraMap GenericField GeoField)
        (MvPolynomial.map polyToGeneric (liftRow4To5 P))).coeff m = 0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hc, map_zero, map_zero]
    exact allowed3Row5_liftRow4To5 hP m hm'
  have hf_allowed : ∀ m ∈ (oldEmbedding (toGeneric f)).support, Allowed3 c0 m :=
    hrow_allowed f ⟨bf', jf', jf'⟩ hf_box'
  have hQ₁_allowed : ∀ m ∈ (oldEmbedding (toGeneric Q₁)).support, Allowed3 c1 m :=
    hrow_allowed Q₁ q₁ hQ₁_box
  have hG_allowed : ∀ m ∈ G.support, Allowed3 c2 m := fun m hm => by
    have hm' : m ∈ (flowRow4To5 f).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro hc; apply hm
      change (MvPolynomial.map (algebraMap GenericField GeoField)
        (MvPolynomial.map polyToGeneric (flowRow4To5 f))).coeff m = 0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hc, map_zero, map_zero]
    exact allowed3Row5_mono (a := (bf', jf' + 1, 1)) (b := (db, dj, 1))
      (le_max_left _ _) le_rfl le_rfl (allowed3Row5_flowRow4To5 hf_box') m hm'
  have hpt_on_J (γ : K) (hγ : γ ∈ Γ) : intersectionIdeal f Q₁ ≤ K1_13_6.markIdeal (extend (s γ)) := by
    rw [intersectionIdeal, Ideal.span_le]; intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · exact K1_13_6_1.mem_markIdeal.mpr (hon γ hγ)
    · rw [Set.mem_singleton_iff.mp hg']
      exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_r (hQ₁ord γ hγ) (by omega))
  have hpt_on_G (γ : K) (hγ : γ ∈ Γ) : evalAlg5 (extend (s γ)) G = 0 := by
    change evalAlg5 (extend (s γ)) (toAlg5 (toGenericField5 (flowRow4To5 f))) = 0
    rw [Koala6978.Jet4.Descent.evalAlg5_toAlg5, Koala6978.Jet4.evalGeneric5_toGenericField5,
      atJet_flowRow4To5, hon γ hγ, Polynomial.derivative_zero, map_zero, map_zero]
  have hpt_old (P : GeoJets) (S : Polynomial Geom) :
      evalAlg5 S (oldEmbedding P) = MvPolynomial.eval (K1_13_6_2.actualPoint S) P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [evalAlg5, oldEmbedding]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a i ih =>
      rw [map_mul, map_mul, map_mul, ih]; congr 1
      change MvPolynomial.eval (jetPoint5Alg S) (MvPolynomial.rename Fin.castSucc (MvPolynomial.X i)) =
        MvPolynomial.eval (K1_13_6_2.actualPoint S) (MvPolynomial.X i)
      rw [MvPolynomial.rename_X, MvPolynomial.eval_X, MvPolynomial.eval_X]; rfl
  let Surfaces : Finset (Ideal GeoJets) :=
    (intersectionIdeal f Q₁).minimalPrimesFinset.filter fun ZP =>
      ZP ∉ S_keep ∧ ∃ γ ∈ Γ, ZP ≤ K1_13_6.markIdeal (extend (s γ))
  have hZ_sep (ZP : Ideal GeoJets) (hZ : ZP ∈ Surfaces) : toGeneric (K1_13_6.separant f) ∉ ZP := by
    obtain ⟨_, _, γ, hγ, hZle⟩ := Finset.mem_filter.mp hZ
    intro hmem; exact hreg γ hγ (K1_13_6_1.mem_markIdeal.mp (hZle hmem))
  have hZ_cut (ZP : Ideal GeoJets) (hZ : ZP ∈ Surfaces) :
      ∃ (rZ : ℕ) (QZ : GeoJets),
        1 ≤ rZ ∧ VanishesTo ZP (toGeneric Q₁) rZ ∧ QZ ∉ ZP ∧
        (∀ m ∈ (oldEmbedding QZ).support, Allowed3 c3 m) ∧
        (∀ γ ∈ Γ, ZP ≤ K1_13_6.markIdeal (extend (s γ)) → evalAlg5 (extend (s γ)) (oldEmbedding QZ) = 0) ∧
        ((rZ = l₁ ∧ ∃ Qrow : Row 4, QZ = toGeneric Qrow ∧ InBox (K1_13.shape Qrow) q₃ ∧
            ∀ γ ∈ Γ, ZP ≤ K1_13_6.markIdeal (extend (s γ)) → K1_13.OrderAt Qrow (extend (s γ)) l_Z) ∨
         (∃ α : Fin 4 →₀ ℕ, α.sum (fun _ c => c) = rZ ∧ rZ < l₁ ∧ QZ = hasseDeriv α (toGeneric Q₁))) := by
    have hZf := Finset.mem_filter.mp hZ
    by_cases hv : VanishesTo ZP (toGeneric Q₁) l₁
    · obtain ⟨Qrow, hQbox, hQnot, hQord⟩ := hcut_bad ZP hZf.1 hZf.2.1 hv
      refine ⟨l₁, toGeneric Qrow, hl₁, hv, hQnot, hrow_allowed Qrow q₃ hQbox, ?_,
        Or.inl ⟨rfl, Qrow, rfl, hQbox, hQord⟩⟩
      intro γ hγ hZM; rw [hpt_old]
      exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_r (hQord γ hγ hZM) (by omega))
    · rcases hcase2_ok with hall | ⟨hqb, hqj, _⟩
      · exact absurd (hall ZP hZf.1 hZf.2.1 hZf.2.2) hv
      · obtain ⟨α, hαlt, hαnot, hαvan, _⟩ := exists_minimal_proper_hasse_cut hv
        set rZ := α.sum fun _ c => c
        have hZmin := Ideal.mem_minimalPrimesFinset.mp hZf.1
        have hrZ1 : 1 ≤ rZ := by
          by_contra! h0
          have hα0 : α = 0 := by
            ext i; by_cases hi : i ∈ α.support
            · have hle : α i ≤ rZ := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi
              change α i = 0; omega
            · exact Finsupp.notMem_support_iff.mp hi
          subst hα0; rw [Koala6978.Jet4.AlgGeo.hasseDeriv_zero] at hαnot
          exact hαnot (hZmin.1.2 (Ideal.subset_span (by simp)))
        have hQZ_all : ∀ m ∈ (oldEmbedding (hasseDeriv α (toGeneric Q₁))).support, Allowed3 c3 m := fun m hm => by
          rw [oldEmbedding_hasseDeriv_r] at hm
          exact allowed3_mono (a := (q₁.b, q₁.j, 0)) (b := (q₃.b, q₃.j, 0)) hqb hqj le_rfl
            (allowed3_hasseDeriv hQ₁_allowed _ m hm)
        have hQZ_on (γ : K) (hγ : γ ∈ Γ) (_ : ZP ≤ K1_13_6.markIdeal (extend (s γ))) :
            evalAlg5 (extend (s γ)) (oldEmbedding (hasseDeriv α (toGeneric Q₁))) = 0 := by
          rw [hpt_old]
          have hord := Koala6978.Jet4.AlgGeo.orderAt_hasseDeriv (hQ₁ord γ hγ) α
          have hpos : 0 < l₁ - Koala6978.Jet4.AlgGeo.multiOrder α := by
            change 0 < l₁ - α.sum (fun _ c => c); exact Nat.sub_pos_of_lt hαlt
          have hmap_h : toGeneric (hasseDeriv α Q₁) = hasseDeriv α (toGeneric Q₁) :=
            Koala6978.Jet4.AlgGeo.hasseDeriv_map K1_13_6.genericCoeffs α Q₁
          rw [← hmap_h]
          exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_r hord hpos)
        exact ⟨rZ, hasseDeriv α (toGeneric Q₁), hrZ1, hαvan, hαnot, hQZ_all, hQZ_on,
          Or.inr ⟨α, rfl, hαlt, rfl⟩⟩
  choose rZ QZ hrZ1 hZvan hQZnot hQZall hQZon hZcases using hZ_cut
  -- Step 2: Global `Surface → ambient` sum for any slot-4 cap `c4`!
  have hBKK_sum (c4 : BJHCap) (hc4 : Chamber3 c4) :
      let caps : Fin 5 → BJHCap := ![c0, c1, c2, c3, c4]
      let B := capFamily6 caps
      (∑ ZP ∈ Surfaces.attach,
        (rZ ZP.1 ZP.2 : ℚ) * mixedDegree6 B (cylinder ZP.1) {2, 3, 4}) ≤
        (bjhMix caps : ℚ) / 13824 := by
    intro caps B
    have hch : ∀ i, Chamber3 (caps i) := fun i => by
      fin_cases i; exact hch_base.1; exact hch_base.2.1; exact hch_base.2.2.1; exact hch_base.2.2.2; exact hc4
    obtain ⟨hregQ, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f Q₁ hf hproper₁
    have hregf : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal GeoJets5Alg) (oldEmbedding (toGeneric f))) := by
      apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
      exact (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne
        (K1_13_6_3_6.toGeneric_ne_zero hf.ne_zero)
    have hJ0dim : DimLE J0 4 := K1_13_6_2_4.dim_le_after_section hregf K1_13_6_2_4.ambient_dim
    have hJ1dim : DimLE J1 3 := K1_13_6_2_4.dim_le_after_section hregQ hJ0dim
    have hcomp : ∀ ZP ∈ Surfaces.attach,
        ∃ hc : J1.IsMinimalPrime (cylinder ZP.1),
          (rZ ZP.1 ZP.2 : ℕ∞) ≤ LengthAt J1 (cylinder ZP.1) hc.isPrime := fun ZP _ => by
      have hZmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp ZP.2).1
      obtain ⟨_, hc, hl⟩ := hAlg ZP.1 hZmin
      exact ⟨hc, (cycleLength_intersection_ge_of_vanishesTo hf hproper₁ hZmin (hZvan ZP.1 ZP.2)).trans hl⟩
    have hinj : Set.InjOn (fun ZP : {x // x ∈ Surfaces} => cylinder ZP.1) (Surfaces.attach : Set _) :=
      fun a _ b _ h => Subtype.ext (K1_13_6_2_4.cylinder_injective h)
    have hs := cycleComparison6 B (h0_of caps) (hcoords_of c4) J1 {2, 3, 4} hJ1dim
      Surfaces.attach (fun ZP => cylinder ZP.1) (fun ZP => rZ ZP.1 ZP.2) hinj hcomp
    have hcutQ := properCut6 B (h0_of caps) J0 {2, 3, 4} 1 (by decide) hJ0dim
      (oldEmbedding (toGeneric Q₁)) (fun k _ hk => pow_support_cap6 hQ₁_allowed k hk) hregQ
    have hcutf := properCut6 B (h0_of caps) ⊥ {1, 2, 3, 4} 0 (by decide)
      K1_13_6_2_4.ambient_dim (oldEmbedding (toGeneric f))
      (fun k _ hk => pow_support_cap6 hf_allowed k hk) hregf
    have hall : (insert (0 : Fin 5) {1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
    rw [hall] at hcutf
    have hab : mixedDegree6 B ⊥ Finset.univ ≤ (bjhMix caps : ℚ) / 13824 :=
      (le_div_iff₀ (by norm_num : (0 : ℚ) < 13824)).mpr (by linarith [ambient_budget6 caps hch])
    exact (hs.trans (hcutQ.trans hcutf)).trans hab
  -- Step 3: Fiber bound `cylinder ZP → Graphs(ZP) → Curves(ZP)` with exact multiplicity `wCurve`!
  let Graphs (ZP : Ideal GeoJets) : Finset (Ideal GeoJets5Alg) :=
    (sectionIdeal (cylinder ZP) G).minimalPrimesFinset.filter fun S =>
      oldEmbedding (toGeneric (K1_13_6.separant f)) ∉ S
  let Curves (ZP : {x // x ∈ Surfaces}) (S : Ideal GeoJets5Alg) : Finset (Ideal GeoJets5Alg) :=
    (sectionIdeal S (oldEmbedding (QZ ZP.1 ZP.2))).minimalPrimesFinset.filter fun C =>
      ∃ γ ∈ Γ, C ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
  -- Split each curve `C` into:
  --   Case I (`rZ = l₁`): Main if `VanishesTo C (oldEmbedding QZ) l_Z` (`wCurve = l_Z`), else Zero3 (cut by `hasseDeriv β QZ ∈ c3`)!
  --   Case II (`rZ < l₁`): Main if `VanishesTo C (oldEmbedding Q₁) l₁` (`wCurve = l₁ - rZ`), else Zero1 (cut by `hasseDeriv β Q₁ ∈ c1`)!
  let IsMain (ZP : {x // x ∈ Surfaces}) (C : Ideal GeoJets5Alg) : Prop :=
    (rZ ZP.1 ZP.2 = l₁ ∧ VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) l_Z) ∨
    (rZ ZP.1 ZP.2 ≠ l₁ ∧ VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁)
  let wCurve (ZP : {x // x ∈ Surfaces}) (C : Ideal GeoJets5Alg) : ℕ :=
    if rZ ZP.1 ZP.2 = l₁ then (if VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) l_Z then l_Z else 1)
    else (if VanishesTo C (oldEmbedding (toGeneric Q₁)) l₁ then l₁ - rZ ZP.1 ZP.2 else 1)
  have hfiber_bound (c4 : BJHCap) (ZP : {x // x ∈ Surfaces}) :
      let caps : Fin 5 → BJHCap := ![c0, c1, c2, c3, c4]
      let B := capFamily6 caps
      ∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S, (wCurve ZP C : ℚ) * mixedDegree6 B C {4} ≤
        mixedDegree6 B (cylinder ZP.1) {2, 3, 4} := by
    intro caps B
    have hZmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp ZP.2).1
    obtain ⟨_, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f Q₁ hf hproper₁
    obtain ⟨hZdim, hcZ, _⟩ := hAlg ZP.1 hZmin
    have hcylP : (cylinder ZP.1).IsPrime := hcZ.isPrime
    have hGnot : G ∉ cylinder ZP.1 := flowRow4To5_not_mem_cylinder_r (hZ_sep ZP.1 ZP.2)
    have hGstep := divisorBound6 B (h0_of caps) (hcoords_of c4) (cylinder ZP.1) {3, 4} 2 hcylP
      (by decide) hZdim G (fun k _ hk => pow_support_cap6 hG_allowed k hk) hGnot
      (Graphs ZP.1) id (fun _ => 1) (Set.injOn_id _) (fun S hS => by
        have hSmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hS).1
        exact ⟨hSmin, K1_13_6_2_4.one_le_length hSmin⟩)
    simp only [Nat.cast_one, one_mul, id_eq] at hGstep
    refine (Finset.sum_le_sum fun S hS => ?_).trans hGstep
    have hSf := Finset.mem_filter.mp hS
    have hSmin := Ideal.mem_minimalPrimesFinset.mp hSf.1
    have hSdim : OfDim S 2 := K1_13_6_2_4_5.dim_after_proper_cut hcylP hZdim hGnot hSmin
    have hcomap : S.comap oldEmbedding = ZP.1 :=
      comap_graph_eq_r hZmin.isPrime rfl hZdim (hZ_sep ZP.1 ZP.2) hSmin hSf.2
    have hQZnotS : oldEmbedding (QZ ZP.1 ZP.2) ∉ S := fun hm => by
      have hm' : QZ ZP.1 ZP.2 ∈ S.comap oldEmbedding := hm
      rw [hcomap] at hm'; exact hQZnot ZP.1 ZP.2 hm'
    exact divisorBound6 B (h0_of caps) (hcoords_of c4) S {4} 3 hSmin.isPrime (by decide) hSdim
      (oldEmbedding (QZ ZP.1 ZP.2)) (fun k _ hk => pow_support_cap6 (hQZall ZP.1 ZP.2) k hk) hQZnotS
      (Curves ZP S) id (wCurve ZP) (Set.injOn_id _) (fun C hC => by
        have hCmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
        refine ⟨hCmin, ?_⟩
        unfold wCurve
        have _ : S.IsPrime := hSmin.isPrime
        have _ : C.IsPrime := hCmin.isPrime
        split_ifs with hr hvanZ hvan1
        · exact principalCut_cycleLength_ge hQZnotS hCmin
            (mem_maximalIdeal_pow_of_vanishesTo hvanZ)
        · exact K1_13_6_2_4.one_le_length hCmin
        · rcases hZcases ZP.1 ZP.2 with ⟨hr', _⟩ | ⟨α, hαsum, _, hQeq⟩
          · exact (hr hr').elim
          · have hvanQZ : VanishesTo C (oldEmbedding (QZ ZP.1 ZP.2)) (l₁ - rZ ZP.1 ZP.2) := by
              rw [hQeq, oldEmbedding_hasseDeriv_r]
              have hsum_eq : (α.mapDomain Fin.castSucc).sum (fun _ c => c) = rZ ZP.1 ZP.2 := by
                rw [← hαsum, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
              rw [← hsum_eq]; exact hasseDeriv_comp_vanishesTo hvan1 _
            exact principalCut_cycleLength_ge hQZnotS hCmin
              (mem_maximalIdeal_pow_of_vanishesTo hvanQZ)
        · exact K1_13_6_2_4.one_le_length hCmin)
  -- Step 4: Cover `Γ` by `hit C` over `AllTriples`, partition into `MainTriples`, `Zero1Triples`, `Zero3T`!
  let hit (C : Ideal GeoJets5Alg) : Finset K :=
    Γ.filter fun γ => C ≤ pointIdeal (jetPoint5Alg (extend (s γ)))
  let AllTriples := Surfaces.attach.sigma fun ZP => (Graphs ZP.1).sigma fun S => Curves ZP S
  let MainTriples := AllTriples.filter fun T => IsMain T.1 T.2.2
  let Zero1Triples := AllTriples.filter fun T => ¬ IsMain T.1 T.2.2 ∧ rZ T.1.1 T.1.2 ≠ l₁
  let Zero3T := AllTriples.filter fun T => ¬ IsMain T.1 T.2.2 ∧ rZ T.1.1 T.1.2 = l₁
  have hcover_Γ : Γ ⊆ AllTriples.biUnion fun T => hit T.2.2 := by
    intro γ hγ
    have _ : (K1_13_6.markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
    obtain ⟨ZP, hZmin, hZM⟩ := Ideal.exists_minimalPrimes_le (hpt_on_J γ hγ)
    have hZmem : ZP ∈ Surfaces := Finset.mem_filter.mpr
      ⟨Ideal.mem_minimalPrimesFinset.mpr hZmin, fun hk => hnot_keep γ hγ ZP hk hZM, γ, hγ, hZM⟩
    let ZP' : {x // x ∈ Surfaces} := ⟨ZP, hZmem⟩
    have hcyl_le : cylinder ZP ≤ pointIdeal (jetPoint5Alg (extend (s γ))) := by
      rw [cylinder, Ideal.map_le_iff_le_comap]; intro g hg
      change evalAlg5 (extend (s γ)) (oldEmbedding g) = 0; rw [hpt_old]; exact hZM hg
    have _ : (pointIdeal (jetPoint5Alg (extend (s γ)))).IsPrime := RingHom.ker_isPrime _
    obtain ⟨S, hSmin, hSM⟩ := Ideal.exists_minimalPrimes_le
      (sup_le hcyl_le ((Ideal.span_singleton_le_iff_mem _).mpr (hpt_on_G γ hγ)))
    have hsepS : oldEmbedding (toGeneric (K1_13_6.separant f)) ∉ S := fun hm => by
      have h0 : evalAlg5 (extend (s γ)) (oldEmbedding (toGeneric (K1_13_6.separant f))) = 0 := hSM hm
      rw [hpt_old] at h0; exact hreg γ hγ (K1_13_6_1.mem_markIdeal.mp h0)
    have hSmem : S ∈ Graphs ZP := Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hSmin, hsepS⟩
    obtain ⟨C, hCmin, hCM⟩ := Ideal.exists_minimalPrimes_le
      (sup_le hSM ((Ideal.span_singleton_le_iff_mem _).mpr (hQZon ZP hZmem γ hγ hZM)))
    have hCmem : C ∈ Curves ZP' S := Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hCmin, γ, hγ, hCM⟩
    exact Finset.mem_biUnion.mpr ⟨⟨ZP', ⟨S, C⟩⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_sigma.mpr ⟨hSmem, hCmem⟩⟩,
      Finset.mem_filter.mpr ⟨hγ, hCM⟩⟩
  have hT_dim (T : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg)
      (hT : T ∈ AllTriples) : T.2.2.IsPrime ∧ OfDim T.2.2 1 := by
    have h1 := Finset.mem_sigma.mp hT
    have h2 := Finset.mem_sigma.mp h1.2
    have hSf := Finset.mem_filter.mp h2.1
    have hSmin := Ideal.mem_minimalPrimesFinset.mp hSf.1
    have hCmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp h2.2).1
    have hZmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp T.1.2).1
    obtain ⟨_, hAlg⟩ := P0_9_6_2_3.cylinder_comparison f Q₁ hf hproper₁
    obtain ⟨hZdim, hcZ, _⟩ := hAlg T.1.1 hZmin
    have hGnot : G ∉ cylinder T.1.1 := flowRow4To5_not_mem_cylinder_r (hZ_sep T.1.1 T.1.2)
    have hSdim : OfDim T.2.1 2 := K1_13_6_2_4_5.dim_after_proper_cut hcZ.isPrime hZdim hGnot hSmin
    have hcomap := comap_graph_eq_r hZmin.isPrime rfl hZdim (hZ_sep T.1.1 T.1.2) hSmin hSf.2
    have hQnot : oldEmbedding (QZ T.1.1 T.1.2) ∉ T.2.1 := fun hm => by
      have hm' : QZ T.1.1 T.1.2 ∈ T.2.1.comap oldEmbedding := hm
      rw [hcomap] at hm'; exact hQZnot T.1.1 T.1.2 hm'
    exact ⟨hCmin.isPrime, K1_13_6_2_4_5.dim_after_proper_cut hSmin.isPrime hSdim hQnot hCmin⟩
  -- Helper: cut a 1D curve `C` using `hasseDeriv α (oldEmbedding (toGeneric Qrow))` when `¬ VanishesTo C Qrow l`!
  have hZero_of_not_van (T : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg)
      (hT : T ∈ AllTriples) (c4 : BJHCap) (Qrow : Row 4) (l : ℕ)
      (hQall : ∀ m ∈ (oldEmbedding (toGeneric Qrow)).support, Allowed3 c4 m)
      (hQord : ∀ γ ∈ hit T.2.2, K1_13.OrderAt Qrow (extend (s γ)) l)
      (hnotvan : ¬ VanishesTo T.2.2 (oldEmbedding (toGeneric Qrow)) l) :
      ((hit T.2.2).card : ℚ) ≤ mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) T.2.2 {4} := by
    obtain ⟨hCp, hCdim⟩ := hT_dim T hT
    obtain ⟨α, hαlt, hαnot, _⟩ := Koala6978.Jet4.AlgGeo.exists_proper_hasse_cut hCp hnotvan
    let pts := (hit T.2.2).image fun γ => jetPoint5Alg (extend (s γ))
    have hcard : pts.card = (hit T.2.2).card := Finset.card_image_of_injOn
      ((Koala6978.Jet4.Descent.jetPoint5Alg_injOn hm.to6978).mono (Finset.filter_subset _ _))
    rw [← hcard]
    refine point_bound6_cut_r (hcoords_of c4) hCp hCdim pts (fun z hz => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hγ).2)
      (hasseDeriv α (oldEmbedding (toGeneric Qrow))) (allowed3_hasseDeriv hQall α) hαnot (fun z hz => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
        by_cases hα4 : α (4 : Fin 5) = 0
        · let α4 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![α 0, α 1, α 2, α 3]
          have hαeq : α4.mapDomain Fin.castSucc = α := by
            ext i; fin_cases i
            · exact mapDomain_castSucc_apply_r α4 0
            · exact mapDomain_castSucc_apply_r α4 1
            · exact mapDomain_castSucc_apply_r α4 2
            · exact mapDomain_castSucc_apply_r α4 3
            · change (α4.mapDomain Fin.castSucc) (4 : Fin 5) = α (4 : Fin 5)
              rw [mapDomain_castSucc_last_r]; exact hα4.symm
          have hα4lt : α4.sum (fun _ c => c) < l := by
            have hsum_eq : (α4.mapDomain Fin.castSucc).sum (fun _ c => c) = α4.sum (fun _ c => c) :=
              Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
            rw [hαeq] at hsum_eq; exact hsum_eq ▸ hαlt
          have hcomm : hasseDeriv α (oldEmbedding (toGeneric Qrow)) =
              oldEmbedding (toGeneric (hasseDeriv α4 Qrow)) := by
            rw [← hαeq, ← oldEmbedding_hasseDeriv_r]; congr 1
            exact (Koala6978.Jet4.AlgGeo.hasseDeriv_map K1_13_6.genericCoeffs α4 Qrow).symm
          change evalAlg5 (extend (s γ)) (hasseDeriv α (oldEmbedding (toGeneric Qrow))) = 0
          rw [hcomm, hpt_old]
          have hord := Koala6978.Jet4.AlgGeo.orderAt_hasseDeriv (hQord γ hγ) α4
          have hpos : 0 < l - Koala6978.Jet4.AlgGeo.multiOrder α4 := by
            change 0 < l - α4.sum (fun _ c => c); omega
          exact K1_13_6_1.mem_markIdeal.mpr (atJet_eq_zero_of_orderAt_r hord hpos)
        · exfalso; apply hαnot
          have h0 : hasseDeriv α (oldEmbedding (toGeneric Qrow)) = 0 := by
            ext m; rw [Koala6978.Jet4.AlgGeo.coeff_hasseDeriv, MvPolynomial.coeff_zero]
            have hc0 : (oldEmbedding (toGeneric Qrow)).coeff (m + α) = 0 := by
              by_contra hne
              obtain ⟨u, _, hu⟩ := Finset.mem_image.mp
                (support_rename_castSucc_subset_r _ (MvPolynomial.mem_support_iff.mpr hne))
              have h4 := congrArg (fun e : Fin 5 →₀ ℕ => e (4 : Fin 5)) hu
              simp [Finsupp.add_apply, mapDomain_castSucc_last_r] at h4; omega
            rw [hc0, mul_zero]; rfl
          rw [h0]; exact T.2.2.zero_mem)
  have hZero1_card (T : _) (hT : T ∈ Zero1Triples) :
      ((hit T.2.2).card : ℚ) ≤ mixedDegree6 (capFamily6 capsZero1) T.2.2 {4} := by
    have hTf := Finset.mem_filter.mp hT
    exact hZero_of_not_van T hTf.1 c1 Q₁ l₁ hQ₁_allowed
      (fun γ hγ => hQ₁ord γ (Finset.mem_filter.mp hγ).1)
      (fun hv => hTf.2.1 (Or.inr ⟨hTf.2.2, hv⟩))
  have hZero3_card (T : _) (hT : T ∈ Zero3T) :
      ((hit T.2.2).card : ℚ) ≤ mixedDegree6 (capFamily6 capsZero3) T.2.2 {4} := by
    have hTf := Finset.mem_filter.mp hT
    rcases hZcases T.1.1 T.1.2 with ⟨_, Qrow, hQeq, hQbox, hQord⟩ | ⟨_, _, hlt, _⟩
    · have hnotv : ¬ VanishesTo T.2.2 (oldEmbedding (toGeneric Qrow)) l_Z := fun hv =>
        hTf.2.1 (Or.inl ⟨hTf.2.2, hQeq ▸ hv⟩)
      refine hZero_of_not_van T hTf.1 c3 Qrow l_Z (hrow_allowed Qrow q₃ hQbox) (fun γ hγ => ?_) hnotv
      have hγf := Finset.mem_filter.mp hγ
      have h2 := Finset.mem_sigma.mp (Finset.mem_sigma.mp hTf.1).2
      have hSmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp h2.1).1
      have hCmin := Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp h2.2).1
      have hZM : T.1.1 ≤ K1_13_6.markIdeal (extend (s γ)) := by
        intro g hg
        have hcyl : oldEmbedding g ∈ T.2.2 :=
          hCmin.1.2 (Ideal.mem_sup_left (hSmin.1.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem oldEmbedding hg))))
        have h0 : evalAlg5 (extend (s γ)) (oldEmbedding g) = 0 := hγf.2 hcyl
        rwa [hpt_old] at h0
      exact hQord γ hγf.1 hZM
    · omega
  -- Main-triple weight `denom ≤ rZ * wCurve`!
  have hMain_wt (T : _) (hT : T ∈ MainTriples) : denom ≤ rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 := by
    have hTf := Finset.mem_filter.mp hT
    unfold wCurve
    rcases hTf.2 with ⟨hr, hvZ⟩ | ⟨hr, hv1⟩
    · rw [ite_eq_left hr, ite_eq_left hvZ, hr]; exact hdenom1
    · rw [ite_eq_right hr, ite_eq_left hv1]
      rcases hcase2_ok with hall | ⟨_, _, hden2⟩
      · exfalso
        have hZf := Finset.mem_filter.mp T.1.2
        have hv := hall T.1.1 hZf.1 hZf.2.1 hZf.2.2
        rcases hZcases T.1.1 T.1.2 with ⟨hr', _⟩ | ⟨_, _, hlt, _⟩
        · exact hr hr'
        · have hnot : ¬ VanishesTo T.1.1 (toGeneric Q₁) l₁ := by
            intro hv'
            rcases hZcases T.1.1 T.1.2 with ⟨hr', _⟩ | ⟨α, hαsum, hαlt, hQeq⟩
            · exact hr hr'
            · exact hQZnot T.1.1 T.1.2 (hQeq ▸ hv' α (by change α.sum (fun _ c => c) < l₁; omega))
          exact hnot hv
      · rcases hZcases T.1.1 T.1.2 with ⟨hr', _⟩ | ⟨_, _, hrlt, _⟩
        · exact (hr hr').elim
        · have hr1 := hrZ1 T.1.1 T.1.2
          set a := rZ T.1.1 T.1.2
          set b := l₁ - a
          have hb1 : 1 ≤ b := by omega
          have h1 : a - 1 ≤ (a - 1) * b := Nat.le_mul_of_pos_right _ hb1
          have h2 : (a - 1) * b + b = a * b := by
            rw [show (a - 1) * b + b = (a - 1 + 1) * b by ring, Nat.sub_add_cancel hr1]
          have hpos : 1 ≤ a * b := Nat.mul_pos hr1 hb1
          omega
  -- Global `AllTriples` weighted sum for any `c4`!
  have hsum_all (c4 : BJHCap) (hc4 : Chamber3 c4) :
      ∑ T ∈ AllTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
        mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) T.2.2 {4} ≤
        (bjhMix ![c0, c1, c2, c3, c4] : ℚ) / 13824 := by
    have hsig : ∑ T ∈ AllTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
          mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) T.2.2 {4} =
        ∑ ZP ∈ Surfaces.attach, (rZ ZP.1 ZP.2 : ℚ) *
          ∑ S ∈ Graphs ZP.1, ∑ C ∈ Curves ZP S,
            (wCurve ZP C : ℚ) * mixedDegree6 (capFamily6 ![c0, c1, c2, c3, c4]) C {4} := by
      dsimp only [AllTriples]; rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun ZP _ => ?_
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => by ring
    rw [hsig]
    exact (Finset.sum_le_sum fun ZP _ => mul_le_mul_of_nonneg_left (hfiber_bound c4 ZP)
      (Nat.cast_nonneg _)).trans (hBKK_sum c4 hc4)
  have hwt_pos (T : Σ ZP : {x // x ∈ Surfaces}, Σ _ : Ideal GeoJets5Alg, Ideal GeoJets5Alg) :
      (1 : ℚ) ≤ (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) := by
    have h1 := hrZ1 T.1.1 T.1.2
    have h2 : 1 ≤ wCurve T.1 T.2.2 := by
      unfold wCurve; split_ifs with hr hvZ hv1
      · exact hl_Z
      · exact le_rfl
      · rcases hZcases T.1.1 T.1.2 with ⟨hr', _⟩ | ⟨_, _, hlt, _⟩
        · exact (hr hr').elim
        · omega
      · exact le_rfl
    exact_mod_cast Nat.mul_pos h1 h2
  have hZero1_sum : ∑ T ∈ Zero1Triples, ((hit T.2.2).card : ℚ) ≤ (bjhMix capsZero1 : ℚ) / 13824 := by
    calc ∑ T ∈ Zero1Triples, ((hit T.2.2).card : ℚ)
        ≤ ∑ T ∈ Zero1Triples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 capsZero1) T.2.2 {4} := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hnn := mixedDegree6_nonneg (capFamily6 capsZero1) (h0_of capsZero1) T.2.2 {4}
            (by rw [Finset.card_singleton]; exact (hT_dim T (Finset.filter_subset _ _ hT)).2.le)
          exact (hZero1_card T hT).trans (le_mul_of_one_le_left hnn (hwt_pos T))
      _ ≤ ∑ T ∈ AllTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 capsZero1) T.2.2 {4} :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T hT _ =>
            mul_nonneg (by positivity) (mixedDegree6_nonneg _ (h0_of capsZero1) _ _
              (by rw [Finset.card_singleton]; exact (hT_dim T hT).2.le))
      _ ≤ (bjhMix capsZero1 : ℚ) / 13824 := hsum_all c1 hch_base.2.1
  have hZero3_sum : ∑ T ∈ Zero3T, ((hit T.2.2).card : ℚ) ≤ (bjhMix capsZero3 : ℚ) / 13824 := by
    calc ∑ T ∈ Zero3T, ((hit T.2.2).card : ℚ)
        ≤ ∑ T ∈ Zero3T, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 capsZero3) T.2.2 {4} := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hnn := mixedDegree6_nonneg (capFamily6 capsZero3) (h0_of capsZero3) T.2.2 {4}
            (by rw [Finset.card_singleton]; exact (hT_dim T (Finset.filter_subset _ _ hT)).2.le)
          exact (hZero3_card T hT).trans (le_mul_of_one_le_left hnn (hwt_pos T))
      _ ≤ ∑ T ∈ AllTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 capsZero3) T.2.2 {4} :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T hT _ =>
            mul_nonneg (by positivity) (mixedDegree6_nonneg _ (h0_of capsZero3) _ _
              (by rw [Finset.card_singleton]; exact (hT_dim T hT).2.le))
      _ ≤ (bjhMix capsZero3 : ℚ) / 13824 := hsum_all c3 hch_base.2.2.2
  have hcard_split : (Γ.card : ℚ) ≤
      (∑ T ∈ MainTriples, ((hit T.2.2).card : ℚ)) +
      (∑ T ∈ Zero1Triples, ((hit T.2.2).card : ℚ)) +
      (∑ T ∈ Zero3T, ((hit T.2.2).card : ℚ)) := by
    have hsub : AllTriples ⊆ MainTriples ∪ (Zero1Triples ∪ Zero3T) := by
      intro T hT
      by_cases hm' : IsMain T.1 T.2.2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, hm'⟩)
      · by_cases hr : rZ T.1.1 T.1.2 = l₁
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT, hm', hr⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, hm', hr⟩))
    have h1 : Γ.card ≤ ∑ T ∈ AllTriples, (hit T.2.2).card :=
      (Finset.card_le_card hcover_Γ).trans Finset.card_biUnion_le
    have h2 : ∑ T ∈ AllTriples, (hit T.2.2).card ≤
        (∑ T ∈ MainTriples, (hit T.2.2).card) +
        (∑ T ∈ Zero1Triples, (hit T.2.2).card) +
        (∑ T ∈ Zero3T, (hit T.2.2).card) := by
      calc ∑ T ∈ AllTriples, (hit T.2.2).card
          ≤ ∑ T ∈ MainTriples ∪ (Zero1Triples ∪ Zero3T), (hit T.2.2).card := Finset.sum_le_sum_of_subset hsub
        _ ≤ (∑ T ∈ MainTriples, (hit T.2.2).card) + (∑ T ∈ Zero1Triples ∪ Zero3T, (hit T.2.2).card) :=
            finset_sum_union_le_nat _ _ _
        _ ≤ (∑ T ∈ MainTriples, (hit T.2.2).card) +
              ((∑ T ∈ Zero1Triples, (hit T.2.2).card) + (∑ T ∈ Zero3T, (hit T.2.2).card)) :=
            Nat.add_le_add_left (finset_sum_union_le_nat _ _ _) _
        _ = (∑ T ∈ MainTriples, (hit T.2.2).card) + (∑ T ∈ Zero1Triples, (hit T.2.2).card) +
              (∑ T ∈ Zero3T, (hit T.2.2).card) := (Nat.add_assoc _ _ _).symm
    exact_mod_cast h1.trans h2
  -- Final split on `useEnext = true` (`1.0×`!) vs `useEnext = false` (`1.7845×` unconditional `bvpPoly`!)
  cases huse : useEnext
  · -- `useEnext = false`: unconditional `bvpPoly` (`1.7845×`)!
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hMain_bvp (T : _) (hT : T ∈ MainTriples) :
        (1 : ℚ) ≤ mixedDegree6 (capFamily6 capsCnt) T.2.2 {4} ∧
        (incidenceGap6977 : ℚ) * ((hit T.2.2).card : ℚ) ≤
          (errors6977 : ℚ) * mixedDegree6 (capFamily6 capsMain) T.2.2 {4} + (incidenceGap6977 : ℚ) := by
      have hTf := Finset.mem_filter.mp hT
      obtain ⟨hCp, hCdim⟩ := hT_dim T hTf.1
      have hne : (hit T.2.2).Nonempty := by
        have h2 := Finset.mem_sigma.mp (Finset.mem_sigma.mp hTf.1).2
        obtain ⟨γ, hγ, hCM⟩ := (Finset.mem_filter.mp h2.2).2
        exact ⟨γ, Finset.mem_filter.mpr ⟨hγ, hCM⟩⟩
      have hcnt1 : (1 : ℚ) ≤ mixedDegree6 (capFamily6 capsCnt) T.2.2 {4} := by
        obtain ⟨γ₀, hγ₀⟩ := hne
        have hb := point_bound6_local_r (hcoords_of (4, 4, 1))
          (fun v => by fin_cases v <;> simp [Allowed3]) hCp hCdim {jetPoint5Alg (extend (s γ₀))}
          (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact (Finset.mem_filter.mp hγ₀).2)
          (Or.inl (by simp))
        simpa using hb
      set d_q : ℚ := mixedDegree6 (capFamily6 capsMain) T.2.2 {4}
      have hd_nn : 0 ≤ d_q := mixedDegree6_nonneg _ (h0_of capsMain) _ _
        (by rw [Finset.card_singleton]; exact hCdim.le)
      let d_nat : ℕ := Int.toNat ⌊d_q⌋
      have hd_le_q : (d_nat : ℚ) ≤ d_q := by
        have h2 : ((d_nat : ℕ) : ℤ) = ⌊d_q⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hd_nn)
        calc (d_nat : ℚ) = ((⌊d_q⌋ : ℤ) : ℚ) := by exact_mod_cast h2
          _ ≤ d_q := Int.floor_le d_q
      have hcnt_nat : incidenceGap6977 * (hit T.2.2).card ≤ errors6977 * d_nat + incidenceGap6977 := by
        refine nodeCapacity_count_77 (hm.mono (Finset.filter_subset _ _)) ?_
        let pers : Finset K1.I := Finset.univ.filter fun i => ∀ γ ∈ hit T.2.2, (s γ).eval (K1.node i) = w i
        refine ⟨pers, fun i hi γ hγ => (Finset.mem_filter.mp hi).2 γ hγ, fun i hi => ?_⟩
        obtain ⟨γ₁, hγ₁, hmiss⟩ : ∃ γ₁ ∈ hit T.2.2, (s γ₁).eval (K1.node i) ≠ w i := by
          by_contra! hall; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        let U := (hit T.2.2).filter fun γ => (s γ).eval (K1.node i) = w i
        let pts := U.image fun γ => jetPoint5Alg (extend (s γ))
        have hcard : pts.card = U.card := Finset.card_image_of_injOn
          ((Koala6978.Jet4.Descent.jetPoint5Alg_injOn hm.to6978).mono
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
        let D : GeoJets5Alg := bvpPoly 133439 f 133442 (K1.node i) (w i)
        have hDall : ∀ m ∈ D.support, Allowed3 (capsMain 4) m := by
          change ∀ m ∈ D.support, Allowed3 c4Main m
          simp only [c4Main, huse, Bool.false_eq_true, ↓reduceIte]
          exact bvpPoly_allowed3 hp hpt hf_box (by decide) _ _
        have hDnot : D ∉ T.2.2 := fun hmem => by
          have hγ₁Γ := (Finset.mem_filter.mp hγ₁).1
          exact hmiss ((evalAlg5_bvpPoly_iff (Nat.lt_succ_of_le (hm.degree γ₁ hγ₁Γ))
            (hon γ₁ hγ₁Γ) (hreg γ₁ hγ₁Γ) _ _).mp ((Finset.mem_filter.mp hγ₁).2 hmem))
        have hDvan : ∀ z ∈ pts, MvPolynomial.eval z D = 0 := fun z hz => by
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
          have hγf := Finset.mem_filter.mp hγ
          have hγΓ := (Finset.mem_filter.mp hγf.1).1
          exact (evalAlg5_bvpPoly_iff (Nat.lt_succ_of_le (hm.degree γ hγΓ))
            (hon γ hγΓ) (hreg γ hγΓ) _ _).mpr hγf.2
        have hpb := point_bound6_cut_r (hcoords_of c4Main) hCp hCdim pts (fun z hz => by
            obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2) D hDall hDnot hDvan
        rw [hcard] at hpb
        have hle_fl : (U.card : ℤ) ≤ ⌊d_q⌋ := Int.le_floor.mpr (by exact_mod_cast hpb)
        exact Int.ofNat_le.mp (hle_fl.trans (le_of_eq (Int.toNat_of_nonneg (Int.floor_nonneg.mpr hd_nn)).symm))
      have hcntQ : (incidenceGap6977 : ℚ) * ((hit T.2.2).card : ℚ) ≤
          (errors6977 : ℚ) * (d_nat : ℚ) + (incidenceGap6977 : ℚ) := by exact_mod_cast hcnt_nat
      exact ⟨hcnt1, by nlinarith [hd_le_q]⟩
    have hMain_sum :
        (denom : ℚ) * (incidenceGap6977 : ℚ) * (∑ T ∈ MainTriples, ((hit T.2.2).card : ℚ)) ≤
          (errors6977 : ℚ) * ((bjhMix capsMain : ℚ) / 13824) +
          (incidenceGap6977 : ℚ) * ((bjhMix capsCnt : ℚ) / 13824) := by
      have hstep : ∑ T ∈ MainTriples, (denom : ℚ) * (incidenceGap6977 : ℚ) * ((hit T.2.2).card : ℚ) ≤
          (errors6977 : ℚ) * (∑ T ∈ MainTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 capsMain) T.2.2 {4}) +
          (incidenceGap6977 : ℚ) * (∑ T ∈ MainTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 capsCnt) T.2.2 {4}) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun T hT => ?_
        obtain ⟨hcnt1, hmain_c⟩ := hMain_bvp T hT
        have hwtQ : (denom : ℚ) ≤ (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) := by exact_mod_cast hMain_wt T hT
        have hdm_nn := mixedDegree6_nonneg (capFamily6 capsMain) (h0_of capsMain) T.2.2 {4}
          (by rw [Finset.card_singleton]; exact (hT_dim T (Finset.filter_subset _ _ hT)).2.le)
        have h1 : (incidenceGap6977 : ℚ) * ((hit T.2.2).card : ℚ) ≤
            (errors6977 : ℚ) * mixedDegree6 (capFamily6 capsMain) T.2.2 {4} +
            (incidenceGap6977 : ℚ) * mixedDegree6 (capFamily6 capsCnt) T.2.2 {4} := by
          have hgap_nn : (0 : ℚ) ≤ (incidenceGap6977 : ℚ) := Nat.cast_nonneg _
          nlinarith
        have h2 := mul_le_mul hwtQ h1 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        linarith
      rw [← Finset.mul_sum] at hstep
      have hsub1 : (∑ T ∈ MainTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 capsMain) T.2.2 {4}) ≤
          ∑ T ∈ AllTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 capsMain) T.2.2 {4} :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ AllTriples)
          (fun T hT _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (mixedDegree6_nonneg _ (h0_of capsMain) _ _
              (by rw [Finset.card_singleton]; exact (hT_dim T hT).2.le)))
      have hsub2 : (∑ T ∈ MainTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 capsCnt) T.2.2 {4}) ≤
          ∑ T ∈ AllTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 capsCnt) T.2.2 {4} :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ AllTriples)
          (fun T hT _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (mixedDegree6_nonneg _ (h0_of capsCnt) _ _
              (by rw [Finset.card_singleton]; exact (hT_dim T hT).2.le)))
      have hm1 : (∑ T ∈ MainTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 capsMain) T.2.2 {4}) ≤ (bjhMix capsMain : ℚ) / 13824 :=
        hsub1.trans (hsum_all c4Main (by change Chamber3 (capsMain 4); exact hchMain 4))
      have hm2 : (∑ T ∈ MainTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
            mixedDegree6 (capFamily6 capsCnt) T.2.2 {4}) ≤ (bjhMix capsCnt : ℚ) / 13824 :=
        hsub2.trans (hsum_all (4, 4, 1) ⟨by decide, by decide⟩)
      exact hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hm2 (Nat.cast_nonneg _)))
    have hQ_final :
        ((13824 * denom * incidenceGap6977 * Γ.card : ℕ) : ℚ) ≤
          ((errors6977 * bjhMix capsMain + incidenceGap6977 * bjhMix capsCnt +
            denom * incidenceGap6977 * bjhMix capsZero1 +
            denom * incidenceGap6977 * bjhMix capsZero3 : ℕ) : ℚ) := by
      push_cast
      have hpos : (0 : ℚ) ≤ (denom : ℚ) * (incidenceGap6977 : ℚ) := by positivity
      have h1 : (denom : ℚ) * (incidenceGap6977 : ℚ) * (Γ.card : ℚ) ≤
          (errors6977 : ℚ) * ((bjhMix capsMain : ℚ) / 13824) +
          (incidenceGap6977 : ℚ) * ((bjhMix capsCnt : ℚ) / 13824) +
          (denom : ℚ) * (incidenceGap6977 : ℚ) * ((bjhMix capsZero1 : ℚ) / 13824) +
          (denom : ℚ) * (incidenceGap6977 : ℚ) * ((bjhMix capsZero3 : ℚ) / 13824) := by
        nlinarith [hcard_split, hMain_sum, hZero1_sum, hZero3_sum]
      linarith
    have hNat : 13824 * denom * incidenceGap6977 * Γ.card ≤
        errors6977 * bjhMix capsMain + incidenceGap6977 * bjhMix capsCnt +
        denom * incidenceGap6977 * bjhMix capsZero1 +
        denom * incidenceGap6977 * bjhMix capsZero3 := by exact_mod_cast hQ_final
    simpa only [capsMain, capsCnt, capsZero1, capsZero3, c4Main, huse, Bool.false_eq_true, ↓reduceIte] using hNat
  · -- `useEnext = true`: `1.0000×` ZERO `errors/gap` via `enextPoly f`!
    simp only [↓reduceIte]
    have hMain_enext (T : _) (hT : T ∈ MainTriples) :
        ((hit T.2.2).card : ℚ) ≤ mixedDegree6 (capFamily6 capsMain) T.2.2 {4} := by
      have hTf := Finset.mem_filter.mp hT
      obtain ⟨hCp, hCdim⟩ := hT_dim T hTf.1
      let pts := (hit T.2.2).image fun γ => jetPoint5Alg (extend (s γ))
      have hcard : pts.card = (hit T.2.2).card := Finset.card_image_of_injOn
        ((Koala6978.Jet4.Descent.jetPoint5Alg_injOn hm.to6978).mono (Finset.filter_subset _ _))
      rw [← hcard]
      have hEall : ∀ m ∈ (enextPoly f).support, Allowed3 (capsMain 4) m := by
        change ∀ m ∈ (enextPoly f).support, Allowed3 c4Main m
        simp only [c4Main, huse, ↓reduceIte]
        exact enextPoly_allowed3 hp hpt hf_box
      have hEnot : enextPoly f ∉ T.2.2 := by
        have hZf := Finset.mem_filter.mp T.1.2
        have h2 := Finset.mem_sigma.mp (Finset.mem_sigma.mp hTf.1).2
        have hSf := Finset.mem_filter.mp h2.1
        have hCf := Finset.mem_filter.mp h2.2
        exact henext_not huse T.1.1 hZf.1 hZf.2.1 T.2.1 hSf.1 hSf.2 (QZ T.1.1 T.1.2) T.2.2 hCf.1 hCf.2
      have hEvan : ∀ z ∈ pts, MvPolynomial.eval z (enextPoly f) = 0 := fun z hz => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
        have hγΓ := (Finset.mem_filter.mp hγ).1
        exact evalAlg5_enextPoly_eq_zero ((hm.degree γ hγΓ).trans_lt (by decide)) (hon γ hγΓ) (hreg γ hγΓ)
      exact point_bound6_cut_r (hcoords_of c4Main) hCp hCdim pts (fun z hz => by
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hγ).2)
        (enextPoly f) hEall hEnot hEvan
    have hMain_sum :
        (denom : ℚ) * (∑ T ∈ MainTriples, ((hit T.2.2).card : ℚ)) ≤
          (bjhMix capsMain : ℚ) / 13824 := by
      calc (denom : ℚ) * (∑ T ∈ MainTriples, ((hit T.2.2).card : ℚ))
          = ∑ T ∈ MainTriples, (denom : ℚ) * ((hit T.2.2).card : ℚ) := Finset.mul_sum _ _ _
        _ ≤ ∑ T ∈ MainTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
              mixedDegree6 (capFamily6 capsMain) T.2.2 {4} := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hwtQ : (denom : ℚ) ≤ (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) := by exact_mod_cast hMain_wt T hT
            have hcardQ := hMain_enext T hT
            have hdm_nn := mixedDegree6_nonneg (capFamily6 capsMain) (h0_of capsMain) T.2.2 {4}
              (by rw [Finset.card_singleton]; exact (hT_dim T (Finset.filter_subset _ _ hT)).2.le)
            nlinarith [show (0 : ℚ) ≤ (denom : ℚ) from Nat.cast_nonneg _]
        _ ≤ ∑ T ∈ AllTriples, (rZ T.1.1 T.1.2 * wCurve T.1 T.2.2 : ℚ) *
              mixedDegree6 (capFamily6 capsMain) T.2.2 {4} :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ AllTriples) fun T hT _ =>
              mul_nonneg (by positivity) (mixedDegree6_nonneg _ (h0_of capsMain) _ _
                (by rw [Finset.card_singleton]; exact (hT_dim T hT).2.le))
        _ ≤ (bjhMix capsMain : ℚ) / 13824 := hsum_all c4Main (by change Chamber3 (capsMain 4); exact hchMain 4)
    have hQ_final :
        ((13824 * denom * Γ.card : ℕ) : ℚ) ≤
          ((bjhMix capsMain + denom * bjhMix capsZero1 + denom * bjhMix capsZero3 : ℕ) : ℚ) := by
      push_cast
      have hpos : (0 : ℚ) ≤ (denom : ℚ) := Nat.cast_nonneg _
      have h1 : (denom : ℚ) * (Γ.card : ℚ) ≤
          (bjhMix capsMain : ℚ) / 13824 +
          (denom : ℚ) * ((bjhMix capsZero1 : ℚ) / 13824) +
          (denom : ℚ) * ((bjhMix capsZero3 : ℚ) / 13824) := by
        nlinarith [hcard_split, hMain_sum, hZero1_sum, hZero3_sum]
      linarith
    have hNat : 13824 * denom * Γ.card ≤
        bjhMix capsMain + denom * bjhMix capsZero1 + denom * bjhMix capsZero3 := by exact_mod_cast hQ_final
    simpa only [capsMain, capsZero1, capsZero3, c4Main, huse, ↓reduceIte] using hNat

end BKK4Cut5DGen

/-! ## Section 6.5: Persistent Factor Divisibility (`R^7 ∣ Q_PR(43)`), `x`-Degree Transfer, and `Γ_lead` -/

section BadPersAndLead

open Koala6978.Jet4.Subcase2bCertBase (g0Box chShape)

/-- Pure-`ℕ` kernel check over ALL 289 persistent shapes (`1 ≤ t ≤ 3, 3t ≤ j ≤ 10, 1 ≤ b ≤ maxPersistentB j,
    j - t ≤ 2b`): `2 * B_A(g0Box R, chShape R, PR) + 37 * B_A(g0Box R, chShape R, sep R) ≤ 1920 * 74 * capW8000(W R) * CAP_UNIT`. -/
private def checkPersPR37 : Bool :=
  (List.range 3).all fun t0 =>
    let t := t0 + 1
    (List.range 11).all fun j =>
      if 3 * t ≤ j then
        (List.range (maxPersistentB j + 1)).all fun b =>
          if 1 ≤ b && j - t ≤ 2 * b then
            let s : Shape := ⟨b, j, t⟩
            let sepS : Shape := ⟨b - 1, j - 3, t - 1⟩
            let lhs := 2 * Koala6978.Jet4.Subcase2bCore.B_A (g0Box b j t) (chShape s) ⟨4024, 1744, 540⟩ +
              37 * Koala6978.Jet4.Subcase2bCore.B_A (g0Box b j t) (chShape s) (chShape sepS)
            let rhs := 1920 * 74 * capW8000 (linWeight 1 5 9 s) * CAP_UNIT
            decide (lhs ≤ rhs)
          else true
      else true

private theorem checkPersPR37_eq_true : checkPersPR37 = true := by decide +kernel

theorem pers_ba_pr37_le {s : Shape}
    (ht1 : 1 ≤ s.t) (ht3 : s.t ≤ 3) (h3t : 3 * s.t ≤ s.j) (hj10 : s.j ≤ 10)
    (hb1 : 1 ≤ s.b) (hbm : s.b ≤ maxPersistentB s.j) (hjt : s.j - s.t ≤ 2 * s.b) :
    2 * Koala6978.Jet4.Subcase2bCore.B_A (g0Box s.b s.j s.t) (chShape s) ⟨4024, 1744, 540⟩ +
      37 * Koala6978.Jet4.Subcase2bCore.B_A (g0Box s.b s.j s.t) (chShape s) (chShape ⟨s.b - 1, s.j - 3, s.t - 1⟩) ≤
      1920 * 74 * capW8000 (linWeight 1 5 9 s) * CAP_UNIT := by
  have h0 := checkPersPR37_eq_true
  unfold checkPersPR37 at h0
  rw [List.all_eq_true] at h0
  have h1 := h0 (s.t - 1) (List.mem_range.mpr (by omega))
  simp only [show s.t - 1 + 1 = s.t by omega] at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 s.j (List.mem_range.mpr (by omega))
  rw [ite_eq_left h3t, List.all_eq_true] at h2
  have h3 := h2 s.b (List.mem_range.mpr (by omega))
  have hcond : (1 ≤ s.b && s.j - s.t ≤ 2 * s.b) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hb1, hjt⟩
  rw [ite_eq_left hcond, decide_eq_true_eq] at h3
  cases s; exact h3

/-- Ring homomorphism `Row 4 →+* Polynomial (MvPolynomial (Fin 4) Geom)` viewing a `Row 4`
    polynomial as a univariate polynomial in `x` over the integral domain `MvPolynomial (Fin 4) Geom`. -/
private noncomputable def row4ToPolyX : Row 4 →+* Polynomial (MvPolynomial (Fin 4) Geom) :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i => Polynomial.C (MvPolynomial.X i))

private theorem coeff_coeff_row4ToPolyX (P : Row 4) (d : ℕ) (m : Fin 4 →₀ ℕ) :
    ((row4ToPolyX P).coeff d).coeff m = (P.coeff m).coeff d := by
  induction P using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [row4ToPolyX, MvPolynomial.eval₂Hom_monomial]
    have hprod : (n.prod fun i e => (Polynomial.C (MvPolynomial.X i) : Polynomial (MvPolynomial (Fin 4) Geom)) ^ e) =
        Polynomial.C (MvPolynomial.monomial n (1 : Geom)) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => by rw [map_pow]
    rw [hprod, Polynomial.coeff_mul_C]
    change ((Polynomial.map MvPolynomial.C c).coeff d * MvPolynomial.monomial n (1 : Geom)).coeff m = _
    rw [Polynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm]
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]

private theorem row4ToPolyX_injective : Function.Injective row4ToPolyX := by
  intro p q h
  apply MvPolynomial.ext; intro m
  apply Polynomial.ext; intro d
  rw [← coeff_coeff_row4ToPolyX, ← coeff_coeff_row4ToPolyX, h]

/-- **`x`-Degree Monotonicity under Divisibility in `Row 4`:**
    if `R_row ∣ Q` with `Q ≠ 0` and every coefficient of `Q` has `natDegree ≤ D_x`,
    then every coefficient of `R_row` has `natDegree ≤ D_x`! -/
theorem natDegree_le_of_dvd_row4 {R_row Q : Row 4} {D_x : ℕ}
    (hQ0 : Q ≠ 0) (hdvd : R_row ∣ Q)
    (hQdeg : ∀ m ∈ Q.support, (Q.coeff m).natDegree ≤ D_x) :
    ∀ m ∈ R_row.support, (R_row.coeff m).natDegree ≤ D_x := by
  obtain ⟨H, rfl⟩ := hdvd
  have hR0 : R_row ≠ 0 := left_ne_zero_of_mul hQ0
  have hH0 : H ≠ 0 := right_ne_zero_of_mul hQ0
  have hR_ne : row4ToPolyX R_row ≠ 0 := fun h => hR0 (row4ToPolyX_injective (h.trans (map_zero _).symm))
  have hH_ne : row4ToPolyX H ≠ 0 := fun h => hH0 (row4ToPolyX_injective (h.trans (map_zero _).symm))
  have hQ_natDeg : (row4ToPolyX (R_row * H)).natDegree ≤ D_x := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    apply MvPolynomial.ext; intro m
    rw [coeff_coeff_row4ToPolyX, MvPolynomial.coeff_zero]
    by_cases hm : m ∈ (R_row * H).support
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hQdeg m hm).trans_lt hd)
    · rw [MvPolynomial.notMem_support_iff.mp hm, Polynomial.coeff_zero]; rfl
  have hR_natDeg : (row4ToPolyX R_row).natDegree ≤ D_x := by
    rw [map_mul, Polynomial.natDegree_mul hR_ne hH_ne] at hQ_natDeg
    omega
  intro m _
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [← coeff_coeff_row4ToPolyX, Polynomial.coeff_eq_zero_of_natDegree_lt (hR_natDeg.trans_lt hd)]
  simp

/-- Extract exact multiplicity `m` of an irreducible `R_row : Row 4` (`1 ≤ (shape R_row).t`) in `Q ≠ 0`:
    `Q = R_row ^ m * H ∧ ¬ (R_row ∣ H)`. -/
theorem exists_pow_mul_not_dvd_row4 {R_row Q : Row 4}
    (hR : Irreducible R_row) (hRt : 1 ≤ (K1_13.shape R_row).t) (hQ0 : Q ≠ 0) :
    ∃ (m : ℕ) (H : Row 4), Q = R_row ^ m * H ∧ ¬ (R_row ∣ H) := by
  have hgen : ∀ n : ℕ, ∀ Q : Row 4, Q ≠ 0 → (K1_13.shape Q).t ≤ n →
      ∃ (m : ℕ) (H : Row 4), Q = R_row ^ m * H ∧ ¬ (R_row ∣ H) := by
    intro n
    induction n with
    | zero =>
      intro Q hQ0 hQt
      refine ⟨0, Q, by simp, fun hdvd => ?_⟩
      obtain ⟨H, rfl⟩ := hdvd
      have hH0 : H ≠ 0 := right_ne_zero_of_mul hQ0
      have hmul := shape4_mul_eq (k := GenericField)
        (show toGen R_row ≠ 0 from fun h0 => hR.ne_zero (toGen_injective (h0.trans (map_zero _).symm)))
        (show toGen H ≠ 0 from fun h0 => hH0 (toGen_injective (h0.trans (map_zero _).symm)))
      have hshR : (shape4 (toGen R_row)).t = (K1_13.shape R_row).t := by
        rw [shape4_toGen]
      have hshRH : (shape4 (toGen (R_row * H))).t = (K1_13.shape (R_row * H)).t := by
        rw [shape4_toGen]
      rw [map_mul] at hshRH
      omega
    | succ n ih =>
      intro Q hQ0 hQt
      by_cases hdvd : R_row ∣ Q
      · obtain ⟨Q', rfl⟩ := hdvd
        have hQ'0 : Q' ≠ 0 := right_ne_zero_of_mul hQ0
        have hQ't : (K1_13.shape Q').t ≤ n := by
          have hmul := shape4_mul_eq (k := GenericField)
            (show toGen R_row ≠ 0 from fun h0 => hR.ne_zero (toGen_injective (h0.trans (map_zero _).symm)))
            (show toGen Q' ≠ 0 from fun h0 => hQ'0 (toGen_injective (h0.trans (map_zero _).symm)))
          have hshR : (shape4 (toGen R_row)).t = (K1_13.shape R_row).t := by rw [shape4_toGen]
          have hshQ' : (shape4 (toGen Q')).t = (K1_13.shape Q').t := by rw [shape4_toGen]
          have hshRQ' : (shape4 (toGen (R_row * Q'))).t = (K1_13.shape (R_row * Q')).t := by rw [shape4_toGen]
          rw [map_mul] at hshRQ'
          omega
        obtain ⟨m, H, hEq, hndvd⟩ := ih Q' hQ'0 hQ't
        exact ⟨m + 1, H, by rw [hEq, pow_succ', mul_assoc], hndvd⟩
      · exact ⟨0, Q, by simp, hdvd⟩
  exact hgen (K1_13.shape Q).t Q hQ0 le_rfl

/-- **`IsBadPers` Divisibility Theorem (`bad_pers_pow7_dvd_pr43`):**
    If `Q₁ : Row 4` is ANY nonzero polynomial in `Box_PR = (4024, 1744, 540)` that vanishes to order
    `≥ 43` on every prime in the mixed pool `T = T1.disjSum T2`, then EVERY bad persistent irreducible
    `R_row` (`capW8000 (W R_row) * CAP_UNIT < m(T_R)`) satisfies **`R_row ^ 7 ∣ Q₁`**! -/
theorem bad_pers_pow7_dvd_pr43
    {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hm : Messages6977 w Γ s)
    (T1 : Finset GenJets) (Γ₁ : GenJets → Finset K1.K)
    (hT1_irred : ∀ F ∈ T1, Irreducible F)
    (T2 : Finset (Ideal GeoJets)) (Γ₂ : Ideal GeoJets → Finset K1.K)
    (hgood : ∀ ZP ∈ T2, GoodSurface2b hm ZP (Γ₂ ZP))
    (Q₁ : Row 4) (hQ₁0 : Q₁ ≠ 0) (hQ₁box : InBox (K1_13.shape Q₁) ⟨4024, 1744, 540⟩)
    (hQ₁_T1 : ∀ F ∈ T1, F ^ 43 ∣ toGen Q₁)
    (hQ₁_T2 : ∀ ZP (hZP : ZP ∈ T2),
      letI : (ZP.comap genToGeo).IsPrime := by haveI := (hgood ZP hZP).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
      MemSymbolicPower (ZP.comap genToGeo) 43 (toGen Q₁))
    {R_row : Row 4} (hR_irr : Irreducible R_row) (hR_gen_irr : Irreducible (toGen R_row))
    (hpers : isPersPR714Shape2b (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t = true)
    (hgt : capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT <
      ∑ i ∈ (T1.disjSum T2).filter (fun i => toGen R_row ∈ Sum.elim
        (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo) i),
        (Sum.elim Γ₁ Γ₂ i).card) :
    R_row ^ 7 ∣ Q₁ := by
  classical
  let T : Finset (GenJets ⊕ Ideal GeoJets) := T1.disjSum T2
  let P : GenJets ⊕ Ideal GeoJets → Ideal GenJets :=
    Sum.elim (fun F => Ideal.span ({F} : Set GenJets)) (fun ZP => ZP.comap genToGeo)
  let Γ_of : GenJets ⊕ Ideal GeoJets → Finset K1.K := Sum.elim Γ₁ Γ₂
  have hp_parts : 1 ≤ (K1_13.shape R_row).t ∧ (K1_13.shape R_row).t ≤ 3 ∧
      3 * (K1_13.shape R_row).t ≤ (K1_13.shape R_row).j ∧ (K1_13.shape R_row).j ≤ 10 ∧
      (K1_13.shape R_row).b ≤ maxPersistentB (K1_13.shape R_row).j := by
    unfold isPersPR714Shape2b at hpers
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpers
    exact ⟨hpers.1.1.1.1, hpers.1.1.1.2, hpers.1.1.2, hpers.1.2, hpers.2⟩
  obtain ⟨m, H, hQeq, hndvd⟩ := exists_pow_mul_not_dvd_row4 hR_irr hp_parts.1 hQ₁0
  by_cases hm7 : 7 ≤ m
  · exact ⟨R_row ^ (m - 7) * H, by rw [hQeq, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hm7]⟩
  · exfalso
    have hH0 : H ≠ 0 := fun h0 => hQ₁0 (by rw [hQeq, h0, mul_zero])
    have hRgen0 : toGen R_row ≠ 0 := hR_gen_irr.ne_zero
    have hHgen0 : toGen H ≠ 0 := fun h0 => hH0 (toGen_injective (h0.trans (map_zero _).symm))
    -- Show `¬ toGen R_row ∣ toGen H` in `GenJets` (otherwise clearing denominators gives `R_row ∣ H` in `Row 4`)!
    have hndvd_gen : ¬ (toGen R_row ∣ toGen H) := by
      intro hd
      obtain ⟨G, hG⟩ := hd
      obtain ⟨G_row, c, hc0, hGmap⟩ : ∃ (G_row : Row 4) (c : Polynomial Geom), c ≠ 0 ∧
          MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * G = toGen G_row := by
        -- Clear finite denominators of `G`!
        let denOf (u : Fin 4 →₀ ℕ) : Polynomial Geom :=
          (Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))).2.1
        have hden0 (u : Fin 4 →₀ ℕ) : denOf u ≠ 0 :=
          mem_nonZeroDivisors_iff_ne_zero.mp (Classical.choose (IsLocalization.mk'_surjective
            (nonZeroDivisors (Polynomial Geom)) (G.coeff u))).2.2
        let c : Polynomial Geom := ∏ u ∈ G.support, denOf u
        have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => hden0 u
        have hnum (u : Fin 4 →₀ ℕ) (hu : u ∈ G.support) :
            ∃ a : Polynomial Geom, algebraMap (Polynomial Geom) GenericField a =
              algebraMap (Polynomial Geom) GenericField c * G.coeff u := by
          let pr := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))
          have hpr := Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (G.coeff u))
          have hd_spec : algebraMap (Polynomial Geom) GenericField (denOf u) * G.coeff u =
              algebraMap (Polynomial Geom) GenericField pr.1 := by
            rw [← hpr]; exact IsLocalization.mk'_spec' GenericField pr.1 pr.2
          have hdiv : denOf u ∣ c := Finset.dvd_prod_of_mem denOf hu
          obtain ⟨q, hq⟩ := hdiv
          refine ⟨q * pr.1, ?_⟩
          rw [map_mul, hq, map_mul, mul_comm (algebraMap (Polynomial Geom) GenericField (denOf u)),
            mul_assoc, hd_spec]
        choose a ha using hnum
        let G_row : Row 4 := ∑ u ∈ G.support, MvPolynomial.monomial u (if h : u ∈ G.support then a u h else 0)
        refine ⟨G_row, c, hc0, ?_⟩
        apply MvPolynomial.ext; intro u
        rw [MvPolynomial.coeff_C_mul]
        change algebraMap (Polynomial Geom) GenericField c * G.coeff u =
          algebraMap (Polynomial Geom) GenericField (G_row.coeff u)
        by_cases hu : u ∈ G.support
        · have hGu : G_row.coeff u = a u hu := by
            dsimp only [G_row]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single u]
            · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, dif_pos hu]
            · intro b _ hbu; rw [MvPolynomial.coeff_monomial, ite_eq_right hbu]
            · intro h; exact (h hu).elim
          rw [hGu, ha u hu]
        · have hGu : G_row.coeff u = 0 := by
            dsimp only [G_row]; rw [MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun b hb => ?_
            rw [MvPolynomial.coeff_monomial, ite_eq_right (fun (h : b = u) => hu (h ▸ hb))]
          rw [hGu, map_zero, MvPolynomial.notMem_support_iff.mp hu, mul_zero]
      have hmul_row : MvPolynomial.C c * H = R_row * G_row := by
        apply toGen_injective
        rw [map_mul, map_mul, ← hGmap, hG]
        have hC : toGen (MvPolynomial.C c) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) :=
          MvPolynomial.map_C _ _
        rw [hC]; ring
      have hRprime : Prime R_row := UniqueFactorizationMonoid.irreducible_iff_prime.mp hR_irr
      have hR_not_C : ¬ (R_row ∣ MvPolynomial.C c) := by
        intro ⟨D, hD⟩
        have hD0 : D ≠ 0 := fun h0 => hc0 (MvPolynomial.C_injective (Fin 4) (Polynomial Geom) (by rw [hD, h0, mul_zero, map_zero]))
        have hmul := shape4_mul_eq (k := GenericField) hRgen0
          (show toGen D ≠ 0 from fun h0 => hD0 (toGen_injective (h0.trans (map_zero _).symm)))
        have hshR : (shape4 (toGen R_row)).t = (K1_13.shape R_row).t := by rw [shape4_toGen]
        have hshC : (shape4 (toGen (MvPolynomial.C c))).t = 0 := by
          have hcMap : toGen (MvPolynomial.C c) = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) :=
            MvPolynomial.map_C _ _
          rw [hcMap]; change (MvPolynomial.C _ : GenJets).degreeOf 3 = 0
          exact MvPolynomial.degreeOf_C _ _
        rw [hD, map_mul] at hshC
        omega
      exact hndvd ((hRprime.dvd_or_dvd ⟨G_row, hmul_row⟩).resolve_left hR_not_C)
    have hrel_RH : IsRelPrime (toGen R_row) (toGen H) :=
      hR_gen_irr.isRelPrime_iff_not_dvd.mpr hndvd_gen
    -- Now show NO `Sum.inl F ∈ T_R` can exist!
    let T_R := T.filter fun i => toGen R_row ∈ P i
    have hno_T1 : ∀ F : GenJets, Sum.inl F ∉ T_R := by
      intro F hFT
      have hFT1 : F ∈ T1 := by
        rcases Finset.mem_disjSum.mp (Finset.mem_filter.mp hFT).1 with ⟨F', hF', hEq⟩ | ⟨_, _, hEq⟩
        · cases hEq; exact hF'
        · cases hEq
      have hF_dvd_R : F ∣ toGen R_row := Ideal.mem_span_singleton.mp (Finset.mem_filter.mp hFT).2
      have hR_dvd_F : toGen R_row ∣ F := (hT1_irred F hFT1).dvd_symm hR_gen_irr hF_dvd_R
      have hR43 : (toGen R_row) ^ 43 ∣ toGen Q₁ := (pow_dvd_pow_of_dvd hR_dvd_F 43).trans (hQ₁_T1 F hFT1)
      rw [hQeq, map_mul, map_pow] at hR43
      obtain ⟨U, hU⟩ := hR43
      have hR_dvd_H : toGen R_row ∣ toGen H := by
        refine ⟨(toGen R_row) ^ (42 - m) * U, mul_left_cancel₀ (pow_ne_zero m hRgen0) ?_⟩
        calc (toGen R_row) ^ m * toGen H = (toGen R_row) ^ 43 * U := hU
          _ = (toGen R_row) ^ m * (toGen R_row * ((toGen R_row) ^ (42 - m) * U)) := by
              rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add, show m + 1 + (42 - m) = 43 by omega]
      exact hndvd_gen hR_dvd_H
    -- Hence EVERY `i ∈ T_R` is `Sum.inr ZP` (`ZP ∈ T2`)!
    let S2 : Finset (Ideal GeoJets) := T2.filter fun ZP => toGen R_row ∈ ZP.comap genToGeo
    have hcard_eq : (∑ i ∈ T_R, (Γ_of i).card) = ∑ ZP ∈ S2, (Γ₂ ZP).card := by
      symm
      refine Finset.sum_nbij Sum.inr (fun ZP hZ => by
        have hf := Finset.mem_filter.mp hZ
        exact Finset.mem_filter.mpr ⟨Finset.mem_disjSum.mpr (Or.inr ⟨ZP, hf.1, rfl⟩), hf.2⟩)
        (fun _ _ _ _ h => Sum.inr.inj h) ?_ (fun _ _ => rfl)
      intro i hi
      rcases Finset.mem_disjSum.mp (Finset.mem_filter.mp hi).1 with ⟨F, _, rfl⟩ | ⟨ZP, hZP, rfl⟩
      · exact absurd hi (hno_T1 F)
      · exact ⟨ZP, Finset.mem_filter.mpr ⟨hZP, (Finset.mem_filter.mp hi).2⟩, rfl⟩
    -- Split `S2 = S2_1 ∪ S2_ge2` according to `orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) = 1` vs `≥ 2`!
    let S2_1 := S2.filter fun ZP => orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) = 1
    let S2_ge2 := S2.filter fun ZP => 2 ≤ orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row)
    have hS2_cov : S2 ⊆ S2_1 ∪ S2_ge2 := by
      intro ZP hZP
      have hZf := Finset.mem_filter.mp hZP
      haveI : (ZP.comap genToGeo).IsPrime := by haveI := (hgood ZP hZf.1).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
      have hpos : 1 ≤ orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) := by
        rw [orderAtPrimeGen0_of_isPrime]; exact orderAtPrimeGen_pos_of_mem _ hZf.2 hRgen0
      by_cases h1 : orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hZP, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hZP, by omega⟩)
    -- Bound 1 on `S2_1`: `vP(H) ≥ 43 - m ≥ 37`, so `1920 * 37 * m(S2_1) ≤ B_A(g0Box R, chShape R, PR)`!
    have hshR : shape4 (toGen R_row) = K1_13.shape R_row := shape4_toGen R_row
    have hR_b1 : 1 ≤ (K1_13.shape R_row).b := by
      have : (K1_13.shape R_row).t ≤ (K1_13.shape R_row).b := by
        have := shape4_three_t_le_j (toGen R_row)
        have hjt := shape4_j_le_two_b_add_t (toGen R_row)
        rw [hshR] at this hjt; omega
      omega
    have hR_jt : (K1_13.shape R_row).j - (K1_13.shape R_row).t ≤ 2 * (K1_13.shape R_row).b := by
      have := shape4_j_le_two_b_add_t (toGen R_row); rw [hshR] at this; omega
    let g0B : Shape := g0Box (K1_13.shape R_row).b (K1_13.shape R_row).j (K1_13.shape R_row).t
    have hbox_g0 : InBox (shape4 (toGen R_row)) g0B := by
      rw [hshR]; unfold g0B g0Box InBox; exact ⟨le_max_left _ _, le_max_left _ _, le_rfl⟩
    have hg0_jb : g0B.j ≤ g0B.b := le_max_right _ _
    have hg0_t1 : 1 ≤ g0B.t := hp_parts.1
    have hg0_3t : 3 * g0B.t + 3 ≤ g0B.j := le_max_right _ _
    have hS2_1_le : 1920 * 37 * (∑ ZP ∈ S2_1, (Γ₂ ZP).card) ≤
        Koala6978.Jet4.Subcase2bCore.B_A g0B (chShape (K1_13.shape R_row)) ⟨4024, 1744, 540⟩ := by
      have hbent := bent_mixed_weighted_77 hm S2_1 Γ₂
        (fun ZP hZ => hgood ZP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hZ)))
        g0B (toGen R_row) hR_gen_irr (by rw [hshR]; exact hp_parts.1)
        (by rw [hshR]; exact hp_parts.2.1.trans_lt (by decide))
        (fun ZP hZ => (Finset.mem_filter.mp (Finset.filter_subset _ _ hZ)).2)
        hbox_g0 hg0_jb hg0_t1 hg0_3t (toGen R_row) (toGen H) hRgen0 hHgen0 hrel_RH
      have hH_box : InBox (chShape (shape4 (toGen H))) ⟨4024, 1744, 540⟩ := by
        have hHb : (shape4 (toGen H)).b ≤ (shape4 (toGen Q₁)).b := by
          by_cases hm0 : m = 0
          · subst hm0; rw [pow_zero, one_mul] at hQeq; rw [hQeq]
          · have hm_ne : (toGen R_row) ^ m ≠ 0 := pow_ne_zero m hRgen0
            have hmul := shape4_mul_eq (k := GenericField) hm_ne hHgen0
            rw [hQeq, map_mul, map_pow]; omega
        have hHj : (shape4 (toGen H)).j ≤ (shape4 (toGen Q₁)).j := by
          by_cases hm0 : m = 0
          · subst hm0; rw [pow_zero, one_mul] at hQeq; rw [hQeq]
          · have hm_ne : (toGen R_row) ^ m ≠ 0 := pow_ne_zero m hRgen0
            have hmul := shape4_mul_eq (k := GenericField) hm_ne hHgen0
            rw [hQeq, map_mul, map_pow]; omega
        have hHt : (shape4 (toGen H)).t ≤ (shape4 (toGen Q₁)).t := by
          by_cases hm0 : m = 0
          · subst hm0; rw [pow_zero, one_mul] at hQeq; rw [hQeq]
          · have hm_ne : (toGen R_row) ^ m ≠ 0 := pow_ne_zero m hRgen0
            have hmul := shape4_mul_eq (k := GenericField) hm_ne hHgen0
            rw [hQeq, map_mul, map_pow]; omega
        have hHb' : (shape4 (toGen H)).b ≤ 4024 := by rw [shape4_toGen Q₁] at hHb; exact hHb.trans hQ₁box.1
        have hHj' : (shape4 (toGen H)).j ≤ 1744 := by rw [shape4_toGen Q₁] at hHj; exact hHj.trans hQ₁box.2.1
        have hHt' : (shape4 (toGen H)).t ≤ 540 := by rw [shape4_toGen Q₁] at hHt; exact hHt.trans hQ₁box.2.2
        unfold chShape InBox
        exact ⟨max_le hHb' (hHj'.trans (by decide)), hHj', hHt'⟩
      have hchR_ok : (chShape (shape4 (toGen R_row))).j ≤ (chShape (shape4 (toGen R_row))).b ∧
          3 * (chShape (shape4 (toGen R_row))).t ≤ (chShape (shape4 (toGen R_row))).j := by
        unfold chShape; exact ⟨le_max_right _ _, by rw [hshR]; exact hp_parts.2.2.1⟩
      have hba_mono := Koala6978.Jet4.Subcase2bCore.B_A_mono_right hg0_jb hg0_t1 hg0_3t hchR_ok hH_box
      rw [hshR] at hba_mono
      have hsum_ge : 37 * (∑ ZP ∈ S2_1, (Γ₂ ZP).card) ≤
          ∑ ZP ∈ S2_1, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
            orderAtPrimeGen0 (ZP.comap genToGeo) (toGen H) * (Γ₂ ZP).card := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ZP hZP => ?_
        have hZ1 := Finset.mem_filter.mp hZP
        have hZ2 := Finset.mem_filter.mp hZ1.1
        haveI : (ZP.comap genToGeo).IsPrime := by haveI := (hgood ZP hZ2.1).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
        have hht2 : (ZP.comap genToGeo).height = 2 :=
          (height_comap_genToGeo_eq (hgood ZP hZ2.1).hZ_prime).trans (hgood ZP hZ2.1).hZ_ht
        have h43 : 43 ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen Q₁) :=
          orderAtPrimeGen_ge_of_mem_symPow _ 43 (toGen Q₁)
            (fun h0 => hQ₁0 (toGen_injective (h0.trans (map_zero _).symm))) (hQ₁_T2 ZP hZ2.1)
        have hmul_pow : ∀ k : ℕ, orderAtPrimeGen (ZP.comap genToGeo) ((toGen R_row) ^ k) =
            k * orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) := by
          intro k; induction k with
          | zero => simp [orderAtPrimeGen_zero_of_not_mem _ (Ideal.IsPrime.one_notMem _)]
          | succ k ih =>
            rw [pow_succ, orderAtPrimeGen_mul _ hht2 (pow_ne_zero k hRgen0) hRgen0, ih, Nat.succ_mul]
        have hvQ : orderAtPrimeGen (ZP.comap genToGeo) (toGen Q₁) =
            m * orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) + orderAtPrimeGen (ZP.comap genToGeo) (toGen H) := by
          rw [hQeq, map_mul, map_pow, orderAtPrimeGen_mul _ hht2 (pow_ne_zero m hRgen0) hHgen0, hmul_pow]
        have hvR1 : orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) = 1 := by
          have := hZ1.2; rwa [orderAtPrimeGen0_of_isPrime] at this
        rw [hvR1, mul_one] at hvQ
        have hvH : 37 ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen H) := by omega
        rw [hZ1.2, one_mul, orderAtPrimeGen0_of_isPrime]
        exact Nat.mul_le_mul_right _ hvH
      calc 1920 * 37 * (∑ ZP ∈ S2_1, (Γ₂ ZP).card)
          = 1920 * (37 * (∑ ZP ∈ S2_1, (Γ₂ ZP).card)) := by ring
        _ ≤ 1920 * (∑ ZP ∈ S2_1, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
              orderAtPrimeGen0 (ZP.comap genToGeo) (toGen H) * (Γ₂ ZP).card) := Nat.mul_le_mul_left 1920 hsum_ge
        _ ≤ Koala6978.Jet4.Subcase2bCore.B_A g0B (chShape (shape4 (toGen R_row)))
              (chShape (shape4 (toGen H))) := hbent
        _ ≤ _ := by rw [hshR]; exact hba_mono
    -- Bound 2 on `S2_ge2`: `vP(R) ≥ 2` and `vP(pderiv 3 R) ≥ 1`, so `1920 * 2 * m(S2_ge2) ≤ B_A(g0B, chShape R, sep R)`!
    have hpd_shape : InBox (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)))
        ⟨(K1_13.shape R_row).b - 1, (K1_13.shape R_row).j - 3, (K1_13.shape R_row).t - 1⟩ := by
      have hsupp : ∀ m ∈ (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).support,
          m + Finsupp.single (3 : Fin 4) 1 ∈ (toGen R_row).support := by
        intro m hm
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        rw [MvPolynomial.coeff_pderiv] at hm
        intro h0; apply hm; rw [h0, zero_mul]
      have hsub_le (m : Fin 4 →₀ ℕ) (hm : m ∈ (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).support) :
          m.sum (fun _ a => a) ≤ (shape4 (toGen R_row)).b - 1 ∧
          (Finsupp.weight (fun i : Fin 4 => i.val)) m ≤ (shape4 (toGen R_row)).j - 3 ∧
          m 3 ≤ (shape4 (toGen R_row)).t - 1 := by
        have hm' := hsupp m hm
        have hb' : (m + Finsupp.single (3 : Fin 4) 1).sum (fun _ a => a) ≤ (shape4 (toGen R_row)).b :=
          Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ a => a) hm'
        have hj' : (Finsupp.weight (fun i : Fin 4 => i.val)) (m + Finsupp.single (3 : Fin 4) 1) ≤ (shape4 (toGen R_row)).j := by
          unfold shape4 MvPolynomial.weightedTotalDegree
          exact Finset.le_sup (f := Finsupp.weight (fun i : Fin 4 => i.val)) hm'
        have ht' : (m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4) ≤ (shape4 (toGen R_row)).t := by
          change (m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4) ≤ (toGen R_row).degreeOf 3
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm'
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hb'
        rw [map_add] at hj'
        have hsing3 : (Finsupp.weight (fun i : Fin 4 => i.val)) (Finsupp.single (3 : Fin 4) 1) = 3 := by
          rw [Finsupp.weight_apply, Finsupp.sum_single_index (zero_mul _)]; decide
        rw [hsing3] at hj'
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at ht'
        omega
      refine ⟨?_, ?_, ?_⟩
      · change (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).totalDegree ≤ (K1_13.shape R_row).b - 1
        rw [MvPolynomial.totalDegree, ← hshR]
        exact Finset.sup_le fun m hm => (hsub_le m hm).1
      · change (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))).j ≤ (K1_13.shape R_row).j - 3
        rw [← hshR]; unfold shape4 MvPolynomial.weightedTotalDegree
        exact Finset.sup_le fun m hm => (hsub_le m hm).2.1
      · change (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).degreeOf 3 ≤ (K1_13.shape R_row).t - 1
        rw [← hshR, MvPolynomial.degreeOf_eq_sup]
        exact Finset.sup_le fun m hm => (hsub_le m hm).2.2
    have hpd_ne : MvPolynomial.pderiv (3 : Fin 4) (toGen R_row) ≠ 0 := by
      have ht_pos : 1 ≤ (toGen R_row).degreeOf 3 := by
        have := hp_parts.1; rw [← hshR] at this; exact this
      have ht_lt : (toGen R_row).degreeOf 3 < K1.p := by
        have := hp_parts.2.1; rw [← hshR] at this; exact this.trans_lt (by decide)
      have hne_supp : (toGen R_row).support.Nonempty := MvPolynomial.support_nonempty.mpr hRgen0
      obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.exists_mem_eq_sup (toGen R_row).support hne_supp (fun s : Fin 4 →₀ ℕ => s 3)
      rw [← MvPolynomial.degreeOf_eq_sup] at hm₀_eq
      let m₁ : Fin 4 →₀ ℕ := m₀ - Finsupp.single 3 1
      have hm₁_add : m₁ + Finsupp.single 3 1 = m₀ := by
        ext i; simp only [m₁, Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hi : i = 3
        · subst hi; simp only [Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hi]
      intro h0
      have hc : (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)).coeff m₁ = 0 := by rw [h0]; rfl
      rw [MvPolynomial.coeff_pderiv, hm₁_add] at hc
      have hm1_val : m₁ 3 + 1 = m₀ 3 := by
        have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hm₁_add
        simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using this
      have hcast_eq : ((m₁ 3 : ℕ) : GenericField) + 1 = ((m₀ 3 : ℕ) : GenericField) := by
        rw [← Nat.cast_add_one, hm1_val]
      rw [hcast_eq] at hc
      have hcast_ne : ((m₀ 3 : ℕ) : GenericField) ≠ 0 := by
        intro hz
        have hgeom : ((m₀ 3 : ℕ) : Geom) = 0 := by
          have hinj : Function.Injective (algebraMap Geom GenericField) :=
            (IsFractionRing.injective (Polynomial Geom) GenericField).comp Polynomial.C_injective
          exact hinj (by simpa only [map_natCast, map_zero] using hz)
        have hdvd : K1.p ∣ m₀ 3 := (CharP.cast_eq_zero_iff Geom K1.p (m₀ 3)).mp hgeom
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₀) hcast_ne hc
    have hrel_sep : IsRelPrime (toGen R_row) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) := by
      refine hR_gen_irr.isRelPrime_iff_not_dvd.mpr fun ⟨Q, hQ⟩ => ?_
      have hQ0 : Q ≠ 0 := fun h0 => hpd_ne (by rw [hQ, h0, mul_zero])
      have hmul := shape4_mul_eq (k := GenericField) hRgen0 hQ0
      have hpd_t : (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))).t ≤ (K1_13.shape R_row).t - 1 :=
        hpd_shape.2.2
      rw [hQ, hmul.2.2, hshR] at hpd_t
      have ht1 : 1 ≤ (K1_13.shape R_row).t := hp_parts.1
      omega
    have hS2_ge2_le : 1920 * 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card) ≤
        Koala6978.Jet4.Subcase2bCore.B_A g0B (chShape (K1_13.shape R_row))
          (chShape ⟨(K1_13.shape R_row).b - 1, (K1_13.shape R_row).j - 3, (K1_13.shape R_row).t - 1⟩) := by
      have hbent := bent_mixed_weighted_77 hm S2_ge2 Γ₂
        (fun ZP hZ => hgood ZP (Finset.filter_subset _ _ (Finset.filter_subset _ _ hZ)))
        g0B (toGen R_row) hR_gen_irr (by rw [hshR]; exact hp_parts.1)
        (by rw [hshR]; exact hp_parts.2.1.trans_lt (by decide))
        (fun ZP hZ => (Finset.mem_filter.mp (Finset.filter_subset _ _ hZ)).2)
        hbox_g0 hg0_jb hg0_t1 hg0_3t (toGen R_row) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))
        hRgen0 hpd_ne hrel_sep
      have hpd_box : InBox (chShape (shape4 (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row))))
          (chShape ⟨(K1_13.shape R_row).b - 1, (K1_13.shape R_row).j - 3, (K1_13.shape R_row).t - 1⟩) := by
        unfold chShape InBox
        exact ⟨max_le (hpd_shape.1.trans (le_max_left _ _)) (hpd_shape.2.1.trans (le_max_right _ _)),
          hpd_shape.2.1, hpd_shape.2.2⟩
      have hchR_ok : (chShape (shape4 (toGen R_row))).j ≤ (chShape (shape4 (toGen R_row))).b ∧
          3 * (chShape (shape4 (toGen R_row))).t ≤ (chShape (shape4 (toGen R_row))).j := by
        unfold chShape; exact ⟨le_max_right _ _, by rw [hshR]; exact hp_parts.2.2.1⟩
      have hba_mono := Koala6978.Jet4.Subcase2bCore.B_A_mono_right hg0_jb hg0_t1 hg0_3t hchR_ok hpd_box
      rw [hshR] at hba_mono
      have hsum_ge : 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card) ≤
          ∑ ZP ∈ S2_ge2, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
            orderAtPrimeGen0 (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) * (Γ₂ ZP).card := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ZP hZP => ?_
        have hZ1 := Finset.mem_filter.mp hZP
        have hZ2 := Finset.mem_filter.mp hZ1.1
        haveI : (ZP.comap genToGeo).IsPrime := by haveI := (hgood ZP hZ2.1).hZ_prime; exact Ideal.comap_isPrime genToGeo ZP
        have hv2 : 2 ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) := by
          have := hZ1.2; rwa [orderAtPrimeGen0_of_isPrime] at this
        have hvpd : orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) - 1 ≤
            orderAtPrimeGen (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) :=
          orderAtPrimeGen_pderiv_ge _ 3 hRgen0 hpd_ne
        rw [orderAtPrimeGen0_of_isPrime, orderAtPrimeGen0_of_isPrime]
        have hm2 : 2 ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) *
            orderAtPrimeGen (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) := by
          calc 2 = 2 * 1 := (mul_one 2).symm
            _ ≤ orderAtPrimeGen (ZP.comap genToGeo) (toGen R_row) *
                orderAtPrimeGen (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) :=
                Nat.mul_le_mul hv2 (by omega)
        exact Nat.mul_le_mul_right _ hm2
      calc 1920 * 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card)
          = 1920 * (2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card)) := by ring
        _ ≤ 1920 * (∑ ZP ∈ S2_ge2, orderAtPrimeGen0 (ZP.comap genToGeo) (toGen R_row) *
              orderAtPrimeGen0 (ZP.comap genToGeo) (MvPolynomial.pderiv (3 : Fin 4) (toGen R_row)) * (Γ₂ ZP).card) :=
            Nat.mul_le_mul_left 1920 hsum_ge
        _ ≤ _ := hbent.trans (by rw [hshR]; exact hba_mono)
    -- Combine Bound 1 (`× 2`) + Bound 2 (`× 37`) with `pers_ba_pr37_le` → contradicts `hgt`!
    have hsplit : (∑ ZP ∈ S2, (Γ₂ ZP).card) ≤ (∑ ZP ∈ S2_1, (Γ₂ ZP).card) + ∑ ZP ∈ S2_ge2, (Γ₂ ZP).card :=
      (Finset.sum_le_sum_of_subset hS2_cov).trans (finset_sum_union_le_nat _ _ _)
    have hcomb : 1920 * 74 * (∑ ZP ∈ S2, (Γ₂ ZP).card) ≤
        1920 * 74 * capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT := by
      have hba := pers_ba_pr37_le hp_parts.1 hp_parts.2.1 hp_parts.2.2.1 hp_parts.2.2.2.1
        hR_b1 hp_parts.2.2.2.2 hR_jt
      have h1 : 2 * (1920 * 37 * (∑ ZP ∈ S2_1, (Γ₂ ZP).card)) +
          37 * (1920 * 2 * (∑ ZP ∈ S2_ge2, (Γ₂ ZP).card)) =
          1920 * 74 * ((∑ ZP ∈ S2_1, (Γ₂ ZP).card) + ∑ ZP ∈ S2_ge2, (Γ₂ ZP).card) := by ring
      have h2 := Nat.add_le_add (Nat.mul_le_mul_left 2 hS2_1_le) (Nat.mul_le_mul_left 37 hS2_ge2_le)
      rw [h1] at h2
      exact ((Nat.mul_le_mul_left (1920 * 74) hsplit).trans h2).trans hba
    have hfin : (∑ ZP ∈ S2, (Γ₂ ZP).card) ≤ capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT :=
      Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using hcomb) (by decide : 0 < 1920 * 74)
    have hgt' : capW8000 (linWeight 1 5 9 (K1_13.shape R_row)) * CAP_UNIT < ∑ ZP ∈ S2, (Γ₂ ZP).card := by
      rw [← hcard_eq]; exact hgt
    omega

end BadPersAndLead

end

end Koala6978.Jet4.Subcase2bRoute
