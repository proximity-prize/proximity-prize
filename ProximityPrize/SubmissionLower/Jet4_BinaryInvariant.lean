import ProximityPrize.SubmissionLower.Jet4_Subcase2bGeom

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

namespace Koala6977.BinaryLayers
open K1_13 K1_13_6 MvPolynomial Koala6978.Jet4.Subcase2b
noncomputable section

private lemma coeff_dc (f : Row 4) (m : Fin 4 →₀ ℕ) :
    (coefficientDerivative f).coeff m = Polynomial.derivative (f.coeff m) := by
  rw [coefficientDerivative, MvPolynomial.coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private lemma dc_mul (a b : Row 4) :
    coefficientDerivative (a*b) = coefficientDerivative a * b + a * coefficientDerivative b := by
  apply MvPolynomial.ext
  intro m
  change _ = MvPolynomial.lcoeff (Polynomial Geom) m (_ + _)
  rw [map_add]
  simp only [lcoeff_apply, coeff_dc, coeff_mul, map_sum, Polynomial.derivative_mul, Finset.sum_add_distrib]

private lemma dc_pow (a : Row 4) (n : ℕ) :
    coefficientDerivative (a^(n+1)) = ((n+1 : ℕ) : Row 4) * a^n * coefficientDerivative a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ _ (n+1), dc_mul, ih, Nat.cast_succ (n+1), pow_succ]; ring

private lemma dc_zero {q : ℕ} [Fact q.Prime] [CharP Geom q] (a : Row 4) :
    coefficientDerivative (a^q) = 0 := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  rw [dc_pow, CharP.cast_eq_zero (Row 4) (n+1), zero_mul, zero_mul]

private lemma flow_frob {q : ℕ} [Fact q.Prime] [CharP Geom q]
    (F a b : Row 4) :
    flowNumerator F (a^q - C Polynomial.X * b^q) = -(separant F * b^q) := by
  have hp (i : Fin 4) (a : Row 4) : pderiv i (a^q) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero (Row 4) q, zero_mul]
  have dcX : coefficientDerivative (C Polynomial.X) = (1 : Row 4) := by
    ext m
    rw [coeff_dc, coeff_C, coeff_one]
    split <;> simp
  have sub (u v : Row 4) : coefficientDerivative (u-v) = coefficientDerivative u - coefficientDerivative v := by
    ext m
    simp only [coeff_dc, coeff_sub, map_sub]
  simp only [flowNumerator, partialFlow, separant, sub, dc_mul, dcX, dc_zero,
    map_sub, pderiv_mul, pderiv_C, hp, one_mul, zero_mul, mul_zero,
    add_zero, sub_zero, Finset.sum_const_zero, zero_sub]
  ring

/-- Invariance gives separability even without recording any cycle length bound. -/
theorem invariant_nonpower {q : ℕ} [Fact q.Prime] [CharP Geom q]
    {F : Row 4} {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (hs : toGeneric (separant F) ∉ ZP) (inv : Invariant F ZP)
    [pr : (ZP.comap genToGeo).IsPrime] :
    ∀ x : IsLocalRing.ResidueField (Localization.AtPrime (ZP.comap genToGeo)),
      x ^ q ≠ algebraMap GenericField _ (algebraMap (Polynomial Geom) GenericField Polynomial.X) := by
  let P := ZP.comap genToGeo
  let L := Localization.AtPrime P
  let E := IsLocalRing.ResidueField L
  let ev : GenJets →ₐ[GenericField] E :=
    { toRingHom := (IsLocalRing.residue L).comp (algebraMap GenJets L)
      commutes' := fun c => rfl }
  have ker (g : GenJets) : ev g = 0 ↔ g ∈ P := by
    change IsLocalRing.residue L (algebraMap GenJets L g) = 0 ↔ g ∈ P
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff L P g]
  let e : Row 4 →+* E := ev.toRingHom.comp toGen
  have row (a : Row 4) : e a = 0 ↔ toGeneric a ∈ ZP := by
    change ev (toGen a) = 0 ↔ _
    rw [ker, Ideal.mem_comap]
    change MvPolynomial.map (algebraMap GenericField GeoField)
      (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) a) ∈ ZP ↔ _
    rw [MvPolynomial.map_map]
    rfl
  intro x hx
  obtain ⟨z,hz⟩ := IsLocalRing.residue_surjective x
  obtain ⟨⟨g,s⟩,h⟩ := IsLocalization.surj P.primeCompl z
  have hmul : x * ev s = ev g := by
    rw [← hz]
    change IsLocalRing.residue L z * IsLocalRing.residue L (algebraMap GenJets L s) =
      IsLocalRing.residue L (algebraMap GenJets L g)
    rw [← map_mul,h]
  have hs0 : ev s ≠ 0 := fun t => s.property ((ker s).mp t)
  have rep (g : GenJets) : ∃ a d : Row 4, e d ≠ 0 ∧ e a = e d * ev g := by
    by_cases hg : g = 0
    · exact ⟨0,1,by simp,by simp [hg]⟩
    obtain ⟨a,d,_,hd,hda,_⟩ := clearDenom_genToRow4 hg
    let t := algebraMap (Polynomial Geom) GenericField d
    have ht : t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hd
    have hcd : toGen (C d) = C t := MvPolynomial.map_C _ _
    refine ⟨a,C d,?_,?_⟩
    · change ev (toGen (C d)) ≠ 0
      rw [hcd]
      exact ((isUnit_iff_ne_zero.mpr ht).map (ev.toRingHom.comp MvPolynomial.C)).ne_zero
    · change ev (toGen a) = ev (toGen (C d)) * _
      rw [hda,map_mul,hcd]
  obtain ⟨a,d,hd,ha⟩ := rep g
  obtain ⟨b,t,ht,hb⟩ := rep s
  have be : e (b*d) ≠ 0 := by rw [map_mul,hb]; exact mul_ne_zero (mul_ne_zero ht hs0) hd
  have ae : e (a*t) = x * e (b*d) := by rw [map_mul,map_mul,ha,hb,← hmul]; ring
  have xe : e (C Polynomial.X) = x ^ q := by
    rw [hx]
    change ev (toGen (C Polynomial.X)) = _
    rw [toGen, MvPolynomial.map_C]
    exact ev.commutes _
  have mem := (row ((a*t)^q - C Polynomial.X * (b*d)^q)).mp (by
    rw [map_sub,map_mul,map_pow,map_pow,xe,ae,mul_pow,sub_self])
  have hflow := (row _).mpr (inv _ mem)
  rw [flow_frob (q := q),map_neg,map_mul,map_pow] at hflow
  exact neg_ne_zero.mpr (mul_ne_zero (mt (row _).mp hs) (pow_ne_zero _ be)) hflow

end
end Koala6977.BinaryLayers
