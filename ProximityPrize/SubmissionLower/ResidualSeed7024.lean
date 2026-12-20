import ProximityPrize.SubmissionLower.LengthHelper7024
import ProximityPrize.SubmissionLower.FactorBase7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-! Multiplicity at a residual component of the seed derivative section. -/

namespace Koala7024.Contact

open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open Koala7000.Bezout3Cap (LengthAt4)
open Koala7000.Cascade26A
open Koala7000.StaticDiff (natCast_ne_zero_baseField zCoeff sum_zCoeff_eq isZFree_zCoeff IsProductZ IsZFree)
open Koala7000.FloorBeforeFrob

noncomputable section

lemma degree_first_hasse (f : Poly4) :
    (hasseZ4 1 f).degreeOf 3 ≤ f.degreeOf 3 - 1 :=
  (leClass4_exactClass4_of_hasCap4 (hasCap4_hasseZ4 1 (hasCap4_exactClass4 f))).2

/-- An ideal stable under the seed derivative contains each coefficient of
each of its elements with seed degree below the characteristic. -/
private lemma stable_coeff {S : Ideal Poly4} (h : ∀ f ∈ S, hasseZ4 1 f ∈ S) :
    ∀ n < p7000, ∀ f ∈ S, f.degreeOf 3 ≤ n → ∀ i ≤ n, zCoeff i f ∈ S := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn f hf hdeg
    have hpos : ∀ i ≤ n, i ≠ 0 → zCoeff i f ∈ S := by
      rintro (_ | i) hi hi0
      · exact (hi0 rfl).elim
      have hmem := ih (n-1) (by omega) (by omega) (hasseZ4 1 f) (h f hf)
        ((degree_first_hasse f).trans (Nat.sub_le_sub_right hdeg 1)) i (by omega)
      rw [zCoeff_hasseZ4, Nat.choose_one_right, Algebra.smul_def] at hmem
      have hc : ((i + 1 : ℕ) : BaseField) ≠ 0 := natCast_ne_zero_baseField (by omega) (by omega)
      have := S.mul_mem_left (algebraMap BaseField Poly4 (((i + 1 : ℕ) : BaseField)⁻¹)) hmem
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
      exact this
    intro i hi
    by_cases he : i = 0
    · subst i
      let t := Finset.range (f.degreeOf 3 + 1)
      have hzero : 0 ∈ t := Finset.mem_range.mpr (by omega)
      have hsum := sum_zCoeff_eq f
      rw [← Finset.add_sum_erase _ _ hzero, pow_zero, mul_one] at hsum
      have htail : (∑ j ∈ t.erase 0, zCoeff j f * MvPolynomial.X 3 ^ j) ∈ S := by
        refine S.sum_mem fun j hj => S.mul_mem_right _ (hpos j ?_ (Finset.mem_erase.mp hj).1)
        have := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        omega
      rw [← hsum] at hf
      simpa only [add_sub_cancel_right] using S.sub_mem hf htail
    · exact hpos i hi he

/-- The generic seed direction cannot be tangent to a non-product component
defined by any pair of equations of seed degree below the characteristic. -/
lemma seed_transverse_pair {S : Ideal Poly4} {p q : Poly4} (hS : IsResidualSurf S)
    (hmin : (Ideal.span {p, q}).IsMinimalPrime S)
    (hp_deg : p.degreeOf 3 < p7000) (hq_deg : q.degreeOf 3 < p7000) :
    ∃ f ∈ S, hasseZ4 1 f ∉ S := by
  classical
  by_contra! h
  let Ijet := S.comap emb34
  have hIjet_prime : Ijet.IsPrime := Ideal.IsPrime.comap emb34 (hK := hS.isPrime)
  have hmap_prime : ∀ Q : Ideal Poly3, Q.IsPrime → (Ideal.map emb34 Q : Ideal Poly4).IsPrime := by
    intro Q hQp
    let φ : Poly4 →+* Polynomial (Poly3 ⧸ Q) :=
      (Polynomial.mapRingHom (Ideal.Quotient.mk Q)).comp poly4EquivPolyZ.toRingHom
    have hker : RingHom.ker φ = Ideal.map emb34 Q := by
      apply le_antisymm
      · intro f hf
        rw [RingHom.mem_ker] at hf
        have hcoeff : ∀ k, (poly4EquivPolyZ f).coeff k ∈ Q := fun k => by
          have hk := congrArg (fun p : Polynomial (Poly3 ⧸ Q) => p.coeff k) hf
          rw [Polynomial.coeff_zero] at hk
          exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [φ] using hk)
        have hf_sum : f = ∑ k ∈ (poly4EquivPolyZ f).support,
            emb34 ((poly4EquivPolyZ f).coeff k) * (MvPolynomial.X 3) ^ k := by
          have h1 := congrArg poly4EquivPolyZ.symm (poly4EquivPolyZ f).as_sum_support_C_mul_X_pow
          simp only [AlgEquiv.symm_apply_apply, map_sum, map_mul, map_pow, poly4EquivPolyZ_symm_C,
            poly4EquivPolyZ_symm_X] at h1
          exact h1
        rw [hf_sum]
        exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hcoeff k))
      · rw [Ideal.map_le_iff_le_comap]
        intro q hq
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change Polynomial.map (Ideal.Quotient.mk Q) (poly4EquivPolyZ (emb34 q)) = 0
        rw [poly4EquivPolyZ_emb34, Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
    haveI : Q.IsPrime := hQp
    rw [← hker]
    exact RingHom.ker_isPrime φ
  let J : Ideal Poly4 := Ideal.map emb34 Ijet
  have hJ_prime : J.IsPrime := hmap_prime Ijet hIjet_prime
  have hJ_le_S : J ≤ S := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hmem : ∀ f ∈ S, f.degreeOf 3 < p7000 → f ∈ J := by
    intro f hf hd
    rw [← sum_zCoeff_eq f]
    refine J.sum_mem fun i hi => J.mul_mem_right _ ?_
    have hci := stable_coeff h _ hd f hf le_rfl i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have hin : proj43 (zCoeff i f) ∈ Ijet := by
      change emb34 (proj43 (zCoeff i f)) ∈ S
      rwa [emb34_proj43_of_isZFree (isZFree_zCoeff i f)]
    have := Ideal.mem_map_of_mem emb34 hin
    rwa [emb34_proj43_of_isZFree (isZFree_zCoeff i f)] at this
  have hp : p ∈ S := hmin.le (Ideal.subset_span (by simp))
  have hq : q ∈ S := hmin.le (Ideal.subset_span (by simp))
  have hpair : Ideal.span {p, q} ≤ J := by
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hmem p hp hp_deg, hmem q hq hq_deg⟩
  have hS_eq_J : S = J := le_antisymm (hmin.2 ⟨hJ_prime,hpair⟩ hJ_le_S) hJ_le_S
  apply hS.notProd
  unfold IsProductZ
  apply le_antisymm
  · rw [hS_eq_J, Ideal.map_le_iff_le_comap]
    intro r hr
    exact Ideal.subset_span ⟨Ideal.mem_map_of_mem emb34 hr, isZFree_emb34 r⟩
  · exact Ideal.span_le.mpr fun f hf => hf.1

/-- The generic seed direction cannot be tangent to a non-product component.
Otherwise the equations lie in the extension of the contracted prime, and
minimality forces that extension to be the component. -/
lemma seed_transverse {S : Ideal Poly4} {p : Poly4} (hS : IsResidualSurf S)
    (hmin : (Ideal.span {p, hasseZ4 1 p}).IsMinimalPrime S)
    (hdeg : p.degreeOf 3 < p7000) : ∃ f ∈ S, hasseZ4 1 f ∉ S :=
  seed_transverse_pair hS hmin hdeg ((degree_first_hasse p).trans_lt
    ((Nat.sub_le _ _).trans_lt hdeg))

lemma hasse_first (i : ℕ) (f : Poly4) :
    hasseZ4 i (hasseZ4 1 f) = (i+1).choose i • hasseZ4 (i+1) f := by
  have he := LinearMap.congr_fun (Polynomial.hasseDeriv_comp i 1) (poly4EquivPolyZ f)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at he
  simp only [hasseZ4, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.coe_restrictScalars, AlgEquiv.apply_symm_apply, he, map_nsmul]

lemma hasseZ4_succ_of_degreeOf_zero {p : Poly4} (hpZ : p.degreeOf 3 = 0) (i : ℕ) :
    hasseZ4 (i + 1) p = 0 := by
  have hZ : IsZFree p := fun m hm => by
    have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
    rw [← MvPolynomial.degreeOf_eq_sup] at hle
    omega
  rw [← emb34_proj43_of_isZFree hZ, hasseZ4_emb34]
  simp

/-- A common string of vanishing seed derivatives of orders zero through
`r` contributes at least `r` to the intersection length of `(p, p_z)`. -/
theorem length_seed {S : Ideal Poly4} {p : Poly4} (hS : IsResidualSurf S)
    (hmin : (Ideal.span {p, hasseZ4 1 p}).IsMinimalPrime S)
    (hdeg : p.degreeOf 3 < p7000) (r : ℕ) (hr : ∀ i ≤ r, hasseZ4 i p ∈ S) :
    (r : ℕ∞) ≤ LengthAt4 (Ideal.span {p, hasseZ4 1 p}) S hmin.isPrime := by
  obtain ⟨f,hf,hf'⟩ := seed_transverse hS hmin hdeg
  refine length_of_contact hasseZ4 hasseZ4_zero hasseZ4_mul hmin.isPrime hf hf'
    (hasseZ4_pow_mod f) r (fun i hi => hr i hi.le) ?_
  intro i hi
  rw [hasse_first, nsmul_eq_mul]
  exact S.mul_mem_left _ (hr (i+1) hi)

/-- For a `z`-free first equation `p` and a second equation `q` whose seed
derivatives of orders `< r` vanish along a residual surface `S`, the
intersection length of `(p, q)` at `S` is at least `r`. -/
theorem length_zfree_pair {S : Ideal Poly4} {p q : Poly4} (hS : IsResidualSurf S)
    (hmin : (Ideal.span {p, q}).IsMinimalPrime S)
    (hpZ : p.degreeOf 3 = 0) (hq_deg : q.degreeOf 3 < p7000)
    (r : ℕ) (hr : ∀ i < r, hasseZ4 i q ∈ S) :
    (r : ℕ∞) ≤ LengthAt4 (Ideal.span {p, q}) S hmin.isPrime := by
  have hp_lt : p.degreeOf 3 < p7000 := by rw [hpZ]; unfold p7000; omega
  obtain ⟨f, hf, hf'⟩ := seed_transverse_pair hS hmin hp_lt hq_deg
  refine length_of_contact hasseZ4 hasseZ4_zero hasseZ4_mul hmin.isPrime hf hf'
    (hasseZ4_pow_mod f) r ?_ hr
  rintro (_ | i) _
  · rw [hasseZ4_zero]
    exact hmin.le (Ideal.subset_span (by simp))
  · rw [hasseZ4_succ_of_degreeOf_zero hpZ]
    exact S.zero_mem

end
end Koala7024.Contact
