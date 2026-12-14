import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.R6960HelperPrefix
import ProximityPrize.SubmissionLower.R6960PrefixReceipt
import ProximityPrize.SubmissionLower.Band78_ShaveS2Weighted

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-!
# Universal Pencil Annihilator and Axis-Degree Closure (`Band78_Pencil`)

Shared across all near-band windows `[2368, 2511]` at `A = 179613`.
Given an `FX`-submodule `V : Submodule FX Jet` with unique common prime `G` and any nonzero
`Q : Jet` avoiding `G`, builds a `Prepared` object on `W := V ⊔ Submodule.span FX {Q}` with
`out.exception = 1`, `RowCaps` bounded by `maxShape sV sQ`, contact transfer, and
per-axis seed degree preservation under `V ⊔ Submodule.span FX {Q}`.
-/

namespace Koala6978.Band78.Pencil
noncomputable section

open Polynomial
open K1_14 (FX Seeds Equation Jet Shape)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_3 (shiftedWord)
open K1_14_3 (NoMovingCommon)
open Lower6960.DifferentialContact (Native)
open Lower6960.PrefixRows (Common Prepared power_caps)
open Koala6978.ShaveS2Core (axisRowMap)
open Koala6978.ShaveS2Weighted (axisRowMap_deg0_add axisRowMap_deg0_smul)
open scoped Classical

/-- Componentwise maximum of two `Shape`s (`m, B, J, U`). -/
def maxShape (s t : Shape) : Shape :=
  ⟨max s.m t.m, max s.B t.B, max s.J t.J, max s.U t.U⟩

theorem rowCaps_mono {P : Jet} {s t : Shape} (h : RowCaps P s)
    (hB : s.B ≤ t.B) (hJ : s.J ≤ t.J) (hU : s.U ≤ t.U) : RowCaps P t := by
  intro j i hne
  obtain ⟨hb, hj, hu⟩ := h j i hne
  exact ⟨hb.trans hB, hj.trans hJ, hu.trans hU⟩

theorem rowCaps_add {P Q : Jet} {s t : Shape} (hP : RowCaps P s) (hQ : RowCaps Q t) :
    RowCaps (P + Q) (maxShape s t) := by
  intro j i hne
  have hne' : (P.coeff j).coeff i + (Q.coeff j).coeff i ≠ 0 := by
    simpa [Polynomial.coeff_add] using hne
  by_cases hp : (P.coeff j).coeff i = 0
  · have hq : (Q.coeff j).coeff i ≠ 0 := by simpa [hp] using hne'
    obtain ⟨hb, hj, hu⟩ := hQ j i hq
    refine ⟨hb.trans (le_max_right _ _), hj.trans (le_max_right _ _), ?_⟩
    rw [Polynomial.coeff_add, Polynomial.coeff_add, hp, zero_add]
    exact hu.trans (le_max_right _ _)
  · by_cases hq : (Q.coeff j).coeff i = 0
    · obtain ⟨hb, hj, hu⟩ := hP j i hp
      refine ⟨hb.trans (le_max_left _ _), hj.trans (le_max_left _ _), ?_⟩
      rw [Polynomial.coeff_add, Polynomial.coeff_add, hq, add_zero]
      exact hu.trans (le_max_left _ _)
    · obtain ⟨hbP, hjP, huP⟩ := hP j i hp
      obtain ⟨_, _, huQ⟩ := hQ j i hq
      refine ⟨hbP.trans (le_max_left _ _), hjP.trans (le_max_left _ _), ?_⟩
      rw [Polynomial.coeff_add, Polynomial.coeff_add]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (huP.trans (le_max_left _ _)) (huQ.trans (le_max_right _ _)))

private theorem jet_coeff_smul (f : FX) (Q : Jet) (j i : ℕ) :
    ((f • Q).coeff j).coeff i = f • ((Q.coeff j).coeff i) := by
  have h1 : (f • Q).coeff j = f • Q.coeff j := by
    rw [Algebra.smul_def, show algebraMap FX Jet f = Polynomial.C (Polynomial.C (MvPolynomial.C f)) from rfl,
      Polynomial.coeff_C_mul, Algebra.smul_def]
    rfl
  rw [h1, Algebra.smul_def, show algebraMap FX Equation f = Polynomial.C (MvPolynomial.C f) from rfl,
    Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]

theorem rowCaps_smul (f : FX) {Q : Jet} {t : Shape} (hQ : RowCaps Q t) :
    RowCaps (f • Q) t := by
  intro j i hne
  rw [jet_coeff_smul] at hne ⊢
  have hneQ : (Q.coeff j).coeff i ≠ 0 := by
    intro hz; rw [hz, smul_zero] at hne; exact hne rfl
  obtain ⟨hb, hj, hu⟩ := hQ j i hneQ
  refine ⟨hb, hj, ?_⟩
  rw [MvPolynomial.smul_eq_C_mul]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C, zero_add]; exact hu)

private theorem seedHasse_coeff (a : Fin 2) (r : ℕ) (P : Jet) (j i : ℕ) :
    ((K1_14.seedHasse a r P).coeff j).coeff i = (K1_14.translateSeed a ((P.coeff j).coeff i)).coeff r := by
  classical
  unfold K1_14.seedHasse
  change ((∑ x ∈ P.support, monomial x ((P.coeff x).sum fun k c =>
    monomial k ((K1_14.translateSeed a c).coeff r))).coeff j).coeff i = _
  have hsum_j :
      (∑ x ∈ P.support, monomial x ((P.coeff x).sum fun k c =>
          monomial k ((K1_14.translateSeed a c).coeff r))).coeff j =
        ∑ x ∈ P.support, (monomial x ((P.coeff x).sum fun k c =>
          monomial k ((K1_14.translateSeed a c).coeff r))).coeff j := by
    rw [← Polynomial.lcoeff_apply (R := Equation), map_sum]; rfl
  rw [hsum_j]
  have outer :
      ∑ x ∈ P.support, (monomial x ((P.coeff x).sum fun k c =>
          monomial k ((K1_14.translateSeed a c).coeff r))).coeff j =
        (P.coeff j).sum fun k c => monomial k ((K1_14.translateSeed a c).coeff r) := by
    by_cases hj : j ∈ P.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj; simp [Polynomial.coeff_monomial, hxj]
      · intro h; exact (h hj).elim
    · have h0 : P.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      rw [h0, Polynomial.sum_zero_index]
      apply Finset.sum_eq_zero
      intro x hx
      have hxj : x ≠ j := fun h => hj (h ▸ hx)
      simp [Polynomial.coeff_monomial, hxj]
  rw [outer]
  change (∑ k ∈ (P.coeff j).support, monomial k ((K1_14.translateSeed a ((P.coeff j).coeff k)).coeff r)).coeff i = _
  rw [← Polynomial.lcoeff_apply (R := Seeds), map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hi : i ∈ (P.coeff j).support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Polynomial.coeff_monomial, hki]
    · intro h; exact (h hi).elim
  · have h0 : (P.coeff j).coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [h0, map_zero, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro k hk
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    simp [Polynomial.coeff_monomial, hki]

private theorem seedHasse_add (a : Fin 2) (r : ℕ) (P Q : Jet) :
    K1_14.seedHasse a r (P + Q) = K1_14.seedHasse a r P + K1_14.seedHasse a r Q := by
  ext j i
  simp only [Polynomial.coeff_add, seedHasse_coeff, map_add]

private theorem seedHasse_smul (a : Fin 2) (r : ℕ) (f : FX) (Q : Jet) :
    K1_14.seedHasse a r (f • Q) = f • K1_14.seedHasse a r Q := by
  ext j i
  rw [seedHasse_coeff, jet_coeff_smul, jet_coeff_smul, seedHasse_coeff]
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul]
  have hC : K1_14.translateSeed a (MvPolynomial.C f) = Polynomial.C (MvPolynomial.C f) := by
    simp [K1_14.translateSeed]
  rw [hC, Polynomial.coeff_C_mul]

private theorem shiftedWord_add (P Q : Jet) (w : List (Fin 2)) :
    shiftedWord (P + Q) w = shiftedWord P w + shiftedWord Q w := by
  induction w generalizing P Q with
  | nil => rfl
  | cons a rest ih =>
    simp only [shiftedWord]
    rw [ih, seedHasse_add]

private theorem shiftedWord_smul (f : FX) (Q : Jet) (w : List (Fin 2)) :
    shiftedWord (f • Q) w = f • shiftedWord Q w := by
  induction w generalizing Q with
  | nil => rfl
  | cons a rest ih =>
    simp only [shiftedWord]
    rw [ih, seedHasse_smul]

theorem native_add {J : Ideal Ambient} {r : ℕ} {P Q : Jet}
    (hP : Native J r P) (hQ : Native J r Q) : Native J r (P + Q) := by
  intro w hw
  rw [shiftedWord_add, map_add]
  exact J.add_mem (hP w hw) (hQ w hw)

theorem native_smul {J : Ideal Ambient} {r : ℕ} (f : FX) {Q : Jet}
    (hQ : Native J r Q) : Native J r (f • Q) := by
  intro w hw
  rw [shiftedWord_smul]
  rw [show f • shiftedWord Q w = Polynomial.C (Polynomial.C (MvPolynomial.C f)) * shiftedWord Q w from by
    ext j i
    rw [jet_coeff_smul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]]
  rw [map_mul]
  exact J.mul_mem_left _ (hQ w hw)

theorem prepare_pencil {ι : Type*} [Fintype ι] (P : ι → Jet) (s : ι → Shape) (ks : ι → ℕ)
    (V : Submodule FX Jet) (sV sQ : Shape) {G Q : Jet}
    (known : Common V G)
    (unique : ∀ Q₁ Q₂, Common V Q₁ → Common V Q₂ → IsRelPrime Q₁ Q₂ → False)
    (avoidQ : ¬ G ∣ Q)
    (proper : ∀ i, P i ≠ 0) (caps : ∀ i, RowCaps (P i) (s i))
    (nonzero : ∃ H ∈ V, H ≠ 0) (vcaps : ∀ H ∈ V, RowCaps H sV) (qcaps : RowCaps Q sQ) :
    ∃ out : Prepared P s ks (V ⊔ Submodule.span FX {Q}) (maxShape sV sQ), out.exception = 1 := by
  let W : Submodule FX Jet := V ⊔ Submodule.span FX {Q}
  have hW_nz : ∃ H ∈ W, H ≠ 0 := by
    obtain ⟨H, hH, hne⟩ := nonzero
    exact ⟨H, Submodule.mem_sup_left hH, hne⟩
  have hQ_mem : Q ∈ W := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton Q))
  have hW_caps : ∀ H ∈ W, RowCaps H (maxShape sV sQ) := by
    intro H hH
    rcases Submodule.mem_sup.mp hH with ⟨H₁, hH₁, H₂, hH₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hH₂ with ⟨f, rfl⟩
    exact rowCaps_add (vcaps H₁ hH₁) (rowCaps_smul f qcaps)
  have h_avoid : ∀ i H, Irreducible H → H ∣ P i → 0 < H.natDegree → UsesSeed H →
      ∃ R ∈ W, ¬ H ∣ R := by
    intro _ H irr _ pos seed
    by_contra! all
    have hV : Common V H := ⟨irr, pos, seed, fun R hR => all R (Submodule.mem_sup_left hR)⟩
    have hnot : ¬ IsRelPrime G H := fun cop => unique G H known hV cop
    have hdvd : G ∣ H := by
      by_contra hnd
      exact hnot (known.1.isRelPrime_iff_not_dvd.mpr hnd)
    exact avoidQ (hdvd.trans (all Q hQ_mem))
  obtain ⟨H, hmem, hne, hnoMove⟩ := Lower6960.HelperPrefix.one_helper P ks W hW_nz proper h_avoid
  refine ⟨⟨1, Or.inl rfl, P, H, hmem, hne, proper,
    fun i => ⟨0, by simp⟩, caps,
    fun i => power_caps hne (hW_caps H hmem) (ks i), hnoMove, ?_⟩, rfl⟩
  intro i J _ _ r a fit hp hc
  exact ⟨hp, Lower6960.DifferentialContact.native_power (hc H hmem) fit⟩

theorem native_of_mem_sup {J : Ideal Ambient} {r : ℕ} {V : Submodule FX Jet} {Q : Jet}
    (hV : ∀ P ∈ V, Native J r P) (hQ : Native J r Q) :
    ∀ H ∈ V ⊔ Submodule.span FX {Q}, Native J r H := by
  intro H hH
  rcases Submodule.mem_sup.mp hH with ⟨H₁, hH₁, H₂, hH₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hH₂ with ⟨f, rfl⟩
  exact native_add (hV H₁ hH₁) (native_smul f hQ)

theorem axisRowMap_deg0_mem_sup (ax : Fin 2) {V : Submodule FX Jet} {Q : Jet} {sV sQ : Shape}
    (hV : ∀ H ∈ V, (axisRowMap ax H).degreeOf 0 ≤ sV.U / 2)
    (hQ : (axisRowMap ax Q).degreeOf 0 ≤ sQ.U / 2) :
    ∀ H ∈ V ⊔ Submodule.span FX {Q}, (axisRowMap ax H).degreeOf 0 ≤ (maxShape sV sQ).U / 2 := by
  intro H hH
  rcases Submodule.mem_sup.mp hH with ⟨H₁, hH₁, H₂, hH₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hH₂ with ⟨f, rfl⟩
  refine (axisRowMap_deg0_add (hV H₁ hH₁) (axisRowMap_deg0_smul f hQ)).trans ?_
  exact max_le (Nat.div_le_div_right (le_max_left _ _)) (Nat.div_le_div_right (le_max_right _ _))

end
end Koala6978.Band78.Pencil
