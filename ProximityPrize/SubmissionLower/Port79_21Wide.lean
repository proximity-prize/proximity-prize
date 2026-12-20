import ProximityPrize.SubmissionLower.Port79_21Generic
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Koala6979.Part21
noncomputable section

open Polynomial Finset
open K1 (K I node)
open K1_13 (Geom Row embed extend jet atJet shiftJet OrderAt)
open K1_13_2 (SourceExponent Local topWeight toRow)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators
variable {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
section Wide
open PolynomialDifferential ReedSolomon.HiddenDerivative
private theorem exponent_iff (a : ℕ) (m : JetExp) (k : ℕ) :
    SourceEligibleAD a degreeCap (m.optionElim k) ↔
      m ∈ jetExponents24000 ∧ k + wt m ≤ 24000 * a - 1 := by
  have g : (m.optionElim k).weight jetDegreeWeight = m.weight gradeWeight := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, gradeWeight]
  have j : (m.optionElim k).weight jetDerivativeWeight = m.weight oldWeight := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, jetDerivativeWeight, oldWeight]
  have top : (m.optionElim k).weight topWeight = m 3 := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, topWeight,
      Pi.single_apply, smul_eq_mul]
  have diff : (m.optionElim k).weight differentiated24000 = m 1 + m 2 + m 3 := by
    simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, differentiated24000]
  have jw : differentialWeight (d := 3) degreeCap =
      (fun v => v.elim 1 (fun i => degreeCap - i.val)) := by
    funext v
    cases v <;> rfl
  unfold SourceEligibleAD Eligible24000
  rw [g, j, top, diff, jw, Finsupp.weight_optionElim, one_mul]
  simp only [P0_9_2.weight_eq_sum m (fun i => degreeCap - i.val),
    jetExponents24000, Set.mem_setOf_eq, wt]


abbrev wideCut : ℕ := 202379999999
abbrev copies : ℕ := 198073488001

private theorem geom_smul (c : Geom) (P : Row 4) :
    c • P = MvPolynomial.C (Polynomial.C c) * P := by
  ext m
  simp [MvPolynomial.coeff_C_mul, Polynomial.smul_eq_C_mul]

/-- A relation between the X-translates would give a polynomial-coefficient
relation between the original generators. -/
theorem independent_powers {ι : Type} [Fintype ι] (P : ι → Row 4)
    (hi : LinearIndependent GenericField (fun i => generic (P i))) (n : ℕ) :
    LinearIndependent Geom (fun u : ι × Fin n =>
      MvPolynomial.C (Polynomial.X ^ u.2.val) * P u.1) := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha u
  let b (i : ι) : Polynomial Geom :=
    ∑ j : Fin n, Polynomial.C (a (i,j)) * Polynomial.X ^ j.val
  have rel : ∑ i, MvPolynomial.C (b i) * P i = 0 := by
    rw [Fintype.sum_prod_type] at ha
    simp only [b, map_sum, Finset.sum_mul, map_mul, mul_assoc]
    simpa only [geom_smul] using ha
  have hg : ∑ i, coeffMap (b i) • generic (P i) = 0 := by
    simpa only [generic, map_sum, map_mul, MvPolynomial.map_C, map_zero,
      MvPolynomial.smul_eq_C_mul] using congrArg generic rel
  have he := Fintype.linearIndependent_iff.mp hi (fun i => coeffMap (b i)) hg u.1
  have hz : b u.1 = 0 := (IsFractionRing.injective (Polynomial Geom) GenericField)
    (he.trans (map_zero coeffMap).symm)
  have hc := congrArg (fun p : Polynomial Geom => p.coeff u.2.val) hz
  simpa [b, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, ← Fin.ext_iff] using hc

private theorem support_C_mul (c : Polynomial Geom) (P : Row 4) :
    (MvPolynomial.C c * P).support ⊆ P.support := by
  intro m hm
  apply MvPolynomial.mem_support_iff.mpr
  intro hz
  exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C_mul, hz, mul_zero])

private theorem order_C_mul {P : Row 4} {S : Polynomial Geom} {r : ℕ}
    (c : Polynomial Geom) (h : OrderAt P S r) : OrderAt (MvPolynomial.C c * P) S r := by
  intro m hm
  have he : shiftJet (MvPolynomial.C c * P) S = MvPolynomial.C c * shiftJet P S := by
    simp [shiftJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  rw [he] at hm
  exact h m (support_C_mul _ _ hm)

/-- Polynomial rows at the large cutoff subject only to simultaneous point orders. -/
def pointLayer (Γ : Finset K) (s : K → Polynomial K) (r : ℕ) : Submodule Geom (Row 4) where
  carrier := {P | (∀ m ∈ P.support, m ∈ jetExponents24000) ∧ Bounded (wideCut + 1) P ∧
    ∀ γ ∈ Γ, OrderAt P (extend (s γ)) r}
  zero_mem' := by
    refine ⟨fun _ hm => by simp at hm, fun _ hm => by simp at hm, ?_⟩
    intro γ _ m hm
    simp [shiftJet] at hm
  add_mem' := by
    intro P Q hP hQ
    refine ⟨?_, (bounded_iff _ _).mpr ?_, ?_⟩
    · intro m hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hP.1 m) (hQ.1 m)
    · intro m k hk
      rw [MvPolynomial.coeff_add, Polynomial.coeff_add, (bounded_iff _ P).mp hP.2.1 m k hk,
        (bounded_iff _ Q).mp hQ.2.1 m k hk, add_zero]
    · intro γ hγ m hm
      have he : shiftJet (P + Q) (extend (s γ)) =
          shiftJet P (extend (s γ)) + shiftJet Q (extend (s γ)) := by
        simp [shiftJet, MvPolynomial.eval₂_add]
      rw [he] at hm
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
        (hP.2.2 γ hγ m) (hQ.2.2 γ hγ m)
  smul_mem' := by
    intro c P hP
    refine ⟨fun m hm => hP.1 m (MvPolynomial.support_smul hm), ?_, ?_⟩
    · intro m hm
      rw [MvPolynomial.coeff_smul]
      exact lt_of_le_of_lt (Nat.add_le_add_right (Polynomial.natDegree_smul_le c (P.coeff m)) _)
        (hP.2.1 m (MvPolynomial.support_smul hm))
    · intro γ hγ
      rw [geom_smul]
      exact order_C_mul _ (hP.2.2 γ hγ)

theorem point_antitone (Γ : Finset K) (s : K → Polynomial K) :
    Antitone (pointLayer Γ s) := by
  intro i j hij P hP
  exact ⟨hP.1, hP.2.1, fun γ hγ m hm => hij.trans (hP.2.2 γ hγ m hm)⟩

theorem taper_downward {m n : JetExp} (h : m + n ∈ jetExponents24000) :
    m ∈ jetExponents24000 := by
  change (m+n).weight gradeWeight ≤ 32160 ∧ (m+n).weight oldWeight ≤ 13920 ∧
    (m+n) 3 ≤ 4320 ∧ (m+n) 1 + (m+n) 2 + (m+n) 3 ≤ cap24000 ((m+n).weight gradeWeight) at h
  simp only [map_add, Finsupp.add_apply] at h
  have ha : cap24000 (m.weight gradeWeight + n.weight gradeWeight) ≤
      cap24000 (m.weight gradeWeight) := cap24000_antitone (Nat.le_add_right _ _)
  exact ⟨by omega, by omega, by omega, by omega⟩

private def shiftMap (S : Polynomial Geom) : Row 4 →+* Row 4 :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (jet S i))

private theorem shift_partial (S : Polynomial Geom) (i : Fin 4) (P : Row 4) :
    shiftJet (MvPolynomial.pderiv i P) S = MvPolynomial.pderiv i (shiftJet P S) := by
  classical
  change shiftMap S (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (shiftMap S P)
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftMap]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P j ih =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ih, map_mul,
      MvPolynomial.pderiv_mul]
    by_cases hj : j = i
    · subst j
      simp [shiftMap, map_add]
    · simp [shiftMap, map_add, MvPolynomial.pderiv_X_of_ne hj]

private theorem partial_support (i : Fin 4) {P : Row 4} {m : JetExp}
    (h : m ∈ (MvPolynomial.pderiv i P).support) : m + Finsupp.single i 1 ∈ P.support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at h
  exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h)

/-- Coordinate partials stay on the taper, respect the physical weight and
lower each marked order by at most one. -/
theorem partial_mem {r : ℕ} {P : Row 4} (h : P ∈ pointLayer Γ s (r+1)) (i : Fin 4) :
    MvPolynomial.pderiv i P ∈ pointLayer Γ s r := by
  refine ⟨fun m hm => taper_downward (h.1 _ (partial_support i hm)), ?_, ?_⟩
  · intro m hm
    have hw := h.2.1 _ (partial_support i hm)
    have hw' : wt m ≤ wt (m + Finsupp.single i 1) := by
      unfold wt
      rw [← P0_9_2.weight_eq_sum m (fun j => degreeCap - j.val),
          ← P0_9_2.weight_eq_sum (m + Finsupp.single i 1) (fun j => degreeCap - j.val),
          map_add]
      exact Nat.le_add_right _ _
    have hd := Polynomial.natDegree_mul_le (p := P.coeff (m + Finsupp.single i 1))
      (q := (m i : Polynomial Geom) + 1)
    have hdeg : ((m i : Polynomial Geom) + 1).natDegree = 0 := by
      rw [← Nat.cast_succ, Polynomial.natDegree_natCast]
    rw [hdeg, add_zero] at hd
    rw [MvPolynomial.coeff_pderiv]
    exact lt_of_le_of_lt (Nat.add_le_add hd hw') hw
  · intro γ hγ m hm
    rw [shift_partial] at hm
    have ht := h.2.2 γ hγ _ (partial_support i hm)
    change r + 1 ≤ (m + Finsupp.single i 1).degree at ht
    rw [map_add, Finsupp.degree_single] at ht
    exact Nat.le_of_succ_le_succ ht

/- Round the *ambient* cutoff up to a multiple of 24000 for the upper bound.
The rows themselves retain the smaller cutoff wideCut. -/
private abbrev Padded := Source24000 8432500 degreeCap
local instance paddedDegree : Fact (3 < degreeCap) := ⟨by decide⟩

private theorem flatten_mem {r : ℕ} (P : pointLayer Γ s r) : toRow.symm P.val ∈ Padded := by
  intro e he
  have hc : (P.val.coeff e.some).coeff (e none) ≠ 0 := by
    have h := MvPolynomial.mem_support_iff.mp he
    have hcoeff := MvPolynomial.optionEquivRight_coeff_coeff (toRow.symm P.val) e.some (e none)
    rw [Finsupp.optionElim_some] at hcoeff
    change ((toRow (toRow.symm P.val)).coeff e.some).coeff (e none) = _ at hcoeff
    rw [AlgEquiv.apply_symm_apply] at hcoeff
    rw [hcoeff]
    exact h
  have hm : e.some ∈ P.val.support := MvPolynomial.mem_support_iff.mpr fun hz =>
    hc (by rw [hz, Polynomial.coeff_zero])
  have hd := Polynomial.le_natDegree_of_ne_zero hc
  have hw : (P.val.coeff e.some).natDegree + wt e.some < 202380000000 := P.property.2.1 e.some hm
  have h := (exponent_iff 8432500 e.some (e none)).mpr
    ⟨P.property.1 e.some hm, by omega⟩
  rw [Finsupp.optionElim_some] at h
  exact h

private def flatten (Γ : Finset K) (s : K → Polynomial K) (r : ℕ) :
    pointLayer Γ s r →ₗ[Geom] Padded :=
  (toRow.symm.toLinearMap.comp (pointLayer Γ s r).subtype).codRestrict Padded flatten_mem

private theorem flatten_injective (Γ : Finset K) (s : K → Polynomial K) (r : ℕ) :
    Function.Injective (flatten Γ s r) := by
  intro P Q h
  exact Subtype.ext (toRow.symm.injective (congrArg (fun z : Padded => z.val) h))

instance pointFinite (Γ : Finset K) (s : K → Polynomial K) (r : ℕ) :
    Module.Finite Geom (pointLayer Γ s r) :=
  Module.Finite.of_injective (flatten Γ s r) (flatten_injective Γ s r)

theorem point_upper (Γ : Finset K) (s : K → Polynomial K) (r : ℕ) :
    Module.finrank Geom (pointLayer Γ s r) ≤ 381999664686162736600256370 := by
  have hd : Module.finrank Geom Padded = 381999664686162736600256370 :=
    exact_finrank24000 8432500 132380 (by decide) (by decide) (by decide)
  exact (LinearMap.finrank_le_finrank_of_injective (f := flatten Γ s r)
    (flatten_injective Γ s r)).trans hd.le

theorem powers_mem (h : Good w Γ s) {r : ℕ} {P : Row 4} (hp : P ∈ bank w (limit r))
    (j : Fin copies) : MvPolynomial.C (Polynomial.X ^ j.val) * P ∈ pointLayer Γ s r := by
  refine ⟨fun m hm => hp.1 m (support_C_mul _ _ hm), ?_, ?_⟩
  · intro m hm
    have hb : (P.coeff m).natDegree + wt m < 4297440000 :=
      (hp.2.1 m (support_C_mul _ _ hm)).trans_le (Nat.sub_le _ _)
    have hj : j.val < 198073488001 := j.isLt
    rw [MvPolynomial.coeff_C_mul]
    refine lt_of_le_of_lt (Nat.add_le_add_right Polynomial.natDegree_mul_le _) ?_
    rw [Polynomial.natDegree_X_pow]
    unfold wideCut
    omega
  · intro γ hγ
    exact order_C_mul _ (generator_order h hp γ hγ)

theorem point_lower (h : Good w Γ s) (r : ℕ) :
    copies * Module.finrank GenericField (U w r) ≤ Module.finrank Geom (pointLayer Γ s r) := by
  obtain ⟨P, hp, hi, _⟩ := generator_basis w r
  let q (u : Fin (Module.finrank GenericField (U w r)) × Fin copies) : pointLayer Γ s r :=
    ⟨_, powers_mem h (hp u.1) u.2⟩
  have hq : LinearIndependent Geom q := LinearIndependent.of_comp (pointLayer Γ s r).subtype
    (independent_powers P hi copies)
  rw [Nat.mul_comm]
  simpa only [Fintype.card_prod, Fintype.card_fin] using hq.fintype_card_le_finrank

theorem point_mass (h : Good w Γ s) :
    183896996538391446042528152935 ≤
      ∑ r ∈ Finset.Icc 1 layers, Module.finrank Geom (pointLayer Γ s r) := by
  have strong : 928428122280872935 ≤ ∑ r ∈ Finset.Icc 1 layers, Module.finrank GenericField (U w r) := by
    have h := (bank_rank w).trans (bank_le_layers w)
    unfold sourceNeed width at h
    omega
  have ht := Nat.mul_le_mul_left copies strong
  rw [Finset.mul_sum] at ht
  exact ht.trans (Finset.sum_le_sum fun r _ => point_lower h r)

theorem point_margin (h : Good w Γ s) :
    4 * 599 * Module.finrank Geom (pointLayer Γ s 0) <
      5 * ∑ r ∈ Finset.Icc 1 layers, Module.finrank Geom (pointLayer Γ s r) := by
  have margin : 4 * 599 * 381999664686162736600256370 <
      5 * 183896996538391446042528152935 := by decide
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (point_upper Γ s 0))
    (margin.trans_le (Nat.mul_le_mul_left 5 (point_mass h)))

end Wide


end
end Koala6979.Part21
