import ProximityPrize.SubmissionLower.WeightedBezout7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-! Finite differences for mixed surface degrees. -/

namespace Koala7014.CascadePair.Surface

open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent)
open K1_13_6_2_4_1 (Grade)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal
  gradedIdeal_homogeneous diagonal_hilbert)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7014.IsolatedJet22J (T7014 H7014 n7014 b7014 lamMode1 Kcost1
  IsolatedCurve22J_7014 IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4
  zeroCap4 unitCap4 zeroClass4 unitClass4 UClass4 J0Class4 Y0Class4 ray1 ray2 ray3 ray4
  leCap4 leClass4 maxCap4 maxClass4 env4 J4 M4 M4Z cap4Z I4
  chamber4_zero chamber4_unit chamber4_U chamber4_J0 chamber4_Y0
  chamber4_ray1 chamber4_ray2 chamber4_ray3 chamber4_ray4
  chamber4_add chamber4_scale chamber4_max chamber4_env4 env4_ge
  leCap4_refl leCap4_trans leClass4_refl leClass4_trans
  leClass4_max_left leClass4_max_right M4_diag M4_symm12 M4_symm23 M4_add_left M4_scale_left
  M4Z_axis_nonneg M4_nonneg M4_mono_right M4_mono J4_nonneg J4_mono I4_nonneg I4_symm01 I4_symm12
  I4_symm23 I4_add_left I4_scale_left I4_mono_left I4_mono
  Support4Cap5 family4 family4_castSucc family4_last zero_mem_family4
  CoversCoords4 coversCoords4_of_unit mixedDeg4 HasCap4 hasCap4_mono hasCap4_pow
  sumClass4 chamber4_sumClass4 mixedDeg4_bot_eq_I4 mixedDeg4_nonneg
  properCut4_poly4 cycleComparison4_poly4 divisorBound4_poly4
  mixedDeg4_pointKer4 curveDeg4 mixedDeg4_curve_eq_curveDeg4
  curveDeg4_add curveDeg4_zero curveDeg4_scale curveDeg4_mono deg4Cap_eq_curveDeg4)
open Koala7000.Bezout3Cap (ext5 LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section
  one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7000.StaticDiff (T7000 n7000 b7000 Cstat csConst cpConst Cstat_le_cpConst
  jetPoint_injOn mixedDeg4_comp_equiv
  vertical_prime_count constY_prime_count dimLE4_iff_hilbert_le natDegree_ext5_principalCut
  one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ
  one_le_mixedDeg4_J0J0_of_vertical_surf zCoeff IsProductZ product_1D_surface_count
  algY_surface_count)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 Z0Class4 K0Class4 chamber4_Z0 chamber4_K0
  emb34 hasseZ4 hasseZ5 hasseDeriv_C_mul_poly5 specFrob swapZVConj hasseDeriv_swapZVConj
  aeval_jetPoint_specFrob_swapZVConj IsResidualSurf IsTypeI select_typeI_typeII
  not_dimLE4_zero_of_domZ isolatedCurve22J_of_minimalPrime exists_combined_H0_cut
  surface_proper_cut FiveSliceData exists_five_slice_data CurveFull CurveGood
  hasCap4_specFrob surface_cycle_mult_gen surface_25V_exc_gen surface_26F_good_gen
  curve_nonfull_count)
open scoped Polynomial BigOperators Pointwise

noncomputable local instance mdCommRing : CommRing Poly4 := inferInstance

noncomputable section

private lemma finrank_restrictSupport_mono_mod_X4' (I : Ideal Poly4) {S T : Set Exponent}
    [Finite S] [Finite T] (hsub : ∀ m ∈ S, m 4 = 0 → m ∈ T) :
    Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField S).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap) ≤
    Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap) := by
  have hfinT : Module.Finite GeoField (MvPolynomial.restrictSupport GeoField T) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField T)
  haveI : Module.Finite GeoField
      ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap) :=
    Module.Finite.map _ _
  refine Submodule.finrank_mono ?_
  rintro _ ⟨p, hp, rfl⟩
  let q : GeoJets5 := ∑ m ∈ p.support.filter (fun m => m 4 = 0), MvPolynomial.monomial m (p.coeff m)
  refine ⟨q, ?_, ?_⟩
  · rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    have hsup : q.support ⊆ p.support.filter (fun m => m 4 = 0) := by
      intro k hk
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hk
      obtain ⟨k', hk', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with heq
      · exact heq ▸ hk'
      · exact (hne rfl).elim
    have hms := Finset.mem_filter.mp (hsup hm)
    exact hsub m (((MvPolynomial.mem_restrictSupport_iff GeoField).mp (SetLike.mem_coe.mp hp)) hms.1) hms.2
  · change Ideal.Quotient.mk (ext5 I) q = Ideal.Quotient.mk (ext5 I) p
    symm
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Koala7000.Bezout3Cap.mem_ext5_iff, map_sub]
    have hpq : Koala7000.Bezout3Cap.proj54 p = Koala7000.Bezout3Cap.proj54 q := by
      conv_lhs => rw [← p.support_sum_monomial_coeff]
      rw [map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not p.support (fun m => m 4 = 0)]
      have hzero : ∑ m ∈ p.support.filter (fun m => ¬m 4 = 0),
          Koala7000.Bezout3Cap.proj54 (MvPolynomial.monomial m (p.coeff m)) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have hm4 : m 4 ≠ 0 := (Finset.mem_filter.mp hm).2
          rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
          have h4mem : (4 : Fin 5) ∈ m.support := Finsupp.mem_support_iff.mpr hm4
          rw [← Finset.mul_prod_erase _ _ h4mem, map_pow, Koala7000.Bezout3Cap.proj54_X_last,
            zero_pow hm4, zero_mul, mul_zero]
      rw [hzero, add_zero]
    rw [hpq, sub_self]; exact Submodule.zero_mem _

private lemma m4_zero_of_mem_support4Cap5_add_last' {c : Class4} {k : ℕ} {m : Exponent}
    (hm : m ∈ Support4Cap5 c + k • Koala7000.Bezout3Cap.lastSlotSet) (hm4 : m 4 = 0) :
    m ∈ Support4Cap5 c := by
  rcases hm with ⟨a, ha, b, hb, rfl⟩
  have hlast : ∀ (n : ℕ) {b : Exponent}, b ∈ n • Koala7000.Bezout3Cap.lastSlotSet → ∀ i : Fin 4, b i.castSucc = 0 := by
    intro n
    induction n with
    | zero => intro b hb i; simp only [zero_smul, Set.mem_zero] at hb; subst hb; simp
    | succ n ih =>
      intro b hb i; rw [succ_nsmul] at hb
      rcases hb with ⟨x, hx, y, hy, rfl⟩
      rw [Finsupp.add_apply, ih hx i, zero_add]
      rcases hy with rfl | rfl
      · simp
      · exact Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)
  have hb4 : b 4 = 0 := by rw [Finsupp.add_apply, ha.2.2.2.2.2, zero_add] at hm4; exact hm4
  have hb0 : b = 0 := by ext i; exact Fin.lastCases hb4 (fun j => hlast k hb j) i
  simpa [hb0] using ha

private def grade5' (a0 a1 a2 a3 a4 : ℕ) : Grade :=
  Finsupp.equivFunOnFinite.symm ![a0, a1, a2, a3, a4]

@[simp] private lemma grade5'_0 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 0 = a0 := rfl
@[simp] private lemma grade5'_1 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 1 = a1 := rfl
@[simp] private lemma grade5'_2 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 2 = a2 := rfl
@[simp] private lemma grade5'_3 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 3 = a3 := rfl
@[simp] private lemma grade5'_4 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 4 = a4 := rfl
@[simp] private lemma grade5'_cs0 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 (Fin.castSucc (0 : Fin 4)) = a0 := rfl
@[simp] private lemma grade5'_cs1 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 (Fin.castSucc (1 : Fin 4)) = a1 := rfl
@[simp] private lemma grade5'_cs2 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 (Fin.castSucc (2 : Fin 4)) = a2 := rfl
@[simp] private lemma grade5'_cs3 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 (Fin.castSucc (3 : Fin 4)) = a3 := rfl

private lemma finset_sum_mem_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → Exponent} {S : ι → Set Exponent} (h : ∀ i ∈ s, f i ∈ S i) :
    (∑ i ∈ s, f i) ∈ ∑ i ∈ s, S i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Set.add_mem_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma diagonalExponents_family4' (cs : Fin 4 → Class4) (hc : ∀ i, Chamber4 (cs i).1)
    (t : Grade) :
    diagonalExponents (family4 cs) t =
      Support4Cap5 (scaleClass4 2 (sumClass4 cs (fun i => t i.castSucc))) +
        (t (Fin.last 4)) • Koala7000.Bezout3Cap.lastSlotSet := by
  classical
  have hsum4 : ∀ (s : Finset (Fin 4)),
      (∑ i ∈ s, (t i.castSucc) • Support4Cap5 (scaleClass4 2 (cs i))) =
        Support4Cap5 (scaleClass4 2
          ((∑ i ∈ s, t i.castSucc * (cs i).1.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.2.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.2.2),
           ∑ i ∈ s, t i.castSucc * (cs i).2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa [scaleClass4, scaleCap4, zeroClass4, zeroCap4] using Koala7014.Bezout4Cap.support4Cap5_zero.symm
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, Koala7014.Bezout4Cap.support4Cap5_nsmul (chamber4_scale (hc i) 2)]
      have hch1 : Chamber4 (scaleClass4 (t i.castSucc) (scaleClass4 2 (cs i))).1 :=
        chamber4_scale (chamber4_scale (hc i) 2) _
      have hch2 : Chamber4 (scaleClass4 2
          ((∑ j ∈ s, t j.castSucc * (cs j).1.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.2.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.2.2),
           ∑ j ∈ s, t j.castSucc * (cs j).2)).1 := by
        apply chamber4_scale
        refine ⟨Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j).1,
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j).2.1, ?_, ?_⟩
        · refine max_le (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (le_trans (le_max_left _ _) (hc j).2.2.1)) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          calc 2 * (t j.castSucc * (cs j).1.2.2.1) = t j.castSucc * (2 * (cs j).1.2.2.1) := by ring
            _ ≤ t j.castSucc * (cs j).1.2.2.2 := Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) (hc j).2.2.1)
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ (hc j).2.2.2
      rw [Koala7014.Bezout4Cap.support4Cap5_add hch1 hch2]
      congr 1
      simp only [addClass4, addCap4, scaleClass4, scaleCap4, Finset.sum_insert hi]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> ring
  have hdiag : diagonalExponents (family4 cs) t =
      ∑ i : Fin 5, (t i) • family4 cs i := by
    ext m
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hmem : ∀ i : Fin 5, (∑ j : Fin (t i), u i j) ∈ (t i) • family4 cs i := by
        intro i
        have hstep : ∀ (k : ℕ) (f : Fin k → Exponent), (∀ j, f j ∈ family4 cs i) →
            (∑ j : Fin k, f j) ∈ k • family4 cs i := by
          intro k
          induction k with
          | zero => intro f _; simp
          | succ k ih =>
            intro f hf
            rw [Fin.sum_univ_castSucc, succ_nsmul]
            exact Set.add_mem_add (ih _ fun j => hf j.castSucc) (hf (Fin.last k))
        exact hstep (t i) (u i) (hu i)
      exact finset_sum_mem_sum' Finset.univ (fun i _ => hmem i)
    · intro hm
      have hex : ∀ (s : Finset (Fin 5)) {m : Exponent}, m ∈ ∑ i ∈ s, (t i) • family4 cs i →
          ∃ u : (i : Fin 5) → Fin (t i) → Exponent,
            (∀ i ∈ s, ∀ j, u i j ∈ family4 cs i) ∧ m = ∑ i ∈ s, ∑ j, u i j := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro m hm; simp only [Finset.sum_empty, Set.mem_zero] at hm; subst hm
          exact ⟨fun _ _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
        | insert i s hi ih =>
          intro m hm
          rw [Finset.sum_insert hi] at hm
          rcases hm with ⟨a, ha, b, hb, rfl⟩
          obtain ⟨u, hu, rfl⟩ := ih hb
          have h1 : ∀ (k : ℕ) {a : Exponent}, a ∈ k • family4 cs i →
              ∃ v : Fin k → Exponent, (∀ j, v j ∈ family4 cs i) ∧ a = ∑ j, v j := by
            intro k
            induction k with
            | zero =>
              intro a ha; simp only [zero_smul, Set.mem_zero] at ha; subst ha
              exact ⟨fun j => j.elim0, fun j => j.elim0, by simp⟩
            | succ k ihk =>
              intro a ha; rw [succ_nsmul] at ha
              rcases ha with ⟨a1, ha1, a2, ha2, rfl⟩
              obtain ⟨v, hv, rfl⟩ := ihk ha1
              refine ⟨Fin.snoc v a2, fun j => Fin.lastCases (by simpa using ha2) (fun j' => by simpa using hv j') j, ?_⟩
              rw [Fin.sum_univ_castSucc]; simp
          obtain ⟨v, hv, rfl⟩ := h1 (t i) ha
          refine ⟨Function.update u i v, ?_, ?_⟩
          · intro k hk j
            rcases Finset.mem_insert.mp hk with rfl | hks
            · simp [hv j]
            · have hne : k ≠ i := fun he => hi (he ▸ hks)
              simp [Function.update_of_ne hne, hu k hks j]
          · rw [Finset.sum_insert hi, Function.update_self]
            congr 1
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne : k ≠ i := fun he => hi (he ▸ hk)
            simp [Function.update_of_ne hne]
      obtain ⟨u, hu, rfl⟩ := hex Finset.univ hm
      exact ⟨u, fun i j => hu i (Finset.mem_univ i) j, rfl⟩
  rw [hdiag, Fin.sum_univ_castSucc]
  have hcast : (∑ i : Fin 4, (t i.castSucc) • family4 cs i.castSucc) =
      ∑ i : Fin 4, (t i.castSucc) • Support4Cap5 (scaleClass4 2 (cs i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [family4_castSucc]
  rw [hcast, hsum4 Finset.univ, family4_last]
  rfl


def md (S : Ideal Poly4) (A B : Class4) : ℚ :=
  mixedDeg4 ![A,B,unitClass4,unitClass4] S {0,1}

def hf (S : Ideal Poly4) (x : Class4) : ℚ :=
  Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (Support4Cap5 (scaleClass4 2 x))).map
    (Ideal.Quotient.mkₐ GeoField (ext5 S)).toLinearMap)

lemma mono {x y : Class4} (S : Ideal Poly4) (h : leClass4 x y) : hf S x ≤ hf S y := by
  have hs : leClass4 (scaleClass4 2 x) (scaleClass4 2 y) := by
    simp only [leClass4,leCap4,scaleClass4,scaleCap4] at h ⊢
    omega
  unfold hf
  exact_mod_cast finrank_restrictSupport_mono_mod_X4' S (fun m hm _ =>
    Koala7014.Bezout4Cap.support4Cap5_mono hs hm)

private lemma eval_diff (P : MvPolynomial (Fin 5) ℚ) (hdeg : P.totalDegree ≤ 2)
    (n m u v c d e : ℕ) :
    let ev := fun x y => P.eval (fun i => ((grade5' x y c d e i : ℕ) : ℚ))
    ev (n+u) (m+v) - ev (n+u) m - ev n (m+v) + ev n m =
      (u:ℚ)*v*P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) := by
  dsimp only
  let m11 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  rw [MvPolynomial.eval_eq',MvPolynomial.eval_eq',MvPolynomial.eval_eq',MvPolynomial.eval_eq',
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single m11]
  · simp only [m11, Fin.prod_univ_five,Finsupp.add_apply,Finsupp.single_apply,Fin.reduceEq,
      ↓reduceIte, grade5'_0, grade5'_1, grade5'_2, grade5'_3, grade5'_4, Nat.cast_add]
    ring
  · intro a ha hn
    have hle := (MvPolynomial.le_totalDegree ha).trans hdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_five] at hle
    have hz : a 0 = 0 ∨ a 1 = 0 := by
      by_contra! h
      apply hn
      ext i; fin_cases i <;> simp [m11] <;> omega
    rcases hz with h|h <;> simp only [Fin.prod_univ_five,grade5'_0, grade5'_1, grade5'_2, grade5'_3,
      grade5'_4,h,pow_zero] <;> ring
  · intro h
    have hzero : P.coeff m11 = 0 := by simpa only [MvPolynomial.mem_support_iff,not_not] using h
    simp only [hzero,zero_mul,sub_zero,add_zero]

def lin (A B C D : Class4) (n m r s : ℕ) : Class4 :=
  sumClass4 ![A,B,C,D] ![n,m,r,s]

lemma identity {S : Ideal Poly4} (hdim : DimLE4 S 2) {A B C : Class4}
    (hA : Chamber4 A.1) (hB : Chamber4 B.1) (hC : Chamber4 C.1) :
    ∃ N : ℕ, ∀ n m r s : ℕ, N ≤ n → N ≤ m → N ≤ r → N ≤ s → ∀ u v : ℕ,
      let G := fun a b => hf S (lin A B C unitClass4 a b r s)
      G (n+u) (m+v) - G (n+u) m - G n (m+v) + G n m =
        (u:ℚ)*v*4*md S A B := by
  have hex_poly : ∀ (cs : Fin 4 → Class4),
      ∃ (P : MvPolynomial (Fin 5) ℚ) (N0 : ℕ),
        P.totalDegree ≤ 2 ∧
        mixedDeg4 cs S {0, 1} = P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) / 4 ∧
        ∀ t : Grade, (∀ i, N0 ≤ t i) →
          P.eval (fun i => (t i : ℚ)) =
            (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs) t)).map
              (Ideal.Quotient.mkₐ GeoField (ext5 S)).toLinearMap) : ℚ) := fun cs => by
    obtain ⟨P, _, hp, _, _⟩ := K1_13_6_2_4_1.forms_of_counts K1_13_6_2_4_1_1.proof
      (Low48BentCycle.Generator (family4 cs)) (Low48BentCycle.slot (family4 cs))
      (gradedIdeal (family4 cs) (ext5 S)) (gradedIdeal (family4 cs) (ext5 S))
      (gradedIdeal_homogeneous (family4 cs) (ext5 S))
      (gradedIdeal_homogeneous (family4 cs) (ext5 S)) le_rfl
    have hdiag (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
      diagonal_hilbert (family4 cs) (zero_mem_family4 cs) (ext5 S) t n
    have hP_deg : P.totalDegree ≤ 2 :=
      Low48BentCycle.gradedIdeal_degree_le (family4 cs) (ext5 S) hdim hp hdiag
    obtain ⟨N0, hN0⟩ := hp
    have hmd_eq : mixedDeg4 cs S {0, 1} = P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) / 4 := by
      unfold mixedDeg4
      rw [Low48BentCycle.mixedDegree_eq (family4 cs) (ext5 S) _ ⟨N0, hN0⟩ hdiag]
      have hcard : (({0, 1} : Finset (Fin 4)).image Fin.castSucc).card = 2 := by decide
      have hsq : K1_13_6_2_4_1.squarefree (({0, 1} : Finset (Fin 4)).image Fin.castSucc) =
          Finsupp.single 0 1 + Finsupp.single 1 1 := by
        have himg : (({0, 1} : Finset (Fin 4)).image Fin.castSucc) = ({0, 1} : Finset (Fin 5)) := by decide
        rw [himg, K1_13_6_2_4_1.squarefree, Finset.sum_pair (by decide)]; rfl
      rw [hcard, hsq]; norm_num
    refine ⟨P, N0, hP_deg, hmd_eq, fun t ht => ?_⟩
    rw [hN0 t ht]
    have h1 := diagonal_hilbert (family4 cs) (zero_mem_family4 cs) (ext5 S) t 1
    rw [one_smul] at h1
    have haff := K1_13_6_2_4_1_2.quotient_image_finrank
      (MvPolynomial.restrictTotalDegree (diagonalExponents (family4 cs) t) GeoField 1)
      (diagonalIdeal (family4 cs) (ext5 S) t) (ext5 S)
      (MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) t)) le_rfl (fun _ _ h => h)
    have hzero_d : (0 : Exponent) ∈ diagonalExponents (family4 cs) t :=
      ⟨fun _ _ => 0, fun i _ => zero_mem_family4 cs i, by simp⟩
    have himg := K1_13_6_2_4_1_2.affine_image (diagonalExponents (family4 cs) t) hzero_d 1
    rw [one_smul] at himg
    change (K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot (family4 cs)) (gradedIdeal (family4 cs) (ext5 S)) t : ℚ) = _
    rw [h1]
    change (Module.finrank GeoField
      ((MvPolynomial.restrictTotalDegree (diagonalExponents (family4 cs) t) GeoField 1).map
        (Ideal.Quotient.mkₐ GeoField (diagonalIdeal (family4 cs) (ext5 S) t)).toLinearMap) : ℚ) = _
    rw [haff, himg]

  let cs : Fin 4 → Class4 := ![A,B,C,unitClass4]
  have hc : ∀ i, Chamber4 (cs i).1 := by
    intro i;fin_cases i <;> first | exact hA | exact hB | exact hC | exact chamber4_unit
  have hcov : leClass4 unitClass4 (addClass4 C unitClass4) := by
    simp [leClass4,leCap4,addClass4,addCap4]
  obtain ⟨P,N,hd,hmd,hp⟩ := hex_poly cs
  have he := mixedDeg4_surf_indep hdim hA hB hC chamber4_unit hcov
  let e : Fin 4 ≃ Fin 4 := ⟨![2,3,0,1],![2,3,0,1],by intro i;fin_cases i <;>rfl,by intro i;fin_cases i <;>rfl⟩
  have hpr := mixedDeg4_comp_equiv e ![C,unitClass4,A,B] S {2,3}
  rw [show (![C,unitClass4,A,B] : Fin 4 → Class4) ∘ e = cs by funext i;fin_cases i <;>rfl,
    show ({2,3} : Finset (Fin 4)).map e.symm.toEmbedding = {0,1} by decide] at hpr
  have hmix : md S A B = P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)/4 :=
    he.trans (hpr.symm.trans hmd)
  refine ⟨N,?_⟩
  intro n m r s hn hm hr hs u v
  have heval (x y : ℕ) (hx : N ≤ x) (hy : N ≤ y) :
      P.eval (fun i => ((grade5' x y r s N i : ℕ) : ℚ)) = hf S (lin A B C unitClass4 x y r s) := by
    let t := grade5' x y r s N
    have ht : ∀ i, N ≤ t i := by intro i;fin_cases i <;> simp [t,hx,hy,hr,hs]
    have hl : lin A B C unitClass4 x y r s = sumClass4 cs (fun i => t i.castSucc) := by
      unfold lin; congr 1; funext i;fin_cases i <;>rfl
    rw [hp t ht,hl]
    unfold hf
    apply le_antisymm
    · exact_mod_cast finrank_restrictSupport_mono_mod_X4' S fun a ha ha4 => by
        rw [diagonalExponents_family4' cs hc t] at ha
        exact m4_zero_of_mem_support4Cap5_add_last' ha ha4
    · exact_mod_cast finrank_restrictSupport_mono_mod_X4' S fun a ha _ => by
        rw [diagonalExponents_family4' cs hc t]
        simpa using Set.add_mem_add ha (Koala7000.Bezout3Cap.zero_mem_nsmul_lastSlotSet (t (Fin.last 4)))
  have hdif := eval_diff P hd n m u v r s N
  dsimp only at hdif ⊢
  rw [heval _ _ (by omega) (by omega),heval _ _ (by omega) hm,heval _ _ hn (by omega),
    heval n m hn hm] at hdif
  rw [hdif,hmix];ring

end
end Koala7014.CascadePair.Surface
