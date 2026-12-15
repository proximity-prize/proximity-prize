import ProximityPrize.SubmissionLower.Axis82
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Axis82
noncomputable section
open Koala6978.ShaveS2Weighted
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
private theorem mem_of_orderOn_pos {I : Ideal Ambient} (hI : I.IsPrime) (hd : dual I)
    {R : Jet} {n : ℕ} (hn : 0 < n) (hord : orderOn I R n) : toJet R ∈ I := by
  obtain ⟨u, hu, hmem⟩ := hord
  rw [ite_eq_left_iff.mpr (fun h => (h hd).elim), sup_bot_eq] at hmem
  have hpow : I ^ n ≤ I := Ideal.pow_le_self hn.ne'
  rcases hI.mem_or_mem (hpow hmem) with h | h
  · exact (hu h).elim
  · exact h

theorem axisCap86 (ax : Fin 2) (s0 t0 : Shape) (sa ta : ℕ) (reserve : ℕ) (P Q : Jet)
    (hsB : s0.B < p) (hsU : s0.U < p) (hsJ : s0.J ≤ s0.B) (htJ : t0.J ≤ t0.B)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPs : RowCaps P s0) (hQt : RowCaps Q t0)
    (hP_ax : (axisRowMap ax P).degreeOf 0 ≤ sa / 2)
    (hQ_ax : (axisRowMap ax Q).degreeOf 0 ≤ ta / 2)
    (hno : NoMovingCommon P Q) (A : FixedPart P s0) (B : FixedPart Q t0)
    (S : Finset (Ideal Ambient)) (hdual : ∀ I ∈ S, dual I)
    (hpass : ∀ I ∈ S, Active I ∧ K1_14_2_2R.chainCompatible P Q I ∧
      ¬ fixedOn A.equation I ∧ ¬ fixedOn B.equation I ∧
      orderOn I P (reserve + 1) ∧ orderOn I Q (reserve + 1))

    (a b D : ℕ) (ok : Weighted82.validRate (reserve+1) 1 a b D) :
    (∀ I ∈ S, Module.Finite SeedField (AxisQuotient ax I)) ∧
    2 * ((∑ I ∈ S, axisLength ax I : ℕ) : ℚ) ≤ Weighted82.bound {s0 with U:=sa} {t0 with U:=ta} 1 ((a:ℚ)/D) ((b:ℚ)/D) := by
  let s := {s0 with U:=sa}
  let t := {t0 with U:=ta}
  change (axisRowMap ax P).degreeOf 0 ≤ s.U / 2 at hP_ax
  change (axisRowMap ax Q).degreeOf 0 ≤ t.U / 2 at hQ_ax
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

  have fstage (r : ℕ) (hr : 0 < r) (hrm : r ≤ m) :
      ∀ I ∈ S, Module.Finite SeedField (AxisQuotient ax I) := by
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
    intro I hI
    by_cases hf : HighOn G.ordinary r I
    · exact hHigh.1 I (Finset.mem_filter.mpr ⟨hI, hf⟩)
    · exact hLow_fin I (Finset.mem_filter.mpr ⟨hI, hf⟩)
  refine ⟨fstage 1 (by decide) hm_pos, ?_⟩
  let d := Weighted82.mult G.ordinary m
  let u := fun I => (m - d I)^2
  have hm' (I) : d I ≤ m := Nat.findGreatest_le _
  have hh : (∑ I ∈ S, d I * axisLength ax I) ≤ x_ax := by
    rw [← Finset.sum_filter_of_ne (p := fun I => 0 < d I) (by
      intro I hi h
      exact Nat.pos_of_ne_zero fun he => h (by rw [he,zero_mul]))]
    apply (weighted_high ax G.ordinary P Q _ d G.ordinary_ne hz_lt_p (fun I hi => (Finset.mem_filter.mp hi).2)
      ⟨K1_14_2_2.fixedIncl A.equation * G.left, G.left_factor.trans (by ring)⟩
      ⟨K1_14_2_2.fixedIncl B.equation * G.right, G.right_factor.trans (by ring)⟩
      (fun I hI => by
        obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hI
        exact ⟨(hpass I hm).1, (hpass I hm).2.1, Nat.findGreatest_of_ne_zero (P:=fun j => HighOn G.ordinary j I) (n:=m) rfl hf.ne'⟩)).2

  have hl : 2 * (∑ I ∈ S, u I * axisLength ax I) ≤
      pairCap (residualShape s (2*x_ax) z) (residualShape t (2*x_ax) z) 1 := by
    rw [← Finset.sum_filter_of_ne (p := fun I => 0 < u I) (by
      intro I hi h
      exact Nat.pos_of_ne_zero fun he => h (by rw [he,zero_mul]))]
    have hLeft_J : (axisRowMap ax G.left).degreeOf 1 ≤ (residualShape s (2 * x_ax) z).J := by
      have hc := axisRowMap_deg1_of_rowCaps ax G.left_caps
      simpa [residualShape] using hc
    have hRight_J : (axisRowMap ax G.right).degreeOf 1 ≤ (residualShape t (2 * x_ax) z).J := by
      have hc := axisRowMap_deg1_of_rowCaps ax G.right_caps
      simpa [residualShape] using hc
    have hLow := varying ax G.left G.right
      G.left_ne G.right_ne G.relativelyPrime
      (by omega : (axisRowMap ax G.left).degreeOf 0 ≤ s.U / 2 - x_ax) hLeft_J
      (by omega : (axisRowMap ax G.right).degreeOf 0 ≤ t.U / 2 - x_ax) hRight_J

      (S.filter fun I => 0 < u I) u (fun I hi => (Finset.mem_filter.mp hi).2) (by
        intro I hI
        obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hI
        let r := d I + 1
        have hr : 0 < r := Nat.succ_pos _
        have hrm : r ≤ m := by
          by_contra! h
          exact hu.ne' (by simp [u,Nat.sub_eq_zero_of_le (by unfold r at h; omega : m ≤ d I)])
        have hf : ¬ HighOn G.ordinary r I := by
          intro h
          have h' : r ≤ d I := Nat.le_findGreatest hrm h
          unfold r at h'
          omega
        let n := m + 1 - r
        have hn : 0 < n := by unfold n; omega
        obtain ⟨ha, _, hA, hB, hPI, hQI⟩ := hpass I hm
        rw [G.left_factor] at hPI
        rw [G.right_factor] at hQI
        have hlP := hcancel G.ordinary G.left I m r G.ordinary_ne (G.seed_le.trans_lt hsU) hz_lt_p ha hr hrm hf
          (cancel_fixed ha.prime _ _ m hA hPI)
        have hlQ := hcancel G.ordinary G.right I m r G.ordinary_ne (G.seed_le.trans_lt hsU) hz_lt_p ha hr hrm hf
          (cancel_fixed ha.prime _ _ m hB hQI)
        have hlen := K1_14_2_2_4_4.proof G.left G.right I ha n hn hlP hlQ
        refine ⟨ha, fun _ => ?_⟩
        simpa [hdual I hm,u,n,r] using hlen)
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

    exact hmul.trans (by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ h2s) (Nat.mul_le_mul_right _ h2t))
  have hf : D * (∑ I ∈ S, axisLength ax I) ≤ a*x_ax + b*(∑ I ∈ S, u I * axisLength ax I) := by
    refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left a hh) le_rfl)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro I _
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (ok.2 ⟨d I,Nat.lt_succ_of_le (hm' I)⟩)
  apply le_trans _ (Weighted82.corners s t 1 hx'_le hz_le hsJ htJ _ _ (by positivity) (by positivity))
  unfold Weighted82.sectionBound
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  apply (le_div_iff₀ (by exact_mod_cast ok.1 : (0:ℚ) < D)).mpr
  have he : 2 * (∑ I ∈ S, axisLength ax I) * D ≤
      a * highCap (2*x_ax) z 1 + b * pairCap (residualShape s (2*x_ax) z) (residualShape t (2*x_ax) z) 1 := by
    change _ ≤ a * (2*x_ax) + b * _
    nlinarith only [Nat.mul_le_mul_left 2 hf,Nat.mul_le_mul_left b hl]
  exact_mod_cast he
end
end Axis82
