import ProximityPrize.SubmissionBinaryLower.OrderOneProfile6407
import ProximityPrize.SubmissionBinaryLower.P0Profile6407
import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407ExteriorNative B6407ExteriorHasse B6407Table4Common.KerD45Data
open B6407Table4Common.KerD45Syzygy
open B6407HasseEliminant B6407TerminalResultant B6401Params B6407P0Profile
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

private theorem hasse2_derivative_eq_hasse3 (P : K[X]) :
    hasseDeriv 2 P.derivative = hasseDeriv 3 P := by
  have e := LinearMap.congr_fun (hasseDeriv_comp (R := K) 2 1) P
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hasseDeriv_one] at e
  change _ = 3 • _ at e
  have h : ((3 : ℕ) : K[X]) = 1 := by
    have two : (2 : K[X]) = 0 := CharP.cast_eq_zero _ 2
    norm_cast at two ⊢
  simpa only [nsmul_eq_mul, h, one_mul] using e

private theorem fourth_of_flat (P : K[X]) (hd : P.derivative = 0)
    (h₂ : hasseDeriv 2 P = 0) : ∃ U : K[X], P = U^4 := by
  obtain ⟨Q, hq⟩ := (derivative_eq_zero_iff_sq P).mp hd
  rw [hq, hasse2_square] at h₂
  obtain ⟨U, hu⟩ := (derivative_eq_zero_iff_sq Q).mp (sq_eq_zero_iff.mp h₂)
  exact ⟨U, by rw [hq, hu, ← pow_mul]⟩

private theorem L_mul_cube (a κ J : K[X]) :
    L κ (a^3 * J) = a * op a κ J := by
  unfold L op
  rw [show a^3 = a^2*a by ring]
  simp only [hasse2_mul, hasse2_square, derivative_mul, derivative_square, zero_mul, zero_add]
  ring

/-- The Hasse equation determines the two fourth-power components polynomially. -/
theorem polynomial_fourth_components (P M κ : K[X]) (μ : K) (μn : μ ≠ 0)
    (md : M.derivative = C μ) (kd : κ.derivative = 0)
    (mh : hasseDeriv 2 M = κ * M.derivative) (flat : L κ P = 0) :
    ∃ A B : K[X], P = A^4 + M*B^4 := by
  have p3 : hasseDeriv 3 P = 0 := by
    have e := congrArg Polynomial.derivative flat
    rw [L, derivative_add, derivative_hasse2, derivative_mul, kd,
      B6407ScaledShearPullback.derivative_twice_zero, derivative_zero, zero_mul, mul_zero,
      add_zero, add_zero] at e
    exact e
  let Q := C μ⁻¹ * P.derivative
  have qd : Q.derivative = 0 := by
    simp [Q, derivative_mul, B6407ScaledShearPullback.derivative_twice_zero]
  have q₂ : hasseDeriv 2 Q = 0 := by
    simp [Q, hasse2_mul, hasseDeriv_C, hasse2_derivative_eq_hasse3, p3]
  obtain ⟨B, b⟩ := fourth_of_flat Q qd q₂
  have pd : P.derivative = M.derivative*B^4 := by
    rw [md, ← b]
    unfold Q
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ μn, map_one, one_mul]
  have p₂ : hasseDeriv 2 P = hasseDeriv 2 M * B^4 := by
    rw [mh, mul_assoc, ← pd]
    unfold L at flat
    exact eq_neg_of_add_eq_zero_left flat |>.trans (CharTwo.neg_eq _)
  let J := P - M*B^4
  have jd : J.derivative = 0 := by
    simp only [J, derivative_sub, derivative_mul, derivative_fourth, mul_zero, add_zero,
      ← pd, sub_self]
  have j₂ : hasseDeriv 2 J = 0 := by
    simp only [J, map_sub, hasse2_mul, derivative_fourth, hasse2_fourth, mul_zero, add_zero,
      ← p₂, sub_self]
  obtain ⟨A, hA⟩ := fourth_of_flat J jd j₂
  exact ⟨A, B, by exact sub_eq_iff_eq_add.mp hA⟩

/-- Clear the plane denominator once, then apply the polynomial Hasse equation. -/
theorem native_fourth_normal_form_of_hasse_gate {D : KerD45Data} (S : KerD45Syzygy D)
    (κ : K[X]) (kd : κ.natDegree ≤ 0) (mh : hasseDeriv 2 Ndom = κ*Ndom.derivative)
    (gate : op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)) = 0) :
    ∃ R T : E, (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom)^3 * R^4 + (planeMap Ndom)^4 * T^4 := by
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  let M := Ndom
  let H := δ^4*c + δ^2*S.R^2*b + S.R^4*a
  have hg : op a κ (M*H) = 0 := by
    have e : M*H = δ^2*(M*(b*S.R^2+c*δ^2)) + S.R^4*(a*M) := by
      dsimp only [H]
      ring
    rw [e, op_add, op_mul_flat _ _ _ _ (derivative_square _) (by
      rw [hasse2_square, show δ.derivative = 0 from derivative_comp_square _, zero_pow (by decide)]),
      op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _), op_aM _ _ _ mh]
    change op a κ (M*(b*S.R^2+c*δ^2)) = 0 at gate
    rw [gate, mul_zero, mul_zero, add_zero]
  obtain ⟨md, μn, _⟩ := locator_structure
  obtain ⟨A, B, parts⟩ := polynomial_fourth_components (a^3*(M*H)) M κ _ μn md
    (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero kd)) mh (by rw [L_mul_cube, hg, mul_zero])
  have nz (p : K[X]) (hp : p ≠ 0) : planeMap p ≠ 0 :=
    fun h => hp ((IsFractionRing.injective K[X] E) (h.trans (map_zero planeMap).symm))
  have an : planeMap a ≠ 0 := nz _ D.g2_ne_zero
  have dn : planeMap δ ≠ 0 := nz _ (fun h => S.hp ((comp_X_sq_eq_zero_iff _).mp h))
  have mn : planeMap M ≠ 0 := nz _ (fun h => μn (C_eq_zero.mp (by
    change Ndom = 0 at h
    rw [← md, h, derivative_zero])))
  refine ⟨planeMap A / (planeMap a * planeMap M * planeMap δ),
    planeMap B / (planeMap a * planeMap M * planeMap δ), ?_⟩
  have e := congrArg planeMap parts
  simp only [map_mul, map_pow, map_add] at e
  rw [(mapped_native_contact_forms S).1]
  simp only [quartic, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  change (planeMap a*(planeMap S.R/planeMap δ)^4 +
      planeMap b*(planeMap S.R/planeMap δ)^2 + planeMap c)/planeMap a = _
  calc
    _ = (planeMap a ^ 3 * (planeMap M * planeMap H)) /
        (planeMap a ^ 4 * planeMap M * planeMap δ ^ 4) := by
      simp only [H, map_add, map_mul, map_pow]
      field_simp
      ring
    _ = _ := by
      rw [e]
      field_simp
      dsimp only [M]
      ring


theorem native_fourth_normal_form_of_high_sites {D : KerD45Data} (S : KerD45Syzygy D)
    (budget : 2*(D.gj 2).natDegree +
      (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree < 4*(highPlaneSites S).card) :
    ∃ R T : E, (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom)^3 * R^4 + (planeMap Ndom)^4 * T^4 := by
  obtain ⟨κ, kd, mh, gate⟩ := hasse_zero_of_high_sites_with_coefficient S budget
  exact native_fourth_normal_form_of_hasse_gate S κ kd mh gate

private theorem card_highPlaneSites {D : KerD45Data} (S : KerD45Syzygy D) :
    (highPlaneSites S).card = S.n2U + S.n3U := by
  classical
  let s := (Finset.univ : Finset BinaryIRSProfile.Index).filter fun i => D.k i = 2 ∧ S.isU0 i
  let t := (Finset.univ : Finset BinaryIRSProfile.Index).filter fun i => 3 ≤ D.k i ∧ S.isU0 i
  have dis : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hs ht
    have a := ((Finset.mem_filter.mp hs).2).1
    have b := ((Finset.mem_filter.mp ht).2).1
    omega
  have e : highPlaneSites S = s ∪ t := by
    ext i
    simp only [highPlaneSites, planeIndices, Finset.mem_union, s, t, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hi⟩
      by_cases h₂ : D.k i = 2
      · exact Or.inl ⟨h₂, hu⟩
      · exact Or.inr ⟨by omega, hu⟩
    · rintro (⟨hi, hu⟩ | ⟨hi, hu⟩) <;> exact ⟨hu, by omega⟩
  rw [e, Finset.card_union_of_disjoint dis]
  have s_card : s.card = S.n2U := by
    unfold n2U
    apply congrArg Finset.card
    ext i
    simp only [s, Finset.mem_filter]
  have t_card : t.card = S.n3U := by
    unfold n3U
    apply congrArg Finset.card
    ext i
    simp only [t, Finset.mem_filter]
  rw [s_card, t_card]

/-- The native raw-coordinate degree bound pays for the missing off-plane sites. -/
theorem native_hasse_budget_of_profile {D : KerD45Data} (S : KerD45Syzygy D)
    (gate : 7*D.W_F + 2097152 + 8 < 8*(D.n2 + D.n3) + 23*wY + min (8*D.n3) (D.W_F-5242874)) :
    2*(D.gj 2).natDegree +
      (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree < 4*(highPlaneSites S).card := by
  classical
  have upper := lt_of_lt_of_le gate (Nat.add_le_add_left (min_le_left _ _) _)
  clear gate
  let δ := S.p.comp (X^2)
  let e := max δ.natDegree (S.R.natDegree - wY)
  have lo := D.hWF_lo
  have pd := S.two_mul_natDegree_p_add_Q2_le
  have rd := R_degree_plus_Q2_native S
  have dδ : δ.natDegree + S.Q2.natDegree ≤ 2*D.W_F - 6*wY := by
    simpa only [δ, natDegree_comp_X_sq] using pd
  have redis : (S.R.natDegree - wY) + S.Q2.natDegree ≤ 2*D.W_F - 6*wY + 1 := by
    omega
  have eb : e + S.Q2.natDegree ≤ 2*D.W_F - 6*wY + 1 := by
    change max δ.natDegree (S.R.natDegree - wY) + S.Q2.natDegree ≤ _
    rw [← max_add_add_right]
    exact max_le (dδ.trans (Nat.le_succ _)) redis
  have eq := S.Q2_U_bound
  have qlo : 4*(D.n2 + D.n3) + 4*D.n3 ≤ S.Q2.natDegree + 2*(highPlaneSites S).card := by
    rw [card_highPlaneSites S]
    omega
  clear eq
  have a := D.natDegree_gj_le 2
  have b := D.natDegree_gj_le 1
  have c := D.natDegree_gj_le 0
  norm_num at a b c
  have dR : S.R.natDegree ≤ wY + e := by
    have h : S.R.natDegree - wY ≤ e := le_max_right _ _
    omega
  have dδe : δ.natDegree ≤ e := le_max_left _ _
  have t₁ : (D.gj 1 * S.R^2).natDegree ≤ D.W_F+1-wY+2*e := by
    exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have t₂ : (D.gj 0 * δ^2).natDegree ≤ D.W_F+1-wY+2*e := by
    exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have dH : (Ndom*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree ≤ 2097152+(D.W_F+1-wY+2*e) := by
    refine natDegree_mul_le.trans ?_
    rw [locator_degree]
    exact Nat.add_le_add_left ((natDegree_add_le _ _).trans (max_le t₁ t₂)) _
  change 2*(D.gj 2).natDegree + (Ndom*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree < _
  omega

theorem native_fourth_normal_form_of_profile {D : KerD45Data} (S : KerD45Syzygy D)
    (gate : 7*D.W_F + 2097152 + 8 < 8*(D.n2 + D.n3) + 23*wY + min (8*D.n3) (D.W_F-5242874)) :
    ∃ R T : E, (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom)^3 * R^4 + (planeMap Ndom)^4 * T^4 :=
  native_fourth_normal_form_of_high_sites S (native_hasse_budget_of_profile S gate)


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
