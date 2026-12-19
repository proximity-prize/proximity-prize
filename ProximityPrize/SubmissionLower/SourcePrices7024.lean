import ProximityPrize.SubmissionLower.CleanCount7024

/-! First-row factors of seed degree zero or of slope degree zero.
For a static positive-E factor we compare with the reduced first cap. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 56000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Cascade26A

open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues)
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2 coeffAt2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4
  leCap4 leClass4 leCap4_refl leCap4_trans leClass4_refl leClass4_trans
  J4 M4 M4Z cap4Z I4 J4_nonneg M4_diag M4_symm23 M4_mono_right M4Z_axis_nonneg
  cap4OfRow chamber4_cap4OfRow Support4Cap HasCap4 hasCap4_mono hasCap4_add
  hasCap4_of_sourceToPoly4_tight)
open Koala7000.Bezout3Cap (sourceToPoly4 aeval_jetPoint_sourceToPoly4)
open Koala7000.StaticDiff (T7000 n7000 b7000 Cstat csConst cpConst
  IsZFree isZFree_of_hasCap4 staticJetPoint eval_staticJetPoint_eq_jetPoint
  dX dX_C dX_eval D2 static_lower_count moving_value_count vertical_prime_count zCoeff)
open Koala7000.StaticSurface (embedL4 TrueWeightLT exactCap4 chamber4_exactCap4
  hasCap4_exactCap4 leCap4_exactCap4_of_hasCap4 exactCap4_mul zvCoeff4
  trueWeightLT_of_dvd_zvCoeff4 static_surface_irred_count static_surface_product_count)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 emb34 hasseZ4 hasseZ4_zero hasseZ4_mul
  hasseZ5 sourceToPoly5 sourceToPoly5_hasseZ specFrob zCoeff_coeff_sourceToPoly5 hasCap4_hasseZ4)
open Koala7000.MiddleBanks (BankRow WindowCert)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7014.CascadePair (eAxis coord5 Cstat_mono_mid cpConst_mono_mid)
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Polynomial BigOperators Pointwise

noncomputable section

theorem source_prices {u del} (M : P1.ModelAt 34805 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 976 ≤ M.overhead) (hhi : M.overhead ≤ 3623)
    (W : WindowCert)
    (hW_lo : W.lo ≤ M.overhead.toNat) (hW_hi : M.overhead.toNat ≤ W.hi)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (P1 : Fin 10 → Source2) (hP1_ne : ∀ idx, P1 idx ≠ 0)
    (hP1_amb : ∀ idx, let r := W.ones idx;
      P1 idx ∈ Koala7000.Plucker.TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
        (r.S * T7000 + M.overhead.toNat * (r.D + r.w)))
    {Γ_clean : Finset K} (hclean : Γ_clean ⊆ Γ)
    (D : Donors W Γ_clean (fun γ => pointKer4 (jetPoint M F γ)))
    (hG : D.G 4 = sourceToPoly4 (P1 4)) (f : Factors (D.G 4)) :
    (cheap f Γ_clean (fun γ => pointKer4 (jetPoint M F γ))).card ≤ basicFee W ∧
      staticPrices D f := by
  classical
  set kM := b7000 + M.overhead.toNat
  set kW := b7000 + W.hi
  set u0 := base W
  have hk_le : kM ≤ kW := Nat.add_le_add_left hW_hi b7000
  have hkM_lo : 131071 ≤ kM := by dsimp only [kM, b7000]; omega
  have hkM_hi : kM ≤ 134694 := by dsimp only [kM, b7000]; omega
  have hcs_mono : csConst kM ≤ csConst kW := by
    unfold csConst
    exact Nat.mul_le_mul (Nat.add_le_add_right hk_le 1) (Cstat_mono_mid hkM_lo hkM_hi hk_le)
  have hrow_D_lt : ∀ j : Fin 10, (W.ones j).D < p7000 := fun j => (D.good.2.2.1 j).2.2.2.2
  have hA0_lt := D.good.2.2.2.2.1
  have hW0_hi := D.good.2.2.2.2.2.1
  have hcp_mono : cpConst kM ≤ cpConst kW := cpConst_mono_mid hkM_hi
  let Primes := f.s
  have hP_irr : ∀ θ ∈ Primes, Irreducible θ := f.irr
  have hP_dvd0 : ∀ θ ∈ Primes, θ ∣ D.G 4 := fun _ hθ => f.dvd hθ
  let Γ_θ (θ : Poly4) : Finset K := Γ_clean.filter fun γ => MvPolynomial.eval (jetPoint M F γ) θ = 0
  let P_zonly := Primes.filter fun θ => (exactClass4 θ).1.1 = 0
  let P_statLo := Primes.filter fun θ => 1 ≤ (exactClass4 θ).1.1 ∧ (exactClass4 θ).2 = 0 ∧ (exactClass4 θ).1.2.2.1 = 0
  let P_movVal := Primes.filter fun θ => 1 ≤ (exactClass4 θ).1.1 ∧ 1 ≤ (exactClass4 θ).2 ∧ (exactClass4 θ).1.2.1 = 0
  let P_st0 := Primes.filter fun θ => (exactClass4 θ).2 = 0 ∧ 1 ≤ (exactClass4 θ).1.2.2.1
  have hcap0_le : leClass4 (exactClass4 (D.G 4)) u0 :=
    leClass4_exactClass4_of_hasCap4 (D.cap 4)
  have hsum_sub_le : ∀ (Sub : Finset Poly4), Sub ⊆ Primes →
      ∀ i : Fin 5, ∑ θ ∈ Sub, coord5 (exactClass4 θ) i ≤ coord5 u0 i := fun Sub hSub i => by
    have hdvd := mass_dvd f hSub (D.ne 4) (D.cap 4) 1
      (fun θ hθ => by rw [pow_one]; exact hP_dvd0 θ (hSub hθ)) i
    rw [one_mul] at hdvd
    exact hdvd
  -- 4a. `z`-only primes (`d = 0`): total `≤ A_4`!
  have hzonly_cnt : ((P_zonly.biUnion Γ_θ).card : ℚ) ≤ ((W.ones 4).A : ℚ) := by
    have hbi : ((P_zonly.biUnion Γ_θ).card : ℚ) ≤ ∑ θ ∈ P_zonly, ((Γ_θ θ).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsumQ : (∑ θ ∈ P_zonly, ((exactClass4 θ).2 : ℚ)) ≤ ((W.ones 4).A : ℚ) := by
      exact_mod_cast hsum_sub_le P_zonly (Finset.filter_subset _ _) 4
    refine hbi.trans ((Finset.sum_le_sum fun θ hθ => ?_).trans hsumQ)
    obtain ⟨hθP, hd0⟩ := Finset.mem_filter.mp hθ
    have hθ_irr := hP_irr θ hθP
    have ha1 : 1 ≤ (exactClass4 θ).2 := by
      by_contra ha0; have haz : (exactClass4 θ).2 = 0 := by omega
      have htd : θ.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
        obtain ⟨hA, _, _, _, hd⟩ := hasCap4_exactClass4 θ m hm
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
      have hc0 : θ.coeff 0 ≠ 0 := fun h0 => hθ_irr.ne_zero (by rw [hC, h0, map_zero])
      exact hθ_irr.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    have hθ_vert : ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 3) f ∈ Ideal.span {θ} := by
      let q : Polynomial BaseField := ∑ m ∈ θ.support, Polynomial.monomial (m 3) (θ.coeff m)
      have hq_eq : Polynomial.aeval (MvPolynomial.X (3 : Fin 4) : Poly4) q = θ := by
        dsimp only [q]; rw [map_sum]
        conv_rhs => rw [← θ.support_sum_monomial_coeff]
        refine Finset.sum_congr rfl fun m hm => ?_
        have h012 := (hasCap4_exactClass4 θ m hm).2.2.2.2
        rw [hd0] at h012
        have hm_eq : m = Finsupp.single 3 (m 3) := by ext j; fin_cases j <;> simp <;> omega
        rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one, ← hm_eq]
      exact ⟨q, fun h0 => hθ_irr.ne_zero (by rw [← hq_eq, h0, map_zero]), by rw [hq_eq]; exact Ideal.subset_span rfl⟩
    have hprime : (Ideal.span {θ}).IsPrime :=
      (Ideal.span_singleton_prime hθ_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hθ_irr)
    have hcard1 : (Γ_θ θ).card ≤ 1 := vertical_prime_count M F hprime hθ_vert fun γ hγ =>
      (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (Finset.mem_filter.mp hγ).2)
    exact_mod_cast hcard1.trans ha1
  -- 4b. Static lower (`a = 0, u = 0`): total `≤ cpConst kW * u0.d^2`!
  have hstatLo_cnt : ((P_statLo.biUnion Γ_θ).card : ℚ) ≤ (cpConst kW : ℚ) * (u0.1.1 : ℚ) ^ 2 := by
    let G_lo : Poly4 := ∏ θ ∈ P_statLo, θ
    have hG_ne : G_lo ≠ 0 := Finset.prod_ne_zero_iff.mpr fun θ hθ => (hP_irr θ (Finset.mem_filter.mp hθ).1).ne_zero
    have hG_ex := exactClass4_prod P_statLo (fun θ => θ) (fun θ hθ => (hP_irr θ (Finset.mem_filter.mp hθ).1).ne_zero)
    have hG_cap : HasCap4 G_lo ((u0.1.1, u0.1.1, 0, u0.1.1), 0) := by
      have hd0 := hsum_sub_le P_statLo (Finset.filter_subset _ _) 0
      have hu0 : ∑ θ ∈ P_statLo, (exactClass4 θ).1.2.2.1 = 0 :=
        Finset.sum_eq_zero fun θ hθ => (Finset.mem_filter.mp hθ).2.2.2
      have ha0 : ∑ θ ∈ P_statLo, (exactClass4 θ).2 = 0 :=
        Finset.sum_eq_zero fun θ hθ => (Finset.mem_filter.mp hθ).2.2.1
      have hle : leClass4 (exactClass4 G_lo) ((u0.1.1, u0.1.1, 0, u0.1.1), 0) := by
        dsimp only [G_lo]; rw [hG_ex]; simp only [leClass4, leCap4, hu0, ha0]
        have ht_le : ∑ θ ∈ P_statLo, (exactClass4 θ).1.2.1 ≤ u0.1.1 :=
          (Finset.sum_le_sum fun θ _ => (chamber4_exactClass4 θ).2.1).trans hd0
        have hw_le : ∑ θ ∈ P_statLo, (exactClass4 θ).1.2.2.2 ≤ u0.1.1 := by
          refine (Finset.sum_le_sum fun θ hθ => ?_).trans ht_le
          have hch := chamber4_exactClass4 θ
          have hu_z := (Finset.mem_filter.mp hθ).2.2.2
          have := hch.2.2.2; omega
        exact ⟨⟨hd0, ht_le, le_rfl, hw_le⟩, le_rfl⟩
      exact hasCap4_mono hle (hasCap4_exactClass4 G_lo)
    have hG_Z : IsZFree G_lo := isZFree_of_hasCap4 hG_cap
    have hsub_lo : P_statLo.biUnion Γ_θ ⊆ Γ := fun γ hγ => by
      obtain ⟨_, _, hγθ⟩ := Finset.mem_biUnion.mp hγ
      exact hclean (Finset.mem_filter.mp hγθ).1
    have hon_lo : ∀ γ ∈ P_statLo.biUnion Γ_θ, MvPolynomial.eval (staticJetPoint M F γ) G_lo = 0 := fun γ hγ => by
      rw [eval_staticJetPoint_eq_jetPoint M F γ hG_Z]
      obtain ⟨θ, hθ, hγθ⟩ := Finset.mem_biUnion.mp hγ
      dsimp only [G_lo]; rw [map_prod]
      exact Finset.prod_eq_zero hθ (Finset.mem_filter.mp hγθ).2
    have h1 := static_lower_count M F hlo hhi (hrow_D_lt 4) hG_ne hG_cap hsub_lo hon_lo
    have hcpQ : (cpConst kM : ℚ) ≤ (cpConst kW : ℚ) := by exact_mod_cast hcp_mono
    exact h1.trans (mul_le_mul_of_nonneg_right hcpQ (sq_nonneg _))
  -- 4c. Moving value (`a ≥ 1, t = 0, d ≥ 1`): total `≤ A_4 + p7000 * u0.d`!
  have hmovVal_cnt : ((P_movVal.biUnion Γ_θ).card : ℚ) ≤ ((W.ones 4).A : ℚ) + (p7000 : ℚ) * (u0.1.1 : ℚ) := by
    have hbi : ((P_movVal.biUnion Γ_θ).card : ℚ) ≤ ∑ θ ∈ P_movVal, ((Γ_θ θ).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hper : ∀ θ ∈ P_movVal, ((Γ_θ θ).card : ℚ) ≤ ((exactClass4 θ).2 : ℚ) + (p7000 : ℚ) * ((exactClass4 θ).1.1 : ℚ) := fun θ hθ => by
      obtain ⟨hθP, _, _, ht0⟩ := Finset.mem_filter.mp hθ
      have hθ_irr := hP_irr θ hθP
      have hch := chamber4_exactClass4 θ
      have hu0 : (exactClass4 θ).1.2.2.1 = 0 := by have := hch.1; omega
      have hw0 : (exactClass4 θ).1.2.2.2 = 0 := by have := hch.2.2.2; omega
      have hcap_v : HasCap4 θ (((exactClass4 θ).1.1, 0, 0, 0), (exactClass4 θ).2) :=
        hasCap4_mono (leClass4_mk le_rfl (le_of_eq ht0) (le_of_eq hu0) (le_of_eq hw0) le_rfl) (hasCap4_exactClass4 θ)
      have ha_lt : (exactClass4 θ).2 < p7000 :=
        lt_of_le_of_lt ((exactClass4_le_of_dvd (D.ne 4) (hP_dvd0 θ hθP)).2.trans hcap0_le.2) hA0_lt
      exact_mod_cast moving_value_count M F (by omega) Dpole hres ha_lt hθ_irr.ne_zero hcap_v
        (Γ_R := Γ_θ θ)
        (fun γ hγ => hclean (Finset.mem_filter.mp hγ).1)
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hd_sum := hsum_sub_le P_movVal (Finset.filter_subset _ _) 0
    have ha_sum := hsum_sub_le P_movVal (Finset.filter_subset _ _) 4
    calc ((P_movVal.biUnion Γ_θ).card : ℚ) ≤ ∑ θ ∈ P_movVal, (((exactClass4 θ).2 : ℚ) + (p7000 : ℚ) * ((exactClass4 θ).1.1 : ℚ)) :=
          hbi.trans (Finset.sum_le_sum hper)
      _ = (∑ θ ∈ P_movVal, ((exactClass4 θ).2 : ℚ)) + (p7000 : ℚ) * ∑ θ ∈ P_movVal, ((exactClass4 θ).1.1 : ℚ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ((W.ones 4).A : ℚ) + (p7000 : ℚ) * (u0.1.1 : ℚ) :=
          add_le_add (by exact_mod_cast ha_sum) (mul_le_mul_of_nonneg_left (by exact_mod_cast hd_sum) (Nat.cast_nonneg _))
  have hloci : locus Γ_clean (fun γ => pointKer4 (jetPoint M F γ)) = Γ_θ := by
    funext p
    ext γ
    simp only [locus,Γ_θ,Finset.mem_filter]
    exact and_congr_right fun _ => RingHom.mem_ker
  constructor
  · unfold cheap loci
    rw [hloci]
    have h1 : (P_zonly.biUnion Γ_θ).card ≤ (W.ones 4).A := by exact_mod_cast hzonly_cnt
    have h2 : (P_statLo.biUnion Γ_θ).card ≤ cpConst kW * u0.1.1 ^ 2 := by exact_mod_cast hstatLo_cnt
    have h3 : (P_movVal.biUnion Γ_θ).card ≤ (W.ones 4).A + p7000 * u0.1.1 := by exact_mod_cast hmovVal_cnt
    have h4 := (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)
    refine h4.trans ?_
    change _ ≤ cpConst kW * (u0.1.1 * u0.1.1) + 2 * (W.ones 4).A + p7000 * u0.1.1
    rw [sq]
    omega
  intro Q hQ hvol
  let b0 := (pricing W).static Q
  have hclass : ∀ θ ∈ P_st0, leCap4 (exactClass4 θ).1 Q.1 :=
    fun θ hθ => (leClass4_trans (vol_single (S := P_st0)
      (fun p hp => (f.irr p (Finset.mem_filter.mp hp).1).ne_zero) hθ) hvol).1
  have hst0_per : ∀ θ ∈ P_st0,
      ((Γ_θ θ).card : ℚ) ≤ ∑ i : Fin 5, (b0 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) := fun θ hθ => by
    as_aux_lemma =>
      obtain ⟨hθP, ha0, hu1⟩ := Finset.mem_filter.mp hθ
      have hθ_irr := hP_irr θ hθP
      have hθ_le0 := leCap4_trans (exactClass4_le_of_dvd (D.ne 4) (hP_dvd0 θ hθP)).1 hcap0_le.1
      have hθ_Z : IsZFree θ := isZFree_of_hasCap4 (hasCap4_mono (leClass4_mk le_rfl le_rfl le_rfl le_rfl (le_of_eq ha0)) (hasCap4_exactClass4 θ))
      have hθ_wt : TrueWeightLT θ kM p7000 := by
        obtain ⟨i0, hi0⟩ := Koala7000.StaticDiff.exists_zCoeff_ne_zero (D.ne 4)
        have hcoeff_eq : zCoeff i0 (D.G 4) = embedL4 (zvCoeff4 (P1 4) i0 0) := by
          rw [hG]
          rw [← sourceToPoly5_coeff_zero (P1 4), zCoeff_coeff_sourceToPoly5]
        have hzv_ne : zvCoeff4 (P1 4) i0 0 ≠ 0 := fun h0 => hi0 (by rw [hcoeff_eq, h0, map_zero])
        have hdvd_i0 : θ ∣ embedL4 (zvCoeff4 (P1 4) i0 0) := by
          rw [← hcoeff_eq]
          obtain ⟨q, hq⟩ := hP_dvd0 θ hθP
          refine ⟨zCoeff i0 q, ?_⟩
          rw [hq]; apply MvPolynomial.ext; intro m
          rw [Koala7000.FloorBeforeFrob.coeff_zCoeff]
          by_cases hm3 : m 3 = 0
          · rw [ite_eq_left hm3, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
            let s3 : Fin 4 →₀ ℕ := Finsupp.single (3 : Fin 4) i0
            let m1 : Fin 4 →₀ ℕ := m + s3
            have hfl1 : ∑ ab ∈ Finset.antidiagonal m1, θ.coeff ab.1 * q.coeff ab.2 =
                ∑ ab ∈ (Finset.antidiagonal m1).filter (fun ab => ab.1 3 = 0), θ.coeff ab.1 * q.coeff ab.2 := by
              symm; exact Finset.sum_filter_of_ne fun ab _ hne => hθ_Z _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
            have hfl2 : ∑ ab ∈ Finset.antidiagonal m, θ.coeff ab.1 * (zCoeff i0 q).coeff ab.2 =
                ∑ ab ∈ (Finset.antidiagonal m).filter (fun ab => ab.1 3 = 0), θ.coeff ab.1 * (zCoeff i0 q).coeff ab.2 := by
              symm; exact Finset.sum_filter_of_ne fun ab _ hne => hθ_Z _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
            change ∑ ab ∈ Finset.antidiagonal m1, θ.coeff ab.1 * q.coeff ab.2 = _
            rw [hfl1, hfl2]; symm
            refine Finset.sum_bij (fun ab _ => (ab.1, ab.2 + s3)) ?_ ?_ ?_ ?_
            · intro ab hab; obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hab
              exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by dsimp only [m1]; rw [← add_assoc, Finset.mem_antidiagonal.mp hs]), ha⟩
            · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (add_right_cancel h.2)
            · intro ab hab; obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hab
              have hs' : ab.1 + ab.2 = m + s3 := Finset.mem_antidiagonal.mp hs
              have hb3 : ab.2 3 = i0 := by
                have h3 := congrArg (fun u : Fin 4 →₀ ℕ => u 3) hs'
                simp only [Finsupp.add_apply, s3, Finsupp.single_eq_same, ha, hm3, zero_add] at h3; exact h3
              refine ⟨(ab.1, ab.2 - s3), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ha⟩, Prod.ext rfl ?_⟩
              · ext j; by_cases hj : j = 3
                · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, s3, Finsupp.single_eq_same, ha, hb3, hm3, Nat.sub_self]
                · have hsj : s3 j = 0 := Finsupp.single_eq_of_ne hj
                  have h3 := congrArg (fun u : Fin 4 →₀ ℕ => u j) hs'
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, hsj, Nat.sub_zero, add_zero] at h3 ⊢; exact h3
              · ext j; by_cases hj : j = 3
                · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, s3, Finsupp.single_eq_same, hb3, Nat.sub_self, zero_add]
                · have hsj : s3 j = 0 := Finsupp.single_eq_of_ne hj
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, hsj, Nat.sub_zero, add_zero]
            · intro ab hab; obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hab
              have hb3 : ab.2 3 = 0 := by have := congrArg (fun u : Fin 4 →₀ ℕ => u 3) (Finset.mem_antidiagonal.mp hs); simp [ha, hm3] at this; exact this
              rw [Koala7000.FloorBeforeFrob.coeff_zCoeff, ite_eq_left hb3]
          · rw [ite_eq_right hm3]; symm; rw [MvPolynomial.coeff_mul]
            refine Finset.sum_eq_zero fun ab hab => ?_
            rw [Koala7000.FloorBeforeFrob.coeff_zCoeff]
            by_cases hb3 : ab.2 3 = 0
            · have ha3 : ab.1 3 ≠ 0 := fun h0 => hm3 (by have := congrArg (fun u : Fin 4 →₀ ℕ => u 3) (Finset.mem_antidiagonal.mp hab); simp [h0, hb3] at this; exact this.symm)
              rw [show θ.coeff ab.1 = 0 from by by_contra hne; exact ha3 (hθ_Z _ (MvPolynomial.mem_support_iff.mpr hne)), zero_mul]
            · rw [ite_eq_right hb3, mul_zero]
        have hW0_lt : (W.ones 4).S * T7000 + M.overhead.toNat * ((W.ones 4).D + (W.ones 4).w) < p7000 := by
          have hmul : M.overhead.toNat * ((W.ones 4).D + (W.ones 4).w) ≤ W.hi * ((W.ones 4).D + (W.ones 4).w) :=
            Nat.mul_le_mul_right _ hW_hi
          exact lt_of_le_of_lt (Nat.add_le_add_left hmul _) hW0_hi
        obtain ⟨Q_L, c_L, hc_L, hQ_eq, hQ_bd⟩ :=
          trueWeightLT_of_dvd_zvCoeff4 (by change 2 ≤ b7000 + M.overhead.toNat; unfold b7000; omega) (hP1_amb 4) hzv_ne hθ_Z hθ_irr.ne_zero hdvd_i0
        exact ⟨Q_L, c_L, hc_L, hQ_eq, fun m hm => (hQ_bd m hm).trans hW0_lt⟩
      have hRE : 1 ≤ θ.degreeOf 2 := by
        have hne_s : θ.support.Nonempty := MvPolynomial.support_nonempty.mpr hθ_irr.ne_zero
        obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 4 →₀ ℕ => s 2)
        have h1 : m 2 = (exactClass4 θ).1.2.2.1 := by
          change m 2 = θ.support.sup (fun s : Fin 4 →₀ ℕ => s 2)
          rw [← Finset.sup'_eq_sup hne_s]; exact hmax.symm
        rw [MvPolynomial.degreeOf_eq_sup]; have := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm; omega
      have hcnt := static_surface_irred_count M F hlo hhi (chamber4_exactClass4 θ) hu1
        (lt_of_le_of_lt hθ_le0.1 (hrow_D_lt 4)) hθ_irr
        (hasCap4_mono (leClass4_mk le_rfl le_rfl le_rfl le_rfl (le_of_eq ha0)) (hasCap4_exactClass4 θ)) hRE hθ_wt
        (Γ_R := Γ_θ θ)
        (fun γ hγ => hclean (Finset.mem_filter.mp hγ).1)
        (fun γ hγ => by rw [eval_staticJetPoint_eq_jetPoint M F γ hθ_Z]; exact (Finset.mem_filter.mp hγ).2)
      have hp0_ch : Chamber4 Q.1 := hQ
      have hθ_leQ := hclass θ hθ
      have hJ_le_M : J4 (exactClass4 θ).1 ≤ M4 (exactClass4 θ).1 Q.1 Q.1 := by
        have hθc := chamber4_exactClass4 θ
        rw [← M4_diag]
        calc M4 (exactClass4 θ).1 (exactClass4 θ).1 (exactClass4 θ).1
            ≤ M4 (exactClass4 θ).1 (exactClass4 θ).1 Q.1 := M4_mono_right hθc hθc hθ_leQ
          _ = M4 (exactClass4 θ).1 Q.1 (exactClass4 θ).1 := M4_symm23 _ _ _
          _ ≤ M4 (exactClass4 θ).1 Q.1 Q.1 := M4_mono_right hθc hp0_ch hθ_leQ
      have hM_decomp : (M4 (exactClass4 θ).1 Q.1 Q.1 : ℚ) =
          ∑ i : Fin 5, ((M4 (eAxis i).1 Q.1 Q.1).toNat : ℚ) * (coord5 (exactClass4 θ) i : ℚ) := by
        have h0 := M4Z_axis_nonneg hp0_ch hp0_ch
        have hsym : ∀ a b c : ℤ × ℤ × ℤ × ℤ, M4Z c a b = M4Z a b c := fun a b c => by unfold M4Z; ring
        have hnn0 : 0 ≤ M4 (eAxis 0).1 Q.1 Q.1 := by change 0 ≤ M4Z (1, 0, 0, 0) (cap4Z Q.1) (cap4Z Q.1); rw [hsym]; exact h0.1
        have hnn1 : 0 ≤ M4 (eAxis 1).1 Q.1 Q.1 := by change 0 ≤ M4Z (0, 1, 0, 0) (cap4Z Q.1) (cap4Z Q.1); rw [hsym]; exact h0.2.1
        have hnn2 : 0 ≤ M4 (eAxis 2).1 Q.1 Q.1 := by change 0 ≤ M4Z (0, 0, 1, 0) (cap4Z Q.1) (cap4Z Q.1); rw [hsym]; exact h0.2.2.1
        have hnn3 : 0 ≤ M4 (eAxis 3).1 Q.1 Q.1 := by change 0 ≤ M4Z (0, 0, 0, 1) (cap4Z Q.1) (cap4Z Q.1); rw [hsym]; exact h0.2.2.2
        have hz4 : M4 (eAxis 4).1 Q.1 Q.1 = 0 := by unfold M4 M4Z cap4Z eAxis; dsimp; ring
        rw [Fin.sum_univ_five]
        simp only [coord5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hz4, Int.toNat_zero, Nat.cast_zero, zero_mul, add_zero]
        rw [show ((M4 (eAxis 0).1 Q.1 Q.1).toNat : ℚ) = (M4 (eAxis 0).1 Q.1 Q.1 : ℚ) from by exact_mod_cast Int.toNat_of_nonneg hnn0,
          show ((M4 (eAxis 1).1 Q.1 Q.1).toNat : ℚ) = (M4 (eAxis 1).1 Q.1 Q.1 : ℚ) from by exact_mod_cast Int.toNat_of_nonneg hnn1,
          show ((M4 (eAxis 2).1 Q.1 Q.1).toNat : ℚ) = (M4 (eAxis 2).1 Q.1 Q.1 : ℚ) from by exact_mod_cast Int.toNat_of_nonneg hnn2,
          show ((M4 (eAxis 3).1 Q.1 Q.1).toNat : ℚ) = (M4 (eAxis 3).1 Q.1 Q.1 : ℚ) from by exact_mod_cast Int.toNat_of_nonneg hnn3]
        have hlin : M4 (exactClass4 θ).1 Q.1 Q.1 =
            ((exactClass4 θ).1.1 : ℤ) * M4 (eAxis 0).1 Q.1 Q.1 +
            ((exactClass4 θ).1.2.1 : ℤ) * M4 (eAxis 1).1 Q.1 Q.1 +
            ((exactClass4 θ).1.2.2.1 : ℤ) * M4 (eAxis 2).1 Q.1 Q.1 +
            ((exactClass4 θ).1.2.2.2 : ℤ) * M4 (eAxis 3).1 Q.1 Q.1 := by
          unfold M4 M4Z cap4Z eAxis; dsimp; ring
        rw [hlin]; push_cast; ring
      have hcsQ : (csConst kM : ℚ) ≤ (csConst kW : ℚ) := by exact_mod_cast hcs_mono
      have hJnn : (0 : ℚ) ≤ (J4 (exactClass4 θ).1 : ℚ) := by exact_mod_cast J4_nonneg (chamber4_exactClass4 θ)
      have hJ_le_MQ : (J4 (exactClass4 θ).1 : ℚ) ≤ (M4 (exactClass4 θ).1 Q.1 Q.1 : ℚ) := by exact_mod_cast hJ_le_M
      have hRHS_eq : ∑ i : Fin 5, (b0 i : ℚ) * (coord5 (exactClass4 θ) i : ℚ) =
          (csConst kW : ℚ) * (M4 (exactClass4 θ).1 Q.1 Q.1 : ℚ) := by
        rw [hM_decomp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (((csConst kW * (M4 (eAxis i).1 Q.1 Q.1).toNat : ℕ) : ℚ) * _) = _
        push_cast; rw [mul_assoc]
      rw [hRHS_eq]
      exact hcnt.trans (mul_le_mul hcsQ hJ_le_MQ hJnn (Nat.cast_nonneg _))
  intro θ hθ
  rw [hloci]
  have h := hst0_per θ hθ
  rw [← fee_cast] at h
  exact_mod_cast h

end
end Koala7000.Cascade26A
