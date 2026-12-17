import ProximityPrize.SubmissionLower.Lift95
import ProximityPrize.SubmissionLower.Cylinder95
import ProximityPrize.SubmissionLower.Jet91Cylinder
import ProximityPrize.SubmissionLower.Jet91Curve

import ProximityPrize.SubmissionLower.Mix89
import ProximityPrize.SubmissionLower.Merge03Base

/-! Selected geometry from Jet4_Subcase2bGeom. -/

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
namespace Koala6978.Jet4.Subcase2b
noncomputable section
section PolyCoprimeTransfer
private theorem poly_bezout_of_no_syzygy {L : Type*} [Field L] (p₁ p₂ : Polynomial L)
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hno : ∀ q₁ q₂ : Polynomial L, q₂ ≠ 0 → q₂.natDegree < p₂.natDegree → q₂ * p₁ ≠ q₁ * p₂) :
    ∃ u₁ u₂ : Polynomial L, u₁ * p₁ + u₂ * p₂ = 1 := by
  classical
  let g := EuclideanDomain.gcd p₁ p₂
  have hg_ne : g ≠ 0 := fun h0 => hp₁ (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left p₁ p₂))
  have hg_deg0 : g.natDegree = 0 := by
    by_contra hpos
    obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_left p₁ p₂
    obtain ⟨q₂, hq₂⟩ := EuclideanDomain.gcd_dvd_right p₁ p₂
    have hq₂_ne : q₂ ≠ 0 := fun h0 => hp₂ (by rw [hq₂, h0, mul_zero])
    have hdeg_lt : q₂.natDegree < p₂.natDegree := by
      rw [hq₂, Polynomial.natDegree_mul hg_ne hq₂_ne]; omega
    apply hno q₁ q₂ hq₂_ne hdeg_lt
    conv_lhs => rw [hq₁]
    conv_rhs => rw [hq₂]
    ring
  have hg_C : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hg_deg0.le
  have hg0_ne : g.coeff 0 ≠ 0 := fun h0 => hg_ne (by rw [hg_C, h0, map_zero])
  refine ⟨Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA p₁ p₂,
    Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB p₁ p₂, ?_⟩
  have h1 := EuclideanDomain.gcd_eq_gcd_ab p₁ p₂
  change g = p₁ * EuclideanDomain.gcdA p₁ p₂ + p₂ * EuclideanDomain.gcdB p₁ p₂ at h1
  have h1' : p₁ * EuclideanDomain.gcdA p₁ p₂ + p₂ * EuclideanDomain.gcdB p₁ p₂ = g := h1.symm
  calc Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA p₁ p₂ * p₁ +
        Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB p₁ p₂ * p₂
      = Polynomial.C (g.coeff 0)⁻¹ * (p₁ * EuclideanDomain.gcdA p₁ p₂ + p₂ * EuclideanDomain.gcdB p₁ p₂) := by ring
    _ = Polynomial.C (g.coeff 0)⁻¹ * g := by rw [h1']
    _ = Polynomial.C (g.coeff 0)⁻¹ * Polynomial.C (g.coeff 0) := by conv_lhs => rhs; rw [hg_C]
    _ = Polynomial.C ((g.coeff 0)⁻¹ * g.coeff 0) := Polynomial.C_mul.symm
    _ = 1 := by rw [inv_mul_cancel₀ hg0_ne, map_one]
private theorem poly_bezout_over_domain {A : Type*} [CommRing A] [IsDomain A]
    (a₁ a₂ : Polynomial A) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hno : ∀ W₁ W₂ : Polynomial A, W₂ ≠ 0 → W₂.natDegree < a₂.natDegree → W₂ * a₁ ≠ W₁ * a₂) :
    ∃ (D : A) (V₁ V₂ : Polynomial A), D ≠ 0 ∧ V₁ * a₁ + V₂ * a₂ = Polynomial.C D := by
  classical
  let L := FractionRing A
  let ι : A →+* L := algebraMap A L
  have hι_inj : Function.Injective ι := IsFractionRing.injective A L
  have hclearL (P : Polynomial L) : ∃ (c : A) (Q : Polynomial A),
      c ≠ 0 ∧ Polynomial.map ι Q = Polynomial.C (ι c) * P := by
    have hex (n : ℕ) : ∃ num : A, ∃ den : nonZeroDivisors A,
        P.coeff n = IsLocalization.mk' L num den := by
      obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) (P.coeff n)
      exact ⟨num, den, h.symm⟩
    choose num den hden using hex
    let c : A := ∏ n ∈ P.support, (den n).1
    have hcne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => nonZeroDivisors.ne_zero (den n).2
    let coeffQ (n : ℕ) : A := if n ∈ P.support then num n * ∏ m ∈ P.support.erase n, (den m).1 else 0
    have hce (n : ℕ) : ι (coeffQ n) = ι c * P.coeff n := by
      by_cases hn : n ∈ P.support
      · dsimp only [coeffQ]; rw [if_pos hn, hden n]
        have hcs : c = (den n).1 * ∏ m ∈ P.support.erase n, (den m).1 :=
          (Finset.mul_prod_erase P.support (fun m => (den m).1) hn).symm
        have hdn : ι (den n).1 ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr (nonZeroDivisors.ne_zero (den n).2)
        apply mul_right_cancel₀ hdn
        calc ι (num n * ∏ m ∈ P.support.erase n, (den m).1) * ι (den n).1
            = ι (num n) * (ι (den n).1 * ι (∏ m ∈ P.support.erase n, (den m).1)) := by
                rw [map_mul, mul_assoc, mul_comm (ι (∏ m ∈ P.support.erase n, (den m).1))]
          _ = ι (num n) * ι c := by rw [← map_mul, ← hcs]
          _ = ι c * (IsLocalization.mk' L (num n) (den n) * ι (den n).1) := by
                rw [IsLocalization.mk'_spec, mul_comm]
          _ = ι c * IsLocalization.mk' L (num n) (den n) * ι (den n).1 := (mul_assoc _ _ _).symm
      · dsimp only [coeffQ]; rw [if_neg hn, map_zero, Polynomial.notMem_support_iff.mp hn, mul_zero]
    let Q : Polynomial A := ∑ n ∈ P.support, Polynomial.monomial n (coeffQ n)
    refine ⟨c, Q, hcne, ?_⟩
    apply Polynomial.ext; intro n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    have hQc : Q.coeff n = coeffQ n := by
      dsimp only [Q]; rw [Polynomial.finsetSum_coeff]
      by_cases hn : n ∈ P.support
      · rw [Finset.sum_eq_single n]
        · simp [Polynomial.coeff_monomial]
        · intro m _ hne; simp [Polynomial.coeff_monomial, hne]
        · intro h; exact (h hn).elim
      · rw [show coeffQ n = 0 from by dsimp only [coeffQ]; rw [if_neg hn]]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne (fun h => hn (h ▸ hm))
    rw [hQc, hce]
  let p₁ : Polynomial L := Polynomial.map ι a₁
  let p₂ : Polynomial L := Polynomial.map ι a₂
  have hp₁ : p₁ ≠ 0 := fun h0 => ha₁ (Polynomial.map_injective ι hι_inj (h0.trans (Polynomial.map_zero ι).symm))
  have hp₂ : p₂ ≠ 0 := fun h0 => ha₂ (Polynomial.map_injective ι hι_inj (h0.trans (Polynomial.map_zero ι).symm))
  obtain ⟨u₁, u₂, hbez⟩ := poly_bezout_of_no_syzygy p₁ p₂ hp₁ hp₂ fun q₁ q₂ hq₂_ne hdeg_lt hsyz => by
    obtain ⟨c₁, Q₁, hc₁, hQ₁⟩ := hclearL q₁
    obtain ⟨c₂, Q₂, hc₂, hQ₂⟩ := hclearL q₂
    let W₁ := Polynomial.C c₂ * Q₁
    let W₂ := Polynomial.C c₁ * Q₂
    have hW₂_ne : W₂ ≠ 0 := by
      intro h0
      have h1 := congrArg (Polynomial.map ι) h0
      rw [Polynomial.map_zero, Polynomial.map_mul, Polynomial.map_C, hQ₂] at h1
      have hne : Polynomial.C (ι c₁) * (Polynomial.C (ι c₂) * q₂) ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr ((map_ne_zero_iff ι hι_inj).mpr hc₁))
          (mul_ne_zero (Polynomial.C_ne_zero.mpr ((map_ne_zero_iff ι hι_inj).mpr hc₂)) hq₂_ne)
      exact hne h1
    have hW₂_deg : W₂.natDegree = q₂.natDegree := by
      have h1 : (Polynomial.map ι W₂).natDegree = W₂.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj W₂
      have h2 : Polynomial.map ι W₂ = Polynomial.C (ι c₁ * ι c₂) * q₂ := by
        dsimp only [W₂]; rw [Polynomial.map_mul, Polynomial.map_C, hQ₂, ← mul_assoc, ← map_mul]
      rw [h2, Polynomial.natDegree_C_mul (mul_ne_zero ((map_ne_zero_iff ι hι_inj).mpr hc₁)
        ((map_ne_zero_iff ι hι_inj).mpr hc₂))] at h1
      exact h1.symm
    have hp₂_deg : p₂.natDegree = a₂.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj a₂
    apply hno W₁ W₂ hW₂_ne (by omega)
    apply Polynomial.map_injective ι hι_inj
    dsimp only [W₁, W₂]
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_C, hQ₁, hQ₂]
    change Polynomial.C (ι c₁) * (Polynomial.C (ι c₂) * q₂) * p₁ =
      Polynomial.C (ι c₂) * (Polynomial.C (ι c₁) * q₁) * p₂
    calc Polynomial.C (ι c₁) * (Polynomial.C (ι c₂) * q₂) * p₁
        = Polynomial.C (ι c₁) * (Polynomial.C (ι c₂) * (q₂ * p₁)) := by simp only [mul_assoc]
      _ = Polynomial.C (ι c₁) * (Polynomial.C (ι c₂) * (q₁ * p₂)) := by rw [hsyz]
      _ = Polynomial.C (ι c₂) * (Polynomial.C (ι c₁) * q₁) * p₂ := by
            rw [mul_left_comm (Polynomial.C (ι c₁)), ← mul_assoc (Polynomial.C (ι c₁)),
              ← mul_assoc (Polynomial.C (ι c₂))]
  obtain ⟨c₁, U₁, hc₁, hU₁⟩ := hclearL u₁
  obtain ⟨c₂, U₂, hc₂, hU₂⟩ := hclearL u₂
  refine ⟨c₁ * c₂, Polynomial.C c₂ * U₁, Polynomial.C c₁ * U₂, mul_ne_zero hc₁ hc₂, ?_⟩
  apply Polynomial.map_injective ι hι_inj
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, hU₁, hU₂, map_mul, map_mul]
  change Polynomial.C (ι c₂) * (Polynomial.C (ι c₁) * u₁) * p₁ +
    Polynomial.C (ι c₁) * (Polynomial.C (ι c₂) * u₂) * p₂ = Polynomial.C (ι c₁) * Polynomial.C (ι c₂)
  rw [mul_left_comm (Polynomial.C (ι c₂)), mul_assoc, mul_assoc, mul_assoc, mul_assoc,
    ← mul_add, ← mul_add, hbez, mul_one]
private theorem ufd_dvd_of_isRelPrime_mul {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {f g w : R} (hg0 : g ≠ 0) (hrel : IsRelPrime f g)
    (hd : g ∣ w * f) : g ∣ w := by
  induction g using UniqueFactorizationMonoid.induction_on_prime generalizing w with
  | h₁ => exact (hg0 rfl).elim
  | h₂ u hu => exact hu.dvd
  | h₃ a p ha0 hp ih =>
    have hp_not_f : ¬ p ∣ f := fun hpf =>
      hp.not_unit (hrel hpf (dvd_mul_right p a))
    have hp_dvd_w : p ∣ w := (hp.dvd_or_dvd ((dvd_mul_right p a).trans hd)).resolve_right hp_not_f
    obtain ⟨w', rfl⟩ := hp_dvd_w
    obtain ⟨k, hk⟩ := hd
    have ha_dvd : a ∣ w' * f := ⟨k, by
      apply mul_left_cancel₀ hp.ne_zero
      calc p * (w' * f) = p * w' * f := by ring
        _ = p * a * k := hk
        _ = p * (a * k) := by ring⟩
    have hrel_a : IsRelPrime f a := fun d hd1 hda => hrel hd1 (hda.trans (dvd_mul_left a p))
    obtain ⟨c, hc⟩ := ih ha0 hrel_a ha_dvd
    exact ⟨c, by rw [hc]; ring⟩
private def splitFin4 (i : Fin 4) : Fin 4 ≃ Option (Fin 3) :=
  (Equiv.swap i (Fin.last 3)).trans (finSuccEquivLast (n := 3))
private noncomputable def splitVarEquiv (kF : Type*) [CommSemiring kF] (i : Fin 4) :
    MvPolynomial (Fin 4) kF ≃ₐ[kF] Polynomial (MvPolynomial (Fin 3) kF) :=
  (MvPolynomial.renameEquiv kF (splitFin4 i)).trans (MvPolynomial.optionEquivLeft kF (Fin 3))
private theorem splitVarEquiv_map {kF KF : Type*} [CommSemiring kF] [CommSemiring KF] [Algebra kF KF]
    (i : Fin 4) (p : MvPolynomial (Fin 4) kF) :
    splitVarEquiv KF i (MvPolynomial.map (algebraMap kF KF) p) =
      Polynomial.map (MvPolynomial.map (algebraMap kF KF)) (splitVarEquiv kF i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [splitVarEquiv, MvPolynomial.map_C, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
      MvPolynomial.optionEquivLeft_C, Polynomial.map_C]
  | add a b iha ihb => simp [map_add, iha, ihb]
  | mul_X a j iha =>
    simp only [map_mul, MvPolynomial.map_X, Polynomial.map_mul, iha]
    congr 1
    simp only [splitVarEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    cases hopt : splitFin4 i j with
    | none => simp [MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X]
    | some j' => simp [MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, MvPolynomial.map_X]
theorem isRelPrime_map_field {kF KF : Type*} [Field kF] [Field KF] [Algebra kF KF]
    {f₁ f₂ : MvPolynomial (Fin 4) kF} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hrel : IsRelPrime f₁ f₂) :
    IsRelPrime (MvPolynomial.map (algebraMap kF KF) f₁) (MvPolynomial.map (algebraMap kF KF) f₂) := by
  classical
  intro h hd₁ hd₂
  by_contra hnu
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0, zero_dvd_iff] at hd₁
    exact hf₁ (MvPolynomial.map_injective _ (algebraMap kF KF).injective (hd₁.trans (map_zero _).symm))
  have hex_var : ∃ i : Fin 4, 1 ≤ h.degreeOf i := by
    by_contra hall; push_neg at hall
    have hconst : h = MvPolynomial.C (h.coeff 0) := by
      ext m; by_cases hm : m = 0
      · subst hm; simp
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
        by_contra hne
        have hms : m ∈ h.support := MvPolynomial.mem_support_iff.mpr hne
        have hex0 : ∃ i : Fin 4, m i ≠ 0 := by
          by_contra h0; push_neg at h0; exact hm (Finsupp.ext h0)
        obtain ⟨i, hi⟩ := hex0
        have hle : m i ≤ h.degreeOf i := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u i) hms
        have := hall i; omega
    have hc0 : h.coeff 0 ≠ 0 := by
      intro hc; apply hh0; rw [hconst, hc, map_zero]
    exact hnu (hconst ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  obtain ⟨i, hi_pos⟩ := hex_var
  let e_fin := splitFin4 i
  let ek := splitVarEquiv kF i
  let eK := splitVarEquiv KF i
  have he_comm (p : MvPolynomial (Fin 4) kF) := splitVarEquiv_map (kF := kF) (KF := KF) i p
  have he_i : e_fin i = none := by
    dsimp only [e_fin, splitFin4]; rw [Equiv.trans_apply, Equiv.swap_apply_left]; exact finSuccEquivLast_last
  have hdeg_eK_pos : 1 ≤ (eK h).natDegree := by
    by_contra h0
    have hdeg0 : (eK h).natDegree = 0 := by omega
    have hC : eK h = Polynomial.C ((eK h).coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg0.le
    set c := (eK h).coeff 0
    have hc_eq : eK (MvPolynomial.rename (e_fin.symm ∘ Option.some) c) = Polynomial.C c := by
      dsimp only [eK, splitVarEquiv]
      rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
      have hcomp : e_fin ∘ (e_fin.symm ∘ Option.some) = Option.some := by
        funext x; simp [Function.comp]
      rw [hcomp]
      induction c using MvPolynomial.induction_on with
      | C a => simp [MvPolynomial.optionEquivLeft_C]
      | add a b iha ihb => simp [map_add, iha, ihb]
      | mul_X a j iha => simp [map_mul, iha, MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some]
    have hh_eq : h = MvPolynomial.rename (e_fin.symm ∘ Option.some) c := eK.injective (hC.trans hc_eq.symm)
    have hdeg_zero : h.degreeOf i = 0 := by
      rw [hh_eq, MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => Nat.le_of_eq ?_)
      have hne := MvPolynomial.mem_support_iff.mp hm
      by_contra hmi
      apply hne
      apply MvPolynomial.coeff_rename_eq_zero
      intro d hd
      have hci := congrArg (fun f : Fin 4 →₀ ℕ => f i) hd
      rw [Finsupp.mapDomain_of_notMem_range] at hci
      · exact False.elim (hmi hci.symm)
      · rintro ⟨j, hj⟩
        have := congrArg e_fin hj
        simp only [Function.comp_apply, Equiv.apply_symm_apply, he_i] at this
        cases this
    omega
  have ha₁ : ek f₁ ≠ 0 := fun h0 => hf₁ (ek.injective (h0.trans (map_zero _).symm))
  have ha₂ : ek f₂ ≠ 0 := fun h0 => hf₂ (ek.injective (h0.trans (map_zero _).symm))
  obtain ⟨D, V₁, V₂, hDne, hbezA⟩ := poly_bezout_over_domain (ek f₁) (ek f₂) ha₁ ha₂ fun W₁ W₂ hW₂_ne hW₂_lt hmulA => by
    have hdvd_ek : ek f₂ ∣ W₂ := by
      have h1 : f₂ ∣ ek.symm W₂ * f₁ := ⟨ek.symm W₁, by
        have h2 := congrArg ek.symm hmulA
        simpa only [map_mul, AlgEquiv.symm_apply_apply, mul_comm (ek.symm W₁)] using h2⟩
      have h2 : f₂ ∣ ek.symm W₂ :=
        ufd_dvd_of_isRelPrime_mul hf₂ hrel h1
      simpa only [AlgEquiv.apply_symm_apply] using map_dvd ek h2
    have hdeg_le : (ek f₂).natDegree ≤ W₂.natDegree := Polynomial.natDegree_le_of_dvd hdvd_ek hW₂_ne
    omega

  let m3 : MvPolynomial (Fin 3) kF →+* MvPolynomial (Fin 3) KF := MvPolynomial.map (algebraMap kF KF)
  have hm3_inj : Function.Injective m3 := MvPolynomial.map_injective _ (algebraMap kF KF).injective
  have hbezK : Polynomial.map m3 V₁ * eK (MvPolynomial.map (algebraMap kF KF) f₁) +
      Polynomial.map m3 V₂ * eK (MvPolynomial.map (algebraMap kF KF) f₂) =
      Polynomial.C (m3 D) := by
    rw [he_comm f₁, he_comm f₂]
    have h1 := congrArg (Polynomial.map m3) hbezA
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] using h1
  have hhd₁ : eK h ∣ eK (MvPolynomial.map (algebraMap kF KF) f₁) := map_dvd eK hd₁
  have hhd₂ : eK h ∣ eK (MvPolynomial.map (algebraMap kF KF) f₂) := map_dvd eK hd₂
  have hhdD : eK h ∣ Polynomial.C (m3 D) := by
    rw [← hbezK]
    exact dvd_add (dvd_mul_of_dvd_right hhd₁ _) (dvd_mul_of_dvd_right hhd₂ _)
  have hCD_ne : (Polynomial.C (m3 D) : Polynomial (MvPolynomial (Fin 3) KF)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr ((map_ne_zero_iff m3 hm3_inj).mpr hDne)
  have hle := Polynomial.natDegree_le_of_dvd hhdD hCD_ne
  rw [Polynomial.natDegree_C] at hle
  omega
end PolyCoprimeTransfer
open Polynomial MvPolynomial Finset
open P3 (I K)
open K1_13 (Geom Row Shape shape InBox extend embed atJet indexDegree)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant intersectionIdeal divisorIdeal Invariant markIdeal)
open Koala6978.Jet4.Descent (taylorLen77 orderAtPrime mem_maxPow_orderAtPrime le_orderAtPrime_of_mem_maxPow cycleLength_ge_mul_orderAtPrime canonical_chart_of_irred_on_noncyl noncyl_comap3_height_le_one)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq MemSymbolicPower B_A)
open Koala6978.Jet4.Subcase2bCertBase (chShape)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t)
open scoped BigOperators
section OrderAtPrimeGen
theorem genToGeo_injective : Function.Injective genToGeo :=
  MvPolynomial.map_injective _ (algebraMap GenericField GeoField).injective
theorem genToGeo_comp_toGen (f : Row 4) : genToGeo (toGen f) = toGeneric f := by
  simp only [genToGeo, toGen, toGeneric, MvPolynomial.map_map]
  rfl
theorem support_toGen (f : Row 4) : (toGen f).support = f.support :=
  MvPolynomial.support_map_of_injective f (IsFractionRing.injective (Polynomial Geom) GenericField)
theorem support_genToGeo (f : GenJets) : (genToGeo f).support = f.support :=
  MvPolynomial.support_map_of_injective f (algebraMap GenericField GeoField).injective
theorem shape4_toGen (f : Row 4) : shape4 (toGen f) = shape f := by
  have hsupp : (toGen f).support = f.support := support_toGen f
  have hb : (shape4 (toGen f)).b = (shape f).b := by
    change (toGen f).totalDegree = f.totalDegree
    simp only [MvPolynomial.totalDegree, hsupp]
  have hj : (shape4 (toGen f)).j = (shape f).j := by
    change MvPolynomial.weightedTotalDegree (fun i : Fin 4 => i.val) (toGen f) = indexDegree f
    simp only [MvPolynomial.weightedTotalDegree, indexDegree, hsupp]
    refine Finset.sup_congr rfl fun m _ => ?_
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
      Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [Fin.sum_univ_four, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two]; omega
  have ht : (shape4 (toGen f)).t = (shape f).t := by
    change (toGen f).degreeOf 3 = f.degreeOf 3
    simp only [MvPolynomial.degreeOf_eq_sup, hsupp]
  cases h1 : shape4 (toGen f); cases h2 : shape f
  rw [h1, h2] at hb hj ht; simp only at hb hj ht; subst hb hj ht; rfl
theorem clear_denom_gen (f : GenJets) (hf : f ≠ 0) :
    ∃ (c : Polynomial Geom) (g : Row 4), c ≠ 0 ∧ g ≠ 0 ∧
      toGen g = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * f ∧
      g.support = f.support ∧ shape g = shape4 f := by
  classical
  have hex (m : f.support) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
      f.coeff m.1 = IsLocalization.mk' GenericField num den := by
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (f.coeff m.1)
    exact ⟨num, den, h.symm⟩
  choose num den hden using hex
  let c : Polynomial Geom := ∏ m : f.support, (den m).1
  have hcne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => nonZeroDivisors.ne_zero (den m).2
  let coeffG (m : f.support) : Polynomial Geom :=
    num m * ∏ n ∈ Finset.univ.erase m, (den n).1
  have hcoeffG (m : f.support) :
      algebraMap (Polynomial Geom) GenericField (coeffG m) =
        algebraMap (Polynomial Geom) GenericField c * f.coeff m.1 := by
    rw [hden m]
    have hc_split : c = (den m).1 * ∏ n ∈ Finset.univ.erase m, (den n).1 :=
      (Finset.mul_prod_erase Finset.univ (fun n => (den n).1) (Finset.mem_univ m)).symm
    have hden_ne : algebraMap (Polynomial Geom) GenericField (den m).1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr
        (nonZeroDivisors.ne_zero (den m).2)
    apply mul_right_cancel₀ hden_ne
    calc algebraMap (Polynomial Geom) GenericField (coeffG m) *
            algebraMap (Polynomial Geom) GenericField (den m).1
        = algebraMap (Polynomial Geom) GenericField (num m) *
            (algebraMap (Polynomial Geom) GenericField (den m).1 *
              algebraMap (Polynomial Geom) GenericField (∏ n ∈ Finset.univ.erase m, (den n).1)) := by
          simp only [coeffG, map_mul]; ring
      _ = algebraMap (Polynomial Geom) GenericField (num m) *
            algebraMap (Polynomial Geom) GenericField c := by rw [← map_mul, ← hc_split]
      _ = algebraMap (Polynomial Geom) GenericField c *
            (algebraMap (Polynomial Geom) GenericField (den m).1 *
              IsLocalization.mk' GenericField (num m) (den m)) := by
          rw [IsLocalization.mk'_spec' GenericField (num m) (den m)]; ring
      _ = _ := by ring
  let g : Row 4 := ∑ m : f.support, MvPolynomial.monomial m.1 (coeffG m)
  have htoGen : toGen g = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * f := by
    ext m
    simp only [g, toGen, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_C_mul]
    by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp only [ite_true]; exact hcoeffG ⟨m, hm⟩
      · intro n _ hne; exact if_neg (fun h => hne (Subtype.ext h))
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
      refine Finset.sum_eq_zero fun n _ => if_neg (fun (h : n.1 = m) => hm (h ▸ n.2))
  have hcG_ne : algebraMap (Polynomial Geom) GenericField c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hcne
  have hgne : g ≠ 0 := by
    intro h0; rw [h0, map_zero] at htoGen
    exact mul_ne_zero (by simpa [MvPolynomial.C_eq_zero] using hcG_ne) hf htoGen.symm
  have hgsupp : g.support = f.support := by
    rw [← support_toGen g, htoGen]
    ext m; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero,
      hcG_ne, false_or]
  have hshape : shape g = shape4 f := by
    have hCne : (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) ≠ 0 := by
      simpa [MvPolynomial.C_eq_zero] using hcG_ne
    have hmul := shape4_mul_eq hCne hf
    have hC0 : shape4 (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) : GenJets) = ⟨0, 0, 0⟩ :=
      Koala6978.Jet4.Subcase2bSound.shape4_C (algebraMap (Polynomial Geom) GenericField c)
    rw [hC0] at hmul; simp only [Nat.zero_add] at hmul
    rw [← shape4_toGen g, htoGen]
    cases h1 : shape4 (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * f)
    cases h2 : shape4 f
    rw [h1, h2] at hmul; simp only at hmul; rcases hmul with ⟨rfl, rfl, rfl⟩; rfl
  exact ⟨c, g, hcne, hgne, htoGen, hgsupp, hshape⟩
section PolyField
variable {kF : Type*} [Field kF]
theorem orderAtPrimeMV_mem_symPow (P : Ideal (MvPolynomial (Fin 4) kF)) [P.IsPrime] (f : MvPolynomial (Fin 4) kF) :
    @MemSymbolicPower 4 kF _ P ‹P.IsPrime› (orderAtPrimeMV P f) f := by
  by_cases hf0 : f = 0
  · subst hf0; simp [orderAtPrimeMV, MemSymbolicPower, Ideal.one_eq_top]
  · exact mem_maxPow_orderAtPrimeMV P hf0
end PolyField
theorem mem_maxPow_orderAtPrimeGen (P : Ideal GenJets) [P.IsPrime] {f : GenJets} (hf : f ≠ 0) :
    algebraMap GenJets (Localization.AtPrime P) f ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ (orderAtPrimeGen P f) :=
  mem_maxPow_orderAtPrimeMV P hf
theorem orderAtPrimeGen_mem_symPow (P : Ideal GenJets) [P.IsPrime] (f : GenJets) :
    @MemSymbolicPower 4 GenericField _ P ‹P.IsPrime› (orderAtPrimeGen P f) f :=
  orderAtPrimeMV_mem_symPow P f
theorem orderAtPrimeGen_le_geo (ZP : Ideal GeoJets) [ZP.IsPrime] (f : GenJets) :
    @orderAtPrimeGen (ZP.comap genToGeo) (Ideal.IsPrime.comap genToGeo) f ≤
      orderAtPrime ZP (genToGeo f) := by
  let P := ZP.comap genToGeo
  letI : P.IsPrime := Ideal.IsPrime.comap genToGeo
  by_cases hf0 : f = 0
  · subst hf0; simp [orderAtPrimeGen, orderAtPrimeMV]
  have hgf0 : genToGeo f ≠ 0 := fun h => hf0 (genToGeo_injective (h.trans (map_zero _).symm))

  have hcomp : ∀ s : P.primeCompl, IsUnit (algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo s.1)) := by
    intro s
    have hsZ : genToGeo s.1 ∉ ZP := s.2
    exact IsLocalization.map_units (Localization.AtPrime ZP) (⟨genToGeo s.1, hsZ⟩ : ZP.primeCompl)
  let ψ : Localization.AtPrime P →+* Localization.AtPrime ZP :=
    IsLocalization.lift (M := P.primeCompl) (g := (algebraMap GeoJets (Localization.AtPrime ZP)).comp genToGeo) hcomp
  have hψ_comp (x : GenJets) : ψ (algebraMap GenJets (Localization.AtPrime P) x) =
      algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo x) :=
    IsLocalization.lift_eq hcomp x
  have hψ_max : ∀ a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P),
      ψ a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime ZP) := by
    intro a ha
    obtain ⟨⟨u, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl a
    have huP : u ∈ P := by
      have h1 := Ideal.mul_mem_right (algebraMap GenJets (Localization.AtPrime P) s.1) _ ha
      rw [IsLocalization.mk'_spec] at h1
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P u).mp h1
    have huZ : genToGeo u ∈ ZP := huP
    have hψ_mul : ψ (IsLocalization.mk' (Localization.AtPrime P) u s) *
        algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo s.1) =
        algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo u) := by
      rw [← hψ_comp s.1, ← map_mul, IsLocalization.mk'_spec, hψ_comp u]
    have huM : algebraMap GeoJets (Localization.AtPrime ZP) (genToGeo u) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime ZP) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime ZP) ZP (genToGeo u)).mpr huZ
    obtain ⟨us, hus⟩ := hcomp s
    have hinv := Ideal.mul_mem_right ((us⁻¹ : (Localization.AtPrime ZP)ˣ) : Localization.AtPrime ZP) _ huM
    rw [← hψ_mul, mul_assoc, ← hus, Units.mul_inv, mul_one] at hinv
    exact hinv
  have hψ_pow : ∀ (v : ℕ) (a : Localization.AtPrime P),
      a ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ v →
      ψ a ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime ZP)) ^ v := by
    intro v
    induction v with
    | zero => intro _ _; simp [Ideal.one_eq_top]
    | succ v ih =>
      intro a ha
      rw [pow_succ] at ha ⊢
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro x hx y hy; rw [map_mul]; exact Ideal.mul_mem_mul (ih x hx) (hψ_max y hy)
      · intro x y hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy
  apply le_orderAtPrime_of_mem_maxPow ZP hgf0
  rw [← hψ_comp f]
  exact hψ_pow _ _ (mem_maxPow_orderAtPrimeGen P hf0)
end OrderAtPrimeGen
section NoncylAndTransfer
theorem clearDenom_genToRow4 {f : GenJets} (hf : f ≠ 0) :
    ∃ (F : Row 4) (c : Polynomial Geom),
      F ≠ 0 ∧ c ≠ 0 ∧
      toGen F = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * f ∧
      F.support = f.support ∧ shape F = shape4 f := by
  classical
  have hex (m : Fin 4 →₀ ℕ) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
      f.coeff m = IsLocalization.mk' GenericField num den := by
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (f.coeff m)
    exact ⟨num, den, h.symm⟩
  choose num den hden using hex
  let c : Polynomial Geom := ∏ m ∈ f.support, (den m).1
  have hcne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => nonZeroDivisors.ne_zero (den m).2
  have hcG : algebraMap (Polynomial Geom) GenericField c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hcne
  let coeffF (m : Fin 4 →₀ ℕ) : Polynomial Geom :=
    if m ∈ f.support then num m * ∏ m' ∈ f.support.erase m, (den m').1 else 0
  have hcoeff_eq (m : Fin 4 →₀ ℕ) :
      algebraMap (Polynomial Geom) GenericField (coeffF m) =
        algebraMap (Polynomial Geom) GenericField c * f.coeff m := by
    by_cases hm : m ∈ f.support
    · dsimp only [coeffF]; rw [if_pos hm, hden m]
      have hc_split : c = (den m).1 * ∏ m' ∈ f.support.erase m, (den m').1 :=
        (Finset.mul_prod_erase f.support (fun m' => (den m').1) hm).symm
      have hden_ne : algebraMap (Polynomial Geom) GenericField (den m).1 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr
          (nonZeroDivisors.ne_zero (den m).2)
      apply mul_right_cancel₀ hden_ne
      calc algebraMap (Polynomial Geom) GenericField (num m * ∏ m' ∈ f.support.erase m, (den m').1) *
            algebraMap (Polynomial Geom) GenericField (den m).1
          = algebraMap (Polynomial Geom) GenericField (num m) *
              (algebraMap (Polynomial Geom) GenericField (den m).1 *
                algebraMap (Polynomial Geom) GenericField (∏ m' ∈ f.support.erase m, (den m').1)) := by
            simp only [map_mul]; ring
        _ = algebraMap (Polynomial Geom) GenericField (num m) * algebraMap (Polynomial Geom) GenericField c := by
            rw [← map_mul, ← hc_split]
        _ = algebraMap (Polynomial Geom) GenericField c *
              (IsLocalization.mk' GenericField (num m) (den m) * algebraMap (Polynomial Geom) GenericField (den m).1) := by
            rw [IsLocalization.mk'_spec]; ring
        _ = algebraMap (Polynomial Geom) GenericField c * IsLocalization.mk' GenericField (num m) (den m) *
              algebraMap (Polynomial Geom) GenericField (den m).1 := by ring
    · dsimp only [coeffF]; rw [if_neg hm, map_zero, MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  let F : Row 4 := ∑ m ∈ f.support, MvPolynomial.monomial m (coeffF m)
  have hF_coeff (m : Fin 4 →₀ ℕ) : F.coeff m = coeffF m := by
    dsimp only [F]; rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne; rw [if_neg hne]
      · intro h; exact (h hm).elim
    · rw [Finset.sum_eq_zero]
      · dsimp only [coeffF]; rw [if_neg hm]
      · intro m' hm'; rw [if_neg (fun (h : m' = m) => hm (h ▸ hm'))]
  have htoGen : toGen F = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * f := by
    ext m
    rw [toGen, MvPolynomial.coeff_map, hF_coeff, hcoeff_eq, MvPolynomial.coeff_C_mul]
  have hsupp : F.support = f.support := by
    ext m
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, hF_coeff]
    constructor
    · intro hne
      have hG : algebraMap (Polynomial Geom) GenericField (coeffF m) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hne
      rw [hcoeff_eq] at hG
      exact right_ne_zero_of_mul hG
    · intro hne hc0
      have hG : algebraMap (Polynomial Geom) GenericField (coeffF m) = 0 := by rw [hc0, map_zero]
      rw [hcoeff_eq] at hG
      exact (mul_ne_zero hcG hne) hG
  have hFne : F ≠ 0 := by
    intro h0; apply hf; apply MvPolynomial.support_eq_empty.mp; rw [← hsupp, h0, MvPolynomial.support_zero]
  have hshape : shape F = shape4 f := by
    change Shape.mk F.totalDegree (indexDegree F) (F.degreeOf 3) =
      Shape.mk f.totalDegree (MvPolynomial.weightedTotalDegree (fun i : Fin 4 => i.val) f) (f.degreeOf 3)
    congr 1
    · simp only [MvPolynomial.totalDegree, hsupp]
    · unfold indexDegree MvPolynomial.weightedTotalDegree
      rw [hsupp]
      refine Finset.sup_congr rfl fun m _ => ?_
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [smul_eq_mul, Fin.sum_univ_four]; ring
    · simp only [MvPolynomial.degreeOf_eq_sup, hsupp]
  exact ⟨F, c, hFne, hcne, htoGen, hsupp, hshape⟩
theorem clearDenom_irred_genToRow4 {f : GenJets} (hf : Irreducible f) :
    ∃ (F : Row 4) (u : GenericField),
      Irreducible F ∧ u ≠ 0 ∧
      toGen F = MvPolynomial.C u * f ∧
      F.support = f.support ∧ shape F = shape4 f := by
  classical
  obtain ⟨F0, c, hF0ne, hcne, htoGen0, hsupp0, _⟩ := clearDenom_genToRow4 hf.ne_zero

  let d : Polynomial Geom := F0.support.gcd F0.coeff
  have hd_dvd (m : Fin 4 →₀ ℕ) : d ∣ F0.coeff m := by
    by_cases hm : m ∈ F0.support
    · exact Finset.gcd_dvd hm
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact dvd_zero d
  have hd_ne : d ≠ 0 := by
    obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hF0ne
    intro h0; exact MvPolynomial.mem_support_iff.mp hm0 (zero_dvd_iff.mp (h0 ▸ hd_dvd m0))
  choose q_m hq_m using hd_dvd
  let F : Row 4 := ∑ m ∈ F0.support, MvPolynomial.monomial m (q_m m)
  have hF_coeff (m : Fin 4 →₀ ℕ) : F.coeff m = if m ∈ F0.support then q_m m else 0 := by
    dsimp only [F]; rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ F0.support
    · rw [if_pos hm, Finset.sum_eq_single m]
      · simp
      · intro m' _ hne; rw [if_neg hne]
      · intro h; exact (h hm).elim
    · rw [if_neg hm]; refine Finset.sum_eq_zero fun m' hm' => ?_
      rw [if_neg (fun (h : m' = m) => hm (h ▸ hm'))]
  have hF0_eq : F0 = MvPolynomial.C d * F := by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul, hF_coeff]
    by_cases hm : m ∈ F0.support
    · rw [if_pos hm]; exact hq_m m
    · rw [if_neg hm, mul_zero]; exact MvPolynomial.notMem_support_iff.mp hm
  have hdG : algebraMap (Polynomial Geom) GenericField d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hd_ne
  have hcG : algebraMap (Polynomial Geom) GenericField c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hcne
  let u : GenericField := (algebraMap (Polynomial Geom) GenericField d)⁻¹ * algebraMap (Polynomial Geom) GenericField c
  have hu0 : u ≠ 0 := mul_ne_zero (inv_ne_zero hdG) hcG
  have htoGenF : toGen F = MvPolynomial.C u * f := by
    have h1 := congrArg toGen hF0_eq
    rw [htoGen0, map_mul, toGen, MvPolynomial.map_C] at h1
    change MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * f =
      MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * toGen F at h1
    calc toGen F = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d)⁻¹ *
              (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * toGen F) := by
            rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hdG, map_one, one_mul]
      _ = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d)⁻¹ *
            (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * f) := by rw [← h1]
      _ = MvPolynomial.C u * f := by rw [← mul_assoc, ← MvPolynomial.C_mul]

  have hprim : ∀ a : Polynomial Geom, (∀ m, a ∣ F.coeff m) → IsUnit a := by
    intro a ha
    have hda : d * a ∣ d := by
      apply Finset.dvd_gcd
      intro m hm
      obtain ⟨k, hk⟩ := ha m
      refine ⟨k, ?_⟩
      have h1 := congrArg (fun U : Row 4 => U.coeff m) hF0_eq
      rw [MvPolynomial.coeff_C_mul, hk] at h1; rw [h1]; ring
    obtain ⟨k, hk⟩ := hda
    have h1 : a * k = 1 := by
      apply mul_left_cancel₀ hd_ne
      calc d * (a * k) = d * a * k := by ring
        _ = d := hk.symm
        _ = d * 1 := (mul_one d).symm
    exact isUnit_iff_exists_inv.mpr ⟨k, h1⟩

  have hconst_of_unit : ∀ A : Row 4, IsUnit (toGen A) → A = MvPolynomial.C (A.coeff 0) := by
    intro A hu
    have hia := MvPolynomial.isUnit_iff.mp hu
    apply MvPolynomial.ext; intro m; by_cases hm : m = 0
    · subst hm; simp
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
      have h0 : (toGen A).coeff m = 0 := (hia.2 m hm).eq_zero
      rw [toGen, MvPolynomial.coeff_map] at h0
      exact IsFractionRing.injective (Polynomial Geom) GenericField (h0.trans (map_zero _).symm)
  have hFirred : Irreducible F := by
    refine ⟨?_, ?_⟩
    · intro hFu
      have hu' : IsUnit (toGen F) := hFu.map toGen
      rw [htoGenF] at hu'
      exact hf.not_isUnit (isUnit_of_mul_isUnit_right hu')
    · intro A B hAB
      have hmul : MvPolynomial.C u * f = toGen A * toGen B := by rw [← htoGenF, hAB, map_mul]
      have hirr_uf : Irreducible (MvPolynomial.C u * f) :=
        (associated_unit_mul_left f (MvPolynomial.C u) ((isUnit_iff_ne_zero.mpr hu0).map MvPolynomial.C)).symm.irreducible hf
      rcases hirr_uf.isUnit_or_isUnit hmul with hAu | hBu
      · left
        have hAeq := hconst_of_unit A hAu
        have ha_dvd : ∀ m, A.coeff 0 ∣ F.coeff m := fun m => by
          conv_rhs => rw [hAB, hAeq, MvPolynomial.coeff_C_mul]
          exact dvd_mul_right _ _
        rw [hAeq]; exact (hprim (A.coeff 0) ha_dvd).map MvPolynomial.C
      · right
        have hBeq := hconst_of_unit B hBu
        have hb_dvd : ∀ m, B.coeff 0 ∣ F.coeff m := fun m => by
          conv_rhs => rw [hAB, hBeq, mul_comm, MvPolynomial.coeff_C_mul]
          exact dvd_mul_right _ _
        rw [hBeq]; exact (hprim (B.coeff 0) hb_dvd).map MvPolynomial.C
  have hsupp : F.support = f.support := by
    ext m; rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
    constructor
    · intro hne
      have h1 : (toGen F).coeff m ≠ 0 := by
        rw [toGen, MvPolynomial.coeff_map]
        exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hne
      rw [htoGenF, MvPolynomial.coeff_C_mul] at h1
      exact right_ne_zero_of_mul h1
    · intro hne h0
      have h1 : (toGen F).coeff m = 0 := by rw [toGen, MvPolynomial.coeff_map, h0, map_zero]
      rw [htoGenF, MvPolynomial.coeff_C_mul] at h1
      exact (mul_ne_zero hu0 hne) h1
  have hshape : shape F = shape4 f := by
    change Shape.mk F.totalDegree (indexDegree F) (F.degreeOf 3) =
      Shape.mk f.totalDegree (MvPolynomial.weightedTotalDegree (fun i : Fin 4 => i.val) f) (f.degreeOf 3)
    congr 1
    · simp only [MvPolynomial.totalDegree, hsupp]
    · unfold indexDegree MvPolynomial.weightedTotalDegree; rw [hsupp]
      refine Finset.sup_congr rfl fun m _ => ?_
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [smul_eq_mul, Fin.sum_univ_four]; ring
    · simp only [MvPolynomial.degreeOf_eq_sup, hsupp]
  exact ⟨F, u, hFirred, hu0, htoGenF, hsupp, hshape⟩
theorem isRelPrime_genToGeo {f₁ f₂ : GenJets} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hrel : IsRelPrime f₁ f₂) :
    IsRelPrime (genToGeo f₁) (genToGeo f₂) :=
  isRelPrime_map_field (kF := GenericField) (KF := GeoField) hf₁ hf₂ hrel
theorem j0_impossible_on_card2_79 {w Γ s} (hm : Koala6979.Part19.Messages6979 w Γ s)
    {ZP : Ideal GeoJets} [ZP.IsPrime]
    (hcard2 : ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ ≠ γ₂ ∧ ZP ≤ markIdeal (extend (s γ₁)) ∧ ZP ≤ markIdeal (extend (s γ₂)))
    {g : GeoJets} (hg0 : g ≠ 0) (hgZ : g ∈ ZP) (hj0 : (shape4 g).j = 0) : False := by
  classical
  obtain ⟨γ₁, hγ₁Γ, γ₂, hγ₂Γ, hne12, hZ₁, hZ₂⟩ := hcard2

  have hm0 : ∀ m ∈ g.support, m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0 := by
    intro m hmg
    have hle : m.weight (fun i : Fin 4 => i.val) ≤ (shape4 g).j :=
      Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.weight (fun i : Fin 4 => i.val)) hmg
    rw [hj0, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hle
    simp only [smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two] at hle
    omega

  let ev1 : GeoJets →+* Polynomial GeoField :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0, 0]
  let lift0 : Polynomial GeoField →+* GeoJets :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  let p : Polynomial GeoField := ev1 g
  have hlift_eq : lift0 p = g := by
    dsimp only [p, ev1, lift0]
    conv_rhs => rw [g.as_sum]
    conv_lhs => rw [g.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hmg => ?_
    obtain ⟨h1, h2, h3⟩ := hm0 m hmg
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      h1, h2, h3, pow_zero, mul_one]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
    simp [h1, h2, h3]
  have hp0 : p ≠ 0 := fun h0 => hg0 (by rw [← hlift_eq, h0, map_zero])

  have hex_r_all : ∀ n : ℕ, ∀ q : Polynomial GeoField, q ≠ 0 → q.natDegree ≤ n → lift0 q ∈ ZP →
      ∃ r : GeoField, (MvPolynomial.X 0 - MvPolynomial.C r : GeoJets) ∈ ZP := by
    intro n
    induction n with
    | zero =>
      intro q hq0 hqdeg hqZ
      have hC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hqdeg
      have hc0 : q.coeff 0 ≠ 0 := fun h0 => hq0 (by rw [hC, h0, map_zero])
      rw [hC, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at hqZ
      exfalso
      exact (Ideal.IsPrime.ne_top ‹ZP.IsPrime›)
        (Ideal.eq_top_of_isUnit_mem ZP hqZ ((isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C))
    | succ n ih =>
      intro q hq0 hqdeg hqZ
      by_cases hle : q.natDegree ≤ n
      · exact ih q hq0 hle hqZ
      have hdeg_pos : 0 < q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q (ne_of_gt hdeg_pos)
      obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq'0 : q' ≠ 0 := fun h0 => hq0 (by rw [hq', h0, mul_zero])
      have hq'_deg : q'.natDegree ≤ n := by
        have h1 : q.natDegree = (Polynomial.X - Polynomial.C r).natDegree + q'.natDegree := by
          rw [hq', Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq'0]
        rw [Polynomial.natDegree_X_sub_C] at h1; omega
      have hmulZ : (MvPolynomial.X 0 - MvPolynomial.C r : GeoJets) * lift0 q' ∈ ZP := by
        have h1 := congrArg lift0 hq'
        rw [map_mul, map_sub] at h1
        have hX : lift0 Polynomial.X = MvPolynomial.X 0 := by simp [lift0]
        have hC' : lift0 (Polynomial.C r) = MvPolynomial.C r := by simp [lift0]
        rw [hX, hC'] at h1; exact h1 ▸ hqZ
      rcases Ideal.IsPrime.mem_or_mem ‹ZP.IsPrime› hmulZ with hrZ | hq'Z
      · exact ⟨r, hrZ⟩
      · exact ih q' hq'0 hq'_deg hq'Z
  obtain ⟨r, hrZ⟩ := hex_r_all p.natDegree p hp0 le_rfl (hlift_eq.symm ▸ hgZ)

  have hev (γ : K) (hZ : ZP ≤ markIdeal (extend (s γ))) :
      K1_13_6.genericCoeffs (extend (s γ)) = r := by
    have hmem : (MvPolynomial.X 0 - MvPolynomial.C r : GeoJets) ∈ markIdeal (extend (s γ)) := hZ hrZ
    have h0 : MvPolynomial.eval (K1_13_6_2.actualPoint (extend (s γ))) (MvPolynomial.X 0 - MvPolynomial.C r) = 0 := hmem
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h0
    simpa [K1_13_6_2.actualPoint, K1_13.jet, Polynomial.hasseDeriv_zero'] using h0
  have heq_gc : K1_13_6.genericCoeffs (extend (s γ₁)) = K1_13_6.genericCoeffs (extend (s γ₂)) :=
    (hev γ₁ hZ₁).trans (hev γ₂ hZ₂).symm
  have hinjC : Function.Injective K1_13_6.genericCoeffs :=
    (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
  exact hne12 (hm.distinct hγ₁Γ hγ₂Γ (Polynomial.map_injective embed embed.injective (hinjC heq_gc)))
theorem partialFlow_mem_of_invariant {F P : Row 4} {ZP : Ideal GeoJets} [ZP.IsPrime]
    (hsepFZ : toGeneric (separant F) ∉ ZP) (hinvF : Invariant F ZP)
    (hPZ : toGeneric P ∈ ZP) (hP3 : P.degreeOf 3 = 0) :
    toGeneric (K1_13_6.partialFlow P) ∈ ZP := by
  have hfn : toGeneric (K1_13_6.flowNumerator F P) ∈ ZP := hinvF P hPZ
  have hsepP : separant P = 0 := by
    change MvPolynomial.pderiv 3 P = 0
    apply MvPolynomial.ext; intro (m : Fin 4 →₀ ℕ)
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
    have h0 : P.coeff (m + Finsupp.single (3 : Fin 4) 1) = 0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro hm
      have hle : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4)) ≤ P.degreeOf 3 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
      have hval : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) (3 : Fin 4)) = m 3 + 1 := by
        simp [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    simp [h0]
  have hfn_eq : K1_13_6.flowNumerator F P = separant F * K1_13_6.partialFlow P := by
    unfold K1_13_6.flowNumerator; rw [hsepP, mul_zero, sub_zero]
  rw [hfn_eq] at hfn
  have hfn_mul : toGeneric (separant F) * toGeneric (K1_13_6.partialFlow P) ∈ ZP := by
    simpa only [toGeneric, map_mul] using hfn
  exact (Ideal.IsPrime.mem_or_mem ‹ZP.IsPrime› hfn_mul).resolve_left hsepFZ
theorem height_ge_three_of_two_linear {KF : Type*} [Field KF]
    (h2K_ne : (2 : KF) ≠ 0) (h6K_ne : (6 : KF) ≠ 0)
    (ZP : Ideal (MvPolynomial (Fin 4) KF)) [ZP.IsPrime]
    (Q1 R1 R2 A : MvPolynomial (Fin 4) KF)
    (hQ1_ne : Q1 ≠ 0) (hQ1_Z : Q1 ∈ ZP)
    (hQ1_2 : Q1.degreeOf 2 = 0) (hQ1_3 : Q1.degreeOf 3 = 0)
    (hA_not : A ∉ ZP) (hA_2 : A.degreeOf 2 = 0) (hA_3 : A.degreeOf 3 = 0)
    (hR1_2 : R1.degreeOf 2 = 0) (hR1_3 : R1.degreeOf 3 = 0) (hR2_3 : R2.degreeOf 3 = 0)
    (hpf1_Z : R1 + MvPolynomial.C (2 : KF) * MvPolynomial.X 2 * A ∈ ZP)
    (hpf2_Z : R2 + MvPolynomial.C (6 : KF) * MvPolynomial.X 3 * A ∈ ZP) :
    (3 : ℕ∞) ≤ ZP.height := by
  classical
  let incl2 : MvPolynomial (Fin 2) KF →ₐ[KF] MvPolynomial (Fin 4) KF :=
    MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 4))
  let Z2 : Ideal (MvPolynomial (Fin 2) KF) := ZP.comap incl2.toRingHom
  haveI : Z2.IsPrime := Ideal.IsPrime.comap incl2.toRingHom
  let A2 := MvPolynomial (Fin 2) KF ⧸ Z2
  haveI : IsDomain A2 := Ideal.Quotient.isDomain Z2
  let K2 := FractionRing A2
  let mk2 : MvPolynomial (Fin 2) KF →+* K2 :=
    (algebraMap A2 K2).comp (Ideal.Quotient.mk Z2)
  let proj2 : MvPolynomial (Fin 4) KF →+* MvPolynomial (Fin 2) KF :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, 0, 0]
  have hincl2_proj2 (U : MvPolynomial (Fin 4) KF) (hU2 : U.degreeOf 2 = 0) (hU3 : U.degreeOf 3 = 0) :
      incl2 (proj2 U) = U := by
    conv_rhs => rw [U.as_sum]
    conv_lhs => rw [U.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm2 : m 2 = 0 := by
      have := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 2) hm
      rw [← MvPolynomial.degreeOf_eq_sup] at this; omega
    have hm3 : m 3 = 0 := by
      have := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
      rw [← MvPolynomial.degreeOf_eq_sup] at this; omega
    dsimp only [proj2, incl2]
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      hm2, hm3, pow_zero, mul_one, map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
    simp [hm2, hm3]
  let a2 : MvPolynomial (Fin 2) KF := proj2 A
  have ha2_eq : incl2 a2 = A := hincl2_proj2 A hA_2 hA_3
  have ha2_not : a2 ∉ Z2 := fun h => hA_not (ha2_eq ▸ h)
  have ha2_K2 : mk2 a2 ≠ 0 := fun h0 => by
    have hq0 : Ideal.Quotient.mk Z2 a2 = 0 :=
      IsFractionRing.injective A2 K2 (h0.trans (map_zero _).symm)
    exact ha2_not (Ideal.Quotient.eq_zero_iff_mem.mp hq0)

  have hmk_C_inj : Function.Injective (mk2.comp MvPolynomial.C) := RingHom.injective _
  have h2_ne : (2 : K2) ≠ 0 := by
    have h1 : (mk2.comp MvPolynomial.C) (2 : KF) = (2 : K2) := map_ofNat _ 2
    rw [← h1]; exact (map_ne_zero_iff _ hmk_C_inj).mpr h2K_ne
  have h6_ne : (6 : K2) ≠ 0 := by
    have h1 : (mk2.comp MvPolynomial.C) (6 : KF) = (6 : K2) := map_ofNat _ 6
    rw [← h1]; exact (map_ne_zero_iff _ hmk_C_inj).mpr h6K_ne
  let r1_2 : MvPolynomial (Fin 2) KF := proj2 R1
  have hr1_eq : incl2 r1_2 = R1 := hincl2_proj2 R1 hR1_2 hR1_3
  let x2 : K2 := -(mk2 r1_2) / ((2 : K2) * mk2 a2)
  let ev_x2 : MvPolynomial (Fin 4) KF →+* K2 :=
    MvPolynomial.eval₂Hom (mk2.comp MvPolynomial.C) ![mk2 (MvPolynomial.X 0), mk2 (MvPolynomial.X 1), x2, 0]
  let x3 : K2 := -(ev_x2 R2) / ((6 : K2) * mk2 a2)
  let φ₁ : MvPolynomial (Fin 4) KF →+* MvPolynomial (Fin 2) K2 :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (mk2.comp MvPolynomial.C))
      ![MvPolynomial.C (mk2 (MvPolynomial.X 0)), MvPolynomial.C (mk2 (MvPolynomial.X 1)),
        MvPolynomial.X 0, MvPolynomial.X 1]
  let φ₂ : MvPolynomial (Fin 4) KF →+* Polynomial K2 :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (mk2.comp MvPolynomial.C))
      ![Polynomial.C (mk2 (MvPolynomial.X 0)), Polynomial.C (mk2 (MvPolynomial.X 1)),
        Polynomial.C x2, Polynomial.X]
  let φ₃ : MvPolynomial (Fin 4) KF →+* K2 :=
    MvPolynomial.eval₂Hom (mk2.comp MvPolynomial.C)
      ![mk2 (MvPolynomial.X 0), mk2 (MvPolynomial.X 1), x2, x3]
  let P1 := RingHom.ker φ₁
  let P2 := RingHom.ker φ₂
  let P3 := RingHom.ker φ₃
  have hP1 : P1.IsPrime := RingHom.ker_isPrime φ₁
  have hP2 : P2.IsPrime := RingHom.ker_isPrime φ₂
  have hP3 : P3.IsPrime := RingHom.ker_isPrime φ₃
  have hφ₁_incl2 (u : MvPolynomial (Fin 2) KF) : φ₁ (incl2 u) = MvPolynomial.C (mk2 u) := by
    induction u using MvPolynomial.induction_on with
    | C a => simp [φ₁, incl2]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a j iha =>
      simp only [map_mul, iha, incl2, MvPolynomial.rename_X, φ₁, MvPolynomial.eval₂Hom_X']
      fin_cases j <;> simp [map_mul]
  have hφ₂_incl2 (u : MvPolynomial (Fin 2) KF) : φ₂ (incl2 u) = Polynomial.C (mk2 u) := by
    induction u using MvPolynomial.induction_on with
    | C a => simp [φ₂, incl2]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a j iha =>
      simp only [map_mul, iha, incl2, MvPolynomial.rename_X, φ₂, MvPolynomial.eval₂Hom_X']
      fin_cases j <;> simp [map_mul]
  have hφ₃_incl2 (u : MvPolynomial (Fin 2) KF) : φ₃ (incl2 u) = mk2 u := by
    induction u using MvPolynomial.induction_on with
    | C a => simp [φ₃, incl2]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a j iha =>
      simp only [map_mul, iha, incl2, MvPolynomial.rename_X, φ₃, MvPolynomial.eval₂Hom_X']
      fin_cases j <;> simp [map_mul]
  have h12 : P1 ≤ P2 := by
    let ψ12 : MvPolynomial (Fin 2) K2 →+* Polynomial K2 :=
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x2, Polynomial.X]
    have hcomp : ψ12.comp φ₁ = φ₂ := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [ψ12, φ₁, φ₂]
      · intro j; fin_cases j <;> simp [ψ12, φ₁, φ₂]
    intro u hu; rw [RingHom.mem_ker, ← hcomp, RingHom.comp_apply, RingHom.mem_ker.mp hu, map_zero]
  have h23 : P2 ≤ P3 := by
    let ψ23 : Polynomial K2 →+* K2 := Polynomial.evalRingHom x3
    have hcomp : ψ23.comp φ₂ = φ₃ := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [ψ23, φ₂, φ₃]
      · intro j; fin_cases j <;> simp [ψ23, φ₂, φ₃]
    intro u hu; rw [RingHom.mem_ker, ← hcomp, RingHom.comp_apply, RingHom.mem_ker.mp hu, map_zero]
  have h0_lt_1 : (⊥ : Ideal (MvPolynomial (Fin 4) KF)) < P1 := by
    refine bot_lt_iff_ne_bot.mpr fun hbot => ?_
    have hq2_eq : incl2 (proj2 Q1) = Q1 := hincl2_proj2 Q1 hQ1_2 hQ1_3
    have hq_P1 : Q1 ∈ P1 := by
      rw [RingHom.mem_ker, ← hq2_eq, hφ₁_incl2]
      have hmemZ2 : proj2 Q1 ∈ Z2 := by change incl2 (proj2 Q1) ∈ ZP; rwa [hq2_eq]
      have h0 : mk2 (proj2 Q1) = 0 := by
        dsimp only [mk2]; rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hmemZ2, map_zero]
      rw [h0, map_zero]
    rw [hbot, Ideal.mem_bot] at hq_P1
    exact hQ1_ne hq_P1
  have hpf1_φ₁_ne : φ₁ (R1 + MvPolynomial.C (2 : KF) * MvPolynomial.X 2 * A) ≠ 0 := by
    rw [map_add, map_mul, map_mul, ← hr1_eq, ← ha2_eq, hφ₁_incl2, hφ₁_incl2]
    have h2c : φ₁ (MvPolynomial.C (2 : KF)) = MvPolynomial.C (2 : K2) := by dsimp only [φ₁]; rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply, map_ofNat, map_ofNat]
    have hX2 : φ₁ (MvPolynomial.X 2) = MvPolynomial.X 0 := by simp [φ₁]
    rw [h2c, hX2]
    intro h0
    have hc := congrArg (fun U : MvPolynomial (Fin 2) K2 => U.coeff (Finsupp.single 0 1)) h0
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_zero] at hc
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h; have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h; simp at this
    rw [if_neg hne0, zero_add] at hc
    have hmul : (MvPolynomial.C (2 : K2) * MvPolynomial.X 0 * MvPolynomial.C (mk2 a2) : MvPolynomial (Fin 2) K2).coeff (Finsupp.single 0 1) =
        (2 : K2) * mk2 a2 := by
      rw [mul_comm (MvPolynomial.C (2 : K2) * MvPolynomial.X 0), ← mul_assoc, ← MvPolynomial.C_mul,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', ite_eq_left rfl, mul_one, mul_comm]
    rw [hmul] at hc
    exact (mul_ne_zero h2_ne ha2_K2) hc
  have hpf1_P2 : R1 + MvPolynomial.C (2 : KF) * MvPolynomial.X 2 * A ∈ P2 := by
    rw [RingHom.mem_ker, map_add, map_mul, map_mul, ← hr1_eq, ← ha2_eq, hφ₂_incl2, hφ₂_incl2]
    have h2c : φ₂ (MvPolynomial.C (2 : KF)) = Polynomial.C (2 : K2) := by dsimp only [φ₂]; rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply, map_ofNat, map_ofNat]
    have hX2 : φ₂ (MvPolynomial.X 2) = Polynomial.C x2 := by simp [φ₂]
    rw [h2c, hX2, ← map_mul, ← map_mul, ← map_add]
    have hx2_eq : mk2 r1_2 + (2 : K2) * x2 * mk2 a2 = 0 := by
      dsimp only [x2]; field_simp [h2_ne, ha2_K2]; ring
    rw [hx2_eq, map_zero]
  have h1_lt_2 : P1 < P2 := lt_of_le_of_ne h12 fun heq => hpf1_φ₁_ne (RingHom.mem_ker.mp (show _ ∈ P1 from heq ▸ hpf1_P2))
  have hR2_ev : φ₂ R2 = Polynomial.C (ev_x2 R2) := by
    conv_lhs => rw [R2.as_sum, map_sum]
    conv_rhs => rw [R2.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm3 : m 3 = 0 := by
      have := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
      rw [← MvPolynomial.degreeOf_eq_sup] at this; omega
    dsimp only [φ₂, ev_x2]
    rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => by simp),
      Fin.prod_univ_four, Fin.prod_univ_four]
    simp [hm3]
  have hpf2_φ₂_ne : φ₂ (R2 + MvPolynomial.C (6 : KF) * MvPolynomial.X 3 * A) ≠ 0 := by
    rw [map_add, map_mul, map_mul, hR2_ev, ← ha2_eq, hφ₂_incl2]
    have h6c : φ₂ (MvPolynomial.C (6 : KF)) = Polynomial.C (6 : K2) := by dsimp only [φ₂]; rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply, map_ofNat, map_ofNat]
    have hX3 : φ₂ (MvPolynomial.X 3) = Polynomial.X := by simp [φ₂]
    rw [h6c, hX3]
    intro h0
    have hc := congrArg (fun U : Polynomial K2 => U.coeff 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_zero, one_ne_zero, ite_false, zero_add] at hc
    have hmul : (Polynomial.C (6 : K2) * Polynomial.X * Polynomial.C (mk2 a2)).coeff 1 = (6 : K2) * mk2 a2 := by
      rw [mul_comm (Polynomial.C (6 : K2) * Polynomial.X), ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, mul_comm]
    rw [hmul] at hc
    exact (mul_ne_zero h6_ne ha2_K2) hc
  have hpf2_P3 : R2 + MvPolynomial.C (6 : KF) * MvPolynomial.X 3 * A ∈ P3 := by
    rw [RingHom.mem_ker, map_add, map_mul, map_mul, ← ha2_eq, hφ₃_incl2]
    have hR2_eq3 : φ₃ R2 = ev_x2 R2 := by
      have h1 : (Polynomial.evalRingHom x3) (φ₂ R2) = φ₃ R2 := by
        have hcomp : (Polynomial.evalRingHom x3).comp φ₂ = φ₃ := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [φ₂, φ₃]
          · intro j; fin_cases j <;> simp [φ₂, φ₃]
        rw [← hcomp]; rfl
      rw [← h1, hR2_ev]; simp
    have h6c : φ₃ (MvPolynomial.C (6 : KF)) = (6 : K2) := by dsimp only [φ₃]; rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, map_ofNat, map_ofNat]
    have hX3 : φ₃ (MvPolynomial.X 3) = x3 := by simp [φ₃]
    rw [hR2_eq3, h6c, hX3]
    dsimp only [x3]; field_simp [h6_ne, ha2_K2]; ring
  have h2_lt_3 : P2 < P3 := lt_of_le_of_ne h23 fun heq => hpf2_φ₂_ne (RingHom.mem_ker.mp (show _ ∈ P2 from heq ▸ hpf2_P3))
  have hP3_le_ZP : P3 ≤ ZP := by
    intro U hU
    let A6 : MvPolynomial (Fin 4) KF := MvPolynomial.C (6 : KF) * A
    have hA6_not : A6 ∉ ZP := by
      intro hm
      have h6not : (MvPolynomial.C (6 : KF) : MvPolynomial (Fin 4) KF) ∉ ZP := fun h =>
        (Ideal.IsPrime.ne_top ‹ZP.IsPrime›) (Ideal.eq_top_of_isUnit_mem ZP h ((isUnit_iff_ne_zero.mpr h6K_ne).map MvPolynomial.C))
      exact hA_not ((Ideal.IsPrime.mem_or_mem ‹ZP.IsPrime› hm).resolve_left h6not)
    let I_both : Ideal (MvPolynomial (Fin 4) KF) := ZP ⊓ P3
    have hrel3 : A6 * MvPolynomial.X 3 + R2 ∈ I_both := by
      have hid : A6 * MvPolynomial.X 3 + R2 = R2 + MvPolynomial.C (6 : KF) * MvPolynomial.X 3 * A := by
        dsimp only [A6]; ring
      rw [hid]; exact ⟨hpf2_Z, hpf2_P3⟩
    have helim3 : ∀ k : ℕ, ∀ W : MvPolynomial (Fin 4) KF, W.degreeOf 3 ≤ k →
        ∃ V : MvPolynomial (Fin 4) KF, V.degreeOf 3 = 0 ∧ A6 ^ k * W - V ∈ I_both := by
      intro k
      induction k with
      | zero => intro W hW; exact ⟨W, Nat.eq_zero_of_le_zero hW, by simp⟩
      | succ k ihk =>
        intro W hW
        let W_lo : MvPolynomial (Fin 4) KF := ∑ m ∈ W.support.filter (fun m => m 3 = 0), MvPolynomial.monomial m (W.coeff m)
        let W_hi : MvPolynomial (Fin 4) KF := ∑ m ∈ W.support.filter (fun m => 1 ≤ m 3),
          MvPolynomial.monomial (m - Finsupp.single 3 1) (W.coeff m)
        have hW_split : W = W_lo + MvPolynomial.X 3 * W_hi := by
          dsimp only [W_lo, W_hi]
          conv_lhs => rw [W.as_sum]; rw [← Finset.sum_filter_add_sum_filter_not W.support (fun m => m 3 = 0)]
          congr 1
          rw [Finset.mul_sum]
          have hfilt : W.support.filter (fun m => ¬ m 3 = 0) = W.support.filter (fun m => 1 ≤ m 3) := by
            ext m; simp only [Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
          rw [hfilt]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm3 : 1 ≤ m 3 := (Finset.mem_filter.mp hm).2
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          apply congrArg (fun d => MvPolynomial.monomial d (W.coeff m))
          ext (i : Fin 4); by_cases hi : i = 3
          · subst hi; simp; omega
          · simp [Finsupp.single_eq_of_ne hi]
        have hWlo_deg : W_lo.degreeOf 3 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => Nat.le_of_eq ?_)
          obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
          have h1 : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
          subst h1; exact (Finset.mem_filter.mp hu).2
        have hWhi_deg : W_hi.degreeOf 3 ≤ k := by
          rw [MvPolynomial.degreeOf_eq_sup]
          refine Finset.sup_le fun m hm => ?_
          obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
          have h1 : m = u - Finsupp.single 3 1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
          have huW := (Finset.mem_filter.mp hu).1
          have hu3 : u 3 ≤ k + 1 := (Finset.le_sup (f := fun v : Fin 4 →₀ ℕ => v 3) huW).trans
            (by rwa [← MvPolynomial.degreeOf_eq_sup])
          rw [h1]; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        let W' : MvPolynomial (Fin 4) KF := A6 * W_lo - R2 * W_hi
        have hA6_3 : A6.degreeOf 3 = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans (by rw [MvPolynomial.degreeOf_C, hA_3]))
        have hW'_deg : W'.degreeOf 3 ≤ k := by
          refine (MvPolynomial.degreeOf_sub_le 3 _ _).trans (max_le ?_ ?_)
          · exact (MvPolynomial.degreeOf_mul_le 3 _ _).trans (by omega)
          · exact (MvPolynomial.degreeOf_mul_le 3 _ _).trans (by omega)
        obtain ⟨V, hVdeg, hVZ⟩ := ihk W' hW'_deg
        refine ⟨V, hVdeg, ?_⟩
        have hstep : A6 * W - W' ∈ I_both := by
          have hid : A6 * W - W' = (A6 * MvPolynomial.X 3 + R2) * W_hi := by
            rw [hW_split]; dsimp only [W']; ring
          rw [hid]; exact I_both.mul_mem_right _ hrel3
        have htot : A6 ^ (k + 1) * W - V = A6 ^ k * (A6 * W - W') + (A6 ^ k * W' - V) := by ring
        rw [htot]; exact I_both.add_mem (I_both.mul_mem_left _ hstep) hVZ
    obtain ⟨V3, hV3deg, hV3Z⟩ := helim3 (U.degreeOf 3) U le_rfl
    let A2' : MvPolynomial (Fin 4) KF := MvPolynomial.C (2 : KF) * A
    have hA2_not : A2' ∉ ZP := by
      intro hm
      have h2not : (MvPolynomial.C (2 : KF) : MvPolynomial (Fin 4) KF) ∉ ZP := fun h =>
        (Ideal.IsPrime.ne_top ‹ZP.IsPrime›) (Ideal.eq_top_of_isUnit_mem ZP h ((isUnit_iff_ne_zero.mpr h2K_ne).map MvPolynomial.C))
      exact hA_not ((Ideal.IsPrime.mem_or_mem ‹ZP.IsPrime› hm).resolve_left h2not)
    have hrel2 : A2' * MvPolynomial.X 2 + R1 ∈ I_both := by
      have hid : A2' * MvPolynomial.X 2 + R1 = R1 + MvPolynomial.C (2 : KF) * MvPolynomial.X 2 * A := by
        dsimp only [A2']; ring
      rw [hid]; exact ⟨hpf1_Z, h23 hpf1_P2⟩
    have helim2 : ∀ k : ℕ, ∀ W : MvPolynomial (Fin 4) KF, W.degreeOf 3 = 0 → W.degreeOf 2 ≤ k →
        ∃ V : MvPolynomial (Fin 4) KF, V.degreeOf 3 = 0 ∧ V.degreeOf 2 = 0 ∧ A2' ^ k * W - V ∈ I_both := by
      intro k
      induction k with
      | zero => intro W hW3 hW2; exact ⟨W, hW3, Nat.eq_zero_of_le_zero hW2, by simp⟩
      | succ k ihk =>
        intro W hW3 hW2
        let W_lo : MvPolynomial (Fin 4) KF := ∑ m ∈ W.support.filter (fun m => m 2 = 0), MvPolynomial.monomial m (W.coeff m)
        let W_hi : MvPolynomial (Fin 4) KF := ∑ m ∈ W.support.filter (fun m => 1 ≤ m 2),
          MvPolynomial.monomial (m - Finsupp.single 2 1) (W.coeff m)
        have hW_split : W = W_lo + MvPolynomial.X 2 * W_hi := by
          dsimp only [W_lo, W_hi]
          conv_lhs => rw [W.as_sum]; rw [← Finset.sum_filter_add_sum_filter_not W.support (fun m => m 2 = 0)]
          congr 1
          rw [Finset.mul_sum]
          have hfilt : W.support.filter (fun m => ¬ m 2 = 0) = W.support.filter (fun m => 1 ≤ m 2) := by
            ext m; simp only [Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
          rw [hfilt]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm2 : 1 ≤ m 2 := (Finset.mem_filter.mp hm).2
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          apply congrArg (fun d => MvPolynomial.monomial d (W.coeff m))
          ext (i : Fin 4); by_cases hi : i = 2
          · subst hi; simp; omega
          · simp [Finsupp.single_eq_of_ne hi]
        have hWlo_deg2 : W_lo.degreeOf 2 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => Nat.le_of_eq ?_)
          obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
          have h1 : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
          subst h1; exact (Finset.mem_filter.mp hu).2
        have hWlo_deg3 : W_lo.degreeOf 3 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => Nat.le_of_eq ?_)
          obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
          have h1 : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
          have huW := (Finset.mem_filter.mp hu).1
          have hle := Finset.le_sup (f := fun v : Fin 4 →₀ ℕ => v 3) huW
          rw [← MvPolynomial.degreeOf_eq_sup, hW3] at hle; rw [h1]; omega
        have hWhi_deg2 : W_hi.degreeOf 2 ≤ k := by
          rw [MvPolynomial.degreeOf_eq_sup]
          refine Finset.sup_le fun m hm => ?_
          obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
          have h1 : m = u - Finsupp.single 2 1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
          have huW := (Finset.mem_filter.mp hu).1
          have hu2 : u 2 ≤ k + 1 := (Finset.le_sup (f := fun v : Fin 4 →₀ ℕ => v 2) huW).trans
            (by rwa [← MvPolynomial.degreeOf_eq_sup])
          rw [h1]; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        have hWhi_deg3 : W_hi.degreeOf 3 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => Nat.le_of_eq ?_)
          obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
          have h1 : m = u - Finsupp.single 2 1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
          have huW := (Finset.mem_filter.mp hu).1
          have hle := Finset.le_sup (f := fun v : Fin 4 →₀ ℕ => v 3) huW
          rw [← MvPolynomial.degreeOf_eq_sup, hW3] at hle; rw [h1]; simp [Finsupp.tsub_apply]; omega
        let W' : MvPolynomial (Fin 4) KF := A2' * W_lo - R1 * W_hi
        have hA2_2 : A2'.degreeOf 2 = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 2 _ _).trans (by rw [MvPolynomial.degreeOf_C, hA_2]))
        have hA2_3 : A2'.degreeOf 3 = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans (by rw [MvPolynomial.degreeOf_C, hA_3]))
        have hW'_deg3 : W'.degreeOf 3 = 0 := by
          refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sub_le 3 _ _).trans (max_le ?_ ?_))
          · exact (MvPolynomial.degreeOf_mul_le 3 _ _).trans (by omega)
          · exact (MvPolynomial.degreeOf_mul_le 3 _ _).trans (by omega)
        have hW'_deg2 : W'.degreeOf 2 ≤ k := by
          refine (MvPolynomial.degreeOf_sub_le 2 _ _).trans (max_le ?_ ?_)
          · exact (MvPolynomial.degreeOf_mul_le 2 _ _).trans (by omega)
          · exact (MvPolynomial.degreeOf_mul_le 2 _ _).trans (by omega)
        obtain ⟨V, hV3, hV2, hVZ⟩ := ihk W' hW'_deg3 hW'_deg2
        refine ⟨V, hV3, hV2, ?_⟩
        have hstep : A2' * W - W' ∈ I_both := by
          have hid : A2' * W - W' = (A2' * MvPolynomial.X 2 + R1) * W_hi := by
            rw [hW_split]; dsimp only [W']; ring
          rw [hid]; exact I_both.mul_mem_right _ hrel2
        have htot : A2' ^ (k + 1) * W - V = A2' ^ k * (A2' * W - W') + (A2' ^ k * W' - V) := by ring
        rw [htot]; exact I_both.add_mem (I_both.mul_mem_left _ hstep) hVZ
    obtain ⟨V2, hV2_3, hV2_2, hV2Z⟩ := helim2 (V3.degreeOf 2) V3 hV3deg le_rfl
    have hcomb : A2' ^ (V3.degreeOf 2) * A6 ^ (U.degreeOf 3) * U - V2 ∈ I_both := by
      have hid : A2' ^ (V3.degreeOf 2) * A6 ^ (U.degreeOf 3) * U - V2 =
          A2' ^ (V3.degreeOf 2) * (A6 ^ (U.degreeOf 3) * U - V3) + (A2' ^ (V3.degreeOf 2) * V3 - V2) := by ring
      rw [hid]; exact I_both.add_mem (I_both.mul_mem_left _ hV3Z) hV2Z
    have hV2_P3 : V2 ∈ P3 := by
      have h1 : A2' ^ (V3.degreeOf 2) * A6 ^ (U.degreeOf 3) * U ∈ P3 := P3.mul_mem_left _ hU
      have h2 : A2' ^ (V3.degreeOf 2) * A6 ^ (U.degreeOf 3) * U -
          (A2' ^ (V3.degreeOf 2) * A6 ^ (U.degreeOf 3) * U - V2) ∈ P3 := P3.sub_mem h1 hcomb.2
      simpa using h2
    have hV2_eq : incl2 (proj2 V2) = V2 := hincl2_proj2 V2 hV2_2 hV2_3
    have hV2_Z2 : proj2 V2 ∈ Z2 := by
      have h0 : mk2 (proj2 V2) = 0 := by rw [← hφ₃_incl2, hV2_eq]; exact RingHom.mem_ker.mp hV2_P3
      have hq0 : Ideal.Quotient.mk Z2 (proj2 V2) = 0 :=
        IsFractionRing.injective A2 K2 (h0.trans (map_zero _).symm)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq0
    have hV2_ZP : V2 ∈ ZP := hV2_eq ▸ hV2_Z2
    have hmul_ZP : A2' ^ (V3.degreeOf 2) * A6 ^ (U.degreeOf 3) * U ∈ ZP := by
      have h1 := ZP.add_mem hcomb.1 hV2_ZP
      simpa using h1
    have hA2p_not' : A2' ^ (V3.degreeOf 2) ∉ ZP := fun hm => hA2_not (‹ZP.IsPrime›.mem_of_pow_mem _ hm)
    have hA6p_not' : A6 ^ (U.degreeOf 3) ∉ ZP := fun hm => hA6_not (‹ZP.IsPrime›.mem_of_pow_mem _ hm)
    have hmul_not : A2' ^ (V3.degreeOf 2) * A6 ^ (U.degreeOf 3) ∉ ZP := fun hm =>
      (Ideal.IsPrime.mem_or_mem ‹ZP.IsPrime› hm).elim hA2p_not' hA6p_not'
    exact (Ideal.IsPrime.mem_or_mem ‹ZP.IsPrime› hmul_ZP).resolve_left hmul_not
  let chain : LTSeries (PrimeSpectrum (MvPolynomial (Fin 4) KF)) :=
    { length := 3
      toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨P1, hP1⟩, ⟨P2, hP2⟩, ⟨P3, hP3⟩]
      step := fun i => by fin_cases i <;> assumption }
  rw [PrimeSpectrum.height_eq_orderHeight ⟨ZP, inferInstance⟩]
  exact Order.length_le_height (p := chain) (x := (⟨ZP, inferInstance⟩ : PrimeSpectrum (MvPolynomial (Fin 4) KF))) hP3_le_ZP
theorem row2_impossible_on_invariant_79 {w Γ s} (hm : Koala6979.Part19.Messages6979 w Γ s)
    {F : Row 4} {ZP : Ideal GeoJets} [ZP.IsPrime]
    (hZht : ZP.height = 2) (hFZ : toGeneric F ∈ ZP) (hsepFZ : toGeneric (separant F) ∉ ZP)
    (hinvF : Invariant F ZP)
    (hcard2 : ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ ≠ γ₂ ∧ ZP ≤ markIdeal (extend (s γ₁)) ∧ ZP ≤ markIdeal (extend (s γ₂)))
    {f : GenJets} (hf0 : f ≠ 0) (hfP : f ∈ ZP.comap genToGeo)
    (hdeg2 : f.degreeOf 2 = 0) (hdeg3 : f.degreeOf 3 = 0) (hdeg1p : f.degreeOf 1 < K1.p) : False := by
  classical

  have hmain : ∀ d : ℕ, d < K1.p → ∀ f : GenJets, f ≠ 0 → f ∈ ZP.comap genToGeo →
      f.degreeOf 2 = 0 → f.degreeOf 3 = 0 → f.degreeOf 1 ≤ d → False := by
    intro d
    induction d with
    | zero =>
      intro _ f hf0 hfP h2 h3 h1
      have hj0 : (shape4 (genToGeo f)).j = 0 := by
        unfold shape4 MvPolynomial.weightedTotalDegree
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => Nat.le_of_eq ?_)
        have hm' : m ∈ f.support := MvPolynomial.support_map_subset _ _ hm
        have hm1 : m 1 = 0 := by
          have := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 1) hm'
          rw [← MvPolynomial.degreeOf_eq_sup] at this; omega
        have hm2 : m 2 = 0 := by
          have := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 2) hm'
          rw [← MvPolynomial.degreeOf_eq_sup] at this; omega
        have hm3 : m 3 = 0 := by
          have := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm'
          rw [← MvPolynomial.degreeOf_eq_sup] at this; omega
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four]
        simp [hm1, hm2, hm3]
      have hgf0 : genToGeo f ≠ 0 := fun h0 => hf0 (genToGeo_injective (h0.trans (map_zero _).symm))
      exact j0_impossible_on_card2_79 hm hcard2 hgf0 hfP hj0
    | succ d ih =>
      intro hdp f hf0 hfP h2 h3 h1
      by_cases hle : f.degreeOf 1 ≤ d
      · exact ih (by omega) f hf0 hfP h2 h3 hle
      have hdeg1_eq : f.degreeOf 1 = d + 1 := by omega

      have hder_ne : MvPolynomial.pderiv (1 : Fin 4) f ≠ 0 := by
        obtain ⟨m, hm, hm1⟩ : ∃ m ∈ f.support, m 1 = d + 1 := by
          have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf0
          obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support (fun u : Fin 4 →₀ ℕ => u 1) hne
          refine ⟨m, hm, ?_⟩
          have hsup : f.degreeOf 1 = m 1 := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact le_antisymm (Finset.sup_le fun u hu => hmax u hu)
              (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 1) hm)
          omega
        intro h0
        have hc := congrArg (fun U : GenJets => U.coeff (m - Finsupp.single (1 : Fin 4) 1)) h0
        rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hc
        have hadd : m - Finsupp.single (1 : Fin 4) 1 + Finsupp.single (1 : Fin 4) 1 = m := by
          ext i; by_cases hi : i = 1
          · subst hi; simp [hm1]
          · simp [Finsupp.single_eq_of_ne hi]
        rw [hadd] at hc
        have hm1_ne : (((((m - Finsupp.single (1 : Fin 4) 1 : Fin 4 →₀ ℕ) 1) + 1 : ℕ) : GenericField)) ≠ 0 := by
          have hval : ((m - Finsupp.single (1 : Fin 4) 1 : Fin 4 →₀ ℕ) 1) + 1 = d + 1 := by simp [hm1]
          rw [hval]
          have h1 : algebraMap (Polynomial Geom) GenericField (Polynomial.C ((d + 1 : ℕ) : Geom)) = ((d + 1 : ℕ) : GenericField) := by
            simp
          rw [← h1]
          refine (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr ?_
          refine Polynomial.C_ne_zero.mpr fun hz => ?_
          have hdvd := (CharP.cast_eq_zero_iff Geom K1.p (d + 1)).mp hz
          have hle' := Nat.le_of_dvd (Nat.succ_pos d) hdvd
          omega
        exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hm1_ne) hc
      have hder_not : MvPolynomial.pderiv (1 : Fin 4) f ∉ ZP.comap genToGeo := by
        intro hmem
        have hder2 : (MvPolynomial.pderiv (1 : Fin 4) f).degreeOf 2 = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans h2.le)
        have hder3 : (MvPolynomial.pderiv (1 : Fin 4) f).degreeOf 3 = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans h3.le)
        have hder1 : (MvPolynomial.pderiv (1 : Fin 4) f).degreeOf 1 ≤ d := by
          have := MvPolynomial.degreeOf_pderiv_le_sub_one (1 : Fin 4) f; omega
        exact ih (by omega) _ hder_ne hmem hder2 hder3 hder1

      obtain ⟨q, c, hqne, hcne, htoGen_q, hsupp_q, _⟩ := clearDenom_genToRow4 hf0
      have hq2 : q.degreeOf 2 = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup, hsupp_q, ← MvPolynomial.degreeOf_eq_sup]; exact h2
      have hq3 : q.degreeOf 3 = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup, hsupp_q, ← MvPolynomial.degreeOf_eq_sup]; exact h3
      have hqZ : toGeneric q ∈ ZP := by
        have h1 : toGeneric q = genToGeo (toGen q) := (MvPolynomial.map_map _ _ q).symm
        rw [h1, htoGen_q, map_mul]
        exact ZP.mul_mem_left _ hfP
      have hderq_not : toGeneric (MvPolynomial.pderiv (1 : Fin 4) q) ∉ ZP := by
        intro hmem
        have h1 : toGeneric (MvPolynomial.pderiv (1 : Fin 4) q) = genToGeo (toGen (MvPolynomial.pderiv (1 : Fin 4) q)) := (MvPolynomial.map_map _ _ _).symm
        have h2' : toGen (MvPolynomial.pderiv (1 : Fin 4) q) =
            MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * MvPolynomial.pderiv (1 : Fin 4) f := by
          change MvPolynomial.map _ (MvPolynomial.pderiv 1 q) = _
          rw [← MvPolynomial.pderiv_map]
          change MvPolynomial.pderiv 1 (toGen q) = _
          rw [htoGen_q, Derivation.leibniz, MvPolynomial.pderiv_C]; simp [smul_eq_mul]
        rw [h1, h2', map_mul] at hmem; simp only [genToGeo, MvPolynomial.map_C] at hmem
        have hc_ne : (algebraMap GenericField GeoField) ((algebraMap (Polynomial Geom) GenericField) c) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap GenericField GeoField).injective).mpr
            ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hcne)
        have hc_not : (MvPolynomial.C ((algebraMap GenericField GeoField) ((algebraMap (Polynomial Geom) GenericField) c)) : GeoJets) ∉ ZP :=
          fun hm => (Ideal.IsPrime.ne_top ‹ZP.IsPrime›)
            (Ideal.eq_top_of_isUnit_mem ZP hm ((isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C))
        exact hder_not ((Ideal.IsPrime.mem_or_mem ‹ZP.IsPrime› hmem).resolve_left hc_not)

      have hpderiv_zero_of_deg {U : Row 4} {i : Fin 4} (hi : U.degreeOf i = 0) : MvPolynomial.pderiv i U = 0 := by
        apply MvPolynomial.ext; intro (m : Fin 4 →₀ ℕ); rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
        have h0 : U.coeff (m + Finsupp.single i 1) = 0 := by
          apply MvPolynomial.notMem_support_iff.mp; intro hm
          have hle : ((m + Finsupp.single i 1 : Fin 4 →₀ ℕ) i) ≤ U.degreeOf i := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u i) hm
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, hi] at hle; omega
        simp [h0]
      have hcoeffDeriv_deg {U : Row 4} {i : Fin 4} (hi : U.degreeOf i = 0) :
          (K1_13_6.coefficientDerivative U).degreeOf i = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => Nat.le_of_eq ?_)
        have hmu : m ∈ U.support := by
          unfold K1_13_6.coefficientDerivative at hm
          obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
          exact (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)) ▸ hu
        have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u i) hmu
        rw [← MvPolynomial.degreeOf_eq_sup] at hle; omega
      let R1 : Row 4 := K1_13_6.coefficientDerivative q +
        MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X 1 * MvPolynomial.pderiv 0 q
      have hpf1_eq : K1_13_6.partialFlow q =
          R1 + MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.X 2 * MvPolynomial.pderiv 1 q := by
        conv_lhs => unfold K1_13_6.partialFlow
        rw [Fin.sum_univ_three]
        have hcast2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
        have hpd2 : MvPolynomial.pderiv 2 q = 0 := hpderiv_zero_of_deg hq2
        simp only [hcast2, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.castSucc_zero, Fin.castSucc_one,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hpd2, mul_zero, add_zero,
          Nat.zero_add, Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat]
        dsimp only [R1]; rw [← add_assoc]
      have hR1_deg2 : R1.degreeOf 2 = 0 := by
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le 2 _ _).trans (max_le (hcoeffDeriv_deg hq2).le ?_))
        refine (MvPolynomial.degreeOf_mul_le 2 _ _).trans ?_
        have h1 : (MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X (1 : Fin 4) : Row 4).degreeOf 2 = 0 := by
          refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 2 _ _).trans ?_)
          rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide
        have h2' : (MvPolynomial.pderiv (0 : Fin 4) q).degreeOf 2 = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hq2.le)
        omega
      have hR1_deg3 : R1.degreeOf 3 = 0 := by
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le (hcoeffDeriv_deg hq3).le ?_))
        refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
        have h1 : (MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X (1 : Fin 4) : Row 4).degreeOf 3 = 0 := by
          refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_)
          rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide
        have h2' : (MvPolynomial.pderiv (0 : Fin 4) q).degreeOf 3 = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hq3.le)
        omega
      have hpf1_deg3 : (K1_13_6.partialFlow q).degreeOf 3 = 0 := by
        rw [hpf1_eq]
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le hR1_deg3.le ?_))
        refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
        have h1 : (MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.X (2 : Fin 4) : Row 4).degreeOf 3 = 0 := by
          refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_)
          rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide
        have h2' : (MvPolynomial.pderiv (1 : Fin 4) q).degreeOf 3 = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hq3.le)
        omega
      have hpf1_Z : toGeneric (K1_13_6.partialFlow q) ∈ ZP :=
        partialFlow_mem_of_invariant hsepFZ hinvF hqZ hq3
      have hpf2_Z : toGeneric (K1_13_6.partialFlow (K1_13_6.partialFlow q)) ∈ ZP :=
        partialFlow_mem_of_invariant hsepFZ hinvF hpf1_Z hpf1_deg3

      have hpd2_pf1 : MvPolynomial.pderiv 2 (K1_13_6.partialFlow q) =
          MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.pderiv 1 q := by
        rw [hpf1_eq, map_add, hpderiv_zero_of_deg hR1_deg2, zero_add]
        have hpd2_der1 : MvPolynomial.pderiv 2 (MvPolynomial.pderiv 1 q) = 0 :=
          hpderiv_zero_of_deg (Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hq2.le))
        rw [Derivation.leibniz, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self,
          hpd2_der1]
        simp only [smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add, mul_one]
        exact mul_comm _ _
      let R2 : Row 4 := K1_13_6.coefficientDerivative (K1_13_6.partialFlow q) +
        MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X 1 * MvPolynomial.pderiv 0 (K1_13_6.partialFlow q) +
        MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.X 2 * MvPolynomial.pderiv 1 (K1_13_6.partialFlow q)
      have hpf2_eq : K1_13_6.partialFlow (K1_13_6.partialFlow q) =
          R2 + MvPolynomial.C (Polynomial.C (6 : Geom)) * MvPolynomial.X 3 * MvPolynomial.pderiv 1 q := by
        have hstep : ∀ pf1 : Row 4, K1_13_6.partialFlow pf1 =
            K1_13_6.coefficientDerivative pf1 +
              (MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X 1 * MvPolynomial.pderiv 0 pf1 +
               MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.X 2 * MvPolynomial.pderiv 1 pf1 +
               MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.X 3 * MvPolynomial.pderiv 2 pf1) := by
          intro pf1
          unfold K1_13_6.partialFlow
          rw [Fin.sum_univ_three]
          have hcast2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
          have hsucc2 : ((2 : Fin 3).succ : Fin 4) = 3 := rfl
          simp only [hcast2, hsucc2, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.castSucc_zero,
            Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Nat.zero_add,
            Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat]
        rw [hstep (K1_13_6.partialFlow q), hpd2_pf1]
        dsimp only [R2]
        have h23 : MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.C (Polynomial.C (2 : Geom)) =
            (MvPolynomial.C (Polynomial.C (6 : Geom)) : Row 4) := by
          rw [← map_mul, ← map_mul]; norm_num
        rw [← add_assoc, ← add_assoc]
        apply congrArg (R2 + ·)
        rw [← mul_assoc, mul_right_comm (MvPolynomial.C (Polynomial.C (3 : Geom))) (MvPolynomial.X 3) _,
          h23, mul_assoc]
      have hR2_deg3 : R2.degreeOf 3 = 0 := by
        dsimp only [R2]
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le ?_ ?_))
        · refine (MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le (hcoeffDeriv_deg hpf1_deg3).le ?_)
          refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
          have h1 : (MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X (1 : Fin 4) : Row 4).degreeOf 3 = 0 := by
            refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_)
            rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide
          have h2' : (MvPolynomial.pderiv (0 : Fin 4) (K1_13_6.partialFlow q)).degreeOf 3 = 0 :=
            Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hpf1_deg3.le)
          omega
        · refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
          have h1 : (MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.X (2 : Fin 4) : Row 4).degreeOf 3 = 0 := by
            refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_)
            rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide
          have h2' : (MvPolynomial.pderiv (1 : Fin 4) (K1_13_6.partialFlow q)).degreeOf 3 = 0 :=
            Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hpf1_deg3.le)
          omega

      have hinj_g : Function.Injective K1_13_6.genericCoeffs :=
        (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
      have hnat_geom_ne (n : ℕ) (h1 : 0 < n) (h2 : n < K1.p) : ((n : ℕ) : Geom) ≠ 0 := by
        intro hz
        have hdvd := (CharP.cast_eq_zero_iff Geom K1.p n).mp hz
        have := Nat.le_of_dvd h1 hdvd; omega
      have h2Geo : (2 : GeoField) ≠ 0 := by
        have h1 : K1_13_6.genericCoeffs (Polynomial.C ((2 : ℕ) : Geom)) = (2 : GeoField) := by simp [K1_13_6.genericCoeffs, Polynomial.C_ofNat, map_ofNat]
        rw [← h1]; exact (map_ne_zero_iff _ hinj_g).mpr (Polynomial.C_ne_zero.mpr (hnat_geom_ne 2 (by decide) (by decide)))
      have h6Geo : (6 : GeoField) ≠ 0 := by
        have h1 : K1_13_6.genericCoeffs (Polynomial.C ((6 : ℕ) : Geom)) = (6 : GeoField) := by simp [K1_13_6.genericCoeffs, Polynomial.C_ofNat, map_ofNat]
        rw [← h1]; exact (map_ne_zero_iff _ hinj_g).mpr (Polynomial.C_ne_zero.mpr (hnat_geom_ne 6 (by decide) (by decide)))
      have hdeg_toGen (U : Row 4) (i : Fin 4) : (toGeneric U).degreeOf i = U.degreeOf i := by
        rw [toGeneric, MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup,
          MvPolynomial.support_map_of_injective U hinj_g]
      have h3 : (3 : ℕ∞) ≤ ZP.height :=
        height_ge_three_of_two_linear h2Geo h6Geo ZP (toGeneric q) (toGeneric R1) (toGeneric R2) (toGeneric (MvPolynomial.pderiv 1 q))
          (fun h0 => hqne (MvPolynomial.map_injective _ hinj_g (h0.trans (map_zero _).symm)))
          hqZ
          (by rw [hdeg_toGen]; exact hq2)
          (by rw [hdeg_toGen]; exact hq3)
          hderq_not
          (by rw [hdeg_toGen]; exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hq2.le))
          (by rw [hdeg_toGen]; exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hq3.le))
          (by rw [hdeg_toGen]; exact hR1_deg2)
          (by rw [hdeg_toGen]; exact hR1_deg3)
          (by rw [hdeg_toGen]; exact hR2_deg3)
          (by
            have h1 : toGeneric (K1_13_6.partialFlow q) =
                toGeneric R1 + MvPolynomial.C (2 : GeoField) * MvPolynomial.X 2 * toGeneric (MvPolynomial.pderiv 1 q) := by
              rw [hpf1_eq]; simp only [toGeneric, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
                map_ofNat, Polynomial.C_ofNat]
            exact h1 ▸ hpf1_Z)
          (by
            have h1 : toGeneric (K1_13_6.partialFlow (K1_13_6.partialFlow q)) =
                toGeneric R2 + MvPolynomial.C (6 : GeoField) * MvPolynomial.X 3 * toGeneric (MvPolynomial.pderiv 1 q) := by
              rw [hpf2_eq]; simp only [toGeneric, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
                map_ofNat, Polynomial.C_ofNat]
            exact h1 ▸ hpf2_Z)
      rw [hZht] at h3
      exact absurd h3 (by decide)
  exact hmain (f.degreeOf 1) hdeg1p f hf0 hfP hdeg2 hdeg3 le_rfl
theorem hnoncyl_of_invariant_79 {w Γ s} (hm : Koala6979.Part19.Messages6979 w Γ s)
    {F : Row 4} {ZP : Ideal GeoJets} [ZP.IsPrime]
    (hZht : ZP.height = 2) (hFZ : toGeneric F ∈ ZP) (hsepFZ : toGeneric (separant F) ∉ ZP)
    (hinvF : Invariant F ZP)
    (hcard2 : ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ ≠ γ₂ ∧ ZP ≤ markIdeal (extend (s γ₁)) ∧ ZP ≤ markIdeal (extend (s γ₂))) :
    ∀ f ∈ ZP.comap genToGeo, f ≠ 0 → 2 ≤ (shape4 f).j ∧ 1 ≤ (shape4 f).b := by
  intro f hfP hf0
  have hj2 : 2 ≤ (shape4 f).j := by
    by_contra hjlt
    have hjle1 : (shape4 f).j ≤ 1 := by omega
    have hdeg3 : f.degreeOf 3 = 0 := by
      have h3t := shape4_three_t_le_j f; change (shape4 f).t = 0; omega
    have hdeg2 : f.degreeOf 2 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => Nat.le_of_eq ?_)
      have hle : m.weight (fun i : Fin 4 => i.val) ≤ (shape4 f).j :=
        Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.weight (fun i : Fin 4 => i.val)) hm
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hle
      simp only [smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two] at hle
      omega
    have hdeg1 : f.degreeOf 1 ≤ 1 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm => ?_
      have hle : m.weight (fun i : Fin 4 => i.val) ≤ (shape4 f).j :=
        Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.weight (fun i : Fin 4 => i.val)) hm
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hle
      simp only [smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two] at hle
      omega
    have h1p : f.degreeOf 1 < K1.p := hdeg1.trans_lt (by decide)
    exact row2_impossible_on_invariant_79 hm hZht hFZ hsepFZ hinvF hcard2 hf0 hfP hdeg2 hdeg3 h1p
  have hb1 : 1 ≤ (shape4 f).b := by
    have h2b := shape4_j_le_two_b_add_t f
    have h3t := shape4_three_t_le_j f
    omega
  exact ⟨hj2, hb1⟩
end NoncylAndTransfer
section BentMixedWeighted
open scoped Pointwise
def bentCaps3 (g₀ p q : Shape) : Fin 5 → Contact83Low48BentLattice.Cap :=
  ![(p, 0), (q, 0), Contact83Low48BentSupport.graph g₀,
    Contact83Low48BentSupport.lifted g₀ (taylorLen77 - 4),
    Contact83Low48BentSupport.lifted g₀ (taylorLen77 - 3)]
theorem bentCaps3_chamber {g₀ p q : Shape}
    (hg_b : g₀.j ≤ g₀.b) (hg_t : 1 ≤ g₀.t) (hg_j : 3 * g₀.t + 3 ≤ g₀.j)
    (hp : Contact83Low48BentLattice.Chamber (p, 0)) (hq : Contact83Low48BentLattice.Chamber (q, 0)) :
    ∀ i, Contact83Low48BentLattice.Chamber (bentCaps3 g₀ p q i) := by
  intro i
  fin_cases i
  · exact hp
  · exact hq
  · exact Contact83Low48BentSupport.graph_chamber hg_t hg_j
  · exact Contact83Low48BentSupport.lifted_chamber hg_b hg_j (by decide : 3 ≤ taylorLen77 - 4)
  · exact Contact83Low48BentSupport.lifted_chamber hg_b hg_j (by decide : 3 ≤ taylorLen77 - 3)
theorem bentCaps3_doubled (g₀ p q : Shape) :
    Low6969ActiveCycle.Doubled (Contact83Low48BentCycle.rawFamily (bentCaps3 g₀ p q))
      (Contact83Low48BentCycle.capFamily (bentCaps3 g₀ p q)) where
  zero_mem i := by simp [Contact83Low48BentCycle.rawFamily, Contact83Low48BentLattice.Allowed]
  pair_mem _ _ ha _ hb := Contact83Low48BentSupport.raw_add ha hb
  last_coordinate v := by
    let k := taylorLen77 - 3
    have hb' : 1 ≤ 1 + k * (g₀.b - 1) := Nat.le_add_right 1 _
    have hj' : 4 ≤ 4 + k * (g₀.j - 2) := Nat.le_add_right 4 _
    have ht' : 2 ≤ 2 + k * g₀.t := Nat.le_add_right 2 _
    have hd' : 1 ≤ min (1 + k) ((2 + k * g₀.t) / 2) :=
      le_min (by omega) (by have : 2 ≤ 2 + k * g₀.t := ht'; omega)
    fin_cases v <;> simp [bentCaps3, Contact83Low48BentCycle.rawFamily, Contact83Low48BentSupport.lifted,
      Contact83Low48BentLattice.Allowed, ← show k = taylorLen77 - 3 from rfl] <;> omega
theorem bentCaps3_budget {g₀ p q : Shape}
    (h : ∀ i, Contact83Low48BentLattice.Chamber (bentCaps3 g₀ p q i)) :
    (60 * 32 : ℚ) * Contact83Low48BentCycle.mixedDegree (Contact83Low48BentCycle.capFamily (bentCaps3 g₀ p q)) ⊥ Finset.univ ≤
      (B_A g₀ p q : ℚ) := by
  let integr (a : Contact83Low48BentLattice.Cap) : ℚ := Contact83Low48BentCycle.integral a
  let signedZ : ℤ :=
    ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℤ) ^ (5 - J.card) *
      Contact83Low48BentCycle.integral (Contact83Low48BentLattice.Sum J (bentCaps3 g₀ p q))
  have hbase : B_A g₀ p q = signedZ.toNat := by
    change Contact83Low48Price.ambientMix (Contact83Low48BentCycle.slots.map (bentCaps3 g₀ p q)) = _
    exact Contact83Low48BentCycle.ambient_list (bentCaps3 g₀ p q)
  have hnorm :
      (∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
          integr (Contact83Low48BentCycle.capSum (bentCaps3 g₀ p q) (K1_13_6_2_4_1.positiveDiagonal J))) =
        (signedZ : ℚ) := by
    have H := Contact83Low48BentPolarization.remove_baseline (bentCaps3 g₀ p q)
    change _ = _ at H
    rw [show (∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
        integr (Contact83Low48BentCycle.capSum (bentCaps3 g₀ p q) (K1_13_6_2_4_1.positiveDiagonal J))) =
        ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
          integr (Contact83Low48BentLattice.Sum J (bentCaps3 g₀ p q)) from H]
    dsimp only [signedZ, integr]; push_cast; rfl
  have hcoeff (a : Contact83Low48BentLattice.Cap) (ha : Contact83Low48BentLattice.Chamber a) :
      (MvPolynomial.affineHilbertPolynomial (Ideal.comap
        (MvPolynomial.monomialMap GeoField (Contact83Low48BentLattice.latticePoints a)).toRingHom ⊥)).coeff 5 =
        integr a / 60 := by
    rw [Contact83Low48BentVolume.ambient_coeff a ha]
    dsimp only [integr, Contact83Low48BentCycle.integral]
    rw [Contact83Low48BentVolume.cast_price_integral a]
  rw [mul_assoc, Contact83Low48BentCycle.ambient_cap (bentCaps3 g₀ p q) h (fun a => integr a / 60) hcoeff]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (60 : ℚ) ≠ 0),
    hnorm, hbase]
  exact_mod_cast (show signedZ ≤ (signedZ.toNat : ℤ) by omega)
theorem bentCaps3_exact {g₀ p q : Shape}
    (h : ∀ i, Contact83Low48BentLattice.Chamber (bentCaps3 g₀ p q i)) :
    (60 * 32 : ℚ) * Contact83Low48BentCycle.mixedDegree (Contact83Low48BentCycle.capFamily (bentCaps3 g₀ p q)) ⊥ Finset.univ =
      (B_A g₀ p q : ℚ) := by
  let integr (a : Contact83Low48BentLattice.Cap) : ℚ := Contact83Low48BentCycle.integral a
  let signedZ : ℤ :=
    ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℤ) ^ (5 - J.card) *
      Contact83Low48BentCycle.integral (Contact83Low48BentLattice.Sum J (bentCaps3 g₀ p q))
  have hbase : B_A g₀ p q = signedZ.toNat := by
    change Contact83Low48Price.ambientMix (Contact83Low48BentCycle.slots.map (bentCaps3 g₀ p q)) = _
    exact Contact83Low48BentCycle.ambient_list (bentCaps3 g₀ p q)
  have hnorm :
      (∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
          integr (Contact83Low48BentCycle.capSum (bentCaps3 g₀ p q) (K1_13_6_2_4_1.positiveDiagonal J))) =
        (signedZ : ℚ) := by
    have H := Contact83Low48BentPolarization.remove_baseline (bentCaps3 g₀ p q)
    change _ = _ at H
    rw [show (∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
        integr (Contact83Low48BentCycle.capSum (bentCaps3 g₀ p q) (K1_13_6_2_4_1.positiveDiagonal J))) =
        ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
          integr (Contact83Low48BentLattice.Sum J (bentCaps3 g₀ p q)) from H]
    dsimp only [signedZ, integr]; push_cast; rfl
  have hcoeff (a : Contact83Low48BentLattice.Cap) (ha : Contact83Low48BentLattice.Chamber a) :
      (MvPolynomial.affineHilbertPolynomial (Ideal.comap
        (MvPolynomial.monomialMap GeoField (Contact83Low48BentLattice.latticePoints a)).toRingHom ⊥)).coeff 5 =
        integr a / 60 := by
    rw [Contact83Low48BentVolume.ambient_coeff a ha]
    dsimp only [integr, Contact83Low48BentCycle.integral]
    rw [Contact83Low48BentVolume.cast_price_integral a]
  have heq : (60 * 32 : ℚ) * Contact83Low48BentCycle.mixedDegree
      (Contact83Low48BentCycle.capFamily (bentCaps3 g₀ p q)) ⊥ Finset.univ = (signedZ:ℚ) := by
    rw [mul_assoc, Contact83Low48BentCycle.ambient_cap (bentCaps3 g₀ p q) h (fun a => integr a / 60) hcoeff]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (60 : ℚ) ≠ 0), hnorm]
  have hpos := Contact83Low48BentCycle.mixedDegree_nonneg
    (Contact83Low48BentCycle.capFamily (bentCaps3 g₀ p q))
    (fun _=>Contact83Low48BentLattice.zero_mem _) ⊥ Finset.univ
    (by simpa using K1_13_6_2_4.ambient_dim)
  have hz : (0:ℚ) ≤ (signedZ:ℚ) := by rw [←heq]; positivity
  have hn : (0:ℤ) ≤ signedZ := by exact_mod_cast hz
  rw [heq,hbase]
  exact_mod_cast (show signedZ = (signedZ.toNat:ℤ) by omega)

theorem bentCaps3_budget89 {g₀ p q : Shape}
    (hg_b : g₀.j ≤ g₀.b) (hg_t : 1 ≤ g₀.t) (hg_j : 3 * g₀.t + 3 ≤ g₀.j)
    (hpj : p.j ≤ 2*p.b+p.t) (hpt : 3*p.t ≤ p.j)
    (hqj : q.j ≤ q.b) (hqt : 3*q.t ≤ q.j) :
    (60*32:ℚ) * Contact83Low48BentCycle.mixedDegree
      (Contact83Low48BentCycle.capFamily (bentCaps3 g₀ p q)) ⊥ Finset.univ ≤ (B_A g₀ p q:ℚ) := by
  let c:=bentCaps3 g₀ q q
  have hq:Contact83Low48BentLattice.Chamber (q,0):=⟨hqj,hqt,Nat.zero_le _⟩
  have hs : (c 3).1.j < (c 3).1.b := by
    change 4 + (taylorLen77 - 4)*(g₀.j-2) < 1+(taylorLen77-4)*(g₀.b-1)
    have hv:=Nat.mul_le_mul_left (taylorLen77-4) (show (g₀.j-2)+1 ≤ g₀.b-1 by omega)
    rw [mul_add,mul_one] at hv
    have hu:4 < taylorLen77-4:=by decide
    omega
  have hc:Koala6989.Strict c := ⟨fun i _=>bentCaps3_chamber hg_b hg_t hg_j hq hq i,hs⟩
  have he (z:Shape): Koala6989.first c z = bentCaps3 g₀ z q := by
    funext i
    fin_cases i <;> rfl
  have hx (z:Shape) :Koala6989.mix c z =
      Contact83Low48BentCycle.mixedDegree (Contact83Low48BentCycle.capFamily (bentCaps3 g₀ z q)) ⊥ Finset.univ :=
    congrArg (fun C:Koala6989.Caps=>Contact83Low48BentCycle.mixedDegree
      (Contact83Low48BentCycle.capFamily C) ⊥ Finset.univ) (he z)
  let d:=p.j
  have hh:=Koala6989.continuous_first hc p d (by unfold d;omega) hpj hpt
  have hP (r:ℕ) (hr:d≤r):
      (60*32:ℚ)*Koala6989.mix c (Koala6989.widen p r) =
        (B_A g₀ (Koala6989.widen p r) q:ℚ):=by
    rw [hx]
    exact bentCaps3_exact (bentCaps3_chamber hg_b hg_t hg_j
      ⟨by change p.j≤p.b+r;unfold d at hr;omega,hpt,Nat.zero_le _⟩ hq)
  have ht:=hP (2*d) (by omega)
  have ho:=hP d le_rfl
  have hp: B_A g₀ p q + B_A g₀ (Koala6989.widen p (2*d)) q = 2*B_A g₀ (Koala6989.widen p d) q := by
    rw [two_mul (B_A g₀ (Koala6989.widen p d) q),←Subcase2bCore.B_A_add_left hg_b hg_t hg_j ⟨hqj,hqt⟩,
      ←Subcase2bCore.B_A_add_left hg_b hg_t hg_j ⟨hqj,hqt⟩]
    apply congrArg (fun z=>B_A g₀ z q)
    simp [Koala6989.widen,Shape.plus]
    <;> omega
  have hpr:=congrArg (Nat.cast (R:=ℚ)) hp
  push_cast at hpr
  rw [← hx p]
  change (60*32:ℚ)*Koala6989.mix c p ≤ _
  linarith only [hh,ht,ho,hpr]

theorem latticePoints_scale {a : Contact83Low48BentLattice.Cap} (ha : Contact83Low48BentLattice.Chamber a) :
    ∀ n : ℕ, n • Contact83Low48BentLattice.latticePoints a = Contact83Low48BentLattice.latticePoints (Contact83Low48BentLattice.Scale n a) := by
  intro n
  induction n with
  | zero =>
    rw [zero_smul]
    have hs0 : Contact83Low48BentLattice.Scale 0 a = (⟨0, 0, 0⟩, 0) := by
      rcases a with ⟨⟨b, j, t⟩, d⟩
      simp [Contact83Low48BentLattice.Scale, K1_13.Shape.scale]
    rw [hs0]
    exact Contact83Low48BentLattice.lattice_zero.symm
  | succ n ih =>
    have hch_n : Contact83Low48BentLattice.Chamber (Contact83Low48BentLattice.Scale n a) := by
      rcases ha with ⟨h1, h2, h3⟩
      refine ⟨Nat.mul_le_mul_left n h1, ?_, ?_⟩
      · simpa [Contact83Low48BentLattice.Scale, K1_13.Shape.scale, Nat.mul_left_comm] using Nat.mul_le_mul_left n h2
      · simpa [Contact83Low48BentLattice.Scale, K1_13.Shape.scale, Nat.mul_left_comm] using Nat.mul_le_mul_left n h3
    rw [succ_nsmul, ih, Contact83Low48BentLattice.lattice_add hch_n ha]
    congr 1
    rcases a with ⟨⟨b, j, t⟩, d⟩
    simp only [Contact83Low48BentLattice.Add, Contact83Low48BentLattice.Scale, K1_13.Shape.plus, K1_13.Shape.scale]
    refine Prod.ext ?_ (by ring)
    congr 1 <;> ring
theorem mixedDegree_scale4_curve (B : Contact83Low48BentCycle.Family) [∀ i, Finite (B i)]
    (h0 : ∀ i, 0 ∈ B i) (m : ℕ) (hm : 1 ≤ m)
    (B' : Contact83Low48BentCycle.Family) [∀ i, Finite (B' i)]
    (hB'_ne : ∀ i : Fin 5, i ≠ 4 → B' i = B i)
    (hB'_4 : B' 4 = m • B 4)
    (P : Ideal K1_13_6_2.GeoJets5) (hdim : K1_13_6_2_4.DimLE P 1) :
    Contact83Low48BentCycle.mixedDegree B' P {4} = (m : ℚ) * Contact83Low48BentCycle.mixedDegree B P {4} := by
  classical
  have h0' : ∀ i : Fin 5, 0 ∈ B' i := by
    intro i
    by_cases hi : i = 4
    · subst hi; rw [hB'_4]
      have : ∀ k : ℕ, 0 ∈ k • B 4 := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [succ_nsmul]; exact Set.add_mem_add ih (h0 4)
      exact this m
    · rw [hB'_ne i hi]; exact h0 i
  let scale4 (t : K1_13_6_2_4_1.Grade) : K1_13_6_2_4_1.Grade :=
    Finsupp.equivFunOnFinite.symm (fun i => if i = 4 then m * t 4 else t i)
  have hscale4_apply (t : K1_13_6_2_4_1.Grade) (i : Fin 5) :
      scale4 t i = if i = 4 then m * t 4 else t i := by
    simp [scale4]
  have hdiag_eq (t : K1_13_6_2_4_1.Grade) :
      Contact83Low48BentCycle.diagonalExponents B' t = Contact83Low48BentCycle.diagonalExponents B (scale4 t) := by

    have hsum_mem (S : Set K1_13_6_2_4.Exponent) (k : ℕ) (x : K1_13_6_2_4.Exponent) :
        (∃ u : Fin k → K1_13_6_2_4.Exponent, (∀ j, u j ∈ S) ∧ x = ∑ j, u j) ↔ x ∈ k • S := by
      induction k generalizing x with
      | zero =>
        simp only [zero_smul, Set.mem_zero, Finset.univ_eq_empty, Finset.sum_empty]
        exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨fun j => j.elim0, fun j => j.elim0, hx⟩⟩
      | succ k ih =>
        rw [succ_nsmul]
        constructor
        · rintro ⟨u, hu, rfl⟩
          rw [Fin.sum_univ_castSucc]
          exact Set.add_mem_add ((ih _).mp ⟨fun j => u j.castSucc, fun j => hu j.castSucc, rfl⟩)
            (hu (Fin.last k))
        · rintro ⟨a, ha, b, hb, rfl⟩
          obtain ⟨u, hu, rfl⟩ := (ih a).mpr ha
          refine ⟨Fin.snoc u b, ?_, ?_⟩
          · intro j; refine Fin.lastCases ?_ (fun j' => ?_) j
            · simpa using hb
            · simpa using hu j'
          · rw [Fin.sum_univ_castSucc]; simp

    have hdiag_smul (F : Contact83Low48BentCycle.Family) (g : K1_13_6_2_4_1.Grade) (x : K1_13_6_2_4.Exponent) :
        x ∈ Contact83Low48BentCycle.diagonalExponents F g ↔
          ∃ v : Fin 5 → K1_13_6_2_4.Exponent, (∀ i, v i ∈ g i • F i) ∧ x = ∑ i, v i := by
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨fun i => ∑ j, u i j, fun i => (hsum_mem (F i) (g i) _).mp ⟨u i, hu i, rfl⟩, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        have hex (i : Fin 5) := (hsum_mem (F i) (g i) (v i)).mpr (hv i)
        choose u hu hvu using hex
        exact ⟨u, hu, Finset.sum_congr rfl fun i _ => hvu i⟩
    ext x
    rw [hdiag_smul B' t, hdiag_smul B (scale4 t)]
    refine exists_congr fun v => and_congr_left fun _ => forall_congr' fun i => ?_
    rw [hscale4_apply]
    by_cases hi : i = 4
    · subst hi; simp only [ite_true, hB'_4, ← mul_nsmul, Nat.mul_comm]
    · simp only [hi, ite_false, hB'_ne i hi]
  let hcounts := K1_13_6_2_4_1_1.proof
  have hdiag (t : K1_13_6_2_4_1.Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
    Contact83Low48BentCycle.diagonal_hilbert B h0 P t n
  have hdiag' (t : K1_13_6_2_4_1.Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
    Contact83Low48BentCycle.diagonal_hilbert B' h0' P t n
  obtain ⟨p, _, hp, _, _⟩ := K1_13_6_2_4_1.forms_of_counts hcounts
    (Contact83Low48BentCycle.Generator B) (Contact83Low48BentCycle.slot B)
    (Contact83Low48BentCycle.gradedIdeal B P) (Contact83Low48BentCycle.gradedIdeal B P)
    (Contact83Low48BentCycle.gradedIdeal_homogeneous B P) (Contact83Low48BentCycle.gradedIdeal_homogeneous B P) le_rfl
  obtain ⟨p', _, hp', _, _⟩ := K1_13_6_2_4_1.forms_of_counts hcounts
    (Contact83Low48BentCycle.Generator B') (Contact83Low48BentCycle.slot B')
    (Contact83Low48BentCycle.gradedIdeal B' P) (Contact83Low48BentCycle.gradedIdeal B' P)
    (Contact83Low48BentCycle.gradedIdeal_homogeneous B' P) (Contact83Low48BentCycle.gradedIdeal_homogeneous B' P) le_rfl
  have hdp : p.totalDegree ≤ 1 := Contact83Low48BentCycle.gradedIdeal_degree_le B P hdim hp hdiag
  have hdp' : p'.totalDegree ≤ 1 := Contact83Low48BentCycle.gradedIdeal_degree_le B' P hdim hp' hdiag'

  have hlin_diff (q : K1_13_6_2_4_1.Form) (hq : q.totalDegree ≤ 1) (x y : Fin 5 → ℚ) :
      MvPolynomial.eval x q - MvPolynomial.eval y q =
        ∑ i : Fin 5, q.coeff (Finsupp.single i 1) * (x i - y i) := by
    have hev (z : Fin 5 → ℚ) :
        MvPolynomial.eval z q = q.coeff 0 + ∑ i : Fin 5, q.coeff (Finsupp.single i 1) * z i := by
      conv_lhs => rw [q.as_sum, map_sum]
      let S0 : Finset (Fin 5 →₀ ℕ) := insert (0 : Fin 5 →₀ ℕ) (Finset.univ.image (fun i : Fin 5 => Finsupp.single i 1))
      have hsub : q.support ⊆ S0 := by
        intro u hu
        have hdeg : u.sum (fun _ e => e) ≤ 1 := (Finset.le_sup (f := fun s : Fin 5 →₀ ℕ => s.sum fun _ e => e) hu).trans hq
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
        by_cases hu0 : u = 0
        · subst hu0; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          have hex : ∃ i : Fin 5, 1 ≤ u i := by
            by_contra hall; push Not at hall
            exact hu0 (Finsupp.ext fun i => Nat.eq_zero_of_le_zero (by have := hall i; omega))
          obtain ⟨i, hi⟩ := hex
          refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
          ext j
          by_cases hji : j = i
          · subst hji
            have hle_i : u j ≤ ∑ k : Fin 5, u k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            simp only [Finsupp.single_eq_same]; omega
          · have hpair : u i + u j ≤ ∑ k : Fin 5, u k := by
              have h1 : ∑ k ∈ ({i, j} : Finset (Fin 5)), u k ≤ ∑ k ∈ (Finset.univ : Finset (Fin 5)), u k :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              rw [Finset.sum_pair (Ne.symm hji)] at h1; exact h1
            rw [Finsupp.single_eq_of_ne hji]; omega
      rw [Finset.sum_subset hsub (fun u _ hu => by
        rw [MvPolynomial.notMem_support_iff.mp hu, map_zero, map_zero])]
      have h0not : (0 : Fin 5 →₀ ℕ) ∉ Finset.univ.image (fun i : Fin 5 => Finsupp.single i 1) := by
        intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        have := congrArg (fun u : Fin 5 →₀ ℕ => u i) hi; simp at this
      rw [Finset.sum_insert h0not, MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one]
      congr 1
      rw [Finset.sum_image (fun i _ j _ hij => by
        by_contra hne
        have := congrArg (fun u : Fin 5 →₀ ℕ => u i) hij
        simp [Finsupp.single_apply, hne] at this)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [MvPolynomial.eval_monomial]
    rw [hev x, hev y]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring

  have ⟨N₀, hN₀⟩ := hp
  have ⟨N₀', hN₀'⟩ := hp'
  let N : ℕ := max N₀ N₀' + 1
  let t₁ : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm (fun _ => N)
  let t₂ : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm (fun i => if i = 4 then N + 1 else N)
  have heq_eval (t : K1_13_6_2_4_1.Grade) (ht : ∀ i : Fin 5, N ≤ t i) :
      MvPolynomial.eval (fun i => (t i : ℚ)) p' = MvPolynomial.eval (fun i => ((scale4 t i : ℕ) : ℚ)) p := by
    have h1 : ∀ i, N₀' ≤ t i := fun i => (by omega : N₀' ≤ N).trans (ht i)
    have h2 : ∀ i, N₀ ≤ scale4 t i := fun i => by
      rw [hscale4_apply]
      by_cases hi : i = 4
      · rw [if_pos hi]; exact (by omega : N₀ ≤ N).trans ((ht 4).trans (Nat.le_mul_of_pos_left _ (by omega)))
      · rw [if_neg hi]; exact (by omega : N₀ ≤ N).trans (ht i)
    rw [hN₀' t h1, hN₀ (scale4 t) h2]
    dsimp only
    apply congrArg (fun n : ℕ => (n : ℚ))
    have hpos : ∀ j, 0 < t j := fun j => (by omega : 0 < N).trans_le (ht j)
    have hpos_s : ∀ j, 0 < scale4 t j := fun j => by
      rw [hscale4_apply]; split_ifs
      · exact Nat.mul_pos (by omega) (hpos 4)
      · exact hpos j
    have ha := hdiag' t hpos 1
    have hb := hdiag (scale4 t) hpos_s 1
    rw [one_smul] at ha hb
    rw [ha, hb]
    change MvPolynomial.affineHilbertFunction (P.comap (MvPolynomial.monomialMap GeoField (Contact83Low48BentCycle.diagonalExponents B' t))) 1 =
      MvPolynomial.affineHilbertFunction (P.comap (MvPolynomial.monomialMap GeoField (Contact83Low48BentCycle.diagonalExponents B (scale4 t)))) 1

    have hS := hdiag_eq t
    revert hS
    generalize Contact83Low48BentCycle.diagonalExponents B' t = S₁
    generalize Contact83Low48BentCycle.diagonalExponents B (scale4 t) = S₂
    intro hS; subst hS; rfl
  have ht₁ : ∀ i : Fin 5, N ≤ t₁ i := fun i => by simp [t₁]
  have ht₂ : ∀ i : Fin 5, N ≤ t₂ i := fun i => by simp [t₂]; split_ifs <;> omega
  have hdiff : MvPolynomial.eval (fun i => (t₂ i : ℚ)) p' - MvPolynomial.eval (fun i => (t₁ i : ℚ)) p' =
      MvPolynomial.eval (fun i => ((scale4 t₂ i : ℕ) : ℚ)) p - MvPolynomial.eval (fun i => ((scale4 t₁ i : ℕ) : ℚ)) p := by
    rw [heq_eval t₂ ht₂, heq_eval t₁ ht₁]
  rw [hlin_diff p' hdp', hlin_diff p hdp] at hdiff
  have hlhs : (∑ i : Fin 5, p'.coeff (Finsupp.single i 1) * ((t₂ i : ℚ) - (t₁ i : ℚ))) =
      p'.coeff (Finsupp.single (4 : Fin 5) 1) := by
    rw [Finset.sum_eq_single (4 : Fin 5)]
    · simp [t₁, t₂]
    · intro i _ hi; simp [t₁, t₂, hi]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrhs : (∑ i : Fin 5, p.coeff (Finsupp.single i 1) * (((scale4 t₂ i : ℕ) : ℚ) - ((scale4 t₁ i : ℕ) : ℚ))) =
      (m : ℚ) * p.coeff (Finsupp.single (4 : Fin 5) 1) := by
    rw [Finset.sum_eq_single (4 : Fin 5)]
    · have h41 : t₁ 4 = N := by simp [t₁]
      have h42 : t₂ 4 = N + 1 := by simp [t₂]
      rw [hscale4_apply, hscale4_apply, if_pos rfl, if_pos rfl, h41, h42]
      push_cast; ring
    · intro i _ hi; simp [hscale4_apply, hi, t₁, t₂]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hlhs, hrhs] at hdiff
  have hsq : K1_13_6_2_4_1.squarefree ({4} : Finset (Fin 5)) = Finsupp.single (4 : Fin 5) 1 := by
    simp [K1_13_6_2_4_1.squarefree, K1_13_6_2_4_1.unitGrade]
  rw [Contact83Low48BentCycle.mixedDegree_eq B' P {4} hp' hdiag',
    Contact83Low48BentCycle.mixedDegree_eq B P {4} hp hdiag, hsq, hdiff]
  ring
theorem cylinder_comparison_of_isRelPrime (f Q : Row 4) (hF : toGeneric f ≠ 0)
    (hrel : IsRelPrime (toGeneric f) (toGeneric Q)) :
    let A := K1_13_6_2_4.sectionIdeal ⊥ (K1_13_6_2_4.oldEmbedding (toGeneric f))
    let J := K1_13_6_2_4.sectionIdeal A (K1_13_6_2_4.oldEmbedding (toGeneric Q))
    IsLeftRegular (Ideal.Quotient.mk A (K1_13_6_2_4.oldEmbedding (toGeneric Q))) ∧
    ∀ P : Ideal GeoJets, ∀ h : (intersectionIdeal f Q).IsMinimalPrime P,
      K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder P) 3 ∧
        ∃ hc : J.IsMinimalPrime (K1_13_6_2_4.cylinder P),
          K1_13_6.cycleLength (intersectionIdeal f Q) P h.isPrime ≤
            K1_13_6_2_4.LengthAt J (K1_13_6_2_4.cylinder P) hc.isPrime := by
  let F : Ideal GeoJets := Ideal.span {toGeneric f}
  have hA : K1_13_6_2_4.sectionIdeal ⊥ (K1_13_6_2_4.oldEmbedding (toGeneric f)) = K1_13_6_2_4.cylinder F := by
    simp [K1_13_6_2_4.sectionIdeal, K1_13_6_2_4.cylinder, F, Ideal.map_span]
  have hJ : K1_13_6_2_4.sectionIdeal
      (K1_13_6_2_4.sectionIdeal ⊥ (K1_13_6_2_4.oldEmbedding (toGeneric f)))
      (K1_13_6_2_4.oldEmbedding (toGeneric Q)) = K1_13_6_2_4.cylinder (intersectionIdeal f Q) := by
    rw [hA, intersectionIdeal, Ideal.span_insert]
    simp [K1_13_6_2_4.sectionIdeal, K1_13_6_2_4.cylinder, F, Ideal.map_sup, Ideal.map_span]
  have hreg : IsLeftRegular (Ideal.Quotient.mk F (toGeneric Q)) := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hdiff : Ideal.Quotient.mk F (toGeneric Q * (x - y)) = 0 := by
      rw [map_mul, map_sub, mul_sub]; exact sub_eq_zero.mpr hab
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hdiff
    have hdvd : toGeneric f ∣ (x - y) * toGeneric Q := by rwa [mul_comm]
    have hxy : toGeneric f ∣ x - y := ufd_dvd_of_isRelPrime_mul hF hrel.symm hdvd
    exact sub_eq_zero.mp (by rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact hxy)
  dsimp only
  constructor
  · exact (congrArg (fun I : Ideal K1_13_6_2.GeoJets5 =>
      IsLeftRegular (Ideal.Quotient.mk I (K1_13_6_2_4.oldEmbedding (toGeneric Q)))) hA).mpr
      (K1_13_6_2_4_4.cylinder_regular hreg)
  · intro P hP
    refine ⟨K1_13_6_2_4_4.cylinder_dimension (K1_13_6_1_4.pair_dimension hF hrel hP), ?_⟩
    apply (congrArg (fun I : Ideal K1_13_6_2.GeoJets5 => ∃ hc : I.IsMinimalPrime (K1_13_6_2_4.cylinder P),
      K1_13_6.cycleLength (intersectionIdeal f Q) P hP.isPrime ≤
        K1_13_6_2_4.LengthAt I (K1_13_6_2_4.cylinder P) hc.isPrime) hJ).mpr
    exact ⟨K1_13_6_2_4_4.cylinder_minimal hP, (K1_13_6_2_4_4.cylinder_length (intersectionIdeal f Q) P hP.isPrime).le⟩
theorem component_section_pow_ge {P Q : Ideal K1_13_6_2.GeoJets5} (hP : P.IsPrime)
    {x : K1_13_6_2.GeoJets5} (hx : x ∉ P)
    (hQ : (K1_13_6_2_4.sectionIdeal P x).IsMinimalPrime Q) (n : ℕ) (hn : 1 ≤ n) :
    K1_13_6_2_4.Component P (x ^ n) Q n := by
  letI : P.IsPrime := hP
  letI : Q.IsPrime := hQ.isPrime
  have hPQ : P ≤ Q := le_sup_left.trans hQ.le
  have hxQ : x ∈ Q := hQ.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hQmin : (K1_13_6_2_4.sectionIdeal P (x ^ n)).IsMinimalPrime Q := by
    refine ⟨⟨hQ.isPrime, sup_le hPQ ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_of_mem _ hxQ n (by omega)))⟩, ?_⟩
    intro T ⟨hTprime, hTle⟩ hTQ
    have hxT : x ∈ T := hTprime.mem_of_pow_mem n (hTle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    exact hQ.2 ⟨hTprime, sup_le (le_sup_left.trans hTle) ((Ideal.span_singleton_le_iff_mem _).mpr hxT)⟩ hTQ
  refine ⟨hQmin, ?_⟩

  let A := Localization.AtPrime Q
  let ι : K1_13_6_2.GeoJets5 →+* A := algebraMap K1_13_6_2.GeoJets5 A
  let I : Ideal A := P.map ι
  let a : A := ι x
  have hIprime : I.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl A P hP
      (Set.disjoint_left.mpr fun z hz1 hz2 => hz1 (hPQ hz2))
  have ha_not_I : a ∉ I := by
    intro hmem
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl A] at hmem
    obtain ⟨s, hs, hsx⟩ := hmem
    exact (hP.mem_or_mem hsx).elim (fun h => hs (hPQ h)) hx
  have ha_mem_m : a ∈ IsLocalRing.maximalIdeal A := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Q)]
    exact Ideal.mem_map_of_mem _ hxQ
  have hJmap : (K1_13_6_2_4.sectionIdeal P (x ^ n)).map ι = I ⊔ Ideal.span {a ^ n} := by
    rw [K1_13_6_2_4.sectionIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_pow]
  change (n : ℕ∞) ≤ Module.length A (A ⧸ (K1_13_6_2_4.sectionIdeal P (x ^ n)).map ι)
  rw [hJmap]

  let J : Ideal A := I ⊔ Ideal.span {a ^ n}
  let mk : A →ₗ[A] (A ⧸ J) := Submodule.mkQ J
  let M (k : ℕ) : Submodule A (A ⧸ J) := Submodule.map mk (I ⊔ Ideal.span {a ^ (n - k)})
  have hM_mono : ∀ k < n, M k < M (k + 1) := by
    intro k hk
    have hle : I ⊔ Ideal.span {a ^ (n - k)} ≤ I ⊔ Ideal.span {a ^ (n - (k + 1))} := by
      refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      have hexp : n - k = (n - (k + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    refine lt_of_le_of_ne (Submodule.map_mono hle) fun heq => ?_
    have hmem : mk (a ^ (n - (k + 1))) ∈ M k := by
      rw [heq]; exact Submodule.mem_map_of_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    obtain ⟨y, hy, hy_eq⟩ := hmem
    have hdiff : a ^ (n - (k + 1)) - y ∈ J := by
      have : mk (a ^ (n - (k + 1)) - y) = 0 := by rw [map_sub, hy_eq, sub_self]
      exact (Submodule.Quotient.mk_eq_zero J).mp this
    have hJ_le : J ≤ I ⊔ Ideal.span {a ^ (n - k)} :=
      sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr (by
        have hpow : a ^ n = a ^ (n - k) * a ^ k := by rw [← pow_add, Nat.sub_add_cancel hk.le]
        rw [hpow]; exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
    have hin : a ^ (n - (k + 1)) ∈ I ⊔ Ideal.span {a ^ (n - k)} := by
      have h1 := Ideal.add_mem _ (hJ_le hdiff) hy
      simpa using h1
    obtain ⟨u, huI, v, hv, huv⟩ := Submodule.mem_sup.mp hin
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hv
    have hexp : n - k = (n - (k + 1)) + 1 := by omega
    have hfac : a ^ (n - (k + 1)) * (1 - a * r) ∈ I := by
      have heq1 : a ^ (n - (k + 1)) * (1 - a * r) = u := by
        rw [hexp, pow_succ] at huv
        linear_combination -huv
      rwa [heq1]
    have h1ar : 1 - a * r ∈ I :=
      (hIprime.mem_or_mem hfac).resolve_left (fun hp => ha_not_I (hIprime.mem_of_pow_mem _ hp))
    have hIm : I ≤ IsLocalRing.maximalIdeal A := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Q)]; exact Ideal.map_mono hPQ
    have h1m : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
      have hadd := Ideal.add_mem _ (hIm h1ar) (Ideal.mul_mem_right r _ ha_mem_m)
      simpa using hadd
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)

  have hlen_k : ∀ k ≤ n, (k : ℕ∞) ≤ Module.length A (M k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hlt := hM_mono k (by omega)
      have hsub : M k ≤ M (k + 1) := hlt.le
      let inc : M k →ₗ[A] M (k + 1) := Submodule.inclusion hsub
      let quot : M (k + 1) →ₗ[A] (M (k + 1) ⧸ LinearMap.range inc) := Submodule.mkQ _
      have hexact : Function.Exact inc quot := LinearMap.exact_map_mkQ_range inc
      have hadd := Module.length_eq_add_of_exact inc quot (Submodule.inclusion_injective hsub)
        (Submodule.mkQ_surjective _) hexact
      have hnt : Nontrivial (M (k + 1) ⧸ LinearMap.range inc) := by
        obtain ⟨z, hz1, hz0⟩ := SetLike.exists_of_lt hlt
        refine ⟨⟨quot ⟨z, hz1⟩, 0, fun h0 => hz0 ?_⟩⟩
        obtain ⟨⟨w, hw⟩, hwz⟩ := (Submodule.Quotient.mk_eq_zero _).mp h0
        have : w = z := congrArg Subtype.val hwz
        exact this ▸ hw
      have hpos : (1 : ℕ∞) ≤ Module.length A (M (k + 1) ⧸ LinearMap.range inc) :=
        Order.one_le_iff_pos.mpr (Module.length_pos_iff.mpr hnt)
      have hk_le := ih (by omega)
      rw [hadd, Nat.cast_add, Nat.cast_one]
      exact add_le_add hk_le hpos
  have hle_top : Module.length A (M n) ≤ Module.length A (A ⧸ J) := by
    have hadd := Module.length_eq_add_of_exact (M n).subtype (Submodule.mkQ (M n))
      Subtype.val_injective (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ (M n))
    rw [hadd]; exact le_self_add
  exact (hlen_k n le_rfl).trans hle_top
theorem invariant_and_jet_transfer_2b {F g : Row 4} {P : Ideal GeoJets} (hP : P.IsPrime)
    (hFP : toGeneric F ∈ P) (hsepF : toGeneric (separant F) ∉ P) (hinvF : Invariant F P)
    (hgP : toGeneric g ∈ P) (hsepg : toGeneric (separant g) ∉ P) :
    Invariant g P ∧
    ∀ n : ℕ, toGeneric (K1_13_6.jetNumerator g n) ∈ P ↔ toGeneric (K1_13_6.jetNumerator F n) ∈ P := by
  letI : P.IsPrime := hP
  have hfg : toGeneric (K1_13_6.flowNumerator F g) ∈ P := hinvF g hgP
  have hinvg : Invariant g P := by
    intro U hU
    have hfU : toGeneric (K1_13_6.flowNumerator F U) ∈ P := hinvF U hU
    have hid : separant F * K1_13_6.flowNumerator g U =
        separant g * K1_13_6.flowNumerator F U - separant U * K1_13_6.flowNumerator F g := by
      unfold K1_13_6.flowNumerator; ring
    have hmem : toGeneric (separant F) * toGeneric (K1_13_6.flowNumerator g U) ∈ P := by
      change MvPolynomial.map K1_13_6.genericCoeffs (separant F) *
        MvPolynomial.map K1_13_6.genericCoeffs (K1_13_6.flowNumerator g U) ∈ P
      rw [← map_mul, hid, map_sub, map_mul, map_mul]
      exact P.sub_mem (P.mul_mem_left _ hfU) (P.mul_mem_left _ hfg)
    exact (hP.mem_or_mem hmem).resolve_left hsepF
  refine ⟨hinvg, fun n => ?_⟩
  obtain ⟨DF, _, _, hactF⟩ := K1_13_6_3_2_1.proof F P hP hFP hsepF hinvF
  obtain ⟨Dg, _, _, hactg⟩ := K1_13_6_3_2_1.proof g P hP hgP hsepg hinvg
  let e := K1_13_6_3_2.rowAt P
  have hsepF_ne : e (separant F) ≠ 0 := fun h0 => hsepF ((K1_13_6_3_2.rowAt_eq_zero P _).mp h0)
  have hsepg_ne : e (separant g) ≠ 0 := fun h0 => hsepg ((K1_13_6_3_2.rowAt_eq_zero P _).mp h0)
  have haction_eq (U : Row 4) : Dg (e U) = DF (e U) := by
    have h0 : e (K1_13_6.flowNumerator F g) = 0 := (K1_13_6_3_2.rowAt_eq_zero P _).mpr hfg
    have hid : separant F * K1_13_6.flowNumerator g U =
        separant g * K1_13_6.flowNumerator F U - separant U * K1_13_6.flowNumerator F g := by
      unfold K1_13_6.flowNumerator; ring
    have he := congrArg e hid
    simp only [map_mul, map_sub, h0, mul_zero, sub_zero] at he
    apply mul_left_cancel₀ (mul_ne_zero hsepF_ne hsepg_ne)
    calc e (separant F) * e (separant g) * Dg (e U)
        = e (separant F) * (e (separant g) * Dg (e U)) := by ring
      _ = e (separant F) * e (K1_13_6.flowNumerator g U) := by rw [hactg U]
      _ = e (separant g) * e (K1_13_6.flowNumerator F U) := he
      _ = e (separant g) * (e (separant F) * DF (e U)) := by rw [hactF U]
      _ = e (separant F) * e (separant g) * DF (e U) := by ring
  have hiter_eq : ∀ k : ℕ, ((Dg : K1_13_6_3_2.ContractedField P → K1_13_6_3_2.ContractedField P)^[k])
      (K1_13_6_3_2.jetCoordinate e 0) =
      ((DF : K1_13_6_3_2.ContractedField P → K1_13_6_3_2.ContractedField P)^[k])
      (K1_13_6_3_2.jetCoordinate e 0) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hdiv : ((DF : K1_13_6_3_2.ContractedField P → K1_13_6_3_2.ContractedField P)^[k])
          (K1_13_6_3_2.jetCoordinate e 0) =
          e (K1_13_6.jetNumerator F k) / e (separant F) ^ (2 * k) := by
        rw [K1_13_6_3_2.jetNumerator_eq_iterate e F DF hactF, mul_div_cancel_left₀ _ (pow_ne_zero _ hsepF_ne)]
      rw [hdiv]
      set num := e (K1_13_6.jetNumerator F k)
      set den := e (separant F) ^ (2 * k)
      have hden_ne : den ≠ 0 := pow_ne_zero _ hsepF_ne
      have hD_quot (D : Derivation Geom (K1_13_6_3_2.ContractedField P) (K1_13_6_3_2.ContractedField P)) :
          D (num / den) = (den * D num - num * D den) / (den * den) := by
        have h1 : num = (num / den) * den := (div_mul_cancel₀ num hden_ne).symm
        have h2 := congrArg D h1
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
        rw [eq_div_iff (mul_ne_zero hden_ne hden_ne)]
        linear_combination -den * h2 + D den * h1
      have hD_den : Dg den = DF den := by
        dsimp only [den]
        rw [Derivation.leibniz_pow, Derivation.leibniz_pow, haction_eq (separant F)]
      rw [hD_quot Dg, hD_quot DF, hD_den, haction_eq (K1_13_6.jetNumerator F k)]
  rw [← K1_13_6_3_2.rowAt_eq_zero P, ← K1_13_6_3_2.rowAt_eq_zero P,
    K1_13_6_3_2.jetNumerator_eq_iterate e g Dg hactg,
    K1_13_6_3_2.jetNumerator_eq_iterate e F DF hactF,
    mul_eq_zero, mul_eq_zero,
    or_iff_right (pow_ne_zero _ hsepg_ne),
    or_iff_right (pow_ne_zero _ hsepF_ne), hiter_eq n]
private abbrev ChartLocal (g : Row 4) : Type := Localization.Away (toGeneric (separant g))
private def chartLocalMap (g : Row 4) : GeoJets →+* ChartLocal g :=
  algebraMap GeoJets (ChartLocal g)
private def chartGraph (g : Row 4) : K1_13_6_2.GeoJets5 :=
  K1_13_6_2_2.generic5 (K1_13_6_2_2.rawGraph g)
private theorem chartGraph_eq (g : Row 4) :
    chartGraph g = K1_13_6_2_4.oldEmbedding (toGeneric (K1_13_6.partialFlow g)) +
      K1_13_6_2_4.oldEmbedding (MvPolynomial.C (4 : GeoField) * toGeneric (separant g)) *
        MvPolynomial.X (Fin.last 4) := by
  unfold chartGraph K1_13_6_2_2.generic5 K1_13_6_2_2.rawGraph
  simp [K1_13_6_2_2.lift4, K1_13_6_2_4.oldEmbedding, toGeneric, MvPolynomial.map_rename, map_ofNat]
private def chartOnGraph (g : Row 4) : K1_13_6_2.GeoJets5 →+* ChartLocal g :=
  MvPolynomial.eval₂Hom ((chartLocalMap g).comp MvPolynomial.C)
    (Fin.lastCases
      (chartLocalMap g (MvPolynomial.C (-(4 : GeoField)⁻¹) * toGeneric (K1_13_6.partialFlow g)) *
        IsLocalization.Away.invSelf (toGeneric (separant g)))
      (fun i => chartLocalMap g (MvPolynomial.X i)))
private def chartGraphLift (g : Row 4) (P : Ideal GeoJets) : Ideal K1_13_6_2.GeoJets5 :=
  (P.map (chartLocalMap g)).comap (chartOnGraph g)
private theorem chartOnGraph_comp_old (g : Row 4) :
    (chartOnGraph g).comp K1_13_6_2_4.oldEmbedding = chartLocalMap g := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [chartOnGraph, K1_13_6_2_4.oldEmbedding]
  · intro i; simp [chartOnGraph, K1_13_6_2_4.oldEmbedding]
private theorem chartOnGraph_old (g : Row 4) (D : GeoJets) :
    chartOnGraph g (K1_13_6_2_4.oldEmbedding D) = chartLocalMap g D :=
  RingHom.congr_fun (chartOnGraph_comp_old g) D
private theorem chartOnGraph_lift4 (g : Row 4) (P : Row 4) :
    chartOnGraph g (K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 P)) = chartLocalMap g (toGeneric P) := by
  have heq : K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 P) = K1_13_6_2_4.oldEmbedding (toGeneric P) := by
    simp [K1_13_6_2_2.generic5, K1_13_6_2_2.lift4, K1_13_6_2_4.oldEmbedding, toGeneric, MvPolynomial.map_rename]
  rw [heq, chartOnGraph_old]
private theorem chartOnGraph_graph (g : Row 4) : chartOnGraph g (chartGraph g) = 0 := by
  rw [chartGraph_eq, map_add, map_mul, chartOnGraph_old, chartOnGraph_old, map_mul]
  have hx : chartOnGraph g (MvPolynomial.X (Fin.last 4)) =
      chartLocalMap g (MvPolynomial.C (-(4 : GeoField)⁻¹) * toGeneric (K1_13_6.partialFlow g)) *
        IsLocalization.Away.invSelf (toGeneric (separant g)) := by
    rw [chartOnGraph, MvPolynomial.eval₂Hom_X', Fin.lastCases_last]
  have hσ : chartLocalMap g (toGeneric (separant g)) * IsLocalization.Away.invSelf (toGeneric (separant g)) = 1 :=
    IsLocalization.Away.mul_invSelf (toGeneric (separant g))
  have h4 : chartLocalMap g (MvPolynomial.C (4 : GeoField)) *
      chartLocalMap g (MvPolynomial.C (-(4 : GeoField)⁻¹)) = -1 := by
    rw [← map_mul, ← map_mul, mul_neg, mul_inv_cancel₀ K1_13_6_2_4_5.four_ne_zero,
      map_neg, map_one, map_neg, map_one]
  rw [hx, map_mul]
  calc
    _ = chartLocalMap g (toGeneric (K1_13_6.partialFlow g)) +
        (chartLocalMap g (MvPolynomial.C (4 : GeoField)) *
          chartLocalMap g (MvPolynomial.C (-(4 : GeoField)⁻¹))) *
        (chartLocalMap g (toGeneric (separant g)) * IsLocalization.Away.invSelf (toGeneric (separant g))) *
        chartLocalMap g (toGeneric (K1_13_6.partialFlow g)) := by ac_rfl
    _ = 0 := by rw [h4, hσ, mul_one, neg_one_mul, add_neg_cancel]
private def toChartLocal (g : Row 4) : K1_13_6_2_2_2.Chart g →+* ChartLocal g :=
  IsLocalization.Away.lift (separant g)
    (g := (chartLocalMap g).comp (MvPolynomial.map K1_13_6.genericCoeffs))
    (IsLocalization.Away.algebraMap_isUnit (toGeneric (separant g)))
private theorem toChartLocal_incl (g : Row 4) (P : Row 4) :
    toChartLocal g (K1_13_6_2_2_2.incl g P) = chartLocalMap g (toGeneric P) :=
  IsLocalization.Away.lift_eq _ _ _
private theorem toChartLocal_inv (g : Row 4) :
    toChartLocal g (K1_13_6_2_2_2.invS g) = IsLocalization.Away.invSelf (toGeneric (separant g)) := by
  apply (IsLocalization.Away.algebraMap_isUnit (S := ChartLocal g) (toGeneric (separant g))).mul_left_cancel
  rw [IsLocalization.Away.mul_invSelf]
  have hm := congrArg (toChartLocal g) (K1_13_6_2_2_2.S_mul_invS g)
  simpa only [K1_13_6_2_2_2.S, map_mul, toChartLocal_incl, map_one, chartLocalMap] using hm
private theorem toChartLocal_graph (g : Row 4) (P : Row 5) :
    toChartLocal g (K1_13_6_2_2_2.graphMap g P) = chartOnGraph g (K1_13_6_2_2.generic5 P) := by
  have hold (U : Row 4) : toChartLocal g (K1_13_6_2_2_2.graphMap g (K1_13_6_2_2.lift4 U)) =
      chartOnGraph g (K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 U)) := by
    rw [K1_13_6_2_2_2.graphMap_lift, toChartLocal_incl, chartOnGraph_lift4]
  have h : (toChartLocal g).comp (K1_13_6_2_2_2.graphMap g) = (chartOnGraph g).comp K1_13_6_2_2.generic5 := by
    apply MvPolynomial.ringHom_ext
    · intro a; simpa only [MvPolynomial.rename_C, RingHom.comp_apply] using hold (MvPolynomial.C a)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hq : K1_13_6.genericCoeffs (Polynomial.C K1_13_6_2_2_2.negQuarter) = -(4 : GeoField)⁻¹ := by
          change (K1_13_6.genericCoeffs.comp Polynomial.C) K1_13_6_2_2_2.negQuarter = _
          rw [K1_13_6_2_2_2.negQuarter, map_neg, map_inv₀, map_ofNat]
        change toChartLocal g (K1_13_6_2_2_2.graphMap g (MvPolynomial.X (Fin.last 4))) =
          chartOnGraph g (K1_13_6_2_2.generic5 (MvPolynomial.X (Fin.last 4)))
        rw [K1_13_6_2_2_2.graphMap_X_last, MvPolynomial.map_X, chartOnGraph,
          MvPolynomial.eval₂Hom_X', Fin.lastCases_last]
        simp only [K1_13_6_2_2_2.W, K1_13_6_2_2_2.q, K1_13_6_2_2_2.constants, RingHom.comp_apply,
          map_mul, toChartLocal_incl, toChartLocal_inv, toGeneric, MvPolynomial.map_C, hq]
      · simpa only [MvPolynomial.rename_X, RingHom.comp_apply] using hold (MvPolynomial.X j)
  exact DFunLike.congr_fun h P
private theorem chartDenom_onGraph (g : Row 4) (k : ℕ) :
    chartOnGraph g (K1_13_6_2_2.generic5 (K1_13_6_2_2.denominator g k)) =
      chartLocalMap g (toGeneric (separant g)) ^ k := by
  rw [K1_13_6_2_2.denominator, map_pow, map_pow, chartOnGraph_lift4]
private theorem chartCompare_onGraph (g : Row 4) (k : ℕ) :
    chartOnGraph g (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g k)) *
        chartLocalMap g (toGeneric (separant g)) ^ (k + 8) =
      chartLocalMap g (toGeneric (K1_13_6.jetNumerator g (k + 4))) := by
  have h := congrArg (toChartLocal g) (K1_13_6_2_2_2.compare_numerators g k)
  simpa only [map_mul, map_pow, toChartLocal_graph, K1_13_6_2_2_2.S, toChartLocal_incl] using h
private theorem chartNum_associated (g : Row 4) (k : ℕ) :
    Associated (chartOnGraph g (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g k)))
      (chartLocalMap g (toGeneric (K1_13_6.jetNumerator g (k + 4)))) := by
  rw [← chartCompare_onGraph g k]
  exact associated_mul_unit_right _ _ (IsLocalization.Away.algebraMap_pow_isUnit (toGeneric (separant g)) (k + 8))
private def chartValuePoly (M : ℕ) (g : Row 4) (k : ℕ) (x a : K) : K1_13_6_2.GeoJets5 :=
  (∑ i ∈ Finset.range M, MvPolynomial.C (K1_13_6_2_2.taylorScalar (embed x) i) *
      K1_13_6_2_2.generic5 (K1_13_6_2_2.padded g k i)) -
    MvPolynomial.C (K1_13_6_2_2.const (embed a)) *
      K1_13_6_2_2.generic5 (K1_13_6_2_2.denominator g k)
private theorem chartValuePoly_section {p : Shape} {g : Row 4}
    (hp : p.j ≤ p.b ∧ 3 * p.t ≤ p.j) (ht : 1 ≤ p.t) (hG : InBox (shape g) p)
    (M k : ℕ) (hk : M ≤ k + 5) (x a : K) :
    Contact83Low48BentSupport.Box (Contact83Low48BentSupport.lifted p k) (chartValuePoly M g k x a) := by
  have hcs := Contact83Low48BentSupport.chart_support hp ht hG
  have hmulC (c : GeoField) (D : K1_13_6_2.GeoJets5)
      (hD : Contact83Low48BentSupport.Box (Contact83Low48BentSupport.lifted p k) D) :
      Contact83Low48BentSupport.Box (Contact83Low48BentSupport.lifted p k) (MvPolynomial.C c * D) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hm
    exact hD m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))
  intro m hm
  rw [chartValuePoly, sub_eq_add_neg] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hsum | hd
  · obtain ⟨i, hi, him⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hsum)
    exact hmulC _ _ ((hcs.2 k).2 i (by have := Finset.mem_range.mp hi; omega)) m him
  · rw [MvPolynomial.support_neg] at hd
    exact hmulC _ _ (hcs.2 k).1 m hd
private theorem chartGraphLift_comap (g : Row 4) (P : Ideal GeoJets) (hP : P.IsPrime)
    (hreg : toGeneric (separant g) ∉ P) :
    (chartGraphLift g P).comap K1_13_6_2_4.oldEmbedding = P := by
  rw [chartGraphLift, Ideal.comap_comap, chartOnGraph_comp_old]
  ext D
  change algebraMap GeoJets (ChartLocal g) D ∈ P.map (algebraMap GeoJets (ChartLocal g)) ↔ D ∈ P
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (toGeneric (separant g))) (ChartLocal g)]
  constructor
  · rintro ⟨m, ⟨n, rfl⟩, hm⟩
    exact (hP.mem_or_mem hm).resolve_left (fun hpow => hreg (hP.mem_of_pow_mem n hpow))
  · intro hD; exact ⟨1, (Submonoid.powers (toGeneric (separant g))).one_mem, by simpa using hD⟩
private theorem chartGraphLift_prime (g : Row 4) (P : Ideal GeoJets) (hP : P.IsPrime)
    (hs : toGeneric (separant g) ∉ P) :
    (chartGraphLift g P).IsPrime := by
  have hdis : Disjoint (↑(Submonoid.powers (toGeneric (separant g))) : Set GeoJets) P := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨n, rfl⟩ hn; exact hs (hP.mem_of_pow_mem n hn)
  let _ : (P.map (chartLocalMap g)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (toGeneric (separant g))) (ChartLocal g) P hP hdis
  exact Ideal.comap_isPrime (chartOnGraph g) _
private theorem chartFactor_onGraph (g : Row 4) {A : Type*} [CommRing A] (k : K1_13_6_2.GeoJets5 →+* A)
    (hs : IsUnit (k (K1_13_6_2_4.oldEmbedding (toGeneric (separant g))))) (hg : k (chartGraph g) = 0) :
    k = (IsLocalization.Away.lift (toGeneric (separant g))
          (g := k.comp K1_13_6_2_4.oldEmbedding) hs).comp (chartOnGraph g) := by
  let φ : ChartLocal g →+* A :=
    IsLocalization.Away.lift (toGeneric (separant g)) (g := k.comp K1_13_6_2_4.oldEmbedding) hs
  let ψ := φ.comp (chartOnGraph g)
  have hold (D : GeoJets) : ψ (K1_13_6_2_4.oldEmbedding D) = k (K1_13_6_2_4.oldEmbedding D) := by
    change φ (chartOnGraph g (K1_13_6_2_4.oldEmbedding D)) = _
    rw [chartOnGraph_old]; exact IsLocalization.Away.lift_eq (toGeneric (separant g)) hs D
  have hψ : ψ (chartGraph g) = 0 := by simp [ψ, chartOnGraph_graph]
  change k = ψ
  apply MvPolynomial.ringHom_ext
  · intro a; simpa [K1_13_6_2_4.oldEmbedding] using (hold (MvPolynomial.C a)).symm
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [chartGraph_eq, map_add, map_mul] at hg hψ
      rw [hold, hold] at hψ
      have hμ : IsUnit (k (K1_13_6_2_4.oldEmbedding (MvPolynomial.C (4 : GeoField) * toGeneric (separant g)))) := by
        rw [map_mul, map_mul]
        exact ((isUnit_iff_ne_zero.mpr K1_13_6_2_4_5.four_ne_zero).map
          (k.comp (K1_13_6_2_4.oldEmbedding.comp MvPolynomial.C))).mul hs
      exact hμ.mul_right_inj.mp (add_left_cancel (hg.trans hψ.symm))
    · simpa [K1_13_6_2_4.oldEmbedding] using (hold (MvPolynomial.X j)).symm
private theorem chartPrime_eq_graphLift (g : Row 4) (T : Ideal K1_13_6_2.GeoJets5) (hT : T.IsPrime)
    (hs : K1_13_6_2_4.oldEmbedding (toGeneric (separant g)) ∉ T) (hg : chartGraph g ∈ T) :
    T = chartGraphLift g (T.comap K1_13_6_2_4.oldEmbedding) := by
  let _ := hT
  let A := FractionRing (K1_13_6_2.GeoJets5 ⧸ T)
  let k := (algebraMap (K1_13_6_2.GeoJets5 ⧸ T) A).comp (Ideal.Quotient.mk T)
  have hk (x : K1_13_6_2.GeoJets5) : k x = 0 ↔ x ∈ T := by
    change algebraMap (K1_13_6_2.GeoJets5 ⧸ T) A (Ideal.Quotient.mk T x) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  have hs' : IsUnit (k (K1_13_6_2_4.oldEmbedding (toGeneric (separant g)))) :=
    isUnit_iff_ne_zero.mpr (mt (hk _).mp hs)
  let φ : ChartLocal g →+* A :=
    IsLocalization.Away.lift (toGeneric (separant g)) (g := k.comp K1_13_6_2_4.oldEmbedding) hs'
  have hφ : φ.comp (chartLocalMap g) = k.comp K1_13_6_2_4.oldEmbedding :=
    IsLocalization.Away.lift_comp (toGeneric (separant g)) hs'
  have hker : (RingHom.ker φ).comap (chartLocalMap g) = T.comap K1_13_6_2_4.oldEmbedding := by
    ext x
    change φ (chartLocalMap g x) = 0 ↔ K1_13_6_2_4.oldEmbedding x ∈ T
    rw [show φ (chartLocalMap g x) = k (K1_13_6_2_4.oldEmbedding x) from RingHom.congr_fun hφ x, hk]
  rw [chartGraphLift, ← hker]
  have he : ((RingHom.ker φ).comap (chartLocalMap g)).map (chartLocalMap g) = RingHom.ker φ :=
    IsLocalization.map_under (Submonoid.powers (toGeneric (separant g))) (ChartLocal g) _
  rw [he]
  ext D
  change D ∈ T ↔ φ (chartOnGraph g D) = 0
  exact (hk D).symm.trans (Iff.of_eq (congrArg (fun j : K1_13_6_2.GeoJets5 →+* A => j D = 0)
    (chartFactor_onGraph g k hs' ((hk _).mpr hg))))
private theorem chartHgraph (g : Row 4) (P : Ideal GeoJets) (hP : P.IsPrime)
    (hreg : toGeneric (separant g) ∉ P) {d : ℕ}
    (hZ : (K1_13_6_2_4.cylinder P).IsPrime) (hZd : K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder P) (d + 1)) :
    chartGraph g ∉ K1_13_6_2_4.cylinder P ∧
    K1_13_6_2_4.Component (K1_13_6_2_4.cylinder P) (chartGraph g) (chartGraphLift g P) 1 ∧
    K1_13_6_2_4.OfDim (chartGraphLift g P) d := by
  have hproper : chartGraph g ∉ K1_13_6_2_4.cylinder P := by
    intro h
    have hm (x : GeoJets) : K1_13_6_2_4_5.substituteLast x (chartGraph g) ∈ P := by
      have hle : K1_13_6_2_4.cylinder P ≤ P.comap (K1_13_6_2_4_5.substituteLast x) := by
        rw [K1_13_6_2_4.cylinder, Ideal.map_le_iff_le_comap, Ideal.comap_comap,
          K1_13_6_2_4_5.substituteLast_old, Ideal.comap_id]
      exact hle h
    have evalGraph (x : GeoJets) : K1_13_6_2_4_5.substituteLast x (chartGraph g) =
        toGeneric (K1_13_6.partialFlow g) + (MvPolynomial.C (4 : GeoField) * toGeneric (separant g)) * x := by
      have ho (D : GeoJets) : K1_13_6_2_4_5.substituteLast x (K1_13_6_2_4.oldEmbedding D) = D :=
        RingHom.congr_fun (K1_13_6_2_4_5.substituteLast_old x) D
      rw [chartGraph_eq, map_add, map_mul, ho, ho, K1_13_6_2_4_5.substituteLast, MvPolynomial.eval₂Hom_X',
        Fin.lastCases_last]
    have h0 := hm 0; have h1 := hm 1
    rw [evalGraph, mul_zero, add_zero] at h0
    rw [evalGraph, mul_one] at h1
    have hσ : MvPolynomial.C (4 : GeoField) * toGeneric (separant g) ∈ P :=
      (P.add_mem_iff_right h0).mp h1
    have hu : IsUnit (MvPolynomial.C (4 : GeoField) : GeoJets) :=
      (isUnit_iff_ne_zero.mpr K1_13_6_2_4_5.four_ne_zero).map MvPolynomial.C
    exact hreg ((hP.mem_or_mem hσ).resolve_left (fun hc => hP.ne_top (P.eq_top_of_isUnit_mem hc hu)))
  have hG : (K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder P) (chartGraph g)).IsMinimalPrime
      (chartGraphLift g P) := by
    refine ⟨⟨chartGraphLift_prime g P hP hreg,
      sup_le (by
          rw [K1_13_6_2_4.cylinder, Ideal.map_le_iff_le_comap, chartGraphLift, Ideal.comap_comap,
            chartOnGraph_comp_old]
          exact Ideal.le_comap_map)
        ((Ideal.span_singleton_le_iff_mem _).mpr (by
          change chartOnGraph g (chartGraph g) ∈ P.map (chartLocalMap g)
          rw [chartOnGraph_graph]; exact Ideal.zero_mem _))⟩, ?_⟩
    intro T hT hTG
    have hs : K1_13_6_2_4.oldEmbedding (toGeneric (separant g)) ∉ T := by
      intro h
      have hm : toGeneric (separant g) ∈ (chartGraphLift g P).comap K1_13_6_2_4.oldEmbedding := hTG h
      rw [chartGraphLift_comap g P hP hreg] at hm; exact hreg hm
    have hg : chartGraph g ∈ T := hT.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hb : P ≤ T.comap K1_13_6_2_4.oldEmbedding :=
      Ideal.map_le_iff_le_comap.mp (le_sup_left.trans hT.2)
    rw [chartPrime_eq_graphLift g T hT.1 hs hg]
    exact Ideal.comap_mono (Ideal.map_mono hb)
  exact ⟨hproper, ⟨hG, K1_13_6_2_4.one_le_length hG⟩,
    K1_13_6_2_4_5.dim_after_proper_cut (d := d) hZ hZd hproper hG⟩
private def chartRegEval (g : Row 4) (p : K1_13_6_2.JetPoint)
    (hreg : MvPolynomial.eval p (toGeneric (separant g)) ≠ 0) : ChartLocal g →+* GeoField :=
  IsLocalization.Away.lift (toGeneric (separant g)) (g := MvPolynomial.eval p) (isUnit_iff_ne_zero.mpr hreg)
private def chartLiftedEval (g : Row 4) (p : K1_13_6_2.JetPoint)
    (hreg : MvPolynomial.eval p (toGeneric (separant g)) ≠ 0) : K1_13_6_2.GeoJets5 →+* GeoField :=
  (chartRegEval g p hreg).comp (chartOnGraph g)
private theorem chartRegEval_localMap (g : Row 4) (p : K1_13_6_2.JetPoint)
    (hreg : MvPolynomial.eval p (toGeneric (separant g)) ≠ 0) (P : GeoJets) :
    chartRegEval g p hreg (chartLocalMap g P) = MvPolynomial.eval p P :=
  IsLocalization.Away.lift_eq (toGeneric (separant g)) (isUnit_iff_ne_zero.mpr hreg) P
private def chartLiftedPoint (g : Row 4) (p : K1_13_6_2.JetPoint) : Fin 5 → GeoField := by
  classical
  exact if h : MvPolynomial.eval p (toGeneric (separant g)) ≠ 0 then
    fun i => chartLiftedEval g p h (MvPolynomial.X i)
  else Fin.lastCases 0 p
private theorem chartEval_liftedPoint (g : Row 4) (p : K1_13_6_2.JetPoint)
    (hreg : MvPolynomial.eval p (toGeneric (separant g)) ≠ 0) :
    MvPolynomial.eval (chartLiftedPoint g p) = chartLiftedEval g p hreg := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [chartLiftedEval, chartOnGraph, chartRegEval_localMap]
  · intro i; simp [chartLiftedPoint, hreg]
private theorem chartLiftedPoint_old (g : Row 4) (p : K1_13_6_2.JetPoint)
    (hreg : MvPolynomial.eval p (toGeneric (separant g)) ≠ 0) (i : Fin 4) :
    chartLiftedPoint g p i.castSucc = p i := by
  simp [chartLiftedPoint, hreg, chartLiftedEval, chartOnGraph, chartRegEval_localMap]
private theorem chartLiftedPoint_mem (g : Row 4) (C : Ideal GeoJets) (p : K1_13_6_2.JetPoint)
    (hpC : ∀ D ∈ C, MvPolynomial.eval p D = 0)
    (hreg : MvPolynomial.eval p (toGeneric (separant g)) ≠ 0) :
    chartGraphLift g C ≤ K1_13_6_2_4.pointIdeal (chartLiftedPoint g p) := by
  have hk : C.map (chartLocalMap g) ≤ RingHom.ker (chartRegEval g p hreg) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro P hP
    change chartRegEval g p hreg (chartLocalMap g P) = 0
    rw [chartRegEval_localMap]; exact hpC P hP
  intro D hD
  change MvPolynomial.eval (chartLiftedPoint g p) D = 0
  rw [chartEval_liftedPoint g p hreg]; exact hk hD
private theorem chartValue_section (g : Row 4) (x a : K) (S : Polynomial K)
    (hS : S.natDegree < taylorLen77)
    (hg : atJet g (extend S) = 0)
    (hreg : MvPolynomial.eval (K1_13_6_2.actualPoint (extend S)) (toGeneric (separant g)) ≠ 0) :
    chartLiftedEval g (K1_13_6_2.actualPoint (extend S)) hreg
      (chartValuePoly taylorLen77 g (taylorLen77 - 3) x a) = 0 ↔ S.eval x = a := by
  have hM : taylorLen77 ≤ K1.p := by decide
  let k := taylorLen77 - 3
  let p := K1_13_6_2.actualPoint (extend S)
  let e := chartLiftedEval g p hreg
  let sv := MvPolynomial.eval p (toGeneric (separant g))
  have eval_const (c : GeoField) : e (MvPolynomial.C c) = c := by
    change chartRegEval g p hreg (chartOnGraph g (MvPolynomial.C c)) = c
    simp [chartOnGraph, chartRegEval_localMap]
  have eval_den (m : ℕ) : e (K1_13_6_2_2.generic5 (K1_13_6_2_2.denominator g m)) = sv ^ m := by
    change chartRegEval g p hreg (chartOnGraph g (K1_13_6_2_2.generic5 (K1_13_6_2_2.denominator g m))) = sv ^ m
    rw [chartDenom_onGraph, map_pow, chartRegEval_localMap]
  have eval_pad (m i : ℕ) (hi : i ≤ m + 4) :
      e (K1_13_6_2_2.generic5 (K1_13_6_2_2.padded g m i)) =
        K1_13_6_2_2.ordinary (extend S) i * sv ^ m := by
    by_cases hi4 : i < 4
    · rw [K1_13_6_2_2.padded, dite_eq_left hi4]
      simp only [map_mul, MvPolynomial.map_C, eval_const, eval_den]
      have he : e (K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 (MvPolynomial.X ⟨i, hi4⟩))) =
          K1_13_6.genericCoeffs (Polynomial.hasseDeriv i (extend S)) := by
        change chartRegEval g p hreg (chartOnGraph g (K1_13_6_2_2.generic5 (K1_13_6_2_2.lift4 (MvPolynomial.X _)))) = _
        rw [chartOnGraph_lift4, chartRegEval_localMap]
        simp [p, toGeneric, K1_13_6_2.actualPoint, K1_13.jet]
      rw [he, K1_13_6_2_2.ordinary, K1_13_6_2_2.ordinary_eq_hasse, map_mul]
    · rw [K1_13_6_2_2.padded, dite_eq_right hi4]
      simp only [map_mul, eval_den]
      let j := i - 4
      have hj : j + 4 = i := by dsimp only [j]; omega
      have hjk : j ≤ m := by omega
      have he := congrArg (chartRegEval g p hreg) (chartCompare_onGraph g j)
      simp only [map_mul, map_pow, chartRegEval_localMap] at he
      have hEval (P : Row 4) : MvPolynomial.eval p (toGeneric P) = K1_13_6.genericCoeffs (atJet P (extend S)) :=
        (MvPolynomial.map_eval K1_13_6.genericCoeffs (K1_13.jet (extend S)) P).symm
      rw [hEval (K1_13_6.jetNumerator g (j + 4)), K1_13_6.eval_jetNumerator _ _ hg, map_mul, map_pow, hj] at he
      have hs : K1_13_6.genericCoeffs (atJet (separant g) (extend S)) = sv := (hEval _).symm
      rw [hs, show 2 * i = j + (j + 8) by omega, pow_add sv j (j + 8)] at he
      have hnum : e (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g j)) =
          K1_13_6_2_2.ordinary (extend S) i * sv ^ j := by
        apply mul_right_cancel₀ (pow_ne_zero (j + 8) hreg)
        exact he.trans (show sv ^ j * sv ^ (j + 8) * K1_13_6_2_2.ordinary (extend S) i =
          (K1_13_6_2_2.ordinary (extend S) i * sv ^ j) * sv ^ (j + 8) by ac_rfl)
      change e (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g j)) * sv ^ (m - j) =
        K1_13_6_2_2.ordinary (extend S) i * sv ^ m
      rw [hnum, mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
  have hsum :
      (∑ i ∈ Finset.range taylorLen77,
        e (MvPolynomial.C (K1_13_6_2_2.taylorScalar (embed x) i) *
          K1_13_6_2_2.generic5 (K1_13_6_2_2.padded g k i))) =
        K1_13_6_2_2.const ((extend S).eval (embed x)) * sv ^ k := by
    have hd : (Polynomial.taylor K1_13_6_2_2.centre ((extend S).map K1_13_6_2_2.const)).natDegree <
        taylorLen77 := by
      rw [Polynomial.natDegree_taylor, Polynomial.natDegree_map]
      exact Polynomial.natDegree_map_le.trans_lt hS
    have htay :
        (∑ i ∈ Finset.range taylorLen77,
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
      have hn : i < K1.p := (Finset.mem_range.mp hi).trans_le hM
      rw [hord, K1_13_6_2_2.taylorScalar]
      calc
        _ = ((i.factorial : GeoField)⁻¹ * (i.factorial : GeoField)) *
              (K1_13_6.genericCoeffs (Polynomial.hasseDeriv i (extend S)) *
                (K1_13_6_2_2.const (embed x) - K1_13_6_2_2.centre) ^ i) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (K1_13_6_2_2.factorial_ne_zero hn), one_mul]
    rw [← htay, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hki : i ≤ k + 4 := by have := Finset.mem_range.mp hi; dsimp only [k]; omega
    simp only [map_mul, eval_const, eval_pad k i hki, mul_assoc]
  change e (chartValuePoly taylorLen77 g k x a) = 0 ↔ _
  unfold chartValuePoly
  rw [map_sub, map_sum, hsum, map_mul, eval_const, eval_den]
  change K1_13_6_2_2.const ((extend S).eval (embed x)) * sv ^ k -
    K1_13_6_2_2.const (embed a) * sv ^ k = 0 ↔ _
  rw [Polynomial.eval_map_apply, ← sub_mul, mul_eq_zero,
    or_iff_left (pow_ne_zero k hreg), sub_eq_zero]
  exact ⟨fun he => embed.injective (K1_13_6_2_2.const.injective he),
    fun he => congrArg (K1_13_6_2_2.const.comp embed) he⟩
private theorem chartHmember (g : Row 4) (surface curve : Ideal GeoJets)
    (hS : surface.IsPrime) (hregS : toGeneric (separant g) ∉ surface)
    (hproper : toGeneric (K1_13_6.membershipTest g) ∉ surface)
    (hdiv : (divisorIdeal surface (K1_13_6.membershipTest g)).IsMinimalPrime curve)
    (hregC : toGeneric (separant g) ∉ curve)
    {E : K1_13_6_2.GeoJets5}
    (hprime : (chartGraphLift g surface).IsPrime)
    (hdim : K1_13_6_2_4.OfDim (chartGraphLift g surface) 2)
    (hE : Associated (chartOnGraph g E) (chartLocalMap g (toGeneric (K1_13_6.membershipTest g)))) :
    let wt : ℕ := if K1_13_6.cycleLength (divisorIdeal surface (K1_13_6.membershipTest g)) curve hdiv.isPrime = 1 then 1 else 2
    E ∉ chartGraphLift g surface ∧
    K1_13_6_2_4.Component (chartGraphLift g surface) E (chartGraphLift g curve) wt ∧
    K1_13_6_2_4.OfDim (chartGraphLift g curve) 1 := by
  classical
  let member : GeoJets := toGeneric (K1_13_6.membershipTest g)
  let wt : ℕ := if K1_13_6.cycleLength (divisorIdeal surface (K1_13_6.membershipTest g)) curve hdiv.isPrime = 1 then 1 else 2
  have hwt_le : (wt : ℕ∞) ≤ K1_13_6.cycleLength (divisorIdeal surface (K1_13_6.membershipTest g)) curve hdiv.isPrime := by
    dsimp only [wt]; split_ifs with h1
    · rw [h1, Nat.cast_one]
    · have hne : K1_13_6.cycleLength (divisorIdeal surface (K1_13_6.membershipTest g)) curve hdiv.isPrime ≠ 0 := by
        intro hz
        let _ := hdiv.isPrime
        have htop : Subsingleton (Localization.AtPrime curve ⧸
            (divisorIdeal surface (K1_13_6.membershipTest g)).map (algebraMap GeoJets (Localization.AtPrime curve))) :=
          (Module.length_eq_zero_iff (R := Localization.AtPrime curve)).mp hz
        have h10 : (1 : Localization.AtPrime curve ⧸ (divisorIdeal surface (K1_13_6.membershipTest g)).map (algebraMap GeoJets (Localization.AtPrime curve))) = 0 := Subsingleton.elim _ _
        have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h10
        exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime curve)).ne_top
          (Ideal.eq_top_of_isUnit_mem _ ((Localization.AtPrime.map_eq_maximalIdeal (R := GeoJets) (I := curve)) ▸
            Ideal.map_mono hdiv.le hmem) isUnit_one)
      exact Order.succ_le_of_lt (lt_of_le_of_ne (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)) (Ne.symm h1))
  have hEprop : E ∉ chartGraphLift g surface := by
    intro hmem
    have hlocal : chartLocalMap g member ∈ surface.map (chartLocalMap g) :=
      (surface.map (chartLocalMap g)).mem_of_dvd hE.dvd hmem
    have hold : K1_13_6_2_4.oldEmbedding member ∈ chartGraphLift g surface := by
      change chartOnGraph g (K1_13_6_2_4.oldEmbedding member) ∈ surface.map (chartLocalMap g)
      rw [chartOnGraph_old]; exact hlocal
    exact hproper (chartGraphLift_comap g surface hS hregS ▸ hold)
  have hC : (K1_13_6_2_4.sectionIdeal (chartGraphLift g surface) E).IsMinimalPrime (chartGraphLift g curve) := by
    have hSC : surface ≤ curve := le_sup_left.trans hdiv.le
    have hm : member ∈ curve := hdiv.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    refine ⟨⟨chartGraphLift_prime g curve hdiv.isPrime hregC,
      sup_le (Ideal.comap_mono (Ideal.map_mono hSC)) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩, ?_⟩
    · change chartOnGraph g E ∈ curve.map (chartLocalMap g)
      exact (curve.map (chartLocalMap g)).mem_of_dvd hE.dvd' (Ideal.mem_map_of_mem _ hm)
    · intro T hT hTC
      let P := T.comap K1_13_6_2_4.oldEmbedding
      have hP : P.IsPrime := by let _ := hT.1; exact Ideal.comap_isPrime K1_13_6_2_4.oldEmbedding _
      have hPC : P ≤ curve := by
        have hle := Ideal.comap_mono (f := K1_13_6_2_4.oldEmbedding) hTC
        rwa [chartGraphLift_comap g curve hdiv.isPrime hregC] at hle
      have hS' : surface ≤ P := by
        have hle := Ideal.comap_mono (f := K1_13_6_2_4.oldEmbedding)
          (le_sup_left.trans hT.2 : chartGraphLift g surface ≤ T)
        rwa [chartGraphLift_comap g surface hS hregS] at hle
      have hreg : toGeneric (separant g) ∉ P := fun h => hregC (hPC h)
      have hEq : T = chartGraphLift g P := chartPrime_eq_graphLift g T hT.1 hreg
        (hT.2 (Ideal.mem_sup_left (by
          change chartOnGraph g (chartGraph g) ∈ surface.map (chartLocalMap g)
          rw [chartOnGraph_graph]; exact Ideal.zero_mem _)))
      have hEmem : E ∈ T := hT.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      rw [hEq] at hEmem
      have hold : K1_13_6_2_4.oldEmbedding member ∈ chartGraphLift g P := by
        change chartOnGraph g (K1_13_6_2_4.oldEmbedding member) ∈ P.map (chartLocalMap g)
        rw [chartOnGraph_old]
        exact (P.map (chartLocalMap g)).mem_of_dvd hE.dvd hEmem
      have hmP : member ∈ P := by
        have hh : member ∈ (chartGraphLift g P).comap K1_13_6_2_4.oldEmbedding := hold
        rwa [chartGraphLift_comap g P hP hreg] at hh
      have hCP : curve ≤ P := hdiv.2 ⟨hP, sup_le hS' ((Ideal.span_singleton_le_iff_mem _).mpr hmP)⟩ hPC
      rw [hEq]; exact Ideal.comap_mono (Ideal.map_mono hCP)
  have hlen : K1_13_6.cycleLength (divisorIdeal surface (K1_13_6.membershipTest g)) curve hdiv.isPrime ≤
      K1_13_6_2_4.LengthAt (K1_13_6_2_4.sectionIdeal (chartGraphLift g surface) E)
        (chartGraphLift g curve) hC.isPrime := by
    let C := chartGraphLift g curve
    let _ : C.IsPrime := hC.isPrime
    let _ : curve.IsPrime := hdiv.isPrime
    let A := Localization.AtPrime C
    let B := Localization.AtPrime curve
    let M := IsLocalRing.maximalIdeal B
    let I := K1_13_6_2_4.sectionIdeal (chartGraphLift g surface) E
    let J := divisorIdeal surface (K1_13_6.membershipTest g)
    let L := J.map (algebraMap GeoJets B)
    have hσ : IsUnit (algebraMap GeoJets B (toGeneric (separant g))) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff B curve (toGeneric (separant g))).mpr hregC
    let φ : ChartLocal g →+* B := IsLocalization.Away.lift (toGeneric (separant g)) hσ
    let θ := φ.comp (chartOnGraph g)
    have hφ : φ.comp (chartLocalMap g) = algebraMap GeoJets B :=
      IsLocalization.Away.lift_comp (toGeneric (separant g)) hσ
    have hφM : M.comap φ = curve.map (chartLocalMap g) := by
      have hco : (M.comap φ).comap (chartLocalMap g) = curve := by
        rw [Ideal.comap_comap, hφ]; exact IsLocalization.AtPrime.under_maximalIdeal B curve
      calc M.comap φ = ((M.comap φ).comap (chartLocalMap g)).map (chartLocalMap g) :=
            (IsLocalization.map_under (Submonoid.powers (toGeneric (separant g))) (ChartLocal g) (M.comap φ)).symm
        _ = _ := congrArg (Ideal.map (chartLocalMap g)) hco
    have hθM : M.comap θ = C := by
      change M.comap (φ.comp (chartOnGraph g)) = (curve.map (chartLocalMap g)).comap (chartOnGraph g)
      rw [← Ideal.comap_comap, hφM]
    have hθold : θ.comp K1_13_6_2_4.oldEmbedding = algebraMap GeoJets B := by
      change (φ.comp (chartOnGraph g)).comp K1_13_6_2_4.oldEmbedding = _
      rw [RingHom.comp_assoc, chartOnGraph_comp_old, hφ]
    have hθunit (x : C.primeCompl) : IsUnit (θ x) := by
      have hn : θ x ∉ M := by
        intro hm; have hh : (x : K1_13_6_2.GeoJets5) ∈ M.comap θ := hm
        rw [hθM] at hh; exact x.2 hh
      simpa only [M, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] using hn
    let ψ : A →+* B := IsLocalization.lift hθunit
    have hψ : ψ.comp (algebraMap K1_13_6_2.GeoJets5 A) = θ := IsLocalization.lift_comp hθunit
    have hsurj : Function.Surjective ψ := by
      apply (IsLocalization.lift_surjective_iff hθunit).mpr
      intro v
      obtain ⟨⟨num, den⟩, hv⟩ := IsLocalization.surj curve.primeCompl v
      have hden : K1_13_6_2_4.oldEmbedding den ∈ C.primeCompl := by
        change K1_13_6_2_4.oldEmbedding den ∉ C
        intro hd
        have hm : (den : GeoJets) ∈ C.comap K1_13_6_2_4.oldEmbedding := hd
        change (den : GeoJets) ∈ (chartGraphLift g curve).comap K1_13_6_2_4.oldEmbedding at hm
        rw [chartGraphLift_comap g curve hdiv.isPrime hregC] at hm; exact den.2 hm
      refine ⟨⟨K1_13_6_2_4.oldEmbedding num, ⟨K1_13_6_2_4.oldEmbedding den, hden⟩⟩, ?_⟩
      change v * θ (K1_13_6_2_4.oldEmbedding den) = θ (K1_13_6_2_4.oldEmbedding num)
      have hold (x : GeoJets) : θ (K1_13_6_2_4.oldEmbedding x) = algebraMap GeoJets B x :=
        RingHom.congr_fun hθold x
      simpa only [hold] using hv
    have hI : I ≤ L.comap θ := by
      apply sup_le
      · change (surface.map (chartLocalMap g)).comap (chartOnGraph g) ≤ L.comap (φ.comp (chartOnGraph g))
        rw [← Ideal.comap_comap]
        apply Ideal.comap_mono; apply Ideal.map_le_iff_le_comap.mp
        rw [Ideal.map_map, hφ]; exact Ideal.map_mono le_sup_left
      · apply (Ideal.span_singleton_le_iff_mem _).mpr
        change φ (chartOnGraph g E) ∈ L
        have hm : member ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
        have hm' : φ (chartLocalMap g member) ∈ L := by
          rw [show φ (chartLocalMap g member) = algebraMap GeoJets B member from RingHom.congr_fun hφ _]
          exact Ideal.mem_map_of_mem _ hm
        exact L.mem_of_dvd (map_dvd φ hE.dvd') hm'
    have hIL : I.map (algebraMap K1_13_6_2.GeoJets5 A) ≤ L.comap ψ := by
      rwa [Ideal.map_le_iff_le_comap, Ideal.comap_comap, hψ]
    exact K1_13_6_2_4_5.length_le_of_surjection ψ hsurj hIL
  exact ⟨hEprop, ⟨hC, hwt_le.trans hlen⟩,
    K1_13_6_2_4_5.dim_after_proper_cut (d := 1) hprime hdim hEprop hC⟩
private theorem jetNumerator_congr_mod_prime_2b {F g : Row 4} {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (hFZ : toGeneric F ∈ ZP) (hsepF : toGeneric (separant F) ∉ ZP) (hinvF : Invariant F ZP)
    (hgZ : toGeneric g ∈ ZP) (hsepg : toGeneric (separant g) ∉ ZP) :
    Invariant g ZP ∧
    ∀ n : ℕ, toGeneric (separant F) ^ (2 * n) * toGeneric (K1_13_6.jetNumerator g n) -
      toGeneric (separant g) ^ (2 * n) * toGeneric (K1_13_6.jetNumerator F n) ∈ ZP := by
  let _ : ZP.IsPrime := hZ
  have hinvg : Invariant g ZP := (invariant_and_jet_transfer_2b hZ hFZ hsepF hinvF hgZ hsepg).1
  refine ⟨hinvg, fun n => ?_⟩
  obtain ⟨DF, _, _, hactF⟩ := K1_13_6_3_2_1.proof F ZP hZ hFZ hsepF hinvF
  obtain ⟨Dg, _, _, hactg⟩ := K1_13_6_3_2_1.proof g ZP hZ hgZ hsepg hinvg
  let e := K1_13_6_3_2.rowAt ZP
  have hsepF_ne : e (separant F) ≠ 0 := fun h0 => hsepF ((K1_13_6_3_2.rowAt_eq_zero ZP _).mp h0)
  have hsepg_ne : e (separant g) ≠ 0 := fun h0 => hsepg ((K1_13_6_3_2.rowAt_eq_zero ZP _).mp h0)
  have hfg : toGeneric (K1_13_6.flowNumerator F g) ∈ ZP := hinvF g hgZ
  have haction_eq (U : Row 4) : Dg (e U) = DF (e U) := by
    have h0 : e (K1_13_6.flowNumerator F g) = 0 := (K1_13_6_3_2.rowAt_eq_zero ZP _).mpr hfg
    have hid : separant F * K1_13_6.flowNumerator g U =
        separant g * K1_13_6.flowNumerator F U - separant U * K1_13_6.flowNumerator F g := by
      unfold K1_13_6.flowNumerator; ring
    have he := congrArg e hid
    simp only [map_mul, map_sub, h0, mul_zero, sub_zero] at he
    apply mul_left_cancel₀ (mul_ne_zero hsepF_ne hsepg_ne)
    calc e (separant F) * e (separant g) * Dg (e U)
        = e (separant F) * (e (separant g) * Dg (e U)) := by ring
      _ = e (separant F) * e (K1_13_6.flowNumerator g U) := by rw [hactg U]
      _ = e (separant g) * e (K1_13_6.flowNumerator F U) := he
      _ = e (separant g) * (e (separant F) * DF (e U)) := by rw [hactF U]
      _ = e (separant F) * e (separant g) * DF (e U) := by ring
  have hiter_eq : ∀ k : ℕ, ((Dg : K1_13_6_3_2.ContractedField ZP → K1_13_6_3_2.ContractedField ZP)^[k])
      (K1_13_6_3_2.jetCoordinate e 0) =
      ((DF : K1_13_6_3_2.ContractedField ZP → K1_13_6_3_2.ContractedField ZP)^[k])
      (K1_13_6_3_2.jetCoordinate e 0) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hdiv : ((DF : K1_13_6_3_2.ContractedField ZP → K1_13_6_3_2.ContractedField ZP)^[k])
          (K1_13_6_3_2.jetCoordinate e 0) =
          e (K1_13_6.jetNumerator F k) / e (separant F) ^ (2 * k) := by
        rw [K1_13_6_3_2.jetNumerator_eq_iterate e F DF hactF, mul_div_cancel_left₀ _ (pow_ne_zero _ hsepF_ne)]
      rw [hdiv]
      set num := e (K1_13_6.jetNumerator F k)
      set den := e (separant F) ^ (2 * k)
      have hden_ne : den ≠ 0 := pow_ne_zero _ hsepF_ne
      have hD_quot (D : Derivation Geom (K1_13_6_3_2.ContractedField ZP) (K1_13_6_3_2.ContractedField ZP)) :
          D (num / den) = (den * D num - num * D den) / (den * den) := by
        have h1 : num = (num / den) * den := (div_mul_cancel₀ num hden_ne).symm
        have h2 := congrArg D h1
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
        rw [eq_div_iff (mul_ne_zero hden_ne hden_ne)]
        linear_combination -den * h2 + D den * h1
      have hD_den : Dg den = DF den := by
        dsimp only [den]
        rw [Derivation.leibniz_pow, Derivation.leibniz_pow, haction_eq (separant F)]
      rw [hD_quot Dg, hD_quot DF, hD_den, haction_eq (K1_13_6.jetNumerator F k)]
  have hdiff_row : e (separant F ^ (2 * n) * K1_13_6.jetNumerator g n -
      separant g ^ (2 * n) * K1_13_6.jetNumerator F n) = 0 := by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow,
      K1_13_6_3_2.jetNumerator_eq_iterate e g Dg hactg,
      K1_13_6_3_2.jetNumerator_eq_iterate e F DF hactF, hiter_eq n]
    ring
  have hmem := (K1_13_6_3_2.rowAt_eq_zero ZP _).mp hdiff_row
  simpa only [toGeneric, map_sub, map_mul, map_pow] using hmem
theorem simpleCut_iff_of_invariant_2b {F g : Row 4} {ZP C : K1_13_6_3.JetIdeal}
    (hZ : ZP.IsPrime) (hC : C.IsPrime) (hZC : ZP ≤ C)
    (hFZ : toGeneric F ∈ ZP) (hsepFC : toGeneric (separant F) ∉ C) (hinvF : Invariant F ZP)
    (hgZ : toGeneric g ∈ ZP) (hsepgC : toGeneric (separant g) ∉ C) :
    K1_13_6_3.SimpleCut g ZP C ↔ K1_13_6_3.SimpleCut F ZP C := by
  let _ : ZP.IsPrime := hZ
  let _ : C.IsPrime := hC
  have hsepFZ : toGeneric (separant F) ∉ ZP := fun h => hsepFC (hZC h)
  have hsepgZ : toGeneric (separant g) ∉ ZP := fun h => hsepgC (hZC h)
  obtain ⟨_, hcongr⟩ := jetNumerator_congr_mod_prime_2b hZ hFZ hsepFZ hinvF hgZ hsepgZ
  have hmem_congr := hcongr K1_13.taylorLength
  have hmem_iff (P : Ideal GeoJets) (hP : P.IsPrime) (hZP : ZP ≤ P)
      (hsF : toGeneric (separant F) ∉ P) (hsg : toGeneric (separant g) ∉ P) :
      toGeneric (K1_13_6.membershipTest g) ∈ P ↔ toGeneric (K1_13_6.membershipTest F) ∈ P := by
    have hdiff : toGeneric (separant F) ^ (2 * K1_13.taylorLength) * toGeneric (K1_13_6.membershipTest g) -
        toGeneric (separant g) ^ (2 * K1_13.taylorLength) * toGeneric (K1_13_6.membershipTest F) ∈ P :=
      hZP hmem_congr
    have hsFp : toGeneric (separant F) ^ (2 * K1_13.taylorLength) ∉ P := fun h => hsF (hP.mem_of_pow_mem _ h)
    have hsgp : toGeneric (separant g) ^ (2 * K1_13.taylorLength) ∉ P := fun h => hsg (hP.mem_of_pow_mem _ h)
    constructor
    · intro hg
      have hm := (P.sub_mem_iff_right (P.mul_mem_left _ hg)).mp hdiff
      exact (hP.mem_or_mem hm).resolve_left hsgp
    · intro hF
      have hm := (P.sub_mem_iff_left (P.mul_mem_left _ hF)).mp hdiff
      exact (hP.mem_or_mem hm).resolve_left hsFp
  have hnext_iff : toGeneric (K1_13_6.nextTest g) ∈ C ↔ toGeneric (K1_13_6.nextTest F) ∈ C := by
    have hdiff := hZC (hcongr (K1_13.taylorLength + 1))
    have hsFp : toGeneric (separant F) ^ (2 * (K1_13.taylorLength + 1)) ∉ C := fun h => hsepFC (hC.mem_of_pow_mem _ h)
    have hsgp : toGeneric (separant g) ^ (2 * (K1_13.taylorLength + 1)) ∉ C := fun h => hsepgC (hC.mem_of_pow_mem _ h)
    constructor
    · intro hg
      have hm := (C.sub_mem_iff_right (C.mul_mem_left _ hg)).mp hdiff
      exact (hC.mem_or_mem hm).resolve_left hsgp
    · intro hF
      have hm := (C.sub_mem_iff_left (C.mul_mem_left _ hF)).mp hdiff
      exact (hC.mem_or_mem hm).resolve_left hsFp
  let R := Localization.AtPrime C
  let φ := algebraMap GeoJets R
  have hmap_eq : (divisorIdeal ZP (K1_13_6.membershipTest g)).map φ =
      (divisorIdeal ZP (K1_13_6.membershipTest F)).map φ := by
    have huF : IsUnit (φ (toGeneric (separant F) ^ (2 * K1_13.taylorLength))) := by
      rw [map_pow]; exact ((IsLocalization.AtPrime.isUnit_to_map_iff R C _).mpr hsepFC).pow _
    have hug : IsUnit (φ (toGeneric (separant g) ^ (2 * K1_13.taylorLength))) := by
      rw [map_pow]; exact ((IsLocalization.AtPrime.isUnit_to_map_iff R C _).mpr hsepgC).pow _
    have hZmap : φ (toGeneric (separant F) ^ (2 * K1_13.taylorLength)) * φ (toGeneric (K1_13_6.membershipTest g)) -
        φ (toGeneric (separant g) ^ (2 * K1_13.taylorLength)) * φ (toGeneric (K1_13_6.membershipTest F)) ∈ ZP.map φ := by
      rw [← map_mul, ← map_mul, ← map_sub]
      exact Ideal.mem_map_of_mem φ hmem_congr
    apply le_antisymm
    · rw [divisorIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      refine sup_le (Ideal.map_mono le_sup_left) (Ideal.span_singleton_le_iff_mem _ |>.mpr ?_)
      have h1 : φ (toGeneric (separant F) ^ (2 * K1_13.taylorLength)) * φ (toGeneric (K1_13_6.membershipTest g)) ∈
          (divisorIdeal ZP (K1_13_6.membershipTest F)).map φ := by
        have hmF : φ (toGeneric (K1_13_6.membershipTest F)) ∈ (divisorIdeal ZP (K1_13_6.membershipTest F)).map φ :=
          Ideal.mem_map_of_mem φ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        have hZ' : _ ∈ (divisorIdeal ZP (K1_13_6.membershipTest F)).map φ :=
          Ideal.map_mono le_sup_left hZmap
        exact (((divisorIdeal ZP (K1_13_6.membershipTest F)).map φ).sub_mem_iff_left (Ideal.mul_mem_left _ _ hmF)).mp hZ'
      obtain ⟨uF, huF_eq⟩ := huF
      have h2 := Ideal.mul_mem_left _ ((uF⁻¹ : Rˣ) : R) h1
      rwa [← mul_assoc, ← huF_eq, Units.inv_mul, one_mul] at h2
    · rw [divisorIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      refine sup_le (Ideal.map_mono le_sup_left) (Ideal.span_singleton_le_iff_mem _ |>.mpr ?_)
      have h1 : φ (toGeneric (separant g) ^ (2 * K1_13.taylorLength)) * φ (toGeneric (K1_13_6.membershipTest F)) ∈
          (divisorIdeal ZP (K1_13_6.membershipTest g)).map φ := by
        have hmg : φ (toGeneric (K1_13_6.membershipTest g)) ∈ (divisorIdeal ZP (K1_13_6.membershipTest g)).map φ :=
          Ideal.mem_map_of_mem φ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        have hZ' : _ ∈ (divisorIdeal ZP (K1_13_6.membershipTest g)).map φ :=
          Ideal.map_mono le_sup_left hZmap
        exact (((divisorIdeal ZP (K1_13_6.membershipTest g)).map φ).sub_mem_iff_right (Ideal.mul_mem_left _ _ hmg)).mp hZ'
      obtain ⟨ug, hug_eq⟩ := hug
      have h2 := Ideal.mul_mem_left _ ((ug⁻¹ : Rˣ) : R) h1
      rwa [← mul_assoc, ← hug_eq, Units.inv_mul, one_mul] at h2
  have hlen_eq : K1_13_6.cycleLength (divisorIdeal ZP (K1_13_6.membershipTest g)) C hC =
      K1_13_6.cycleLength (divisorIdeal ZP (K1_13_6.membershipTest F)) C hC := by
    unfold K1_13_6.cycleLength; dsimp only; rw [hmap_eq]
  have hmin_iff : (divisorIdeal ZP (K1_13_6.membershipTest g)).IsMinimalPrime C ↔
      (divisorIdeal ZP (K1_13_6.membershipTest F)).IsMinimalPrime C := by
    constructor <;> intro hmin
    · refine ⟨⟨hC, sup_le hZC (Ideal.span_singleton_le_iff_mem _ |>.mpr ((hmem_iff C hC hZC hsepFC hsepgC).mp
        (hmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))⟩, ?_⟩
      intro Q ⟨hQ, hQF⟩ hQC
      have hZQ : ZP ≤ Q := le_sup_left.trans hQF
      have hmemQ : toGeneric (K1_13_6.membershipTest g) ∈ Q :=
        (hmem_iff Q hQ hZQ (fun h => hsepFC (hQC h)) (fun h => hsepgC (hQC h))).mpr
          (hQF (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
      exact hmin.2 ⟨hQ, sup_le hZQ (Ideal.span_singleton_le_iff_mem _ |>.mpr hmemQ)⟩ hQC
    · refine ⟨⟨hC, sup_le hZC (Ideal.span_singleton_le_iff_mem _ |>.mpr ((hmem_iff C hC hZC hsepFC hsepgC).mpr
        (hmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))⟩, ?_⟩
      intro Q ⟨hQ, hQg⟩ hQC
      have hZQ : ZP ≤ Q := le_sup_left.trans hQg
      have hmemQ : toGeneric (K1_13_6.membershipTest F) ∈ Q :=
        (hmem_iff Q hQ hZQ (fun h => hsepFC (hQC h)) (fun h => hsepgC (hQC h))).mp
          (hQg (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
      exact hmin.2 ⟨hQ, sup_le hZQ (Ideal.span_singleton_le_iff_mem _ |>.mpr hmemQ)⟩ hQC
  constructor
  · rintro ⟨hprop, hmin, hlen, hnext⟩
    exact ⟨mt (hmem_iff ZP hZ le_rfl hsepFZ hsepgZ).mpr hprop, hmin_iff.mp hmin,
      hlen_eq ▸ hlen, hnext_iff.mp hnext⟩
  · rintro ⟨hprop, hmin, hlen, hnext⟩
    exact ⟨mt (hmem_iff ZP hZ le_rfl hsepFZ hsepgZ).mp hprop, hmin_iff.mpr hmin,
      hlen_eq.symm ▸ hlen, hnext_iff.mpr hnext⟩
structure GoodSurface79 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Koala6979.Part19.Messages6979 w Γ s) (ZP : Ideal GeoJets) (Γ_Z : Finset K) where
  hZ_prime : ZP.IsPrime
  hZ_ht : ZP.height = 2
  hΓ_sub : Γ_Z ⊆ Γ
  hΓ_on : ∀ γ ∈ Γ_Z, ZP ≤ markIdeal (extend (s γ))
  F : Row 4
  hF_irred : Irreducible F
  hF_t : 1 ≤ (shape F).t
  hF_box : InBox (shape F) ⟨600, 400, 100⟩
  hF_mem : toGeneric F ∈ ZP
  hF_sep : toGeneric (separant F) ∉ ZP
  hF_inv : Invariant F ZP
  hF_noncont : toGeneric (K1_13_6.membershipTest F) ∉ ZP
  hF_reg : ∀ γ ∈ Γ_Z, atJet (separant F) (extend (s γ)) ≠ 0
  hF_noSimple : ∀ γ ∈ Γ_Z, ∀ C : Ideal GeoJets,
    K1_13_6_3.SimpleCut F ZP C → ¬ C ≤ markIdeal (extend (s γ))
private theorem isMinimalPrime_span_pair_of_height_two {a b : GeoJets} {ZP : Ideal GeoJets}
    (hZ : ZP.IsPrime) (hZht : ZP.height = 2) (ha0 : a ≠ 0) (hrel : IsRelPrime a b)
    (haZ : a ∈ ZP) (hbZ : b ∈ ZP) :
    (Ideal.span {a, b}).IsMinimalPrime ZP := by
  let _ : ZP.IsPrime := hZ
  have hle : Ideal.span {a, b} ≤ ZP := by
    rw [Ideal.span_le]; intro x hx; rcases hx with rfl | rfl <;> assumption
  refine ⟨⟨hZ, hle⟩, fun Q ⟨hQ, hQle⟩ hQZ => ?_⟩
  let _ : Q.IsPrime := hQ
  by_contra hne
  have hlt : Q < ZP := lt_of_le_of_ne hQZ fun h => hne h.symm.le
  have hht_lt : Q.height < ZP.height := Ideal.height_strict_mono_of_isPrime hlt
  rw [hZht] at hht_lt
  have hQht1 : Q.height ≤ 1 := by
    cases h : Q.height with
    | top => rw [h] at hht_lt; exact absurd hht_lt (by decide)
    | coe n => rw [h] at hht_lt; norm_cast at hht_lt ⊢; omega
  have haQ : a ∈ Q := hQle (Ideal.subset_span (Set.mem_insert _ _))
  have hbQ : b ∈ Q := hQle (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

  have hex_p : ∃ p : GeoJets, Prime p ∧ p ∣ a ∧ p ∈ Q := by
    have hgen : ∀ x : GeoJets, x ≠ 0 → x ∈ Q → ∃ p : GeoJets, Prime p ∧ p ∣ x ∧ p ∈ Q := by
      intro x hx0 hxQ
      induction x using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => exact (hx0 rfl).elim
      | h₂ u hu => exact (hQ.ne_top (Q.eq_top_of_isUnit_mem hxQ hu)).elim
      | h₃ c p hc0 hp ih =>
        rcases hQ.mem_or_mem hxQ with hpQ | hcQ
        · exact ⟨p, hp, dvd_mul_right p c, hpQ⟩
        · obtain ⟨q, hq, hqc, hqQ⟩ := ih hc0 hcQ
          exact ⟨q, hq, hqc.trans (dvd_mul_left c p), hqQ⟩
    exact hgen a ha0 haQ
  obtain ⟨p, hp, hpa, hpQ⟩ := hex_p
  have hp_prime : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hp_le_Q : Ideal.span {p} ≤ Q := (Ideal.span_singleton_le_iff_mem _).mpr hpQ
  have hbot_lt : (⊥ : Ideal GeoJets) < Ideal.span {p} :=
    lt_of_le_of_ne bot_le fun h0 => hp.ne_zero (Ideal.mem_bot.mp (h0.symm ▸ Ideal.mem_span_singleton_self p))
  have hp_eq_Q : Ideal.span {p} = Q := by
    by_contra hne'
    have hlt' : Ideal.span {p} < Q := lt_of_le_of_ne hp_le_Q hne'
    have h1 : (⊥ : Ideal GeoJets).height < (Ideal.span {p}).height := Ideal.height_strict_mono_of_isPrime hbot_lt
    have h2 : (Ideal.span {p}).height < Q.height := Ideal.height_strict_mono_of_isPrime hlt'
    have h3 : (2 : ℕ∞) ≤ Q.height := by
      cases hq : Q.height with
      | top => exact le_top
      | coe m =>
        cases hp' : (Ideal.span {p}).height with
        | top => rw [hp', hq] at h2; exact absurd h2 (not_lt.mpr le_top)
        | coe k =>
          rw [hp', hq] at h2; rw [hp'] at h1
          have hbot0 : (⊥ : Ideal GeoJets).height = 0 := by
            exact Ideal.height_bot
          rw [hbot0] at h1
          norm_cast at h1 h2 ⊢; omega
    have := h3.trans hQht1; exact absurd this (by decide)
  have hpb : p ∣ b := Ideal.mem_span_singleton.mp (hp_eq_Q ▸ hbQ)
  exact hp.not_isUnit (hrel hpa hpb)
set_option linter.constructorNameAsVariable false in
theorem bent_mixed_weighted_raw89 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Koala6979.Part19.Messages6979 w Γ s)
    (T : Finset (Ideal GeoJets)) (Γ_of : Ideal GeoJets → Finset K)
    (hgood : ∀ ZP ∈ T, GoodSurface79 hm ZP (Γ_of ZP))
    (g0_box : Shape) (g0 : GenJets)
    (hg0_irred : Irreducible g0) (hg0_t1 : 1 ≤ (shape4 g0).t) (hg0_tp : (shape4 g0).t < K1.p)
    (hg0_mem : ∀ ZP ∈ T, g0 ∈ ZP.comap genToGeo) (hg0_box : InBox (shape4 g0) g0_box)
    (hg_b : g0_box.j ≤ g0_box.b) (hg_t : 1 ≤ g0_box.t) (hg_j : 3 * g0_box.t + 3 ≤ g0_box.j)
    (f₁ f₂ : GenJets) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hrel : IsRelPrime f₁ f₂)
    (p₁ p₂:Shape) (hbox₁: InBox (shape4 f₁) p₁) (hbox₂: InBox (shape4 f₂) p₂)
    (hbudget:(60*32:ℚ)*Contact83Low48BentCycle.mixedDegree
      (Contact83Low48BentCycle.capFamily (bentCaps3 g0_box p₁ p₂)) ⊥ Finset.univ ≤
      (B_A g0_box p₁ p₂:ℚ)) :
    1920 * (∑ ZP ∈ T,
      orderAtPrimeGen0 (ZP.comap genToGeo) f₁ * orderAtPrimeGen0 (ZP.comap genToGeo) f₂ * (Γ_of ZP).card) ≤
      B_A g0_box p₁ p₂ := by
  classical

  obtain ⟨G0, u0, hG0_irred, hu0, htoGen_G0, _, hsh_G0⟩ := clearDenom_irred_genToRow4 hg0_irred
  obtain ⟨F₁, c₁, hF₁_ne, hc₁, htoGen_F₁, _, hsh_F₁⟩ := clearDenom_genToRow4 hf₁
  obtain ⟨F₂, c₂, hF₂_ne, hc₂, htoGen_F₂, _, hsh_F₂⟩ := clearDenom_genToRow4 hf₂
  have hG0_t1 : 1 ≤ (shape G0).t := hsh_G0 ▸ hg0_t1
  have hG0_tp : (shape G0).t < K1.p := hsh_G0 ▸ hg0_tp
  have hG0_box : InBox (shape G0) g0_box := hsh_G0 ▸ hg0_box
  have hG0_mem : ∀ ZP ∈ T, toGeneric G0 ∈ ZP := by
    intro ZP hZP
    rw [← genToGeo_comp_toGen, htoGen_G0, map_mul]
    exact ZP.mul_mem_left _ (hg0_mem ZP hZP)
  have hc1_unit : IsUnit (MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c₁)) : GeoJets) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap GenericField GeoField).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc₁))).map MvPolynomial.C
  have hc2_unit : IsUnit (MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c₂)) : GeoJets) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap GenericField GeoField).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc₂))).map MvPolynomial.C
  have htoGeneric_F₁ : toGeneric F₁ =
      MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c₁)) * genToGeo f₁ := by
    rw [← genToGeo_comp_toGen, htoGen_F₁, map_mul]; simp only [genToGeo, MvPolynomial.map_C]
  have htoGeneric_F₂ : toGeneric F₂ =
      MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c₂)) * genToGeo f₂ := by
    rw [← genToGeo_comp_toGen, htoGen_F₂, map_mul]; simp only [genToGeo, MvPolynomial.map_C]
  have hrel_geo : IsRelPrime (toGeneric F₁) (toGeneric F₂) := by
    rw [htoGeneric_F₁, htoGeneric_F₂]
    intro d hd1 hd2
    exact isRelPrime_genToGeo hf₁ hf₂ hrel
      (hc1_unit.dvd_mul_left.mp hd1) (hc2_unit.dvd_mul_left.mp hd2)
  have hF₁_geo_ne : toGeneric F₁ ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero hF₁_ne

  let R := Contact83Low48BentCycle.rawFamily (bentCaps3 g0_box p₁ p₂)
  let B := Contact83Low48BentCycle.capFamily (bentCaps3 g0_box p₁ p₂)
  have hDB : Low6969ActiveCycle.Doubled R B := bentCaps3_doubled g0_box p₁ p₂
  have hpair : Contact83Low48BentLattice.Chamber (g0_box,0) := ⟨hg_b,by simp;omega,Nat.zero_le _⟩
  have hCh := bentCaps3_chamber hg_b hg_t hg_j hpair hpair
  have hF₁_inbox : InBox (shape F₁) p₁ := by rw [hsh_F₁];exact hbox₁
  have hF₂_inbox : InBox (shape F₂) p₂ := by rw [hsh_F₂];exact hbox₂
  have hF₁_sec : Low6969ActiveCycle.Section R 0 (K1_13_6_2_4.oldEmbedding (toGeneric F₁)) :=
    Contact83Low48BentCycle.old_section hF₁_inbox
  have hF₂_sec : Low6969ActiveCycle.Section R 1 (K1_13_6_2_4.oldEmbedding (toGeneric F₂)) :=
    Contact83Low48BentCycle.old_section hF₂_inbox
  let v₁ (ZP : Ideal GeoJets) : ℕ := orderAtPrimeGen0 (ZP.comap genToGeo) f₁
  let v₂ (ZP : Ideal GeoJets) : ℕ := orderAtPrimeGen0 (ZP.comap genToGeo) f₂
  let T_act : Finset (Ideal GeoJets) := T.filter (fun ZP => 1 ≤ v₁ ZP ∧ 1 ≤ v₂ ZP)
  have hsum_eq : (∑ ZP ∈ T, v₁ ZP * v₂ ZP * (Γ_of ZP).card) =
      ∑ ZP ∈ T_act, v₁ ZP * v₂ ZP * (Γ_of ZP).card := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ T) fun ZP hZP hnot => ?_
    simp only [T_act, Finset.mem_filter, not_and_or, not_le] at hnot
    rcases hnot with h1 | h2 | h3
    · exact (h1 hZP).elim
    · have : v₁ ZP = 0 := by omega
      simp [this]
    · have : v₂ ZP = 0 := by omega
      simp [this]

  let A0 := K1_13_6_2_4.sectionIdeal ⊥ (K1_13_6_2_4.oldEmbedding (toGeneric F₁))
  let J0 := K1_13_6_2_4.sectionIdeal A0 (K1_13_6_2_4.oldEmbedding (toGeneric F₂))
  obtain ⟨hregF₂, hAlg⟩ := cylinder_comparison_of_isRelPrime F₁ F₂ hF₁_geo_ne hrel_geo
  have hregF₁ : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal K1_13_6_2.GeoJets5)
      (K1_13_6_2_4.oldEmbedding (toGeneric F₁))) := by
    apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
    exact (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne hF₁_geo_ne
  have hA0dim : K1_13_6_2_4.DimLE A0 4 := K1_13_6_2_4.dim_le_after_section hregF₁ K1_13_6_2_4.ambient_dim
  have hJ0dim : K1_13_6_2_4.DimLE J0 3 := K1_13_6_2_4.dim_le_after_section hregF₂ hA0dim
  have hgeom (ZP : Ideal GeoJets) (hZP : ZP ∈ T_act) :
      (K1_13_6_2_4.cylinder ZP).IsPrime ∧ K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder ZP) 3 ∧
      ∃ hc : J0.IsMinimalPrime (K1_13_6_2_4.cylinder ZP),
        ((v₁ ZP * v₂ ZP : ℕ) : ℕ∞) ≤ K1_13_6_2_4.LengthAt J0 (K1_13_6_2_4.cylinder ZP) hc.isPrime := by
    obtain ⟨hZT, hv1, hv2⟩ := Finset.mem_filter.mp hZP
    let gs := hgood ZP hZT
    let _ : ZP.IsPrime := gs.hZ_prime
    haveI : (ZP.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo ZP
    have hv1_eq : v₁ ZP = orderAtPrimeGen (ZP.comap genToGeo) f₁ := orderAtPrimeGen0_of_isPrime f₁
    have hv2_eq : v₂ ZP = orderAtPrimeGen (ZP.comap genToGeo) f₂ := orderAtPrimeGen0_of_isPrime f₂
    have hf₁_mem : f₁ ∈ ZP.comap genToGeo := by
      by_contra hnot
      have := orderAtPrimeGen_zero_of_not_mem (P := ZP.comap genToGeo) hnot
      omega
    have hf₂_mem : f₂ ∈ ZP.comap genToGeo := by
      by_contra hnot
      have := orderAtPrimeGen_zero_of_not_mem (P := ZP.comap genToGeo) hnot
      omega
    have hF₁_Z : toGeneric F₁ ∈ ZP := by rw [htoGeneric_F₁]; exact ZP.mul_mem_left _ hf₁_mem
    have hF₂_Z : toGeneric F₂ ∈ ZP := by rw [htoGeneric_F₂]; exact ZP.mul_mem_left _ hf₂_mem
    have hmin : (intersectionIdeal F₁ F₂).IsMinimalPrime ZP :=
      isMinimalPrime_span_pair_of_height_two gs.hZ_prime gs.hZ_ht hF₁_geo_ne hrel_geo hF₁_Z hF₂_Z
    have hlen_ord : ((v₁ ZP * v₂ ZP : ℕ) : ℕ∞) ≤
        K1_13_6.cycleLength (intersectionIdeal F₁ F₂) ZP hmin.isPrime := by
      have hv1_le : v₁ ZP ≤ orderAtPrime ZP (toGeneric F₁) := by
        rw [hv1_eq]
        calc orderAtPrimeGen (ZP.comap genToGeo) f₁ ≤ orderAtPrime ZP (genToGeo f₁) := orderAtPrimeGen_le_geo ZP f₁
          _ ≤ orderAtPrime ZP (toGeneric F₁) := by
            rw [htoGeneric_F₁]
            apply le_orderAtPrime_of_mem_maxPow ZP (by rw [← htoGeneric_F₁]; exact hF₁_geo_ne)
            rw [map_mul]
            exact Ideal.mul_mem_left _ _ (mem_maxPow_orderAtPrime ZP
              ((map_ne_zero_iff _ genToGeo_injective).mpr hf₁))
      have hv2_le : v₂ ZP ≤ orderAtPrime ZP (toGeneric F₂) := by
        rw [hv2_eq]
        calc orderAtPrimeGen (ZP.comap genToGeo) f₂ ≤ orderAtPrime ZP (genToGeo f₂) := orderAtPrimeGen_le_geo ZP f₂
          _ ≤ orderAtPrime ZP (toGeneric F₂) := by
            rw [htoGeneric_F₂]
            apply le_orderAtPrime_of_mem_maxPow ZP (by rw [← htoGeneric_F₂]; exact K1_13_6_3_6.toGeneric_ne_zero hF₂_ne)
            rw [map_mul]
            exact Ideal.mul_mem_left _ _ (mem_maxPow_orderAtPrime ZP
              ((map_ne_zero_iff _ genToGeo_injective).mpr hf₂))
      have hmul_le : v₁ ZP * v₂ ZP ≤ orderAtPrime ZP (toGeneric F₁) * orderAtPrime ZP (toGeneric F₂) :=
        Nat.mul_le_mul hv1_le hv2_le
      have hcl := cycleLength_ge_mul_orderAtPrime ZP gs.hZ_prime gs.hZ_ht F₁ F₂
        hF₁_geo_ne (K1_13_6_3_6.toGeneric_ne_zero hF₂_ne)
      exact (Nat.cast_le.mpr hmul_le).trans hcl
    obtain ⟨hdim, hc, hle⟩ := hAlg ZP hmin
    exact ⟨hc.isPrime, hdim, hc, hlen_ord.trans hle⟩
  have hsumZ : (∑ ZP ∈ T_act, ((v₁ ZP * v₂ ZP : ℕ) : ℚ) * Contact83Low48BentCycle.mixedDegree B (K1_13_6_2_4.cylinder ZP) {2, 3, 4}) ≤
      Contact83Low48BentCycle.mixedDegree B ⊥ Finset.univ := by
    have hs := Contact83Low48BentCycle.cycleComparison B hDB.double_zero hDB.double_coordinates J0 {2, 3, 4}
      hJ0dim T_act K1_13_6_2_4.cylinder (fun ZP => v₁ ZP * v₂ ZP) K1_13_6_2_4.cylinder_injective.injOn
      (fun ZP hZP => (hgeom ZP hZP).2.2)
    have hcutF₂ := Contact83Low48BentCycle.properCut B hDB.double_zero A0 {2, 3, 4} 1 (by decide) hA0dim
      (K1_13_6_2_4.oldEmbedding (toGeneric F₂))
      (fun m hm => hDB.raw_mem (hF₂_sec m hm)) (Low6969ActiveCycle.square_support hDB hF₂_sec) hregF₂
    have hcutF₁ := Contact83Low48BentCycle.properCut B hDB.double_zero ⊥ {1, 2, 3, 4} 0 (by decide)
      K1_13_6_2_4.ambient_dim (K1_13_6_2_4.oldEmbedding (toGeneric F₁))
      (fun m hm => hDB.raw_mem (hF₁_sec m hm)) (Low6969ActiveCycle.square_support hDB hF₁_sec) hregF₁
    have hall : (insert (0 : Fin 5) {1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
    rw [hall] at hcutF₁
    exact hs.trans (hcutF₂.trans hcutF₁)

  have hfibre (ZP : Ideal GeoJets) (hZP : ZP ∈ T_act) :
      ((Γ_of ZP).card : ℚ) ≤ Contact83Low48BentCycle.mixedDegree B (K1_13_6_2_4.cylinder ZP) {2, 3, 4} := by
    have hZT : ZP ∈ T := (Finset.mem_filter.mp hZP).1
    let gs := hgood ZP hZT
    let _ : ZP.IsPrime := gs.hZ_prime
    obtain ⟨hZcyl_prime, hZcyl_dim, _⟩ := hgeom ZP hZP
    obtain ⟨r, _, hchart⟩ := canonical_chart_of_irred_on_noncyl gs.hZ_prime gs.hZ_ht
      gs.hF_mem gs.hF_sep hG0_irred hG0_t1 hG0_tp (hG0_mem ZP hZT)
    let g : Row 4 := (separant^[r]) G0
    have hgZ : toGeneric g ∈ ZP := hchart.2.1 r le_rfl
    have hsepgZ : toGeneric (separant g) ∉ ZP := hchart.2.2
    have hg_inbox : InBox (shape g) g0_box := by
      have hiter : ∀ k : ℕ, InBox (shape ((separant^[k]) G0)) (shape G0) := by
        intro k; induction k with
        | zero => exact ⟨le_rfl, le_rfl, le_rfl⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          refine ⟨?_, ?_, ?_⟩
          · change (separant ((separant^[k]) G0)).totalDegree ≤ G0.totalDegree
            simpa only [← Function.iterate_succ_apply'] using P0_9_6_3.iterate_separant_degree G0 (k + 1)
          · change indexDegree (MvPolynomial.pderiv 3 ((separant^[k]) G0)) ≤ indexDegree G0
            refine (Finset.sup_le fun m hm => ?_).trans ih.2.1
            have hmem : m + Finsupp.single (3 : Fin 4) 1 ∈ ((separant^[k]) G0).support := by
              rw [MvPolynomial.mem_support_iff] at hm ⊢
              rw [MvPolynomial.coeff_pderiv] at hm; exact left_ne_zero_of_mul hm
            have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun i a => i.val * a) hmem
            have hadd : (m + Finsupp.single (3 : Fin 4) 1).sum (fun i a => i.val * a) =
                m.sum (fun i a => i.val * a) + 3 := by
              rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
              simp only [Fin.sum_univ_four, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
            have hle' : m.sum (fun i a => i.val * a) + 3 ≤
                ((separant^[k]) G0).support.sup (fun u => u.sum fun i a => i.val * a) := hadd ▸ hle
            change m.sum (fun i a => i.val * a) ≤ ((separant^[k]) G0).support.sup (fun u => u.sum fun i a => i.val * a)
            omega
          · change (MvPolynomial.pderiv 3 ((separant^[k]) G0)).degreeOf 3 ≤ G0.degreeOf 3
            exact ((MvPolynomial.degreeOf_pderiv_le_sub_one 3 _).trans (Nat.sub_le _ _)).trans ih.2.2
      have h1 := hiter r
      exact ⟨h1.1.trans hG0_box.1, h1.2.1.trans hG0_box.2.1, h1.2.2.trans hG0_box.2.2⟩
    have htl : taylorLen77 = 133672 := rfl
    have hcs_g := Contact83Low48BentSupport.chart_support ⟨hg_b, by omega⟩ hg_t hg_inbox
    have hbox_g : Low6969ActiveCycle.Section R 2 (chartGraph g) := hcs_g.1
    have hE_sec : Low6969ActiveCycle.Section R 3
        (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 4))) := by
      have hpad := (hcs_g.2 (taylorLen77 - 4)).2 taylorLen77 (by omega)
      have heq : K1_13_6_2_2.padded g (taylorLen77 - 4) taylorLen77 =
          K1_13_6_2_2.numerator g (taylorLen77 - 4) := by
        rw [K1_13_6_2_2.padded, dite_eq_right (by omega : ¬ taylorLen77 < 4)]
        simp [K1_13_6_2_2.denominator]
      rwa [heq] at hpad
    have hH_sec : Low6969ActiveCycle.Section R 4
        (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 3))) := by
      have hpad := (hcs_g.2 (taylorLen77 - 3)).2 (taylorLen77 + 1) (by omega)
      have heq : K1_13_6_2_2.padded g (taylorLen77 - 3) (taylorLen77 + 1) =
          K1_13_6_2_2.numerator g (taylorLen77 - 3) := by
        rw [K1_13_6_2_2.padded, dite_eq_right (by omega : ¬ taylorLen77 + 1 < 4)]
        simp [K1_13_6_2_2.denominator]
      rwa [heq] at hpad
    have hmem_g_not : toGeneric (K1_13_6.membershipTest g) ∉ ZP := by
      have htr := (invariant_and_jet_transfer_2b gs.hZ_prime gs.hF_mem gs.hF_sep gs.hF_inv hgZ hsepgZ).2 K1_13.taylorLength
      exact mt htr.mp gs.hF_noncont

    let Γ_reg := (Γ_of ZP).filter (fun γ => atJet (separant g) (extend (s γ)) ≠ 0)
    let Γ_sing := (Γ_of ZP).filter (fun γ => atJet (separant g) (extend (s γ)) = 0)
    have hcard_split : (Γ_of ZP).card = Γ_reg.card + Γ_sing.card := by
      have := Finset.card_filter_add_card_filter_not (s := Γ_of ZP)
        (p := fun γ => atJet (separant g) (extend (s γ)) ≠ 0)
      simpa only [Γ_reg, Γ_sing, not_not] using this.symm
    let point (γ : K) := K1_13_6_2.actualPoint (extend (s γ))
    have hdegΓ (γ : K) (hγ : γ ∈ Γ) : (s γ).natDegree < taylorLen77 :=
      (hm.degree γ hγ).trans_lt (by decide : 133474 < taylorLen77)
    have hinj_g : Function.Injective K1_13_6.genericCoeffs :=
      (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
    have hev_actual (U : Row 4) (γ : K) :
        MvPolynomial.eval (point γ) (toGeneric U) = K1_13_6.genericCoeffs (atJet U (extend (s γ))) :=
      (MvPolynomial.map_eval K1_13_6.genericCoeffs (K1_13.jet (extend (s γ))) U).symm

    let G := chartGraphLift g ZP
    obtain ⟨hproperG, hG, hGdim⟩ := chartHgraph g ZP gs.hZ_prime hsepgZ (d := 2) hZcyl_prime hZcyl_dim
    have hreg_bound : (Γ_reg.card : ℚ) ≤ Contact83Low48BentCycle.mixedDegree B G {3, 4} := by
      by_cases hne_reg : Γ_reg.Nonempty
      ·
        have hexC (γ : K) (hγ : γ ∈ Γ_reg) :
            ∃ C : Ideal GeoJets, (divisorIdeal ZP (K1_13_6.membershipTest g)).IsMinimalPrime C ∧
              C ≤ markIdeal (extend (s γ)) := by
          obtain ⟨hγZ, hsepgγ⟩ := Finset.mem_filter.mp hγ
          have hgγ : atJet g (extend (s γ)) = 0 := by
            have h0 := gs.hΓ_on γ hγZ hgZ
            change MvPolynomial.eval (point γ) (toGeneric g) = 0 at h0
            rw [hev_actual] at h0; exact hinj_g (h0.trans (map_zero _).symm)
          have hmemγ : toGeneric (K1_13_6.membershipTest g) ∈ markIdeal (extend (s γ)) := by
            change MvPolynomial.eval (point γ) (toGeneric (K1_13_6.membershipTest g)) = 0
            rw [hev_actual, K1_13_6.membershipTest, K1_13_6.eval_jetNumerator _ _ hgγ]
            have hder0 : (Polynomial.derivative^[K1_13.taylorLength]) (extend (s γ)) = 0 :=
              Polynomial.iterate_derivative_eq_zero (by
                rw [Polynomial.natDegree_map]; exact hdegΓ γ (gs.hΓ_sub hγZ))
            rw [hder0, mul_zero, map_zero]
          have hle_div : divisorIdeal ZP (K1_13_6.membershipTest g) ≤ markIdeal (extend (s γ)) :=
            sup_le (gs.hΓ_on γ hγZ) ((Ideal.span_singleton_le_iff_mem _).mpr hmemγ)
          have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
          exact Ideal.exists_minimalPrimes_le hle_div
        let assignC (γ : Γ_reg) : Ideal GeoJets := Classical.choose (hexC γ.val γ.property)
        have hassignC_min (γ : Γ_reg) := (Classical.choose_spec (hexC γ.val γ.property)).1
        have hassignC_le (γ : Γ_reg) := (Classical.choose_spec (hexC γ.val γ.property)).2
        let curves := Γ_reg.attach.image assignC
        let labels (C : Ideal GeoJets) : Finset K :=
          Γ_reg.filter (fun γ => ∃ h : γ ∈ Γ_reg, assignC ⟨γ, h⟩ = C)
        have hlabel_sub (C : Ideal GeoJets) : labels C ⊆ Γ_reg := Finset.filter_subset _ _
        have hcurves_min (C : Ideal GeoJets) (hC : C ∈ curves) :
            (divisorIdeal ZP (K1_13_6.membershipTest g)).IsMinimalPrime C := by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC; exact hassignC_min γ
        have hcurves_nonempty (C : Ideal GeoJets) (hC : C ∈ curves) : (labels C).Nonempty := by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
          exact ⟨γ.val, Finset.mem_filter.mpr ⟨γ.property, γ.property, rfl⟩⟩
        have hcurves_reg (C : Ideal GeoJets) (hC : C ∈ curves) : toGeneric (separant g) ∉ C := by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
          intro hmem
          have h0 := hassignC_le γ hmem
          change MvPolynomial.eval (point γ.val) (toGeneric (separant g)) = 0 at h0
          rw [hev_actual] at h0
          exact (Finset.mem_filter.mp γ.property).2 (hinj_g (h0.trans (map_zero _).symm))
        have hcurves_regF (C : Ideal GeoJets) (hC : C ∈ curves) : toGeneric (separant gs.F) ∉ C := by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
          intro hmem
          have h0 := hassignC_le γ hmem
          change MvPolynomial.eval (point γ.val) (toGeneric (separant gs.F)) = 0 at h0
          rw [hev_actual] at h0
          exact gs.hF_reg γ.val (Finset.mem_filter.mp γ.property).1 (hinj_g (h0.trans (map_zero _).symm))
        let E := K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 4))
        let H := K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 3))
        have hE_assoc : Associated (chartOnGraph g E) (chartLocalMap g (toGeneric (K1_13_6.membershipTest g))) := by
          have hk : K1_13.taylorLength = taylorLen77 - 4 + 4 := rfl
          unfold K1_13_6.membershipTest; rw [hk]
          exact chartNum_associated g (taylorLen77 - 4)
        have hH_assoc : Associated (chartOnGraph g H) (chartLocalMap g (toGeneric (K1_13_6.nextTest g))) := by
          have hk : K1_13.taylorLength + 1 = taylorLen77 - 3 + 4 := rfl
          unfold K1_13_6.nextTest; rw [hk]
          exact chartNum_associated g (taylorLen77 - 3)
        let wtC (C : Ideal GeoJets) : ℕ :=
          if hC : C ∈ curves then
            if K1_13_6.cycleLength (divisorIdeal ZP (K1_13_6.membershipTest g)) C (hcurves_min C hC).isPrime = 1
            then 1 else 2
          else 2
        let isSimpleC (C : Ideal GeoJets) : Prop :=
          ∃ hC : C ∈ curves,
            K1_13_6.cycleLength (divisorIdeal ZP (K1_13_6.membershipTest g)) C (hcurves_min C hC).isPrime = 1
        have havailable (C : Ideal GeoJets) : ∃ D ⊆ labels C,
            (isSimpleC C → D = labels C) ∧
            (C ∈ curves → ¬ isSimpleC C → 0 < D.card ∧ K1_13_6.CurveSections (labels C) s D.card ∧
              K1_13_6_2.Demand (labels C) s D) := by
          by_cases hs : isSimpleC C
          · exact ⟨labels C, Finset.Subset.rfl, fun _ => rfl, fun _ hn => (hn hs).elim⟩
          by_cases hC : C ∈ curves
          · obtain ⟨D, hsub, hd⟩ := K1_13_6_2.maximal_demand (labels C) s (hcurves_nonempty C hC)
            exact ⟨D, hsub, fun h => (hs h).elim, fun _ _ => hd⟩
          · exact ⟨∅, Finset.empty_subset _, fun h => (hs h).elim, fun h _ => (hC h).elim⟩
        choose demanded demand_sub demand_simple demand_multiple using havailable
        have hE_not_G : E ∉ G := by
          obtain ⟨C0, hC0⟩ := curves.nonempty_of_ne_empty (by
            obtain ⟨γ0, hγ0⟩ := hne_reg
            exact Finset.Nonempty.ne_empty ⟨assignC ⟨γ0, hγ0⟩, Finset.mem_image.mpr ⟨⟨γ0, hγ0⟩, Finset.mem_attach _ _, rfl⟩⟩)
          exact (chartHmember g ZP C0 gs.hZ_prime hsepgZ hmem_g_not (hcurves_min C0 hC0)
            (hcurves_reg C0 hC0) hG.minimal.isPrime hGdim hE_assoc).1
        have hinj_lift : Set.InjOn (chartGraphLift g) (curves : Set (Ideal GeoJets)) := by
          intro C₁ hC₁ C₂ hC₂ heq
          rw [← chartGraphLift_comap g C₁ (hcurves_min C₁ hC₁).isPrime (hcurves_reg C₁ hC₁),
            ← chartGraphLift_comap g C₂ (hcurves_min C₂ hC₂).isPrime (hcurves_reg C₂ hC₂)]
          exact congrArg (Ideal.comap K1_13_6_2_4.oldEmbedding) heq
        have hC_bound (C : Ideal GeoJets) (hC : C ∈ curves) :
            ((demanded C).card : ℚ) ≤ Contact83Low48BentCycle.mixedDegree B (chartGraphLift g C) {4} := by
          have hmem_res := chartHmember g ZP C gs.hZ_prime hsepgZ hmem_g_not (hcurves_min C hC)
            (hcurves_reg C hC) hG.minimal.isPrime hGdim hE_assoc
          let U := (demanded C).image (fun γ => chartLiftedPoint g (point γ))
          have hreg_on (γ : K) (hγ : γ ∈ labels C) :
              MvPolynomial.eval (point γ) (toGeneric (separant g)) ≠ 0 := by
            rw [hev_actual]
            exact (map_ne_zero_iff _ hinj_g).mpr (Finset.mem_filter.mp (hlabel_sub C hγ)).2
          have hUcard : U.card = (demanded C).card := by
            apply Finset.card_image_of_injOn
            intro γ hγ δ hδ heq
            have hpt : point γ = point δ := by
              funext i
              have hz := congrFun heq i.castSucc; dsimp only at hz
              rwa [chartLiftedPoint_old g (point γ) (hreg_on γ (demand_sub C hγ)),
                chartLiftedPoint_old g (point δ) (hreg_on δ (demand_sub C hδ))] at hz
            exact hm.distinct (gs.hΓ_sub (Finset.mem_filter.mp (hlabel_sub C (demand_sub C hγ))).1)
              (gs.hΓ_sub (Finset.mem_filter.mp (hlabel_sub C (demand_sub C hδ))).1)
              (Polynomial.map_injective embed embed.injective (K1_13_6_2.actualPoint_injective hpt))
          rw [← hUcard]
          apply Low6969ActiveCycle.point_bound hDB (chartGraphLift g C) hmem_res.2.1.minimal.isPrime hmem_res.2.2 U
          · intro z hz
            obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
            have hγL := demand_sub C hγ
            obtain ⟨hγR, hCeq⟩ := (Finset.mem_filter.mp hγL).2
            exact chartLiftedPoint_mem g C (point γ)
              (fun D hD => (show C ≤ markIdeal (extend (s γ)) from hCeq ▸ hassignC_le ⟨γ, hγR⟩) hD) (hreg_on γ hγL)
          · by_cases hs : isSimpleC C
            ·
              obtain ⟨_, hlen1⟩ := hs
              have hnext_not : toGeneric (K1_13_6.nextTest g) ∉ C := by
                intro hnextC
                have hsg : K1_13_6_3.SimpleCut g ZP C := ⟨hmem_g_not, hcurves_min C hC, hlen1, hnextC⟩
                have hsF : K1_13_6_3.SimpleCut gs.F ZP C :=
                  (simpleCut_iff_of_invariant_2b gs.hZ_prime (hcurves_min C hC).isPrime
                    (le_sup_left.trans (hcurves_min C hC).le) gs.hF_mem (hcurves_regF C hC)
                    gs.hF_inv hgZ (hcurves_reg C hC)).mp hsg
                obtain ⟨γ, hγ⟩ := hcurves_nonempty C hC
                obtain ⟨hγR, hCeq⟩ := (Finset.mem_filter.mp hγ).2
                exact gs.hF_noSimple γ (Finset.mem_filter.mp hγR).1 C hsF (fun D hD => (show C ≤ markIdeal (extend (s γ)) from hCeq ▸ hassignC_le ⟨γ, hγR⟩) hD)
              have hH_not : H ∉ chartGraphLift g C := by
                intro hmem
                have hloc : chartLocalMap g (toGeneric (K1_13_6.nextTest g)) ∈ C.map (chartLocalMap g) :=
                  (C.map (chartLocalMap g)).mem_of_dvd hH_assoc.dvd hmem
                have hold : K1_13_6_2_4.oldEmbedding (toGeneric (K1_13_6.nextTest g)) ∈ chartGraphLift g C := by
                  change chartOnGraph g (K1_13_6_2_4.oldEmbedding _) ∈ C.map (chartLocalMap g)
                  rw [chartOnGraph_old]; exact hloc
                exact hnext_not (chartGraphLift_comap g C (hcurves_min C hC).isPrime (hcurves_reg C hC) ▸ hold)
              refine Or.inr ⟨H, hH_sec, hH_not, fun z hz => ?_⟩
              obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
              have hγL := demand_sub C hγ
              have hγR := hlabel_sub C hγL
              have hγZ := (Finset.mem_filter.mp hγR).1
              rw [chartEval_liftedPoint g (point γ) (hreg_on γ hγL)]
              have hgγ : atJet g (extend (s γ)) = 0 := by
                have h0 := gs.hΓ_on γ hγZ hgZ
                change MvPolynomial.eval (point γ) (toGeneric g) = 0 at h0
                rw [hev_actual] at h0; exact hinj_g (h0.trans (map_zero _).symm)
              have hnext0 : MvPolynomial.eval (point γ) (toGeneric (K1_13_6.nextTest g)) = 0 := by
                rw [hev_actual, K1_13_6.nextTest, K1_13_6.eval_jetNumerator _ _ hgγ]
                have hder0 : (Polynomial.derivative^[K1_13.taylorLength + 1]) (extend (s γ)) = 0 :=
                  Polynomial.iterate_derivative_eq_zero (by
                    rw [Polynomial.natDegree_map]; have htl' : K1_13.taylorLength = taylorLen77 := rfl; have := hdegΓ γ (gs.hΓ_sub hγZ); omega)
                rw [hder0, mul_zero, map_zero]
              obtain ⟨u, hu⟩ := hH_assoc
              have h1 := congrArg (chartRegEval g (point γ) (hreg_on γ hγL)) hu
              rw [map_mul, chartRegEval_localMap, hnext0] at h1
              have hune : chartRegEval g (point γ) (hreg_on γ hγL) u ≠ 0 :=
                (u.isUnit.map (chartRegEval g (point γ) (hreg_on γ hγL))).ne_zero
              exact (mul_eq_zero.mp h1).resolve_right hune
            ·
              rcases (demand_multiple C hC hs).2.2 with hone | ⟨x, a, ⟨δ, hδ, hδval⟩, heq⟩
              · exact Or.inl (by rw [hUcard, hone])
              · refine Or.inr ⟨chartValuePoly taylorLen77 g (taylorLen77 - 3) x a,
                  chartValuePoly_section ⟨hg_b, by omega⟩ hg_t hg_inbox taylorLen77 (taylorLen77 - 3) (by omega) x a,
                  ?_, ?_⟩
                · intro hmem
                  have hδR := hlabel_sub C hδ
                  have hδZ := (Finset.mem_filter.mp hδR).1
                  obtain ⟨hδR', hCeq⟩ := (Finset.mem_filter.mp hδ).2
                  have h0 : MvPolynomial.eval (chartLiftedPoint g (point δ))
                      (chartValuePoly taylorLen77 g (taylorLen77 - 3) x a) = 0 :=
                    chartLiftedPoint_mem g C (point δ) (fun D hD => (show C ≤ markIdeal (extend (s δ)) from hCeq ▸ hassignC_le ⟨δ, hδR'⟩) hD)
                      (hreg_on δ hδ) hmem
                  rw [chartEval_liftedPoint g (point δ) (hreg_on δ hδ)] at h0
                  have hgδ : atJet g (extend (s δ)) = 0 := by
                    have h1 := gs.hΓ_on δ hδZ hgZ
                    change MvPolynomial.eval (point δ) (toGeneric g) = 0 at h1
                    rw [hev_actual] at h1; exact hinj_g (h1.trans (map_zero _).symm)
                  exact hδval ((chartValue_section g x a (s δ) (hdegΓ δ (gs.hΓ_sub hδZ)) hgδ
                    (hreg_on δ hδ)).mp h0)
                · intro z hz
                  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
                  have hγL := demand_sub C hγ
                  have hγZ := (Finset.mem_filter.mp (hlabel_sub C hγL)).1
                  rw [chartEval_liftedPoint g (point γ) (hreg_on γ hγL)]
                  have hgγ : atJet g (extend (s γ)) = 0 := by
                    have h1 := gs.hΓ_on γ hγZ hgZ
                    change MvPolynomial.eval (point γ) (toGeneric g) = 0 at h1
                    rw [hev_actual] at h1; exact hinj_g (h1.trans (map_zero _).symm)
                  have hvalγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
                  exact (chartValue_section g x a (s γ) (hdegΓ γ (gs.hΓ_sub hγZ)) hgγ
                    (hreg_on γ hγL)).mpr hvalγ

        have hEbound := Contact83Low48BentCycle.divisorBound B hDB.double_zero hDB.double_coordinates G {4} 3
          hG.minimal.isPrime (by decide) hGdim E (fun m hm => hDB.raw_mem (hE_sec m hm))
          (Low6969ActiveCycle.square_support hDB hE_sec) hE_not_G curves (chartGraphLift g) wtC hinj_lift
          (fun C hC => by
            have hres := chartHmember g ZP C gs.hZ_prime hsepgZ hmem_g_not (hcurves_min C hC)
              (hcurves_reg C hC) hG.minimal.isPrime hGdim hE_assoc
            simpa only [wtC, dif_pos hC] using hres.2.1)
        have hsum_dem : (∑ C ∈ curves, (wtC C : ℚ) * ((demanded C).card : ℚ)) ≤
            Contact83Low48BentCycle.mixedDegree B G {3, 4} :=
          (Finset.sum_le_sum fun C hC => mul_le_mul_of_nonneg_left (hC_bound C hC) (Nat.cast_nonneg _)).trans hEbound
        let simpleC := curves.filter isSimpleC
        let multC := curves.filter (fun C => ¬ isSimpleC C)
        let eM := multC.equivFin
        let C_pieces : K1_13_6.Pieces Γ_reg :=
          { n := multC.card
            piece := fun i => labels (eM.symm i).val
            subset := fun i => hlabel_sub (eM.symm i).val
            degree := fun i => (demanded (eM.symm i).val).card }
        have hmult_mem (i : Fin C_pieces.n) := Finset.mem_filter.mp (eM.symm i).property
        have hC_cap : C_pieces.union.card ≤ 2 * C_pieces.total :=
          Koala6979.Part19.pieces_curve_capacity_integral_79 C_pieces
            (hm.mono (fun γ hγ => gs.hΓ_sub (Finset.mem_filter.mp hγ).1))
            (fun i => (demand_multiple _ (hmult_mem i).1 (hmult_mem i).2).2.1)
            (fun i => (demand_multiple _ (hmult_mem i).1 (hmult_mem i).2).1)
        let B_simple := simpleC.biUnion labels
        have hcov_reg : Γ_reg ⊆ C_pieces.union ∪ B_simple := by
          intro γ hγ
          let C := assignC ⟨γ, hγ⟩
          have hC : C ∈ curves := Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩
          have hlab : γ ∈ labels C := Finset.mem_filter.mpr ⟨hγ, hγ, rfl⟩
          by_cases hs : isSimpleC C
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hs⟩, hlab⟩)
          · have hCm : C ∈ multC := Finset.mem_filter.mpr ⟨hC, hs⟩
            apply Finset.mem_union_left _
            refine Finset.mem_biUnion.mpr ⟨eM ⟨C, hCm⟩, Finset.mem_univ _, ?_⟩
            change γ ∈ labels (eM.symm (eM ⟨C, hCm⟩)).val
            simpa only [Equiv.symm_apply_apply] using hlab
        have htotal : C_pieces.total = ∑ C ∈ multC, (demanded C).card := by
          change ∑ i : Fin multC.card, (demanded (eM.symm i).val).card = _
          rw [Fintype.sum_equiv eM.symm (fun i => (demanded (eM.symm i).val).card)
            (fun C : multC => (demanded C.val).card) (fun _ => rfl), Finset.univ_eq_attach]
          exact Finset.sum_attach multC (fun C => (demanded C).card)
        have hsimple_sum : (∑ C ∈ simpleC, wtC C * (demanded C).card) = ∑ C ∈ simpleC, (labels C).card := by
          refine Finset.sum_congr rfl fun C hC => ?_
          obtain ⟨hCmem, hs⟩ := Finset.mem_filter.mp hC
          obtain ⟨_, hlen1⟩ := hs
          rw [demand_simple C ⟨hCmem, hlen1⟩]; simp [wtC, hCmem, hlen1]
        have hmult_sum : (∑ C ∈ multC, wtC C * (demanded C).card) = 2 * C_pieces.total := by
          rw [htotal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun C hC => ?_
          obtain ⟨hCmem, hns⟩ := Finset.mem_filter.mp hC
          have hne1 : K1_13_6.cycleLength (divisorIdeal ZP (K1_13_6.membershipTest g)) C
              (hcurves_min C hCmem).isPrime ≠ 1 := fun h1 => hns ⟨hCmem, h1⟩
          simp [wtC, hCmem, hne1]
        have hpart := Finset.sum_filter_add_sum_filter_not curves isSimpleC (fun C => wtC C * (demanded C).card)
        have hpay : Γ_reg.card ≤ ∑ C ∈ curves, wtC C * (demanded C).card := by
          have h1 := (Finset.card_le_card hcov_reg).trans (Finset.card_union_le C_pieces.union B_simple)
          have h2 : B_simple.card ≤ ∑ C ∈ simpleC, (labels C).card := Finset.card_biUnion_le
          rw [← hpart, hsimple_sum, hmult_sum]; omega
        exact (by exact_mod_cast hpay : (Γ_reg.card : ℚ) ≤ _).trans hsum_dem
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_reg, Finset.card_empty, Nat.cast_zero]
        exact Contact83Low48BentCycle.mixedDegree_nonneg B hDB.double_zero G {3, 4} hGdim.le

    have hexS (γ : K) (hγ : γ ∈ Γ_sing) :
        ∃ C : Ideal GeoJets, (divisorIdeal ZP (separant g)).IsMinimalPrime C ∧
          C ≤ markIdeal (extend (s γ)) := by
      obtain ⟨hγZ, hsepg0⟩ := Finset.mem_filter.mp hγ
      have hsep_mem : toGeneric (separant g) ∈ markIdeal (extend (s γ)) := by
        change MvPolynomial.eval (point γ) (toGeneric (separant g)) = 0
        rw [hev_actual, hsepg0, map_zero]
      have hle : divisorIdeal ZP (separant g) ≤ markIdeal (extend (s γ)) :=
        sup_le (gs.hΓ_on γ hγZ) ((Ideal.span_singleton_le_iff_mem _).mpr hsep_mem)
      have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
      exact Ideal.exists_minimalPrimes_le hle
    let assignS (γ : Γ_sing) : Ideal GeoJets := Classical.choose (hexS γ.val γ.property)
    have hassignS_min (γ : Γ_sing) := (Classical.choose_spec (hexS γ.val γ.property)).1
    have hassignS_le (γ : Γ_sing) := (Classical.choose_spec (hexS γ.val γ.property)).2
    let S_sing := Γ_sing.attach.image assignS
    let labelsS (C : Ideal GeoJets) : Finset K :=
      Γ_sing.filter (fun γ => ∃ h : γ ∈ Γ_sing, assignS ⟨γ, h⟩ = C)
    have hlabelsS_sub (C : Ideal GeoJets) : labelsS C ⊆ Γ_sing := Finset.filter_subset _ _
    have hS_sing_min (C : Ideal GeoJets) (hC : C ∈ S_sing) :
        (divisorIdeal ZP (separant g)).IsMinimalPrime C := by
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC; exact hassignS_min γ
    have hS_sing_nonempty (C : Ideal GeoJets) (hC : C ∈ S_sing) : (labelsS C).Nonempty := by
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
      exact ⟨γ.val, Finset.mem_filter.mpr ⟨γ.property, γ.property, rfl⟩⟩
    have hS_sing_regF (C : Ideal GeoJets) (hC : C ∈ S_sing) : toGeneric (separant gs.F) ∉ C := by
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
      intro hmem
      have h0 := hassignS_le γ hmem
      change MvPolynomial.eval (point γ.val) (toGeneric (separant gs.F)) = 0 at h0
      rw [hev_actual] at h0
      exact gs.hF_reg γ.val (Finset.mem_filter.mp γ.property).1 (hinj_g (h0.trans (map_zero _).symm))
    have hS_sing_comp (C : Ideal GeoJets) (hC : C ∈ S_sing) :
        K1_13_6_2_4.Component (K1_13_6_2_4.cylinder ZP) (chartGraph g) (K1_13_6_2_4.cylinder C) 1 ∧
        K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder C) 2 ∧
        K1_13_6_2_4.cylinder C ≠ G := by
      have hCmin := hS_sing_min C hC
      have hCprime := hCmin.isPrime
      have hZC : ZP ≤ C := le_sup_left.trans hCmin.le
      have hsepgC : toGeneric (separant g) ∈ C := hCmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have hsepFC : toGeneric (separant gs.F) ∉ C := hS_sing_regF C hC

      have hpfC : toGeneric (K1_13_6.partialFlow g) ∈ C := by
        have hfn : toGeneric (K1_13_6.flowNumerator gs.F g) ∈ C := hZC (gs.hF_inv g hgZ)
        have hfn_eq : toGeneric (K1_13_6.flowNumerator gs.F g) =
            toGeneric (separant gs.F) * toGeneric (K1_13_6.partialFlow g) -
              toGeneric (K1_13_6.partialFlow gs.F) * toGeneric (separant g) := by
          unfold K1_13_6.flowNumerator; simp [toGeneric, map_sub, map_mul]
        rw [hfn_eq] at hfn
        have hmul := (C.sub_mem_iff_left (C.mul_mem_left _ hsepgC)).mp hfn
        exact (hCprime.mem_or_mem hmul).resolve_left hsepFC
      have hgraphC : chartGraph g ∈ K1_13_6_2_4.cylinder C := by
        rw [chartGraph_eq]
        refine Ideal.add_mem _ (Ideal.mem_map_of_mem _ hpfC) ?_
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (C.mul_mem_left _ hsepgC))
      have hcylC_min_sep : (K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP)
          (K1_13_6_2_4.oldEmbedding (toGeneric (separant g)))).IsMinimalPrime (K1_13_6_2_4.cylinder C) := by
        have hsec_eq : K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP)
            (K1_13_6_2_4.oldEmbedding (toGeneric (separant g))) =
            K1_13_6_2_4.cylinder (divisorIdeal ZP (separant g)) := by
          simp [K1_13_6_2_4.sectionIdeal, K1_13_6_2_4.cylinder, divisorIdeal, Ideal.map_sup, Ideal.map_span]
        rw [hsec_eq]
        exact K1_13_6_2_4_4.cylinder_minimal hCmin
      have hsep_not_cylZ : K1_13_6_2_4.oldEmbedding (toGeneric (separant g)) ∉ K1_13_6_2_4.cylinder ZP := by
        intro hm
        have h1 : K1_13_6_2_4_5.substituteLast 0 (K1_13_6_2_4.oldEmbedding (toGeneric (separant g))) ∈ ZP := by
          have hle : K1_13_6_2_4.cylinder ZP ≤ ZP.comap (K1_13_6_2_4_5.substituteLast 0) := by
            rw [K1_13_6_2_4.cylinder, Ideal.map_le_iff_le_comap, Ideal.comap_comap,
              K1_13_6_2_4_5.substituteLast_old, Ideal.comap_id]
          exact hle hm
        have h1' : ((K1_13_6_2_4_5.substituteLast 0).comp K1_13_6_2_4.oldEmbedding) (toGeneric (separant g)) ∈ ZP := h1
        rw [K1_13_6_2_4_5.substituteLast_old] at h1'
        exact hsepgZ h1'
      have hcylC_dim : K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder C) 2 :=
        K1_13_6_2_4_5.dim_after_proper_cut (d := 2) hZcyl_prime hZcyl_dim hsep_not_cylZ hcylC_min_sep

      have hcylC_min_graph : (K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP) (chartGraph g)).IsMinimalPrime
          (K1_13_6_2_4.cylinder C) := by
        refine ⟨⟨hcylC_min_sep.isPrime, sup_le (Ideal.map_mono hZC)
          ((Ideal.span_singleton_le_iff_mem _).mpr hgraphC)⟩, ?_⟩
        intro Q ⟨hQprime, hQle⟩ hQC
        by_contra hne
        have hlt1 : K1_13_6_2_4.cylinder ZP < Q :=
          lt_of_le_of_ne (le_sup_left.trans hQle) fun hEq =>
            hproperG (hEq ▸ hQle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
        have hlt2 : Q < K1_13_6_2_4.cylinder C := lt_of_le_of_ne hQC fun h => hne h.symm.le

        let _ := hZcyl_prime
        let _ := hQprime
        let _ := hcylC_min_sep.isPrime
        let Rz := K1_13_6_2.GeoJets5 ⧸ K1_13_6_2_4.cylinder ZP
        let mkZ := Ideal.Quotient.mk (K1_13_6_2_4.cylinder ZP)
        let Q' : Ideal Rz := Q.map mkZ
        let C' : Ideal Rz := (K1_13_6_2_4.cylinder C).map mkZ
        have hQ'_prime : Q'.IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact le_sup_left.trans hQle)
        have hC'_prime : C'.IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact Ideal.map_mono hZC)
        have hbot_lt_Q' : (⊥ : Ideal Rz) < Q' := by
          refine lt_of_le_of_ne bot_le fun h0 => ?_
          have hle' : Q ≤ K1_13_6_2_4.cylinder ZP := by
            intro x hx
            have : mkZ x ∈ Q' := Ideal.mem_map_of_mem mkZ hx
            rw [← h0, Ideal.mem_bot] at this
            exact Ideal.Quotient.eq_zero_iff_mem.mp this
          exact hlt1.not_ge hle'
        have hQ'_lt_C' : Q' < C' := by
          refine lt_of_le_of_ne (Ideal.map_mono hQC) fun hEq => ?_
          have hle' : K1_13_6_2_4.cylinder C ≤ Q := by
            intro x hx
            have h1x : mkZ x ∈ Q' := hEq ▸ Ideal.mem_map_of_mem mkZ hx
            obtain ⟨y, hyQ, hyx⟩ := (Ideal.mem_map_iff_of_surjective mkZ Ideal.Quotient.mk_surjective).mp h1x
            have hdiff : x - y ∈ K1_13_6_2_4.cylinder ZP :=
              Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hyx, sub_self])
            have hsum := Q.add_mem ((le_sup_left.trans hQle) hdiff) hyQ
            simpa using hsum
          exact hlt2.not_ge hle'
        have hC'_min : (Ideal.span {mkZ (K1_13_6_2_4.oldEmbedding (toGeneric (separant g)))}).IsMinimalPrime C' := by
          refine ⟨⟨hC'_prime, (Ideal.span_singleton_le_iff_mem _).mpr
            (Ideal.mem_map_of_mem mkZ (hcylC_min_sep.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))⟩, ?_⟩
          intro T' ⟨hT'p, hT'le⟩ hT'C
          let T := T'.comap mkZ
          have hTp : T.IsPrime := Ideal.comap_isPrime mkZ T'
          have hTle : K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP)
              (K1_13_6_2_4.oldEmbedding (toGeneric (separant g))) ≤ T :=
            sup_le (by intro x hx; change mkZ x ∈ T'; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact T'.zero_mem)
              ((Ideal.span_singleton_le_iff_mem _).mpr (hT'le (Ideal.mem_span_singleton_self _)))
          have hTC : T ≤ K1_13_6_2_4.cylinder C := by
            intro x hx
            have h1x : mkZ x ∈ C' := hT'C hx
            obtain ⟨y, hyC, hyx⟩ := (Ideal.mem_map_iff_of_surjective mkZ Ideal.Quotient.mk_surjective).mp h1x
            have hdiff : x - y ∈ K1_13_6_2_4.cylinder ZP :=
              Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hyx, sub_self])
            have hsum := (K1_13_6_2_4.cylinder C).add_mem (Ideal.map_mono hZC hdiff) hyC
            simpa using hsum
          have hCT := hcylC_min_sep.2 ⟨hTp, hTle⟩ hTC
          exact Ideal.map_le_iff_le_comap.mpr hCT
        have hC'_ht1 : C'.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ C' hC'_min
        have hbot0 : (⊥ : Ideal Rz).height = 0 := Ideal.height_bot
        have h1' : (⊥ : Ideal Rz).height < Q'.height := Ideal.height_strict_mono_of_isPrime hbot_lt_Q'
        have h2' : Q'.height < C'.height := Ideal.height_strict_mono_of_isPrime hQ'_lt_C'
        rw [hbot0] at h1'
        have : (2 : ℕ∞) ≤ C'.height := by
          cases hq : Q'.height with
          | top => rw [hq] at h2'; exact absurd h2' (not_lt.mpr le_top)
          | coe k =>
            cases hc : C'.height with
            | top => exact le_top
            | coe m => rw [hq] at h1'; rw [hq, hc] at h2'; norm_cast at h1' h2' ⊢; omega
        exact absurd (this.trans hC'_ht1) (by decide)
      have hne_G : K1_13_6_2_4.cylinder C ≠ G := by
        intro hEq
        have hm : toGeneric (separant g) ∈ G.comap K1_13_6_2_4.oldEmbedding :=
          hEq ▸ Ideal.mem_map_of_mem _ hsepgC
        rw [chartGraphLift_comap g ZP gs.hZ_prime hsepgZ] at hm
        exact hsepgZ hm
      exact ⟨⟨hcylC_min_graph, K1_13_6_2_4.one_le_length hcylC_min_graph⟩, hcylC_dim, hne_G⟩

    let B_20 : Contact83Low48BentCycle.Family := fun i => if i = 4 then 120 • B 4 else B i
    let R_20 : Contact83Low48BentCycle.Family := fun i =>
      if i = 4 then {m | Contact83Low48BentLattice.Allowed (Contact83Low48BentLattice.Scale 120 (Contact83Low48BentSupport.lifted g0_box (taylorLen77 - 3))) m}
      else R i
    have hfin_B20 : ∀ i, Finite (B_20 i) := by
      intro i; by_cases hi : i = 4
      · subst hi
        have heq : B_20 4 = Contact83Low48BentLattice.latticePoints (Contact83Low48BentLattice.Scale 120 (Contact83Low48BentSupport.lifted g0_box (taylorLen77 - 3))) := by
          change 120 • Contact83Low48BentLattice.latticePoints (Contact83Low48BentSupport.lifted g0_box (taylorLen77 - 3)) = _
          exact latticePoints_scale (hCh 4) 120
        rw [heq]; infer_instance
      · simp only [B_20, hi, ite_false]; infer_instance
    have hDB20 : Low6969ActiveCycle.Doubled R_20 B_20 := {
      zero_mem := fun i => by
        by_cases hi : i = 4
        · subst hi; simp [R_20, Contact83Low48BentLattice.Allowed]
        · simp only [R_20, hi, ite_false]; exact hDB.zero_mem i
      pair_mem := fun i x hx y hy => by
        by_cases hi : i = 4
        · subst hi
          have heq : B_20 4 = Contact83Low48BentLattice.latticePoints (Contact83Low48BentLattice.Scale 120 (Contact83Low48BentSupport.lifted g0_box (taylorLen77 - 3))) := by
            change 120 • Contact83Low48BentLattice.latticePoints (Contact83Low48BentSupport.lifted g0_box (taylorLen77 - 3)) = _
            exact latticePoints_scale (hCh 4) 120
          rw [heq]; exact Contact83Low48BentSupport.raw_add hx hy
        · simp only [R_20, B_20, hi, ite_false] at hx hy ⊢; exact hDB.pair_mem i x hx y hy
      last_coordinate := fun v => by
        have h1 := hDB.last_coordinate v
        change Contact83Low48BentLattice.Allowed (Contact83Low48BentSupport.lifted g0_box (taylorLen77 - 3)) (Finsupp.single v 1) at h1
        change Contact83Low48BentLattice.Allowed (Contact83Low48BentLattice.Scale 120 (Contact83Low48BentSupport.lifted g0_box (taylorLen77 - 3))) (Finsupp.single v 1)
        rcases h1 with ⟨h1a, h1b, h1c, h1d⟩
        refine ⟨h1a.trans (Nat.le_mul_of_pos_left _ (by decide)),
          h1b.trans (Nat.le_mul_of_pos_left _ (by decide)),
          h1c.trans (Nat.le_mul_of_pos_left _ (by decide)),
          h1d.trans (Nat.le_mul_of_pos_left _ (by decide))⟩
    }
    have hsing_curve_bound (C : Ideal GeoJets) (hC : C ∈ S_sing) :
        ((labelsS C).card : ℚ) ≤ Contact83Low48BentCycle.mixedDegree B (K1_13_6_2_4.cylinder C) {3, 4} := by
      have hCmin := hS_sing_min C hC
      have hCprime := hCmin.isPrime
      have hsepFC := hS_sing_regF C hC
      obtain ⟨_, hcylC_dim, _⟩ := hS_sing_comp C hC
      have hcylC_prime : (K1_13_6_2_4.cylinder C).IsPrime := by
        have hsec_eq : K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP)
            (K1_13_6_2_4.oldEmbedding (toGeneric (separant g))) =
            K1_13_6_2_4.cylinder (divisorIdeal ZP (separant g)) := by
          simp [K1_13_6_2_4.sectionIdeal, K1_13_6_2_4.cylinder, divisorIdeal, Ideal.map_sup, Ideal.map_span]
        exact (K1_13_6_2_4_4.cylinder_minimal hCmin).isPrime

      obtain ⟨hFgraph_not, hCF_1, hCF_dim⟩ := chartHgraph gs.F C hCprime hsepFC (d := 1) hcylC_prime hcylC_dim
      have hCF_40 : K1_13_6_2_4.Component (K1_13_6_2_4.cylinder C) ((chartGraph gs.F) ^ 240)
          (chartGraphLift gs.F C) 240 :=
        component_section_pow_ge hcylC_prime hFgraph_not hCF_1.minimal 240 (by decide)
      have hFgraph_pow_not : (chartGraph gs.F) ^ 240 ∉ K1_13_6_2_4.cylinder C :=
        fun h => hFgraph_not (hcylC_prime.mem_of_pow_mem 240 h)

      have hFgraph_box : Contact83Low48BentSupport.Box (Contact83Low48BentSupport.graph ⟨600, 400, 100⟩) (chartGraph gs.F) :=
        (Contact83Low48BentSupport.chart_support ⟨by change 400 ≤ 600; omega, by change 3 * 100 ≤ 400; omega⟩ (by change 1 ≤ 100; omega) gs.hF_box).1
      have hFgraph40_sec : Low6969ActiveCycle.Section R 3 ((chartGraph gs.F) ^ 240) := by
        have hpow_box : ∀ n : ℕ, ∀ m ∈ ((chartGraph gs.F) ^ n).support,
            Contact83Low48BentLattice.Allowed (Contact83Low48BentLattice.Scale n (Contact83Low48BentSupport.graph ⟨600, 400, 100⟩)) m := by
          intro n; induction n with
          | zero =>
            intro m hm
            rw [pow_zero] at hm
            have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset (show m ∈ (MvPolynomial.C (1 : GeoField) : K1_13_6_2.GeoJets5).support by simpa using hm))
            subst hm0; simp [Contact83Low48BentLattice.Allowed]
          | succ n ih =>
            intro m hm
            rw [pow_succ] at hm
            obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            have ha' := ih a ha
            have hb' := hFgraph_box b hb
            simp only [Contact83Low48BentLattice.Allowed, Contact83Low48BentLattice.Scale, K1_13.Shape.scale,
              Contact83Low48BentSupport.graph, Finsupp.add_apply, Nat.add_mul, one_mul] at ha' hb' ⊢
            omega
        intro m hm
        have h40 := hpow_box 240 m hm
        simp only [Contact83Low48BentLattice.Allowed, Contact83Low48BentLattice.Scale, K1_13.Shape.scale,
          Contact83Low48BentSupport.graph] at h40
        change Contact83Low48BentLattice.Allowed (Contact83Low48BentSupport.lifted g0_box (taylorLen77 - 4)) m
        simp only [Contact83Low48BentLattice.Allowed, Contact83Low48BentSupport.lifted]
        have hk : taylorLen77 - 4 = 133668 := rfl
        rw [hk]
        have hgb : 6 ≤ g0_box.b := by omega
        have hgj : 6 ≤ g0_box.j := by omega
        have h1 : 133668 * 5 ≤ 133668 * (g0_box.b - 1) := Nat.mul_le_mul_left _ (by omega)
        have h2 : 133668 * 4 ≤ 133668 * (g0_box.j - 2) := Nat.mul_le_mul_left _ (by omega)
        have h3 : 133668 * 1 ≤ 133668 * g0_box.t := Nat.mul_le_mul_left _ hg_t
        refine ⟨by omega, by omega, by omega, le_min (by omega) (by omega)⟩
      have hcut40 := Contact83Low48BentCycle.divisorBound B hDB.double_zero hDB.double_coordinates
        (K1_13_6_2_4.cylinder C) {4} 3 hcylC_prime (by decide) hcylC_dim ((chartGraph gs.F) ^ 240)
        (fun m hm => hDB.raw_mem (hFgraph40_sec m hm))
        (Low6969ActiveCycle.square_support hDB hFgraph40_sec) hFgraph_pow_not
        {chartGraphLift gs.F C} id (fun _ => 240) (fun _ _ _ _ h => h)
        (fun Q hQ => by obtain rfl := Finset.mem_singleton.mp hQ; exact hCF_40)
      have hcut40' : (240 : ℚ) * Contact83Low48BentCycle.mixedDegree B (chartGraphLift gs.F C) {4} ≤
          Contact83Low48BentCycle.mixedDegree B (K1_13_6_2_4.cylinder C) {3, 4} := by
        simpa only [Finset.sum_singleton, id_eq, Nat.cast_ofNat] using hcut40

      obtain ⟨T_C, hTC_sub, hTC_pos, hTC_curv, hTC_dem⟩ :=
        K1_13_6_2.maximal_demand (labelsS C) s (hS_sing_nonempty C hC)
      let P1 : K1_13_6.Pieces (labelsS C) :=
        { n := 1, piece := fun _ => labelsS C, subset := fun _ => Finset.Subset.rfl, degree := fun _ => T_C.card }
      have hcard_le_2T : (labelsS C).card ≤ 2 * T_C.card := by
        have hcap := Koala6979.Part19.pieces_curve_capacity_integral_79 P1
          (hm.mono (fun γ hγ => gs.hΓ_sub (Finset.mem_filter.mp (hlabelsS_sub C hγ)).1))
          (fun _ => hTC_curv) (fun _ => hTC_pos)
        have hunion : P1.union = labelsS C := by simp [K1_13_6.Pieces.union, P1]
        have htot : P1.total = T_C.card := by simp [K1_13_6.Pieces.total, P1]
        rwa [hunion, htot] at hcap

      let U := T_C.image (fun γ => chartLiftedPoint gs.F (point γ))
      have hregF_on (γ : K) (hγ : γ ∈ labelsS C) :
          MvPolynomial.eval (point γ) (toGeneric (separant gs.F)) ≠ 0 := by
        rw [hev_actual]
        exact (map_ne_zero_iff _ hinj_g).mpr (gs.hF_reg γ (Finset.mem_filter.mp (hlabelsS_sub C hγ)).1)
      have hUcard : U.card = T_C.card := by
        apply Finset.card_image_of_injOn
        intro γ hγ δ hδ heq
        have hpt : point γ = point δ := by
          funext i
          have hz := congrFun heq i.castSucc; dsimp only at hz
          rwa [chartLiftedPoint_old gs.F (point γ) (hregF_on γ (hTC_sub hγ)),
            chartLiftedPoint_old gs.F (point δ) (hregF_on δ (hTC_sub hδ))] at hz
        exact hm.distinct (gs.hΓ_sub (Finset.mem_filter.mp (hlabelsS_sub C (hTC_sub hγ))).1)
          (gs.hΓ_sub (Finset.mem_filter.mp (hlabelsS_sub C (hTC_sub hδ))).1)
          (Polynomial.map_injective embed embed.injective (K1_13_6_2.actualPoint_injective hpt))
      have hT_bound : (T_C.card : ℚ) ≤ Contact83Low48BentCycle.mixedDegree B_20 (chartGraphLift gs.F C) {4} := by
        rw [← hUcard]
        apply Low6969ActiveCycle.point_bound hDB20 (chartGraphLift gs.F C) hCF_1.minimal.isPrime hCF_dim U
        · intro z hz
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
          have hγL := hTC_sub hγ
          obtain ⟨hγS, hCeq⟩ := (Finset.mem_filter.mp hγL).2
          exact chartLiftedPoint_mem gs.F C (point γ)
            (fun D hD => (show C ≤ markIdeal (extend (s γ)) from hCeq ▸ hassignS_le ⟨γ, hγS⟩) hD) (hregF_on γ hγL)
        · rcases hTC_dem with hone | ⟨x, a, ⟨δ, hδ, hδval⟩, heq⟩
          · exact Or.inl (by rw [hUcard, hone])
          · have hFval_sec : Low6969ActiveCycle.Section R_20 4
                (chartValuePoly taylorLen77 gs.F (taylorLen77 - 3) x a) := by
              have hbox := chartValuePoly_section (p := ⟨600, 400, 100⟩) ⟨by change 400 ≤ 600; omega, by change 3 * 100 ≤ 400; omega⟩ (by change 1 ≤ 100; omega) gs.hF_box
                taylorLen77 (taylorLen77 - 3) (by rw [htl]; omega) x a
              generalize chartValuePoly taylorLen77 gs.F (taylorLen77 - 3) x a = D_val at hbox ⊢
              intro m hm
              have h1 := hbox m hm
              simp only [Contact83Low48BentLattice.Allowed, Contact83Low48BentSupport.lifted] at h1
              dsimp only [R_20]; rw [if_pos rfl]
              change Contact83Low48BentLattice.Allowed
                (Contact83Low48BentLattice.Scale 120 (Contact83Low48BentSupport.lifted g0_box (taylorLen77 - 3))) m
              simp only [Contact83Low48BentLattice.Allowed, Contact83Low48BentLattice.Scale, K1_13.Shape.scale,
                Contact83Low48BentSupport.lifted]
              have hk : taylorLen77 - 3 = 133669 := rfl
              rw [hk] at h1 ⊢
              have hgb : 6 ≤ g0_box.b := by omega
              have hgj : 6 ≤ g0_box.j := by omega
              have hb1 : 133669 * 5 ≤ 133669 * (g0_box.b - 1) := Nat.mul_le_mul_left _ (by omega)
              have hj1 : 133669 * 4 ≤ 133669 * (g0_box.j - 2) := Nat.mul_le_mul_left _ (by omega)
              have ht1 : 133669 * 1 ≤ 133669 * g0_box.t := Nat.mul_le_mul_left _ hg_t
              have hh1 : 66835 ≤ min (1 + 133669) ((2 + 133669 * g0_box.t) / 2) :=
                le_min (by omega) (by omega)
              have h1d : m 4 ≤ 1 + 133669 := h1.2.2.2.trans (min_le_left _ _)
              refine ⟨by omega, by omega, by omega, by omega⟩
            refine Or.inr ⟨chartValuePoly taylorLen77 gs.F (taylorLen77 - 3) x a, hFval_sec, ?_, ?_⟩
            · intro hmem
              have hδZ := (Finset.mem_filter.mp (hlabelsS_sub C hδ)).1
              obtain ⟨hδS', hCeq⟩ := (Finset.mem_filter.mp hδ).2
              have h0 : MvPolynomial.eval (chartLiftedPoint gs.F (point δ))
                  (chartValuePoly taylorLen77 gs.F (taylorLen77 - 3) x a) = 0 :=
                chartLiftedPoint_mem gs.F C (point δ) (fun D hD => (show C ≤ markIdeal (extend (s δ)) from hCeq ▸ hassignS_le ⟨δ, hδS'⟩) hD)
                  (hregF_on δ hδ) hmem
              rw [chartEval_liftedPoint gs.F (point δ) (hregF_on δ hδ)] at h0
              have hFδ : atJet gs.F (extend (s δ)) = 0 := by
                have h1 := gs.hΓ_on δ hδZ gs.hF_mem
                change MvPolynomial.eval (point δ) (toGeneric gs.F) = 0 at h1
                rw [hev_actual] at h1; exact hinj_g (h1.trans (map_zero _).symm)
              exact hδval ((chartValue_section gs.F x a (s δ) (hdegΓ δ (gs.hΓ_sub hδZ)) hFδ
                (hregF_on δ hδ)).mp h0)
            · intro z hz
              obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
              have hγL := hTC_sub hγ
              have hγZ := (Finset.mem_filter.mp (hlabelsS_sub C hγL)).1
              rw [chartEval_liftedPoint gs.F (point γ) (hregF_on γ hγL)]
              have hFγ : atJet gs.F (extend (s γ)) = 0 := by
                have h1 := gs.hΓ_on γ hγZ gs.hF_mem
                change MvPolynomial.eval (point γ) (toGeneric gs.F) = 0 at h1
                rw [hev_actual] at h1; exact hinj_g (h1.trans (map_zero _).symm)
              have hvalγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
              exact (chartValue_section gs.F x a (s γ) (hdegΓ γ (gs.hΓ_sub hγZ)) hFγ
                (hregF_on γ hγL)).mpr hvalγ
      have hscale20 : Contact83Low48BentCycle.mixedDegree B_20 (chartGraphLift gs.F C) {4} =
          (120 : ℚ) * Contact83Low48BentCycle.mixedDegree B (chartGraphLift gs.F C) {4} :=
        mixedDegree_scale4_curve B hDB.double_zero 120 (by decide) B_20
          (fun i hi => by simp [B_20, hi]) (by simp [B_20]) (chartGraphLift gs.F C) hCF_dim.le
      have hcard_q : ((labelsS C).card : ℚ) ≤ 2 * (T_C.card : ℚ) := by exact_mod_cast hcard_le_2T
      linarith [hcard_q, hT_bound, hscale20, hcut40']

    have hsing_sum : (Γ_sing.card : ℚ) ≤
        ∑ C ∈ S_sing, Contact83Low48BentCycle.mixedDegree B (K1_13_6_2_4.cylinder C) {3, 4} := by
      have hcov_s : Γ_sing ⊆ S_sing.biUnion labelsS := by
        intro γ hγ
        exact Finset.mem_biUnion.mpr ⟨assignS ⟨γ, hγ⟩,
          Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩,
          Finset.mem_filter.mpr ⟨hγ, hγ, rfl⟩⟩
      have hcard_s : Γ_sing.card ≤ ∑ C ∈ S_sing, (labelsS C).card :=
        (Finset.card_le_card hcov_s).trans Finset.card_biUnion_le
      exact (by exact_mod_cast hcard_s : (Γ_sing.card : ℚ) ≤ _).trans
        (Finset.sum_le_sum fun C hC => hsing_curve_bound C hC)
    let comps : Finset (Ideal K1_13_6_2.GeoJets5) := insert G (S_sing.image K1_13_6_2_4.cylinder)
    have hG_not_in : G ∉ S_sing.image K1_13_6_2_4.cylinder := by
      intro hmem
      obtain ⟨C, hC, hEq⟩ := Finset.mem_image.mp hmem
      exact (hS_sing_comp C hC).2.2 hEq
    have hdiv_all := Contact83Low48BentCycle.divisorBound B hDB.double_zero hDB.double_coordinates
      (K1_13_6_2_4.cylinder ZP) {3, 4} 2 hZcyl_prime (by decide) hZcyl_dim (chartGraph g)
      (fun m hm => hDB.raw_mem (hbox_g m hm)) (Low6969ActiveCycle.square_support hDB hbox_g)
      hproperG comps id (fun _ => 1) (fun _ _ _ _ h => h)
      (fun Q hQ => by
        rcases Finset.mem_insert.mp hQ with rfl | hQimg
        · exact hG
        · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hQimg
          exact (hS_sing_comp C hC).1)
    have hsum_comps : (∑ Q ∈ comps, ((1 : ℕ) : ℚ) * Contact83Low48BentCycle.mixedDegree B (id Q) {3, 4}) =
        Contact83Low48BentCycle.mixedDegree B G {3, 4} +
          ∑ C ∈ S_sing, Contact83Low48BentCycle.mixedDegree B (K1_13_6_2_4.cylinder C) {3, 4} := by
      simp only [Nat.cast_one, one_mul, comps, Finset.sum_insert hG_not_in]
      congr 1
      exact Finset.sum_image (fun C₁ _ C₂ _ h => K1_13_6_2_4.cylinder_injective h)
    have hZ_q : ((Γ_of ZP).card : ℚ) = (Γ_reg.card : ℚ) + (Γ_sing.card : ℚ) := by
      exact_mod_cast hcard_split
    rw [hsum_comps] at hdiv_all; linarith [hZ_q, hreg_bound, hsing_sum, hdiv_all]

  have hcharge : (∑ ZP ∈ T_act, ((v₁ ZP * v₂ ZP * (Γ_of ZP).card : ℕ) : ℚ)) ≤
      Contact83Low48BentCycle.mixedDegree B ⊥ Finset.univ := by
    refine le_trans (Finset.sum_le_sum fun ZP hZP => ?_) hsumZ
    push_cast
    exact mul_le_mul_of_nonneg_left (hfibre ZP hZP) (by positivity)
  have hcount := (mul_le_mul_of_nonneg_left hcharge (by norm_num : (0 : ℚ) ≤ 60 * 32)).trans hbudget
  rw [hsum_eq]
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast
  have h1920 : (60 : ℚ) * 32 = 1920 := by norm_num
  rw [h1920] at hcount
  simpa only [Finset.mul_sum, Nat.cast_mul] using hcount
theorem bent_mixed_weighted_79 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Koala6979.Part19.Messages6979 w Γ s)
    (T : Finset (Ideal GeoJets)) (Γ_of : Ideal GeoJets → Finset K)
    (hgood : ∀ ZP ∈ T, GoodSurface79 hm ZP (Γ_of ZP))
    (g0_box : Shape) (g0 : GenJets)
    (hg0_irred : Irreducible g0) (hg0_t1 : 1 ≤ (shape4 g0).t) (hg0_tp : (shape4 g0).t < K1.p)
    (hg0_mem : ∀ ZP ∈ T, g0 ∈ ZP.comap genToGeo) (hg0_box : InBox (shape4 g0) g0_box)
    (hg_b : g0_box.j ≤ g0_box.b) (hg_t : 1 ≤ g0_box.t) (hg_j : 3 * g0_box.t + 3 ≤ g0_box.j)
    (f₁ f₂ : GenJets) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hrel : IsRelPrime f₁ f₂) :
    1920 * (∑ ZP ∈ T,
      orderAtPrimeGen0 (ZP.comap genToGeo) f₁ * orderAtPrimeGen0 (ZP.comap genToGeo) f₂ * (Γ_of ZP).card) ≤
      B_A g0_box (chShape (shape4 f₁)) (chShape (shape4 f₂)) := by
  refine bent_mixed_weighted_raw89 hm T Γ_of hgood g0_box g0 hg0_irred hg0_t1 hg0_tp
    hg0_mem hg0_box hg_b hg_t hg_j f₁ f₂ hf₁ hf₂ hrel _ _
    ⟨le_max_left _ _,le_rfl,le_rfl⟩ ⟨le_max_left _ _,le_rfl,le_rfl⟩ ?_
  exact bentCaps3_budget (bentCaps3_chamber hg_b hg_t hg_j
    ⟨le_max_right _ _, shape4_three_t_le_j f₁, Nat.zero_le _⟩
    ⟨le_max_right _ _, shape4_three_t_le_j f₂, Nat.zero_le _⟩)
theorem bent_mixed_weighted_89 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Koala6979.Part19.Messages6979 w Γ s)
    (T : Finset (Ideal GeoJets)) (Γ_of : Ideal GeoJets → Finset K)
    (hgood : ∀ ZP ∈ T, GoodSurface79 hm ZP (Γ_of ZP))
    (g0_box : Shape) (g0 : GenJets)
    (hg0_irred : Irreducible g0) (hg0_t1 : 1 ≤ (shape4 g0).t) (hg0_tp : (shape4 g0).t < K1.p)
    (hg0_mem : ∀ ZP ∈ T, g0 ∈ ZP.comap genToGeo) (hg0_box : InBox (shape4 g0) g0_box)
    (hg_b : g0_box.j ≤ g0_box.b) (hg_t : 1 ≤ g0_box.t) (hg_j : 3 * g0_box.t + 3 ≤ g0_box.j)
    (f₁ f₂ : GenJets) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hrel : IsRelPrime f₁ f₂)
    (q:Shape) (hbox₂:InBox (shape4 f₂) q) (hqj:q.j ≤ q.b) (hqt:3*q.t ≤ q.j) :
    1920 * (∑ ZP ∈ T,
      orderAtPrimeGen0 (ZP.comap genToGeo) f₁ * orderAtPrimeGen0 (ZP.comap genToGeo) f₂ * (Γ_of ZP).card) ≤
      B_A g0_box (shape4 f₁) q := by
  exact bent_mixed_weighted_raw89 hm T Γ_of hgood g0_box g0 hg0_irred hg0_t1 hg0_tp
    hg0_mem hg0_box hg_b hg_t hg_j f₁ f₂ hf₁ hf₂ hrel (shape4 f₁) q
    ⟨le_rfl,le_rfl,le_rfl⟩ hbox₂ (bentCaps3_budget89 hg_b hg_t hg_j
      (shape4_j_le_two_b_add_t f₁) (shape4_three_t_le_j f₁) hqj hqt)
theorem row3_lift_79 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Koala6979.Part19.Messages6979 w Γ s)
    (T : Finset (Ideal GeoJets)) (Γ_of : Ideal GeoJets → Finset K)
    (hgood : ∀ ZP ∈ T, GoodSurface79 hm ZP (Γ_of ZP))
    (hcard2 : ∀ ZP ∈ T, 2 ≤ (Γ_of ZP).card)
    (g0 : GenJets) (hg0_irred : Irreducible g0) (hg0_t0 : (shape4 g0).t = 0)
    (hg0_mem : ∀ ZP ∈ T, g0 ∈ ZP.comap genToGeo)
    (hb : (shape4 g0).b < K1.p) (hT : T ≠ ∅) :
    ∃ g1 : GenJets, Irreducible g1 ∧
      ((shape4 g1).b ≤ (shape4 g0).b + 1 ∧ (shape4 g1).j ≤ (shape4 g0).j + 1 ∧
        (shape4 g1).t = 1) ∧
      (∀ ZP ∈ T, g1 ∈ ZP.comap genToGeo ∧ MvPolynomial.pderiv 3 g1 ∉ ZP.comap genToGeo) ∧
      IsRelPrime g1 g0 := by
  classical
  obtain ⟨ZP0, hZP0⟩ := Finset.nonempty_iff_ne_empty.mpr hT
  let gs0 := hgood ZP0 hZP0
  have hpair2 (ZP : Ideal GeoJets) (hZP : ZP ∈ T) :
      ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, γ₁ ≠ γ₂ ∧ ZP ≤ markIdeal (extend (s γ₁)) ∧ ZP ≤ markIdeal (extend (s γ₂)) := by
    obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := Finset.one_lt_card.mp (show 1 < (Γ_of ZP).card by have := hcard2 ZP hZP; omega)
    exact ⟨γ₁, (hgood ZP hZP).hΓ_sub hγ₁, γ₂, (hgood ZP hZP).hΓ_sub hγ₂, hne,
      (hgood ZP hZP).hΓ_on γ₁ hγ₁, (hgood ZP hZP).hΓ_on γ₂ hγ₂⟩
  let _ : ZP0.IsPrime := gs0.hZ_prime
  set b := (shape4 g0).b
  set j := (shape4 g0).j

  obtain ⟨G0, u0, hG0_irred, hu0, htoGen_G0, hsupp_G0, hsh_G0⟩ := clearDenom_irred_genToRow4 hg0_irred
  have hG0_3 : G0.degreeOf 3 = 0 := by change (shape G0).t = 0; rw [hsh_G0]; exact hg0_t0
  have hG0_2_pos : 1 ≤ G0.degreeOf 2 := by
    by_contra h0
    have hG0_2 : G0.degreeOf 2 = 0 := by omega
    have hg0_2 : g0.degreeOf 2 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, ← hsupp_G0, ← MvPolynomial.degreeOf_eq_sup]; exact hG0_2
    have hg0_3 : g0.degreeOf 3 = 0 := hg0_t0
    have hg0_1_lt : g0.degreeOf 1 < K1.p := by
      have h1 : g0.degreeOf 1 ≤ b := by
        rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
        have hle : m.sum (fun _ e => e) ≤ g0.totalDegree := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ e => e) hm
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at hle
        have hbe : g0.totalDegree = b := rfl
        omega
      exact h1.trans_lt hb
    exact row2_impossible_on_invariant_79 hm gs0.hZ_ht gs0.hF_mem gs0.hF_sep gs0.hF_inv (hpair2 ZP0 hZP0)
      hg0_irred.ne_zero (hg0_mem ZP0 hZP0) hg0_2 hg0_3 hg0_1_lt
  have hG0_2_lt_p : G0.degreeOf 2 < K1.p := by
    have h1 : G0.degreeOf 2 ≤ b := by
      rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
      have hle : m.sum (fun _ e => e) ≤ G0.totalDegree := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun _ e => e) hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at hle
      have hbe : G0.totalDegree = b := by change (shape G0).b = b; rw [hsh_G0]
      omega
    exact h1.trans_lt hb

  have hg0_2_eq : g0.degreeOf 2 = G0.degreeOf 2 := by
    rw [MvPolynomial.degreeOf_eq_sup, ← hsupp_G0, ← MvPolynomial.degreeOf_eq_sup]
  have hpd2_g0_ne : MvPolynomial.pderiv 2 g0 ≠ 0 := by
    have hne : g0.support.Nonempty := MvPolynomial.support_nonempty.mpr hg0_irred.ne_zero
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image g0.support (fun u => u 2) hne
    have hm2 : m 2 = g0.degreeOf 2 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact le_antisymm (Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 2) hm) (Finset.sup_le hmax)
    intro h0
    have hc := congrArg (fun U : GenJets => U.coeff (m - Finsupp.single (2 : Fin 4) 1)) h0
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hc
    have hadd : m - Finsupp.single (2 : Fin 4) 1 + Finsupp.single (2 : Fin 4) 1 = m := by
      ext i; by_cases hi : i = 2
      · subst hi; simp; omega
      · simp [Finsupp.single_eq_of_ne hi]
    rw [hadd] at hc
    have hm2_ne : (((((m - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2) + 1 : ℕ) : GenericField)) ≠ 0 := by
      have hval : ((m - Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) 2) + 1 = G0.degreeOf 2 := by
        simp; omega
      rw [hval]
      have h1 : algebraMap (Polynomial Geom) GenericField (Polynomial.C ((G0.degreeOf 2 : ℕ) : Geom)) =
          ((G0.degreeOf 2 : ℕ) : GenericField) := by simp
      rw [← h1]
      refine (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr ?_
      refine Polynomial.C_ne_zero.mpr fun hz => ?_
      have hdvd := (CharP.cast_eq_zero_iff Geom K1.p (G0.degreeOf 2)).mp hz
      have := Nat.le_of_dvd (by omega) hdvd; omega
    exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hm2_ne) hc
  have hrel_pd2 : IsRelPrime g0 (MvPolynomial.pderiv 2 g0) := by
    apply hg0_irred.isRelPrime_iff_not_dvd.mpr
    rintro ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h => hpd2_g0_ne (by simp [hq, h])
    have hmul := Koala6978.Jet4.Subcase2bCore.weightedTotalDegree_mul_eq (Pi.single (2 : Fin 4) 1) hg0_irred.ne_zero hq0
    rw [← hq, MvPolynomial.weightedTotalDegree_piSingle, MvPolynomial.weightedTotalDegree_piSingle, MvPolynomial.weightedTotalDegree_piSingle] at hmul
    have hlt := MvPolynomial.degreeOf_pderiv_le_sub_one (2 : Fin 4) g0
    omega

  have hpd2_not_Z (ZP : Ideal GeoJets) (hZP : ZP ∈ T) : genToGeo (MvPolynomial.pderiv 2 g0) ∉ ZP := by
    intro hmem
    let gs := hgood ZP hZP
    let _ : ZP.IsPrime := gs.hZ_prime
    have hht3 := noncyl_comap3_height_le_one gs.hZ_prime gs.hZ_ht gs.hF_mem gs.hF_sep
    let incl3 : MvPolynomial (Fin 3) GeoField →+* GeoJets := (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4)).toRingHom
    let Z3 := ZP.comap incl3
    have hZ3p : Z3.IsPrime := Ideal.comap_isPrime incl3 ZP
    let proj3 : GeoJets →+* MvPolynomial (Fin 3) GeoField :=
      MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 (fun i => MvPolynomial.X i))
    have hincl_proj (U : GeoJets) (hU3 : U.degreeOf 3 = 0) : incl3 (proj3 U) = U := by
      conv_rhs => rw [U.as_sum]
      conv_lhs => rw [U.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm3 : m 3 = 0 := by
        have := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
        rw [← MvPolynomial.degreeOf_eq_sup] at this; omega
      have hproj_m : proj3 (MvPolynomial.monomial m (U.coeff m)) =
          MvPolynomial.C (U.coeff m) * (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) := by
        dsimp only [proj3]
        rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four]
        change MvPolynomial.C (U.coeff m) * (Fin.lastCases (0 : MvPolynomial (Fin 3) GeoField) MvPolynomial.X (Fin.castSucc 0) ^ m 0 *
          Fin.lastCases (0 : MvPolynomial (Fin 3) GeoField) MvPolynomial.X (Fin.castSucc 1) ^ m 1 *
          Fin.lastCases (0 : MvPolynomial (Fin 3) GeoField) MvPolynomial.X (Fin.castSucc 2) ^ m 2 *
          Fin.lastCases (0 : MvPolynomial (Fin 3) GeoField) MvPolynomial.X (Fin.last 3) ^ m 3) = _
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hm3, pow_zero, mul_one]
      rw [hproj_m, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      simp only [incl3, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.rename_X]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four, hm3, pow_zero, mul_one]
      rfl
    have hg0_geo3 : (genToGeo g0).degreeOf 3 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, support_genToGeo, ← MvPolynomial.degreeOf_eq_sup]; exact hg0_t0
    have hpd2_geo3 : (genToGeo (MvPolynomial.pderiv 2 g0)).degreeOf 3 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, support_genToGeo, ← MvPolynomial.degreeOf_eq_sup]
      exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hg0_t0.le)
    let a3 := proj3 (genToGeo g0)
    let b3 := proj3 (genToGeo (MvPolynomial.pderiv 2 g0))
    have ha3_Z3 : a3 ∈ Z3 := by change incl3 a3 ∈ ZP; rw [hincl_proj _ hg0_geo3]; exact hg0_mem ZP hZP
    have hb3_Z3 : b3 ∈ Z3 := by change incl3 b3 ∈ ZP; rw [hincl_proj _ hpd2_geo3]; exact hmem
    have ha3_ne : a3 ≠ 0 := fun h0 => hg0_irred.ne_zero (genToGeo_injective
      (by rw [← hincl_proj _ hg0_geo3]; change incl3 a3 = genToGeo 0; rw [h0, map_zero, map_zero]))
    have hex_p3 : ∃ p3 : MvPolynomial (Fin 3) GeoField, Prime p3 ∧ p3 ∣ a3 ∧ p3 ∈ Z3 := by
      have hgen : ∀ x : MvPolynomial (Fin 3) GeoField, x ≠ 0 → x ∈ Z3 → ∃ p3, Prime p3 ∧ p3 ∣ x ∧ p3 ∈ Z3 := by
        intro x hx0 hxZ
        induction x using UniqueFactorizationMonoid.induction_on_prime with
        | h₁ => exact (hx0 rfl).elim
        | h₂ u hu => exact (hZ3p.ne_top (Z3.eq_top_of_isUnit_mem hxZ hu)).elim
        | h₃ c p hc0 hp ih =>
          rcases hZ3p.mem_or_mem hxZ with hpZ | hcZ
          · exact ⟨p, hp, dvd_mul_right p c, hpZ⟩
          · obtain ⟨q, hq, hqc, hqZ⟩ := ih hc0 hcZ
            exact ⟨q, hq, hqc.trans (dvd_mul_left c p), hqZ⟩
      exact hgen a3 ha3_ne ha3_Z3
    obtain ⟨p3, hp3, hp3_a3, hp3_Z3⟩ := hex_p3
    have hp3_eq : Ideal.span {p3} = Z3 := by
      let _ := hZ3p
      have hp3_p : (Ideal.span {p3}).IsPrime := (Ideal.span_singleton_prime hp3.ne_zero).mpr hp3
      have hle : Ideal.span {p3} ≤ Z3 := (Ideal.span_singleton_le_iff_mem _).mpr hp3_Z3
      by_contra hne
      have hlt1 : (⊥ : Ideal (MvPolynomial (Fin 3) GeoField)) < Ideal.span {p3} :=
        lt_of_le_of_ne bot_le fun h0 => hp3.ne_zero (Ideal.mem_bot.mp (h0.symm ▸ Ideal.mem_span_singleton_self p3))
      have hlt2 : Ideal.span {p3} < Z3 := lt_of_le_of_ne hle hne
      have h1 := Ideal.height_strict_mono_of_isPrime hlt1
      have h2 := Ideal.height_strict_mono_of_isPrime hlt2
      have hbot0 : (⊥ : Ideal (MvPolynomial (Fin 3) GeoField)).height = 0 := by
        exact Ideal.height_bot
      rw [hbot0] at h1
      have hge2 : (2 : ℕ∞) ≤ Z3.height := by
        cases hq : (Ideal.span {p3}).height with
        | top => rw [hq] at h2; exact absurd h2 (not_lt.mpr le_top)
        | coe k =>
          cases hz : Z3.height with
          | top => exact le_top
          | coe m => rw [hq] at h1; rw [hq, hz] at h2; norm_cast at h1 h2 ⊢; omega
      exact absurd (hge2.trans hht3) (by decide)
    have hp3_b3 : p3 ∣ b3 := Ideal.mem_span_singleton.mp (hp3_eq ▸ hb3_Z3)
    have hincl_p3_nu : ¬ IsUnit (incl3 p3) := by
      intro hu
      have h1 := hu.map proj3
      have hpi : proj3 (incl3 p3) = p3 := by
        have hgen : ∀ u : MvPolynomial (Fin 3) GeoField, proj3 (incl3 u) = u := by
          intro u
          induction u using MvPolynomial.induction_on with
          | C c =>
            change proj3 (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4) (MvPolynomial.C c)) = MvPolynomial.C c
            simp [proj3, MvPolynomial.rename_C]
          | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]
          | mul_X x i ihx =>
            rw [map_mul, map_mul, ihx]
            congr 1
            change proj3 (MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4) (MvPolynomial.X i)) = MvPolynomial.X i
            simp [proj3, MvPolynomial.rename_X, Fin.lastCases_castSucc]
        exact hgen p3
      rw [hpi] at h1
      exact hp3.not_isUnit h1
    have hd1 : incl3 p3 ∣ genToGeo g0 := by rw [← hincl_proj _ hg0_geo3]; exact map_dvd incl3 hp3_a3
    have hd2 : incl3 p3 ∣ genToGeo (MvPolynomial.pderiv 2 g0) := by
      rw [← hincl_proj _ hpd2_geo3]; exact map_dvd incl3 hp3_b3
    exact hincl_p3_nu (isRelPrime_genToGeo hg0_irred.ne_zero hpd2_g0_ne hrel_pd2 hd1 hd2)

  let H : Row 4 := K1_13_6.partialFlow G0
  let h_gen : GenJets := toGen H

  let R_H : Row 4 := K1_13_6.coefficientDerivative G0 +
    MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X 1 * MvPolynomial.pderiv 0 G0 +
    MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.X 2 * MvPolynomial.pderiv 1 G0
  have hH_eq : H = R_H + MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.X 3 * MvPolynomial.pderiv 2 G0 := by
    dsimp only [H, R_H]
    unfold K1_13_6.partialFlow
    rw [Fin.sum_univ_three]
    have hcast2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
    have hsucc2 : ((2 : Fin 3).succ : Fin 4) = 3 := rfl
    simp only [hcast2, hsucc2, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Nat.zero_add, Nat.reduceAdd,
      Nat.cast_one, Nat.cast_ofNat]
    rw [← add_assoc, ← add_assoc]
  have hRH_deg3 : R_H.degreeOf 3 = 0 := by
    have hcd3 : (K1_13_6.coefficientDerivative G0).degreeOf 3 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => Nat.le_of_eq ?_)
      unfold K1_13_6.coefficientDerivative at hm
      obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      have h1 : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
      have hle := Finset.le_sup (f := fun v : Fin 4 →₀ ℕ => v 3) hu
      rw [← MvPolynomial.degreeOf_eq_sup, hG0_3] at hle; rw [h1]; omega
    dsimp only [R_H]
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le ?_ ?_))
    · refine (MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le hcd3.le ?_)
      refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
      have h1 : (MvPolynomial.C (Polynomial.C (1 : Geom)) * MvPolynomial.X (1 : Fin 4) : Row 4).degreeOf 3 = 0 := by
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_)
        rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide
      have h2' := (MvPolynomial.degreeOf_pderiv_le (0 : Fin 4) 3 G0).trans hG0_3.le
      omega
    · refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
      have h1 : (MvPolynomial.C (Polynomial.C (2 : Geom)) * MvPolynomial.X (2 : Fin 4) : Row 4).degreeOf 3 = 0 := by
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_)
        rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; decide
      have h2' := (MvPolynomial.degreeOf_pderiv_le (1 : Fin 4) 3 G0).trans hG0_3.le
      omega
  have hpd2_G0_deg3 : (MvPolynomial.pderiv (2 : Fin 4) G0).degreeOf 3 = 0 :=
    Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_pderiv_le _ _ _).trans hG0_3.le)

  have hH_shape : (shape4 h_gen).b ≤ b + 1 ∧ (shape4 h_gen).j ≤ j + 1 ∧ (shape4 h_gen).t = 1 := by
    have hsh_eq : shape4 h_gen = shape H := shape4_toGen H
    rw [hsh_eq]
    have hG0_b : G0.totalDegree = b := by change (shape G0).b = b; rw [hsh_G0]
    have hG0_j : indexDegree G0 = j := by change (shape G0).j = j; rw [hsh_G0]
    have hdeg_le_b : H.totalDegree ≤ b + 1 := by
      have hcd_b : (K1_13_6.coefficientDerivative G0).totalDegree ≤ b := by
        rw [← hG0_b]; unfold MvPolynomial.totalDegree
        refine Finset.sup_le fun m hm => ?_
        unfold K1_13_6.coefficientDerivative at hm
        obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
        have h1 : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
        exact h1 ▸ Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hu
      have hterm_b (c : Geom) (i k : Fin 4) :
          (MvPolynomial.C (Polynomial.C c) * MvPolynomial.X k * MvPolynomial.pderiv i G0 : Row 4).totalDegree ≤ b + 1 := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (MvPolynomial.C (Polynomial.C c) * MvPolynomial.X k : Row 4).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
        have h2 : (MvPolynomial.pderiv i G0).totalDegree ≤ b := by
          rw [← hG0_b]; unfold MvPolynomial.totalDegree
          refine Finset.sup_le fun m hm => ?_
          have hmem : m + Finsupp.single i 1 ∈ G0.support := by
            rw [MvPolynomial.mem_support_iff] at hm ⊢; rw [MvPolynomial.coeff_pderiv] at hm; exact left_ne_zero_of_mul hm
          have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hmem
          have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
            fin_cases i <;> simp [Fin.sum_univ_four] <;> omega
          omega
        omega
      rw [hH_eq]; dsimp only [R_H]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le (hcd_b.trans (Nat.le_succ b)) (hterm_b 1 0 1)))
          (hterm_b 2 1 2)))
        (hterm_b 3 2 3))
    have hdeg_le_j : indexDegree H ≤ j + 1 := by
      have hwt_add (U V : Row 4) : indexDegree (U + V) ≤ max (indexDegree U) (indexDegree V) := by
        unfold indexDegree; refine Finset.sup_le fun m hm => ?_
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · exact le_max_of_le_left (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) h1)
        · exact le_max_of_le_right (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) h2)
      have hcd_j : indexDegree (K1_13_6.coefficientDerivative G0) ≤ j := by
        rw [← hG0_j]; unfold indexDegree
        refine Finset.sup_le fun m hm => ?_
        unfold K1_13_6.coefficientDerivative at hm
        obtain ⟨u, hu, hmu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
        have h1 : m = u := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmu)
        exact h1 ▸ Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i a => i.val * a) hu
      have hterm_j (c : Geom) (i : Fin 3) :
          indexDegree (MvPolynomial.C (Polynomial.C c) * MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc G0 : Row 4) ≤ j + 1 := by
        rw [← hG0_j]; unfold indexDegree
        refine Finset.sup_le fun m hm => ?_
        obtain ⟨a, ha, d, hd, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
        obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ ha)
        have ha1_0 : a1 = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset ha1)
        have ha2_x : a2 = Finsupp.single i.succ 1 := by rw [MvPolynomial.support_X] at ha2; exact Finset.mem_singleton.mp ha2
        subst ha1_0; subst ha2_x; simp only [zero_add]
        have hmem : d + Finsupp.single i.castSucc 1 ∈ G0.support := by
          rw [MvPolynomial.mem_support_iff] at hd ⊢; rw [MvPolynomial.coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
        have hle := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun k a => k.val * a) hmem
        have hs1 : (Finsupp.single i.succ 1 + d).sum (fun k a => k.val * a) =
            d.sum (fun k a => k.val * a) + i.succ.val := by
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
          fin_cases i <;> simp [Fin.sum_univ_four] <;> omega
        have hs2 : (d + Finsupp.single i.castSucc 1).sum (fun k a => k.val * a) =
            d.sum (fun k a => k.val * a) + i.castSucc.val := by
          rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
          fin_cases i <;> simp [Fin.sum_univ_four] <;> omega
        have hval : i.succ.val = i.castSucc.val + 1 := Fin.val_succ i
        rw [hs2] at hle; rw [hs1]; omega
      rw [hH_eq]; dsimp only [R_H]
      exact (hwt_add _ _).trans (max_le
        ((hwt_add _ _).trans (max_le
          ((hwt_add _ _).trans (max_le (hcd_j.trans (Nat.le_succ j)) (hterm_j 1 0)))
          (hterm_j 2 1)))
        (hterm_j 3 2))
    have hdeg_t1 : H.degreeOf 3 = 1 := by
      have hle1 : H.degreeOf 3 ≤ 1 := by
        rw [hH_eq]
        refine (MvPolynomial.degreeOf_add_le 3 _ _).trans (max_le (by omega) ?_)
        refine (MvPolynomial.degreeOf_mul_le 3 _ _).trans ?_
        have h1 : (MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.X (3 : Fin 4) : Row 4).degreeOf 3 ≤ 1 :=
          (MvPolynomial.degreeOf_mul_le 3 _ _).trans (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; simp)
        omega
      have hge1 : 1 ≤ H.degreeOf 3 := by
        have hpd2_G0_ne : MvPolynomial.pderiv (2 : Fin 4) G0 ≠ 0 := by
          intro h0
          have h1 : toGen (MvPolynomial.pderiv (2 : Fin 4) G0) = 0 := by rw [h0, map_zero]
          have h2 : toGen (MvPolynomial.pderiv (2 : Fin 4) G0) = MvPolynomial.C u0 * MvPolynomial.pderiv (2 : Fin 4) g0 := by
            change MvPolynomial.map _ (MvPolynomial.pderiv 2 G0) = _
            rw [← MvPolynomial.pderiv_map]
            change MvPolynomial.pderiv 2 (toGen G0) = _
            rw [htoGen_G0, Derivation.leibniz, MvPolynomial.pderiv_C]; simp [smul_eq_mul, mul_comm]
          rw [h2] at h1
          exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr hu0) hpd2_g0_ne h1
        obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hpd2_G0_ne
        have hm3 : m 3 = 0 := by
          have := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
          rw [← MvPolynomial.degreeOf_eq_sup, hpd2_G0_deg3] at this; omega
        have hmem_H : m + Finsupp.single (3 : Fin 4) 1 ∈ H.support := by
          rw [MvPolynomial.mem_support_iff, hH_eq, MvPolynomial.coeff_add]
          have hR0 : R_H.coeff (m + Finsupp.single (3 : Fin 4) 1) = 0 := by
            apply MvPolynomial.notMem_support_iff.mp; intro hmr
            have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hmr
            rw [← MvPolynomial.degreeOf_eq_sup, hRH_deg3] at hle
            have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
            omega
          rw [hR0, zero_add, mul_assoc, MvPolynomial.coeff_C_mul]
          have hX3 : (MvPolynomial.X (3 : Fin 4) * MvPolynomial.pderiv (2 : Fin 4) G0).coeff (m + Finsupp.single 3 1) =
              (MvPolynomial.pderiv (2 : Fin 4) G0).coeff m := by
            rw [mul_comm, MvPolynomial.coeff_mul_X]
          rw [hX3]
          have h3_ne : (Polynomial.C (3 : Geom) : Polynomial Geom) ≠ 0 := by
            refine Polynomial.C_ne_zero.mpr fun hz => ?_
            have hdvd := (CharP.cast_eq_zero_iff Geom K1.p 3).mp hz
            have := Nat.le_of_dvd (by decide) hdvd; exact absurd this (by decide)
          exact mul_ne_zero h3_ne (MvPolynomial.mem_support_iff.mp hm)
        have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hmem_H
        rw [← MvPolynomial.degreeOf_eq_sup] at hle
        have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
        omega
      exact le_antisymm hle1 hge1
    exact ⟨hdeg_le_b, hdeg_le_j, hdeg_t1⟩
  have hh_ne : h_gen ≠ 0 := fun h0 => by
    have := hH_shape.2.2; rw [h0, Koala6978.Jet4.Subcase2bSound.shape4_zero] at this; exact absurd this (by decide)

  have hlead_eq : MvPolynomial.pderiv 3 h_gen = MvPolynomial.C (3 * u0) * MvPolynomial.pderiv 2 g0 := by
    have h1 : MvPolynomial.pderiv 3 h_gen = toGen (MvPolynomial.pderiv 3 H) := by
      change MvPolynomial.pderiv 3 (MvPolynomial.map _ H) = MvPolynomial.map _ (MvPolynomial.pderiv 3 H)
      exact MvPolynomial.pderiv_map
    have hpd3_RH : MvPolynomial.pderiv 3 R_H = 0 := by
      apply MvPolynomial.ext; intro (m : Fin 4 →₀ ℕ); rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      have h0 : R_H.coeff (m + Finsupp.single 3 1) = 0 := by
        apply MvPolynomial.notMem_support_iff.mp; intro hm
        have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
        rw [← MvPolynomial.degreeOf_eq_sup, hRH_deg3] at hle
        have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
        omega
      simp [h0]
    have hpd3_pd2 : MvPolynomial.pderiv 3 (MvPolynomial.pderiv 2 G0) = 0 := by
      apply MvPolynomial.ext; intro (m : Fin 4 →₀ ℕ); rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      have h0 : (MvPolynomial.pderiv 2 G0).coeff (m + Finsupp.single 3 1) = 0 := by
        apply MvPolynomial.notMem_support_iff.mp; intro hm
        have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
        rw [← MvPolynomial.degreeOf_eq_sup, hpd2_G0_deg3] at hle
        have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
        omega
      simp [h0]
    have hpd3_H : MvPolynomial.pderiv 3 H = MvPolynomial.C (Polynomial.C (3 : Geom)) * MvPolynomial.pderiv 2 G0 := by
      rw [hH_eq, map_add, hpd3_RH, zero_add, Derivation.leibniz, Derivation.leibniz,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self, hpd3_pd2]
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]; exact mul_comm _ _
    rw [h1, hpd3_H, map_mul]
    have h2 : toGen (MvPolynomial.pderiv 2 G0) = MvPolynomial.C u0 * MvPolynomial.pderiv 2 g0 := by
      change MvPolynomial.map _ (MvPolynomial.pderiv 2 G0) = _
      rw [← MvPolynomial.pderiv_map]; change MvPolynomial.pderiv 2 (toGen G0) = _
      rw [htoGen_G0, Derivation.leibniz, MvPolynomial.pderiv_C]
      simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
    have h3c : toGen (MvPolynomial.C (Polynomial.C (3 : Geom))) = MvPolynomial.C (3 : GenericField) := by
      simp [toGen, Polynomial.C_ofNat, map_ofNat]
    rw [h3c, h2, ← mul_assoc, ← MvPolynomial.C_mul]

  have hex_fac : ∀ f : GenJets, f ≠ 0 → (shape4 f).t = 1 →
      ∃ g1 q_rem : GenJets, Irreducible g1 ∧ (shape4 g1).t = 1 ∧ f = g1 * q_rem ∧ (shape4 q_rem).t = 0 := by
    intro f hf0
    induction f using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (hf0 rfl).elim
    | h₂ u hu =>
      intro ht1
      rw [Koala6978.Jet4.Subcase2bSound.shape4_eq_zero_of_isUnit hu] at ht1
      exact absurd ht1 (by decide)
    | h₃ a p ha0 hp ih =>
      intro ht1
      have hmul := shape4_mul_eq hp.ne_zero ha0
      rw [ht1] at hmul
      by_cases hp1 : (shape4 p).t = 1
      · exact ⟨p, a, hp.irreducible, hp1, rfl, by omega⟩
      · have hp0 : (shape4 p).t = 0 := by omega
        have ha1 : (shape4 a).t = 1 := by omega
        obtain ⟨g1, q_rem, hg1, hg1t, rfl, hqt⟩ := ih ha0 ha1
        refine ⟨g1, p * q_rem, hg1, hg1t, by ring, ?_⟩
        have hq0 : q_rem ≠ 0 := fun h => ha0 (by simp [h])
        have hm := shape4_mul_eq hp.ne_zero hq0
        omega
  obtain ⟨g1, q_rem, hg1_irred, hg1_t1, hh_fac, hq_t0⟩ := hex_fac h_gen hh_ne hH_shape.2.2
  have hq_ne : q_rem ≠ 0 := fun h => hh_ne (by simp [hh_fac, h])
  have hg1_shape : (shape4 g1).b ≤ b + 1 ∧ (shape4 g1).j ≤ j + 1 ∧ (shape4 g1).t = 1 := by
    have hmul := shape4_mul_eq (k := GenericField) hg1_irred.ne_zero hq_ne
    rw [← hh_fac] at hmul
    exact ⟨by omega, by omega, hg1_t1⟩

  have hq_dvd_pd3 : q_rem ∣ MvPolynomial.pderiv 3 h_gen := by
    have hpd3_q : MvPolynomial.pderiv 3 q_rem = 0 := by
      apply MvPolynomial.ext; intro (m : Fin 4 →₀ ℕ); rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      have h0 : q_rem.coeff (m + Finsupp.single 3 1) = 0 := by
        apply MvPolynomial.notMem_support_iff.mp; intro hm
        have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) hm
        rw [← MvPolynomial.degreeOf_eq_sup] at hle
        change _ ≤ (shape4 q_rem).t at hle; rw [hq_t0] at hle
        have : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by simp
        omega
      simp [h0]
    rw [hh_fac, Derivation.leibniz, hpd3_q, smul_zero, zero_add, smul_eq_mul]
    exact dvd_mul_right q_rem _
  have hg1_mem : ∀ ZP ∈ T, g1 ∈ ZP.comap genToGeo ∧
      MvPolynomial.pderiv 3 g1 ∉ ZP.comap genToGeo := by
    intro ZP hZP
    let gs := hgood ZP hZP
    let _ : ZP.IsPrime := gs.hZ_prime
    have hG0_Z : toGeneric G0 ∈ ZP := by
      rw [← genToGeo_comp_toGen, htoGen_G0, map_mul]
      exact ZP.mul_mem_left _ (hg0_mem ZP hZP)
    have hH_Z : toGeneric H ∈ ZP := partialFlow_mem_of_invariant gs.hF_sep gs.hF_inv hG0_Z hG0_3
    have hh_Z : genToGeo h_gen ∈ ZP := by simpa only [h_gen, genToGeo_comp_toGen] using hH_Z
    rw [hh_fac, map_mul] at hh_Z
    have hdTop : genToGeo (MvPolynomial.pderiv 3 h_gen) ∉ ZP := by
      intro hpd3_Z
      rw [hlead_eq, map_mul] at hpd3_Z
      have h3u_ne : (3 : GenericField) * u0 ≠ 0 := by
        refine mul_ne_zero ?_ hu0
        have h1 : algebraMap (Polynomial Geom) GenericField (Polynomial.C ((3 : ℕ) : Geom)) = (3 : GenericField) := by simp [Polynomial.C_ofNat, map_ofNat]
        rw [← h1]
        refine (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr ?_
        refine Polynomial.C_ne_zero.mpr fun hz => ?_
        have hdvd := (CharP.cast_eq_zero_iff Geom K1.p 3).mp hz
        have := Nat.le_of_dvd (by decide) hdvd; exact absurd this (by decide)
      have hc_not_Z : genToGeo (MvPolynomial.C (3 * u0)) ∉ ZP := by
        simp only [genToGeo, MvPolynomial.map_C]
        intro hmem
        exact gs.hZ_prime.ne_top (ZP.eq_top_of_isUnit_mem hmem
          ((isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap GenericField GeoField).injective).mpr h3u_ne)).map MvPolynomial.C))
      exact hpd2_not_Z ZP hZP ((gs.hZ_prime.mem_or_mem hpd3_Z).resolve_left hc_not_Z)
    have hq_not_Z : genToGeo q_rem ∉ ZP := by
      intro hqZ
      obtain ⟨w_q, hw_q⟩ := hq_dvd_pd3
      apply hdTop
      rw [hw_q, map_mul]
      exact ZP.mul_mem_right _ hqZ
    have hgZ : genToGeo g1 ∈ ZP := (gs.hZ_prime.mem_or_mem hh_Z).resolve_right hq_not_Z
    refine ⟨hgZ, fun hbad => hdTop ?_⟩
    rw [hh_fac, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    exact ZP.add_mem (ZP.mul_mem_right _ hbad) (ZP.mul_mem_right _ hgZ)

  have hrel_10 : IsRelPrime g1 g0 := by
    apply hg1_irred.isRelPrime_iff_not_dvd.mpr
    rintro ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h => hg0_irred.ne_zero (by rw [h, mul_zero] at hq; exact hq)
    have hmul := shape4_mul_eq (k := GenericField) hg1_irred.ne_zero hq0
    rw [← hq] at hmul; omega
  exact ⟨g1, hg1_irred, hg1_shape, hg1_mem, hrel_10⟩
end BentMixedWeighted
end
end Koala6978.Jet4.Subcase2b
end

#print axioms Koala6978.Jet4.Subcase2b.bent_mixed_weighted_79
#print axioms Koala6978.Jet4.Subcase2b.row3_lift_79
#print axioms Koala6978.Jet4.Subcase2b.simpleCut_iff_of_invariant_2b

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
namespace Koala6978.Jet4.Subcase2b
noncomputable section
open Polynomial MvPolynomial Finset
open P3 (I K)
open K1_13 (Geom Row Shape shape InBox extend embed atJet indexDegree)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant intersectionIdeal divisorIdeal Invariant markIdeal)
open Koala6978.Jet4.Descent (taylorLen77 orderAtPrime mem_maxPow_orderAtPrime le_orderAtPrime_of_mem_maxPow cycleLength_ge_mul_orderAtPrime canonical_chart_of_irred_on_noncyl noncyl_comap3_height_le_one)
open Koala6978.Jet4.Subcase2bCore (shape4 shape4_mul_eq MemSymbolicPower B_A)
open Koala6978.Jet4.Subcase2bCertBase (chShape)
open Koala6978.Jet4.Subcase2bSound (shape4_three_t_le_j shape4_j_le_two_b_add_t)
open scoped BigOperators
open scoped Pointwise

private theorem num_mod91 {p : Shape} {g : Row 4} {a : K1_13_6_2.GeoJets5} {P : Ideal K1_13_6_2.GeoJets5}
    (h:Jet91.Support g p a P) {k:ℕ} :
    K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g k) ∈ Jet91.shadow g p a P k := by
  have he : K1_13_6_2_2.padded g k (k+4) = K1_13_6_2_2.numerator g k := by
    rw [K1_13_6_2_2.padded,dite_eq_right (by omega : ¬k+4<4)]
    simp [K1_13_6_2_2.denominator]
  rw [← he]
  exact (h.2.2 k).2 _ le_rfl

private theorem val_mod91 {p : Shape} {g : Row 4} {a : K1_13_6_2.GeoJets5} {P : Ideal K1_13_6_2.GeoJets5}
    (h:Jet91.Support g p a P) (M k:ℕ) (hk:M≤k+5) (x y:K) :
    chartValuePoly M g k x y ∈ Jet91.shadow g p a P k := by
  have mulC (c:GeoField) (D:K1_13_6_2.GeoJets5) (hd:D∈Jet91.shadow g p a P k) :
      MvPolynomial.C c * D ∈ Jet91.shadow g p a P k := by
    simpa only [Algebra.smul_def,MvPolynomial.algebraMap_eq] using Submodule.smul_mem _ c hd
  unfold chartValuePoly
  apply Submodule.sub_mem
  · apply Submodule.sum_mem
    intro i hi
    have := Finset.mem_range.mp hi
    exact mulC _ _ ((h.2.2 k).2 i (by omega))
  · exact mulC _ _ (h.2.2 k).1

set_option linter.constructorNameAsVariable false in
theorem bent_mixed_weighted_raw91 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Koala6979.Part19.Messages6979 w Γ s)
    (T : Finset (Ideal GeoJets)) (Γ_of : Ideal GeoJets → Finset K)
    (hgood : ∀ ZP ∈ T, GoodSurface79 hm ZP (Γ_of ZP))
    (g0_box : Shape) (g0 : GenJets)
    (hg0_irred : Irreducible g0) (hg0_t1 : 1 ≤ (shape4 g0).t) (hg0_tp : (shape4 g0).t < K1.p)
    (hg0_mem : ∀ ZP ∈ T, g0 ∈ ZP.comap genToGeo) (hg0_box : InBox (shape4 g0) g0_box)
    (hg_b : g0_box.j ≤ g0_box.b) (hg_t2 : 2 ≤ g0_box.t) (hg_j : 3 * g0_box.t + 3 ≤ g0_box.j)
    (f₁ f₂ : GenJets) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hrel : IsRelPrime f₁ f₂)
    (p₁ p₂:Shape) (hbox₁: InBox (shape4 f₁) p₁) (hbox₂: InBox (shape4 f₂) p₂)
    (Tgt:ℕ)
    (hbudget:1920*PolyCycle91.mixedDegree
      (Jet91.forms (Jet91.delta g0_box) 1 (Jet91.caps g0_box p₁ p₂)) ⊥ Finset.univ ≤ (Tgt:ℚ))
    (hexists : ∀ {p:Shape} {g:Row 4}, p.j≤p.b → 3*p.t+3≤p.j → 2≤p.t →
      InBox (shape g) p → ∀ C:Ideal K1_13_6_2.GeoJets5,C.IsPrime → ∃a:K1_13_6_2.GeoJets5,Jet91.Support g p a C) :
    1920 * (∑ ZP ∈ T,
      orderAtPrimeGen0 (ZP.comap genToGeo) f₁ * orderAtPrimeGen0 (ZP.comap genToGeo) f₂ * (Γ_of ZP).card) ≤
      Tgt := by
  classical

  obtain ⟨G0, u0, hG0_irred, hu0, htoGen_G0, _, hsh_G0⟩ := clearDenom_irred_genToRow4 hg0_irred
  obtain ⟨F₁, c₁, hF₁_ne, hc₁, htoGen_F₁, _, hsh_F₁⟩ := clearDenom_genToRow4 hf₁
  obtain ⟨F₂, c₂, hF₂_ne, hc₂, htoGen_F₂, _, hsh_F₂⟩ := clearDenom_genToRow4 hf₂
  have hG0_t1 : 1 ≤ (shape G0).t := hsh_G0 ▸ hg0_t1
  have hG0_tp : (shape G0).t < K1.p := hsh_G0 ▸ hg0_tp
  have hG0_box : InBox (shape G0) g0_box := hsh_G0 ▸ hg0_box
  have hG0_mem : ∀ ZP ∈ T, toGeneric G0 ∈ ZP := by
    intro ZP hZP
    rw [← genToGeo_comp_toGen, htoGen_G0, map_mul]
    exact ZP.mul_mem_left _ (hg0_mem ZP hZP)
  have hc1_unit : IsUnit (MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c₁)) : GeoJets) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap GenericField GeoField).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc₁))).map MvPolynomial.C
  have hc2_unit : IsUnit (MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c₂)) : GeoJets) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap GenericField GeoField).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc₂))).map MvPolynomial.C
  have htoGeneric_F₁ : toGeneric F₁ =
      MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c₁)) * genToGeo f₁ := by
    rw [← genToGeo_comp_toGen, htoGen_F₁, map_mul]; simp only [genToGeo, MvPolynomial.map_C]
  have htoGeneric_F₂ : toGeneric F₂ =
      MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c₂)) * genToGeo f₂ := by
    rw [← genToGeo_comp_toGen, htoGen_F₂, map_mul]; simp only [genToGeo, MvPolynomial.map_C]
  have hrel_geo : IsRelPrime (toGeneric F₁) (toGeneric F₂) := by
    rw [htoGeneric_F₁, htoGeneric_F₂]
    intro d hd1 hd2
    exact isRelPrime_genToGeo hf₁ hf₂ hrel
      (hc1_unit.dvd_mul_left.mp hd1) (hc2_unit.dvd_mul_left.mp hd2)
  have hF₁_geo_ne : toGeneric F₁ ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero hF₁_ne

  have hg_t : 1≤g0_box.t := by omega
  let D := Jet91.caps g0_box p₁ p₂
  let A := Jet91.delta g0_box
  let R := Jet91.raws A 1 D
  let B := Jet91.forms A 1 D
  have hDB : PolyCycle91.Doubled R B := Jet91.caps_doubled (Jet91.base_one _) p₁ p₂
  have hF₁_inbox : InBox (shape F₁) p₁ := by rw [hsh_F₁];exact hbox₁
  have hF₂_inbox : InBox (shape F₂) p₂ := by rw [hsh_F₂];exact hbox₂
  have hF₁_sec : PolyCycle91.Section R 0 (K1_13_6_2_4.oldEmbedding (toGeneric F₁)) :=
    Jet91.section_low (W:=⟨p₁,0,0⟩) (Contact83Low48BentCycle.old_section hF₁_inbox)
  have hF₂_sec : PolyCycle91.Section R 1 (K1_13_6_2_4.oldEmbedding (toGeneric F₂)) :=
    Jet91.section_low (W:=⟨p₂,0,0⟩) (Contact83Low48BentCycle.old_section hF₂_inbox)
  let v₁ (ZP : Ideal GeoJets) : ℕ := orderAtPrimeGen0 (ZP.comap genToGeo) f₁
  let v₂ (ZP : Ideal GeoJets) : ℕ := orderAtPrimeGen0 (ZP.comap genToGeo) f₂
  let T_act : Finset (Ideal GeoJets) := T.filter (fun ZP => 1 ≤ v₁ ZP ∧ 1 ≤ v₂ ZP)
  have hsum_eq : (∑ ZP ∈ T, v₁ ZP * v₂ ZP * (Γ_of ZP).card) =
      ∑ ZP ∈ T_act, v₁ ZP * v₂ ZP * (Γ_of ZP).card := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ T) fun ZP hZP hnot => ?_
    simp only [T_act, Finset.mem_filter, not_and_or, not_le] at hnot
    rcases hnot with h1 | h2 | h3
    · exact (h1 hZP).elim
    · have : v₁ ZP = 0 := by omega
      simp [this]
    · have : v₂ ZP = 0 := by omega
      simp [this]

  let A0 := K1_13_6_2_4.sectionIdeal ⊥ (K1_13_6_2_4.oldEmbedding (toGeneric F₁))
  let J0 := K1_13_6_2_4.sectionIdeal A0 (K1_13_6_2_4.oldEmbedding (toGeneric F₂))
  obtain ⟨hregF₂, hAlg⟩ := cylinder_comparison_of_isRelPrime F₁ F₂ hF₁_geo_ne hrel_geo
  have hregF₁ : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal K1_13_6_2.GeoJets5)
      (K1_13_6_2_4.oldEmbedding (toGeneric F₁))) := by
    apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
    exact (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne hF₁_geo_ne
  have hA0dim : K1_13_6_2_4.DimLE A0 4 := K1_13_6_2_4.dim_le_after_section hregF₁ K1_13_6_2_4.ambient_dim
  have hJ0dim : K1_13_6_2_4.DimLE J0 3 := K1_13_6_2_4.dim_le_after_section hregF₂ hA0dim
  have hgeom (ZP : Ideal GeoJets) (hZP : ZP ∈ T_act) :
      (K1_13_6_2_4.cylinder ZP).IsPrime ∧ K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder ZP) 3 ∧
      ∃ hc : J0.IsMinimalPrime (K1_13_6_2_4.cylinder ZP),
        ((v₁ ZP * v₂ ZP : ℕ) : ℕ∞) ≤ K1_13_6_2_4.LengthAt J0 (K1_13_6_2_4.cylinder ZP) hc.isPrime := by
    obtain ⟨hZT, hv1, hv2⟩ := Finset.mem_filter.mp hZP
    let gs := hgood ZP hZT
    let _ : ZP.IsPrime := gs.hZ_prime
    have : (ZP.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo ZP
    have hv1_eq : v₁ ZP = orderAtPrimeGen (ZP.comap genToGeo) f₁ := orderAtPrimeGen0_of_isPrime f₁
    have hv2_eq : v₂ ZP = orderAtPrimeGen (ZP.comap genToGeo) f₂ := orderAtPrimeGen0_of_isPrime f₂
    have hf₁_mem : f₁ ∈ ZP.comap genToGeo := by
      by_contra hnot
      have := orderAtPrimeGen_zero_of_not_mem (P := ZP.comap genToGeo) hnot
      omega
    have hf₂_mem : f₂ ∈ ZP.comap genToGeo := by
      by_contra hnot
      have := orderAtPrimeGen_zero_of_not_mem (P := ZP.comap genToGeo) hnot
      omega
    have hF₁_Z : toGeneric F₁ ∈ ZP := by rw [htoGeneric_F₁]; exact ZP.mul_mem_left _ hf₁_mem
    have hF₂_Z : toGeneric F₂ ∈ ZP := by rw [htoGeneric_F₂]; exact ZP.mul_mem_left _ hf₂_mem
    have hmin : (intersectionIdeal F₁ F₂).IsMinimalPrime ZP :=
      isMinimalPrime_span_pair_of_height_two gs.hZ_prime gs.hZ_ht hF₁_geo_ne hrel_geo hF₁_Z hF₂_Z
    have hlen_ord : ((v₁ ZP * v₂ ZP : ℕ) : ℕ∞) ≤
        K1_13_6.cycleLength (intersectionIdeal F₁ F₂) ZP hmin.isPrime := by
      have hv1_le : v₁ ZP ≤ orderAtPrime ZP (toGeneric F₁) := by
        rw [hv1_eq]
        calc orderAtPrimeGen (ZP.comap genToGeo) f₁ ≤ orderAtPrime ZP (genToGeo f₁) := orderAtPrimeGen_le_geo ZP f₁
          _ ≤ orderAtPrime ZP (toGeneric F₁) := by
            rw [htoGeneric_F₁]
            apply le_orderAtPrime_of_mem_maxPow ZP (by rw [← htoGeneric_F₁]; exact hF₁_geo_ne)
            rw [map_mul]
            exact Ideal.mul_mem_left _ _ (mem_maxPow_orderAtPrime ZP
              ((map_ne_zero_iff _ genToGeo_injective).mpr hf₁))
      have hv2_le : v₂ ZP ≤ orderAtPrime ZP (toGeneric F₂) := by
        rw [hv2_eq]
        calc orderAtPrimeGen (ZP.comap genToGeo) f₂ ≤ orderAtPrime ZP (genToGeo f₂) := orderAtPrimeGen_le_geo ZP f₂
          _ ≤ orderAtPrime ZP (toGeneric F₂) := by
            rw [htoGeneric_F₂]
            apply le_orderAtPrime_of_mem_maxPow ZP (by rw [← htoGeneric_F₂]; exact K1_13_6_3_6.toGeneric_ne_zero hF₂_ne)
            rw [map_mul]
            exact Ideal.mul_mem_left _ _ (mem_maxPow_orderAtPrime ZP
              ((map_ne_zero_iff _ genToGeo_injective).mpr hf₂))
      have hmul_le : v₁ ZP * v₂ ZP ≤ orderAtPrime ZP (toGeneric F₁) * orderAtPrime ZP (toGeneric F₂) :=
        Nat.mul_le_mul hv1_le hv2_le
      have hcl := cycleLength_ge_mul_orderAtPrime ZP gs.hZ_prime gs.hZ_ht F₁ F₂
        hF₁_geo_ne (K1_13_6_3_6.toGeneric_ne_zero hF₂_ne)
      exact (Nat.cast_le.mpr hmul_le).trans hcl
    obtain ⟨hdim, hc, hle⟩ := hAlg ZP hmin
    exact ⟨hc.isPrime, hdim, hc, hlen_ord.trans hle⟩
  have hsumZ : (∑ ZP ∈ T_act, ((v₁ ZP * v₂ ZP : ℕ) : ℚ) * PolyCycle91.mixedDegree B (K1_13_6_2_4.cylinder ZP) {2, 3, 4}) ≤
      PolyCycle91.mixedDegree B ⊥ Finset.univ := by
    have hs := PolyCycle91.cycleComparison B hDB.double_zero hDB.double_coordinates J0 {2, 3, 4}
      hJ0dim T_act K1_13_6_2_4.cylinder (fun ZP => v₁ ZP * v₂ ZP) K1_13_6_2_4.cylinder_injective.injOn
      (fun ZP hZP => (hgeom ZP hZP).2.2)
    have hcutF₂ := PolyCycle91.properCut B hDB.double_zero A0 {2, 3, 4} 1 (by decide) hA0dim
      (K1_13_6_2_4.oldEmbedding (toGeneric F₂))
      (hDB.section hF₂_sec) (PolyCycle91.square_support hDB hF₂_sec) hregF₂
    have hcutF₁ := PolyCycle91.properCut B hDB.double_zero ⊥ {1, 2, 3, 4} 0 (by decide)
      K1_13_6_2_4.ambient_dim (K1_13_6_2_4.oldEmbedding (toGeneric F₁))
      (hDB.section hF₁_sec) (PolyCycle91.square_support hDB hF₁_sec) hregF₁
    have hall : (insert (0 : Fin 5) {1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
    rw [hall] at hcutF₁
    exact hs.trans (hcutF₂.trans hcutF₁)

  have hfibre (ZP : Ideal GeoJets) (hZP : ZP ∈ T_act) :
      ((Γ_of ZP).card : ℚ) ≤ PolyCycle91.mixedDegree B (K1_13_6_2_4.cylinder ZP) {2, 3, 4} := by
    have hZT : ZP ∈ T := (Finset.mem_filter.mp hZP).1
    let gs := hgood ZP hZT
    let _ : ZP.IsPrime := gs.hZ_prime
    obtain ⟨hZcyl_prime, hZcyl_dim, _⟩ := hgeom ZP hZP
    obtain ⟨r, _, hchart⟩ := canonical_chart_of_irred_on_noncyl gs.hZ_prime gs.hZ_ht
      gs.hF_mem gs.hF_sep hG0_irred hG0_t1 hG0_tp (hG0_mem ZP hZT)
    let g : Row 4 := (separant^[r]) G0
    have hgZ : toGeneric g ∈ ZP := hchart.2.1 r le_rfl
    have hsepgZ : toGeneric (separant g) ∉ ZP := hchart.2.2
    have hg_inbox : InBox (shape g) g0_box := by
      have hiter : ∀ k : ℕ, InBox (shape ((separant^[k]) G0)) (shape G0) := by
        intro k; induction k with
        | zero => exact ⟨le_rfl, le_rfl, le_rfl⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          refine ⟨?_, ?_, ?_⟩
          · change (separant ((separant^[k]) G0)).totalDegree ≤ G0.totalDegree
            simpa only [← Function.iterate_succ_apply'] using P0_9_6_3.iterate_separant_degree G0 (k + 1)
          · change indexDegree (MvPolynomial.pderiv 3 ((separant^[k]) G0)) ≤ indexDegree G0
            refine (Finset.sup_le fun m hm => ?_).trans ih.2.1
            have hmem : m + Finsupp.single (3 : Fin 4) 1 ∈ ((separant^[k]) G0).support := by
              rw [MvPolynomial.mem_support_iff] at hm ⊢
              rw [MvPolynomial.coeff_pderiv] at hm; exact left_ne_zero_of_mul hm
            have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun i a => i.val * a) hmem
            have hadd : (m + Finsupp.single (3 : Fin 4) 1).sum (fun i a => i.val * a) =
                m.sum (fun i a => i.val * a) + 3 := by
              rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
              simp only [Fin.sum_univ_four, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
            have hle' : m.sum (fun i a => i.val * a) + 3 ≤
                ((separant^[k]) G0).support.sup (fun u => u.sum fun i a => i.val * a) := hadd ▸ hle
            change m.sum (fun i a => i.val * a) ≤ ((separant^[k]) G0).support.sup (fun u => u.sum fun i a => i.val * a)
            omega
          · change (MvPolynomial.pderiv 3 ((separant^[k]) G0)).degreeOf 3 ≤ G0.degreeOf 3
            exact ((MvPolynomial.degreeOf_pderiv_le_sub_one 3 _).trans (Nat.sub_le _ _)).trans ih.2.2
      have h1 := hiter r
      exact ⟨h1.1.trans hG0_box.1, h1.2.1.trans hG0_box.2.1, h1.2.2.trans hG0_box.2.2⟩
    have htl : taylorLen77 = 133672 := rfl
    obtain ⟨aux,haux⟩ := hexists hg_b hg_j hg_t2 hg_inbox _ hZcyl_prime
    have hcyl := Jet91.cylinder_mix hg_b hg_j hg_t2 p₁ p₂ ZP hZcyl_prime haux.1 haux.2.1 {2,3,4}
    change _ ≤ PolyCycle91.mixedDegree (Jet91.forms (Jet91.delta g0_box) 1
      (Jet91.caps g0_box p₁ p₂)) (K1_13_6_2_4.cylinder ZP) {2,3,4}
    rw [← hcyl]
    let R := Jet91.raws A aux D
    let B := Jet91.forms A aux D
    have hDB : PolyCycle91.Doubled R B := Jet91.caps_doubled haux.1 p₁ p₂
    have hcs_g := Contact83Low48BentSupport.chart_support ⟨hg_b, by omega⟩ hg_t hg_inbox
    have hbox_g : PolyCycle91.Section R 2 (chartGraph g) :=
      Jet91.section_low (W:=Jet91.gamma g0_box) hcs_g.1
    have hmem_g_not : toGeneric (K1_13_6.membershipTest g) ∉ ZP := by
      have htr := (invariant_and_jet_transfer_2b gs.hZ_prime gs.hF_mem gs.hF_sep gs.hF_inv hgZ hsepgZ).2 K1_13.taylorLength
      exact mt htr.mp gs.hF_noncont

    let Γ_reg := (Γ_of ZP).filter (fun γ => atJet (separant g) (extend (s γ)) ≠ 0)
    let Γ_sing := (Γ_of ZP).filter (fun γ => atJet (separant g) (extend (s γ)) = 0)
    have hcard_split : (Γ_of ZP).card = Γ_reg.card + Γ_sing.card := by
      have := Finset.card_filter_add_card_filter_not (s := Γ_of ZP)
        (p := fun γ => atJet (separant g) (extend (s γ)) ≠ 0)
      simpa only [Γ_reg, Γ_sing, not_not] using this.symm
    let point (γ : K) := K1_13_6_2.actualPoint (extend (s γ))
    have hdegΓ (γ : K) (hγ : γ ∈ Γ) : (s γ).natDegree < taylorLen77 :=
      (hm.degree γ hγ).trans_lt (by decide : 133474 < taylorLen77)
    have hinj_g : Function.Injective K1_13_6.genericCoeffs :=
      (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
    have hev_actual (U : Row 4) (γ : K) :
        MvPolynomial.eval (point γ) (toGeneric U) = K1_13_6.genericCoeffs (atJet U (extend (s γ))) :=
      (MvPolynomial.map_eval K1_13_6.genericCoeffs (K1_13.jet (extend (s γ))) U).symm

    let G := chartGraphLift g ZP
    obtain ⟨hproperG, hG, hGdim⟩ := chartHgraph g ZP gs.hZ_prime hsepgZ (d := 2) hZcyl_prime hZcyl_dim
    have hE_sec : Jet91.localSec R 3 G
        (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 4))) := by
      have h : Jet91.localSec R 3 (K1_13_6_2_4.sectionIdeal
           (K1_13_6_2_4.cylinder ZP) (chartGraph g))
           (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 4))) :=
        num_mod91 haux
      exact h.mono hG.minimal.le
    have hH_sec : Jet91.localSec R 4 G
        (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 3))) := by
      have h : Jet91.localSec R 4 (K1_13_6_2_4.sectionIdeal
           (K1_13_6_2_4.cylinder ZP) (chartGraph g))
           (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 3))) :=
        num_mod91 haux
      exact h.mono hG.minimal.le
    have hV_sec (x y:K) :
        Jet91.localSec R 4 G (chartValuePoly taylorLen77 g (taylorLen77 - 3) x y) := by
      have h : Jet91.localSec R 4 (K1_13_6_2_4.sectionIdeal
           (K1_13_6_2_4.cylinder ZP) (chartGraph g))
           (chartValuePoly taylorLen77 g (taylorLen77 - 3) x y) :=
        val_mod91 haux taylorLen77 (taylorLen77 - 3) (by decide) x y
      exact h.mono hG.minimal.le
    have hreg_bound : (Γ_reg.card : ℚ) ≤ PolyCycle91.mixedDegree B G {3, 4} := by
      by_cases hne_reg : Γ_reg.Nonempty
      ·
        have hexC (γ : K) (hγ : γ ∈ Γ_reg) :
            ∃ C : Ideal GeoJets, (divisorIdeal ZP (K1_13_6.membershipTest g)).IsMinimalPrime C ∧
              C ≤ markIdeal (extend (s γ)) := by
          obtain ⟨hγZ, hsepgγ⟩ := Finset.mem_filter.mp hγ
          have hgγ : atJet g (extend (s γ)) = 0 := by
            have h0 := gs.hΓ_on γ hγZ hgZ
            change MvPolynomial.eval (point γ) (toGeneric g) = 0 at h0
            rw [hev_actual] at h0; exact hinj_g (h0.trans (map_zero _).symm)
          have hmemγ : toGeneric (K1_13_6.membershipTest g) ∈ markIdeal (extend (s γ)) := by
            change MvPolynomial.eval (point γ) (toGeneric (K1_13_6.membershipTest g)) = 0
            rw [hev_actual, K1_13_6.membershipTest, K1_13_6.eval_jetNumerator _ _ hgγ]
            have hder0 : (Polynomial.derivative^[K1_13.taylorLength]) (extend (s γ)) = 0 :=
              Polynomial.iterate_derivative_eq_zero (by
                rw [Polynomial.natDegree_map]; exact hdegΓ γ (gs.hΓ_sub hγZ))
            rw [hder0, mul_zero, map_zero]
          have hle_div : divisorIdeal ZP (K1_13_6.membershipTest g) ≤ markIdeal (extend (s γ)) :=
            sup_le (gs.hΓ_on γ hγZ) ((Ideal.span_singleton_le_iff_mem _).mpr hmemγ)
          have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
          exact Ideal.exists_minimalPrimes_le hle_div
        let assignC (γ : Γ_reg) : Ideal GeoJets := Classical.choose (hexC γ.val γ.property)
        have hassignC_min (γ : Γ_reg) := (Classical.choose_spec (hexC γ.val γ.property)).1
        have hassignC_le (γ : Γ_reg) := (Classical.choose_spec (hexC γ.val γ.property)).2
        let curves := Γ_reg.attach.image assignC
        let labels (C : Ideal GeoJets) : Finset K :=
          Γ_reg.filter (fun γ => ∃ h : γ ∈ Γ_reg, assignC ⟨γ, h⟩ = C)
        have hlabel_sub (C : Ideal GeoJets) : labels C ⊆ Γ_reg := Finset.filter_subset _ _
        have hcurves_min (C : Ideal GeoJets) (hC : C ∈ curves) :
            (divisorIdeal ZP (K1_13_6.membershipTest g)).IsMinimalPrime C := by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC; exact hassignC_min γ
        have hcurves_nonempty (C : Ideal GeoJets) (hC : C ∈ curves) : (labels C).Nonempty := by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
          exact ⟨γ.val, Finset.mem_filter.mpr ⟨γ.property, γ.property, rfl⟩⟩
        have hcurves_reg (C : Ideal GeoJets) (hC : C ∈ curves) : toGeneric (separant g) ∉ C := by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
          intro hmem
          have h0 := hassignC_le γ hmem
          change MvPolynomial.eval (point γ.val) (toGeneric (separant g)) = 0 at h0
          rw [hev_actual] at h0
          exact (Finset.mem_filter.mp γ.property).2 (hinj_g (h0.trans (map_zero _).symm))
        have hcurves_regF (C : Ideal GeoJets) (hC : C ∈ curves) : toGeneric (separant gs.F) ∉ C := by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
          intro hmem
          have h0 := hassignC_le γ hmem
          change MvPolynomial.eval (point γ.val) (toGeneric (separant gs.F)) = 0 at h0
          rw [hev_actual] at h0
          exact gs.hF_reg γ.val (Finset.mem_filter.mp γ.property).1 (hinj_g (h0.trans (map_zero _).symm))
        let E := K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 4))
        let H := K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 3))
        have hE_assoc : Associated (chartOnGraph g E) (chartLocalMap g (toGeneric (K1_13_6.membershipTest g))) := by
          have hk : K1_13.taylorLength = taylorLen77 - 4 + 4 := rfl
          unfold K1_13_6.membershipTest; rw [hk]
          exact chartNum_associated g (taylorLen77 - 4)
        have hH_assoc : Associated (chartOnGraph g H) (chartLocalMap g (toGeneric (K1_13_6.nextTest g))) := by
          have hk : K1_13.taylorLength + 1 = taylorLen77 - 3 + 4 := rfl
          unfold K1_13_6.nextTest; rw [hk]
          exact chartNum_associated g (taylorLen77 - 3)
        let wtC (C : Ideal GeoJets) : ℕ :=
          if hC : C ∈ curves then
            if K1_13_6.cycleLength (divisorIdeal ZP (K1_13_6.membershipTest g)) C (hcurves_min C hC).isPrime = 1
            then 1 else 2
          else 2
        let isSimpleC (C : Ideal GeoJets) : Prop :=
          ∃ hC : C ∈ curves,
            K1_13_6.cycleLength (divisorIdeal ZP (K1_13_6.membershipTest g)) C (hcurves_min C hC).isPrime = 1
        have havailable (C : Ideal GeoJets) : ∃ D ⊆ labels C,
            (isSimpleC C → D = labels C) ∧
            (C ∈ curves → ¬ isSimpleC C → 0 < D.card ∧ K1_13_6.CurveSections (labels C) s D.card ∧
              K1_13_6_2.Demand (labels C) s D) := by
          by_cases hs : isSimpleC C
          · exact ⟨labels C, Finset.Subset.rfl, fun _ => rfl, fun _ hn => (hn hs).elim⟩
          by_cases hC : C ∈ curves
          · obtain ⟨D, hsub, hd⟩ := K1_13_6_2.maximal_demand (labels C) s (hcurves_nonempty C hC)
            exact ⟨D, hsub, fun h => (hs h).elim, fun _ _ => hd⟩
          · exact ⟨∅, Finset.empty_subset _, fun h => (hs h).elim, fun h _ => (hC h).elim⟩
        choose demanded demand_sub demand_simple demand_multiple using havailable
        have hE_not_G : E ∉ G := by
          obtain ⟨C0, hC0⟩ := curves.nonempty_of_ne_empty (by
            obtain ⟨γ0, hγ0⟩ := hne_reg
            exact Finset.Nonempty.ne_empty ⟨assignC ⟨γ0, hγ0⟩, Finset.mem_image.mpr ⟨⟨γ0, hγ0⟩, Finset.mem_attach _ _, rfl⟩⟩)
          exact (chartHmember g ZP C0 gs.hZ_prime hsepgZ hmem_g_not (hcurves_min C0 hC0)
            (hcurves_reg C0 hC0) hG.minimal.isPrime hGdim hE_assoc).1
        have hinj_lift : Set.InjOn (chartGraphLift g) (curves : Set (Ideal GeoJets)) := by
          intro C₁ hC₁ C₂ hC₂ heq
          rw [← chartGraphLift_comap g C₁ (hcurves_min C₁ hC₁).isPrime (hcurves_reg C₁ hC₁),
            ← chartGraphLift_comap g C₂ (hcurves_min C₂ hC₂).isPrime (hcurves_reg C₂ hC₂)]
          exact congrArg (Ideal.comap K1_13_6_2_4.oldEmbedding) heq
        have hC_bound (C : Ideal GeoJets) (hC : C ∈ curves) :
            ((demanded C).card : ℚ) ≤ PolyCycle91.mixedDegree B (chartGraphLift g C) {4} := by
          have hmem_res := chartHmember g ZP C gs.hZ_prime hsepgZ hmem_g_not (hcurves_min C hC)
            (hcurves_reg C hC) hG.minimal.isPrime hGdim hE_assoc
          let U := (demanded C).image (fun γ => chartLiftedPoint g (point γ))
          have hreg_on (γ : K) (hγ : γ ∈ labels C) :
              MvPolynomial.eval (point γ) (toGeneric (separant g)) ≠ 0 := by
            rw [hev_actual]
            exact (map_ne_zero_iff _ hinj_g).mpr (Finset.mem_filter.mp (hlabel_sub C hγ)).2
          have hUcard : U.card = (demanded C).card := by
            apply Finset.card_image_of_injOn
            intro γ hγ δ hδ heq
            have hpt : point γ = point δ := by
              funext i
              have hz := congrFun heq i.castSucc; dsimp only at hz
              rwa [chartLiftedPoint_old g (point γ) (hreg_on γ (demand_sub C hγ)),
                chartLiftedPoint_old g (point δ) (hreg_on δ (demand_sub C hδ))] at hz
            exact hm.distinct (gs.hΓ_sub (Finset.mem_filter.mp (hlabel_sub C (demand_sub C hγ))).1)
              (gs.hΓ_sub (Finset.mem_filter.mp (hlabel_sub C (demand_sub C hδ))).1)
              (Polynomial.map_injective embed embed.injective (K1_13_6_2.actualPoint_injective hpt))
          rw [← hUcard]
          have hge : G ≤ chartGraphLift g C :=
            (show G ≤ K1_13_6_2_4.sectionIdeal G E from le_sup_left).trans
              hmem_res.2.1.minimal.le
          apply Jet91.point_local hDB (chartGraphLift g C) hmem_res.2.1.minimal.isPrime hmem_res.2.2 U
          · intro z hz
            obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
            have hγL := demand_sub C hγ
            obtain ⟨hγR, hCeq⟩ := (Finset.mem_filter.mp hγL).2
            exact chartLiftedPoint_mem g C (point γ)
              (fun D hD => (show C ≤ markIdeal (extend (s γ)) from hCeq ▸ hassignC_le ⟨γ, hγR⟩) hD) (hreg_on γ hγL)
          · by_cases hs : isSimpleC C
            ·
              obtain ⟨_, hlen1⟩ := hs
              have hnext_not : toGeneric (K1_13_6.nextTest g) ∉ C := by
                intro hnextC
                have hsg : K1_13_6_3.SimpleCut g ZP C := ⟨hmem_g_not, hcurves_min C hC, hlen1, hnextC⟩
                have hsF : K1_13_6_3.SimpleCut gs.F ZP C :=
                  (simpleCut_iff_of_invariant_2b gs.hZ_prime (hcurves_min C hC).isPrime
                    (le_sup_left.trans (hcurves_min C hC).le) gs.hF_mem (hcurves_regF C hC)
                    gs.hF_inv hgZ (hcurves_reg C hC)).mp hsg
                obtain ⟨γ, hγ⟩ := hcurves_nonempty C hC
                obtain ⟨hγR, hCeq⟩ := (Finset.mem_filter.mp hγ).2
                exact gs.hF_noSimple γ (Finset.mem_filter.mp hγR).1 C hsF (fun D hD => (show C ≤ markIdeal (extend (s γ)) from hCeq ▸ hassignC_le ⟨γ, hγR⟩) hD)
              have hH_not : H ∉ chartGraphLift g C := by
                intro hmem
                have hloc : chartLocalMap g (toGeneric (K1_13_6.nextTest g)) ∈ C.map (chartLocalMap g) :=
                  (C.map (chartLocalMap g)).mem_of_dvd hH_assoc.dvd hmem
                have hold : K1_13_6_2_4.oldEmbedding (toGeneric (K1_13_6.nextTest g)) ∈ chartGraphLift g C := by
                  change chartOnGraph g (K1_13_6_2_4.oldEmbedding _) ∈ C.map (chartLocalMap g)
                  rw [chartOnGraph_old]; exact hloc
                exact hnext_not (chartGraphLift_comap g C (hcurves_min C hC).isPrime (hcurves_reg C hC) ▸ hold)
              refine Or.inr ⟨H, hH_sec.mono hge, hH_not, fun z hz => ?_⟩
              obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
              have hγL := demand_sub C hγ
              have hγR := hlabel_sub C hγL
              have hγZ := (Finset.mem_filter.mp hγR).1
              rw [chartEval_liftedPoint g (point γ) (hreg_on γ hγL)]
              have hgγ : atJet g (extend (s γ)) = 0 := by
                have h0 := gs.hΓ_on γ hγZ hgZ
                change MvPolynomial.eval (point γ) (toGeneric g) = 0 at h0
                rw [hev_actual] at h0; exact hinj_g (h0.trans (map_zero _).symm)
              have hnext0 : MvPolynomial.eval (point γ) (toGeneric (K1_13_6.nextTest g)) = 0 := by
                rw [hev_actual, K1_13_6.nextTest, K1_13_6.eval_jetNumerator _ _ hgγ]
                have hder0 : (Polynomial.derivative^[K1_13.taylorLength + 1]) (extend (s γ)) = 0 :=
                  Polynomial.iterate_derivative_eq_zero (by
                    rw [Polynomial.natDegree_map]; have htl' : K1_13.taylorLength = taylorLen77 := rfl; have := hdegΓ γ (gs.hΓ_sub hγZ); omega)
                rw [hder0, mul_zero, map_zero]
              obtain ⟨u, hu⟩ := hH_assoc
              have h1 := congrArg (chartRegEval g (point γ) (hreg_on γ hγL)) hu
              rw [map_mul, chartRegEval_localMap, hnext0] at h1
              have hune : chartRegEval g (point γ) (hreg_on γ hγL) u ≠ 0 :=
                (u.isUnit.map (chartRegEval g (point γ) (hreg_on γ hγL))).ne_zero
              exact (mul_eq_zero.mp h1).resolve_right hune
            ·
              rcases (demand_multiple C hC hs).2.2 with hone | ⟨x, a, ⟨δ, hδ, hδval⟩, heq⟩
              · exact Or.inl (by rw [hUcard, hone])
              · refine Or.inr ⟨chartValuePoly taylorLen77 g (taylorLen77 - 3) x a,
                  (hV_sec x a).mono hge,
                  ?_, ?_⟩
                · intro hmem
                  have hδR := hlabel_sub C hδ
                  have hδZ := (Finset.mem_filter.mp hδR).1
                  obtain ⟨hδR', hCeq⟩ := (Finset.mem_filter.mp hδ).2
                  have h0 : MvPolynomial.eval (chartLiftedPoint g (point δ))
                      (chartValuePoly taylorLen77 g (taylorLen77 - 3) x a) = 0 :=
                    chartLiftedPoint_mem g C (point δ) (fun D hD => (show C ≤ markIdeal (extend (s δ)) from hCeq ▸ hassignC_le ⟨δ, hδR'⟩) hD)
                      (hreg_on δ hδ) hmem
                  rw [chartEval_liftedPoint g (point δ) (hreg_on δ hδ)] at h0
                  have hgδ : atJet g (extend (s δ)) = 0 := by
                    have h1 := gs.hΓ_on δ hδZ hgZ
                    change MvPolynomial.eval (point δ) (toGeneric g) = 0 at h1
                    rw [hev_actual] at h1; exact hinj_g (h1.trans (map_zero _).symm)
                  exact hδval ((chartValue_section g x a (s δ) (hdegΓ δ (gs.hΓ_sub hδZ)) hgδ
                    (hreg_on δ hδ)).mp h0)
                · intro z hz
                  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
                  have hγL := demand_sub C hγ
                  have hγZ := (Finset.mem_filter.mp (hlabel_sub C hγL)).1
                  rw [chartEval_liftedPoint g (point γ) (hreg_on γ hγL)]
                  have hgγ : atJet g (extend (s γ)) = 0 := by
                    have h1 := gs.hΓ_on γ hγZ hgZ
                    change MvPolynomial.eval (point γ) (toGeneric g) = 0 at h1
                    rw [hev_actual] at h1; exact hinj_g (h1.trans (map_zero _).symm)
                  have hvalγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
                  exact (chartValue_section g x a (s γ) (hdegΓ γ (gs.hΓ_sub hγZ)) hgγ
                    (hreg_on γ hγL)).mpr hvalγ

        have hEbound := Jet91.divisor_local B hDB G {4} 3
          hG.minimal.isPrime (by decide) hGdim E hE_sec hE_not_G curves (chartGraphLift g) wtC hinj_lift
          (fun C hC => by
            have hres := chartHmember g ZP C gs.hZ_prime hsepgZ hmem_g_not (hcurves_min C hC)
              (hcurves_reg C hC) hG.minimal.isPrime hGdim hE_assoc
            simpa only [wtC, dite_eq_left hC] using hres.2.1)
        have hsum_dem : (∑ C ∈ curves, (wtC C : ℚ) * ((demanded C).card : ℚ)) ≤
            PolyCycle91.mixedDegree B G {3, 4} :=
          (Finset.sum_le_sum fun C hC => mul_le_mul_of_nonneg_left (hC_bound C hC) (Nat.cast_nonneg _)).trans hEbound
        let simpleC := curves.filter isSimpleC
        let multC := curves.filter (fun C => ¬ isSimpleC C)
        let eM := multC.equivFin
        let C_pieces : K1_13_6.Pieces Γ_reg :=
          { n := multC.card
            piece := fun i => labels (eM.symm i).val
            subset := fun i => hlabel_sub (eM.symm i).val
            degree := fun i => (demanded (eM.symm i).val).card }
        have hmult_mem (i : Fin C_pieces.n) := Finset.mem_filter.mp (eM.symm i).property
        have hC_cap : C_pieces.union.card ≤ 2 * C_pieces.total :=
          Koala6979.Part19.pieces_curve_capacity_integral_79 C_pieces
            (hm.mono (fun γ hγ => gs.hΓ_sub (Finset.mem_filter.mp hγ).1))
            (fun i => (demand_multiple _ (hmult_mem i).1 (hmult_mem i).2).2.1)
            (fun i => (demand_multiple _ (hmult_mem i).1 (hmult_mem i).2).1)
        let B_simple := simpleC.biUnion labels
        have hcov_reg : Γ_reg ⊆ C_pieces.union ∪ B_simple := by
          intro γ hγ
          let C := assignC ⟨γ, hγ⟩
          have hC : C ∈ curves := Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩
          have hlab : γ ∈ labels C := Finset.mem_filter.mpr ⟨hγ, hγ, rfl⟩
          by_cases hs : isSimpleC C
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hs⟩, hlab⟩)
          · have hCm : C ∈ multC := Finset.mem_filter.mpr ⟨hC, hs⟩
            apply Finset.mem_union_left _
            refine Finset.mem_biUnion.mpr ⟨eM ⟨C, hCm⟩, Finset.mem_univ _, ?_⟩
            change γ ∈ labels (eM.symm (eM ⟨C, hCm⟩)).val
            simpa only [Equiv.symm_apply_apply] using hlab
        have htotal : C_pieces.total = ∑ C ∈ multC, (demanded C).card := by
          change ∑ i : Fin multC.card, (demanded (eM.symm i).val).card = _
          rw [Fintype.sum_equiv eM.symm (fun i => (demanded (eM.symm i).val).card)
            (fun C : multC => (demanded C.val).card) (fun _ => rfl), Finset.univ_eq_attach]
          exact Finset.sum_attach multC (fun C => (demanded C).card)
        have hsimple_sum : (∑ C ∈ simpleC, wtC C * (demanded C).card) = ∑ C ∈ simpleC, (labels C).card := by
          refine Finset.sum_congr rfl fun C hC => ?_
          obtain ⟨hCmem, hs⟩ := Finset.mem_filter.mp hC
          obtain ⟨_, hlen1⟩ := hs
          rw [demand_simple C ⟨hCmem, hlen1⟩]; simp [wtC, hCmem, hlen1]
        have hmult_sum : (∑ C ∈ multC, wtC C * (demanded C).card) = 2 * C_pieces.total := by
          rw [htotal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun C hC => ?_
          obtain ⟨hCmem, hns⟩ := Finset.mem_filter.mp hC
          have hne1 : K1_13_6.cycleLength (divisorIdeal ZP (K1_13_6.membershipTest g)) C
              (hcurves_min C hCmem).isPrime ≠ 1 := fun h1 => hns ⟨hCmem, h1⟩
          simp [wtC, hCmem, hne1]
        have hpart := Finset.sum_filter_add_sum_filter_not curves isSimpleC (fun C => wtC C * (demanded C).card)
        have hpay : Γ_reg.card ≤ ∑ C ∈ curves, wtC C * (demanded C).card := by
          have h1 := (Finset.card_le_card hcov_reg).trans (Finset.card_union_le C_pieces.union B_simple)
          have h2 : B_simple.card ≤ ∑ C ∈ simpleC, (labels C).card := Finset.card_biUnion_le
          rw [← hpart, hsimple_sum, hmult_sum]; omega
        exact (by exact_mod_cast hpay : (Γ_reg.card : ℚ) ≤ _).trans hsum_dem
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_reg, Finset.card_empty, Nat.cast_zero]
        exact PolyCycle91.mixedDegree_nonneg B hDB.double_zero G {3, 4} hGdim.le

    have hexS (γ : K) (hγ : γ ∈ Γ_sing) :
        ∃ C : Ideal GeoJets, (divisorIdeal ZP (separant g)).IsMinimalPrime C ∧
          C ≤ markIdeal (extend (s γ)) := by
      obtain ⟨hγZ, hsepg0⟩ := Finset.mem_filter.mp hγ
      have hsep_mem : toGeneric (separant g) ∈ markIdeal (extend (s γ)) := by
        change MvPolynomial.eval (point γ) (toGeneric (separant g)) = 0
        rw [hev_actual, hsepg0, map_zero]
      have hle : divisorIdeal ZP (separant g) ≤ markIdeal (extend (s γ)) :=
        sup_le (gs.hΓ_on γ hγZ) ((Ideal.span_singleton_le_iff_mem _).mpr hsep_mem)
      have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
      exact Ideal.exists_minimalPrimes_le hle
    let assignS (γ : Γ_sing) : Ideal GeoJets := Classical.choose (hexS γ.val γ.property)
    have hassignS_min (γ : Γ_sing) := (Classical.choose_spec (hexS γ.val γ.property)).1
    have hassignS_le (γ : Γ_sing) := (Classical.choose_spec (hexS γ.val γ.property)).2
    let S_sing := Γ_sing.attach.image assignS
    let labelsS (C : Ideal GeoJets) : Finset K :=
      Γ_sing.filter (fun γ => ∃ h : γ ∈ Γ_sing, assignS ⟨γ, h⟩ = C)
    have hlabelsS_sub (C : Ideal GeoJets) : labelsS C ⊆ Γ_sing := Finset.filter_subset _ _
    have hS_sing_min (C : Ideal GeoJets) (hC : C ∈ S_sing) :
        (divisorIdeal ZP (separant g)).IsMinimalPrime C := by
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC; exact hassignS_min γ
    have hS_sing_nonempty (C : Ideal GeoJets) (hC : C ∈ S_sing) : (labelsS C).Nonempty := by
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
      exact ⟨γ.val, Finset.mem_filter.mpr ⟨γ.property, γ.property, rfl⟩⟩
    have hS_sing_regF (C : Ideal GeoJets) (hC : C ∈ S_sing) : toGeneric (separant gs.F) ∉ C := by
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
      intro hmem
      have h0 := hassignS_le γ hmem
      change MvPolynomial.eval (point γ.val) (toGeneric (separant gs.F)) = 0 at h0
      rw [hev_actual] at h0
      exact gs.hF_reg γ.val (Finset.mem_filter.mp γ.property).1 (hinj_g (h0.trans (map_zero _).symm))
    have hS_sing_comp (C : Ideal GeoJets) (hC : C ∈ S_sing) :
        K1_13_6_2_4.Component (K1_13_6_2_4.cylinder ZP) (chartGraph g) (K1_13_6_2_4.cylinder C) 1 ∧
        K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder C) 2 ∧
        K1_13_6_2_4.cylinder C ≠ G := by
      have hCmin := hS_sing_min C hC
      have hCprime := hCmin.isPrime
      have hZC : ZP ≤ C := le_sup_left.trans hCmin.le
      have hsepgC : toGeneric (separant g) ∈ C := hCmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have hsepFC : toGeneric (separant gs.F) ∉ C := hS_sing_regF C hC

      have hpfC : toGeneric (K1_13_6.partialFlow g) ∈ C := by
        have hfn : toGeneric (K1_13_6.flowNumerator gs.F g) ∈ C := hZC (gs.hF_inv g hgZ)
        have hfn_eq : toGeneric (K1_13_6.flowNumerator gs.F g) =
            toGeneric (separant gs.F) * toGeneric (K1_13_6.partialFlow g) -
              toGeneric (K1_13_6.partialFlow gs.F) * toGeneric (separant g) := by
          unfold K1_13_6.flowNumerator; simp [toGeneric, map_sub, map_mul]
        rw [hfn_eq] at hfn
        have hmul := (C.sub_mem_iff_left (C.mul_mem_left _ hsepgC)).mp hfn
        exact (hCprime.mem_or_mem hmul).resolve_left hsepFC
      have hgraphC : chartGraph g ∈ K1_13_6_2_4.cylinder C := by
        rw [chartGraph_eq]
        refine Ideal.add_mem _ (Ideal.mem_map_of_mem _ hpfC) ?_
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (C.mul_mem_left _ hsepgC))
      have hcylC_min_sep : (K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP)
          (K1_13_6_2_4.oldEmbedding (toGeneric (separant g)))).IsMinimalPrime (K1_13_6_2_4.cylinder C) := by
        have hsec_eq : K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP)
            (K1_13_6_2_4.oldEmbedding (toGeneric (separant g))) =
            K1_13_6_2_4.cylinder (divisorIdeal ZP (separant g)) := by
          simp [K1_13_6_2_4.sectionIdeal, K1_13_6_2_4.cylinder, divisorIdeal, Ideal.map_sup, Ideal.map_span]
        rw [hsec_eq]
        exact K1_13_6_2_4_4.cylinder_minimal hCmin
      have hsep_not_cylZ : K1_13_6_2_4.oldEmbedding (toGeneric (separant g)) ∉ K1_13_6_2_4.cylinder ZP := by
        intro hm
        have h1 : K1_13_6_2_4_5.substituteLast 0 (K1_13_6_2_4.oldEmbedding (toGeneric (separant g))) ∈ ZP := by
          have hle : K1_13_6_2_4.cylinder ZP ≤ ZP.comap (K1_13_6_2_4_5.substituteLast 0) := by
            rw [K1_13_6_2_4.cylinder, Ideal.map_le_iff_le_comap, Ideal.comap_comap,
              K1_13_6_2_4_5.substituteLast_old, Ideal.comap_id]
          exact hle hm
        have h1' : ((K1_13_6_2_4_5.substituteLast 0).comp K1_13_6_2_4.oldEmbedding) (toGeneric (separant g)) ∈ ZP := h1
        rw [K1_13_6_2_4_5.substituteLast_old] at h1'
        exact hsepgZ h1'
      have hcylC_dim : K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder C) 2 :=
        K1_13_6_2_4_5.dim_after_proper_cut (d := 2) hZcyl_prime hZcyl_dim hsep_not_cylZ hcylC_min_sep

      have hcylC_min_graph : (K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP) (chartGraph g)).IsMinimalPrime
          (K1_13_6_2_4.cylinder C) := by
        refine ⟨⟨hcylC_min_sep.isPrime, sup_le (Ideal.map_mono hZC)
          ((Ideal.span_singleton_le_iff_mem _).mpr hgraphC)⟩, ?_⟩
        intro Q ⟨hQprime, hQle⟩ hQC
        by_contra hne
        have hlt1 : K1_13_6_2_4.cylinder ZP < Q :=
          lt_of_le_of_ne (le_sup_left.trans hQle) fun hEq =>
            hproperG (hEq ▸ hQle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
        have hlt2 : Q < K1_13_6_2_4.cylinder C := lt_of_le_of_ne hQC fun h => hne h.symm.le

        let _ := hZcyl_prime
        let _ := hQprime
        let _ := hcylC_min_sep.isPrime
        let Rz := K1_13_6_2.GeoJets5 ⧸ K1_13_6_2_4.cylinder ZP
        let mkZ := Ideal.Quotient.mk (K1_13_6_2_4.cylinder ZP)
        let Q' : Ideal Rz := Q.map mkZ
        let C' : Ideal Rz := (K1_13_6_2_4.cylinder C).map mkZ
        have hQ'_prime : Q'.IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact le_sup_left.trans hQle)
        have hC'_prime : C'.IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact Ideal.map_mono hZC)
        have hbot_lt_Q' : (⊥ : Ideal Rz) < Q' := by
          refine lt_of_le_of_ne bot_le fun h0 => ?_
          have hle' : Q ≤ K1_13_6_2_4.cylinder ZP := by
            intro x hx
            have : mkZ x ∈ Q' := Ideal.mem_map_of_mem mkZ hx
            rw [← h0, Ideal.mem_bot] at this
            exact Ideal.Quotient.eq_zero_iff_mem.mp this
          exact hlt1.not_ge hle'
        have hQ'_lt_C' : Q' < C' := by
          refine lt_of_le_of_ne (Ideal.map_mono hQC) fun hEq => ?_
          have hle' : K1_13_6_2_4.cylinder C ≤ Q := by
            intro x hx
            have h1x : mkZ x ∈ Q' := hEq ▸ Ideal.mem_map_of_mem mkZ hx
            obtain ⟨y, hyQ, hyx⟩ := (Ideal.mem_map_iff_of_surjective mkZ Ideal.Quotient.mk_surjective).mp h1x
            have hdiff : x - y ∈ K1_13_6_2_4.cylinder ZP :=
              Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hyx, sub_self])
            have hsum := Q.add_mem ((le_sup_left.trans hQle) hdiff) hyQ
            simpa using hsum
          exact hlt2.not_ge hle'
        have hC'_min : (Ideal.span {mkZ (K1_13_6_2_4.oldEmbedding (toGeneric (separant g)))}).IsMinimalPrime C' := by
          refine ⟨⟨hC'_prime, (Ideal.span_singleton_le_iff_mem _).mpr
            (Ideal.mem_map_of_mem mkZ (hcylC_min_sep.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))⟩, ?_⟩
          intro T' ⟨hT'p, hT'le⟩ hT'C
          let T := T'.comap mkZ
          have hTp : T.IsPrime := Ideal.comap_isPrime mkZ T'
          have hTle : K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP)
              (K1_13_6_2_4.oldEmbedding (toGeneric (separant g))) ≤ T :=
            sup_le (by intro x hx; change mkZ x ∈ T'; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact T'.zero_mem)
              ((Ideal.span_singleton_le_iff_mem _).mpr (hT'le (Ideal.mem_span_singleton_self _)))
          have hTC : T ≤ K1_13_6_2_4.cylinder C := by
            intro x hx
            have h1x : mkZ x ∈ C' := hT'C hx
            obtain ⟨y, hyC, hyx⟩ := (Ideal.mem_map_iff_of_surjective mkZ Ideal.Quotient.mk_surjective).mp h1x
            have hdiff : x - y ∈ K1_13_6_2_4.cylinder ZP :=
              Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hyx, sub_self])
            have hsum := (K1_13_6_2_4.cylinder C).add_mem (Ideal.map_mono hZC hdiff) hyC
            simpa using hsum
          have hCT := hcylC_min_sep.2 ⟨hTp, hTle⟩ hTC
          exact Ideal.map_le_iff_le_comap.mpr hCT
        have hC'_ht1 : C'.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ C' hC'_min
        have hbot0 : (⊥ : Ideal Rz).height = 0 := Ideal.height_bot
        have h1' : (⊥ : Ideal Rz).height < Q'.height := Ideal.height_strict_mono_of_isPrime hbot_lt_Q'
        have h2' : Q'.height < C'.height := Ideal.height_strict_mono_of_isPrime hQ'_lt_C'
        rw [hbot0] at h1'
        have : (2 : ℕ∞) ≤ C'.height := by
          cases hq : Q'.height with
          | top => rw [hq] at h2'; exact absurd h2' (not_lt.mpr le_top)
          | coe k =>
            cases hc : C'.height with
            | top => exact le_top
            | coe m => rw [hq] at h1'; rw [hq, hc] at h2'; norm_cast at h1' h2' ⊢; omega
        exact absurd (this.trans hC'_ht1) (by decide)
      have hne_G : K1_13_6_2_4.cylinder C ≠ G := by
        intro hEq
        have hm : toGeneric (separant g) ∈ G.comap K1_13_6_2_4.oldEmbedding :=
          hEq ▸ Ideal.mem_map_of_mem _ hsepgC
        rw [chartGraphLift_comap g ZP gs.hZ_prime hsepgZ] at hm
        exact hsepgZ hm
      exact ⟨⟨hcylC_min_graph, K1_13_6_2_4.one_le_length hcylC_min_graph⟩, hcylC_dim, hne_G⟩

    let B_20 := Jet91.forms A aux (Jet91.stretch D)
    let R_20 := Jet91.raws A aux (Jet91.stretch D)
    have hDB20 : PolyCycle91.Doubled R_20 B_20 := Jet91.stretch_doubled haux.1 p₁ p₂
    have hsing_curve_bound (C : Ideal GeoJets) (hC : C ∈ S_sing) :
        ((labelsS C).card : ℚ) ≤ PolyCycle91.mixedDegree B (K1_13_6_2_4.cylinder C) {3, 4} := by
      have hCmin := hS_sing_min C hC
      have hCprime := hCmin.isPrime
      have hsepFC := hS_sing_regF C hC
      obtain ⟨_, hcylC_dim, _⟩ := hS_sing_comp C hC
      have hcylC_prime : (K1_13_6_2_4.cylinder C).IsPrime := by
        have hsec_eq : K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP)
            (K1_13_6_2_4.oldEmbedding (toGeneric (separant g))) =
            K1_13_6_2_4.cylinder (divisorIdeal ZP (separant g)) := by
          simp [K1_13_6_2_4.sectionIdeal, K1_13_6_2_4.cylinder, divisorIdeal, Ideal.map_sup, Ideal.map_span]
        exact (K1_13_6_2_4_4.cylinder_minimal hCmin).isPrime

      obtain ⟨hFgraph_not, hCF_1, hCF_dim⟩ := chartHgraph gs.F C hCprime hsepFC (d := 1) hcylC_prime hcylC_dim
      have hCF_40 : K1_13_6_2_4.Component (K1_13_6_2_4.cylinder C) ((chartGraph gs.F) ^ 240)
          (chartGraphLift gs.F C) 240 :=
        component_section_pow_ge hcylC_prime hFgraph_not hCF_1.minimal 240 (by decide)
      have hFgraph_pow_not : (chartGraph gs.F) ^ 240 ∉ K1_13_6_2_4.cylinder C :=
        fun h => hFgraph_not (hcylC_prime.mem_of_pow_mem 240 h)

      have hFgraph_box : Contact83Low48BentSupport.Box (Contact83Low48BentSupport.graph ⟨600, 400, 100⟩) (chartGraph gs.F) :=
        (Contact83Low48BentSupport.chart_support ⟨by change 400 ≤ 600; omega, by change 3 * 100 ≤ 400; omega⟩ (by change 1 ≤ 100; omega) gs.hF_box).1
      have hFgraph40_sec : PolyCycle91.Section R 3 ((chartGraph gs.F) ^ 240) := by
        have hpow_box : ∀ n : ℕ, ∀ m ∈ ((chartGraph gs.F) ^ n).support,
            Contact83Low48BentLattice.Allowed (Contact83Low48BentLattice.Scale n (Contact83Low48BentSupport.graph ⟨600, 400, 100⟩)) m := by
          intro n; induction n with
          | zero =>
            intro m hm
            rw [pow_zero] at hm
            have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset (show m ∈ (MvPolynomial.C (1 : GeoField) : K1_13_6_2.GeoJets5).support by simpa using hm))
            subst hm0; simp [Contact83Low48BentLattice.Allowed]
          | succ n ih =>
            intro m hm
            rw [pow_succ] at hm
            obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            have ha' := ih a ha
            have hb' := hFgraph_box b hb
            simp only [Contact83Low48BentLattice.Allowed, Contact83Low48BentLattice.Scale, K1_13.Shape.scale,
              Contact83Low48BentSupport.graph, Finsupp.add_apply, Nat.add_mul, one_mul] at ha' hb' ⊢
            omega
        apply Jet91.section_low (A:=A) (a:=aux) (W:=Jet91.lam g0_box (taylorLen77 - 4))
        intro m hm
        have h40 := hpow_box 240 m hm
        simp only [Contact83Low48BentLattice.Allowed, Contact83Low48BentLattice.Scale, K1_13.Shape.scale,
          Contact83Low48BentSupport.graph] at h40
        simp only [Contact83Low48BentLattice.Allowed,Jet91.lam,Contact83Low48BentSupport.lifted]
        have hk : taylorLen77 - 4 = 133668 := rfl
        rw [hk]
        have hgb : 6 ≤ g0_box.b := by omega
        have hgj : 6 ≤ g0_box.j := by omega
        have h1 : 133668 * 5 ≤ 133668 * (g0_box.b - 1) := Nat.mul_le_mul_left _ (by omega)
        have h2 : 133668 * 4 ≤ 133668 * (g0_box.j - 2) := Nat.mul_le_mul_left _ (by omega)
        have h3 : 133668 * 1 ≤ 133668 * g0_box.t := Nat.mul_le_mul_left _ hg_t
        exact ⟨by omega,by omega,by omega,by omega⟩
      have hcut40 := PolyCycle91.divisorBound B hDB.double_zero hDB.double_coordinates
        (K1_13_6_2_4.cylinder C) {4} 3 hcylC_prime (by decide) hcylC_dim ((chartGraph gs.F) ^ 240)
        (hDB.section hFgraph40_sec)
        (PolyCycle91.square_support hDB hFgraph40_sec) hFgraph_pow_not
        {chartGraphLift gs.F C} id (fun _ => 240) (fun _ _ _ _ h => h)
        (fun Q hQ => by obtain rfl := Finset.mem_singleton.mp hQ; exact hCF_40)
      have hcut40' : (240 : ℚ) * PolyCycle91.mixedDegree B (chartGraphLift gs.F C) {4} ≤
          PolyCycle91.mixedDegree B (K1_13_6_2_4.cylinder C) {3, 4} := by
        simpa only [Finset.sum_singleton, id_eq, Nat.cast_ofNat] using hcut40

      obtain ⟨T_C, hTC_sub, hTC_pos, hTC_curv, hTC_dem⟩ :=
        K1_13_6_2.maximal_demand (labelsS C) s (hS_sing_nonempty C hC)
      let P1 : K1_13_6.Pieces (labelsS C) :=
        { n := 1, piece := fun _ => labelsS C, subset := fun _ => Finset.Subset.rfl, degree := fun _ => T_C.card }
      have hcard_le_2T : (labelsS C).card ≤ 2 * T_C.card := by
        have hcap := Koala6979.Part19.pieces_curve_capacity_integral_79 P1
          (hm.mono (fun γ hγ => gs.hΓ_sub (Finset.mem_filter.mp (hlabelsS_sub C hγ)).1))
          (fun _ => hTC_curv) (fun _ => hTC_pos)
        have hunion : P1.union = labelsS C := by simp [K1_13_6.Pieces.union, P1]
        have htot : P1.total = T_C.card := by simp [K1_13_6.Pieces.total, P1]
        rwa [hunion, htot] at hcap

      let U := T_C.image (fun γ => chartLiftedPoint gs.F (point γ))
      have hregF_on (γ : K) (hγ : γ ∈ labelsS C) :
          MvPolynomial.eval (point γ) (toGeneric (separant gs.F)) ≠ 0 := by
        rw [hev_actual]
        exact (map_ne_zero_iff _ hinj_g).mpr (gs.hF_reg γ (Finset.mem_filter.mp (hlabelsS_sub C hγ)).1)
      have hUcard : U.card = T_C.card := by
        apply Finset.card_image_of_injOn
        intro γ hγ δ hδ heq
        have hpt : point γ = point δ := by
          funext i
          have hz := congrFun heq i.castSucc; dsimp only at hz
          rwa [chartLiftedPoint_old gs.F (point γ) (hregF_on γ (hTC_sub hγ)),
            chartLiftedPoint_old gs.F (point δ) (hregF_on δ (hTC_sub hδ))] at hz
        exact hm.distinct (gs.hΓ_sub (Finset.mem_filter.mp (hlabelsS_sub C (hTC_sub hγ))).1)
          (gs.hΓ_sub (Finset.mem_filter.mp (hlabelsS_sub C (hTC_sub hδ))).1)
          (Polynomial.map_injective embed embed.injective (K1_13_6_2.actualPoint_injective hpt))
      have hT_bound : (T_C.card : ℚ) ≤ PolyCycle91.mixedDegree B_20 (chartGraphLift gs.F C) {4} := by
        rw [← hUcard]
        apply PolyCycle91.point_bound hDB20 (chartGraphLift gs.F C) hCF_1.minimal.isPrime hCF_dim U
        · intro z hz
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
          have hγL := hTC_sub hγ
          obtain ⟨hγS, hCeq⟩ := (Finset.mem_filter.mp hγL).2
          exact chartLiftedPoint_mem gs.F C (point γ)
            (fun D hD => (show C ≤ markIdeal (extend (s γ)) from hCeq ▸ hassignS_le ⟨γ, hγS⟩) hD) (hregF_on γ hγL)
        · rcases hTC_dem with hone | ⟨x, a, ⟨δ, hδ, hδval⟩, heq⟩
          · exact Or.inl (by rw [hUcard, hone])
          · have hFval_sec : PolyCycle91.Section R_20 4
                (chartValuePoly taylorLen77 gs.F (taylorLen77 - 3) x a) := by
              have hbox := chartValuePoly_section (p := ⟨600, 400, 100⟩) ⟨by change 400 ≤ 600; omega, by change 3 * 100 ≤ 400; omega⟩ (by change 1 ≤ 100; omega) gs.hF_box
                taylorLen77 (taylorLen77 - 3) (by rw [htl]; omega) x a
              generalize chartValuePoly taylorLen77 gs.F (taylorLen77 - 3) x a = D_val at hbox ⊢
              apply Jet91.section_low (A:=A) (a:=aux)
                (W:=Jet91.Scale 120 (Jet91.lam g0_box (taylorLen77 - 3)))
              intro m hm
              have h1 := hbox m hm
              simp only [Contact83Low48BentLattice.Allowed, Contact83Low48BentSupport.lifted] at h1
              simp only [Contact83Low48BentLattice.Allowed,Jet91.Scale,Jet91.lam,K1_13.Shape.scale,
                Contact83Low48BentSupport.lifted]
              have hk : taylorLen77 - 3 = 133669 := rfl
              rw [hk] at h1 ⊢
              have hgb : 6 ≤ g0_box.b := by omega
              have hgj : 6 ≤ g0_box.j := by omega
              have hb1 : 133669 * 5 ≤ 133669 * (g0_box.b - 1) := Nat.mul_le_mul_left _ (by omega)
              have hj1 : 133669 * 4 ≤ 133669 * (g0_box.j - 2) := Nat.mul_le_mul_left _ (by omega)
              have ht1 : 133669 * 1 ≤ 133669 * g0_box.t := Nat.mul_le_mul_left _ hg_t
              have hh1 : 66835 ≤ min (1 + 133669) ((2 + 133669 * g0_box.t) / 2) :=
                le_min (by omega) (by omega)
              have h1d : m 4 ≤ 1 + 133669 := h1.2.2.2.trans (min_le_left _ _)
              refine ⟨by omega, by omega, by omega, by omega⟩
            refine Or.inr ⟨chartValuePoly taylorLen77 gs.F (taylorLen77 - 3) x a, hFval_sec, ?_, ?_⟩
            · intro hmem
              have hδZ := (Finset.mem_filter.mp (hlabelsS_sub C hδ)).1
              obtain ⟨hδS', hCeq⟩ := (Finset.mem_filter.mp hδ).2
              have h0 : MvPolynomial.eval (chartLiftedPoint gs.F (point δ))
                  (chartValuePoly taylorLen77 gs.F (taylorLen77 - 3) x a) = 0 :=
                chartLiftedPoint_mem gs.F C (point δ) (fun D hD => (show C ≤ markIdeal (extend (s δ)) from hCeq ▸ hassignS_le ⟨δ, hδS'⟩) hD)
                  (hregF_on δ hδ) hmem
              rw [chartEval_liftedPoint gs.F (point δ) (hregF_on δ hδ)] at h0
              have hFδ : atJet gs.F (extend (s δ)) = 0 := by
                have h1 := gs.hΓ_on δ hδZ gs.hF_mem
                change MvPolynomial.eval (point δ) (toGeneric gs.F) = 0 at h1
                rw [hev_actual] at h1; exact hinj_g (h1.trans (map_zero _).symm)
              exact hδval ((chartValue_section gs.F x a (s δ) (hdegΓ δ (gs.hΓ_sub hδZ)) hFδ
                (hregF_on δ hδ)).mp h0)
            · intro z hz
              obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
              have hγL := hTC_sub hγ
              have hγZ := (Finset.mem_filter.mp (hlabelsS_sub C hγL)).1
              rw [chartEval_liftedPoint gs.F (point γ) (hregF_on γ hγL)]
              have hFγ : atJet gs.F (extend (s γ)) = 0 := by
                have h1 := gs.hΓ_on γ hγZ gs.hF_mem
                change MvPolynomial.eval (point γ) (toGeneric gs.F) = 0 at h1
                rw [hev_actual] at h1; exact hinj_g (h1.trans (map_zero _).symm)
              have hvalγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
              exact (chartValue_section gs.F x a (s γ) (hdegΓ γ (gs.hΓ_sub hγZ)) hFγ
                (hregF_on γ hγL)).mpr hvalγ
      have hscale20 : PolyCycle91.mixedDegree B_20 (chartGraphLift gs.F C) {4} =
          (120 : ℚ) * PolyCycle91.mixedDegree B (chartGraphLift gs.F C) {4} :=
        Jet91.stretch_curve haux.1 hg_t2 hg_b hg_j p₁ p₂ _ hCF_dim.le
      have hcard_q : ((labelsS C).card : ℚ) ≤ 2 * (T_C.card : ℚ) := by exact_mod_cast hcard_le_2T
      linarith [hcard_q, hT_bound, hscale20, hcut40']

    have hsing_sum : (Γ_sing.card : ℚ) ≤
        ∑ C ∈ S_sing, PolyCycle91.mixedDegree B (K1_13_6_2_4.cylinder C) {3, 4} := by
      have hcov_s : Γ_sing ⊆ S_sing.biUnion labelsS := by
        intro γ hγ
        exact Finset.mem_biUnion.mpr ⟨assignS ⟨γ, hγ⟩,
          Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩,
          Finset.mem_filter.mpr ⟨hγ, hγ, rfl⟩⟩
      have hcard_s : Γ_sing.card ≤ ∑ C ∈ S_sing, (labelsS C).card :=
        (Finset.card_le_card hcov_s).trans Finset.card_biUnion_le
      exact (by exact_mod_cast hcard_s : (Γ_sing.card : ℚ) ≤ _).trans
        (Finset.sum_le_sum fun C hC => hsing_curve_bound C hC)
    let comps : Finset (Ideal K1_13_6_2.GeoJets5) := insert G (S_sing.image K1_13_6_2_4.cylinder)
    have hG_not_in : G ∉ S_sing.image K1_13_6_2_4.cylinder := by
      intro hmem
      obtain ⟨C, hC, hEq⟩ := Finset.mem_image.mp hmem
      exact (hS_sing_comp C hC).2.2 hEq
    have hdiv_all := PolyCycle91.divisorBound B hDB.double_zero hDB.double_coordinates
      (K1_13_6_2_4.cylinder ZP) {3, 4} 2 hZcyl_prime (by decide) hZcyl_dim (chartGraph g)
      (hDB.section hbox_g) (PolyCycle91.square_support hDB hbox_g)
      hproperG comps id (fun _ => 1) (fun _ _ _ _ h => h)
      (fun Q hQ => by
        rcases Finset.mem_insert.mp hQ with rfl | hQimg
        · exact hG
        · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hQimg
          exact (hS_sing_comp C hC).1)
    have hsum_comps : (∑ Q ∈ comps, ((1 : ℕ) : ℚ) * PolyCycle91.mixedDegree B (id Q) {3, 4}) =
        PolyCycle91.mixedDegree B G {3, 4} +
          ∑ C ∈ S_sing, PolyCycle91.mixedDegree B (K1_13_6_2_4.cylinder C) {3, 4} := by
      simp only [Nat.cast_one, one_mul, comps, Finset.sum_insert hG_not_in]
      congr 1
      exact Finset.sum_image (fun C₁ _ C₂ _ h => K1_13_6_2_4.cylinder_injective h)
    have hZ_q : ((Γ_of ZP).card : ℚ) = (Γ_reg.card : ℚ) + (Γ_sing.card : ℚ) := by
      exact_mod_cast hcard_split
    rw [hsum_comps] at hdiv_all; linarith [hZ_q, hreg_bound, hsing_sum, hdiv_all]

  have hcharge : (∑ ZP ∈ T_act, ((v₁ ZP * v₂ ZP * (Γ_of ZP).card : ℕ) : ℚ)) ≤
      PolyCycle91.mixedDegree B ⊥ Finset.univ := by
    refine le_trans (Finset.sum_le_sum fun ZP hZP => ?_) hsumZ
    push_cast
    exact mul_le_mul_of_nonneg_left (hfibre ZP hZP) (by positivity)
  have hcount := (mul_le_mul_of_nonneg_left hcharge (by norm_num : (0 : ℚ) ≤ 1920)).trans hbudget
  rw [hsum_eq]
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast
  simpa only [Finset.mul_sum, Nat.cast_mul] using hcount

set_option linter.constructorNameAsVariable false in
theorem bent_mixed_weighted_raw95 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Koala6979.Part19.Messages6979 w Γ s)
    (T : Finset (Ideal GeoJets)) (Γ_of : Ideal GeoJets → Finset K)
    (hgood : ∀ ZP ∈ T, GoodSurface79 hm ZP (Γ_of ZP))
    (g0_box : Shape) (g0 : GenJets)
    (hg0_irred : Irreducible g0) (hg0_t1 : 1 ≤ (shape4 g0).t) (hg0_tp : (shape4 g0).t < K1.p)
    (hg0_mem : ∀ ZP ∈ T, g0 ∈ ZP.comap genToGeo) (hg0_box : InBox (shape4 g0) g0_box)
    (hg_b : g0_box.j ≤ g0_box.b) (hg_t2 : 2 ≤ g0_box.t) (hg_j : 3 * g0_box.t ≤ g0_box.j)
    (f₁ f₂ : GenJets) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hrel : IsRelPrime f₁ f₂)
    (p₁ p₂:Shape) (hbox₁: InBox (shape4 f₁) p₁) (hbox₂: InBox (shape4 f₂) p₂)
    (Tgt:ℕ)
    (hbudget:1920*Cycle95.degree
      (Jet91.forms95 (Jet91.delta g0_box) 1 (Jet91.caps g0_box p₁ p₂)) ⊥ Finset.univ ≤ (Tgt:ℚ))
    (hexists : ∀ {p:Shape} {g:Row 4}, p.j≤p.b → 3*p.t≤p.j → 2≤p.t →
      InBox (shape g) p → ∀ C:Ideal K1_13_6_2.GeoJets5,C.IsPrime → ∃a:K1_13_6_2.GeoJets5,Jet91.Support g p a C) :
    1920 * (∑ ZP ∈ T,
      orderAtPrimeGen0 (ZP.comap genToGeo) f₁ * orderAtPrimeGen0 (ZP.comap genToGeo) f₂ * (Γ_of ZP).card) ≤
      Tgt := by
  classical

  obtain ⟨G0, u0, hG0_irred, hu0, htoGen_G0, _, hsh_G0⟩ := clearDenom_irred_genToRow4 hg0_irred
  obtain ⟨F₁, c₁, hF₁_ne, hc₁, htoGen_F₁, _, hsh_F₁⟩ := clearDenom_genToRow4 hf₁
  obtain ⟨F₂, c₂, hF₂_ne, hc₂, htoGen_F₂, _, hsh_F₂⟩ := clearDenom_genToRow4 hf₂
  have hG0_t1 : 1 ≤ (shape G0).t := hsh_G0 ▸ hg0_t1
  have hG0_tp : (shape G0).t < K1.p := hsh_G0 ▸ hg0_tp
  have hG0_box : InBox (shape G0) g0_box := hsh_G0 ▸ hg0_box
  have hG0_mem : ∀ ZP ∈ T, toGeneric G0 ∈ ZP := by
    intro ZP hZP
    rw [← genToGeo_comp_toGen, htoGen_G0, map_mul]
    exact ZP.mul_mem_left _ (hg0_mem ZP hZP)
  have hc1_unit : IsUnit (MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c₁)) : GeoJets) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap GenericField GeoField).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc₁))).map MvPolynomial.C
  have hc2_unit : IsUnit (MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c₂)) : GeoJets) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (algebraMap GenericField GeoField).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hc₂))).map MvPolynomial.C
  have htoGeneric_F₁ : toGeneric F₁ =
      MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c₁)) * genToGeo f₁ := by
    rw [← genToGeo_comp_toGen, htoGen_F₁, map_mul]; simp only [genToGeo, MvPolynomial.map_C]
  have htoGeneric_F₂ : toGeneric F₂ =
      MvPolynomial.C (algebraMap GenericField GeoField (algebraMap (Polynomial Geom) GenericField c₂)) * genToGeo f₂ := by
    rw [← genToGeo_comp_toGen, htoGen_F₂, map_mul]; simp only [genToGeo, MvPolynomial.map_C]
  have hrel_geo : IsRelPrime (toGeneric F₁) (toGeneric F₂) := by
    rw [htoGeneric_F₁, htoGeneric_F₂]
    intro d hd1 hd2
    exact isRelPrime_genToGeo hf₁ hf₂ hrel
      (hc1_unit.dvd_mul_left.mp hd1) (hc2_unit.dvd_mul_left.mp hd2)
  have hF₁_geo_ne : toGeneric F₁ ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero hF₁_ne

  have hg_t : 1≤g0_box.t := by omega
  let D := Jet91.caps g0_box p₁ p₂
  let A := Jet91.delta g0_box
  let R := Jet91.raws A 1 D
  let B := Jet91.forms95 A 1 D
  have hDB : Cycle95.Basis R B := Jet91.caps_basis95 (Jet91.base_one _) hg_j hg_t2 p₁ p₂
  have hF₁_inbox : InBox (shape F₁) p₁ := by rw [hsh_F₁];exact hbox₁
  have hF₂_inbox : InBox (shape F₂) p₂ := by rw [hsh_F₂];exact hbox₂
  have hF₁_sec : PolyCycle91.Section R 0 (K1_13_6_2_4.oldEmbedding (toGeneric F₁)) :=
    Jet91.section_low (W:=⟨p₁,0,0⟩) (Contact83Low48BentCycle.old_section hF₁_inbox)
  have hF₂_sec : PolyCycle91.Section R 1 (K1_13_6_2_4.oldEmbedding (toGeneric F₂)) :=
    Jet91.section_low (W:=⟨p₂,0,0⟩) (Contact83Low48BentCycle.old_section hF₂_inbox)
  let v₁ (ZP : Ideal GeoJets) : ℕ := orderAtPrimeGen0 (ZP.comap genToGeo) f₁
  let v₂ (ZP : Ideal GeoJets) : ℕ := orderAtPrimeGen0 (ZP.comap genToGeo) f₂
  let T_act : Finset (Ideal GeoJets) := T.filter (fun ZP => 1 ≤ v₁ ZP ∧ 1 ≤ v₂ ZP)
  have hsum_eq : (∑ ZP ∈ T, v₁ ZP * v₂ ZP * (Γ_of ZP).card) =
      ∑ ZP ∈ T_act, v₁ ZP * v₂ ZP * (Γ_of ZP).card := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ T) fun ZP hZP hnot => ?_
    simp only [T_act, Finset.mem_filter, not_and_or, not_le] at hnot
    rcases hnot with h1 | h2 | h3
    · exact (h1 hZP).elim
    · have : v₁ ZP = 0 := by omega
      simp [this]
    · have : v₂ ZP = 0 := by omega
      simp [this]

  let A0 := K1_13_6_2_4.sectionIdeal ⊥ (K1_13_6_2_4.oldEmbedding (toGeneric F₁))
  let J0 := K1_13_6_2_4.sectionIdeal A0 (K1_13_6_2_4.oldEmbedding (toGeneric F₂))
  obtain ⟨hregF₂, hAlg⟩ := cylinder_comparison_of_isRelPrime F₁ F₂ hF₁_geo_ne hrel_geo
  have hregF₁ : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal K1_13_6_2.GeoJets5)
      (K1_13_6_2_4.oldEmbedding (toGeneric F₁))) := by
    apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
    exact (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne hF₁_geo_ne
  have hA0dim : K1_13_6_2_4.DimLE A0 4 := K1_13_6_2_4.dim_le_after_section hregF₁ K1_13_6_2_4.ambient_dim
  have hJ0dim : K1_13_6_2_4.DimLE J0 3 := K1_13_6_2_4.dim_le_after_section hregF₂ hA0dim
  have hgeom (ZP : Ideal GeoJets) (hZP : ZP ∈ T_act) :
      (K1_13_6_2_4.cylinder ZP).IsPrime ∧ K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder ZP) 3 ∧
      ∃ hc : J0.IsMinimalPrime (K1_13_6_2_4.cylinder ZP),
        ((v₁ ZP * v₂ ZP : ℕ) : ℕ∞) ≤ K1_13_6_2_4.LengthAt J0 (K1_13_6_2_4.cylinder ZP) hc.isPrime := by
    obtain ⟨hZT, hv1, hv2⟩ := Finset.mem_filter.mp hZP
    let gs := hgood ZP hZT
    let _ : ZP.IsPrime := gs.hZ_prime
    have : (ZP.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo ZP
    have hv1_eq : v₁ ZP = orderAtPrimeGen (ZP.comap genToGeo) f₁ := orderAtPrimeGen0_of_isPrime f₁
    have hv2_eq : v₂ ZP = orderAtPrimeGen (ZP.comap genToGeo) f₂ := orderAtPrimeGen0_of_isPrime f₂
    have hf₁_mem : f₁ ∈ ZP.comap genToGeo := by
      by_contra hnot
      have := orderAtPrimeGen_zero_of_not_mem (P := ZP.comap genToGeo) hnot
      omega
    have hf₂_mem : f₂ ∈ ZP.comap genToGeo := by
      by_contra hnot
      have := orderAtPrimeGen_zero_of_not_mem (P := ZP.comap genToGeo) hnot
      omega
    have hF₁_Z : toGeneric F₁ ∈ ZP := by rw [htoGeneric_F₁]; exact ZP.mul_mem_left _ hf₁_mem
    have hF₂_Z : toGeneric F₂ ∈ ZP := by rw [htoGeneric_F₂]; exact ZP.mul_mem_left _ hf₂_mem
    have hmin : (intersectionIdeal F₁ F₂).IsMinimalPrime ZP :=
      isMinimalPrime_span_pair_of_height_two gs.hZ_prime gs.hZ_ht hF₁_geo_ne hrel_geo hF₁_Z hF₂_Z
    have hlen_ord : ((v₁ ZP * v₂ ZP : ℕ) : ℕ∞) ≤
        K1_13_6.cycleLength (intersectionIdeal F₁ F₂) ZP hmin.isPrime := by
      have hv1_le : v₁ ZP ≤ orderAtPrime ZP (toGeneric F₁) := by
        rw [hv1_eq]
        calc orderAtPrimeGen (ZP.comap genToGeo) f₁ ≤ orderAtPrime ZP (genToGeo f₁) := orderAtPrimeGen_le_geo ZP f₁
          _ ≤ orderAtPrime ZP (toGeneric F₁) := by
            rw [htoGeneric_F₁]
            apply le_orderAtPrime_of_mem_maxPow ZP (by rw [← htoGeneric_F₁]; exact hF₁_geo_ne)
            rw [map_mul]
            exact Ideal.mul_mem_left _ _ (mem_maxPow_orderAtPrime ZP
              ((map_ne_zero_iff _ genToGeo_injective).mpr hf₁))
      have hv2_le : v₂ ZP ≤ orderAtPrime ZP (toGeneric F₂) := by
        rw [hv2_eq]
        calc orderAtPrimeGen (ZP.comap genToGeo) f₂ ≤ orderAtPrime ZP (genToGeo f₂) := orderAtPrimeGen_le_geo ZP f₂
          _ ≤ orderAtPrime ZP (toGeneric F₂) := by
            rw [htoGeneric_F₂]
            apply le_orderAtPrime_of_mem_maxPow ZP (by rw [← htoGeneric_F₂]; exact K1_13_6_3_6.toGeneric_ne_zero hF₂_ne)
            rw [map_mul]
            exact Ideal.mul_mem_left _ _ (mem_maxPow_orderAtPrime ZP
              ((map_ne_zero_iff _ genToGeo_injective).mpr hf₂))
      have hmul_le : v₁ ZP * v₂ ZP ≤ orderAtPrime ZP (toGeneric F₁) * orderAtPrime ZP (toGeneric F₂) :=
        Nat.mul_le_mul hv1_le hv2_le
      have hcl := cycleLength_ge_mul_orderAtPrime ZP gs.hZ_prime gs.hZ_ht F₁ F₂
        hF₁_geo_ne (K1_13_6_3_6.toGeneric_ne_zero hF₂_ne)
      exact (Nat.cast_le.mpr hmul_le).trans hcl
    obtain ⟨hdim, hc, hle⟩ := hAlg ZP hmin
    exact ⟨hc.isPrime, hdim, hc, hlen_ord.trans hle⟩
  have hsumZ : (∑ ZP ∈ T_act, ((v₁ ZP * v₂ ZP : ℕ) : ℚ) * Cycle95.degree B (K1_13_6_2_4.cylinder ZP) {2, 3, 4}) ≤
      Cycle95.degree B ⊥ Finset.univ := by
    have hs := Cycle95.comparison95 B hDB.double_zero hDB.double_coordinates J0 {2, 3, 4}
      hJ0dim T_act K1_13_6_2_4.cylinder (fun ZP => v₁ ZP * v₂ ZP) K1_13_6_2_4.cylinder_injective.injOn
      (fun ZP hZP => (hgeom ZP hZP).2.2)
    have hcutF₂ := Cycle95.properCut95 B hDB.double_zero A0 {2, 3, 4} 1 (by decide) hA0dim
      (K1_13_6_2_4.oldEmbedding (toGeneric F₂))
      (hDB.own hF₂_sec) (hDB.cube hF₂_sec) (hDB.six hF₂_sec) hregF₂
    have hcutF₁ := Cycle95.properCut95 B hDB.double_zero ⊥ {1, 2, 3, 4} 0 (by decide)
      K1_13_6_2_4.ambient_dim (K1_13_6_2_4.oldEmbedding (toGeneric F₁))
      (hDB.own hF₁_sec) (hDB.cube hF₁_sec) (hDB.six hF₁_sec) hregF₁
    have hall : (insert (0 : Fin 5) {1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
    rw [hall] at hcutF₁
    exact hs.trans (hcutF₂.trans hcutF₁)

  have hfibre (ZP : Ideal GeoJets) (hZP : ZP ∈ T_act) :
      ((Γ_of ZP).card : ℚ) ≤ Cycle95.degree B (K1_13_6_2_4.cylinder ZP) {2, 3, 4} := by
    have hZT : ZP ∈ T := (Finset.mem_filter.mp hZP).1
    let gs := hgood ZP hZT
    let _ : ZP.IsPrime := gs.hZ_prime
    obtain ⟨hZcyl_prime, hZcyl_dim, _⟩ := hgeom ZP hZP
    obtain ⟨r, _, hchart⟩ := canonical_chart_of_irred_on_noncyl gs.hZ_prime gs.hZ_ht
      gs.hF_mem gs.hF_sep hG0_irred hG0_t1 hG0_tp (hG0_mem ZP hZT)
    let g : Row 4 := (separant^[r]) G0
    have hgZ : toGeneric g ∈ ZP := hchart.2.1 r le_rfl
    have hsepgZ : toGeneric (separant g) ∉ ZP := hchart.2.2
    have hg_inbox : InBox (shape g) g0_box := by
      have hiter : ∀ k : ℕ, InBox (shape ((separant^[k]) G0)) (shape G0) := by
        intro k; induction k with
        | zero => exact ⟨le_rfl, le_rfl, le_rfl⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          refine ⟨?_, ?_, ?_⟩
          · change (separant ((separant^[k]) G0)).totalDegree ≤ G0.totalDegree
            simpa only [← Function.iterate_succ_apply'] using P0_9_6_3.iterate_separant_degree G0 (k + 1)
          · change indexDegree (MvPolynomial.pderiv 3 ((separant^[k]) G0)) ≤ indexDegree G0
            refine (Finset.sup_le fun m hm => ?_).trans ih.2.1
            have hmem : m + Finsupp.single (3 : Fin 4) 1 ∈ ((separant^[k]) G0).support := by
              rw [MvPolynomial.mem_support_iff] at hm ⊢
              rw [MvPolynomial.coeff_pderiv] at hm; exact left_ne_zero_of_mul hm
            have hle := Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u.sum fun i a => i.val * a) hmem
            have hadd : (m + Finsupp.single (3 : Fin 4) 1).sum (fun i a => i.val * a) =
                m.sum (fun i a => i.val * a) + 3 := by
              rw [Finsupp.sum_fintype _ _ (fun _ => by simp), Finsupp.sum_fintype _ _ (fun _ => by simp)]
              simp only [Fin.sum_univ_four, Finsupp.add_apply, Finsupp.single_apply]; norm_num; omega
            have hle' : m.sum (fun i a => i.val * a) + 3 ≤
                ((separant^[k]) G0).support.sup (fun u => u.sum fun i a => i.val * a) := hadd ▸ hle
            change m.sum (fun i a => i.val * a) ≤ ((separant^[k]) G0).support.sup (fun u => u.sum fun i a => i.val * a)
            omega
          · change (MvPolynomial.pderiv 3 ((separant^[k]) G0)).degreeOf 3 ≤ G0.degreeOf 3
            exact ((MvPolynomial.degreeOf_pderiv_le_sub_one 3 _).trans (Nat.sub_le _ _)).trans ih.2.2
      have h1 := hiter r
      exact ⟨h1.1.trans hG0_box.1, h1.2.1.trans hG0_box.2.1, h1.2.2.trans hG0_box.2.2⟩
    have htl : taylorLen77 = 133672 := rfl
    obtain ⟨aux,haux⟩ := hexists hg_b hg_j hg_t2 hg_inbox _ hZcyl_prime
    have hcyl := Cylinder95.cylinder_mix hg_b hg_j hg_t2 p₁ p₂ ZP hZcyl_prime haux.1 haux.2.1 {2,3,4}
    change _ ≤ Cycle95.degree (Jet91.forms95 (Jet91.delta g0_box) 1
      (Jet91.caps g0_box p₁ p₂)) (K1_13_6_2_4.cylinder ZP) {2,3,4}
    rw [← hcyl]
    let R := Jet91.raws A aux D
    let B := Jet91.forms95 A aux D
    have hDB : Cycle95.Basis R B := Jet91.caps_basis95 haux.1 hg_j hg_t2 p₁ p₂
    have hcs_g := Contact83Low48BentSupport.chart_support ⟨hg_b, by omega⟩ hg_t hg_inbox
    have hbox_g : PolyCycle91.Section R 2 (chartGraph g) :=
      Jet91.section_low (W:=Jet91.gamma g0_box) hcs_g.1
    have hmem_g_not : toGeneric (K1_13_6.membershipTest g) ∉ ZP := by
      have htr := (invariant_and_jet_transfer_2b gs.hZ_prime gs.hF_mem gs.hF_sep gs.hF_inv hgZ hsepgZ).2 K1_13.taylorLength
      exact mt htr.mp gs.hF_noncont

    let Γ_reg := (Γ_of ZP).filter (fun γ => atJet (separant g) (extend (s γ)) ≠ 0)
    let Γ_sing := (Γ_of ZP).filter (fun γ => atJet (separant g) (extend (s γ)) = 0)
    have hcard_split : (Γ_of ZP).card = Γ_reg.card + Γ_sing.card := by
      have := Finset.card_filter_add_card_filter_not (s := Γ_of ZP)
        (p := fun γ => atJet (separant g) (extend (s γ)) ≠ 0)
      simpa only [Γ_reg, Γ_sing, not_not] using this.symm
    let point (γ : K) := K1_13_6_2.actualPoint (extend (s γ))
    have hdegΓ (γ : K) (hγ : γ ∈ Γ) : (s γ).natDegree < taylorLen77 :=
      (hm.degree γ hγ).trans_lt (by decide : 133474 < taylorLen77)
    have hinj_g : Function.Injective K1_13_6.genericCoeffs :=
      (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
    have hev_actual (U : Row 4) (γ : K) :
        MvPolynomial.eval (point γ) (toGeneric U) = K1_13_6.genericCoeffs (atJet U (extend (s γ))) :=
      (MvPolynomial.map_eval K1_13_6.genericCoeffs (K1_13.jet (extend (s γ))) U).symm

    let G := chartGraphLift g ZP
    obtain ⟨hproperG, hG, hGdim⟩ := chartHgraph g ZP gs.hZ_prime hsepgZ (d := 2) hZcyl_prime hZcyl_dim
    have hE_sec : Jet91.localSec R 3 G
        (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 4))) := by
      have h : Jet91.localSec R 3 (K1_13_6_2_4.sectionIdeal
           (K1_13_6_2_4.cylinder ZP) (chartGraph g))
           (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 4))) :=
        num_mod91 haux
      exact h.mono hG.minimal.le
    have hH_sec : Jet91.localSec R 4 G
        (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 3))) := by
      have h : Jet91.localSec R 4 (K1_13_6_2_4.sectionIdeal
           (K1_13_6_2_4.cylinder ZP) (chartGraph g))
           (K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 3))) :=
        num_mod91 haux
      exact h.mono hG.minimal.le
    have hV_sec (x y:K) :
        Jet91.localSec R 4 G (chartValuePoly taylorLen77 g (taylorLen77 - 3) x y) := by
      have h : Jet91.localSec R 4 (K1_13_6_2_4.sectionIdeal
           (K1_13_6_2_4.cylinder ZP) (chartGraph g))
           (chartValuePoly taylorLen77 g (taylorLen77 - 3) x y) :=
        val_mod91 haux taylorLen77 (taylorLen77 - 3) (by decide) x y
      exact h.mono hG.minimal.le
    have hreg_bound : (Γ_reg.card : ℚ) ≤ Cycle95.degree B G {3, 4} := by
      by_cases hne_reg : Γ_reg.Nonempty
      ·
        have hexC (γ : K) (hγ : γ ∈ Γ_reg) :
            ∃ C : Ideal GeoJets, (divisorIdeal ZP (K1_13_6.membershipTest g)).IsMinimalPrime C ∧
              C ≤ markIdeal (extend (s γ)) := by
          obtain ⟨hγZ, hsepgγ⟩ := Finset.mem_filter.mp hγ
          have hgγ : atJet g (extend (s γ)) = 0 := by
            have h0 := gs.hΓ_on γ hγZ hgZ
            change MvPolynomial.eval (point γ) (toGeneric g) = 0 at h0
            rw [hev_actual] at h0; exact hinj_g (h0.trans (map_zero _).symm)
          have hmemγ : toGeneric (K1_13_6.membershipTest g) ∈ markIdeal (extend (s γ)) := by
            change MvPolynomial.eval (point γ) (toGeneric (K1_13_6.membershipTest g)) = 0
            rw [hev_actual, K1_13_6.membershipTest, K1_13_6.eval_jetNumerator _ _ hgγ]
            have hder0 : (Polynomial.derivative^[K1_13.taylorLength]) (extend (s γ)) = 0 :=
              Polynomial.iterate_derivative_eq_zero (by
                rw [Polynomial.natDegree_map]; exact hdegΓ γ (gs.hΓ_sub hγZ))
            rw [hder0, mul_zero, map_zero]
          have hle_div : divisorIdeal ZP (K1_13_6.membershipTest g) ≤ markIdeal (extend (s γ)) :=
            sup_le (gs.hΓ_on γ hγZ) ((Ideal.span_singleton_le_iff_mem _).mpr hmemγ)
          have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
          exact Ideal.exists_minimalPrimes_le hle_div
        let assignC (γ : Γ_reg) : Ideal GeoJets := Classical.choose (hexC γ.val γ.property)
        have hassignC_min (γ : Γ_reg) := (Classical.choose_spec (hexC γ.val γ.property)).1
        have hassignC_le (γ : Γ_reg) := (Classical.choose_spec (hexC γ.val γ.property)).2
        let curves := Γ_reg.attach.image assignC
        let labels (C : Ideal GeoJets) : Finset K :=
          Γ_reg.filter (fun γ => ∃ h : γ ∈ Γ_reg, assignC ⟨γ, h⟩ = C)
        have hlabel_sub (C : Ideal GeoJets) : labels C ⊆ Γ_reg := Finset.filter_subset _ _
        have hcurves_min (C : Ideal GeoJets) (hC : C ∈ curves) :
            (divisorIdeal ZP (K1_13_6.membershipTest g)).IsMinimalPrime C := by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC; exact hassignC_min γ
        have hcurves_nonempty (C : Ideal GeoJets) (hC : C ∈ curves) : (labels C).Nonempty := by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
          exact ⟨γ.val, Finset.mem_filter.mpr ⟨γ.property, γ.property, rfl⟩⟩
        have hcurves_reg (C : Ideal GeoJets) (hC : C ∈ curves) : toGeneric (separant g) ∉ C := by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
          intro hmem
          have h0 := hassignC_le γ hmem
          change MvPolynomial.eval (point γ.val) (toGeneric (separant g)) = 0 at h0
          rw [hev_actual] at h0
          exact (Finset.mem_filter.mp γ.property).2 (hinj_g (h0.trans (map_zero _).symm))
        have hcurves_regF (C : Ideal GeoJets) (hC : C ∈ curves) : toGeneric (separant gs.F) ∉ C := by
          obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
          intro hmem
          have h0 := hassignC_le γ hmem
          change MvPolynomial.eval (point γ.val) (toGeneric (separant gs.F)) = 0 at h0
          rw [hev_actual] at h0
          exact gs.hF_reg γ.val (Finset.mem_filter.mp γ.property).1 (hinj_g (h0.trans (map_zero _).symm))
        let E := K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 4))
        let H := K1_13_6_2_2.generic5 (K1_13_6_2_2.numerator g (taylorLen77 - 3))
        have hE_assoc : Associated (chartOnGraph g E) (chartLocalMap g (toGeneric (K1_13_6.membershipTest g))) := by
          have hk : K1_13.taylorLength = taylorLen77 - 4 + 4 := rfl
          unfold K1_13_6.membershipTest; rw [hk]
          exact chartNum_associated g (taylorLen77 - 4)
        have hH_assoc : Associated (chartOnGraph g H) (chartLocalMap g (toGeneric (K1_13_6.nextTest g))) := by
          have hk : K1_13.taylorLength + 1 = taylorLen77 - 3 + 4 := rfl
          unfold K1_13_6.nextTest; rw [hk]
          exact chartNum_associated g (taylorLen77 - 3)
        let wtC (C : Ideal GeoJets) : ℕ :=
          if hC : C ∈ curves then
            if K1_13_6.cycleLength (divisorIdeal ZP (K1_13_6.membershipTest g)) C (hcurves_min C hC).isPrime = 1
            then 1 else 2
          else 2
        let isSimpleC (C : Ideal GeoJets) : Prop :=
          ∃ hC : C ∈ curves,
            K1_13_6.cycleLength (divisorIdeal ZP (K1_13_6.membershipTest g)) C (hcurves_min C hC).isPrime = 1
        have havailable (C : Ideal GeoJets) : ∃ D ⊆ labels C,
            (isSimpleC C → D = labels C) ∧
            (C ∈ curves → ¬ isSimpleC C → 0 < D.card ∧ K1_13_6.CurveSections (labels C) s D.card ∧
              K1_13_6_2.Demand (labels C) s D) := by
          by_cases hs : isSimpleC C
          · exact ⟨labels C, Finset.Subset.rfl, fun _ => rfl, fun _ hn => (hn hs).elim⟩
          by_cases hC : C ∈ curves
          · obtain ⟨D, hsub, hd⟩ := K1_13_6_2.maximal_demand (labels C) s (hcurves_nonempty C hC)
            exact ⟨D, hsub, fun h => (hs h).elim, fun _ _ => hd⟩
          · exact ⟨∅, Finset.empty_subset _, fun h => (hs h).elim, fun h _ => (hC h).elim⟩
        choose demanded demand_sub demand_simple demand_multiple using havailable
        have hE_not_G : E ∉ G := by
          obtain ⟨C0, hC0⟩ := curves.nonempty_of_ne_empty (by
            obtain ⟨γ0, hγ0⟩ := hne_reg
            exact Finset.Nonempty.ne_empty ⟨assignC ⟨γ0, hγ0⟩, Finset.mem_image.mpr ⟨⟨γ0, hγ0⟩, Finset.mem_attach _ _, rfl⟩⟩)
          exact (chartHmember g ZP C0 gs.hZ_prime hsepgZ hmem_g_not (hcurves_min C0 hC0)
            (hcurves_reg C0 hC0) hG.minimal.isPrime hGdim hE_assoc).1
        have hinj_lift : Set.InjOn (chartGraphLift g) (curves : Set (Ideal GeoJets)) := by
          intro C₁ hC₁ C₂ hC₂ heq
          rw [← chartGraphLift_comap g C₁ (hcurves_min C₁ hC₁).isPrime (hcurves_reg C₁ hC₁),
            ← chartGraphLift_comap g C₂ (hcurves_min C₂ hC₂).isPrime (hcurves_reg C₂ hC₂)]
          exact congrArg (Ideal.comap K1_13_6_2_4.oldEmbedding) heq
        have hC_bound (C : Ideal GeoJets) (hC : C ∈ curves) :
            ((demanded C).card : ℚ) ≤ Cycle95.degree B (chartGraphLift g C) {4} := by
          have hmem_res := chartHmember g ZP C gs.hZ_prime hsepgZ hmem_g_not (hcurves_min C hC)
            (hcurves_reg C hC) hG.minimal.isPrime hGdim hE_assoc
          let U := (demanded C).image (fun γ => chartLiftedPoint g (point γ))
          have hreg_on (γ : K) (hγ : γ ∈ labels C) :
              MvPolynomial.eval (point γ) (toGeneric (separant g)) ≠ 0 := by
            rw [hev_actual]
            exact (map_ne_zero_iff _ hinj_g).mpr (Finset.mem_filter.mp (hlabel_sub C hγ)).2
          have hUcard : U.card = (demanded C).card := by
            apply Finset.card_image_of_injOn
            intro γ hγ δ hδ heq
            have hpt : point γ = point δ := by
              funext i
              have hz := congrFun heq i.castSucc; dsimp only at hz
              rwa [chartLiftedPoint_old g (point γ) (hreg_on γ (demand_sub C hγ)),
                chartLiftedPoint_old g (point δ) (hreg_on δ (demand_sub C hδ))] at hz
            exact hm.distinct (gs.hΓ_sub (Finset.mem_filter.mp (hlabel_sub C (demand_sub C hγ))).1)
              (gs.hΓ_sub (Finset.mem_filter.mp (hlabel_sub C (demand_sub C hδ))).1)
              (Polynomial.map_injective embed embed.injective (K1_13_6_2.actualPoint_injective hpt))
          rw [← hUcard]
          have hge : G ≤ chartGraphLift g C :=
            (show G ≤ K1_13_6_2_4.sectionIdeal G E from le_sup_left).trans
              hmem_res.2.1.minimal.le
          apply Jet91.point_local95 hDB (chartGraphLift g C) hmem_res.2.1.minimal.isPrime hmem_res.2.2 U
          · intro z hz
            obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
            have hγL := demand_sub C hγ
            obtain ⟨hγR, hCeq⟩ := (Finset.mem_filter.mp hγL).2
            exact chartLiftedPoint_mem g C (point γ)
              (fun D hD => (show C ≤ markIdeal (extend (s γ)) from hCeq ▸ hassignC_le ⟨γ, hγR⟩) hD) (hreg_on γ hγL)
          · by_cases hs : isSimpleC C
            ·
              obtain ⟨_, hlen1⟩ := hs
              have hnext_not : toGeneric (K1_13_6.nextTest g) ∉ C := by
                intro hnextC
                have hsg : K1_13_6_3.SimpleCut g ZP C := ⟨hmem_g_not, hcurves_min C hC, hlen1, hnextC⟩
                have hsF : K1_13_6_3.SimpleCut gs.F ZP C :=
                  (simpleCut_iff_of_invariant_2b gs.hZ_prime (hcurves_min C hC).isPrime
                    (le_sup_left.trans (hcurves_min C hC).le) gs.hF_mem (hcurves_regF C hC)
                    gs.hF_inv hgZ (hcurves_reg C hC)).mp hsg
                obtain ⟨γ, hγ⟩ := hcurves_nonempty C hC
                obtain ⟨hγR, hCeq⟩ := (Finset.mem_filter.mp hγ).2
                exact gs.hF_noSimple γ (Finset.mem_filter.mp hγR).1 C hsF (fun D hD => (show C ≤ markIdeal (extend (s γ)) from hCeq ▸ hassignC_le ⟨γ, hγR⟩) hD)
              have hH_not : H ∉ chartGraphLift g C := by
                intro hmem
                have hloc : chartLocalMap g (toGeneric (K1_13_6.nextTest g)) ∈ C.map (chartLocalMap g) :=
                  (C.map (chartLocalMap g)).mem_of_dvd hH_assoc.dvd hmem
                have hold : K1_13_6_2_4.oldEmbedding (toGeneric (K1_13_6.nextTest g)) ∈ chartGraphLift g C := by
                  change chartOnGraph g (K1_13_6_2_4.oldEmbedding _) ∈ C.map (chartLocalMap g)
                  rw [chartOnGraph_old]; exact hloc
                exact hnext_not (chartGraphLift_comap g C (hcurves_min C hC).isPrime (hcurves_reg C hC) ▸ hold)
              refine Or.inr ⟨H, hH_sec.mono hge, hH_not, fun z hz => ?_⟩
              obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
              have hγL := demand_sub C hγ
              have hγR := hlabel_sub C hγL
              have hγZ := (Finset.mem_filter.mp hγR).1
              rw [chartEval_liftedPoint g (point γ) (hreg_on γ hγL)]
              have hgγ : atJet g (extend (s γ)) = 0 := by
                have h0 := gs.hΓ_on γ hγZ hgZ
                change MvPolynomial.eval (point γ) (toGeneric g) = 0 at h0
                rw [hev_actual] at h0; exact hinj_g (h0.trans (map_zero _).symm)
              have hnext0 : MvPolynomial.eval (point γ) (toGeneric (K1_13_6.nextTest g)) = 0 := by
                rw [hev_actual, K1_13_6.nextTest, K1_13_6.eval_jetNumerator _ _ hgγ]
                have hder0 : (Polynomial.derivative^[K1_13.taylorLength + 1]) (extend (s γ)) = 0 :=
                  Polynomial.iterate_derivative_eq_zero (by
                    rw [Polynomial.natDegree_map]; have htl' : K1_13.taylorLength = taylorLen77 := rfl; have := hdegΓ γ (gs.hΓ_sub hγZ); omega)
                rw [hder0, mul_zero, map_zero]
              obtain ⟨u, hu⟩ := hH_assoc
              have h1 := congrArg (chartRegEval g (point γ) (hreg_on γ hγL)) hu
              rw [map_mul, chartRegEval_localMap, hnext0] at h1
              have hune : chartRegEval g (point γ) (hreg_on γ hγL) u ≠ 0 :=
                (u.isUnit.map (chartRegEval g (point γ) (hreg_on γ hγL))).ne_zero
              exact (mul_eq_zero.mp h1).resolve_right hune
            ·
              rcases (demand_multiple C hC hs).2.2 with hone | ⟨x, a, ⟨δ, hδ, hδval⟩, heq⟩
              · exact Or.inl (by rw [hUcard, hone])
              · refine Or.inr ⟨chartValuePoly taylorLen77 g (taylorLen77 - 3) x a,
                  (hV_sec x a).mono hge,
                  ?_, ?_⟩
                · intro hmem
                  have hδR := hlabel_sub C hδ
                  have hδZ := (Finset.mem_filter.mp hδR).1
                  obtain ⟨hδR', hCeq⟩ := (Finset.mem_filter.mp hδ).2
                  have h0 : MvPolynomial.eval (chartLiftedPoint g (point δ))
                      (chartValuePoly taylorLen77 g (taylorLen77 - 3) x a) = 0 :=
                    chartLiftedPoint_mem g C (point δ) (fun D hD => (show C ≤ markIdeal (extend (s δ)) from hCeq ▸ hassignC_le ⟨δ, hδR'⟩) hD)
                      (hreg_on δ hδ) hmem
                  rw [chartEval_liftedPoint g (point δ) (hreg_on δ hδ)] at h0
                  have hgδ : atJet g (extend (s δ)) = 0 := by
                    have h1 := gs.hΓ_on δ hδZ hgZ
                    change MvPolynomial.eval (point δ) (toGeneric g) = 0 at h1
                    rw [hev_actual] at h1; exact hinj_g (h1.trans (map_zero _).symm)
                  exact hδval ((chartValue_section g x a (s δ) (hdegΓ δ (gs.hΓ_sub hδZ)) hgδ
                    (hreg_on δ hδ)).mp h0)
                · intro z hz
                  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
                  have hγL := demand_sub C hγ
                  have hγZ := (Finset.mem_filter.mp (hlabel_sub C hγL)).1
                  rw [chartEval_liftedPoint g (point γ) (hreg_on γ hγL)]
                  have hgγ : atJet g (extend (s γ)) = 0 := by
                    have h1 := gs.hΓ_on γ hγZ hgZ
                    change MvPolynomial.eval (point γ) (toGeneric g) = 0 at h1
                    rw [hev_actual] at h1; exact hinj_g (h1.trans (map_zero _).symm)
                  have hvalγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
                  exact (chartValue_section g x a (s γ) (hdegΓ γ (gs.hΓ_sub hγZ)) hgγ
                    (hreg_on γ hγL)).mpr hvalγ

        have hEbound := Jet91.divisor_local95 B hDB G {4} 3
          hG.minimal.isPrime (by decide) hGdim E hE_sec hE_not_G curves (chartGraphLift g) wtC hinj_lift
          (fun C hC => by
            have hres := chartHmember g ZP C gs.hZ_prime hsepgZ hmem_g_not (hcurves_min C hC)
              (hcurves_reg C hC) hG.minimal.isPrime hGdim hE_assoc
            simpa only [wtC, dite_eq_left hC] using hres.2.1)
        have hsum_dem : (∑ C ∈ curves, (wtC C : ℚ) * ((demanded C).card : ℚ)) ≤
            Cycle95.degree B G {3, 4} :=
          (Finset.sum_le_sum fun C hC => mul_le_mul_of_nonneg_left (hC_bound C hC) (Nat.cast_nonneg _)).trans hEbound
        let simpleC := curves.filter isSimpleC
        let multC := curves.filter (fun C => ¬ isSimpleC C)
        let eM := multC.equivFin
        let C_pieces : K1_13_6.Pieces Γ_reg :=
          { n := multC.card
            piece := fun i => labels (eM.symm i).val
            subset := fun i => hlabel_sub (eM.symm i).val
            degree := fun i => (demanded (eM.symm i).val).card }
        have hmult_mem (i : Fin C_pieces.n) := Finset.mem_filter.mp (eM.symm i).property
        have hC_cap : C_pieces.union.card ≤ 2 * C_pieces.total :=
          Koala6979.Part19.pieces_curve_capacity_integral_79 C_pieces
            (hm.mono (fun γ hγ => gs.hΓ_sub (Finset.mem_filter.mp hγ).1))
            (fun i => (demand_multiple _ (hmult_mem i).1 (hmult_mem i).2).2.1)
            (fun i => (demand_multiple _ (hmult_mem i).1 (hmult_mem i).2).1)
        let B_simple := simpleC.biUnion labels
        have hcov_reg : Γ_reg ⊆ C_pieces.union ∪ B_simple := by
          intro γ hγ
          let C := assignC ⟨γ, hγ⟩
          have hC : C ∈ curves := Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩
          have hlab : γ ∈ labels C := Finset.mem_filter.mpr ⟨hγ, hγ, rfl⟩
          by_cases hs : isSimpleC C
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hs⟩, hlab⟩)
          · have hCm : C ∈ multC := Finset.mem_filter.mpr ⟨hC, hs⟩
            apply Finset.mem_union_left _
            refine Finset.mem_biUnion.mpr ⟨eM ⟨C, hCm⟩, Finset.mem_univ _, ?_⟩
            change γ ∈ labels (eM.symm (eM ⟨C, hCm⟩)).val
            simpa only [Equiv.symm_apply_apply] using hlab
        have htotal : C_pieces.total = ∑ C ∈ multC, (demanded C).card := by
          change ∑ i : Fin multC.card, (demanded (eM.symm i).val).card = _
          rw [Fintype.sum_equiv eM.symm (fun i => (demanded (eM.symm i).val).card)
            (fun C : multC => (demanded C.val).card) (fun _ => rfl), Finset.univ_eq_attach]
          exact Finset.sum_attach multC (fun C => (demanded C).card)
        have hsimple_sum : (∑ C ∈ simpleC, wtC C * (demanded C).card) = ∑ C ∈ simpleC, (labels C).card := by
          refine Finset.sum_congr rfl fun C hC => ?_
          obtain ⟨hCmem, hs⟩ := Finset.mem_filter.mp hC
          obtain ⟨_, hlen1⟩ := hs
          rw [demand_simple C ⟨hCmem, hlen1⟩]; simp [wtC, hCmem, hlen1]
        have hmult_sum : (∑ C ∈ multC, wtC C * (demanded C).card) = 2 * C_pieces.total := by
          rw [htotal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun C hC => ?_
          obtain ⟨hCmem, hns⟩ := Finset.mem_filter.mp hC
          have hne1 : K1_13_6.cycleLength (divisorIdeal ZP (K1_13_6.membershipTest g)) C
              (hcurves_min C hCmem).isPrime ≠ 1 := fun h1 => hns ⟨hCmem, h1⟩
          simp [wtC, hCmem, hne1]
        have hpart := Finset.sum_filter_add_sum_filter_not curves isSimpleC (fun C => wtC C * (demanded C).card)
        have hpay : Γ_reg.card ≤ ∑ C ∈ curves, wtC C * (demanded C).card := by
          have h1 := (Finset.card_le_card hcov_reg).trans (Finset.card_union_le C_pieces.union B_simple)
          have h2 : B_simple.card ≤ ∑ C ∈ simpleC, (labels C).card := Finset.card_biUnion_le
          rw [← hpart, hsimple_sum, hmult_sum]; omega
        exact (by exact_mod_cast hpay : (Γ_reg.card : ℚ) ≤ _).trans hsum_dem
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_reg, Finset.card_empty, Nat.cast_zero]
        exact Cycle95.nonneg95 B hDB.double_zero G {3, 4} hGdim.le

    have hexS (γ : K) (hγ : γ ∈ Γ_sing) :
        ∃ C : Ideal GeoJets, (divisorIdeal ZP (separant g)).IsMinimalPrime C ∧
          C ≤ markIdeal (extend (s γ)) := by
      obtain ⟨hγZ, hsepg0⟩ := Finset.mem_filter.mp hγ
      have hsep_mem : toGeneric (separant g) ∈ markIdeal (extend (s γ)) := by
        change MvPolynomial.eval (point γ) (toGeneric (separant g)) = 0
        rw [hev_actual, hsepg0, map_zero]
      have hle : divisorIdeal ZP (separant g) ≤ markIdeal (extend (s γ)) :=
        sup_le (gs.hΓ_on γ hγZ) ((Ideal.span_singleton_le_iff_mem _).mpr hsep_mem)
      have _ : (markIdeal (extend (s γ))).IsPrime := RingHom.ker_isPrime _
      exact Ideal.exists_minimalPrimes_le hle
    let assignS (γ : Γ_sing) : Ideal GeoJets := Classical.choose (hexS γ.val γ.property)
    have hassignS_min (γ : Γ_sing) := (Classical.choose_spec (hexS γ.val γ.property)).1
    have hassignS_le (γ : Γ_sing) := (Classical.choose_spec (hexS γ.val γ.property)).2
    let S_sing := Γ_sing.attach.image assignS
    let labelsS (C : Ideal GeoJets) : Finset K :=
      Γ_sing.filter (fun γ => ∃ h : γ ∈ Γ_sing, assignS ⟨γ, h⟩ = C)
    have hlabelsS_sub (C : Ideal GeoJets) : labelsS C ⊆ Γ_sing := Finset.filter_subset _ _
    have hS_sing_min (C : Ideal GeoJets) (hC : C ∈ S_sing) :
        (divisorIdeal ZP (separant g)).IsMinimalPrime C := by
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC; exact hassignS_min γ
    have hS_sing_nonempty (C : Ideal GeoJets) (hC : C ∈ S_sing) : (labelsS C).Nonempty := by
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
      exact ⟨γ.val, Finset.mem_filter.mpr ⟨γ.property, γ.property, rfl⟩⟩
    have hS_sing_regF (C : Ideal GeoJets) (hC : C ∈ S_sing) : toGeneric (separant gs.F) ∉ C := by
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
      intro hmem
      have h0 := hassignS_le γ hmem
      change MvPolynomial.eval (point γ.val) (toGeneric (separant gs.F)) = 0 at h0
      rw [hev_actual] at h0
      exact gs.hF_reg γ.val (Finset.mem_filter.mp γ.property).1 (hinj_g (h0.trans (map_zero _).symm))
    have hS_sing_comp (C : Ideal GeoJets) (hC : C ∈ S_sing) :
        K1_13_6_2_4.Component (K1_13_6_2_4.cylinder ZP) (chartGraph g) (K1_13_6_2_4.cylinder C) 1 ∧
        K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder C) 2 ∧
        K1_13_6_2_4.cylinder C ≠ G := by
      have hCmin := hS_sing_min C hC
      have hCprime := hCmin.isPrime
      have hZC : ZP ≤ C := le_sup_left.trans hCmin.le
      have hsepgC : toGeneric (separant g) ∈ C := hCmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have hsepFC : toGeneric (separant gs.F) ∉ C := hS_sing_regF C hC

      have hpfC : toGeneric (K1_13_6.partialFlow g) ∈ C := by
        have hfn : toGeneric (K1_13_6.flowNumerator gs.F g) ∈ C := hZC (gs.hF_inv g hgZ)
        have hfn_eq : toGeneric (K1_13_6.flowNumerator gs.F g) =
            toGeneric (separant gs.F) * toGeneric (K1_13_6.partialFlow g) -
              toGeneric (K1_13_6.partialFlow gs.F) * toGeneric (separant g) := by
          unfold K1_13_6.flowNumerator; simp [toGeneric, map_sub, map_mul]
        rw [hfn_eq] at hfn
        have hmul := (C.sub_mem_iff_left (C.mul_mem_left _ hsepgC)).mp hfn
        exact (hCprime.mem_or_mem hmul).resolve_left hsepFC
      have hgraphC : chartGraph g ∈ K1_13_6_2_4.cylinder C := by
        rw [chartGraph_eq]
        refine Ideal.add_mem _ (Ideal.mem_map_of_mem _ hpfC) ?_
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (C.mul_mem_left _ hsepgC))
      have hcylC_min_sep : (K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP)
          (K1_13_6_2_4.oldEmbedding (toGeneric (separant g)))).IsMinimalPrime (K1_13_6_2_4.cylinder C) := by
        have hsec_eq : K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP)
            (K1_13_6_2_4.oldEmbedding (toGeneric (separant g))) =
            K1_13_6_2_4.cylinder (divisorIdeal ZP (separant g)) := by
          simp [K1_13_6_2_4.sectionIdeal, K1_13_6_2_4.cylinder, divisorIdeal, Ideal.map_sup, Ideal.map_span]
        rw [hsec_eq]
        exact K1_13_6_2_4_4.cylinder_minimal hCmin
      have hsep_not_cylZ : K1_13_6_2_4.oldEmbedding (toGeneric (separant g)) ∉ K1_13_6_2_4.cylinder ZP := by
        intro hm
        have h1 : K1_13_6_2_4_5.substituteLast 0 (K1_13_6_2_4.oldEmbedding (toGeneric (separant g))) ∈ ZP := by
          have hle : K1_13_6_2_4.cylinder ZP ≤ ZP.comap (K1_13_6_2_4_5.substituteLast 0) := by
            rw [K1_13_6_2_4.cylinder, Ideal.map_le_iff_le_comap, Ideal.comap_comap,
              K1_13_6_2_4_5.substituteLast_old, Ideal.comap_id]
          exact hle hm
        have h1' : ((K1_13_6_2_4_5.substituteLast 0).comp K1_13_6_2_4.oldEmbedding) (toGeneric (separant g)) ∈ ZP := h1
        rw [K1_13_6_2_4_5.substituteLast_old] at h1'
        exact hsepgZ h1'
      have hcylC_dim : K1_13_6_2_4.OfDim (K1_13_6_2_4.cylinder C) 2 :=
        K1_13_6_2_4_5.dim_after_proper_cut (d := 2) hZcyl_prime hZcyl_dim hsep_not_cylZ hcylC_min_sep

      have hcylC_min_graph : (K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP) (chartGraph g)).IsMinimalPrime
          (K1_13_6_2_4.cylinder C) := by
        refine ⟨⟨hcylC_min_sep.isPrime, sup_le (Ideal.map_mono hZC)
          ((Ideal.span_singleton_le_iff_mem _).mpr hgraphC)⟩, ?_⟩
        intro Q ⟨hQprime, hQle⟩ hQC
        by_contra hne
        have hlt1 : K1_13_6_2_4.cylinder ZP < Q :=
          lt_of_le_of_ne (le_sup_left.trans hQle) fun hEq =>
            hproperG (hEq ▸ hQle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
        have hlt2 : Q < K1_13_6_2_4.cylinder C := lt_of_le_of_ne hQC fun h => hne h.symm.le

        let _ := hZcyl_prime
        let _ := hQprime
        let _ := hcylC_min_sep.isPrime
        let Rz := K1_13_6_2.GeoJets5 ⧸ K1_13_6_2_4.cylinder ZP
        let mkZ := Ideal.Quotient.mk (K1_13_6_2_4.cylinder ZP)
        let Q' : Ideal Rz := Q.map mkZ
        let C' : Ideal Rz := (K1_13_6_2_4.cylinder C).map mkZ
        have hQ'_prime : Q'.IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact le_sup_left.trans hQle)
        have hC'_prime : C'.IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact Ideal.map_mono hZC)
        have hbot_lt_Q' : (⊥ : Ideal Rz) < Q' := by
          refine lt_of_le_of_ne bot_le fun h0 => ?_
          have hle' : Q ≤ K1_13_6_2_4.cylinder ZP := by
            intro x hx
            have : mkZ x ∈ Q' := Ideal.mem_map_of_mem mkZ hx
            rw [← h0, Ideal.mem_bot] at this
            exact Ideal.Quotient.eq_zero_iff_mem.mp this
          exact hlt1.not_ge hle'
        have hQ'_lt_C' : Q' < C' := by
          refine lt_of_le_of_ne (Ideal.map_mono hQC) fun hEq => ?_
          have hle' : K1_13_6_2_4.cylinder C ≤ Q := by
            intro x hx
            have h1x : mkZ x ∈ Q' := hEq ▸ Ideal.mem_map_of_mem mkZ hx
            obtain ⟨y, hyQ, hyx⟩ := (Ideal.mem_map_iff_of_surjective mkZ Ideal.Quotient.mk_surjective).mp h1x
            have hdiff : x - y ∈ K1_13_6_2_4.cylinder ZP :=
              Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hyx, sub_self])
            have hsum := Q.add_mem ((le_sup_left.trans hQle) hdiff) hyQ
            simpa using hsum
          exact hlt2.not_ge hle'
        have hC'_min : (Ideal.span {mkZ (K1_13_6_2_4.oldEmbedding (toGeneric (separant g)))}).IsMinimalPrime C' := by
          refine ⟨⟨hC'_prime, (Ideal.span_singleton_le_iff_mem _).mpr
            (Ideal.mem_map_of_mem mkZ (hcylC_min_sep.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))⟩, ?_⟩
          intro T' ⟨hT'p, hT'le⟩ hT'C
          let T := T'.comap mkZ
          have hTp : T.IsPrime := Ideal.comap_isPrime mkZ T'
          have hTle : K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP)
              (K1_13_6_2_4.oldEmbedding (toGeneric (separant g))) ≤ T :=
            sup_le (by intro x hx; change mkZ x ∈ T'; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact T'.zero_mem)
              ((Ideal.span_singleton_le_iff_mem _).mpr (hT'le (Ideal.mem_span_singleton_self _)))
          have hTC : T ≤ K1_13_6_2_4.cylinder C := by
            intro x hx
            have h1x : mkZ x ∈ C' := hT'C hx
            obtain ⟨y, hyC, hyx⟩ := (Ideal.mem_map_iff_of_surjective mkZ Ideal.Quotient.mk_surjective).mp h1x
            have hdiff : x - y ∈ K1_13_6_2_4.cylinder ZP :=
              Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hyx, sub_self])
            have hsum := (K1_13_6_2_4.cylinder C).add_mem (Ideal.map_mono hZC hdiff) hyC
            simpa using hsum
          have hCT := hcylC_min_sep.2 ⟨hTp, hTle⟩ hTC
          exact Ideal.map_le_iff_le_comap.mpr hCT
        have hC'_ht1 : C'.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ C' hC'_min
        have hbot0 : (⊥ : Ideal Rz).height = 0 := Ideal.height_bot
        have h1' : (⊥ : Ideal Rz).height < Q'.height := Ideal.height_strict_mono_of_isPrime hbot_lt_Q'
        have h2' : Q'.height < C'.height := Ideal.height_strict_mono_of_isPrime hQ'_lt_C'
        rw [hbot0] at h1'
        have : (2 : ℕ∞) ≤ C'.height := by
          cases hq : Q'.height with
          | top => rw [hq] at h2'; exact absurd h2' (not_lt.mpr le_top)
          | coe k =>
            cases hc : C'.height with
            | top => exact le_top
            | coe m => rw [hq] at h1'; rw [hq, hc] at h2'; norm_cast at h1' h2' ⊢; omega
        exact absurd (this.trans hC'_ht1) (by decide)
      have hne_G : K1_13_6_2_4.cylinder C ≠ G := by
        intro hEq
        have hm : toGeneric (separant g) ∈ G.comap K1_13_6_2_4.oldEmbedding :=
          hEq ▸ Ideal.mem_map_of_mem _ hsepgC
        rw [chartGraphLift_comap g ZP gs.hZ_prime hsepgZ] at hm
        exact hsepgZ hm
      exact ⟨⟨hcylC_min_graph, K1_13_6_2_4.one_le_length hcylC_min_graph⟩, hcylC_dim, hne_G⟩

    let B_20 := Jet91.forms95 A aux (Jet91.stretch D)
    let R_20 := Jet91.raws A aux (Jet91.stretch D)
    have hDB20 : Cycle95.Basis R_20 B_20 := Jet91.stretch_basis95 haux.1 hg_j hg_t2 p₁ p₂
    have hsing_curve_bound (C : Ideal GeoJets) (hC : C ∈ S_sing) :
        ((labelsS C).card : ℚ) ≤ Cycle95.degree B (K1_13_6_2_4.cylinder C) {3, 4} := by
      have hCmin := hS_sing_min C hC
      have hCprime := hCmin.isPrime
      have hsepFC := hS_sing_regF C hC
      obtain ⟨_, hcylC_dim, _⟩ := hS_sing_comp C hC
      have hcylC_prime : (K1_13_6_2_4.cylinder C).IsPrime := by
        have hsec_eq : K1_13_6_2_4.sectionIdeal (K1_13_6_2_4.cylinder ZP)
            (K1_13_6_2_4.oldEmbedding (toGeneric (separant g))) =
            K1_13_6_2_4.cylinder (divisorIdeal ZP (separant g)) := by
          simp [K1_13_6_2_4.sectionIdeal, K1_13_6_2_4.cylinder, divisorIdeal, Ideal.map_sup, Ideal.map_span]
        exact (K1_13_6_2_4_4.cylinder_minimal hCmin).isPrime

      obtain ⟨hFgraph_not, hCF_1, hCF_dim⟩ := chartHgraph gs.F C hCprime hsepFC (d := 1) hcylC_prime hcylC_dim
      have hCF_40 : K1_13_6_2_4.Component (K1_13_6_2_4.cylinder C) ((chartGraph gs.F) ^ 240)
          (chartGraphLift gs.F C) 240 :=
        component_section_pow_ge hcylC_prime hFgraph_not hCF_1.minimal 240 (by decide)
      have hFgraph_pow_not : (chartGraph gs.F) ^ 240 ∉ K1_13_6_2_4.cylinder C :=
        fun h => hFgraph_not (hcylC_prime.mem_of_pow_mem 240 h)

      have hFgraph_box : Contact83Low48BentSupport.Box (Contact83Low48BentSupport.graph ⟨600, 400, 100⟩) (chartGraph gs.F) :=
        (Contact83Low48BentSupport.chart_support ⟨by change 400 ≤ 600; omega, by change 3 * 100 ≤ 400; omega⟩ (by change 1 ≤ 100; omega) gs.hF_box).1
      have hFgraph40_sec : PolyCycle91.Section R 3 ((chartGraph gs.F) ^ 240) := by
        have hpow_box : ∀ n : ℕ, ∀ m ∈ ((chartGraph gs.F) ^ n).support,
            Contact83Low48BentLattice.Allowed (Contact83Low48BentLattice.Scale n (Contact83Low48BentSupport.graph ⟨600, 400, 100⟩)) m := by
          intro n; induction n with
          | zero =>
            intro m hm
            rw [pow_zero] at hm
            have hm0 : m = 0 := Finset.mem_singleton.mp (MvPolynomial.support_C_subset (show m ∈ (MvPolynomial.C (1 : GeoField) : K1_13_6_2.GeoJets5).support by simpa using hm))
            subst hm0; simp [Contact83Low48BentLattice.Allowed]
          | succ n ih =>
            intro m hm
            rw [pow_succ] at hm
            obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            have ha' := ih a ha
            have hb' := hFgraph_box b hb
            simp only [Contact83Low48BentLattice.Allowed, Contact83Low48BentLattice.Scale, K1_13.Shape.scale,
              Contact83Low48BentSupport.graph, Finsupp.add_apply, Nat.add_mul, one_mul] at ha' hb' ⊢
            omega
        apply Jet91.section_low (A:=A) (a:=aux) (W:=Jet91.lam g0_box (taylorLen77 - 4))
        intro m hm
        have h40 := hpow_box 240 m hm
        simp only [Contact83Low48BentLattice.Allowed, Contact83Low48BentLattice.Scale, K1_13.Shape.scale,
          Contact83Low48BentSupport.graph] at h40
        simp only [Contact83Low48BentLattice.Allowed,Jet91.lam,Contact83Low48BentSupport.lifted]
        have hk : taylorLen77 - 4 = 133668 := rfl
        rw [hk]
        have hgb : 6 ≤ g0_box.b := by omega
        have hgj : 6 ≤ g0_box.j := by omega
        have h1 : 133668 * 5 ≤ 133668 * (g0_box.b - 1) := Nat.mul_le_mul_left _ (by omega)
        have h2 : 133668 * 4 ≤ 133668 * (g0_box.j - 2) := Nat.mul_le_mul_left _ (by omega)
        have h3 : 133668 * 1 ≤ 133668 * g0_box.t := Nat.mul_le_mul_left _ hg_t
        exact ⟨by omega,by omega,by omega,by omega⟩
      have hcut40 := Cycle95.divisor95 B hDB.double_zero hDB.double_coordinates
        (K1_13_6_2_4.cylinder C) {4} 3 hcylC_prime (by decide) hcylC_dim ((chartGraph gs.F) ^ 240)
        (hDB.own hFgraph40_sec)
        (hDB.cube hFgraph40_sec) (hDB.six hFgraph40_sec) hFgraph_pow_not
        {chartGraphLift gs.F C} id (fun _ => 240) (fun _ _ _ _ h => h)
        (fun Q hQ => by obtain rfl := Finset.mem_singleton.mp hQ; exact hCF_40)
      have hcut40' : (240 : ℚ) * Cycle95.degree B (chartGraphLift gs.F C) {4} ≤
          Cycle95.degree B (K1_13_6_2_4.cylinder C) {3, 4} := by
        simpa only [Finset.sum_singleton, id_eq, Nat.cast_ofNat] using hcut40

      obtain ⟨T_C, hTC_sub, hTC_pos, hTC_curv, hTC_dem⟩ :=
        K1_13_6_2.maximal_demand (labelsS C) s (hS_sing_nonempty C hC)
      let P1 : K1_13_6.Pieces (labelsS C) :=
        { n := 1, piece := fun _ => labelsS C, subset := fun _ => Finset.Subset.rfl, degree := fun _ => T_C.card }
      have hcard_le_2T : (labelsS C).card ≤ 2 * T_C.card := by
        have hcap := Koala6979.Part19.pieces_curve_capacity_integral_79 P1
          (hm.mono (fun γ hγ => gs.hΓ_sub (Finset.mem_filter.mp (hlabelsS_sub C hγ)).1))
          (fun _ => hTC_curv) (fun _ => hTC_pos)
        have hunion : P1.union = labelsS C := by simp [K1_13_6.Pieces.union, P1]
        have htot : P1.total = T_C.card := by simp [K1_13_6.Pieces.total, P1]
        rwa [hunion, htot] at hcap

      let U := T_C.image (fun γ => chartLiftedPoint gs.F (point γ))
      have hregF_on (γ : K) (hγ : γ ∈ labelsS C) :
          MvPolynomial.eval (point γ) (toGeneric (separant gs.F)) ≠ 0 := by
        rw [hev_actual]
        exact (map_ne_zero_iff _ hinj_g).mpr (gs.hF_reg γ (Finset.mem_filter.mp (hlabelsS_sub C hγ)).1)
      have hUcard : U.card = T_C.card := by
        apply Finset.card_image_of_injOn
        intro γ hγ δ hδ heq
        have hpt : point γ = point δ := by
          funext i
          have hz := congrFun heq i.castSucc; dsimp only at hz
          rwa [chartLiftedPoint_old gs.F (point γ) (hregF_on γ (hTC_sub hγ)),
            chartLiftedPoint_old gs.F (point δ) (hregF_on δ (hTC_sub hδ))] at hz
        exact hm.distinct (gs.hΓ_sub (Finset.mem_filter.mp (hlabelsS_sub C (hTC_sub hγ))).1)
          (gs.hΓ_sub (Finset.mem_filter.mp (hlabelsS_sub C (hTC_sub hδ))).1)
          (Polynomial.map_injective embed embed.injective (K1_13_6_2.actualPoint_injective hpt))
      have hT_bound : (T_C.card : ℚ) ≤ Cycle95.degree B_20 (chartGraphLift gs.F C) {4} := by
        rw [← hUcard]
        apply Cycle95.point95 hDB20 (chartGraphLift gs.F C) hCF_1.minimal.isPrime hCF_dim U
        · intro z hz
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
          have hγL := hTC_sub hγ
          obtain ⟨hγS, hCeq⟩ := (Finset.mem_filter.mp hγL).2
          exact chartLiftedPoint_mem gs.F C (point γ)
            (fun D hD => (show C ≤ markIdeal (extend (s γ)) from hCeq ▸ hassignS_le ⟨γ, hγS⟩) hD) (hregF_on γ hγL)
        · rcases hTC_dem with hone | ⟨x, a, ⟨δ, hδ, hδval⟩, heq⟩
          · exact Or.inl (by rw [hUcard, hone])
          · have hFval_sec : PolyCycle91.Section R_20 4
                (chartValuePoly taylorLen77 gs.F (taylorLen77 - 3) x a) := by
              have hbox := chartValuePoly_section (p := ⟨600, 400, 100⟩) ⟨by change 400 ≤ 600; omega, by change 3 * 100 ≤ 400; omega⟩ (by change 1 ≤ 100; omega) gs.hF_box
                taylorLen77 (taylorLen77 - 3) (by rw [htl]; omega) x a
              generalize chartValuePoly taylorLen77 gs.F (taylorLen77 - 3) x a = D_val at hbox ⊢
              apply Jet91.section_low (A:=A) (a:=aux)
                (W:=Jet91.Scale 120 (Jet91.lam g0_box (taylorLen77 - 3)))
              intro m hm
              have h1 := hbox m hm
              simp only [Contact83Low48BentLattice.Allowed, Contact83Low48BentSupport.lifted] at h1
              simp only [Contact83Low48BentLattice.Allowed,Jet91.Scale,Jet91.lam,K1_13.Shape.scale,
                Contact83Low48BentSupport.lifted]
              have hk : taylorLen77 - 3 = 133669 := rfl
              rw [hk] at h1 ⊢
              have hgb : 6 ≤ g0_box.b := by omega
              have hgj : 6 ≤ g0_box.j := by omega
              have hb1 : 133669 * 5 ≤ 133669 * (g0_box.b - 1) := Nat.mul_le_mul_left _ (by omega)
              have hj1 : 133669 * 4 ≤ 133669 * (g0_box.j - 2) := Nat.mul_le_mul_left _ (by omega)
              have ht1 : 133669 * 1 ≤ 133669 * g0_box.t := Nat.mul_le_mul_left _ hg_t
              have hh1 : 66835 ≤ min (1 + 133669) ((2 + 133669 * g0_box.t) / 2) :=
                le_min (by omega) (by omega)
              have h1d : m 4 ≤ 1 + 133669 := h1.2.2.2.trans (min_le_left _ _)
              refine ⟨by omega, by omega, by omega, by omega⟩
            refine Or.inr ⟨chartValuePoly taylorLen77 gs.F (taylorLen77 - 3) x a, hFval_sec, ?_, ?_⟩
            · intro hmem
              have hδZ := (Finset.mem_filter.mp (hlabelsS_sub C hδ)).1
              obtain ⟨hδS', hCeq⟩ := (Finset.mem_filter.mp hδ).2
              have h0 : MvPolynomial.eval (chartLiftedPoint gs.F (point δ))
                  (chartValuePoly taylorLen77 gs.F (taylorLen77 - 3) x a) = 0 :=
                chartLiftedPoint_mem gs.F C (point δ) (fun D hD => (show C ≤ markIdeal (extend (s δ)) from hCeq ▸ hassignS_le ⟨δ, hδS'⟩) hD)
                  (hregF_on δ hδ) hmem
              rw [chartEval_liftedPoint gs.F (point δ) (hregF_on δ hδ)] at h0
              have hFδ : atJet gs.F (extend (s δ)) = 0 := by
                have h1 := gs.hΓ_on δ hδZ gs.hF_mem
                change MvPolynomial.eval (point δ) (toGeneric gs.F) = 0 at h1
                rw [hev_actual] at h1; exact hinj_g (h1.trans (map_zero _).symm)
              exact hδval ((chartValue_section gs.F x a (s δ) (hdegΓ δ (gs.hΓ_sub hδZ)) hFδ
                (hregF_on δ hδ)).mp h0)
            · intro z hz
              obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
              have hγL := hTC_sub hγ
              have hγZ := (Finset.mem_filter.mp (hlabelsS_sub C hγL)).1
              rw [chartEval_liftedPoint gs.F (point γ) (hregF_on γ hγL)]
              have hFγ : atJet gs.F (extend (s γ)) = 0 := by
                have h1 := gs.hΓ_on γ hγZ gs.hF_mem
                change MvPolynomial.eval (point γ) (toGeneric gs.F) = 0 at h1
                rw [hev_actual] at h1; exact hinj_g (h1.trans (map_zero _).symm)
              have hvalγ := (Finset.mem_filter.mp (heq ▸ hγ)).2
              exact (chartValue_section gs.F x a (s γ) (hdegΓ γ (gs.hΓ_sub hγZ)) hFγ
                (hregF_on γ hγL)).mpr hvalγ
      have hscale20 : Cycle95.degree B_20 (chartGraphLift gs.F C) {4} =
          (120 : ℚ) * Cycle95.degree B (chartGraphLift gs.F C) {4} :=
        Jet91.stretch_curve95 haux.1 hg_t2 hg_b hg_j p₁ p₂ _ hCF_dim.le
      have hcard_q : ((labelsS C).card : ℚ) ≤ 2 * (T_C.card : ℚ) := by exact_mod_cast hcard_le_2T
      linarith [hcard_q, hT_bound, hscale20, hcut40']

    have hsing_sum : (Γ_sing.card : ℚ) ≤
        ∑ C ∈ S_sing, Cycle95.degree B (K1_13_6_2_4.cylinder C) {3, 4} := by
      have hcov_s : Γ_sing ⊆ S_sing.biUnion labelsS := by
        intro γ hγ
        exact Finset.mem_biUnion.mpr ⟨assignS ⟨γ, hγ⟩,
          Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩,
          Finset.mem_filter.mpr ⟨hγ, hγ, rfl⟩⟩
      have hcard_s : Γ_sing.card ≤ ∑ C ∈ S_sing, (labelsS C).card :=
        (Finset.card_le_card hcov_s).trans Finset.card_biUnion_le
      exact (by exact_mod_cast hcard_s : (Γ_sing.card : ℚ) ≤ _).trans
        (Finset.sum_le_sum fun C hC => hsing_curve_bound C hC)
    let comps : Finset (Ideal K1_13_6_2.GeoJets5) := insert G (S_sing.image K1_13_6_2_4.cylinder)
    have hG_not_in : G ∉ S_sing.image K1_13_6_2_4.cylinder := by
      intro hmem
      obtain ⟨C, hC, hEq⟩ := Finset.mem_image.mp hmem
      exact (hS_sing_comp C hC).2.2 hEq
    have hdiv_all := Cycle95.divisor95 B hDB.double_zero hDB.double_coordinates
      (K1_13_6_2_4.cylinder ZP) {3, 4} 2 hZcyl_prime (by decide) hZcyl_dim (chartGraph g)
      (hDB.own hbox_g) (hDB.cube hbox_g) (hDB.six hbox_g)
      hproperG comps id (fun _ => 1) (fun _ _ _ _ h => h)
      (fun Q hQ => by
        rcases Finset.mem_insert.mp hQ with rfl | hQimg
        · exact hG
        · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hQimg
          exact (hS_sing_comp C hC).1)
    have hsum_comps : (∑ Q ∈ comps, ((1 : ℕ) : ℚ) * Cycle95.degree B (id Q) {3, 4}) =
        Cycle95.degree B G {3, 4} +
          ∑ C ∈ S_sing, Cycle95.degree B (K1_13_6_2_4.cylinder C) {3, 4} := by
      simp only [Nat.cast_one, one_mul, comps, Finset.sum_insert hG_not_in]
      congr 1
      exact Finset.sum_image (fun C₁ _ C₂ _ h => K1_13_6_2_4.cylinder_injective h)
    have hZ_q : ((Γ_of ZP).card : ℚ) = (Γ_reg.card : ℚ) + (Γ_sing.card : ℚ) := by
      exact_mod_cast hcard_split
    rw [hsum_comps] at hdiv_all; linarith [hZ_q, hreg_bound, hsing_sum, hdiv_all]

  have hcharge : (∑ ZP ∈ T_act, ((v₁ ZP * v₂ ZP * (Γ_of ZP).card : ℕ) : ℚ)) ≤
      Cycle95.degree B ⊥ Finset.univ := by
    refine le_trans (Finset.sum_le_sum fun ZP hZP => ?_) hsumZ
    push_cast
    exact mul_le_mul_of_nonneg_left (hfibre ZP hZP) (by positivity)
  have hcount := (mul_le_mul_of_nonneg_left hcharge (by norm_num : (0 : ℚ) ≤ 1920)).trans hbudget
  rw [hsum_eq]
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast
  simpa only [Finset.mul_sum, Nat.cast_mul] using hcount
end
end Koala6978.Jet4.Subcase2b
end


#print axioms Koala6978.Jet4.Subcase2b.bent_mixed_weighted_raw95
