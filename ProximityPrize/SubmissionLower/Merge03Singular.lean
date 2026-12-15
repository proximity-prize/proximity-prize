import ProximityPrize.SubmissionLower.Merge03Row

/-! Selected geometry from Jet4_Subcase2bSingA, Jet4_Subcase2bSing. -/

set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000
namespace Koala6978.Jet4.Subcase2bSing
noncomputable section
open Finset MvPolynomial Ideal
open K1 (K)
open K1_13 (Geom Row InBox shape indexDegree)
open K1_13_7_2 (liftLower lowerFlow)
open K1_13_6 (GenericField GeoField GeoJets toGeneric separant)
open Koala6978.Jet4.Subcase2b (GenJets toGen)
open scoped BigOperators
lemma map_ne_zero_gf {d : Polynomial Geom} (hd : d ≠ 0) :
    algebraMap (Polynomial Geom) GenericField d ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hd
theorem clearDenom_genJets (P' : GenJets) (hP'0 : P' ≠ 0) :
    ∃ (Q' : Row 4) (d : Polynomial Geom), Q' ≠ 0 ∧ d ≠ 0 ∧
      toGen Q' = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * P' := by
  classical
  have hfrac : ∀ m ∈ P'.support, ∃ num den : Polynomial Geom, den ≠ 0 ∧
      P'.coeff m = algebraMap (Polynomial Geom) GenericField num /
        algebraMap (Polynomial Geom) GenericField den := fun m _ => by
    obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial Geom)) (P'.coeff m)
    refine ⟨num, den.val, mem_nonZeroDivisors_iff_ne_zero.mp den.property, ?_⟩
    rw [eq_div_iff (map_ne_zero_gf (mem_nonZeroDivisors_iff_ne_zero.mp den.property))]
    exact hden
  choose num den hden0 hcoeff using hfrac
  let d : Polynomial Geom := ∏ m ∈ P'.support.attach, den m.1 m.2
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hden0 m.1 m.2
  let Q' : Row 4 := ∑ m ∈ P'.support.attach,
    MvPolynomial.monomial m.1 (num m.1 m.2 * ∏ m' ∈ P'.support.attach.erase m, den m'.1 m'.2)
  have hto : toGen Q' = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * P' := by
    ext m; unfold Q' toGen; rw [map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    by_cases hm : m ∈ P'.support
    · let m0 : {x // x ∈ P'.support} := ⟨m, hm⟩
      rw [Finset.sum_eq_single m0]
      · rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, if_pos rfl, hcoeff m hm]
        have hprod : d = den m hm * ∏ m' ∈ P'.support.attach.erase m0, den m'.1 m'.2 :=
          (Finset.mul_prod_erase P'.support.attach (fun x => den x.1 x.2) (Finset.mem_attach _ _)).symm
        rw [hprod, map_mul, map_mul]
        have hdi : algebraMap (Polynomial Geom) GenericField (den m hm) ≠ 0 :=
          map_ne_zero_gf (hden0 m hm)
        field_simp [hdi]; ring
      · intro x _ hne; rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, if_neg (fun h => hne (Subtype.ext h))]
      · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
    · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial, if_neg (fun (h : x.1 = m) => hm (h ▸ x.2))]
  have hQ'0 : Q' ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hto
    have hdnz : algebraMap (Polynomial Geom) GenericField d ≠ 0 := map_ne_zero_gf hd0
    apply hP'0; ext m; have := congrArg (fun R : GenJets => R.coeff m) hto.symm
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hdnz
  exact ⟨Q', d, hQ'0, hd0, hto⟩
theorem shape_separant_le {g : Row 4} {b j t : ℕ} (hg : InBox (shape g) ⟨b, j, t⟩) :
    InBox (shape (separant g)) ⟨b - 1, j - 3, t - 1⟩ := by
  have hsupp : ∀ m ∈ (separant g).support, m + Finsupp.single (3 : Fin 4) 1 ∈ g.support := fun m hm => by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    change (MvPolynomial.pderiv 3 g).coeff m ≠ 0 at hm
    rw [MvPolynomial.coeff_pderiv] at hm
    intro h0; exact hm (by rw [h0, zero_mul])
  refine ⟨Finset.sup_le fun m hm => ?_, Finset.sup_le fun m hm => ?_, ?_⟩
  · have h1 := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ c => c) (hsupp m hm)
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
    have hgb : g.totalDegree ≤ b := hg.1
    change (g.support.sup fun s => s.sum fun _ c => c) ≤ b at hgb
    change m.sum (fun _ c => c) ≤ b - 1; omega
  · have h1 : (m + Finsupp.single (3 : Fin 4) 1).sum (fun i c => i.val * c) ≤ K1_13.indexDegree g :=
      Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun i c => i.val * c) (hsupp m hm)
    rw [Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _),
      Finsupp.sum_single_index (by simp)] at h1
    have hgj : K1_13.indexDegree g ≤ j := hg.2.1
    have hle : m.sum (fun i c => i.val * c) + 3 ≤ j := by
      have h31 : (3 : Fin 4).val * 1 = 3 := rfl
      have := h1.trans hgj; rwa [h31] at this
    change m.sum (fun i c => i.val * c) ≤ j - 3; omega
  · change (separant g).degreeOf 3 ≤ t - 1
    rw [MvPolynomial.degreeOf_eq_sup]; refine Finset.sup_le fun m hm => ?_
    have h1 : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) ≤ g.degreeOf 3 := by
      rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) (hsupp m hm)
    have hgt : g.degreeOf 3 ≤ t := hg.2.2
    have h3 : ((m + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3) = m 3 + 1 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
    omega
theorem shape_iter_separant_le {g : Row 4} {b j t : ℕ} (hg : InBox (shape g) ⟨b, j, t⟩) (k : ℕ) :
    InBox (shape (separant^[k] g)) ⟨b - k, j - 3 * k, t - k⟩ := by
  induction k with
  | zero => simpa using hg
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h1 := shape_separant_le ih
    exact ⟨by have := h1.1; omega, by have := h1.2.1; omega, by have := h1.2.2; omega⟩
theorem shape_lowerFlow_le {q : Row 3} {b j : ℕ} (hb : 1 ≤ b) (hj : 2 ≤ j)
    (hqb : q.totalDegree ≤ b) (hqj : K1_13.indexDegree q ≤ j) :
    InBox (shape (lowerFlow q)) ⟨b, j + 1, 1⟩ := by
  have lift_weight (w : Fin 4 → ℕ) :
      (liftLower q).weightedTotalDegree w = q.weightedTotalDegree (w ∘ Fin.castSucc) :=
    MvPolynomial.weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)
  refine ⟨?_, ?_, ?_⟩
  · have h := K1_13_7_2_1.partialFlow_weight 1 b 0 (by simp) (fun _ => hb) (liftLower q) (by
      simpa only [lift_weight, show (1 : Fin 4 → ℕ) ∘ Fin.castSucc = 1 from rfl,
        MvPolynomial.weightedTotalDegree_one] using hqb)
    simpa only [shape, lowerFlow, MvPolynomial.weightedTotalDegree_one, Nat.add_zero] using h
  · have hidx (n : ℕ) (P : Row n) : P.weightedTotalDegree (Fin.val : Fin n → ℕ) = K1_13.indexDegree P := by
      unfold MvPolynomial.weightedTotalDegree K1_13.indexDegree
      refine Finset.sup_congr rfl fun m _ => ?_
      change m.sum (fun i c => c * i.val) = m.sum (fun i c => i.val * c)
      exact Finsupp.sum_congr fun _ _ => Nat.mul_comm _ _
    have h := K1_13_7_2_1.partialFlow_weight Fin.val j 1 (fun i => by simp [Fin.val_succ])
      (fun i => (Nat.le_of_lt_succ i.isLt).trans hj) (liftLower q) (by
        simpa only [lift_weight, show (Fin.val : Fin 4 → ℕ) ∘ Fin.castSucc = Fin.val from rfl, hidx 3 q] using hqj)
    change K1_13.indexDegree (K1_13_6.partialFlow (liftLower q)) ≤ j + 1
    exact (hidx 4 (K1_13_6.partialFlow (liftLower q))).symm.trans_le h
  · let w : Fin 4 → ℕ := Pi.single 3 1
    have h := K1_13_7_2_1.partialFlow_weight w 0 1 (fun i => by fin_cases i <;> decide)
      (fun i => by fin_cases i <;> decide) (liftLower q) (by
        simp [w, MvPolynomial.weightedTotalDegree_piSingle, K1_13_7_2_1.degreeOf_liftLower])
    simpa [shape, lowerFlow, w, MvPolynomial.weightedTotalDegree_piSingle] using h
theorem separant_lowerFlow_eq (q : Row 3) :
    separant (lowerFlow q) = MvPolynomial.C (Polynomial.C (3 : Geom)) * liftLower (MvPolynomial.pderiv (2 : Fin 3) q) := by
  unfold separant lowerFlow K1_13_6.partialFlow
  simp only [map_add, map_sum, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hp3_lift (r : Row 3) : MvPolynomial.pderiv (3 : Fin 4) (liftLower r) = 0 := by
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars]
    intro hv; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hv)
    exact Fin.castSucc_ne_last i hi
  have hp3_coeff : MvPolynomial.pderiv (3 : Fin 4) (K1_13_6.coefficientDerivative (liftLower q)) = 0 := by
    unfold K1_13_6.coefficientDerivative; rw [map_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    have hu3 : u 3 = 0 := by
      rw [liftLower] at hu
      have him : u ∈ Finset.image (Finsupp.mapDomain (Fin.castSucc : Fin 3 → Fin 4)) q.support := by
        rwa [← MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 3)]
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp him
      simp [Finsupp.mapDomain_of_notMem_range]
    ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial, if_neg (fun heq => by
      have := congrArg (fun f : Fin 4 →₀ ℕ => f 3) heq
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega), zero_mul]; rfl
  have hp3_pd (i : Fin 3) :
      MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.pderiv i.castSucc (liftLower q)) = 0 := by
    rw [MvPolynomial.pderiv_comm, hp3_lift, map_zero]
  have hp3_X (j : Fin 4) : MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.X j : Row 4) = if j = 3 then 1 else 0 := by
    rw [MvPolynomial.pderiv_X]; by_cases h : j = 3
    · subst h; simp
    · simp [h, Pi.single_eq_of_ne h]
  simp only [Derivation.leibniz, smul_eq_mul, hp3_coeff, hp3_pd, hp3_X, MvPolynomial.pderiv_C, mul_zero, zero_mul, add_zero, zero_add]
  have h03 : Fin.succ (0 : Fin 3) ≠ (3 : Fin 4) := by decide
  have h13 : Fin.succ (1 : Fin 3) ≠ (3 : Fin 4) := by decide
  have h23 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [if_neg h03, if_neg h13, if_pos h23]
  have hp2_eq : MvPolynomial.pderiv (2 : Fin 3).castSucc (liftLower q) = liftLower (MvPolynomial.pderiv (2 : Fin 3) q) := by
    ext m
    simp only [liftLower, MvPolynomial.coeff_pderiv]
    by_cases hm3 : m 3 = 0
    · let m3 : Fin 3 →₀ ℕ := m.comapDomain Fin.castSucc (Fin.castSucc_injective 3).injOn
      have hm_eq : m = Finsupp.mapDomain Fin.castSucc m3 := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [hm3, Finsupp.mapDomain_of_notMem_range]
        · exact (Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) m3 j).symm
      have hadd : m + Finsupp.single (2 : Fin 3).castSucc 1 = Finsupp.mapDomain Fin.castSucc (m3 + Finsupp.single (2 : Fin 3) 1) := by
        rw [hm_eq, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      rw [hadd, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3),
        hm_eq, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 3), MvPolynomial.coeff_pderiv]
      congr 1; rw [← hm_eq]; rfl
    · have hnot : m ∉ Set.range (Finsupp.mapDomain (Fin.castSucc : Fin 3 → Fin 4)) := by
        rintro ⟨u, hu⟩; apply hm3; rw [← hu]; simp [Finsupp.mapDomain_of_notMem_range]
      have hnot' : m + Finsupp.single (2 : Fin 3).castSucc 1 ∉ Set.range (Finsupp.mapDomain (Fin.castSucc : Fin 3 → Fin 4)) := by
        rintro ⟨u, hu⟩; apply hm3
        have h3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hu
        simp [Finsupp.mapDomain_of_notMem_range] at h3; exact h3.symm
      rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => (hnot' ⟨u, hu⟩).elim),
        MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => (hnot ⟨u, hu⟩).elim), zero_mul]
  rw [hp2_eq]; norm_num; ring
theorem isUnit_natCast_geoJets {n : ℕ} (hndvd : ¬ K1.p ∣ n) : IsUnit (n : GeoJets) := by
  have hne : (n : K) ≠ 0 := fun h0 => hndvd ((CharP.cast_eq_zero_iff K K1.p n).mp h0)
  have h1 : (n : Geom) ≠ 0 := fun h0 => hne (K1_13.embed.injective (by rw [map_natCast, map_zero]; exact h0))
  have h2 : (n : Polynomial Geom) ≠ 0 := fun h0 => h1 (by
    have hc := congrArg (fun p : Polynomial Geom => p.coeff 0) h0
    simpa [Polynomial.C_eq_natCast] using hc)
  have h3 : (n : GenericField) ≠ 0 := fun h0 => h2 (IsFractionRing.injective (Polynomial Geom) GenericField (by rw [map_natCast, map_zero]; exact h0))
  have hneG : (n : GeoField) ≠ 0 := fun h0 => h3 ((algebraMap GenericField GeoField).injective (by rw [map_natCast, map_zero]; exact h0))
  have hc : (n : GeoJets) = MvPolynomial.C (n : GeoField) := (map_natCast MvPolynomial.C n).symm
  rw [hc]; exact (isUnit_iff_ne_zero.mpr hneG).map MvPolynomial.C
theorem separant_lowerFlow_mem_iff {P : Ideal GeoJets} (hPp : P.IsPrime) (q : Row 3) :
    toGeneric (separant (lowerFlow q)) ∈ P ↔ toGeneric (liftLower (MvPolynomial.pderiv (2 : Fin 3) q)) ∈ P := by
  rw [separant_lowerFlow_eq]
  have hmul : toGeneric (MvPolynomial.C (Polynomial.C (3 : Geom)) * liftLower (MvPolynomial.pderiv (2 : Fin 3) q)) =
      (3 : GeoJets) * toGeneric (liftLower (MvPolynomial.pderiv (2 : Fin 3) q)) := by
    unfold toGeneric; rw [map_mul, MvPolynomial.map_C]
    have h3 : MvPolynomial.C (K1_13_6.genericCoeffs (Polynomial.C (3 : Geom))) = (3 : GeoJets) := by
      have : (3 : Geom) = ((3 : ℕ) : Geom) := by norm_num
      rw [this, Polynomial.C_eq_natCast, map_natCast, map_natCast]; norm_num
    rw [h3]
  rw [hmul]
  have h3u : IsUnit (3 : GeoJets) := by
    simpa using isUnit_natCast_geoJets (n := 3) (by decide)
  constructor
  · intro hmem; rcases hPp.mem_or_mem hmem with h1 | h2
    · exact absurd (Ideal.eq_top_of_isUnit_mem P h1 h3u) hPp.ne_top
    · exact h2
  · intro hmem; exact Ideal.mul_mem_left P _ hmem
end
end Koala6978.Jet4.Subcase2bSing
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 50000
namespace Koala6978.Jet4.Subcase2bSing
noncomputable section
open Finset MvPolynomial Ideal
open K1_13 (Geom Row atJet)
open K1_13_7_2 (liftLower lowerFlow)
open K1_13_6 (GenericField GeoField GeoJets toGeneric markIdeal separant intersectionIdeal Invariant)
open Koala6978.Jet4.AlgGeo (hasseDeriv)
open Koala6978.Jet4.Subcase2bRow4 (genToGeo_toGen)
open Koala6978.Jet4.Subcase2b (GenJets genToGeo toGen)
open scoped BigOperators
theorem trueWeight_lowerFlow {q : Row 3} {D : ℕ} (hTW : K1_13.TrueWeightLE (liftLower q) D) :
    K1_13.TrueWeightLE (lowerFlow q) D := by
  let P := liftLower q
  have hCD : K1_13.TrueWeightLE (K1_13_6.coefficientDerivative P) D := by
    intro u hu
    have hcoeff : (K1_13_6.coefficientDerivative P).coeff u = (P.coeff u).derivative := by
      unfold K1_13_6.coefficientDerivative; rw [MvPolynomial.coeff_sum]
      by_cases hup : u ∈ P.support
      · rw [Finset.sum_eq_single u]
        · simp
        · intro b _ hbu; rw [MvPolynomial.coeff_monomial, if_neg hbu]
        · intro h; exact (h hup).elim
      · rw [Finset.sum_eq_zero fun b hb => by rw [MvPolynomial.coeff_monomial, if_neg (fun (h : b = u) => hup (h ▸ hb))],
          MvPolynomial.notMem_support_iff.mp hup, Polynomial.derivative_zero]
    have hmemP : u ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hu ⊢; rw [hcoeff] at hu
      intro h0; exact hu (by rw [h0, Polynomial.derivative_zero])
    have hle := hTW u hmemP
    rw [hcoeff]
    have hd : (P.coeff u).derivative.natDegree ≤ (P.coeff u).natDegree :=
      (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _)
    exact (Nat.add_le_add_right hd _).trans hle
  have hterm (i : Fin 3) : K1_13.TrueWeightLE
      (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
        MvPolynomial.pderiv i.castSucc P) D := by
    intro u hu
    have hne := MvPolynomial.mem_support_iff.mp hu
    have hsi : i.succ ∈ u.support := by
      by_contra hnot
      apply hne
      rw [mul_assoc, MvPolynomial.coeff_C_mul, mul_comm (MvPolynomial.X i.succ),
        MvPolynomial.coeff_mul_X', if_neg hnot, mul_zero]
    have hsi_le : Finsupp.single i.succ 1 ≤ u := by
      intro j; by_cases hj : j = i.succ
      · subst hj; rw [Finsupp.single_eq_same]; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsi)
      · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
    let v := u - Finsupp.single i.succ 1
    have hv_add : v + Finsupp.single i.succ 1 = u := tsub_add_cancel_of_le hsi_le
    have hcoeff : (MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
        MvPolynomial.pderiv i.castSucc P).coeff u =
        Polynomial.C ((i.val + 1 : ℕ) : Geom) *
          (P.coeff (v + Finsupp.single i.castSucc 1) * ((v i.castSucc + 1 : ℕ) : Polynomial Geom)) := by
      rw [mul_assoc, MvPolynomial.coeff_C_mul, mul_comm (MvPolynomial.X i.succ),
        MvPolynomial.coeff_mul_X', if_pos hsi, MvPolynomial.coeff_pderiv]; simp [v]
    have hmemP : v + Finsupp.single i.castSucc 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hu ⊢; rw [hcoeff] at hu
      intro h0; exact hu (by rw [h0, zero_mul, mul_zero])
    have hle := hTW (v + Finsupp.single i.castSucc 1) hmemP
    have hdeg : ((MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) * MvPolynomial.X i.succ *
        MvPolynomial.pderiv i.castSucc P).coeff u).natDegree ≤
        (P.coeff (v + Finsupp.single i.castSucc 1)).natDegree := by
      rw [hcoeff]
      calc (Polynomial.C ((i.val + 1 : ℕ) : Geom) *
            (P.coeff (v + Finsupp.single i.castSucc 1) * ((v i.castSucc + 1 : ℕ) : Polynomial Geom))).natDegree
          ≤ (Polynomial.C ((i.val + 1 : ℕ) : Geom)).natDegree +
            ((P.coeff (v + Finsupp.single i.castSucc 1)).natDegree +
              (((v i.castSucc + 1 : ℕ) : Polynomial Geom)).natDegree) :=
            Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left Polynomial.natDegree_mul_le _)
        _ ≤ 0 + ((P.coeff (v + Finsupp.single i.castSucc 1)).natDegree + 0) := by
            gcongr
            · rw [Polynomial.natDegree_C]
            · rw [← Polynomial.C_eq_natCast]; rw [Polynomial.natDegree_C]
        _ = _ := by omega
    have hsum : u.sum (fun j a => (133671 - j.val) * a) ≤
        (v + Finsupp.single i.castSucc 1).sum (fun j a => (133671 - j.val) * a) := by
      rw [← hv_add, Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _),
        Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      have hi : i.val < 3 := i.isLt
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    exact (Nat.add_le_add hdeg hsum).trans hle
  have hadd_tw {A B : Row 4} (hA : K1_13.TrueWeightLE A D) (hB : K1_13.TrueWeightLE B D) :
      K1_13.TrueWeightLE (A + B) D := fun u hu => by
    have hd : ((A + B).coeff u).natDegree ≤ max (A.coeff u).natDegree (B.coeff u).natDegree := by
      rw [MvPolynomial.coeff_add]; exact Polynomial.natDegree_add_le _ _
    rcases Finset.mem_union.mp (MvPolynomial.support_add hu) with h1 | h2
    · by_cases h2' : u ∈ B.support
      · have := hA u h1; have := hB u h2'; omega
      · rw [MvPolynomial.notMem_support_iff.mp h2', Polynomial.natDegree_zero] at hd
        have := hA u h1; omega
    · by_cases h1' : u ∈ A.support
      · have := hA u h1'; have := hB u h2; omega
      · rw [MvPolynomial.notMem_support_iff.mp h1', Polynomial.natDegree_zero] at hd
        have := hB u h2; omega
  have hsum_tw : K1_13.TrueWeightLE (∑ i : Fin 3, MvPolynomial.C (Polynomial.C ((i.val + 1 : ℕ) : Geom)) *
      MvPolynomial.X i.succ * MvPolynomial.pderiv i.castSucc P) D := by
    rw [Fin.sum_univ_three]
    exact hadd_tw (hadd_tw (hterm 0) (hterm 1)) (hterm 2)
  exact hadd_tw hCD hsum_tw
private theorem natCast_ne_zero_sym3 {F : Type} [Field F] [Algebra Geom F]
    {n : ℕ} (hn : 0 < n) (hp : n < K1.p) : (n : F) ≠ 0 := by
  intro h
  have hf := K1_13_6_3_2.factorial_ne_zero (algebraMap Geom F) hp
  cases n with
  | zero => omega
  | succ n => exact hf (by rw [Nat.factorial_succ, Nat.cast_mul, h, zero_mul])
private def horizontal_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) : Subsemiring (Polynomial F) where
  carrier := {P | ∀ n, D (P.coeff n) = P.derivative.coeff n}
  zero_mem' n := by simp
  one_mem' n := by
    rw [Polynomial.derivative_one, Polynomial.coeff_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  add_mem' {P Q} hP hQ n := by
    simp only [Polynomial.coeff_add, map_add, hP n, hQ n]
  mul_mem' {P Q} hP hQ n := by
    have hMul (a b : F) : D (a * b) = a * D b + D a * b := by
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b (D a)]
    change D ((P * Q).coeff n) = (P * Q).derivative.coeff n
    simp only [Polynomial.coeff_mul, map_sum, hMul, hP _, hQ _, Polynomial.derivative_mul,
      Polynomial.coeff_add, Finset.sum_add_distrib]
    abel
private theorem hasse_comm_sym3 {F : Type} [Field F] (i j : ℕ) (P : Polynomial F) :
    Polynomial.hasseDeriv i (Polynomial.hasseDeriv j P) =
      Polynomial.hasseDeriv j (Polynomial.hasseDeriv i P) := by
  have hi := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := F) i j) P
  have hj := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := F) j i) P
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hi hj
  rw [hi, hj, Nat.add_comm j i, Nat.choose_symm_add (a := i) (b := j)]
private theorem hasse_horizontal_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) {P : Polynomial F} (hP : P ∈ horizontal_sym3 D) (i : ℕ) :
    Polynomial.hasseDeriv i P ∈ horizontal_sym3 D := by
  intro n
  rw [← Polynomial.hasseDeriv_one', hasse_comm_sym3 1 i, Polynomial.hasseDeriv_one',
    Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff, D.leibniz, D.map_natCast,
    smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hP (n + i)]
private theorem shifted_coefficients_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) (x : F) (hx : D x = 1) (b : Polynomial Geom) :
    Polynomial.taylor x (b.map (algebraMap Geom F)) ∈ horizontal_sym3 D := by
  have hX : ((Polynomial.X : Polynomial F) + Polynomial.C x) ∈ horizontal_sym3 D := by
    intro n
    simp only [Polynomial.coeff_add, Polynomial.derivative_X_add_C, Polynomial.coeff_X,
      Polynomial.coeff_C, Polynomial.coeff_one]
    split_ifs <;> simp_all
  induction b using Polynomial.induction_on' with
  | add a b ha hb =>
    simpa only [Polynomial.map_add, map_add] using (horizontal_sym3 D).add_mem ha hb
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.taylor_monomial]
    refine (horizontal_sym3 D).mul_mem (fun j => ?_) ((horizontal_sym3 D).pow_mem hX n)
    simp only [Polynomial.coeff_C, Polynomial.derivative_C, Polynomial.coeff_zero]
    split_ifs <;> simp
private theorem divided_step_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) (y : F) (n : ℕ) (hn : n + 1 < K1.p) :
    D (K1_13_6_3_2.dividedIterate D y n) = K1_13_6_3_2.dividedIterate D y (n + 1) * ((n : F) + 1) := by
  have hf : (n.factorial : F) ≠ 0 :=
    K1_13_6_3_2.factorial_ne_zero (algebraMap Geom F) (Nat.lt_of_succ_lt hn)
  have hs : (n : F) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]; exact natCast_ne_zero_sym3 (Nat.succ_pos _) hn
  simp only [K1_13_6_3_2.dividedIterate]
  rw [D.leibniz_div_const _ _ (D.map_natCast _), smul_eq_mul, Function.iterate_succ_apply',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [hf, hs]
private theorem coeff_centered_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) {L : ℕ} (hL : 0 < L) (x y : F) (n : ℕ) :
    (Polynomial.taylor x (K1_13_6_3_2.fromTaylor (M := L) x (fun j => K1_13_6_3_2.dividedIterate D y j.val))).coeff n =
      if n < L then K1_13_6_3_2.dividedIterate D y n else 0 := by
  by_cases hn : n < L
  · rw [ite_eq_left hn, Polynomial.taylor_coeff]
    exact K1_13_6_3_2.fromTaylor_hasse x (fun j : Fin L => K1_13_6_3_2.dividedIterate D y j.val) ⟨n, hn⟩
  · rw [ite_eq_right hn]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [Polynomial.natDegree_taylor]
    exact (K1_13_6_3_2.fromTaylor_degree _ _ hL).trans_le (Nat.le_of_not_lt hn)
private theorem centered_horizontal_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) {L : ℕ} (hL : 0 < L) (hp : L < K1.p) (x y : F)
    (hcut : ((D : F → F)^[L]) y = 0) :
    Polynomial.taylor x (K1_13_6_3_2.fromTaylor (M := L) x (fun j => K1_13_6_3_2.dividedIterate D y j.val)) ∈
      horizontal_sym3 D := by
  intro n
  rw [Polynomial.coeff_derivative, coeff_centered_sym3 D hL, coeff_centered_sym3 D hL]
  by_cases hnext : n + 1 < L
  · rw [ite_eq_left hnext, ite_eq_left (show n < L by omega)]
    exact divided_step_sym3 D y n (hnext.trans hp)
  · rw [ite_eq_right hnext, zero_mul]
    by_cases hn : n < L
    · have he : n + 1 = L := by omega
      have hz : K1_13_6_3_2.dividedIterate D y L = 0 := by
        rw [K1_13_6_3_2.dividedIterate, hcut, zero_div]
      rw [ite_eq_left hn, divided_step_sym3 D y n (by rwa [he]), he, hz, zero_mul]
    · rw [ite_eq_right hn, map_zero]
private theorem trajectory_horizontal_sym3 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) (x : F) (hx : D x = 1) (H : Row 4) (U : Polynomial F)
    (hU : Polynomial.taylor x U ∈ horizontal_sym3 D) :
    Polynomial.taylor x (K1_13_6_3.trajectory (algebraMap Geom F) H U) ∈ horizontal_sym3 D := by
  let t := (Polynomial.taylorAlgHom x).toRingHom
  let g := t.comp (Polynomial.mapRingHom (algebraMap Geom F))
  let a : Fin 4 → Polynomial F := fun i => Polynomial.hasseDeriv i.val (Polynomial.taylor x U)
  have ha (i : Fin 4) : t (Polynomial.hasseDeriv i.val U) = a i :=
    (Polynomial.hasseDeriv_taylor U x i.val).symm
  have ht : t (K1_13_6_3.trajectory (algebraMap Geom F) H U) = MvPolynomial.eval₂ g a H := by
    rw [K1_13_6_3.trajectory, MvPolynomial.hom_eval₂]; simp only [ha]; rfl
  change t (K1_13_6_3.trajectory (algebraMap Geom F) H U) ∈ horizontal_sym3 D
  rw [ht]
  let g' : Polynomial Geom →+* horizontal_sym3 D := g.codRestrict _ (shifted_coefficients_sym3 D x hx)
  let a' : Fin 4 → horizontal_sym3 D := fun i => ⟨a i, hasse_horizontal_sym3 D hU i.val⟩
  let P : horizontal_sym3 D := MvPolynomial.eval₂ g' a' H
  have hm : (P : Polynomial F) = MvPolynomial.eval₂ g a H :=
    MvPolynomial.hom_eval₂ H g' (horizontal_sym3 D).subtype a'
  rw [← hm]; exact P.2
private theorem trajectory_degree_sym3 {F : Type} [Field F] [Algebra Geom F]
    (H : Row 4) {B : ℕ} (hH : K1_13.TrueWeightLE H B)
    {U : Polynomial F} (hU : U.natDegree ≤ 133671) :
    (K1_13_6_3.trajectory (algebraMap Geom F) H U).natDegree ≤ B := by
  classical
  rw [K1_13_6_3.trajectory, MvPolynomial.eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hprod : (∏ i ∈ m.support, Polynomial.hasseDeriv i.val U ^ m i).natDegree ≤
      m.sum (fun i e => (133671 - i.val) * e) := by
    unfold Finsupp.sum
    apply (Polynomial.natDegree_prod_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    change ((Polynomial.hasseDeriv i.val U) ^ m i).natDegree ≤ (133671 - i.val) * m i
    rw [Nat.mul_comm]
    exact Polynomial.natDegree_pow_le_of_le _ ((Polynomial.natDegree_hasseDeriv_le U i.val).trans
      (Nat.sub_le_sub_right hU _))
  exact (Polynomial.natDegree_mul_le_of_le Polynomial.natDegree_map_le hprod).trans (hH m hm)
private theorem X_pow_p_dvd_of_horizontal_coeff0 {F : Type} [Field F] [Algebra Geom F]
    (D : Derivation Geom F F) {H : Polynomial F} (hH : H ∈ horizontal_sym3 D)
    (h0 : H.coeff 0 = 0) : Polynomial.X ^ K1.p ∣ H := by
  rw [Polynomial.X_pow_dvd_iff]
  intro n hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    have he := hH n
    rw [Polynomial.coeff_derivative, ih (Nat.lt_of_succ_lt hn), map_zero] at he
    have hs : (n : F) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]; exact natCast_ne_zero_sym3 (Nat.succ_pos _) hn
    exact (mul_eq_zero.mp he.symm).resolve_right hs
private def toGenericHom_sing : Row 4 →+* GeoJets :=
  MvPolynomial.map K1_13_6.genericCoeffs
private theorem clearDenom_any_sing (f : GenJets) :
    ∃ (d : Polynomial Geom) (R : Row 4), d ≠ 0 ∧
      toGen R = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * f := by
  by_cases hf : f = 0
  · exact ⟨1, 0, one_ne_zero, by simp [hf]⟩
  · obtain ⟨R, d, _, hd0, hR⟩ := clearDenom_genJets f hf
    exact ⟨d, R, hd0, hR⟩
private theorem clearDenom_ideal_pow_sing {W : Ideal GeoJets} (n : ℕ) :
    ∀ f ∈ (W.comap genToGeo) ^ n,
      ∃ (d : Polynomial Geom) (R : Row 4), d ≠ 0 ∧
        toGen R = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField d) * f ∧
        R ∈ (W.comap toGenericHom_sing) ^ n := by
  induction n with
  | zero =>
    intro f _
    obtain ⟨d, R, hd0, hR⟩ := clearDenom_any_sing f
    exact ⟨d, R, hd0, hR, by rw [pow_zero]; exact (Ideal.one_eq_top (R := Row 4)).symm ▸ Submodule.mem_top⟩
  | succ n ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨da, Ra, hda, hRa, hRa_mem⟩ := ih a ha
      obtain ⟨db, Rb, hdb, hRb⟩ := clearDenom_any_sing b
      have hRb_mem : Rb ∈ W.comap toGenericHom_sing := by
        change toGeneric Rb ∈ W
        rw [← genToGeo_toGen, hRb, map_mul]
        exact W.mul_mem_left _ hb
      refine ⟨da * db, Ra * Rb, mul_ne_zero hda hdb, ?_, ?_⟩
      · rw [map_mul, hRa, hRb, map_mul, MvPolynomial.C_mul]; ring
      · rw [pow_succ]; exact Ideal.mul_mem_mul hRa_mem hRb_mem
    · obtain ⟨dx, Rx, hdx, hRx, hRx_mem⟩ := hx
      obtain ⟨dy, Ry, hdy, hRy, hRy_mem⟩ := hy
      refine ⟨dx * dy, MvPolynomial.C dy * Rx + MvPolynomial.C dx * Ry, mul_ne_zero hdx hdy, ?_, ?_⟩
      · simp only [map_add, map_mul, toGen, MvPolynomial.map_C]
        change MvPolynomial.C (algebraMap (Polynomial Geom) GenericField dy) * toGen Rx +
            MvPolynomial.C (algebraMap (Polynomial Geom) GenericField dx) * toGen Ry = _
        rw [hRx, hRy]; ring
      · exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hRx_mem) (Ideal.mul_mem_left _ _ hRy_mem)
private theorem dvd_of_X_pow_dvd_mul_coeff0_ne {F : Type} [Field F]
    {a : Polynomial F} (ha0 : a.coeff 0 ≠ 0) :
    ∀ (k : ℕ) (b : Polynomial F), Polynomial.X ^ k ∣ a * b → Polynomial.X ^ k ∣ b := by
  intro k
  induction k with
  | zero => intro _ _; exact one_dvd _
  | succ k ih =>
    intro b h
    have hX_not : ¬ Polynomial.X ∣ a := fun ⟨q, hq⟩ => ha0 (by rw [hq, Polynomial.coeff_X_mul_zero])
    have hX_dvd_ab : Polynomial.X ∣ a * b := (dvd_pow_self Polynomial.X (Nat.succ_ne_zero k)).trans h
    have hX_dvd_b : Polynomial.X ∣ b := (Polynomial.prime_X.dvd_mul.mp hX_dvd_ab).resolve_left hX_not
    obtain ⟨b', rfl⟩ := hX_dvd_b
    rw [pow_succ', show a * (Polynomial.X * b') = Polynomial.X * (a * b') by ring] at h
    have h' : Polynomial.X ^ k ∣ a * b' := (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp h
    rw [pow_succ']
    exact mul_dvd_mul_left Polynomial.X (ih b' h')
private def universalPolynomial_sing : Polynomial K1_13_6_3.CoeffRing :=
  ∑ j : Fin K1_13.taylorLength, Polynomial.monomial j.val (MvPolynomial.X j)
private def universalTrajectory_sing (R : Row 4) : Polynomial K1_13_6_3.CoeffRing :=
  MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.hasseDeriv i.val universalPolynomial_sing) R
private def coeffEval_sing {F : Type*} [Field F] (k : Geom →+* F) (U : Polynomial F) :
    K1_13_6_3.CoeffRing →+* F :=
  MvPolynomial.eval₂Hom k (fun j => U.coeff j.val)
private theorem map_universalPolynomial_sing {F : Type*} [Field F]
    (k : Geom →+* F) {U : Polynomial F} (hd : U.natDegree < K1_13.taylorLength) :
    universalPolynomial_sing.map (coeffEval_sing k U) = U := by
  rw [← Polynomial.coe_mapRingHom]
  simp only [universalPolynomial_sing, map_sum, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
    coeffEval_sing, MvPolynomial.eval₂Hom_X']
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => Polynomial.monomial n (U.coeff n))]
  exact (U.as_sum_range' _ hd).symm
private theorem map_universalTrajectory_sing {F : Type*} [Field F]
    (k : Geom →+* F) {U : Polynomial F} (hd : U.natDegree < K1_13.taylorLength) (R : Row 4) :
    (universalTrajectory_sing R).map (coeffEval_sing k U) = K1_13_6_3.trajectory k R U := by
  rw [← Polynomial.coe_mapRingHom, universalTrajectory_sing, MvPolynomial.hom_eval₂, K1_13_6_3.trajectory]
  refine congrArg₂ (fun f g => MvPolynomial.eval₂ f g R) ?_ ?_
  · rw [Polynomial.mapRingHom_comp]; congr 1; ext a; simp [coeffEval_sing]
  · funext i
    rw [Polynomial.coe_mapRingHom, ← Polynomial.hasseDeriv_map, map_universalPolynomial_sing k hd]
private def evaluateFresh_sing : Polynomial K1_13_6_3.CoeffRing →+* K1_13_6_3.FreshCoeffRing :=
  Polynomial.eval₂RingHom (MvPolynomial.map K1_13_6_3.geomConstants) (MvPolynomial.C K1_13_6_3.genericArgument)
private theorem evaluateFresh_sing_hasse (i : ℕ) :
    evaluateFresh_sing (Polynomial.hasseDeriv i universalPolynomial_sing) =
      K1_13_6_3.jetLinear K1_13_6_3.genericArgument i := by
  classical
  simp only [universalPolynomial_sing, map_sum, K1_13_6_3.jetLinear]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.hasseDeriv_monomial]
  simp only [evaluateFresh_sing, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    map_mul, map_natCast, MvPolynomial.map_X, map_pow]
  ac_rfl
private theorem evaluateFresh_sing_trajectory (R : Row 4) :
    evaluateFresh_sing (universalTrajectory_sing R) = K1_13_6_3.freshJetMap (toGeneric R) := by
  change (evaluateFresh_sing.comp
      (MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
        (fun i : Fin 4 => Polynomial.hasseDeriv i.val universalPolynomial_sing))) R =
    (K1_13_6_3.freshJetMap.comp (MvPolynomial.map K1_13_6.genericCoeffs)) R
  apply RingHom.congr_fun
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, K1_13_6_3.freshJetMap]
    change Polynomial.eval₂ (MvPolynomial.map K1_13_6_3.geomConstants) (MvPolynomial.C K1_13_6_3.genericArgument)
        (a.map MvPolynomial.C) = MvPolynomial.C (K1_13_6.genericCoeffs a)
    have hm : (MvPolynomial.map K1_13_6_3.geomConstants).comp (MvPolynomial.C : Geom →+* K1_13_6_3.CoeffRing) =
        (MvPolynomial.C : GeoField →+* K1_13_6_3.FreshCoeffRing).comp K1_13_6_3.geomConstants := by
      apply RingHom.ext; simp
    rw [Polynomial.eval₂_map, hm, ← Polynomial.hom_eval₂]
    have hx : Polynomial.eval₂RingHom K1_13_6_3.geomConstants K1_13_6_3.genericArgument = K1_13_6.genericCoeffs := by
      apply Polynomial.ringHom_ext
      · intro b; exact Polynomial.eval₂_C _ _
      · exact Polynomial.eval₂_X _ _
    change MvPolynomial.C ((Polynomial.eval₂RingHom K1_13_6_3.geomConstants K1_13_6_3.genericArgument) a) = _
    rw [hx]
  · intro i
    simpa only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X,
      K1_13_6_3.freshJetMap] using evaluateFresh_sing_hasse i.val
private theorem fresh_mem_of_trajectory_zero_sing {F : Type*} [Field F] (k : Geom →+* F)
    {U : Polynomial F} (hd : U.natDegree < K1_13.taylorLength) (R : Row 4)
    (hR : K1_13_6_3.trajectory k R U = 0) :
    toGeneric R ∈ K1_13_6_3.freshImage (K1_13_6_3.coefficientKernel k U) := by
  change K1_13_6_3.freshJetMap (toGeneric R) ∈ K1_13_6_3.extendIdeal (K1_13_6_3.coefficientKernel k U)
  rw [← evaluateFresh_sing_trajectory]
  let T := universalTrajectory_sing R
  have hz : T.map (coeffEval_sing k U) = 0 := (map_universalTrajectory_sing k hd R).trans hR
  have hc (n : ℕ) : T.coeff n ∈ K1_13_6_3.coefficientKernel k U := by
    change coeffEval_sing k U (T.coeff n) = 0
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
      congrArg (fun V : Polynomial F => V.coeff n) hz
  change evaluateFresh_sing T ∈ _
  rw [congrArg evaluateFresh_sing T.as_sum_range, map_sum]
  apply Ideal.sum_mem; intro n _
  rw [evaluateFresh_sing, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc n))
private theorem fresh_le_source_sing {P : K1_13_6_3.JetIdeal} [P.IsPrime]
    {U : Polynomial (K1_13_6_3.JetField P)}
    (hdeg : U.natDegree < K1_13.taylorLength)
    (hjet : ∀ i : Fin 4,
      (Polynomial.hasseDeriv i.val U).eval
        (K1_13_6_3.onComponent P (MvPolynomial.C K1_13_6_3.genericArgument)) =
        K1_13_6_3.onComponent P (MvPolynomial.X i)) :
    K1_13_6_3.freshImage (K1_13_6_3.coefficientKernel (K1_13_6_3.componentConstants P) U) ≤ P := by
  let oldCoeffs : GeoField →+* K1_13_6_3.JetField P := (K1_13_6_3.onComponent P).comp MvPolynomial.C
  let oldEval : K1_13_6_3.FreshCoeffRing →+* K1_13_6_3.JetField P :=
    MvPolynomial.eval₂Hom oldCoeffs (fun j => U.coeff j.val)
  have hmap : oldEval.comp (MvPolynomial.map K1_13_6_3.geomConstants) =
      coeffEval_sing (K1_13_6_3.componentConstants P) U := by
    ext a <;> simp [oldEval, oldCoeffs, coeffEval_sing, K1_13_6_3.componentConstants]
  have hkill : K1_13_6_3.extendIdeal (K1_13_6_3.coefficientKernel (K1_13_6_3.componentConstants P) U) ≤
      RingHom.ker oldEval := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha; exact (DFunLike.congr_fun hmap a).trans ha
  have holdJL (i : ℕ) : oldEval (K1_13_6_3.jetLinear K1_13_6_3.genericArgument i) =
      (Polynomial.hasseDeriv i U).eval (oldCoeffs K1_13_6_3.genericArgument) := by
    have hsum : U = ∑ j : Fin K1_13.taylorLength, Polynomial.monomial j.val (U.coeff j.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => Polynomial.monomial n (U.coeff n))]
      exact U.as_sum_range' _ hdeg
    rw [congrArg (fun V => (Polynomial.hasseDeriv i V).eval (oldCoeffs K1_13_6_3.genericArgument)) hsum]
    simp only [K1_13_6_3.jetLinear, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, map_mul, oldEval,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_natCast, map_pow]
    ring
  have hcomp : oldEval.comp K1_13_6_3.freshJetMap = K1_13_6_3.onComponent P := by
    ext a
    · simp [oldEval, K1_13_6_3.freshJetMap, oldCoeffs]
    · rw [RingHom.comp_apply, K1_13_6_3.freshJetMap, MvPolynomial.eval₂Hom_X', holdJL]
      exact hjet a
  intro a ha
  have hz : K1_13_6_3.onComponent P a = 0 := (DFunLike.congr_fun hcomp a).symm.trans (hkill ha)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsFractionRing.injective (GeoJets ⧸ P) (K1_13_6_3.JetField P)
  exact hz.trans (map_zero _).symm
def LocalCube79 (P : Ideal GeoJets) (g q : Row 4) : Prop :=
  ∃ d b : GenJets, d ∉ P.comap genToGeo ∧
    d * toGen q - b * toGen g ∈ (P.comap genToGeo) ^ 3
private theorem clear_cube79 {P : Ideal GeoJets} (hp : P.IsPrime)
    {g q : Row 4} (h : LocalCube79 P g q) :
    ∃ D B : Row 4, toGeneric D ∉ P ∧ toGen (D*q - B*g) ∈ (P.comap genToGeo) ^ 3 := by
  obtain ⟨d, b, hd, hpow⟩ := h
  obtain ⟨x, Xd, hx, hd'⟩ := clearDenom_any_sing d
  obtain ⟨y, Yb, hy, hb'⟩ := clearDenom_any_sing b
  let c (v : Polynomial Geom) : GenJets :=
    MvPolynomial.C (algebraMap (Polynomial Geom) GenericField v)
  have hc (v : Polynomial Geom) : toGen (MvPolynomial.C v) = c v :=
    by simp only [toGen, c, MvPolynomial.map_C]
  have hu (v : Polynomial Geom) (hv : v ≠ 0) : IsUnit (c v) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
      (IsFractionRing.injective (Polynomial Geom) GenericField)).mpr hv)).map MvPolynomial.C
  refine ⟨MvPolynomial.C y * Xd, MvPolynomial.C x * Yb, ?_, ?_⟩
  · rw [← genToGeo_toGen, map_mul, hc, hd', ← mul_assoc, map_mul]
    intro hm
    exact hd ((hp.mem_or_mem hm).resolve_left (fun he =>
      hp.ne_top (P.eq_top_of_isUnit_mem he (((hu y hy).mul (hu x hx)).map genToGeo))))
  · simp only [map_sub, map_mul, hc, hd', hb']
    change c y * (c x * d) * toGen q - c x * (c y * b) * toGen g ∈ _
    rw [show c y * (c x * d) * toGen q - c x * (c y * b) * toGen g =
      (c y * c x) * (d * toGen q - b * toGen g) by ring]
    exact Ideal.mul_mem_left _ _ hpow
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 200000 in
theorem integrate_local_cube79 {F : Row 4} {P : K1_13_6_3.JetIdeal} (hp : P.IsPrime)
    {q_a q_b H : Row 4}
    (hqa_tw : K1_13.TrueWeightLE q_a 2130706432)
    (hqb_tw : K1_13.TrueWeightLE q_b 2130706432 ∨
      (K1_13.TrueWeightLE q_b 5000000000 ∧ LocalCube79 P q_a q_b))
    (hH_tw : K1_13.TrueWeightLE H 2130706432)
    (hqaP : toGeneric q_a ∈ P) (hqbP : toGeneric q_b ∈ P)
    (hHP : toGeneric H ∈ P) (hsepH_P : toGeneric (separant H) ∉ P)
    (hFP : toGeneric F ∈ P) (hsepP : toGeneric (separant F) ∉ P)
    (hmemP : toGeneric (K1_13_6.membershipTest F) ∈ P) (hinvP : Invariant F P) :
    ∃ A : K1_13_6_3.CoeffIdeal,
      A.IsPrime ∧ (K1_13_6_3.extendIdeal A).IsPrime ∧ K1_13_6_3.FreshBirational A ∧
      K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A ∧
      intersectionIdeal q_a q_b ≤ K1_13_6_3.freshImage A ∧ K1_13_6_3.freshImage A ≤ P ∧
      toGeneric H ∈ K1_13_6_3.freshImage A ∧ toGeneric (separant H) ∉ K1_13_6_3.freshImage A ∧
      ∀ S : Polynomial Geom, S.natDegree < K1_13.taylorLength → P ≤ markIdeal S →
        atJet (separant F) S ≠ 0 → K1_13_6_3.coeffPoint S ∈ MvPolynomial.zeroLocus Geom A := by
    let _ : P.IsPrime := hp
    let e := K1_13_6_3_2.rowAt P
    let x := K1_13_6_3_2.abscissa e
    let y := K1_13_6_3_2.jetCoordinate e 0
    let k := K1_13_6_3_2.toComponent P
    obtain ⟨D, hx, hshift, haction⟩ := K1_13_6_3_2_1.proof F P hp hFP hsepP hinvP
    have hs : e (separant F) ≠ 0 := fun hz => hsepP ((K1_13_6_3_2.rowAt_eq_zero P _).mp hz)
    have hM : ((D : K1_13_6_3_2.ContractedField P → K1_13_6_3_2.ContractedField P)^[K1_13.taylorLength]) y = 0 := by
      have hz := (K1_13_6_3_2.rowAt_eq_zero P (K1_13_6.membershipTest F)).mpr hmemP
      change e (K1_13_6.jetNumerator F K1_13.taylorLength) = 0 at hz
      rw [K1_13_6_3_2.jetNumerator_eq_iterate e F D haction] at hz
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hs)
    have hcanon : K1_13_6_3_2.chartTaylor e F = K1_13_6_3_2.differentialTaylor D x y := by
      unfold K1_13_6_3_2.chartTaylor K1_13_6_3_2.differentialTaylor
      apply congrArg (K1_13_6_3_2.fromTaylor (M := K1_13.taylorLength) x)
      funext i; unfold K1_13_6_3_2.dividedIterate
      rw [K1_13_6_3_2.jetNumerator_eq_iterate e F D haction, mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]
    have hmap : (K1_13_6_3_2.differentialTaylor D x y).map k =
        K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F := by
      rw [← hcanon]; exact P0_9_6_3_1.chartTaylor_toComponent P F
    have hdeg : (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F).natDegree < K1_13.taylorLength := by
      rw [← hmap]; exact Polynomial.natDegree_map_le.trans_lt (K1_13_6_3_2.fromTaylor_degree _ _ (by decide))
    have hinitial (i : Fin 4) : K1_13_6_3_2.dividedIterate D y i.val = K1_13_6_3_2.jetCoordinate e i :=
      P0_9_6_3_1.initial_dividedIterate e D hshift i
    have hconstants : k.comp (algebraMap Geom (K1_13_6_3_2.ContractedField P)) = K1_13_6_3.componentConstants P :=
      RingHom.ext fun a => K1_13_6_3_2.toComponent_constantsAt P a
    let U0 := K1_13_6_3_2.differentialTaylor D x y
    have hU0_deg : U0.natDegree ≤ 133671 := by
      have hlt : U0.natDegree < K1_13.taylorLength :=
        K1_13_6_3_2.fromTaylor_degree x (fun j : Fin K1_13.taylorLength =>
          K1_13_6_3_2.dividedIterate D y j.val) (by decide)
      have htl : K1_13.taylorLength = 133672 := by decide
      omega
    have hU0_horiz : Polynomial.taylor x U0 ∈ horizontal_sym3 D :=
      centered_horizontal_sym3 D (by decide) (by decide) x y hM
    let φ : Row 4 →+* Polynomial (K1_13_6_3_2.ContractedField P) :=
      (Polynomial.taylorAlgHom x).toRingHom.comp
        (MvPolynomial.eval₂Hom (Polynomial.mapRingHom (algebraMap Geom (K1_13_6_3_2.ContractedField P)))
          (fun i : Fin 4 => Polynomial.hasseDeriv i.val U0))
    have hφ_eq (R : Row 4) : φ R = Polynomial.taylor x (K1_13_6_3.trajectory (algebraMap Geom _) R U0) := rfl
    have hφ_coeff0 (R : Row 4) : (φ R).coeff 0 = e R := by
      rw [hφ_eq, Polynomial.taylor_coeff_zero]
      have hjet0 (i : Fin 4) : (Polynomial.hasseDeriv i.val U0).eval x = K1_13_6_3_2.dividedIterate D y i.val :=
        K1_13_6_3_2.fromTaylor_hasse x (fun j : Fin K1_13.taylorLength => K1_13_6_3_2.dividedIterate D y j.val)
          (i.castLE (by decide : 4 ≤ K1_13.taylorLength))
      have hev : (K1_13_6_3.trajectory (algebraMap Geom (K1_13_6_3_2.ContractedField P)) R U0).eval x =
          MvPolynomial.eval₂ (Polynomial.aeval x).toRingHom (fun i => (Polynomial.hasseDeriv i.val U0).eval x) R := by
        change Polynomial.evalRingHom x (MvPolynomial.eval₂ _ _ R) = _
        have hc : (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (algebraMap Geom (K1_13_6_3_2.ContractedField P))) =
            (Polynomial.aeval x).toRingHom := by
          apply Polynomial.ringHom_ext
          · intro a; simp
          · simp
        rw [MvPolynomial.hom_eval₂, hc]; rfl
      rw [hev]
      simp only [hjet0, hinitial]
      exact P0_9_6_3_1.rowAt_eval P R
    have htraj_zero (R : Row 4) (hz : φ R = 0) :
        K1_13_6_3.trajectory (K1_13_6_3.componentConstants P) R
          (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F) = 0 := by
      have htraj0 : K1_13_6_3.trajectory (algebraMap Geom (K1_13_6_3_2.ContractedField P)) R U0 = 0 := by
        have hinv := congrArg (Polynomial.taylor (-x)) hz
        rw [hφ_eq, Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero, map_zero] at hinv
        exact hinv
      have hh := congrArg (fun V : Polynomial (K1_13_6_3_2.ContractedField P) => V.map k) htraj0
      rw [K1_13_6_3_2.map_trajectory, hconstants, hmap, Polynomial.map_zero] at hh
      exact hh
    have hlight (R : Row 4) (ht : K1_13.TrueWeightLE R 2130706432) (hr : toGeneric R ∈ P) :
        φ R = 0 := by
      have hdvd : Polynomial.X ^ K1.p ∣ φ R := by
        refine X_pow_p_dvd_of_horizontal_coeff0 D (trajectory_horizontal_sym3 D x hx R U0 hU0_horiz) ?_
        rw [hφ_coeff0]
        exact (K1_13_6_3_2.rowAt_eq_zero P R).mpr hr
      have hlt : (φ R).natDegree < K1.p := by
        rw [hφ_eq, Polynomial.natDegree_taylor]
        exact (trajectory_degree_sym3 R ht hU0_deg).trans_lt (by decide)
      by_contra hn
      have hle := Polynomial.natDegree_le_of_dvd hdvd hn
      rw [Polynomial.natDegree_X_pow] at hle
      exact hlt.not_ge hle
    have hφa := hlight q_a hqa_tw hqaP
    have hφb : φ q_b = 0 := by
      rcases hqb_tw with hqb2 | ⟨hqb5, hcub⟩
      · exact hlight q_b hqb2 hqbP
      obtain ⟨D', B', hD', hqb_pow3⟩ := clear_cube79 hp hcub
      let L := D' * q_b - B' * q_a
      obtain ⟨d, R_pow, hd0, hR_eq, hR_mem⟩ := clearDenom_ideal_pow_sing 3 (toGen L) hqb_pow3
      have hCd_eq : MvPolynomial.C d * L = R_pow := by
        apply MvPolynomial.map_injective (algebraMap (Polynomial Geom) GenericField)
          (IsFractionRing.injective (Polynomial Geom) GenericField)
        change toGen (MvPolynomial.C d * L) = toGen R_pow
        rw [hR_eq, map_mul]; simp only [toGen, MvPolynomial.map_C]
      have hle_comap : P.comap toGenericHom_sing ≤ (Ideal.span {Polynomial.X ^ K1.p}).comap φ := by
        intro A hA
        change φ A ∈ Ideal.span {Polynomial.X ^ K1.p}
        rw [Ideal.mem_span_singleton]
        refine X_pow_p_dvd_of_horizontal_coeff0 D (trajectory_horizontal_sym3 D x hx A U0 hU0_horiz) ?_
        rw [hφ_coeff0]
        exact (K1_13_6_3_2.rowAt_eq_zero P A).mpr hA
      have hpow_le : (P.comap toGenericHom_sing) ^ 3 ≤
          (Ideal.span {Polynomial.X ^ (3 * K1.p)}).comap φ := by
        have h1 := Ideal.pow_right_mono hle_comap 3
        refine h1.trans ?_
        intro A hA
        have h2 : φ A ∈ (Ideal.span {Polynomial.X ^ K1.p}) ^ 3 := by
          have hm : Ideal.map φ ((Ideal.comap φ (Ideal.span {Polynomial.X ^ K1.p})) ^ 3) ≤
              (Ideal.span {Polynomial.X ^ K1.p}) ^ 3 := by
            rw [Ideal.map_pow]; exact Ideal.pow_right_mono Ideal.map_comap_le 3
          exact hm (Ideal.mem_map_of_mem φ hA)
        rw [Ideal.span_singleton_pow, ← pow_mul, mul_comm] at h2
        exact h2
      have hdvd_prod : Polynomial.X ^ (3 * K1.p) ∣ φ (MvPolynomial.C d) * φ L := by
        rw [← map_mul, hCd_eq]
        exact Ideal.mem_span_singleton.mp (hpow_le hR_mem)
      have hCd_coeff0 : (φ (MvPolynomial.C d)).coeff 0 ≠ 0 := by
        rw [hφ_coeff0]
        intro hz
        have hmemP := (K1_13_6_3_2.rowAt_eq_zero P (MvPolynomial.C d)).mp hz
        have hcd_ne : K1_13_6.genericCoeffs d ≠ 0 := by
          have hinj : Function.Injective K1_13_6.genericCoeffs :=
            (algebraMap GenericField GeoField).injective.comp (IsFractionRing.injective (Polynomial Geom) GenericField)
          exact (map_ne_zero_iff _ hinj).mpr hd0
        have hu : IsUnit (toGeneric (MvPolynomial.C d)) := by
          unfold toGeneric; rw [MvPolynomial.map_C]
          exact (isUnit_iff_ne_zero.mpr hcd_ne).map MvPolynomial.C
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem P hmemP hu)
      have hdvd_L : Polynomial.X ^ (3 * K1.p) ∣ φ L :=
        dvd_of_X_pow_dvd_mul_coeff0_ne hCd_coeff0 (3 * K1.p) (φ L) hdvd_prod
      have hDcoeff : (φ D').coeff 0 ≠ 0 := by
        rw [hφ_coeff0]
        exact fun hz => hD' ((K1_13_6_3_2.rowAt_eq_zero P D').mp hz)
      have hdvd_qb : Polynomial.X ^ (3 * K1.p) ∣ φ q_b := by
        apply dvd_of_X_pow_dvd_mul_coeff0_ne hDcoeff
        simpa only [L, map_sub, map_mul, hφa, mul_zero, sub_zero] using hdvd_L
      have hqb_deg : (φ q_b).natDegree < 3 * K1.p := by
        rw [hφ_eq, Polynomial.natDegree_taylor]
        exact (trajectory_degree_sym3 q_b hqb5 hU0_deg).trans_lt (by decide)
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd_qb hne
      rw [Polynomial.natDegree_X_pow] at hle
      exact hqb_deg.not_ge hle
    have htraj_qa := htraj_zero q_a hφa
    have htraj_qb := htraj_zero q_b hφb
    have htraj_H := htraj_zero H (hlight H hH_tw hHP)
    have hjet (i : Fin 4) :
        (Polynomial.hasseDeriv i.val (K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F)).eval
          (K1_13_6_3.onComponent P (MvPolynomial.C K1_13_6_3.genericArgument)) =
          K1_13_6_3.onComponent P (MvPolynomial.X i) := by
      rw [← hmap]
      change (Polynomial.hasseDeriv i.val ((K1_13_6_3_2.differentialTaylor D x y).map k)).eval
        (K1_13_6_3.onComponent P (MvPolynomial.C K1_13_6_3.genericArgument)) = _
      rw [Polynomial.hasseDeriv_map, ← K1_13_6_3_2.toComponent_abscissa P]
      change ((Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).map k).eval (k x) = _
      rw [Polynomial.eval_map_apply]
      have hT := K1_13_6_3_2.fromTaylor_hasse x
        (fun j : Fin K1_13.taylorLength => K1_13_6_3_2.dividedIterate D y j.val)
        (i.castLE (by decide : 4 ≤ K1_13.taylorLength))
      change (Polynomial.hasseDeriv i.val (K1_13_6_3_2.differentialTaylor D x y)).eval x =
        K1_13_6_3_2.dividedIterate D y i.val at hT
      rw [hT, hinitial]
      exact K1_13_6_3_2.toComponent_jetCoordinate P i
    let U := K1_13_6_3_2.chartTaylor (K1_13_6_3_2.componentRow P) F
    let A := K1_13_6_3.coefficientKernel (K1_13_6_3.componentConstants P) U
    have hspec := K1_13_6_3_2_3.proof F P hFP hsepP
    have hfresh_le : K1_13_6_3.freshImage A ≤ P := fresh_le_source_sing hdeg hjet
    have hqab_le : intersectionIdeal q_a q_b ≤ K1_13_6_3.freshImage A := by
      rw [intersectionIdeal, Ideal.span_le]
      rintro _ (hs | hs)
      · exact hs ▸ fresh_mem_of_trajectory_zero_sing _ hdeg _ htraj_qa
      · rcases hs with rfl; exact fresh_mem_of_trajectory_zero_sing _ hdeg _ htraj_qb
    have hHA : toGeneric H ∈ K1_13_6_3.freshImage A :=
      fresh_mem_of_trajectory_zero_sing _ hdeg _ htraj_H
    have hsepHA : toGeneric (separant H) ∉ K1_13_6_3.freshImage A :=
      fun hs => hsepH_P (hfresh_le hs)
    have hAprime : A.IsPrime := RingHom.ker_isPrime _
    obtain ⟨hAe, hAdim_ext, _⟩ := K1_13_6_3_3_1.proof A hAprime
    have hbir : K1_13_6_3.FreshBirational A :=
      P0_9_6_3.fresh_birational K1_13_6_3_3_2.proof hAprime hAe hHA hsepHA
    have hdim_eq : K1_13_6_3.dimension (K1_13_6_3.freshImage A) = K1_13_6_3.dimension A :=
      (P0_9_6_3.dim_fresh_of_recovery K1_13_6_3_3_2.proof hAprime hAe hHA hsepHA).trans hAdim_ext
    exact ⟨A, hAprime, hAe, hbir, hdim_eq, hqab_le, hfresh_le, hHA, hsepHA, hspec⟩
end
end Koala6978.Jet4.Subcase2bSing
end

#print axioms Koala6978.Jet4.Subcase2bSing.shape_lowerFlow_le
#print axioms Koala6978.Jet4.Subcase2bSing.integrate_local_cube79
