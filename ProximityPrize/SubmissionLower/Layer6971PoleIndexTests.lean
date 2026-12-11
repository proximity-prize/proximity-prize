import ProximityPrize.SubmissionLower.Fast050

set_option Elab.async true
-- merged module: Layer6971PoleIndex
section
set_option Elab.async true
namespace Koala6971.PoleIndex
open K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open scoped Polynomial Pointwise
noncomputable section
set_option maxHeartbeats 2000000
private def scale {R : Type*} [CommRing R] (t : R) (n : ℕ) : K1_13_4_2_3_1.Jets R →+* K1_13_4_2_3_1.Jets R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.C (t ^ (n - i.val)) * MvPolynomial.X i)
private theorem scale_coeff {R : Type*} [CommRing R] (t : R) (n : ℕ) (G : K1_13_4_2_3_1.Jets R)
    (e : Exp) :
    (scale t n G).coeff e = t ^ ((n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2) * G.coeff e := by
  classical
  let k (d : Exp) := (n - 0) * d 0 + (n - 1) * d 1 + (n - 2) * d 2
  change (scale t n G).coeff e = t ^ k e * G.coeff e
  induction G using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ, mul_add]
  | monomial d r =>
      have hmono : (∏ i : Fin 3, MvPolynomial.X i ^ d i) = (MvPolynomial.monomial d 1 : K1_13_4_2_3_1.Jets R) := by
        rw [← Finsupp.prod_fintype d _ (by simp)]
        exact (MvPolynomial.monic_monomial_eq d).symm
      rw [scale, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype d _ (by simp)]
      simp_rw [mul_pow, ← map_pow, ← pow_mul]
      rw [Finset.prod_mul_distrib, hmono, ← map_prod, Finset.prod_pow_eq_pow_sum,
        Fin.sum_univ_three, ← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul]
      simp only [MvPolynomial.coeff_monomial]
      split
      · rename_i hd
        subst d
        simp [k, mul_comm]
      · simp
private theorem scale_canonical {R : Type*} [CommRing R] (t : R) (G : K1_13_4_2_3_1.Jets R) :
    scale t 2 (canonical t G) = canonical 1 (scale t 3 G) := by
  have h : (scale t 2).comp (canonical t) = (canonical 1).comp (scale t 3) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [scale]
    · intro i
      fin_cases i <;> simp [canonicalJet, scale, pow_succ] <;> ring
  exact DFunLike.congr_fun h G
private theorem canonical_one_dvd_iff {R : Type*} [CommRing R] (r : R) (G : K1_13_4_2_3_1.Jets R) :
    MvPolynomial.C r ∣ canonical 1 G ↔ MvPolynomial.C r ∣ G := by
  let inv : K1_13_4_2_3_1.Jets R →+* K1_13_4_2_3_1.Jets R := MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.X 0,
      MvPolynomial.X 2 - MvPolynomial.X 1 + MvPolynomial.X 0]
  have hi : inv.comp (canonical 1) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [inv]
    · intro i
      fin_cases i <;> simp [canonicalJet, inv]
  constructor
  · intro h
    have hh := map_dvd inv h
    have hleft : inv (canonical 1 G) = G := DFunLike.congr_fun hi G
    have hC : inv (MvPolynomial.C r) = MvPolynomial.C r := MvPolynomial.eval₂Hom_C _ _ _
    rwa [hleft, hC] at hh
  · intro h
    simpa only [canonical_C] using map_dvd (canonical (1 : R)) h

/-- A homogeneous input needs only the raw low coefficients at each actual
exponent and those transformed high coefficients below the required order. -/
theorem weighted_probes {R : Type*} [CommRing R] (q T : ℕ) (G : Jets (Polynomial R))
    (hg : ∀ e ∈ G.support, grade e = q)
    (hp : ∀ e i, i < max (weight e) (T-q) → probe q e i G = 0) :
    MvPolynomial.C ((Polynomial.X : Polynomial R)^T) ∣ canonical Polynomial.X G := by
  let A := canonical (Polynomial.X : Polynomial R) G
  have hA : ∀ e ∈ A.support, grade e = q := by
    intro e he
    obtain ⟨d,hd,hgd,_⟩ := canonical_support _ _ he
    exact hgd.trans (hg d hd)
  let Low := ∀ e i, i < weight e → (G.coeff e).coeff i = 0
  have scale_low (n m : ℕ) (P : K1_13_4_2_3_1.Jets (Polynomial R)) (hP : ∀ e ∈ P.support, grade e = q) (hn : 2 ≤ n) :
      MvPolynomial.C ((Polynomial.X : (Polynomial R)) ^ (n * q + m)) ∣ scale Polynomial.X n P ↔
        ∀ e i, i < m + weight e → (P.coeff e).coeff i = 0 := by
    simp only [MvPolynomial.C_dvd_iff_dvd_coeff, Polynomial.X_pow_dvd_iff, scale_coeff,
      Polynomial.coeff_X_pow_mul']
    have hshift (e : Exp) (he : e ∈ P.support) :
        (n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2 + weight e = n * q := by
      rw [← hP e he]
      simp only [grade, weight, Nat.sub_zero]
      have h₁ : n - 1 + 1 = n := by omega
      have h₂ : n - 2 + 2 = n := by omega
      have hm₁ := congrArg (fun x => x * e 1) h₁
      have hm₂ := congrArg (fun x => x * e 2) h₂
      simp only [Nat.add_mul, Nat.one_mul] at hm₁ hm₂
      simp only [Nat.mul_add]
      omega
    constructor
    · intro h e i hi
      by_cases he : e ∈ P.support
      · let s := (n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2
        have hs : s + weight e = n * q := hshift e he
        have hz := h e (s + i) (by omega)
        change (if s ≤ s + i then (P.coeff e).coeff (s + i - s) else 0) = 0 at hz
        simpa only [ite_eq_left (by omega : s ≤ s + i), show s + i - s = i by omega] using hz
      · simp [MvPolynomial.notMem_support_iff.mp he]
    · intro h e i hi
      by_cases he : e ∈ P.support
      · split
        · exact h e _ (by have := hshift e he; omega)
        · rfl
      · simp [MvPolynomial.notMem_support_iff.mp he]
  have hl : (∀ e i, i < q + weight e → (A.coeff e).coeff i = 0) ↔ Low := by
    have hs : MvPolynomial.C ((Polynomial.X : (Polynomial R)) ^ (3 * q + 0)) ∣ scale Polynomial.X 3 G
        ↔ Low := by
      simpa [Low] using scale_low 3 0 G hg (by decide)
    rw [← scale_low 2 q A hA (by decide), ← hs]
    rw [show 2 * q + q = 3 * q + 0 by omega]
    change MvPolynomial.C ((Polynomial.X : (Polynomial R)) ^ (3 * q + 0)) ∣
      scale Polynomial.X 2 (canonical Polynomial.X G) ↔ _
    rw [scale_canonical, canonical_one_dvd_iff]

  have hlow : Low := by
    intro e i hi
    simpa only [probe,ite_eq_left hi] using hp e i (hi.trans_le (le_max_left _ _))
  rw [MvPolynomial.C_dvd_iff_dvd_coeff]
  simp only [Polynomial.X_pow_dvd_iff]
  intro e i hi
  change (A.coeff e).coeff i = 0
  by_cases hw : i < q + weight e
  · exact hl.mpr hlow e i hw
  · have hj : weight e ≤ i-q := by omega
    have heq : q+(i-q) = i := by omega
    have h := hp e (i-q) (lt_of_lt_of_le (by omega : i-q < T-q) (le_max_right _ _))
    simpa only [probe,ite_eq_right (not_lt.mpr hj),heq,A] using h
end
end Koala6971.PoleIndex
#print axioms Koala6971.PoleIndex.weighted_probes

end

-- merged module: Layer6971PoleIndexTests
section
set_option Elab.async true
set_option autoImplicit true
section
namespace K1_13_4_2_3_1
open K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
noncomputable section
private theorem slot_grade (a : Shape) (q : ℕ) (s : Slot a q) :
    grade (exponent a q s) = q := by
  have h₂ := s.1.isLt
  have h₁ := s.2.isLt
  simp only [Nat.lt_succ_iff, le_min_iff] at h₂ h₁
  simp [grade, exponent]
  omega
private theorem slot_of_exp (a : Shape) (q : ℕ) (e : Exp) (h : grade e = q)
    (hw : weight e ≤ a.j) (ht : e 2 ≤ a.t) : ∃ s : Slot a q, exponent a q s = e := by
  unfold grade at h
  unfold weight at hw
  let e₂ : Fin (min q (min a.t (a.j / 2)) + 1) := ⟨e 2, by
    apply Nat.lt_succ_of_le
    simp only [le_min_iff]
    omega⟩
  let e₁ : Fin (min (q - e₂.val) (a.j - 2 * e₂.val) + 1) := ⟨e 1, by
    apply Nat.lt_succ_of_le
    simp only [le_min_iff, e₂]
    omega⟩
  refine ⟨⟨e₂, e₁⟩, ?_⟩
  ext i
  fin_cases i <;> simp [exponent, e₂, e₁]
  omega
private theorem exponent_injective (a : Shape) (q : ℕ) :
    Function.Injective (exponent a q) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hi := DFunLike.congr_fun h 2
  have hj := DFunLike.congr_fun h 1
  simp [exponent] at hi hj
  have he : i = i' := Fin.ext hi
  subst i'
  exact congrArg (Sigma.mk i) (Fin.ext hj)
private def testEquiv (a : Shape) (q : ℕ) :
    Test a q ≃ (Fin (a.b + a.j - q) × Slot a q) := by
  apply (Fintype.equivFinOfCardEq ?_).symm
  simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, gradeCount]
  rw [Fin.sum_univ_eq_sum_range (fun e : ℕ => min (q - e) (a.j - 2 * e) + 1)]
private abbrev part {R : Type*} [CommRing R] (q : ℕ) :
    K1_13_4_2_3_1.Jets R →ₗ[R] K1_13_4_2_3_1.Jets R :=
  MvPolynomial.homogeneousComponent q
private theorem coeff_part {R : Type*} [CommRing R] (q : ℕ) (G : K1_13_4_2_3_1.Jets R) (e : Exp) :
    (part q G).coeff e = if grade e = q then G.coeff e else 0 := by
  rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_eq_sum, Fin.sum_univ_three]
  simp [grade, Nat.add_assoc]
private theorem part_canonical {R : Type*} [CommRing R] (t : R) (q : ℕ) (G : K1_13_4_2_3_1.Jets R) :
    part q (canonical t G) = canonical t (part q G) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial d r =>
      have hmono (P : K1_13_4_2_3_1.Jets R) (hP : ∀ e ∈ P.support, grade e = grade d) :
          part q P = if grade d = q then P else 0 := by
        apply MvPolynomial.ext
        intro e
        rw [coeff_part]
        by_cases he : e ∈ P.support
        · rw [hP e he]
          split <;> simp_all
        · split_ifs <;> simp [MvPolynomial.notMem_support_iff.mp he]
      have hd (e : Exp) (he : e ∈ (MvPolynomial.monomial d r).support) : grade e = grade d :=
        congrArg grade (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he))
      rw [hmono _ hd, hmono]
      · split <;> simp
      · intro e he
        obtain ⟨f, hf, h, _⟩ := canonical_support _ _ he
        exact h.trans (hd _ hf)
private theorem part_cap {a : Shape} {R : Type*} [CommRing R] {q : ℕ} {G : K1_13_4_2_3_1.Jets R}
    (hG : ∀ e ∈ G.support, admissible a e) {e : Exp} (he : e ∈ (part q G).support) :
    grade e = q ∧ weight e ≤ a.j ∧ e 2 ≤ a.t := by
  rw [MvPolynomial.mem_support_iff, coeff_part] at he
  split at he
  next h => exact ⟨h, (hG _ (MvPolynomial.mem_support_iff.mpr he)).2⟩
  next => contradiction
private def term {R : Type*} [CommRing R] (a : Shape) (q : ℕ) (c : JetCoeff a q) : K1_13_4_2_3_1.Jets (Polynomial R) :=
  MvPolynomial.monomial (exponent a q c.2) (Polynomial.X ^ c.1.val)
private def trunc {R : Type*} [CommRing R] (a : Shape) (q : ℕ) (G : K1_13_4_2_3_1.Jets (Polynomial R)) : K1_13_4_2_3_1.Jets (Polynomial R) :=
  ∑ c : JetCoeff a q, MvPolynomial.C (Polynomial.C ((G.coeff (exponent a q c.2)).coeff c.1.val)) *
    term a q c
private theorem coeff_trunc {R : Type*} [CommRing R] {a : Shape} {q : ℕ} (G : K1_13_4_2_3_1.Jets (Polynomial R))
    (e : Exp) (n : ℕ) (hn : n < a.b + a.j)
    (hG : G.coeff e ≠ 0 → ∃ s : Slot a q, exponent a q s = e) :
    ((trunc a q G).coeff e).coeff n = (G.coeff e).coeff n := by
  classical
  simp only [trunc, term, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  by_cases he : ∃ s : Slot a q, exponent a q s = e
  · obtain ⟨s, rfl⟩ := he
    rw [Finset.sum_eq_single (⟨⟨n, hn⟩, s⟩ : JetCoeff a q)]
    · simp
    · rintro ⟨k, f⟩ _ hne
      by_cases hf : f = s
      · subst f
        have hk : n ≠ k.val := by
          intro h
          exact hne (Prod.ext (Fin.ext h.symm) rfl)
        simp [Polynomial.coeff_X_pow, hk]
      · have hne' := (exponent_injective a q).ne hf
        simp [hne']
    · simp
  · have hz : G.coeff e = 0 := by
      by_contra h
      exact he (hG h)
    rw [hz, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro c _
    have hne : exponent a q c.2 ≠ e := fun h => he ⟨c.2, h⟩
    simp [hne]
private theorem probe_trunc {R : Type*} [CommRing R] {a : Shape} {q : ℕ} (G : K1_13_4_2_3_1.Jets (Polynomial R))
    (hG : ∀ e ∈ G.support, grade e = q ∧ weight e ≤ a.j ∧ e 2 ≤ a.t)
    (e : Exp) (i : Fin (a.b + a.j - q)) :
    probe q e i.val G = probe q e i.val (trunc a q G) := by
  have hcoeff (f : Exp) (n : ℕ) (hn : n < a.b + a.j) :
      ((trunc a q G).coeff f).coeff n = (G.coeff f).coeff n := by
    apply coeff_trunc _ _ _ hn
    intro hf
    obtain ⟨hg, hw, ht⟩ := hG f (MvPolynomial.mem_support_iff.mpr hf)
    exact slot_of_exp a q f hg hw ht
  have hdiv : MvPolynomial.C ((Polynomial.X : (Polynomial R)) ^ (a.b + a.j)) ∣ G - trunc a q G := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro f
    rw [Polynomial.X_pow_dvd_iff]
    intro n hn
    simp [hcoeff f n hn]
  have himg := map_dvd (canonical (Polynomial.X : (Polynomial R))) hdiv
  rw [canonical_C, map_sub, MvPolynomial.C_dvd_iff_dvd_coeff] at himg
  unfold probe
  split
  · exact (hcoeff e _ (by have := i.isLt; omega)).symm
  · have h := (Polynomial.X_pow_dvd_iff.mp (himg e)) (q + i.val)
      (by have := i.isLt; omega)
    simpa [sub_eq_zero] using h
private theorem probe_sum {R : Type*} [CommRing R] {a : Shape} {q : ℕ}
    (G : K1_13_4_2_3_1.Jets (Polynomial R)) (e : Exp) (i : ℕ) :
    probe q e i (trunc a q G) = ∑ c : JetCoeff a q,
      ((G.coeff (exponent a q c.2)).coeff c.1.val) * probe q e i (term a q c) := by
  by_cases h : i < weight e <;>
    simp [probe, h, trunc, map_sum, map_mul, MvPolynomial.coeff_C_mul,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
private theorem probe_term_map (a : Shape) (q : ℕ) (c : JetCoeff a q) (e : Exp) (i : ℕ) :
    probe (R := GenericSeed) q e i (term a q c) =
      algebraMap Geom GenericSeed (probe q e i (term a q c)) := by
  let f := Polynomial.mapRingHom (algebraMap Geom GenericSeed)
  have hterm : MvPolynomial.map f (term a q c) = term a q c := by simp [term, f]
  have himg : MvPolynomial.map f (canonical Polynomial.X (term a q c)) =
      canonical Polynomial.X (term a q c) := by
    rw [map_canonical, hterm]
    simp [f]
  by_cases h : i < weight e
  · simp only [probe, ite_eq_left h]
    rw [← hterm, MvPolynomial.coeff_map]
    simp [f, Polynomial.coeff_map]
  · simp only [probe, ite_eq_right h]
    rw [← himg, MvPolynomial.coeff_map]
    simp [f, Polynomial.coeff_map]

abbrev IndexedTests (a : Shape) (u q : ℕ) :=
  Σ s : Slot a q, Fin (max (weight (exponent a q s)) (a.b+a.j-u-q))

private theorem slot_weight_le (a : Shape) (q : ℕ) (s : Slot a q) :
    weight (exponent a q s) ≤ a.j := by
  have hj := s.1.isLt
  have hi := s.2.isLt
  simp only [Nat.lt_succ_iff, le_min_iff] at hi hj
  simp [weight,exponent]
  omega

theorem indexed_tests (a : Shape) (α : Geom) (u : ℕ) :
    ∃ w : ∀ q : Fin (a.b+1), IndexedTests a u q.val → JetCoeff a q.val → Geom,
      ∀ G : RawRow, (∀ e ∈ G.support, admissible a e) →
      (∀ (q : Fin (a.b+1)) (i : IndexedTests a u q.val), dot a α q.val (w q i) G = 0) →
       (MvPolynomial.C (localPole α) : RawRow)^(a.b+a.j-u) ∣ canonical (localPole α) G := by
  classical
  let L := a.b + a.j
  let F := MvPolynomial.mapEquiv (Fin 3)
    (Polynomial.taylorEquiv (algebraMap Geom GenericSeed α)).toRingEquiv
  have hF (G : RawRow) (e : Exp) :
      (F G).coeff e = (G.coeff e).taylor (algebraMap Geom GenericSeed α) := by
    exact MvPolynomial.coeff_map
      (Polynomial.taylorEquiv (algebraMap Geom GenericSeed α)).toRingEquiv.toRingHom G e
  have hX : (Polynomial.taylorEquiv (algebraMap Geom GenericSeed α)) (localPole α) =
      Polynomial.X := by
    change Polynomial.taylor (algebraMap Geom GenericSeed α) (localPole α) = _
    simp [localPole]

  refine ⟨fun q i c => probe q.val (exponent a q.val i.1) i.2.val (term a q.val c), ?_⟩
  intro G hG hall
  have hcap (e : Exp) (he : e ∈ (F G).support) : admissible a e := by
    apply hG e
    rw [MvPolynomial.mem_support_iff, hF] at he
    exact MvPolynomial.mem_support_iff.mpr (fun h => he (by simp [h]))
  have htranslated (H : RawRow) : F (canonical (localPole α) H) =
      canonical Polynomial.X (F H) := by
    simpa [F, hX] using map_canonical
      (Polynomial.taylorEquiv (algebraMap Geom GenericSeed α)).toRingEquiv.toRingHom
      (localPole α) H

  rw [← map_dvd_iff F, map_pow, htranslated]
  have hpow : F (MvPolynomial.C (localPole α)) = MvPolynomial.C (Polynomial.X : (Polynomial GenericSeed)) := by
    simpa [F] using congrArg (MvPolynomial.C (σ := Fin 3)) hX
  rw [hpow, ← map_pow]

  have hdot (q : Fin (a.b+1)) (i : IndexedTests a u q.val) :
      probe q.val (exponent a q.val i.1) i.2.val (part q.val (F G)) = 0 := by
    let j : Fin (a.b+a.j-q.val) := ⟨i.2.val,by
      have hi := i.2.isLt
      have hs := slot_weight_le a q.val i.1
      have hq := q.isLt
      omega⟩
    have hd : probe q.val (exponent a q.val i.1) j.val (part q.val (F G)) =
       dot a α q.val (fun c => probe q.val (exponent a q.val i.1) j.val (term a q.val c)) G := by
      rw [probe_trunc _ (fun _ he => part_cap hcap he), probe_sum, dot]
      apply Finset.sum_congr rfl
      intro c _
      rw [probe_term_map, coeff_part, slot_grade a q.val c.2, ite_eq_left rfl, hF, localCoeff, mul_comm]
    exact hd.trans (hall q i)
  have each (q : Fin (a.b+1)) :
      MvPolynomial.C ((Polynomial.X : Polynomial GenericSeed) ^ (a.b+a.j-u)) ∣
        part q.val (canonical Polynomial.X (F G)) := by
    rw [part_canonical]
    apply Koala6971.PoleIndex.weighted_probes q.val _ _
      (fun _ he => (part_cap hcap he).1)
    intro e i hi
    let P := part q.val (F G)
    by_cases he : ∃ s : Slot a q.val, exponent a q.val s = e
    · obtain ⟨c,rfl⟩ := he
      exact hdot q ⟨c,⟨i,hi⟩⟩
    · have hP : P.coeff e = 0 := by
        apply MvPolynomial.notMem_support_iff.mp
        intro hm
        obtain ⟨hg,hw,ht⟩ := part_cap hcap hm
        exact he (slot_of_exp a q.val e hg hw ht)
      have hA : (canonical Polynomial.X P).coeff e = 0 := by
        apply MvPolynomial.notMem_support_iff.mp
        intro hm
        obtain ⟨d,hd,hg,hw,ht⟩ := canonical_support _ _ hm
        obtain ⟨hg',hw',ht'⟩ := part_cap hcap hd
        exact he (slot_of_exp a q.val e (hg.trans hg') (hw.trans hw') (ht.trans ht'))
      change probe q.val e i P = 0
      simp [probe,hP,hA]
  rw [MvPolynomial.C_dvd_iff_dvd_coeff]
  intro e
  by_cases he : e ∈ (canonical Polynomial.X (F G)).support
  · obtain ⟨d,hd,hg,_⟩ := canonical_support _ _ he
    have hb : grade e ≤ a.b := hg.le.trans (hcap d hd).1
    have h := ((MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp (each ⟨grade e,Nat.lt_succ_of_le hb⟩)) e
    simpa [coeff_part] using h
  · rw [MvPolynomial.notMem_support_iff.mp he]
    exact dvd_zero _
end
end K1_13_4_2_3_1
end
#print axioms K1_13_4_2_3_1.indexed_tests

end
