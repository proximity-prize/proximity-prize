import ProximityPrize.SubmissionLower.Layer6971PoleLayer

set_option Elab.async false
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

private def pick {R : Type*} [CommRing R] (side : Bool) (e : Exp) (i : ℕ)
    (G : Jets (Polynomial R)) : R :=
  if side then (G.coeff e).coeff i else ((canonical Polynomial.X G).coeff e).coeff i

private theorem pick_trunc {R : Type*} [CommRing R] {a : Shape} {q : ℕ}
    (G : Jets (Polynomial R))
    (hG : ∀ e ∈ G.support, grade e = q ∧ weight e ≤ a.j ∧ e 2 ≤ a.t)
    (side : Bool) (e : Exp) (i : ℕ) (hi : i < a.b+a.j) :
    pick side e i G = pick side e i (trunc a q G) := by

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
  cases side with
  | false =>
    have h := Polynomial.X_pow_dvd_iff.mp (himg e) i hi
    simpa [pick,sub_eq_zero] using h
  | true => exact (hcoeff e i hi).symm

private theorem pick_sum {R : Type*} [CommRing R] {a : Shape} {q : ℕ}
    (G : Jets (Polynomial R)) (side : Bool) (e : Exp) (i : ℕ) :
    pick side e i (trunc a q G) = ∑ c : JetCoeff a q,
      ((G.coeff (exponent a q c.2)).coeff c.1.val) * pick side e i (term a q c) := by
  cases side <;> simp [pick,trunc,map_sum,map_mul,MvPolynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]

private theorem pick_term_map (a : Shape) (q : ℕ) (c : JetCoeff a q)
    (side : Bool) (e : Exp) (i : ℕ) :
    pick (R := GenericSeed) side e i (term a q c) =
      algebraMap Geom GenericSeed (pick side e i (term a q c)) := by

  let f := Polynomial.mapRingHom (algebraMap Geom GenericSeed)
  have hterm : MvPolynomial.map f (term a q c) = term a q c := by simp [term, f]
  have himg : MvPolynomial.map f (canonical Polynomial.X (term a q c)) =
      canonical Polynomial.X (term a q c) := by
    rw [map_canonical, hterm]
    simp [f]
  cases side with
  | true =>
    simp only [pick,if_true]
    rw [← hterm,MvPolynomial.coeff_map]
    simp [f,Polynomial.coeff_map]
  | false =>
    simp only [pick,Bool.false_eq_true,if_false]
    rw [← himg,MvPolynomial.coeff_map]
    simp [f,Polynomial.coeff_map]
private theorem slot_weight_le (a : Shape) (q : ℕ) (s : Slot a q) :
    weight (exponent a q s) ≤ a.j := by
  have hj := s.1.isLt
  have hi := s.2.isLt
  simp only [Nat.lt_succ_iff, le_min_iff] at hi hj
  simp [weight,exponent]
  omega


abbrev LayerTests (a : Shape) (T q c : ℕ) :=
  (Σ s : Slot a q, Fin (weight (exponent a q s)-c)) ⊕
  (Σ s : Slot a q, Fin (T-(q+weight (exponent a q s)-c)))

private def sample {R : Type*} [CommRing R] {a : Shape} {T q c : ℕ}
    (i : LayerTests a T q c) (G : Jets (Polynomial R)) : R :=
  match i with
  | .inl z => pick true (exponent a q z.1) z.2.val G
  | .inr z => pick false (exponent a q z.1) (q+weight (exponent a q z.1)-c+z.2.val) G

theorem layer_tests (a : Shape) (α : Geom) (T : ℕ) (ht : T≤a.b+a.j)
    (cut : ℕ → ℕ) (hcut : ∀ q, cut q ≤ q) :
    ∃ w : ∀ q : Fin (a.b+1), LayerTests a T q.val (cut q.val) → JetCoeff a q.val → Geom,
      ∀ G : RawRow, (∀ e ∈ G.support, admissible a e) →
      (∀ (q : Fin (a.b+1)) (i : LayerTests a T q.val (cut q.val)), dot a α q.val (w q i) G = 0) →
       (MvPolynomial.C (localPole α) : RawRow)^T ∣ canonical (localPole α) G := by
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

  refine ⟨fun q i c => sample i (term a q.val c), ?_⟩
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

  have tested (q : Fin (a.b+1)) (side : Bool) (s : Slot a q.val) (i : ℕ)
      (hi : i<a.b+a.j)
      (hz : dot a α q.val (fun c => pick side (exponent a q.val s) i (term a q.val c)) G = 0) :
      pick side (exponent a q.val s) i (part q.val (F G)) = 0 := by
    rw [pick_trunc _ (fun _ he => part_cap hcap he) _ _ _ hi, pick_sum]
    rw [← hz,dot]
    apply Finset.sum_congr rfl
    intro c _
    rw [pick_term_map,coeff_part,slot_grade a q.val c.2,ite_eq_left rfl,hF,localCoeff,mul_comm]
  have each (q : Fin (a.b+1)) : MvPolynomial.C ((Polynomial.X : Polynomial GenericSeed)^T) ∣
      part q.val (canonical Polynomial.X (F G)) := by
    rw [part_canonical]
    apply Koala6971.PoleLayer.split_at q.val T (cut q.val) (hcut _) _
      (fun _ he => (part_cap hcap he).1)
    · intro e i hi
      by_cases he : ∃ s : Slot a q.val, exponent a q.val s = e
      · obtain ⟨s,rfl⟩ := he
        exact tested q true s i (by have hs := slot_weight_le a q.val s; omega)
          (hall q (.inl ⟨s,⟨i,hi⟩⟩))
      · have hn : (part q.val (F G)).coeff e = 0 := by
          apply MvPolynomial.notMem_support_iff.mp
          intro he'
          obtain ⟨g,j,t⟩ := part_cap hcap he'
          exact he (slot_of_exp a q.val e g j t)
        simp [hn]
    · intro e i hlo hi
      by_cases he : ∃ s : Slot a q.val, exponent a q.val s = e
      · obtain ⟨s,rfl⟩ := he
        let v := q.val+weight (exponent a q.val s)-cut q.val
        have hvi : v ≤ i := hlo
        have hv : v+(i-v)=i := by omega
        have h := hall q (.inr ⟨s,⟨i-v,by change i - v < T - v; omega⟩⟩)
        change dot a α q.val (fun c => pick false (exponent a q.val s)
          (v+(i-v)) (term a q.val c)) G = 0 at h
        rw [hv] at h
        exact tested q false s i (by omega) h
      · have hn : (canonical Polynomial.X (part q.val (F G))).coeff e = 0 := by
          apply MvPolynomial.notMem_support_iff.mp
          intro he'
          obtain ⟨d,hd,g,j,t⟩ := canonical_support _ _ he'
          obtain ⟨g',j',t'⟩ := part_cap hcap hd
          exact he (slot_of_exp a q.val e (g.trans g') (j.trans j') (t.trans t'))
        simp [hn]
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
#print axioms K1_13_4_2_3_1.layer_tests
