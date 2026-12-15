import ProximityPrize.SubmissionLower.Link09Pole
-- Layer6971PoleDebit
set_option autoImplicit false
section
set_option Elab.async false
namespace Koala6971.PolePower
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open scoped Polynomial BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def shorter (a : Shape) (u : ℕ) : Shape := ⟨a.b+a.j-u,0,0⟩
def Clearing (a : Shape) (C : ℕ) (V : Submodule Geom PhysicalRow) : Prop :=
  ∀ (α : Geom) (N D : Polynomial Geom), D ≠ 0 →
    N.natDegree ≤ 1 → D.natDegree ≤ 1 →
    let z₀ : GenericSeed := algebraMap (Polynomial Geom) GenericSeed N /
      algebraMap (Polynomial Geom) GenericSeed D
    ∃ p : ∀ q : Fin (a.b+1), PhysicalRow →ₗ[Geom] (JetCoeff a q.val → Polynomial Geom),
      ∀ F ∈ V,
      (∀ e ∈ (centered z₀ F).support, admissible a e) ∧
      ∀ (q : Fin (a.b+1)) (c : JetCoeff a q.val),
        (p q F c).natDegree ≤ C+(a.b-q.val) ∧
        algebraMap (Polynomial Geom) GenericSeed (p q F c) =
        (algebraMap (Polynomial Geom) GenericSeed D)^(a.b-q.val) * localCoeff a α q.val c (centered z₀ F)
end
end Koala6971.PolePower
end
-- Layer6971PoleLayerTests
section
section Merged_Layer6971PoleLayer
set_option Elab.async false
namespace Koala6971.PoleLayer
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
private theorem scaled_div {R : Type*} [CommRing R] (n q K : ℕ)
    (P : Jets (Polynomial R)) (hg : ∀ e ∈ P.support, grade e = q) (hn : 2 ≤ n) :
    MvPolynomial.C ((Polynomial.X : Polynomial R)^K) ∣ scale Polynomial.X n P ↔
      ∀ e i, i < K+weight e-n*q → (P.coeff e).coeff i = 0 := by
  simp only [MvPolynomial.C_dvd_iff_dvd_coeff, Polynomial.X_pow_dvd_iff, scale_coeff,
    Polynomial.coeff_X_pow_mul']
  have hshift (e : Exp) (he : e ∈ P.support) :
      (n - 0) * e 0 + (n - 1) * e 1 + (n - 2) * e 2 + weight e = n * q := by
    rw [← hg e he]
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
theorem split_at {R : Type*} [CommRing R] (q T c : ℕ) (hc : c ≤ q) (G : Jets (Polynomial R))
    (hg : ∀ e ∈ G.support, grade e = q)
    (raw : ∀ e i, i < weight e-c → (G.coeff e).coeff i = 0)
    (transformed : ∀ e i, q+weight e-c ≤ i → i < T →
      ((canonical Polynomial.X G).coeff e).coeff i = 0) :
    MvPolynomial.C ((Polynomial.X : Polynomial R)^T) ∣ canonical Polynomial.X G := by
  let A := canonical (Polynomial.X : Polynomial R) G
  have ha : ∀ e ∈ A.support, grade e = q := by
    intro e he
    obtain ⟨d,hd,hgd,_⟩ := canonical_support _ _ he
    exact hgd.trans (hg d hd)
  have hi := (scaled_div 3 q (3*q-c) G hg (by decide)).2 (by
    intro e i h
    exact raw e i (by omega))
  have hm := map_dvd (canonical (1 : Polynomial R)) hi
  rw [canonical_C, ← scale_canonical] at hm
  have ht := (scaled_div 2 q (3*q-c) A ha (by decide)).1 hm
  rw [MvPolynomial.C_dvd_iff_dvd_coeff]
  simp only [Polynomial.X_pow_dvd_iff]
  intro e i h
  by_cases hh : i < q+weight e-c
  · exact ht e i (by omega)
  · exact transformed e i (by omega) h
end
end Koala6971.PoleLayer
end Merged_Layer6971PoleLayer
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
end
-- Layer6971PoleIndexDebit
section
set_option Elab.async false
namespace Koala6971.PoleRanks
open Koala6971.PolePower
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open scoped Polynomial BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def Good (a : Shape) (u : ℕ) (tests : ∀ q : Fin (a.b+1), Type) : Prop :=
  ∀ α : Geom, ∃ w : ∀ q : Fin (a.b+1), tests q → JetCoeff a q.val → Geom,
    ∀ G : RawRow, (∀ e ∈ G.support, admissible a e) →
      (∀ (q : Fin (a.b+1)) (i : tests q), dot a α q.val (w q i) G = 0) →
      (MvPolynomial.C (localPole α) : RawRow)^(a.b+a.j-u) ∣ canonical (localPole α) G
def testDebit (a : Shape) (C : ℕ) (tests : ∀ q : Fin (a.b+1), Type)
    [∀ q, Fintype (tests q)] : ℕ := ∑ q, Fintype.card (tests q) * (C+1+(a.b-q.val))
private theorem coeff_test_zero_iff27 {a : Shape} {q C : ℕ} {α : Geom}
    {F : PhysicalRow} {G : RawRow} {D : (Polynomial Geom)} (hD : D ≠ 0)
    (w : JetCoeff a q → Geom) (p : PhysicalRow →ₗ[Geom] (JetCoeff a q → (Polynomial Geom)))
    (hp : ∀ c, (p F c).natDegree ≤ C + (a.b - q) ∧
      algebraMap (Polynomial Geom) GenericSeed (p F c) =
        (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q) * localCoeff a α q c G) :
    (∀ k : Fin (C+1+(a.b-q)), (clearedTest w p F).coeff k.val = 0) ↔ dot a α q w G = 0 := by
  have hdeg : (clearedTest w p F).natDegree ≤ C + (a.b - q) := by
    rw [clearedTest_apply]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ =>
      (Polynomial.natDegree_smul_le _ _).trans (hp c).1
  have hz : (∀ k : Fin (C+1+(a.b-q)), (clearedTest w p F).coeff k.val = 0) ↔
      clearedTest w p F = 0 := by
    refine ⟨fun h => Polynomial.ext fun n => ?_, by intro h k; rw [h, Polynomial.coeff_zero]⟩
    rw [Polynomial.coeff_zero]
    by_cases hn : n < (C+1) + (a.b - q)
    · exact h ⟨n, hn⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hmap : algebraMap (Polynomial Geom) GenericSeed (clearedTest w p F) =
      (algebraMap (Polynomial Geom) GenericSeed D) ^ (a.b - q) * dot a α q w G := by
    rw [clearedTest_apply, dot, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Algebra.smul_def, map_mul, (hp c).2, IsScalarTower.algebraMap_apply Geom (Polynomial Geom) GenericSeed]
    ring
  rw [hz, ← (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)), hmap]
  have hne : algebraMap (Polynomial Geom) GenericSeed D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2 hD
  simp [pow_ne_zero _ hne]
private theorem simple_bound {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C : ℕ) (V : Submodule Geom PhysicalRow) [Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (clear : Clearing a C V) (α : Geom) (hr : P.H.IsRoot α)
    (hs : P.H.derivative.eval α ≠ 0) :
    codimIn V (poleCondition P L (shorter a u) (localPole α)) ≤ testDebit a C tests := by
  classical
  obtain ⟨N,D,hD,hn,hd,hnorm⟩ := normalization P L α hr hs
  obtain ⟨w,hw⟩ := test α
  obtain ⟨p,hp⟩ := clear α N D hD hn hd
  let W := poleCondition P L (shorter a u) (localPole α)
  let E := ∀ q : Fin (a.b+1), (tests q × Fin (C+1+(a.b-q.val))) → Geom
  let f : V →ₗ[Geom] E := LinearMap.pi fun q => LinearMap.pi fun ix =>
    (Polynomial.lcoeff Geom ix.2.val).comp ((clearedTest (w q ix.1) (p q)).comp V.subtype)
  have hker : LinearMap.ker f ≤ W.comap V.subtype := by
    intro F hf
    obtain ⟨hc, hrow⟩ := hp F.val F.property
    change F.val ∈ poleCondition P L (shorter a u) (localPole α)
    apply (hnorm _ _).2
    change (MvPolynomial.C (localPole α) : RawRow)^(a.b+a.j-u) ∣ _
    apply hw _ hc
    intro q ix
    apply (coeff_test_zero_iff27 hD (w q ix) (p q) (hrow q)).mp
    intro k
    exact congrFun (congrFun (LinearMap.mem_ker.mp hf) q) (ix,k)
  have he := (V.equivSubtypeMap (W.comap V.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at he
  have ht : Module.finrank Geom (LinearMap.ker f) ≤ Module.finrank Geom (W.comap V.subtype) :=
    Cardinal.toNat_le_toNat (Submodule.rank_mono hker)
      ((Submodule.rank_le (W.comap V.subtype)).trans_lt (Module.rank_lt_aleph0 Geom ↥V))
  have h := LinearMap.finrank_range_add_finrank_ker (K := Geom) (V := ↥V) (V₂ := E) f
  have hrange := Submodule.finrank_le (LinearMap.range f)
  have hdim : Module.finrank Geom E = testDebit a C tests := by
    unfold E testDebit
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
  change codimIn V W ≤ _
  unfold codimIn
  omega
theorem separable_bound {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C : ℕ) (V : Submodule Geom PhysicalRow) [hV : Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (clear : Clearing a C V) (hsep : P.H.Separable) :
    codimIn V (poleCondition P L (shorter a u) (liftX P.H)) ≤ P.H.natDegree * testDebit a C tests := by
  classical
  let T : Finset Geom := ⟨P.H.roots, Polynomial.nodup_roots hsep⟩
  have hcard : T.card = P.H.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hroot (α : Geom) (hα : α ∈ T) : P.H.IsRoot α :=
    (Polynomial.mem_roots P.monic.ne_zero).mp hα
  have hprod : (∏ α ∈ T, localPole α) = liftX P.H := by
    have he : (∏ α ∈ T, (Polynomial.X - Polynomial.C α)) = P.H :=
      ((IsAlgClosed.splits P.H).eq_prod_roots_of_monic P.monic).symm
    change _ = Polynomial.mapRingHom (algebraMap Geom GenericSeed) P.H
    rw [← he, map_prod]
    simp [localPole]
  let W : Geom → Submodule Geom PhysicalRow := fun α => poleCondition P L (shorter a u) (localPole α)
  have hlocal (α : Geom) (hα : α ∈ T) : codimIn V (W α) ≤ testDebit a C tests := by
    apply simple_bound P L a u C V tests test clear α (hroot α hα)
    exact hsep.eval₂_derivative_ne_zero (RingHom.id Geom) (hroot α hα)
  have hsub : T.inf W ≤ poleCondition P L (shorter a u) (liftX P.H) := by
    intro F hF
    have hd (α : Geom) (hα : α ∈ T) :
        (MvPolynomial.C (localPole α) : RawRow) ^ (((shorter a u).b + (shorter a u).j)) ∣ restore P L F := by
      have hle : T.inf W ≤ W α := Finset.inf_le hα
      exact (mem_poleCondition P L (shorter a u) _ _).mp (hle hF)
    have hcop (α β : Geom) (hne : α ≠ β) :
        IsCoprime ((MvPolynomial.C (localPole α) : RawRow) ^ (((shorter a u).b + (shorter a u).j)))
          ((MvPolynomial.C (localPole β) : RawRow) ^ (((shorter a u).b + (shorter a u).j))) := by
      apply IsCoprime.pow
      apply IsCoprime.map (f := MvPolynomial.C)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr ((FaithfulSMul.algebraMap_injective Geom GenericSeed).ne hne)).isUnit
    have h := Finset.prod_dvd_of_coprime (t := T) (fun α _ β _ hne => hcop α β hne) hd
    rw [Finset.prod_pow, ← map_prod (MvPolynomial.C : Polynomial GenericSeed →+* RawRow), hprod] at h
    exact (mem_poleCondition P L (shorter a u) _ _).mpr h
  have hdim := codim_finset_inf_le V T W (testDebit a C tests) hlocal
  rw [hcard] at hdim
  exact (codim_antitone V hsub).trans hdim
end
end Koala6971.PoleRanks
end
-- Layer6971PoleSource
section
set_option Elab.async false
namespace Koala6971.PoleSource
noncomputable section
open K1 K1_13 K1_13_4
open scoped Polynomial BigOperators
def timesPole (H : Polynomial Geom) (u : ℕ) : PhysicalRow →ₗ[Geom] PhysicalRow :=
  LinearMap.mulLeft Geom (MvPolynomial.C (H^u))
theorem timesPole_apply (H : Polynomial Geom) (u : ℕ) (F : PhysicalRow) :
    timesPole H u F = MvPolynomial.C (H^u)*F := rfl
private theorem support_eq {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) (F : PhysicalRow) :
    (timesPole H u F).support = F.support := by
  ext e
  simp only [MvPolynomial.mem_support_iff,timesPole_apply,MvPolynomial.coeff_C_mul]
  simp [pow_ne_zero _ hH]
theorem independent {ι : Type*} {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ)
    {f : ι → PhysicalRow} (hf : LinearIndependent Geom f) :
    LinearIndependent Geom (fun i => timesPole H u (f i)) := by
  apply hf.map_injOn (timesPole H u)
  apply Function.Injective.injOn
  intro x y h
  apply mul_left_cancel₀ (a := MvPolynomial.C (H^u))
    (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ hH))
  exact h
theorem seed_eq {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) (F : PhysicalRow) :
    seedDegree (timesPole H u F) = seedDegree F := by
  simp only [seedDegree,MvPolynomial.degreeOf_eq_sup,support_eq hH]
theorem caps {a : Shape} {H : Polynomial Geom} (hH : H ≠ 0) (u : ℕ) {F : PhysicalRow}
    (hF : Caps a F) : Caps a (timesPole H u F) := by
  simpa only [Caps,jetTotal,jetIndex,seedDegree,MvPolynomial.weightedTotalDegree,
    MvPolynomial.degreeOf_eq_sup,support_eq hH] using hF
theorem trueCut {H : Polynomial Geom} (hH : H ≠ 0) (u h t : ℕ) {F : PhysicalRow}
    (hf : TrueCut h t F) : TrueCut h (t+u*H.natDegree) (timesPole H u F) := by
  intro e he
  rw [support_eq hH] at he
  have h₁ := hf e he
  rw [timesPole_apply,MvPolynomial.coeff_C_mul]
  have h₂ := Polynomial.natDegree_mul_le (p := H^u) (q := F.coeff e)
  have h₃ : (H^u).natDegree ≤ u*H.natDegree := Polynomial.natDegree_pow_le
  omega
theorem contact (H : Polynomial Geom) (u : ℕ) {w : I → K} {F : PhysicalRow}
    (hf : PhysicalContact w F) : PhysicalContact w (timesPole H u F) := by
  intro i e
  simpa only [timesPole_apply,backwardShift,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,
    MvPolynomial.coeff_C_mul] using dvd_mul_of_dvd_right (hf i e) (H^u)
theorem restore_mul {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (u : ℕ) (F : PhysicalRow) :
    restore P L (timesPole P.H u F) = (MvPolynomial.C (K1_13_4.liftX P.H))^u * restore P L F := by
  simp only [timesPole_apply,restore,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_C,
    RingHom.comp_apply,map_pow,K1_13_4.liftX,Polynomial.coe_mapRingHom]
theorem source {Γ s} (P : PoleData Γ s) (L : ResidueChart P) {a : Shape} {u t : ℕ}
    (hu : u ≤ a.b+a.j) {w : I → K} {F : PhysicalRow}
    (hc : Caps a F)
    (ht : TrueCut P.H.natDegree (t+(a.b+a.j-u)*P.H.natDegree) F)
    (hn : PhysicalContact w F)
    (hd : (MvPolynomial.C (K1_13_4.liftX P.H))^(a.b+a.j-u) ∣ restore P L F) :
    Source w P L a t (timesPole P.H u F) := by
  have hsum : u+(a.b+a.j-u)=a.b+a.j := by omega
  refine ⟨caps P.monic.ne_zero u hc,?_,contact P.H u hn,?_⟩
  · have h := trueCut P.monic.ne_zero u P.H.natDegree _ ht
    have he : t+(a.b+a.j-u)*P.H.natDegree+u*P.H.natDegree = t+(a.b+a.j)*P.H.natDegree := by
      rw [Nat.add_assoc, ← Nat.add_mul, show a.b+a.j-u+u=a.b+a.j by omega]
    simpa only [he] using h
  · rw [restore_mul, ← hsum, pow_add]
    exact mul_dvd_mul_left _ hd
end
end Koala6971.PoleSource
end
-- Layer6971PoleBankRank
section
set_option Elab.async false
namespace Koala6971.PoleRanks
open K1 K1_13 K1_13_4 K1_13_4_2
open Koala6971.PolePower (shorter Clearing)
open scoped Polynomial BigOperators
noncomputable section
theorem all_poles {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C : ℕ) (V : Submodule Geom PhysicalRow) [hV : Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (clear : Clearing a C V) :
    codimIn V (poleCondition P L (shorter a u) (liftX P.H)) ≤ P.H.natDegree * testDebit a C tests := by
  have deform : K1_13_4_2.c4 :=
    K1_13_4_2_4.of_children K1_13_4_2_4_1.proof K1_13_4_2_4_2.proof
  apply deform Γ s P L (shorter a u) V _ hV
  intro P' L' _ hdeg hsep
  rw [← hdeg]
  exact separable_bound P' L' a u C V tests test clear hsep
theorem rank {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (w : I → K) (u C t n nodeDebit : ℕ) (hu : u ≤ a.b+a.j)
    (V : Submodule Geom PhysicalRow) [Module.Finite Geom V]
    (tests : ∀ q : Fin (a.b+1), Type) [∀ q, Fintype (tests q)]
    (test : Good a u tests) (clear : Clearing a C V)
    (fit : ∀ F ∈ V, Caps a F ∧ seedDegree F ≤ C ∧
      TrueCut P.H.natDegree (t+(a.b+a.j-u)*P.H.natDegree) F)
    (each : ∀ i : I, codimIn V (contactAt (embed (node i)) (embed (w i))) ≤ nodeDebit)
    (enough : n + 262144*nodeDebit + P.H.natDegree*testDebit a C tests ≤ Module.finrank Geom V) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, Source w P L a t (f i) ∧ seedDegree (f i) ≤ C := by
  classical
  let A : I → Submodule Geom PhysicalRow := fun i => contactAt (embed (node i)) (embed (w i))
  let U : Submodule Geom PhysicalRow := ⨅ i, A i
  let W := poleCondition P L (shorter a u) (liftX P.H)
  have hU : codimIn V U ≤ 262144*nodeDebit := by
    have h := codim_finset_inf_le V (Finset.univ : Finset I) A nodeDebit (fun i _ => each i)
    have hc : (Finset.univ : Finset I).card = 262144 := Fintype.card_fin (2^18)
    rwa [hc, Finset.inf_univ_eq_iInf] at h
  have hW := all_poles P L a u C V tests test clear
  let S : Submodule Geom PhysicalRow := V ⊓ (U ⊓ W)
  have hd : n ≤ Module.finrank Geom S :=
    dimension_of_debits enough ((codim_inf_le V U W).trans (Nat.add_le_add hU hW))
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := Geom) (M := ↥S) hd
  let g : Fin n → PhysicalRow := fun i => (b i).val
  have hg : LinearIndependent Geom g := hb.map_injOn S.subtype Subtype.val_injective.injOn
  refine ⟨fun i => PoleSource.timesPole P.H u (g i), PoleSource.independent P.monic.ne_zero u hg, ?_⟩
  intro i
  have hm := Submodule.mem_inf.mp (b i).property
  have hw' : g i ∈ U ⊓ W := hm.2
  obtain ⟨hc, hs, ht⟩ := fit (g i) hm.1
  refine ⟨PoleSource.source P L hu hc ht ?_ ((mem_poleCondition P L (shorter a u) _ _).mp
    (Submodule.mem_inf.mp hw').2), (PoleSource.seed_eq P.monic.ne_zero u _).le.trans hs⟩
  intro j
  exact (mem_contactAt _ _ _).mp ((Submodule.mem_iInf A).mp (Submodule.mem_inf.mp hw').1 j)
end
end Koala6971.PoleRanks
end
-- Layer6971PoleAmbient
section
set_option Elab.async false
namespace Koala6971.TrimBank
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open P0_9_4_1 (Column colExp colX column column_li coordinate coordinate_column column_bounds space space_bounds exponent_none)
open scoped Polynomial BigOperators
open Function
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000
def width (b : Bank) (h loss q k l : ℕ) : ℕ := P0_9_4_1.width b h q k l - loss
abbrev Columns (b : Bank) (h loss C : ℕ) :=
  Σ q : Fin (b.box.b+1), Σ k : Fin (min q.val 1150+1),
    Σ l : Fin (min (q.val-k.val) (2300-2*k.val)+1),
      Fin (width b h loss q k l) × Fin (C+1)
structure Window (b : Bank) (h : ℕ) where
  loss : ℕ
  seed : ℕ
  seedCap : seed ≤ 70000
  room : loss ≤ P0_9_4_1.rawBase b + 2300*h
variable {b : Bank} {h : ℕ} (W : Window b h)
private theorem width_restore (q k l : ℕ) :
    width b h W.loss q k l+W.loss = P0_9_4_1.width b h q k l := by
  apply Nat.sub_add_cancel
  have := W.room
  unfold P0_9_4_1.width
  rw [Nat.add_mul]
  omega
private def shiftColumn (d : ℕ) (hd : d≤W.loss) : Columns b h W.loss W.seed ↪ Column b h :=
  (Embedding.refl _).sigmaMap fun q =>
    (Embedding.refl _).sigmaMap fun k =>
      (Embedding.refl _).sigmaMap fun l =>
        ((Fin.addNatEmb d).trans (Fin.castLEEmb
          ((Nat.add_le_add_left hd _).trans_eq (width_restore W q.val k.val l.val)))).prodMap
          (Fin.castLEEmb (by have := W.seedCap; omega))
private abbrev base := shiftColumn W 0 (Nat.zero_le _)
private def trimmed : Submodule Geom PhysicalRow := Submodule.span Geom (Set.range (column ∘ base W))
private theorem occurs {F : PhysicalRow}
    (hF : F ∈ trimmed W) {e : SeedVar →₀ ℕ} {x : ℕ} (hne : (F.coeff e).coeff x ≠ 0) :
    ∃ c : Columns b h W.loss W.seed, colExp (base W c) = e ∧ colX (base W c) = x := by
  classical
  by_contra! hn
  have hle : trimmed W ≤ LinearMap.ker (coordinate e x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    change coordinate e x (column (base W c)) = 0
    rw [coordinate_column, ite_eq_right]
    exact fun hc => (hn c hc.1 hc.2).elim
  exact hne (LinearMap.mem_ker.mp (hle hF))
private theorem seed_fits (F : PhysicalRow) (hF : F ∈ trimmed W) :
    seedDegree F ≤ W.seed := by
  unfold seedDegree
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro m hm
  obtain ⟨c, hc, _⟩ := occurs W hF (x := (F.coeff m).natDegree) (by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    exact MvPolynomial.mem_support_iff.mp hm)
  rcases c with ⟨q,k,l,x,u⟩
  have hu := u.isLt
  have h0 : colExp (base W ⟨q,k,l,x,u⟩) none = u.val := by
    simp only [colExp, exponent_none]
    rfl
  rw [← hc, h0]
  omega
private theorem fits (F : PhysicalRow) (hF : F ∈ trimmed W) :
    (Caps b.box F ∧ seedDegree F≤W.seed) ∧ TrueCut h (P0_9_4_1.cut b + (b.box.b + b.box.j) * h-W.loss) F := by
  have hle : trimmed W ≤ space b h := Submodule.span_mono (by
    rintro _ ⟨c, rfl⟩
    exact ⟨base W c, rfl⟩)
  refine ⟨⟨(space_bounds b h F (hle hF)).1, seed_fits W F hF⟩, ?_⟩
  intro e he
  obtain ⟨c, hc, hx⟩ := occurs W hF (by
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
    exact MvPolynomial.mem_support_iff.mp he)
  rcases c with ⟨q,k,l,x,u⟩
  let shifted := shiftColumn W W.loss le_rfl ⟨q,k,l,x,u⟩
  have hw := (column_bounds shifted).2.2.2.2
  have he' : colExp shifted = e := hc
  have hx' : colX shifted = (F.coeff e).natDegree + W.loss :=
    congrArg (· + W.loss) hx
  rw [he', hx'] at hw
  omega
theorem ambient :
    ∃ V : Submodule Geom PhysicalRow, Module.Finite Geom V ∧
      (∀ F ∈ V, (Caps b.box F ∧ seedDegree F≤W.seed) ∧ TrueCut h (P0_9_4_1.cut b + (b.box.b + b.box.j) * h-W.loss) F) ∧
      Module.finrank Geom V = (W.seed+1) * jetSum b.box.b (width b h W.loss) := by
  refine ⟨trimmed W, Module.Finite.span_of_finite _ (Set.finite_range _), fits W, ?_⟩
  rw [trimmed, finrank_span_eq_card ((column_li b h).comp _ (base W).injective)]
  simp only [Columns, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Nat.mul_comm _ (W.seed+1)]
  unfold jetSum
  simp only [Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Fin.sum_univ_eq_sum_range]
end
end Koala6971.TrimBank
end
-- Layer6971PoleCounts
section
set_option Elab.async false
namespace Koala6971.TrimBank
open Finset K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open scoped BigOperators
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
def tri (n : ℕ) := n*(n-1)/2
def affine (n a d : ℕ) := n*a - d*tri n
private theorem affine_eq (n a d : ℕ) (h : ∀ i<n, d*i≤a) :
    ∑ i ∈ range n, (a-d*i) = affine n a d := by
  have eq : (∑ i ∈ range n, (a-d*i)) + d*(∑ i ∈ range n, i) = n*a := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ range n, a := Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (h i (mem_range.mp hi))
      _ = n*a := by simp
  rw [Finset.sum_range_id] at eq
  unfold affine tri
  omega
def count (J T q : ℕ) : ℕ :=
  let n := min q (min T (J/2))+1
  let l := min n (J+1-q)
  affine l (q+1) 1 + affine (n-l) (J+1-2*l) 2
theorem grade_count (a : Shape) (q : ℕ) : gradeCount a q=count a.j a.t q := by
  let n := min q (min a.t (a.j/2))+1
  let l := min n (a.j+1-q)
  have hl : l≤n := min_le_left ..
  have hq : ∀ i<n, i≤q ∧ 2*i≤a.j := by
    intro i hi; dsimp [n] at hi; omega
  change (∑ k ∈ range n, (min (q-k) (a.j-2*k)+1))=_
  rw [show n=l+(n-l) by omega,Finset.sum_range_add]
  change _=affine l (q+1) 1 + affine (n-l) (a.j+1-2*l) 2
  congr 1
  · rw [←affine_eq _ _ _ (by intro i hi; have := hq i (hi.trans_le hl); omega)]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have h := hq i (hi'.trans_le hl)
    dsimp [l] at hi'
    omega
  · rw [←affine_eq _ _ _ (by intro i hi; have := hq (l+i) (by omega); omega)]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hh := hq (l+i) (by omega)
    have hm : l=n ∨ l=a.j+1-q := by dsimp [l]; omega
    omega
def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n
theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n=∑ i∈range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,Finset.sum_range_succ,ih]
theorem sumN_add (f : ℕ → ℕ) (m n : ℕ) :
    sumN f (m+n)=sumN f m+sumN (fun i=>f (m+i)) n := by
  simp only [sumN_eq,Finset.sum_range_add]
end Koala6971.TrimBank
end
-- Layer6971LayerCard
section
section Merged_Layer6971IndexPrefix
section Merged_Layer6971IndexCard
set_option Elab.async false
namespace Koala6971.IndexCard
open Finset K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open Koala6971.TrimBank
open scoped BigOperators
theorem excess_prefix (n s : ℕ) : (∑ i ∈ range n, (i-s)) = tri (n-s) := by
  by_cases h : n≤s
  · rw [Nat.sub_eq_zero_of_le h]
    exact sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le ((mem_range.mp hi).le.trans h)
  · have eq : n=s+(n-s) := by omega
    conv_lhs => rw [eq,sum_range_add]
    have hz : (∑ i∈range s,(i-s))=0 := sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (mem_range.mp hi).le
    rw [hz,zero_add]
    simp only [Nat.add_sub_cancel_left,tri,Finset.sum_range_id]
theorem excess_slice (a n s : ℕ) :
    (∑ i ∈ range n, (a+i-s)) + tri (a-s) = tri (a+n-s) := by
  rw [←excess_prefix,←excess_prefix,Finset.sum_range_add,add_comm]
theorem slice (a n s : ℕ) :
    (∑ i ∈ range n, max s (a+i)) = n*s+(tri (a+n-s)-tri (a-s)) := by
  have h : (∑ i∈range n, (a+i-s)) = tri (a+n-s)-tri (a-s) := by
    have := excess_slice a n s
    omega
  calc
    _ = ∑ i ∈ range n, (s+(a+i-s)) := sum_congr rfl fun i _ => by omega
    _ = _ := by rw [sum_add_distrib,h]; simp
def row (a : Shape) (q s : ℕ) := ∑ k ∈ range (min q (min a.t (a.j/2))+1),
  ∑ l ∈ range (min (q-k) (a.j-2*k)+1), max s (2*k+l)
def fast (a : Shape) (q s : ℕ) : ℕ :=
  let n := min q (min a.t (a.j/2))+1
  if a.j ≤ s then count a.j a.t q*s else
    count a.j a.t q*s + (n*tri (a.j+1-s) - sumN (fun k => tri (2*k-s)) n)
theorem row_eq (a : Shape) (q s : ℕ) (full : s<a.j → a.j ≤ q) : row a q s=fast a q s := by
  let n := min q (min a.t (a.j/2))+1
  let len (k : ℕ) := min (q-k) (a.j-2*k)+1
  have kfit (k : ℕ) (hk : k∈range n) : 2*k≤a.j := by
    have := mem_range.mp hk
    dsimp [n] at this
    omega
  have hcount : (∑ k∈range n,len k)=count a.j a.t q := grade_count a q
  change (∑ k∈range n, ∑ l∈range (len k),max s (2*k+l))=_
  by_cases lt : a.j≤s
  · rw [fast,if_pos lt,←hcount,Finset.sum_mul]
    apply sum_congr rfl
    intro k hk
    have h := kfit k hk
    calc
      _ = ∑ _l∈range (len k),s := by
        apply sum_congr rfl
        intro l hl
        have hh := mem_range.mp hl
        dsimp [len] at hh
        exact max_eq_left (by omega)
      _ = _ := by simp
  · have fq := full (by omega)
    have cap (k : ℕ) (hk : k∈range n) : 2*k+len k=a.j+1 := by
      have h := kfit k hk
      dsimp [len]
      omega
    let base := tri (a.j+1-s)
    have one (k : ℕ) (hk : k∈range n) :
        (∑ l∈range (len k),max s (2*k+l)) + tri (2*k-s) = len k*s + base := by
      rw [slice,cap k hk]
      have hb := excess_slice (2*k) (len k) s
      rw [cap k hk] at hb
      dsimp [base]
      omega
    have total := Finset.sum_congr rfl one
    simp only [Finset.sum_add_distrib,←Finset.sum_mul,hcount,Finset.sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at total
    rw [fast,if_neg lt,sumN_eq]
    change _=count a.j a.t q*s+(n*base-∑ k∈range n,tri (2*k-s))
    have costs : (∑ k∈range n,tri (2*k-s)) ≤ n*base := by
      have h := sum_le_sum (s:=range n) (f:=fun k => tri (2*k-s)) (g:=fun _=>base) fun k hk => by
        have hb:=excess_slice (2*k) (len k) s
        rw [cap k hk] at hb
        dsimp [base]
        omega
      simpa using h
    omega
end Koala6971.IndexCard
end Merged_Layer6971IndexCard
set_option Elab.async false
namespace Koala6971.IndexCard
open K1_13 Koala6971.TrimBank
private theorem tri_choose (n : ℕ) : tri n = n.choose 2 := (Nat.choose_two_right n).symm
private theorem tri_succ (n : ℕ) : tri (n+1) = tri n+n := by
  rw [tri_choose,tri_choose,Nat.choose_succ_succ',Nat.choose_one_right,add_comm]
private theorem twice (n : ℕ) : tri (2*n) = 4*tri n+n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=(2*n+1)+1 by omega,tri_succ,tri_succ,ih,tri_succ]
    omega
def choose3 (n : ℕ) := n.descFactorial 3 / 6
theorem choose3_eq (n : ℕ) : choose3 n=n.choose 3 := (Nat.choose_eq_descFactorial_div_factorial n 3).symm
def pref (d n : ℕ) := 4*choose3 n+(1+2*d)*tri n
theorem pref_succ (d n : ℕ) (hd : d≤1) : pref d (n+1) = pref d n + tri (2*n+d) := by
  rcases (by omega : d=0 ∨ d=1) with rfl|rfl
  · simp only [pref,choose3_eq,Nat.choose_succ_succ',←tri_choose,tri_succ,Nat.mul_zero,Nat.add_zero,one_mul,twice]
    rw [show (2 : ℕ) + 1 = 3 by rfl]
    omega
  · simp only [pref,choose3_eq,Nat.choose_succ_succ',←tri_choose,tri_succ,Nat.mul_one,twice]
    rw [show (2 : ℕ) + 1 = 3 by rfl]
    omega
def correction (s n : ℕ) : ℕ :=
  let k := (s+1)/2
  pref (2*k-s) (n-k)
theorem correction_eq (s n : ℕ) : sumN (fun i => tri (2*i-s)) n=correction s n := by
  let k := (s+1)/2
  have hd : 2*k-s≤1 := by dsimp [k]; omega
  induction n with
  | zero => simp [sumN, correction, pref, choose3, tri]
  | succ n ih =>
    rw [sumN,ih]
    change pref (2*k-s) (n-k)+tri (2*n-s) = pref (2*k-s) ((n+1)-k)
    by_cases small : n<k
    · have z1 : (n+1)-k=0 := by omega
      have z2 : 2*n-s=0 := by dsimp [k] at small; omega
      rw [z1,z2,show n-k=0 by omega]; rfl
    · rw [show n+1-k=(n-k)+1 by omega,pref_succ _ _ hd]
      congr 2
      dsimp [k] at *
      omega
def feeRow (a : Shape) (q s : ℕ) : ℕ :=
  let k := min q (min a.t (a.j/2))+1
  if a.j ≤ s then count a.j a.t q*s else
    count a.j a.t q*s + (k*tri (a.j+1-s) - correction s k)
theorem feeRow_eq (a : Shape) (q s : ℕ) : fast a q s=feeRow a q s := by
  simp only [fast,feeRow,correction_eq]
end Koala6971.IndexCard
end Merged_Layer6971IndexPrefix
set_option Elab.async false
namespace Koala6971.LayerCard
open K1_13 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1 Finset
open Koala6971.TrimBank Koala6971.IndexCard
open scoped BigOperators
private noncomputable def w (a : Shape) (q : ℕ) (s : Slot a q) : ℕ := weight (exponent a q s)
private theorem bound (a : Shape) (q : ℕ) (s : Slot a q) : w a q s ≤ a.j := by
  have h := s.2.isLt
  have k := s.1.isLt
  simp only [Nat.lt_succ_iff,le_min_iff] at h k
  simp [w,weight,exponent]
  omega
private theorem slots (a : Shape) (q : ℕ) : Fintype.card (Slot a q)=count a.j a.t q := by
  rw [←grade_count]
  simp only [Slot,Fintype.card_sigma,Fintype.card_fin,gradeCount]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => min (q-k) (a.j-2*k)+1) _
private theorem max_sum (a : Shape) (q s : ℕ) :
    (∑ x : Slot a q, max s (w a q x)) = row a q s := by
  unfold row
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro l _
  simp [w,weight,exponent,Nat.add_comm]
def charge (a : Shape) (T q c : ℕ) : ℕ :=
  if q<a.j then count a.j a.t q*(T-q) else
    feeRow a q c + feeRow a q (T+c-q) - (count a.j a.t q*c + feeRow a q 0)
theorem card (a : Shape) (T q c : ℕ) (hc : c≤q)
    (small : q<a.j → c=0 ∧ a.j≤T-q) :
    Fintype.card (LayerTests a T q c) = charge a T q c := by
  classical
  change Fintype.card ((Σ x : Slot a q, Fin (w a q x-c)) ⊕
    (Σ x : Slot a q, Fin (T-(q+w a q x-c)))) = _
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,charge]
  split
  · rename_i h
    obtain ⟨rfl,hq⟩ := small h
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x : Slot a q, (T - q) := by
        apply sum_congr rfl
        intro x _
        have := bound a q x
        omega
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, slots]
  · rename_i h
    have full : ∀ s, row a q s=feeRow a q s := fun s =>
      (row_eq a q s (by omega)).trans (feeRow_eq ..)
    have eq : ∀ x : Slot a q,
        ((w a q x-c)+(T-(q+w a q x-c)))+(c+w a q x) =
          max c (w a q x)+max (T+c-q) (w a q x) := by
      intro x
      omega
    have tot := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => eq x)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      slots, max_sum, full] at tot
    have wsum : (∑ x : Slot a q, w a q x) = feeRow a q 0 := by
      simpa using (max_sum a q 0).trans (full 0)
    rw [wsum] at tot
    omega
def cdf (J n : ℕ) := ((min (J+1) n +1)^2)/4
def locate (J T q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | n+1, l, r =>
    if l≥r then l else
    let m := (l+r)/2
    if cdf J (J+1) - cdf J (m+1) ≤ cdf J (T+m+1-q) then locate J T q n l m
    else locate J T q n (m+1) r
def center (a : Shape) (T q : ℕ) :=
  if q<a.j then 0 else min q (locate a.j T q 12 0 a.j)
theorem center_le (a : Shape) (T q : ℕ) : center a T q≤q := by
  unfold center; split
  · omega
  · exact min_le_left ..
def cost (a : Shape) (u C : ℕ) := sumN (fun q =>
    charge a (a.b+a.j-u) q (center a (a.b+a.j-u) q)*(C+1+(a.b-q))) (a.b+1)
theorem debit (a : Shape) (u C : ℕ) (hu : u+a.j≤a.b) :
    Koala6971.PoleRanks.testDebit a C (fun q => LayerTests a (a.b+a.j-u) q.val (center a (a.b+a.j-u) q.val)) =
      cost a u C := by
  unfold Koala6971.PoleRanks.testDebit cost
  rw [sumN_eq,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  rw [card _ _ _ _ (center_le ..) (fun h => ⟨by simp [center,h],by omega⟩)]
end Koala6971.LayerCard
end
-- Layer6971PolePhysical
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1 K1_13_4_2_3_1
open Koala6971.PolePower (Clearing)
open scoped Polynomial BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
theorem volume {b h} (W : Window b h) :
    jetSum b.box.b (width b h W.loss) =
      moment b.box.b (P0_9_4_1.rawBase b+2300*h-W.loss) 1 (131071+h) 0 := by
  unfold moment
  congr 1
  funext q k l
  have hw := W.room
  unfold width P0_9_4_1.width
  simp only [Nat.add_mul,Nat.zero_mul,Nat.one_mul,Nat.add_zero]
  rw [Nat.mul_comm h (b.box.b-q)]
  omega
end
end Koala6971.TrimBank
end
-- Layer6971LayerPhysical
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1 K1_13_4_2_3_1
open Koala6971.PolePower (Clearing)
open scoped Polynomial BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
theorem layer_physical {Γ s} (b : Bank) (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (W : Window b P.H.natDegree) (u t n : ℕ) (hu : u≤b.box.b+b.box.j)
    (huFull : u+b.box.j ≤ b.box.b)
    (hC : W.seed=16950 ∨ W.seed=29700)
    (cut : P0_9_4_1.cut b+(b.box.b+b.box.j)*P.H.natDegree-W.loss ≤
      t+(b.box.b+b.box.j-u)*P.H.natDegree)
    (enough : n + 262144*((W.seed+1)*b.nodeRank) + P.H.natDegree*LayerCard.cost b.box u W.seed ≤
       (W.seed+1)*moment b.box.b (P0_9_4_1.rawBase b+2300*P.H.natDegree-W.loss) 1 (131071+P.H.natDegree) 0) :
    ∃ f : Fin n → PhysicalRow, LinearIndependent Geom f ∧
      ∀ i, Source w P L b.box t (f i) ∧ seedDegree (f i)≤W.seed := by
  classical
  obtain ⟨V,hV,fit,dimV⟩ := ambient W
  letI : Module.Finite Geom V := hV
  have clear : Clearing b.box W.seed V := by
    intro α N D hd hn he
    rcases hC with hc|hc
    · rw [hc]
      obtain ⟨v,hv⟩ := Low6969FatBank24000Seed.proof27 b.box α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [Low6969FatBank24000.Caps27,Low6969FatBank24000.seedCap, hc] using (fit F m).1)⟩
    · rw [hc]
      obtain ⟨v,hv⟩ := Low6969FatBank32000Seed.proof27 b.box α N D hd hn he
      exact ⟨v,fun F m => hv F (by simpa only [Low6969FatBank32000.Caps27,Low6969FatBank32000.seedCap, hc] using (fit F m).1)⟩
  have nodeBound (i : I) : codimIn V (contactAt (embed (node i)) (embed (w i))) ≤ (W.seed+1)*b.nodeRank := by
    rcases hC with hc|hc
    · rw [hc]
      exact Low6969FatBank24000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [Low6969FatBank24000.Caps27, Low6969FatBank24000.seedCap,hc] using (fit F m).1)
    · rw [hc]
      exact Low6969FatBank32000Seed.contact_bound27 b _ _ _ hV (fun F m => by simpa only [Low6969FatBank32000.Caps27, Low6969FatBank32000.seedCap,hc] using (fit F m).1)
  refine PoleRanks.rank P L b.box w u W.seed t n _ hu V (fun q => LayerTests b.box (b.box.b+b.box.j-u) q.val (LayerCard.center b.box (b.box.b+b.box.j-u) q.val))
    (fun α => layer_tests b.box α (b.box.b+b.box.j-u) (Nat.sub_le ..) (LayerCard.center b.box _) (LayerCard.center_le b.box _)) clear ?_ nodeBound ?_
  · intro F m
    have h := fit F m
    exact ⟨h.1.1,h.1.2,fun e he => (h.2 e he).trans cut⟩
  · rw [dimV,volume W,LayerCard.debit _ _ _ huFull]
    exact enough
end
end Koala6971.TrimBank
end
-- Layer6971MomentLinear
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1_13_4_2 K1_13_4_2_1
open scoped BigOperators
set_option maxRecDepth 40000
theorem moment_linear (B c d : ℕ) :
    moment B c 1 d 0 = c*moment B 1 0 0 0 + moment B 0 1 0 0 + d*moment B 0 0 1 0 := by
  unfold moment jetSum
  simp only [zero_mul,one_mul,zero_add,add_zero,Finset.mul_sum,Finset.sum_add_distrib,mul_one]
theorem affine6789 (c d : ℕ) : moment 6789 c 1 d 0 = c*7471877640+11163118756200+d*21213217036380 := by
  rw [moment_linear,
    moment_eq 6789 1 0 0 0 7471877640 (by decide) (by decide +kernel),
    moment_eq 6789 0 1 0 0 11163118756200 (by decide) (by decide +kernel),
    moment_eq 6789 0 0 1 0 21213217036380 (by decide) (by decide +kernel)]
theorem affine6820 (c d : ℕ) : moment 6820 c 1 d 0 = c*7512946471+11226084124875+d*21445461275685 := by
  rw [moment_linear,
    moment_eq 6820 1 0 0 0 7512946471 (by decide) (by decide +kernel),
    moment_eq 6820 0 1 0 0 11226084124875 (by decide) (by decide +kernel),
    moment_eq 6820 0 0 1 0 21445461275685 (by decide) (by decide +kernel)]
end Koala6971.TrimBank
end
-- Layer6971Tropical
section
set_option Elab.async false
namespace Koala6971.DiscreteResultant
open Polynomial
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
def slopeValue (u v c i : ℕ) := (c + v - 1 - u*i)/v
def volumePrefix (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => volumePrefix v n + v n
theorem prefix_fin (v : ℕ → ℕ) (n : ℕ) :
    volumePrefix v n = ∑ i ∈ Finset.range n, v i := by
  induction n with
  | zero => simp [volumePrefix]
  | succ n ih => rw [volumePrefix, ih, Finset.sum_range_succ]
theorem sum_trim (v : ℕ → ℕ) (n k cap : ℕ) (hk : k≤n)
    (hv : ∀ (i : ℕ), k ≤ i → v i = 0) (value : volumePrefix v k = cap) :
    (∑ i : Fin n, v i.val) = cap := by
  rw [Fin.sum_univ_eq_sum_range, ← value, prefix_fin]
  symm
  apply Finset.sum_subset (Finset.range_mono hk)
  intro i _ hi
  exact hv i (by simpa using hi)
theorem determinant {R : Type*} [CommRing R] {N D : ℕ}
    (M : Matrix (Fin N) (Fin N) (Polynomial R)) (r c : Fin N → ℕ)
    (hm : ∀ i j, (Polynomial.X : Polynomial R)^(r i-c j) ∣ M i j)
    (hb : (∑ i, c i) + D ≤ ∑ i, r i) :
    (Polynomial.X : Polynomial R)^D ∣ M.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  let a (j : Fin N) := r (σ j)-c j
  have hp : (Polynomial.X : Polynomial R)^(∑ j, a j) ∣ ∏ j, M (σ j) j := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => hm (σ j) j)
  have hs : (∑ i, r i) ≤ (∑ j, c j) + ∑ j, a j := by
    rw [← Equiv.sum_comp σ r, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    dsimp [a]
    omega
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (show D ≤ ∑ j, a j by omega)).trans hp) _
end Koala6971.DiscreteResultant
end
