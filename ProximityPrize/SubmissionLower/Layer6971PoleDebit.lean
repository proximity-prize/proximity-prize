import ProximityPrize.SubmissionLower.Fast050

set_option Elab.async true
-- merged module: Layer6971PolePower
section
set_option Elab.async true

namespace Koala6971.PolePower
noncomputable section
open K1_13_4_2_3 (canonical)
open K1_13_4_2_3_1 (grade weight Jets Exp probe grade_probe_iff canonical_C)
open scoped BigOperators
set_option maxHeartbeats 2000000

def gradeLength (B J u q : ℕ) := B + J - min u (B-q)

/-- For the bank restricted to multiples of X^u, each homogeneous jet grade
admits fewer scalar tests.  The high grades keep their min(B-q,u) reduction. -/
theorem bank_divides {R : Type*} [CommRing R] (B J u : ℕ) (hu : u ≤ B+J)
    (G : Fin (B+1) → Jets (Polynomial R))
    (hg : ∀ q e, e ∈ (G q).support → grade e = q.val ∧ weight e ≤ J)
    (htests : ∀ q e i, i < gradeLength B J u q.val - q.val →
      probe q.val e i (G q) = 0) :
    (MvPolynomial.C ((Polynomial.X : Polynomial R) ^ (B+J)) : Jets (Polynomial R)) ∣
    canonical Polynomial.X
      (MvPolynomial.C ((Polynomial.X : Polynomial R)^u) * ∑ q, G q) := by
  let x : Polynomial R := Polynomial.X
  let C : Polynomial R →+* Jets (Polynomial R) := MvPolynomial.C
  have each (q : Fin (B+1)) :
      C (x^(B+J-u)) ∣ canonical x (G q) := by
    have hq := q.isLt
    have lowering : min u (B-q.val) ≤ B-q.val := min_le_right _ _
    have small : min u (B-q.val) ≤ u := min_le_left _ _
    have hs : ∀ e ∈ (G q).support, grade e = q.val ∧
        q.val + weight e ≤ gradeLength B J u q.val := by
      intro e he
      obtain ⟨gr,wt⟩ := hg q e he
      exact ⟨gr, by unfold gradeLength; omega⟩
    have hG := (grade_probe_iff q.val (gradeLength B J u q.val) (G q) hs
      (by unfold gradeLength; omega)).2 (htests q)
    exact (map_dvd C (pow_dvd_pow x
      (show B+J-u ≤ gradeLength B J u q.val by unfold gradeLength; omega))).trans hG
  have hsum : C (x^(B+J-u)) ∣ ∑ q, canonical x (G q) :=
    Finset.dvd_sum (fun q _ => each q)
  have heq : C (x^(B+J)) = C (x^u)*C (x^(B+J-u)) := by
    rw [← map_mul, ← pow_add, show u+(B+J-u)=B+J by omega]
  change C (x^(B+J)) ∣ canonical x (C (x^u) * ∑ q, G q)
  rw [map_mul, map_sum, show canonical x (C (x^u)) = C (x^u) from canonical_C _ _, heq]
  exact mul_dvd_mul_left _ hsum

end
end Koala6971.PolePower
#print axioms Koala6971.PolePower.bank_divides

end

-- merged module: Layer6971PoleTests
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

open Koala6971.PolePower (gradeLength)
abbrev SmallerTests (a : Shape) (u q : ℕ) := Fin (gradeLength a.b a.j u q - q) × Slot a q

theorem reduced_tests (a : Shape) (α : Geom) (u : ℕ) :
    ∃ w : ∀ q : Fin (a.b+1), SmallerTests a u q.val → JetCoeff a q.val → Geom,
      ∀ G : RawRow, (∀ e ∈ G.support, admissible a e) →
      (∀ (q : Fin (a.b+1)) (i : SmallerTests a u q.val), dot a α q.val (w q i) G = 0) →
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

  refine ⟨fun q i c => probe q.val (exponent a q.val i.2) i.1.val (term a q.val c), ?_⟩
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

  have hgrade (q : Fin (a.b+1)) (e : Exp) (he : e ∈ (part q.val (F G)).support) :
      grade e = q.val ∧ q.val+weight e ≤ gradeLength a.b a.j u q.val := by
    obtain ⟨hg,hw,_⟩ := part_cap hcap he
    have hq := q.isLt
    have hz := min_le_right u (a.b-q.val)
    exact ⟨hg, by unfold gradeLength; omega⟩
  have hdot (q : Fin (a.b+1)) (i : SmallerTests a u q.val) :
      probe q.val (exponent a q.val i.2) i.1.val (part q.val (F G)) = 0 := by
    let j : Fin (a.b+a.j-q.val) := ⟨i.1.val,by
      have hi := i.1.isLt
      unfold gradeLength at hi
      omega⟩
    have hd : probe q.val (exponent a q.val i.2) j.val (part q.val (F G)) =
       dot a α q.val (fun c => probe q.val (exponent a q.val i.2) j.val (term a q.val c)) G := by
      rw [probe_trunc _ (fun _ he => part_cap hcap he), probe_sum, dot]
      apply Finset.sum_congr rfl
      intro c _
      rw [probe_term_map, coeff_part, slot_grade a q.val c.2, ite_eq_left rfl, hF, localCoeff, mul_comm]
    exact hd.trans (hall q i)
  have each (q : Fin (a.b+1)) :
      MvPolynomial.C ((Polynomial.X : Polynomial GenericSeed) ^ (a.b+a.j-u)) ∣
        part q.val (canonical Polynomial.X (F G)) := by
    have hq := q.isLt
    have hz := min_le_right u (a.b-q.val)
    have hu := min_le_left u (a.b-q.val)
    rw [part_canonical]
    have hle : a.b+a.j-u ≤ gradeLength a.b a.j u q.val := by unfold gradeLength; omega
    apply (map_dvd (MvPolynomial.C : Polynomial GenericSeed →+* RawRow)
      (pow_dvd_pow Polynomial.X hle)).trans
    apply (grade_probe_iff _ _ _ (hgrade q) (by unfold gradeLength; omega)).2
    intro e i hi
    let P := part q.val (F G)
    by_cases he : ∃ s : Slot a q.val, exponent a q.val s = e
    · obtain ⟨c,rfl⟩ := he
      exact hdot q (⟨i,hi⟩,c)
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
#print axioms K1_13_4_2_3_1.reduced_tests

end

-- merged module: Layer6971PoleDebit
section
set_option Elab.async true
namespace Koala6971.PolePower
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open K1_13_4_2_3_1 (SmallerTests reduced_tests)
open scoped Polynomial BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def shorter (a : Shape) (u : ℕ) : Shape := ⟨a.b+a.j-u,0,0⟩
def debit (a : Shape) (u C : ℕ) :=
  ∑ q ∈ Finset.range (a.b+1),
    (gradeLength a.b a.j u q-q) * gradeCount a q * (C+1+(a.b-q))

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

theorem simple_debit {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C : ℕ) (V : Submodule Geom PhysicalRow) [Module.Finite Geom V]
    (clear : Clearing a C V) (α : Geom) (hr : P.H.IsRoot α)
    (hs : P.H.derivative.eval α ≠ 0) :
    codimIn V (poleCondition P L (shorter a u) (localPole α)) ≤ debit a u C := by
  classical
  obtain ⟨N,D,hD,hn,hd,hnorm⟩ := normalization P L α hr hs
  obtain ⟨w,hw⟩ := reduced_tests a α u
  obtain ⟨p,hp⟩ := clear α N D hD hn hd
  let W := poleCondition P L (shorter a u) (localPole α)
  let E := ∀ q : Fin (a.b+1), (SmallerTests a u q.val × Fin (C+1+(a.b-q.val))) → Geom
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
  have hdim : Module.finrank Geom E = debit a u C := by
    unfold E debit
    rw [Module.finrank_pi_fintype]
    have hslot (q : ℕ) : Fintype.card (Slot a q) = gradeCount a q := by
      simp only [Slot, gradeCount, Fintype.card_sigma, Fintype.card_fin]
      exact Fin.sum_univ_eq_sum_range (fun e : ℕ => min (q-e) (a.j-2*e)+1) _
    simp only [Module.finrank_pi, SmallerTests, Fintype.card_prod, Fintype.card_fin, hslot]
    exact Fin.sum_univ_eq_sum_range
      (fun q => (gradeLength a.b a.j u q-q)*gradeCount a q*(C+1+(a.b-q))) _
  change codimIn V W ≤ _
  unfold codimIn
  omega

theorem separable_debit {Γ s} (P : PoleData Γ s) (L : ResidueChart P) (a : Shape)
    (u C : ℕ) (V : Submodule Geom PhysicalRow) [hV : Module.Finite Geom V]
    (clear : Clearing a C V) (hsep : P.H.Separable) :
    codimIn V (poleCondition P L (shorter a u) (liftX P.H)) ≤ P.H.natDegree * debit a u C := by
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
  have hlocal (α : Geom) (hα : α ∈ T) : codimIn V (W α) ≤ debit a u C := by
    apply simple_debit P L a u C V clear α (hroot α hα)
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
  have hdim := codim_finset_inf_le V T W (debit a u C) hlocal
  rw [hcard] at hdim
  exact (codim_antitone V hsub).trans hdim
end
end Koala6971.PolePower
#print axioms Koala6971.PolePower.separable_debit

end
