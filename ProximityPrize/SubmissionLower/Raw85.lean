import ProximityPrize.SubmissionLower.Link09Pole

/-! The zeroth-jet shift leaves both positive jet exponents unchanged.
For weights above a fixed threshold, we can pay for Taylor tests on the
physical polynomial directly. These tests need no denominator padding. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Koala6985.Raw
open K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open K1_13_4_2_3_2 (seedMap support_bounds cleared cleared_apply map_cleared grade_sub)
open scoped Polynomial BigOperators
noncomputable section

def thresh (_ : Shape) (_ t : ℕ) := t
abbrev Free (a : Shape) (q t : ℕ) :=
  Σ s : Slot a q, Fin (weight (exponent a q s) - thresh a q t)

def rawTest (a : Shape) (α : Geom) (q t C : ℕ)
    (x : Free a q t) (u : Fin (C+1)) : PhysicalRow →ₗ[Geom] Geom :=
  ((Polynomial.lcoeff Geom x.2.val).comp (Polynomial.taylor α)).comp
    ((MvPolynomial.lcoeff (Polynomial Geom) ((exponent a q x.1).optionElim u.val)).restrictScalars Geom)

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

theorem transport {a : Shape} {α : Geom} {t C : ℕ} {F : PhysicalRow} {N D : Polynomial Geom}
    (hD : D ≠ 0) (hF : Caps a F) (hs : seedDegree F ≤ C)
    (hf : ∀ q : Fin (a.b+1), ∀ x : Free a q.val t, ∀ u : Fin (C+1), rawTest a α q.val t C x u F = 0)
    (q : Fin (a.b+1)) (s : Slot a q.val) (i : ℕ)
    (hi : i < weight (exponent a q.val s) - thresh a q.val t) (hi' : i < a.b+a.j) :
    localCoeff a α q.val (⟨i,hi'⟩,s) (centered (seedMap N / seedMap D) F) = 0 := by
  classical
  have hd : seedMap D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2 hD
  unfold thresh at hi
  apply (mul_eq_zero.mp (show seedMap D ^ (a.b - q.val) *
      localCoeff a α q.val (⟨i,hi'⟩,s) (centered (seedMap N / seedMap D) F) = 0 from ?_)).resolve_left
    (pow_ne_zero _ hd)
  rw [← map_cleared hd hF q (⟨i,hi'⟩,s)]
  suffices h : cleared a α N D q F (⟨i,hi'⟩,s) = 0 by rw [h, map_zero]
  rw [cleared_apply]
  refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k hk => ?_
  split
  next he =>
    obtain ⟨hb,hj,ht,_⟩ := support_bounds hF hm
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hq := grade_sub hb hk' he
    let r : Fin (a.b+1) := ⟨K1_13_4_2_3_2.grade m, by omega⟩
    have hqr : q.val ≤ r.val := by dsimp [r]; omega
    let u : Fin (C+1) := ⟨m none, Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support none hm).trans hs)⟩
    obtain ⟨s',hs'⟩ := slot_of_exp a r.val m.some rfl hj ht
    have hw : weight (exponent a q.val s) = weight (exponent a r.val s') := by
      change Finsupp.single 0 k + Finsupp.single 1 (m (some 1)) + Finsupp.single 2 (m (some 2)) =
        exponent a q.val s at he
      rw [← he,hs']
      simp [weight, Finsupp.add_apply]
    have hi'' : i < weight (exponent a r.val s') - thresh a r.val t := by
      rw [thresh, ← hw]
      exact hi
    have hf' := hf r ⟨s',⟨i,hi''⟩⟩ u
    change ((F.coeff ((exponent a r.val s').optionElim (m none))).taylor α).coeff i = 0 at hf'
    rw [hs'] at hf'
    have hopt : m.some.optionElim (m none) = m := by simp
    rw [hopt] at hf'
    simp [hf']
  · rfl
end
end Koala6985.Raw
