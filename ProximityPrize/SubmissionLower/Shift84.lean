import ProximityPrize.SubmissionLower.Binomial84
import ProximityPrize.SubmissionLower.Normalization84

/-! Raw shifted tests in the complete coefficient blocks, compressed along
the zeroth jet by triangular dependence of the moving residue. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
namespace Koala6984.Shift
open K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3 K1_13_4_2_3_1
open K1_13_4_2_3_2 (seedMap support_bounds cleared cleared_apply map_cleared grade_sub clearedFactor)
open scoped Polynomial BigOperators
open Finset
noncomputable section

abbrev M := SeedVar →₀ ℕ
private def active (F : PhysicalRow) (x y : ℕ) :=
  F.support.filter fun m => m (some 1) = x ∧ m (some 2) = y
private def coeff (F : PhysicalRow) (α : Geom) (i : ℕ) (m : M) : Polynomial Geom :=
  Polynomial.C (((F.coeff m).taylor α).coeff i) * Polynomial.X ^ m none
private def zeroth (m : M) := m (some 0)
private def eqn (a : Shape) (α : Geom) (N D : Polynomial Geom) (F : PhysicalRow)
    (x y i : ℕ) :=
  Fractional.cleared (a.b-y-x) N D (active F x y) zeroth (coeff F α i)
private theorem as_eqn (a : Shape) (α : Geom) (N D : Polynomial Geom) (F : PhysicalRow)
    (q : Fin (a.b+1)) (ix : Fin (a.b+a.j)) (s : Slot a q.val) :
    cleared a α N D q F (ix,s) =
    eqn a α N D F s.2.val s.1.val ix.val (q.val-s.1.val-s.2.val) := by
  classical
  rw [cleared_apply, eqn, Fractional.cleared, active, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  let k := q.val-s.1.val-s.2.val
  have he (t : ℕ) : Finsupp.single 0 t + Finsupp.single 1 (m (some 1)) +
      Finsupp.single 2 (m (some 2)) = exponent a q.val s ↔
      t = k ∧ m (some 1) = s.2.val ∧ m (some 2) = s.1.val := by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      have h2 := DFunLike.congr_fun h 2
      simp [Finsupp.add_apply,exponent] at h0 h1 h2
      exact ⟨h0,h1,h2⟩
    · rintro ⟨rfl,h1,h2⟩
      ext t
      fin_cases t <;> simp [Finsupp.add_apply,exponent,h1,h2,k]
  change (∑ t ∈ range (m (some 0) + 1),
    if Finsupp.single 0 t + Finsupp.single 1 (m (some 1)) +
      Finsupp.single 2 (m (some 2)) = exponent a q.val s then
      ((F.coeff m).taylor α).coeff ix.val • clearedFactor a N D m t else 0) = _
  simp only [he]
  by_cases h : m (some 1) = s.2.val ∧ m (some 2) = s.1.val
  · rw [ite_eq_left h, sum_eq_single k]
    · rw [ite_eq_left ⟨rfl,h⟩]
      have hsub : a.b - K1_13_4_2_3_2.grade m = a.b - s.1.val - s.2.val - zeroth m := by
        unfold K1_13_4_2_3_2.grade zeroth
        omega
      rw [clearedFactor,hsub,Polynomial.smul_eq_C_mul, map_natCast, coeff]
      unfold zeroth k
      ring
    · exact fun t _ hne => ite_eq_right fun ht => hne ht.1
    · intro hn
      have hlt : m (some 0) < k := by simpa [mem_range] using hn
      simp [h,clearedFactor,Nat.choose_eq_zero_of_lt hlt]
  · simp [h]

def count (a : Shape) (T q : ℕ) : ℕ := T-q-a.j
def span (a : Shape) (q C : ℕ) (s : Slot a q) : ℕ :=
  (C+1+(a.b-q)) - (q-s.1.val-s.2.val)
abbrev Stored (a : Shape) (T q C : ℕ) :=
  Σ s : Slot a q, Fin (count a T q) × Fin (span a q C s)
private theorem ix_bound (a : Shape) {T q : ℕ} (ht : T ≤ a.b+a.j) (s : Slot a q)
    (i : Fin (count a T q)) : weight (exponent a q s) + i.val < a.b+a.j := by
  have hv := i.isLt
  have h := s.2.isLt
  have h' := s.1.isLt
  simp only [count, Nat.lt_succ_iff, le_min_iff] at hv h h'
  simp [weight,exponent]
  omega

def test (a : Shape) (α : Geom) (N D : Polynomial Geom) (T : ℕ)
    (ht : T ≤ a.b+a.j) (q : Fin (a.b+1)) (C : ℕ) (x : Stored a T q.val C) :
    PhysicalRow →ₗ[Geom] Geom :=
  (Polynomial.lcoeff Geom x.2.2.val).comp
    ((LinearMap.proj (⟨weight (exponent a q.val x.1) + x.2.1.val, ix_bound a ht x.1 x.2.1⟩,x.1)).comp
      (cleared a α N D q))

private theorem block {a : Shape} {α : Geom} {N D : Polynomial Geom} {T C : ℕ}
    (ht : T ≤ a.b+a.j) {F : PhysicalRow}
    (hN : Polynomial.X ∣ N) (hnz : N ≠ 0) (hD : D.eval 0 ≠ 0)
    (hN1 : N.natDegree ≤ 1) (hD1 : D.natDegree ≤ 1)
    (hF : Caps a F) (hs : seedDegree F ≤ C)
    (hf : ∀ q : Fin (a.b+1), ∀ x : Stored a T q.val C, test a α N D T ht q C x F = 0)
    (q : ℕ) (hq : q ≤ a.b) (s : Slot a q) (i : ℕ) (hi : i < count a T q) :
    eqn a α N D F s.2.val s.1.val (weight (exponent a q s)+i) (q-s.1.val-s.2.val) = 0 := by
  induction q using Nat.strong_induction_on generalizing i with
  | ind q ih =>
    have h₁ := s.1.isLt
    have h₂ := s.2.isLt
    simp only [Nat.lt_succ_iff, le_min_iff] at h₁ h₂
    unfold eqn
    apply Fractional.short (C:=C) (L:=span a q C s) hN hnz hD hN1 hD1
    · intro m hm
      obtain ⟨hm,hx,hy⟩ := mem_filter.mp hm
      have hb := (support_bounds hF hm).1
      unfold zeroth
      unfold K1_13_4_2_3_2.grade at hb
      omega
    · intro m hm
      obtain ⟨hm,_,_⟩ := mem_filter.mp hm
      unfold coeff
      exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
        ((MvPolynomial.monomial_le_degreeOf _ hm).trans hs))
    · omega
    · unfold span
      omega
    · intro k hk
      let q' := k + s.1.val + s.2.val
      have hl : q' < q := by unfold q'; omega
      let s' : Slot a q' := ⟨⟨s.1.val, by simp only [Nat.lt_succ_iff,le_min_iff]; unfold q'; omega⟩,
        ⟨s.2.val,by simp only [Nat.lt_succ_iff,le_min_iff]; unfold q'; omega⟩⟩
      have h := ih q' hl (by omega) s' i (by unfold count at *; omega)
      have hw : weight (exponent a q' s') = weight (exponent a q s) := by
        simp [weight,exponent,s']
      have hk' : q'-s'.1.val-s'.2.val = k := by
        change q'-s.1.val-s.2.val = k
        unfold q'
        omega
      rw [hw,hk'] at h
      exact h
    · intro k hk
      have h := hf ⟨q,Nat.lt_succ_of_le hq⟩ ⟨s,⟨i,hi⟩,⟨k,hk⟩⟩
      change (cleared a α N D ⟨q,Nat.lt_succ_of_le hq⟩ F
        (⟨weight (exponent a q s)+i,ix_bound a ht s ⟨i,hi⟩⟩,s)).coeff k = 0 at h
      rw [as_eqn] at h
      exact h

theorem transport {a : Shape} {α : Geom} {N D : Polynomial Geom} {T C : ℕ}
    (ht : T ≤ a.b+a.j) {F : PhysicalRow}
    (hN : Polynomial.X ∣ N) (hnz : N ≠ 0) (hD : D.eval 0 ≠ 0)
    (hN1 : N.natDegree ≤ 1) (hD1 : D.natDegree ≤ 1)
    (hF : Caps a F) (hs : seedDegree F ≤ C)
    (hf : ∀ q : Fin (a.b+1), ∀ x : Stored a T q.val C, test a α N D T ht q C x F = 0)
    (q : Fin (a.b+1)) (s : Slot a q.val) (i : ℕ)
    (hi : i < count a T q.val)
    (hi' : weight (exponent a q.val s)+i < a.b+a.j) :
    localCoeff a α q.val (⟨weight (exponent a q.val s)+i,hi'⟩,s)
      (centered (seedMap N / seedMap D) F) = 0 := by
  have hd : seedMap D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2
    (by intro h; simp [h] at hD)
  apply (mul_eq_zero.mp (show seedMap D ^ (a.b - q.val) *
      localCoeff a α q.val (⟨weight (exponent a q.val s)+i,hi'⟩,s)
        (centered (seedMap N / seedMap D) F) = 0 from ?_)).resolve_left (pow_ne_zero _ hd)
  rw [← map_cleared hd hF q (⟨weight (exponent a q.val s)+i,hi'⟩,s), as_eqn]
  rw [block ht hN hnz hD hN1 hD1 hF hs hf q.val (Nat.le_of_lt_succ q.isLt) s i hi, map_zero]
/-- If all low total degrees vanished in a translated slice, every
remaining coefficient has a common denominator power in reverse order.
Its exponent takes account of the fixed first and second jet powers. -/
def Eligible (a : Shape) (T q z l : ℕ) (x : JetCoeff a q) : Prop :=
  l ≤ q ∧ (l = 0 ∨
    (x.1.val < weight (exponent a q x.2) - z) ∨
    (weight (exponent a q x.2) ≤ x.1.val ∧
      l + x.2.1.val + x.2.2.val + x.1.val + a.j ≤ T + weight (exponent a q x.2)))

theorem residual {a : Shape} {α : Geom} {N D : Polynomial Geom} {T C z l : ℕ}
    (ht : T ≤ a.b+a.j) {F : PhysicalRow}
    (hN : Polynomial.X ∣ N) (hnz : N ≠ 0) (hD : D.eval 0 ≠ 0)
    (hN1 : N.natDegree ≤ 1) (hD1 : D.natDegree ≤ 1)
    (hF : Caps a F) (hs : seedDegree F ≤ C)
    (hf : ∀ q : Fin (a.b+1), ∀ x : Stored a T q.val C, test a α N D T ht q C x F = 0)
    (q : Fin (a.b+1)) (x : JetCoeff a q.val)
    (hfree : x.1.val < weight (exponent a q.val x.2) - z →
      localCoeff a α q.val x (centered (seedMap N / seedMap D) F) = 0)
    (he : Eligible a T q.val z l x) :
    Fractional.Bundle D l (C+a.b-l) (N^q.val * cleared a α N D q F x) := by
  obtain ⟨hl,he⟩:=he
  have hd : seedMap D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).2
    (by intro h; simp [h] at hD)
  by_cases hu : x.1.val < weight (exponent a q.val x.2) - z
  · have hz := map_cleared (α:=α) (N:=N) hd hF q x
    rw [hfree hu,mul_zero] at hz
    have hz' : cleared a α N D q F x = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericSeed)).mp hz
    rw [hz',mul_zero]
    exact Fractional.Bundle.zero ..
  obtain ⟨ix,s⟩ := x
  have h₁ := s.1.isLt
  have h₂ := s.2.isLt
  have hq := q.isLt
  simp only [Nat.lt_succ_iff, le_min_iff] at h₁ h₂ hq
  let j := s.1.val + s.2.val
  let n := q.val-s.1.val-s.2.val
  have pe : j+n=q.val := by unfold j n; omega
  rw [as_eqn]
  have low (k:ℕ) (hk:k<l) :
      eqn a α N D F s.2.val s.1.val ix.val k = 0:=by
    obtain (h|h|⟨hw,hh⟩) := he
    · omega
    · exact (hu h).elim
    simp only at hw hh
    let q' := k + s.1.val + s.2.val
    let s' : Slot a q' := ⟨⟨s.1.val, by simp only [Nat.lt_succ_iff,le_min_iff]; unfold q'; omega⟩,
      ⟨s.2.val,by simp only [Nat.lt_succ_iff,le_min_iff]; unfold q'; omega⟩⟩
    have hw' : weight (exponent a q' s') = weight (exponent a q.val s) := by
      simp [weight,exponent,s']
    have hk' : q'-s'.1.val-s'.2.val = k := by
      change q'-s.1.val-s.2.val = k
      unfold q'
      omega
    have h := block ht hN hnz hD hN1 hD1 hF hs hf q' (by unfold q'; omega) s'
      (ix.val-weight (exponent a q.val s)) (by unfold q' count; omega)
    rw [hw',hk',Nat.add_sub_of_le hw] at h
    exact h
  have hn : n ≤ a.b-s.1.val-s.2.val:=by unfold n;omega
  have pack : Fractional.Bundle D l (C+(a.b-s.1.val-s.2.val)-l)
      (N^n * eqn a α N D F s.2.val s.1.val ix.val n):=by
    unfold eqn
    apply Fractional.common hN1 hD1 _ _ hn low
    · intro m hm
      obtain ⟨hm,hx,hy⟩ := mem_filter.mp hm
      have hb := (support_bounds hF hm).1
      unfold zeroth
      unfold K1_13_4_2_3_2.grade at hb
      omega
    · intro m hm
      obtain ⟨hm,_,_⟩ := mem_filter.mp hm
      unfold coeff
      exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
        ((MvPolynomial.monomial_le_degreeOf _ hm).trans hs))
  rw [show N^q.val=N^j*N^n by rw [←pow_add,pe],mul_assoc]
  have hp : (N^j).natDegree ≤ j :=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j hN1)
  by_cases hc : l ≤ n
  · exact pack.enlarge _ hp (by unfold j n at *;omega)
  · rw [low n (by omega),mul_zero,mul_zero]
    exact Fractional.Bundle.zero ..

end
end Koala6984.Shift
