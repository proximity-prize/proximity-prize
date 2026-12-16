import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial

abbrev Ext (L : Type) [Field L] := AlgebraicClosure (FractionRing L[X])

def emb (L : Type) [Field L] : L[X] →+* Ext L :=
  (algebraMap (FractionRing L[X]) (Ext L)).comp (algebraMap L[X] (FractionRing L[X]))

structure Measure (L : Type) [Field L] where
  val : Ext L → ℝ
  prod : ∀ {u v : Ext L}, u ≠ 0 → v ≠ 0 → val (u*v) = val u + val v
  add : ∀ {u v : Ext L} {s : ℝ}, (u = 0 ∨ s ≤ val u) → (v = 0 ∨ s ≤ val v) →
    (u+v = 0 ∨ s ≤ val (u+v))
  pol : ∀ {p : L[X]}, p ≠ 0 → val (emb L p) = (p.rootMultiplicity 0 : ℝ)


private theorem emb_inj (L : Type) [Field L] : Function.Injective (emb L) :=
  (algebraMap (FractionRing L[X]) (Ext L)).injective.comp
    (IsFractionRing.injective L[X] (FractionRing L[X]))

private theorem valuation_of_X (L : Type) [Field L] :
    ∃ B : ValuationSubring (Ext L), B.valuation (emb L X) < 1 ∧
      ∀ p : L[X], B.valuation (emb L p) ≤ 1 := by
  let f := (emb L).rangeRestrict
  have hn : ¬ IsUnit (f X) := by
    intro h
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨p, rfl⟩ := (emb L).rangeRestrict_surjective y
    apply not_isUnit_X (R := L)
    refine isUnit_iff_exists_inv.mpr ⟨p, emb_inj L ?_⟩
    rw [map_mul, map_one]
    exact congrArg Subtype.val hy
  let I := Ideal.span ({f X} : Set (emb L).range)
  obtain ⟨B,hA,hB⟩ := I.image_subset_nonunits_valuationSubring (Ideal.span_singleton_ne_top hn)
  refine ⟨B, (B.mem_nonunits_iff).mp (hB ⟨f X, Ideal.subset_span (by simp), rfl⟩), ?_⟩
  exact fun p => (B.valuation_le_one_iff _).mpr (hA ⟨p, rfl⟩)

section
variable {L : Type} [Field L] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation (Ext L) Γ)

private theorem valuation_of_poly (h : v (emb L X) < 1)
    (bd : ∀ p : L[X], v (emb L p) ≤ 1) (p : L[X]) (hp : p ≠ 0) :
    v (emb L p) = v (emb L X) ^ p.rootMultiplicity 0 := by
  obtain ⟨q,e,nd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [map_zero, sub_zero] at e nd
  have hn : q.coeff 0 ≠ 0 := mt X_dvd_iff.mpr nd
  have hc : v (emb L (C (q.coeff 0))) = 1 := by
    refine le_antisymm (bd _) ?_
    have f := mul_le_mul_of_nonneg_left (bd (C (q.coeff 0)⁻¹))
      (show 0 ≤ v (emb L (C (q.coeff 0))) from zero_le)
    rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hn,
      map_one, map_one, map_one, mul_one] at f
    exact f
  have hq : v (emb L q) = 1 := by
    apply Eq.trans _ hc
    apply v.map_eq_of_sub_lt
    rw [hc, ← map_sub]
    obtain ⟨r, hr⟩ := X_dvd_sub_C (p := q)
    rw [hr, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (bd r)) h
  calc v (emb L p)
      _ = v (emb L (X ^ (p.rootMultiplicity 0) * q)) := congrArg (fun p => v (emb L p)) e
      _ = _ := by rw [map_mul, map_pow, map_mul, map_pow, hq, mul_one]
end

private def Represents {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (g u : Γ) (r : ℝ) : Prop :=
  ∃ (m : ℕ) (z : ℤ), 0 < m ∧ u^m = g^z ∧ r * m = z

section
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {g u v : Γ} {r s : ℝ}

private theorem Represents.compare (hg : 0 < g) (ht : g < 1)
    (hu : Represents g u r) (hv : Represents g v s) (h : u ≤ v) : s ≤ r := by
  obtain ⟨m,z,hm,hu,hr⟩ := hu
  obtain ⟨n,w,hn,hv,hs⟩ := hv
  have hp : g ^ (z * n) ≤ g ^ (w * m) := by
    rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ← hu, ← hv,
      ← pow_mul, ← pow_mul, Nat.mul_comm n m]
    exact pow_le_pow_left₀ zero_le h _
  have hz : (w:ℝ) * m ≤ (z:ℝ) * n := by
    exact_mod_cast (zpow_le_zpow_iff_right_of_lt_one₀ hg ht).mp hp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m * (n:ℝ) by positivity)
  rw [← hs, ← hr] at hz
  linarith

private theorem Represents.product (hg : 0 < g)
    (hu : Represents g u r) (hv : Represents g v s) : Represents g (u*v) (r+s) := by
  obtain ⟨m,z,hm,hu,hr⟩ := hu
  obtain ⟨n,w,hn,hv,hs⟩ := hv
  refine ⟨m*n,z*n+w*m,Nat.mul_pos hm hn,?_,?_⟩
  · rw [mul_pow, zpow_add₀ hg.ne', zpow_mul, zpow_mul, zpow_natCast,
      zpow_natCast, ← hu, ← hv, ← pow_mul, ← pow_mul, Nat.mul_comm n m]
  · push_cast
    rw [← hr, ← hs]
    ring
end

section
variable {L : Type} [Field L] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation (Ext L) Γ)

private theorem valuation_fraction (h : v (emb L X) < 1)
    (bd : ∀ p : L[X], v (emb L p) ≤ 1) (u : Ext L) (hu : u ≠ 0) :
    ∃ r : ℝ, Represents (v (emb L X)) (v u) r := by
  obtain ⟨m, t, hm, _, hv⟩ := v.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := FractionRing L[X]) u)
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective L[X] t
  have pq : p ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_div] at hv
    exact (pow_ne_zero m ((v.ne_zero_iff).mpr hu)) hv
  have qq : q ≠ 0 := nonZeroDivisors.ne_zero hq
  let z : ℤ := (p.rootMultiplicity 0 : ℤ) - q.rootMultiplicity 0
  refine ⟨(z : ℝ) / m, m, z, hm, ?_, div_mul_cancel₀ _ (by positivity)⟩
  rw [hv, map_div₀, map_div₀]
  change v (emb L p) / v (emb L q) = _ ^ ((p.rootMultiplicity 0:ℤ) - q.rootMultiplicity 0)
  rw [zpow_sub₀, zpow_natCast, zpow_natCast, valuation_of_poly v h bd p pq,
    valuation_of_poly v h bd q qq]
  apply (v.ne_zero_iff).mpr
  intro hx
  exact X_ne_zero (emb_inj L (hx.trans (map_zero _).symm))
end

theorem measure_exists (L : Type) [Field L] [CharP L 2] : Nonempty (Measure L) := by
  classical
  obtain ⟨B,h,bd⟩ := valuation_of_X L
  let v := B.valuation
  let g := v (emb L X)
  have hg : 0 < g := by
    refine pos_of_ne_zero ((v.ne_zero_iff).mpr ?_)
    intro hx
    exact X_ne_zero (emb_inj L (hx.trans (map_zero _).symm))
  have spec : ∀ u : Ext L, ∃ r : ℝ, u ≠ 0 → Represents g (v u) r := by
    intro u
    by_cases hn : u ≠ 0
    · obtain ⟨r, hr⟩ := valuation_fraction v h bd u hn
      exact ⟨r,fun _ => hr⟩
    · exact ⟨0,fun h => False.elim (hn h)⟩
  choose ord ho using spec
  have uniq {u : Ext L} {a : ℝ} (hu : u ≠ 0) (ha : Represents g (v u) a) : ord u = a :=
    le_antisymm (Represents.compare hg h ha (ho u hu) le_rfl)
      (Represents.compare hg h (ho u hu) ha le_rfl)
  refine ⟨⟨ord, ?_, ?_, ?_⟩⟩
  · intro u z hu hz
    refine uniq (mul_ne_zero hu hz) ?_
    rw [map_mul]
    exact Represents.product hg (ho u hu) (ho z hz)
  · intro u z s hu hz
    rcases hu with rfl | hu
    · simpa only [zero_add] using hz
    rcases hz with rfl | hz
    · simp only [add_zero]
      exact Or.inr hu
    by_cases hz0 : z = 0
    · rw [hz0, add_zero]
      exact Or.inr hu
    by_cases hu0 : u = 0
    · rw [hu0, zero_add]
      exact Or.inr hz
    by_cases he : u+z = 0
    · exact Or.inl he
    right
    rcases v.map_add' u z with hw|hw
    · exact le_trans hu (Represents.compare hg h (ho _ he) (ho _ hu0) hw)
    · exact le_trans hz (Represents.compare hg h (ho _ he) (ho _ hz0) hw)
  · intro p hp
    apply uniq
    · intro he
      exact hp (emb_inj L (he.trans (map_zero _).symm))
    refine ⟨1,p.rootMultiplicity 0,one_pos,?_,?_⟩
    · rw [pow_one, zpow_natCast]
      exact valuation_of_poly v h bd p hp
    · simp

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end

