import ProximityPrize.SubmissionLower.Count7101

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
/- SlabBlock71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slab7101
open Filtration Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] {S : Set (Fin (3+1) → F)} {h p : Form F 3}
variable {k : ℕ}
def Block (k : ℕ) (S : Set (Fin (3+1) → F)) (h : Form F 3) : Prop :=
  h ≠ 0 ∧ ∀ (j : ℕ), j < 2130706433 → ∀ p : Form F 3, cap 3300 8082 p →
    (∀ z ∈ S, p ∈ thick z (j+1)) → h^(j+1-k) ∣ p
theorem Block.first (hk : k ≤ 1800) (hh : Block k S h) : common S 3300 8082 (k+1) h := by
  intro p hp hv
  have he := hh.2 k (by omega) p hp hv
  rwa [show k+1-k=1 by omega,pow_one] at he
theorem Block.degree (hk : k ≤ 1800) (hh : Block k S h) (hp : p≠0) (hc : cap 3300 8082 p)
    (hv : ∀ z ∈ S, p ∈ thick z (k+1)) : h.totalDegree ≤ 8082 :=
  (totalDegree_le_of_dvd_of_isDomain (hh.first hk _ hc hv) hp).trans (degree_le hc.1)
variable [CharP F 2130706433]
theorem maximal (hk : k ≤ 1800) (hp : p≠0) (hc : cap 3300 8082 p) (hv : ∀ z ∈ S, p ∈ thick z (k+1)) :
    ∃ h, Block k S h ∧ ∀ v, Prime v → common S 3300 8082 (k+1) v → v ∣ h := by
  let P : ℕ → Prop := fun n => ∃ h, Block k S h ∧ h.totalDegree=n
  have h0 : P 0 := by
    refine ⟨1,⟨one_ne_zero,?_⟩,totalDegree_one⟩
    intro j hj q hq hx
    rw [one_pow]; exact one_dvd _
  obtain ⟨h,hh,he⟩ := Nat.findGreatest_spec (by decide : 0 ≤ 8082) h0
  refine ⟨h,hh,?_⟩
  intro v hprime hvv
  by_contra hn
  have hrel : IsRelPrime v h := by
    refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hprime.ne_zero).mpr ?_
    intro d hd hd' hdpr
    exact hn ((hdpr.irreducible.associated_of_dvd hprime.irreducible hd).dvd_iff_dvd_left.mp hd')
  have hsmall := (totalDegree_le_of_dvd_of_isDomain (hvv _ hc hv) hp).trans (degree_le hc.1)
  obtain ⟨i,hi⟩ := prime_var hprime
  have hpi := active_partial (by omega : v.totalDegree < 2130706433) hi
  have hu : Block k S (v*h) := by
    refine ⟨mul_ne_zero hprime.ne_zero hh.1,?_⟩
    intro j hj q hq hx
    rw [mul_pow]
    exact hrel.pow.mul_dvd (buffered hq hprime hpi hvv hj hx) (hh.2 j hj q hq hx)
  have hl : Nat.findGreatest P 8082 < (v*h).totalDegree := by
    rw [totalDegree_mul_of_isDomain hprime.ne_zero hh.1,←he]
    have := prime_degree hprime
    omega
  exact Nat.findGreatest_is_greatest hl (hu.degree hk hp hc hv) ⟨_,hu,rfl⟩
variable [Infinite F] {ι : Type*} [Fintype ι] {x : ι ↪ F} {y : ι → F} {a : F} {d : ℕ}
variable (hn : Fintype.card ι = 262144) (ha : ∀ i, x i ≠ a)
  (hz : realized x y a d 178460 S) (hd : d ≤ 131072) (hk : k ≤ 1800)
attribute [local irreducible] srcCost layers
theorem sum_vol (w q k M : ℕ) :
    ∑ j ∈ range (k+M), Filtration.volume 3 3300 8082 w q (j+1-k) =
    k * srcCost 3 3300 8082 1 0 + ∑ j ∈ range M, Filtration.volume 3 3300 8082 w q (j+1) := by
  rw [sum_range_add]
  congr 1
  · rw [sum_congr rfl (g:=fun _ => srcCost 3 3300 8082 1 0) (fun j hj => by
      have h := mem_range.mp hj
      rw [show j+1-k=0 by omega]
      simp [Filtration.volume]),sum_const,card_range,smul_eq_mul]
  apply sum_congr rfl
  intro j hj
  rw [show k+j+1-k=j+1 by omega]
end Koala73.Slab7101
end
end

