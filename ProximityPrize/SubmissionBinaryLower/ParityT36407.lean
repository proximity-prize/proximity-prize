import ProximityPrize.SubmissionBinaryLower.B6401SmallAlg
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ParityT3
open Polynomial B6401ContactKerD B6401KerDOrders B6401KerD2 B6401SmallAlg
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 600000
local notation (priority := high) "X" => Polynomial.X

/-- Strengthen the leading-coefficient charge in the degree-eight gcd branch. -/
def charge (d₂ dg d₁ r : ℕ) : ℕ :=
  if d₂=8 ∧ dg=8 ∧ d₁=9 then max (r-dg) (r%2) else r-dg

theorem charge_eq_sub_of_ge (d₂ dg d₁ r : ℕ) (h : dg≤r) :
    charge d₂ dg d₁ r = r-dg := by
  unfold charge
  split_ifs with shape
  · rw [max_eq_left]
    have hd := shape.2.1
    rcases eq_or_lt_of_le h with he | hl
    · omega
    · omega
  · rfl

theorem charge_grows (d₂ dg d₁ r₀ r₁ step : ℕ) (hr : r₀≤r₁) (hc : step=r₁-r₀)
    (hinge : 0<step → dg≤r₀) :
    charge d₂ dg d₁ r₀+step≤charge d₂ dg d₁ r₁ := by
  by_cases zero : step=0
  · have eq : r₀=r₁ := by omega
    rw [zero,add_zero,eq]
  · have lo := hinge (Nat.pos_of_ne_zero zero)
    rw [charge_eq_sub_of_ge _ _ _ _ lo,charge_eq_sub_of_ge _ _ _ _ (lo.trans hr)]
    omega

private theorem content_zero_order {F : Type*} [Field F] (x y : F) (p : F[X])
    (nonroot : p.eval x≠0) :
    biMult x y (C p : BiPoly F)=0 := by
  by_contra! nz
  have low := biMultGE_biMult x y (C p : BiPoly F)
  have h := low 0 0 (by simpa using Nat.pos_of_ne_zero nz)
  have eq : ((shiftBi x y (C p : BiPoly F)).coeff 0).coeff 0=p.eval x := by
    unfold shiftBi
    rw [Polynomial.map_C,Polynomial.C_comp,Polynomial.coeff_C_zero]
    change (p.comp (C x+Polynomial.X)).coeff 0=p.eval x
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp]
    simp
  exact nonroot (eq ▸ h)

/-- The same leading coefficient pays for the excess order and for odd fitted multiplicities. -/
theorem leading_budget {F J : Type*} [Field F] [CharP F 2] [Fintype J] [DecidableEq J]
    (w : ℕ) (x : J ↪ F) (y : J → F) (k : J → ℕ) (p : F[X]) (g₀ : BiPoly F)
    (hp : p≠0) (hg₀ : g₀≠0)
    (even : ∀ j i, (g₀.coeff j).coeff i≠0 → i%2=0 ∧ j%2=0) :
    let g := C p*g₀
    let r (i : J) := min (2*k i) (biMult (x i) (y i) g)
    (∑ i, max (r i-g.natDegree) (r i%2)) ≤ wdegBi w g-g.natDegree*w := by
  intro g r
  have hg : g≠0 := mul_ne_zero (C_ne_zero.mpr hp) hg₀
  have lc : g.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hg
  have squareOrder i := biMult_even_of_in_X2_Y2 (x i) (y i) g₀ even
  have point i (_ : i∈(Finset.univ : Finset J)) :
      (X-C (x i))^max (r i-g.natDegree) (r i%2) ∣ g.leadingCoeff := by
    rcases le_total (r i-g.natDegree) (r i%2) with h | h
    · rw [max_eq_right h]
      by_cases par : r i%2=0
      · rw [par,pow_zero]
        exact one_dvd _
      · have root : p.eval (x i)=0 := by
          by_contra nonroot
          have hc := content_zero_order (x i) (y i) p nonroot
          have hmul := biMult_mul (x i) (y i) (C_ne_zero.mpr hp) hg₀
          change biMult (x i) (y i) g = _ at hmul
          rw [hc,zero_add] at hmul
          unfold r at par
          rw [hmul] at par
          have evenOrder := squareOrder i
          omega
        have one : r i%2=1 := by omega
        rw [one,pow_one]
        change X-C (x i) ∣ (C p*g₀).leadingCoeff
        rw [leadingCoeff_mul,leadingCoeff_C]
        exact dvd_mul_of_dvd_left (dvd_iff_isRoot.mpr root) _
    · rw [max_eq_left h]
      apply pow_dvd_leadingCoeff_of_biMultGE (x i) (y i) g _ _ rfl
      intro a b hab
      exact biMultGE_biMult _ _ _ a b (hab.trans_le (Nat.min_le_right _ _))
  have wd : g.leadingCoeff.natDegree≤wdegBi w g-g.natDegree*w := by
    have hnz := leadingCoeff_ne_zero.mpr lc
    have h := (wdegBi_le_iff w _ g).mp le_rfl g.natDegree _ hnz
    omega
  exact (sum_ord_univariate_le x Finset.univ g.leadingCoeff lc _ point).trans wd

end ProximityPrize.SubmissionBinaryLower.B6407ParityT3
