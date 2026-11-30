import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic
import CompPoly.ToMathlib.Polynomial.BivariateMultiplicity
set_option Elab.async false

-- merged module P64SubstitutionVanish
section Merged_P64SubstitutionVanish
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower
namespace BCHKSSubstitutionVanish

noncomputable def specializeZ {F : Type*} [Field F]
    (Q : Polynomial (Polynomial (Polynomial F))) (z : F) :
    Polynomial (Polynomial F) :=
  Polynomial.map (Polynomial.mapRingHom (Polynomial.evalRingHom z)) Q

noncomputable def triEval {F : Type*} [Field F]
    (Q : Polynomial (Polynomial (Polynomial F))) (z : F) (P : Polynomial F) :
    Polynomial F := Polynomial.eval P (specializeZ Q z)

lemma map_comp_X_add_C {F : Type*} [Field F]
    (A : Polynomial (Polynomial F)) (x : Polynomial F) (z : F) :
    Polynomial.map (Polynomial.evalRingHom z)
        (A.comp (Polynomial.X + Polynomial.C x)) =
      (Polynomial.map (Polynomial.evalRingHom z) A).comp
        (Polynomial.X + Polynomial.C (Polynomial.eval z x)) := by
  rw [Polynomial.map_comp]
  simp

lemma specializeZ_shift {F : Type*} [Field F]
    (Q : Polynomial (Polynomial (Polynomial F))) (x y : Polynomial F) (z : F) :
    specializeZ (Polynomial.Bivariate.shift Q x y) z =
      Polynomial.Bivariate.shift (specializeZ Q z)
        (Polynomial.eval z x) (Polynomial.eval z y) := by
  induction Q using Polynomial.induction_on' with
  | add Q R hQ hR =>
      calc
        specializeZ (Polynomial.Bivariate.shift (Q + R) x y) z =
            specializeZ (Polynomial.Bivariate.shift Q x y) z +
              specializeZ (Polynomial.Bivariate.shift R x y) z := by
                simp [Polynomial.Bivariate.shift, specializeZ]
        _ = Polynomial.Bivariate.shift (specializeZ Q z)
              (Polynomial.eval z x) (Polynomial.eval z y) +
            Polynomial.Bivariate.shift (specializeZ R z)
              (Polynomial.eval z x) (Polynomial.eval z y) := by rw [hQ, hR]
        _ = Polynomial.Bivariate.shift (specializeZ (Q + R) z)
              (Polynomial.eval z x) (Polynomial.eval z y) := by
                simp [Polynomial.Bivariate.shift, specializeZ]
  | monomial n A =>
      simp [Polynomial.Bivariate.shift, specializeZ, Polynomial.monomial_comp,
        Polynomial.map_monomial, map_comp_X_add_C]


lemma comp_eval_eq_shift_eval_tail {F : Type*} [Field F]
    (B : Polynomial (Polynomial F)) (P : Polynomial F) (ω y : F) :
    (Polynomial.eval P B).comp (Polynomial.X + Polynomial.C ω) =
      Polynomial.eval (P.comp (Polynomial.X + Polynomial.C ω) - Polynomial.C y)
        (Polynomial.Bivariate.shift B ω y) := by
  induction B using Polynomial.induction_on' with
  | add B C hB hC =>
      calc
        (Polynomial.eval P (B + C)).comp (Polynomial.X + Polynomial.C ω) =
            (Polynomial.eval P B).comp (Polynomial.X + Polynomial.C ω) +
              (Polynomial.eval P C).comp (Polynomial.X + Polynomial.C ω) := by simp
        _ = Polynomial.eval (P.comp (Polynomial.X + Polynomial.C ω) - Polynomial.C y)
              (Polynomial.Bivariate.shift B ω y) +
            Polynomial.eval (P.comp (Polynomial.X + Polynomial.C ω) - Polynomial.C y)
              (Polynomial.Bivariate.shift C ω y) := by rw [hB, hC]
        _ = Polynomial.eval (P.comp (Polynomial.X + Polynomial.C ω) - Polynomial.C y)
              (Polynomial.Bivariate.shift (B + C) ω y) := by
                simp [Polynomial.Bivariate.shift]
  | monomial n A =>
      simp [Polynomial.Bivariate.shift, Polynomial.monomial_comp,
        Polynomial.eval_monomial, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.coe_compRingHom_apply]

lemma X_dvd_comp_sub_C_eval {F : Type*} [Field F]
    (P : Polynomial F) (ω y : F) (hmatch : Polynomial.eval ω P = y) :
    Polynomial.X ∣ P.comp (Polynomial.X + Polynomial.C ω) - Polynomial.C y := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_sub, Polynomial.eval_comp]
  simp [hmatch]

lemma X_pow_dvd_mul_pow_of_total_coeff_zero {F : Type*} [Field F]
    {A U : Polynomial F} {m b : Nat}
    (hU : Polynomial.X ∣ U)
    (hzero : ∀ a, a + b < m → A.coeff a = 0) :
    Polynomial.X ^ m ∣ A * U ^ b := by
  by_cases hb : b < m
  · have hA : Polynomial.X ^ (m - b) ∣ A := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      exact hzero d (by omega)
    have hUb : Polynomial.X ^ b ∣ U ^ b := pow_dvd_pow_of_dvd hU b
    rcases hA with ⟨A', hA'⟩
    rcases hUb with ⟨U', hU'⟩
    refine ⟨A' * U', ?_⟩
    rw [hA', hU']
    ring_nf
    rw [← pow_add]
    have hmb : m - b + b = m := Nat.sub_add_cancel (Nat.le_of_lt hb)
    rw [hmb]
  · have hbm : m ≤ b := Nat.le_of_not_gt hb
    have hXb : (Polynomial.X : Polynomial F) ^ m ∣ Polynomial.X ^ b :=
      pow_dvd_pow Polynomial.X hbm
    have hUb : Polynomial.X ^ b ∣ U ^ b := pow_dvd_pow_of_dvd hU b
    exact dvd_mul_of_dvd_right (dvd_trans hXb hUb) A

lemma X_pow_dvd_eval_of_total_coeff_zero {F : Type*} [Field F]
    {B : Polynomial (Polynomial F)} {U : Polynomial F} {m : Nat}
    (hU : Polynomial.X ∣ U)
    (hzero : ∀ a b, a + b < m → (B.coeff b).coeff a = 0) :
    Polynomial.X ^ m ∣ Polynomial.eval U B := by
  rw [Polynomial.eval_eq_sum]
  apply Finset.dvd_sum
  intro b hb
  exact X_pow_dvd_mul_pow_of_total_coeff_zero (m := m) (b := b) hU
    (fun a ha => hzero a b ha)


/-- The trivariate shift constraints specialize to the usual bivariate total
order constraints after fixing `Z=z`. -/
lemma specialize_shift_total_coeff_zero {F : Type*} [Field F]
    (Q : Polynomial (Polynomial (Polynomial F))) (ω z : F) (yZ : Polynomial F)
    (m : Nat)
    (hvan : ∀ s t h, s + t < m →
      ((((Polynomial.Bivariate.shift Q (Polynomial.C ω) yZ).coeff t).coeff s).coeff h) = 0) :
    ∀ s t, s + t < m →
      (((Polynomial.Bivariate.shift (specializeZ Q z) ω (Polynomial.eval z yZ)).coeff t).coeff s) = 0 := by
  intro s t hst
  have hpoly :
      ((Polynomial.Bivariate.shift Q (Polynomial.C ω) yZ).coeff t).coeff s = 0 := by
    apply Polynomial.ext
    intro h
    exact hvan s t h hst
  have hshift := specializeZ_shift Q (Polynomial.C ω) yZ z
  simp only [Polynomial.eval_C] at hshift
  rw [← hshift]
  simp [specializeZ, hpoly]

/-- A matched substitution turns total Hasse multiplicity of the shifted
trivariate polynomial into ordinary root multiplicity after fixing `Z=z` and
substituting `Y=P(X)`. -/
theorem rootMultiplicity_triEval_ge_of_shift_coeff_zero
    {F : Type*} [Field F]
    (Q : Polynomial (Polynomial (Polynomial F))) (ω z : F)
    (yZ P : Polynomial F) (m : Nat)
    (hvan : ∀ s t h, s + t < m →
      ((((Polynomial.Bivariate.shift Q (Polynomial.C ω) yZ).coeff t).coeff s).coeff h) = 0)
    (hmatch : Polynomial.eval ω P = Polynomial.eval z yZ)
    (hne : triEval Q z P ≠ 0) :
    m ≤ (triEval Q z P).rootMultiplicity ω := by
  let y := Polynomial.eval z yZ
  let B := specializeZ Q z
  let U := P.comp (Polynomial.X + Polynomial.C ω) - Polynomial.C y
  have hzero : ∀ a b, a + b < m →
      (((Polynomial.Bivariate.shift B ω y).coeff b).coeff a) = 0 := by
    exact specialize_shift_total_coeff_zero Q ω z yZ m hvan
  have hU : Polynomial.X ∣ U :=
    X_dvd_comp_sub_C_eval P ω y (by simpa [y] using hmatch)
  have hdvd : Polynomial.X ^ m ∣
      (triEval Q z P).comp (Polynomial.X + Polynomial.C ω) := by
    rw [show triEval Q z P = Polynomial.eval P B by rfl]
    rw [comp_eval_eq_shift_eval_tail B P ω y]
    exact X_pow_dvd_eval_of_total_coeff_zero hU hzero
  rw [Polynomial.rootMultiplicity_eq_rootMultiplicity]
  have hshiftne :
      (triEval Q z P).comp (Polynomial.X + Polynomial.C ω) ≠ 0 := by
    exact (Polynomial.comp_X_add_C_eq_zero_iff.not.mpr hne)
  rw [Polynomial.le_rootMultiplicity_iff hshiftne]
  simpa using hdvd





/-- A weighted `X`-support cap survives fixing `Z` and substituting a
polynomial of degree at most `k` for `Y`. -/
theorem triEval_natDegree_le_of_weighted_X_cap
    {F : Type*} [Field F]
    (Q : Polynomial (Polynomial (Polynomial F))) (z : F) (P : Polynomial F)
    (k DX : Nat) (hP : P.natDegree ≤ k)
    (hcap : ∀ j a, ((Q.coeff j).coeff a) ≠ 0 → a + k * j ≤ DX) :
    (triEval Q z P).natDegree ≤ DX := by
  rw [triEval, Polynomial.eval_eq_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  let A : Polynomial F := (specializeZ Q z).coeff j
  have hAeq : A = Polynomial.map (Polynomial.evalRingHom z) (Q.coeff j) := by
    simp [A, specializeZ]
  have hA0 : A ≠ 0 := by
    exact Polynomial.mem_support_iff.mp hj
  have hAdeg : A.natDegree + k * j ≤ DX := by
    have hlead : A.coeff A.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hA0
    have horig : (Q.coeff j).coeff A.natDegree ≠ 0 := by
      intro horig0
      apply hlead
      calc
        A.coeff A.natDegree =
            Polynomial.eval z ((Q.coeff j).coeff A.natDegree) := by
          rw [hAeq, Polynomial.coeff_map]
          rfl
        _ = 0 := by rw [horig0]; simp
    exact hcap j A.natDegree horig
  calc
    (A * P ^ j).natDegree ≤ A.natDegree + (P ^ j).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ A.natDegree + j * k := by
      exact Nat.add_le_add_left (Polynomial.natDegree_pow_le_of_le j hP) A.natDegree
    _ = A.natDegree + k * j := by rw [Nat.mul_comm j k]
    _ ≤ DX := hAdeg



end BCHKSSubstitutionVanish
end ProximityPrize.SubmissionBinaryLower

end Merged_P64SubstitutionVanish

-- merged module P64LineOrder
section Merged_P64LineOrder
set_option Elab.async false

/-!
# Orders along lines (PROOF.md Lemma V)

A trivariate polynomial `G : F[Z][X][Y]` (outer `Y`, middle `X`, inner `Z`) is shifted to the
line `X = x, Y = y(Z)` with `Polynomial.Bivariate.shift` over the base ring `K = F[Z]`. The order
along the line is the least total degree `a + b` of a nonzero coefficient of `U^a V^b` in the
shifted polynomial. It is computed as the trailing degree in `T` of the homogenisation
`S(T·U, T·V)`, which makes it additive over products.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64LineOrder

open Polynomial

section Homog

variable {K : Type*} [CommRing K]

/-- Inner part of the homogenisation: `f(X) ↦ f(T·X)`, with `T` the outer variable. -/
noncomputable def homogX : K[X] →+* Polynomial (Polynomial (Polynomial K)) :=
  Polynomial.eval₂RingHom (R := K) (S := Polynomial (Polynomial (Polynomial K)))
    ((Polynomial.C : Polynomial (Polynomial K) →+* Polynomial (Polynomial (Polynomial K))).comp
      ((Polynomial.C : Polynomial K →+* Polynomial (Polynomial K)).comp Polynomial.C))
    (Polynomial.C (Polynomial.C Polynomial.X) * Polynomial.X)

/-- Homogenisation `S(X, Y) ↦ S(T·X, T·Y)` of `S : K[X][Y]`, with `T` the outer variable. -/
noncomputable def homog : Polynomial (Polynomial K) →+* Polynomial (Polynomial (Polynomial K)) :=
  Polynomial.eval₂RingHom (R := Polynomial K) (S := Polynomial (Polynomial (Polynomial K)))
    homogX (Polynomial.C Polynomial.X * Polynomial.X)

lemma homogX_monomial (a : ℕ) (c : K) :
    homogX (monomial a c) = monomial a (Polynomial.C (monomial a c)) := by
  simp only [homogX, coe_eval₂RingHom, eval₂_monomial, RingHom.coe_comp, Function.comp_apply]
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow]
  ring

lemma homog_monomial (a b : ℕ) (c : K) :
    homog (monomial b (monomial a c)) = monomial (a + b) (monomial b (monomial a c)) := by
  simp only [homog, coe_eval₂RingHom, eval₂_monomial, homogX_monomial]
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial (n := a + b),
    ← C_mul_X_pow_eq_monomial (n := b)]
  simp only [map_mul, map_pow]
  ring

lemma coeff_homog (S : Polynomial (Polynomial K)) (k b a : ℕ) :
    (((homog S).coeff k).coeff b).coeff a = if a + b = k then (S.coeff b).coeff a else 0 := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, coeff_add, coeff_add, coeff_add, hp, hq, coeff_add, coeff_add]
      split_ifs <;> simp
  | monomial b' f =>
      induction f using Polynomial.induction_on' with
      | add f g hf hg =>
          rw [map_add, map_add, coeff_add, coeff_add, coeff_add, hf, hg, coeff_add, coeff_add]
          split_ifs <;> simp
      | monomial a' c =>
          rw [homog_monomial]
          simp only [coeff_monomial, Finsupp.single_apply]
          by_cases h2 : b' = b
          · subst h2
            by_cases h3 : a' = a
            · subst h3
              split_ifs <;> simp_all
            · have : ((monomial a') c).coeff a = 0 := by simp [coeff_monomial, Finsupp.single_apply, h3]
              split_ifs <;> simp [Finsupp.single_apply, h3]
          · split_ifs <;> simp [coeff_monomial, Finsupp.single_apply, h2]

lemma homog_eq_zero_iff (S : Polynomial (Polynomial K)) : homog S = 0 ↔ S = 0 := by
  constructor
  · intro h
    ext b a
    have := coeff_homog S (a + b) b a
    simp only [h, coeff_zero, ite_true] at this
    simpa using this.symm
  · rintro rfl
    simp

/-- Least total degree `a + b` of a nonzero coefficient of `X^a Y^b` (zero for `S = 0`). -/
noncomputable def tord (S : Polynomial (Polynomial K)) : ℕ := (homog S).natTrailingDegree

lemma le_tord_iff {S : Polynomial (Polynomial K)} (hS : S ≠ 0) {r : ℕ} :
    r ≤ tord S ↔ ∀ a b, a + b < r → (S.coeff b).coeff a = 0 := by
  constructor
  · intro h a b hab
    have h0 := coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hab h)
    have := coeff_homog S (a + b) b a
    rw [h0] at this
    simpa using this.symm
  · intro h
    apply le_natTrailingDegree ((homog_eq_zero_iff S).not.mpr hS)
    intro k hk
    ext b a
    rw [coeff_homog]
    split_ifs with hab
    · simpa using h a b (by omega)
    · simp

lemma tord_mul [IsDomain K] {S S' : Polynomial (Polynomial K)} (hS : S ≠ 0) (hS' : S' ≠ 0) :
    tord (S * S') = tord S + tord S' := by
  unfold tord
  rw [map_mul]
  exact natTrailingDegree_mul ((homog_eq_zero_iff S).not.mpr hS)
    ((homog_eq_zero_iff S').not.mpr hS')

end Homog

section Line

variable {F : Type*} [Field F]

/-- `G(X + x, Y + y(Z), Z)`, the polynomial in line coordinates `(U, V)` over `F[Z]`. -/
noncomputable def lineShift (G : Polynomial (Polynomial (Polynomial F))) (x : F) (y : F[X]) :
    Polynomial (Polynomial (Polynomial F)) :=
  Polynomial.Bivariate.shift G (Polynomial.C x) y

lemma lineShift_mul (G H : Polynomial (Polynomial (Polynomial F))) (x : F) (y : F[X]) :
    lineShift (G * H) x y = lineShift G x y * lineShift H x y := by
  simp [lineShift, Polynomial.Bivariate.shift, mul_comp, Polynomial.map_mul]

lemma lineShift_eq_zero_iff (G : Polynomial (Polynomial (Polynomial F))) (x : F) (y : F[X]) :
    lineShift G x y = 0 ↔ G = 0 := by
  unfold lineShift Polynomial.Bivariate.shift
  have hinj : Function.Injective
      (Polynomial.compRingHom (Polynomial.X + Polynomial.C (Polynomial.C x)) :
        Polynomial (Polynomial F) →+* Polynomial (Polynomial F)) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rw [Polynomial.coe_compRingHom_apply] at hq
    exact comp_X_add_C_eq_zero_iff.mp hq
  rw [Polynomial.map_eq_zero_iff hinj, comp_X_add_C_eq_zero_iff]

lemma lineShift_derivative (G : Polynomial (Polynomial (Polynomial F))) (x : F) (y : F[X]) :
    lineShift (derivative G) x y = derivative (lineShift G x y) := by
  simp [lineShift, Polynomial.Bivariate.shift, derivative_map, derivative_comp]

/-- `OrdGE G x y r`: the order of `G` along the line `X = x, Y = y(Z)` is at least `r`. This is
the vanishing condition of the interpolation space (PROOF.md 2.1). -/
def OrdGE (G : Polynomial (Polynomial (Polynomial F))) (x : F) (y : F[X]) (r : ℕ) : Prop :=
  ∀ a b, a + b < r → ((lineShift G x y).coeff b).coeff a = 0

/-- The order `ord_i G` of `G` along the line `X = x, Y = y(Z)` (PROOF.md 2.1). -/
noncomputable def lineOrd (G : Polynomial (Polynomial (Polynomial F))) (x : F) (y : F[X]) : ℕ :=
  tord (lineShift G x y)

lemma ordGE_iff {G : Polynomial (Polynomial (Polynomial F))} (hG : G ≠ 0) (x : F) (y : F[X])
    (r : ℕ) : OrdGE G x y r ↔ r ≤ lineOrd G x y :=
  (le_tord_iff ((lineShift_eq_zero_iff G x y).not.mpr hG)).symm

lemma ordGE_lineOrd (G : Polynomial (Polynomial (Polynomial F))) (x : F) (y : F[X]) :
    OrdGE G x y (lineOrd G x y) := by
  by_cases hG : G = 0
  · subst hG
    intro a b _
    simp [lineShift, Polynomial.Bivariate.shift]
  · exact (ordGE_iff hG x y _).mpr le_rfl

/-- Lemma V(a): the order along a line is additive over products. -/
theorem lineOrd_mul {G H : Polynomial (Polynomial (Polynomial F))} (hG : G ≠ 0) (hH : H ≠ 0)
    (x : F) (y : F[X]) : lineOrd (G * H) x y = lineOrd G x y + lineOrd H x y := by
  unfold lineOrd
  rw [lineShift_mul]
  exact tord_mul ((lineShift_eq_zero_iff G x y).not.mpr hG)
    ((lineShift_eq_zero_iff H x y).not.mpr hH)

theorem lineOrd_pow {G : Polynomial (Polynomial (Polynomial F))} (hG : G ≠ 0) (x : F)
    (y : F[X]) (a : ℕ) : lineOrd (G ^ a) x y = a * lineOrd G x y := by
  induction a with
  | zero =>
      have h1 : lineOrd (1 : Polynomial (Polynomial (Polynomial F))) x y = 0 := by
        apply Nat.eq_zero_of_le_zero
        by_contra hpos
        have h := (ordGE_iff one_ne_zero x y 1).mpr (by omega) 0 0 (by omega)
        simp [lineShift, Polynomial.Bivariate.shift] at h
      simpa using h1
  | succ a ih =>
      rw [pow_succ, lineOrd_mul (pow_ne_zero a hG) hG, ih]
      ring

/-- Lemma V(a), cofactor form: an order bound on `G * H` passes to `H` after subtracting the
order of `G`. -/
theorem ordGE_cofactor {G H : Polynomial (Polynomial (Polynomial F))} (hG : G ≠ 0) (hH : H ≠ 0)
    (x : F) (y : F[X]) (r : ℕ) (h : OrdGE (G * H) x y r) :
    OrdGE H x y (r - lineOrd G x y) := by
  rw [ordGE_iff (mul_ne_zero hG hH), lineOrd_mul hG hH] at h
  rw [ordGE_iff hH]
  omega

/-- Lemma V(b): order `s` along the line through `(x, P(x))` at `Z = z` gives a root of
multiplicity at least `s` of `G(X, P(X), z)`. -/
theorem le_rootMultiplicity_triEval (G : Polynomial (Polynomial (Polynomial F))) (x z : F)
    (y P : F[X]) (s : ℕ) (hord : OrdGE G x y s) (hmatch : P.eval x = y.eval z)
    (hne : BCHKSSubstitutionVanish.triEval G z P ≠ 0) :
    s ≤ (BCHKSSubstitutionVanish.triEval G z P).rootMultiplicity x := by
  apply BCHKSSubstitutionVanish.rootMultiplicity_triEval_ge_of_shift_coeff_zero G x z y P s
    _ hmatch hne
  intro a b k hab
  have := hord a b hab
  simp only [lineShift] at this
  rw [this, coeff_zero]

/-- Lemma V(c): differentiating in `Y` lowers the order by at most one. -/
theorem ordGE_derivative (G : Polynomial (Polynomial (Polynomial F))) (x : F) (y : F[X])
    (r : ℕ) (h : OrdGE G x y r) : OrdGE (derivative G) x y (r - 1) := by
  intro a b hab
  rw [lineShift_derivative, coeff_derivative]
  have hc : ((b : Polynomial (Polynomial F)) + 1) = Polynomial.C ((b : Polynomial F) + 1) := by
    simp
  rw [hc, coeff_mul_C, h a (b + 1) (by omega), zero_mul]

/-- `G(x, Y, Z)` as a polynomial in `Y` over `F[Z]`. -/
noncomputable def evalXAt (G : Polynomial (Polynomial (Polynomial F))) (x : F) :
    Polynomial (Polynomial F) :=
  G.map (Polynomial.evalRingHom (Polynomial.C x))

lemma lineShift_coeff_zero (G : Polynomial (Polynomial (Polynomial F))) (x : F) (y : F[X])
    (b : ℕ) : ((lineShift G x y).coeff b).coeff 0 = ((evalXAt G x).comp ((Polynomial.X : Polynomial (Polynomial F)) + C y)).coeff b := by
  have hcomp : (evalXAt G x).comp ((Polynomial.X : Polynomial (Polynomial F)) + C y) =
      (G.comp ((Polynomial.X : Polynomial (Polynomial (Polynomial F))) + C (C y))).map
        (Polynomial.evalRingHom (Polynomial.C x)) := by
    rw [Polynomial.map_comp]
    simp [evalXAt]
  rw [hcomp, coeff_map]
  simp [lineShift, Polynomial.Bivariate.shift, coeff_map, Polynomial.coe_compRingHom_apply,
    coeff_zero_eq_eval_zero, eval_comp]

/-- Lemma V(d), first half: the order is at most the `Y`-degree when `X - x` does not divide `G`,
in the form `G(x, Y, Z) ≠ 0`. -/
theorem lineOrd_le_natDegree {G : Polynomial (Polynomial (Polynomial F))} (x : F) (y : F[X])
    (hx : evalXAt G x ≠ 0) : lineOrd G x y ≤ G.natDegree := by
  have hG : G ≠ 0 := by
    rintro rfl
    simp [evalXAt] at hx
  have hc : (evalXAt G x).comp ((Polynomial.X : Polynomial (Polynomial F)) + C y) ≠ 0 := comp_X_add_C_ne_zero_iff.mpr hx
  obtain ⟨b, hbdef⟩ : ∃ b, b = ((evalXAt G x).comp ((Polynomial.X : Polynomial (Polynomial F)) + C y)).natDegree := ⟨_, rfl⟩
  have hb : ((evalXAt G x).comp ((Polynomial.X : Polynomial (Polynomial F)) + C y)).coeff b ≠ 0 := by
    rw [hbdef, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hc
  have hbG : b ≤ G.natDegree := by
    have h1 : b = (evalXAt G x).natDegree := by
      rw [hbdef, natDegree_comp, natDegree_X_add_C, mul_one]
    rw [h1]
    exact natDegree_map_le
  by_contra hlt
  push Not at hlt
  have := (ordGE_iff hG x y (b + 1)).mpr (by omega) 0 b (by omega)
  rw [lineShift_coeff_zero] at this
  exact hb this

/-- Lemma V(d), second half: an irreducible `G` of positive `Y`-degree is not divisible by
`X - x`, so `G(x, Y, Z) ≠ 0`. -/
theorem evalXAt_ne_zero_of_irreducible {G : Polynomial (Polynomial (Polynomial F))}
    (hirr : Irreducible G) (hdeg : 1 ≤ G.natDegree) (x : F) : evalXAt G x ≠ 0 := by
  intro h0
  have hdvd : Polynomial.C (Polynomial.X - Polynomial.C (Polynomial.C x)) ∣ G := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.dvd_iff_isRoot]
    have := congrArg (fun p => p.coeff j) h0
    simpa [evalXAt, coeff_map] using this
  rcases hdvd with ⟨c, hc⟩
  have hunit := hirr.isUnit_or_isUnit hc
  rcases hunit with hu | hu
  · have : IsUnit (Polynomial.X - Polynomial.C (Polynomial.C x) : Polynomial (Polynomial F)) :=
      Polynomial.isUnit_C.mp hu
    exact (Polynomial.not_isUnit_X_sub_C _) this
  · have h1 : G.natDegree = 0 := by
      rw [hc, natDegree_mul (by
          rw [Ne, Polynomial.C_eq_zero]; exact Polynomial.X_sub_C_ne_zero _)
        (by rintro rfl; simp at hu), natDegree_C, natDegree_eq_zero_of_isUnit hu]
    omega

/-- Lemma V(d): an irreducible factor of `Y`-degree `h ≥ 1` has order at most `h` on every line. -/
theorem lineOrd_le_natDegree_of_irreducible {G : Polynomial (Polynomial (Polynomial F))}
    (hirr : Irreducible G) (hdeg : 1 ≤ G.natDegree) (x : F) (y : F[X]) :
    lineOrd G x y ≤ G.natDegree :=
  lineOrd_le_natDegree x y (evalXAt_ne_zero_of_irreducible hirr hdeg x)

end Line

end P64LineOrder
end ProximityPrize.SubmissionBinaryLower

end Merged_P64LineOrder

-- merged module P64FactorCaps
section Merged_P64FactorCaps
set_option Elab.async false

/-!
# Factor invariants h, w, d (PROOF.md 2.4)

Copied from `BCHKSWeightedFactorCaps.lean` and `BCHKSYZFactorCap.lean` (63.99 submission),
without the `BCHKSFactorPigeon` import and the raised heartbeat budget.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64Caps

open Polynomial
namespace Weighted

variable {A : Type*} [CommSemiring A]

/-- Maximum of `deg_X(coeff_Y j) + k*j`; the tie-breaker used in the
multiplication proof is the largest outer index attaining this maximum. -/
noncomputable def weightedSupportDegree (p : Polynomial (Polynomial A)) (k : Nat) : Nat :=
  p.support.sup fun j => (p.coeff j).natDegree + k * j

theorem coeffWeight_le_of_ne (p : Polynomial (Polynomial A)) (k j : Nat)
    (hj : p.coeff j ≠ 0) :
    (p.coeff j).natDegree + k * j ≤ weightedSupportDegree p k := by
  classical
  unfold weightedSupportDegree
  exact Finset.le_sup (f := fun i => (p.coeff i).natDegree + k * i)
    (Polynomial.mem_support_iff.mpr hj)

theorem weightedSupportDegree_mul_le [IsDomain A]
    (p q : Polynomial (Polynomial A)) (k : Nat) (hp : p ≠ 0) (hq : q ≠ 0) :
    weightedSupportDegree (p * q) k ≤
      weightedSupportDegree p k + weightedSupportDegree q k := by
  classical
  change (p * q).support.sup
    (fun n => ((p * q).coeff n).natDegree + k * n) ≤ _
  apply Finset.sup_le
  intro n hn
  have hnle : n ≤ p.natDegree + q.natDegree := by
    have h := Polynomial.le_natDegree_of_mem_supp (p := p * q) n hn
    rw [Polynomial.natDegree_mul hp hq] at h
    exact h
  have hpdeg : (p.coeff p.natDegree).natDegree + k * p.natDegree ≤
      weightedSupportDegree p k :=
    coeffWeight_le_of_ne p k p.natDegree (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hqdeg : (q.coeff q.natDegree).natDegree + k * q.natDegree ≤
      weightedSupportDegree q k :=
    coeffWeight_le_of_ne q k q.natDegree (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hq)
  have hkn : k * n ≤ weightedSupportDegree p k + weightedSupportDegree q k := by
    calc
      k * n ≤ k * (p.natDegree + q.natDegree) := Nat.mul_le_mul_left k hnle
      _ = k * p.natDegree + k * q.natDegree := Nat.mul_add _ _ _
      _ ≤ weightedSupportDegree p k + weightedSupportDegree q k := by
        apply Nat.add_le_add
        · exact (Nat.le_add_left _ _).trans hpdeg
        · exact (Nat.le_add_left _ _).trans hqdeg
  rw [Polynomial.coeff_mul]
  have hsum := Polynomial.natDegree_sum_le_of_forall_le
    (s := Finset.antidiagonal n)
    (f := fun ij : Nat × Nat => p.coeff ij.1 * q.coeff ij.2)
    (n := weightedSupportDegree p k + weightedSupportDegree q k - k * n)
  have hterm : ∀ ij ∈ Finset.antidiagonal n,
      (p.coeff ij.1 * q.coeff ij.2).natDegree ≤
        weightedSupportDegree p k + weightedSupportDegree q k - k * n := by
    intro ij hij
    by_cases hpij : p.coeff ij.1 = 0
    · simp [hpij]
    by_cases hqij : q.coeff ij.2 = 0
    · simp [hqij]
    have hsumidx : ij.1 + ij.2 = n := by simpa [Finset.mem_antidiagonal] using hij
    have hpw := coeffWeight_le_of_ne p k ij.1 hpij
    have hqw := coeffWeight_le_of_ne q k ij.2 hqij
    have hm := Polynomial.natDegree_mul_le (p := p.coeff ij.1) (q := q.coeff ij.2)
    have hkidx : k * ij.1 + k * ij.2 = k * n := by
      rw [← Nat.mul_add, hsumidx]
    omega
  have hdeg := hsum hterm
  omega

/-- Largest outer index among the terms attaining maximum weight. -/
theorem exists_max_index_weighted (p : Polynomial (Polynomial A)) (k : Nat)
    (hp : p ≠ 0) :
    ∃ m ∈ p.support,
      (p.coeff m).natDegree + k * m = weightedSupportDegree p k ∧
      ∀ n, m < n →
        (p.coeff n).natDegree + k * n < weightedSupportDegree p k ∨ p.coeff n = 0 := by
  classical
  let s : Finset Nat := p.support.filter fun n =>
    (p.coeff n).natDegree + k * n = weightedSupportDegree p k
  have hs : s.Nonempty := by
    have hsupp : p.support.Nonempty := (Polynomial.support_nonempty).2 hp
    obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup (s := p.support) hsupp
      (fun n => (p.coeff n).natDegree + k * n)
    refine ⟨m, Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
    unfold weightedSupportDegree
    exact hsup.symm
  let mm := s.max' hs
  have hmm : mm ∈ s := Finset.max'_mem s hs
  refine ⟨mm, (Finset.mem_filter.mp hmm).1, (Finset.mem_filter.mp hmm).2, ?_⟩
  intro n hmn
  by_cases hn0 : p.coeff n = 0
  · exact Or.inr hn0
  left
  have hnmem : n ∈ p.support := Polynomial.mem_support_iff.mpr hn0
  have hnle := coeffWeight_le_of_ne p k n hn0
  apply lt_of_le_of_ne hnle
  intro heq
  have hnS : n ∈ s := by simp [s, hnmem, heq]
  have hnlemax : n ≤ mm := Finset.le_max' s n hnS
  exact (Nat.not_le_of_lt hmn) hnlemax

theorem weightedSupportDegree_mul_ge [IsDomain A]
    (p q : Polynomial (Polynomial A)) (k : Nat) (hp : p ≠ 0) (hq : q ≠ 0) :
    weightedSupportDegree p k + weightedSupportDegree q k ≤
      weightedSupportDegree (p * q) k := by
  classical
  rcases exists_max_index_weighted p k hp with ⟨mp, hmp, hmpdeg, hmpmax⟩
  rcases exists_max_index_weighted q k hq with ⟨mq, hmq, hmqdeg, hmqmax⟩
  let N := mp + mq
  let deg := (p.coeff mp).natDegree + (q.coeff mq).natDegree
  let term : Nat × Nat → Polynomial A := fun ij => p.coeff ij.1 * q.coeff ij.2
  have hmx : (mp, mq) ∈ Finset.antidiagonal N := by simp [N, Finset.mem_antidiagonal]
  have hp0 : p.coeff mp ≠ 0 := Polynomial.mem_support_iff.mp hmp
  have hq0 : q.coeff mq ≠ 0 := Polynomial.mem_support_iff.mp hmq
  have hterm_mx : (term (mp, mq)).natDegree = deg := by
    simpa [term, deg] using Polynomial.natDegree_mul hp0 hq0
  have hleaderWeight : deg + k * N =
      weightedSupportDegree p k + weightedSupportDegree q k := by
    dsimp [deg, N]
    rw [Nat.mul_add]
    omega
  have hterm_other : ∀ y ∈ Finset.antidiagonal N, y ≠ (mp, mq) →
      (term y).natDegree < deg ∨ term y = 0 := by
    intro y hy hyne
    rcases y with ⟨i, j⟩
    have hij : i + j = mp + mq := by
      simpa [N, Finset.mem_antidiagonal] using hy
    have hlt : mp < i ∨ mq < j := by
      by_contra hn
      push Not at hn
      have hi : i ≤ mp := hn.1
      have hj : j ≤ mq := hn.2
      have : i = mp ∧ j = mq := by omega
      exact hyne (Prod.ext this.1 this.2)
    rcases hlt with hi | hj
    · rcases hmpmax i hi with hiw | hi0
      · by_cases qj0 : q.coeff j = 0
        · right; simp [term, qj0]
        · left
          have hnat := Polynomial.natDegree_mul_le (p := p.coeff i) (q := q.coeff j)
          have hqle := coeffWeight_le_of_ne q k j qj0
          have hkidx : k * i + k * j = k * N := by
            rw [← Nat.mul_add, hij]
          dsimp [term] at hnat ⊢
          omega
      · right; simp [term, hi0]
    · rcases hmqmax j hj with hjw | hj0
      · by_cases pi0 : p.coeff i = 0
        · right; simp [term, pi0]
        · left
          have hnat := Polynomial.natDegree_mul_le (p := p.coeff i) (q := q.coeff j)
          have hple := coeffWeight_le_of_ne p k i pi0
          have hkidx : k * i + k * j = k * N := by
            rw [← Nat.mul_add, hij]
          dsimp [term] at hnat ⊢
          omega
      · right; simp [term, hj0]
  have hsum : (∑ y ∈ Finset.antidiagonal N, term y).natDegree = deg :=
    Polynomial.Bivariate.natDegree_sum_eq_of_unique
      (mx := (mp, mq)) hmx hterm_mx hterm_other
  have hcoeff : ((p * q).coeff N).natDegree = deg := by
    rw [Polynomial.coeff_mul]
    exact hsum
  have hsum0 : (∑ y ∈ Finset.antidiagonal N, term y) ≠ 0 := by
    by_cases hd : deg = 0
    · have heq : (∑ y ∈ Finset.antidiagonal N, term y) = term (mp, mq) := by
        apply Finset.sum_eq_single_of_mem (mp, mq) hmx
        intro y hy hyne
        rcases hterm_other y hy hyne with hlt | hz
        · omega
        · exact hz
      rw [heq]
      exact mul_ne_zero hp0 hq0
    · intro hz
      rw [hz] at hsum
      simp at hsum
      exact hd hsum.symm
  have hprodcoeff : (p * q).coeff N ≠ 0 := by
    rw [Polynomial.coeff_mul]
    exact hsum0
  have hle := coeffWeight_le_of_ne (p * q) k N hprodcoeff
  rw [hcoeff] at hle
  omega

theorem weightedSupportDegree_mul [IsDomain A]
    (p q : Polynomial (Polynomial A)) (k : Nat) (hp : p ≠ 0) (hq : q ≠ 0) :
    weightedSupportDegree (p * q) k =
      weightedSupportDegree p k + weightedSupportDegree q k :=
  le_antisymm (weightedSupportDegree_mul_le p q k hp hq)
    (weightedSupportDegree_mul_ge p q k hp hq)

end Weighted


namespace Weighted

variable {A : Type*} [CommSemiring A]

theorem weightedSupportDegree_lt_of_coeff_cap
    (p : Polynomial (Polynomial A)) (k B : Nat) (hp : p ≠ 0)
    (hcap : ∀ j a, (p.coeff j).coeff a ≠ 0 → a + k * j < B) :
    weightedSupportDegree p k < B := by
  classical
  have hB : 0 < B := by
    obtain ⟨j, hj⟩ := (Polynomial.support_nonempty.mpr hp)
    have hc : p.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hlc : (p.coeff j).coeff (p.coeff j).natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hc
    exact lt_of_le_of_lt (Nat.zero_le _) (hcap j _ hlc)
  rw [weightedSupportDegree, Finset.sup_lt_iff hB]
  intro j hj
  have hc : p.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hlc : (p.coeff j).coeff (p.coeff j).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hc
  exact hcap j _ hlc



end Weighted

namespace Weighted
variable {F : Type*} [Field F]


end Weighted
namespace YZ

variable {F : Type*} [CommSemiring F]

lemma natDegree_sum_le_of_forall {α : Type*} (s : Finset α)
    (f : α → Polynomial F) (n : ℕ) (h : ∀ a ∈ s, (f a).natDegree ≤ n) :
    (∑ a ∈ s, f a).natDegree ≤ n := by
  letI := Classical.decEq α
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (h a (by simp)) (ih (fun b hb => h b (by simp [hb]))))

theorem degreeX_sum_le_of_forall {α : Type*} (s : Finset α)
    (f : α → Polynomial (Polynomial F)) (n : ℕ) (h : ∀ a ∈ s, Polynomial.Bivariate.degreeX (f a) ≤ n) :
    Polynomial.Bivariate.degreeX (∑ a ∈ s, f a) ≤ n := by
  classical
  unfold Polynomial.Bivariate.degreeX
  apply Finset.sup_le
  intro i hi
  have heq : (∑ a ∈ s, f a).coeff i = ∑ a ∈ s, (f a).coeff i := by simp
  rw [heq]
  exact natDegree_sum_le_of_forall _ _ _ (fun a ha =>
    (Polynomial.Bivariate.coeff_natDegree_le_degreeX (f a) i).trans (h a ha))

theorem degreeX_sum_eq_of_unique {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → Polynomial (Polynomial F)} {deg : ℕ} (mx : α) (hmx : mx ∈ s)
    (hfmx : f mx ≠ 0) (hdeg : Polynomial.Bivariate.degreeX (f mx) = deg)
    (hother : ∀ y ∈ s, y ≠ mx →
      Polynomial.Bivariate.degreeX (f y) < deg ∨ f y = 0) :
    Polynomial.Bivariate.degreeX (∑ y ∈ s, f y) = deg := by
  have hle := degreeX_sum_le_of_forall s f deg (by
    intro y hy
    by_cases h : y = mx
    · subst y; exact hdeg.le
    · rcases hother y hy h with hlt | hz
      · exact hlt.le
      · rw [hz]
        exact Nat.zero_le _)
  obtain ⟨r, hr, hrdeg, -⟩ := Polynomial.Bivariate.exists_max_index_degreeX (f mx) hfmx
  have hcoeff : ((∑ y ∈ s, f y).coeff r).natDegree = deg := by
    have heq : (∑ y ∈ s, f y).coeff r = ∑ y ∈ s, (f y).coeff r := by simp
    rw [heq]
    apply Polynomial.Bivariate.natDegree_sum_eq_of_unique mx hmx
    · exact hrdeg.trans hdeg
    · intro y hy hne
      rcases hother y hy hne with hlt | hz
      · left
        exact (Polynomial.Bivariate.coeff_natDegree_le_degreeX (f y) r).trans_lt hlt
      · right; simp [hz]
  apply le_antisymm hle
    ((by rw [← hcoeff]; exact Polynomial.Bivariate.coeff_natDegree_le_degreeX _ r))

/-- Maximum of `deg_X(coeff_Y j) + k*j`; the tie-breaker used in the
multiplication proof is the largest outer index attaining this maximum. -/
noncomputable def yzSupportDegree (p : Polynomial (Polynomial (Polynomial F))) (k : Nat) : Nat :=
  p.support.sup fun j => Polynomial.Bivariate.degreeX (p.coeff j) + k * j

theorem coeffWeight_le_of_ne (p : Polynomial (Polynomial (Polynomial F))) (k j : Nat)
    (hj : p.coeff j ≠ 0) :
    Polynomial.Bivariate.degreeX (p.coeff j) + k * j ≤ yzSupportDegree p k := by
  classical
  unfold yzSupportDegree
  exact Finset.le_sup (f := fun i => Polynomial.Bivariate.degreeX (p.coeff i) + k * i)
    (Polynomial.mem_support_iff.mpr hj)

theorem yzSupportDegree_mul_le [IsDomain F]
    (p q : Polynomial (Polynomial (Polynomial F))) (k : Nat) (hp : p ≠ 0) (hq : q ≠ 0) :
    yzSupportDegree (p * q) k ≤
      yzSupportDegree p k + yzSupportDegree q k := by
  classical
  change (p * q).support.sup
    (fun n => Polynomial.Bivariate.degreeX ((p * q).coeff n) + k * n) ≤ _
  apply Finset.sup_le
  intro n hn
  have hnle : n ≤ p.natDegree + q.natDegree := by
    have h := Polynomial.le_natDegree_of_mem_supp (p := p * q) n hn
    rw [Polynomial.natDegree_mul hp hq] at h
    exact h
  have hpdeg : Polynomial.Bivariate.degreeX (p.coeff p.natDegree) + k * p.natDegree ≤
      yzSupportDegree p k :=
    coeffWeight_le_of_ne p k p.natDegree (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hqdeg : Polynomial.Bivariate.degreeX (q.coeff q.natDegree) + k * q.natDegree ≤
      yzSupportDegree q k :=
    coeffWeight_le_of_ne q k q.natDegree (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hq)
  have hkn : k * n ≤ yzSupportDegree p k + yzSupportDegree q k := by
    calc
      k * n ≤ k * (p.natDegree + q.natDegree) := Nat.mul_le_mul_left k hnle
      _ = k * p.natDegree + k * q.natDegree := Nat.mul_add _ _ _
      _ ≤ yzSupportDegree p k + yzSupportDegree q k := by
        apply Nat.add_le_add
        · exact (Nat.le_add_left _ _).trans hpdeg
        · exact (Nat.le_add_left _ _).trans hqdeg
  rw [Polynomial.coeff_mul]
  have hsum := degreeX_sum_le_of_forall
    (s := Finset.antidiagonal n)
    (f := fun ij : Nat × Nat => p.coeff ij.1 * q.coeff ij.2)
    (n := yzSupportDegree p k + yzSupportDegree q k - k * n)
  have hterm : ∀ ij ∈ Finset.antidiagonal n,
      Polynomial.Bivariate.degreeX (p.coeff ij.1 * q.coeff ij.2) ≤
        yzSupportDegree p k + yzSupportDegree q k - k * n := by
    intro ij hij
    by_cases hpij : p.coeff ij.1 = 0
    · rw [hpij, zero_mul]
      change 0 ≤ _
      omega
    by_cases hqij : q.coeff ij.2 = 0
    · rw [hqij, mul_zero]
      change 0 ≤ _
      omega
    have hsumidx : ij.1 + ij.2 = n := by simpa [Finset.mem_antidiagonal] using hij
    have hpw := coeffWeight_le_of_ne p k ij.1 hpij
    have hqw := coeffWeight_le_of_ne q k ij.2 hqij
    have hm := Polynomial.Bivariate.degreeX_mul_le (p.coeff ij.1) (q.coeff ij.2)
    have hkidx : k * ij.1 + k * ij.2 = k * n := by
      rw [← Nat.mul_add, hsumidx]
    omega
  have hdeg := hsum hterm
  omega

/-- Largest outer index among the terms attaining maximum weight. -/
theorem exists_max_index_yz (p : Polynomial (Polynomial (Polynomial F))) (k : Nat)
    (hp : p ≠ 0) :
    ∃ m ∈ p.support,
      Polynomial.Bivariate.degreeX (p.coeff m) + k * m = yzSupportDegree p k ∧
      ∀ n, m < n →
        Polynomial.Bivariate.degreeX (p.coeff n) + k * n < yzSupportDegree p k ∨ p.coeff n = 0 := by
  classical
  let s : Finset Nat := p.support.filter fun n =>
    Polynomial.Bivariate.degreeX (p.coeff n) + k * n = yzSupportDegree p k
  have hs : s.Nonempty := by
    have hsupp : p.support.Nonempty := (Polynomial.support_nonempty).2 hp
    obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup (s := p.support) hsupp
      (fun n => Polynomial.Bivariate.degreeX (p.coeff n) + k * n)
    refine ⟨m, Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
    unfold yzSupportDegree
    exact hsup.symm
  let mm := s.max' hs
  have hmm : mm ∈ s := Finset.max'_mem s hs
  refine ⟨mm, (Finset.mem_filter.mp hmm).1, (Finset.mem_filter.mp hmm).2, ?_⟩
  intro n hmn
  by_cases hn0 : p.coeff n = 0
  · exact Or.inr hn0
  left
  have hnmem : n ∈ p.support := Polynomial.mem_support_iff.mpr hn0
  have hnle := coeffWeight_le_of_ne p k n hn0
  apply lt_of_le_of_ne hnle
  intro heq
  have hnS : n ∈ s := by simp [s, hnmem, heq]
  have hnlemax : n ≤ mm := Finset.le_max' s n hnS
  exact (Nat.not_le_of_lt hmn) hnlemax

theorem yzSupportDegree_mul_ge [IsDomain F]
    (p q : Polynomial (Polynomial (Polynomial F))) (k : Nat) (hp : p ≠ 0) (hq : q ≠ 0) :
    yzSupportDegree p k + yzSupportDegree q k ≤
      yzSupportDegree (p * q) k := by
  classical
  rcases exists_max_index_yz p k hp with ⟨mp, hmp, hmpdeg, hmpmax⟩
  rcases exists_max_index_yz q k hq with ⟨mq, hmq, hmqdeg, hmqmax⟩
  let N := mp + mq
  let deg := Polynomial.Bivariate.degreeX (p.coeff mp) + Polynomial.Bivariate.degreeX (q.coeff mq)
  let term : Nat × Nat → Polynomial (Polynomial F) := fun ij => p.coeff ij.1 * q.coeff ij.2
  have hmx : (mp, mq) ∈ Finset.antidiagonal N := by simp [N, Finset.mem_antidiagonal]
  have hp0 : p.coeff mp ≠ 0 := Polynomial.mem_support_iff.mp hmp
  have hq0 : q.coeff mq ≠ 0 := Polynomial.mem_support_iff.mp hmq
  have hterm_mx : Polynomial.Bivariate.degreeX (term (mp, mq)) = deg := by
    simpa [term, deg] using Polynomial.Bivariate.degreeX_mul _ _ hp0 hq0
  have hleaderWeight : deg + k * N =
      yzSupportDegree p k + yzSupportDegree q k := by
    dsimp [deg, N]
    rw [Nat.mul_add]
    omega
  have hterm_other : ∀ y ∈ Finset.antidiagonal N, y ≠ (mp, mq) →
      Polynomial.Bivariate.degreeX (term y) < deg ∨ term y = 0 := by
    intro y hy hyne
    rcases y with ⟨i, j⟩
    have hij : i + j = mp + mq := by
      simpa [N, Finset.mem_antidiagonal] using hy
    have hlt : mp < i ∨ mq < j := by
      by_contra hn
      push Not at hn
      have hi : i ≤ mp := hn.1
      have hj : j ≤ mq := hn.2
      have : i = mp ∧ j = mq := by omega
      exact hyne (Prod.ext this.1 this.2)
    rcases hlt with hi | hj
    · rcases hmpmax i hi with hiw | hi0
      · by_cases qj0 : q.coeff j = 0
        · right; simp [term, qj0]
        · left
          have hnat := Polynomial.Bivariate.degreeX_mul_le (p.coeff i) (q.coeff j)
          have hqle := coeffWeight_le_of_ne q k j qj0
          have hkidx : k * i + k * j = k * N := by
            rw [← Nat.mul_add, hij]
          dsimp [term] at hnat ⊢
          omega
      · right; simp [term, hi0]
    · rcases hmqmax j hj with hjw | hj0
      · by_cases pi0 : p.coeff i = 0
        · right; simp [term, pi0]
        · left
          have hnat := Polynomial.Bivariate.degreeX_mul_le (p.coeff i) (q.coeff j)
          have hple := coeffWeight_le_of_ne p k i pi0
          have hkidx : k * i + k * j = k * N := by
            rw [← Nat.mul_add, hij]
          dsimp [term] at hnat ⊢
          omega
      · right; simp [term, hj0]
  have hsum : Polynomial.Bivariate.degreeX (∑ y ∈ Finset.antidiagonal N, term y) = deg :=
    degreeX_sum_eq_of_unique
      (mx := (mp, mq)) hmx (mul_ne_zero hp0 hq0) hterm_mx hterm_other
  have hcoeff : Polynomial.Bivariate.degreeX ((p * q).coeff N) = deg := by
    rw [Polynomial.coeff_mul]
    exact hsum
  have hsum0 : (∑ y ∈ Finset.antidiagonal N, term y) ≠ 0 := by
    by_cases hd : deg = 0
    · have heq : (∑ y ∈ Finset.antidiagonal N, term y) = term (mp, mq) := by
        apply Finset.sum_eq_single_of_mem (mp, mq) hmx
        intro y hy hyne
        rcases hterm_other y hy hyne with hlt | hz
        · omega
        · exact hz
      rw [heq]
      exact mul_ne_zero hp0 hq0
    · intro hz
      rw [hz] at hsum
      have : Polynomial.Bivariate.degreeX (0 : Polynomial (Polynomial F)) = 0 := rfl
      rw [this] at hsum
      exact hd hsum.symm
  have hprodcoeff : (p * q).coeff N ≠ 0 := by
    rw [Polynomial.coeff_mul]
    exact hsum0
  have hle := coeffWeight_le_of_ne (p * q) k N hprodcoeff
  rw [hcoeff] at hle
  omega

theorem yzSupportDegree_mul [IsDomain F]
    (p q : Polynomial (Polynomial (Polynomial F))) (k : Nat) (hp : p ≠ 0) (hq : q ≠ 0) :
    yzSupportDegree (p * q) k =
      yzSupportDegree p k + yzSupportDegree q k :=
  le_antisymm (yzSupportDegree_mul_le p q k hp hq)
    (yzSupportDegree_mul_ge p q k hp hq)

end YZ


namespace YZ
variable {F : Type*} [CommSemiring F]



end YZ

end P64Caps
end ProximityPrize.SubmissionBinaryLower

end Merged_P64FactorCaps

-- merged module P64Cofactor
section Merged_P64Cofactor
set_option Elab.async false

/-!
# The cofactor lemma and single-factor slopes (PROOF.md 4.2)

Lemma C: if `Q = R^a · Q''` satisfies the interpolation conditions, `a ≤ m`, and the bad slope
`z` is not dangerous for `R`, then the bad curve `Y = P(X), Z = z` lies on `Q'' = 0`. For a
factor of `Y`-degree at least two, `a ≤ m` is automatic.

Theorem D: a bad slope whose curve lies on exactly one factor `R` of `Q`, with `deg_Y R ≥ 2`,
is dangerous for `R`.

Everything is stated over a generic field `F`, index type `ι`, evaluation points `ω` and lines
`y i = u0 i + Z·u1 i` (any `y : ι → F[Z]`), with parameters `m` (multiplicity), `k` (degree bound
`D` of the codewords) and `Agr` (agreement `A`).
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64Cofactor

open Polynomial P64LineOrder BCHKSSubstitutionVanish

variable {F ι : Type*} [Field F]

/-- `G ↦ G(X, P(X), z)` as a ring homomorphism. -/
noncomputable def triEvalHom (z : F) (P : F[X]) :
    Polynomial (Polynomial (Polynomial F)) →+* F[X] :=
  (Polynomial.evalRingHom P).comp
    (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom z)))

lemma triEvalHom_apply (z : F) (P : F[X]) (G : Polynomial (Polynomial (Polynomial F))) :
    triEvalHom z P G = triEval G z P := rfl

lemma triEval_mul (z : F) (P : F[X]) (G H : Polynomial (Polynomial (Polynomial F))) :
    triEval (G * H) z P = triEval G z P * triEval H z P := by
  simp only [← triEvalHom_apply, map_mul]


/-- Roots at distinct points use up at most the degree. -/
theorem sum_rootMultiplicity_le_natDegree [DecidableEq F] (f : F[X]) (ω : ι ↪ F)
    (A : Finset ι) : ∑ i ∈ A, f.rootMultiplicity (ω i) ≤ f.natDegree := by
  classical
  let xs : Finset F := A.map ω
  have hselected : ∑ x ∈ xs, Multiset.count x f.roots ≤ f.roots.card := by
    calc
      ∑ x ∈ xs, Multiset.count x f.roots ≤
          ∑ x ∈ xs ∪ f.roots.toFinset, Multiset.count x f.roots :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by simp)
      _ = ∑ x ∈ f.roots.toFinset, Multiset.count x f.roots := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        exact Multiset.count_eq_zero.mpr (by simpa using hx)
      _ = f.roots.card := Multiset.toFinset_sum_count_eq f.roots
  calc
    ∑ i ∈ A, f.rootMultiplicity (ω i) = ∑ x ∈ xs, f.rootMultiplicity x :=
      (Finset.sum_map A ω (fun x => f.rootMultiplicity x)).symm
    _ = ∑ x ∈ xs, Multiset.count x f.roots :=
      Finset.sum_congr rfl fun x _ => (count_roots f).symm
    _ ≤ f.roots.card := hselected
    _ ≤ f.natDegree := card_roots' f

section Weighted

open P64Caps.Weighted

lemma weightedSupportDegree_pow (R : Polynomial (Polynomial (Polynomial F))) (hR : R ≠ 0)
    (k a : ℕ) : weightedSupportDegree (R ^ a) k = a * weightedSupportDegree R k := by
  induction a with
  | zero =>
      rw [pow_zero, zero_mul, ← C_1]
      unfold weightedSupportDegree
      rw [support_C one_ne_zero]
      simp
  | succ a ih =>
      rw [pow_succ, weightedSupportDegree_mul _ _ _ (pow_ne_zero a hR) hR, ih]
      ring

/-- The `Y`-degree is paid at weight `k` per power of `Y`. -/
lemma natDegree_mul_le_weightedSupportDegree (R : Polynomial (Polynomial (Polynomial F)))
    (hR : R ≠ 0) (k : ℕ) : k * R.natDegree ≤ weightedSupportDegree R k := by
  have h := coeffWeight_le_of_ne R k R.natDegree (by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hR)
  omega

/-- The substituted polynomial has degree at most the weighted degree. -/
lemma natDegree_triEval_le (G : Polynomial (Polynomial (Polynomial F))) (z : F) (P : F[X])
    (k : ℕ) (hP : P.natDegree ≤ k) :
    (triEval G z P).natDegree ≤ weightedSupportDegree G k := by
  apply triEval_natDegree_le_of_weighted_X_cap G z P k _ hP
  intro j a ha
  have hj : G.coeff j ≠ 0 := fun h => ha (by simp [h])
  have h1 := coeffWeight_le_of_ne G k j hj
  have h2 : a ≤ (G.coeff j).natDegree := le_natDegree_of_ne_zero ha
  omega

end Weighted

open P64Caps.Weighted




/-- Some normalized factor of a nonzero non-unit `G` with `G(X, P(X), z) = 0` also vanishes. -/
theorem exists_normalizedFactor_triEval_eq_zero [DecidableEq F] [NormalizationMonoid F]
    (G : Polynomial (Polynomial (Polynomial F))) (hG : G ≠ 0) (z : F) (P : F[X])
    (h0 : triEval G z P = 0) :
    ∃ p ∈ UniqueFactorizationMonoid.normalizedFactors G, triEval p z P = 0 := by
  classical
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors (α := Polynomial (Polynomial (Polynomial F))) hG
  obtain ⟨u, hu⟩ := hassoc
  have hprod : triEvalHom z P (UniqueFactorizationMonoid.normalizedFactors G).prod = 0 := by
    have : triEvalHom z P G = 0 := h0
    rw [← hu, map_mul] at this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h ((u.isUnit.map (triEvalHom z P)).ne_zero)
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod
  obtain ⟨q, hq, hq0⟩ := Multiset.mem_map.mp hprod
  exact ⟨q, hq, hq0⟩


end P64Cofactor
end ProximityPrize.SubmissionBinaryLower

end Merged_P64Cofactor

-- merged module P64Charging
section Merged_P64Charging
set_option Elab.async false

/-!
# Charging the bad slopes to the factors of one interpolant (PROOF.md 3.1, 3.2)

Fix a nonzero `Q` and, for every slope `z` of a finite set `S`, a witness `P z` with
`Q(X, P z (X), z) = 0` (Lemma GS). Every `z ∈ S` falls in

- `(Y0)`: `Q(X, Y, z) = 0`;
- `(P)`: not `(Y0)`, and at least two distinct normalized factors vanish along the curve;
- `(S_R)`: not `(Y0)`, and `R` is the only normalized factor that vanishes along the curve.

This file proves the cover `S ⊆ (Y0) ∪ (P) ∪ ⋃_R (S_R)` (PROOF.md 5, item 10 of formal-plan.md:
a cover, not a partition), shows that `(S_R)` is empty for `Y`-free `R` and consists of dangerous
slopes for `deg_Y R ≥ 2` (Theorem D), and proves the budgets (2.4) for the factor invariants.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64Charging

open Polynomial P64LineOrder BCHKSSubstitutionVanish P64Cofactor

variable {F : Type*} [Field F] [DecidableEq F] [NormalizationMonoid F]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))

/-- The distinct normalized factors of `Q`. -/
noncomputable abbrev factors (Q : Tri) : Finset Tri :=
  (UniqueFactorizationMonoid.normalizedFactors (α := Tri) Q).toFinset

/-- Case `(Y0)`: the plane `Z = z` lies on `Q = 0`. -/
noncomputable def caseY0 (Q : Tri) (S : Finset F) : Finset F :=
  S.filter fun z => specializeZ Q z = 0

/-- Case `(P)`: two distinct factors contain the curve. -/
noncomputable def casePair (Q : Tri) (S : Finset F) (P : F → F[X]) : Finset F :=
  S.filter fun z => specializeZ Q z ≠ 0 ∧
    ∃ R ∈ factors Q, ∃ R' ∈ factors Q, R ≠ R' ∧ triEval R z (P z) = 0 ∧ triEval R' z (P z) = 0

/-- Case `(S_R)`: `R` is the only factor containing the curve. -/
noncomputable def caseSingle (Q : Tri) (S : Finset F) (P : F → F[X]) (R : Tri) : Finset F :=
  S.filter fun z => specializeZ Q z ≠ 0 ∧ triEval R z (P z) = 0 ∧
    ∀ R' ∈ factors Q, triEval R' z (P z) = 0 → R' = R

/-- The cover of PROOF.md 3.1. -/
theorem subset_cover (Q : Tri) (hQ : Q ≠ 0) (S : Finset F) (P : F → F[X])
    (hbad : ∀ z ∈ S, triEval Q z (P z) = 0) :
    S ⊆ caseY0 Q S ∪ casePair Q S P ∪ (factors Q).biUnion (caseSingle Q S P) := by
  classical
  intro z hz
  by_cases hY0 : specializeZ Q z = 0
  · simp [caseY0, hz, hY0]
  obtain ⟨R, hR, hR0⟩ := exists_normalizedFactor_triEval_eq_zero Q hQ z (P z) (hbad z hz)
  by_cases hpair : ∃ R' ∈ factors Q, R' ≠ R ∧ triEval R' z (P z) = 0
  · obtain ⟨R', hR', hne, hR'0⟩ := hpair
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    simp only [casePair, Finset.mem_filter]
    exact ⟨hz, hY0, R, Multiset.mem_toFinset.mpr hR, R', hR', hne.symm, hR0, hR'0⟩
  · push Not at hpair
    apply Finset.mem_union_right
    rw [Finset.mem_biUnion]
    refine ⟨R, Multiset.mem_toFinset.mpr hR, ?_⟩
    simp only [caseSingle, Finset.mem_filter]
    refine ⟨hz, hY0, hR0, fun R' hR' h0 => ?_⟩
    by_contra hne
    exact hpair R' hR' hne h0

/-- The counting form of the cover. -/
theorem card_le_cover (Q : Tri) (hQ : Q ≠ 0) (S : Finset F) (P : F → F[X])
    (hbad : ∀ z ∈ S, triEval Q z (P z) = 0) :
    S.card ≤ (caseY0 Q S).card + (casePair Q S P).card +
      ∑ R ∈ factors Q, (caseSingle Q S P R).card := by
  classical
  calc S.card ≤ (caseY0 Q S ∪ casePair Q S P ∪ (factors Q).biUnion (caseSingle Q S P)).card :=
        Finset.card_le_card (subset_cover Q hQ S P hbad)
    _ ≤ (caseY0 Q S ∪ casePair Q S P).card + ((factors Q).biUnion (caseSingle Q S P)).card :=
        Finset.card_union_le _ _
    _ ≤ (caseY0 Q S).card + (casePair Q S P).card +
          ∑ R ∈ factors Q, (caseSingle Q S P R).card := by
        gcongr
        · exact Finset.card_union_le _ _
        · exact Finset.card_biUnion_le

/-- `specializeZ` as a ring homomorphism. -/
noncomputable def specializeZHom (z : F) : Tri →+* Polynomial (Polynomial F) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom z))

omit [DecidableEq F] [NormalizationMonoid F] in
lemma specializeZHom_apply (z : F) (G : Tri) : specializeZHom z G = specializeZ G z := rfl

/-- A `Y`-free factor vanishing along a bad curve contains the whole plane `Z = z`, so `(S_R)` is
empty for `deg_Y R = 0` (PROOF.md 3.1). -/
theorem caseSingle_eq_empty_of_natDegree_eq_zero (Q : Tri) (S : Finset F) (P : F → F[X])
    (R : Tri) (hR : R ∈ factors Q) (h0 : R.natDegree = 0) : caseSingle Q S P R = ∅ := by
  classical
  apply Finset.eq_empty_of_forall_notMem
  intro z hz
  simp only [caseSingle, Finset.mem_filter] at hz
  obtain ⟨_, hY0, hRz, _⟩ := hz
  apply hY0
  have hRC : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero h0
  have hspec : specializeZ R z = 0 := by
    have : triEval R z (P z) = Polynomial.map (Polynomial.evalRingHom z) (R.coeff 0) := by
      rw [hRC]
      simp [triEval, specializeZ]
    rw [this] at hRz
    rw [hRC]
    simp [specializeZ, hRz]
  have hdvd : R ∣ Q := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (α := Tri)
    (Multiset.mem_toFinset.mp hR)
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, ← specializeZHom_apply, map_mul, specializeZHom_apply, hspec, zero_mul]


/-! ### Budgets (2.4) -/

/-- An invariant additive over products of nonzero polynomials sums over the distinct normalized
factors to at most its value on `Q`. -/
theorem sum_factors_le (φ : Tri → ℕ) (hφ : ∀ G H : Tri, G ≠ 0 → H ≠ 0 → φ (G * H) = φ G + φ H)
    (Q : Tri) (hQ : Q ≠ 0) : ∑ R ∈ factors Q, φ R ≤ φ Q := by
  classical
  have hne : ∀ R ∈ factors Q, R ≠ 0 := fun R hR =>
    (UniqueFactorizationMonoid.prime_of_normalized_factor (α := Tri) R
      (Multiset.mem_toFinset.mp hR)).ne_zero
  have hprod : ∀ s : Finset Tri, (∀ R ∈ s, R ≠ 0) →
      s.prod id ≠ 0 ∧ φ (s.prod id) = ∑ R ∈ s, φ R + φ 1 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have ih' := ih (fun R hR => hs R (Finset.mem_insert_of_mem hR))
        have ha0 := hs a (Finset.mem_insert_self a s)
        rw [Finset.prod_insert ha, Finset.sum_insert ha, id, hφ _ _ ha0 ih'.1, ih'.2]
        exact ⟨mul_ne_zero ha0 ih'.1, by ring⟩
  have hdvd : (factors Q).prod id ∣ Q := by
    have hset := Multiset.toFinset_prod_dvd_prod
      (UniqueFactorizationMonoid.normalizedFactors (α := Tri) Q)
    exact hset.trans (UniqueFactorizationMonoid.prod_normalizedFactors (α := Tri) hQ).dvd
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hQ (by simpa using hc)
  obtain ⟨hp0, hpφ⟩ := hprod (factors Q) hne
  have hQφ : φ Q = ∑ R ∈ factors Q, φ R + φ 1 + φ c := by
    conv_lhs => rw [hc]
    rw [hφ _ _ hp0 hc0, hpφ]
  omega

theorem sum_natDegree_le (Q : Tri) (hQ : Q ≠ 0) :
    ∑ R ∈ factors Q, R.natDegree ≤ Q.natDegree :=
  sum_factors_le _ (fun _ _ hG hH => natDegree_mul hG hH) Q hQ

theorem sum_weighted_le (Q : Tri) (hQ : Q ≠ 0) (k : ℕ) :
    ∑ R ∈ factors Q, P64Caps.Weighted.weightedSupportDegree R k ≤
      P64Caps.Weighted.weightedSupportDegree Q k :=
  sum_factors_le _ (fun G H hG hH => P64Caps.Weighted.weightedSupportDegree_mul G H k hG hH) Q hQ

theorem sum_yz_le (Q : Tri) (hQ : Q ≠ 0) (k : ℕ) :
    ∑ R ∈ factors Q, P64Caps.YZ.yzSupportDegree R k ≤ P64Caps.YZ.yzSupportDegree Q k :=
  sum_factors_le _ (fun G H hG hH => P64Caps.YZ.yzSupportDegree_mul G H k hG hH) Q hQ


end P64Charging
end ProximityPrize.SubmissionBinaryLower

end Merged_P64Charging
