import ProximityPrize.SubmissionLower.Seal10Pole
import ProximityPrize.SubmissionLower.R6966ProofNonlinearMarkDegrees
open Koala6971.Order2.Seal83


/-! The Jacobian argument only needs the derivatives, shift induction
and coefficient filtration. The degenerate branch uses Part36. -/
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2.Seal83

noncomputable section

open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet triangle)
open K1_14_1 (PoleData CRTLift SeedPoly)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open scoped Polynomial BigOperators Differential nonZeroDivisors
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

/-! ### 1. Commuting Derivations on `K₀ = FractionRing K1_14.Equation` -/

/-- Ambient rational function field `K₀ = Frac(FX[z₀, z₁][y₀])`. -/
abbrev K0 := FractionRing Equation

/-- Lightweight ring derivation (avoids `Algebra ℤ` instance diamonds on `Polynomial`/`FractionRing`). -/
structure RingDeriv (R : Type*) [CommRing R] where
  toFun : R → R
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul' : ∀ x y, toFun (x * y) = x * toFun y + y * toFun x

instance {R : Type*} [CommRing R] : FunLike (RingDeriv R) R R where
  coe := RingDeriv.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace RingDeriv

variable {R : Type*} [CommRing R] (δ : RingDeriv R)

@[simp] theorem map_add (x y : R) : δ (x + y) = δ x + δ y := δ.map_add' x y

theorem leibniz (x y : R) : δ (x * y) = x * δ y + y * δ x := δ.map_mul' x y

@[simp] theorem map_zero : δ 0 = 0 := by
  have h := δ.map_add 0 0; rw [add_zero] at h
  exact add_left_cancel (a := δ 0) (by rw [add_zero]; exact h.symm)

@[simp] theorem map_neg (x : R) : δ (-x) = -δ x := by
  have h := δ.map_add x (-x); rw [add_neg_cancel, δ.map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

@[simp] theorem map_sub (x y : R) : δ (x - y) = δ x - δ y := by
  rw [sub_eq_add_neg, δ.map_add, δ.map_neg, ← sub_eq_add_neg]

@[simp] theorem map_one : δ 1 = 0 := by
  have h := δ.leibniz 1 1; rw [one_mul, one_mul] at h
  exact add_left_cancel (a := δ 1) (by rw [add_zero]; exact h.symm)

theorem map_sum {ι : Type*} (S : Finset ι) (f : ι → R) :
    δ (∑ i ∈ S, f i) = ∑ i ∈ S, δ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [δ.map_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, δ.map_add, ih, Finset.sum_insert ha]

theorem map_pow (x : R) (n : ℕ) : δ (x ^ n) = (n : R) * x ^ (n - 1) * δ x := by
  induction n with
  | zero => simp [δ.map_one]
  | succ n ih =>
    rw [pow_succ, δ.leibniz, ih]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring

theorem map_div {F : Type*} [Field F] (δ : RingDeriv F) (a b : F) (hb : b ≠ 0) :
    δ (a / b) = (b * δ a - a * δ b) / b ^ 2 := by
  have h1 : δ a = δ ((a / b) * b) := by rw [div_mul_cancel₀ _ hb]
  rw [δ.leibniz] at h1
  have h2 : b * δ a = a * δ b + b ^ 2 * δ (a / b) := by
    have := congrArg (b * ·) h1
    field_simp [hb] at this ⊢
    linear_combination this
  field_simp [hb]
  linear_combination -h2

end RingDeriv

private def liftDerivFracJet {R : Type*} [CommRing R] [IsDomain R] (δ : RingDeriv R) :
    FractionRing R →+* TrivSqZeroExt (FractionRing R) (FractionRing R) :=
  let inc := algebraMap R (FractionRing R)
  let jetR : R →+* TrivSqZeroExt (FractionRing R) (FractionRing R) :=
    { toFun := fun a => (inc a, inc (δ a))
      map_zero' := by apply TrivSqZeroExt.ext <;> simp [inc]
      map_one' := by apply TrivSqZeroExt.ext <;> simp [inc]
      map_add' := fun a b => by
        apply TrivSqZeroExt.ext
        · exact map_add inc a b
        · change inc (δ (a + b)) = inc (δ a) + inc (δ b)
          rw [δ.map_add, map_add]
      map_mul' := fun a b => by
        apply TrivSqZeroExt.ext
        · exact map_mul inc a b
        · change inc (δ (a * b)) = inc a * inc (δ b) + inc (δ a) * inc b
          rw [δ.leibniz, map_add, map_mul, map_mul, mul_comm (inc b)] }
  IsLocalization.lift (M := nonZeroDivisors R) (g := jetR) fun d =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (show IsUnit (inc d.val) from
      ((map_ne_zero_iff inc (IsFractionRing.injective R (FractionRing R))).mpr
        (nonZeroDivisors.ne_zero d.property)).isUnit)

/-- Lift any `RingDeriv` on an integral domain `R` to `FractionRing R`. -/
def liftDerivFrac {R : Type*} [CommRing R] [IsDomain R]
    (δ : RingDeriv R) : RingDeriv (FractionRing R) := by
  let jetF := liftDerivFracJet δ
  have hfst : ∀ x : FractionRing R, (jetF x).fst = x := by
    let fst : TrivSqZeroExt (FractionRing R) (FractionRing R) →+* FractionRing R :=
      (TrivSqZeroExt.fstHom (FractionRing R) (FractionRing R) (FractionRing R)).toRingHom
    have heq : fst.comp jetF = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors R)
      apply RingHom.ext; intro a
      change (liftDerivFracJet δ (algebraMap R (FractionRing R) a)).fst = algebraMap R (FractionRing R) a
      rw [liftDerivFracJet, IsLocalization.lift_eq]; rfl
    exact RingHom.congr_fun heq
  exact
    { toFun := fun x => (jetF x).snd
      map_add' := fun x y => by rw [map_add]; rfl
      map_mul' := fun x y => by
        rw [map_mul]
        change (jetF x).fst * (jetF y).snd + (jetF x).snd * (jetF y).fst = _
        rw [hfst x, hfst y, mul_comm (jetF x).snd y] }

theorem liftDerivFrac_alg {R : Type*} [CommRing R] [IsDomain R]
    (δ : RingDeriv R) (a : R) :
    liftDerivFrac δ (algebraMap R (FractionRing R) a) = algebraMap R (FractionRing R) (δ a) := by
  change (liftDerivFracJet δ (algebraMap R (FractionRing R) a)).snd = _
  rw [liftDerivFracJet, IsLocalization.lift_eq]
  rfl

/-- Lift a `RingDeriv` on `R` coefficientwise to `Polynomial R`. -/
def polyCoeffDeriv {R : Type*} [CommRing R] (δ : RingDeriv R) : RingDeriv (Polynomial R) where
  toFun P := P.sum fun n c => Polynomial.monomial n (δ c)
  map_add' P Q := by
    apply Polynomial.ext; intro n
    have hS : ∀ (T : Polynomial R),
        (T.sum fun m c => Polynomial.monomial m (δ c)).coeff n = δ (T.coeff n) := by
      intro T
      rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
      by_cases hn : n ∈ T.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
        · intro h; exact (h hn).elim
      · rw [Polynomial.notMem_support_iff.mp hn, δ.map_zero]
        apply Finset.sum_eq_zero; intro b hb
        have hne : b ≠ n := fun h => hn (h ▸ hb)
        simp [Polynomial.coeff_monomial, hne]
    rw [Polynomial.coeff_add, hS (P + Q), hS P, hS Q, Polynomial.coeff_add, δ.map_add]
  map_mul' P Q := by
    apply Polynomial.ext; intro n
    have hS : ∀ (T : Polynomial R) (k : ℕ),
        (T.sum fun m c => Polynomial.monomial m (δ c)).coeff k = δ (T.coeff k) := by
      intro T k
      rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
      by_cases hk : k ∈ T.support
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
        · intro h; exact (h hk).elim
      · rw [Polynomial.notMem_support_iff.mp hk, δ.map_zero]
        apply Finset.sum_eq_zero; intro b hb
        have hne : b ≠ k := fun h => hk (h ▸ hb)
        simp [Polynomial.coeff_monomial, hne]
    rw [hS (P * Q) n, Polynomial.coeff_add, mul_comm Q (P.sum _), Polynomial.coeff_mul,
      Polynomial.coeff_mul, Polynomial.coeff_mul, δ.map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro uv _
    simp only [hS, δ.leibniz]
    ring

theorem polyCoeffDeriv_coeff {R : Type*} [CommRing R] (δ : RingDeriv R)
    (P : Polynomial R) (n : ℕ) : (polyCoeffDeriv δ P).coeff n = δ (P.coeff n) := by
  change (P.sum fun m c => Polynomial.monomial m (δ c)).coeff n = _
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro h; exact (h hn).elim
  · rw [Polynomial.notMem_support_iff.mp hn, δ.map_zero]
    apply Finset.sum_eq_zero; intro b hb
    have hne : b ≠ n := fun h => hn (h ▸ hb)
    simp [Polynomial.coeff_monomial, hne]

theorem polyCoeffDeriv_C {R : Type*} [CommRing R] (δ : RingDeriv R) (c : R) :
    polyCoeffDeriv δ (Polynomial.C c) = Polynomial.C (δ c) := by
  apply Polynomial.ext; intro n
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

theorem polyCoeffDeriv_X {R : Type*} [CommRing R] (δ : RingDeriv R) :
    polyCoeffDeriv δ (Polynomial.X : Polynomial R) = 0 := by
  apply Polynomial.ext; intro n
  rw [polyCoeffDeriv_coeff, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

/-- `z_i`-partial derivation on `Equation = Polynomial Seeds`. -/
def eqDZ (i : Fin 2) : RingDeriv Equation :=
  polyCoeffDeriv
    { toFun := fun s => MvPolynomial.pderiv i s
      map_add' := fun x y => map_add _ x y
      map_mul' := fun x y => by rw [(MvPolynomial.pderiv i).leibniz, smul_eq_mul, smul_eq_mul] }

/-- `x`-partial derivation on `Equation = Polynomial Seeds`. -/
def eqDX : RingDeriv Equation :=
  polyCoeffDeriv
    { toFun := fun s => Differential.deriv s
      map_add' := fun x y => map_add _ x y
      map_mul' := fun P Q => by
        simpa [smul_eq_mul] using (Differential.deriv (R := Seeds)).leibniz' P Q }

/-- `y₀`-partial derivation on `Equation = Polynomial Seeds`. -/
def eqDY0 : RingDeriv Equation :=
  { toFun := fun P => P.derivative
    map_add' := fun P Q => Polynomial.derivative_add
    map_mul' := fun P Q => by rw [Polynomial.derivative_mul]; ring }

theorem eqDZ_coeff (i : Fin 2) (P : Equation) (k : ℕ) :
    (eqDZ i P).coeff k = MvPolynomial.pderiv i (P.coeff k) :=
  polyCoeffDeriv_coeff _ P k

theorem eqDZ_C (i : Fin 2) (c : Seeds) :
    eqDZ i (Polynomial.C c) = Polynomial.C (MvPolynomial.pderiv i c) :=
  polyCoeffDeriv_C _ c

theorem eqDZ_X (i : Fin 2) : eqDZ i Polynomial.X = 0 :=
  polyCoeffDeriv_X _

theorem eqDX_coeff (P : Equation) (k : ℕ) :
    (eqDX P).coeff k = Differential.deriv (P.coeff k) :=
  polyCoeffDeriv_coeff _ P k

/-- Lifted derivations `dZ i`, `dX`, `dY0` on `K0 = FractionRing Equation`. -/
def dZ (i : Fin 2) : RingDeriv K0 := liftDerivFrac (eqDZ i)
def dX : RingDeriv K0 := liftDerivFrac eqDX
def dY0 : RingDeriv K0 := liftDerivFrac eqDY0

private theorem dZ_alg (i : Fin 2) (f : Equation) :
    dZ i (algebraMap Equation K0 f) = algebraMap Equation K0 (eqDZ i f) :=
  liftDerivFrac_alg (eqDZ i) f

private theorem dX_alg (f : Equation) :
    dX (algebraMap Equation K0 f) = algebraMap Equation K0 (eqDX f) :=
  liftDerivFrac_alg eqDX f

private theorem dY0_alg (f : Equation) :
    dY0 (algebraMap Equation K0 f) = algebraMap Equation K0 f.derivative :=
  liftDerivFrac_alg eqDY0 f

theorem dX_div (a b : K0) (hb : b ≠ 0) :
    dX (a / b) = (b * dX a - a * dX b) / b ^ 2 :=
  dX.map_div a b hb

theorem dY0_div (a b : K0) (hb : b ≠ 0) :
    dY0 (a / b) = (b * dY0 a - a * dY0 b) / b ^ 2 :=
  dY0.map_div a b hb

theorem charP_FX : CharP FX p :=
  charP_of_injective_ringHom (f := (algebraMap (Polynomial L) FX).comp (Polynomial.C.comp (algebraMap K L)))
    ((IsFractionRing.injective (Polynomial L) FX).comp
      (Polynomial.C_injective.comp (algebraMap K L).injective)) p

theorem charP_K0 : CharP K0 p := by
  haveI : CharP FX p := charP_FX
  exact charP_of_injective_ringHom
    (f := (algebraMap Equation K0).comp (Polynomial.C.comp (MvPolynomial.C : FX →+* Seeds)))
    ((IsFractionRing.injective Equation K0).comp
      (Polynomial.C_injective.comp (MvPolynomial.C_injective (σ := Fin 2) (R := FX)))) p

theorem two_ne_zero_K0 : (2 : K0) ≠ 0 := by
  haveI : CharP K0 p := charP_K0
  intro h
  have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K0 p 2).mp (by simpa using h)
  have h2 : p ≤ 2 := Nat.le_of_dvd (by decide) hd
  exact absurd h2 (by decide)

/-! ### 2. Order-2 Differential Substitution `(y₁*, y₂*)` and Seed Jacobian `jacDet G` -/

/-- `y₁* = -G₀ / G₁ ∈ K0`. -/
def y1Star (G : Jet) : K0 :=
  -(algebraMap Equation K0 (G.coeff 0)) / algebraMap Equation K0 (G.coeff 1)

/-- Total `x`-derivation along `G = 0`: `D_x^{tot}(f) = dX f + y₁* * dY0 f`. -/
def totDX (G : Jet) (f : K0) : K0 :=
  dX f + y1Star G * dY0 f

/-- `y₂* = (1/2) * D_x^{tot}(y₁*) ∈ K0`. -/
def y2Star (G : Jet) : K0 :=
  (2 : K0)⁻¹ * totDX G (y1Star G)

/-- Cleared numerator `P2 G : Equation` such that `y2Star G = P2 G / (2 * G₁^3)`. -/
def P2 (G : Jet) : Equation :=
  let G0 := G.coeff 0
  let G1 := G.coeff 1
  G1 * G0 * (G0.derivative + eqDX G1) - G1 ^ 2 * eqDX G0 - G0 ^ 2 * G1.derivative

theorem y2Star_eq_div (G : Jet) (hG1 : G.coeff 1 ≠ 0) :
    y2Star G = algebraMap Equation K0 (P2 G) / (2 * algebraMap Equation K0 (G.coeff 1) ^ 3) := by
  let inc := algebraMap Equation K0
  have h1ne : inc (G.coeff 1) ≠ 0 :=
    (map_ne_zero_iff inc (IsFractionRing.injective Equation K0)).mpr hG1
  have h2ne : (2 : K0) ≠ 0 := two_ne_zero_K0
  unfold y2Star totDX y1Star P2
  rw [dX_div _ _ h1ne, dY0_div _ _ h1ne, dX.map_neg, dY0.map_neg, dX_alg, dX_alg, dY0_alg, dY0_alg]
  simp only [map_sub, map_add, map_mul, map_pow]
  have hrat : ∀ (a b da db a' b' : K0), b ≠ 0 → (2 : K0) ≠ 0 →
      (2 : K0)⁻¹ * ((b * -da - -a * db) / b ^ 2 + -a / b * ((b * -a' - -a * b') / b ^ 2)) =
        (b * a * (a' + db) - b ^ 2 * da - a ^ 2 * b') / (2 * b ^ 3) := by
    intro a b da db a' b' hb h2
    field_simp [hb, h2]
    ring
  exact hrat _ _ _ _ _ _ h1ne h2ne

/-- Order-2 substitution homomorphism `substEval2 G : Jet2 →+* K0`. -/
def substEval2 (G : Jet) : Jet2 →+* K0 :=
  MvPolynomial.eval₂Hom ((algebraMap Equation K0).comp Polynomial.C)
    ![algebraMap Equation K0 Polynomial.X, y1Star G, y2Star G]

/-- The `2 × 2` seed Jacobian determinant `∂(y₁*, y₂*) / ∂(z₀, z₁) ∈ K0`. -/
def jacDet (G : Jet) : K0 :=
  dZ 0 (y1Star G) * dZ 1 (y2Star G) - dZ 1 (y1Star G) * dZ 0 (y2Star G)

/-- Coefficientwise `z_i`-derivative on `Jet2 = MvPolynomial (Fin 3) Seeds`. -/
def jet2DZ (i : Fin 2) : Jet2 →ₗ[FX] Jet2 where
  toFun P := ∑ e ∈ P.support, MvPolynomial.monomial e (MvPolynomial.pderiv i (P.coeff e))
  map_add' P Q := by
    apply MvPolynomial.ext; intro e
    have hcoeff (R : Jet2) :
        (∑ d ∈ R.support, MvPolynomial.monomial d (MvPolynomial.pderiv i (R.coeff d))).coeff e =
          MvPolynomial.pderiv i (R.coeff e) := by
      rw [MvPolynomial.coeff_sum]
      by_cases he : e ∈ R.support
      · rw [Finset.sum_eq_single e]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl]
        · intro d _ hne; rw [MvPolynomial.coeff_monomial, if_neg hne]
        · intro h; exact (h he).elim
      · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
        apply Finset.sum_eq_zero; intro d hd
        rw [MvPolynomial.coeff_monomial, ite_eq_right (fun (h : d = e) => he (h ▸ hd))]
    rw [MvPolynomial.coeff_add, hcoeff (P + Q), hcoeff P, hcoeff Q, MvPolynomial.coeff_add, map_add]
  map_smul' c P := by
    apply MvPolynomial.ext; intro e
    have hcoeff (R : Jet2) :
        (∑ d ∈ R.support, MvPolynomial.monomial d (MvPolynomial.pderiv i (R.coeff d))).coeff e =
          MvPolynomial.pderiv i (R.coeff e) := by
      rw [MvPolynomial.coeff_sum]
      by_cases he : e ∈ R.support
      · rw [Finset.sum_eq_single e]
        · simp [MvPolynomial.coeff_monomial]
        · intro d _ hne; simp [MvPolynomial.coeff_monomial, hne]
        · intro h; exact (h he).elim
      · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
        apply Finset.sum_eq_zero; intro d hd
        have hne : d ≠ e := fun h => he (h ▸ hd)
        simp [MvPolynomial.coeff_monomial, hne]
    rw [RingHom.id_apply, MvPolynomial.coeff_smul, hcoeff (c • P), hcoeff P,
      MvPolynomial.coeff_smul]
    exact (MvPolynomial.pderiv i).toLinearMap.map_smul c (P.coeff e)

theorem coeff_jet2DZ (i : Fin 2) (P : Jet2) (e : Fin 3 →₀ ℕ) :
    (jet2DZ i P).coeff e = MvPolynomial.pderiv i (P.coeff e) := by
  change (∑ d ∈ P.support, MvPolynomial.monomial d (MvPolynomial.pderiv i (P.coeff d))).coeff e = _
  rw [MvPolynomial.coeff_sum]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · simp [MvPolynomial.coeff_monomial]
    · intro d _ hne; simp [MvPolynomial.coeff_monomial, hne]
    · intro h; exact (h he).elim
  · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
    apply Finset.sum_eq_zero; intro d hd
    have hne : d ≠ e := fun h => he (h ▸ hd)
    simp [MvPolynomial.coeff_monomial, hne]

theorem jet2DZ_monomial (i : Fin 2) (e : Fin 3 →₀ ℕ) (s : Seeds) :
    jet2DZ i (MvPolynomial.monomial e s) = MvPolynomial.monomial e (MvPolynomial.pderiv i s) := by
  apply MvPolynomial.ext; intro d
  rw [coeff_jet2DZ, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

theorem jet2DZ_comm_pderiv (i : Fin 2) (j : Fin 3) (P : Jet2) :
    jet2DZ i (MvPolynomial.pderiv j P) = MvPolynomial.pderiv j (jet2DZ i P) := by
  apply MvPolynomial.ext; intro e
  rw [coeff_jet2DZ, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, coeff_jet2DZ]
  have hcast : ∀ (n : ℕ) (s : Seeds),
      MvPolynomial.pderiv i (s * (n : Seeds)) = MvPolynomial.pderiv i s * (n : Seeds) := by
    intro n s
    have hC : (n : Seeds) = MvPolynomial.C (n : FX) := by simp
    rw [(MvPolynomial.pderiv i).leibniz, smul_eq_mul, smul_eq_mul, hC, MvPolynomial.pderiv_C,
      mul_zero, zero_add, mul_comm]
  have h1 : ((e j : Seeds) + 1) = ((e j + 1 : ℕ) : Seeds) := by push_cast; rfl
  rw [h1]
  exact hcast (e j + 1) (P.coeff (e + Finsupp.single j 1))

/-! ### 3. Chain Rule, Shift Invariance of `evaluated2`, and Case A (`jacDet G ≠ 0`) -/

/-- Exact chain rule for `dZ i (substEval2 G P)`. -/
theorem dZ_substEval2 (G : Jet) (i : Fin 2) (P : Jet2) :
    dZ i (substEval2 G P) =
      substEval2 G (jet2DZ i P) +
      substEval2 G (MvPolynomial.pderiv 1 P) * dZ i (y1Star G) +
      substEval2 G (MvPolynomial.pderiv 2 P) * dZ i (y2Star G) := by
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    simp only [map_add, (dZ i).map_add, h₁, h₂]; ring
  | monomial e s =>
    rw [jet2DZ_monomial]
    have hmon (d : Fin 3 →₀ ℕ) (c : Seeds) :
        substEval2 G (MvPolynomial.monomial d c) =
          algebraMap Equation K0 (Polynomial.C c) *
            (algebraMap Equation K0 Polynomial.X) ^ d 0 *
            (y1Star G) ^ d 1 * (y2Star G) ^ d 2 := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow]
      simp [substEval2, mul_assoc]
    have hdZ_C (c : Seeds) :
        dZ i (algebraMap Equation K0 (Polynomial.C c)) =
          algebraMap Equation K0 (Polynomial.C (MvPolynomial.pderiv i c)) := by
      rw [dZ_alg, eqDZ_C]
    have hdZ_X : dZ i (algebraMap Equation K0 Polynomial.X) = 0 := by
      rw [dZ_alg, eqDZ_X, map_zero]
    have hpd (j : Fin 3) :
        MvPolynomial.pderiv j (MvPolynomial.monomial e s) =
          if e j = 0 then 0
          else MvPolynomial.monomial (e - Finsupp.single j 1) (s * (e j : Seeds)) := by
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
      by_cases h0 : e j = 0
      · rw [if_pos h0, MvPolynomial.coeff_zero]
        have hne : e ≠ d + Finsupp.single j 1 := by
          intro heq; have := congrArg (fun f : Fin 3 →₀ ℕ => f j) heq; simp [h0] at this
        simp [hne]
      · rw [if_neg h0, MvPolynomial.coeff_monomial]
        by_cases heq : e = d + Finsupp.single j 1
        · have heq' : e - Finsupp.single j 1 = d := by rw [heq]; simp
          have hval : e j = d j + 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f j) heq
          rw [if_pos heq, if_pos heq', hval]; simp [Nat.cast_add]
        · have hne' : e - Finsupp.single j 1 ≠ d := by
            intro h; apply heq; ext k
            by_cases hk : k = j
            · subst hk; have := congrArg (fun f : Fin 3 →₀ ℕ => f k) h; simp at this ⊢; omega
            · have := congrArg (fun f : Fin 3 →₀ ℕ => f k) h
              simp [Finsupp.single_eq_of_ne hk] at this ⊢; exact this
          simp [heq, hne']
    rw [hmon, hmon]
    have hleib : dZ i (algebraMap Equation K0 (Polynomial.C s) *
        (algebraMap Equation K0 Polynomial.X) ^ e 0 * (y1Star G) ^ e 1 * (y2Star G) ^ e 2) =
      dZ i (algebraMap Equation K0 (Polynomial.C s)) *
        (algebraMap Equation K0 Polynomial.X) ^ e 0 * (y1Star G) ^ e 1 * (y2Star G) ^ e 2 +
      algebraMap Equation K0 (Polynomial.C s) * (algebraMap Equation K0 Polynomial.X) ^ e 0 *
        ((e 1 : K0) * (y1Star G) ^ (e 1 - 1) * dZ i (y1Star G)) * (y2Star G) ^ e 2 +
      algebraMap Equation K0 (Polynomial.C s) * (algebraMap Equation K0 Polynomial.X) ^ e 0 *
        (y1Star G) ^ e 1 * ((e 2 : K0) * (y2Star G) ^ (e 2 - 1) * dZ i (y2Star G)) := by
      have hpow : ∀ (a : K0) (n : ℕ), dZ i (a ^ n) = (n : K0) * a ^ (n - 1) * dZ i a :=
        fun a n => (dZ i).map_pow a n
      simp only [(dZ i).leibniz, hpow, hdZ_X, mul_zero, zero_mul, add_zero]
      ring
    rw [hleib, hdZ_C]
    have hterm1 : substEval2 G (MvPolynomial.pderiv 1 (MvPolynomial.monomial e s)) =
        algebraMap Equation K0 (Polynomial.C s) * (algebraMap Equation K0 Polynomial.X) ^ e 0 *
          ((e 1 : K0) * (y1Star G) ^ (e 1 - 1)) * (y2Star G) ^ e 2 := by
      rw [hpd 1]
      split_ifs with h0
      · simp [h0]
      · rw [hmon, map_mul, map_mul, map_natCast, map_natCast]
        have h0' : (e - Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 0 = e 0 := by simp
        have h1' : (e - Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 1 = e 1 - 1 := by simp
        have h2' : (e - Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 = e 2 := by simp
        rw [h0', h1', h2']; ring
    have hterm2 : substEval2 G (MvPolynomial.pderiv 2 (MvPolynomial.monomial e s)) =
        algebraMap Equation K0 (Polynomial.C s) * (algebraMap Equation K0 Polynomial.X) ^ e 0 *
          (y1Star G) ^ e 1 * ((e 2 : K0) * (y2Star G) ^ (e 2 - 1)) := by
      rw [hpd 2]
      split_ifs with h0
      · simp [h0]
      · rw [hmon, map_mul, map_mul, map_natCast, map_natCast]
        have h0' : (e - Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 0 = e 0 := by simp
        have h1' : (e - Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 1 = e 1 := by simp
        have h2' : (e - Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 = e 2 - 1 := by simp
        rw [h0', h1', h2']; ring
    rw [hterm1, hterm2]; ring

/-- Connecting `cleared2 D i 1` with `jet2DZ i` via `centerEval2`. -/
private theorem centerEval2_sourceHasse2_one (i : Fin 2) (Q : Source2) :
    centerEval2 (sourceHasse2 i 1 Q) = jet2DZ i (centerEval2 Q) := by
  apply MvPolynomial.ext; intro e
  have hbase_coeff (p : Polynomial SeedPoly) (u : Fin 2 →₀ ℕ) :
      ((Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (Algebra.ofId L FX))
          (MvPolynomial.C (algebraMap (Polynomial L) FX Polynomial.X))
          (fun _ => Commute.all _ _)) p).coeff u =
        algebraMap (Polynomial L) FX (∑ a ∈ p.support, Polynomial.monomial a ((p.coeff a).coeff u)) := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add, MvPolynomial.coeff_add, h₁, h₂, ← map_add]
      congr 1; apply Polynomial.ext; intro a
      have hS (r : Polynomial SeedPoly) :
          (∑ x ∈ r.support, (Polynomial.monomial x ((r.coeff x).coeff u)).coeff a) = (r.coeff a).coeff u := by
        by_cases ha : a ∈ r.support
        · rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hne; simp [Polynomial.coeff_monomial, hne]
          · intro h; exact (h ha).elim
        · rw [Polynomial.notMem_support_iff.mp ha, MvPolynomial.coeff_zero]
          apply Finset.sum_eq_zero; intro x hx
          have hne : x ≠ a := fun h => ha (h ▸ hx)
          simp [Polynomial.coeff_monomial, hne]
      rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
        Polynomial.finsetSum_coeff, hS (p₁ + p₂), hS p₁, hS p₂, Polynomial.coeff_add,
        MvPolynomial.coeff_add]
    | monomial a s =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : (Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (Algebra.ofId L FX))
          (MvPolynomial.C (algebraMap (Polynomial L) FX Polynomial.X))
          (fun _ => Commute.all _ _)) (Polynomial.C s) =
          MvPolynomial.map (algebraMap L FX) s := by
        simp [Polynomial.eval₂AlgHom_apply]
      have hX : (Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (σ := Fin 2) (Algebra.ofId L FX))
          (MvPolynomial.C (σ := Fin 2) (algebraMap (Polynomial L) FX Polynomial.X))
          (fun _ => Commute.all _ _)) Polynomial.X =
          MvPolynomial.C (σ := Fin 2) (algebraMap (Polynomial L) FX Polynomial.X) := by
        simp [Polynomial.eval₂AlgHom_apply]
      rw [hC, hX, ← map_pow MvPolynomial.C, mul_comm, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_map, Polynomial.C_mul_X_pow_eq_monomial]
      by_cases hs : s = 0
      · subst hs; simp
      · rw [Polynomial.support_monomial a hs, Finset.sum_singleton, Polynomial.coeff_monomial_same,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        simp [IsScalarTower.algebraMap_apply L (Polynomial L) FX, Polynomial.algebraMap_eq, mul_comm]
  apply MvPolynomial.ext; intro u
  rw [coeff_jet2DZ, MvPolynomial.coeff_pderiv]
  simp only [centerEval2, MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map, AlgHom.coe_toRingHom]
  change ((Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (Algebra.ofId L FX))
      (MvPolynomial.C (algebraMap (Polynomial L) FX Polynomial.X))
      (fun _ => Commute.all _ _)) ((sourceHasse2 i 1 Q).coeff e)).coeff u =
    ((Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (Algebra.ofId L FX))
      (MvPolynomial.C (algebraMap (Polynomial L) FX Polynomial.X))
      (fun _ => Commute.all _ _)) (Q.coeff e)).coeff (u + Finsupp.single i 1) * (↑(u i) + 1)
  rw [hbase_coeff, hbase_coeff, sourceHasse2, coeff_mapSource2Coeff]
  have h1 : (∑ a ∈ (mapPolyCoeff (K1_14_1_3.seedCoeff i 1) (Q.coeff e)).support,
        Polynomial.monomial a (((mapPolyCoeff (K1_14_1_3.seedCoeff i 1) (Q.coeff e)).coeff a).coeff u)) =
      (u i + 1 : Polynomial L) *
        ∑ a ∈ (Q.coeff e).support, Polynomial.monomial a (((Q.coeff e).coeff a).coeff (u + Finsupp.single i 1)) := by
    apply Polynomial.ext; intro a
    rw [Polynomial.finsetSum_coeff]
    have hS (r : Polynomial SeedPoly) (v : Fin 2 →₀ ℕ) :
        (∑ x ∈ r.support, (Polynomial.monomial x ((r.coeff x).coeff v)).coeff a) = (r.coeff a).coeff v := by
      by_cases ha : a ∈ r.support
      · rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hne; simp [Polynomial.coeff_monomial, hne]
        · intro h; exact (h ha).elim
      · rw [Polynomial.notMem_support_iff.mp ha, MvPolynomial.coeff_zero]
        apply Finset.sum_eq_zero; intro x hx
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        simp [Polynomial.coeff_monomial, hne]
    rw [hS, coeff_mapPolyCoeff, seedCoeff_coeff_eq, Nat.choose_one_right]
    have hmul : ((u i + 1 : Polynomial L) *
        ∑ x ∈ (Q.coeff e).support, Polynomial.monomial x (((Q.coeff e).coeff x).coeff (u + Finsupp.single i 1))).coeff a =
      ((u i + 1 : L)) * (∑ x ∈ (Q.coeff e).support,
        (Polynomial.monomial x (((Q.coeff e).coeff x).coeff (u + Finsupp.single i 1))).coeff a) := by
      rw [← Nat.cast_one, ← Nat.cast_add, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
        Polynomial.finsetSum_coeff]
      simp
    rw [hmul, hS]; push_cast; ring
  rw [h1, map_mul]
  simp [Nat.cast_add, mul_comm]

/-- `evaluated2` is closed under `jet2DZ i` with weight step `3 * h`! -/
theorem jet2DZ_mem_evaluated2 {h m B J U W : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (word : I → L) (i : Fin 2) {P : Jet2}
    (hP : P ∈ evaluated2 Crt word m B J U W) :
    jet2DZ i P ∈ evaluated2 Crt word m B J U (W + 3 * h) := by
  refine Submodule.span_induction (p := fun P _ => jet2DZ i P ∈ evaluated2 Crt word m B J U (W + 3 * h))
    ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨Q, hQ, rfl⟩
    have hcl := cleared2_mem_complete2 Crt word i 1 hQ
    rw [Nat.mul_one] at hcl
    have hmem : centerEval2 (cleared2 D i 1 Q) ∈ evaluated2 Crt word m B J U (W + 3 * h) :=
      Submodule.subset_span ⟨cleared2 D i 1 Q, hcl, rfl⟩
    have hce : centerEval2 (cleared2 D i 1 Q) =
        (algebraMap (Polynomial L) FX (D.block i ^ 3)) • jet2DZ i (centerEval2 Q) := by
      rw [cleared2, map_mul, centerEval2_sourceHasse2_one]
      have hsrc : centerEval2 (MvPolynomial.C (K1_14_1_3.sourceX (D.block i ^ (3 * 1)))) =
          MvPolynomial.C (MvPolynomial.C (algebraMap (Polynomial L) FX (D.block i ^ 3))) := by
        rw [Nat.mul_one, centerEval2, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C]
        congr 1
        induction (D.block i ^ 3) using Polynomial.induction_on' with
        | add f g hf hg =>
          have hadd : K1_14_1_3.sourceX (f + g) = K1_14_1_3.sourceX f + K1_14_1_3.sourceX g :=
            Polynomial.map_add _
          rw [hadd, map_add, hf, hg, map_add, map_add]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, K1_14_1_3.sourceX, Polynomial.map_mul,
            Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow]
          have hC : (Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (σ := Fin 2) (Algebra.ofId L FX))
              (MvPolynomial.C (σ := Fin 2) (algebraMap (Polynomial L) FX Polynomial.X))
              (fun _ => Commute.all _ _)) (Polynomial.C (MvPolynomial.C c)) =
              MvPolynomial.C (σ := Fin 2) (algebraMap L FX c) := by
            simp [Polynomial.eval₂AlgHom_apply]
          have hX : (Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (σ := Fin 2) (Algebra.ofId L FX))
              (MvPolynomial.C (σ := Fin 2) (algebraMap (Polynomial L) FX Polynomial.X))
              (fun _ => Commute.all _ _)) Polynomial.X =
              MvPolynomial.C (σ := Fin 2) (algebraMap (Polynomial L) FX Polynomial.X) := by
            simp [Polynomial.eval₂AlgHom_apply]
          simp only [AlgHom.coe_toRingHom]
          rw [hC, hX, map_mul, map_pow, ← map_pow (MvPolynomial.C (σ := Fin 2) (R := FX)),
            ← map_mul (MvPolynomial.C (σ := Fin 2) (R := FX))]
          simp [IsScalarTower.algebraMap_apply L (Polynomial L) FX, Polynomial.algebraMap_eq]
      rw [hsrc]
      apply MvPolynomial.ext; intro e; apply MvPolynomial.ext; intro u
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_smul, smul_eq_mul]
    have hne : algebraMap (Polynomial L) FX (D.block i ^ 3) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) FX)).mpr
        (pow_ne_zero 3 (D.monic i).ne_zero)
    rw [hce] at hmem
    have hinv := (evaluated2 Crt word m B J U (W + 3 * h)).smul_mem
      (algebraMap (Polynomial L) FX (D.block i ^ 3))⁻¹ hmem
    rwa [inv_smul_smul₀ hne] at hinv
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Iterated `jet2DZ` preserves `evaluated2` with step `3 * h * (r₀ + r₁)`. -/
theorem jet2DZ_iter_mem_evaluated2 {h m B J U W : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (word : I → L) (r0 r1 : ℕ) {P : Jet2}
    (hP : P ∈ evaluated2 Crt word m B J U W) :
    (jet2DZ 0)^[r0] ((jet2DZ 1)^[r1] P) ∈ evaluated2 Crt word m B J U (W + 3 * h * (r0 + r1)) := by
  induction r0 with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_add]
    induction r1 with
    | zero => simpa using hP
    | succ r1 ih =>
      rw [Function.iterate_succ_apply', Nat.mul_succ, ← Nat.add_assoc]
      exact jet2DZ_mem_evaluated2 Crt word 1 ih
  | succ r0 ih =>
    rw [Function.iterate_succ_apply', show r0 + 1 + r1 = (r0 + r1) + 1 by omega,
      Nat.mul_succ, ← Nat.add_assoc]
    exact jet2DZ_mem_evaluated2 Crt word 0 ih

/-- **Core 2×2 Jacobian Vanishing Induction:**
If `jacDet G ≠ 0` and `P` has `(y₁, y₂)`-degree `≤ k < p`, and `substEval2 G` vanishes on all
`z`-derivatives of `P` of order `r₀ + r₁ ≤ k`, then `P` has `(y₁, y₂)`-degree `< k`! -/
theorem vanish_of_all_shifts (G : Jet) (hJ : jacDet G ≠ 0) :
    ∀ (k : ℕ), k < p → ∀ (P : Jet2),
      (∀ e ∈ P.support, e 1 + e 2 ≤ k) →
      (∀ r0 r1, r0 + r1 ≤ k → substEval2 G ((jet2DZ 0)^[r0] ((jet2DZ 1)^[r1] P)) = 0) →
      ∀ e ∈ P.support, e 1 + e 2 < k := by
  intro k
  induction k with
  | zero =>
    intro _ P hdeg hall e he
    have h0 : substEval2 G P = 0 := hall 0 0 (by omega)
    -- Since `e 1 + e 2 = 0` for all `e ∈ P.support`, `P` is purely a polynomial in `y₀`:
    let polyY0 : Equation := ∑ d ∈ P.support, Polynomial.monomial (d 0) (P.coeff d)
    have hsub_eq : substEval2 G P = algebraMap Equation K0 polyY0 := by
      conv_lhs => rw [P.as_sum, map_sum]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro d hd
      have hd0 := hdeg d hd
      have hd1 : d 1 = 0 := by omega
      have hd2 : d 2 = 0 := by omega
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_three, hd1, hd2, pow_zero, pow_zero, mul_one, mul_one, map_pow,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      simp [substEval2]
    rw [hsub_eq] at h0
    have hpoly0 : polyY0 = 0 :=
      IsFractionRing.injective Equation K0 (h0.trans (map_zero _).symm)
    have hce : polyY0.coeff (e 0) = 0 := by rw [hpoly0, Polynomial.coeff_zero]
    have hce' : polyY0.coeff (e 0) = P.coeff e := by
      unfold polyY0
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single e]
      · simp
      · intro d hd hne
        have hne0 : d 0 ≠ e 0 := by
          intro h0eq; apply hne
          have hd0 := hdeg d hd; have he0 := hdeg e he
          ext j; fin_cases j <;> simp <;> omega
        simp [Polynomial.coeff_monomial, hne0]
      · intro h; exact (h he).elim
    exact absurd (hce'.symm.trans hce) (MvPolynomial.mem_support_iff.mp he)
  | succ k ih =>
    intro hkp P hdeg hall
    have hpd_vanish (r0 r1 : ℕ) (hr : r0 + r1 ≤ k) :
        substEval2 G ((jet2DZ 0)^[r0] ((jet2DZ 1)^[r1] (MvPolynomial.pderiv 1 P))) = 0 ∧
        substEval2 G ((jet2DZ 0)^[r0] ((jet2DZ 1)^[r1] (MvPolynomial.pderiv 2 P))) = 0 := by
      let Q := (jet2DZ 0)^[r0] ((jet2DZ 1)^[r1] P)
      have hcomm : ∀ (j : Fin 3),
          (jet2DZ 0)^[r0] ((jet2DZ 1)^[r1] (MvPolynomial.pderiv j P)) = MvPolynomial.pderiv j Q := by
        intro j
        have hstep : ∀ (i : Fin 2) (n : ℕ) (R : Jet2),
            (jet2DZ i)^[n] (MvPolynomial.pderiv j R) = MvPolynomial.pderiv j ((jet2DZ i)^[n] R) := by
          intro i n
          induction n with
          | zero => intro _; rfl
          | succ n ihn => intro R; rw [Function.iterate_succ_apply', ihn, jet2DZ_comm_pderiv, Function.iterate_succ_apply']
        rw [hstep 1 r1, hstep 0 r0]
      rw [hcomm 1, hcomm 2]
      have hQ0 : substEval2 G Q = 0 := hall r0 r1 (by omega)
      have hQ_d0 : substEval2 G (jet2DZ 0 Q) = 0 := by
        have := hall (r0 + 1) r1 (by omega)
        rwa [Function.iterate_succ_apply'] at this
      have hQ_d1 : substEval2 G (jet2DZ 1 Q) = 0 := by
        have hcomm01 : ∀ (n : ℕ) (R : Jet2), jet2DZ 1 ((jet2DZ 0)^[n] R) = (jet2DZ 0)^[n] (jet2DZ 1 R) := by
          intro n
          induction n with
          | zero => intro _; rfl
          | succ n ihn =>
            intro R
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihn]
            apply MvPolynomial.ext; intro e
            rw [coeff_jet2DZ, coeff_jet2DZ, coeff_jet2DZ, coeff_jet2DZ, MvPolynomial.pderiv_comm]
        have := hall r0 (r1 + 1) (by omega)
        rw [Function.iterate_succ_apply', ← hcomm01 r0] at this
        exact this
      have heq0 := dZ_substEval2 G 0 Q
      have heq1 := dZ_substEval2 G 1 Q
      rw [hQ0, (dZ 0).map_zero, hQ_d0, zero_add] at heq0
      rw [hQ0, (dZ 1).map_zero, hQ_d1, zero_add] at heq1
      set A := substEval2 G (MvPolynomial.pderiv 1 Q)
      set B := substEval2 G (MvPolynomial.pderiv 2 Q)
      have hA : jacDet G * A = 0 := by
        unfold jacDet
        linear_combination -dZ 1 (y2Star G) * heq0 + dZ 0 (y2Star G) * heq1
      have hB : jacDet G * B = 0 := by
        unfold jacDet
        linear_combination dZ 1 (y1Star G) * heq0 - dZ 0 (y1Star G) * heq1
      exact ⟨(mul_eq_zero.mp hA).resolve_left hJ, (mul_eq_zero.mp hB).resolve_left hJ⟩
    have hpd_deg (j : Fin 3) (hj : j = 1 ∨ j = 2) :
        ∀ e ∈ (MvPolynomial.pderiv j P).support, e 1 + e 2 ≤ k := by
      intro e he
      have hne : (MvPolynomial.pderiv j P).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      rw [MvPolynomial.coeff_pderiv] at hne
      have hneP : e + Finsupp.single j 1 ∈ P.support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have hle := hdeg _ hneP
      rcases hj with rfl | rfl <;> simp at hle <;> omega
    have h1 := ih (by omega) (MvPolynomial.pderiv 1 P) (hpd_deg 1 (Or.inl rfl))
      (fun r0 r1 hr => (hpd_vanish r0 r1 hr).1)
    have h2 := ih (by omega) (MvPolynomial.pderiv 2 P) (hpd_deg 2 (Or.inr rfl))
      (fun r0 r1 hr => (hpd_vanish r0 r1 hr).2)
    intro e he
    by_contra hnot
    have heq : e 1 + e 2 = k + 1 := by have := hdeg e he; omega
    haveI : CharP FX p := charP_FX
    have hcast_ne : ∀ (n : ℕ), 0 < n → n < p → (n : FX) ≠ 0 := by
      intro n hpos hlt hz
      have hd := (CharP.cast_eq_zero_iff FX p n).mp hz
      have := Nat.le_of_dvd hpos hd; omega
    by_cases he1 : 0 < e 1
    · let e' := e - Finsupp.single (1 : Fin 3) 1
      have he'_add : e' + Finsupp.single (1 : Fin 3) 1 = e := by
        ext j; fin_cases j <;> simp [e'] <;> omega
      have hne1 : (MvPolynomial.pderiv 1 P).coeff e' ≠ 0 := by
        rw [MvPolynomial.coeff_pderiv, he'_add, ← Nat.cast_one, ← Nat.cast_add]
        have h1eq : e' 1 + 1 = e 1 := by simp [e']; omega
        rw [h1eq]
        have hnz : (e 1 : Seeds) ≠ 0 := by
          rw [← map_natCast MvPolynomial.C]
          intro hz
          exact hcast_ne (e 1) he1 (by omega)
            (MvPolynomial.C_injective (σ := Fin 2) (R := FX) (hz.trans (map_zero _).symm))
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp he) hnz
      have hlt1 := h1 e' (MvPolynomial.mem_support_iff.mpr hne1)
      simp [e'] at hlt1; omega
    · have he2 : 0 < e 2 := by omega
      let e' := e - Finsupp.single (2 : Fin 3) 1
      have he'_add : e' + Finsupp.single (2 : Fin 3) 1 = e := by
        ext j; fin_cases j <;> simp [e'] <;> omega
      have hne2 : (MvPolynomial.pderiv 2 P).coeff e' ≠ 0 := by
        rw [MvPolynomial.coeff_pderiv, he'_add, ← Nat.cast_one, ← Nat.cast_add]
        have h2eq : e' 2 + 1 = e 2 := by simp [e']; omega
        rw [h2eq]
        have hnz : (e 2 : Seeds) ≠ 0 := by
          rw [← map_natCast MvPolynomial.C]
          intro hz
          exact hcast_ne (e 2) he2 (by omega)
            (MvPolynomial.C_injective (σ := Fin 2) (R := FX) (hz.trans (map_zero _).symm))
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp he) hnz
      have hlt2 := h2 e' (MvPolynomial.mem_support_iff.mpr hne2)
      simp [e'] at hlt2; omega

/-- Filtration subspaces of `Jet2` supported on `jetExpFinset B J × seedExpFinset U` with `e 1 + e 2 < k`. -/
private def jet2Filt (B J U k : ℕ) : Submodule FX Jet2 where
  carrier := {P | ∀ e u, (P.coeff e).coeff u ≠ 0 →
    grade2 e ≤ B ∧ jetOrder2 e ≤ J ∧ K1_14_1.seedWeight u ≤ U ∧ e 1 + e 2 < k}
  zero_mem' := fun _ _ h => by simp at h
  add_mem' := fun {P Q} hP hQ e u h => by
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add] at h
    by_cases hp : (P.coeff e).coeff u ≠ 0
    · exact hP e u hp
    · push Not at hp; rw [hp, zero_add] at h; exact hQ e u h
  smul_mem' := fun c P hP e u h => by
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul] at h
    exact hP e u (right_ne_zero_of_mul h)

theorem evaluated2_le_jet2Filt {h m B J U W : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (word : I → L) :
    evaluated2 Crt word m B J U W ≤ jet2Filt B J U (J + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨Q, hQ, rfl⟩ e u hne
  have hQamb : Q ∈ ambient2 h B J U W := hQ.1.1
  have hsub : ∀ (r : Polynomial SeedPoly) (v : Fin 2 →₀ ℕ),
      ((Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (Algebra.ofId L FX))
        (MvPolynomial.C (algebraMap (Polynomial L) FX Polynomial.X))
        (fun _ => Commute.all _ _)) r).coeff v =
      algebraMap (Polynomial L) FX (∑ a ∈ r.support, Polynomial.monomial a ((r.coeff a).coeff v)) := by
    intro r v
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ hr₁ hr₂ =>
      rw [map_add, MvPolynomial.coeff_add, hr₁, hr₂, ← map_add]
      congr 1; apply Polynomial.ext; intro a
      have hS (t : Polynomial SeedPoly) :
          (∑ x ∈ t.support, (Polynomial.monomial x ((t.coeff x).coeff v)).coeff a) = (t.coeff a).coeff v := by
        by_cases ha : a ∈ t.support
        · rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hne; simp [Polynomial.coeff_monomial, hne]
          · intro h; exact (h ha).elim
        · rw [Polynomial.notMem_support_iff.mp ha, MvPolynomial.coeff_zero]
          apply Finset.sum_eq_zero; intro x hx
          have hne : x ≠ a := fun h => ha (h ▸ hx)
          simp [Polynomial.coeff_monomial, hne]
      rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
        Polynomial.finsetSum_coeff, hS, hS, hS, Polynomial.coeff_add, MvPolynomial.coeff_add]
    | monomial a s =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : (Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (Algebra.ofId L FX))
          (MvPolynomial.C (algebraMap (Polynomial L) FX Polynomial.X))
          (fun _ => Commute.all _ _)) (Polynomial.C s) =
          MvPolynomial.map (algebraMap L FX) s := by
        simp [Polynomial.eval₂AlgHom_apply]
      have hX : (Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (σ := Fin 2) (Algebra.ofId L FX))
          (MvPolynomial.C (σ := Fin 2) (algebraMap (Polynomial L) FX Polynomial.X))
          (fun _ => Commute.all _ _)) Polynomial.X =
          MvPolynomial.C (σ := Fin 2) (algebraMap (Polynomial L) FX Polynomial.X) := by
        simp [Polynomial.eval₂AlgHom_apply]
      rw [hC, hX, ← map_pow MvPolynomial.C, mul_comm, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_map, Polynomial.C_mul_X_pow_eq_monomial]
      by_cases hs : s = 0
      · subst hs; simp
      · rw [Polynomial.support_monomial a hs, Finset.sum_singleton, Polynomial.coeff_monomial_same,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        simp [IsScalarTower.algebraMap_apply L (Polynomial L) FX, Polynomial.algebraMap_eq, mul_comm]
  have hce_supp : ∀ (p : Polynomial SeedPoly) (v : Fin 2 →₀ ℕ),
      ((Polynomial.eval₂AlgHom (MvPolynomial.mapAlgHom (Algebra.ofId L FX))
          (MvPolynomial.C (algebraMap (Polynomial L) FX Polynomial.X))
          (fun _ => Commute.all _ _)) p).coeff v ≠ 0 →
      ∃ a, (p.coeff a).coeff v ≠ 0 := by
    intro p v h
    by_contra! hall
    apply h
    rw [hsub]
    have hz : (∑ a ∈ p.support, Polynomial.monomial a ((p.coeff a).coeff v)) = 0 := by
      apply Finset.sum_eq_zero; intro a _; rw [hall a, map_zero]
    rw [hz, map_zero]
  rw [centerEval2, MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map] at hne
  obtain ⟨a, ha⟩ := hce_supp (Q.coeff e) u hne
  have hel : trueEligible2 h B J U W e a u := by
    by_contra hnot; exact ha (hQamb e a u hnot)
  have hbc : e 1 + e 2 < J + 1 := by
    have := hel.2.1; unfold jetOrder2 at this; omega
  exact ⟨hel.1, hel.2.1, hel.2.2.1, hbc⟩

end
end Koala6971.Order2.Seal83

set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Order2SmallSeal83

open Koala6971.Order2

section ComputableMoments6974

private def sumPow2S (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | d + 1 => sumPow2S f a d + sumPow2S f (a + 2 ^ d) d

private theorem sumPow2S_eq (f : ℕ → ℕ) (d : ℕ) : ∀ a,
    sumPow2S f a d = ∑ j ∈ Finset.range (2 ^ d), f (a + j) := by
  induction d with
  | zero => intro a; simp [sumPow2S]
  | succ d ih =>
    intro a
    rw [sumPow2S, ih a, ih (a + 2 ^ d), pow_succ, mul_two, Finset.sum_range_add]
    congr 1; apply Finset.sum_congr rfl; intro j _; rw [Nat.add_assoc]

private def sumRangeS (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeS f n + f n

private theorem sumRangeS_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeS f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeS, ih, Finset.sum_range_succ]

-- 83 = 64 + 16 + 2 + 1
private def sum83 (f : ℕ → ℕ) : ℕ :=
  sumPow2S f 0 6 + sumPow2S f 64 4 + sumPow2S f 80 1 + sumPow2S f 82 0

private theorem sum83_eq (f : ℕ → ℕ) :
    sum83 f = ∑ q ∈ Finset.range 83, f q := by
  unfold sum83
  rw [sumPow2S_eq, sumPow2S_eq, sumPow2S_eq, sumPow2S_eq]
  change (∑ j ∈ Finset.range 64, f (0 + j)) + (∑ j ∈ Finset.range 16, f (64 + j)) +
      (∑ j ∈ Finset.range 2, f (80 + j)) + (∑ j ∈ Finset.range 1, f (82 + j)) =
    ∑ q ∈ Finset.range (64 + (16 + (2 + 1))), f q
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Nat.zero_add, ← Nat.add_assoc]

/-! #### Exact Moments for `(m = 60, B = 82, J = 23)` -/

theorem sumSlots2_82_23 : sumSlots2 82 23 = 11154 := by
  have h1 : sumSlots2 82 23 =
      sum83 (fun q => sumRangeS (fun r => slotCount2 q r) (min 23 (2 * q) + 1)) := by
    rw [sum83_eq]; unfold sumSlots2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumOrd2_82_23 : sumOrd2 82 23 = 165126 := by
  have h1 : sumOrd2 82 23 =
      sum83 (fun q => sumRangeS (fun r => slotCount2 q r * r) (min 23 (2 * q) + 1)) := by
    rw [sum83_eq]; unfold sumOrd2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumDeg2_82_23 : sumDeg2 82 23 = 519428 := by
  have h1 : sumDeg2 82 23 =
      sum83 (fun q => sumRangeS (fun r => slotCount2 q r * q) (min 23 (2 * q) + 1)) := by
    rw [sum83_eq]; unfold sumDeg2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem poleMoment2_82_23 : poleMoment2 82 23 = 27987102 := by
  have h1 : poleMoment2 82 23 =
      sum83 (fun q => (82 + 23 - q) * (82 - q) *
        sumRangeS (fun r => slotCount2 q r) (min 23 (2 * q) + 1)) := by
    rw [sum83_eq]; unfold poleMoment2 gradeCount2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

theorem sumJetBC2_82_23 : sumJetBC2 82 23 = 124228 := by
  rw [sumJetBC2_eq_formula]
  have h1 : sumJetBC2Formula 82 23 =
      sum83 (fun q => sumRangeS (fun e2 =>
        sumRangeS (fun e1 => e1 + e2) (min (q - e2) (23 - 2 * e2) + 1)) (min q 11 + 1)) := by
    rw [sum83_eq]; unfold sumJetBC2Formula
    apply Finset.sum_congr rfl; intro q _
    rw [sumRangeS_eq]
    apply Finset.sum_congr rfl; intro e2 _; rw [sumRangeS_eq]
  rw [h1]; decide +kernel

end ComputableMoments6974
noncomputable section

open K1 (I K p)
open K1_14 (L FX Seeds Jet)
open K1_14_1 (PoleData CRTLift)
open scoped BigOperators

private def jet2Filt6974 (B J U k : ℕ) : Submodule FX Jet2 where
  carrier := {P | ∀ e u, (P.coeff e).coeff u ≠ 0 →
    grade2 e ≤ B ∧ jetOrder2 e ≤ J ∧ K1_14_1.seedWeight u ≤ U ∧ e 1 + e 2 < k}
  zero_mem' := fun _ _ h => by simp at h
  add_mem' := fun {P Q} hP hQ e u h => by
    have hadd : ((P + Q).coeff e).coeff u = (P.coeff e).coeff u + (Q.coeff e).coeff u := by
      rw [show (P + Q).coeff e = P.coeff e + Q.coeff e from Finsupp.add_apply _ _ _]
      exact Finsupp.add_apply _ _ _
    rw [hadd] at h
    by_cases hp : (P.coeff e).coeff u ≠ 0
    · exact hP e u hp
    · push Not at hp; rw [hp, zero_add] at h; exact hQ e u h
  smul_mem' := fun c P hP e u h => by
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul] at h
    exact hP e u (right_ne_zero_of_mul h)

private theorem jet2Filt6974_finite (B J U k : ℕ) : Module.Finite FX (jet2Filt6974 B J U k) := by
  let idx := (jetExpFinset B J).filter (fun e => e 1 + e 2 < k) ×ˢ seedExpFinset U
  let f : jet2Filt6974 B J U k →ₗ[FX] (idx → FX) :=
    LinearMap.pi fun x =>
      ((MvPolynomial.lcoeff FX x.1.2).comp ((MvPolynomial.lcoeff Seeds x.1.1).restrictScalars FX)).comp
        (jet2Filt6974 B J U k).subtype
  apply Module.Finite.of_injective f
  intro P Q hPQ
  apply Subtype.ext; apply MvPolynomial.ext; intro e; apply MvPolynomial.ext; intro u
  by_cases hmem : (e, u) ∈ idx
  · exact congrFun hPQ ⟨(e, u), hmem⟩
  · have hP0 : (P.1.coeff e).coeff u = 0 := by
      by_contra hne
      have h := P.2 e u hne
      exact hmem (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨h.1, h.2.1⟩, h.2.2.2⟩,
        mem_seedExpFinset.mpr h.2.2.1⟩)
    have hQ0 : (Q.1.coeff e).coeff u = 0 := by
      by_contra hne
      have h := Q.2 e u hne
      exact hmem (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨h.1, h.2.1⟩, h.2.2.2⟩,
        mem_seedExpFinset.mpr h.2.2.1⟩)
    rw [hP0, hQ0]

private theorem finrank_jet2Filt6974_step (B J U k : ℕ) (V : Submodule FX Jet2) :
    Module.finrank FX (V ⊓ jet2Filt6974 B J U (k + 1) : Submodule FX Jet2) -
      Module.finrank FX (V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) ≤
    K1_14.triangle U * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card := by
  have : Module.Finite FX (jet2Filt6974 B J U (k + 1)) := jet2Filt6974_finite B J U (k + 1)
  have : IsNoetherian FX (jet2Filt6974 B J U (k + 1)) := isNoetherian_of_isNoetherianRing_of_finite FX _
  have : Module.Finite FX (V ⊓ jet2Filt6974 B J U (k + 1) : Submodule FX Jet2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
  have : Module.Finite FX (jet2Filt6974 B J U k) := jet2Filt6974_finite B J U k
  have : IsNoetherian FX (jet2Filt6974 B J U k) := isNoetherian_of_isNoetherianRing_of_finite FX _
  have : Module.Finite FX (V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
  let slice := ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)) ×ˢ seedExpFinset U
  let proj : (V ⊓ jet2Filt6974 B J U (k + 1) : Submodule FX Jet2) →ₗ[FX] (slice → FX) :=
    LinearMap.pi fun x =>
      ((MvPolynomial.lcoeff FX x.1.2).comp ((MvPolynomial.lcoeff Seeds x.1.1).restrictScalars FX)).comp
        (V ⊓ jet2Filt6974 B J U (k + 1) : Submodule FX Jet2).subtype
  have hker_le : Module.finrank FX (LinearMap.ker proj) ≤
      Module.finrank FX (V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) := by
    let g : LinearMap.ker proj →ₗ[FX] (V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) :=
      { toFun := fun P =>
          ⟨P.1.1, P.1.2.1, fun e u hne => by
            have h := P.1.2.2 e u hne
            refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
            by_contra hge
            have heq : e 1 + e 2 = k := by omega
            have hmem : (e, u) ∈ slice :=
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨h.1, h.2.1⟩, heq⟩,
                mem_seedExpFinset.mpr h.2.2.1⟩
            exact hne (congrFun (LinearMap.mem_ker.mp P.2) ⟨(e, u), hmem⟩)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective g := fun a b hab => by
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun x : ↥(V ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) => (x : Jet2)) hab
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hrange_le : Module.finrank FX (LinearMap.range proj) ≤
      K1_14.triangle U * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card := by
    refine (Submodule.finrank_le (LinearMap.range proj)).trans ?_
    rw [Module.finrank_pi, Fintype.card_coe, Finset.card_product, card_seedExpFinset, mul_comm]
  have hnull := LinearMap.finrank_range_add_finrank_ker proj
  omega

/-- Parametric Case-A Jacobian escape from ANY strict supply-vs-avoidance inequality. -/
theorem escape_of_supply_gt_avoid2 {h m B J U Wmax : ℕ}
    (hJp : J < p) (hWsmall : 3 * h * J ≤ Wmax)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (hsup : 3 * h * K1_14.triangle U * sumJetBC2 B J <
      ∑ W ∈ Finset.range Wmax, Module.finrank FX (evaluated2 Crt word m B J U W))
    (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < Wmax, ∃ Q ∈ complete2 Crt word m B J U W,
      substEval2 G (centerEval2 Q) ≠ 0 := by
  by_contra! hall
  have hall_eval : ∀ W < Wmax, ∀ P ∈ evaluated2 Crt word m B J U W,
      substEval2 G P = 0 := by
    intro W hW P hP
    refine Submodule.span_induction (p := fun P _ => substEval2 G P = 0) ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨Q, hQ, rfl⟩; exact hall W hW Q hQ
    · exact map_zero _
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      have hsmul : c • x = MvPolynomial.C (MvPolynomial.C c) * x := by
        apply MvPolynomial.ext; intro e; apply MvPolynomial.ext; intro u
        simp [MvPolynomial.coeff_C_mul]
      rw [hsmul, map_mul, hx, mul_zero]
  have hW_tele (W : ℕ) :
      Module.finrank FX (evaluated2 Crt word m B J U W) =
        ∑ k ∈ Finset.range (J + 1),
          (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
              Submodule FX Jet2) -
            Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
              Submodule FX Jet2)) := by
    let f (k : ℕ) := Module.finrank FX
      (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k : Submodule FX Jet2)
    have hmono : ∀ k, f k ≤ f (k + 1) := by
      intro k
      have : Module.Finite FX (jet2Filt6974 B J U (k + 1)) := jet2Filt6974_finite B J U (k + 1)
      have : IsNoetherian FX (jet2Filt6974 B J U (k + 1)) :=
        isNoetherian_of_isNoetherianRing_of_finite FX _
      have : Module.Finite FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
          Submodule FX Jet2) :=
        Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
      apply Submodule.finrank_mono
      refine inf_le_inf_left _ fun P hP e u hne => ?_
      have h := hP e u hne
      exact ⟨h.1, h.2.1, h.2.2.1, Nat.lt_succ_of_lt h.2.2.2⟩
    have hf0 : f 0 = 0 := by
      have hbot : (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U 0 :
          Submodule FX Jet2) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro P hP
        apply MvPolynomial.ext; intro e; apply MvPolynomial.ext; intro u
        by_contra hne; have := (hP.2 e u (by simpa using hne)).2.2.2; omega
      dsimp only [f]; rw [hbot, finrank_bot]
    have hfTop : f (J + 1) = Module.finrank FX (evaluated2 Crt word m B J U W) := by
      dsimp only [f]
      have hle : evaluated2 Crt word m B J U W ≤ jet2Filt6974 B J U (J + 1) := by
        intro P hP e u hne
        exact evaluated2_le_jet2Filt Crt word hP e u hne
      rw [inf_eq_left.mpr hle]
    have hsum_tele : ∀ n, ∑ k ∈ Finset.range n, (f (k + 1) - f k) = f n - f 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]
        have h0n : f 0 ≤ f n := by
          clear ihn; induction n with
          | zero => exact le_rfl
          | succ r ihr => exact ihr.trans (hmono r)
        have hnn := hmono n; omega
    rw [hsum_tele (J + 1), hf0, Nat.sub_zero, hfTop]
  have hstep_zero (k W : ℕ) (hk : k < J + 1) (hW : W + 3 * h * k < Wmax) :
      Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
          Submodule FX Jet2) -
        Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
          Submodule FX Jet2) = 0 := by
    have heq : (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
        Submodule FX Jet2) =
        (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k : Submodule FX Jet2) := by
      apply le_antisymm
      · intro P hP
        refine ⟨hP.1, fun e u hne => ?_⟩
        have hb := hP.2 e u hne
        refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_⟩
        have he_supp : e ∈ P.support := MvPolynomial.mem_support_iff.mpr fun hz =>
          hne (by rw [hz]; simp)
        refine vanish_of_all_shifts G hJ k (by omega) P ?_ ?_ e he_supp
        · intro d hd
          have hne_d : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
          obtain ⟨v, hv⟩ : ∃ v, (P.coeff d).coeff v ≠ 0 := by
            by_contra! h0; apply hne_d; apply MvPolynomial.ext; intro v; simpa using h0 v
          have := (hP.2 d v hv).2.2.2; omega
        · intro r0 r1 hr
          have hmem := jet2DZ_iter_mem_evaluated2 Crt word r0 r1 hP.1
          exact hall_eval (W + 3 * h * (r0 + r1))
            (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _) hW) _ hmem
      · refine inf_le_inf_left _ fun P hP e u hne => ?_
        have h := hP e u hne; exact ⟨h.1, h.2.1, h.2.2.1, Nat.lt_succ_of_lt h.2.2.2⟩
    rw [heq, Nat.sub_self]
  have hsum_bc : ∑ k ∈ Finset.range (J + 1),
      k * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card = sumJetBC2 B J := by
    unfold sumJetBC2
    have hpart : jetExpFinset B J =
        (Finset.range (J + 1)).biUnion (fun k => (jetExpFinset B J).filter (fun e => e 1 + e 2 = k)) := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro he; have hr := (mem_jetExpFinset.mp he).2; unfold jetOrder2 at hr
        exact ⟨e 1 + e 2, by omega, he, rfl⟩
      · rintro ⟨_, _, he, _⟩; exact he
    conv_rhs => rw [hpart, Finset.sum_biUnion (by
      intro a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro e ha hb; exact hne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_bound :
      ∑ W ∈ Finset.range Wmax, Module.finrank FX (evaluated2 Crt word m B J U W) ≤
        3 * h * K1_14.triangle U * sumJetBC2 B J := by
    calc ∑ W ∈ Finset.range Wmax, Module.finrank FX (evaluated2 Crt word m B J U W)
        = ∑ W ∈ Finset.range Wmax, ∑ k ∈ Finset.range (J + 1),
            (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                Submodule FX Jet2) -
              Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                Submodule FX Jet2)) := Finset.sum_congr rfl fun W _ => hW_tele W
      _ = ∑ k ∈ Finset.range (J + 1), ∑ W ∈ Finset.range Wmax,
            (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                Submodule FX Jet2) -
              Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                Submodule FX Jet2)) := Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range (J + 1),
            (3 * h * k) * (K1_14.triangle U *
              ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card) := by
            apply Finset.sum_le_sum; intro k hk
            have hkJ : k < J + 1 := Finset.mem_range.mp hk
            have hle_split : 3 * h * k ≤ Wmax :=
              (Nat.mul_le_mul_left (3 * h) (Nat.lt_succ_iff.mp hkJ)).trans hWsmall
            let tail := (Finset.range Wmax).filter (fun W => Wmax ≤ W + 3 * h * k)
            have hsum_eq : ∑ W ∈ Finset.range Wmax,
                (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                    Submodule FX Jet2) -
                  Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                    Submodule FX Jet2)) =
                ∑ W ∈ tail,
                  (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                      Submodule FX Jet2) -
                    Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                      Submodule FX Jet2)) := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.range Wmax) (fun W => Wmax ≤ W + 3 * h * k)]
              have hz : ∑ W ∈ (Finset.range Wmax).filter (fun W => ¬ Wmax ≤ W + 3 * h * k),
                  (Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U (k + 1) :
                      Submodule FX Jet2) -
                    Module.finrank FX (evaluated2 Crt word m B J U W ⊓ jet2Filt6974 B J U k :
                      Submodule FX Jet2)) = 0 := by
                apply Finset.sum_eq_zero; intro W hW
                exact hstep_zero k W hkJ (Nat.lt_of_not_ge (Finset.mem_filter.mp hW).2)
              rw [hz, add_zero]
            rw [hsum_eq]
            have hcard_tail : tail.card ≤ 3 * h * k := by
              have hsub : tail ⊆ Finset.Ico (Wmax - 3 * h * k) Wmax := by
                intro W hW; simp only [tail, Finset.mem_filter, Finset.mem_range] at hW
                simp only [Finset.mem_Ico]; omega
              exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
            refine (Finset.sum_le_sum fun W _ => finrank_jet2Filt6974_step B J U k _).trans ?_
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ hcard_tail
      _ = 3 * h * K1_14.triangle U *
            ∑ k ∈ Finset.range (J + 1), k * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = 3 * h * K1_14.triangle U * sumJetBC2 B J := by rw [hsum_bc]
  exact Nat.not_lt_of_ge hsum_bound hsup

end
end Koala6978.Order2SmallSeal83

#print axioms Koala6971.Order2.Seal83.vanish_of_all_shifts
#print axioms Koala6978.Order2SmallSeal83.escape_of_supply_gt_avoid2
