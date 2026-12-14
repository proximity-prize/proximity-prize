import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Order2BankExists
import ProximityPrize.SubmissionLower.R6966ProofGenericPhysicalCentre
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalGeometry

set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# Order-2 Jet Seed-Jacobian Ideal Escape & Degenerate Classification (`Order2JacobianEscape.lean`)

Given a seed `G : K1_14.Jet` (`Prime G`, `G.natDegree = 1`, `jetDegree G = 2`,
`∀ j i, ((G.coeff j).coeff i).totalDegree ≤ s`, `1 ≤ s ≤ 18`), defines the order-2
differential substitution `(y₁*, y₂*)` in `K₀ = FractionRing K1_14.Equation` and the
`2 × 2` seed Jacobian `jacDet G`:

- **Case A (`escape_of_jacDet_ne_zero`):** Whenever `jacDet G ≠ 0` and `2295 ≤ h ≤ 2329`,
  combines our 2×2 Jacobian vanishing induction on `k = e 1 + e 2` (`k ≤ 64 < p`) with
  `supply_gt_avoid2_160_222_64_1500` to produce `W < 28755200` and
  `Q ∈ complete2 Crt word 160 222 64 1500 W` with `substEval2 G (centerEval2 Q) ≠ 0`.
- **Case B (`degenerate_of_jacDet_eq_zero`):** Whenever `jacDet G = 0`, produces either:
  1. `G` is `z`-independent (`ZeroSeeds` branch), OR
  2. `G` uses at most 1 seed coordinate (`OneSeed` branch), OR
  3. A nonzero `z`-independent polynomial `Q₀ : MvPolynomial (Fin 3) FX` with
     `Q₀.totalDegree ≤ 4 * s`, `1 ≤ Q₀.degreeOf 2 ≤ s`, `evalQ0 G Q₀ = 0`, and
     `evalQ0 G (MvPolynomial.pderiv 2 Q₀) ≠ 0`.
-/

namespace Koala6971.Order2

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

theorem eqDY0_apply (P : Equation) : eqDY0 P = P.derivative := rfl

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

theorem dZ_div (i : Fin 2) (a b : K0) (hb : b ≠ 0) :
    dZ i (a / b) = (b * dZ i a - a * dZ i b) / b ^ 2 :=
  (dZ i).map_div a b hb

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

private theorem jet2Filt_finite (B J U k : ℕ) : Module.Finite FX (jet2Filt B J U k) := by
  let idx := (jetExpFinset B J).filter (fun e => e 1 + e 2 < k) ×ˢ seedExpFinset U
  let f : jet2Filt B J U k →ₗ[FX] (idx → FX) :=
    LinearMap.pi fun x =>
      ((MvPolynomial.lcoeff FX x.1.2).comp ((MvPolynomial.lcoeff Seeds x.1.1).restrictScalars FX)).comp
        (jet2Filt B J U k).subtype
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

private theorem finrank_jet2Filt_step (B J U k : ℕ) (V : Submodule FX Jet2) :
    Module.finrank FX (V ⊓ jet2Filt B J U (k + 1) : Submodule FX Jet2) -
      Module.finrank FX (V ⊓ jet2Filt B J U k : Submodule FX Jet2) ≤
    triangle U * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card := by
  haveI : Module.Finite FX (jet2Filt B J U (k + 1)) := jet2Filt_finite B J U (k + 1)
  haveI : IsNoetherian FX (jet2Filt B J U (k + 1)) :=
    isNoetherian_of_isNoetherianRing_of_finite FX _
  haveI : Module.Finite FX (V ⊓ jet2Filt B J U (k + 1) : Submodule FX Jet2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
  haveI : Module.Finite FX (jet2Filt B J U k) := jet2Filt_finite B J U k
  haveI : IsNoetherian FX (jet2Filt B J U k) := isNoetherian_of_isNoetherianRing_of_finite FX _
  haveI : Module.Finite FX (V ⊓ jet2Filt B J U k : Submodule FX Jet2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
  let slice := ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)) ×ˢ seedExpFinset U
  let proj : (V ⊓ jet2Filt B J U (k + 1) : Submodule FX Jet2) →ₗ[FX] (slice → FX) :=
    LinearMap.pi fun x =>
      ((MvPolynomial.lcoeff FX x.1.2).comp ((MvPolynomial.lcoeff Seeds x.1.1).restrictScalars FX)).comp
        (V ⊓ jet2Filt B J U (k + 1) : Submodule FX Jet2).subtype
  have hker_le : Module.finrank FX (LinearMap.ker proj) ≤
      Module.finrank FX (V ⊓ jet2Filt B J U k : Submodule FX Jet2) := by
    let g : LinearMap.ker proj →ₗ[FX] (V ⊓ jet2Filt B J U k : Submodule FX Jet2) :=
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
      exact congrArg (fun x : ↥(V ⊓ jet2Filt B J U k : Submodule FX Jet2) => (x : Jet2)) hab
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hrange_le : Module.finrank FX (LinearMap.range proj) ≤
      triangle U * ((jetExpFinset B J).filter (fun e => e 1 + e 2 = k)).card := by
    refine (Submodule.finrank_le (LinearMap.range proj)).trans ?_
    rw [Module.finrank_pi, Fintype.card_coe, Finset.card_product, card_seedExpFinset, mul_comm]
  have hnull := LinearMap.finrank_range_add_finrank_ker proj
  omega

/-- **CASE A MASTER ESCAPE THEOREM:**
Whenever `jacDet G ≠ 0` and `2295 ≤ h ≤ 2329`, our Order-2 bank `(160, 222, 64, 1500)`
produces a `W < 28755200` and `Q ∈ complete2 Crt word 160 222 64 1500 W` with
`substEval2 G (centerEval2 Q) ≠ 0`! -/
theorem escape_of_jacDet_ne_zero {h : ℕ} (hlo : 2295 ≤ h) (hhi : h ≤ 2329)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (G : Jet) (hJ : jacDet G ≠ 0) :
    ∃ W < 28755200, ∃ Q ∈ complete2 Crt word 160 222 64 1500 W,
      substEval2 G (centerEval2 Q) ≠ 0 := by
  by_contra! hall
  have hall_eval : ∀ W < 28755200, ∀ P ∈ evaluated2 Crt word 160 222 64 1500 W,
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
  -- Telescope `finrank FX (evaluated2 ... W)` along `jet2Filt 222 64 1500 k` (`k = 0..64`):
  have hW_tele (W : ℕ) :
      Module.finrank FX (evaluated2 Crt word 160 222 64 1500 W) =
        ∑ k ∈ Finset.range 65,
          (Module.finrank FX (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 (k + 1) :
              Submodule FX Jet2) -
            Module.finrank FX (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 k :
              Submodule FX Jet2)) := by
    let f (k : ℕ) := Module.finrank FX
      (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 k : Submodule FX Jet2)
    have hmono : ∀ k, f k ≤ f (k + 1) := by
      intro k
      haveI : Module.Finite FX (jet2Filt 222 64 1500 (k + 1)) := jet2Filt_finite 222 64 1500 (k + 1)
      haveI : IsNoetherian FX (jet2Filt 222 64 1500 (k + 1)) :=
        isNoetherian_of_isNoetherianRing_of_finite FX _
      haveI : Module.Finite FX (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 (k + 1) :
          Submodule FX Jet2) :=
        Module.Finite.of_injective (Submodule.inclusion inf_le_right) (Submodule.inclusion_injective inf_le_right)
      apply Submodule.finrank_mono
      refine inf_le_inf_left _ fun P hP e u hne => ?_
      have h := hP e u hne
      exact ⟨h.1, h.2.1, h.2.2.1, Nat.lt_succ_of_lt h.2.2.2⟩
    have hf0 : f 0 = 0 := by
      have hbot : (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 0 :
          Submodule FX Jet2) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro P hP
        apply MvPolynomial.ext; intro e; apply MvPolynomial.ext; intro u
        by_contra hne
        have := (hP.2 e u (by simpa using hne)).2.2.2
        omega
      dsimp only [f]; rw [hbot, finrank_bot]
    have hf65 : f 65 = Module.finrank FX (evaluated2 Crt word 160 222 64 1500 W) := by
      dsimp only [f]
      rw [inf_eq_left.mpr (evaluated2_le_jet2Filt Crt word)]
    have hsum_tele : ∀ n, ∑ k ∈ Finset.range n, (f (k + 1) - f k) = f n - f 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]
        have h0n : f 0 ≤ f n := by
          clear ihn
          induction n with
          | zero => exact le_rfl
          | succ m ihm => exact ihm.trans (hmono m)
        have hnn := hmono n
        omega
    rw [hsum_tele 65, hf0, Nat.sub_zero, hf65]
  -- If `W + 3 * h * k < 28755200`, the `k`-th step vanishes by `vanish_of_all_shifts`!
  have hstep_zero (k W : ℕ) (hk : k < 65) (hW : W + 3 * h * k < 28755200) :
      Module.finrank FX (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 (k + 1) :
          Submodule FX Jet2) -
        Module.finrank FX (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 k :
          Submodule FX Jet2) = 0 := by
    have heq : (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 (k + 1) :
        Submodule FX Jet2) =
      (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 k : Submodule FX Jet2) := by
      apply le_antisymm
      · intro P hP
        refine ⟨hP.1, fun e u hne => ?_⟩
        have hb := hP.2 e u hne
        refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_⟩
        have he_supp : e ∈ P.support := MvPolynomial.mem_support_iff.mpr fun hz =>
          hne (by rw [hz]; simp)
        refine vanish_of_all_shifts G hJ k (by change k < 2130706433; omega) P ?_ ?_ e he_supp
        · intro d hd
          have hne_d : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
          obtain ⟨v, hv⟩ : ∃ v, (P.coeff d).coeff v ≠ 0 := by
            by_contra! h0; apply hne_d; apply MvPolynomial.ext; intro v; simpa using h0 v
          have := (hP.2 d v hv).2.2.2; omega
        · intro r0 r1 hr
          have hmem := jet2DZ_iter_mem_evaluated2 Crt word r0 r1 hP.1
          exact hall_eval (W + 3 * h * (r0 + r1))
            (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _) hW) _ hmem
      · exact inf_le_inf_left _ fun P hP e u hne => by
          have h := hP e u hne; exact ⟨h.1, h.2.1, h.2.2.1, Nat.lt_succ_of_lt h.2.2.2⟩
    rw [heq, Nat.sub_self]
  have hsum_le :
      ∑ W ∈ Finset.range 28755200, Module.finrank FX (evaluated2 Crt word 160 222 64 1500 W) ≤
        3 * h * triangle 1500 * sumJetBC2 222 64 := by
    simp_rw [hW_tele]
    rw [Finset.sum_comm]
    have hinner (k : ℕ) (hk : k ∈ Finset.range 65) :
        ∑ W ∈ Finset.range 28755200,
          (Module.finrank FX (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 (k + 1) :
              Submodule FX Jet2) -
            Module.finrank FX (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 k :
              Submodule FX Jet2)) ≤
        (3 * h * k) * (triangle 1500 * ((jetExpFinset 222 64).filter (fun e => e 1 + e 2 = k)).card) := by
      have hklt : k < 65 := Finset.mem_range.mp hk
      let S := (Finset.range 28755200).filter (fun W => 28755200 ≤ W + 3 * h * k)
      have hS_sub : ∑ W ∈ Finset.range 28755200,
          (Module.finrank FX (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 (k + 1) :
              Submodule FX Jet2) -
            Module.finrank FX (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 k :
              Submodule FX Jet2)) =
          ∑ W ∈ S,
          (Module.finrank FX (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 (k + 1) :
              Submodule FX Jet2) -
            Module.finrank FX (evaluated2 Crt word 160 222 64 1500 W ⊓ jet2Filt 222 64 1500 k :
              Submodule FX Jet2)) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro W hW hnot
        have hlt : W + 3 * h * k < 28755200 := by
          by_contra hge; exact hnot (Finset.mem_filter.mpr ⟨hW, not_lt.mp hge⟩)
        exact hstep_zero k W hklt hlt
      rw [hS_sub]
      have hcardS : S.card ≤ 3 * h * k := by
        have hsubIco : S ⊆ Finset.Ico (28755200 - 3 * h * k) 28755200 := by
          intro W hW
          obtain ⟨hW1, hW2⟩ := Finset.mem_filter.mp hW
          have := Finset.mem_range.mp hW1
          exact Finset.mem_Ico.mpr ⟨by omega, this⟩
        exact (Finset.card_le_card hsubIco).trans (by rw [Nat.card_Ico]; omega)
      calc ∑ W ∈ S, _ ≤ ∑ _ ∈ S, (triangle 1500 * ((jetExpFinset 222 64).filter (fun e => e 1 + e 2 = k)).card) :=
            Finset.sum_le_sum fun W _ => finrank_jet2Filt_step 222 64 1500 k _
        _ = S.card * (triangle 1500 * ((jetExpFinset 222 64).filter (fun e => e 1 + e 2 = k)).card) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (3 * h * k) * (triangle 1500 * ((jetExpFinset 222 64).filter (fun e => e 1 + e 2 = k)).card) :=
            Nat.mul_le_mul_right _ hcardS
    refine (Finset.sum_le_sum hinner).trans_eq ?_
    have hsum_bc : ∑ k ∈ Finset.range 65,
        k * ((jetExpFinset 222 64).filter (fun e => e 1 + e 2 = k)).card = sumJetBC2 222 64 := by
      unfold sumJetBC2
      have hpart : jetExpFinset 222 64 =
          (Finset.range 65).biUnion (fun k => (jetExpFinset 222 64).filter (fun e => e 1 + e 2 = k)) := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro he
          have hr := (mem_jetExpFinset.mp he).2
          unfold jetOrder2 at hr
          exact ⟨e 1 + e 2, by omega, he, rfl⟩
        · rintro ⟨_, _, he, _⟩; exact he
      conv_rhs => rw [hpart, Finset.sum_biUnion (by
        intro a _ b _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2), Finset.sum_const,
        smul_eq_mul, mul_comm]
    calc ∑ k ∈ Finset.range 65,
          3 * h * k * (triangle 1500 * ((jetExpFinset 222 64).filter (fun e => e 1 + e 2 = k)).card)
        = (3 * h * triangle 1500) * ∑ k ∈ Finset.range 65,
            k * ((jetExpFinset 222 64).filter (fun e => e 1 + e 2 = k)).card := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = 3 * h * triangle 1500 * sumJetBC2 222 64 := by rw [hsum_bc]
  have hgt := supply_gt_avoid2_160_222_64_1500 hlo hhi Crt word
  omega

/-! ### 4. Case B (`jacDet G = 0`): Complete 3-Way Degenerate Classification -/

/-- Evaluate a `z`-independent order-2 polynomial `Q : MvPolynomial (Fin 3) FX` at `(y₀, y₁*, y₂*)`. -/
def evalQ0 (G : Jet) : MvPolynomial (Fin 3) FX →+* K0 :=
  MvPolynomial.eval₂Hom
    ((algebraMap Equation K0).comp (Polynomial.C.comp MvPolynomial.C))
    ![algebraMap Equation K0 Polynomial.X, y1Star G, y2Star G]

/-- Evaluate a `z₀`-independent polynomial `Q : MvPolynomial (Fin 4) FX` (vars `y₀, y₁, y₂, z₁`)
at `(y₀, y₁*, y₂*, z₁)`. -/
def eval31 (G : Jet) : MvPolynomial (Fin 4) FX →+* K0 :=
  MvPolynomial.eval₂Hom
    ((algebraMap Equation K0).comp (Polynomial.C.comp MvPolynomial.C))
    ![algebraMap Equation K0 Polynomial.X, y1Star G, y2Star G,
      algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 1))]

private theorem le_degreeOf_of_mem_support {σ R : Type*} [CommSemiring R]
    (j : σ) {P : MvPolynomial σ R} {e : σ →₀ ℕ} (he : e ∈ P.support) :
    e j ≤ P.degreeOf j := by
  rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun d : σ →₀ ℕ => d j) he

private theorem degreeOf_eq_zero_iff_support {σ R : Type*} [CommSemiring R]
    (j : σ) (P : MvPolynomial σ R) :
    P.degreeOf j = 0 ↔ ∀ e ∈ P.support, e j = 0 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  constructor
  · intro h e he; exact Nat.eq_zero_of_le_zero ((Finset.le_sup he).trans_eq h)
  · intro h; exact Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => le_of_eq (h e he))

private theorem coord_le_totalDegree {σ R : Type*} [Fintype σ] [CommSemiring R]
    (j : σ) {P : MvPolynomial σ R} {e : σ →₀ ℕ} (he : e ∈ P.support) :
    e j ≤ P.totalDegree := by
  have h1 : e j ≤ e.sum fun _ k => k := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact h1.trans (MvPolynomial.le_totalDegree he)

/-- Chain rule for `eval31 G` under `dZ 0` and `dZ 1`. -/
private theorem dZ0_eval31 (G : Jet) (Q : MvPolynomial (Fin 4) FX) :
    dZ 0 (eval31 G Q) =
      eval31 G (MvPolynomial.pderiv 1 Q) * dZ 0 (y1Star G) +
      eval31 G (MvPolynomial.pderiv 2 Q) * dZ 0 (y2Star G) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q₁ Q₂ h₁ h₂ => simp only [map_add, (dZ 0).map_add, h₁, h₂]; ring
  | monomial e c =>
    have hmon (d : Fin 4 →₀ ℕ) (a : FX) :
        eval31 G (MvPolynomial.monomial d a) =
          algebraMap Equation K0 (Polynomial.C (MvPolynomial.C a)) *
            (algebraMap Equation K0 Polynomial.X) ^ d 0 * (y1Star G) ^ d 1 *
            (y2Star G) ^ d 2 * (algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 1))) ^ d 3 := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      simp [eval31, mul_assoc]
    have hdZ0_C (a : FX) : dZ 0 (algebraMap Equation K0 (Polynomial.C (MvPolynomial.C a))) = 0 := by
      rw [dZ_alg, eqDZ_C, MvPolynomial.pderiv_C, map_zero, map_zero]
    have hdZ0_X : dZ 0 (algebraMap Equation K0 Polynomial.X) = 0 := by
      rw [dZ_alg, eqDZ_X, map_zero]
    have hdZ0_Z1 : dZ 0 (algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 1))) = 0 := by
      rw [dZ_alg, eqDZ_C]
      simp [MvPolynomial.pderiv_X]
    have hpow (x : K0) (n : ℕ) : dZ 0 (x ^ n) = (n : K0) * x ^ (n - 1) * dZ 0 x :=
      (dZ 0).map_pow x n
    have hpd (j : Fin 4) :
        MvPolynomial.pderiv j (MvPolynomial.monomial e c) =
          if e j = 0 then 0
          else MvPolynomial.monomial (e - Finsupp.single j 1) (c * (e j : FX)) := by
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
      by_cases h0 : e j = 0
      · rw [if_pos h0, MvPolynomial.coeff_zero]
        have hne : e ≠ d + Finsupp.single j 1 := by
          intro heq; have := congrArg (fun f : Fin 4 →₀ ℕ => f j) heq; simp [h0] at this
        simp [hne]
      · rw [if_neg h0, MvPolynomial.coeff_monomial]
        by_cases heq : e = d + Finsupp.single j 1
        · have heq' : e - Finsupp.single j 1 = d := by rw [heq]; simp
          have hval : e j = d j + 1 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f j) heq
          rw [if_pos heq, if_pos heq', hval]; simp [Nat.cast_add]
        · have hne' : e - Finsupp.single j 1 ≠ d := by
            intro h; apply heq; ext k
            by_cases hk : k = j
            · subst hk; have := congrArg (fun f : Fin 4 →₀ ℕ => f k) h; simp at this ⊢; omega
            · have := congrArg (fun f : Fin 4 →₀ ℕ => f k) h
              simp [Finsupp.single_eq_of_ne hk] at this ⊢; exact this
          simp [heq, hne']
    rw [hmon, hpd 1, hpd 2]
    simp only [(dZ 0).leibniz, hpow, hdZ0_C, hdZ0_X, hdZ0_Z1, mul_zero, zero_mul,
      add_zero, zero_add]
    split_ifs <;> simp [hmon, map_mul, map_natCast, *] <;> ring

private theorem dZ1_eval31 (G : Jet) (Q : MvPolynomial (Fin 4) FX) :
    dZ 1 (eval31 G Q) =
      eval31 G (MvPolynomial.pderiv 1 Q) * dZ 1 (y1Star G) +
      eval31 G (MvPolynomial.pderiv 2 Q) * dZ 1 (y2Star G) +
      eval31 G (MvPolynomial.pderiv 3 Q) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q₁ Q₂ h₁ h₂ => simp only [map_add, (dZ 1).map_add, h₁, h₂]; ring
  | monomial e c =>
    have hmon (d : Fin 4 →₀ ℕ) (a : FX) :
        eval31 G (MvPolynomial.monomial d a) =
          algebraMap Equation K0 (Polynomial.C (MvPolynomial.C a)) *
            (algebraMap Equation K0 Polynomial.X) ^ d 0 * (y1Star G) ^ d 1 *
            (y2Star G) ^ d 2 * (algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 1))) ^ d 3 := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_four, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      simp [eval31, mul_assoc]
    have hdZ1_C (a : FX) : dZ 1 (algebraMap Equation K0 (Polynomial.C (MvPolynomial.C a))) = 0 := by
      rw [dZ_alg, eqDZ_C, MvPolynomial.pderiv_C, map_zero, map_zero]
    have hdZ1_X : dZ 1 (algebraMap Equation K0 Polynomial.X) = 0 := by
      rw [dZ_alg, eqDZ_X, map_zero]
    have hdZ1_Z1 : dZ 1 (algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 1))) = 1 := by
      rw [dZ_alg, eqDZ_C]
      simp [MvPolynomial.pderiv_X]
    have hpow (x : K0) (n : ℕ) : dZ 1 (x ^ n) = (n : K0) * x ^ (n - 1) * dZ 1 x :=
      (dZ 1).map_pow x n
    have hpd (j : Fin 4) :
        MvPolynomial.pderiv j (MvPolynomial.monomial e c) =
          if e j = 0 then 0
          else MvPolynomial.monomial (e - Finsupp.single j 1) (c * (e j : FX)) := by
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
      by_cases h0 : e j = 0
      · rw [if_pos h0, MvPolynomial.coeff_zero]
        have hne : e ≠ d + Finsupp.single j 1 := by
          intro heq; have := congrArg (fun f : Fin 4 →₀ ℕ => f j) heq; simp [h0] at this
        simp [hne]
      · rw [if_neg h0, MvPolynomial.coeff_monomial]
        by_cases heq : e = d + Finsupp.single j 1
        · have heq' : e - Finsupp.single j 1 = d := by rw [heq]; simp
          have hval : e j = d j + 1 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f j) heq
          rw [if_pos heq, if_pos heq', hval]; simp [Nat.cast_add]
        · have hne' : e - Finsupp.single j 1 ≠ d := by
            intro h; apply heq; ext k
            by_cases hk : k = j
            · subst hk; have := congrArg (fun f : Fin 4 →₀ ℕ => f k) h; simp at this ⊢; omega
            · have := congrArg (fun f : Fin 4 →₀ ℕ => f k) h
              simp [Finsupp.single_eq_of_ne hk] at this ⊢; exact this
          simp [heq, hne']
    rw [hmon, hpd 1, hpd 2, hpd 3]
    simp only [(dZ 1).leibniz, hpow, hdZ1_C, hdZ1_X, hdZ1_Z1, mul_zero, zero_mul,
      add_zero, zero_add, mul_one]
    split_ifs with h1 h2 h3 <;> simp [hmon, map_mul, map_natCast, *] <;> ring

private theorem degreeOf_pderiv_lt {σ R : Type*} [CommSemiring R] {i : σ}
    {P : MvPolynomial σ R} (hpos : 0 < P.degreeOf i) :
    (MvPolynomial.pderiv i P).degreeOf i < P.degreeOf i := by
  classical
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hpos]
  intro e he
  have hne : P.coeff (e + Finsupp.single i 1) ≠ 0 := by
    intro h0
    exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
  have hle := le_degreeOf_of_mem_support i (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
  omega

/-- If `dZ i (y1Star G) = 0` for a prime linear seed `G` with `seedDegree ≤ s < p`, then
`G.coeff 0` and `G.coeff 1` are independent of seed variable `i`! -/
theorem coeff_degreeOf_zero_of_dZ_y1Star_zero {G : Jet} {s : ℕ} (hs : s < p)
    (hprime : Prime G) (hslope : G.natDegree = 1)
    (hseed : ∀ j k, ((G.coeff j).coeff k).totalDegree ≤ s)
    (i : Fin 2) (hdZ : dZ i (y1Star G) = 0) :
    (∀ k, ((G.coeff 0).coeff k).degreeOf i = 0) ∧
    (∀ k, ((G.coeff 1).coeff k).degreeOf i = 0) := by
  haveI : CharP FX p := charP_FX
  have hG1 : G.coeff 1 ≠ 0 := by
    rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
  let inc := algebraMap Equation K0
  have h1ne : inc (G.coeff 1) ≠ 0 :=
    (map_ne_zero_iff inc (IsFractionRing.injective Equation K0)).mpr hG1
  unfold y1Star at hdZ
  rw [dZ_div i _ _ h1ne, div_eq_zero_iff] at hdZ
  have hnum := hdZ.resolve_right (pow_ne_zero 2 h1ne)
  rw [(dZ i).map_neg, dZ_alg, dZ_alg, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_zero,
    ← map_mul, ← map_mul] at hnum
  have heq : G.coeff 0 * eqDZ i (G.coeff 1) = G.coeff 1 * eqDZ i (G.coeff 0) :=
    IsFractionRing.injective Equation K0 hnum.symm
  -- Since `G = C (G.coeff 0) + X * C (G.coeff 1)` is prime in `Polynomial Equation`, `G.coeff 1` and `G.coeff 0`
  -- share no non-unit factor; hence `G.coeff 1 ∣ eqDZ i (G.coeff 1)`!
  have hG_eq : G = Polynomial.C (G.coeff 0) + Polynomial.X * Polynomial.C (G.coeff 1) := by
    apply Polynomial.ext; intro n
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul,
        show n + 2 ≠ 0 by omega, show n + 1 ≠ 0 by omega, ↓reduceIte, zero_add]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  -- Check `eqDZ i (G.coeff 1) = 0` via degree in `z_i` over `Frac(FX[y₀, z_{1-i}])`:
  have hdz_zero (P : Equation) (hP : ∀ k, (P.coeff k).totalDegree ≤ s)
      (hzero : eqDZ i P = 0) : ∀ k, (P.coeff k).degreeOf i = 0 := by
    intro k
    have hk0 : MvPolynomial.pderiv i (P.coeff k) = 0 := by
      have := congrArg (fun f : Equation => f.coeff k) hzero
      rwa [eqDZ_coeff, Polynomial.coeff_zero] at this
    rw [degreeOf_eq_zero_iff_support]
    intro m hm
    by_contra hpos
    have hm_le : m i ≤ s := (coord_le_totalDegree i hm).trans (hP k)
    have hcoeff := congrArg (fun f : Seeds => f.coeff (m - Finsupp.single i 1)) hk0
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hcoeff
    have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j; by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    have hmi : (m - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = m i := by simp; omega
    have hcast : ((m - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : FX) + 1 = (m i : FX) := by
      calc ((m - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : FX) + 1
          = (((m - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 : ℕ) : FX) := by push_cast; rfl
        _ = (m i : FX) := congrArg Nat.cast hmi
    rw [hadd, hcast] at hcoeff
    have hne_c : (m i : FX) ≠ 0 := by
      intro hz; have hd := (CharP.cast_eq_zero_iff FX p (m i)).mp hz
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hd; omega
    exact (mul_eq_zero.mp hcoeff).elim (MvPolynomial.mem_support_iff.mp hm) hne_c
  -- Prove `G.coeff 1 ∣ eqDZ i (G.coeff 1)` in the UFD `Equation` using `Prime G`:
  have hdvd1 : G.coeff 1 ∣ eqDZ i (G.coeff 1) := by
    have hcop : ∀ q : Equation, Prime q → q ∣ G.coeff 1 → ¬ q ∣ G.coeff 0 := by
      intro q hq hq1 hq0
      have hqG : Polynomial.C q ∣ G := by
        obtain ⟨a, ha⟩ := hq0; obtain ⟨b, hb⟩ := hq1
        refine ⟨Polynomial.C a + Polynomial.X * Polynomial.C b, ?_⟩
        rw [hG_eq, ha, hb]; simp [map_mul]; ring
      rcases hprime.irreducible.isUnit_or_isUnit (show G = Polynomial.C q * _ from hqG.choose_spec) with hu | hu
      · exact hq.not_unit (Polynomial.isUnit_C.mp hu)
      · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hdegG := hqG.choose_spec
        have hCq_ne : Polynomial.C q ≠ 0 := Polynomial.C_ne_zero.mpr hq.ne_zero
        have hch_ne : hqG.choose ≠ 0 := fun hz => hprime.ne_zero (by rw [hdegG, hz, mul_zero])
        have hnd := congrArg Polynomial.natDegree hdegG
        rw [Polynomial.natDegree_mul hCq_ne hch_ne, Polynomial.natDegree_C, hdeg, zero_add] at hnd
        omega
    -- In `Equation` (a UFD!), if `a ∣ b * c` and every prime factor of `a` does not divide `b`, then `a ∣ c`!
    have hprod : G.coeff 1 ∣ G.coeff 0 * eqDZ i (G.coeff 1) := ⟨eqDZ i (G.coeff 0), heq⟩
    haveI : UniqueFactorizationMonoid Equation := inferInstance
    have hrel : IsRelPrime (G.coeff 1) (G.coeff 0) := by
      intro d hd1 hd0
      by_contra hnu
      obtain ⟨q, hq_irr, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hnu
        (fun hz => hG1 (zero_dvd_iff.mp (hz ▸ hd1)))
      exact hcop q (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr)
        (hqd.trans hd1) (hqd.trans hd0)
    exact hrel.dvd_of_dvd_mul_left hprod
  have hdz1 : eqDZ i (G.coeff 1) = 0 := by
    by_contra hne
    obtain ⟨q, hq⟩ := hdvd1
    -- Measure max `degreeOf i` of coefficients of an `Equation`!
    let degI (P : Equation) : ℕ := P.support.sup fun k => (P.coeff k).degreeOf i
    have hdeg_lt : degI (eqDZ i (G.coeff 1)) < degI (G.coeff 1) := by
      have hpos : 0 < degI (G.coeff 1) := by
        by_contra h0
        have hle0 : degI (G.coeff 1) = 0 := by omega
        apply hne; apply Polynomial.ext; intro k
        rw [eqDZ_coeff, Polynomial.coeff_zero]
        by_cases hk : k ∈ (G.coeff 1).support
        · have hk0 : ((G.coeff 1).coeff k).degreeOf i = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.le_sup hk).trans_eq hle0)
          exact MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero hk0
        · rw [Polynomial.notMem_support_iff.mp hk, map_zero]
      apply Finset.sup_lt_iff hpos |>.mpr
      intro k hk
      rw [eqDZ_coeff]
      have hk1 : k ∈ (G.coeff 1).support := by
        by_contra hnot
        have : (eqDZ i (G.coeff 1)).coeff k = 0 := by
          rw [eqDZ_coeff, Polynomial.notMem_support_iff.mp hnot, map_zero]
        exact (Polynomial.mem_support_iff.mp hk) this
      have hle := Finset.le_sup (f := fun k => ((G.coeff 1).coeff k).degreeOf i) hk1
      by_cases h0 : ((G.coeff 1).coeff k).degreeOf i = 0
      · rw [MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero h0, MvPolynomial.degreeOf_zero]; exact hpos
      · exact (degreeOf_pderiv_lt (by omega)).trans_le hle
    -- Map `Equation →+* Polynomial (MvPolynomial (Fin 2) FX)` with outer var `z_i` and inner vars `(y₀, z_{1-i})`:
    let toZSeed : Seeds →+* Polynomial (MvPolynomial (Fin 2) FX) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
        (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X 1))
    let toZ : Equation →+* Polynomial (MvPolynomial (Fin 2) FX) :=
      Polynomial.eval₂RingHom toZSeed (Polynomial.C (MvPolynomial.X 0))
    have htoZ_coeff (P : Equation) (d : ℕ) (e : Fin 2 →₀ ℕ) :
        ((toZ P).coeff d).coeff e =
          ((P.coeff (e 0)).coeff (Finsupp.single i d + Finsupp.single (1 - i) (e 1))) := by
      have hne_i : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
      have hseed_mon (m : Fin 2 →₀ ℕ) (a : FX) :
          toZSeed (MvPolynomial.monomial m a) =
            Polynomial.monomial (m i) (MvPolynomial.monomial (Finsupp.single 1 (m (1 - i))) a) := by
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by intro j; simp)]
        have hprod2 : (∏ j : Fin 2, (toZSeed (MvPolynomial.X j)) ^ m j) =
            Polynomial.X ^ m i * Polynomial.C (MvPolynomial.X 1) ^ m (1 - i) := by
          fin_cases i
          · rw [Fin.prod_univ_two]; simp [toZSeed]
          · rw [Fin.prod_univ_two, mul_comm]; simp [toZSeed]
        rw [map_prod]
        simp_rw [map_pow]
        rw [hprod2]
        have hC : toZSeed (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by simp [toZSeed]
        rw [hC, ← Polynomial.C_pow, mul_comm (Polynomial.X ^ m i), ← mul_assoc, ← Polynomial.C_mul,
          Polynomial.C_mul_X_pow_eq_monomial]
        congr 1
        simp [MvPolynomial.monomial_eq, Finsupp.prod_single_index]
      induction P using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
      | monomial k s =>
        induction s using MvPolynomial.induction_on' with
        | add s₁ s₂ hs₁ hs₂ =>
          rw [map_add (Polynomial.monomial k), map_add, Polynomial.coeff_add, MvPolynomial.coeff_add,
            hs₁, hs₂, Polynomial.coeff_add, MvPolynomial.coeff_add]
        | monomial m a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          have hC' : toZ (Polynomial.C (MvPolynomial.monomial m a)) = toZSeed (MvPolynomial.monomial m a) := by
            simp [toZ]
          have hX' : toZ Polynomial.X = Polynomial.C (MvPolynomial.X 0) := by simp [toZ]
          rw [hC', hX', hseed_mon, ← Polynomial.C_pow, Polynomial.monomial_mul_C]
          by_cases hmd : m i = d
          · rw [hmd, Polynomial.coeff_monomial_same,
              show (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) (m (1 - i))) a) *
                  (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) FX) ^ k =
                MvPolynomial.monomial (Finsupp.single 1 (m (1 - i)) + Finsupp.single 0 k) a by
                  simp [MvPolynomial.monomial_eq, Finsupp.prod_single_index, mul_assoc]; left; ring]
            simp only [MvPolynomial.coeff_monomial, Polynomial.coeff_C_mul_X_pow]
            by_cases he0 : k = e 0
            · rw [if_pos he0.symm]
              have hiff : Finsupp.single (1 : Fin 2) (m (1 - i)) + Finsupp.single 0 k = e ↔
                  m = Finsupp.single i d + Finsupp.single (1 - i) (e 1) := by
                constructor
                · intro h
                  have h1 : m (1 - i) = e 1 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
                  ext j
                  by_cases hj : j = i
                  · subst hj; simp [hmd, Finsupp.single_eq_of_ne hne_i.symm]
                  · have hj' : j = 1 - i := by
                      fin_cases i <;> fin_cases j <;> first | rfl | exact (hj rfl).elim
                    subst hj'; simp [h1, Finsupp.single_eq_of_ne hne_i]
                · intro h
                  have h1 : m (1 - i) = e 1 := by
                    simpa [Finsupp.single_eq_of_ne hne_i] using congrArg (fun f : Fin 2 →₀ ℕ => f (1 - i)) h
                  ext j; fin_cases j <;> simp [he0, h1]
              by_cases h1 : Finsupp.single (1 : Fin 2) (m (1 - i)) + Finsupp.single 0 k = e
              · rw [if_pos h1, MvPolynomial.coeff_monomial, if_pos (hiff.mp h1)]
              · rw [if_neg h1, MvPolynomial.coeff_monomial, if_neg (fun h2 => h1 (hiff.mpr h2))]
            · rw [if_neg (Ne.symm he0), MvPolynomial.coeff_zero]
              have hne_e : Finsupp.single (1 : Fin 2) (m (1 - i)) + Finsupp.single 0 k ≠ e := by
                intro h; exact he0 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h)
              rw [if_neg hne_e]; rfl
          · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hmd), MvPolynomial.coeff_zero,
              Polynomial.coeff_C_mul_X_pow]
            split_ifs with he0
            · rw [MvPolynomial.coeff_monomial]
              have hne_m : m ≠ Finsupp.single i d + Finsupp.single (1 - i) (e 1) := by
                intro h
                have := congrArg (fun f : Fin 2 →₀ ℕ => f i) h
                simp [Finsupp.single_eq_of_ne hne_i.symm] at this
                exact hmd this
              rw [if_neg hne_m]; rfl
            · simp
    have htoZ_inj : Function.Injective toZ := by
      rw [injective_iff_map_eq_zero]
      intro P hP
      apply Polynomial.ext; intro k
      apply MvPolynomial.ext; intro m
      rw [Polynomial.coeff_zero, MvPolynomial.coeff_zero]
      have hne_i : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
      have hm_eq : Finsupp.single i (m i) + Finsupp.single (1 - i) (m (1 - i)) = m := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [Finsupp.single_eq_of_ne hne_i.symm]
        · have hj' : j = 1 - i := by
            fin_cases i <;> fin_cases j <;> first | rfl | exact (hj rfl).elim
          subst hj'; simp [Finsupp.single_eq_of_ne hne_i]
      let e : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (m (1 - i))
      have he0 : e 0 = k := by simp [e]
      have he1 : e 1 = m (1 - i) := by simp [e]
      have hc := htoZ_coeff P (m i) e
      rw [he0, he1, hm_eq, hP, Polynomial.coeff_zero, MvPolynomial.coeff_zero] at hc
      exact hc.symm
    have htoZ_deg (P : Equation) : (toZ P).natDegree = degI P := by
      apply le_antisymm
      · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro d hd
        apply MvPolynomial.ext; intro e
        rw [htoZ_coeff, MvPolynomial.coeff_zero]
        by_cases hk : e 0 ∈ P.support
        · have hle : (P.coeff (e 0)).degreeOf i ≤ degI P :=
            Finset.le_sup (f := fun k => (P.coeff k).degreeOf i) hk
          by_contra hnz
          have hmem : Finsupp.single i d + Finsupp.single (1 - i) (e 1) ∈ (P.coeff (e 0)).support :=
            MvPolynomial.mem_support_iff.mpr hnz
          have hne_i : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
          have hd_le : d ≤ (P.coeff (e 0)).degreeOf i := by
            have := le_degreeOf_of_mem_support i hmem
            simpa [Finsupp.single_eq_of_ne hne_i.symm] using this
          omega
        · rw [Polynomial.notMem_support_iff.mp hk, MvPolynomial.coeff_zero]
          rfl
      · apply Finset.sup_le; intro k hk
        rw [MvPolynomial.degreeOf_eq_sup]
        apply Finset.sup_le; intro m hm
        have hne_i : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
        have hm_eq : Finsupp.single i (m i) + Finsupp.single (1 - i) (m (1 - i)) = m := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [Finsupp.single_eq_of_ne hne_i.symm]
          · have hj' : j = 1 - i := by
              fin_cases i <;> fin_cases j <;> first | rfl | exact (hj rfl).elim
            subst hj'; simp [Finsupp.single_eq_of_ne hne_i]
        let e : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (m (1 - i))
        have hcnz : (toZ P).coeff (m i) ≠ 0 := by
          intro hz
          have hc := htoZ_coeff P (m i) e
          rw [hz, MvPolynomial.coeff_zero] at hc
          have he0 : e 0 = k := by simp [e]
          have he1 : e 1 = m (1 - i) := by simp [e]
          rw [he0, he1, hm_eq] at hc
          exact MvPolynomial.mem_support_iff.mp hm hc.symm
        exact Polynomial.le_natDegree_of_ne_zero hcnz
    have hq_ne : q ≠ 0 := fun hz => hne (by rw [hq, hz, mul_zero])
    have h1z : toZ (G.coeff 1) ≠ 0 := (map_ne_zero_iff toZ htoZ_inj).mpr hG1
    have hqz : toZ q ≠ 0 := (map_ne_zero_iff toZ htoZ_inj).mpr hq_ne
    have hdeg_ge : degI (G.coeff 1) ≤ degI (eqDZ i (G.coeff 1)) := by
      rw [hq, ← htoZ_deg, ← htoZ_deg, map_mul, Polynomial.natDegree_mul h1z hqz]
      omega
    omega
  have hdz0 : eqDZ i (G.coeff 0) = 0 := by
    rw [hdz1, mul_zero] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left hG1
  exact ⟨hdz_zero (G.coeff 0) (hseed 0) hdz0, hdz_zero (G.coeff 1) (hseed 1) hdz1⟩

/-- The 3-way degenerate classification when `jacDet G = 0`. -/
inductive DegenerateCase (G : Jet) (s : ℕ) : Prop
  | zeroSeeds :
      (∀ k, ((G.coeff 0).coeff k).totalDegree = 0) →
      (∀ k, ((G.coeff 1).coeff k).totalDegree = 0) →
      DegenerateCase G s
  | oneSeed (j : Fin 2) :
      (∀ k, ((G.coeff 0).coeff k).degreeOf (1 - j) = 0) →
      (∀ k, ((G.coeff 1).coeff k).degreeOf (1 - j) = 0) →
      DegenerateCase G s
  | hasCurve (Q₀ : MvPolynomial (Fin 3) FX) :
      Q₀ ≠ 0 →
      Q₀.totalDegree ≤ 4 * s →
      1 ≤ Q₀.degreeOf 2 →
      Q₀.degreeOf 2 ≤ s →
      evalQ0 G Q₀ = 0 →
      evalQ0 G (MvPolynomial.pderiv 2 Q₀) ≠ 0 →
      DegenerateCase G s

/-- Generic weight bound on `Polynomial.resultant` over `MvPolynomial σ R`. -/
private theorem resultant_weight_le {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]
    (w : (σ →₀ ℕ) →+ ℕ) (f g : Polynomial (MvPolynomial σ R)) (m n a b : ℕ)
    (hf : ∀ i ≤ m, ∀ e ∈ (f.coeff i).support, w e ≤ a)
    (hg : ∀ i ≤ n, ∀ e ∈ (g.coeff i).support, w e ≤ b) :
    ∀ e ∈ (Polynomial.resultant f g m n).support, w e ≤ n * a + m * b := by
  classical
  have hadd : ∀ {p q : MvPolynomial σ R} {d : ℕ},
      (∀ e ∈ p.support, w e ≤ d) → (∀ e ∈ q.support, w e ≤ d) →
      ∀ e ∈ (p + q).support, w e ≤ d := by
    intro p q d hp hq e he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact hp e h
    · exact hq e h
  have hsum : ∀ {ι : Type} (S : Finset ι) (F : ι → MvPolynomial σ R) (d : ℕ),
      (∀ i ∈ S, ∀ e ∈ (F i).support, w e ≤ d) → ∀ e ∈ (∑ i ∈ S, F i).support, w e ≤ d := by
    intro ι S F d hF
    induction S using Finset.induction_on with
    | empty => intro e he; simp at he
    | insert x S hx ih =>
      rw [Finset.sum_insert hx]
      exact hadd (hF x (Finset.mem_insert_self _ _))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
  have hmul : ∀ {p q : MvPolynomial σ R} {d₁ d₂ : ℕ},
      (∀ e ∈ p.support, w e ≤ d₁) → (∀ e ∈ q.support, w e ≤ d₂) →
      ∀ e ∈ (p * q).support, w e ≤ d₁ + d₂ := by
    intro p q d₁ d₂ hp hq e he
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
    rw [map_add]
    exact Nat.add_le_add (hp u hu) (hq v hv)
  have hprod : ∀ {ι : Type} (S : Finset ι) (F : ι → MvPolynomial σ R) (B : ι → ℕ),
      (∀ i ∈ S, ∀ e ∈ (F i).support, w e ≤ B i) →
      ∀ e ∈ (∏ i ∈ S, F i).support, w e ≤ ∑ i ∈ S, B i := by
    intro ι S F B hF
    induction S using Finset.induction_on with
    | empty =>
      intro e he
      rw [Finset.sum_empty]
      have he0 : e = 0 := by
        by_contra hne
        exact MvPolynomial.mem_support_iff.mp he (by simp [MvPolynomial.coeff_one, Ne.symm hne])
      rw [he0, map_zero]
    | insert x S hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      exact hmul (hF x (Finset.mem_insert_self _ _))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
  have hzsmul : ∀ (k : ℤ) {p : MvPolynomial σ R} {d : ℕ},
      (∀ e ∈ p.support, w e ≤ d) → ∀ e ∈ (k • p).support, w e ≤ d := by
    intro k p d hp e he
    apply hp e
    rw [MvPolynomial.mem_support_iff] at he ⊢
    intro h0; apply he
    rw [MvPolynomial.coeff_smul, h0, smul_zero]
  change ∀ e ∈ (Polynomial.sylvester f g m n).det.support, w e ≤ n * a + m * b
  rw [Matrix.det_apply]
  apply hsum; intro τ _
  apply hzsmul
  let B : Fin (m + n) → ℕ := Fin.addCases (fun _ : Fin m => b) (fun _ : Fin n => a)
  have hBsum : ∑ i : Fin (m + n), B i = n * a + m * b := by
    simp [B, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, add_comm]
  rw [← hBsum]
  apply hprod; intro i _ e he
  cases i using Fin.addCases with
  | left j =>
    simp only [B, Fin.addCases_left]
    have hM : Polynomial.sylvester f g m n (τ (j.castAdd n)) (j.castAdd n) =
        if (τ (j.castAdd n)).val ∈ Set.Icc j.val (j.val + n) then
          g.coeff ((τ (j.castAdd n)).val - j.val) else 0 := by simp [Polynomial.sylvester]
    rw [hM] at he
    split_ifs at he with hI
    · exact hg _ (by have := hI.2; omega) e he
    · simp at he
  | right j =>
    simp only [B, Fin.addCases_right]
    have hM : Polynomial.sylvester f g m n (τ (j.natAdd m)) (j.natAdd m) =
        if (τ (j.natAdd m)).val ∈ Set.Icc j.val (j.val + m) then
          f.coeff ((τ (j.natAdd m)).val - j.val) else 0 := by simp [Polynomial.sylvester]
    rw [hM] at he
    split_ifs at he with hI
    · exact hf _ (by have := hI.2; omega) e he
    · simp at he

/-- Embed `Equation` into `Polynomial (MvPolynomial (Fin 4) FX)` (outer var = `z₀`, inner = `(y₀, y₁, y₂, z₁)`). -/
private def eqToR4 : Equation →+* Polynomial (MvPolynomial (Fin 4) FX) :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun j => if j = 0 then Polynomial.X else Polynomial.C (MvPolynomial.X 3)))
    (Polynomial.C (MvPolynomial.X 0))

/-- Evaluate `Polynomial (MvPolynomial (Fin 4) FX)` at `z₀` (outer) and `(y₀, y₁*, y₂*, z₁)` (inner). -/
private def eval31Poly (G : Jet) : Polynomial (MvPolynomial (Fin 4) FX) →+* K0 :=
  Polynomial.eval₂RingHom (eval31 G) (algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 0)))

private theorem eval31Poly_eqToR4 (G : Jet) (P : Equation) :
    eval31Poly G (eqToR4 P) = algebraMap Equation K0 P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k s =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
    have hX : eval31Poly G (eqToR4 Polynomial.X) = algebraMap Equation K0 Polynomial.X := by
      simp [eqToR4, eval31Poly, eval31]
    rw [hX]
    congr 1
    induction s using MvPolynomial.induction_on' with
    | add s₁ s₂ hs₁ hs₂ => simp only [map_add, add_mul, hs₁, hs₂]
    | monomial m a =>
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul]
      have hC : eval31Poly G (eqToR4 (Polynomial.C (MvPolynomial.C a))) =
          algebraMap Equation K0 (Polynomial.C (MvPolynomial.C a)) := by
        simp [eqToR4, eval31Poly, eval31]
      rw [hC]; congr 1
      rw [Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_two]
      simp only [map_mul, map_pow]
      have hZ0 : eval31Poly G (eqToR4 (Polynomial.C (MvPolynomial.X 0))) =
          algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 0)) := by
        simp [eqToR4, eval31Poly]
      have hZ1 : eval31Poly G (eqToR4 (Polynomial.C (MvPolynomial.X 1))) =
          algebraMap Equation K0 (Polynomial.C (MvPolynomial.X 1)) := by
        simp [eqToR4, eval31Poly, eval31]
      rw [hZ0, hZ1]

private theorem eqToR4_support_bounds (P : Equation) (dy ds : ℕ)
    (hdy : ∀ k, P.coeff k ≠ 0 → k ≤ dy)
    (hds : ∀ k, (P.coeff k).totalDegree ≤ ds) (i : ℕ) :
    (∀ e ∈ ((eqToR4 P).coeff i).support, e 0 + e 1 + e 2 ≤ dy ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 ≤ ds) ∧
    (i > ds → (eqToR4 P).coeff i = 0) := by
  have hterm (k : ℕ) (m : Fin 2 →₀ ℕ) (a : FX) :
      eqToR4 (Polynomial.monomial k (MvPolynomial.monomial m a)) =
        Polynomial.monomial (m 0)
          (MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 3 (m 1)) a) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_two]
    simp only [map_mul, map_pow]
    have hX : eqToR4 Polynomial.X = Polynomial.C (MvPolynomial.X 0) := by simp [eqToR4]
    have hC : eqToR4 (Polynomial.C (MvPolynomial.C a)) = Polynomial.C (MvPolynomial.C a) := by
      simp [eqToR4]
    have hZ0 : eqToR4 (Polynomial.C (MvPolynomial.X 0)) = Polynomial.X := by simp [eqToR4]
    have hZ1 : eqToR4 (Polynomial.C (MvPolynomial.X 1)) = Polynomial.C (MvPolynomial.X 3) := by
      simp [eqToR4]
    rw [hX, hC, hZ0, hZ1, ← Polynomial.C_pow, ← Polynomial.C_pow]
    trans (Polynomial.C (MvPolynomial.C a *
        (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) FX) ^ k *
        MvPolynomial.X 3 ^ m 1) * Polynomial.X ^ m 0)
    · simp only [map_mul]; ring
    rw [Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      add_zero, zero_add, pow_zero, mul_one]
    ring
  have hexp : eqToR4 P = ∑ k ∈ P.support, ∑ m ∈ (P.coeff k).support,
      Polynomial.monomial (m 0)
        (MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 3 (m 1)) ((P.coeff k).coeff m)) := by
    conv_lhs => rw [P.as_sum_support, map_sum]
    apply Finset.sum_congr rfl; intro k _
    conv_lhs => rw [(P.coeff k).as_sum, map_sum (Polynomial.monomial k), map_sum]
    apply Finset.sum_congr rfl; intro m _
    exact hterm k m _
  constructor
  · intro e he
    rw [hexp, Polynomial.finsetSum_coeff] at he
    have hmem : e ∈ (P.support.biUnion fun k => (P.coeff k).support.biUnion fun m =>
        ((Polynomial.monomial (m 0)
          (MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 3 (m 1))
            ((P.coeff k).coeff m))).coeff i).support) := by
      have h1 := MvPolynomial.support_sum he
      refine Finset.mem_biUnion.mp h1 |>.elim fun k hk => ?_
      rw [Polynomial.finsetSum_coeff] at hk
      have h2 := MvPolynomial.support_sum hk.2
      obtain ⟨m, hm1, hm2⟩ := Finset.mem_biUnion.mp h2
      exact Finset.mem_biUnion.mpr ⟨k, hk.1, Finset.mem_biUnion.mpr ⟨m, hm1, hm2⟩⟩
    obtain ⟨k, hk, hrest⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨m, hm, he'⟩ := Finset.mem_biUnion.mp hrest
    by_cases hmi : m 0 = i
    · rw [hmi, Polynomial.coeff_monomial_same] at he'
      have heq : e = Finsupp.single 0 k + Finsupp.single 3 (m 1) := by
        have := MvPolynomial.support_monomial_subset he'
        exact Finset.mem_singleton.mp this
      have hk_le : k ≤ dy := hdy k (Polynomial.mem_support_iff.mp hk)
      have hm1_le : m 1 ≤ ds := (coord_le_totalDegree 1 hm).trans (hds k)
      rw [heq]; simp [hk_le, hm1_le]
    · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm hmi)] at he'; simp at he'
  · intro hi
    rw [hexp, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero; intro k _
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero; intro m hm
    have hm0_le : m 0 ≤ ds := (coord_le_totalDegree 0 hm).trans (hds k)
    have hne : m 0 ≠ i := by omega
    simp [Polynomial.coeff_monomial, hne]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- Main Case B theorem: if `jacDet G = 0` for a prime linear seed `G` with `jetDegree G ≤ 2`
and `seedDegree G ≤ s` (`2 * s^2 < p`), then `G` satisfies one of the 3 `DegenerateCase` branches! -/
theorem degenerate_of_jacDet_eq_zero {G : Jet} {s : ℕ} (hs : 2 * s ^ 2 < p)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G ≤ 2)
    (hseed : seedDegree G ≤ s) (hjac : jacDet G = 0) :
    DegenerateCase G s := by
  classical
  have : CharP FX p := charP_FX
  have : CharP K0 p := charP_K0
  have hs_p : s < p := by nlinarith
  have hseed' : ∀ j k, ((G.coeff j).coeff k).totalDegree ≤ s := (seedDegree_le G s).mp hseed
  have hjet' : ∀ j k, (G.coeff j).coeff k ≠ 0 → k + j ≤ 2 := (jetDegree_le G 2).mp hjet
  by_cases hd0 : dZ 0 (y1Star G) = 0
  · have h0 := coeff_degreeOf_zero_of_dZ_y1Star_zero hs_p hprime hslope hseed' 0 hd0
    by_cases hd1 : dZ 1 (y1Star G) = 0
    · have h1 := coeff_degreeOf_zero_of_dZ_y1Star_zero hs_p hprime hslope hseed' 1 hd1
      refine DegenerateCase.zeroSeeds (fun k => ?_) (fun k => ?_)
      · rw [MvPolynomial.totalDegree_eq_zero_iff]
        intro m hm j; fin_cases j
        · exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hm).trans_eq (h0.1 k))
        · exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans_eq (h1.1 k))
      · rw [MvPolynomial.totalDegree_eq_zero_iff]
        intro m hm j; fin_cases j
        · exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hm).trans_eq (h0.2 k))
        · exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans_eq (h1.2 k))
    · exact DegenerateCase.oneSeed 1 (by simpa using h0.1) (by simpa using h0.2)
  · by_cases hd1 : dZ 1 (y1Star G) = 0
    · have h1 := coeff_degreeOf_zero_of_dZ_y1Star_zero hs_p hprime hslope hseed' 1 hd1
      exact DegenerateCase.oneSeed 0 (by simpa using h1.1) (by simpa using h1.2)
    · -- Both `dZ 0 (y1Star G) ≠ 0` and `dZ 1 (y1Star G) ≠ 0`!
      -- Construct `gPoly, g'Poly : Polynomial (MvPolynomial (Fin 4) FX)` (outer var `z₀`):
      let g0 := eqToR4 (G.coeff 0)
      let g1 := eqToR4 (G.coeff 1)
      let gPoly : Polynomial (MvPolynomial (Fin 4) FX) :=
        g0 + g1 * Polynomial.C (MvPolynomial.X 1)
      let g'Poly : Polynomial (MvPolynomial (Fin 4) FX) :=
        eqToR4 (eqDX (G.coeff 0)) +
        eqToR4 (eqDX (G.coeff 1) + eqDY0 (G.coeff 0)) * Polynomial.C (MvPolynomial.X 1) +
        eqToR4 (eqDY0 (G.coeff 1)) * Polynomial.C (MvPolynomial.X 1 ^ 2) +
        Polynomial.C (2 : MvPolynomial (Fin 4) FX) * g1 * Polynomial.C (MvPolynomial.X 2)
      -- Show `gPoly.natDegree > 0` (since `dZ 0 (y1Star G) ≠ 0`):
      have hg_deg_pos : 0 < gPoly.natDegree := by
        by_contra h0
        have hdeg0 : gPoly.natDegree = 0 := by omega
        -- Then `G.coeff 0` and `G.coeff 1` have `degreeOf 0 = 0`, contradicting `hd0`!
        have hzero0 : ∀ j : Fin 2, ∀ k, ((G.coeff j.val).coeff k).degreeOf 0 = 0 := by
          intro j k
          rw [degreeOf_eq_zero_iff_support]
          intro m hm
          by_contra hm0
          have hm0_pos : 0 < m 0 := Nat.pos_of_ne_zero hm0
          have hcoeff_eq : (gPoly.coeff (m 0)).coeff
              (Finsupp.single 0 k + Finsupp.single 1 j.val + Finsupp.single 3 (m 1)) =
              ((G.coeff j.val).coeff k).coeff m := by
            have hcoeff_eqToR4 (P : Equation) (d : ℕ) (e : Fin 4 →₀ ℕ) :
                ((eqToR4 P).coeff d).coeff e =
                  if e 1 = 0 ∧ e 2 = 0 then
                    ((P.coeff (e 0)).coeff (Finsupp.single 0 d + Finsupp.single 1 (e 3)))
                  else 0 := by
              have hterm (k' : ℕ) (m' : Fin 2 →₀ ℕ) (a : FX) :
                  eqToR4 (Polynomial.monomial k' (MvPolynomial.monomial m' a)) =
                    Polynomial.monomial (m' 0)
                      (MvPolynomial.monomial (Finsupp.single 0 k' + Finsupp.single 3 (m' 1)) a) := by
                rw [← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq,
                  Finsupp.prod_fintype _ _ (by intro l; simp), Fin.prod_univ_two]
                simp only [map_mul, map_pow]
                have hX : eqToR4 Polynomial.X = Polynomial.C (MvPolynomial.X 0) := by simp [eqToR4]
                have hC : eqToR4 (Polynomial.C (MvPolynomial.C a)) = Polynomial.C (MvPolynomial.C a) := by
                  simp [eqToR4]
                have hZ0 : eqToR4 (Polynomial.C (MvPolynomial.X 0)) = Polynomial.X := by simp [eqToR4]
                have hZ1 : eqToR4 (Polynomial.C (MvPolynomial.X 1)) = Polynomial.C (MvPolynomial.X 3) := by
                  simp [eqToR4]
                rw [hX, hC, hZ0, hZ1, ← Polynomial.C_pow, ← Polynomial.C_pow]
                trans (Polynomial.C (MvPolynomial.C a *
                    (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) FX) ^ k' *
                    MvPolynomial.X 3 ^ m' 1) * Polynomial.X ^ m' 0)
                · simp only [map_mul]; ring
                rw [Polynomial.C_mul_X_pow_eq_monomial]
                congr 1
                rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro l; simp), Fin.prod_univ_four]
                simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
                  Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
                  Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
                  Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
                  Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
                  Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
                  add_zero, zero_add, pow_zero, mul_one]
                ring
              induction P using Polynomial.induction_on' with
              | add p q hp hq =>
                simp only [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
                split_ifs <;> simp
              | monomial k' s' =>
                induction s' using MvPolynomial.induction_on' with
                | add s₁ s₂ hs₁ hs₂ =>
                  rw [map_add (Polynomial.monomial k')]
                  simp only [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hs₁, hs₂]
                  split_ifs <;> simp
                | monomial m' a =>
                  rw [hterm]
                  by_cases h1 : m' 0 = d
                  · rw [h1, Polynomial.coeff_monomial_same]
                    by_cases h2 : e 1 = 0 ∧ e 2 = 0
                    · rw [if_pos h2]
                      by_cases h3 : k' = e 0
                      · rw [h3, Polynomial.coeff_monomial_same,
                          MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
                        have hiff : Finsupp.single (0 : Fin 4) (e 0) + Finsupp.single 3 (m' 1) = e ↔
                            m' = Finsupp.single 0 d + Finsupp.single 1 (e 3) := by
                          constructor
                          · intro h
                            have h3' : m' 1 = e 3 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 3) h
                            ext l; fin_cases l <;> simp [h1, h3']
                          · intro h
                            have h3' : m' 1 = e 3 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
                            ext l; fin_cases l <;> simp [h3', h2.1, h2.2]
                        by_cases ha : Finsupp.single (0 : Fin 4) (e 0) + Finsupp.single 3 (m' 1) = e
                        · rw [if_pos ha, if_pos (hiff.mp ha)]
                        · rw [if_neg ha, if_neg (fun hb => ha (hiff.mpr hb))]
                      · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm h3), MvPolynomial.coeff_monomial,
                          MvPolynomial.coeff_zero]
                        have hne : Finsupp.single (0 : Fin 4) k' + Finsupp.single 3 (m' 1) ≠ e := by
                          intro h; exact h3 (by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 0) h)
                        rw [if_neg hne]; rfl
                    · rw [if_neg h2, MvPolynomial.coeff_monomial]
                      have hne : Finsupp.single (0 : Fin 4) k' + Finsupp.single 3 (m' 1) ≠ e := by
                        intro h; apply h2
                        have h1' : (0 : ℕ) = e 1 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 1) h
                        have h2' : (0 : ℕ) = e 2 := by simpa using congrArg (fun f : Fin 4 →₀ ℕ => f 2) h
                        exact ⟨h1'.symm, h2'.symm⟩
                      rw [if_neg hne]
                  · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm h1), MvPolynomial.coeff_zero]
                    split_ifs with h2
                    · by_cases h3 : k' = e 0
                      · rw [h3, Polynomial.coeff_monomial_same,
                          MvPolynomial.coeff_monomial]
                        have hne : m' ≠ Finsupp.single 0 d + Finsupp.single 1 (e 3) := by
                          intro h; exact h1 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h)
                        rw [if_neg hne]; rfl
                      · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm h3), MvPolynomial.coeff_zero]; rfl
                    · rfl
            have hm_eq : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1) = m := by
              ext l; fin_cases l <;> simp
            dsimp only [gPoly, g0, g1]
            rw [Polynomial.coeff_add, Polynomial.coeff_mul_C, MvPolynomial.coeff_add]
            fin_cases j
            · simp only [Fin.zero_eta, Fin.val_zero, Finsupp.single_zero, add_zero]
              rw [hcoeff_eqToR4, if_pos ⟨by simp, by simp⟩,
                MvPolynomial.coeff_mul_X', if_neg (by simp), add_zero]
              simpa [hm_eq]
            · simp only [Fin.mk_one, Fin.val_one]
              rw [hcoeff_eqToR4, if_neg (by simp), zero_add, MvPolynomial.coeff_mul_X',
                if_pos (by simp)]
              have hsub : Finsupp.single (0 : Fin 4) k + Finsupp.single 1 1 +
                  Finsupp.single 3 (m 1) - Finsupp.single 1 1 =
                  Finsupp.single 0 k + Finsupp.single 3 (m 1) := by
                ext l; fin_cases l <;> simp
              rw [hsub, hcoeff_eqToR4, if_pos ⟨by simp, by simp⟩]
              simpa [hm_eq]
          have h0c : gPoly.coeff (m 0) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [h0c, MvPolynomial.coeff_zero] at hcoeff_eq
          exact MvPolynomial.mem_support_iff.mp hm hcoeff_eq.symm
        apply hd0
        have hG1 : G.coeff 1 ≠ 0 := by
          rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
        have h1ne : algebraMap Equation K0 (G.coeff 1) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Equation K0)).mpr hG1
        have hdz (j : Fin 2) : eqDZ 0 (G.coeff j.val) = 0 := by
          apply Polynomial.ext; intro k
          rw [eqDZ_coeff, Polynomial.coeff_zero]
          exact MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero (hzero0 j k)
        unfold y1Star
        rw [dZ_div 0 _ _ h1ne, (dZ 0).map_neg, dZ_alg, dZ_alg]
        have hdz0 : eqDZ 0 (G.coeff 0) = 0 := hdz 0
        have hdz1 : eqDZ 0 (G.coeff 1) = 0 := hdz 1
        rw [hdz0, hdz1]
        simp
      -- Degree bounds on `gPoly` and `g'Poly`:
      have hg_deg_le : gPoly.natDegree ≤ s := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
        dsimp only [gPoly, g0, g1]
        rw [Polynomial.coeff_add, Polynomial.coeff_mul_C,
          (eqToR4_support_bounds (G.coeff 0) 2 s (fun k hk => by have := hjet' 0 k hk; omega) (hseed' 0) i).2 hi,
          (eqToR4_support_bounds (G.coeff 1) 1 s (fun k hk => by have := hjet' 1 k hk; omega) (hseed' 1) i).2 hi]
        simp
      have hg'_deg_le : g'Poly.natDegree ≤ s := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
        have hdx_seed (P : Equation) (hP : ∀ k, (P.coeff k).totalDegree ≤ s) (k : ℕ) :
            ((eqDX P).coeff k).totalDegree ≤ s := by
          rw [eqDX_coeff]; apply Finset.sup_le; intro m hm
          have hmem : m ∈ (P.coeff k).support := by
            by_contra hnot
            exact MvPolynomial.mem_support_iff.mp hm (by
              rw [Research6966.GenericPhysicalCentre.deriv_coeff,
                MvPolynomial.notMem_support_iff.mp hnot, map_zero])
          exact (MvPolynomial.le_totalDegree hmem).trans (hP k)
        have hdy_seed (P : Equation) (hP : ∀ k, (P.coeff k).totalDegree ≤ s) (k : ℕ) :
            ((eqDY0 P).coeff k).totalDegree ≤ s := by
          rw [eqDY0_apply, Polynomial.coeff_derivative]; apply Finset.sup_le; intro m hm
          have hmem : m ∈ (P.coeff (k + 1)).support := by
            by_contra hnot
            exact MvPolynomial.mem_support_iff.mp hm (by
              rw [show ((k : Seeds) + 1) = MvPolynomial.C ((k : FX) + 1) from by simp,
                mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnot, mul_zero])
          exact (MvPolynomial.le_totalDegree hmem).trans (hP (k + 1))
        have hsum_seed (k : ℕ) : (((eqDX (G.coeff 1) + eqDY0 (G.coeff 0)).coeff k)).totalDegree ≤ s := by
          rw [Polynomial.coeff_add]
          exact (MvPolynomial.totalDegree_add _ _).trans
            (max_le (hdx_seed _ (hseed' 1) k) (hdy_seed _ (hseed' 0) k))
        dsimp only [g'Poly, g1]
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
          Polynomial.coeff_C_mul,
          (eqToR4_support_bounds (eqDX (G.coeff 0)) (eqDX (G.coeff 0)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk) (hdx_seed _ (hseed' 0)) i).2 hi,
          (eqToR4_support_bounds (eqDX (G.coeff 1) + eqDY0 (G.coeff 0))
            (eqDX (G.coeff 1) + eqDY0 (G.coeff 0)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk) hsum_seed i).2 hi,
          (eqToR4_support_bounds (eqDY0 (G.coeff 1)) (eqDY0 (G.coeff 1)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk) (hdy_seed _ (hseed' 1)) i).2 hi,
          (eqToR4_support_bounds (G.coeff 1) 1 s (fun k hk => by have := hjet' 1 k hk; omega) (hseed' 1) i).2 hi]
        simp
      -- Define `R := resultant gPoly g'Poly gPoly.natDegree g'Poly.natDegree`!
      let m := gPoly.natDegree
      let n := g'Poly.natDegree
      let R : MvPolynomial (Fin 4) FX := Polynomial.resultant gPoly g'Poly m n
      -- Step 1: `eval31 G R = 0`:
      have heval_g : eval31Poly G gPoly = 0 := by
        have hG1 : G.coeff 1 ≠ 0 := by
          rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
        have h1ne : algebraMap Equation K0 (G.coeff 1) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Equation K0)).mpr hG1
        dsimp only [gPoly, g0, g1]
        rw [map_add, map_mul, eval31Poly_eqToR4, eval31Poly_eqToR4]
        have hC1 : eval31Poly G (Polynomial.C (MvPolynomial.X 1)) = y1Star G := by
          simp [eval31Poly, eval31]
        rw [hC1, y1Star]; field_simp [h1ne]; ring
      have heval_g' : eval31Poly G g'Poly = 0 := by
        have hG1 : G.coeff 1 ≠ 0 := by
          rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
        have h1ne : algebraMap Equation K0 (G.coeff 1) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Equation K0)).mpr hG1
        have h21 : (2 : K0) * algebraMap Equation K0 (G.coeff 1) ≠ 0 :=
          mul_ne_zero two_ne_zero_K0 h1ne
        dsimp only [g'Poly, g1]
        rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
          eval31Poly_eqToR4, eval31Poly_eqToR4, eval31Poly_eqToR4, eval31Poly_eqToR4, map_add]
        have hC1 : eval31Poly G (Polynomial.C (MvPolynomial.X 1)) = y1Star G := by
          simp [eval31Poly, eval31]
        have hC1sq : eval31Poly G (Polynomial.C (MvPolynomial.X 1 ^ 2)) = y1Star G ^ 2 := by
          rw [Polynomial.C_pow, map_pow, hC1]
        have hC2 : eval31Poly G (Polynomial.C (MvPolynomial.X 2)) = y2Star G := by
          simp [eval31Poly, eval31]
        have hCtwo : eval31Poly G (Polynomial.C (2 : MvPolynomial (Fin 4) FX)) = (2 : K0) := by
          simp [eval31Poly, eval31]
        rw [hC1, hC1sq, hC2, hCtwo, y2Star_eq_div G hG1, P2, y1Star, eqDY0_apply, eqDY0_apply]
        simp only [map_sub, map_add, map_mul, map_pow]
        have hrat2 : ∀ (a b da db a' b' : K0), b ≠ 0 → (2 : K0) ≠ 0 →
            da + (db + a') * (-a / b) + b' * (-a / b) ^ 2 +
              2 * b * ((b * a * (a' + db) - b ^ 2 * da - a ^ 2 * b') / (2 * b ^ 3)) = 0 := by
          intro a b da db a' b' hb h2
          field_simp [hb, h2]
          ring
        exact hrat2 _ _ _ _ _ _ h1ne two_ne_zero_K0
      have hR_vanish : eval31 G R = 0 := by
        obtain ⟨a, b, _, _, he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
          gPoly g'Poly le_rfl le_rfl (Or.inl (Nat.ne_of_gt hg_deg_pos))
        have h := congrArg (eval31Poly G) he
        simp only [map_add, map_mul, heval_g, heval_g', mul_zero, add_zero] at h
        simpa [eval31Poly, R] using h.symm
      -- Step 2: Degree bounds on `R` via `resultant_weight_le`!
      have hg_supp (i : ℕ) (e : Fin 4 →₀ ℕ) (he : e ∈ (gPoly.coeff i).support) :
          e 0 + e 1 + e 2 ≤ 2 ∧ e 2 = 0 ∧ e 3 ≤ s := by
        dsimp only [gPoly, g0, g1] at he
        rw [Polynomial.coeff_add, Polynomial.coeff_mul_C] at he
        rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h0 | h1
        · have hb := (eqToR4_support_bounds (G.coeff 0) 2 s
            (fun k hk => by have := hjet' 0 k hk; omega) (hseed' 0) i).1 e h0
          exact ⟨hb.1, hb.2.2.1, hb.2.2.2⟩
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
          have hv' : v = Finsupp.single 1 1 := Finset.mem_singleton.mp (by
            simpa [MvPolynomial.support_X] using hv)
          have hb := (eqToR4_support_bounds (G.coeff 1) 1 s
            (fun k hk => by have := hjet' 1 k hk; omega) (hseed' 1) i).1 u hu
          rw [hv']; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), add_zero]
          omega
      have hg'_supp (i : ℕ) (e : Fin 4 →₀ ℕ) (he : e ∈ (g'Poly.coeff i).support) :
          e 0 + e 1 + e 2 ≤ 2 ∧ e 2 ≤ 1 ∧ e 3 ≤ s := by
        have hdx_y (P : Equation) (dy : ℕ) (hdy : ∀ k, P.coeff k ≠ 0 → k ≤ dy) :
            ∀ k, (eqDX P).coeff k ≠ 0 → k ≤ dy := by
          intro k hk; apply hdy k; intro h0; apply hk; rw [eqDX_coeff, h0, map_zero]
        have hdy_y (P : Equation) (dy : ℕ) (hdy : ∀ k, P.coeff k ≠ 0 → k ≤ dy) :
            ∀ k, (eqDY0 P).coeff k ≠ 0 → k ≤ dy - 1 := by
          intro k hk
          have h1 : P.coeff (k + 1) ≠ 0 := by
            intro h0; apply hk; rw [eqDY0_apply, Polynomial.coeff_derivative, h0, zero_mul]
          have := hdy (k + 1) h1; omega
        have hdx_s (P : Equation) (hP : ∀ k, (P.coeff k).totalDegree ≤ s) (k : ℕ) :
            ((eqDX P).coeff k).totalDegree ≤ s := by
          rw [eqDX_coeff]; apply Finset.sup_le; intro u hu
          have hm : u ∈ (P.coeff k).support := by
            by_contra hnot; exact MvPolynomial.mem_support_iff.mp hu (by
              rw [Research6966.GenericPhysicalCentre.deriv_coeff,
                MvPolynomial.notMem_support_iff.mp hnot, map_zero])
          exact (MvPolynomial.le_totalDegree hm).trans (hP k)
        have hdy_s (P : Equation) (hP : ∀ k, (P.coeff k).totalDegree ≤ s) (k : ℕ) :
            ((eqDY0 P).coeff k).totalDegree ≤ s := by
          rw [eqDY0_apply, Polynomial.coeff_derivative]; apply Finset.sup_le; intro u hu
          have hm : u ∈ (P.coeff (k + 1)).support := by
            by_contra hnot; exact MvPolynomial.mem_support_iff.mp hu (by
              rw [show ((k : Seeds) + 1) = MvPolynomial.C ((k : FX) + 1) from by simp,
                mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnot, mul_zero])
          exact (MvPolynomial.le_totalDegree hm).trans (hP (k + 1))
        dsimp only [g'Poly, g1] at he
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
          Polynomial.coeff_C_mul] at he
        rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h123 | h4
        · rcases Finset.mem_union.mp (MvPolynomial.support_add h123) with h12 | h3
          · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
            · have hb := (eqToR4_support_bounds _ 2 s
                (hdx_y _ 2 (fun k hk => by have := hjet' 0 k hk; omega)) (hdx_s _ (hseed' 0)) i).1 e h1
              omega
            · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
              have hv' : v = Finsupp.single 1 1 := Finset.mem_singleton.mp (by
                simpa [MvPolynomial.support_X] using hv)
              have hb := (eqToR4_support_bounds _ 1 s
                (fun k hk => by
                  rw [Polynomial.coeff_add] at hk
                  by_cases hA : (eqDX (G.coeff 1)).coeff k ≠ 0
                  · exact hdx_y _ 1 (fun k' hk' => by have := hjet' 1 k' hk'; omega) k hA
                  · push_neg at hA; rw [hA, zero_add] at hk
                    exact hdy_y _ 2 (fun k' hk' => by have := hjet' 0 k' hk'; omega) k hk)
                (fun k => by
                  rw [Polynomial.coeff_add]
                  exact (MvPolynomial.totalDegree_add _ _).trans
                    (max_le (hdx_s _ (hseed' 1) k) (hdy_s _ (hseed' 0) k))) i).1 u hu
              rw [hv']; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
                Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
                Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), add_zero]
              omega
          · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h3)
            have hv' : v = Finsupp.single 1 2 := Finset.mem_singleton.mp (by
              have hsq : (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) FX) ^ 2 =
                  MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
                simp [MvPolynomial.monomial_eq, Finsupp.prod_single_index]
              rw [hsq] at hv; exact MvPolynomial.support_monomial_subset hv)
            have hb := (eqToR4_support_bounds _ 0 s
              (hdy_y _ 1 (fun k hk => by have := hjet' 1 k hk; omega)) (hdy_s _ (hseed' 1)) i).1 u hu
            rw [hv']; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), add_zero]
            omega
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h4)
          have hv' : v = Finsupp.single 2 1 := Finset.mem_singleton.mp (by
            simpa [MvPolynomial.support_X] using hv)
          have hu' : u ∈ (g1.coeff i).support := by
            rw [MvPolynomial.mem_support_iff] at hu ⊢
            intro h0; apply hu
            rw [show (2 : MvPolynomial (Fin 4) FX) = MvPolynomial.C 2 from rfl,
              MvPolynomial.coeff_C_mul, h0, mul_zero]
          have hb := (eqToR4_support_bounds (G.coeff 1) 1 s
            (fun k hk => by have := hjet' 1 k hk; omega) (hseed' 1) i).1 u hu'
          rw [hv']; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2), add_zero]
          omega
      have hR_y012 : ∀ e ∈ R.support, e 0 + e 1 + e 2 ≤ 4 * s := by
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 0 + e 1 + e 2
            map_zero' := by simp
            map_add' := fun a b => by simp; omega }
        have hb := resultant_weight_le w gPoly g'Poly m n 2 2
          (fun i _ e he => (hg_supp i e he).1) (fun i _ e he => (hg'_supp i e he).1)
        intro e he; exact (hb e he).trans (by omega)
      have hR_d2 : R.degreeOf 2 ≤ s := by
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 2
            map_zero' := by simp
            map_add' := fun a b => by simp }
        have hb := resultant_weight_le w gPoly g'Poly m n 0 1
          (fun i _ e he => le_of_eq (hg_supp i e he).2.1) (fun i _ e he => (hg'_supp i e he).2.1)
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.sup_le fun e he => (hb e he).trans (by omega)
      have hR_d3 : R.degreeOf 3 ≤ 2 * s ^ 2 := by
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 3
            map_zero' := by simp
            map_add' := fun a b => by simp }
        have hb := resultant_weight_le w gPoly g'Poly m n s s
          (fun i _ e he => (hg_supp i e he).2.2) (fun i _ e he => (hg'_supp i e he).2.2)
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.sup_le fun e he => (hb e he).trans (by nlinarith)
      -- Step 3: `R ≠ 0` (via irreducibility of `gPoly` over `Frac(FX[y₀,y₁,z₁])(y₂)` and `y₂`-coeff 1):
      have hR_ne : R ≠ 0 := by
        -- Pull out `y₂` (var 2) from `MvPolynomial (Fin 4) FX` to `Polynomial (MvPolynomial (Fin 3) FX)`:
        -- Variables of `R3 := MvPolynomial (Fin 3) FX` are `(y₀, y₁, z₁)`.
        let R3 := MvPolynomial (Fin 3) FX
        let toR3 : Equation →+* Polynomial R3 :=
          Polynomial.eval₂RingHom
            (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
              (fun j => if j = 0 then Polynomial.X else Polynomial.C (MvPolynomial.X 2)))
            (Polynomial.C (MvPolynomial.X 0))
        let jetToZ0 : Jet →+* Polynomial R3 :=
          Polynomial.eval₂RingHom toR3 (Polynomial.C (MvPolynomial.X 1))
        let z0ToJet : Polynomial R3 →+* Jet :=
          Polynomial.eval₂RingHom
            (MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C.comp MvPolynomial.C))
              ![Polynomial.C Polynomial.X, Polynomial.X,
                Polynomial.C (Polynomial.C (MvPolynomial.X 1))])
            (Polynomial.C (Polynomial.C (MvPolynomial.X 0)))
        have hleft : z0ToJet.comp jetToZ0 = RingHom.id Jet := by
          apply Polynomial.ringHom_ext'
          · apply Polynomial.ringHom_ext'
            · apply MvPolynomial.ringHom_ext
              · intro a
                simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
              · intro j; fin_cases j <;>
                  simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
            · simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
          · simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
        have hright : jetToZ0.comp z0ToJet = RingHom.id (Polynomial R3) := by
          apply Polynomial.ringHom_ext'
          · apply MvPolynomial.ringHom_ext
            · intro a
              simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
            · intro j; fin_cases j <;>
                simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
          · simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
        let eJet : Jet ≃+* Polynomial R3 :=
          { toFun := jetToZ0
            invFun := z0ToJet
            left_inv := RingHom.congr_fun hleft
            right_inv := RingHom.congr_fun hright
            map_mul' := jetToZ0.map_mul
            map_add' := jetToZ0.map_add }
        -- Embed `R3 →+* MvPolynomial (Fin 4) FX` (inserting unused `y₂` at index 2):
        let insY2 : R3 →+* MvPolynomial (Fin 4) FX :=
          (MvPolynomial.rename (![0, 1, 3] : Fin 3 → Fin 4)).toRingHom
        have hmap_hom : (Polynomial.mapRingHom insY2).comp toR3 = eqToR4 := by
          apply Polynomial.ringHom_ext'
          · apply MvPolynomial.ringHom_ext
            · intro a
              simp [toR3, eqToR4, insY2, R3, Polynomial.coe_eval₂RingHom]
            · intro j; fin_cases j <;>
                simp [toR3, eqToR4, insY2, R3, Polynomial.coe_eval₂RingHom]
          · simp [toR3, eqToR4, insY2, R3, Polynomial.coe_eval₂RingHom]
        have hmap_eq (P : Equation) : (toR3 P).map insY2 = eqToR4 P :=
          RingHom.congr_fun hmap_hom P
        -- Check `gPoly = (eJet G).map insY2` and `(eJet G).natDegree = m`:
        have hg_eq : gPoly = (eJet G).map insY2 := by
          have hG_eq : G = Polynomial.C (G.coeff 0) + Polynomial.X * Polynomial.C (G.coeff 1) := by
            apply Polynomial.ext; intro k
            match k with
            | 0 => simp
            | 1 => simp
            | k + 2 =>
              simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul,
                show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte, zero_add]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have heG : eJet G = jetToZ0 G := rfl
          rw [heG, hG_eq]
          simp only [map_add, map_mul, Polynomial.map_add, Polynomial.map_mul]
          have h0 : jetToZ0 (Polynomial.C (G.coeff 0)) = toR3 (G.coeff 0) := by
            simp [jetToZ0, R3, Polynomial.coe_eval₂RingHom]
          have h1 : jetToZ0 (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1) := by
            simp [jetToZ0, R3, Polynomial.coe_eval₂RingHom]
          have hX : jetToZ0 Polynomial.X = Polynomial.C (MvPolynomial.X 1) := by
            simp [jetToZ0, R3, Polynomial.coe_eval₂RingHom]
          rw [h0, h1, hX, Polynomial.map_C, hmap_eq, hmap_eq]
          have hins1 : insY2 (MvPolynomial.X 1) = MvPolynomial.X 1 := by
            change (MvPolynomial.rename (![0, 1, 3] : Fin 3 → Fin 4)) (MvPolynomial.X 1) = _
            rw [MvPolynomial.rename_X]; rfl
          rw [hins1, mul_comm (Polynomial.C (MvPolynomial.X 1))]
        -- Map `MvPolynomial (Fin 4) FX →+* Polynomial (FractionRing R3)` (var = `y₂`, base = `K3 := FractionRing R3`):
        let K3 := FractionRing R3
        let inc3 : R3 →+* K3 := algebraMap R3 K3
        let toY2 : MvPolynomial (Fin 4) FX →+* Polynomial K3 :=
          MvPolynomial.eval₂Hom (Polynomial.C.comp (inc3.comp MvPolynomial.C))
            ![Polynomial.C (inc3 (MvPolynomial.X 0)),
              Polynomial.C (inc3 (MvPolynomial.X 1)),
              Polynomial.X,
              Polynomial.C (inc3 (MvPolynomial.X 2))]
        have htoY2_inj : Function.Injective toY2 := by
          let inv4 : MvPolynomial (Fin 4) FX →+* Polynomial R3 :=
            MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
              ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
                Polynomial.X, Polynomial.C (MvPolynomial.X 2)]
          have hcomp : toY2 = (Polynomial.mapRingHom inc3).comp inv4 := by
            apply MvPolynomial.ringHom_ext
            · intro a; simp [toY2, inv4]
            · intro j; fin_cases j <;> simp [toY2, inv4]
          have hinv4_inj : Function.Injective inv4 := by
            let back : Polynomial R3 →+* MvPolynomial (Fin 4) FX :=
              Polynomial.eval₂RingHom insY2 (MvPolynomial.X 2)
            have hli : back.comp inv4 = RingHom.id _ := by
              apply MvPolynomial.ringHom_ext
              · intro a
                simp [back, inv4, insY2, R3, Polynomial.coe_eval₂RingHom]
              · intro j; fin_cases j <;>
                  simp [back, inv4, insY2, R3, Polynomial.coe_eval₂RingHom]
            exact Function.LeftInverse.injective (fun x => by
              simpa using DFunLike.congr_fun hli x)
          rw [hcomp]
          exact (Polynomial.map_injective inc3 (IsFractionRing.injective R3 K3)).comp hinv4_inj
        have htoY2_ins : toY2.comp insY2 = Polynomial.C.comp inc3 := by
          apply MvPolynomial.ringHom_ext
          · intro a
            simp [toY2, insY2, R3]
          · intro j; fin_cases j <;>
              simp [toY2, insY2, R3]
        -- `gK3 := (eJet G).map inc3` is irreducible in `Polynomial K3`!
        let g3 : Polynomial R3 := eJet G
        have hg3_irr : Irreducible g3 := (MulEquiv.irreducible_iff eJet).mpr hprime.irreducible
        have hg3_deg : g3.natDegree = m := by
          have hins_inj : Function.Injective insY2 :=
            MvPolynomial.rename_injective _ (by
              intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
          dsimp only [m]; rw [hg_eq, Polynomial.natDegree_map_eq_of_injective hins_inj]
        have hg3_prim : g3.IsPrimitive := hg3_irr.isPrimitive (by rw [hg3_deg]; omega)
        let gK3 : Polynomial K3 := g3.map inc3
        have hgK3_irr : Irreducible gK3 :=
          hg3_prim.irreducible_iff_irreducible_map_fraction_map.mp hg3_irr
        have hgK3_deg : gK3.natDegree = m := by
          rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R3 K3), hg3_deg]
        -- Show `gY2 := gPoly.map toY2 = gK3.map Polynomial.C` is irreducible & primitive in `Polynomial (Polynomial K3)`!
        let gY2 : Polynomial (Polynomial K3) := gPoly.map toY2
        have hgY2_eq : gY2 = gK3.map Polynomial.C := by
          dsimp only [gY2, gK3]
          rw [hg_eq, Polynomial.map_map, Polynomial.map_map, htoY2_ins]
        have hgY2_irr : Irreducible gY2 := by
          -- Swap variables of `Polynomial (Polynomial K3)`:
          let swap : Polynomial (Polynomial K3) →+* Polynomial (Polynomial K3) :=
            Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)
          have hswap_inv : swap.comp swap = RingHom.id _ := by
            apply Polynomial.ringHom_ext'
            · apply Polynomial.ringHom_ext'
              · apply RingHom.ext; intro a; simp [swap, Polynomial.coe_eval₂RingHom]
              · simp [swap, Polynomial.coe_eval₂RingHom]
            · simp [swap, Polynomial.coe_eval₂RingHom]
          let eSwap : Polynomial (Polynomial K3) ≃+* Polynomial (Polynomial K3) :=
            { toFun := swap
              invFun := swap
              left_inv := RingHom.congr_fun hswap_inv
              right_inv := RingHom.congr_fun hswap_inv
              map_mul' := swap.map_mul
              map_add' := swap.map_add }
          have hswap_g : eSwap gY2 = Polynomial.C gK3 := by
            rw [hgY2_eq]
            change swap (gK3.map Polynomial.C) = Polynomial.C gK3
            induction gK3 using Polynomial.induction_on' with
            | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
            | monomial k a =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
                Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow]
              simp [swap]
          rw [← MulEquiv.irreducible_iff eSwap, hswap_g]
          refine ⟨fun hu => hgK3_irr.not_isUnit (Polynomial.isUnit_C.mp hu), fun A B hAB => ?_⟩
          have hAne : A ≠ 0 := fun h0 => hgK3_irr.ne_zero (by
            have : Polynomial.C gK3 = 0 := by rw [hAB, h0, zero_mul]
            exact Polynomial.C_eq_zero.mp this)
          have hBne : B ≠ 0 := fun h0 => hgK3_irr.ne_zero (by
            have : Polynomial.C gK3 = 0 := by rw [hAB, h0, mul_zero]
            exact Polynomial.C_eq_zero.mp this)
          have hdeg0 := congrArg Polynomial.natDegree hAB
          rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hAne hBne] at hdeg0
          have hAeq : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
          have hBeq : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
          rw [hAeq, hBeq, ← map_mul] at hAB
          rcases hgK3_irr.isUnit_or_isUnit (Polynomial.C_injective hAB) with hu | hu
          · exact Or.inl (hAeq ▸ hu.map Polynomial.C)
          · exact Or.inr (hBeq ▸ hu.map Polynomial.C)
        have hgY2_prim : gY2.IsPrimitive := hgY2_irr.isPrimitive (by
          rw [hgY2_eq, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hgK3_deg]; omega)
        -- Map `Polynomial (Polynomial K3)` to `Polynomial (FractionRing (Polynomial K3))`:
        let K4 := FractionRing (Polynomial K3)
        let inc4 : Polynomial K3 →+* K4 := algebraMap (Polynomial K3) K4
        have hgK4_irr : Irreducible (gY2.map inc4) :=
          hgY2_prim.irreducible_iff_irreducible_map_fraction_map.mp hgY2_irr
        -- Show `¬ (gY2.map inc4 ∣ (g'Poly.map toY2).map inc4)` by extracting `y₂`-coeff 1!
        have hcop : IsCoprime (gY2.map inc4) ((g'Poly.map toY2).map inc4) := by
          apply hgK4_irr.coprime_iff_not_dvd.mpr
          intro hdvd
          obtain ⟨q, hq⟩ := hgY2_prim.dvd_of_fraction_map_dvd_fraction_map hdvd
          -- Extract coefficient of `y₂^1` from each `z₀`-coefficient of `g'Poly.map toY2 = gY2 * q`:
          let q1 : Polynomial K3 := ∑ k ∈ q.support, Polynomial.monomial k ((q.coeff k).coeff 1)
          have hprod1 (k : ℕ) : ((gY2 * q).coeff k).coeff 1 = (gK3 * q1).coeff k := by
            rw [Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
            apply Finset.sum_congr rfl; intro uv _
            rw [hgY2_eq, Polynomial.coeff_map, Polynomial.coeff_C_mul]
            congr 1
            dsimp only [q1]
            rw [Polynomial.finsetSum_coeff]
            by_cases hmem : uv.2 ∈ q.support
            · rw [Finset.sum_eq_single uv.2]
              · simp
              · intro j _ hne; exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hne)
              · intro hn; exact (hn hmem).elim
            · rw [Polynomial.notMem_support_iff.mp hmem, Polynomial.coeff_zero]
              symm; apply Finset.sum_eq_zero; intro j hj
              exact Polynomial.coeff_monomial_of_ne _ (fun h => hmem (h ▸ hj))
          have hg'1 (k : ℕ) : (((g'Poly.map toY2).coeff k).coeff 1) =
              ((2 : K3) • (toR3 (G.coeff 1)).map inc3).coeff k := by
            have hmap_toY2 (P : Equation) : (eqToR4 P).map toY2 = ((toR3 P).map inc3).map Polynomial.C := by
              rw [← hmap_eq P, Polynomial.map_map, Polynomial.map_map, htoY2_ins]
            dsimp only [g'Poly, g1]
            simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hmap_toY2]
            have hX1 : toY2 (MvPolynomial.X 1) = Polynomial.C (inc3 (MvPolynomial.X 1)) := by simp [toY2]
            have hX1sq : toY2 (MvPolynomial.X 1 ^ 2) = Polynomial.C (inc3 (MvPolynomial.X 1) ^ 2) := by
              simp [toY2]
            have hX2 : toY2 (MvPolynomial.X 2) = Polynomial.X := by simp [toY2]
            have htwo : toY2 (2 : MvPolynomial (Fin 4) FX) = Polynomial.C (2 : K3) := by
              rw [map_ofNat, Polynomial.C_ofNat]
            rw [hX1, hX1sq, hX2, htwo]
            simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul,
              Polynomial.coeff_map, ← Polynomial.C_mul, Polynomial.coeff_C,
              show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add, Polynomial.coeff_mul_X,
              Polynomial.coeff_C_zero, Polynomial.coeff_smul, smul_eq_mul]
          have hgK3_dvd : gK3 ∣ (2 : K3) • (toR3 (G.coeff 1)).map inc3 := by
            refine ⟨q1, ?_⟩
            apply Polynomial.ext; intro k
            rw [← hg'1 k, hq, hprod1 k]
          have h2_ne_K3 : (2 : K3) ≠ 0 := by
            have h2_FX : (2 : FX) ≠ 0 := by
              intro h
              have := (CharP.cast_eq_zero_iff FX p 2).mp h
              have := Nat.le_of_dvd (by decide) this; change p ≤ 2 at this; norm_num [p] at this
            have h2_R3 : (2 : R3) ≠ 0 := fun h => h2_FX (by
              have := congrArg (fun f : R3 => f.coeff 0) h; simpa using this)
            rw [show (2 : K3) = inc3 (2 : R3) from (map_ofNat inc3 2).symm]
            exact (map_ne_zero_iff inc3 (IsFractionRing.injective R3 K3)).mpr h2_R3
          have hgK3_dvd1 : gK3 ∣ (toR3 (G.coeff 1)).map inc3 := by
            obtain ⟨r, hr⟩ := hgK3_dvd
            refine ⟨(2 : K3)⁻¹ • r, ?_⟩
            have := congrArg ((2 : K3)⁻¹ • ·) hr
            simpa [smul_smul, inv_mul_cancel₀ h2_ne_K3, mul_smul_comm] using this
          obtain ⟨r3, hr3⟩ := hg3_prim.dvd_of_fraction_map_dvd_fraction_map hgK3_dvd1
          -- Pull back via `eJet.symm` to `G ∣ Polynomial.C (G.coeff 1)` in `Jet`!
          have hG_dvd : G ∣ Polynomial.C (G.coeff 1) := by
            refine ⟨eJet.symm r3, eJet.injective ?_⟩
            rw [map_mul, eJet.apply_symm_apply]
            have hC1 : eJet (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1) := by
              change jetToZ0 (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1)
              simp [jetToZ0, Polynomial.coe_eval₂RingHom]
            rw [hC1]
            exact hr3
          have hC1_ne : Polynomial.C (G.coeff 1) ≠ 0 := Polynomial.C_ne_zero.mpr (by
            rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero)
          obtain ⟨u, hu⟩ := hG_dvd
          have hu_ne : u ≠ 0 := fun hz => hC1_ne (by rw [hu, hz, mul_zero])
          have hnd := congrArg Polynomial.natDegree hu
          rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hprime.ne_zero hu_ne, hslope] at hnd
          omega
        -- Now `Polynomial.resultant_ne_zero` on `gY2.map inc4` and `(g'Poly.map toY2).map inc4`:
        have hn := Polynomial.resultant_ne_zero _ _ hcop
        intro hR0
        apply hn
        have hcomp_inj : Function.Injective (inc4.comp toY2) :=
          (IsFractionRing.injective (Polynomial K3) K4).comp htoY2_inj
        have h1 : gY2.map inc4 = gPoly.map (inc4.comp toY2) := by rw [Polynomial.map_map]
        have h2 : (g'Poly.map toY2).map inc4 = g'Poly.map (inc4.comp toY2) := by rw [Polynomial.map_map]
        rw [h1, h2, Polynomial.natDegree_map_eq_of_injective hcomp_inj,
          Polynomial.natDegree_map_eq_of_injective hcomp_inj, Polynomial.resultant_map_map]
        change (inc4.comp toY2) R = 0
        rw [hR0, map_zero]
      -- Step 4: Minimize `degreeOf 3` to eliminate `z₁`!
      let P3 (d3 : ℕ) : Prop := ∃ Q : MvPolynomial (Fin 4) FX,
        Q ≠ 0 ∧ (∀ e ∈ Q.support, e 0 + e 1 + e 2 ≤ 4 * s) ∧ Q.degreeOf 2 ≤ s ∧
        Q.degreeOf 3 = d3 ∧ eval31 G Q = 0
      have hex3 : ∃ d3, P3 d3 := ⟨R.degreeOf 3, R, hR_ne, hR_y012, hR_d2, rfl, hR_vanish⟩
      let d3min := Nat.find hex3
      obtain ⟨Q1, hQ1_ne, hQ1_y012, hQ1_d2, hQ1_d3, hQ1_eval⟩ := Nat.find_spec hex3
      have hd3_le : d3min ≤ 2 * s ^ 2 := (Nat.find_min' hex3 ⟨R, hR_ne, hR_y012, hR_d2, rfl, hR_vanish⟩).trans hR_d3
      have hd3_zero : d3min = 0 := by
        by_contra hpos
        have hd3_pos : 0 < d3min := Nat.pos_of_ne_zero hpos
        let Q1' := MvPolynomial.pderiv 3 Q1
        -- `Q1' ≠ 0` since `1 ≤ Q1.degreeOf 3 = d3min ≤ 2 * s^2 < p`!
        have hQ1'_ne : Q1' ≠ 0 := by
          obtain ⟨e, he, hed3⟩ : ∃ e ∈ Q1.support, e 3 = d3min := by
            have hne : Q1.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ1_ne
            obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup Q1.support hne (fun e => e 3)
            exact ⟨e, he, by dsimp only [d3min]; rw [← hQ1_d3, MvPolynomial.degreeOf_eq_sup]; exact hmax.symm⟩
          intro hz
          have hc := congrArg (fun f : MvPolynomial (Fin 4) FX => f.coeff (e - Finsupp.single 3 1)) hz
          simp only [Q1', MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc
          have hadd : e - Finsupp.single 3 1 + Finsupp.single 3 1 = e := by
            ext j; by_cases hj : j = 3
            · subst hj; simp; omega
            · simp [hj]
          have he3 : (e - Finsupp.single 3 1 : Fin 4 →₀ ℕ) 3 + 1 = d3min := by simp [hed3]; omega
          have hcast : ((e - Finsupp.single 3 1 : Fin 4 →₀ ℕ) 3 : FX) + 1 = (d3min : FX) := by
            calc ((e - Finsupp.single 3 1 : Fin 4 →₀ ℕ) 3 : FX) + 1
                = (((e - Finsupp.single 3 1 : Fin 4 →₀ ℕ) 3 + 1 : ℕ) : FX) := by push_cast; rfl
              _ = (d3min : FX) := congrArg Nat.cast he3
          rw [hadd, hcast] at hc
          have hne_c : (d3min : FX) ≠ 0 := by
            intro h0; have hd := (CharP.cast_eq_zero_iff FX p d3min).mp h0
            have := Nat.le_of_dvd hd3_pos hd; omega
          exact (mul_eq_zero.mp hc).elim (MvPolynomial.mem_support_iff.mp he) hne_c
        have hQ1'_y012 : ∀ e ∈ Q1'.support, e 0 + e 1 + e 2 ≤ 4 * s := by
          intro e he
          have hne : (Q1.coeff (e + Finsupp.single 3 1)) ≠ 0 := by
            intro h0; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
          have hb := hQ1_y012 _ (MvPolynomial.mem_support_iff.mpr hne)
          simpa using hb
        have hQ1'_d2 : Q1'.degreeOf 2 ≤ s := by
          rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
          have hne : (Q1.coeff (e + Finsupp.single 3 1)) ≠ 0 := by
            intro h0; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
          have hb := (le_degreeOf_of_mem_support 2 (MvPolynomial.mem_support_iff.mpr hne)).trans hQ1_d2
          simpa using hb
        have hQ1'_d3 : Q1'.degreeOf 3 < d3min := by
          dsimp only [d3min]; rw [← hQ1_d3]; exact degreeOf_pderiv_lt (by omega)
        have hQ1'_eval : eval31 G Q1' = 0 := by
          have h0 := dZ0_eval31 G Q1
          have h1 := dZ1_eval31 G Q1
          rw [hQ1_eval, (dZ 0).map_zero] at h0
          rw [hQ1_eval, (dZ 1).map_zero] at h1
          have hcomb : dZ 0 (y1Star G) * eval31 G Q1' = 0 := by
            have hlin : dZ 0 (y1Star G) * eval31 G Q1' =
                dZ 0 (y1Star G) * (eval31 G (MvPolynomial.pderiv 1 Q1) * dZ 1 (y1Star G) +
                  eval31 G (MvPolynomial.pderiv 2 Q1) * dZ 1 (y2Star G) + eval31 G Q1') -
                dZ 1 (y1Star G) * (eval31 G (MvPolynomial.pderiv 1 Q1) * dZ 0 (y1Star G) +
                  eval31 G (MvPolynomial.pderiv 2 Q1) * dZ 0 (y2Star G)) -
                eval31 G (MvPolynomial.pderiv 2 Q1) * jacDet G := by
              unfold jacDet; ring
            rw [hlin, ← h0, ← h1, hjac]; ring
          exact (mul_eq_zero.mp hcomb).resolve_left hd0
        exact Nat.find_min hex3 hQ1'_d3 ⟨Q1', hQ1'_ne, hQ1'_y012, hQ1'_d2, rfl, hQ1'_eval⟩
      -- Drop variable `3` (`z₁`) from `Q1` to get `Q2 : MvPolynomial (Fin 3) FX`!
      let drop3 : MvPolynomial (Fin 4) FX →+* MvPolynomial (Fin 3) FX :=
        MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
      let lift3 : MvPolynomial (Fin 3) FX →+* MvPolynomial (Fin 4) FX :=
        (MvPolynomial.rename (![0, 1, 2] : Fin 3 → Fin 4)).toRingHom
      have hQ1_d3_zero : Q1.degreeOf 3 = 0 := hQ1_d3.trans hd3_zero
      have hlift_drop : lift3 (drop3 Q1) = Q1 := by
        conv_rhs => rw [Q1.as_sum]
        conv_lhs => rw [Q1.as_sum, map_sum, map_sum]
        apply Finset.sum_congr rfl; intro e he
        have he3 : e 3 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 he).trans_eq hQ1_d3_zero)
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four,
          he3, pow_zero, mul_one]
        simp [drop3, lift3]
      have heval_lift (P : MvPolynomial (Fin 3) FX) : eval31 G (lift3 P) = evalQ0 G P := by
        have hcomp : (eval31 G).comp lift3 = evalQ0 G := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [eval31, evalQ0, lift3]
          · intro j; fin_cases j <;> simp [eval31, evalQ0, lift3]
        exact DFunLike.congr_fun hcomp P
      let Q2 : MvPolynomial (Fin 3) FX := drop3 Q1
      have hQ2_ne : Q2 ≠ 0 := fun h0 => hQ1_ne (by
        rw [← hlift_drop]; change lift3 Q2 = 0; rw [h0, map_zero])
      have hQ2_eval : evalQ0 G Q2 = 0 := by rw [← heval_lift, hlift_drop]; exact hQ1_eval
      have hlift3_coeff (e : Fin 3 →₀ ℕ) :
          (lift3 Q2).coeff (Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, 0]) = Q2.coeff e := by
        have hmap3 (d : Fin 3 →₀ ℕ) :
            Finsupp.mapDomain (![0, 1, 2] : Fin 3 → Fin 4) d =
              Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2, 0] := by
          have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) := by
            ext k; fin_cases k <;> simp
          conv_lhs => rw [hd]
          simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
          ext j; fin_cases j <;> simp
        conv_lhs => rw [Q2.as_sum, map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single e]
        · change ((MvPolynomial.rename (![0, 1, 2] : Fin 3 → Fin 4))
              (MvPolynomial.monomial e (Q2.coeff e))).coeff _ = Q2.coeff e
          rw [MvPolynomial.rename_monomial, hmap3 e, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro d _ hne
          change ((MvPolynomial.rename (![0, 1, 2] : Fin 3 → Fin 4))
              (MvPolynomial.monomial d (Q2.coeff d))).coeff _ = 0
          rw [MvPolynomial.rename_monomial, hmap3 d, MvPolynomial.coeff_monomial, if_neg]
          intro h; apply hne; ext j
          have := congrArg (fun f : Fin 4 →₀ ℕ => f (j.castSucc)) h
          fin_cases j <;> simpa using this
        · intro hn
          rw [MvPolynomial.notMem_support_iff.mp hn, MvPolynomial.monomial_zero, map_zero,
            MvPolynomial.coeff_zero]; rfl
      have hQ2_tot : Q2.totalDegree ≤ 4 * s := by
        apply Finset.sup_le; intro e he
        have hmem : (Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, 0] : Fin 4 →₀ ℕ) ∈ Q1.support := by
          rw [← hlift_drop, MvPolynomial.mem_support_iff]
          change (lift3 Q2).coeff _ ≠ 0
          rw [hlift3_coeff e]; exact MvPolynomial.mem_support_iff.mp he
        have hb := hQ1_y012 _ hmem
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
        simpa using hb
      have hQ2_d2 : Q2.degreeOf 2 ≤ s := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
        have hmem : (Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, 0] : Fin 4 →₀ ℕ) ∈ Q1.support := by
          rw [← hlift_drop, MvPolynomial.mem_support_iff]
          change (lift3 Q2).coeff _ ≠ 0
          rw [hlift3_coeff e]; exact MvPolynomial.mem_support_iff.mp he
        have hb := (le_degreeOf_of_mem_support 2 hmem).trans hQ1_d2
        simpa using hb
      -- Step 5: Minimize `degreeOf 2` over `{Q : MvPolynomial (Fin 3) FX}`!
      let P2Prop (d2 : ℕ) : Prop := ∃ Q : MvPolynomial (Fin 3) FX,
        Q ≠ 0 ∧ Q.totalDegree ≤ 4 * s ∧ Q.degreeOf 2 = d2 ∧ evalQ0 G Q = 0
      have hex2 : ∃ d2, P2Prop d2 := ⟨Q2.degreeOf 2, Q2, hQ2_ne, hQ2_tot, rfl, hQ2_eval⟩
      let d2min := Nat.find hex2
      obtain ⟨Q0, hQ0_ne, hQ0_tot, hQ0_d2, hQ0_eval⟩ := Nat.find_spec hex2
      have hd2_le : d2min ≤ s := (Nat.find_min' hex2 ⟨Q2, hQ2_ne, hQ2_tot, rfl, hQ2_eval⟩).trans hQ2_d2
      -- Prove `1 ≤ d2min` (if `d2min = 0`, differentiate by `dZ 0` to kill `degreeOf 1`, contradicting injectivity on `FX[y₀]`!):
      have hd2_pos : 1 ≤ d2min := by
        by_contra h0
        have hd2_0 : d2min = 0 := by omega
        -- Minimize `degreeOf 1` among `degreeOf 2 = 0` vanishing polynomials!
        let P1Prop (d1 : ℕ) : Prop := ∃ Q : MvPolynomial (Fin 3) FX,
          Q ≠ 0 ∧ Q.totalDegree ≤ 4 * s ∧ Q.degreeOf 2 = 0 ∧ Q.degreeOf 1 = d1 ∧ evalQ0 G Q = 0
        have hex1 : ∃ d1, P1Prop d1 := ⟨Q0.degreeOf 1, Q0, hQ0_ne, hQ0_tot, hQ0_d2.trans hd2_0, rfl, hQ0_eval⟩
        let d1min := Nat.find hex1
        obtain ⟨W, hW_ne, hW_tot, hW_d2, hW_d1, hW_eval⟩ := Nat.find_spec hex1
        have hd1_le : d1min ≤ 4 * s := by
          dsimp only [d1min]; rw [← hW_d1]
          exact (MvPolynomial.degreeOf_le_totalDegree W 1).trans hW_tot
        by_cases hd1_0 : d1min = 0
        · -- `W` depends only on `y₀` (`X 0`), so `evalQ0 G W = 0` contradicts injectivity of `FX[y₀] ↪ K0`!
          let toY0 : MvPolynomial (Fin 3) FX →+* Polynomial FX :=
            MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0]
          have hev : evalQ0 G W = algebraMap Equation K0 ((toY0 W).map MvPolynomial.C) := by
            conv_lhs => rw [W.as_sum, map_sum]
            conv_rhs => rw [W.as_sum, map_sum, Polynomial.map_sum, map_sum]
            apply Finset.sum_congr rfl; intro e he
            have he1 : e 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 he).trans_eq (hW_d1.trans hd1_0))
            have he2 : e 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 he).trans_eq hW_d2)
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
              Fin.prod_univ_three, he1, he2, pow_zero, pow_zero, mul_one, mul_one]
            simp [evalQ0, toY0]
          rw [hev] at hW_eval
          have hmap0 : (toY0 W).map (MvPolynomial.C : FX →+* Seeds) = 0 :=
            IsFractionRing.injective Equation K0 (hW_eval.trans (map_zero _).symm)
          have htoY0_0 : toY0 W = 0 :=
            Polynomial.map_eq_zero_iff (MvPolynomial.C_injective (σ := Fin 2) (R := FX)) |>.mp hmap0
          apply hW_ne; apply MvPolynomial.ext; intro e
          rw [MvPolynomial.coeff_zero]
          by_contra hnz
          have he : e ∈ W.support := MvPolynomial.mem_support_iff.mpr hnz
          have he1 : e 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 he).trans_eq (hW_d1.trans hd1_0))
          have he2 : e 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 he).trans_eq hW_d2)
          have hc : (toY0 W).coeff (e 0) = W.coeff e := by
            conv_lhs => rw [W.as_sum, map_sum, Polynomial.finsetSum_coeff]
            rw [Finset.sum_eq_single e]
            · rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
                Fin.prod_univ_three, he1, he2, pow_zero, pow_zero, mul_one, mul_one]
              simp [toY0]
            · intro d hd hne
              have hd1 : d 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans_eq (hW_d1.trans hd1_0))
              have hd2 : d 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hd).trans_eq hW_d2)
              have hne0 : d 0 ≠ e 0 := by
                intro h0; apply hne; ext j; fin_cases j <;> simp [h0, hd1, hd2, he1, he2]
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
                Fin.prod_univ_three, hd1, hd2, pow_zero, pow_zero, mul_one, mul_one]
              simp [toY0, Polynomial.coeff_C_mul_X_pow, Ne.symm hne0]
            · intro hn; exact (hn he).elim
          rw [htoY0_0, Polynomial.coeff_zero] at hc
          exact hnz hc.symm
        · -- `1 ≤ d1min ≤ 4 * s < p`: `pderiv 1 W` contradicts minimality of `d1min`!
          have hd1_pos : 0 < d1min := Nat.pos_of_ne_zero hd1_0
          have h4s_p : 4 * s < p := by
            have hs_ge1 : 1 ≤ s := by
              by_contra h; have hs0 : s = 0 := by omega
              omega
            nlinarith
          let W' := MvPolynomial.pderiv 1 W
          have hW'_ne : W' ≠ 0 := by
            obtain ⟨e, he, hed1⟩ : ∃ e ∈ W.support, e 1 = d1min := by
              have hne : W.support.Nonempty := MvPolynomial.support_nonempty.mpr hW_ne
              obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup W.support hne (fun e => e 1)
              exact ⟨e, he, by dsimp only [d1min]; rw [← hW_d1, MvPolynomial.degreeOf_eq_sup]; exact hmax.symm⟩
            intro hz
            have hc := congrArg (fun f : MvPolynomial (Fin 3) FX => f.coeff (e - Finsupp.single 1 1)) hz
            simp only [W', MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc
            have hadd : e - Finsupp.single 1 1 + Finsupp.single 1 1 = e := by
              ext j; by_cases hj : j = 1
              · subst hj; simp; omega
              · simp [hj]
            have he1 : (e - Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1 + 1 = d1min := by simp [hed1]; omega
            have hcast : ((e - Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1 : FX) + 1 = (d1min : FX) := by
              calc ((e - Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1 : FX) + 1
                  = (((e - Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1 + 1 : ℕ) : FX) := by push_cast; rfl
                _ = (d1min : FX) := congrArg Nat.cast he1
            rw [hadd, hcast] at hc
            have hne_c : (d1min : FX) ≠ 0 := by
              intro h0; have hd := (CharP.cast_eq_zero_iff FX p d1min).mp h0
              have := Nat.le_of_dvd hd1_pos hd; omega
            exact (mul_eq_zero.mp hc).elim (MvPolynomial.mem_support_iff.mp he) hne_c
          have hW'_tot : W'.totalDegree ≤ 4 * s := by
            apply Finset.sup_le; intro e he
            have hne : W.coeff (e + Finsupp.single 1 1) ≠ 0 := by
              intro h0; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
            have hb := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hW_tot
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hb ⊢
            simp at hb; omega
          have hW'_d2 : W'.degreeOf 2 = 0 := by
            rw [degreeOf_eq_zero_iff_support]; intro e he
            have hne : W.coeff (e + Finsupp.single 1 1) ≠ 0 := by
              intro h0; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
            have hb := (le_degreeOf_of_mem_support 2 (MvPolynomial.mem_support_iff.mpr hne)).trans_eq hW_d2
            simpa using hb
          have hW'_d1 : W'.degreeOf 1 < d1min := by
            dsimp only [d1min]; rw [← hW_d1]; exact degreeOf_pderiv_lt (by omega)
          have hW'_eval : evalQ0 G W' = 0 := by
            have h0 := dZ0_eval31 G (lift3 W)
            rw [heval_lift, hW_eval, (dZ 0).map_zero] at h0
            have hpd_lift (j : Fin 3) (P : MvPolynomial (Fin 3) FX) :
                MvPolynomial.pderiv (j.castSucc) (lift3 P) = lift3 (MvPolynomial.pderiv j P) := by
              induction P using MvPolynomial.induction_on with
              | C a => simp [lift3]
              | add p q hp hq => simp only [map_add, hp, hq]
              | mul_X p k ih =>
                have hx : lift3 (MvPolynomial.X k) = MvPolynomial.X (k.castSucc) := by
                  change (MvPolynomial.rename (![0, 1, 2] : Fin 3 → Fin 4)) (MvPolynomial.X k) = _
                  rw [MvPolynomial.rename_X]; fin_cases k <;> rfl
                rw [map_mul, hx, (MvPolynomial.pderiv j.castSucc).leibniz,
                  (MvPolynomial.pderiv j).leibniz,
                  smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ih,
                  MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, map_add, map_mul, map_mul, hx]
                fin_cases j <;> fin_cases k <;> simp
            have hp1 : MvPolynomial.pderiv (1 : Fin 4) (lift3 W) = lift3 W' := hpd_lift 1 W
            have hp2 : MvPolynomial.pderiv (2 : Fin 4) (lift3 W) = 0 := by
              rw [show (2 : Fin 4) = Fin.castSucc (2 : Fin 3) from rfl, hpd_lift 2 W,
                MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero hW_d2, map_zero]
            rw [hp1, hp2, heval_lift, map_zero, zero_mul, add_zero] at h0
            exact (mul_eq_zero.mp h0.symm).resolve_right hd0
          exact Nat.find_min hex1 hW'_d1 ⟨W', hW'_ne, hW'_tot, hW'_d2, rfl, hW'_eval⟩
      -- Finally `evalQ0 G (pderiv 2 Q0) ≠ 0` by minimality of `d2min`!
      have hsep_ne : evalQ0 G (MvPolynomial.pderiv 2 Q0) ≠ 0 := by
        intro hsep0
        let Q0' := MvPolynomial.pderiv 2 Q0
        have hQ0'_ne : Q0' ≠ 0 := by
          obtain ⟨e, he, hed2⟩ : ∃ e ∈ Q0.support, e 2 = d2min := by
            have hne : Q0.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ0_ne
            obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup Q0.support hne (fun e => e 2)
            exact ⟨e, he, by dsimp only [d2min]; rw [← hQ0_d2, MvPolynomial.degreeOf_eq_sup]; exact hmax.symm⟩
          intro hz
          have hc := congrArg (fun f : MvPolynomial (Fin 3) FX => f.coeff (e - Finsupp.single 2 1)) hz
          simp only [Q0', MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc
          have hadd : e - Finsupp.single 2 1 + Finsupp.single 2 1 = e := by
            ext j; by_cases hj : j = 2
            · subst hj; simp; omega
            · simp [hj]
          have he2 : (e - Finsupp.single 2 1 : Fin 3 →₀ ℕ) 2 + 1 = d2min := by simp [hed2]; omega
          have hcast : ((e - Finsupp.single 2 1 : Fin 3 →₀ ℕ) 2 : FX) + 1 = (d2min : FX) := by
            calc ((e - Finsupp.single 2 1 : Fin 3 →₀ ℕ) 2 : FX) + 1
                = (((e - Finsupp.single 2 1 : Fin 3 →₀ ℕ) 2 + 1 : ℕ) : FX) := by push_cast; rfl
              _ = (d2min : FX) := congrArg Nat.cast he2
          rw [hadd, hcast] at hc
          have hne_c : (d2min : FX) ≠ 0 := by
            intro h0; have hd := (CharP.cast_eq_zero_iff FX p d2min).mp h0
            have := Nat.le_of_dvd (by omega) hd; omega
          exact (mul_eq_zero.mp hc).elim (MvPolynomial.mem_support_iff.mp he) hne_c
        have hQ0'_tot : Q0'.totalDegree ≤ 4 * s := by
          apply Finset.sup_le; intro e he
          have hne : Q0.coeff (e + Finsupp.single 2 1) ≠ 0 := by
            intro h0; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
          have hb := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)).trans hQ0_tot
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hb ⊢
          simp at hb; omega
        have hQ0'_d2 : Q0'.degreeOf 2 < d2min := by
          dsimp only [d2min]; rw [← hQ0_d2]; exact degreeOf_pderiv_lt (by omega)
        exact Nat.find_min hex2 hQ0'_d2 ⟨Q0', hQ0'_ne, hQ0'_tot, rfl, hsep0⟩
      exact DegenerateCase.hasCurve Q0 hQ0_ne hQ0_tot (hQ0_d2.symm ▸ hd2_pos)
        (hQ0_d2.symm ▸ hd2_le) hQ0_eval hsep_ne

/-! ### 5. Tight Case B (`DegenerateCaseTight`): Phantom-Constant 1-Seed Reduction -/

/-- Specialize seed variable `z₁ ↦ (c : FX)` in `Seeds = MvPolynomial (Fin 2) FX`,
leaving `z₀ ↦ X 0 : MvPolynomial (Fin 1) FX`. -/
def specSeed (c : ℕ) : Seeds →+* MvPolynomial (Fin 1) FX :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.C (c : FX)]

/-- Specialize seed variable `z₁ ↦ (c : FX)` in `Equation = Polynomial Seeds`. -/
def specEqn (c : ℕ) : Equation →+* Research6966.NonlinearMarkRows.Eqn (Fin 1) FX :=
  Polynomial.mapRingHom (specSeed c)

/-- Specialize variable `3` (`z₁`) to `(c : FX)` in `MvPolynomial (Fin 4) FX`. -/
def evZ1 (c : ℕ) : MvPolynomial (Fin 4) FX →+* MvPolynomial (Fin 3) FX :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.C (c : FX)]

/-- Reorder `Eqn (Fin 1) FX = Polynomial (MvPolynomial (Fin 1) FX)` (outer `y₀`, inner `u`)
into `Polynomial (MvPolynomial (Fin 3) FX)` (outer `u`, inner `y₀, y₁, y₂`). -/
def eq1ToR3 : Research6966.NonlinearMarkRows.Eqn (Fin 1) FX →+* Polynomial (MvPolynomial (Fin 3) FX) :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun _ => Polynomial.X))
    (Polynomial.C (MvPolynomial.X 0))

/-- Specialized 1-seed polynomial `gSpec c G (u; y₀, y₁) = G₀(u, c; y₀) + G₁(u, c; y₀) * y₁`. -/
def gSpec (c : ℕ) (G : Jet) : Polynomial (MvPolynomial (Fin 3) FX) :=
  eq1ToR3 (specEqn c (G.coeff 0)) +
  eq1ToR3 (specEqn c (G.coeff 1)) * Polynomial.C (MvPolynomial.X 1)

/-- Total `x`-derivative of `gSpec c G` along `y₀' = y₁, y₁' = 2*y₂` with constant `u`. -/
def gSpecDeriv (c : ℕ) (G : Jet) : Polynomial (MvPolynomial (Fin 3) FX) :=
  eq1ToR3 (specEqn c (eqDX (G.coeff 0))) +
  eq1ToR3 (specEqn c (eqDX (G.coeff 1) + eqDY0 (G.coeff 0))) * Polynomial.C (MvPolynomial.X 1) +
  eq1ToR3 (specEqn c (eqDY0 (G.coeff 1))) * Polynomial.C (MvPolynomial.X 1 ^ 2) +
  Polynomial.C (2 : MvPolynomial (Fin 3) FX) *
    eq1ToR3 (specEqn c (G.coeff 1)) * Polynomial.C (MvPolynomial.X 2)

private theorem map_evZ1_eqToR4 (c : ℕ) (P : Equation) :
    (eqToR4 P).map (evZ1 c) = eq1ToR3 (specEqn c P) := by
  have hcomp : (Polynomial.mapRingHom (evZ1 c)).comp eqToR4 = eq1ToR3.comp (specEqn c) := by
    apply Polynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro a; simp [eqToR4, evZ1, eq1ToR3, specEqn, specSeed, Polynomial.coe_eval₂RingHom]
      · intro j; fin_cases j <;>
          simp [eqToR4, evZ1, eq1ToR3, specEqn, specSeed, Polynomial.coe_eval₂RingHom]
    · simp [eqToR4, evZ1, eq1ToR3, specEqn, specSeed, Polynomial.coe_eval₂RingHom]
  exact RingHom.congr_fun hcomp P

/-- Tight 4-way degenerate classification when `jacDet G = 0`, replacing the cubic `(4s)^3`
generic curve bound with a phantom-constant 1-seed ODE specialization `gSpec c G`. -/
inductive DegenerateCaseTight (G : Jet) (s : ℕ) : Prop
  | zeroSeeds :
      (∀ k, ((G.coeff 0).coeff k).totalDegree = 0) →
      (∀ k, ((G.coeff 1).coeff k).totalDegree = 0) →
      DegenerateCaseTight G s
  | oneSeed (j : Fin 2) :
      (∀ k, ((G.coeff 0).coeff k).degreeOf (1 - j) = 0) →
      (∀ k, ((G.coeff 1).coeff k).degreeOf (1 - j) = 0) →
      DegenerateCaseTight G s
  | tinyCurve (Q₀ : MvPolynomial (Fin 3) FX) :
      Q₀ ≠ 0 →
      Q₀.totalDegree ≤ 2 →
      1 ≤ Q₀.degreeOf 2 →
      Q₀.degreeOf 2 ≤ 1 →
      evalQ0 G Q₀ = 0 →
      evalQ0 G (MvPolynomial.pderiv 2 Q₀) ≠ 0 →
      DegenerateCaseTight G s
  | phantomOneSeed (c m n : ℕ) (U₀ : Polynomial FX) :
      1 ≤ m → m ≤ s → 1 ≤ n → n ≤ s →
      (gSpec c G).natDegree = m →
      (gSpecDeriv c G).natDegree = n →
      (Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n).totalDegree ≤ 4 * s →
      (Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n).degreeOf 2 ≤ s →
      evalQ0 G (Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n) = 0 →
      (gSpec c G).leadingCoeff.totalDegree ≤ 2 →
      (gSpec c G).leadingCoeff.degreeOf 2 = 0 →
      evalQ0 G (gSpec c G).leadingCoeff ≠ 0 →
      (gSpecDeriv c G).leadingCoeff.totalDegree ≤ 2 →
      (gSpecDeriv c G).leadingCoeff.degreeOf 2 ≤ 1 →
      evalQ0 G (gSpecDeriv c G).leadingCoeff ≠ 0 →
      (Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)).totalDegree ≤ 4 * s - 2 →
      (Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)).degreeOf 2 = 0 →
      evalQ0 G (Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)) ≠ 0 →
      U₀ ≠ 0 →
      U₀.natDegree ≤ 3 * s →
      (∃ a b : Polynomial (MvPolynomial (Fin 3) FX),
        a * eq1ToR3 (specEqn c (G.coeff 0)) + b * eq1ToR3 (specEqn c (G.coeff 1)) =
          Polynomial.C (U₀.eval₂ MvPolynomial.C (MvPolynomial.X 0))) →
      DegenerateCaseTight G s

/-- No nonzero polynomial in `(y₀, y₁)` (independent of `y₂`, total degree `< p`) can vanish
under `evalQ0 G` when `dZ 0 (y1Star G) ≠ 0`. -/
private theorem evalQ0_ne_zero_of_degreeOf2_eq_zero {G : Jet} (hd0 : dZ 0 (y1Star G) ≠ 0)
    {W : MvPolynomial (Fin 3) FX} (hW_ne : W ≠ 0) (hW_d2 : W.degreeOf 2 = 0)
    (hW_tot : W.totalDegree < p) : evalQ0 G W ≠ 0 := by
  classical
  have : CharP FX p := charP_FX
  let P1Prop (d1 : ℕ) : Prop := ∃ Q : MvPolynomial (Fin 3) FX,
    Q ≠ 0 ∧ Q.totalDegree < p ∧ Q.degreeOf 2 = 0 ∧ Q.degreeOf 1 = d1 ∧ evalQ0 G Q = 0
  intro hW_eval
  have hex1 : ∃ d1, P1Prop d1 := ⟨W.degreeOf 1, W, hW_ne, hW_tot, hW_d2, rfl, hW_eval⟩
  let d1min := Nat.find hex1
  obtain ⟨Q, hQ_ne, hQ_tot, hQ_d2, hQ_d1, hQ_eval⟩ := Nat.find_spec hex1
  have hd1_lt : d1min < p := by
    dsimp only [d1min]; rw [← hQ_d1]
    exact (MvPolynomial.degreeOf_le_totalDegree Q 1).trans_lt hQ_tot
  by_cases hd1_0 : d1min = 0
  · let toY0 : MvPolynomial (Fin 3) FX →+* Polynomial FX :=
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0]
    have hev : evalQ0 G Q = algebraMap Equation K0 ((toY0 Q).map MvPolynomial.C) := by
      conv_lhs => rw [Q.as_sum, map_sum]
      conv_rhs => rw [Q.as_sum, map_sum, Polynomial.map_sum, map_sum]
      apply Finset.sum_congr rfl; intro e he
      have he1 : e 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 he).trans_eq (hQ_d1.trans hd1_0))
      have he2 : e 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 he).trans_eq hQ_d2)
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
        Fin.prod_univ_three, he1, he2, pow_zero, pow_zero, mul_one, mul_one]
      simp [evalQ0, toY0]
    rw [hev] at hQ_eval
    have hmap0 : (toY0 Q).map (MvPolynomial.C : FX →+* Seeds) = 0 :=
      IsFractionRing.injective Equation K0 (hQ_eval.trans (map_zero _).symm)
    have htoY0_0 : toY0 Q = 0 :=
      Polynomial.map_eq_zero_iff (MvPolynomial.C_injective (σ := Fin 2) (R := FX)) |>.mp hmap0
    apply hQ_ne; apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_zero]
    by_contra hnz
    have he : e ∈ Q.support := MvPolynomial.mem_support_iff.mpr hnz
    have he1 : e 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 he).trans_eq (hQ_d1.trans hd1_0))
    have he2 : e 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 he).trans_eq hQ_d2)
    have hc : (toY0 Q).coeff (e 0) = Q.coeff e := by
      conv_lhs => rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single e]
      · rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
          Fin.prod_univ_three, he1, he2, pow_zero, pow_zero, mul_one, mul_one]
        simp [toY0]
      · intro d hd hne
        have hd1 : d 1 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans_eq (hQ_d1.trans hd1_0))
        have hd2 : d 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hd).trans_eq hQ_d2)
        have hne0 : d 0 ≠ e 0 := by
          intro h0; apply hne; ext j; fin_cases j <;> simp [h0, hd1, hd2, he1, he2]
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
          Fin.prod_univ_three, hd1, hd2, pow_zero, pow_zero, mul_one, mul_one]
        simp [toY0, Polynomial.coeff_C_mul_X_pow, Ne.symm hne0]
      · intro hn; exact (hn he).elim
    rw [htoY0_0, Polynomial.coeff_zero] at hc
    exact hnz hc.symm
  · have hd1_pos : 0 < d1min := Nat.pos_of_ne_zero hd1_0
    let Q' := MvPolynomial.pderiv 1 Q
    have hQ'_ne : Q' ≠ 0 := by
      obtain ⟨e, he, hed1⟩ : ∃ e ∈ Q.support, e 1 = d1min := by
        have hne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ_ne
        obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup Q.support hne (fun e => e 1)
        exact ⟨e, he, by dsimp only [d1min]; rw [← hQ_d1, MvPolynomial.degreeOf_eq_sup]; exact hmax.symm⟩
      intro hz
      have hc := congrArg (fun f : MvPolynomial (Fin 3) FX => f.coeff (e - Finsupp.single 1 1)) hz
      simp only [Q', MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc
      have hadd : e - Finsupp.single 1 1 + Finsupp.single 1 1 = e := by
        ext j; by_cases hj : j = 1
        · subst hj; simp; omega
        · simp [hj]
      have he1 : (e - Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1 + 1 = d1min := by simp [hed1]; omega
      have hcast : ((e - Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1 : FX) + 1 = (d1min : FX) := by
        calc ((e - Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1 : FX) + 1
            = (((e - Finsupp.single 1 1 : Fin 3 →₀ ℕ) 1 + 1 : ℕ) : FX) := by push_cast; rfl
          _ = (d1min : FX) := congrArg Nat.cast he1
      rw [hadd, hcast] at hc
      have hne_c : (d1min : FX) ≠ 0 := by
        intro h0; have hd := (CharP.cast_eq_zero_iff FX p d1min).mp h0
        have := Nat.le_of_dvd hd1_pos hd; omega
      exact (mul_eq_zero.mp hc).elim (MvPolynomial.mem_support_iff.mp he) hne_c
    have hQ'_tot : Q'.totalDegree < p := by
      have hle : Q'.totalDegree ≤ Q.totalDegree := by
        apply Finset.sup_le; intro e he
        have hne : Q.coeff (e + Finsupp.single 1 1) ≠ 0 := by
          intro h0; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
        have hb := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hb ⊢
        simp at hb; omega
      exact hle.trans_lt hQ_tot
    have hQ'_d2 : Q'.degreeOf 2 = 0 := by
      rw [degreeOf_eq_zero_iff_support]; intro e he
      have hne : Q.coeff (e + Finsupp.single 1 1) ≠ 0 := by
        intro h0; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
      have hb := (le_degreeOf_of_mem_support 2 (MvPolynomial.mem_support_iff.mpr hne)).trans_eq hQ_d2
      simpa using hb
    have hQ'_d1 : Q'.degreeOf 1 < d1min := by
      dsimp only [d1min]; rw [← hQ_d1]; exact degreeOf_pderiv_lt (by omega)
    have hQ'_eval : evalQ0 G Q' = 0 := by
      let lift3 : MvPolynomial (Fin 3) FX →+* MvPolynomial (Fin 4) FX :=
        (MvPolynomial.rename (![0, 1, 2] : Fin 3 → Fin 4)).toRingHom
      have heval_lift (P : MvPolynomial (Fin 3) FX) : eval31 G (lift3 P) = evalQ0 G P := by
        have hcomp : (eval31 G).comp lift3 = evalQ0 G := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [eval31, evalQ0, lift3]
          · intro j; fin_cases j <;> simp [eval31, evalQ0, lift3]
        exact DFunLike.congr_fun hcomp P
      have h0 := dZ0_eval31 G (lift3 Q)
      rw [heval_lift, hQ_eval, (dZ 0).map_zero] at h0
      have hpd_lift (j : Fin 3) (P : MvPolynomial (Fin 3) FX) :
          MvPolynomial.pderiv (j.castSucc) (lift3 P) = lift3 (MvPolynomial.pderiv j P) := by
        induction P using MvPolynomial.induction_on with
        | C a => simp [lift3]
        | add a b ha hb => simp only [map_add, ha, hb]
        | mul_X a k ih =>
          have hx : lift3 (MvPolynomial.X k) = MvPolynomial.X (k.castSucc) := by
            change (MvPolynomial.rename (![0, 1, 2] : Fin 3 → Fin 4)) (MvPolynomial.X k) = _
            rw [MvPolynomial.rename_X]; fin_cases k <;> rfl
          rw [map_mul, hx, (MvPolynomial.pderiv j.castSucc).leibniz, (MvPolynomial.pderiv j).leibniz,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ih,
            MvPolynomial.pderiv_X, MvPolynomial.pderiv_X, map_add, map_mul, map_mul, hx]
          fin_cases j <;> fin_cases k <;> simp
      have hp1 : MvPolynomial.pderiv (1 : Fin 4) (lift3 Q) = lift3 Q' := hpd_lift 1 Q
      have hp2 : MvPolynomial.pderiv (2 : Fin 4) (lift3 Q) = 0 := by
        rw [show (2 : Fin 4) = Fin.castSucc (2 : Fin 3) from rfl, hpd_lift 2 Q,
          MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero hQ_d2, map_zero]
      rw [hp1, hp2, heval_lift, map_zero, zero_mul, add_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_right hd0
    exact Nat.find_min hex1 hQ'_d1 ⟨Q', hQ'_ne, hQ'_tot, hQ'_d2, rfl, hQ'_eval⟩

/-- When `jacDet G = 0` and `dZ 0 (y1Star G) ≠ 0`, any `P ∈ FX[y₀, y₁, y₂, z₁]` with
`P.degreeOf 3 < p` and `eval31 G P = 0` vanishes under `evalQ0 G (evZ1 c P)` for EVERY `c : ℕ`! -/
private theorem evalQ0_evZ1_eq_zero {G : Jet} (hjac : jacDet G = 0) (hd0 : dZ 0 (y1Star G) ≠ 0)
    (P : MvPolynomial (Fin 4) FX) (hdeg : P.degreeOf 3 < p) (heval : eval31 G P = 0) (c : ℕ) :
    evalQ0 G (evZ1 c P) = 0 := by
  classical
  have : CharP FX p := charP_FX
  have hpderiv_eval : ∀ Q : MvPolynomial (Fin 4) FX, eval31 G Q = 0 →
      eval31 G (MvPolynomial.pderiv 3 Q) = 0 := by
    intro Q hQ
    have h0 := dZ0_eval31 G Q
    have h1 := dZ1_eval31 G Q
    rw [hQ, (dZ 0).map_zero] at h0
    rw [hQ, (dZ 1).map_zero] at h1
    have hcomb : dZ 0 (y1Star G) * eval31 G (MvPolynomial.pderiv 3 Q) = 0 := by
      have hlin : dZ 0 (y1Star G) * eval31 G (MvPolynomial.pderiv 3 Q) =
          dZ 0 (y1Star G) * (eval31 G (MvPolynomial.pderiv 1 Q) * dZ 1 (y1Star G) +
            eval31 G (MvPolynomial.pderiv 2 Q) * dZ 1 (y2Star G) +
            eval31 G (MvPolynomial.pderiv 3 Q)) -
          dZ 1 (y1Star G) * (eval31 G (MvPolynomial.pderiv 1 Q) * dZ 0 (y1Star G) +
            eval31 G (MvPolynomial.pderiv 2 Q) * dZ 0 (y2Star G)) -
          eval31 G (MvPolynomial.pderiv 2 Q) * jacDet G := by
        unfold jacDet; ring
      rw [hlin, ← h0, ← h1, hjac]; ring
    exact (mul_eq_zero.mp hcomb).resolve_left hd0
  have hpderiv_iter : ∀ k (Q : MvPolynomial (Fin 4) FX), eval31 G Q = 0 →
      eval31 G ((MvPolynomial.pderiv 3)^[k] Q) = 0 := by
    intro k
    induction k with
    | zero => intro Q hQ; exact hQ
    | succ k ih =>
      intro Q hQ
      rw [Function.iterate_succ_apply']
      exact hpderiv_eval _ (ih Q hQ)
  have hiter_coeff : ∀ (k : ℕ) (Q : MvPolynomial (Fin 4) FX) (e : Fin 4 →₀ ℕ),
      ((MvPolynomial.pderiv 3)^[k] Q).coeff e =
        Q.coeff (e + Finsupp.single 3 k) * ((Nat.descFactorial (e 3 + k) k : ℕ) : FX) := by
    intro k
    induction k with
    | zero => intro Q e; simp
    | succ k ih =>
      intro Q e
      rw [Function.iterate_succ_apply', MvPolynomial.coeff_pderiv, ih]
      have hadd : e + Finsupp.single (3 : Fin 4) 1 + Finsupp.single 3 k =
          e + Finsupp.single 3 (k + 1) := by
        ext j; by_cases hj : j = 3 <;> simp [hj]; omega
      have hval : (e + Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) 3 = e 3 + 1 := by simp
      rw [hadd, hval, mul_assoc]
      congr 1
      have hdf : Nat.descFactorial (e 3 + (k + 1)) (k + 1) =
          Nat.descFactorial (e 3 + 1 + k) k * (e 3 + 1) := by
        rw [show e 3 + (k + 1) = (e 3 + 1) + k by omega,
          show e 3 + 1 + k = (e 3 + 1) + k by omega]
        rw [Nat.descFactorial_succ]
        have hsub : (e 3 + 1) + k - k = e 3 + 1 := by omega
        rw [hsub, Nat.mul_comm]
      rw [hdf]
      push_cast; ring
  let lift3 : MvPolynomial (Fin 3) FX →+* MvPolynomial (Fin 4) FX :=
    (MvPolynomial.rename (![0, 1, 2] : Fin 3 → Fin 4)).toRingHom
  have heval_lift (Q : MvPolynomial (Fin 3) FX) : eval31 G (lift3 Q) = evalQ0 G Q := by
    have hcomp : (eval31 G).comp lift3 = evalQ0 G := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [eval31, evalQ0, lift3]
      · intro j; fin_cases j <;> simp [eval31, evalQ0, lift3]
    exact DFunLike.congr_fun hcomp Q
  have hevZ1_lift (Q : MvPolynomial (Fin 3) FX) : evZ1 c (lift3 Q) = Q := by
    have hcomp : (evZ1 c).comp lift3 = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [evZ1, lift3]
      · intro j; fin_cases j <;> simp [evZ1, lift3]
    exact DFunLike.congr_fun hcomp Q
  -- Strong induction on `d := P.degreeOf 3`
  suffices hmain : ∀ d : ℕ, d < p → ∀ Q : MvPolynomial (Fin 4) FX,
      Q.degreeOf 3 ≤ d → eval31 G Q = 0 → evalQ0 G (evZ1 c Q) = 0 from
    hmain (P.degreeOf 3) hdeg P le_rfl heval
  intro d
  induction d with
  | zero =>
    intro _ Q hQdeg hQeval
    let drop3 : MvPolynomial (Fin 4) FX →+* MvPolynomial (Fin 3) FX :=
      MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
    have hlift_drop : lift3 (drop3 Q) = Q := by
      conv_rhs => rw [Q.as_sum]
      conv_lhs => rw [Q.as_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl; intro e he
      have he3 : e 3 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 he).trans hQdeg)
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four,
        he3, pow_zero, mul_one]
      simp [drop3, lift3]
    rw [← hlift_drop, hevZ1_lift, ← heval_lift, hlift_drop]
    exact hQeval
  | succ d ih =>
    intro hd_lt Q hQdeg hQeval
    -- Extract the degree-(d+1) coefficient in `z₁` via `(pderiv 3)^[d+1] Q`:
    let Qtop := (MvPolynomial.pderiv 3)^[d + 1] Q
    have hQtop_eval : eval31 G Qtop = 0 := hpderiv_iter (d + 1) Q hQeval
    have hQtop_d3 : Qtop.degreeOf 3 = 0 := by
      rw [degreeOf_eq_zero_iff_support]; intro e he
      by_contra hpos
      have hc := hiter_coeff (d + 1) Q e
      have hgt : d + 1 < (e + Finsupp.single (3 : Fin 4) (d + 1)) 3 := by simp; omega
      have hz : Q.coeff (e + Finsupp.single (3 : Fin 4) (d + 1)) = 0 := by
        by_contra hnz
        have := (le_degreeOf_of_mem_support 3 (MvPolynomial.mem_support_iff.mpr hnz)).trans hQdeg
        omega
      rw [hz, zero_mul] at hc
      exact MvPolynomial.mem_support_iff.mp he hc
    let drop3 : MvPolynomial (Fin 4) FX →+* MvPolynomial (Fin 3) FX :=
      MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
    have hlift_Qtop : lift3 (drop3 Qtop) = Qtop := by
      conv_rhs => rw [Qtop.as_sum]
      conv_lhs => rw [Qtop.as_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl; intro e he
      have he3 : e 3 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 he).trans_eq hQtop_d3)
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four,
        he3, pow_zero, mul_one]
      simp [drop3, lift3]
    have hfac_ne : (((d + 1).factorial : ℕ) : FX) ≠ 0 := by
      intro h0
      have hdvd := (CharP.cast_eq_zero_iff FX p (d + 1).factorial).mp h0
      have hp_prime : Nat.Prime p := by
        haveI : Fact (Nat.Prime p) := inferInstance
        exact Fact.out
      have := (hp_prime.dvd_factorial).mp hdvd
      omega
    let rd : MvPolynomial (Fin 3) FX := MvPolynomial.C (((d + 1).factorial : FX)⁻¹) * drop3 Qtop
    have hrd_eval : evalQ0 G rd = 0 := by
      dsimp only [rd]
      rw [map_mul, ← heval_lift (drop3 Qtop), hlift_Qtop, hQtop_eval, mul_zero]
    let Q' : MvPolynomial (Fin 4) FX := Q - lift3 rd * MvPolynomial.X 3 ^ (d + 1)
    have hQ'_eval : eval31 G Q' = 0 := by
      dsimp only [Q']
      rw [map_sub, map_mul, heval_lift, hrd_eval, zero_mul, sub_zero]
      exact hQeval
    have hQ'_deg : Q'.degreeOf 3 ≤ d := by
      rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
      by_contra hgt
      have he3_le : e 3 ≤ d + 1 := by
        have hmem_sub : e ∈ Q.support ∪ (lift3 rd * MvPolynomial.X 3 ^ (d + 1)).support := by
          by_contra hnot
          simp only [Finset.mem_union, not_or, MvPolynomial.notMem_support_iff] at hnot
          exact MvPolynomial.mem_support_iff.mp he (by
            dsimp only [Q']; rw [MvPolynomial.coeff_sub, hnot.1, hnot.2, sub_self])
        rcases Finset.mem_union.mp hmem_sub with h1 | h2
        · exact (le_degreeOf_of_mem_support 3 h1).trans hQdeg
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
          have hv' : v = Finsupp.single 3 (d + 1) := by
            have hpow : (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) FX) ^ (d + 1) =
                MvPolynomial.monomial (Finsupp.single 3 (d + 1)) 1 := by
              rw [MvPolynomial.X_pow_eq_monomial]
            rw [hpow] at hv; exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hv)
          have hu3 : u 3 = 0 := by
            by_contra hne
            have hlt : (lift3 rd).degreeOf 3 = 0 := by
              rw [degreeOf_eq_zero_iff_support]; intro w hw
              have hlift_rd : lift3 rd = MvPolynomial.C (((d + 1).factorial : FX)⁻¹) * Qtop := by
                dsimp only [rd]
                have hC : lift3 (MvPolynomial.C (((d + 1).factorial : FX)⁻¹)) =
                    MvPolynomial.C (((d + 1).factorial : FX)⁻¹) := by simp [lift3]
                rw [map_mul, hC, hlift_Qtop]
              rw [hlift_rd, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hw
              exact Nat.eq_zero_of_le_zero
                ((le_degreeOf_of_mem_support 3 (MvPolynomial.mem_support_iff.mpr
                  (right_ne_zero_of_mul hw))).trans_eq hQtop_d3)
            exact hne (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hu).trans_eq hlt))
          rw [hv']; simp [hu3]
      have he3_eq : e 3 = d + 1 := by omega
      -- Show `Q'.coeff e = 0`!
      apply MvPolynomial.mem_support_iff.mp he
      dsimp only [Q']
      rw [MvPolynomial.coeff_sub]
      have hlift_rd : lift3 rd = MvPolynomial.C (((d + 1).factorial : FX)⁻¹) * Qtop := by
        dsimp only [rd]
        have hC : lift3 (MvPolynomial.C (((d + 1).factorial : FX)⁻¹)) =
            MvPolynomial.C (((d + 1).factorial : FX)⁻¹) := by simp [lift3]
        rw [map_mul, hC, hlift_Qtop]
      rw [hlift_rd, mul_assoc, MvPolynomial.coeff_C_mul]
      let e0 : Fin 4 →₀ ℕ := e - Finsupp.single 3 (d + 1)
      have he_eq : e0 + Finsupp.single 3 (d + 1) = e := by
        ext j; by_cases hj : j = 3
        · subst hj; simp [e0, he3_eq]
        · simp [e0, hj]
      have he0_3 : e0 3 = 0 := by simp [e0, he3_eq]
      have hmul_coeff : (Qtop * MvPolynomial.X 3 ^ (d + 1)).coeff e = Qtop.coeff e0 := by
        have hpow : (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) FX) ^ (d + 1) =
            MvPolynomial.monomial (Finsupp.single 3 (d + 1)) 1 := by
          rw [MvPolynomial.X_pow_eq_monomial]
        rw [hpow, ← he_eq, MvPolynomial.coeff_mul_monomial, mul_one]
      rw [hmul_coeff, hiter_coeff (d + 1) Q e0, he_eq, he0_3, Nat.zero_add,
        Nat.descFactorial_self]
      rw [mul_comm (Q.coeff e), ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul, sub_self]
    have hih := ih (by omega) Q' hQ'_deg hQ'_eval
    have hQ_eq : Q = Q' + lift3 rd * MvPolynomial.X 3 ^ (d + 1) := by dsimp only [Q']; ring
    rw [hQ_eq, map_add, map_mul, map_pow, hevZ1_lift, map_add, map_mul, hih, hrd_eval,
      zero_mul, add_zero]

/-- Pigeonhole over `{0, ..., p - 1} ⊆ FX`: given a finite list of nonzero polynomials
in `FX[y₀, y₁, y₂, z₁]` whose `z₁`-degrees sum to `< p`, there exists `c : ℕ` with
`evZ1 c P ≠ 0` for every `P` in the list. -/
private theorem exists_nat_evZ1_ne_zero (Ps : List (MvPolynomial (Fin 4) FX))
    (hne : ∀ P ∈ Ps, P ≠ 0) (hsum : (Ps.map (MvPolynomial.degreeOf 3)).sum < p) :
    ∃ c : ℕ, ∀ P ∈ Ps, evZ1 c P ≠ 0 := by
  classical
  have : CharP FX p := charP_FX
  -- For each nonzero `P`, project one fixed `(y₀, y₁, y₂)`-monomial to a nonzero `q : Polynomial FX`.
  have hproj : ∀ P : MvPolynomial (Fin 4) FX, P ≠ 0 →
      ∃ q : Polynomial FX, q ≠ 0 ∧ q.natDegree ≤ P.degreeOf 3 ∧
        ∀ c : ℕ, q.eval (c : FX) ≠ 0 → evZ1 c P ≠ 0 := by
    intro P hP
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hP
    let e3 : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2]
    let q : Polynomial FX := ∑ j ∈ Finset.range (P.degreeOf 3 + 1),
      Polynomial.monomial j (P.coeff (Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, j]))
    have hq_coeff (j : ℕ) : q.coeff j =
        if j ≤ P.degreeOf 3 then P.coeff (Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, j]) else 0 := by
      dsimp only [q]
      rw [Polynomial.finsetSum_coeff]
      by_cases hj : j ≤ P.degreeOf 3
      · rw [if_pos hj, Finset.sum_eq_single j]
        · exact Polynomial.coeff_monomial_same _ _
        · intro k _ hne; exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hne)
        · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
      · rw [if_neg hj]
        apply Finset.sum_eq_zero; intro k hk
        have hlt := Finset.mem_range.mp hk
        exact Polynomial.coeff_monomial_of_ne _ (by omega)
    have hq_ne : q ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial FX => f.coeff (e 3)) h0
      rw [Polynomial.coeff_zero, hq_coeff, if_pos (le_degreeOf_of_mem_support 3 he)] at hc
      have he_eq : (Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, e 3] : Fin 4 →₀ ℕ) = e := by
        ext k; fin_cases k <;> simp
      rw [he_eq] at hc
      exact MvPolynomial.mem_support_iff.mp he hc
    have hq_deg : q.natDegree ≤ P.degreeOf 3 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro j hj
      rw [hq_coeff, if_neg (by omega)]
    have hq_ev (c : ℕ) : (evZ1 c P).coeff e3 = q.eval (c : FX) := by
      have hev_term (d : Fin 4 →₀ ℕ) (a : FX) :
          (evZ1 c (MvPolynomial.monomial d a)).coeff e3 =
            if d 0 = e 0 ∧ d 1 = e 1 ∧ d 2 = e 2 then a * (c : FX) ^ (d 3) else 0 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four]
        have h0x : evZ1 c (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [evZ1]
        have h1x : evZ1 c (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [evZ1]
        have h2x : evZ1 c (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [evZ1]
        have h3x : evZ1 c (MvPolynomial.X 3) = MvPolynomial.C (c : FX) := by simp [evZ1]
        have hCx : evZ1 c (MvPolynomial.C a) = MvPolynomial.C a := by simp [evZ1]
        rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
          hCx, h0x, h1x, h2x, h3x]
        have hmon : MvPolynomial.C a * (MvPolynomial.X (0 : Fin 3) ^ d 0 * MvPolynomial.X 1 ^ d 1 *
              MvPolynomial.X 2 ^ d 2 * MvPolynomial.C (c : FX) ^ d 3) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2])
              (a * (c : FX) ^ d 3) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
          simp only [map_mul, map_pow]
          have h0 : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) 0 = d 0 := rfl
          have h1 : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) 1 = d 1 := rfl
          have h2 : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) 2 = d 2 := rfl
          rw [h0, h1, h2]; ring
        rw [hmon, MvPolynomial.coeff_monomial]
        have hiff : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) = e3 ↔
            d 0 = e 0 ∧ d 1 = e 1 ∧ d 2 = e 2 := by
          constructor
          · intro h
            exact ⟨by simpa [e3] using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h,
              by simpa [e3] using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h,
              by simpa [e3] using congrArg (fun f : Fin 3 →₀ ℕ => f 2) h⟩
          · rintro ⟨h0, h1, h2⟩; ext k; fin_cases k <;> simp [e3, h0, h1, h2]
        by_cases h : d 0 = e 0 ∧ d 1 = e 1 ∧ d 2 = e 2
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun hm => h (hiff.mp hm)), if_neg h]
      conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
      simp_rw [hev_term]
      dsimp only [q]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp_rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
      rw [← Finset.sum_filter]
      let f : ℕ → (Fin 4 →₀ ℕ) := fun j => Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, j]
      have hf_inj : Function.Injective f := fun j₁ j₂ h => by
        simpa [f] using congrArg (fun d : Fin 4 →₀ ℕ => d 3) h
      have hsum_img : ∑ j ∈ Finset.range (P.degreeOf 3 + 1), P.coeff (f j) * (c : FX) ^ j =
          ∑ d ∈ (Finset.range (P.degreeOf 3 + 1)).image f, P.coeff d * (c : FX) ^ (d 3) := by
        rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
        apply Finset.sum_congr rfl; intro j _; simp [f]
      rw [hsum_img]
      refine Finset.sum_subset ?_ ?_
      · intro d hd
        obtain ⟨hd_supp, h0, h1, h2⟩ := Finset.mem_filter.mp hd
        refine Finset.mem_image.mpr ⟨d 3, Finset.mem_range.mpr
          (Nat.lt_succ_of_le (le_degreeOf_of_mem_support 3 hd_supp)), ?_⟩
        ext k; fin_cases k <;> simp [f, h0, h1, h2]
      · intro d hd hnot
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
        have hns : f j ∉ P.support := fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, by simp [f]⟩)
        rw [MvPolynomial.notMem_support_iff.mp hns, zero_mul]
    exact ⟨q, hq_ne, hq_deg, fun c hne_c h0 => hne_c (by rw [← hq_ev c, h0]; simp)⟩
  have hprod : ∀ L : List (MvPolynomial (Fin 4) FX), (∀ P ∈ L, P ≠ 0) →
      ∃ Q : Polynomial FX, Q ≠ 0 ∧ Q.natDegree ≤ (L.map (MvPolynomial.degreeOf 3)).sum ∧
        ∀ c : ℕ, Q.eval (c : FX) ≠ 0 → ∀ P ∈ L, evZ1 c P ≠ 0 := by
    intro L
    induction L with
    | nil =>
      intro _; exact ⟨1, one_ne_zero, by simp, fun _ _ P hP => by simp at hP⟩
    | cons P L' ih =>
      intro hL
      obtain ⟨q, hq_ne, hq_deg, hq_ev⟩ := hproj P (hL P (by simp))
      obtain ⟨Q', hQ'_ne, hQ'_deg, hQ'_ev⟩ := ih (fun R hR => hL R (by simp [hR]))
      refine ⟨q * Q', mul_ne_zero hq_ne hQ'_ne,
        (Polynomial.natDegree_mul_le).trans (by simp; omega), fun c hc R hR => ?_⟩
      rw [Polynomial.eval_mul] at hc
      rcases List.mem_cons.mp hR with rfl | hR'
      · exact hq_ev c (left_ne_zero_of_mul hc)
      · exact hQ'_ev c (right_ne_zero_of_mul hc) R hR'
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_ev⟩ := hprod Ps hne
  have hQ_lt : Q.natDegree < p := hQ_deg.trans_lt hsum
  let φ : Fin p → FX := fun i => (i.val : FX)
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : (((j.val - i.val : ℕ) : FX)) = 0 := by
        rw [Nat.cast_sub (le_of_lt hlt)]; exact sub_eq_zero.mpr hij.symm
      have hdvd := (CharP.cast_eq_zero_iff FX p (j.val - i.val)).mp hsub
      have := Nat.le_of_dvd (by omega) hdvd
      have := j.isLt; omega
    · have hsub : (((i.val - j.val : ℕ) : FX)) = 0 := by
        rw [Nat.cast_sub (le_of_lt hgt)]; exact sub_eq_zero.mpr hij
      have hdvd := (CharP.cast_eq_zero_iff FX p (i.val - j.val)).mp hsub
      have := Nat.le_of_dvd (by omega) hdvd
      have := i.isLt; omega
  let Sbad : Finset (Fin p) := Finset.univ.filter (fun i => Q.eval (i.val : FX) = 0)
  have hbad_le : Sbad.card ≤ Q.natDegree := by
    have hcard : Sbad.card = (Sbad.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
    rw [hcard]
    have hsub : Sbad.image φ ⊆ Q.roots.toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
      exact (Finset.mem_filter.mp hi).2
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Q))
  have hlt_univ : Sbad.card < (Finset.univ : Finset (Fin p)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have hex : ∃ i : Fin p, i ∉ Sbad := by
    by_contra hall
    push Not at hall
    have : (Finset.univ : Finset (Fin p)) ⊆ Sbad := fun i _ => hall i
    have := Finset.card_le_card this
    omega
  obtain ⟨i, hi⟩ := hex
  have hne_i : Q.eval (i.val : FX) ≠ 0 := fun h0 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
  exact ⟨i.val, hQ_ev i.val hne_i⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- **TIGHT CASE B CLASSIFICATION:**
When `jacDet G = 0` for a prime linear seed `G` with `jetDegree G ≤ 2`, `seedDegree G ≤ s`,
`1 ≤ s`, and `4 * s^2 + 2 * s < p`, `G` falls into `DegenerateCaseTight G s` (`zeroSeeds`,
`oneSeed`, `tinyCurve` of degree `≤ 2`, or `phantomOneSeed` via a constant specialization `z₁ = c`). -/
theorem degenerate_tight_of_jacDet_eq_zero {G : Jet} {s : ℕ}
    (hs1 : 1 ≤ s) (hs : 4 * s ^ 2 + 2 * s < p)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G ≤ 2)
    (hseed : seedDegree G ≤ s) (hjac : jacDet G = 0) :
    DegenerateCaseTight G s := by
  classical
  have : CharP FX p := charP_FX
  have : CharP K0 p := charP_K0
  have hs_p : s < p := by nlinarith
  have hseed' : ∀ j k, ((G.coeff j).coeff k).totalDegree ≤ s := (seedDegree_le G s).mp hseed
  have hjet' : ∀ j k, (G.coeff j).coeff k ≠ 0 → k + j ≤ 2 := (jetDegree_le G 2).mp hjet
  by_cases hd0 : dZ 0 (y1Star G) = 0
  · have h0 := coeff_degreeOf_zero_of_dZ_y1Star_zero hs_p hprime hslope hseed' 0 hd0
    by_cases hd1 : dZ 1 (y1Star G) = 0
    · have h1 := coeff_degreeOf_zero_of_dZ_y1Star_zero hs_p hprime hslope hseed' 1 hd1
      refine DegenerateCaseTight.zeroSeeds (fun k => ?_) (fun k => ?_)
      · rw [MvPolynomial.totalDegree_eq_zero_iff]
        intro m hm j; fin_cases j
        · exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hm).trans_eq (h0.1 k))
        · exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans_eq (h1.1 k))
      · rw [MvPolynomial.totalDegree_eq_zero_iff]
        intro m hm j; fin_cases j
        · exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hm).trans_eq (h0.2 k))
        · exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans_eq (h1.2 k))
    · exact DegenerateCaseTight.oneSeed 1 (by simpa using h0.1) (by simpa using h0.2)
  · by_cases hd1 : dZ 1 (y1Star G) = 0
    · have h1 := coeff_degreeOf_zero_of_dZ_y1Star_zero hs_p hprime hslope hseed' 1 hd1
      exact DegenerateCaseTight.oneSeed 0 (by simpa using h1.1) (by simpa using h1.2)
    · -- Both `dZ 0 (y1Star G) ≠ 0` and `dZ 1 (y1Star G) ≠ 0`!
      have hG1_ne : G.coeff 1 ≠ 0 := by
        rw [← hslope]; exact Polynomial.leadingCoeff_ne_zero.mpr hprime.ne_zero
      have hG0_ne : G.coeff 0 ≠ 0 := by
        intro h0
        apply hd0
        simp [y1Star, h0]
      let g0 := eqToR4 (G.coeff 0)
      let g1 := eqToR4 (G.coeff 1)
      let gPoly : Polynomial (MvPolynomial (Fin 4) FX) :=
        g0 + g1 * Polynomial.C (MvPolynomial.X 1)
      let g'Poly : Polynomial (MvPolynomial (Fin 4) FX) :=
        eqToR4 (eqDX (G.coeff 0)) +
        eqToR4 (eqDX (G.coeff 1) + eqDY0 (G.coeff 0)) * Polynomial.C (MvPolynomial.X 1) +
        eqToR4 (eqDY0 (G.coeff 1)) * Polynomial.C (MvPolynomial.X 1 ^ 2) +
        Polynomial.C (2 : MvPolynomial (Fin 4) FX) * g1 * Polynomial.C (MvPolynomial.X 2)
      -- Ring isomorphism `Jet ≃+* Polynomial R3` (`R3 = FX[y₀, y₁, z₁]`, outer var `z₀`):
      let R3 := MvPolynomial (Fin 3) FX
      let toR3 : Equation →+* Polynomial R3 :=
        Polynomial.eval₂RingHom
          (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
            (fun j => if j = 0 then Polynomial.X else Polynomial.C (MvPolynomial.X 2)))
          (Polynomial.C (MvPolynomial.X 0))
      let jetToZ0 : Jet →+* Polynomial R3 :=
        Polynomial.eval₂RingHom toR3 (Polynomial.C (MvPolynomial.X 1))
      let z0ToJet : Polynomial R3 →+* Jet :=
        Polynomial.eval₂RingHom
          (MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C.comp MvPolynomial.C))
            ![Polynomial.C Polynomial.X, Polynomial.X,
              Polynomial.C (Polynomial.C (MvPolynomial.X 1))])
          (Polynomial.C (Polynomial.C (MvPolynomial.X 0)))
      have hleft : z0ToJet.comp jetToZ0 = RingHom.id Jet := by
        apply Polynomial.ringHom_ext'
        · apply Polynomial.ringHom_ext'
          · apply MvPolynomial.ringHom_ext
            · intro a; simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
            · intro j; fin_cases j <;>
                simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
          · simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
        · simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
      have hright : jetToZ0.comp z0ToJet = RingHom.id (Polynomial R3) := by
        apply Polynomial.ringHom_ext'
        · apply MvPolynomial.ringHom_ext
          · intro a; simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
          · intro j; fin_cases j <;>
              simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
        · simp [z0ToJet, jetToZ0, toR3, R3, Polynomial.coe_eval₂RingHom]
      let eJet : Jet ≃+* Polynomial R3 :=
        { toFun := jetToZ0
          invFun := z0ToJet
          left_inv := RingHom.congr_fun hleft
          right_inv := RingHom.congr_fun hright
          map_mul' := jetToZ0.map_mul
          map_add' := jetToZ0.map_add }
      let insY2 : R3 →+* MvPolynomial (Fin 4) FX :=
        (MvPolynomial.rename (![0, 1, 3] : Fin 3 → Fin 4)).toRingHom
      have hins_inj : Function.Injective insY2 :=
        MvPolynomial.rename_injective _ (fun a b h => by
          fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
      have hmap_hom : (Polynomial.mapRingHom insY2).comp toR3 = eqToR4 := by
        apply Polynomial.ringHom_ext'
        · apply MvPolynomial.ringHom_ext
          · intro a; simp [toR3, eqToR4, insY2, R3, Polynomial.coe_eval₂RingHom]
          · intro j; fin_cases j <;>
              simp [toR3, eqToR4, insY2, R3, Polynomial.coe_eval₂RingHom]
        · simp [toR3, eqToR4, insY2, R3, Polynomial.coe_eval₂RingHom]
      have hmap_eq (P : Equation) : (toR3 P).map insY2 = eqToR4 P :=
        RingHom.congr_fun hmap_hom P
      have hg_eq : gPoly = (eJet G).map insY2 := by
        have hG_eq : G = Polynomial.C (G.coeff 0) + Polynomial.X * Polynomial.C (G.coeff 1) := by
          apply Polynomial.ext; intro k
          match k with
          | 0 => simp
          | 1 => simp
          | k + 2 =>
            simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul,
              show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte, zero_add]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have heG : eJet G = jetToZ0 G := rfl
        rw [heG, hG_eq]
        simp only [map_add, map_mul, Polynomial.map_add, Polynomial.map_mul]
        have h0 : jetToZ0 (Polynomial.C (G.coeff 0)) = toR3 (G.coeff 0) := by
          simp [jetToZ0, R3, Polynomial.coe_eval₂RingHom]
        have h1 : jetToZ0 (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1) := by
          simp [jetToZ0, R3, Polynomial.coe_eval₂RingHom]
        have hX : jetToZ0 Polynomial.X = Polynomial.C (MvPolynomial.X 1) := by
          simp [jetToZ0, R3, Polynomial.coe_eval₂RingHom]
        rw [h0, h1, hX, Polynomial.map_C, hmap_eq, hmap_eq]
        have hinsX1 : insY2 (MvPolynomial.X 1) = MvPolynomial.X 1 := by
          change MvPolynomial.rename (![0, 1, 3] : Fin 3 → Fin 4) (MvPolynomial.X 1) = _
          rw [MvPolynomial.rename_X]; rfl
        rw [hinsX1]; dsimp only [gPoly, g0, g1]; ring
      -- `0 < gPoly.natDegree` (since `dZ 0 (y1Star G) ≠ 0`):
      let m := gPoly.natDegree
      have hg_deg_pos : 0 < m := by
        by_contra h0
        have hdeg0 : (eJet G).natDegree = 0 := by
          have : m = (eJet G).natDegree := by
            dsimp only [m]; rw [hg_eq, Polynomial.natDegree_map_eq_of_injective hins_inj]
          omega
        -- Then `eJet G = C r` in `Polynomial R3`, so `G = z0ToJet (C r)` has `eqDZ 0 = 0` on both coeffs!
        have heqC : eJet G = Polynomial.C ((eJet G).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hG_from_C : G = z0ToJet (Polynomial.C ((eJet G).coeff 0)) := by
          rw [← heqC]; exact (eJet.symm_apply_apply G).symm
        have hdz_z0 : ∀ r : R3, eqDZ 0 ((z0ToJet (Polynomial.C r)).coeff 0) = 0 ∧
            eqDZ 0 ((z0ToJet (Polynomial.C r)).coeff 1) = 0 := by
          intro r
          induction r using MvPolynomial.induction_on with
          | C a =>
            have hc : z0ToJet (Polynomial.C (MvPolynomial.C a)) =
                Polynomial.C (Polynomial.C (MvPolynomial.C a)) := by
              simp [z0ToJet, R3, Polynomial.coe_eval₂RingHom]
            rw [hc, Polynomial.coeff_C_zero, Polynomial.coeff_C_ne_zero (by decide : (1 : ℕ) ≠ 0),
              (eqDZ 0).map_zero]
            exact ⟨by rw [eqDZ_C, MvPolynomial.pderiv_C, map_zero], rfl⟩
          | add a b ha hb =>
            rw [map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add]
            exact ⟨by rw [(eqDZ 0).map_add, ha.1, hb.1, add_zero],
              by rw [(eqDZ 0).map_add, ha.2, hb.2, add_zero]⟩
          | mul_X a j ha =>
            rw [map_mul, map_mul]
            have hXj : z0ToJet (Polynomial.C (MvPolynomial.X j)) =
                match j with
                | ⟨0, _⟩ => Polynomial.C Polynomial.X
                | ⟨1, _⟩ => Polynomial.X
                | ⟨2, _⟩ => Polynomial.C (Polynomial.C (MvPolynomial.X 1)) := by
              fin_cases j <;> simp [z0ToJet, R3, Polynomial.coe_eval₂RingHom]
            rw [hXj]
            fin_cases j
            · simp only [Polynomial.coeff_mul_C]
              exact ⟨by rw [(eqDZ 0).leibniz, ha.1, eqDZ_X, mul_zero, mul_zero, add_zero],
                by rw [(eqDZ 0).leibniz, ha.2, eqDZ_X, mul_zero, mul_zero, add_zero]⟩
            · simp only [Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_zero]
              exact ⟨(eqDZ 0).map_zero, ha.1⟩
            · simp only [Polynomial.coeff_mul_C]
              have hX1 : eqDZ 0 (Polynomial.C (MvPolynomial.X 1)) = 0 := by
                rw [eqDZ_C, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero]
              exact ⟨by rw [(eqDZ 0).leibniz, ha.1, hX1, mul_zero, mul_zero, add_zero],
                by rw [(eqDZ 0).leibniz, ha.2, hX1, mul_zero, mul_zero, add_zero]⟩
        have hdz := hdz_z0 ((eJet G).coeff 0)
        rw [← hG_from_C] at hdz
        apply hd0
        have h1ne : algebraMap Equation K0 (G.coeff 1) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Equation K0)).mpr hG1_ne
        unfold y1Star
        rw [dZ_div 0 _ _ h1ne, (dZ 0).map_neg, dZ_alg, dZ_alg, hdz.1, hdz.2]
        simp
      -- Degree bounds on `g0, g1, gPoly, g'Poly`:
      have hdx_seed (P : Equation) (hP : ∀ k, (P.coeff k).totalDegree ≤ s) (k : ℕ) :
          ((eqDX P).coeff k).totalDegree ≤ s := by
        rw [eqDX_coeff]; apply Finset.sup_le; intro u hu
        have hm : u ∈ (P.coeff k).support := by
          by_contra hnot; exact MvPolynomial.mem_support_iff.mp hu (by
            rw [Research6966.GenericPhysicalCentre.deriv_coeff,
              MvPolynomial.notMem_support_iff.mp hnot, map_zero])
        exact (MvPolynomial.le_totalDegree hm).trans (hP k)
      have hdy_seed (P : Equation) (hP : ∀ k, (P.coeff k).totalDegree ≤ s) (k : ℕ) :
          ((eqDY0 P).coeff k).totalDegree ≤ s := by
        rw [eqDY0_apply, Polynomial.coeff_derivative]; apply Finset.sup_le; intro u hu
        have hm : u ∈ (P.coeff (k + 1)).support := by
          by_contra hnot; exact MvPolynomial.mem_support_iff.mp hu (by
            rw [show ((k : Seeds) + 1) = MvPolynomial.C ((k : FX) + 1) from by simp,
              mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnot, mul_zero])
        exact (MvPolynomial.le_totalDegree hm).trans (hP (k + 1))
      have hdx_y (P : Equation) (dy : ℕ) (hdy : ∀ k, P.coeff k ≠ 0 → k ≤ dy) :
          ∀ k, (eqDX P).coeff k ≠ 0 → k ≤ dy := by
        intro k hk; apply hdy k; intro h0; apply hk; rw [eqDX_coeff, h0, map_zero]
      have hdy_y (P : Equation) (dy : ℕ) (hdy : ∀ k, P.coeff k ≠ 0 → k ≤ dy) :
          ∀ k, (eqDY0 P).coeff k ≠ 0 → k ≤ dy - 1 := by
        intro k hk
        have h1 : P.coeff (k + 1) ≠ 0 := by
          intro h0; apply hk; rw [eqDY0_apply, Polynomial.coeff_derivative, h0, zero_mul]
        have := hdy (k + 1) h1; omega
      have hg0_deg_le : g0.natDegree ≤ s := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
        exact (eqToR4_support_bounds (G.coeff 0) 2 s (fun k hk => by have := hjet' 0 k hk; omega)
          (hseed' 0) i).2 hi
      have hg1_deg_le : g1.natDegree ≤ s := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
        exact (eqToR4_support_bounds (G.coeff 1) 1 s (fun k hk => by have := hjet' 1 k hk; omega)
          (hseed' 1) i).2 hi
      have hg_deg_le : m ≤ s := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
        dsimp only [gPoly]
        rw [Polynomial.coeff_add, Polynomial.coeff_mul_C,
          Polynomial.coeff_eq_zero_of_natDegree_lt (hg0_deg_le.trans_lt hi),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hg1_deg_le.trans_lt hi)]
        simp
      have hg'_deg_le : g'Poly.natDegree ≤ s := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
        have hsum_seed (k : ℕ) : (((eqDX (G.coeff 1) + eqDY0 (G.coeff 0)).coeff k)).totalDegree ≤ s := by
          rw [Polynomial.coeff_add]
          exact (MvPolynomial.totalDegree_add _ _).trans
            (max_le (hdx_seed _ (hseed' 1) k) (hdy_seed _ (hseed' 0) k))
        dsimp only [g'Poly, g1]
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
          Polynomial.coeff_C_mul,
          (eqToR4_support_bounds (eqDX (G.coeff 0)) (eqDX (G.coeff 0)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk) (hdx_seed _ (hseed' 0)) i).2 hi,
          (eqToR4_support_bounds (eqDX (G.coeff 1) + eqDY0 (G.coeff 0))
            (eqDX (G.coeff 1) + eqDY0 (G.coeff 0)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk) hsum_seed i).2 hi,
          (eqToR4_support_bounds (eqDY0 (G.coeff 1)) (eqDY0 (G.coeff 1)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk) (hdy_seed _ (hseed' 1)) i).2 hi,
          (eqToR4_support_bounds (G.coeff 1) 1 s (fun k hk => by have := hjet' 1 k hk; omega)
            (hseed' 1) i).2 hi]
        simp
      -- Support bounds on `g0, g1, gPoly, g'Poly`:
      have hg0_supp (i : ℕ) (e : Fin 4 →₀ ℕ) (he : e ∈ (g0.coeff i).support) :
          e 0 ≤ 2 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 ≤ s := by
        have hb := (eqToR4_support_bounds (G.coeff 0) 2 s (fun k hk => by have := hjet' 0 k hk; omega)
          (hseed' 0) i).1 e he
        omega
      have hg1_supp (i : ℕ) (e : Fin 4 →₀ ℕ) (he : e ∈ (g1.coeff i).support) :
          e 0 ≤ 1 ∧ e 1 = 0 ∧ e 2 = 0 ∧ e 3 ≤ s := by
        have hb := (eqToR4_support_bounds (G.coeff 1) 1 s (fun k hk => by have := hjet' 1 k hk; omega)
          (hseed' 1) i).1 e he
        omega
      have hg_supp (i : ℕ) (e : Fin 4 →₀ ℕ) (he : e ∈ (gPoly.coeff i).support) :
          e 0 + e 1 + e 2 ≤ 2 ∧ e 2 = 0 ∧ e 3 ≤ s := by
        dsimp only [gPoly] at he
        rw [Polynomial.coeff_add, Polynomial.coeff_mul_C] at he
        rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h0 | h1
        · have hb := hg0_supp i e h0; omega
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
          have hv' : v = Finsupp.single 1 1 := Finset.mem_singleton.mp (by
            simpa [MvPolynomial.support_X] using hv)
          have hb := hg1_supp i u hu
          rw [hv']; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), add_zero]
          omega
      have hg'_supp (i : ℕ) (e : Fin 4 →₀ ℕ) (he : e ∈ (g'Poly.coeff i).support) :
          e 0 + e 1 + e 2 ≤ 2 ∧ e 2 ≤ 1 ∧ e 3 ≤ s := by
        dsimp only [g'Poly, g1] at he
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
          Polynomial.coeff_C_mul] at he
        rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h123 | h4
        · rcases Finset.mem_union.mp (MvPolynomial.support_add h123) with h12 | h3
          · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
            · have hb := (eqToR4_support_bounds _ 2 s
                (hdx_y _ 2 (fun k hk => by have := hjet' 0 k hk; omega)) (hdx_seed _ (hseed' 0)) i).1 e h1
              omega
            · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
              have hv' : v = Finsupp.single 1 1 := Finset.mem_singleton.mp (by
                simpa [MvPolynomial.support_X] using hv)
              have hb := (eqToR4_support_bounds _ 1 s
                (fun k hk => by
                  rw [Polynomial.coeff_add] at hk
                  by_cases hA : (eqDX (G.coeff 1)).coeff k ≠ 0
                  · exact hdx_y _ 1 (fun k' hk' => by have := hjet' 1 k' hk'; omega) k hA
                  · push Not at hA; rw [hA, zero_add] at hk
                    exact hdy_y _ 2 (fun k' hk' => by have := hjet' 0 k' hk'; omega) k hk)
                (fun k => by
                  rw [Polynomial.coeff_add]
                  exact (MvPolynomial.totalDegree_add _ _).trans
                    (max_le (hdx_seed _ (hseed' 1) k) (hdy_seed _ (hseed' 0) k))) i).1 u hu
              rw [hv']; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
                Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
                Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), add_zero]
              omega
          · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h3)
            have hv' : v = Finsupp.single 1 2 := Finset.mem_singleton.mp (by
              have hsq : (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) FX) ^ 2 =
                  MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
                simp [MvPolynomial.monomial_eq, Finsupp.prod_single_index]
              rw [hsq] at hv; exact MvPolynomial.support_monomial_subset hv)
            have hb := (eqToR4_support_bounds _ 0 s
              (hdy_y _ 1 (fun k hk => by have := hjet' 1 k hk; omega)) (hdy_seed _ (hseed' 1)) i).1 u hu
            rw [hv']; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1), add_zero]
            omega
        · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h4)
          have hv' : v = Finsupp.single 2 1 := Finset.mem_singleton.mp (by
            simpa [MvPolynomial.support_X] using hv)
          have hu' : u ∈ ((eqToR4 (G.coeff 1)).coeff i).support := by
            rw [MvPolynomial.mem_support_iff] at hu ⊢
            intro h0; apply hu
            rw [show (2 : MvPolynomial (Fin 4) FX) = MvPolynomial.C 2 from rfl,
              MvPolynomial.coeff_C_mul, h0, mul_zero]
          have hb := hg1_supp i u hu'
          rw [hv']; simp only [Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2), add_zero]
          omega
      -- Helper: `evZ1 c` preserves `(y₀, y₁, y₂)`-weight bounds!
      have hevZ1_supp (c : ℕ) (P : MvPolynomial (Fin 4) FX) (e : Fin 3 →₀ ℕ)
          (he : e ∈ (evZ1 c P).support) :
          ∃ d ∈ P.support, d 0 = e 0 ∧ d 1 = e 1 ∧ d 2 = e 2 := by
        by_contra hnone
        push Not at hnone
        apply MvPolynomial.mem_support_iff.mp he
        conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero; intro d hd
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_four]
        have h0x : evZ1 c (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [evZ1]
        have h1x : evZ1 c (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [evZ1]
        have h2x : evZ1 c (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [evZ1]
        have h3x : evZ1 c (MvPolynomial.X 3) = MvPolynomial.C (c : FX) := by simp [evZ1]
        have hCx : evZ1 c (MvPolynomial.C (P.coeff d)) = MvPolynomial.C (P.coeff d) := by simp [evZ1]
        rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
          hCx, h0x, h1x, h2x, h3x]
        have hmon : MvPolynomial.C (P.coeff d) * (MvPolynomial.X (0 : Fin 3) ^ d 0 *
              MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 * MvPolynomial.C (c : FX) ^ d 3) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2])
              (P.coeff d * (c : FX) ^ d 3) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
          simp only [map_mul, map_pow]
          have h0 : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) 0 = d 0 := rfl
          have h1 : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) 1 = d 1 := rfl
          have h2 : (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] : Fin 3 →₀ ℕ) 2 = d 2 := rfl
          rw [h0, h1, h2]; ring
        rw [hmon, MvPolynomial.coeff_monomial, if_neg]
        intro heq
        exact hnone d hd
          (by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq)
          (by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq)
          (by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq)
      have hevZ1_gPoly (c : ℕ) : gPoly.map (evZ1 c) = gSpec c G := by
        dsimp only [gPoly, g0, g1, gSpec]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_evZ1_eqToR4]
        have hX1 : evZ1 c (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [evZ1]
        rw [hX1]
      have hevZ1_g'Poly (c : ℕ) : g'Poly.map (evZ1 c) = gSpecDeriv c G := by
        dsimp only [g'Poly, g1, gSpecDeriv]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_evZ1_eqToR4]
        have hX1 : evZ1 c (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [evZ1]
        have hX1sq : evZ1 c (MvPolynomial.X 1 ^ 2) = MvPolynomial.X 1 ^ 2 := by simp [evZ1]
        have hX2 : evZ1 c (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [evZ1]
        have h2 : evZ1 c (2 : MvPolynomial (Fin 4) FX) = 2 := map_ofNat _ 2
        rw [hX1, hX1sq, hX2, h2]
      -- `eval31 G R = 0`:
      let n := g'Poly.natDegree
      let R : MvPolynomial (Fin 4) FX := Polynomial.resultant gPoly g'Poly m n
      have hR_vanish : eval31 G R = 0 := by
        have h1ne : algebraMap Equation K0 (G.coeff 1) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Equation K0)).mpr hG1_ne
        have heval_g : eval31Poly G gPoly = 0 := by
          dsimp only [gPoly, g0, g1]
          rw [map_add, map_mul, eval31Poly_eqToR4, eval31Poly_eqToR4]
          have hC1 : eval31Poly G (Polynomial.C (MvPolynomial.X 1)) = y1Star G := by
            simp [eval31Poly, eval31]
          rw [hC1, y1Star]; field_simp [h1ne]; ring
        have heval_g' : eval31Poly G g'Poly = 0 := by
          dsimp only [g'Poly, g1]
          rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
            eval31Poly_eqToR4, eval31Poly_eqToR4, eval31Poly_eqToR4, eval31Poly_eqToR4, map_add]
          have hC1 : eval31Poly G (Polynomial.C (MvPolynomial.X 1)) = y1Star G := by
            simp [eval31Poly, eval31]
          have hC1sq : eval31Poly G (Polynomial.C (MvPolynomial.X 1 ^ 2)) = y1Star G ^ 2 := by
            rw [Polynomial.C_pow, map_pow, hC1]
          have hC2 : eval31Poly G (Polynomial.C (MvPolynomial.X 2)) = y2Star G := by
            simp [eval31Poly, eval31]
          have hCtwo : eval31Poly G (Polynomial.C (2 : MvPolynomial (Fin 4) FX)) = (2 : K0) := by
            simp [eval31Poly, eval31]
          rw [hC1, hC1sq, hC2, hCtwo, y2Star_eq_div G hG1_ne, P2, y1Star, eqDY0_apply, eqDY0_apply]
          simp only [map_sub, map_add, map_mul, map_pow]
          have hrat2 : ∀ (a b da db a' b' : K0), b ≠ 0 → (2 : K0) ≠ 0 →
              da + (db + a') * (-a / b) + b' * (-a / b) ^ 2 +
                2 * b * ((b * a * (a' + db) - b ^ 2 * da - a ^ 2 * b') / (2 * b ^ 3)) = 0 := by
            intro a b da db a' b' hb h2; field_simp [hb, h2]; ring
          exact hrat2 _ _ _ _ _ _ h1ne two_ne_zero_K0
        obtain ⟨a, b, _, _, he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
          gPoly g'Poly le_rfl le_rfl (Or.inl (Nat.ne_of_gt hg_deg_pos))
        have h := congrArg (eval31Poly G) he
        simp only [map_add, map_mul, heval_g, heval_g', mul_zero, add_zero] at h
        simpa [eval31Poly, R] using h.symm
      -- `g'Poly ≠ 0` (since its `y₂`-term is `2 * g1 * X 2` and `G.coeff 1 ≠ 0`):
      have hg'_ne : g'Poly ≠ 0 := by
        intro h0
        have h2ne_FX : (2 : FX) ≠ 0 := by
          intro h; have := (CharP.cast_eq_zero_iff FX p 2).mp h
          have := Nat.le_of_dvd (by decide) this; change p ≤ 2 at this; norm_num [p] at this
        have hg1_ne : g1 ≠ 0 := by
          intro hg10
          have : toR3 (G.coeff 1) = 0 :=
            Polynomial.map_injective insY2 hins_inj (by rw [hmap_eq, Polynomial.map_zero]; exact hg10)
          apply hG1_ne
          have hC1 : eJet (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1) := by
            change jetToZ0 (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1)
            simp [jetToZ0, Polynomial.coe_eval₂RingHom]
          have : Polynomial.C (G.coeff 1) = 0 := eJet.injective (by rw [hC1, this, map_zero])
          exact Polynomial.C_eq_zero.mp this
        obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hg1_ne
        obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hi)
        have hu2 : u 2 = 0 := (hg1_supp i u hu).2.2.1
        -- Coefficient of `u + single 2 1` in `g'Poly.coeff i` is `2 * (g1.coeff i).coeff u ≠ 0`!
        have hc := congrArg (fun f : Polynomial (MvPolynomial (Fin 4) FX) =>
          (f.coeff i).coeff (u + Finsupp.single 2 1)) h0
        dsimp only [g'Poly] at hc
        rw [Polynomial.coeff_zero, MvPolynomial.coeff_zero,
          Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
          MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add] at hc
        have hz1 : ((eqToR4 (eqDX (G.coeff 0))).coeff i).coeff (u + Finsupp.single 2 1) = 0 := by
          by_contra hnz
          have hb := (eqToR4_support_bounds (eqDX (G.coeff 0)) (eqDX (G.coeff 0)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk) (hdx_seed _ (hseed' 0)) i).1
            _ (MvPolynomial.mem_support_iff.mpr hnz)
          simp at hb
        have hz2 : (((eqToR4 (eqDX (G.coeff 1) + eqDY0 (G.coeff 0))) *
            Polynomial.C (MvPolynomial.X 1)).coeff i).coeff (u + Finsupp.single 2 1) = 0 := by
          by_contra hnz
          rw [Polynomial.coeff_mul_C] at hnz
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp
            (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hnz))
          have hb' : b = Finsupp.single 1 1 := Finset.mem_singleton.mp (by
            simpa [MvPolynomial.support_X] using hb)
          have ha2 := (eqToR4_support_bounds (eqDX (G.coeff 1) + eqDY0 (G.coeff 0))
            (eqDX (G.coeff 1) + eqDY0 (G.coeff 0)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk)
            (fun k => by
              rw [Polynomial.coeff_add]
              exact (MvPolynomial.totalDegree_add _ _).trans
                (max_le (hdx_seed _ (hseed' 1) k) (hdy_seed _ (hseed' 0) k))) i).1 a ha
          have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) hab
          rw [hb'] at h2; simp [ha2.2.2.1] at h2
        have hz3 : (((eqToR4 (eqDY0 (G.coeff 1))) *
            Polynomial.C (MvPolynomial.X 1 ^ 2)).coeff i).coeff (u + Finsupp.single 2 1) = 0 := by
          by_contra hnz
          rw [Polynomial.coeff_mul_C] at hnz
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp
            (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hnz))
          have hb' : b = Finsupp.single 1 2 := Finset.mem_singleton.mp (by
            have hsq : (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) FX) ^ 2 =
                MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
              simp [MvPolynomial.monomial_eq, Finsupp.prod_single_index]
            rw [hsq] at hb; exact MvPolynomial.support_monomial_subset hb)
          have ha2 := (eqToR4_support_bounds (eqDY0 (G.coeff 1)) (eqDY0 (G.coeff 1)).natDegree s
            (fun _ hk => Polynomial.le_natDegree_of_ne_zero hk) (hdy_seed _ (hseed' 1)) i).1 a ha
          have h2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) hab
          rw [hb'] at h2; simp [ha2.2.2.1] at h2
        rw [hz1, hz2, hz3, zero_add, zero_add, zero_add,
          Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, MvPolynomial.coeff_mul_X',
          if_pos (by simp), add_tsub_cancel_right,
          show (2 : MvPolynomial (Fin 4) FX) = MvPolynomial.C 2 from rfl,
          MvPolynomial.coeff_C_mul] at hc
        exact mul_ne_zero h2ne_FX (MvPolynomial.mem_support_iff.mp hu) hc
      -- Handle `n = 0` (`g'Poly.natDegree = 0`) via `tinyCurve`!
      by_cases hn0 : n = 0
      · have hR_eq : R = g'Poly.coeff 0 ^ m := by
          dsimp only [R]; rw [hn0, Polynomial.resultant_zero_right_deg]
        have hcoeff0_ne : g'Poly.coeff 0 ≠ 0 := by
          intro h0; apply hg'_ne
          rw [Polynomial.eq_C_of_natDegree_eq_zero hn0, h0, map_zero]
        have hcoeff0_eval : eval31 G (g'Poly.coeff 0) = 0 := by
          rw [hR_eq, map_pow] at hR_vanish
          exact eq_zero_of_pow_eq_zero hR_vanish
        have hcoeff0_d3 : (g'Poly.coeff 0).degreeOf 3 ≤ s := by
          rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
          exact (hg'_supp 0 e he).2.2
        obtain ⟨c, hc⟩ := exists_nat_evZ1_ne_zero [g'Poly.coeff 0]
          (by intro P hP; simp only [List.mem_singleton] at hP; subst hP; exact hcoeff0_ne)
          (by simp; omega)
        let Qt := evZ1 c (g'Poly.coeff 0)
        have hQt_ne : Qt ≠ 0 := hc (g'Poly.coeff 0) (by simp)
        have hQt_tot : Qt.totalDegree ≤ 2 := by
          apply Finset.sup_le; intro e he
          obtain ⟨d, hd, h0, h1, h2⟩ := hevZ1_supp c _ e he
          have hb := (hg'_supp 0 d hd).1
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]; omega
        have hQt_d2_le : Qt.degreeOf 2 ≤ 1 := by
          rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
          obtain ⟨d, hd, _, _, h2⟩ := hevZ1_supp c _ e he
          have hb := (hg'_supp 0 d hd).2.1; omega
        have hQt_eval : evalQ0 G Qt = 0 :=
          evalQ0_evZ1_eq_zero hjac hd0 _ (hcoeff0_d3.trans_lt hs_p) hcoeff0_eval c
        have hQt_d2_pos : 1 ≤ Qt.degreeOf 2 := by
          by_contra hlt
          have h0 : Qt.degreeOf 2 = 0 := by omega
          exact evalQ0_ne_zero_of_degreeOf2_eq_zero hd0 hQt_ne h0
            (hQt_tot.trans_lt (by change 2 < 2130706433; decide)) hQt_eval
        have hQt_sep_ne : MvPolynomial.pderiv 2 Qt ≠ 0 := by
          obtain ⟨e, he, he2⟩ : ∃ e ∈ Qt.support, e 2 = 1 := by
            have hne : Qt.support.Nonempty := MvPolynomial.support_nonempty.mpr hQt_ne
            obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup Qt.support hne (fun e => e 2)
            have : Qt.degreeOf 2 = 1 := by omega
            exact ⟨e, he, by rw [← this, MvPolynomial.degreeOf_eq_sup]; exact hmax.symm⟩
          intro hz
          have hc' := congrArg (fun f : MvPolynomial (Fin 3) FX => f.coeff (e - Finsupp.single 2 1)) hz
          simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc'
          have hadd : e - Finsupp.single 2 1 + Finsupp.single 2 1 = e := by
            ext j; by_cases hj : j = 2
            · subst hj; simp [he2]
            · simp [hj]
          have h0 : (e - Finsupp.single 2 1 : Fin 3 →₀ ℕ) 2 = 0 := by simp [he2]
          rw [hadd, h0, Nat.cast_zero, zero_add, mul_one] at hc'
          exact MvPolynomial.mem_support_iff.mp he hc'
        have hQt_sep_d2 : (MvPolynomial.pderiv 2 Qt).degreeOf 2 = 0 := by
          have := degreeOf_pderiv_lt (by omega : 0 < Qt.degreeOf 2)
          omega
        have hQt_sep_tot : (MvPolynomial.pderiv 2 Qt).totalDegree < p := by
          have hle : (MvPolynomial.pderiv 2 Qt).totalDegree ≤ Qt.totalDegree := by
            apply Finset.sup_le; intro e he
            have hne : Qt.coeff (e + Finsupp.single 2 1) ≠ 0 := by
              intro h0; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
            have hb := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hb ⊢
            simp at hb; omega
          exact (hle.trans hQt_tot).trans_lt (by change 2 < 2130706433; decide)
        exact DegenerateCaseTight.tinyCurve Qt hQt_ne hQt_tot hQt_d2_pos hQt_d2_le hQt_eval
          (evalQ0_ne_zero_of_degreeOf2_eq_zero hd0 hQt_sep_ne hQt_sep_d2 hQt_sep_tot)
      -- Main case: `1 ≤ n ≤ s`!
      have hn_pos : 1 ≤ n := by omega
      -- Set up `gK3` irreducibility (for `P3 = disc` and `P4 = res(g0, g1)` nonvanishing):
      let K3 := FractionRing R3
      let inc3 : R3 →+* K3 := algebraMap R3 K3
      let g3 : Polynomial R3 := eJet G
      have hg3_irr : Irreducible g3 := (MulEquiv.irreducible_iff eJet).mpr hprime.irreducible
      have hg3_deg : g3.natDegree = m := by
        dsimp only [m]; rw [hg_eq, Polynomial.natDegree_map_eq_of_injective hins_inj]
      have hg3_prim : g3.IsPrimitive := hg3_irr.isPrimitive (by rw [hg3_deg]; omega)
      let gK3 : Polynomial K3 := g3.map inc3
      have hgK3_irr : Irreducible gK3 :=
        hg3_prim.irreducible_iff_irreducible_map_fraction_map.mp hg3_irr
      have hgK3_deg : gK3.natDegree = m := by
        rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R3 K3), hg3_deg]
      have hgK3_not_dvd_1 : ¬ (gK3 ∣ (toR3 (G.coeff 1)).map inc3) := by
        intro hdvd
        obtain ⟨r3, hr3⟩ := hg3_prim.dvd_of_fraction_map_dvd_fraction_map hdvd
        have hG_dvd : G ∣ Polynomial.C (G.coeff 1) := by
          refine ⟨eJet.symm r3, eJet.injective ?_⟩
          rw [map_mul, eJet.apply_symm_apply]
          have hC1 : eJet (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1) := by
            change jetToZ0 (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1)
            simp [jetToZ0, Polynomial.coe_eval₂RingHom]
          rw [hC1]; exact hr3
        have hC1_ne : Polynomial.C (G.coeff 1) ≠ 0 := Polynomial.C_ne_zero.mpr hG1_ne
        obtain ⟨u, hu⟩ := hG_dvd
        have hu_ne : u ≠ 0 := fun hz => hC1_ne (by rw [hu, hz, mul_zero])
        have hnd := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hprime.ne_zero hu_ne, hslope] at hnd
        omega
      -- Define the 4 bad polynomials `P1, P2, P3, P4 : MvPolynomial (Fin 4) FX`:
      let P1 := gPoly.leadingCoeff
      let P2 := g'Poly.leadingCoeff
      let P3 := Polynomial.resultant gPoly gPoly.derivative m (m - 1)
      let m0 := g0.natDegree
      let m1 := g1.natDegree
      let P4 := Polynomial.resultant g0 g1 m0 m1
      have hP1_ne : P1 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0; have : m = 0 := by dsimp only [m]; rw [h0, Polynomial.natDegree_zero]
        omega)
      have hP2_ne : P2 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg'_ne
      have hP3_ne : P3 ≠ 0 := by
        -- `gK3` is irreducible of degree `1 ≤ m ≤ s < p`, so `gK3.derivative ≠ 0` and coprime to `gK3`!
        have hm_ne : ((m : ℕ) : K3) ≠ 0 := by
          have hcharK3 : CharP K3 p :=
            charP_of_injective_ringHom (f := inc3.comp (MvPolynomial.C : FX →+* R3))
              ((IsFractionRing.injective R3 K3).comp (MvPolynomial.C_injective (σ := Fin 3) (R := FX))) p
          intro hm0
          have hdvd := (CharP.cast_eq_zero_iff K3 p m).mp hm0
          have := Nat.le_of_dvd hg_deg_pos hdvd; omega
        have hcast_m : ((m - 1 : ℕ) : K3) + 1 = (m : K3) := by
          calc ((m - 1 : ℕ) : K3) + 1 = (((m - 1 + 1 : ℕ) : K3)) := by push_cast; rfl
            _ = (m : K3) := congrArg Nat.cast (by omega)
        have hlc_ne : gK3.coeff m ≠ 0 := by
          rw [← hgK3_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hgK3_irr.ne_zero
        have hgK3_deriv_ne : gK3.derivative ≠ 0 := by
          intro h0
          have hc := congrArg (fun f : Polynomial K3 => f.coeff (m - 1)) h0
          rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
            show m - 1 + 1 = m by omega, hcast_m] at hc
          exact mul_ne_zero hlc_ne hm_ne hc
        have hdeg_deriv : gK3.derivative.natDegree = m - 1 := by
          have hle : gK3.derivative.natDegree ≤ m - 1 := by
            rw [← hgK3_deg]; exact Polynomial.natDegree_derivative_le gK3
          have hge : m - 1 ≤ gK3.derivative.natDegree := by
            apply Polynomial.le_natDegree_of_ne_zero
            rw [Polynomial.coeff_derivative, show m - 1 + 1 = m by omega, hcast_m]
            exact mul_ne_zero hlc_ne hm_ne
          omega
        have hcop : IsCoprime gK3 gK3.derivative := by
          apply hgK3_irr.coprime_iff_not_dvd.mpr
          intro hdvd
          have hle := Polynomial.natDegree_le_of_dvd hdvd hgK3_deriv_ne
          omega
        have hres_ne : Polynomial.resultant gK3 gK3.derivative m (m - 1) ≠ 0 := by
          rw [← hdeg_deriv, ← hgK3_deg]; exact Polynomial.resultant_ne_zero gK3 gK3.derivative hcop
        intro hP30
        apply hres_ne
        have hP3_img : insY2 (Polynomial.resultant g3 g3.derivative m (m - 1)) = P3 := by
          dsimp only [P3]; rw [hg_eq, Polynomial.derivative_map, Polynomial.resultant_map_map]
        have hR3_0 : Polynomial.resultant g3 g3.derivative m (m - 1) = 0 :=
          hins_inj (hP3_img.trans (hP30.trans (map_zero insY2).symm))
        have : Polynomial.resultant gK3 gK3.derivative m (m - 1) =
            inc3 (Polynomial.resultant g3 g3.derivative m (m - 1)) := by
          dsimp only [gK3]; rw [Polynomial.derivative_map, Polynomial.resultant_map_map]
        rw [this, hR3_0, map_zero]
      have hP4_ne : P4 ≠ 0 := by
        let f0 : Polynomial K3 := (toR3 (G.coeff 0)).map inc3
        let f1 : Polynomial K3 := (toR3 (G.coeff 1)).map inc3
        have hf0_ne : f0 ≠ 0 := by
          intro h0
          have ht0 : toR3 (G.coeff 0) = 0 :=
            Polynomial.map_injective inc3 (IsFractionRing.injective R3 K3) (by simpa [f0] using h0)
          apply hG0_ne
          have hC0 : eJet (Polynomial.C (G.coeff 0)) = toR3 (G.coeff 0) := by
            change jetToZ0 (Polynomial.C (G.coeff 0)) = toR3 (G.coeff 0)
            simp [jetToZ0, Polynomial.coe_eval₂RingHom]
          exact Polynomial.C_eq_zero.mp (eJet.injective (by rw [hC0, ht0, map_zero]))
        have hf1_ne : f1 ≠ 0 := by
          intro h0
          have ht1 : toR3 (G.coeff 1) = 0 :=
            Polynomial.map_injective inc3 (IsFractionRing.injective R3 K3) (by simpa [f1] using h0)
          apply hG1_ne
          have hC1 : eJet (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1) := by
            change jetToZ0 (Polynomial.C (G.coeff 1)) = toR3 (G.coeff 1)
            simp [jetToZ0, Polynomial.coe_eval₂RingHom]
          exact Polynomial.C_eq_zero.mp (eJet.injective (by rw [hC1, ht1, map_zero]))
        have hcop01 : IsCoprime f0 f1 := by
          apply EuclideanDomain.isCoprime_of_dvd (fun h => hf0_ne h.1)
          intro q hq_nu _ hq0 hq1
          have hgK3_eq : gK3 = f0 + f1 * Polynomial.C (inc3 (MvPolynomial.X 1)) := by
            have hG_eq : G = Polynomial.C (G.coeff 0) + Polynomial.X * Polynomial.C (G.coeff 1) := by
              apply Polynomial.ext; intro k
              match k with
              | 0 => simp
              | 1 => simp
              | k + 2 =>
                simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul,
                  show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte, zero_add]
                exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have heG : g3 = toR3 (G.coeff 0) + Polynomial.C (MvPolynomial.X 1) * toR3 (G.coeff 1) := by
              change jetToZ0 G = _
              rw [hG_eq, map_add, map_mul]
              simp [jetToZ0, R3, Polynomial.coe_eval₂RingHom]
            dsimp only [gK3, f0, f1]
            rw [heG, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
            ring
          have hq_dvd_g : q ∣ gK3 := by
            rw [hgK3_eq]; exact dvd_add hq0 (dvd_mul_of_dvd_left hq1 _)
          rcases hq_dvd_g with ⟨r, hr⟩
          rcases hgK3_irr.isUnit_or_isUnit hr with hu | hu
          · exact hq_nu hu
          · have hg_dvd_q : gK3 ∣ q := ⟨((hu.unit⁻¹ : (Polynomial K3)ˣ) : Polynomial K3), by
              rw [hr, mul_assoc]; simp⟩
            exact hgK3_not_dvd_1 (hg_dvd_q.trans hq1)
        have hm0_eq : f0.natDegree = m0 := by
          dsimp only [f0, m0, g0]
          rw [← hmap_eq, Polynomial.natDegree_map_eq_of_injective hins_inj,
            Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R3 K3)]
        have hm1_eq : f1.natDegree = m1 := by
          dsimp only [f1, m1, g1]
          rw [← hmap_eq, Polynomial.natDegree_map_eq_of_injective hins_inj,
            Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R3 K3)]
        have hres01_ne : Polynomial.resultant f0 f1 m0 m1 ≠ 0 := by
          rw [← hm0_eq, ← hm1_eq]; exact Polynomial.resultant_ne_zero f0 f1 hcop01
        intro hP40
        apply hres01_ne
        have hP4_img : insY2 (Polynomial.resultant (toR3 (G.coeff 0)) (toR3 (G.coeff 1)) m0 m1) = P4 := by
          dsimp only [P4, g0, g1]; rw [← hmap_eq, ← hmap_eq, Polynomial.resultant_map_map]
        have hR3_0 : Polynomial.resultant (toR3 (G.coeff 0)) (toR3 (G.coeff 1)) m0 m1 = 0 :=
          hins_inj (hP4_img.trans (hP40.trans (map_zero insY2).symm))
        have : Polynomial.resultant f0 f1 m0 m1 =
            inc3 (Polynomial.resultant (toR3 (G.coeff 0)) (toR3 (G.coeff 1)) m0 m1) := by
          dsimp only [f0, f1]; rw [Polynomial.resultant_map_map]
        rw [this, hR3_0, map_zero]
      -- Degree bounds in `z₁` (var 3) for `P1, P2, P3, P4`:
      have hP1_d3 : P1.degreeOf 3 ≤ s := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
        exact (hg_supp m e he).2.2
      have hP2_d3 : P2.degreeOf 3 ≤ s := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
        exact (hg'_supp n e he).2.2
      have hdg_supp (i : ℕ) (e : Fin 4 →₀ ℕ) (he : e ∈ (gPoly.derivative.coeff i).support) :
          e 0 + e 1 + e 2 ≤ 2 ∧ e 2 = 0 ∧ e 3 ≤ s := by
        rw [Polynomial.coeff_derivative] at he
        have he' : e ∈ (gPoly.coeff (i + 1)).support := by
          by_contra hnot
          exact MvPolynomial.mem_support_iff.mp he (by
            rw [show ((i : MvPolynomial (Fin 4) FX) + 1) = MvPolynomial.C ((i : FX) + 1) from by simp,
              mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnot, mul_zero])
        exact hg_supp (i + 1) e he'
      have hP3_d3 : P3.degreeOf 3 ≤ 2 * s ^ 2 := by
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 3
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        have hb := resultant_weight_le w gPoly gPoly.derivative m (m - 1) s s
          (fun i _ e he => (hg_supp i e he).2.2) (fun i _ e he => (hdg_supp i e he).2.2)
        rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
        have hm1 : m - 1 ≤ s := by omega
        exact (hb e he).trans (by nlinarith)
      have hP4_d3 : P4.degreeOf 3 ≤ 2 * s ^ 2 := by
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 3
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        have hb := resultant_weight_le w g0 g1 m0 m1 s s
          (fun i _ e he => (hg0_supp i e he).2.2.2) (fun i _ e he => (hg1_supp i e he).2.2.2)
        rw [MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
        have hm1 : m - 1 ≤ s := by omega
        exact (hb e he).trans (by nlinarith)
      -- Pick `c : ℕ` avoiding all 4 bad polynomials `P1, P2, P3, P4`!
      obtain ⟨c, hc⟩ := exists_nat_evZ1_ne_zero [P1, P2, P3, P4]
        (by intro Q hQ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
            rcases hQ with rfl | rfl | rfl | rfl <;> assumption)
        (by simp; omega)
      have hc1 : evZ1 c P1 ≠ 0 := hc P1 (by simp)
      have hc2 : evZ1 c P2 ≠ 0 := hc P2 (by simp)
      have hc3 : evZ1 c P3 ≠ 0 := hc P3 (by simp)
      have hc4 : evZ1 c P4 ≠ 0 := hc P4 (by simp)
      -- Specialization degrees:
      have hgC_deg : (gSpec c G).natDegree = m := by
        rw [← hevZ1_gPoly c]
        exact le_antisymm Polynomial.natDegree_map_le
          (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hc1))
      have hgC'_deg : (gSpecDeriv c G).natDegree = n := by
        rw [← hevZ1_g'Poly c]
        exact le_antisymm Polynomial.natDegree_map_le
          (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hc2))
      have hlc1_eq : (gSpec c G).leadingCoeff = evZ1 c P1 := by
        rw [Polynomial.leadingCoeff, hgC_deg, ← hevZ1_gPoly c, Polynomial.coeff_map]; rfl
      have hlc2_eq : (gSpecDeriv c G).leadingCoeff = evZ1 c P2 := by
        rw [Polynomial.leadingCoeff, hgC'_deg, ← hevZ1_g'Poly c, Polynomial.coeff_map]; rfl
      -- Degree bounds on `lc1, lc2, Rc, disc`:
      have hlc1_tot : (gSpec c G).leadingCoeff.totalDegree ≤ 2 := by
        rw [hlc1_eq]; apply Finset.sup_le; intro e he
        obtain ⟨d, hd, h0, h1, h2⟩ := hevZ1_supp c P1 e he
        have hb := (hg_supp m d hd).1
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]; omega
      have hlc1_d2 : (gSpec c G).leadingCoeff.degreeOf 2 = 0 := by
        rw [hlc1_eq, degreeOf_eq_zero_iff_support]; intro e he
        obtain ⟨d, hd, _, _, h2⟩ := hevZ1_supp c P1 e he
        have hb := (hg_supp m d hd).2.1; omega
      have hlc2_tot : (gSpecDeriv c G).leadingCoeff.totalDegree ≤ 2 := by
        rw [hlc2_eq]; apply Finset.sup_le; intro e he
        obtain ⟨d, hd, h0, h1, h2⟩ := hevZ1_supp c P2 e he
        have hb := (hg'_supp n d hd).1
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]; omega
      have hlc2_d2 : (gSpecDeriv c G).leadingCoeff.degreeOf 2 ≤ 1 := by
        rw [hlc2_eq, MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
        obtain ⟨d, hd, _, _, h2⟩ := hevZ1_supp c P2 e he
        have hb := (hg'_supp n d hd).2.1; omega
      -- If `evalQ0 G (gSpecDeriv c G).leadingCoeff = 0`, we immediately get `tinyCurve`!
      by_cases hlc2_ev : evalQ0 G (gSpecDeriv c G).leadingCoeff = 0
      · let Qt := (gSpecDeriv c G).leadingCoeff
        have hQt_ne : Qt ≠ 0 := by dsimp only [Qt]; rw [hlc2_eq]; exact hc2
        have hQt_d2_pos : 1 ≤ Qt.degreeOf 2 := by
          by_contra hlt
          have h0 : Qt.degreeOf 2 = 0 := by omega
          exact evalQ0_ne_zero_of_degreeOf2_eq_zero hd0 hQt_ne h0
            (hlc2_tot.trans_lt (by change 2 < 2130706433; decide)) hlc2_ev
        have hQt_sep_ne : MvPolynomial.pderiv 2 Qt ≠ 0 := by
          obtain ⟨e, he, he2⟩ : ∃ e ∈ Qt.support, e 2 = 1 := by
            have hne : Qt.support.Nonempty := MvPolynomial.support_nonempty.mpr hQt_ne
            obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup Qt.support hne (fun e => e 2)
            have : Qt.degreeOf 2 = 1 := by dsimp only [Qt] at hQt_d2_pos ⊢; omega
            exact ⟨e, he, by rw [← this, MvPolynomial.degreeOf_eq_sup]; exact hmax.symm⟩
          intro hz
          have hc' := congrArg (fun f : MvPolynomial (Fin 3) FX => f.coeff (e - Finsupp.single 2 1)) hz
          simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero, Finsupp.zero_apply] at hc'
          have hadd : e - Finsupp.single 2 1 + Finsupp.single 2 1 = e := by
            ext j; by_cases hj : j = 2
            · subst hj; simp [he2]
            · simp [hj]
          have h0 : (e - Finsupp.single 2 1 : Fin 3 →₀ ℕ) 2 = 0 := by simp [he2]
          rw [hadd, h0, Nat.cast_zero, zero_add, mul_one] at hc'
          exact MvPolynomial.mem_support_iff.mp he hc'
        have hQt_sep_d2 : (MvPolynomial.pderiv 2 Qt).degreeOf 2 = 0 := by
          have := degreeOf_pderiv_lt (by omega : 0 < Qt.degreeOf 2)
          dsimp only [Qt] at this ⊢; omega
        have hQt_sep_tot : (MvPolynomial.pderiv 2 Qt).totalDegree < p := by
          have hle : (MvPolynomial.pderiv 2 Qt).totalDegree ≤ Qt.totalDegree := by
            apply Finset.sup_le; intro e he
            have hne : Qt.coeff (e + Finsupp.single 2 1) ≠ 0 := by
              intro h0; exact MvPolynomial.mem_support_iff.mp he (by rw [MvPolynomial.coeff_pderiv, h0, zero_mul])
            have hb := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hb ⊢
            simp at hb; omega
          exact (hle.trans hlc2_tot).trans_lt (by change 2 < 2130706433; decide)
        exact DegenerateCaseTight.tinyCurve Qt hQt_ne hlc2_tot hQt_d2_pos hlc2_d2 hlc2_ev
          (evalQ0_ne_zero_of_degreeOf2_eq_zero hd0 hQt_sep_ne hQt_sep_d2 hQt_sep_tot)
      -- Otherwise `evalQ0 G lc2 ≠ 0` → `phantomOneSeed`!
      have hRc_eq : Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n = evZ1 c R := by
        dsimp only [R]; rw [← hevZ1_gPoly c, ← hevZ1_g'Poly c, Polynomial.resultant_map_map]
      have hR_y012 : ∀ e ∈ R.support, e 0 + e 1 + e 2 ≤ 4 * s := by
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 0 + e 1 + e 2
            map_zero' := by simp
            map_add' := fun _ _ => by simp; omega }
        have hb := resultant_weight_le w gPoly g'Poly m n 2 2
          (fun i _ e he => (hg_supp i e he).1) (fun i _ e he => (hg'_supp i e he).1)
        intro e he; exact (hb e he).trans (by omega)
      have hR_d2 : R.degreeOf 2 ≤ s := by
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 2
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        have hb := resultant_weight_le w gPoly g'Poly m n 0 1
          (fun i _ e he => le_of_eq (hg_supp i e he).2.1) (fun i _ e he => (hg'_supp i e he).2.1)
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.sup_le fun e he => (hb e he).trans (by omega)
      have hR_d3 : R.degreeOf 3 ≤ 2 * s ^ 2 := by
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 3
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        have hb := resultant_weight_le w gPoly g'Poly m n s s
          (fun i _ e he => (hg_supp i e he).2.2) (fun i _ e he => (hg'_supp i e he).2.2)
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.sup_le fun e he => (hb e he).trans (by nlinarith)
      have hRc_tot : (Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n).totalDegree ≤ 4 * s := by
        rw [hRc_eq]; apply Finset.sup_le; intro e he
        obtain ⟨d, hd, h0, h1, h2⟩ := hevZ1_supp c R e he
        have hb := hR_y012 d hd
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]; omega
      have hRc_d2 : (Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n).degreeOf 2 ≤ s := by
        rw [hRc_eq, MvPolynomial.degreeOf_eq_sup]; apply Finset.sup_le; intro e he
        obtain ⟨d, hd, _, _, h2⟩ := hevZ1_supp c R e he
        have hb := (le_degreeOf_of_mem_support 2 hd).trans hR_d2; omega
      have hRc_eval : evalQ0 G (Polynomial.resultant (gSpec c G) (gSpecDeriv c G) m n) = 0 := by
        rw [hRc_eq]; exact evalQ0_evZ1_eq_zero hjac hd0 R (by nlinarith) hR_vanish c
      have hdisc_eq : Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1) = evZ1 c P3 := by
        dsimp only [P3]; rw [← hevZ1_gPoly c, Polynomial.derivative_map, Polynomial.resultant_map_map]
      have hdisc_tot : (Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)).totalDegree ≤ 4 * s - 2 := by
        rw [hdisc_eq]; apply Finset.sup_le; intro e he
        obtain ⟨d, hd, h0, h1, h2⟩ := hevZ1_supp c P3 e he
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 0 + e 1 + e 2
            map_zero' := by simp
            map_add' := fun _ _ => by simp; omega }
        have hb := resultant_weight_le w gPoly gPoly.derivative m (m - 1) 2 2
          (fun i _ u hu => (hg_supp i u hu).1) (fun i _ u hu => (hdg_supp i u hu).1) d hd
        change d 0 + d 1 + d 2 ≤ (m - 1) * 2 + m * 2 at hb
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]; omega
      have hdisc_d2 : (Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)).degreeOf 2 = 0 := by
        rw [hdisc_eq, degreeOf_eq_zero_iff_support]; intro e he
        obtain ⟨d, hd, _, _, h2⟩ := hevZ1_supp c P3 e he
        let w : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun e => e 2
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        have hb := resultant_weight_le w gPoly gPoly.derivative m (m - 1) 0 0
          (fun i _ u hu => le_of_eq (hg_supp i u hu).2.1) (fun i _ u hu => le_of_eq (hdg_supp i u hu).2.1) d hd
        change d 2 ≤ (m - 1) * 0 + m * 0 at hb; omega
      have hlc1_ev_ne : evalQ0 G (gSpec c G).leadingCoeff ≠ 0 :=
        evalQ0_ne_zero_of_degreeOf2_eq_zero hd0 (hlc1_eq.symm ▸ hc1) hlc1_d2
          (hlc1_tot.trans_lt (by change 2 < 2130706433; decide))
      have hdisc_ev_ne : evalQ0 G (Polynomial.resultant (gSpec c G) (gSpec c G).derivative m (m - 1)) ≠ 0 :=
        evalQ0_ne_zero_of_degreeOf2_eq_zero hd0 (hdisc_eq.symm ▸ hc3) hdisc_d2
          (hdisc_tot.trans_lt (by
            have : 4 * s ≤ 4 * s ^ 2 + 2 * s := by nlinarith
            omega))
      -- Extract univariate `U₀ : Polynomial FX` from `evZ1 c P4`:
      let toY0 : MvPolynomial (Fin 3) FX →+* Polynomial FX :=
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0]
      let U₀ : Polynomial FX := toY0 (evZ1 c P4)
      have hP4_only_y0 : ∀ e ∈ (evZ1 c P4).support, e 0 ≤ 3 * s ∧ e 1 = 0 ∧ e 2 = 0 := by
        intro e he
        obtain ⟨d, hd, h0, h1, h2⟩ := hevZ1_supp c P4 e he
        let w0 : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun u => u 0
            map_zero' := by simp
            map_add' := fun _ _ => by simp }
        let w12 : (Fin 4 →₀ ℕ) →+ ℕ :=
          { toFun := fun u => u 1 + u 2
            map_zero' := by simp
            map_add' := fun _ _ => by simp; omega }
        have hb0 := resultant_weight_le w0 g0 g1 m0 m1 2 1
          (fun i _ u hu => (hg0_supp i u hu).1) (fun i _ u hu => (hg1_supp i u hu).1) d hd
        have hb12 := resultant_weight_le w12 g0 g1 m0 m1 0 0
          (fun i _ u hu => by have := hg0_supp i u hu; change u 1 + u 2 ≤ 0; omega)
          (fun i _ u hu => by have := hg1_supp i u hu; change u 1 + u 2 ≤ 0; omega) d hd
        change d 0 ≤ m1 * 2 + m0 * 1 at hb0
        change d 1 + d 2 ≤ m1 * 0 + m0 * 0 at hb12
        omega
      have hU0_lift : U₀.eval₂ MvPolynomial.C (MvPolynomial.X 0) = evZ1 c P4 := by
        dsimp only [U₀]
        conv_rhs => rw [(evZ1 c P4).as_sum]
        conv_lhs =>
          rw [(evZ1 c P4).as_sum, map_sum, ← Polynomial.coe_eval₂RingHom, map_sum]
        apply Finset.sum_congr rfl; intro e he
        have hb := hP4_only_y0 e he
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three,
          hb.2.1, hb.2.2, pow_zero, pow_zero, mul_one, mul_one]
        simp [toY0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
          Polynomial.eval₂_C, Polynomial.eval₂_X]
      have hU0_ne : U₀ ≠ 0 := fun h0 => hc4 (by rw [← hU0_lift, h0, Polynomial.eval₂_zero])
      have hU0_deg : U₀.natDegree ≤ 3 * s := by
        dsimp only [U₀]
        rw [(evZ1 c P4).as_sum, map_sum]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun e he => ?_)
        have hb := hP4_only_y0 e he
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three,
          hb.2.1, hb.2.2, pow_zero, pow_zero, mul_one, mul_one]
        simp only [map_mul, map_pow, toY0, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_zero]
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hb.1
      have hU0_comb : ∃ a b : Polynomial (MvPolynomial (Fin 3) FX),
          a * eq1ToR3 (specEqn c (G.coeff 0)) + b * eq1ToR3 (specEqn c (G.coeff 1)) =
            Polynomial.C (U₀.eval₂ MvPolynomial.C (MvPolynomial.X 0)) := by
        rw [hU0_lift]
        by_cases h01 : 0 < m0 ∨ 0 < m1
        · obtain ⟨a4, b4, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
            g0 g1 le_rfl le_rfl (by rcases h01 with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
          refine ⟨a4.map (evZ1 c), b4.map (evZ1 c), ?_⟩
          have hbez' : a4 * g0 + b4 * g1 = Polynomial.C P4 := by
            rw [mul_comm a4 g0, mul_comm b4 g1]; exact hbez
          have hm := congrArg (Polynomial.map (evZ1 c)) hbez'
          simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hm
          rw [show g0.map (evZ1 c) = eq1ToR3 (specEqn c (G.coeff 0)) from map_evZ1_eqToR4 c (G.coeff 0),
            show g1.map (evZ1 c) = eq1ToR3 (specEqn c (G.coeff 1)) from map_evZ1_eqToR4 c (G.coeff 1)] at hm
          exact hm
        · have hm0 : m0 = 0 := by omega
          have hm1 : m1 = 0 := by omega
          have hP4_one : P4 = 1 := by
            dsimp only [P4]; rw [hm0, hm1, Polynomial.resultant_zero_left_deg, pow_zero]
          -- Wait: if `m0 = 0` and `m1 = 0`, then `g0` and `g1` have `z₀`-degree `0`, contradicting `0 < m`!
          exfalso
          have hg_deg0 : m = 0 := by
            apply Nat.eq_zero_of_le_zero
            apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro i hi
            dsimp only [gPoly]
            rw [Polynomial.coeff_add, Polynomial.coeff_mul_C,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g0.natDegree < i),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g1.natDegree < i)]
            simp
          omega
      exact DegenerateCaseTight.phantomOneSeed c m n U₀ hg_deg_pos hg_deg_le hn_pos hg'_deg_le
        hgC_deg hgC'_deg hRc_tot hRc_d2 hRc_eval hlc1_tot hlc1_d2 hlc1_ev_ne
        hlc2_tot hlc2_d2 hlc2_ev hdisc_tot hdisc_d2 hdisc_ev_ne hU0_ne hU0_deg hU0_comb

end

end Koala6971.Order2

