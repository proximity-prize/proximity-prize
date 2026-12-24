import ProximityPrize.SubmissionLower.Bezout4Cap7014
import ProximityPrize.SubmissionLower.Far7000Chart

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Static Differential Curve, Lower-Order, Moving-Value, and Special-Component Bounds (`StaticDiff7000.lean`)

Provides the elementary algebraic and differential shift-counting bounds in `Poly4 = K_X[Y, Z, E, z]`
(`0 = Y, 1 = Z, 2 = E, 3 = z`) needed by the two-donor cascade on `216 ≤ m ≤ 4527` at `T = 178818`:

1. **Base-field derivation `dX : BaseField → BaseField`** and ordinary-jet differential operators
   `D_h`, separant `S = ∂_{Y_h} R'`, flow operator `V = S D_h + B_1 ∂_{Y_h}`, derivative numerators
   `B_j` (`HasCap4 B_j (2j • P, 0)`), and Taylor evaluation cuts `Q_i` (`HasCap4 Q_i (2k • P, 0)`).
2. **Double-counting incidence lemma (`incidence_bound`)** for polynomials of degree `≤ k < T`
   matching one fixed word `M.word` on `≥ T` of `n` nodes.
3. **Elementary static curve bound (`static_curve_count`):** `|Γ_C| ≤ C_stat * curveDeg4 C (P, 0)`
   with `C_stat k = max (4 * k) (2 + ceil (2 * k * (n - T) / (T - k)))`, using `S = 0` plus
   reference-shift Taylor cuts `Q_i` on `I_0ᶜ`.
4. **Static lower-order (`E`-free) bound (`static_lower_count`):** `|Γ| ≤ c_p * d_0^2`.
5. **Moving value equation bound (`moving_value_count`):** `|Γ| ≤ a + p7000 * d` via second-pole
   root specialization, nonconstant Mobius substitution, and Frobenius graph `v = z^p`.
6. **Special surfaces & curves overhead (`O_0(x)`):** vertical surfaces, algebraic-`Y` surfaces,
   1D-jet-image product surfaces, vertical curves, and constant-value curves.
-/

namespace Koala7000.StaticDiff

open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5
  ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
  dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise

noncomputable section

noncomputable local instance : CommRing Poly4 := inferInstance

/-! ### 1. Constants, `z`-Free Support, and Static Jet Point -/

abbrev T7000 : ℕ := 178818
abbrev n7000 : ℕ := 262144
abbrev b7000 : ℕ := 131071

/-- Static curve constant `C_stat(k) = max(4k, 2 + ceil(2k(n - T)/(T - k)))` at `T = 178818`. -/
def Cstat (k : ℕ) : ℕ :=
  max (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k))

/-- Static surface constant `c_s(k) = (k + 1) * C_stat(k)`. -/
def csConst (k : ℕ) : ℕ := (k + 1) * Cstat k

/-- Static lower-order and 1D-jet-image product-surface constant `c_p(k)`. -/
def cpConst (k : ℕ) : ℕ :=
  max 587255 (max (4 * k) (12 + ((2 * k + 8) * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k)))

lemma Cstat_le_cpConst (k : ℕ) (hk : k < T7000) : Cstat k ≤ cpConst k := by
  unfold Cstat cpConst
  have hden : 0 < T7000 - k := by omega
  have hnum : 2 * k * (n7000 - T7000) + (T7000 - k) - 1 ≤
      (2 * k + 8) * (n7000 - T7000) + (T7000 - k) - 1 := by
    have : 2 * k * (n7000 - T7000) ≤ (2 * k + 8) * (n7000 - T7000) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hdiv := Nat.div_le_div_right (c := T7000 - k) hnum
  omega

/-- A polynomial in `Poly4` is `z`-free if variable `3 = z` does not appear in its support. -/
def IsZFree (f : Poly4) : Prop := ∀ m ∈ f.support, m 3 = 0

lemma isZFree_of_hasCap4 {P : Cap4} {f : Poly4} (hf : HasCap4 f (P, 0)) : IsZFree f :=
  fun m hm => Nat.eq_zero_of_le_zero (hf m hm).1

lemma isZFree_zero : IsZFree 0 := by intro m hm; simp at hm
lemma isZFree_C (c : BaseField) : IsZFree (MvPolynomial.C c) := by
  intro m hm
  have := MvPolynomial.support_C_subset hm
  rw [Finset.mem_singleton] at this; subst this; rfl

lemma isZFree_add {f g : Poly4} (hf : IsZFree f) (hg : IsZFree g) : IsZFree (f + g) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hf m h
  · exact hg m h

lemma isZFree_neg {f : Poly4} (hf : IsZFree f) : IsZFree (-f) := by
  intro m hm; rw [MvPolynomial.support_neg] at hm; exact hf m hm

lemma isZFree_sub {f g : Poly4} (hf : IsZFree f) (hg : IsZFree g) : IsZFree (f - g) := by
  rw [sub_eq_add_neg]; exact isZFree_add hf (isZFree_neg hg)

lemma isZFree_mul {f g : Poly4} (hf : IsZFree f) (hg : IsZFree g) : IsZFree (f * g) := by
  intro m hm
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  simp [hf m1 hm1, hg m2 hm2]

lemma isZFree_pow {f : Poly4} (hf : IsZFree f) (r : ℕ) : IsZFree (f ^ r) := by
  induction r with
  | zero => simpa using isZFree_C 1
  | succ r ih => rw [pow_succ]; exact isZFree_mul ih hf

lemma isZFree_pderiv {f : Poly4} (hf : IsZFree f) (j : Fin 4) :
    IsZFree (MvPolynomial.pderiv j f) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : f.coeff (m + Finsupp.single j 1) ≠ 0 := by
    intro h0; exact hm (by simp [h0])
  have h3 := hf _ (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Finsupp.add_apply] at h3
  omega

/-- Static jet point `(sL, sL', hasse2 sL, 0) ∈ BaseField^4` of a retained shift `γ`. -/
def staticJetPoint {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, ι (hasse2 sL), 0]

lemma eval_staticJetPoint_eq_jetPoint {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) {f : Poly4} (hf : IsZFree f) :
    MvPolynomial.eval (staticJetPoint M F γ) f = MvPolynomial.eval (jetPoint M F γ) f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ =>
    have h3 : m ⟨3, by decide⟩ = 0 := hf m hm
    rw [h3, pow_zero, pow_zero]

lemma staticJetPoint_injOn {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) : Set.InjOn (staticJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [staticJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)

lemma jetPoint_injOn {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) : Set.InjOn (jetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [jetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)

lemma label_injective {h : ℕ} {u del} (M : P1.ModelAt h u del) : Function.Injective M.label := by
  intro a b hab
  unfold P1.ModelAt.label at hab
  exact sub_left_inj.mp hab

/-- Generic degree-`≤ k` polynomial family matching `w : I → K` on `≥ T7000` nodes. -/
structure ScalarFam {α : Type*} (k : ℕ) (w : I → K) (Γ : Finset α) where
  scalar : α → Polynomial K
  distinct : Set.InjOn scalar (Γ : Set α)
  deg_le : ∀ γ ∈ Γ, (scalar γ).natDegree ≤ k
  hits : ∀ γ ∈ Γ, T7000 ≤ (Finset.univ.filter fun i : I => (scalar γ).eval (node i) = w i).card

def ScalarFam.ofModel {h : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) : ScalarFam (b7000 + M.overhead.toNat) M.word Γ where
  scalar := F.scalar
  distinct := F.distinct
  deg_le := fun γ hγ => by
    rcases (F.mark γ hγ).scalar_degree with h0 | hle
    · simp [h0]
    · have hk_eq : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  hits := fun γ hγ =>
    (F.mark γ hγ).bad.agreement.trans (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F.mark γ hγ).scalar_hits i hi⟩)

def staticJetPointS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (γ : α) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, ι (hasse2 sL), 0]

lemma staticJetPointS_injOn {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) : Set.InjOn (staticJetPointS F) (Γ : Set α) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [staticJetPointS, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)

/-! ### 2. `BaseField` Derivation `dX` and Polynomial Chain Rule -/

lemma natCast_ne_zero_baseField {r : ℕ} (hpos : 0 < r) (hlt : r < p7000) :
    (r : BaseField) ≠ 0 := by
  have : CharP L K1.p := charP_of_injective_ringHom (algebraMap K L).injective K1.p
  have : CharP (Polynomial L) K1.p := charP_of_injective_ringHom Polynomial.C_injective K1.p
  have : CharP BaseField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial L) BaseField) K1.p
  intro h0
  have hdvd : K1.p ∣ r := (CharP.cast_eq_zero_iff BaseField K1.p r).mp h0
  have hp : K1.p = p7000 := rfl
  have hle := Nat.le_of_dvd hpos hdvd
  omega

lemma two_ne_zero_baseField : (2 : BaseField) ≠ 0 := by
  simpa using natCast_ne_zero_baseField (r := 2) (by decide) (by unfold p7000; omega)

lemma factorial_ne_zero_baseField {r : ℕ} (hlt : r < p7000) :
    ((r.factorial : ℕ) : BaseField) ≠ 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (natCast_ne_zero_baseField (Nat.succ_pos r) hlt) (ih (by omega))

/-- Canonical `L`-derivation `d/dX` on `BaseField = FractionRing (Polynomial L)`. -/
def dX (x : BaseField) : BaseField :=
  Localization.liftOn x (fun (a : Polynomial L) (b : nonZeroDivisors (Polynomial L)) =>
    (algebraMap (Polynomial L) BaseField a.derivative * algebraMap (Polynomial L) BaseField b.1 -
     algebraMap (Polynomial L) BaseField a * algebraMap (Polynomial L) BaseField b.1.derivative) /
    (algebraMap (Polynomial L) BaseField b.1) ^ 2) <| by
    intro a1 a2 b1 b2 heq
    have hb1 : algebraMap (Polynomial L) BaseField b1.1 ≠ 0 := by
      simp [nonZeroDivisors.ne_zero b1.2]
    have hb2 : algebraMap (Polynomial L) BaseField b2.1 ≠ 0 := by
      simp [nonZeroDivisors.ne_zero b2.2]
    have hcross : a1 * b2.1 = a2 * b1.1 := by
      have h1 := Localization.r_iff_exists.mp heq
      obtain ⟨c, hc⟩ := h1
      have hc0 : (c : Polynomial L) ≠ 0 := nonZeroDivisors.ne_zero c.2
      exact mul_left_cancel₀ hc0 (by linear_combination hc)
    have hder := congrArg Polynomial.derivative hcross
    simp only [Polynomial.derivative_mul] at hder
    have hderF := congrArg (algebraMap (Polynomial L) BaseField) hder
    have hcrossF := congrArg (algebraMap (Polynomial L) BaseField) hcross
    simp only [map_add, map_mul] at hderF hcrossF
    rw [div_eq_div_iff (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2)]
    linear_combination
      algebraMap (Polynomial L) BaseField b1.1 * algebraMap (Polynomial L) BaseField b2.1 * hderF -
      (algebraMap (Polynomial L) BaseField b1.1 * algebraMap (Polynomial L) BaseField b2.1.derivative +
       algebraMap (Polynomial L) BaseField b2.1 * algebraMap (Polynomial L) BaseField b1.1.derivative) * hcrossF

lemma dX_mk (a : Polynomial L) (b : nonZeroDivisors (Polynomial L)) :
    dX (Localization.mk a b) =
      (algebraMap (Polynomial L) BaseField a.derivative * algebraMap (Polynomial L) BaseField b.1 -
       algebraMap (Polynomial L) BaseField a * algebraMap (Polynomial L) BaseField b.1.derivative) /
      (algebraMap (Polynomial L) BaseField b.1) ^ 2 :=
  Localization.liftOn_mk _ _ a b

lemma dX_algebraMap (a : Polynomial L) :
    dX (algebraMap (Polynomial L) BaseField a) = algebraMap (Polynomial L) BaseField a.derivative := by
  have hmk : algebraMap (Polynomial L) BaseField a = Localization.mk a 1 :=
    (Localization.mk_one_eq_algebraMap a).symm
  rw [hmk, dX_mk]
  simp

lemma dX_zero : dX 0 = 0 := by
  simpa using dX_algebraMap 0

lemma dX_one : dX 1 = 0 := by
  simpa using dX_algebraMap 1

lemma dX_C (c : L) : dX (algebraMap (Polynomial L) BaseField (Polynomial.C c)) = 0 := by
  rw [dX_algebraMap, Polynomial.derivative_C, map_zero]

lemma dX_add (x y : BaseField) : dX (x + y) = dX x + dX y := by
  refine Localization.induction_on₂ x y (fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_)
  rw [Localization.add_mk, dX_mk, dX_mk, dX_mk]
  have hb1 : algebraMap (Polynomial L) BaseField b1.1 ≠ 0 := by
    simp [nonZeroDivisors.ne_zero b1.2]
  have hb2 : algebraMap (Polynomial L) BaseField b2.1 ≠ 0 := by
    simp [nonZeroDivisors.ne_zero b2.2]
  simp only [Submonoid.coe_mul, Polynomial.derivative_mul,
    map_add, map_mul]
  field_simp [hb1, hb2]
  ring

lemma dX_mul (x y : BaseField) : dX (x * y) = dX x * y + x * dX y := by
  refine Localization.induction_on₂ x y (fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_)
  rw [Localization.mk_mul, dX_mk, dX_mk, dX_mk]
  have hb1 : algebraMap (Polynomial L) BaseField b1.1 ≠ 0 := by
    simp [nonZeroDivisors.ne_zero b1.2]
  have hb2 : algebraMap (Polynomial L) BaseField b2.1 ≠ 0 := by
    simp [nonZeroDivisors.ne_zero b2.2]
  have hmk1 : Localization.mk a1 b1 = algebraMap (Polynomial L) BaseField a1 / algebraMap (Polynomial L) BaseField b1.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  have hmk2 : Localization.mk a2 b2 = algebraMap (Polynomial L) BaseField a2 / algebraMap (Polynomial L) BaseField b2.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [hmk1, hmk2]
  simp only [Submonoid.coe_mul, Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hb1, hb2]
  ring

lemma dX_neg (x : BaseField) : dX (-x) = -dX x := by
  have h := dX_add x (-x)
  rw [add_neg_cancel, dX_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma dX_sub (x y : BaseField) : dX (x - y) = dX x - dX y := by
  rw [sub_eq_add_neg, dX_add, dX_neg, ← sub_eq_add_neg]

lemma dX_pow (x : BaseField) (n : ℕ) : dX (x ^ n) = (n : BaseField) * x ^ (n - 1) * dX x := by
  induction n with
  | zero => simp [dX_one]
  | succ n ih =>
    rw [pow_succ, dX_mul, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      rw [pow_succ x m]
      ring

/-- Coefficientwise `X`-partial derivative `∂_X : Poly4 → Poly4`. -/
def pderivX (f : Poly4) : Poly4 :=
  ∑ m ∈ f.support, MvPolynomial.monomial m (dX (f.coeff m))

lemma coeff_pderivX (f : Poly4) (m : Fin 4 →₀ ℕ) :
    (pderivX f).coeff m = dX (f.coeff m) := by
  classical
  unfold pderivX
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, dX_zero]
    · intro b hb; simp [show b ≠ m from fun h => hm (h ▸ hb)]

lemma support_pderivX_subset (f : Poly4) : (pderivX f).support ⊆ f.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pderivX] at hm
  rw [MvPolynomial.mem_support_iff]
  intro h0; exact hm (by rw [h0, dX_zero])

lemma pderivX_zero : pderivX 0 = 0 := by ext m; simp [coeff_pderivX, dX_zero]
lemma pderivX_C (c : BaseField) : pderivX (MvPolynomial.C c) = MvPolynomial.C (dX c) := by
  ext m; rw [coeff_pderivX, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp [dX_zero]
lemma pderivX_X (i : Fin 4) : pderivX (MvPolynomial.X i) = 0 := by
  ext m; rw [coeff_pderivX, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero]
  split_ifs <;> simp [dX_one, dX_zero]
lemma pderivX_add (f g : Poly4) : pderivX (f + g) = pderivX f + pderivX g := by
  ext m; simp [coeff_pderivX, dX_add]
lemma pderivX_neg (f : Poly4) : pderivX (-f) = -pderivX f := by
  ext m; simp [coeff_pderivX, dX_neg]
lemma pderivX_sub (f g : Poly4) : pderivX (f - g) = pderivX f - pderivX g := by
  ext m; simp [coeff_pderivX, dX_sub]
lemma pderivX_mul (f g : Poly4) : pderivX (f * g) = pderivX f * g + f * pderivX g := by
  ext m
  rw [coeff_pderivX]
  change dX ((f * g).coeff m) = (pderivX f * g).coeff m + (f * pderivX g).coeff m
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have hdSum : ∀ (s : Finset ((Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ))) (h : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) → BaseField),
      dX (∑ x ∈ s, h x) = ∑ x ∈ s, dX (h x) := by
    intro s h
    induction s using Finset.induction_on with
    | empty => simp [dX_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, dX_add, ih, Finset.sum_insert ha]
  rw [hdSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dX_mul, coeff_pderivX, coeff_pderivX]

lemma hasCap4_pderivX {c : Class4} {f : Poly4} (hf : HasCap4 f c) : HasCap4 (pderivX f) c :=
  fun m hm => hf m (support_pderivX_subset f hm)

lemma isZFree_pderivX {f : Poly4} (hf : IsZFree f) : IsZFree (pderivX f) :=
  fun m hm => hf m (support_pderivX_subset f hm)

/-- Chain rule for `dX (MvPolynomial.eval x f)` on any point `x : Fin 4 → BaseField`. -/
lemma dX_eval (x : Fin 4 → BaseField) (f : Poly4) :
    dX (MvPolynomial.eval x f) =
      MvPolynomial.eval x (pderivX f) +
        ∑ i : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv i f) * dX (x i) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pderivX_C]
  | add p q hp hq =>
    rw [map_add, dX_add, hp, hq, pderivX_add, map_add]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval_X, dX_mul, hp, pderivX_mul, pderivX_X, mul_zero, add_zero,
      map_mul, MvPolynomial.eval_X]
    have hpi : ∑ j : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
        MvPolynomial.eval x p * dX (x i) +
        (∑ j : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j)) * x i := by
      rw [Finset.sum_mul]
      have hsplit : ∀ j : Fin 4,
          MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
          MvPolynomial.eval x p * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i)) * dX (x j) +
            MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j) * x i := fun j => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [MvPolynomial.pderiv_X]
      · intro j _ hji
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hji), map_zero, mul_zero, zero_mul]
      · simp
    rw [hpi]; ring

/-- Helper: `2 * hasse2 sL = sL.derivative.derivative` in `Polynomial L`. -/
lemma two_mul_hasse2 (g : Polynomial L) :
    (2 : Polynomial L) * hasse2 g = g.derivative.derivative := by
  ext m
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  have h2 : ((2 : Polynomial L) * hasse2 g).coeff m = (2 : L) * (hasse2 g).coeff m := by
    rw [show (2 : Polynomial L) = Polynomial.C (2 : L) from (Polynomial.C_ofNat 2).symm, Polynomial.coeff_C_mul]
  rw [h2]
  have hhasse : (hasse2 g).coeff m = (((m + 2).choose 2 : ℕ) : L) * g.coeff (m + 2) := by
    change (Polynomial.hasseDeriv 2 g).coeff m = _
    rw [Polynomial.hasseDeriv_coeff]
  rw [hhasse]
  have hch : 2 * (m + 2).choose 2 = (m + 1) * (m + 2) := by
    have h1 := Nat.choose_two_right (m + 2)
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub] at h1
    have h2dvd : 2 ∣ (m + 2) * (m + 1) := by
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (m + 1)).two_dvd
    rw [h1, Nat.mul_div_cancel' h2dvd, Nat.mul_comm]
  have hchL : (2 : L) * (((m + 2).choose 2 : ℕ) : L) = ((m + 1 : ℕ) : L) * ((m + 2 : ℕ) : L) := by
    have := congrArg (Nat.cast (R := L)) hch
    simpa [Nat.cast_mul, Nat.cast_ofNat] using this
  calc (2 : L) * ((((m + 2).choose 2 : ℕ) : L) * g.coeff (m + 2))
      = ((2 : L) * (((m + 2).choose 2 : ℕ) : L)) * g.coeff (m + 2) := by ring
    _ = ((m + 1 : ℕ) : L) * ((m + 2 : ℕ) : L) * g.coeff (m + 2) := by rw [hchL]
    _ = g.coeff (m + 1 + 1) * (↑(m + 1) + 1) * (↑m + 1) := by
        rw [show m + 1 + 1 = m + 2 by omega]; push_cast; ring

/-- `dX` on the 3 coordinates of `staticJetPoint` for any `g : Polynomial L`. -/
def polyJetPoint (g : Polynomial L) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  ![ι g, ι g.derivative, ι (hasse2 g), 0]

lemma dX_polyJetPoint_0 (g : Polynomial L) :
    dX (polyJetPoint g 0) = polyJetPoint g 1 := by
  simp [polyJetPoint, dX_algebraMap]

lemma dX_polyJetPoint_1 (g : Polynomial L) :
    dX (polyJetPoint g 1) = 2 * polyJetPoint g 2 := by
  simp only [polyJetPoint, Matrix.cons_val_one, Matrix.cons_val_zero, dX_algebraMap]
  have h := congrArg (algebraMap (Polynomial L) BaseField) (two_mul_hasse2 g)
  simpa [map_mul, map_ofNat] using h.symm

lemma dX_polyJetPoint_2 (g : Polynomial L) :
    2 * dX (polyJetPoint g 2) = algebraMap (Polynomial L) BaseField (derivative^[3] g) := by
  have h := congrArg (algebraMap (Polynomial L) BaseField) (two_mul_hasse2 g)
  simp only [map_mul, map_ofNat] at h
  have hd := congrArg dX h
  have hd2 : dX (2 : BaseField) = 0 := by
    have h2 : (2 : BaseField) = algebraMap (Polynomial L) BaseField (Polynomial.C (2 : L)) := by
      rw [Polynomial.C_ofNat, map_ofNat]
    rw [h2, dX_C]
  rw [dX_mul, hd2, zero_mul, zero_add] at hd
  conv_rhs at hd => rw [dX_algebraMap]
  simpa [polyJetPoint, Function.iterate_succ_apply'] using hd

lemma dX_polyJetPoint_3 (g : Polynomial L) : dX (polyJetPoint g 3) = 0 := by
  simp [polyJetPoint, dX_zero]

/-! ### 3. Total Derivatives `D1`, `D2`, Flow Numerators `B_j`, and Taylor Cuts `Q_i` -/

/-- Order-1 total derivative `D1 f = ∂_X f + Z * ∂_Y f` (for `E`-free polynomials). -/
def D1 (f : Poly4) : Poly4 :=
  pderivX f + MvPolynomial.X 1 * MvPolynomial.pderiv 0 f

/-- Order-2 total derivative `D2 f = ∂_X f + Z * ∂_Y f + 2 * E * ∂_Z f`. -/
def D2 (f : Poly4) : Poly4 :=
  pderivX f + MvPolynomial.X 1 * MvPolynomial.pderiv 0 f +
    2 * MvPolynomial.X 2 * MvPolynomial.pderiv 1 f

/-- Active-order total derivative: `h = 1` uses `D1`, `h = 2` uses `D2`. -/
def Dh (h : ℕ) (f : Poly4) : Poly4 :=
  if h = 1 then D1 f else D2 f

/-- Active-order separant: `h = 1` uses `∂_Z R'`, `h = 2` uses `(1/2) * ∂_E R'`. -/
def sepH (h : ℕ) (R : Poly4) : Poly4 :=
  if h = 1 then MvPolynomial.pderiv 1 R else MvPolynomial.C (2 : BaseField)⁻¹ * MvPolynomial.pderiv 2 R

/-- First flow numerator `B1 = -Dh R`. -/
def B1H (h : ℕ) (R : Poly4) : Poly4 := -Dh h R

/-- Flow operator `V_h R f = sepH h R * Dh h f + B1H h R * ∂_{Y_h} f`
(where `∂_{Y_1} = ∂_Z`, `∂_{Y_2} = (1/2) ∂_E`). -/
def flowH (h : ℕ) (R f : Poly4) : Poly4 :=
  sepH h R * Dh h f + B1H h R * sepH h f

/-- Iterated derivative numerators `numH h R j` representing `S^{2j-1} * g^{(h + j)}` for `j ≥ 1`. -/
def numH (h : ℕ) (R : Poly4) : ℕ → Poly4
  | 0 => MvPolynomial.C 1
  | 1 => B1H h R
  | j + 2 => sepH h R * flowH h R (numH h R (j + 1)) -
      MvPolynomial.C ((2 * (j + 1) - 1 : ℕ) : BaseField) * numH h R (j + 1) * flowH h R (sepH h R)

lemma sepH_add (h : ℕ) (f g : Poly4) : sepH h (f + g) = sepH h f + sepH h g := by
  unfold sepH; split_ifs <;> simp [map_add, mul_add]

lemma sepH_mul (h : ℕ) (f g : Poly4) : sepH h (f * g) = f * sepH h g + g * sepH h f := by
  unfold sepH; split_ifs
  · simp [Derivation.leibniz]
  · simp [Derivation.leibniz]; ring

lemma D1_add (f g : Poly4) : D1 (f + g) = D1 f + D1 g := by
  unfold D1; simp [pderivX_add, map_add]; ring

lemma D1_mul (f g : Poly4) : D1 (f * g) = f * D1 g + g * D1 f := by
  unfold D1; simp [pderivX_mul, Derivation.leibniz]; ring

lemma D2_add (f g : Poly4) : D2 (f + g) = D2 f + D2 g := by
  unfold D2; simp [pderivX_add, map_add]; ring

lemma D2_mul (f g : Poly4) : D2 (f * g) = f * D2 g + g * D2 f := by
  unfold D2; simp [pderivX_mul, Derivation.leibniz]; ring

lemma Dh_add (h : ℕ) (f g : Poly4) : Dh h (f + g) = Dh h f + Dh h g := by
  unfold Dh; split_ifs <;> simp [D1_add, D2_add]

lemma Dh_mul (h : ℕ) (f g : Poly4) : Dh h (f * g) = f * Dh h g + g * Dh h f := by
  unfold Dh; split_ifs <;> simp [D1_mul, D2_mul]

lemma flowH_add (h : ℕ) (R f g : Poly4) : flowH h R (f + g) = flowH h R f + flowH h R g := by
  unfold flowH; rw [Dh_add, sepH_add]; ring

lemma flowH_mul (h : ℕ) (R f g : Poly4) :
    flowH h R (f * g) = f * flowH h R g + g * flowH h R f := by
  unfold flowH; rw [Dh_mul, sepH_mul]; ring

lemma flowH_self (h : ℕ) (R : Poly4) : flowH h R R = 0 := by
  unfold flowH B1H; ring

lemma flowH_C (h : ℕ) (R : Poly4) (c : BaseField) :
    flowH h R (MvPolynomial.C c) = sepH h R * MvPolynomial.C (dX c) := by
  unfold flowH Dh D1 D2 sepH
  split_ifs <;> simp [pderivX_C]

lemma isZFree_Dh (h : ℕ) {f : Poly4} (hf : IsZFree f) : IsZFree (Dh h f) := by
  unfold Dh D1 D2
  have hX1 : IsZFree (MvPolynomial.X 1) := by
    intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    exact Finsupp.single_eq_of_ne (by decide)
  have hX2 : IsZFree (MvPolynomial.X 2) := by
    intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    exact Finsupp.single_eq_of_ne (by decide)
  split_ifs
  · exact isZFree_add (isZFree_pderivX hf) (isZFree_mul hX1 (isZFree_pderiv hf 0))
  · exact isZFree_add (isZFree_add (isZFree_pderivX hf) (isZFree_mul hX1 (isZFree_pderiv hf 0)))
      (isZFree_mul (isZFree_mul (isZFree_C 2) hX2) (isZFree_pderiv hf 1))

lemma isZFree_sepH (h : ℕ) {f : Poly4} (hf : IsZFree f) : IsZFree (sepH h f) := by
  unfold sepH; split_ifs
  · exact isZFree_pderiv hf 1
  · exact isZFree_mul (isZFree_C _) (isZFree_pderiv hf 2)

lemma isZFree_flowH (h : ℕ) {R f : Poly4} (hR : IsZFree R) (hf : IsZFree f) :
    IsZFree (flowH h R f) :=
  isZFree_add (isZFree_mul (isZFree_sepH h hR) (isZFree_Dh h hf))
    (isZFree_mul (isZFree_neg (isZFree_Dh h hR)) (isZFree_sepH h hf))

lemma isZFree_numH (h : ℕ) {R : Poly4} (hR : IsZFree R) : ∀ j, IsZFree (numH h R j)
  | 0 => isZFree_C 1
  | 1 => isZFree_neg (isZFree_Dh h hR)
  | j + 2 =>
    isZFree_sub
      (isZFree_mul (isZFree_sepH h hR) (isZFree_flowH h hR (isZFree_numH h hR (j + 1))))
      (isZFree_mul (isZFree_mul (isZFree_C _) (isZFree_numH h hR (j + 1)))
        (isZFree_flowH h hR (isZFree_sepH h hR)))

/-- Evaluation of `dX (eval (polyJetPoint g) f)` along any `g : Polynomial L` for `z`-free `f`. -/
lemma dX_eval_polyJetPoint_h1 (g : Polynomial L) {f : Poly4}
    (hZ : IsZFree f) (hE : ∀ m ∈ f.support, m 2 = 0) :
    dX (MvPolynomial.eval (polyJetPoint g) f) =
      MvPolynomial.eval (polyJetPoint g) (D1 f) +
        MvPolynomial.eval (polyJetPoint g) (sepH 1 f) *
          algebraMap (Polynomial L) BaseField (derivative^[2] g) := by
  rw [dX_eval, Fin.sum_univ_four]
  have hp2 : MvPolynomial.pderiv 2 f = 0 := by
    ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
    by_cases hmem : m + Finsupp.single 2 1 ∈ f.support
    · have := hE _ hmem; simp at this
    · rw [MvPolynomial.notMem_support_iff.mp hmem]; simp
  have hp3 : MvPolynomial.pderiv 3 f = 0 := by
    ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
    by_cases hmem : m + Finsupp.single 3 1 ∈ f.support
    · have := hZ _ hmem; simp at this
    · rw [MvPolynomial.notMem_support_iff.mp hmem]; simp
  rw [hp2, hp3]
  simp only [map_zero, zero_mul, add_zero, dX_polyJetPoint_0, dX_polyJetPoint_1]
  have h2g : 2 * polyJetPoint g 2 = algebraMap (Polynomial L) BaseField (derivative^[2] g) := by
    have h := congrArg (algebraMap (Polynomial L) BaseField) (two_mul_hasse2 g)
    simpa [polyJetPoint, map_mul, map_ofNat, Function.iterate_succ_apply'] using h
  rw [h2g]
  simp only [D1, sepH, ↓reduceIte, map_add, map_mul, MvPolynomial.eval_X]
  ring

lemma dX_eval_polyJetPoint_h2 (g : Polynomial L) {f : Poly4} (hZ : IsZFree f) :
    dX (MvPolynomial.eval (polyJetPoint g) f) =
      MvPolynomial.eval (polyJetPoint g) (D2 f) +
        MvPolynomial.eval (polyJetPoint g) (sepH 2 f) *
          algebraMap (Polynomial L) BaseField (derivative^[3] g) := by
  rw [dX_eval, Fin.sum_univ_four]
  have hp3 : MvPolynomial.pderiv 3 f = 0 := by
    ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
    by_cases hmem : m + Finsupp.single 3 1 ∈ f.support
    · have := hZ _ hmem; simp at this
    · rw [MvPolynomial.notMem_support_iff.mp hmem]; simp
  rw [hp3, map_zero, zero_mul, add_zero, dX_polyJetPoint_0, dX_polyJetPoint_1]
  have h2 := dX_polyJetPoint_2 g
  have h2inv : dX (polyJetPoint g 2) = (2 : BaseField)⁻¹ *
      algebraMap (Polynomial L) BaseField (derivative^[3] g) := by
    rw [← h2, ← mul_assoc, inv_mul_cancel₀ two_ne_zero_baseField, one_mul]
  rw [h2inv]
  simp only [D2, sepH, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, map_add, map_mul, map_ofNat,
    MvPolynomial.eval_X, MvPolynomial.eval_C]
  ring

/-- Main flow evaluation identity: whenever `eval (polyJetPoint g) R = 0`, for every `z`-free `f`
(and `E`-free when `h = 1`),
`eval (flowH h R f) = eval (sepH h R) * dX (eval f)`. -/
lemma eval_flowH_eq (h : ℕ) (hh : h = 1 ∨ h = 2) {R : Poly4} (hRZ : IsZFree R)
    (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0) (g : Polynomial L)
    (hR0 : MvPolynomial.eval (polyJetPoint g) R = 0)
    {f : Poly4} (hfZ : IsZFree f) (hfE : h = 1 → ∀ m ∈ f.support, m 2 = 0) :
    MvPolynomial.eval (polyJetPoint g) (flowH h R f) =
      MvPolynomial.eval (polyJetPoint g) (sepH h R) * dX (MvPolynomial.eval (polyJetPoint g) f) := by
  rcases hh with rfl | rfl
  · have hRder := dX_eval_polyJetPoint_h1 g hRZ (hRE rfl)
    rw [hR0, dX_zero] at hRder
    have hfder := dX_eval_polyJetPoint_h1 g hfZ (hfE rfl)
    unfold flowH B1H Dh
    simp only [↓reduceIte, map_add, map_mul, map_neg]
    linear_combination MvPolynomial.eval (polyJetPoint g) (sepH 1 f) * hRder -
      MvPolynomial.eval (polyJetPoint g) (sepH 1 R) * hfder
  · have hRder := dX_eval_polyJetPoint_h2 g hRZ
    rw [hR0, dX_zero] at hRder
    have hfder := dX_eval_polyJetPoint_h2 g hfZ
    unfold flowH B1H Dh
    simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, map_add, map_mul, map_neg]
    linear_combination MvPolynomial.eval (polyJetPoint g) (sepH 2 f) * hRder -
      MvPolynomial.eval (polyJetPoint g) (sepH 2 R) * hfder

/-- `E`-free preservation for `h = 1` operators. -/
lemma EFree_pderiv {f : Poly4} (hE : ∀ m ∈ f.support, m 2 = 0) (j : Fin 4) :
    ∀ m ∈ (MvPolynomial.pderiv j f).support, m 2 = 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : f.coeff (m + Finsupp.single j 1) ≠ 0 := fun h0 => hm (by simp [h0])
  have h2 := hE _ (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Finsupp.add_apply] at h2; omega

lemma EFree_D1 {f : Poly4} (hE : ∀ m ∈ f.support, m 2 = 0) :
    ∀ m ∈ (D1 f).support, m 2 = 0 := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hE m (support_pderivX_subset f h1)
  · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hm1; subst hm1
    simp [EFree_pderiv hE 0 m2 hm2]

lemma EFree_flow1 {R f : Poly4} (hR : ∀ m ∈ R.support, m 2 = 0) (hf : ∀ m ∈ f.support, m 2 = 0) :
    ∀ m ∈ (flowH 1 R f).support, m 2 = 0 := by
  intro m hm
  unfold flowH B1H Dh sepH at hm
  simp only [↓reduceIte] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
    simp [EFree_pderiv hR 1 m1 hm1, EFree_D1 hf m2 hm2]
  · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
    rw [MvPolynomial.support_neg] at hm1
    simp [EFree_D1 hR m1 hm1, EFree_pderiv hf 1 m2 hm2]

lemma EFree_num1 {R : Poly4} (hR : ∀ m ∈ R.support, m 2 = 0) :
    ∀ j, ∀ m ∈ (numH 1 R j).support, m 2 = 0
  | 0 => fun m hm => by
      have := MvPolynomial.support_C_subset hm
      rw [Finset.mem_singleton] at this; subst this; rfl
  | 1 => fun m hm => by
      unfold numH B1H Dh at hm; simp only [↓reduceIte, MvPolynomial.support_neg] at hm
      exact EFree_D1 hR m hm
  | j + 2 => fun m hm => by
      unfold numH at hm
      rw [sub_eq_add_neg] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
        simp only [sepH, ↓reduceIte] at hm1
        simp [EFree_pderiv hR 1 m1 hm1, EFree_flow1 hR (EFree_num1 hR (j + 1)) m2 hm2]
      · rw [MvPolynomial.support_neg] at h2
        obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
        obtain ⟨m1a, hm1a, m1b, hm1b, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm1)
        have h1a := MvPolynomial.support_C_subset hm1a
        rw [Finset.mem_singleton] at h1a; subst h1a
        have hsep : ∀ n ∈ (sepH 1 R).support, n 2 = 0 := by
          simp only [sepH, ↓reduceIte]; exact EFree_pderiv hR 1
        simp [EFree_num1 hR (j + 1) m1b hm1b, EFree_flow1 hR hsep m2 hm2]

/-- Core recurrence identity: for every `j ≥ 1`, whenever `eval (polyJetPoint g) R = 0`,
`eval (numH h R j) = (eval (sepH h R)) ^ (2 * j - 1) * ι (derivative^[h + j] g)`. -/
theorem eval_numH_eq (h : ℕ) (hh : h = 1 ∨ h = 2) {R : Poly4} (hRZ : IsZFree R)
    (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0) (g : Polynomial L)
    (hR0 : MvPolynomial.eval (polyJetPoint g) R = 0) :
    ∀ j : ℕ, 1 ≤ j →
      MvPolynomial.eval (polyJetPoint g) (numH h R j) =
        MvPolynomial.eval (polyJetPoint g) (sepH h R) ^ (2 * j - 1) *
          algebraMap (Polynomial L) BaseField (derivative^[h + j] g) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      simp only [Nat.zero_add, Nat.mul_one, show 2 - 1 = 1 by decide, pow_one, numH, B1H]
      rcases hh with rfl | rfl
      · have hder := dX_eval_polyJetPoint_h1 g hRZ (hRE rfl)
        rw [hR0, dX_zero] at hder
        simp only [Dh, ↓reduceIte, map_neg, show 1 + 1 = 2 by decide]
        linear_combination hder
      · have hder := dX_eval_polyJetPoint_h2 g hRZ
        rw [hR0, dX_zero] at hder
        simp only [Dh, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, map_neg, show 2 + 1 = 3 by decide]
        linear_combination hder
    | succ j =>
      have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
      have hprev := ih hj1
      have hnumZ := isZFree_numH h hRZ (j + 1)
      have hnumE : h = 1 → ∀ m ∈ (numH h R (j + 1)).support, m 2 = 0 := fun h1 => by
        subst h1; exact EFree_num1 (hRE rfl) (j + 1)
      have hsepZ := isZFree_sepH h hRZ
      have hsepE : h = 1 → ∀ m ∈ (sepH h R).support, m 2 = 0 := fun h1 => by
        subst h1; simp only [sepH, ↓reduceIte]; exact EFree_pderiv (hRE rfl) 1
      have hfl_num := eval_flowH_eq h hh hRZ hRE g hR0 hnumZ hnumE
      have hfl_sep := eval_flowH_eq h hh hRZ hRE g hR0 hsepZ hsepE
      rw [numH, map_sub, map_mul, map_mul, map_mul, MvPolynomial.eval_C, hfl_num, hfl_sep, hprev]
      rw [dX_mul, dX_pow, dX_algebraMap]
      have hiter : (derivative^[h + (j + 1)] g).derivative = derivative^[h + (j + 2)] g := by
        rw [show h + (j + 2) = (h + (j + 1)) + 1 by omega, Function.iterate_succ_apply']
      rw [hiter]
      set S := MvPolynomial.eval (polyJetPoint g) (sepH h R)
      set dS := dX S
      set G := algebraMap (Polynomial L) BaseField (derivative^[h + (j + 1)] g)
      set G' := algebraMap (Polynomial L) BaseField (derivative^[h + (j + 2)] g)
      have hexp1 : 2 * (j + 2) - 1 = (2 * (j + 1) - 1) + 2 := by omega
      have hexp2 : 2 * (j + 1) - 1 = (2 * (j + 1) - 1 - 1) + 1 := by omega
      rw [hexp1, pow_add, pow_two]
      have hpow_eq : S ^ (2 * (j + 1) - 1) = S ^ (2 * (j + 1) - 1 - 1) * S := by
        conv_lhs => rw [hexp2, pow_succ]
      rw [hpow_eq]
      ring

/-! ### 4. Exact 4-Cap Bounds for `sepH`, `Dh`, `flowH`, `numH`, and Taylor Cuts `Q_i` -/

lemma hasCap4_pderiv_0 {d t u w a : ℕ} {f : Poly4} (hf : HasCap4 f ((d, t, u, w), a)) :
    HasCap4 (MvPolynomial.pderiv 0 f) ((d - 1, t, u, w), a) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : f.coeff (m + Finsupp.single 0 1) ≠ 0 := fun h0 => hm (by simp [h0])
  have h := hf _ (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Support4Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0)] at h ⊢
  omega

lemma hasCap4_pderiv_1 {d t u w a : ℕ} {f : Poly4} (hf : HasCap4 f ((d, t, u, w), a)) :
    HasCap4 (MvPolynomial.pderiv 1 f) ((d - 1, t - 1, u, w - 1), a) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : f.coeff (m + Finsupp.single 1 1) ≠ 0 := fun h0 => hm (by simp [h0])
  have h := hf _ (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Support4Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1)] at h ⊢
  omega

lemma hasCap4_pderiv_2 {d t u w a : ℕ} {f : Poly4} (hf : HasCap4 f ((d, t, u, w), a)) :
    HasCap4 (MvPolynomial.pderiv 2 f) ((d - 1, t - 1, u - 1, w - 2), a) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : f.coeff (m + Finsupp.single 2 1) ≠ 0 := fun h0 => hm (by simp [h0])
  have h := hf _ (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Support4Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2)] at h ⊢
  omega

lemma hasCap4_sepH_1 {d t u w : ℕ} {R : Poly4} (hR : HasCap4 R ((d, t, u, w), 0)) :
    HasCap4 (sepH 1 R) ((d - 1, t - 1, u, w - 1), 0) := by
  simp only [sepH, ↓reduceIte]; exact hasCap4_pderiv_1 hR

lemma hasCap4_sepH_2 {d t u w : ℕ} {R : Poly4} (hR : HasCap4 R ((d, t, u, w), 0)) :
    HasCap4 (sepH 2 R) ((d - 1, t - 1, u - 1, w - 2), 0) := by
  simp only [sepH, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  exact hasCap4_C_mul _ (hasCap4_pderiv_2 hR)

lemma leClass4_mk {d1 t1 u1 w1 a1 d2 t2 u2 w2 a2 : ℕ}
    (h1 : d1 ≤ d2) (h2 : t1 ≤ t2) (h3 : u1 ≤ u2) (h4 : w1 ≤ w2) (h5 : a1 ≤ a2) :
    leClass4 ((d1, t1, u1, w1), a1) ((d2, t2, u2, w2), a2) :=
  ⟨⟨h1, h2, h3, h4⟩, h5⟩

lemma hasCap4_D1 {d t u w : ℕ} {f : Poly4} (hd : 1 ≤ d) (hf : HasCap4 f ((d, t, u, w), 0)) :
    HasCap4 (D1 f) ((d, t + 1, u, w + 1), 0) := by
  unfold D1
  refine hasCap4_add (hasCap4_mono (leClass4_mk le_rfl (by omega) le_rfl (by omega) le_rfl) (hasCap4_pderivX hf)) ?_
  have hm := hasCap4_mul hasCap4_X_1 (hasCap4_pderiv_0 hf)
  exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4, ray2]; omega, by simp [addClass4, addCap4, ray2]; omega,
    by simp [addClass4, addCap4, ray2], by simp [addClass4, addCap4, ray2]; omega⟩, by simp [addClass4]⟩ hm

lemma hasCap4_D2 {d t u w : ℕ} {f : Poly4} (hd : 1 ≤ d) (ht : 1 ≤ t) (hw : 1 ≤ w)
    (hf : HasCap4 f ((d, t, u, w), 0)) :
    HasCap4 (D2 f) ((d, t + 1, u + 1, w + 1), 0) := by
  unfold D2
  refine hasCap4_add (hasCap4_add
    (hasCap4_mono (leClass4_mk le_rfl (by omega) (by omega) (by omega) le_rfl) (hasCap4_pderivX hf)) ?_) ?_
  · have hm := hasCap4_mul hasCap4_X_1 (hasCap4_pderiv_0 hf)
    exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4, ray2]; omega, by simp [addClass4, addCap4, ray2]; omega,
      by simp [addClass4, addCap4, ray2], by simp [addClass4, addCap4, ray2]; omega⟩, by simp [addClass4]⟩ hm
  · have hm := hasCap4_mul (hasCap4_C_mul 2 hasCap4_X_2) (hasCap4_pderiv_1 hf)
    exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4, J0Class4]; omega, by simp [addClass4, addCap4, J0Class4]; omega,
      by simp [addClass4, addCap4, J0Class4]; omega, by simp [addClass4, addCap4, J0Class4]; omega⟩, by simp [addClass4, J0Class4]⟩ hm

lemma hasCap4_flowH_1 {d t u w df tf uf wf : ℕ} {R f : Poly4}
    (hd : 1 ≤ d) (ht : 1 ≤ t) (hw : 1 ≤ w) (hdf : 1 ≤ df) (htf : 1 ≤ tf) (hwf : 1 ≤ wf)
    (hR : HasCap4 R ((d, t, u, w), 0)) (hf : HasCap4 f ((df, tf, uf, wf), 0)) :
    HasCap4 (flowH 1 R f) ((df + d - 1, tf + t, uf + u, wf + w), 0) := by
  unfold flowH B1H Dh
  simp only [↓reduceIte]
  refine hasCap4_add ?_ ?_
  · have hm := hasCap4_mul (hasCap4_sepH_1 hR) (hasCap4_D1 hdf hf)
    exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega,
      by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega⟩, by simp [addClass4]⟩ hm
  · have hm := hasCap4_mul (hasCap4_neg (hasCap4_D1 hd hR)) (hasCap4_sepH_1 hf)
    exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega,
      by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega⟩, by simp [addClass4]⟩ hm

lemma hasCap4_flowH_2 {d t u w df tf uf wf : ℕ} {R f : Poly4}
    (hd : 1 ≤ d) (ht : 1 ≤ t) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (hdf : 1 ≤ df) (htf : 1 ≤ tf) (huf : 1 ≤ uf) (hwf : 1 ≤ wf)
    (hR : HasCap4 R ((d, t, u, w), 0)) (hf : HasCap4 f ((df, tf, uf, wf), 0)) :
    HasCap4 (flowH 2 R f) ((df + d - 1, tf + t, uf + u, wf + w), 0) := by
  unfold flowH B1H Dh
  simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  refine hasCap4_add ?_ ?_
  · have hm := hasCap4_mul (hasCap4_sepH_2 hR) (hasCap4_D2 hdf htf hwf hf)
    exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega,
      by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega⟩, by simp [addClass4]⟩ hm
  · have hm := hasCap4_mul (hasCap4_neg (hasCap4_D2 hd ht hw hR)) (hasCap4_sepH_2 hf)
    exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega,
      by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega⟩, by simp [addClass4]⟩ hm

/-- Tight 4-cap bound on `numH 1 R j` (`j ≥ 1`): `((2j-1)*d, (2j-1)*t + 1, (2j-1)*u, (2j-1)*w + 1)`. -/
lemma hasCap4_numH_1 {d t u w : ℕ} {R : Poly4} (hd : 1 ≤ d) (ht : 1 ≤ t) (hw : 1 ≤ w)
    (hR : HasCap4 R ((d, t, u, w), 0)) :
    ∀ j : ℕ, 1 ≤ j →
      HasCap4 (numH 1 R j) (((2 * j - 1) * d, (2 * j - 1) * t + 1, (2 * j - 1) * u, (2 * j - 1) * w + 1), 0) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      simp only [Nat.zero_add, Nat.mul_one, show 2 - 1 = 1 by decide, one_mul, numH, B1H, Dh,
        ↓reduceIte]
      exact hasCap4_neg (hasCap4_D1 hd hR)
    | succ j =>
      have hprev := ih (Nat.succ_pos j)
      have h1d : 1 ≤ (2 * (j + 1) - 1) * d := Nat.mul_pos (by omega) hd
      have h1t : 1 ≤ (2 * (j + 1) - 1) * t + 1 := by omega
      have h1w : 1 ≤ (2 * (j + 1) - 1) * w + 1 := by omega
      have hfl := hasCap4_flowH_1 hd ht hw h1d h1t h1w hR hprev
      have hsep := hasCap4_sepH_1 hR
      have hflS : HasCap4 (flowH 1 R (sepH 1 R)) ((2 * d - 1, 2 * t, 2 * u, 2 * w), 0) := by
        have hsep' : HasCap4 (sepH 1 R) ((d, t, u, w), 0) :=
          hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) hsep
        have h1 := hasCap4_flowH_1 hd ht hw hd ht hw hR hsep'
        exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) h1
      have hmul_eq : ∀ x : ℕ, (2 * (j + 1) - 1) * x + 2 * x = (2 * (j + 1 + 1) - 1) * x := fun x => by
        have : 2 * (j + 1 + 1) - 1 = (2 * (j + 1) - 1) + 2 := by omega
        rw [this, Nat.add_mul]
      rw [numH]
      refine hasCap4_sub ?_ ?_
      · have hm := hasCap4_mul hsep hfl
        refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4]⟩ hm
        all_goals simp only [addClass4, addCap4]
        · have := hmul_eq d; omega
        · have := hmul_eq t; omega
        · have := hmul_eq u; omega
        · have := hmul_eq w; omega
      · have hm := hasCap4_mul (hasCap4_C_mul ((2 * (j + 1) - 1 : ℕ) : BaseField) hprev) hflS
        refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4]⟩ hm
        all_goals simp only [addClass4, addCap4]
        · have := hmul_eq d; omega
        · have := hmul_eq t; omega
        · have := hmul_eq u; omega
        · have := hmul_eq w; omega

/-- Tight 4-cap bound on `numH 2 R j` (`j ≥ 1`): `((2j-1)*d, (2j-1)*t + 1, (2j-1)*u + 1, (2j-1)*w + 1)`. -/
lemma hasCap4_numH_2 {d t u w : ℕ} {R : Poly4} (hd : 1 ≤ d) (ht : 1 ≤ t) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (hR : HasCap4 R ((d, t, u, w), 0)) :
    ∀ j : ℕ, 1 ≤ j →
      HasCap4 (numH 2 R j) (((2 * j - 1) * d, (2 * j - 1) * t + 1, (2 * j - 1) * u + 1, (2 * j - 1) * w + 1), 0) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      simp only [Nat.zero_add, Nat.mul_one, show 2 - 1 = 1 by decide, one_mul, numH, B1H, Dh,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      exact hasCap4_neg (hasCap4_D2 hd ht hw hR)
    | succ j =>
      have hprev := ih (Nat.succ_pos j)
      have h1d : 1 ≤ (2 * (j + 1) - 1) * d := Nat.mul_pos (by omega) hd
      have h1t : 1 ≤ (2 * (j + 1) - 1) * t + 1 := by omega
      have h1u : 1 ≤ (2 * (j + 1) - 1) * u + 1 := by omega
      have h1w : 1 ≤ (2 * (j + 1) - 1) * w + 1 := by omega
      have hfl := hasCap4_flowH_2 hd ht hu hw h1d h1t h1u h1w hR hprev
      have hsep := hasCap4_sepH_2 hR
      have hflS : HasCap4 (flowH 2 R (sepH 2 R)) ((2 * d - 1, 2 * t, 2 * u, 2 * w), 0) := by
        have hsep' : HasCap4 (sepH 2 R) ((d, t, u, w), 0) :=
          hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) hsep
        have h1 := hasCap4_flowH_2 hd ht hu hw hd ht hu hw hR hsep'
        exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) h1
      have hmul_eq : ∀ x : ℕ, (2 * (j + 1) - 1) * x + 2 * x = (2 * (j + 1 + 1) - 1) * x := fun x => by
        have : 2 * (j + 1 + 1) - 1 = (2 * (j + 1) - 1) + 2 := by omega
        rw [this, Nat.add_mul]
      rw [numH]
      refine hasCap4_sub ?_ ?_
      · have hm := hasCap4_mul hsep hfl
        refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4]⟩ hm
        all_goals simp only [addClass4, addCap4]
        · have := hmul_eq d; omega
        · have := hmul_eq t; omega
        · have := hmul_eq u; omega
        · have := hmul_eq w; omega
      · have hm := hasCap4_mul (hasCap4_C_mul ((2 * (j + 1) - 1 : ℕ) : BaseField) hprev) hflS
        refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4]⟩ hm
        all_goals simp only [addClass4, addCap4]
        · have := hmul_eq d; omega
        · have := hmul_eq t; omega
        · have := hmul_eq u; omega
        · have := hmul_eq w; omega

/-- Cleared `r`-th derivative numerator for `0 ≤ r ≤ k` with common denominator `S^{2*(k-h)-1}`:
satisfies `eval (polyJetPoint g) (clearedDeriv h R k r) = S^{2*(k-h)-1} * ι (derivative^[r] g)`. -/
def clearedDeriv (h : ℕ) (R : Poly4) (k r : ℕ) : Poly4 :=
  let N := 2 * (k - h) - 1
  if r = 0 then sepH h R ^ N * MvPolynomial.X 0
  else if r = 1 then sepH h R ^ N * MvPolynomial.X 1
  else if r = 2 ∧ h = 2 then sepH h R ^ N * (2 * MvPolynomial.X 2)
  else sepH h R ^ (N - (2 * (r - h) - 1)) * numH h R (r - h)

lemma isZFree_clearedDeriv (h : ℕ) {R : Poly4} (hRZ : IsZFree R) (k r : ℕ) :
    IsZFree (clearedDeriv h R k r) := by
  unfold clearedDeriv
  have hX0 : IsZFree (MvPolynomial.X 0) := by
    intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    exact Finsupp.single_eq_of_ne (by decide)
  have hX1 : IsZFree (MvPolynomial.X 1) := by
    intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    exact Finsupp.single_eq_of_ne (by decide)
  have hX2 : IsZFree (MvPolynomial.X 2) := by
    intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    exact Finsupp.single_eq_of_ne (by decide)
  split_ifs
  · exact isZFree_mul (isZFree_pow (isZFree_sepH h hRZ) _) hX0
  · exact isZFree_mul (isZFree_pow (isZFree_sepH h hRZ) _) hX1
  · exact isZFree_mul (isZFree_pow (isZFree_sepH h hRZ) _) (isZFree_mul (isZFree_C 2) hX2)
  · exact isZFree_mul (isZFree_pow (isZFree_sepH h hRZ) _) (isZFree_numH h hRZ _)

lemma eval_clearedDeriv (h : ℕ) (hh : h = 1 ∨ h = 2) {R : Poly4} (hRZ : IsZFree R)
    (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0) (k r : ℕ) (hk : h + 1 ≤ k) (hr : r ≤ k)
    (g : Polynomial L) (hR0 : MvPolynomial.eval (polyJetPoint g) R = 0) :
    MvPolynomial.eval (polyJetPoint g) (clearedDeriv h R k r) =
      MvPolynomial.eval (polyJetPoint g) (sepH h R) ^ (2 * (k - h) - 1) *
        algebraMap (Polynomial L) BaseField (derivative^[r] g) := by
  unfold clearedDeriv
  split_ifs with hr0 hr1 hr2
  · subst hr0; simp [polyJetPoint]
  · subst hr1; simp [polyJetPoint]
  · rcases hr2 with ⟨rfl, rfl⟩
    have h2g := congrArg (algebraMap (Polynomial L) BaseField) (two_mul_hasse2 g)
    simp only [map_mul, map_ofNat] at h2g
    simp only [map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, polyJetPoint,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.iterate_succ_apply',
      Function.iterate_zero_apply]
    rw [h2g]
  · have hrgt : h < r := by omega
    have hnum := eval_numH_eq h hh hRZ hRE g hR0 (r - h) (by omega)
    rw [show h + (r - h) = r by omega] at hnum
    rw [map_mul, map_pow, hnum, ← mul_assoc, ← pow_add]
    congr 2
    omega

lemma hasCap4_clearedDeriv {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hR : HasCap4 R (P, 0)) (k r : ℕ) (hk : 3 ≤ k) (hr : r ≤ k) :
    HasCap4 (clearedDeriv h R k r) (scaleClass4 (2 * k) (P, 0)) := by
  rcases P with ⟨d, t, u, w⟩
  have htu : u ≤ t := hCh.1
  have htd : t ≤ d := hCh.2.1
  have htw : t ≤ w := le_trans (le_max_left _ _) hCh.2.2.1
  have h2uw : 2 * u ≤ w := le_trans (le_max_right _ _) hCh.2.2.1
  have ht1 : 1 ≤ t := by rcases hh with rfl | rfl <;> [exact hact.1 rfl; exact le_trans (hact.2 rfl) htu]
  have hd1 : 1 ≤ d := le_trans ht1 htd
  have hw1 : 1 ≤ w := le_trans ht1 htw
  have hsep : HasCap4 (sepH h R) ((d - 1, t - 1, u, w - 1), 0) := by
    rcases hh with rfl | rfl
    · exact hasCap4_sepH_1 hR
    · exact hasCap4_mono (leClass4_mk le_rfl le_rfl (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hR)
  have hsep2 : h = 2 → HasCap4 (sepH h R) ((d - 1, t - 1, u - 1, w - 2), 0) := by
    intro h2; subst h2; exact hasCap4_sepH_2 hR
  have hbound_sub : ∀ (A x : ℕ), A ≤ 2 * k - 1 → 1 ≤ x → A * (x - 1) + 1 ≤ 2 * k * x := fun A x hA hx => by
    have h1 : A * (x - 1) ≤ (2 * k - 1) * x := Nat.mul_le_mul hA (by omega)
    have h2 : (2 * k - 1) * x + x = 2 * k * x := by
      have : 2 * k = (2 * k - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, one_mul]
    omega
  have hbound_sub2 : ∀ (A x : ℕ), A ≤ 2 * k - 1 → 2 ≤ x → A * (x - 2) + 2 ≤ 2 * k * x := fun A x hA hx => by
    have h1 : A * (x - 2) ≤ (2 * k - 1) * x := Nat.mul_le_mul hA (by omega)
    have h2 : (2 * k - 1) * x + x = 2 * k * x := by
      have : 2 * k = (2 * k - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, one_mul]
    omega
  have hbound_0 : ∀ (A x : ℕ), A ≤ 2 * k → A * x ≤ 2 * k * x := fun A x hA => Nat.mul_le_mul_right x hA
  unfold clearedDeriv
  split_ifs with hr0 hr1 hr2
  · have hp := hasCap4_pow hsep (2 * (k - h) - 1)
    have hm := hasCap4_mul hp hasCap4_X_0
    refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4, scaleClass4, Y0Class4]⟩ hm
    all_goals simp only [addClass4, addCap4, scaleClass4, scaleCap4, Y0Class4]
    · exact hbound_sub _ d (by omega) hd1
    · rw [Nat.add_zero]; exact le_trans (Nat.mul_le_mul (by omega) (by omega)) le_rfl
    · rw [Nat.add_zero]; exact hbound_0 _ u (by omega)
    · rw [Nat.add_zero]; exact le_trans (Nat.mul_le_mul (by omega) (by omega)) le_rfl
  · have hp := hasCap4_pow hsep (2 * (k - h) - 1)
    have hm := hasCap4_mul hp hasCap4_X_1
    refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4, scaleClass4, ray2]⟩ hm
    all_goals simp only [addClass4, addCap4, scaleClass4, scaleCap4, ray2]
    · exact hbound_sub _ d (by omega) hd1
    · exact hbound_sub _ t (by omega) ht1
    · rw [Nat.add_zero]; exact hbound_0 _ u (by omega)
    · exact hbound_sub _ w (by omega) hw1
  · rcases hr2 with ⟨rfl, rfl⟩
    have hu1 : 1 ≤ u := hact.2 rfl
    have hw2 : 2 ≤ w := by omega
    have hp := hasCap4_pow (hsep2 rfl) (2 * (k - 2) - 1)
    have hm := hasCap4_mul hp (hasCap4_C_mul 2 hasCap4_X_2)
    refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4, scaleClass4, J0Class4]⟩ hm
    all_goals simp only [addClass4, addCap4, scaleClass4, scaleCap4, J0Class4]
    · exact hbound_sub _ d (by omega) hd1
    · exact hbound_sub _ t (by omega) ht1
    · exact hbound_sub _ u (by omega) hu1
    · exact hbound_sub2 _ w (by omega) hw2
  · have hrgt : h < r := by omega
    rcases hh with rfl | rfl
    · have hp := hasCap4_pow hsep (2 * (k - 1) - 1 - (2 * (r - 1) - 1))
      have hn := hasCap4_numH_1 hd1 ht1 hw1 hR (r - 1) (by omega)
      have hm := hasCap4_mul hp hn
      have haddN : 2 * (k - 1) - 1 - (2 * (r - 1) - 1) + (2 * (r - 1) - 1) = 2 * (k - 1) - 1 := by omega
      refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4, scaleClass4]⟩ hm
      all_goals simp only [addClass4, addCap4, scaleClass4, scaleCap4]
      · calc (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * (d - 1) + (2 * (r - 1) - 1) * d
            ≤ (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * d + (2 * (r - 1) - 1) * d :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
          _ = (2 * (k - 1) - 1) * d := by rw [← Nat.add_mul, haddN]
          _ ≤ 2 * k * d := Nat.mul_le_mul_right d (by omega)
      · calc (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * (t - 1) + ((2 * (r - 1) - 1) * t + 1)
            ≤ (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * t + (2 * (r - 1) - 1) * t + 1 := by
              have := Nat.mul_le_mul_left (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) (show t - 1 ≤ t by omega)
              omega
          _ = (2 * (k - 1) - 1) * t + 1 := by rw [← Nat.add_mul, haddN]
          _ ≤ (2 * k - 1) * t + t := Nat.add_le_add (Nat.mul_le_mul_right t (by omega)) ht1
          _ = 2 * k * t := by
              have : 2 * k = (2 * k - 1) + 1 := by omega
              conv_rhs => rw [this, Nat.add_mul, one_mul]
      · calc (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * u + (2 * (r - 1) - 1) * u
            = (2 * (k - 1) - 1) * u := by rw [← Nat.add_mul, haddN]
          _ ≤ 2 * k * u := Nat.mul_le_mul_right u (by omega)
      · calc (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * (w - 1) + ((2 * (r - 1) - 1) * w + 1)
            ≤ (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * w + (2 * (r - 1) - 1) * w + 1 := by
              have := Nat.mul_le_mul_left (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) (show w - 1 ≤ w by omega)
              omega
          _ = (2 * (k - 1) - 1) * w + 1 := by rw [← Nat.add_mul, haddN]
          _ ≤ (2 * k - 1) * w + w := Nat.add_le_add (Nat.mul_le_mul_right w (by omega)) hw1
          _ = 2 * k * w := by
              have : 2 * k = (2 * k - 1) + 1 := by omega
              conv_rhs => rw [this, Nat.add_mul, one_mul]
    · have hu1 : 1 ≤ u := hact.2 rfl
      have hp := hasCap4_pow (hsep2 rfl) (2 * (k - 2) - 1 - (2 * (r - 2) - 1))
      have hn := hasCap4_numH_2 hd1 ht1 hu1 hw1 hR (r - 2) (by omega)
      have hm := hasCap4_mul hp hn
      have haddN : 2 * (k - 2) - 1 - (2 * (r - 2) - 1) + (2 * (r - 2) - 1) = 2 * (k - 2) - 1 := by omega
      refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4, scaleClass4]⟩ hm
      all_goals simp only [addClass4, addCap4, scaleClass4, scaleCap4]
      · calc (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * (d - 1) + (2 * (r - 2) - 1) * d
            ≤ (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * d + (2 * (r - 2) - 1) * d :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
          _ = (2 * (k - 2) - 1) * d := by rw [← Nat.add_mul, haddN]
          _ ≤ 2 * k * d := Nat.mul_le_mul_right d (by omega)
      · calc (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * (t - 1) + ((2 * (r - 2) - 1) * t + 1)
            ≤ (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * t + (2 * (r - 2) - 1) * t + 1 := by
              have := Nat.mul_le_mul_left (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) (show t - 1 ≤ t by omega)
              omega
          _ = (2 * (k - 2) - 1) * t + 1 := by rw [← Nat.add_mul, haddN]
          _ ≤ (2 * k - 1) * t + t := Nat.add_le_add (Nat.mul_le_mul_right t (by omega)) ht1
          _ = 2 * k * t := by
              have : 2 * k = (2 * k - 1) + 1 := by omega
              conv_rhs => rw [this, Nat.add_mul, one_mul]
      · calc (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * (u - 1) + ((2 * (r - 2) - 1) * u + 1)
            ≤ (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * u + (2 * (r - 2) - 1) * u + 1 := by
              have := Nat.mul_le_mul_left (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) (show u - 1 ≤ u by omega)
              omega
          _ = (2 * (k - 2) - 1) * u + 1 := by rw [← Nat.add_mul, haddN]
          _ ≤ (2 * k - 1) * u + u := Nat.add_le_add (Nat.mul_le_mul_right u (by omega)) hu1
          _ = 2 * k * u := by
              have : 2 * k = (2 * k - 1) + 1 := by omega
              conv_rhs => rw [this, Nat.add_mul, one_mul]
      · calc (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * (w - 2) + ((2 * (r - 2) - 1) * w + 1)
            ≤ (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * w + (2 * (r - 2) - 1) * w + 1 := by
              have := Nat.mul_le_mul_left (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) (show w - 2 ≤ w by omega)
              omega
          _ = (2 * (k - 2) - 1) * w + 1 := by rw [← Nat.add_mul, haddN]
          _ ≤ (2 * k - 1) * w + w := Nat.add_le_add (Nat.mul_le_mul_right w (by omega)) hw1
          _ = 2 * k * w := by
              have : 2 * k = (2 * k - 1) + 1 := by omega
              conv_rhs => rw [this, Nat.add_mul, one_mul]

/-- Cleared Taylor evaluation cut at node `x : L` and target value `w : L`:
`Q_{x, w} = ∑_{r=0}^k ((x - X)^r / r!) * clearedDeriv h R k r - w * S^{2*(k-h)-1}`. -/
def taylorCut (h : ℕ) (R : Poly4) (k : ℕ) (x w : L) : Poly4 :=
  let ι := algebraMap (Polynomial L) BaseField
  let dx : BaseField := ι (Polynomial.C x - Polynomial.X)
  (∑ r ∈ Finset.range (k + 1),
      MvPolynomial.C (dx ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv h R k r) -
    MvPolynomial.C (ι (Polynomial.C w)) * sepH h R ^ (2 * (k - h) - 1)

lemma isZFree_taylorCut (h : ℕ) {R : Poly4} (hRZ : IsZFree R) (k : ℕ) (x w : L) :
    IsZFree (taylorCut h R k x w) := by
  unfold taylorCut
  refine isZFree_sub ?_ (isZFree_mul (isZFree_C _) (isZFree_pow (isZFree_sepH h hRZ) _))
  intro m hm
  have hmem : ∀ s : Finset ℕ, ∀ f : ℕ → Poly4, (∀ r ∈ s, IsZFree (f r)) → IsZFree (∑ r ∈ s, f r) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using isZFree_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isZFree_add (hf a (Finset.mem_insert_self a s)) (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))
  exact hmem _ _ (fun r _ => isZFree_mul (isZFree_C _) (isZFree_clearedDeriv h hRZ k r)) m hm

lemma hasCap4_taylorCut {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hR : HasCap4 R (P, 0)) (k : ℕ) (hk : 3 ≤ k) (x w : L) :
    HasCap4 (taylorCut h R k x w) (scaleClass4 (2 * k) (P, 0)) := by
  unfold taylorCut
  refine hasCap4_sub ?_ ?_
  · refine hasCap4_sum _ _ fun r hr => ?_
    exact hasCap4_C_mul _ (hasCap4_clearedDeriv hCh h hh hact hR k r hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
  · have hsep : HasCap4 (sepH h R) (P, 0) := by
      rcases P with ⟨d, t, u, w0⟩
      rcases hh with rfl | rfl
      · exact hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) (hasCap4_sepH_1 hR)
      · exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hR)
    have hp := hasCap4_pow hsep (2 * (k - h) - 1)
    have hle : leClass4 (scaleClass4 (2 * (k - h) - 1) (P, 0)) (scaleClass4 (2 * k) (P, 0)) := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      all_goals simp only [scaleClass4, scaleCap4]
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.mul_le_mul_right _ (by omega)
      · simp
    exact hasCap4_C_mul _ (hasCap4_mono hle hp)

/-- Polynomial Taylor identity in `BaseField`: for `g : Polynomial L` with `g.natDegree ≤ k < p7000`,
`∑_{r=0}^k ((x - X)^r / r!) * ι(derivative^[r] g) = ι(C (g.eval x))`. -/
lemma poly_taylor_eval (g : Polynomial L) {k : ℕ} (hdeg : g.natDegree ≤ k) (hk : k < p7000) (x : L) :
    let ι := algebraMap (Polynomial L) BaseField
    ∑ r ∈ Finset.range (k + 1),
      (ι (Polynomial.C x - Polynomial.X)) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹ *
        ι (derivative^[r] g) =
      ι (Polynomial.C (g.eval x)) := by
  intro ι
  have htay : ∑ r ∈ Finset.range (k + 1),
      (Polynomial.C x - Polynomial.X) ^ r * Polynomial.hasseDeriv r g = Polynomial.C (g.eval x) := by
    have hmon : ∀ (m : ℕ) (c : L), m ≤ k →
        ∑ r ∈ Finset.range (k + 1),
          (Polynomial.C x - Polynomial.X) ^ r * Polynomial.hasseDeriv r (Polynomial.monomial m c) =
          Polynomial.C (c * x ^ m) := by
      intro m c hm
      have hsub : ∑ r ∈ Finset.range (k + 1),
          (Polynomial.C x - Polynomial.X) ^ r * Polynomial.hasseDeriv r (Polynomial.monomial m c) =
          ∑ r ∈ Finset.range (m + 1),
          (Polynomial.C x - Polynomial.X) ^ r * Polynomial.hasseDeriv r (Polynomial.monomial m c) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_
        rw [Finset.mem_range] at hr
        rw [Polynomial.hasseDeriv_monomial, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      rw [hsub]
      have hbin := add_pow (Polynomial.C x - Polynomial.X) (Polynomial.X : Polynomial L) m
      rw [sub_add_cancel, ← map_pow] at hbin
      rw [map_mul, hbin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.hasseDeriv_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_natCast]
      ring
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := g) (Nat.lt_succ_of_le hdeg)]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := g) (Nat.lt_succ_of_le hdeg)]
    simp_rw [Polynomial.C_mul_X_pow_eq_monomial, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hev : (∑ i ∈ Finset.range (k + 1), Polynomial.monomial i (g.coeff i)).eval x =
        ∑ i ∈ Finset.range (k + 1), g.coeff i * x ^ i := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ => Polynomial.eval_monomial
    rw [hev, map_sum]
    refine Finset.sum_congr rfl fun i hi => hmon i (g.coeff i) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hmap := congrArg ι htay
  rw [map_sum] at hmap
  rw [← hmap]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrk : r < p7000 := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hk
  have hfac : (r.factorial : ℕ) • Polynomial.hasseDeriv r g = derivative^[r] g :=
    congrFun (Polynomial.factorial_smul_hasseDeriv (R := L) r) g
  have hfacF := congrArg ι hfac
  simp only [nsmul_eq_mul, map_mul, map_natCast, map_pow] at hfacF ⊢
  have hfnz := factorial_ne_zero_baseField hrk
  have hhd : ι (Polynomial.hasseDeriv r g) =
      ((r.factorial : ℕ) : BaseField)⁻¹ * ι (derivative^[r] g) := by
    rw [← hfacF, ← mul_assoc, inv_mul_cancel₀ hfnz, one_mul]
  rw [hhd]; ring

/-- Key evaluation identity of `taylorCut`: whenever `eval (polyJetPoint g) R = 0` and
`g.natDegree ≤ k < p7000`, `eval (polyJetPoint g) (taylorCut h R k x w) = S^{2*(k-h)-1} * (g(x) - w)`. -/
theorem eval_taylorCut (h : ℕ) (hh : h = 1 ∨ h = 2) {R : Poly4} (hRZ : IsZFree R)
    (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0) {k : ℕ} (hk1 : h + 1 ≤ k) (hk2 : k < p7000)
    (x w : L) (g : Polynomial L) (hdeg : g.natDegree ≤ k)
    (hR0 : MvPolynomial.eval (polyJetPoint g) R = 0) :
    MvPolynomial.eval (polyJetPoint g) (taylorCut h R k x w) =
      MvPolynomial.eval (polyJetPoint g) (sepH h R) ^ (2 * (k - h) - 1) *
        algebraMap (Polynomial L) BaseField (Polynomial.C (g.eval x - w)) := by
  unfold taylorCut
  rw [map_sub, map_sum, map_mul, MvPolynomial.eval_C, map_pow]
  have hsum : ∑ r ∈ Finset.range (k + 1),
      MvPolynomial.eval (polyJetPoint g)
        (MvPolynomial.C ((algebraMap (Polynomial L) BaseField (Polynomial.C x - Polynomial.X)) ^ r *
            ((r.factorial : ℕ) : BaseField)⁻¹) *
          clearedDeriv h R k r) =
      MvPolynomial.eval (polyJetPoint g) (sepH h R) ^ (2 * (k - h) - 1) *
        algebraMap (Polynomial L) BaseField (Polynomial.C (g.eval x)) := by
    rw [← poly_taylor_eval g hdeg hk2 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [map_mul, MvPolynomial.eval_C,
      eval_clearedDeriv h hh hRZ hRE k r hk1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) g hR0]
    ring
  rw [hsum, Polynomial.C_sub, map_sub]
  ring

/-! ### 5. Slot Permutation for `mixedDeg4`, Incidence Bound, and Elementary Static Curve Bound (`C_stat`) -/

private lemma affineHilbertPolynomial_comap_congr {I : Ideal K1_13_6_2.GeoJets5}
    {S1 S2 : Set K1_13_6_2_4.Exponent} [Finite S1] [Finite S2] (h : S1 = S2) :
    MvPolynomial.affineHilbertPolynomial (I.comap (MvPolynomial.monomialMap GeoField S1)) =
    MvPolynomial.affineHilbertPolynomial (I.comap (MvPolynomial.monomialMap GeoField S2)) := by
  subst h; congr!

/-- Permuting the 4 slots of `mixedDeg4` by `e : Fin 4 ≃ Fin 4` leaves `mixedDeg4` invariant. -/
theorem mixedDeg4_comp_equiv (e : Fin 4 ≃ Fin 4) (cs : Fin 4 → Class4) (I : Ideal Poly4)
    (S : Finset (Fin 4)) :
    mixedDeg4 (cs ∘ e) I (S.map e.symm.toEmbedding) = mixedDeg4 cs I S := by
  classical
  let e5 : Fin 5 ≃ Fin 5 :=
    { toFun := Fin.lastCases (Fin.last 4) (fun i => (e i).castSucc)
      invFun := Fin.lastCases (Fin.last 4) (fun i => (e.symm i).castSucc)
      left_inv := fun x => by
        refine Fin.lastCases ?_ ?_ x
        · change Fin.lastCases (Fin.last 4) (fun i => (e.symm i).castSucc)
              (Fin.lastCases (Fin.last 4) (fun i => (e i).castSucc) (Fin.last 4)) = Fin.last 4
          rw [Fin.lastCases_last, Fin.lastCases_last]
        · intro i
          change Fin.lastCases (Fin.last 4) (fun i => (e.symm i).castSucc)
              (Fin.lastCases (Fin.last 4) (fun i => (e i).castSucc) i.castSucc) = i.castSucc
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, e.symm_apply_apply]
      right_inv := fun x => by
        refine Fin.lastCases ?_ ?_ x
        · change Fin.lastCases (Fin.last 4) (fun i => (e i).castSucc)
              (Fin.lastCases (Fin.last 4) (fun i => (e.symm i).castSucc) (Fin.last 4)) = Fin.last 4
          rw [Fin.lastCases_last, Fin.lastCases_last]
        · intro i
          change Fin.lastCases (Fin.last 4) (fun i => (e i).castSucc)
              (Fin.lastCases (Fin.last 4) (fun i => (e.symm i).castSucc) i.castSucc) = i.castSucc
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, e.apply_symm_apply] }
  have he5_cast : ∀ i : Fin 4, e5 i.castSucc = (e i).castSucc := fun i => by
    change Fin.lastCases (Fin.last 4) (fun j => (e j).castSucc) i.castSucc = (e i).castSucc
    exact Fin.lastCases_castSucc i
  have he5_last : e5 (Fin.last 4) = Fin.last 4 := by
    change Fin.lastCases (Fin.last 4) (fun j => (e j).castSucc) (Fin.last 4) = Fin.last 4
    exact Fin.lastCases_last
  have hfam : ∀ j : Fin 5, family4 (cs ∘ e) j = family4 cs (e5 j) := fun j => by
    refine Fin.lastCases ?_ ?_ j
    · rw [he5_last]; rfl
    · intro i; rw [he5_cast]; simp only [family4, Fin.lastCases_castSucc, Function.comp_apply]
  have hdiag : ∀ J : Finset (Fin 5),
      Low48BentCycle.diagonalExponents (family4 (cs ∘ e))
        (K1_13_6_2_4_1.positiveDiagonal J) =
      Low48BentCycle.diagonalExponents (family4 cs)
        (K1_13_6_2_4_1.positiveDiagonal (J.map e5.toEmbedding)) := by
    intro J
    have hpos : ∀ j : Fin 5,
        K1_13_6_2_4_1.positiveDiagonal (J.map e5.toEmbedding) (e5 j) =
        K1_13_6_2_4_1.positiveDiagonal J j := fun j => by
      simp [K1_13_6_2_4_1.positiveDiagonal]
    have hpos_symm : ∀ j : Fin 5,
        K1_13_6_2_4_1.positiveDiagonal (J.map e5.toEmbedding) j =
        K1_13_6_2_4_1.positiveDiagonal J (e5.symm j) := fun j => by
      simpa using hpos (e5.symm j)
    ext m
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fun j k => u (e5.symm j) (Fin.cast (hpos_symm j) k), fun j k => ?_, ?_⟩
      · have h1 := hu (e5.symm j) (Fin.cast (hpos_symm j) k)
        have h2 : family4 (cs ∘ e) (e5.symm j) = family4 cs j := by rw [hfam, e5.apply_symm_apply]
        rwa [h2] at h1
      · rw [← Equiv.sum_comp e5.symm]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (Equiv.sum_comp (finCongr (hpos_symm j)) (u (e5.symm j))).symm
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fun j k => u (e5 j) (Fin.cast (hpos j).symm k), fun j k => ?_, ?_⟩
      · have h1 := hu (e5 j) (Fin.cast (hpos j).symm k)
        rwa [hfam j]
      · rw [← Equiv.sum_comp e5]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (Equiv.sum_comp (finCongr (hpos j).symm) (u (e5 j))).symm
  unfold mixedDeg4 Low48BentCycle.mixedDegree
  have himg_eq : ((S.map e.symm.toEmbedding).image Fin.castSucc).map e5.toEmbedding =
      S.image Fin.castSucc := by
    ext x
    simp only [Finset.mem_map, Finset.mem_image, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, ⟨i, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j, hj, by rw [he5_cast, e.apply_symm_apply]⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(e.symm j).castSucc, ⟨e.symm j, ⟨j, hj, rfl⟩, rfl⟩, by rw [he5_cast, e.apply_symm_apply]⟩
  have hcard : ((S.map e.symm.toEmbedding).image Fin.castSucc).card = (S.image Fin.castSucc).card := by
    rw [← himg_eq, Finset.card_map]
  rw [hcard]
  congr 1
  refine Finset.sum_bij (fun J _ => J.map e5.toEmbedding) ?_ ?_ ?_ ?_
  · intro J hJ
    rw [Finset.mem_powerset] at hJ ⊢
    rw [← himg_eq]
    exact Finset.map_subset_map.mpr hJ
  · intro J1 _ J2 _ hEq
    exact Finset.map_injective e5.toEmbedding hEq
  · intro K hK
    rw [Finset.mem_powerset] at hK
    refine ⟨K.map e5.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      have hy' := hK hy
      rw [← himg_eq] at hy'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy'
      simpa using hz
    · ext x; simp
  · intro J _
    rw [Finset.card_map]
    congr 1
    exact congrArg (fun p : Polynomial ℚ => p.coeff (S.image Fin.castSucc).card)
      (affineHilbertPolynomial_comap_congr (hdiag J))

/-- `mixedDeg4 cs C {i} = curveDeg4 C (cs i)` for any slot `i : Fin 4` whenever the other three
classes sum to at least `unitClass4`. -/
theorem mixedDeg4_curve_eq_curveDeg4_at {C : Ideal Poly4} (hdim : DimLE4 C 1)
    {cs : Fin 4 → Class4} (hc : ∀ j, Chamber4 (cs j).1) {i : Fin 4}
    (hcov : leClass4 unitClass4 (let e := Equiv.swap (0 : Fin 4) i
      addClass4 (cs (e 1)) (addClass4 (cs (e 2)) (cs (e 3))))) :
    mixedDeg4 cs C {i} = curveDeg4 C (cs i) := by
  let e : Fin 4 ≃ Fin 4 := Equiv.swap 0 i
  have hperm := mixedDeg4_comp_equiv e cs C {i}
  have hmap : ({i} : Finset (Fin 4)).map e.symm.toEmbedding = {0} := by
    simp [e]
  rw [hmap] at hperm
  rw [← hperm]
  exact mixedDeg4_curve_eq_curveDeg4 hdim (fun j => hc (e j)) hcov

/-- General double-counting incidence bound for a family of degree `≤ k` polynomials matching
one fixed word `w` on `≥ T` of `n` nodes, when every non-common node fiber has size `≤ d`. -/
theorem incidence_bound {α : Type*} {k T : ℕ} (hkT : k < T) (w : I → K) {Γ : Finset α}
    (s : α → Polynomial K)
    (hinj : Set.InjOn s (Γ : Set α))
    (hdeg : ∀ γ ∈ Γ, (s γ).natDegree ≤ k)
    (hhits : ∀ γ ∈ Γ, T ≤ (Finset.univ.filter fun i : I => (s γ).eval (node i) = w i).card)
    (d : ℕ)
    (hfib : ∀ i : I, (∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ d) :
    (T - k) * (Γ.card - 1) ≤ (n7000 - T) * d := by
  classical
  rcases Finset.eq_empty_or_nonempty Γ with rfl | ⟨γ0, hγ0⟩
  · simp
  let hits (γ : α) : Finset I := Finset.univ.filter fun i : I => (s γ).eval (node i) = w i
  let misses : Finset I := Finset.univ \ hits γ0
  have hmiss_card : misses.card ≤ n7000 - T := by
    dsimp only [misses, hits, n7000]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      ProximityPrize.Benchmark.IRSProfile.card_index]
    have := hhits γ0 hγ0
    omega
  have hrow : ∀ γ ∈ Γ.erase γ0, T - k ≤ (misses.filter fun i => i ∈ hits γ).card := by
    intro γ hγ
    have hγΓ := Finset.mem_of_mem_erase hγ
    have hne : γ ≠ γ0 := Finset.ne_of_mem_erase hγ
    have hsne : s γ - s γ0 ≠ 0 := sub_ne_zero.mpr (fun heq => hne (hinj hγΓ hγ0 heq))
    have hover : (hits γ ∩ hits γ0).card ≤ k := by
      have hsub : (hits γ ∩ hits γ0).image node ⊆ (s γ - s γ0).roots.toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hsne, Polynomial.IsRoot, Polynomial.eval_sub]
        have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
        rw [h1, h2, sub_self]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ node.injective] at hcard
      have hroots := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (s γ - s γ0))
      have hdsub : (s γ - s γ0).natDegree ≤ k :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg γ hγΓ) (hdeg γ0 hγ0))
      omega
    have heq : misses.filter (fun i => i ∈ hits γ) = hits γ \ hits γ0 := by
      ext i; simp [misses, and_comm]
    rw [heq]
    have hsplit := Finset.card_sdiff_add_card_inter (hits γ) (hits γ0)
    have hh : T ≤ (hits γ).card := hhits γ hγΓ
    omega
  have hcol : ∀ i ∈ misses, ((Γ.erase γ0).filter fun γ => i ∈ hits γ).card ≤ d := by
    intro i hi
    have hmiss : (s γ0).eval (node i) ≠ w i :=
      fun heq => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    refine (Finset.card_le_card ?_).trans (hfib i ⟨γ0, hγ0, hmiss⟩)
    intro γ hγ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase h1, (Finset.mem_filter.mp h2).2⟩
  calc (T - k) * (Γ.card - 1)
      = ∑ _γ ∈ Γ.erase γ0, (T - k) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hγ0, mul_comm]
    _ ≤ ∑ γ ∈ Γ.erase γ0, (misses.filter fun i => i ∈ hits γ).card := Finset.sum_le_sum hrow
    _ = ∑ i ∈ misses, ((Γ.erase γ0).filter fun γ => i ∈ hits γ).card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
    _ ≤ ∑ _i ∈ misses, d := Finset.sum_le_sum hcol
    _ = misses.card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n7000 - T) * d := Nat.mul_le_mul_right d hmiss_card

/-- Helper: counting shifts `γ ∈ Γ_C` on a 1D prime `C` cut properly by `D ∉ C` of class `c`. -/
theorem curve_proper_cut_countS {α : Type*} {Γ : Finset α}
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {c : Class4} (_hc : Chamber4 c.1) {D : Poly4} (hD : HasCap4 D c) (hprop : D ∉ C)
    (pt : α → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set α))
    {Γ_C : Finset α} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ))
    (honD : ∀ γ ∈ Γ_C, MvPolynomial.eval (pt γ) D = 0) :
    (Γ_C.card : ℚ) ≤ curveDeg4 C c := by
  classical
  let cs : Fin 4 → Class4 := ![c, unitClass4, unitClass4, unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 1) (by simp [cs, leClass4, leCap4, unitClass4, unitCap4])
  have hdiv := divisorBound4_poly4 hcov C ∅ 0 hP (by simp) (by simpa using hdim) D
    (by simpa [cs] using hD) hprop Γ_C (fun γ => pointKer4 (pt γ)) (fun _ => 1)
    (fun a ha b hb heq => hinj (hsub ha) (hsub hb) (pointKer4_injective heq))
    (fun γ hγ => point_component4_poly4 hP hdim (honC γ hγ) hprop (honD γ hγ))
  have hsum : ∑ γ ∈ Γ_C, ((1 : ℕ) : ℚ) * mixedDeg4 cs (pointKer4 (pt γ)) ∅ = (Γ_C.card : ℚ) := by
    simp [mixedDeg4_pointKer4]
  rw [hsum] at hdiv
  simpa [cs, curveDeg4] using hdiv

theorem curve_proper_cut_count {h A : ℕ} {u del} (_M : P1.ModelAt h u del) {Γ : Finset K}
    (_F : P1.FamilyAt A _M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {c : Class4} (hc : Chamber4 c.1) {D : Poly4} (hD : HasCap4 D c) (hprop : D ∉ C)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ))
    (honD : ∀ γ ∈ Γ_C, MvPolynomial.eval (pt γ) D = 0) :
    (Γ_C.card : ℚ) ≤ curveDeg4 C c :=
  curve_proper_cut_countS hP hdim hc hD hprop pt hinj hsub honC honD

def lowerJetPointS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (γ : α) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, 0, 0]

lemma lowerJetPointS_injOn {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) : Set.InjOn (lowerJetPointS F) (Γ : Set α) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [lowerJetPointS, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)

lemma eval_lowerJetPointS_eq_static {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (γ : α) {f : Poly4}
    (hZ : IsZFree f) (hE : ∀ m ∈ f.support, m 2 = 0) :
    MvPolynomial.eval (lowerJetPointS F γ) f = MvPolynomial.eval (staticJetPointS F γ) f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i
  · rfl
  · rfl
  · change lowerJetPointS F γ 2 ^ m 2 = staticJetPointS F γ 2 ^ m 2
    rw [hE m hm, pow_zero, pow_zero]
  · change lowerJetPointS F γ 3 ^ m 3 = staticJetPointS F γ 3 ^ m 3
    rw [hZ m hm, pow_zero, pow_zero]

/-- Lower-order static jet point `(sL, sL', 0, 0) ∈ BaseField^4` of a retained shift `γ`. -/
def lowerJetPoint {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, 0, 0]

lemma lowerJetPoint_injOn {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) : Set.InjOn (lowerJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [lowerJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)

lemma eval_lowerJetPoint_eq_static {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) {f : Poly4}
    (hZ : IsZFree f) (hE : ∀ m ∈ f.support, m 2 = 0) :
    MvPolynomial.eval (lowerJetPoint M F γ) f = MvPolynomial.eval (staticJetPoint M F γ) f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i
  · rfl
  · rfl
  · change lowerJetPoint M F γ 2 ^ m 2 = staticJetPoint M F γ 2 ^ m 2
    rw [hE m hm, pow_zero, pow_zero]
  · change lowerJetPoint M F γ 3 ^ m 3 = staticJetPoint M F γ 3 ^ m 3
    rw [hZ m hm, pow_zero, pow_zero]

/-- Elementary Static Curve Bound (`static_curve_count_gen`), parameterized by any point map `pt`
that agrees with `staticJetPoint` on `(Y, Z)` (and on `E` when `h = 2`).
Handles both `staticJetPoint` (`h ∈ {1, 2}`) and `lowerJetPoint` (`h = 1`).
Whenever `Y` is not constant on `C` (or `1 ≤ curveDeg C (P, 0)`), `|Γ_C| ≤ Cstat k * curveDeg C (P, 0)`;
when `Y` is constant on `C`, `|Γ_C| ≤ 1`. -/
theorem static_curve_count_constYS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) {C : Ideal Poly4} {c : BaseField}
    (hY : MvPolynomial.X 0 - MvPolynomial.C c ∈ C)
    (pt : α → Fin 4 → BaseField)
    (hpt0 : ∀ γ ∈ Γ, pt γ 0 = algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))
    {Γ_C : Finset α} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    Γ_C.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have h1 := RingHom.mem_ker.mp (honC a ha hY)
  have h2 := RingHom.mem_ker.mp (honC b hb hY)
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h1 h2
  rw [hpt0 a (hsub ha)] at h1
  rw [hpt0 b (hsub hb)] at h2
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField (h1.trans h2.symm)
  exact F.distinct (hsub ha) (hsub hb)
    (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)

theorem static_curve_count_constY {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {C : Ideal Poly4} {c : BaseField}
    (hY : MvPolynomial.X 0 - MvPolynomial.C c ∈ C)
    (pt : K → Fin 4 → BaseField)
    (hpt0 : ∀ γ ∈ Γ, pt γ 0 = algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    Γ_C.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have h1 := RingHom.mem_ker.mp (honC a ha hY)
  have h2 := RingHom.mem_ker.mp (honC b hb hY)
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h1 h2
  rw [hpt0 a (hsub ha)] at h1
  rw [hpt0 b (hsub hb)] at h2
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField (h1.trans h2.symm)
  exact F.distinct (hsub ha) (hsub hb)
    (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)

theorem static_curve_count_genS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_lo : b7000 ≤ k) (hk_hi : k ≤ b7000 + 4527)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (pt : α → Fin 4 → BaseField)
    (hinj : Set.InjOn pt (Γ : Set α))
    (heval_eq : ∀ γ ∈ Γ, ∀ f : Poly4, IsZFree f → (h = 1 → ∀ m ∈ f.support, m 2 = 0) →
      MvPolynomial.eval (pt γ) f = MvPolynomial.eval (staticJetPointS F γ) f)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset α} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := by
  classical
  have hkT : k < T7000 := by dsimp only [b7000, T7000] at *; omega
  have hkp : k < p7000 := by dsimp only [b7000, p7000] at *; omega
  have hk3 : 3 ≤ k := by dsimp only [b7000] at *; omega
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hsepCap : HasCap4 (sepH h R) (P, 0) := by
    rcases P with ⟨d, t, u, w⟩
    rcases hh with rfl | rfl
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) (hasCap4_sepH_1 hRcap)
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hRcap)
  have hsepZ : IsZFree (sepH h R) := isZFree_sepH h hRZ
  have hsepE : h = 1 → ∀ m ∈ (sepH h R).support, m 2 = 0 := fun h1 => by
    subst h1; simp only [sepH, ↓reduceIte]; exact EFree_pderiv (hRE rfl) 1
  let Γ_bad := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0
  let Γ_good := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) ≠ 0
  have hcard_split : Γ_C.card = Γ_bad.card + Γ_good.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := Γ_C) (p := fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0)
    simpa [Γ_bad, Γ_good] using this.symm
  have hbad_le : (Γ_bad.card : ℚ) ≤ curveDeg4 C (P, 0) :=
    curve_proper_cut_countS hP hdim hCh hsepCap hsep_nC pt hinj
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hdeg_s : ∀ γ ∈ Γ, (F.scalar γ).natDegree ≤ k := F.deg_le
  have hhits_s : ∀ γ ∈ Γ, T7000 ≤ (Finset.univ.filter fun i : I => (F.scalar γ).eval (node i) = w i).card :=
    F.hits
  have hnn : 0 ≤ curveDeg4 C (P, 0) := le_trans (by norm_num) hdeg_pos
  rcases Finset.eq_empty_or_nonempty Γ_good with hge | ⟨γ_ex, hγ_ex⟩
  · rw [hcard_split, hge, Finset.card_empty, add_zero]
    have h1C : (1 : ℚ) ≤ (Cstat k : ℚ) := by
      have : 1 ≤ Cstat k := le_trans (by omega : 1 ≤ 4 * k) (le_max_left _ _)
      exact_mod_cast this
    calc (Γ_bad.card : ℚ) ≤ 1 * curveDeg4 C (P, 0) := by simpa using hbad_le
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right h1C hnn
  · have hfib : ∀ i : I, (∃ γ ∈ Γ_good, (F.scalar γ).eval (node i) ≠ w i) →
        ((Γ_good.filter fun γ => (F.scalar γ).eval (node i) = w i).card : ℚ) ≤
          (2 * k : ℚ) * curveDeg4 C (P, 0) := by
      intro i ⟨γ0, hγ0, hmiss⟩
      let Q := taylorCut h R k (nodeL i) (algebraMap K L (w i))
      have hQ_cap : HasCap4 Q (scaleClass4 (2 * k) (P, 0)) :=
        hasCap4_taylorCut hCh h hh hact hRcap k hk3 _ _
      have hQZ : IsZFree Q := isZFree_taylorCut h hRZ k _ _
      have hQE : h = 1 → ∀ m ∈ Q.support, m 2 = 0 := by
        intro h1; subst h1
        have hQE_cd : ∀ r, ∀ m ∈ (clearedDeriv 1 R k r).support, m 2 = 0 := by
          intro r m hm
          have hE0 : ∀ n ∈ (MvPolynomial.X (0 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hE1 : ∀ n ∈ (MvPolynomial.X (1 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          unfold clearedDeriv at hm
          split_ifs at hm
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE0 m2 hm2]
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE1 m2 hm2]
          · exfalso; omega
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, EFree_num1 (hRE rfl) _ m2 hm2]
        intro m hm
        unfold Q taylorCut at hm
        rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1' | h2'
        · have hsumE : ∀ (s : Finset ℕ) (f : ℕ → Poly4),
              (∀ r ∈ s, ∀ n ∈ (f r).support, n 2 = 0) → ∀ n ∈ (∑ r ∈ s, f r).support, n 2 = 0 := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => intro n hn; simp at hn
            | insert a s ha ihs =>
              intro n hn; rw [Finset.sum_insert ha] at hn
              rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with ha' | hs'
              · exact hf a (Finset.mem_insert_self a s) n ha'
              · exact ihs (fun r hr => hf r (Finset.mem_insert_of_mem hr)) n hs'
          refine hsumE _ _ (fun r _ n hn => ?_) m h1'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          simp [hQE_cd r m2 hm2]
        · rw [MvPolynomial.support_neg] at h2'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2')
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          simp [hEpow _ m2 hm2]
      have hQ_eval : ∀ γ ∈ Γ_good,
          MvPolynomial.eval (pt γ) Q =
            MvPolynomial.eval (pt γ) (sepH h R) ^ (2 * (k - h) - 1) *
              algebraMap (Polynomial L) BaseField
                (Polynomial.C ((liftPoly (F.scalar γ)).eval (nodeL i) - algebraMap K L (w i))) := by
        intro γ hγ
        have hγΓ : γ ∈ Γ := hsub (Finset.mem_filter.mp hγ).1
        rw [heval_eq γ hγΓ Q hQZ hQE, heval_eq γ hγΓ (sepH h R) hsepZ hsepE]
        have hR0 : MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) R = 0 := by
          have := RingHom.mem_ker.mp (honC γ (Finset.mem_filter.mp hγ).1 hRinC)
          rw [heval_eq γ hγΓ R hRZ hRE] at this
          simpa [staticJetPointS, polyJetPoint] using this
        have hdegL : (liftPoly (F.scalar γ)).natDegree ≤ k := by
          rw [liftPoly, Polynomial.natDegree_map]; exact hdeg_s γ hγΓ
        simpa [staticJetPointS, polyJetPoint, Q] using
          eval_taylorCut h hh hRZ hRE (by omega) hkp (nodeL i) (algebraMap K L (w i))
            (liftPoly (F.scalar γ)) hdegL hR0
      have hQ_nC : Q ∉ C := by
        intro hQinC
        have h0 : MvPolynomial.eval (pt γ0) Q = 0 :=
          RingHom.mem_ker.mp (honC γ0 (Finset.mem_filter.mp hγ0).1 hQinC)
        rw [hQ_eval γ0 hγ0] at h0
        have hS0 : MvPolynomial.eval (pt γ0) (sepH h R) ≠ 0 :=
          (Finset.mem_filter.mp hγ0).2
        have hdiff0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hS0)
        have hC0 : Polynomial.C ((liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (w i)) = 0 :=
          IsFractionRing.injective (Polynomial L) BaseField (by simpa using hdiff0)
        have hsub0 : (liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (w i) = 0 :=
          Polynomial.C_eq_zero.mp hC0
        have hev : (liftPoly (F.scalar γ0)).eval (nodeL i) = algebraMap K L ((F.scalar γ0).eval (node i)) := by
          rw [liftPoly, nodeL, Polynomial.eval_map_apply]
        rw [hev, sub_eq_zero] at hsub0
        exact hmiss ((algebraMap K L).injective hsub0)
      have hcut := curve_proper_cut_countS hP hdim (chamber4_scale hCh (2 * k)) hQ_cap hQ_nC
        pt hinj (Γ_C := Γ_good.filter fun γ => (F.scalar γ).eval (node i) = w i)
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
        (fun γ hγ => honC γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => by
          have hγg := (Finset.mem_filter.mp hγ).1
          have hhit : (F.scalar γ).eval (node i) = w i := (Finset.mem_filter.mp hγ).2
          rw [hQ_eval γ hγg]
          have hev : (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (w i) := by
            rw [liftPoly, nodeL, Polynomial.eval_map_apply, hhit]
          rw [hev, sub_self, map_zero, map_zero, mul_zero])
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut.trans_eq (curveDeg4_scale hdim hCh (c := (P, 0)) (2 * k))
    let dNat : ℕ := ⌊(2 * k : ℚ) * curveDeg4 C (P, 0)⌋₊
    have hinc := incidence_bound hkT w F.scalar
      (F.distinct.mono ((Finset.filter_subset _ _).trans hsub))
      (fun γ hγ => hdeg_s γ (hsub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => hhits_s γ (hsub (Finset.mem_filter.mp hγ).1))
      dNat (fun i hi => Nat.le_floor (hfib i hi))
    have hincQ : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := by
      have h1 : (((T7000 - k) * (Γ_good.card - 1) : ℕ) : ℚ) ≤ (((n7000 - T7000) * dNat : ℕ) : ℚ) := by
        exact_mod_cast hinc
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_nonneg (by positivity : (0 : ℚ) ≤ (2 * k : ℚ)) hnn)) (Nat.cast_nonneg _))
    have hpos_g : 1 ≤ Γ_good.card := Finset.card_pos.mpr ⟨γ_ex, hγ_ex⟩
    have hTpos : (0 : ℚ) < ((T7000 - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < T7000 - k by omega)
    have hceil_le : ((2 * k * (n7000 - T7000) : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * ((T7000 - k : ℕ) : ℚ) := by
      have hnat : 2 * k * (n7000 - T7000) ≤
          (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) * (T7000 - k) := by
        have hD : 0 < T7000 - k := by omega
        have hdm := Nat.div_add_mod (2 * k * (n7000 - T7000) + (T7000 - k) - 1) (T7000 - k)
        have hmod := Nat.mod_lt (2 * k * (n7000 - T7000) + (T7000 - k) - 1) hD
        rw [Nat.mul_comm] at hdm
        omega
      exact_mod_cast hnat
    have hCstat_ge : (2 : ℚ) + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) ≤
        (Cstat k : ℚ) := by
      exact_mod_cast (le_max_right (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k)))
    have hgood_le : ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
      have hmul : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
          ((T7000 - k : ℕ) : ℚ) *
            ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0)) := by
        calc ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ)
            ≤ ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := hincQ
          _ = ((2 * k * (n7000 - T7000) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by push_cast; ring
          _ ≤ ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) *
                ((T7000 - k : ℕ) : ℚ)) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hceil_le hnn
          _ = _ := by ring
      exact le_of_mul_le_mul_left hmul hTpos
    have hcardQ : (Γ_C.card : ℚ) = (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ) := by
      have : Γ_C.card = Γ_bad.card + 1 + (Γ_good.card - 1) := by omega
      exact_mod_cast this
    rw [hcardQ]
    calc (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ)
        ≤ curveDeg4 C (P, 0) + curveDeg4 C (P, 0) +
            (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
          linarith
      _ = (2 + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ)) * curveDeg4 C (P, 0) := by
          ring
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hCstat_ge hnn

theorem static_curve_count_gen {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (_hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4527)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (pt : K → Fin 4 → BaseField)
    (hinj : Set.InjOn pt (Γ : Set K))
    (heval_eq : ∀ γ ∈ Γ, ∀ f : Poly4, IsZFree f → (h = 1 → ∀ m ∈ f.support, m 2 = 0) →
      MvPolynomial.eval (pt γ) f = MvPolynomial.eval (staticJetPoint M F γ) f)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead.toNat) : ℚ) * curveDeg4 C (P, 0) :=
  static_curve_count_genS (ScalarFam.ofModel M F) (Nat.le_add_right _ _) (by omega)
    hP hdim hCh h hh hact hRcap hRE hRinC hsep_nC pt hinj heval_eq hdeg_pos hsub honC

theorem static_curve_countS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_lo : b7000 ≤ k) (hk_hi : k ≤ b7000 + 4527)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset α} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (staticJetPointS F γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) :=
  static_curve_count_genS F hk_lo hk_hi hP hdim hCh h hh hact hRcap hRE hRinC hsep_nC
    (staticJetPointS F) (staticJetPointS_injOn F) (fun _ _ _ _ _ => rfl) hdeg_pos hsub honC

theorem static_curve_count {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4527)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (staticJetPoint M F γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead.toNat) : ℚ) * curveDeg4 C (P, 0) :=
  static_curve_count_gen M F hlo hhi hP hdim hCh h hh hact hRcap hRE hRinC hsep_nC
    (staticJetPoint M F) (staticJetPoint_injOn M F) (fun _ _ _ _ _ => rfl) hdeg_pos hsub honC

/-! ### 6. Static Lower-Order (`E`-Free) Bound (`static_lower_count`) -/

lemma one_le_curveDeg4_of_nonconstYS {α : Type*} {Γ : Finset α}
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (hd : 1 ≤ P.1)
    (pt : α → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set α))
    {γ : α} (hγ : γ ∈ Γ) (honC : C ≤ pointKer4 (pt γ))
    (hY : MvPolynomial.X 0 - MvPolynomial.C (pt γ 0) ∉ C) :
    1 ≤ curveDeg4 C (P, 0) := by
  have hcap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C (pt γ 0)) (P, 0) :=
    hasCap4_sub (hasCap4_mono (leClass4_mk hd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0) (hasCap4_C _ _)
  have hc := curve_proper_cut_countS hP hdim hCh hcap hY pt hinj (Γ_C := {γ})
    (Finset.singleton_subset_iff.mpr hγ)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact honC)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; simp)
  simpa using hc

lemma one_le_curveDeg4_of_nonconstY {h A : ℕ} {u del} (_M : P1.ModelAt h u del) {Γ : Finset K}
    (_F : P1.FamilyAt A _M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (hd : 1 ≤ P.1)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {γ : K} (hγ : γ ∈ Γ) (honC : C ≤ pointKer4 (pt γ))
    (hY : MvPolynomial.X 0 - MvPolynomial.C (pt γ 0) ∉ C) :
    1 ≤ curveDeg4 C (P, 0) :=
  one_le_curveDeg4_of_nonconstYS hP hdim hCh hd pt hinj hγ honC hY

/-- Exact `M4 (d, d, 0, d) (d, d, 0, d) (1, 1, 1, 2) = d ^ 2`. -/
lemma M4_lower_sq (d : ℕ) : M4 (d, d, 0, d) (d, d, 0, d) (1, 1, 1, 2) = (d : ℤ) ^ 2 := by
  unfold M4 M4Z cap4Z
  ring

theorem static_lower_irred_countS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_lo : b7000 ≤ k) (hk_hi : k ≤ b7000 + 4527)
    {d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p7000)
    {R : Poly4} (hirr : Irreducible R)
    (hRcap : HasCap4 R ((d, d, 0, d), 0))
    {Γ_R : Finset α} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPointS F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ (Cstat k : ℚ) * (d : ℚ) ^ 2 := by
  classical
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hRE : ∀ m ∈ R.support, m 2 = 0 := fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1
  by_cases hsep0 : MvPolynomial.pderiv 1 R = 0
  · have hZ0 : ∀ m ∈ R.support, m 1 = 0 := by
      intro m hm
      by_contra hne
      have hpos : 0 < m 1 := Nat.pos_of_ne_zero hne
      have hlt : m 1 < p7000 := by
        have hm_cap := hRcap m hm
        simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
        omega
      let m' := m - Finsupp.single 1 1
      have hm_eq : m' + Finsupp.single 1 1 = m := by
        ext i; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hi
        · subst hi; omega
        · omega
      have hc := congrArg (fun p : Poly4 => p.coeff m') hsep0
      rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hm_eq] at hc
      have hm'1 : (m' 1 + 1 : ℕ) = m 1 := by
        have := congrFun (congrArg DFunLike.coe hm_eq) 1
        simp at this; omega
      change R.coeff m * ((m' 1 + 1 : ℕ) : BaseField) = 0 at hc
      rw [hm'1] at hc
      rcases mul_eq_zero.mp hc with h0 | h0
      · exact MvPolynomial.mem_support_iff.mp hm h0
      · exact natCast_ne_zero_baseField hpos hlt h0
    let r : Polynomial BaseField := ∑ m ∈ R.support, Polynomial.monomial (m 0) (R.coeff m)
    have hR_eq : R = Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) r := by
      rw [R.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four, hZ0 m hm, hRE m hm, hRZ m hm, pow_zero, pow_zero, pow_zero,
        mul_one, mul_one, mul_one]
    have hr_irr : Irreducible r := by
      have hne : r ≠ 0 := fun h0 => hirr.ne_zero (by rw [hR_eq, h0, map_zero])
      let ret : Poly4 →+* Polynomial BaseField :=
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0, 0]
      have hret : ∀ p : Polynomial BaseField, ret (Polynomial.aeval (MvPolynomial.X 0) p) = p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n c => simp [ret, Polynomial.C_mul_X_pow_eq_monomial]
      refine ⟨fun hu => hirr.not_isUnit (by rw [hR_eq]; exact hu.map (Polynomial.aeval (MvPolynomial.X 0)).toRingHom),
        fun a b hab => ?_⟩
      have hmul : R = Polynomial.aeval (MvPolynomial.X 0) a * Polynomial.aeval (MvPolynomial.X 0) b := by
        rw [hR_eq, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) a)) := ha.map ret
        rwa [hret] at hu'
      · right
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) b)) := hb.map ret
        rwa [hret] at hu'
    have hcard1 : Γ_R.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have hev : ∀ γ ∈ Γ_R, r.eval (staticJetPointS F γ 0) = 0 := by
        intro γ hγ
        have h0 := honR γ hγ
        rw [hR_eq] at h0
        have hcomp : ∀ p : Polynomial BaseField,
            MvPolynomial.eval (staticJetPointS F γ) (Polynomial.aeval (MvPolynomial.X 0) p) =
              p.eval (staticJetPointS F γ 0) := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp [map_add, hp, hq]
          | monomial n c => simp [Polynomial.eval_monomial]
        rwa [hcomp] at h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hev a ha)
      have hlin_nu : ¬ IsUnit (Polynomial.X - Polynomial.C (staticJetPointS F a 0)) := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_X_sub_C] at h0
        exact one_ne_zero h0
      have hq_u : IsUnit q := (hr_irr.isUnit_or_isUnit hq).resolve_left hlin_nu
      have hq_ne : q ≠ 0 := hq_u.ne_zero
      have hq_C : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hq_u)
      have hq0_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hq_C, h0, map_zero])
      have hb0 := hev b hb
      rw [hq, hq_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_C] at hb0
      have hab_eq : staticJetPointS F a 0 = staticJetPointS F b 0 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right hq0_ne)).symm
      exact staticJetPointS_injOn F (hsub ha) (hsub hb) (by
        have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
          IsFractionRing.injective (Polynomial L) BaseField hab_eq
        have hs : F.scalar a = F.scalar b :=
          Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
        funext i; simp [staticJetPointS, hs])
    have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [b7000] at *; omega : 1 ≤ 4 * k) (le_max_left _ _)
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    have hnat : Γ_R.card ≤ Cstat k * d ^ 2 := hcard1.trans (Nat.mul_le_mul hC1 hd2)
    exact_mod_cast hnat
  · let π : Poly4 →ₐ[BaseField] MvPolynomial (Fin 2) BaseField :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0, 0]
    let ι2 : MvPolynomial (Fin 2) BaseField →ₐ[BaseField] Poly4 :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
    have hπι : ∀ p : MvPolynomial (Fin 2) BaseField, π (ι2 p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp]
        fin_cases i <;> simp [π, ι2]
    have hιπ_free : ∀ f : Poly4, IsZFree f → (∀ m ∈ f.support, m 2 = 0) → ι2 (π f) = f := by
      intro f hfZ hfE
      rw [f.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
        hfE m hm, hfZ m hm, pow_zero, pow_zero, mul_one, mul_one]
      simp [π, ι2]
    have hR_irr2 : Irreducible (π R) := by
      refine ⟨fun hu => hirr.not_isUnit (by rw [← hιπ_free R hRZ hRE]; exact hu.map ι2.toRingHom), fun a b hab => ?_⟩
      have hmul : R = ι2 a * ι2 b := by rw [← hιπ_free R hRZ hRE, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left; simpa [hπι] using ha.map π.toRingHom
      · right; simpa [hπι] using hb.map π.toRingHom
    let C : Ideal Poly4 := Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R}
    have hker_sub : ∀ p : Poly4, p - ι2 (π p) ∈ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq =>
        rw [map_add, map_add, show p + q - (ι2 (π p) + ι2 (π q)) = (p - ι2 (π p)) + (q - ι2 (π q)) by ring]
        exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]
        have hid : p * MvPolynomial.X i - ι2 (π p) * ι2 (π (MvPolynomial.X i)) =
            (p - ι2 (π p)) * MvPolynomial.X i + ι2 (π p) * (MvPolynomial.X i - ι2 (π (MvPolynomial.X i))) := by
          ring
        rw [hid]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
        fin_cases i
        · simp [π, ι2]
        · simp [π, ι2]
        · change MvPolynomial.X 2 - ι2 (π (MvPolynomial.X 2)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inr rfl)
        · change MvPolynomial.X 3 - ι2 (π (MvPolynomial.X 3)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inl rfl)
    have hC_eq : C = (Ideal.span {π R}).comap π.toRingHom := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro f (rfl | rfl | rfl)
        · simp [π]
        · simp [π]
        · exact Ideal.subset_span rfl
      · intro f hf
        rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hf
        obtain ⟨q, hq⟩ := hf
        have hq' : π f = π R * q := hq
        have hspan_le : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ C :=
          Ideal.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
        have hιπ_mem : ι2 (π f) ∈ C := by
          rw [hq', map_mul, hιπ_free R hRZ hRE]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        have := Ideal.add_mem C (hspan_le (hker_sub f)) hιπ_mem
        rwa [sub_add_cancel] at this
    have hC_prime : C.IsPrime := by
      rw [hC_eq]
      have : (Ideal.span {π R}).IsPrime :=
        (Ideal.span_singleton_prime hR_irr2.ne_zero).mpr hR_irr2.prime
      exact Ideal.IsPrime.comap π.toRingHom
    have hsep_nC : sepH 1 R ∉ C := by
      intro hmem
      rw [hC_eq, Ideal.mem_comap, Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hq' : π (sepH 1 R) = π R * q := hq
      have hd1 : (π (sepH 1 R)).degreeOf 1 < (π R).degreeOf 1 := by
        have hEq : π (sepH 1 R) = MvPolynomial.pderiv 1 (π R) := by
          rw [show sepH 1 R = MvPolynomial.pderiv 1 R by simp [sepH]]
          rw [R.as_sum, map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmon : MvPolynomial.monomial m (R.coeff m) =
              MvPolynomial.C (R.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, hRE m hm, hRZ m hm, pow_zero, pow_zero, mul_one, mul_one, mul_assoc]
          rw [hmon]
          simp [π, Derivation.leibniz, MvPolynomial.pderiv_X]
        rw [hEq]
        have hpos1 : 0 < (π R).degreeOf 1 := by
          by_contra h0; push Not at h0
          have hz : MvPolynomial.pderiv 1 (π R) = 0 := by
            ext e; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
            have : e + Finsupp.single 1 1 ∉ (π R).support := by
              intro hmem'
              have := MvPolynomial.le_degreeOf_of_mem_support 1 hmem'
              simp at this; omega
            rw [MvPolynomial.notMem_support_iff.mp this]; simp
          rw [← hEq] at hz
          have hsepZ := isZFree_sepH 1 hRZ
          have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
            simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
          have := hιπ_free (sepH 1 R) hsepZ hsepE
          rw [hz, map_zero] at this
          exact hsep0 (by simpa [sepH] using this.symm)
        rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hpos1]
        intro e he
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
        have hne_c : (π R).coeff (e + Finsupp.single 1 1) ≠ 0 := by
          intro h0; exact he (by simp [h0])
        have hle := MvPolynomial.le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hne_c)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
        omega
      have hne_s : π (sepH 1 R) ≠ 0 := by
        intro h0
        have hsepZ := isZFree_sepH 1 hRZ
        have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
          simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
        have := hιπ_free (sepH 1 R) hsepZ hsepE
        rw [h0, map_zero] at this
        exact hsep0 (by simpa [sepH] using this.symm)
      have hq_ne : q ≠ 0 := fun h0 => hne_s (by rw [hq', h0, mul_zero])
      have hdeg_mul := MvPolynomial.degreeOf_mul_eq (n := 1) hR_irr2.ne_zero hq_ne
      rw [← hq'] at hdeg_mul
      omega
    let cs : Fin 4 → Class4 := ![((d, d, 0, d), 0), UClass4, J0Class4, ((d, d, 0, d), 0)]
    have hChD : Chamber4 (d, d, 0, d) := by unfold Chamber4; dsimp only; omega
    have hcov : CoversCoords4 cs :=
      ⟨⟨2, by simp [cs, J0Class4]⟩, ⟨2, by simp [cs, J0Class4]⟩,
       ⟨2, by simp [cs, J0Class4]⟩, ⟨1, by simp [cs, UClass4]⟩⟩
    have hP0_prime : (Ideal.span ({MvPolynomial.X 3} : Set Poly4)).IsPrime :=
      (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 3)).mpr MvPolynomial.prime_X
    have hX3_reg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (MvPolynomial.X 3)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by
        simp [MvPolynomial.X_ne_zero]))
    have hdim3 : DimLE4 (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) 3 := by
      simpa using dimLE4_after_section hX3_reg dimLE4_bot
    have hX2_nP0 : MvPolynomial.X 2 ∉ Ideal.span ({MvPolynomial.X 3} : Set Poly4) := by
      rw [Ideal.mem_span_singleton]
      intro ⟨q, hq⟩
      have := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) hq
      simp at this
    have hP1_prime : (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)).IsPrime := by
      let π32 : Poly4 →+* MvPolynomial (Fin 2) BaseField := π.toRingHom
      have heq : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) = RingHom.ker π32 := by
        apply le_antisymm
        · rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π32, π]
        · intro f hf
          have h0 : π f = 0 := RingHom.mem_ker.mp hf
          have hsub := hker_sub f
          rw [h0, map_zero, sub_zero] at hsub
          exact hsub
      rw [heq]; exact RingHom.ker_isPrime π32
    have hX2_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) (MvPolynomial.X 2)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX2_nP0)
    have hP1_eq : Ideal.span ({MvPolynomial.X 3} : Set Poly4) ⊔ Ideal.span {MvPolynomial.X 2} =
        Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      rw [← Ideal.span_union]; congr 1
    have hdim2 : DimLE4 (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) 2 := by
      rw [← hP1_eq]; exact dimLE4_after_section hX2_reg hdim3
    have hR_nP1 : R ∉ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro hmem
      have hker : π R = 0 := by
        have hle : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ RingHom.ker π.toRingHom := by
          rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π]
        exact RingHom.mem_ker.mp (hle hmem)
      exact hR_irr2.ne_zero hker
    have hR_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) R) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_nP1)
    have hC_sup : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ⊔ Ideal.span {R} = C := by
      dsimp only [C]; rw [← Ideal.span_union]; congr 1; ext x; simp [or_assoc, or_comm]
    have hdim1 : DimLE4 C 1 := by
      rw [← hC_sup]; exact dimLE4_after_section hR_reg hdim2
    have hdegC_le : curveDeg4 C ((d, d, 0, d), 0) ≤ (d : ℚ) ^ 2 := by
      have hstep0 := properCut4_poly4 cs ⊥ ({0, 2, 3} : Finset (Fin 4)) 1 (by decide) (by simpa using dimLE4_bot)
        (MvPolynomial.X 3) (by simpa [cs] using hasCap4_X_3) hX3_reg
      have hstep1 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3}) ({0, 3} : Finset (Fin 4)) 2 (by decide)
        (by simpa using hdim3) (MvPolynomial.X 2) (by simpa [cs, J0Class4] using hasCap4_X_2) hX2_reg
      have hstep2 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) ({0} : Finset (Fin 4)) 3 (by decide)
        (by simpa using hdim2) R (by simpa [cs] using hRcap) hR_reg
      rw [bot_sup_eq] at hstep0
      rw [hP1_eq] at hstep1
      rw [hC_sup] at hstep2
      have hbot := mixedDeg4_bot_eq_I4 cs (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
      have hfin : insert (1 : Fin 4) ({0, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
      have hins1 : insert (2 : Fin 4) ({0, 3} : Finset (Fin 4)) = ({0, 2, 3} : Finset (Fin 4)) := by decide
      have hins2 : insert (3 : Fin 4) ({0} : Finset (Fin 4)) = ({0, 3} : Finset (Fin 4)) := by decide
      rw [hfin] at hstep0; rw [hins1] at hstep1; rw [hins2] at hstep2
      have hcur := mixedDeg4_curve_eq_curveDeg4 hdim1 (cs := cs)
        (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
        (by
          have h1 : cs 1 = UClass4 := rfl
          have h2 : cs 2 = J0Class4 := rfl
          have h3 : cs 3 = ((d, d, 0, d), 0) := rfl
          rw [h1, h2, h3]
          simp only [leClass4, leCap4, addClass4, addCap4, UClass4, J0Class4, unitClass4, unitCap4]
          omega)
      have hI4 : I4 (cs 0) (cs 1) (cs 2) (cs 3) = (d : ℤ) ^ 2 := by
        simp only [cs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, I4, UClass4, J0Class4,
          M4, M4Z, cap4Z]
        ring
      calc curveDeg4 C ((d, d, 0, d), 0)
          = mixedDeg4 cs C {0} := hcur.symm
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) {0, 3} := hstep2
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3}) {0, 2, 3} := hstep1
        _ ≤ mixedDeg4 cs ⊥ Finset.univ := hstep0
        _ = (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) := hbot
        _ = (d : ℚ) ^ 2 := by rw [hI4]; push_cast; rfl
    have honC : ∀ γ ∈ Γ_R, C ≤ pointKer4 (lowerJetPointS F γ) := by
      intro γ hγ
      rw [show C = Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R} from rfl, Ideal.span_le]
      rintro f (rfl | rfl | rfl)
      · simp [pointKer4, RingHom.mem_ker, lowerJetPointS]
      · simp [pointKer4, RingHom.mem_ker, lowerJetPointS]
      · rw [SetLike.mem_coe, pointKer4, RingHom.mem_ker, eval_lowerJetPointS_eq_static F γ hRZ hRE]
        exact honR γ hγ
    by_cases hconstY : ∃ c : BaseField, MvPolynomial.X 0 - MvPolynomial.C c ∈ C
    · obtain ⟨c, hc⟩ := hconstY
      have hc1 := static_curve_count_constYS F hc (lowerJetPointS F) (fun _ _ => rfl) hsub honC
      have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [b7000] at *; omega : 1 ≤ 4 * k) (le_max_left _ _)
      have hd2 : 1 ≤ d ^ 2 := by nlinarith
      exact_mod_cast (hc1.trans (Nat.mul_le_mul hC1 hd2))
    · push Not at hconstY
      rcases Finset.eq_empty_or_nonempty Γ_R with rfl | ⟨γ0, hγ0⟩
      · simp; positivity
      · have hdeg1 := one_le_curveDeg4_of_nonconstYS hC_prime hdim1 hChD hd1
          (lowerJetPointS F) (lowerJetPointS_injOn F) (hsub hγ0) (honC γ0 hγ0)
          (hconstY (lowerJetPointS F γ0 0))
        have hcnt := static_curve_count_genS F hk_lo hk_hi hC_prime hdim1 hChD 1 (Or.inl rfl)
          ⟨fun _ => hd1, fun h => by omega⟩ hRcap (fun _ => hRE)
          (Ideal.subset_span (by simp)) hsep_nC
          (lowerJetPointS F) (lowerJetPointS_injOn F)
          (fun γ _ f hfZ hfE => eval_lowerJetPointS_eq_static F γ hfZ (hfE rfl))
          hdeg1 hsub honC
        exact hcnt.trans (mul_le_mul_of_nonneg_left hdegC_le (Nat.cast_nonneg _))

theorem static_lower_irred_count {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (_hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4527)
    {d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p7000)
    {R : Poly4} (hirr : Irreducible R)
    (hRcap : HasCap4 R ((d, d, 0, d), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ (Cstat (b7000 + M.overhead.toNat) : ℚ) * (d : ℚ) ^ 2 :=
  static_lower_irred_countS (ScalarFam.ofModel M F) (Nat.le_add_right _ _) (by omega)
    hd1 hdp hirr hRcap hsub honR

theorem static_lower_countS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_lo : b7000 ≤ k) (hk_hi : k ≤ b7000 + 4527)
    {d0 : ℕ} (hdp : d0 < p7000)
    {R : Poly4} (hRne : R ≠ 0) (hRcap : HasCap4 R ((d0, d0, 0, d0), 0))
    {Γ_R : Finset α} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPointS F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ (cpConst k : ℚ) * (d0 : ℚ) ^ 2 := by
  classical
  have hC_le_cp : (Cstat k : ℚ) ≤ (cpConst k : ℚ) := by
    exact_mod_cast Cstat_le_cpConst k (by dsimp only [b7000, T7000] at *; omega)
  suffices hgen : ∀ (D : ℕ) (P : Poly4) (Γ_P : Finset α),
      P ≠ 0 → P.totalDegree ≤ D → D < p7000 →
      IsZFree P → (∀ m ∈ P.support, m 2 = 0) →
      Γ_P ⊆ Γ → (∀ γ ∈ Γ_P, MvPolynomial.eval (staticJetPointS F γ) P = 0) →
      (Γ_P.card : ℚ) ≤ (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 by
    have htd_le : R.totalDegree ≤ d0 := by
      refine Finset.sup_le fun m hm => ?_
      have hm_cap := hRcap m hm
      simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
    have hres := hgen d0 R Γ_R hRne htd_le hdp (isZFree_of_hasCap4 hRcap)
      (fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1) hsub honR
    have htdQ : (R.totalDegree : ℚ) ≤ (d0 : ℚ) := by exact_mod_cast htd_le
    calc (Γ_R.card : ℚ) ≤ (Cstat k : ℚ) * (R.totalDegree : ℚ) ^ 2 := hres
      _ ≤ (cpConst k : ℚ) * (d0 : ℚ) ^ 2 :=
          mul_le_mul hC_le_cp (sq_le_sq' (by linarith) htdQ) (sq_nonneg _) (Nat.cast_nonneg _)
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro P Γ_P hPne hPtd hDp hPZ hPE hPsub honP
    by_cases htd0 : P.totalDegree = 0
    · have hP_C : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc0 : P.coeff 0 ≠ 0 := fun h0 => hPne (by rw [hP_C, h0, map_zero])
      have hempty : Γ_P = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro γ hγ
        have h0 := honP γ hγ
        rw [hP_C, MvPolynomial.eval_C] at h0
        exact hc0 h0
      simp only [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · by_cases hirr : Irreducible P
      · have hPcap : HasCap4 P ((P.totalDegree, P.totalDegree, 0, P.totalDegree), 0) := by
          intro m hm
          have hdeg : m.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hdeg
          simp only [Support4Cap, Set.mem_ofPred_eq]
          have h2 := hPE m hm; have h3 := hPZ m hm
          omega
        exact static_lower_irred_countS F hk_lo hk_hi (Nat.pos_of_ne_zero htd0) (lt_of_le_of_lt hPtd hDp)
          hirr hPcap hPsub honP
      · have hnu : ¬ IsUnit P := by
          intro hu
          obtain ⟨u, hu⟩ := hu
          have h1 : (P * (u⁻¹ : Poly4ˣ)).totalDegree = 0 := by
            rw [← hu, Units.mul_inv]; simp
          rw [MvPolynomial.totalDegree_mul_of_isDomain hPne (Units.ne_zero _)] at h1
          omega
        have hfac : ∃ A B : Poly4, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          rw [irreducible_iff] at hirr
          push Not at hirr
          exact hirr hnu
        obtain ⟨A, B, hAB, hAnu, hBnu⟩ := hfac
        have hAne : A ≠ 0 := fun h0 => hPne (by rw [hAB, h0, zero_mul])
        have hBne : B ≠ 0 := fun h0 => hPne (by rw [hAB, h0, mul_zero])
        have hAtd_pos : 0 < A.totalDegree := by
          by_contra h0; push Not at h0
          have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hAnu (by rw [hAC]; exact (isUnit_iff_ne_zero.mpr (fun h => hAne (by rw [hAC, h, map_zero]))).map MvPolynomial.C)
        have hBtd_pos : 0 < B.totalDegree := by
          by_contra h0; push Not at h0
          have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hBnu (by rw [hBC]; exact (isUnit_iff_ne_zero.mpr (fun h => hBne (by rw [hBC, h, map_zero]))).map MvPolynomial.C)
        have htd_add : P.totalDegree = A.totalDegree + B.totalDegree := by
          rw [hAB]; exact MvPolynomial.totalDegree_mul_of_isDomain hAne hBne
        have hdeg_add_var : ∀ i : Fin 4, (A * B).degreeOf i = A.degreeOf i + B.degreeOf i :=
          fun i => MvPolynomial.degreeOf_mul_eq hAne hBne
        have hP3 : P.degreeOf 3 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPZ n hn))
        have hP2 : P.degreeOf 2 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPE n hn))
        have hAZ : IsZFree A := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hBZ : IsZFree B := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hAE : ∀ m ∈ A.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        have hBE : ∀ m ∈ B.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        let Γ_A := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPointS F γ) A = 0
        let Γ_B := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPointS F γ) B = 0
        have hcov : Γ_P ⊆ Γ_A ∪ Γ_B := by
          intro γ hγ
          have h0 := honP γ hγ
          rw [hAB, map_mul] at h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h2⟩)
        have hcard_le : Γ_P.card ≤ Γ_A.card + Γ_B.card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hA_cnt := ih A.totalDegree (by omega) A Γ_A hAne le_rfl (by omega) hAZ hAE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        have hB_cnt := ih B.totalDegree (by omega) B Γ_B hBne le_rfl (by omega) hBZ hBE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        calc (Γ_P.card : ℚ) ≤ (Γ_A.card : ℚ) + (Γ_B.card : ℚ) := by exact_mod_cast hcard_le
          _ ≤ (Cstat k : ℚ) * (A.totalDegree : ℚ) ^ 2 + (Cstat k : ℚ) * (B.totalDegree : ℚ) ^ 2 :=
              add_le_add hA_cnt hB_cnt
          _ ≤ (Cstat k : ℚ) * ((A.totalDegree : ℚ) + (B.totalDegree : ℚ)) ^ 2 := by
              have hnnC : (0 : ℚ) ≤ (Cstat k : ℚ) := Nat.cast_nonneg _
              have hnnAB : (0 : ℚ) ≤ 2 * (A.totalDegree : ℚ) * (B.totalDegree : ℚ) := by positivity
              nlinarith
          _ = (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 := by rw [htd_add]; push_cast; rfl

theorem static_lower_count {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (_hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4527)
    {d0 : ℕ} (hdp : d0 < p7000)
    {R : Poly4} (hRne : R ≠ 0) (hRcap : HasCap4 R ((d0, d0, 0, d0), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ (cpConst (b7000 + M.overhead.toNat) : ℚ) * (d0 : ℚ) ^ 2 :=
  static_lower_countS (ScalarFam.ofModel M F) (Nat.le_add_right _ _) (by omega)
    hdp hRne hRcap hsub honR

/-! ### 7. Moving Value Equation Bound (`moving_value_count`: `≤ a + p7000 * d`) -/

/-- `L` (the algebraic closure of `K`) is infinite. -/
lemma infinite_L : Infinite L := by
  refine Infinite.of_not_fintype fun hfin => ?_
  let p : Polynomial L := (∏ x : L, (Polynomial.X - Polynomial.C x)) + 1
  have hdeg_pos : 0 < (∏ x : L, (Polynomial.X - Polynomial.C x)).natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x]
    simp
  have hp_deg : p.degree ≠ 0 := by
    have h1 : p.natDegree = (∏ x : L, (Polynomial.X - Polynomial.C x)).natDegree := by
      dsimp only [p]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp)]
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg
  have hev : p.eval r = 1 := by
    dsimp only [p]
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp), zero_add]
  rw [Polynomial.IsRoot.def, hev] at hr
  exact one_ne_zero hr

/-- Helper for `moving_value_count`: Mobius + Frobenius substitution `Φ(z, v)` and `φ(z) = Φ(z, z^q)`
for a nonzero `(Z, E)`-free support `S ⊆ Support4Cap d 0 0 0 a` over `L`. -/
private lemma moving_value_univariate {q d a : ℕ} (hq0 : 0 < q) (ha_lt : a < q)
    (a0 a1 q1 : L) (ha0_ne : a0 ≠ 0) (hq1_ne : q1 ≠ 0)
    (S : Finset (Fin 4 →₀ ℕ)) (c : (Fin 4 →₀ ℕ) → L)
    (hScap : ∀ m ∈ S, m ∈ Support4Cap d 0 0 0 a)
    (m_wit : Fin 4 →₀ ℕ) (hm_wit : m_wit ∈ S) (hc_wit : c m_wit ≠ 0) :
    ∃ φ : Polynomial L, φ ≠ 0 ∧ φ.natDegree ≤ a + q * d ∧
      ∀ (zL yL : L), (a0 + a1 * zL ^ q) * yL = -(q1 * zL ^ q) →
        φ.eval zL = (a0 + a1 * zL ^ q) ^ d *
          ∑ m ∈ S, c m * yL ^ (m 0) * zL ^ (m 3) := by
  classical
  let Φ : MvPolynomial (Fin 2) L :=
    ∑ m ∈ S,
      MvPolynomial.C (c m) * (MvPolynomial.X 0) ^ (m 3) *
        (-(MvPolynomial.C q1 * MvPolynomial.X 1)) ^ (m 0) *
        (MvPolynomial.C a0 + MvPolynomial.C a1 * MvPolynomial.X 1) ^ (d - m 0)
  have hsum_supp0 : ∀ (s : Finset (Fin 4 →₀ ℕ)) (f : (Fin 4 →₀ ℕ) → MvPolynomial (Fin 2) L) (B : ℕ) (idx : Fin 2),
      (∀ m ∈ s, ∀ n ∈ (f m).support, n idx ≤ B) → ∀ n ∈ (∑ m ∈ s, f m).support, n idx ≤ B := by
    intro s f B idx hf
    induction s using Finset.induction_on with
    | empty => intro n hn; simp at hn
    | insert b s hb ih =>
      intro n hn; rw [Finset.sum_insert hb] at hn
      rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with h1 | h2
      · exact hf b (Finset.mem_insert_self b s) n h1
      · exact ih (fun m hm => hf m (Finset.mem_insert_of_mem hm)) n h2
  have hΦ_deg0 : ∀ e ∈ Φ.support, e 0 ≤ a := by
    refine hsum_supp0 S _ a 0 fun m hm n hn => ?_
    have hm_cap := hScap m hm
    simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
    obtain ⟨n1, hn1, n2, hn2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
    obtain ⟨n1a, hn1a, n1b, hn1b, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn1)
    obtain ⟨n1aa, hn1aa, n1ab, hn1ab, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn1a)
    have h0aa : n1aa 0 = 0 := by
      have := MvPolynomial.support_C_subset hn1aa; rw [Finset.mem_singleton] at this; subst this; rfl
    have h0ab : n1ab 0 ≤ a := by
      rw [MvPolynomial.X_pow_eq_monomial] at hn1ab
      have := MvPolynomial.support_monomial_subset hn1ab
      rw [Finset.mem_singleton] at this; subst this
      simpa using hm_cap.1
    have h0b : n1b 0 = 0 := by
      have hpow0 : ∀ r, ∀ u ∈ ((-(MvPolynomial.C q1 * MvPolynomial.X (1 : Fin 2))) ^ r).support, u 0 = 0 := by
        intro r
        induction r with
        | zero =>
          intro u hu
          rw [pow_zero, show (1 : MvPolynomial (Fin 2) L) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hu
          have := MvPolynomial.support_C_subset hu; rw [Finset.mem_singleton] at this; subst this; rfl
        | succ r ihr =>
          intro u hu; rw [pow_succ] at hu
          obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu)
          rw [MvPolynomial.support_neg] at hu2
          obtain ⟨u2a, hu2a, u2b, hu2b, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu2)
          have := MvPolynomial.support_C_subset hu2a; rw [Finset.mem_singleton] at this; subst this
          rw [MvPolynomial.support_X, Finset.mem_singleton] at hu2b; subst hu2b
          simp [ihr u1 hu1]
      exact hpow0 (m 0) n1b hn1b
    have h02 : n2 0 = 0 := by
      have hpow0 : ∀ r, ∀ u ∈ ((MvPolynomial.C a0 + MvPolynomial.C a1 * MvPolynomial.X (1 : Fin 2)) ^ r).support, u 0 = 0 := by
        intro r
        induction r with
        | zero =>
          intro u hu
          rw [pow_zero, show (1 : MvPolynomial (Fin 2) L) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hu
          have := MvPolynomial.support_C_subset hu; rw [Finset.mem_singleton] at this; subst this; rfl
        | succ r ihr =>
          intro u hu; rw [pow_succ] at hu
          obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu)
          rcases Finset.mem_union.mp (MvPolynomial.support_add hu2) with ha' | hb'
          · have := MvPolynomial.support_C_subset ha'; rw [Finset.mem_singleton] at this; subst this
            simp [ihr u1 hu1]
          · obtain ⟨u2a, hu2a, u2b, hu2b, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hb')
            have := MvPolynomial.support_C_subset hu2a; rw [Finset.mem_singleton] at this; subst this
            rw [MvPolynomial.support_X, Finset.mem_singleton] at hu2b; subst hu2b
            simp [ihr u1 hu1]
      exact hpow0 (d - m 0) n2 hn2
    simp only [Finsupp.add_apply]; omega
  have hΦ_deg1 : ∀ e ∈ Φ.support, e 1 ≤ d := by
    refine hsum_supp0 S _ d 1 fun m hm n hn => ?_
    have hm_cap := hScap m hm
    simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
    obtain ⟨n1, hn1, n2, hn2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
    obtain ⟨n1a, hn1a, n1b, hn1b, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn1)
    obtain ⟨n1aa, hn1aa, n1ab, hn1ab, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn1a)
    have h1aa : n1aa 1 = 0 := by
      have := MvPolynomial.support_C_subset hn1aa; rw [Finset.mem_singleton] at this; subst this; rfl
    have h1ab : n1ab 1 = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial] at hn1ab
      have := MvPolynomial.support_monomial_subset hn1ab
      rw [Finset.mem_singleton] at this; subst this; simp
    have h1b : n1b 1 ≤ m 0 := by
      have hpow1 : ∀ r, ∀ u ∈ ((-(MvPolynomial.C q1 * MvPolynomial.X (1 : Fin 2))) ^ r).support, u 1 ≤ r := by
        intro r
        induction r with
        | zero =>
          intro u hu
          rw [pow_zero, show (1 : MvPolynomial (Fin 2) L) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hu
          have := MvPolynomial.support_C_subset hu; rw [Finset.mem_singleton] at this; subst this; simp
        | succ r ihr =>
          intro u hu; rw [pow_succ] at hu
          obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu)
          rw [MvPolynomial.support_neg] at hu2
          obtain ⟨u2a, hu2a, u2b, hu2b, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu2)
          have := MvPolynomial.support_C_subset hu2a; rw [Finset.mem_singleton] at this; subst this
          rw [MvPolynomial.support_X, Finset.mem_singleton] at hu2b; subst hu2b
          have := ihr u1 hu1; simp; omega
      exact hpow1 (m 0) n1b hn1b
    have h12 : n2 1 ≤ d - m 0 := by
      have hpow1 : ∀ r, ∀ u ∈ ((MvPolynomial.C a0 + MvPolynomial.C a1 * MvPolynomial.X (1 : Fin 2)) ^ r).support, u 1 ≤ r := by
        intro r
        induction r with
        | zero =>
          intro u hu
          rw [pow_zero, show (1 : MvPolynomial (Fin 2) L) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hu
          have := MvPolynomial.support_C_subset hu; rw [Finset.mem_singleton] at this; subst this; simp
        | succ r ihr =>
          intro u hu; rw [pow_succ] at hu
          obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hu)
          rcases Finset.mem_union.mp (MvPolynomial.support_add hu2) with ha' | hb'
          · have := MvPolynomial.support_C_subset ha'; rw [Finset.mem_singleton] at this; subst this
            have := ihr u1 hu1; simp; omega
          · obtain ⟨u2a, hu2a, u2b, hu2b, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hb')
            have := MvPolynomial.support_C_subset hu2a; rw [Finset.mem_singleton] at this; subst this
            rw [MvPolynomial.support_X, Finset.mem_singleton] at hu2b; subst hu2b
            have := ihr u1 hu1; simp; omega
      exact hpow1 (d - m 0) n2 hn2
    simp only [Finsupp.add_apply]; omega
  have hΦ_ne : Φ ≠ 0 := by
    intro hΦ0
    let P0 : MvPolynomial (Fin 2) L :=
      ∑ m ∈ S, MvPolynomial.monomial (Finsupp.single 0 (m 3) + Finsupp.single 1 (m 0)) (c m)
    have hP0_ne : P0 ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin 2) L => p.coeff (Finsupp.single 0 (m_wit 3) + Finsupp.single 1 (m_wit 0))) h0
      rw [AddMonoidAlgebra.coeff_zero] at hc
      unfold P0 at hc; rw [MvPolynomial.coeff_sum] at hc
      simp_rw [MvPolynomial.coeff_monomial] at hc
      rw [Finset.sum_eq_single m_wit] at hc
      · simp at hc; exact hc_wit hc
      · intro b hb hbm
        have hne : Finsupp.single (0 : Fin 2) (b 3) + Finsupp.single 1 (b 0) ≠
            Finsupp.single 0 (m_wit 3) + Finsupp.single 1 (m_wit 0) := by
          intro heq
          apply hbm; ext i
          have hb_cap := hScap b hb
          have hw_cap := hScap m_wit hm_wit
          simp only [Support4Cap, Set.mem_ofPred_eq] at hb_cap hw_cap
          fin_cases i
          · have := congrFun (congrArg DFunLike.coe heq) 1; simpa using this
          · change b 1 = m_wit 1; omega
          · change b 2 = m_wit 2; omega
          · have := congrFun (congrArg DFunLike.coe heq) 0; simpa using this
        simp [hne]
      · intro h; exact (h hm_wit).elim
    let Q_test : MvPolynomial (Fin 2) L := P0 * (MvPolynomial.C q1 + MvPolynomial.C a1 * MvPolynomial.X 1)
    have hlin_ne : MvPolynomial.C q1 + MvPolynomial.C a1 * MvPolynomial.X (1 : Fin 2) ≠ 0 := by
      intro h0
      have := congrArg (fun p : MvPolynomial (Fin 2) L => p.coeff 0) h0
      simp [MvPolynomial.coeff_X] at this
      exact hq1_ne this
    have hQ_ne : Q_test ≠ 0 := mul_ne_zero hP0_ne hlin_ne
    have : Infinite L := infinite_L
    have hex_pt : ∃ pt : Fin 2 → L, MvPolynomial.eval pt Q_test ≠ 0 := by
      by_contra! hall
      exact hQ_ne (MvPolynomial.funext fun pt => by rw [map_zero]; exact hall pt)
    obtain ⟨pt, hpt⟩ := hex_pt
    rw [map_mul] at hpt
    have hP0_pt : MvPolynomial.eval pt P0 ≠ 0 := left_ne_zero_of_mul hpt
    have hden_pt : q1 + a1 * pt 1 ≠ 0 := by
      simpa [MvPolynomial.eval_C, MvPolynomial.eval_X] using right_ne_zero_of_mul hpt
    let v0 : L := -(a0 * pt 1) / (q1 + a1 * pt 1)
    have ha0v_eq : a0 + a1 * v0 = a0 * q1 / (q1 + a1 * pt 1) := by
      dsimp only [v0]; field_simp [hden_pt]; ring
    have ha0v_ne : a0 + a1 * v0 ≠ 0 := by
      rw [ha0v_eq]; exact div_ne_zero (mul_ne_zero ha0_ne hq1_ne) hden_pt
    have hmob : -(q1 * v0) = pt 1 * (a0 + a1 * v0) := by
      rw [ha0v_eq]; dsimp only [v0]; field_simp [hden_pt]
    have hΦ_ev : MvPolynomial.eval ![pt 0, v0] Φ = (a0 + a1 * v0) ^ d * MvPolynomial.eval pt P0 := by
      unfold Φ P0
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_le : m 0 ≤ d := by
        have hm_cap := hScap m hm
        simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
        omega
      simp only [map_mul, map_pow, map_neg, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
        MvPolynomial.eval_monomial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Finsupp.add_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      rw [hmob, mul_pow]
      have hexp : (a0 + a1 * v0) ^ m 0 * (a0 + a1 * v0) ^ (d - m 0) = (a0 + a1 * v0) ^ d := by
        rw [← pow_add, Nat.add_sub_cancel' hm_le]
      calc c m * pt 0 ^ m 3 * (pt 1 ^ m 0 * (a0 + a1 * v0) ^ m 0) * (a0 + a1 * v0) ^ (d - m 0)
          = c m * pt 0 ^ m 3 * pt 1 ^ m 0 * ((a0 + a1 * v0) ^ m 0 * (a0 + a1 * v0) ^ (d - m 0)) := by ring
        _ = (a0 + a1 * v0) ^ d * (c m * (pt 0 ^ m 3 * pt 1 ^ m 0)) := by rw [hexp]; ring
    rw [hΦ0, map_zero] at hΦ_ev
    exact mul_ne_zero (pow_ne_zero d ha0v_ne) hP0_pt hΦ_ev.symm
  let φ : Polynomial L := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.X ^ q] Φ
  have hφ_ne : φ ≠ 0 := by
    obtain ⟨e0, he0⟩ := MvPolynomial.support_nonempty.mpr hΦ_ne
    intro hφ0
    have hc := congrArg (fun p : Polynomial L => p.coeff (e0 0 + q * e0 1)) hφ0
    rw [Polynomial.coeff_zero] at hc
    dsimp only [φ] at hc
    rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff] at hc
    have hterm : ∀ e ∈ Φ.support,
        (Polynomial.C (Φ.coeff e) * ∏ i : Fin 2, (![Polynomial.X, Polynomial.X ^ q] i) ^ e i).coeff
          (e0 0 + q * e0 1) =
        if e = e0 then Φ.coeff e else 0 := by
      intro e he
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul, ← pow_add,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
      have hiff : e 0 + q * e 1 = e0 0 + q * e0 1 ↔ e = e0 := by
        constructor
        · intro heq
          have he_0 : e 0 < q := lt_of_le_of_lt (hΦ_deg0 e he) ha_lt
          have he0_0 : e0 0 < q := lt_of_le_of_lt (hΦ_deg0 e0 he0) ha_lt
          have hmod : e 0 = e0 0 := by
            have h1 := congrArg (· % q) heq
            rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt he_0, Nat.mod_eq_of_lt he0_0] at h1
            exact h1
          have hq : e 1 = e0 1 := by
            have : q * e 1 = q * e0 1 := by omega
            exact Nat.eq_of_mul_eq_mul_left hq0 this
          ext i; fin_cases i <;> assumption
        · intro rfl; rfl
      rw [Finsupp.single_apply]
      by_cases h1 : e = e0
      · rw [ite_eq_left h1, ite_eq_left (hiff.mpr h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt hiff.mp h1)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ (fun _ => _), ite_eq_left he0] at hc
    exact MvPolynomial.mem_support_iff.mp he0 hc
  have hφ_deg : φ.natDegree ≤ a + q * d := by
    dsimp only [φ]; rw [MvPolynomial.eval₂_eq']
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul, ← pow_add,
      Polynomial.C_mul_X_pow_eq_monomial]
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.add_le_add (hΦ_deg0 e he)
      (Nat.mul_le_mul_left q (hΦ_deg1 e he)))
  refine ⟨φ, hφ_ne, hφ_deg, fun zL yL hsub_s => ?_⟩
  let vL : L := zL ^ q
  have hcomp : ∀ p : MvPolynomial (Fin 2) L,
      (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.X ^ q] p).eval zL =
        MvPolynomial.eval ![zL, vL] p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp =>
      fin_cases i
      · simp [map_mul, Polynomial.eval_mul, hp]
      · simp [map_mul, Polynomial.eval_mul, hp, vL]
  dsimp only [φ]
  rw [hcomp Φ]
  unfold Φ
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m 0 ≤ d := by
    have hm_cap := hScap m hm
    simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
    omega
  simp only [map_mul, map_pow, map_neg, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show -(q1 * vL) = (a0 + a1 * vL) * yL from hsub_s.symm, mul_pow]
  have hexp : (a0 + a1 * vL) ^ m 0 * (a0 + a1 * vL) ^ (d - m 0) = (a0 + a1 * vL) ^ d := by
    rw [← pow_add, Nat.add_sub_cancel' hm_le]
  calc c m * zL ^ m 3 * ((a0 + a1 * vL) ^ m 0 * yL ^ m 0) * (a0 + a1 * vL) ^ (d - m 0)
      = c m * yL ^ m 0 * zL ^ m 3 * ((a0 + a1 * vL) ^ m 0 * (a0 + a1 * vL) ^ (d - m 0)) := by ring
    _ = (a0 + a1 * vL) ^ d * (c m * yL ^ m 0 * zL ^ m 3) := by rw [hexp]; ring

/-- **Moving Value Equation Bound (`moving_value_count`):**
Given a nonzero `(Z, E)`-free polynomial `R ∈ Poly4` (`HasCap4 R ((d, 0, 0, 0), a)`) with
`z`-height `a < p7000`, the number of retained shifts whose `jetPoint` lies on `R = 0` is at most
`a + p7000 * d`. Proved via evaluation at a root `α ∈ L` of the second pole block `Dpole.block 1`,
nonconstant Mobius substitution `Y = -v * q_1 / (a_0 + v * a_1)`, and Frobenius graph `v = z^p`. -/
theorem moving_value_count {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1 ≤ M.overhead)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    {d a : ℕ} (ha_lt : a < p7000)
    {R : Poly4} (hRne : R ≠ 0) (hRcap : HasCap4 R ((d, 0, 0, 0), a))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (jetPoint M F γ) R = 0) :
    Γ_R.card ≤ a + p7000 * d := by
  classical
  -- Step 1: Pick a root `α ∈ L` of `Dpole.block 1` (monic of degree `M.overhead.toNat ≥ 1` over alg-closed `L`)
  have hdeg1 : (Dpole.block 1).natDegree = M.overhead.toNat := Dpole.degree 1
  have hdeg1_pos : 0 < (Dpole.block 1).natDegree := by omega
  have hdeg1_lt : (Dpole.block 1).degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (Dpole.block 1) hdeg1_lt
  have hα_dvd : Polynomial.X - Polynomial.C α ∣ Dpole.block 1 := Polynomial.dvd_iff_isRoot.mpr hα
  -- Evaluate `constant 1`, `slope 1`, `offset 1` at `α`: `a0 ≠ 0` and `q1 ≠ 0`!
  let a0 : L := (Dpole.constant 1).eval α
  let a1 : L := (Dpole.slope 1).eval α
  let q1 : L := (Dpole.offset 1).eval α
  have hq1_a0_ne : q1 * a0 ≠ 0 := by
    have hcop := Dpole.determinant 1
    obtain ⟨u_c, v_c, huv⟩ := hcop
    have hev := congrArg (Polynomial.eval α) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.IsRoot.def.mp hα, mul_zero, add_zero] at hev
    intro h0
    dsimp only [q1, a0] at h0
    rw [h0, mul_zero] at hev
    exact zero_ne_one hev
  have hq1_ne : q1 ≠ 0 := left_ne_zero_of_mul hq1_a0_ne
  have ha0_ne : a0 ≠ 0 := right_ne_zero_of_mul hq1_a0_ne
  -- Step 2: Clear `BaseField` denominators of `R` into `R_P : MvPolynomial (Fin 4) (Polynomial L)`!
  let ι := algebraMap (Polynomial L) BaseField
  have hex_den : ∀ m ∈ R.support, ∃ (num : Polynomial L) (den : nonZeroDivisors (Polynomial L)),
      R.coeff m = Localization.mk num den := fun m _ =>
    Localization.induction_on (R.coeff m) fun ⟨num, den⟩ => ⟨num, den, rfl⟩
  choose numM denM hcoeffM using hex_den
  let D_common : Polynomial L := ∏ m ∈ R.support.attach, (denM m.1 m.2).1
  have hD_ne : D_common ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => nonZeroDivisors.ne_zero (denM m.1 m.2).2
  let R_P : MvPolynomial (Fin 4) (Polynomial L) :=
    ∑ m ∈ R.support.attach,
      MvPolynomial.monomial m.1 (numM m.1 m.2 * ∏ m' ∈ R.support.attach.erase m, (denM m'.1 m'.2).1)
  have hR_P_map : MvPolynomial.map ι R_P = MvPolynomial.C (ι D_common) * R := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    unfold R_P
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ R.support
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp only [↓reduceIte, map_mul]
        rw [hcoeffM m hm]
        have hmk : Localization.mk (numM m hm) (denM m hm) =
            ι (numM m hm) / ι (denM m hm).1 := by
          rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
        rw [hmk]
        have hprod : D_common = (denM m hm).1 * ∏ m' ∈ R.support.attach.erase ⟨m, hm⟩, (denM m'.1 m'.2).1 :=
          (Finset.mul_prod_erase R.support.attach (fun x => (denM x.1 x.2).1) (Finset.mem_attach _ ⟨m, hm⟩)).symm
        have hden_ne : ι (denM m hm).1 ≠ 0 := by
          simp [ι, nonZeroDivisors.ne_zero (denM m hm).2]
        rw [hprod, map_mul]
        field_simp [hden_ne]
      · intro b _ hbm
        have hne : b.1 ≠ m := fun h => hbm (Subtype.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_attach _ ⟨m, hm⟩)).elim
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, mul_zero]
      · intro b _
        have hne : b.1 ≠ m := fun h => hm (h ▸ b.2)
        simp [hne]
  have hR_P_ne : R_P ≠ 0 := by
    intro h0
    have := hR_P_map
    rw [h0, map_zero] at this
    have hD_C_ne : MvPolynomial.C (ι D_common) ≠ (0 : Poly4) := by
      intro hC0
      have h1 := congrArg (fun p : Poly4 => p.coeff 0) hC0
      simp only [MvPolynomial.coeff_C, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at h1
      exact hD_ne (IsFractionRing.injective (Polynomial L) BaseField (by simpa [ι] using h1))
    exact mul_ne_zero hD_C_ne hRne this.symm
  have hR_P_supp : R_P.support ⊆ R.support := by
    intro m hm
    by_contra hnot
    rw [MvPolynomial.mem_support_iff] at hm
    have h0 := congrArg (fun p : Poly4 => p.coeff m) hR_P_map
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnot,
      mul_zero] at h0
    exact hm (IsFractionRing.injective (Polynomial L) BaseField (by simpa [ι] using h0))
  -- Step 3: Strip the maximum power of `(X - C α)` dividing all coefficients of `R_P`!
  let v_min : ℕ := R_P.support.inf' (MvPolynomial.support_nonempty.mpr hR_P_ne)
    (fun m => (R_P.coeff m).rootMultiplicity α)
  have hv_le : ∀ m ∈ R_P.support, v_min ≤ (R_P.coeff m).rootMultiplicity α :=
    fun m hm => Finset.inf'_le _ hm
  obtain ⟨m_wit, hm_wit, hv_eq⟩ := Finset.exists_mem_eq_inf'
    (MvPolynomial.support_nonempty.mpr hR_P_ne) (fun m => (R_P.coeff m).rootMultiplicity α)
  have hdiv_all : ∀ m : Fin 4 →₀ ℕ, (Polynomial.X - Polynomial.C α) ^ v_min ∣ R_P.coeff m := by
    intro m
    by_cases hm : m ∈ R_P.support
    · exact dvd_trans (pow_dvd_pow _ (hv_le m hm)) (Polynomial.pow_rootMultiplicity_dvd _ α)
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact dvd_zero _
  choose q_strip hq_strip using hdiv_all
  let R_strip : MvPolynomial (Fin 4) (Polynomial L) :=
    ∑ m ∈ R_P.support, MvPolynomial.monomial m (q_strip m)
  have hR_strip_eq : R_P = MvPolynomial.C ((Polynomial.X - Polynomial.C α) ^ v_min) * R_strip := by
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_C_mul]
    have hRHS : R_strip.coeff m = if m ∈ R_P.support then q_strip m else 0 := by
      dsimp only [R_strip]
      rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases hm : m ∈ R_P.support
      · rw [ite_eq_left hm,
          Finset.sum_eq_single m (fun b _ hbm => ite_eq_right hbm) (fun h => (h hm).elim),
          ite_eq_left rfl]
      · rw [ite_eq_right hm]
        exact Finset.sum_eq_zero fun b hb => ite_eq_right (fun h : b = m => hm (h ▸ hb))
    rw [hRHS]
    by_cases hm : m ∈ R_P.support
    · rw [ite_eq_left hm]
      exact hq_strip m
    · rw [ite_eq_right hm, mul_zero]
      exact MvPolynomial.notMem_support_iff.mp hm
  have hstrip_nz : (q_strip m_wit).eval α ≠ 0 := by
    intro h0
    have hd1 : Polynomial.X - Polynomial.C α ∣ q_strip m_wit := Polynomial.dvd_iff_isRoot.mpr h0
    obtain ⟨q', hq'⟩ := hd1
    have hd_succ : (Polynomial.X - Polynomial.C α) ^ (v_min + 1) ∣ R_P.coeff m_wit := by
      refine ⟨q', ?_⟩
      rw [hq_strip m_wit, hq', pow_succ]; ring
    have hle := (Polynomial.le_rootMultiplicity_iff (MvPolynomial.mem_support_iff.mp hm_wit)).mpr hd_succ
    omega
  -- Step 4–6: Apply `moving_value_univariate`!
  obtain ⟨φ, hφ_ne, hφ_deg, hφ_eval⟩ := moving_value_univariate (show 0 < p7000 by decide) ha_lt
    a0 a1 q1 ha0_ne hq1_ne R_P.support (fun m => (q_strip m).eval α)
    (fun m hm => hRcap m (hR_P_supp hm)) m_wit hm_wit hstrip_nz
  -- Step 7: Show `φ.eval (algebraMap K L (M.label γ)) = 0` for every `γ ∈ Γ_R`!
  have hroot : ∀ γ ∈ Γ_R, φ.eval (algebraMap K L (M.label γ)) = 0 := by
    intro γ hγ
    have hγΓ : γ ∈ Γ := hsub hγ
    let zL : L := algebraMap K L (M.label γ)
    let vL : L := zL ^ p7000
    let sL : Polynomial L := liftPoly (F.scalar γ)
    have hdvd1 := (hres γ hγΓ 1).2
    have hev1 : (a0 + vL * a1) * sL.eval α + vL * q1 = 0 := by
      obtain ⟨q_c, hq_c⟩ := dvd_trans hα_dvd hdvd1
      have h := congrArg (Polynomial.eval α) hq_c
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, K1_14_1.residueAt] at h
      have hs1 : K1_14_1.seedPair (M.label γ) 1 = vL := by
        simp [K1_14_1.seedPair, vL, zL, p7000]
      rw [hs1] at h
      simpa [a0, a1, q1, sL] using h
    have hR0 := honR γ hγ
    have hR_P0 : MvPolynomial.eval ![sL, sL.derivative, hasse2 sL, Polynomial.C zL] R_P = 0 := by
      apply IsFractionRing.injective (Polynomial L) BaseField
      rw [map_zero]
      have hcomm : ι (MvPolynomial.eval ![sL, sL.derivative, hasse2 sL, Polynomial.C zL] R_P) =
          MvPolynomial.eval (jetPoint M F γ) (MvPolynomial.map ι R_P) := by
        change ι (MvPolynomial.eval₂ (RingHom.id _) ![sL, sL.derivative, hasse2 sL, Polynomial.C zL] R_P) = _
        rw [MvPolynomial.eval_map, MvPolynomial.hom_eval₂]
        congr 1; funext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
        | ⟨3, _⟩ => rfl
      rw [hcomm, hR_P_map, map_mul, hR0, mul_zero]
    rw [hR_strip_eq, map_mul, MvPolynomial.eval_C] at hR_P0
    have hR_strip0 : MvPolynomial.eval ![sL, sL.derivative, hasse2 sL, Polynomial.C zL] R_strip = 0 :=
      (mul_eq_zero.mp hR_P0).resolve_left (pow_ne_zero v_min (Polynomial.X_sub_C_ne_zero α))
    have hstrip_α : ∑ m ∈ R_P.support, (q_strip m).eval α * (sL.eval α) ^ (m 0) * zL ^ (m 3) = 0 := by
      have hev := congrArg (Polynomial.eval α) hR_strip0
      rw [Polynomial.eval_zero] at hev
      rw [← hev]
      unfold R_strip
      rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_cap := hRcap m (hR_P_supp hm)
      simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
      have h1 : m 1 = 0 := by omega
      have h2 : m 2 = 0 := by omega
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four, h1, h2, pow_zero, pow_zero, mul_one, mul_one]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, mul_assoc]
    have hsub_s : (a0 + a1 * zL ^ p7000) * sL.eval α = -(q1 * zL ^ p7000) := by
      dsimp only [vL] at hev1; linear_combination hev1
    rw [hφ_eval zL (sL.eval α) hsub_s, hstrip_α, mul_zero]
  -- Step 8: Inject `Γ_R` into `φ.roots.toFinset`!
  have hsub_roots : Γ_R.image (fun γ => algebraMap K L (M.label γ)) ⊆ φ.roots.toFinset := by
    intro x hx
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hφ_ne, Polynomial.IsRoot]
    exact hroot γ hγ
  have hcard := Finset.card_le_card hsub_roots
  have hinj_lab : Function.Injective (fun γ : K => algebraMap K L (M.label γ)) :=
    (algebraMap K L).injective.comp (label_injective M)
  rw [Finset.card_image_of_injective _ hinj_lab] at hcard
  exact hcard.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' φ).trans hφ_deg))

/-! ### 8. Special Surfaces and Curves Overhead (`O_0(x)`) -/

/-- A vertical surface or curve (`∃ f ≠ 0, f(z) ∈ P`) carries at most `1` retained shift. -/
theorem vertical_prime_count {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {P : Ideal Poly4} (hP : P.IsPrime)
    (hvert : ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 3) f ∈ P)
    {Γ_P : Finset K} (honP : ∀ γ ∈ Γ_P, P ≤ pointKer4 (jetPoint M F γ)) :
    Γ_P.card ≤ 1 := by
  classical
  obtain ⟨f, hfne, hfinP⟩ := hvert
  -- Pick a minimal-degree nonzero polynomial `g : Polynomial BaseField` with `aeval (X 3) g ∈ P`
  have hex : ∃ n : ℕ, ∃ g : Polynomial BaseField, g ≠ 0 ∧ g.natDegree = n ∧
      Polynomial.aeval (MvPolynomial.X 3) g ∈ P := ⟨f.natDegree, f, hfne, rfl, hfinP⟩
  let n0 := Nat.find hex
  obtain ⟨g, hgne, hgdeg, hginP⟩ := Nat.find_spec hex
  have hmin : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) q ∈ P →
      n0 ≤ q.natDegree := fun q hqne hqin => Nat.find_min' hex ⟨q, hqne, rfl, hqin⟩
  -- `g` is irreducible (by `P.IsPrime` and minimality of `deg g`), hence has at most 1 root in `BaseField`!
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have hev : ∀ γ ∈ Γ_P, g.eval (jetPoint M F γ 3) = 0 := by
    intro γ hγ
    have h0 := RingHom.mem_ker.mp (honP γ hγ hginP)
    have hcomp : ∀ q : Polynomial BaseField,
        MvPolynomial.eval (jetPoint M F γ) (Polynomial.aeval (MvPolynomial.X 3) q) =
          q.eval (jetPoint M F γ 3) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n c => simp [Polynomial.eval_monomial]
    rwa [hcomp] at h0
  have ha_dvd : Polynomial.X - Polynomial.C (jetPoint M F a 3) ∣ g :=
    Polynomial.dvd_iff_isRoot.mpr (hev a ha)
  obtain ⟨q, hq⟩ := ha_dvd
  have hq_mem : Polynomial.aeval (MvPolynomial.X 3) (Polynomial.X - Polynomial.C (jetPoint M F a 3)) ∈ P ∨
      Polynomial.aeval (MvPolynomial.X 3) q ∈ P := by
    have hmul : Polynomial.aeval (MvPolynomial.X (3 : Fin 4) : Poly4) g =
        Polynomial.aeval (MvPolynomial.X 3) (Polynomial.X - Polynomial.C (jetPoint M F a 3)) *
        Polynomial.aeval (MvPolynomial.X 3) q := by rw [hq, map_mul]
    rw [hmul] at hginP
    exact hP.mem_or_mem hginP
  have hlin_in : Polynomial.aeval (MvPolynomial.X (3 : Fin 4) : Poly4)
      (Polynomial.X - Polynomial.C (jetPoint M F a 3)) ∈ P := by
    rcases hq_mem with h1 | h2
    · exact h1
    · exfalso
      have hqne : q ≠ 0 := fun h0 => hgne (by rw [hq, h0, mul_zero])
      have hdg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (jetPoint M F a 3)) hqne
      rw [← hq, Polynomial.natDegree_X_sub_C] at hdg
      have := hmin q hqne h2
      omega
  have hb0 := RingHom.mem_ker.mp (honP b hb hlin_in)
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
    MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hb0
  have hz_eq : M.label b = M.label a := by
    have hP_eq : Polynomial.C (algebraMap K L (M.label b)) = Polynomial.C (algebraMap K L (M.label a)) :=
      IsFractionRing.injective (Polynomial L) BaseField hb0
    exact (algebraMap K L).injective (Polynomial.C_injective hP_eq)
  exact (label_injective M hz_eq).symm

/-- A constant-value prime (`∃ f ≠ 0, f(Y) ∈ P`) carries at most `1` retained shift. -/
theorem constY_prime_count {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {P : Ideal Poly4} (hP : P.IsPrime)
    (hconstY : ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 0) f ∈ P)
    {Γ_P : Finset K} (hsub : Γ_P ⊆ Γ)
    (honP : ∀ γ ∈ Γ_P, P ≤ pointKer4 (jetPoint M F γ)) :
    Γ_P.card ≤ 1 := by
  classical
  obtain ⟨f, hfne, hfinP⟩ := hconstY
  have hex : ∃ n : ℕ, ∃ g : Polynomial BaseField, g ≠ 0 ∧ g.natDegree = n ∧
      Polynomial.aeval (MvPolynomial.X 0) g ∈ P := ⟨f.natDegree, f, hfne, rfl, hfinP⟩
  let n0 := Nat.find hex
  obtain ⟨g, hgne, hgdeg, hginP⟩ := Nat.find_spec hex
  have hmin : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) q ∈ P →
      n0 ≤ q.natDegree := fun q hqne hqin => Nat.find_min' hex ⟨q, hqne, rfl, hqin⟩
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have hev : ∀ γ ∈ Γ_P, g.eval (jetPoint M F γ 0) = 0 := by
    intro γ hγ
    have h0 := RingHom.mem_ker.mp (honP γ hγ hginP)
    have hcomp : ∀ q : Polynomial BaseField,
        MvPolynomial.eval (jetPoint M F γ) (Polynomial.aeval (MvPolynomial.X 0) q) =
          q.eval (jetPoint M F γ 0) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n c => simp [Polynomial.eval_monomial]
    rwa [hcomp] at h0
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hev a ha)
  have hq_mem : Polynomial.aeval (MvPolynomial.X 0) (Polynomial.X - Polynomial.C (jetPoint M F a 0)) ∈ P ∨
      Polynomial.aeval (MvPolynomial.X 0) q ∈ P := by
    have hmul : Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) g =
        Polynomial.aeval (MvPolynomial.X 0) (Polynomial.X - Polynomial.C (jetPoint M F a 0)) *
        Polynomial.aeval (MvPolynomial.X 0) q := by rw [hq, map_mul]
    rw [hmul] at hginP
    exact hP.mem_or_mem hginP
  have hlin_in : Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4)
      (Polynomial.X - Polynomial.C (jetPoint M F a 0)) ∈ P := by
    rcases hq_mem with h1 | h2
    · exact h1
    · exfalso
      have hqne : q ≠ 0 := fun h0 => hgne (by rw [hq, h0, mul_zero])
      have hdg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (jetPoint M F a 0)) hqne
      rw [← hq, Polynomial.natDegree_X_sub_C] at hdg
      have := hmin q hqne h2
      omega
  have hb0 := RingHom.mem_ker.mp (honP b hb hlin_in)
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
    MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hb0
  have hs_eq : F.scalar b = F.scalar a := by
    have hL : liftPoly (F.scalar b) = liftPoly (F.scalar a) :=
      IsFractionRing.injective (Polynomial L) BaseField hb0
    exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
  exact (F.distinct (hsub hb) (hsub ha) hs_eq).symm

/-- `pointKer4 pt` has `DimLE4 (pointKer4 pt) 0`. -/
lemma dimLE4_pointKer4 (pt : Fin 4 → BaseField) : DimLE4 (pointKer4 pt) 0 := by
  let x5 : Fin 5 → GeoField := Fin.lastCases 0 (fun i => algebraMap BaseField GeoField (pt i))
  have hle_pt : ext5 (pointKer4 pt) ≤ RingHom.ker (MvPolynomial.eval x5) := by
    rw [ext5]; refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]; intro f hf
      change MvPolynomial.eval x5 (toGeo5 f) = 0
      have hev : ∀ g : Poly4, MvPolynomial.eval x5 (toGeo5 g) =
          algebraMap BaseField GeoField (MvPolynomial.eval pt g) := by
        intro g; induction g using MvPolynomial.induction_on with
        | C c => simp [toGeo5]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, map_mul, map_mul, map_mul, hp]
          congr 1
          simp [toGeo5, x5, Fin.lastCases_castSucc]
      rw [hev f, RingHom.mem_ker.mp hf, map_zero]
    · rw [Ideal.span_singleton_le_iff_mem]
      change MvPolynomial.eval x5 (MvPolynomial.X (Fin.last 4)) = 0
      simp only [x5, MvPolynomial.eval_X, Fin.lastCases_last]
  have hsurj5 : Function.Surjective (Algebra.linearMap GeoField (K1_13_6_2.GeoJets5 ⧸ ext5 (pointKer4 pt))) := by
    intro q
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨MvPolynomial.eval x5 g, ?_⟩
    change Ideal.Quotient.mk (ext5 (pointKer4 pt)) (MvPolynomial.C (MvPolynomial.eval x5 g)) =
      Ideal.Quotient.mk (ext5 (pointKer4 pt)) g
    rw [eq_comm, Ideal.Quotient.eq]
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add, map_add, show p + q - (MvPolynomial.C (MvPolynomial.eval x5 p) +
        MvPolynomial.C (MvPolynomial.eval x5 q)) =
        (p - MvPolynomial.C (MvPolynomial.eval x5 p)) +
        (q - MvPolynomial.C (MvPolynomial.eval x5 q)) by ring]
      exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.eval_X, map_mul,
        show p * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval x5 p) * MvPolynomial.C (x5 i) =
          (p - MvPolynomial.C (MvPolynomial.eval x5 p)) * MvPolynomial.X i +
          MvPolynomial.C (MvPolynomial.eval x5 p) * (MvPolynomial.X i - MvPolynomial.C (x5 i)) by ring]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
      refine Fin.lastCases ?_ ?_ i
      · simp only [x5, Fin.lastCases_last, map_zero, sub_zero]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      · intro j
        have hmem : MvPolynomial.X j - MvPolynomial.C (pt j) ∈ pointKer4 pt := by
          simp [pointKer4, RingHom.mem_ker]
        have hm : toGeo5 (MvPolynomial.X j - MvPolynomial.C (pt j)) ∈ ext5 (pointKer4 pt) :=
          Ideal.mem_sup_left (Ideal.mem_map_of_mem toGeo5 hmem)
        simpa [toGeo5, x5, Fin.lastCases_castSucc] using hm
  have hnt : Nontrivial (K1_13_6_2.GeoJets5 ⧸ ext5 (pointKer4 pt)) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    intro htop
    have h1 : (1 : K1_13_6_2.GeoJets5) ∈ RingHom.ker (MvPolynomial.eval x5) := hle_pt (htop ▸ trivial)
    simp [RingHom.mem_ker] at h1
  have hinj : Function.Injective (algebraMap GeoField (K1_13_6_2.GeoJets5 ⧸ ext5 (pointKer4 pt))) :=
    RingHom.injective _
  let e : GeoField ≃+* (K1_13_6_2.GeoJets5 ⧸ ext5 (pointKer4 pt)) :=
    RingEquiv.ofBijective (algebraMap GeoField (K1_13_6_2.GeoJets5 ⧸ ext5 (pointKer4 pt))) ⟨hinj, hsurj5⟩
  unfold DimLE4 K1_13_6_2_4.DimLE
  have hkr : ringKrullDim (K1_13_6_2.GeoJets5 ⧸ ext5 (pointKer4 pt)) = ringKrullDim GeoField :=
    Order.krullDim_eq_of_orderIso (PrimeSpectrum.comapEquiv e).symm
  rw [hkr, ringKrullDim_eq_zero_of_field]
  simp

/-- Helper: for any `k`-algebra map `φ : MvPolynomial σ k →ₐ[k] R` and ideal `J : Ideal R`,
`affineHilbertFunction (J.comap φ) N` equals the `k`-finrank of
`(restrictTotalDegree σ k N).map ((mkₐ J).comp φ)`. -/
private lemma affineHilbertFunction_comap_eq_finrank {k σ R : Type*} [Field k] [Finite σ]
    [CommRing R] [Algebra k R] (φ : MvPolynomial σ k →ₐ[k] R) (J : Ideal R) (N : ℕ) :
    MvPolynomial.affineHilbertFunction (J.comap φ) N =
      Module.finrank k ((MvPolynomial.restrictTotalDegree σ k N).map
        ((Ideal.Quotient.mkₐ k J).comp φ).toLinearMap) := by
  let ψ : MvPolynomial σ k →ₐ[k] R ⧸ J := (Ideal.Quotient.mkₐ k J).comp φ
  have hker : RingHom.ker ψ.toRingHom = J.comap φ := by
    ext f; simp [ψ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  let lift : (MvPolynomial σ k ⧸ J.comap φ) →ₐ[k] (R ⧸ J) :=
    Ideal.Quotient.liftₐ (J.comap φ) ψ fun a ha => by
      have : a ∈ RingHom.ker ψ.toRingHom := hker.symm ▸ ha
      exact RingHom.mem_ker.mp this
  have hlift_inj : Function.Injective lift.toLinearMap := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsub : ψ (a - b) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hxy
    have hmem : a - b ∈ J.comap φ := hker ▸ RingHom.mem_ker.mpr hsub
    exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have hmap : ((MvPolynomial.restrictTotalDegree σ k N).map
      (Ideal.Quotient.mkₐ k (J.comap φ)).toLinearMap).map lift.toLinearMap =
      (MvPolynomial.restrictTotalDegree σ k N).map ψ.toLinearMap := by
    rw [← Submodule.map_comp]
    rfl
  change Module.finrank k ((MvPolynomial.restrictTotalDegree σ k N).map
      (Ideal.Quotient.mkₐ k (J.comap φ)).toLinearMap) = _
  rw [← hmap]
  exact (Submodule.equivMapOfInjective lift.toLinearMap hlift_inj _).finrank_eq

private lemma totalDegree_prod_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Dimension preservation under `ext5`: `affineHilbertPolynomial (ext5 I) = affineHilbertPolynomial I`. -/
theorem affineHilbertPolynomial_ext5_direct_eq (I : Ideal Poly4) :
    MvPolynomial.affineHilbertPolynomial (ext5 I) = MvPolynomial.affineHilbertPolynomial I := by
  let S1 : Set (Fin 4 →₀ ℕ) :=
    {0, Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1, Finsupp.single 3 1}
  have hS1_fin : S1.Finite := by simp [S1]
  have : Finite S1 := hS1_fin.to_subtype
  have h0S1 : (0 : Fin 4 →₀ ℕ) ∈ S1 := by simp [S1]
  have hfun_eq : ∀ N : ℕ,
      MvPolynomial.affineHilbertFunction (ext5 I) N = MvPolynomial.affineHilbertFunction I N := by
    intro N
    have h4 : MvPolynomial.affineHilbertFunction (I.comap (MvPolynomial.monomialMap BaseField S1)) N =
        MvPolynomial.affineHilbertFunction I N := by
      rw [affineHilbertFunction_comap_eq_finrank (MvPolynomial.monomialMap BaseField S1) I N]
      change Module.finrank BaseField ((MvPolynomial.restrictTotalDegree S1 BaseField N).map
          ((Ideal.Quotient.mkₐ BaseField I).comp (MvPolynomial.monomialMap BaseField S1)).toLinearMap) =
        Module.finrank BaseField ((MvPolynomial.restrictTotalDegree (Fin 4) BaseField N).map
          (Ideal.Quotient.mkₐ BaseField I).toLinearMap)
      apply congrArg (fun M : Submodule BaseField (Poly4 ⧸ I) => Module.finrank BaseField M)
      rw [AlgHom.comp_toLinearMap, Submodule.map_comp]
      congr 1
      apply le_antisymm
      · rintro _ ⟨q, hq, rfl⟩
        rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hq
        rw [MvPolynomial.mem_restrictTotalDegree]
        refine le_trans ?_ hq
        change (MvPolynomial.monomialMap BaseField S1 q).totalDegree ≤ q.totalDegree
        rw [MvPolynomial.monomialMap, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
        refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
        refine (totalDegree_prod_le _ _).trans ?_
        calc ∑ s : S1, ((MvPolynomial.monomial (s : Fin 4 →₀ ℕ) (1 : BaseField)) ^ m s).totalDegree
            ≤ ∑ s : S1, m s * (MvPolynomial.monomial (s : Fin 4 →₀ ℕ) (1 : BaseField)).totalDegree :=
              Finset.sum_le_sum fun s _ => MvPolynomial.totalDegree_pow _ _
          _ ≤ ∑ s : S1, m s * 1 := by
              apply Finset.sum_le_sum; intro s _
              apply Nat.mul_le_mul_left
              have hs : s.1 ∈ S1 := s.2
              simp only [S1, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
              rcases hs with h | h | h | h | h <;> rw [h] <;> simp [MvPolynomial.totalDegree_monomial]
          _ = m.sum (fun _ k => k) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
          _ ≤ q.totalDegree := MvPolynomial.le_totalDegree hm
      · intro p hp
        rw [MvPolynomial.mem_restrictTotalDegree] at hp
        have hsum := p.support_sum_monomial_coeff
        rw [← hsum]
        refine Submodule.sum_mem _ fun m hm => ?_
        have hm_le : m.sum (fun _ k => k) ≤ N := (MvPolynomial.le_totalDegree hm).trans hp
        have hej (j : Fin 4) : Finsupp.single j 1 ∈ S1 := by fin_cases j <;> simp [S1]
        let qm : MvPolynomial S1 BaseField :=
          MvPolynomial.C (p.coeff m) * ∏ j : Fin 4, MvPolynomial.X ⟨Finsupp.single j 1, hej j⟩ ^ m j
        refine ⟨qm, ?_, ?_⟩
        · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          refine (totalDegree_prod_le _ _).trans ?_
          calc ∑ j : Fin 4, (MvPolynomial.X ⟨Finsupp.single j 1, hej j⟩ ^ m j : MvPolynomial S1 BaseField).totalDegree
              ≤ ∑ j : Fin 4, m j * (MvPolynomial.X ⟨Finsupp.single j 1, hej j⟩ : MvPolynomial S1 BaseField).totalDegree :=
                Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow _ _
            _ = ∑ j : Fin 4, m j := by simp
            _ = m.sum (fun _ k => k) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            _ ≤ N := hm_le
        · change MvPolynomial.monomialMap BaseField S1 qm = MvPolynomial.monomial m (p.coeff m)
          dsimp only [qm]
          rw [map_mul, show MvPolynomial.monomialMap BaseField S1 (MvPolynomial.C (p.coeff m)) =
              MvPolynomial.C (p.coeff m) from AlgHom.commutes _ _, map_prod, MvPolynomial.monomial_eq]
          congr 1
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [map_pow, MvPolynomial.monomialMap_X]
          dsimp only
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_single_index (by simp), pow_one]
    have h5 : MvPolynomial.affineHilbertFunction
        ((ext5 I).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S1))) N =
        MvPolynomial.affineHilbertFunction (ext5 I) N := by
      rw [affineHilbertFunction_comap_eq_finrank (MvPolynomial.monomialMap GeoField (emb45Exp '' S1)) (ext5 I) N]
      change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree (emb45Exp '' S1) GeoField N).map
          ((Ideal.Quotient.mkₐ GeoField (ext5 I)).comp (MvPolynomial.monomialMap GeoField (emb45Exp '' S1))).toLinearMap) =
        Module.finrank GeoField ((MvPolynomial.restrictTotalDegree (Fin 5) GeoField N).map
          (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap)
      apply congrArg (fun M : Submodule GeoField (K1_13_6_2.GeoJets5 ⧸ ext5 I) => Module.finrank GeoField M)
      apply le_antisymm
      · rintro _ ⟨q, hq, rfl⟩
        rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hq
        refine ⟨MvPolynomial.monomialMap GeoField (emb45Exp '' S1) q, ?_, rfl⟩
        rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
        refine le_trans ?_ hq
        rw [MvPolynomial.monomialMap, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
        refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
        refine (totalDegree_prod_le _ _).trans ?_
        calc ∑ s : ↑(emb45Exp '' S1), ((MvPolynomial.monomial (s : Fin 5 →₀ ℕ) (1 : GeoField)) ^ m s).totalDegree
            ≤ ∑ s : ↑(emb45Exp '' S1), m s * (MvPolynomial.monomial (s : Fin 5 →₀ ℕ) (1 : GeoField)).totalDegree :=
              Finset.sum_le_sum fun s _ => MvPolynomial.totalDegree_pow _ _
          _ ≤ ∑ s : ↑(emb45Exp '' S1), m s * 1 := by
              apply Finset.sum_le_sum; intro s _
              apply Nat.mul_le_mul_left
              obtain ⟨s4, hs4, heq⟩ := s.2
              rw [← heq]
              simp only [S1, Set.mem_insert_iff, Set.mem_singleton_iff] at hs4
              rcases hs4 with h | h | h | h | h <;> rw [h]
              · simp [emb45Exp_zero]
              · simp [emb45Exp_single, MvPolynomial.totalDegree_monomial]
              · simp [emb45Exp_single, MvPolynomial.totalDegree_monomial]
              · simp [emb45Exp_single, MvPolynomial.totalDegree_monomial]
              · simp [emb45Exp_single, MvPolynomial.totalDegree_monomial]
          _ = m.sum (fun _ k => k) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
          _ ≤ q.totalDegree := MvPolynomial.le_totalDegree hm
      · rintro _ ⟨p, hp, rfl⟩
        rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hp
        have hsum := p.support_sum_monomial_coeff
        change Ideal.Quotient.mk (ext5 I) p ∈ _
        rw [← hsum, map_sum]
        refine Submodule.sum_mem _ fun m hm => ?_
        by_cases hm4 : m (Fin.last 4) = 0
        · have hm_le : m.sum (fun _ k => k) ≤ N := (MvPolynomial.le_totalDegree hm).trans hp
          have hej (j : Fin 4) : emb45Exp (Finsupp.single j 1) ∈ emb45Exp '' S1 :=
            ⟨Finsupp.single j 1, by fin_cases j <;> simp [S1], rfl⟩
          let qm : MvPolynomial (emb45Exp '' S1) GeoField :=
            MvPolynomial.C (p.coeff m) * ∏ j : Fin 4, MvPolynomial.X ⟨emb45Exp (Finsupp.single j 1), hej j⟩ ^ m j.castSucc
          refine ⟨qm, ?_, ?_⟩
          · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_C, zero_add]
            refine (totalDegree_prod_le _ _).trans ?_
            calc ∑ j : Fin 4, (MvPolynomial.X ⟨emb45Exp (Finsupp.single j 1), hej j⟩ ^ m j.castSucc :
                    MvPolynomial (emb45Exp '' S1) GeoField).totalDegree
                ≤ ∑ j : Fin 4, m j.castSucc * (MvPolynomial.X ⟨emb45Exp (Finsupp.single j 1), hej j⟩ :
                    MvPolynomial (emb45Exp '' S1) GeoField).totalDegree :=
                  Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow _ _
              _ = ∑ j : Fin 4, m j.castSucc := by simp
              _ ≤ m.sum (fun _ k => k) := by
                  conv_rhs => rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc, hm4, add_zero]
              _ ≤ N := hm_le
          · change Ideal.Quotient.mk (ext5 I) (MvPolynomial.monomialMap GeoField (emb45Exp '' S1) qm) =
              Ideal.Quotient.mk (ext5 I) (MvPolynomial.monomial m (p.coeff m))
            congr 1
            dsimp only [qm]
            rw [map_mul, show MvPolynomial.monomialMap GeoField (emb45Exp '' S1) (MvPolynomial.C (p.coeff m)) =
                MvPolynomial.C (p.coeff m) from AlgHom.commutes _ _, map_prod, MvPolynomial.monomial_eq]
            congr 1
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
            conv_rhs => rw [Fin.prod_univ_castSucc, hm4, pow_zero, mul_one]
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [map_pow, MvPolynomial.monomialMap_X]
            dsimp only
            rw [emb45Exp_single, MvPolynomial.monomial_eq, map_one, one_mul,
              Finsupp.prod_single_index (by simp), pow_one]
        · have hmem : MvPolynomial.monomial m (p.coeff m) ∈ ext5 I := by
            rw [MvPolynomial.monomial_eq]
            have hfac : MvPolynomial.X (Fin.last 4) ∣ (m.prod fun i e => (MvPolynomial.X i : K1_13_6_2.GeoJets5) ^ e) := by
              rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
                Fin.prod_univ_castSucc]
              exact dvd_mul_of_dvd_right (dvd_pow_self _ hm4) _
            obtain ⟨r, hr⟩ := hfac
            rw [hr, mul_left_comm]
            exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
          exact Submodule.zero_mem _
    rw [← h5, ← h4]
    exact affineHilbertFunction_ext5_eq I S1 h0S1 N
  obtain ⟨N0, hN0⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial I
  symm
  refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0) fun N hN => ?_
  rw [hN0 N hN, ← hfun_eq N]

theorem natDegree_affineHilbertPolynomial_ext5_eq (I : Ideal Poly4) :
    (MvPolynomial.affineHilbertPolynomial (ext5 I)).natDegree =
      (MvPolynomial.affineHilbertPolynomial I).natDegree :=
  congrArg Polynomial.natDegree (affineHilbertPolynomial_ext5_direct_eq I)

/-- Exact equivalence `DimLE4 P d ↔ (affineHilbertPolynomial (ext5 P)).natDegree ≤ d` for any proper ideal `P`. -/
lemma dimLE4_iff_hilbert_le {P : Ideal Poly4} (hP : P ≠ ⊤) (d : ℕ) :
    DimLE4 P d ↔ (MvPolynomial.affineHilbertPolynomial (ext5 P)).natDegree ≤ d := by
  constructor
  · exact K1_13_6_2_4_2.hilbert_degree_le
  · intro hdeg
    have hP5 : ext5 P ≠ ⊤ := by
      intro htop
      let S0 : Set (Fin 4 →₀ ℕ) := {0}
      have h0S0 : (0 : Fin 4 →₀ ℕ) ∈ S0 := Set.mem_singleton 0
      have hhf := affineHilbertFunction_ext5_eq P S0 h0S0 0
      rw [htop] at hhf
      have hLHS : MvPolynomial.affineHilbertFunction
          ((⊤ : Ideal K1_13_6_2.GeoJets5).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S0))) 0 = 0 := by
        have htop' : (⊤ : Ideal K1_13_6_2.GeoJets5).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S0)) = ⊤ :=
          Ideal.comap_top
        rw [htop']
        have : Subsingleton (MvPolynomial (emb45Exp '' S0) GeoField ⧸ (⊤ : Ideal _)) :=
          Ideal.Quotient.subsingleton_iff.mpr rfl
        exact Submodule.finrank_eq_zero.mpr (Subsingleton.eq_zero _)
      have hRHS_pos : 0 < MvPolynomial.affineHilbertFunction
          (P.comap (MvPolynomial.monomialMap BaseField S0)) 0 := by
        let J0 := P.comap (MvPolynomial.monomialMap BaseField S0)
        have h1not : (1 : MvPolynomial S0 BaseField) ∉ J0 := by
          intro h1
          have : (1 : Poly4) ∈ P := by simpa [J0] using h1
          exact hP (Ideal.eq_top_of_isUnit_mem P this isUnit_one)
        have hmem1 : (1 : MvPolynomial S0 BaseField) ∈ MvPolynomial.restrictTotalDegree S0 BaseField 0 := by
          rw [MvPolynomial.mem_restrictTotalDegree]; simp
        have hne : Ideal.Quotient.mk J0 (1 : MvPolynomial S0 BaseField) ≠ 0 :=
          mt Ideal.Quotient.eq_zero_iff_mem.mp h1not
        change 0 < Module.finrank BaseField ((MvPolynomial.restrictTotalDegree S0 BaseField 0).map
            (Ideal.Quotient.mkₐ BaseField J0).toLinearMap)
        have : Nontrivial ((MvPolynomial.restrictTotalDegree S0 BaseField 0).map
            (Ideal.Quotient.mkₐ BaseField J0).toLinearMap) :=
          ⟨⟨⟨Ideal.Quotient.mk J0 1, ⟨1, hmem1, rfl⟩⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
        exact Module.finrank_pos
      omega
    have := Ideal.Quotient.nontrivial_iff.mpr hP5
    obtain ⟨s, g, hg_inj, hg_fin⟩ :=
      exists_finite_inj_algHom_of_fg GeoField (K1_13_6_2.GeoJets5 ⧸ ext5 P)
    have hdeg_s := MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective
      g hg_fin hg_inj
    rw [Nat.card_fin] at hdeg_s
    let _ : Algebra (MvPolynomial (Fin s) GeoField) (K1_13_6_2.GeoJets5 ⧸ ext5 P) := g.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin s) GeoField) (K1_13_6_2.GeoJets5 ⧸ ext5 P) := hg_fin
    have : Algebra.IsIntegral (MvPolynomial (Fin s) GeoField) (K1_13_6_2.GeoJets5 ⧸ ext5 P) :=
      Algebra.IsIntegral.of_finite _ _
    have hle_s : ringKrullDim (K1_13_6_2.GeoJets5 ⧸ ext5 P) ≤
        ringKrullDim (MvPolynomial (Fin s) GeoField) := by
      apply Order.krullDim_le_of_strictMono
        (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin s) GeoField) (K1_13_6_2.GeoJets5 ⧸ ext5 P)))
      intro a b hab
      exact Ideal.IsIntegral.under_lt_under (R := MvPolynomial (Fin s) GeoField)
        (show a.asIdeal < b.asIdeal from hab)
    have hs_dim : ringKrullDim (MvPolynomial (Fin s) GeoField) = ((s : ℕ∞) : WithBot ℕ∞) := by
      simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    unfold DimLE4 K1_13_6_2_4.DimLE
    refine hle_s.trans ?_
    rw [hs_dim]
    have hsd : s ≤ d := by omega
    exact_mod_cast hsd

/-- Exact Hauptidealsatz dimension drop for `DimLE4` over `Poly4`. -/
lemma natDegree_ext5_principalCut {S C : Ideal Poly4} (hP : S.IsPrime) {D : Poly4}
    (hprop : D ∉ S) (hmin : (S ⊔ Ideal.span {D}).IsMinimalPrime C) :
    (MvPolynomial.affineHilbertPolynomial (ext5 C)).natDegree + 1 =
      (MvPolynomial.affineHilbertPolynomial (ext5 S)).natDegree := by
  have := hP
  rw [natDegree_affineHilbertPolynomial_ext5_eq C, natDegree_affineHilbertPolynomial_ext5_eq S]
  exact MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hprop hmin

/-- A vertical 1D prime curve (`z - c ∈ C`) with a retained shift has `1 ≤ curveDeg4 C J0Class4`
whenever `¬ DimLE4 C 0`. -/
lemma one_le_curveDeg4_J0_of_vertical {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    (hnd0 : ¬ DimLE4 C 0) {pt : Fin 4 → BaseField} (hon : C ≤ pointKer4 pt)
    (hvert : MvPolynomial.X 3 - MvPolynomial.C (pt 3) ∈ C) :
    1 ≤ curveDeg4 C J0Class4 := by
  have hne : C ≠ pointKer4 pt := fun heq => hnd0 (heq ▸ dimLE4_pointKer4 pt)
  have hex_i : ∃ i : Fin 4, MvPolynomial.X i - MvPolynomial.C (pt i) ∉ C := by
    by_contra! hall
    apply hne
    apply le_antisymm hon
    have hsub : ∀ f : Poly4, f - MvPolynomial.C (MvPolynomial.eval pt f) ∈ C := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq =>
        rw [map_add, map_add, show p + q - (MvPolynomial.C (MvPolynomial.eval pt p) +
          MvPolynomial.C (MvPolynomial.eval pt q)) =
          (p - MvPolynomial.C (MvPolynomial.eval pt p)) +
          (q - MvPolynomial.C (MvPolynomial.eval pt q)) by ring]
        exact Ideal.add_mem C hp hq
      | mul_X p i hp =>
        rw [map_mul, MvPolynomial.eval_X, map_mul,
          show p * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval pt p) * MvPolynomial.C (pt i) =
            (p - MvPolynomial.C (MvPolynomial.eval pt p)) * MvPolynomial.X i +
            MvPolynomial.C (MvPolynomial.eval pt p) * (MvPolynomial.X i - MvPolynomial.C (pt i)) by ring]
        exact Ideal.add_mem C (Ideal.mul_mem_right _ C hp) (Ideal.mul_mem_left C _ (hall i))
    intro f hf
    have := hsub f
    rwa [RingHom.mem_ker.mp hf, map_zero, sub_zero] at this
  obtain ⟨i, hi⟩ := hex_i
  have hi3 : i ≠ 3 := fun h => hi (h ▸ hvert)
  have hcap : HasCap4 (MvPolynomial.X i - MvPolynomial.C (pt i)) J0Class4 := by
    refine hasCap4_sub ?_ (hasCap4_C _ _)
    match i with
    | ⟨0, _⟩ => exact hasCap4_mono (leClass4_mk le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0
    | ⟨1, _⟩ => exact hasCap4_mono (leClass4_mk le_rfl le_rfl (Nat.zero_le _) (by decide) le_rfl) hasCap4_X_1
    | ⟨2, _⟩ => exact hasCap4_X_2
    | ⟨3, _⟩ => exact (hi3 rfl).elim
  let cs : Fin 4 → Class4 := ![J0Class4, unitClass4, unitClass4, unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 1) (by simp [cs, leClass4, leCap4, unitClass4, unitCap4])
  have hdiv := divisorBound4_poly4 hcov C ∅ 0 hP (by simp) (by simpa using hdim)
    (MvPolynomial.X i - MvPolynomial.C (pt i)) (by simpa [cs] using hcap) hi
    ({pt} : Finset (Fin 4 → BaseField)) pointKer4 (fun _ => 1)
    (fun _ _ _ _ heq => pointKer4_injective heq)
    (fun x hx => by
      rw [Finset.mem_singleton.mp hx]
      exact point_component4_poly4 hP hdim hon hi (by simp))
  have hsum : ∑ x ∈ ({pt} : Finset (Fin 4 → BaseField)), ((1 : ℕ) : ℚ) * mixedDeg4 cs (pointKer4 x) ∅ = 1 := by
    simp [mixedDeg4_pointKer4]
  rw [hsum] at hdiv
  simpa [cs, curveDeg4] using hdiv

/-- A dominant 1D prime curve (`X 3 - C (pt 3) ∉ C`) with a retained shift `pt` has
`1 ≤ curveDeg4 C UClass4`. -/
lemma one_le_curveDeg4_U_of_domZ {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {pt : Fin 4 → BaseField} (hon : C ≤ pointKer4 pt)
    (hdom : MvPolynomial.X 3 - MvPolynomial.C (pt 3) ∉ C) :
    1 ≤ curveDeg4 C UClass4 := by
  have hcap : HasCap4 (MvPolynomial.X 3 - MvPolynomial.C (pt 3)) UClass4 :=
    hasCap4_sub hasCap4_X_3 (hasCap4_C _ _)
  let cs : Fin 4 → Class4 := ![UClass4, unitClass4, unitClass4, unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 1) (by simp [cs, leClass4, leCap4, unitClass4, unitCap4])
  have hdiv := divisorBound4_poly4 hcov C ∅ 0 hP (by simp) (by simpa using hdim)
    (MvPolynomial.X 3 - MvPolynomial.C (pt 3)) (by simpa [cs] using hcap) hdom
    ({pt} : Finset (Fin 4 → BaseField)) pointKer4 (fun _ => 1)
    (fun _ _ _ _ heq => pointKer4_injective heq)
    (fun x hx => by
      rw [Finset.mem_singleton.mp hx]
      exact point_component4_poly4 hP hdim hon hdom (by simp))
  have hsum : ∑ x ∈ ({pt} : Finset (Fin 4 → BaseField)), ((1 : ℕ) : ℚ) * mixedDeg4 cs (pointKer4 x) ∅ = 1 := by
    simp [mixedDeg4_pointKer4]
  rw [hsum] at hdiv
  simpa [cs, curveDeg4] using hdiv

/-- A vertical 2D prime surface (`DimLE4 S 2`, `¬ DimLE4 S 1`, `X 3 - C (pt 3) ∈ S`) containing a retained
shift `pt` satisfies `1 ≤ mixedDeg4 cs S {2, 3}` when `cs 2 = J0Class4`, `cs 3 = J0Class4`, all `cs j` are
chamber classes, and `cs 1 + cs 2 + cs 0 ≥ unitClass4`. -/
lemma one_le_mixedDeg4_J0J0_of_vertical_surf {cs : Fin 4 → Class4} (hc : CoversCoords4 cs)
    (hch : ∀ j, Chamber4 (cs j).1)
    (hcov3 : leClass4 unitClass4 (addClass4 (cs 1) (addClass4 (cs 2) (cs 0))))
    (h2 : cs 2 = J0Class4) (h3 : cs 3 = J0Class4)
    {S : Ideal Poly4} (hP : S.IsPrime) (hdim : DimLE4 S 2) (hnd1 : ¬ DimLE4 S 1)
    {pt : Fin 4 → BaseField} (hon : S ≤ pointKer4 pt)
    (hvert : MvPolynomial.X 3 - MvPolynomial.C (pt 3) ∈ S) :
    1 ≤ mixedDeg4 cs S {2, 3} := by
  have hex_i : ∃ i : Fin 4, MvPolynomial.X i - MvPolynomial.C (pt i) ∉ S := by
    by_contra! hall
    apply hnd1
    have heq : S = pointKer4 pt := by
      apply le_antisymm hon
      have hsub : ∀ f : Poly4, f - MvPolynomial.C (MvPolynomial.eval pt f) ∈ S := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq =>
          rw [map_add, map_add, show p + q - (MvPolynomial.C (MvPolynomial.eval pt p) +
            MvPolynomial.C (MvPolynomial.eval pt q)) =
            (p - MvPolynomial.C (MvPolynomial.eval pt p)) +
            (q - MvPolynomial.C (MvPolynomial.eval pt q)) by ring]
          exact Ideal.add_mem S hp hq
        | mul_X p i hp =>
          rw [map_mul, MvPolynomial.eval_X, map_mul,
            show p * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval pt p) * MvPolynomial.C (pt i) =
              (p - MvPolynomial.C (MvPolynomial.eval pt p)) * MvPolynomial.X i +
              MvPolynomial.C (MvPolynomial.eval pt p) * (MvPolynomial.X i - MvPolynomial.C (pt i)) by ring]
          exact Ideal.add_mem S (Ideal.mul_mem_right _ S hp) (Ideal.mul_mem_left S _ (hall i))
      intro f hf
      have := hsub f
      rwa [RingHom.mem_ker.mp hf, map_zero, sub_zero] at this
    rw [heq]
    have h0 := dimLE4_pointKer4 pt
    unfold DimLE4 K1_13_6_2_4.DimLE at h0 ⊢
    exact h0.trans (by simp)
  obtain ⟨i, hi⟩ := hex_i
  have hi3 : i ≠ 3 := fun h => hi (h ▸ hvert)
  let D1 := MvPolynomial.X i - MvPolynomial.C (pt i)
  have hD1_cap : HasCap4 D1 (cs 2) := by
    rw [h2]; refine hasCap4_sub ?_ (hasCap4_C _ _)
    match i with
    | ⟨0, _⟩ => exact hasCap4_mono (leClass4_mk le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0
    | ⟨1, _⟩ => exact hasCap4_mono (leClass4_mk le_rfl le_rfl (Nat.zero_le _) (by decide) le_rfl) hasCap4_X_1
    | ⟨2, _⟩ => exact hasCap4_X_2
    | ⟨3, _⟩ => exact (hi3 rfl).elim
  have hle_pt : S ⊔ Ideal.span {D1} ≤ pointKer4 pt :=
    sup_le hon ((Ideal.span_singleton_le_iff_mem _).mpr (by simp [D1, pointKer4, RingHom.mem_ker]))
  have : (pointKer4 pt).IsPrime := RingHom.ker_isPrime _
  obtain ⟨C, hCmin, hCle⟩ := Ideal.exists_minimalPrimes_le hle_pt
  have hC_vert : MvPolynomial.X 3 - MvPolynomial.C (pt 3) ∈ C :=
    hCmin.le (Ideal.mem_sup_left hvert)
  have hreg1 : IsLeftRegular (Ideal.Quotient.mk S D1) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hi)
  have hdimC : DimLE4 C 1 := dimLE4_of_le hCmin.le (dimLE4_after_section hreg1 hdim)
  have hC_nd0 : ¬ DimLE4 C 0 := by
    intro hC0
    have hdrop := natDegree_ext5_principalCut hP hi hCmin
    have hC0' := (dimLE4_iff_hilbert_le hCmin.isPrime.ne_top 0).mp hC0
    have hS1' : ¬ (MvPolynomial.affineHilbertPolynomial (ext5 S)).natDegree ≤ 1 :=
      mt (dimLE4_iff_hilbert_le hP.ne_top 1).mpr hnd1
    omega
  have h1_C : 1 ≤ curveDeg4 C J0Class4 := one_le_curveDeg4_J0_of_vertical hCmin.isPrime hdimC hC_nd0 hCle hC_vert
  have hdiv := divisorBound4_poly4 hc S {3} 2 hP (by decide) (by simpa using hdim) D1 hD1_cap hi
    ({C} : Finset (Ideal Poly4)) id (fun _ => 1) (Set.injOn_id _)
    (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact ⟨hCmin, one_le_lengthAt4 hCmin⟩)
  have hcur : mixedDeg4 cs C {3} = curveDeg4 C (cs 3) :=
    mixedDeg4_curve_eq_curveDeg4_at hdimC hch (i := 3) (by simpa [Equiv.swap_apply_def] using hcov3)
  rw [Finset.sum_singleton, Nat.cast_one, one_mul] at hdiv
  change mixedDeg4 cs C {3} ≤ mixedDeg4 cs S (insert 2 {3}) at hdiv
  rw [hcur, h3] at hdiv
  simpa [show insert (2 : Fin 4) ({3} : Finset (Fin 4)) = {2, 3} by decide] using h1_C.trans hdiv

/-! ### 8B. General Static Curve Descent, 1D-Jet Product Surfaces, and Algebraic-`Y` Surfaces -/

/-- Any nonzero `z`-free polynomial `R ∈ C` of cap `(P, 0)` with `P.1 < p7000` on a 1D prime `C`
bounds shifts on `C` by `Cstat k * curveDeg4 C (P, 0)`. -/
theorem static_curve_count_of_memS {α : Type*} {k : ℕ} {w : I → K} {Γ : Finset α}
    (F : ScalarFam k w Γ) (hk_lo : b7000 ≤ k) (hk_hi : k ≤ b7000 + 4527)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (hPlt : P.1 < p7000)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {R : Poly4} (hRne : R ≠ 0) (hRcap : HasCap4 R (P, 0)) (hRinC : R ∈ C)
    {Γ_C : Finset α} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (staticJetPointS F γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := by
  classical
  have hchar : CharP BaseField p7000 := by
    have hK : CharP K p7000 := by unfold p7000; infer_instance
    have hL : CharP L p7000 := charP_of_injective_algebraMap (algebraMap K L).injective p7000
    have hLP : CharP (Polynomial L) p7000 := inferInstance
    exact charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial L) BaseField) p7000
  have hcap_pderiv : ∀ (i : Fin 4) (f : Poly4), HasCap4 f (P, 0) → HasCap4 (MvPolynomial.pderiv i f) (P, 0) := by
    intro i f hf m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hsp : m + Finsupp.single i 1 ∈ f.support :=
      MvPolynomial.mem_support_iff.mpr fun h0 => hm (by rw [h0, zero_mul])
    have hcap := hf (m + Finsupp.single i 1) hsp
    simp only [Support4Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply] at hcap ⊢
    fin_cases i <;> simp at hcap <;> omega
  have hpderiv_props : ∀ (i : Fin 4) (f : Poly4),
      0 < f.degreeOf i → f.degreeOf i < p7000 →
      MvPolynomial.pderiv i f ≠ 0 ∧ (MvPolynomial.pderiv i f).totalDegree < f.totalDegree := by
    intro i f hpos hlt
    have hne : f ≠ 0 := by intro h0; simp [h0] at hpos
    have hdeg_ex : ∃ m ∈ f.support, m i = f.degreeOf i := by
      have hne_s : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun m : Fin 4 →₀ ℕ => m i)
      refine ⟨m, hm, ?_⟩
      rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]
      exact hmax.symm
    obtain ⟨m, hm, hmi⟩ := hdeg_ex
    have hpne : MvPolynomial.pderiv i f ≠ 0 := by
      intro h0
      have hc := congrArg (fun g : Poly4 => g.coeff (m - Finsupp.single i 1)) h0
      rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv] at hc
      have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext j
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : i = j
        · subst hj; simp; omega
        · simp [hj]
      rw [hadd] at hc
      have hmi_ne : ((m i : ℕ) : BaseField) ≠ 0 := by
        intro h0
        rw [CharP.cast_eq_zero_iff BaseField p7000] at h0
        have hle := Nat.le_of_dvd (by omega) h0
        omega
      have hf_ne : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hmi_pos : 1 ≤ m i := by rw [hmi]; exact hpos
      have hcoeff_eq : (((m - Finsupp.single i 1 : Fin 4 →₀ ℕ) i : ℕ) : BaseField) + 1 = (m i : BaseField) := by
        have hnat : (m - Finsupp.single i 1 : Fin 4 →₀ ℕ) i + 1 = m i := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        rw [← hnat, Nat.cast_add, Nat.cast_one]
      rw [hcoeff_eq] at hc
      exact mul_ne_zero hf_ne hmi_ne hc
    have htd : (MvPolynomial.pderiv i f).totalDegree < f.totalDegree := by
      have hne_sp : (MvPolynomial.pderiv i f).support.Nonempty := MvPolynomial.support_nonempty.mpr hpne
      rw [MvPolynomial.totalDegree, ← Finset.sup'_eq_sup hne_sp, Finset.sup'_lt_iff]
      intro s hs
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
      have hsp : s + Finsupp.single i 1 ∈ f.support :=
        MvPolynomial.mem_support_iff.mpr fun h0 => hs (by rw [h0, zero_mul])
      have hle := MvPolynomial.le_totalDegree hsp
      have hsum_add : (s + Finsupp.single i 1).sum (fun _ k => k) = s.sum (fun _ k => k) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      omega
    exact ⟨hpne, htd⟩
  have hdeg_le_P1 : ∀ (i : Fin 3) (f : Poly4), HasCap4 f (P, 0) → f.degreeOf i.castSucc ≤ P.1 := by
    intro i f hf
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Finset.sup_le; intro m hm
    have hcap := hf m hm
    simp only [Support4Cap, Set.mem_ofPred_eq] at hcap
    fin_cases i <;> dsimp <;> omega
  generalize htdR : R.totalDegree = deg
  induction deg using Nat.strong_induction_on generalizing R with
  | ind deg ih =>
    by_cases hE : 0 < R.degreeOf 2
    · by_cases hsep : sepH 2 R ∉ C
      · have hP2 : 1 ≤ P.2.2.1 := by
          rw [MvPolynomial.degreeOf_eq_sup] at hE
          have hne_s : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hRne
          obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun m : Fin 4 →₀ ℕ => m 2)
          rw [Finset.sup'_eq_sup] at hmax
          have hcap := hRcap m hm
          simp only [Support4Cap, Set.mem_ofPred_eq] at hcap
          omega
        exact static_curve_countS F hk_lo hk_hi hP hdim hCh 2 (Or.inr rfl)
          ⟨fun h => by omega, fun _ => hP2⟩ hRcap (fun h => by omega) hRinC hsep hdeg_pos hsub honC
      · push Not at hsep
        have hlt : R.degreeOf 2 < p7000 := (hdeg_le_P1 2 R hRcap).trans_lt hPlt
        obtain ⟨hpne, hptd⟩ := hpderiv_props 2 R hE hlt
        have hpcap : HasCap4 (MvPolynomial.pderiv 2 R) (P, 0) := hcap_pderiv 2 R hRcap
        have hpin : MvPolynomial.pderiv 2 R ∈ C := by
          have h2ne : (2 : BaseField) ≠ 0 := by
            intro h0
            have := (CharP.cast_eq_zero_iff BaseField p7000 2).mp (by simpa using h0)
            have : p7000 ≤ 2 := Nat.le_of_dvd (by decide) this
            unfold p7000 at this; omega
          have heq : MvPolynomial.pderiv 2 R = MvPolynomial.C (2 : BaseField) * sepH 2 R := by
            change MvPolynomial.pderiv 2 R = MvPolynomial.C (2 : BaseField) * (MvPolynomial.C (2 : BaseField)⁻¹ * MvPolynomial.pderiv 2 R)
            rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h2ne, map_one, one_mul]
          rw [heq]
          exact Ideal.mul_mem_left C _ hsep
        exact ih _ (htdR ▸ hptd) hpne hpcap hpin rfl
    · have hE0 : ∀ m ∈ R.support, m 2 = 0 := by
        intro m hm
        have hle : m 2 ≤ R.degreeOf 2 := by
          rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
        omega
      by_cases hZ : 0 < R.degreeOf 1
      · by_cases hsep : sepH 1 R ∉ C
        · have hP1 : 1 ≤ P.2.1 := by
            rw [MvPolynomial.degreeOf_eq_sup] at hZ
            have hne_s : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hRne
            obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun m : Fin 4 →₀ ℕ => m 1)
            rw [Finset.sup'_eq_sup] at hmax
            have hcap := hRcap m hm
            simp only [Support4Cap, Set.mem_ofPred_eq] at hcap
            omega
          exact static_curve_countS F hk_lo hk_hi hP hdim hCh 1 (Or.inl rfl)
            ⟨fun _ => hP1, fun h => by omega⟩ hRcap (fun _ => hE0) hRinC hsep hdeg_pos hsub honC
        · push Not at hsep
          have hlt : R.degreeOf 1 < p7000 := (hdeg_le_P1 1 R hRcap).trans_lt hPlt
          obtain ⟨hpne, hptd⟩ := hpderiv_props 1 R hZ hlt
          have hpcap : HasCap4 (MvPolynomial.pderiv 1 R) (P, 0) := hcap_pderiv 1 R hRcap
          have hpin : MvPolynomial.pderiv 1 R ∈ C := by
            simpa [sepH] using hsep
          exact ih _ (htdR ▸ hptd) hpne hpcap hpin rfl
      · have hZ0 : ∀ m ∈ R.support, m 1 = 0 := by
          intro m hm
          have hle : m 1 ≤ R.degreeOf 1 := by
            rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1) hm
          omega
        have hz0 : ∀ m ∈ R.support, m 3 = 0 := fun m hm => by
          have hcap := hRcap m hm; simp only [Support4Cap, Set.mem_ofPred_eq] at hcap; omega
        let fY : Polynomial BaseField :=
          ∑ m ∈ R.support, Polynomial.monomial (m 0) (R.coeff m)
        have hR_eq_fY : R = Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) fY := by
          dsimp only [fY]
          rw [← Polynomial.coe_eval₂RingHom, map_sum]
          conv_lhs => rw [← R.support_sum_monomial_coeff]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, MvPolynomial.monomial_eq,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_four, hZ0 m hm, hE0 m hm, hz0 m hm]
          simp
        have hfY_ne : fY ≠ 0 := by
          intro h0; rw [h0, Polynomial.eval₂_zero] at hR_eq_fY; exact hRne hR_eq_fY
        have hcard1 : Γ_C.card ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ Γ_C.card := by omega
          obtain ⟨γ1, hγ1, γ2, hγ2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Γ_C.card)
          let y1 : BaseField := staticJetPointS F γ1 0
          let y2 : BaseField := staticJetPointS F γ2 0
          have hyne : y1 ≠ y2 := by
            intro heq
            dsimp only [y1, y2, staticJetPointS, polyJetPoint] at heq
            have hpoly : liftPoly (F.scalar γ1) = liftPoly (F.scalar γ2) :=
              IsFractionRing.injective (Polynomial L) BaseField heq
            have hsc : F.scalar γ1 = F.scalar γ2 :=
              Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hpoly
            exact hne (F.distinct (hsub hγ1) (hsub hγ2) hsc)
          let φY : Polynomial BaseField →+* Poly4 :=
            Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
          let I0 : Ideal (Polynomial BaseField) := C.comap φY
          have hI0_prime : I0.IsPrime := Ideal.comap_isPrime φY C
          have hfY_mem : fY ∈ I0 := by
            change φY fY ∈ C
            simpa [φY, ← hR_eq_fY] using hRinC
          have hI0_ne_bot : I0 ≠ ⊥ := fun hbot => hfY_ne (by rwa [hbot, Ideal.mem_bot] at hfY_mem)
          have hmax : I0.IsMaximal := hI0_prime.isMaximal hI0_ne_bot
          have hev_all : ∀ (γ : α) (q : Polynomial BaseField),
              MvPolynomial.eval (staticJetPointS F γ) (φY q) = q.eval (staticJetPointS F γ 0) := by
            intro γ q
            induction q using Polynomial.induction_on' with
            | add p1 p2 hp1 hp2 => rw [map_add, map_add, Polynomial.eval_add, hp1, hp2]
            | monomial n a => simp [φY]
          have hle1 : I0 ≤ Ideal.span {Polynomial.X - Polynomial.C y1} := by
            intro p hp
            rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
            have h0 := RingHom.mem_ker.mp (honC γ1 hγ1 hp)
            rwa [hev_all γ1 p] at h0
          have hle2 : I0 ≤ Ideal.span {Polynomial.X - Polynomial.C y2} := by
            intro p hp
            rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
            have h0 := RingHom.mem_ker.mp (honC γ2 hγ2 hp)
            rwa [hev_all γ2 p] at h0
          have hne_top1 : Ideal.span {Polynomial.X - Polynomial.C y1} ≠ ⊤ := by
            intro htop
            have h1 : (1 : Polynomial BaseField) ∈ Ideal.span {Polynomial.X - Polynomial.C y1} := htop ▸ trivial
            rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_one] at h1
            exact one_ne_zero h1
          have hne_top2 : Ideal.span {Polynomial.X - Polynomial.C y2} ≠ ⊤ := by
            intro htop
            have h1 : (1 : Polynomial BaseField) ∈ Ideal.span {Polynomial.X - Polynomial.C y2} := htop ▸ trivial
            rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_one] at h1
            exact one_ne_zero h1
          have heq1 := hmax.eq_of_le hne_top1 hle1
          have heq2 := hmax.eq_of_le hne_top2 hle2
          have hmem : Polynomial.X - Polynomial.C y1 ∈ Ideal.span {Polynomial.X - Polynomial.C y2} :=
            heq2 ▸ heq1.symm ▸ Ideal.mem_span_singleton_self _
          rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hmem
          exact hyne hmem.symm
        have hC_ge1 : (1 : ℚ) ≤ (Cstat k : ℚ) := by
          have : 1 ≤ Cstat k := by
            unfold Cstat; apply le_max_of_le_left; unfold b7000 at hk_lo; omega
          exact_mod_cast this
        calc (Γ_C.card : ℚ) ≤ 1 := by exact_mod_cast hcard1
          _ = 1 * 1 := (mul_one 1).symm
          _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) :=
              mul_le_mul hC_ge1 hdeg_pos (by norm_num) (by linarith)

theorem static_curve_count_of_mem {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (_hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4527)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (hPlt : P.1 < p7000)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {R : Poly4} (hRne : R ≠ 0) (hRcap : HasCap4 R (P, 0)) (hRinC : R ∈ C)
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (staticJetPoint M F γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead.toNat) : ℚ) * curveDeg4 C (P, 0) :=
  static_curve_count_of_memS (ScalarFam.ofModel M F) (Nat.le_add_right _ _) (by omega)
    hP hdim hCh hPlt hdeg_pos hRne hRcap hRinC hsub honC

/-- Coefficient of `z^r` (`X 3 ^ r`) of a polynomial `f : Poly4`, returned as a `z`-free polynomial. -/
def zCoeff (r : ℕ) (f : Poly4) : Poly4 :=
  ∑ m ∈ f.support.filter (fun m => m 3 = r),
    MvPolynomial.monomial (m - Finsupp.single 3 r) (f.coeff m)

lemma isZFree_zCoeff (r : ℕ) (f : Poly4) : IsZFree (zCoeff r f) := by
  classical
  intro m hm
  rw [zCoeff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with heq
  · rw [← heq]
    have hk3 := (Finset.mem_filter.mp hk).2
    simp [Finsupp.tsub_apply, hk3]
  · exact (hne rfl).elim

lemma hasCap4_zCoeff {p : Cap4} {a : ℕ} {f : Poly4} (hf : HasCap4 f (p, a)) (r : ℕ) :
    HasCap4 (zCoeff r f) (p, 0) := by
  classical
  intro m hm
  rw [zCoeff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with heq
  · rw [← heq]
    have hk_mem := (Finset.mem_filter.mp hk).1
    have hk3 := (Finset.mem_filter.mp hk).2
    have hcap := hf k hk_mem
    simp only [Support4Cap, Set.mem_ofPred_eq] at hcap ⊢
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hk3] <;> omega
  · exact (hne rfl).elim

lemma sum_zCoeff_eq (f : Poly4) :
    ∑ r ∈ Finset.range (f.degreeOf 3 + 1), zCoeff r f * MvPolynomial.X 3 ^ r = f := by
  classical
  have hterm : ∀ r : ℕ,
      zCoeff r f * MvPolynomial.X 3 ^ r =
        ∑ m ∈ f.support.filter (fun m => m 3 = r), MvPolynomial.monomial m (f.coeff m) := by
    intro r
    rw [zCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm3 := (Finset.mem_filter.mp hm).2
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun e => MvPolynomial.monomial e (f.coeff m)) ?_
    ext i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hi : 3 = i
    · subst hi; simp [hm3]
    · simp [hi]
  simp_rw [hterm]
  rw [← Finset.sum_biUnion]
  · conv_rhs => rw [← f.support_sum_monomial_coeff]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hm, _⟩; exact hm
    · intro hm
      refine ⟨m 3, Nat.lt_succ_of_le ?_, hm, rfl⟩
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
  · intro r1 _ r2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    exact hne ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)

lemma exists_zCoeff_ne_zero {f : Poly4} (hf : f ≠ 0) : ∃ r : ℕ, zCoeff r f ≠ 0 := by
  by_contra! hall
  apply hf
  rw [← sum_zCoeff_eq f]
  exact Finset.sum_eq_zero fun r _ => by rw [hall r, zero_mul]

/-- A 2D prime `S` in `Poly4` is a `z`-product (`C_jet × A^1_z`) if it is generated by its `z`-free elements. -/
def IsProductZ (S : Ideal Poly4) : Prop :=
  S = Ideal.span { f : Poly4 | f ∈ S ∧ IsZFree f }

lemma zCoeff_mem_of_isProductZ {S : Ideal Poly4} (hprod : IsProductZ S) {f : Poly4} (hf : f ∈ S)
    (r : ℕ) : zCoeff r f ∈ S := by
  classical
  -- Show `{ g : Poly4 | ∀ n, zCoeff n g ∈ S }` is an ideal containing all `z`-free elements of `S`.
  have hcoeff_zCoeff : ∀ (n : ℕ) (g : Poly4) (m : Fin 4 →₀ ℕ),
      (zCoeff n g).coeff m = if m 3 = 0 then g.coeff (m + Finsupp.single 3 n) else 0 := by
    intro n g m
    dsimp only [zCoeff]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm3 : m 3 = 0
    · rw [ite_eq_left hm3]
      by_cases hmem : m + Finsupp.single 3 n ∈ g.support
      · have hflt : m + Finsupp.single 3 n ∈ g.support.filter (fun k => k 3 = n) :=
          Finset.mem_filter.mpr ⟨hmem, by simp [hm3]⟩
        rw [Finset.sum_eq_single (m + Finsupp.single 3 n)]
        · have hsub : m + Finsupp.single 3 n - Finsupp.single 3 n = m := by
            ext i; simp
          rw [hsub, ite_eq_left rfl]
        · intro k hk hkne
          apply ite_eq_right
          intro heq
          apply hkne
          have hk3 := (Finset.mem_filter.mp hk).2
          ext i
          have hi := congrArg (fun s : Fin 4 →₀ ℕ => s i) heq
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hi ⊢
          by_cases h3 : 3 = i
          · subst h3; simp [hk3, hm3]
          · simp [h3] at hi ⊢; exact hi
        · intro hnot; exact (hnot hflt).elim
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        apply Finset.sum_eq_zero; intro k hk
        apply ite_eq_right
        intro heq
        apply hmem
        have hk3 := (Finset.mem_filter.mp hk).2
        have hkeq : k = m + Finsupp.single 3 n := by
          ext i
          have hi := congrArg (fun s : Fin 4 →₀ ℕ => s i) heq
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hi ⊢
          by_cases h3 : 3 = i
          · subst h3; simp [hk3, hm3]
          · simp [h3] at hi ⊢; exact hi
        exact hkeq ▸ (Finset.mem_filter.mp hk).1
    · rw [ite_eq_right hm3]
      apply Finset.sum_eq_zero; intro k hk
      apply ite_eq_right
      intro heq
      have hk3 := (Finset.mem_filter.mp hk).2
      have := congrArg (fun s : Fin 4 →₀ ℕ => s 3) heq
      simp [Finsupp.tsub_apply, hk3] at this
      exact hm3 this.symm
  have hzCoeff_add : ∀ (n : ℕ) (a b : Poly4), zCoeff n (a + b) = zCoeff n a + zCoeff n b := by
    intro n a b; apply MvPolynomial.ext; intro m
    change (zCoeff n (a + b)).coeff m = (zCoeff n a).coeff m + (zCoeff n b).coeff m
    rw [hcoeff_zCoeff, hcoeff_zCoeff, hcoeff_zCoeff]
    split_ifs <;> simp [AddMonoidAlgebra.coeff_add]
  have hzCoeff_mul : ∀ (n : ℕ) (a b : Poly4),
      zCoeff n (a * b) = ∑ i ∈ Finset.range (n + 1), zCoeff i a * zCoeff (n - i) b := by
    intro n a b
    -- Prove by checking both sides multiplied by `X 3 ^ n` and summed? Better: coefficientwise via `coeff_mul`!
    apply MvPolynomial.ext; intro m
    rw [hcoeff_zCoeff, MvPolynomial.coeff_sum]
    by_cases hm3 : m 3 = 0
    · rw [ite_eq_left hm3, MvPolynomial.coeff_mul]
      simp_rw [MvPolynomial.coeff_mul]
      -- Match antidiagonal `(u, v)` of `m + single 3 n` with `i = u 3`, `(u - single 3 i, v - single 3 (n - i))`
      symm
      calc ∑ i ∈ Finset.range (n + 1), ∑ x ∈ Finset.antidiagonal m,
            (zCoeff i a).coeff x.1 * (zCoeff (n - i) b).coeff x.2
          = ∑ i ∈ Finset.range (n + 1), ∑ x ∈ Finset.antidiagonal m,
              a.coeff (x.1 + Finsupp.single 3 i) * b.coeff (x.2 + Finsupp.single 3 (n - i)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x hx => ?_
            have hxsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
            have hx3 : x.1 3 + x.2 3 = 0 := by
              have := congrArg (fun s : Fin 4 →₀ ℕ => s 3) hxsum; simpa [hm3] using this
            have hx1 : x.1 3 = 0 := by omega
            have hx2 : x.2 3 = 0 := by omega
            rw [hcoeff_zCoeff, hcoeff_zCoeff, ite_eq_left hx1, ite_eq_left hx2]
        _ = ∑ y ∈ Finset.antidiagonal (m + Finsupp.single 3 n), a.coeff y.1 * b.coeff y.2 := by
            rw [Finset.sum_sigma']
            refine Finset.sum_nbij (fun p : (i : ℕ) × ((Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ)) =>
                (p.2.1 + Finsupp.single 3 p.1, p.2.2 + Finsupp.single 3 (n - p.1))) ?_ ?_ ?_ (fun _ _ => rfl)
            · rintro ⟨i, ⟨u, v⟩⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp ⊢
              ext j
              simp only [Finsupp.add_apply, Finsupp.single_apply]
              have hj := congrArg (fun s : Fin 4 →₀ ℕ => s j) hp.2
              simp only [Finsupp.add_apply] at hj
              by_cases h3 : 3 = j
              · subst h3; simp; omega
              · simp [h3]; exact hj
            · rintro ⟨i1, ⟨u1, v1⟩⟩ hp1 ⟨i2, ⟨u2, v2⟩⟩ hp2 heq
              simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp1 hp2
              have h1 := congrArg Prod.fst heq
              have h2 := congrArg Prod.snd heq
              have hu13 : u1 3 = 0 := by
                have := congrArg (fun s : Fin 4 →₀ ℕ => s 3) hp1.2; simp [hm3] at this; exact this.1
              have hu23 : u2 3 = 0 := by
                have := congrArg (fun s : Fin 4 →₀ ℕ => s 3) hp2.2; simp [hm3] at this; exact this.1
              have hi : i1 = i2 := by
                have := congrArg (fun s : Fin 4 →₀ ℕ => s 3) h1
                simpa [hu13, hu23] using this
              subst hi
              have hu : u1 = u2 := add_right_cancel h1
              have hv : v1 = v2 := add_right_cancel h2
              subst hu; subst hv; rfl
            · rintro ⟨u, v⟩ hy
              simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hy
              have huv3 : u 3 + v 3 = n := by
                have := congrArg (fun s : Fin 4 →₀ ℕ => s 3) hy
                simpa [hm3] using this
              refine ⟨⟨u 3, (u - Finsupp.single 3 (u 3), v - Finsupp.single 3 (v 3))⟩, ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
                refine ⟨by omega, ?_⟩
                ext j
                have hj := congrArg (fun s : Fin 4 →₀ ℕ => s j) hy
                simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hj ⊢
                by_cases h3 : 3 = j
                · subst h3; simp [hm3]
                · simp [h3] at hj ⊢; exact hj
              · ext j <;> simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                · by_cases h3 : 3 = j
                  · subst h3; simp
                  · simp [h3]
                · by_cases h3 : 3 = j
                  · subst h3; simp; omega
                  · simp [h3]
    · rw [ite_eq_right hm3]
      symm; apply Finset.sum_eq_zero; intro i _
      rw [MvPolynomial.coeff_mul]
      apply Finset.sum_eq_zero; intro x hx
      have hxsum := Finset.mem_antidiagonal.mp hx
      have hx3 : x.1 3 + x.2 3 = m 3 := congrArg (fun s : Fin 4 →₀ ℕ => s 3) hxsum
      by_cases h1 : x.1 3 = 0
      · have h2 : x.2 3 ≠ 0 := by omega
        rw [hcoeff_zCoeff (n - i) b x.2, ite_eq_right h2, mul_zero]
      · rw [hcoeff_zCoeff i a x.1, ite_eq_right h1, zero_mul]
  let J : Ideal Poly4 :=
    { carrier := { g : Poly4 | ∀ n, zCoeff n g ∈ S }
      add_mem' := fun {a b} ha hb n => by rw [hzCoeff_add]; exact Ideal.add_mem S (ha n) (hb n)
      zero_mem' := fun n => by
        have : zCoeff n (0 : Poly4) = 0 := by simp [zCoeff]
        rw [this]; exact Ideal.zero_mem S
      smul_mem' := fun a {b} hb n => by
        change zCoeff n (a * b) ∈ S
        rw [hzCoeff_mul]
        exact Ideal.sum_mem S fun i _ => Ideal.mul_mem_left S _ (hb (n - i)) }
  have hle : S ≤ J := by
    rw [hprod, Ideal.span_le]
    rintro g ⟨hgS, hgZ⟩ n
    have hzeq : zCoeff n g = if n = 0 then g else 0 := by
      apply MvPolynomial.ext; intro m
      rw [hcoeff_zCoeff]
      by_cases hn : n = 0
      · subst hn; rw [ite_eq_left rfl, Finsupp.single_zero, add_zero]
        by_cases hm3 : m 3 = 0
        · rw [ite_eq_left hm3]
        · rw [ite_eq_right hm3]
          by_contra hne
          exact hm3 (hgZ m (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)))
      · rw [ite_eq_right hn, AddMonoidAlgebra.coeff_zero]
        split_ifs with hm3
        · by_contra hne
          have h3 := hgZ (m + Finsupp.single 3 n) (MvPolynomial.mem_support_iff.mpr hne)
          simp [hm3] at h3
          exact hn h3
        · rfl
    rw [hzeq]
    split_ifs
    · exact hgS
    · exact Ideal.zero_mem S
  exact hle hf r

/-- **1D-Jet Product Surface Bound (`product_1D_surface_count`):**
If `S` is a 2D `z`-product prime containing a nonzero polynomial `P1` of cap `(p1, a1)` (with `Chamber4 p1`,
`1 ≤ p1.2.2.1`, `p1.1 < p7000`), and `X 3 ∉ S`, then shifts on `S` cost at most
`Cstat k * mixedDeg4 cs S {2, 3}` where `cs 2 = UClass4` and `cs 3 = (p1, 0)`. -/
theorem product_1D_surface_count {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 4527)
    {cs : Fin 4 → Class4} (hc : CoversCoords4 cs) (hch : ∀ j, Chamber4 (cs j).1)
    (hcov3 : leClass4 unitClass4 (addClass4 (cs 1) (addClass4 (cs 2) (cs 0))))
    {p1 : Cap4} {a1 : ℕ} (hCh1 : Chamber4 p1) (hp1_u : 1 ≤ p1.2.2.1) (hp1_lt : p1.1 < p7000)
    (h2 : cs 2 = UClass4) (h3 : cs 3 = (p1, 0))
    {S : Ideal Poly4} (hP : S.IsPrime) (hdim : DimLE4 S 2) (hnd1 : ¬ DimLE4 S 1)
    (hz_nS : MvPolynomial.X 3 ∉ S) (hprod : IsProductZ S)
    {P1 : Poly4} (hP1_ne : P1 ≠ 0) (hP1_cap : HasCap4 P1 (p1, a1)) (hP1_mem : P1 ∈ S)
    {Γ_S : Finset K} (hsub : Γ_S ⊆ Γ)
    (honS : ∀ γ ∈ Γ_S, S ≤ pointKer4 (jetPoint M F γ)) :
    (Γ_S.card : ℚ) ≤ (Cstat (b7000 + M.overhead.toNat) : ℚ) * mixedDeg4 cs S {2, 3} := by
  classical
  by_cases hne : Γ_S.Nonempty
  · obtain ⟨r, hr_ne⟩ := exists_zCoeff_ne_zero hP1_ne
    let R : Poly4 := zCoeff r P1
    have hR_mem : R ∈ S := zCoeff_mem_of_isProductZ hprod hP1_mem r
    have hR_cap : HasCap4 R (p1, 0) := hasCap4_zCoeff hP1_cap r
    -- Define the `z = 0` curve `C := S ⊔ ⟨X 3⟩`, which is prime because `S` is generated by `z`-free polynomials!
    let C : Ideal Poly4 := S ⊔ Ideal.span {MvPolynomial.X 3}
    let evalZ0 : Poly4 →+* Poly4 :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i = 3 then 0 else MvPolynomial.X i)
    have hevalZ0_zfree : ∀ g : Poly4, IsZFree g → evalZ0 g = g := by
      intro g hg
      conv_rhs => rw [← g.support_sum_monomial_coeff]
      conv_lhs => rw [← g.support_sum_monomial_coeff]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi3 : i ≠ 3 := fun h => by
        subst h
        exact (Finsupp.mem_support_iff.mp hi) (hg m hm)
      simp [evalZ0, hi3]
    have hmem_C_iff : ∀ f : Poly4, f ∈ C ↔ evalZ0 f ∈ S := by
      intro f
      have hf_sub : f - evalZ0 f ∈ Ideal.span {MvPolynomial.X 3} := by
        have hstep : ∀ g : Poly4, g - evalZ0 g ∈ Ideal.span {MvPolynomial.X 3} := by
          intro g
          induction g using MvPolynomial.induction_on with
          | C c => simp [evalZ0]
          | add p q hp hq =>
            rw [map_add, show p + q - (evalZ0 p + evalZ0 q) = (p - evalZ0 p) + (q - evalZ0 q) by ring]
            exact Ideal.add_mem _ hp hq
          | mul_X p i hp =>
            rw [map_mul,
              show p * MvPolynomial.X i - evalZ0 p * evalZ0 (MvPolynomial.X i) =
                (p - evalZ0 p) * MvPolynomial.X i + evalZ0 p * (MvPolynomial.X i - evalZ0 (MvPolynomial.X i)) by ring]
            refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
            by_cases hi : i = 3
            · subst hi
              have hx3 : evalZ0 (MvPolynomial.X 3) = 0 := by simp [evalZ0]
              rw [hx3, sub_zero]
              exact Ideal.mem_span_singleton_self _
            · simp [evalZ0, hi]
        exact hstep f
      constructor
      · intro hfC
        have heval_C : ∀ g ∈ C, evalZ0 g ∈ S := by
          intro g hg
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hg
          rw [map_add]
          have hb0 : evalZ0 b = 0 := by
            obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hb
            simp [evalZ0]
          rw [hb0, add_zero]
          have ha_eval : evalZ0 a ∈ S := by
            have hle : S ≤ S.comap evalZ0 := by
              conv_lhs => rw [hprod]
              rw [Ideal.span_le]
              rintro w ⟨hwS, hwZ⟩
              rw [SetLike.mem_coe, Ideal.mem_comap, hevalZ0_zfree w hwZ]
              exact hwS
            exact hle ha
          exact ha_eval
        exact heval_C f hfC
      · intro hfS
        rw [show f = evalZ0 f + (f - evalZ0 f) by ring]
        exact Ideal.add_mem C (Ideal.mem_sup_left hfS) (Ideal.mem_sup_right hf_sub)
    have hC_eq_comap : C = S.comap evalZ0 := Ideal.ext hmem_C_iff
    have hC_prime : C.IsPrime := hC_eq_comap ▸ Ideal.comap_isPrime evalZ0 S
    have hC_min : C.IsMinimalPrime C := ⟨⟨hC_prime, le_rfl⟩, fun _ hQ _ => hQ.2⟩
    have hreg : IsLeftRegular (Ideal.Quotient.mk S (MvPolynomial.X 3)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hz_nS)
    have hdimC : DimLE4 C 1 := dimLE4_after_section hreg hdim
    have hC_nd0 : ¬ DimLE4 C 0 := by
      intro hC0
      have hdrop := natDegree_ext5_principalCut hP hz_nS hC_min
      have hC0' := (dimLE4_iff_hilbert_le hC_prime.ne_top 0).mp hC0
      have hS1' : ¬ (MvPolynomial.affineHilbertPolynomial (ext5 S)).natDegree ≤ 1 :=
        mt (dimLE4_iff_hilbert_le hP.ne_top 1).mpr hnd1
      omega
    -- Every `γ ∈ Γ_S` satisfies `C ≤ pointKer4 (staticJetPoint M F γ)`.
    have honC : ∀ γ ∈ Γ_S, C ≤ pointKer4 (staticJetPoint M F γ) := by
      intro γ hγ
      refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (by simp [pointKer4, RingHom.mem_ker, staticJetPoint]))
      conv_lhs => rw [hprod]
      rw [Ideal.span_le]
      rintro g ⟨hgS, hgZ⟩
      rw [SetLike.mem_coe, pointKer4, RingHom.mem_ker]
      have h0 := RingHom.mem_ker.mp (honS γ hγ hgS)
      have heq : MvPolynomial.eval (staticJetPoint M F γ) g = MvPolynomial.eval (jetPoint M F γ) g := by
        conv_lhs => rw [← g.support_sum_monomial_coeff]
        conv_rhs => rw [← g.support_sum_monomial_coeff]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
        congr 1
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_four, Fin.prod_univ_four, hgZ m hm, pow_zero, mul_one, pow_zero, mul_one]
        rfl
      rw [heq, h0]
    obtain ⟨γ0, hγ0⟩ := hne
    have h1_J0 : 1 ≤ curveDeg4 C J0Class4 :=
      one_le_curveDeg4_J0_of_vertical hC_prime hdimC hC_nd0 (honC γ0 hγ0)
        (by
          have h0 : staticJetPoint M F γ0 3 = 0 := rfl
          rw [h0, map_zero, sub_zero]
          exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hJ0_le : leClass4 J0Class4 (p1, 0) :=
      leClass4_mk (hp1_u.trans (hCh1.1.trans hCh1.2.1)) (hp1_u.trans hCh1.1) hp1_u
        (le_trans (by omega : 2 ≤ 2 * p1.2.2.1) (le_trans (le_max_right _ _) hCh1.2.2.1)) le_rfl
    have h1_p1 : 1 ≤ curveDeg4 C (p1, 0) :=
      h1_J0.trans (curveDeg4_mono hdimC chamber4_J0 hCh1 hJ0_le)
    have hcount := static_curve_count_of_mem M F hlo hhi hC_prime hdimC hCh1 hp1_lt h1_p1
      hr_ne hR_cap (Ideal.mem_sup_left hR_mem) hsub honC
    -- Bound `curveDeg4 C (p1, 0) ≤ mixedDeg4 cs S {2, 3}` via `divisorBound4_poly4` on `S ⊔ ⟨X 3⟩ = C`.
    have hdiv := divisorBound4_poly4 hc S {3} 2 hP (by decide) (by simpa using hdim)
      (MvPolynomial.X 3) (by rw [h2]; exact hasCap4_X_3) hz_nS
      ({C} : Finset (Ideal Poly4)) id (fun _ => 1) (Set.injOn_id _)
      (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact ⟨hC_min, one_le_lengthAt4 hC_min⟩)
    have hcur : mixedDeg4 cs C {3} = curveDeg4 C (cs 3) :=
      mixedDeg4_curve_eq_curveDeg4_at hdimC hch (i := 3) (by simpa [Equiv.swap_apply_def] using hcov3)
    rw [Finset.sum_singleton, Nat.cast_one, one_mul] at hdiv
    change mixedDeg4 cs C {3} ≤ mixedDeg4 cs S (insert 2 {3}) at hdiv
    rw [hcur, h3] at hdiv
    have hdeg_le : curveDeg4 C (p1, 0) ≤ mixedDeg4 cs S {2, 3} := by
      simpa [show insert (2 : Fin 4) ({3} : Finset (Fin 4)) = {2, 3} by decide] using hdiv
    exact hcount.trans (mul_le_mul_of_nonneg_left hdeg_le (Nat.cast_nonneg _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mixedDeg4_nonneg cs S {2, 3} (by simpa using hdim))

/-- **Transcendence-Degree Lower Bound on `curveDeg4` (`finrank_le_curveDeg4_var`):**
If `b : Fin m → Poly4` are `BaseField[X_v]`-linearly independent modulo a 1D prime `C` in `Poly4`,
and `HasCap4 (X v) Dv` (`Chamber4 Dv.1`), then `m ≤ curveDeg4 C Dv`. Works in arbitrary characteristic
without separability. -/
theorem finrank_le_curveDeg4_var (v : Fin 4) (Dv : Class4)
    (hDv_ch : Chamber4 Dv.1) (hX : HasCap4 (MvPolynomial.X v) Dv)
    {C : Ideal Poly4} (_hP : C.IsPrime) (hdim : DimLE4 C 1)
    {m : ℕ} (b : Fin m → Poly4)
    (hli : ∀ c : Fin m → Polynomial BaseField,
      (∑ j, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X v) (c j) * b j) ∈ C →
      ∀ j, c j = 0) :
    (m : ℚ) ≤ curveDeg4 C Dv := by
  classical
  let cs : Fin 4 → Class4 := ![Dv, unitClass4, unitClass4, unitClass4]
  let B : Low48BentCycle.Family := family4 cs
  have h0B : ∀ i : Fin 5, (0 : Fin 5 →₀ ℕ) ∈ B i := zero_mem_family4 cs
  -- Extract linear Hilbert formula for `B` on `ext5 C` (identical to `gradedHilbert_curve_linear`).
  obtain ⟨p, _, hp, _, _⟩ := K1_13_6_2_4_1.forms_of_counts K1_13_6_2_4_1_1.proof
    (Low48BentCycle.Generator B) (Low48BentCycle.slot B)
    (Low48BentCycle.gradedIdeal B (ext5 C)) (Low48BentCycle.gradedIdeal B (ext5 C))
    (Low48BentCycle.gradedIdeal_homogeneous B (ext5 C))
    (Low48BentCycle.gradedIdeal_homogeneous B (ext5 C)) le_rfl
  obtain ⟨N0, hN0⟩ := hp
  have hdiag (t : K1_13_6_2_4_1.Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
    Low48BentCycle.diagonal_hilbert B h0B (ext5 C) t n
  have hdeg_p : p.totalDegree ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hsup : ∃ α ∈ p.support, 2 ≤ α.sum (fun _ k => k) := by
      rw [MvPolynomial.totalDegree] at hgt
      by_contra! hall
      have hle : p.support.sup (fun s => s.sum (fun _ k => k)) ≤ 1 := Finset.sup_le fun α hα => by
        have := hall α hα; omega
      omega
    -- Use `MvPolynomial.totalDegree_le_iff_coeff_eq_zero`: take `t_k = (k_0, ..., k_4)`?
    -- Actually `K1_13_6_2_4_2.hilbert_degree_le` gives `(affineHilbertPolynomial (diagonalIdeal B (ext5 C) t)).natDegree ≤ 1`
    -- for every `t` with `∀ i, 0 < t i`!
    -- Choose `t : Fin 5 → ℕ` with `∀ i, 0 < t i` where the top homogeneous component of `p` does not vanish!
    -- Wait: let `d := p.totalDegree ≥ 2`, `p_d := homogeneousComponent d p ≠ 0`.
    let d := p.totalDegree
    have hd2 : 2 ≤ d := hgt
    let pd : MvPolynomial (Fin 5) ℚ := MvPolynomial.homogeneousComponent d p
    have hpd_ne : pd ≠ 0 := by
      obtain ⟨α, hα, hαd⟩ : ∃ α ∈ p.support, α.sum (fun _ k => k) = d := by
        have hne_s : p.support.Nonempty := by
          obtain ⟨α, hα, _⟩ := hsup; exact ⟨α, hα⟩
        obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 5 →₀ ℕ => s.sum (fun _ k => k))
        exact ⟨α, hα, by rw [Finset.sup'_eq_sup] at hmax; exact hmax.symm⟩
      intro h0
      have hc := congrArg (fun q : MvPolynomial (Fin 5) ℚ => q.coeff α) h0
      rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_homogeneousComponent,
        ite_eq_left (show Finsupp.degree α = d from hαd)] at hc
      exact MvPolynomial.mem_support_iff.mp hα hc
    -- Since `ℚ` is infinite, find `t : Fin 5 → ℕ` with `∀ i, 1 ≤ t i` and `eval (fun i => (t i : ℚ)) pd ≠ 0`!
    have hex_t : ∃ t : Fin 5 → ℕ, (∀ i, 1 ≤ t i) ∧ MvPolynomial.eval (fun i => (t i : ℚ)) pd ≠ 0 := by
      -- Inductively on variables: nonzero polynomial over `ℚ` cannot vanish on `ℕ_{≥ 1}^5`.
      have hgen : ∀ (k : ℕ) (q : MvPolynomial (Fin k) ℚ), q ≠ 0 →
          ∃ t : Fin k → ℕ, (∀ i, 1 ≤ t i) ∧ MvPolynomial.eval (fun i => (t i : ℚ)) q ≠ 0 := by
        intro k
        induction k with
        | zero =>
          intro q hq
          refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
          have hqeq : q = MvPolynomial.C (MvPolynomial.eval (fun i => ((Fin.elim0 i : ℕ) : ℚ)) q) := by
            apply MvPolynomial.ext; intro m
            have hm0 : m = 0 := by ext i; exact i.elim0
            subst hm0
            rw [MvPolynomial.coeff_C, ite_eq_left rfl, MvPolynomial.eval_eq']
            by_cases h0s : (0 : Fin 0 →₀ ℕ) ∈ q.support
            · have hsub : q.support = {0} := by
                ext s; simp only [Finset.mem_singleton]
                constructor
                · intro _; ext i; exact i.elim0
                · rintro rfl; exact h0s
              rw [hsub, Finset.sum_singleton]; simp
            · rw [MvPolynomial.notMem_support_iff.mp h0s]
              symm; apply Finset.sum_eq_zero; intro s hs
              have hs0 : s = 0 := by ext i; exact i.elim0
              exact (h0s (hs0 ▸ hs)).elim
          intro h0; rw [h0, map_zero] at hqeq; exact hq hqeq
        | succ k ihk =>
          intro q hq
          let q' : Polynomial (MvPolynomial (Fin k) ℚ) := MvPolynomial.finSuccEquiv ℚ k q
          have hq'ne : q' ≠ 0 := fun h0 => hq ((MvPolynomial.finSuccEquiv ℚ k).injective (by simp [q', h0]))
          have hlc_ne : q'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq'ne
          obtain ⟨t', ht'1, ht'ne⟩ := ihk q'.leadingCoeff hlc_ne
          let u : Polynomial ℚ := q'.map (MvPolynomial.eval (fun i => (t' i : ℚ)))
          have hu_ne : u ≠ 0 := by
            intro h0
            have hcoeff : u.coeff q'.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
            rw [Polynomial.coeff_map] at hcoeff
            exact ht'ne hcoeff
          -- `u` has at most `u.natDegree` roots in `ℚ`, so some `a ∈ [1, u.natDegree + 1]` has `u.eval a ≠ 0`!
          have hex_a : ∃ a : ℕ, 1 ≤ a ∧ u.eval (a : ℚ) ≠ 0 := by
            by_contra! hall
            have hsub : ((Finset.Icc 1 (u.natDegree + 1)).image (fun a : ℕ => (a : ℚ))) ⊆ u.roots.toFinset := by
              intro x hx
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hu_ne, Polynomial.IsRoot]
              exact hall a (Finset.mem_Icc.mp ha).1
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc] at hcard
            have hroots := (Multiset.toFinset_card_le u.roots).trans (Polynomial.card_roots' u)
            omega
          obtain ⟨a, ha1, hane⟩ := hex_a
          let t : Fin (k + 1) → ℕ := Fin.cons a t'
          refine ⟨t, fun i => Fin.cases ha1 ht'1 i, ?_⟩
          have heval : MvPolynomial.eval (fun i => (t i : ℚ)) q = u.eval (a : ℚ) := by
            have h1 := MvPolynomial.eval_eq_eval_mv_eval' (s := fun i => (t' i : ℚ)) (y := (a : ℚ)) q
            have hfun : Fin.cons (a : ℚ) (fun i => (t' i : ℚ)) = fun i => (t i : ℚ) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [← hfun, h1]
          rw [heval]; exact hane
      exact hgen 5 pd hpd_ne
    obtain ⟨t, ht1, htne⟩ := hex_t
    let tG : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm t
    -- For all `n ≥ N0`, `p.eval (fun i => ((n * t i : ℕ) : ℚ)) = affineHilbertFunction (diagonalIdeal B (ext5 C) tG) n`.
    let qn : Polynomial ℚ :=
      ∑ α ∈ p.support, Polynomial.C (p.coeff α * ∏ i : Fin 5, (t i : ℚ) ^ α i) *
        Polynomial.X ^ (α.sum fun _ k => k)
    have hqn_eval : ∀ n : ℕ, qn.eval (n : ℚ) = p.eval (fun i => ((n * t i : ℕ) : ℚ)) := by
      intro n
      dsimp only [qn]
      rw [← Polynomial.coe_evalRingHom, map_sum, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_mul, mul_pow, Finset.prod_mul_distrib]
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.prod_pow_eq_pow_sum]
      ring
    have hqn_coeff_d : qn.coeff d = MvPolynomial.eval (fun i => (t i : ℚ)) pd := by
      dsimp only [qn, pd]
      rw [← Polynomial.lcoeff_apply, map_sum, MvPolynomial.eval_eq']
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [MvPolynomial.homogeneousComponent_apply]
      have hsup_sub : (MvPolynomial.homogeneousComponent d p).support ⊆ p.support := by
        intro α hα
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
        split_ifs at hα
        · exact MvPolynomial.mem_support_iff.mpr hα
        · exact (hα rfl).elim
      rw [← MvPolynomial.homogeneousComponent_apply,
        Finset.sum_subset hsup_sub (fun α _ hnot => by
          rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul])]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.coeff_homogeneousComponent]
      have hdeg_eq : (Finsupp.degree α = d) ↔ (d = α.sum fun _ k => k) := by
        change (α.sum fun _ k => k) = d ↔ _; exact eq_comm
      by_cases hαd : Finsupp.degree α = d
      · rw [ite_eq_left hαd, ite_eq_left (hdeg_eq.mp hαd), mul_one]
      · rw [ite_eq_right hαd, ite_eq_right (mt hdeg_eq.mpr hαd), mul_zero, zero_mul]
    have hqn_deg : d ≤ qn.natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      rw [hqn_coeff_d]; exact htne
    have hqn_eq : qn = MvPolynomial.affineHilbertPolynomial (Low48BentCycle.diagonalIdeal B (ext5 C) tG) := by
      apply MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0)
      intro n hn
      have hnt_ge : ∀ i : Fin 5, N0 ≤ (n • tG) i := fun i => by
        change N0 ≤ n * t i
        have := ht1 i; nlinarith
      have hnt_eval : p.eval (fun i => ((n * t i : ℕ) : ℚ)) = p.eval (fun i => (((n • tG) i : ℕ) : ℚ)) := rfl
      rw [hqn_eval n, hnt_eval, hN0 (n • tG) hnt_ge]
      exact congrArg (Nat.cast (R := ℚ)) (Low48BentCycle.diagonal_hilbert B h0B (ext5 C) tG n)
    -- Yet `(affineHilbertPolynomial (diagonalIdeal B (ext5 C) tG)).natDegree ≤ 1`!
    have hdiag_dim : (MvPolynomial.affineHilbertPolynomial (Low48BentCycle.diagonalIdeal B (ext5 C) tG)).natDegree ≤ 1 := by
      have hle_ext : (MvPolynomial.affineHilbertPolynomial (Low48BentCycle.diagonalIdeal B (ext5 C) tG)).natDegree ≤
          (MvPolynomial.affineHilbertPolynomial (ext5 C)).natDegree := by
        let φ := MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B tG)
        let ψ : (MvPolynomial (Low48BentCycle.diagonalExponents B tG) GeoField ⧸
            Low48BentCycle.diagonalIdeal B (ext5 C) tG) →ₐ[GeoField] (K1_13_6_2.GeoJets5 ⧸ ext5 C) :=
          Ideal.quotientMapₐ (ext5 C) φ le_rfl
        have hψ_inj : Function.Injective ψ := Ideal.quotientMap_injective' (H := le_rfl) le_rfl
        exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective ψ hψ_inj
      exact hle_ext.trans (K1_13_6_2_4_2.hilbert_degree_le hdim)
    rw [hqn_eq] at hqn_deg
    omega
  -- Now `p.totalDegree ≤ 1`, so `p.eval t = p.coeff 0 + ∑ i : Fin 5, p.coeff (single i 1) * t i`!
  have hlin : ∀ t : Fin 5 → ℚ, p.eval t = p.coeff 0 + ∑ i : Fin 5, p.coeff (Finsupp.single i 1) * t i := by
    intro t
    rw [MvPolynomial.eval_eq']
    let Slin : Finset (Fin 5 →₀ ℕ) := insert 0 (Finset.univ.image fun i : Fin 5 => Finsupp.single i 1)
    have hsub : p.support ⊆ Slin := by
      intro α hα
      have hle : α.sum (fun _ k => k) ≤ 1 := (MvPolynomial.le_totalDegree hα).trans hdeg_p
      by_cases h0 : α = 0
      · subst h0; exact Finset.mem_insert_self _ _
      · have hex : ∃ i : Fin 5, α i ≠ 0 := by
          by_contra! hall; exact h0 (Finsupp.ext hall)
        obtain ⟨i, hi⟩ := hex
        have hsum_eq : ∑ j : Fin 5, α j ≤ 1 := by
          rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
        have hsingle : α = Finsupp.single i 1 := by
          ext j
          by_cases hij : j = i
          · subst hij
            have hle1 : α j ≤ ∑ k : Fin 5, α k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            simp; omega
          · have h2 : α i + α j ≤ ∑ k : Fin 5, α k := by
              have hpair := Finset.sum_le_sum_of_subset (f := fun k => α k) (Finset.subset_univ {i, j})
              rw [Finset.sum_pair (Ne.symm hij)] at hpair; exact hpair
            simp [Ne.symm hij]; omega
        rw [hsingle]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [Finset.sum_subset hsub (fun α _ hnot => by rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul])]
    have h0not : (0 : Fin 5 →₀ ℕ) ∉ Finset.univ.image (fun i : Fin 5 => Finsupp.single i 1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have := congrArg (fun s : Fin 5 →₀ ℕ => s i) hi
      simp at this
    rw [Finset.sum_insert h0not]
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    congr 1
    rw [Finset.sum_image (fun i _ j _ heq => by
      by_contra hne
      have := congrArg (fun s : Fin 5 →₀ ℕ => s i) heq
      simp [hne] at this)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (fun h => (h (Finset.mem_univ i)).elim)]
    simp
  -- Identify `curveDeg4 C Dv = p.coeff (Finsupp.single 0 1) / 2`!
  have hcur_eq : curveDeg4 C Dv = p.coeff (Finsupp.single 0 1) / 2 := by
    have hm0 := Low48BentCycle.mixedDegree_eq B (ext5 C) {0} ⟨N0, hN0⟩ hdiag
    have hsq : K1_13_6_2_4_1.squarefree ({0} : Finset (Fin 5)) = Finsupp.single 0 1 := by
      ext j; fin_cases j <;> simp [K1_13_6_2_4_1.squarefree, K1_13_6_2_4_1.unitGrade]
    rw [hsq, Finset.card_singleton, pow_one] at hm0
    have himg : ({0} : Finset (Fin 4)).image Fin.castSucc = ({0} : Finset (Fin 5)) := by decide
    change Low48BentCycle.mixedDegree B (ext5 C) (({0} : Finset (Fin 4)).image Fin.castSucc) = _
    rw [himg, hm0]
  -- Choose `r` bounding `totalDegree (b j)` for all `j : Fin m`.
  let r : ℕ := Finset.univ.sup (fun j : Fin m => (b j).totalDegree)
  let N1 : ℕ := max (max N0 r) 1
  -- For any `N ≥ max N0 1`, exhibit `m * (2 * N + 1)` `GeoField`-linearly independent elements in `diagonalExponents B t`.
  have hbound : ∀ N : ℕ, max N0 1 ≤ N →
      ((m * (2 * N + 1) : ℕ) : ℚ) ≤
        p.coeff 0 + p.coeff (Finsupp.single 0 1) * (N : ℚ) +
        (∑ i ∈ (Finset.univ.erase (0 : Fin 5)), p.coeff (Finsupp.single i 1) * (N1 : ℚ)) := by
    intro N hN
    let t : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm (fun i => if i = 0 then N else N1)
    have ht_apply : ∀ i : Fin 5, t i = if i = 0 then N else N1 := fun i => rfl
    have ht_ge : ∀ i : Fin 5, N0 ≤ t i := fun i => by
      rw [ht_apply]; split_ifs <;> omega
    have hfin_eq : (Module.finrank GeoField
        ((MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B t)).map
          (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) : ℚ) =
        p.coeff 0 + p.coeff (Finsupp.single 0 1) * (N : ℚ) +
        (∑ i ∈ (Finset.univ.erase (0 : Fin 5)), p.coeff (Finsupp.single i 1) * (N1 : ℚ)) := by
      have h1 := Low48BentCycle.diagonal_hilbert B h0B (ext5 C) t 1
      rw [one_smul] at h1
      have haff := K1_13_6_2_4_1_2.quotient_image_finrank
        (MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B t) GeoField 1)
        (Low48BentCycle.diagonalIdeal B (ext5 C) t) (ext5 C)
        (MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B t))
        le_rfl (fun _ _ h => h)
      have hzero_diag : (0 : (Fin 5 →₀ ℕ)) ∈ Low48BentCycle.diagonalExponents B t :=
        ⟨fun _ _ => 0, fun i _ => h0B i, by simp⟩
      have himg := K1_13_6_2_4_1_2.affine_image (Low48BentCycle.diagonalExponents B t) hzero_diag 1
      have himg' : (MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B t) GeoField 1).map
          (MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B t)).toLinearMap =
          MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B t) := by
        simpa only [one_smul] using himg
      have hq : K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot B)
          (Low48BentCycle.gradedIdeal B (ext5 C)) t =
          Module.finrank GeoField
            ((MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B t)).map
              (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) := by
        rw [h1]
        change Module.finrank GeoField
            ((MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B t) GeoField 1).map
              (Ideal.Quotient.mkₐ GeoField (Low48BentCycle.diagonalIdeal B (ext5 C) t)).toLinearMap) = _
        rw [haff, himg']
      have hN0t : MvPolynomial.eval (fun j => (t j : ℚ)) p =
          (K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot B) (Low48BentCycle.gradedIdeal B (ext5 C)) t : ℚ) :=
        hN0 t ht_ge
      rw [← hq, ← hN0t, hlin]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))]
      have ht0 : (t 0 : ℚ) = (N : ℚ) := by simp [ht_apply]
      rw [ht0, ← add_assoc]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => by
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        simp [ht_apply, hi0])
    rw [← hfin_eq]
    norm_cast
    -- Define the `m * (2 * N + 1)` elements `f(j, k) := X v ^ k * b j` in `Poly4`.
    let ι := Fin m × Fin (2 * N + 1)
    let f4 : ι → Poly4 := fun x => MvPolynomial.X v ^ (x.2 : ℕ) * b x.1
    -- Step A: Every `toGeo5 (f4 x)` lies in `restrictSupport GeoField (diagonalExponents B t)`.
    have hsupp : ∀ x : ι, toGeo5 (f4 x) ∈
        MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B t) := by
      intro ⟨j, k⟩
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro s hs
      have hmul_cap : HasCap4 (f4 (j, k)) (addClass4 (scaleClass4 (2 * N) Dv) (scaleClass4 r unitClass4)) := by
        refine hasCap4_mul ?_ ?_
        · have hpow : HasCap4 (MvPolynomial.X v ^ (k : ℕ)) (scaleClass4 (k : ℕ) Dv) := hasCap4_pow hX k
          have hk_le : (k : ℕ) ≤ 2 * N := Nat.lt_succ_iff.mp k.2
          exact hasCap4_mono
            (leClass4_mk (Nat.mul_le_mul_right _ hk_le) (Nat.mul_le_mul_right _ hk_le)
              (Nat.mul_le_mul_right _ hk_le) (Nat.mul_le_mul_right _ hk_le) (Nat.mul_le_mul_right _ hk_le)) hpow
        · intro u hu
          have htd : u.sum (fun _ e => e) ≤ r :=
            (MvPolynomial.le_totalDegree hu).trans (Finset.le_sup (f := fun i => (b i).totalDegree) (Finset.mem_univ j))
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at htd
          simp only [Support4Cap, Set.mem_ofPred_eq, scaleClass4, scaleCap4, unitClass4, unitCap4, mul_one]
          omega
      -- Transfer `s ∈ (toGeo5 (f4 (j, k))).support` back to `s = emb45Exp u` with `u ∈ (f4 (j, k)).support`!
      have hto : toGeo5 (f4 (j, k)) = MvPolynomial.rename Fin.castSucc
          (MvPolynomial.map (algebraMap BaseField GeoField) (f4 (j, k))) := by
        unfold toGeo5
        induction (f4 (j, k)) using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp
      rw [hto, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
      have hu4 : u ∈ (f4 (j, k)).support := MvPolynomial.support_map_subset _ _ hu
      have hu_mem : emb45Exp u ∈ Support4Cap5 (addClass4 (scaleClass4 (2 * N) Dv) (scaleClass4 r unitClass4)) := by
        rw [support4Cap5_eq_image]
        exact ⟨u, hmul_cap u hu4, rfl⟩
      rw [← support4Cap5_add (chamber4_scale hDv_ch (2 * N)) (chamber4_scale chamber4_unit r)] at hu_mem
      obtain ⟨s0, hs0, s1, hs1, hseq⟩ := Set.mem_add.mp hu_mem
      have hs0' : s0 ∈ N • B 0 := by
        have hB0 : B 0 = Support4Cap5 (scaleClass4 2 Dv) := family4_castSucc cs 0
        rw [hB0, support4Cap5_nsmul (c := scaleClass4 2 Dv) (chamber4_scale hDv_ch 2)]
        have hsc : scaleClass4 N (scaleClass4 2 Dv) = scaleClass4 (2 * N) Dv := by
          simp only [scaleClass4, scaleCap4]; ext <;> ring
        simpa [hsc] using hs0
      have hs1' : s1 ∈ N1 • B 1 := by
        have hB1 : B 1 = Support4Cap5 (scaleClass4 2 unitClass4) := family4_castSucc cs 1
        rw [hB1, support4Cap5_nsmul (c := scaleClass4 2 unitClass4) (chamber4_scale chamber4_unit 2)]
        have hle : leClass4 (scaleClass4 r unitClass4) (scaleClass4 N1 (scaleClass4 2 unitClass4)) := by
          simp only [leClass4, leCap4, scaleClass4, scaleCap4, unitClass4, unitCap4]
          refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
        exact support4Cap5_mono hle hs1
      -- Assemble `s = s0 + s1 + 0 + 0 + 0 ∈ diagonalExponents B t`!
      have ht_sum : emb45Exp u = s0 + s1 := hseq.symm
      change emb45Exp u ∈ Low48BentCycle.diagonalExponents B t
      rw [ht_sum]
      -- `diagonalExponents B t = ∑ i : Fin 5, t i • B i`
      have h0_smul : ∀ i : Fin 5, (0 : (Fin 5 →₀ ℕ)) ∈ t i • B i := fun i => by
        induction (t i) with
        | zero => simp
        | succ q ih => rw [succ_nsmul]; simpa using Set.add_mem_add ih (h0B i)
      -- Use `Low48BentCycle.diagonalExponents`: membership in `∑ i, t i • B i`
      -- Recall `diagonalExponents B t = { ∑ i, ∑ a : Fin (t i), f i a | ∀ i a, f i a ∈ B i }`
      have hmem_nsmul : ∀ (q : ℕ) (S : Set (Fin 5 →₀ ℕ)) (w : (Fin 5 →₀ ℕ)),
          w ∈ q • S → ∃ g : Fin q → (Fin 5 →₀ ℕ), (∀ a, g a ∈ S) ∧ ∑ a : Fin q, g a = w := by
        intro q S
        induction q with
        | zero =>
          intro w hw; simp at hw; exact ⟨Fin.elim0, fun a => a.elim0, by simp [hw]⟩
        | succ q ih =>
          intro w hw
          rw [succ_nsmul] at hw
          obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Set.mem_add.mp hw
          obtain ⟨g, hg, hsum⟩ := ih w1 hw1
          refine ⟨Fin.snoc g w2, fun a => Fin.lastCases (by simpa [Fin.snoc_last] using hw2)
            (fun j => by simpa [Fin.snoc_castSucc] using hg j) a, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last, hsum]
      obtain ⟨g0, hg0, hsum0⟩ := hmem_nsmul N (B 0) s0 hs0'
      obtain ⟨g1, hg1, hsum1⟩ := hmem_nsmul N1 (B 1) s1 hs1'
      refine ⟨fun i =>
          if h0 : i = 0 then (fun a => g0 (a.cast (by simp [t, h0])))
          else if h1 : i = 1 then (fun a => g1 (a.cast (by simp [t, h1])))
          else fun _ => 0, ?_, ?_⟩
      · intro i a
        dsimp only
        by_cases h0 : i = 0
        · rw [dite_eq_left h0]; subst h0; exact hg0 _
        · rw [dite_eq_right h0]
          by_cases h1 : i = 1
          · rw [dite_eq_left h1]; subst h1; exact hg1 _
          · rw [dite_eq_right h1]; exact h0B i
      · rw [Fin.sum_univ_five]
        have hs0_eq : (∑ a : Fin (t 0), g0 (a.cast (by simp [t]))) = s0 := by
          have : t 0 = N := by simp [t]
          rw [← hsum0]
          exact Finset.sum_bij (fun a _ => a.cast this) (fun _ _ => Finset.mem_univ _)
            (fun a1 _ a2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨b.cast this.symm, Finset.mem_univ _, by ext; simp⟩) (fun _ _ => rfl)
        have hs1_eq : (∑ a : Fin (t 1), g1 (a.cast (by simp [t]))) = s1 := by
          have : t 1 = N1 := by simp [t]
          rw [← hsum1]
          exact Finset.sum_bij (fun a _ => a.cast this) (fun _ _ => Finset.mem_univ _)
            (fun a1 _ a2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨b.cast this.symm, Finset.mem_univ _, by ext; simp⟩) (fun _ _ => rfl)
        simp [hs0_eq, hs1_eq]
    -- Step B: `BaseField`-linear independence of `mk C (f4 x)` in `Poly4 ⧸ C`.
    have hli4 : LinearIndependent BaseField (fun x : ι => Ideal.Quotient.mk C (f4 x)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmemC : (∑ x : ι, MvPolynomial.C (g x) * f4 x) ∈ C := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hg]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← MvPolynomial.smul_eq_C_mul]
        exact Submodule.Quotient.mk_smul C (g x) (f4 x)
      let c : Fin m → Polynomial BaseField :=
        fun j => ∑ k : Fin (2 * N + 1), Polynomial.monomial (k : ℕ) (g (j, k))
      have hsum_eq : ∑ j : Fin m, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X v) (c j) * b j =
          ∑ x : ι, MvPolynomial.C (g x) * f4 x := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [c]
        rw [← Polynomial.coe_eval₂RingHom, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, mul_assoc]
      have hc0 := hli c (hsum_eq.symm ▸ hmemC)
      intro ⟨j, k⟩
      have hck := congrArg (fun q : Polynomial BaseField => q.coeff (k : ℕ)) (hc0 j)
      rw [Polynomial.coeff_zero] at hck
      dsimp only [c] at hck
      rw [← Polynomial.lcoeff_apply, map_sum] at hck
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply] at hck
      rw [Finset.sum_eq_single k (fun l _ hlk => ite_eq_right (fun h => hlk (Fin.ext h)))
        (fun h => (h (Finset.mem_univ k)).elim), ite_eq_left rfl] at hck
      exact hck
    -- Step C: Base change `BaseField → GeoField` preserves linear independence into `GeoJets5 ⧸ ext5 C`!
    have hli5 : LinearIndependent GeoField (fun x : ι => Ideal.Quotient.mk (ext5 C) (toGeo5 (f4 x))) := by
      -- For any `BaseField`-linear functional `φ : GeoField →ₗ[BaseField] BaseField`,
      -- coefficient-wise application sends `C.map (MvPolynomial.map ι)` into `C`.
      let ιBG := algebraMap BaseField GeoField
      let coord (φ : GeoField →ₗ[BaseField] BaseField) (q : MvPolynomial (Fin 4) GeoField) : Poly4 :=
        ∑ u ∈ q.support, MvPolynomial.monomial u (φ (q.coeff u))
      have hcoord_coeff : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (q : MvPolynomial (Fin 4) GeoField)
          (u : Fin 4 →₀ ℕ), (coord φ q).coeff u = φ (q.coeff u) := by
        intro φ q u
        dsimp only [coord]
        rw [MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq']
        by_cases hu : u ∈ q.support
        · rw [ite_eq_left hu]
        · rw [ite_eq_right hu, MvPolynomial.notMem_support_iff.mp hu, map_zero]
      have hcoord_add : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (q1 q2 : MvPolynomial (Fin 4) GeoField),
          coord φ (q1 + q2) = coord φ q1 + coord φ q2 := by
        intro φ q1 q2; ext u
        simp [hcoord_coeff]
      have hcoord_zero : ∀ (φ : GeoField →ₗ[BaseField] BaseField), coord φ 0 = 0 := by
        intro φ; ext u; rw [hcoord_coeff]; simp
      have hcoord_mul_map : ∀ (φ : GeoField →ₗ[BaseField] BaseField)
          (q : MvPolynomial (Fin 4) GeoField) (a : Poly4),
          coord φ (q * MvPolynomial.map ιBG a) = coord φ q * a := by
        intro φ q a; ext u
        rw [hcoord_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [MvPolynomial.coeff_map, mul_comm (q.coeff xy.1), ← Algebra.smul_def, map_smul,
          smul_eq_mul, mul_comm, hcoord_coeff]
      have hcoord_monomial_mul : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (k : Fin 4 →₀ ℕ) (c : GeoField)
          (a : MvPolynomial (Fin 4) GeoField),
          coord φ (MvPolynomial.monomial k c * a) =
            MvPolynomial.monomial k (1 : BaseField) * coord (φ.comp (LinearMap.mulLeft BaseField c)) a := by
        intro φ k c a; ext u
        rw [hcoord_coeff, MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul', one_mul]
        by_cases hku : k ≤ u
        · rw [ite_eq_left hku, ite_eq_left hku, hcoord_coeff]; rfl
        · rw [ite_eq_right hku, ite_eq_right hku, map_zero]
      let coordHom (φ : GeoField →ₗ[BaseField] BaseField) : MvPolynomial (Fin 4) GeoField →+ Poly4 :=
        { toFun := coord φ
          map_zero' := hcoord_zero φ
          map_add' := hcoord_add φ }
      have hcoord_mem : ∀ q : MvPolynomial (Fin 4) GeoField,
          q ∈ C.map (MvPolynomial.map ιBG) → ∀ φ : GeoField →ₗ[BaseField] BaseField, coord φ q ∈ C := by
        let J : Ideal (MvPolynomial (Fin 4) GeoField) :=
          { carrier := {q | ∀ φ : GeoField →ₗ[BaseField] BaseField, coord φ q ∈ C}
            zero_mem' := fun φ => by rw [hcoord_zero]; exact Ideal.zero_mem C
            add_mem' := fun hx hy φ => by rw [hcoord_add]; exact Ideal.add_mem C (hx φ) (hy φ)
            smul_mem' := fun r a ha φ => by
              change coordHom φ (r * a) ∈ C
              have hmul : r * a = ∑ k ∈ r.support, MvPolynomial.monomial k (r.coeff k) * a := by
                rw [← Finset.sum_mul, r.support_sum_monomial_coeff]
              rw [hmul, map_sum]
              refine Ideal.sum_mem C fun k _ => ?_
              change coord φ (MvPolynomial.monomial k (r.coeff k) * a) ∈ C
              rw [hcoord_monomial_mul]
              exact Ideal.mul_mem_left C _ (ha _) }
        have hle : C.map (MvPolynomial.map ιBG) ≤ J := by
          rw [Ideal.map_le_iff_le_comap]
          intro a ha φ
          change coord φ (MvPolynomial.map ιBG a) ∈ C
          have h1 : MvPolynomial.map ιBG a = 1 * MvPolynomial.map ιBG a := (one_mul _).symm
          rw [h1, hcoord_mul_map]
          exact Ideal.mul_mem_left C _ ha
        exact fun q hq => hle hq
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmem5 : (∑ x : ι, MvPolynomial.C (g x) * toGeo5 (f4 x)) ∈ ext5 C := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hg]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← MvPolynomial.smul_eq_C_mul]
        exact Submodule.Quotient.mk_smul (ext5 C) (g x) (toGeo5 (f4 x))
      have hmem4 : (∑ x : ι, MvPolynomial.C (g x) * MvPolynomial.map ιBG (f4 x)) ∈ C.map (MvPolynomial.map ιBG) := by
        have hp := (mem_ext5_iff C _).mp hmem5
        rw [map_sum] at hp
        convert hp using 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul proj54, proj54_toGeo5]
        congr 1
        symm
        change proj54 (algebraMap GeoField K1_13_6_2.GeoJets5 (g x)) =
          algebraMap GeoField (MvPolynomial (Fin 4) GeoField) (g x)
        exact AlgHom.commutes proj54 (g x)
      let bG := Module.Basis.ofVectorSpace BaseField GeoField
      intro y
      apply bG.repr.injective
      ext α
      rw [map_zero, Finsupp.zero_apply]
      let φ : GeoField →ₗ[BaseField] BaseField := (Finsupp.lapply α).comp bG.repr.toLinearMap
      have hC_φ : (∑ x : ι, MvPolynomial.C (φ (g x)) * f4 x) ∈ C := by
        have h1 : coordHom φ (∑ x : ι, MvPolynomial.C (g x) * MvPolynomial.map ιBG (f4 x)) ∈ C :=
          hcoord_mem _ hmem4 φ
        rw [map_sum] at h1
        convert h1 using 1
        refine Finset.sum_congr rfl fun x _ => ?_
        change MvPolynomial.C (φ (g x)) * f4 x = coord φ (MvPolynomial.C (g x) * MvPolynomial.map ιBG (f4 x))
        rw [hcoord_mul_map]
        congr 1
        ext u
        rw [hcoord_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
        by_cases hu : 0 = u
        · rw [ite_eq_left hu, ite_eq_left hu]
        · rw [ite_eq_right hu, ite_eq_right hu, map_zero]
      have hq0 : ∑ x : ι, (φ (g x)) • Ideal.Quotient.mk C (f4 x) = 0 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem] at hC_φ
        rw [← hC_φ, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← MvPolynomial.smul_eq_C_mul]
        exact (Submodule.Quotient.mk_smul C (φ (g x)) (f4 x)).symm
      exact Fintype.linearIndependent_iff.mp hli4 (fun x => φ (g x)) hq0 y
    -- Step D: Conclude `Fintype.card ι ≤ finrank`!
    let W := (MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B t)).map
      (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap
    have hfinW : Module.Finite GeoField W := by
      have : Module.Finite GeoField (MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B t)) :=
        Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField _)
      exact Module.Finite.map _ _
    let vec : ι → W := fun x =>
      ⟨Ideal.Quotient.mk (ext5 C) (toGeo5 (f4 x)), ⟨toGeo5 (f4 x), hsupp x, rfl⟩⟩
    have hliW : LinearIndependent GeoField vec := by
      have hcomp : (W.subtype ∘ vec) = fun x : ι => Ideal.Quotient.mk (ext5 C) (toGeo5 (f4 x)) := rfl
      exact LinearIndependent.of_comp W.subtype (hcomp.symm ▸ hli5)
    have hcard_le := hliW.fintype_card_le_finrank
    simpa [ι, Fintype.card_prod, Fintype.card_fin] using hcard_le
  -- Pass to `N → ∞` to obtain `(m : ℚ) ≤ curveDeg C Dv`!
  rw [hcur_eq]
  by_contra hlt
  push Not at hlt
  let Kconst : ℚ := p.coeff 0 + ∑ i ∈ (Finset.univ.erase (0 : Fin 5)), p.coeff (Finsupp.single i 1) * (N1 : ℚ)
  have hδ : 0 < (m : ℚ) - p.coeff (Finsupp.single 0 1) / 2 := sub_pos.mpr hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max (N0 : ℚ) 1) (|Kconst| / (2 * ((m : ℚ) - p.coeff (Finsupp.single 0 1) / 2)) + 1))
  have hN_ge : max N0 1 ≤ N := by
    have h1 : (max (N0 : ℚ) 1) < (N : ℚ) := (le_max_left _ _).trans_lt hN
    have hN0 : N0 < N := by exact_mod_cast (le_max_left _ _).trans_lt h1
    have h1' : 1 < N := by exact_mod_cast (le_max_right _ _).trans_lt h1
    omega
  have hN_big : |Kconst| / (2 * ((m : ℚ) - p.coeff (Finsupp.single 0 1) / 2)) < (N : ℚ) := by
    have h2 : |Kconst| / (2 * ((m : ℚ) - p.coeff (Finsupp.single 0 1) / 2)) + 1 < (N : ℚ) :=
      (le_max_right _ _).trans_lt hN
    linarith
  have hmul : |Kconst| < (N : ℚ) * (2 * ((m : ℚ) - p.coeff (Finsupp.single 0 1) / 2)) :=
    (div_lt_iff₀ (by linarith)).mp hN_big
  have hb := hbound N hN_ge
  have hK_le : Kconst ≤ |Kconst| := le_abs_self Kconst
  have hb' : (m : ℚ) * (2 * (N : ℚ) + 1) ≤ p.coeff (Finsupp.single 0 1) * (N : ℚ) + Kconst := by
    have : ((m * (2 * N + 1) : ℕ) : ℚ) = (m : ℚ) * (2 * (N : ℚ) + 1) := by push_cast; ring
    rw [← this]
    linarith [hb]
  have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  nlinarith

/-- Any proper ideal in `MvPolynomial σ BaseField` (`Finite σ`) with `natDegree (affineHilbertPolynomial I) = 0`
has finite-dimensional quotient over `BaseField`. -/
private lemma finite_of_natDegree_hilbert_zero {σ : Type*} [Finite σ] {I : Ideal (MvPolynomial σ BaseField)}
    (hI : I ≠ ⊤) (h0 : (MvPolynomial.affineHilbertPolynomial I).natDegree = 0) :
    Module.Finite BaseField (MvPolynomial σ BaseField ⧸ I) := by
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  obtain ⟨s, g, hg_inj, hg_fin⟩ := exists_finite_inj_algHom_of_fg BaseField (MvPolynomial σ BaseField ⧸ I)
  have hs := MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hg_fin hg_inj
  rw [Nat.card_fin] at hs
  have hs0 : s = 0 := by omega
  subst hs0
  let _ : Algebra (MvPolynomial (Fin 0) BaseField) (MvPolynomial σ BaseField ⧸ I) := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin 0) BaseField) (MvPolynomial σ BaseField ⧸ I) := hg_fin
  have : IsScalarTower BaseField (MvPolynomial (Fin 0) BaseField) (MvPolynomial σ BaseField ⧸ I) :=
    IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have hfin0 : Module.Finite BaseField (MvPolynomial (Fin 0) BaseField) :=
    Module.Finite.equiv (MvPolynomial.isEmptyAlgEquiv BaseField (Fin 0)).toLinearEquiv.symm
  exact Module.Finite.trans (MvPolynomial (Fin 0) BaseField) (MvPolynomial σ BaseField ⧸ I)

private def mkQuotAlgHom {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) [Algebra (R ⧸ I) S] : R →+* S :=
  (algebraMap (R ⧸ I) S).comp (Ideal.Quotient.mk I)

private lemma mkQuotAlgHom_apply {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) [Algebra (R ⧸ I) S] (u : R) :
    mkQuotAlgHom (S := S) I u = algebraMap (R ⧸ I) S (Ideal.Quotient.mk I u) := rfl

private lemma ringKrullDim_localization_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] :
    ringKrullDim S ≤ ringKrullDim R := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
  intro a b hab
  have hlt : a.asIdeal < b.asIdeal := hab
  refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne ?_
  have hcomap : Ideal.comap (algebraMap R S) a.asIdeal = Ideal.comap (algebraMap R S) b.asIdeal :=
    congrArg PrimeSpectrum.asIdeal heq
  refine le_antisymm hlt.le fun x hx => ?_
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective M x
  dsimp only at hx ⊢
  have hr : r ∈ Ideal.comap (algebraMap R S) b.asIdeal := by
    change algebraMap R S r ∈ b.asIdeal
    rw [← IsLocalization.mk'_spec' S r s]
    exact b.asIdeal.mul_mem_left _ hx
  rw [← hcomap] at hr
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  exact a.asIdeal.mul_mem_right _ hr

private lemma away_map_comp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g : R) (r : R) :
    IsLocalization.Away.map (Localization.Away g) (Localization.Away (φ g)) φ g
      (algebraMap R (Localization.Away g) r) =
      algebraMap S (Localization.Away (φ g)) (φ r) := by
  have hsub : Submonoid.powers g ≤ Submonoid.comap φ (Submonoid.powers (φ g)) := by
    rintro _ ⟨k, rfl⟩; exact ⟨k, (map_pow φ g k).symm⟩
  exact IsLocalization.map_eq hsub r

private lemma away_map_injective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ) (g : R) :
    Function.Injective (IsLocalization.Away.map (Localization.Away g) (Localization.Away (φ g)) φ g) := by
  let Rg := Localization.Away g
  let Sg := Localization.Away (φ g)
  let φg : Rg →+* Sg := IsLocalization.Away.map Rg Sg φ g
  intro x y hxy
  obtain ⟨⟨a1, s1⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) x
  obtain ⟨⟨a2, s2⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) y
  dsimp only at hxy ⊢
  have hmul : φg (algebraMap R Rg (a1 * s2.1)) = φg (algebraMap R Rg (a2 * s1.1)) := by
    calc φg (algebraMap R Rg (a1 * s2.1))
        = φg (algebraMap R Rg s1.1 * IsLocalization.mk' Rg a1 s1 * algebraMap R Rg s2.1) := by
            rw [IsLocalization.mk'_spec', ← map_mul]
      _ = φg (algebraMap R Rg s1.1) * φg (IsLocalization.mk' Rg a1 s1) * φg (algebraMap R Rg s2.1) := by
            rw [map_mul, map_mul]
      _ = φg (algebraMap R Rg s2.1) * φg (IsLocalization.mk' Rg a2 s2) * φg (algebraMap R Rg s1.1) := by
            rw [hxy]; ring
      _ = φg (algebraMap R Rg s2.1 * IsLocalization.mk' Rg a2 s2 * algebraMap R Rg s1.1) := by
            rw [map_mul, map_mul]
      _ = φg (algebraMap R Rg (a2 * s1.1)) := by
            rw [IsLocalization.mk'_spec', ← map_mul]
  rw [away_map_comp, away_map_comp, IsLocalization.eq_iff_exists (Submonoid.powers (φ g))] at hmul
  obtain ⟨⟨_, n, rfl⟩, hc⟩ := hmul
  have hprod : φ (g ^ n * (a1 * s2.1)) = φ (g ^ n * (a2 * s1.1)) := by
    simpa only [map_mul, map_pow] using hc
  rw [IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (Submonoid.powers g)]
  exact ⟨⟨g ^ n, n, rfl⟩, by simpa only [mul_comm, mul_left_comm, mul_assoc] using hφ hprod⟩

private lemma exists_prime_over_quot_gen {A B F : Type*} [CommRing A] [CommRing B] [Field F]
    (f : A →+* B) (S : Ideal B) (x : B)
    (hgen : ∀ b : B, ∃ q : Polynomial A, Polynomial.eval₂ f x q = b)
    (P : Polynomial A) (hP0 : Polynomial.eval₂ f x P ∈ S)
    (ev : A →+* F) (hker : S.comap f ≤ RingHom.ker ev) (hlc : ev P.leadingCoeff ≠ 0) :
    ∃ C : Ideal B, C.IsPrime ∧ S ≤ C ∧ C.comap f = RingHom.ker ev := by
  let R := A ⧸ S.comap f
  let T := B ⧸ S
  let φ : R →+* T := Ideal.quotientMap S f le_rfl
  have hφ : Function.Injective φ := Ideal.quotientMap_injective' le_rfl
  let xT : T := Ideal.Quotient.mk S x
  let evR : R →+* F := Ideal.Quotient.lift (S.comap f) ev (fun _ ha => RingHom.mem_ker.mp (hker ha))
  let p : Ideal R := RingHom.ker evR
  have hp : p.IsPrime := RingHom.ker_isPrime evR
  let PR : Polynomial R := P.map (Ideal.Quotient.mk (S.comap f))
  let g : R := Ideal.Quotient.mk (S.comap f) P.leadingCoeff
  have hg_not_p : g ∉ p := fun h => hlc (RingHom.mem_ker.mp h)
  have hg_ne : g ≠ 0 := fun h0 => hg_not_p (h0 ▸ Ideal.zero_mem p)
  have hPR_lc : PR.leadingCoeff = g := by
    have hcd : PR.coeff P.natDegree = g := by rw [Polynomial.coeff_map]; rfl
    have hcgt : ∀ n, P.natDegree < n → PR.coeff n = 0 := fun n hn => by
      rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt hn, map_zero]
    have hdeg : PR.natDegree = P.natDegree :=
      le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcgt)
        (Polynomial.le_natDegree_of_ne_zero (hcd ▸ hg_ne))
    rw [Polynomial.leadingCoeff, hdeg, hcd]
  have hPR0 : Polynomial.eval₂ φ xT PR = 0 := by
    have hev : ∀ q : Polynomial A,
        Polynomial.eval₂ φ xT (q.map (Ideal.Quotient.mk (S.comap f))) =
          Ideal.Quotient.mk S (Polynomial.eval₂ f x q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.map_add, Polynomial.eval₂_add, Polynomial.eval₂_add, map_add, ha, hb]
      | monomial n c =>
        rw [Polynomial.map_monomial, Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, map_mul, map_pow]; rfl
    rw [hev P, Ideal.Quotient.eq_zero_iff_mem.mpr hP0]
  have hgenT : ∀ t : T, ∃ q : Polynomial R, Polynomial.eval₂ φ xT q = t := by
    intro t
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨q, rfl⟩ := hgen b
    refine ⟨q.map (Ideal.Quotient.mk (S.comap f)), ?_⟩
    induction q using Polynomial.induction_on' with
    | add a1 a2 h1 h2 => rw [Polynomial.map_add, Polynomial.eval₂_add, Polynomial.eval₂_add, map_add, h1, h2]
    | monomial n c =>
      rw [Polynomial.map_monomial, Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, map_mul, map_pow]; rfl
  let Rg := Localization.Away g
  let Tg := Localization.Away (φ g)
  let φg : Rg →+* Tg := IsLocalization.Away.map Rg Tg φ g
  let _ : Algebra Rg Tg := φg.toAlgebra
  have hφg_inj : Function.Injective (algebraMap Rg Tg) := away_map_injective φ hφ g
  have hInt : Algebra.IsIntegral Rg Tg := by
    have hx_int : IsIntegral Rg (algebraMap T Tg xT) := by
      have hg_u : IsUnit (algebraMap R Rg g) := IsLocalization.Away.algebraMap_isUnit (S := Rg) g
      let u : Rgˣ := hg_u.unit
      let qRg : Polynomial Rg := Polynomial.C (u⁻¹ : Rgˣ).1 * PR.map (algebraMap R Rg)
      have hq_monic : qRg.Monic := by
        by_cases hsub : Subsingleton Rg
        · exact Subsingleton.elim _ _
        · have : Nontrivial Rg := not_subsingleton_iff_nontrivial.mp hsub
          have hcd : qRg.coeff PR.natDegree = 1 := by
            rw [show qRg = Polynomial.C (u⁻¹ : Rgˣ).1 * PR.map (algebraMap R Rg) from rfl,
              Polynomial.coeff_C_mul, Polynomial.coeff_map, ← Polynomial.leadingCoeff, hPR_lc]
            exact u.inv_val
          have hcgt : ∀ n, PR.natDegree < n → qRg.coeff n = 0 := fun n hn => by
            rw [show qRg = Polynomial.C (u⁻¹ : Rgˣ).1 * PR.map (algebraMap R Rg) from rfl,
              Polynomial.coeff_C_mul, Polynomial.coeff_map,
              Polynomial.coeff_eq_zero_of_natDegree_lt hn, map_zero, mul_zero]
          have hdeg : qRg.natDegree = PR.natDegree :=
            le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcgt)
              (Polynomial.le_natDegree_of_ne_zero (hcd ▸ one_ne_zero))
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcd]
      have hq_ev : Polynomial.aeval (algebraMap T Tg xT) qRg = 0 := by
        rw [show qRg = Polynomial.C (u⁻¹ : Rgˣ).1 * PR.map (algebraMap R Rg) from rfl, map_mul, Polynomial.aeval_C]
        have hev : ∀ q : Polynomial R,
            Polynomial.aeval (algebraMap T Tg xT) (q.map (algebraMap R Rg)) =
              algebraMap T Tg (Polynomial.eval₂ φ xT q) := by
          intro q
          induction q using Polynomial.induction_on' with
          | add a b ha hb => rw [Polynomial.map_add, map_add, Polynomial.eval₂_add, map_add, ha, hb]
          | monomial n c =>
            rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.eval₂_monomial, map_mul, map_pow]
            congr 1; exact away_map_comp φ g c
        rw [hev PR, hPR0, map_zero, mul_zero]
      exact ⟨qRg, hq_monic, hq_ev⟩
    have hT_int : ∀ t : T, IsIntegral Rg (algebraMap T Tg t) := by
      intro t
      obtain ⟨q, rfl⟩ := hgenT t
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [Polynomial.eval₂_add, map_add]; exact ha.add hb
      | monomial n c =>
        rw [Polynomial.eval₂_monomial, map_mul, map_pow, ← away_map_comp φ g c]
        exact isIntegral_algebraMap.mul (hx_int.pow n)
    refine ⟨fun y => ?_⟩
    refine Localization.induction_on y fun ⟨a, ⟨s, n, hs⟩⟩ => ?_
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
    refine (hT_int a).mul ?_
    have hs_eq : φ g ^ n = s := hs
    have hinv : IsLocalization.mk' Tg (1 : T) (⟨s, ⟨n, hs⟩⟩ : Submonoid.powers (φ g)) =
        algebraMap Rg Tg (IsLocalization.mk' Rg (1 : R) (⟨g ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers g)) := by
      symm
      rw [IsLocalization.eq_mk'_iff_mul_eq]
      have hspec := congrArg φg (IsLocalization.mk'_spec' Rg (1 : R) (⟨g ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers g))
      rw [map_mul, map_one, map_one, away_map_comp, map_pow, hs_eq] at hspec
      rw [map_one]
      exact (mul_comm _ _).trans hspec
    rw [hinv]; exact isIntegral_algebraMap
  have hdisj : Disjoint (Submonoid.powers g : Set R) (p : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    exact hg_not_p (hp.mem_of_pow_mem n hmem)
  let pRg : Ideal Rg := Ideal.map (algebraMap R Rg) p
  have hpRg_prime : pRg.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) Rg p hp hdisj
  obtain ⟨qTg, _, hqTg_prime, hqTg_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := Rg) (S := Tg) pRg (⊥ : Ideal Tg)
      (by
        rw [Ideal.under_def]
        exact (Ideal.comap_bot_of_injective (algebraMap Rg Tg) hφg_inj).le.trans bot_le)
  let qT : Ideal T := qTg.comap (algebraMap T Tg)
  have hqT_comap : qT.comap φ = p := by
    ext r
    change algebraMap T Tg (φ r) ∈ qTg ↔ r ∈ p
    rw [← away_map_comp φ g r]
    have hiff : φg (algebraMap R Rg r) ∈ qTg ↔ algebraMap R Rg r ∈ pRg := by
      rw [← hqTg_over]; rfl
    rw [hiff]
    change r ∈ pRg.under R ↔ r ∈ p
    rw [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) Rg hp hdisj]
  let C : Ideal B := qT.comap (Ideal.Quotient.mk S)
  refine ⟨C, Ideal.comap_isPrime _ _, ?_, ?_⟩
  · intro b hb
    change Ideal.Quotient.mk S b ∈ qT
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]; exact Ideal.zero_mem qT
  · ext a
    change Ideal.Quotient.mk S (f a) ∈ qT ↔ ev a = 0
    have h1 : Ideal.Quotient.mk S (f a) = φ (Ideal.Quotient.mk (S.comap f) a) := rfl
    rw [h1]
    have h2 : φ (Ideal.Quotient.mk (S.comap f) a) ∈ qT ↔ Ideal.Quotient.mk (S.comap f) a ∈ p := by
      rw [← hqT_comap]; rfl
    rw [h2]
    rfl

/-- Helper: given a 2D prime `S` in `Poly4` with `z` free (`∀ g ≠ 0, g(z) ∉ S`) and an irreducible
`R0 ∈ S` depending only on `(Y, z)` (`0 < R0.degreeOf 0`), there exists a 1D prime `C` which is a
minimal prime of `S ⊔ ⟨X i - C e0⟩` (`i ∈ {1, 2}`, `X i - C e0 ∉ S`) with `C ∩ K_X[Y, z] = ⟨R0⟩`. -/
private lemma exists_curve_preserving_algY {S : Ideal Poly4} (hP : S.IsPrime)
    (hdim : DimLE4 S 2) (hnd1 : ¬ DimLE4 S 1)
    (hdomZ : ∀ g : Polynomial BaseField, g ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) g ∉ S)
    {R0 : Poly4} (hR0_irr : Irreducible R0) (hR0_mem : R0 ∈ S)
    (hR0_1 : R0.degreeOf 1 = 0) (hR0_2 : R0.degreeOf 2 = 0) :
    ∃ (i : Fin 4) (hi : i = 1 ∨ i = 2) (e0 : BaseField) (C : Ideal Poly4),
      MvPolynomial.X i - MvPolynomial.C e0 ∉ S ∧
      (S ⊔ Ideal.span {MvPolynomial.X i - MvPolynomial.C e0}).IsMinimalPrime C ∧
      DimLE4 C 1 ∧
      (∀ f : Poly4, f.degreeOf 1 = 0 → f.degreeOf 2 = 0 → f ∈ C → R0 ∣ f) := by
  classical
  -- Show `X 1` or `X 2` is transcendental over `K_X[Y, z] / ⟨R0⟩` inside `Poly4 ⧸ S`!
  -- First, `S ∩ K_X[Y, z] = ⟨R0⟩` (since `R0` is irreducible and `K_X[Y, z]` has dimension 2 while `dim(K_X[Y,z]/⟨R0⟩) = 1` and `z` is free).
  let embYZ : MvPolynomial (Fin 2) BaseField →+* Poly4 :=
    (MvPolynomial.rename (![0, 3] : Fin 2 → Fin 4)).toRingHom
  have hembYZ_inj : Function.Injective embYZ :=
    MvPolynomial.rename_injective _ (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
  have hmem_range_YZ : ∀ f : Poly4, f.degreeOf 1 = 0 → f.degreeOf 2 = 0 →
      ∃ g : MvPolynomial (Fin 2) BaseField, embYZ g = f := by
    intro f hf1 hf2
    refine ⟨∑ m ∈ f.support, MvPolynomial.monomial
        (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 3)) (f.coeff m), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← f.support_sum_monomial_coeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    change MvPolynomial.rename (![0, 3] : Fin 2 → Fin 4) _ = _
    rw [MvPolynomial.rename_monomial]
    congr 2
    apply Finsupp.ext; intro j
    have hm1 : m 1 = 0 := by
      have := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1) hm
      rw [← MvPolynomial.degreeOf_eq_sup] at this; omega
    have hm2 : m 2 = 0 := by
      have := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
      rw [← MvPolynomial.degreeOf_eq_sup] at this; omega
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    fin_cases j
    · simp
    · simp [hm1]
    · simp [hm2]
    · simp
  obtain ⟨r0, hr0_eq⟩ := hmem_range_YZ R0 hR0_1 hR0_2
  -- Show `r0` is irreducible in `BaseField[X 0, X 1]` and `S.comap embYZ = Ideal.span {r0}`!
  have hr0_irr : Irreducible r0 := by
    refine ⟨fun hu => hR0_irr.not_isUnit (hr0_eq ▸ hu.map embYZ), fun a b hab => ?_⟩
    have hfac : R0 = embYZ a * embYZ b := by rw [← map_mul, ← hab, hr0_eq]
    have htd_emb : ∀ u : MvPolynomial (Fin 2) BaseField, u.totalDegree ≤ (embYZ u).totalDegree := by
      intro u
      rw [MvPolynomial.totalDegree]; apply Finset.sup_le; intro m hm
      have hmem : Finsupp.mapDomain (![0, 3] : Fin 2 → Fin 4) m ∈ (embYZ u).support := by
        change _ ∈ (MvPolynomial.rename (![0, 3] : Fin 2 → Fin 4) u).support
        rw [MvPolynomial.support_rename_of_injective (by intro x y h; fin_cases x <;> fin_cases y <;> simp_all)]
        exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
      have := MvPolynomial.le_totalDegree hmem
      rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at this
    rcases hR0_irr.isUnit_or_isUnit hfac with ha | hb
    · left
      obtain ⟨u, hu⟩ := ha
      have ha_deg : (embYZ a).totalDegree = 0 := by
        have h1 : (embYZ a * (u⁻¹ : Poly4ˣ).1).totalDegree = 0 := by
          have hm1 : embYZ a * (u⁻¹ : Poly4ˣ).1 = 1 := by rw [← hu]; exact u.mul_inv
          rw [hm1]; simp
        by_contra hpos
        have ha_ne : embYZ a ≠ 0 := by intro h0; rw [h0, zero_mul] at hfac; exact hR0_irr.ne_zero hfac
        have hu_ne : (u⁻¹ : Poly4ˣ).1 ≠ 0 := Units.ne_zero _
        have hadd := MvPolynomial.totalDegree_mul_of_isDomain ha_ne hu_ne
        omega
      have ha0 : a.totalDegree = 0 := Nat.eq_zero_of_le_zero ((htd_emb a).trans (le_of_eq ha_deg))
      have ha_eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha0
      rw [ha_eq]
      exact (isUnit_iff_ne_zero.mpr (by intro h0; rw [ha_eq, h0, map_zero, zero_mul] at hab; exact hR0_irr.ne_zero (hr0_eq ▸ hab ▸ map_zero _))).map MvPolynomial.C
    · right
      obtain ⟨u, hu⟩ := hb
      have hb_deg : (embYZ b).totalDegree = 0 := by
        have h1 : (embYZ b * (u⁻¹ : Poly4ˣ).1).totalDegree = 0 := by
          have hm1 : embYZ b * (u⁻¹ : Poly4ˣ).1 = 1 := by rw [← hu]; exact u.mul_inv
          rw [hm1]; simp
        by_contra hpos
        have hb_ne : embYZ b ≠ 0 := by intro h0; rw [h0, mul_zero] at hfac; exact hR0_irr.ne_zero hfac
        have hu_ne : (u⁻¹ : Poly4ˣ).1 ≠ 0 := Units.ne_zero _
        have hadd := MvPolynomial.totalDegree_mul_of_isDomain hb_ne hu_ne
        omega
      have hb0 : b.totalDegree = 0 := Nat.eq_zero_of_le_zero ((htd_emb b).trans (le_of_eq hb_deg))
      have hb_eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb0
      rw [hb_eq]
      exact (isUnit_iff_ne_zero.mpr (by intro h0; rw [hb_eq, h0, map_zero, mul_zero] at hab; exact hR0_irr.ne_zero (hr0_eq ▸ hab ▸ map_zero _))).map MvPolynomial.C
  have hS_comap : S.comap embYZ = Ideal.span {r0} := by
    apply le_antisymm
    · intro g hg
      by_contra hndvd
      -- `r0` is prime in UFD `BaseField[X 0, X 1]`, and `g ∉ ⟨r0⟩`; so `Ideal.span {r0} ⊔ ⟨g⟩` has dimension `0`!
      have hr0_prime : (Ideal.span {r0} : Ideal (MvPolynomial (Fin 2) BaseField)).IsPrime :=
        (Ideal.span_singleton_prime hr0_irr.ne_zero).mpr hr0_irr.prime
      have hdrop := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
        hr0_prime hndvd (b := g.totalDegree) le_rfl).1
      have hdim_r0 : (MvPolynomial.affineHilbertPolynomial (Ideal.span {r0} : Ideal (MvPolynomial (Fin 2) BaseField))).natDegree = 1 := by
        have h1 := MvPolynomial.natDegree_affineHilbertPolynomial_span_singleton_add_one hr0_irr.ne_zero hr0_prime.ne_top
        rw [Nat.card_fin] at h1; omega
      have hdim_le0 : (MvPolynomial.affineHilbertPolynomial (S.comap embYZ)).natDegree ≤ 0 := by
        have hle_id : Ideal.span {r0} ⊔ Ideal.span {g} ≤ S.comap embYZ :=
          sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (by change embYZ r0 ∈ S; rwa [hr0_eq]))
            ((Ideal.span_singleton_le_iff_mem _).mpr hg)
        exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hle_id).trans (by omega)
      -- Yet `z = X 1` is transcendental in `BaseField[X 0, X 1] / S.comap embYZ`, contradicting `dim ≤ 0`!
      have hS_comap_ne_top : S.comap embYZ ≠ ⊤ := (Ideal.comap_isPrime embYZ S).ne_top
      have hfin : Module.Finite BaseField (MvPolynomial (Fin 2) BaseField ⧸ S.comap embYZ) :=
        finite_of_natDegree_hilbert_zero hS_comap_ne_top (Nat.eq_zero_of_le_zero hdim_le0)
      have hint : IsIntegral BaseField (Ideal.Quotient.mk (S.comap embYZ) (MvPolynomial.X 1)) :=
        IsIntegral.of_finite BaseField _
      obtain ⟨p, hp_monic, hp_eval⟩ := hint
      have hp_mem : Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) p ∈ S := by
        have h0 : Ideal.Quotient.mk (S.comap embYZ) (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) p) = 0 := by
          have hev : ∀ q : Polynomial BaseField,
              Polynomial.aeval (Ideal.Quotient.mk (S.comap embYZ) (MvPolynomial.X 1)) q =
                Ideal.Quotient.mk (S.comap embYZ) (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) q) := by
            intro q
            induction q using Polynomial.induction_on' with
            | add a b ha hb => rw [map_add, Polynomial.eval₂_add, map_add, ha, hb]
            | monomial n c =>
              rw [Polynomial.aeval_monomial, Polynomial.eval₂_monomial, map_mul, map_pow]
              rfl
          rw [← hev p]; exact hp_eval
        have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h0
        have heq : ∀ q : Polynomial BaseField,
            embYZ (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) q) =
              Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q := by
          intro q
          induction q using Polynomial.induction_on' with
          | add a b ha hb => rw [Polynomial.eval₂_add, Polynomial.eval₂_add, map_add, ha, hb]
          | monomial n c => simp [embYZ, Polynomial.eval₂_monomial]
        rw [← heq p]; exact hmem
      exact hdomZ p hp_monic.ne_zero hp_mem
    · rw [Ideal.span_singleton_le_iff_mem]; change embYZ r0 ∈ S; rwa [hr0_eq]
  -- Now at least one of `X 1`, `X 2` is transcendental over `BaseField[Y, z] / ⟨r0⟩` inside `Poly4 ⧸ S`!
  let embYZi (i : Fin 4) : MvPolynomial (Fin 3) BaseField →+* Poly4 :=
    (MvPolynomial.rename (![0, 3, i] : Fin 3 → Fin 4)).toRingHom
  let emb23 : MvPolynomial (Fin 2) BaseField →+* MvPolynomial (Fin 3) BaseField :=
    (MvPolynomial.rename (![0, 1] : Fin 2 → Fin 3)).toRingHom
  -- `e32 : BaseField[X Fin 3] ≃ₐ Polynomial (BaseField[X Fin 2])` isolates variable `2` as `Polynomial.X`
  -- while sending `emb23 u ↦ Polynomial.C u`.
  let perm3 : Fin 3 ≃ Fin 3 :=
    { toFun := fun | 0 => 1 | 1 => 2 | 2 => 0
      invFun := fun | 0 => 2 | 1 => 0 | 2 => 1
      left_inv := fun x => by fin_cases x <;> rfl
      right_inv := fun x => by fin_cases x <;> rfl }
  let e32 : MvPolynomial (Fin 3) BaseField ≃ₐ[BaseField] Polynomial (MvPolynomial (Fin 2) BaseField) :=
    (MvPolynomial.renameEquiv BaseField perm3).trans (MvPolynomial.finSuccEquiv BaseField 2)
  have he32_C : ∀ c : BaseField, e32 (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := fun c => by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  have he32_X0 : e32 (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
    change MvPolynomial.finSuccEquiv BaseField 2 (MvPolynomial.rename perm3 (MvPolynomial.X 0)) = _
    rw [MvPolynomial.rename_X, show perm3 0 = Fin.succ 0 from rfl]
    exact MvPolynomial.finSuccEquiv_X_succ
  have he32_X1 : e32 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 1) := by
    change MvPolynomial.finSuccEquiv BaseField 2 (MvPolynomial.rename perm3 (MvPolynomial.X 1)) = _
    rw [MvPolynomial.rename_X, show perm3 1 = Fin.succ 1 from rfl]
    exact MvPolynomial.finSuccEquiv_X_succ
  have he32_X2 : e32 (MvPolynomial.X 2) = Polynomial.X := by
    change MvPolynomial.finSuccEquiv BaseField 2 (MvPolynomial.rename perm3 (MvPolynomial.X 2)) = _
    rw [MvPolynomial.rename_X, show perm3 2 = 0 from rfl]
    exact MvPolynomial.finSuccEquiv_X_zero
  have he32_emb23 : ∀ u : MvPolynomial (Fin 2) BaseField, e32 (emb23 u) = Polynomial.C u := by
    intro u
    induction u using MvPolynomial.induction_on with
    | C c => change e32 (MvPolynomial.rename _ (MvPolynomial.C c)) = _; rw [MvPolynomial.rename_C, he32_C]
    | add a b ha hb => rw [map_add, map_add, ha, hb, Polynomial.C_add]
    | mul_X a t ha =>
      rw [map_mul, map_mul, ha, Polynomial.C_mul]
      refine congrArg (Polynomial.C a * ·) ?_
      change e32 (MvPolynomial.rename (![0, 1] : Fin 2 → Fin 3) (MvPolynomial.X t)) = _
      rw [MvPolynomial.rename_X]
      fin_cases t
      · exact he32_X0
      · exact he32_X1
  have he32_eval : ∀ (i : Fin 4) (q : MvPolynomial (Fin 3) BaseField),
      Polynomial.eval₂ embYZ (MvPolynomial.X i) (e32 q) = embYZi i q := by
    intro i q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [he32_C, Polynomial.eval₂_C]
      change MvPolynomial.rename _ (MvPolynomial.C c) = MvPolynomial.rename _ (MvPolynomial.C c)
      rw [MvPolynomial.rename_C, MvPolynomial.rename_C]
    | add a b ha hb => rw [map_add, Polynomial.eval₂_add, map_add, ha, hb]
    | mul_X a t ha =>
      rw [map_mul, Polynomial.eval₂_mul, map_mul, ha]
      refine congrArg (embYZi i a * ·) ?_
      fin_cases t
      · change Polynomial.eval₂ embYZ (MvPolynomial.X i) (e32 (MvPolynomial.X 0)) = embYZi i (MvPolynomial.X 0)
        rw [he32_X0, Polynomial.eval₂_C]; simp [embYZ, embYZi]
      · change Polynomial.eval₂ embYZ (MvPolynomial.X i) (e32 (MvPolynomial.X 1)) = embYZi i (MvPolynomial.X 1)
        rw [he32_X1, Polynomial.eval₂_C]; simp [embYZ, embYZi]
      · change Polynomial.eval₂ embYZ (MvPolynomial.X i) (e32 (MvPolynomial.X 2)) = embYZi i (MvPolynomial.X 2)
        rw [he32_X2, Polynomial.eval₂_X]; simp [embYZi]
  have hcomp_emb : ∀ (i : Fin 4) (u : MvPolynomial (Fin 2) BaseField),
      embYZi i (emb23 u) = embYZ u := by
    intro i u
    change MvPolynomial.rename (![0, 3, i] : Fin 3 → Fin 4) (MvPolynomial.rename (![0, 1] : Fin 2 → Fin 3) u) =
      MvPolynomial.rename (![0, 3] : Fin 2 → Fin 4) u
    rw [MvPolynomial.rename_rename]
    refine congrArg (fun f : Fin 2 → Fin 4 => MvPolynomial.rename f u) ?_
    funext a; fin_cases a <;> rfl
  have hnot_both_alg : (S.comap (embYZi 1) = (Ideal.span {r0}).map emb23) ∨
      (S.comap (embYZi 2) = (Ideal.span {r0}).map emb23) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨h1_ne, h2_ne⟩ := hboth
    have hex_rel : ∀ i : Fin 4,
        S.comap (embYZi i) ≠ (Ideal.span {r0}).map emb23 →
        ∃ (f : Polynomial (MvPolynomial (Fin 2) BaseField)),
          f.leadingCoeff ∉ Ideal.span {r0} ∧
          Polynomial.eval₂ embYZ (MvPolynomial.X i) f ∈ S := by
      intro i hne
      have hle : (Ideal.span {r0}).map emb23 ≤ S.comap (embYZi i) := by
        rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]
        change embYZi i (emb23 r0) ∈ S
        rw [hcomp_emb i r0, hr0_eq]; exact hR0_mem
      obtain ⟨p, hpS, hpnot⟩ := IsConcreteLE.not_le_iff_exists.mp (fun h => hne (le_antisymm h hle))
      let fp : Polynomial (MvPolynomial (Fin 2) BaseField) := e32 p
      have hmem_span : ∀ f : Polynomial (MvPolynomial (Fin 2) BaseField),
          (∀ n, f.coeff n ∈ Ideal.span {r0}) →
          e32.symm f ∈ (Ideal.span {r0}).map emb23 := by
        intro f hf
        rw [f.as_sum_range_C_mul_X_pow, map_sum]
        refine Ideal.sum_mem _ fun n _ => ?_
        rw [map_mul, map_pow]
        apply Ideal.mul_mem_right
        have hCn : e32.symm (Polynomial.C (f.coeff n)) = emb23 (f.coeff n) :=
          e32.injective (by rw [AlgEquiv.apply_symm_apply, he32_emb23])
        rw [hCn]; exact Ideal.mem_map_of_mem _ (hf n)
      have hfp_not : ¬ (∀ n, (e32 p).coeff n ∈ Ideal.span {r0}) := fun hall =>
        hpnot (by simpa using hmem_span (e32 p) hall)
      have hfp_eval : Polynomial.eval₂ embYZ (MvPolynomial.X i) (e32 p) ∈ S := by
        rw [he32_eval i p]; exact hpS
      suffices ∀ (deg : ℕ) (fp : Polynomial (MvPolynomial (Fin 2) BaseField)),
          fp.natDegree = deg → (¬ ∀ n, fp.coeff n ∈ Ideal.span {r0}) →
          Polynomial.eval₂ embYZ (MvPolynomial.X i) fp ∈ S →
          ∃ f : Polynomial (MvPolynomial (Fin 2) BaseField),
            f.leadingCoeff ∉ Ideal.span {r0} ∧ Polynomial.eval₂ embYZ (MvPolynomial.X i) f ∈ S from
        this (e32 p).natDegree (e32 p) rfl hfp_not hfp_eval
      intro deg
      induction deg using Nat.strong_induction_on with
      | ind deg ih =>
        intro fp hd hfp_not hfp_eval
        by_cases hlc : fp.leadingCoeff ∈ Ideal.span {r0}
        · have hpos : 0 < fp.natDegree := by
            by_contra h0
            have hdeg0 : fp.natDegree = 0 := by omega
            apply hfp_not; intro n
            by_cases hn : n = 0
            · subst hn; simpa [Polynomial.leadingCoeff, hdeg0] using hlc
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact Ideal.zero_mem _
          let fp' := fp.eraseLead
          have hdeg_lt : fp'.natDegree < fp.natDegree := by
            by_cases h0 : fp' = 0
            · rw [h0, Polynomial.natDegree_zero]; exact hpos
            · exact Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero fp |>.resolve_right h0
          have hfp'_eval : Polynomial.eval₂ embYZ (MvPolynomial.X i) fp' ∈ S := by
            rw [show fp' = fp - Polynomial.monomial fp.natDegree fp.leadingCoeff from
              eq_sub_of_add_eq (Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff fp)]
            rw [Polynomial.eval₂_sub, Polynomial.eval₂_monomial]
            refine Ideal.sub_mem S hfp_eval (Ideal.mul_mem_right _ S ?_)
            exact (hS_comap.symm ▸ hlc : fp.leadingCoeff ∈ S.comap embYZ)
          have hfp'_not : ¬ (∀ n, fp'.coeff n ∈ Ideal.span {r0}) := fun hall => by
            apply hfp_not; intro n
            by_cases hn : n = fp.natDegree
            · subst hn; exact hlc
            · have := hall n; rwa [Polynomial.eraseLead_coeff_of_ne n hn] at this
          exact ih fp'.natDegree (hd ▸ hdeg_lt) fp' rfl hfp'_not hfp'_eval
        · exact ⟨fp, hlc, hfp_eval⟩
    obtain ⟨f1, hf1_lc, hf1_S⟩ := hex_rel 1 h1_ne
    obtain ⟨f2, hf2_lc, hf2_S⟩ := hex_rel 2 h2_ne
    -- Fast Krull-dimension contradiction: `A_g = (Poly4 ⧸ S)[1/g]` is integral over `B_g = (BaseField[Y,z]/⟨r0⟩)[1/g]` (`dim ≤ 1`),
    -- whereas Noether normalization embeds `BaseField[t_0, ..., t_{s-1}]` (`s ≥ 2`) integrally into `Poly4 ⧸ S`!
    have hr0_prime : (Ideal.span {r0} : Ideal (MvPolynomial (Fin 2) BaseField)).IsPrime :=
      (Ideal.span_singleton_prime hr0_irr.ne_zero).mpr hr0_irr.prime
    let g2 : MvPolynomial (Fin 2) BaseField := f1.leadingCoeff * f2.leadingCoeff
    have hg2_not : g2 ∉ Ideal.span {r0} := fun h => (hr0_prime.mem_or_mem h).elim hf1_lc hf2_lc
    let B2 := MvPolynomial (Fin 2) BaseField ⧸ Ideal.span {r0}
    let A0 := Poly4 ⧸ S
    let φ24 : B2 →+* A0 := Ideal.quotientMap S embYZ (by rw [← hS_comap])
    let gB : B2 := Ideal.Quotient.mk (Ideal.span {r0}) g2
    let gA : A0 := φ24 gB
    have hgB_ne : gB ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hg2_not
    have hgA_ne : gA ≠ 0 := by
      intro h0
      have hmem : embYZ g2 ∈ S := Ideal.Quotient.eq_zero_iff_mem.mp h0
      exact hg2_not (hS_comap ▸ hmem)
    let Bg := Localization.Away gB
    let Ag := Localization.Away gA
    let φg : Bg →+* Ag := IsLocalization.Away.map Bg Ag φ24 gB
    let _ : Algebra Bg Ag := φg.toAlgebra
    -- Step 1: `Ag` is integral over `Bg` (`X 1, X 2` are integral via `f1, f2`, and `1/gA = φg(1/gB)`).
    have hIntBA : Algebra.IsIntegral Bg Ag := by
      have hsub24 : Submonoid.powers gB ≤ Submonoid.comap φ24 (Submonoid.powers gA) :=
        fun _ ⟨k, hk⟩ => ⟨k, by rw [← hk, map_pow]⟩
      have toBg_mk : ∀ u : MvPolynomial (Fin 2) BaseField,
          φg (algebraMap B2 Bg (Ideal.Quotient.mk (Ideal.span {r0}) u)) =
            algebraMap A0 Ag (Ideal.Quotient.mk S (embYZ u)) := fun u =>
        IsLocalization.map_eq hsub24 _
      let toBg : MvPolynomial (Fin 2) BaseField →+* Bg := mkQuotAlgHom (Ideal.span {r0})
      have hunit_g : IsUnit (toBg g2) := by
        rw [mkQuotAlgHom_apply]
        exact IsLocalization.Away.algebraMap_isUnit (S := Bg) gB
      have hunit_lc1 : IsUnit (toBg f1.leadingCoeff) :=
        isUnit_of_mul_isUnit_left (by simpa [g2, map_mul] using hunit_g)
      have hunit_lc2 : IsUnit (toBg f2.leadingCoeff) :=
        isUnit_of_mul_isUnit_right (by simpa [g2, map_mul] using hunit_g)
      have hint_Xi : ∀ (i : Fin 4) (fi : Polynomial (MvPolynomial (Fin 2) BaseField)),
          IsUnit (toBg fi.leadingCoeff) → Polynomial.eval₂ embYZ (MvPolynomial.X i) fi ∈ S →
          IsIntegral Bg (algebraMap A0 Ag (Ideal.Quotient.mk S (MvPolynomial.X i))) := by
        intro i fi hlc_u hmem
        let u : Bgˣ := hlc_u.unit
        let qBg : Polynomial Bg := Polynomial.C (u⁻¹ : Bgˣ).1 * fi.map toBg
        have hq_monic : qBg.Monic := by
          by_cases hsub : Subsingleton Bg
          · exact Subsingleton.elim _ _
          · have : Nontrivial Bg := not_subsingleton_iff_nontrivial.mp hsub
            have hcoeff_d : qBg.coeff fi.natDegree = 1 := by
              rw [show qBg = Polynomial.C (u⁻¹ : Bgˣ).1 * fi.map toBg from rfl,
                Polynomial.coeff_C_mul, Polynomial.coeff_map]
              exact u.inv_val
            have hcoeff_gt : ∀ n, fi.natDegree < n → qBg.coeff n = 0 := fun n hn => by
              rw [show qBg = Polynomial.C (u⁻¹ : Bgˣ).1 * fi.map toBg from rfl,
                Polynomial.coeff_C_mul, Polynomial.coeff_map,
                Polynomial.coeff_eq_zero_of_natDegree_lt hn, map_zero, mul_zero]
            have hdeg_q : qBg.natDegree = fi.natDegree :=
              le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
                (Polynomial.le_natDegree_of_ne_zero (hcoeff_d ▸ one_ne_zero))
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_q, hcoeff_d]
        have hq_ev : Polynomial.aeval (algebraMap A0 Ag (Ideal.Quotient.mk S (MvPolynomial.X i))) qBg = 0 := by
          rw [show qBg = Polynomial.C (u⁻¹ : Bgˣ).1 * fi.map toBg from rfl, map_mul, Polynomial.aeval_C]
          have hev : ∀ q : Polynomial (MvPolynomial (Fin 2) BaseField),
              Polynomial.aeval (algebraMap A0 Ag (Ideal.Quotient.mk S (MvPolynomial.X i))) (q.map toBg) =
                algebraMap A0 Ag (Ideal.Quotient.mk S (Polynomial.eval₂ embYZ (MvPolynomial.X i) q)) := by
            intro q
            induction q using Polynomial.induction_on' with
            | add a b ha hb => rw [Polynomial.map_add, map_add, Polynomial.eval₂_add, map_add, map_add, ha, hb]
            | monomial n c =>
              rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.eval₂_monomial,
                map_mul, map_pow, map_mul, map_pow]
              congr 1
              rw [show toBg c = algebraMap B2 Bg (Ideal.Quotient.mk (Ideal.span {r0}) c) from mkQuotAlgHom_apply _ c]
              exact toBg_mk c
          rw [hev fi, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero, mul_zero]
        exact ⟨qBg, hq_monic, hq_ev⟩
      have hA0_int : ∀ a : A0, IsIntegral Bg (algebraMap A0 Ag a) := by
        intro a; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
        induction f using MvPolynomial.induction_on with
        | C c =>
          have hC : algebraMap A0 Ag (Ideal.Quotient.mk S (MvPolynomial.C c)) =
              algebraMap Bg Ag (toBg (MvPolynomial.C c)) := by
            have h1 := (toBg_mk (MvPolynomial.C c)).symm
            have h2 : embYZ (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.rename_C _ c
            rw [h2] at h1
            rw [show toBg (MvPolynomial.C c) = algebraMap B2 Bg (Ideal.Quotient.mk (Ideal.span {r0}) (MvPolynomial.C c))
              from mkQuotAlgHom_apply _ _]
            exact h1
          rw [hC]; exact isIntegral_algebraMap
        | add a b ha hb => rw [map_add, map_add]; exact ha.add hb
        | mul_X a t ha =>
          rw [map_mul, map_mul]; refine ha.mul ?_
          fin_cases t
          · change IsIntegral Bg (algebraMap A0 Ag (Ideal.Quotient.mk S (MvPolynomial.X 0)))
            have hX0 : algebraMap A0 Ag (Ideal.Quotient.mk S (MvPolynomial.X 0)) =
                algebraMap Bg Ag (toBg (MvPolynomial.X 0)) := by
              have h1 := (toBg_mk (MvPolynomial.X 0)).symm
              have h2 : embYZ (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [embYZ]
              rw [h2] at h1
              rw [show toBg (MvPolynomial.X 0) = algebraMap B2 Bg (Ideal.Quotient.mk (Ideal.span {r0}) (MvPolynomial.X 0))
                from mkQuotAlgHom_apply _ _]
              exact h1
            rw [hX0]; exact isIntegral_algebraMap
          · exact hint_Xi 1 f1 hunit_lc1 hf1_S
          · exact hint_Xi 2 f2 hunit_lc2 hf2_S
          · change IsIntegral Bg (algebraMap A0 Ag (Ideal.Quotient.mk S (MvPolynomial.X 3)))
            have hX3 : algebraMap A0 Ag (Ideal.Quotient.mk S (MvPolynomial.X 3)) =
                algebraMap Bg Ag (toBg (MvPolynomial.X 1)) := by
              have h1 := (toBg_mk (MvPolynomial.X 1)).symm
              have h2 : embYZ (MvPolynomial.X 1) = MvPolynomial.X 3 := by simp [embYZ]
              rw [h2] at h1
              rw [show toBg (MvPolynomial.X 1) = algebraMap B2 Bg (Ideal.Quotient.mk (Ideal.span {r0}) (MvPolynomial.X 1))
                from mkQuotAlgHom_apply _ _]
              exact h1
            rw [hX3]; exact isIntegral_algebraMap
      refine ⟨fun x => ?_⟩
      refine Localization.induction_on x fun ⟨a, ⟨s, n, hs⟩⟩ => ?_
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
      refine (hA0_int a).mul ?_
      have heq : IsLocalization.mk' Ag (1 : A0) (⟨s, ⟨n, hs⟩⟩ : Submonoid.powers gA) =
          algebraMap Bg Ag (IsLocalization.mk' Bg (1 : B2) (⟨gB ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers gB)) := by
        symm
        rw [IsLocalization.eq_mk'_iff_mul_eq]
        change φg (IsLocalization.mk' Bg (1 : B2) (⟨gB ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers gB)) * algebraMap A0 Ag s = algebraMap A0 Ag 1
        have hspec := congrArg φg (IsLocalization.mk'_spec' Bg (1 : B2) (⟨gB ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers gB))
        rw [map_mul, map_one, map_one] at hspec
        have h1 := toBg_mk (g2 ^ n)
        rw [show Ideal.Quotient.mk (Ideal.span {r0}) (g2 ^ n) = gB ^ n from map_pow _ _ _,
          show Ideal.Quotient.mk S (embYZ (g2 ^ n)) = s from by rw [map_pow, map_pow, ← hs]; rfl] at h1
        rw [h1] at hspec
        rw [map_one]
        exact (mul_comm _ _).trans hspec
      rw [heq]; exact isIntegral_algebraMap
    -- Step 2: `ringKrullDim Ag ≤ ringKrullDim Bg ≤ ringKrullDim B2 ≤ 1`.
    have hdim_Ag : ringKrullDim Ag ≤ ((1 : ℕ∞) : WithBot ℕ∞) := by
      have h1 : ringKrullDim Ag ≤ ringKrullDim Bg := by
        apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap Bg Ag))
        intro a b hab
        exact Ideal.IsIntegral.under_lt_under (R := Bg) (show a.asIdeal < b.asIdeal from hab)
      have h2 : ringKrullDim Bg ≤ ringKrullDim B2 :=
        ringKrullDim_localization_le (S := Bg) (Submonoid.powers gB)
      have h3 : ringKrullDim B2 ≤ ((1 : ℕ∞) : WithBot ℕ∞) := by
        have := Ideal.Quotient.nontrivial_iff.mpr hr0_prime.ne_top
        obtain ⟨k0, ψ0, hψ0_inj, hψ0_fin⟩ := exists_finite_inj_algHom_of_fg BaseField B2
        have hk0 := MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective ψ0 hψ0_fin hψ0_inj
        rw [Nat.card_fin] at hk0
        have hr0_deg : (MvPolynomial.affineHilbertPolynomial (Ideal.span {r0} : Ideal (MvPolynomial (Fin 2) BaseField))).natDegree = 1 := by
          have h := MvPolynomial.natDegree_affineHilbertPolynomial_span_singleton_add_one hr0_irr.ne_zero hr0_prime.ne_top
          rw [Nat.card_fin] at h; omega
        let _ : Algebra (MvPolynomial (Fin k0) BaseField) B2 := ψ0.toRingHom.toAlgebra
        have : Module.Finite (MvPolynomial (Fin k0) BaseField) B2 := hψ0_fin
        have : Algebra.IsIntegral (MvPolynomial (Fin k0) BaseField) B2 := Algebra.IsIntegral.of_finite _ _
        have hle_k0 : ringKrullDim B2 ≤ ringKrullDim (MvPolynomial (Fin k0) BaseField) := by
          apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin k0) BaseField) B2))
          intro a b hab
          exact Ideal.IsIntegral.under_lt_under (R := MvPolynomial (Fin k0) BaseField) (show a.asIdeal < b.asIdeal from hab)
        have hdim_k0 : ringKrullDim (MvPolynomial (Fin k0) BaseField) = ((k0 : ℕ∞) : WithBot ℕ∞) := by
          simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
        refine hle_k0.trans ?_; rw [hdim_k0]
        have hk0_le : k0 ≤ 1 := by omega
        exact_mod_cast hk0_le
      exact h1.trans (h2.trans h3)
    -- Step 3: Yet `¬ DimLE4 S 1` gives `s ≥ 2` and a finite injection `BaseField[Fin s] ↪ A0`;
    -- picking the nonzero constant term `c0` of a minimal integral relation of `gA` over `BaseField[Fin s]`,
    -- `BaseField[Fin s][1/c0]` has Krull dimension `≥ 2` (from a nonvanishing point `a : Fin s → BaseField`)
    -- and embeds integrally into `A0[1/c0] = Ag[1/c0]` (`dim ≤ dim Ag ≤ 1`), contradiction!
    have hdimS : 2 ≤ (MvPolynomial.affineHilbertPolynomial S).natDegree := by
      have h1 : ¬ (MvPolynomial.affineHilbertPolynomial (ext5 S)).natDegree ≤ 1 :=
        mt (dimLE4_iff_hilbert_le hP.ne_top 1).mpr hnd1
      rw [natDegree_affineHilbertPolynomial_ext5_eq] at h1; omega
    have := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
    obtain ⟨s, φs, hφs_inj, hφs_fin⟩ := exists_finite_inj_algHom_of_fg BaseField A0
    have hs_eq := MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective φs hφs_fin hφs_inj
    rw [Nat.card_fin] at hs_eq
    have hs2 : 2 ≤ s := by omega
    let _ : IsDomain A0 := Ideal.Quotient.isDomain S
    let _ : Algebra (MvPolynomial (Fin s) BaseField) A0 := φs.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin s) BaseField) A0 := hφs_fin
    have hIntSA : Algebra.IsIntegral (MvPolynomial (Fin s) BaseField) A0 := Algebra.IsIntegral.of_finite _ _
    -- Find nonzero `c0 : MvPolynomial (Fin s) BaseField` such that `gA ∣ φs c0` in `A0`!
    obtain ⟨p_int, hp_mon, hp_ev⟩ := hIntSA.isIntegral gA
    have hex_c0 : ∃ c0 : MvPolynomial (Fin s) BaseField, c0 ≠ 0 ∧ gA ∣ φs c0 := by
      -- Factor out the highest power of `X` dividing `p_int`!
      have hex_k : ∃ k : ℕ, p_int.coeff k ≠ 0 := ⟨p_int.natDegree, by rw [← Polynomial.leadingCoeff, hp_mon.leadingCoeff]; exact one_ne_zero⟩
      let k0 := Nat.find hex_k
      have hk0_ne : p_int.coeff k0 ≠ 0 := Nat.find_spec hex_k
      have hk0_lt : ∀ j < k0, p_int.coeff j = 0 := fun j hj => not_not.mp (Nat.find_min hex_k hj)
      -- `0 = ∑_{j ≥ k0} φs (p_int.coeff j) * gA^j = gA^k0 * (φs (p_int.coeff k0) + gA * sum)`!
      let tail : A0 := ∑ j ∈ (Finset.range (p_int.natDegree + 1)).filter (fun j => k0 < j),
        φs (p_int.coeff j) * gA ^ (j - k0 - 1)
      have hfactor : Polynomial.aeval gA p_int = gA ^ k0 * (φs (p_int.coeff k0) + gA * tail) := by
        change Polynomial.eval₂ φs.toRingHom gA p_int = gA ^ k0 * (φs (p_int.coeff k0) + gA * tail)
        rw [Polynomial.eval₂_eq_sum_range, mul_add, ← mul_assoc, Finset.mul_sum]
        have hk0_le : k0 ≤ p_int.natDegree := Polynomial.le_natDegree_of_ne_zero hk0_ne
        have hsplit : Finset.range (p_int.natDegree + 1) =
            insert k0 ((Finset.range (p_int.natDegree + 1)).filter (fun j => j < k0) ∪
              (Finset.range (p_int.natDegree + 1)).filter (fun j => k0 < j)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]; omega
        conv_lhs =>
          rw [hsplit, Finset.sum_insert (by simp),
            Finset.sum_union (by rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_filter] at h1 h2; omega)]
        have hlow0 : ∑ j ∈ (Finset.range (p_int.natDegree + 1)).filter (fun j => j < k0),
            φs.toRingHom (p_int.coeff j) * gA ^ j = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hk0_lt j (Finset.mem_filter.mp hj).2, map_zero, zero_mul]
        rw [hlow0, zero_add]
        change φs (p_int.coeff k0) * gA ^ k0 + _ = _
        rw [mul_comm (gA ^ k0) (φs (p_int.coeff k0))]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hkj : k0 < j := (Finset.mem_filter.mp hj).2
        have hexp : gA ^ k0 * gA * gA ^ (j - k0 - 1) = gA ^ j := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        change φs (p_int.coeff j) * gA ^ j = _
        calc φs (p_int.coeff j) * gA ^ j = φs (p_int.coeff j) * (gA ^ k0 * gA * gA ^ (j - k0 - 1)) := by rw [hexp]
          _ = gA ^ k0 * gA * (φs (p_int.coeff j) * gA ^ (j - k0 - 1)) := by ring
      rw [Polynomial.aeval_def] at hfactor
      rw [hp_ev] at hfactor
      have h0 := (mul_eq_zero.mp hfactor.symm).resolve_left (pow_ne_zero k0 hgA_ne)
      exact ⟨p_int.coeff k0, hk0_ne, ⟨-tail, by linear_combination h0⟩⟩
    obtain ⟨c0, hc0_ne, qA, hqA⟩ := hex_c0
    -- Since `BaseField` is infinite and `c0 ≠ 0`, pick `pt : Fin s → BaseField` with `eval pt c0 ≠ 0`!
    have hInf_B : Infinite BaseField :=
      Infinite.of_injective (algebraMap L BaseField)
        ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)
    have hex_pt : ∃ pt : Fin s → BaseField, MvPolynomial.eval pt c0 ≠ 0 := by
      have hgen : ∀ (k : ℕ) (q : MvPolynomial (Fin k) BaseField), q ≠ 0 →
          ∃ pt : Fin k → BaseField, MvPolynomial.eval pt q ≠ 0 := by
        intro k
        induction k with
        | zero =>
          intro q hq
          refine ⟨Fin.elim0, fun h0 => hq ?_⟩
          apply MvPolynomial.ext; intro m
          have hm0 : m = 0 := by ext a; exact a.elim0
          subst hm0
          by_cases h0s : (0 : Fin 0 →₀ ℕ) ∈ q.support
          · have hsub : q.support = {0} := by
              ext s0; simp only [Finset.mem_singleton]
              constructor
              · intro _; ext a; exact a.elim0
              · rintro rfl; exact h0s
            rw [MvPolynomial.eval_eq', hsub, Finset.sum_singleton] at h0
            simpa using h0
          · exact MvPolynomial.notMem_support_iff.mp h0s
        | succ k ih =>
          intro q hq
          let q' := MvPolynomial.finSuccEquiv BaseField k q
          have hq'ne : q' ≠ 0 := fun h0 => hq ((MvPolynomial.finSuccEquiv BaseField k).injective (by simp [q', h0]))
          obtain ⟨pt', hpt'⟩ := ih q'.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq'ne)
          let u : Polynomial BaseField := q'.map (MvPolynomial.eval pt')
          have hu_ne : u ≠ 0 := fun h0 => hpt' (by have := congrArg (fun p : Polynomial BaseField => p.coeff q'.natDegree) h0; simpa [u] using this)
          obtain ⟨Sfin, hScard⟩ := Infinite.exists_subset_card_eq BaseField (u.natDegree + 1)
          have hex_a : ∃ a ∈ Sfin, u.eval a ≠ 0 := by
            by_contra! hall
            have hsub : Sfin ⊆ u.roots.toFinset := fun a ha =>
              Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hu_ne).mpr (hall a ha))
            have hcard := Finset.card_le_card hsub
            have hroots := (Multiset.toFinset_card_le u.roots).trans (Polynomial.card_roots' u)
            omega
          obtain ⟨a, _, ha⟩ := hex_a
          refine ⟨Fin.cons a pt', ?_⟩
          rw [MvPolynomial.eval_eq_eval_mv_eval']
          exact ha
      exact hgen s c0 hc0_ne
    obtain ⟨pt, hpt_ne⟩ := hex_pt
    -- Lift the chain `⊥ < ⟨X 0 - pt 0⟩ < ⟨X 0 - pt 0, X 1 - pt 1⟩` in `BaseField[Fin s]` (disjoint from `powers c0`)
    -- via Going-Up into `A0` (all disjoint from `powers (φs c0)`, hence from `powers gA` since `gA ∣ φs c0`) -> `2 ≤ ringKrullDim Ag`, contradiction!
    let P0 : Ideal (MvPolynomial (Fin s) BaseField) := ⊥
    let P1 : Ideal (MvPolynomial (Fin s) BaseField) := Ideal.span {MvPolynomial.X ⟨0, by omega⟩ - MvPolynomial.C (pt ⟨0, by omega⟩)}
    let P2 : Ideal (MvPolynomial (Fin s) BaseField) := RingHom.ker (MvPolynomial.eval pt)
    have hP0_prime : P0.IsPrime := Ideal.isPrime_bot
    have hP1_prime : P1.IsPrime := by
      let ev0 : MvPolynomial (Fin s) BaseField →+* MvPolynomial (Fin s) BaseField :=
        MvPolynomial.eval₂Hom MvPolynomial.C (fun j => if j = ⟨0, by omega⟩ then MvPolynomial.C (pt j) else MvPolynomial.X j)
      have hker : RingHom.ker ev0 = P1 := by
        apply le_antisymm
        · intro f hf
          have hsub : ∀ g : MvPolynomial (Fin s) BaseField, g - ev0 g ∈ P1 := by
            intro g
            induction g using MvPolynomial.induction_on with
            | C c => simp [ev0]
            | add a b ha hb => rw [map_add, show a + b - (ev0 a + ev0 b) = (a - ev0 a) + (b - ev0 b) by ring]; exact Ideal.add_mem P1 ha hb
            | mul_X a j ha =>
              rw [map_mul, show a * MvPolynomial.X j - ev0 a * ev0 (MvPolynomial.X j) =
                (a - ev0 a) * MvPolynomial.X j + ev0 a * (MvPolynomial.X j - ev0 (MvPolynomial.X j)) by ring]
              refine Ideal.add_mem P1 (Ideal.mul_mem_right _ P1 ha) (Ideal.mul_mem_left P1 _ ?_)
              by_cases hj : j = ⟨0, by omega⟩
              · subst hj; simp [ev0, P1]
              · simp [ev0, hj]
          have := hsub f; rwa [RingHom.mem_ker.mp hf, sub_zero] at this
        · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; simp [ev0]
      exact hker ▸ RingHom.ker_isPrime ev0
    have hP2_prime : P2.IsPrime := RingHom.ker_isPrime _
    have h01 : P0 < P1 := lt_of_le_of_ne bot_le fun h => by
      have hmem : (MvPolynomial.X ⟨0, by omega⟩ - MvPolynomial.C (pt ⟨0, by omega⟩) : MvPolynomial (Fin s) BaseField) ∈ P0 :=
        h.symm ▸ Ideal.mem_span_singleton_self _
      have hc := congrArg (fun f : MvPolynomial (Fin s) BaseField => f.coeff (Finsupp.single ⟨0, by omega⟩ 1)) (Ideal.mem_bot.mp hmem)
      have hne0 : (0 : Fin s →₀ ℕ) ≠ Finsupp.single ⟨0, by omega⟩ 1 := by
        intro h0; have := congrArg (fun f : Fin s →₀ ℕ => f ⟨0, by omega⟩) h0; simp at this
      simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0] at hc
    have h12 : P1 < P2 := by
      refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr (by simp [P2, RingHom.mem_ker])) fun h => ?_
      have hmem : MvPolynomial.X ⟨1, by omega⟩ - MvPolynomial.C (pt ⟨1, by omega⟩) ∈ P1 :=
        h ▸ (by simp [P2, RingHom.mem_ker])
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      -- Evaluate at `pt'` differing from `pt` at coordinate `1`!
      let pt' : Fin s → BaseField := Function.update pt ⟨1, by omega⟩ (pt ⟨1, by omega⟩ + 1)
      have hev := congrArg (MvPolynomial.eval pt') hq
      have hne01 : (⟨0, by omega⟩ : Fin s) ≠ ⟨1, by omega⟩ := by intro he; simp at he
      simp [pt'] at hev
    -- Lift `P0 < P1 < P2` via Going-Up to `Q0 < Q1 < Q2` in `A0`, all disjoint from `Submonoid.powers gA`!
    obtain ⟨Q1, hQ1_le, hQ1_prime, hQ1_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (R := MvPolynomial (Fin s) BaseField) (S := A0)
        P1 (⊥ : Ideal A0) (by
          rw [Ideal.under_def]
          exact (Ideal.comap_bot_of_injective (algebraMap (MvPolynomial (Fin s) BaseField) A0) hφs_inj).le.trans bot_le)
    obtain ⟨Q2, hQ2_le, hQ2_prime, hQ2_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (R := MvPolynomial (Fin s) BaseField) (S := A0)
        P2 Q1 (by rw [hQ1_over]; exact h12.le)
    have hgA_not_Q2 : gA ∉ Q2 := by
      intro hg2
      have hc0_Q2 : φs c0 ∈ Q2 := by rw [hqA]; exact Ideal.mul_mem_right qA Q2 hg2
      have hc0_P2 : c0 ∈ P2 := hQ2_over ▸ hc0_Q2
      exact hpt_ne (RingHom.mem_ker.mp hc0_P2)
    have hdisj_Q : ∀ Q : Ideal A0, Q.IsPrime → Q ≤ Q2 → Disjoint (Submonoid.powers gA : Set A0) (Q : Set A0) := by
      intro Q hQp hQle
      rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ hmem
      exact hgA_not_Q2 (hQle (hQp.mem_of_pow_mem n hmem))
    let q0 : PrimeSpectrum Ag := ⟨Ideal.map (algebraMap A0 Ag) (⊥ : Ideal A0),
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers gA) Ag ⊥ Ideal.isPrime_bot (hdisj_Q ⊥ Ideal.isPrime_bot bot_le)⟩
    let q1 : PrimeSpectrum Ag := ⟨Ideal.map (algebraMap A0 Ag) Q1,
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers gA) Ag Q1 hQ1_prime (hdisj_Q Q1 hQ1_prime hQ2_le)⟩
    let q2 : PrimeSpectrum Ag := ⟨Ideal.map (algebraMap A0 Ag) Q2,
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers gA) Ag Q2 hQ2_prime (hdisj_Q Q2 hQ2_prime le_rfl)⟩
    have hq01 : q0 < q1 := by
      refine lt_of_le_of_ne (Ideal.map_mono bot_le) fun heq => h01.ne ?_
      have hc := congrArg (fun q : PrimeSpectrum Ag => q.asIdeal.under A0) heq
      dsimp only [q0, q1] at hc
      rw [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers gA) Ag Ideal.isPrime_bot (hdisj_Q ⊥ Ideal.isPrime_bot bot_le),
        IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers gA) Ag hQ1_prime (hdisj_Q Q1 hQ1_prime hQ2_le)] at hc
      rw [← hQ1_over, Ideal.under_def, ← hc,
        Ideal.comap_bot_of_injective (algebraMap (MvPolynomial (Fin s) BaseField) A0) hφs_inj]
    have hq12 : q1 < q2 := by
      refine lt_of_le_of_ne (Ideal.map_mono hQ2_le) fun heq => h12.ne ?_
      have hc := congrArg (fun q : PrimeSpectrum Ag => q.asIdeal.under A0) heq
      dsimp only [q1, q2] at hc
      rw [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers gA) Ag hQ1_prime (hdisj_Q Q1 hQ1_prime hQ2_le),
        IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers gA) Ag hQ2_prime (hdisj_Q Q2 hQ2_prime le_rfl)] at hc
      rw [← hQ1_over, ← hQ2_over, Ideal.under_def, Ideal.under_def, hc]
    have h2_le : ((2 : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim Ag := by
      let ch : LTSeries (PrimeSpectrum Ag) :=
        { length := 2
          toFun := ![q0, q1, q2]
          step := fun i => by fin_cases i <;> [exact hq01; exact hq12] }
      exact le_iSup (fun s : LTSeries (PrimeSpectrum Ag) => ((s.length : ℕ∞) : WithBot ℕ∞)) ch
    have hbad : ((2 : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := h2_le.trans hdim_Ag
    norm_cast at hbad
  -- Choose `i ∈ {1, 2}` transcendental over `BaseField[Y, z] / ⟨r0⟩`, and let `j` be the other coordinate (`j ∈ {1, 2}, j ≠ i`).
  -- Then `X j` is algebraic over `BaseField[Y, z, X i] / ⟨r0⟩` (since `dim S = 2`, `S` contains a nonzero polynomial in `(Y, z, X i, X j)` with `X j`-leading coeff `g ∉ ⟨r0⟩ * BaseField[Y, z, X i]`).
  have hbuild : ∀ (i j : Fin 4), (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) →
      S.comap (embYZi i) = (Ideal.span {r0}).map emb23 →
      ∃ (e0 : BaseField) (C : Ideal Poly4),
        MvPolynomial.X i - MvPolynomial.C e0 ∉ S ∧
        (S ⊔ Ideal.span {MvPolynomial.X i - MvPolynomial.C e0}).IsMinimalPrime C ∧
        DimLE4 C 1 ∧
        (∀ f : Poly4, f.degreeOf 1 = 0 → f.degreeOf 2 = 0 → f ∈ C → R0 ∣ f) := by
    intro i j hij htr
    -- `Poly4 ⧸ S` has dim 2 while `BaseField[Y, z, X i] / ⟨r0⟩` ALREADY has dim 2!
    -- Therefore `X j` is algebraic over `Frac(BaseField[Y, z, X i] / ⟨r0⟩)` in `Frac(Poly4 ⧸ S)`!
    -- So there exists `P ∈ S` viewed as a polynomial in `X j` over `BaseField[Y, z, X i]` whose leading coeff `g ∉ S.comap (embYZi i)`!
    have hex_P : ∃ P : Polynomial (MvPolynomial (Fin 3) BaseField),
        P.leadingCoeff ∉ S.comap (embYZi i) ∧
        Polynomial.eval₂ (embYZi i) (MvPolynomial.X j) P ∈ S := by
      -- Since `dim S = 2` (`(affineHilbertPolynomial S).natDegree ≤ 2`), `S` cannot be `⟨r0⟩ * Poly4` (which has dim 3)!
      have hdim_r0_4 : (MvPolynomial.affineHilbertPolynomial (Ideal.span {R0} : Ideal Poly4)).natDegree = 3 := by
        have hprimeR0 : (Ideal.span {R0} : Ideal Poly4).IsPrime :=
          (Ideal.span_singleton_prime hR0_irr.ne_zero).mpr hR0_irr.prime
        have h1 := MvPolynomial.natDegree_affineHilbertPolynomial_span_singleton_add_one hR0_irr.ne_zero hprimeR0.ne_top
        rw [Nat.card_fin] at h1; omega
      have hdim_S_le2 : (MvPolynomial.affineHilbertPolynomial S).natDegree ≤ 2 := by
        rw [← natDegree_affineHilbertPolynomial_ext5_eq]
        exact (dimLE4_iff_hilbert_le hP.ne_top 2).mp hdim
      have hlt : Ideal.span {R0} < S :=
        lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr hR0_mem)
          (fun heq => by rw [heq] at hdim_r0_4; omega)
      have hex_w : ∃ w, w ∈ S ∧ w ∉ Ideal.span {R0} := by
        by_contra! hall
        exact (not_le_of_gt hlt) hall
      obtain ⟨w, hwS, hwnot⟩ := hex_w
      -- Directly define the polynomial `P` in `X j` over `MvPolynomial (Fin 3) BaseField`!
      let splitJ (f : Poly4) : Polynomial (MvPolynomial (Fin 3) BaseField) :=
        ∑ m ∈ f.support, Polynomial.monomial (m j)
          (MvPolynomial.monomial (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 3) + Finsupp.single 2 (m i)) (f.coeff m))
      have heval_split : ∀ f : Poly4, Polynomial.eval₂ (embYZi i) (MvPolynomial.X j) (splitJ f) = f := by
        intro f
        dsimp only [splitJ]
        rw [← Polynomial.coe_eval₂RingHom, map_sum]
        conv_rhs => rw [← f.support_sum_monomial_coeff]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
        dsimp only [embYZi]
        change MvPolynomial.rename ![0, 3, i] _ * _ = _
        rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one]
        congr 2
        apply Finsupp.ext; intro t
        rw [Finsupp.add_apply, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
          Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases t <;> simp
      -- Strip leading terms whose coefficients lie in `S.comap (embYZi i)`!
      have hP0_not : ¬ (∀ n, (splitJ w).coeff n ∈ S.comap (embYZi i)) := by
        intro hall
        apply hwnot
        rw [← heval_split w]
        rw [(splitJ w).as_sum_range_C_mul_X_pow, ← Polynomial.coe_eval₂RingHom, map_sum]
        refine Ideal.sum_mem _ fun n _ => ?_
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_pow, Polynomial.eval₂_X]
        apply Ideal.mul_mem_right
        have hn := hall n
        rw [htr] at hn
        have hmap_le : ((Ideal.span {r0}).map emb23).map (embYZi i) ≤ Ideal.span {R0} := by
          rw [Ideal.map_map, Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]
          change embYZi i (emb23 r0) ∈ Ideal.span {R0}
          rw [hcomp_emb i r0, hr0_eq]; exact Ideal.mem_span_singleton_self R0
        exact hmap_le (Ideal.mem_map_of_mem _ hn)
      have hP0_eval : Polynomial.eval₂ (embYZi i) (MvPolynomial.X j) (splitJ w) ∈ S := by
        rw [heval_split w]; exact hwS
      suffices ∀ (deg : ℕ) (P0 : Polynomial (MvPolynomial (Fin 3) BaseField)),
          P0.natDegree = deg → (¬ ∀ n, P0.coeff n ∈ S.comap (embYZi i)) →
          Polynomial.eval₂ (embYZi i) (MvPolynomial.X j) P0 ∈ S →
          ∃ P : Polynomial (MvPolynomial (Fin 3) BaseField),
            P.leadingCoeff ∉ S.comap (embYZi i) ∧ Polynomial.eval₂ (embYZi i) (MvPolynomial.X j) P ∈ S from
        this (splitJ w).natDegree (splitJ w) rfl hP0_not hP0_eval
      intro deg
      induction deg using Nat.strong_induction_on with
      | ind deg ih =>
        intro P0 hd hP0_not hP0_eval
        by_cases hlc : P0.leadingCoeff ∈ S.comap (embYZi i)
        · have hpos : 0 < P0.natDegree := by
            by_contra h0
            have hdeg0 : P0.natDegree = 0 := by omega
            apply hP0_not; intro n
            by_cases hn : n = 0
            · subst hn; simpa [Polynomial.leadingCoeff, hdeg0] using hlc
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact Ideal.zero_mem _
          let P' := P0.eraseLead
          have hdeg_lt : P'.natDegree < P0.natDegree := by
            rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P0 with hlt' | heq0
            · exact hlt'
            · rw [show P' = P0.eraseLead from rfl, heq0, Polynomial.natDegree_zero]; exact hpos
          have hP'_eval : Polynomial.eval₂ (embYZi i) (MvPolynomial.X j) P' ∈ S := by
            rw [show P' = P0 - Polynomial.monomial P0.natDegree P0.leadingCoeff from
              eq_sub_of_add_eq (Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff P0)]
            rw [Polynomial.eval₂_sub, Polynomial.eval₂_monomial]
            exact Ideal.sub_mem S hP0_eval (Ideal.mul_mem_right _ S hlc)
          have hP'_not : ¬ (∀ n, P'.coeff n ∈ S.comap (embYZi i)) := fun hall => by
            apply hP0_not; intro n
            by_cases hn : n = P0.natDegree
            · subst hn; exact hlc
            · have := hall n; rwa [Polynomial.eraseLead_coeff_of_ne n hn] at this
          exact ih P'.natDegree (hd ▸ hdeg_lt) P' rfl hP'_not hP'_eval
        · exact ⟨P0, hlc, hP0_eval⟩
    obtain ⟨P, hP_lc, hP_S⟩ := hex_P
    -- View `g := P.leadingCoeff : MvPolynomial (Fin 3) BaseField` as a polynomial in variable `2` (`X i`) over `BaseField[Y, z]`.
    -- Since `g ∉ ⟨r0⟩ * BaseField[Y, z, X i]`, some `X i`-coefficient is not in `⟨r0⟩`; pick `e0 ∈ BaseField` with `g(Y, z, e0) ∉ ⟨r0⟩`!
    let g : MvPolynomial (Fin 3) BaseField := P.leadingCoeff
    let gPoly : Polynomial (MvPolynomial (Fin 2) BaseField) := e32 g
    let gMod : Polynomial (MvPolynomial (Fin 2) BaseField ⧸ Ideal.span {r0}) :=
      gPoly.map (Ideal.Quotient.mk (Ideal.span {r0}))
    have hgMod_ne : gMod ≠ 0 := by
      intro h0
      apply hP_lc; rw [htr]
      have hcoeff : ∀ n, gPoly.coeff n ∈ Ideal.span {r0} := fun n => by
        have := congrArg (fun q : Polynomial _ => q.coeff n) h0
        rw [Polynomial.coeff_zero, Polynomial.coeff_map] at this
        exact Ideal.Quotient.eq_zero_iff_mem.mp this
      have hmem : e32.symm gPoly ∈ (Ideal.span {r0}).map emb23 := by
        rw [gPoly.as_sum_range_C_mul_X_pow, map_sum]
        refine Ideal.sum_mem _ fun n _ => ?_
        rw [map_mul, map_pow]
        apply Ideal.mul_mem_right
        have hCn : e32.symm (Polynomial.C (gPoly.coeff n)) = emb23 (gPoly.coeff n) := by
          apply e32.injective
          rw [AlgEquiv.apply_symm_apply, he32_emb23]
        rw [hCn]; exact Ideal.mem_map_of_mem _ (hcoeff n)
      simpa [gPoly] using hmem
    -- `BaseField` is infinite; map `gPoly` into `F2 = FractionRing (BaseField[X Fin 2] ⧸ ⟨r0⟩)` to avoid quotient-ring diamonds!
    have hr0_prime : (Ideal.span {r0} : Ideal (MvPolynomial (Fin 2) BaseField)).IsPrime :=
      (Ideal.span_singleton_prime hr0_irr.ne_zero).mpr hr0_irr.prime
    have : IsDomain (MvPolynomial (Fin 2) BaseField ⧸ Ideal.span {r0}) := Ideal.Quotient.isDomain _
    let Q2 := MvPolynomial (Fin 2) BaseField ⧸ Ideal.span {r0}
    let F2 := FractionRing Q2
    let ιF2 : MvPolynomial (Fin 2) BaseField →+* F2 := mkQuotAlgHom (Ideal.span {r0})
    have hιF2_eq0 : ∀ u : MvPolynomial (Fin 2) BaseField, ιF2 u = 0 ↔ u ∈ Ideal.span {r0} := fun u => by
      rw [show ιF2 u = algebraMap Q2 F2 (Ideal.Quotient.mk (Ideal.span {r0}) u) from mkQuotAlgHom_apply _ u]
      rw [map_eq_zero_iff (algebraMap Q2 F2) (IsFractionRing.injective Q2 F2), Ideal.Quotient.eq_zero_iff_mem]
    let gF : Polynomial F2 := gPoly.map ιF2
    have hgF_ne : gF ≠ 0 := by
      intro h0
      apply hgMod_ne
      apply AddMonoidAlgebra.ext; ext n
      have h1 := congrArg (fun q : Polynomial F2 => q.coeff n) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map, hιF2_eq0] at h1
      change (gPoly.map (Ideal.Quotient.mk (Ideal.span {r0}))).coeff n = 0
      rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
      exact h1
    have hInf_B : Infinite BaseField :=
      Infinite.of_injective (algebraMap L BaseField)
        ((IsFractionRing.injective (Polynomial L) BaseField).comp Polynomial.C_injective)
    let ιBF2 : BaseField →+* F2 := ιF2.comp MvPolynomial.C
    have hιBF2_inj : Function.Injective ιBF2 := RingHom.injective ιBF2
    have hex_e0 : ∃ e0 : BaseField, gF.eval (ιBF2 e0) ≠ 0 := by
      by_contra! hall
      obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq BaseField (gF.natDegree + 1)
      have hsub : s.image ιBF2 ⊆ gF.roots.toFinset := by
        intro y hy
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hgF_ne, Polynomial.IsRoot]
        exact hall e
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective s hιBF2_inj, hs] at hcard
      have hroots := (Multiset.toFinset_card_le gF.roots).trans (Polynomial.card_roots' gF)
      omega
    obtain ⟨e0, he0⟩ := hex_e0
    -- Verify `X i - C e0 ∉ S` (since `X i - C e0 ∈ S` would put `X 2 - C e0 ∈ S.comap (embYZi i) = ⟨r0⟩ * BaseField[Y, z, X i]`)!
    have hXi_nS : MvPolynomial.X i - MvPolynomial.C e0 ∉ S := by
      intro hmem
      have hmem3 : (MvPolynomial.X 2 - MvPolynomial.C e0 : MvPolynomial (Fin 3) BaseField) ∈ S.comap (embYZi i) := by
        change embYZi i (MvPolynomial.X 2 - MvPolynomial.C e0) ∈ S
        simpa [embYZi] using hmem
      rw [htr] at hmem3
      have hcoeff1 : (e32 (MvPolynomial.X 2 - MvPolynomial.C e0 : MvPolynomial (Fin 3) BaseField)).coeff 1 = 1 := by
        rw [map_sub, he32_X2, he32_C, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C,
          ite_eq_right one_ne_zero, sub_zero]
      have hmem_coeff : ∀ q ∈ (Ideal.span {r0}).map emb23,
          ∀ n, (e32 q).coeff n ∈ Ideal.span {r0} := by
        intro q hq
        refine Submodule.span_induction ?_ (fun n => by simp)
          (fun a b _ _ ha hb n => by rw [map_add, Polynomial.coeff_add]; exact Ideal.add_mem _ (ha n) (hb n))
          (fun a b _ hb n => by
            rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
            exact Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (hb x.2)) hq
        rintro _ ⟨u, hu, rfl⟩ n
        rw [he32_emb23 u, Polynomial.coeff_C]
        split_ifs
        · exact hu
        · exact Ideal.zero_mem _
      have h1_mem := hmem_coeff _ hmem3 1
      rw [hcoeff1] at h1_mem
      exact hr0_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    -- Now apply Going-Up (`exists_prime_over_quot_gen`) directly on `MvPolynomial (Fin 3) BaseField →+* Poly4`!
    have hgen_Poly4 : ∀ b : Poly4, ∃ q : Polynomial (MvPolynomial (Fin 3) BaseField),
        Polynomial.eval₂ (embYZi i) (MvPolynomial.X j) q = b := by
      intro b
      induction b using MvPolynomial.induction_on with
      | C c => exact ⟨Polynomial.C (MvPolynomial.C c), by simp [embYZi]⟩
      | add a b ha hb =>
        obtain ⟨qa, hqa⟩ := ha; obtain ⟨qb, hqb⟩ := hb
        exact ⟨qa + qb, by rw [Polynomial.eval₂_add, hqa, hqb]⟩
      | mul_X a t ha =>
        obtain ⟨qa, hqa⟩ := ha
        by_cases htj : t = j
        · subst htj; exact ⟨qa * Polynomial.X, by rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, hqa]⟩
        · have hex_t : ∃ u : Fin 3, embYZi i (MvPolynomial.X u) = MvPolynomial.X t := by
            rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · fin_cases t
              · exact ⟨0, by simp [embYZi]⟩
              · exact ⟨2, by simp [embYZi]⟩
              · exact (htj rfl).elim
              · exact ⟨1, by simp [embYZi]⟩
            · fin_cases t
              · exact ⟨0, by simp [embYZi]⟩
              · exact (htj rfl).elim
              · exact ⟨2, by simp [embYZi]⟩
              · exact ⟨1, by simp [embYZi]⟩
          obtain ⟨u, hu⟩ := hex_t
          exact ⟨qa * Polynomial.C (MvPolynomial.X u), by rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hqa, hu]⟩
    -- Define `evalE0 : MvPolynomial (Fin 3) BaseField →+* F2` (`X 2 ↦ e0`)!
    let evalE0 : MvPolynomial (Fin 3) BaseField →+* F2 :=
      MvPolynomial.eval₂Hom ιBF2 ![ιF2 (MvPolynomial.X (0 : Fin 2)), ιF2 (MvPolynomial.X (1 : Fin 2)), ιBF2 e0]
    have hevalE0_comp : ∀ u : MvPolynomial (Fin 2) BaseField, evalE0 (emb23 u) = ιF2 u := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C c =>
        have h1 : emb23 (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.rename_C _ c
        rw [h1]; exact MvPolynomial.eval₂Hom_C _ _ c
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a t ha =>
        rw [map_mul, map_mul, map_mul, ha]; congr 1
        have hX : emb23 (MvPolynomial.X t) = MvPolynomial.X (![0, 1] t) := MvPolynomial.rename_X _ t
        rw [hX, MvPolynomial.eval₂Hom_X']
        fin_cases t <;> rfl
    have hevalE0_ker : S.comap (embYZi i) ≤ RingHom.ker evalE0 := by
      rw [htr, Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]
      change evalE0 (emb23 r0) = 0
      rw [hevalE0_comp r0, hιF2_eq0]
      exact Ideal.mem_span_singleton_self r0
    have hevalE0_lc : evalE0 P.leadingCoeff ≠ 0 := by
      intro h0
      have heq : evalE0 g = gF.eval (ιBF2 e0) := by
        dsimp only [gF, gPoly]
        have hstep : ∀ q : MvPolynomial (Fin 3) BaseField,
            evalE0 q = ((e32 q).map ιF2).eval (ιBF2 e0) := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C c =>
            rw [he32_C, Polynomial.map_C, Polynomial.eval_C]
            exact MvPolynomial.eval₂Hom_C _ _ c
          | add a b ha hb => rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, ha, hb]
          | mul_X a t ha =>
            rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, ha]; congr 1
            fin_cases t
            · change evalE0 (MvPolynomial.X 0) = Polynomial.eval (ιBF2 e0) (Polynomial.map ιF2 (e32 (MvPolynomial.X 0)))
              rw [he32_X0, Polynomial.map_C, Polynomial.eval_C]; exact MvPolynomial.eval₂Hom_X' _ _ 0
            · change evalE0 (MvPolynomial.X 1) = Polynomial.eval (ιBF2 e0) (Polynomial.map ιF2 (e32 (MvPolynomial.X 1)))
              rw [he32_X1, Polynomial.map_C, Polynomial.eval_C]; exact MvPolynomial.eval₂Hom_X' _ _ 1
            · change evalE0 (MvPolynomial.X 2) = Polynomial.eval (ιBF2 e0) (Polynomial.map ιF2 (e32 (MvPolynomial.X 2)))
              rw [he32_X2, Polynomial.map_X, Polynomial.eval_X]; exact MvPolynomial.eval₂Hom_X' _ _ 2
        exact hstep g
      exact he0 (heq.symm.trans h0)
    -- Obtain our 1D prime `C` directly in ONE polymorphic call (ZERO `BaseField` quotients or localizations)!
    obtain ⟨C, hC_prime, hS_le_C, hC_comap⟩ :=
      exists_prime_over_quot_gen (embYZi i) S (MvPolynomial.X j) hgen_Poly4 P hP_S evalE0 hevalE0_ker hevalE0_lc
    have hXi_mem_C : MvPolynomial.X i - MvPolynomial.C e0 ∈ C := by
      have h1 : MvPolynomial.X 2 - MvPolynomial.C e0 ∈ RingHom.ker evalE0 := by
        rw [RingHom.mem_ker, map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]; exact sub_self _
      rw [← hC_comap] at h1
      have h4 : embYZi i (MvPolynomial.X 2 - MvPolynomial.C e0) = MvPolynomial.X i - MvPolynomial.C e0 := by
        simp [embYZi]
      exact h4 ▸ h1
    -- Verify `C ∩ BaseField[Y, z] = ⟨R0⟩`!
    have hC_YZ : ∀ f : Poly4, f.degreeOf 1 = 0 → f.degreeOf 2 = 0 → f ∈ C → R0 ∣ f := by
      intro f hf1 hf2 hfC
      obtain ⟨u, rfl⟩ := hmem_range_YZ f hf1 hf2
      have hu_emb : embYZi i (emb23 u) = embYZ u := hcomp_emb i u
      have hmem : emb23 u ∈ C.comap (embYZi i) := by change embYZi i (emb23 u) ∈ C; rwa [hu_emb]
      rw [hC_comap, RingHom.mem_ker, hevalE0_comp u, hιF2_eq0, Ideal.mem_span_singleton] at hmem
      obtain ⟨q, rfl⟩ := hmem
      rw [map_mul, hr0_eq]
      exact dvd_mul_right R0 _
    -- Finally show `DimLE4 C 1` and `(S ⊔ ⟨X i - C e0⟩).IsMinimalPrime C`!
    have hle_C : S ⊔ Ideal.span {MvPolynomial.X i - MvPolynomial.C e0} ≤ C :=
      sup_le hS_le_C ((Ideal.span_singleton_le_iff_mem _).mpr hXi_mem_C)
    have hreg : IsLeftRegular (Ideal.Quotient.mk S (MvPolynomial.X i - MvPolynomial.C e0)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hXi_nS)
    have hdimC : DimLE4 C 1 := dimLE4_of_le hle_C (dimLE4_after_section hreg hdim)
    have hC_nd0 : ¬ DimLE4 C 0 := by
      -- `z = X 3` is transcendental mod `C` (by `hC_YZ` + `hdomZ`!) so `C` cannot have `DimLE4 C 0`!
      intro hC0
      have hC0_nat : (MvPolynomial.affineHilbertPolynomial C).natDegree = 0 := by
        have := (dimLE4_iff_hilbert_le hC_prime.ne_top 0).mp hC0
        rw [natDegree_affineHilbertPolynomial_ext5_eq] at this; omega
      have hfinC : Module.Finite BaseField (Poly4 ⧸ C) :=
        finite_of_natDegree_hilbert_zero hC_prime.ne_top hC0_nat
      obtain ⟨pz, hpz_mon, hpz_ev⟩ :=
        (Algebra.IsIntegral.of_finite BaseField (Poly4 ⧸ C)).isIntegral (Ideal.Quotient.mk C (MvPolynomial.X 3))
      have hpz_mem : (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) pz : Poly4) ∈ C := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hev : ∀ q : Polynomial BaseField,
            Polynomial.aeval (Ideal.Quotient.mk C (MvPolynomial.X 3)) q =
              Ideal.Quotient.mk C (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q) := by
          intro q
          induction q using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add, Polynomial.eval₂_add, map_add, ha, hb]
          | monomial n c => rw [Polynomial.aeval_monomial, Polynomial.eval₂_monomial, map_mul, map_pow]; rfl
        rw [← hev pz]
        exact hpz_ev
      have hd1 : (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) pz : Poly4).degreeOf 1 = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro m hm
        rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
        obtain ⟨k, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with heq
        · rw [← heq]; simp
        · exact (hne rfl).elim
      have hd2 : (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) pz : Poly4).degreeOf 2 = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro m hm
        rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
        obtain ⟨k, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with heq
        · rw [← heq]; simp
        · exact (hne rfl).elim
      obtain ⟨q, hq⟩ := hC_YZ _ hd1 hd2 hpz_mem
      exact hdomZ pz hpz_mon.ne_zero (hq ▸ Ideal.mul_mem_right q S hR0_mem)
    have hC_min : (S ⊔ Ideal.span {MvPolynomial.X i - MvPolynomial.C e0}).IsMinimalPrime C := by
      refine ⟨⟨hC_prime, hle_C⟩, fun Q hQ hQC => ?_⟩
      by_contra hlt_QC
      have hQ_lt : Q < C := lt_of_le_of_ne hQC (fun h => hlt_QC (le_of_eq h.symm))
      have hex_f : ∃ f, f ∈ C ∧ f ∉ Q := by
        by_contra! hall
        exact (not_le_of_gt hQ_lt) hall
      obtain ⟨f, hfC, hfQ⟩ := hex_f
      have hdimQ : (MvPolynomial.affineHilbertPolynomial Q).natDegree ≤ 1 := by
        have := (dimLE4_iff_hilbert_le hQ.1.ne_top 1).mp (dimLE4_of_le hQ.2 (dimLE4_after_section hreg hdim))
        rwa [natDegree_affineHilbertPolynomial_ext5_eq] at this
      have hdrop := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
        hQ.1 hfQ (b := f.totalDegree) le_rfl).1
      have hC_le : (MvPolynomial.affineHilbertPolynomial C).natDegree ≤ 0 :=
        (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le (sup_le hQC ((Ideal.span_singleton_le_iff_mem _).mpr hfC))).trans (by omega)
      exact hC_nd0 ((dimLE4_iff_hilbert_le hC_prime.ne_top 0).mpr (by rw [natDegree_affineHilbertPolynomial_ext5_eq]; exact hC_le))
    exact ⟨e0, C, hXi_nS, hC_min, hdimC, hC_YZ⟩
  rcases hnot_both_alg with h1 | h2
  · obtain ⟨e0, C, h1, h2, h3, h4⟩ := hbuild 1 2 (Or.inl ⟨rfl, rfl⟩) h1
    exact ⟨1, Or.inl rfl, e0, C, h1, h2, h3, h4⟩
  · obtain ⟨e0, C, h1, h2, h3, h4⟩ := hbuild 2 1 (Or.inr ⟨rfl, rfl⟩) h2
    exact ⟨2, Or.inr rfl, e0, C, h1, h2, h3, h4⟩

theorem algY_equation
    {csY csU : Fin 4 → Class4}
    (hcY : CoversCoords4 csY) (hchY : ∀ j, Chamber4 (csY j).1)
    (hcovY : leClass4 unitClass4 (addClass4 (csY 1) (addClass4 (csY 2) (csY 0))))
    (hY2 : csY 2 = J0Class4) (hY3 : csY 3 = Y0Class4)
    (hcU : CoversCoords4 csU) (hchU : ∀ j, Chamber4 (csU j).1)
    (hcovU : leClass4 unitClass4 (addClass4 (csU 1) (addClass4 (csU 2) (csU 0))))
    (hU2 : csU 2 = J0Class4) (hU3 : csU 3 = UClass4)
    {S : Ideal Poly4} (hP : S.IsPrime) (hdim : DimLE4 S 2) (hnd1 : ¬ DimLE4 S 1)
    (hdomZ : ∀ g : Polynomial BaseField, g ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) g ∉ S)
    {R : Poly4} (hRne : R ≠ 0) (hRinS : R ∈ S) (hR1 : R.degreeOf 1 = 0) (hR2 : R.degreeOf 2 = 0) :
    ∃ R0 ∈ S, Irreducible R0 ∧ R0.degreeOf 1 = 0 ∧ R0.degreeOf 2 = 0 ∧
      0 < R0.degreeOf 0 ∧ (R0.degreeOf 0 : ℚ) ≤ mixedDeg4 csU S {2, 3} ∧
      (R0.degreeOf 3 : ℚ) ≤ mixedDeg4 csY S {2, 3} ∧
      HasCap4 R0 ((R0.degreeOf 0, 0, 0, 0), R0.degreeOf 3) := by
  classical
  -- Step 1: Extract an irreducible factor `R0` of `R` lying in `S` (using UFD `Poly4`).
  have hR_not_unit : ¬ IsUnit R := fun hu => hP.ne_top (Ideal.eq_top_of_isUnit_mem S hRinS hu)
  obtain ⟨factors, hfactors_irr, hfactors_prod⟩ := UniqueFactorizationMonoid.exists_prime_factors R hRne
  have hex_fac : ∃ R0 ∈ factors, R0 ∈ S := by
    obtain ⟨u, hu⟩ := hfactors_prod
    have hprod_in : factors.prod ∈ S := by
      have : factors.prod = R * (u⁻¹ : Poly4ˣ).1 := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [this]; exact Ideal.mul_mem_right _ S hRinS
    clear hu
    induction factors using Multiset.induction_on with
    | empty =>
      rw [Multiset.prod_zero] at hprod_in
      exact (hP.ne_top (Ideal.eq_top_of_isUnit_mem S hprod_in isUnit_one)).elim
    | cons a s ih =>
      rw [Multiset.prod_cons] at hprod_in
      rcases hP.mem_or_mem hprod_in with ha | hs
      · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
      · obtain ⟨b, hb, hbS⟩ := ih (fun x hx => hfactors_irr x (Multiset.mem_cons_of_mem hx)) hs
        exact ⟨b, Multiset.mem_cons_of_mem hb, hbS⟩
  obtain ⟨R0, hR0_mem_f, hR0_S⟩ := hex_fac
  have hR0_irr : Irreducible R0 := (hfactors_irr R0 hR0_mem_f).irreducible
  have hR0_dvd : R0 ∣ R := (Multiset.dvd_prod hR0_mem_f).trans hfactors_prod.dvd
  have hdeg_le_of_dvd : ∀ (i : Fin 4), R0.degreeOf i ≤ R.degreeOf i := by
    intro i
    obtain ⟨q, hq⟩ := hR0_dvd
    have hq_ne : q ≠ 0 := fun h0 => hRne (by rw [hq, h0, mul_zero])
    have h1 := MvPolynomial.degreeOf_mul_eq (n := i) hR0_irr.ne_zero hq_ne
    rw [← hq] at h1; omega
  have hR0_1 : R0.degreeOf 1 = 0 := Nat.eq_zero_of_le_zero ((hdeg_le_of_dvd 1).trans (le_of_eq hR1))
  have hR0_2 : R0.degreeOf 2 = 0 := Nat.eq_zero_of_le_zero ((hdeg_le_of_dvd 2).trans (le_of_eq hR2))
  let d : ℕ := R0.degreeOf 0
  let a : ℕ := R0.degreeOf 3
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : R0.degreeOf 0 = 0 := by omega
    let qz : Polynomial BaseField := ∑ m ∈ R0.support, Polynomial.monomial (m 3) (R0.coeff m)
    have hqz_eq : Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) qz = R0 := by
      dsimp only [qz]; rw [← Polynomial.coe_eval₂RingHom, map_sum]
      conv_rhs => rw [← R0.support_sum_monomial_coeff]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero ((by rw [MvPolynomial.degreeOf_eq_sup] at hd0; exact (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 0) hm).trans (le_of_eq hd0)))
      have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero ((by rw [MvPolynomial.degreeOf_eq_sup] at hR0_1; exact (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1) hm).trans (le_of_eq hR0_1)))
      have hm2 : m 2 = 0 := Nat.eq_zero_of_le_zero ((by rw [MvPolynomial.degreeOf_eq_sup] at hR0_2; exact (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm).trans (le_of_eq hR0_2)))
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, MvPolynomial.monomial_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_four, hm0, hm1, hm2]
      simp
    have hqz_ne : qz ≠ 0 := fun h => hR0_irr.ne_zero (by rw [← hqz_eq, h, Polynomial.eval₂_zero])
    exact hdomZ qz hqz_ne (hqz_eq ▸ hR0_S)
  -- Step 2: Obtain a 1D minimal prime `C` of `S ⊔ ⟨X i - C e0⟩` (`i ∈ {1, 2}`) with `C ∩ K_X[Y, z] = ⟨R0⟩`.
  obtain ⟨i, hi12, e0, C, hXi_nS, hC_min, hdimC, hC_YZ⟩ :=
    exists_curve_preserving_algY hP hdim hnd1 hdomZ hR0_irr hR0_S hR0_1 hR0_2
  have hXi_cap : HasCap4 (MvPolynomial.X i - MvPolynomial.C e0) J0Class4 := by
    refine hasCap4_sub ?_ (hasCap4_C _ _)
    rcases hi12 with rfl | rfl
    · exact hasCap4_mono (leClass4_mk le_rfl le_rfl (Nat.zero_le _) (by decide) le_rfl) hasCap4_X_1
    · exact hasCap4_X_2
  -- Step 3: Show `d ≤ curveDeg4 C UClass4` and `a ≤ curveDeg4 C Y0Class4` via `finrank_le_curveDeg4_var`!
  have hd_le_C : (d : ℚ) ≤ curveDeg4 C UClass4 := by
    apply finrank_le_curveDeg4_var 3 UClass4 chamber4_U hasCap4_X_3 hC_min.isPrime hdimC
      (fun j : Fin d => (MvPolynomial.X 0 : Poly4) ^ (j : ℕ))
    intro c hc_mem
    let f : Poly4 := ∑ j : Fin d, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) (c j) * (MvPolynomial.X 0) ^ (j : ℕ)
    have hf1 : f.degreeOf 1 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
      obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul, MvPolynomial.coeff_sum] at hne
      obtain ⟨k, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne2
      split_ifs at hne2 with heq
      · rw [← heq]; simp
      · exact (hne2 rfl).elim
    have hf2 : f.degreeOf 2 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
      obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul, MvPolynomial.coeff_sum] at hne
      obtain ⟨k, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne2
      split_ifs at hne2 with heq
      · rw [← heq]; simp
      · exact (hne2 rfl).elim
    have hf_deg0 : f.degreeOf 0 < d := by
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hd_pos]
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
      obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul, MvPolynomial.coeff_sum] at hne
      obtain ⟨k, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne2
      split_ifs at hne2 with heq
      · rw [← heq]; simp [j.2]
      · exact (hne2 rfl).elim
    have hf0 : f = 0 := by
      obtain ⟨q, hq⟩ := hC_YZ f hf1 hf2 hc_mem
      by_contra hf_ne
      have hq_ne : q ≠ 0 := fun h0 => hf_ne (by rw [hq, h0, mul_zero])
      have hmul := MvPolynomial.degreeOf_mul_eq (n := (0 : Fin 4)) hR0_irr.ne_zero hq_ne
      rw [← hq] at hmul; omega
    intro j
    apply AddMonoidAlgebra.ext; ext k; change (c j).coeff k = 0
    let m0 : Fin 4 →₀ ℕ := Finsupp.single 3 k + Finsupp.single 0 (j : ℕ)
    have hc0 : f.coeff m0 = 0 := by simp [hf0]
    dsimp only [f] at hc0
    rw [MvPolynomial.coeff_sum] at hc0
    have hterm : ∀ j' : Fin d,
        (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) (c j') * (MvPolynomial.X 0 : Poly4) ^ (j' : ℕ)).coeff m0 =
        if j' = j then (c j').coeff k else 0 := by
      intro j'
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul, MvPolynomial.coeff_sum]
      have hinner : ∀ k' ∈ (c j').support,
          (MvPolynomial.C ((c j').coeff k') * (MvPolynomial.X 3 : Poly4) ^ k' * (MvPolynomial.X 0 : Poly4) ^ (j' : ℕ)).coeff m0 =
          if k' = k ∧ j' = j then (c j').coeff k' else 0 := by
        intro k' _
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        have heq_iff : Finsupp.single (3 : Fin 4) k' + Finsupp.single 0 (j' : ℕ) = m0 ↔ k' = k ∧ j' = j := by
          constructor
          · intro h
            have h3 := congrArg (fun s : Fin 4 →₀ ℕ => s 3) h
            have h0 := congrArg (fun s : Fin 4 →₀ ℕ => s 0) h
            simp [m0] at h3 h0
            exact ⟨h3, Fin.ext h0⟩
          · rintro ⟨rfl, rfl⟩; rfl
        by_cases hkj : k' = k ∧ j' = j
        · rw [ite_eq_left (heq_iff.mpr hkj), ite_eq_left hkj]
        · rw [ite_eq_right (mt heq_iff.mp hkj), ite_eq_right hkj]
      rw [Finset.sum_congr rfl hinner]
      by_cases hjj : j' = j
      · subst hjj
        rw [ite_eq_left rfl]
        by_cases hk : k ∈ (c j').support
        · rw [Finset.sum_eq_single k (fun k' _ hkk => ite_eq_right (fun h : k' = k ∧ j' = j' => hkk h.1))
            (fun h => (h hk).elim), ite_eq_left ⟨rfl, rfl⟩]
        · rw [Finset.sum_eq_zero (fun k' hk' => ite_eq_right (fun h : k' = k ∧ j' = j' => hk (h.1 ▸ hk'))),
            Polynomial.notMem_support_iff.mp hk]
      · rw [ite_eq_right hjj]
        exact Finset.sum_eq_zero fun k' _ => ite_eq_right (fun h : k' = k ∧ j' = j => hjj h.2)
    rw [Finset.sum_congr rfl (fun j' _ => hterm j'),
      Finset.sum_eq_single j (fun j' _ hjj => ite_eq_right hjj) (fun h => (h (Finset.mem_univ j)).elim),
      ite_eq_left rfl] at hc0
    exact hc0
  have ha_le_C : (a : ℚ) ≤ curveDeg4 C Y0Class4 := by
    by_cases ha0 : a = 0
    · rw [ha0, Nat.cast_zero]; exact mixedDeg4_nonneg _ C {0} (by simpa using hdimC)
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      apply finrank_le_curveDeg4_var 0 Y0Class4 chamber4_Y0 hasCap4_X_0 hC_min.isPrime hdimC
        (fun j : Fin a => (MvPolynomial.X 3 : Poly4) ^ (j : ℕ))
      intro c hc_mem
      let f : Poly4 := ∑ j : Fin a, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) (c j) * (MvPolynomial.X 3) ^ (j : ℕ)
      have hf1 : f.degreeOf 1 = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro m hm
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
        obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul, MvPolynomial.coeff_sum] at hne
        obtain ⟨k, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne2
        split_ifs at hne2 with heq
        · rw [← heq]; simp
        · exact (hne2 rfl).elim
      have hf2 : f.degreeOf 2 = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro m hm
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
        obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul, MvPolynomial.coeff_sum] at hne
        obtain ⟨k, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne2
        split_ifs at hne2 with heq
        · rw [← heq]; simp
        · exact (hne2 rfl).elim
      have hf_deg3 : f.degreeOf 3 < a := by
        rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff ha_pos]
        intro m hm
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
        obtain ⟨j, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul, MvPolynomial.coeff_sum] at hne
        obtain ⟨k, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne2
        split_ifs at hne2 with heq
        · rw [← heq]; simp [j.2]
        · exact (hne2 rfl).elim
      have hf0 : f = 0 := by
        obtain ⟨q, hq⟩ := hC_YZ f hf1 hf2 hc_mem
        by_contra hf_ne
        have hq_ne : q ≠ 0 := fun h0 => hf_ne (by rw [hq, h0, mul_zero])
        have hmul := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hR0_irr.ne_zero hq_ne
        rw [← hq] at hmul; omega
      intro j
      apply AddMonoidAlgebra.ext; ext k; change (c j).coeff k = 0
      let m0 : Fin 4 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 3 (j : ℕ)
      have hc0 : f.coeff m0 = 0 := by simp [hf0]
      dsimp only [f] at hc0
      rw [MvPolynomial.coeff_sum] at hc0
      have hterm : ∀ j' : Fin a,
          (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) (c j') * (MvPolynomial.X 3 : Poly4) ^ (j' : ℕ)).coeff m0 =
          if j' = j then (c j').coeff k else 0 := by
        intro j'
        rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul, MvPolynomial.coeff_sum]
        have hinner : ∀ k' ∈ (c j').support,
            (MvPolynomial.C ((c j').coeff k') * (MvPolynomial.X 0 : Poly4) ^ k' * (MvPolynomial.X 3 : Poly4) ^ (j' : ℕ)).coeff m0 =
            if k' = k ∧ j' = j then (c j').coeff k' else 0 := by
          intro k' _
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
            mul_one, MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          have heq_iff : Finsupp.single (0 : Fin 4) k' + Finsupp.single 3 (j' : ℕ) = m0 ↔ k' = k ∧ j' = j := by
            constructor
            · intro h
              have h0 := congrArg (fun s : Fin 4 →₀ ℕ => s 0) h
              have h3 := congrArg (fun s : Fin 4 →₀ ℕ => s 3) h
              simp [m0] at h0 h3
              exact ⟨h0, Fin.ext h3⟩
            · rintro ⟨rfl, rfl⟩; rfl
          by_cases hkj : k' = k ∧ j' = j
          · rw [ite_eq_left (heq_iff.mpr hkj), ite_eq_left hkj]
          · rw [ite_eq_right (mt heq_iff.mp hkj), ite_eq_right hkj]
        rw [Finset.sum_congr rfl hinner]
        by_cases hjj : j' = j
        · subst hjj
          rw [ite_eq_left rfl]
          by_cases hk : k ∈ (c j').support
          · rw [Finset.sum_eq_single k (fun k' _ hkk => ite_eq_right (fun h : k' = k ∧ j' = j' => hkk h.1))
              (fun h => (h hk).elim), ite_eq_left ⟨rfl, rfl⟩]
          · rw [Finset.sum_eq_zero (fun k' hk' => ite_eq_right (fun h : k' = k ∧ j' = j' => hk (h.1 ▸ hk'))),
              Polynomial.notMem_support_iff.mp hk]
        · rw [ite_eq_right hjj]
          exact Finset.sum_eq_zero fun k' _ => ite_eq_right (fun h : k' = k ∧ j' = j => hjj h.2)
      rw [Finset.sum_congr rfl (fun j' _ => hterm j'),
        Finset.sum_eq_single j (fun j' _ hjj => ite_eq_right hjj) (fun h => (h (Finset.mem_univ j)).elim),
        ite_eq_left rfl] at hc0
      exact hc0
  -- Step 4: Bound `curveDeg4 C UClass4 ≤ mixedDeg4 csU S {2, 3}` and `curveDeg4 C Y0Class4 ≤ mixedDeg4 csY S {2, 3}`.
  have hCU_le : curveDeg4 C UClass4 ≤ mixedDeg4 csU S {2, 3} := by
    have hdiv := divisorBound4_poly4 hcU S {3} 2 hP (by decide) (by simpa using hdim)
      (MvPolynomial.X i - MvPolynomial.C e0) (by rw [hU2]; exact hXi_cap) hXi_nS
      ({C} : Finset (Ideal Poly4)) id (fun _ => 1) (Set.injOn_id _)
      (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact ⟨hC_min, one_le_lengthAt4 hC_min⟩)
    have hcur := mixedDeg4_curve_eq_curveDeg4_at hdimC hchU (i := 3) (by simpa [Equiv.swap_apply_def] using hcovU)
    rw [Finset.sum_singleton, Nat.cast_one, one_mul] at hdiv
    change mixedDeg4 csU C {3} ≤ mixedDeg4 csU S (insert 2 {3}) at hdiv
    rw [hcur, hU3] at hdiv
    simpa [show insert (2 : Fin 4) ({3} : Finset (Fin 4)) = {2, 3} by decide] using hdiv
  have hCY_le : curveDeg4 C Y0Class4 ≤ mixedDeg4 csY S {2, 3} := by
    have hdiv := divisorBound4_poly4 hcY S {3} 2 hP (by decide) (by simpa using hdim)
      (MvPolynomial.X i - MvPolynomial.C e0) (by rw [hY2]; exact hXi_cap) hXi_nS
      ({C} : Finset (Ideal Poly4)) id (fun _ => 1) (Set.injOn_id _)
      (fun Q hQ => by rw [Finset.mem_singleton.mp hQ]; exact ⟨hC_min, one_le_lengthAt4 hC_min⟩)
    have hcur := mixedDeg4_curve_eq_curveDeg4_at hdimC hchY (i := 3) (by simpa [Equiv.swap_apply_def] using hcovY)
    rw [Finset.sum_singleton, Nat.cast_one, one_mul] at hdiv
    change mixedDeg4 csY C {3} ≤ mixedDeg4 csY S (insert 2 {3}) at hdiv
    rw [hcur, hY3] at hdiv
    simpa [show insert (2 : Fin 4) ({3} : Finset (Fin 4)) = {2, 3} by decide] using hdiv
  have hd_le_S : (d : ℚ) ≤ mixedDeg4 csU S {2, 3} := hd_le_C.trans hCU_le
  have ha_le_S : (a : ℚ) ≤ mixedDeg4 csY S {2, 3} := ha_le_C.trans hCY_le
  have hR0_cap : HasCap4 R0 ((d, 0, 0, 0), a) := by
    intro m hm
    have hm0 : m 0 ≤ d := by dsimp only [d]; rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 0) hm
    have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero ((by rw [MvPolynomial.degreeOf_eq_sup] at hR0_1; exact (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1) hm).trans (le_of_eq hR0_1)))
    have hm2 : m 2 = 0 := Nat.eq_zero_of_le_zero ((by rw [MvPolynomial.degreeOf_eq_sup] at hR0_2; exact (Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm).trans (le_of_eq hR0_2)))
    have hm3 : m 3 ≤ a := by dsimp only [a]; rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
    simp only [Support4Cap, Set.mem_ofPred_eq]
    omega
  exact ⟨R0,hR0_S,hR0_irr,hR0_1,hR0_2,hd_pos,hd_le_S,ha_le_S,hR0_cap⟩

/-- **Algebraic-`Y` Surface Bound (`algY_surface_count`):**
If `S` is a non-vertical 2D prime (`z` free) on which `Y` is algebraic over `K_X(z)` (`∃ R ≠ 0 ∈ S`
depending only on `(Y, z)`), and `mixedDeg4 csY S {2, 3} < p7000` (with `csY 2 = J0Class4`, `csY 3 = Y0Class4`,
`csU 2 = J0Class4`, `csU 3 = UClass4`), then shifts on `S` cost at most
`mixedDeg4 csY S {2, 3} + p7000 * mixedDeg4 csU S {2, 3}`. -/
theorem algY_surface_count {u del} (M : P1.ModelAt 35579 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1 ≤ M.overhead)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    {csY csU : Fin 4 → Class4}
    (hcY : CoversCoords4 csY) (hchY : ∀ j, Chamber4 (csY j).1)
    (hcovY : leClass4 unitClass4 (addClass4 (csY 1) (addClass4 (csY 2) (csY 0))))
    (hY2 : csY 2 = J0Class4) (hY3 : csY 3 = Y0Class4)
    (hcU : CoversCoords4 csU) (hchU : ∀ j, Chamber4 (csU j).1)
    (hcovU : leClass4 unitClass4 (addClass4 (csU 1) (addClass4 (csU 2) (csU 0))))
    (hU2 : csU 2 = J0Class4) (hU3 : csU 3 = UClass4)
    {S : Ideal Poly4} (hP : S.IsPrime) (hdim : DimLE4 S 2) (hnd1 : ¬ DimLE4 S 1)
    (hdomZ : ∀ g : Polynomial BaseField, g ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) g ∉ S)
    {R : Poly4} (hRne : R ≠ 0) (hRinS : R ∈ S) (hR1 : R.degreeOf 1 = 0) (hR2 : R.degreeOf 2 = 0)
    (hguard : mixedDeg4 csY S {2, 3} < (p7000 : ℚ))
    {Γ_S : Finset K} (hsub : Γ_S ⊆ Γ)
    (honS : ∀ γ ∈ Γ_S, S ≤ pointKer4 (jetPoint M F γ)) :
    (Γ_S.card : ℚ) ≤ mixedDeg4 csY S {2, 3} + (p7000 : ℚ) * mixedDeg4 csU S {2, 3} := by
  classical
  obtain ⟨R0,hR0_S,hR0_irr,_,_,_,hd_le_S,ha_le_S,hR0_cap⟩ :=
    algY_equation hcY hchY hcovY hY2 hY3 hcU hchU hcovU hU2 hU3
      hP hdim hnd1 hdomZ hRne hRinS hR1 hR2
  let d := R0.degreeOf 0
  let a := R0.degreeOf 3
  have ha_lt : a < p7000 := by exact_mod_cast ha_le_S.trans_lt hguard
  have hcount := moving_value_count M F hlo Dpole hres ha_lt hR0_irr.ne_zero hR0_cap hsub
    (fun γ hγ => RingHom.mem_ker.mp (honS γ hγ hR0_S))
  have hcount_q : (Γ_S.card : ℚ) ≤ (a : ℚ) + (p7000 : ℚ) * (d : ℚ) := by exact_mod_cast hcount
  have hp0 : (0 : ℚ) ≤ (p7000 : ℚ) := Nat.cast_nonneg _
  nlinarith

end
end Koala7000.StaticDiff

