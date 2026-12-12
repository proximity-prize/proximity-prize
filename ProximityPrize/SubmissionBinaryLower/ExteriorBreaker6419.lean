import ProximityPrize.SubmissionBinaryLower.ExteriorPricedCapture6411
import ProximityPrize.SubmissionBinaryLower.ReceiverNativeChart6411
import ProximityPrize.SubmissionBinaryLower.ExteriorTestsToLocator6411
import ProximityPrize.SubmissionBinaryLower.ReceiverNativeUnits6411
set_option Elab.async false

/-! ### `JetCap1` Exterior Structural Breaker (`64.19+`):
Proves `JetCap1 p n` (`n + i < j → (p.coeff j).coeff i = 0`) for the graded shear resultant
at exterior common roots of `((F.coeff 1).coeff 4)` and its derivative, cutting the imposed
exterior test slope in half again from `4*h` (`JetCap2`) to `2*h` (`j ≤ J + 3*s + 2*h`)
with the exact same intercept `J + 3*s`. -/

namespace ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker

open Polynomial
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401Params
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open B6402LocatorDivision B6402LocatorOrder B6402FibreSlice B6402ExceptionalSystem
open B6402ExceptionalFibres B6402ExceptionalSupport B6402HardFactor
open B6407HomogeneousShear B6407GradedShear B6407MixedGradedShear B6407MixedRegular B6407ScaledShearPullback B6402QuotientSpace
open B6407NativeLabelAssembly B6407NativePlace B6407Table4Common B6407ZeroMiddle
open ReceiverExteriorJets6411 P64LineOrder P64Caps.Weighted BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index

section ExteriorTestsSlope2

variable {K₀ : Type} [Field K₀] [CharP K₀ 2]
variable {w W s q T : ℕ}

abbrev ExteriorTests2 (b J s cap deg : ℕ) :=
  Σ h : Fin b, Fin (J + 3 * s + 2 * h.val + 1) × Fin (cap + 1) × Fin deg

noncomputable def exteriorTests2 (F : ContactPoly (Polynomial K₀)) (rho : K₀[X]) (b J cap : ℕ) :
    Global K₀ w W s q T →ₗ[K₀] (ExteriorTests2 b J s cap rho.natDegree → K₀) :=
  LinearMap.pi fun ⟨h, j, l, i⟩ =>
    (lcoeff K₀ i.val).comp ((modByMonicHom rho).comp ((hasseDeriv (2 * h.val)).comp
      (((lcoeff (Polynomial K₀) l.val).restrictScalars K₀).comp (Polynomial.Bivariate.swap.toLinearMap.comp
        (((lcoeff (Polynomial (Polynomial K₀)) j.val).restrictScalars K₀).comp (nativeResMap6411 F))))))

theorem exteriorTests2_dvd (F : ContactPoly (Polynomial K₀)) (rho : K₀[X]) (hm : rho.Monic)
    (b J cap : ℕ) (u : Global K₀ w W s q T) (hu : exteriorTests2 F rho b J cap u = 0)
    {h j l : ℕ} (hh : h < b) (hj : j ≤ J + 3 * s + 2 * h) (hl : l ≤ cap) :
    rho ∣ hasseDeriv (2 * h) ((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l) := by
  by_cases one : rho = 1
  · rw [one]; exact one_dvd _
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  ext i
  rw [coeff_zero]
  by_cases hi : i < rho.natDegree
  · exact congrFun hu ⟨⟨h, hh⟩, ⟨j, Nat.lt_succ_of_le hj⟩, ⟨l, by omega⟩, ⟨i, hi⟩⟩
  · exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ hm one).trans_le (by omega))

theorem exteriorTests2_root {L₀ : Type*} [Field L₀] (e : K₀ →+* L₀)
    (F : ContactPoly (Polynomial K₀)) (rho : K₀[X]) (hm : rho.Monic) (b J cap : ℕ)
    (u : Global K₀ w W s q T) (hu : exteriorTests2 F rho b J cap u = 0)
    {h j l : ℕ} (hh : h < b) (hj : j ≤ J + 3 * s + 2 * h) (hl : l ≤ cap)
    {x : L₀} (hx : (rho.map e).eval x = 0) :
    (taylor x ((((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l)).map e)).coeff (2 * h) = 0 := by
  obtain ⟨v, hv⟩ := exteriorTests2_dvd F rho hm b J cap u hu hh hj hl
  rw [taylor_coeff, hasseDeriv_map, hv, Polynomial.map_mul, eval_mul, hx, zero_mul]

theorem exteriorTests2_card (b J s cap deg : ℕ) :
    Fintype.card (ExteriorTests2 b J s cap deg) =
    (∑ h : Fin b, (J + 3 * s + 2 * h.val + 1)) * (cap + 1) * deg := by
  simp only [ExteriorTests2, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  simp only [Finset.sum_mul, Nat.mul_assoc]

private theorem exterior_swap_coeff2 {R : Type*} [CommRing R] (P : Polynomial R[X]) (a b : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff a).coeff b = (P.coeff b).coeff a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add u v hu hv => simp only [map_add, Polynomial.map_add, coeff_add, hu, hv]
    | monomial i c =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial, Finsupp.single_apply]
      by_cases a = i <;> by_cases b = j <;> simp [*, eq_comm]

theorem exteriorTests2_low {L₀ : Type} [Field L₀] [CharP L₀ 2] {H : ℕ}
    (e : K₀ →+* L₀) (F : ContactPoly (Polynomial K₀)) (rho : K₀[X]) (hr : rho.Monic)
    (b J : ℕ) (u : Global K₀ w W s q T) (hw : 0 < w) (height : B6402MixedDegree.mixed q F ≤ H)
    (hu : exteriorTests2 F rho b J (T + s * H) u = 0) {x : L₀} (hx : (rho.map e).eval x = 0)
    {h j : ℕ} (hh : h < b) (hj : j ≤ J + 3 * s + 2 * h) :
    ((lineShiftHom x 0 (liftExterior6411 e (resultant F (source q T u) 1 s))).coeff j).coeff (2 * h) = 0 := by
  ext l
  rw [coeff_zero, exterior_shift_coord6411]
  by_cases good : l ≤ T + s * H
  · exact exteriorTests2_root e F rho hr b J (T + s * H) u hu hh hj good hx
  · have hz : (Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l = 0 := by
      ext a
      rw [coeff_zero, exterior_swap_coeff2]
      by_contra ne
      have z := B6402RegularSystem.resultant_weight F (source q T u) q H T s height
        (source_bounds hw u).2.2.2 a j l ne
      simp only [zero_mul, zero_add, one_mul] at z
      omega
    rw [hz, Polynomial.map_zero, map_zero, coeff_zero]

end ExteriorTestsSlope2

section TightJetCap1

private def JetCap1 {R : Type*} [CommRing R] (p : R[X][X]) (n : ℕ) : Prop :=
  ∀ (i j : ℕ), n + i < j → (p.coeff j).coeff i = 0

private theorem jet1_add {R : Type*} [CommRing R] {p q : R[X][X]} {n : ℕ}
    (hp : JetCap1 p n) (hq : JetCap1 q n) : JetCap1 (p + q) n := by
  intro i j e; simp only [coeff_add, hp i j e, hq i j e, zero_add]

private theorem jet1_mul {R : Type*} [CommRing R] {p q : R[X][X]} {m n : ℕ}
    (hp : JetCap1 p m) (hq : JetCap1 q n) : JetCap1 (p * q) (m + n) := by
  intro i j e
  rw [coeff_mul, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro ab hab
  have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro xy hxy
  have eq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  by_cases h : m + xy.1 < ab.1
  · rw [hp _ _ h, zero_mul]
  · rw [hq _ _ (by omega), mul_zero]

private theorem jet1_pow {R : Type*} [CommRing R] {p : R[X][X]} {n : ℕ}
    (hp : JetCap1 p n) (k : ℕ) : JetCap1 (p ^ k) (k * n) := by
  induction k with
  | zero =>
    intro i j hj
    have pos : j ≠ 0 := by omega
    have e : (1 : R[X][X]).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by simpa using Nat.pos_of_ne_zero pos)
    rw [pow_zero, e, coeff_zero]
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact jet1_mul ih hp

private theorem jet1_mono {R : Type*} [CommRing R] {p : R[X][X]} {m n : ℕ}
    (hp : JetCap1 p m) (h : m ≤ n) : JetCap1 p n := by
  intro i j e; exact hp _ _ (by omega)

private theorem jet1_constant {R : Type*} [CommRing R] (p : R[X]) : JetCap1 (C p : R[X][X]) 0 := by
  intro i j h
  have e : j ≠ 0 := by omega
  simp [coeff_C, e]

private theorem jet1_Y {R : Type*} [CommRing R] : JetCap1 (X : R[X][X]) 1 := by
  intro i j h
  have e : j ≠ 1 := by omega
  simp [coeff_X, Ne.symm e]

private theorem jet1_sum {R ι : Type*} [CommRing R] (s : Finset ι) (p : ι → R[X][X]) (n : ℕ)
    (h : ∀ a ∈ s, JetCap1 (p a) n) : JetCap1 (∑ a ∈ s, p a) n := by
  intro i j b
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_eq_zero (fun a ha => h a ha i j b)

private theorem jet1_scored_block {R : Type*} [CommRing R] (A B₁ lin : R[X][X]) (c : R[X])
    (J s d e k : ℕ) (free : JetCap1 A 4) (slope : JetCap1 B₁ 2) (shear : JetCap1 lin 3)
    (edge : e = d - J) (grade : d ≤ J + s) (kr : k + e ≤ s) (kn : k + e ≤ d) :
    JetCap1 (C c * lin ^ e * A ^ k * B₁ ^ (s - e - k) * (X : R[X][X]) ^ (d - e - k)) (J + 3 * s) := by
  have h := jet1_mul (jet1_mul (jet1_mul (jet1_mul (jet1_constant c) (jet1_pow shear e))
    (jet1_pow free k)) (jet1_pow slope (s - e - k))) (jet1_pow jet1_Y (d - e - k))
  apply jet1_mono h
  simp only [zero_add, Nat.mul_one]
  omega

private theorem padded_mul1 {R : Type*} [CommRing R] (F G H : R[X]) (n m : ℕ)
    (hn : G.natDegree ≤ n) (hm : H.natDegree ≤ m) (hf : F.natDegree ≤ 1) :
    resultant F (G * H) 1 (n + m) = resultant F G 1 n * resultant F H 1 m := by
  let g := G.natDegree
  let h := H.natDegree
  have nr : n = g + (n - g) := by dsimp only [g]; omega
  have mr : m = h + (m - h) := by dsimp only [h]; omega
  have lhs : n + m = (g + h) + ((n - g) + (m - h)) := by dsimp only [g, h]; omega
  have mul := resultant_mul_right F G H 1 hf
  rw [lhs, resultant_add_right_deg _ _ _ _ _ natDegree_mul_le, mul]
  rw [nr, resultant_add_right_deg _ _ _ _ _ (by rfl : G.natDegree ≤ g)]
  rw [mr, resultant_add_right_deg _ _ _ _ _ (by rfl : H.natDegree ≤ h)]
  simp only [← nr, ← mr, pow_add]
  ring

private theorem padded_pow1 {R : Type*} [CommRing R] (F H : R[X]) (n : ℕ)
    (hH : H.natDegree ≤ 1) (hf : F.natDegree ≤ 1) :
    resultant F (H ^ n) 1 n = (resultant F H 1 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, padded_mul1 F (H ^ n) H n 1 ((natDegree_pow_le_of_le n hH).trans (by simp)) hH hf,
      ih, pow_succ]

private theorem diagonal_coeff1 {R : Type*} [CommRing R] (G : R[X][X]) (d k : ℕ) (h : Homogeneous d G) :
    G.coeff k = C ((G.coeff k).coeff (d - k)) * X ^ (d - k) := by
  rw [C_mul_X_pow_eq_monomial]
  apply Polynomial.ext
  intro j
  by_cases e : j = d - k
  · subst j; simp
  · rw [coeff_monomial, Finsupp.single_apply, if_neg (Ne.symm e), h _ _ (by omega)]

private theorem diagonal_vanish1 {R : Type*} [CommRing R] (G : R[X][X]) (d k : ℕ)
    (h : Homogeneous d G) (dk : d < k) : G.coeff k = 0 := by
  apply Polynomial.ext
  intro j
  rw [h _ _ (by omega), coeff_zero]

private theorem mapped_homogeneous1 {R B : Type*} [CommRing R] [CommRing B] (φ : R →+* B)
    (G : R[X][X]) (d : ℕ) (h : Homogeneous d G) : Homogeneous d (G.map (Polynomial.mapRingHom φ)) := by
  intro k j e
  simp only [coeff_map, Polynomial.coe_mapRingHom, h k j e, map_zero]

private theorem res_mapped_shear1 {R : Type*} [CommRing R] [CharP R 2] (F : R[X][X][X])
    (a b : R[X]) : resultant F (nativeLinear a b) 1 1 = C a * F.coeff 0 + C b * X * F.coeff 1 := by
  rw [resultant_deg1_char2]
  simp [Finset.sum_range_succ, nativeLinear, coeff_mul_X, add_comm]

private theorem mapped_line1 {R B : Type*} [CommRing R] [CommRing B] (φ : R →+* B) (a b : R) :
    (nativeLinear a b).map (Polynomial.mapRingHom φ) = nativeLinear (φ a) (φ b) := by
  simp only [nativeLinear, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.coe_mapRingHom]

private theorem resolved_graded_jets1 {R : Type*} [CommRing R] [CharP R 2]
    (F G : R[X][X][X]) (a b : R[X]) (J s d e : ℕ)
    (linear : F.natDegree ≤ 1) (gdeg : G.natDegree ≤ s - e) (graded : Homogeneous (d - e) G)
    (ee : e = d - J) (es : e ≤ s) (ds : d ≤ J + s)
    (free : JetCap1 (F.coeff 0) 4) (slope : JetCap1 (F.coeff 1) 2)
    (shear : JetCap1 (C a * F.coeff 0 + C b * X * F.coeff 1) 3) :
    JetCap1 (resultant F (nativeLinear a b ^ e * G) 1 s) (J + 3 * s) := by
  classical
  let lin := nativeLinear a b
  have ldeg : lin.natDegree ≤ 1 := by
    dsimp only [lin, nativeLinear]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · rw [natDegree_C]; decide
  have lp : (lin ^ e).natDegree ≤ e := (natDegree_pow_le_of_le e ldeg).trans (by simp)
  change JetCap1 (resultant F (lin ^ e * G) 1 s) _
  have h := padded_mul1 F (lin ^ e) G e (s - e) lp gdeg linear
  rw [Nat.add_sub_of_le es] at h
  rw [h, padded_pow1 F lin e ldeg linear, show resultant F lin 1 1 = _ from res_mapped_shear1 F a b,
    resultant_deg1_char2, Finset.mul_sum]
  apply jet1_sum
  intro k hk
  have ks : k ≤ s - e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases dk : k ≤ d - e
  · rw [diagonal_coeff1 G _ _ graded]
    have ej := jet1_scored_block (F.coeff 0) (F.coeff 1) (C a * F.coeff 0 + C b * X * F.coeff 1)
      ((G.coeff k).coeff (d - e - k)) J s d e k free slope shear ee ds (by omega) (by omega)
    convert ej using 1 <;> ring
  · rw [diagonal_vanish1 G _ _ graded (by omega), zero_mul, zero_mul, mul_zero]
    intro i j _; simp

private theorem native_graded_jet1_cap {R F : Type*} [CommRing R] [CharP R 2] [Field F] [CharP F 2]
    (φ : F[X][X] →+* R[X]) (f : R[X][X][X]) (a : F[X][X]) (w W s q T J : ℕ) (hw : 0 < w)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a) → F)
    (linear : f.natDegree ≤ 1) (free : JetCap1 (f.coeff 0) 4) (slope : JetCap1 (f.coeff 1) 2)
    (shear : JetCap1 (C (φ a) * f.coeff 0 + C (φ a.derivative) * X * f.coeff 1) 3) :
    JetCap1 (resultant f ((gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ)) 1 s) (J + 3 * s) := by
  classical
  let Ds := Grades w W s q T J a.natDegree (seedDegree a)
  let r : Ds → ℕ := fun d => cut J d.val.val
  let B (d : Ds) := (gradedSlice a w W s q T J u d).map (Polynomial.mapRingHom φ)
  let H (d : Ds) := nativeLinear (φ a) (φ a.derivative) ^ (r d) * B d
  have term (d : Ds) : JetCap1 (resultant f (H d) 1 s) (J + 3 * s) := by
    obtain ⟨_, sl, _, _⟩ := source_bounds hw
      (B6407GradedShear.extend w (W - tax w a.natDegree J d.val.val) (s - cut J d.val.val) q
        (T - cut J d.val.val * (q + seedDegree a)) (d.val.val - cut J d.val.val) (fun i => u ⟨d, i⟩))
    have gr := diagonal_source hw (fun i => u ⟨d, i⟩)
    change Homogeneous (d.val.val - r d) (gradedSlice a w W s q T J u d) at gr
    change (gradedSlice a w W s q T J u d).natDegree ≤ s - r d at sl
    have rr := d.property.2.1
    change r d ≤ s at rr
    exact resolved_graded_jets1 f (B d) (φ a) (φ a.derivative) J s d.val.val (r d) linear
      (natDegree_map_le.trans sl) (mapped_homogeneous1 φ _ _ gr) rfl rr
      (by dsimp only [r, cut] at rr; omega) free slope shear
  have gs : (gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ) = ∑ d : Ds, H d := by
    change (∑ d : Ds, nativeLinear a a.derivative ^ (r d) * gradedSlice a w W s q T J u d).map _ = _
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, mapped_line1, H, B]
  rw [gs]
  have addRes : resultant f (∑ d : Ds, H d) 1 s = ∑ d : Ds, resultant f (H d) 1 s := by
    simp only [resultant_deg1_char2, finsetSum_coeff, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [addRes]
  exact jet1_sum _ _ _ (fun d _ => term d)

private theorem chart_zero1 (e : K →+* L) (x : L) (p : K[X][X]) :
    (exteriorChart6411 e x p).coeff 0 = (p.map (Polynomial.mapRingHom e)).eval (C x) := by
  change (taylor (C x) _).coeff 0 = _
  rw [taylor_coeff_zero, Polynomial.coe_mapRingHom]

private theorem chart_one1 (e : K →+* L) (x : L) (p : K[X][X]) :
    (exteriorChart6411 e x p).coeff 1 = (p.derivative.map (Polynomial.mapRingHom e)).eval (C x) := by
  change (taylor (C x) _).coeff 1 = _
  rw [taylor_coeff, hasseDeriv_one, Polynomial.coe_mapRingHom, derivative_map]

private theorem slope_odd_coeffs1 (F : ContactPoly (Polynomial K)) (lin : F.natDegree ≤ 1)
    (inv : contactDeriv F = 0) : (F.coeff 1).coeff 1 = 0 ∧ (F.coeff 1).coeff 3 = 0 := by
  have d := (contact_coefficients F lin inv).1
  have eq0 := congrArg (fun p : BiPoly (Polynomial K) => p.coeff 0) d
  have eq2 := congrArg (fun p : BiPoly (Polynomial K) => p.coeff 2) d
  simp only [coeff_derivative, coeff_zero] at eq0 eq2
  constructor
  · simpa using eq0
  · have cast : ((2 : ℕ) : K[X][X]) + 1 = 1 := by rw [Nat.cast_ofNat, CharTwo.two_eq_zero, zero_add]
    rw [cast, mul_one] at eq2
    exact eq2

theorem source_exterior_high_jetcap1 (e : K →+* L) (x : L) (F : ContactPoly (Polynomial K))
    (d : K[X][X]) (red : IsReduced ((F.coeff 1).coeff 4) d)
    (lin : F.natDegree ≤ 1) (inv : contactDeriv F = 0) (f0 : (F.coeff 0).natDegree ≤ 5)
    (f1 : (F.coeff 1).natDegree ≤ 4) (mid : (F.coeff 1).coeff 2 = 0)
    (van : ((((F.coeff 1).coeff 4).map (Polynomial.mapRingHom e)).eval (C x)) = 0 ∧
           (((F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom e)).eval (C x) = 0 ∧
           (d.map (Polynomial.mapRingHom e)).eval (C x) = 0)
    (w W s q T J : ℕ) (hw : 1 < w) (u : Global K w W s q T)
    (cap : (changedOrdinate (shearRatio d) (source q T u)).natDegree ≤ J) :
    JetCap1 ((resultant F (source q T u) 1 s).map (exteriorChart6411 e x)) (J + 3 * s) := by
  let φ := exteriorChart6411 e x
  let f := F.map (Polynomial.mapRingHom φ)
  have Fcoef0 (k n : ℕ) : ((f.coeff k).coeff n).coeff 0 =
      ((((F.coeff k).coeff n).map (Polynomial.mapRingHom e)).eval (C x)) := by
    simp only [f, coeff_map, Polynomial.coe_mapRingHom, φ, chart_zero1]
  have Fcoef1 (k n : ℕ) : ((f.coeff k).coeff n).coeff 1 =
      ((((F.coeff k).coeff n).derivative.map (Polynomial.mapRingHom e)).eval (C x)) := by
    simp only [f, coeff_map, Polynomial.coe_mapRingHom, φ, chart_one1]
  have top (k : ℕ) : (f.coeff k).natDegree ≤ (F.coeff k).natDegree := by
    change ((F.map (Polynomial.mapRingHom φ)).coeff k).natDegree ≤ _
    simp only [coeff_map, Polynomial.coe_mapRingHom]
    exact natDegree_map_le
  obtain ⟨one, three⟩ := slope_odd_coeffs1 F lin inv
  have fa (j : ℕ) (small : 4 < j) : ((f.coeff 0).coeff j).coeff 0 = 0 := by
    by_cases h : 5 < j
    · rw [coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt h)), coeff_zero]
    · have z : j = 5 := by omega
      rw [z, Fcoef0, contact_leading F lin inv]
      exact van.2.1
  have fb0 (j : ℕ) (small : 0 < j) : ((f.coeff 1).coeff j).coeff 0 = 0 := by
    by_cases h : 4 < j
    · rw [coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt h)), coeff_zero]
    · rw [Fcoef0]
      have cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases cases with rfl | rfl | rfl | rfl
      · simp [one]
      · simp [mid]
      · simp [three]
      · exact van.1
  have fb1 (j : ℕ) (small : 0 < j) : ((f.coeff 1).coeff j).coeff 1 = 0 := by
    by_cases h : 4 < j
    · rw [coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt h)), coeff_zero]
    · rw [Fcoef1]
      have cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases cases with rfl | rfl | rfl | rfl
      · simp [one]
      · simp [mid]
      · simp [three]
      · exact van.2.1
  have capA : JetCap1 (f.coeff 0) 4 := by
    intro i j hj
    cases i with
    | zero => exact fa j (by omega)
    | succ i' =>
      rw [coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt (by omega))), coeff_zero]
  have capB : JetCap1 (f.coeff 1) 2 := by
    intro i j hj
    match i with
    | 0 => exact fb0 j (by omega)
    | 1 => exact fb1 j (by omega)
    | i' + 2 =>
      rw [coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt (by omega))), coeff_zero]
  have den0 : (φ d).coeff 0 = 0 := (chart_zero1 e x d).trans van.2.2
  have capLin : JetCap1 (C (φ d) * f.coeff 0 + C (φ d.derivative) * X * f.coeff 1) 3 := by
    apply jet1_add
    · intro i j hj
      rw [coeff_C_mul]
      match i with
      | 0 => rw [mul_coeff_zero, den0, zero_mul]
      | 1 =>
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
        simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, den0, zero_mul, zero_add, fa j (by omega), mul_zero]
      | i' + 2 =>
        rw [coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt (by omega))), mul_zero, coeff_zero]
    · exact jet1_mono (jet1_mul (jet1_mul (jet1_constant (φ d.derivative)) jet1_Y) capB) (by decide)
  obtain ⟨ci, cs, cw, ct⟩ := source_bounds (show 0 < w by omega) u
  obtain ⟨v, ve⟩ := gradedSource_complete red.1 red.2.1 w W s q T J hw (source q T u) ci cw cs ct cap
  have bound := native_graded_jet1_cap φ f d w W s q T J (by omega) v (natDegree_map_le.trans lin) capA capB capLin
  rw [ve] at bound
  have eq := resultant_map_map (R := BiPoly (Polynomial K)) (S := BiPoly (Polynomial L))
    F (source q T u) 1 s (Polynomial.mapRingHom (exteriorChart6411 e x))
  exact (congrArg (fun p : L[X][X][X] => JetCap1 p (J + 3 * s)) eq).mp bound

end TightJetCap1

section DescentAndCapture

private theorem exterior_factorization_jetcap1 (r : K[X]) (mon : r.Monic)
    (simple : ∀ x : L, (r.map jK).rootMultiplicity x ≤ 1) :
    r.map jK = ∏ x ∈ (r.map jK).roots.toFinset, (X - C x) := by
  classical
  let p := r.map jK
  have nd : p.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr (by
    intro x
    rw [count_roots]; exact simple x)
  change p = (p.roots.toFinset.val.map (fun x : L => X - C x)).prod
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr nd]
  exact (IsAlgClosed.splits p).eq_prod_roots_of_monic (mon.map _)

private theorem shift_chart_spatial_jetcap1 (x : L) (Q : BiPoly (Polynomial K)) (n j : ℕ) :
    ((lineShiftHom x 0 (liftExterior6411 jK Q)).coeff j).coeff n =
    ((Q.map (exteriorChart6411 jK x)).coeff j).coeff n := by
  apply Polynomial.ext
  intro l
  rw [exterior_shift_coord6411]
  rw [coeff_map]
  change _ = ((taylor (C x) ((Q.coeff j).map (Polynomial.mapRingHom jK))).coeff n).coeff l
  exact (exterior_shift_seed6411 jK (Q.coeff j) x n l).symm

/-- `JetCap1` (`2*h` slope) exterior factor theorem for arbitrary exterior depth `depthE`. -/
theorem native_exterior_factor_jetcap1 {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (den : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) den) (mid : (f.F.coeff 1).coeff 2 = 0)
    (W s T J depthE : ℕ)
    (ρ : K[X]) (mon : ρ.Monic) (simple : ∀ x : L, (ρ.map jK).rootMultiplicity x ≤ 1)
    (root : ∀ x : L, (ρ.map jK).eval x = 0 →
        ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x)) ≠ 0 ∧
        ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x)) = 0 ∧
        (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x) = 0 ∧
        (den.map (Polynomial.mapRingHom jK)).eval (C x) = 0)
    (u : Global K wY W s q T)
    (cap : (changedOrdinate (shearRatio den) (source q T u)).natDegree ≤ J)
    (tests : exteriorTests2 f.F ρ depthE J (T + s * mixed q f.F) u = 0) :
    spatialEmbed6411 (ρ ^ (2 * depthE)) ∣ resultant f.F (source q T u) 1 s := by
  classical
  let G := source q T u
  let Q := resultant f.F G 1 s
  let e := Polynomial.mapRingHom jK
  let FL := mapCPoly e f.F
  let sourceL := mapCPoly e G
  have ci := source_bounds (wY := wY) (by decide) u
  have lin : FL.natDegree ≤ 1 := by
    dsimp only [FL, mapCPoly, Polynomial.coe_mapRingHom]
    exact natDegree_map_le.trans f.slope.le
  have dg : sourceL.natDegree ≤ s := by
    dsimp only [sourceL, mapCPoly, Polynomial.coe_mapRingHom]
    exact natDegree_map_le.trans ci.2.1
  have invF : contactDeriv FL = 0 := by rw [← mapCPoly_contact, f.invariant, map_zero]
  have invG : contactDeriv sourceL = 0 := by
    change contactDeriv (mapCPoly e G) = 0
    rw [← mapCPoly_contact, show contactDeriv G = 0 from ci.1, map_zero]
  have equiv : resultant FL sourceL 1 s = liftExterior6411 jK Q := by
    exact resultant_map_map (R := BiPoly (Polynomial K)) (S := BiPoly (Polynomial L)) f.F G 1 s
      (liftExterior6411 jK)
  have rn : ρ.map jK ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
  apply exterior_divisor_descends6411 jK ρ mon (ρ.map jK).roots.toFinset
    (exterior_factorization_jetcap1 ρ mon simple) depthE
  intro x hx
  have z : (ρ.map jK).eval x = 0 := (mem_roots rn).mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨un, van⟩ := root x z
  have regular : ¬C ((X : L[X][X]) - C (C x)) ∣ FL.coeff 1 := by
    intro hyp
    rw [C_dvd_iff_dvd_coeff] at hyp
    have div := hyp 0
    have zz := dvd_iff_isRoot.mp div
    apply un
    change ((FL.coeff 1).coeff 0).eval (C x) = 0 at zz
    simpa only [FL, mapCPoly, Polynomial.coe_mapRingHom, coeff_map, e] using zz
  have high := source_exterior_high_jetcap1 jK x f.F den red f.slope.le f.invariant (f.degree 0) f.quartic.le mid van
    wY W s q T J (by decide) u cap
  let QL := resultant FL sourceL 1 s
  rw [← equiv]
  apply B6402RegularLocator.locator_of_tests FL sourceL x 0 depthE s QL.natDegree 0 lin dg invF invG regular
  · change QL.natDegree ≤ QL.natDegree + 4 * s; omega
  · intro i j h; omega
  · intro i hi j _ _
    rw [equiv]
    by_cases low : j ≤ J + 3 * s + 2 * i
    · exact exteriorTests2_low jK f.F ρ mon depthE J u (by decide) le_rfl tests z hi low
    · rw [shift_chart_spatial_jetcap1]
      exact high (2 * i) j (by omega)

private theorem exterior_generic_power6419 {K₀ : Type} [Field K₀] [CharP K₀ 2] (n : ℕ) (h : n ≤ 5) :
    Bounds ((X : Fibre K₀) ^ n) 0 5 0 := by
  have o : B6402LocalSupport.Series (locW : LocalPoly (Polynomial K₀)) 0 1 0 :=
    B6402LocalSupport.ordinate
  have b := (o.pow n) 0
  change Bounds (((Polynomial.C (X : Fibre K₀)) ^ n).coeff 0) _ _ _ at b
  rw [← map_pow, coeff_C_zero] at b
  exact b.mono (by simp) (by simpa using h) (by simp)

/-- Cleared exterior interpolation using `ExteriorTests2` (`2*h` slope from `JetCap1`). -/
theorem interpolate_cleared_exterior6419 {K₀ : Type} [Field K₀] [CharP K₀ 2]
    {I₀ R E : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype R] [Fintype E]
    {w W WF s q T H J JB : ℕ}
    (hw : 1 < w) (hs : 1 ≤ s) (hH : H ≤ T) (hJB : W / (w - 1) ≤ JB ∨ J + s ≤ JB)
    (x : I₀ ↪ K₀) (y : I₀ → K₀[X]) (reg : R → I₀) (ex : E → I₀)
    (regularSites : Finset I₀) (depth : ℕ)
    (k m b : I₀ → ℕ) (br : R → ℕ) (be er : E → ℕ)
    (cover : ∀ i ∈ regularSites, ∃ r, reg r = i ∧ br r = depth)
    (mark : ∀ i, b i ≠ 0 →
      (∃ r : R, reg r = i ∧ br r = b i) ∨ (∃ r : E, ex r = i ∧ be r = b i))
    (fc : KerDIdx w WF 1 → K₀[X]) (F : ContactPoly (Polynomial K₀))
    (heq : F = ∑ e, cC (fc e) * kerDBasisPoly e.1) (height : mixed q F ≤ H)
    (irr : Irreducible F) (slope : F.natDegree = 1) (inv : contactDeriv F = 0)
    (fweight : wdeg w F ≤ WF) (hwf : w - 1 ≤ WF)
    (quartic : (F.coeff 1).natDegree = 4)
    (ord : ∀ i, twOrdGE (localized (x i) (y i) fc) (k i))
    (fdeg : ∀ j, (F.coeff j).natDegree ≤ 5)
    (hirrK : Irreducible (liftCRat F))
    (exactOrd : ∀ i, ∃ a b, a + b = k i ∧ twCoeff (localized (x i) (y i) fc) a b ≠ 0)
    (hy : ∀ i, (y i).natDegree ≤ q)
    (d : K₀[X][X]) (dn : d ≠ 0) (dp : (line d d.derivative).IsPrimitive)
    (cap : (changedOrdinate (shearRatio d) F).natDegree = 4)
    (kreg : ∀ r, k (reg r) = 2)
    (regF : ∀ r, evalXAt (F.coeff 1) (x (reg r)) ≠ 0)
    (L₀ : E → Fibre K₀) (db : E → ℕ)
    (hd : ∀ i, db i ≤ JB) (hLne : ∀ i, L₀ i ≠ 0)
    (er5 : ∀ i, er i ≤ 5) (hL : ∀ i, Bounds (L₀ i) 0 (db i) H)
    (exForm : ∀ r, (localized (x (ex r)) (y (ex r)) fc).coeff 0 = (X : Fibre K₀) ^ (er r) * L₀ r)
    (rho : K₀[X]) (pn : rho ≠ 0) (away : ∀ i, rho.eval (x i) ≠ 0) (depthE old : ℕ)
    (wide : W = old + 2 * depthE * rho.natDegree)
    (jetFactor : ∀ u : Global K₀ w W s q T, (changedOrdinate (shearRatio d) (source q T u)).natDegree ≤ J →
      exteriorTests2 F rho depthE J (T + s * H) u = 0 →
      spatialEmbed6411 (rho ^ (2 * depthE)) ∣ resultant F (source q T u) 1 s)
    (surplus : (∑ i, Fintype.card (Seeds (m i) s q T)) +
        (∑ r : R, Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T + s * H))) +
        Fintype.card (ExceptionalRows E s JB T H be) +
        Fintype.card (ExteriorTests2 depthE J s (T + s * H) rho.natDegree) +
        Fintype.card (GradedSlots w (W - wdeg w F) (s - 1) q (T - mixed q F) (J - 4) d.natDegree (seedDegree d)) <
      Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d)) +
        (∑ i, Fintype.card (Seeds (m i - k i) (s - 1) q (T - H))) +
        Fintype.card (ExceptionalColumns E s JB T H be db)) :
    ∃ (Q' : BiPoly (Polynomial K₀)) (excluded : Finset K₀), Q' ≠ 0 ∧ Q'.natDegree ≤ J + 4 * s ∧
      excluded.card ≤ Fintype.card R * H ∧
      (∀ j a, ((Q'.coeff j).coeff a).natDegree ≤ T + s * H) ∧
      weightedSupportDegree Q' w + 2 * depth * regularSites.card ≤ old + s * (WF - (w - 1)) ∧
      (∀ i, resultantOrder (m i) (k i) s ≤
        lineOrd Q' (x i) (y i) + (if i ∈ regularSites then 2 * depth else 0)) ∧
      ∀ z ∉ excluded, ∀ (P : K₀[X]) (fits : Finset I₀), P.natDegree ≤ w → evalContact (evalZContact F z) P = 0 →
        (∀ i, i ∈ fits ↔ P.eval (x i) = (y i).eval z) →
        IsCoprime rho (((evalZContact F z).coeff 1).eval P) →
        old < (∑ i, if i ∈ fits then 2 * m i else 2 * b i) →
        BCHKSSubstitutionVanish.triEval Q' z P = 0 := by
  obtain ⟨u, v, paid, proper, capG, primary, rtests, etests⟩ :=
    interpolate_with_exterior_rows6411 hw hs hH hJB x y hy k m reg ex br (fun r => m (reg r)) be
      fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i => (X : Fibre K₀) ^ er i) L₀ db hd hLne
      (fun i => exterior_generic_power6419 (er i) (er5 i)) hL (exteriorTests2 F rho depthE J (T + s * H)) surplus
  have gs := (source_bounds ((by decide : 0 < 1).trans hw) u).2.1
  have bound : (resultant F (source q T u) 1 s).natDegree ≤ J + 4 * s :=
    B6407GradedShear.native_resultant_cap (R := K₀[X][X]) (F := FractionRing K₀[X][X])
      (shearRatio d) F (source q T u) s J slope gs cap.le capG
  exact cleared_from_exterior6411 hw hs x y reg ex regularSites depth k m b br be er cover mark
    fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v rho pn away (2 * depthE) old wide
    (jetFactor u capG paid) proper bound primary rtests L₀ exForm etests

/-- Large-family exterior locator package with `JetCap1` (`2*h` slope) at arbitrary exterior depth `depthE`. -/
theorem native_exterior_package_jetcap1 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2) (f : Model u₀ u₁ q)
    (window : ResidualWindow f) (geom : B6407SmallGateOrdinary.Geometry f)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ t ∈ S, Nonempty (NativeAt f t (P t) (Az t)))
    {z : K} (hz : z ∈ S) (d : NativeAt f z (P z) (Az z)) (low : LowRepresentative d)
    (mid : d.D.gj 1 = 0) (clean : MiddleStable f z) (den : K[X][X])
    (red : IsReduced ((f.F.coeff 1).coeff 4) den) (large : 1000000 < S.card) :
    ∃ (rho : K[X]), rho ≠ 0 ∧ (∀ i : I, rho.eval (BinaryIRSProfile.domain i) ≠ 0) ∧
      ((denominator (d.D.gj 2)).natDegree ≤ rho.natDegree + d.D.n0 + (nativeFiniteOneSites d.D).card +
        B6407H16Total.nativeExceptional d.D + d.D.n3 + (d.D.W_F - wY + 1 - B6407P0Profile.fitLoad d.D)) ∧
      ∃ (bad : Finset K), bad.card ≤ 10000000000000000 * q ∧
        (∀ t ∈ S, t ∉ bad → IsCoprime rho (((evalZContact f.F t).coeff 1).eval (P t))) ∧
        (∀ W s T J depthE : ℕ,
          ∀ u : Global K wY W s q T,
            (changedOrdinate (shearRatio den) (source q T u)).natDegree ≤ J →
            exteriorTests2 f.F rho depthE J (T + s * mixed q f.F) u = 0 →
            spatialEmbed6411 (rho ^ (2 * depthE)) ∣ resultant f.F (source q T u) 1 s) := by
  classical
  let use (t : K) (ht : t ∈ S) : NativeAt f t (P t) (Az t) :=
    if eq : t = z then eq ▸ d else (native t ht).some
  have anchor : use z hz = d := by simp [use]
  have low' : LowRepresentative (use z hz) := anchor.symm ▸ low
  have mid' : (use z hz).D.gj 1 = 0 := anchor.symm ▸ mid
  obtain ⟨z₁, h₁, sep⟩ := Finset.exists_mem_ne (s := S) (by omega) z
  have upper := window.weightCap
  have ht := window.height
  have qsmall : q ≤ 2 := by omega
  have big : 2 * (f.WF - 5242874) < S.card := by omega
  have many : mixed q f.F + (f.WF - 5242874) / 3 < S.card := by omega
  obtain ⟨r, mon, degree, simple, count, points⟩ :=
    native_exterior_family6411 hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
  rw [anchor] at degree count points
  have gm := d.generic_middle_zero clean mid
  obtain ⟨bad, price, units⟩ := native_exterior_units6411 S P Az use z d gm r mon
    (fun x hx => ⟨(points x hx).2.1, (points x hx).2.2.2.1⟩)
  have dmax := d.D.natDegree_gj_le 2
  change (d.D.gj 2).natDegree ≤ d.D.W_F + 1 - 5242875 at dmax
  rw [d.weight] at dmax
  have dr : r.natDegree ≤ 301620 := by omega
  have cm : r.natDegree * mixed q f.F ≤ 301620 * (40 * q) := Nat.mul_le_mul dr ht.le
  have reserve : 301620 * (40 * q) ≤ 10000000000000000 * q := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right q (by decide)
  refine ⟨r, mon.ne_zero, ?_, count, bad, price.trans (cm.trans reserve), units, ?_⟩
  · intro i zeros
    have mapped : (r.map jK).eval (jK (BinaryIRSProfile.domain i)) = 0 := by rw [eval_map_apply, zeros, map_zero]
    exact (points _ mapped).1 i rfl
  · intro W s T J depthE u cap tests
    exact native_exterior_factor_jetcap1 f den red gm W s T J depthE r mon simple
      (fun x hx => (points x hx).2.2) u cap tests

end DescentAndCapture

end ProximityPrize.SubmissionBinaryLower.B6419ExteriorBreaker
