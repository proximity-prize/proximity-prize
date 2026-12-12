import ProximityPrize.SubmissionBinaryLower.ExteriorNativeCapture6412Wide
import ProximityPrize.SubmissionBinaryLower.ReceiverNativeChart6411
import ProximityPrize.SubmissionBinaryLower.ExteriorTestsToLocator6411
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401ResLineOrd B6401ContactKerD B6401QuotInterp B6407HomogeneousShear B6407GradedShear
open B6402QuotientSpace B6402SeedCoordinates B6402PrimarySystem B6402LocatorDivision B6407MixedRegular
open B6407MixedGradedShear B6407ZeroMiddleHybrid B6401Params B6402HardFactor B6407NativeLabelAssembly
open ReceiverExteriorJets6411
open scoped Classical BigOperators
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index

/-! ### Tight slope-2 exterior jet cap (`JetCap2`): halves exterior test slope from `8*h` to `4*h`. -/

section TightJetCap2

private def JetCap2 {R : Type*} [CommRing R] (p : R[X][X]) (n : ℕ) : Prop :=
  ∀ (i j : ℕ), n + 2 * i < j → (p.coeff j).coeff i = 0

private theorem jet2_add {R : Type*} [CommRing R] {p q : R[X][X]} {n : ℕ}
    (hp : JetCap2 p n) (hq : JetCap2 q n) : JetCap2 (p + q) n := by
  intro i j e; simp only [coeff_add, hp i j e, hq i j e, zero_add]

private theorem jet2_mul {R : Type*} [CommRing R] {p q : R[X][X]} {m n : ℕ}
    (hp : JetCap2 p m) (hq : JetCap2 q n) : JetCap2 (p * q) (m + n) := by
  intro i j e
  rw [coeff_mul, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro ab hab
  have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro xy hxy
  have eq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  by_cases h : m + 2 * xy.1 < ab.1
  · rw [hp _ _ h, zero_mul]
  · rw [hq _ _ (by omega), mul_zero]

private theorem jet2_pow {R : Type*} [CommRing R] {p : R[X][X]} {n : ℕ}
    (hp : JetCap2 p n) (k : ℕ) : JetCap2 (p ^ k) (k * n) := by
  induction k with
  | zero =>
    intro i j hj
    have pos : j ≠ 0 := by omega
    have e : (1 : R[X][X]).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by simpa using Nat.pos_of_ne_zero pos)
    rw [pow_zero, e, coeff_zero]
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact jet2_mul ih hp

private theorem jet2_mono {R : Type*} [CommRing R] {p : R[X][X]} {m n : ℕ}
    (hp : JetCap2 p m) (h : m ≤ n) : JetCap2 p n := by
  intro i j e; exact hp _ _ (by omega)

private theorem jet2_constant {R : Type*} [CommRing R] (p : R[X]) : JetCap2 (C p : R[X][X]) 0 := by
  intro i j h
  have e : j ≠ 0 := by omega
  simp [coeff_C, e]

private theorem jet2_Y {R : Type*} [CommRing R] : JetCap2 (X : R[X][X]) 1 := by
  intro i j h
  have e : j ≠ 1 := by omega
  simp [coeff_X, Ne.symm e]

private theorem jet2_sum {R ι : Type*} [CommRing R] (s : Finset ι) (p : ι → R[X][X]) (n : ℕ)
    (h : ∀ a ∈ s, JetCap2 (p a) n) : JetCap2 (∑ a ∈ s, p a) n := by
  intro i j b
  rw [finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_eq_zero (fun a ha => h a ha i j b)

private theorem jet2_scored_block {R : Type*} [CommRing R] (A B₁ lin : R[X][X]) (c : R[X])
    (J s d e k : ℕ) (free : JetCap2 A 4) (slope : JetCap2 B₁ 0) (shear : JetCap2 lin 2)
    (edge : e = d - J) (grade : d ≤ J + s) (kr : k + e ≤ s) (kn : k + e ≤ d) :
    JetCap2 (C c * lin ^ e * A ^ k * B₁ ^ (s - e - k) * (X : R[X][X]) ^ (d - e - k)) (J + 3 * s) := by
  have h := jet2_mul (jet2_mul (jet2_mul (jet2_mul (jet2_constant c) (jet2_pow shear e))
    (jet2_pow free k)) (jet2_pow slope (s - e - k))) (jet2_pow jet2_Y (d - e - k))
  apply jet2_mono h
  simp only [zero_add, Nat.mul_one, Nat.mul_zero, add_zero]
  omega

private theorem padded_mul2 {R : Type*} [CommRing R] (F G H : R[X]) (n m : ℕ)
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

private theorem padded_pow2 {R : Type*} [CommRing R] (F H : R[X]) (n : ℕ)
    (hH : H.natDegree ≤ 1) (hf : F.natDegree ≤ 1) :
    resultant F (H ^ n) 1 n = (resultant F H 1 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, padded_mul2 F (H ^ n) H n 1 ((natDegree_pow_le_of_le n hH).trans (by simp)) hH hf,
      ih, pow_succ]

private theorem diagonal_coeff2 {R : Type*} [CommRing R] (G : R[X][X]) (d k : ℕ) (h : Homogeneous d G) :
    G.coeff k = C ((G.coeff k).coeff (d - k)) * X ^ (d - k) := by
  rw [C_mul_X_pow_eq_monomial]
  apply Polynomial.ext
  intro j
  by_cases e : j = d - k
  · subst j; simp
  · rw [coeff_monomial, Finsupp.single_apply, if_neg (Ne.symm e), h _ _ (by omega)]

private theorem diagonal_vanish2 {R : Type*} [CommRing R] (G : R[X][X]) (d k : ℕ)
    (h : Homogeneous d G) (dk : d < k) : G.coeff k = 0 := by
  apply Polynomial.ext
  intro j
  rw [h _ _ (by omega), coeff_zero]

private theorem mapped_homogeneous2 {R B : Type*} [CommRing R] [CommRing B] (φ : R →+* B)
    (G : R[X][X]) (d : ℕ) (h : Homogeneous d G) : Homogeneous d (G.map (Polynomial.mapRingHom φ)) := by
  intro k j e
  simp only [coeff_map, Polynomial.coe_mapRingHom, h k j e, map_zero]

private theorem res_mapped_shear2 {R : Type*} [CommRing R] [CharP R 2] (F : R[X][X][X])
    (a b : R[X]) : resultant F (nativeLinear a b) 1 1 = C a * F.coeff 0 + C b * X * F.coeff 1 := by
  rw [resultant_deg1_char2]
  simp [Finset.sum_range_succ, nativeLinear, coeff_mul_X, add_comm]

private theorem mapped_line2 {R B : Type*} [CommRing R] [CommRing B] (φ : R →+* B) (a b : R) :
    (nativeLinear a b).map (Polynomial.mapRingHom φ) = nativeLinear (φ a) (φ b) := by
  simp only [nativeLinear, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.coe_mapRingHom]

private theorem resolved_graded_jets2 {R : Type*} [CommRing R] [CharP R 2]
    (F G : R[X][X][X]) (a b : R[X]) (J s d e : ℕ)
    (linear : F.natDegree ≤ 1) (gdeg : G.natDegree ≤ s - e) (graded : Homogeneous (d - e) G)
    (ee : e = d - J) (es : e ≤ s) (ds : d ≤ J + s)
    (free : JetCap2 (F.coeff 0) 4) (slope : JetCap2 (F.coeff 1) 0)
    (shear : JetCap2 (C a * F.coeff 0 + C b * X * F.coeff 1) 2) :
    JetCap2 (resultant F (nativeLinear a b ^ e * G) 1 s) (J + 3 * s) := by
  classical
  let lin := nativeLinear a b
  have ldeg : lin.natDegree ≤ 1 := by
    dsimp only [lin, nativeLinear]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · rw [natDegree_C]; decide
  have lp : (lin ^ e).natDegree ≤ e := (natDegree_pow_le_of_le e ldeg).trans (by simp)
  change JetCap2 (resultant F (lin ^ e * G) 1 s) _
  have h := padded_mul2 F (lin ^ e) G e (s - e) lp gdeg linear
  rw [Nat.add_sub_of_le es] at h
  rw [h, padded_pow2 F lin e ldeg linear, show resultant F lin 1 1 = _ from res_mapped_shear2 F a b,
    resultant_deg1_char2, Finset.mul_sum]
  apply jet2_sum
  intro k hk
  have ks : k ≤ s - e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases dk : k ≤ d - e
  · rw [diagonal_coeff2 G _ _ graded]
    have ej := jet2_scored_block (F.coeff 0) (F.coeff 1) (C a * F.coeff 0 + C b * X * F.coeff 1)
      ((G.coeff k).coeff (d - e - k)) J s d e k free slope shear ee ds (by omega) (by omega)
    convert ej using 1 <;> ring
  · rw [diagonal_vanish2 G _ _ graded (by omega), zero_mul, zero_mul, mul_zero]
    intro i j _; simp

private theorem native_graded_jet2_cap {R F : Type*} [CommRing R] [CharP R 2] [Field F] [CharP F 2]
    (φ : F[X][X] →+* R[X]) (f : R[X][X][X]) (a : F[X][X]) (w W s q T J : ℕ) (hw : 0 < w)
    (u : GradedSlots w W s q T J a.natDegree (seedDegree a) → F)
    (linear : f.natDegree ≤ 1) (free : JetCap2 (f.coeff 0) 4) (slope : JetCap2 (f.coeff 1) 0)
    (shear : JetCap2 (C (φ a) * f.coeff 0 + C (φ a.derivative) * X * f.coeff 1) 2) :
    JetCap2 (resultant f ((gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ)) 1 s) (J + 3 * s) := by
  classical
  let Ds := Grades w W s q T J a.natDegree (seedDegree a)
  let r : Ds → ℕ := fun d => cut J d.val.val
  let B (d : Ds) := (gradedSlice a w W s q T J u d).map (Polynomial.mapRingHom φ)
  let H (d : Ds) := nativeLinear (φ a) (φ a.derivative) ^ (r d) * B d
  have term (d : Ds) : JetCap2 (resultant f (H d) 1 s) (J + 3 * s) := by
    obtain ⟨_, sl, _, _⟩ := source_bounds hw
      (B6407GradedShear.extend w (W - tax w a.natDegree J d.val.val) (s - cut J d.val.val) q
        (T - cut J d.val.val * (q + seedDegree a)) (d.val.val - cut J d.val.val) (fun i => u ⟨d, i⟩))
    have gr := diagonal_source hw (fun i => u ⟨d, i⟩)
    change Homogeneous (d.val.val - r d) (gradedSlice a w W s q T J u d) at gr
    change (gradedSlice a w W s q T J u d).natDegree ≤ s - r d at sl
    have rr := d.property.2.1
    change r d ≤ s at rr
    exact resolved_graded_jets2 f (B d) (φ a) (φ a.derivative) J s d.val.val (r d) linear
      (natDegree_map_le.trans sl) (mapped_homogeneous2 φ _ _ gr) rfl rr
      (by dsimp only [r, cut] at rr; omega) free slope shear
  have gs : (gradedSource a w W s q T J u).map (Polynomial.mapRingHom φ) = ∑ d : Ds, H d := by
    change (∑ d : Ds, nativeLinear a a.derivative ^ (r d) * gradedSlice a w W s q T J u d).map _ = _
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, mapped_line2, H, B]
  rw [gs]
  have addRes : resultant f (∑ d : Ds, H d) 1 s = ∑ d : Ds, resultant f (H d) 1 s := by
    simp only [resultant_deg1_char2, finsetSum_coeff, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [addRes]
  exact jet2_sum _ _ _ (fun d _ => term d)

private theorem chart_zero2 (e : K →+* L) (x : L) (p : K[X][X]) :
    (exteriorChart6411 e x p).coeff 0 = (p.map (Polynomial.mapRingHom e)).eval (C x) := by
  change (taylor (C x) _).coeff 0 = _
  rw [taylor_coeff_zero, Polynomial.coe_mapRingHom]

private theorem chart_one2 (e : K →+* L) (x : L) (p : K[X][X]) :
    (exteriorChart6411 e x p).coeff 1 = (p.derivative.map (Polynomial.mapRingHom e)).eval (C x) := by
  change (taylor (C x) _).coeff 1 = _
  rw [taylor_coeff, hasseDeriv_one, Polynomial.coe_mapRingHom, derivative_map]

private theorem slope_odd_coeffs2 (F : ContactPoly (Polynomial K)) (lin : F.natDegree ≤ 1)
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

private theorem source_exterior_high_tight (e : K →+* L) (x : L) (F : ContactPoly (Polynomial K))
    (d : K[X][X]) (red : IsReduced ((F.coeff 1).coeff 4) d)
    (lin : F.natDegree ≤ 1) (inv : contactDeriv F = 0) (f0 : (F.coeff 0).natDegree ≤ 5)
    (f1 : (F.coeff 1).natDegree ≤ 4) (mid : (F.coeff 1).coeff 2 = 0)
    (van : ((((F.coeff 1).coeff 4).map (Polynomial.mapRingHom e)).eval (C x)) = 0 ∧
           (((F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom e)).eval (C x) = 0 ∧
           (d.map (Polynomial.mapRingHom e)).eval (C x) = 0)
    (w W s q T J : ℕ) (hw : 1 < w) (u : Global K w W s q T)
    (cap : (changedOrdinate (shearRatio d) (source q T u)).natDegree ≤ J) :
    JetCap2 ((resultant F (source q T u) 1 s).map (exteriorChart6411 e x)) (J + 3 * s) := by
  let φ := exteriorChart6411 e x
  let f := F.map (Polynomial.mapRingHom φ)
  have Fcoef0 (k n : ℕ) : ((f.coeff k).coeff n).coeff 0 =
      ((((F.coeff k).coeff n).map (Polynomial.mapRingHom e)).eval (C x)) := by
    simp only [f, coeff_map, Polynomial.coe_mapRingHom, φ, chart_zero2]
  have Fcoef1 (k n : ℕ) : ((f.coeff k).coeff n).coeff 1 =
      ((((F.coeff k).coeff n).derivative.map (Polynomial.mapRingHom e)).eval (C x)) := by
    simp only [f, coeff_map, Polynomial.coe_mapRingHom, φ, chart_one2]
  have top (k : ℕ) : (f.coeff k).natDegree ≤ (F.coeff k).natDegree := by
    change ((F.map (Polynomial.mapRingHom φ)).coeff k).natDegree ≤ _
    simp only [coeff_map, Polynomial.coe_mapRingHom]
    exact natDegree_map_le
  obtain ⟨one, three⟩ := slope_odd_coeffs2 F lin inv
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
  have fb1 (j : ℕ) (small : 2 < j) : ((f.coeff 1).coeff j).coeff 1 = 0 := by
    by_cases h : 4 < j
    · rw [coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt h)), coeff_zero]
    · rw [Fcoef1]
      have cases : j = 3 ∨ j = 4 := by omega
      rcases cases with rfl | rfl
      · simp [three]
      · exact van.2.1
  have capA : JetCap2 (f.coeff 0) 4 := by
    intro i j hj
    cases i with
    | zero => exact fa j (by omega)
    | succ i' =>
      rw [coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt (by omega))), coeff_zero]
  have capB : JetCap2 (f.coeff 1) 0 := by
    intro i j hj
    match i with
    | 0 => exact fb0 j (by omega)
    | 1 => exact fb1 j (by omega)
    | i' + 2 =>
      rw [coeff_eq_zero_of_natDegree_lt ((top 1).trans_lt (f1.trans_lt (by omega))), coeff_zero]
  have den0 : (φ d).coeff 0 = 0 := (chart_zero2 e x d).trans van.2.2
  have capLin : JetCap2 (C (φ d) * f.coeff 0 + C (φ d.derivative) * X * f.coeff 1) 2 := by
    apply jet2_add
    · intro i j hj
      rw [coeff_C_mul]
      match i with
      | 0 => rw [mul_coeff_zero, den0, zero_mul]
      | 1 =>
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
        simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, den0, zero_mul, zero_add, fa j (by omega), mul_zero]
      | i' + 2 =>
        rw [coeff_eq_zero_of_natDegree_lt ((top 0).trans_lt (f0.trans_lt (by omega))), mul_zero, coeff_zero]
    · exact jet2_mono (jet2_mul (jet2_mul (jet2_constant (φ d.derivative)) jet2_Y) capB) (by decide)
  obtain ⟨ci, cs, cw, ct⟩ := source_bounds (show 0 < w by omega) u
  obtain ⟨v, ve⟩ := gradedSource_complete red.1 red.2.1 w W s q T J hw (source q T u) ci cw cs ct cap
  have bound := native_graded_jet2_cap φ f d w W s q T J (by omega) v (natDegree_map_le.trans lin) capA capB capLin
  rw [ve] at bound
  have eq := resultant_map_map (R := BiPoly (Polynomial K)) (S := BiPoly (Polynomial L))
    F (source q T u) 1 s (Polynomial.mapRingHom (exteriorChart6411 e x))
  exact (congrArg (fun p : L[X][X][X] => JetCap2 p (J + 3 * s)) eq).mp bound

end TightJetCap2

private theorem exterior_factorization6411 (r:K[X]) (mon:r.Monic)
    (simple:∀ x:L,(r.map jK).rootMultiplicity x ≤ 1) :
    r.map jK=∏ x∈(r.map jK).roots.toFinset,(X-C x) := by
  classical
  let p:=r.map jK
  have nd:p.roots.Nodup:=Multiset.nodup_iff_count_le_one.mpr (by
    intro x
    rw [count_roots];exact simple x)
  change p=(p.roots.toFinset.val.map (fun x:L=>X-C x)).prod
  rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd]
  exact (IsAlgClosed.splits p).eq_prod_roots_of_monic (mon.map _)

private theorem shift_chart_spatial6411 (x:L) (Q:BiPoly (Polynomial K)) (n j:ℕ) :
    ((lineShiftHom x 0 (liftExterior6411 jK Q)).coeff j).coeff n=
    ((Q.map (exteriorChart6411 jK x)).coeff j).coeff n := by
  apply Polynomial.ext
  intro l
  rw [exterior_shift_coord6411]
  rw [coeff_map]
  change _=((taylor (C x) ((Q.coeff j).map (Polynomial.mapRingHom jK))).coeff n).coeff l
  exact (exterior_shift_seed6411 jK (Q.coeff j) x n l).symm

/-- Low imposed tests (tight `4*i` slope from `JetCap2`), free high jets, and native regularity
produce a full even power `rho^1456` on the entire resultant with only K-valued imposed tests. -/
theorem native_exterior_factor641112Wide {u₀ u₁ : I→K} {q : ℕ} (p:Plan) (f:Model u₀ u₁ q)
    (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (mid:(f.F.coeff 1).coeff 2=0)
    (ρ:K[X]) (mon:ρ.Monic) (simple:∀ x:L,(ρ.map jK).rootMultiplicity x ≤ 1)
    (root:∀ x:L,(ρ.map jK).eval x=0 →
        ((((f.F.coeff 1).coeff 0).map (Polynomial.mapRingHom jK)).eval (C x))≠0 ∧
        ((((f.F.coeff 1).coeff 4).map (Polynomial.mapRingHom jK)).eval (C x))=0 ∧
        (((f.F.coeff 1).coeff 4).derivative.map (Polynomial.mapRingHom jK)).eval (C x)=0 ∧
        (den.map (Polynomial.mapRingHom jK)).eval (C x)=0) :
    NativeExteriorFactor641112Wide p f den ρ := by
  classical
  intro u cap tests
  let W:=spatialCap12Wide p f+1456*ρ.natDegree
  let T:=q*p.seed
  let G:=source q T u
  let Q:=resultant f.F G 1 p.s
  let e:=Polynomial.mapRingHom jK
  let FL:=mapCPoly e f.F
  let sourceL:=mapCPoly e G
  have ci:=source_bounds (wY:=wY) (by decide) u
  have lin : FL.natDegree ≤ 1 := by
    dsimp only [FL,mapCPoly,Polynomial.coe_mapRingHom]
    exact natDegree_map_le.trans f.slope.le
  have dg : sourceL.natDegree ≤ p.s := by
    dsimp only [sourceL,mapCPoly,Polynomial.coe_mapRingHom]
    exact natDegree_map_le.trans ci.2.1
  have invF : contactDeriv FL=0:=by rw [←mapCPoly_contact,f.invariant,map_zero]
  have invG : contactDeriv sourceL=0:=by
    change contactDeriv (mapCPoly e G)=0
    rw [←mapCPoly_contact,show contactDeriv G=0 from ci.1,map_zero]
  have equiv : resultant FL sourceL 1 p.s=liftExterior6411 jK Q := by
    exact resultant_map_map (R:=BiPoly (Polynomial K)) (S:=BiPoly (Polynomial L)) f.F G 1 p.s
      (liftExterior6411 jK)
  have rn : ρ.map jK≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr mon.ne_zero
  apply exterior_divisor_descends6411 jK ρ mon (ρ.map jK).roots.toFinset (exterior_factorization6411 ρ mon simple) 728
  intro x hx
  have z : (ρ.map jK).eval x=0 := (mem_roots rn).mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨un,van⟩:=root x z
  have regular : ¬C ((X:L[X][X])-C (C x))∣FL.coeff 1 := by
    intro hyp
    rw [C_dvd_iff_dvd_coeff] at hyp
    have div := hyp 0
    have zz:=dvd_iff_isRoot.mp div
    apply un
    change ((FL.coeff 1).coeff 0).eval (C x)=0 at zz
    simpa only [FL,mapCPoly,Polynomial.coe_mapRingHom,coeff_map,e] using zz
  have high:=source_exterior_high_tight jK x f.F den red f.slope.le f.invariant (f.degree 0) f.quartic.le mid van
    wY W p.s q T p.J (by decide) u cap
  let QL:=resultant FL sourceL 1 p.s
  rw [←equiv]
  apply B6402RegularLocator.locator_of_tests FL sourceL x 0 728 p.s QL.natDegree 0 lin dg invF invG regular
  · change QL.natDegree ≤ QL.natDegree+4*p.s;omega
  · intro i j h;omega
  · intro i hi j _ _
    rw [equiv]
    by_cases low:j ≤ p.J+3*p.s+4*i
    · exact exteriorTests_low6411 jK f.F ρ mon 728 p.J u (by decide) le_rfl tests z hi low
    · rw [shift_chart_spatial6411]
      exact high (2*i) j (by omega)

#print axioms native_exterior_factor641112Wide
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
