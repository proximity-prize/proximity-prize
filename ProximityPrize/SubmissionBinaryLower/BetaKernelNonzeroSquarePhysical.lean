import ProximityPrize.SubmissionBinaryLower.BandGeometryRep6411
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSquareRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroBoundRows
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareSize6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.nonzeroSquare

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407Table4NonK B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open B6407IntFarkas
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open NonzeroFields
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8900

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] pointA

noncomputable def physicalBase {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (d : NativeNonzeroSquareData S p q r) : ℕ→ℚ
  | 1 => D.W_F
  | 2 => (D.W_F:ℚ)-5242874
  | 3 => (D.n0:ℚ)+D.n1
  | 4 => D.n0
  | 5 => D.n1
  | 6 => D.n3
  | 7 => B6407H16Total.nativeExceptional D
  | 8 => (D.gj 2).natDegree
  | 9 => ((D.gj 1).natDegree:ℚ)-2097152
  | 10 => q.natDegree
  | 11 => (S.R.natDegree:ℚ)-2*S.p.natDegree
  | 12 => max 0 ((spatialDegree (planeValue S):ℚ)-1048575)
  | 13 => spatialDegree d.determinant
  | 14 => spatialDegree d.T
  | 15 => nativeSquarePolarMass d
  | 16 => S.P0.natDegree
  | 17 => S.Q2.natDegree
  | _ => 0

private theorem rat_nonneg {a : ℤ} (h : (0:ℚ)≤a) : 0≤a := by exact_mod_cast h
private theorem rat_pos {a : ℤ} (h : (0:ℚ)<a) : 0<a := by exact_mod_cast h

theorem total_failure {x : ℕ→ℚ} {wf n₀ n₁ n₃ exc : ℤ}
    (w : x 1=wf) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (e : x 7=exc)
    (unpaid : ¬B6407H16Total.EncodedPass wf n₀ n₁ n₃ exc) : PriceFailure x := by
  by_contra h
  apply unpaid
  unfold PriceFailure at h
  push_neg at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold Predicate33 at h₁
  unfold Predicate38 at h₂
  unfold Predicate39 at h₃
  unfold Predicate40 at h₄
  unfold Predicate41 at h₅
  unfold Predicate42 at h₆
  rw [a,b,c,e] at h₁
  rw [w,a,b,c,e] at h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,?_,?_⟩
  · apply rat_nonneg
    push_cast
    linarith only [le_of_not_gt h₁]
  · apply rat_nonneg
    push_cast
    linarith only [le_of_not_gt h₂]
  · intro q hq u
    apply rat_pos
    rcases hq with rfl|rfl <;> cases u <;>
      norm_num [B6407H16Total.encodedMargin] <;> push_cast
    · linarith only [lt_of_not_ge h₃]
    · linarith only [lt_of_not_ge h₄]
    · linarith only [lt_of_not_ge h₅]
    · linarith only [lt_of_not_ge h₆]

theorem native_alphabet_charge {u₀ u₁ : I→K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az)
    (low : GeometricRepresentative n) (window : ResidualWindow f) :
    B6407H16Total.nativeExceptional n.D+3*n.D.n3≤75001 := by
  have e : B6407H16Total.nativeExceptional n.D=(B6407LabelAlphabet.exceptions f).card := by
    unfold B6407H16Total.nativeExceptional B6407LabelAlphabet.exceptions
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,n.orders,n.slopeFibre]
  have a : n.D.n3=(B6407LabelAlphabet.forced f).card := by
    unfold KerD45Data.n3 B6407LabelAlphabet.forced
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,←n.orders]
    have cap := low.orderCap i
    omega
  have ch := window.charge
  unfold B6407LabelAlphabet.charge at ch
  omega

theorem native_plane6410 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az)
    (low : GeometricRepresentative native)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 423870) :
    native.D.W_F + 1 - 5 * wY + 2 * (native.D.n0 + native.D.n1) < 423870 := by
  have cap (i : I) : f.k i ≤ 3 := native.orders ▸ low.orderCap i
  have hs := B6407GateOrdinary.same_counts native cap
  rw [native.weight, hs.1, hs.2.1]
  norm_num [wY]
  omega

/-- Combined `64.19` pure-algebra polar mass + companion bound with `+3 * D.n3`:
- Half 1 (on `T ∩ threeNodes`): `θ x = 1` is impossible because a simple root of `q` gives
  `ord x q' = 0`, contradicting `2 ≤ min (3 + σ x) (θ x + σ x) ≤ ord x q'`. Thus `θ x ≥ 2`
  and `H x = 2 * θ x - 1 ≥ 3`, upgrading `place_row` from `+1` to `+3` on `T ∩ threeNodes`:
    `4 * mass + 3 * |T ∩ threeNodes| + |threeNodes \ T| ≤ 2 * deg(q) + (deg(b) - N) + 7 * l`.
- Half 2 (on `threeNodes \ T`): `ord x (ext d.polar) ≥ 1` (nonneg and odd) and
  `ord x (ext d.determinant) ≥ 1` (since `(X - C x)^4 ∣ p^2 + q*r = (p+q*y)^2 + q*(r+q*y^2)`
  at `k = 3`), so `1 ≤ ord x (ext (planeMap q * d.T))`, giving
    `|threeNodes \ T| ≤ deg(q) + spatialDegree d.T + mass + l`.
Combining `Half 1 + 2 * Half 2` eliminates `|T ∩ threeNodes|` and `|threeNodes \ T|` cleanly:
  `2 * mass + 3 * D.n3 ≤ 4 * deg(q) + 2 * spatialDegree d.T + (deg(b) - N) + 9 * l`. -/
private theorem native_square_polar_mass_combined_n3 {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (d : NativeNonzeroSquareData S p q r) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative) (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative)
    (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative) (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (qd : q.derivative ≠ 0) :
    2 * (nativeSquarePolarMass d : ℤ) + 3 * (D.n3 : ℤ) ≤
      4 * (q.natDegree : ℤ) + 2 * spatialDegree d.T + (((D.gj 1).natDegree : ℤ) - 2097152) +
      9 * ((D.n0 + D.n1 : ℕ) : ℤ) := by
  let L := AlgebraicClosure K
  let G := FractionRing L[X]
  let jK := algebraMap K L
  let ext := extend jK
  let P := ext d.polar
  let T := (ratModel P).denom.roots.toFinset
  let σ (x : L) := -ord x P
  let θ (x : L) := ord x (ext (planeMap q))
  let H (x : L) := ord x (ext (planeMap (D.gj 1))) - ord x (ext (planeMap Ndom))
  let l (x : L) := squarePolarAllowance D x
  let domEmb : I ↪ L := ⟨fun i => jK (BinaryIRSProfile.domain i),
    fun _ _ h => BinaryIRSProfile.domain.injective (jK.injective h)⟩
  let threeNodes : Finset L := ((Finset.univ : Finset I).filter fun i => D.k i = 3).map domEmb
  have hthree_card : threeNodes.card = D.n3 := by
    unfold threeNodes KerD45Data.n3
    rw [Finset.card_map]
    refine Finset.card_bij (fun i _ => i) ?_ (fun _ _ _ _ h => h) ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by have := cap i; omega⟩, rfl⟩
  have nzG : ∀ u : K[X], u ≠ 0 → ext (planeMap u) ≠ 0 := fun u un =>
    (_root_.map_ne_zero ext).mpr (fun z => un ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)))
  have an : ext (planeMap (D.gj 2)) ≠ 0 := nzG _ D.g2_ne_zero
  have bn' : ext (planeMap (D.gj 1)) ≠ 0 := nzG _ bn
  have qn' : ext (planeMap q) ≠ 0 := nzG _ qn
  have mn : ext (planeMap Ndom) ≠ 0 := nzG _ (fun e => by have h := locator_degree; rw [e, natDegree_zero] at h; omega)
  have ln : ext (planeMap (C (Ndom.coeff 1))) ≠ 0 := nzG _ (C_ne_zero.mpr locator_structure.2.1)
  have ab : ext (planeMap (C (Ndom.coeff 1))) * (ext (planeMap (D.gj 2)) * ext (planeMap (D.gj 1))) =
      ext (planeMap Ndom) * (ext (planeMap q)) ^ 2 := by
    simpa only [map_mul, map_pow] using congrArg (fun u : K[X] => ext (planeMap u)) d.q_square
  have sp (x : L) (mem : x ∈ T) : 0 < σ x := by
    have e := (mem_roots (ratModel P).denom_ne_zero).mp (Multiset.mem_toFinset.mp mem)
    have hp := (rootMultiplicity_pos (ratModel P).denom_ne_zero).mpr e
    rw [← neg_ord_eq_denom_mult] at hp; unfold σ; omega
  have total : (∑ x ∈ T, σ x) = (nativeSquarePolarMass d : ℤ) := by
    change (∑ x ∈ T, σ x) = ((ratModel P).denom.natDegree : ℤ)
    rw [← sum_neg_ord_eq_denom_degree P T Finset.Subset.rfl, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun x h => (Int.toNat_of_nonneg (sp x h).le).symm)
  have three_facts (x : L) (hx : x ∈ threeNodes) :
      ord x (ext (planeMap (D.gj 2))) = 1 ∧ 1 ≤ H x ∧ H x = 2 * θ x - 1 ∧ l x = 0 := by
    obtain ⟨i, hi, ix⟩ := Finset.mem_map.mp hx
    have h3 : D.k i = 3 := (Finset.mem_filter.mp hi).2
    have hix : x = jK (BinaryIRSProfile.domain i) := ix.symm
    have hord_a : ord x (ext (planeMap (D.gj 2))) = 1 := by
      rw [hix, extended_polynomial_order, ← eq_rootMultiplicity_map jK.injective]
      exact_mod_cast (B6407HighThreeProfile.order_three_fibre i h3 (primitive i)).2.2.2
    have mo : ord x (ext (planeMap Ndom)) = 1 := square_polar_order_locator x ⟨i, hix⟩
    have hu : ord x (ext (planeMap (C (Ndom.coeff 1)))) = 0 := extended_constant_order x _
    have hrow := congrArg (ord x) ab
    rw [ord_mul x ln (mul_ne_zero an bn'), ord_mul x an bn', hu, zero_add,
      ord_mul x mn (pow_ne_zero 2 qn'), ord_pow x qn', mo, hord_a] at hrow
    have hbs : 1 ≤ ord x (ext (planeMap (D.gj 1))) := by
      rw [hix, extended_polynomial_order, ← eq_rootMultiplicity_map jK.injective]
      have rz := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site (D := D) i (by omega))
      omega
    have hl : l x = 0 := by
      unfold l squarePolarAllowance
      apply ite_eq_right
      intro hm
      obtain ⟨k, km, hk⟩ := Finset.mem_map.mp hm
      have ki : k = i := BinaryIRSProfile.domain.injective (jK.injective (hk.trans hix))
      have := (Finset.mem_filter.mp km).2; rw [ki] at this; omega
    have hH : H x = ord x (ext (planeMap (D.gj 1))) - 1 := by unfold H; rw [mo]
    exact ⟨hord_a, by omega, by change H x = 2 * ord x (ext (planeMap q)) - 1; omega, hl⟩
  -- Helper: simple root of q implies ord x q' = 0
  have simple_root_deriv_zero (x : L) (h1 : θ x = 1) : ord x (ext (planeMap q.derivative)) = 0 := by
    let qL := q.map jK
    have qLn : qL ≠ 0 := (Polynomial.map_ne_zero_iff jK.injective).mpr qn
    have hrm1 : qL.rootMultiplicity x = 1 := by
      have h := extended_polynomial_order x q
      change θ x = ((qL.rootMultiplicity x : ℕ) : ℤ) at h
      omega
    obtain ⟨rL, hrL⟩ : (X - C x) ∣ qL := by
      have hd := pow_rootMultiplicity_dvd qL x
      rw [hrm1, pow_one] at hd; exact hd
    have hndvd : ¬ (X - C x) ∣ rL := by
      intro hdvd
      have hdvd2 : (X - C x) ^ 2 ∣ qL := by
        rw [hrL, sq]; exact mul_dvd_mul_left _ hdvd
      have hle := (le_rootMultiplicity_iff qLn).mpr hdvd2
      omega
    have hreval : rL.eval x ≠ 0 := mt dvd_iff_isRoot.mpr hndvd
    have hdeval : qL.derivative.eval x ≠ 0 := by
      rw [hrL, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
      exact hreval
    rw [extended_polynomial_order, ← derivative_map]
    exact_mod_cast rootMultiplicity_eq_zero hdeval
  -- Half 1: place_row upgraded to +3 on T ∩ threeNodes
  have place_row (x : L) (hx : x ∈ T) :
      2 * (σ x + θ x) + (if x ∈ threeNodes then (3 : ℤ) else 0) ≤
        2 * ord x (ext (planeMap q.derivative)) + max 0 (H x) + 4 * l x := by
    have hpole : ord x P < 0 := neg_pos.mp (sp x hx)
    by_cases h3x : x ∈ threeNodes
    · rw [ite_eq_left h3x]
      obtain ⟨i, hi, ix⟩ := Finset.mem_map.mp h3x
      have h3 : D.k i = 3 := (Finset.mem_filter.mp hi).2
      have hix : x = jK (BinaryIRSProfile.domain i) := ix.symm
      obtain ⟨hord_a, hH1, hHeq, hl0⟩ := three_facts x h3x
      have pn : P ≠ 0 := fun e => by rw [e, square_polar_ord_zero] at hpole; omega
      have mo : ord x (ext (planeMap Ndom)) = 1 := square_polar_order_locator x ⟨i, hix⟩
      have hu : ord x (ext (planeMap (C (Ndom.coeff 1)))) = 0 := extended_constant_order x _
      let a := ext (planeMap (D.gj 2))
      let b := ext (planeMap (D.gj 1))
      let Q := ext (planeMap q)
      let M := ext (planeMap Ndom)
      let lam := ext (planeMap (C (Ndom.coeff 1)))
      let y := D.y i
      let yy := ext (planeMap (C y))
      let V := ext (planeValue S) + yy
      let Py := ext (planeMap (p + q * C y))
      have line : Q * ext (planeValue S) + ext (planeMap p) = M * P := by
        simpa only [Q, M, P, map_add, map_mul] using congrArg ext d.line
      have Ly : Q * V + Py = M * P := by
        unfold V Py yy; simp only [map_add, map_mul]
        linear_combination line + (Q * ext (planeMap (C y))) * CharTwo.two_eq_zero (R := G)
      have dpol : rationalDerivative (P / a / lam) = 0 := by
        have eqP : P = a * (ext (planeMap (C d.gamma)) * ext d.R) ^ 2 := by
          simpa only [P, a, map_mul, map_pow] using congrArg ext d.polar_eq
        rw [eqP, mul_div_cancel_left₀ _ an,
          rationalDerivative_div _ _ ln, rationalDerivative_square]
        have lc : rationalDerivative lam = 0 := by
          dsimp only [lam]; rw [rationalDerivative_extend, rationalDerivative_algebraMap, derivative_C, map_zero, map_zero]
        rw [lc, zero_mul, mul_zero, add_zero, zero_div]
      have poleK : ord (BinaryIRSProfile.domain i) d.polar < 0 := by
        have p0 : d.polar ≠ 0 := fun e => pn (by dsimp only [P]; rw [e, map_zero])
        have hp : ord x (ext d.polar) < 0 := hpole
        rwa [hix, ord_extend jK _ _ p0] at hp
      have pm := native_high_shifted_p_order_at_pole d qn p2 q2 r2 i (by omega) (cap i) poleK
      have pa : Py = 0 ∨ 2 ≤ ord x Py := by
        rw [hix]; apply extended_order_at_least _ _ 2
        exact pm.imp (fun h => by rw [h, map_zero]) (fun h => by rw [ord_algebraMap]; exact_mod_cast h)
      have bC' : rationalDerivative (b * V) = 0 ∨ 4 ≤ ord x (rationalDerivative (b * V)) := by
        have hb := (native_high_shifted_contacts S i (cap i)).2
        dsimp only [b, V, yy]
        rw [← map_add, ← map_mul, rationalDerivative_extend, hix]
        have hfour : (4 : ℤ) ≤ ↑(2 * D.k i - 2 : ℕ) := by omega
        exact extended_order_at_least _ _ 4 (hb.imp_right (hfour.trans ·))
      have qdG : rationalDerivative Q ≠ 0 := by
        dsimp only [Q]; rw [rationalDerivative_extend, rationalDerivative_algebraMap]; exact nzG _ qd
      have ineq := square_polar_middle_order x an bn' qn' mn pn ln Ly ab dpol hu qdG 4 bC' 2 pa
      have qdeq : rationalDerivative Q = ext (planeMap q.derivative) := by
        dsimp only [Q]; rw [rationalDerivative_extend, rationalDerivative_algebraMap]
      rw [qdeq, mo, hord_a] at ineq
      have hHmax : max 0 (H x) = H x := max_eq_right (by omega)
      have hHb : ord x b = H x + 1 := by
        change ord x (ext (planeMap (D.gj 1))) = H x + 1
        unfold H; rw [mo]; ring
      have hHeq' : H x = 2 * ord x Q - 1 := hHeq
      change min (4 - 2 * 1 - ord x P + 1) (ord x b + 2 - ord x Q - 1 - 2 * 1 - ord x P + 1) ≤
        ord x (ext (planeMap q.derivative)) at ineq
      have hθ2 : 2 ≤ ord x Q := by
        by_contra hlt
        have hθ1 : θ x = 1 := by change ord x Q = 1; omega
        have hqd0 := simple_root_deriv_zero x hθ1
        change ord x Q = 1 at hθ1
        rw [hqd0] at ineq
        rcases le_total (4 - 2 * 1 - ord x P + 1) (ord x b + 2 - ord x Q - 1 - 2 * 1 - ord x P + 1) with hs | hs
        · rw [min_eq_left hs] at ineq; omega
        · rw [min_eq_right hs] at ineq; omega
      rw [hHmax, hl0]
      change 2 * (-ord x P + ord x Q) + 3 ≤ 2 * ord x (ext (planeMap q.derivative)) + H x + 4 * 0
      rcases le_total (4 - 2 * 1 - ord x P + 1) (ord x b + 2 - ord x Q - 1 - 2 * 1 - ord x P + 1) with hs | hs
      · rw [min_eq_left hs] at ineq; omega
      · rw [min_eq_right hs] at ineq; omega
    · rw [ite_eq_right h3x, add_zero]
      exact (native_square_polar_place d bn qn p2 q2 r2 cap x hpole).2.2.1 qd
  let B := (D.gj 1).map jK
  let Mpoly := Ndom.map jK
  let Uset := (T ∪ threeNodes) ∪ (B.roots.toFinset ∪ Mpoly.roots.toFinset)
  have hU_pt (x : L) : max 0 (H x) ≤ H x + l x := by
    unfold H l
    by_cases loc : ∃ i : I, x = jK (BinaryIRSProfile.domain i)
    · obtain ⟨i, ix⟩ := loc
      have mo := square_polar_order_locator x ⟨i, ix⟩
      rw [mo, ix, extended_polynomial_order, ← eq_rootMultiplicity_map jK.injective]
      by_cases high : 2 ≤ D.k i
      · have pos := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site (D := D) i high)
        have al : 0 ≤ squarePolarAllowance D (jK (BinaryIRSProfile.domain i)) := by
          unfold squarePolarAllowance; split <;> omega
        rw [max_eq_right (by omega)]; omega
      · have al : squarePolarAllowance D (jK (BinaryIRSProfile.domain i)) = 1 := by
          unfold squarePolarAllowance; apply ite_eq_left
          exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
        rw [al]
        have nonneg : 0 ≤ ((D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) : ℤ) := by positivity
        rcases le_total (((D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) : ℤ) - 1) 0 with h | h
        · rw [max_eq_left h]; omega
        · rw [max_eq_right h]; omega
    · rw [square_polar_order_locator_exterior x loc, sub_zero, extended_polynomial_order,
        max_eq_right (by positivity)]
      unfold squarePolarAllowance; split <;> omega
  have hU_sum : (∑ x ∈ Uset, H x) = ((D.gj 1).natDegree : ℤ) - 2097152 := by
    have cB : B.roots.toFinset ⊆ Uset := Finset.subset_union_left.trans Finset.subset_union_right
    have cM : Mpoly.roots.toFinset ⊆ Uset := Finset.subset_union_right.trans Finset.subset_union_right
    have hH_rew : ∀ x, H x = ((B.rootMultiplicity x : ℕ) : ℤ) - ((Mpoly.rootMultiplicity x : ℕ) : ℤ) := fun x => by
      dsimp only [H, B, Mpoly, ext, jK]
      rw [extended_polynomial_order, extended_polynomial_order]
    simp only [hH_rew, Finset.sum_sub_distrib, ← Nat.cast_sum]
    rw [sum_multiplicities_eq_degree B Uset cB, sum_multiplicities_eq_degree Mpoly Uset cM]
    dsimp only [B, Mpoly, jK]
    rw [natDegree_map_eq_of_injective (algebraMap K L).injective,
      natDegree_map_eq_of_injective (algebraMap K L).injective, locator_degree]
    rfl
  have hU_bound : (∑ x ∈ T ∪ threeNodes, max 0 (H x)) ≤ ((D.gj 1).natDegree : ℤ) - 2097152 + ((D.n0 + D.n1 : ℕ) : ℤ) := by
    have b1 := Finset.sum_le_sum_of_subset_of_nonneg (s := T ∪ threeNodes) (t := Uset)
      Finset.subset_union_left (fun x _ _ => le_max_left (0 : ℤ) (H x))
    have b2 := Finset.sum_le_sum (s := Uset) (fun x _ => hU_pt x)
    rw [Finset.sum_add_distrib, hU_sum] at b2
    have a : (∑ x ∈ Uset, l x) ≤ ((D.n0 + D.n1 : ℕ) : ℤ) := sum_allowance_le D Uset
    omega
  have hsplit : (∑ x ∈ T ∪ threeNodes, max 0 (H x)) =
      (∑ x ∈ T, max 0 (H x)) + (∑ x ∈ threeNodes \ T, max 0 (H x)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  have hout : ((threeNodes \ T).card : ℤ) ≤ ∑ x ∈ threeNodes \ T, max 0 (H x) := by
    have h1 : ∀ x ∈ threeNodes \ T, (1 : ℤ) ≤ max 0 (H x) := fun x hx =>
      (three_facts x (Finset.mem_sdiff.mp hx).1).2.1.trans (le_max_right _ _)
    have h2 := Finset.sum_le_sum h1
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h2
  have hin : (∑ x ∈ T, (if x ∈ threeNodes then (3 : ℤ) else 0)) = 3 * ((T ∩ threeNodes).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.filter_mem_eq_inter]; ring
  have hcard_n3 : (T ∩ threeNodes).card + (threeNodes \ T).card = D.n3 := by
    have := Finset.card_inter_add_card_sdiff threeNodes T
    rw [Finset.inter_comm] at this; omega
  have hsum_row := Finset.sum_le_sum (s := T) place_row
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, total, hin,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_row
  have hQ : (∑ x ∈ T, θ x) ≤ (q.natDegree : ℤ) := by
    have hrew : ∀ x, θ x = (((q.map jK).rootMultiplicity x : ℕ) : ℤ) := fun x => by
      dsimp only [θ, ext, jK]; exact extended_polynomial_order x q
    simp only [hrew, ← Nat.cast_sum]
    exact_mod_cast (sum_multiplicities_le_degree (q.map jK) T).trans_eq (natDegree_map_eq_of_injective jK.injective _)
  have hQD : (∑ x ∈ T, ord x (ext (planeMap q.derivative))) ≤ (q.derivative.natDegree : ℤ) := by
    have hrew : ∀ x, ord x (ext (planeMap q.derivative)) = (((q.derivative.map jK).rootMultiplicity x : ℕ) : ℤ) := fun x => by
      dsimp only [ext, jK]; exact extended_polynomial_order x q.derivative
    simp only [hrew, ← Nat.cast_sum]
    exact_mod_cast (sum_multiplicities_le_degree (q.derivative.map jK) T).trans_eq (natDegree_map_eq_of_injective jK.injective _)
  have hdd : (q.derivative.natDegree : ℤ) ≤ (q.natDegree : ℤ) := by
    have := natDegree_derivative_le q; omega
  have hLD : (∑ x ∈ T, l x) ≤ ((D.n0 + D.n1 : ℕ) : ℤ) := sum_allowance_le D T
  have hleQ : (nativeSquarePolarMass d : ℤ) ≤ (∑ x ∈ T, θ x) + (∑ x ∈ T, l x) := by
    rw [← total, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun x hx => (native_square_polar_place d bn qn p2 q2 r2 cap x (neg_pos.mp (sp x hx))).1)
  have half1 : 4 * (nativeSquarePolarMass d : ℤ) + 3 * ((T ∩ threeNodes).card : ℤ) + ((threeNodes \ T).card : ℤ) ≤
      2 * (q.natDegree : ℤ) + (((D.gj 1).natDegree : ℤ) - 2097152) + 7 * ((D.n0 + D.n1 : ℕ) : ℤ) := by
    omega
  -- Half 2: |threeNodes \ T| ≤ deg(q) + spatialDegree d.T + mass + l
  let u := planeMap q * d.T
  let U := ext u
  let k := ext d.determinant
  have Qn : planeMap q ≠ 0 := fun e => qn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
  have un : u ≠ 0 := mul_ne_zero Qn d.T_ne
  have Un : U ≠ 0 := (_root_.map_ne_zero ext).mpr un
  have hUsum : U = k + P := by
    unfold U k P u
    rw [d.determinant_eq, map_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hU_ord_out : ∀ x ∈ threeNodes \ T, 1 ≤ ord x U := by
    intro x hx
    obtain ⟨hx3, hxnotT⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨i, hi, ix⟩ := Finset.mem_map.mp hx3
    have h3 : D.k i = 3 := (Finset.mem_filter.mp hi).2
    have hix : x = jK (BinaryIRSProfile.domain i) := ix.symm
    obtain ⟨hord_a, hH1, hHeq, _⟩ := three_facts x hx3
    -- 1. P = 0 or 1 ≤ ord x P (nonneg and odd)
    have hP_ord : P = 0 ∨ 1 ≤ ord x P := by
      by_cases hPz : P = 0
      · exact Or.inl hPz
      · right
        have hPnn : 0 ≤ ord x P := by
          by_contra hneg
          have hpos : 0 < (ratModel P).denom.rootMultiplicity x := by
            rw [← neg_ord_eq_denom_mult]; omega
          have hmem : x ∈ T := Multiset.mem_toFinset.mpr
            ((mem_roots (ratModel P).denom_ne_zero).mpr ((rootMultiplicity_pos (ratModel P).denom_ne_zero).mp hpos))
          exact hxnotT hmem
        have eqP : P = ext (planeMap (D.gj 2)) * (ext (planeMap (C d.gamma)) * ext d.R) ^ 2 := by
          simpa only [P, map_mul, map_pow] using congrArg ext d.polar_eq
        have hgn : ext (planeMap (C d.gamma)) * ext d.R ≠ 0 := fun hz =>
          hPz (by rw [eqP, hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
        have hoP := congrArg (ord x) eqP
        rw [ord_mul x an (pow_ne_zero 2 hgn), ord_pow x hgn, hord_a] at hoP
        omega
    -- 2. k = 0 or 1 ≤ ord x k (since (X - C x)^4 ∣ p^2 + q*r at k = 3)
    have hk_ord : k = 0 ∨ 1 ≤ ord x k := by
      by_cases hkz : k = 0
      · exact Or.inl hkz
      · right
        let xi := BinaryIRSProfile.domain i
        let y := C (D.y i)
        let P₀ := p + q * y
        let R₀ := r + q * y ^ 2
        let c := D.f1.eval y
        obtain ⟨pe, re⟩ := native_shifted_wronskians p q r y p2 q2 r2
        have hcdvd : (X - C xi) ^ 5 ∣ c :=
          (pow_dvd_pow _ (by omega : 5 ≤ 2 * D.k i - 1)).trans (native_shifted_slope_contact i)
        have hadvd : (X - C xi) ∣ D.gj 2 := by
          have ha1 : (D.gj 2).rootMultiplicity xi = 1 :=
            (B6407HighThreeProfile.order_three_fibre i h3 (primitive i)).2.2.2
          have hd := pow_rootMultiplicity_dvd (D.gj 2) xi
          rw [ha1, pow_one] at hd; exact hd
        have hbdvd : (X - C xi) ∣ D.gj 1 :=
          dvd_iff_isRoot.mpr (native_middle_root_of_high_site (D := D) i (by omega))
        have hqdvd : (X - C xi) ∣ q := by
          have hqpos : 1 ≤ q.rootMultiplicity xi := by
            have hθ : θ x = ((q.rootMultiplicity xi : ℕ) : ℤ) := by
              change ord x (ext (planeMap q)) = _
              rw [hix, extended_polynomial_order, ← eq_rootMultiplicity_map jK.injective]
            omega
          exact (pow_one (X - C xi) ▸ pow_dvd_pow _ hqpos).trans (pow_rootMultiplicity_dvd q xi)
        have hP0dvd : (X - C xi) ^ 4 ∣ P₀ ^ 2 := by
          by_cases hP0z : P₀ = 0
          · rw [hP0z, zero_pow (by decide : (2 : ℕ) ≠ 0)]; exact dvd_zero _
          · have hdn : (D.gj 2 * c).derivative ≠ 0 := fun hz => pow_ne_zero 2 hP0z (pe.trans hz)
            have hacn : D.gj 2 * c ≠ 0 := fun hz => hdn (by rw [hz, derivative_zero])
            have h6 : (X - C xi) ^ 6 ∣ D.gj 2 * c := by
              rw [show (6 : ℕ) = 1 + 5 by decide, pow_add, pow_one]
              exact mul_dvd_mul hadvd hcdvd
            have hle := (le_rootMultiplicity_iff hacn).mpr h6
            have hlow := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 2 * c) xi hdn
            rw [← pe, sq, rootMultiplicity_mul (mul_ne_zero hP0z hP0z)] at hlow
            have hP3 : 3 ≤ P₀.rootMultiplicity xi := by omega
            rw [sq]
            have h3d : (X - C xi) ^ 3 ∣ P₀ := (pow_dvd_pow _ hP3).trans (pow_rootMultiplicity_dvd P₀ xi)
            exact (pow_dvd_pow _ (by decide : 4 ≤ 6)).trans (by rw [show (6 : ℕ) = 3 + 3 by decide, pow_add]; exact mul_dvd_mul h3d h3d)
        have hR0dvd : (X - C xi) ^ 3 ∣ R₀ := by
          by_cases hR0z : R₀ = 0
          · rw [hR0z]; exact dvd_zero _
          · have hdn : (D.gj 1 * c).derivative ≠ 0 := fun hz => pow_ne_zero 2 hR0z (re.trans hz)
            have hbcn : D.gj 1 * c ≠ 0 := fun hz => hdn (by rw [hz, derivative_zero])
            have h6 : (X - C xi) ^ 6 ∣ D.gj 1 * c := by
              rw [show (6 : ℕ) = 1 + 5 by decide, pow_add, pow_one]
              exact mul_dvd_mul hbdvd hcdvd
            have hle := (le_rootMultiplicity_iff hbcn).mpr h6
            have hlow := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 1 * c) xi hdn
            rw [← re, sq, rootMultiplicity_mul (mul_ne_zero hR0z hR0z)] at hlow
            have hR3 : 3 ≤ R₀.rootMultiplicity xi := by omega
            exact (pow_dvd_pow _ hR3).trans (pow_rootMultiplicity_dvd R₀ xi)
        have hf_eq : p ^ 2 + q * r = P₀ ^ 2 + q * R₀ := by
          dsimp only [P₀, R₀]
          rw [add_pow_char p (q * y) 2, mul_pow, mul_add]
          have h2 : q ^ 2 * y ^ 2 + q ^ 2 * y ^ 2 = 0 := CharTwo.add_self_eq_zero _
          linear_combination -h2
        have hfdvd : (X - C xi) ^ 4 ∣ p ^ 2 + q * r := by
          rw [hf_eq]
          refine dvd_add hP0dvd ?_
          rw [show (4 : ℕ) = 1 + 3 by decide, pow_add, pow_one]
          exact mul_dvd_mul hqdvd hR0dvd
        have hdet : ext (planeMap (p ^ 2 + q * r)) = (ext (planeMap Ndom)) ^ 2 * k ^ 2 := by
          simpa only [k, map_add, map_mul, map_pow] using congrArg ext d.determinant_sq
        have hfn : p ^ 2 + q * r ≠ 0 := fun hz =>
          mul_ne_zero (pow_ne_zero 2 mn) (pow_ne_zero 2 hkz) (by rw [← hdet, hz, map_zero, map_zero])
        have hfrm : 4 ≤ (p ^ 2 + q * r).rootMultiplicity xi := (le_rootMultiplicity_iff hfn).mpr hfdvd
        have hrow := congrArg (ord (jK xi)) hdet
        rw [extended_polynomial_order, ← eq_rootMultiplicity_map jK.injective,
          ord_mul (jK xi) (pow_ne_zero 2 mn) (pow_ne_zero 2 hkz),
          ord_pow (jK xi) mn, ord_pow (jK xi) hkz, square_polar_order_locator (jK xi) ⟨i, rfl⟩] at hrow
        rw [hix]
        dsimp only [xi] at hrow hfrm
        omega
    -- 3. Combine k + P = U
    rw [hUsum]
    rcases hk_ord with hkz | hk1
    · rw [hkz, zero_add]
      have hPz : P ≠ 0 := fun e => Un (by rw [hUsum, hkz, e, zero_add])
      exact hP_ord.resolve_left hPz
    · rcases hP_ord with hPz | hP1
      · rw [hPz, add_zero]; exact hk1
      · have hkz : k ≠ 0 := fun e => by rw [e, square_polar_ord_zero] at hk1; omega
        have hPz : P ≠ 0 := fun e => by rw [e, square_polar_ord_zero] at hP1; omega
        have hmin := min_le_ord_add x hkz hPz (hUsum ▸ Un)
        exact (le_min hk1 hP1).trans hmin
  have hnum_ge : ((threeNodes \ T).card : ℤ) ≤ ((ratModel U).num.natDegree : ℤ) := by
    have hsum1 : ((threeNodes \ T).card : ℕ) ≤ ∑ x ∈ threeNodes \ T, (ord x U).toNat := by
      have h1 : ∀ x ∈ threeNodes \ T, 1 ≤ (ord x U).toNat := fun x hx => by
        have := hU_ord_out x hx; omega
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum h1
    exact_mod_cast hsum1.trans (sum_pos_ord_le_num_degree U (threeNodes \ T))
  -- Reuse native_square_companion_degree's denominator bound: (ratModel U).denom.natDegree ≤ mass + l
  have hden_le : ((ratModel U).denom.natDegree : ℤ) ≤ (nativeSquarePolarMass d : ℤ) + ((D.n0 + D.n1 : ℕ) : ℤ) := by
    let TU := (ratModel U).denom.roots.toFinset
    have hcost (x : L) : max 0 (-ord x U) ≤ max 0 (-ord x P) + l x := by
      have hk_pole : max 0 (-ord x k) ≤ l x := by
        have hnn : 0 ≤ l x := by unfold l squarePolarAllowance; split <;> omega
        by_cases hkz : k = 0
        · rw [hkz, square_polar_ord_zero, neg_zero, max_self]; exact hnn
        have hdet : ext (planeMap (p ^ 2 + q * r)) = (ext (planeMap Ndom)) ^ 2 * k ^ 2 := by
          simpa only [k, map_add, map_mul, map_pow] using congrArg ext d.determinant_sq
        have hrow := congrArg (ord x) hdet
        rw [extended_polynomial_order, ord_mul x (pow_ne_zero 2 mn) (pow_ne_zero 2 hkz),
          ord_pow x mn, ord_pow x hkz] at hrow
        have hlo : 0 ≤ (((p ^ 2 + q * r).map jK).rootMultiplicity x : ℤ) := by positivity
        by_cases loc : ∃ i : I, x = jK (BinaryIRSProfile.domain i)
        · obtain ⟨i, ix⟩ := loc
          have mo := square_polar_order_locator x ⟨i, ix⟩
          rw [mo] at hrow
          by_cases hi2 : 2 ≤ D.k i
          · have hfn : p ^ 2 + q * r ≠ 0 := fun hz =>
              mul_ne_zero (pow_ne_zero 2 mn) (pow_ne_zero 2 hkz) (by rw [← hdet, hz, map_zero, map_zero])
            obtain ⟨u1, v1⟩ := native_high_shifted_wronskian_orders i hi2 p q r p2 q2 r2
            have eval0 (g : K[X]) (hg : g = 0 ∨ 1 ≤ g.rootMultiplicity (BinaryIRSProfile.domain i)) :
                g.eval (BinaryIRSProfile.domain i) = 0 := by
              rcases hg with rfl | h1
              · exact eval_zero
              · exact (rootMultiplicity_pos (fun z => by rw [z, rootMultiplicity_zero] at h1; omega)).mp (by omega)
            have hpd := eval0 _ u1; have hrd := eval0 _ v1
            rw [eval_add, eval_mul, eval_C] at hpd
            rw [eval_add, eval_mul, eval_pow, eval_C] at hrd
            have hfeval : (p ^ 2 + q * r).eval (BinaryIRSProfile.domain i) = 0 := by
              rw [eval_add, eval_pow, eval_mul]
              have hv := congrArg (fun a : K => a ^ 2) hpd
              rw [add_pow_char _ _ 2, mul_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hv
              linear_combination hv + (q.eval (BinaryIRSProfile.domain i)) * hrd -
                ((q.eval (BinaryIRSProfile.domain i)) ^ 2 * (D.y i) ^ 2) * CharTwo.two_eq_zero (R := K)
            have hfp : 0 < (p ^ 2 + q * r).rootMultiplicity (BinaryIRSProfile.domain i) :=
              (rootMultiplicity_pos hfn).mpr hfeval
            rw [show ((p ^ 2 + q * r).map jK).rootMultiplicity x =
                (p ^ 2 + q * r).rootMultiplicity (BinaryIRSProfile.domain i) by
              rw [ix, ← eq_rootMultiplicity_map jK.injective]] at hrow
            rw [max_eq_left (by omega)]; exact hnn
          · have hal : l x = 1 := by
              unfold l squarePolarAllowance; apply ite_eq_left
              exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ix.symm⟩
            rw [hal]; exact max_le (by decide) (by omega)
        · rw [square_polar_order_locator_exterior x loc] at hrow
          rw [max_eq_left (by omega)]; exact hnn
      have hadd : max 0 (-ord x (k + P)) ≤ max 0 (-ord x k) + max 0 (-ord x P) := by
        by_cases hkz : k = 0
        · rw [hkz, zero_add, square_polar_ord_zero, neg_zero, max_self, zero_add]
        by_cases hPz : P = 0
        · rw [hPz, add_zero, square_polar_ord_zero, neg_zero, max_self, add_zero]
        have ho := min_le_ord_add x hkz hPz (hUsum ▸ Un)
        rcases le_total (ord x k) (ord x P) with h | h
        · rw [min_eq_left h] at ho
          have := le_max_right (0 : ℤ) (-ord x k); have := le_max_left (0 : ℤ) (-ord x P)
          exact max_le (by omega) (by omega)
        · rw [min_eq_right h] at ho
          have := le_max_left (0 : ℤ) (-ord x k); have := le_max_right (0 : ℤ) (-ord x P)
          exact max_le (by omega) (by omega)
      rw [hUsum]; linarith only [hadd, hk_pole]
    have hsum := Finset.sum_le_sum (s := TU) (fun x _ => hcost x)
    rw [Finset.sum_add_distrib] at hsum
    have hUeq : (∑ x ∈ TU, max 0 (-ord x U)) = ((ratModel U).denom.natDegree : ℤ) := by
      rw [← show ∑ x ∈ TU, (((-ord x U).toNat : ℕ) : ℤ) = ∑ x ∈ TU, max 0 (-ord x U) from
        Finset.sum_congr rfl (fun x _ => by omega), ← Nat.cast_sum]
      exact_mod_cast sum_neg_ord_eq_denom_degree U TU Finset.Subset.rfl
    have hPle : (∑ x ∈ TU, max 0 (-ord x P)) ≤ (nativeSquarePolarMass d : ℤ) := by
      rw [← show ∑ x ∈ TU, (((-ord x P).toNat : ℕ) : ℤ) = ∑ x ∈ TU, max 0 (-ord x P) from
        Finset.sum_congr rfl (fun x _ => by omega), ← Nat.cast_sum]
      exact_mod_cast sum_neg_ord_le_denom_degree P TU
    have hLle := sum_allowance_le D TU
    linarith only [hsum, hUeq, hPle, hLle]
  have hdeg_eq : (q.natDegree : ℤ) + spatialDegree d.T =
      ((ratModel U).num.natDegree : ℤ) - ((ratModel U).denom.natDegree : ℤ) := by
    have h1 : (q.natDegree : ℤ) + spatialDegree d.T = spatialDegree u := by
      unfold u; rw [spatialDegree_mul Qn d.T_ne, spatialDegree_algebraMap]
    rw [h1, ← spatialDegree_extend jK u un]; rfl
  have half2 : ((threeNodes \ T).card : ℤ) ≤
      (q.natDegree : ℤ) + spatialDegree d.T + (nativeSquarePolarMass d : ℤ) + ((D.n0 + D.n1 : ℕ) : ℤ) := by
    omega
  omega

/-- The actual nonzero-P₀ square-coefficient branch contradicts failure of
the single total-degree price. -/
theorem native_nonzero_square_excluded {u₀ u₁ : I→K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (n : NativeAt f z P Az) (low : GeometricRepresentative n)
    (window : ResidualWindow f) (geometry : B6407SmallGateOrdinary.Geometry f)
    (plane6410 : f.WF - 5242874 + 2 * (B6407GateOrdinary.count f.k 0 + B6407GateOrdinary.count f.k 1) < 423870)
    (S : KerD45Syzygy n.D) (p0 : S.P0≠0)
    (square : rationalDerivative (nativeBetaCoefficient n.D)=0)
    (unpaid : ¬B6407H16Total.EncodedPass n.D.W_F n.D.n0 n.D.n1 n.D.n3
      (B6407H16Total.nativeExceptional n.D)) : False := by
  let D := n.D
  have bn : D.gj 1≠0 := fun z => p0 (native_P0_zero_of_middle_zero S z)
  obtain ⟨high,gate⟩ := native_representative_beta_gates n low geometry
  obtain ⟨p,q,r,qn,p2,q2,r2⟩ := native_wronskian_square_roots bn gate
  obtain ⟨d⟩ := native_nonzero_square_data S p0 high p q r p2 q2 r2 square
  let x := withTable S (physicalBase d)
  have x0 : x 0=1 := overlay_zero tableSlot (pointA S) (physicalBase d)
  have s (i : ℕ) (nz : i≠0) (hi : i<18) : x i=physicalBase d i :=
    scalar_coordinate S (physicalBase d) i nz hi
  have tc (i : Fin 23) : x (tableSlot i)=pointA S i := table_coordinate S (physicalBase d) i
  have x1 : x 1=(D.W_F:ℚ) := s 1 (by decide) (by decide)
  have x2 : x 2=(D.W_F:ℚ)-5242874 := s 2 (by decide) (by decide)
  have x3 : x 3=(D.n0:ℚ)+D.n1 := s 3 (by decide) (by decide)
  have x4 : x 4=(D.n0:ℚ) := s 4 (by decide) (by decide)
  have x5 : x 5=(D.n1:ℚ) := s 5 (by decide) (by decide)
  have x6 : x 6=(D.n3:ℚ) := s 6 (by decide) (by decide)
  have x7 : x 7=(B6407H16Total.nativeExceptional D:ℚ) := s 7 (by decide) (by decide)
  have x8 : x 8=((D.gj 2).natDegree:ℚ) := s 8 (by decide) (by decide)
  have x9 : x 9=((D.gj 1).natDegree:ℚ)-2097152 := s 9 (by decide) (by decide)
  have x10 : x 10=(q.natDegree:ℚ) := s 10 (by decide) (by decide)
  have x11 : x 11=(S.R.natDegree:ℚ)-2*S.p.natDegree := s 11 (by decide) (by decide)
  have x12 : x 12=max 0 ((spatialDegree (planeValue S):ℚ)-1048575) := s 12 (by decide) (by decide)
  have x13 : x 13=(spatialDegree d.determinant:ℚ) := s 13 (by decide) (by decide)
  have x14 : x 14=(spatialDegree d.T:ℚ) := s 14 (by decide) (by decide)
  have x15 : x 15=(nativeSquarePolarMass d:ℚ) := s 15 (by decide) (by decide)
  have x16 : x 16=(S.P0.natDegree:ℚ) := s 16 (by decide) (by decide)
  have x17 : x 17=(S.Q2.natDegree:ℚ) := s 17 (by decide) (by decide)
  have z0 : x 18=pointA S 0 := tc 0
  have z1 : x 19=pointA S 1 := tc 1
  have z2 : x 20=pointA S 2 := tc 2
  have z3 : x 21=pointA S 3 := tc 3
  have z9 : x 27=pointA S 9 := tc 9
  have z10 : x 28=pointA S 10 := tc 10
  have z12 : x 30=pointA S 12 := tc 12
  have z14 : x 32=pointA S 14 := tc 14
  have z15 : x 33=pointA S 15 := tc 15
  have z16 : x 34=pointA S 16 := tc 16
  have z17 : x 35=pointA S 17 := tc 17
  have z22 : x 40=pointA S 22 := tc 22
  have c := coordinatesA S
  dsimp only at c
  rcases c with ⟨c0,c1,c2,c3,_,_,_,_,_,c9,c10,_,c12,_,c14,c15,c16,c17,c22⟩
  have vCoord : 2097152*(pointA S 10-pointA S 9)=(S.R.natDegree:ℚ)-2*S.p.natDegree := by
    rw [c10,c9]
    norm_num [N]
    ring
  have qp := q_coordinate S q qn q2
  have qmid := native_square_middle_q_degree bn qn d.q_square
  have ⟨kdne,kcap⟩ := native_square_determinant_size S d p2 q2 r2
  have Qn : planeMap q≠0 := fun e => qn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
  have qTn : planeMap q*d.T≠0 := mul_ne_zero Qn d.T_ne
  have comp : Evalue S q r=(planeMap q*d.T)^2 := native_square_companion_value d
  have cd : spatialDegree (Evalue S q r)=2*((q.natDegree:ℤ)+spatialDegree d.T) := by
    rw [comp,spatialDegree_pow qTn,spatialDegree_mul Qn d.T_ne,spatialDegree_algebraMap]
    ring
  have de : kval p q r=d.determinant^2 := by
    unfold kval
    rw [d.determinant_sq,mul_comm ((planeMap Ndom)^2),mul_div_cancel_right₀]
    apply pow_ne_zero
    intro e
    have z := (IsFractionRing.injective K[X] E) (show planeMap Ndom=planeMap 0 by simpa [planeMap] using e)
    have l := locator_degree
    rw [z,natDegree_zero] at l
    omega
  have vP0 := shifted_degree S p0 q r qn q2 r2
  have vQ2 := determinant_degree S p q r p2 q2 r2
  rw [de,spatialDegree_pow kdne] at vQ2
  have p0I : (S.P0.natDegree:ℤ)=((3*S.p.natDegree:ℕ):ℤ)+4194304+q.natDegree+2*spatialDegree d.T := by
    rw [cd] at vP0
    push_cast
    omega
  have q2I : (S.Q2.natDegree:ℤ)=4194304+2*spatialDegree d.determinant-2*S.p.natDegree := by omega
  have lbP0 : ((D.n2:ℚ)+S.n2U+(3*D.n3+S.n3U))≤S.P0.natDegree := by
    have h : ((D.n2:ℚ)+S.n2U+(3*D.n3+S.n3U)+2*D.nt)≤S.P0.natDegree := by exact_mod_cast S.P0_U_bound p0
    have nt : (0:ℚ)≤D.nt := by positivity
    linarith only [h,nt]
  have lbQ2 : (D.n1:ℚ)+4*D.n2+8*D.n3-S.n1U-2*S.n2U-2*S.n3U≤S.Q2.natDegree := by
    have h : (((D.n1-S.n1U)+(4*D.n2-2*S.n2U)+(8*D.n3-2*S.n3U)+4*D.nt:ℕ):ℚ)≤S.Q2.natDegree := by
      exact_mod_cast S.Q2_U_bound
    have U := S.U_counts_ineqs
    have U1 : S.n1U≤D.n1 := U.1
    have U2 : S.n2U≤D.n2 := U.2.1
    have U3 : S.n3U≤D.n3 := U.2.2.1
    push_cast [Nat.cast_sub U1,
      Nat.cast_sub (by omega : 2*S.n2U≤4*D.n2),
      Nat.cast_sub (by omega : 2*S.n3U≤8*D.n3)] at h
    have nt : (0:ℚ)≤D.nt := by positivity
    linarith only [h,nt]
  have tot : PriceFailure x := total_failure (by exact_mod_cast x1) (by exact_mod_cast x4)
    (by exact_mod_cast x5) (by exact_mod_cast x6) (by exact_mod_cast x7) unpaid
  have pole : PoleBound x := by
    obtain ⟨_,_,advanced,flat⟩ := native_square_polar_mass d bn qn p2 q2 r2 low.orderCap
    by_cases dq : q.derivative=0
    · right
      unfold Predicate37
      rw [x15,x8,x3]
      exact_mod_cast flat dq
    · left
      refine ⟨?_, ?_⟩
      · unfold Predicate34
        rw [x15,x10,x9,x3]
        have b : 4*(nativeSquarePolarMass d:ℚ)≤2*(q.natDegree:ℚ)+
            (((D.gj 1).natDegree:ℚ)-2097152)+7*((D.n0:ℚ)+D.n1) := by exact_mod_cast advanced dq
        linarith only [b]
      · unfold Predicate43
        rw [x15,x6,x10,x14,x9,x3]
        have b43 := native_square_polar_mass_combined_n3 d bn qn p2 q2 r2 low.orderCap n.primitiveFibre dq
        have b43q : 2*(nativeSquarePolarMass d:ℚ)+3*(D.n3:ℚ)≤
            4*(q.natDegree:ℚ)+2*(spatialDegree d.T:ℚ)+(((D.gj 1).natDegree:ℚ)-2097152)+9*((D.n0:ℚ)+D.n1) := by
          exact_mod_cast b43
        linarith only [b43q]
  have upper : MinorUpper x := by
    have En := nonzero_E S p0 q r qn q2 r2
    have h := E_degree_bound S q r qn En
    have upperQ : (spatialDegree (Evalue S q r):ℚ)-q.natDegree+4194304≤
      max (r.natDegree:ℚ) ((q.natDegree:ℚ)+2*((S.R.natDegree:ℚ)-2*S.p.natDegree)) := by
      exact_mod_cast h
    have pEQ : (S.P0.natDegree:ℚ)=
      (spatialDegree (Evalue S q r):ℚ)-q.natDegree+4194304+3*S.p.natDegree := by exact_mod_cast vP0
    by_cases choose : (r.natDegree:ℚ)≤(q.natDegree:ℚ)+2*((S.R.natDegree:ℚ)-2*S.p.natDegree)
    · right
      unfold Predicate36
      rw [x16,z10,c10,z12,c12]
      rw [max_eq_right choose] at upperQ
      have qr : (q.natDegree:ℚ)=S.p.natDegree+S.M21.natDegree := by
        rw [c9,c12] at qp
        norm_num [N] at qp
        linarith only [qp]
      norm_num [N]
      linarith only [upperQ,pEQ,qr]
    · left
      unfold Predicate35
      rw [x16,z9,c9,z14,c14]
      rw [max_eq_left (le_of_not_ge choose)] at upperQ
      have rcap : (r.natDegree:ℚ)≤S.p.natDegree+S.M10.natDegree := by exact_mod_cast r_degree_bound S r r2
      norm_num [N]
      linarith only [upperQ,pEQ,rcap]
  have nativeRows : NativeScalarRows x := by
    constructor
    · unfold Predicate11
      rw [x4,z0,c0]
      norm_num [N] <;> ring
    · unfold Predicate12
      rw [x5,z1,c1]
      norm_num [N] <;> ring
    · unfold Predicate13
      rw [x6,z3,c3]
      norm_num [N] <;> ring
    · unfold Predicate14
      rw [x1,z22,c22]
      norm_num [wY] <;> ring
    · unfold Predicate15
      rw [x1,x2]
    · unfold Predicate16
      rw [x3,x4,x5]
    · unfold Predicate17
      rw [x7]
      positivity
    · unfold Predicate18
      rw [x7,x6]
      exact_mod_cast native_alphabet_charge n low window
    · unfold Predicate19
      rw [x2,x3]
      have wf : 5242874≤D.W_F := by have h := D.hWF_lo; change 5242875≤D.W_F+1 at h; omega
      have g := native_plane6410 n low plane6410
      change D.W_F+1-5242875+2*(D.n0+D.n1)<423870 at g
      have ins : D.W_F+1-5242875=D.W_F-5242874 := by omega
      rw [ins] at g
      have gQ : (↑(D.W_F-5242874:ℕ):ℚ)+2*((D.n0:ℚ)+D.n1)<423870 := by exact_mod_cast g
      rw [Nat.cast_sub wf,Nat.cast_ofNat] at gQ
      linarith only [gQ]
    · unfold Predicate20
      rw [x8,x2]
      have h := D.natDegree_gj_le 2
      change (D.gj 2).natDegree≤D.W_F+1-5242875 at h
      have wf := D.hWF_lo
      change 5242875≤D.W_F+1 at wf
      exact_mod_cast (show ((D.gj 2).natDegree:ℤ)≤(D.W_F:ℤ)-5242874 by omega)
    · unfold Predicate21
      rw [x9,x2]
      have h := D.natDegree_gj_le 1
      change (D.gj 1).natDegree≤D.W_F+1-3145725 at h
      have wf := D.hWF_lo
      change 5242875≤D.W_F+1 at wf
      exact_mod_cast (show ((D.gj 1).natDegree:ℤ)-2097152+2≤(D.W_F:ℤ)-5242874 by omega)
    · unfold Predicate22
      rw [x10,x8,x9]
      have h : 2*(q.natDegree:ℚ)=((D.gj 2).natDegree:ℚ)+(D.gj 1).natDegree-2097152 := by
        exact_mod_cast qmid
      linarith only [h]
    · unfold Predicate23
      rw [x10,z9,z12]
      exact qp
    · unfold Predicate24
      rw [x11,z10,z9,vCoord]
    · unfold Predicate25
      rw [x13,x12,x2]
      change 2*(spatialDegree d.determinant:ℚ)+max 0 ((spatialDegree (planeValue S):ℚ)-1048575)+5≤_
      exact_mod_cast (show 2*spatialDegree d.determinant+max 0 (spatialDegree (planeValue S)-1048575)+5≤
        2*((D.W_F:ℤ)-5242874) by
          change 2*spatialDegree d.determinant+max 0 (spatialDegree (planeValue S)-1048575)+5≤
            2*((D.W_F:ℤ)+1-5242875) at kcap
          linarith only [kcap])
    · unfold Predicate26
      rw [x16,x10,x14,z9,c9]
      have h : (S.P0.natDegree:ℚ)=3*S.p.natDegree+4194304+q.natDegree+2*spatialDegree d.T := by
        exact_mod_cast p0I
      norm_num [N]
      linarith only [h]
    · unfold Predicate27
      rw [x16,z2,c2,z16,c16,z3,c3,z17,c17]
      norm_num [N]
      linarith only [lbP0]
    · unfold Predicate28
      rw [x17,x13,z9,c9]
      have h : (S.Q2.natDegree:ℚ)=4194304+2*spatialDegree d.determinant-2*S.p.natDegree := by exact_mod_cast q2I
      norm_num [N]
      linarith only [h]
    · unfold Predicate29
      rw [x17,z1,c1,z2,c2,z3,c3,z15,c15,z16,c16,z17,c17]
      norm_num [N]
      linarith only [lbQ2]
    · unfold Predicate30
      rw [x14,x10,x15,x3]
      have h := native_square_companion_degree d qn p2 q2 r2
      rw [spatialDegree_mul Qn d.T_ne,spatialDegree_algebraMap] at h
      have z : -(nativeSquarePolarMass d:ℚ)-((D.n0:ℚ)+D.n1)≤(q.natDegree:ℚ)+spatialDegree d.T := by
        exact_mod_cast h
      linarith only [z]
    · unfold Predicate31
      rw [x12]
      exact le_max_left _ _
    · unfold Predicate32
      rw [x12,x11,plane_excess_coordinate S,vCoord]
      exact le_max_right _ _
  exact exclude_rows x x0 (common_rows S (physicalBase d) (nativeWindow low) p0 (by have := native_plane6410 n low plane6410; omega) nativeRows) tot pole upper


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.nonzeroSquare
