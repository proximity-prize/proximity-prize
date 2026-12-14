import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Order2BankCore
import ProximityPrize.SubmissionLower.Fast050
import ProximityPrize.SubmissionLower.Fast075

set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# Order-2 Jet Physical Node Contact Codimension Bound (`Order2NodeRank.lean`)

Parametric node-contact rank bound for the Order-2 jet pole-bank `Order2BankCore`:
for ANY `(m, B, J, U, W, h)` and any word `word : I → L`,
```
finrank L (ambient2 h B J U W)
  ≤ Fintype.card I * (triangle U * nodeRank2 m B J)
    + finrank L (contacted2 h word m B J U W)
```
Reuses `K1_13_4_2_2_2.flag_kernel_bound` (`Fast075`) directly on each `(q, g)` homogeneous block
with `Powers = 0` (no shifted factors needed!).
-/

namespace Koala6971.Order2

noncomputable section

open K1 (I K)
open K1_14 (L triangle)
open K1_14_1 (SeedPoly nodeL)
open K1_13_4_2_2 (Flat Exp Plane PlaneExp gradeWeight indexWeight topWeight
  shearImage shear contactWeight planeImage Flag triangular colength kernelLower cumulative)
open K1_13_4_2_2_2 (degreeWeight ordinaryWeight tangentWeight degree_weight ordinary_weight
  tangent_weight DegreeSpace flagMap degree_homogeneous meets_of_ker flag_kernel_bound Meets chart)
open MvPolynomial
open scoped Polynomial BigOperators

/-! ### 1. Parametric Order-2 Block and Plane Definitions -/

/-- Monomial eligibility for order-2 jet polynomials of total degree `≤ B` and jet order `≤ J`. -/
def Eligible2 (B J : ℕ) (e : Exp) : Prop :=
  e.weight gradeWeight ≤ B ∧ e.weight indexWeight ≤ J

/-- Subspace of `Flat` supported on `Eligible2 B J`. -/
def Capped2 (B J : ℕ) : Submodule L Flat :=
  restrictSupport L {e | Eligible2 B J e}

/-- Order-2 contact truncation map at contact order `m` on `Flat`. -/
def origin2 (m : ℕ) : Flat →ₗ[L] Flat :=
  (weightedTruncation contactWeight m).comp shear.toLinearMap

/-- Offset `g = k - J` indexing the `(q, g)` blocks for `k ∈ range (m + J)`. -/
def offset2 (J k : ℕ) : ℤ := (k : ℤ) - (J : ℤ)

/-- Exponents in the `(q, k)` homogeneous block for jet-order cap `J`. -/
def blockExponents2 (J q k : ℕ) : Set Exp :=
  {e | Eligible2 q J e ∧ e.weight gradeWeight = q ∧
    (e none : ℤ) - (e.weight indexWeight : ℤ) = offset2 J k}

/-- Subspace of `Flat` supported on `blockExponents2 J q k`. -/
def Block2 (J q k : ℕ) : Submodule L Flat :=
  restrictSupport L (blockExponents2 J q k)

/-- Restriction of `origin2 m` to `Block2 J q k`. -/
def originBlock2 (m J q k : ℕ) : Block2 J q k →ₗ[L] Flat :=
  (origin2 m).domRestrict (Block2 J q k)

/-- Residual homogeneous plane degree `min q J`. -/
def residualDegree2 (J q : ℕ) : ℕ := min q J

/-- Factor of `y₀` stripped when `q > J`. -/
def removed2 (J q : ℕ) : ℕ := q - residualDegree2 J q

/-- Plane exponents for `(J, q, g)`. -/
def planeExponents2 (J q : ℕ) (g : ℤ) : Set PlaneExp :=
  {e | e.weight (fun _ => 1) = residualDegree2 J q ∧
    -g ≤ (e.weight Fin.val : ℤ) ∧ e.weight Fin.val ≤ J ∧ e 2 ≤ J / 2}

/-- Plane source subspace for `(J, q, g)`. -/
def PlaneSource2 (J q : ℕ) (g : ℤ) : Submodule L Plane :=
  restrictSupport L (planeExponents2 J q g)

/-- Plane contact order `m - q - g`. -/
def planeOrder2 (m q : ℕ) (g : ℤ) : ℤ := (m : ℤ) - (q : ℤ) - g

/-- Contact truncation on `PlaneSource2 J q g`. -/
def planeContact2 (m J q : ℕ) (g : ℤ) : PlaneSource2 J q g →ₗ[L] Plane :=
  ((weightedTruncation (![2, 0, 1] : Fin 3 → ℕ) (planeOrder2 m q g).toNat).comp
    (bind₁ planeImage).toLinearMap).domRestrict (PlaneSource2 J q g)

/-- Initial 3-flag data for `(m, J, q, g)` feeding directly into `K1_13_4_2_2_2.flag_kernel_bound`. -/
def initialFlag2 (m J q : ℕ) (g : ℤ) (i : Fin 3) : Flag :=
  let d : ℤ := residualDegree2 J q
  ![⟨0, -g⟩, ⟨d - (J / 2 : ℕ), 2 * d - (J : ℤ)⟩, ⟨0, planeOrder2 m q g⟩] i

/-- Exact column count of `PlaneSource2 J q g` via `K1_13_4_2_2.cumulative`. -/
def columnCount2 (J q : ℕ) (g : ℤ) : ℤ :=
  let d : ℤ := residualDegree2 J q
  cumulative d J - cumulative d (min (J : ℤ) (-g - 1))

/-- Elementary (`Powers = 0`) rank upper bound on a single `(q, g)` block. -/
def blockBound2 (m J q : ℕ) (g : ℤ) : ℕ :=
  if planeOrder2 m q g ≤ 0 then 0
  else (columnCount2 J q g - max 0 (kernelLower (residualDegree2 J q) (initialFlag2 m J q g))).toNat

/-- Computable per-node, per-seed-monomial rank bound for order-2 jet contact `(m, B, J)`. -/
def nodeRank2 (m B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J), blockBound2 m J q (offset2 J k)

/-! ### 2. Exact Column Count of `PlaneSource2 J q g` -/

private theorem planeExponents2_finite (J q : ℕ) (g : ℤ) :
    (planeExponents2 J q g).Finite := by
  refine (Finsupp.finite_of_nat_weight_le (fun _ : Fin 3 => 1)
    (by simp) (residualDegree2 J q)).subset ?_
  intro e he
  exact (show e.weight (fun _ => 1) = residualDegree2 J q from he.1).le

private theorem blockExponents2_finite (J q k : ℕ) :
    (blockExponents2 J q k).Finite := by
  have hsub : blockExponents2 J q k ⊆
      {e : Exp | e.weight (fun _ => 1) ≤ q + (k + J)} := by
    intro e he
    have h1 : e.weight gradeWeight = q := he.2.1
    have h2 : e.weight indexWeight ≤ J := he.1.2
    have h3 : (e none : ℤ) - (e.weight indexWeight : ℤ) = offset2 J k := he.2.2
    have hsum : e.weight (fun _ => 1) = e none + e.weight gradeWeight := by
      simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_three, gradeWeight, add_assoc]
    change e.weight (fun _ => 1) ≤ q + (k + J)
    unfold offset2 at h3
    omega
  exact (Finsupp.finite_of_nat_weight_le (fun _ : Option (Fin 3) => 1)
    (by simp) (q + (k + J))).subset hsub

private theorem weight_one_eq_grade2 (e : PlaneExp) :
    e.weight (fun _ => 1) = grade2 e := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_three, grade2, add_assoc]

private theorem weight_finVal_eq_jetOrder2 (e : PlaneExp) :
    e.weight Fin.val = jetOrder2 e := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_three, jetOrder2, smul_eq_mul, Nat.mul_comm]

private theorem sum_slotCount2_eq_cumulative (d u : ℕ) :
    ((∑ w ∈ Finset.range (u + 1), slotCount2 d w : ℕ) : ℤ) = cumulative (d : ℤ) (u : ℤ) := by
  induction u with
  | zero =>
    simp [slotCount2, cumulative, triangular]
  | succ u ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, ih]
    unfold cumulative slotCount2 triangular
    have h0 : ¬ ((u : ℤ) < 0) := by omega
    have h1 : ¬ ((u + 1 : ℕ) : ℤ) < 0 := by omega
    simp only [h0, h1, ite_false]
    by_cases hle : u + 1 ≤ 2 * d
    · simp only [hle, ite_true]
      have hmin1 : min ((u + 1 : ℕ) : ℤ) (2 * (d : ℤ)) = (u : ℤ) + 1 := by omega
      have hmin0 : min (u : ℤ) (2 * (d : ℤ)) = (u : ℤ) := by omega
      rw [hmin1, hmin0]
      have hdiv : ((u : ℤ) + 1 + 2) ^ 2 / 4 - ((u : ℤ) + 2) ^ 2 / 4 = (((u + 1) / 2 + 1 : ℕ) : ℤ) := by
        have hmod : u % 2 = 0 ∨ u % 2 = 1 := Nat.mod_two_eq_zero_or_one u
        rcases hmod with h | h
        · obtain ⟨k, hk⟩ : ∃ k, u = 2 * k := ⟨u / 2, by omega⟩
          subst hk
          have h1' : (2 * k + 1) / 2 = k := by omega
          rw [h1']; push_cast
          have ha : ((2 * (k : ℤ) + 1 + 2) ^ 2) = 4 * (k * k + 3 * k + 2) + 1 := by ring
          have hb : ((2 * (k : ℤ) + 2) ^ 2) = 4 * (k * k + 2 * k + 1) := by ring
          rw [ha, hb]; omega
        · obtain ⟨k, hk⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
          subst hk
          have h1' : (2 * k + 1 + 1) / 2 = k + 1 := by omega
          rw [h1']; push_cast
          have ha : ((2 * (k : ℤ) + 1 + 1 + 2) ^ 2) = 4 * (k * k + 4 * k + 4) := by ring
          have hb : ((2 * (k : ℤ) + 1 + 2) ^ 2) = 4 * (k * k + 3 * k + 2) + 1 := by ring
          rw [ha, hb]; omega
      by_cases hgd : u + 1 ≤ d
      · have hmax1 : max 0 ((u : ℤ) + 1 - (d : ℤ)) = 0 := by omega
        have hmax0 : max 0 ((u : ℤ) - (d : ℤ)) = 0 := by omega
        have hsub0 : u + 1 - d = 0 := by omega
        rw [hmax1, hmax0, hsub0, Nat.sub_zero]
        omega
      · have hmax1 : max 0 ((u : ℤ) + 1 - (d : ℤ)) = (u : ℤ) + 1 - (d : ℤ) := by omega
        have hmax0 : max 0 ((u : ℤ) - (d : ℤ)) = (u : ℤ) - (d : ℤ) := by omega
        rw [hmax1, hmax0]
        set a : ℤ := (u : ℤ) - (d : ℤ)
        have htri_diff : (a + 1) * (a + 1 + 1) / 2 - a * (a + 1) / 2 = a + 1 := by
          have hev : Even (a * (a + 1)) := Int.even_mul_succ_self a
          obtain ⟨t, ht⟩ := hev
          have hev2 : (a + 1) * (a + 1 + 1) = 2 * (t + a + 1) := by linarith
          have hev1 : a * (a + 1) = 2 * t := by linarith
          rw [hev2, hev1]; omega
        have ha_eq : (u : ℤ) + 1 - (d : ℤ) = a + 1 := by omega
        have hsub_le : u + 1 - d ≤ (u + 1) / 2 + 1 := by omega
        rw [ha_eq]
        have hcast : (((u + 1) / 2 + 1 - (u + 1 - d) : ℕ) : ℤ) =
            (((u + 1) / 2 + 1 : ℕ) : ℤ) - (a + 1) := by
          rw [Nat.cast_sub hsub_le]
          have : ((u + 1 - d : ℕ) : ℤ) = a + 1 := by omega
          rw [this]
        rw [hcast]
        omega
    · simp only [hle, ite_false, Nat.cast_zero, add_zero]
      have hmin1 : min ((u + 1 : ℕ) : ℤ) (2 * (d : ℤ)) = 2 * (d : ℤ) := by omega
      have hmin0 : min (u : ℤ) (2 * (d : ℤ)) = 2 * (d : ℤ) := by omega
      rw [hmin1, hmin0]

theorem finrank_planeSource2_le (J q : ℕ) (g : ℤ) :
    (Module.finrank L (PlaneSource2 J q g) : ℤ) ≤ columnCount2 J q g := by
  classical
  have hfin := planeExponents2_finite J q g
  haveI : Fintype (planeExponents2 J q g) := hfin.fintype
  have hcard : Module.finrank L (PlaneSource2 J q g) = Fintype.card (planeExponents2 J q g) := by
    rw [PlaneSource2, Module.finrank_eq_card_basis (basisRestrictSupport L (planeExponents2 J q g))]
  rw [hcard]
  let d := residualDegree2 J q
  let S : Finset PlaneExp :=
    (Finset.range (J + 1)).biUnion fun w =>
      if -g ≤ (w : ℤ) then
        (jetExpFinset d w).filter (fun e => grade2 e = d ∧ jetOrder2 e = w)
      else ∅
  have hsub : ∀ e : planeExponents2 J q g, e.1 ∈ S := by
    intro ⟨e, he⟩
    simp only [S, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨jetOrder2 e, ?_, ?_⟩
    · have := he.2.2.1; rw [weight_finVal_eq_jetOrder2] at this; omega
    · have hge : -g ≤ (jetOrder2 e : ℤ) := by
        simpa [weight_finVal_eq_jetOrder2] using he.2.1
      simp only [hge, ite_true, Finset.mem_filter, mem_jetExpFinset]
      have hq : grade2 e = d := by simpa [weight_one_eq_grade2] using he.1
      exact ⟨⟨hq.le, le_rfl⟩, hq, trivial⟩
  have hle : Fintype.card (planeExponents2 J q g) ≤ S.card := by
    have hinj : Function.Injective (fun e : planeExponents2 J q g => (⟨e.1, hsub e⟩ : S)) :=
      fun a b h => Subtype.ext (congrArg (fun x : S => x.1) h)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  have hScard : S.card = ∑ w ∈ Finset.range (J + 1), if -g ≤ (w : ℤ) then slotCount2 d w else 0 := by
    unfold S
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro w _
      split_ifs
      · exact card_jetExp_grade_order d w
      · simp
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      dsimp only at h1 h2
      split_ifs at h1 h2 <;> simp_all
  have hS_eq : ((S.card : ℕ) : ℤ) = columnCount2 J q g := by
    rw [hScard]
    unfold columnCount2
    dsimp only
    by_cases hneg : -g - 1 < 0
    · have hall : ∀ w ∈ Finset.range (J + 1), -g ≤ (w : ℤ) := fun w _ => by omega
      have hsum : (∑ w ∈ Finset.range (J + 1), if -g ≤ (w : ℤ) then slotCount2 d w else 0) =
          ∑ w ∈ Finset.range (J + 1), slotCount2 d w :=
        Finset.sum_congr rfl fun w hw => ite_eq_left (hall w hw)
      have hmin : min (J : ℤ) (-g - 1) = -g - 1 := by omega
      have hcz : cumulative (d : ℤ) (-g - 1) = 0 := by simp [cumulative, hneg]
      rw [hsum, hmin, hcz, sub_zero]
      exact sum_slotCount2_eq_cumulative d J
    · by_cases hbig : (J : ℤ) ≤ -g - 1
      · have hnone : ∀ w ∈ Finset.range (J + 1), ¬ (-g ≤ (w : ℤ)) := fun w hw => by
          have := Finset.mem_range.mp hw; omega
        have hsum : (∑ w ∈ Finset.range (J + 1), if -g ≤ (w : ℤ) then slotCount2 d w else 0) = 0 :=
          Finset.sum_eq_zero fun w hw => ite_eq_right (hnone w hw)
        have hmin : min (J : ℤ) (-g - 1) = (J : ℤ) := by omega
        rw [hsum, hmin, sub_self, Nat.cast_zero]
      · let lo : ℕ := (-g - 1).toNat
        have hlo_eq : (lo : ℤ) = -g - 1 := Int.toNat_of_nonneg (by omega)
        have hlo_lt : lo < J := by omega
        have hmin : min (J : ℤ) (-g - 1) = (lo : ℤ) := by omega
        rw [hmin, ← sum_slotCount2_eq_cumulative d J, ← sum_slotCount2_eq_cumulative d lo]
        have hsplit : (∑ w ∈ Finset.range (J + 1), slotCount2 d w) =
            (∑ w ∈ Finset.range (lo + 1), slotCount2 d w) +
            (∑ w ∈ Finset.range (J + 1), if -g ≤ (w : ℤ) then slotCount2 d w else 0) := by
          have hrange : Finset.range (J + 1) =
              Finset.range (lo + 1) ∪ (Finset.range (J + 1) \ Finset.range (lo + 1)) := by
            rw [Finset.union_sdiff_of_subset (Finset.range_mono (by omega))]
          have hdisj : Disjoint (Finset.range (lo + 1)) (Finset.range (J + 1) \ Finset.range (lo + 1)) :=
            Finset.disjoint_sdiff
          conv_lhs => rw [hrange, Finset.sum_union hdisj]
          congr 1
          conv_rhs => rw [hrange, Finset.sum_union hdisj]
          have hz : (∑ w ∈ Finset.range (lo + 1), if -g ≤ (w : ℤ) then slotCount2 d w else 0) = 0 :=
            Finset.sum_eq_zero fun w hw => ite_eq_right (by have := Finset.mem_range.mp hw; omega)
          rw [hz, zero_add]
          apply Finset.sum_congr rfl
          intro w hw
          have hnot := (Finset.mem_sdiff.mp hw).2
          rw [Finset.mem_range] at hnot
          exact (ite_eq_left (by omega)).symm
        omega
  exact (Int.ofNat_le.mpr hle).trans hS_eq.le

/-! ### 3. Direct Kernel Lower Bound via `K1_13_4_2_2_2.flag_kernel_bound` -/

private def inverseP2 : Fin 3 → Plane := ![MvPolynomial.X 2, MvPolynomial.X 0, MvPolynomial.X 1]

private theorem undo_P2 (f : Plane) : bind₁ inverseP2 (chart 0 f) = f := by
  rw [chart, bind₁_bind₁]
  have him : (fun i => bind₁ inverseP2 (K1_13_4_2_2_2.chartImage 0 i)) = MvPolynomial.X := by
    funext i; fin_cases i <;> simp [inverseP2, K1_13_4_2_2_2.chartImage]
  rw [him, bind₁_X_left]; rfl

private theorem undo_Q2 (f : Plane) : chart 1 (chart 1 f) = f := by
  simp only [chart, bind₁_bind₁]
  have him : (fun i => bind₁ (K1_13_4_2_2_2.chartImage 1) (K1_13_4_2_2_2.chartImage 1 i)) =
      MvPolynomial.X := by
    funext i; fin_cases i <;> simp [K1_13_4_2_2_2.chartImage]
  rw [him, bind₁_X_left]; rfl

private abbrev qOrdinary2 : Fin 3 → ℕ := ![1, 1, 0]
private abbrev qTangent2 : Fin 3 → ℕ := ![2, 1, 0]

private theorem original_kernel2 {m J q : ℕ} {g : ℤ} {f : Plane}
    (hd : f.IsWeightedHomogeneous degreeWeight (residualDegree2 J q))
    (hf : Meets (initialFlag2 m J q g) f) :
    ∃ hsrc : f ∈ PlaneSource2 J q g,
      (⟨f, hsrc⟩ : PlaneSource2 J q g) ∈ LinearMap.ker (planeContact2 m J q g) := by
  have hP : f ∈ restrictWeightedOrder Fin.val (-g).toNat := by
    rw [← undo_P2 f]
    apply bind₁_mem_restrictWeightedOrder _ (hf 0).2
    intro i; fin_cases i <;> apply X_mem_restrictWeightedOrder <;> decide
  have hQo : f ∈ restrictWeightedOrder qOrdinary2 ((residualDegree2 J q : ℤ) - (J / 2 : ℕ)).toNat := by
    rw [← undo_Q2 f]
    apply bind₁_mem_restrictWeightedOrder _ (hf 1).1
    intro i; fin_cases i <;> apply X_mem_restrictWeightedOrder <;> decide
  have hQw : f ∈ restrictWeightedOrder qTangent2 (2 * (residualDegree2 J q : ℤ) - (J : ℤ)).toNat := by
    rw [← undo_Q2 f]
    apply bind₁_mem_restrictWeightedOrder _ (hf 1).2
    intro i; fin_cases i <;> apply X_mem_restrictWeightedOrder <;> decide
  have hsrc : f ∈ PlaneSource2 J q g := by
    apply (mem_restrictSupport_iff L).mpr
    intro e he
    have hdeg := hd (mem_support_iff.mp he)
    have hn := mem_restrictWeightedOrder.mp hP e he
    have ho := mem_restrictWeightedOrder.mp hQo e he
    have hw := mem_restrictWeightedOrder.mp hQw e he
    change e.weight (fun _ => 1) = residualDegree2 J q ∧ -g ≤ (e.weight Fin.val : ℤ) ∧
      e.weight Fin.val ≤ J ∧ e 2 ≤ J / 2
    rw [degree_weight] at hdeg
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_three, smul_eq_mul, Nat.mul_comm] at hn ho hw ⊢
    omega
  refine ⟨hsrc, LinearMap.mem_ker.mpr ?_⟩
  apply (weightedTruncation_eq_zero_iff _ _ _).mpr
  exact (hf 2).2

theorem kernel_planeContact2_ge (m J q : ℕ) (g : ℤ) :
    kernelLower (residualDegree2 J q) (initialFlag2 m J q g) ≤
      (Module.finrank L (LinearMap.ker (planeContact2 m J q g)) : ℤ) := by
  have hres := flag_kernel_bound (residualDegree2 J q) (initialFlag2 m J q g)
  let S := LinearMap.ker (flagMap (residualDegree2 J q) (initialFlag2 m J q g))
  have h (f : S) := original_kernel2 (m := m) (J := J) (q := q) (g := g)
    (degree_homogeneous f.val) (meets_of_ker f)
  let Lmap : S →ₗ[L] Plane := (DegreeSpace (residualDegree2 J q)).subtype.comp S.subtype
  let Mmap := Lmap.codRestrict (PlaneSource2 J q g) (fun f => (h f).choose)
  let Nmap := Mmap.codRestrict (LinearMap.ker (planeContact2 m J q g)) (fun f => (h f).choose_spec)
  haveI : Module.Finite L (PlaneSource2 J q g) := by
    haveI : Fintype (planeExponents2 J q g) := (planeExponents2_finite J q g).fintype
    exact Module.Finite.of_basis (basisRestrictSupport L (planeExponents2 J q g))
  have hinj : Function.Injective Nmap := fun f f' hff' => by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun a : LinearMap.ker (planeContact2 m J q g) => (a.val : Plane)) hff'
  have hl : Module.finrank L S ≤ Module.finrank L (LinearMap.ker (planeContact2 m J q g)) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hnn : ¬ ((residualDegree2 J q : ℤ) < 0) := by omega
  simp only [kernelLower, hnn, ite_false]
  exact hres.trans (by exact_mod_cast hl)

theorem rank_planeContact2_le (m J q : ℕ) (g : ℤ) :
    Module.finrank L (LinearMap.range (planeContact2 m J q g)) ≤ blockBound2 m J q g := by
  haveI : Module.Finite L (PlaneSource2 J q g) := by
    haveI : Fintype (planeExponents2 J q g) := (planeExponents2_finite J q g).fintype
    exact Module.Finite.of_basis (basisRestrictSupport L (planeExponents2 J q g))
  let f := planeContact2 m J q g
  by_cases hcut : planeOrder2 m q g ≤ 0
  · have hz : f = 0 := by
      ext P : 1
      change MvPolynomial.weightedTruncation (![2, 0, 1] : Fin 3 → ℕ)
        (planeOrder2 m q g).toNat (MvPolynomial.bind₁ planeImage (P : Plane)) = 0
      apply (MvPolynomial.weightedTruncation_eq_zero_iff _ _ _).mpr
      simp [Int.toNat_of_nonpos hcut]
    change Module.finrank L (LinearMap.range f) ≤ _
    simp [hz, blockBound2, hcut]
  · have hdim := f.finrank_range_add_finrank_ker
    have hcols := finrank_planeSource2_le J q g
    have hbase := kernel_planeContact2_ge m J q g
    have hlower := max_le (Int.natCast_nonneg (Module.finrank L (LinearMap.ker f))) hbase
    change Module.finrank L (LinearMap.range f) ≤ _
    unfold blockBound2
    simp only [hcut, ite_false]
    have hbound : (Module.finrank L (LinearMap.range f) : ℤ) ≤
        columnCount2 J q g - max 0 (kernelLower (residualDegree2 J q) (initialFlag2 m J q g)) := by
      omega
    simpa using Int.toNat_le_toNat hbound

/-! ### 4. Reduction from `originBlock2` to `planeContact2` and `Capped2` Decomposition -/

private def stripped2 (J q : ℕ) (e : Exp) : PlaneExp :=
  Finsupp.equivFunOnFinite.symm ![e (some 0) - removed2 J q, e (some 1), e (some 2)]

private theorem source_grade2 (e : Exp) :
    e.weight gradeWeight = e (some 0) + e (some 1) + e (some 2) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_three, gradeWeight, add_assoc]

private theorem source_index2 (e : Exp) :
    e.weight indexWeight = e (some 1) + 2 * e (some 2) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_three, indexWeight,
    smul_eq_mul, Nat.mul_comm]

private theorem removed2_le {J q k : ℕ} (e : blockExponents2 J q k) :
    removed2 J q ≤ e.val (some 0) := by
  have hd := e.property.2.1; have hj := e.property.1.2
  rw [source_grade2] at hd; rw [source_index2] at hj
  simp only [removed2, residualDegree2]; omega

private theorem stripped2_mem {J q k : ℕ} (e : blockExponents2 J q k) :
    stripped2 J q e ∈ planeExponents2 J q (offset2 J k) := by
  have hd := e.property.2.1; have hj := e.property.1.2; have hg := e.property.2.2
  have ha := removed2_le e
  rw [source_grade2] at hd; rw [source_index2] at hj hg
  change (stripped2 J q e).weight (fun _ => 1) = residualDegree2 J q ∧
    -offset2 J k ≤ ((stripped2 J q e).weight Fin.val : ℤ) ∧
    (stripped2 J q e).weight Fin.val ≤ J ∧ (stripped2 J q e) 2 ≤ J / 2
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_three, stripped2, smul_eq_mul, Nat.mul_comm]
  simp only [removed2, residualDegree2] at *
  omega

private def encodeColumn2 (J q k : ℕ) (e : blockExponents2 J q k) :
    PlaneSource2 J q (offset2 J k) :=
  ⟨monomial (stripped2 J q e) 1,
    (monomial_mem_restrictSupport L).mpr (Or.inl (stripped2_mem e))⟩

private def encode2 (J q k : ℕ) : Block2 J q k →ₗ[L] PlaneSource2 J q (offset2 J k) :=
  (basisRestrictSupport L (blockExponents2 J q k)).constr L (encodeColumn2 J q k)

private theorem encode2_basis (J q k : ℕ) (e : blockExponents2 J q k) :
    ((encode2 J q k (basisRestrictSupport L (blockExponents2 J q k) e)) : Plane) =
      monomial (stripped2 J q e) 1 :=
  congrArg Subtype.val
    ((basisRestrictSupport L (blockExponents2 J q k)).constr_basis L (encodeColumn2 J q k) e)

local notation "T2" => (MvPolynomial.X (none : Option (Fin 3)) : Flat)
private def y2 (j : Fin 3) : Flat := MvPolynomial.X (some j)
private def scaledImage2 : Fin 3 → Flat := ![y2 0, T2 * y2 1, T2 ^ 2 * y2 2]

private theorem scaled2_plane_zero :
    bind₁ scaledImage2 (planeImage 0) = shearImage (some 0) := by
  simp [planeImage, scaledImage2, shearImage, y2]

private theorem scaled2_plane_one : bind₁ scaledImage2 (planeImage 1) = T2 * y2 1 := by
  simp [planeImage, scaledImage2]

private theorem scaled2_plane_two : bind₁ scaledImage2 (planeImage 2) = T2 ^ 2 * y2 2 := by
  simp [planeImage, scaledImage2]

private theorem bind_monomial_one2 {σ τ : Type*} [Fintype σ]
    (f : σ → MvPolynomial τ L) (e : σ →₀ ℕ) :
    bind₁ f (monomial e 1) = ∏ j, f j ^ e j := by
  rw [bind₁_monomial, C_1, one_mul]
  exact Finsupp.prod_fintype e (fun j n => f j ^ n) (fun _ => pow_zero _)

private theorem shifted_monomial2 (J q k : ℕ) (e : blockExponents2 J q k) :
    T2 ^ (-offset2 J k).toNat * shear (monomial e.val 1) =
      T2 ^ (offset2 J k).toNat * shearImage (some 0) ^ removed2 J q *
        bind₁ scaledImage2 (bind₁ planeImage (monomial (stripped2 J q e) 1)) := by
  have hi := e.property.2.2
  rw [source_index2] at hi
  have ht : (-offset2 J k).toNat + e.val none =
      (offset2 J k).toNat + e.val (some 1) + 2 * e.val (some 2) := by omega
  have ha : removed2 J q + (e.val (some 0) - removed2 J q) = e.val (some 0) := by
    have := removed2_le e; omega
  have hT : T2 ^ (-offset2 J k).toNat * T2 ^ e.val none =
      T2 ^ (offset2 J k).toNat * T2 ^ e.val (some 1) * T2 ^ (2 * e.val (some 2)) := by
    simpa only [pow_add] using congrArg (T2 ^ ·) ht
  have hA : shearImage (some 0) ^ e.val (some 0) =
      shearImage (some 0) ^ removed2 J q * shearImage (some 0) ^ (e.val (some 0) - removed2 J q) := by
    rw [← pow_add, ha]
  have hsrc : shear (monomial e.val 1) = T2 ^ e.val none *
      (shearImage (some 0) ^ e.val (some 0) * y2 1 ^ e.val (some 1) * y2 2 ^ e.val (some 2)) := by
    rw [shear, bind_monomial_one2, Fintype.prod_option, Fin.prod_univ_three]
    simp [shearImage, y2, mul_assoc]
  have hstr : bind₁ scaledImage2 (bind₁ planeImage (monomial (stripped2 J q e) 1)) =
      shearImage (some 0) ^ (e.val (some 0) - removed2 J q) *
        (T2 * y2 1) ^ e.val (some 1) * (T2 ^ 2 * y2 2) ^ e.val (some 2) := by
    rw [bind₁_bind₁, bind_monomial_one2, Fin.prod_univ_three]
    simp [scaled2_plane_zero, scaled2_plane_one, scaled2_plane_two, stripped2, mul_assoc]
  rw [hsrc, hstr]
  simp only [mul_pow, ← pow_mul]
  calc
    _ = (T2 ^ (-offset2 J k).toNat * T2 ^ e.val none) *
        (shearImage (some 0) ^ e.val (some 0) * y2 1 ^ e.val (some 1) * y2 2 ^ e.val (some 2)) := by
      ring
    _ = _ := by rw [hT, hA]; ring

private theorem shifted_shear2 (J q k : ℕ) (p : Block2 J q k) :
    T2 ^ (-offset2 J k).toNat * shear (p : Flat) =
      T2 ^ (offset2 J k).toNat * shearImage (some 0) ^ removed2 J q *
        bind₁ scaledImage2 (bind₁ planeImage (encode2 J q k p : Plane)) := by
  let l := (LinearMap.mulLeft L (T2 ^ (-offset2 J k).toNat)).comp
    (shear.toLinearMap.comp (Block2 J q k).subtype)
  let r := (LinearMap.mulLeft L (T2 ^ (offset2 J k).toNat * shearImage (some 0) ^ removed2 J q)).comp
    ((bind₁ scaledImage2).toLinearMap.comp ((bind₁ planeImage).toLinearMap.comp
      ((PlaneSource2 J q (offset2 J k)).subtype.comp (encode2 J q k))))
  have h : l = r := by
    apply (basisRestrictSupport L (blockExponents2 J q k)).ext
    intro e
    change T2 ^ (-offset2 J k).toNat *
      shear (↑(basisRestrictSupport L (blockExponents2 J q k) e) : Flat) =
        T2 ^ (offset2 J k).toNat * shearImage (some 0) ^ removed2 J q *
          bind₁ scaledImage2 (bind₁ planeImage
            (↑(encode2 J q k (basisRestrictSupport L (blockExponents2 J q k) e)) : Plane))
    rw [encode2_basis, coe_basisRestrictSupport_apply]
    exact shifted_monomial2 J q k e
  exact LinearMap.congr_fun h p

private def planeWeight2 : Fin 3 → ℕ := ![2, 0, 1]
private def scaledWeight2 (j : Fin 3) : ℕ := planeWeight2 j + 1

private theorem scaled_image_order2 (j : Fin 3) :
    scaledImage2 j ∈ restrictWeightedOrder contactWeight (scaledWeight2 j) := by
  have hy (j : Fin 3) : y2 j ∈ restrictWeightedOrder contactWeight 0 := by simp
  have he : y2 0 ∈ restrictWeightedOrder contactWeight 3 := X_mem_restrictWeightedOrder _ _ le_rfl
  have ht (n : ℕ) : T2 ^ n ∈ restrictWeightedOrder contactWeight n := by
    simpa using pow_mem_restrictWeightedOrder
      (X_mem_restrictWeightedOrder (R := L) contactWeight (none : Option (Fin 3)) (m := 1) le_rfl) n
  fin_cases j
  · simpa [scaledImage2, scaledWeight2, planeWeight2] using he
  · simpa [scaledImage2, scaledWeight2, planeWeight2] using mul_mem_restrictWeightedOrder (ht 1) (hy 1)
  · simpa [scaledImage2, scaledWeight2, planeWeight2] using mul_mem_restrictWeightedOrder (ht 2) (hy 2)

private theorem value_order2 : shearImage (some 0) ∈ restrictWeightedOrder contactWeight 1 := by
  have h (j : Fin 3) : scaledImage2 j ∈ restrictWeightedOrder contactWeight 1 :=
    restrictWeightedOrder_anti _ (Nat.le_add_left 1 (planeWeight2 j)) (scaled_image_order2 j)
  rw [← scaled2_plane_zero]
  simp only [planeImage, ite_true, map_add, map_sub, bind₁_X_right]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (h 0) (h 1)) (h 2)

private theorem order_of_t_power_mul2 {n m : ℕ} {p : Flat}
    (h : T2 ^ n * p ∈ restrictWeightedOrder contactWeight (m + n)) :
    p ∈ restrictWeightedOrder contactWeight m := by
  rw [MvPolynomial.X_pow_eq_monomial] at h
  intro e he
  have hh := mem_restrictWeightedOrder.mp h (Finsupp.single none n + e) (by
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp he)
  change m ≤ e.weight contactWeight
  simp only [map_add, Finsupp.weight_single, contactWeight, Option.elim_none,
    smul_eq_mul, mul_one] at hh ⊢
  omega

private theorem kernel_le2 (m J q k : ℕ) :
    LinearMap.ker ((planeContact2 m J q (offset2 J k)).comp (encode2 J q k)) ≤
      LinearMap.ker (originBlock2 m J q k) := by
  intro p hp
  let P : PlaneSource2 J q (offset2 J k) := encode2 J q k p
  let S : Plane := bind₁ planeImage (P : Plane)
  let cut := (planeOrder2 m q (offset2 J k)).toNat
  have hz : weightedTruncation planeWeight2 cut S = 0 := LinearMap.mem_ker.mp hp
  have hcontact := (weightedTruncation_eq_zero_iff _ _ _).mp hz
  have hgrade : (P : Plane).IsWeightedHomogeneous (fun _ : Fin 3 => 1) (residualDegree2 J q) :=
    fun e he => (P.property (mem_support_iff.mpr he)).1
  have hplane_gr (j : Fin 3) : (planeImage j).IsWeightedHomogeneous (fun _ : Fin 3 => 1) 1 := by
    have hx (i : Fin 3) := isWeightedHomogeneous_X L (fun _ : Fin 3 => (1 : ℕ)) i
    by_cases hj : j = 0
    · subst j; simpa [planeImage] using ((hx 0).add (hx 1)).sub (hx 2)
    · simpa [planeImage, hj] using hx j
  have hS : S.IsWeightedHomogeneous (fun _ : Fin 3 => 1) (residualDegree2 J q) :=
    hgrade.bind₁ hplane_gr
  have hscaled : S ∈ restrictWeightedOrder scaledWeight2 (cut + residualDegree2 J q) := by
    intro e he
    have hg := hS (mem_support_iff.mp he)
    have hc := mem_restrictWeightedOrder.mp hcontact e he
    change cut + residualDegree2 J q ≤ e.weight scaledWeight2
    have hws : e.weight scaledWeight2 = e.weight planeWeight2 + e.weight (fun _ => 1) := by
      simp [Finsupp.weight_eq_sum, scaledWeight2, smul_eq_mul, Nat.mul_add, Finset.sum_add_distrib]
    rw [hws, hg]
    exact Nat.add_le_add_right hc _
  have ht (n : ℕ) : T2 ^ n ∈ restrictWeightedOrder contactWeight n := by
    simpa using pow_mem_restrictWeightedOrder
      (X_mem_restrictWeightedOrder (R := L) contactWeight (none : Option (Fin 3)) (m := 1) le_rfl) n
  have hprod := mul_mem_restrictWeightedOrder
    (mul_mem_restrictWeightedOrder (ht (offset2 J k).toNat)
      (by simpa using pow_mem_restrictWeightedOrder value_order2 (removed2 J q)))
    (bind₁_mem_restrictWeightedOrder scaled_image_order2 hscaled)
  have hbound : m + (-offset2 J k).toNat ≤
      (offset2 J k).toNat + removed2 J q + (cut + residualDegree2 J q) := by
    change m + (-offset2 J k).toNat ≤ (offset2 J k).toNat + removed2 J q +
      (((m : ℤ) - (q : ℤ) - offset2 J k).toNat + residualDegree2 J q)
    simp only [removed2, residualDegree2]
    omega
  have hshift : T2 ^ (-offset2 J k).toNat * shear (p : Flat) ∈
      restrictWeightedOrder contactWeight (m + (-offset2 J k).toNat) := by
    rw [shifted_shear2]
    exact restrictWeightedOrder_anti _ hbound hprod
  apply LinearMap.mem_ker.mpr
  exact (weightedTruncation_eq_zero_iff _ _ _).mpr (order_of_t_power_mul2 hshift)

theorem rank_originBlock2_le_plane (m J q k : ℕ) :
    Module.finrank L (LinearMap.range (originBlock2 m J q k)) ≤
      Module.finrank L (LinearMap.range (planeContact2 m J q (offset2 J k))) := by
  haveI : Module.Finite L (Block2 J q k) := by
    haveI : Fintype (blockExponents2 J q k) := (blockExponents2_finite J q k).fintype
    exact Module.Finite.of_basis (basisRestrictSupport L (blockExponents2 J q k))
  let f := (planeContact2 m J q (offset2 J k)).comp (encode2 J q k)
  have hker := Submodule.finrank_mono (kernel_le2 m J q k)
  change Module.finrank L (LinearMap.ker f) ≤
    Module.finrank L (LinearMap.ker (originBlock2 m J q k)) at hker
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := (originBlock2 m J q k).finrank_range_add_finrank_ker
  haveI : Module.Finite L (PlaneSource2 J q (offset2 J k)) := by
    haveI : Fintype (planeExponents2 J q (offset2 J k)) := (planeExponents2_finite J q (offset2 J k)).fintype
    exact Module.Finite.of_basis (basisRestrictSupport L (planeExponents2 J q (offset2 J k)))
  exact (show Module.finrank L (LinearMap.range (originBlock2 m J q k)) ≤
      Module.finrank L (LinearMap.range f) by omega).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

/-- Any monomial with `e none ≥ m + e (some 1) + 2 e (some 2)` is killed by `origin2 m`! -/
private theorem origin2_monomial_high (m : ℕ) (e : Exp)
    (hhi : m ≤ e none) : origin2 m (monomial e 1) = 0 := by
  apply (weightedTruncation_eq_zero_iff _ _ _).mpr
  have hsrc : shear (monomial e 1) = T2 ^ e none *
      (shearImage (some 0) ^ e (some 0) * y2 1 ^ e (some 1) * y2 2 ^ e (some 2)) := by
    rw [shear, bind_monomial_one2, Fintype.prod_option, Fin.prod_univ_three]
    simp [shearImage, y2, mul_assoc]
  rw [AlgHom.toLinearMap_apply, hsrc]
  have ht : T2 ^ e none ∈ restrictWeightedOrder contactWeight (e none) := by
    simpa using pow_mem_restrictWeightedOrder
      (X_mem_restrictWeightedOrder (R := L) contactWeight (none : Option (Fin 3)) (m := 1) le_rfl) (e none)
  have h0 : shearImage (some 0) ^ e (some 0) * y2 1 ^ e (some 1) * y2 2 ^ e (some 2) ∈
      restrictWeightedOrder contactWeight 0 := by simp
  exact restrictWeightedOrder_anti _ hhi (by simpa using mul_mem_restrictWeightedOrder ht h0)

/-- Total rank bound for `origin2 m` on `Capped2 B J` (even without a `W` cutoff!):
`finrank L (range ((origin2 m).domRestrict (Capped2 B J))) ≤ nodeRank2 m B J`. -/
theorem finrank_cappedRange2_le (m B J : ℕ) :
    Module.finrank L (LinearMap.range ((origin2 m).domRestrict (Capped2 B J))) ≤
      nodeRank2 m B J := by
  let S : Finset (ℕ × ℕ) := (Finset.range (B + 1)) ×ˢ (Finset.range (m + J))
  let W : Submodule L Flat := ⨆ t ∈ S, LinearMap.range (originBlock2 m J t.1 t.2)
  have hsub : LinearMap.range ((origin2 m).domRestrict (Capped2 B J)) ≤ W := by
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    change origin2 m P ∈ W
    rw [P.as_sum, map_sum]
    apply Submodule.sum_mem
    intro e he
    have hel : Eligible2 B J e := hP he
    rw [show monomial e (P.coeff e) = P.coeff e • monomial e 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    apply Submodule.smul_mem
    by_cases hhi : m ≤ e none
    · rw [origin2_monomial_high m e hhi]; exact Submodule.zero_mem W
    · let q := e.weight gradeWeight
      let k := (e none + J) - e.weight indexWeight
      have hq : q ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by have := hel.1; omega)
      have hk : k ∈ Finset.range (m + J) := Finset.mem_range.mpr (by have := hel.2; omega)
      have hmem : e ∈ blockExponents2 J q k := by
        refine ⟨⟨le_rfl, hel.2⟩, rfl, ?_⟩
        unfold offset2 k
        have := hel.2
        omega
      have hmon : monomial e (1 : L) ∈ Block2 J q k :=
        (monomial_mem_restrictSupport L).mpr (Or.inl hmem)
      exact Submodule.mem_iSup_of_mem (q, k)
        (Submodule.mem_iSup_of_mem (Finset.mem_product.mpr ⟨hq, hk⟩) ⟨⟨monomial e 1, hmon⟩, rfl⟩)
  have hfin_block (t : ℕ × ℕ) : Module.Finite L (LinearMap.range (originBlock2 m J t.1 t.2)) := by
    haveI : Fintype (blockExponents2 J t.1 t.2) := (blockExponents2_finite J t.1 t.2).fintype
    haveI : Module.Finite L (Block2 J t.1 t.2) :=
      Module.Finite.of_basis (basisRestrictSupport L (blockExponents2 J t.1 t.2))
    exact Module.Finite.range (originBlock2 m J t.1 t.2)
  have hfin_biSup : ∀ T : Finset (ℕ × ℕ),
      Module.Finite L (⨆ t ∈ T, LinearMap.range (originBlock2 m J t.1 t.2) : Submodule L Flat) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : (⨆ t ∈ (∅ : Finset (ℕ × ℕ)), LinearMap.range (originBlock2 m J t.1 t.2)) = ⊥ := by simp
      rw [this]; infer_instance
    | insert a s _ ih =>
      rw [Finset.iSup_insert]
      haveI := hfin_block a
      haveI := ih
      infer_instance
  haveI : Module.Finite L W := hfin_biSup S
  have hle_W := Submodule.finrank_mono hsub
  have hsup_le : ∀ (T : Finset (ℕ × ℕ)),
      Module.finrank L (⨆ t ∈ T, LinearMap.range (originBlock2 m J t.1 t.2) : Submodule L Flat) ≤
        ∑ t ∈ T, Module.finrank L (LinearMap.range (originBlock2 m J t.1 t.2)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : (⨆ t ∈ (∅ : Finset (ℕ × ℕ)), LinearMap.range (originBlock2 m J t.1 t.2)) = ⊥ := by simp
      rw [this, finrank_bot, Finset.sum_empty]
    | insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      haveI := hfin_block a
      haveI := hfin_biSup s
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (originBlock2 m J a.1 a.2))
        (⨆ t ∈ s, LinearMap.range (originBlock2 m J t.1 t.2))
      omega
  refine hle_W.trans ((hsup_le S).trans ?_)
  rw [Finset.sum_product]
  unfold nodeRank2
  apply Finset.sum_le_sum; intro q _
  apply Finset.sum_le_sum; intro k _
  exact (rank_originBlock2_le_plane m J q k).trans (rank_planeContact2_le m J q (offset2 J k))

/-! ### 5. Bridge from `Source2` (`atPhysical2`) to `Flat` (`shear ∘ normalize`) -/

/-- Extract the coefficient of a fixed seed monomial `u : Fin 2 →₀ ℕ` as a `Flat` polynomial! -/
def flatSlice2 (u : Fin 2 →₀ ℕ) : Source2 →ₗ[L] Flat where
  toFun P :=
    ∑ e ∈ P.support, ∑ a ∈ (P.coeff e).support,
      MvPolynomial.monomial (e.optionElim a) (coeffAt2 P e a u)
  map_add' P Q := by
    apply MvPolynomial.ext; intro d
    have hcoeff (R : Source2) :
        (∑ e ∈ R.support, ∑ a ∈ (R.coeff e).support,
          MvPolynomial.monomial (e.optionElim a) (coeffAt2 R e a u)).coeff d =
        coeffAt2 R d.some (d none) u := by
      simp only [MvPolynomial.coeff_sum]
      by_cases he : d.some ∈ R.support
      · rw [Finset.sum_eq_single d.some]
        · by_cases ha : d none ∈ (R.coeff d.some).support
          · rw [Finset.sum_eq_single (d none)]
            · rw [Finsupp.optionElim_some, MvPolynomial.coeff_monomial, if_pos rfl]
            · intro a _ hne
              rw [MvPolynomial.coeff_monomial, if_neg]
              intro h; exact hne (by simpa using congrArg (fun f : Exp => f none) h)
            · intro h; exact (h ha).elim
          · rw [Finset.sum_eq_zero]
            · have hz : (R.coeff d.some).coeff (d none) = 0 := Polynomial.notMem_support_iff.mp ha
              simp [coeffAt2, hz]
            · intro a ha'
              rw [MvPolynomial.coeff_monomial, if_neg]
              intro h
              have : a = d none := by simpa using congrArg (fun f : Exp => f none) h
              exact ha (this ▸ ha')
        · intro e _ hne
          apply Finset.sum_eq_zero; intro a _
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro h; apply hne
          ext j; simpa using congrArg (fun f : Exp => f (some j)) h
        · intro h; exact (h he).elim
      · rw [Finset.sum_eq_zero]
        · have hz : R.coeff d.some = 0 := MvPolynomial.notMem_support_iff.mp he
          simp [coeffAt2, hz]
        · intro e he'
          apply Finset.sum_eq_zero; intro a _
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro h; apply he
          have : e = d.some := by ext j; simpa using congrArg (fun f : Exp => f (some j)) h
          exact this ▸ he'
    rw [MvPolynomial.coeff_add, hcoeff (P + Q), hcoeff P, hcoeff Q, coeffAt2_add]
  map_smul' c P := by
    apply MvPolynomial.ext; intro d
    have hcoeff (R : Source2) :
        (∑ e ∈ R.support, ∑ a ∈ (R.coeff e).support,
          MvPolynomial.monomial (e.optionElim a) (coeffAt2 R e a u)).coeff d =
        coeffAt2 R d.some (d none) u := by
      simp only [MvPolynomial.coeff_sum]
      by_cases he : d.some ∈ R.support
      · rw [Finset.sum_eq_single d.some]
        · by_cases ha : d none ∈ (R.coeff d.some).support
          · rw [Finset.sum_eq_single (d none)]
            · rw [Finsupp.optionElim_some, MvPolynomial.coeff_monomial, if_pos rfl]
            · intro a _ hne
              rw [MvPolynomial.coeff_monomial, if_neg]
              intro h; exact hne (by simpa using congrArg (fun f : Exp => f none) h)
            · intro h; exact (h ha).elim
          · rw [Finset.sum_eq_zero]
            · have hz : (R.coeff d.some).coeff (d none) = 0 := Polynomial.notMem_support_iff.mp ha
              simp [coeffAt2, hz]
            · intro a ha'
              rw [MvPolynomial.coeff_monomial, if_neg]
              intro h
              have : a = d none := by simpa using congrArg (fun f : Exp => f none) h
              exact ha (this ▸ ha')
        · intro e _ hne
          apply Finset.sum_eq_zero; intro a _
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro h; apply hne
          ext j; simpa using congrArg (fun f : Exp => f (some j)) h
        · intro h; exact (h he).elim
      · rw [Finset.sum_eq_zero]
        · have hz : R.coeff d.some = 0 := MvPolynomial.notMem_support_iff.mp he
          simp [coeffAt2, hz]
        · intro e he'
          apply Finset.sum_eq_zero; intro a _
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro h; apply he
          have : e = d.some := by ext j; simpa using congrArg (fun f : Exp => f (some j)) h
          exact this ▸ he'
    rw [RingHom.id_apply, MvPolynomial.coeff_smul, hcoeff (c • P), hcoeff P, coeffAt2_smul,
      smul_eq_mul]

theorem coeff_flatSlice2 (u : Fin 2 →₀ ℕ) (P : Source2) (d : Exp) :
    (flatSlice2 u P).coeff d = coeffAt2 P d.some (d none) u := by
  change (∑ e ∈ P.support, ∑ a ∈ (P.coeff e).support,
    MvPolynomial.monomial (e.optionElim a) (coeffAt2 P e a u)).coeff d = _
  simp only [MvPolynomial.coeff_sum]
  by_cases he : d.some ∈ P.support
  · rw [Finset.sum_eq_single d.some]
    · by_cases ha : d none ∈ (P.coeff d.some).support
      · rw [Finset.sum_eq_single (d none)]
        · rw [Finsupp.optionElim_some, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro a _ hne
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro h; exact hne (by simpa using congrArg (fun f : Exp => f none) h)
        · intro h; exact (h ha).elim
      · rw [Finset.sum_eq_zero]
        · have hz : (P.coeff d.some).coeff (d none) = 0 := Polynomial.notMem_support_iff.mp ha
          simp [coeffAt2, hz]
        · intro a ha'
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro h
          have : a = d none := by simpa using congrArg (fun f : Exp => f none) h
          exact ha (this ▸ ha')
    · intro e _ hne
      apply Finset.sum_eq_zero; intro a _
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h; apply hne
      ext j; simpa using congrArg (fun f : Exp => f (some j)) h
    · intro h; exact (h he).elim
  · rw [Finset.sum_eq_zero]
    · have hz : P.coeff d.some = 0 := MvPolynomial.notMem_support_iff.mp he
      simp [coeffAt2, hz]
    · intro e he'
      apply Finset.sum_eq_zero; intro a _
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h; apply he
      have : e = d.some := by ext j; simpa using congrArg (fun f : Exp => f (some j)) h
      exact this ▸ he'

/-- `flatSlice2 u` commutes with `atPhysical2 x rL` into `shear ∘ normalize x rL`! -/
theorem flatSlice2_atPhysical2 (u : Fin 2 →₀ ℕ) (x rL : L) (P : Source2) :
    flatSlice2 u (atPhysical2 x rL P) = shear (K1_13_4_2_2.normalize x rL (flatSlice2 u P)) := by
  -- Embed `Flat →ₐ[L] Source2` sending `X none ↦ C X`, `X (some j) ↦ X j`:
  let embFlat : Flat →ₐ[L] Source2 :=
    MvPolynomial.aeval (fun v : Option (Fin 3) =>
      v.elim (MvPolynomial.C (Polynomial.X (R := SeedPoly))) (fun j => MvPolynomial.X j))
  have hcomm_emb : (atPhysical2 x rL).comp embFlat =
      embFlat.comp (shear.comp (K1_13_4_2_2.normalize x rL)) := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | none =>
      simp [embFlat, atPhysical2, shear, K1_13_4_2_2.normalize, shearImage]; ring
    | some j =>
      have h1 : K1_13_4_2_2.normalize x rL (MvPolynomial.X (some 1)) = MvPolynomial.X (some 1) :=
        ReedSolomon.HiddenDerivative.globalPointTranslation_Y_succ x rL (0 : Fin 2)
      have h2 : K1_13_4_2_2.normalize x rL (MvPolynomial.X (some 2)) = MvPolynomial.X (some 2) :=
        ReedSolomon.HiddenDerivative.globalPointTranslation_Y_succ x rL (1 : Fin 2)
      fin_cases j
      · simp [embFlat, atPhysical2, shear, K1_13_4_2_2.normalize, shearImage]
        ring
      · simp [embFlat, atPhysical2, shear, h1, shearImage]
      · simp [embFlat, atPhysical2, shear, h2, shearImage]
  have hslice_mul (s : SeedPoly) (F : Flat) :
      flatSlice2 u (MvPolynomial.C (Polynomial.C s) * embFlat F) = (s.coeff u) • F := by
    apply MvPolynomial.ext; intro d
    rw [coeff_flatSlice2, MvPolynomial.coeff_smul, smul_eq_mul, coeffAt2, MvPolynomial.coeff_C_mul,
      Polynomial.coeff_C_mul]
    have hem_mon (e : Exp) (c : L) :
        embFlat (MvPolynomial.monomial e c) =
          MvPolynomial.monomial e.some (Polynomial.monomial (e none) (MvPolynomial.C c)) := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, Finsupp.prod_fintype _ _ (by intro v; simp), Fintype.prod_option,
        Finsupp.prod_fintype _ _ (by intro j; simp)]
      simp only [embFlat, MvPolynomial.aeval_C, map_mul, map_pow, map_prod,
        MvPolynomial.aeval_X, Option.elim_none, Option.elim_some]
      have halg : algebraMap L Source2 c = MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) := by
        rw [IsScalarTower.algebraMap_apply L (Polynomial SeedPoly) Source2,
          MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply L SeedPoly (Polynomial SeedPoly),
          Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
      rw [halg, ← map_pow MvPolynomial.C, ← mul_assoc, ← map_mul MvPolynomial.C]
      rfl
    have hemb_coeff : ((embFlat F).coeff d.some).coeff (d none) = MvPolynomial.C (F.coeff d) := by
      induction F using MvPolynomial.induction_on' with
      | add F₁ F₂ h₁ h₂ => simp [h₁, h₂]
      | monomial e c =>
        rw [hem_mon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        by_cases h1 : e.some = d.some
        · rw [ite_eq_left h1, Polynomial.coeff_monomial, Finsupp.single_apply]
          by_cases h2 : e none = d none
          · have heq : e = d := by
              rw [← Finsupp.optionElim_some e, ← Finsupp.optionElim_some d, h1, h2]
            rw [ite_eq_left h2, ite_eq_left heq]
          · have hne : e ≠ d := fun h => h2 (by rw [h])
            rw [ite_eq_right h2, ite_eq_right hne, map_zero]
        · have hne : e ≠ d := fun h => h1 (by rw [h])
          rw [ite_eq_right h1, ite_eq_right hne, Polynomial.coeff_zero, map_zero]
    rw [hemb_coeff, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
  induction P using MvPolynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | monomial e f =>
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂ => simp only [map_add (MvPolynomial.monomial e), map_add, h₁, h₂]
    | monomial a s =>
      have hfac : MvPolynomial.monomial e (Polynomial.monomial a s) =
          MvPolynomial.C (Polynomial.C s) * embFlat (MvPolynomial.monomial (e.optionElim a) 1) := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul, Finsupp.prod_fintype _ _ (by intro j; simp),
          Finsupp.prod_fintype _ _ (by intro w; simp), Fintype.prod_option]
        simp only [embFlat, MvPolynomial.aeval_C, map_one, one_mul, map_mul, map_pow, map_prod,
          MvPolynomial.aeval_X, Option.elim_none, Option.elim_some, Finsupp.optionElim_apply_none,
          Finsupp.optionElim_apply_some]
        rw [← map_pow MvPolynomial.C, ← mul_assoc, ← map_mul MvPolynomial.C]
      have hat_C : atPhysical2 x rL (MvPolynomial.C (Polynomial.C s)) =
          MvPolynomial.C (Polynomial.C s) := by simp [atPhysical2]
      rw [hfac, map_mul, hat_C]
      have hce := AlgHom.congr_fun hcomm_emb (MvPolynomial.monomial (e.optionElim a) 1)
      simp only [AlgHom.comp_apply] at hce
      rw [hce, hslice_mul, hslice_mul, map_smul, map_smul]

theorem flatSlice2_mem_capped2 {h B J U W : ℕ} (u : Fin 2 →₀ ℕ) {P : Source2}
    (hP : P ∈ ambient2 h B J U W) : flatSlice2 u P ∈ Capped2 B J := by
  intro d hd
  have hnz : (flatSlice2 u P).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [coeff_flatSlice2] at hnz
  have hel : trueEligible2 h B J U W d.some (d none) u := by
    by_contra hnot; exact hnz (hP d.some (d none) u hnot)
  refine ⟨?_, ?_⟩
  · rw [source_grade2]; exact hel.1
  · rw [source_index2]; exact hel.2.1

theorem normalize_mem_capped2 {B J : ℕ} {Q : Flat} (h : Q ∈ Capped2 B J) (x rL : L) :
    K1_13_4_2_2.normalize x rL Q ∈ Capped2 B J := by
  have preserve (w : Option (Fin 3) → ℕ) (a : ℕ)
      (hQ : ∀ e ∈ Q.support, e.weight w ≤ a) :
      ∀ e ∈ (K1_13_4_2_2.normalize x rL Q).support, e.weight w ≤ a :=
    mem_restrictWeightAtMost.mp
      (ReedSolomon.HiddenDerivative.globalPointTranslation_mem_restrictWeightAtMost
        (Nat.zero_le _) (Nat.zero_le _) x rL (mem_restrictWeightAtMost.mpr hQ))
  intro e he
  exact ⟨preserve gradeWeight B (fun t ht => (h ht).1) e he,
    preserve indexWeight J (fun t ht => (h ht).2) e he⟩

/-! ### 6. Single-Node and Full Physical Codimension Bounds (`physical_codim_le2`) -/

/-- Contact subspace at a single node `(x, rL)` of order `m`. -/
def singleContact2 (x rL : L) (m : ℕ) : Submodule L Source2 where
  carrier := {P | ∀ e a u, a + 3 * e 0 < m → coeffAt2 (atPhysical2 x rL P) e a u = 0}
  zero_mem' := fun e a u _ => by simp [coeffAt2]
  add_mem' := fun hP hQ e a u hlt => by
    rw [map_add, coeffAt2_add, hP e a u hlt, hQ e a u hlt, add_zero]
  smul_mem' := fun c _ hP e a u hlt => by
    rw [map_smul, coeffAt2_smul, hP e a u hlt, mul_zero]

/-- Single-node contact codimension bound inside `ambient2 h B J U W`. -/
theorem single_node_codim_le2 {h m B J U W : ℕ} (x rL : L) :
    Module.finrank L (ambient2 h B J U W) ≤
      triangle U * nodeRank2 m B J +
        Module.finrank L (ambient2 h B J U W ⊓ singleContact2 x rL m : Submodule L Source2) := by
  haveI : Module.Finite L (ambient2 h B J U W) := ambient2_finite h B J U W
  let R := LinearMap.range ((origin2 m).domRestrict (Capped2 B J))
  let nodeIn (u : seedExpFinset U) : ambient2 h B J U W →ₗ[L] Capped2 B J :=
    (((K1_13_4_2_2.normalize x rL).toLinearMap.comp (flatSlice2 u.1)).comp
      (ambient2 h B J U W).subtype).codRestrict (Capped2 B J)
        (fun P => normalize_mem_capped2 (flatSlice2_mem_capped2 u.1 P.2) x rL)
  let A : ambient2 h B J U W →ₗ[L] (seedExpFinset U → R) :=
    LinearMap.pi fun u => ((origin2 m).domRestrict (Capped2 B J)).rangeRestrict.comp (nodeIn u)
  have hker_mem (P : LinearMap.ker A) : (P.1 : Source2) ∈ singleContact2 x rL m := by
    intro e a u hlt
    by_cases hu : u ∈ seedExpFinset U
    · have h0 := congrFun (LinearMap.mem_ker.mp P.2) ⟨u, hu⟩
      have hval : origin2 m (K1_13_4_2_2.normalize x rL (flatSlice2 u P.1.1)) = 0 :=
        congrArg Subtype.val h0
      have hc := congrArg (fun Q : Flat => Q.coeff (e.optionElim a)) hval
      rw [origin2, LinearMap.comp_apply, coeff_weightedTruncation] at hc
      have hwt : (e.optionElim a).weight contactWeight < m := by
        rw [K1_13_4_2_2.contactWeight_eq]; exact hlt
      rw [ite_eq_left hwt, MvPolynomial.coeff_zero, AlgHom.toLinearMap_apply,
        ← flatSlice2_atPhysical2, coeff_flatSlice2, Finsupp.some_optionElim,
        Finsupp.optionElim_apply_none] at hc
      exact hc
    · have hfl0 : flatSlice2 u P.1.1 = 0 := by
        apply MvPolynomial.ext; intro d
        rw [coeff_flatSlice2, MvPolynomial.coeff_zero]
        exact P.1.2 d.some (d none) u (fun hel => hu (mem_seedExpFinset.mpr hel.2.2.1))
      have h0 : flatSlice2 u (atPhysical2 x rL P.1.1) = 0 := by
        rw [flatSlice2_atPhysical2, hfl0, map_zero, map_zero]
      have hc := congrArg (fun Q : Flat => Q.coeff (e.optionElim a)) h0
      rw [coeff_flatSlice2, Finsupp.some_optionElim, Finsupp.optionElim_apply_none,
        MvPolynomial.coeff_zero] at hc
      exact hc
  let f : LinearMap.ker A →ₗ[L] (ambient2 h B J U W ⊓ singleContact2 x rL m : Submodule L Source2) :=
    ((ambient2 h B J U W).subtype.comp (LinearMap.ker A).subtype).codRestrict _
      (fun P => Submodule.mem_inf.mpr ⟨P.1.2, hker_mem P⟩)
  have hf : Function.Injective f := fun P Q hPQ => by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (fun x : ↥(ambient2 h B J U W ⊓ singleContact2 x rL m : Submodule L Source2) =>
      (x : Source2)) hPQ
  haveI : Module.Finite L R := by
    let S : Finset (ℕ × ℕ) := (Finset.range (B + 1)) ×ˢ (Finset.range (m + J))
    let W' : Submodule L Flat := ⨆ t ∈ S, LinearMap.range (originBlock2 m J t.1 t.2)
    have hsubR : R ≤ W' := by
      rintro _ ⟨⟨P, hP⟩, rfl⟩
      change origin2 m P ∈ W'
      rw [P.as_sum, map_sum]
      apply Submodule.sum_mem; intro e he
      have hel : Eligible2 B J e := hP he
      rw [show monomial e (P.coeff e) = P.coeff e • monomial e 1 by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
      apply Submodule.smul_mem
      by_cases hhi : m ≤ e none
      · rw [origin2_monomial_high m e hhi]; exact Submodule.zero_mem W'
      · let q := e.weight gradeWeight
        let k := (e none + J) - e.weight indexWeight
        have hq : q ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by have := hel.1; omega)
        have hk : k ∈ Finset.range (m + J) := Finset.mem_range.mpr (by have := hel.2; omega)
        have hmem : e ∈ blockExponents2 J q k := by
          refine ⟨⟨le_rfl, hel.2⟩, rfl, ?_⟩; unfold offset2 k; have := hel.2; omega
        exact Submodule.mem_iSup_of_mem (q, k)
          (Submodule.mem_iSup_of_mem (Finset.mem_product.mpr ⟨hq, hk⟩)
            ⟨⟨monomial e 1, (monomial_mem_restrictSupport L).mpr (Or.inl hmem)⟩, rfl⟩)
    have hfin_biSup : ∀ T : Finset (ℕ × ℕ),
        Module.Finite L (⨆ t ∈ T, LinearMap.range (originBlock2 m J t.1 t.2) : Submodule L Flat) := by
      have hfb (t : ℕ × ℕ) : Module.Finite L (LinearMap.range (originBlock2 m J t.1 t.2)) := by
        haveI : Fintype (blockExponents2 J t.1 t.2) := (blockExponents2_finite J t.1 t.2).fintype
        haveI : Module.Finite L (Block2 J t.1 t.2) :=
          Module.Finite.of_basis (basisRestrictSupport L (blockExponents2 J t.1 t.2))
        exact Module.Finite.range (originBlock2 m J t.1 t.2)
      intro T
      induction T using Finset.induction_on with
      | empty =>
        have : (⨆ t ∈ (∅ : Finset (ℕ × ℕ)), LinearMap.range (originBlock2 m J t.1 t.2)) = ⊥ := by simp
        rw [this]; infer_instance
      | insert a s _ ih =>
        rw [Finset.iSup_insert]; haveI := hfb a; haveI := ih; infer_instance
    haveI : Module.Finite L W' := hfin_biSup S
    haveI : IsNoetherian L W' := isNoetherian_of_isNoetherianRing_of_finite L W'
    exact Module.Finite.of_injective (Submodule.inclusion hsubR) (Submodule.inclusion_injective hsubR)
  haveI : IsNoetherian L (ambient2 h B J U W) :=
    isNoetherian_of_isNoetherianRing_of_finite L (ambient2 h B J U W)
  haveI : Module.Finite L (ambient2 h B J U W ⊓ singleContact2 x rL m : Submodule L Source2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
  have hk := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hr : Module.finrank L (LinearMap.range A) ≤ triangle U * nodeRank2 m B J := by
    refine (Submodule.finrank_le (LinearMap.range A)).trans ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      card_seedExpFinset, nsmul_eq_mul]
    exact Nat.mul_le_mul_left _ (finrank_cappedRange2_le m B J)
  have hnull := LinearMap.finrank_range_add_finrank_ker A
  omega

/-- Subadditivity of codimension inside a finite-dimensional `L`-subspace `V ≤ Source2`. -/
private theorem codim_inf_le2 (V U W : Submodule L Source2) [Module.Finite L V] :
    Module.finrank L V - Module.finrank L (V ⊓ (U ⊓ W) : Submodule L Source2) ≤
      (Module.finrank L V - Module.finrank L (V ⊓ U : Submodule L Source2)) +
      (Module.finrank L V - Module.finrank L (V ⊓ W : Submodule L Source2)) := by
  have he : (V ⊓ U) ⊓ (V ⊓ W) = V ⊓ (U ⊓ W) := by
    apply le_antisymm
    · exact le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
    · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (le_inf inf_le_left (inf_le_right.trans inf_le_right))
  haveI : IsNoetherian L V := isNoetherian_of_isNoetherianRing_of_finite L V
  haveI : Module.Finite L (V ⊓ U : Submodule L Source2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
  haveI : Module.Finite L (V ⊓ W : Submodule L Source2) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective inf_le_left)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ U) (V ⊓ W)
  rw [he] at h
  have hsup : Module.finrank L ((V ⊓ U) ⊔ (V ⊓ W) : Submodule L Source2) ≤ Module.finrank L V :=
    Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  omega

/-- Main parametric physical contact codimension bound across ALL `k : I` nodes! -/
theorem physical_codim_le2 {h m B J U W : ℕ} (word : I → L) :
    Module.finrank L (ambient2 h B J U W) ≤
      Fintype.card I * (triangle U * nodeRank2 m B J) +
        Module.finrank L (contacted2 h word m B J U W) := by
  haveI : Module.Finite L (ambient2 h B J U W) := ambient2_finite h B J U W
  have hphys : physical2 word m = (Finset.univ : Finset I).inf (fun k => singleContact2 (nodeL k) (word k) m) := by
    ext P
    simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, Finset.mem_univ, forall_true_left]
    rfl
  have hind : ∀ T : Finset I,
      Module.finrank L (ambient2 h B J U W) -
        Module.finrank L (ambient2 h B J U W ⊓ T.inf (fun k => singleContact2 (nodeL k) (word k) m) : Submodule L Source2) ≤
      T.card * (triangle U * nodeRank2 m B J) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      rw [show (∅ : Finset I).inf (fun k => singleContact2 (nodeL k) (word k) m) = ⊤ from rfl,
        inf_top_eq, Finset.card_empty, Nat.zero_mul, Nat.sub_self]
    | insert k T hk ih =>
      rw [Finset.inf_insert, Finset.card_insert_of_notMem hk, Nat.succ_mul]
      have h1 : Module.finrank L (ambient2 h B J U W) -
          Module.finrank L (ambient2 h B J U W ⊓ singleContact2 (nodeL k) (word k) m : Submodule L Source2) ≤
          triangle U * nodeRank2 m B J := by
        have := single_node_codim_le2 (h := h) (m := m) (B := B) (J := J) (U := U) (W := W) (nodeL k) (word k)
        omega
      exact (codim_inf_le2 _ _ _).trans (by omega)
  have hall := hind Finset.univ
  rw [← hphys, Finset.card_univ] at hall
  change Module.finrank L (ambient2 h B J U W) -
      Module.finrank L (contacted2 h word m B J U W) ≤ _ at hall
  omega

/-! ### 7. Verified Value for `(m = 160, B = 222, J = 64)` -/

/-- Exact verified node-contact rank for `(m = 160, B = 222, J = 64)` (`Powers = 0`). -/
private def gradeRank2 (m J q : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + J), blockBound2 m J q (offset2 J k)

private def windowRank2 (m J a n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, gradeRank2 m J (a + j)

private theorem nodeRank2_split (m B J : ℕ) :
    nodeRank2 m B J = windowRank2 m J 0 (B + 1) := by
  simp [nodeRank2, windowRank2, gradeRank2]

private theorem windowRank2_add (m J a n₁ n₂ : ℕ) :
    windowRank2 m J a (n₁ + n₂) = windowRank2 m J a n₁ + windowRank2 m J (a + n₁) n₂ := by
  unfold windowRank2
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_assoc]

end

section ComputableNodeRank
open K1_13_4_2_2 (triangular cumulative kernelLower)

private def colengthFast (o w : ℤ) : ℤ :=
  let u := max 0 (max o ((w + 1) / 2))
  let v := max u w
  triangular u + triangular (v - u)

private def blockBound2Fast (m J q k : ℕ) : ℕ :=
  let g : ℤ := (k : ℤ) - (J : ℤ)
  let po : ℤ := (m : ℤ) - (q : ℤ) - g
  if po ≤ 0 then 0
  else
    let d : ℤ := min q J
    let cc := cumulative d J - cumulative d (min (J : ℤ) (-g - 1))
    let kl := triangular (d + 1) -
      (colengthFast 0 (-g) + colengthFast (d - (J / 2 : ℕ)) (2 * d - (J : ℤ)) + colengthFast 0 po)
    (cc - max 0 kl).toNat

private theorem blockBound2Fast_eq (m J q k : ℕ) :
    blockBound2Fast m J q k = blockBound2 m J q (offset2 J k) := by
  unfold blockBound2Fast blockBound2 planeOrder2 offset2 columnCount2 residualDegree2
    kernelLower initialFlag2 colengthFast
  dsimp only
  by_cases hpo : (m : ℤ) - (q : ℤ) - ((k : ℤ) - (J : ℤ)) ≤ 0
  · simp [hpo]
  · have hnonneg' : ¬ (min (q : ℤ) (J : ℤ)) < 0 := by omega
    simp [hpo, hnonneg', Fin.sum_univ_three, K1_13_4_2_2.colength, residualDegree2, planeOrder2,
      add_assoc]

private def sumPow2 (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | d + 1 => sumPow2 f a d + sumPow2 f (a + 2 ^ d) d

private theorem sumPow2_eq (f : ℕ → ℕ) (d : ℕ) : ∀ a,
    sumPow2 f a d = ∑ j ∈ Finset.range (2 ^ d), f (a + j) := by
  induction d with
  | zero => intro a; simp [sumPow2]
  | succ d ih =>
    intro a
    rw [sumPow2, ih a, ih (a + 2 ^ d), pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [Nat.add_assoc]

private def gradeRank2Fast (q : ℕ) : ℕ :=
  let f := blockBound2Fast 160 64 q
  sumPow2 f 0 7 + sumPow2 f 128 6 + sumPow2 f 192 5

private theorem gradeRank2Fast_eq (q : ℕ) :
    gradeRank2Fast q = gradeRank2 160 64 q := by
  unfold gradeRank2Fast gradeRank2
  dsimp only
  rw [sumPow2_eq, sumPow2_eq, sumPow2_eq]
  change (∑ j ∈ Finset.range 128, blockBound2Fast 160 64 q (0 + j)) +
      (∑ j ∈ Finset.range 64, blockBound2Fast 160 64 q (128 + j)) +
      (∑ j ∈ Finset.range 32, blockBound2Fast 160 64 q (192 + j)) =
    ∑ k ∈ Finset.range (128 + (64 + 32)), blockBound2 160 64 q (offset2 64 k)
  rw [Finset.sum_range_add, Finset.sum_range_add, ← Nat.add_assoc]
  have heq : ∀ a n, (∑ j ∈ Finset.range n, blockBound2Fast 160 64 q (a + j)) =
      ∑ j ∈ Finset.range n, blockBound2 160 64 q (offset2 64 (a + j)) := by
    intro a n; apply Finset.sum_congr rfl; intro j _; exact blockBound2Fast_eq 160 64 q (a + j)
  rw [heq 0 128, heq 128 64, heq 192 32]
  simp only [Nat.zero_add, ← Nat.add_assoc]

private theorem window32_eq (a : ℕ) :
    sumPow2 gradeRank2Fast a 5 = windowRank2 160 64 a 32 := by
  rw [sumPow2_eq]
  unfold windowRank2
  apply Finset.sum_congr rfl; intro j _; exact gradeRank2Fast_eq (a + j)

private theorem window31_eq :
    sumPow2 gradeRank2Fast 192 4 + sumPow2 gradeRank2Fast 208 3 +
      sumPow2 gradeRank2Fast 216 2 + sumPow2 gradeRank2Fast 220 1 +
      sumPow2 gradeRank2Fast 222 0 = windowRank2 160 64 192 31 := by
  rw [sumPow2_eq, sumPow2_eq, sumPow2_eq, sumPow2_eq, sumPow2_eq]
  unfold windowRank2
  change (∑ j ∈ Finset.range 16, gradeRank2Fast (192 + j)) +
      (∑ j ∈ Finset.range 8, gradeRank2Fast (208 + j)) +
      (∑ j ∈ Finset.range 4, gradeRank2Fast (216 + j)) +
      (∑ j ∈ Finset.range 2, gradeRank2Fast (220 + j)) +
      (∑ j ∈ Finset.range 1, gradeRank2Fast (222 + j)) =
    ∑ j ∈ Finset.range (16 + (8 + (4 + (2 + 1)))), gradeRank2 160 64 (192 + j)
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have heq : ∀ a n, (∑ j ∈ Finset.range n, gradeRank2Fast (a + j)) =
      ∑ j ∈ Finset.range n, gradeRank2 160 64 (a + j) := by
    intro a n; apply Finset.sum_congr rfl; intro j _; exact gradeRank2Fast_eq (a + j)
  rw [heq 192 16, heq 208 8, heq 216 4, heq 220 2, heq 222 1]
  simp only [← Nat.add_assoc]

private theorem win0 : sumPow2 gradeRank2Fast 0 5 = 826719 := by decide +kernel
private theorem win1 : sumPow2 gradeRank2Fast 32 5 = 3218440 := by decide +kernel
private theorem win2 : sumPow2 gradeRank2Fast 64 5 = 2805264 := by decide +kernel
private theorem win3 : sumPow2 gradeRank2Fast 96 5 = 1710412 := by decide +kernel
private theorem win4 : sumPow2 gradeRank2Fast 128 5 = 801908 := by decide +kernel
private theorem win5 : sumPow2 gradeRank2Fast 160 5 = 238543 := by decide +kernel
private theorem win6 :
    sumPow2 gradeRank2Fast 192 4 + sumPow2 gradeRank2Fast 208 3 +
      sumPow2 gradeRank2Fast 216 2 + sumPow2 gradeRank2Fast 220 1 +
      sumPow2 gradeRank2Fast 222 0 = 22683 := by decide +kernel

theorem nodeRank2_160_222_64 : nodeRank2 160 222 64 = 9623969 := by
  rw [nodeRank2_split]
  have h223 : (222 + 1 : ℕ) = 32 + (32 + (32 + (32 + (32 + (32 + 31))))) := rfl
  rw [h223, windowRank2_add, windowRank2_add, windowRank2_add, windowRank2_add,
    windowRank2_add, windowRank2_add]
  simp only [Nat.zero_add, Nat.reduceAdd, ← window32_eq, ← window31_eq,
    win0, win1, win2, win3, win4, win5, win6]

end ComputableNodeRank

end Koala6971.Order2
