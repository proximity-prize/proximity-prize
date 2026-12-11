import ProximityPrize.SubmissionLower.Fast050
import ProximityPrize.SubmissionLower.Fast065
import ProximityPrize.SubmissionLower.Fast075
import ProximityPrize.SubmissionLower.ListProofA
import ProximityPrize.SubmissionLower.Order2BankCore

set_option Elab.async true
-- merged module: Order2NodeRank
section
set_option Elab.async true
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

end

-- merged module: Order2BankExists
section
set_option Elab.async true
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

/-!
# Order-2 Jet Pole-Cancellation Codimension Bound & Bank Existence (`Order2BankExists.lean`)

Parametric pole-cancellation rank bound and telescoping volume supply theorem for the
Order-2 jet CRT pole-bank (`Order2BankCore` + `Order2NodeRank`):

1. **Parametric Pole Bound (`pole_bound2`):** for ANY `0 < h < K1.p`, `Crt : CRTLift D`,
   `word : I → L`, and ANY `(m, B, J, U, W)`:
   ```
   finrank L (contacted2 h word m B J U W)
     ≤ poleCredit2 h B J U + 2 * h * (U + 1) * poleMoment2 B J
       + finrank L (complete2 Crt word m B J U W)
   ```
   (Zero characteristic assumption on `B`, proved via `K1_13_4_2_3_1.grade_probe_iff`
   and `P0_10_1_1.regular_deformation`.)
2. **Parametric Supply Lower Bound (`complete2_finrank_ge`, `evaluated2_sum_ge`):**
   combines `finrank_ambient2`, `physical_codim_le2`, `pole_bound2`, and `telescope2`.
3. **Concrete `(160, 222, 64, 1500)` Supply-vs-Avoid Theorem (`supply_gt_avoid2_160_222_64_1500`):**
   for EVERY `2295 ≤ h ≤ 2329`,
   ```
   3 * h * triangle 1500 * sumJetBC2 222 64
     < ∑ k ∈ Finset.range 28755200, Module.finrank FX (evaluated2 Crt word 160 222 64 1500 k)
   ```
-/

namespace Koala6971.Order2

noncomputable section

open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock otherBlock
  seedWeight)
open K1_14_1_7 (Seed SeedFrac Exponent residue SimplePoles Parameter GenericField
  specialPoint genericPoint liftAt RegularDeformation SeedWindow seedWindow_read
  specialization_rank_le)
open P0_10_1_1 (regular_deformation)
open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (canonical_C canonical_X canonical_support probe grade_probe_iff)
open scoped Polynomial BigOperators

/-! ### 1. Generalized Order-2 Source, Forward Map, and Pole-Cancellation Predicate -/

/-- Functorial coefficient map on `JetPolys2`. -/
def jetMap2 {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    JetPolys2 R →+* JetPolys2 S :=
  MvPolynomial.map (Polynomial.mapRingHom f)

/-- Functorial scalar map on `TrueSource2`. -/
def mapSource2 {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) :
    TrueSource2 R →+* TrueSource2 S :=
  jetMap2 (MvPolynomial.map f)

/-- Coefficient readout on `TrueSource2 R`. -/
def sourceCoeff2 {R : Type} [CommSemiring R] (P : TrueSource2 R)
    (e : Fin 3 →₀ ℕ) (a : ℕ) (u : Exponent) : R :=
  ((P.coeff e).coeff a).coeff u

/-- Support shape predicate on `TrueSource2 R`. -/
def Shaped2 {R : Type} [CommSemiring R] (B J U : ℕ) (P : TrueSource2 R) : Prop :=
  ∀ e a u, sourceCoeff2 P e a u ≠ 0 →
    grade2 e ≤ B ∧ jetOrder2 e ≤ J ∧ seedWeight u ≤ U

private theorem shaped2_map {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {B J U : ℕ} {P : TrueSource2 R} (h : Shaped2 B J U P) :
    Shaped2 B J U (mapSource2 f P) := by
  intro e a u hne
  apply h e a u
  intro hz
  apply hne
  simpa [sourceCoeff2, mapSource2, jetMap2, MvPolynomial.coeff_map, Polynomial.coeff_map] using
    (congrArg f hz).trans (map_zero f)

private theorem shaped2_combination {F ι : Type} [Field F] [Fintype ι]
    {B J U : ℕ} {P : ι → TrueSource2 F} (hP : ∀ k, Shaped2 B J U (P k)) (v : ι → F) :
    Shaped2 B J U (Fintype.linearCombination F P v) := by
  intro e a u hne
  by_contra hbad
  apply hne
  rw [Fintype.linearCombination_apply]
  change ((((∑ k, v k • P k).coeff e).coeff a).coeff u) = 0
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro k _
  have hz : sourceCoeff2 (P k) e a u = 0 := by
    by_contra hc
    exact hbad (hP k e a u hc)
  change v k * sourceCoeff2 (P k) e a u = 0
  rw [hz, mul_zero]

private theorem contacted2_shaped2 {h m B J U W : ℕ} {word : I → L}
    {P : Source2} (hP : P ∈ contacted2 h word m B J U W) :
    Shaped2 B J U P := by
  intro e a u hne
  have he : trueEligible2 h B J U W e a u := by
    by_contra hnot
    exact hne (hP.1 e a u hnot)
  exact ⟨he.1, he.2.1, he.2.2.1⟩

/-- Generalized order-2 CRT forward map over any field `F`. -/
def forward2Gen {F : Type} [Field F] (H : Polynomial F) (lift : Polynomial (SeedFrac F)) :
    TrueSource2 F →ₐ[F] JetPolys2 (SeedFrac F) :=
  let h : Polynomial (SeedFrac F) := H.map (algebraMap F (SeedFrac F))
  { toRingHom := MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))))
      (fun j : Fin 3 =>
        ![MvPolynomial.C h * MvPolynomial.X 0 + MvPolynomial.C lift,
          MvPolynomial.C h * MvPolynomial.X 1 + MvPolynomial.C h.derivative * MvPolynomial.X 0 +
            MvPolynomial.C lift.derivative,
          MvPolynomial.C h * MvPolynomial.X 2 + MvPolynomial.C h.derivative * MvPolynomial.X 1 +
            MvPolynomial.C (hasse2 h) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift)] j)
    commutes' := fun c => by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (Polynomial.C (MvPolynomial.C c))) = _
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      change MvPolynomial.C (Polynomial.C (algebraMap (Seed F) (SeedFrac F) (MvPolynomial.C c))) =
        MvPolynomial.C (Polynomial.C (algebraMap F (SeedFrac F) c))
      rw [IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq] }

private theorem forward2Gen_eq_eval₂ {F : Type} [Field F]
    (H : Polynomial F) (lift : Polynomial (SeedFrac F)) :
    (forward2Gen H lift).toRingHom =
      MvPolynomial.eval₂Hom
        (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))))
        (fun j : Fin 3 =>
          let h := H.map (algebraMap F (SeedFrac F))
          ![MvPolynomial.C h * MvPolynomial.X 0 + MvPolynomial.C lift,
            MvPolynomial.C h * MvPolynomial.X 1 + MvPolynomial.C h.derivative * MvPolynomial.X 0 +
              MvPolynomial.C lift.derivative,
            MvPolynomial.C h * MvPolynomial.X 2 + MvPolynomial.C h.derivative * MvPolynomial.X 1 +
              MvPolynomial.C (hasse2 h) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift)] j) :=
  rfl

private theorem forward2Gen_eq_forward2 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (P : Source2) :
    forward2Gen (poleProduct D) (crtPolynomial Crt) P = forward2 Crt P := by
  change (forward2Gen (poleProduct D) (crtPolynomial Crt)).toRingHom P = (forward2 Crt).toRingHom P
  congr 1
  rw [forward2Gen_eq_eval₂]
  apply MvPolynomial.ringHom_ext
  · intro p
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, forward2, forward2Raw, AlgHom.coe_comp, Function.comp_apply,
      MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C, AlgHom.coe_restrictScalars',
      MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
      K1_14_1.genericCoefficients]
    rfl
  · intro j
    fin_cases j <;> simp [forward2, forward2Raw, rawBlock]

/-- Generalized pole-divisibility condition over any field `F`. -/
def PoleTest2 (B J : ℕ) {F : Type} [Field F]
    (H : Polynomial F) (lift : Polynomial (SeedFrac F)) (P : TrueSource2 F) : Prop :=
  (MvPolynomial.C ((H.map (algebraMap F (SeedFrac F))) ^ (B + J)) : JetPolys2 (SeedFrac F)) ∣
    forward2Gen H lift P

private theorem poleTest2_iff_mem_poleSpace2 {h B J : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (P : Source2) :
    PoleTest2 B J (poleProduct D) (crtPolynomial Crt) P ↔ P ∈ poleSpace2 Crt B J := by
  unfold PoleTest2 poleSpace2
  rw [forward2Gen_eq_forward2]
  rfl

/-- Local-to-global pole divisibility for `SimplePoles`. -/
private theorem poleTest2_of_local (B J : ℕ) {F : Type} [Field F] {h : ℕ}
    {H : Polynomial F} {lift : Polynomial (SeedFrac F)} (G : SimplePoles h H lift)
    (P : TrueSource2 F)
    (hd : ∀ t, (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) (G.root t))) ^
        (B + J)) : JetPolys2 (SeedFrac F)) ∣ forward2Gen H lift P) :
    PoleTest2 B J H lift P := by
  let r : Fin (2 * h) → Polynomial (SeedFrac F) := fun t =>
    Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) (G.root t))
  have hr : Pairwise (Function.onFun IsCoprime r) :=
    Polynomial.pairwise_coprime_X_sub_C
      ((algebraMap F (SeedFrac F)).injective.comp G.distinct)
  have hcop : Pairwise (Function.onFun IsCoprime
      (fun t => (MvPolynomial.C (r t ^ (B + J)) : JetPolys2 (SeedFrac F)))) := by
    intro t u hne
    exact ((hr hne).pow).map MvPolynomial.C
  have hp := Fintype.prod_dvd_of_coprime hcop hd
  have hprod : H.map (algebraMap F (SeedFrac F)) = ∏ t, r t := by
    rw [G.factorization, Polynomial.map_prod]
    simp [r]
  unfold PoleTest2
  rw [hprod, ← Finset.prod_pow, map_prod]
  exact hp

/-! ### 2. Local Single-Pole Reduction (`transfer_dvd2`, `linear_pole_dvd2`, `local_pole_tests2`) -/

private theorem hasse2_X_sub_C {R : Type*} [CommRing R] (a : R) :
    hasse2 (Polynomial.X - Polynomial.C a) = 0 := by
  have h1 : Polynomial.X - Polynomial.C a = Polynomial.X + Polynomial.C (-a) := by
    rw [map_neg, sub_eq_add_neg]
  rw [h1, hasse2_add, hasse2_X, hasse2_C, add_zero]

/-- Transfer local divisibility from `(X - C α, C z)` to any `(H, lift)` vanishing at `α` with value `z`. -/
private theorem transfer_dvd2 {F : Type} [Field F] (H : Polynomial F)
    (lift : Polynomial (SeedFrac F)) (α : F) (z : SeedFrac F) (N : ℕ) (P : TrueSource2 F)
    (hH : H.eval α = 0) (hz : lift.eval (algebraMap F (SeedFrac F) α) = z)
    (hd : (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) α)) ^ N) :
        JetPolys2 (SeedFrac F)) ∣ forward2Gen (Polynomial.X - Polynomial.C α) (Polynomial.C z) P) :
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) α)) ^ N) :
        JetPolys2 (SeedFrac F)) ∣ forward2Gen H lift P := by
  let a := algebraMap F (SeedFrac F) α
  let x : Polynomial (SeedFrac F) := Polynomial.X - Polynomial.C a
  let h := H.map (algebraMap F (SeedFrac F))
  have hh : x ∣ h := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [h, Polynomial.IsRoot, hH, a]
  have hl : x ∣ lift - Polynomial.C z := by
    apply Polynomial.dvd_iff_isRoot.mpr
    simp [Polynomial.IsRoot, hz, a]
  obtain ⟨u, hu⟩ := hh
  obtain ⟨δ, hδ⟩ := hl
  have hlift : lift = x * δ + Polynomial.C z := by rw [← hδ, sub_add_cancel]
  have hx1 : x.derivative = 1 := by simp [x]
  have hx2 : hasse2 x = 0 := hasse2_X_sub_C a
  have hmap : (Polynomial.X - Polynomial.C α).map (algebraMap F (SeedFrac F)) = x := by simp [x, a]
  let c : Polynomial (SeedFrac F) →+* JetPolys2 (SeedFrac F) := MvPolynomial.C
  let E : JetPolys2 (SeedFrac F) →+* JetPolys2 (SeedFrac F) :=
    MvPolynomial.eval₂Hom c
      ![c u * MvPolynomial.X 0 + c δ,
        c u * MvPolynomial.X 1 + c u.derivative * MvPolynomial.X 0 + c δ.derivative,
        c u * MvPolynomial.X 2 + c u.derivative * MvPolynomial.X 1 +
          c (hasse2 u) * MvPolynomial.X 0 + c (hasse2 δ)]
  have he : E.comp (forward2Gen (Polynomial.X - Polynomial.C α) (Polynomial.C z)).toRingHom =
      (forward2Gen H lift).toRingHom := by
    rw [forward2Gen_eq_eval₂, forward2Gen_eq_eval₂]
    apply MvPolynomial.ringHom_ext
    · intro p
      simp [E, c]
    · intro j
      have hu' : H.map (algebraMap F (SeedFrac F)) = x * u := hu
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.isValue, Matrix.cons_val_zero,
          hmap, map_add, map_mul, E, c, MvPolynomial.eval₂Hom_C, hu', hlift]
        ring
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_zero, hmap, hx1, Polynomial.derivative_C, map_add, map_mul, map_one,
          map_zero, one_mul, add_zero, E, c, MvPolynomial.eval₂Hom_C, hu', hlift,
          Polynomial.derivative_add, Polynomial.derivative_mul]
        ring
      · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.isValue, Matrix.cons_val_two,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, hmap, hx1, hx2,
          hasse2_C, map_add, map_mul, map_one, map_zero, one_mul, zero_mul, add_zero, E, c,
          MvPolynomial.eval₂Hom_C, hu', hlift, Polynomial.derivative_mul, hasse2_add, hasse2_mul]
        ring
  have hp := map_dvd E hd
  rw [show E (MvPolynomial.C (x ^ N)) = MvPolynomial.C (x ^ N) from MvPolynomial.eval₂Hom_C _ _ _] at hp
  exact (DFunLike.congr_fun he P) ▸ hp

/-- Center `P` at `(α, z)` via Taylor shift `X ↦ X + α` and `y₀ ↦ y₀ + z`. -/
def centered2 {F : Type} [Field F] (α : F) (z : SeedFrac F) :
    TrueSource2 F →+* JetPolys2 (SeedFrac F) :=
  let a := algebraMap F (SeedFrac F) α
  let base : Polynomial (Seed F) →+* JetPolys2 (SeedFrac F) :=
    MvPolynomial.C.comp
      ((Polynomial.taylorAlgHom a).toRingHom.comp
        (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))))
  MvPolynomial.eval₂Hom base
    ![MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C z), MvPolynomial.X 1, MvPolynomial.X 2]

/-- Undo Taylor shift `X ↦ X - a` on coefficients of `JetPolys2 R`. -/
private def undoTaylor2 {R : Type} [CommRing R] (a : R) : JetPolys2 R →+* JetPolys2 R :=
  MvPolynomial.map (Polynomial.taylorAlgHom (-a)).toRingHom

/-- Reduce local linear-pole divisibility to `K1_13_4_2_3_1.canonical Polynomial.X`. -/
private theorem linear_pole_dvd2 {F : Type} [Field F] (α : F) (z : SeedFrac F) (N : ℕ)
    (P : TrueSource2 F)
    (hd : (MvPolynomial.C ((Polynomial.X : Polynomial (SeedFrac F)) ^ N) : JetPolys2 (SeedFrac F)) ∣
      canonical (Polynomial.X : Polynomial (SeedFrac F)) (centered2 α z P)) :
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) α)) ^ N) :
        JetPolys2 (SeedFrac F)) ∣ forward2Gen (Polynomial.X - Polynomial.C α) (Polynomial.C z) P := by
  let a := algebraMap F (SeedFrac F) α
  let x : Polynomial (SeedFrac F) := Polynomial.X - Polynomial.C a
  have hx1 : x.derivative = 1 := by simp [x]
  have hx2 : hasse2 x = 0 := hasse2_X_sub_C a
  have ht : Polynomial.taylor (-a) Polynomial.X = x := by simp [x, sub_eq_add_neg]
  have hmap : (Polynomial.X - Polynomial.C α).map (algebraMap F (SeedFrac F)) = x := by simp [x, a]
  have he : (undoTaylor2 a).comp ((canonical (Polynomial.X : Polynomial (SeedFrac F))).comp (centered2 α z)) =
      (forward2Gen (Polynomial.X - Polynomial.C α) (Polynomial.C z)).toRingHom := by
    rw [forward2Gen_eq_eval₂]
    apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, centered2, MvPolynomial.eval₂Hom_C, canonical_C,
        undoTaylor2, MvPolynomial.map_C]
      change MvPolynomial.C (Polynomial.taylor (-a) (Polynomial.taylor a _)) = MvPolynomial.C _
      rw [Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero]
    · intro j
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · simp only [RingHom.comp_apply, centered2, MvPolynomial.eval₂Hom_X', Fin.isValue,
          Matrix.cons_val_zero, map_add, canonical_X, canonicalJet, canonical_C,
          undoTaylor2, MvPolynomial.map_C, MvPolynomial.map_X, map_mul, hmap]
        change MvPolynomial.C (Polynomial.taylor (-a) Polynomial.X) * MvPolynomial.X 0 +
            MvPolynomial.C (Polynomial.taylor (-a) (Polynomial.C z)) = _
        rw [ht, Polynomial.taylor_C]
      · simp only [RingHom.comp_apply, centered2, MvPolynomial.eval₂Hom_X', Fin.isValue,
          Matrix.cons_val_one, Matrix.cons_val_zero, canonical_X, canonicalJet,
          undoTaylor2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
          hmap, hx1, Polynomial.derivative_C, map_one, map_zero, one_mul, add_zero]
        change MvPolynomial.X 0 + MvPolynomial.C (Polynomial.taylor (-a) Polynomial.X) * MvPolynomial.X 1 = _
        rw [ht]; ring
      · simp only [RingHom.comp_apply, centered2, MvPolynomial.eval₂Hom_X', Fin.isValue,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, canonical_X, canonicalJet,
          undoTaylor2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
          hmap, hx1, hx2, hasse2_C, map_one, map_zero, one_mul, zero_mul, add_zero]
        change MvPolynomial.X 1 + MvPolynomial.C (Polynomial.taylor (-a) Polynomial.X) * MvPolynomial.X 2 = _
        rw [ht]; ring
  have hp := map_dvd (undoTaylor2 a) hd
  rw [show undoTaylor2 a (MvPolynomial.C ((Polynomial.X (R := SeedFrac F)) ^ N)) =
      MvPolynomial.C (x ^ N) by
    simp only [undoTaylor2, MvPolynomial.map_C]
    change MvPolynomial.C (Polynomial.taylor (-a) ((Polynomial.X (R := SeedFrac F)) ^ N)) = _
    rw [Polynomial.taylor_pow, ht]] at hp
  exact (DFunLike.congr_fun he P) ▸ hp

/-- Integral numerator `a * Z` and denominator `b + c * Z` for `residue side a b c`. -/
private def resNum {F : Type} [Field F] (side : Fin 2) (a : F) : Seed F :=
  MvPolynomial.C a * MvPolynomial.X side

private def resDen {F : Type} [Field F] (side : Fin 2) (b c : F) : Seed F :=
  MvPolynomial.C b + MvPolynomial.C c * MvPolynomial.X side

private theorem resDen_ne_zero {F : Type} [Field F] (side : Fin 2) {b : F} (hb : b ≠ 0) (c : F) :
    resDen side b c ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : F))) h
  simp [resDen] at h0
  exact hb h0

private theorem residue_eq_div {F : Type} [Field F] (side : Fin 2) (a b c : F) :
    residue side a b c =
      algebraMap (Seed F) (SeedFrac F) (resNum side a) /
        algebraMap (Seed F) (SeedFrac F) (resDen side b c) := by
  simp only [residue, resNum, resDen, map_add, map_mul,
    IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]

/-- Taylor shift of a polynomial coefficient of `P : TrueSource2 F` at `α : F`. -/
private def inputTaylor2 {F : Type} [Field F] (α : F) (P : TrueSource2 F) (e : Fin 3 →₀ ℕ) :
    Polynomial (Seed F) :=
  (P.coeff e).taylor (MvPolynomial.C α)

private theorem inputTaylor2_add {F : Type} [Field F] (α : F) (P Q : TrueSource2 F) (e : Fin 3 →₀ ℕ) :
    inputTaylor2 α (P + Q) e = inputTaylor2 α P e + inputTaylor2 α Q e := by
  simp [inputTaylor2, MvPolynomial.coeff_add, map_add]

private theorem inputTaylor2_smul {F : Type} [Field F] (α r : F) (P : TrueSource2 F) (e : Fin 3 →₀ ℕ) :
    inputTaylor2 α (r • P) e = Polynomial.C (MvPolynomial.C r) * inputTaylor2 α P e := by
  have h1 : (r • P).coeff e = Polynomial.C (MvPolynomial.C r) * P.coeff e := by
    rw [MvPolynomial.coeff_smul]
    ext a
    simp [Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
  rw [inputTaylor2, h1]
  change (Polynomial.taylorAlgHom (MvPolynomial.C α)) (Polynomial.C (MvPolynomial.C r) * P.coeff e) = _
  rw [map_mul, Polynomial.taylorAlgHom_apply, Polynomial.taylor_C]
  rfl

private theorem inputTaylor2_totalDegree {F : Type} [Field F] {B J U : ℕ} (α : F)
    {P : TrueSource2 F} (hP : Shaped2 B J U P) (e : Fin 3 →₀ ℕ) (t : ℕ) :
    ((inputTaylor2 α P e).coeff t).totalDegree ≤ U := by
  have hc (a : ℕ) : ((P.coeff e).coeff a).totalDegree ≤ U := by
    apply Finset.sup_le
    intro u hu
    exact (hP e a u (MvPolynomial.mem_support_iff.mp hu)).2.2
  rw [inputTaylor2, Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  rw [Polynomial.hasseDeriv_coeff]
  have he : ((k + t).choose t : Seed F) * (P.coeff e).coeff (k + t) * (MvPolynomial.C α) ^ k =
      MvPolynomial.C (((k + t).choose t : F) * α ^ k) * (P.coeff e).coeff (k + t) := by
    simp only [map_mul, map_pow, map_natCast]; ring
  rw [he]
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (by simpa only [MvPolynomial.totalDegree_C, zero_add] using hc (k + t))

private theorem seedWindow_mul_factor {F : Type} [Field F] {U d : ℕ} (side : Fin 2)
    {g f : Seed F} (hg : g.totalDegree ≤ U)
    (hf : ∀ u, f.coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ d) :
    SeedWindow U d side (f * g) := by
  intro w hw
  rw [MvPolynomial.coeff_mul] at hw
  obtain ⟨⟨u, v⟩, huv, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have hu := hf u (left_ne_zero_of_mul hprod)
  have hv_le : seedWeight v ≤ U := by
    have hmem : v ∈ g.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hprod)
    have hle := Finset.le_sup (f := fun s : Exponent => s.sum fun _ e => e) hmem
    exact hle.trans hg
  have hw_eq : u + v = w := Finset.mem_antidiagonal.mp huv
  have hv_sum : seedWeight v = v side + v (otherBlock side) :=
    K1_14_1_7_2.seedWeight_add side v
  have hw0 : w (otherBlock side) = u (otherBlock side) + v (otherBlock side) := by
    rw [← hw_eq, Finsupp.add_apply]
  have hw1 : w side = u side + v side := by
    rw [← hw_eq, Finsupp.add_apply]
  omega

private theorem seedWindow_resFactor {F : Type} [Field F] (side : Fin 2) (a b c : F)
    (d k : ℕ) (hk : k ≤ d) :
    ∀ u, (resDen side b c ^ (d - k) * resNum side a ^ k).coeff u ≠ 0 →
      u (otherBlock side) = 0 ∧ u side ≤ d := by
  have hpow : ∀ (p : Seed F) (n : ℕ),
      (∀ u, p.coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ 1) →
      ∀ u, (p ^ n).coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ n := by
    intro p n hp
    induction n with
    | zero =>
      intro u hu
      simp only [pow_zero, MvPolynomial.coeff_one] at hu
      have : u = 0 := by by_contra h; exact hu (if_neg (Ne.symm h))
      subst this; simp
    | succ n ih =>
      intro u hu
      rw [pow_succ, MvPolynomial.coeff_mul] at hu
      obtain ⟨⟨u₁, u₂⟩, hadd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      have h1 := ih u₁ (left_ne_zero_of_mul hne)
      have h2 := hp u₂ (right_ne_zero_of_mul hne)
      have heq : u₁ + u₂ = u := Finset.mem_antidiagonal.mp hadd
      rw [← heq, Finsupp.add_apply, Finsupp.add_apply]
      omega
  have hden : ∀ u, (resDen side b c).coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ 1 := by
    intro u hu
    simp only [resDen, MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X'] at hu
    by_cases h0 : u = 0
    · subst h0; simp
    · by_cases hs : u = Finsupp.single side 1
      · subst hs
        have hne : otherBlock side ≠ side := by fin_cases side <;> decide
        simp [Finsupp.single_eq_of_ne hne]
      · exfalso; apply hu
        rw [if_neg (Ne.symm h0), if_neg (Ne.symm hs)]; simp
  have hnum : ∀ u, (resNum side a).coeff u ≠ 0 → u (otherBlock side) = 0 ∧ u side ≤ 1 := by
    intro u hu
    simp only [resNum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X'] at hu
    by_cases hs : u = Finsupp.single side 1
    · subst hs
      have hne : otherBlock side ≠ side := by fin_cases side <;> decide
      simp [Finsupp.single_eq_of_ne hne]
    · exfalso; apply hu; rw [if_neg (Ne.symm hs), mul_zero]
  intro u hu
  rw [MvPolynomial.coeff_mul] at hu
  obtain ⟨⟨u₁, u₂⟩, hadd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have h1 := hpow _ (d - k) hden u₁ (left_ne_zero_of_mul hne)
  have h2 := hpow _ k hnum u₂ (right_ne_zero_of_mul hne)
  have heq : u₁ + u₂ = u := Finset.mem_antidiagonal.mp hadd
  rw [← heq, Finsupp.add_apply, Finsupp.add_apply]
  omega

/-- Grade-`q` exponents with `jetOrder2 ≤ J`. -/
def gradeExpFinset2 (B J q : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (jetExpFinset B J).filter (fun e => grade2 e = q)

theorem card_gradeExpFinset2 {B J q : ℕ} (hq : q ≤ B) :
    (gradeExpFinset2 B J q).card = gradeCount2 q J :=
  card_jetExp_grade B J q hq

/-- Integral denominator-cleared grade-`q` part of `centered2 α (residue side a b c) P`. -/
private def clearedPart2 {F : Type} [Field F] (B J q : ℕ) (α : F)
    (side : Fin 2) (a b c : F) (P : TrueSource2 F) : JetPolys2 (Seed F) :=
  ∑ e ∈ gradeExpFinset2 B J q,
    MvPolynomial.monomial e
      (∑ k ∈ Finset.range (B - q + 1),
        Polynomial.C (MvPolynomial.C (((e 0 + k).choose k : F)) *
          (resDen side b c ^ (B - q - k) * resNum side a ^ k)) *
        inputTaylor2 α P (e + Finsupp.single 0 k))

private theorem clearedPart2_add {F : Type} [Field F] (B J q : ℕ) (α : F)
    (side : Fin 2) (a b c : F) (P Q : TrueSource2 F) :
    clearedPart2 B J q α side a b c (P + Q) =
      clearedPart2 B J q α side a b c P + clearedPart2 B J q α side a b c Q := by
  unfold clearedPart2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  rw [← map_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [inputTaylor2_add, mul_add]

private theorem clearedPart2_smul {F : Type} [Field F] (B J q : ℕ) (α r : F)
    (side : Fin 2) (a b c : F) (P : TrueSource2 F) :
    clearedPart2 B J q α side a b c (r • P) =
      MvPolynomial.C (Polynomial.C (MvPolynomial.C r)) * clearedPart2 B J q α side a b c P := by
  unfold clearedPart2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [MvPolynomial.C_mul_monomial]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [inputTaylor2_smul]; ring

private theorem clearedPart2_support {F : Type} [Field F] (B J q : ℕ) (α : F)
    (side : Fin 2) (a b c : F) (P : TrueSource2 F) {e : Fin 3 →₀ ℕ}
    (he : e ∈ (clearedPart2 B J q α side a b c P).support) :
    e ∈ gradeExpFinset2 B J q := by
  have hne : (clearedPart2 B J q α side a b c P).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  by_contra hnot
  apply hne
  unfold clearedPart2
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero; intro e' he'
  rw [MvPolynomial.coeff_monomial]
  exact ite_eq_right (fun (h : e' = e) => hnot (h ▸ he'))

private theorem clearedPart2_coeff_window {F : Type} [Field F] {B J U q : ℕ}
    (α : F) (side : Fin 2) (a b c : F) {P : TrueSource2 F} (hP : Shaped2 B J U P)
    (e : Fin 3 →₀ ℕ) (t : ℕ) :
    SeedWindow U (B - q) side (((clearedPart2 B J q α side a b c P).coeff e).coeff t) := by
  unfold clearedPart2
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  have hsum : ∀ (S : Finset (Fin 3 →₀ ℕ)) (g : (Fin 3 →₀ ℕ) → Seed F),
      (∀ x ∈ S, SeedWindow U (B - q) side (g x)) → SeedWindow U (B - q) side (∑ x ∈ S, g x) := by
    intro S g hg u hu
    by_contra hbad
    apply hu
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun x hx => not_imp_comm.mp (hg x hx u) hbad
  apply hsum; intro e' _
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · rw [Polynomial.finsetSum_coeff]
    have hsum2 : ∀ (S : Finset ℕ) (g : ℕ → Seed F),
        (∀ k ∈ S, SeedWindow U (B - q) side (g k)) → SeedWindow U (B - q) side (∑ k ∈ S, g k) := by
      intro S g hg u hu
      by_contra hbad; apply hu; rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun k hk => not_imp_comm.mp (hg k hk u) hbad
    apply hsum2; intro k hk
    have hkle : k ≤ B - q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, mul_assoc]
    have hsc : SeedWindow U (B - q) side
        ((resDen side b c ^ (B - q - k) * resNum side a ^ k) *
          (inputTaylor2 α P (e' + Finsupp.single 0 k)).coeff t) :=
      seedWindow_mul_factor side (inputTaylor2_totalDegree α hP _ t)
        (seedWindow_resFactor side a b c (B - q) k hkle)
    intro u hu
    rw [MvPolynomial.coeff_C_mul] at hu
    exact hsc u (right_ne_zero_of_mul hu)
  · intro u hu; simp at hu

/-- Key algebraic identity: `centered2` splits into homogeneous parts equal to
`D^{-(B-q)} * clearedPart2`. -/
private theorem centered2_coeff {F : Type} [Field F] {B J U : ℕ} (α : F) (z : SeedFrac F)
    {P : TrueSource2 F} (hP : Shaped2 B J U P) (e : Fin 3 →₀ ℕ) :
    (centered2 α z P).coeff e =
      if grade2 e ≤ B ∧ jetOrder2 e ≤ J then
        ∑ k ∈ Finset.range (B - grade2 e + 1),
          Polynomial.C (((e 0 + k).choose k : SeedFrac F) * z ^ k) *
            ((inputTaylor2 α P (e + Finsupp.single 0 k)).map (algebraMap (Seed F) (SeedFrac F)))
      else 0 := by
  classical
  let a := algebraMap F (SeedFrac F) α
  let inc := algebraMap (Seed F) (SeedFrac F)
  have hmon (d : Fin 3 →₀ ℕ) (p : Polynomial (Seed F)) :
      centered2 α z (MvPolynomial.monomial d p) =
        ∑ r ∈ Finset.range (d 0 + 1),
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm ![r, d 1, d 2])
            (Polynomial.C (((d 0).choose r : SeedFrac F) * z ^ (d 0 - r)) *
              (p.map inc).taylor a) := by
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : centered2 α z (MvPolynomial.C p) = MvPolynomial.C ((p.map inc).taylor a) := by
      simp [centered2, a, inc]
    have hprod : centered2 α z (d.prod fun j k => (MvPolynomial.X j : TrueSource2 F) ^ k) =
        (MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C z)) ^ d 0 *
          MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 := by
      rw [Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three,
        map_mul, map_mul, map_pow, map_pow, map_pow]
      simp [centered2, mul_assoc]
    rw [hC, hprod, add_pow, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r hr
    have hrm : (Finsupp.equivFunOnFinite.symm ![r, d 1, d 2] : Fin 3 →₀ ℕ) =
        Finsupp.single 0 r + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) := by
      ext j; fin_cases j <;> simp
    rw [hrm, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three]
    have hc0 : (Finsupp.single (0 : Fin 3) r + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) : Fin 3 →₀ ℕ) 0 = r := by simp
    have hc1 : (Finsupp.single (0 : Fin 3) r + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) : Fin 3 →₀ ℕ) 1 = d 1 := by simp
    have hc2 : (Finsupp.single (0 : Fin 3) r + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) : Fin 3 →₀ ℕ) 2 = d 2 := by simp
    rw [hc0, hc1, hc2, ← map_pow, ← map_pow, map_mul, map_mul, map_natCast, map_mul, map_natCast]
    ring
  have hexpand : centered2 α z P =
      ∑ d ∈ P.support, ∑ r ∈ Finset.range (d 0 + 1),
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm ![r, d 1, d 2])
          (Polynomial.C (((d 0).choose r : SeedFrac F) * z ^ (d 0 - r)) *
            ((P.coeff d).map inc).taylor a) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro d _; exact hmon d (P.coeff d)
  have hsupp_sub : P.support ⊆ jetExpFinset B J := by
    intro d hd
    have hne : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    obtain ⟨t, ht⟩ : ∃ t, (P.coeff d).coeff t ≠ 0 := by
      by_contra! hall; apply hne; apply Polynomial.ext; intro t; simpa using hall t
    obtain ⟨u, hu⟩ : ∃ u, ((P.coeff d).coeff t).coeff u ≠ 0 := by
      by_contra! hall; apply ht; apply MvPolynomial.ext; intro u; simpa using hall u
    have hsh := hP d t u hu
    exact mem_jetExpFinset.mpr ⟨hsh.1, hsh.2.1⟩
  have htaylor_map (d : Fin 3 →₀ ℕ) :
      ((P.coeff d).map inc).taylor a = (inputTaylor2 α P d).map inc := by
    have ha_eq : a = inc (MvPolynomial.C α) := by
      simp [a, inc, IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]
    unfold inputTaylor2
    rw [ha_eq]
    induction P.coeff d using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X]
      change (Polynomial.taylorAlgHom (inc (MvPolynomial.C α))) (Polynomial.C (inc c) * Polynomial.X ^ n) =
        ((Polynomial.taylorAlgHom (MvPolynomial.C α)) (Polynomial.C c * Polynomial.X ^ n)).map inc
      simp only [map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylor_C,
        Polynomial.taylor_X, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_add, Polynomial.map_X]
  rw [hexpand, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  split_ifs with he
  · have hinner (d : Fin 3 →₀ ℕ) :
        (∑ r ∈ Finset.range (d 0 + 1),
          if Finsupp.equivFunOnFinite.symm ![r, d 1, d 2] = e then
            Polynomial.C (((d 0).choose r : SeedFrac F) * z ^ (d 0 - r)) *
              ((P.coeff d).map inc).taylor a
          else 0) =
        if d 1 = e 1 ∧ d 2 = e 2 ∧ e 0 ≤ d 0 then
          Polynomial.C (((d 0).choose (e 0) : SeedFrac F) * z ^ (d 0 - e 0)) *
            ((P.coeff d).map inc).taylor a
        else 0 := by
      split_ifs with hd
      · rw [Finset.sum_eq_single (e 0)]
        · have heq : (Finsupp.equivFunOnFinite.symm ![e 0, d 1, d 2] : Fin 3 →₀ ℕ) = e := by
            ext j; fin_cases j <;> simp [hd.1, hd.2.1]
          rw [if_pos heq]
        · intro r _ hr
          refine if_neg (fun h => hr ?_)
          simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · apply Finset.sum_eq_zero; intro r hr
        refine if_neg (fun h => hd ⟨?_, ?_, ?_⟩)
        · simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
        · simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
        · have h0 : r = e 0 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
          have := Finset.mem_range.mp hr; omega
    simp_rw [hinner]
    have hsum_all : (∑ d ∈ P.support,
          if d 1 = e 1 ∧ d 2 = e 2 ∧ e 0 ≤ d 0 then
            Polynomial.C (((d 0).choose (e 0) : SeedFrac F) * z ^ (d 0 - e 0)) *
              ((P.coeff d).map inc).taylor a
          else 0) =
        ∑ d ∈ jetExpFinset B J,
          if d 1 = e 1 ∧ d 2 = e 2 ∧ e 0 ≤ d 0 then
            Polynomial.C (((d 0).choose (e 0) : SeedFrac F) * z ^ (d 0 - e 0)) *
              ((P.coeff d).map inc).taylor a
          else 0 := by
      apply Finset.sum_subset hsupp_sub
      intro d _ hnot
      have h0 : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hnot
      simp [h0]
    rw [hsum_all, ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij'
      (fun k => e + Finsupp.single 0 k)
      (fun d => d 0 - e 0) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hkle : k ≤ B - grade2 e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · unfold grade2 at he hkle ⊢
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), add_zero]
        omega
      · unfold jetOrder2 at he ⊢
        simp only [Finsupp.add_apply,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), add_zero]
        exact he.2
      · simp
      · simp
      · simp
    · intro d hd
      obtain ⟨hdmem, hd1, hd2, hd0⟩ := Finset.mem_filter.mp hd
      have hdg := (mem_jetExpFinset.mp hdmem).1
      exact Finset.mem_range.mpr (by unfold grade2 at hdg he ⊢; omega)
    · intro k _; simp
    · intro d hd
      obtain ⟨_, hd1, hd2, hd0⟩ := Finset.mem_filter.mp hd
      ext j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Finsupp.add_apply, Finsupp.single_eq_same]; omega
      · simp [hd1]
      · simp [hd2]
    · intro k _
      have hch : (e 0 + k).choose (e 0) = (e 0 + k).choose k := by
        rw [← Nat.choose_symm_add, Nat.add_comm]
      have hadd0 : (e + Finsupp.single (0 : Fin 3) k) 0 = e 0 + k := by simp
      rw [htaylor_map, hadd0, Nat.add_sub_cancel_left, hch]
  · apply Finset.sum_eq_zero; intro d hd
    apply Finset.sum_eq_zero; intro r hr
    refine if_neg (fun h => he ⟨?_, ?_⟩)
    · have hdg := (mem_jetExpFinset.mp (hsupp_sub hd)).1
      have h0 : r = e 0 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
      have h1 : d 1 = e 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
      have h2 : d 2 = e 2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
      have hrle : r ≤ d 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      unfold grade2 at hdg ⊢; omega
    · have hdr := (mem_jetExpFinset.mp (hsupp_sub hd)).2
      have h1 : d 1 = e 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
      have h2 : d 2 = e 2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
      unfold jetOrder2 at hdr ⊢; omega

/-- `clearedPart2` mapped into `SeedFrac F` equals `D^(B-q) * homogeneousComponent q (centered2)`. -/
private theorem jetMap2_clearedPart2 {F : Type} [Field F] {B J U q : ℕ} (hq : q ≤ B)
    (α : F) (side : Fin 2) (a b c : F) (hb : b ≠ 0) {P : TrueSource2 F} (hP : Shaped2 B J U P) :
    jetMap2 (algebraMap (Seed F) (SeedFrac F)) (clearedPart2 B J q α side a b c P) =
      MvPolynomial.C (Polynomial.C (algebraMap (Seed F) (SeedFrac F) (resDen side b c) ^ (B - q))) *
        MvPolynomial.homogeneousComponent q (centered2 α (residue side a b c) P) := by
  let inc := algebraMap (Seed F) (SeedFrac F)
  have hDne : inc (resDen side b c) ≠ 0 := by
    intro hz
    exact resDen_ne_zero side hb c (IsFractionRing.injective (Seed F) (SeedFrac F) (hz.trans (map_zero _).symm))
  apply MvPolynomial.ext; intro e
  rw [jetMap2, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_eq_sum, Fin.sum_univ_three]
  have hdeg_eq : e 0 + e 1 + e 2 = grade2 e := by unfold grade2; omega
  rw [hdeg_eq]
  by_cases hmem : e ∈ gradeExpFinset2 B J q
  · have hq_e : grade2 e = q := (Finset.mem_filter.mp hmem).2
    have hbj : grade2 e ≤ B ∧ jetOrder2 e ≤ J := mem_jetExpFinset.mp (Finset.mem_filter.mp hmem).1
    rw [if_pos hq_e, centered2_coeff α (residue side a b c) hP e, if_pos hbj, hq_e]
    unfold clearedPart2
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl, Polynomial.coe_mapRingHom,
        Polynomial.map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      have hkle : k ≤ B - q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.map_mul, Polynomial.map_C]
      conv_rhs => rw [← mul_assoc, ← Polynomial.C_mul]
      congr 1
      apply congrArg Polynomial.C
      rw [map_mul, map_mul, map_pow, map_pow, residue_eq_div, div_pow]
      have hsplit : inc (resDen side b c) ^ (B - q) =
          inc (resDen side b c) ^ (B - q - k) * inc (resDen side b c) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkle]
      have hcast : inc (MvPolynomial.C (((e 0 + k).choose k : F))) = ((e 0 + k).choose k : SeedFrac F) := by
        simp only [map_natCast]
      dsimp only [inc] at hDne hsplit hcast ⊢
      rw [hcast, hsplit]
      field_simp [hDne]
    · intro e' _ hne; rw [MvPolynomial.coeff_monomial, if_neg hne]
    · intro hnot; exact (hnot hmem).elim
  · have hzero_lhs : (clearedPart2 B J q α side a b c P).coeff e = 0 := by
      unfold clearedPart2
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero; intro e' he'
      rw [MvPolynomial.coeff_monomial]
      exact ite_eq_right (fun (h : e' = e) => hmem (h ▸ he'))
    rw [hzero_lhs, map_zero]
    symm
    split_ifs with hq_e
    · have hnotbj : ¬ (grade2 e ≤ B ∧ jetOrder2 e ≤ J) := by
        intro hbj; exact hmem (Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr hbj, hq_e⟩)
      rw [centered2_coeff α (residue side a b c) hP e, if_neg hnotbj, mul_zero]
    · rw [mul_zero]

/-- Concrete index type for all local pole tests at a single simple pole:
`(q, i, e)` with `q ≤ B`, `i < B + J - q`, `e ∈ gradeExpFinset2 B J q`. -/
abbrev LocalPoleIndex2 (B J : ℕ) :=
  Σ q : Fin (B + 1), Fin (B + J - q.val) × gradeExpFinset2 B J q.val

private theorem card_localPoleIndex2 (B J : ℕ) :
    Fintype.card (LocalPoleIndex2 B J) = poleRows2 B J := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range (fun q => (B + J - q) * (gradeExpFinset2 B J q).card)]
  unfold poleRows2
  apply Finset.sum_congr rfl; intro q hq
  rw [card_gradeExpFinset2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]

private theorem sum_degree_localPoleIndex2 (B J : ℕ) :
    ∑ r : LocalPoleIndex2 B J, (B - r.1.val) = poleMoment2 B J := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun q => (B + J - q) * (gradeExpFinset2 B J q).card * (B - q))]
  unfold poleMoment2
  apply Finset.sum_congr rfl; intro q hq
  rw [card_gradeExpFinset2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]
  ring

/-- `probe` on `clearedPart2` is `F`-linear in `P` and lands in `SeedWindow U (B - q) side`. -/
private def localProbe2 {F : Type} [Field F] (B J : ℕ) (α : F) (side : Fin 2) (a b c : F)
    (r : LocalPoleIndex2 B J) : TrueSource2 F →ₗ[F] Seed F where
  toFun P := probe r.1.val r.2.2.val r.2.1.val (clearedPart2 B J r.1.val α side a b c P)
  map_add' P Q := by
    rw [clearedPart2_add]
    unfold probe
    split_ifs
    · simp only [MvPolynomial.coeff_add, Polynomial.coeff_add]
    · simp only [map_add, MvPolynomial.coeff_add, Polynomial.coeff_add]
  map_smul' s P := by
    rw [clearedPart2_smul]
    unfold probe
    split_ifs
    · simp only [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, RingHom.id_apply,
        MvPolynomial.smul_eq_C_mul]
    · simp only [map_mul, canonical_C, MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        RingHom.id_apply, MvPolynomial.smul_eq_C_mul]

private theorem localProbe2_window {F : Type} [Field F] {B J U : ℕ}
    (α : F) (side : Fin 2) (a b c : F) (r : LocalPoleIndex2 B J)
    {P : TrueSource2 F} (hP : Shaped2 B J U P) :
    SeedWindow U (B - r.1.val) side (localProbe2 B J α side a b c r P) := by
  change SeedWindow U (B - r.1.val) side
    (probe r.1.val r.2.2.val r.2.1.val (clearedPart2 B J r.1.val α side a b c P))
  unfold probe
  split_ifs
  · exact clearedPart2_coeff_window α side a b c hP r.2.2.val r.2.1.val
  · -- `canonical X` on a `JetPolys2 (Seed F)` only forms `ℕ`-linear combinations of shifted `Seed F` coeffs!
    let G := clearedPart2 B J r.1.val α side a b c P
    have hG_win : ∀ e t, SeedWindow U (B - r.1.val) side ((G.coeff e).coeff t) :=
      clearedPart2_coeff_window α side a b c hP
    suffices hcan : ∀ (Q : JetPolys2 (Seed F)),
        (∀ e t, SeedWindow U (B - r.1.val) side ((Q.coeff e).coeff t)) →
        ∀ e t, SeedWindow U (B - r.1.val) side (((canonical Polynomial.X Q).coeff e).coeff t) from
      hcan G hG_win r.2.2.val (r.1.val + r.2.1.val)
    intro Q hQ
    have hwin_add : ∀ {x y : Seed F}, SeedWindow U (B - r.1.val) side x →
        SeedWindow U (B - r.1.val) side y → SeedWindow U (B - r.1.val) side (x + y) := by
      intro x y hx hy u hu
      by_contra hbad; apply hu; rw [MvPolynomial.coeff_add]
      rw [not_imp_comm.mp (hx u) hbad, not_imp_comm.mp (hy u) hbad, add_zero]
    have hwin_sum : ∀ {ι : Type} (S : Finset ι) (g : ι → Seed F),
        (∀ k ∈ S, SeedWindow U (B - r.1.val) side (g k)) →
        SeedWindow U (B - r.1.val) side (∑ k ∈ S, g k) := by
      intro ι S g hg u hu
      by_contra hbad; apply hu; rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun k hk => not_imp_comm.mp (hg k hk u) hbad
    have hwin_mul_C : ∀ {p : Polynomial (Seed F)} {M : JetPolys2 (Seed F)},
        (∀ t, SeedWindow U (B - r.1.val) side (p.coeff t)) →
        (∀ e t, ∃ n : ℤ, ((M.coeff e).coeff t) = (n : Seed F)) →
        ∀ e t, SeedWindow U (B - r.1.val) side (((MvPolynomial.C p * M).coeff e).coeff t) := by
      intro p M hp hM e t
      rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_mul]
      apply hwin_sum; intro k _
      obtain ⟨n, hn⟩ := hM e k.2
      rw [hn]
      intro u hu
      have hcast : (p.coeff k.1 * (n : Seed F)).coeff u = (n : F) * (p.coeff k.1).coeff u := by
        rw [mul_comm, ← map_intCast (MvPolynomial.C (σ := Fin 2) (R := F)), MvPolynomial.coeff_C_mul]
      rw [hcast] at hu
      exact hp k.1 u (right_ne_zero_of_mul hu)
    have hnat_canon : ∀ (d : Fin 3 →₀ ℕ) (e : Fin 3 →₀ ℕ) (t : ℕ),
        ∃ n : ℤ, (((canonical (Polynomial.X : Polynomial (Seed F))
          (MvPolynomial.monomial d (1 : Polynomial (Seed F)))).coeff e).coeff t) = (n : Seed F) := by
      intro d
      let φ : JetPolys2 ℤ →+* JetPolys2 (Seed F) := jetMap2 (Int.castRingHom (Seed F))
      have hcomm : canonical (Polynomial.X : Polynomial (Seed F)) (MvPolynomial.monomial d 1) =
          φ (canonical (Polynomial.X : Polynomial ℤ) (MvPolynomial.monomial d 1)) := by
        have heq : (canonical (Polynomial.X : Polynomial (Seed F))).comp φ =
            φ.comp (canonical (Polynomial.X : Polynomial ℤ)) := by
          apply MvPolynomial.ringHom_ext
          · intro p; simp [φ, jetMap2]
          · intro j; fin_cases j <;> simp [φ, jetMap2, canonicalJet]
        have h1 : φ (MvPolynomial.monomial d (1 : Polynomial ℤ)) = MvPolynomial.monomial d 1 := by
          simp [φ, jetMap2]
        rw [← h1]
        exact DFunLike.congr_fun heq (MvPolynomial.monomial d 1)
      intro e t
      refine ⟨(((canonical (Polynomial.X : Polynomial ℤ) (MvPolynomial.monomial d 1)).coeff e).coeff t), ?_⟩
      rw [hcomm]
      dsimp only [φ, jetMap2]
      rw [MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      simp
    intro e t
    rw [Q.as_sum, map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
    apply hwin_sum; intro d _
    have hmono : MvPolynomial.monomial d (Q.coeff d) =
        MvPolynomial.C (Q.coeff d) * MvPolynomial.monomial d 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hmono, map_mul, canonical_C]
    exact hwin_mul_C (hQ d) (hnat_canon d) e t

/-- Single simple-pole sufficiency: vanishing of all `localProbe2` tests implies
`(X - α)^(B + J) ∣ forward2Gen H lift P`. -/
private theorem local_pole_tests2 {F : Type} [Field F] (B J U : ℕ)
    (H : Polynomial F) (lift : Polynomial (SeedFrac F))
    (α : F) (side : Fin 2) (a b c : F)
    (hH : H.eval α = 0) (hb : b ≠ 0)
    (hlift : lift.eval (algebraMap F (SeedFrac F) α) = residue side a b c)
    {P : TrueSource2 F} (hP : Shaped2 B J U P)
    (hzero : ∀ r : LocalPoleIndex2 B J, localProbe2 B J α side a b c r P = 0) :
    (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap F (SeedFrac F) α)) ^ (B + J)) :
        JetPolys2 (SeedFrac F)) ∣ forward2Gen H lift P := by
  apply transfer_dvd2 H lift α (residue side a b c) (B + J) P hH hlift
  apply linear_pole_dvd2 α (residue side a b c) (B + J) P
  let G := centered2 α (residue side a b c) P
  have hG_sum : G = ∑ q ∈ Finset.range (B + 1), MvPolynomial.homogeneousComponent q G := by
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_sum]
    by_cases hle : grade2 e ≤ B
    · rw [Finset.sum_eq_single (grade2 e)]
      · rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_eq_sum, Fin.sum_univ_three]
        have : e 0 + e 1 + e 2 = grade2 e := by unfold grade2; omega
        rw [this, if_pos rfl]
      · intro q _ hne
        rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_eq_sum, Fin.sum_univ_three]
        have : e 0 + e 1 + e 2 = grade2 e := by unfold grade2; omega
        rw [this, if_neg (Ne.symm hne)]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
    · have h0 : G.coeff e = 0 := by
        rw [centered2_coeff α (residue side a b c) hP e, if_neg (fun h => hle h.1)]
      rw [h0]
      symm
      apply Finset.sum_eq_zero; intro q hq
      have hqle : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [MvPolynomial.coeff_homogeneousComponent, Finsupp.degree_eq_sum, Fin.sum_univ_three]
      have : e 0 + e 1 + e 2 = grade2 e := by unfold grade2; omega
      rw [this, if_neg (by omega)]
  change MvPolynomial.C ((Polynomial.X : Polynomial (SeedFrac F)) ^ (B + J)) ∣
    canonical Polynomial.X G
  rw [hG_sum, map_sum]
  apply Finset.dvd_sum; intro q hq
  have hqle : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  let Cq := clearedPart2 B J q α side a b c P
  have hCq_supp : ∀ e ∈ Cq.support, K1_13_4_2_3_1.grade e = q ∧
      q + K1_13_4_2_3_1.weight e ≤ B + J := by
    intro e he
    have hm := clearedPart2_support B J q α side a b c P he
    have hbj := mem_jetExpFinset.mp (Finset.mem_filter.mp hm).1
    have hge := (Finset.mem_filter.mp hm).2
    refine ⟨hge, ?_⟩
    change q + jetOrder2 e ≤ B + J
    omega
  have hdvd_C : MvPolynomial.C ((Polynomial.X : Polynomial (Seed F)) ^ (B + J)) ∣
      canonical Polynomial.X Cq := by
    rw [grade_probe_iff q (B + J) Cq hCq_supp (by omega)]
    intro e i hi
    by_cases hmem : e ∈ gradeExpFinset2 B J q
    · exact hzero ⟨⟨q, Nat.lt_succ_of_le hqle⟩, ⟨i, hi⟩, ⟨e, hmem⟩⟩
    · unfold probe
      split_ifs
      · have hnot : e ∉ Cq.support := fun h => hmem (clearedPart2_support B J q α side a b c P h)
        rw [MvPolynomial.notMem_support_iff.mp hnot, Polynomial.coeff_zero]
      · have hnot : e ∉ (canonical Polynomial.X Cq).support := by
          intro h
          obtain ⟨d, hd, hgr, hwt, _⟩ := canonical_support Polynomial.X Cq h
          have hdm := clearedPart2_support B J q α side a b c P hd
          have hdbj := mem_jetExpFinset.mp (Finset.mem_filter.mp hdm).1
          have hdgr := (Finset.mem_filter.mp hdm).2
          have hegr : grade2 e = q := hgr.trans hdgr
          have hewt : jetOrder2 e ≤ J := hwt.trans hdbj.2
          exact hmem (Finset.mem_filter.mpr ⟨mem_jetExpFinset.mpr ⟨by omega, hewt⟩, hegr⟩)
        rw [MvPolynomial.notMem_support_iff.mp hnot, Polynomial.coeff_zero]
  let inc := algebraMap (Seed F) (SeedFrac F)
  have hdvd_frac := map_dvd (jetMap2 inc) hdvd_C
  have hcomm : jetMap2 inc (canonical Polynomial.X Cq) =
      canonical Polynomial.X (jetMap2 inc Cq) := by
    have heq : (jetMap2 inc).comp (canonical (Polynomial.X : Polynomial (Seed F))) =
        (canonical (Polynomial.X : Polynomial (SeedFrac F))).comp (jetMap2 inc) := by
      apply MvPolynomial.ringHom_ext
      · intro p; simp [jetMap2]
      · intro j; fin_cases j <;> simp [jetMap2, canonicalJet]
    exact DFunLike.congr_fun heq Cq
  have hXmap : jetMap2 inc (MvPolynomial.C ((Polynomial.X : Polynomial (Seed F)) ^ (B + J))) =
      MvPolynomial.C ((Polynomial.X : Polynomial (SeedFrac F)) ^ (B + J)) := by
    simp [jetMap2]
  rw [hXmap, hcomm, jetMap2_clearedPart2 hqle α side a b c hb hP, map_mul, canonical_C] at hdvd_frac
  have hDne : inc (resDen side b c) ≠ 0 := by
    intro hz
    exact resDen_ne_zero side hb c (IsFractionRing.injective (Seed F) (SeedFrac F) (hz.trans (map_zero _).symm))
  have hunit : IsUnit (MvPolynomial.C (Polynomial.C (inc (resDen side b c) ^ (B - q))) :
      JetPolys2 (SeedFrac F)) :=
    ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ hDne)).map Polynomial.C).map MvPolynomial.C
  exact hunit.dvd_mul_left.mp hdvd_frac

/-! ### 3. Parameter-Deformation Specialization & Parametric `pole_bound2` -/

private abbrev seedAt2 {F : Type} [Field F] (point : Parameter →+* F) :
    Seed Parameter →+* SeedFrac F :=
  (algebraMap (Seed F) (SeedFrac F)).comp (MvPolynomial.map point)

private abbrev scalarJet2 {R : Type} [CommSemiring R] (d : R) : JetPolys2 R :=
  MvPolynomial.C (Polynomial.C d)

private def clearedFwd2 (B : ℕ) (H : Polynomial Parameter) (N : Polynomial (Seed Parameter))
    (d : Seed Parameter) (P : Source2) : TrueSource2 Parameter :=
  let h : Polynomial (Seed Parameter) := H.map (MvPolynomial.C (σ := Fin 2))
  let y0 : TrueSource2 Parameter :=
    scalarJet2 d * (MvPolynomial.C h * MvPolynomial.X 0) + MvPolynomial.C N
  let y1 : TrueSource2 Parameter :=
    scalarJet2 d * (MvPolynomial.C h * MvPolynomial.X 1 + MvPolynomial.C h.derivative * MvPolynomial.X 0) +
      MvPolynomial.C N.derivative
  let y2 : TrueSource2 Parameter :=
    scalarJet2 d * (MvPolynomial.C h * MvPolynomial.X 2 + MvPolynomial.C h.derivative * MvPolynomial.X 1 +
      MvPolynomial.C (hasse2 h) * MvPolynomial.X 0) + MvPolynomial.C (hasse2 N)
  ∑ e ∈ P.support,
    scalarJet2 d ^ (B - grade2 e) *
      (MvPolynomial.C ((P.coeff e).map (MvPolynomial.map (Polynomial.C (R := L)))) *
        y0 ^ e 0 * y1 ^ e 1 * y2 ^ e 2)

private theorem clearedFwd2_specializes {F : Type} [Field F] (point : Parameter →+* F)
    {B J U : ℕ} (H : Polynomial Parameter) (N : Polynomial (Seed Parameter))
    (d : Seed Parameter) (hd : MvPolynomial.map point d ≠ 0)
    {P : Source2} (hP : Shaped2 B J U P) :
    jetMap2 (seedAt2 point) (clearedFwd2 B H N d P) =
      scalarJet2 (seedAt2 point d) ^ B *
        forward2Gen (H.map point) (liftAt point N d)
          (mapSource2 (point.comp (Polynomial.C (R := L))) P) := by
  let s := seedAt2 point
  let d' := s d
  have hd' : d' ≠ 0 := by
    intro hz
    exact hd (IsFractionRing.injective (Seed F) (SeedFrac F) (hz.trans (map_zero _).symm))
  let lift := liftAt point N d
  let hF : Polynomial (SeedFrac F) := (H.map point).map (algebraMap F (SeedFrac F))
  have hh_map : (H.map (MvPolynomial.C (σ := Fin 2))).map s = hF := by
    dsimp only [hF]
    rw [Polynomial.map_map, Polynomial.map_map]
    apply congrArg (fun φ : Parameter →+* SeedFrac F => H.map φ)
    apply Polynomial.ringHom_ext
    · intro x
      simp [s, seedAt2, IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]
    · simp [s, seedAt2, IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]
  have hN_map : N.map s = Polynomial.C d' * lift := by
    change N.map s = Polynomial.C d' * (d'⁻¹ • N.map s)
    rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hd', map_one, one_mul]
  have hN1 : N.derivative.map s = Polynomial.C d' * lift.derivative := by
    rw [← Polynomial.derivative_map, hN_map, Polynomial.derivative_C_mul]
  have hN2 : (hasse2 N).map s = Polynomial.C d' * hasse2 lift := by
    rw [← hasse2_map, hN_map, hasse2_mul, hasse2_C, Polynomial.derivative_C, zero_mul, zero_mul,
      add_zero, add_zero]
  have hf := forward2Gen_eq_eval₂ (H.map point) lift
  have hfy0 : forward2Gen (H.map point) lift (MvPolynomial.X 0) =
      MvPolynomial.C hF * MvPolynomial.X 0 + MvPolynomial.C lift := by
    change (forward2Gen (H.map point) lift).toRingHom (MvPolynomial.X 0) = _; rw [hf]; simp [hF]
  have hfy1 : forward2Gen (H.map point) lift (MvPolynomial.X 1) =
      MvPolynomial.C hF * MvPolynomial.X 1 + MvPolynomial.C hF.derivative * MvPolynomial.X 0 +
        MvPolynomial.C lift.derivative := by
    change (forward2Gen (H.map point) lift).toRingHom (MvPolynomial.X 1) = _; rw [hf]; simp [hF]
  have hfy2 : forward2Gen (H.map point) lift (MvPolynomial.X 2) =
      MvPolynomial.C hF * MvPolynomial.X 2 + MvPolynomial.C hF.derivative * MvPolynomial.X 1 +
        MvPolynomial.C (hasse2 hF) * MvPolynomial.X 0 + MvPolynomial.C (hasse2 lift) := by
    change (forward2Gen (H.map point) lift).toRingHom (MvPolynomial.X 2) = _; rw [hf]; simp [hF]
  have hmap_base (p : Polynomial SeedPoly) :
      forward2Gen (H.map point) lift (MvPolynomial.C (p.map (MvPolynomial.map (point.comp Polynomial.C)))) =
        MvPolynomial.C ((p.map (MvPolynomial.map (Polynomial.C (R := L)))).map s) := by
    change (forward2Gen (H.map point) lift).toRingHom _ = _
    rw [hf, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_map, Polynomial.map_map]
    congr 1; apply congrArg (fun φ => p.map φ)
    apply MvPolynomial.ringHom_ext
    · intro a; simp [s, seedAt2]
    · intro j; simp [s, seedAt2]
  have hsupp_grade : ∀ e ∈ P.support, grade2 e ≤ B := by
    intro e he
    have hne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    obtain ⟨t, ht⟩ : ∃ t, (P.coeff e).coeff t ≠ 0 := by
      by_contra! hall; apply hne; apply Polynomial.ext; intro t; simpa using hall t
    obtain ⟨u, hu⟩ : ∃ u, ((P.coeff e).coeff t).coeff u ≠ 0 := by
      by_contra! hall; apply ht; apply MvPolynomial.ext; intro u; simpa using hall u
    exact (hP e t u hu).1
  unfold clearedFwd2
  rw [map_sum]
  conv_rhs => rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e he
  have hge := hsupp_grade e he
  have hmon_rhs : forward2Gen (H.map point) lift
      (mapSource2 (point.comp (Polynomial.C (R := L))) (MvPolynomial.monomial e (P.coeff e))) =
      MvPolynomial.C (((P.coeff e).map (MvPolynomial.map (Polynomial.C (R := L)))).map s) *
        (forward2Gen (H.map point) lift (MvPolynomial.X 0)) ^ e 0 *
        (forward2Gen (H.map point) lift (MvPolynomial.X 1)) ^ e 1 *
        (forward2Gen (H.map point) lift (MvPolynomial.X 2)) ^ e 2 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by intro j; simp), Fin.prod_univ_three]
    simp only [map_mul, map_pow, mapSource2, jetMap2, MvPolynomial.map_C, MvPolynomial.map_X,
      Polynomial.coe_mapRingHom]
    rw [hmap_base]
    ring
  rw [hmon_rhs]
  have hy0 : jetMap2 s (scalarJet2 d * (MvPolynomial.C (H.map (MvPolynomial.C (σ := Fin 2))) * MvPolynomial.X 0) +
      MvPolynomial.C N) = scalarJet2 d' * forward2Gen (H.map point) lift (MvPolynomial.X 0) := by
    simp only [jetMap2, scalarJet2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      Polynomial.coe_mapRingHom, Polynomial.map_C, hh_map, hN_map, hfy0]
    ring
  have hy1 : jetMap2 s (scalarJet2 d * (MvPolynomial.C (H.map (MvPolynomial.C (σ := Fin 2))) * MvPolynomial.X 1 +
      MvPolynomial.C (H.map (MvPolynomial.C (σ := Fin 2))).derivative * MvPolynomial.X 0) +
      MvPolynomial.C N.derivative) = scalarJet2 d' * forward2Gen (H.map point) lift (MvPolynomial.X 1) := by
    simp only [jetMap2, scalarJet2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      Polynomial.coe_mapRingHom, Polynomial.map_C, ← Polynomial.derivative_map, hh_map, hN1, hfy1]
    ring
  have hy2 : jetMap2 s (scalarJet2 d * (MvPolynomial.C (H.map (MvPolynomial.C (σ := Fin 2))) * MvPolynomial.X 2 +
      MvPolynomial.C (H.map (MvPolynomial.C (σ := Fin 2))).derivative * MvPolynomial.X 1 +
      MvPolynomial.C (hasse2 (H.map (MvPolynomial.C (σ := Fin 2)))) * MvPolynomial.X 0) +
      MvPolynomial.C (hasse2 N)) = scalarJet2 d' * forward2Gen (H.map point) lift (MvPolynomial.X 2) := by
    simp only [jetMap2, scalarJet2, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      Polynomial.coe_mapRingHom, Polynomial.map_C, ← Polynomial.derivative_map, ← hasse2_map,
      hh_map, hN2, hfy2]
    ring
  dsimp only [s] at hy0 hy1 hy2
  simp only [map_mul, map_pow, hy0, hy1, hy2]
  have hdmap : jetMap2 (seedAt2 point) (scalarJet2 d) = scalarJet2 d' := by simp [jetMap2, scalarJet2, d', s]
  have hCmap : jetMap2 (seedAt2 point) (MvPolynomial.C ((P.coeff e).map (MvPolynomial.map (Polynomial.C (R := L))))) =
      MvPolynomial.C (((P.coeff e).map (MvPolynomial.map (Polynomial.C (R := L)))).map s) := by
    simp [jetMap2, s]
  rw [hdmap, hCmap, mul_pow, mul_pow, mul_pow]
  have hpow : scalarJet2 d' ^ (B - grade2 e) * scalarJet2 d' ^ e 0 *
      scalarJet2 d' ^ e 1 * scalarJet2 d' ^ e 2 = scalarJet2 d' ^ B := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1; unfold grade2 at hge ⊢; omega
  rw [← hpow]; ring

private abbrev Row2 := (Fin 3 →₀ ℕ) × ℕ × Exponent

private def readRow2 {R : Type} [CommRing R] (Q : TrueSource2 R) (G : Polynomial (Seed R))
    (r : Row2) : R :=
  (((Q.coeff r.1) %ₘ G).coeff r.2.1).coeff r.2.2

private def rowsOfColumn2 (Q : TrueSource2 Parameter) (G : Polynomial (Seed Parameter)) :
    Finset Row2 :=
  Q.support.biUnion fun e =>
    let p := Q.coeff e %ₘ G
    p.support.biUnion fun a => (p.coeff a).support.image fun u => (e, a, u)

private theorem mem_rowsOfColumn2 (Q : TrueSource2 Parameter) (G : Polynomial (Seed Parameter))
    (r : Row2) (hr : readRow2 Q G r ≠ 0) : r ∈ rowsOfColumn2 Q G := by
  obtain ⟨e, a, u⟩ := r
  refine Finset.mem_biUnion.mpr ⟨e, MvPolynomial.mem_support_iff.mpr ?_, ?_⟩
  · intro h; exact hr (by simp [readRow2, h])
  refine Finset.mem_biUnion.mpr ⟨a, Polynomial.mem_support_iff.mpr ?_, ?_⟩
  · intro h; exact hr (by simp [readRow2, h])
  exact Finset.mem_image.mpr ⟨u, MvPolynomial.mem_support_iff.mpr hr, rfl⟩

private theorem readRow2_map {F : Type} [Field F] (point : Parameter →+* F)
    (Q : TrueSource2 Parameter) {G : Polynomial (Seed Parameter)} (hG : G.Monic) (r : Row2) :
    readRow2 (mapSource2 point Q) (G.map (MvPolynomial.map point)) r = point (readRow2 Q G r) := by
  simp only [readRow2, mapSource2, jetMap2, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom,
    ← Polynomial.map_modByMonic (MvPolynomial.map point) hG, Polynomial.coeff_map,
    MvPolynomial.coeff_map]

private def readRow2Linear {F : Type} [Field F] (G : Polynomial (Seed F)) (r : Row2) :
    TrueSource2 F →ₗ[F] F :=
  (MvPolynomial.lcoeff F r.2.2).comp <|
    ((Polynomial.lcoeff (Seed F) r.2.1).restrictScalars F).comp <|
    ((Polynomial.modByMonicHom G).restrictScalars F).comp <|
    ((MvPolynomial.lcoeff (Polynomial (Seed F)) r.1).restrictScalars F)

private theorem readRow2_sum {F ι : Type} [Field F] [Fintype ι]
    (Q : ι → TrueSource2 F) (v : ι → F) (G : Polynomial (Seed F)) (r : Row2) :
    readRow2 (∑ k, v k • Q k) G r = ∑ k, v k * readRow2 (Q k) G r := by
  change readRow2Linear G r (∑ k, v k • Q k) = ∑ k, v k • readRow2Linear G r (Q k)
  simp only [map_sum, map_smul]

private theorem dvd_iff_read2 {F : Type} [Field F] (Q : TrueSource2 F)
    {G : Polynomial (Seed F)} (hG : G.Monic) :
    (MvPolynomial.C (G.map (algebraMap (Seed F) (SeedFrac F))) : JetPolys2 (SeedFrac F)) ∣
      jetMap2 (algebraMap (Seed F) (SeedFrac F)) Q ↔ ∀ r, readRow2 Q G r = 0 := by
  let f := algebraMap (Seed F) (SeedFrac F)
  have h : (MvPolynomial.C (G.map f) : JetPolys2 (SeedFrac F)) ∣ jetMap2 f Q ↔
      ∀ e, Q.coeff e %ₘ G = 0 := by
    simp only [MvPolynomial.C_dvd_iff_dvd_coeff, jetMap2, MvPolynomial.coeff_map,
      Polynomial.coe_mapRingHom]
    apply forall_congr'; intro e
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hG.map f), ← Polynomial.map_modByMonic f hG,
      Polynomial.map_eq_zero_iff (IsFractionRing.injective (Seed F) (SeedFrac F))]
  rw [h]
  constructor
  · intro hz r; simp [readRow2, hz]
  · intro hz e
    apply Polynomial.ext; intro a; rw [Polynomial.coeff_zero]
    apply MvPolynomial.ext; intro u
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact hz (e, a, u)

private theorem matrix_of_columns2 {ι : Type} [Fintype ι]
    (Q : ι → TrueSource2 Parameter) (G : Polynomial (Seed Parameter)) (hG : G.Monic) :
    ∃ n : ℕ, ∃ M : Matrix (Fin n) ι Parameter,
      ∀ (F : Type) [Field F] (point : Parameter →+* F) (v : ι → F),
        (M.map point).mulVec v = 0 ↔
          (MvPolynomial.C (G.map (seedAt2 point)) : JetPolys2 (SeedFrac F)) ∣
            ∑ k, v k • jetMap2 (seedAt2 point) (Q k) := by
  classical
  let rows := Finset.univ.biUnion fun k => rowsOfColumn2 (Q k) G
  let eqv : Fin rows.card ≃ ↥rows := (Fintype.equivFinOfCardEq (Fintype.card_coe rows)).symm
  let M : Matrix (Fin rows.card) ι Parameter := fun r k => readRow2 (Q k) G (eqv r).val
  refine ⟨rows.card, M, ?_⟩
  intro F _ point v
  let inc := algebraMap (Seed F) (SeedFrac F)
  let incAlg : TrueSource2 F →ₐ[F] JetPolys2 (SeedFrac F) :=
    MvPolynomial.mapAlgHom (Polynomial.mapAlgHom (IsScalarTower.toAlgHom F (Seed F) (SeedFrac F)))
  let G' := G.map (MvPolynomial.map point)
  let Q' : ι → TrueSource2 F := fun k => mapSource2 point (Q k)
  let q := ∑ k, v k • Q' k
  have hcomp (k : ι) : incAlg (Q' k) = jetMap2 (seedAt2 point) (Q k) := by
    apply MvPolynomial.ext; intro e
    apply Polynomial.ext; intro a
    simp only [incAlg, Q', mapSource2, jetMap2, MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map,
      Polynomial.coe_mapRingHom, Polynomial.coeff_map, seedAt2, RingHom.comp_apply]
    change (Polynomial.map (algebraMap (Seed F) (SeedFrac F))
        (Polynomial.map (MvPolynomial.map point) ((Q k).coeff e))).coeff a = _
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
  have hq : jetMap2 inc q = ∑ k, v k • jetMap2 (seedAt2 point) (Q k) := by
    change incAlg (∑ k, v k • Q' k) = _
    simp only [map_sum, map_smul, hcomp]
  rw [← hq, ← Polynomial.map_map (MvPolynomial.map point) inc, dvd_iff_read2 q (hG.map _)]
  have hread (r : Row2) : readRow2 q G' r = ∑ k, v k * point (readRow2 (Q k) G r) := by
    rw [readRow2_sum]
    simp only [Q', G', readRow2_map point _ hG]
  have heval (r : Fin rows.card) : ((M.map point).mulVec v) r = readRow2 q G' (eqv r).val := by
    rw [hread]
    change ∑ k, point (readRow2 (Q k) G (eqv r).val) * v k = _
    simp only [mul_comm]
  change (M.map point).mulVec v = 0 ↔ ∀ r, readRow2 q G' r = 0
  constructor
  · intro hv r
    by_cases hr : r ∈ rows
    · have he := congrFun hv (eqv.symm ⟨r, hr⟩)
      rw [heval] at he
      simpa only [Equiv.apply_symm_apply, Pi.zero_apply] using he
    · rw [hread]
      apply Finset.sum_eq_zero; intro k _
      have hz : readRow2 (Q k) G r = 0 := by
        by_contra hn
        exact hr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, mem_rowsOfColumn2 _ _ _ hn⟩)
      rw [hz, map_zero, mul_zero]
  · intro hv
    funext r
    exact (heval r).trans (hv (eqv r).val)

private theorem deformation_matrix2 {h B J U : ℕ} {D : PoleData h} {Crt : CRTLift D}
    (E : RegularDeformation D Crt) (ι : Type) [Fintype ι] (P : ι → Source2)
    (hP : ∀ k, Shaped2 B J U (P k)) :
    ∃ n : ℕ, ∃ M : Matrix (Fin n) ι Parameter,
      (∀ v : ι → L, (M.map specialPoint).mulVec v = 0 ↔
        PoleTest2 B J (poleProduct D) (crtPolynomial Crt) (Fintype.linearCombination L P v)) ∧
      ∀ v : ι → GenericField, (M.map genericPoint).mulVec v = 0 ↔
        PoleTest2 B J (E.H.map genericPoint) (liftAt genericPoint E.num E.den)
          (Fintype.linearCombination GenericField
            (fun k => mapSource2 (genericPoint.comp (Polynomial.C (R := L))) (P k)) v) := by
  classical
  let G := (E.H.map (MvPolynomial.C (σ := Fin 2))) ^ (B + J)
  obtain ⟨n, M, hM⟩ := matrix_of_columns2 (fun k => clearedFwd2 B E.H E.num E.den (P k)) G
    ((E.monic.map _).pow _)
  have fibre {F : Type} [Field F] (point : Parameter →+* F)
      (hd : MvPolynomial.map point E.den ≠ 0) (v : ι → F) :
      (M.map point).mulVec v = 0 ↔
        PoleTest2 B J (E.H.map point) (liftAt point E.num E.den)
          (Fintype.linearCombination F
            (fun k => mapSource2 (point.comp (Polynomial.C (R := L))) (P k)) v) := by
    let f := forward2Gen (E.H.map point) (liftAt point E.num E.den)
    let d := scalarJet2 (seedAt2 point E.den)
    have hu : IsUnit d := by
      have hn : seedAt2 point E.den ≠ 0 := by
        intro hz
        exact hd (IsFractionRing.injective (Seed F) (SeedFrac F) (hz.trans (map_zero _).symm))
      exact ((isUnit_iff_ne_zero.mpr hn).map Polynomial.C).map MvPolynomial.C
    rw [hM F point v]
    simp only [clearedFwd2_specializes point E.H E.num E.den hd (hP _)]
    have hsum : (∑ k, v k • (d ^ B * f (mapSource2 (point.comp (Polynomial.C (R := L))) (P k)))) =
        d ^ B * f (Fintype.linearCombination F
          (fun k => mapSource2 (point.comp (Polynomial.C (R := L))) (P k)) v) := by
      simp only [Fintype.linearCombination_apply, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    have hG : G.map (seedAt2 point) =
        ((E.H.map point).map (algebraMap F (SeedFrac F))) ^ (B + J) := by
      simp only [G, Polynomial.map_pow, Polynomial.map_map]
      congr 1; apply congrArg (fun φ => E.H.map φ)
      apply Polynomial.ringHom_ext
      · intro x
        simp [seedAt2, IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]
      · simp [seedAt2, IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]
    rw [hsum, (hu.pow B).dvd_mul_left, hG]
    rfl
  refine ⟨n, M, ?_, fibre genericPoint E.genericDen⟩
  intro v
  have hpoint : specialPoint.comp (Polynomial.C (R := L)) = RingHom.id L := by
    ext a; simp [specialPoint]
  have hmap (Q : Source2) : mapSource2 (RingHom.id L) Q = Q := by
    apply MvPolynomial.ext; intro e
    apply Polynomial.ext; intro a
    simp only [mapSource2, jetMap2, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map, MvPolynomial.map_id]
  simpa only [E.specialH, E.specialLift, hpoint, hmap] using fibre specialPoint E.specialDen v

private abbrev ScalarRow2 (h B J U : ℕ) :=
  Σ _t : Fin (2 * h), Σ r : LocalPoleIndex2 B J, Fin (triangle U + (U + 1) * (B - r.1.val))

private theorem scalarRow2_card_eq (h B J U : ℕ) :
    Fintype.card (ScalarRow2 h B J U) =
      poleCredit2 h B J U + 2 * h * (U + 1) * poleMoment2 B J := by
  simp only [ScalarRow2, Fintype.card_sigma, Fintype.card_fin]
  have hinner : ∑ r : LocalPoleIndex2 B J, (triangle U + (U + 1) * (B - r.1.val)) =
      poleRows2 B J * triangle U + (U + 1) * poleMoment2 B J := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      card_localPoleIndex2, sum_degree_localPoleIndex2, smul_eq_mul]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold poleCredit2; ring

private theorem simple_rank_le2 {F ι : Type} [Field F] [Fintype ι] {h B J U : ℕ}
    {H : Polynomial F} {lift : Polynomial (SeedFrac F)} (G : SimplePoles h H lift)
    (P : ι → TrueSource2 F) (hP : ∀ k, Shaped2 B J U (P k)) {n : ℕ}
    (M : Matrix (Fin n) ι F)
    (hM : ∀ v, M.mulVec v = 0 ↔ PoleTest2 B J H lift (Fintype.linearCombination F P v)) :
    M.rank ≤ poleCredit2 h B J U + 2 * h * (U + 1) * poleMoment2 B J := by
  classical
  have hread (t : Fin (2 * h)) (r : LocalPoleIndex2 B J) :=
    seedWindow_read F U (B - r.1.val) (G.side t)
  choose read hread using hread
  let f : (ι → F) →ₗ[F] (ScalarRow2 h B J U → F) :=
    LinearMap.pi fun x =>
      ((LinearMap.proj x.2.2).comp (read x.1 x.2.1)).comp
        ((localProbe2 B J (G.root x.1) (G.side x.1) (G.a x.1) (G.b x.1) (G.c x.1) x.2.1).comp
          (Fintype.linearCombination F P))
  have hker : LinearMap.ker f ≤ LinearMap.ker M.mulVecLin := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply (hM v).mpr
    apply poleTest2_of_local B J G
    intro t
    have hv' := shaped2_combination hP v
    apply local_pole_tests2 B J U H lift (G.root t) (G.side t) (G.a t) (G.b t) (G.c t)
      (G.vanishes t) (G.b_ne t) (G.centre t) hv'
    intro r
    apply hread t r _ (localProbe2_window (G.root t) (G.side t) (G.a t) (G.b t) (G.c t) r hv')
    funext k
    exact congrFun (LinearMap.mem_ker.mp hv) ⟨t, r, k⟩
  have hn := Submodule.finrank_mono hker
  have hr : Module.finrank F (LinearMap.range f) ≤
      poleCredit2 h B J U + 2 * h * (U + 1) * poleMoment2 B J := by
    refine (LinearMap.range f).finrank_le.trans ?_
    rw [Module.finrank_pi, scalarRow2_card_eq]
  have hf := f.finrank_range_add_finrank_ker
  have hm := M.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

/-- Parametric pole-cancellation rank bound for the Order-2 CRT pole bank. -/
theorem pole_bound2 {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (m B J U W : ℕ) :
    Module.finrank L (contacted2 h word m B J U W) ≤
      poleCredit2 h B J U + 2 * h * (U + 1) * poleMoment2 B J +
        Module.finrank L (complete2 Crt word m B J U W) := by
  classical
  obtain ⟨E⟩ := regular_deformation hpos hchar D Crt
  let A := contacted2 h word m B J U W
  haveI : Module.Finite L A := contacted2_finite h word m B J U W
  let d := Module.finrank L A
  let basis := Module.finBasis L A
  let P : Fin d → Source2 := fun k => basis k
  have hP (k : Fin d) : Shaped2 B J U (P k) := contacted2_shaped2 (basis k).property
  obtain ⟨n, M, hspecial, hgeneric⟩ := deformation_matrix2 E (Fin d) P hP
  let embed := genericPoint.comp (Polynomial.C (R := L))
  have hgen := simple_rank_le2 E.genericPoles
    (fun k => mapSource2 embed (P k)) (fun k => shaped2_map embed (hP k)) _ hgeneric
  have hrank := (specialization_rank_le M).trans hgen
  let f := (M.map specialPoint).mulVecLin
  have hf : ∀ v : Fin d → L,
      Fintype.linearCombination L P v = ((basis.equivFun.symm v : A) : Source2) := by
    intro v
    rw [Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply]
    symm
    simpa only [map_smul, Submodule.subtype_apply, P] using
      map_sum A.subtype (fun k => v k • basis k) Finset.univ
  have hker_le : Module.finrank L (LinearMap.ker f) ≤
      Module.finrank L (complete2 Crt word m B J U W) := by
    let g : LinearMap.ker f →ₗ[L] complete2 Crt word m B J U W :=
      { toFun := fun v =>
          ⟨((basis.equivFun.symm v.1 : A) : Source2),
            (basis.equivFun.symm v.1).property,
            (poleTest2_iff_mem_poleSpace2 Crt _).mp (by
              rw [← hf v.1]
              exact (hspecial v.1).mp (LinearMap.mem_ker.mp v.2))⟩
        map_add' := fun u v => by
          apply Subtype.ext
          change ((basis.equivFun.symm (u.1 + v.1) : A) : Source2) = _
          rw [map_add]; rfl
        map_smul' := fun c v => by
          apply Subtype.ext
          change ((basis.equivFun.symm (c • v.1) : A) : Source2) = _
          rw [map_smul]; rfl }
    have hinj : Function.Injective g := by
      intro u v huv
      apply Subtype.ext
      apply basis.equivFun.symm.injective
      apply Subtype.ext
      exact congrArg (fun x : complete2 Crt word m B J U W => (x : Source2)) huv
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hdim := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  change d ≤ _
  have hrf : Module.finrank L (LinearMap.range f) = (M.map specialPoint).rank := rfl
  omega

/-! ### 4. Parametric Lower Bounds & `(160, 222, 64, 1500)` Supply > Avoid -/

/-- Parametric lower bound on `finrank L (complete2 ...)`. -/
theorem complete2_finrank_ge {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) (hhi : h ≤ 131071)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {m B J U W : ℕ}
    (hw : rawWidthCond2 h B J W) :
    rawVolume2 h B J U W ≤
      Fintype.card I * (triangle U * nodeRank2 m B J) +
      2 * h * (U + 1) * poleMoment2 B J +
      Module.finrank L (complete2 Crt word m B J U W) := by
  have hamb := finrank_ambient2 (U := U) hhi hw
  have hphys := physical_codim_le2 (h := h) (m := m) (B := B) (J := J) (U := U) (W := W) word
  have hpole := pole_bound2 hpos hchar Crt word m B J U W
  omega

/-- Parametric telescoping lower bound on `∑ k ∈ range (W + 1), finrank FX (evaluated2 ... k)`. -/
theorem evaluated2_sum_ge {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) (hhi : h ≤ 131069)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {m B J U W : ℕ}
    (hw : rawWidthCond2 h B J W) :
    rawVolume2 h B J U W ≤
      Fintype.card I * (triangle U * nodeRank2 m B J) +
      2 * h * (U + 1) * poleMoment2 B J +
      ∑ k ∈ Finset.range (W + 1), Module.finrank FX (evaluated2 Crt word m B J U k) := by
  have hcomp := complete2_finrank_ge hpos hchar (by omega) Crt word (m := m) (U := U) hw
  have htel := telescope2 hhi Crt word m B J U W
  omega

/-- Closed-form summary moments for evaluating `rawSlotVolume2` linearly in `h`. -/
def sumSlots2 (B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), ∑ r ∈ Finset.range (min J (2 * q) + 1), slotCount2 q r

def sumOrd2 (B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), ∑ r ∈ Finset.range (min J (2 * q) + 1), slotCount2 q r * r

def sumDeg2 (B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), ∑ r ∈ Finset.range (min J (2 * q) + 1), slotCount2 q r * q

/-- Sum of `e 1 + e 2` over all `(e 0, e 1, e 2)` with `grade2 e ≤ B` and `jetOrder2 e ≤ J`. -/
def sumJetBC2 (B J : ℕ) : ℕ :=
  ∑ e ∈ jetExpFinset B J, (e 1 + e 2)

/-- Computable formula for `sumJetBC2 B J`. -/
def sumJetBC2Formula (B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B + 1), ∑ e2 ∈ Finset.range (min q (J / 2) + 1),
    ∑ e1 ∈ Finset.range (min (q - e2) (J - 2 * e2) + 1), (e1 + e2)

theorem sumJetBC2_eq_formula (B J : ℕ) : sumJetBC2 B J = sumJetBC2Formula B J := by
  have hpart : jetExpFinset B J =
      (Finset.range (B + 1)).biUnion fun q =>
        (Finset.range (min q (J / 2) + 1)).biUnion fun e2 =>
          (Finset.range (min (q - e2) (J - 2 * e2) + 1)).image fun e1 =>
            Finsupp.equivFunOnFinite.symm ![q - e1 - e2, e1, e2] := by
    ext e
    simp only [mem_jetExpFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hq, hr⟩
      refine ⟨grade2 e, by omega, e 2, ?_, e 1, ?_, ?_⟩
      · unfold grade2 at hq ⊢; unfold jetOrder2 at hr; omega
      · unfold grade2 at hq ⊢; unfold jetOrder2 at hr; omega
      · ext j; fin_cases j <;> simp [grade2] <;> omega
    · rintro ⟨q, hq, e2, he2, e1, he1, rfl⟩
      constructor
      · unfold grade2; simp; omega
      · unfold jetOrder2; simp; omega
  unfold sumJetBC2 sumJetBC2Formula
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl; intro q _
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro e2 _
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro e1 _; simp
      · intro a _ b _ h
        simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
    · intro a _ b _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
      exact hne (by simpa using (congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq).symm)
  · intro q1 hq1 q2 hq2 hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at h1 h2
    obtain ⟨e2, he2, e1, he1, rfl⟩ := h1
    obtain ⟨e2', he2', e1', he1', heq⟩ := h2
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
    have h1' := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
    have h2' := congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
    simp at h0 h1' h2'
    omega

theorem rawSlotVolume2_eq {h B J W : ℕ} (hw : rawWidthCond2 h B J W) :
    rawSlotVolume2 h B J W + (131071 - h) * sumDeg2 B J =
      (W + 1) * sumSlots2 B J + sumOrd2 B J := by
  unfold rawSlotVolume2 sumDeg2 sumSlots2 sumOrd2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro q hq
  have hqle : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro r hr
  have hrle : r ≤ min J (2 * q) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hle := hw q hqle r hrle
  have hsub : slotCount2 q r * (W + 1 + r - q * (131071 - h)) +
      slotCount2 q r * (q * (131071 - h)) = slotCount2 q r * (W + 1 + r) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  calc slotCount2 q r * (W + 1 + r - q * (131071 - h)) + (131071 - h) * (slotCount2 q r * q)
      = slotCount2 q r * (W + 1 + r - q * (131071 - h)) + slotCount2 q r * (q * (131071 - h)) := by ring
    _ = slotCount2 q r * (W + 1 + r) := hsub
    _ = (W + 1) * slotCount2 q r + slotCount2 q r * r := by ring

end

section ComputableMoments2

private def sumPow2B (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | d + 1 => sumPow2B f a d + sumPow2B f (a + 2 ^ d) d

private theorem sumPow2B_eq (f : ℕ → ℕ) (d : ℕ) : ∀ a,
    sumPow2B f a d = ∑ j ∈ Finset.range (2 ^ d), f (a + j) := by
  induction d with
  | zero => intro a; simp [sumPow2B]
  | succ d ih =>
    intro a
    rw [sumPow2B, ih a, ih (a + 2 ^ d), pow_succ, mul_two, Finset.sum_range_add]
    congr 1; apply Finset.sum_congr rfl; intro j _; rw [Nat.add_assoc]

private def sum223 (f : ℕ → ℕ) : ℕ :=
  sumPow2B f 0 7 + sumPow2B f 128 6 + sumPow2B f 192 4 +
    sumPow2B f 208 3 + sumPow2B f 216 2 + sumPow2B f 220 1 + sumPow2B f 222 0

private theorem sum223_eq (f : ℕ → ℕ) :
    sum223 f = ∑ q ∈ Finset.range 223, f q := by
  unfold sum223
  rw [sumPow2B_eq, sumPow2B_eq, sumPow2B_eq, sumPow2B_eq, sumPow2B_eq, sumPow2B_eq, sumPow2B_eq]
  change (∑ j ∈ Finset.range 128, f (0 + j)) + (∑ j ∈ Finset.range 64, f (128 + j)) +
      (∑ j ∈ Finset.range 16, f (192 + j)) + (∑ j ∈ Finset.range 8, f (208 + j)) +
      (∑ j ∈ Finset.range 4, f (216 + j)) + (∑ j ∈ Finset.range 2, f (220 + j)) +
      (∑ j ∈ Finset.range 1, f (222 + j)) =
    ∑ q ∈ Finset.range (128 + (64 + (16 + (8 + (4 + (2 + 1)))))), f q
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Nat.zero_add, ← Nat.add_assoc]

private def sumRangeFast (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeFast f n + f n

private theorem sumRangeFast_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRangeFast f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRangeFast, ih, Finset.sum_range_succ]

private theorem sumSlots2_222_64 : sumSlots2 222 64 = 207999 := by
  have h1 : sumSlots2 222 64 =
      sum223 (fun q => sumRangeFast (fun r => slotCount2 q r) (min 64 (2 * q) + 1)) := by
    rw [sum223_eq]; unfold sumSlots2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeFast_eq]
  rw [h1]; decide +kernel

private theorem sumOrd2_222_64 : sumOrd2 222 64 = 8643536 := by
  have h1 : sumOrd2 222 64 =
      sum223 (fun q => sumRangeFast (fun r => slotCount2 q r * r) (min 64 (2 * q) + 1)) := by
    rw [sum223_eq]; unfold sumOrd2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeFast_eq]
  rw [h1]; decide +kernel

private theorem sumDeg2_222_64 : sumDeg2 222 64 = 26317137 := by
  have h1 : sumDeg2 222 64 =
      sum223 (fun q => sumRangeFast (fun r => slotCount2 q r * q) (min 64 (2 * q) + 1)) := by
    rw [sum223_eq]; unfold sumDeg2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeFast_eq]
  rw [h1]; decide +kernel

private theorem poleMoment2_222_64 : poleMoment2 222 64 = 3818079375 := by
  have h1 : poleMoment2 222 64 =
      sum223 (fun q => (222 + 64 - q) * (222 - q) *
        sumRangeFast (fun r => slotCount2 q r) (min 64 (2 * q) + 1)) := by
    rw [sum223_eq]; unfold poleMoment2 gradeCount2
    apply Finset.sum_congr rfl; intro q _; rw [sumRangeFast_eq]
  rw [h1]; decide +kernel

private theorem sumJetBC2_222_64 : sumJetBC2 222 64 = 6458496 := by
  rw [sumJetBC2_eq_formula]
  have h1 : sumJetBC2Formula 222 64 =
      sum223 (fun q => sumRangeFast (fun e2 =>
        sumRangeFast (fun e1 => e1 + e2) (min (q - e2) (64 - 2 * e2) + 1)) (min q 32 + 1)) := by
    rw [sum223_eq]; unfold sumJetBC2Formula
    apply Finset.sum_congr rfl; intro q _
    rw [sumRangeFast_eq]
    apply Finset.sum_congr rfl; intro e2 _; rw [sumRangeFast_eq]
  rw [h1]; decide +kernel

/-- Concrete supply-exceeds-avoidance theorem for `(m = 160, B = 222, J = 64, U = 1500)`
uniformly across ALL heights `2295 ≤ h ≤ 2329` (`W = 160 * 179720 - 1 = 28755199`). -/
theorem supply_gt_avoid2_160_222_64_1500 {h : ℕ} (hlo : 2295 ≤ h) (hhi : h ≤ 2329)
    {D : K1_14_1.PoleData h} (Crt : K1_14_1.CRTLift D) (word : K1.I → K1_14.L) :
    3 * h * K1_14.triangle 1500 * sumJetBC2 222 64 <
      ∑ k ∈ Finset.range 28755200, Module.finrank K1_14.FX (evaluated2 Crt word 160 222 64 1500 k) := by
  have hw : rawWidthCond2 h 222 64 28755199 := by
    intro q hq r _
    have hmul : q * (131071 - h) ≤ 222 * (131071 - 2295) := Nat.mul_le_mul hq (by omega)
    omega
  have hge := evaluated2_sum_ge (hpos := by omega) (hchar := by change h < 2130706433; omega)
    (hhi := by omega) Crt word (m := 160) (U := 1500) hw
  have hvol := rawSlotVolume2_eq hw
  rw [sumSlots2_222_64, sumOrd2_222_64, sumDeg2_222_64] at hvol
  unfold rawVolume2 at hge
  rw [nodeRank2_160_222_64, poleMoment2_222_64] at hge
  rw [sumJetBC2_222_64]
  have hcardI : Fintype.card K1.I = 262144 := Fintype.card_fin (2^18)
  have htri : K1_14.triangle 1500 = 1127251 := by unfold K1_14.triangle; norm_num
  rw [hcardI, show (28755199 + 1 : ℕ) = 28755200 from rfl] at hge
  rw [htri] at hge ⊢
  omega

end ComputableMoments2

end Koala6971.Order2


end
