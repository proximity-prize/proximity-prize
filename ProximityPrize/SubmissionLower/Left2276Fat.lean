import ProximityPrize.SubmissionLower.Left2276Base
import ProximityPrize.SubmissionLower.Layer6971LayerFamilies

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

/-!
# LeftBank 2256-2276 Fat-Factor Equations (`fatOrder = 24,972`, `divisorOrder = 22,500`) and Pricing

1. Derives `fat_of_family_2276` at agreement `179,691` for `1 ≤ M.overhead ≤ 2276`, obtaining
   resultant order `24,972` (`Holds2276`) via the single-slope `(8, 57)` tropical hull.
2. Adapts `Low6969FatCount` (`buy_divisors`, `residual_strata`, `isolated_bound`, `singular`,
   `divisor`, `highCurve`) to `fatOrder2276 = 24,972`, `divisorOrder2276 = 22,500`,
   `divisorBox2276 = ⟨18698, 6331, 0⟩`, `SmallFactor2276` (`anchorCutoff2276 = 19,590,905`),
   and unscaled `Messages2276` (`GAP = 46,344`, `ERR = 82,453`).
3. Proves `fat_price_2276_plus_book : Γ.card + 59600 ≤ fatPrice2276 (shape f)` (absorbing
   `book.card ≤ 59,600` directly into the `+155.9T` isolated-point surplus below `isolatedPrice2276`)
   and `fat_price_2276 : Γ.card ≤ fatPrice2276 (shape f)`.
-/

namespace Koala6974.Left2276Fat

/-! ### Tropical Resultant Hull at `A = 179,691`, `cap = 2276`, Resultant Order `24,972` -/

section Layer2276Hull2276
open Polynomial
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)
open scoped BigOperators

private def hf2276 (i : ℕ) := slopeValue 6828 48651 4292929 i
private def hg2276 (i : ℕ) := slopeValue 6828 48651 1932267 i
private def hrow2276 (i : ℕ) := slopeValue 8 57 7294 i

private theorem hf_sup (i : ℕ) : 5030 ≤ 8 * i + 57 * hf2276 i := by
  have minimum : ∀ l : Fin 90, 5030 ≤ 8 * ((4292929 + 6827 - 48651 * l.val) / 6828) + 57 * l.val := by decide
  by_cases h : hf2276 i < 90
  · have ht := minimum ⟨hf2276 i, h⟩
    change 5030 ≤ 8 * ((4292929 + 6827 - 48651 * hf2276 i) / 6828) + 57 * hf2276 i at ht
    have hi : (4292929 + 6827 - 48651 * hf2276 i) / 6828 ≤ i := by unfold hf2276 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega

private theorem hg_sup (i : ℕ) : 2264 ≤ 8 * i + 57 * hg2276 i := by
  have minimum : ∀ l : Fin 41, 2264 ≤ 8 * ((1932267 + 6827 - 48651 * l.val) / 6828) + 57 * l.val := by decide
  by_cases h : hg2276 i < 41
  · have ht := minimum ⟨hg2276 i, h⟩
    change 2264 ≤ 8 * ((1932267 + 6827 - 48651 * hg2276 i) / 6828) + 57 * hg2276 i at ht
    have hi : (1932267 + 6827 - 48651 * hg2276 i) / 6828 ≤ i := by unfold hg2276 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega

private theorem hrow2276_le (i j : ℕ) : hrow2276 (i + j) ≤ hf2276 i + hg2276 j := by
  have hp := hf_sup i
  have hq := hg_sup j
  unfold hrow2276 slopeValue
  omega

private theorem hf2276_sum : (∑ i : Fin 24400, hf2276 i.val) = 28096 := by
  exact sum_trim _ _ 629 _ (by decide) (by intro i hi; unfold hf2276 slopeValue; omega) (by decide)
private theorem hg2276_sum : (∑ i : Fin 35200, hg2276 i.val) = 5780 := by
  exact sum_trim _ _ 283 _ (by decide) (by intro i hi; unfold hg2276 slopeValue; omega) (by decide)
private theorem hrow2276_sum : (∑ i : Fin (24400 + 35200), hrow2276 i.val) = 58848 := by
  exact sum_trim _ _ 912 _ (by decide) (by intro i hi; unfold hrow2276 slopeValue; omega) (by decide)

private def hcol2276 {m n : ℕ} (j : Fin (m + n)) : ℕ :=
  j.addCases (fun i : Fin m => hf2276 i) (fun i : Fin n => hg2276 i)

private theorem resultant_order_2276_gen {R : Type*} [CommRing R]
    (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 6828 * i + 48651 * l < 4292929 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 6828 * i + 48651 * l < 1932267 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 24972 ∣ Polynomial.resultant F G 24400 35200 := by
  have hf : ∀ i, (Polynomial.X : Polynomial R) ^ (hf2276 i) ∣ F.coeff i := by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold hf2276 slopeValue at hl
    omega
  have hg : ∀ i, (Polynomial.X : Polynomial R) ^ (hg2276 i) ∣ G.coeff i := by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold hg2276 slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => hrow2276 i.val) (hcol2276 (m := 24400) (n := 35200))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, hcol2276, Fin.addCases_left, Set.mem_Icc]
      split_ifs with h
      · have hr := hrow2276_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show hrow2276 i.val - hf2276 j.val ≤ hg2276 (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, hcol2276, Fin.addCases_right, Set.mem_Icc]
      split_ifs with h
      · have hr := hrow2276_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show hrow2276 i.val - hg2276 j.val ≤ hf2276 (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add, hrow2276_sum]
    simp only [hcol2276, Fin.addCases_left, Fin.addCases_right, hf2276_sum, hg2276_sum]
    decide

private theorem resultant_order_2276 :
    Koala6971.HeightRay.DeterminantBound 2276 4292929 1932267 24972 :=
  fun F G hF hG => resultant_order_2276_gen F G hF hG
end Layer2276Hull2276

/-! ### Exact LeftBank 2256-2276 Fat-Factor Parameters & Unscaled Pricing Formula -/

abbrev fatOrder2276 : ℕ := 24972
abbrev divisorOrder2276 : ℕ := 22500
abbrev isolatedOrder2276 : ℕ := 170
abbrev residualOrder2276 : ℕ := fatOrder2276 - divisorOrder2276 + 1
abbrev curveLength2276 : ℕ :=
  (fatOrder2276 - isolatedOrder2276 + 1) * (fatOrder2276 - divisorOrder2276 + 2 - isolatedOrder2276)
abbrev pointLength2276 : ℕ := fatOrder2276 * residualOrder2276 * isolatedOrder2276
abbrev curveLength2276Pub : ℕ := (24637 - 170 + 1) * (24637 - 22500 + 2 - 170)
abbrev pointLength2276Pub : ℕ := 24637 * (24637 - 22500 + 1) * 170

def Holds2276 (E : Low6969Prices.FatEquations) (S : Polynomial K1_13.Geom) : Prop :=
  K1_13.atJet E.common S = 0 ∨ K1_13.OrderAt E.residual S fatOrder2276

def divisorBox2276 : K1_13.Shape :=
  ⟨Low6969Prices.commonBox.b + Low6969Prices.resultantBox.b / divisorOrder2276,
   Low6969Prices.commonBox.j + Low6969Prices.resultantBox.j / divisorOrder2276, 0⟩

theorem divisorBox2276_eq : divisorBox2276 = ⟨18698, 6331, 0⟩ := by
  have hb : Low6969Prices.commonBox.b + Low6969Prices.resultantBox.b / divisorOrder2276 = 18698 := by decide
  have hj : Low6969Prices.commonBox.j + Low6969Prices.resultantBox.j / divisorOrder2276 = 6331 := by decide
  unfold divisorBox2276
  rw [hb, hj]

def cutBox2276 (x : K1_13.Shape) : K1_13.Shape :=
  let h := Low6969FatCount.divisorChart x
  ⟨max (max h.b divisorBox2276.b) (max h.j (divisorBox2276.j + 1)),
   max h.j (divisorBox2276.j + 1), max 1 h.t⟩

def curveMass32_2276 (x : K1_13.Shape) : ℕ :=
  K1_13.mixed32 x.chamber divisorBox2276 (cutBox2276 x) (Low6969FatCount.divisorChart x)

def componentMass32_2276 (x : K1_13.Shape) : ℕ :=
  K1_13.mixed32 x.chamber divisorBox2276 (cutBox2276 x) x.chamber

def hypersurfacePrice2276 (x : K1_13.Shape) : ℕ :=
  let p := x.chamber
  let h := Low6969FatCount.divisorChart x
  K1_13.ceilDiv (Koala6974.Left2276Base.err2276 * curveMass32_2276 x)
      (32 * Koala6974.Left2276Base.gap2276) +
    K1_13.ceilDiv (componentMass32_2276 x) 32 +
    20 * p.b * h.b ^ 2 + 5 * Low6969Prices.physicalDegree * p.b * h.b + 1

def singularPrice2276 (x : K1_13.Shape) : ℕ :=
  Low6969FatCount.singularPrice x

def highCurvePrice2276 (x : K1_13.Shape) : ℕ :=
  let p := x.chamber
  let h := Low6969FatCount.fatChart x
  let q := Low6969Prices.resultantBox
  K1_13.ceilDiv
    (Koala6974.Left2276Base.err2276 * K1_13.mixed32 p q q h +
      Koala6974.Left2276Base.gap2276 * K1_13.mixed32 p q q p)
    (32 * Koala6974.Left2276Base.gap2276 * curveLength2276Pub)

def isolatedPrice2276 : ℕ :=
  let q := Low6969Prices.resultantBox
  K1_13.ceilDiv (3 * q.j ^ 2 * (2 * q.b - q.j))
    (4 * pointLength2276Pub)

def isolatedPrice2276Tight : ℕ :=
  let q := Low6969Prices.resultantBox
  K1_13.ceilDiv (3 * q.j ^ 2 * (2 * q.b - q.j))
    (4 * pointLength2276)

def fatPrice2276 (x : K1_13.Shape) : ℕ :=
  hypersurfacePrice2276 x + singularPrice2276 x + highCurvePrice2276 x + isolatedPrice2276

/-! ### Fat Equations at `A = 179,691`, Retaining Full Order `24,637` -/

section Layer2308Contact2276
noncomputable section
open Polynomial Finset
open K1 K1_13 K1_13_4_3 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight Necessary MixedOrder PairOrders CommonPair toGeneric
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open Koala6971.HeightContact (weightAt OrderAtHeight mixedOrder_iff_coeff seed_motion mixedHasse_order)
open FrobeniusLocator ProximityPrize.Benchmark

private def Bounded2276 (F : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (F.coeff j).natDegree ≤ b + 48651 * j

private theorem bounded2276_mul {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : Bounded2276 F a) (hG : Bounded2276 G b) : Bounded2276 (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]
  omega

private theorem bounded2276_C (f : Polynomial Geom) {a : ℕ} (hf : f.natDegree ≤ a) :
    Bounded2276 (Polynomial.C f) a := by
  intro j
  by_cases h : j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C, h]

private theorem bounded2276_prod {ι : Type*} (A : Finset ι)
    (f : ι → Polynomial (Polynomial Geom)) (b : ι → ℕ) (hf : ∀ i ∈ A, Bounded2276 (f i) (b i)) :
    Bounded2276 (∏ i ∈ A, f i) (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded2276_C (1 : Polynomial Geom) (a := 0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded2276_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem bounded2276_pow {f : Polynomial (Polynomial Geom)} {b : ℕ}
    (hf : Bounded2276 f b) (n : ℕ) : Bounded2276 (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using bounded2276_C (1 : Polynomial Geom) (a := 0) (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded2276_mul ih hf

private theorem line_degree_2276 (Q : Row 3) (T U : Polynomial Geom) (t : ℕ)
    (hQ : RawCut t Q) (hT : T.natDegree ≤ 131071) (hU : U.natDegree ≤ 179693)
    (j : ℕ) : ((line Q T U).coeff j).natDegree ≤ t + 48651 * j := by
  let b (i : Fin 3) : ℕ := 131071 - i.val
  let F (i : Fin 3) : Polynomial (Polynomial Geom) :=
    Polynomial.C (K1_13.jet T i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i : Fin 3) : Bounded2276 (F i) (b i) := by
    intro k
    have ht : (K1_13.jet T i).natDegree ≤ b i :=
      (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
    have hu : (K1_13.jet U i).natDegree ≤ b i + 48651 := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi := i.isLt
      change 179693 - i.val ≤ (131071 - i.val) + 48651
      omega
    change ((F i).coeff k).natDegree ≤ b i + 48651 * k
    rw [show F i = _ from rfl, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    by_cases h0 : k = 0
    · simpa [h0] using ht
    · by_cases h1 : k = 1
      · simpa [h1] using hu
      · simp [h0, h1]
  unfold line
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have hterm := bounded2276_mul (bounded2276_C (Q.coeff a) le_rfl)
    (bounded2276_prod a.support (fun i => F i ^ a i) (fun i => b i * a i)
      (fun i _ => bounded2276_pow (hF i) (a i))) j
  exact hterm.trans (Nat.add_le_add_right (hQ a ha) _)

private theorem raw_locator_order_2276 (w : I → K) (H res T : Polynomial Geom) (t k : ℕ) (Q : Row 3)
    (hT : T.natDegree ≤ 131071)
    (hhits : ∃ A : Finset I, 179691 ≤ A.card ∧
      ∀ i ∈ A, (H * T + res).eval (embed (node i)) = embed (w i))
    (hc : RawContact 5000 w H res Q) (hQ : RawCut t Q)
    (hcut : t + 48651 * k < 5000 * 179691) :
    LowerOrder (MvPolynomial.map inclX Q) (trajectory T) (k + 1) := by
  classical
  obtain ⟨B, hB, hhits⟩ := hhits
  obtain ⟨A, hAB, hA⟩ := Finset.exists_subset_card_eq hB
  let x (i : I) := embed (node i)
  have ho : OrderAt Q T (k + 1) := by
    apply order_of_locator_lines Q T (locator x A) (locator_monic x A).ne_zero
    intro V hV j hj
    let L := locator x A
    let U := L * V
    have hU : U.natDegree ≤ 179693 :=
      natDegree_mul_le.trans (by rw [locator_natDegree, hA]; omega)
    have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
        (Polynomial.X - C (x i)) ^ 5000 ∣ (line Q T U).eval (C c) := by
      rw [eval_line]
      apply hc i
      have hL : L.eval (x i) = 0 := locator_eval_zero x A i hi
      have hU0 : U.eval (x i) = 0 := by simp [U, hL]
      have ht : (T + c • U).eval (x i) = T.eval (x i) := by simp [eval_smul, hU0]
      change (H * (T + c • U) + res).eval (x i) = _
      rw [eval_add, eval_mul, ht, ← eval_mul, ← eval_add]
      exact hhits i (hAB hi)
    have hx : Function.Injective x :=
      (RingHom.injective embed).comp IRSProfile.domain.injective
    apply K1_11.eq_zero_of_many_contacts A x hx 5000
    · exact fun i hi => coeff_contact _ _ _ (hcontact i hi) j
    · rw [hA]
      exact (line_degree_2276 Q T U t hQ hT hU j).trans_lt (by omega)
  intro a
  rw [translate_map]
  intro ha
  exact ho a (MvPolynomial.support_map_subset _ _ ha)

private theorem source_order_2276 {cap : ℕ} {w Γ s}
    (hw : ∀ γ ∈ Γ, ∃ T : Finset I, 179691 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i)
    (P : PoleData Γ s) (L : ResidueChart P)
    {box t F} (hF : Source w P L box t F) {γ} (hγ : γ ∈ Γ)
    (hh : P.H.natDegree ≤ cap) {d : ℕ} (hd : t + d ≤ 5000 * 179691) :
    OrderAtHeight cap (K1_13_4.toGeneric F) (inclConst (P.z γ)) (trajectory (extend (s γ))) d := by
  set z := inclConst (P.z γ)
  set y := trajectory (extend (s γ))
  apply mixedOrder_iff_coeff.mpr
  intro m hm
  let a : SeedVar →₀ ℕ := Finsupp.single none (m none)
  let b : SeedVar →₀ ℕ := m.some.optionElim 0
  have hab : a + b = m := by
    ext i; cases i <;> simp [a, b]
  have hdis : ∀ i, i ∉ a.support ∨ i ∉ b.support := by
    intro i; cases i <;> simp [a, b, Finsupp.mem_support_iff]
  have hlt : t + (3 * cap) * m none + 48651 * m.some.degree < 5000 * 179691 := by
    change (3 * cap) * m none + 48651 * m.some.degree < d at hm
    omega
  have hD := seed_motion w P L hh box t F hF (m none)
  let res := residueAt L.numerator L.denominator (P.z γ)
  obtain ⟨Q, hQ, hrestore⟩ := K1_13_4_3_2.proof w Γ s P L _ _ _ hD γ hγ
  obtain ⟨T, hT, hST⟩ := L.quotient γ hγ
  change extend (s γ) = P.H * T + res at hST
  obtain ⟨A, hA, hhits⟩ := hw γ hγ
  have hhit : ∃ B : Finset I, 179691 ≤ B.card ∧
      ∀ i ∈ B, (P.H * T + res).eval (embed (node i)) = embed (w i) := by
    refine ⟨A, hA, fun i hi => ?_⟩
    rw [← hST, extend, Polynomial.eval_map, Polynomial.eval₂_at_apply, hhits i hi]
  have hcontact := rawContact_of_restore 5000 w P.H res (P.z γ) (box.b + box.j) _ Q
    P.nodes hD.2.2.1 hrestore
  have ho_raw := raw_locator_order_2276 w P.H res T _ m.some.degree Q hT hhit hcontact hQ hlt
  have ho : LowerOrder (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F))) y (m.some.degree + 1) := by
    rw [show y = trajectory (P.H * T + res) by rw [← hST]]
    exact trueOrder_of_raw P.H res T (P.z γ) (box.b + box.j) (m.some.degree + 1) _ Q
      P.monic.ne_zero hrestore ho_raw
  have hc := coeff_eq_zero_of_lowerOrder ho m.some (Nat.lt_succ_self _)
  change (K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F)))).coeff m.some = 0 at hc
  have hmap :
      K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F))) =
        MvPolynomial.C (inclX (P.H ^ (3 * m none))) *
          K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (mixedHasse a F))) := by
    simp [clearedSeed, K1_13_4.toGeneric, a, atSeed, K1_13_4.translate]
  rw [hmap, MvPolynomial.coeff_C_mul] at hc
  have hn : inclX (P.H ^ (3 * m none)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericX)).mpr (pow_ne_zero _ P.monic.ne_zero)
  have hcoef := (mul_eq_zero.mp hc).resolve_left hn
  rw [translate_atSeed, coeff_atSeed_zero, ← partial_eq_mixedHasse, K1_13_4.toGeneric, map_partial,
    translate_partial] at hcoef
  change (hasse a (K1_13_4.translate (atPoint z y) (K1_13_4.toGeneric F))).coeff b = 0 at hcoef
  rw [coeff_partial_eq_of_disjoint _ _ _ hdis, hab] at hcoef
  exact hcoef

private theorem filtered_order_2276 {capSrc cap cut d : ℕ} {w Γ s}
    (hcap : cap ≤ capSrc)
    (hw : ∀ γ ∈ Γ, ∃ T : Finset I, 179691 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i)
    (P : PoleData Γ s) (L : ResidueChart P) (hh : P.H.natDegree ≤ cap)
    (bound : cut + d ≤ 5000 * 179691) (G : PhysicalRow)
    (hG : G ∈ Koala6971.HeightContact.filteredRows w P L capSrc cut) {γ} (hγ : γ ∈ Γ) :
    OrderAtHeight cap (K1_13_4.toGeneric G) (inclConst (P.z γ)) (trajectory (extend (s γ))) d := by
  let z := inclConst (P.z γ)
  let y := trajectory (extend (s γ))
  change G ∈ Submodule.span Geom _ at hG
  induction hG using Submodule.span_induction with
  | mem Q hQ =>
      obtain ⟨t, F, a, hF, ht, rfl⟩ := hQ
      apply mixedHasse_order
      apply source_order_2276 hw P L hF.1 hγ hh
      have hwa : weightAt cap a ≤ weightAt capSrc a := by
        unfold weightAt
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hcap)) _
      change t + weightAt capSrc a ≤ cut at ht
      omega
  | zero =>
    exact mixedOrder_iff_coeff.mpr (fun _ _ => by simp [K1_13_4.toGeneric])
  | add Q R _ _ hQ hR =>
    exact mixedOrder_iff_coeff.mpr (fun a ha => by
      simp only [K1_13_4.toGeneric, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact (congrArg₂ (· + ·)
        (mixedOrder_iff_coeff.mp hQ a ha) (mixedOrder_iff_coeff.mp hR a ha)).trans (add_zero 0))
  | smul c Q _ hQ =>
    apply mixedOrder_iff_coeff.mpr
    intro a ha
    have hsmul : c • Q = MvPolynomial.C (Polynomial.C c) * Q := by
      rw [Algebra.smul_def]
      rfl
    rw [hsmul]
    simp only [K1_13_4.toGeneric, map_mul, MvPolynomial.map_C, K1_13_4.translate, MvPolynomial.eval₂Hom_C,
      MvPolynomial.coeff_C_mul]
    exact mul_eq_zero.mpr (Or.inr (mixedOrder_iff_coeff.mp hQ a ha))

private theorem at2276_2276 {Γ : Finset K} {s : K → Polynomial K} {w : I → K} (P : PoleData Γ s)
    (hw : ∀ γ ∈ Γ, ∃ T : Finset I, 179691 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i)
    (hh : P.H.natDegree ≤ 2276) :
    Koala6971.LayerPairs.HasPair P 2276 4292929 1932267 := by
  have hh2308 : P.H.natDegree ≤ 2308 := hh.trans (by decide)
  obtain ⟨L⟩ := K1_13_4_1.proof Γ s P
  obtain ⟨f, ind, memb⟩ := Koala6971.TrimBank.firstLayer2308 w P L hh2308
  let i : Fin 1 := 0
  have src := memb i
  obtain ⟨G, hG, common⟩ := Koala6971.HeightFactors.select Koala6971.LayerPairs.cfg2308
    w Γ s P L (f i) (ind.ne_zero i) ⟨src.1.1, src.2⟩
    (Koala6971.TrimBank.secondLayer2308 w P L hh2308)
  exact ⟨K1_13_4.toGeneric (f i), K1_13_4.toGeneric G, common, fun γ hγ =>
    ⟨source_order_2276 hw P L src.1 hγ hh (by decide),
     filtered_order_2276 (by decide : 2276 ≤ 2308) hw P L hh (by decide) G hG hγ⟩⟩

theorem fat_of_family_2276 {cap u del Γ} (M : P1.ModelAt cap u del)
    (F : P1.FamilyAt 179691 M Γ) (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2276) :
    ∃ (book : Finset K) (E : Low6969Prices.FatEquations), book.card ≤ 59600 ∧
      ∀ γ ∈ Γ, γ ∉ book → Holds2276 E (extend (F.scalar γ)) := by
  obtain ⟨pole, hpole⟩ := ModelExactPole6966.exists_pole M F lo (hi.trans (by decide))
  have hdeg : pole.H.natDegree ≤ 2276 := by rw [hpole]; omega
  have hhits : ∀ γ ∈ Γ, ∃ T : Finset I, 179691 ≤ T.card ∧
      ∀ i ∈ T, (F.scalar γ).eval (node i) = M.word i :=
    fun γ hγ => ⟨(F.mark γ hγ).bad.support, (F.mark γ hγ).bad.agreement, (F.mark γ hγ).scalar_hits⟩
  obtain ⟨book, E, hcard, hcover⟩ :=
    Koala6971.LayerFamilies.from_pair pole (by decide : 0 < 3 * 2276)
      (at2276_2276 pole hhits hdeg) resultant_order_2276
  exact ⟨book, E, hcard, fun γ hγ hnb => hcover γ hγ hnb⟩

end
end Layer2308Contact2276

/-! ### HighCurve2276, IsolatedFat2276, `buy_divisors_2276`, `residual_strata_2276`, `isolated_bound_2276` -/

section FatStrata2276
noncomputable section

open Polynomial K1_13 MvPolynomial UniqueFactorizationMonoid
open K1_13_4 (Lower inclX inclConst GenericX lowerIndex LowerOrder trajectory translate)
open K1_13_7 (LowerCaps ProperLowerPair LowerPoint pointIdeal pairIdeal tripleIdeal localColength)
open K1_13_7_3 (inclX_injective support_toGeneric clear_denominators eval_toGeneric order_toGeneric
  order_cancel order_clear caps_of_support ne_of_support caps_mul proper_clear)
open K1_13_7_3_2 (Exponent iterPartial source_support translate_iter exact_iter_not_dvd exists_separant)
open Low6969Prices (commonBox resultantBox)

def HighCurve2276 (P Q : Row 3) (y : LowerPoint) : Prop :=
  ∃ q : PrimeSpectrum K1_13_7.Lower,
    q.asIdeal ∈ (pairIdeal P Q).minimalPrimes ∧ q.asIdeal.height = 2 ∧
      q.asIdeal ≤ pointIdeal y ∧
      (curveLength2276 : ℕ∞) ≤ localColength q (pairIdeal P Q) ∧
      localColength q (pairIdeal P Q) < ⊤

def IsolatedFat2276 (P Q R : Row 3) (y : LowerPoint) : Prop :=
  ∃ q : PrimeSpectrum K1_13_7.Lower,
    q.asIdeal = pointIdeal y ∧ q.asIdeal ∈ (tripleIdeal P Q R).minimalPrimes ∧
      (pointLength2276 : ℕ∞) ≤ localColength q (tripleIdeal P Q R) ∧
      localColength q (tripleIdeal P Q R) < ⊤

private theorem exact_exponent_2276 {P f : Lower} (hf : Prime f)
    (hlow : K1_13_7_3.LowPowers P divisorOrder2276) :
    ∃ a < divisorOrder2276, f ^ a ∣ P ∧ ¬ f ^ (a + 1) ∣ P := by
  classical
  have hex : ∃ n : ℕ, ¬ f ^ n ∣ P := ⟨divisorOrder2276, hlow f hf⟩
  have hpos : 0 < Nat.find hex := by
    by_contra! h
    have hz : Nat.find hex = 0 := by omega
    exact Nat.find_spec hex (by simp [hz])
  have hle := Nat.find_min' hex (hlow f hf)
  let a := Nat.find hex - 1
  have ha : a + 1 = Nat.find hex := Nat.sub_add_cancel hpos
  refine ⟨a, by omega, not_not.mp (Nat.find_min hex (by omega : a < Nat.find hex)), ?_⟩
  rw [ha]
  exact Nat.find_spec hex

private theorem index_weight_2276 (m : K1_13_7_3_2.Exponent) :
    Finsupp.weight (R := ℕ) (Fin.val : Fin 3 → ℕ) m = m.sum (fun i e => i.val * e) := by
  simp only [Finsupp.weight_apply, smul_eq_mul, Nat.mul_comm]

private def admissible2276 (P : Lower) : Submodule GenericX Lower where
  carrier := {Q |
    (∀ m ∈ Q.support, m.degree ≤ resultantBox.b ∧
      Finsupp.weight (R := ℕ) (Fin.val : Fin 3 → ℕ) m ≤ resultantBox.j) ∧
    ∀ y, LowerOrder P y fatOrder2276 → LowerOrder Q y residualOrder2276}
  zero_mem' := by simp [LowerOrder]
  add_mem' := by
    intro Q R hQ hR
    change (_ ∧ _) at hQ hR ⊢
    refine ⟨fun m hm => ?_, fun y hy m hm => ?_⟩
    · exact (Finset.mem_union.mp (support_add hm)).elim (hQ.1 m) (hR.1 m)
    · rw [map_add] at hm
      exact (Finset.mem_union.mp (support_add hm)).elim (hQ.2 y hy m) (hR.2 y hy m)
  smul_mem' := by
    intro c Q hQ
    change (_ ∧ _) at hQ ⊢
    rw [Algebra.smul_def]
    change (_ ∧ ∀ y, LowerOrder P y fatOrder2276 → LowerOrder (MvPolynomial.C c * Q) y residualOrder2276)
    refine ⟨fun m hm => hQ.1 m (support_C_mul_le Q c hm), fun y hy m hm => ?_⟩
    rw [map_mul, show translate y (MvPolynomial.C c) = MvPolynomial.C c by simp [K1_13_4.translate]] at hm
    exact hQ.2 y hy m (support_C_mul_le (translate y Q) c hm)

private theorem iter_mem_admissible_2276 {P : Lower} (hb : P.totalDegree ≤ resultantBox.b)
    (hj : lowerIndex P ≤ resultantBox.j) (i : Fin 3) {a : ℕ} (ha : a < divisorOrder2276) :
    iterPartial i a P ∈ admissible2276 P := by
  refine ⟨fun m hm => ?_, fun y hy m hm => ?_⟩
  · have hs := source_support i a P hm
    have htotal := (le_totalDegree hs).trans hb
    change (m + Finsupp.single i a).degree ≤ _ at htotal
    rw [map_add, Finsupp.degree_single] at htotal
    have hindex := (Finset.le_sup (f := fun x : K1_13_7_3_2.Exponent => x.sum (fun j e => j.val * e)) hs).trans hj
    rw [← index_weight_2276, map_add] at hindex
    exact ⟨(Nat.le_add_right _ _).trans htotal, (Nat.le_add_right _ _).trans hindex⟩
  · rw [translate_iter] at hm
    have hord := hy _ (source_support i a (translate y P) hm)
    change fatOrder2276 ≤ (m + Finsupp.single i a).degree at hord
    change residualOrder2276 ≤ m.degree
    rw [map_add, Finsupp.degree_single] at hord
    change a < 22500 at ha
    change 24972 ≤ m.degree + a at hord
    change 2473 ≤ m.degree
    omega

private theorem proper_partial_2276 (P : Lower) (hP : P ≠ 0)
    (hb : P.totalDegree ≤ resultantBox.b) (hj : lowerIndex P ≤ resultantBox.j)
    (hlow : K1_13_7_3.LowPowers P divisorOrder2276) :
    ∃ Q : Lower, Q ≠ 0 ∧ Q.totalDegree ≤ resultantBox.b ∧
      lowerIndex Q ≤ resultantBox.j ∧ IsRelPrime P Q ∧
      ∀ y, LowerOrder P y fatOrder2276 → LowerOrder Q y residualOrder2276 := by
  classical
  let partials : Set Lower := {Q | ∃ (i : Fin 3) (a : ℕ), a < divisorOrder2276 ∧ Q = iterPartial i a P}
  let N := Submodule.span GenericX partials
  have hN : N ≤ admissible2276 P := Submodule.span_le.mpr (by
    rintro _ ⟨i, a, ha, rfl⟩
    exact iter_mem_admissible_2276 hb hj i ha)
  have hPN : P ∈ N := Submodule.subset_span ⟨0, 0, by decide, rfl⟩
  let _ : StrongNormalizationMonoid Lower := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : Infinite GenericX := Infinite.of_injective inclConst inclConst.injective
  let factors := (normalizedFactors P).toFinset
  let forbidden : Option ↥factors → Submodule GenericX N
    | none => ⊥
    | some f => ((Ideal.span {f.val}).restrictScalars GenericX).comap N.subtype
  have hproper (k : Option ↥factors) : forbidden k ≠ ⊤ := by
    cases k with
    | none =>
      intro he
      have hm : (⟨P, hPN⟩ : N) ∈ forbidden none := he ▸ Submodule.mem_top
      exact hP (congrArg Subtype.val ((Submodule.mem_bot GenericX).mp hm))
    | some f =>
      have hm : f.val ∈ normalizedFactors P := Multiset.mem_toFinset.mp f.property
      have hf := prime_of_normalized_factor f.val hm
      have hfp := dvd_of_mem_normalizedFactors hm
      obtain ⟨i, hi⟩ := exists_separant hf
        (((totalDegree_le_of_dvd_of_isDomain hfp hP).trans hb).trans_lt (by decide))
      obtain ⟨a, ha, hdiv, hnext⟩ := exact_exponent_2276 hf hlow
      obtain ⟨U, hU⟩ := hdiv
      have hnd : ¬ f.val ∣ U := by
        rintro ⟨V, hv⟩
        exact hnext ⟨V, by rw [hU, hv, pow_succ, mul_assoc]⟩
      have hc : ¬ f.val ∣ iterPartial i a P := by
        rw [hU]
        exact exact_iter_not_dvd i hf hi a (ha.trans (by decide)) hnd
      let G : N := ⟨iterPartial i a P, Submodule.subset_span ⟨i, a, ha, rfl⟩⟩
      intro he
      have hg : G ∈ forbidden (some f) := he ▸ Submodule.mem_top
      exact hc (Ideal.mem_span_singleton.mp hg)
  obtain ⟨Q, hQ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (ι := Option ↥factors) (K := GenericX) (M := N) forbidden hproper
  have hgood := hN Q.property
  refine ⟨Q.val, ?_, ?_, ?_, ?_, hgood.2⟩
  · exact fun hz => hQ none ((Submodule.mem_bot GenericX).mpr (Subtype.ext hz))
  · exact Finset.sup_le (fun m hm => (hgood.1 m hm).1)
  · exact Finset.sup_le (fun m hm => (index_weight_2276 m) ▸ (hgood.1 m hm).2)
  · apply (isRelPrime_iff_no_prime_factors hP).mpr
    intro d hdP hdQ hd
    obtain ⟨f, hf, hassoc⟩ := exists_mem_normalizedFactors_of_dvd hP hd.irreducible hdP
    exact hQ (some ⟨f, Multiset.mem_toFinset.mpr hf⟩)
      (Ideal.mem_span_singleton.mpr (hassoc.dvd_iff_dvd_left.mp hdQ))

theorem buy_divisors_2276 (E : Low6969Prices.FatEquations) : ∃ D P Q : Row 3,
    D ≠ 0 ∧ LowerCaps D divisorBox2276.b divisorBox2276.j ∧
    LowerCaps P resultantBox.b resultantBox.j ∧ LowerCaps Q resultantBox.b resultantBox.j ∧
    ProperLowerPair P Q ∧ ∀ S : Polynomial Geom, Holds2276 E S →
      atJet D S = 0 ∨ (OrderAt P S fatOrder2276 ∧ OrderAt Q S residualOrder2276) := by
  let R := MvPolynomial.map inclX E.residual
  have hsR : E.residual.support = R.support := (support_toGeneric _).symm
  have hnR : R ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ inclX_injective)).mpr E.residual_ne
  have hbR : R.totalDegree ≤ resultantBox.b := by
    simpa only [MvPolynomial.totalDegree, hsR] using E.residual_total
  have hjR : lowerIndex R ≤ resultantBox.j := by
    simpa only [lowerIndex, indexDegree, hsR] using E.residual_index
  obtain ⟨H, A, P, hnH, hnP, heq, hdiv, hbH, hjH, hbP, hjP, hlow⟩ :=
    K1_13_7_3_1.proof R hnR resultantBox.b resultantBox.j divisorOrder2276 (by decide) hbR hjR
  obtain ⟨Q, hnQ, hbQ, hjQ, hrel, horderQ⟩ := proper_partial_2276 P hnP hbP hjP hlow
  obtain ⟨dH, H', _, hsH, hmH⟩ := clear_denominators H
  obtain ⟨dP, P', hdP, hsP, hmP⟩ := clear_denominators P
  obtain ⟨dQ, Q', hdQ, hsQ, hmQ⟩ := clear_denominators Q
  have hnH' := ne_of_support hsH hnH
  have hcH : LowerCaps H' (resultantBox.b / divisorOrder2276) (resultantBox.j / divisorOrder2276) :=
    caps_of_support hsH hbH hjH
  have hcap : LowerCaps (E.common * H') divisorBox2276.b divisorBox2276.j :=
    caps_mul E.common_ne hnH' ⟨E.common_total, E.common_index⟩ hcH
  refine ⟨E.common * H', P', Q', mul_ne_zero E.common_ne hnH', hcap,
    caps_of_support hsP hbP hjP, caps_of_support hsQ hbQ hjQ,
    ⟨ne_of_support hsP hnP, ne_of_support hsQ hnQ, proper_clear hnP hnQ hrel hdP hdQ hmP hmQ⟩, ?_⟩
  intro S hS
  by_cases hd : atJet (E.common * H') S = 0
  · exact Or.inl hd
  right
  have hc : atJet E.common S ≠ 0 := fun h => hd (by
    simp [atJet, show MvPolynomial.eval (jet S) E.common = 0 from h])
  have hHval : MvPolynomial.eval (trajectory S) H ≠ 0 := by
    intro hz
    have hh := eval_toGeneric H' S
    rw [hmH, map_mul, hz, mul_zero] at hh
    have hz' : atJet H' S = 0 := inclX_injective (hh.symm.trans (map_zero _).symm)
    exact hd (by simp [atJet, show MvPolynomial.eval (jet S) H' = 0 from hz'])
  have hAval : MvPolynomial.eval (trajectory S) A ≠ 0 := by
    have hh := map_dvd (MvPolynomial.eval (trajectory S)) hdiv
    rw [map_pow] at hh
    intro hz
    exact pow_ne_zero _ hHval (zero_dvd_iff.mp (hz ▸ hh))
  have hRord : LowerOrder R (trajectory S) fatOrder2276 :=
    (order_toGeneric E.residual S _).mpr (hS.resolve_left hc)
  rw [heq] at hRord
  have hPord := order_cancel hAval hRord
  exact ⟨order_clear hdP hmP S hPord, order_clear hdQ hmQ S (horderQ _ hPord)⟩

section ResidualStrata2276
open K1_13_7_4 (hassePartial multiOrder hasse_caps hasse_order support_mul_C_subset
  pair_height VanishesTo exists_avoiding pointPrime point_order triple_le_iff
  vanishes_at_prime pair_le_iff localColength_lt_top height_le_three)
open K1_13_7 (genericRow lowerPoint)
open K1_13_7_4 (shiftHom support_mul_C_subset)
open scoped BigOperators

private def thirdCuts2276 (P Q : Row 3) : Submodule Geom (Row 3) where
  carrier := {R | LowerCaps R resultantBox.b resultantBox.j ∧
    ∀ S : Polynomial Geom, OrderAt P S 24972 → OrderAt Q S 2473 → OrderAt R S 170}
  zero_mem' := by
    constructor
    · simp [LowerCaps, indexDegree]
    · intro S _ _
      change ∀ m ∈ (shiftHom S 0).support, _
      simp
  add_mem' := by
    intro R T hR hT
    change LowerCaps R _ _ ∧ _ at hR
    change LowerCaps T _ _ ∧ _ at hT
    obtain ⟨⟨hRb, hRj⟩, hr⟩ := hR
    obtain ⟨⟨hTb, hTj⟩, ht⟩ := hT
    change LowerCaps (R + T) _ _ ∧ _
    refine ⟨⟨(MvPolynomial.totalDegree_add R T).trans (max_le hRb hTb), ?_⟩, ?_⟩
    · apply Finset.sup_le
      intro m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
      · exact (Finset.le_sup hm).trans hRj
      · exact (Finset.le_sup hm).trans hTj
    · intro S hp hq m hm
      change m ∈ (shiftHom S (R + T)).support at hm
      rw [map_add] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
      · exact hr S hp hq m hm
      · exact ht S hp hq m hm
  smul_mem' := by
    intro a R hR
    change LowerCaps R _ _ ∧ _ at hR
    obtain ⟨⟨hRb, hRj⟩, hr⟩ := hR
    change LowerCaps (a • R) _ _ ∧ _
    have hs : a • R = MvPolynomial.C (Polynomial.C a) * R := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_eq Geom (Polynomial Geom) (Row 3)]
      rfl
    rw [hs]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (Finset.sup_mono (support_mul_C_subset R (Polynomial.C a))).trans hRb
    · exact (Finset.sup_mono (support_mul_C_subset R (Polynomial.C a))).trans hRj
    · intro S hp hq m hm
      change m ∈ (shiftHom S (MvPolynomial.C (Polynomial.C a) * R)).support at hm
      rw [map_mul, shiftHom, MvPolynomial.eval₂Hom_C] at hm
      exact hr S hp hq m (support_mul_C_subset _ _ hm)

private theorem local_length_2276 : K1_13_7_4.c2 :=
  K1_13_7_4_2.of_children K1_13_7_4_2_1.proof K1_13_7_4_2_2.proof

private theorem avoid_low_2276 {P Q : Row 3}
    (hpq : ProperLowerPair P Q) (hp : LowerCaps P resultantBox.b resultantBox.j)
    (hq : LowerCaps Q resultantBox.b resultantBox.j) :
    ∃ R ∈ thirdCuts2276 P Q, ∀ (q : PrimeSpectrum K1_13_7.Lower),
      q.asIdeal ∈ (pairIdeal P Q).minimalPrimes →
      localColength q (pairIdeal P Q) < (curveLength2276 : ℕ∞) → genericRow R ∉ q.asIdeal := by
  classical
  let partials (F : Row 3) (d : ℕ) : Set (Row 3) :=
    {D | ∃ a, multiOrder a < d ∧ D = hassePartial a F}
  let V := Submodule.span Geom (partials P 24803 ∪ partials Q 2304)
  have hadm : V ≤ thirdCuts2276 P Q := by
    apply Submodule.span_le.mpr
    rintro D (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · refine ⟨hasse_caps a hp, ?_⟩
      intro S hPS _ m hm
      exact (by omega : 170 ≤ 24972 - multiOrder a).trans (hasse_order P S a _ hPS m hm)
    · refine ⟨hasse_caps a hq, ?_⟩
      intro S _ hQS m hm
      exact (by omega : 170 ≤ 2473 - multiOrder a).trans (hasse_order Q S a _ hQS m hm)
  let bad := {p : Ideal K1_13_7.Lower | p ∈ (pairIdeal P Q).minimalPrimes ∧
    ∃ q : PrimeSpectrum K1_13_7.Lower, q.asIdeal = p ∧
      localColength q (pairIdeal P Q) < (curveLength2276 : ℕ∞)}
  have hf : bad.Finite :=
    (pairIdeal P Q).finite_minimalPrimes_of_isNoetherianRing.subset fun _ h => h.1
  have hw : ∀ p ∈ bad, ∃ R ∈ V, genericRow R ∉ p := by
    intro p hp'
    obtain ⟨hmin, q, rfl, hsmall⟩ := hp'
    have hheight : q.asIdeal.height = 2 := pair_height hpq hmin
    by_contra! h
    have hP : VanishesTo q (genericRow P) 24803 :=
      K1_13_7_4_1.proof q P 24803 hheight fun a ha => h _ (Submodule.subset_span (Or.inl ⟨a, ha, rfl⟩))
    have hQ : VanishesTo q (genericRow Q) 2304 :=
      K1_13_7_4_1.proof q Q 2304 hheight fun a ha => h _ (Submodule.subset_span (Or.inr ⟨a, ha, rfl⟩))
    have hrange : Ideal.span (Set.range ![genericRow P, genericRow Q]) = pairIdeal P Q := by
      simp only [pairIdeal, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union]
    have hlarge := local_length_2276 2 (Or.inl rfl) q ![genericRow P, genericRow Q] ![24803, 2304]
      hheight (hrange ▸ hmin)
      (by simp [Fin.forall_fin_two]) (by simpa [Fin.forall_fin_two] using And.intro hP hQ)
    have hnum : (∏ i : Fin 2, (![24803, 2304] : Fin 2 → ℕ) i) = curveLength2276 := by
      rw [Fin.prod_univ_two]
      decide
    rw [hnum, hrange] at hlarge
    exact (not_le_of_gt hsmall) hlarge
  obtain ⟨R, hR, havoid⟩ := exists_avoiding V bad hf hw
  exact ⟨R, hadm hR, fun q hmin hlow => havoid q.asIdeal ⟨hmin, q, rfl, hlow⟩⟩

theorem residual_strata_2276 (P Q : Row 3) (hpq : ProperLowerPair P Q)
    (hP : LowerCaps P resultantBox.b resultantBox.j)
    (hQ : LowerCaps Q resultantBox.b resultantBox.j) :
    ∃ R : Row 3, LowerCaps R resultantBox.b resultantBox.j ∧
      ∀ S : Polynomial Geom, OrderAt P S fatOrder2276 → OrderAt Q S residualOrder2276 →
        HighCurve2276 P Q (lowerPoint S) ∨ IsolatedFat2276 P Q R (lowerPoint S) := by
  obtain ⟨R, hR, havoid⟩ := avoid_low_2276 hpq hP hQ
  refine ⟨R, hR.1, ?_⟩
  intro S hPS hQS
  by_cases hhigh : HighCurve2276 P Q (lowerPoint S)
  · exact Or.inl hhigh
  right
  let q := pointPrime (lowerPoint S)
  have hRub := hR.2 S hPS hQS
  change OrderAt P S 24972 at hPS
  change OrderAt Q S 2473 at hQS
  have hp : VanishesTo q (genericRow P) 24972 := point_order hPS
  have hq : VanishesTo q (genericRow Q) 2473 := point_order hQS
  have hr : VanishesTo q (genericRow R) 170 := point_order hRub
  have hle : tripleIdeal P Q R ≤ q.asIdeal := triple_le_iff.mpr
    ⟨vanishes_at_prime (by decide) hp, vanishes_at_prime (by decide) hq,
      vanishes_at_prime (by decide) hr⟩
  have height_three_of_le (p : PrimeSpectrum K1_13_7.Lower)
      (hpI : tripleIdeal P Q R ≤ p.asIdeal) (hpq' : p.asIdeal ≤ q.asIdeal) :
      p.asIdeal.height = 3 := by
    obtain ⟨I, hI, hIp⟩ := Ideal.exists_minimalPrimes_le
      (pair_le_iff.mpr ⟨(triple_le_iff.mp hpI).1, (triple_le_iff.mp hpI).2.1⟩)
    let t : PrimeSpectrum K1_13_7.Lower := ⟨I, hI.isPrime⟩
    have : I.IsPrime := hI.isPrime
    have ht : t.asIdeal.height = 2 := pair_height hpq hI
    have hlow : localColength t (pairIdeal P Q) < (curveLength2276 : ℕ∞) := by
      apply lt_of_not_ge
      intro h
      exact hhigh ⟨t, hI, ht, hIp.trans hpq', h, localColength_lt_top hI⟩
    have hlt : t.asIdeal < p.asIdeal := by
      apply lt_of_le_of_ne hIp
      intro heq
      apply havoid t hI hlow
      change genericRow R ∈ I
      rw [heq]
      exact (triple_le_iff.mp hpI).2.2
    have hh := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [ht] at hh
    exact le_antisymm (height_le_three p) hh
  have hheight := height_three_of_le q hle le_rfl
  have hmin : q.asIdeal ∈ (tripleIdeal P Q R).minimalPrimes := by
    refine ⟨⟨q.isPrime, hle⟩, ?_⟩
    intro I hI hIq
    let p : PrimeSpectrum K1_13_7.Lower := ⟨I, hI.1⟩
    have : I.IsPrime := hI.1
    have hph := height_three_of_le p hI.2 hIq
    have heq : I = q.asIdeal := Ideal.eq_of_le_of_height_le I hIq (by
      change q.asIdeal.height ≤ p.asIdeal.height
      rw [hheight, hph])
    exact heq.ge
  refine ⟨q, rfl, hmin, ?_, localColength_lt_top hmin⟩
  have hrange : Ideal.span (Set.range ![genericRow P, genericRow Q, genericRow R]) =
      tripleIdeal P Q R := by
    simp only [tripleIdeal, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  have hlen := local_length_2276 3 (Or.inr rfl) q ![genericRow P, genericRow Q, genericRow R]
    ![24972, 2473, 170] hheight (hrange ▸ hmin) (by simp [Fin.forall_fin_succ])
    (by simpa [Fin.forall_fin_succ] using And.intro hp (And.intro hq hr))
  rw [hrange] at hlen
  have hnum : (∏ i : Fin 3, (![24972, 2473, 170] : Fin 3 → ℕ) i) = pointLength2276 := by
    rw [Fin.prod_univ_three]
    decide
  rwa [hnum] at hlen
end ResidualStrata2276

section IsolatedBound2276
open K1_13_7 (genericRow)
open K1_13_7_6 (chartDegree chartDegree_eq_one cutIdeal cutCost)
open MvPolynomial (affineDegree_nonneg)

private theorem isolated_fee_2276 {n w a b : ℕ} (hw : 0 < w) (hab : a ≤ b)
    (h : (n : ℚ) * w ≤ 6 * (a : ℚ) ^ 2 * ((b : ℚ) - a)) :
    n ≤ ceilDiv (3 * (2 * a) ^ 2 * (2 * b - 2 * a)) (4 * w) := by
  have hcost : n * w ≤ 6 * a ^ 2 * (b - a) := by
    apply (Nat.cast_le (α := ℚ)).mp
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hab] using h
  have hvol : 4 * (6 * a ^ 2 * (b - a)) = 3 * (2 * a) ^ 2 * (2 * b - 2 * a) := by
    rw [← Nat.mul_sub_left_distrib]
    ring
  have hm := Nat.mul_le_mul_left 4 hcost
  rw [hvol] at hm
  unfold ceilDiv
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hw)).mpr
  rw [show n * (4 * w) = 4 * (n * w) from by ac_rfl]
  exact hm.trans (by omega)

theorem isolated_bound_2276_tight (P Q R : Row 3)
    (hP : LowerCaps P resultantBox.b resultantBox.j)
    (hQ : LowerCaps Q resultantBox.b resultantBox.j)
    (hR : LowerCaps R resultantBox.b resultantBox.j)
    (points : Finset LowerPoint) (hpoints : ∀ y ∈ points, IsolatedFat2276 P Q R y) :
    points.card ≤ isolatedPrice2276Tight := by
  classical
  unfold isolatedPrice2276Tight
  change points.card ≤ ceilDiv (3 * (2 * Low2307FatChart.halfIndexCap) ^ 2 *
    (2 * Low2307FatChart.totalCap - 2 * Low2307FatChart.halfIndexCap)) (4 * pointLength2276)
  let f := genericRow P
  let g := genericRow Q
  let h := genericRow R
  let D := chartDegree Low2307FatChart.chartMap
  have hcuts : ∀ t : K1_13_7.Lower, t ∈ ({f, g, h} : Set K1_13_7.Lower) →
      ∃ L : MvPolynomial Low2307FatChart.chartExponents K1_13_7.GeometricX,
        Low2307FatChart.chartMap L = t ∧ L.totalDegree ≤ 1 := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact Low2307FatChart.chart_lift P hP
    · exact Low2307FatChart.chart_lift Q hQ
    · exact Low2307FatChart.chart_lift R hR
  have hpay : ∀ t : K1_13_7.Lower, t ∈ ({f, g, h} : Set K1_13_7.Lower) →
      ∀ p : PrimeSpectrum K1_13_7.Lower, t ∉ p.asIdeal →
        ∀ qs : Finset (PrimeSpectrum K1_13_7.Lower),
          (∀ q ∈ qs, q.asIdeal ∈ (cutIdeal p t).minimalPrimes) →
          (∀ q ∈ qs, localColength q (cutIdeal p t) < ⊤) →
          cutCost D p t qs ≤ D p := by
    intro t ht p hp qs hmin hfin
    obtain ⟨L, rfl, hL⟩ := hcuts t ht
    exact K1_13_7_6_1.proof Low2307FatChart.chartMap Low2307FatChart.chartMap_surjective p L hL hp qs hmin hfin
  have hpoints_cost := (K1_13_7_6_2.of_children K1_13_7_6_2_1.proof
    K1_13_7_6_2_2.proof) f g h D
    (fun q => affineDegree_nonneg (q.asIdeal.comap Low2307FatChart.chartMap))
    (fun y q hy => (chartDegree_eq_one Low2307FatChart.chartMap Low2307FatChart.chartMap_surjective y q hy).ge)
    hpay points pointLength2276 hpoints
  exact isolated_fee_2276 (by decide : 0 < pointLength2276)
    (by decide : Low2307FatChart.halfIndexCap ≤ Low2307FatChart.totalCap)
    (hpoints_cost.trans Low2307FatChart.chartDegree_bound)

theorem isolatedPrice2276Tight_add_book :
    isolatedPrice2276Tight + 59600 ≤ isolatedPrice2276 := by
  decide

theorem isolated_bound_2276 (P Q R : Row 3)
    (hP : LowerCaps P resultantBox.b resultantBox.j)
    (hQ : LowerCaps Q resultantBox.b resultantBox.j)
    (hR : LowerCaps R resultantBox.b resultantBox.j)
    (points : Finset LowerPoint) (hpoints : ∀ y ∈ points, IsolatedFat2276 P Q R y) :
    points.card + 59600 ≤ isolatedPrice2276 :=
  (Nat.add_le_add_right (isolated_bound_2276_tight P Q R hP hQ hR points hpoints) 59600).trans
    isolatedPrice2276Tight_add_book
end IsolatedBound2276

end
end FatStrata2276

/-! ### Singular, Divisor, and High-Curve Bounds for `Messages2276` and `SmallFactor2276` -/

noncomputable section

open Polynomial Finset
open P3 (K I node)
open K1_13 (Geom Row Shape InBox shape atJet OrderAt extend embed OnFactor
  FatEligible chart ceilDiv mixed32)
open K1_13_7_1 (Chamber)
open K1_13_6 (GeoJets toGeneric separant Invariant markIdeal Pieces)
open K1_13_7 (LowerCaps ProperLowerPair RegularAt lowerPoint lowerPoint_injective)
open K1_13_7_2 (ProperMark ThreefoldSections ThreefoldPieces lowerFlow lifted_at_mark liftLower
  LiftedSurface)
open Low6969Prices (resultantBox physicalDegree taylorLength)
open Low6969FatCount (divisorChart fatChart)
open Koala6974.Left2276Base (Messages2276 SmallFactor2276 anchorCutoff2276 gap2276 err2276
  section_capacity_2276 pieces_curve_capacity_2276 pieces_surface_capacity_2276 le_ceilDiv_of_mul_le)
open scoped BigOperators Polynomial

/-! ### Singular stratum (`c1`) for `Messages2276` -/

section Singular2276
open K1_13_1 (topView topView_degree)
open K1_13_7_1 (topAt eval_topAt topAt_coeff topView_separant factorial_cast_ne_zero
  shape_chamber exists_chart TaylorChart GeoFits toGeneric_fits toGeneric_injective
  proper_generic evalGeneric_toGeneric SliceBound derivative_degree derivative_in_box)
open P0_9_7_1 (sparse_bound surface_sections derivativeBox derivative_box)

private theorem regular_derivative_2276 (f : Row 4) (S : Polynomial Geom)
    (htop : (shape f).t < K1.p) (hon : OnFactor f S) (hs : atJet (separant f) S = 0) :
    ∃ j, 0 < j ∧ j < (shape f).t ∧
      atJet ((separant^[j]) f) S = 0 ∧ atJet (separant ((separant^[j]) f)) S ≠ 0 := by
  classical
  let t := (shape f).t
  let P := topAt S f
  have hdeg : P.natDegree ≤ t := Polynomial.natDegree_map_le.trans_eq (topView_degree f)
  have hnz : (derivative^[t] P).coeff 0 ≠ 0 := by
    rw [coeff_iterate_derivative, Nat.zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    change (t.factorial : Polynomial Geom) * P.coeff t ≠ 0
    rw [← map_natCast (Polynomial.C : Geom →+* Polynomial Geom)]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (factorial_cast_ne_zero htop))
      (by simpa only [P, t, topAt_coeff] using hon.2)
  have hc : derivative^[t] P = Polynomial.C ((derivative^[t] P).coeff 0) :=
    eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative _ _).trans
      (by omega : P.natDegree - t ≤ 0))
  have he (k : ℕ) : atJet ((separant^[k]) f) S =
      (derivative^[k] P).eval (K1_13.jet S (3 : Fin 4)) := by
    rw [← eval_topAt]
    congr 1
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      change (topView (separant ((separant^[k]) f))).map (MvPolynomial.eval (K1_13.jet S)) = _
      rw [topView_separant, ← derivative_map]
      exact congrArg derivative ih
  have ht_nonzero : atJet ((separant^[t]) f) S ≠ 0 := by
    rw [he, hc, Polynomial.eval_C]
    exact hnz
  have hex : ∃ k, atJet ((separant^[k]) f) S ≠ 0 := ⟨t, ht_nonzero⟩
  let k := Nat.find hex
  have hk : atJet ((separant^[k]) f) S ≠ 0 := Nat.find_spec hex
  have hkt : k ≤ t := Nat.find_min' hex ht_nonzero
  have hk0 : k ≠ 0 := by
    intro h
    apply hk
    simpa only [h, Function.iterate_zero_apply] using hon.1
  have hk1 : k ≠ 1 := by
    intro h
    apply hk
    simpa only [h, Function.iterate_one] using hs
  have hprev : k - 1 + 1 = k := by omega
  refine ⟨k - 1, by omega, by omega, ?_, ?_⟩
  · exact not_ne_iff.mp (Nat.find_min hex (by omega : k - 1 < k))
  · have he' : (separant^[k]) f = separant ((separant^[k - 1]) f) := by
      conv_lhs => rw [← hprev]
      rw [Function.iterate_succ_apply']
    simpa only [he'] using hk

private theorem chart_le_2276 (p : Shape) (hp : Chamber p) (ht : 1 < p.t) (hb : p.b ≤ 60) :
    InBox (chart (K1_13.taylorLength + 4) (derivativeBox p))
      (chart (taylorLength + 4) p) := by
  obtain ⟨hjb, htj⟩ := hp
  have hB : 1 + 267352 * (p.b - 1 - 1) ≤ 1 + 266766 * (p.b - 1) := by omega
  have hJ : 267352 * (p.j - 3 - 3) + 133676 + 3 ≤
      266766 * (p.j - 3) + 133383 + 3 := by omega
  have hT : 267352 * (p.t - 1 - 1) + 133676 + 1 ≤
      266766 * (p.t - 1) + 133383 + 1 := by omega
  exact ⟨max_le_max hB hJ, hJ, min_le_min hT (Nat.div_le_div_right hJ)⟩

private theorem exists_derivative_chart_2276 (f : Row 4) (he : FatEligible (shape f))
    (ht : 1 < (shape f).t) {j : ℕ} (hj : 0 < j) :
    let g := (separant^[j]) f
    ∃ C : TaylorChart, C.Fits (chart (taylorLength + 4) (shape f).chamber) ∧
      ∀ S : Polynomial Geom, atJet g S = 0 → RegularAt g S → C.Recovers S := by
  dsimp only
  let p := (shape f).chamber
  let q := derivativeBox p
  have hp : Chamber p := shape_chamber f
  have htp : 1 < p.t := ht
  have hpb : p.b ≤ 60 := max_le he.1 (he.2.trans (by decide))
  have hq : Chamber q := by
    obtain ⟨hjb, htj⟩ := hp
    change p.j - 3 ≤ p.b - 1 ∧ 3 * (p.t - 1) ≤ p.j - 3
    omega
  have htq : 0 < q.t := by
    change 0 < p.t - 1
    omega
  obtain ⟨C, hC, hrecover⟩ := exists_chart ((separant^[j]) f) q (derivative_box f hj) hq htq
  have hbox := chart_le_2276 p hp htp hpb
  have widen {P : GeoJets} (hP : GeoFits P (chart (K1_13.taylorLength + 4) q)) :
      GeoFits P (chart (taylorLength + 4) p) :=
    ⟨hP.1.trans hbox.1, hP.2.1.trans hbox.2.1, hP.2.2.trans hbox.2.2⟩
  exact ⟨C, ⟨widen hC.1, fun i => widen (hC.2 i)⟩, hrecover⟩

private theorem derivative_proper_2276 {f : Row 4} (hf : SmallFactor2276 f) (j : ℕ)
    (hj : 0 < j) (hg : (separant^[j]) f ≠ 0) : ¬ f ∣ (separant^[j]) f := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro hz
    exact hg (by rw [hq, hz, mul_zero])
  have hd := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.1.ne_zero hq0
  have h := derivative_degree f j
  have ht : 0 < f.degreeOf 3 := hf.2.1
  change ((separant^[j]) f).degreeOf 3 ≤ f.degreeOf 3 - j at h
  rw [hq, hd] at h
  omega

private theorem singular_one_piece_2276 {w Γ s} (hm : Messages2276 w Γ s) (f : Row 4)
    (hf : SmallFactor2276 f) (j : ℕ) (hj : 0 < j) (helig : FatEligible (shape f))
    (ht : 1 < (shape f).t)
    (hmarks : ∀ γ ∈ Γ, atJet f (extend (s γ)) = 0 ∧
      atJet ((separant^[j]) f) (extend (s γ)) = 0 ∧
      RegularAt ((separant^[j]) f) (extend (s γ))) :
    let p := (shape f).chamber
    let h := chart (taylorLength + 4) p
    Γ.card ≤ 4 * (mixed32 p p h h / 32) := by
  classical
  dsimp only
  by_cases hΓ : Γ.Nonempty
  · obtain ⟨γ, hγ⟩ := hΓ
    let g := (separant^[j]) f
    let p := (shape f).chamber
    let h := chart (taylorLength + 4) p
    let d := mixed32 p p h h / 32
    have hg0 : g ≠ 0 := by
      intro hz
      exact (hmarks γ hγ).2.2 (by simp [show (separant^[j]) f = 0 from hz, atJet])
    have hpf : InBox (shape f) p := ⟨le_max_left _ _, le_rfl, le_rfl⟩
    have hpg : InBox (shape g) p := by
      have hb := derivative_in_box f j
      exact ⟨hb.1.trans hpf.1, hb.2.1.trans hpf.2.1, hb.2.2.trans hpf.2.2⟩
    have hp := shape_chamber f
    obtain ⟨C, hC, hrecover⟩ := exists_derivative_chart_2276 f helig ht hj
    have hdegree : physicalDegree ≤ 133671 := by decide
    have hbound : SliceBound (toGeneric f) (toGeneric g) C d := by
      intro a b points hpts
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr (by
        rw [Nat.mul_comm]
        exact sparse_bound p h hp (K1_13_7_1.chart_chamber _ _) _ _ _ _
          (toGeneric_fits hpf) (toGeneric_fits hpg) (C.pullback_fits hC a)
          (C.pullback_fits hC b) points (fun y hy => (hpts y hy).1))
    obtain ⟨B, hcover, hsurfaces, hpos, hsum⟩ :=
      surface_sections (toGeneric f) (toGeneric g)
        (fun hz => hf.1.ne_zero (toGeneric_injective (hz.trans (map_zero _).symm)))
        (fun hz => hg0 (toGeneric_injective (hz.trans (map_zero _).symm)))
        (proper_generic f g hf.1 (derivative_proper_2276 hf j hj hg0))
        C d hbound Γ s hm.distinct (fun a ha => by
          obtain ⟨hf', hg', hr⟩ := hmarks a ha
          refine ⟨(hm.degree_le_70 ha).trans hdegree, ?_, ?_, hrecover _ hg' hr⟩
          · rw [evalGeneric_toGeneric, hf', map_zero]
          · rw [evalGeneric_toGeneric, hg', map_zero])
    exact (Finset.card_le_card hcover).trans
      ((pieces_surface_capacity_2276 B hm hsurfaces hpos).trans (Nat.mul_le_mul_left 4 hsum))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hΓ]

private theorem singular_bound_2276 {w Γ s} (hm : Messages2276 w Γ s) (f : Row 4)
    (hf : SmallFactor2276 f) (helig : FatEligible (shape f))
    (hmarks : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ ¬ RegularAt f (extend (s γ))) :
    Γ.card ≤ singularPrice2276 (shape f) := by
  classical
  let t := (shape f).t
  have hcover (γ : K) (hγ : γ ∈ Γ) :
      ∃ j, 0 < j ∧ j < t ∧
        atJet ((separant^[j]) f) (extend (s γ)) = 0 ∧
        RegularAt ((separant^[j]) f) (extend (s γ)) :=
    regular_derivative_2276 f _ (hf.2.2.1.2.2.trans_lt (by decide : 16 < K1.p))
      (hmarks γ hγ).1 (Classical.not_not.mp (hmarks γ hγ).2)
  by_cases ht : 1 < t
  · let p := (shape f).chamber
    let h := chart (taylorLength + 4) p
    let m := mixed32 p p h h
    let part (j : Fin t) := Γ.filter fun γ =>
      0 < j.val ∧ atJet ((separant^[j.val]) f) (extend (s γ)) = 0 ∧
        RegularAt ((separant^[j.val]) f) (extend (s γ))
    have hall : Γ ⊆ Finset.univ.biUnion part := by
      intro γ hγ
      obtain ⟨j, hj, hjt, hz, hr⟩ := hcover γ hγ
      exact Finset.mem_biUnion.mpr ⟨⟨j, hjt⟩, Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨hγ, hj, hz, hr⟩⟩
    have hpart (j : Fin t) : (part j).card ≤ 4 * (m / 32) := by
      by_cases hj : 0 < j.val
      · have hsub : part j ⊆ Γ := Finset.filter_subset _ _
        apply singular_one_piece_2276 (hm.mono hsub) f hf j.val hj helig ht
        intro γ hγ
        have hp := Finset.mem_filter.mp hγ
        exact ⟨(hmarks γ hp.1).1.1, hp.2.2⟩
      · simp [part, hj]
    have hprice : 4 * t * (m / 32) ≤ ceilDiv (4 * t * m) 32 := by
      unfold ceilDiv
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left (4 * t) (Nat.div_mul_le_self m 32)).trans (by omega)
    have hchart : fatChart (shape f) = h := by
      unfold fatChart
      exact ite_eq_right (by omega : t ≠ 1)
    unfold singularPrice2276 Low6969FatCount.singularPrice
    rw [ite_eq_left ht, hchart]
    change Γ.card ≤ ceilDiv (4 * t * m) 32 + t * (shape f).b ^ 2 + 1
    calc
      Γ.card ≤ (Finset.univ.biUnion part).card := Finset.card_le_card hall
      _ ≤ ∑ j : Fin t, (part j).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin t, 4 * (m / 32) := Finset.sum_le_sum fun j _ => hpart j
      _ = 4 * t * (m / 32) := by simp [Nat.mul_comm, Nat.mul_assoc]
      _ ≤ ceilDiv (4 * t * m) 32 := hprice
      _ ≤ _ := by omega
  · have hempty : Γ = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨γ, hγ⟩
      obtain ⟨j, hj, hjt, _, _⟩ := hcover γ hγ
      omega
    simp [hempty]

end Singular2276

/-! ### Divisor stratum (`c2`) for `divisorBox2276`, `SmallFactor2276`, and `Messages2276` -/

section Divisor2276_1
open MvPolynomial UniqueFactorizationMonoid
open K1_13_1 (indexDegree_eq)
open K1_13_6 K1_13_6_1 K1_13_7 K1_13_7_1 K1_13_7_2_1 K1_13_7_2_3
open K1_13_7_2 hiding FatTaylor
open P0_9_7_2 (local_generators)
open Low6969FatCount_2 (FatTaylor)
open Low6969FatCount_2_1 (chart_chamber_pos test_fits_cut valueSection value_fits
  chart_on_mark value_at_mark)
open scoped BigOperators

private structure ReducedCut2276 (f : Row 4) (D q : Row 3) : Prop where
  ne_zero : q ≠ 0
  divides : q ∣ D
  caps : LowerCaps q divisorBox2276.b divisorBox2276.j
  reduced : Squarefree (genericRow q)
  proper : IsRelPrime (toGeneric f) (toGeneric (liftLower q))
  roots : ∀ S : Polynomial Geom, atJet D S = 0 → atJet q S = 0
  flow_box : InBox (shape (lowerFlow q)) ⟨divisorBox2276.b, divisorBox2276.j + 1, 1⟩
  simple : ∀ surface, (h : LiftedSurface f q surface) → surface.height = 2 ∧
    cycleLength (intersectionIdeal f (liftLower q)) surface h.minimal.isPrime = 1
  invariant : ∀ surface, LiftedSurface f q surface → toGeneric (lowerFlow q) ∈ surface → Invariant f surface

private theorem proper_lift_2276 {f : Row 4} (hf : SmallFactor2276 f) {q : Row 3} (hq : q ≠ 0) :
    IsRelPrime (toGeneric f) (toGeneric (liftLower q)) := by
  apply (isRelPrime_iff_no_prime_factors (fun hz => hf.1.ne_zero
    (geometric_injective 4 (by simpa [toGeneric] using hz)))).mpr
  intro r hrf hrq hr
  obtain ⟨a, ha, he⟩ := comap_span_prime hr hf.1.ne_zero hrf
  have had {x : Row 4} (h : r ∣ toGeneric x) : a ∣ x := by
    apply Ideal.mem_span_singleton.mp
    rw [← he]
    exact Ideal.mem_span_singleton.mpr h
  have haf : a ∣ f := had hrf
  have hfa : f ∣ a := (ha.irreducible.associated_of_dvd hf.1 haf).dvd'
  obtain ⟨R, hR⟩ := hfa.trans (had hrq)
  have hRn : R ≠ 0 := fun hz => liftLower_ne_zero hq (by simp [hR, hz])
  have hdeg := degreeOf_liftLower q
  rw [hR, ← weightedTotalDegree_piSingle, weightedTotalDegree_mul _ _ _ hf.1.ne_zero hRn,
    weightedTotalDegree_piSingle, weightedTotalDegree_piSingle] at hdeg
  have := hf.2.1
  change 0 < f.degreeOf 3 at this
  omega

private theorem reduced_divisor_2276 {b j : ℕ} (D : Row 3) (hD : D ≠ 0) (hcap : LowerCaps D b j) :
    ∃ q : Row 3, q ≠ 0 ∧ q ∣ D ∧ LowerCaps q b j ∧ Squarefree q ∧
      (∀ S : Polynomial Geom, atJet D S = 0 → atJet q S = 0) := by
  let _ : StrongNormalizationMonoid (Row 3) := UniqueFactorizationMonoid.strongNormalizationMonoid
  let q := radical D
  have hd : q ∣ D := radical_dvd_self (a := D)
  have hq : q ≠ 0 := fun hz => hD (zero_dvd_iff.mp (hz ▸ hd))
  refine ⟨q, hq, hd, ?_, squarefree_radical, ?_⟩
  · obtain ⟨R, hR⟩ := hd
    have hRn : R ≠ 0 := fun hz => hD (by simp [hR, hz])
    refine ⟨?_, ?_⟩
    · have h := hcap.1
      rw [hR, totalDegree_mul_of_isDomain hq hRn] at h
      omega
    · have h := hcap.2
      rw [hR, indexDegree_eq, weightedTotalDegree_mul _ _ _ hq hRn, ← indexDegree_eq,
        ← indexDegree_eq] at h
      omega
  · obtain ⟨m, hm⟩ := exists_dvd_radical_self_pow hD
    intro S hS
    let ev := MvPolynomial.eval (K1_13.jet S : Fin 3 → Polynomial Geom)
    have hh := map_dvd ev hm
    rw [map_pow, show ev D = 0 from hS] at hh
    exact eq_zero_of_pow_eq_zero (zero_dvd_iff.mp hh)

private theorem flow_box_2276 {q : Row 3} {b j : ℕ} (hb : 1 ≤ b) (hj : 2 ≤ j)
    (hq : LowerCaps q b j) :
    InBox (shape (lowerFlow q)) ⟨b, j + 1, 1⟩ := by
  have lift_weight (w : Fin 4 → ℕ) :
      (liftLower q).weightedTotalDegree w = q.weightedTotalDegree (w ∘ Fin.castSucc) :=
    weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)
  refine ⟨?_, ?_, ?_⟩
  · have h := partialFlow_weight 1 b 0 (by simp) (fun _ => hb) (liftLower q) (by
      simpa only [lift_weight, show (1 : Fin 4 → ℕ) ∘ Fin.castSucc = 1 from rfl,
        weightedTotalDegree_one] using hq.1)
    simpa only [shape, lowerFlow, weightedTotalDegree_one, Nat.add_zero] using h
  · have h := partialFlow_weight Fin.val j 1 (fun i => by simp [Fin.val_succ])
      (fun i => (Nat.le_of_lt_succ i.isLt).trans hj) (liftLower q) (by
        simpa only [lift_weight, show (Fin.val : Fin 4 → ℕ) ∘ Fin.castSucc = Fin.val from rfl,
          ← indexDegree_eq] using hq.2)
    simpa only [shape, lowerFlow, ← indexDegree_eq] using h
  · let w : Fin 4 → ℕ := Pi.single 3 1
    have h := partialFlow_weight w 0 1 (fun i => by fin_cases i <;> decide)
      (fun i => by fin_cases i <;> decide) (liftLower q) (by
        simp [w, weightedTotalDegree_piSingle, degreeOf_liftLower])
    simpa [shape, lowerFlow, w, weightedTotalDegree_piSingle] using h

private theorem reduce_2276 (f : Row 4) (hf : SmallFactor2276 f)
    (D : Row 3) (hD : D ≠ 0) (hcap : LowerCaps D divisorBox2276.b divisorBox2276.j) :
    ∃ q : Row 3, ReducedCut2276 f D q := by
  obtain ⟨q, hq, hdvd, hqcap, hsq, hroots⟩ := reduced_divisor_2276 D hD hcap
  have hgeom := K1_13_7_2_1_1.proof q hsq (hqcap.1.trans_lt (by rw [divisorBox2276_eq]; decide))
  have hproper := proper_lift_2276 hf hq
  have hlocal (surface : Ideal GeoJets) (h : LiftedSurface f q surface) :
      LocalGenerators f q surface h.minimal.isPrime := local_generators f q hgeom surface h
  have hflow := flow_box_2276 (by rw [divisorBox2276_eq]; decide) (by rw [divisorBox2276_eq]; decide) hqcap
  exact ⟨q, hq, hdvd, hqcap, hgeom, hproper, hroots, hflow,
    fun surface h => ⟨lifted_height hf.1.ne_zero hproper h,
      local_length_one h.minimal.isPrime (hlocal surface h)⟩,
    fun surface h => tangent_invariant h (hlocal surface h)⟩

private theorem lower_fits_2276 {q : Row 3} (hq : LowerCaps q divisorBox2276.b divisorBox2276.j) :
    GeoFits (toGeneric (liftLower q)) divisorBox2276 := by
  apply toGeneric_fits
  refine ⟨(totalDegree_rename_le _ _).trans hq.1, ?_, ?_⟩
  · change K1_13.indexDegree (MvPolynomial.rename Fin.castSucc q) ≤ divisorBox2276.j
    rw [indexDegree_eq, weightedTotalDegree_rename_of_injective (Fin.castSucc_injective 3)]
    change q.weightedTotalDegree Fin.val ≤ divisorBox2276.j
    rw [← indexDegree_eq]
    exact hq.2
  · change (liftLower q).degreeOf 3 ≤ 0
    rw [degreeOf_liftLower]

private theorem cut_chamber_2276 {x : Shape} (hh : Chamber (divisorChart x)) :
    Chamber (cutBox2276 x) := by
  refine ⟨le_max_right _ _, ?_⟩
  change 3 * max 1 (divisorChart x).t ≤ max (divisorChart x).j (divisorBox2276.j + 1)
  rw [mul_max]
  have hflow : 3 ≤ divisorBox2276.j + 1 := by
    rw [divisorBox2276_eq]
    decide
  exact max_le (le_max_of_le_right hflow) (hh.2.trans (le_max_left _ _))

private theorem test_fits_cut_2276 {f : Row 4} (T : FatTaylor f) :
    GeoFits (toGeneric T.test) (cutBox2276 (shape f)) :=
  toGeneric_fits ⟨T.test_box.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
    T.test_box.2.1.trans (le_max_left _ _), T.test_box.2.2.trans (le_max_right _ _)⟩

private theorem flow_fits_cut_2276 {f : Row 4} {D q : Row 3} (hq : ReducedCut2276 f D q) :
    GeoFits (toGeneric (lowerFlow q)) (cutBox2276 (shape f)) :=
  toGeneric_fits ⟨hq.flow_box.1.trans ((le_max_right _ _).trans (le_max_left _ _)),
    hq.flow_box.2.1.trans (le_max_right _ _), hq.flow_box.2.2.trans (le_max_left _ _)⟩

private def cutter2276 {f : Row 4} (q : Row 3) (T : FatTaylor f) (surface : Ideal GeoJets) : Row 4 := by
  classical
  exact if toGeneric T.test ∈ surface then lowerFlow q else T.test

private theorem cutter_fits_2276 {f : Row 4} {D q : Row 3} (hq : ReducedCut2276 f D q)
    (T : FatTaylor f) (surface : Ideal GeoJets) :
    GeoFits (toGeneric (cutter2276 q T surface)) (cutBox2276 (shape f)) := by
  classical
  by_cases h : toGeneric T.test ∈ surface
  · simpa [cutter2276, h] using flow_fits_cut_2276 hq
  · simpa [cutter2276, h] using test_fits_cut_2276 T

private theorem exists_marked_curve_2276 {f : Row 4} {D q : Row 3} {S : Polynomial Geom}
    (hq : ReducedCut2276 f D q) (T : FatTaylor f) (hd : S.natDegree ≤ physicalDegree)
    (hf : OnFactor f S) (hr : RegularAt f S) (hm : ProperMark f q T.test S) :
    ∃ C surface : Ideal GeoJets, LiftedSurface f q surface ∧
      ProperComponent surface (toGeneric (cutter2276 q T surface)) C ∧ C ≤ markIdeal S := by
  classical
  obtain ⟨surface, hZ, hZS, hmark⟩ := hm
  have hP : toGeneric (cutter2276 q T surface) ∉ surface := by
    by_cases h : toGeneric T.test ∈ surface
    · simpa [cutter2276, h] using hmark.resolve_left (not_not_intro h)
    · simp [cutter2276, h]
  have hvan : atJet (cutter2276 q T surface) S = 0 := by
    by_cases h : toGeneric T.test ∈ surface
    · have hqZ : toGeneric (liftLower q) ∈ surface := hZ.minimal.le (Ideal.subset_span (by simp))
      have hqS : atJet q S = 0 := by
        simpa only [eval_liftLower] using K1_13_7_2.mem_markIdeal.mp (hZS hqZ)
      simpa [cutter2276, h] using eval_lowerFlow hf.1 hr hqS
    · simpa [cutter2276, h] using (chart_on_mark T hd hf.1 hr).2.1
  obtain ⟨C, hC, hCS⟩ := mark_curve hZS hvan
  exact ⟨C, surface, hZ, ⟨hZ.minimal.isPrime, (hq.simple surface hZ).1, hP, hC⟩, hCS⟩

private theorem curveSections_of_component_2276 (h2 : K1_13_7_2_3.c2)
    {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} (T : FatTaylor f)
    (hh : Chamber (divisorChart (shape f))) (ht : 0 < (divisorChart (shape f)).t)
    {surface C : Ideal GeoJets} {P : GeoJets} (hC : ProperComponent surface P C)
    (huniq : Set.InjOn s (Γ : Set K)) (hd : ∀ γ ∈ Γ, (s γ).natDegree ≤ physicalDegree)
    (hreg : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ RegularAt f (extend (s γ)))
    (hle : ∀ γ ∈ Γ, C ≤ markIdeal (extend (s γ))) :
    K1_13_6.CurveSections Γ s (sectionDegree C ((divisorChart (shape f)).scale 6) / 6) := by
  classical
  intro x a hmiss
  let g (γ : K) := K1_13_6_2.actualPoint (extend (s γ))
  let A := Γ.filter fun γ => (s γ).eval x = a
  let U := valueSection T x a
  have hval (γ : K) (hγ : γ ∈ Γ) :
      evalGeneric (extend (s γ)) U = 0 ↔ (s γ).eval x = a :=
    value_at_mark T (hd γ hγ) (hreg γ hγ).1.1 (hreg γ hγ).2 x a
  have hU : U ∉ C := by
    obtain ⟨γ, hγ, hne⟩ := hmiss
    intro hmem
    exact hne ((hval γ hγ).mp (hle γ hγ hmem))
  have hpoints : ∀ y ∈ A.image g, C ≤ RingHom.ker (MvPolynomial.eval y) ∧
      MvPolynomial.eval y U = 0 := by
    intro y hy
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hΓ, hvalue⟩ := Finset.mem_filter.mp hγ
    exact ⟨hle γ hΓ, (hval γ hΓ).mpr hvalue⟩
  have hcard : (A.image g).card = A.card := by
    apply Finset.card_image_of_injOn
    intro γ hγ δ hδ he
    exact huniq (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hδ).1
      (Polynomial.map_injective embed embed.injective (K1_13_6_2.actualPoint_injective he))
  have hb := (h2 _ hh ht surface P C hC).2 U (A.image g) (value_fits T x a) hU hpoints
  rw [hcard] at hb
  change A.card ≤ _
  omega

private theorem divisor_c1_2276 (Γ : Finset K) (s : K → Polynomial K) (f : Row 4) (D q : Row 3)
    (hft : 0 < (shape f).t) (hq : ReducedCut2276 f D q) (T : FatTaylor f)
    (huniq : Set.InjOn s (Γ : Set K)) (hd : ∀ γ ∈ Γ, (s γ).natDegree ≤ physicalDegree)
    (hreg : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ RegularAt f (extend (s γ))) :
    ∃ C : Pieces Γ, C.curves s ∧
      (∀ γ ∈ Γ, ProperMark f q T.test (extend (s γ)) → γ ∈ C.union) ∧
      32 * C.total ≤ curveMass32_2276 (shape f) ∧
      32 * C.n ≤ componentMass32_2276 (shape f) := by
  have h1 : K1_13_7_2_3.c1 :=
    K1_13_7_2_3_1.of_children K1_13_7_2_3_1_1.proof
      (K1_13_7_2_3_1_2.of_children K1_13_7_2_3_1_2_1.proof K1_13_7_2_3_1_2_2.proof)
      K1_13_7_2_3_1_3.proof
  have h2 : K1_13_7_2_3.c2 :=
    K1_13_7_2_3_2.of_children K1_13_6_1_5_2_1.proof K1_13_6_1_5_2_2.proof
  classical
  let p := (shape f).chamber
  let h := divisorChart (shape f)
  have hp : Chamber p := shape_chamber f
  have hpt : 0 < p.t := hft
  have hqbox : Chamber divisorBox2276 := by
    rw [divisorBox2276_eq]
    exact ⟨by decide, by decide⟩
  have hqfits := lower_fits_2276 hq.caps
  obtain ⟨hh, hht⟩ := chart_chamber_pos f
  let marked := Γ.filter fun γ => ProperMark f q T.test (extend (s γ))
  have hfind (γ : marked) : ∃ C surface : Ideal GeoJets, LiftedSurface f q surface ∧
      ProperComponent surface (toGeneric (cutter2276 q T surface)) C ∧ C ≤ markIdeal (extend (s γ)) := by
    obtain ⟨hγ, hm⟩ := Finset.mem_filter.mp γ.property
    exact exists_marked_curve_2276 hq T (Polynomial.natDegree_map_le.trans (hd γ hγ))
      (hreg γ hγ).1 (hreg γ hγ).2 hm
  choose chooseCurve chooseSurface hsurface hproper hon using hfind
  let curves := marked.attach.image chooseCurve
  have hcurves (C : Ideal GeoJets) (hC : C ∈ curves) :
      ∃ surface, (Ideal.span {toGeneric f, toGeneric (liftLower q)}).IsMinimalPrime surface ∧
        ProperComponent surface (toGeneric (cutter2276 q T surface)) C ∧
        GeoFits (toGeneric (cutter2276 q T surface)) (cutBox2276 (shape f)) := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨chooseSurface γ, (hsurface γ).minimal, hproper γ, cutter_fits_2276 hq T _⟩
  have hbound (a : Shape) (ha : Chamber a) (hat : 0 < a.t) :
      32 * (∑ C ∈ curves, sectionDegree C (a.scale 6)) ≤
        6 * mixed32 p divisorBox2276 (cutBox2276 (shape f)) a :=
    h1 p divisorBox2276 (cutBox2276 (shape f)) a hp hqbox (cut_chamber_2276 hh) ha hat
      _ _ hq.proper (toGeneric_fits ⟨le_max_left _ _, le_rfl, le_rfl⟩)
      hqfits (fun surface => toGeneric (cutter2276 q T surface)) curves hcurves
  let part (C : Ideal GeoJets) := Γ.filter fun γ => C ≤ markIdeal (extend (s γ))
  let d (C : Ideal GeoJets) := sectionDegree C (h.scale 6) / 6
  let e := curves.equivFin.symm
  let B : Pieces Γ := ⟨curves.card, fun i => part (e i), fun _ => Finset.filter_subset _ _, fun i => d (e i)⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨surface, _, hC, _⟩ := hcurves (e i) (e i).property
    exact curveSections_of_component_2276 h2 T hh hht hC
      (huniq.mono (Finset.filter_subset _ _))
      (fun γ hγ => hd γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => hreg γ (Finset.mem_filter.mp hγ).1)
      (fun _ hγ => (Finset.mem_filter.mp hγ).2)
  · intro γ hγ hm
    let α : marked := ⟨γ, Finset.mem_filter.mpr ⟨hγ, hm⟩⟩
    have hc : chooseCurve α ∈ curves := Finset.mem_image.mpr ⟨α, Finset.mem_attach _ _, rfl⟩
    let i := curves.equivFin ⟨chooseCurve α, hc⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    change γ ∈ part (e i)
    rw [show e i = ⟨chooseCurve α, hc⟩ from e.apply_symm_apply _]
    exact Finset.mem_filter.mpr ⟨hγ, hon α⟩
  · have hs : 6 * B.total ≤ ∑ C ∈ curves, sectionDegree C (h.scale 6) := by
      change 6 * (∑ i, d (e i)) ≤ _
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ i, sectionDegree (e i).val (h.scale 6) :=
          Finset.sum_le_sum fun i _ => Nat.mul_div_le _ _
        _ = _ := by
          rw [← Finset.sum_attach curves (fun C => sectionDegree C (h.scale 6))]
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hb := hbound h hh hht
    change 32 * B.total ≤ mixed32 p divisorBox2276 (cutBox2276 (shape f)) h
    omega
  · have hs : 6 * B.n ≤ ∑ C ∈ curves, sectionDegree C (p.scale 6) := by
      calc
        _ = ∑ _ ∈ curves, 6 := by simp [B, Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun C hc => by
          obtain ⟨surface, _, hC, _⟩ := hcurves C hc
          exact (h2 p hp hpt surface _ C hC).1
    have hb := hbound p hp hpt
    change 32 * B.n ≤ mixed32 p divisorBox2276 (cutBox2276 (shape f)) p
    omega

end Divisor2276_1

section Divisor2276_2
open Polynomial
open K1_13 hiding taylorLength
open K1_13_6_3 (JetIdeal JetField dimension geomConstants genericArgument trajectory componentConstants coefficientKernel onComponent)
open MvPolynomial (affineDegree)
open K1_13_6 K1_13_7 K1_13_7_2_4 K1_13_7_2_4_2
open Low6969FatCount_2 (FatTaylor ActualFamily IntegratedMark CoeffRing universalEval
  coefficientPointIdeal)
open K1_13_7_2 (evalTrajectory)
open K1_13_7_2_5 (wholeComponents properComponents)
open P0_9_7_2_3 (generic_ne_zero whole_dimension whole_sum)
open Low6969FatCount_2_3 (CoeffIdeal FreshCoeffRing extendIdeal freshJetMap freshImage
  FreshChart fresh_chart fresh_birational le_of_freshImage_le proper_sum
  marksOn mem_marksOn piecesOf mem_piecesOf piecesOf_le_degree degreeAllowance_pos
  markPoint markPoint_inj surfaceSections_of_prime threefoldSections_of_prime)
open scoped BigOperators

private theorem row_degree_2276 {R : Type*} [CommRing R]
    (k : Geom →+* R) (Q : Row 4) (U : Polynomial R) {B : ℕ}
    (hQ : Low6969Prices.TrueWeightLE Q B) (hU : U.natDegree ≤ physicalDegree) :
    (rowTrajectory k Q U).natDegree ≤ B := by
  classical
  unfold rowTrajectory
  rw [MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  refine (natDegree_mul_le_of_le Polynomial.natDegree_map_le ?_).trans (hQ m hm)
  refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change _ ≤ (physicalDegree - i.val) * m i
  rw [Nat.mul_comm]
  exact natDegree_pow_le_of_le _ ((natDegree_hasseDeriv_le _ _).trans (Nat.sub_le_sub_right hU _))

private theorem numerator_mem_from_2276 {f : Row 4} {P : Ideal GeoJets}
    (hinv : Invariant f P) (hmem : toGeneric (Low6969FatPad.membershipTest f) ∈ P)
    {n : ℕ} (hn : taylorLength ≤ n) : toGeneric (jetNumerator f n) ∈ P := by
  induction n, hn using Nat.le_induction with
  | base => exact hmem
  | succ n _ ih =>
    rw [jetNumerator, clearedStep]
    simp only [toGeneric, map_sub, map_mul]
    exact P.sub_mem (P.mul_mem_left _ (hinv _ ih)) (P.mul_mem_left _ ih)

private theorem chart_degree_2276 {f : Row 4} {P : Ideal GeoJets}
    (hinv : Invariant f P) (hmem : toGeneric (Low6969FatPad.membershipTest f) ∈ P) :
    (chartPolynomial f P).natDegree ≤ physicalDegree := by
  rw [chartPolynomial, natDegree_taylor]
  apply natDegree_sum_le_of_forall_le
  intro i _
  by_cases hi : i.val < taylorLength
  · exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ hi)
  · have htail := numerator_mem_from_2276 hinv hmem (Nat.le_of_not_gt hi)
    have hi4 : ¬i.val < 4 := fun h => hi (h.trans (by decide : 4 < taylorLength))
    rw [K1_13_7_2_4.chartJet, dite_eq_right hi4, onChart_zero (f := f) htail, mul_zero,
      monomial_zero_right, natDegree_zero]
    exact Nat.zero_le _

private theorem solves_fresh_2276 {f : Row 4} {P : Ideal GeoJets} [P.IsPrime]
    (hs : toGeneric (separant f) ∉ P) (hw : Low6969Prices.TrueWeightLE f anchorCutoff2276)
    (hf : toGeneric f ∈ P) (hinv : Invariant f P)
    (hmem : toGeneric (Low6969FatPad.membershipTest f) ∈ P)
    (δ : Derivation Geom (K1_13_7_2_4.ChartRing f P) (K1_13_7_2_4.ChartRing f P))
    (hδ : K1_13_7_2_4.FollowsFlow f P δ) :
    trajectory (componentConstants P) f ((chartPolynomial f P).map (genericLift f P hs)) = 0 := by
  let U := chartPolynomial f P
  let x := chartCenter f P
  let k := chartConstants f P
  let V := rowTrajectory k f U
  let d := intDerivation (R := K1_13_7_2_4.ChartRing f P) δ.toLinearMap.toAddMonoidHom δ.map_one_eq_zero
    (fun a b => by
      change δ (a * b) = a * δ b + b * δ a
      simpa only [smul_eq_mul] using δ.leibniz a b)
  have hx : d x = 1 := chartCenter_deriv hδ
  have hc (a : Geom) : d (k a) = 0 := chartConstants_deriv hδ a
  have hU : coeffDeriv d U = 0 :=
    coeffDeriv_zero_of_shift d x hx U
      (chartTaylor_shift hδ (numerator_mem_from_2276 hinv hmem (by decide : taylorLength ≤ K1_13.taylorLength)))
  have he : V.eval x = 0 := (eval_chartTrajectory f P f).trans (onChart_zero hf)
  have hd : V.natDegree ≤ anchorCutoff2276 := row_degree_2276 k f U hw (chart_degree_2276 hinv hmem)
  have hz : V = 0 := zero_of_stationary_eval d x hx V
    (rowTrajectory_stationary d k hc f U hU) he (fun n hn => chart_factorial_unit f P
      (hn.trans_lt (hd.trans_lt (by decide : anchorCutoff2276 < K1.p))))
  let φ := genericLift f P hs
  have hk : φ.comp (chartConstants f P) = componentConstants P := by
    apply RingHom.ext
    intro a
    simpa only [RingHom.comp_apply, chartConstants, componentConstants, geomConstants,
      toGeneric, MvPolynomial.map_C] using
      genericLift_onChart f P hs (MvPolynomial.C (C a))
  have hm : V.map φ = trajectory (componentConstants P) f (U.map φ) := by
    change (mapRingHom φ) (MvPolynomial.eval₂ (mapRingHom (chartConstants f P))
      (fun i : Fin 4 => hasseDeriv i.val U) f) = _
    rw [MvPolynomial.hom_eval₂ f (mapRingHom (chartConstants f P)) (mapRingHom φ)
      (fun i : Fin 4 => hasseDeriv i.val U), mapRingHom_comp, hk, trajectory]
    simp only [coe_mapRingHom, hasseDeriv_map]
  rw [← hm, hz, Polynomial.map_zero]

private def retunedEval2276 {L : Type} [Field L] (k : Geom →+* L) (U : Polynomial L) :
    CoeffRing →+* L :=
  MvPolynomial.eval₂Hom k (fun i : Fin taylorLength => U.coeff i.val)

private def forgetTail2276 : K1_13_6_3.CoeffRing →ₐ[Geom] CoeffRing :=
  MvPolynomial.aeval (fun i : Fin K1_13.taylorLength =>
    if hi : i.val < taylorLength then MvPolynomial.X ⟨i.val, hi⟩ else 0)

private theorem retuned_dimension_2276 {L : Type} [Field L] (k : Geom →+* L) (U : Polynomial L)
    (hd : U.natDegree < taylorLength) :
    (MvPolynomial.affineHilbertPolynomial (coefficientKernel k U)).natDegree ≤
    (MvPolynomial.affineHilbertPolynomial (RingHom.ker (retunedEval2276 k U))).natDegree := by
  let e := retunedEval2276 k U
  let A := RingHom.ker e
  have he : e.comp forgetTail2276.toRingHom =
      MvPolynomial.eval₂Hom k (fun i : Fin K1_13.taylorLength => U.coeff i.val) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [e, forgetTail2276, retunedEval2276]
    · intro i
      rw [MvPolynomial.eval₂Hom_X']
      change e (forgetTail2276 (MvPolynomial.X i)) = U.coeff i.val
      simp only [forgetTail2276, MvPolynomial.aeval_X]
      split_ifs with hi
      · exact MvPolynomial.eval₂Hom_X' _ _ _
      · rw [map_zero, coeff_eq_zero_of_natDegree_lt (hd.trans_le (Nat.le_of_not_gt hi))]
  have hker : coefficientKernel k U = A.comap forgetTail2276.toRingHom := by
    ext Q; change _ ↔ (e.comp forgetTail2276.toRingHom) Q = 0; rw [he]; rfl
  rw [hker]
  exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective
    (Ideal.quotientMapₐ A forgetTail2276 le_rfl)
    (Ideal.quotientMap_injective (I := A) (f := forgetTail2276.toRingHom))

private theorem specializes_retuned_2276 {f : Row 4} {P : Ideal GeoJets} [P.IsPrime]
    (hs : toGeneric (separant f) ∉ P) {S : Polynomial Geom}
    (hP : P ≤ markIdeal S) (hr : RegularAt f S) (hf : atJet f S = 0)
    (hd : S.natDegree ≤ physicalDegree) :
    RingHom.ker (retunedEval2276 (componentConstants P)
      ((chartPolynomial f P).map (genericLift f P hs))) ≤ coefficientPointIdeal S := by
  let U := (chartPolynomial f P).map (genericLift f P hs)
  have hlen : taylorLength ≤ K1_13.taylorLength := by decide
  let j : Fin taylorLength → Fin K1_13.taylorLength := Fin.castLE hlen
  have hold : coefficientKernel (componentConstants P) U ≤
      K1_13_7_2.coefficientPointIdeal S :=
    K1_13_7_2_4.specializes hs hP hr hf (hd.trans (by decide : physicalDegree ≤ 133671))
  intro Q hQ
  have hentry : MvPolynomial.rename j Q ∈ coefficientKernel (componentConstants P) U := by
    change MvPolynomial.eval₂Hom (componentConstants P)
      (fun i : Fin K1_13.taylorLength => U.coeff i.val) (MvPolynomial.rename j Q) = 0
    rw [MvPolynomial.eval₂Hom_rename]
    exact hQ
  have hm := hold hentry
  change MvPolynomial.eval (fun i : Fin K1_13.taylorLength => S.coeff i.val)
    (MvPolynomial.rename j Q) = 0 at hm
  rw [MvPolynomial.eval_rename] at hm
  exact hm

private theorem map_universal_2276 {L : Type} [Field L] (k : Geom →+* L) (U : Polynomial L)
    (hd : U.natDegree < taylorLength) (Q : Row 4) :
    (universalEval Q).map (retunedEval2276 k U) = trajectory k Q U := by
  let e := retunedEval2276 k U
  have hU : Low6969FatCount_2.universalPolynomial.map e = U := by
    rw [Low6969FatCount_2.universalPolynomial, Polynomial.map_sum]
    simp only [C_mul_X_pow_eq_monomial, map_monomial, e, retunedEval2276, MvPolynomial.eval₂Hom_X']
    exact K1_13_7_2_4.sum_monomial_eq_of_coeffs _ U hd (fun _ => rfl)
  have hk : e.comp MvPolynomial.C = k := RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ a
  change (mapRingHom e) (MvPolynomial.eval₂ (mapRingHom MvPolynomial.C)
    (fun i : Fin 4 => hasseDeriv i.val Low6969FatCount_2.universalPolynomial) Q) = trajectory k Q U
  rw [MvPolynomial.hom_eval₂, Polynomial.mapRingHom_comp, hk]
  simp only [Polynomial.coe_mapRingHom, ← hasseDeriv_map, hU, trajectory]

private theorem divisor_c2_2276 (f : Row 4) (hf : SmallFactor2276 f) (P : Ideal GeoJets)
    (hp : P.IsPrime) (hheight : P.height = 2) (hfP : toGeneric f ∈ P)
    (hs : toGeneric (separant f) ∉ P) (hinv : Invariant f P)
    (hmem : toGeneric (Low6969FatPad.membershipTest f) ∈ P)
    (S : Polynomial Geom) (hle : P ≤ markIdeal S) (hreg : RegularAt f S)
    (hd : S.natDegree ≤ physicalDegree) : IntegratedMark f S := by
  let _ := hp
  obtain ⟨δ, hδ⟩ := K1_13_7_2_4_1.proof f P hp hs hinv
  let U := (chartPolynomial f P).map (genericLift f P hs)
  have hdegree : U.natDegree < taylorLength :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (chart_degree_2276 hinv hmem))
  have hjet : ∀ i : Fin 4,
      (hasseDeriv i.val U).eval (onComponent P (MvPolynomial.C genericArgument)) =
        onComponent P (MvPolynomial.X i) := by
    intro i
    simpa only [U, chartCenter, genericLift_onChart, genericArgument,
      toGeneric, MvPolynomial.map_C, MvPolynomial.map_X] using
      eval_hasse_chartPolynomial (genericLift f P hs) i
  have hsolve : trajectory (componentConstants P) f U = 0 :=
    solves_fresh_2276 hs hf.2.2.2 hfP hinv hmem δ hδ
  have hregular : trajectory (componentConstants P) (separant f) U ≠ 0 := by
    intro hzero
    apply component_ne_zero hs
    rw [← trajectory_at_component P U (separant f) hjet, hzero, eval_zero]
  have hdim := (K1_13_7_2_4_3.proof P hp U hheight
    (hdegree.trans_le (by decide : taylorLength ≤ K1_13.taylorLength)) hjet).trans
    (retuned_dimension_2276 (componentConstants P) U hdegree)
  let e := retunedEval2276 (componentConstants P) U
  refine ⟨RingHom.ker e, ⟨RingHom.ker_isPrime _, hdim, ?_, ?_⟩, ?_⟩
  · intro i
    change e ((universalEval f).coeff i) = 0
    rw [← Polynomial.coeff_map, map_universal_2276 _ _ hdegree, hsolve, coeff_zero]
  · obtain ⟨i, hi⟩ := not_forall.mp (mt (fun h => AddMonoidAlgebra.ext (Finsupp.ext h)) hregular)
    refine ⟨i, ?_⟩
    change e ((universalEval (separant f)).coeff i) ≠ 0
    rw [← Polynomial.coeff_map, map_universal_2276 _ _ hdegree]
    simpa only [coeff_zero] using hi
  · exact specializes_retuned_2276 hs hle hreg (K1_13_7_2.mem_markIdeal.mp (hle hfP)) hd

private theorem whole_contraction_2276 {f : Row 4} (hf : Irreducible f) {P : JetIdeal}
    (hP : (Ideal.span {toGeneric f}).IsMinimalPrime P) : contraction P = Ideal.span {f} := by
  let _ : P.IsPrime := hP.isPrime
  have hmem : toGeneric f ∈ P := hP.le (Ideal.subset_span (Set.mem_singleton _))
  have hne : P ≠ ⊥ := fun h => generic_ne_zero hf (Ideal.mem_bot.mp (h ▸ hmem))
  have hheight : P.height = 1 := by
    apply le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP)
    exact Order.one_le_iff_ne_zero.mpr (fun h => hne (Ideal.height_eq_zero_iff_eq_bot.mp h))
  obtain ⟨r, hrP, hr⟩ := hP.isPrime.exists_mem_prime_of_ne_bot hne
  have he := P.eq_span_singleton_of_height_eq_one hheight hrP hr
  have hrf : r ∣ toGeneric f := Ideal.mem_span_singleton.mp (he ▸ hmem)
  obtain ⟨a, ha, haeq⟩ := K1_13_7_2_1.comap_span_prime hr hf.ne_zero hrf
  have hc : contraction P = Ideal.span {a} := by rw [contraction, he, haeq]
  have had : a ∣ f := Ideal.mem_span_singleton.mp (hc ▸ (show f ∈ contraction P from hmem))
  have hassoc := ha.irreducible.associated_of_dvd hf had
  exact hc.trans (le_antisymm
    (Ideal.span_singleton_le_span_singleton.mpr hassoc.dvd')
    (Ideal.span_singleton_le_span_singleton.mpr hassoc.dvd))

private theorem whole_invariant_2276 {f : Row 4} (hf : Irreducible f) {P : JetIdeal}
    (hP : (Ideal.span {toGeneric f}).IsMinimalPrime P) : Invariant f P := by
  have hc := whole_contraction_2276 hf hP
  intro Q hQ
  have hmem : Q ∈ contraction P := hQ
  rw [hc, Ideal.mem_span_singleton] at hmem
  obtain ⟨R, rfl⟩ := hmem
  change K1_13_6.flowNumerator f (f * R) ∈ contraction P
  rw [hc, K1_13_7_2_1.flow_mul, K1_13_7_2_1.flow_self, mul_zero, add_zero, Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

private def componentScalars2276 (P : JetIdeal) : GeoField →+* JetField P :=
  (onComponent P).comp MvPolynomial.C

private def sourceEval2276 (P : JetIdeal) [P.IsPrime] (U : Polynomial (JetField P)) :
    FreshCoeffRing →+* JetField P :=
  MvPolynomial.eval₂Hom (componentScalars2276 P) (fun j => U.coeff j.val)

private theorem eval_jet_sum_2276 {F L : Type*} [Field F] [Field L]
    (M : ℕ) (k : F →+* L) (x : F) {U : Polynomial L} (hd : U.natDegree < M) (i : ℕ) :
    (MvPolynomial.eval₂Hom k (fun j : Fin M => U.coeff j.val))
      (∑ j : Fin M, MvPolynomial.C ((j.val.choose i : F) * x ^ (j.val - i)) *
        MvPolynomial.X j) =
      (hasseDeriv i U).eval (k x) := by
  have hsum : U = ∑ j : Fin M, monomial j.val (U.coeff j.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => monomial n (U.coeff n))]
    exact U.as_sum_range' _ hd
  rw [congrArg (fun V => (hasseDeriv i V).eval (k x)) hsum]
  simp only [map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hasseDeriv_monomial, eval_monomial, map_mul,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_natCast, map_pow]
  ring

private theorem fresh_le_source_2276 (P : JetIdeal) [P.IsPrime] {U : Polynomial (JetField P)}
    (hd : U.natDegree < taylorLength)
    (hjet : ∀ i : Fin 4, (hasseDeriv i.val U).eval
      (onComponent P (MvPolynomial.C genericArgument)) = onComponent P (MvPolynomial.X i)) :
    freshImage (RingHom.ker (retunedEval2276 (componentConstants P) U)) ≤ P := by
  have hmap : (sourceEval2276 P U).comp (MvPolynomial.map geomConstants) =
      retunedEval2276 (componentConstants P) U := by
    ext a <;> simp [sourceEval2276, componentScalars2276, retunedEval2276, componentConstants]
  have hkill : extendIdeal (RingHom.ker (retunedEval2276 (componentConstants P) U)) ≤
      RingHom.ker (sourceEval2276 P U) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact (DFunLike.congr_fun hmap a).trans ha
  have hcomp : (sourceEval2276 P U).comp freshJetMap = onComponent P := by
    ext a
    · simp [sourceEval2276, freshJetMap, componentScalars2276]
    · rw [RingHom.comp_apply, freshJetMap, MvPolynomial.eval₂Hom_X']
      exact (eval_jet_sum_2276 _ (componentScalars2276 P) genericArgument hd a.val).trans (hjet a)
  intro a ha
  have hz : onComponent P a = 0 :=
    (DFunLike.congr_fun hcomp a).symm.trans (hkill ha)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsFractionRing.injective (GeoJets ⧸ P) (JetField P)
  exact hz.trans (map_zero _).symm

private theorem fresh_dimension_le_2276 (A : CoeffIdeal) : dimension (freshImage A) ≤ dimension A := by
  let φ : GeoJets →ₐ[GeoField] FreshCoeffRing :=
    MvPolynomial.aeval (fun i : Fin 4 => Low6969FatCount_2_3.jetLinear genericArgument i.val)
  let ψ := Ideal.quotientMapₐ (extendIdeal A) φ
    (show freshImage A ≤ (extendIdeal A).comap φ.toRingHom from le_rfl)
  have hinj : Function.Injective ψ := Ideal.quotientMap_injective
  let _ : Algebra K1_13.Geom GeoField := geomConstants.toAlgebra
  have hbase : MvPolynomial.affineHilbertPolynomial (extendIdeal A) =
      MvPolynomial.affineHilbertPolynomial A :=
    K1_13_5_5_2.hilbertPolynomial_map (E := GeoField) A
  exact (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective ψ hinj).trans_eq
    (congrArg Polynomial.natDegree hbase)

private theorem divisor_c3_1_2276 (f : Row 4) (hf : SmallFactor2276 f) (P : JetIdeal)
    (hP : (Ideal.span {toGeneric f}).IsMinimalPrime P) (hs : toGeneric (separant f) ∉ P)
    (htest : toGeneric (Low6969FatPad.membershipTest f) ∈ P) :
    ∃ A : CoeffIdeal, ActualFamily f A ∧ freshImage A ≤ P := by
  let _ : P.IsPrime := hP.isPrime
  have hfP : toGeneric f ∈ P := hP.le (Ideal.subset_span (Set.mem_singleton _))
  have hinv := whole_invariant_2276 hf.1 hP
  obtain ⟨δ, hδ⟩ := K1_13_7_2_4_1.proof f P hP.isPrime hs hinv
  let U := (chartPolynomial f P).map (genericLift f P hs)
  have hd : U.natDegree < taylorLength :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (chart_degree_2276 hinv htest))
  have hjet (i : Fin 4) :
      (hasseDeriv i.val U).eval (onComponent P (MvPolynomial.C genericArgument)) =
        onComponent P (MvPolynomial.X i) := by
    simpa only [U, chartCenter, genericLift_onChart, genericArgument,
      toGeneric, MvPolynomial.map_C, MvPolynomial.map_X] using
      eval_hasse_chartPolynomial (genericLift f P hs) i
  have hsolve : trajectory (componentConstants P) f U = 0 :=
    solves_fresh_2276 hs hf.2.2.2 hfP hinv htest δ hδ
  have hregular : trajectory (componentConstants P) (separant f) U ≠ 0 := by
    intro hzero
    apply component_ne_zero hs
    rw [← trajectory_at_component P U (separant f) hjet, hzero, eval_zero]
  let e := retunedEval2276 (componentConstants P) U
  let A := RingHom.ker e
  have hAP : freshImage A ≤ P := fresh_le_source_2276 P hd hjet
  have hdim : dimension P ≤ dimension A :=
    (MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hAP).trans (fresh_dimension_le_2276 A)
  rw [whole_dimension hf.1 hP] at hdim
  refine ⟨A, ⟨RingHom.ker_isPrime _, (by decide : 2 ≤ 3).trans hdim, ?_, ?_⟩, hAP⟩
  · intro j
    change e ((universalEval f).coeff j) = 0
    rw [← coeff_map, map_universal_2276 _ _ hd, hsolve, coeff_zero]
  · obtain ⟨j, hj⟩ := not_forall.mp (mt (fun h => AddMonoidAlgebra.ext (Finsupp.ext h)) hregular)
    refine ⟨j, ?_⟩
    change e ((universalEval (separant f)).coeff j) ≠ 0
    rw [← coeff_map, map_universal_2276 _ _ hd]
    simpa only [coeff_zero] using hj

private theorem eq_of_le_of_dim_two_2276 {P Q : JetIdeal} (hp : P.IsPrime) (hle : P ≤ Q)
    (hdP : dimension P = 2) (hdQ : 2 ≤ dimension Q) : P = Q := by
  by_contra hne
  have hn : ∃ x, x ∈ Q ∧ x ∉ P := by
    by_contra! hall
    exact hne (le_antisymm hle hall)
  obtain ⟨x, hxQ, hxP⟩ := hn
  have hJ : P ⊔ Ideal.span {x} ≤ Q := sup_le hle (Ideal.span_le.mpr (by simpa using hxQ))
  have hcut := (MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hp hxP (le_refl x.totalDegree)).1
  have hmon := MvPolynomial.natDegree_affineHilbertPolynomial_le_of_le hJ
  change dimension (P ⊔ Ideal.span {x}) ≤ dimension P - 1 at hcut
  change dimension Q ≤ dimension (P ⊔ Ideal.span {x}) at hmon
  omega

private def FamilyCase2276 (f : Row 4) (T : FatTaylor f) (A : CoeffIdeal) : Prop :=
  (dimension A = 2 ∧ freshImage A ∈ properComponents f T.test) ∨
    (dimension A = 3 ∧ freshImage A ∈ wholeComponents f)

private theorem family_of_mark_2276 {f : Row 4} (hf : SmallFactor2276 f)
    (T : FatTaylor f) {S : Polynomial Geom} (hm : IntegratedMark f S) :
    ∃ A : CoeffIdeal, ActualFamily f A ∧ FamilyCase2276 f T A ∧ A ≤ coefficientPointIdeal S := by
  classical
  obtain ⟨A, ha, hApoint⟩ := hm
  have hA := fresh_chart T ha
  let Q := freshImage A
  let _ : Q.IsPrime := hA.extended_prime.comap freshJetMap
  have hspan : Ideal.span {toGeneric f} ≤ Q := Ideal.span_le.mpr (by simpa using hA.factor)
  obtain ⟨component, hZ, hZle⟩ := Ideal.exists_minimalPrimes_le hspan
  let _ := hZ.isPrime
  have hfZ : toGeneric f ∈ component := hZ.le (Ideal.subset_span (by simp))
  have hreg : toGeneric (separant f) ∉ component := fun h => hA.regular (hZle h)
  have hdimZ := whole_dimension hf.1 hZ
  by_cases ht : toGeneric T.test ∈ component
  · have htest := (T.test_iff component hZ.isPrime hfZ hreg).mp ht
    obtain ⟨B, hb, hBle⟩ := divisor_c3_1_2276 f hf component hZ hreg htest
    have hB := fresh_chart T hb
    have hmin : Minimal (fun P : JetIdeal => P.IsPrime ∧ Ideal.span {toGeneric f} ≤ P)
        component := hZ
    have heq : freshImage B = component := Minimal.eq_of_le hmin
      ⟨hB.extended_prime.comap freshJetMap, Ideal.span_le.mpr (by simpa using hB.factor)⟩ hBle
    have hBA : B ≤ A := le_of_freshImage_le hB hA ha.prime (hBle.trans hZle)
    have hdimB : dimension B = 3 := by rw [← hB.dimension_eq, heq, hdimZ]
    have hmem : freshImage B ∈ wholeComponents f := by
      rw [heq]
      exact Ideal.mem_minimalPrimesFinset.mpr hZ
    exact ⟨B, hb, Or.inr ⟨hdimB, hmem⟩, hBA.trans hApoint⟩
  · have hcut : K1_13_6.divisorIdeal component T.test ≤ Q :=
      sup_le hZle (Ideal.span_le.mpr (by simpa using hA.test))
    obtain ⟨P, hP, hPle⟩ := Ideal.exists_minimalPrimes_le hcut
    have hdimP := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one ht hP
    change dimension P + 1 = dimension component at hdimP
    have hp : dimension P = 2 := by omega
    have hdimQ : 2 ≤ dimension Q := by
      change 2 ≤ dimension (freshImage A)
      rw [hA.dimension_eq]
      exact ha.dimension
    have heq : P = Q := eq_of_le_of_dim_two_2276 hP.isPrime hPle hp hdimQ
    have hdimA : dimension A = 2 := by
      rw [← hA.dimension_eq]
      change dimension Q = 2
      rwa [← heq]
    refine ⟨A, ha, Or.inl ⟨hdimA, ?_⟩, hApoint⟩
    change Q ∈ properComponents f T.test
    rw [← heq]
    exact Finset.mem_biUnion.mpr ⟨component,
      Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hZ, ht⟩,
      Ideal.mem_minimalPrimesFinset.mpr hP⟩

private theorem sum_fresh_le_2276 (S : Finset CoeffIdeal) (V : Finset JetIdeal)
    (hinj : Set.InjOn freshImage (S : Set CoeffIdeal))
    (hV : ∀ A ∈ S, freshImage A ∈ V) :
    ∑ A ∈ S, MvPolynomial.affineDegree (freshImage A) ≤ ∑ P ∈ V, MvPolynomial.affineDegree P := by
  classical
  have hsub : S.image freshImage ⊆ V := by
    intro P hp
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp hp
    exact hV A ha
  calc
    _ = ∑ P ∈ S.image freshImage, MvPolynomial.affineDegree P := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun P _ _ => MvPolynomial.affineDegree_nonneg P)

private theorem piecesOf_surfaces_2276 {Γ : Finset K} {s : K → Polynomial K}
    (T : Finset CoeffIdeal) (hpart : ∀ B ∈ T, marksOn Γ s B ⊆ Γ)
    (hprime : ∀ B ∈ T, B.IsPrime) (hdim : ∀ B ∈ T, dimension B = 2)
    (hd : ∀ γ ∈ Γ, (s γ).natDegree < taylorLength)
    (hinj : Set.InjOn (markPoint s) (Γ : Set K)) :
    (piecesOf T (marksOn Γ s) hpart).surfaces s := by
  intro i
  let B := T.equivFin.symm i
  exact surfaceSections_of_prime (hprime B B.property) (hdim B B.property)
    (fun γ hγ => hd γ (hpart B B.property hγ)) (hinj.mono (hpart B B.property))
    (fun _ hγ => (mem_marksOn.mp hγ).2)

private theorem piecesOf_threefold_2276 {Γ : Finset K} {s : K → Polynomial K}
    (T : Finset CoeffIdeal) (hpart : ∀ B ∈ T, marksOn Γ s B ⊆ Γ)
    (hprime : ∀ B ∈ T, B.IsPrime) (hdim : ∀ B ∈ T, dimension B = 3)
    (hd : ∀ γ ∈ Γ, (s γ).natDegree < taylorLength)
    (hinj : Set.InjOn (markPoint s) (Γ : Set K)) :
    K1_13_7_2.ThreefoldPieces (piecesOf T (marksOn Γ s) hpart) s := by
  intro i
  let B := T.equivFin.symm i
  exact threefoldSections_of_prime (hprime B B.property) (hdim B B.property)
    (fun γ hγ => hd γ (hpart B B.property hγ)) (hinj.mono (hpart B B.property))
    (fun _ hγ => (mem_marksOn.mp hγ).2)

private theorem divisor_c3_2276 (Γ : Finset K) (s : K → Polynomial K) (f : Row 4)
    (hf : SmallFactor2276 f) (T : FatTaylor f)
    (hdistinct : Set.InjOn s (Γ : Set K)) (hdegree : ∀ γ ∈ Γ, (s γ).natDegree ≤ physicalDegree) :
    ∃ C F : Pieces Γ, C.surfaces s ∧ ThreefoldPieces F s ∧
      (∀ i, 0 < C.degree i) ∧ (∀ i, 0 < F.degree i) ∧
      (∀ γ ∈ Γ, IntegratedMark f (extend (s γ)) → γ ∈ C.union ∪ F.union) ∧
      2 * C.total ≤ physicalDegree * (shape f).chamber.b * (divisorChart (shape f)).b ∧
      F.total ≤ (shape f).chamber.b * (divisorChart (shape f)).b ^ 2 := by
  classical
  have h2 := Low6969FatCount_2_3_2.proof
  have h3 := Low6969FatCount_2_3_3.proof
  let M := Γ.filter (fun γ => IntegratedMark f (extend (s γ)))
  have hw (γ : M) : ∃ A : CoeffIdeal, ActualFamily f A ∧ FamilyCase2276 f T A ∧
      γ.val ∈ marksOn Γ s A := by
    obtain ⟨hγ, hmark⟩ := Finset.mem_filter.mp γ.property
    obtain ⟨A, ha, hc, hp⟩ := family_of_mark_2276 hf T hmark
    exact ⟨A, ha, hc, mem_marksOn.mpr ⟨hγ, fun g hg => RingHom.mem_ker.mp (hp hg)⟩⟩
  let A : M → CoeffIdeal := fun γ => Classical.choose (hw γ)
  have hA (γ : M) : ActualFamily f (A γ) ∧ FamilyCase2276 f T (A γ) ∧ γ.val ∈ marksOn Γ s (A γ) :=
    Classical.choose_spec (hw γ)
  let U := M.attach.image A
  let U₂ := U.filter (fun B => dimension B = 2)
  let U₃ := U.filter (fun B => dimension B = 3)
  have hU (B : CoeffIdeal) (hB : B ∈ U) :
      ActualFamily f B ∧ FamilyCase2276 f T B ∧ (marksOn Γ s B).Nonempty := by
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨(hA γ).1, (hA γ).2.1, ⟨γ.val, (hA γ).2.2⟩⟩
  have hV₂ (B : CoeffIdeal) (hB : B ∈ U₂) : freshImage B ∈ properComponents f T.test := by
    obtain ⟨hBU, hd⟩ := Finset.mem_filter.mp hB
    rcases (hU B hBU).2.1 with h | h
    · exact h.2
    · have := h.1; omega
  have hV₃ (B : CoeffIdeal) (hB : B ∈ U₃) : freshImage B ∈ wholeComponents f := by
    obtain ⟨hBU, hd⟩ := Finset.mem_filter.mp hB
    rcases (hU B hBU).2.1 with h | h
    · have := h.1; omega
    · exact h.2
  have hinj : Set.InjOn freshImage (U : Set CoeffIdeal) := by
    intro B hB D hD he
    have hBp := (hU B hB).1
    have hDp := (hU D hD).1
    have hBm := fresh_chart T hBp
    have hDm := fresh_chart T hDp
    exact le_antisymm (le_of_freshImage_le hBm hDm hDp.prime he.le)
      (le_of_freshImage_le hDm hBm hBp.prime he.ge)
  have hpart (B : CoeffIdeal) : marksOn Γ s B ⊆ Γ := fun _ hγ => (mem_marksOn.mp hγ).1
  let C := piecesOf U₂ (marksOn Γ s) (fun B _ => hpart B)
  let F := piecesOf U₃ (marksOn Γ s) (fun B _ => hpart B)
  have hd (γ : K) (hγ : γ ∈ Γ) : (s γ).natDegree < taylorLength := Nat.lt_succ_of_le (hdegree γ hγ)
  have hpointInj := markPoint_inj hdistinct hdegree
  refine ⟨C, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact piecesOf_surfaces_2276 U₂ (fun B _ => hpart B)
      (fun B hB => (hU B (Finset.mem_filter.mp hB).1).1.prime)
      (fun B hB => (Finset.mem_filter.mp hB).2) hd hpointInj
  · exact piecesOf_threefold_2276 U₃ (fun B _ => hpart B)
      (fun B hB => (hU B (Finset.mem_filter.mp hB).1).1.prime)
      (fun B hB => (Finset.mem_filter.mp hB).2) hd hpointInj
  · intro i
    have h := hU _ (Finset.mem_filter.mp (U₂.equivFin.symm i).property).1
    exact degreeAllowance_pos h.1.prime h.2.2
  · intro i
    have h := hU _ (Finset.mem_filter.mp (U₃.equivFin.symm i).property).1
    exact degreeAllowance_pos h.1.prime h.2.2
  · intro γ hγ hm
    let γ' : M := ⟨γ, Finset.mem_filter.mpr ⟨hγ, hm⟩⟩
    have hmem : A γ' ∈ U := Finset.mem_image_of_mem A (Finset.mem_attach _ _)
    rcases (hA γ').2.1 with h | h
    · exact Finset.mem_union_left _ (mem_piecesOf.mpr
        ⟨_, Finset.mem_filter.mpr ⟨hmem, h.1⟩, (hA γ').2.2⟩)
    · exact Finset.mem_union_right _ (mem_piecesOf.mpr
        ⟨_, Finset.mem_filter.mpr ⟨hmem, h.1⟩, (hA γ').2.2⟩)
  · have hsum := sum_fresh_le_2276 U₂ (properComponents f T.test)
      (hinj.mono (Finset.filter_subset _ _)) hV₂
    have hb : 2 * (C.total : ℚ) ≤
        (physicalDegree : ℚ) * (shape f).chamber.b * (divisorChart (shape f)).b := calc
      _ ≤ 2 * ∑ B ∈ U₂, affineDegree B :=
        mul_le_mul_of_nonneg_left (piecesOf_le_degree (T := U₂) (part := marksOn Γ s)) (by positivity)
      _ ≤ ∑ B ∈ U₂, (physicalDegree : ℚ) * affineDegree (freshImage B) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun B hB => ?_
        obtain ⟨hBU, hdim⟩ := Finset.mem_filter.mp hB
        have h := (hU B hBU).1
        have hb := fresh_chart T h
        exact h2 B h.prime hb.extended_prime hdim (fresh_birational hb)
      _ = (physicalDegree : ℚ) * ∑ B ∈ U₂, affineDegree (freshImage B) := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hsum.trans (proper_sum hf.1 T)) (by positivity)
    exact_mod_cast hb
  · let b := ((divisorChart (shape f)).b : ℚ)
    have hsum := sum_fresh_le_2276 U₃ (wholeComponents f)
      (hinj.mono (Finset.filter_subset _ _)) hV₃
    have hb : (F.total : ℚ) ≤ ((shape f).chamber.b : ℚ) * b ^ 2 := calc
      _ ≤ ∑ B ∈ U₃, affineDegree B := piecesOf_le_degree
      _ ≤ ∑ B ∈ U₃, affineDegree (freshImage B) * b ^ 2 := by
        refine Finset.sum_le_sum fun B hB => ?_
        obtain ⟨hBU, hdim⟩ := Finset.mem_filter.mp hB
        have h := (hU B hBU).1
        exact h3 f T B h (fresh_chart T h) hdim
      _ = (∑ B ∈ U₃, affineDegree (freshImage B)) * b ^ 2 := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsum.trans (whole_sum hf.1)) (by positivity)
    dsimp only [b] at hb
    exact_mod_cast hb

private theorem threefold_capacity_2276 {w Γ s d} (h : Messages2276 w Γ s)
    (hs : ThreefoldSections Γ s d) (hd : 0 < d) : Γ.card ≤ 8 * d := by
  classical
  have hsection (i : I) (hi : ∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) :
      (Γ.filter (fun γ => (s γ).eval (node i) = w i)).card ≤ 4 * d := by
    obtain ⟨C, hC, hc, hpos, hdeg⟩ := hs (node i) (w i) hi
    have hH := h.mono (Finset.filter_subset (fun γ => (s γ).eval (node i) = w i) Γ)
    exact (Finset.card_le_card hC).trans ((pieces_surface_capacity_2276 C hH hc hpos).trans
      (Nat.mul_le_mul_left 4 hdeg))
  have := section_capacity_2276 h (4 * d) hsection
  dsimp only [gap2276, err2276] at this
  omega

private theorem threefold_pieces_capacity_2276 {w Γ s} (C : Pieces Γ) (h : Messages2276 w Γ s)
    (hc : ThreefoldPieces C s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 8 * C.total := by
  classical
  calc
    _ ≤ ∑ i, (C.piece i).card := Finset.card_biUnion_le
    _ ≤ ∑ i, 8 * C.degree i := Finset.sum_le_sum fun i _ =>
      threefold_capacity_2276 (h.mono (C.subset i)) (hc i) (hd i)
    _ = _ := by simp [Pieces.total, Finset.mul_sum]

private theorem proper_capacity_2276 {w Γ s} {x : Shape} (C : Pieces Γ) (h : Messages2276 w Γ s)
    (hc : C.curves s) (hb : 32 * C.total ≤ curveMass32_2276 x)
    (hn : 32 * C.n ≤ componentMass32_2276 x) :
    C.union.card ≤ ceilDiv (err2276 * curveMass32_2276 x) (32 * gap2276) +
      ceilDiv (componentMass32_2276 x) 32 := by
  have hcap := pieces_curve_capacity_2276 C h hc
  have hceil1 : err2276 * curveMass32_2276 x ≤
      (32 * gap2276) * ceilDiv (err2276 * curveMass32_2276 x) (32 * gap2276) := by
    unfold ceilDiv
    have hq := Nat.div_add_mod (err2276 * curveMass32_2276 x + 32 * gap2276 - 1) (32 * gap2276)
    have hm := Nat.mod_lt (err2276 * curveMass32_2276 x + 32 * gap2276 - 1) (by decide : 0 < 32 * gap2276)
    omega
  have hceil2 : componentMass32_2276 x ≤ 32 * ceilDiv (componentMass32_2276 x) 32 := by
    unfold ceilDiv
    have hq := Nat.div_add_mod (componentMass32_2276 x + 32 - 1) 32
    have hm := Nat.mod_lt (componentMass32_2276 x + 32 - 1) (by decide : 0 < 32)
    omega
  have hmul : (32 * gap2276) * C.union.card ≤
      (32 * gap2276) * (ceilDiv (err2276 * curveMass32_2276 x) (32 * gap2276) +
        ceilDiv (componentMass32_2276 x) 32) := by
    calc
      (32 * gap2276) * C.union.card = 32 * (gap2276 * C.union.card) := by ring
      _ ≤ 32 * (err2276 * C.total + gap2276 * C.n) := Nat.mul_le_mul_left 32 hcap
      _ = err2276 * (32 * C.total) + gap2276 * (32 * C.n) := by ring
      _ ≤ err2276 * curveMass32_2276 x + gap2276 * componentMass32_2276 x :=
        Nat.add_le_add (Nat.mul_le_mul_left err2276 hb) (Nat.mul_le_mul_left gap2276 hn)
      _ ≤ (32 * gap2276) * ceilDiv (err2276 * curveMass32_2276 x) (32 * gap2276) +
          gap2276 * (32 * ceilDiv (componentMass32_2276 x) 32) :=
        Nat.add_le_add hceil1 (Nat.mul_le_mul_left gap2276 hceil2)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 32 * gap2276)

private theorem divisor_bound_2276 {w Γ s} (hm : Messages2276 w Γ s) (f : Row 4)
    (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ RegularAt f (extend (s γ)))
    (D : Row 3) (hD : D ≠ 0) (hbox : LowerCaps D divisorBox2276.b divisorBox2276.j)
    (hDmark : ∀ γ ∈ Γ, atJet D (extend (s γ)) = 0) :
    Γ.card ≤ hypersurfacePrice2276 (shape f) := by
  classical
  obtain ⟨q, hq⟩ := reduce_2276 f hf D hD hbox
  obtain ⟨T⟩ := Low6969FatCount_2.fat_taylor f hf.2.1
  obtain ⟨A, hA, hcoverA, hcurve, hcomp⟩ :=
    divisor_c1_2276 Γ s f D q hf.2.1 hq T hm.distinct (fun γ hγ => hm.degree_le_70 hγ) hon
  obtain ⟨C, F, hC, hF, hposC, hposF, hcoverI, hdegC, hdegF⟩ :=
    divisor_c3_2276 Γ s f hf T hm.distinct (fun γ hγ => hm.degree_le_70 hγ)
  have hcover : Γ ⊆ A.union ∪ (C.union ∪ F.union) := by
    intro γ hγ
    let S := extend (s γ)
    have hfS := (hon γ hγ).1
    have hrS := (hon γ hγ).2
    have hdS : S.natDegree ≤ physicalDegree :=
      Polynomial.natDegree_map_le.trans (hm.degree_le_70 hγ)
    obtain ⟨surface, hZ, hle⟩ := K1_13_7_2.lifted_at_mark hfS hrS (hq.roots S (hDmark γ hγ))
    by_cases hE : toGeneric T.test ∈ surface
    · by_cases hflow : toGeneric (K1_13_7_2.lowerFlow q) ∈ surface
      · have hfZ : toGeneric f ∈ surface := hZ.minimal.le (Ideal.subset_span (by simp))
        have hmem : toGeneric (Low6969FatPad.membershipTest f) ∈ surface :=
          (T.test_iff surface hZ.minimal.isPrime hfZ hZ.regular).mp hE
        have hI : IntegratedMark f S :=
          divisor_c2_2276 f hf surface hZ.minimal.isPrime (hq.simple surface hZ).1
            hfZ hZ.regular (hq.invariant surface hZ hflow) hmem S hle hrS hdS
        exact Finset.mem_union_right _ (hcoverI γ hγ hI)
      · exact Finset.mem_union_left _ (hcoverA γ hγ ⟨surface, hZ, hle, Or.inr hflow⟩)
    · exact Finset.mem_union_left _ (hcoverA γ hγ ⟨surface, hZ, hle, Or.inl hE⟩)
  have hAcard := proper_capacity_2276 A hm hA hcurve hcomp
  have hCcard := pieces_surface_capacity_2276 C hm hC hposC
  have hFcard := threefold_pieces_capacity_2276 F hm hF hposF
  have hsum := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hsumI := Finset.card_union_le C.union F.union
  let p := (shape f).chamber
  let h := divisorChart (shape f)
  have hreserveC : C.union.card ≤ 5 * physicalDegree * p.b * h.b := by
    have ht := Nat.mul_le_mul_left 2 hdegC
    simp only [← Nat.mul_assoc] at ht
    change 4 * C.total ≤ 2 * physicalDegree * p.b * h.b at ht
    refine hCcard.trans (ht.trans ?_)
    gcongr
    decide
  have hreserveF : F.union.card ≤ 20 * p.b * h.b ^ 2 := by
    have ht := Nat.mul_le_mul_left 8 hdegF
    simp only [← Nat.mul_assoc] at ht
    refine hFcard.trans (ht.trans ?_)
    gcongr
    decide
  dsimp only [hypersurfacePrice2276, p, h] at *
  omega

end Divisor2276_2

/-! ### High-curve stratum (`c3`) for `curveLength2276` and `Messages2276` -/

section HighCurveStratum2276
open Polynomial K1_13_7_1 K1_13_7_5 K1_13_7_5_1 K1_13_7_5_3
open K1_13 hiding taylorLength
open K1_13_7 hiding fatChart
open K1_13_1 (indexDegree_eq)
open P0_9_7_3 (choose_linear_cut common_section sparse_length)
open scoped BigOperators

private structure LiftedCurve2276 (f : Row 4) (P Q : Row 3) (r : PrimeSpectrum Jets) : Prop where
  component : r.asIdeal ∈ (liftIdeal f P Q).minimalPrimes
  height : r.asIdeal.height = 3
  heavy : (curveLength2276 : ℕ∞) ≤ liftLength r (liftIdeal f P Q)
  finite : liftLength r (liftIdeal f P Q) < ⊤

private theorem lift_curve_2276 (f : Row 4) (P Q : Row 3) (S : Polynomial Geom)
    (hf : OnFactor f S) (hcurve : HighCurve2276 P Q (lowerPoint S)) :
    ∃ r : PrimeSpectrum Jets, LiftedCurve2276 f P Q r ∧
      r.asIdeal < jetPointIdeal (jetPoint S) := by
  obtain ⟨q, hmin, hht, hy, hweight, _⟩ := hcurve
  obtain ⟨p, hover, hr, hry⟩ := exists_ambient_component hf hmin hy
  let r := PrimeSpectrum.comap (chartMap f) p
  have hc : r.asIdeal.comap lowerInclusion = q.asIdeal := by
    change (p.asIdeal.comap (chartMap f)).comap lowerInclusion = _
    rw [Ideal.comap_comap, chartMap_comp_lower]
    exact hover.over.symm
  obtain ⟨ht, hproper⟩ := ambient_component_height_and_strict hf hht hy hr hry hc
  have ha : (upperPolynomial f).leadingCoeff ≠ 0 :=
    fun h => upperPolynomial_lead_nonzero hf (by rw [h, map_zero])
  exact ⟨r, ⟨hr, ht, hweight.trans (lift_length_ge p rfl ha), lift_length_finite hr⟩, hproper⟩

private theorem sparse_sections_2276 (f : Row 4) (P Q : Row 3)
    (hP : LowerCaps P resultantBox.b resultantBox.j) (hQ : LowerCaps Q resultantBox.b resultantBox.j)
    (R : Finset (PrimeSpectrum Jets)) (hR : ∀ r ∈ R, LiftedCurve2276 f P Q r)
    (H : Shape) (hch : Chamber H ∧ 1 ≤ H.t)
    (cut : PrimeSpectrum Jets → Jets) (points : PrimeSpectrum Jets → Finset JetPoint)
    (hpoints : ∀ r ∈ R, Supported H (cut r) ∧ cut r ∉ r.asIdeal ∧
      ∀ y ∈ points r, r.asIdeal ≤ jetPointIdeal y ∧ MvPolynomial.eval y (cut r) = 0) :
    32 * curveLength2276 * (∑ r ∈ R, (points r).card) ≤
      mixed32 (shape f).chamber resultantBox resultantBox H := by
  classical
  let p := (shape f).chamber
  let J := liftIdeal f P Q
  have hp : Chamber p := shape_chamber f
  have hq : Chamber resultantBox := by constructor <;> decide
  have hopen (r : PrimeSpectrum Jets) (hr : r ∈ R) : ∃ a, CurveOpen J r a :=
    K1_13_7_5_3_2.proof J r (hR r hr).component (hR r hr).height (hR r hr).finite
  let guard (r : PrimeSpectrum Jets) : Jets :=
    if hr : r ∈ R then Classical.choose (hopen r hr) else 0
  have hguard (r : PrimeSpectrum Jets) (hr : r ∈ R) : CurveOpen J r (guard r) := by
    simpa only [guard, dite_eq_left hr] using Classical.choose_spec (hopen r hr)
  obtain ⟨D, selected, hD, hselected⟩ :=
    common_section H (supported_coordinate hch.1 hch.2) R (fun r hr => (hR r hr).height)
      guard (fun r hr => (hguard r hr).1) cut points (fun r hr => hpoints r hr)
  have hdisjoint : (R : Set (PrimeSpectrum Jets)).PairwiseDisjoint selected := by
    intro r hr s hs hrs
    apply Finset.disjoint_left.mpr
    intro y hyr hys
    have hmem : guard r ∈ s.asIdeal :=
      (hguard r hr).2.1 s.asIdeal (hR s hs).component (fun heq => hrs (PrimeSpectrum.ext heq.symm))
    have hcontains := ((hselected s hs).2.1.2 y hys).1
    have heval : MvPolynomial.eval y (guard r) = 0 := RingHom.mem_ker.mp (hcontains hmem)
    exact (hselected r hr).2.2 y hyr heval
  let all := R.biUnion selected
  have hisolated (y : JetPoint) (hy : y ∈ all) :
      IsolatedLengthGE (cutIdeal J D) curveLength2276 y := by
    obtain ⟨r, hr, hyr⟩ := Finset.mem_biUnion.mp hy
    have h := hselected r hr
    obtain ⟨hcontains, hzero⟩ := h.2.1.2 y hyr
    obtain ⟨hmin, hlen⟩ := (hguard r hr).2.2 D h.2.1.1 y hcontains (h.2.2 y hyr) hzero
    exact ⟨hmin, (hR r hr).heavy.trans hlen⟩
  have hbound :=
    sparse_length p resultantBox H hp hq hch.1 (geometricFactor f) (liftRow P) (liftRow Q) D
      (supported_anchor f) (Low2307FatChart.supported_resultant hP)
      (Low2307FatChart.supported_resultant hQ) hD curveLength2276 all hisolated
  rw [mixed_matches K1_13_7_5_3_4.proof hp hq hq hch.1] at hbound
  have hbound_int :
      ((32 * curveLength2276 * all.card : ℕ) : ℤ) ≤
        K1_13.difference (K1_13.difference (K1_13.difference (K1_13.difference K1_13.volume32 p)
          resultantBox) resultantBox) H ⟨0, 0, 0⟩ := by
    apply (Int.cast_le (R := ℝ)).mp
    simpa only [Int.cast_natCast] using hbound
  have hbound_nat : 32 * curveLength2276 * all.card ≤ mixed32 p resultantBox resultantBox H := by
    simpa only [mixed32, Int.toNat_natCast] using Int.toNat_le_toNat hbound_int
  apply le_trans _ hbound_nat
  apply Nat.mul_le_mul_left
  rw [show all.card = ∑ r ∈ R, (selected r).card from Finset.card_biUnion hdisjoint]
  exact Finset.sum_le_sum fun r hr => (hselected r hr).1

private theorem coefficient_fits_2276 (f : Row 4) (ht : (shape f).t = 1) :
    let L := taylorLength
    let H := Low6969Prices.linearChart (shape f).chamber
    GeoFits (toGeneric (K1_13_7_5_2.denominator L f)) H ∧
      ∀ i : Fin L, GeoFits (toGeneric (P0_9_7_3_1.numerator L f i.val)) H := by
  let L := taylorLength
  let p := (shape f).chamber
  have hpt : p.t = 1 := ht
  have hj : 3 ≤ p.j := by
    have h := (shape_chamber f).2
    change 3 * p.t ≤ p.j at h
    omega
  have hb : 1 ≤ p.b := (by omega : 1 ≤ p.j).trans (shape_chamber f).1
  have hbF : MvPolynomial.weightedTotalDegree 1 f ≤ p.b := by
    rw [MvPolynomial.weightedTotalDegree_one]
    exact le_max_left _ _
  have hjF : MvPolynomial.weightedTotalDegree Fin.val f ≤ p.j := by
    rw [← indexDegree_eq]
    exact le_rfl
  let w : Fin 4 → ℕ := Pi.single 3 1
  have hwF : MvPolynomial.weightedTotalDegree w f ≤ 1 := by
    simpa only [w, MvPolynomial.weightedTotalDegree_piSingle, shape] using ht.le
  have hw3 : w 3 = 1 := by decide
  have hshift : ∀ i : Fin 3, w i.succ ≤ w i.castSucc + 1 := by
    intro i; fin_cases i <;> decide
  have hw : ∀ i, w i ≤ 1 := by
    intro i; fin_cases i <;> decide
  have pack (P : Row 4) (hb' : MvPolynomial.weightedTotalDegree 1 P ≤ 1 + L * (p.b - 1))
      (hj' : MvPolynomial.weightedTotalDegree Fin.val P ≤ 3 + L * (p.j - 2))
      (ht' : MvPolynomial.weightedTotalDegree w P ≤ L + 1) :
      GeoFits (toGeneric P) (Low6969Prices.linearChart p) := by
    apply toGeneric_fits
    refine ⟨?_, ?_, ?_⟩
    · change P.totalDegree ≤ max _ _
      exact (by simpa only [MvPolynomial.weightedTotalDegree_one] using hb' :
        P.totalDegree ≤ 1 + L * (p.b - 1)).trans (le_max_left _ _)
    · change K1_13.indexDegree P ≤ _
      rwa [indexDegree_eq]
    · change P.degreeOf 3 ≤ min _ ((3 + L * (p.j - 2)) / 3)
      apply le_min
      · simpa only [w, MvPolynomial.weightedTotalDegree_piSingle] using ht'
      · have h := (top_le_index P).trans hj'
        omega
  constructor
  · apply pack
    · exact (P0_9_7_3_1.denominator_bound L 1 hbF).trans (Nat.le_add_left _ _)
    · have h := P0_9_7_3_1.denominator_bound L Fin.val hjF
      change MvPolynomial.weightedTotalDegree Fin.val (K1_13_7_5_2.denominator L f) ≤ L * (p.j - 3) at h
      exact h.trans ((Nat.mul_le_mul_left _ (by omega : p.j - 3 ≤ p.j - 2)).trans
        (Nat.le_add_left _ _))
    · have h := P0_9_7_3_1.denominator_bound L w hwF
      rw [hw3, Nat.sub_self, Nat.mul_zero] at h
      exact h.trans (Nat.zero_le _)
  · intro i
    apply pack
    · simpa only [Pi.one_apply, add_zero] using
        P0_9_7_3_1.numerator_bound i.isLt.le 1 0 1 (fun _ => by simp) (fun _ => le_rfl) hb hbF
    · have h := P0_9_7_3_1.numerator_bound i.isLt.le Fin.val 1 3 (fun _ => by rfl)
        (fun j : Fin 4 => Nat.le_of_lt_succ j.isLt) hj hjF
      change MvPolynomial.weightedTotalDegree Fin.val (P0_9_7_3_1.numerator L f i.val) ≤
        3 + L * (p.j - 3 + 1) at h
      rwa [show p.j - 3 + 1 = p.j - 2 by omega] at h
    · have h := P0_9_7_3_1.numerator_bound i.isLt.le w 1 1 hshift hw (show w 3 ≤ 1 from hw3.le) hwF
      change MvPolynomial.weightedTotalDegree w (P0_9_7_3_1.numerator L f i.val) ≤ 1 + L
      rw [hw3, Nat.sub_self, zero_add, Nat.mul_one] at h
      omega

private theorem regular_chart_2276 (f : Row 4) (htpos : 0 < (shape f).t) :
    ∃ C : ValueChart (fatChart (shape f)),
      ∀ S : Polynomial K, S.natDegree ≤ physicalDegree → OnFactor f (extend S) →
        RegularAt f (extend S) → C.recovers S := by
  by_cases ht : (shape f).t = 1
  · unfold fatChart; rw [ite_eq_left ht]
    obtain ⟨hD, hN⟩ := coefficient_fits_2276 f ht
    obtain ⟨C, hC⟩ := P0_9_7_3_1.values_of_coefficients _ _ hD hN
    have hchar : taylorLength < K1.p := by decide
    exact ⟨C, fun S hS hon hr =>
      hC S (Nat.lt_succ_of_le hS) (P0_9_7_3_1.coefficients_recover hchar ht (extend S) hon.1 hr)⟩
  · unfold fatChart; rw [ite_eq_right ht]
    let M := taylorLength
    let L := M + 4
    have hchar : M < K1.p := by decide
    have horder (j : Fin M) : j.val ≤ L := j.isLt.le.trans (Nat.le_add_right _ _)
    obtain ⟨hD, hN⟩ := P0_9_7_3_2.coefficients_fit L f (shape f).chamber
      ⟨le_max_left _ _, le_rfl, le_rfl⟩ (shape_chamber f) htpos
    obtain ⟨C, hC⟩ := P0_9_7_3_1.values_of_coefficients (toGeneric (K1_13_7_1.denominator L f))
      (fun j : Fin M => toGeneric (P0_9_7_3_2.coefficientNumerator L f j.val))
      hD (fun j => hN j.val (horder j))
    refine ⟨C, fun S hS hon hr => ?_⟩
    obtain ⟨hne, hcoeff⟩ := P0_9_7_3_2.coefficients_recover L f (extend S) hon.1 hr
    exact hC S (Nat.lt_succ_of_le hS) ⟨hne, fun j => hcoeff j.val (horder j) (j.isLt.trans hchar)⟩

private theorem fat_chamber_2276 (p : Shape) : Chamber (fatChart p) := by
  unfold fatChart
  split
  · let j := 3 + taylorLength * (p.chamber.j - 2)
    refine ⟨le_max_right _ _, ?_⟩
    change 3 * min (taylorLength + 1) (j / 3) ≤ j
    have hj := min_le_right (taylorLength + 1) (j / 3)
    omega
  · exact chart_chamber _ _

private theorem fat_top_2276 (p : Shape) : 1 ≤ (fatChart p).t := by
  unfold fatChart
  split
  · change 1 ≤ min (taylorLength + 1) ((3 + taylorLength * (p.chamber.j - 2)) / 3)
    exact le_min (by omega) (by omega)
  · let L := taylorLength + 4
    change 1 ≤ min (2 * L * (p.chamber.t - 1) + L + 1)
      ((2 * L * (p.chamber.j - 3) + L + 3) / 3)
    exact le_min (by omega) (by omega)

private theorem choose_section_2276 {w Γ s} (hm : Messages2276 w Γ s) {H : Shape}
    (C : ValueChart H) (hC : ∀ γ ∈ Γ, C.recovers (s γ)) {r : PrimeSpectrum Jets}
    (hr : ∀ γ ∈ Γ, r.asIdeal ≤ jetPointIdeal (jetPoint (extend (s γ)))) :
    ∃ (F : Jets) (selected : Finset JetPoint), Supported H F ∧ F ∉ r.asIdeal ∧
      (∀ y ∈ selected, r.asIdeal ≤ jetPointIdeal y ∧ MvPolynomial.eval y F = 0) ∧
      gap2276 * Γ.card ≤ err2276 * selected.card + gap2276 := by
  classical
  let proper := (univ : Finset I).filter (fun i => ∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i)
  let hits (i : I) := Γ.filter (fun γ => (s γ).eval (node i) = w i)
  by_cases h : proper.Nonempty
  · obtain ⟨i, hi, hmax⟩ := proper.exists_max_image (fun i => (hits i).card) h
    let F : Jets := C.numerator i - MvPolynomial.C (constantCoeff (w i)) * C.denominator
    let toPoint (γ : K) := jetPoint (extend (s γ))
    let selected := (hits i).image toPoint
    have hcard : selected.card = (hits i).card := Finset.card_image_of_injOn (by
      intro a ha b hb hab
      exact hm.distinct (filter_subset _ _ ha) (filter_subset _ _ hb)
        (Polynomial.map_injective embed embed.injective (jetPoint_injective hab)))
    refine ⟨F, selected, chart_section C i (w i), ?_, ?_, ?_⟩
    · intro hF
      obtain ⟨γ, hγ, hne⟩ := (mem_filter.mp hi).2
      exact hne ((eval_chart_section (hC γ hγ) i (w i)).mp (RingHom.mem_ker.mp (hr γ hγ hF)))
    · intro y hy
      obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hy
      exact ⟨hr γ (mem_filter.mp hγ).1,
        (eval_chart_section (hC γ (mem_filter.mp hγ).1) i (w i)).mpr (mem_filter.mp hγ).2⟩
    · rw [hcard]
      exact section_capacity_2276 hm _ (fun j hj => hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩))
  · refine ⟨1, ∅, ?_, r.isPrime.one_notMem, by simp, ?_⟩
    · simpa only [map_one] using supported_C H 1
    · exact section_capacity_2276 hm 0 (fun i hi =>
        (h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).elim)

private theorem high_curve_bound_2276 {w Γ s} (hm : Messages2276 w Γ s) (f : Row 4)
    (hf : SmallFactor2276 f)
    (hOn : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ RegularAt f (extend (s γ)))
    (P Q : Row 3)
    (hbP : LowerCaps P resultantBox.b resultantBox.j)
    (hbQ : LowerCaps Q resultantBox.b resultantBox.j)
    (hHigh : ∀ γ ∈ Γ, HighCurve2276 P Q (lowerPoint (extend (s γ)))) :
    Γ.card ≤ highCurvePrice2276 (shape f) := by
  classical
  have hlift (γ : K) (hγ : γ ∈ Γ) :=
    lift_curve_2276 f P Q (extend (s γ)) (hOn γ hγ).1 (hHigh γ hγ)
  choose lift hLift hPoint using hlift
  let R := Γ.attach.image (fun γ : {a // a ∈ Γ} => lift γ.val γ.property)
  let piece (r : PrimeSpectrum Jets) := Γ.filter (fun γ =>
    r.asIdeal ≤ jetPointIdeal (jetPoint (extend (s γ))))
  have hR (r : PrimeSpectrum Jets) (hr : r ∈ R) :
      LiftedCurve2276 f P Q r ∧
        ∃ γ ∈ Γ, r.asIdeal < jetPointIdeal (jetPoint (extend (s γ))) := by
    obtain ⟨γ, _, rfl⟩ := mem_image.mp hr
    exact ⟨hLift γ.val γ.property, γ.val, γ.property, hPoint γ.val γ.property⟩
  have hcover : Γ.card ≤ ∑ r ∈ R, (piece r).card := by
    refine (card_le_card (t := R.biUnion piece) ?_).trans card_biUnion_le
    intro γ hγ
    exact mem_biUnion.mpr ⟨lift γ hγ, mem_image.mpr ⟨Subtype.mk γ hγ, mem_attach _ _, rfl⟩,
      mem_filter.mpr ⟨hγ, (hPoint γ hγ).le⟩⟩
  obtain ⟨C, hC⟩ := regular_chart_2276 f hf.2.1
  have hsections (r : PrimeSpectrum Jets) :
      ∃ (F : Jets) (selected : Finset JetPoint), Supported (fatChart (shape f)) F ∧ F ∉ r.asIdeal ∧
        (∀ y ∈ selected, r.asIdeal ≤ jetPointIdeal y ∧ MvPolynomial.eval y F = 0) ∧
        gap2276 * (piece r).card ≤ err2276 * selected.card + gap2276 :=
    choose_section_2276 (hm.mono (filter_subset _ _)) C
      (fun γ hγ => hC (s γ) (hm.degree_le_70 (mem_filter.mp hγ).1)
        (hOn γ (mem_filter.mp hγ).1).1 (hOn γ (mem_filter.mp hγ).1).2)
      (fun _ hγ => (mem_filter.mp hγ).2)
  choose cut selected hCut hProper hY hFee using hsections
  have hDegree := sparse_sections_2276 f P Q hbP hbQ R (fun r hr => (hR r hr).1)
    (fatChart (shape f)) ⟨fat_chamber_2276 (shape f), fat_top_2276 (shape f)⟩
    cut selected (fun r _ => ⟨hCut r, hProper r, hY r⟩)
  have hlinear (r : PrimeSpectrum Jets) : ∃ (F : Jets) (singlePoint : Finset JetPoint),
      (r ∈ R → Supported (shape f).chamber F ∧ F ∉ r.asIdeal ∧
        ∀ y ∈ singlePoint, r.asIdeal ≤ jetPointIdeal y ∧ MvPolynomial.eval y F = 0) ∧
      (r ∈ R → singlePoint.card = 1) := by
    by_cases hr : r ∈ R
    · obtain ⟨γ, _, hpoint⟩ := (hR r hr).2
      obtain ⟨F, hF, hproper, hmem, hzero⟩ := choose_linear_cut hf.2.1 hpoint
      exact ⟨F, {jetPoint (extend (s γ))}, fun _ => ⟨hF, hproper, by simpa using And.intro hmem hzero⟩,
        fun _ => by simp⟩
    · exact ⟨0, ∅, fun h => (hr h).elim, fun h => (hr h).elim⟩
  choose linear singlePoint hLinear hOne using hlinear
  have hCount := sparse_sections_2276 f P Q hbP hbQ R (fun r hr => (hR r hr).1)
    (shape f).chamber ⟨shape_chamber f, hf.2.1⟩ linear singlePoint hLinear
  rw [sum_congr rfl hOne, sum_const, smul_eq_mul, Nat.mul_one] at hCount
  have hsum : gap2276 * Γ.card ≤
      err2276 * (∑ r ∈ R, (selected r).card) + gap2276 * R.card := calc
    gap2276 * Γ.card ≤ gap2276 * (∑ r ∈ R, (piece r).card) := Nat.mul_le_mul_left _ hcover
    _ = ∑ r ∈ R, gap2276 * (piece r).card := mul_sum ..
    _ ≤ ∑ r ∈ R, (err2276 * (selected r).card + gap2276) := sum_le_sum fun r _ => hFee r
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, Nat.mul_comm R.card]
  have hmul : (32 * gap2276 * curveLength2276) * Γ.card ≤
      err2276 * mixed32 (shape f).chamber resultantBox resultantBox (fatChart (shape f)) +
        gap2276 * mixed32 (shape f).chamber resultantBox resultantBox (shape f).chamber := by
    calc
      (32 * gap2276 * curveLength2276) * Γ.card
          = (32 * curveLength2276) * (gap2276 * Γ.card) := by ring
      _ ≤ (32 * curveLength2276) * (err2276 * (∑ r ∈ R, (selected r).card) + gap2276 * R.card) :=
        Nat.mul_le_mul_left _ hsum
      _ = err2276 * (32 * curveLength2276 * ∑ r ∈ R, (selected r).card) +
            gap2276 * (32 * curveLength2276 * R.card) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ hDegree) (Nat.mul_le_mul_left _ hCount)
  have hmul' : (32 * gap2276 * curveLength2276Pub) * Γ.card ≤
      (32 * gap2276 * curveLength2276) * Γ.card :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide : curveLength2276Pub ≤ curveLength2276))
  exact le_ceilDiv_of_mul_le (by decide : 0 < 32 * gap2276 * curveLength2276Pub) (hmul'.trans hmul)

end HighCurveStratum2276

/-! ### Complete Unscaled Fat-Factor Pricing Theorem for `Messages2276` -/

theorem fat_price_2276_plus_book {w Γ s} (hmsg : Messages2276 w Γ s) (f : Row 4) (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, OnFactor f (extend (s γ))) (helig : FatEligible (shape f))
    (E : Low6969Prices.FatEquations) (hE : ∀ γ ∈ Γ, Holds2276 E (extend (s γ))) :
    Γ.card + 59600 ≤ fatPrice2276 (shape f) := by
  classical
  obtain ⟨D, P, Q, hD, hDb, hPb, hQb, hpq, hres⟩ := buy_divisors_2276 E
  obtain ⟨R, hRb, hstrata⟩ := residual_strata_2276 P Q hpq hPb hQb
  let S : K → Polynomial Geom := fun γ => extend (s γ)
  let singular := Γ.filter (fun γ => ¬ RegularAt f (S γ))
  let divisors := Γ.filter (fun γ => RegularAt f (S γ) ∧ atJet D (S γ) = 0)
  let curves := Γ.filter (fun γ => RegularAt f (S γ) ∧ HighCurve2276 P Q (lowerPoint (S γ)))
  let isolated := Γ.filter (fun γ => IsolatedFat2276 P Q R (lowerPoint (S γ)))
  have hsingular : singular.card ≤ singularPrice2276 (shape f) :=
    singular_bound_2276 (hmsg.mono (Finset.filter_subset _ _)) f hf helig
      (fun γ hγ => ⟨hon γ (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩)
  have hdivisors : divisors.card ≤ hypersurfacePrice2276 (shape f) :=
    divisor_bound_2276 (hmsg.mono (Finset.filter_subset _ _)) f hf
      (fun γ hγ => ⟨hon γ (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2.1⟩)
      D hD hDb (fun _ hγ => (Finset.mem_filter.mp hγ).2.2)
  have hcurves : curves.card ≤ highCurvePrice2276 (shape f) :=
    high_curve_bound_2276 (hmsg.mono (Finset.filter_subset _ _)) f hf
      (fun γ hγ => ⟨hon γ (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2.1⟩)
      P Q hPb hQb (fun _ hγ => (Finset.mem_filter.mp hγ).2.2)
  have hisolated : isolated.card + 59600 ≤ isolatedPrice2276 := by
    let points := isolated.image (fun γ => lowerPoint (S γ))
    have hinj : Set.InjOn (fun γ => lowerPoint (S γ)) (isolated : Set K) := by
      intro a ha b hb hab
      exact hmsg.distinct (Finset.filter_subset _ _ ha) (Finset.filter_subset _ _ hb)
        (Polynomial.map_injective embed embed.injective (lowerPoint_injective hab))
    have hcard : points.card = isolated.card := Finset.card_image_of_injOn hinj
    rw [← hcard]
    apply isolated_bound_2276 P Q R hPb hQb hRb points
    intro y hy
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hγ).2
  have hcover : Γ ⊆ divisors ∪ singular ∪ curves ∪ isolated := by
    intro γ hγ
    by_cases hr : RegularAt f (S γ)
    · rcases hres (S γ) (hE γ hγ) with hd | ⟨hp, hq⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hr, hd⟩)))
      · rcases hstrata (S γ) hp hq with hc | hi
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hγ, hr, hc⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hi⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hr⟩)))
  have hcard : Γ.card ≤ divisors.card + singular.card + curves.card + isolated.card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  unfold fatPrice2276
  omega

theorem fat_price_2276 {w Γ s} (hmsg : Messages2276 w Γ s) (f : Row 4) (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, OnFactor f (extend (s γ))) (helig : FatEligible (shape f))
    (E : Low6969Prices.FatEquations) (hE : ∀ γ ∈ Γ, Holds2276 E (extend (s γ))) :
    Γ.card ≤ fatPrice2276 (shape f) :=
  (Nat.le_add_right _ 59600).trans (fat_price_2276_plus_book hmsg f hf hon helig E hE)

end
end Koala6974.Left2276Fat
