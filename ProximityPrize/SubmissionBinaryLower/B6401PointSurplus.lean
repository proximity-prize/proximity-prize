import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import ProximityPrize.SubmissionBinaryLower.B6401ResultantOrd
import ProximityPrize.SubmissionBinaryLower.B6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.B6401FarkasVerifier
import ProximityPrize.SubmissionBinaryLower.B6401HybridP64
import ProximityPrize.SubmissionBinaryLower.B6401IntFarkas
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
import ProximityPrize.SubmissionBinaryLower.B6401SmallAlg
import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
import ProximityPrize.SubmissionBinaryLower.B6401QuotBridge
import ProximityPrize.SubmissionBinaryLower.B6401ListAndMCA
import Mathlib.Tactic

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

/-!
# Exact Local Orders, Global Resultant Non-Vanishing, & Single-Point Surplus (`B6401PointSurplus`)

Provides the foundation for `B6401FactorBound`:
1. Fast `decide` side-bounds on certificate tables (`certsT1_linear_caps`, `*_ms_bound`).
2. Left-inverse local hom `invLocalHom`, unconditional `localShift_ne_zero`, and exact `(t, w)`-order `exactTwOrd`.
3. Monotonicity of `resOrdWeighted2Fast`, `resOrdExact`, `t3Vrf0Ord`, `t3_2BVrf0Sub`.
4. Global resultant non-vanishing over `Fld[Z][X]` (`resY_f0_f1_ne_zero_of_irred_deg1`,
   `exists_t_resY_ne_zero_of_irred_deg2`) and `evalZ` root counting.
5. Single-point surplus theorems `t1_surplus_of_point` (Table 1) and `t23_surplus_of_point`
   (Tables 2, 3, 2A, and 2B).
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6401PointSurplus

open Polynomial B6401Params B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6401KerD2 B6401FarkasVerifier B6401HybridP64 B6401IntFarkas B6401IntSmallCerts
open B6401SmallAlg B6401ResLineOrd B6401QuotBridge B6401ListAndMCA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

/-! ### Part 1: Inverse Local Hom, `exactTwOrd`, & Monotonicity -/

private lemma char2_inv_w {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x0 y0 xv yv rv : R) :
    y0 + x0 * rv + (yv + y0 + (xv + x0) * rv) = yv + xv * rv := by
  linear_combination (y0 + x0 * rv) * h2

private lemma char2_inv_t {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x0 xv : R) :
    x0 ^ 2 + (xv ^ 2 + x0 ^ 2) = xv ^ 2 := by
  linear_combination x0 ^ 2 * h2

private lemma char2_inv_u {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x0 y0 xv yv rv : R) :
    y0 ^ 2 + ((yv + y0 + (xv + x0) * rv) ^ 2 + (xv ^ 2 + x0 ^ 2) * rv ^ 2) = yv ^ 2 := by
  linear_combination (y0 ^ 2 + yv * y0 + (yv + y0) * (xv + x0) * rv + (xv ^ 2 + xv * x0 + x0 ^ 2) * rv ^ 2) * h2

/-- Left-inverse ring hom `LocalPoly A →+* ContactPoly A` to `kerDLocalPoly x0 y0` in char 2. -/
noncomputable def invLocalHom {A : Type*} [CommRing A] (x0 y0 : A) :
    LocalPoly A →+* ContactPoly A :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C)) cR)
      (cY + cC y0 + (cX + cC x0) * cR))
    (cX ^ 2 + cC (x0 ^ 2))

lemma invLocalHom_locC {A : Type*} [CommRing A] (x0 y0 c : A) :
    invLocalHom x0 y0 (locC c) = cC c := by
  simp [invLocalHom, locC, cC]

lemma invLocalHom_kerDLocalPoly {A : Type*} [CommRing A] [CharP A 2] (x0 y0 : A)
    (e : ℕ × ℕ × ℕ × ℕ) :
    invLocalHom x0 y0 (kerDLocalPoly x0 y0 e) = kerDBasisPoly e := by
  have h2C : (2 : ContactPoly A) = 0 := by
    have h2A : (2 : A) = 0 := CharTwo.two_eq_zero
    have h1 : (2 : ContactPoly A) = cC (2 : A) := by
      unfold cC; simp [show (2 : A) = 1 + 1 by norm_num, show (2 : ContactPoly A) = 1 + 1 by norm_num]
    rw [h1, h2A]; simp [cC]
  have hR : invLocalHom x0 y0 locR = cR := by simp [invLocalHom, locR]
  have hW : invLocalHom x0 y0 locW = cY + cC y0 + (cX + cC x0) * cR := by simp [invLocalHom, locW]
  have hT : invLocalHom x0 y0 locT = cX ^ 2 + cC (x0 ^ 2) := by simp [invLocalHom, locT]
  have hU : invLocalHom x0 y0 localU =
      (cY + cC y0 + (cX + cC x0) * cR) ^ 2 + (cX ^ 2 + cC (x0 ^ 2)) * cR ^ 2 := by
    unfold localU; rw [map_add, map_pow, map_mul, map_pow, hW, hT, hR]
  unfold kerDLocalPoly kerDBasisPoly
  simp only [map_mul, map_pow, map_add, invLocalHom_locC, hR, hW, hT, hU]
  have hw : cC y0 + cC x0 * cR + (cY + cC y0 + (cX + cC x0) * cR) = cY + cX * cR :=
    char2_inv_w h2C (cC x0) (cC y0) cX cY cR
  have ht : cC (x0 ^ 2) + (cX ^ 2 + cC (x0 ^ 2)) = cX ^ 2 := by
    have : cC (x0 ^ 2) = cC x0 ^ 2 := by unfold cC; simp [map_pow]
    rw [this]; exact char2_inv_t h2C (cC x0) cX
  have hu : cC (y0 ^ 2) + ((cY + cC y0 + (cX + cC x0) * cR) ^ 2 + (cX ^ 2 + cC (x0 ^ 2)) * cR ^ 2) = cY ^ 2 := by
    have hx : cC (x0 ^ 2) = cC x0 ^ 2 := by unfold cC; simp [map_pow]
    have hy : cC (y0 ^ 2) = cC y0 ^ 2 := by unfold cC; simp [map_pow]
    rw [hx, hy]; exact char2_inv_u h2C (cC x0) (cC y0) cX cY cR
  rw [hw, ht, hu]

theorem localShift_ne_zero {A : Type*} [CommRing A] [CharP A 2] {wY W d : ℕ}
    (x0 y0 : A) (f_coord : KerDIdx wY W d → A)
    (hFne : (∑ e : KerDIdx wY W d, cC (f_coord e) * kerDBasisPoly e.1) ≠ 0) :
    (∑ e : KerDIdx wY W d, locC (f_coord e) * kerDLocalPoly x0 y0 e.1) ≠ 0 := by
  intro h0
  apply hFne
  have h1 := congrArg (invLocalHom x0 y0) h0
  rw [map_sum, map_zero] at h1
  convert h1 using 1
  apply Finset.sum_congr rfl; intro e _
  rw [map_mul, invLocalHom_locC, invLocalHom_kerDLocalPoly]

/-- Exact `(t, w)`-valuation of any `L : LocalPoly A` (exact whenever `L ≠ 0`). -/
noncomputable def exactTwOrd {A : Type*} [CommRing A] (L : LocalPoly A) : ℕ := by
  classical
  exact if h : ∃ n, ∃ p q, p + q = n ∧ twCoeff L p q ≠ 0 then Nat.find h else 0

lemma exists_twCoeff_ne_zero_of_ne_zero {A : Type*} [CommRing A] {L : LocalPoly A} (hL : L ≠ 0) :
    ∃ n, ∃ p q, p + q = n ∧ twCoeff L p q ≠ 0 := by
  have hp : ∃ p, L.coeff p ≠ 0 := by
    by_contra hall; push Not at hall; apply hL; rw [Polynomial.ext_iff]; intro p; exact hall p
  obtain ⟨p, hp⟩ := hp
  have hq : ∃ q, (L.coeff p).coeff q ≠ 0 := by
    by_contra hall; push Not at hall; apply hp; rw [Polynomial.ext_iff]; intro q; exact hall q
  obtain ⟨q, hq⟩ := hq
  exact ⟨p + q, p, q, rfl, hq⟩

theorem twOrdGE_exactTwOrd {A : Type*} [CommRing A] {L : LocalPoly A} (hL : L ≠ 0) :
    twOrdGE L (exactTwOrd L) := by
  classical
  have hex := exists_twCoeff_ne_zero_of_ne_zero hL
  unfold exactTwOrd; rw [dif_pos hex]
  intro p q hpq
  by_contra hnz
  exact Nat.find_min hex hpq ⟨p, q, rfl, hnz⟩

theorem exists_twCoeff_exactTwOrd {A : Type*} [CommRing A] {L : LocalPoly A} (hL : L ≠ 0) :
    ∃ p q, p + q = exactTwOrd L ∧ twCoeff L p q ≠ 0 := by
  classical
  have hex := exists_twCoeff_ne_zero_of_ne_zero hL
  unfold exactTwOrd; rw [dif_pos hex]
  exact Nat.find_spec hex

lemma twOrdGE_evalZLocal_sum {F : Type*} [Field F] {wY W d k : ℕ}
    (x0 : F) (y0 : Polynomial F) (f_coord : KerDIdx wY W d → Polynomial F) (z : F)
    (h : twOrdGE (∑ e : KerDIdx wY W d, locC (f_coord e) * kerDLocalPoly (C x0) y0 e.1) k) :
    twOrdGE (∑ e : KerDIdx wY W d, locC ((f_coord e).eval z) * kerDLocalPoly x0 (y0.eval z) e.1) k := by
  have hev := twOrdGE_evalZLocal h z
  have hsum : evalZLocal (∑ e : KerDIdx wY W d, locC (f_coord e) * kerDLocalPoly (C x0) y0 e.1) z =
      ∑ e : KerDIdx wY W d, locC ((f_coord e).eval z) * kerDLocalPoly x0 (y0.eval z) e.1 := by
    unfold evalZLocal; simp only [Polynomial.map_sum]
    apply Finset.sum_congr rfl; intro e _
    change evalZLocal (locC (f_coord e) * kerDLocalPoly (C x0) y0 e.1) z = _
    rw [evalZLocal_mul, evalZLocal_locC, evalZLocal_kerDLocalPoly]
  rwa [hsum] at hev

lemma evalZContact_sum_kerD {F : Type*} [Field F] {wY W d : ℕ}
    (f_coord : KerDIdx wY W d → Polynomial F) (z : F) :
    evalZContact (∑ e : KerDIdx wY W d, cC (f_coord e) * kerDBasisPoly e.1) z =
      ∑ e : KerDIdx wY W d, cC ((f_coord e).eval z) * kerDBasisPoly e.1 := by
  unfold evalZContact; simp only [Polynomial.map_sum]
  apply Finset.sum_congr rfl; intro e _
  change evalZContact (cC (f_coord e) * kerDBasisPoly e.1) z = _
  rw [show evalZContact (cC (f_coord e) * kerDBasisPoly e.1) z =
      evalZContact (cC (f_coord e)) z * evalZContact (kerDBasisPoly e.1) z
      from by unfold evalZContact; simp [Polynomial.map_mul],
    evalZContact_cC, evalZContact_kerDBasisPoly]

lemma resOrdWeighted2Fast_mono_mg_step (df mf dg mg : ℕ) :
    resOrdWeighted2Fast df mf dg mg ≤ resOrdWeighted2Fast df mf dg (mg + 1) := by
  unfold resOrdWeighted2Fast
  by_cases hdf : df = 0
  · subst hdf; simp
  by_cases hdg : dg = 0
  · subst hdg; simp only [zero_mul, Nat.zero_eq, beq_self_eq_true, Bool.or_true, ↓reduceIte,
      Nat.min_zero, Nat.not_lt_zero, Bool.and_false, Nat.sub_zero, add_zero, zero_add]
    split_ifs <;> nlinarith
  have hdf_b : (df == 0) = false := beq_false_of_ne hdf
  have hdg_b : (dg == 0) = false := beq_false_of_ne hdg
  simp only [hdf_b, hdg_b, Bool.false_eq_true, ↓reduceIte]
  set k := df * dg
  set a2 := dg * min df (mf / 2)
  set a1 := if mf % 2 == 1 && mf / 2 < df then dg else 0
  set b2 := df * min dg (mg / 2)
  set b1 := if mg % 2 == 1 && mg / 2 < dg then df else 0
  set b2' := df * min dg ((mg + 1) / 2)
  set b1' := if (mg + 1) % 2 == 1 && (mg + 1) / 2 < dg then df else 0
  have hstep : (b2' = b2 ∧ b1' ≤ b1 + df) ∨ (b2' = b2 + df ∧ b1 = df ∧ b1' = 0) := by
    by_cases hev : mg % 2 = 0
    · left
      have hd : (mg + 1) / 2 = mg / 2 := by omega
      dsimp only [b2', b2, b1', b1]; rw [hd]
      refine ⟨rfl, ?_⟩
      split_ifs <;> omega
    · have hodd : mg % 2 = 1 := by omega
      have hd : (mg + 1) / 2 = mg / 2 + 1 := by omega
      have hev1 : (mg + 1) % 2 = 0 := by omega
      by_cases hlt : mg / 2 < dg
      · right
        have hm1 : min dg (mg / 2) = mg / 2 := Nat.min_eq_right (by omega)
        have hm2 : min dg ((mg + 1) / 2) = mg / 2 + 1 := by rw [hd]; exact Nat.min_eq_right (by omega)
        dsimp only [b2', b2, b1', b1]
        rw [hm1, hm2]
        have h1 : ((mg % 2 == 1 && mg / 2 < dg) : Bool) = true := by simp [hodd, hlt]
        have h2 : (((mg + 1) % 2 == 1 && (mg + 1) / 2 < dg) : Bool) = false := by simp [hev1]
        rw [if_pos h1, if_neg (by simp [h2])]
        exact ⟨by ring, rfl, rfl⟩
      · left
        have hm1 : min dg (mg / 2) = dg := Nat.min_eq_left (by omega)
        have hm2 : min dg ((mg + 1) / 2) = dg := by rw [hd]; exact Nat.min_eq_left (by omega)
        dsimp only [b2', b2, b1', b1]
        rw [hm1, hm2]
        have h2 : (((mg + 1) % 2 == 1 && (mg + 1) / 2 < dg) : Bool) = false := by simp [hev1]
        rw [if_neg (by simp [h2])]
        exact ⟨rfl, by omega⟩
  set t2 := min k (a2 + b2)
  set t1 := min (k - t2) (a1 + b1)
  set t2' := min k (a2 + b2')
  set t1' := min (k - t2') (a1 + b1')
  have hgain : 2 * t2' + t1' ≤ 2 * t2 + t1 + df := by
    rcases hstep with ⟨h2eq, h1le⟩ | ⟨h2eq, hb1, hb1'⟩
    · have ht2 : t2' = t2 := by dsimp [t2', t2]; rw [h2eq]
      rw [ht2]; dsimp only [t1', t1]; omega
    · by_cases hfull : k ≤ a2 + b2
      · have h1 : t2 = k := Nat.min_eq_left hfull
        have h2 : t2' = k := Nat.min_eq_left (by omega)
        have h3 : t1 = 0 := by dsimp [t1]; rw [h1]; simp
        have h4 : t1' = 0 := by dsimp [t1']; rw [h2]; simp
        omega
      · have h1 : t2 = a2 + b2 := Nat.min_eq_right (by omega)
        have ht2_ge : t2 ≤ t2' := by dsimp [t2', t2]; rw [h2eq]; omega
        have ht2_le : t2' ≤ t2 + df := by dsimp [t2', t2]; rw [h2eq]; omega
        dsimp only [t1', t1]
        rw [hb1, hb1', add_zero]
        omega
  have hmul : df * (mg + 1) = df * mg + df := by ring
  rw [hmul]; omega

theorem resOrdWeighted2Fast_mono_mg (df mf dg : ℕ) {mg1 mg2 : ℕ} (h : mg1 ≤ mg2) :
    resOrdWeighted2Fast df mf dg mg1 ≤ resOrdWeighted2Fast df mf dg mg2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (resOrdWeighted2Fast_mono_mg_step df mf dg _)

theorem resOrdExact_mono_mg (df mf dg : ℕ) {mg1 mg2 : ℕ} (h : mg1 ≤ mg2) :
    resOrdExact df mf dg mg1 ≤ resOrdExact df mf dg mg2 := by
  unfold resOrdExact
  split_ifs with h1 h2
  · exact le_rfl
  · exact Nat.mul_le_mul_left df h
  · have hstep : ∀ a b : ℕ, a ≤ b → df * a + (df - mf) * (dg - a) ≤ df * b + (df - mf) * (dg - b) := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | @step m _ ih =>
          refine ih.trans ?_
          have hle : df - mf ≤ df := Nat.sub_le _ _
          by_cases hmd : m < dg
          · have hsub : dg - m = (dg - (m + 1)) + 1 := by omega
            rw [Nat.succ_eq_add_one, hsub, mul_add, mul_one, mul_add, mul_one]; omega
          · have h0 : dg - m = 0 := by omega
            have h0' : dg - (m + 1) = 0 := by omega
            rw [Nat.succ_eq_add_one, h0, h0', mul_zero, add_zero, add_zero]; nlinarith
    have := hstep mg1 mg2 h; omega

private lemma foldl_min_le_foldl_min {α : Type*} (f g : α → ℕ) (l : List α)
    (hfg : ∀ x ∈ l, f x ≤ g x) (a b : ℕ) (hab : a ≤ b) :
    (l.map f).foldl Nat.min a ≤ (l.map g).foldl Nat.min b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons]
      exact ih (fun y hy => hfg y (List.mem_cons_of_mem _ hy)) _ _
        (min_le_min hab (hfg x List.mem_cons_self))

private lemma foldl_min_le_mem {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) (x : α) (hx : x ∈ l) :
    l.foldl (fun acc y => Nat.min acc (f y)) init ≤ f x := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
      simp only [List.foldl_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | ht
      · have hle : ∀ (l' : List α) (z : ℕ), l'.foldl (fun acc y => Nat.min acc (f y)) z ≤ z := by
          intro l'; induction l' with
          | nil => intro _; exact le_rfl
          | cons b bs ih' => intro z; simp only [List.foldl_cons]; exact (ih' _).trans (Nat.min_le_left _ _)
        exact (hle t _).trans (Nat.min_le_right _ _)
      · exact ih _ ht

private lemma foldl_map_min_le_mem {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) (x : α) (hx : x ∈ l) :
    (l.map f).foldl Nat.min init ≤ f x := by
  have hrew : ∀ (l' : List α) (z : ℕ), (l'.map f).foldl Nat.min z = l'.foldl (fun acc y => Nat.min acc (f y)) z := by
    intro l'; induction l' with
    | nil => intro _; rfl
    | cons a t ih => intro z; simp only [List.map_cons, List.foldl_cons]; exact ih _
  rw [hrew]; exact foldl_min_le_mem f l init x hx

theorem t3_2BVrf0Sub_mono (dSub k : ℕ) {r1 r2 : ℕ} (h : r1 ≤ r2) :
    t3_2BVrf0Sub dSub k r1 ≤ t3_2BVrf0Sub dSub k r2 := by
  unfold t3_2BVrf0Sub
  split_ifs
  · exact le_rfl
  · apply max_le_max
    · exact Nat.sub_le_sub_right (resOrdWeighted2Fast_mono_mg 11 (4 * k + 4) (dSub / 2) h) _
    · exact foldl_min_le_foldl_min _ _ _
        (fun d0 _ => Nat.add_le_add (resOrdExact_mono_mg d0 (2 * k - 2) dSub h)
          (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)))
        _ _ (Nat.add_le_add (resOrdExact_mono_mg 0 (2 * k - 2) dSub h)
          (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)))

theorem t3Vrf0Ord_mono_std (mode dg dStarEff k : ℕ) (hmode : mode ≠ 3) {r1 r2 : ℕ} (h : r1 ≤ r2) :
    t3Vrf0Ord mode dg dStarEff k r1 ≤ t3Vrf0Ord mode dg dStarEff k r2 := by
  unfold t3Vrf0Ord
  have hm3 : (mode == 3) = false := beq_false_of_ne hmode
  simp only [hm3, Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · exact le_rfl
  · apply max_le_max
    · exact Nat.sub_le_sub_right (resOrdWeighted2Fast_mono_mg dStarEff (4 * k + 4) (dg / 2) h) _
    · exact foldl_min_le_foldl_min _ _ _
        (fun d0 _ => Nat.add_le_add (resOrdExact_mono_mg d0 (2 * k - 2) dg h)
          (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)))
        _ _ (Nat.add_le_add (resOrdExact_mono_mg 0 (2 * k - 2) dg h)
          (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)))
  · exact Nat.sub_le_sub_right (resOrdWeighted2Fast_mono_mg dStarEff (4 * k + 4) (dg / 2) h) _

theorem t3Vrf0Ord_mode3_le_min_two_mul (dg dStarEff k r_true : ℕ) :
    t3Vrf0Ord 3 dg dStarEff k (min (2 * k) r_true) ≤ t3Vrf0Ord 3 dg dStarEff k r_true := by
  by_cases hle : r_true ≤ 2 * k
  · rw [Nat.min_eq_right hle]
  · rw [Nat.min_eq_left (le_of_not_ge hle)]
    by_cases hk0 : k = 0
    · subst hk0; simp [t3Vrf0Ord]
    have hk0b : (k == 0) = false := beq_false_of_ne hk0
    unfold t3Vrf0Ord
    simp only [hk0b, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    let evalRq (tot rq : ℕ) : ℕ :=
      let rre := tot - rq
      let vk := (2 * resOrdWeighted2Fast (dStarEff / 2) (2 * k + 2) (dg / 2) rre - 2 * dg) + dStarEff * rq
      let vp0 := resOrdExact 0 (2 * k - 2) dg rre + dStarEff * (rre - dg)
      let vp := ((List.range (dStarEff + 1)).map (fun d0 =>
        resOrdExact d0 (2 * k - 2) dg rre + (dStarEff - d0) * (rre - dg))).foldl Nat.min vp0 + dStarEff * rq
      max vk vp
    have hmono_eval : ∀ rq1 rre1 rq2 rre2, rq1 ≤ rq2 → rre1 ≤ rre2 →
        evalRq (rq1 + rre1) rq1 ≤ evalRq (rq2 + rre2) rq2 := by
      intro rq1 rre1 rq2 rre2 hq hr
      dsimp only [evalRq]
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      apply max_le_max
      · exact Nat.add_le_add
          (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (resOrdWeighted2Fast_mono_mg _ _ _ hr)) _)
          (Nat.mul_le_mul_left _ hq)
      · exact Nat.add_le_add
          (foldl_min_le_foldl_min _ _ _
            (fun d0 _ => Nat.add_le_add (resOrdExact_mono_mg d0 _ dg hr)
              (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hr _)))
            _ _ (Nat.add_le_add (resOrdExact_mono_mg 0 _ dg hr)
              (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hr _))))
          (Nat.mul_le_mul_left _ hq)
    have hfold_ge : ∀ (l : List ℕ) (init : ℕ),
        (∀ rq2 ∈ l, rq2 ≤ r_true ∧ (r_true - rq2) % 2 = 0) →
        ((List.range (2 * k + 1)).filter (fun rq => (2 * k - rq) % 2 == 0)).foldl
            (fun acc rq => Nat.min acc (evalRq (2 * k) rq)) (evalRq (2 * k) (2 * k)) ≤ init →
        ((List.range (2 * k + 1)).filter (fun rq => (2 * k - rq) % 2 == 0)).foldl
            (fun acc rq => Nat.min acc (evalRq (2 * k) rq)) (evalRq (2 * k) (2 * k)) ≤
          l.foldl (fun acc rq => Nat.min acc (evalRq r_true rq)) init := by
      intro l
      induction l with
      | nil => intro init _ hinit; exact hinit
      | cons rq2 t ih =>
          intro init hl hinit
          simp only [List.foldl_cons]
          apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          apply le_min hinit
          have ⟨hq2_le, hpar2⟩ := hl rq2 List.mem_cons_self
          set rre2 := r_true - rq2
          set rre1 := min (2 * k) rre2
          set rq1 := 2 * k - rre1
          have hmem1 : rq1 ∈ (List.range (2 * k + 1)).filter (fun rq => (2 * k - rq) % 2 == 0) := by
            rw [List.mem_filter]; refine ⟨List.mem_range.mpr (by omega), ?_⟩
            simp only [beq_iff_eq]
            have : 2 * k - rq1 = rre1 := by omega
            rw [this]; dsimp [rre1]; by_cases h2k : 2 * k ≤ rre2
            · rw [Nat.min_eq_left h2k]; omega
            · rw [Nat.min_eq_right (le_of_not_ge h2k)]; exact hpar2
          have h1 := foldl_min_le_mem (evalRq (2 * k)) _ (evalRq (2 * k) (2 * k)) rq1 hmem1
          have h2 : evalRq (2 * k) rq1 ≤ evalRq r_true rq2 := by
            have heq1 : rq1 + rre1 = 2 * k := by omega
            have heq2 : rq2 + rre2 = r_true := by omega
            rw [← heq1, ← heq2]
            exact hmono_eval rq1 rre1 rq2 rre2 (by dsimp [rq1, rre1, rre2]; omega) (Nat.min_le_right _ _)
          exact h1.trans h2
    apply hfold_ge
    · intro rq2 hrq2
      rw [List.mem_filter, List.mem_range] at hrq2
      simp only [beq_iff_eq] at hrq2
      exact ⟨by omega, hrq2.2⟩
    · have hle_init : ((List.range (2 * k + 1)).filter (fun rq => (2 * k - rq) % 2 == 0)).foldl
          (fun acc rq => Nat.min acc (evalRq (2 * k) rq)) (evalRq (2 * k) (2 * k)) ≤ evalRq (2 * k) (2 * k) := by
        have hmem : 2 * k ∈ (List.range (2 * k + 1)).filter (fun rq => (2 * k - rq) % 2 == 0) := by
          rw [List.mem_filter]; exact ⟨List.mem_range.mpr (by omega), by simp⟩
        exact foldl_min_le_mem (evalRq (2 * k)) _ _ (2 * k) hmem
      refine hle_init.trans ?_
      have h2 := hmono_eval (2 * k) 0 r_true 0 (by omega) le_rfl
      simpa only [add_zero] using h2

/-! ### Part 2: `evalZ` Root Counting & Global Resultant Non-Vanishing -/




lemma wdegBi_coeff_le_of_wdeg {F : Type*} [Field F] {wY W : ℕ} {Fpoly : ContactPoly F}
    (hW : wdeg wY Fpoly ≤ W) (k : ℕ) (hne : Fpoly.coeff k ≠ 0) :
    wdegBi wY (Fpoly.coeff k) + k * (wY - 1) ≤ W := by
  have hsupp : (Fpoly.coeff k).support.Nonempty := Polynomial.support_nonempty.mpr hne
  have hle : wdegBi wY (Fpoly.coeff k) ≤ W - k * (wY - 1) := by
    rw [wdegBi_le_iff]; intro j i hnz
    have := (wdeg_le_iff wY W Fpoly).mp hW k j i hnz; omega
  have hkw : k * (wY - 1) ≤ W := by
    obtain ⟨j, hj⟩ := hsupp
    have hne_j : (Fpoly.coeff k).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have := (wdeg_le_iff wY W Fpoly).mp hW k j _ (Polynomial.leadingCoeff_ne_zero.mpr hne_j)
    omega
  omega

lemma wdegBi_le_of_wdeg_coeff {F : Type*} [Field F] {wY W : ℕ} {Fpoly : ContactPoly F}
    (hW : wdeg wY Fpoly ≤ W) (k : ℕ) :
    wdegBi wY (Fpoly.coeff k) ≤ W - k * (wY - 1) := by
  rw [wdegBi_le_iff]; intro j i hnz
  have := (wdeg_le_iff wY W Fpoly).mp hW k j i hnz; omega

lemma degZ_resultant_biPoly_le (f g : BiPoly (Polynomial Fld)) (df dg H : ℕ)
    (hf : ∀ j i, ((f.coeff j).coeff i).natDegree ≤ H)
    (hg : ∀ j i, ((g.coeff j).coeff i).natDegree ≤ H) :
    ∀ a, ((Polynomial.resultant f g df dg).coeff a).natDegree ≤ (df + dg) * H := by
  have hdeg_le : ∀ (p q : Polynomial (Polynomial Fld)) (d1 d2 : ℕ),
      (∀ i, (p.coeff i).natDegree ≤ d1) → (∀ i, (q.coeff i).natDegree ≤ d2) →
      ∀ i, ((p * q).coeff i).natDegree ≤ d1 + d2 := by
    intro p q d1 d2 hp hq i
    rw [Polynomial.coeff_mul]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ab _ => ?_)
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hp ab.1) (hq ab.2))
  have hprod_le : ∀ (s : Finset (Fin (df + dg))) (u : Fin (df + dg) → Polynomial (Polynomial Fld)),
      (∀ x ∈ s, ∀ i, ((u x).coeff i).natDegree ≤ H) →
      ∀ i, ((∏ x ∈ s, u x).coeff i).natDegree ≤ s.card * H := by
    intro s u hu
    classical
    induction s using Finset.induction_on with
    | empty => intro i; simp [Polynomial.coeff_one]; split_ifs <;> simp
    | insert a s ha ih =>
        intro i
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm (s.card * H) H]
        exact hdeg_le _ _ H (s.card * H) (hu a (Finset.mem_insert_self _ _))
          (ih fun x hx => hu x (Finset.mem_insert_of_mem hx)) i
  intro a
  rw [Polynomial.resultant, Matrix.det_apply, finset_sum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
  dsimp only [Function.comp_apply]
  rw [Units.smul_def, zsmul_eq_mul]
  have hsign : ∀ p : Polynomial (Polynomial Fld),
      ((((Equiv.Perm.sign σ : ℤ) : Polynomial (Polynomial Fld)) * p).coeff a).natDegree ≤ (p.coeff a).natDegree := by
    intro p
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · rw [h1]; simp
    · have hval : (Equiv.Perm.sign σ : ℤ) = -1 := by rw [h1]; rfl
      have hmul : ((-1 : ℤ) : Polynomial (Polynomial Fld)) * p = -p := by
        rw [Int.cast_neg, Int.cast_one]; ring
      rw [hval, hmul, Polynomial.coeff_neg, Polynomial.natDegree_neg]
  refine (hsign _).trans ?_
  refine (hprod_le Finset.univ (fun j => Polynomial.sylvester f g df dg (σ j) j) ?_ a).trans (by simp)
  intro j _ i
  simp only [Polynomial.sylvester, Matrix.of_apply]
  refine Fin.addCases (fun r => ?_) (fun r => ?_) j
  · simp only [Fin.addCases_left]; split_ifs
    · exact hg _ i
    · simp
  · simp only [Fin.addCases_right]; split_ifs
    · exact hf _ i
    · simp


private lemma exists_prim_associated_ratFunc_gen {K : Type*} [Field K]
    (pK : Polynomial (RatFunc K)) (hpK : pK ≠ 0) :
    ∃ p : BiPoly K, p.IsPrimitive ∧ p ≠ 0 ∧ p.natDegree = pK.natDegree ∧
      Associated (p.map (algebraMap (Polynomial K) (RatFunc K))) pK := by
  classical
  let ι : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hι : Function.Injective ι := IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hclear : ∀ j : ℕ, ∃ (n d : Polynomial K), d ≠ 0 ∧ pK.coeff j * ι d = ι n := by
    intro j
    obtain ⟨⟨n, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial K)) (pK.coeff j)
    exact ⟨n, d, nonZeroDivisors.ne_zero d.2, hd⟩
  choose num den hden_ne hden_eq using hclear
  let D : Polynomial K := ∏ j ∈ Finset.range (pK.natDegree + 1), den j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
  let q : BiPoly K := ∑ j ∈ Finset.range (pK.natDegree + 1),
    Polynomial.monomial j (num j * ∏ l ∈ (Finset.range (pK.natDegree + 1)).erase j, den l)
  have hq_map : q.map ι = C (ι D) * pK := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hj : j < pK.natDegree + 1
    · have hj_mem : j ∈ Finset.range (pK.natDegree + 1) := Finset.mem_range.mpr hj
      dsimp only [q]
      rw [finset_sum_coeff, Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial_same, map_mul, map_prod]
        have hD_split : D = den j * ∏ l ∈ (Finset.range (pK.natDegree + 1)).erase j, den l :=
          (Finset.mul_prod_erase _ _ hj_mem).symm
        rw [hD_split, map_mul, map_prod, ← hden_eq j]; ring
      · intro l _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro hnot; exact absurd hj_mem hnot
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : pK.natDegree < j), mul_zero]
      dsimp only [q]; rw [finset_sum_coeff]
      have h0 : (∑ x ∈ Finset.range (pK.natDegree + 1),
          (Polynomial.monomial x (num x * ∏ l ∈ (Finset.range (pK.natDegree + 1)).erase x, den l)).coeff j) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have := Finset.mem_range.mp hx
        simp [Polynomial.coeff_monomial, show x ≠ j by omega]
      rw [h0, map_zero]
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hq_map
    have hDι : ι D ≠ 0 := fun h => hD_ne (hι (by rwa [map_zero]))
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hDι) hpK) hq_map.symm
  let p : BiPoly K := q.primPart
  have hp_prim : p.IsPrimitive := q.isPrimitive_primPart
  have hp_ne : p ≠ 0 := q.primPart_ne_zero
  have hc_ne : q.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hq_ne
  have hq_eq : q = C q.content * p := q.eq_C_content_mul_primPart
  have hp_map : p.map ι = C (ι D * (ι q.content)⁻¹) * pK := by
    have hcι : ι q.content ≠ 0 := fun h => hc_ne (hι (by rwa [map_zero]))
    have hm := congrArg (Polynomial.map ι) hq_eq
    rw [hq_map, Polynomial.map_mul, Polynomial.map_C] at hm
    have hm' := congrArg (C (ι q.content)⁻¹ * ·) hm
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcι, map_one, one_mul] at hm'
    rw [← hm', mul_comm (ι D)]
  have hu : IsUnit (C (ι D * (ι q.content)⁻¹) : Polynomial (RatFunc K)) := by
    have hDι : ι D ≠ 0 := fun h => hD_ne (hι (by rwa [map_zero]))
    have hcι : ι q.content ≠ 0 := fun h => hc_ne (hι (by rwa [map_zero]))
    exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero hDι (inv_ne_zero hcι)))
  obtain ⟨u, hu_eq⟩ := hu
  have hassoc : Associated (p.map ι) pK :=
    ⟨u⁻¹, by rw [hp_map, ← hu_eq, mul_comm (↑u : Polynomial (RatFunc K)) pK, mul_assoc, Units.mul_inv, mul_one]⟩
  have hdeg : p.natDegree = pK.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hι, hp_map]
    exact Polynomial.natDegree_C_mul (by
      have hDι : ι D ≠ 0 := fun h => hD_ne (hι (by rwa [map_zero]))
      have hcι : ι q.content ≠ 0 := fun h => hc_ne (hι (by rwa [map_zero]))
      exact mul_ne_zero hDι (inv_ne_zero hcι))
  exact ⟨p, hp_prim, hp_ne, hdeg, hassoc⟩

/-- If `F : ContactPoly K` is irreducible with `F.natDegree ≥ 1`, its `R`-coefficients have no
common non-unit divisor in `(RatFunc K)[Y]`! -/
theorem no_common_irred_factor_of_irred {K : Type*} [Field K] {F : ContactPoly K}
    (hirr : Irreducible F) (hdeg : 1 ≤ F.natDegree) :
    let ι : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
    ∀ p : Polynomial (RatFunc K), (∀ k, p ∣ (F.coeff k).map ι) → IsUnit p := by
  classical
  intro ι p hp
  by_contra hnu
  have hp_ne : p ≠ 0 := by
    intro h0; subst h0
    have hF0 : F = 0 := by
      rw [Polynomial.ext_iff]; intro k
      have hk := zero_dvd_iff.mp (hp k)
      exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective (Polynomial K) (RatFunc K))).mp hk
    exact hirr.ne_zero hF0
  obtain ⟨q, hq_prim, hq_ne, hq_deg, hq_assoc⟩ := exists_prim_associated_ratFunc_gen p hp_ne
  have hq_pos : 0 < q.natDegree := by
    rw [hq_deg]
    by_contra h0
    have hd0 : p.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : p.coeff 0 ≠ 0 := fun h => hp_ne (by rw [hC, h, map_zero])
    exact hnu (by rw [hC]; exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc0))
  have hq_dvd : ∀ k, q ∣ F.coeff k := fun k =>
    hq_prim.dvd_of_fraction_map_dvd_fraction_map (hq_assoc.dvd.trans (hp k))
  choose c hc using hq_dvd
  let G : ContactPoly K := ∑ k ∈ Finset.range (F.natDegree + 1), Polynomial.monomial k (c k)
  have hF_eq : F = Polynomial.C q * G := by
    rw [Polynomial.ext_iff]; intro k
    rw [Polynomial.coeff_C_mul]
    dsimp only [G]; rw [finset_sum_coeff]
    by_cases hk : k < F.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp [hc k]
      · intro l _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [Finset.sum_eq_zero, mul_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      intro l hl; have := Finset.mem_range.mp hl; simp [Polynomial.coeff_monomial, show l ≠ k by omega]
  rcases hirr.isUnit_or_isUnit hF_eq with huq | huG
  · have hqU : IsUnit q := by
      rcases huq with ⟨u, hu⟩
      have h1 := congrArg (fun r : ContactPoly K => r.coeff 0) u.mul_inv
      rw [hu, Polynomial.coeff_C_mul, Polynomial.coeff_one_zero] at h1
      exact isUnit_iff_exists_inv.mpr ⟨(↑u⁻¹ : ContactPoly K).coeff 0, h1⟩
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hqU
    omega
  · have hG0 := Polynomial.natDegree_eq_zero_of_isUnit huG
    have hF0 : F.natDegree = 0 := by
      rw [hF_eq, Polynomial.natDegree_C_mul hq_ne, hG0]
    omega

private theorem resY_f0_f1_ne_zero_of_irred_deg1_aux {K : Type*} [Field K]
    (F : ContactPoly K) (hirr : Irreducible F) (hdeg : F.natDegree = 1)
    (hd1 : 1 ≤ (F.coeff 1).natDegree) :
    F.coeff 0 ≠ 0 ∧ F.coeff 1 ≠ 0 ∧
    Polynomial.resultant (F.coeff 0) (F.coeff 1) (F.coeff 0).natDegree (F.coeff 1).natDegree ≠ 0 := by
  classical
  let ι : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hι : Function.Injective ι := IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hFne : F ≠ 0 := hirr.ne_zero
  have hf1_ne : F.coeff 1 ≠ 0 := by
    rw [← hdeg, Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hFne
  have hnoc := no_common_irred_factor_of_irred hirr (by omega)
  have hcop : IsCoprime ((F.coeff 0).map ι) ((F.coeff 1).map ι) := by
    refine EuclideanDomain.isCoprime_of_dvd ?_ ?_
    · rintro ⟨_, h1⟩; exact ((Polynomial.map_ne_zero_iff hι).mpr hf1_ne) h1
    · intro p hp _ hp0 hp1
      apply hp
      apply hnoc p
      intro k
      rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
      · exact hp0
      · exact hp1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.map_zero]; exact dvd_zero p
  have hf0_ne : F.coeff 0 ≠ 0 := by
    intro h0
    have h1 : IsUnit ((F.coeff 1).map ι) := by
      rcases hcop with ⟨a, b, hab⟩
      rw [h0, Polynomial.map_zero, mul_zero, zero_add] at hab
      exact isUnit_iff_exists_inv.mpr ⟨b, by rw [mul_comm]; exact hab⟩
    have hd0 := Polynomial.natDegree_eq_zero_of_isUnit h1
    rw [Polynomial.natDegree_map_eq_of_injective hι] at hd0
    omega
  refine ⟨hf0_ne, hf1_ne, ?_⟩
  intro hres0
  have hresL : Polynomial.resultant ((F.coeff 0).map ι) ((F.coeff 1).map ι)
      ((F.coeff 0).map ι).natDegree ((F.coeff 1).map ι).natDegree = 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective hι, Polynomial.natDegree_map_eq_of_injective hι,
      Polynomial.resultant_map_map, hres0, map_zero]
  exact Polynomial.resultant_ne_zero _ _ hcop hresL

/-- For irreducible `F ∈ ContactPoly (Polynomial Fld)` of `deg_R = 1` with `1 ≤ (F.coeff 1).natDegree`:
`f0 ≠ 0`, `f1 ≠ 0`, AND `Res_Y(f0, f1; d0, d1) ≠ 0` in `Fld[Z][X]`! -/
theorem resY_f0_f1_ne_zero_of_irred_deg1 (Fpoly : ContactPoly (Polynomial Fld))
    (hirr : Irreducible (liftCRat Fpoly)) (hdeg : Fpoly.natDegree = 1)
    (hd1 : 1 ≤ (Fpoly.coeff 1).natDegree) :
    let f0 := Fpoly.coeff 0
    let f1 := Fpoly.coeff 1
    f0 ≠ 0 ∧ f1 ≠ 0 ∧
    Polynomial.resultant f0 f1 f0.natDegree f1.natDegree ≠ 0 := by
  intro f0 f1
  let alg : Polynomial Fld →+* RatFunc Fld := algebraMap (Polynomial Fld) (RatFunc Fld)
  have halg : Function.Injective alg := IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
  have hmap_alg : Function.Injective (Polynomial.mapRingHom alg) := Polynomial.map_injective alg halg
  have hlift_bi : Function.Injective (liftBiRat (F := Fld)) :=
    Polynomial.map_injective _ hmap_alg
  have hdeg_rat : (liftCRat Fpoly).natDegree = 1 := by
    rw [liftCRat, Polynomial.coe_mapRingHom, Polynomial.natDegree_map_eq_of_injective hlift_bi, hdeg]
  have hcoeff : ∀ k, (liftCRat Fpoly).coeff k = (Fpoly.coeff k).map (Polynomial.mapRingHom alg) := fun k => by
    simp only [liftCRat, liftBiRat, Polynomial.coe_mapRingHom, Polynomial.coeff_map]; rfl
  have hd1_rat : 1 ≤ ((liftCRat Fpoly).coeff 1).natDegree := by
    rw [hcoeff 1, Polynomial.natDegree_map_eq_of_injective hmap_alg]; exact hd1
  have ⟨hf0_rat, hf1_rat, hres_rat⟩ := resY_f0_f1_ne_zero_of_irred_deg1_aux (liftCRat Fpoly) hirr hdeg_rat hd1_rat
  refine ⟨fun h0 => hf0_rat (by rw [hcoeff 0, show Fpoly.coeff 0 = 0 from h0, Polynomial.map_zero]),
    fun h1 => hf1_rat (by rw [hcoeff 1, show Fpoly.coeff 1 = 0 from h1, Polynomial.map_zero]),
    fun hres0 => hres_rat ?_⟩
  rw [hcoeff 0, hcoeff 1, Polynomial.natDegree_map_eq_of_injective hmap_alg,
    Polynomial.natDegree_map_eq_of_injective hmap_alg, Polynomial.resultant_map_map, hres0, map_zero]

private theorem exists_t_resY_ne_zero_of_irred_deg2_aux {K : Type*} [Field K]
    (cEmb0 : Fld →+* K) (hcEmb0 : Function.Injective cEmb0)
    (F : ContactPoly K) (hirr : Irreducible F) (hdeg : F.natDegree = 2)
    (hf1_ne : F.coeff 1 ≠ 0) (hf2_ne : F.coeff 2 ≠ 0)
    (hd0_le : (F.coeff 0).natDegree ≤ 25) :
    F.coeff 0 ≠ 0 ∧ ∃ t : Fld,
      let ht := F.coeff 1 + Polynomial.C (Polynomial.C (cEmb0 t)) * F.coeff 2
      ht ≠ 0 ∧ Polynomial.resultant (F.coeff 0) ht (F.coeff 0).natDegree ht.natDegree ≠ 0 := by
  classical
  let ι : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hι : Function.Injective ι := IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hf0_ne : F.coeff 0 ≠ 0 := by
    intro h0
    have hFfac : F = Polynomial.X * (Polynomial.C (F.coeff 1) + Polynomial.C (F.coeff 2) * Polynomial.X) := by
      rw [Polynomial.ext_iff]; intro k
      cases k with
      | zero => simp [h0]
      | succ k' =>
          cases k' with
          | zero => simp
          | succ k'' =>
              cases k'' with
              | zero => simp
              | succ k''' =>
                  rw [Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega),
                    zero_add, Polynomial.coeff_mul_X, Polynomial.coeff_C, if_neg (by omega),
                    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rcases hirr.isUnit_or_isUnit hFfac with hX | hQ
    · have := Polynomial.natDegree_eq_zero_of_isUnit hX; simp at this
    · have hQdeg : (Polynomial.C (F.coeff 1) + Polynomial.C (F.coeff 2) * Polynomial.X).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hQ
      have h1 := congrArg (fun p : ContactPoly K => p.coeff 1)
        (Polynomial.eq_C_of_natDegree_eq_zero hQdeg)
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, zero_add,
        Polynomial.coeff_mul_X] at h1
      exact hf2_ne h1
  have hnoc := no_common_irred_factor_of_irred hirr (by omega)
  let f0L : Polynomial (RatFunc K) := (F.coeff 0).map ι
  let f1L : Polynomial (RatFunc K) := (F.coeff 1).map ι
  let f2L : Polynomial (RatFunc K) := (F.coeff 2).map ι
  have hf0L_ne : f0L ≠ 0 := (Polynomial.map_ne_zero_iff hι).mpr hf0_ne
  have hf1L_ne : f1L ≠ 0 := (Polynomial.map_ne_zero_iff hι).mpr hf1_ne
  have hf2L_ne : f2L ≠ 0 := (Polynomial.map_ne_zero_iff hι).mpr hf2_ne
  let cEmb : Fld →+* RatFunc K := ι.comp (Polynomial.C.comp cEmb0)
  have hcEmb_inj : Function.Injective cEmb :=
    hι.comp (Polynomial.C_injective.comp hcEmb0)
  let ts : Fin 27 → Fld := fun i => BinaryIRSProfile.domain ⟨i.val, lt_trans i.isLt (by norm_num)⟩
  have hts_inj : Function.Injective ts := fun i j hij => by
    have := BinaryIRSProfile.domain.injective hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  let facs : Finset (Polynomial (RatFunc K)) := (UniqueFactorizationMonoid.normalizedFactors f0L).toFinset
  have hbad_le1 : ∀ p ∈ facs, (Finset.univ.filter fun j : Fin 27 => p ∣ f1L + Polynomial.C (cEmb (ts j)) * f2L).card ≤ 1 := by
    intro p hp
    have hp_mem : p ∈ UniqueFactorizationMonoid.normalizedFactors f0L := Multiset.mem_toFinset.mp hp
    have hp_irr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp_mem
    have hp_dvd0 : p ∣ f0L := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp_mem
    refine Finset.card_le_one.mpr fun j1 hj1 j2 hj2 => ?_
    by_contra hne
    have hne_t : ts j1 ≠ ts j2 := fun h => hne (hts_inj h)
    have hd1 : p ∣ f1L + Polynomial.C (cEmb (ts j1)) * f2L := (Finset.mem_filter.mp hj1).2
    have hd2 : p ∣ f1L + Polynomial.C (cEmb (ts j2)) * f2L := (Finset.mem_filter.mp hj2).2
    have hsub : p ∣ Polynomial.C (cEmb (ts j1 - ts j2)) * f2L := by
      have h := dvd_sub hd1 hd2
      have heq : (f1L + Polynomial.C (cEmb (ts j1)) * f2L) - (f1L + Polynomial.C (cEmb (ts j2)) * f2L) =
          Polynomial.C (cEmb (ts j1 - ts j2)) * f2L := by
        rw [map_sub, map_sub]; ring
      rwa [heq] at h
    have hc_ne : cEmb (ts j1 - ts j2) ≠ 0 := fun h0 => sub_ne_zero.mpr hne_t (hcEmb_inj (h0.trans (map_zero cEmb).symm))
    have hp_dvd2 : p ∣ f2L := by
      rcases hsub with ⟨w, hw⟩
      refine ⟨Polynomial.C (cEmb (ts j1 - ts j2))⁻¹ * w, ?_⟩
      have h1 := congrArg (Polynomial.C (cEmb (ts j1 - ts j2))⁻¹ * ·) hw
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at h1
      rw [h1]; ring
    have hp_dvd1 : p ∣ f1L := by
      have h := dvd_sub hd1 (dvd_mul_of_dvd_right hp_dvd2 (Polynomial.C (cEmb (ts j1))))
      simpa using h
    apply hp_irr.not_isUnit
    apply hnoc p
    intro k
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
    · exact hp_dvd0
    · exact hp_dvd1
    · exact hp_dvd2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.map_zero]; exact dvd_zero p
  have hbad_zero : (Finset.univ.filter fun j : Fin 27 => f1L + Polynomial.C (cEmb (ts j)) * f2L = 0).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j1 hj1 j2 hj2 => ?_
    by_contra hne
    have hne_t : ts j1 ≠ ts j2 := fun h => hne (hts_inj h)
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    have hdiff : Polynomial.C (cEmb (ts j1 - ts j2)) * f2L = 0 := by
      have := congrArg₂ (· - ·) h1 h2
      rw [sub_self] at this
      have heq : (f1L + Polynomial.C (cEmb (ts j1)) * f2L) - (f1L + Polynomial.C (cEmb (ts j2)) * f2L) =
          Polynomial.C (cEmb (ts j1 - ts j2)) * f2L := by rw [map_sub, map_sub]; ring
      rwa [heq] at this
    have hc_ne : cEmb (ts j1 - ts j2) ≠ 0 := fun h0 => sub_ne_zero.mpr hne_t (hcEmb_inj (h0.trans (map_zero cEmb).symm))
    exact hf2L_ne ((mul_eq_zero.mp hdiff).resolve_left (Polynomial.C_ne_zero.mpr hc_ne))
  have hfacs_card : facs.card ≤ 25 := by
    have h1 : facs.card ≤ (UniqueFactorizationMonoid.normalizedFactors f0L).card := Multiset.toFinset_card_le _
    have h2 : (UniqueFactorizationMonoid.normalizedFactors f0L).card ≤ f0L.natDegree := by
      have hprod := UniqueFactorizationMonoid.prod_normalizedFactors hf0L_ne
      obtain ⟨u, hu⟩ := hprod
      have hdeg_eq : ((UniqueFactorizationMonoid.normalizedFactors f0L).prod).natDegree = f0L.natDegree := by
        have hu0 : (u : Polynomial (RatFunc K)).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
        have hpne : (UniqueFactorizationMonoid.normalizedFactors f0L).prod ≠ 0 := fun h0 =>
          hf0L_ne (by rw [← hu, h0, zero_mul])
        conv_rhs => rw [← hu]
        rw [Polynomial.natDegree_mul hpne u.ne_zero, hu0, add_zero]
      have hsum : ∀ (m : Multiset (Polynomial (RatFunc K))),
          (∀ p ∈ m, Irreducible p) → m.card ≤ m.prod.natDegree := by
        intro m
        induction m using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
            intro h
            have ha_irr : Irreducible a := h a (Multiset.mem_cons_self a s)
            have hs_irr : ∀ p ∈ s, Irreducible p := fun p hp => h p (Multiset.mem_cons_of_mem hp)
            have ha_pos : 1 ≤ a.natDegree :=
              Nat.pos_of_ne_zero fun h0 => ha_irr.not_isUnit
                (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree ha_irr.ne_zero, h0]; rfl))
            have hs_ne : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => (hs_irr 0 h0).ne_zero rfl
            rw [Multiset.card_cons, Multiset.prod_cons, Polynomial.natDegree_mul ha_irr.ne_zero hs_ne]
            have := ih hs_irr; omega
      exact (hsum _ fun p hp => UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp).trans (le_of_eq hdeg_eq)
    have h3 : f0L.natDegree = (F.coeff 0).natDegree := Polynomial.natDegree_map_eq_of_injective hι (F.coeff 0)
    omega
  let allBad : Finset (Fin 27) :=
    (Finset.univ.filter fun j : Fin 27 => f1L + Polynomial.C (cEmb (ts j)) * f2L = 0) ∪
    facs.biUnion (fun p => Finset.univ.filter fun j : Fin 27 => p ∣ f1L + Polynomial.C (cEmb (ts j)) * f2L)
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin 27)).card := by
    have h1 : allBad.card ≤ 1 + facs.card := by
      calc allBad.card
          ≤ (Finset.univ.filter fun j : Fin 27 => f1L + Polynomial.C (cEmb (ts j)) * f2L = 0).card +
            (facs.biUnion (fun p => Finset.univ.filter fun j : Fin 27 => p ∣ f1L + Polynomial.C (cEmb (ts j)) * f2L)).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + ∑ p ∈ facs, (Finset.univ.filter fun j : Fin 27 => p ∣ f1L + Polynomial.C (cEmb (ts j)) * f2L).card :=
            Nat.add_le_add hbad_zero Finset.card_biUnion_le
        _ ≤ 1 + ∑ _p ∈ facs, 1 := Nat.add_le_add_left (Finset.sum_le_sum hbad_le1) 1
        _ = 1 + facs.card := by simp
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hex_j : ∃ j : Fin 27, j ∉ allBad := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin 27)) ⊆ allBad from fun j _ => hall j)
    omega
  obtain ⟨j, hj⟩ := hex_j
  refine ⟨hf0_ne, ts j, ?_⟩
  set ht_poly : BiPoly K := F.coeff 1 + Polynomial.C (Polynomial.C (cEmb0 (ts j))) * F.coeff 2
  have hht_map : ht_poly.map ι = f1L + Polynomial.C (cEmb (ts j)) * f2L := by
    simp [ht_poly, f1L, f2L, cEmb, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  have hhtL_ne : ht_poly.map ι ≠ 0 := by
    rw [hht_map]; intro h0; apply hj
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
  have hht_ne : ht_poly ≠ 0 := fun h0 => hhtL_ne (by rw [h0, Polynomial.map_zero])
  have hcop : IsCoprime f0L (ht_poly.map ι) := by
    refine EuclideanDomain.isCoprime_of_dvd (fun h => hf0L_ne h.1) ?_
    intro p hp hp_ne hp0 hp1
    obtain ⟨p', hp'_irr, hp'_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hp hp_ne
    obtain ⟨q, hq_mem, hq_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf0L_ne hp'_irr (hp'_dvd.trans hp0)
    have hq_facs : q ∈ facs := Multiset.mem_toFinset.mpr hq_mem
    have hq_dvd1 : q ∣ f1L + Polynomial.C (cEmb (ts j)) * f2L := by
      rw [← hht_map]; exact hq_assoc.symm.dvd.trans (hp'_dvd.trans hp1)
    apply hj
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq_facs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_dvd1⟩⟩)
  refine ⟨hht_ne, ?_⟩
  intro hres0
  have hresL : Polynomial.resultant f0L (ht_poly.map ι) f0L.natDegree (ht_poly.map ι).natDegree = 0 := by
    dsimp only [f0L]
    rw [Polynomial.natDegree_map_eq_of_injective hι, Polynomial.natDegree_map_eq_of_injective hι,
      Polynomial.resultant_map_map, hres0, map_zero]
  exact Polynomial.resultant_ne_zero _ _ hcop hresL

/-- For irreducible `F ∈ ContactPoly (Polynomial Fld)` of `deg_R = 2` (`f1 ≠ 0, f2 ≠ 0, d0 ≤ 25`):
there exists `t ∈ Fld` such that `Res_Y(f0, f1 + t * f2; d0, dh) ≠ 0` in `Fld[Z][X]`! -/
theorem exists_t_resY_ne_zero_of_irred_deg2 (Fpoly : ContactPoly (Polynomial Fld))
    (hirr : Irreducible (liftCRat Fpoly)) (hdeg : Fpoly.natDegree = 2)
    (hf1_ne : Fpoly.coeff 1 ≠ 0) (hf2_ne : Fpoly.coeff 2 ≠ 0)
    (hd0_le : (Fpoly.coeff 0).natDegree ≤ 25) :
    let f0 := Fpoly.coeff 0
    let f1 := Fpoly.coeff 1
    let f2 := Fpoly.coeff 2
    f0 ≠ 0 ∧ ∃ t : Fld,
      let ht := f1 + Polynomial.C (Polynomial.C (Polynomial.C t)) * f2
      ht ≠ 0 ∧ Polynomial.resultant f0 ht f0.natDegree ht.natDegree ≠ 0 := by
  intro f0 f1 f2
  let alg : Polynomial Fld →+* RatFunc Fld := algebraMap (Polynomial Fld) (RatFunc Fld)
  have halg : Function.Injective alg := IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
  have hmap_alg : Function.Injective (Polynomial.mapRingHom alg) := Polynomial.map_injective alg halg
  have hlift_bi : Function.Injective (liftBiRat (F := Fld)) :=
    Polynomial.map_injective _ hmap_alg
  have hdeg_rat : (liftCRat Fpoly).natDegree = 2 := by
    rw [liftCRat, Polynomial.coe_mapRingHom, Polynomial.natDegree_map_eq_of_injective hlift_bi, hdeg]
  have hcoeff : ∀ k, (liftCRat Fpoly).coeff k = (Fpoly.coeff k).map (Polynomial.mapRingHom alg) := fun k => by
    simp only [liftCRat, liftBiRat, Polynomial.coe_mapRingHom, Polynomial.coeff_map]; rfl
  let cEmb0 : Fld →+* RatFunc Fld := alg.comp Polynomial.C
  have hcEmb0 : Function.Injective cEmb0 := halg.comp Polynomial.C_injective
  have hf1_rat : (liftCRat Fpoly).coeff 1 ≠ 0 := by
    rw [hcoeff 1]; exact (Polynomial.map_ne_zero_iff hmap_alg).mpr hf1_ne
  have hf2_rat : (liftCRat Fpoly).coeff 2 ≠ 0 := by
    rw [hcoeff 2]; exact (Polynomial.map_ne_zero_iff hmap_alg).mpr hf2_ne
  have hd0_rat : ((liftCRat Fpoly).coeff 0).natDegree ≤ 25 := by
    rw [hcoeff 0, Polynomial.natDegree_map_eq_of_injective hmap_alg]; exact hd0_le
  obtain ⟨hf0_rat, t, hht_rat, hres_rat⟩ :=
    exists_t_resY_ne_zero_of_irred_deg2_aux cEmb0 hcEmb0 (liftCRat Fpoly) hirr hdeg_rat hf1_rat hf2_rat hd0_rat
  refine ⟨fun h0 => hf0_rat (by rw [hcoeff 0, show Fpoly.coeff 0 = 0 from h0, Polynomial.map_zero]), t, ?_⟩
  set ht : BiPoly (Polynomial Fld) := f1 + Polynomial.C (Polynomial.C (Polynomial.C t)) * f2
  have hht_map : ht.map (Polynomial.mapRingHom alg) =
      (liftCRat Fpoly).coeff 1 + Polynomial.C (Polynomial.C (cEmb0 t)) * (liftCRat Fpoly).coeff 2 := by
    rw [hcoeff 1, hcoeff 2]
    simp only [ht, f1, f2, cEmb0, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.coe_mapRingHom, RingHom.comp_apply]
  refine ⟨fun h0 => hht_rat (by rw [← hht_map, h0, Polynomial.map_zero]), fun hres0 => hres_rat ?_⟩
  rw [hcoeff 0, ← hht_map, Polynomial.natDegree_map_eq_of_injective hmap_alg,
    Polynomial.natDegree_map_eq_of_injective hmap_alg, Polynomial.resultant_map_map, hres0, map_zero]


end B6401PointSurplus
end ProximityPrize.SubmissionBinaryLower
