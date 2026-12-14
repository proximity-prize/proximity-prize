import ProximityPrize.SubmissionBinaryLower.GroupOfGridRouting6407
import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407T4Rows
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407IntSmallCertsPart2
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.Binary6407Hybrid12
import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
import ProximityPrize.SubmissionBinaryLower.B6401ListAndMCA
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407IntSmallCertsPart2
set_option Elab.async false

-- merged module Binary6407SmallAlgPart0
section Merged_Binary6407SmallAlgPart0

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

/-!
# Tables 1, 2, 3, and 3-2B: Contiguous Certificate Coverage, Char-2 Resultant & UFD Algebra

Provides:
1. `decide`-verified contiguous coverage theorems (`exists_t1Cert`, `exists_t2Cert`, `exists_t3Cert`)
   over `B6407CertsT1`, `B6407CertsT2`, and `B6407CertsT3` (`O(n)` synchronized cover check for T3!).
2. Multiplicativity of `wdegBi` (`wdegBi_mul`) and exact 2D multiplicity `biMult` (`biMult_mul`,
   `biMult_even_of_in_F_X2_Y2`).
3. Resultant shift/cancellation identity (`resultant_add_mul_right_deg`) and char-2 `ker(D)`
   resultant divisibility theorems:
   - `kerD1_resY_ord` (Table 1 `v_ker` + `v_pln`),
   - `kerD2_resY_f0_g_ord` (Table 3 general `v_ker` + `v_pln` and 2B `q, g_1`),
   - `kerD2_resY_f0_g_2A_ord` (Table 3 Subcase 2A `g = q(X) * g_e(X^2, Y^2)`).
4. Char-2 `ker(D)` UFD decomposition for `deg_R = 2` (`kerD2_gcd_decomp` and `kerD2_2A_2B_dichotomy`).
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407SmallAlg

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial  B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6401KerD2 B6407IntFarkas B6407IntSmallCerts
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X

/-! ### Part 1: Generic Contiguous Interval Coverage & `decide`-Verified Lookups -/

def checkCoverGo {α : Type*} (lo hi : α → ℕ × ℕ) (endN endD : ℕ) : ℕ → ℕ → List α → Bool
  | curN, curD, [] => decide (endN * curD ≤ curN * endD)
  | curN, curD, c :: cs =>
      (lo c).2 != 0 && (hi c).2 != 0 &&
      decide ((lo c).1 * curD ≤ curN * (lo c).2) &&
      checkCoverGo lo hi endN endD (hi c).1 (hi c).2 cs

def checkCover {α : Type*} (lo hi : α → ℕ × ℕ) (startN startD endN endD : ℕ) : List α → Bool
  | [] => false
  | c :: cs =>
      (lo c).2 != 0 && (hi c).2 != 0 &&
      decide ((lo c).1 * startD ≤ startN * (lo c).2) &&
      checkCoverGo lo hi endN endD (hi c).1 (hi c).2 cs

lemma rat_le_of_cross {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  rw [div_le_div_iff₀ hbQ hdQ]
  exact_mod_cast h

lemma checkCoverGo_mem {α : Type*} (lo hi : α → ℕ × ℕ) (endN endD : ℕ) (hendD : 0 < endD) :
    ∀ (L : List α) (curN curD : ℕ) (_ : 0 < curD),
      checkCoverGo lo hi endN endD curN curD L = true →
      ∀ x : ℚ, (curN : ℚ) / (curD : ℚ) < x → x ≤ (endN : ℚ) / (endD : ℚ) →
      ∃ c ∈ L, ((lo c).1 : ℚ) / ((lo c).2 : ℚ) ≤ x ∧ x ≤ ((hi c).1 : ℚ) / ((hi c).2 : ℚ) := by
  intro L
  induction L with
  | nil =>
      intro curN curD hcurD hchk x hlt hle
      have h1 : endN * curD ≤ curN * endD := decide_eq_true_eq.mp hchk
      have h2 := rat_le_of_cross hendD hcurD h1
      linarith
  | cons c cs ih =>
      intro curN curD hcurD hchk x hlt hle
      unfold checkCoverGo at hchk
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hloD0, hhiD0⟩, hcross⟩, hrest⟩
      have hloD : 0 < (lo c).2 := Nat.pos_of_ne_zero hloD0
      have hhiD : 0 < (hi c).2 := Nat.pos_of_ne_zero hhiD0
      have hlo_le : ((lo c).1 : ℚ) / ((lo c).2 : ℚ) ≤ x :=
        (rat_le_of_cross hloD hcurD hcross).trans hlt.le
      rcases le_or_gt x (((hi c).1 : ℚ) / ((hi c).2 : ℚ)) with hx_le | hx_gt
      · exact ⟨c, by simp, hlo_le, hx_le⟩
      · obtain ⟨c', hc', h1, h2⟩ := ih (hi c).1 (hi c).2 hhiD hrest x hx_gt hle
        exact ⟨c', by simp [hc'], h1, h2⟩

theorem exists_mem_of_checkCover {α : Type*} (lo hi : α → ℕ × ℕ)
    (startN startD endN endD : ℕ) (hstartD : 0 < startD) (hendD : 0 < endD)
    (L : List α) (hchk : checkCover lo hi startN startD endN endD L = true)
    (x : ℚ) (hlo : (startN : ℚ) / (startD : ℚ) ≤ x) (hhi : x ≤ (endN : ℚ) / (endD : ℚ)) :
    ∃ c ∈ L, ((lo c).1 : ℚ) / ((lo c).2 : ℚ) ≤ x ∧ x ≤ ((hi c).1 : ℚ) / ((hi c).2 : ℚ) := by
  cases L with
  | nil => simp [checkCover] at hchk
  | cons c cs =>
      unfold checkCover at hchk
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hloD0, hhiD0⟩, hcross⟩, hrest⟩
      have hloD : 0 < (lo c).2 := Nat.pos_of_ne_zero hloD0
      have hhiD : 0 < (hi c).2 := Nat.pos_of_ne_zero hhiD0
      have hlo_le : ((lo c).1 : ℚ) / ((lo c).2 : ℚ) ≤ x :=
        (rat_le_of_cross hloD hstartD hcross).trans hlo
      rcases le_or_gt x (((hi c).1 : ℚ) / ((hi c).2 : ℚ)) with hx_le | hx_gt
      · exact ⟨c, by simp, hlo_le, hx_le⟩
      · obtain ⟨c', hc', h1, h2⟩ := checkCoverGo_mem lo hi endN endD hendD cs (hi c).1 (hi c).2 hhiD hrest x hx_gt hhi
        exact ⟨c', by simp [hc'], h1, h2⟩

/-! ### Part 2: `wdegBi` Multiplicativity, Exact `biMult`, and Resultant Cancellation -/

section BiPolyAlgebra

variable {A : Type*} [CommRing A] [IsDomain A]

/-- Weighted `(1, wY)` degree over any integral domain `A` (identical to `B6401KerD2.wdegBi` on fields). -/
noncomputable def wdegBiDom (wY : ℕ) (f : BiPoly A) : ℕ :=
  f.support.sup fun j => (f.coeff j).natDegree + j * wY


lemma wdegBiDom_le_iff (wY W : ℕ) (f : BiPoly A) :
    wdegBiDom wY f ≤ W ↔ ∀ j i, (f.coeff j).coeff i ≠ 0 → i + j * wY ≤ W := by
  unfold wdegBiDom; rw [Finset.sup_le_iff]
  constructor
  · intro h j i hnz
    have hj : j ∈ f.support := Polynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])
    have hi : i ≤ (f.coeff j).natDegree := Polynomial.le_natDegree_of_ne_zero hnz
    have := h j hj; omega
  · intro h j hj
    have hne : f.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    exact h j _ (Polynomial.leadingCoeff_ne_zero.mpr hne)

lemma wdegBiDom_C (wY : ℕ) (p : Polynomial A) : wdegBiDom wY (C p) = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp [wdegBiDom]
  · unfold wdegBiDom; rw [Polynomial.support_C hp]; simp



/-- Exact additivity `wdegBiDom wY (p * q) = wdegBiDom wY p + wdegBiDom wY q` over any domain `A`! -/
theorem wdegBiDom_mul (wY : ℕ) {p q : BiPoly A} (hp : p ≠ 0) (hq : q ≠ 0) :
    wdegBiDom wY (p * q) = wdegBiDom wY p + wdegBiDom wY q := by
  classical
  apply le_antisymm
  · rw [wdegBiDom_le_iff]; intro j i hnz
    rw [Polynomial.coeff_mul, finset_sum_coeff] at hnz
    obtain ⟨⟨j1, j2⟩, hjmem, hjnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [Polynomial.coeff_mul] at hjnz
    obtain ⟨⟨i1, i2⟩, himem, hinz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjnz
    have hp1 : (p.coeff j1).coeff i1 ≠ 0 := left_ne_zero_of_mul hinz
    have hq2 : (q.coeff j2).coeff i2 ≠ 0 := right_ne_zero_of_mul hinz
    have h1 := (wdegBiDom_le_iff wY (wdegBiDom wY p) p).mp le_rfl j1 i1 hp1
    have h2 := (wdegBiDom_le_iff wY (wdegBiDom wY q) q).mp le_rfl j2 i2 hq2
    have hj_eq : j1 + j2 = j := Finset.mem_antidiagonal.mp hjmem
    have hi_eq : i1 + i2 = i := Finset.mem_antidiagonal.mp himem
    have : i + j * wY = (i1 + j1 * wY) + (i2 + j2 * wY) := by rw [← hi_eq, ← hj_eq]; ring
    omega
  · -- Pick max-weight (j1, i1) in p and max-weight (j2, i2) in q (breaking ties by largest j)!
    have hp_ne : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
    have hq_ne : q.support.Nonempty := Polynomial.support_nonempty.mpr hq
    let S1 := p.support.filter fun j => (p.coeff j).natDegree + j * wY = wdegBiDom wY p
    let S2 := q.support.filter fun j => (q.coeff j).natDegree + j * wY = wdegBiDom wY q
    have hS1 : S1.Nonempty := by
      obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup p.support hp_ne (fun j => (p.coeff j).natDegree + j * wY)
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax.symm⟩⟩
    have hS2 : S2.Nonempty := by
      obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup q.support hq_ne (fun j => (q.coeff j).natDegree + j * wY)
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax.symm⟩⟩
    let j1 := S1.max' hS1
    let j2 := S2.max' hS2
    have hj1_m : j1 ∈ S1 := Finset.max'_mem S1 hS1
    have hj2_m : j2 ∈ S2 := Finset.max'_mem S2 hS2
    have hj1_s : j1 ∈ p.support := (Finset.mem_filter.mp hj1_m).1
    have hj2_s : j2 ∈ q.support := (Finset.mem_filter.mp hj2_m).1
    have hj1_w : (p.coeff j1).natDegree + j1 * wY = wdegBiDom wY p := (Finset.mem_filter.mp hj1_m).2
    have hj2_w : (q.coeff j2).natDegree + j2 * wY = wdegBiDom wY q := (Finset.mem_filter.mp hj2_m).2
    let i1 := (p.coeff j1).natDegree
    let i2 := (q.coeff j2).natDegree
    have hnz_prod : ((p * q).coeff (j1 + j2)).coeff (i1 + i2) ≠ 0 := by
      rw [Polynomial.coeff_mul, finset_sum_coeff]
      rw [Finset.sum_eq_single (j1, j2)]
      · rw [Polynomial.coeff_mul, Finset.sum_eq_single (i1, i2)]
        · exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj1_s))
            (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj2_s))
        · intro ⟨a1, a2⟩ ha hne
          have hsum : a1 + a2 = i1 + i2 := Finset.mem_antidiagonal.mp ha
          by_cases ha1 : i1 < a1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha1, zero_mul]
          · have ha2 : i2 < a2 := by
              by_contra hle; apply hne; ext <;> dsimp <;> omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt ha2, mul_zero]
        · intro h; simp at h
      · intro ⟨b1, b2⟩ hb hne
        have hsum : b1 + b2 = j1 + j2 := Finset.mem_antidiagonal.mp hb
        rw [Polynomial.coeff_mul]
        apply Finset.sum_eq_zero; intro ⟨a1, a2⟩ ha
        have hasum : a1 + a2 = i1 + i2 := Finset.mem_antidiagonal.mp ha
        by_cases hp0 : (p.coeff b1).coeff a1 = 0
        · rw [hp0, zero_mul]
        · by_cases hq0 : (q.coeff b2).coeff a2 = 0
          · rw [hq0, mul_zero]
          · exfalso
            have hw1 := (wdegBiDom_le_iff wY (wdegBiDom wY p) p).mp le_rfl b1 a1 hp0
            have hw2 := (wdegBiDom_le_iff wY (wdegBiDom wY q) q).mp le_rfl b2 a2 hq0
            have htot : (a1 + b1 * wY) + (a2 + b2 * wY) = wdegBiDom wY p + wdegBiDom wY q := by
              have : (a1 + b1 * wY) + (a2 + b2 * wY) = (i1 + j1 * wY) + (i2 + j2 * wY) := by
                have h1 : a1 + a2 = i1 + i2 := hasum
                have h2 : b1 + b2 = j1 + j2 := hsum
                calc (a1 + b1 * wY) + (a2 + b2 * wY) = (a1 + a2) + (b1 + b2) * wY := by ring
                  _ = (i1 + i2) + (j1 + j2) * wY := by rw [h1, h2]
                  _ = (i1 + j1 * wY) + (i2 + j2 * wY) := by ring
              rw [this, hj1_w, hj2_w]
            have heq1 : a1 + b1 * wY = wdegBiDom wY p := by omega
            have heq2 : a2 + b2 * wY = wdegBiDom wY q := by omega
            have hb1_mem : b1 ∈ S1 := by
              refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr fun h => hp0 (by simp [h]), ?_⟩
              have hle_nd : a1 ≤ (p.coeff b1).natDegree := Polynomial.le_natDegree_of_ne_zero hp0
              have hle_w := (wdegBiDom_le_iff wY (wdegBiDom wY p) p).mp le_rfl b1 _
                (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp
                  (Polynomial.mem_support_iff.mpr fun h => hp0 (by simp [h]))))
              omega
            have hb2_mem : b2 ∈ S2 := by
              refine Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr fun h => hq0 (by simp [h]), ?_⟩
              have hle_nd : a2 ≤ (q.coeff b2).natDegree := Polynomial.le_natDegree_of_ne_zero hq0
              have hle_w := (wdegBiDom_le_iff wY (wdegBiDom wY q) q).mp le_rfl b2 _
                (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp
                  (Polynomial.mem_support_iff.mpr fun h => hq0 (by simp [h]))))
              omega
            have hb1_le : b1 ≤ j1 := Finset.le_max' S1 b1 hb1_mem
            have hb2_le : b2 ≤ j2 := Finset.le_max' S2 b2 hb2_mem
            exact hne (by ext <;> dsimp <;> omega)
      · intro h; simp at h
    have hle := (wdegBiDom_le_iff wY (wdegBiDom wY (p * q)) (p * q)).mp le_rfl (j1 + j2) (i1 + i2) hnz_prod
    have hsum_w : (i1 + i2) + (j1 + j2) * wY = wdegBiDom wY p + wdegBiDom wY q := by
      calc (i1 + i2) + (j1 + j2) * wY = (i1 + j1 * wY) + (i2 + j2 * wY) := by ring
        _ = wdegBiDom wY p + wdegBiDom wY q := by rw [hj1_w, hj2_w]
    omega

/-- Exact 2D multiplicity of `f : BiPoly A` at `(x0, y0)` (returns `0` if `f = 0`). -/
noncomputable def biMult (x0 y0 : A) (f : BiPoly A) : ℕ := by
  classical
  let s := shiftBi x0 y0 f
  let degs := s.support.biUnion fun j => (s.coeff j).support.image fun i => i + j
  exact if h : degs.Nonempty then degs.min' h else 0

lemma shiftBi_eq_zero_iff (x0 y0 : A) (f : BiPoly A) : shiftBi x0 y0 f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hinv : shiftBi (-x0) (-y0) (shiftBi x0 y0 f) = f := by
      unfold shiftBi
      rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
        Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
      have hC : (Polynomial.compRingHom (C (-x0) + X)) (C y0) = C y0 := by
        simp [Polynomial.compRingHom]
      rw [hC, show C (C y0) + (C (C (-y0)) + X) = X by rw [← add_assoc, ← map_add, ← map_add]; simp,
        Polynomial.comp_X, Polynomial.map_map]
      have hcomp : (Polynomial.compRingHom (C (-x0) + X)).comp (Polynomial.compRingHom (C x0 + X)) =
          RingHom.id (Polynomial A) := by
        ext
        · simp [Polynomial.compRingHom]
        · simp [Polynomial.compRingHom]
      rw [hcomp, Polynomial.map_id]
    rw [h] at hinv
    have h0 : shiftBi (-x0) (-y0) (0 : BiPoly A) = 0 := by unfold shiftBi; simp
    rw [h0] at hinv; exact hinv.symm
  · rintro rfl; unfold shiftBi; simp

lemma biMultGE_biMult (x0 y0 : A) (f : BiPoly A) : biMultGE x0 y0 f (biMult x0 y0 f) := by
  classical
  intro i j hij
  by_contra hnz
  let s := shiftBi x0 y0 f
  let degs := s.support.biUnion fun j => (s.coeff j).support.image fun i => i + j
  have hmem : i + j ∈ degs := Finset.mem_biUnion.mpr ⟨j,
    Polynomial.mem_support_iff.mpr fun h0 => hnz (by change (s.coeff j).coeff i = 0; rw [h0, Polynomial.coeff_zero]),
    Finset.mem_image.mpr ⟨i, Polynomial.mem_support_iff.mpr hnz, rfl⟩⟩
  have hne : degs.Nonempty := ⟨i + j, hmem⟩
  have hbm : biMult x0 y0 f = degs.min' hne := by unfold biMult; simp only [degs, s, hne, ↓reduceDIte]
  have hle : degs.min' hne ≤ i + j := Finset.min'_le degs (i + j) hmem
  omega

lemma le_biMult_of_biMultGE (x0 y0 : A) {f : BiPoly A} (hf : f ≠ 0) {m : ℕ}
    (hm : biMultGE x0 y0 f m) : m ≤ biMult x0 y0 f := by
  classical
  let s := shiftBi x0 y0 f
  have hs : s ≠ 0 := fun h => hf ((shiftBi_eq_zero_iff x0 y0 f).mp h)
  obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hs
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
  let degs := s.support.biUnion fun j => (s.coeff j).support.image fun i => i + j
  have hne : degs.Nonempty := ⟨i + j, Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩⟩
  have hbm : biMult x0 y0 f = degs.min' hne := by unfold biMult; simp only [degs, s, hne, ↓reduceDIte]
  rw [hbm]
  apply Finset.le_min'; intro d hd
  rcases Finset.mem_biUnion.mp hd with ⟨j', hj', hi'⟩
  rcases Finset.mem_image.mp hi' with ⟨i', hi'm, rfl⟩
  by_contra hlt; push Not at hlt
  exact Polynomial.mem_support_iff.mp hi'm (hm i' j' hlt)

lemma biMultGE_mul (x0 y0 : A) (f g : BiPoly A) (mf mg : ℕ)
    (hf : biMultGE x0 y0 f mf) (hg : biMultGE x0 y0 g mg) :
    biMultGE x0 y0 (f * g) (mf + mg) := by
  intro i j hij
  rw [shiftBi_mul, Polynomial.coeff_mul, finset_sum_coeff]
  apply Finset.sum_eq_zero; intro ⟨j1, j2⟩ hj
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero; intro ⟨i1, i2⟩ hi
  have hj_eq : j1 + j2 = j := Finset.mem_antidiagonal.mp hj
  have hi_eq : i1 + i2 = i := Finset.mem_antidiagonal.mp hi
  by_cases h1 : i1 + j1 < mf
  · rw [hf i1 j1 h1, zero_mul]
  · rw [hg i2 j2 (by omega), mul_zero]

end BiPolyAlgebra
end B6407SmallAlg
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407SmallAlgPart0

-- merged module Binary6407SmallAlgPart1
section Merged_Binary6407SmallAlgPart1

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

/-!
# Tables 1, 2, 3, and 3-2B: Contiguous Certificate Coverage, Char-2 Resultant & UFD Algebra

Provides:
1. `decide`-verified contiguous coverage theorems (`exists_t1Cert`, `exists_t2Cert`, `exists_t3Cert`)
   over `B6407CertsT1`, `B6407CertsT2`, and `B6407CertsT3` (`O(n)` synchronized cover check for T3!).
2. Multiplicativity of `wdegBi` (`wdegBi_mul`) and exact 2D multiplicity `biMult` (`biMult_mul`,
   `biMult_even_of_in_F_X2_Y2`).
3. Resultant shift/cancellation identity (`resultant_add_mul_right_deg`) and char-2 `ker(D)`
   resultant divisibility theorems:
   - `kerD1_resY_ord` (Table 1 `v_ker` + `v_pln`),
   - `kerD2_resY_f0_g_ord` (Table 3 general `v_ker` + `v_pln` and 2B `q, g_1`),
   - `kerD2_resY_f0_g_2A_ord` (Table 3 Subcase 2A `g = q(X) * g_e(X^2, Y^2)`).
4. Char-2 `ker(D)` UFD decomposition for `deg_R = 2` (`kerD2_gcd_decomp` and `kerD2_2A_2B_dichotomy`).
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407SmallAlg

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial  B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6401KerD2 B6407IntFarkas B6407IntSmallCerts
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
section BiPolyAlgebra
variable {A : Type*} [CommRing A] [IsDomain A]

/-- Exact additivity `biMult x0 y0 (f * g) = biMult x0 y0 f + biMult x0 y0 g` over any domain `A`! -/
theorem biMult_mul (x0 y0 : A) {f g : BiPoly A} (hf : f ≠ 0) (hg : g ≠ 0) :
    biMult x0 y0 (f * g) = biMult x0 y0 f + biMult x0 y0 g := by
  classical
  apply le_antisymm
  · -- Pick min-j among min-degree nonzero terms of shift f and shift g!
    let sf := shiftBi x0 y0 f
    let sg := shiftBi x0 y0 g
    have hsf : sf ≠ 0 := fun h => hf ((shiftBi_eq_zero_iff x0 y0 f).mp h)
    have hsg : sg ≠ 0 := fun h => hg ((shiftBi_eq_zero_iff x0 y0 g).mp h)
    let mf := biMult x0 y0 f
    let mg := biMult x0 y0 g
    have hmin_pair : ∀ (s : BiPoly A) (hs : s ≠ 0) (m : ℕ),
        (∀ i j, i + j < m → (s.coeff j).coeff i = 0) →
        (∃ i j, i + j = m ∧ (s.coeff j).coeff i ≠ 0) →
        ∃ j0, j0 ≤ m ∧ (s.coeff j0).coeff (m - j0) ≠ 0 ∧
          ∀ j' < j0, (s.coeff j').coeff (m - j') = 0 := by
      intro s _ m _ hex
      let Js := (Finset.range (m + 1)).filter fun j => (s.coeff j).coeff (m - j) ≠ 0
      have hJs : Js.Nonempty := by
        obtain ⟨i, j, hij, hnz⟩ := hex
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [show m - j = i by omega]⟩⟩
      let j0 := Js.min' hJs
      have hj0 := Finset.mem_filter.mp (Finset.min'_mem Js hJs)
      refine ⟨j0, by have := Finset.mem_range.mp hj0.1; omega, hj0.2, fun j' hj' => ?_⟩
      by_contra hnz
      have hmem : j' ∈ Js := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj0.1; omega), hnz⟩
      have := Finset.min'_le Js j' hmem; omega
    have hex_f : ∃ i j, i + j = mf ∧ (sf.coeff j).coeff i ≠ 0 := by
      let degs := sf.support.biUnion fun j => (sf.coeff j).support.image fun i => i + j
      obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hsf
      obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
      have hne : degs.Nonempty := ⟨i + j, Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩⟩
      have hbm : mf = degs.min' hne := by dsimp [mf]; unfold biMult; simp only [degs, sf, hne, ↓reduceDIte]
      have hmem : degs.min' hne ∈ degs := Finset.min'_mem degs hne
      rcases Finset.mem_biUnion.mp hmem with ⟨j', _, hi'⟩
      rcases Finset.mem_image.mp hi' with ⟨i', hi'm, heq⟩
      exact ⟨i', j', heq.trans hbm.symm, Polynomial.mem_support_iff.mp hi'm⟩
    have hex_g : ∃ i j, i + j = mg ∧ (sg.coeff j).coeff i ≠ 0 := by
      let degs := sg.support.biUnion fun j => (sg.coeff j).support.image fun i => i + j
      obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hsg
      obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
      have hne : degs.Nonempty := ⟨i + j, Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩⟩
      have hbm : mg = degs.min' hne := by dsimp [mg]; unfold biMult; simp only [degs, sg, hne, ↓reduceDIte]
      have hmem : degs.min' hne ∈ degs := Finset.min'_mem degs hne
      rcases Finset.mem_biUnion.mp hmem with ⟨j', _, hi'⟩
      rcases Finset.mem_image.mp hi' with ⟨i', hi'm, heq⟩
      exact ⟨i', j', heq.trans hbm.symm, Polynomial.mem_support_iff.mp hi'm⟩
    obtain ⟨j1, hj1_le, hj1_nz, hj1_min⟩ := hmin_pair sf hsf mf (biMultGE_biMult x0 y0 f) hex_f
    obtain ⟨j2, hj2_le, hj2_nz, hj2_min⟩ := hmin_pair sg hsg mg (biMultGE_biMult x0 y0 g) hex_g
    have hnz_fg : ((shiftBi x0 y0 (f * g)).coeff (j1 + j2)).coeff ((mf - j1) + (mg - j2)) ≠ 0 := by
      rw [shiftBi_mul, Polynomial.coeff_mul, finset_sum_coeff]
      rw [Finset.sum_eq_single (j1, j2)]
      · rw [Polynomial.coeff_mul, Finset.sum_eq_single (mf - j1, mg - j2)]
        · exact mul_ne_zero hj1_nz hj2_nz
        · intro ⟨i1, i2⟩ hi hne
          have hsum : i1 + i2 = (mf - j1) + (mg - j2) := Finset.mem_antidiagonal.mp hi
          by_cases h1 : i1 + j1 < mf
          · rw [biMultGE_biMult x0 y0 f i1 j1 h1, zero_mul]
          · have h2 : i2 + j2 < mg := by by_contra hge; apply hne; ext <;> dsimp <;> omega
            rw [biMultGE_biMult x0 y0 g i2 j2 h2, mul_zero]
        · intro h; simp at h
      · intro ⟨b1, b2⟩ hb hne
        have hsum : b1 + b2 = j1 + j2 := Finset.mem_antidiagonal.mp hb
        rw [Polynomial.coeff_mul]
        apply Finset.sum_eq_zero; intro ⟨i1, i2⟩ hi
        have hisum : i1 + i2 = (mf - j1) + (mg - j2) := Finset.mem_antidiagonal.mp hi
        by_cases h1 : i1 + b1 < mf
        · rw [biMultGE_biMult x0 y0 f i1 b1 h1, zero_mul]
        · by_cases h2 : i2 + b2 < mg
          · rw [biMultGE_biMult x0 y0 g i2 b2 h2, mul_zero]
          · have heq1 : i1 = mf - b1 := by omega
            have heq2 : i2 = mg - b2 := by omega
            by_cases hb1 : b1 < j1
            · rw [heq1, hj1_min b1 hb1, zero_mul]
            · have hb2 : b2 < j2 := by by_contra hge; apply hne; ext <;> dsimp <;> omega
              rw [heq2, hj2_min b2 hb2, mul_zero]
      · intro h; simp at h
    by_contra hgt; push Not at hgt
    exact hnz_fg (biMultGE_biMult x0 y0 (f * g) ((mf - j1) + (mg - j2)) (j1 + j2) (by omega))
  · exact le_biMult_of_biMultGE x0 y0 (mul_ne_zero hf hg)
      (biMultGE_mul x0 y0 f g _ _ (biMultGE_biMult x0 y0 f) (biMultGE_biMult x0 y0 g))



/-- In characteristic 2, any polynomial `g ∈ A[X^2, Y^2]` has EVEN `biMult x0 y0 g`! -/
lemma biMult_even_of_in_X2_Y2 [CharP A 2] (x0 y0 : A) (g : BiPoly A)
    (heven : ∀ j i, (g.coeff j).coeff i ≠ 0 → i % 2 = 0 ∧ j % 2 = 0) :
    biMult x0 y0 g % 2 = 0 := by
  classical
  have hsh_even : ∀ j i, ((shiftBi x0 y0 g).coeff j).coeff i ≠ 0 → i % 2 = 0 ∧ j % 2 = 0 := by
    -- Express g as sum of monomials C(C c) * C(X^2)^a * (X^2)^b; shift preserves even (i, j) in char 2!
    have hpow2X : ∀ u v : Polynomial A, (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
      intro u v
      have h2 : (2 : Polynomial A) = 0 := CharTwo.two_eq_zero
      calc (u + v) ^ 2 = u ^ 2 + 2 * u * v + v ^ 2 := by ring
        _ = u ^ 2 + v ^ 2 := by rw [h2]; ring
    have hpow2Y : ∀ u v : BiPoly A, (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
      intro u v
      have h2 : (2 : BiPoly A) = 0 := CharTwo.two_eq_zero
      calc (u + v) ^ 2 = u ^ 2 + 2 * u * v + v ^ 2 := by ring
        _ = u ^ 2 + v ^ 2 := by rw [h2]; ring
    have hsh_monom : ∀ (c : A) (a b : ℕ) (j i : ℕ),
        ((shiftBi x0 y0 (Polynomial.monomial (2 * b) (Polynomial.monomial (2 * a) c))).coeff j).coeff i ≠ 0 →
        i % 2 = 0 ∧ j % 2 = 0 := by
      intro c a b j i hnz
      unfold shiftBi at hnz
      rw [Polynomial.map_monomial, Polynomial.coe_compRingHom] at hnz
      dsimp only at hnz
      rw [Polynomial.monomial_comp, Polynomial.monomial_comp] at hnz
      have hX2 : (C x0 + X : Polynomial A) ^ (2 * a) = (C (x0 ^ 2) + X ^ 2) ^ a := by
        rw [pow_mul, hpow2X, map_pow]
      have hY2 : (C (C y0) + X : BiPoly A) ^ (2 * b) = (C (C (y0 ^ 2)) + X ^ 2) ^ b := by
        rw [pow_mul, hpow2Y, map_pow, map_pow]
      rw [hX2, hY2, add_pow, add_pow, Finset.mul_sum, Finset.mul_sum,
        finset_sum_coeff, finset_sum_coeff] at hnz
      obtain ⟨l, _, hlnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      -- Directly check both j % 2 = 0 and i % 2 = 0 via coeff_mul!
      by_contra hnot
      have hcoeff_ev : ∀ (u : Polynomial A) (k m : ℕ),
          (∀ r, u.coeff r ≠ 0 → r % 2 = 0) →
          (((C u * ((C (C (y0 ^ 2)) ^ k * (X ^ 2) ^ m) * (Nat.choose b k : BiPoly A))).coeff j).coeff i = 0) := by
        intro u k m hu
        have h1 : C u * ((C (C (y0 ^ 2)) ^ k * (X ^ 2) ^ m) * (Nat.choose b k : BiPoly A)) =
            C (u * C (y0 ^ 2) ^ k * (Nat.choose b k : Polynomial A)) * X ^ (2 * m) := by
          simp only [map_mul, map_pow, map_natCast, pow_mul]; ring
        rw [h1, Polynomial.coeff_C_mul_X_pow]
        split_ifs with hjm
        · rw [mul_assoc, ← map_pow C, ← map_natCast C, ← map_mul C, Polynomial.coeff_mul_C]
          by_cases hi_ev : i % 2 = 0
          · exfalso; exact hnot ⟨hi_ev, by omega⟩
          · have : u.coeff i = 0 := by by_contra h; exact hi_ev (hu i h)
            rw [this, zero_mul]
        · simp
      have hu_ev : ∀ r, (C c * ∑ m ∈ Finset.range (a + 1), C (x0 ^ 2) ^ m * (X ^ 2) ^ (a - m) * (Nat.choose a m : Polynomial A)).coeff r ≠ 0 →
          r % 2 = 0 := by
        intro r hr
        rw [Polynomial.coeff_C_mul, finset_sum_coeff] at hr
        have hsum_ne : ∑ m ∈ Finset.range (a + 1), (C (x0 ^ 2) ^ m * (X ^ 2) ^ (a - m) * (Nat.choose a m : Polynomial A)).coeff r ≠ 0 :=
          right_ne_zero_of_mul hr
        obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        have hm' : C (x0 ^ 2) ^ m * (X ^ 2) ^ (a - m) * (Nat.choose a m : Polynomial A) =
            C ((x0 ^ 2) ^ m * (Nat.choose a m : A)) * X ^ (2 * (a - m)) := by
          simp only [map_mul, map_pow, map_natCast, pow_mul]; ring
        rw [hm', Polynomial.coeff_C_mul_X_pow] at hm
        split_ifs at hm with hrm
        · omega
        · exact absurd rfl hm
      have hzero := hcoeff_ev _ l (b - l) hu_ev
      rw [Finset.mul_sum] at hzero
      exact hlnz hzero
    -- Sum over g.support and (g.coeff j).support
    intro j i hnz
    have hg_sum : g = ∑ b ∈ g.support, ∑ a ∈ (g.coeff b).support,
        Polynomial.monomial b (Polynomial.monomial a ((g.coeff b).coeff a)) := by
      conv_lhs => rw [g.as_sum_support]
      apply Finset.sum_congr rfl; intro b _
      conv_lhs => rw [(g.coeff b).as_sum_support]
      rw [map_sum]
    have hsh_sum : shiftBi x0 y0 g = ∑ b ∈ g.support, ∑ a ∈ (g.coeff b).support,
        shiftBi x0 y0 (Polynomial.monomial b (Polynomial.monomial a ((g.coeff b).coeff a))) := by
      conv_lhs => rw [hg_sum]
      unfold shiftBi; simp only [Polynomial.map_sum, Polynomial.sum_comp]
    rw [hsh_sum, finset_sum_coeff, finset_sum_coeff] at hnz
    obtain ⟨b, hb, hbnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [finset_sum_coeff, finset_sum_coeff] at hbnz
    obtain ⟨a, ha, hanz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbnz
    have hpar := heven b a (Polynomial.mem_support_iff.mp ha)
    have hb2 : b = 2 * (b / 2) := by omega
    have ha2 : a = 2 * (a / 2) := by omega
    rw [hb2, ha2] at hanz
    exact hsh_monom _ (a / 2) (b / 2) j i hanz
  by_cases hg : g = 0
  · subst hg; simp [biMult, shiftBi]
  · let s := shiftBi x0 y0 g
    have hs : s ≠ 0 := fun h => hg ((shiftBi_eq_zero_iff x0 y0 g).mp h)
    let degs := s.support.biUnion fun j => (s.coeff j).support.image fun i => i + j
    obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hs
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj)
    have hne : degs.Nonempty := ⟨i + j, Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩⟩
    have hbm : biMult x0 y0 g = degs.min' hne := by unfold biMult; simp only [degs, s, hne, ↓reduceDIte]
    rw [hbm]
    have hmem := Finset.min'_mem degs hne
    rcases Finset.mem_biUnion.mp hmem with ⟨j', _, hi'⟩
    rcases Finset.mem_image.mp hi' with ⟨i', hi'm, heq⟩
    have hpar := hsh_even j' i' (Polynomial.mem_support_iff.mp hi'm)
    omega

end BiPolyAlgebra

/-! ### Part 3: Resultant Invariance & Char-2 `ker(D)` Resultant Divisibility (`T1`, `T3`, `T3-2A`) -/

section KerDResultants

/-- **Resultant reduction modulo `g`:**
For any polynomials `f, g, q : R[X]` over an integral domain `R` with `f.natDegree ≤ df`,
`(f + q * g).natDegree ≤ df`, and `g.natDegree = dg`:
`Polynomial.resultant (f + q * g) g df dg = Polynomial.resultant f g df dg`! -/
theorem resultant_add_mul_right_deg {R : Type*} [CommRing R] [IsDomain R]
    (f g q : R[X]) (df dg : ℕ)
    (hf : f.natDegree ≤ df) (hfq : (f + q * g).natDegree ≤ df) (hg : g.natDegree = dg) :
    Polynomial.resultant (f + q * g) g df dg = Polynomial.resultant f g df dg := by
  by_cases hg0 : g = 0
  · subst hg0; simp
  let K := FractionRing R
  have hRK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let gK : K[X] := g.map (algebraMap R K)
  let L := gK.SplittingField
  have hKL : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  let φ : R →+* L := (algebraMap K L).comp (algebraMap R K)
  have hφ : Function.Injective φ := hKL.comp hRK
  apply hφ
  rw [← Polynomial.resultant_map_map, ← Polynomial.resultant_map_map]
  have hmap_add : (f + q * g).map φ = f.map φ + q.map φ * g.map φ := by
    rw [Polynomial.map_add, Polynomial.map_mul]
  rw [hmap_add]
  have hgL_ne : g.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hg0
  have hgL_deg : (g.map φ).natDegree = dg := by rw [Polynomial.natDegree_map_eq_of_injective hφ, hg]
  have hsplits : (g.map φ).Splits := by
    have heq : g.map φ = gK.map (algebraMap K L) := by simp [φ, gK, Polynomial.map_map]
    rw [heq]; exact Polynomial.SplittingField.splits gK
  have hfac : g.map φ = C (g.map φ).leadingCoeff * ((g.map φ).roots.map fun r => X - C r).prod :=
    hsplits.eq_prod_roots
  have hroots_card : (g.map φ).roots.card = dg := by
    rw [← hgL_deg]; exact hsplits.natDegree_eq_card_roots.symm
  -- Evaluate Res(p, C a * ∏ (X - C r)) = a^df * ∏ p.eval r for BOTH p = f.map φ + q.map φ * g.map φ and p = f.map φ!
  have hres_eval : ∀ (p : L[X]), p.natDegree ≤ df →
      Polynomial.resultant p (g.map φ) df dg =
        (g.map φ).leadingCoeff ^ df * (((-1 : L) ^ df) ^ dg * ((g.map φ).roots.map fun r => p.eval r).prod) := by
    intro p hp
    have hres_prod : ∀ (S : Multiset L),
        Polynomial.resultant p (S.map fun r => X - C r).prod df S.card =
          ((-1 : L) ^ df) ^ S.card * (S.map fun r => p.eval r).prod := by
      intro S
      induction S using Multiset.induction_on with
      | empty => simp [Polynomial.resultant_one_right]
      | cons r T ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
          have hT_deg : (T.map fun a => X - C a).prod.natDegree = T.card := by
            rw [Polynomial.natDegree_multiset_prod]
            · simp
            · intro h0; rcases Multiset.mem_map.mp h0 with ⟨a, _, ha⟩; exact Polynomial.X_sub_C_ne_zero a ha
          have hr_deg : (X - C r : L[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C r
          rw [show T.card + 1 = (X - C r : L[X]).natDegree + (T.map fun a => X - C a).prod.natDegree by omega,
            Polynomial.resultant_mul_right p (X - C r) _ df hp, hr_deg, hT_deg,
            Polynomial.resultant_X_sub_C_right p df r hp, ih, pow_add, pow_one]
          ring
    conv_lhs => rw [hfac]
    have hprod_deg : ((g.map φ).roots.map fun r => X - C r).prod.natDegree = dg := by
      rw [Polynomial.natDegree_multiset_prod, ← hroots_card]
      · simp
      · intro h0; rcases Multiset.mem_map.mp h0 with ⟨a, _, ha⟩; exact Polynomial.X_sub_C_ne_zero a ha
    rw [Polynomial.resultant_C_mul_right,
      ← hroots_card, hres_prod (g.map φ).roots]
  rw [hres_eval (f.map φ + q.map φ * g.map φ) (by rw [← hmap_add]; exact Polynomial.natDegree_map_le.trans hfq),
    hres_eval (f.map φ) (Polynomial.natDegree_map_le.trans hf)]
  congr 1; congr 1; congr 1
  apply Multiset.map_congr rfl; intro r hr
  have hroot : (g.map φ).eval r = 0 := (Polynomial.mem_roots hgL_ne).mp hr
  simp [Polynomial.eval_add, Polynomial.eval_mul, hroot]

/-- Nonzero resultant over a field `F` from `IsRelPrime` in `BiPoly F = (F[X])[Y]` (or `(RatFunc F)[Y]`). -/
theorem resultant_ne_zero_of_coprime_ratFunc {F : Type*} [Field F]
    (f g : BiPoly F) (hfnz : f ≠ 0) (hgnz : g ≠ 0)
    (hcop : IsRelPrime (f.map (algebraMap (Polynomial F) (RatFunc F)))
      (g.map (algebraMap (Polynomial F) (RatFunc F)))) :
    Polynomial.resultant f g f.natDegree g.natDegree ≠ 0 := by
  classical
  let ψ : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hψ : Function.Injective ψ := IsFractionRing.injective (Polynomial F) (RatFunc F)
  intro h0
  have h0K : Polynomial.resultant (f.map ψ) (g.map ψ) (f.map ψ).natDegree (g.map ψ).natDegree = 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective hψ, Polynomial.natDegree_map_eq_of_injective hψ,
      Polynomial.resultant_map_map, h0, map_zero]
  have hcop' : IsCoprime (f.map ψ) (g.map ψ) := by
    obtain ⟨u, hu⟩ := hcop (EuclideanDomain.gcd_dvd_left (f.map ψ) (g.map ψ))
      (EuclideanDomain.gcd_dvd_right (f.map ψ) (g.map ψ))
    refine ⟨EuclideanDomain.gcdA (f.map ψ) (g.map ψ) * ↑u⁻¹,
            EuclideanDomain.gcdB (f.map ψ) (g.map ψ) * ↑u⁻¹, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (f.map ψ) (g.map ψ)
    rw [← hu] at hbez
    calc EuclideanDomain.gcdA (f.map ψ) (g.map ψ) * ↑u⁻¹ * f.map ψ +
          EuclideanDomain.gcdB (f.map ψ) (g.map ψ) * ↑u⁻¹ * g.map ψ
        = (f.map ψ * EuclideanDomain.gcdA (f.map ψ) (g.map ψ) +
            g.map ψ * EuclideanDomain.gcdB (f.map ψ) (g.map ψ)) * ↑u⁻¹ := by ring
      _ = ↑u * ↑u⁻¹ := by rw [← hbez]
      _ = 1 := Units.mul_inv u
  exact Polynomial.resultant_ne_zero (f.map ψ) (g.map ψ) hcop' h0K

/-- Helper: if `f : BiPoly F` has `f.coeff j = 0` for all odd `j`, then `f = Polynomial.expand (Polynomial F) 2 fHalf`! -/
lemma exists_expand2_of_even_Y {R : Type*} [CommRing R] (f : R[X])
    (heven : ∀ j, j % 2 = 1 → f.coeff j = 0) :
    ∃ g : R[X], f = Polynomial.expand R 2 g ∧ 2 * g.natDegree ≤ f.natDegree ∧
      (∀ j, g.coeff j = f.coeff (2 * j)) := by
  let g : R[X] := ∑ j ∈ Finset.range (f.natDegree / 2 + 1), Polynomial.monomial j (f.coeff (2 * j))
  have hg_c : ∀ j, g.coeff j = f.coeff (2 * j) := by
    intro j
    dsimp [g]; rw [finset_sum_coeff]
    by_cases hj : j < f.natDegree / 2 + 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      intro k hk; have := Finset.mem_range.mp hk; simp [Polynomial.coeff_monomial, show k ≠ j by omega]
  have hexp : f = Polynomial.expand R 2 g := by
    ext n
    rw [Polynomial.coeff_expand (by norm_num : 0 < 2)]
    by_cases h2 : 2 ∣ n
    · rw [if_pos h2, hg_c, show 2 * (n / 2) = n by omega]
    · rw [if_neg h2]; exact heven n (by omega)
  have hdeg : 2 * g.natDegree ≤ f.natDegree := by
    have : g.natDegree ≤ f.natDegree / 2 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro j hj
      rw [hg_c]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    omega
  exact ⟨g, hexp, hdeg, hg_c⟩

lemma shiftBi_expand2 {F : Type*} [Field F] [CharP F 2] (x0 y0 : F) (g0 : BiPoly F) :
    shiftBi x0 y0 (Polynomial.expand (Polynomial F) 2 g0) =
      Polynomial.expand (Polynomial F) 2
        ((g0.map (Polynomial.compRingHom (C x0 + X))).comp (C (C (y0 ^ 2)) + X)) := by
  unfold shiftBi
  have h2 : (C (C y0) + X : BiPoly F) ^ 2 = C (C (y0 ^ 2)) + X ^ 2 := by
    have h2bi : (2 : BiPoly F) = 0 := CharTwo.two_eq_zero
    calc (C (C y0) + X : BiPoly F) ^ 2 = C (C y0) ^ 2 + 2 * C (C y0) * X + X ^ 2 := by ring
      _ = C (C (y0 ^ 2)) + X ^ 2 := by rw [h2bi, map_pow, map_pow]; ring
  induction g0 using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, Polynomial.map_add, Polynomial.add_comp, ha, hb, Polynomial.map_add, Polynomial.add_comp, map_add]
  | monomial n c =>
      rw [Polynomial.expand_monomial, Polynomial.map_monomial, Polynomial.map_monomial,
        Polynomial.monomial_comp, Polynomial.monomial_comp,
        map_mul, map_pow, Polynomial.expand_C, map_add, Polynomial.expand_C, Polynomial.expand_X,
        mul_comm n 2, pow_mul, h2]

lemma coeff_comp_C_add_X_top {F : Type*} [Field F] (y0 : F) (p : BiPoly F) (n : ℕ)
    (hpn : p.natDegree ≤ n) : (p.comp (C (C y0) + X)).coeff n = p.coeff n := by
  conv_lhs => rw [p.as_sum_range' (n + 1) (by omega)]
  rw [Polynomial.sum_comp, finset_sum_coeff, Finset.sum_eq_single n]
  · rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul, add_comm, add_pow,
      finset_sum_coeff, Finset.sum_eq_single n]
    · simp [Polynomial.coeff_X_pow]
    · intro l _ hne
      have : X ^ l * (C (C y0) : BiPoly F) ^ (n - l) * (Nat.choose n l : BiPoly F) =
          C (C (y0 ^ (n - l) * (Nat.choose n l : F))) * X ^ l := by
        simp only [map_mul, map_pow, map_natCast]; ring
      rw [this, Polynomial.coeff_C_mul_X_pow, if_neg hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro m hm hne
    have hlt : m < n := by have := Finset.mem_range.mp hm; omega
    rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul]
    have hdeg : ((C (C y0) + X : BiPoly F) ^ m).natDegree ≤ m :=
      Polynomial.natDegree_pow_le.trans (by
        have : (C (C y0) + X : BiPoly F).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
        nlinarith only [this])
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := (C (C y0) + X : BiPoly F) ^ m) (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **Table 1 Local Resultant Divisibility (`kerD1_resY_ord`):**
For `Fpoly ∈ K_{W_F}(1)` over `[Field F] [CharP F 2]` with `twOrdGE (localShift F) k`,
`d0 = (Fpoly.coeff 0).natDegree`, `d1 = (Fpoly.coeff 1).natDegree` (`2 ≤ d1`), `dp = max d0 (d1 + 1)`:
`(X - C x0) ^ resYKerD1Ord d0 d1 k ∣ (Fpoly.coeff 1).leadingCoeff ^ (dp - d0) * Res_Y(f0, f1; d0, d1)`! -/
theorem kerD1_resY_ord {F : Type*} [Field F] [CharP F 2] {wY W_F k : ℕ} (hwY : 0 < wY)
    (x0 y0 : F) (f_coord : KerDIdx wY W_F 1 → F)
    (hvan : twOrdGE (∑ e : KerDIdx wY W_F 1, locC (f_coord e) * kerDLocalPoly x0 y0 e.1) k) :
    let Fpoly : ContactPoly F := ∑ e : KerDIdx wY W_F 1, cC (f_coord e) * kerDBasisPoly e.1
    let d0 := (Fpoly.coeff 0).natDegree
    let d1 := (Fpoly.coeff 1).natDegree
    let dp := max d0 (d1 + 1)
    2 ≤ d1 →
    (X - C x0) ^ resYKerD1Ord d0 d1 k ∣
      (Fpoly.coeff 1).leadingCoeff ^ (dp - d0) *
        Polynomial.resultant (Fpoly.coeff 0) (Fpoly.coeff 1) d0 d1 := by
  intro Fpoly d0 d1 dp hd1
  by_cases hk0 : k = 0
  · subst hk0; simp [resYKerD1Ord]
  have hk_ne : (k == 0) = false := beq_false_of_ne hk0
  have hdg_ne : (d1 / 2 == 0) = false := beq_false_of_ne (by omega)
  unfold resYKerD1Ord
  simp only [hk_ne, hdg_ne, Bool.false_eq_true, ↓reduceIte, resOrdWeighted2Fast_eq]
  -- Helper: X^a ∣ R ∧ X^b ∣ R → X^(max a b) ∣ R
  have hdvd_max : ∀ (a b : ℕ) (R : Polynomial F),
      (X - C x0) ^ a ∣ R → (X - C x0) ^ b ∣ R → (X - C x0) ^ max a b ∣ R := by
    intro a b R ha hb; rcases le_total a b with h | h
    · rwa [Nat.max_eq_right h]
    · rwa [Nat.max_eq_left h]
  apply hdvd_max
  · -- Branch 1: vKer = resOrdWeighted dp (4*k + 2) (d1 / 2) (2*k - 1) 2 - 2 * (d1 / 2)!
    obtain ⟨_, hbm1⟩ := kerD1_local_ords hwY x0 y0 f_coord hvan
    obtain ⟨Pe, Po, hdecomp, hPe_d, hPo_d, _, _, hP_ord⟩ := kerD1_weighted_decomp hwY x0 y0 f_coord hvan
    -- Show shiftBi x0 y0 (Fpoly.coeff 1) has ONLY even Y-powers (since f_1 ∈ F[X, Y^2])!
    have hf1_ev : ∀ j, j % 2 = 1 → (shiftBi x0 y0 (Fpoly.coeff 1)).coeff j = 0 := by
      have hf1_0 : ∀ j, j % 2 = 1 → (Fpoly.coeff 1).coeff j = 0 := by
        intro j hj
        dsimp [Fpoly]; rw [finset_sum_coeff, finset_sum_coeff]
        apply Finset.sum_eq_zero; intro ⟨⟨k1, r1, b1, a1⟩, he⟩ _
        have hm := (mem_kerDIdxFinset_iff wY W_F 1 hwY k1 r1 b1 a1).mp he
        unfold kerDBasisPoly cC cR cY cX; dsimp only
        rcases (show (k1 = 0 ∧ r1 = 0) ∨ (k1 = 1 ∧ r1 = 0) ∨ (k1 = 0 ∧ r1 = 1) by omega) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [pow_zero, pow_zero, one_mul, one_mul,
            show C (C (C (f_coord ⟨(0, 0, b1, a1), he⟩))) * ((C (C X) ^ 2) ^ a1 * (C X ^ 2) ^ b1) =
              C (C (C (f_coord ⟨(0, 0, b1, a1), he⟩)) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) by
              simp only [map_mul, map_pow]; ring,
            Polynomial.coeff_C, if_neg (by omega), Polynomial.coeff_zero]
        · rw [pow_one, pow_zero, mul_one,
            show C (C (C (f_coord ⟨(1, 0, b1, a1), he⟩))) * (X * (C (C X) ^ 2) ^ a1 * (C X ^ 2) ^ b1) =
              C (C (C (f_coord ⟨(1, 0, b1, a1), he⟩)) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) * X by
              simp only [map_mul, map_pow]; ring,
            Polynomial.coeff_C_mul_X, if_pos rfl,
            show C (C (f_coord ⟨(1, 0, b1, a1), he⟩)) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1 =
              C (C (f_coord ⟨(1, 0, b1, a1), he⟩) * (X ^ 2) ^ a1) * X ^ (2 * b1) by
              simp only [map_mul, map_pow, pow_mul],
            Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
        · rw [pow_zero, pow_one, one_mul,
            show C (C (C (f_coord ⟨(0, 1, b1, a1), he⟩))) * ((C X + C (C X) * X) * (C (C X) ^ 2) ^ a1 * (C X ^ 2) ^ b1) =
              C (C (C (f_coord ⟨(0, 1, b1, a1), he⟩)) * X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) +
              C (C (C (f_coord ⟨(0, 1, b1, a1), he⟩)) * C X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) * X by
              simp only [map_mul, map_pow, map_add]; ring,
            Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega), zero_add,
            Polynomial.coeff_C_mul_X, if_pos rfl,
            show C (C (f_coord ⟨(0, 1, b1, a1), he⟩)) * C X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1 =
              C (C (f_coord ⟨(0, 1, b1, a1), he⟩) * X * (X ^ 2) ^ a1) * X ^ (2 * b1) by
              simp only [map_mul, map_pow, pow_mul],
            Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      obtain ⟨g0, hg0_eq, _, _⟩ := exists_expand2_of_even_Y (Fpoly.coeff 1) hf1_0
      have hsh_exp : shiftBi x0 y0 (Fpoly.coeff 1) =
          Polynomial.expand (Polynomial F) 2
            ((g0.map (Polynomial.compRingHom (C x0 + X))).comp (C (C (y0 ^ 2)) + X)) := by
        rw [hg0_eq, shiftBi_expand2]
      intro j hj
      rw [hsh_exp, Polynomial.coeff_expand (by norm_num : 0 < 2), if_neg (by omega)]
    have hd1_even : d1 % 2 = 0 := by
      have hf1_ne : Fpoly.coeff 1 ≠ 0 := by intro h0; simp [d1, h0] at hd1
      have hsh_deg : (shiftBi x0 y0 (Fpoly.coeff 1)).natDegree = d1 := by
        unfold shiftBi
        have hlc : ((Fpoly.coeff 1).map (Polynomial.compRingHom (C x0 + X))).natDegree = d1 := by
          apply Polynomial.natDegree_map_eq_of_injective
          intro p q hpq
          have := congrArg (fun r => r.comp (X - C x0)) hpq
          simpa [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.comp_X] using this
        have hcomp : ∀ (p : BiPoly F) (c : Polynomial F), (p.comp (C c + X)).natDegree = p.natDegree := by
          intro p c
          apply le_antisymm
          · refine Polynomial.natDegree_comp_le.trans ?_
            have h1 : (C c + X : BiPoly F).natDegree ≤ 1 :=
              (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
            nlinarith only [h1]
          · have hback : ((p.comp (C c + X)).comp (C (-c) + X)).natDegree = p.natDegree := by
              rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
                show C c + (C (-c) + X) = X by rw [← add_assoc, ← map_add, add_neg_cancel, map_zero, zero_add],
                Polynomial.comp_X]
            rw [← hback]
            refine Polynomial.natDegree_comp_le.trans ?_
            have h1 : (C (-c) + X : BiPoly F).natDegree ≤ 1 :=
              (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
            nlinarith only [h1]
        rw [hcomp, hlc]
      by_contra hodd
      have hnz : (shiftBi x0 y0 (Fpoly.coeff 1)).coeff d1 ≠ 0 := by
        rw [← hsh_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr
          (fun h => hf1_ne ((shiftBi_eq_zero_iff x0 y0 _).mp h))
      exact hnz (hf1_ev d1 (by omega))
    obtain ⟨g1, hg1_eq, _, hg1_c⟩ := exists_expand2_of_even_Y (shiftBi x0 y0 (Fpoly.coeff 1)) hf1_ev
    have hsh1_deg : (shiftBi x0 y0 (Fpoly.coeff 1)).natDegree = d1 := by
      have hf1_ne : Fpoly.coeff 1 ≠ 0 := by intro h0; simp [d1, h0] at hd1
      unfold shiftBi
      have hinj : Function.Injective (Polynomial.compRingHom (C x0 + X) : Polynomial F →+* Polynomial F) := by
        intro p q hpq; have := congrArg (fun r => r.comp (X - C x0)) hpq
        simpa [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.comp_X] using this
      have h1 : ((Fpoly.coeff 1).map (Polynomial.compRingHom (C x0 + X))).natDegree = d1 :=
        Polynomial.natDegree_map_eq_of_injective hinj _
      have hcomp : ∀ (p : BiPoly F) (c : Polynomial F), (p.comp (C c + X)).natDegree = p.natDegree := by
        intro p c; apply le_antisymm
        · refine Polynomial.natDegree_comp_le.trans ?_
          have h2 : (C c + X : BiPoly F).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
          nlinarith only [h2]
        · have hb : ((p.comp (C c + X)).comp (C (-c) + X)).natDegree = p.natDegree := by
            rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
              show C c + (C (-c) + X) = X by rw [← add_assoc, ← map_add, add_neg_cancel, map_zero, zero_add],
              Polynomial.comp_X]
          rw [← hb]; refine Polynomial.natDegree_comp_le.trans ?_
          have h2 : (C (-c) + X : BiPoly F).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
          nlinarith only [h2]
      rw [hcomp, h1]
    have hg1_deg : g1.natDegree = d1 / 2 := by
      have h2 := Polynomial.natDegree_expand (R := Polynomial F) 2 g1
      rw [← hg1_eq, hsh1_deg] at h2; omega
    have hg1_ord : weightedOrdGE 2 (2 * k - 1) g1 := by
      intro j; rw [hg1_c j]
      simpa only [one_mul] using (biMultGE_iff_weightedOrdGE_one x0 y0 (Fpoly.coeff 1) (2 * k - 1)).mp hbm1 (2 * j)
    have hPe2 : 2 * Pe.natDegree ≤ dp := by dsimp [dp, d0, d1, Fpoly] at *; omega
    have hPo2 : 2 * Po.natDegree + 1 ≤ dp := by dsimp [dp, d0, d1, Fpoly] at *; omega
    have hres_eq1 : Polynomial.resultant (shiftBi x0 y0 (Fpoly.coeff 0) * C X + shiftBi x0 y0 (Fpoly.coeff 1) * X)
        (shiftBi x0 y0 (Fpoly.coeff 1)) dp d1 =
        Polynomial.resultant (Pe ^ 2 + X * Po ^ 2) g1 dp (d1 / 2) := by
      conv_lhs => rw [hdecomp, hg1_eq, show d1 = 2 * (d1 / 2) by omega]
      exact resultant_expand2 Pe Po g1 dp (d1 / 2) hPe2 hPo2 hg1_deg
    have hsh0_deg : (shiftBi x0 y0 (Fpoly.coeff 0)).natDegree ≤ d0 := by
      unfold shiftBi; refine Polynomial.natDegree_comp_le.trans ?_
      have hm : ((Fpoly.coeff 0).map (Polynomial.compRingHom (C x0 + X))).natDegree ≤ d0 := Polynomial.natDegree_map_le
      have hX : (C (C y0) + X : BiPoly F).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      nlinarith only [hm, hX]
    have hres_eq2 : Polynomial.resultant (shiftBi x0 y0 (Fpoly.coeff 0) * C X + shiftBi x0 y0 (Fpoly.coeff 1) * X)
        (shiftBi x0 y0 (Fpoly.coeff 1)) dp d1 =
        X ^ d1 * (shiftBi x0 y0 (Fpoly.coeff 1)).leadingCoeff ^ (dp - d0) *
          Polynomial.resultant (shiftBi x0 y0 (Fpoly.coeff 0)) (shiftBi x0 y0 (Fpoly.coeff 1)) d0 d1 := by
      have hdeg_lhs : (shiftBi x0 y0 (Fpoly.coeff 0) * C X).natDegree ≤ dp := by
        refine Polynomial.natDegree_mul_le.trans ?_; simp only [Polynomial.natDegree_C, add_zero]
        exact hsh0_deg.trans (le_max_left _ _)
      have hdeg_sum : (shiftBi x0 y0 (Fpoly.coeff 0) * C X + X * shiftBi x0 y0 (Fpoly.coeff 1)).natDegree ≤ dp := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le hdeg_lhs ?_)
        refine Polynomial.natDegree_mul_le.trans ?_
        have : (X : BiPoly F).natDegree = 1 := Polynomial.natDegree_X
        rw [this, hsh1_deg]; dsimp [dp]; omega
      have hneg1 : (-1 : Polynomial F) = 1 := CharTwo.neg_eq 1
      conv_lhs =>
        rw [mul_comm (shiftBi x0 y0 (Fpoly.coeff 1)) X,
          resultant_add_mul_right_deg _ _ X dp d1 hdeg_lhs hdeg_sum hsh1_deg,
          mul_comm (shiftBi x0 y0 (Fpoly.coeff 0)) (C X),
          Polynomial.resultant_C_mul_left,
          show dp = d0 + (dp - d0) by dsimp [dp]; omega,
          Polynomial.resultant_add_left_deg _ _ d0 d1 (dp - d0) hsh0_deg,
          show (shiftBi x0 y0 (Fpoly.coeff 1)).coeff d1 = (shiftBi x0 y0 (Fpoly.coeff 1)).leadingCoeff by
            rw [Polynomial.leadingCoeff, hsh1_deg],
          hneg1, one_pow, one_mul]
      ring
    have hdvd_V : X ^ resOrdWeighted dp (4 * k + 2) (d1 / 2) (2 * k - 1) 2 ∣
        Polynomial.resultant (Pe ^ 2 + X * Po ^ 2) g1 dp (d1 / 2) := by
      apply pow_dvd_resultant_of_weighted_ord X (Pe ^ 2 + X * Po ^ 2) g1 dp (4 * k + 2) (d1 / 2) (2 * k - 1) 2
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_pow_le.trans hPe2
        · refine Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_X]
          have := Polynomial.natDegree_pow_le (p := Po) (n := 2)
          omega
      · exact le_of_eq hg1_deg
      · exact hP_ord
      · exact hg1_ord
    rw [← hres_eq1, hres_eq2] at hdvd_V
    -- Cancel X ^ d1 = X ^ (2 * (d1 / 2))!
    have hdvd_sh : X ^ (resOrdWeighted dp (4 * k + 2) (d1 / 2) (2 * k - 1) 2 - 2 * (d1 / 2)) ∣
        (shiftBi x0 y0 (Fpoly.coeff 1)).leadingCoeff ^ (dp - d0) *
          Polynomial.resultant (shiftBi x0 y0 (Fpoly.coeff 0)) (shiftBi x0 y0 (Fpoly.coeff 1)) d0 d1 := by
      have hd1_eq : 2 * (d1 / 2) = d1 := by omega
      rw [hd1_eq]
      by_cases hle : d1 ≤ resOrdWeighted dp (4 * k + 2) (d1 / 2) (2 * k - 1) 2
      · have hsplit : (X : Polynomial F) ^ resOrdWeighted dp (4 * k + 2) (d1 / 2) (2 * k - 1) 2 =
            (X : Polynomial F) ^ d1 * (X : Polynomial F) ^ (resOrdWeighted dp (4 * k + 2) (d1 / 2) (2 * k - 1) 2 - d1) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [hsplit, mul_assoc] at hdvd_V
        exact (mul_dvd_mul_iff_left (pow_ne_zero d1 Polynomial.X_ne_zero)).mp hdvd_V
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), pow_zero]; exact one_dvd _
    -- Identify (shiftBi f1).leadingCoeff = (f1.leadingCoeff).comp (C x0 + X) and shift resultant!
    have hlc_sh : (shiftBi x0 y0 (Fpoly.coeff 1)).leadingCoeff =
        (Fpoly.coeff 1).leadingCoeff.comp (C x0 + X) := by
      rw [Polynomial.leadingCoeff, hsh1_deg]
      unfold shiftBi
      have hmap_deg : ((Fpoly.coeff 1).map (Polynomial.compRingHom (C x0 + X))).natDegree ≤ d1 :=
        Polynomial.natDegree_map_le
      rw [coeff_comp_C_add_X_top y0 _ d1 hmap_deg, Polynomial.coeff_map, Polynomial.leadingCoeff]; rfl
    rw [hlc_sh, resultant_shiftBi x0 y0 (Fpoly.coeff 0) (Fpoly.coeff 1) d0 d1 le_rfl le_rfl,
      ← Polynomial.pow_comp, ← Polynomial.mul_comp] at hdvd_sh
    exact X_sub_C_pow_dvd_of_comp_shift x0 _ _ hdvd_sh
  · -- Branch 2: vPln = resOrdExact d0 (2*k - 1) d1 (2*k - 1) + (dp - d0) * (2*k - 1 - d1)!
    obtain ⟨hbm0, hbm1⟩ := kerD1_local_ords hwY x0 y0 f_coord hvan
    have h1 := pow_dvd_leadingCoeff_of_biMultGE x0 y0 (Fpoly.coeff 1) d1 (2 * k - 1) rfl hbm1
    have h1p : (X - C x0) ^ ((dp - d0) * (2 * k - 1 - d1)) ∣ (Fpoly.coeff 1).leadingCoeff ^ (dp - d0) := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd h1 (dp - d0)
    have h2s := pow_dvd_resultant_of_biMultGE x0 y0 (Fpoly.coeff 0) (Fpoly.coeff 1) d0 (2 * k - 1) d1 (2 * k - 1)
      hbm0 hbm1 le_rfl le_rfl
    rw [resultant_shiftBi x0 y0 (Fpoly.coeff 0) (Fpoly.coeff 1) d0 d1 le_rfl le_rfl] at h2s
    have h2 := X_sub_C_pow_dvd_of_comp_shift x0 _ _ h2s
    rw [add_comm, pow_add]
    exact mul_dvd_mul h1p h2

end KerDResultants
end B6407SmallAlg
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407SmallAlgPart1

-- merged module Binary6407SmallAlgPart2
section Merged_Binary6407SmallAlgPart2

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

/-!
# Tables 1, 2, 3, and 3-2B: Contiguous Certificate Coverage, Char-2 Resultant & UFD Algebra

Provides:
1. `decide`-verified contiguous coverage theorems (`exists_t1Cert`, `exists_t2Cert`, `exists_t3Cert`)
   over `B6407CertsT1`, `B6407CertsT2`, and `B6407CertsT3` (`O(n)` synchronized cover check for T3!).
2. Multiplicativity of `wdegBi` (`wdegBi_mul`) and exact 2D multiplicity `biMult` (`biMult_mul`,
   `biMult_even_of_in_F_X2_Y2`).
3. Resultant shift/cancellation identity (`resultant_add_mul_right_deg`) and char-2 `ker(D)`
   resultant divisibility theorems:
   - `kerD1_resY_ord` (Table 1 `v_ker` + `v_pln`),
   - `kerD2_resY_f0_g_ord` (Table 3 general `v_ker` + `v_pln` and 2B `q, g_1`),
   - `kerD2_resY_f0_g_2A_ord` (Table 3 Subcase 2A `g = q(X) * g_e(X^2, Y^2)`).
4. Char-2 `ker(D)` UFD decomposition for `deg_R = 2` (`kerD2_gcd_decomp` and `kerD2_2A_2B_dichotomy`).
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407SmallAlg

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial  B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6401KerD2 B6407IntFarkas B6407IntSmallCerts
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
section KerDResultants

/-- **Table 3 General Local Resultant Divisibility (`kerD2_resY_f0_g_ord`):**
For `Fpoly ∈ K_{W_F}(2)` with `twOrdGE (localShift F) k`, ANY `g ∈ F[X, Y^2]` (`g = expand 2 gHalf`)
dividing BOTH `Fpoly.coeff 1` and `Fpoly.coeff 2`, with `dg = g.natDegree` even, `r = biMult x0 y0 g`,
and `dStar ≥ max (Fpoly.coeff 0).natDegree (max ((Fpoly.coeff 2).natDegree + 2) ((Fpoly.coeff 1).natDegree + 1))`:
BOTH `v_ker = resOrdWeighted dStar (4*k + 4) (dg / 2) r 2 - 2 * dg` AND
`v_pln = resOrdExact d0 (2*k - 2) dg r + (dStar - d0) * (r - dg)` divide
`g.leadingCoeff ^ (dStar - d0) * Polynomial.resultant (Fpoly.coeff 0) g d0 dg`! -/
theorem kerD2_resY_f0_g_ord {F : Type*} [Field F] [CharP F 2] {wY W_F k : ℕ} (hwY : 0 < wY)
    (x0 y0 : F) (f_coord : KerDIdx wY W_F 2 → F)
    (hvan : twOrdGE (∑ e : KerDIdx wY W_F 2, locC (f_coord e) * kerDLocalPoly x0 y0 e.1) k)
    (g : BiPoly F) (hg_ne : g ≠ 0) (hg_ev : ∀ j, j % 2 = 1 → g.coeff j = 0)
    (hdvd1 : g ∣ (∑ e : KerDIdx wY W_F 2, cC (f_coord e) * kerDBasisPoly e.1).coeff 1)
    (hdvd2 : g ∣ (∑ e : KerDIdx wY W_F 2, cC (f_coord e) * kerDBasisPoly e.1).coeff 2)
    (dStar : ℕ)
    (hdStar : max ((∑ e : KerDIdx wY W_F 2, cC (f_coord e) * kerDBasisPoly e.1).coeff 0).natDegree
        (max (((∑ e : KerDIdx wY W_F 2, cC (f_coord e) * kerDBasisPoly e.1).coeff 2).natDegree + 2)
          (((∑ e : KerDIdx wY W_F 2, cC (f_coord e) * kerDBasisPoly e.1).coeff 1).natDegree + 1)) ≤ dStar) :
    let Fpoly : ContactPoly F := ∑ e : KerDIdx wY W_F 2, cC (f_coord e) * kerDBasisPoly e.1
    let d0 := (Fpoly.coeff 0).natDegree
    let dg := g.natDegree
    let r := biMult x0 y0 g
    (X - C x0) ^ (resOrdWeighted dStar (4 * k + 4) (dg / 2) r 2 - 2 * dg) ∣
      g.leadingCoeff ^ (dStar - d0) * Polynomial.resultant (Fpoly.coeff 0) g d0 dg ∧
    (X - C x0) ^ (resOrdExact d0 (2 * k - 2) dg r + (dStar - d0) * (r - dg)) ∣
      g.leadingCoeff ^ (dStar - d0) * Polynomial.resultant (Fpoly.coeff 0) g d0 dg := by
  intro Fpoly d0 dg r
  have hd0_le : d0 ≤ dStar := le_trans (le_max_left _ _) hdStar
  have hd1_le : (Fpoly.coeff 1).natDegree + 1 ≤ dStar :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hdStar
  have hd2_le : (Fpoly.coeff 2).natDegree + 2 ≤ dStar :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hdStar
  obtain ⟨hbm0, _, _, Pe, Po, hdecomp, hPe_d, hPo_d, _, _, hP_ord⟩ := kerD2_local_ords hwY x0 y0 f_coord hvan
  have hbmg : biMultGE x0 y0 g r := biMultGE_biMult x0 y0 g
  constructor
  · -- Branch 1: v_ker!
    obtain ⟨g0, hg0_eq, _, _⟩ := exists_expand2_of_even_Y g hg_ev
    have hsh_exp : shiftBi x0 y0 g =
        Polynomial.expand (Polynomial F) 2
          ((g0.map (Polynomial.compRingHom (C x0 + X))).comp (C (C (y0 ^ 2)) + X)) := by
      rw [hg0_eq, shiftBi_expand2]
    set g1 : BiPoly F := (g0.map (Polynomial.compRingHom (C x0 + X))).comp (C (C (y0 ^ 2)) + X)
    have hshg_deg : (shiftBi x0 y0 g).natDegree = dg := by
      unfold shiftBi
      have hinj : Function.Injective (Polynomial.compRingHom (C x0 + X) : Polynomial F →+* Polynomial F) := by
        intro p q hpq; have := congrArg (fun r => r.comp (X - C x0)) hpq
        simpa [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.comp_X] using this
      have h1 : (g.map (Polynomial.compRingHom (C x0 + X))).natDegree = dg :=
        Polynomial.natDegree_map_eq_of_injective hinj _
      have hcomp : ∀ (p : BiPoly F) (c : Polynomial F), (p.comp (C c + X)).natDegree = p.natDegree := by
        intro p c; apply le_antisymm
        · refine Polynomial.natDegree_comp_le.trans ?_
          have h2 : (C c + X : BiPoly F).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
          nlinarith only [h2]
        · have hb : ((p.comp (C c + X)).comp (C (-c) + X)).natDegree = p.natDegree := by
            rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
              show C c + (C (-c) + X) = X by rw [← add_assoc, ← map_add, add_neg_cancel, map_zero, zero_add],
              Polynomial.comp_X]
          rw [← hb]; refine Polynomial.natDegree_comp_le.trans ?_
          have h2 : (C (-c) + X : BiPoly F).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
          nlinarith only [h2]
      rw [hcomp, h1]
    have hdg_ev : dg % 2 = 0 := by
      have h2 := Polynomial.natDegree_expand (R := Polynomial F) 2 g1
      rw [← hsh_exp, hshg_deg] at h2; omega
    have hg1_deg : g1.natDegree = dg / 2 := by
      have h2 := Polynomial.natDegree_expand (R := Polynomial F) 2 g1
      rw [← hsh_exp, hshg_deg] at h2; omega
    have hg1_ord : weightedOrdGE 2 r g1 := by
      intro j
      have hc : (shiftBi x0 y0 g).coeff (2 * j) = g1.coeff j := by
        rw [hsh_exp, Polynomial.coeff_expand (by norm_num : 0 < 2), if_pos ⟨j, rfl⟩,
          Nat.mul_div_cancel_left j (by norm_num)]
      rw [← hc]
      simpa only [one_mul] using (biMultGE_iff_weightedOrdGE_one x0 y0 g r).mp hbmg (2 * j)
    have hPe2 : 2 * Pe.natDegree ≤ dStar := by omega
    have hPo2 : 2 * Po.natDegree + 1 ≤ dStar := by omega
    have hres_eq1 : Polynomial.resultant
        (shiftBi x0 y0 (Fpoly.coeff 0) * C (X ^ 2) +
         shiftBi x0 y0 (Fpoly.coeff 1) * (C X * X) +
         shiftBi x0 y0 (Fpoly.coeff 2) * X ^ 2)
        (shiftBi x0 y0 g) dStar dg =
        Polynomial.resultant (Pe ^ 2 + X * Po ^ 2) g1 dStar (dg / 2) := by
      conv_lhs => rw [hdecomp, hsh_exp, show dg = 2 * (dg / 2) by omega]
      exact resultant_expand2 Pe Po g1 dStar (dg / 2) hPe2 hPo2 hg1_deg
    rcases hdvd1 with ⟨h1, hh1⟩
    rcases hdvd2 with ⟨h2, hh2⟩
    have hsh0_deg : (shiftBi x0 y0 (Fpoly.coeff 0)).natDegree ≤ d0 := by
      unfold shiftBi; refine Polynomial.natDegree_comp_le.trans ?_
      have hm : ((Fpoly.coeff 0).map (Polynomial.compRingHom (C x0 + X))).natDegree ≤ d0 := Polynomial.natDegree_map_le
      have hX : (C (C y0) + X : BiPoly F).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      nlinarith only [hm, hX]
    have hsh1_deg : (shiftBi x0 y0 (Fpoly.coeff 1)).natDegree ≤ (Fpoly.coeff 1).natDegree := by
      unfold shiftBi; refine Polynomial.natDegree_comp_le.trans ?_
      have hm : ((Fpoly.coeff 1).map (Polynomial.compRingHom (C x0 + X))).natDegree ≤ (Fpoly.coeff 1).natDegree := Polynomial.natDegree_map_le
      have hX : (C (C y0) + X : BiPoly F).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      nlinarith only [hm, hX]
    have hsh2_deg : (shiftBi x0 y0 (Fpoly.coeff 2)).natDegree ≤ (Fpoly.coeff 2).natDegree := by
      unfold shiftBi; refine Polynomial.natDegree_comp_le.trans ?_
      have hm : ((Fpoly.coeff 2).map (Polynomial.compRingHom (C x0 + X))).natDegree ≤ (Fpoly.coeff 2).natDegree := Polynomial.natDegree_map_le
      have hX : (C (C y0) + X : BiPoly F).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      nlinarith only [hm, hX]
    have hres_eq2 : Polynomial.resultant
        (shiftBi x0 y0 (Fpoly.coeff 0) * C (X ^ 2) +
         shiftBi x0 y0 (Fpoly.coeff 1) * (C X * X) +
         shiftBi x0 y0 (Fpoly.coeff 2) * X ^ 2)
        (shiftBi x0 y0 g) dStar dg =
        X ^ (2 * dg) * (shiftBi x0 y0 g).leadingCoeff ^ (dStar - d0) *
          Polynomial.resultant (shiftBi x0 y0 (Fpoly.coeff 0)) (shiftBi x0 y0 g) d0 dg := by
      set qmul : BiPoly F := shiftBi x0 y0 h1 * (C X * X) + shiftBi x0 y0 h2 * X ^ 2
      have hrew : shiftBi x0 y0 (Fpoly.coeff 0) * C (X ^ 2) +
          shiftBi x0 y0 (Fpoly.coeff 1) * (C X * X) +
          shiftBi x0 y0 (Fpoly.coeff 2) * X ^ 2 =
          shiftBi x0 y0 (Fpoly.coeff 0) * C (X ^ 2) + qmul * shiftBi x0 y0 g := by
        dsimp [qmul]; rw [hh1, hh2, shiftBi_mul, shiftBi_mul]; ring
      have hdeg0 : (shiftBi x0 y0 (Fpoly.coeff 0) * C (X ^ 2)).natDegree ≤ dStar := by
        refine Polynomial.natDegree_mul_le.trans ?_; simp only [Polynomial.natDegree_C, add_zero]; omega
      have hdegS : (shiftBi x0 y0 (Fpoly.coeff 0) * C (X ^ 2) + qmul * shiftBi x0 y0 g).natDegree ≤ dStar := by
        rw [← hrew]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hdeg0 ?_)) ?_)
        · refine Polynomial.natDegree_mul_le.trans ?_
          have hCX : (C X * X : BiPoly F).natDegree ≤ 1 :=
            Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X])
          omega
        · refine Polynomial.natDegree_mul_le.trans ?_
          have hX2 : (X ^ 2 : BiPoly F).natDegree ≤ 2 :=
            Polynomial.natDegree_pow_le.trans (by simp [Polynomial.natDegree_X])
          omega
      have hneg1 : (-1 : Polynomial F) = 1 := CharTwo.neg_eq 1
      conv_lhs =>
        rw [hrew, resultant_add_mul_right_deg _ _ qmul dStar dg hdeg0 hdegS hshg_deg,
          mul_comm (shiftBi x0 y0 (Fpoly.coeff 0)) (C (X ^ 2)),
          Polynomial.resultant_C_mul_left,
          ← pow_mul, show dStar = d0 + (dStar - d0) by omega,
          Polynomial.resultant_add_left_deg _ _ d0 dg (dStar - d0) hsh0_deg,
          show (shiftBi x0 y0 g).coeff dg = (shiftBi x0 y0 g).leadingCoeff by rw [Polynomial.leadingCoeff, hshg_deg],
          hneg1, one_pow, one_mul]
      ring
    have hdvd_V : X ^ resOrdWeighted dStar (4 * k + 4) (dg / 2) r 2 ∣
        Polynomial.resultant (Pe ^ 2 + X * Po ^ 2) g1 dStar (dg / 2) := by
      apply pow_dvd_resultant_of_weighted_ord X (Pe ^ 2 + X * Po ^ 2) g1 dStar (4 * k + 4) (dg / 2) r 2
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_pow_le.trans hPe2
        · refine Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_X]
          have := Polynomial.natDegree_pow_le (p := Po) (n := 2)
          omega
      · exact le_of_eq hg1_deg
      · exact hP_ord
      · exact hg1_ord
    rw [← hres_eq1, hres_eq2] at hdvd_V
    have hdvd_sh : X ^ (resOrdWeighted dStar (4 * k + 4) (dg / 2) r 2 - 2 * dg) ∣
        (shiftBi x0 y0 g).leadingCoeff ^ (dStar - d0) *
          Polynomial.resultant (shiftBi x0 y0 (Fpoly.coeff 0)) (shiftBi x0 y0 g) d0 dg := by
      by_cases hle : 2 * dg ≤ resOrdWeighted dStar (4 * k + 4) (dg / 2) r 2
      · have hsplit : (X : Polynomial F) ^ resOrdWeighted dStar (4 * k + 4) (dg / 2) r 2 =
            (X : Polynomial F) ^ (2 * dg) * (X : Polynomial F) ^ (resOrdWeighted dStar (4 * k + 4) (dg / 2) r 2 - 2 * dg) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [hsplit, mul_assoc] at hdvd_V
        exact (mul_dvd_mul_iff_left (pow_ne_zero (2 * dg) Polynomial.X_ne_zero)).mp hdvd_V
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), pow_zero]; exact one_dvd _
    have hlc_sh : (shiftBi x0 y0 g).leadingCoeff = g.leadingCoeff.comp (C x0 + X) := by
      rw [Polynomial.leadingCoeff, hshg_deg]; unfold shiftBi
      have hmap_deg : (g.map (Polynomial.compRingHom (C x0 + X))).natDegree ≤ dg := Polynomial.natDegree_map_le
      rw [coeff_comp_C_add_X_top y0 _ dg hmap_deg, Polynomial.coeff_map, Polynomial.leadingCoeff]; rfl
    rw [hlc_sh, resultant_shiftBi x0 y0 (Fpoly.coeff 0) g d0 dg le_rfl le_rfl,
      ← Polynomial.pow_comp, ← Polynomial.mul_comp] at hdvd_sh
    exact X_sub_C_pow_dvd_of_comp_shift x0 _ _ hdvd_sh
  · -- Branch 2: v_pln!
    have h1 := pow_dvd_leadingCoeff_of_biMultGE x0 y0 g dg r rfl hbmg
    have h1p : (X - C x0) ^ ((dStar - d0) * (r - dg)) ∣ g.leadingCoeff ^ (dStar - d0) := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd h1 (dStar - d0)
    have h2s := pow_dvd_resultant_of_biMultGE x0 y0 (Fpoly.coeff 0) g d0 (2 * k - 2) dg r hbm0 hbmg le_rfl le_rfl
    rw [resultant_shiftBi x0 y0 (Fpoly.coeff 0) g d0 dg le_rfl le_rfl] at h2s
    have h2 := X_sub_C_pow_dvd_of_comp_shift x0 _ _ h2s
    rw [add_comm, pow_add]
    exact mul_dvd_mul h1p h2

/-- Coefficient-wise `X`-derivative on `BiPoly F = (F[X])[Y]`. -/
noncomputable def dXBi {F : Type*} [CommRing F] (p : BiPoly F) : BiPoly F :=
  ∑ j ∈ p.support, Polynomial.monomial j (p.coeff j).derivative

lemma coeff_dXBi {F : Type*} [CommRing F] (p : BiPoly F) (j : ℕ) :
    (dXBi p).coeff j = (p.coeff j).derivative := by
  unfold dXBi; rw [finset_sum_coeff]
  by_cases hj : j ∈ p.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro h; exact absurd hj h
  · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hj, map_zero]
    intro k hk; simp [Polynomial.coeff_monomial, show k ≠ j by intro heq; subst heq; exact hj hk]

lemma dXBi_mul {F : Type*} [CommRing F] (p q : BiPoly F) :
    dXBi (p * q) = dXBi p * q + p * dXBi q := by
  rw [Polynomial.ext_iff]; intro j
  rw [coeff_dXBi, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul,
    map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ⟨a, b⟩ _
  rw [Polynomial.derivative_mul, coeff_dXBi, coeff_dXBi]

lemma dXBi_eq_zero_of_xev {F : Type*} [CommRing F] [CharP F 2] (p : BiPoly F)
    (hxev : ∀ j i, i % 2 = 1 → (p.coeff j).coeff i = 0) : dXBi p = 0 := by
  ext j i
  rw [coeff_dXBi, Polynomial.coeff_derivative, Polynomial.coeff_zero, Polynomial.coeff_zero]
  by_cases hi : (i + 1) % 2 = 1
  · rw [hxev j (i + 1) hi, zero_mul]
  · have h2 : ((i : F) + 1) = 0 := by
      have hdiv : i + 1 = 2 * ((i + 1) / 2) := by omega
      have h2F : (2 : F) = 0 := CharTwo.two_eq_zero
      calc (i : F) + 1 = ((i + 1 : ℕ) : F) := by push_cast; rfl
        _ = ((2 * ((i + 1) / 2) : ℕ) : F) := congrArg Nat.cast hdiv
        _ = (2 : F) * (((i + 1) / 2 : ℕ) : F) := by push_cast; rfl
        _ = 0 := by rw [h2F, zero_mul]
    rw [h2, mul_zero]

lemma natDegree_dXBi_le {F : Type*} [CommRing F] (p : BiPoly F) :
    (dXBi p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro j hj
  rw [coeff_dXBi, Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero]

noncomputable def evenPartX {F : Type*} [Semiring F] (p : Polynomial F) : Polynomial F :=
  ∑ i ∈ Finset.range (p.natDegree / 2 + 1), Polynomial.monomial (2 * i) (p.coeff (2 * i))

lemma coeff_evenPartX {F : Type*} [Semiring F] (p : Polynomial F) (n : ℕ) :
    (evenPartX p).coeff n = if n % 2 = 0 then p.coeff n else 0 := by
  unfold evenPartX; rw [finset_sum_coeff]
  split_ifs with hn
  · by_cases hlt : n / 2 < p.natDegree / 2 + 1
    · rw [Finset.sum_eq_single (n / 2)]
      · simp [Polynomial.coeff_monomial, show 2 * (n / 2) = n by omega]
      · intro k _ hne; simp [Polynomial.coeff_monomial, show 2 * k ≠ n by omega]
      · intro h; exact absurd (Finset.mem_range.mpr hlt) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      apply Finset.sum_eq_zero; intro k hk
      have := Finset.mem_range.mp hk; simp [Polynomial.coeff_monomial, show 2 * k ≠ n by omega]
  · apply Finset.sum_eq_zero; intro k _
    simp [Polynomial.coeff_monomial, show 2 * k ≠ n by omega]

lemma evenPartX_mul_of_xev {F : Type*} [CommRing F] (p q : Polynomial F)
    (hp : ∀ i, i % 2 = 1 → p.coeff i = 0) :
    evenPartX (p * q) = p * evenPartX q := by
  ext n
  rw [coeff_evenPartX, Polynomial.coeff_mul]
  split_ifs with hn
  · rw [Polynomial.coeff_mul]
    apply Finset.sum_congr rfl; intro ⟨a, b⟩ hab
    have hsum : a + b = n := Finset.mem_antidiagonal.mp hab
    rw [coeff_evenPartX]
    by_cases hb : b % 2 = 0
    · rw [if_pos hb]
    · rw [if_neg hb, hp a (by omega), zero_mul, zero_mul]
  · symm; rw [Polynomial.coeff_mul]; apply Finset.sum_eq_zero; intro ⟨a, b⟩ hab
    have hsum : a + b = n := Finset.mem_antidiagonal.mp hab
    rw [coeff_evenPartX]
    by_cases hb : b % 2 = 0
    · rw [hp a (by omega), zero_mul]
    · rw [if_neg hb, mul_zero]

lemma shiftBi_in_X2_Y2 {F : Type*} [Field F] [CharP F 2] (x0 y0 : F) (p : BiPoly F)
    (hp : ∀ j i, (p.coeff j).coeff i ≠ 0 → i % 2 = 0 ∧ j % 2 = 0) :
    ∀ j i, ((shiftBi x0 y0 p).coeff j).coeff i ≠ 0 → i % 2 = 0 ∧ j % 2 = 0 := by
  intro j i hnz
  have hpow2X : ∀ u v : Polynomial F, (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
    intro u v
    have h2 : (2 : Polynomial F) = 0 := CharTwo.two_eq_zero
    calc (u + v) ^ 2 = u ^ 2 + 2 * u * v + v ^ 2 := by ring
      _ = u ^ 2 + v ^ 2 := by rw [h2]; ring
  have hpow2Y : ∀ u v : BiPoly F, (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
    intro u v
    have h2 : (2 : BiPoly F) = 0 := CharTwo.two_eq_zero
    calc (u + v) ^ 2 = u ^ 2 + 2 * u * v + v ^ 2 := by ring
      _ = u ^ 2 + v ^ 2 := by rw [h2]; ring
  have hsh_monom : ∀ (c : F) (a b : ℕ) (j' i' : ℕ),
      ((shiftBi x0 y0 (Polynomial.monomial (2 * b) (Polynomial.monomial (2 * a) c))).coeff j').coeff i' ≠ 0 →
      i' % 2 = 0 ∧ j' % 2 = 0 := by
    intro c a b j' i' hnz'
    have hmon : Polynomial.monomial (2 * b) (Polynomial.monomial (2 * a) c) =
        C (C c) * C (X ^ 2) ^ a * (X ^ 2) ^ b := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        pow_mul, pow_mul, map_mul, map_pow]
    rw [hmon, shiftBi_mul, shiftBi_mul, shiftBi_C, shiftBi_pow, shiftBi_C, shiftBi_pow, shiftBi_pow, shiftBi_X] at hnz'
    simp only [Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← map_pow] at hnz'
    rw [hpow2X (C x0) X, hpow2Y (C (C y0)) X,
      add_pow (C x0 ^ 2) (X ^ 2) a, add_pow (C (C y0) ^ 2) (X ^ 2) b] at hnz'
    have hrew : C (C c) * C (∑ l ∈ Finset.range (a + 1), (C x0 ^ 2) ^ l * (X ^ 2) ^ (a - l) * ((a.choose l : ℕ) : Polynomial F)) *
        (∑ m ∈ Finset.range (b + 1), (C (C y0) ^ 2) ^ m * (X ^ 2) ^ (b - m) * ((b.choose m : ℕ) : BiPoly F)) =
        ∑ m ∈ Finset.range (b + 1),
          C (∑ l ∈ Finset.range (a + 1),
            C (c * (x0 ^ 2) ^ l * (a.choose l : F) * ((y0 ^ 2) ^ m * (b.choose m : F))) * X ^ (2 * (a - l))) *
            X ^ (2 * (b - m)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
      have hm_eq : (C (C y0) ^ 2 : BiPoly F) ^ m * (X ^ 2) ^ (b - m) * ((b.choose m : ℕ) : BiPoly F) =
          C (C ((y0 ^ 2) ^ m * (b.choose m : F))) * X ^ (2 * (b - m)) := by
        simp only [map_mul, map_pow, map_natCast, ← pow_mul]; ring
      rw [hm_eq, ← mul_assoc, ← map_mul, ← map_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1; congr 1
      apply Finset.sum_congr rfl; intro l _
      simp only [map_mul, map_pow, map_natCast, ← pow_mul]; ring
    rw [hrew, finset_sum_coeff, finset_sum_coeff] at hnz'
    obtain ⟨m, _, hmnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz'
    rw [Polynomial.coeff_C_mul_X_pow] at hmnz
    split_ifs at hmnz with hjm
    · rw [finset_sum_coeff] at hmnz
      obtain ⟨l, _, hlnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmnz
      rw [Polynomial.coeff_C_mul_X_pow] at hlnz
      split_ifs at hlnz with hil
      · omega
      · exact absurd rfl hlnz
    · simp at hmnz
  have hp_sum : p = ∑ b ∈ p.support, ∑ a ∈ (p.coeff b).support,
      Polynomial.monomial b (Polynomial.monomial a ((p.coeff b).coeff a)) := by
    conv_lhs => rw [p.as_sum_support]
    apply Finset.sum_congr rfl; intro b _
    conv_lhs => rw [(p.coeff b).as_sum_support]
    rw [map_sum]
  rw [hp_sum] at hnz
  have hsh_sum : shiftBi x0 y0 (∑ b ∈ p.support, ∑ a ∈ (p.coeff b).support,
      Polynomial.monomial b (Polynomial.monomial a ((p.coeff b).coeff a))) =
      ∑ b ∈ p.support, ∑ a ∈ (p.coeff b).support,
        shiftBi x0 y0 (Polynomial.monomial b (Polynomial.monomial a ((p.coeff b).coeff a))) := by
    unfold shiftBi; simp only [Polynomial.map_sum, Polynomial.sum_comp]
  rw [hsh_sum, finset_sum_coeff, finset_sum_coeff] at hnz
  obtain ⟨b, _, hbnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [finset_sum_coeff, finset_sum_coeff] at hbnz
  obtain ⟨a, ha, hanz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbnz
  have hpar := hp b a (Polynomial.mem_support_iff.mp ha)
  have hb2 : b = 2 * (b / 2) := by omega
  have ha2 : a = 2 * (a / 2) := by omega
  rw [hb2, ha2] at hanz
  exact hsh_monom _ (a / 2) (b / 2) j i hanz

lemma shiftBi_zero_zero {F : Type*} [Field F] (p : BiPoly F) :
    shiftBi (0 : F) 0 p = p := by
  unfold shiftBi
  have hcomp : Polynomial.compRingHom (C (0 : F) + X) = RingHom.id (Polynomial F) := by
    ext <;> simp [Polynomial.compRingHom]
  rw [hcomp, Polynomial.map_id, map_zero, map_zero, zero_add, Polynomial.comp_X]

/-- **Table 3 Subcase 2A Local Resultant Divisibility (`kerD2_resY_f0_g_2A_ord`):**
When `g = C qX * gPrim` with `gPrim ∈ F[X^2, Y^2]` dividing `f1, f2`, let `A0` be the even-`Y` part
of `Fpoly.coeff 0` (`f0 = expand 2 A0 + Y * expand 2 C0`). Then for any even `dStarEff = 2 * halfDs`
with `2 * A0.natDegree ≤ dStarEff`, `(Fpoly.coeff 1).natDegree ≤ dStarEff`, and `(Fpoly.coeff 2).natDegree + 2 ≤ dStarEff`:
`(X - C x0) ^ t3Vrf0Ord 3 g.natDegree dStarEff k (biMult x0 y0 g) ∣ g.leadingCoeff ^ (dStarEff - 2 * A0.natDegree) * Res_Y(expand 2 A0, g)`! -/
theorem kerD2_resY_f0_g_2A_ord {F : Type*} [Field F] [CharP F 2] {wY W_F k : ℕ} (hwY : 0 < wY)
    (x0 y0 : F) (f_coord : KerDIdx wY W_F 2 → F)
    (hvan : twOrdGE (∑ e : KerDIdx wY W_F 2, locC (f_coord e) * kerDLocalPoly x0 y0 e.1) k)
    (qX : Polynomial F) (gPrim A0 : BiPoly F)
    (hqX_ne : qX ≠ 0) (hgP_ne : gPrim ≠ 0)
    (hgP_X2Y2 : ∀ j i, (gPrim.coeff j).coeff i ≠ 0 → i % 2 = 0 ∧ j % 2 = 0)
    (hA0_c : ∀ j, A0.coeff j = ((∑ e : KerDIdx wY W_F 2, cC (f_coord e) * kerDBasisPoly e.1).coeff 0).coeff (2 * j))
    (hdvd1 : gPrim ∣ (∑ e : KerDIdx wY W_F 2, cC (f_coord e) * kerDBasisPoly e.1).coeff 1)
    (hdvd2 : gPrim ∣ (∑ e : KerDIdx wY W_F 2, cC (f_coord e) * kerDBasisPoly e.1).coeff 2)
    (dStarEff : ℕ) (hds_ev : dStarEff % 2 = 0)
    (hA0_d : 2 * A0.natDegree ≤ dStarEff)
    (hf1_d : ((∑ e : KerDIdx wY W_F 2, cC (f_coord e) * kerDBasisPoly e.1).coeff 1).natDegree ≤ dStarEff)
    (hf2_d : ((∑ e : KerDIdx wY W_F 2, cC (f_coord e) * kerDBasisPoly e.1).coeff 2).natDegree + 2 ≤ dStarEff) :
    let g : BiPoly F := C qX * gPrim
    let dg := g.natDegree
    let dA := (Polynomial.expand (Polynomial F) 2 A0).natDegree
    (X - C x0) ^ t3Vrf0Ord 3 dg dStarEff k (biMult x0 y0 g) ∣
      g.leadingCoeff ^ (dStarEff - dA) *
        Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) g dA dg := by
  intro g dg dA
  by_cases hk0 : k = 0
  · subst hk0; simp [t3Vrf0Ord]
  set Fpoly : ContactPoly F := ∑ e : KerDIdx wY W_F 2, cC (f_coord e) * kerDBasisPoly e.1
  set rr : ℕ := biMult x0 y0 g
  set rq : ℕ := biMult x0 y0 (C qX)
  set rre : ℕ := biMult x0 y0 gPrim
  have hrr_eq : rr = rq + rre := biMult_mul x0 y0 (Polynomial.C_ne_zero.mpr hqX_ne) hgP_ne
  have hrre_ev : rre % 2 = 0 := biMult_even_of_in_X2_Y2 x0 y0 gPrim hgP_X2Y2
  have hdg_eq : dg = gPrim.natDegree := by
    dsimp [dg, g]; rw [Polynomial.natDegree_C_mul hqX_ne]
  have hdA_eq : dA = 2 * A0.natDegree := by
    dsimp [dA]; rw [Polynomial.natDegree_expand, mul_comm]
  have hfold_le_mem : ∀ (l : List ℕ) (f : ℕ → ℕ) (init x : ℕ), x ∈ l →
      l.foldl (fun acc y => Nat.min acc (f y)) init ≤ f x := by
    intro l f; induction l with
    | nil => intro _ _ hx; cases hx
    | cons a t ih =>
        intro init x hx; simp only [List.foldl_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | ht
        · have hle : ∀ (l' : List ℕ) (z : ℕ), l'.foldl (fun acc y => Nat.min acc (f y)) z ≤ z := by
            intro l'; induction l' with
            | nil => intro _; exact le_rfl
            | cons b bs ih' => intro z; simp only [List.foldl_cons]; exact (ih' _).trans (Nat.min_le_left _ _)
          exact (hle t _).trans (Nat.min_le_right _ _)
        · exact ih _ x ht
  have hrq_mem : rq ∈ (List.range (rr + 1)).filter (fun q => (rr - q) % 2 == 0) := by
    rw [List.mem_filter]; refine ⟨List.mem_range.mpr (by omega), ?_⟩
    simp only [beq_iff_eq, show rr - rq = rre by omega]; exact hrre_ev
  have hk0b : (k == 0) = false := beq_false_of_ne hk0
  have hle_evalRq : t3Vrf0Ord 3 dg dStarEff k rr ≤
      max ((2 * resOrdWeighted (dStarEff / 2) (2 * k + 2) (dg / 2) rre 2 - 2 * dg) + dStarEff * rq)
        (((List.range (dStarEff + 1)).map (fun d0 =>
          resOrdExact d0 (2 * k - 2) dg rre + (dStarEff - d0) * (rre - dg))).foldl Nat.min
            (resOrdExact 0 (2 * k - 2) dg rre + dStarEff * (rre - dg)) + dStarEff * rq) := by
    unfold t3Vrf0Ord; simp only [hk0b, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, resOrdWeighted2Fast_eq]
    let evalRqFn : ℕ → ℕ := fun q =>
      max ((2 * resOrdWeighted (dStarEff / 2) (2 * k + 2) (dg / 2) (rr - q) 2 - 2 * dg) + dStarEff * q)
        (((List.range (dStarEff + 1)).map (fun d0 =>
          resOrdExact d0 (2 * k - 2) dg (rr - q) + (dStarEff - d0) * ((rr - q) - dg))).foldl Nat.min
            (resOrdExact 0 (2 * k - 2) dg (rr - q) + dStarEff * ((rr - q) - dg)) + dStarEff * q)
    have h := hfold_le_mem ((List.range (rr + 1)).filter (fun q => (rr - q) % 2 == 0))
      evalRqFn (evalRqFn rr) rq hrq_mem
    simpa only [evalRqFn, show rr - rq = rre by omega] using h
  refine (pow_dvd_pow (X - C x0) hle_evalRq).trans ?_
  have hfac_q : g.leadingCoeff ^ (dStarEff - dA) *
      Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) g dA dg =
      qX ^ dStarEff * (gPrim.leadingCoeff ^ (dStarEff - dA) *
        Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) gPrim dA dg) := by
    have hlc_g : g.leadingCoeff = qX * gPrim.leadingCoeff := by
      dsimp [g]; rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    have hres_g : Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) g dA dg =
        qX ^ dA * Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) gPrim dA dg := by
      dsimp [g]; rw [Polynomial.resultant_C_mul_right]
    rw [hlc_g, mul_pow, hres_g]
    have hsum_d : (dStarEff - dA) + dA = dStarEff := by omega
    calc qX ^ (dStarEff - dA) * gPrim.leadingCoeff ^ (dStarEff - dA) *
          (qX ^ dA * Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) gPrim dA dg)
        = (qX ^ (dStarEff - dA) * qX ^ dA) * (gPrim.leadingCoeff ^ (dStarEff - dA) *
            Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) gPrim dA dg) := by ring
      _ = _ := by rw [← pow_add, hsum_d]
  rw [hfac_q]
  have hqX_dvd : (X - C x0) ^ (dStarEff * rq) ∣ qX ^ dStarEff := by
    have h1 := pow_dvd_leadingCoeff_of_biMultGE x0 y0 (C qX) 0 rq (Polynomial.natDegree_C qX) (biMultGE_biMult x0 y0 (C qX))
    simp only [Nat.sub_zero, Polynomial.leadingCoeff_C] at h1
    rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd h1 dStarEff
  -- Shared setup for BOTH Branch 1 and Branch 2:
  -- Express Fpoly.coeff 0, 1, 2 explicitly from kerDBasisPoly to extract C0 = dXBi(f1) and parities!
  have hf_terms :
      (Fpoly.coeff 0 = ∑ e : KerDIdx wY W_F 2,
        if e.1.1 = 0 ∧ e.1.2.1 = 0 then C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1
        else if e.1.1 = 0 ∧ e.1.2.1 = 1 then C (C (f_coord e)) * X * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1
        else 0) ∧
      (Fpoly.coeff 1 = ∑ e : KerDIdx wY W_F 2,
        if e.1.1 = 1 ∧ e.1.2.1 = 0 then C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1
        else if e.1.1 = 0 ∧ e.1.2.1 = 1 then C (C (f_coord e)) * C X * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1
        else if e.1.1 = 1 ∧ e.1.2.1 = 1 then C (C (f_coord e)) * X * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1
        else 0) ∧
      (Fpoly.coeff 2 = ∑ e : KerDIdx wY W_F 2,
        if e.1.1 = 2 ∧ e.1.2.1 = 0 then C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1
        else if e.1.1 = 1 ∧ e.1.2.1 = 1 then C (C (f_coord e)) * C X * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1
        else 0) := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · dsimp [Fpoly]; rw [finset_sum_coeff]; apply Finset.sum_congr rfl; intro ⟨⟨k1, r1, b1, a1⟩, he⟩ _
      have hm := (mem_kerDIdxFinset_iff wY W_F 2 hwY k1 r1 b1 a1).mp he
      rcases (show (k1=0∧r1=0)∨(k1=1∧r1=0)∨(k1=2∧r1=0)∨(k1=0∧r1=1)∨(k1=1∧r1=1) by omega) with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      · simp only [true_and, false_and, and_false, zero_ne_one, one_ne_zero,
          show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega, show (0:ℕ) ≠ 2 by omega, show (1:ℕ) ≠ 2 by omega, ↓reduceIte]
        unfold kerDBasisPoly cC cR cY cX; dsimp only
        first
        | (rw [pow_zero, pow_zero, one_mul, one_mul,
            show C (C (C (f_coord ⟨(0,0,b1,a1),he⟩))) * ((C (C X) ^ 2) ^ a1 * (C X ^ 2) ^ b1) =
              C (C (C (f_coord ⟨(0,0,b1,a1),he⟩)) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) by simp only [map_mul, map_pow]; ring,
            Polynomial.coeff_C]; simp)
        | (rw [pow_one, pow_zero, mul_one,
            show C (C (C (f_coord ⟨(1,0,b1,a1),he⟩))) * (X * (C (C X) ^ 2) ^ a1 * (C X ^ 2) ^ b1) =
              X * C (C (C (f_coord ⟨(1,0,b1,a1),he⟩)) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) by simp only [map_mul, map_pow]; ring];
            first | exact Polynomial.coeff_X_mul_zero _ | (rw [Polynomial.coeff_X_mul, Polynomial.coeff_C]; simp))
        | (rw [pow_zero, mul_one, sq,
            show C (C (C (f_coord ⟨(2,0,b1,a1),he⟩))) * (X * X * (C (C X) ^ 2) ^ a1 * (C X ^ 2) ^ b1) =
              X * (X * C (C (C (f_coord ⟨(2,0,b1,a1),he⟩)) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1)) by simp only [map_mul, map_pow]; ring];
            first | exact Polynomial.coeff_X_mul_zero _
                  | (rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero])
                  | (rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C]; simp))
        | (rw [pow_zero, pow_one, one_mul,
            show C (C (C (f_coord ⟨(0,1,b1,a1),he⟩))) * ((C X + C (C X) * X) * (C (C X) ^ 2) ^ a1 * (C X ^ 2) ^ b1) =
              C (C (C (f_coord ⟨(0,1,b1,a1),he⟩)) * X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) +
              X * C (C (C (f_coord ⟨(0,1,b1,a1),he⟩)) * C X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) by simp only [map_mul, map_pow, map_add]; ring,
            Polynomial.coeff_add, Polynomial.coeff_C];
            simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul, Polynomial.coeff_C,
              one_ne_zero, zero_ne_one, show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega, ↓reduceIte,
              add_zero, zero_add])
        | (rw [pow_one, pow_one,
            show C (C (C (f_coord ⟨(1,1,b1,a1),he⟩))) * (X * (C X + C (C X) * X) * (C (C X) ^ 2) ^ a1 * (C X ^ 2) ^ b1) =
              X * C (C (C (f_coord ⟨(1,1,b1,a1),he⟩)) * X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) +
              X * (X * C (C (C (f_coord ⟨(1,1,b1,a1),he⟩)) * C X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1)) by simp only [map_mul, map_pow, map_add]; ring,
            Polynomial.coeff_add];
            simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul, Polynomial.coeff_C,
              one_ne_zero, zero_ne_one, show (2:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 1 by omega, ↓reduceIte,
              add_zero, zero_add])
  -- Define C0_exp = dXBi (Fpoly.coeff 1) and C1_exp = odd-Y part of Fpoly.coeff 1 = dXBi (Fpoly.coeff 2)!
  set C0_exp : BiPoly F := dXBi (Fpoly.coeff 1)
  have hC0_sum : C0_exp = ∑ e : KerDIdx wY W_F 2,
      if e.1.1 = 0 ∧ e.1.2.1 = 1 then C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 else 0 := by
    have hmon_xev : ∀ (c : F) (a1 b1 : ℕ), dXBi (C (C c) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) = 0 := by
      intro c a1 b1; apply dXBi_eq_zero_of_xev; intro j i hi
      rw [show C (C c) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1 = C (C c * X ^ (2 * a1)) * X ^ (2 * b1) by
        simp only [map_mul, map_pow, ← pow_mul], Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · simp
    have hmon_Y_xev : ∀ (c : F) (a1 b1 : ℕ), dXBi (C (C c) * X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) = 0 := by
      intro c a1 b1; apply dXBi_eq_zero_of_xev; intro j i hi
      rw [show C (C c) * X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1 = C (C c * X ^ (2 * a1)) * X ^ (2 * b1 + 1) by
        simp only [map_mul, map_pow, ← pow_mul, pow_succ]; ring, Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · simp
    have hmon_X_dX : ∀ (c : F) (a1 b1 : ℕ),
        dXBi (C (C c) * C X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) =
          C (C c) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1 := by
      intro c a1 b1
      rw [show C (C c) * C X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1 = C X * (C (C c) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) by ring,
        dXBi_mul, hmon_xev, mul_zero, add_zero]
      have hdCX : dXBi (C X : BiPoly F) = 1 := by
        rw [Polynomial.ext_iff]; intro j; rw [coeff_dXBi, Polynomial.coeff_C, Polynomial.coeff_one]; split_ifs <;> simp
      rw [hdCX, one_mul]
    rw [Polynomial.ext_iff]; intro j; rw [coeff_dXBi, hf_terms.2.1, finset_sum_coeff, map_sum, finset_sum_coeff]
    apply Finset.sum_congr rfl; intro e _
    by_cases h1 : e.1.1 = 1 ∧ e.1.2.1 = 0
    · rw [if_pos h1, if_neg (by omega), ← coeff_dXBi, hmon_xev, Polynomial.coeff_zero]
    · rw [if_neg h1]
      by_cases h2 : e.1.1 = 0 ∧ e.1.2.1 = 1
      · rw [if_pos h2, if_pos h2, ← coeff_dXBi, hmon_X_dX]
      · rw [if_neg h2, if_neg h2]
        by_cases h3 : e.1.1 = 1 ∧ e.1.2.1 = 1
        · rw [if_pos h3, ← coeff_dXBi, hmon_Y_xev, Polynomial.coeff_zero]
        · rw [if_neg h3, Polynomial.coeff_zero, Polynomial.derivative_zero]
  have hf0_decomp : Fpoly.coeff 0 = Polynomial.expand (Polynomial F) 2 A0 + X * C0_exp := by
    have hA0_sum : Polynomial.expand (Polynomial F) 2 A0 = ∑ e : KerDIdx wY W_F 2,
        if e.1.1 = 0 ∧ e.1.2.1 = 0 then C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 else 0 := by
      rw [Polynomial.ext_iff]; intro j; rw [Polynomial.coeff_expand (by norm_num : 0 < 2)]
      split_ifs with hj
      · rw [hA0_c, show 2 * (j / 2) = j by omega, hf_terms.1, finset_sum_coeff, finset_sum_coeff]
        apply Finset.sum_congr rfl; intro e _
        by_cases he1 : e.1.1 = 0 ∧ e.1.2.1 = 0
        · rw [if_pos he1, if_pos he1]
        · rw [if_neg he1, if_neg he1]
          by_cases he2 : e.1.1 = 0 ∧ e.1.2.1 = 1
          · rw [if_pos he2,
              show C (C (f_coord e)) * X * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 =
                C (C (f_coord e) * X ^ (2 * e.1.2.2.2)) * X ^ (2 * e.1.2.2.1 + 1) by
                simp only [map_mul, map_pow, ← pow_mul, pow_succ]; ring,
              Polynomial.coeff_C_mul_X_pow, if_neg (by omega), Polynomial.coeff_zero]
          · rw [if_neg he2]
      · symm; rw [finset_sum_coeff]; apply Finset.sum_eq_zero; intro e _
        split_ifs
        · rw [show C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 =
              C (C (f_coord e) * X ^ (2 * e.1.2.2.2)) * X ^ (2 * e.1.2.2.1) by
              simp only [map_mul, map_pow, ← pow_mul],
            Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
        · simp
    rw [hf_terms.1, hA0_sum, hC0_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e _
    by_cases h1 : e.1.1 = 0 ∧ e.1.2.1 = 0
    · rw [if_pos h1, if_pos h1, if_neg (by omega), mul_zero, add_zero]
    · rw [if_neg h1, if_neg h1, zero_add]
      by_cases h2 : e.1.1 = 0 ∧ e.1.2.1 = 1
      · rw [if_pos h2, if_pos h2]; ring
      · rw [if_neg h2, if_neg h2, mul_zero]
  have hdvd_C0 : gPrim ∣ C0_exp := by
    rcases hdvd1 with ⟨q1, hq1⟩
    refine ⟨dXBi q1, ?_⟩
    dsimp [C0_exp]; rw [hq1, dXBi_mul, dXBi_eq_zero_of_xev gPrim (fun j i hi => by
      by_contra hnz; have := hgP_X2Y2 j i hnz; omega), zero_mul, zero_add]
  have hC0_deg : C0_exp.natDegree ≤ dStarEff := (natDegree_dXBi_le (Fpoly.coeff 1)).trans hf1_d
  have hA0_X2Y2 : ∀ j i, ((Polynomial.expand (Polynomial F) 2 A0).coeff j).coeff i ≠ 0 → i % 2 = 0 ∧ j % 2 = 0 := by
    intro j i hnz
    rw [Polynomial.coeff_expand (by norm_num : 0 < 2)] at hnz
    split_ifs at hnz with hj
    · rw [hA0_c, hf_terms.1, finset_sum_coeff, finset_sum_coeff] at hnz
      obtain ⟨e, _, henz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      split_ifs at henz
      · rw [show C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 =
            C (C (f_coord e) * X ^ (2 * e.1.2.2.2)) * X ^ (2 * e.1.2.2.1) by
            simp only [map_mul, map_pow, ← pow_mul],
          Polynomial.coeff_C_mul_X_pow] at henz
        split_ifs at henz
        · rw [Polynomial.coeff_C_mul_X_pow] at henz; split_ifs at henz <;> [omega; exact absurd rfl henz]
        · simp at henz
      · rw [show C (C (f_coord e)) * X * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 =
            C (C (f_coord e) * X ^ (2 * e.1.2.2.2)) * X ^ (2 * e.1.2.2.1 + 1) by
            simp only [map_mul, map_pow, ← pow_mul, pow_succ]; ring,
          Polynomial.coeff_C_mul_X_pow, if_neg (by omega)] at henz; simp at henz
      · simp at henz
    · simp at hnz
  have hC0_X2Y2 : ∀ j i, (C0_exp.coeff j).coeff i ≠ 0 → i % 2 = 0 ∧ j % 2 = 0 := by
    intro j i hnz
    rw [hC0_sum, finset_sum_coeff, finset_sum_coeff] at hnz
    obtain ⟨e, _, henz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    split_ifs at henz
    · rw [show C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 =
          C (C (f_coord e) * X ^ (2 * e.1.2.2.2)) * X ^ (2 * e.1.2.2.1) by
          simp only [map_mul, map_pow, ← pow_mul],
        Polynomial.coeff_C_mul_X_pow] at henz
      split_ifs at henz
      · rw [Polynomial.coeff_C_mul_X_pow] at henz; split_ifs at henz <;> [omega; exact absurd rfl henz]
      · simp at henz
    · simp at henz
  -- Define A0_sh_eff = even-t part of shiftBi x0 y0 (Fpoly.coeff 0)!
  set A0_sh_eff : BiPoly F :=
    shiftBi x0 y0 (Polynomial.expand (Polynomial F) 2 A0) + C (C y0) * shiftBi x0 y0 C0_exp
  have hsh0_split : shiftBi x0 y0 (Fpoly.coeff 0) = A0_sh_eff + X * shiftBi x0 y0 C0_exp := by
    dsimp [A0_sh_eff]; rw [hf0_decomp, shiftBi_add, shiftBi_mul, shiftBi_X]; ring
  have hA0sh_X2Y2 : ∀ j i, (A0_sh_eff.coeff j).coeff i ≠ 0 → i % 2 = 0 ∧ j % 2 = 0 := by
    intro j i hnz
    dsimp [A0_sh_eff] at hnz
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hnz
    by_cases h1 : ((shiftBi x0 y0 (Polynomial.expand (Polynomial F) 2 A0)).coeff j).coeff i ≠ 0
    · exact shiftBi_in_X2_Y2 x0 y0 _ hA0_X2Y2 j i h1
    · push Not at h1; rw [h1, zero_add] at hnz
      exact shiftBi_in_X2_Y2 x0 y0 _ hC0_X2Y2 j i (right_ne_zero_of_mul hnz)
  have hsh_deg_le : ∀ p : BiPoly F, (shiftBi x0 y0 p).natDegree ≤ p.natDegree := by
    intro p; unfold shiftBi; refine Polynomial.natDegree_comp_le.trans ?_
    have hm : (p.map (Polynomial.compRingHom (C x0 + X))).natDegree ≤ p.natDegree := Polynomial.natDegree_map_le
    have hX : (C (C y0) + X : BiPoly F).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    nlinarith only [hm, hX]
  have hshg_deg : (shiftBi x0 y0 gPrim).natDegree = dg := by
    rw [hdg_eq]; unfold shiftBi
    have hinj : Function.Injective (Polynomial.compRingHom (C x0 + X) : Polynomial F →+* Polynomial F) := by
      intro p q hpq; have := congrArg (fun r => r.comp (X - C x0)) hpq
      simpa [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.comp_X] using this
    have h1 : (gPrim.map (Polynomial.compRingHom (C x0 + X))).natDegree = gPrim.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hinj _
    have hcomp : ∀ (p : BiPoly F) (c : Polynomial F), (p.comp (C c + X)).natDegree = p.natDegree := by
      intro p c; apply le_antisymm
      · refine Polynomial.natDegree_comp_le.trans ?_
        have h2 : (C c + X : BiPoly F).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
        nlinarith only [h2]
      · have hb : ((p.comp (C c + X)).comp (C (-c) + X)).natDegree = p.natDegree := by
          rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
            show C c + (C (-c) + X) = X by rw [← add_assoc, ← map_add, add_neg_cancel, map_zero, zero_add],
            Polynomial.comp_X]
        rw [← hb]; refine Polynomial.natDegree_comp_le.trans ?_
        have h2 : (C (-c) + X : BiPoly F).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
        nlinarith only [h2]
    rw [hcomp, h1]
  have hlc_sh : (shiftBi x0 y0 gPrim).leadingCoeff = gPrim.leadingCoeff.comp (C x0 + X) := by
    rw [Polynomial.leadingCoeff, hshg_deg]; unfold shiftBi
    have hmap_deg : (gPrim.map (Polynomial.compRingHom (C x0 + X))).natDegree ≤ dg := by
      rw [hdg_eq]; exact Polynomial.natDegree_map_le
    rw [coeff_comp_C_add_X_top y0 _ dg hmap_deg, Polynomial.coeff_map, Polynomial.leadingCoeff, hdg_eq]; rfl
  have hA0sh_deg : A0_sh_eff.natDegree ≤ dStarEff := by
    dsimp [A0_sh_eff]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (hsh_deg_le _).trans (by omega)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans ((hsh_deg_le _).trans hC0_deg)
  -- Key resultant invariance: Res_t(A0_sh_eff, shiftBi gPrim; dStarEff, dg) = (shiftBi gPrim).lc^(dStarEff - dA) * Res_t(shiftBi(expand 2 A0), shiftBi gPrim; dA, dg)!
  have hres_eff : Polynomial.resultant A0_sh_eff (shiftBi x0 y0 gPrim) dStarEff dg =
      (gPrim.leadingCoeff ^ (dStarEff - dA) *
        Polynomial.resultant (Polynomial.expand (Polynomial F) 2 A0) gPrim dA dg).comp (C x0 + X) := by
    rcases hdvd_C0 with ⟨qC, hqC⟩
    have hA0_mod : A0_sh_eff = shiftBi x0 y0 (Polynomial.expand (Polynomial F) 2 A0) +
        (C (C y0) * shiftBi x0 y0 qC) * shiftBi x0 y0 gPrim := by
      dsimp [A0_sh_eff]; rw [hqC, shiftBi_mul]; ring
    have hdeg_shA : (shiftBi x0 y0 (Polynomial.expand (Polynomial F) 2 A0)).natDegree ≤ dStarEff :=
      (hsh_deg_le _).trans (by omega)
    have hneg1 : (-1 : Polynomial F) = 1 := CharTwo.neg_eq 1
    conv_lhs => rw [hA0_mod,
      resultant_add_mul_right_deg _ _ _ dStarEff dg hdeg_shA (by rwa [← hA0_mod]) hshg_deg,
      show dStarEff = dA + (dStarEff - dA) by omega,
      Polynomial.resultant_add_left_deg _ _ dA dg (dStarEff - dA) (hsh_deg_le _),
      show (shiftBi x0 y0 gPrim).coeff dg = (shiftBi x0 y0 gPrim).leadingCoeff by rw [Polynomial.leadingCoeff, hshg_deg],
      hlc_sh, resultant_shiftBi x0 y0 (Polynomial.expand (Polynomial F) 2 A0) gPrim dA dg le_rfl (le_of_eq hdg_eq.symm),
      hneg1, one_pow, one_mul, ← Polynomial.pow_comp, ← Polynomial.mul_comp]
  have hdvd_max : ∀ (a b : ℕ) (R : Polynomial F),
      (X - C x0) ^ a ∣ R → (X - C x0) ^ b ∣ R → (X - C x0) ^ max a b ∣ R := by
    intro a b R ha hb; rcases le_total a b with h | h
    · rwa [Nat.max_eq_right h]
    · rwa [Nat.max_eq_left h]
  obtain ⟨hbm0, _, _, Pe, Po, hdecomp, _, _, hPe_ord, _, _⟩ := kerD2_local_ords hwY x0 y0 f_coord hvan
  apply hdvd_max
  · -- Branch 1: vk_part + dStarEff * rq!
    rw [add_comm, pow_add]; apply mul_dvd_mul hqX_dvd
    apply X_sub_C_pow_dvd_of_comp_shift x0 _ _
    rw [← hres_eff]
    -- Write A0_sh_eff = expand 2 A0_loc and shiftBi gPrim = expand 2 g1!
    obtain ⟨A0_loc, hA0_loc_eq, hA0_loc_deg, hA0_loc_c⟩ :=
      exists_expand2_of_even_Y A0_sh_eff (fun j hj => by ext i; by_contra hnz; have := hA0sh_X2Y2 j i hnz; omega)
    have hgP_sh_X2Y2 := shiftBi_in_X2_Y2 x0 y0 gPrim hgP_X2Y2
    obtain ⟨g1, hg1_eq, _, hg1_c⟩ :=
      exists_expand2_of_even_Y (shiftBi x0 y0 gPrim) (fun j hj => by ext i; by_contra hnz; have := hgP_sh_X2Y2 j i hnz; omega)
    have hdg_ev : dg % 2 = 0 := by
      have h2 := Polynomial.natDegree_expand (R := Polynomial F) 2 g1
      rw [← hg1_eq, hshg_deg] at h2; omega
    have hg1_deg : g1.natDegree = dg / 2 := by
      have h2 := Polynomial.natDegree_expand (R := Polynomial F) 2 g1
      rw [← hg1_eq, hshg_deg] at h2; omega
    have hg1_ord : weightedOrdGE 2 rre g1 := by
      intro j; rw [hg1_c j]
      simpa only [one_mul] using (biMultGE_iff_weightedOrdGE_one x0 y0 gPrim rre).mp (biMultGE_biMult x0 y0 gPrim) (2 * j)
    -- Construct A2_loc = evenPartX of the even-t coefficients of shiftBi f2, and prove g1 ∣ A2_loc!
    have hf2_evY : ∀ j, j % 2 = 1 → (Fpoly.coeff 2).coeff j = 0 := by
      intro j hj; rw [hf_terms.2.2, finset_sum_coeff]
      apply Finset.sum_eq_zero; intro e _; split_ifs
      · rw [show C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 =
            C (C (f_coord e) * X ^ (2 * e.1.2.2.2)) * X ^ (2 * e.1.2.2.1) by
            simp only [map_mul, map_pow, ← pow_mul], Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · rw [show C (C (f_coord e)) * C X * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 =
            C (C (f_coord e) * X * X ^ (2 * e.1.2.2.2)) * X ^ (2 * e.1.2.2.1) by
            simp only [map_mul, map_pow, ← pow_mul], Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · simp
    have hshf2_evY : ∀ j, j % 2 = 1 → (shiftBi x0 y0 (Fpoly.coeff 2)).coeff j = 0 := by
      obtain ⟨f2h, hf2h_eq, _, _⟩ := exists_expand2_of_even_Y (Fpoly.coeff 2) hf2_evY
      have hsh_exp : shiftBi x0 y0 (Fpoly.coeff 2) =
          Polynomial.expand (Polynomial F) 2
            ((f2h.map (Polynomial.compRingHom (C x0 + X))).comp (C (C (y0 ^ 2)) + X)) := by
        rw [hf2h_eq, shiftBi_expand2]
      intro j hj; rw [hsh_exp, Polynomial.coeff_expand (by norm_num : 0 < 2), if_neg (by omega)]
    obtain ⟨f2_loc, hf2_loc_eq, _, hf2_loc_c⟩ := exists_expand2_of_even_Y (shiftBi x0 y0 (Fpoly.coeff 2)) hshf2_evY
    set A2_loc : BiPoly F := ∑ j ∈ f2_loc.support, Polynomial.monomial j (evenPartX (f2_loc.coeff j))
    have hA2_loc_c : ∀ j, A2_loc.coeff j = evenPartX (f2_loc.coeff j) := by
      intro j; dsimp [A2_loc]; rw [finset_sum_coeff]
      by_cases hj : j ∈ f2_loc.support
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hne; simp [Polynomial.coeff_monomial, hne]
        · intro h; exact absurd hj h
      · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hj]
        · ext n; rw [coeff_evenPartX]; split_ifs <;> simp
        · intro k hk; simp [Polynomial.coeff_monomial, show k ≠ j by intro heq; subst heq; exact hj hk]
    have hg1_dvd_A2 : g1 ∣ A2_loc := by
      rcases hdvd2 with ⟨h2, hh2⟩
      have hsh2_eq : shiftBi x0 y0 (Fpoly.coeff 2) = shiftBi x0 y0 gPrim * shiftBi x0 y0 h2 := by
        rw [hh2, shiftBi_mul]
      -- Show shiftBi h2 also has only even Y-powers (since shiftBi gPrim ≠ 0 and shiftBi f2 have only even Y-powers)!
      have hshh2_ev : ∀ j, j % 2 = 1 → (shiftBi x0 y0 h2).coeff j = 0 := by
        by_contra hne; push Not at hne
        let oddS := (shiftBi x0 y0 h2).support.filter fun j => j % 2 = 1
        have hodd_ne : oddS.Nonempty := by
          obtain ⟨j, hj1, hj2⟩ := hne
          exact ⟨j, Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hj2, hj1⟩⟩
        let jm := oddS.max' hodd_ne
        have hjm_m := Finset.mem_filter.mp (Finset.max'_mem oddS hodd_ne)
        have hjm_nz : (shiftBi x0 y0 h2).coeff jm ≠ 0 := Polynomial.mem_support_iff.mp hjm_m.1
        have hjm_odd : jm % 2 = 1 := hjm_m.2
        have hprod_nz : (shiftBi x0 y0 gPrim * shiftBi x0 y0 h2).coeff (dg + jm) ≠ 0 := by
          rw [Polynomial.coeff_mul, Finset.sum_eq_single (dg, jm)]
          have hlc : (shiftBi x0 y0 gPrim).coeff dg ≠ 0 := by
            rw [← hshg_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr
              (fun h => hgP_ne ((shiftBi_eq_zero_iff x0 y0 gPrim).mp h))
          exact mul_ne_zero hlc hjm_nz
          · intro ⟨a, b⟩ hab hneq
            have hsum : a + b = dg + jm := Finset.mem_antidiagonal.mp hab
            by_cases ha : dg < a
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
            · by_cases ha_odd : a % 2 = 1
              · have : (shiftBi x0 y0 gPrim).coeff a = 0 := by
                  ext i; by_contra hnz; have := hgP_sh_X2Y2 a i hnz; omega
                rw [this, zero_mul]
              · have hb_gt : jm < b := by by_contra hle; apply hneq; ext <;> dsimp <;> omega
                have hb_odd : b % 2 = 1 := by omega
                have hb_z : (shiftBi x0 y0 h2).coeff b = 0 := by
                  by_contra hbnz
                  have hbm : b ∈ oddS := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hbnz, hb_odd⟩
                  have := Finset.le_max' oddS b hbm; omega
                rw [hb_z, mul_zero]
          · intro h; simp at h
        rw [← hsh2_eq] at hprod_nz
        exact hprod_nz (hshf2_evY (dg + jm) (by omega))
      obtain ⟨h2_loc, hh2_loc_eq, _, _⟩ := exists_expand2_of_even_Y (shiftBi x0 y0 h2) hshh2_ev
      have hf2_fac : f2_loc = g1 * h2_loc := by
        have h1 : Polynomial.expand (Polynomial F) 2 f2_loc = Polynomial.expand (Polynomial F) 2 (g1 * h2_loc) := by
          rw [map_mul, ← hf2_loc_eq, ← hg1_eq, ← hh2_loc_eq, hsh2_eq]
        rw [Polynomial.ext_iff]; intro j
        have := congrArg (fun p : BiPoly F => p.coeff (2 * j)) h1
        simp only [Polynomial.coeff_expand (by norm_num : 0 < 2), dvd_mul_right, ↓reduceIte,
          Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at this
        exact this
      refine ⟨∑ j ∈ h2_loc.support, Polynomial.monomial j (evenPartX (h2_loc.coeff j)), ?_⟩
      rw [Polynomial.ext_iff]; intro j
      rw [hA2_loc_c, hf2_fac, Polynomial.coeff_mul, Polynomial.coeff_mul]
      have hlin : ∀ (S : Finset (ℕ × ℕ)) (fn : ℕ × ℕ → Polynomial F),
          evenPartX (∑ x ∈ S, fn x) = ∑ x ∈ S, evenPartX (fn x) := by
        intro S fn; ext n; rw [coeff_evenPartX, finset_sum_coeff, finset_sum_coeff]
        split_ifs with hn
        · apply Finset.sum_congr rfl; intro x _; rw [coeff_evenPartX, if_pos hn]
        · symm; apply Finset.sum_eq_zero; intro x _; rw [coeff_evenPartX, if_neg hn]
      rw [hlin]
      apply Finset.sum_congr rfl; intro ⟨a, b⟩ _
      have hg1_xev : ∀ i, i % 2 = 1 → (g1.coeff a).coeff i = 0 := fun i hi => by
        rw [hg1_c a]; by_contra hnz; have := hgP_sh_X2Y2 (2 * a) i hnz; omega
      rw [evenPartX_mul_of_xev _ _ hg1_xev]
      congr 1; rw [finset_sum_coeff]
      by_cases hb : b ∈ h2_loc.support
      · rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hne; simp [Polynomial.coeff_monomial, hne]
        · intro h; exact absurd hb h
      · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hb]
        · ext n; rw [coeff_evenPartX]; split_ifs <;> simp
        · intro k hk; simp [Polynomial.coeff_monomial, show k ≠ b by intro heq; subst heq; exact hb hk]
    -- Prove the EXACT identity Pe = C (X^2) * A0_loc + X * A2_loc directly from hdecomp!
    have hPe_exact : Pe = C (X ^ 2) * A0_loc + X * A2_loc := by
      -- First prove the char-2 cancellation between odd-Y of f1 and odd-X of f2!
      set C1_exp : BiPoly F := dXBi (Fpoly.coeff 2)
      have hC1_sum : C1_exp = ∑ e : KerDIdx wY W_F 2,
          if e.1.1 = 1 ∧ e.1.2.1 = 1 then C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 else 0 := by
        have hmon_xev : ∀ (c : F) (a1 b1 : ℕ), dXBi (C (C c) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) = 0 := by
          intro c a1 b1; apply dXBi_eq_zero_of_xev; intro j i hi
          rw [show C (C c) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1 = C (C c * X ^ (2 * a1)) * X ^ (2 * b1) by
            simp only [map_mul, map_pow, ← pow_mul], Polynomial.coeff_C_mul_X_pow]
          split_ifs; · rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
          · simp
        have hmon_X_dX : ∀ (c : F) (a1 b1 : ℕ),
            dXBi (C (C c) * C X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) =
              C (C c) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1 := by
          intro c a1 b1
          rw [show C (C c) * C X * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1 = C X * (C (C c) * C (X ^ 2) ^ a1 * (X ^ 2) ^ b1) by ring,
            dXBi_mul, hmon_xev, mul_zero, add_zero]
          have hdCX : dXBi (C X : BiPoly F) = 1 := by
            rw [Polynomial.ext_iff]; intro j; rw [coeff_dXBi, Polynomial.coeff_C, Polynomial.coeff_one]; split_ifs <;> simp
          rw [hdCX, one_mul]
        rw [Polynomial.ext_iff]; intro j; rw [coeff_dXBi, hf_terms.2.2, finset_sum_coeff, map_sum, finset_sum_coeff]
        apply Finset.sum_congr rfl; intro e _
        by_cases h1 : e.1.1 = 2 ∧ e.1.2.1 = 0
        · rw [if_pos h1, if_neg (by omega), ← coeff_dXBi, hmon_xev, Polynomial.coeff_zero]
        · rw [if_neg h1]
          by_cases h2 : e.1.1 = 1 ∧ e.1.2.1 = 1
          · rw [if_pos h2, if_pos h2, ← coeff_dXBi, hmon_X_dX]
          · rw [if_neg h2, if_neg h2, Polynomial.coeff_zero, Polynomial.derivative_zero]
      have hC1_X2Y2 : ∀ j i, (C1_exp.coeff j).coeff i ≠ 0 → i % 2 = 0 ∧ j % 2 = 0 := by
        intro j i hnz
        rw [hC1_sum, finset_sum_coeff, finset_sum_coeff] at hnz
        obtain ⟨e, _, henz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        split_ifs at henz
        · rw [show C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 =
              C (C (f_coord e) * X ^ (2 * e.1.2.2.2)) * X ^ (2 * e.1.2.2.1) by
              simp only [map_mul, map_pow, ← pow_mul], Polynomial.coeff_C_mul_X_pow] at henz
          split_ifs at henz
          · rw [Polynomial.coeff_C_mul_X_pow] at henz; split_ifs at henz <;> [omega; exact absurd rfl henz]
          · simp at henz
        · simp at henz
      have hshC1_X2Y2 := shiftBi_in_X2_Y2 x0 y0 C1_exp hC1_X2Y2
      -- Odd-t part of shiftBi f1 = shiftBi C1_exp, and odd-s part of shiftBi f2 = shiftBi C1_exp!
      have hf1_odd_t : ∀ j i, ((shiftBi x0 y0 (Fpoly.coeff 1)).coeff (2 * j + 1)).coeff i =
          ((shiftBi x0 y0 C1_exp).coeff (2 * j)).coeff i := by
        intro j i
        set A1_sum : BiPoly F := ∑ e : KerDIdx wY W_F 2,
          if e.1.1 = 1 ∧ e.1.2.1 = 0 then C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 else 0
        have hf1_sp : Fpoly.coeff 1 = A1_sum + C X * C0_exp + X * C1_exp := by
          rw [hf_terms.2.1, hC0_sum, hC1_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro e _
          by_cases h1 : e.1.1 = 1 ∧ e.1.2.1 = 0
          · rw [if_pos h1, if_pos h1, if_neg (by omega), if_neg (by omega), mul_zero, mul_zero, add_zero, add_zero]
          · rw [if_neg h1, if_neg h1, zero_add]
            by_cases h2 : e.1.1 = 0 ∧ e.1.2.1 = 1
            · rw [if_pos h2, if_pos h2, if_neg (by omega), mul_zero, add_zero]; ring
            · rw [if_neg h2, if_neg h2, mul_zero, zero_add]
              by_cases h3 : e.1.1 = 1 ∧ e.1.2.1 = 1
              · rw [if_pos h3, if_pos h3]; ring
              · rw [if_neg h3, if_neg h3, mul_zero]
        have hA1_X2Y2 : ∀ j' i', (A1_sum.coeff j').coeff i' ≠ 0 → i' % 2 = 0 ∧ j' % 2 = 0 := by
          intro j' i' hnz
          rw [finset_sum_coeff, finset_sum_coeff] at hnz
          obtain ⟨e, _, henz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          split_ifs at henz
          · rw [show C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 =
                C (C (f_coord e) * X ^ (2 * e.1.2.2.2)) * X ^ (2 * e.1.2.2.1) by
                simp only [map_mul, map_pow, ← pow_mul], Polynomial.coeff_C_mul_X_pow] at henz
            split_ifs at henz
            · rw [Polynomial.coeff_C_mul_X_pow] at henz; split_ifs at henz <;> [omega; exact absurd rfl henz]
            · simp at henz
          · simp at henz
        rw [hf1_sp, shiftBi_add, shiftBi_add, shiftBi_mul, shiftBi_mul, shiftBi_C, Polynomial.X_comp, shiftBi_X,
          add_mul (C (C y0))]
        have hz1 : (shiftBi x0 y0 A1_sum).coeff (2 * j + 1) = 0 := by
          ext i'; by_contra hnz; have := shiftBi_in_X2_Y2 x0 y0 A1_sum hA1_X2Y2 (2 * j + 1) i' hnz; omega
        have hz2 : (shiftBi x0 y0 C0_exp).coeff (2 * j + 1) = 0 := by
          ext i'; by_contra hnz; have := shiftBi_in_X2_Y2 x0 y0 C0_exp hC0_X2Y2 (2 * j + 1) i' hnz; omega
        have hz3 : (shiftBi x0 y0 C1_exp).coeff (2 * j + 1) = 0 := by
          ext i'; by_contra hnz; have := hshC1_X2Y2 (2 * j + 1) i' hnz; omega
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
          hz1, hz2, hz3, mul_zero, zero_add, Polynomial.coeff_zero]
      have hf2_odd_s : ∀ j i, ((shiftBi x0 y0 (Fpoly.coeff 2)).coeff (2 * j)).coeff (2 * i + 1) =
          ((shiftBi x0 y0 C1_exp).coeff (2 * j)).coeff (2 * i) := by
        intro j i
        set A2_sum : BiPoly F := ∑ e : KerDIdx wY W_F 2,
          if e.1.1 = 2 ∧ e.1.2.1 = 0 then C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 else 0
        have hf2_sp : Fpoly.coeff 2 = A2_sum + C X * C1_exp := by
          rw [hf_terms.2.2, hC1_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro e _
          by_cases h1 : e.1.1 = 2 ∧ e.1.2.1 = 0
          · rw [if_pos h1, if_pos h1, if_neg (by omega), mul_zero, add_zero]
          · rw [if_neg h1, if_neg h1, zero_add]
            by_cases h2 : e.1.1 = 1 ∧ e.1.2.1 = 1
            · rw [if_pos h2, if_pos h2]; ring
            · rw [if_neg h2, if_neg h2, mul_zero]
        have hA2_X2Y2 : ∀ j' i', (A2_sum.coeff j').coeff i' ≠ 0 → i' % 2 = 0 ∧ j' % 2 = 0 := by
          intro j' i' hnz
          rw [finset_sum_coeff, finset_sum_coeff] at hnz
          obtain ⟨e, _, henz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
          split_ifs at henz
          · rw [show C (C (f_coord e)) * C (X ^ 2) ^ e.1.2.2.2 * (X ^ 2) ^ e.1.2.2.1 =
                C (C (f_coord e) * X ^ (2 * e.1.2.2.2)) * X ^ (2 * e.1.2.2.1) by
                simp only [map_mul, map_pow, ← pow_mul], Polynomial.coeff_C_mul_X_pow] at henz
            split_ifs at henz
            · rw [Polynomial.coeff_C_mul_X_pow] at henz; split_ifs at henz <;> [omega; exact absurd rfl henz]
            · simp at henz
          · simp at henz
        rw [hf2_sp, shiftBi_add, shiftBi_mul, shiftBi_C, Polynomial.X_comp, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        have hz1 : ((shiftBi x0 y0 A2_sum).coeff (2 * j)).coeff (2 * i + 1) = 0 := by
          by_contra hnz; have := shiftBi_in_X2_Y2 x0 y0 A2_sum hA2_X2Y2 (2 * j) (2 * i + 1) hnz; omega
        have hz2 : ((shiftBi x0 y0 C1_exp).coeff (2 * j)).coeff (2 * i + 1) = 0 := by
          by_contra hnz; have := hshC1_X2Y2 (2 * j) (2 * i + 1) hnz; omega
        rw [hz1, hz2, mul_zero, zero_add, zero_add]
      ext j i
      have hc := congrArg (fun p : BiPoly F => (p.coeff (2 * j)).coeff i) hdecomp
      have hRHS_Pe : ((Polynomial.expand (Polynomial F) 2 Pe + X * Polynomial.expand (Polynomial F) 2 Po).coeff (2 * j)).coeff i =
          (Pe.coeff j).coeff i := by
        rw [Polynomial.coeff_add, Polynomial.coeff_expand (by norm_num : 0 < 2), if_pos ⟨j, rfl⟩,
          Nat.mul_div_cancel_left j (by norm_num)]
        have hXPo : (X * Polynomial.expand (Polynomial F) 2 Po).coeff (2 * j) = 0 := by
          cases j with
          | zero => rw [Polynomial.coeff_X_mul_zero]
          | succ j' => rw [show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, Polynomial.coeff_X_mul,
              Polynomial.coeff_expand (by norm_num : 0 < 2), if_neg (by omega)]
        rw [hXPo, add_zero]
      rw [hRHS_Pe] at hc
      rw [← hc]
      -- Evaluate LHS at (2 * j, i) vs (C (X^2) * A0_loc + X * A2_loc) at (j, i)!
      have hL1 : ((shiftBi x0 y0 (Fpoly.coeff 0) * C (X ^ 2)).coeff (2 * j)).coeff i =
          ((C (X ^ 2) * A0_loc).coeff j).coeff i := by
        rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, mul_comm _ (X ^ 2), Polynomial.coeff_X_pow_mul',
          Polynomial.coeff_X_pow_mul']
        split_ifs with hi2
        · rw [hsh0_split, Polynomial.coeff_add, hA0_loc_c j]
          have hXC0 : (X * shiftBi x0 y0 C0_exp).coeff (2 * j) = 0 := by
            cases j with
            | zero => rw [Polynomial.coeff_X_mul_zero]
            | succ j' =>
                rw [show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, Polynomial.coeff_X_mul]
                ext i'; by_contra hnz; have := shiftBi_in_X2_Y2 x0 y0 C0_exp hC0_X2Y2 (2 * j' + 1) i' hnz; omega
          rw [hXC0, add_zero]
        · rfl
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_add, Polynomial.coeff_add, hL1]
      -- Now match (shiftBi f1 * (C X * X) + shiftBi f2 * X^2) at (2*j, i) with (X * A2_loc) at (j, i)!
      cases j with
      | zero =>
          have hz1 : ((shiftBi x0 y0 (Fpoly.coeff 1) * (C X * X)).coeff 0) = 0 := by
            rw [← mul_assoc, Polynomial.coeff_mul_X_zero]
          have hz2 : ((shiftBi x0 y0 (Fpoly.coeff 2) * X ^ 2).coeff 0) = 0 := by
            rw [mul_comm, Polynomial.coeff_X_pow_mul']; simp
          rw [mul_zero, hz1, hz2, Polynomial.coeff_X_mul_zero, Polynomial.coeff_zero, add_zero, add_zero]
      | succ j' =>
          have h1 : ((shiftBi x0 y0 (Fpoly.coeff 1) * (C X * X)).coeff (2 * (j' + 1))).coeff i =
              if i = 0 then 0 else ((shiftBi x0 y0 (Fpoly.coeff 1)).coeff (2 * j' + 1)).coeff (i - 1) := by
            rw [← mul_assoc, show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
            cases i with
            | zero => rw [Polynomial.coeff_mul_X_zero]; rfl
            | succ i' => rw [Polynomial.coeff_mul_X]; simp
          have h2 : ((shiftBi x0 y0 (Fpoly.coeff 2) * X ^ 2).coeff (2 * (j' + 1))).coeff i =
              ((shiftBi x0 y0 (Fpoly.coeff 2)).coeff (2 * j')).coeff i := by
            rw [mul_comm, Polynomial.coeff_X_pow_mul', if_pos (by omega), show 2 * (j' + 1) - 2 = 2 * j' by omega]
          rw [h1, h2, Polynomial.coeff_X_mul, hA2_loc_c, hf2_loc_c, coeff_evenPartX]
          by_cases hi : i % 2 = 0
          · rw [if_pos hi]
            have hf1_z : (if i = 0 then 0 else ((shiftBi x0 y0 (Fpoly.coeff 1)).coeff (2 * j' + 1)).coeff (i - 1)) = 0 := by
              split_ifs with hi0
              · rfl
              · rw [hf1_odd_t]; by_contra hnz; have := hshC1_X2Y2 (2 * j') (i - 1) hnz; omega
            rw [hf1_z, add_zero]
          · rw [if_neg hi, add_zero, if_neg (by omega), hf1_odd_t]
            set m := i / 2
            have hi_eq : i = 2 * m + 1 := by omega
            have hi_sub : i - 1 = 2 * m := by omega
            conv_lhs => rw [hi_sub, hi_eq, hf2_odd_s]
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, ← hi_eq]
    -- Now Pe = C (X^2) * A0_loc + X * A2_loc with g1 ∣ A2_loc! Compute Res_V(Pe, g1; dStarEff/2, dg/2)!
    rcases hg1_dvd_A2 with ⟨q2_loc, hq2_loc⟩
    have hPe_mod : Pe = C (X ^ 2) * A0_loc + (X * q2_loc) * g1 := by
      rw [hPe_exact, hq2_loc]; ring
    have hA0_loc_d : A0_loc.natDegree ≤ dStarEff / 2 := by omega
    have hA2_loc_d : A2_loc.natDegree ≤ (Fpoly.coeff 2).natDegree / 2 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro j hj
      rw [hA2_loc_c, hf2_loc_c]
      have hle := hsh_deg_le (Fpoly.coeff 2)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      ext n; rw [coeff_evenPartX]; split_ifs <;> simp
    have hPe_d : Pe.natDegree ≤ dStarEff / 2 := by
      rw [hPe_exact]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans hA0_loc_d
      · refine Polynomial.natDegree_mul_le.trans ?_; rw [Polynomial.natDegree_X]; omega
    have hres_V : Polynomial.resultant Pe g1 (dStarEff / 2) (dg / 2) =
        X ^ dg * Polynomial.resultant A0_loc g1 (dStarEff / 2) (dg / 2) := by
      rw [hPe_mod,
        resultant_add_mul_right_deg _ _ _ (dStarEff / 2) (dg / 2)
          ((Polynomial.natDegree_C_mul_le _ _).trans hA0_loc_d) (by rwa [← hPe_mod]) hg1_deg,
        Polynomial.resultant_C_mul_left,
        ← pow_mul, show 2 * (dg / 2) = dg by omega]
    have hdvd_V : X ^ resOrdWeighted (dStarEff / 2) (2 * k + 2) (dg / 2) rre 2 ∣
        Polynomial.resultant Pe g1 (dStarEff / 2) (dg / 2) :=
      pow_dvd_resultant_of_weighted_ord X Pe g1 (dStarEff / 2) (2 * k + 2) (dg / 2) rre 2
        hPe_d (le_of_eq hg1_deg) hPe_ord hg1_ord
    -- Square BOTH sides and apply resultant_expand2_even!
    have hdvd_sq : X ^ (2 * resOrdWeighted (dStarEff / 2) (2 * k + 2) (dg / 2) rre 2) ∣
        X ^ (2 * dg) * Polynomial.resultant A0_sh_eff (shiftBi x0 y0 gPrim) dStarEff dg := by
      have hsq := pow_dvd_pow_of_dvd hdvd_V 2
      rw [← pow_mul, mul_comm _ 2, hres_V, mul_pow, ← pow_mul, mul_comm dg 2] at hsq
      have hexp2 := resultant_expand2_even A0_loc g1 (dStarEff / 2) (dg / 2) hA0_loc_d hg1_deg
      rw [← hA0_loc_eq, ← hg1_eq, show 2 * (dStarEff / 2) = dStarEff by omega,
        show 2 * (dg / 2) = dg by omega] at hexp2
      rwa [← hexp2] at hsq
    by_cases hle : 2 * dg ≤ 2 * resOrdWeighted (dStarEff / 2) (2 * k + 2) (dg / 2) rre 2
    · have hsplit : (X : Polynomial F) ^ (2 * resOrdWeighted (dStarEff / 2) (2 * k + 2) (dg / 2) rre 2) =
          (X : Polynomial F) ^ (2 * dg) * (X : Polynomial F) ^ (2 * resOrdWeighted (dStarEff / 2) (2 * k + 2) (dg / 2) rre 2 - 2 * dg) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hsplit] at hdvd_sq
      exact (mul_dvd_mul_iff_left (pow_ne_zero (2 * dg) Polynomial.X_ne_zero)).mp hdvd_sq
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), pow_zero]; exact one_dvd _
  · -- Branch 2: vp_part + dStarEff * rq!
    rw [add_comm, pow_add]; apply mul_dvd_mul hqX_dvd
    apply X_sub_C_pow_dvd_of_comp_shift x0 _ _
    rw [← hres_eff]
    set d0' : ℕ := A0_sh_eff.natDegree
    have hd0'_mem : d0' ∈ List.range (dStarEff + 1) := List.mem_range.mpr (by omega)
    have hmin_le : ((List.range (dStarEff + 1)).map (fun d0 =>
        resOrdExact d0 (2 * k - 2) dg rre + (dStarEff - d0) * (rre - dg))).foldl Nat.min
          (resOrdExact 0 (2 * k - 2) dg rre + dStarEff * (rre - dg)) ≤
        resOrdExact d0' (2 * k - 2) dg rre + (dStarEff - d0') * (rre - dg) := by
      have hfold_map : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
          (l.map f).foldl Nat.min init = l.foldl (fun acc y => Nat.min acc (f y)) init := by
        intro l f; induction l with
        | nil => intro _; rfl
        | cons a t ih => intro init; simp only [List.map_cons, List.foldl_cons]; exact ih _
      rw [hfold_map]
      exact hfold_le_mem (List.range (dStarEff + 1)) _ _ d0' hd0'_mem
    refine (pow_dvd_pow X hmin_le).trans ?_
    have hA0sh_bm : biMultGE (0 : F) 0 A0_sh_eff (2 * k - 2) := by
      intro i j hij; rw [shiftBi_zero_zero]
      by_cases hj : j % 2 = 0
      · have heq := congrArg (fun p : BiPoly F => (p.coeff j).coeff i) hsh0_split
        have hXC0 : (X * shiftBi x0 y0 C0_exp).coeff j = 0 := by
          cases j with
          | zero => rw [Polynomial.coeff_X_mul_zero]
          | succ j' =>
              rw [Polynomial.coeff_X_mul]
              ext i'; by_contra hnz; have := shiftBi_in_X2_Y2 x0 y0 C0_exp hC0_X2Y2 j' i' hnz; omega
        rw [Polynomial.coeff_add, hXC0, add_zero] at heq
        rw [← heq]; exact hbm0 i j hij
      · by_contra hnz; have := hA0sh_X2Y2 j i hnz; omega
    have hgPsh_bm : biMultGE (0 : F) 0 (shiftBi x0 y0 gPrim) rre := by
      intro i j hij; rw [shiftBi_zero_zero]; exact biMultGE_biMult x0 y0 gPrim i j hij
    have hres_split : Polynomial.resultant A0_sh_eff (shiftBi x0 y0 gPrim) dStarEff dg =
        (shiftBi x0 y0 gPrim).leadingCoeff ^ (dStarEff - d0') *
          Polynomial.resultant A0_sh_eff (shiftBi x0 y0 gPrim) d0' dg := by
      have hneg1 : (-1 : Polynomial F) = 1 := CharTwo.neg_eq 1
      conv_lhs =>
        rw [show dStarEff = d0' + (dStarEff - d0') by omega,
          Polynomial.resultant_add_left_deg _ _ d0' dg (dStarEff - d0') le_rfl,
          show (shiftBi x0 y0 gPrim).coeff dg = (shiftBi x0 y0 gPrim).leadingCoeff by
            rw [Polynomial.leadingCoeff, hshg_deg],
          hneg1, one_pow, one_mul]
    rw [hres_split, add_comm, pow_add]
    apply mul_dvd_mul
    · have hlc_dvd : X ^ (rre - dg) ∣ (shiftBi x0 y0 gPrim).leadingCoeff := by
        have h1 := pow_dvd_leadingCoeff_of_biMultGE (0 : F) 0 (shiftBi x0 y0 gPrim) dg rre hshg_deg hgPsh_bm
        simpa using h1
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hlc_dvd (dStarEff - d0')
    · have h2 := pow_dvd_resultant_of_biMultGE (0 : F) 0 A0_sh_eff (shiftBi x0 y0 gPrim) d0' (2 * k - 2) dg rre
        hA0sh_bm hgPsh_bm le_rfl (le_of_eq hshg_deg)
      rwa [shiftBi_zero_zero, shiftBi_zero_zero] at h2

end KerDResultants

/-! ### Part 4: Char-2 `ker(D)` PDE Parity, Primitive GCD Decomposition & `2A`/`2B` Dichotomy -/

section KerD2UFD

variable {F : Type*} [Field F] [CharP F 2]

end KerD2UFD
end B6407SmallAlg
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407SmallAlgPart2

-- merged module Binary6407SmallAlgPart3
section Merged_Binary6407SmallAlgPart3

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

/-!
# Tables 1, 2, 3, and 3-2B: Contiguous Certificate Coverage, Char-2 Resultant & UFD Algebra

Provides:
1. `decide`-verified contiguous coverage theorems (`exists_t1Cert`, `exists_t2Cert`, `exists_t3Cert`)
   over `B6407CertsT1`, `B6407CertsT2`, and `B6407CertsT3` (`O(n)` synchronized cover check for T3!).
2. Multiplicativity of `wdegBi` (`wdegBi_mul`) and exact 2D multiplicity `biMult` (`biMult_mul`,
   `biMult_even_of_in_F_X2_Y2`).
3. Resultant shift/cancellation identity (`resultant_add_mul_right_deg`) and char-2 `ker(D)`
   resultant divisibility theorems:
   - `kerD1_resY_ord` (Table 1 `v_ker` + `v_pln`),
   - `kerD2_resY_f0_g_ord` (Table 3 general `v_ker` + `v_pln` and 2B `q, g_1`),
   - `kerD2_resY_f0_g_2A_ord` (Table 3 Subcase 2A `g = q(X) * g_e(X^2, Y^2)`).
4. Char-2 `ker(D)` UFD decomposition for `deg_R = 2` (`kerD2_gcd_decomp` and `kerD2_2A_2B_dichotomy`).
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407SmallAlg

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial  B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6401KerD2 B6407IntFarkas B6407IntSmallCerts
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
section KerD2UFD
variable {F : Type*} [Field F] [CharP F 2]

lemma deriv_eq_zero_iff_even_coeffs {A : Type*} [CommRing A] [CharP A 2] (p : Polynomial A) :
    p.derivative = 0 ↔ ∀ j, j % 2 = 1 → p.coeff j = 0 := by
  constructor
  · intro h j hj
    have h0 := congrArg (fun q : Polynomial A => q.coeff (j - 1)) h
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_succ, Nat.succ_eq_add_one,
      show j - 1 + 1 = j by omega] at h0
    have hodd : ((j : ℕ) : A) = 1 := by
      have : j = 2 * (j / 2) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        CharTwo.two_eq_zero, zero_mul, zero_add]
    rwa [hodd, mul_one] at h0
  · intro h; ext n
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_succ]
    by_cases hn : (n + 1) % 2 = 1
    · rw [h (n + 1) hn, zero_mul]
    · have hev : ((n + 1 : ℕ) : A) = 0 := by
        have : n + 1 = 2 * ((n + 1) / 2) := by omega
        rw [this, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]
      rw [hev, mul_zero]

lemma natDegree_even_of_deriv_eq_zero {A : Type*} [CommRing A] [CharP A 2] {p : Polynomial A}
    (hp : p.derivative = 0) : p.natDegree % 2 = 0 := by
  by_cases h0 : p = 0
  · simp [h0]
  · by_contra hne
    have hodd : p.natDegree % 2 = 1 := by omega
    have hz := (deriv_eq_zero_iff_even_coeffs p).mp hp p.natDegree hodd
    exact Polynomial.leadingCoeff_ne_zero.mpr h0 hz

lemma dXBi_eq_zero_iff_even_X (g : BiPoly F) :
    B6401ContactKerD.dXBi g = 0 ↔ ∀ j i, i % 2 = 1 → (g.coeff j).coeff i = 0 := by
  constructor
  · intro h j i hi
    have hj : (g.coeff j).derivative = 0 := by
      have := congrArg (fun p : BiPoly F => p.coeff j) h
      rwa [B6401ContactKerD.coeff_dXBi, Polynomial.coeff_zero] at this
    exact (deriv_eq_zero_iff_even_coeffs (g.coeff j)).mp hj i hi
  · intro h; rw [Polynomial.ext_iff]; intro j
    rw [B6401ContactKerD.coeff_dXBi, Polynomial.coeff_zero]
    exact (deriv_eq_zero_iff_even_coeffs (g.coeff j)).mpr (h j)

lemma dXBi_sq (g : BiPoly F) : B6401ContactKerD.dXBi (g ^ 2) = 0 := by
  rw [sq, B6401ContactKerD.dXBi_mul, mul_comm g (B6401ContactKerD.dXBi g), CharTwo.add_self_eq_zero]

lemma dXBi_pow_two_mul (g : BiPoly F) (k : ℕ) : B6401ContactKerD.dXBi (g ^ (2 * k)) = 0 := by
  rw [mul_comm, pow_mul]; exact dXBi_sq (g ^ k)

lemma dXBi_C (p : Polynomial F) : B6401ContactKerD.dXBi (C p) = C p.derivative := by
  rw [Polynomial.ext_iff]; intro j
  rw [B6401ContactKerD.coeff_dXBi, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

lemma natDegree_contact_dXBi_le (g : BiPoly F) : (B6401ContactKerD.dXBi g).natDegree ≤ g.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro j hj
  rw [B6401ContactKerD.coeff_dXBi, Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.derivative_zero]

lemma deriv_pow_two_mul {A : Type*} [CommRing A] [CharP A 2] (p : Polynomial A) (k : ℕ) :
    (p ^ (2 * k)).derivative = 0 := by
  rw [mul_comm, pow_mul, sq, Polynomial.derivative_mul, mul_comm (p ^ k) _, CharTwo.add_self_eq_zero]

lemma natDegree_le_or_even_of_deriv_eq_dXBi (f g : BiPoly F) (h : f.derivative = B6401ContactKerD.dXBi g) :
    f.natDegree ≤ g.natDegree + 1 ∨ f.natDegree % 2 = 0 := by
  by_cases hev : f.natDegree % 2 = 0
  · exact Or.inr hev
  · left
    have hf0 : f ≠ 0 := by intro h0; simp [h0] at hev
    have hodd : f.natDegree % 2 = 1 := by omega
    have hpos : 1 ≤ f.natDegree := by omega
    have hcoeff : (f.derivative).coeff (f.natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative, ← Nat.cast_succ, Nat.succ_eq_add_one,
        show f.natDegree - 1 + 1 = f.natDegree by omega]
      have hc1 : ((f.natDegree : ℕ) : Polynomial F) = 1 := by
        have : f.natDegree = 2 * (f.natDegree / 2) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          CharTwo.two_eq_zero, zero_mul, zero_add]
      rw [hc1, mul_one]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf0
    have hle1 : f.natDegree - 1 ≤ (f.derivative).natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff
    have hle2 : (f.derivative).natDegree ≤ g.natDegree := by rw [h]; exact natDegree_contact_dXBi_le g
    omega

/-- **Char-2 `ker(D)` PDE & Parity Facts (`deg_R = 1`):** -/
theorem kerD1_pde_facts {Fpoly : ContactPoly F} (hker : contactDeriv Fpoly = 0) (hdeg : Fpoly.natDegree ≤ 1) :
    (Fpoly.coeff 1).derivative = 0 ∧
    (Fpoly.coeff 1).natDegree % 2 = 0 ∧
    (Fpoly.coeff 0).derivative = B6401ContactKerD.dXBi (Fpoly.coeff 1) ∧
    ((Fpoly.coeff 0).natDegree ≤ (Fpoly.coeff 1).natDegree + 1 ∨ (Fpoly.coeff 0).natDegree % 2 = 0) := by
  have hc2 := congrArg (fun Q : ContactPoly F => Q.coeff 2) hker
  rw [coeff_contactDeriv, Polynomial.coeff_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Fpoly.natDegree < 2)] at hc2
  have hd0 : B6401ContactKerD.dXBi (0 : BiPoly F) = 0 := by
    rw [Polynomial.ext_iff]; intro j; simp [B6401ContactKerD.coeff_dXBi]
  rw [hd0, zero_add] at hc2
  simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, show 2 - 1 = 1 by rfl] at hc2
  have hc1 := congrArg (fun Q : ContactPoly F => Q.coeff 1) hker
  rw [coeff_contactDeriv, Polynomial.coeff_zero] at hc1
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self] at hc1
  have hf0d : (Fpoly.coeff 0).derivative = B6401ContactKerD.dXBi (Fpoly.coeff 1) := by
    have h := congrArg (· + B6401ContactKerD.dXBi (Fpoly.coeff 1)) hc1
    rw [zero_add, add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h
    exact h
  exact ⟨hc2, natDegree_even_of_deriv_eq_zero hc2, hf0d,
    natDegree_le_or_even_of_deriv_eq_dXBi _ _ hf0d⟩

/-- **Char-2 `ker(D)` PDE & Parity Facts (`deg_R = 2`):** -/
theorem kerD2_pde_facts {Fpoly : ContactPoly F} (hker : contactDeriv Fpoly = 0) (hdeg : Fpoly.natDegree ≤ 2) :
    (Fpoly.coeff 2).derivative = 0 ∧
    (Fpoly.coeff 2).natDegree % 2 = 0 ∧
    (Fpoly.coeff 1).derivative = B6401ContactKerD.dXBi (Fpoly.coeff 2) ∧
    ((Fpoly.coeff 1).natDegree ≤ (Fpoly.coeff 2).natDegree + 1 ∨ (Fpoly.coeff 1).natDegree % 2 = 0) ∧
    (Fpoly.coeff 0).derivative = B6401ContactKerD.dXBi (Fpoly.coeff 1) ∧
    ((Fpoly.coeff 0).natDegree ≤ (Fpoly.coeff 1).natDegree + 1 ∨ (Fpoly.coeff 0).natDegree % 2 = 0) := by
  have hd0 : B6401ContactKerD.dXBi (0 : BiPoly F) = 0 := by
    rw [Polynomial.ext_iff]; intro j; simp [B6401ContactKerD.coeff_dXBi]
  have hc3 := congrArg (fun Q : ContactPoly F => Q.coeff 3) hker
  rw [coeff_contactDeriv, Polynomial.coeff_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Fpoly.natDegree < 3), hd0, zero_add] at hc3
  simp only [show (3 : ℕ) ≠ 0 by omega, ↓reduceIte, show 3 - 1 = 2 by rfl] at hc3
  have hc2 := congrArg (fun Q : ContactPoly F => Q.coeff 2) hker
  rw [coeff_contactDeriv, Polynomial.coeff_zero] at hc2
  simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, show 2 - 1 = 1 by rfl] at hc2
  have hf1d : (Fpoly.coeff 1).derivative = B6401ContactKerD.dXBi (Fpoly.coeff 2) := by
    have h := congrArg (· + B6401ContactKerD.dXBi (Fpoly.coeff 2)) hc2
    rw [zero_add, add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h
    exact h
  have hc1 := congrArg (fun Q : ContactPoly F => Q.coeff 1) hker
  rw [coeff_contactDeriv, Polynomial.coeff_zero] at hc1
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self] at hc1
  have hf0d : (Fpoly.coeff 0).derivative = B6401ContactKerD.dXBi (Fpoly.coeff 1) := by
    have h := congrArg (· + B6401ContactKerD.dXBi (Fpoly.coeff 1)) hc1
    rw [zero_add, add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h
    exact h
  exact ⟨hc3, natDegree_even_of_deriv_eq_zero hc3, hf1d,
    natDegree_le_or_even_of_deriv_eq_dXBi _ _ hf1d, hf0d,
    natDegree_le_or_even_of_deriv_eq_dXBi _ _ hf0d⟩

lemma natDegree_pos_of_irred {K : Type*} [Field K] {p : K[X]} (hp : Irreducible p) :
    0 < p.natDegree :=
  Nat.pos_of_ne_zero fun h0 => hp.not_isUnit
    (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hp.ne_zero, h0]; rfl))

open scoped Classical in
lemma isPrimitive_pow_bi {p : BiPoly F} (hp : p.IsPrimitive) :
    ∀ n : ℕ, (p ^ n).IsPrimitive
  | 0 => by rw [pow_zero]; exact Polynomial.isPrimitive_one
  | n + 1 => by rw [pow_succ]; exact (isPrimitive_pow_bi hp n).mul hp

/-- Over ANY char-2 field `K`, if `g.derivative ≠ 0`, then `g` has an irreducible factor `p`
with `p.derivative ≠ 0` appearing to an ODD exact multiplicity `2k + 1`! -/
lemma exists_odd_irred_of_deriv_ne_zero {K : Type*} [Field K] [CharP K 2] :
    ∀ n : ℕ, ∀ g : K[X], g.natDegree ≤ n → g.derivative ≠ 0 →
      ∃ (p r : K[X]) (k : ℕ), Irreducible p ∧ p.derivative ≠ 0 ∧ g = p ^ (2 * k + 1) * r ∧ ¬ p ∣ r := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro g hgn hgd
    have hg0 : g ≠ 0 := by intro h0; subst h0; simp at hgd
    have hgpos : 0 < g.natDegree := by
      by_contra h0
      have hC := Polynomial.eq_C_of_natDegree_eq_zero (p := g) (by omega)
      rw [hC, Polynomial.derivative_C] at hgd; exact hgd rfl
    have hgn_nu : ¬ IsUnit g := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hgn_nu hg0
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    have hp_pos : 0 < p.natDegree := natDegree_pos_of_irred hp_irr
    -- Extract maximal power m ≥ 1 of p dividing g!
    have hex_max : ∃ m : ℕ, 1 ≤ m ∧ p ^ m ∣ g ∧ ¬ p ^ (m + 1) ∣ g := by
      have hfin : ∃ m : ℕ, ¬ p ^ (m + 1) ∣ g := by
        refine ⟨g.natDegree, fun hd => ?_⟩
        have hle := Polynomial.natDegree_le_of_dvd hd hg0
        rw [Polynomial.natDegree_pow] at hle; nlinarith
      let m0 := Nat.find hfin
      have hm0_not : ¬ p ^ (m0 + 1) ∣ g := Nat.find_spec hfin
      have hm0_pos : 1 ≤ m0 := by
        by_contra h0
        have hm0z : m0 = 0 := by omega
        rw [hm0z, zero_add, pow_one] at hm0_not; exact hm0_not hp_dvd
      have hm0_dvd : p ^ m0 ∣ g := by
        have hlt := Nat.find_min hfin (show m0 - 1 < m0 by omega)
        push Not at hlt; rwa [show m0 - 1 + 1 = m0 by omega] at hlt
      exact ⟨m0, hm0_pos, hm0_dvd, hm0_not⟩
    obtain ⟨m, hm1, ⟨r, hr_eq⟩, hnot_succ⟩ := hex_max
    have hndvd_r : ¬ p ∣ r := by
      intro ⟨s, hs⟩; apply hnot_succ; refine ⟨s, ?_⟩
      rw [hr_eq, hs, pow_succ]; ring
    have hr0 : r ≠ 0 := by intro h0; subst h0; rw [mul_zero] at hr_eq; exact hg0 hr_eq
    have hr_lt : r.natDegree < g.natDegree := by
      rw [hr_eq, Polynomial.natDegree_mul (pow_ne_zero m hp_irr.ne_zero) hr0, Polynomial.natDegree_pow]
      nlinarith
    by_cases hpd_odd : p.derivative ≠ 0 ∧ m % 2 = 1
    · exact ⟨p, r, m / 2, hp_irr, hpd_odd.1, by rwa [show 2 * (m / 2) + 1 = m by omega], hndvd_r⟩
    · have hpm_d : (p ^ m).derivative = 0 := by
        by_cases hpd0 : p.derivative = 0
        · rw [Polynomial.derivative_pow, hpd0, mul_zero]
        · have hm_ev : m % 2 ≠ 1 := fun h => hpd_odd ⟨hpd0, h⟩
          have hev : m = 2 * (m / 2) := by omega
          rw [hev]; exact deriv_pow_two_mul p (m / 2)
      have hrd : r.derivative ≠ 0 := by
        intro h0; apply hgd
        rw [hr_eq, Polynomial.derivative_mul, hpm_d, h0, zero_mul, mul_zero, add_zero]
      obtain ⟨p', r', k', hp'_irr, hp'_d, hr'_eq, hp'_ndvd⟩ := ih r.natDegree (by omega) r le_rfl hrd
      have hp'_prime : Prime p' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp'_irr
      have hndvd_pm : ¬ p' ∣ p ^ m := by
        intro hdiv
        have hp'_dvd_p : p' ∣ p := hp'_prime.dvd_of_dvd_pow hdiv
        have hassoc : Associated p' p := hp'_irr.associated_of_dvd hp_irr hp'_dvd_p
        have hp_dvd_r : p ∣ r := (hassoc.symm.dvd).trans (by rw [hr'_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
        exact hndvd_r hp_dvd_r
      have hndvd_prod : ¬ p' ∣ p ^ m * r' := fun h =>
        (hp'_prime.dvd_or_dvd h).elim hndvd_pm hp'_ndvd
      exact ⟨p', p ^ m * r', k', hp'_irr, hp'_d, by rw [hr_eq, hr'_eq]; ring, hndvd_prod⟩

/-- Pull any nonzero `pK : (RatFunc F)[X]` back to a primitive polynomial `p : BiPoly F`
whose image in `(RatFunc F)[X]` is associated to `pK`! -/
lemma exists_prim_associated_ratFunc (pK : Polynomial (RatFunc F)) (hpK : pK ≠ 0) :
    ∃ p : BiPoly F, p.IsPrimitive ∧ p ≠ 0 ∧ p.natDegree = pK.natDegree ∧
      Associated (p.map (algebraMap (Polynomial F) (RatFunc F))) pK := by
  classical
  let ι : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hι : Function.Injective ι := IsFractionRing.injective (Polynomial F) (RatFunc F)
  -- Clear denominators of all coefficients j ≤ pK.natDegree!
  have hclear : ∀ j : ℕ, ∃ (n d : Polynomial F), d ≠ 0 ∧ pK.coeff j * ι d = ι n := by
    intro j
    obtain ⟨⟨n, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial F)) (pK.coeff j)
    exact ⟨n, d, nonZeroDivisors.ne_zero d.2, hd⟩
  choose num den hden_ne hden_eq using hclear
  let D : Polynomial F := ∏ j ∈ Finset.range (pK.natDegree + 1), den j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j
  let q : BiPoly F := ∑ j ∈ Finset.range (pK.natDegree + 1),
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
  let p : BiPoly F := q.primPart
  have hp_prim : p.IsPrimitive := q.isPrimitive_primPart
  have hp_ne : p ≠ 0 := q.primPart_ne_zero
  have hcont_ne : q.content ≠ 0 := (Polynomial.content_eq_zero_iff).not.mpr hq_ne
  have hcont_ι : ι q.content ≠ 0 := fun h => hcont_ne (hι (by rwa [map_zero]))
  have hD_ι : ι D ≠ 0 := fun h => hD_ne (hι (by rwa [map_zero]))
  have hp_map : p.map ι = C ((ι q.content)⁻¹ * ι D) * pK := by
    have hq_fac := congrArg (Polynomial.map ι) q.eq_C_content_mul_primPart
    rw [Polynomial.map_mul, Polynomial.map_C, hq_map] at hq_fac
    have hm := congrArg (C (ι q.content)⁻¹ * ·) hq_fac
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcont_ι, map_one, one_mul] at hm
    rw [← hm, map_mul, mul_assoc]
  have hu : IsUnit (C ((ι q.content)⁻¹ * ι D) : Polynomial (RatFunc F)) :=
    Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero (inv_ne_zero hcont_ι) hD_ι))
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨p, hp_prim, hp_ne, ?_, ⟨u⁻¹, ?_⟩⟩
  · have h1 := congrArg Polynomial.natDegree hp_map
    rw [Polynomial.natDegree_map_eq_of_injective hι,
      Polynomial.natDegree_C_mul (mul_ne_zero (inv_ne_zero hcont_ι) hD_ι)] at h1
    exact h1
  · rw [hp_map, ← hu_eq, mul_comm (↑u : Polynomial (RatFunc F)) pK, mul_assoc, Units.mul_inv, mul_one]

/-- Exact even multiplicity of any primitive irreducible `p : BiPoly F` (`p.derivative ≠ 0`) in
a nonzero `f : BiPoly F` with `f.derivative = 0`! -/
lemma even_max_pow_of_deriv_eq_zero {p f : BiPoly F}
    (hp_prim : p.IsPrimitive) (hp_irrK : Irreducible (p.map (algebraMap (Polynomial F) (RatFunc F))))
    (hp_d : p.derivative ≠ 0) (hf0 : f ≠ 0) (hf_d : f.derivative = 0)
    (m : ℕ) (r : BiPoly F) (heq : f = p ^ m * r) (hndvd : ¬ p ∣ r) :
    m % 2 = 0 := by
  classical
  let ι : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hι : Function.Injective ι := IsFractionRing.injective (Polynomial F) (RatFunc F)
  by_contra hodd
  have hm1 : 1 ≤ m := by omega
  have hodd' : ((m : ℕ) : Polynomial F) = 1 := by
    have : m = 2 * (m / 2) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      CharTwo.two_eq_zero, zero_mul, zero_add]
  have hd := congrArg Polynomial.derivative heq
  rw [hf_d, Polynomial.derivative_mul, Polynomial.derivative_pow] at hd
  have hm_cast : ((m : ℕ) : BiPoly F) = 1 := by rw [← map_natCast C, hodd', map_one]
  simp only [Polynomial.C_eq_natCast, hm_cast, one_mul] at hd
  have hp_dvd_prod : p ∣ p.derivative * r := by
    have hp_ne : p ^ (m - 1) ≠ 0 := pow_ne_zero _ hp_prim.ne_zero
    have hsplit : p ^ m = p ^ (m - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hm1]
    rw [hsplit] at hd
    have hfact : p ^ (m - 1) * (p.derivative * r + p * r.derivative) = 0 := by
      linear_combination -hd
    have hzero : p.derivative * r + p * r.derivative = 0 := (mul_eq_zero.mp hfact).resolve_left hp_ne
    refine ⟨r.derivative, ?_⟩
    have := congrArg (· + p * r.derivative) hzero
    rw [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
    exact this
  -- Lift divisibility to (RatFunc F)[X] where p.map ι is prime!
  have hp_dvdK : p.map ι ∣ (p.derivative).map ι * r.map ι := by
    rcases hp_dvd_prod with ⟨q, hq⟩
    exact ⟨q.map ι, by rw [← Polynomial.map_mul, hq, Polynomial.map_mul]⟩
  have hp_primeK : Prime (p.map ι) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irrK
  rcases hp_primeK.dvd_or_dvd hp_dvdK with hdvd_d | hdvd_r
  · have hd_ne : (p.derivative).map ι ≠ 0 := (Polynomial.map_ne_zero_iff hι).mpr hp_d
    have hle := Polynomial.natDegree_le_of_dvd hdvd_d hd_ne
    rw [Polynomial.natDegree_map_eq_of_injective hι, Polynomial.natDegree_map_eq_of_injective hι] at hle
    have hlt := Polynomial.natDegree_derivative_lt (p := p) (fun h0 =>
      hp_d (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]))
    omega
  · exact hndvd (hp_prim.dvd_of_fraction_map_dvd_fraction_map hdvd_r)

/-- **Master Char-2 `ker(D)` `deg_R = 2` Primitive GCD Decomposition (`kerD2_gcd_decomp`):**
For ANY `Fpoly ∈ ker(D)` of `deg_R = 2` (`f1 ≠ 0, f2 ≠ 0`) over ANY `[Field F] [CharP F 2]`:
extracts `qX : F[X]`, `gPrim, h1, h2 : BiPoly F` with:
- `g = C qX * gPrim`, `f1 = g * h1`, `f2 = g * h2`,
- `gPrim.IsPrimitive`, `IsRelPrime (h1.map ι) (h2.map ι)`,
- `gPrim.derivative = 0`, `g.derivative = 0`, `h2.derivative = 0`, `g.natDegree % 2 = 0`,
- `gPrim ∣ dXBi gPrim * h2`! -/
theorem kerD2_gcd_decomp {Fpoly : ContactPoly F}
    (hker : contactDeriv Fpoly = 0) (hdeg : Fpoly.natDegree ≤ 2)
    (hf1_ne : Fpoly.coeff 1 ≠ 0) (hf2_ne : Fpoly.coeff 2 ≠ 0) :
    let f1 := Fpoly.coeff 1
    let f2 := Fpoly.coeff 2
    let ι : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
    ∃ (qX : Polynomial F) (gPrim h1 h2 : BiPoly F),
      qX ≠ 0 ∧ gPrim.IsPrimitive ∧ gPrim ≠ 0 ∧ h1 ≠ 0 ∧ h2 ≠ 0 ∧
      f1 = C qX * gPrim * h1 ∧
      f2 = C qX * gPrim * h2 ∧
      IsRelPrime (h1.map ι) (h2.map ι) ∧
      gPrim.derivative = 0 ∧
      (C qX * gPrim).derivative = 0 ∧
      h2.derivative = 0 ∧
      (C qX * gPrim).natDegree = gPrim.natDegree ∧
      gPrim.natDegree % 2 = 0 ∧
      gPrim ∣ B6401ContactKerD.dXBi gPrim * h2 := by
  intro f1 f2 ι
  classical
  change f1 ≠ 0 at hf1_ne
  change f2 ≠ 0 at hf2_ne
  have hι : Function.Injective ι := IsFractionRing.injective (Polynomial F) (RatFunc F)
  have ⟨hf2_d, _, hf1_d, _, _, _⟩ := kerD2_pde_facts hker hdeg
  set f1K : Polynomial (RatFunc F) := f1.map ι
  set f2K : Polynomial (RatFunc F) := f2.map ι
  have hf1K_ne : f1K ≠ 0 := (Polynomial.map_ne_zero_iff hι).mpr hf1_ne
  have hf2K_ne : f2K ≠ 0 := (Polynomial.map_ne_zero_iff hι).mpr hf2_ne
  let gK : Polynomial (RatFunc F) := EuclideanDomain.gcd f1K f2K
  have hgK_ne : gK ≠ 0 := fun h0 => hf2K_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  obtain ⟨gPrim, hgP_prim, hgP_ne, hgP_deg, hgP_assoc⟩ := exists_prim_associated_ratFunc gK hgK_ne
  have hgP_dvd1 : gPrim ∣ f1 :=
    hgP_prim.dvd_of_fraction_map_dvd_fraction_map (hgP_assoc.dvd.trans (EuclideanDomain.gcd_dvd_left f1K f2K))
  have hgP_dvd2 : gPrim ∣ f2 :=
    hgP_prim.dvd_of_fraction_map_dvd_fraction_map (hgP_assoc.dvd.trans (EuclideanDomain.gcd_dvd_right f1K f2K))
  rcases hgP_dvd1 with ⟨h1_raw, hh1_raw⟩
  rcases hgP_dvd2 with ⟨h2_raw, hh2_raw⟩
  have hh1r_ne : h1_raw ≠ 0 := fun h0 => hf1_ne (by rw [hh1_raw, h0, mul_zero])
  have hh2r_ne : h2_raw ≠ 0 := fun h0 => hf2_ne (by rw [hh2_raw, h0, mul_zero])
  -- Factor out common X-content qX = gcd(h1_raw.content, h2_raw.content)!
  let qX : Polynomial F := EuclideanDomain.gcd h1_raw.content h2_raw.content
  have hqX_ne : qX ≠ 0 := fun h0 =>
    (Polynomial.content_eq_zero_iff.not.mpr hh2r_ne) (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hqX_dvd1 : C qX ∣ h1_raw :=
    (_root_.map_dvd C (EuclideanDomain.gcd_dvd_left _ _)).trans h1_raw.C_content_dvd
  have hqX_dvd2 : C qX ∣ h2_raw :=
    (_root_.map_dvd C (EuclideanDomain.gcd_dvd_right _ _)).trans h2_raw.C_content_dvd
  rcases hqX_dvd1 with ⟨h1, hh1⟩
  rcases hqX_dvd2 with ⟨h2, hh2⟩
  have hf1_fac : f1 = C qX * gPrim * h1 := by rw [hh1_raw, hh1]; ring
  have hf2_fac : f2 = C qX * gPrim * h2 := by rw [hh2_raw, hh2]; ring
  have hh1_ne : h1 ≠ 0 := fun h0 => hf1_ne (by rw [hf1_fac, h0, mul_zero])
  have hh2_ne : h2 ≠ 0 := fun h0 => hf2_ne (by rw [hf2_fac, h0, mul_zero])
  -- Prove IsRelPrime (h1.map ι) (h2.map ι) in (RatFunc F)[X]!
  have hrel : IsRelPrime (h1.map ι) (h2.map ι) := by
    intro d hd1 hd2
    have hqι : ι qX ≠ 0 := fun h => hqX_ne (hι (by rwa [map_zero]))
    have hqU : IsUnit (C (ι qX) : Polynomial (RatFunc F)) := Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hqι)
    have h1_eq : f1K = C (ι qX) * gPrim.map ι * h1.map ι := by
      dsimp [f1K]; rw [hf1_fac, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    have h2_eq : f2K = C (ι qX) * gPrim.map ι * h2.map ι := by
      dsimp [f2K]; rw [hf2_fac, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    have hd_mul : gPrim.map ι * d ∣ gK := by
      apply EuclideanDomain.dvd_gcd
      · rw [h1_eq]; rcases hd1 with ⟨a, ha⟩; exact ⟨C (ι qX) * a, by rw [ha]; ring⟩
      · rw [h2_eq]; rcases hd2 with ⟨b, hb⟩; exact ⟨C (ι qX) * b, by rw [hb]; ring⟩
    have hd_self : gPrim.map ι * d ∣ gPrim.map ι := hd_mul.trans hgP_assoc.symm.dvd
    rcases hd_self with ⟨w, hw⟩
    have hne : gPrim.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hι).mpr hgP_ne
    have hdw : d * w = 1 := mul_left_cancel₀ hne (by
      calc gPrim.map ι * (d * w) = gPrim.map ι * d * w := by ring
        _ = gPrim.map ι := hw.symm
        _ = gPrim.map ι * 1 := (mul_one _).symm)
    exact isUnit_iff_exists_inv.mpr ⟨w, hdw⟩
  -- Prove gPrim.derivative = 0 using exists_odd_irred_of_deriv_ne_zero + ker(D) PDE!
  have hgP_d : gPrim.derivative = 0 := by
    by_contra hgd
    have hgPK_d : (gPrim.map ι).derivative ≠ 0 := by
      rw [Polynomial.derivative_map]; exact (Polynomial.map_ne_zero_iff hι).mpr hgd
    obtain ⟨pK, rK, k, hpK_irr, hpK_d, hgK_fac, hpK_ndvd_r⟩ :=
      exists_odd_irred_of_deriv_ne_zero (gPrim.map ι).natDegree (gPrim.map ι) le_rfl hgPK_d
    obtain ⟨p, hp_prim, hp_ne, hp_deg, hp_assoc⟩ := exists_prim_associated_ratFunc pK hpK_irr.ne_zero
    have hp_irrK : Irreducible (p.map ι) := hp_assoc.irreducible_iff.mpr hpK_irr
    have hp_d : p.derivative ≠ 0 := by
      intro h0; apply hpK_d
      obtain ⟨u, hu⟩ := hp_assoc
      have hu_c : (u : Polynomial (RatFunc F)).derivative = 0 := by
        have hdu := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdu, Polynomial.derivative_C]
      rw [← hu, Polynomial.derivative_mul, Polynomial.derivative_map, h0, Polynomial.map_zero, hu_c]
      simp
    -- Extract exact max power of p dividing f2 (must be EVEN = 2 * k2)!
    have hex_max : ∀ (q : BiPoly F), q ≠ 0 → ∃ m r, q = p ^ m * r ∧ ¬ p ∣ r := by
      intro q hq0
      have hp_pos : 0 < p.natDegree := by rw [hp_deg]; exact natDegree_pos_of_irred hpK_irr
      have hfin : ∃ m : ℕ, ¬ p ^ (m + 1) ∣ q := by
        refine ⟨q.natDegree, fun hd => ?_⟩
        have hle := Polynomial.natDegree_le_of_dvd hd hq0
        rw [Polynomial.natDegree_pow] at hle; nlinarith
      let m := Nat.find hfin
      have hnot : ¬ p ^ (m + 1) ∣ q := Nat.find_spec hfin
      have hdvd : p ^ m ∣ q := by
        by_cases hm0 : m = 0
        · rw [hm0, pow_zero]; exact one_dvd _
        · have hlt := Nat.find_min hfin (show m - 1 < m by omega)
          push Not at hlt; rwa [show m - 1 + 1 = m by omega] at hlt
      rcases hdvd with ⟨r, hr⟩
      refine ⟨m, r, hr, fun ⟨s, hs⟩ => hnot ⟨s, ?_⟩⟩
      rw [hr, hs, pow_succ]; ring
    obtain ⟨e2, q2, hf2_p, hp_ndvd_q2⟩ := hex_max f2 hf2_ne
    have he2_ev : e2 % 2 = 0 := even_max_pow_of_deriv_eq_zero hp_prim hp_irrK hp_d hf2_ne hf2_d e2 q2 hf2_p hp_ndvd_q2
    obtain ⟨e1, q1, hf1_p, hp_ndvd_q1⟩ := hex_max f1 hf1_ne
    -- Show min(e1, e2) = 2*k + 1!
    have hp_dvd_gP : p ^ (2 * k + 1) ∣ gPrim := by
      refine (isPrimitive_pow_bi hp_prim (2 * k + 1)).dvd_of_fraction_map_dvd_fraction_map (K := RatFunc F) ?_
      rw [Polynomial.map_pow, hgK_fac]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp_assoc.dvd _) _
    have hp_ndvd_gP : ¬ p ^ (2 * k + 2) ∣ gPrim := by
      intro hd
      have hdK : pK ^ (2 * k + 2) ∣ pK ^ (2 * k + 1) * rK := by
        rw [← hgK_fac]
        exact (pow_dvd_pow_of_dvd hp_assoc.symm.dvd _).trans (by
          rcases hd with ⟨s, hs⟩; exact ⟨s.map ι, by rw [hs, Polynomial.map_mul, Polynomial.map_pow]⟩)
      have hpK_dvd_r : pK ∣ rK := by
        rcases hdK with ⟨s, hs⟩
        have h1 : pK ^ (2 * k + 1) * rK = pK ^ (2 * k + 1) * (pK * s) := by
          rw [hs, pow_succ]; ring
        exact ⟨s, mul_left_cancel₀ (pow_ne_zero _ hpK_irr.ne_zero) h1⟩
      exact hpK_ndvd_r hpK_dvd_r
    have hmin_ge : 2 * k + 1 ≤ e1 ∧ 2 * k + 1 ≤ e2 := by
      have hle_of : ∀ (q r : BiPoly F) (e : ℕ), q = p ^ e * r → ¬ p ∣ r → p ^ (2 * k + 1) ∣ q → 2 * k + 1 ≤ e := by
        intro q r e hqr hnd hd
        by_contra hlt
        have hle : e + 1 ≤ 2 * k + 1 := by omega
        have hd1 : p ^ (e + 1) ∣ p ^ e * r := (pow_dvd_pow p hle).trans (hqr ▸ hd)
        rcases hd1 with ⟨s, hs⟩
        have h1 : p ^ e * r = p ^ e * (p * s) := by rw [hs, pow_succ]; ring
        exact hnd ⟨s, mul_left_cancel₀ (pow_ne_zero _ hp_ne) h1⟩
      exact ⟨hle_of f1 q1 e1 hf1_p hp_ndvd_q1 (hp_dvd_gP.trans (by rw [hf1_fac]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)),
             hle_of f2 q2 e2 hf2_p hp_ndvd_q2 (hp_dvd_gP.trans (by rw [hf2_fac]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))⟩
    -- Since gPrim is associated to gcd(f1, f2) in K[Y], we cannot have BOTH 2*k+2 ≤ e1 and 2*k+2 ≤ e2!
    have he1_eq : e1 = 2 * k + 1 := by
      by_contra hne
      have h1 : 2 * k + 2 ≤ e1 := by omega
      have h2 : 2 * k + 2 ≤ e2 := by omega
      apply hp_ndvd_gP
      refine (isPrimitive_pow_bi hp_prim (2 * k + 2)).dvd_of_fraction_map_dvd_fraction_map (K := RatFunc F) ?_
      rw [Polynomial.map_pow]
      refine (EuclideanDomain.dvd_gcd ?_ ?_).trans hgP_assoc.symm.dvd
      · exact (pow_dvd_pow _ h1).trans (by
          dsimp [f1K]; rw [hf1_p, Polynomial.map_mul, Polynomial.map_pow]; exact dvd_mul_right _ _)
      · exact (pow_dvd_pow _ h2).trans (by
          dsimp [f2K]; rw [hf2_p, Polynomial.map_mul, Polynomial.map_pow]; exact dvd_mul_right _ _)
    -- Now e2 = 2 * (e2/2) ≥ 2*k + 2, so p^(2*k+2) ∣ dXBi f2 = f1.derivative, contradicting e1 = 2*k+1!
    have he2_ge : 2 * k + 1 ≤ e2 := hmin_ge.2
    have hpdvd_dXf2 : p ^ e2 ∣ B6401ContactKerD.dXBi f2 := by
      rw [hf2_p, B6401ContactKerD.dXBi_mul, show e2 = 2 * (e2 / 2) by omega, dXBi_pow_two_mul, zero_mul, zero_add]
      exact dvd_mul_right _ _
    have hpdvd_f1d : p ^ (2 * k + 1) ∣ f1.derivative :=
      (pow_dvd_pow p he2_ge).trans (hf1_d.symm ▸ hpdvd_dXf2)
    have hf1d_eq : f1.derivative = p ^ (2 * k) * p.derivative * q1 + p ^ (2 * k + 1) * q1.derivative := by
      rw [hf1_p, he1_eq, Polynomial.derivative_mul, Polynomial.derivative_pow]
      have hodd' : ((2 * k + 1 : ℕ) : Polynomial F) = 1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, CharTwo.two_eq_zero, zero_mul, zero_add]
      have hm_cast : ((2 * k + 1 : ℕ) : BiPoly F) = 1 := by rw [← map_natCast C, hodd', map_one]
      simp only [Polynomial.C_eq_natCast, hm_cast, one_mul, show 2 * k + 1 - 1 = 2 * k by omega]
    have hpdvd_term : p ^ (2 * k + 1) ∣ p ^ (2 * k) * p.derivative * q1 := by
      rcases hpdvd_f1d with ⟨s, hs⟩
      refine ⟨s + q1.derivative, ?_⟩
      have h := congrArg (· + p ^ (2 * k + 1) * q1.derivative) (hs.symm.trans hf1d_eq)
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h
      linear_combination -h
    have hp_dvd_pq1 : p ∣ p.derivative * q1 := by
      rcases hpdvd_term with ⟨s, hs⟩
      have h1 : p ^ (2 * k) * (p.derivative * q1) = p ^ (2 * k) * (p * s) := by
        rw [pow_succ] at hs; linear_combination hs
      exact ⟨s, mul_left_cancel₀ (pow_ne_zero _ hp_ne) h1⟩
    have hp_dvdK : p.map ι ∣ (p.derivative).map ι * q1.map ι := by
      rcases hp_dvd_pq1 with ⟨s, hs⟩; exact ⟨s.map ι, by rw [← Polynomial.map_mul, hs, Polynomial.map_mul]⟩
    rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irrK).dvd_or_dvd hp_dvdK with hdvd_d | hdvd_q
    · have hle := Polynomial.natDegree_le_of_dvd hdvd_d ((Polynomial.map_ne_zero_iff hι).mpr hp_d)
      rw [Polynomial.natDegree_map_eq_of_injective hι, Polynomial.natDegree_map_eq_of_injective hι] at hle
      have hlt := Polynomial.natDegree_derivative_lt (p := p) (fun h0 =>
        hp_d (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]))
      omega
    · exact hp_ndvd_q1 (hp_prim.dvd_of_fraction_map_dvd_fraction_map hdvd_q)
  have hg_d : (C qX * gPrim).derivative = 0 := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, hgP_d, zero_mul, mul_zero, add_zero]
  have hh2_d : h2.derivative = 0 := by
    have hd := congrArg Polynomial.derivative hf2_fac
    rw [hf2_d, Polynomial.derivative_mul, hg_d, zero_mul, zero_add] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left (mul_ne_zero (Polynomial.C_ne_zero.mpr hqX_ne) hgP_ne)
  -- Finally prove gPrim ∣ dXBi gPrim * h2 from f1.derivative = dXBi f2!
  have hdvd_dX : gPrim ∣ B6401ContactKerD.dXBi gPrim * h2 := by
    have heq : (C qX * gPrim) * h1.derivative =
        (C qX.derivative * gPrim + C qX * B6401ContactKerD.dXBi gPrim) * h2 +
          (C qX * gPrim) * B6401ContactKerD.dXBi h2 := by
      have hL : f1.derivative = (C qX * gPrim) * h1.derivative := by
        rw [hf1_fac, Polynomial.derivative_mul, hg_d, zero_mul, zero_add]
      have hR : B6401ContactKerD.dXBi f2 =
          (C qX.derivative * gPrim + C qX * B6401ContactKerD.dXBi gPrim) * h2 +
            (C qX * gPrim) * B6401ContactKerD.dXBi h2 := by
        rw [hf2_fac, B6401ContactKerD.dXBi_mul, B6401ContactKerD.dXBi_mul, dXBi_C]
      rw [← hL, ← hR, hf1_d]
    have hdvd_C : gPrim ∣ C qX * (B6401ContactKerD.dXBi gPrim * h2) := by
      refine ⟨C qX * h1.derivative + C qX * B6401ContactKerD.dXBi h2 + C qX.derivative * h2, ?_⟩
      have h0 : C qX * (B6401ContactKerD.dXBi gPrim * h2) +
          gPrim * (C qX * h1.derivative + C qX * B6401ContactKerD.dXBi h2 + C qX.derivative * h2) = 0 := by
        have hadd := congrArg (· + (C qX * gPrim) * h1.derivative) heq
        rw [CharTwo.add_self_eq_zero] at hadd
        have h2z : ∀ a : BiPoly F, a + a = 0 := CharTwo.add_self_eq_zero
        linear_combination -hadd
      have hfin := congrArg (· + gPrim * (C qX * h1.derivative + C qX * B6401ContactKerD.dXBi h2 + C qX.derivative * h2)) h0
      rw [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hfin
      exact hfin
    refine hgP_prim.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc F) ?_
    rcases hdvd_C with ⟨w, hw⟩
    have hqι : ι qX ≠ 0 := fun h => hqX_ne (hι (h.trans (map_zero ι).symm))
    refine ⟨C (ι qX)⁻¹ * w.map ι, ?_⟩
    have hm := congrArg (Polynomial.map ι) hw
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C] at hm
    have hm' := congrArg (C (ι qX)⁻¹ * ·) hm
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hqι, map_one, one_mul] at hm'
    change (B6401ContactKerD.dXBi gPrim * h2).map ι = gPrim.map ι * (C (ι qX)⁻¹ * w.map ι)
    rw [Polynomial.map_mul, hm', Polynomial.map_mul]; ring
  exact ⟨qX, gPrim, h1, h2, hqX_ne, hgP_prim, hgP_ne, hh1_ne, hh2_ne,
    hf1_fac, hf2_fac, hrel, hgP_d, hg_d, hh2_d, Polynomial.natDegree_C_mul hqX_ne,
    natDegree_even_of_deriv_eq_zero hgP_d, hdvd_dX⟩

end KerD2UFD
end B6407SmallAlg
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407SmallAlgPart3

-- merged module Binary6407SmallAlg
section Merged_Binary6407SmallAlg

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

/-!
# Tables 1, 2, 3, and 3-2B: Contiguous Certificate Coverage, Char-2 Resultant & UFD Algebra

Provides:
1. `decide`-verified contiguous coverage theorems (`exists_t1Cert`, `exists_t2Cert`, `exists_t3Cert`)
   over `B6407CertsT1`, `B6407CertsT2`, and `B6407CertsT3` (`O(n)` synchronized cover check for T3!).
2. Multiplicativity of `wdegBi` (`wdegBi_mul`) and exact 2D multiplicity `biMult` (`biMult_mul`,
   `biMult_even_of_in_F_X2_Y2`).
3. Resultant shift/cancellation identity (`resultant_add_mul_right_deg`) and char-2 `ker(D)`
   resultant divisibility theorems:
   - `kerD1_resY_ord` (Table 1 `v_ker` + `v_pln`),
   - `kerD2_resY_f0_g_ord` (Table 3 general `v_ker` + `v_pln` and 2B `q, g_1`),
   - `kerD2_resY_f0_g_2A_ord` (Table 3 Subcase 2A `g = q(X) * g_e(X^2, Y^2)`).
4. Char-2 `ker(D)` UFD decomposition for `deg_R = 2` (`kerD2_gcd_decomp` and `kerD2_2A_2B_dichotomy`).
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407SmallAlg

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial  B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6401KerD2 B6407IntFarkas B6407IntSmallCerts
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
section KerD2UFD
variable {F : Type*} [Field F] [CharP F 2]

/-- Helper: if `gPrim ∣ dXBi gPrim` in `BiPoly F` (`gPrim ≠ 0`), then `dXBi gPrim = 0`! -/
lemma dXBi_eq_zero_of_dvd_dXBi {gPrim : BiPoly F} (hg : gPrim ≠ 0)
    (hdvd : gPrim ∣ B6401ContactKerD.dXBi gPrim) : B6401ContactKerD.dXBi gPrim = 0 := by
  classical
  rcases hdvd with ⟨c, hc⟩
  by_cases hc0 : c = 0
  · rw [hc, hc0, mul_zero]
  · exfalso
    have hc_deg : c.natDegree = 0 := by
      have h1 := natDegree_contact_dXBi_le gPrim
      rw [hc, Polynomial.natDegree_mul hg hc0] at h1; omega
    have hcC : c = C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hc_deg
    have hc0_ne : c.coeff 0 ≠ 0 := fun h => hc0 (by rw [hcC, h, map_zero])
    -- Pick j0 ∈ gPrim.support maximizing (gPrim.coeff j).natDegree!
    have hsupp : gPrim.support.Nonempty := Polynomial.support_nonempty.mpr hg
    obtain ⟨j0, hj0_mem, hj0_max⟩ := Finset.exists_max_image gPrim.support (fun j => (gPrim.coeff j).natDegree) hsupp
    have hj0_ne : gPrim.coeff j0 ≠ 0 := Polynomial.mem_support_iff.mp hj0_mem
    have hcoeff := congrArg (fun p : BiPoly F => p.coeff j0) hc
    rw [B6401ContactKerD.coeff_dXBi, hcC, Polynomial.coeff_mul_C] at hcoeff
    have hderiv_ne : (gPrim.coeff j0).derivative ≠ 0 := by
      rw [hcoeff]; exact mul_ne_zero hj0_ne hc0_ne
    have hlt := Polynomial.natDegree_derivative_lt (p := gPrim.coeff j0) (fun h0 =>
      hderiv_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]))
    rw [hcoeff, Polynomial.natDegree_mul hj0_ne hc0_ne] at hlt
    omega

/-- **Table 3 Subcase `2A` / `2B` Dichotomy (`kerD2_2A_2B_dichotomy`):**
1. For `h2.natDegree = 0` (`(8, 8, 10, 11)`): ALWAYS Subcase `2A` (`gPrim ∈ F[X^2, Y^2]`)!
2. For `gPrim.natDegree = 6, h2.natDegree = 2` (`(8, 6, 10, 11)`):
   EITHER Subcase `2A` (`gPrim ∈ F[X^2, Y^2]`)
   OR Subcase `2B` (`∃ uX q g1`, `h2 = C uX * q`, `gPrim = q * g1`, `q, g1 ∈ F[X, Y^2]`,
   `q.natDegree = 2`, `g1.natDegree = 4`, `IsRelPrime (h1.map ι) (q.map ι)`)! -/
theorem kerD2_2A_2B_dichotomy {gPrim h1 h2 : BiPoly F}
    (hgP_prim : gPrim.IsPrimitive) (hgP_ne : gPrim ≠ 0) (hh1_ne : h1 ≠ 0) (hh2_ne : h2 ≠ 0)
    (hgP_d : gPrim.derivative = 0) (hh2_d : h2.derivative = 0)
    (hrel : IsRelPrime (h1.map (algebraMap (Polynomial F) (RatFunc F)))
                       (h2.map (algebraMap (Polynomial F) (RatFunc F))))
    (hdvd_dX : gPrim ∣ B6401ContactKerD.dXBi gPrim * h2) :
    (h2.natDegree = 0 → ∀ j i, (gPrim.coeff j).coeff i ≠ 0 → i % 2 = 0 ∧ j % 2 = 0) ∧
    (gPrim.natDegree = 6 → h2.natDegree = 2 →
      (∀ j i, (gPrim.coeff j).coeff i ≠ 0 → i % 2 = 0 ∧ j % 2 = 0) ∨
      ∃ (uX : Polynomial F) (q g1 : BiPoly F),
        uX ≠ 0 ∧ q.IsPrimitive ∧ q ≠ 0 ∧ g1 ≠ 0 ∧
        q.natDegree = 2 ∧ g1.natDegree = 4 ∧
        q.derivative = 0 ∧ g1.derivative = 0 ∧
        h2 = C uX * q ∧ gPrim = q * g1 ∧
        IsRelPrime (h1.map (algebraMap (Polynomial F) (RatFunc F)))
                   (q.map (algebraMap (Polynomial F) (RatFunc F)))) := by
  classical
  let ι : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hι : Function.Injective ι := IsFractionRing.injective (Polynomial F) (RatFunc F)
  have h2A_of_dX0 : B6401ContactKerD.dXBi gPrim = 0 →
      ∀ j i, (gPrim.coeff j).coeff i ≠ 0 → i % 2 = 0 ∧ j % 2 = 0 := by
    intro hdX0 j i hnz
    constructor
    · by_contra hne
      exact hnz ((dXBi_eq_zero_iff_even_X gPrim).mp hdX0 j i (by omega))
    · by_contra hne
      have hj0 := (deriv_eq_zero_iff_even_coeffs gPrim).mp hgP_d j (by omega)
      rw [hj0, Polynomial.coeff_zero] at hnz; exact hnz rfl
  constructor
  · intro hh2_0
    have hh2C : h2 = C (h2.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hh2_0
    have hc0_ne : h2.coeff 0 ≠ 0 := fun h => hh2_ne (by rw [hh2C, h, map_zero])
    have hdvd_self : gPrim ∣ B6401ContactKerD.dXBi gPrim := by
      refine hgP_prim.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc F) ?_
      rcases hdvd_dX with ⟨w, hw⟩
      have hcι : ι (h2.coeff 0) ≠ 0 := fun h => hc0_ne (hι (h.trans (map_zero ι).symm))
      refine ⟨C (ι (h2.coeff 0))⁻¹ * w.map ι, ?_⟩
      have hm := congrArg (Polynomial.map ι) hw
      rw [Polynomial.map_mul, Polynomial.map_mul, hh2C, Polynomial.map_C] at hm
      have hm' := congrArg (· * C (ι (h2.coeff 0))⁻¹) hm
      simp only [mul_assoc, ← map_mul, mul_inv_cancel₀ hcι, map_one, mul_one] at hm'
      change (B6401ContactKerD.dXBi gPrim).map ι = gPrim.map ι * (C (ι (h2.coeff 0))⁻¹ * w.map ι)
      rw [hm']; ring
    exact h2A_of_dX0 (dXBi_eq_zero_of_dvd_dXBi hgP_ne hdvd_self)
  · intro hdg6 hh2_2
    let qK : Polynomial (RatFunc F) := EuclideanDomain.gcd (gPrim.map ι) (h2.map ι)
    have hqK_ne : qK ≠ 0 := fun h0 => ((Polynomial.map_ne_zero_iff hι).mpr hgP_ne) (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    obtain ⟨q, hq_prim, hq_ne, hq_deg, hq_assoc⟩ := exists_prim_associated_ratFunc qK hqK_ne
    have hq_dvd_gP : q ∣ gPrim :=
      hq_prim.dvd_of_fraction_map_dvd_fraction_map (hq_assoc.dvd.trans (EuclideanDomain.gcd_dvd_left _ _))
    have hq_dvd_h2 : q ∣ h2 :=
      hq_prim.dvd_of_fraction_map_dvd_fraction_map (hq_assoc.dvd.trans (EuclideanDomain.gcd_dvd_right _ _))
    -- Prove q.derivative = 0 (since both gPrim.derivative = 0 and h2.derivative = 0, every irreducible
    -- with p.derivative ≠ 0 has even multiplicity in BOTH gPrim and h2, hence in q = gcd!)
    have hq_d : q.derivative = 0 := by
      by_contra hqd
      have hqK_d : (q.map ι).derivative ≠ 0 := by
        rw [Polynomial.derivative_map]; exact (Polynomial.map_ne_zero_iff hι).mpr hqd
      obtain ⟨pK, rK, k, hpK_irr, hpK_d, hqK_fac, hpK_ndvd_r⟩ :=
        exists_odd_irred_of_deriv_ne_zero (q.map ι).natDegree (q.map ι) le_rfl hqK_d
      obtain ⟨p, hp_prim, hp_ne, hp_deg, hp_assoc⟩ := exists_prim_associated_ratFunc pK hpK_irr.ne_zero
      have hp_irrK : Irreducible (p.map ι) := hp_assoc.irreducible_iff.mpr hpK_irr
      have hp_d : p.derivative ≠ 0 := by
        intro h0; apply hpK_d
        obtain ⟨u, hu⟩ := hp_assoc
        have hu_c : (u : Polynomial (RatFunc F)).derivative = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit), Polynomial.derivative_C]
        rw [← hu, Polynomial.derivative_mul, Polynomial.derivative_map, h0, Polynomial.map_zero, hu_c]; simp
      have hex_max : ∀ (f : BiPoly F), f ≠ 0 → ∃ m r, f = p ^ m * r ∧ ¬ p ∣ r := by
        intro f hf0
        have hp_pos : 0 < p.natDegree := by rw [hp_deg]; exact natDegree_pos_of_irred hpK_irr
        have hfin : ∃ m : ℕ, ¬ p ^ (m + 1) ∣ f := ⟨f.natDegree, fun hd => by
          have hle := Polynomial.natDegree_le_of_dvd hd hf0; rw [Polynomial.natDegree_pow] at hle; nlinarith⟩
        let m := Nat.find hfin
        have hnot : ¬ p ^ (m + 1) ∣ f := Nat.find_spec hfin
        have hdvd : p ^ m ∣ f := by
          by_cases hm0 : m = 0
          · rw [hm0, pow_zero]; exact one_dvd _
          · have hlt := Nat.find_min hfin (show m - 1 < m by omega)
            push Not at hlt; rwa [show m - 1 + 1 = m by omega] at hlt
        rcases hdvd with ⟨r, hr⟩
        exact ⟨m, r, hr, fun ⟨s, hs⟩ => hnot ⟨s, by rw [hr, hs, pow_succ]; ring⟩⟩
      obtain ⟨e1, r1, hgP_p, hp_ndvd1⟩ := hex_max gPrim hgP_ne
      obtain ⟨e2, r2, hh2_p, hp_ndvd2⟩ := hex_max h2 hh2_ne
      have he1_ev := even_max_pow_of_deriv_eq_zero hp_prim hp_irrK hp_d hgP_ne hgP_d e1 r1 hgP_p hp_ndvd1
      have he2_ev := even_max_pow_of_deriv_eq_zero hp_prim hp_irrK hp_d hh2_ne hh2_d e2 r2 hh2_p hp_ndvd2
      have hp_dvd_q : p ^ (2 * k + 1) ∣ q :=
        (isPrimitive_pow_bi hp_prim (2 * k + 1)).dvd_of_fraction_map_dvd_fraction_map (K := RatFunc F) (by
          rw [Polynomial.map_pow, hqK_fac]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp_assoc.dvd _) _)
      have hge1 : 2 * k + 1 ≤ e1 := by
        by_contra hlt
        have hd1 : p ^ (e1 + 1) ∣ p ^ e1 * r1 := (pow_dvd_pow p (by omega)).trans (hgP_p ▸ hp_dvd_q.trans hq_dvd_gP)
        rcases hd1 with ⟨s, hs⟩
        exact hp_ndvd1 ⟨s, mul_left_cancel₀ (pow_ne_zero _ hp_ne) (by rw [hs, pow_succ]; ring)⟩
      have hge2 : 2 * k + 1 ≤ e2 := by
        by_contra hlt
        have hd2 : p ^ (e2 + 1) ∣ p ^ e2 * r2 := (pow_dvd_pow p (by omega)).trans (hh2_p ▸ hp_dvd_q.trans hq_dvd_h2)
        rcases hd2 with ⟨s, hs⟩
        exact hp_ndvd2 ⟨s, mul_left_cancel₀ (pow_ne_zero _ hp_ne) (by rw [hs, pow_succ]; ring)⟩
      have hge1' : 2 * k + 2 ≤ e1 := by omega
      have hge2' : 2 * k + 2 ≤ e2 := by omega
      have hdK : pK ^ (2 * k + 2) ∣ pK ^ (2 * k + 1) * rK := by
        rw [← hqK_fac]
        refine (pow_dvd_pow_of_dvd hp_assoc.symm.dvd _).trans ((EuclideanDomain.dvd_gcd ?_ ?_).trans hq_assoc.symm.dvd)
        · exact (pow_dvd_pow _ hge1').trans (by rw [hgP_p, Polynomial.map_mul, Polynomial.map_pow]; exact dvd_mul_right _ _)
        · exact (pow_dvd_pow _ hge2').trans (by rw [hh2_p, Polynomial.map_mul, Polynomial.map_pow]; exact dvd_mul_right _ _)
      rcases hdK with ⟨s, hs⟩
      exact hpK_ndvd_r ⟨s, mul_left_cancel₀ (pow_ne_zero _ hpK_irr.ne_zero) (by rw [hs, pow_succ]; ring)⟩
    have hq_ev : q.natDegree % 2 = 0 := natDegree_even_of_deriv_eq_zero hq_d
    have hq_le2 : q.natDegree ≤ 2 := (Polynomial.natDegree_le_of_dvd hq_dvd_h2 hh2_ne).trans (le_of_eq hh2_2)
    rcases (show q.natDegree = 0 ∨ q.natDegree = 2 by omega) with hq0 | hq2
    · -- Subcase 2A: gcd_K(gPrim, h2) is a unit => IsRelPrime (gPrim.map ι) (h2.map ι) => gPrim ∣ dXBi gPrim => dXBi gPrim = 0!
      left
      have hqU : IsUnit qK := Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hqK_ne, ← hq_deg, hq0]; rfl)
      have hcop : IsCoprime (gPrim.map ι) (h2.map ι) := by
        obtain ⟨u, hu⟩ := hqU
        refine ⟨EuclideanDomain.gcdA (gPrim.map ι) (h2.map ι) * ↑u⁻¹,
                EuclideanDomain.gcdB (gPrim.map ι) (h2.map ι) * ↑u⁻¹, ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab (gPrim.map ι) (h2.map ι)
        change qK = _ at hbez; rw [← hu] at hbez
        calc EuclideanDomain.gcdA (gPrim.map ι) (h2.map ι) * ↑u⁻¹ * gPrim.map ι +
              EuclideanDomain.gcdB (gPrim.map ι) (h2.map ι) * ↑u⁻¹ * h2.map ι
            = (gPrim.map ι * EuclideanDomain.gcdA (gPrim.map ι) (h2.map ι) +
                h2.map ι * EuclideanDomain.gcdB (gPrim.map ι) (h2.map ι)) * ↑u⁻¹ := by ring
          _ = ↑u * ↑u⁻¹ := by rw [← hbez]
          _ = 1 := Units.mul_inv u
      have hdvdK : gPrim.map ι ∣ (B6401ContactKerD.dXBi gPrim).map ι := by
        refine hcop.dvd_of_dvd_mul_right ?_
        rcases hdvd_dX with ⟨w, hw⟩
        exact ⟨w.map ι, by rw [← Polynomial.map_mul, hw, Polynomial.map_mul]⟩
      exact h2A_of_dX0 (dXBi_eq_zero_of_dvd_dXBi hgP_ne (hgP_prim.dvd_of_fraction_map_dvd_fraction_map hdvdK))
    · -- Subcase 2B: deg_Y q = 2 => h2 = C uX * q, gPrim = q * g1!
      right
      rcases hq_dvd_gP with ⟨g1, hg1_eq⟩
      rcases hq_dvd_h2 with ⟨uPoly, hu_eq⟩
      have hg1_ne : g1 ≠ 0 := fun h0 => hgP_ne (by rw [hg1_eq, h0, mul_zero])
      have hu_ne : uPoly ≠ 0 := fun h0 => hh2_ne (by rw [hu_eq, h0, mul_zero])
      have hg1_deg : g1.natDegree = 4 := by
        have h := congrArg Polynomial.natDegree hg1_eq
        rw [hdg6, Polynomial.natDegree_mul hq_ne hg1_ne, hq2] at h; omega
      have hu_deg : uPoly.natDegree = 0 := by
        have h := congrArg Polynomial.natDegree hu_eq
        rw [hh2_2, Polynomial.natDegree_mul hq_ne hu_ne, hq2] at h; omega
      have huC : uPoly = C (uPoly.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
      have huX_ne : uPoly.coeff 0 ≠ 0 := fun h => hu_ne (by rw [huC, h, map_zero])
      have hg1_d : g1.derivative = 0 := by
        have hd := congrArg Polynomial.derivative hg1_eq
        rw [hgP_d, Polynomial.derivative_mul, hq_d, zero_mul, zero_add] at hd
        exact (mul_eq_zero.mp hd.symm).resolve_left hq_ne
      have hrel_q : IsRelPrime (h1.map ι) (q.map ι) := by
        intro d hd1 hdq
        exact hrel hd1 (hdq.trans (by rw [hu_eq, Polynomial.map_mul]; exact dvd_mul_right _ _))
      exact ⟨uPoly.coeff 0, q, g1, huX_ne, hq_prim, hq_ne, hg1_ne, hq2, hg1_deg, hq_d, hg1_d,
        by conv_lhs => rw [hu_eq, huC, mul_comm], hg1_eq, hrel_q⟩

end KerD2UFD


end B6407SmallAlg
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407SmallAlg

-- merged module Binary6407QuotBridgePart0
section Merged_Binary6407QuotBridgePart0

set_option Elab.async false
set_option maxHeartbeats 1600000

/-!
# Quotient-Surplus Bridge, `W < W_F` Handling, and Unified Cap Dispatch (`B6407QuotBridge`)

Connects ANY strict quotient-interpolation surplus
`(δNum / δDen) < B6407SharpQuotient.vquotLbQ d m s (W_F / wY) - (∑ i, rankDiffQ d m s (k i)) / N`
(including the case `W = 2 * A * m - 1 < W_F` which occurs at `m = 8` for high `W_F`)
directly to:
1. `exists_quotient_contact_interpolant_wtd_any`: weighted denominator-free quotient interpolation
   for ALL `W_F : ℕ` (both `W_F ≤ W` and `W < W_F`).
2. `choose_DZ'_surplus`: optimal `D_Z'` achieving both the exact integer surplus inequality and
   `checkCapWitness_sound`'s `hDZ'_le` upper bound.
3. `card_le_of_quotient_surplus`: unified cap bound `(S.card : ℚ) ≤ w.c1Bkt * D_ZF + w.c0Bkt`
   for both `useP64 = false` (`d ∈ {1, 2}`) and `useP64 = true` (`d = 1, q₀ ∈ {1, 2}`).
4. `card_le_of_degZ_zero_surplus`: exact scalar root-count corollary (`dy = D_ZF = D_Z' = 0`)
   for `ScalarListBound`.
5. `t4a_hi1_no_p64` / `t4b1_hi1_no_p64` / `t4b2_hi1_no_p64`: kernel-`decide` proofs that no
   Table 4 bucket with `hiGNum = hiGDen` sets `useP64 = true`.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407QuotBridge
set_option maxRecDepth 6000

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial  B6401ContactKerD B6401QuotInterp B6407FarkasVerifier
open B6407HybridP64 B6407IntFarkas B6401ResLineOrd
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

/-! ### Part 1: Exact `W < W_F` Dimension Bounds (`varsKerDExact_zero_W`, `vquotLbQ_le_exact_any`) -/

/-- For `wY ≥ 2`, the space `K_0(s)` contains only constants (`(0, 0, 0, 0)`), so `varsKerDExact wY 0 s = 1`. -/
theorem varsKerDExact_zero_W (wY s : ℕ) (hwY : 2 ≤ wY) : varsKerDExact wY 0 s = 1 := by
  unfold varsKerDExact
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro r hr hne
      have hr1 : r = 1 := by have := Finset.mem_range.mp hr; omega
      subst hr1; simp only [zero_mul, one_mul, zero_add]
      split_ifs with h1 h2
      · omega
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro k hk hne
    apply Finset.sum_eq_zero; intro r _
    have hpos : 0 < k * (wY - 1) + r * wY := by
      have : 0 < k * (wY - 1) := Nat.mul_pos (Nat.pos_of_ne_zero hne) (by omega)
      omega
    dsimp only
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos s)) h

/-- `varsKerDUpperQ wY W_q s ≥ 1` for EVERY `W_q : ℚ` (even negative `W_q`!), because the
`(k = 0, r = 0)` summand is `≥ 1` and every other summand is `≥ 0`. -/
theorem one_le_varsKerDUpperQ (wY : ℕ) (W_q : ℚ) (s : ℕ) (hwY : 0 < wY) :
    (1 : ℚ) ≤ varsKerDUpperQ wY W_q s := by
  have hwQ : (0 : ℚ) < (wY : ℚ) := by exact_mod_cast hwY
  have hterm_nn : ∀ k r : ℕ, (0 : ℚ) ≤
      if k + r ≤ s then
        let u := W_q - ((k * (wY - 1) + r * wY : ℕ) : ℚ)
        let u1 := max 0 (u + (wY : ℚ))
        let u0 := max 0 u
        u1 * u1 / (8 * (wY : ℚ)) + u0 / (2 * (wY : ℚ)) + 1
      else 0 := by
    intro k r
    split_ifs
    · have h1 : (0 : ℚ) ≤ max 0 (W_q - ((k * (wY - 1) + r * wY : ℕ) : ℚ) + (wY : ℚ)) := le_max_left _ _
      have h0 : (0 : ℚ) ≤ max 0 (W_q - ((k * (wY - 1) + r * wY : ℕ) : ℚ)) := le_max_left _ _
      positivity
    · exact le_rfl
  unfold varsKerDUpperQ
  have h0_mem : (0 : ℕ) ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.succ_pos s)
  have hr0_mem : (0 : ℕ) ∈ Finset.range 2 := Finset.mem_range.mpr (by omega)
  have h0_ge : (1 : ℚ) ≤ ∑ r ∈ Finset.range 2,
      if 0 + r ≤ s then
        let u := W_q - ((0 * (wY - 1) + r * wY : ℕ) : ℚ)
        let u1 := max 0 (u + (wY : ℚ))
        let u0 := max 0 u
        u1 * u1 / (8 * (wY : ℚ)) + u0 / (2 * (wY : ℚ)) + 1
      else 0 := by
    calc (1 : ℚ)
        ≤ (if 0 + 0 ≤ s then
            let u := W_q - ((0 * (wY - 1) + 0 * wY : ℕ) : ℚ)
            let u1 := max 0 (u + (wY : ℚ))
            let u0 := max 0 u
            u1 * u1 / (8 * (wY : ℚ)) + u0 / (2 * (wY : ℚ)) + 1
          else 0) := by
          simp only [Nat.add_zero, Nat.zero_le, ↓reduceIte]
          have h1 : (0 : ℚ) ≤ max 0 (W_q - ((0 * (wY - 1) + 0 * wY : ℕ) : ℚ) + (wY : ℚ)) := le_max_left _ _
          have h0 : (0 : ℚ) ≤ max 0 (W_q - ((0 * (wY - 1) + 0 * wY : ℕ) : ℚ)) := le_max_left _ _
          have hsq : (0 : ℚ) ≤ max 0 (W_q - ((0 * (wY - 1) + 0 * wY : ℕ) : ℚ) + (wY : ℚ)) *
              max 0 (W_q - ((0 * (wY - 1) + 0 * wY : ℕ) : ℚ) + (wY : ℚ)) / (8 * (wY : ℚ)) := by positivity
          have hlin : (0 : ℚ) ≤ max 0 (W_q - ((0 * (wY - 1) + 0 * wY : ℕ) : ℚ)) / (2 * (wY : ℚ)) := by positivity
          linarith
      _ ≤ _ := Finset.single_le_sum (fun r _ => hterm_nn 0 r) hr0_mem
  exact h0_ge.trans (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun r _ => hterm_nn k r) h0_mem)

/-- Monotonicity of `varsKerDExact` in `W`. -/
theorem varsKerDExact_mono_W (wY s : ℕ) (hwY : 0 < wY) {W1 W2 : ℕ} (h : W1 ≤ W2) :
    varsKerDExact wY W1 s ≤ varsKerDExact wY W2 s := by
  rw [← card_kerDIdxFinset wY W1 s hwY, ← card_kerDIdxFinset wY W2 s hwY]
  apply Finset.card_le_card
  intro ⟨k, r, b, a⟩ he
  have hm := (mem_kerDIdxFinset_iff wY W1 s hwY k r b a).mp he
  exact (mem_kerDIdxFinset_iff wY W2 s hwY k r b a).mpr ⟨hm.1, hm.2.1, hm.2.2.trans h⟩

/-- Unconditional `vquotLbQ_le_exact_any` — removes the `W_F ≤ 2 * A * m - 1` restriction! -/
theorem vquotLbQ_le_exact_any (d m s W_F : ℕ) (hm : 0 < m)
    {c : ℚ} (hc : c * (wY : ℚ) ≤ (W_F : ℚ)) :
    B6407SharpQuotient.vquotLbQ d m s c ≤
      ((varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d) : ℕ) : ℚ) /
        ((N : ℚ) * (m : ℚ) * (m : ℚ)) := by
  by_cases hW : W_F ≤ 2 * A * m - 1
  · exact B6407SharpQuotient.vquotLbQ_le_exact d m s W_F hm hW hc
  · have hsub0 : 2 * A * m - 1 - W_F = 0 := by omega
    rw [hsub0, varsKerDExact_zero_W wY (s - d) (by norm_num [wY])]
    have hNm2 : (0 : ℚ) < (N : ℚ) * (m : ℚ) * (m : ℚ) := by
      have hN : (0 : ℚ) < (N : ℚ) := by norm_num [N]
      have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
      positivity
    have h1_le : (1 : ℚ) ≤ varsKerDUpperQ wY (((2 * A * m - 1 : ℕ) : ℚ) - c * (wY : ℚ)) (s - d) :=
      one_le_varsKerDUpperQ wY _ (s - d) (by norm_num [wY])
    have hv_ge1 : 1 ≤ varsKerDExact wY (2 * A * m - 1) s := by
      have := varsKerDExact_mono_W wY s (by norm_num [wY]) (Nat.zero_le (2 * A * m - 1))
      rwa [varsKerDExact_zero_W wY s (by norm_num [wY])] at this
    unfold B6407SharpQuotient.vquotLbQ
    split_ifs
    · apply div_le_div_of_nonneg_right _ hNm2.le
      rw [Nat.cast_sub hv_ge1,Nat.cast_one]
      unfold B6407SharpQuotient.upperSafe
      linarith only [le_max_left (1:ℚ)
        (B6407SharpQuotient.upper wY (2*A*m-1) (s-d) (((2*A*m-1:ℕ):ℚ)-c*wY))]
    · unfold B6407FarkasVerifier.vquotLbQ
      apply div_le_div_of_nonneg_right _ hNm2.le
      rw [Nat.cast_sub hv_ge1,Nat.cast_one]
      linarith only [h1_le]

/-- Since `(0, 0, 0, 0) ∈ kerDIdxFinset wY W s` contributes `0` to `yWeightSum` and every other
basis element has `2 * b + r ≤ W / wY`, we get `yWeightSum wY W s ≤ (varsKerDExact wY W s - 1) * (W / wY)`! -/
theorem yWeightSum_le_pred_mul (wY W s : ℕ) (hwY : 0 < wY) :
    yWeightSum wY W s ≤ (varsKerDExact wY W s - 1) * (W / wY) := by
  unfold yWeightSum
  have h0_mem : (0, 0, 0, 0) ∈ kerDIdxFinset wY W s :=
    (mem_kerDIdxFinset_iff wY W s hwY 0 0 0 0).mpr ⟨by omega, by omega, by simp⟩
  rw [← Finset.add_sum_erase _ _ h0_mem]
  simp only [Nat.mul_zero, Nat.add_zero, zero_add]
  calc ∑ e ∈ (kerDIdxFinset wY W s).erase (0, 0, 0, 0), (2 * e.2.2.1 + e.2.1)
      ≤ ∑ _e ∈ (kerDIdxFinset wY W s).erase (0, 0, 0, 0), (W / wY) := by
        apply Finset.sum_le_sum; intro ⟨k, r, b, a⟩ he
        have hm := (mem_kerDIdxFinset_iff wY W s hwY k r b a).mp (Finset.mem_of_mem_erase he)
        have hmul : (2 * b + r) * wY ≤ W := by nlinarith [hm.2.2]
        exact (Nat.le_div_iff_mul_le hwY).mpr hmul
    _ = ((kerDIdxFinset wY W s).erase (0, 0, 0, 0)).card * (W / wY) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = (varsKerDExact wY W s - 1) * (W / wY) := by
        rw [Finset.card_erase_of_mem h0_mem, card_kerDIdxFinset wY W s hwY]

/-! ### Part 2: `W < W_F` Weighted Quotient Interpolation & Unified `exists_quotient_contact_interpolant_wtd_any` -/

/-- Weighted denominator-free 4-variable quotient interpolation in the `W < W_F` regime:
since `wdeg wY G ≤ W < W_F = wdeg wY F`, `F ∤ G` is automatic from `wdeg_mul` with NO quotient
complement `I0` needed (using all `varsKerDExact wY W s` variables)! -/
theorem exists_quotient_contact_interpolant_wtd_lt {F ι : Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
    (x : ι ↪ F) (y : ι → Polynomial F) {dy wY W_F d D_ZF m s W D_Z' : ℕ}
    (hwY : 2 ≤ wY) (hd : d ≤ s) (hW : W < W_F) (hDZ : D_ZF ≤ D_Z')
    (hD_ge : dy * (W / wY) ≤ D_Z')
    (hy : ∀ i, (y i).natDegree ≤ dy)
    (f_coord : KerDIdx wY W_F d → Polynomial F)
    (hf_wYZ : wYZ dy (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) ≤ D_ZF)
    (hFne : (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) ≠ 0)
    (hFwdeg : wdeg wY (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) = W_F)
    (k : ι → ℕ)
    (hk_exact : ∀ i,
      let Fi := ∑ e : KerDIdx wY W_F d, locC (f_coord e) * kerDLocalPoly (C (x i)) (y i) e.1
      k i ≤ m ∧ (k i < m → twOrdGE Fi (k i) ∧ ∃ p q, p + q = k i ∧ twCoeff Fi p q ≠ 0))
    (hsurplus :
      Fintype.card ι * rankKerD m s * (D_Z' + 1) +
        dy * (varsKerDExact wY W s - varsKerDExact wY (W - W_F) (s - d)) * (W / wY) <
      (varsKerDExact wY W s - varsKerDExact wY (W - W_F) (s - d)) * (D_Z' + 1) +
      (∑ i : ι, rankKerD (m - k i) (s - d)) * (D_Z' - D_ZF + 1)) :
    ∃ G : ContactPoly (Polynomial F),
      G ≠ 0 ∧ contactDeriv G = 0 ∧ G.natDegree ≤ s ∧ wdeg wY G ≤ W ∧
      wYZ dy G ≤ D_Z' ∧
      (∀ k' j' i', (((G.coeff k').coeff j').coeff i').natDegree ≤ D_Z') ∧
      (¬ ∃ Q' : ContactPoly (RatFunc F),
        G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
        (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1).map
          (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) * Q') ∧
      (∀ (A : ℕ), W < 2 * A * m → ∀ (z : F) (P : Polynomial F),
        P.natDegree ≤ wY →
        ∀ (Az : Finset ι), A ≤ Az.card →
        (∀ i ∈ Az, P.eval (x i) = (y i).eval z) →
        evalContact (evalZContact (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) z) P = 0 →
        evalContact (evalZContact G z) P = 0) ∧
      (∃ (g_coord : KerDIdx wY W s → Polynomial F)
         (v_coord : ∀ i : ι, LocalBasisIdx (m - k i) (s - d) → Polynomial F),
        G = ∑ e : KerDIdx wY W s, cC (g_coord e) * kerDBasisPoly e.1 ∧
        ∀ i : ι, twOrdGE
          ((∑ e : KerDIdx wY W s, locC (g_coord e) * kerDLocalPoly (C (x i)) (y i) e.1) -
            (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) *
            (∑ b : LocalBasisIdx (m - k i) (s - d), locC (v_coord i b) * localBasisElem b.1)) m) := by
  classical
  have hwY1 : 1 ≤ wY := by omega
  have hwYpos : 0 < wY := by omega
  let Fpoly : ContactPoly (Polynomial F) := ∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1
  let alg : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  let liftC : ContactPoly (Polynomial F) →+* ContactPoly (RatFunc F) :=
    Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom alg))
  let cap (e : KerDIdx wY W s) : ℕ := D_Z' + 1 - dy * (2 * e.1.2.2.1 + e.1.2.1)
  have hbr_le : ∀ e : KerDIdx wY W s, dy * (2 * e.1.2.2.1 + e.1.2.1) ≤ dy * (W / wY) := by
    intro ⟨⟨k', r, b, a⟩, he⟩
    have hmem := (mem_kerDIdxFinset_iff wY W s hwYpos k' r b a).mp he
    have h1 : (2 * b + r) * wY ≤ W := by nlinarith [hmem.2.2]
    exact Nat.mul_le_mul_left dy ((Nat.le_div_iff_mul_le hwYpos).mpr h1)
  let I_G := Σ e : KerDIdx wY W s, Fin (cap e)
  let I_V := (Σ i : ι, LocalBasisIdx (m - k i) (s - d)) × Fin (D_Z' - D_ZF + 1)
  let I_all := I_G ⊕ I_V
  let J_all := ι × LocalBasisIdx m s × Fin (D_Z' + 1)
  let gPoly (u : I_all → F) (e : KerDIdx wY W s) : Polynomial F :=
    ∑ t : Fin (cap e), Polynomial.C (u (Sum.inl ⟨e, t⟩)) * (Polynomial.X : Polynomial F) ^ t.val
  let vPoly (u : I_all → F) (i : ι) (b : LocalBasisIdx (m - k i) (s - d)) : Polynomial F :=
    ∑ t : Fin (D_Z' - D_ZF + 1), Polynomial.C (u (Sum.inr (⟨i, b⟩, t))) * (Polynomial.X : Polynomial F) ^ t.val
  let L : (I_all → F) →ₗ[F] (J_all → F) :=
    { toFun := fun u j =>
        let (i, idx, t) := j
        ((∑ e : KerDIdx wY W s, gPoly u e * kerDLocalNF m s (C (x i)) (y i) e.1 idx) -
         (∑ b : LocalBasisIdx (m - k i) (s - d), vPoly u i b * prodLocalNF (C (x i)) (y i) f_coord b.1 idx)).coeff t.val
      map_add' := by
        intro u1 u2; funext ⟨i, idx, t⟩
        have hg : ∀ e, gPoly (u1 + u2) e = gPoly u1 e + gPoly u2 e := fun e => by
          dsimp [gPoly]; simp [add_mul, Finset.sum_add_distrib]
        have hv : ∀ b, vPoly (u1 + u2) i b = vPoly u1 i b + vPoly u2 i b := fun b => by
          dsimp [vPoly]; simp [add_mul, Finset.sum_add_distrib]
        simp only [hg, hv, add_mul, Finset.sum_add_distrib, coeff_sub, coeff_add, Pi.add_apply]; ring
      map_smul' := by
        intro a u; funext ⟨i, idx, t⟩
        have hg : ∀ e, gPoly (a • u) e = C a * gPoly u e := fun e => by
          dsimp [gPoly]; simp [Finset.mul_sum, mul_assoc]
        have hv : ∀ b, vPoly (a • u) i b = C a * vPoly u i b := fun b => by
          dsimp [vPoly]; simp [Finset.mul_sum, mul_assoc]
        simp only [hg, hv, mul_assoc, ← Finset.mul_sum, ← mul_sub, coeff_C_mul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply] }
  have hcard : Fintype.card J_all < Fintype.card I_all := by
    have hsub0 : W - W_F = 0 := by omega
    rw [hsub0, varsKerDExact_zero_W wY (s - d) hwY] at hsurplus
    have hv_ge1 : 1 ≤ varsKerDExact wY W s := by
      have := varsKerDExact_mono_W wY s hwYpos (Nat.zero_le W)
      rwa [varsKerDExact_zero_W wY s hwY] at this
    have hIG_eq : Fintype.card I_G + dy * yWeightSum wY W s = varsKerDExact wY W s * (D_Z' + 1) := by
      have h1 : Fintype.card I_G = ∑ e : KerDIdx wY W s, (D_Z' + 1 - dy * (2 * e.1.2.2.1 + e.1.2.1)) := by
        simp only [I_G, Fintype.card_sigma, Fintype.card_fin, cap]
      have h2 : dy * yWeightSum wY W s = ∑ e : KerDIdx wY W s, dy * (2 * e.1.2.2.1 + e.1.2.1) := by
        unfold yWeightSum; rw [Finset.mul_sum]
        symm
        exact Finset.sum_attach (kerDIdxFinset wY W s) (fun e => dy * (2 * e.2.2.1 + e.2.1))
      rw [h1, h2, ← Finset.sum_add_distrib]
      have hterm : ∀ e : KerDIdx wY W s,
          (D_Z' + 1 - dy * (2 * e.1.2.2.1 + e.1.2.1)) + dy * (2 * e.1.2.2.1 + e.1.2.1) = D_Z' + 1 := by
        intro e; have := (hbr_le e).trans hD_ge; omega
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_kerDIdx wY W s hwYpos]
    have hyw_le : dy * yWeightSum wY W s ≤ dy * (varsKerDExact wY W s - 1) * (W / wY) := by
      have := Nat.mul_le_mul_left dy (yWeightSum_le_pred_mul wY W s hwYpos)
      calc dy * yWeightSum wY W s ≤ dy * ((varsKerDExact wY W s - 1) * (W / wY)) := this
        _ = dy * (varsKerDExact wY W s - 1) * (W / wY) := by ring
    have hIG_ge : (varsKerDExact wY W s - 1) * (D_Z' + 1) ≤
        Fintype.card I_G + dy * (varsKerDExact wY W s - 1) * (W / wY) := by
      have h1 : (varsKerDExact wY W s - 1) * (D_Z' + 1) ≤ varsKerDExact wY W s * (D_Z' + 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    simp only [I_all, I_V, J_all, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
      Fintype.card_fin, card_localBasisIdx]
    have hJ : Fintype.card ι * (rankKerD m s * (D_Z' + 1)) = Fintype.card ι * rankKerD m s * (D_Z' + 1) := by ring
    omega
  obtain ⟨u, hu_ne, hLu⟩ := exists_ne_zero_ker_linearMap L hcard
  let G : ContactPoly (Polynomial F) := ∑ e : KerDIdx wY W s, cC (gPoly u e) * kerDBasisPoly e.1
  have hg_wtd : ∀ e : KerDIdx wY W s, (gPoly u e).natDegree + dy * (2 * e.1.2.2.1 + e.1.2.1) ≤ D_Z' := by
    intro e
    have hle := (hbr_le e).trans hD_ge
    have hdeg : (gPoly u e).natDegree ≤ D_Z' - dy * (2 * e.1.2.2.1 + e.1.2.1) := by
      dsimp [gPoly]
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun t _ => ?_)
      have ht := t.isLt; dsimp [cap] at ht
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    omega
  have hf_wtd_ne := coord_wYZ_le_of_wYZ_ne hwYpos f_coord hf_wYZ
  have hlocal_van : ∀ i : ι,
      twOrdGE ((∑ e : KerDIdx wY W s, locC (gPoly u e) * kerDLocalPoly (C (x i)) (y i) e.1) -
        (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) *
        (∑ b : LocalBasisIdx (m - k i) (s - d), locC (vPoly u i b) * localBasisElem b.1)) m := by
    intro i
    have hNF_zero : ∀ idx : LocalBasisIdx m s,
        (∑ e : KerDIdx wY W s, gPoly u e * kerDLocalNF m s (C (x i)) (y i) e.1 idx) -
        (∑ b : LocalBasisIdx (m - k i) (s - d), vPoly u i b * prodLocalNF (C (x i)) (y i) f_coord b.1 idx) = 0 := by
      intro idx
      have hdeg1 : (∑ e : KerDIdx wY W s, gPoly u e * kerDLocalNF m s (C (x i)) (y i) e.1 idx).natDegree ≤ D_Z' := by
        refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => natDegree_mul_le.trans ?_)
        have h1 := hg_wtd e
        have h2 := natDegree_kerDLocalNF_le_exact hwY1 (x i) (y i) (hy i) e idx
        omega
      have hdeg2 : (∑ b : LocalBasisIdx (m - k i) (s - d),
          vPoly u i b * prodLocalNF (C (x i)) (y i) f_coord b.1 idx).natDegree ≤ D_Z' := by
        refine (natDegree_sum_le _ _).trans (Finset.sup_le fun b _ => natDegree_mul_le.trans ?_)
        have hv : (vPoly u i b).natDegree ≤ D_Z' - D_ZF :=
          (natDegree_sum_le _ _).trans (Finset.sup_le fun t _ =>
            (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp t.isLt))
        have hnf := natDegree_prodLocalNF_le_of_wYZ hwY1 (x i) (y i) (hy i) f_coord hf_wtd_ne b.1 idx
        omega
      have hdeg := (natDegree_sub_le _ _).trans (max_le hdeg1 hdeg2)
      ext t; rw [coeff_zero]
      by_cases ht : t < D_Z' + 1
      · exact congrFun hLu (i, idx, ⟨t, ht⟩)
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have h1 : twOrdGE ((∑ e : KerDIdx wY W s, locC (gPoly u e) * kerDLocalPoly (C (x i)) (y i) e.1) -
        ∑ idx : LocalBasisIdx m s, locC (∑ e : KerDIdx wY W s, gPoly u e * kerDLocalNF m s (C (x i)) (y i) e.1 idx) *
          localBasisElem idx.1) m := by
      have hrew : (∑ e : KerDIdx wY W s, locC (gPoly u e) * kerDLocalPoly (C (x i)) (y i) e.1) -
          ∑ idx : LocalBasisIdx m s, locC (∑ e : KerDIdx wY W s, gPoly u e * kerDLocalNF m s (C (x i)) (y i) e.1 idx) *
            localBasisElem idx.1 =
          ∑ e : KerDIdx wY W s, locC (gPoly u e) *
            (kerDLocalPoly (C (x i)) (y i) e.1 -
              ∑ idx : LocalBasisIdx m s, locC (kerDLocalNF m s (C (x i)) (y i) e.1 idx) * localBasisElem idx.1) := by
        simp_rw [locC, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm, ← Finset.sum_sub_distrib (G := LocalPoly (Polynomial F))]
        apply Finset.sum_congr rfl; intro e _
        have hms : ∀ a b c : LocalPoly (Polynomial F), a * (b - c) = a * b - a * c := fun a b c =>
          eq_sub_of_add_eq (G := LocalPoly (Polynomial F)) (by rw [← mul_add, sub_add_cancel (G := LocalPoly (Polynomial F))])
        rw [hms]; congr 1
        refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
        simp only [map_mul, mul_assoc]
      rw [hrew]; apply twOrdGE_sum; intro e _
      have hmem := (mem_kerDIdxFinset_iff wY W s hwYpos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
      simpa using twOrdGE_mul (twOrdGE_zero _)
        (twOrdGE_kerDLocalPoly_sub_NF m s (C (x i)) (y i) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 hmem.1 hmem.2.1)
    have h2 : twOrdGE ((∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) *
        (∑ b : LocalBasisIdx (m - k i) (s - d), locC (vPoly u i b) * localBasisElem b.1) -
        ∑ idx : LocalBasisIdx m s, locC (∑ b : LocalBasisIdx (m - k i) (s - d),
          vPoly u i b * prodLocalNF (C (x i)) (y i) f_coord b.1 idx) * localBasisElem idx.1) m := by
      have hrew : (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) *
          (∑ b : LocalBasisIdx (m - k i) (s - d), locC (vPoly u i b) * localBasisElem b.1) -
          ∑ idx : LocalBasisIdx m s, locC (∑ b : LocalBasisIdx (m - k i) (s - d),
            vPoly u i b * prodLocalNF (C (x i)) (y i) f_coord b.1 idx) * localBasisElem idx.1 =
          ∑ b : LocalBasisIdx (m - k i) (s - d), locC (vPoly u i b) *
            ((∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) * localBasisElem b.1 -
              ∑ idx : LocalBasisIdx m s, locC (prodLocalNF (C (x i)) (y i) f_coord b.1 idx) * localBasisElem idx.1) := by
        have h2a : (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) *
            (∑ b : LocalBasisIdx (m - k i) (s - d), locC (vPoly u i b) * localBasisElem b.1) =
            ∑ b : LocalBasisIdx (m - k i) (s - d),
              (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) *
              (locC (vPoly u i b) * localBasisElem b.1) := Finset.mul_sum _ _ _
        have h2b : (∑ idx : LocalBasisIdx m s, locC (∑ b : LocalBasisIdx (m - k i) (s - d),
              vPoly u i b * prodLocalNF (C (x i)) (y i) f_coord b.1 idx) * localBasisElem idx.1) =
            ∑ b : LocalBasisIdx (m - k i) (s - d), ∑ idx : LocalBasisIdx m s,
              locC (vPoly u i b * prodLocalNF (C (x i)) (y i) f_coord b.1 idx) * localBasisElem idx.1 := by
          trans ∑ idx : LocalBasisIdx m s, ∑ b : LocalBasisIdx (m - k i) (s - d),
              locC (vPoly u i b * prodLocalNF (C (x i)) (y i) f_coord b.1 idx) * localBasisElem idx.1
          · apply Finset.sum_congr rfl; intro idx _; unfold locC; simp only [map_sum, Finset.sum_mul]
          · exact Finset.sum_comm
        rw [h2a, h2b, ← Finset.sum_sub_distrib (G := LocalPoly (Polynomial F))]
        apply Finset.sum_congr rfl; intro b _
        have hms : ∀ a b' c : LocalPoly (Polynomial F), a * (b' - c) = a * b' - a * c := fun a b' c =>
          eq_sub_of_add_eq (G := LocalPoly (Polynomial F)) (by rw [← mul_add, sub_add_cancel (G := LocalPoly (Polynomial F))])
        rw [hms]
        refine congrArg₂ (· - ·) (by rw [← mul_assoc, mul_comm _ (locC (vPoly u i b)), mul_assoc]) ?_
        refine (Finset.sum_congr rfl fun idx _ => ?_).trans (Finset.mul_sum _ _ _).symm
        unfold locC; simp only [map_mul, mul_assoc]
      rw [hrew]; apply twOrdGE_sum; intro b _
      have hb := ((mem_localBasisFinset_iff (m - k i) (s - d) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).1
      simpa using twOrdGE_mul (twOrdGE_zero _)
        (twOrdGE_prodLocal_sub_NF hwYpos hd (C (x i)) (y i) f_coord b.1 hb)
    have hNF_eq : (∑ idx : LocalBasisIdx m s, locC (∑ e : KerDIdx wY W s,
        gPoly u e * kerDLocalNF m s (C (x i)) (y i) e.1 idx) * localBasisElem idx.1) =
        ∑ idx : LocalBasisIdx m s, locC (∑ b : LocalBasisIdx (m - k i) (s - d),
          vPoly u i b * prodLocalNF (C (x i)) (y i) f_coord b.1 idx) * localBasisElem idx.1 := by
      apply Finset.sum_congr rfl; intro idx _; rw [sub_eq_zero.mp (hNF_zero idx)]
    have hcomb := twOrdGE_sub h1 h2
    rwa [hNF_eq, sub_sub_sub_cancel_right] at hcomb
  have hGne : G ≠ 0 := by
    intro hG0
    have hg0 : ∀ e : KerDIdx wY W s, gPoly u e = 0 := by
      intro ⟨⟨k', r, b, a⟩, he⟩
      have hr := ((mem_kerDIdxFinset_iff wY W s hwYpos k' r b a).mp he).1
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · have h := congrArg (fun P : ContactPoly (Polynomial F) => ((P.coeff k').coeff (2 * b)).coeff (2 * a)) hG0
        dsimp only [G] at h; rw [coeff_sum_kerDBasisPoly hwYpos, coeff_zero, coeff_zero, coeff_zero] at h
        simpa [he] using h
      · have h := congrArg (fun P : ContactPoly (Polynomial F) => ((P.coeff k').coeff (2 * b + 1)).coeff (2 * a)) hG0
        dsimp only [G] at h; rw [coeff_sum_kerDBasisPoly hwYpos, coeff_zero, coeff_zero, coeff_zero] at h
        have h1 : (2 * b + 1) % 2 = 1 := by omega
        have h2 : (2 * a) % 2 = 0 := by omega
        have h3 : (2 * b + 1) / 2 = b := by omega
        have h4 : (2 * a) / 2 = a := by omega
        simpa [h1, h2, h3, h4, he] using h
    have hv0 : ∀ i : ι, ∀ b : LocalBasisIdx (m - k i) (s - d), vPoly u i b = 0 := by
      intro i
      by_cases hkm : k i < m
      · have hloc := hlocal_van i
        simp only [hg0, locC, map_zero, zero_mul, Finset.sum_const_zero, zero_sub] at hloc
        have hneg : twOrdGE ((∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) *
            (∑ b : LocalBasisIdx (m - k i) (s - d), locC (vPoly u i b) * localBasisElem b.1)) m := by
          intro p q hpq; have := hloc p q hpq
          unfold twCoeff at this ⊢; rw [coeff_sub, coeff_sub, coeff_zero, coeff_zero] at this
          exact (sub_eq_zero.mp this).symm
        have hVvan : twOrdGE (∑ b : LocalBasisIdx (m - k i) (s - d), locC (vPoly u i b) * localBasisElem b.1) (m - k i) := by
          by_contra hnot
          have hSpec := (hk_exact i).2 hkm
          have hfail := not_twOrdGE_mul_of_exact_ord hSpec.1 hSpec.2 hnot
          rw [Nat.add_sub_cancel' (le_of_lt hkm)] at hfail
          exact hfail hneg
        exact localBasis_linearIndependent_mod (m - k i) (s - d) (vPoly u i) hVvan
      · intro b; exfalso
        have hle := (hk_exact i).1
        have h0 : m - k i = 0 := by omega
        have hlt := ((mem_localBasisFinset_iff (m - k i) (s - d) b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2).mp b.2).2.1
        omega
    apply hu_ne; funext x'
    rcases x' with ⟨e, t⟩ | ⟨⟨i, b⟩, t⟩
    · have hc := hg0 e; dsimp only [gPoly] at hc
      have ht := congrArg (fun p : Polynomial F => p.coeff t.val) hc
      rw [finset_sum_coeff, coeff_zero, Finset.sum_eq_single t] at ht
      · simpa [coeff_C_mul, coeff_X_pow] using ht
      · intro t' _ hne; have : t'.val ≠ t.val := fun h => hne (Fin.ext h)
        simp [coeff_C_mul, coeff_X_pow, this.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hc := hv0 i b; dsimp only [vPoly] at hc
      have ht := congrArg (fun p : Polynomial F => p.coeff t.val) hc
      rw [finset_sum_coeff, coeff_zero, Finset.sum_eq_single t] at ht
      · simpa [coeff_C_mul, coeff_X_pow] using ht
      · intro t' _ hne; have : t'.val ≠ t.val := fun h => hne (Fin.ext h)
        simp [coeff_C_mul, coeff_X_pow, this.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hGmem : contactDeriv G = 0 ∧ G.natDegree ≤ s ∧ wdeg wY G ≤ W := by
    refine (mem_kerD_iff_exists_unique_coords hwY1 G).mpr ⟨gPoly u, rfl, ?_⟩
    intro c' hc'; funext ⟨⟨k', r, b, a⟩, he⟩
    have hr := ((mem_kerDIdxFinset_iff wY W s hwYpos k' r b a).mp he).1
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · have h := congrArg (fun P : ContactPoly (Polynomial F) => ((P.coeff k').coeff (2 * b)).coeff (2 * a)) hc'
      dsimp only [G] at h; rw [coeff_sum_kerDBasisPoly hwYpos, coeff_sum_kerDBasisPoly hwYpos] at h
      simpa [he] using h.symm
    · have h := congrArg (fun P : ContactPoly (Polynomial F) => ((P.coeff k').coeff (2 * b + 1)).coeff (2 * a)) hc'
      dsimp only [G] at h; rw [coeff_sum_kerDBasisPoly hwYpos, coeff_sum_kerDBasisPoly hwYpos] at h
      have h1 : (2 * b + 1) % 2 = 1 := by omega
      have h2 : (2 * a) % 2 = 0 := by omega
      have h3 : (2 * b + 1) / 2 = b := by omega
      have h4 : (2 * a) / 2 = a := by omega
      simpa [h1, h2, h3, h4, he] using h.symm
  have hwG : wYZ dy G ≤ D_Z' := wYZ_sum_kerDBasisPoly_le hwYpos (gPoly u) (fun e _ => hg_wtd e)
  refine ⟨G, hGne, hGmem.1, hGmem.2.1, hGmem.2.2, hwG, natDegree_Z_le_of_wYZ hwG, ?_, ?_, ⟨gPoly u, vPoly u, rfl, hlocal_van⟩⟩
  · -- F ∤ G over RatFunc F: immediate from wdeg wY (liftC G) ≤ W < W_F = wdeg wY (liftC F)!
    rintro ⟨Q', hQ'0⟩
    have hQ' : liftC G = liftC Fpoly * Q' := hQ'0
    have hinj := IsFractionRing.injective (Polynomial F) (RatFunc F)
    have hGne_rat : liftC G ≠ 0 := by
      intro h0; apply hGne
      refine Polynomial.ext fun k' => Polynomial.ext fun j' => Polynomial.ext fun i' => ?_
      have h := congrArg (fun P : ContactPoly (RatFunc F) => ((P.coeff k').coeff j').coeff i') h0
      simp only [liftC, coe_mapRingHom, coeff_map, coeff_zero] at h
      exact hinj (by simp only [coeff_zero, map_zero]; exact h)
    have hFne_rat : liftC Fpoly ≠ 0 := by
      intro h0; apply hFne
      refine Polynomial.ext fun k' => Polynomial.ext fun j' => Polynomial.ext fun i' => ?_
      have h := congrArg (fun P : ContactPoly (RatFunc F) => ((P.coeff k').coeff j').coeff i') h0
      simp only [liftC, coe_mapRingHom, coeff_map, coeff_zero] at h
      exact hinj (by simp only [coeff_zero, map_zero]; exact h)
    have hQ'ne : Q' ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ'; exact hGne_rat hQ'
    have hGw_rat : wdeg wY (liftC G) ≤ W := by
      rw [wdeg_le_iff]; intro k' j' i' hnz
      simp only [liftC, coe_mapRingHom, coeff_map] at hnz
      have hnz' : ((G.coeff k').coeff j').coeff i' ≠ 0 := fun h0 => hnz (by rw [h0, map_zero])
      exact (wdeg_le_iff wY W G).mp hGmem.2.2 k' j' i' hnz'
    have hFw_rat : W_F ≤ wdeg wY (liftC Fpoly) := by
      rw [← hFwdeg, wdeg_le_iff]; intro k' j' i' hnz
      have hnz' : (((liftC Fpoly).coeff k').coeff j').coeff i' ≠ 0 := by
        simp only [liftC, coe_mapRingHom, coeff_map]; intro h0; exact hnz (hinj (by rw [map_zero]; exact h0))
      exact (wdeg_le_iff wY (wdeg wY (liftC Fpoly)) (liftC Fpoly)).mp le_rfl k' j' i' hnz'
    have hmul := wdeg_mul wY hFne_rat hQ'ne
    rw [← hQ'] at hmul
    omega
  · -- Evaluation vanishing (identical to exists_quotient_contact_interpolant_wtd)
    intro A' hWlt z P hP Az hAz hagree hFvan
    by_contra hGvan
    let E := evalContact (evalZContact G z) P
    have hdvd_each : ∀ i ∈ Az, ((Polynomial.X : Polynomial F) - Polynomial.C (x i)) ^ (2 * m) ∣ E := by
      intro i hi
      have hloc_z := twOrdGE_evalZLocal (hlocal_van i) z
      have hdvd := pow_two_mul_dvd_evalLocal_of_twOrdGE (x i) ((y i).eval z) P (hagree i hi) hloc_z
      have hEv : evalLocal (x i) ((y i).eval z) P
          (evalZLocal ((∑ e : KerDIdx wY W s, locC (gPoly u e) * kerDLocalPoly (C (x i)) (y i) e.1) -
            (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) *
            (∑ b : LocalBasisIdx (m - k i) (s - d), locC (vPoly u i b) * localBasisElem b.1)) z) = E := by
        have hsub : evalZLocal ((∑ e : KerDIdx wY W s, locC (gPoly u e) * kerDLocalPoly (C (x i)) (y i) e.1) -
            (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) *
            (∑ b : LocalBasisIdx (m - k i) (s - d), locC (vPoly u i b) * localBasisElem b.1)) z =
            evalZLocal (∑ e : KerDIdx wY W s, locC (gPoly u e) * kerDLocalPoly (C (x i)) (y i) e.1) z -
            evalZLocal (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) z *
            evalZLocal (∑ b : LocalBasisIdx (m - k i) (s - d), locC (vPoly u i b) * localBasisElem b.1) z := by
          rw [← evalZLocal_mul]
          exact eq_sub_of_add_eq (G := LocalPoly F)
            (by rw [← evalZLocal_add, sub_add_cancel (G := LocalPoly (Polynomial F))])
        rw [hsub, map_sub, map_mul]
        have hEvG : evalLocal (x i) ((y i).eval z) P
            (evalZLocal (∑ e : KerDIdx wY W s, locC (gPoly u e) * kerDLocalPoly (C (x i)) (y i) e.1) z) = E := by
          dsimp only [E, G]
          rw [show evalZLocal (∑ e : KerDIdx wY W s, _) z = ∑ e : KerDIdx wY W s,
                evalZLocal (locC (gPoly u e) * kerDLocalPoly (C (x i)) (y i) e.1) z
                from by unfold evalZLocal; simp [Polynomial.map_sum],
              show evalZContact (∑ e : KerDIdx wY W s, _) z = ∑ e : KerDIdx wY W s,
                evalZContact (cC (gPoly u e) * kerDBasisPoly e.1) z
                from by unfold evalZContact; simp [Polynomial.map_sum],
              map_sum, evalContact_sum]
          apply Finset.sum_congr rfl; intro e _
          rw [evalZLocal_mul, evalZLocal_locC, evalZLocal_kerDLocalPoly, map_mul, evalLocal_locC,
            evalLocal_kerDLocalPoly,
            show evalZContact (_ * _) z = evalZContact (cC (gPoly u e)) z * evalZContact (kerDBasisPoly e.1) z
              from by unfold evalZContact; simp [Polynomial.map_mul],
            evalZContact_cC, evalZContact_kerDBasisPoly, evalContact_mul, evalContact_cC]
        have hEvF : evalLocal (x i) ((y i).eval z) P
            (evalZLocal (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) z) = 0 := by
          rw [show evalZLocal (∑ e1 : KerDIdx wY W_F d, _) z = ∑ e1 : KerDIdx wY W_F d,
                evalZLocal (locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) z
                from by unfold evalZLocal; simp [Polynomial.map_sum], map_sum]
          trans evalContact (evalZContact Fpoly z) P
          · dsimp only [Fpoly]
            rw [show evalZContact (∑ e1 : KerDIdx wY W_F d, _) z = ∑ e1 : KerDIdx wY W_F d,
                  evalZContact (cC (f_coord e1) * kerDBasisPoly e1.1) z
                  from by unfold evalZContact; simp [Polynomial.map_sum], evalContact_sum]
            apply Finset.sum_congr rfl; intro e1 _
            rw [evalZLocal_mul, evalZLocal_locC, evalZLocal_kerDLocalPoly, map_mul, evalLocal_locC,
              evalLocal_kerDLocalPoly,
              show evalZContact (_ * _) z = evalZContact (cC (f_coord e1)) z * evalZContact (kerDBasisPoly e1.1) z
                from by unfold evalZContact; simp [Polynomial.map_mul],
              evalZContact_cC, evalZContact_kerDBasisPoly, evalContact_mul, evalContact_cC]
          · exact hFvan
        rw [hEvG, hEvF, zero_mul, sub_zero]
      rwa [hEv] at hdvd
    have hdvd_prod : (∏ i ∈ Az, ((Polynomial.X : Polynomial F) - Polynomial.C (x i)) ^ (2 * m)) ∣ E := by
      apply Finset.prod_dvd_of_coprime
      · intro i _ j _ hij
        apply IsCoprime.pow
        have hne_x : x i ≠ x j := fun h => hij (x.injective h)
        refine ⟨Polynomial.C (x j - x i)⁻¹, -Polynomial.C (x j - x i)⁻¹, ?_⟩
        have hne' : x j - x i ≠ 0 := sub_ne_zero.mpr hne_x.symm
        calc Polynomial.C (x j - x i)⁻¹ * ((Polynomial.X : Polynomial F) - Polynomial.C (x i)) +
              -Polynomial.C (x j - x i)⁻¹ * ((Polynomial.X : Polynomial F) - Polynomial.C (x j))
            = Polynomial.C (x j - x i)⁻¹ * Polynomial.C (x j - x i) := by rw [map_sub]; ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne', map_one]
      · exact hdvd_each
    have hdeg_prod : (∏ i ∈ Az, ((Polynomial.X : Polynomial F) - Polynomial.C (x i)) ^ (2 * m)).natDegree = Az.card * (2 * m) := by
      rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
      simp [natDegree_pow, natDegree_X_sub_C]
    have hle_deg : Az.card * (2 * m) ≤ E.natDegree := by
      rw [← hdeg_prod]; exact natDegree_le_of_dvd hdvd_prod hGvan
    have hE_deg : E.natDegree ≤ W := by
      apply natDegree_evalContact_le wY W hwY1 _ P hP
      rw [wdeg_le_iff]; intro k' j' i' hnz
      have hmem : evalZContact G z = ∑ e : KerDIdx wY W s, cC ((gPoly u e).eval z) * kerDBasisPoly e.1 := by
        dsimp only [G]; unfold evalZContact; simp only [Polynomial.map_sum, Polynomial.map_mul]
        apply Finset.sum_congr rfl; intro e _
        change evalZContact (cC (gPoly u e)) z * evalZContact (kerDBasisPoly e.1) z = _
        rw [evalZContact_cC, evalZContact_kerDBasisPoly]
      rw [hmem, coeff_sum_kerDBasisPoly hwYpos] at hnz
      by_cases h00 : j' % 2 = 0 ∧ i' % 2 = 0
      · simp only [h00, and_self, ↓reduceIte] at hnz
        split_ifs at hnz with hm1
        · have hw := ((mem_kerDIdxFinset_iff wY W s hwYpos _ _ _ _).mp hm1).2.2
          have hj2 : 2 * (j' / 2) = j' := by omega
          have hi2 : 2 * (i' / 2) = i' := by omega
          nlinarith only [hw, hj2, hi2]
        · exact absurd rfl hnz
      · simp only [h00, ↓reduceIte] at hnz
        by_cases h10 : j' % 2 = 1 ∧ i' % 2 = 0
        · simp only [h10, and_self, ↓reduceIte] at hnz
          split_ifs at hnz with hm2
          · have hw := ((mem_kerDIdxFinset_iff wY W s hwYpos _ _ _ _).mp hm2).2.2
            have hj2 : 2 * (j' / 2) + 1 = j' := by omega
            have hi2 : 2 * (i' / 2) = i' := by omega
            nlinarith only [hw, hj2, hi2]
          · exact absurd rfl hnz
        · simp only [h10, ↓reduceIte] at hnz
          by_cases h01 : j' % 2 = 0 ∧ i' % 2 = 1 ∧ 0 < k'
          · simp only [h01, and_self, ↓reduceIte] at hnz
            split_ifs at hnz with hm3
            · have hw := ((mem_kerDIdxFinset_iff wY W s hwYpos _ _ _ _).mp hm3).2.2
              have hj2 : 2 * (j' / 2) = j' := by omega
              have hi2 : 2 * (i' / 2) + 1 = i' := by omega
              have hk1 : (k' - 1) * (wY - 1) + 1 * wY = k' * (wY - 1) + 1 := by zify [hwY1, h01.2.2]; ring
              nlinarith only [hw, hj2, hi2, hk1]
            · exact absurd rfl hnz
          · simp only [h01, ↓reduceIte] at hnz; exact absurd rfl hnz
    nlinarith only [hWlt, hAz, hle_deg, hE_deg]

end B6407QuotBridge
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407QuotBridgePart0

-- merged module Binary6407QuotBridge
section Merged_Binary6407QuotBridge

set_option Elab.async false
set_option maxHeartbeats 1600000

/-!
# Quotient-Surplus Bridge, `W < W_F` Handling, and Unified Cap Dispatch (`B6407QuotBridge`)

Connects ANY strict quotient-interpolation surplus
`(δNum / δDen) < B6407SharpQuotient.vquotLbQ d m s (W_F / wY) - (∑ i, rankDiffQ d m s (k i)) / N`
(including the case `W = 2 * A * m - 1 < W_F` which occurs at `m = 8` for high `W_F`)
directly to:
1. `exists_quotient_contact_interpolant_wtd_any`: weighted denominator-free quotient interpolation
   for ALL `W_F : ℕ` (both `W_F ≤ W` and `W < W_F`).
2. `choose_DZ'_surplus`: optimal `D_Z'` achieving both the exact integer surplus inequality and
   `checkCapWitness_sound`'s `hDZ'_le` upper bound.
3. `card_le_of_quotient_surplus`: unified cap bound `(S.card : ℚ) ≤ w.c1Bkt * D_ZF + w.c0Bkt`
   for both `useP64 = false` (`d ∈ {1, 2}`) and `useP64 = true` (`d = 1, q₀ ∈ {1, 2}`).
4. `card_le_of_degZ_zero_surplus`: exact scalar root-count corollary (`dy = D_ZF = D_Z' = 0`)
   for `ScalarListBound`.
5. `t4a_hi1_no_p64` / `t4b1_hi1_no_p64` / `t4b2_hi1_no_p64`: kernel-`decide` proofs that no
   Table 4 bucket with `hiGNum = hiGDen` sets `useP64 = true`.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407QuotBridge
set_option maxRecDepth 6000

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial  B6401ContactKerD B6401QuotInterp B6407FarkasVerifier
open B6407HybridP64 B6407IntFarkas B6401ResLineOrd
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

/-- Unified weighted quotient contact interpolation for ALL `W_F : ℕ` (both `W_F ≤ W` and `W < W_F`)! -/
theorem exists_quotient_contact_interpolant_wtd_any {F ι : Type*} [Field F] [CharP F 2] [Fintype ι] [DecidableEq ι]
    (x : ι ↪ F) (y : ι → Polynomial F) {dy wY W_F d D_ZF m s W D_Z' : ℕ}
    (hwY : 2 ≤ wY) (hd : d ≤ s) (hDZ : D_ZF ≤ D_Z')
    (hD_ge : dy * (W / wY) ≤ D_Z')
    (hy : ∀ i, (y i).natDegree ≤ dy)
    (f_coord : KerDIdx wY W_F d → Polynomial F)
    (hf_wYZ : wYZ dy (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) ≤ D_ZF)
    (hFne : (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) ≠ 0)
    (hFdeg : (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1).natDegree = d)
    (hFwdeg : wdeg wY (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) = W_F)
    (k : ι → ℕ)
    (hk_exact : ∀ i,
      let Fi := ∑ e : KerDIdx wY W_F d, locC (f_coord e) * kerDLocalPoly (C (x i)) (y i) e.1
      k i ≤ m ∧ (k i < m → twOrdGE Fi (k i) ∧ ∃ p q, p + q = k i ∧ twCoeff Fi p q ≠ 0))
    (hsurplus :
      Fintype.card ι * rankKerD m s * (D_Z' + 1) +
        dy * (varsKerDExact wY W s - varsKerDExact wY (W - W_F) (s - d)) * (W / wY) <
      (varsKerDExact wY W s - varsKerDExact wY (W - W_F) (s - d)) * (D_Z' + 1) +
      (∑ i : ι, rankKerD (m - k i) (s - d)) * (D_Z' - D_ZF + 1)) :
    ∃ G : ContactPoly (Polynomial F),
      G ≠ 0 ∧ contactDeriv G = 0 ∧ G.natDegree ≤ s ∧ wdeg wY G ≤ W ∧
      wYZ dy G ≤ D_Z' ∧
      (∀ k' j' i', (((G.coeff k').coeff j').coeff i').natDegree ≤ D_Z') ∧
      (¬ ∃ Q' : ContactPoly (RatFunc F),
        G.map (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) =
        (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1).map
          (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F)))) * Q') ∧
      (∀ (A : ℕ), W < 2 * A * m → ∀ (z : F) (P : Polynomial F),
        P.natDegree ≤ wY →
        ∀ (Az : Finset ι), A ≤ Az.card →
        (∀ i ∈ Az, P.eval (x i) = (y i).eval z) →
        evalContact (evalZContact (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) z) P = 0 →
        evalContact (evalZContact G z) P = 0) ∧
      (∃ (g_coord : KerDIdx wY W s → Polynomial F)
         (v_coord : ∀ i : ι, LocalBasisIdx (m - k i) (s - d) → Polynomial F),
        G = ∑ e : KerDIdx wY W s, cC (g_coord e) * kerDBasisPoly e.1 ∧
        ∀ i : ι, twOrdGE
          ((∑ e : KerDIdx wY W s, locC (g_coord e) * kerDLocalPoly (C (x i)) (y i) e.1) -
            (∑ e1 : KerDIdx wY W_F d, locC (f_coord e1) * kerDLocalPoly (C (x i)) (y i) e1.1) *
            (∑ b : LocalBasisIdx (m - k i) (s - d), locC (v_coord i b) * localBasisElem b.1)) m) := by
  by_cases hW : W_F ≤ W
  · exact exists_quotient_contact_interpolant_wtd x y (by omega) hd hW hDZ hD_ge hy f_coord hf_wYZ
      hFne hFdeg hFwdeg k hk_exact hsurplus
  · exact exists_quotient_contact_interpolant_wtd_lt x y hwY hd (by omega) hDZ hD_ge hy f_coord hf_wYZ
      hFne hFwdeg k hk_exact hsurplus

/-! ### Part 3: Optimal `D_Z'` Selection & Unified `card_le_of_quotient_surplus` -/

lemma wf_le_ceilDivNat {W_F cHiNum cHiDen : ℕ} (hcHiD : 0 < cHiDen)
    (hWF_hi : (W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ)) :
    W_F ≤ ceilDivNat (cHiNum * wY) cHiDen := by
  have hwYpos : (0 : ℚ) < (wY : ℚ) := by norm_num [wY]
  have hcHiDQ : (0 : ℚ) < (cHiDen : ℚ) := by exact_mod_cast hcHiD
  have hmulQ : (W_F : ℚ) * (cHiDen : ℚ) ≤ (cHiNum : ℚ) * (wY : ℚ) := by
    have := (div_le_div_iff₀ hwYpos hcHiDQ).mp hWF_hi
    linarith
  have hmulN : W_F * cHiDen ≤ cHiNum * wY := by exact_mod_cast hmulQ
  unfold ceilDivNat
  have h1 : W_F * cHiDen ≤ (cHiNum * wY + cHiDen - 1) := by omega
  have h2 : W_F ≤ (cHiNum * wY + cHiDen - 1) / cHiDen :=
    (Nat.le_div_iff_mul_le hcHiD).mpr h1
  exact h2

/-- Choose optimal `D_Z'` from a strict rational surplus `δNum / δDen < B6407SharpQuotient.vquotLbQ - avg(rankDiffQ)`! -/
theorem choose_DZ'_surplus (d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen : ℕ)
    (hm : 0 < m) (hd : d ≤ s) (hcHiD : 0 < cHiDen) (hδNum : 0 < δNum) (hδDen : 0 < δDen)
    (hWF_hi : (W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (k : Idx → ℕ)
    (hsurp : (δNum : ℚ) / (δDen : ℚ) <
      B6407SharpQuotient.vquotLbQ d m s ((W_F : ℚ) / (wY : ℚ)) - (∑ i : Idx, rankDiffQ d m s (k i)) / (N : ℚ)) :
    ∃ D_Z' : ℕ,
      D_ZF ≤ D_Z' ∧
      q₀ * ((2 * A * m - 1) / wY) ≤ D_Z' ∧
      ((D_Z' : ℚ) ≤ max ((D_ZF : ℚ) + (q₀ : ℚ) * (((2 * A * m - 1) / wY : ℕ) : ℚ))
        ((((rankKerD m (s - d) : ℚ) * (D_ZF : ℚ) +
            (q₀ : ℚ) * (((2 * A * m - 1) / wY : ℕ) : ℚ) *
              ((varsKerDExact wY (2 * A * m - 1) s -
                varsKerDExact wY ((2 * A * m - 1) - ceilDivNat (cHiNum * wY) cHiDen) (s - d) : ℕ) : ℚ) / (N : ℚ)) /
          (((m : ℚ) * (m : ℚ)) * ((δNum : ℚ) / (δDen : ℚ)))) + 1)) ∧
      (Fintype.card Idx * rankKerD m s * (D_Z' + 1) +
          q₀ * (varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d)) *
            ((2 * A * m - 1) / wY) <
        (varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d)) * (D_Z' + 1) +
        (∑ i : Idx, rankKerD (m - k i) (s - d)) * (D_Z' - D_ZF + 1)) := by
  let W := 2 * A * m - 1
  let ΔV := varsKerDExact wY W s - varsKerDExact wY (W - W_F) (s - d)
  let δ : ℚ := (δNum : ℚ) / (δDen : ℚ)
  have hδpos : (0 : ℚ) < δ := div_pos (by exact_mod_cast hδNum) (by exact_mod_cast hδDen)
  have hNpos : (0 : ℚ) < (N : ℚ) := by norm_num [N]
  have hmQpos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hNm2pos : (0 : ℚ) < (N : ℚ) * (m : ℚ) * (m : ℚ) := by positivity
  let rhsQ : ℚ :=
    ((rankKerD m (s - d) : ℚ) * (D_ZF : ℚ) +
      (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (ΔV : ℚ) / (N : ℚ)) /
      (((m : ℚ) * (m : ℚ)) * δ)
  have hrhsQ_nn : 0 ≤ rhsQ := by dsimp [rhsQ]; positivity
  let D_Z' : ℕ := max (D_ZF + q₀ * (W / wY)) (Nat.floor rhsQ + 1)
  have hDZ_le : D_ZF ≤ D_Z' := (Nat.le_add_right _ _).trans (le_max_left _ _)
  have hqW_le : q₀ * (W / wY) ≤ D_Z' := (Nat.le_add_left _ _).trans (le_max_left _ _)
  have hWF_cHi : W_F ≤ ceilDivNat (cHiNum * wY) cHiDen := wf_le_ceilDivNat hcHiD hWF_hi
  have hΔV_le : ΔV ≤ varsKerDExact wY W s -
      varsKerDExact wY (W - ceilDivNat (cHiNum * wY) cHiDen) (s - d) := by
    have hsub : W - ceilDivNat (cHiNum * wY) cHiDen ≤ W - W_F := Nat.sub_le_sub_left hWF_cHi W
    have hmono := varsKerDExact_mono_W wY (s - d) (by norm_num [wY]) hsub
    exact Nat.sub_le_sub_left hmono _
  have hDZ'_le : (D_Z' : ℚ) ≤ max ((D_ZF : ℚ) + (q₀ : ℚ) * ((W / wY : ℕ) : ℚ))
      ((((rankKerD m (s - d) : ℚ) * (D_ZF : ℚ) +
          (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) *
            ((varsKerDExact wY W s -
              varsKerDExact wY (W - ceilDivNat (cHiNum * wY) cHiDen) (s - d) : ℕ) : ℚ) / (N : ℚ)) /
        (((m : ℚ) * (m : ℚ)) * δ)) + 1) := by
    dsimp only [D_Z']
    rw [Nat.cast_max]
    apply max_le_max
    · push_cast; exact le_rfl
    · have hfl : (Nat.floor rhsQ : ℚ) ≤ rhsQ := Nat.floor_le hrhsQ_nn
      have hΔQ : (ΔV : ℚ) ≤ ((varsKerDExact wY W s -
          varsKerDExact wY (W - ceilDivNat (cHiNum * wY) cHiDen) (s - d) : ℕ) : ℚ) := by
        exact_mod_cast hΔV_le
      have hrhs_le : rhsQ ≤
          ((rankKerD m (s - d) : ℚ) * (D_ZF : ℚ) +
            (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) *
              ((varsKerDExact wY W s -
                varsKerDExact wY (W - ceilDivNat (cHiNum * wY) cHiDen) (s - d) : ℕ) : ℚ) / (N : ℚ)) /
          (((m : ℚ) * (m : ℚ)) * δ) := by
        dsimp only [rhsQ]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (ΔV : ℚ) / (N : ℚ) ≤
            (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) *
              ((varsKerDExact wY W s -
                varsKerDExact wY (W - ceilDivNat (cHiNum * wY) cHiDen) (s - d) : ℕ) : ℚ) / (N : ℚ) := by
          apply div_le_div_of_nonneg_right _ hNpos.le
          exact mul_le_mul_of_nonneg_left hΔQ (by positivity)
        linarith
      push_cast; linarith
  -- Exact rational → integer surplus inequality!
  have hv_le := vquotLbQ_le_exact_any d m s W_F hm (c := (W_F : ℚ) / (wY : ℚ)) (by
    have hwQ : (wY : ℚ) ≠ 0 := by norm_num [wY]
    rw [div_mul_cancel₀ _ hwQ])
  have hrk_sum : (∑ i : Idx, rankDiffQ d m s (k i)) / (N : ℚ) =
      (∑ i : Idx, ((rankKerD m s - rankKerD (m - k i) (s - d) : ℕ) : ℚ)) / ((N : ℚ) * (m : ℚ) * (m : ℚ)) := by
    unfold rankDiffQ
    rw [← Finset.sum_div, div_div]; ring_nf
  have hsurp_ex : δ < (ΔV : ℚ) / ((N : ℚ) * (m : ℚ) * (m : ℚ)) -
      (∑ i : Idx, ((rankKerD m s - rankKerD (m - k i) (s - d) : ℕ) : ℚ)) / ((N : ℚ) * (m : ℚ) * (m : ℚ)) := by
    rw [← hrk_sum]; exact lt_of_lt_of_le hsurp (sub_le_sub_right hv_le _)
  have h1 : ((N : ℚ) * (m : ℚ) * (m : ℚ)) * δ <
      (ΔV : ℚ) - ∑ i : Idx, ((rankKerD m s - rankKerD (m - k i) (s - d) : ℕ) : ℚ) := by
    have := mul_lt_mul_of_pos_left hsurp_ex hNm2pos
    rw [mul_sub, mul_div_cancel₀ _ hNm2pos.ne', mul_div_cancel₀ _ hNm2pos.ne'] at this
    exact this
  have hDZ1_pos : (0 : ℚ) < ((D_Z' : ℚ) + 1) := by positivity
  have h2 : (N : ℚ) * (((D_Z' : ℚ) + 1) * ((m : ℚ) * (m : ℚ) * δ)) <
      ((D_Z' : ℚ) + 1) * ((ΔV : ℚ) - ∑ i : Idx, ((rankKerD m s - rankKerD (m - k i) (s - d) : ℕ) : ℚ)) := by
    have := mul_lt_mul_of_pos_left h1 hDZ1_pos
    linarith
  have hlt_DZ' : rhsQ < (D_Z' : ℚ) + 1 := by
    have h1' : rhsQ < (Nat.floor rhsQ : ℚ) + 1 := Nat.lt_floor_add_one rhsQ
    have h2' : ((Nat.floor rhsQ + 1 : ℕ) : ℚ) ≤ (D_Z' : ℚ) := by exact_mod_cast le_max_right _ _
    push_cast at h2'; linarith
  have hDZ_cond : (rankKerD m (s - d) : ℚ) * (D_ZF : ℚ) +
      (q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (ΔV : ℚ) / (N : ℚ) ≤
      ((D_Z' : ℚ) + 1) * ((m : ℚ) * (m : ℚ) * δ) := by
    have hden : (0 : ℚ) < (m : ℚ) * (m : ℚ) * δ := by positivity
    exact (div_le_iff₀ hden).mp hlt_DZ'.le
  have h3 : (N : ℚ) * (rankKerD m (s - d) : ℚ) * (D_ZF : ℚ) +
      (q₀ : ℚ) * (ΔV : ℚ) * ((W / wY : ℕ) : ℚ) ≤
      (N : ℚ) * (((D_Z' : ℚ) + 1) * ((m : ℚ) * (m : ℚ) * δ)) := by
    have := mul_le_mul_of_nonneg_left hDZ_cond hNpos.le
    rw [mul_add, show (N : ℚ) * ((q₀ : ℚ) * ((W / wY : ℕ) : ℚ) * (ΔV : ℚ) / (N : ℚ)) =
      (q₀ : ℚ) * (ΔV : ℚ) * ((W / wY : ℕ) : ℚ) by field_simp [hNpos.ne']] at this
    linarith
  have hcardIdx : Fintype.card Idx = N := BinaryIRSProfile.card_index
  have hrk_le_s : ∀ i : Idx, rankKerD (m - k i) (s - d) ≤ rankKerD m s := fun i =>
    (rankKerD_mono_left (s - d) (Nat.sub_le m (k i))).trans (rankKerD_mono_right m (Nat.sub_le s d))
  have hrk_le_sd : ∀ i : Idx, rankKerD (m - k i) (s - d) ≤ rankKerD m (s - d) := fun i =>
    rankKerD_mono_left (s - d) (Nat.sub_le m (k i))
  have hsum_sd : (∑ i : Idx, (rankKerD (m - k i) (s - d) : ℚ)) ≤ (N : ℚ) * (rankKerD m (s - d) : ℚ) := by
    calc _ ≤ ∑ _i : Idx, (rankKerD m (s - d) : ℚ) := Finset.sum_le_sum fun i _ => by exact_mod_cast hrk_le_sd i
      _ = (Fintype.card Idx : ℚ) * (rankKerD m (s - d) : ℚ) := by simp
      _ = (N : ℚ) * (rankKerD m (s - d) : ℚ) := by rw [hcardIdx]
  have hsum_diff : (∑ i : Idx, ((rankKerD m s - rankKerD (m - k i) (s - d) : ℕ) : ℚ)) =
      (N : ℚ) * (rankKerD m s : ℚ) - ∑ i : Idx, (rankKerD (m - k i) (s - d) : ℚ) := by
    have hterm : ∀ i : Idx, ((rankKerD m s - rankKerD (m - k i) (s - d) : ℕ) : ℚ) =
        (rankKerD m s : ℚ) - (rankKerD (m - k i) (s - d) : ℚ) := fun i => Nat.cast_sub (hrk_le_s i)
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardIdx]
  have hgoalQ : ((Fintype.card Idx * rankKerD m s * (D_Z' + 1) + q₀ * ΔV * (W / wY) : ℕ) : ℚ) <
      ((ΔV * (D_Z' + 1) + (∑ i : Idx, rankKerD (m - k i) (s - d)) * (D_Z' - D_ZF + 1) : ℕ) : ℚ) := by
    rw [hcardIdx]
    push_cast
    rw [Nat.cast_sub hDZ_le]
    have hDZF0 : (0 : ℚ) ≤ (D_ZF : ℚ) := Nat.cast_nonneg _
    have hmul_sd := mul_le_mul_of_nonneg_right hsum_sd hDZF0
    rw [hsum_diff] at h2
    linarith
  exact ⟨D_Z', hDZ_le, hqW_le, hDZ'_le, by exact_mod_cast hgoalQ⟩

lemma sum_v_cast {A : Type*} [CommRing A] {n1 n2 s : ℕ} (h : n1 = n2)
    (v : LocalBasisIdx n1 s → A) :
    ∃ v' : LocalBasisIdx n2 s → A,
      (∑ b : LocalBasisIdx n2 s, locC (v' b) * localBasisElem b.1) =
      ∑ b : LocalBasisIdx n1 s, locC (v b) * localBasisElem b.1 := by
  subst h; exact ⟨v, rfl⟩

/-- **Unified Master Quotient-Surplus → Cap Theorem (`card_le_of_quotient_surplus`):**
Given an irreducible `ker(D)` factor `F = ∑ e, cC (f_coord e) * kerDBasisPoly e.1` of `deg_R = d ∈ {1, 2}`,
`wdeg wY F = W_F`, `wYZ q₀ F ≤ D_ZF`, exact local orders `k : Idx → ℕ`, a strict rational surplus
`(δNum / δDen) < B6407SharpQuotient.vquotLbQ d m s (W_F / wY) - (∑ i, rankDiffQ d m s (k i)) / N`, and a kernel-checked
`CapWitness` `w` (plus `d = 1` & `hG_hi` only when `w.useP64 = true`), concludes:
`(S.card : ℚ) ≤ (w.c1Bkt : ℚ) * (D_ZF : ℚ) + (w.c0Bkt : ℚ)`! -/
theorem gapAt6407 (u₀ u₁ : Idx → Fld) (q₀ W_F m s hiGNum hiGDen : ℕ)
    (hhiGDen : 0 < hiGDen)
    (Φ : Polynomial (Polynomial (Polynomial Fld)))
    (hWΦ : P64Caps.Weighted.weightedSupportDegree Φ wY ≤
      (2 * A * m - 1) + s * (W_F - (wY - 1)))
    (hWF_ge : wY - 1 ≤ W_F)
    (k : Idx → ℕ)
    (hord : ∀ i : Idx, (2 * (m : ℤ)) + (s : ℤ) * (2 * (k i : ℤ) - 1) ≤
      (P64LineOrder.lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) : ℤ))
    (Az : Finset Idx)
    (hG_hi : (hiGDen : ℤ) * ((W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ∑ i ∈ Az, (2 * (k i : ℤ) - 1)) ≤ (hiGNum * N : ℤ)) :
    (P64Caps.Weighted.weightedSupportDegree Φ wY : ℤ) -
      (∑ i ∈ Az, (P64LineOrder.lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) : ℤ)) +
      (2 * (m : ℤ)) * ((Az.card : ℤ) - (A : ℤ)) ≤
      ((s * hiGNum * N) / hiGDen : ℕ) := by
  have hWΦZ : (P64Caps.Weighted.weightedSupportDegree Φ wY : ℤ) ≤
      2 * (A : ℤ) * (m : ℤ) + (s : ℤ) * ((W_F : ℤ) - ((wY - 1 : ℕ) : ℤ)) := by
    have h1 : (P64Caps.Weighted.weightedSupportDegree Φ wY : ℤ) ≤
        ((2 * A * m - 1 : ℕ) : ℤ) + (s : ℤ) * ((W_F - (wY - 1) : ℕ) : ℤ) := by
      exact_mod_cast hWΦ
    have h2 : ((2 * A * m - 1 : ℕ) : ℤ) ≤ 2 * (A : ℤ) * (m : ℤ) := by
      have : 2 * A * m - 1 ≤ 2 * A * m := Nat.sub_le _ _
      exact_mod_cast this
    rw [Nat.cast_sub hWF_ge] at h1
    nlinarith
  have hsum_ord : (2 * (m : ℤ)) * (Az.card : ℤ) + (s : ℤ) * (∑ i ∈ Az, (2 * (k i : ℤ) - 1)) ≤
      ∑ i ∈ Az, (P64LineOrder.lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) : ℤ) := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Az) => hord i
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
    linarith
  set Gz : ℤ := (W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) - ∑ i ∈ Az, (2 * (k i : ℤ) - 1)
  have hlhs_le : (P64Caps.Weighted.weightedSupportDegree Φ wY : ℤ) -
      (∑ i ∈ Az, (P64LineOrder.lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) : ℤ)) +
      (2 * (m : ℤ)) * ((Az.card : ℤ) - (A : ℤ)) ≤ (s : ℤ) * Gz := by
    dsimp [Gz]; linarith
  refine hlhs_le.trans ?_
  by_cases hGz : Gz ≤ 0
  · have h1 : (s : ℤ) * Gz ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg s) hGz
    exact h1.trans (Nat.cast_nonneg _)
  · push Not at hGz
    lift Gz to ℕ using le_of_lt hGz with g hg
    have hmulZ : (hiGDen : ℤ) * ((s * g : ℕ) : ℤ) ≤ ((s * hiGNum * N : ℕ) : ℤ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hG_hi (Nat.cast_nonneg s)
      nlinarith
    have hmulN : hiGDen * (s * g) ≤ s * hiGNum * N := by exact_mod_cast hmulZ
    have hdiv : s * g ≤ (s * hiGNum * N) / hiGDen :=
      (Nat.le_div_iff_mul_le hhiGDen).mpr (by rw [mul_comm]; exact hmulN)
    exact_mod_cast hdiv


theorem card_le_of_quotient_surplus
    (u₀ u₁ : Idx → Fld) {d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen hiGNum hiGDen : ℕ}
    (w : CapWitness)
    (hchk : checkCapWitness d m s cHiNum cHiDen δNum δDen hiGNum hiGDen q₀ w = true)
    (hq₀ : q₀ = 1 ∨ q₀ = 2)
    (hd1 : 1 ≤ d) (hds : d ≤ s) (hm : 0 < m)
    (hcHiD : 0 < cHiDen) (hδNum : 0 < δNum) (hδDen : 0 < δDen) (hhiGD : 0 < hiGDen)
    (hWF_lo : d * (wY - 1) ≤ W_F)
    (hWF_hi : (W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (f_coord : KerDIdx wY W_F d → Polynomial Fld)
    (hirr : Irreducible (liftCRat (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1)))
    (hFdeg : (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1).natDegree = d)
    (hFwdeg : wdeg wY (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) = W_F)
    (hf_wYZ : wYZ q₀ (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) ≤ D_ZF)
    (k : Idx → ℕ)
    (hk_exact : ∀ i : Idx,
      let Fi := ∑ e : KerDIdx wY W_F d, locC (f_coord e) * kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) e.1
      twOrdGE Fi (k i) ∧ (k i < m → ∃ p q, p + q = k i ∧ twCoeff Fi p q ≠ 0))
    (hsurp : (δNum : ℚ) / (δDen : ℚ) <
      B6407SharpQuotient.vquotLbQ d m s ((W_F : ℚ) / (wY : ℚ)) - (∑ i : Idx, rankDiffQ d m s (k i)) / (N : ℚ))
    (S : Finset Fld) (P : Fld → Polynomial Fld) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (hFvan : ∀ z ∈ S, evalContact (evalZContact (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) z) (P z) = 0)
    (hcard : ∀ z ∈ S, A ≤ (Az z).card)
    (hmatch : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q₀ * u₁ i)
    (hbad : ∀ z ∈ S, BadOn6407 u₀ u₁ (Az z))
    (hp64_extra : w.useP64 = true → d = 1 ∧
      ∀ z ∈ S, (hiGDen : ℤ) * ((W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ∑ i ∈ Az z, (2 * (k i : ℤ) - 1)) ≤ (hiGNum * N : ℤ)) :
    (S.card : ℚ) ≤ (w.c1Bkt : ℚ) * (D_ZF : ℚ) + (w.c0Bkt : ℚ) := by
  let Fpoly : ContactPoly (Polynomial Fld) := ∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1
  have hFne : Fpoly ≠ 0 := by
    intro h0; exact hirr.ne_zero (by change liftCRat Fpoly = 0; rw [h0, map_zero])
  -- Cap k at m for interpolation (preserving exactness at k_cap < m and rankDiffQ!)
  let k_cap : Idx → ℕ := fun i => min (k i) m
  have hrk_eq : ∀ i, rankDiffQ d m s (k_cap i) = rankDiffQ d m s (k i) := by
    intro i; unfold rankDiffQ k_cap
    have : m - min (k i) m = m - k i := by omega
    rw [this]
  have hsurp_cap : (δNum : ℚ) / (δDen : ℚ) <
      B6407SharpQuotient.vquotLbQ d m s ((W_F : ℚ) / (wY : ℚ)) - (∑ i : Idx, rankDiffQ d m s (k_cap i)) / (N : ℚ) := by
    simpa only [hrk_eq] using hsurp
  obtain ⟨D_Z', hDZ_le, hqW_le, hDZ'_le, hsurp_int⟩ :=
    choose_DZ'_surplus d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen hm hds hcHiD hδNum hδDen hWF_hi k_cap hsurp_cap
  have hy_deg : ∀ i : Idx, (linePow u₀ u₁ q₀ i).natDegree ≤ q₀ := by
    intro i; unfold linePow
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simp)
  have hk_cap_ex : ∀ i : Idx,
      let Fi := ∑ e : KerDIdx wY W_F d, locC (f_coord e) * kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) e.1
      k_cap i ≤ m ∧ (k_cap i < m → twOrdGE Fi (k_cap i) ∧ ∃ p q, p + q = k_cap i ∧ twCoeff Fi p q ≠ 0) := by
    intro i; dsimp only [k_cap]
    refine ⟨Nat.min_le_right _ _, fun hlt => ?_⟩
    have hkm : k i < m := by omega
    have heq : min (k i) m = k i := Nat.min_eq_left hkm.le
    rw [heq]; exact ⟨(hk_exact i).1, (hk_exact i).2 hkm⟩
  obtain ⟨G, hGne, _, hGdeg, hGwdeg, _, hGZ, hndvd, hGvan, g_coord, v_coord, hG_eq, hlocal⟩ :=
    exists_quotient_contact_interpolant_wtd_any BinaryIRSProfile.domain (linePow u₀ u₁ q₀)
      (by norm_num [wY]) hds hDZ_le hqW_le hy_deg f_coord hf_wYZ hFne hFdeg hFwdeg k_cap hk_cap_ex hsurp_int
  let Φ : Polynomial (Polynomial (Polynomial Fld)) := Polynomial.resultant Fpoly G d s
  have hΦne : Φ ≠ 0 := resultant_ne_zero_of_not_dvd Fpoly G d s hirr hFdeg hd1 hGdeg hGne hndvd
  have hWF_cHi : W_F ≤ ceilDivNat (cHiNum * wY) cHiDen := wf_le_ceilDivNat hcHiD hWF_hi
  have hWΦ_WF : P64Caps.Weighted.weightedSupportDegree Φ wY ≤
      d * (2 * A * m - 1) + s * (W_F - d * (wY - 1)) :=
    weightedSupportDegree_resultant_le Fpoly G wY W_F (2 * A * m - 1) d s (le_of_eq hFwdeg) hGwdeg hWF_lo
  have hWΦ : P64Caps.Weighted.weightedSupportDegree Φ wY ≤
      d * (2 * A * m - 1) + s * (ceilDivNat (cHiNum * wY) cHiDen - d * (wY - 1)) :=
    hWΦ_WF.trans (Nat.add_le_add_left (Nat.mul_le_mul_left s (Nat.sub_le_sub_right hWF_cHi _)) _)
  have hB : Φ.natDegree ≤
      (d * (2 * A * m - 1) + s * (ceilDivNat (cHiNum * wY) cHiDen - d * (wY - 1))) / wY :=
    (natDegree_le_weightedSupportDegree_div Φ wY (by norm_num [wY])).trans (Nat.div_le_div_right hWΦ)
  have hH : ∀ j a, ((Φ.coeff j).coeff a).natDegree ≤ d * D_Z' + s * D_ZF :=
    degZ_resultant_le Fpoly G d s D_ZF D_Z' (natDegree_Z_le_of_wYZ hf_wYZ) hGZ
  have hcurve : ∀ z ∈ S, triEval Φ z (P z) = 0 := by
    intro z hz
    have hGz : evalContact (evalZContact G z) (P z) = 0 := by
      refine hGvan A (by norm_num [A]; omega) z (P z) (hP z hz) (Az z) (hcard z hz) (fun i hi => ?_) (hFvan z hz)
      rw [(hmatch z hz i).mp hi]
      simp [linePow]; ring
    exact triEval_resultant_eq_zero Fpoly G d s (le_of_eq hFdeg) hGdeg (by omega) z (P z) (hFvan z hz) hGz
  refine checkCapWitness_sound u₀ u₁ d m s cHiNum cHiDen δNum δDen hiGNum hiGDen q₀ D_ZF D_Z' w
    hchk hq₀ hDZ'_le Φ hΦne hWΦ hB hH S P Az hP hcurve hcard hmatch hbad ?_
  intro huse z hz
  obtain ⟨hd_eq, hG_hi⟩ := hp64_extra huse
  subst hd_eq
  have hf1_ne : Fpoly.coeff 1 ≠ 0 := by
    rw [← hFdeg, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hFne
  have hWΦ_1 : P64Caps.Weighted.weightedSupportDegree Φ wY ≤ (2 * A * m - 1) + s * (W_F - (wY - 1)) := by
    simpa only [one_mul] using hWΦ_WF
  have hord_k : ∀ i : Idx, (2 * (m : ℤ)) + (s : ℤ) * (2 * (k i : ℤ) - 1) ≤
      (P64LineOrder.lineOrd Φ (BinaryIRSProfile.domain i) (linePow u₀ u₁ q₀ i) : ℤ) := by
    intro i
    have hΦne' : Polynomial.resultant Fpoly (∑ e : KerDIdx wY (2 * A * m - 1) s, cC (g_coord e) * kerDBasisPoly e.1) 1 s ≠ 0 := by
      rwa [← hG_eq]
    have hsub_eq : m - k_cap i = m - k i := by dsimp [k_cap]; omega
    obtain ⟨v_i, hv_sum⟩ := sum_v_cast hsub_eq (v_coord i)
    have hloc_k := hlocal i
    rw [← hv_sum] at hloc_k
    have hord_i := lineOrd_resultant_deg1_ge (by norm_num [wY]) hds (BinaryIRSProfile.domain i)
      (linePow u₀ u₁ q₀ i) f_coord g_coord v_i hf1_ne (hk_exact i).1 hloc_k hΦne'
    dsimp only [Φ]; rw [hG_eq]; exact hord_i
  exact gapAt6407 u₀ u₁ q₀ W_F m s hiGNum hiGDen hhiGD Φ hWΦ_1 (by simpa using hWF_lo) k hord_k (Az z) (hG_hi z hz)

/-! ### Part 4: Free Scalar Root-Count Corollary (`card_le_of_degZ_zero_surplus`) -/

/-- Exact scalar (`deg_Z = 0, dy = 0`) root-count bound from any positive rational surplus! -/
theorem card_le_of_degZ_zero_surplus
    (u : Idx → Fld) {d m s W_F : ℕ}
    (hd1 : 1 ≤ d) (hds : d ≤ s) (hm : 0 < m) (hWF_lo : d * (wY - 1) ≤ W_F)
    (f_coord : KerDIdx wY W_F d → Fld)
    (hirr : Irreducible (liftCRat (∑ e : KerDIdx wY W_F d, cC (Polynomial.C (f_coord e)) * kerDBasisPoly e.1)))
    (hFdeg : (∑ e : KerDIdx wY W_F d, cC (Polynomial.C (f_coord e)) * kerDBasisPoly e.1).natDegree = d)
    (hFwdeg : wdeg wY (∑ e : KerDIdx wY W_F d, cC (Polynomial.C (f_coord e)) * kerDBasisPoly e.1) = W_F)
    (k : Idx → ℕ)
    (hk_exact : ∀ i : Idx,
      let Fi := ∑ e : KerDIdx wY W_F d, locC (Polynomial.C (f_coord e)) * kerDLocalPoly (C (BinaryIRSProfile.domain i)) (C (u i)) e.1
      twOrdGE Fi (k i) ∧ (k i < m → ∃ p q, p + q = k i ∧ twCoeff Fi p q ≠ 0))
    (hsurp : (0 : ℚ) <
      B6407SharpQuotient.vquotLbQ d m s ((W_F : ℚ) / (wY : ℚ)) - (∑ i : Idx, rankDiffQ d m s (k i)) / (N : ℚ))
    (T : Finset (Polynomial Fld))
    (hT : ∀ P ∈ T, P.natDegree ≤ wY ∧
      A ≤ (Finset.univ.filter fun i : Idx => P.eval (BinaryIRSProfile.domain i) = u i).card ∧
      evalContact (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) P = 0) :
    T.card ≤ (d * (2 * A * m - 1) + s * (W_F - d * (wY - 1))) / wY := by
  let fcZ : KerDIdx wY W_F d → Polynomial Fld := fun e => Polynomial.C (f_coord e)
  let Fpoly : ContactPoly (Polynomial Fld) := ∑ e : KerDIdx wY W_F d, cC (fcZ e) * kerDBasisPoly e.1
  have hFne : Fpoly ≠ 0 := fun h0 => hirr.ne_zero (by change liftCRat Fpoly = 0; rw [h0, map_zero])
  have hf_wYZ : wYZ 0 Fpoly ≤ 0 := by
    apply wYZ_sum_kerDBasisPoly_le (by norm_num [wY]) fcZ
    intro e _; simp [fcZ]
  let k_cap : Idx → ℕ := fun i => min (k i) m
  have hrk_eq : ∀ i, rankDiffQ d m s (k_cap i) = rankDiffQ d m s (k i) := by
    intro i; unfold rankDiffQ k_cap
    have : m - min (k i) m = m - k i := by omega
    rw [this]
  have hsurp_int :
      Fintype.card Idx * rankKerD m s * (0 + 1) +
        0 * (varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d)) *
          ((2 * A * m - 1) / wY) <
      (varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d)) * (0 + 1) +
      (∑ i : Idx, rankKerD (m - k_cap i) (s - d)) * (0 - 0 + 1) := by
    have hv_le := vquotLbQ_le_exact_any d m s W_F hm (c := (W_F : ℚ) / (wY : ℚ)) (by
      have hwQ : (wY : ℚ) ≠ 0 := by norm_num [wY]
      rw [div_mul_cancel₀ _ hwQ])
    have hrk_sum : (∑ i : Idx, rankDiffQ d m s (k_cap i)) / (N : ℚ) =
        (∑ i : Idx, ((rankKerD m s - rankKerD (m - k_cap i) (s - d) : ℕ) : ℚ)) / ((N : ℚ) * (m : ℚ) * (m : ℚ)) := by
      unfold rankDiffQ; rw [← Finset.sum_div, div_div]; ring_nf
    have hNm2pos : (0 : ℚ) < (N : ℚ) * (m : ℚ) * (m : ℚ) := by
      have hN : (0 : ℚ) < (N : ℚ) := by norm_num [N]
      have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
      positivity
    have hsurp' : (0 : ℚ) <
        ((varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d) : ℕ) : ℚ) /
          ((N : ℚ) * (m : ℚ) * (m : ℚ)) -
        (∑ i : Idx, ((rankKerD m s - rankKerD (m - k_cap i) (s - d) : ℕ) : ℚ)) /
          ((N : ℚ) * (m : ℚ) * (m : ℚ)) := by
      rw [← hrk_sum]; simp_rw [hrk_eq]; exact lt_of_lt_of_le hsurp (sub_le_sub_right hv_le _)
    have hmul := mul_lt_mul_of_pos_left hsurp' hNm2pos
    rw [mul_zero, mul_sub, mul_div_cancel₀ _ hNm2pos.ne', mul_div_cancel₀ _ hNm2pos.ne'] at hmul
    have hcardIdx : Fintype.card Idx = N := BinaryIRSProfile.card_index
    have hrk_le_s : ∀ i : Idx, rankKerD (m - k_cap i) (s - d) ≤ rankKerD m s := fun i =>
      (rankKerD_mono_left (s - d) (Nat.sub_le m (k_cap i))).trans (rankKerD_mono_right m (Nat.sub_le s d))
    have hsum_diff : (∑ i : Idx, ((rankKerD m s - rankKerD (m - k_cap i) (s - d) : ℕ) : ℚ)) =
        (N : ℚ) * (rankKerD m s : ℚ) - ∑ i : Idx, (rankKerD (m - k_cap i) (s - d) : ℚ) := by
      have hterm : ∀ i : Idx, ((rankKerD m s - rankKerD (m - k_cap i) (s - d) : ℕ) : ℚ) =
          (rankKerD m s : ℚ) - (rankKerD (m - k_cap i) (s - d) : ℚ) := fun i => Nat.cast_sub (hrk_le_s i)
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardIdx]
    rw [hsum_diff] at hmul
    have hgoalQ : ((Fintype.card Idx * rankKerD m s : ℕ) : ℚ) <
        ((varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d) +
          ∑ i : Idx, rankKerD (m - k_cap i) (s - d) : ℕ) : ℚ) := by
      rw [hcardIdx]; push_cast; linarith
    have hnat : Fintype.card Idx * rankKerD m s <
        (varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d)) +
        ∑ i : Idx, rankKerD (m - k_cap i) (s - d) := by exact_mod_cast hgoalQ
    omega
  have hk_cap_ex : ∀ i : Idx,
      let Fi := ∑ e : KerDIdx wY W_F d, locC (fcZ e) * kerDLocalPoly (C (BinaryIRSProfile.domain i)) (C (u i)) e.1
      k_cap i ≤ m ∧ (k_cap i < m → twOrdGE Fi (k_cap i) ∧ ∃ p q, p + q = k_cap i ∧ twCoeff Fi p q ≠ 0) := by
    intro i; dsimp only [k_cap]
    refine ⟨Nat.min_le_right _ _, fun hlt => ?_⟩
    have hkm : k i < m := by omega
    have heq : min (k i) m = k i := Nat.min_eq_left hkm.le
    rw [heq]; exact ⟨(hk_exact i).1, (hk_exact i).2 hkm⟩
  obtain ⟨G, hGne, _, hGdeg, hGwdeg, _, hGZ, hndvd, hGvan, _⟩ :=
    exists_quotient_contact_interpolant_wtd_any BinaryIRSProfile.domain (fun i => Polynomial.C (u i))
      (by norm_num [wY]) hds le_rfl (by simp) (fun i => by simp) fcZ hf_wYZ hFne hFdeg hFwdeg k_cap hk_cap_ex hsurp_int
  have hF0_eq : evalZContact Fpoly 0 = ∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1 := by
    dsimp only [Fpoly, fcZ]; unfold evalZContact; simp only [Polynomial.map_sum, Polynomial.map_mul]
    apply Finset.sum_congr rfl; intro e _
    change evalZContact (cC (Polynomial.C (f_coord e))) 0 * evalZContact (kerDBasisPoly e.1) 0 = _
    rw [evalZContact_cC, evalZContact_kerDBasisPoly, Polynomial.eval_C]
  refine card_common_roots_le_of_resultant Fpoly G wY W_F (2 * A * m - 1) d s (by norm_num [wY])
    hirr hFdeg hd1 hGdeg hGne (le_of_eq hFwdeg) hGwdeg hWF_lo (natDegree_Z_le_of_wYZ hf_wYZ) hGZ hndvd T ?_
  intro P hP
  have ⟨hPdeg, hPcard, hPvan⟩ := hT P hP
  have hPF0 : evalContact (evalZContact Fpoly 0) P = 0 := by rw [hF0_eq]; exact hPvan
  refine ⟨hPF0, hGvan A (by norm_num [A]; omega) 0 P hPdeg
    (Finset.univ.filter fun i : Idx => P.eval (BinaryIRSProfile.domain i) = u i) hPcard ?_ hPF0⟩
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simpa [Polynomial.eval_C] using hi



end B6407QuotBridge
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407QuotBridge

-- merged module Binary6407PointSurplusPart0
section Merged_Binary6407PointSurplusPart0

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

/-!
# Exact Local Orders, Global Resultant Non-Vanishing, & Single-Point Surplus (`B6407PointSurplus`)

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
namespace B6407PointSurplus

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial  B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6401KerD2 B6407FarkasVerifier B6407HybridP64 B6407IntFarkas
open B6407IntSmallCerts
open B6407SmallAlg B6401ResLineOrd B6407QuotBridge B6401ListAndMCA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

/-! ### Part 1: Inverse Local Hom, `exactTwOrd`, & Monotonicity -/

lemma char2_inv_w {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x0 y0 xv yv rv : R) :
    y0 + x0 * rv + (yv + y0 + (xv + x0) * rv) = yv + xv * rv := by
  linear_combination (y0 + x0 * rv) * h2

lemma char2_inv_t {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x0 xv : R) :
    x0 ^ 2 + (xv ^ 2 + x0 ^ 2) = xv ^ 2 := by
  linear_combination x0 ^ 2 * h2

lemma char2_inv_u {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x0 y0 xv yv rv : R) :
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

lemma foldl_min_le_foldl_min {α : Type*} (f g : α → ℕ) (l : List α)
    (hfg : ∀ x ∈ l, f x ≤ g x) (a b : ℕ) (hab : a ≤ b) :
    (l.map f).foldl Nat.min a ≤ (l.map g).foldl Nat.min b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons]
      exact ih (fun y hy => hfg y (List.mem_cons_of_mem _ hy)) _ _
        (min_le_min hab (hfg x List.mem_cons_self))

lemma foldl_min_le_mem {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) (x : α) (hx : x ∈ l) :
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

lemma foldl_map_min_le_mem {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) (x : α) (hx : x ∈ l) :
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

end B6407PointSurplus
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407PointSurplusPart0

-- merged module Binary6407PointSurplusPart1
section Merged_Binary6407PointSurplusPart1

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536

/-!
# Exact Local Orders, Global Resultant Non-Vanishing, & Single-Point Surplus (`B6407PointSurplus`)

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
namespace B6407PointSurplus

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial  B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6401KerD2 B6407FarkasVerifier B6407HybridP64 B6407IntFarkas
open B6407IntSmallCerts
open B6407SmallAlg B6401ResLineOrd B6407QuotBridge B6401ListAndMCA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index


lemma exists_prim_associated_ratFunc_gen {K : Type*} [Field K]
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

theorem resY_f0_f1_ne_zero_of_irred_deg1_aux {K : Type*} [Field K]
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

theorem exists_t_resY_ne_zero_of_irred_deg2_aux {K : Type*} [Field K]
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


end B6407PointSurplus
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407PointSurplusPart1
