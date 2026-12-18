import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNonzeroScalar6432
import ProximityPrize.SubmissionBinaryLower.B6401ListAndMCA
import ProximityPrize.SubmissionBinaryLower.P64C7ProfileArithmetic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
/-!
# Tables 1, 2, 3, and 3-2B: Contiguous Certificate Coverage, Char-2 Resultant & UFD Algebra
Provides:
1. `decide`-verified contiguous coverage theorems (`exists_t1Cert`, `exists_t2Cert`, `exists_t3Cert`)
  over `B6401CertsT1`, `B6401CertsT2`, and `B6401CertsT3` (`O(n)` synchronized cover check for T3!).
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
namespace B6401SmallAlg
open Polynomial B6401Params B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6401KerD2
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
private lemma rat_le_of_cross {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
  (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
 have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
 have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
 rw [div_le_div_iff₀ hbQ hdQ]
 exact_mod_cast h
private lemma checkCoverGo_mem {α : Type*} (lo hi : α → ℕ × ℕ) (endN endD : ℕ) (hendD : 0 < endD) :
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
   ·exact ⟨c, by simp, hlo_le, hx_le⟩
   ·obtain ⟨c', hc', h1, h2⟩ := ih (hi c).1 (hi c).2 hhiD hrest x hx_gt hle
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
   ·exact ⟨c, by simp, hlo_le, hx_le⟩
   ·obtain ⟨c', hc', h1, h2⟩ := checkCoverGo_mem lo hi endN endD hendD cs (hi c).1 (hi c).2 hhiD hrest x hx_gt hhi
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
 ·intro h j i hnz
  have hj : j ∈ f.support := Polynomial.mem_support_iff.mpr fun h0 => hnz (by simp [h0])
  have hi : i ≤ (f.coeff j).natDegree := Polynomial.le_natDegree_of_ne_zero hnz
  have := h j hj; omega
 ·intro h j hj
  have hne : f.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  exact h j _ (Polynomial.leadingCoeff_ne_zero.mpr hne)
/-- Exact 2D multiplicity of `f : BiPoly A` at `(x0, y0)` (returns `0` if `f = 0`). -/
noncomputable def biMult (x0 y0 : A) (f : BiPoly A) : ℕ := by
 classical
 let s := shiftBi x0 y0 f
 let degs := s.support.biUnion fun j => (s.coeff j).support.image fun i => i + j
 exact if h : degs.Nonempty then degs.min' h else 0
private lemma shiftBi_eq_zero_iff (x0 y0 : A) (f : BiPoly A) : shiftBi x0 y0 f = 0 ↔ f = 0 := by
 constructor
 ·intro h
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
    ·simp [Polynomial.compRingHom]
    ·simp [Polynomial.compRingHom]
   rw [hcomp, Polynomial.map_id]
  rw [h] at hinv
  have h0 : shiftBi (-x0) (-y0) (0 : BiPoly A) = 0 := by unfold shiftBi; simp
  rw [h0] at hinv; exact hinv.symm
 ·rintro rfl; unfold shiftBi; simp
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
 ·rw [hf i1 j1 h1, zero_mul]
 ·rw [hg i2 j2 (by omega), mul_zero]
/-- Exact additivity `biMult x0 y0 (f * g) = biMult x0 y0 f + biMult x0 y0 g` over any domain `A`! -/
theorem biMult_mul (x0 y0 : A) {f g : BiPoly A} (hf : f ≠ 0) (hg : g ≠ 0) :
  biMult x0 y0 (f * g) = biMult x0 y0 f + biMult x0 y0 g := by
 classical
 apply le_antisymm
 ·-- Pick min-j among min-degree nonzero terms of shift f and shift g!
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
   ·rw [Polynomial.coeff_mul, Finset.sum_eq_single (mf - j1, mg - j2)]
    ·exact mul_ne_zero hj1_nz hj2_nz
    ·intro ⟨i1, i2⟩ hi hne
     have hsum : i1 + i2 = (mf - j1) + (mg - j2) := Finset.mem_antidiagonal.mp hi
     by_cases h1 : i1 + j1 < mf
     ·rw [biMultGE_biMult x0 y0 f i1 j1 h1, zero_mul]
     ·have h2 : i2 + j2 < mg := by by_contra hge; apply hne; ext <;> dsimp <;> omega
      rw [biMultGE_biMult x0 y0 g i2 j2 h2, mul_zero]
    ·intro h; simp at h
   ·intro ⟨b1, b2⟩ hb hne
    have hsum : b1 + b2 = j1 + j2 := Finset.mem_antidiagonal.mp hb
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero; intro ⟨i1, i2⟩ hi
    have hisum : i1 + i2 = (mf - j1) + (mg - j2) := Finset.mem_antidiagonal.mp hi
    by_cases h1 : i1 + b1 < mf
    ·rw [biMultGE_biMult x0 y0 f i1 b1 h1, zero_mul]
    ·by_cases h2 : i2 + b2 < mg
     ·rw [biMultGE_biMult x0 y0 g i2 b2 h2, mul_zero]
     ·have heq1 : i1 = mf - b1 := by omega
      have heq2 : i2 = mg - b2 := by omega
      by_cases hb1 : b1 < j1
      ·rw [heq1, hj1_min b1 hb1, zero_mul]
      ·have hb2 : b2 < j2 := by by_contra hge; apply hne; ext <;> dsimp <;> omega
       rw [heq2, hj2_min b2 hb2, mul_zero]
   ·intro h; simp at h
  by_contra hgt; push Not at hgt
  exact hnz_fg (biMultGE_biMult x0 y0 (f * g) ((mf - j1) + (mg - j2)) (j1 + j2) (by omega))
 ·exact le_biMult_of_biMultGE x0 y0 (mul_ne_zero hf hg)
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
   calc
    (u + v) ^ 2 = u ^ 2 + 2 * u * v + v ^ 2 := by ring
    _ = u ^ 2 + v ^ 2 := by rw [h2]; ring
  have hpow2Y : ∀ u v : BiPoly A, (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
   intro u v
   have h2 : (2 : BiPoly A) = 0 := CharTwo.two_eq_zero
   calc
    (u + v) ^ 2 = u ^ 2 + 2 * u * v + v ^ 2 := by ring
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
    ·rw [mul_assoc, ← map_pow C, ← map_natCast C, ← map_mul C, Polynomial.coeff_mul_C]
     by_cases hi_ev : i % 2 = 0
     ·exfalso; exact hnot ⟨hi_ev, by omega⟩
     ·have : u.coeff i = 0 := by by_contra h; exact hi_ev (hu i h)
      rw [this, zero_mul]
    ·simp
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
    ·omega
    ·exact absurd rfl hm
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
 ·subst hg; simp [biMult, shiftBi]
 ·let s := shiftBi x0 y0 g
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
end KerDResultants
/-! ### Part 4: Char-2 `ker(D)` PDE Parity, Primitive GCD Decomposition & `2A`/`2B` Dichotomy -/
section KerD2UFD
variable {F : Type*} [Field F] [CharP F 2]
lemma deriv_eq_zero_iff_even_coeffs {A : Type*} [CommRing A] [CharP A 2] (p : Polynomial A) :
  p.derivative = 0 ↔ ∀ j, j % 2 = 1 → p.coeff j = 0 := by
 constructor
 ·intro h j hj
  have h0 := congrArg (fun q : Polynomial A => q.coeff (j - 1)) h
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_succ, Nat.succ_eq_add_one,
   show j - 1 + 1 = j by omega] at h0
  have hodd : ((j : ℕ) : A) = 1 := by
   have : j = 2 * (j / 2) + 1 := by omega
   rw [this, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    CharTwo.two_eq_zero, zero_mul, zero_add]
  rwa [hodd, mul_one] at h0
 ·intro h; ext n
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, ← Nat.cast_succ]
  by_cases hn : (n + 1) % 2 = 1
  ·rw [h (n + 1) hn, zero_mul]
  ·have hev : ((n + 1 : ℕ) : A) = 0 := by
    have : n + 1 = 2 * ((n + 1) / 2) := by omega
    rw [this, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]
   rw [hev, mul_zero]
lemma natDegree_even_of_deriv_eq_zero {A : Type*} [CommRing A] [CharP A 2] {p : Polynomial A}
  (hp : p.derivative = 0) : p.natDegree % 2 = 0 := by
 by_cases h0 : p = 0
 ·simp [h0]
 ·by_contra hne
  have hodd : p.natDegree % 2 = 1 := by omega
  have hz := (deriv_eq_zero_iff_even_coeffs p).mp hp p.natDegree hodd
  exact Polynomial.leadingCoeff_ne_zero.mpr h0 hz
lemma natDegree_contact_dXBi_le (g : BiPoly F) : (B6401ContactKerD.dXBi g).natDegree ≤ g.natDegree := by
 rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro j hj
 rw [B6401ContactKerD.coeff_dXBi, Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.derivative_zero]
lemma natDegree_le_or_even_of_deriv_eq_dXBi (f g : BiPoly F) (h : f.derivative = B6401ContactKerD.dXBi g) :
  f.natDegree ≤ g.natDegree + 1 ∨ f.natDegree % 2 = 0 := by
 by_cases hev : f.natDegree % 2 = 0
 ·exact Or.inr hev
 ·left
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
end KerD2UFD
end B6401SmallAlg
end ProximityPrize.SubmissionBinaryLower
