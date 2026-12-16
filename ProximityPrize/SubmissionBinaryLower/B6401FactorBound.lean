import ProximityPrize.SubmissionBinaryLower.B6401PointSurplus
import ProximityPrize.SubmissionBinaryLower.B6401Table4Common
import Mathlib.Tactic

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 2048

/-!
# Single-Factor Line Bounds (`deg_R = 1`, `deg_R = 2`) and `ScalarListBound 10000000`

Connects all 4 certificate tables (Tables 1, 2, 3/2A/2B via `B6401PointSurplus`, and all 120
Table 4 branches via `B6401Table4Common` / `B6401Table4NonK` / `B6401Table4K`) to the unified
quotient-surplus bridge (`B6401QuotBridge`):
1. `baseT4Rows_transport` and `table4_surplus_from_bucket`: exact transport of Table 4 feasible
   vectors from `[T4_START, T4_END]` into any matched grid bin/bucket (`SINGLE` or `STD5`).
2. `deg1_factor_card_le`: unified `deg_R = 1` line bound for `q₀ ∈ {1, 2}` covering both Table 1
   and all 120 Table 4 branches (including global `3 × 3` matrix syzygy and `U_Z(z, X, P z) = 0`
   escape via `card_le_of_biPoly_pow`).
3. `deg2_factor_card_le`: unified `deg_R = 2, f1 ≠ 0` line bound (`q₀ = 1`) covering Tables 2, 3,
   2A, 2B.
4. `evalContact_contactDeriv`: char-2 chain rule `evalContact (contactDeriv F) P = (evalContact F P).derivative`.
5. `scalarListBound_6401`: `ScalarListBound 10000000` via `dy = 0, D_ZF = 0` interpolation and
   `card_le_of_degZ_zero_surplus`.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6401FactorBound

open Polynomial B6401Params B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6401KerD2 B6401FarkasVerifier B6401HybridP64 B6401IntFarkas
open B6401SmallAlg B6401ResLineOrd B6401QuotBridge B6401PointSurplus
open B6401Table4Common B6401ListAndMCA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

/-! ### Part 0: Small Kernel Checks & Numeric Helpers -/

lemma dXBi_zero {F : Type*} [CommRing F] : dXBi (0 : BiPoly F) = 0 := by
  apply Polynomial.ext; intro j; simp [coeff_dXBi]

lemma wdegBi_ge_natDegree_mul {F : Type*} [Field F] (wY : ℕ) (f : BiPoly F) (hf : f ≠ 0) :
    f.natDegree * wY ≤ wdegBi wY f := by
  have hj : f.natDegree ∈ f.support := Polynomial.mem_support_iff.mpr (by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hf)
  exact (Nat.le_add_left _ _).trans
    (Finset.le_sup (f := fun j => (f.coeff j).natDegree + j * wY) hj)

lemma wdegBiDom_ge_natDegree_mul {A : Type*} [CommRing A] (wY : ℕ) (f : BiPoly A) (hf : f ≠ 0) :
    f.natDegree * wY ≤ wdegBiDom wY f := by
  have hj : f.natDegree ∈ f.support := Polynomial.mem_support_iff.mpr (by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hf)
  exact (Nat.le_add_left _ _).trans
    (Finset.le_sup (f := fun j => (f.coeff j).natDegree + j * wY) hj)

lemma wdegBiDom_coeff_le_of_wdeg {A : Type*} [CommRing A] [IsDomain A] {wY W : ℕ} {Fpoly : ContactPoly A}
    (hW : wdeg wY Fpoly ≤ W) (k : ℕ) (hne : Fpoly.coeff k ≠ 0) :
    wdegBiDom wY (Fpoly.coeff k) + k * (wY - 1) ≤ W := by
  have hsupp : (Fpoly.coeff k).support.Nonempty := Polynomial.support_nonempty.mpr hne
  have hle : wdegBiDom wY (Fpoly.coeff k) ≤ W - k * (wY - 1) := by
    rw [wdegBiDom_le_iff]; intro j i hnz
    have := (wdeg_le_iff wY W Fpoly).mp hW k j i hnz; omega
  have hkw : k * (wY - 1) ≤ W := by
    obtain ⟨j, hj⟩ := hsupp
    have hne_j : (Fpoly.coeff k).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have := (wdeg_le_iff wY W Fpoly).mp hW k j _ (Polynomial.leadingCoeff_ne_zero.mpr hne_j)
    omega
  omega

lemma wdegBiDom_le_of_wdeg_coeff {A : Type*} [CommRing A] [IsDomain A] {wY W : ℕ} {Fpoly : ContactPoly A}
    (hW : wdeg wY Fpoly ≤ W) (k : ℕ) :
    wdegBiDom wY (Fpoly.coeff k) ≤ W - k * (wY - 1) := by
  rw [wdegBiDom_le_iff]; intro j i hnz
  have := (wdeg_le_iff wY W Fpoly).mp hW k j i hnz; omega

lemma checkCapWitness_d2_no_p64 {m s cHiNum cHiDen δNum δDen hiGNum hiGDen q₀ : ℕ} {w : CapWitness}
    (h : checkCapWitness 2 m s cHiNum cHiDen δNum δDen hiGNum hiGDen q₀ w = true) :
    w.useP64 = false := by
  cases hu : w.useP64
  · rfl
  · exfalso
    unfold checkCapWitness at h
    by_cases hbad : (m == 0 || s < 2 || cHiDen == 0 || δNum == 0 || δDen == 0 || hiGDen == 0) = true
    · simp only [hbad, ↓reduceIte] at h; cases h
    · simp only [hbad, hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      have hs := h.1
      unfold checkSideP64 at hs
      simp at hs

lemma evalContact_contactDeriv {F : Type*} [Field F] [CharP F 2]
    (Q : ContactPoly F) (P : Polynomial F) :
    evalContact (contactDeriv Q) P = (evalContact Q P).derivative := by
  have h2P : ∀ f : Polynomial F, f + f = 0 := CharTwo.add_self_eq_zero
  have hddP : P.derivative.derivative = 0 := by
    ext n
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, Polynomial.coeff_zero]
    have hmul : ((n : F) + 1) * ((n : F) + 1 + 1) = 0 := by
      have h2F : (2 : F) = 0 := CharTwo.two_eq_zero
      by_cases hev : n % 2 = 0
      · have : ((n + 2 : ℕ) : F) = 0 := by
          have hdiv : n + 2 = 2 * ((n + 2) / 2) := by omega
          calc ((n + 2 : ℕ) : F) = ((2 * ((n + 2) / 2) : ℕ) : F) := congrArg Nat.cast hdiv
            _ = (2 : F) * (((n + 2) / 2 : ℕ) : F) := by push_cast; rfl
            _ = 0 := by rw [h2F, zero_mul]
        have hrew : (n : F) + 1 + 1 = ((n + 2 : ℕ) : F) := by push_cast; ring
        rw [hrew, this, mul_zero]
      · have : ((n + 1 : ℕ) : F) = 0 := by
          have hdiv : n + 1 = 2 * ((n + 1) / 2) := by omega
          calc ((n + 1 : ℕ) : F) = ((2 * ((n + 1) / 2) : ℕ) : F) := congrArg Nat.cast hdiv
            _ = (2 : F) * (((n + 1) / 2 : ℕ) : F) := by push_cast; rfl
            _ = 0 := by rw [h2F, zero_mul]
        have hrew : (n : F) + 1 = ((n + 1 : ℕ) : F) := by push_cast; ring
        rw [hrew, this, zero_mul]
    calc P.coeff (n + 1 + 1) * (((n + 1 : ℕ) : F) + 1) * ((n : F) + 1)
        = P.coeff (n + 1 + 1) * (((n : F) + 1) * ((n : F) + 1 + 1)) := by push_cast; ring
      _ = 0 := by rw [hmul, mul_zero]
  have hbi : ∀ g : BiPoly F, (dXBi g).eval P + P.derivative * g.derivative.eval P = (g.eval P).derivative := by
    intro g
    induction g using Polynomial.induction_on' with
    | add a b ha hb =>
        rw [dXBi_add, Polynomial.derivative_add, Polynomial.eval_add, Polynomial.eval_add,
          Polynomial.eval_add, Polynomial.derivative_add, ← ha, ← hb]
        ring
    | monomial j p =>
        have hdX : dXBi (Polynomial.monomial j p) = Polynomial.monomial j p.derivative := by
          apply Polynomial.ext; intro m
          rw [coeff_dXBi, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
          simp only [Finsupp.single_apply]; split_ifs <;> simp
        rw [hdX, Polynomial.derivative_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial,
          Polynomial.eval_monomial, Polynomial.derivative_mul, Polynomial.derivative_pow]
        cases j with
        | zero => simp
        | succ j' =>
            simp only [Nat.succ_sub_one, nsmul_eq_mul, Nat.cast_succ, map_add, map_one, map_natCast]
            ring
  induction Q using Polynomial.induction_on' with
  | add A B hA hB =>
      rw [contactDeriv_add, evalContact_add, evalContact_add, Polynomial.derivative_add, hA, hB]
  | monomial k g =>
      have hcd : contactDeriv (Polynomial.monomial k g) =
          Polynomial.monomial k (dXBi g) + Polynomial.monomial (k + 1) g.derivative := by
        apply Polynomial.ext; intro m
        rw [coeff_contactDeriv, Polynomial.coeff_add]
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
        cases m with
        | zero => simp only [↓reduceIte, add_zero, Nat.succ_ne_zero]; split_ifs <;> simp [dXBi_zero]
        | succ m' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.succ.injEq]
            split_ifs <;> simp [dXBi_zero]
      have hev_mon : ∀ (m : ℕ) (h : BiPoly F),
          evalContact (Polynomial.monomial m h) P = h.eval P * P.derivative ^ m := fun m h => by
        unfold evalContact
        rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.coe_evalRingHom]
      rw [hcd, evalContact_add, hev_mon, hev_mon, hev_mon, Polynomial.derivative_mul,
        Polynomial.derivative_pow, hddP, mul_zero, mul_zero, add_zero, ← hbi g]
      rw [pow_succ]; ring



lemma card_le_of_biPoly_pow_deg2_bound {B D_ZF : ℕ} (hB : B ≤ 24) (hDZ : D_ZF ≤ 3850) :
    max (D_ZF : ℚ) (arklibBoundPowQ 1 B D_ZF) ≤ (4000000000000 : ℚ) := by
  have hBQ : (B : ℚ) ≤ 24 := by exact_mod_cast hB
  have hB0 : (0 : ℚ) ≤ (B : ℚ) := Nat.cast_nonneg B
  have hDZQ : (D_ZF : ℚ) ≤ 3850 := by exact_mod_cast hDZ
  have hDZ0 : (0 : ℚ) ≤ (D_ZF : ℚ) := Nat.cast_nonneg D_ZF
  apply max_le
  · linarith
  · unfold arklibBoundPowQ
    have hsub0 : B - (2 * wY + 1) = 0 := by norm_num [wY]; omega
    rw [hsub0, Nat.cast_zero]
    have hmul : (B : ℚ) * (D_ZF : ℚ) ≤ 24 * 3850 :=
      mul_le_mul hBQ hDZQ hDZ0 (by norm_num)
    norm_num [N, wY, A]
    ring_nf at hmul ⊢
    linarith [hmul, hBQ, hDZ0]

/-- Table 4 exact integer gap `G_z = W_F - (wY - 1) - (a1 + 3 a2 + 5 a3) + a0`. -/
def G_val (W_F : ℕ) (k : Idx → ℕ) (Az : Finset Idx) : ℤ :=
  (W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
    (((Az.filter fun i => k i = 1).card + 3 * (Az.filter fun i => k i = 2).card +
      5 * (Az.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) +
    ((Az.filter fun i => k i = 0).card : ℤ)

lemma G_val_eq_D (D : KerD45Data) :
    G_val D.W_F D.k D.Az = (D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
      ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ) := by
  have hfc : ∀ {P : Idx → Prop} (i1 i2 : DecidablePred P),
      (@Finset.filter Idx P i1 D.Az).card = (@Finset.filter Idx P i2 D.Az).card :=
    fun _ _ => congrArg Finset.card (by ext i; simp only [Finset.mem_filter])
  have ha0 : (D.Az.filter fun i => D.k i = 0).card = D.a0 := by unfold KerD45Data.a0; exact hfc _ _
  have ha1 : (D.Az.filter fun i => D.k i = 1).card = D.a1 := by unfold KerD45Data.a1; exact hfc _ _
  have ha2 : (D.Az.filter fun i => D.k i = 2).card = D.a2 := by unfold KerD45Data.a2; exact hfc _ _
  have ha3 : (D.Az.filter fun i => 3 ≤ D.k i).card = D.a3 := by unfold KerD45Data.a3; exact hfc _ _
  unfold G_val
  rw [ha0, ha1, ha2, ha3]

lemma G_val_nonneg (D : KerD45Data) : 0 ≤ G_val D.W_F D.k D.Az := by
  rw [G_val_eq_D]
  have h1 := D.a1_3a2_5a3_le
  have h2 := D.hWF_lo
  have hw : 1 ≤ wY := by norm_num [wY]
  omega

lemma sum_2k_sub_1_le_G_val (W_F : ℕ) (k : Idx → ℕ) (Az : Finset Idx) :
    (W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) - ∑ i ∈ Az, (2 * (k i : ℤ) - 1) ≤ G_val W_F k Az := by
  unfold G_val
  have hsum :
      (((Az.filter fun i => k i = 1).card + 3 * (Az.filter fun i => k i = 2).card +
        5 * (Az.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((Az.filter fun i => k i = 0).card : ℤ) ≤ ∑ i ∈ Az, (2 * (k i : ℤ) - 1) := by
    have hrew :
        (((Az.filter fun i => k i = 1).card + 3 * (Az.filter fun i => k i = 2).card +
          5 * (Az.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
        ((Az.filter fun i => k i = 0).card : ℤ) =
        ∑ i ∈ Az, ((if k i = 1 then (1 : ℤ) else 0) + (if k i = 2 then 3 else 0) +
          (if 3 ≤ k i then 5 else 0) - (if k i = 0 then 1 else 0)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
      push_cast; ring
    rw [hrew]
    apply Finset.sum_le_sum; intro i _; split_ifs <;> omega
  omega

/-! ### Part 2: Global `Z`-Specialization & Table 4 Syzygy Helpers -/

lemma card_evalZ_poly_eq_zero_le (P : Polynomial (Polynomial Fld)) {H : ℕ}
    (hP : P ≠ 0) (hH : ∀ a, (P.coeff a).natDegree ≤ H) (S : Finset Fld) :
    (S.filter fun z => P.map (Polynomial.evalRingHom z) = 0).card ≤ H := by
  classical
  have hex : ∃ a, P.coeff a ≠ 0 := by
    by_contra hall; push Not at hall; apply hP; apply Polynomial.ext; intro a; exact hall a
  obtain ⟨a, ha⟩ := hex
  let q := P.coeff a
  have hsub : (S.filter fun z => P.map (Polynomial.evalRingHom z) = 0) ⊆ q.roots.toFinset := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ha, Polynomial.IsRoot.def]
    have h0 := congrArg (fun r : Polynomial Fld => r.coeff a) hz.2
    simpa [q] using h0
  calc (S.filter fun z => P.map (Polynomial.evalRingHom z) = 0).card
      ≤ q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := Polynomial.card_roots' q
    _ ≤ H := hH a

lemma card_evalZBiPoly_good_deg_le (G : BiPoly (Polynomial Fld)) {H : ℕ}
    (hG : G ≠ 0) (hH : ∀ j a, ((G.coeff j).coeff a).natDegree ≤ H) (S : Finset Fld) :
    (S.filter fun z => ¬ (evalZBiPoly G z ≠ 0 ∧ (evalZBiPoly G z).natDegree = G.natDegree)).card ≤ H := by
  classical
  have hlc : G.coeff G.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hG
  have hsub : (S.filter fun z => ¬ (evalZBiPoly G z ≠ 0 ∧ (evalZBiPoly G z).natDegree = G.natDegree)) ⊆
      S.filter fun z => (G.coeff G.natDegree).map (Polynomial.evalRingHom z) = 0 := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    by_contra hnz
    apply hz.2
    have hcoeff : (evalZBiPoly G z).coeff G.natDegree ≠ 0 := by simpa [evalZBiPoly] using hnz
    refine ⟨fun h0 => hcoeff (by simp [h0]), le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero hcoeff)⟩
  exact (Finset.card_le_card hsub).trans (card_evalZ_poly_eq_zero_le _ hlc (fun a => hH G.natDegree a) S)

lemma card_evalZBiPoly_natDegree_lt_le (G : BiPoly (Polynomial Fld)) {H : ℕ}
    (hG : G ≠ 0) (hH : ∀ j a, ((G.coeff j).coeff a).natDegree ≤ H) (S : Finset Fld) :
    (S.filter fun z => (evalZBiPoly G z).natDegree ≠ G.natDegree).card ≤ H := by
  classical
  refine (Finset.card_le_card fun z hz => ?_).trans (card_evalZBiPoly_good_deg_le G hG hH S)
  rw [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, fun h => hz.2 h.2⟩

lemma degZ_mul_poly_le {A B : Polynomial (Polynomial Fld)} {DA DB : ℕ}
    (hA : ∀ a, (A.coeff a).natDegree ≤ DA) (hB : ∀ a, (B.coeff a).natDegree ≤ DB) (a : ℕ) :
    ((A * B).coeff a).natDegree ≤ DA + DB := by
  rw [Polynomial.coeff_mul]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x _ => ?_)
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hA x.1) (hB x.2))

lemma degZ_prod_poly_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial Fld)) (D : ℕ)
    (hf : ∀ i ∈ s, ∀ a, ((f i).coeff a).natDegree ≤ D) (a : ℕ) :
    ((∏ i ∈ s, f i).coeff a).natDegree ≤ s.card * D := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
      simp only [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, zero_mul]
      split_ifs <;> simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_one_mul]
      have h1 := degZ_mul_poly_le (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) a
      omega

lemma degZ_resultant_biPoly_le (f g : BiPoly (Polynomial Fld)) (df dg D : ℕ)
    (hf : ∀ j a, ((f.coeff j).coeff a).natDegree ≤ D)
    (hg : ∀ j a, ((g.coeff j).coeff a).natDegree ≤ D) (a : ℕ) :
    ((Polynomial.resultant f g df dg).coeff a).natDegree ≤ (df + dg) * D :=
  B6401PointSurplus.degZ_resultant_biPoly_le f g df dg D hf hg a

lemma resultant_54_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {f0 f1 : Polynomial R} (hd0 : f0.natDegree ≤ 5) (hd1 : f1.natDegree = 4)
    (hf1 : f1 ≠ 0) (hres : Polynomial.resultant f0 f1 f0.natDegree 4 ≠ 0) :
    Polynomial.resultant f0 f1 5 4 ≠ 0 := by
  have h5 : f0.natDegree + (5 - f0.natDegree) = 5 := Nat.add_sub_of_le hd0
  rw [← h5, Polynomial.resultant_add_left_deg f0 f1 f0.natDegree 4 (5 - f0.natDegree) le_rfl]
  have hlc : f1.coeff 4 ≠ 0 := by rw [← hd1, Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hf1
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hlc)) hres
  have : ((-1 : R) ^ (4 * (5 - f0.natDegree))) = 1 := by
    rw [pow_mul]; norm_num
  rw [this]; exact one_ne_zero

/-- Global `T`-polynomials `(P_j^Z, C_j^Z, B_j^Z)` in `Fld[Z][T]` for a Table 4 factor. -/
noncomputable def PjZ {W_F : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld) (j : Fin 3) :
    Polynomial (Polynomial Fld) :=
  ∑ e : KerDIdx wY W_F 1,
    if e.1.1 = 0 ∧ e.1.2.1 = 0 ∧ e.1.2.2.1 = j.val then Polynomial.monomial e.1.2.2.2 (f_coord e) else 0

noncomputable def CjZ {W_F : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld) (j : Fin 3) :
    Polynomial (Polynomial Fld) :=
  ∑ e : KerDIdx wY W_F 1,
    if e.1.1 = 1 ∧ e.1.2.1 = 0 ∧ e.1.2.2.1 = j.val then Polynomial.monomial e.1.2.2.2 (f_coord e) else 0

noncomputable def BjZ {W_F : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld) (j : Fin 3) :
    Polynomial (Polynomial Fld) :=
  ∑ e : KerDIdx wY W_F 1,
    if e.1.1 = 0 ∧ e.1.2.1 = 1 ∧ e.1.2.2.1 = j.val then Polynomial.monomial e.1.2.2.2 (f_coord e) else 0

lemma map_PjZ {W_F : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld) (j : Fin 3) (z : Fld)
    (D : KerD45Data) (hWF : D.W_F = W_F)
    (hfc : ∀ e : KerDIdx wY W_F 1, (f_coord e).eval z = D.f_coord ⟨e.1, hWF ▸ e.2⟩) :
    (PjZ f_coord j).map (Polynomial.evalRingHom z) = D.Pj j := by
  subst hWF
  unfold PjZ KerD45Data.Pj
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl; intro e _
  split_ifs
  · rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, hfc e]
  · rw [Polynomial.map_zero]

lemma map_CjZ {W_F : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld) (j : Fin 3) (z : Fld)
    (D : KerD45Data) (hWF : D.W_F = W_F)
    (hfc : ∀ e : KerDIdx wY W_F 1, (f_coord e).eval z = D.f_coord ⟨e.1, hWF ▸ e.2⟩) :
    (CjZ f_coord j).map (Polynomial.evalRingHom z) = D.Cj j := by
  subst hWF
  unfold CjZ KerD45Data.Cj
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl; intro e _
  split_ifs
  · rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, hfc e]
  · rw [Polynomial.map_zero]

lemma map_BjZ {W_F : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld) (j : Fin 3) (z : Fld)
    (D : KerD45Data) (hWF : D.W_F = W_F)
    (hfc : ∀ e : KerDIdx wY W_F 1, (f_coord e).eval z = D.f_coord ⟨e.1, hWF ▸ e.2⟩) :
    (BjZ f_coord j).map (Polynomial.evalRingHom z) = D.Bj j := by
  subst hWF
  unfold BjZ KerD45Data.Bj
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl; intro e _
  split_ifs
  · rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, hfc e]
  · rw [Polynomial.map_zero]

lemma degZ_PjZ_le {W_F D_ZF : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld)
    (hfc : ∀ e, (f_coord e).natDegree ≤ D_ZF) (j : Fin 3) (a : ℕ) :
    ((PjZ f_coord j).coeff a).natDegree ≤ D_ZF := by
  unfold PjZ; rw [finset_sum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => ?_)
  dsimp only [Function.comp_apply]
  split_ifs
  · simp only [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs <;> simp [hfc e]
  · simp

lemma degZ_CjZ_le {W_F D_ZF : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld)
    (hfc : ∀ e, (f_coord e).natDegree ≤ D_ZF) (j : Fin 3) (a : ℕ) :
    ((CjZ f_coord j).coeff a).natDegree ≤ D_ZF := by
  unfold CjZ; rw [finset_sum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => ?_)
  dsimp only [Function.comp_apply]
  split_ifs
  · simp only [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs <;> simp [hfc e]
  · simp

lemma degZ_BjZ_le {W_F D_ZF : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld)
    (hfc : ∀ e, (f_coord e).natDegree ≤ D_ZF) (j : Fin 3) (a : ℕ) :
    ((BjZ f_coord j).coeff a).natDegree ≤ D_ZF := by
  unfold BjZ; rw [finset_sum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e _ => ?_)
  dsimp only [Function.comp_apply]
  split_ifs
  · simp only [Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs <;> simp [hfc e]
  · simp

/-- Elementary `2 × 2` minor proportionality lemma in characteristic 2:
two kernel vectors of a `2 × 3` matrix whose `(1, 2)` minor is nonzero are proportional. -/
private lemma syzygy_prop_of_minor_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]
    {P1 C1 B1 P2 C2 B2 p1 c1 b1 p2 c2 b2 : R}
    (h11 : p1 * P1 + c1 * C1 + b1 * B1 = 0) (h12 : p1 * P2 + c1 * C2 + b1 * B2 = 0)
    (h21 : p2 * P1 + c2 * C1 + b2 * B1 = 0) (h22 : p2 * P2 + c2 * C2 + b2 * B2 = 0)
    (hΔ : C1 * B2 + C2 * B1 ≠ 0) :
    p1 * c2 = p2 * c1 ∧ p1 * b2 = p2 * b1 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  have hc1 : c1 * (C1 * B2 + C2 * B1) = p1 * (P1 * B2 + P2 * B1) := by
    linear_combination B2 * h11 + B1 * h12 - (p1 * (P1 * B2 + P2 * B1) + b1 * B1 * B2) * h2
  have hc2 : c2 * (C1 * B2 + C2 * B1) = p2 * (P1 * B2 + P2 * B1) := by
    linear_combination B2 * h21 + B1 * h22 - (p2 * (P1 * B2 + P2 * B1) + b2 * B1 * B2) * h2
  have hb1 : b1 * (C1 * B2 + C2 * B1) = p1 * (P1 * C2 + P2 * C1) := by
    linear_combination C2 * h11 + C1 * h12 - (p1 * (P1 * C2 + P2 * C1) + c1 * C1 * C2) * h2
  have hb2 : b2 * (C1 * B2 + C2 * B1) = p2 * (P1 * C2 + P2 * C1) := by
    linear_combination C2 * h21 + C1 * h22 - (p2 * (P1 * C2 + P2 * C1) + c2 * C1 * C2) * h2
  constructor
  · apply mul_right_cancel₀ hΔ
    calc p1 * c2 * (C1 * B2 + C2 * B1) = p1 * (c2 * (C1 * B2 + C2 * B1)) := by ring
      _ = p1 * (p2 * (P1 * B2 + P2 * B1)) := by rw [hc2]
      _ = p2 * (p1 * (P1 * B2 + P2 * B1)) := by ring
      _ = p2 * (c1 * (C1 * B2 + C2 * B1)) := by rw [← hc1]
      _ = p2 * c1 * (C1 * B2 + C2 * B1) := by ring
  · apply mul_right_cancel₀ hΔ
    calc p1 * b2 * (C1 * B2 + C2 * B1) = p1 * (b2 * (C1 * B2 + C2 * B1)) := by ring
      _ = p1 * (p2 * (P1 * C2 + P2 * C1)) := by rw [hb2]
      _ = p2 * (p1 * (P1 * C2 + P2 * C1)) := by ring
      _ = p2 * (b1 * (C1 * B2 + C2 * B1)) := by rw [← hb1]
      _ = p2 * b1 * (C1 * B2 + C2 * B1) := by ring

/-- In char 2, if a `3 × 3` matrix has determinant `0`, then the cofactor vector of any two rows `(r1, r2)`
annihilates all 3 rows! -/
private lemma char2_det3_cofactor_syzygy {R : Type*} [CommRing R] [CharP R 2]
    (P0 P1 P2 C0 C1 C2 B0 B1 B2 : R)
    (hdet : P0 * C1 * B2 + C0 * B1 * P2 + B0 * P1 * C2 + P2 * C1 * B0 + C2 * B1 * P0 + B2 * P1 * C0 = 0) :
    let P : Fin 3 → R := ![P0, P1, P2]
    let C : Fin 3 → R := ![C0, C1, C2]
    let B : Fin 3 → R := ![B0, B1, B2]
    ∀ r1 r2 j : Fin 3,
      (C r1 * B r2 + C r2 * B r1) * P j +
      (P r1 * B r2 + P r2 * B r1) * C j +
      (P r1 * C r2 + P r2 * C r1) * B j = 0 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  intro P C B r1 r2 j
  by_cases h12 : r1 = r2
  · subst h12; simp only [CharTwo.add_self_eq_zero, zero_mul, add_zero]
  · by_cases hj1 : j = r1
    · rw [hj1]
      linear_combination (P r1 * C r1 * B r2 + P r1 * C r2 * B r1 + P r2 * C r1 * B r1) * h2
    · by_cases hj2 : j = r2
      · rw [hj2]
        linear_combination (P r2 * C r1 * B r2 + P r2 * C r2 * B r1 + P r1 * C r2 * B r2) * h2
      · fin_cases r1 <;> fin_cases r2 <;> fin_cases j <;>
          try (exfalso; first | exact h12 rfl | exact hj1 rfl | exact hj2 rfl)
        all_goals (dsimp [P, C, B]; linear_combination hdet)

private lemma char2_det3_eq_sum {R : Type*} [CommRing R] [CharP R 2] (M : Matrix (Fin 3) (Fin 3) R) :
    M.det =
      M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 +
      M 2 0 * M 1 1 * M 0 2 + M 2 1 * M 1 2 * M 0 0 + M 2 2 * M 1 0 * M 0 1 := by
  rw [Matrix.det_fin_three]
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination -(M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2 + M 0 2 * M 1 1 * M 2 0) * h2

/-- Convert `p(Z, T), c(Z, T), b(Z, T) ∈ Fld[Z][T]` into the linear-in-`Y` trivariate
`U_Z(Z, X, Y) = (b(Z, X^2) + X * c(Z, X^2)) + p(Z, X^2) * Y : BiPoly (Polynomial Fld)`! -/
noncomputable def makeEscapeUZ (pZ cZ bZ : Polynomial (Polynomial Fld)) : BiPoly (Polynomial Fld) :=
  Polynomial.C (bZ.comp (Polynomial.X ^ 2) + Polynomial.X * cZ.comp (Polynomial.X ^ 2)) +
  Polynomial.C (pZ.comp (Polynomial.X ^ 2)) * Polynomial.X

lemma makeEscapeUZ_ne_zero {pZ cZ bZ : Polynomial (Polynomial Fld)} (hp : pZ ≠ 0) :
    makeEscapeUZ pZ cZ bZ ≠ 0 := by
  intro h0
  have h1 := congrArg (fun q : BiPoly (Polynomial Fld) => q.coeff 1) h0
  simp only [makeEscapeUZ, Polynomial.coeff_add, Polynomial.coeff_C, one_ne_zero, ↓reduceIte,
    zero_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_zero] at h1
  apply hp; apply Polynomial.ext; intro a
  have ha := congrArg (fun q : Polynomial (Polynomial Fld) => q.coeff (2 * a)) h1
  rw [comp_X_sq_coeff_even, Polynomial.coeff_zero] at ha
  exact ha

lemma makeEscapeUZ_natDegree_le (pZ cZ bZ : Polynomial (Polynomial Fld)) :
    (makeEscapeUZ pZ cZ bZ).natDegree ≤ 1 := by
  unfold makeEscapeUZ
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1) ?_)
  exact (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_C, Polynomial.natDegree_X])

lemma makeEscapeUZ_degZ_le {pZ cZ bZ : Polynomial (Polynomial Fld)} {H : ℕ}
    (hp : ∀ a, (pZ.coeff a).natDegree ≤ H) (hc : ∀ a, (cZ.coeff a).natDegree ≤ H)
    (hb : ∀ a, (bZ.coeff a).natDegree ≤ H) (j a : ℕ) :
    (((makeEscapeUZ pZ cZ bZ).coeff j).coeff a).natDegree ≤ H := by
  unfold makeEscapeUZ
  have hcomp_deg : ∀ (q : Polynomial (Polynomial Fld)), (∀ t, (q.coeff t).natDegree ≤ H) →
      ∀ m, ((q.comp (Polynomial.X ^ 2)).coeff m).natDegree ≤ H := fun q hq m => by
    by_cases he : m % 2 = 0
    · rw [show m = 2 * (m / 2) by omega, comp_X_sq_coeff_even]; exact hq _
    · rw [show m = 2 * (m / 2) + 1 by omega, comp_X_sq_coeff_odd]; simp
  rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
  split_ifs with h0 h1
  · subst h0; omega
  · simp only [add_zero, Polynomial.coeff_add]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (hcomp_deg bZ hb a) ?_)
    cases a with
    | zero => rw [Polynomial.coeff_X_mul_zero]; simp
    | succ a' => rw [Polynomial.coeff_X_mul]; exact hcomp_deg cZ hc a'
  · simp only [zero_add]; exact hcomp_deg pZ hp a
  · simp

lemma triEval_makeEscapeUZ (pZ cZ bZ : Polynomial (Polynomial Fld)) (z : Fld) (P : Polynomial Fld) :
    triEval (makeEscapeUZ pZ cZ bZ) z P =
      (pZ.map (Polynomial.evalRingHom z)).comp (Polynomial.X ^ 2) * P +
      (bZ.map (Polynomial.evalRingHom z)).comp (Polynomial.X ^ 2) +
      Polynomial.X * (cZ.map (Polynomial.evalRingHom z)).comp (Polynomial.X ^ 2) := by
  unfold triEval makeEscapeUZ
  have hmap_comp : ∀ q : Polynomial (Polynomial Fld),
      (q.comp (Polynomial.X ^ 2)).map (Polynomial.evalRingHom z) =
        (q.map (Polynomial.evalRingHom z)).comp (Polynomial.X ^ 2) := fun q => by
    rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.coe_mapRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, hmap_comp]
  ring

/-! ### Part 4: `ScalarListBound 10000000` (`deg_Z = 0, dy = 0`) -/

/-- Lift `ContactPoly Fld` into `ContactPoly (Polynomial Fld)` with constant `Z`-coefficients. -/
noncomputable def cLiftZ (F0 : ContactPoly Fld) : ContactPoly (Polynomial Fld) :=
  F0.map (Polynomial.mapRingHom (Polynomial.mapRingHom Polynomial.C))

lemma evalZContact_cLiftZ (F0 : ContactPoly Fld) (z : Fld) :
    evalZContact (cLiftZ F0) z = F0 := by
  unfold evalZContact cLiftZ
  simp only [Polynomial.map_map]
  have hid : (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom z))).comp
      (Polynomial.mapRingHom (Polynomial.mapRingHom Polynomial.C)) = RingHom.id (BiPoly Fld) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext a; simp
      · simp
    · simp
  rw [hid, Polynomial.map_id]

lemma cLiftZ_sum_kerDBasisPoly {W_F d : ℕ} (f_coord : KerDIdx wY W_F d → Fld) :
    cLiftZ (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) =
      ∑ e : KerDIdx wY W_F d, cC (Polynomial.C (f_coord e)) * kerDBasisPoly e.1 := by
  unfold cLiftZ; rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [Polynomial.map_mul]
  congr 1
  · unfold cC; simp [Polynomial.map_C]
  · unfold kerDBasisPoly cR cY cX
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]

lemma cLiftZ_wdeg {F0 : ContactPoly Fld} : wdeg wY (cLiftZ F0) = wdeg wY F0 := by
  have h1 : ∀ W, wdeg wY (cLiftZ F0) ≤ W ↔ wdeg wY F0 ≤ W := fun W => by
    rw [wdeg_le_iff, wdeg_le_iff]
    constructor <;> intro h k j i hnz
    · exact h k j i (by simpa [cLiftZ] using hnz)
    · exact h k j i (by simpa [cLiftZ] using hnz)
  exact le_antisymm ((h1 _).mpr le_rfl) ((h1 _).mp le_rfl)

lemma cLiftZ_natDegree (F0 : ContactPoly Fld) : (cLiftZ F0).natDegree = F0.natDegree := by
  unfold cLiftZ
  exact Polynomial.natDegree_map_eq_of_injective
    (Polynomial.map_injective _ (Polynomial.map_injective _ Polynomial.C_injective)) F0


end B6401FactorBound
end ProximityPrize.SubmissionBinaryLower
