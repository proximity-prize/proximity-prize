import ProximityPrize.SubmissionBinaryLower.GroupOfB6401PointSurplus
import ProximityPrize.SubmissionBinaryLower.B6401Table4Common
import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7Residual
import ProximityPrize.SubmissionBinaryLower.GroupOfP64Light

-- Source unit B6401FactorBound.lean
section UnitOfB6401FactorBound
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
end UnitOfB6401FactorBound

-- Source unit RegularLocator.lean
section UnitOfRegularLocator
set_option Elab.async false

/-! Lift the checked even slices to the whole regular-fibre locator over K[Z],
before any seed specialization. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402RegularLocator
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401FactorBound
open B6402MissedFibres B6402SeedCoordinates B6402QuotientSpace B6402PrimarySystem
open B6402RegularSystem P64LineOrder
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K : Type*} [Field K] [CharP K 2]

private theorem shift_dvd_iff (x : K) (y : K[X]) (n : ℕ) (p : BiPoly (Polynomial K)) :
    C (Polynomial.X : (Polynomial K)[X])^n ∣ lineShiftHom x y p ↔
    C ((Polynomial.X : (Polynomial K)[X])-C (C x))^n ∣ p := by
  let inv := P64C6Coordinates.shiftHom (-(C x)) (-y)
  have unshift (f : BiPoly (Polynomial K)) : inv (lineShiftHom x y f)=f := by
    change P64C6Coordinates.shiftHom _ _ (P64C6Coordinates.shiftHom (C x) y f)=f
    simpa using P64C6Weights.shiftHom_inverse (-(C x)) (-y) f
  have xi : inv (C (Polynomial.X : (Polynomial K)[X])) = C (Polynomial.X-C (C x)) := by
    simp [inv,P64C6Coordinates.shiftHom,Polynomial.taylor_apply,sub_eq_add_neg]
  have xj : lineShiftHom x y (C ((Polynomial.X : (Polynomial K)[X])-C (C x)))=C Polynomial.X := by
    rw [map_sub,map_sub,lineShiftHom_CX,lineShiftHom_CC,←map_sub,add_sub_cancel_right]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨inv a,?_⟩
    have h := congrArg inv ha
    simpa only [unshift,map_mul,map_pow,xi] using h
  · rintro ⟨a,ha⟩
    rw [ha,map_mul,map_pow,xj]
    exact dvd_mul_right _ _

theorem locator_of_tests (F G : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (b s J order : ℕ)
    (hF : F.natDegree≤1) (hG : G.natDegree≤ s) (dF : contactDeriv F=0) (dG : contactDeriv G=0)
    (hreg : ¬C ((Polynomial.X : (Polynomial K)[X])-C (C x)) ∣ F.coeff 1)
    (hdeg : (resultant F G 1 s).natDegree≤ J+4*s)
    (hord : OrdGE (resultant F G 1 s) x y (order))
    (htest : ∀ i< b, ∀ j, order≤2*i+j → j≤ J+4*s →
        (((lineShiftHom x y (resultant F G 1 s)).coeff j).coeff (2*i))=0) :
    C ((Polynomial.X : (Polynomial K)[X])-C (C x))^(2*b) ∣ resultant F G 1 s := by
  let r := resultant F G 1 s
  let p := lineShiftHom x y r
  have hcap : p.natDegree≤ J+4*s := (P64C7Auxiliary.lineShift_degree_le r x y).trans hdeg
  have step (i : ℕ) (hi : i< b) (ih : C (Polynomial.X : (Polynomial K)[X])^(2*i) ∣ p) :
      C (Polynomial.X : (Polynomial K)[X])^(2*(i+1)) ∣ p := by
    have middle : C (Polynomial.X : (Polynomial K)[X])^(2*i+1) ∣ p := by
      rw [←map_pow,C_dvd_iff_dvd_coeff] at ih ⊢
      intro j
      rw [X_pow_dvd_iff]
      intro n hn
      rcases lt_or_eq_of_le (show n≤2*i by omega) with lt|rfl
      · exact X_pow_dvd_iff.mp (ih j) n lt
      by_cases high : J+4*s< j
      · simp only [coeff_eq_zero_of_natDegree_lt (hcap.trans_lt high),coeff_zero]
      by_cases low : 2*i+j< order
      · exact hord (2*i) j low
      · exact htest i hi j (by omega) (by omega)
    have un := (shift_dvd_iff x y _ r).mp middle
    have hnext := regular_fibre_next F G (C x) s i hF hG dF dG hreg un
    apply (shift_dvd_iff x y _ r).mpr
    simpa only [Nat.mul_add,Nat.mul_one] using hnext
  apply (shift_dvd_iff x y _ r).mp
  have all (j : ℕ) (hj : j≤ b) : C (Polynomial.X : (Polynomial K)[X])^(2*j) ∣ p := by
    induction j with
    | zero => simp
    | succ j ih => exact step j (by omega) (ih (by omega))
  exact all b le_rfl

theorem regular_locator (F G : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (m b s J : ℕ)
    (hF : F.natDegree≤1) (hG : G.natDegree≤ s) (dF : contactDeriv F=0) (dG : contactDeriv G=0)
    (hreg : ¬C ((Polynomial.X : (Polynomial K)[X])-C (C x)) ∣ F.coeff 1)
    (hdeg : (resultant F G 1 s).natDegree≤ J+4*s)
    (hord : OrdGE (resultant F G 1 s) x y (2*m+3*s))
    (htest : ∀ i< b, ∀ j, 2*m+3*s≤2*i+j → j≤ J+4*s →
        (((lineShiftHom x y (resultant F G 1 s)).coeff j).coeff (2*i))=0) :
    C ((Polynomial.X : (Polynomial K)[X])-C (C x))^(2*b) ∣ resultant F G 1 s :=
  locator_of_tests F G x y b s J (2*m+3*s) hF hG dF dG hreg hdeg hord htest

theorem ordinate_cap {w W s J : ℕ} (hw : 1< w) (hJ : W/(w-1)≤ J)
    (F G : ContactPoly (Polynomial K)) (gW : wdeg w G≤ W)
    (h0 : (F.coeff 0).natDegree≤5) (h1 : (F.coeff 1).natDegree≤4) :
    (resultant F G 1 s).natDegree≤ J+4*s := by
  apply resultant_ordinate_degree F G s J h0 h1
  intro j _ hn
  apply le_trans _ hJ
  apply (Nat.le_div_iff_mul_le (by omega : 0< w-1)).mpr
  have e := wdegBiDom_coeff_le_of_wdeg gW j hn
  have a := wdegBiDom_ge_natDegree_mul w (G.coeff j) hn
  have t := Nat.mul_le_mul_left (G.coeff j).natDegree (Nat.sub_le w 1)
  rw [Nat.add_mul]; omega

end ProximityPrize.SubmissionBinaryLower.B6402RegularLocator
end UnitOfRegularLocator

-- Source unit FibreSlice.lean
section UnitOfFibreSlice
set_option Elab.async false

/-! The zero spatial slice in invariant coordinates agrees with ordinary
evaluation X=x and translation Y=y+w. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402FibreSlice
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402PrimarySystem
open B6402ExceptionalSystem B6402ExceptionalSupport P64LineOrder
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K : Type*} [Field K] [CharP K 2]
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing

local notation "A" => Polynomial K

noncomputable def ordinateHom (x : K) (y : A) : BiPoly A →+* Polynomial A :=
  (compRingHom (Polynomial.X+C y)).comp (mapRingHom (evalRingHom (C x)))

noncomputable def fibreHom (x : K) (y : A) : ContactPoly A →+* Fibre K :=
  eval₂RingHom ((mapRingHom (C : A →+* Polynomial A)).comp (ordinateHom x y)) (C Polynomial.X)

private theorem onC (x : K) (y u : A) : fibreHom x y (cC u)=C (C u) := by
  simp [fibreHom,ordinateHom,cC]
private theorem onX (x : K) (y : A) : fibreHom x y cX=C (C (C x)) := by
  simp [fibreHom,ordinateHom,cX]
private theorem onY (x : K) (y : A) : fibreHom x y cY=Polynomial.X+C (C y) := by
  simp [fibreHom,ordinateHom,cY]
private theorem onR (x : K) (y : A) : fibreHom x y cR=C Polynomial.X := by
  simp [fibreHom,cR]

theorem basis_slice (x : K) (y : A) (e : ℕ×ℕ×ℕ×ℕ) :
    (kerDLocalPoly (C x) y e).coeff 0 = fibreHom x y (kerDBasisPoly e) := by
  rw [coeff_zero_eq_eval_zero]
  unfold kerDLocalPoly kerDBasisPoly localU
  simp only [locC,locR,locW,locT,eval_mul,eval_add,eval_pow,eval_C,eval_X,zero_mul,add_zero,
    map_mul,map_add,map_pow,onX,onY,onR]
  have htwo : (2 : Fibre K)=0 := CharP.cast_eq_zero _ 2
  have hsq : (Polynomial.X+C (C y) : Fibre K)^2=Polynomial.X^2+C (C y)^2 := by
    rw [add_sq,htwo,zero_mul,zero_mul,add_zero]
  simp only [hsq,add_assoc,add_left_comm,add_comm,map_pow]

theorem localized_slice {w W s : ℕ} (x : K) (y : A) (fc : KerDIdx w W s → A) :
    (localized x y fc).coeff 0 = fibreHom x y (∑ e,cC (fc e)*kerDBasisPoly e.1) := by
  unfold localized
  rw [finsetSum_coeff,map_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [map_mul,onC,show locC (fc e) = C (C (C (fc e))) from rfl,coeff_C_mul,basis_slice]

theorem linear_slice (x : K) (y : A) (F : ContactPoly A) (hs : F.natDegree≤1) :
    fibreHom x y F=(ordinateHom x y (F.coeff 0)).map C+
       (ordinateHom x y (F.coeff 1)).map C*C Polynomial.X := by
  unfold fibreHom
  rw [coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range' _ (show F.natDegree<2 by omega)]
  simp [Finset.sum_range_succ]

theorem ordinate_coeff (x : K) (y : A) (f : BiPoly A) (j : ℕ) :
    (ordinateHom x y f).coeff j=((lineShiftHom x y f).coeff j).coeff 0 :=
  (lineShift_coeff_zero f x y j).symm

theorem nonzero_slice (x : K) (y : A) (F : ContactPoly A) (hirr : Irreducible F)
    (hs : F.natDegree=1) (bad : evalXAt (F.coeff 1) x=0) : ordinateHom x y (F.coeff 0)≠0 := by
  intro hf
  have hzero0 : evalXAt (F.coeff 0) x=0 := by
    change taylor y (evalXAt (F.coeff 0) x)=0 at hf
    exact (taylor_eq_zero _ _).mp hf
  have div : C (C ((Polynomial.X : Polynomial A)-C (C x))) ∣ F := by
    rw [C_dvd_iff_dvd_coeff]; intro j
    rw [C_dvd_iff_dvd_coeff]; intro k
    have hzero : evalXAt (F.coeff j) x=0 := by
      rcases j with _|(_|j)
      · exact hzero0
      · exact bad
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree< j+2),evalXAt]
    apply dvd_iff_isRoot.mpr
    have hh := congrArg (fun p : Polynomial A => p.coeff k) hzero
    simpa [evalXAt,coeff_map,IsRoot.def] using hh
  obtain ⟨h,eq⟩ := div
  obtain hu|hu := hirr.isUnit_or_isUnit eq
  · exact not_isUnit_X_sub_C _ (isUnit_C.mp (isUnit_C.mp hu))
  · have hn : h≠0 := hu.ne_zero
    have hl : (C (C ((Polynomial.X : Polynomial A)-C (C x))) : ContactPoly A)≠0 :=
      C_ne_zero.mpr (C_ne_zero.mpr (X_sub_C_ne_zero _))
    have hh := congrArg Polynomial.natDegree eq
    rw [natDegree_mul hl hn,natDegree_C,natDegree_eq_zero_of_isUnit hu] at hh
    omega

end ProximityPrize.SubmissionBinaryLower.B6402FibreSlice
end UnitOfFibreSlice

-- Source unit QuarticProfile.lean
section UnitOfQuarticProfile
set_option Elab.async false

/-! The geometric bound on the number of exceptional order-two sites
comes from the nonzero top ordinate coefficient of the slope coefficient. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402QuarticProfile
open Polynomial B6401ContactKerD B6401QuotInterp B6401FactorBound B6401SmallAlg P64LineOrder
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem quartic_sites (w WF : ℕ) (hw : 0< w) (x : I ↪ K) (F : ContactPoly (Polynomial K))
    (hF : wdeg w F≤ WF) (h4 : (F.coeff 1).natDegree=4)
    (bad : Finset I) (zero : ∀ i∈bad,evalXAt (F.coeff 1) (x i)=0) :
    bad.card+5*w≤ WF+1 := by
  classical
  let P := (F.coeff 1).coeff 4
  have hf1 : F.coeff 1≠0 := by intro h; simp [h] at h4
  have hp : P≠0 := by
    change (F.coeff 1).coeff 4≠0
    rw [←h4,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf1
  let xx : I ↪ K[X] := ⟨fun i => C (x i),fun i j h => x.injective (C_injective h)⟩
  have hroot : bad.map xx ⊆ P.roots.toFinset := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    rw [Multiset.mem_toFinset,mem_roots hp]
    have he := congrArg (fun p : Polynomial (Polynomial K) => p.coeff 4) (zero i hi)
    change P.eval (C (x i))=0
    simpa only [P,evalXAt,coeff_map,coe_evalRingHom,coeff_zero] using he
  have hc : bad.card≤ P.natDegree := calc
    _ = (bad.map xx).card := (Finset.card_map _).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hroot
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := card_roots' P
  have upper := wdegBiDom_coeff_le_of_wdeg hF 1 hf1
  have hh : P.natDegree+4*w≤ wdegBiDom w (F.coeff 1) :=
    Finset.le_sup (f:=fun j => ((F.coeff 1).coeff j).natDegree+j*w) (mem_support_iff.mpr hp)
  omega

theorem normalized {N w WF n2 nb : ℕ} (hN : N≠0) (hw : w≠0) (sub : nb≤ n2)
    (roots : nb+5*w≤ WF+1) :
    (nb : ℚ)/N≤(n2 : ℚ)/N ∧
    (N : ℚ)*((nb : ℚ)/N)≤((WF : ℚ)/w-5)*w+1 := by
  have hn : (N:ℚ)≠0 := Nat.cast_ne_zero.mpr hN
  have wne : (w:ℚ)≠0 := Nat.cast_ne_zero.mpr hw
  have hh : (nb:ℚ)+5*w≤ WF+1 := by exact_mod_cast roots
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast sub) (Nat.cast_nonneg _)
  · rw [mul_div_cancel₀ _ hn,sub_mul,div_mul_cancel₀ _ wne]; linarith

end ProximityPrize.SubmissionBinaryLower.B6402QuarticProfile
end UnitOfQuarticProfile

-- Source unit RegularExceptions.lean
section UnitOfRegularExceptions
set_option Elab.async false

-- merged module OrderTwoFibres
section Merged_OrderTwoFibres
set_option Elab.async false

/-! At a site of order two the translated slope coefficient is a single
quartic monomial. If it vanishes, w³ times a nonzero degree-two factor
describes the entire spatial fibre. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402OrderTwoFibres
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402FibreSlice B6402PrimarySystem B6402MixedDegree B6402LocalInput B6402ExceptionalQuartic
open B6402ExceptionalSystem B6402ExceptionalSupport P64LineOrder
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {K : Type*} [Field K] [CharP K 2]
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing

theorem lower_slices {w WF : ℕ} (hw : 0< w) (x : K) (y : K[X])
    (fc : KerDIdx w WF 1 → K[X]) (F : ContactPoly (Polynomial K))
    (he : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (hord : twOrdGE (localized x y fc) 2) :
    ∀ j<3,(ordinateHom x y (F.coeff 0)).coeff j=0 ∧ (ordinateHom x y (F.coeff 1)).coeff j=0 := by
  have h := biOrdGE_sf0_sf1_of_twOrdGE (k:=2) hw x y fc hord
  intro j hj
  rw [he,ordinate_coeff,ordinate_coeff]
  exact ⟨h.1 0 j (by omega),h.2 0 j (by omega)⟩

theorem form {w WF : ℕ} (hw : 0< w) (x : K) (y : K[X]) (fc : KerDIdx w WF 1 → K[X])
    (F : ContactPoly (Polynomial K)) (he : F=∑ e,cC (fc e)*kerDBasisPoly e.1)
    (hord : twOrdGE (localized x y fc) 2) (slope : F.natDegree=1) (dF : contactDeriv F=0)
    (hd4 : (F.coeff 1).natDegree≤4) :
    let p := ordinateHom x y (F.coeff 1)
    p=monomial 4 (p.coeff 4) := by
  intro p
  have hf2 : F.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have dz : dXBi (0 : BiPoly (Polynomial K))=0 := by apply Polynomial.ext; intro j; simp [coeff_dXBi]
  have hf1 : (F.coeff 1).derivative=0 := by
    have h := congrArg (fun g : ContactPoly (Polynomial K) => g.coeff 2) dF
    simpa [coeff_contactDeriv,hf2,dz] using h
  have dp : p.derivative=0 := by
    change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).derivative=0
    rw [←taylor_derivative,derivative_map,hf1,Polynomial.map_zero,map_zero]
  have h3 : p.coeff 3=0 := by
    have hz := congrArg (fun h : Polynomial (Polynomial K) => h.coeff 2) dp
    have three : (3 : Polynomial K)=1 := by
      have two : (2 : Polynomial K)=0 := CharTwo.two_eq_zero
      calc (3:Polynomial K)=2+1 := by norm_num
           _ = _ := by rw [two,zero_add]
    have hcoef : p.coeff 3*((2:Polynomial K)+1)=0 := by simpa only [coeff_derivative,Nat.cast_ofNat,coeff_zero] using hz
    rwa [CharTwo.two_eq_zero,zero_add,mul_one] at hcoef
  have hdeg : p.natDegree≤4 := by
    change (taylor y ((F.coeff 1).map (evalRingHom (C x)))).natDegree≤4
    rw [natDegree_taylor]; exact natDegree_map_le.trans hd4
  apply Polynomial.ext; intro j
  rw [coeff_monomial,Finsupp.single_apply]
  by_cases hj : 4=j
  · subst j; simp
  · rw [if_neg hj]
    by_cases big : 4< j
    · exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt big)
    by_cases low : j<3
    · exact (lower_slices hw x y fc F he hord j low).2
    · have e : j=3 := by omega
      exact e ▸ h3

theorem bad_site {w WF q H : ℕ} (hw : 0< w) (x : K) (y : K[X]) (hy : y.natDegree≤ q)
    (fc : KerDIdx w WF 1 → K[X]) (F : ContactPoly (Polynomial K))
    (he : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (hirr : Irreducible F) (hs : F.natDegree=1)
    (height : mixed q F≤ H) (ordeg : ∀ j,(F.coeff j).natDegree≤5)
    (hord : twOrdGE (localized x y fc) 2) (bad : evalXAt (F.coeff 1) x=0) :
    let p := (localized x y fc).coeff 0
    p=(Polynomial.X : Fibre K)^3*tail p ∧ tail p≠0 ∧ Bounds (tail p) 0 2 H := by
  intro p
  have h0 : ordinateHom x y (F.coeff 1)=0 := by
    change taylor y (evalXAt (F.coeff 1) x)=0
    rw [bad,map_zero]
  have ep : p=(ordinateHom x y (F.coeff 0)).map C := by
    change (localized x y fc).coeff 0=_
    rw [localized_slice,←he,linear_slice _ _ F hs.le,h0,Polynomial.map_zero,zero_mul,add_zero]
  have hn : p≠0 := by
    rw [ep]; exact (Polynomial.map_ne_zero_iff C_injective).mpr (nonzero_slice x y F hirr hs bad)
  have st := factor_series hw x y hy fc F he height ordeg 0
  have hsl : P64Found.WtLE 1 0 0 0 p := by
    intro a b l hh
    by_cases ha : a=0
    · simp [ha]
    · exfalso; apply hh
      rw [ep]; simp [P64Found.c3,coeff_map,coeff_C,ha]
  apply B6402ExceptionalQuartic.factor p H hn ⟨hsl,st.ordinate,st.seed⟩
  intro j hj
  have hz := (lower_slices hw x y fc F he hord j hj).1
  rw [ep,coeff_map,hz,map_zero]

end ProximityPrize.SubmissionBinaryLower.B6402OrderTwoFibres

end Merged_OrderTwoFibres

-- merged module RegularWitness
section Merged_RegularWitness
set_option Elab.async false

/-! At a regular quartic site, discard only zeros of its original seed
coefficient. Every retained witness that misses the site receives 2b roots. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402RegularWitness
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree
open B6402FibreSlice B6402MissedFibres B6402PrimarySystem P64LineOrder
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [CharP K 2]

noncomputable def quartic (F : ContactPoly (Polynomial K)) (x : K) := ((F.coeff 1).coeff 4).eval (C x)

theorem top (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (h : (F.coeff 1).natDegree≤4) :
    (ordinateHom x y (F.coeff 1)).coeff 4=quartic F x := by
  let p := evalXAt (F.coeff 1) x
  have hdeg : p.natDegree≤4 := natDegree_map_le.trans h
  have he : p.coeff 4=quartic F x := by simp [p,evalXAt,quartic,coeff_map]
  rw [←he]; change (taylor y p).coeff 4=p.coeff 4
  by_cases heq : p.natDegree=4
  · rw [←heq,coeff_taylor_natDegree,coeff_natDegree]
  · have h' : (taylor y p).natDegree<4 := by rw [natDegree_taylor]; omega
    rw [coeff_eq_zero_of_natDegree_lt h',coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<4)]

theorem quartic_degree {q H : ℕ} (F : ContactPoly (Polynomial K)) (x : K) (hf : mixed q F≤ H) :
    (quartic F x).natDegree≤ H := by
  unfold quartic
  apply P64Resultant.natDegree_eval_C_le_of_coeff ((F.coeff 1).coeff 4) x H
  intro a; by_cases hz : ((F.coeff 1).coeff 4).coeff a=0
  · simp [hz]
  · have hi := (mixed_le_iff _ _ _).mp hf 1 4 a hz; omega

theorem unit_at_miss_of_monomial (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (z : K) (P : K[X])
    (r : ℕ) (c : K[X])
    (quart : ordinateHom x y (F.coeff 1)=monomial r c)
    (retained : c.eval z≠0) (miss : P.eval x≠y.eval z) :
    IsCoprime (Polynomial.X-C x) (((evalZContact F z).coeff 1).eval P) := by
  apply (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  intro hv
  have hz := dvd_iff_isRoot.mp hv
  have ec : (evalZContact F z).coeff 1=BCHKSSubstitutionVanish.specializeZ (F.coeff 1) z := by
    unfold evalZContact BCHKSSubstitutionVanish.specializeZ; rw [coeff_map]; rfl
  rw [IsRoot.def,ec] at hz
  change (BCHKSSubstitutionVanish.triEval (F.coeff 1) z P).eval x=0 at hz
  have siteZero := (P64Resultant.eval_triEval_eq_biEval_triSpecializeX (F.coeff 1) P x z).symm.trans hz
  let a := P.eval x-y.eval z
  have ha : a≠0 := sub_ne_zero.mpr miss
  have hs := congrArg (fun p : Polynomial (Polynomial K) => (p.map (evalRingHom z)).eval a) quart
  have he : ((ordinateHom x y (F.coeff 1)).map (evalRingHom z)).eval a=
      P64Resultant.biEval (P64Resultant.triSpecializeX (F.coeff 1) x) (P.eval x) z := by
    change (((evalXAt (F.coeff 1) x).comp (Polynomial.X+C y)).map (evalRingHom z)).eval a=_
    rw [Polynomial.map_comp]; simp [eval_comp,a,P64Resultant.biEval,P64Resultant.triSpecializeX,evalXAt]
  change ((ordinateHom x y (F.coeff 1)).map (evalRingHom z)).eval a= _ at hs
  rw [he,siteZero] at hs
  have neq : c.eval z*a^r ≠0 := mul_ne_zero retained (pow_ne_zero _ ha)
  apply neq
  simpa [Polynomial.map_monomial,eval_monomial] using hs.symm

theorem unit_at_miss (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (z : K) (P : K[X])
    (quart : ordinateHom x y (F.coeff 1)=monomial 4 (quartic F x))
    (retained : (quartic F x).eval z≠0) (miss : P.eval x≠y.eval z) :
    IsCoprime (Polynomial.X-C x) (((evalZContact F z).coeff 1).eval P) :=
  unit_at_miss_of_monomial F x y z P 4 (quartic F x) quart retained miss

theorem regular_miss (F G : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (z : K) (P : K[X]) (s b : ℕ)
    (hF : F.natDegree≤1) (hG : G.natDegree≤ s) (onF : evalContact (evalZContact F z) P=0)
    (quart : ordinateHom x y (F.coeff 1)=monomial 4 (quartic F x))
    (retained : (quartic F x).eval z≠0) (miss : P.eval x≠y.eval z)
    (hd : C ((Polynomial.X : (Polynomial K)[X])-C (C x))^(2*b) ∣ resultant F G 1 s) :
    (Polynomial.X-C x)^(2*b) ∣ evalContact (evalZContact G z) P := by
  let φ := Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
  apply missed_roots_of_resultant (evalZContact F z) (evalZContact G z) P x s b
    (natDegree_map_le.trans hF) (natDegree_map_le.trans hG) onF (unit_at_miss F x y z P quart retained miss)
  obtain ⟨p,hp⟩ := hd
  refine ⟨φ p,?_⟩
  have he := congrArg φ hp
  rw [map_mul,map_pow] at he
  have hj : φ (C ((Polynomial.X : (Polynomial K)[X])-C (C x))) = C (Polynomial.X-C x) := by simp [φ]
  rw [hj] at he
  change Polynomial.resultant (F.map φ) (G.map φ) 1 s=_
  exact (Polynomial.resultant_map_map F G 1 s φ).trans he

theorem miss_of_monomial (F G : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (z : K) (P : K[X]) (s b : ℕ)
    (hF : F.natDegree≤1) (hG : G.natDegree≤ s) (onF : evalContact (evalZContact F z) P=0)
    (r : ℕ) (c : K[X])
    (quart : ordinateHom x y (F.coeff 1)=monomial r c)
    (retained : c.eval z≠0) (miss : P.eval x≠y.eval z)
    (hd : C ((Polynomial.X : (Polynomial K)[X])-C (C x))^(2*b) ∣ resultant F G 1 s) :
    (Polynomial.X-C x)^(2*b) ∣ evalContact (evalZContact G z) P := by
  let φ := Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z))
  apply missed_roots_of_resultant (evalZContact F z) (evalZContact G z) P x s b
    (natDegree_map_le.trans hF) (natDegree_map_le.trans hG) onF (unit_at_miss_of_monomial F x y z P r c quart retained miss)
  obtain ⟨p,hp⟩ := hd
  refine ⟨φ p,?_⟩
  have he := congrArg φ hp
  rw [map_mul,map_pow] at he
  have hj : φ (C ((Polynomial.X : (Polynomial K)[X])-C (C x))) = C (Polynomial.X-C x) := by simp [φ]
  rw [hj] at he
  change Polynomial.resultant (F.map φ) (G.map φ) 1 s=_
  exact (Polynomial.resultant_map_map F G 1 s φ).trans he

end ProximityPrize.SubmissionBinaryLower.B6402RegularWitness

end Merged_RegularWitness

-- merged module RegularExceptions
section Merged_RegularExceptions
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6402RegularExceptions
open Polynomial B6401ContactKerD B6402MixedDegree B6402RegularWitness B6402FibreSlice P64LineOrder
open scoped BigOperators
set_option autoImplicit false
variable {K : Type} {I : Type*} [Field K] [CharP K 2]

theorem nonzero_quartic (F : ContactPoly (Polynomial K)) (x : K) (y : K[X])
    (reg : evalXAt (F.coeff 1) x≠0)
    (form : ordinateHom x y (F.coeff 1)=monomial 4 (quartic F x)) :
    quartic F x≠0 := by
  intro hz
  rw [hz,monomial_zero_right] at form
  change taylor y (evalXAt (F.coeff 1) x)=0 at form
  exact reg ((taylor_eq_zero _ _).mp form)

theorem excluded (F : ContactPoly (Polynomial K)) (q H : ℕ) (height : mixed q F≤ H)
    (x : I → K) (good : Finset I) (nonzero : ∀ i∈good,quartic F (x i)≠0) :
    ∃ E : Finset K,E.card≤ good.card*H ∧ ∀ z∉E,∀ i∈good,(quartic F (x i)).eval z≠0 := by
  classical
  let E := good.biUnion fun i => (quartic F (x i)).roots.toFinset
  refine ⟨E,?_,?_⟩
  · calc E.card ≤ ∑ i∈good,(quartic F (x i)).roots.toFinset.card := Finset.card_biUnion_le
         _ ≤ ∑ _i∈good,H := by
             apply Finset.sum_le_sum; intro i _
             exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (quartic_degree F (x i) height))
         _ = _ := by simp
  · intro z hz i hi he
    apply hz; apply Finset.mem_biUnion.mpr
    exact ⟨i,hi,Multiset.mem_toFinset.mpr ((mem_roots (nonzero _ hi)).mpr he)⟩

end ProximityPrize.SubmissionBinaryLower.B6402RegularExceptions

end Merged_RegularExceptions
end UnitOfRegularExceptions
