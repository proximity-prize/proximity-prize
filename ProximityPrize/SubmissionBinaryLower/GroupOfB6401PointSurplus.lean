import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import ProximityPrize.SubmissionBinaryLower.B6401FarkasVerifier
import ProximityPrize.SubmissionBinaryLower.B6401HybridP64
import ProximityPrize.SubmissionBinaryLower.B6401IntFarkas
import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
import ProximityPrize.SubmissionBinaryLower.B6401SmallAlg
import ProximityPrize.SubmissionBinaryLower.B6401ListAndMCA

-- Source unit B6401QuotBridge.lean
section UnitOfB6401QuotBridge
set_option Elab.async false
set_option maxHeartbeats 1600000

/-!
# Quotient-Surplus Bridge, `W < W_F` Handling, and Unified Cap Dispatch (`B6401QuotBridge`)

Connects ANY strict quotient-interpolation surplus
`(δNum / δDen) < vquotLbQ d m s (W_F / wY) - (∑ i, rankDiffQ d m s (k i)) / N`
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
namespace B6401QuotBridge

open Polynomial B6401Params B6401ContactKerD B6401QuotInterp B6401FarkasVerifier
open B6401HybridP64 B6401IntFarkas B6401ResLineOrd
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
    vquotLbQ d m s c ≤
      ((varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d) : ℕ) : ℚ) /
        ((N : ℚ) * (m : ℚ) * (m : ℚ)) := by
  by_cases hW : W_F ≤ 2 * A * m - 1
  · exact vquotLbQ_le_exact d m s W_F hm hW hc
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
    unfold vquotLbQ
    apply div_le_div_of_nonneg_right _ hNm2.le
    rw [Nat.cast_sub hv_ge1, Nat.cast_one]
    linarith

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

/-- Choose optimal `D_Z'` from a strict rational surplus `δNum / δDen < vquotLbQ - avg(rankDiffQ)`! -/
theorem choose_DZ'_surplus (d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen : ℕ)
    (hm : 0 < m) (hd : d ≤ s) (hcHiD : 0 < cHiDen) (hδNum : 0 < δNum) (hδDen : 0 < δDen)
    (hWF_hi : (W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (k : Idx → ℕ)
    (hsurp : (δNum : ℚ) / (δDen : ℚ) <
      vquotLbQ d m s ((W_F : ℚ) / (wY : ℚ)) - (∑ i : Idx, rankDiffQ d m s (k i)) / (N : ℚ)) :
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

private lemma sum_v_cast {A : Type*} [CommRing A] {n1 n2 s : ℕ} (h : n1 = n2)
    (v : LocalBasisIdx n1 s → A) :
    ∃ v' : LocalBasisIdx n2 s → A,
      (∑ b : LocalBasisIdx n2 s, locC (v' b) * localBasisElem b.1) =
      ∑ b : LocalBasisIdx n1 s, locC (v b) * localBasisElem b.1 := by
  subst h; exact ⟨v, rfl⟩

/-- **Unified Master Quotient-Surplus → Cap Theorem (`card_le_of_quotient_surplus`):**
Given an irreducible `ker(D)` factor `F = ∑ e, cC (f_coord e) * kerDBasisPoly e.1` of `deg_R = d ∈ {1, 2}`,
`wdeg wY F = W_F`, `wYZ q₀ F ≤ D_ZF`, exact local orders `k : Idx → ℕ`, a strict rational surplus
`(δNum / δDen) < vquotLbQ d m s (W_F / wY) - (∑ i, rankDiffQ d m s (k i)) / N`, and a kernel-checked
`CapWitness` `w` (plus `d = 1` & `hG_hi` only when `w.useP64 = true`), concludes:
`(S.card : ℚ) ≤ (w.c1Bkt : ℚ) * (D_ZF : ℚ) + (w.c0Bkt : ℚ)`! -/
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
      vquotLbQ d m s ((W_F : ℚ) / (wY : ℚ)) - (∑ i : Idx, rankDiffQ d m s (k i)) / (N : ℚ))
    (S : Finset Fld) (P : Fld → Polynomial Fld) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (hFvan : ∀ z ∈ S, evalContact (evalZContact (∑ e : KerDIdx wY W_F d, cC (f_coord e) * kerDBasisPoly e.1) z) (P z) = 0)
    (hcard : ∀ z ∈ S, A ≤ (Az z).card)
    (hmatch : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q₀ * u₁ i)
    (hbad : ∀ z ∈ S, BadOn6401 u₀ u₁ (Az z))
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
      vquotLbQ d m s ((W_F : ℚ) / (wY : ℚ)) - (∑ i : Idx, rankDiffQ d m s (k_cap i)) / (N : ℚ) := by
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
  exact hΦgap_of_g_hi u₀ u₁ q₀ W_F m s hiGNum hiGDen hhiGD Φ hWΦ_1 (by simpa using hWF_lo) k hord_k (Az z) (hG_hi z hz)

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
      vquotLbQ d m s ((W_F : ℚ) / (wY : ℚ)) - (∑ i : Idx, rankDiffQ d m s (k i)) / (N : ℚ))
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


end B6401QuotBridge
end ProximityPrize.SubmissionBinaryLower
end UnitOfB6401QuotBridge

-- Source unit B6401PointSurplus.lean
section UnitOfB6401PointSurplus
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
end UnitOfB6401PointSurplus
