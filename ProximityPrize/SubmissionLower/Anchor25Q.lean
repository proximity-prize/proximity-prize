import ProximityPrize.SubmissionLower.AnchorLeadingPole
import ProximityPrize.SubmissionLower.BranchAnchorRankPrice
import ProximityPrize.SubmissionLower.BranchAnchorLocal
import ProximityPrize.SubmissionLower.Anchor25QCodimRep
import ProximityPrize.SubmissionLower.Anchor25QIndex2
import ProximityPrize.SubmissionLower.AnchorCover7024
import ProximityPrize.SubmissionLower.Far7000Chart

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Adaptive 1-Pole Quotient Theorem for KoalaBear 70.30 Bits (`Anchor25Q.lean`)

Proves Theorem 25.Q (adaptive 1-pole quotient + index-2 bonus) over both bands at
`T = 179,147`, `H = 34,859`, `aMax = 398`:
- **LO (`859 ≤ m ≤ 2600`)**: `1 ≤ h ≤ 3`, `2h ≤ r ≤ 9`, `r - h ≤ d ≤ 28`, `H ≤ 3,930,0`,
  zero bonus, zero kink, multi-bank pool bounded by `tierBankLo d r h`.
- **HI (`2601 ≤ m ≤ 3747`)**: `1 ≤ h ≤ 4`, `2h ≤ r ≤ 10`, `r - h ≤ d ≤ 33`, `H ≤ 4,490,0`,
  zero bonus on Tier A, `thm:index2` bonus (`Anchor25QIndex2.lean`) on `r = 2, h = 1, d ≤ 5`,
  exact pole-saving lower bound subsuming the `d = 7` kink, multi-bank pool bounded by
  `tierBankHi d r h`.

Exports `tierBankLo`, `tierBankHi`, `anchor_25q_of_poleData`, `anchor_25q_lo_7014`, and
`anchor_25q_hi_7014` (plus all `Koala7000.Anchor25Q` local quotient and 1-pole lemmas
transitively from `Anchor25QLocal`, `Anchor25QCodimOrd`, `Anchor25QCodimSimple`,
`Anchor25QCodimRep`, and `Anchor25QIndex2`).
-/

namespace Koala7000.Anchor25Q

noncomputable section

open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet LocalTri localShear localTrunc
  coeff_localTrunc localOrdContact triOrdContact_finrank_eq localCenter)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedAmbient_le_rect triWeightedAmbient_finite_and_finrank
  singleBlockPoleSpace singleSlice_pole_codim_le_of_simple)
open Koala7000.Anchor25QCert (T7014 n7014 b7014 p7014 aMax7014 mLoLo mHiLo hMaxLo
  mLoHi mHiHi hMaxHi BankSpec lamStartExact cofactorLossDirect CertWitness
  cert_covers_lo cert_covers_hi b7000 p7000 n7000 anchorPoleIntercept anchorPoleFee)
open scoped Polynomial BigOperators

/-- LO tier bank cap `(D_t, w_t, u_t, A_t)` for `(d, r, h)` (`859 ≤ m ≤ 2600`). -/
abbrev tierBankLo (d r h : ℕ) : ℕ × ℕ × ℕ × ℕ := Koala7000.Anchor25QCert.tierBankLo d r h

/-- HI tier bank cap `(D_t, w_t, u_t, A_t)` for `(d, r, h)` (`2601 ≤ m ≤ 3747`). -/
abbrev tierBankHi (d r h : ℕ) : ℕ × ℕ × ℕ × ℕ := Koala7000.Anchor25QCert.tierBankHi d r h

/-! ### 5. Global Assembly (`anchor_25q_of_poleData`, `anchor_25q_lo_7014`, `anchor_25q_hi_7014`) -/

/-- Exact evaluation degree bound for any `P ∈ TriWeightedAmbient D w t u A₀ A₁ k W` (with `W > 0`). -/
private lemma evalAt2_natDegree_le_of_exactWeight {k H : ℕ} {P : Source2}
    (hP1 : IsOnePole P) (hH : ∀ m ∈ (toPoly5 P).support, m 4 + k * (m 0 + m 1 + m 2) - (m 1 + 2 * m 2) ≤ H)
    (hk : 2 ≤ k) (z : K) (S : Polynomial K) (hS : (liftPoly S).natDegree ≤ k) :
    (evalAt2 P z S).natDegree ≤ H := by
  classical
  have hP_amb : P ∈ TriWeightedAmbient ((toPoly5 P).support.sup fun m => m 0 + m 1 + m 2)
      ((toPoly5 P).support.sup fun m => m 1 + 2 * m 2) ((toPoly5 P).support.sup fun m => m 1 + 2 * m 2)
      ((toPoly5 P).support.sup fun m => m 2) ((toPoly5 P).support.sup fun m => m 3) 0 k (H + 1) := by
    intro e aX s hnot; by_contra hnz
    have hs1 := hP1 e aX s hnz
    let m : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, s 0, aX]
    have hm : m ∈ (toPoly5 P).support := by
      rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hP1]
      have he : jetMon3 (m 0) (m 1) (m 2) = e := by ext j; fin_cases j <;> simp [m, jetMon3]
      have hs : Finsupp.single (0 : Fin 2) (m 3) = s := by
        ext j; match j with
        | 0 => simp [m]
        | 1 => rw [hs1, Finsupp.single_eq_of_ne (by decide)]
      rw [he, hs]; exact hnz
    have hwt := hH m hm
    have h12 : e 1 + 2 * e 2 ≤ k * (e 0 + e 1 + e 2) := by nlinarith
    apply hnot
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, by omega⟩, ?_⟩
    · exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2) hm
    · exact le_trans (by omega : e 1 + e 2 ≤ e 1 + 2 * e 2)
        (Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm)
    · exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 2) hm
    · exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm
    · exact Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 3) hm
    · unfold grade2 jetOrder2
      have hkm : (e 0 + e 1 + e 2) * k = k * (e 0 + e 1 + e 2) := mul_comm _ _
      change aX + (e 0 + e 1 + e 2) * k < H + 1 + (e 1 + 2 * e 2)
      have hm0 : m 0 = e 0 := by simp [m]
      have hm1 : m 1 = e 1 := by simp [m]
      have hm2 : m 2 = e 2 := by simp [m]
      have hm4 : m 4 = aX := by simp [m]
      rw [hm0, hm1, hm2, hm4] at hwt
      omega
  have hlt := Koala7000.Plucker.evalAt2_natDegree_lt_of_triWeighted hk (Nat.succ_pos H) hP_amb z S hS
  omega

/-- Product of `∏ α ∈ R, (X - C α)^(m α)` divides `f` if each `(X - C α)^(m α) ∣ f`. -/
private lemma prod_X_sub_C_pow_dvd {R : Finset L} {mult : L → ℕ} {f : Polynomial L}
    (hdvd : ∀ α ∈ R, (Polynomial.X - Polynomial.C α) ^ mult α ∣ f) :
    (∏ α ∈ R, (Polynomial.X - Polynomial.C α) ^ mult α) ∣ f := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | insert α s hα ih =>
    rw [Finset.prod_insert hα]
    have h1 := hdvd α (Finset.mem_insert_self α s)
    have h2 := ih (fun β hβ => hdvd β (Finset.mem_insert_of_mem hβ))
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C α) ^ mult α)
        (∏ β ∈ s, (Polynomial.X - Polynomial.C β) ^ mult β) := by
      refine IsCoprime.prod_right fun β hβ => ?_
      have hne : α ≠ β := fun h => hα (h ▸ hβ)
      have hlin : IsCoprime (Polynomial.X - Polynomial.C α) (Polynomial.X - Polynomial.C β) := by
        refine (Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr ?_
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact sub_ne_zero.mpr hne
      exact hlin.pow
    exact hcop.mul_dvd h1 h2

/-- Layer cardinality upper bound: `triLayerCount q w2 w2 u2 ≤ (w2 + 1 - min u2 (w2 / 2)) * (min u2 (w2 / 2) + 1)`. -/
private lemma triLayerCount_le_bound (q w2 u2 : ℕ) :
    triLayerCount q w2 w2 u2 ≤ (w2 + 1 - min u2 (w2 / 2)) * (min u2 (w2 / 2) + 1) := by
  unfold triLayerCount
  set z := min u2 (w2 / 2)
  have hsub : min (min q w2) (min (w2 / 2) u2) ≤ z := by omega
  have h1 : ∑ i ∈ Finset.range (min (min q w2) (min (w2 / 2) u2) + 1), (min (min q w2 - i) (w2 - 2 * i) + 1) ≤
      ∑ i ∈ Finset.range (z + 1), (w2 - 2 * i + 1) := by
    refine le_trans (Finset.sum_le_sum fun i _ => by omega) (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  have h2 : ∑ i ∈ Finset.range (z + 1), (w2 - 2 * i + 1) = (w2 + 1 - z) * (z + 1) := by
    have hsum : (∑ i ∈ Finset.range (z + 1), (w2 - 2 * i + 1)) + ∑ i ∈ Finset.range (z + 1), 2 * i =
        ∑ i ∈ Finset.range (z + 1), (w2 + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_; rw [Finset.mem_range] at hi; omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum,
      show 2 * ∑ i ∈ Finset.range (z + 1), i = z * (z + 1) by
        rw [mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]] at hsum
    have hmul : (w2 + 1 - z) * (z + 1) + z * (z + 1) = (z + 1) * (w2 + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), mul_comm]
    omega
  exact h1.trans_eq h2

/-- Unified cofactor loss sum bound over `triSupportFinset (D_bk - d) (w_bk - r) (w_bk - r) (u_bk - h)`. -/
private lemma cofactor_loss_sum_le {D_bk w_bk u_bk L_bk mLo d r h m W lamN H : ℕ}
    (hL_bk : D_bk + w_bk ≤ L_bk)
    (hd_le : d ≤ D_bk) (hr_le : r ≤ w_bk) (hmLo : mLo ≤ m)
    (hH_le_lam : H ≤ lamN + (d + r) * m) (B : ℤ)
    (hB : (W : ℤ) + (m : ℤ) * L_bk - H ≤ B) :
    (∑ e ∈ triSupportFinset (D_bk - d) (w_bk - r) (w_bk - r) (u_bk - h),
      max (0 : ℤ) (((b7000 + m : ℕ) : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - B)) ≤
    cofactorLossDirect L_bk mLo (D_bk - d) (w_bk - r) (u_bk - h) d r W lamN := by
  set D2 := D_bk - d
  set w2 := w_bk - r
  set u2 := u_bk - h
  have hpart : triSupportFinset D2 w2 w2 u2 =
      (Finset.range (D2 + 1)).biUnion fun q => (triSupportFinset D2 w2 w2 u2).filter (fun e => grade2 e = q) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_triSupportFinset]
    constructor
    · intro he; exact ⟨grade2 e, by have := he.1; unfold grade2; omega, he, rfl⟩
    · rintro ⟨_, _, he, _⟩; exact he
  rw [hpart, Finset.sum_biUnion]
  · unfold cofactorLossDirect; dsimp only; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [Finset.mem_range] at hq
    have hterm_le (e : Fin 3 →₀ ℕ) (he : e ∈ (triSupportFinset D2 w2 w2 u2).filter (fun e => grade2 e = q)) :
        max (0 : ℤ) (((b7000 + m : ℕ) : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - B) ≤
        max (0 : ℤ) (((b7014 + mLo : ℕ) : ℤ) * q + lamN - W + ((d + r : ℤ) - L_bk) * mLo) := by
      have hq_eq : e 0 + e 1 + e 2 = q := (Finset.mem_filter.mp he).2
      have hq_Z : (e 0 : ℤ) + e 1 + e 2 = q := by exact_mod_cast hq_eq
      rw [hq_Z]; refine max_le_max_left 0 ?_
      have hcoeff_neg : ((q : ℤ) + d + r - L_bk) ≤ 0 := by
        have hq_le : q ≤ D_bk - d := by omega
        omega
      have hm_ineq := mul_le_mul_of_nonpos_left (show (mLo : ℤ) ≤ m by exact_mod_cast hmLo) hcoeff_neg
      have hH_Z : (H : ℤ) ≤ (lamN : ℤ) + ((d : ℤ) + r) * m := by exact_mod_cast hH_le_lam
      have hb_eq : (b7000 : ℤ) = (b7014 : ℤ) := rfl
      have hstep : ((b7000 + m : ℕ) : ℤ) * q - (e 1 + 2 * e 2) - B ≤
          (b7014 : ℤ) * q + lamN - W + ((q : ℤ) + d + r - L_bk) * m := by
        push_cast; rw [hb_eq]; linarith [show (0 : ℤ) ≤ e 1 + 2 * e 2 by positivity]
      calc _ ≤ (b7014 : ℤ) * q + lamN - W + ((q : ℤ) + d + r - L_bk) * m := hstep
        _ ≤ (b7014 : ℤ) * q + lamN - W + ((q : ℤ) + d + r - L_bk) * mLo := by linarith
        _ = ((b7014 + mLo : ℕ) : ℤ) * q + lamN - W + ((d + r : ℤ) - L_bk) * mLo := by push_cast; ring
    refine le_trans (Finset.sum_le_sum hterm_le) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : ((triSupportFinset D2 w2 w2 u2).filter (fun e => grade2 e = q)).card = triLayerCount q w2 w2 u2 := by
      have hbi : (triSupportFinset D2 w2 w2 u2).filter (fun e => grade2 e = q) =
          (Finset.range (min (min q w2) (min (w2 / 2) u2) + 1)).biUnion fun i =>
            (Finset.range (min (min q w2 - i) (w2 - 2 * i) + 1)).image fun e1 =>
              jetMon3 (q - e1 - i) e1 i := by
        ext e; simp only [Finset.mem_filter, mem_triSupportFinset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨htri, hq_eq⟩
          rcases htri with ⟨hD', ht', hu', hw'⟩; unfold grade2 at hq_eq
          refine ⟨e 2, by omega, e 1, by omega, ?_⟩
          ext s'; fin_cases s' <;> simp [jetMon3] <;> omega
        · rintro ⟨i, hi, e1, he1, rfl⟩
          unfold TriSupport grade2
          simp only [jetMon3_zero', jetMon3_one', jetMon3_two']
          exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
      rw [hbi, Finset.card_biUnion]
      · unfold triLayerCount; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injective _ (fun x y h => by simpa [jetMon3_one'] using congrArg (fun g : Fin 3 →₀ ℕ => g 1) h),
          Finset.card_range]
      · intro i1 _ i2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_image] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
        exact hne (Eq.symm (by simpa [jetMon3_two'] using congrArg (fun g : Fin 3 →₀ ℕ => g 2) heq))
    rw [hcard_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast triLayerCount_le_bound q w2 u2) (le_max_left _ _)
  · intro q1 _ q2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Sequential finrank codimension bound for finite intersections of subspaces inside `Amb`. -/
private lemma finrank_sub_iInf_le {ι : Type*} {D_bk w_bk u_bk A_bk : ℕ}
    (Amb : Submodule L Source2)
    (hAmb_rect : Amb ≤ TriRectAmbient D_bk w_bk w_bk u_bk A_bk 0)
    (hAmb_sub_fin : ∀ U : Submodule L Source2, U ≤ Amb → Module.Finite L U)
    (S : Finset ι) (K_f : ι → Submodule L Source2) (bound : ι → ℤ)
    (hstep : ∀ i ∈ S, ∀ (U : Submodule L Source2) [Module.Finite L U],
      U ≤ TriRectAmbient D_bk w_bk w_bk u_bk A_bk 0 →
      (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_f i : Submodule L Source2) : ℤ) ≤ bound i)
    (U : Submodule L Source2) (hU_amb : U ≤ Amb) :
    (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ (⨅ i ∈ S, K_f i) : Submodule L Source2) : ℤ) ≤
      ∑ i ∈ S, bound i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have htop : (⨅ i ∈ (∅ : Finset ι), K_f i) = ⊤ := by simp
    rw [htop, inf_top_eq, sub_self, Finset.sum_empty]
  | insert a0 s ha0 ih =>
    have hstep_s : ∀ i ∈ s, ∀ (V : Submodule L Source2) [Module.Finite L V],
        V ≤ TriRectAmbient D_bk w_bk w_bk u_bk A_bk 0 →
        (Module.finrank L V : ℤ) - (Module.finrank L (V ⊓ K_f i : Submodule L Source2) : ℤ) ≤ bound i :=
      fun i hi => hstep i (Finset.mem_insert_of_mem hi)
    set V := U ⊓ (⨅ i ∈ s, K_f i)
    have hV_amb : V ≤ Amb := le_trans inf_le_left hU_amb
    have hV_le : V ≤ TriRectAmbient D_bk w_bk w_bk u_bk A_bk 0 := le_trans hV_amb hAmb_rect
    have hV_fin : Module.Finite L V := hAmb_sub_fin V hV_amb
    have h1 := ih hstep_s
    have h2 := @hstep a0 (Finset.mem_insert_self a0 s) V hV_fin hV_le
    have heq : U ⊓ (⨅ i ∈ insert a0 s, K_f i) = V ⊓ K_f a0 := by
      dsimp only [V]; rw [Finset.iInf_insert]; ac_rfl
    rw [heq, Finset.sum_insert ha0]
    linarith

/-- Helper: if `f : Polynomial L` has `natDegree ≤ D_bound`, is divisible by
`∏ j ∈ S_ord, (X - C (nodeL j)) ^ expOrd j` and by `∏ α ∈ R0, (X - C α) ^ expPole α`
(with `nodeL j ∉ R0`), and `D_bound < ∑ j ∈ S_ord, expOrd j + ∑ α ∈ R0, expPole α`, then `f = 0`. -/
private lemma eq_zero_of_ord_and_pole_dvd {m : ℕ} {Dpole : PoleData m}
    (hnode : ∀ j : I, (Dpole.block 0).eval (nodeL j) ≠ 0)
    {R0 : Finset L} {mult : L → ℕ}
    (hmult_pos : ∀ α ∈ R0, 0 < mult α)
    (hdvd_root : ∀ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ mult α ∣ Dpole.block 0)
    {S_ord : Finset I} {expOrd : I → ℕ} {expPole : L → ℕ} {f : Polynomial L} {D_bound : ℕ}
    (hdeg_le : f.natDegree ≤ D_bound)
    (hord : ∀ j ∈ S_ord, (Polynomial.X - Polynomial.C (nodeL j)) ^ expOrd j ∣ f)
    (hpole : ∀ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ expPole α ∣ f)
    (hgt : D_bound < ∑ j ∈ S_ord, expOrd j + ∑ α ∈ R0, expPole α) :
    f = 0 := by
  classical
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  have hord_dvd : (∏ j ∈ S_ord, (Polynomial.X - Polynomial.C (nodeL j)) ^ expOrd j) ∣ f := by
    let S_nd : Finset L := S_ord.image nodeL
    have hprod_eq : ∏ j ∈ S_ord, (Polynomial.X - Polynomial.C (nodeL j)) ^ expOrd j =
        ∏ x ∈ S_nd, (Polynomial.X - Polynomial.C x) ^ (if hx : ∃ j, nodeL j = x then expOrd hx.choose else 0) := by
      rw [Finset.prod_image (fun j1 _ j2 _ h => hinj h)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hex : ∃ j', nodeL j' = nodeL j := ⟨j, rfl⟩
      rw [dif_pos hex, hinj hex.choose_spec]
    rw [hprod_eq]
    refine prod_X_sub_C_pow_dvd fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hex : ∃ j', nodeL j' = nodeL j := ⟨j, rfl⟩
    rw [dif_pos hex, hinj hex.choose_spec]; exact hord j hj
  have hpole_dvd : (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ expPole α) ∣ f :=
    prod_X_sub_C_pow_dvd hpole
  have hcop_op : IsCoprime (∏ j ∈ S_ord, (Polynomial.X - Polynomial.C (nodeL j)) ^ expOrd j)
      (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ expPole α) := by
    refine IsCoprime.prod_left fun j _ => IsCoprime.prod_right fun α hα => ?_
    have hne : nodeL j ≠ α := by
      intro heq; apply hnode j
      rw [heq]; exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (hdvd_root α hα) (by
        rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
          zero_pow (by have := hmult_pos α hα; omega)])
    exact ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr hne)).pow
  have hboth := hcop_op.mul_dvd hord_dvd hpole_dvd
  by_contra hne0
  have hle_deg := Polynomial.natDegree_le_of_dvd hboth hne0
  have hmon_ord : (∏ j ∈ S_ord, (Polynomial.X - Polynomial.C (nodeL j)) ^ expOrd j).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C _).pow _
  have hmon_pole : (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ expPole α).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun α _ => (Polynomial.monic_X_sub_C _).pow _
  have hdeg_prod : ((∏ j ∈ S_ord, (Polynomial.X - Polynomial.C (nodeL j)) ^ expOrd j) *
      (∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ expPole α)).natDegree =
      ∑ j ∈ S_ord, expOrd j + ∑ α ∈ R0, expPole α := by
    rw [Polynomial.natDegree_mul hmon_ord.ne_zero hmon_pole.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ (fun j _ => (Polynomial.monic_X_sub_C _).pow _),
      Polynomial.natDegree_prod_of_monic _ _ (fun α _ => (Polynomial.monic_X_sub_C _).pow _)]
    simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  rw [hdeg_prod] at hle_deg; omega

section D4

open Koala7000.Anchor25QCert.BranchAnchorD4

private def D4Kills {m : ℕ} (Dpole : PoleData m) (wordL : I → L) (V : Source2) : Prop :=
  ∀ (z : K) (S : Polynomial K) (hits : Finset I),
    MarkResidues Dpole z S → (liftPoly S).natDegree ≤ b7000 + m →
    T7014 ≤ hits.card → (∀ j ∈ hits, (liftPoly S).eval (nodeL j) = wordL j) →
    evalAt2 V z S = 0

private theorem d4_killer_or_budget {m H lamN : ℕ} {Dpole : PoleData m}
    {R0 : Finset L} {mult : L → ℕ} {ν : L → ℕ} {vx : I → ℕ}
    (wordL : I → L) (kind : Pricing) (V : Source2) (q : ℕ)
    (hm : mLoHi ≤ m) (hq : 1 ≤ q)
    (hshift : priceShift kind = q * b7014 + mLoHi - 2)
    (hLambdaShift : priceShift kind ≤ lamN)
    (hLambda : H - ∑ α ∈ R0, (ν α - (mult α + 2)) ≤ lamN)
    (hpoleLe : ∑ α ∈ R0, (ν α - (mult α + 2)) ≤ H)
    (hmult : ∑ α ∈ R0, mult α = m)
    (hnode : ∀ j : I, (Dpole.block 0).eval (nodeL j) ≠ 0)
    (hmult_pos : ∀ α ∈ R0, 0 < mult α)
    (hdvd_root : ∀ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ mult α ∣ Dpole.block 0)
    (hV : V ≠ 0)
    (hZE : ∀ e b x, coeffAt2 V e b x ≠ 0 → e 1 = 0 ∧ e 2 = 0)
    (hweight : ∀ e b x, coeffAt2 V e b x ≠ 0 →
      b + (b7000 + m) * e 0 + q * (b7000 + m) ≤ H + 2)
    (hmatch : ∀ (j : I) (z : K) (S : Polynomial K),
      (liftPoly S).eval (nodeL j) = wordL j →
      (Polynomial.X - Polynomial.C (nodeL j)) ^ insideOrder kind (vx j) ∣ evalAt2 V z S)
    (hunmatch : ∀ (j : I) (z : K) (S : Polynomial K),
      (Polynomial.X - Polynomial.C (nodeL j)) ^ outsideOrder kind (vx j) ∣ evalAt2 V z S)
    (hpole : ∀ (α : L), α ∈ R0 → ∀ (z : K) (S : Polynomial K), MarkResidues Dpole z S →
      (Polynomial.X - Polynomial.C α) ^ (ν α - q * mult α) ∣ evalAt2 V z S) :
    D4Kills Dpole wordL V ∨ ∃ nodes : Finset I, nodes.card = T7014 ∧
      (∑ j ∈ nodes, insideOrder kind (vx j)) +
        (∑ j ∈ nodesᶜ, outsideOrder kind (vx j)) ≤ lamN - priceShift kind := by
  classical
  by_cases h : ∃ nodes : Finset I, nodes.card = T7014 ∧
      (∑ j ∈ nodes, insideOrder kind (vx j)) +
        (∑ j ∈ nodesᶜ, outsideOrder kind (vx j)) ≤ lamN - priceShift kind
  · exact Or.inr h
  left
  intro z S hits hres hS hcard hhits
  obtain ⟨nodes, hsub, hsize⟩ := Finset.exists_subset_card_eq hcard
  let expOrd : I → ℕ := fun j =>
    if j ∈ nodes then insideOrder kind (vx j) else outsideOrder kind (vx j)
  have hsumOrd : ∑ j : I, expOrd j =
      (∑ j ∈ nodes, insideOrder kind (vx j)) + ∑ j ∈ nodesᶜ, outsideOrder kind (vx j) := by
    rw [← Finset.sum_add_sum_compl nodes expOrd]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => if_pos hj
    · exact Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_compl.mp hj)
  have hOrd : lamN - priceShift kind < ∑ j : I, expOrd j := by
    rw [hsumOrd]
    exact lt_of_not_ge fun hp => h ⟨nodes, hsize, hp⟩
  have hqadd : ∀ x : ℕ, q * x = (q-1) * x + x := by
    intro x
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hq]
  have hpoleSave : ∑ α ∈ R0, (ν α - (mult α + 2)) ≤
      (∑ α ∈ R0, (ν α - q * mult α)) + (q-1) * m := by
    rw [← hmult, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun α _ => by have := hqadd (mult α); omega
  have hqWeight : q * (b7000+m) ≤ H+2 := by
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hV
    obtain ⟨b, hb⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he)
    obtain ⟨x, hx⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb)
    have := hweight e b x (MvPolynomial.mem_support_iff.mp hx)
    omega
  have hb : b7000 = b7014 := rfl
  have hshiftExpand : priceShift kind + 2 = q*b7014 + mLoHi := by
    have hTwo : 2 ≤ mLoHi := by decide
    omega
  have hqExpand : q*(b7000+m) = q*b7014 + (q-1)*m + m := by
    rw [Nat.mul_add, hb, hqadd m]
    ring
  have hDegree := evalAt2_natDegree_le_of_ZE_free
    (k := b7000+m) (W := H+2-q*(b7000+m)) (Q := V) (fun e b x hnz => by
      have hwt := hweight e b x hnz
      exact ⟨(hZE e b x hnz).1, (hZE e b x hnz).2, by omega⟩) z S hS
  exact eq_zero_of_ord_and_pole_dvd (S_ord := Finset.univ) (expOrd := expOrd)
    (expPole := fun α => ν α - q * mult α) hnode hmult_pos hdvd_root hDegree
    (fun j _ => by
      by_cases hj : j ∈ nodes
      · simpa only [expOrd, if_pos hj] using hmatch j z S (hhits j (hsub hj))
      · simpa only [expOrd, if_neg hj] using hunmatch j z S)
    (fun α hα => hpole α hα z S hres) (by omega)

private def D4Result {m : ℕ} (Dpole : PoleData m) (wordL : I → L)
    (a lamN : ℕ) (vx : I → ℕ) : Prop :=
    (∃ V : Source2, V ≠ 0 ∧ IsOnePole V ∧
      (∀ e b x, coeffAt2 V e b x ≠ 0 → e 0 ≤ 4 ∧ e 1 = 0 ∧ e 2 = 0 ∧ x 0 ≤ a) ∧
      D4Kills Dpole wordL V) ∨
    ∃ (row : Piece) (kind : Pricing), checkAtHeight hMaxHi kind row = true ∧
      row.lo ≤ lamN ∧ lamN ≤ row.hi ∧
      397 * (∑ j : I, rankCost row a (vx j)) ≤ weightedPrice kind row a lamN ∧
      0 < 397 * numerator row a lamN - weightedPrice kind row a lamN

private theorem anchor_d4_price_or_killer {m a H lamN : ℕ}
    {Dpole : PoleData m} (Crt : CRTLift Dpole) (wordL : I → L)
    {R0 : Finset L} {mult : L → ℕ} {θ : Source2}
    (hm : mLoHi ≤ m)
    (hLambda : H - ∑ α ∈ R0, (localVal α (mult α) (singleLift 0 Crt) θ - (mult α + 2)) ≤ lamN)
    (hpoleLe : ∑ α ∈ R0, (localVal α (mult α) (singleLift 0 Crt) θ - (mult α + 2)) ≤ H)
    (hmult : ∑ α ∈ R0, mult α = m)
    (hnode : ∀ j : I, (Dpole.block 0).eval (nodeL j) ≠ 0)
    (hmult_pos : ∀ α ∈ R0, 0 < mult α)
    (hdvd_root : ∀ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ mult α ∣ Dpole.block 0)
    (hθ1 : IsOnePole θ) (hθne : θ ≠ 0)
    (hθ_rect : θ ∈ TriRectAmbient 4 2 2 1 a 0)
    (hθ_wt : ∀ m0 ∈ (toPoly5 θ).support,
      m0 4 + (b7000+m) * (m0 0 + m0 1 + m0 2) - (m0 1 + 2 * m0 2) ≤ H)
    (hh : (exactCaps (b7000+m) θ).2.2.1 = 1)
    (hvx : ∀ j : I, localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ ≤ 6)
    (ha : 1 ≤ a) (haMax : a ≤ 398)
    (hlam : 528029 ≤ lamN) (hlam' : lamN ≤ 652507) :
    D4Result Dpole wordL a lamN (fun j => localVal (nodeL j) 1
      (Polynomial.C (algebraMap L SeedField (wordL j))) θ) := by
  classical
  let vx (j : I) := localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ
  let ν (α : L) := localVal α (mult α) (singleLift 0 Crt) θ
  have hk : 2 ≤ b7000+m := by have : b7000 = 131071 := rfl; omega
  have hc := wider_height_checks
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hFHead, hAHead⟩, hFTail⟩, hF2Tail⟩, hATail⟩ := hc
  have finish (kind : Pricing) (V : Source2) (q : ℕ) (rows : List Piece) (l r : ℕ)
      (hcover : coverAtHeight hMaxHi kind l r rows = true) (hl : l ≤ lamN) (hr : lamN ≤ r)
      (hq : 1 ≤ q) (hshift : priceShift kind = q*b7014 + mLoHi - 2)
      (hne : V ≠ 0) (h1p : IsOnePole V)
      (hsp : ∀ e b x, coeffAt2 V e b x ≠ 0 → e 0 ≤ 4 ∧ e 1 = 0 ∧ e 2 = 0 ∧ x 0 ≤ a)
      (hwt : ∀ e b x, coeffAt2 V e b x ≠ 0 → b+(b7000+m)*e 0+q*(b7000+m) ≤ H+2)
      (hIn : ∀ (j : I) (z : K) (S : Polynomial K), (liftPoly S).eval (nodeL j) = wordL j →
        (Polynomial.X - Polynomial.C (nodeL j)) ^ insideOrder kind (vx j) ∣ evalAt2 V z S)
      (hOut : ∀ (j : I) (z : K) (S : Polynomial K),
        (Polynomial.X - Polynomial.C (nodeL j)) ^ outsideOrder kind (vx j) ∣ evalAt2 V z S)
      (hPole : ∀ (α : L), α ∈ R0 → ∀ (z : K) (S : Polynomial K), MarkResidues Dpole z S →
        (Polynomial.X - Polynomial.C α) ^ (ν α - q*mult α) ∣ evalAt2 V z S) :
      D4Result Dpole wordL a lamN vx := by
    have hsShift : priceShift kind ≤ lamN :=
      (show priceShift kind ≤ 528029 by cases kind <;> decide).trans hlam
    rcases d4_killer_or_budget wordL kind V q hm hq hshift hsShift hLambda hpoleLe
      hmult hnode hmult_pos hdvd_root hne
      (fun e b x hnz => ⟨(hsp e b x hnz).2.1, (hsp e b x hnz).2.2.1⟩) hwt hIn hOut hPole
        with hKill | ⟨nodes, hcard, hBudget⟩
    · exact Or.inl ⟨V, hne, h1p, hsp, hKill⟩
    · obtain ⟨row, _hRow, hCheck, hlo, hhi, hSurplus⟩ := coverAtHeight_weighted_margin hcover hl hr ha haMax
      exact Or.inr ⟨row, kind, hCheck, hlo, hhi,
        rank_cost_le_weighted_price kind row a lamN vx nodes
          ProximityPrize.Benchmark.IRSProfile.card_index hcard hvx ha haMax hBudget, hSurplus⟩
  have viaF (i : ℕ) (hi : 1 ≤ i) (hne : index2F i θ ≠ 0) (kind : Pricing)
      (hshift : priceShift kind = (i+1)*b7014 + mLoHi - 2)
      (hinside : ∀ v : ℕ, insideOrder kind v = psiIndex2 v i)
      (hOut : ∀ (j : I) (z : K) (S : Polynomial K),
        (Polynomial.X - Polynomial.C (nodeL j)) ^ outsideOrder kind (vx j) ∣ evalAt2 (index2F i θ) z S)
      (rows : List Piece) (l r : ℕ) (hcover : coverAtHeight hMaxHi kind l r rows = true)
      (hl : l ≤ lamN) (hr : lamN ≤ r) : D4Result Dpole wordL a lamN vx := by
    apply finish kind (index2F i θ) (i+1) rows l r hcover hl hr (by omega) hshift
      hne (isOnePole_index2F i hθ1) (index2F_support_bound i hθ_rect)
      (index2F_weight_bound hi hθ1 hθ_wt hk) ?_ hOut ?_
    · intro j z S he
      rw [hinside]
      exact evalAt2_div_of_local_ord (nodeL j) (wordL j)
        (index2_ord_dvd_F hi hθ_rect (nodeL j) (wordL j)) he
    · intro α hα z S hres
      exact evalAt2_div_of_local_pole Crt α (hdvd_root α hα)
        (index2_pole_dvd hi hθ_rect α (mult α) (singleLift 0 Crt)).2 hres
  have viaA (kind : Pricing) (hshift : priceShift kind = 1*b7014+mLoHi-2)
      (hinside : ∀ v : ℕ, insideOrder kind v = v-1)
      (hOut : ∀ (j : I) (z : K) (S : Polynomial K),
        (Polynomial.X - Polynomial.C (nodeL j)) ^ outsideOrder kind (vx j) ∣ evalAt2 (index2A θ) z S)
      (rows : List Piece) (l r : ℕ) (hcover : coverAtHeight hMaxHi kind l r rows = true)
      (hl : l ≤ lamN) (hr : lamN ≤ r) : D4Result Dpole wordL a lamN vx := by
    apply finish kind (index2A θ) 1 rows l r hcover hl hr (by decide) hshift
      (index2A_ne_zero hθ1 hθne hθ_rect hh) (isOnePole_index2A hθ1) ?_ ?_ ?_ hOut ?_
    · intro e b x hnz
      exact ⟨(index2A_support_bound hθ_rect e b x hnz).1.trans (by decide),
        (index2A_support_bound hθ_rect e b x hnz).2⟩
    · intro e b x hnz
      simpa only [Nat.one_mul] using index2A_weight_bound hθ1 hθ_wt hk e b x hnz
    · intro j z S he
      rw [hinside]
      exact evalAt2_div_of_local_ord (nodeL j) (wordL j) (index2_ord_dvd_A hθ_rect (nodeL j) (wordL j)) he
    · intro α hα z S hres
      simpa only [Nat.one_mul] using evalAt2_div_of_local_pole Crt α (hdvd_root α hα)
        (index2_pole_dvd (show 1 ≤ 1 from le_rfl) hθ_rect α (mult α) (singleLift 0 Crt)).1 hres
  by_cases hF1 : index2F 1 θ = 0
  · by_cases hHead : lamN ≤ 573714
    · apply viaA .aux rfl (by intro v; rfl) ?_ _ _ _ hAHead hlam hHead
      intro j z S
      by_cases hj : 3 ≤ vx j
      · have hchar : ((((1 : ℕ)+2).choose 1 : ℕ) : L) ≠ 0 := by
          intro hz; rw [CharP.cast_eq_zero_iff L K1.p] at hz
          exact (by decide : ¬ K1.p ∣ 3) hz
        simpa only [outsideOrder, if_pos hj, pow_one] using
          index2_ord_dvd_A_unmatched (show 1 ≤ 1 from le_rfl) (show 4 ≤ 1+3 by decide)
            hθ_rect hF1 hchar (nodeL j) (wordL j) hj z S
      · simp [outsideOrder, hj]
    · by_cases hF2 : index2F 2 θ = 0
      · apply viaA .auxLinear rfl (by intro v; rfl) ?_ _ _ _ hATail (by omega) hlam'
        intro j z S
        have hcharL : (3 : L) ≠ 0 := by
          intro hz
          have hc : ((3 : ℕ) : L) = 0 := hz
          rw [CharP.cast_eq_zero_iff L K1.p] at hc
          exact (by decide : ¬ K1.p ∣ 3) hc
        have hchar : (3 : SeedField) ≠ 0 := by
          intro hz
          apply hcharL
          apply (algebraMap L SeedField).injective
          simpa only [map_ofNat, map_zero] using hz
        exact index2A_unmatched_dvd_of_F1_F2_zero hθ_rect hF1 hF2 hchar (nodeL j) (wordL j) z S
      · exact viaF 2 (by decide) hF2 .second rfl (by intro v; rfl)
          (fun j z S => index2F_two_unmatched_dvd hθ_rect (nodeL j) (wordL j) z S)
          _ _ _ hF2Tail (by omega) hlam'
  · by_cases hHead : lamN ≤ 573714
    · exact viaF 1 le_rfl hF1 .first rfl (by intro v; rfl) (by simp [outsideOrder])
        _ _ _ hFHead hlam hHead
    · exact viaF 1 le_rfl hF1 .first rfl (by intro v; rfl) (by simp [outsideOrder])
        _ _ _ hFTail (by omega) hlam'

end D4

/-- Modular helper 1: Given `CertWitness` bonus mode `0, 1, 2`, either produce an explicit
`(Z, E)`-free `thm:index2` witness set `Vs` killing every retained shift, OR prove the
ordinary-node codimension upper bound `397 * ∑ j : I, fv (vx j) ≤ mcostNum`. -/
private theorem anchor_25q_bonus_or_mcost
    (isHi : Bool) {m mLo d r h a H lamN : ℕ}
    {Dpole : PoleData m} (Crt : CRTLift Dpole) (wordL : I → L)
    {R0 : Finset L} {mult : L → ℕ}
    {θ : Source2}
    (hmLo : mLo ≤ m)
    (hlam_lower : lamN ≥ H - ∑ α ∈ R0, (localVal α (mult α) (singleLift 0 Crt) θ - (mult α + 2)))
    (hpoleSave_le_H : ∑ α ∈ R0, (localVal α (mult α) (singleLift 0 Crt) θ - (mult α + 2)) ≤ H)
    (hnode : ∀ j : I, (Dpole.block 0).eval (nodeL j) ≠ 0)
    (hsum_mult : ∑ α ∈ R0, mult α = m)
    (hmult_pos : ∀ α ∈ R0, 0 < mult α)
    (hdvd_root : ∀ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ mult α ∣ Dpole.block 0)
    (hθ1 : IsOnePole θ) (hθne : θ ≠ 0)
    (hθ_rect : θ ∈ TriRectAmbient d r r h a 0)
    (hθ_wt : ∀ m0 ∈ (toPoly5 θ).support,
      m0 4 + (b7000 + m) * (m0 0 + m0 1 + m0 2) - (m0 1 + 2 * m0 2) ≤ H)
    (hh_caps : (exactCaps (b7000 + m) θ).2.2.1 = h)
    (hvx_le : ∀ j : I, localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ ≤ d + r)
    {I_star0 : Finset I} (hIstar0_card : I_star0.card = T7014)
    (hIstar0_le_lam : ∑ j ∈ I_star0,
      localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ ≤ lamN)
    {bk : BankSpec} {s c bonusMode : ℕ} {mcNum p2Num p3Num : ℤ}
    (hbonus_prop : bonusMode = 0 ∨ (isHi = true ∧ r = 2 ∧ h = 1 ∧
      ((bonusMode = 1 ∧ d ≤ 4) ∨ (bonusMode = 2 ∧ (d = 4 ∨ d = 5)))))
    (hp2_nn : 0 ≤ p2Num) (hp3_nn : 0 ≤ p3Num)
    (hfv_bounds :
      let D2 := bk.D - d; let w2 := bk.w - r; let u2 := bk.u - h
      let fv := fun v : ℕ =>
        let dep := s - c * v
        ((bk.A + 1 : ℕ) : ℤ) * (triRank dep bk.D bk.w bk.w bk.u : ℤ) -
        (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) * (triRank (dep - v) D2 w2 w2 u2 : ℤ)
      (∀ v ≤ d + r, 397 * fv v ≤ mcNum) ∧
      (bonusMode = 0 → ∀ v ≤ d + r, 397 * fv v - p3Num * (v : ℤ) ≤ p2Num) ∧
      (bonusMode = 1 →
        397 * fv 0 + 2 * p2Num ≤ mcNum ∧
        397 * fv 1 + 2 * p2Num ≤ mcNum ∧
        397 * fv 2 + p2Num ≤ mcNum) ∧
      (bonusMode = 2 →
        397 * fv 0 + 3 * p2Num ≤ mcNum ∧
        397 * fv 1 + 3 * p2Num ≤ mcNum ∧
        397 * fv 2 + 2 * p2Num ≤ mcNum ∧
        397 * fv 3 + p2Num ≤ mcNum ∧
        397 * fv 0 + 2 * p3Num ≤ mcNum ∧
        397 * fv 1 + 2 * p3Num ≤ mcNum ∧
        397 * fv 2 + 2 * p3Num ≤ mcNum ∧
        397 * fv 3 + p3Num ≤ mcNum)) :
    let vx : I → ℕ := fun j => localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ
    let D2 := bk.D - d; let w2 := bk.w - r; let u2 := bk.u - h
    let fv : ℕ → ℤ := fun v =>
      ((bk.A + 1 : ℕ) : ℤ) * (triRank (s - c * v) bk.D bk.w bk.w bk.u : ℤ) -
      (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) * (triRank (s - c * v - v) D2 w2 w2 u2 : ℤ)
    let mcostNum : ℤ :=
      if bonusMode = 0 then ((n7014 - T7014 : ℕ) : ℤ) * mcNum + (T7014 : ℤ) * p2Num + (lamN : ℤ) * p3Num
      else if bonusMode = 1 then
        (n7014 : ℤ) * mcNum + p2Num * (max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) - ((n7014 + T7014 : ℕ) : ℤ))
      else
        (n7014 : ℤ) * mcNum +
          max (p2Num * (max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) - ((n7014 + 2 * T7014 : ℕ) : ℤ)))
              (p3Num * (max (0 : ℤ) ((lamN : ℤ) - 3 * b7014 + 2 - (mLo : ℤ)) - ((2 * T7014 : ℕ) : ℤ)))
    (∃ Vs : Finset Source2,
      Vs.card ≤ (if isHi = true ∧ r = 2 ∧ h = 1 ∧ d ≤ 5 then 2 else 0) ∧
      (∀ V ∈ Vs, V ≠ 0 ∧ IsOnePole V ∧
        ∀ e b s', coeffAt2 V e b s' ≠ 0 → e 0 ≤ d ∧ e 1 = 0 ∧ e 2 = 0 ∧ s' 0 ≤ a) ∧
      ∀ (z : K) (S : Polynomial K) (hits : Finset I),
        MarkResidues Dpole z S →
        (liftPoly S).natDegree ≤ b7000 + m →
        T7014 ≤ hits.card →
        (∀ j ∈ hits, (liftPoly S).eval (nodeL j) = wordL j) →
        ∃ V ∈ Vs, evalAt2 V z S = 0) ∨
    397 * ∑ j : I, fv (vx j) ≤ mcostNum := by
  classical
  dsimp only
  set k := b7000 + m
  have hk2 : 2 ≤ k := by dsimp only [k]; unfold b7000; omega
  set vx : I → ℕ := fun j => localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ
  set να : L → ℕ := fun α => localVal α (mult α) (singleLift 0 Crt) θ
  set poleSave : ℕ := ∑ α ∈ R0, (να α - (mult α + 2))
  set D2 := bk.D - d
  set w2 := bk.w - r
  set u2 := bk.u - h
  set fv : ℕ → ℤ := fun v =>
    ((bk.A + 1 : ℕ) : ℤ) * (triRank (s - c * v) bk.D bk.w bk.w bk.u : ℤ) -
    (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) * (triRank (s - c * v - v) D2 w2 w2 u2 : ℤ)
  set mcostNum : ℤ :=
    if bonusMode = 0 then ((n7014 - T7014 : ℕ) : ℤ) * mcNum + (T7014 : ℤ) * p2Num + (lamN : ℤ) * p3Num
    else if bonusMode = 1 then
      (n7014 : ℤ) * mcNum + p2Num * (max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) - ((n7014 + T7014 : ℕ) : ℤ))
    else
      (n7014 : ℤ) * mcNum +
        max (p2Num * (max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) - ((n7014 + 2 * T7014 : ℕ) : ℤ)))
            (p3Num * (max (0 : ℤ) ((lamN : ℤ) - 3 * b7014 + 2 - (mLo : ℤ)) - ((2 * T7014 : ℕ) : ℤ)))
  rcases hbonus_prop with hbm0 | ⟨hisHi_t, hr_eq, hh_eq, hbm_cases⟩
  · -- `bonusMode = 0`: direct supporting-line bound on `I_star0`!
    right
    have hmcost_eq : mcostNum = ((n7014 - T7014 : ℕ) : ℤ) * mcNum + (T7014 : ℤ) * p2Num + (lamN : ℤ) * p3Num := by
      dsimp only [mcostNum]; rw [if_pos hbm0]
    rw [hmcost_eq, Finset.mul_sum, ← Finset.sum_add_sum_compl I_star0]
    have h1 : ∑ j ∈ I_star0, 397 * fv (vx j) ≤ (T7014 : ℤ) * p2Num + (lamN : ℤ) * p3Num := by
      have hpt : ∀ j ∈ I_star0, 397 * fv (vx j) ≤ p2Num + p3Num * (vx j : ℤ) := fun j _ => by
        have := hfv_bounds.2.1 hbm0 (vx j) (hvx_le j); linarith
      refine le_trans (Finset.sum_le_sum hpt) ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hIstar0_card, ← Finset.mul_sum]
      have hsum_cast : (∑ j ∈ I_star0, (vx j : ℤ)) ≤ (lamN : ℤ) := by exact_mod_cast hIstar0_le_lam
      linarith [mul_le_mul_of_nonneg_left hsum_cast hp3_nn]
    have h2 : ∑ j ∈ I_star0ᶜ, 397 * fv (vx j) ≤ ((n7014 - T7014 : ℕ) : ℤ) * mcNum := by
      have hpt : ∀ j ∈ I_star0ᶜ, 397 * fv (vx j) ≤ mcNum := fun j _ =>
        hfv_bounds.1 (vx j) (hvx_le j)
      refine le_trans (Finset.sum_le_sum hpt) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_I0 : Fintype.card I = n7014 := ProximityPrize.Benchmark.IRSProfile.card_index
      have hcard_c : I_star0ᶜ.card = n7014 - T7014 := by
        rw [Finset.card_compl, hIstar0_card, hcard_I0]
      rw [hcard_c]
    linarith
  · -- `bonusMode ∈ {1, 2}` (`isHi = true, r = 2, h = 1, d ≤ 5`): Theorem `thm:index2`!
    have hd_le5 : d ≤ 5 := by rcases hbm_cases with ⟨_, h⟩ | ⟨_, h | h⟩ <;> omega
    have hi1 : 1 ≤ bonusMode := by rcases hbm_cases with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hd_i : d ≤ bonusMode + 3 := by rcases hbm_cases with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
    have hθ_rect2 : θ ∈ TriRectAmbient d 2 2 1 a 0 := by simpa [hr_eq, hh_eq] using hθ_rect
    have hchar : (((bonusMode + 2).choose bonusMode : ℕ) : L) ≠ 0 := by
      intro h0
      rw [CharP.cast_eq_zero_iff L K1.p] at h0
      have hp_val : K1.p = 2130706433 := rfl
      rw [hp_val] at h0
      rcases hbm_cases with ⟨hbm1, _⟩ | ⟨hbm2, _⟩
      · rw [hbm1] at h0; norm_num [Nat.choose] at h0
      · rw [hbm2] at h0; norm_num [Nat.choose] at h0
    have hcond_true : (isHi = true ∧ r = 2 ∧ h = 1 ∧ d ≤ 5) := ⟨hisHi_t, hr_eq, hh_eq, hd_le5⟩
    have hcard_I : Fintype.card I = n7014 := ProximityPrize.Benchmark.IRSProfile.card_index
    by_cases hF_ne : index2F bonusMode θ ≠ 0
    · -- Subcase A: `index2F bonusMode θ ≠ 0`!
      by_cases hExF : ∃ I_star : Finset I,
          I_star.card = T7014 ∧
          (∑ j ∈ I_star, psiIndex2 (vx j) bonusMode) + (bonusMode + 1) * k ≤ lamN + 2 + bonusMode * m
      · right
        obtain ⟨I_star, hIstar_card, hIstar_psi⟩ := hExF
        have hk_eq : k = b7014 + m := rfl
        have hpsi_bd : (∑ j ∈ I_star, psiIndex2 (vx j) bonusMode) + (bonusMode + 1) * b7014 + m ≤ lamN + 2 := by
          rw [hk_eq] at hIstar_psi
          have : (bonusMode + 1) * (b7014 + m) = (bonusMode + 1) * b7014 + m + bonusMode * m := by ring
          omega
        rcases hbm_cases with ⟨hbm1, _⟩ | ⟨hbm2, _⟩
        · -- `bonusMode = 1`:
          have hmcost_eq : mcostNum =
              (n7014 : ℤ) * mcNum + p2Num * (max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) - ((n7014 + T7014 : ℕ) : ℤ)) := by
            dsimp only [mcostNum]; rw [hbm1]; simp
          rw [hmcost_eq]
          have hdef_b := hfv_bounds.2.2.1 hbm1
          let def1 : ℕ → ℕ := fun v => if v ≤ 1 then 2 else if v = 2 then 1 else 0
          have hfv_def1 : ∀ v ≤ d + r, 397 * fv v ≤ mcNum - p2Num * (def1 v : ℤ) := fun v hv => by
            dsimp only [def1]
            split_ifs with h1 h2
            · obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
              · simp only [Nat.cast_ofNat]; linarith [hdef_b.1]
              · simp only [Nat.cast_ofNat]; linarith [hdef_b.2.1]
            · subst h2; simp only [Nat.cast_one, mul_one]; linarith [hdef_b.2.2]
            · simp only [Nat.cast_zero, mul_zero, sub_zero]; exact hfv_bounds.1 v hv
          have hpsi_def1 : ∀ v : ℕ, 2 ≤ psiIndex2 v 1 + def1 v := fun v => by
            unfold psiIndex2; dsimp only [def1]; split_ifs <;> omega
          have hsum_def1 : 2 * T7014 ≤ (∑ j ∈ I_star, psiIndex2 (vx j) 1) + ∑ j ∈ I_star, def1 (vx j) := by
            rw [← Finset.sum_add_distrib]
            calc 2 * T7014 = ∑ _j ∈ I_star, 2 := by rw [Finset.sum_const, smul_eq_mul, hIstar_card, mul_comm]
              _ ≤ ∑ j ∈ I_star, (psiIndex2 (vx j) 1 + def1 (vx j)) := Finset.sum_le_sum fun j _ => hpsi_def1 (vx j)
          have hsum_Istar : 397 * ∑ j ∈ I_star, fv (vx j) ≤
              (T7014 : ℤ) * mcNum - p2Num * (∑ j ∈ I_star, (def1 (vx j) : ℤ)) := by
            rw [Finset.mul_sum]
            refine le_trans (Finset.sum_le_sum fun j _ => hfv_def1 (vx j) (hvx_le j)) ?_
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hIstar_card, ← Finset.mul_sum]
          have hsum_compl : 397 * ∑ j ∈ I_starᶜ, fv (vx j) ≤ ((n7014 - T7014 : ℕ) : ℤ) * mcNum := by
            rw [Finset.mul_sum]
            refine le_trans (Finset.sum_le_sum fun j _ => hfv_bounds.1 (vx j) (hvx_le j)) ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard_c : I_starᶜ.card = n7014 - T7014 := by rw [Finset.card_compl, hIstar_card, hcard_I]
            rw [hcard_c]
          have hdef_ge : ((n7014 + T7014 : ℕ) : ℤ) - max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) ≤
              ∑ j ∈ I_star, (def1 (vx j) : ℤ) := by
            rw [hbm1] at hpsi_bd
            have hpos_lam : (0 : ℤ) ≤ (lamN : ℤ) - b7014 + 2 := by
              have h1 : b7014 ≤ lamN + 2 := by omega
              omega
            rw [max_eq_right hpos_lam]
            have hcast_def : (∑ j ∈ I_star, (def1 (vx j) : ℤ)) = ((∑ j ∈ I_star, def1 (vx j) : ℕ) : ℤ) := by push_cast; rfl
            rw [hcast_def]
            have hn : n7014 = 262144 := rfl
            have hT : T7014 = 179147 := rfl
            have hb : b7014 = 131071 := rfl
            omega
          have hmul_p2 := mul_le_mul_of_nonneg_left hdef_ge hp2_nn
          have htot : 397 * ∑ j : I, fv (vx j) = 397 * ∑ j ∈ I_star, fv (vx j) + 397 * ∑ j ∈ I_starᶜ, fv (vx j) := by
            rw [← mul_add, Finset.sum_add_sum_compl]
          have hnT : (T7014 : ℤ) + ((n7014 - T7014 : ℕ) : ℤ) = (n7014 : ℤ) := by
            have hle : T7014 ≤ n7014 := by unfold T7014 n7014; omega
            rw [Nat.cast_sub hle]; ring
          have hmc_add : (T7014 : ℤ) * mcNum + ((n7014 - T7014 : ℕ) : ℤ) * mcNum = (n7014 : ℤ) * mcNum := by
            rw [← add_mul, hnT]
          have hp2_neg : -(p2Num * (((n7014 + T7014 : ℕ) : ℤ) - max (0 : ℤ) ((lamN : ℤ) - b7014 + 2))) =
              p2Num * (max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) - ((n7014 + T7014 : ℕ) : ℤ)) := by ring
          linarith only [htot, hsum_Istar, hsum_compl, hmul_p2, hmc_add, hp2_neg]
        · -- `bonusMode = 2`:
          have hmcost_ge : (n7014 : ℤ) * mcNum +
              p3Num * (max (0 : ℤ) ((lamN : ℤ) - 3 * b7014 + 2 - (mLo : ℤ)) - ((2 * T7014 : ℕ) : ℤ)) ≤ mcostNum := by
            dsimp only [mcostNum]; rw [hbm2]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
            linarith [le_max_right
              (p2Num * (max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) - ((n7014 + 2 * T7014 : ℕ) : ℤ)))
              (p3Num * (max (0 : ℤ) ((lamN : ℤ) - 3 * b7014 + 2 - (mLo : ℤ)) - ((2 * T7014 : ℕ) : ℤ)))]
          have hdef_b := hfv_bounds.2.2.2 hbm2
          let def2F : ℕ → ℕ := fun v => if v ≤ 2 then 2 else if v = 3 then 1 else 0
          have hfv_def2F : ∀ v ≤ d + r, 397 * fv v ≤ mcNum - p3Num * (def2F v : ℤ) := fun v hv => by
            dsimp only [def2F]
            split_ifs with h1 h2
            · obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
              · simp only [Nat.cast_ofNat]; linarith [hdef_b.2.2.2.2.1]
              · simp only [Nat.cast_ofNat]; linarith [hdef_b.2.2.2.2.2.1]
              · simp only [Nat.cast_ofNat]; linarith [hdef_b.2.2.2.2.2.2.1]
            · subst h2; simp only [Nat.cast_one, mul_one]; linarith [hdef_b.2.2.2.2.2.2.2]
            · simp only [Nat.cast_zero, mul_zero, sub_zero]; exact hfv_bounds.1 v hv
          have hpsi_def2F : ∀ v : ℕ, 2 ≤ psiIndex2 v 2 + def2F v := fun v => by
            unfold psiIndex2; dsimp only [def2F]; split_ifs <;> omega
          have hsum_def2F : 2 * T7014 ≤ (∑ j ∈ I_star, psiIndex2 (vx j) 2) + ∑ j ∈ I_star, def2F (vx j) := by
            rw [← Finset.sum_add_distrib]
            calc 2 * T7014 = ∑ _j ∈ I_star, 2 := by rw [Finset.sum_const, smul_eq_mul, hIstar_card, mul_comm]
              _ ≤ ∑ j ∈ I_star, (psiIndex2 (vx j) 2 + def2F (vx j)) := Finset.sum_le_sum fun j _ => hpsi_def2F (vx j)
          have hsum_Istar : 397 * ∑ j ∈ I_star, fv (vx j) ≤
              (T7014 : ℤ) * mcNum - p3Num * (∑ j ∈ I_star, (def2F (vx j) : ℤ)) := by
            rw [Finset.mul_sum]
            refine le_trans (Finset.sum_le_sum fun j _ => hfv_def2F (vx j) (hvx_le j)) ?_
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hIstar_card, ← Finset.mul_sum]
          have hsum_compl : 397 * ∑ j ∈ I_starᶜ, fv (vx j) ≤ ((n7014 - T7014 : ℕ) : ℤ) * mcNum := by
            rw [Finset.mul_sum]
            refine le_trans (Finset.sum_le_sum fun j _ => hfv_bounds.1 (vx j) (hvx_le j)) ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard_c : I_starᶜ.card = n7014 - T7014 := by rw [Finset.card_compl, hIstar_card, hcard_I]
            rw [hcard_c]
          have hdef_ge : ((2 * T7014 : ℕ) : ℤ) - max (0 : ℤ) ((lamN : ℤ) - 3 * b7014 + 2 - (mLo : ℤ)) ≤
              ∑ j ∈ I_star, (def2F (vx j) : ℤ) := by
            rw [hbm2] at hpsi_bd
            have hpos_lam : (0 : ℤ) ≤ (lamN : ℤ) - 3 * b7014 + 2 - (mLo : ℤ) := by omega
            rw [max_eq_right hpos_lam]
            have hcast_def : (∑ j ∈ I_star, (def2F (vx j) : ℤ)) = ((∑ j ∈ I_star, def2F (vx j) : ℕ) : ℤ) := by push_cast; rfl
            rw [hcast_def]; omega
          have hmul_p3 := mul_le_mul_of_nonneg_left hdef_ge hp3_nn
          have htot : 397 * ∑ j : I, fv (vx j) = 397 * ∑ j ∈ I_star, fv (vx j) + 397 * ∑ j ∈ I_starᶜ, fv (vx j) := by
            rw [← mul_add, Finset.sum_add_sum_compl]
          have hnT : (T7014 : ℤ) + ((n7014 - T7014 : ℕ) : ℤ) = (n7014 : ℤ) := by
            have hle : T7014 ≤ n7014 := by unfold T7014 n7014; omega
            rw [Nat.cast_sub hle]; ring
          have hmc_add : (T7014 : ℤ) * mcNum + ((n7014 - T7014 : ℕ) : ℤ) * mcNum = (n7014 : ℤ) * mcNum := by
            rw [← add_mul, hnT]
          have hp3_neg : -(p3Num * (((2 * T7014 : ℕ) : ℤ) - max (0 : ℤ) ((lamN : ℤ) - 3 * b7014 + 2 - (mLo : ℤ)))) =
              p3Num * (max (0 : ℤ) ((lamN : ℤ) - 3 * b7014 + 2 - (mLo : ℤ)) - ((2 * T7014 : ℕ) : ℤ)) := by ring
          linarith only [htot, hsum_Istar, hsum_compl, hmul_p3, hmc_add, hp3_neg, hmcost_ge]
      · -- NO `I_star` for `index2F bonusMode θ` -> `Vs = {index2F bonusMode θ}` kills EVERY shift!
        left
        set V := index2F bonusMode θ
        refine ⟨{V}, by rw [if_pos hcond_true, Finset.card_singleton]; omega, ?_, ?_⟩
        · intro V' hV'
          rw [Finset.mem_singleton] at hV'; subst hV'
          exact ⟨hF_ne, isOnePole_index2F bonusMode hθ1, index2F_support_bound bonusMode hθ_rect2⟩
        · intro z S hits hres hS hcard hhits
          refine ⟨V, Finset.mem_singleton_self V, ?_⟩
          obtain ⟨I0, hI0_sub, hI0_card⟩ := Finset.exists_subset_card_eq hcard
          have hgt_F : lamN + 2 + bonusMode * m <
              (∑ j ∈ I0, psiIndex2 (vx j) bonusMode) + (bonusMode + 1) * k := by
            by_contra hle; exact hExF ⟨I0, hI0_card, by omega⟩
          have hik_le : (bonusMode + 1) * k ≤ H + 2 := by
            obtain ⟨e0, he0⟩ := MvPolynomial.support_nonempty.mpr hF_ne
            obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he0)
            obtain ⟨s0, hs0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb0)
            have hbd := index2F_weight_bound hi1 hθ1 hθ_wt hk2 e0 b0 s0 (MvPolynomial.mem_support_iff.mp hs0)
            omega
          have hdeg_V : (evalAt2 V z S).natDegree ≤ H + 2 - (bonusMode + 1) * k :=
            evalAt2_natDegree_le_of_ZE_free (fun e b s' hnz => by
              have hsp := index2F_support_bound bonusMode hθ_rect2 e b s' hnz
              have hwt := index2F_weight_bound hi1 hθ1 hθ_wt hk2 e b s' hnz
              exact ⟨hsp.2.1, hsp.2.2.1, by omega⟩) z S hS
          have hpole_ge : poleSave ≤ (∑ α ∈ R0, (να α - (bonusMode + 1) * mult α)) + bonusMode * m := by
            have h1 : poleSave ≤ ∑ α ∈ R0, ((να α - (bonusMode + 1) * mult α) + bonusMode * mult α) :=
              Finset.sum_le_sum fun α _ => by
                have : (bonusMode + 1) * mult α = mult α + bonusMode * mult α := by ring
                omega
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_mult] at h1; exact h1
          exact eq_zero_of_ord_and_pole_dvd
            (expOrd := fun j => psiIndex2 (vx j) bonusMode)
            (expPole := fun α => να α - (bonusMode + 1) * mult α)
            hnode hmult_pos hdvd_root hdeg_V
            (fun j hj => evalAt2_div_of_local_ord (nodeL j) (wordL j)
              (index2_ord_dvd_F hi1 hθ_rect2 (nodeL j) (wordL j)) (hhits j (hI0_sub hj)))
            (fun α hα => evalAt2_div_of_local_pole Crt α (hdvd_root α hα)
              (index2_pole_dvd hi1 hθ_rect2 α (mult α) (singleLift 0 Crt)).2 hres)
            (by omega)
    · -- Subcase B: `index2F bonusMode θ = 0` -> use `index2A θ ≠ 0`!
      push_neg at hF_ne
      have hA_ne : index2A θ ≠ 0 := index2A_ne_zero hθ1 hθne hθ_rect2 (hh_caps.trans hh_eq)
      by_cases hExA : ∃ I_star : Finset I,
          I_star.card = T7014 ∧
          (∑ j ∈ I_star, (vx j - 1)) + (I_starᶜ.filter (fun j => bonusMode + 2 ≤ vx j)).card + k ≤ lamN + 2
      · right
        obtain ⟨I_star, hIstar_card, hIstar_A⟩ := hExA
        have hk_eq : k = b7014 + m := rfl
        have hA_bd : (∑ j ∈ I_star, (vx j - 1)) + (I_starᶜ.filter (fun j => bonusMode + 2 ≤ vx j)).card + b7014 + m ≤ lamN + 2 := by
          rw [hk_eq] at hIstar_A; omega
        have hfilt_sum : (I_starᶜ.filter (fun j => bonusMode + 2 ≤ vx j)).card =
            ∑ j ∈ I_starᶜ, if bonusMode + 2 ≤ vx j then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        rcases hbm_cases with ⟨hbm1, _⟩ | ⟨hbm2, _⟩
        · -- `bonusMode = 1`:
          have hmcost_eq : mcostNum =
              (n7014 : ℤ) * mcNum + p2Num * (max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) - ((n7014 + T7014 : ℕ) : ℤ)) := by
            dsimp only [mcostNum]; rw [hbm1]; simp
          rw [hmcost_eq]
          have hdef_b := hfv_bounds.2.2.1 hbm1
          let def1 : ℕ → ℕ := fun v => if v ≤ 1 then 2 else if v = 2 then 1 else 0
          have hfv_def1 : ∀ v ≤ d + r, 397 * fv v ≤ mcNum - p2Num * (def1 v : ℤ) := fun v hv => by
            dsimp only [def1]
            split_ifs with h1 h2
            · obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
              · simp only [Nat.cast_ofNat]; linarith [hdef_b.1]
              · simp only [Nat.cast_ofNat]; linarith [hdef_b.2.1]
            · subst h2; simp only [Nat.cast_one, mul_one]; linarith [hdef_b.2.2]
            · simp only [Nat.cast_zero, mul_zero, sub_zero]; exact hfv_bounds.1 v hv
          have hsum_all : 397 * ∑ j : I, fv (vx j) ≤ (n7014 : ℤ) * mcNum - p2Num * (∑ j : I, (def1 (vx j) : ℤ)) := by
            rw [Finset.mul_sum]
            refine le_trans (Finset.sum_le_sum fun j _ => hfv_def1 (vx j) (hvx_le j)) ?_
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard_I, ← Finset.mul_sum]
          have hdef_in : 2 * T7014 ≤ (∑ j ∈ I_star, (vx j - 1)) + ∑ j ∈ I_star, def1 (vx j) := by
            rw [← Finset.sum_add_distrib]
            calc 2 * T7014 = ∑ _j ∈ I_star, 2 := by rw [Finset.sum_const, smul_eq_mul, hIstar_card, mul_comm]
              _ ≤ ∑ j ∈ I_star, ((vx j - 1) + def1 (vx j)) := Finset.sum_le_sum fun j _ => by
                dsimp only [def1]; split_ifs <;> omega
          have hdef_out : n7014 - T7014 ≤ (∑ j ∈ I_starᶜ, if 3 ≤ vx j then 1 else 0) + ∑ j ∈ I_starᶜ, def1 (vx j) := by
            rw [← Finset.sum_add_distrib]
            have hcard_c : I_starᶜ.card = n7014 - T7014 := by rw [Finset.card_compl, hIstar_card, hcard_I]
            calc n7014 - T7014 = ∑ _j ∈ I_starᶜ, 1 := by rw [Finset.sum_const, smul_eq_mul, hcard_c, mul_one]
              _ ≤ ∑ j ∈ I_starᶜ, ((if 3 ≤ vx j then 1 else 0) + def1 (vx j)) := Finset.sum_le_sum fun j _ => by
                dsimp only [def1]; split_ifs <;> omega
          have hdef_tot : ((n7014 + T7014 : ℕ) : ℤ) - max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) ≤
              ∑ j : I, (def1 (vx j) : ℤ) := by
            rw [hfilt_sum, hbm1] at hA_bd
            have h3eq : (∑ j ∈ I_starᶜ, if 1 + 2 ≤ vx j then 1 else 0) =
                ∑ j ∈ I_starᶜ, if 3 ≤ vx j then 1 else 0 := Finset.sum_congr rfl fun _ _ => rfl
            rw [h3eq] at hA_bd
            have hpos_lam : (0 : ℤ) ≤ (lamN : ℤ) - b7014 + 2 := by
              have h1 : b7014 ≤ lamN + 2 := le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hA_bd)
              omega
            rw [max_eq_right hpos_lam]
            have hsplit : ∑ j : I, def1 (vx j) = (∑ j ∈ I_star, def1 (vx j)) + ∑ j ∈ I_starᶜ, def1 (vx j) :=
              (Finset.sum_add_sum_compl I_star _).symm
            have hcast_def : (∑ j : I, (def1 (vx j) : ℤ)) = ((∑ j : I, def1 (vx j) : ℕ) : ℤ) := by push_cast; rfl
            rw [hcast_def, hsplit]
            have hA_Z : ((∑ j ∈ I_star, (vx j - 1) : ℕ) : ℤ) +
                ((∑ j ∈ I_starᶜ, if 3 ≤ vx j then 1 else 0 : ℕ) : ℤ) + (b7014 : ℤ) + (m : ℤ) ≤ (lamN : ℤ) + 2 := by
              exact_mod_cast hA_bd
            have hin_Z : 2 * (T7014 : ℤ) ≤ ((∑ j ∈ I_star, (vx j - 1) : ℕ) : ℤ) + ((∑ j ∈ I_star, def1 (vx j) : ℕ) : ℤ) := by
              exact_mod_cast hdef_in
            have hout_Z : ((n7014 - T7014 : ℕ) : ℤ) ≤
                ((∑ j ∈ I_starᶜ, if 3 ≤ vx j then 1 else 0 : ℕ) : ℤ) + ((∑ j ∈ I_starᶜ, def1 (vx j) : ℕ) : ℤ) := by
              exact_mod_cast hdef_out
            have hnT_Z : ((n7014 - T7014 : ℕ) : ℤ) = (n7014 : ℤ) - (T7014 : ℤ) := by
              have hle : T7014 ≤ n7014 := by unfold T7014 n7014; omega
              rw [Nat.cast_sub hle]
            have hm_nn : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
            rw [Nat.cast_add, Nat.cast_add]
            linarith only [hA_Z, hin_Z, hout_Z, hnT_Z, hm_nn]
          have hmul_p2 := mul_le_mul_of_nonneg_left hdef_tot hp2_nn
          have hp2_neg : -(p2Num * (((n7014 + T7014 : ℕ) : ℤ) - max (0 : ℤ) ((lamN : ℤ) - b7014 + 2))) =
              p2Num * (max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) - ((n7014 + T7014 : ℕ) : ℤ)) := by ring
          linarith only [hsum_all, hmul_p2, hp2_neg]
        · -- `bonusMode = 2`:
          have hmcost_ge : (n7014 : ℤ) * mcNum +
              p2Num * (max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) - ((n7014 + 2 * T7014 : ℕ) : ℤ)) ≤ mcostNum := by
            dsimp only [mcostNum]; rw [hbm2]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
            linarith [le_max_left
              (p2Num * (max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) - ((n7014 + 2 * T7014 : ℕ) : ℤ)))
              (p3Num * (max (0 : ℤ) ((lamN : ℤ) - 3 * b7014 + 2 - (mLo : ℤ)) - ((2 * T7014 : ℕ) : ℤ)))]
          have hdef_b := hfv_bounds.2.2.2 hbm2
          let def2A : ℕ → ℕ := fun v => if v ≤ 1 then 3 else if v = 2 then 2 else if v = 3 then 1 else 0
          have hfv_def2A : ∀ v ≤ d + r, 397 * fv v ≤ mcNum - p2Num * (def2A v : ℤ) := fun v hv => by
            dsimp only [def2A]
            split_ifs with h1 h2 h3
            · obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
              · simp only [Nat.cast_ofNat]; linarith [hdef_b.1]
              · simp only [Nat.cast_ofNat]; linarith [hdef_b.2.1]
            · subst h2; simp only [Nat.cast_ofNat]; linarith [hdef_b.2.2.1]
            · subst h3; simp only [Nat.cast_one, mul_one]; linarith [hdef_b.2.2.2.1]
            · simp only [Nat.cast_zero, mul_zero, sub_zero]; exact hfv_bounds.1 v hv
          have hsum_all : 397 * ∑ j : I, fv (vx j) ≤ (n7014 : ℤ) * mcNum - p2Num * (∑ j : I, (def2A (vx j) : ℤ)) := by
            rw [Finset.mul_sum]
            refine le_trans (Finset.sum_le_sum fun j _ => hfv_def2A (vx j) (hvx_le j)) ?_
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard_I, ← Finset.mul_sum]
          have hdef_in : 3 * T7014 ≤ (∑ j ∈ I_star, (vx j - 1)) + ∑ j ∈ I_star, def2A (vx j) := by
            rw [← Finset.sum_add_distrib]
            calc 3 * T7014 = ∑ _j ∈ I_star, 3 := by rw [Finset.sum_const, smul_eq_mul, hIstar_card, mul_comm]
              _ ≤ ∑ j ∈ I_star, ((vx j - 1) + def2A (vx j)) := Finset.sum_le_sum fun j _ => by
                dsimp only [def2A]; split_ifs <;> omega
          have hdef_out : n7014 - T7014 ≤ (∑ j ∈ I_starᶜ, if 4 ≤ vx j then 1 else 0) + ∑ j ∈ I_starᶜ, def2A (vx j) := by
            rw [← Finset.sum_add_distrib]
            have hcard_c : I_starᶜ.card = n7014 - T7014 := by rw [Finset.card_compl, hIstar_card, hcard_I]
            calc n7014 - T7014 = ∑ _j ∈ I_starᶜ, 1 := by rw [Finset.sum_const, smul_eq_mul, hcard_c, mul_one]
              _ ≤ ∑ j ∈ I_starᶜ, ((if 4 ≤ vx j then 1 else 0) + def2A (vx j)) := Finset.sum_le_sum fun j _ => by
                dsimp only [def2A]; split_ifs <;> omega
          have hdef_tot : ((n7014 + 2 * T7014 : ℕ) : ℤ) - max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) ≤
              ∑ j : I, (def2A (vx j) : ℤ) := by
            rw [hfilt_sum, hbm2] at hA_bd
            have h4eq : (∑ j ∈ I_starᶜ, if 2 + 2 ≤ vx j then 1 else 0) =
                ∑ j ∈ I_starᶜ, if 4 ≤ vx j then 1 else 0 := Finset.sum_congr rfl fun _ _ => rfl
            rw [h4eq] at hA_bd
            have hpos_lam : (0 : ℤ) ≤ (lamN : ℤ) - b7014 + 2 := by
              have h1 : b7014 ≤ lamN + 2 := le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hA_bd)
              omega
            rw [max_eq_right hpos_lam]
            have hsplit : ∑ j : I, def2A (vx j) = (∑ j ∈ I_star, def2A (vx j)) + ∑ j ∈ I_starᶜ, def2A (vx j) :=
              (Finset.sum_add_sum_compl I_star _).symm
            have hcast_def : (∑ j : I, (def2A (vx j) : ℤ)) = ((∑ j : I, def2A (vx j) : ℕ) : ℤ) := by push_cast; rfl
            rw [hcast_def, hsplit]
            have hA_Z : ((∑ j ∈ I_star, (vx j - 1) : ℕ) : ℤ) +
                ((∑ j ∈ I_starᶜ, if 4 ≤ vx j then 1 else 0 : ℕ) : ℤ) + (b7014 : ℤ) + (m : ℤ) ≤ (lamN : ℤ) + 2 := by
              exact_mod_cast hA_bd
            have hin_Z : 3 * (T7014 : ℤ) ≤ ((∑ j ∈ I_star, (vx j - 1) : ℕ) : ℤ) + ((∑ j ∈ I_star, def2A (vx j) : ℕ) : ℤ) := by
              exact_mod_cast hdef_in
            have hout_Z : ((n7014 - T7014 : ℕ) : ℤ) ≤
                ((∑ j ∈ I_starᶜ, if 4 ≤ vx j then 1 else 0 : ℕ) : ℤ) + ((∑ j ∈ I_starᶜ, def2A (vx j) : ℕ) : ℤ) := by
              exact_mod_cast hdef_out
            have hnT_Z : ((n7014 - T7014 : ℕ) : ℤ) = (n7014 : ℤ) - (T7014 : ℤ) := by
              have hle : T7014 ≤ n7014 := by unfold T7014 n7014; omega
              rw [Nat.cast_sub hle]
            have hm_nn : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
            linarith only [hA_Z, hin_Z, hout_Z, hnT_Z, hm_nn]
          have hmul_p2 := mul_le_mul_of_nonneg_left hdef_tot hp2_nn
          have hp2_neg : -(p2Num * (((n7014 + 2 * T7014 : ℕ) : ℤ) - max (0 : ℤ) ((lamN : ℤ) - b7014 + 2))) =
              p2Num * (max (0 : ℤ) ((lamN : ℤ) - b7014 + 2) - ((n7014 + 2 * T7014 : ℕ) : ℤ)) := by ring
          linarith only [hsum_all, hmul_p2, hp2_neg, hmcost_ge]
      · -- NO `I_star` for `index2A θ` -> `Vs = {index2A θ}` kills EVERY shift!
        left
        set V := index2A θ
        refine ⟨{V}, by rw [if_pos hcond_true, Finset.card_singleton]; omega, ?_, ?_⟩
        · intro V' hV'
          rw [Finset.mem_singleton] at hV'; subst hV'
          refine ⟨hA_ne, isOnePole_index2A hθ1, fun e b s' hnz => ?_⟩
          have hsp := index2A_support_bound hθ_rect2 e b s' hnz
          exact ⟨by omega, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩
        · intro z S hits hres hS hcard hhits
          refine ⟨V, Finset.mem_singleton_self V, ?_⟩
          obtain ⟨I0, hI0_sub, hI0_card⟩ := Finset.exists_subset_card_eq hcard
          set U0 := I0ᶜ.filter (fun j => bonusMode + 2 ≤ vx j)
          have hgt_A : lamN + 2 < (∑ j ∈ I0, (vx j - 1)) + U0.card + k := by
            by_contra hle; exact hExA ⟨I0, hI0_card, by dsimp only [U0] at hle; omega⟩
          have hk_le_A : k ≤ H + 2 := by
            obtain ⟨e0, he0⟩ := MvPolynomial.support_nonempty.mpr hA_ne
            obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he0)
            obtain ⟨s0, hs0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb0)
            have hbd := index2A_weight_bound hθ1 hθ_wt hk2 e0 b0 s0 (MvPolynomial.mem_support_iff.mp hs0)
            omega
          have hdeg_V : (evalAt2 V z S).natDegree ≤ H + 2 - k :=
            evalAt2_natDegree_le_of_ZE_free (fun e b s' hnz => by
              have hsp := index2A_support_bound hθ_rect2 e b s' hnz
              have hwt := index2A_weight_bound hθ1 hθ_wt hk2 e b s' hnz
              exact ⟨hsp.2.1, hsp.2.2.1, by omega⟩) z S hS
          have hdisj : Disjoint I0 U0 := by
            rw [Finset.disjoint_left]; intro j hj hU
            exact (Finset.mem_compl.mp (Finset.mem_filter.mp hU).1) hj
          let expA : I → ℕ := fun j => if j ∈ I0 then vx j - 1 else 1
          have hsum_expA : ∑ j ∈ I0 ∪ U0, expA j = (∑ j ∈ I0, (vx j - 1)) + U0.card := by
            have h1 : ∑ j ∈ I0, expA j = ∑ j ∈ I0, (vx j - 1) :=
              Finset.sum_congr rfl fun j hj => by dsimp only [expA]; exact if_pos hj
            have h2 : ∑ j ∈ U0, expA j = U0.card := by
              calc ∑ j ∈ U0, expA j = ∑ _j ∈ U0, 1 :=
                    Finset.sum_congr rfl fun j hj => by dsimp only [expA]; exact if_neg (Finset.disjoint_right.mp hdisj hj)
                _ = U0.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            rw [Finset.sum_union hdisj, h1, h2]
          have hpole_ge : poleSave ≤ ∑ α ∈ R0, (να α - mult α) :=
            Finset.sum_le_sum fun α _ => by omega
          exact eq_zero_of_ord_and_pole_dvd (expOrd := expA) (expPole := fun α => να α - mult α)
            hnode hmult_pos hdvd_root hdeg_V
            (fun j hj => by
              rcases Finset.mem_union.mp hj with hIn | hOut
              · dsimp only [expA]; rw [if_pos hIn]
                exact evalAt2_div_of_local_ord (nodeL j) (wordL j)
                  (index2_ord_dvd_A hθ_rect2 (nodeL j) (wordL j)) (hhits j (hI0_sub hIn))
              · dsimp only [expA]; rw [if_neg (Finset.disjoint_right.mp hdisj hOut), pow_one]
                exact index2_ord_dvd_A_unmatched hi1 hd_i hθ_rect2 hF_ne hchar
                  (nodeL j) (wordL j) (Finset.mem_filter.mp hOut).2 z S)
            (fun α hα => evalAt2_div_of_local_pole Crt α (hdvd_root α hα)
              (index2_pole_dvd hi1 hθ_rect2 α (mult α) (singleLift 0 Crt)).1 hres)
            (by rw [hsum_expA]; omega)

/-- The quotient argument also applies to a squarefree product of distinct
moving primes. Only cancellation of the seed derivative is used. -/
def CancelSource (θ : Source2) : Prop :=
  let lift := fun P : Source2 =>
    MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 P)
  ∀ lhs0, lift θ ∣ lhs0 * lift (sourceHasse2 0 1 θ) → lift θ ∣ lhs0

/-- Retain the factors of the quotient partner. The derivative alone is also
allowed when the interpolation step has already covered the relevant shifts. -/
def PartnerFactors (θ G : Source2) (D w u A : ℕ) : Prop :=
  G = sourceHasse2 0 1 θ ∨
  ∃ B : Source2, B ∈ TriRectAmbient D w w u A 0 ∧ G = B * sourceHasse2 0 1 θ

/-- Modular helper 2: Given the certified bank `bk`, surplus inequality `hsurp`, and ordinary-node
cost upper bound `hord_sum_le`, construct `M ∈ Sol \ Mulθ` and return the coprime 1-pole partner
`G = M * θ_z`. -/
private theorem anchor_25q_sol_partner
    {m mLo mHi hMax d r h a H lamN D_t w_t u_t A_t : ℕ}
    {Dpole : PoleData m} (Crt : CRTLift Dpole) (wordL : I → L)
    {R0 : Finset L} {mult : L → ℕ}
    {θ : Source2}
    (hmLo : mLo ≤ m) (hmHi : m ≤ mHi) (hmHi_lt_p : mHi < K1.p) (hH_le_hMax : H ≤ hMax)
    (hlam_lower : lamN ≥ H - ∑ α ∈ R0, (localVal α (mult α) (singleLift 0 Crt) θ - (mult α + 2)))
    (hlam_upper : lamN ≤ H - ∑ α ∈ R0, (localVal α (mult α) (singleLift 0 Crt) θ - (mult α + 2)) + (mHi - m))
    (hpoleSave_le_H : ∑ α ∈ R0, (localVal α (mult α) (singleLift 0 Crt) θ - (mult α + 2)) ≤ H)
    (hH_le_lam : H ≤ lamN + (d + r) * m)
    (hnode : ∀ j : I, (Dpole.block 0).eval (nodeL j) ≠ 0)
    (hsum_mult : ∑ α ∈ R0, mult α = m)
    (hmult_pos : ∀ α ∈ R0, 0 < mult α)
    (hdvd_root : ∀ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ mult α ∣ Dpole.block 0)
    (hθ1 : IsOnePole θ) (hprim : IsPrimitiveX θ)
    (hcancel : CancelSource θ)
    (hcaps : exactCaps (b7000 + m) θ = (d, r, h, a, H))
    (hθ_rect : θ ∈ TriRectAmbient d r r h a 0)
    (hνα_le : ∀ α : L, localVal α (mult α) (singleLift 0 Crt) θ ≤ mult α * d + r)
    (hθz_ne : sourceHasse2 0 1 θ ≠ 0)
    (hθz_1p : IsOnePole (sourceHasse2 0 1 θ))
    (_hθz_ndvd : ¬ MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
      MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 (sourceHasse2 0 1 θ)))
    (hθz_kill : ∀ (z : K) (S : Polynomial K) (I0 : Finset I),
      MarkResidues Dpole z S → (liftPoly S).natDegree ≤ b7000 + m →
      (∀ j ∈ I0, (liftPoly S).eval (nodeL j) = wordL j) →
      H < ∑ j ∈ I0, localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ +
          ∑ α ∈ R0, (localVal α (mult α) (singleLift 0 Crt) θ - (mult α + 2)) →
      evalAt2 (sourceHasse2 0 1 θ) z S = 0)
    {directPole : Bool}
    (hDirectPole : directPole = true →
      (∑ α ∈ R0, (localVal α (mult α) (singleLift 0 Crt) θ : ℤ)) - (H : ℤ) ≤
        -(b7014 : ℤ)*d + r)
    {bk : BankSpec} {s c : ℕ} {mcostNum : ℤ}
    (hD_t : bk.D ≤ D_t) (hw_t : bk.w ≤ w_t) (hu_t : bk.u ≤ u_t) (hA_t : bk.A ≤ A_t)
    (hd_bk : d ≤ bk.D) (hr_bk : r ≤ bk.w) (hh_bk : h ≤ bk.u)
    (ha_pos : 1 ≤ a) (ha_le_aMax : a ≤ aMax7014) (haM_bk : aMax7014 ≤ bk.A) (hbkD_le_bkA : bk.D ≤ bk.A)
    (hL_bk : bk.D + bk.w ≤ bk.L)
    (hW_pos : 0 < s * T7014 - c * lamN)
    (hW_lt_p : (s * T7014 - c * lamN) + bk.L * mHi + hMax < p7000)
    (hord_sum_le :
      let D2 := bk.D - d; let w2 := bk.w - r; let u2 := bk.u - h
      397 * ∑ j : I,
        (((bk.A + 1 : ℕ) : ℤ) *
          (triRank (s - c * localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ) bk.D bk.w bk.w bk.u : ℤ) -
         (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) *
          (triRank (s - c * localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ -
            localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ) D2 w2 w2 u2 : ℤ)) ≤ mcostNum)
    (hsurp :
      let D2 := bk.D - d; let w2 := bk.w - r; let u2 := bk.u - h; let L_bk := bk.L
      let yR : ℤ := triCount bk.D bk.w bk.w bk.u
      let yN : ℤ := triDegreeSum bk.D bk.w bk.w bk.u
      let yI0 : ℤ := triIndexSum bk.D bk.w bk.w bk.u
      let yJ : ℤ := triDegSqSum bk.D bk.w bk.w bk.u
      let pR : ℤ := triCount D2 w2 w2 u2
      let pN : ℤ := triDegreeSum D2 w2 w2 u2
      let pI0 : ℤ := triIndexSum D2 w2 w2 u2
      let fee : ℤ := anchorPoleFee directPole
        ((bk.D : ℤ) * ((L_bk : ℤ) * yR - yN) - (D2 : ℤ) * (((L_bk - (d + r) : ℕ) : ℤ) * pR - pN))
        (yJ - ((bk.A + 1 - aMax7014 : ℕ) : ℤ) * pR) yJ
      let W : ℕ := s * T7014 - c * lamN
      0 < 397 * (((bk.A + 1 : ℕ) : ℤ) * ((W : ℤ) * yR - b7014 * yN + yI0) -
            (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) *
              (pR * (anchorPoleIntercept directPole mHi d r W lamN) - b7014 * pN + pI0 +
                cofactorLossDirect L_bk mLo D2 w2 u2 d r W lamN) -
            (mHi : ℤ) * fee) - mcostNum) :
    ∃ G : Source2,
      G ≠ 0 ∧ IsOnePole G ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 G)) ∧
      PartnerFactors θ G D_t w_t u_t A_t ∧
      ∀ (z : K) (S : Polynomial K) (hits : Finset I),
        MarkResidues Dpole z S →
        (liftPoly S).natDegree ≤ b7000 + m →
        T7014 ≤ hits.card →
        (∀ j ∈ hits, (liftPoly S).eval (nodeL j) = wordL j) →
        evalAt2 θ z S = 0 →
        evalAt2 G z S = 0 := by
  classical
  set k := b7000 + m
  have hk2 : 2 ≤ k := by dsimp only [k]; unfold b7000; omega
  have hθne : θ ≠ 0 := hprim.1
  set θ_z : Source2 := sourceHasse2 0 1 θ
  set vx : I → ℕ := fun j => localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ
  set να : L → ℕ := fun α => localVal α (mult α) (singleLift 0 Crt) θ
  set poleSave : ℕ := ∑ α ∈ R0, (να α - (mult α + 2))
  set W : ℕ := s * T7014 - c * lamN
  set L_bk : ℕ := bk.L
  set W_tot : ℕ := W + m * L_bk
  set D2 := bk.D - d
  set w2 := bk.w - r
  set u2 := bk.u - h
  set A2 := bk.A - a
  have ha_le_bk : a ≤ bk.A := le_trans ha_le_aMax haM_bk
  have hcaps_d : (exactCaps k θ).1 = d := congrArg Prod.fst hcaps
  have hcaps_r : (exactCaps k θ).2.1 = r := congrArg (fun t => t.2.1) hcaps
  have hcaps_h : (exactCaps k θ).2.2.1 = h := congrArg (fun t => t.2.2.1) hcaps
  have hcaps_a : (exactCaps k θ).2.2.2.1 = a := congrArg (fun t => t.2.2.2.1) hcaps
  have hcaps_H : (exactCaps k θ).2.2.2.2 = H := congrArg (fun t => t.2.2.2.2) hcaps
  let Amb := TriWeightedAmbient bk.D bk.w bk.w bk.u bk.A 0 k W_tot
  have hAmb_rect : Amb ≤ TriRectAmbient bk.D bk.w bk.w bk.u bk.A 0 :=
    triWeightedAmbient_le_rect ..
  obtain ⟨hAmb_fin, hAmb_dim⟩ := triWeightedAmbient_finite_and_finrank bk.D bk.w bk.w bk.u bk.A 0 k W_tot
  haveI : Module.Finite L Amb := hAmb_fin
  let toKX : Source2 →+* MvPolynomial (Fin 4) (FractionRing (Polynomial L)) :=
    (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L)))).comp toPoly4
  let Mulθ : Submodule L Source2 :=
    { carrier := {M | toKX θ ∣ toKX M}
      zero_mem' := by show toKX θ ∣ toKX 0; rw [map_zero]; exact dvd_zero _
      add_mem' := fun h1 h2 => by show toKX θ ∣ toKX (_ + _); rw [map_add]; exact dvd_add h1 h2
      smul_mem' := fun c {M} hM => by
        show toKX θ ∣ toKX (c • M)
        have hsc : toKX (c • M) = MvPolynomial.C (algebraMap (Polynomial L) (FractionRing (Polynomial L)) (Polynomial.C c)) * toKX M := by
          have : c • M = MvPolynomial.C (Polynomial.C (MvPolynomial.C c)) * M := by
            apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro s'
            rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul,
              Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, smul_eq_mul]
          rw [this, map_mul]; congr 1
          simp [toKX, toPoly4, seedToPoly4]
        rw [hsc]; exact dvd_mul_of_dvd_right hM _ }
  have hMulθ_dim : (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) ≤
      ((bk.A + 1 - a : ℕ) : ℤ) *
        (((W_tot - H : ℕ) : ℤ) * (triCount D2 w2 w2 u2 : ℤ) - (k : ℤ) * (triDegreeSum D2 w2 w2 u2 : ℤ) +
          (triIndexSum D2 w2 w2 u2 : ℤ) + cofactorLossDirect L_bk mLo D2 w2 u2 d r W lamN) := by
    by_cases hH_lt : H < W_tot
    · let Cof := TriWeightedAmbient D2 w2 w2 u2 A2 0 k (W_tot - H)
      have hCof_fin : Module.Finite L Cof := (triWeightedAmbient_finite_and_finrank D2 w2 w2 u2 A2 0 k (W_tot - H)).1
      haveI : Module.Finite L Cof := hCof_fin
      have hmap_sub : (Amb ⊓ Mulθ : Submodule L Source2) ≤
          LinearMap.range ((LinearMap.mulLeft L θ).comp Cof.subtype) := by
        intro M ⟨hM_amb, hM_dvd⟩
        by_cases hM0 : M = 0
        · exact ⟨0, by simp [hM0]⟩
        · obtain ⟨Q, hQ1, hQ_eq⟩ := gauss_lemma_onePole hθ1 (isOnePole_of_rect (hAmb_rect hM_amb)) hprim hM_dvd
          have hQne : Q ≠ 0 := fun h0 => hM0 (by rw [hQ_eq, h0, mul_zero])
          have hmem := cofactor_mem_triWeightedAmbient hk2 hθ1 hθne hQ1 hQne (hQ_eq ▸ hM_amb)
          rw [hcaps] at hmem; dsimp only at hmem
          have hQ_cof : Q ∈ Cof := hmem.2.2.2.2.2
          exact ⟨⟨Q, hQ_cof⟩, hQ_eq.symm⟩
      haveI : Module.Finite L (Amb ⊓ Mulθ : Submodule L Source2) :=
        finite_submodule_triWeighted _ inf_le_left
      have hle1 : Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) ≤ Module.finrank L Cof := by
        refine le_trans (Submodule.finrank_mono hmap_sub) (LinearMap.finrank_range_le _)
      have hle2 := triWeightedAmbient_finrank_le D2 w2 u2 A2 k (W_tot - H)
      have hloss_le :
          (∑ e ∈ triSupportFinset D2 w2 w2 u2,
            max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W_tot - H : ℕ) : ℤ))) ≤
          cofactorLossDirect L_bk mLo D2 w2 u2 d r W lamN :=
        cofactor_loss_sum_le (L_bk := L_bk) hL_bk hd_bk hr_bk hmLo hH_le_lam ((W_tot - H : ℕ) : ℤ)
          (by dsimp only [W_tot]; have : ((m * L_bk : ℕ) : ℤ) = (m : ℤ) * L_bk := Nat.cast_mul m L_bk; omega)
      have hA2_eq : A2 + 1 = bk.A + 1 - a := by omega
      have hnn_A2 : (0 : ℤ) ≤ ((bk.A + 1 - a : ℕ) : ℤ) := by positivity
      calc (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ)
          ≤ (Module.finrank L Cof : ℤ) := by exact_mod_cast hle1
        _ ≤ ((A2 + 1 : ℕ) : ℤ) * _ := hle2
        _ = ((bk.A + 1 - a : ℕ) : ℤ) * _ := by rw [hA2_eq]
        _ ≤ ((bk.A + 1 - a : ℕ) : ℤ) * _ := mul_le_mul_of_nonneg_left (by linarith) hnn_A2
    · have hbot : (Amb ⊓ Mulθ : Submodule L Source2) = ⊥ := by
        rw [eq_bot_iff]; intro M ⟨hM_amb, hM_dvd⟩
        change M = 0; by_contra hM0
        obtain ⟨Q, hQ1, hQ_eq⟩ := gauss_lemma_onePole hθ1 (isOnePole_of_rect (hAmb_rect hM_amb)) hprim hM_dvd
        have hQne : Q ≠ 0 := fun h0 => hM0 (by rw [hQ_eq, h0, mul_zero])
        have hmem := cofactor_mem_triWeightedAmbient hk2 hθ1 hθne hQ1 hQne (hQ_eq ▸ hM_amb)
        rw [hcaps] at hmem; dsimp only at hmem
        exact hH_lt hmem.2.2.2.2.1
      rw [hbot, finrank_bot, Nat.cast_zero]
      have hle2 := triWeightedAmbient_finrank_le D2 w2 u2 A2 k (W_tot - H)
      have h0_le : (0 : ℤ) ≤ (Module.finrank L (TriWeightedAmbient D2 w2 w2 u2 A2 0 k (W_tot - H)) : ℤ) := by positivity
      have hloss_le :
          (∑ e ∈ triSupportFinset D2 w2 w2 u2,
            max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W_tot - H : ℕ) : ℤ))) ≤
          cofactorLossDirect L_bk mLo D2 w2 u2 d r W lamN :=
        cofactor_loss_sum_le (L_bk := L_bk) hL_bk hd_bk hr_bk hmLo hH_le_lam ((W_tot - H : ℕ) : ℤ)
          (by dsimp only [W_tot]; have : ((m * L_bk : ℕ) : ℤ) = (m : ℤ) * L_bk := Nat.cast_mul m L_bk; omega)
      have hA2_eq : A2 + 1 = bk.A + 1 - a := by omega
      have hnn_A2 : (0 : ℤ) ≤ ((bk.A + 1 - a : ℕ) : ℤ) := by positivity
      have h1 := le_trans h0_le hle2; rw [hA2_eq] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hnn_A2)
  have hex_ord : ∀ j : I, ∃ K_j : Submodule L Source2,
      (∀ (U : Submodule L Source2) [Module.Finite L U], U ≤ TriRectAmbient bk.D bk.w bk.w bk.u bk.A 0 →
        (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_j : Submodule L Source2) : ℤ) ≤
          ((bk.A + 1 : ℕ) : ℤ) * (triRank (s - c * vx j) bk.D bk.w bk.w bk.u : ℤ) -
          ((bk.A + 1 - a : ℕ) : ℤ) * (triRank (s - c * vx j - vx j) D2 w2 w2 u2 : ℤ)) ∧
      (∀ M ∈ K_j, M ∈ TriRectAmbient bk.D bk.w bk.w bk.u bk.A 0 →
        ∀ {z : K} {S : Polynomial K}, (liftPoly S).eval (nodeL j) = wordL j → evalAt2 θ z S = 0 →
          (Polynomial.X - Polynomial.C (nodeL j)) ^ (s - c * vx j) ∣ evalAt2 M z S) :=
    fun j => ord_quotient_codim_le hd_bk hr_bk hh_bk ha_le_bk (nodeL j) (wordL j) hθ1 hθne hθ_rect
  choose K_ord hK_ord_codim hK_ord_van using hex_ord
  set yR : ℤ := (triCount bk.D bk.w bk.w bk.u : ℤ)
  set yN : ℤ := (triDegreeSum bk.D bk.w bk.w bk.u : ℤ)
  set yJ : ℤ := (triDegSqSum bk.D bk.w bk.w bk.u : ℤ)
  set pR : ℤ := (triCount D2 w2 w2 u2 : ℤ)
  set pN : ℤ := (triDegreeSum D2 w2 w2 u2 : ℤ)
  set fee : ℤ := anchorPoleFee directPole
    ((bk.D : ℤ) * ((L_bk : ℤ) * yR - yN) - (D2 : ℤ) * (((L_bk - (d + r) : ℕ) : ℤ) * pR - pN))
    (yJ - ((bk.A + 1 - aMax7014 : ℕ) : ℤ) * pR) yJ
  let repCharge (α : L) : ℕ := if directPole then 0 else if 2 ≤ mult α then mult α else 0
  set poleCredit : ℤ := anchorPoleIntercept directPole mHi d r 0 lamN
  have hRoom : anchorPoleIntercept directPole mHi d r W lamN = (W : ℤ) + poleCredit := by
    cases directPole <;> simp [poleCredit, anchorPoleIntercept] <;> ring
  dsimp only at hsurp
  rw [hRoom] at hsurp
  have hex_pole : ∀ α : L, α ∈ R0 → ∃ K_α : Submodule L Source2,
      (∀ (U : Submodule L Source2) [Module.Finite L U], U ≤ TriRectAmbient bk.D bk.w bk.w bk.u bk.A 0 →
        (Module.finrank L U : ℤ) - (Module.finrank L (U ⊓ K_α : Submodule L Source2) : ℤ) ≤
          (mult α : ℤ) * ((bk.A + 1 : ℤ) * ((L_bk : ℤ) * yR - yN) + fee) -
          ((bk.A + 1 - a : ℕ) : ℤ) * (((mult α * L_bk - να α : ℕ) : ℤ) * pR - (mult α : ℤ) * pN) +
          ((repCharge α : ℤ) * ((bk.A + 1 - a : ℕ) : ℤ) * pR)) ∧
      (∀ M ∈ K_α, M ∈ TriRectAmbient bk.D bk.w bk.w bk.u bk.A 0 →
        ∀ {z : K} {S : Polynomial K}, MarkResidues Dpole z S → evalAt2 θ z S = 0 →
          (Polynomial.X - Polynomial.C α) ^ (mult α * L_bk) ∣ evalAt2 M z S) := by
    intro α hα
    have hpos := hmult_pos α hα
    have hle_m : mult α ≤ m := by
      rw [← hsum_mult]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hα
    by_cases he1 : mult α = 1
    · have hrt : Polynomial.X - Polynomial.C α ∣ Dpole.block 0 := by
        simpa [he1] using hdvd_root α hα
      have hν1 : localVal α 1 (singleLift 0 Crt) θ ≤ d + r := by
        have := hνα_le α; simpa [να, he1] using this
      obtain ⟨K_α, hcod, hvan⟩ := simple_pole_quotient_codim_le hd_bk hr_bk hh_bk ha_le_bk
        hL_bk Crt α hrt hθ1 hθne hθ_rect hν1
      refine ⟨K_α, fun U hU_fin hU_le => ?_, fun M hM hMr z S hres hθ0 => by
        simpa [he1] using hvan M hM hMr hres hθ0⟩
      have hc := hcod U hU_le
      have hfee1 : (bk.D : ℤ) * ((L_bk : ℤ) * yR - yN) - (D2 : ℤ) * (((L_bk - (d + r) : ℕ) : ℤ) * pR - pN) ≤ fee :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hν_eq1 : να α = localVal α 1 (singleLift 0 Crt) θ := by simp [να, he1]
      have hν_mono : ((L_bk - (d + r) : ℕ) : ℤ) * pR ≤ ((L_bk - localVal α 1 (singleLift 0 Crt) θ : ℕ) : ℤ) * pR :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      have hD2_mul := mul_le_mul_of_nonneg_left hν_mono (by positivity : (0 : ℤ) ≤ (D2 : ℤ))
      have hrep0 : repCharge α = 0 := by simp [repCharge, he1]
      rw [hrep0, Nat.cast_zero, zero_mul, zero_mul, add_zero, he1, one_mul, Nat.cast_one, one_mul, hν_eq1]
      have hsplit : ((bk.A + 1 + bk.D : ℕ) : ℤ) * ((L_bk : ℤ) * yR - yN) -
          ((bk.A + 1 - a + bk.D - d : ℕ) : ℤ) * (((L_bk - localVal α 1 (singleLift 0 Crt) θ : ℕ) : ℤ) * pR - pN) =
          (bk.A + 1 : ℤ) * ((L_bk : ℤ) * yR - yN) -
          ((bk.A + 1 - a : ℕ) : ℤ) * (((L_bk - localVal α 1 (singleLift 0 Crt) θ : ℕ) : ℤ) * pR - pN) +
          ((bk.D : ℤ) * ((L_bk : ℤ) * yR - yN) - (D2 : ℤ) * (((L_bk - localVal α 1 (singleLift 0 Crt) θ : ℕ) : ℤ) * pR - pN)) := by
        have : ((bk.A + 1 - a + bk.D - d : ℕ) : ℤ) = ((bk.A + 1 - a : ℕ) : ℤ) + (D2 : ℤ) := by omega
        rw [this]; push_cast; ring
      rw [hsplit] at hc
      linarith
    · have he2 : 2 ≤ mult α := by omega
      have he_lt : mult α < K1.p := lt_of_le_of_lt (le_trans hle_m hmHi) hmHi_lt_p
      obtain ⟨K_α, hcod, hvan⟩ := repeated_pole_quotient_codim_le he2 he_lt hd_bk hr_bk hh_bk ha_le_bk
        hbkD_le_bkA hL_bk Crt α (hdvd_root α hα) hθ1 hθne hθ_rect (hνα_le α)
      refine ⟨K_α, fun U hU_fin hU_le => ?_, hvan⟩
      have hc := hcod U hU_le
      by_cases hWide : directPole = true
      · have hJ_le : yJ ≤ fee := by
          dsimp only [fee, anchorPoleFee]
          simp only [hWide, ↓reduceIte]
          exact le_trans (le_max_right _ _) (le_max_right _ _)
        have hJ_mul := mul_le_mul_of_nonneg_left hJ_le (by positivity : (0 : ℤ) ≤ (mult α : ℤ))
        have hrep0 : repCharge α = 0 := by simp [repCharge, hWide]
        rw [hrep0, Nat.cast_zero, zero_mul, zero_mul, add_zero]
        push_cast at hc ⊢
        linarith
      · have hfee2 : yJ - ((bk.A + 1 - aMax7014 : ℕ) : ℤ) * pR ≤ fee := by
          dsimp only [fee, anchorPoleFee]
          simp only [hWide, ↓reduceIte]
          exact le_trans (le_max_right _ _) (le_max_right _ _)
        have ha_mono : ((bk.A + 1 - aMax7014 : ℕ) : ℤ) * pR ≤ ((bk.A + 1 - a : ℕ) : ℤ) * pR :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        have hJ_le : yJ ≤ fee + ((bk.A + 1 - a : ℕ) : ℤ) * pR := by linarith
        have hJ_mul := mul_le_mul_of_nonneg_left hJ_le (by positivity : (0 : ℤ) ≤ (mult α : ℤ))
        have hrep : repCharge α = mult α := by simp [repCharge, hWide, he2]
        rw [hrep]
        have : (mult α : ℤ) * (((bk.A + 1 : ℕ) : ℤ) * ((L_bk : ℤ) * yR - yN) + yJ) ≤
            (mult α : ℤ) * ((bk.A + 1 : ℤ) * ((L_bk : ℤ) * yR - yN) + fee) +
            (mult α : ℤ) * ((bk.A + 1 - a : ℕ) : ℤ) * pR := by push_cast; linarith
        linarith
  let K_all_ord : Submodule L Source2 := ⨅ j : I, K_ord j
  let K_all_pole : Submodule L Source2 := ⨅ α : R0, (hex_pole α.1 α.2).choose
  let Sol : Submodule L Source2 := Amb ⊓ K_all_ord ⊓ K_all_pole
  have hAmb_sub_fin : ∀ U : Submodule L Source2, U ≤ Amb → Module.Finite L U :=
    fun U hU => finite_submodule_triWeighted U hU
  have hA_eq_sub : (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) = ((bk.A + 1 - a : ℕ) : ℤ) := by omega
  set fv : ℕ → ℤ := fun v =>
    ((bk.A + 1 : ℕ) : ℤ) * (triRank (s - c * v) bk.D bk.w bk.w bk.u : ℤ) -
    (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) * (triRank (s - c * v - v) D2 w2 w2 u2 : ℤ)
  have hSol_ord_cod :
      (Module.finrank L Amb : ℤ) - (Module.finrank L (Amb ⊓ K_all_ord : Submodule L Source2) : ℤ) ≤
      ∑ j : I, fv (vx j) := by
    have heq : K_all_ord = ⨅ j ∈ Finset.univ, K_ord j := by simp [K_all_ord]
    rw [heq]
    exact finrank_sub_iInf_le Amb hAmb_rect hAmb_sub_fin Finset.univ K_ord
      (fun j => fv (vx j))
      (fun j _ U _ hU_le => by
        have := hK_ord_codim j U hU_le
        dsimp only [fv]; rw [hA_eq_sub]; exact this) Amb le_rfl
  have hSol_pole_cod :
      (Module.finrank L (Amb ⊓ K_all_ord : Submodule L Source2) : ℤ) - (Module.finrank L Sol : ℤ) ≤
      ∑ α ∈ R0,
        ((mult α : ℤ) * ((bk.A + 1 : ℤ) * ((L_bk : ℤ) * yR - yN) + fee) -
          ((bk.A + 1 - a : ℕ) : ℤ) * (((mult α * L_bk - να α : ℕ) : ℤ) * pR - (mult α : ℤ) * pN) +
          ((repCharge α : ℤ) * ((bk.A + 1 - a : ℕ) : ℤ) * pR)) := by
    have hK_eq : K_all_pole = ⨅ α ∈ R0, if hα : α ∈ R0 then (hex_pole α hα).choose else ⊤ := by
      ext x; simp only [K_all_pole, Submodule.mem_iInf]
      constructor
      · intro hx α hα; rw [dif_pos hα]; exact hx ⟨α, hα⟩
      · rintro hx ⟨α, hα⟩; have := hx α hα; rwa [dif_pos hα] at this
    have hfr : Module.finrank L Sol =
        Module.finrank L ((Amb ⊓ K_all_ord) ⊓ (⨅ α ∈ R0, if hα : α ∈ R0 then (hex_pole α hα).choose else ⊤) : Submodule L Source2) :=
      congrArg (fun S : Submodule L Source2 => Module.finrank L S) (by dsimp only [Sol]; rw [hK_eq])
    rw [hfr]
    exact finrank_sub_iInf_le Amb hAmb_rect hAmb_sub_fin R0
      (fun α => if hα : α ∈ R0 then (hex_pole α hα).choose else ⊤)
      (fun α => ((mult α : ℤ) * ((bk.A + 1 : ℤ) * ((L_bk : ℤ) * yR - yN) + fee) -
        ((bk.A + 1 - a : ℕ) : ℤ) * (((mult α * L_bk - να α : ℕ) : ℤ) * pR - (mult α : ℤ) * pN) +
        ((repCharge α : ℤ) * ((bk.A + 1 - a : ℕ) : ℤ) * pR)))
      (fun α hα U _ hU_le => by rw [dif_pos hα]; exact (hex_pole α hα).choose_spec.1 U hU_le)
      (Amb ⊓ K_all_ord) inf_le_left
  set eRep : ℕ := ∑ α ∈ R0, repCharge α
  have hrep_saving : (∑ α ∈ R0, (να α : ℤ)) - (H : ℤ) + (eRep : ℤ) ≤ poleCredit := by
    by_cases hWide : directPole = true
    · have hZero : eRep = 0 := by simp [eRep, repCharge, hWide]
      rw [hZero, Nat.cast_zero, add_zero]
      simpa [poleCredit, anchorPoleIntercept, hWide] using hDirectPole hWide
    ·
      have hpt : ∀ α ∈ R0,
          (να α : ℤ) - ((να α - (mult α + 2) : ℕ) : ℤ) + (repCharge α : ℤ) ≤
          3 * (mult α : ℤ) := fun α hα => by
        have hpos := hmult_pos α hα
        have hrep : repCharge α = if 2 ≤ mult α then mult α else 0 := by
          dsimp only [repCharge]
          rw [if_neg hWide]
        rw [hrep]
        split_ifs with h2 <;> omega
      have hsum_pt := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_pt
      have hcast_eRep : (∑ α ∈ R0, (repCharge α : ℤ)) = (eRep : ℤ) := by
        dsimp only [eRep]; push_cast; rfl
      have hcast_save : (∑ α ∈ R0, ((να α - (mult α + 2) : ℕ) : ℤ)) = (poleSave : ℤ) := by
        dsimp only [poleSave]; push_cast; rfl
      have hcast_m : (∑ α ∈ R0, (mult α : ℤ)) = (m : ℤ) := by exact_mod_cast hsum_mult
      rw [hcast_eRep, hcast_save, hcast_m] at hsum_pt
      dsimp only [poleCredit, anchorPoleIntercept]
      rw [if_neg hWide]
      omega
  have hSol_gt : Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) < Module.finrank L Sol := by
    have hpole_bound :
        (∑ α ∈ R0,
          ((mult α : ℤ) * ((bk.A + 1 : ℤ) * ((L_bk : ℤ) * yR - yN) + fee) -
            ((bk.A + 1 - a : ℕ) : ℤ) * (((mult α * L_bk - να α : ℕ) : ℤ) * pR - (mult α : ℤ) * pN) +
            ((repCharge α : ℤ) * ((bk.A + 1 - a : ℕ) : ℤ) * pR))) =
        (m : ℤ) * ((bk.A + 1 : ℤ) * ((L_bk : ℤ) * yR - yN) + fee) -
        ((bk.A + 1 - a : ℕ) : ℤ) * (((m : ℤ) * L_bk - ∑ α ∈ R0, (να α : ℤ)) * pR - (m : ℤ) * pN) +
        (eRep : ℤ) * ((bk.A + 1 - a : ℕ) : ℤ) * pR := by
      have hsub_eq : ∀ α ∈ R0, ((mult α * L_bk - να α : ℕ) : ℤ) = (mult α : ℤ) * L_bk - να α := fun α hα => by
        have hpos := hmult_pos α hα; have hle := hνα_le α
        have h1 : mult α * d ≤ mult α * bk.D := Nat.mul_le_mul_left _ hd_bk
        have h2 : r ≤ mult α * bk.w := le_trans hr_bk (Nat.le_mul_of_pos_left bk.w hpos)
        have : mult α * d + r ≤ mult α * L_bk := by
          refine le_trans ?_ (Nat.mul_le_mul_left (mult α) hL_bk)
          rw [Nat.mul_add]; omega
        have hle_ml : να α ≤ mult α * L_bk := le_trans hle this
        rw [Nat.cast_sub hle_ml, Nat.cast_mul]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        show (∑ α ∈ R0, (mult α : ℤ)) = (m : ℤ) from by exact_mod_cast hsum_mult]
      congr 1
      · congr 1
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_congr rfl (fun α hα => by rw [hsub_eq α hα]), Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
          show (∑ α ∈ R0, (mult α : ℤ)) = (m : ℤ) from by exact_mod_cast hsum_mult]
      · rw [← Finset.sum_mul, ← Finset.sum_mul]
        have hcast_eRep : (∑ α ∈ R0, (repCharge α : ℤ)) = (eRep : ℤ) := by
          dsimp only [eRep]; push_cast; rfl
        rw [hcast_eRep]
    have hAmb_eq : ((bk.A + 1 : ℤ) * ((0 : ℕ) + 1)) * ((W_tot : ℤ) * yR - (k : ℤ) * yN + (triIndexSum bk.D bk.w bk.w bk.u : ℤ)) =
        (bk.A + 1 : ℤ) * ((W : ℤ) * yR - b7014 * yN + (triIndexSum bk.D bk.w bk.w bk.u : ℤ)) +
        (m : ℤ) * (bk.A + 1 : ℤ) * ((L_bk : ℤ) * yR - yN) := by
      have hb_eq : (b7000 : ℤ) = (b7014 : ℤ) := rfl
      dsimp only [W_tot, k]; push_cast; rw [hb_eq]; ring
    have hfee_mono : (m : ℤ) * fee ≤ (mHi : ℤ) * fee :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hmHi) (le_max_left _ _)
    have hMulθ_signed : (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) ≤
        ((bk.A + 1 - a : ℕ) : ℤ) *
          (((W : ℤ) + (m : ℤ) * L_bk - H) * pR - (k : ℤ) * pN + (triIndexSum D2 w2 w2 u2 : ℤ) +
            cofactorLossDirect L_bk mLo D2 w2 u2 d r W lamN) := by
      by_cases hH_lt : H < W_tot
      · have hcast : ((W_tot - H : ℕ) : ℤ) = (W : ℤ) + (m : ℤ) * L_bk - H := by dsimp only [W_tot]; omega
        rwa [hcast] at hMulθ_dim
      · have hbot : (Amb ⊓ Mulθ : Submodule L Source2) = ⊥ := by
          rw [eq_bot_iff]; intro M ⟨hM_amb, hM_dvd⟩
          rw [Submodule.mem_bot]; by_contra hM0
          obtain ⟨Q, hQ1, hQ_eq⟩ := gauss_lemma_onePole hθ1 (isOnePole_of_rect (hAmb_rect hM_amb)) hprim hM_dvd
          have hQne : Q ≠ 0 := fun h0 => hM0 (by rw [hQ_eq, h0, mul_zero])
          have hmem := cofactor_mem_triWeightedAmbient hk2 hθ1 hθne hQ1 hQne (hQ_eq ▸ hM_amb)
          rw [hcaps] at hmem; dsimp only at hmem
          exact hH_lt hmem.2.2.2.2.1
        rw [hbot, finrank_bot, Nat.cast_zero]
        refine mul_nonneg (by positivity) ?_
        have hsum_nn : (0 : ℤ) ≤ ∑ e ∈ triSupportFinset D2 w2 w2 u2,
            (((W : ℤ) + (m : ℤ) * L_bk - H) - (k : ℤ) * (e 0 + e 1 + e 2) + (e 1 + 2 * e 2) +
              max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W : ℤ) + (m : ℤ) * L_bk - H))) :=
          Finset.sum_nonneg fun e _ => by
            rcases le_total 0 ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W : ℤ) + (m : ℤ) * L_bk - H)) with h1 | h1
            · rw [max_eq_right h1]; ring_nf; exact le_rfl
            · rw [max_eq_left h1]; linarith
        have hloss_signed :
            (∑ e ∈ triSupportFinset D2 w2 w2 u2,
              max (0 : ℤ) ((k : ℤ) * (e 0 + e 1 + e 2) - (e 1 + 2 * e 2) - ((W : ℤ) + (m : ℤ) * L_bk - H))) ≤
            cofactorLossDirect L_bk mLo D2 w2 u2 d r W lamN :=
          cofactor_loss_sum_le (L_bk := L_bk) hL_bk hd_bk hr_bk hmLo hH_le_lam ((W : ℤ) + (m : ℤ) * L_bk - H) le_rfl
        have hsum_id : ∑ e ∈ triSupportFinset D2 w2 w2 u2,
            (((W : ℤ) + (m : ℤ) * L_bk - H) - (k : ℤ) * (e 0 + e 1 + e 2) + (e 1 + 2 * e 2)) =
            ((W : ℤ) + (m : ℤ) * L_bk - H) * pR - (k : ℤ) * pN + (triIndexSum D2 w2 w2 u2 : ℤ) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have h1 : ((triSupportFinset D2 w2 w2 u2).card : ℤ) = pR := by
            dsimp only [pR]; exact_mod_cast card_triSupportFinset D2 w2 w2 u2
          have h2 : (∑ e ∈ triSupportFinset D2 w2 w2 u2, ((e 0 : ℤ) + e 1 + e 2)) = pN := by
            dsimp only [pN]; have := congrArg (Nat.cast (R := ℤ)) (sum_deg_triSupportFinset D2 w2 w2 u2); push_cast at this; exact this
          have h3 : (∑ e ∈ triSupportFinset D2 w2 w2 u2, ((e 1 : ℤ) + 2 * e 2)) = (triIndexSum D2 w2 w2 u2 : ℤ) := by
            have := congrArg (Nat.cast (R := ℤ)) (sum_idx_triSupportFinset D2 w2 w2 u2); push_cast at this; exact this
          rw [h1, h2, h3]; ring
        rw [Finset.sum_add_distrib, hsum_id] at hsum_nn
        linarith
    rw [hpole_bound] at hSol_pole_cod
    rw [hAmb_eq] at hAmb_dim
    have hcomb_pR :
        ((bk.A + 1 - a : ℕ) : ℤ) * ((∑ α ∈ R0, (να α : ℤ)) - (H : ℤ) + (eRep : ℤ)) * pR ≤
        ((bk.A + 1 - a : ℕ) : ℤ) * poleCredit * pR :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrep_saving (by positivity)) (by positivity)
    have hdiff_397 : (0 : ℤ) < 397 * ((Module.finrank L Sol : ℤ) - (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ)) := by
      have h1 : (Module.finrank L Amb : ℤ) - (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) -
          ((Module.finrank L Amb : ℤ) - (Module.finrank L (Amb ⊓ K_all_ord : Submodule L Source2) : ℤ)) -
          ((Module.finrank L (Amb ⊓ K_all_ord : Submodule L Source2) : ℤ) - (Module.finrank L Sol : ℤ)) =
          (Module.finrank L Sol : ℤ) - (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) := by ring
      have h2 : (((bk.A + 1 : ℕ) : ℤ) * ((W : ℤ) * yR - b7014 * yN + (triIndexSum bk.D bk.w bk.w bk.u : ℤ)) -
          (((bk.A + 1 : ℕ) : ℤ) - (a : ℤ)) *
            (pR * ((W : ℤ) + poleCredit) - b7014 * pN + (triIndexSum D2 w2 w2 u2 : ℤ) +
              cofactorLossDirect L_bk mLo D2 w2 u2 d r W lamN) -
          (mHi : ℤ) * fee -
          ∑ j : I, fv (vx j)) ≤
          (Module.finrank L Sol : ℤ) - (Module.finrank L (Amb ⊓ Mulθ : Submodule L Source2) : ℤ) := by
        rw [hA_eq_sub]
        have hA_cast : (((bk.A + 1 : ℕ) : ℤ)) = (bk.A : ℤ) + 1 := by push_cast; rfl
        rw [hA_cast]
        have halg :
            ((bk.A + 1 : ℤ) * ((W : ℤ) * yR - b7014 * yN + (triIndexSum bk.D bk.w bk.w bk.u : ℤ)) +
              (m : ℤ) * (bk.A + 1 : ℤ) * ((L_bk : ℤ) * yR - yN)) -
            ((bk.A + 1 - a : ℕ) : ℤ) *
              (((W : ℤ) + (m : ℤ) * L_bk - H) * pR - ((b7014 : ℤ) + m) * pN + (triIndexSum D2 w2 w2 u2 : ℤ) +
                cofactorLossDirect L_bk mLo D2 w2 u2 d r W lamN) -
            ((m : ℤ) * ((bk.A + 1 : ℤ) * ((L_bk : ℤ) * yR - yN) + fee) -
              ((bk.A + 1 - a : ℕ) : ℤ) * (((m : ℤ) * L_bk - ∑ α ∈ R0, (να α : ℤ)) * pR - (m : ℤ) * pN) +
              (eRep : ℤ) * ((bk.A + 1 - a : ℕ) : ℤ) * pR) =
            (bk.A + 1 : ℤ) * ((W : ℤ) * yR - b7014 * yN + (triIndexSum bk.D bk.w bk.w bk.u : ℤ)) -
            ((bk.A + 1 - a : ℕ) : ℤ) *
              ((W : ℤ) * pR - b7014 * pN + (triIndexSum D2 w2 w2 u2 : ℤ) + cofactorLossDirect L_bk mLo D2 w2 u2 d r W lamN) -
            ((bk.A + 1 - a : ℕ) : ℤ) * ((∑ α ∈ R0, (να α : ℤ)) - (H : ℤ) + (eRep : ℤ)) * pR -
            (m : ℤ) * fee := by ring
        have hk_cast : (k : ℤ) = (b7014 : ℤ) + m := by
          have hb_eq : b7000 = b7014 := rfl
          dsimp only [k]; rw [hb_eq]; push_cast; rfl
        rw [hk_cast] at hMulθ_signed
        have hgoal_rhs :
            (bk.A + 1 : ℤ) * ((W : ℤ) * yR - b7014 * yN + (triIndexSum bk.D bk.w bk.w bk.u : ℤ)) -
            ((bk.A + 1 - a : ℕ) : ℤ) *
              (pR * ((W : ℤ) + poleCredit) - b7014 * pN + (triIndexSum D2 w2 w2 u2 : ℤ) +
                cofactorLossDirect L_bk mLo D2 w2 u2 d r W lamN) - (mHi : ℤ) * fee =
            (bk.A + 1 : ℤ) * ((W : ℤ) * yR - b7014 * yN + (triIndexSum bk.D bk.w bk.w bk.u : ℤ)) -
            ((bk.A + 1 - a : ℕ) : ℤ) *
              ((W : ℤ) * pR - b7014 * pN + (triIndexSum D2 w2 w2 u2 : ℤ) + cofactorLossDirect L_bk mLo D2 w2 u2 d r W lamN) -
            ((bk.A + 1 - a : ℕ) : ℤ) * poleCredit * pR - (mHi : ℤ) * fee := by ring
        rw [hgoal_rhs]
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℤ) ≤ 397)
      linarith
    omega
  have hnot_le : ¬ Sol ≤ Amb ⊓ Mulθ := by
    intro hle
    haveI : Module.Finite L (Amb ⊓ Mulθ : Submodule L Source2) :=
      finite_submodule_triWeighted _ inf_le_left
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨M, hM_sol, hM_not⟩ := SetLike.not_le_iff_exists.mp hnot_le
  have hM_amb : M ∈ Amb := hM_sol.1.1
  have hM_ord : M ∈ K_all_ord := hM_sol.1.2
  have hM_pole : M ∈ K_all_pole := hM_sol.2
  have hM_ndvd : ¬ toKX θ ∣ toKX M := fun hdvd => hM_not ⟨hM_amb, hdvd⟩
  have hM_ne : M ≠ 0 := fun h0 => hM_ndvd (by rw [h0, map_zero]; exact dvd_zero _)
  have hM_1p : IsOnePole M := isOnePole_of_rect (hAmb_rect hM_amb)
  let G : Source2 := M * θ_z
  refine ⟨G, mul_ne_zero hM_ne hθz_ne, isOnePole_mul hM_1p hθz_1p, ?_, ?_, ?_⟩
  · rw [show MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 G) =
        toKX M * toKX θ_z by simp [G, toKX, map_mul]]
    intro hdvd
    exact hM_ndvd (hcancel (toKX M) hdvd)
  · refine Or.inr ⟨M, ?_, rfl⟩
    intro e j s hnot
    apply (hAmb_rect hM_amb) e j s
    rintro ⟨⟨hd, ht, hu, hw⟩, ha, hz⟩
    exact hnot ⟨⟨hd.trans hD_t, ht.trans hw_t, hu.trans hu_t, hw.trans hw_t⟩, ha.trans hA_t, hz⟩
  · intro z S hits hres hS hcard hhits hθ0
    have hev_mul_G : evalAt2 G z S = evalAt2 M z S * evalAt2 θ_z z S := by
      dsimp only [G]; unfold evalAt2; exact map_mul _ _ _
    obtain ⟨I0, hI0_sub, hI0_card⟩ := Finset.exists_subset_card_eq hcard
    by_cases hgt : lamN < ∑ j ∈ I0, vx j
    · have hkill := hθz_kill z S I0 hres hS (fun j hj => hhits j (hI0_sub hj)) (by
        change H < (∑ j ∈ I0, vx j) + poleSave; omega)
      rw [hev_mul_G, hkill, mul_zero]
    · have hM_deg := Koala7000.Plucker.evalAt2_natDegree_lt_of_triWeighted hk2 (by dsimp only [W_tot]; omega) hM_amb z S hS
      have hord_ge : W ≤ ∑ j ∈ I0, (s - c * vx j) := by
        have h1 : (W : ℤ) ≤ ∑ j ∈ I0, ((s : ℤ) - (c : ℤ) * vx j) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hI0_card, ← Finset.mul_sum]
          have hle_lam : (∑ j ∈ I0, (vx j : ℤ)) ≤ (lamN : ℤ) := by
            have hnat : ∑ j ∈ I0, vx j ≤ lamN := by omega
            exact_mod_cast hnat
          have := mul_le_mul_of_nonneg_left hle_lam (by positivity : (0 : ℤ) ≤ c)
          have hW_eq : (W : ℤ) = (s : ℤ) * T7014 - c * lamN := by
            dsimp only [W]; have : c * lamN ≤ s * T7014 := by omega
            zify [this]
          rw [hW_eq]; linarith
        have h2 : ∑ j ∈ I0, ((s : ℤ) - (c : ℤ) * vx j) ≤ ∑ j ∈ I0, ((s - c * vx j : ℕ) : ℤ) :=
          Finset.sum_le_sum fun j _ => by omega
        have h3 : (∑ j ∈ I0, ((s - c * vx j : ℕ) : ℤ)) = ((∑ j ∈ I0, (s - c * vx j) : ℕ) : ℤ) := by push_cast; rfl
        omega
      have hpole_eq : ∑ α ∈ R0, mult α * L_bk = m * L_bk := by
        rw [← Finset.sum_mul, hsum_mult]
      have hM_zero : evalAt2 M z S = 0 :=
        eq_zero_of_ord_and_pole_dvd hnode hmult_pos hdvd_root
          (show (evalAt2 M z S).natDegree ≤ W_tot - 1 by omega)
          (fun j hj => hK_ord_van j M ((Submodule.mem_iInf (p := K_ord)).mp hM_ord j)
            (hAmb_rect hM_amb) (hhits j (hI0_sub hj)) hθ0)
          (fun α hα => (hex_pole α hα).choose_spec.2 M
            ((Submodule.mem_iInf (p := fun β : R0 => (hex_pole β.1 β.2).choose)).mp hM_pole ⟨α, hα⟩)
            (hAmb_rect hM_amb) hres hθ0)
          (by rw [hpole_eq]; dsimp only [W_tot]; omega)
      rw [hev_mul_G, hM_zero, zero_mul]

set_option maxHeartbeats 10000000 in
/-- **Unified Adaptive 1-Pole Quotient Theorem (`anchor_25q_of_poleData`):**
Handles both LO (`isHi = false`, `859 ≤ m ≤ 2600`, zero bonus) and HI (`isHi = true`,
`2601 ≤ m ≤ 3747`, `thm:index2` bonus on `r = 2, h = 1, d ≤ 5`) at `T = 179,147`. -/
theorem anchor_25q_of_poleData (cov : Koala7000.Anchor25QCert.Coverage) (isHi : Bool) {m : ℕ}
    (hmLo : (if isHi then mLoHi else mLoLo) ≤ m)
    (hmHi : m ≤ (if isHi then mHiHi else mHiLo))
    (Dpole : PoleData m) (Crt : CRTLift Dpole) (wordL : I → L)
    (hnode : ∀ j : I, (Dpole.block 0).eval (nodeL j) ≠ 0)
    {θ : Source2} (hθ1 : IsOnePole θ) (hprim : IsPrimitiveX θ)
    (hcancel : CancelSource θ)
    (hd : (exactCaps (b7000 + m) θ).1 ≤ (if isHi then 33 else 28))
    (hr : (exactCaps (b7000 + m) θ).2.1 ≤ (if isHi then 10 else 9))
    (hh_pos : 1 ≤ (exactCaps (b7000 + m) θ).2.2.1)
    (hh : (exactCaps (b7000 + m) θ).2.2.1 ≤ (if isHi then 4 else 3))
    (ha_pos : 1 ≤ (exactCaps (b7000 + m) θ).2.2.2.1)
    (ha : (exactCaps (b7000 + m) θ).2.2.2.1 ≤ aMax7014)
    (hH : (exactCaps (b7000 + m) θ).2.2.2.2 ≤ (if isHi then hMaxHi else hMaxLo)) :
    let (d, r, h, a, _) := exactCaps (b7000 + m) θ
    let (D_t, w_t, u_t, A_t) := if isHi then tierBankHi d r h else tierBankLo d r h
    ∃ (Vs : Finset Source2) (G : Source2),
      Vs.card ≤ (if isHi = true ∧ r = 2 ∧ h = 1 ∧ d ≤ 5 then 2 else 0) ∧
      (∀ V ∈ Vs, V ≠ 0 ∧ IsOnePole V ∧
        ∀ e b s, coeffAt2 V e b s ≠ 0 → e 0 ≤ d ∧ e 1 = 0 ∧ e 2 = 0 ∧ s 0 ≤ a) ∧
      G ≠ 0 ∧ IsOnePole G ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 G)) ∧
      PartnerFactors θ G D_t w_t u_t A_t ∧
      ∀ (z : K) (S : Polynomial K) (hits : Finset I),
        MarkResidues Dpole z S →
        (liftPoly S).natDegree ≤ b7000 + m →
        T7014 ≤ hits.card →
        (∀ j ∈ hits, (liftPoly S).eval (nodeL j) = wordL j) →
        evalAt2 θ z S = 0 →
        (∃ V ∈ Vs, evalAt2 V z S = 0) ∨ evalAt2 G z S = 0 := by
  classical
  dsimp only
  set k := b7000 + m
  set d := (exactCaps k θ).1
  set r := (exactCaps k θ).2.1
  set h := (exactCaps k θ).2.2.1
  set a := (exactCaps k θ).2.2.2.1
  set H := (exactCaps k θ).2.2.2.2
  set mLo := if isHi then mLoHi else mLoLo
  set mHi := if isHi then mHiHi else mHiLo
  set hMax := if isHi then hMaxHi else hMaxLo
  set tb := if isHi then tierBankHi d r h else tierBankLo d r h
  set D_t := tb.1
  set w_t := tb.2.1
  set u_t := tb.2.2.1
  set A_t := tb.2.2.2
  have hk2 : 2 ≤ k := by dsimp only [k]; unfold b7000; omega
  have hθne : θ ≠ 0 := hprim.1
  have hP5_ne : toPoly5 θ ≠ 0 := toPoly5_ne_zero hθ1 hθne
  have hP5_nonempty : (toPoly5 θ).support.Nonempty := MvPolynomial.support_nonempty.mpr hP5_ne
  have hmHi_lt_p : mHi < K1.p := by
    change mHi < p7000
    dsimp only [mHi]; cases isHi <;> simp only [↓reduceIte, Bool.false_eq_true, mHiHi, mHiLo, p7000] <;> omega
  have hhMax_lt_p : hMax < p7000 := by
    dsimp only [hMax]; cases isHi <;> simp only [↓reduceIte, Bool.false_eq_true, hMaxHi, hMaxLo, p7000] <;> omega
  have hr_ge_2h : 2 * h ≤ r := by
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' hP5_nonempty (fun u : Fin 5 →₀ ℕ => u 2)
    have hm2 : m0 2 = h := by simpa [h, exactCaps, Finset.sup'_eq_sup hP5_nonempty] using hmax.symm
    have hle : m0 1 + 2 * m0 2 ≤ r := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm0
    omega
  have hd_ge_rh : r - h ≤ d := by
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' hP5_nonempty (fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2)
    have hmr : m0 1 + 2 * m0 2 = r := by simpa [r, exactCaps, Finset.sup'_eq_sup hP5_nonempty] using hmax.symm
    have hmd : m0 0 + m0 1 + m0 2 ≤ d := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2) hm0
    have hmh : m0 2 ≤ h := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 2) hm0
    omega
  have hd_pos : 1 ≤ d := by omega
  have hH_ge_kd : ((b7000 + m : ℕ) : ℤ) * d - r ≤ H := by
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup' hP5_nonempty (fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2)
    have hmd : m0 0 + m0 1 + m0 2 = d := by simpa [d, exactCaps, Finset.sup'_eq_sup hP5_nonempty] using hmax.symm
    have hmr : m0 1 + 2 * m0 2 ≤ r := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm0
    have hmwt : m0 4 + k * (m0 0 + m0 1 + m0 2) - (m0 1 + 2 * m0 2) ≤ H :=
      Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4 + k * (u 0 + u 1 + u 2) - (u 1 + 2 * u 2)) hm0
    rw [hmd] at hmwt; dsimp only [k] at hmwt; omega
  have hθ_wt : ∀ m0 ∈ (toPoly5 θ).support,
      m0 4 + k * (m0 0 + m0 1 + m0 2) - (m0 1 + 2 * m0 2) ≤ H :=
    fun m0 hm0 => Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4 + k * (u 0 + u 1 + u 2) - (u 1 + 2 * u 2)) hm0
  have hθ_rect : θ ∈ TriRectAmbient d r r h a 0 := by
    intro e aX s hnot; by_contra hnz
    have hs1 := hθ1 e aX s hnz
    let m0 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, e 1, e 2, s 0, aX]
    have hm0 : m0 ∈ (toPoly5 θ).support := by
      rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hθ1]
      have he : jetMon3 (m0 0) (m0 1) (m0 2) = e := by ext j; fin_cases j <;> simp [m0, jetMon3]
      have hs : Finsupp.single (0 : Fin 2) (m0 3) = s := by
        ext j; match j with
        | 0 => simp [m0]
        | 1 => rw [hs1, Finsupp.single_eq_of_ne (by decide)]
      rw [he, hs]; exact hnz
    have h1 : e 0 + e 1 + e 2 ≤ d := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2) hm0
    have h2 : e 1 + 2 * e 2 ≤ r := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm0
    have h3 : e 2 ≤ h := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 2) hm0
    have h4 : s 0 ≤ a := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 3) hm0
    exact hnot ⟨⟨h1, by omega, h3, h2⟩, ⟨h4, by omega⟩⟩
  set θ_z : Source2 := sourceHasse2 0 1 θ
  have ha2_eq : (exactCaps 2 θ).2.2.2.1 = a := rfl
  have ha_lt_p : a < K1.p := by change a < p7000; unfold aMax7014 p7000 at *; omega
  have hθz_ne : θ_z ≠ 0 := thetaZ_ne_zero hθ1 (by rw [ha2_eq]; omega) (by rw [ha2_eq]; exact ha_lt_p)
  have hθz_1p : IsOnePole θ_z := isOnePole_sourceHasse2_zero 1 hθ1
  have hθz_ndvd : ¬ MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
      MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ_z) :=
    thetaZ_not_dvd hθ1 hprim (by rw [ha2_eq]; omega) (by rw [ha2_eq]; exact ha_lt_p)
  have hθz_wt : ∀ m0 ∈ (toPoly5 θ_z).support, m0 4 + k * (m0 0 + m0 1 + m0 2) - (m0 1 + 2 * m0 2) ≤ H ∧
      m0 0 + m0 1 + m0 2 ≤ d ∧ m0 1 + 2 * m0 2 ≤ r ∧ m0 2 ≤ h ∧ m0 3 ≤ a - 1 := by
    intro m0 hm0
    have hnz : coeffAt2 θ_z (jetMon3 (m0 0) (m0 1) (m0 2)) (m0 4) (Finsupp.single 0 (m0 3)) ≠ 0 := by
      rw [← coeff_toPoly5 hθz_1p]; exact MvPolynomial.mem_support_iff.mp hm0
    rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq] at hnz
    have hnz' := right_ne_zero_of_mul hnz
    rw [← Finsupp.single_add] at hnz'
    let m1 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m0 0, m0 1, m0 2, m0 3 + 1, m0 4]
    have hm1 : m1 ∈ (toPoly5 θ).support := by
      rw [MvPolynomial.mem_support_iff, coeff_toPoly5 hθ1]
      have he : jetMon3 (m1 0) (m1 1) (m1 2) = jetMon3 (m0 0) (m0 1) (m0 2) := by ext j; fin_cases j <;> simp [m1, jetMon3]
      rw [he]; exact hnz'
    have h1 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 4 + k * (u 0 + u 1 + u 2) - (u 1 + 2 * u 2)) hm1
    have h2 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 0 + u 1 + u 2) hm1
    have h3 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 1 + 2 * u 2) hm1
    have h4 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 2) hm1
    have h5 := Finset.le_sup (f := fun u : Fin 5 →₀ ℕ => u 3) hm1
    have hm0' : m1 0 = m0 0 := by simp [m1]
    have hm1' : m1 1 = m0 1 := by simp [m1]
    have hm2' : m1 2 = m0 2 := by simp [m1]
    have hm3' : m1 3 = m0 3 + 1 := by simp [m1]
    have hm4' : m1 4 = m0 4 := by simp [m1]
    simp only [hm0', hm1', hm2', hm3', hm4'] at h1 h2 h3 h4 h5
    change m0 3 + 1 ≤ a at h5
    exact ⟨h1, h2, h3, h4, by omega⟩
  have hθz_amb : PartnerFactors θ θ_z D_t w_t u_t A_t := Or.inl rfl
  let R0 : Finset L := (Dpole.block 0).roots.toFinset
  let mult (α : L) : ℕ := (Dpole.block 0).roots.count α
  have hblock_prod : Dpole.block 0 = ∏ α ∈ R0, (Polynomial.X - Polynomial.C α) ^ mult α := by
    have hsp := (IsAlgClosed.splits (Dpole.block 0)).eq_prod_roots_of_monic (Dpole.monic 0)
    rw [hsp]
    exact multiset_prod_toFinset (Dpole.block 0).roots (fun α => Polynomial.X - Polynomial.C α)
  have hsum_mult : ∑ α ∈ R0, mult α = m := by
    have hcard := (IsAlgClosed.splits (Dpole.block 0)).natDegree_eq_card_roots
    rw [Dpole.degree 0] at hcard; rw [hcard]
    exact Multiset.toFinset_sum_count_eq (Dpole.block 0).roots
  have hmult_pos (α : L) (hα : α ∈ R0) : 0 < mult α :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hα)
  have hdvd_root (α : L) (hα : α ∈ R0) : (Polynomial.X - Polynomial.C α) ^ mult α ∣ Dpole.block 0 := by
    rw [hblock_prod]; exact Finset.dvd_prod_of_mem _ hα
  let vx (j : I) : ℕ := localVal (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ
  let να (α : L) : ℕ := localVal α (mult α) (singleLift 0 Crt) θ
  have hvx_le (j : I) : vx j ≤ d + r := by
    have hle := localVal_le (nodeL j) 1 d r (Polynomial.C (algebraMap L SeedField (wordL j))) hθ1 hprim
      (fun m0 hm0 => by
        obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm0)
        obtain ⟨s0, hs0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb0)
        have hc : TriSupport d r r h m0 ∧ RectParam a 0 s0 := by by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs0 (hθ_rect m0 b0 s0 hnt)
        exact ⟨hc.1.1, hc.1.2.2.2⟩)
    simpa [vx] using hle
  have hνα_le (α : L) : να α ≤ mult α * d + r :=
    localVal_le α (mult α) d r (singleLift 0 Crt) hθ1 hprim (fun m0 hm0 => by
      obtain ⟨b0, hb0⟩ := Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hm0)
      obtain ⟨s0, hs0⟩ := MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hb0)
      have hc : TriSupport d r r h m0 ∧ RectParam a 0 s0 := by by_contra hnt; exact MvPolynomial.mem_support_iff.mp hs0 (hθ_rect m0 b0 s0 hnt)
      exact ⟨hc.1.1, hc.1.2.2.2⟩)
  have hθz_kill (z : K) (S : Polynomial K) (I0 : Finset I)
      (hres : MarkResidues Dpole z S) (hS : (liftPoly S).natDegree ≤ k)
      (hhits : ∀ j ∈ I0, (liftPoly S).eval (nodeL j) = wordL j)
      (hgt : H < ∑ j ∈ I0, vx j + ∑ α ∈ R0, (να α - (mult α + 2))) :
      evalAt2 θ_z z S = 0 :=
    eq_zero_of_ord_and_pole_dvd hnode hmult_pos hdvd_root
      (evalAt2_natDegree_le_of_exactWeight hθz_1p (fun m0 hm0 => (hθz_wt m0 hm0).1) hk2 z S hS)
      (fun j hj => by
        have hFne : forward2Gen ((Polynomial.X - Polynomial.C (nodeL j)) ^ 1) (Polynomial.C (algebraMap L SeedField (wordL j))) θ_z ≠ 0 :=
          fun h0 => hθz_ne (forward2Gen_pow_injective (nodeL j) 1 _ (h0.trans (map_zero _).symm))
        have hlv := localVal_thetaZ_ord (nodeL j) (wordL j) θ hθz_ne
        have hdvd_f := (t_pow_dvd_forward2Gen_iff (nodeL j) 1 (Polynomial.C (algebraMap L SeedField (wordL j))) θ_z hFne (vx j)).mpr hlv
        exact evalAt2_div_of_local_ord (nodeL j) (wordL j) hdvd_f (hhits j hj))
      (fun α hα => by
        have hFne : forward2Gen ((Polynomial.X - Polynomial.C α) ^ mult α) (singleLift 0 Crt) θ_z ≠ 0 :=
          fun h0 => hθz_ne (forward2Gen_pow_injective α (mult α) _ (h0.trans (map_zero _).symm))
        have hlv := localVal_thetaZ_pole α (mult α) (singleLift 0 Crt) θ hθz_ne
        have hdvd_f := (t_pow_dvd_forward2Gen_iff α (mult α) (singleLift 0 Crt) θ_z hFne (να α - (mult α + 2))).mpr hlv
        exact evalAt2_div_of_local_pole Crt α (hdvd_root α hα) hdvd_f hres)
      hgt
  set poleSave : ℕ := ∑ α ∈ R0, (να α - (mult α + 2))
  by_cases hCase1 : ¬ ∃ I_star : Finset I, I_star.card = T7014 ∧ ∑ j ∈ I_star, vx j + poleSave ≤ H
  · refine ⟨∅, θ_z, by simp, by simp, hθz_ne, hθz_1p, hθz_ndvd, hθz_amb, ?_⟩
    intro z S hits hres hS hcard hhits _
    obtain ⟨I0, hI0_sub, hI0_card⟩ := Finset.exists_subset_card_eq hcard
    have hgt : H < ∑ j ∈ I0, vx j + poleSave := by
      by_contra hle; exact hCase1 ⟨I0, hI0_card, by omega⟩
    exact Or.inr (hθz_kill z S I0 hres hS (fun j hj => hhits j (hI0_sub hj)) hgt)
  · push Not at hCase1
    obtain ⟨I_star0, hIstar0_card, hIstar0_sum⟩ := hCase1
    -- Unused overhead in the repeated-pole estimate is available for the
    -- supporting line. Keep the parameter in the checked degree interval.
    set lamN : ℕ := min hMax (H - poleSave + (mHi - m))
    have hle0 : H - poleSave ≤ lamN := by omega
    have hle1 : lamN ≤ H - poleSave + (mHi - m) := by omega
    have hpoleSave_le_H : poleSave ≤ H := by omega
    have hIstar0_le_lam : ∑ j ∈ I_star0, vx j ≤ lamN := by omega
    have hpoleSave_le_drm : poleSave ≤ (d + r) * m := by
      have h1 : poleSave ≤ ∑ α ∈ R0, (d + r) * mult α := by
        refine Finset.sum_le_sum fun α hα => ?_
        have hpos := hmult_pos α hα; have hle := hνα_le α
        have : mult α * d + r ≤ (d + r) * mult α := by nlinarith
        omega
      rw [← Finset.mul_sum, hsum_mult] at h1; exact h1
    have hlam_lo : lamStartExact d r mLo mHi ≤ lamN := by
      unfold lamStartExact
      split_ifs with hr2
      · have hps : poleSave ≤ m * (d - 1) := by
          have h1 : poleSave ≤ ∑ α ∈ R0, mult α * (d - 1) := by
            refine Finset.sum_le_sum fun α hα => ?_
            have hle := hνα_le α; rw [hr2] at hle
            have hmul : mult α * (d - 1) + mult α = mult α * d := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel hd_pos]
            omega
          rw [← Finset.sum_mul, hsum_mult] at h1; exact h1
        have hH2 : (b7000 : ℤ) * d + (m : ℤ) * d - 2 ≤ H := by
          rw [hr2] at hH_ge_kd; push_cast at hH_ge_kd; linarith
        have hmd_split : (m : ℤ) * (d - 1 : ℕ) + m = (m : ℤ) * d := by
          have : m * (d - 1) + m = m * d := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hd_pos]
          exact_mod_cast this
        have hps_Z : (poleSave : ℤ) ≤ (m : ℤ) * (d - 1 : ℕ) := by exact_mod_cast hps
        have hb_eq : b7014 = b7000 := rfl
        have hlim2 : b7000 * d + mHi ≤ hMax := by
          have haux : d ≤ if isHi then 33 else 28 := hd
          dsimp only [mHi, hMax]
          cases isHi <;> simp only [↓reduceIte, Bool.false_eq_true, b7000, mHiLo, mHiHi,
            hMaxLo, hMaxHi] at haux ⊢ <;> omega
        rw [hb_eq]; omega
      · have hr3 : 3 ≤ r := by omega
        have hps : poleSave ≤ m * (d + r - 3) := by
          have h1 : poleSave ≤ ∑ α ∈ R0, mult α * (d + r - 3) := by
            refine Finset.sum_le_sum fun α hα => ?_
            have hpos := hmult_pos α hα; have hle := hνα_le α
            have hmul : mult α * d + r ≤ mult α * (d + r - 3) + (mult α + 2) := by
              have hr_ge : r - 2 ≤ mult α * (r - 2) := Nat.le_mul_of_pos_left _ hpos
              have hsplit : mult α * (d + r - 3) + mult α = mult α * d + mult α * (r - 2) := by
                rw [← Nat.mul_add_one, ← Nat.mul_add]; congr 1; omega
              omega
            omega
          rw [← Finset.sum_mul, hsum_mult] at h1; exact h1
        have hH_Z : (b7000 : ℤ) * d + (m : ℤ) * d - r ≤ H := by
          push_cast at hH_ge_kd; linarith
        have hps_Z : (poleSave : ℤ) ≤ (m : ℤ) * (d + r - 3 : ℕ) := by exact_mod_cast hps
        have hdiff_Z : (m : ℤ) * (d + r - 3 : ℕ) = (m : ℤ) * d + (m : ℤ) * (r - 3 : ℕ) := by
          have : m * (d + r - 3) = m * d + m * (r - 3) := by rw [← Nat.mul_add]; congr 1; omega
          exact_mod_cast this
        have hm_r3 : m * (r - 3) ≤ (r - 3) * mHi := by
          rw [mul_comm]; exact Nat.mul_le_mul_left (r - 3) hmHi
        have hb_eq : b7014 = b7000 := rfl
        rw [hb_eq]; omega
    have hlam_hi : lamN ≤ hMax := by omega
    have hH_le_lam : H ≤ lamN + (d + r) * m := by omega
    by_cases hSpecial : isHi = true ∧ d = 4 ∧ r = 2 ∧ h = 1 ∧ lamN ≤ 652507
    · obtain ⟨hTrue, hd4, hr2, hh1, hPrefix⟩ := hSpecial
      have hmLoEq : mLo = mLoHi := by simp [mLo, hTrue]
      have hmHiEq : mHi = mHiHi := by simp [mHi, hTrue]
      have hMaxEq : hMax = hMaxHi := by simp [hMax, hTrue]
      have hStartEq : lamStartExact 4 2 mLoHi mHiHi = 528029 := by decide
      have hlamStart : 528029 ≤ lamN := by
        simpa only [hd4, hr2, hmLoEq, hmHiEq, hStartEq] using hlam_lo
      have hmLo' : mLoHi ≤ m := by simpa only [hmLoEq] using hmLo
      have hmHi' : m ≤ mHiHi := by simpa only [hmHiEq] using hmHi
      have hmHiP : mHiHi < K1.p := by simpa only [hmHiEq] using hmHi_lt_p
      have hH' : H ≤ hMaxHi := by simpa only [hMaxEq] using hH
      have hle1' : lamN ≤ H - poleSave + (mHiHi-m) := by simpa only [hmHiEq] using hle1
      have hθ4 : θ ∈ TriRectAmbient 4 2 2 1 a 0 := by
        simpa only [hd4, hr2, hh1] using hθ_rect
      have hvx4 (j : I) : vx j ≤ 6 := by simpa only [hd4, hr2] using hvx_le j
      have hD4 := anchor_d4_price_or_killer Crt wordL hmLo' hle0 hpoleSave_le_H
        hsum_mult hnode hmult_pos hdvd_root hθ1 hθne hθ4 hθ_wt hh1 hvx4 ha_pos ha hlamStart hPrefix
      rcases hD4 with ⟨V, hVne, hV1p, hVspec, hVkill⟩ | ⟨row, kind, hCheck, hRowLo, hRowHi, hPrice, hMargin⟩
      · have hcap : isHi = true ∧ r = 2 ∧ h = 1 ∧ d ≤ 5 := ⟨hTrue, hr2, hh1, by omega⟩
        refine ⟨{V}, θ_z, by simp [hcap], ?_, hθz_ne, hθz_1p, hθz_ndvd, hθz_amb, ?_⟩
        · intro V' hV'
          rw [Finset.mem_singleton] at hV'
          subst V'
          exact ⟨hVne, hV1p, by simpa only [hd4] using hVspec⟩
        · intro z S hits hres hS hcard hhits _
          exact Or.inl ⟨V, Finset.mem_singleton_self V, hVkill z S hits hres hS hcard hhits⟩
      ·
        simp only [Koala7000.Anchor25QCert.BranchAnchorD4.checkAtHeight, Bool.and_eq_true, decide_eq_true_eq] at hCheck
        obtain ⟨hGuard, _, _, _, _⟩ := hCheck
        obtain ⟨hD, hw, hu, hA, hdb, hrb, hhb, hwD, hwD2, haBank, hDA, hL, hs, _, hWHi, hWLo⟩ := hGuard
        let bk := Koala7000.Anchor25QCert.BranchAnchorD4.bank row
        have hRowW_pos : 0 < row.s*T7014 - row.c*lamN := by
          have hn := Nat.mul_le_mul_left row.c hRowHi
          change 0 < row.s * T7014 - row.c * row.hi at hWHi
          omega
        have hRowW_lt : (row.s*T7014 - row.c*lamN) + bk.L*mHiHi + hMaxHi < p7000 := by
          have hn := Nat.mul_le_mul_left row.c hRowLo
          change (row.s*T7014 - row.c*row.lo) + bk.L*mHiHi + hMaxHi < p7000 at hWLo
          omega
        have haBank' : a ≤ bk.A+1 :=
          ((show a ≤ 398 from ha).trans (show 398 ≤ bk.A from haBank)).trans (Nat.le_succ _)
        rw [Koala7000.Anchor25QCert.BranchAnchorD4.numerator_eq row a lamN haBank'] at hMargin
        simp only [Koala7000.Anchor25QCert.BranchAnchorD4.rankCost_eq row a _ hwD hwD2 hs] at hPrice
        have hCaps4 : exactCaps (b7000+m) θ = (4, 2, 1, a, H) := by
          change (d,r,h,a,H) = (4,2,1,a,H)
          rw [hd4, hr2, hh1]
        obtain ⟨G, hGne, hG1p, hGndvd, hGamb, hGvan⟩ :=
          anchor_25q_sol_partner (directPole := false) (hDirectPole := by simp) (mLo := mLoHi) (mHi := mHiHi) (hMax := hMaxHi)
            (bk := bk) (s := row.s) (c := row.c)
            (mcostNum := Koala7000.Anchor25QCert.BranchAnchorD4.weightedPrice kind row a lamN)
            Crt wordL hmLo' hmHi' hmHiP hH' hle0 hle1' hpoleSave_le_H
            (by simpa only [hd4, hr2] using hH_le_lam)
            hnode hsum_mult hmult_pos hdvd_root hθ1 hprim hcancel hCaps4 hθ4
            (by simpa only [hd4, hr2] using hνα_le) hθz_ne hθz_1p hθz_ndvd hθz_kill
            hD hw hu hA hdb hrb hhb ha_pos ha haBank hDA hL hRowW_pos hRowW_lt hPrice
            (by
              simp only [anchorPoleIntercept, anchorPoleFee, ↓reduceIte, Bool.false_eq_true]
              exact hMargin)
        refine ⟨∅, G, by simp, by simp, hGne, hG1p, hGndvd, ?_, ?_⟩
        · simpa only [D_t, w_t, u_t, A_t, tb, hTrue, ↓reduceIte, hd4, hr2, hh1] using hGamb
        · exact fun z S hits hres hS hcard hhits hθ0 => Or.inr (hGvan z S hits hres hS hcard hhits hθ0)
    have hlam_ord : Koala7000.Anchor25QCert.profileStart isHi d r h ≤ lamN := by
      unfold Koala7000.Anchor25QCert.profileStart
      by_cases hProfile : (isHi && (d == 4) && (r == 2) && (h == 1)) = true
      · rw [if_pos hProfile]
        have hCase : isHi = true ∧ d = 4 ∧ r = 2 ∧ h = 1 := by
          simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using hProfile
        by_contra! hShort
        exact hSpecial ⟨hCase.1, hCase.2.1, hCase.2.2.1, hCase.2.2.2, by omega⟩
      · rw [if_neg hProfile]
        simpa only [mLo, mHi] using hlam_lo
    have hcw : CertWitness isHi d r h a lamN := by
      cases isHi with
      | false => exact cert_covers_lo cov hh_pos hh hr_ge_2h hr hd_ge_rh hd ha_pos ha hlam_lo hlam_hi
      | true => exact cert_covers_hi cov hh_pos hh hr_ge_2h hr hd_ge_rh hd ha_pos ha hlam_ord hlam_hi
    obtain ⟨bk, directPole, s, c, bonusMode, mcNum, p2Num, p3Num,
        hD_t, hw_t, hu_t, hA_t, hd_bk, hr_bk, hh_bk, _hwD_bk, _hwD2, haM_bk, hbkD_le_bkA, hL_bk,
        _hDirectGuard, hbonus_prop, _hmc_nn, hp2_nn, hp3_nn, hW_pos, hW_lt_p, hfv_bounds, hsurp⟩ := hcw
    have hD_t' : bk.D ≤ D_t := hD_t
    have hw_t' : bk.w ≤ w_t := hw_t
    have hu_t' : bk.u ≤ u_t := hu_t
    have hA_t' : bk.A ≤ A_t := hA_t
    have hW_lt_p' : (s * T7014 - c * lamN) + bk.L * mHi + hMax < p7000 := hW_lt_p
    have hDirectPole : directPole = true →
        (∑ α ∈ R0, (localVal α (mult α) (singleLift 0 Crt) θ : ℤ)) - (H : ℤ) ≤
          -(b7014 : ℤ) * d + r := by
      intro _
      exact sum_localVal_sub_exactWeight_le (m := m) (B := b7000)
        (singleLift 0 Crt) hθ1 hθne hsum_mult
    have hbranch := anchor_25q_bonus_or_mcost isHi Crt wordL hmLo hle0 hpoleSave_le_H hnode
      hsum_mult hmult_pos hdvd_root hθ1 hθne hθ_rect hθ_wt rfl hvx_le hIstar0_card hIstar0_le_lam
      hbonus_prop hp2_nn hp3_nn hfv_bounds
    rcases hbranch with ⟨Vs, hVs_card, hVs_spec, hVs_kill⟩ | hord_sum_le
    · exact ⟨Vs, θ_z, hVs_card, hVs_spec, hθz_ne, hθz_1p, hθz_ndvd, hθz_amb,
        fun z S hits hres hS hcard hhits _ => Or.inl (hVs_kill z S hits hres hS hcard hhits)⟩
    · obtain ⟨G, hGne, hG1p, hGndvd, hGamb, hGvan⟩ :=
        anchor_25q_sol_partner (directPole := directPole) (hDirectPole := hDirectPole) Crt wordL hmLo hmHi hmHi_lt_p hH hle0 hle1 hpoleSave_le_H hH_le_lam
          hnode hsum_mult hmult_pos hdvd_root hθ1 hprim hcancel rfl hθ_rect
          hνα_le hθz_ne hθz_1p hθz_ndvd hθz_kill
          hD_t' hw_t' hu_t' hA_t' hd_bk hr_bk hh_bk ha_pos ha haM_bk hbkD_le_bkA hL_bk
          hW_pos hW_lt_p' hord_sum_le hsurp
      exact ⟨∅, G, by simp, by simp, hGne, hG1p, hGndvd, hGamb,
        fun z S hits hres hS hcard hhits hθ0 => Or.inr (hGvan z S hits hres hS hcard hhits hθ0)⟩

/-- **Family-Level Adaptive 1-Pole Quotient Theorem (LO Band, `859 ≤ m ≤ 2600`, 70.30 Bits):**
Zero bonus, zero kink! Wraps `anchor_25q_of_poleData false` for any anchored model/family `(M, F)`
at `T = 179,147`, `H = 34,859`. -/
theorem anchor_25q_lo_7014 (cov : Koala7000.Anchor25QCert.Coverage) {u del} (M : P1.ModelAt 34921 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179147 M Γ)
    (hlo : 859 ≤ M.overhead) (hhi : M.overhead ≤ 2600)
    {θ : Source2} (hθ1 : IsOnePole θ) (hprim : IsPrimitiveX θ)
    (hcancel : CancelSource θ)
    (hd : (exactCaps (b7000 + M.overhead.toNat) θ).1 ≤ 28)
    (hr : (exactCaps (b7000 + M.overhead.toNat) θ).2.1 ≤ 9)
    (hh_pos : 1 ≤ (exactCaps (b7000 + M.overhead.toNat) θ).2.2.1)
    (hh : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.1 ≤ 3)
    (ha_pos : 1 ≤ (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.1)
    (ha : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.1 ≤ 398)
    (hH : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.2 ≤ 3930000) :
    let (d, r, h, a, _) := exactCaps (b7000 + M.overhead.toNat) θ
    let (D_t, w_t, u_t, A_t) := tierBankLo d r h
    ∃ G : Source2,
      G ≠ 0 ∧ IsOnePole G ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 G)) ∧
      PartnerFactors θ G D_t w_t u_t A_t ∧
      ∀ γ ∈ Γ, evalAt2 θ (M.label γ) (F.scalar γ) = 0 →
        evalAt2 G (M.label γ) (F.scalar γ) = 0 := by
  classical
  set m := M.overhead.toNat
  have hmLo : mLoLo ≤ m := by unfold mLoLo; omega
  have hmHi : m ≤ mHiLo := by unfold mHiLo; omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  obtain ⟨Vs, G, hVs_card, _, hGne, hG1p, hGndvd, hGamb, hGvan⟩ :=
    anchor_25q_of_poleData cov false hmLo hmHi Dpole Crt wordL (hnode 0) hθ1 hprim hcancel hd hr hh_pos hh ha_pos ha hH
  have hVs_empty : Vs = ∅ := by
    simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hVs_card
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hVs_card)
  refine ⟨G, hGne, hG1p, hGndvd, hGamb, fun γ hγ hθ0 => ?_⟩
  have hdeg : (liftPoly (F.scalar γ)).natDegree ≤ b7000 + m := by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits : ∀ j ∈ (F.mark γ hγ).bad.support, (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro j hj; dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]
  rcases hGvan (M.label γ) (F.scalar γ) (F.mark γ hγ).bad.support (hres γ hγ) hdeg
      (F.mark γ hγ).bad.agreement hhits hθ0 with ⟨V, hV, _⟩ | hG0
  · rw [hVs_empty] at hV; exact absurd hV (Finset.notMem_empty V)
  · exact hG0

/-- **Family-Level Adaptive 1-Pole Quotient Theorem (HI Band, `2601 ≤ m ≤ 3747`, 70.30 Bits):**
Zero bonus on Tier A, `thm:index2` bonus on `r = 2, h = 1, d ≤ 5`, exact lower bound subsuming the
`d = 7` kink. Wraps `anchor_25q_of_poleData true` for any anchored model/family `(M, F)` at
`T = 179,147`, `H = 34,859`. -/
theorem anchor_25q_hi_7014 (cov : Koala7000.Anchor25QCert.Coverage) {u del} (M : P1.ModelAt 34921 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179147 M Γ)
    (hlo : 2601 ≤ M.overhead) (hhi : M.overhead ≤ 3747)
    {θ : Source2} (hθ1 : IsOnePole θ) (hprim : IsPrimitiveX θ)
    (hcancel : CancelSource θ)
    (hd : (exactCaps (b7000 + M.overhead.toNat) θ).1 ≤ 33)
    (hr : (exactCaps (b7000 + M.overhead.toNat) θ).2.1 ≤ 10)
    (hh_pos : 1 ≤ (exactCaps (b7000 + M.overhead.toNat) θ).2.2.1)
    (hh : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.1 ≤ 4)
    (ha_pos : 1 ≤ (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.1)
    (ha : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.1 ≤ 398)
    (hH : (exactCaps (b7000 + M.overhead.toNat) θ).2.2.2.2 ≤ 4550000) :
    let (d, r, h, a, _) := exactCaps (b7000 + M.overhead.toNat) θ
    let (D_t, w_t, u_t, A_t) := tierBankHi d r h
    ∃ (Vs : Finset Source2) (G : Source2),
      Vs.card ≤ (if r = 2 ∧ h = 1 ∧ d ≤ 5 then 2 else 0) ∧
      (∀ V ∈ Vs, V ≠ 0 ∧ IsOnePole V ∧
        ∀ e b s, coeffAt2 V e b s ≠ 0 → e 0 ≤ d ∧ e 1 = 0 ∧ e 2 = 0 ∧ s 0 ≤ a) ∧
      G ≠ 0 ∧ IsOnePole G ∧
      ¬ (MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 θ) ∣
         MvPolynomial.map (algebraMap (Polynomial L) (FractionRing (Polynomial L))) (toPoly4 G)) ∧
      PartnerFactors θ G D_t w_t u_t A_t ∧
      ∀ γ ∈ Γ, evalAt2 θ (M.label γ) (F.scalar γ) = 0 →
        (∃ V ∈ Vs, evalAt2 V (M.label γ) (F.scalar γ) = 0) ∨
        evalAt2 G (M.label γ) (F.scalar γ) = 0 := by
  classical
  set m := M.overhead.toNat
  have hmLo : mLoHi ≤ m := by unfold mLoHi; omega
  have hmHi : m ≤ mHiHi := by unfold mHiHi; omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  obtain ⟨Vs, G, hVs_card, hVs_spec, hGne, hG1p, hGndvd, hGamb, hGvan⟩ :=
    anchor_25q_of_poleData cov true hmLo hmHi Dpole Crt wordL (hnode 0) hθ1 hprim hcancel hd hr hh_pos hh ha_pos ha hH
  simp only [true_and] at hVs_card
  refine ⟨Vs, G, hVs_card, hVs_spec, hGne, hG1p, hGndvd, hGamb, fun γ hγ hθ0 => ?_⟩
  have hdeg : (liftPoly (F.scalar γ)).natDegree ≤ b7000 + m := by
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits : ∀ j ∈ (F.mark γ hγ).bad.support, (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro j hj; dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]
  exact hGvan (M.label γ) (F.scalar γ) (F.mark γ hγ).bad.support (hres γ hγ) hdeg
    (F.mark γ hγ).bad.agreement hhits hθ0

end
end Koala7000.Anchor25Q
