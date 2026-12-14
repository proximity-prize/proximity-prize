import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407IntSmallCertsPart2
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407IntSmallCertsPart2
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407IntSmallCertsPart2
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407T4Rows
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import Mathlib.Tactic

set_option Elab.async false
set_option maxHeartbeats 2400000

/-!
# Pure-`Int` Kernel-`decide` Verifiers for Tables 1, 2, 3, and 3-2B (`B6407IntSmallCerts`)

Every checker in this module uses ONLY exact `Int`/`Nat` arithmetic (ZERO `ℚ`, ZERO `Nat.gcd`)
so that all 2,088 certificates across Tables 1, 2, 3, and 3-2B verify instantaneously via kernel
`decide` (zero `native_decide`, standard axioms only!).

Soundness theorems bridge directly to:
- `B6407SharpQuotient.vquotLbQ d m s c` (via `B6407SharpQuotient.vquotNum`/`vquotDen` and `B6407SharpQuotient.vquotLbQ_ge_secant`),
- `rankDiffQ d m s k` (with proved global convexity `rankKerD_convex` handling ALL unbounded `k : ℕ`!),
- `checkCapWitness` (already proved sound in `B6407IntFarkas`).
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407IntSmallCerts

open B6401Params B6401ContactKerD B6407FarkasVerifier B6401ResultantOrd B6407IntFarkas
open scoped BigOperators

/-- Exact closed form of `t3Vrf0Ord` whenever `k ≥ dStarEff + 3` and `dg` is even (and `dStarEff` even for mode 3):
`t3Vrf0Ord mode dg dStarEff k rr = 2 * dg * k + dStarEff * rr - dStarEff * dg`! -/
lemma t3Vrf0Ord_eq_large (mode dg dStarEff k rr : ℕ)
    (hdg_pos : 0 < dg) (hds_pos : 0 < dStarEff)
    (hdg_even : 2 * (dg / 2) = dg) (hds_even : mode = 3 → 2 * (dStarEff / 2) = dStarEff)
    (hk : dStarEff + 3 ≤ k) :
    t3Vrf0Ord mode dg dStarEff k rr = 2 * dg * k + dStarEff * rr - dStarEff * dg := by
  have hk0 : (k == 0) = false := by simp; omega
  have hdg_half_pos : 0 < dg / 2 := by omega
  have h2km2 : dStarEff + 4 ≤ 2 * k - 2 := by omega
  have hvp_le : ∀ (rre : ℕ),
      ((List.range (dStarEff + 1)).map (fun d0 =>
        resOrdExact d0 (2 * k - 2) dg rre + (dStarEff - d0) * (rre - dg))).foldl Nat.min
          (resOrdExact 0 (2 * k - 2) dg rre + dStarEff * (rre - dg)) ≤
      2 * dg * k + dStarEff * rre - dStarEff * dg := by
    intro rre
    have hfold_le_mem : ∀ (l : List ℕ) (init x : ℕ), x ∈ l → l.foldl Nat.min init ≤ x := by
      intro l
      induction l with
      | nil => intro _ _ hx; cases hx
      | cons a t ih =>
        intro init x hx
        simp only [List.foldl_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | ht
        · have hle : ∀ (l' : List ℕ) (z : ℕ), l'.foldl Nat.min z ≤ z := by
            intro l'; induction l' with
            | nil => intro _; exact le_rfl
            | cons b bs ih' => intro z; simp only [List.foldl_cons]; exact (ih' _).trans (Nat.min_le_left _ _)
          exact (hle t _).trans (Nat.min_le_right _ _)
        · exact ih _ x ht
    have hmem : resOrdExact dStarEff (2 * k - 2) dg rre + (dStarEff - dStarEff) * (rre - dg) ∈
        (List.range (dStarEff + 1)).map (fun d0 =>
          resOrdExact d0 (2 * k - 2) dg rre + (dStarEff - d0) * (rre - dg)) :=
      List.mem_map.mpr ⟨dStarEff, List.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
    refine (hfold_le_mem _ _ _ hmem).trans ?_
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    unfold resOrdExact
    have hds0 : dStarEff ≠ 0 := Nat.ne_of_gt hds_pos
    have hdg0 : dg ≠ 0 := Nat.ne_of_gt hdg_pos
    simp only [hds0, hdg0, ↓reduceIte]
    have h0 : dStarEff - (2 * k - 2) = 0 := by omega
    rw [h0, Nat.zero_mul, Nat.add_zero]
    have h1 : dStarEff * dg ≤ dg * (2 * k - 2) + dStarEff * rre := by nlinarith
    have h2 : dStarEff * dg ≤ 2 * dg * k + dStarEff * rre := by nlinarith
    zify [h1, h2, show 2 ≤ 2 * k by omega]; nlinarith
  have hvk_std : resOrdWeighted dStarEff (4 * k + 4) (dg / 2) rr 2 - 2 * dg =
      2 * dg * k + dStarEff * rr - dStarEff * dg := by
    rw [resOrdWeighted_eq_of_two_mul_le dStarEff (4 * k + 4) (dg / 2) rr hds_pos hdg_half_pos (by omega)]
    have h1 : 2 * dStarEff * (dg / 2) ≤ (dg / 2) * (4 * k + 4) + dStarEff * rr := by nlinarith
    have h2 : 2 * dg ≤ (dg / 2) * (4 * k + 4) + dStarEff * rr - 2 * dStarEff * (dg / 2) := by
      zify [h1]; nlinarith
    have h3 : dStarEff * dg ≤ 2 * dg * k + dStarEff * rr := by nlinarith
    zify [h1, h2, h3]; nlinarith
  unfold t3Vrf0Ord
  simp only [hk0, Bool.false_eq_true, ↓reduceIte, resOrdWeighted2Fast_eq]
  by_cases hm3 : mode = 3
  · subst hm3
    simp only [beq_self_eq_true, ↓reduceIte]
    have hds2 : 2 * (dStarEff / 2) = dStarEff := hds_even rfl
    have hds_half_pos : 0 < dStarEff / 2 := by omega
    have hvk_eq : ∀ rq ≤ rr,
        (2 * resOrdWeighted (dStarEff / 2) (2 * k + 2) (dg / 2) (rr - rq) 2 - 2 * dg) + dStarEff * rq =
        2 * dg * k + dStarEff * rr - dStarEff * dg := by
      intro rq hrq
      rw [resOrdWeighted_eq_of_two_mul_le (dStarEff / 2) (2 * k + 2) (dg / 2) (rr - rq)
        hds_half_pos hdg_half_pos (by omega)]
      have h1 : 2 * (dStarEff / 2) * (dg / 2) ≤ (dg / 2) * (2 * k + 2) + (dStarEff / 2) * (rr - rq) := by nlinarith
      have h2 : 2 * dg ≤ 2 * ((dg / 2) * (2 * k + 2) + (dStarEff / 2) * (rr - rq) - 2 * (dStarEff / 2) * (dg / 2)) := by
        zify [h1]; nlinarith
      have h3 : dStarEff * dg ≤ 2 * dg * k + dStarEff * rr := by nlinarith
      zify [h1, h2, h3, hrq]; nlinarith
    have heval_eq : ∀ rq ≤ rr,
        max ((2 * resOrdWeighted (dStarEff / 2) (2 * k + 2) (dg / 2) (rr - rq) 2 - 2 * dg) + dStarEff * rq)
          (((List.range (dStarEff + 1)).map (fun d0 =>
            resOrdExact d0 (2 * k - 2) dg (rr - rq) + (dStarEff - d0) * (rr - rq - dg))).foldl Nat.min
              (resOrdExact 0 (2 * k - 2) dg (rr - rq) + dStarEff * (rr - rq - dg)) + dStarEff * rq) =
        2 * dg * k + dStarEff * rr - dStarEff * dg := by
      intro rq hrq
      rw [hvk_eq rq hrq]
      apply Nat.max_eq_left
      have hvp := hvp_le (rr - rq)
      have h3 : dStarEff * dg ≤ 2 * dg * k + dStarEff * (rr - rq) := by nlinarith
      have h4 : dStarEff * dg ≤ 2 * dg * k + dStarEff * rr := by nlinarith
      zify [h3, h4, hrq] at hvp ⊢; nlinarith
    have hfold_const : ∀ (l : List ℕ) (f : ℕ → ℕ) (C : ℕ),
        (∀ x ∈ l, f x = C) → l.foldl (fun acc x => Nat.min acc (f x)) C = C := by
      intro l f C hC
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.foldl_cons, hC a (by simp), Nat.min_self]
        exact ih (fun x hx => hC x (by simp [hx]))
    show ((List.range (rr + 1)).filter (fun rq => (rr - rq) % 2 == 0)).foldl
      (fun acc rq => Nat.min acc (max ((2 * resOrdWeighted (dStarEff / 2) (2 * k + 2) (dg / 2) (rr - rq) 2 - 2 * dg) + dStarEff * rq)
          (((List.range (dStarEff + 1)).map (fun d0 =>
            resOrdExact d0 (2 * k - 2) dg (rr - rq) + (dStarEff - d0) * (rr - rq - dg))).foldl Nat.min
              (resOrdExact 0 (2 * k - 2) dg (rr - rq) + dStarEff * (rr - rq - dg)) + dStarEff * rq)))
      (max ((2 * resOrdWeighted (dStarEff / 2) (2 * k + 2) (dg / 2) (rr - rr) 2 - 2 * dg) + dStarEff * rr)
          (((List.range (dStarEff + 1)).map (fun d0 =>
            resOrdExact d0 (2 * k - 2) dg (rr - rr) + (dStarEff - d0) * (rr - rr - dg))).foldl Nat.min
              (resOrdExact 0 (2 * k - 2) dg (rr - rr) + dStarEff * (rr - rr - dg)) + dStarEff * rr)) = _
    rw [heval_eq rr le_rfl]
    apply hfold_const
    intro rq hrq
    exact heval_eq rq (Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hrq).1))
  · have hm3b : (mode == 3) = false := beq_false_of_ne hm3
    simp only [hm3b, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · rw [hvk_std]; exact Nat.max_eq_left (hvp_le rr)
    · exact hvk_std

/-- Table 3 certificate (`mode ∈ {0: std, 1: vpln, 2: h11, 3: 2A}`). -/
structure T3Cert where
  d2 : ℕ
  dg : ℕ
  d1 : ℕ
  hasDStar : Bool
  dStar : ℕ
  mode : ℕ
  cLoNum : ℕ
  cLoDen : ℕ
  cHiNum : ℕ
  cHiDen : ℕ
  m : ℕ
  s : ℕ
  ua : ℕ
  vg : ℕ
  vh1 : ℕ
  vh2 : ℕ
  vlcg : ℕ
  vlch1 : ℕ
  vlch2 : ℕ
  vrh : ℕ
  vrf0 : ℕ
  vx : ℕ
  vh11 : ℕ
  unNum : ℤ
  δNum : ℕ
  δDen : ℕ
  cap : CapWitness
  deriving Repr

/-- Check one corner `(c, cg) = (cNum / cDen, cgNum / cgDen)` of a Table 3 certificate in pure `Int`! -/
def checkT3Corner (c : T3Cert) (cNum cDen cgNum cgDen : ℕ) : Bool :=
  let dh2 : ℤ := (c.d2 - c.dg : ℕ)
  let dh1 : ℤ := (c.d1 - c.dg : ℕ)
  let hasRh : Bool := decide (1 ≤ c.d1 - c.dg ∧ 2 ≤ c.d2 - c.dg)
  let hasH11 : Bool := (c.mode == 2)
  let dStarEff : ℤ := if c.mode == 3 then ((c.dStar - 1 : ℕ) : ℤ) else (c.dStar : ℤ)
  let mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
  -- Express everything over common denominator `D_lin = N * cDen * cgDen`:
  let cZ : ℤ := (cNum : ℤ) * (cgDen : ℤ)
  let cgZ : ℤ := (cgNum : ℤ) * (cDen : ℤ)
  let uZ : ℤ := (cDen : ℤ) * (cgDen : ℤ)
  let linNum : ℤ :=
    -(c.ua : ℤ) * (B6407HybridP64.A : ℤ) * uZ +
    (c.vg : ℤ) * (cgZ * (wY : ℤ)) +
    (c.vh1 : ℤ) * ((cZ - uZ - cgZ) * (wY : ℤ) + uZ) +
    (c.vh2 : ℤ) * ((cZ - 2 * uZ - cgZ) * (wY : ℤ) + 2 * uZ) +
    (c.vlcg : ℤ) * ((cgZ - (c.dg : ℤ) * uZ) * (wY : ℤ)) +
    (c.vlch1 : ℤ) * ((cZ - (1 + dh1) * uZ - cgZ) * (wY : ℤ) + uZ) +
    (c.vlch2 : ℤ) * ((cZ - (2 + dh2) * uZ - cgZ) * (wY : ℤ) + 2 * uZ) +
    (if hasRh then
      (c.vrh : ℤ) * ((dh2 * (cZ - uZ - cgZ) + dh1 * (cZ - 2 * uZ - cgZ) - dh1 * dh2 * uZ) * (wY : ℤ) +
        (dh2 + 2 * dh1) * uZ) else 0) +
    (if c.hasDStar then
      (c.vrf0 : ℤ) * (((c.dg : ℤ) * (cZ - dStarEff * uZ) + dStarEff * cgZ) * (wY : ℤ)) else 0) +
    (if hasH11 then
      (c.vh11 : ℤ) * ((cZ - 4 * uZ - cgZ) * (wY : ℤ) + uZ) else 0)
  if c.m == 0 then
    c.unNum * (N : ℤ) * uZ + linNum < 0
  else
    let vN : ℤ := B6407SharpQuotient.vquotNum 2 c.m c.s (cNum : ℤ) (cDen : ℤ)
    -- B6407SharpQuotient.vquotLbQ = vN / (N * mDen * 8 * wY * cDen^2)
    -- Put both over D = N * mDen * 8 * wY * cDen^2 * cgDen:
    let scale : ℤ := 8 * (wY : ℤ) * (cDen : ℤ)
    let objNum : ℤ := (c.unNum * (N : ℤ) * uZ + linNum * mDen) * scale - (c.vx : ℤ) * vN * (cgDen : ℤ)
    let D : ℤ := (N : ℤ) * mDen * scale * uZ
    objNum * (c.δDen : ℤ) < -((c.vx : ℤ) * (c.δNum : ℤ) * D)

/-- Tail-recursive pure-`ℕ` universal boolean quantifier over `0 .. n-1` (zero `List` allocation). -/
def allNat : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allNat n p

lemma allNat_eq_true_iff (n : ℕ) (p : ℕ → Bool) :
    allNat n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allNat]
  | succ n ih =>
    simp only [allNat, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn, hlt⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hlt i h
      · exact hn
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- Pure-`ℕ` version of `rankDiffNum` using `rankKerDFast`. -/
def rkDiffNat (d m s k : ℕ) : ℕ :=
  if m == 0 then 0 else rankKerDFast m s - rankKerDFast (m - k) (s - d)

lemma rkDiffNat_cast (d m s k : ℕ) :
    (rkDiffNat d m s k : ℤ) = rankDiffNum d m s k := by
  unfold rkDiffNat rankDiffNum
  by_cases hm : m = 0
  · simp [hm]
  · have hmb : (m == 0) = false := beq_false_of_ne hm
    simp only [hmb, Bool.false_eq_true, ↓reduceIte]
    have hle : rankKerDFast (m - k) (s - d) ≤ rankKerDFast m s := by
      rw [rankKerDFast_eq, rankKerDFast_eq]
      exact (rankKerD_mono_m (Nat.sub_le m k)).trans (rankKerD_mono_s (Nat.sub_le s d))
    exact Nat.cast_sub hle

lemma nat_sub_cast_eq_max_zero (a b : ℕ) :
    ((a - b : ℕ) : ℤ) = max (0 : ℤ) ((a : ℤ) - (b : ℤ)) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_right (by omega)]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, max_eq_left (by omega)]

lemma h1U_ge_h1 (ua vg vh1 vh2 k rr : ℕ) (hrr : rr ≤ 2 * k) :
    ua - (vg * rr + vh1 * (2 * k - 1 - rr) + vh2 * (2 * k - 2 - rr)) ≤
      ua - max (min vg vh1 * (2 * k - 1)) (min vg (vh1 + vh2) * (2 * k - 2)) := by
  have h1 : min vg vh1 * (2 * k - 1) ≤ vg * rr + vh1 * (2 * k - 1 - rr) := by
    by_cases hr : rr ≤ 2 * k - 1
    · have hsum : rr + (2 * k - 1 - rr) = 2 * k - 1 := by omega
      have ha : min vg vh1 * rr ≤ vg * rr := Nat.mul_le_mul_right rr (Nat.min_le_left _ _)
      have hb : min vg vh1 * (2 * k - 1 - rr) ≤ vh1 * (2 * k - 1 - rr) :=
        Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
      conv_lhs => rw [← hsum, mul_add]
      exact Nat.add_le_add ha hb
    · have hle : 2 * k - 1 ≤ rr := by omega
      calc min vg vh1 * (2 * k - 1) ≤ vg * (2 * k - 1) := Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
        _ ≤ vg * rr := Nat.mul_le_mul_left vg hle
        _ ≤ vg * rr + vh1 * (2 * k - 1 - rr) := Nat.le_add_right _ _
  have h2 : min vg (vh1 + vh2) * (2 * k - 2) ≤ vg * rr + vh1 * (2 * k - 1 - rr) + vh2 * (2 * k - 2 - rr) := by
    have hmid : vg * rr + (vh1 + vh2) * (2 * k - 2 - rr) ≤
        vg * rr + vh1 * (2 * k - 1 - rr) + vh2 * (2 * k - 2 - rr) := by
      have hsub : 2 * k - 2 - rr ≤ 2 * k - 1 - rr := by omega
      have hm := Nat.mul_le_mul_left vh1 hsub
      rw [add_mul]; omega
    refine le_trans ?_ hmid
    by_cases hr : rr ≤ 2 * k - 2
    · have hsum : rr + (2 * k - 2 - rr) = 2 * k - 2 := by omega
      have ha : min vg (vh1 + vh2) * rr ≤ vg * rr := Nat.mul_le_mul_right rr (Nat.min_le_left _ _)
      have hb : min vg (vh1 + vh2) * (2 * k - 2 - rr) ≤ (vh1 + vh2) * (2 * k - 2 - rr) :=
        Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
      conv_lhs => rw [← hsum, mul_add]
      exact Nat.add_le_add ha hb
    · have hle : 2 * k - 2 ≤ rr := by omega
      calc min vg (vh1 + vh2) * (2 * k - 2) ≤ vg * (2 * k - 2) := Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
        _ ≤ vg * rr := Nat.mul_le_mul_left vg hle
        _ ≤ vg * rr + (vh1 + vh2) * (2 * k - 2 - rr) := Nat.le_add_right _ _
  have hmax : max (min vg vh1 * (2 * k - 1)) (min vg (vh1 + vh2) * (2 * k - 2)) ≤
      vg * rr + vh1 * (2 * k - 1 - rr) + vh2 * (2 * k - 2 - rr) :=
    max_le (h1.trans (Nat.le_add_right _ _)) h2
  exact Nat.sub_le_sub_left hmax ua

def checkT3Cert (c : T3Cert) : Bool :=
  if c.cLoDen == 0 || c.cHiDen == 0 || c.dg == 0 || c.dg > c.d1 || c.dg > c.d2 then false
  else if !decide ((c.cLoNum : ℤ) * (c.cHiDen : ℤ) < (c.cHiNum : ℤ) * (c.cLoDen : ℤ)) then false
  else if c.dg % 2 != 0 then false
  else if c.hasDStar && (if c.mode == 3 then c.dStar ≤ 1 else c.dStar == 0) then false
  else if c.mode == 3 && (!c.hasDStar || c.dStar == 0 || (c.dStar - 1) % 2 != 0) then false
  else if c.m == 0 && c.vx != 0 then false
  else if c.m != 0 && (c.s < 2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
  else if decide (c.unNum < 0) then false
  else
    let dh2 : ℕ := c.d2 - c.dg
    let dh1 : ℕ := c.d1 - c.dg
    let hasRh : Bool := decide (1 ≤ dh1 ∧ 2 ≤ dh2)
    let hasH11 : Bool := (c.mode == 2)
    let dStarEff : ℕ := if c.mode == 3 then c.dStar - 1 else c.dStar
    let K0 : ℕ := max (if c.hasDStar then c.dStar else 0) (max c.d1 c.d2) + 3
    let mDenNat : ℕ := if c.m == 0 then 1 else c.m * c.m
    let mDen : ℤ := (mDenNat : ℤ)
    let unNat : ℕ := c.unNum.toNat
    let slopeNum : ℤ := rankDiffNum 2 c.m c.s K0 - rankDiffNum 2 c.m c.s (K0 - 1)
    let slopeAOk : Bool :=
      (c.vx : ℤ) * slopeNum ≤
        (2 * (c.vlch1 : ℤ) + 2 * (c.vlch2 : ℤ) +
          (if hasRh then 2 * ((dh1 : ℤ) + (dh2 : ℤ)) * (c.vrh : ℤ) else 0) +
          (if c.hasDStar then 2 * (c.dg : ℤ) * (c.vrf0 : ℤ) else 0) +
          (if hasH11 then 2 * (c.vh11 : ℤ) else 0)) * mDen
    let slopeBOk : Bool :=
      (c.vx : ℤ) * slopeNum ≤
        (2 * (c.vlcg : ℤ) +
          (if c.hasDStar then 2 * ((c.dg : ℤ) + (dStarEff : ℤ)) * (c.vrf0 : ℤ) else 0)) * mDen
    let doRh : Bool := hasRh && (c.vrh != 0)
    let doRf0 : Bool := c.hasDStar && (c.vrf0 != 0)
    let doH11 : Bool := hasH11 && (c.vh11 != 0)
    let ptOk : Bool :=
      allNat (K0 + 1) fun k =>
        let rkN : ℕ := rkDiffNat 2 c.m c.s k
        let h1U : ℕ := c.ua - max (min c.vg c.vh1 * (2 * k - 1)) (min c.vg (c.vh1 + c.vh2) * (2 * k - 2))
        if Nat.ble (c.vx * rkN + h1U * mDenNat) unNat then true
        else
          allNat (2 * k + 1) fun rr =>
            let h1 : ℕ := c.ua - (c.vg * rr + c.vh1 * (2 * k - 1 - rr) + c.vh2 * (2 * k - 2 - rr))
            let baseSub : ℕ :=
              c.vlcg * (B6407ParityT3.charge c.d2 c.dg c.d1 (rr)) +
              c.vlch1 * (2 * k - 1 - rr - dh1) +
              c.vlch2 * (2 * k - 2 - rr - dh2) +
              (if doRh then c.vrh * resOrdExact dh1 (2 * k - 1 - rr) dh2 (2 * k - 2 - rr) else 0) +
              (if doH11 then c.vh11 * (2 * k - 2 - rr) else 0)
            if Nat.ble (c.vx * rkN + h1 * mDenNat) (unNat + baseSub * mDenNat) then true
            else if doRf0 then
              let rf0 : ℕ :=
                if Nat.ble (dStarEff + 3) k then 2 * c.dg * k + dStarEff * rr - dStarEff * c.dg
                else t3Vrf0Ord c.mode c.dg dStarEff k rr
              Nat.ble (c.vx * rkN + h1 * mDenNat) (unNat + (baseSub + c.vrf0 * rf0) * mDenNat)
            else false
    -- Exact 4 corners of `(c, cg)`: at `cLo` and `cHi`, `cg_min = dg` and `cg_max = max(dg, c - capCg + 2/wY)`!
    let capCg : ℕ := max (2 + dh2) (1 + dh1)
    let cgHiPair (cNum cDen : ℕ) : ℕ × ℕ :=
      -- c - capCg + 2/wY = (cNum * wY + 2 * cDen - capCg * cDen * wY) / (cDen * wY)
      let den := cDen * wY
      let lhs := cNum * wY + 2 * cDen
      let rhs := (c.dg + capCg) * den
      if lhs ≤ rhs then (c.dg, 1)
      else (lhs - capCg * den, den)
    let (cgLoHiN, cgLoHiD) := cgHiPair c.cLoNum c.cLoDen
    let (cgHiHiN, cgHiHiD) := cgHiPair c.cHiNum c.cHiDen
    let epOk : Bool :=
      checkT3Corner c c.cLoNum c.cLoDen c.dg 1 &&
      checkT3Corner c c.cLoNum c.cLoDen cgLoHiN cgLoHiD &&
      checkT3Corner c c.cHiNum c.cHiDen c.dg 1 &&
      checkT3Corner c c.cHiNum c.cHiDen cgHiHiN cgHiHiD
    let capOk : Bool :=
      if c.m == 0 then true
      else checkCapWitness 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 1 1 c.cap
    slopeAOk && slopeBOk && ptOk && epOk && capOk

/-- Soundness of `checkT3Cert` for ALL unbounded `(k i, rr i)` with `rr i ≤ 2 * k i`! -/
theorem checkT3Cert_sound (c : T3Cert) (hchk : checkT3Cert c = true)
    (cVal cgVal : ℚ)
    (hlo : (c.cLoNum : ℚ) / (c.cLoDen : ℚ) ≤ cVal)
    (hhi : cVal ≤ (c.cHiNum : ℚ) / (c.cHiDen : ℚ))
    (hcg_lo : (c.dg : ℚ) ≤ cgVal)
    (hcg_hi : cgVal ≤ max (c.dg : ℚ) (cVal - ((max (2 + (c.d2 - c.dg)) (1 + (c.d1 - c.dg)) : ℕ) : ℚ) + 2 / (wY : ℚ)))
    (Az : Finset Idx) (hAz : B6407HybridP64.A ≤ Az.card)
    (k rr : Idx → ℕ) (hrr_le : ∀ i, rr i ≤ 2 * k i)
    (hg : (∑ i ∈ Az, (rr i : ℚ)) ≤ cgVal * (wY : ℚ))
    (hh1 : (∑ i ∈ Az, ((2 * k i - 1 - rr i : ℕ) : ℚ)) ≤ (cVal - 1 - cgVal) * (wY : ℚ) + 1)
    (hh2 : (∑ i ∈ Az, ((2 * k i - 2 - rr i : ℕ) : ℚ)) ≤ (cVal - 2 - cgVal) * (wY : ℚ) + 2)
    (hlcg : (∑ i : Idx, ((B6407ParityT3.charge c.d2 c.dg c.d1 (rr i) : ℕ) : ℚ)) ≤ (cgVal - (c.dg : ℚ)) * (wY : ℚ))
    (hlch1 : (∑ i : Idx, ((2 * k i - 1 - rr i - (c.d1 - c.dg) : ℕ) : ℚ)) ≤
      (cVal - 1 - cgVal - ((c.d1 - c.dg : ℕ) : ℚ)) * (wY : ℚ) + 1)
    (hlch2 : (∑ i : Idx, ((2 * k i - 2 - rr i - (c.d2 - c.dg) : ℕ) : ℚ)) ≤
      (cVal - 2 - cgVal - ((c.d2 - c.dg : ℕ) : ℚ)) * (wY : ℚ) + 2)
    (hrh : 1 ≤ c.d1 - c.dg ∧ 2 ≤ c.d2 - c.dg →
      (∑ i : Idx, (resOrdExact (c.d1 - c.dg) (2 * k i - 1 - rr i) (c.d2 - c.dg) (2 * k i - 2 - rr i) : ℚ)) ≤
        (((c.d2 - c.dg : ℕ) : ℚ) * (cVal - 1 - cgVal) + ((c.d1 - c.dg : ℕ) : ℚ) * (cVal - 2 - cgVal) -
          ((c.d1 - c.dg : ℕ) : ℚ) * ((c.d2 - c.dg : ℕ) : ℚ)) * (wY : ℚ) +
          (((c.d2 - c.dg : ℕ) : ℚ) + 2 * ((c.d1 - c.dg : ℕ) : ℚ)))
    (hrf0 : c.hasDStar = true →
      let dStarEff : ℕ := if c.mode == 3 then c.dStar - 1 else c.dStar
      (∑ i : Idx, (t3Vrf0Ord c.mode c.dg dStarEff (k i) (rr i) : ℚ)) ≤
        ((c.dg : ℚ) * (cVal - (dStarEff : ℚ)) + (dStarEff : ℚ) * cgVal) * (wY : ℚ))
    (hh11 : c.mode = 2 →
      (∑ i : Idx, ((2 * k i - 2 - rr i : ℕ) : ℚ)) ≤ (cVal - 4 - cgVal) * (wY : ℚ) + 1) :
    (c.m = 0 → False) ∧
    (0 < c.m →
      (c.δNum : ℚ) / (c.δDen : ℚ) <
        B6407SharpQuotient.vquotLbQ 2 c.m c.s cVal - (∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ) ∧
      checkCapWitness 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 1 1 c.cap = true) := by
  unfold checkT3Cert at hchk
  dsimp only at hchk
  by_cases h1 : (c.cLoDen == 0 || c.cHiDen == 0 || c.dg == 0 || c.dg > c.d1 || c.dg > c.d2) = true
  · rw [if_pos h1] at hchk; cases hchk
  rw [if_neg h1] at hchk
  by_cases h2 : (!decide ((c.cLoNum : ℤ) * (c.cHiDen : ℤ) < (c.cHiNum : ℤ) * (c.cLoDen : ℤ))) = true
  · rw [if_pos h2] at hchk; cases hchk
  rw [if_neg h2] at hchk
  by_cases h3 : (c.dg % 2 != 0) = true
  · rw [if_pos h3] at hchk; cases hchk
  rw [if_neg h3] at hchk
  by_cases h3b : (c.hasDStar && (if c.mode == 3 then c.dStar ≤ 1 else c.dStar == 0)) = true
  · rw [if_pos h3b] at hchk; cases hchk
  rw [if_neg h3b] at hchk
  by_cases h4 : (c.mode == 3 && (!c.hasDStar || c.dStar == 0 || (c.dStar - 1) % 2 != 0)) = true
  · rw [if_pos h4] at hchk; cases hchk
  rw [if_neg h4] at hchk
  by_cases h5 : (c.m == 0 && c.vx != 0) = true
  · rw [if_pos h5] at hchk; cases hchk
  rw [if_neg h5] at hchk
  by_cases h6 : (c.m != 0 && (c.s < 2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0)) = true
  · rw [if_pos h6] at hchk; cases hchk
  rw [if_neg h6] at hchk
  by_cases h7 : decide (c.unNum < 0) = true
  · rw [if_pos h7] at hchk; cases hchk
  rw [if_neg h7] at hchk
  have hun_nn : 0 ≤ c.unNum := by
    by_contra hlt; push Not at hlt; exact h7 (decide_eq_true hlt)
  have hun_toNat : (c.unNum.toNat : ℤ) = c.unNum := Int.toNat_of_nonneg hun_nn
  have hcLoD : 0 < c.cLoDen := by by_contra h; simp [show c.cLoDen = 0 by omega] at h1
  have hcHiD : 0 < c.cHiDen := by by_contra h; simp [show c.cHiDen = 0 by omega] at h1
  have hdg_pos : 0 < c.dg := by by_contra h; simp [show c.dg = 0 by omega] at h1
  have hdg1 : c.dg ≤ c.d1 := by by_contra h; simp [show c.dg > c.d1 by omega] at h1
  have hdg2 : c.dg ≤ c.d2 := by by_contra h; simp [show c.dg > c.d2 by omega] at h1
  have hdg_even : 2 * (c.dg / 2) = c.dg := by
    have : c.dg % 2 = 0 := by by_contra hne; simp [hne] at h3
    omega
  have hds_pos : c.hasDStar = true → 0 < (if c.mode == 3 then c.dStar - 1 else c.dStar) := by
    intro hds
    by_cases hm3 : c.mode = 3
    · have hgt1 : ¬ (c.dStar ≤ 1) := by intro hle; simp [hds, hm3, hle] at h3b
      simp only [hm3, beq_self_eq_true, ↓reduceIte]; omega
    · have hm3b : (c.mode == 3) = false := beq_false_of_ne hm3
      have hne0 : c.dStar ≠ 0 := by intro h0; simp [hds, hm3b, h0] at h3b
      simp only [hm3b, Bool.false_eq_true, ↓reduceIte]; omega
  have hcltZ : (c.cLoNum : ℤ) * c.cHiDen < (c.cHiNum : ℤ) * c.cLoDen := by
    have h' : decide ((c.cLoNum : ℤ) * c.cHiDen < (c.cHiNum : ℤ) * c.cLoDen) = true := by
      cases hb : decide ((c.cLoNum : ℤ) * c.cHiDen < (c.cHiNum : ℤ) * c.cLoDen)
      · simp [hb] at h2
      · rfl
    exact decide_eq_true_eq.mp h'
  have hcLoDQ : (0 : ℚ) < (c.cLoDen : ℚ) := by exact_mod_cast hcLoD
  have hcHiDQ : (0 : ℚ) < (c.cHiDen : ℚ) := by exact_mod_cast hcHiD
  have hcltQ : (c.cLoNum : ℚ) / (c.cLoDen : ℚ) < (c.cHiNum : ℚ) / (c.cHiDen : ℚ) := by
    rw [div_lt_div_iff₀ hcLoDQ hcHiDQ]; exact_mod_cast hcltZ
  set dh2 : ℕ := c.d2 - c.dg
  set dh1 : ℕ := c.d1 - c.dg
  set dStarEff : ℕ := if c.mode == 3 then c.dStar - 1 else c.dStar
  set K0 : ℕ := max (if c.hasDStar then c.dStar else 0) (max c.d1 c.d2) + 3
  set mDenNat : ℕ := if c.m == 0 then 1 else c.m * c.m
  set mDen : ℤ := (mDenNat : ℤ)
  have hmDen_eq_orig : mDen = if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ) := by
    dsimp [mDen, mDenNat]; split_ifs <;> simp
  have hmDen_pos : 0 < mDen := by
    rw [hmDen_eq_orig]; split_ifs with hm0
    · norm_num
    · have : 0 < c.m := Nat.pos_of_ne_zero (fun h => by simp [h] at hm0); positivity
  have hmDenQ : (0 : ℚ) < (mDen : ℚ) := by exact_mod_cast hmDen_pos
  have hNQ : (0 : ℚ) < (N : ℚ) := by norm_num [N]
  have hwYQ : (0 : ℚ) < (wY : ℚ) := by norm_num [wY, D]
  have hcardIdx : (Fintype.card Idx : ℚ) = (N : ℚ) := by
    have : Fintype.card Idx = N := by simp [Idx, N]
    exact_mod_cast this
  have hds_even : c.mode = 3 → 2 * (dStarEff / 2) = dStarEff := by
    intro hm3
    have hmod : (c.dStar - 1) % 2 = 0 := by by_contra hne; simp [hm3, hne] at h4
    have hde : dStarEff = c.dStar - 1 := by dsimp [dStarEff]; simp [hm3]
    omega
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hslopeA, hslopeB⟩, hpt⟩, ⟨⟨⟨hep0, hep1⟩, hep2⟩, hep3⟩⟩, hcap⟩
  have hrk_eq : ∀ k0 : ℕ, (c.vx : ℚ) * ((rankDiffNum 2 c.m c.s k0 : ℚ) / (mDen : ℚ)) =
      (c.vx : ℚ) * rankDiffQ 2 c.m c.s k0 := by
    intro k0
    by_cases hm0 : c.m = 0
    · have hvx0 : c.vx = 0 := by by_contra hne; simp [hm0, hne] at h5
      simp [hvx0]
    · have hmpos : 0 < c.m := Nat.pos_of_ne_zero hm0
      have hmne : (c.m == 0) = false := beq_false_of_ne hm0
      have hmDen_eq : (mDen : ℚ) = (c.m : ℚ) * (c.m : ℚ) := by rw [hmDen_eq_orig]; simp [hmne]
      rw [hmDen_eq, rankDiffNum_div_eq 2 c.m c.s k0 hmpos]
  -- Pointwise bound for ALL (k0, rr0) with rr0 ≤ 2 * k0!
  have hpt_le : ∀ k0 ≤ K0, ∀ rr0 ≤ 2 * k0,
      (c.vx : ℚ) * rankDiffQ 2 c.m c.s k0 +
      max (0 : ℚ) ((c.ua : ℚ) - (c.vg : ℚ) * (rr0 : ℚ) -
        (c.vh1 : ℚ) * ((2 * k0 - 1 - rr0 : ℕ) : ℚ) - (c.vh2 : ℚ) * ((2 * k0 - 2 - rr0 : ℕ) : ℚ)) ≤
      (c.unNum : ℚ) / (mDen : ℚ) +
      (c.vlcg : ℚ) * ((B6407ParityT3.charge c.d2 c.dg c.d1 (rr0) : ℕ) : ℚ) +
      (c.vlch1 : ℚ) * ((2 * k0 - 1 - rr0 - dh1 : ℕ) : ℚ) +
      (c.vlch2 : ℚ) * ((2 * k0 - 2 - rr0 - dh2 : ℕ) : ℚ) +
      (if 1 ≤ dh1 ∧ 2 ≤ dh2 then (c.vrh : ℚ) * (resOrdExact dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) : ℚ) else 0) +
      (if c.hasDStar = true then (c.vrf0 : ℚ) * (t3Vrf0Ord c.mode c.dg dStarEff k0 rr0 : ℚ) else 0) +
      (if c.mode = 2 then (c.vh11 : ℚ) * ((2 * k0 - 2 - rr0 : ℕ) : ℚ) else 0) := by
    intro k0 hk0 rr0 hrr0
    set rkN : ℕ := rkDiffNat 2 c.m c.s k0
    set h1 : ℕ := c.ua - (c.vg * rr0 + c.vh1 * (2 * k0 - 1 - rr0) + c.vh2 * (2 * k0 - 2 - rr0))
    set baseSub : ℕ :=
      c.vlcg * (B6407ParityT3.charge c.d2 c.dg c.d1 (rr0)) +
      c.vlch1 * (2 * k0 - 1 - rr0 - dh1) +
      c.vlch2 * (2 * k0 - 2 - rr0 - dh2) +
      (if decide (1 ≤ dh1 ∧ 2 ≤ dh2) && (c.vrh != 0) then
        c.vrh * resOrdExact dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) else 0) +
      (if (c.mode == 2) && (c.vh11 != 0) then c.vh11 * (2 * k0 - 2 - rr0) else 0)
    set subTot : ℕ :=
      c.vlcg * (B6407ParityT3.charge c.d2 c.dg c.d1 (rr0)) +
      c.vlch1 * (2 * k0 - 1 - rr0 - dh1) +
      c.vlch2 * (2 * k0 - 2 - rr0 - dh2) +
      (if 1 ≤ dh1 ∧ 2 ≤ dh2 then c.vrh * resOrdExact dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) else 0) +
      (if c.hasDStar = true then c.vrf0 * t3Vrf0Ord c.mode c.dg dStarEff k0 rr0 else 0) +
      (if c.mode = 2 then c.vh11 * (2 * k0 - 2 - rr0) else 0)
    have hbase_eq : baseSub + (if c.hasDStar = true then c.vrf0 * t3Vrf0Ord c.mode c.dg dStarEff k0 rr0 else 0) = subTot := by
      dsimp only [baseSub, subTot]
      have hrh_eq : (if decide (1 ≤ dh1 ∧ 2 ≤ dh2) && (c.vrh != 0) then
            c.vrh * resOrdExact dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) else 0) =
          (if 1 ≤ dh1 ∧ 2 ≤ dh2 then c.vrh * resOrdExact dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) else 0) := by
        by_cases hp : 1 ≤ dh1 ∧ 2 ≤ dh2
        · by_cases hv : c.vrh = 0 <;> simp [hp, hv]
        · simp [hp]
      have hh11_eq : (if (c.mode == 2) && (c.vh11 != 0) then c.vh11 * (2 * k0 - 2 - rr0) else 0) =
          (if c.mode = 2 then c.vh11 * (2 * k0 - 2 - rr0) else 0) := by
        by_cases hp : c.mode = 2
        · by_cases hv : c.vh11 = 0 <;> simp [hp, hv]
        · simp [hp]
      rw [hrh_eq, hh11_eq]; omega
    have hNat : c.vx * rkN + h1 * mDenNat ≤ c.unNum.toNat + subTot * mDenNat := by
      have hk_ok := (allNat_eq_true_iff _ _).mp hpt k0 (by omega)
      set h1U : ℕ := c.ua - max (min c.vg c.vh1 * (2 * k0 - 1)) (min c.vg (c.vh1 + c.vh2) * (2 * k0 - 2))
      by_cases hU : Nat.ble (c.vx * rkN + h1U * mDenNat) c.unNum.toNat = true
      · have hleU : c.vx * rkN + h1U * mDenNat ≤ c.unNum.toNat := Nat.ble_eq.mp hU
        have hh1_le : h1 ≤ h1U := h1U_ge_h1 c.ua c.vg c.vh1 c.vh2 k0 rr0 hrr0
        have hm := Nat.mul_le_mul_right mDenNat hh1_le
        omega
      · rw [if_neg hU] at hk_ok
        have hrr_ok := (allNat_eq_true_iff _ _).mp hk_ok rr0 (by omega)
        by_cases hB : Nat.ble (c.vx * rkN + h1 * mDenNat) (c.unNum.toNat + baseSub * mDenNat) = true
        · have hleB : c.vx * rkN + h1 * mDenNat ≤ c.unNum.toNat + baseSub * mDenNat := Nat.ble_eq.mp hB
          have hsub_le : baseSub ≤ subTot := by omega
          have hm := Nat.mul_le_mul_right mDenNat hsub_le
          omega
        · simp only [← Bool.and_eq_true] at hrr_ok
          rw [if_neg hB] at hrr_ok
          by_cases hRf : (c.hasDStar && (c.vrf0 != 0)) = true
          · rw [if_pos hRf] at hrr_ok
            have hds : c.hasDStar = true := by simp at hRf; exact hRf.1
            have hrf0_eq : (if Nat.ble (dStarEff + 3) k0 then 2 * c.dg * k0 + dStarEff * rr0 - dStarEff * c.dg
                else t3Vrf0Ord c.mode c.dg dStarEff k0 rr0) = t3Vrf0Ord c.mode c.dg dStarEff k0 rr0 := by
              by_cases hge : Nat.ble (dStarEff + 3) k0 = true
              · rw [if_pos hge]
                exact (t3Vrf0Ord_eq_large c.mode c.dg dStarEff k0 rr0 hdg_pos (hds_pos hds) hdg_even hds_even (Nat.ble_eq.mp hge)).symm
              · rw [if_neg hge]
            rw [hrf0_eq] at hrr_ok
            have hleR := Nat.ble_eq.mp hrr_ok
            have htot_eq : baseSub + c.vrf0 * t3Vrf0Ord c.mode c.dg dStarEff k0 rr0 = subTot := by
              rw [← hbase_eq, if_pos hds]
            rwa [htot_eq] at hleR
          · rw [if_neg hRf] at hrr_ok; cases hrr_ok
    have hZ : ((c.vx : ℤ) * rankDiffNum 2 c.m c.s k0 +
        (max (0 : ℤ) ((c.ua : ℤ) - (c.vg : ℤ) * (rr0 : ℤ) -
            (c.vh1 : ℤ) * ((2 * k0 - 1 - rr0 : ℕ) : ℤ) - (c.vh2 : ℤ) * ((2 * k0 - 2 - rr0 : ℕ) : ℤ)) -
          (c.vlcg : ℤ) * ((B6407ParityT3.charge c.d2 c.dg c.d1 (rr0) : ℕ) : ℤ) -
          (c.vlch1 : ℤ) * ((2 * k0 - 1 - rr0 - dh1 : ℕ) : ℤ) -
          (c.vlch2 : ℤ) * ((2 * k0 - 2 - rr0 - dh2 : ℕ) : ℤ) -
          (if 1 ≤ dh1 ∧ 2 ≤ dh2 then (c.vrh : ℤ) * (resOrdExact dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) : ℤ) else 0) -
          (if c.hasDStar = true then (c.vrf0 : ℤ) * (t3Vrf0Ord c.mode c.dg dStarEff k0 rr0 : ℤ) else 0) -
          (if c.mode = 2 then (c.vh11 : ℤ) * ((2 * k0 - 2 - rr0 : ℕ) : ℤ) else 0)) * mDen : ℚ) ≤
        (c.unNum : ℚ) := by
      have hNatZ : (c.vx : ℤ) * (rkN : ℤ) + (h1 : ℤ) * mDen ≤ c.unNum + (subTot : ℤ) * mDen := by
        have h' : ((c.vx * rkN + h1 * mDenNat : ℕ) : ℤ) ≤ ((c.unNum.toNat + subTot * mDenNat : ℕ) : ℤ) := by
          exact_mod_cast hNat
        push_cast at h'
        rwa [hun_toNat] at h'
      have hrkZ : (rkN : ℤ) = rankDiffNum 2 c.m c.s k0 := rkDiffNat_cast 2 c.m c.s k0
      have hh1Z : (h1 : ℤ) = max (0 : ℤ) ((c.ua : ℤ) - (c.vg : ℤ) * (rr0 : ℤ) -
          (c.vh1 : ℤ) * ((2 * k0 - 1 - rr0 : ℕ) : ℤ) - (c.vh2 : ℤ) * ((2 * k0 - 2 - rr0 : ℕ) : ℤ)) := by
        dsimp only [h1]; rw [nat_sub_cast_eq_max_zero]; congr 1; push_cast; ring
      have hsubZ : (subTot : ℤ) =
          (c.vlcg : ℤ) * ((B6407ParityT3.charge c.d2 c.dg c.d1 (rr0) : ℕ) : ℤ) +
          (c.vlch1 : ℤ) * ((2 * k0 - 1 - rr0 - dh1 : ℕ) : ℤ) +
          (c.vlch2 : ℤ) * ((2 * k0 - 2 - rr0 - dh2 : ℕ) : ℤ) +
          (if 1 ≤ dh1 ∧ 2 ≤ dh2 then (c.vrh : ℤ) * (resOrdExact dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) : ℤ) else 0) +
          (if c.hasDStar = true then (c.vrf0 : ℤ) * (t3Vrf0Ord c.mode c.dg dStarEff k0 rr0 : ℤ) else 0) +
          (if c.mode = 2 then (c.vh11 : ℤ) * ((2 * k0 - 2 - rr0 : ℕ) : ℤ) else 0) := by
        simp only [subTot, Nat.cast_add, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero]
      have hb' : (c.vx : ℤ) * rankDiffNum 2 c.m c.s k0 +
          (max (0 : ℤ) ((c.ua : ℤ) - (c.vg : ℤ) * (rr0 : ℤ) -
              (c.vh1 : ℤ) * ((2 * k0 - 1 - rr0 : ℕ) : ℤ) - (c.vh2 : ℤ) * ((2 * k0 - 2 - rr0 : ℕ) : ℤ)) -
            (c.vlcg : ℤ) * ((B6407ParityT3.charge c.d2 c.dg c.d1 (rr0) : ℕ) : ℤ) -
            (c.vlch1 : ℤ) * ((2 * k0 - 1 - rr0 - dh1 : ℕ) : ℤ) -
            (c.vlch2 : ℤ) * ((2 * k0 - 2 - rr0 - dh2 : ℕ) : ℤ) -
            (if 1 ≤ dh1 ∧ 2 ≤ dh2 then (c.vrh : ℤ) * (resOrdExact dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) : ℤ) else 0) -
            (if c.hasDStar = true then (c.vrf0 : ℤ) * (t3Vrf0Ord c.mode c.dg dStarEff k0 rr0 : ℤ) else 0) -
            (if c.mode = 2 then (c.vh11 : ℤ) * ((2 * k0 - 2 - rr0 : ℕ) : ℤ) else 0)) * mDen ≤ c.unNum := by
        rw [hrkZ, hh1Z, hsubZ] at hNatZ
        linarith
      exact_mod_cast hb'
    push_cast [Int.cast_max] at hZ
    have hQ : (c.vx : ℚ) * (rankDiffNum 2 c.m c.s k0 : ℚ) +
        (max (0 : ℚ) ((c.ua : ℚ) - (c.vg : ℚ) * (rr0 : ℚ) -
            (c.vh1 : ℚ) * ((2 * k0 - 1 - rr0 : ℕ) : ℚ) - (c.vh2 : ℚ) * ((2 * k0 - 2 - rr0 : ℕ) : ℚ)) -
          (c.vlcg : ℚ) * ((B6407ParityT3.charge c.d2 c.dg c.d1 (rr0) : ℕ) : ℚ) -
          (c.vlch1 : ℚ) * ((2 * k0 - 1 - rr0 - dh1 : ℕ) : ℚ) -
          (c.vlch2 : ℚ) * ((2 * k0 - 2 - rr0 - dh2 : ℕ) : ℚ) -
          (if 1 ≤ dh1 ∧ 2 ≤ dh2 then (c.vrh : ℚ) * (resOrdExact dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) : ℚ) else 0) -
          (if c.hasDStar = true then (c.vrf0 : ℚ) * (t3Vrf0Ord c.mode c.dg dStarEff k0 rr0 : ℚ) else 0) -
          (if c.mode = 2 then (c.vh11 : ℚ) * ((2 * k0 - 2 - rr0 : ℕ) : ℚ) else 0)) * (mDen : ℚ) ≤
        (c.unNum : ℚ) := by
      split_ifs at hZ ⊢ <;> linarith
    rw [← hrk_eq k0]
    have hdiv := div_le_div_of_nonneg_right hQ hmDenQ.le
    rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
    linarith
  -- Slope inequalities in ℚ!
  have hslA : (c.vx : ℚ) * (rankDiffQ 2 c.m c.s K0 - rankDiffQ 2 c.m c.s (K0 - 1)) ≤
      2 * (c.vlch1 : ℚ) + 2 * (c.vlch2 : ℚ) +
      (if 1 ≤ dh1 ∧ 2 ≤ dh2 then 2 * ((dh1 : ℚ) + (dh2 : ℚ)) * (c.vrh : ℚ) else 0) +
      (if c.hasDStar = true then 2 * (c.dg : ℚ) * (c.vrf0 : ℚ) else 0) +
      (if c.mode = 2 then 2 * (c.vh11 : ℚ) else 0) := by
    have hZ : ((c.vx : ℤ) * (rankDiffNum 2 c.m c.s K0 - rankDiffNum 2 c.m c.s (K0 - 1)) : ℚ) ≤
        ((2 * (c.vlch1 : ℤ) + 2 * (c.vlch2 : ℤ) +
          (if 1 ≤ dh1 ∧ 2 ≤ dh2 then 2 * ((dh1 : ℤ) + (dh2 : ℤ)) * (c.vrh : ℤ) else 0) +
          (if c.hasDStar = true then 2 * (c.dg : ℤ) * (c.vrf0 : ℤ) else 0) +
          (if c.mode = 2 then 2 * (c.vh11 : ℤ) else 0)) * mDen : ℚ) := by
      exact_mod_cast (by simpa [dh1, dh2, decide_eq_true_eq, beq_iff_eq] using decide_eq_true_eq.mp hslopeA)
    push_cast at hZ
    have hdiv := div_le_div_of_nonneg_right (show (c.vx : ℚ) * ((rankDiffNum 2 c.m c.s K0 : ℚ) - (rankDiffNum 2 c.m c.s (K0 - 1) : ℚ)) ≤
        (2 * (c.vlch1 : ℚ) + 2 * (c.vlch2 : ℚ) +
          (if 1 ≤ dh1 ∧ 2 ≤ dh2 then 2 * ((dh1 : ℚ) + (dh2 : ℚ)) * (c.vrh : ℚ) else 0) +
          (if c.hasDStar = true then 2 * (c.dg : ℚ) * (c.vrf0 : ℚ) else 0) +
          (if c.mode = 2 then 2 * (c.vh11 : ℚ) else 0)) * (mDen : ℚ) by split_ifs at hZ ⊢ <;> linarith) hmDenQ.le
    rw [mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
    have h3 : (c.vx : ℚ) * ((rankDiffNum 2 c.m c.s K0 : ℚ) - (rankDiffNum 2 c.m c.s (K0 - 1) : ℚ)) / (mDen : ℚ) =
        (c.vx : ℚ) * (rankDiffQ 2 c.m c.s K0 - rankDiffQ 2 c.m c.s (K0 - 1)) := by
      rw [mul_sub, sub_div, mul_div_assoc, mul_div_assoc, hrk_eq K0, hrk_eq (K0 - 1), ← mul_sub]
    linarith
  have hslB : (c.vx : ℚ) * (rankDiffQ 2 c.m c.s K0 - rankDiffQ 2 c.m c.s (K0 - 1)) ≤
      2 * (c.vlcg : ℚ) +
      (if c.hasDStar = true then 2 * ((c.dg : ℚ) + (dStarEff : ℚ)) * (c.vrf0 : ℚ) else 0) := by
    have hZ : ((c.vx : ℤ) * (rankDiffNum 2 c.m c.s K0 - rankDiffNum 2 c.m c.s (K0 - 1)) : ℚ) ≤
        ((2 * (c.vlcg : ℤ) +
          (if c.hasDStar = true then 2 * ((c.dg : ℤ) + (dStarEff : ℤ)) * (c.vrf0 : ℤ) else 0)) * mDen : ℚ) := by
      exact_mod_cast (by simpa [dStarEff, decide_eq_true_eq] using decide_eq_true_eq.mp hslopeB)
    push_cast at hZ
    have hdiv := div_le_div_of_nonneg_right (show (c.vx : ℚ) * ((rankDiffNum 2 c.m c.s K0 : ℚ) - (rankDiffNum 2 c.m c.s (K0 - 1) : ℚ)) ≤
        (2 * (c.vlcg : ℚ) + (if c.hasDStar = true then 2 * ((c.dg : ℚ) + (dStarEff : ℚ)) * (c.vrf0 : ℚ) else 0)) * (mDen : ℚ) by
      split_ifs at hZ ⊢ <;> linarith) hmDenQ.le
    rw [mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
    have h3 : (c.vx : ℚ) * ((rankDiffNum 2 c.m c.s K0 : ℚ) - (rankDiffNum 2 c.m c.s (K0 - 1) : ℚ)) / (mDen : ℚ) =
        (c.vx : ℚ) * (rankDiffQ 2 c.m c.s K0 - rankDiffQ 2 c.m c.s (K0 - 1)) := by
      rw [mul_sub, sub_div, mul_div_assoc, mul_div_assoc, hrk_eq K0, hrk_eq (K0 - 1), ← mul_sub]
    linarith
  -- Extend pointwise bound to ALL (k0, rr0) with rr0 ≤ 2*k0 via the exact 2-ray decomposition!
  have hpt_all : ∀ (k0 rr0 : ℕ) (hrr0 : rr0 ≤ 2 * k0) (α : ℚ), (α = 0 ∨ α = 1) →
      (c.vx : ℚ) * rankDiffQ 2 c.m c.s k0 + (c.ua : ℚ) * α ≤
      (c.unNum : ℚ) / (mDen : ℚ) +
      (c.vg : ℚ) * (α * (rr0 : ℚ)) + (c.vh1 : ℚ) * (α * ((2 * k0 - 1 - rr0 : ℕ) : ℚ)) + (c.vh2 : ℚ) * (α * ((2 * k0 - 2 - rr0 : ℕ) : ℚ)) +
      (c.vlcg : ℚ) * ((B6407ParityT3.charge c.d2 c.dg c.d1 (rr0) : ℕ) : ℚ) +
      (c.vlch1 : ℚ) * ((2 * k0 - 1 - rr0 - dh1 : ℕ) : ℚ) +
      (c.vlch2 : ℚ) * ((2 * k0 - 2 - rr0 - dh2 : ℕ) : ℚ) +
      (if 1 ≤ dh1 ∧ 2 ≤ dh2 then (c.vrh : ℚ) * (resOrdExact dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) : ℚ) else 0) +
      (if c.hasDStar = true then (c.vrf0 : ℚ) * (t3Vrf0Ord c.mode c.dg dStarEff k0 rr0 : ℚ) else 0) +
      (if c.mode = 2 then (c.vh11 : ℚ) * ((2 * k0 - 2 - rr0 : ℕ) : ℚ) else 0) := by
    intro k0 rr0 hrr0 α hα
    have hα_max : (c.ua : ℚ) * α - (c.vg : ℚ) * (α * (rr0 : ℚ)) -
        (c.vh1 : ℚ) * (α * ((2 * k0 - 1 - rr0 : ℕ) : ℚ)) - (c.vh2 : ℚ) * (α * ((2 * k0 - 2 - rr0 : ℕ) : ℚ)) ≤
        max (0 : ℚ) ((c.ua : ℚ) - (c.vg : ℚ) * (rr0 : ℚ) -
          (c.vh1 : ℚ) * ((2 * k0 - 1 - rr0 : ℕ) : ℚ) - (c.vh2 : ℚ) * ((2 * k0 - 2 - rr0 : ℕ) : ℚ)) := by
      rcases hα with rfl | rfl
      · simp only [mul_zero, zero_mul, sub_zero, le_max_left]
      · simp only [mul_one, one_mul, le_max_right]
    by_cases hk0 : k0 ≤ K0
    · linarith [hpt_le k0 hk0 rr0 hrr0]
    · have hgt : K0 ≤ k0 := by omega
      set M : ℕ := max (dh1 + 1) (dh2 + 2)
      have hdgM : c.dg + M ≤ 2 * K0 := by dsimp [M, K0, dh1, dh2]; omega
      -- Choose base point rB ≤ 2 * K0 so every growing coordinate is already past its hinge!
      set rB : ℕ :=
        if rr0 ≤ c.dg then rr0
        else if 2 * k0 - rr0 ≤ M then 2 * K0 - (2 * k0 - rr0)
        else min rr0 (2 * K0 - M)
      have hrB_le : rB ≤ 2 * K0 := by dsimp [rB]; split_ifs <;> omega
      have hrB_le_rr : rB ≤ rr0 := by dsimp [rB]; split_ifs <;> omega
      have hrem_le : 2 * K0 - rB ≤ 2 * k0 - rr0 := by dsimp [rB]; split_ifs <;> omega
      set q : ℕ := rr0 - rB
      set p : ℕ := (2 * k0 - rr0) - (2 * K0 - rB)
      have hpq : p + q = 2 * (k0 - K0) := by omega
      have hp_hinge : 0 < p → M ≤ 2 * K0 - rB := by dsimp [p, rB]; split_ifs <;> omega
      have hq_hinge : 0 < q → c.dg ≤ rB := by dsimp [q, rB]; split_ifs <;> omega
      have hbase := hpt_le K0 le_rfl rB hrB_le
      have hmax_mono : max (0 : ℚ) ((c.ua : ℚ) - (c.vg : ℚ) * (rr0 : ℚ) -
            (c.vh1 : ℚ) * ((2 * k0 - 1 - rr0 : ℕ) : ℚ) - (c.vh2 : ℚ) * ((2 * k0 - 2 - rr0 : ℕ) : ℚ)) ≤
          max (0 : ℚ) ((c.ua : ℚ) - (c.vg : ℚ) * (rB : ℚ) -
            (c.vh1 : ℚ) * ((2 * K0 - 1 - rB : ℕ) : ℚ) - (c.vh2 : ℚ) * ((2 * K0 - 2 - rB : ℕ) : ℚ)) := by
        apply max_le (le_max_left _ _)
        refine le_trans ?_ (le_max_right _ _)
        have h1 : (rB : ℚ) ≤ (rr0 : ℚ) := by exact_mod_cast hrB_le_rr
        have h2 : ((2 * K0 - 1 - rB : ℕ) : ℚ) ≤ ((2 * k0 - 1 - rr0 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * K0 - 1 - rB ≤ 2 * k0 - 1 - rr0)
        have h3 : ((2 * K0 - 2 - rB : ℕ) : ℚ) ≤ ((2 * k0 - 2 - rr0 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * K0 - 2 - rB ≤ 2 * k0 - 2 - rr0)
        have hm1 := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ (c.vg : ℚ) by positivity)
        have hm2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ (c.vh1 : ℚ) by positivity)
        have hm3 := mul_le_mul_of_nonneg_left h3 (show (0 : ℚ) ≤ (c.vh2 : ℚ) by positivity)
        linarith only [hm1, hm2, hm3]
      have htail_rk := rankDiffQ_le_linear_tail 2 c.m c.s K0 k0 (by dsimp [K0]; omega) hgt
      have hstep_split : ((k0 - K0 : ℕ) : ℚ) = (p : ℚ) / 2 + (q : ℚ) / 2 := by
        have : (p : ℚ) + (q : ℚ) = 2 * ((k0 - K0 : ℕ) : ℚ) := by exact_mod_cast hpq
        linarith
      -- Check growth of every single term along (p, q)!
      have hlcg_g : (B6407ParityT3.charge c.d2 c.dg c.d1 rB : ℚ) + (q : ℚ) ≤
          (B6407ParityT3.charge c.d2 c.dg c.d1 rr0 : ℚ) := by
        exact_mod_cast B6407ParityT3.charge_grows c.d2 c.dg c.d1 rB rr0 q hrB_le_rr rfl hq_hinge
      have hlch1_g : ((2 * K0 - 1 - rB - dh1 : ℕ) : ℚ) + (p : ℚ) ≤ ((2 * k0 - 1 - rr0 - dh1 : ℕ) : ℚ) := by
        by_cases hp0 : p = 0
        · rw [hp0, Nat.cast_zero, add_zero]; exact_mod_cast (by omega : 2 * K0 - 1 - rB - dh1 ≤ 2 * k0 - 1 - rr0 - dh1)
        · have hM_rB := hp_hinge (Nat.pos_of_ne_zero hp0)
          exact_mod_cast (by dsimp [M] at hM_rB; omega : (2 * K0 - 1 - rB - dh1) + p ≤ 2 * k0 - 1 - rr0 - dh1)
      have hlch2_g : ((2 * K0 - 2 - rB - dh2 : ℕ) : ℚ) + (p : ℚ) ≤ ((2 * k0 - 2 - rr0 - dh2 : ℕ) : ℚ) := by
        by_cases hp0 : p = 0
        · rw [hp0, Nat.cast_zero, add_zero]; exact_mod_cast (by omega : 2 * K0 - 2 - rB - dh2 ≤ 2 * k0 - 2 - rr0 - dh2)
        · have hM_rB := hp_hinge (Nat.pos_of_ne_zero hp0)
          exact_mod_cast (by dsimp [M] at hM_rB; omega : (2 * K0 - 2 - rB - dh2) + p ≤ 2 * k0 - 2 - rr0 - dh2)
      have hh11_g : ((2 * K0 - 2 - rB : ℕ) : ℚ) + (p : ℚ) ≤ ((2 * k0 - 2 - rr0 : ℕ) : ℚ) := by
        by_cases hp0 : p = 0
        · rw [hp0, Nat.cast_zero, add_zero]; exact_mod_cast (by omega : 2 * K0 - 2 - rB ≤ 2 * k0 - 2 - rr0)
        · have hM_rB := hp_hinge (Nat.pos_of_ne_zero hp0)
          exact_mod_cast (by dsimp [M] at hM_rB; omega : (2 * K0 - 2 - rB) + p ≤ 2 * k0 - 2 - rr0)
      have hrh_g : (if 1 ≤ dh1 ∧ 2 ≤ dh2 then
          (c.vrh : ℚ) * (resOrdExact dh1 (2 * K0 - 1 - rB) dh2 (2 * K0 - 2 - rB) : ℚ) +
          ((dh1 : ℚ) + (dh2 : ℚ)) * (c.vrh : ℚ) * (p : ℚ) else 0) ≤
          (if 1 ≤ dh1 ∧ 2 ≤ dh2 then (c.vrh : ℚ) * (resOrdExact dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) : ℚ) else 0) := by
        split_ifs with hr
        · by_cases hp0 : p = 0
          · have h1 : 2 * k0 - 1 - rr0 = 2 * K0 - 1 - rB := by omega
            have h2 : 2 * k0 - 2 - rr0 = 2 * K0 - 2 - rB := by omega
            rw [hp0, h1, h2, Nat.cast_zero, mul_zero, add_zero]
          · have hM_rB := hp_hinge (Nat.pos_of_ne_zero hp0)
            have hre : resOrdExact dh1 (2 * K0 - 1 - rB) dh2 (2 * K0 - 2 - rB) + (dh1 + dh2) * p ≤
                resOrdExact dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) := by
              unfold resOrdExact
              have hd1ne : dh1 ≠ 0 := by omega
              have hd2ne : dh2 ≠ 0 := by omega
              simp only [hd1ne, hd2ne, ↓reduceIte]
              have hd1_leK : dh1 ≤ 2 * K0 - 1 - rB := by dsimp [M] at hM_rB; omega
              have hd2_leK : dh2 ≤ 2 * K0 - 2 - rB := by dsimp [M] at hM_rB; omega
              have hd1_lek : dh1 ≤ 2 * k0 - 1 - rr0 := by omega
              have hd2_lek : dh2 ≤ 2 * k0 - 2 - rr0 := by omega
              have hza : dh1 - (2 * K0 - 1 - rB) = 0 := by omega
              have hzb : dh2 - (2 * K0 - 2 - rB) = 0 := by omega
              have hzc : dh1 - (2 * k0 - 1 - rr0) = 0 := by omega
              have hzd : dh2 - (2 * k0 - 2 - rr0) = 0 := by omega
              rw [hza, hzb, hzc, hzd, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
              have hle1 : dh1 * dh2 ≤ dh2 * (2 * K0 - 1 - rB) + dh1 * (2 * K0 - 2 - rB) := by
                have h1 : dh1 ≤ 2 * K0 - 1 - rB := by omega
                have h2 : dh2 ≤ 2 * K0 - 2 - rB := by omega
                nlinarith only [h1, h2]
              have hle2 : dh1 * dh2 ≤ dh2 * (2 * k0 - 1 - rr0) + dh1 * (2 * k0 - 2 - rr0) := by
                have h1 : dh1 ≤ 2 * k0 - 1 - rr0 := by omega
                have h2 : dh2 ≤ 2 * k0 - 2 - rr0 := by omega
                nlinarith only [h1, h2]
              have hp1 : (2 * K0 - 1 - rB) + p = 2 * k0 - 1 - rr0 := by dsimp [M] at hM_rB; omega
              have hp2 : (2 * K0 - 2 - rB) + p = 2 * k0 - 2 - rr0 := by dsimp [M] at hM_rB; omega
              zify [hle1, hle2]
              have hp1Z : ((2 * K0 - 1 - rB : ℕ) : ℤ) + (p : ℤ) = ((2 * k0 - 1 - rr0 : ℕ) : ℤ) := by exact_mod_cast hp1
              have hp2Z : ((2 * K0 - 2 - rB : ℕ) : ℤ) + (p : ℤ) = ((2 * k0 - 2 - rr0 : ℕ) : ℤ) := by exact_mod_cast hp2
              have heqZ : ((dh2 : ℤ) * ((2 * K0 - 1 - rB : ℕ) : ℤ) + (dh1 : ℤ) * ((2 * K0 - 2 - rB : ℕ) : ℤ) - (dh1 : ℤ) * (dh2 : ℤ)) +
                  ((dh1 : ℤ) + (dh2 : ℤ)) * (p : ℤ) =
                  (dh2 : ℤ) * ((2 * k0 - 1 - rr0 : ℕ) : ℤ) + (dh1 : ℤ) * ((2 * k0 - 2 - rr0 : ℕ) : ℤ) - (dh1 : ℤ) * (dh2 : ℤ) := by
                linear_combination (dh2 : ℤ) * hp1Z + (dh1 : ℤ) * hp2Z
              linarith only [heqZ]
            have hreQ : (resOrdExact dh1 (2 * K0 - 1 - rB) dh2 (2 * K0 - 2 - rB) : ℚ) +
                ((dh1 : ℚ) + (dh2 : ℚ)) * (p : ℚ) ≤
                (resOrdExact dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) : ℚ) := by exact_mod_cast hre
            have hmul := mul_le_mul_of_nonneg_left hreQ (show (0 : ℚ) ≤ (c.vrh : ℚ) by positivity)
            linarith only [hmul]
        · exact le_rfl
      have hrf0_g : (if c.hasDStar = true then
          (c.vrf0 : ℚ) * (t3Vrf0Ord c.mode c.dg dStarEff K0 rB : ℚ) +
          ((c.dg : ℚ) * (p : ℚ) + ((c.dg : ℚ) + (dStarEff : ℚ)) * (q : ℚ)) * (c.vrf0 : ℚ) else 0) ≤
          (if c.hasDStar = true then (c.vrf0 : ℚ) * (t3Vrf0Ord c.mode c.dg dStarEff k0 rr0 : ℚ) else 0) := by
        split_ifs with hds
        · have hK_ds : dStarEff + 3 ≤ K0 := by dsimp [K0, dStarEff]; rw [if_pos hds]; split_ifs <;> omega
          have h1 := t3Vrf0Ord_eq_large c.mode c.dg dStarEff K0 rB hdg_pos (hds_pos hds) hdg_even hds_even hK_ds
          have h2 := t3Vrf0Ord_eq_large c.mode c.dg dStarEff k0 rr0 hdg_pos (hds_pos hds) hdg_even hds_even (by omega)
          rw [h1, h2]
          have hle1 : dStarEff * c.dg ≤ 2 * c.dg * K0 + dStarEff * rB := by nlinarith only [hK_ds]
          have hle2 : dStarEff * c.dg ≤ 2 * c.dg * k0 + dStarEff * rr0 := by nlinarith only [hK_ds, hgt]
          have heq : (2 * c.dg * K0 + dStarEff * rB - dStarEff * c.dg) +
              (c.dg * p + (c.dg + dStarEff) * q) = 2 * c.dg * k0 + dStarEff * rr0 - dStarEff * c.dg := by
            zify [hle1, hle2]
            have hqZ : (q : ℤ) = (rr0 : ℤ) - (rB : ℤ) := by omega
            have hpqZ : (p : ℤ) + (q : ℤ) = 2 * ((k0 : ℤ) - (K0 : ℤ)) := by omega
            linear_combination (c.dg : ℤ) * hpqZ + (dStarEff : ℤ) * hqZ
          have heqQ : ((2 * c.dg * K0 + dStarEff * rB - dStarEff * c.dg : ℕ) : ℚ) +
              ((c.dg : ℚ) * (p : ℚ) + ((c.dg : ℚ) + (dStarEff : ℚ)) * (q : ℚ)) =
              ((2 * c.dg * k0 + dStarEff * rr0 - dStarEff * c.dg : ℕ) : ℚ) := by exact_mod_cast heq
          have hmul := congrArg ((c.vrf0 : ℚ) * ·) heqQ
          linarith only [hmul]
        · exact le_rfl
      have hp_nn : (0 : ℚ) ≤ (p : ℚ) / 2 := by positivity
      have hq_nn : (0 : ℚ) ≤ (q : ℚ) / 2 := by positivity
      have hvx_nn : (0 : ℚ) ≤ (c.vx : ℚ) := by positivity
      have hcomb_sl : (c.vx : ℚ) * (rankDiffQ 2 c.m c.s K0 - rankDiffQ 2 c.m c.s (K0 - 1)) * ((k0 - K0 : ℕ) : ℚ) ≤
          (c.vlcg : ℚ) * (q : ℚ) + (c.vlch1 : ℚ) * (p : ℚ) + (c.vlch2 : ℚ) * (p : ℚ) +
          (if 1 ≤ dh1 ∧ 2 ≤ dh2 then ((dh1 : ℚ) + (dh2 : ℚ)) * (c.vrh : ℚ) * (p : ℚ) else 0) +
          (if c.hasDStar = true then ((c.dg : ℚ) * (p : ℚ) + ((c.dg : ℚ) + (dStarEff : ℚ)) * (q : ℚ)) * (c.vrf0 : ℚ) else 0) +
          (if c.mode = 2 then (c.vh11 : ℚ) * (p : ℚ) else 0) := by
        rw [hstep_split]
        have hA := mul_le_mul_of_nonneg_right hslA hp_nn
        have hB := mul_le_mul_of_nonneg_right hslB hq_nn
        split_ifs at hA hB ⊢ <;> linarith
      have hrk_mul := mul_le_mul_of_nonneg_left htail_rk hvx_nn
      have h1 := mul_le_mul_of_nonneg_left hlcg_g (show (0 : ℚ) ≤ (c.vlcg : ℚ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hlch1_g (show (0 : ℚ) ≤ (c.vlch1 : ℚ) by positivity)
      have h3 := mul_le_mul_of_nonneg_left hlch2_g (show (0 : ℚ) ≤ (c.vlch2 : ℚ) by positivity)
      have h4 : (if c.mode = 2 then (c.vh11 : ℚ) * ((2 * K0 - 2 - rB : ℕ) : ℚ) + (c.vh11 : ℚ) * (p : ℚ) else 0) ≤
          (if c.mode = 2 then (c.vh11 : ℚ) * ((2 * k0 - 2 - rr0 : ℕ) : ℚ) else 0) := by
        split_ifs
        · have := mul_le_mul_of_nonneg_left hh11_g (show (0 : ℚ) ≤ (c.vh11 : ℚ) by positivity); linarith
        · exact le_rfl
      split_ifs at hbase hcomb_sl h4 hrh_g hrf0_g ⊢ <;>
        linarith only [hα_max, hbase, hmax_mono, hrk_mul, hcomb_sl, h1, h2, h3, h4, hrh_g, hrf0_g]
  -- Step 2: Sum over i : Idx and divide by N!
  let L (x y : ℚ) : ℚ :=
    (c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((B6407HybridP64.A : ℚ) / (N : ℚ)) +
    (c.vg : ℚ) * (y * (wY : ℚ) / (N : ℚ)) +
    (c.vh1 : ℚ) * (((x - 1 - y) * (wY : ℚ) + 1) / (N : ℚ)) +
    (c.vh2 : ℚ) * (((x - 2 - y) * (wY : ℚ) + 2) / (N : ℚ)) +
    (c.vlcg : ℚ) * (((y - (c.dg : ℚ)) * (wY : ℚ)) / (N : ℚ)) +
    (c.vlch1 : ℚ) * (((x - 1 - y - (dh1 : ℚ)) * (wY : ℚ) + 1) / (N : ℚ)) +
    (c.vlch2 : ℚ) * (((x - 2 - y - (dh2 : ℚ)) * (wY : ℚ) + 2) / (N : ℚ)) +
    (if 1 ≤ dh1 ∧ 2 ≤ dh2 then
      (c.vrh : ℚ) * ((((dh2 : ℚ) * (x - 1 - y) + (dh1 : ℚ) * (x - 2 - y) - (dh1 : ℚ) * (dh2 : ℚ)) * (wY : ℚ) +
        ((dh2 : ℚ) + 2 * (dh1 : ℚ))) / (N : ℚ)) else 0) +
    (if c.hasDStar = true then
      (c.vrf0 : ℚ) * ((((c.dg : ℚ) * (x - (dStarEff : ℚ)) + (dStarEff : ℚ) * y) * (wY : ℚ)) / (N : ℚ)) else 0) +
    (if c.mode = 2 then (c.vh11 : ℚ) * (((x - 4 - y) * (wY : ℚ) + 1) / (N : ℚ)) else 0)
  have hsum_all : (c.vx : ℚ) * ((∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ)) ≤ L cVal cgVal := by
    have hpt_i : ∀ i : Idx,
        (c.vx : ℚ) * rankDiffQ 2 c.m c.s (k i) + (c.ua : ℚ) * (if i ∈ Az then (1 : ℚ) else 0) ≤
        (c.unNum : ℚ) / (mDen : ℚ) +
        (c.vg : ℚ) * ((if i ∈ Az then (1 : ℚ) else 0) * (rr i : ℚ)) +
        (c.vh1 : ℚ) * ((if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 1 - rr i : ℕ) : ℚ)) +
        (c.vh2 : ℚ) * ((if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 2 - rr i : ℕ) : ℚ)) +
        (c.vlcg : ℚ) * ((B6407ParityT3.charge c.d2 c.dg c.d1 (rr i) : ℕ) : ℚ) +
        (c.vlch1 : ℚ) * ((2 * k i - 1 - rr i - dh1 : ℕ) : ℚ) +
        (c.vlch2 : ℚ) * ((2 * k i - 2 - rr i - dh2 : ℕ) : ℚ) +
        (if 1 ≤ dh1 ∧ 2 ≤ dh2 then (c.vrh : ℚ) * (resOrdExact dh1 (2 * k i - 1 - rr i) dh2 (2 * k i - 2 - rr i) : ℚ) else 0) +
        (if c.hasDStar = true then (c.vrf0 : ℚ) * (t3Vrf0Ord c.mode c.dg dStarEff (k i) (rr i) : ℚ) else 0) +
        (if c.mode = 2 then (c.vh11 : ℚ) * ((2 * k i - 2 - rr i : ℕ) : ℚ) else 0) :=
      fun i => hpt_all (k i) (rr i) (hrr_le i) (if i ∈ Az then 1 else 0) (by split_ifs <;> simp)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt_i i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcardIdx] at hsum
    have hAz_sum : (∑ i : Idx, if i ∈ Az then (1 : ℚ) else 0) = (Az.card : ℚ) := by simp [Finset.sum_ite_mem]
    have hg_sum : (∑ i : Idx, (if i ∈ Az then (1 : ℚ) else 0) * (rr i : ℚ)) = ∑ i ∈ Az, (rr i : ℚ) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    have hh1_sum : (∑ i : Idx, (if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 1 - rr i : ℕ) : ℚ)) =
        ∑ i ∈ Az, ((2 * k i - 1 - rr i : ℕ) : ℚ) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    have hh2_sum : (∑ i : Idx, (if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 2 - rr i : ℕ) : ℚ)) =
        ∑ i ∈ Az, ((2 * k i - 2 - rr i : ℕ) : ℚ) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hAz_sum, hg_sum, hh1_sum, hh2_sum] at hsum
    have hAzQ : (B6407HybridP64.A : ℚ) ≤ (Az.card : ℚ) := by exact_mod_cast hAz
    have hrh_s : (∑ i : Idx, if 1 ≤ dh1 ∧ 2 ≤ dh2 then
          (c.vrh : ℚ) * (resOrdExact dh1 (2 * k i - 1 - rr i) dh2 (2 * k i - 2 - rr i) : ℚ) else 0) ≤
        (if 1 ≤ dh1 ∧ 2 ≤ dh2 then (c.vrh : ℚ) * (((dh2 : ℚ) * (cVal - 1 - cgVal) + (dh1 : ℚ) * (cVal - 2 - cgVal) -
          (dh1 : ℚ) * (dh2 : ℚ)) * (wY : ℚ) + ((dh2 : ℚ) + 2 * (dh1 : ℚ))) else 0) := by
      split_ifs with hr
      · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrh hr) (by positivity)
      · simp
    have hrf0_s : (∑ i : Idx, if c.hasDStar = true then
          (c.vrf0 : ℚ) * (t3Vrf0Ord c.mode c.dg dStarEff (k i) (rr i) : ℚ) else 0) ≤
        (if c.hasDStar = true then (c.vrf0 : ℚ) * (((c.dg : ℚ) * (cVal - (dStarEff : ℚ)) + (dStarEff : ℚ) * cgVal) * (wY : ℚ)) else 0) := by
      split_ifs with hds
      · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrf0 hds) (by positivity)
      · simp
    have hh11_s : (∑ i : Idx, if c.mode = 2 then (c.vh11 : ℚ) * ((2 * k i - 2 - rr i : ℕ) : ℚ) else 0) ≤
        (if c.mode = 2 then (c.vh11 : ℚ) * ((cVal - 4 - cgVal) * (wY : ℚ) + 1) else 0) := by
      split_ifs with hm2
      · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hh11 hm2) (by positivity)
      · simp
    have hcomb : (c.vx : ℚ) * (∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) ≤ (N : ℚ) * L cVal cgVal := by
      have hNL : (N : ℚ) * L cVal cgVal =
          (N : ℚ) * ((c.unNum : ℚ) / (mDen : ℚ)) - (c.ua : ℚ) * (B6407HybridP64.A : ℚ) +
          (c.vg : ℚ) * (cgVal * (wY : ℚ)) +
          (c.vh1 : ℚ) * ((cVal - 1 - cgVal) * (wY : ℚ) + 1) +
          (c.vh2 : ℚ) * ((cVal - 2 - cgVal) * (wY : ℚ) + 2) +
          (c.vlcg : ℚ) * ((cgVal - (c.dg : ℚ)) * (wY : ℚ)) +
          (c.vlch1 : ℚ) * ((cVal - 1 - cgVal - (dh1 : ℚ)) * (wY : ℚ) + 1) +
          (c.vlch2 : ℚ) * ((cVal - 2 - cgVal - (dh2 : ℚ)) * (wY : ℚ) + 2) +
          (if 1 ≤ dh1 ∧ 2 ≤ dh2 then
            (c.vrh : ℚ) * (((dh2 : ℚ) * (cVal - 1 - cgVal) + (dh1 : ℚ) * (cVal - 2 - cgVal) - (dh1 : ℚ) * (dh2 : ℚ)) * (wY : ℚ) +
              ((dh2 : ℚ) + 2 * (dh1 : ℚ))) else 0) +
          (if c.hasDStar = true then
            (c.vrf0 : ℚ) * (((c.dg : ℚ) * (cVal - (dStarEff : ℚ)) + (dStarEff : ℚ) * cgVal) * (wY : ℚ)) else 0) +
          (if c.mode = 2 then (c.vh11 : ℚ) * ((cVal - 4 - cgVal) * (wY : ℚ) + 1) else 0) := by
        have hmN : ∀ a b : ℚ, (N : ℚ) * (a * (b / (N : ℚ))) = a * b := fun a b => by
          rw [← mul_assoc, mul_comm (N : ℚ) a, mul_assoc, mul_div_cancel₀ _ hNQ.ne']
        dsimp only [L]; simp only [mul_add, mul_sub, mul_ite, mul_zero, hmN]
      rw [hNL]
      have ha := mul_le_mul_of_nonneg_left hAzQ (show (0 : ℚ) ≤ (c.ua : ℚ) by positivity)
      have h1 := mul_le_mul_of_nonneg_left hg (show (0 : ℚ) ≤ (c.vg : ℚ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hh1 (show (0 : ℚ) ≤ (c.vh1 : ℚ) by positivity)
      have h3 := mul_le_mul_of_nonneg_left hh2 (show (0 : ℚ) ≤ (c.vh2 : ℚ) by positivity)
      have h4 := mul_le_mul_of_nonneg_left hlcg (show (0 : ℚ) ≤ (c.vlcg : ℚ) by positivity)
      have h5 := mul_le_mul_of_nonneg_left hlch1 (show (0 : ℚ) ≤ (c.vlch1 : ℚ) by positivity)
      have h6 := mul_le_mul_of_nonneg_left hlch2 (show (0 : ℚ) ≤ (c.vlch2 : ℚ) by positivity)
      linarith only [hsum, ha, h1, h2, h3, h4, h5, h6, hrh_s, hrf0_s, hh11_s]
    rw [← mul_div_assoc, div_le_iff₀' hNQ]
    exact hcomb
  -- Step 3: Decode 4 corners + bilinear interpolation!
  have hL_corner : ∀ (cNum cDen cgNum cgDen : ℕ) (hcD : 0 < cDen) (hcgD : 0 < cgDen),
      checkT3Corner c cNum cDen cgNum cgDen = true →
      (c.m = 0 → L ((cNum : ℚ) / (cDen : ℚ)) ((cgNum : ℚ) / (cgDen : ℚ)) < 0) ∧
      (0 < c.m → L ((cNum : ℚ) / (cDen : ℚ)) ((cgNum : ℚ) / (cgDen : ℚ)) -
          (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 2 c.m c.s ((cNum : ℚ) / (cDen : ℚ)) <
        -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ))) := by
    intro cNum cDen cgNum cgDen hcD hcgD hep
    have hcDQ : (0 : ℚ) < (cDen : ℚ) := by exact_mod_cast hcD
    have hcgDQ : (0 : ℚ) < (cgDen : ℚ) := by exact_mod_cast hcgD
    unfold checkT3Corner at hep; dsimp only at hep
    set cZ : ℤ := (cNum : ℤ) * (cgDen : ℤ)
    set cgZ : ℤ := (cgNum : ℤ) * (cDen : ℤ)
    set uZ : ℤ := (cDen : ℤ) * (cgDen : ℤ)
    set linZ : ℤ :=
      -(c.ua : ℤ) * (B6407HybridP64.A : ℤ) * uZ +
      (c.vg : ℤ) * (cgZ * (wY : ℤ)) +
      (c.vh1 : ℤ) * ((cZ - uZ - cgZ) * (wY : ℤ) + uZ) +
      (c.vh2 : ℤ) * ((cZ - 2 * uZ - cgZ) * (wY : ℤ) + 2 * uZ) +
      (c.vlcg : ℤ) * ((cgZ - (c.dg : ℤ) * uZ) * (wY : ℤ)) +
      (c.vlch1 : ℤ) * ((cZ - (1 + (dh1 : ℤ)) * uZ - cgZ) * (wY : ℤ) + uZ) +
      (c.vlch2 : ℤ) * ((cZ - (2 + (dh2 : ℤ)) * uZ - cgZ) * (wY : ℤ) + 2 * uZ) +
      (if 1 ≤ dh1 ∧ 2 ≤ dh2 then
        (c.vrh : ℤ) * (((dh2 : ℤ) * (cZ - uZ - cgZ) + (dh1 : ℤ) * (cZ - 2 * uZ - cgZ) -
          (dh1 : ℤ) * (dh2 : ℤ) * uZ) * (wY : ℤ) + ((dh2 : ℤ) + 2 * (dh1 : ℤ)) * uZ) else 0) +
      (if c.hasDStar = true then
        (c.vrf0 : ℤ) * (((c.dg : ℤ) * (cZ - (dStarEff : ℤ) * uZ) + (dStarEff : ℤ) * cgZ) * (wY : ℤ)) else 0) +
      (if c.mode = 2 then (c.vh11 : ℤ) * ((cZ - 4 * uZ - cgZ) * (wY : ℤ) + uZ) else 0)
    have huQ : (uZ : ℚ) = (cDen : ℚ) * (cgDen : ℚ) := by dsimp [uZ]; push_cast; ring
    have hL_eq : L ((cNum : ℚ) / (cDen : ℚ)) ((cgNum : ℚ) / (cgDen : ℚ)) =
        ((c.unNum : ℚ) * (N : ℚ) * (uZ : ℚ) + (linZ : ℚ) * (mDen : ℚ)) / ((N : ℚ) * (mDen : ℚ) * (uZ : ℚ)) := by
      have huPos : (0 : ℚ) < (uZ : ℚ) := by rw [huQ]; positivity
      have huQ_ne : (uZ : ℚ) ≠ 0 := huPos.ne'
      have hc_eq : (cNum : ℚ) / (cDen : ℚ) = (cZ : ℚ) / (uZ : ℚ) := by
        dsimp only [cZ, uZ]; push_cast; field_simp [hcDQ.ne', hcgDQ.ne']
      have hcg_eq : (cgNum : ℚ) / (cgDen : ℚ) = (cgZ : ℚ) / (uZ : ℚ) := by
        dsimp only [cgZ, uZ]; push_cast; field_simp [hcDQ.ne', hcgDQ.ne']
      rw [hc_eq, hcg_eq, eq_div_iff (by positivity)]
      set cQ : ℚ := (cZ : ℚ); set cgQ : ℚ := (cgZ : ℚ); set uQ : ℚ := (uZ : ℚ)
      have hcl : ∀ a b : ℚ, (a * (b / (N : ℚ))) * ((N : ℚ) * (mDen : ℚ) * uQ) = (a * (b * uQ)) * (mDen : ℚ) :=
        fun a b => by field_simp [hNQ.ne']
      have h0 : ((c.unNum : ℚ) / (mDen : ℚ)) * ((N : ℚ) * (mDen : ℚ) * uQ) = (c.unNum : ℚ) * (N : ℚ) * uQ := by
        field_simp [hmDenQ.ne']
      have ha : ((c.ua : ℚ) * ((B6407HybridP64.A : ℚ) / (N : ℚ))) * ((N : ℚ) * (mDen : ℚ) * uQ) = ((c.ua : ℚ) * (B6407HybridP64.A : ℚ) * uQ) * (mDen : ℚ) := by
        rw [hcl]; ring
      have h1 : (cgQ / uQ * (wY : ℚ)) * uQ = cgQ * (wY : ℚ) := by field_simp [huQ_ne]
      have h2 : ((cQ / uQ - 1 - cgQ / uQ) * (wY : ℚ) + 1) * uQ = (cQ - uQ - cgQ) * (wY : ℚ) + uQ := by
        field_simp [huQ_ne]
      have h3 : ((cQ / uQ - 2 - cgQ / uQ) * (wY : ℚ) + 2) * uQ = (cQ - 2 * uQ - cgQ) * (wY : ℚ) + 2 * uQ := by
        field_simp [huQ_ne]
      have h4 : ((cgQ / uQ - (c.dg : ℚ)) * (wY : ℚ)) * uQ = (cgQ - (c.dg : ℚ) * uQ) * (wY : ℚ) := by
        field_simp [huQ_ne]
      have h5 : ((cQ / uQ - 1 - cgQ / uQ - (dh1 : ℚ)) * (wY : ℚ) + 1) * uQ =
          (cQ - (1 + (dh1 : ℚ)) * uQ - cgQ) * (wY : ℚ) + uQ := by field_simp [huQ_ne]; ring
      have h6 : ((cQ / uQ - 2 - cgQ / uQ - (dh2 : ℚ)) * (wY : ℚ) + 2) * uQ =
          (cQ - (2 + (dh2 : ℚ)) * uQ - cgQ) * (wY : ℚ) + 2 * uQ := by field_simp [huQ_ne]; ring
      have h7 : (((dh2 : ℚ) * (cQ / uQ - 1 - cgQ / uQ) + (dh1 : ℚ) * (cQ / uQ - 2 - cgQ / uQ) -
            (dh1 : ℚ) * (dh2 : ℚ)) * (wY : ℚ) + ((dh2 : ℚ) + 2 * (dh1 : ℚ))) * uQ =
          ((dh2 : ℚ) * (cQ - uQ - cgQ) + (dh1 : ℚ) * (cQ - 2 * uQ - cgQ) - (dh1 : ℚ) * (dh2 : ℚ) * uQ) * (wY : ℚ) +
            ((dh2 : ℚ) + 2 * (dh1 : ℚ)) * uQ := by field_simp [huQ_ne]
      have h8 : (((c.dg : ℚ) * (cQ / uQ - (dStarEff : ℚ)) + (dStarEff : ℚ) * (cgQ / uQ)) * (wY : ℚ)) * uQ =
          ((c.dg : ℚ) * (cQ - (dStarEff : ℚ) * uQ) + (dStarEff : ℚ) * cgQ) * (wY : ℚ) := by field_simp [huQ_ne]
      have h9 : ((cQ / uQ - 4 - cgQ / uQ) * (wY : ℚ) + 1) * uQ = (cQ - 4 * uQ - cgQ) * (wY : ℚ) + uQ := by
        field_simp [huQ_ne]
      have hlinQ : (linZ : ℚ) =
          -(c.ua : ℚ) * (B6407HybridP64.A : ℚ) * uQ +
          (c.vg : ℚ) * (cgQ * (wY : ℚ)) +
          (c.vh1 : ℚ) * ((cQ - uQ - cgQ) * (wY : ℚ) + uQ) +
          (c.vh2 : ℚ) * ((cQ - 2 * uQ - cgQ) * (wY : ℚ) + 2 * uQ) +
          (c.vlcg : ℚ) * ((cgQ - (c.dg : ℚ) * uQ) * (wY : ℚ)) +
          (c.vlch1 : ℚ) * ((cQ - (1 + (dh1 : ℚ)) * uQ - cgQ) * (wY : ℚ) + uQ) +
          (c.vlch2 : ℚ) * ((cQ - (2 + (dh2 : ℚ)) * uQ - cgQ) * (wY : ℚ) + 2 * uQ) +
          (if 1 ≤ dh1 ∧ 2 ≤ dh2 then
            (c.vrh : ℚ) * (((dh2 : ℚ) * (cQ - uQ - cgQ) + (dh1 : ℚ) * (cQ - 2 * uQ - cgQ) -
              (dh1 : ℚ) * (dh2 : ℚ) * uQ) * (wY : ℚ) + ((dh2 : ℚ) + 2 * (dh1 : ℚ)) * uQ) else 0) +
          (if c.hasDStar = true then
            (c.vrf0 : ℚ) * (((c.dg : ℚ) * (cQ - (dStarEff : ℚ) * uQ) + (dStarEff : ℚ) * cgQ) * (wY : ℚ)) else 0) +
          (if c.mode = 2 then (c.vh11 : ℚ) * ((cQ - 4 * uQ - cgQ) * (wY : ℚ) + uQ) else 0) := by
        dsimp only [linZ, cQ, cgQ, uQ]; simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg,
          Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_ite, Int.cast_zero]
      dsimp only [L]
      rw [hlinQ]
      have htop : ∀ x y : ℚ, (x + y) * ((N : ℚ) * (mDen : ℚ) * uQ) =
          x * ((N : ℚ) * (mDen : ℚ) * uQ) + y * ((N : ℚ) * (mDen : ℚ) * uQ) := fun _ _ => add_mul _ _ _
      have htopS : ∀ x y : ℚ, (x - y) * ((N : ℚ) * (mDen : ℚ) * uQ) =
          x * ((N : ℚ) * (mDen : ℚ) * uQ) - y * ((N : ℚ) * (mDen : ℚ) * uQ) := fun _ _ => sub_mul _ _ _
      have htopI : ∀ (P : Prop) [Decidable P] (x : ℚ),
          (if P then x else 0) * ((N : ℚ) * (mDen : ℚ) * uQ) =
          if P then x * ((N : ℚ) * (mDen : ℚ) * uQ) else 0 := fun P _ x => by rw [ite_mul, zero_mul]
      have hrmul : ∀ x y : ℚ, (x + y) * (mDen : ℚ) = x * (mDen : ℚ) + y * (mDen : ℚ) := fun _ _ => add_mul _ _ _
      have hrmulI : ∀ (P : Prop) [Decidable P] (x : ℚ),
          (if P then x else 0) * (mDen : ℚ) = if P then x * (mDen : ℚ) else 0 := fun P _ x => by rw [ite_mul, zero_mul]
      conv_lhs =>
        rw [htop, htop, htop, htop, htop, htop, htop, htop, htop, htopS]
        rw [htopI, htopI, htopI]
        rw [h0, ha, hcl, hcl, hcl, hcl, hcl, hcl, hcl, hcl, hcl]
        rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
      conv_rhs =>
        rw [hrmul, hrmul, hrmul, hrmul, hrmul, hrmul, hrmul, hrmul, hrmul]
        rw [hrmulI, hrmulI, hrmulI]
      simp only [neg_mul, sub_eq_add_neg, add_assoc]
    constructor
    · intro hm0
      have hm0b : (c.m == 0) = true := beq_iff_eq.mpr hm0
      rw [if_pos hm0b] at hep
      have hZ : c.unNum * (N : ℤ) * uZ + linZ < 0 := by
        have h' := decide_eq_true_eq.mp hep
        simpa [linZ, cZ, cgZ, uZ, dh1, dh2, dStarEff, decide_eq_true_eq, beq_iff_eq] using h'
      have hm1 : (mDen : ℚ) = 1 := by rw [hmDen_eq_orig]; simp [hm0b]
      rw [hL_eq, hm1, mul_one, mul_one]
      have huPos : (0 : ℚ) < (uZ : ℚ) := by rw [huQ]; positivity
      exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
    · intro hmpos
      have hm0b : (c.m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hmpos)
      rw [if_neg (by simp [hm0b])] at hep
      have hδD : 0 < c.δDen := by by_contra h; simp [Nat.ne_of_gt hmpos, show c.δDen = 0 by omega] at h6
      have hδDQ : (0 : ℚ) < (c.δDen : ℚ) := by exact_mod_cast hδD
      have hZ := decide_eq_true_eq.mp hep
      have hv := B6407SharpQuotient.vquotNum_div_eq 2 c.m c.s hmpos cNum cDen (by exact_mod_cast hcD)
      simp only [Int.cast_natCast] at hv
      have hmDen_eq : (mDen : ℚ) = (c.m : ℚ) * (c.m : ℚ) := by rw [hmDen_eq_orig]; simp [hm0b]
      have hvD_eq : (vquotDen c.m cDen : ℚ) = (N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ) := by
        unfold vquotDen; rw [hmDen_eq]; push_cast; ring
      have huPos : (0 : ℚ) < (uZ : ℚ) := by rw [huQ]; positivity
      have hsub_eq : L ((cNum : ℚ) / (cDen : ℚ)) ((cgNum : ℚ) / (cgDen : ℚ)) -
            (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 2 c.m c.s ((cNum : ℚ) / (cDen : ℚ)) =
          (((c.unNum : ℚ) * (N : ℚ) * (uZ : ℚ) + (linZ : ℚ) * (mDen : ℚ)) * (8 * (wY : ℚ) * (cDen : ℚ)) -
            (c.vx : ℚ) * (B6407SharpQuotient.vquotNum 2 c.m c.s cNum cDen : ℚ) * (cgDen : ℚ)) /
          ((N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (uZ : ℚ)) := by
        rw [hL_eq, ← hv, hvD_eq, huQ]
        field_simp [hNQ.ne', hmDenQ.ne', hcDQ.ne', hcgDQ.ne', hwYQ.ne']
      rw [hsub_eq]
      have hDpos : (0 : ℚ) < (N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (uZ : ℚ) := by positivity
      rw [show -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) = -((c.vx : ℚ) * (c.δNum : ℚ)) / (c.δDen : ℚ) by ring]
      rw [div_lt_div_iff₀ hDpos hδDQ]
      have hZ' : ((c.unNum * (N : ℤ) * uZ + linZ * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
          (c.vx : ℤ) * B6407SharpQuotient.vquotNum 2 c.m c.s cNum cDen * (cgDen : ℤ)) * (c.δDen : ℤ) <
          -((c.vx : ℤ) * (c.δNum : ℤ) * ((N : ℤ) * mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * uZ)) := by
        rw [hmDen_eq_orig]
        simpa [linZ, cZ, cgZ, uZ, dh1, dh2, dStarEff, hm0b, decide_eq_true_eq, beq_iff_eq] using hZ
      have hQ : (((c.unNum : ℚ) * (N : ℚ) * (uZ : ℚ) + (linZ : ℚ) * (mDen : ℚ)) * (8 * (wY : ℚ) * (cDen : ℚ)) -
          (c.vx : ℚ) * (B6407SharpQuotient.vquotNum 2 c.m c.s cNum cDen : ℚ) * (cgDen : ℚ)) * (c.δDen : ℚ) <
          -((c.vx : ℚ) * (c.δNum : ℚ) * ((N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (uZ : ℚ))) := by
        exact_mod_cast hZ'
      linarith
  -- Convex combination over the trapezoid `(cVal, cgVal)`!
  -- Notice `cg_max(x) = max(dg, x - capCg + 2/wY)` is CONVEX in `x`, so on `[cLo, cHi]` with `cVal = (1-t)*cLo + t*cHi`:
  -- `cgVal ≤ cg_max(cVal) ≤ (1-t)*cg_max(cLo) + t*cg_max(cHi)`!
  -- Hence `(cVal, cgVal)` lies in the convex hull of the 4 corners `(cLo, dg), (cLo, cg_max(cLo)), (cHi, dg), (cHi, cg_max(cHi))`!
  set capCg : ℕ := max (2 + dh2) (1 + dh1)
  set cLoQ : ℚ := (c.cLoNum : ℚ) / (c.cLoDen : ℚ)
  set cHiQ : ℚ := (c.cHiNum : ℚ) / (c.cHiDen : ℚ)
  set cgMax := fun (x : ℚ) => max (c.dg : ℚ) (x - (capCg : ℚ) + 2 / (wY : ℚ))
  have hcgPair_eq : ∀ (cNum cDen : ℕ) (hcD : 0 < cDen),
      let den := cDen * wY
      let lhs := cNum * wY + 2 * cDen
      let rhs := (c.dg + capCg) * den
      let pr : ℕ × ℕ := if lhs ≤ rhs then (c.dg, 1) else (lhs - capCg * den, den)
      0 < pr.2 ∧ (pr.1 : ℚ) / (pr.2 : ℚ) = cgMax ((cNum : ℚ) / (cDen : ℚ)) := by
    intro cNum cDen hcD
    dsimp only [cgMax]
    have hcDQ : (0 : ℚ) < (cDen : ℚ) := by exact_mod_cast hcD
    have hden_pos : 0 < cDen * wY := Nat.mul_pos hcD (by norm_num [wY, D])
    split_ifs with hle
    · refine ⟨by norm_num, ?_⟩
      rw [Nat.cast_one, div_one]
      symm; apply max_eq_left
      have hQ : (cNum : ℚ) * (wY : ℚ) + 2 * (cDen : ℚ) ≤ ((c.dg : ℚ) + (capCg : ℚ)) * ((cDen : ℚ) * (wY : ℚ)) := by
        exact_mod_cast hle
      have h1 : (cNum : ℚ) / (cDen : ℚ) - (capCg : ℚ) + 2 / (wY : ℚ) =
          ((cNum : ℚ) * (wY : ℚ) + 2 * (cDen : ℚ) - (capCg : ℚ) * ((cDen : ℚ) * (wY : ℚ))) / ((cDen : ℚ) * (wY : ℚ)) := by
        field_simp [hcDQ.ne', hwYQ.ne']; ring
      rw [h1, div_le_iff₀ (by positivity)]; linarith
    · refine ⟨hden_pos, ?_⟩
      have hgt_n : (c.dg + capCg) * (cDen * wY) < cNum * wY + 2 * cDen := Nat.lt_of_not_ge hle
      have hsub : capCg * (cDen * wY) ≤ cNum * wY + 2 * cDen :=
        (Nat.mul_le_mul_right (cDen * wY) (Nat.le_add_left capCg c.dg)).trans hgt_n.le
      have hQ : ((c.dg : ℚ) + (capCg : ℚ)) * ((cDen : ℚ) * (wY : ℚ)) < (cNum : ℚ) * (wY : ℚ) + 2 * (cDen : ℚ) := by
        exact_mod_cast hgt_n
      have h1 : ((cNum * wY + 2 * cDen - capCg * (cDen * wY) : ℕ) : ℚ) / ((cDen * wY : ℕ) : ℚ) =
          (cNum : ℚ) / (cDen : ℚ) - (capCg : ℚ) + 2 / (wY : ℚ) := by
        rw [Nat.cast_sub hsub]; push_cast; field_simp [hcDQ.ne', hwYQ.ne']; ring
      rw [h1]; symm; apply max_eq_right
      have h2 : (cNum : ℚ) / (cDen : ℚ) - (capCg : ℚ) + 2 / (wY : ℚ) =
          ((cNum : ℚ) * (wY : ℚ) + 2 * (cDen : ℚ) - (capCg : ℚ) * ((cDen : ℚ) * (wY : ℚ))) / ((cDen : ℚ) * (wY : ℚ)) := by
        field_simp [hcDQ.ne', hwYQ.ne']; ring
      rw [h2, le_div_iff₀ (by positivity)]; linarith
  have hprLo := hcgPair_eq c.cLoNum c.cLoDen hcLoD
  have hprHi := hcgPair_eq c.cHiNum c.cHiDen hcHiD
  have hC0 := hL_corner c.cLoNum c.cLoDen c.dg 1 hcLoD (by norm_num) hep0
  have hC1 := hL_corner c.cLoNum c.cLoDen _ _ hcLoD hprLo.1 hep1
  have hC2 := hL_corner c.cHiNum c.cHiDen c.dg 1 hcHiD (by norm_num) hep2
  have hC3 := hL_corner c.cHiNum c.cHiDen _ _ hcHiD hprHi.1 hep3
  rw [Nat.cast_one, div_one] at hC0 hC2
  rw [hprLo.2] at hC1
  rw [hprHi.2] at hC3
  -- Express (cVal, cgVal) as convex combination of (cLo, yLo) and (cHi, yHi)!
  set t : ℚ := (cVal - cLoQ) / (cHiQ - cLoQ)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hcltQ).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hcltQ)).mpr (sub_le_sub_right hhi _)
  have hcVal_eq : cVal = (1 - t) * cLoQ + t * cHiQ := by
    have hden : cHiQ - cLoQ ≠ 0 := (sub_pos.mpr hcltQ).ne'
    dsimp only [t]; field_simp [hden]; ring
  have hcg_ub : cgVal ≤ (1 - t) * cgMax cLoQ + t * cgMax cHiQ := by
    refine hcg_hi.trans ?_
    apply max_le
    · have h1 : (c.dg : ℚ) ≤ cgMax cLoQ := le_max_left _ _
      have h2 : (c.dg : ℚ) ≤ cgMax cHiQ := le_max_left _ _
      have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith only [ht1] : (0 : ℚ) ≤ 1 - t)
      have hm2 := mul_le_mul_of_nonneg_left h2 ht0
      linarith only [hm1, hm2]
    · have h1 : cLoQ - (capCg : ℚ) + 2 / (wY : ℚ) ≤ cgMax cLoQ := le_max_right _ _
      have h2 : cHiQ - (capCg : ℚ) + 2 / (wY : ℚ) ≤ cgMax cHiQ := le_max_right _ _
      have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith only [ht1] : (0 : ℚ) ≤ 1 - t)
      have hm2 := mul_le_mul_of_nonneg_left h2 ht0
      rw [hcVal_eq]; linarith only [hm1, hm2]
  -- L is affine in (x, y)!
  have hL_aff : ∀ x₁ y₁ x₂ y₂ s : ℚ, L ((1 - s) * x₁ + s * x₂) ((1 - s) * y₁ + s * y₂) =
      (1 - s) * L x₁ y₁ + s * L x₂ y₂ := by
    intro x₁ y₁ x₂ y₂ s
    have hconst : ∀ a : ℚ, a = (1 - s) * a + s * a := fun a => by ring
    have hadd : ∀ a₁ a₂ b₁ b₂ : ℚ, ((1 - s) * a₁ + s * a₂) + ((1 - s) * b₁ + s * b₂) =
        (1 - s) * (a₁ + b₁) + s * (a₂ + b₂) := fun _ _ _ _ => by ring
    have haddC : ∀ a₁ a₂ k : ℚ, ((1 - s) * a₁ + s * a₂) + k = (1 - s) * (a₁ + k) + s * (a₂ + k) :=
      fun _ _ _ => by ring
    have hlmul : ∀ k a₁ a₂ : ℚ, k * ((1 - s) * a₁ + s * a₂) = (1 - s) * (k * a₁) + s * (k * a₂) :=
      fun _ _ _ => by ring
    have hrmul : ∀ k a₁ a₂ : ℚ, ((1 - s) * a₁ + s * a₂) * k = (1 - s) * (a₁ * k) + s * (a₂ * k) :=
      fun _ _ _ => by ring
    have hdiv : ∀ k a₁ a₂ : ℚ, ((1 - s) * a₁ + s * a₂) / k = (1 - s) * (a₁ / k) + s * (a₂ / k) :=
      fun _ _ _ => by ring
    have hite : ∀ (P : Prop) [Decidable P] (a₁ a₂ : ℚ),
        (if P then (1 - s) * a₁ + s * a₂ else 0) = (1 - s) * (if P then a₁ else 0) + s * (if P then a₂ else 0) := by
      intro P _ a₁ a₂; split_ifs <;> ring
    have t0 : (c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((B6407HybridP64.A : ℚ) / (N : ℚ)) =
        (1 - s) * ((c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((B6407HybridP64.A : ℚ) / (N : ℚ))) +
        s * ((c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((B6407HybridP64.A : ℚ) / (N : ℚ))) := hconst _
    have t1 : ((1 - s) * y₁ + s * y₂) * (wY : ℚ) / (N : ℚ) =
        (1 - s) * (y₁ * (wY : ℚ) / (N : ℚ)) + s * (y₂ * (wY : ℚ) / (N : ℚ)) := by rw [hrmul, hdiv]
    have t2 : (((1 - s) * x₁ + s * x₂ - 1 - ((1 - s) * y₁ + s * y₂)) * (wY : ℚ) + 1) / (N : ℚ) =
        (1 - s) * (((x₁ - 1 - y₁) * (wY : ℚ) + 1) / (N : ℚ)) + s * (((x₂ - 1 - y₂) * (wY : ℚ) + 1) / (N : ℚ)) := by
      rw [show (1 - s) * x₁ + s * x₂ - 1 - ((1 - s) * y₁ + s * y₂) = (1 - s) * (x₁ - 1 - y₁) + s * (x₂ - 1 - y₂) by ring,
        hrmul, haddC, hdiv]
    have t3 : (((1 - s) * x₁ + s * x₂ - 2 - ((1 - s) * y₁ + s * y₂)) * (wY : ℚ) + 2) / (N : ℚ) =
        (1 - s) * (((x₁ - 2 - y₁) * (wY : ℚ) + 2) / (N : ℚ)) + s * (((x₂ - 2 - y₂) * (wY : ℚ) + 2) / (N : ℚ)) := by
      rw [show (1 - s) * x₁ + s * x₂ - 2 - ((1 - s) * y₁ + s * y₂) = (1 - s) * (x₁ - 2 - y₁) + s * (x₂ - 2 - y₂) by ring,
        hrmul, haddC, hdiv]
    have t4 : (((1 - s) * y₁ + s * y₂ - (c.dg : ℚ)) * (wY : ℚ)) / (N : ℚ) =
        (1 - s) * (((y₁ - (c.dg : ℚ)) * (wY : ℚ)) / (N : ℚ)) + s * (((y₂ - (c.dg : ℚ)) * (wY : ℚ)) / (N : ℚ)) := by
      rw [show (1 - s) * y₁ + s * y₂ - (c.dg : ℚ) = (1 - s) * (y₁ - (c.dg : ℚ)) + s * (y₂ - (c.dg : ℚ)) by ring, hrmul, hdiv]
    have t5 : (((1 - s) * x₁ + s * x₂ - 1 - ((1 - s) * y₁ + s * y₂) - (dh1 : ℚ)) * (wY : ℚ) + 1) / (N : ℚ) =
        (1 - s) * (((x₁ - 1 - y₁ - (dh1 : ℚ)) * (wY : ℚ) + 1) / (N : ℚ)) +
        s * (((x₂ - 1 - y₂ - (dh1 : ℚ)) * (wY : ℚ) + 1) / (N : ℚ)) := by
      rw [show (1 - s) * x₁ + s * x₂ - 1 - ((1 - s) * y₁ + s * y₂) - (dh1 : ℚ) =
          (1 - s) * (x₁ - 1 - y₁ - (dh1 : ℚ)) + s * (x₂ - 1 - y₂ - (dh1 : ℚ)) by ring, hrmul, haddC, hdiv]
    have t6 : (((1 - s) * x₁ + s * x₂ - 2 - ((1 - s) * y₁ + s * y₂) - (dh2 : ℚ)) * (wY : ℚ) + 2) / (N : ℚ) =
        (1 - s) * (((x₁ - 2 - y₁ - (dh2 : ℚ)) * (wY : ℚ) + 2) / (N : ℚ)) +
        s * (((x₂ - 2 - y₂ - (dh2 : ℚ)) * (wY : ℚ) + 2) / (N : ℚ)) := by
      rw [show (1 - s) * x₁ + s * x₂ - 2 - ((1 - s) * y₁ + s * y₂) - (dh2 : ℚ) =
          (1 - s) * (x₁ - 2 - y₁ - (dh2 : ℚ)) + s * (x₂ - 2 - y₂ - (dh2 : ℚ)) by ring, hrmul, haddC, hdiv]
    have t7 : ((((dh2 : ℚ) * ((1 - s) * x₁ + s * x₂ - 1 - ((1 - s) * y₁ + s * y₂)) +
          (dh1 : ℚ) * ((1 - s) * x₁ + s * x₂ - 2 - ((1 - s) * y₁ + s * y₂)) - (dh1 : ℚ) * (dh2 : ℚ)) * (wY : ℚ) +
          ((dh2 : ℚ) + 2 * (dh1 : ℚ))) / (N : ℚ)) =
        (1 - s) * ((((dh2 : ℚ) * (x₁ - 1 - y₁) + (dh1 : ℚ) * (x₁ - 2 - y₁) - (dh1 : ℚ) * (dh2 : ℚ)) * (wY : ℚ) +
          ((dh2 : ℚ) + 2 * (dh1 : ℚ))) / (N : ℚ)) +
        s * ((((dh2 : ℚ) * (x₂ - 1 - y₂) + (dh1 : ℚ) * (x₂ - 2 - y₂) - (dh1 : ℚ) * (dh2 : ℚ)) * (wY : ℚ) +
          ((dh2 : ℚ) + 2 * (dh1 : ℚ))) / (N : ℚ)) := by
      rw [show (dh2 : ℚ) * ((1 - s) * x₁ + s * x₂ - 1 - ((1 - s) * y₁ + s * y₂)) +
            (dh1 : ℚ) * ((1 - s) * x₁ + s * x₂ - 2 - ((1 - s) * y₁ + s * y₂)) - (dh1 : ℚ) * (dh2 : ℚ) =
          (1 - s) * ((dh2 : ℚ) * (x₁ - 1 - y₁) + (dh1 : ℚ) * (x₁ - 2 - y₁) - (dh1 : ℚ) * (dh2 : ℚ)) +
          s * ((dh2 : ℚ) * (x₂ - 1 - y₂) + (dh1 : ℚ) * (x₂ - 2 - y₂) - (dh1 : ℚ) * (dh2 : ℚ)) by ring,
        hrmul, haddC, hdiv]
    have t8 : ((((c.dg : ℚ) * ((1 - s) * x₁ + s * x₂ - (dStarEff : ℚ)) +
          (dStarEff : ℚ) * ((1 - s) * y₁ + s * y₂)) * (wY : ℚ)) / (N : ℚ)) =
        (1 - s) * ((((c.dg : ℚ) * (x₁ - (dStarEff : ℚ)) + (dStarEff : ℚ) * y₁) * (wY : ℚ)) / (N : ℚ)) +
        s * ((((c.dg : ℚ) * (x₂ - (dStarEff : ℚ)) + (dStarEff : ℚ) * y₂) * (wY : ℚ)) / (N : ℚ)) := by
      rw [show (c.dg : ℚ) * ((1 - s) * x₁ + s * x₂ - (dStarEff : ℚ)) + (dStarEff : ℚ) * ((1 - s) * y₁ + s * y₂) =
          (1 - s) * ((c.dg : ℚ) * (x₁ - (dStarEff : ℚ)) + (dStarEff : ℚ) * y₁) +
          s * ((c.dg : ℚ) * (x₂ - (dStarEff : ℚ)) + (dStarEff : ℚ) * y₂) by ring, hrmul, hdiv]
    have t9 : (((1 - s) * x₁ + s * x₂ - 4 - ((1 - s) * y₁ + s * y₂)) * (wY : ℚ) + 1) / (N : ℚ) =
        (1 - s) * (((x₁ - 4 - y₁) * (wY : ℚ) + 1) / (N : ℚ)) + s * (((x₂ - 4 - y₂) * (wY : ℚ) + 1) / (N : ℚ)) := by
      rw [show (1 - s) * x₁ + s * x₂ - 4 - ((1 - s) * y₁ + s * y₂) = (1 - s) * (x₁ - 4 - y₁) + s * (x₂ - 4 - y₂) by ring,
        hrmul, haddC, hdiv]
    dsimp only [L]
    conv_lhs =>
      rw [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]
      rw [hlmul, hlmul, hlmul, hlmul, hlmul, hlmul, hlmul, hlmul, hlmul]
      rw [hite, hite, hite]
      rw [hadd, hadd, hadd, hadd, hadd, hadd, hadd, hadd, hadd]
  have hL_y_bound : ∀ B : ℚ,
      L cLoQ (c.dg : ℚ) < B → L cLoQ (cgMax cLoQ) < B →
      L cHiQ (c.dg : ℚ) < B → L cHiQ (cgMax cHiQ) < B →
      L cVal cgVal < B := by
    intro B hb0 hb1 hb2 hb3
    have hL_top : L cVal ((1 - t) * cgMax cLoQ + t * cgMax cHiQ) < B := by
      rw [hcVal_eq, hL_aff]; exact convex_comb_lt ht0 ht1 hb1 hb3
    have hL_bot : L cVal (c.dg : ℚ) < B := by
      have : (c.dg : ℚ) = (1 - t) * (c.dg : ℚ) + t * (c.dg : ℚ) := by ring
      rw [hcVal_eq, this, hL_aff]; exact convex_comb_lt ht0 ht1 hb0 hb2
    set yTop : ℚ := (1 - t) * cgMax cLoQ + t * cgMax cHiQ
    by_cases heq : (c.dg : ℚ) = yTop
    · have hcg_eq : cgVal = (c.dg : ℚ) := by linarith
      rwa [hcg_eq]
    · have hlt : (c.dg : ℚ) < yTop := lt_of_le_of_ne (hcg_lo.trans hcg_ub) heq
      set u : ℚ := (cgVal - (c.dg : ℚ)) / (yTop - (c.dg : ℚ))
      have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hcg_lo) (sub_pos.mpr hlt).le
      have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hcg_ub _)
      have hy_eq : cgVal = (1 - u) * (c.dg : ℚ) + u * yTop := by
        have hden : yTop - (c.dg : ℚ) ≠ 0 := (sub_pos.mpr hlt).ne'
        dsimp only [u]; field_simp [hden]; ring
      have hx_eq : cVal = (1 - u) * cVal + u * cVal := by ring
      rw [hx_eq, hy_eq, hL_aff]; exact convex_comb_lt hu0 hu1 hL_bot hL_top
  constructor
  · intro hm0
    have hvx0 : c.vx = 0 := by by_contra hne; simp [hm0, hne] at h5
    have hL_lt : L cVal cgVal < 0 := hL_y_bound 0 (hC0.1 hm0) (hC1.1 hm0) (hC2.1 hm0) (hC3.1 hm0)
    have h0le : (0 : ℚ) ≤ L cVal cgVal := by simpa [hvx0] using hsum_all
    linarith
  · intro hmpos
    have hm0b : (c.m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hmpos)
    have hvxpos : 0 < c.vx := by by_contra h; simp [Nat.ne_of_gt hmpos, show c.vx = 0 by omega] at h6
    have hvxQ : (0 : ℚ) < (c.vx : ℚ) := by exact_mod_cast hvxpos
    have hsec := B6407SharpQuotient.vquotLbQ_ge_secant 2 c.m c.s hmpos hlo hhi hcltQ
    -- Subtract the secant linear function `S(x) = vx * ((1 - (x-cLo)/(cHi-cLo))*vqLo + ((x-cLo)/(cHi-cLo))*vqHi)`!
    set vLo : ℚ := B6407SharpQuotient.vquotLbQ 2 c.m c.s cLoQ
    set vHi : ℚ := B6407SharpQuotient.vquotLbQ 2 c.m c.s cHiQ
    set B : ℚ := -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ))
    have hL_top : L cVal ((1 - t) * cgMax cLoQ + t * cgMax cHiQ) - (c.vx : ℚ) * ((1 - t) * vLo + t * vHi) < B := by
      rw [hcVal_eq, hL_aff]
      have hcc := convex_comb_lt ht0 ht1 (hC1.2 hmpos) (hC3.2 hmpos)
      linarith
    have hL_bot : L cVal (c.dg : ℚ) - (c.vx : ℚ) * ((1 - t) * vLo + t * vHi) < B := by
      have : (c.dg : ℚ) = (1 - t) * (c.dg : ℚ) + t * (c.dg : ℚ) := by ring
      rw [hcVal_eq, this, hL_aff]
      have hcc := convex_comb_lt ht0 ht1 (hC0.2 hmpos) (hC2.2 hmpos)
      linarith
    have hL_lt : L cVal cgVal - (c.vx : ℚ) * ((1 - t) * vLo + t * vHi) < B := by
      set yTop : ℚ := (1 - t) * cgMax cLoQ + t * cgMax cHiQ
      by_cases heq : (c.dg : ℚ) = yTop
      · have hcg_eq : cgVal = (c.dg : ℚ) := by linarith
        rwa [hcg_eq]
      · have hlt : (c.dg : ℚ) < yTop := lt_of_le_of_ne (hcg_lo.trans hcg_ub) heq
        set u : ℚ := (cgVal - (c.dg : ℚ)) / (yTop - (c.dg : ℚ))
        have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hcg_lo) (sub_pos.mpr hlt).le
        have hu1 : u ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hcg_ub _)
        have hy_eq : cgVal = (1 - u) * (c.dg : ℚ) + u * yTop := by
          have hden : yTop - (c.dg : ℚ) ≠ 0 := (sub_pos.mpr hlt).ne'
          dsimp only [u]; field_simp [hden]; ring
        have hx_eq : cVal = (1 - u) * cVal + u * cVal := by ring
        rw [hx_eq, hy_eq, hL_aff]
        have hcc := convex_comb_lt hu0 hu1 hL_bot hL_top
        linarith
    rw [if_neg (by simp [hm0b])] at hcap
    refine ⟨?_, hcap⟩
    have h1 : (c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) <
        (c.vx : ℚ) * (B6407SharpQuotient.vquotLbQ 2 c.m c.s cVal - (∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ)) := by
      dsimp only [B, vLo, vHi] at hL_lt
      have hsm := mul_le_mul_of_nonneg_left hsec hvxQ.le
      linarith only [hL_lt, hsum_all, hsm]
    exact lt_of_mul_lt_mul_left h1 hvxQ.le

end B6407IntSmallCerts
end ProximityPrize.SubmissionBinaryLower
