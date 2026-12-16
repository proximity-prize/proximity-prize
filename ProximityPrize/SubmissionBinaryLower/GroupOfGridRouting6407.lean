import ProximityPrize.SubmissionBinaryLower.Binary6407IntSmallCertsPart3
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407IntSmallCertsPart2
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407T4Rows
import ProximityPrize.SubmissionBinaryLower.GroupOfB6401KerDOrders
import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart23
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4NonK

-- Source unit Binary6407IntSmallCerts.lean
section UnitOfBinary6407IntSmallCerts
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

/-! ### Part 5: Table 3 Subcase 2B (`(8, 6, 10, 11)`) pure-`Int` checker & soundness -/

def t3_2BVrf0Sub (dSub k rSub : ℕ) : ℕ :=
  if k == 0 then 0
  else
    let vk := resOrdWeighted2Fast 11 (4 * k + 4) (dSub / 2) rSub - 2 * dSub
    let vp0 := resOrdExact 0 (2 * k - 2) dSub rSub + 11 * (rSub - dSub)
    let vp := ((List.range 12).map (fun d0 =>
      resOrdExact d0 (2 * k - 2) dSub rSub + (11 - d0) * (rSub - dSub))).foldl Nat.min vp0
    max vk vp

lemma t3_2BVrf0Sub_eq_large (dSub k rSub : ℕ) (hd : dSub = 2 ∨ dSub = 4) (hk : 14 ≤ k) :
    t3_2BVrf0Sub dSub k rSub = 2 * dSub * k + 11 * rSub - 11 * dSub := by
  have hk0 : (k == 0) = false := by simp; omega
  have hvp_le : ((List.range 12).map (fun d0 =>
      resOrdExact d0 (2 * k - 2) dSub rSub + (11 - d0) * (rSub - dSub))).foldl Nat.min
        (resOrdExact 0 (2 * k - 2) dSub rSub + 11 * (rSub - dSub)) ≤
      2 * dSub * k + 11 * rSub - 11 * dSub := by
    have hfold_le_mem : ∀ (l : List ℕ) (init x : ℕ), x ∈ l → l.foldl Nat.min init ≤ x := by
      intro l; induction l with
      | nil => intro _ _ hx; cases hx
      | cons a t ih =>
        intro init x hx; simp only [List.foldl_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | ht
        · have hle : ∀ (l' : List ℕ) (z : ℕ), l'.foldl Nat.min z ≤ z := by
            intro l'; induction l' with
            | nil => intro _; exact le_rfl
            | cons b bs ih' => intro z; simp only [List.foldl_cons]; exact (ih' _).trans (Nat.min_le_left _ _)
          exact (hle t _).trans (Nat.min_le_right _ _)
        · exact ih _ x ht
    have hmem : resOrdExact 11 (2 * k - 2) dSub rSub + (11 - 11) * (rSub - dSub) ∈
        (List.range 12).map (fun d0 => resOrdExact d0 (2 * k - 2) dSub rSub + (11 - d0) * (rSub - dSub)) :=
      List.mem_map.mpr ⟨11, List.mem_range.mpr (by omega), rfl⟩
    refine (hfold_le_mem _ _ _ hmem).trans ?_
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    unfold resOrdExact
    have h0 : 11 - (2 * k - 2) = 0 := by omega
    rcases hd with rfl | rfl <;> (simp only [OfNat.ofNat_ne_zero, ↓reduceIte, h0, Nat.zero_mul, Nat.add_zero]; omega)
  unfold t3_2BVrf0Sub
  simp only [hk0, Bool.false_eq_true, ↓reduceIte, resOrdWeighted2Fast_eq]
  have hvk : resOrdWeighted 11 (4 * k + 4) (dSub / 2) rSub 2 - 2 * dSub =
      2 * dSub * k + 11 * rSub - 11 * dSub := by
    rw [resOrdWeighted_eq_of_two_mul_le 11 (4 * k + 4) (dSub / 2) rSub (by omega)
      (by rcases hd with rfl | rfl <;> omega) (by omega)]
    rcases hd with rfl | rfl <;> omega
  rw [hvk]; exact Nat.max_eq_left hvp_le

/-- Table 3 Subcase 2B certificate for `(8, 6, 10, 11)`. -/
structure T3_2BCert where
  cLoNum : ℕ
  cLoDen : ℕ
  cHiNum : ℕ
  cHiDen : ℕ
  m : ℕ
  s : ℕ
  ua : ℕ
  vq : ℕ
  vg1 : ℕ
  vh1 : ℕ
  vu : ℕ
  vlcq : ℕ
  vlcg1 : ℕ
  vlch1 : ℕ
  vrq : ℕ
  vx : ℕ
  vrf0q : ℕ
  vrf0g1 : ℕ
  unNum : ℤ
  δNum : ℕ
  δDen : ℕ
  cap : CapWitness
  deriving Repr

/-- Check one 2B corner `(c, cg, cq) = (cNum/cDen, cgNum/cgDen, cqNum/cqDen)` in pure `Int`! -/
def checkT3_2BCorner (c : T3_2BCert) (cNum cDen cgNum cgDen cqNum cqDen : ℕ) : Bool :=
  let mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
  let uZ : ℤ := (cDen : ℤ) * (cgDen : ℤ) * (cqDen : ℤ)
  let cZ : ℤ := (cNum : ℤ) * (cgDen : ℤ) * (cqDen : ℤ)
  let cgZ : ℤ := (cgNum : ℤ) * (cDen : ℤ) * (cqDen : ℤ)
  let cqZ : ℤ := (cqNum : ℤ) * (cDen : ℤ) * (cgDen : ℤ)
  let linNum : ℤ :=
    -(c.ua : ℤ) * (B6407HybridP64.A : ℤ) * uZ +
    (c.vq : ℤ) * (cqZ * (wY : ℤ)) +
    (c.vg1 : ℤ) * ((cgZ - cqZ) * (wY : ℤ)) +
    (c.vh1 : ℤ) * ((cZ - uZ - cgZ) * (wY : ℤ) + uZ) +
    (c.vu : ℤ) * ((cZ - 2 * uZ - cgZ - cqZ) * (wY : ℤ) + 2 * uZ) +
    (c.vlcq : ℤ) * ((cqZ - 2 * uZ) * (wY : ℤ)) +
    (c.vlcg1 : ℤ) * ((cgZ - cqZ - 4 * uZ) * (wY : ℤ)) +
    (c.vlch1 : ℤ) * ((cZ - 5 * uZ - cgZ) * (wY : ℤ) + uZ) +
    (c.vrq : ℤ) * ((2 * (cZ - uZ - cgZ) + 4 * cqZ - 8 * uZ) * (wY : ℤ) + 2 * uZ) +
    (c.vrf0q : ℤ) * ((2 * (cZ - 11 * uZ) + 11 * cqZ) * (wY : ℤ)) +
    (c.vrf0g1 : ℤ) * ((4 * (cZ - 11 * uZ) + 11 * (cgZ - cqZ)) * (wY : ℤ))
  if c.m == 0 then
    c.unNum * (N : ℤ) * uZ + linNum < 0
  else
    let vN : ℤ := B6407SharpQuotient.vquotNum 2 c.m c.s (cNum : ℤ) (cDen : ℤ)
    let scale : ℤ := 8 * (wY : ℤ) * (cDen : ℤ)
    let objNum : ℤ := (c.unNum * (N : ℤ) * uZ + linNum * mDen) * scale -
      (c.vx : ℤ) * vN * ((cgDen : ℤ) * (cqDen : ℤ))
    let D : ℤ := (N : ℤ) * mDen * scale * uZ
    objNum * (c.δDen : ℤ) < -((c.vx : ℤ) * (c.δNum : ℤ) * D)

def checkT3_2BTri (c : T3_2BCert) (cNum cDen : ℕ) : Bool :=
  let dW := cDen * wY
  let cPlus2 := cNum * wY + 2 * cDen
  decide (11 * dW ≤ cPlus2 ∧ cPlus2 ≤ 12 * dW) &&
  checkT3_2BCorner c cNum cDen 6 1 2 1 &&
  checkT3_2BCorner c cNum cDen (cPlus2 - 5 * dW) dW 2 1 &&
  checkT3_2BCorner c cNum cDen (cPlus2 - 5 * dW) dW (cPlus2 - 9 * dW) dW

def checkT3_2BCert (c : T3_2BCert) : Bool :=
  if c.cLoDen == 0 || c.cHiDen == 0 then false
  else if !decide ((c.cLoNum : ℤ) * (c.cHiDen : ℤ) < (c.cHiNum : ℤ) * (c.cLoDen : ℤ)) then false
  else if c.m == 0 && c.vx != 0 then false
  else if c.m != 0 && (c.s < 2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
  else if decide (c.unNum < 0) then false
  else
    let K0 : ℕ := 14
    let mDenNat : ℕ := if c.m == 0 then 1 else c.m * c.m
    let mDen : ℤ := (mDenNat : ℤ)
    let unNat : ℕ := c.unNum.toNat
    let slopeNum : ℤ := rankDiffNum 2 c.m c.s K0 - rankDiffNum 2 c.m c.s (K0 - 1)
    let sA : Bool := (c.vx : ℤ) * slopeNum ≤
      (2 * (c.vu : ℤ) + 2 * (c.vlch1 : ℤ) + 4 * (c.vrq : ℤ) + 4 * (c.vrf0q : ℤ) + 8 * (c.vrf0g1 : ℤ)) * mDen
    let sB : Bool := (c.vx : ℤ) * slopeNum ≤
      (2 * (c.vlcg1 : ℤ) + 4 * (c.vrf0q : ℤ) + 30 * (c.vrf0g1 : ℤ)) * mDen
    let sC : Bool := (c.vx : ℤ) * slopeNum ≤
      (2 * (c.vlcq : ℤ) + 8 * (c.vrq : ℤ) + 26 * (c.vrf0q : ℤ) + 8 * (c.vrf0g1 : ℤ)) * mDen
    let sD : Bool := (c.vx : ℤ) * slopeNum ≤
      ((c.vlcq : ℤ) + (c.vlch1 : ℤ) + 6 * (c.vrq : ℤ) + 15 * (c.vrf0q : ℤ) + 8 * (c.vrf0g1 : ℤ)) * mDen
    let ptOk : Bool :=
      allNat (K0 + 1) fun k =>
        let rkN : ℕ := rkDiffNat 2 c.m c.s k
        if Nat.ble (c.vx * rkN + c.ua * mDenNat) unNat then true
        else
          allNat (2 * k + 1) fun rr =>
            allNat (rr + 1) fun rq =>
              let h1 : ℕ := c.ua - (c.vq * rq + c.vg1 * (rr - rq) + c.vh1 * (2 * k - 1 - rr))
              let baseSub : ℕ :=
                c.vu * (2 * k - 2 - rr - rq) +
                c.vlcq * (rq - 2) +
                c.vlcg1 * (rr - rq - 4) +
                c.vlch1 * (2 * k - 1 - rr - 4) +
                c.vrq * resOrdExact 4 (2 * k - 1 - rr) 2 rq
              if Nat.ble (c.vx * rkN + h1 * mDenNat) (unNat + baseSub * mDenNat) then true
              else
                let rf0q : ℕ := if k == 14 then 4 * k + 11 * rq - 22 else t3_2BVrf0Sub 2 k rq
                let rf0g1 : ℕ := if k == 14 then 8 * k + 11 * (rr - rq) - 44 else t3_2BVrf0Sub 4 k (rr - rq)
                Nat.ble (c.vx * rkN + h1 * mDenNat)
                  (unNat + (baseSub + c.vrf0q * rf0q + c.vrf0g1 * rf0g1) * mDenNat)
    let epOk : Bool := checkT3_2BTri c c.cLoNum c.cLoDen && checkT3_2BTri c c.cHiNum c.cHiDen
    let capOk : Bool :=
      if c.m == 0 then true
      else checkCapWitness 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 1 1 c.cap
    sA && sB && sC && sD && ptOk && epOk && capOk

/-- Soundness of `checkT3_2BCert` for `(8, 6, 10, 11)` Subcase 2B (`h2 = u(X)*q, g = q*g1, deg_Y q = 2, deg_Y g1 = 4`)! -/
theorem checkT3_2BCert_sound (c : T3_2BCert) (hchk : checkT3_2BCert c = true)
    (cVal cgVal cqVal : ℚ)
    (hlo : (c.cLoNum : ℚ) / (c.cLoDen : ℚ) ≤ cVal)
    (hhi : cVal ≤ (c.cHiNum : ℚ) / (c.cHiDen : ℚ))
    (hcq_lo : (2 : ℚ) ≤ cqVal)
    (hcg_lo : cqVal + 4 ≤ cgVal)
    (hcg_hi1 : cgVal ≤ cVal - 5 + 2 / (wY : ℚ))
    (Az : Finset Idx) (hAz : B6407HybridP64.A ≤ Az.card)
    (k rr rq : Idx → ℕ) (hrr_le : ∀ i, rr i ≤ 2 * k i) (hrq_le : ∀ i, rq i ≤ rr i)
    (hq : (∑ i ∈ Az, (rq i : ℚ)) ≤ cqVal * (wY : ℚ))
    (hg1 : (∑ i ∈ Az, ((rr i - rq i : ℕ) : ℚ)) ≤ (cgVal - cqVal) * (wY : ℚ))
    (hh1 : (∑ i ∈ Az, ((2 * k i - 1 - rr i : ℕ) : ℚ)) ≤ (cVal - 1 - cgVal) * (wY : ℚ) + 1)
    (hu : (∑ i : Idx, ((2 * k i - 2 - rr i - rq i : ℕ) : ℚ)) ≤ (cVal - 2 - cgVal - cqVal) * (wY : ℚ) + 2)
    (hlcq : (∑ i : Idx, ((rq i - 2 : ℕ) : ℚ)) ≤ (cqVal - 2) * (wY : ℚ))
    (hlcg1 : (∑ i : Idx, ((rr i - rq i - 4 : ℕ) : ℚ)) ≤ (cgVal - cqVal - 4) * (wY : ℚ))
    (hlch1 : (∑ i : Idx, ((2 * k i - 1 - rr i - 4 : ℕ) : ℚ)) ≤ (cVal - 5 - cgVal) * (wY : ℚ) + 1)
    (hrq_res : (∑ i : Idx, (resOrdExact 4 (2 * k i - 1 - rr i) 2 (rq i) : ℚ)) ≤
      (2 * (cVal - 1 - cgVal) + 4 * cqVal - 8) * (wY : ℚ) + 2)
    (hrf0q : (∑ i : Idx, (t3_2BVrf0Sub 2 (k i) (rq i) : ℚ)) ≤ (2 * (cVal - 11) + 11 * cqVal) * (wY : ℚ))
    (hrf0g1 : (∑ i : Idx, (t3_2BVrf0Sub 4 (k i) (rr i - rq i) : ℚ)) ≤
      (4 * (cVal - 11) + 11 * (cgVal - cqVal)) * (wY : ℚ)) :
    (c.m = 0 → False) ∧
    (0 < c.m →
      (c.δNum : ℚ) / (c.δDen : ℚ) <
        B6407SharpQuotient.vquotLbQ 2 c.m c.s cVal - (∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ) ∧
      checkCapWitness 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 1 1 c.cap = true) := by
  unfold checkT3_2BCert at hchk; dsimp only at hchk
  by_cases h1 : (c.cLoDen == 0 || c.cHiDen == 0) = true
  · rw [if_pos h1] at hchk; cases hchk
  rw [if_neg h1] at hchk
  by_cases h2 : (!decide ((c.cLoNum : ℤ) * (c.cHiDen : ℤ) < (c.cHiNum : ℤ) * (c.cLoDen : ℤ))) = true
  · rw [if_pos h2] at hchk; cases hchk
  rw [if_neg h2] at hchk
  by_cases h3 : (c.m == 0 && c.vx != 0) = true
  · rw [if_pos h3] at hchk; cases hchk
  rw [if_neg h3] at hchk
  by_cases h4 : (c.m != 0 && (c.s < 2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0)) = true
  · rw [if_pos h4] at hchk; cases hchk
  rw [if_neg h4] at hchk
  by_cases h5 : decide (c.unNum < 0) = true
  · rw [if_pos h5] at hchk; cases hchk
  rw [if_neg h5] at hchk
  have hun_nn : 0 ≤ c.unNum := by
    by_contra hlt; push Not at hlt; exact h5 (decide_eq_true hlt)
  have hun_toNat : (c.unNum.toNat : ℤ) = c.unNum := Int.toNat_of_nonneg hun_nn
  have hcLoD : 0 < c.cLoDen := by by_contra h; simp [show c.cLoDen = 0 by omega] at h1
  have hcHiD : 0 < c.cHiDen := by by_contra h; simp [show c.cHiDen = 0 by omega] at h1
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
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hsA, hsB⟩, hsC⟩, hsD⟩, hpt⟩, ⟨hepLo, hepHi⟩⟩, hcap⟩
  have hrk_eq : ∀ k0 : ℕ, (c.vx : ℚ) * ((rankDiffNum 2 c.m c.s k0 : ℚ) / (mDen : ℚ)) =
      (c.vx : ℚ) * rankDiffQ 2 c.m c.s k0 := by
    intro k0
    by_cases hm0 : c.m = 0
    · have hvx0 : c.vx = 0 := by by_contra hne; simp [hm0, hne] at h3
      simp [hvx0]
    · have hmpos : 0 < c.m := Nat.pos_of_ne_zero hm0
      have hmne : (c.m == 0) = false := beq_false_of_ne hm0
      have hmDen_eq : (mDen : ℚ) = (c.m : ℚ) * (c.m : ℚ) := by rw [hmDen_eq_orig]; simp [hmne]
      rw [hmDen_eq, rankDiffNum_div_eq 2 c.m c.s k0 hmpos]
  have hpt_le : ∀ (k0 : ℕ), k0 ≤ 14 → ∀ (rr0 : ℕ), rr0 ≤ 2 * k0 → ∀ (rq0 : ℕ), rq0 ≤ rr0 →
      (c.vx : ℚ) * rankDiffQ 2 c.m c.s k0 +
      max (0 : ℚ) ((c.ua : ℚ) - (c.vq : ℚ) * (rq0 : ℚ) - (c.vg1 : ℚ) * ((rr0 - rq0 : ℕ) : ℚ) -
        (c.vh1 : ℚ) * ((2 * k0 - 1 - rr0 : ℕ) : ℚ)) ≤
      (c.unNum : ℚ) / (mDen : ℚ) +
      (c.vu : ℚ) * ((2 * k0 - 2 - rr0 - rq0 : ℕ) : ℚ) +
      (c.vlcq : ℚ) * ((rq0 - 2 : ℕ) : ℚ) +
      (c.vlcg1 : ℚ) * ((rr0 - rq0 - 4 : ℕ) : ℚ) +
      (c.vlch1 : ℚ) * ((2 * k0 - 1 - rr0 - 4 : ℕ) : ℚ) +
      (c.vrq : ℚ) * (resOrdExact 4 (2 * k0 - 1 - rr0) 2 rq0 : ℚ) +
      (c.vrf0q : ℚ) * (t3_2BVrf0Sub 2 k0 rq0 : ℚ) +
      (c.vrf0g1 : ℚ) * (t3_2BVrf0Sub 4 k0 (rr0 - rq0) : ℚ) := by
    intro k0 hk0 rr0 hrr0 rq0 hrq0
    set rkN : ℕ := rkDiffNat 2 c.m c.s k0
    set h1 : ℕ := c.ua - (c.vq * rq0 + c.vg1 * (rr0 - rq0) + c.vh1 * (2 * k0 - 1 - rr0))
    set baseSub : ℕ :=
      c.vu * (2 * k0 - 2 - rr0 - rq0) +
      c.vlcq * (rq0 - 2) +
      c.vlcg1 * (rr0 - rq0 - 4) +
      c.vlch1 * (2 * k0 - 1 - rr0 - 4) +
      c.vrq * resOrdExact 4 (2 * k0 - 1 - rr0) 2 rq0
    set subTot : ℕ :=
      baseSub + c.vrf0q * t3_2BVrf0Sub 2 k0 rq0 + c.vrf0g1 * t3_2BVrf0Sub 4 k0 (rr0 - rq0)
    have hNat : c.vx * rkN + h1 * mDenNat ≤ c.unNum.toNat + subTot * mDenNat := by
      have hk_ok := (allNat_eq_true_iff _ _).mp hpt k0 (by omega)
      by_cases hU : Nat.ble (c.vx * rkN + c.ua * mDenNat) c.unNum.toNat = true
      · have hleU := Nat.ble_eq.mp hU
        have hh1_le : h1 ≤ c.ua := Nat.sub_le _ _
        have hm := Nat.mul_le_mul_right mDenNat hh1_le
        omega
      · rw [if_neg hU] at hk_ok
        have hrr_ok := (allNat_eq_true_iff _ _).mp hk_ok rr0 (by omega)
        have hrq_ok := (allNat_eq_true_iff _ _).mp hrr_ok rq0 (by omega)
        by_cases hB : Nat.ble (c.vx * rkN + h1 * mDenNat) (c.unNum.toNat + baseSub * mDenNat) = true
        · have hleB := Nat.ble_eq.mp hB
          have hsub_le : baseSub ≤ subTot := by dsimp only [subTot]; omega
          have hm := Nat.mul_le_mul_right mDenNat hsub_le
          omega
        · rw [if_neg hB] at hrq_ok
          have hq_eq : (if k0 == 14 then 4 * k0 + 11 * rq0 - 22 else t3_2BVrf0Sub 2 k0 rq0) =
              t3_2BVrf0Sub 2 k0 rq0 := by
            by_cases hk14 : k0 = 14
            · subst hk14; simp only [beq_self_eq_true, ↓reduceIte]
              simpa using (t3_2BVrf0Sub_eq_large 2 14 rq0 (Or.inl rfl) le_rfl).symm
            · simp [beq_false_of_ne hk14]
          have hg1_eq : (if k0 == 14 then 8 * k0 + 11 * (rr0 - rq0) - 44 else t3_2BVrf0Sub 4 k0 (rr0 - rq0)) =
              t3_2BVrf0Sub 4 k0 (rr0 - rq0) := by
            by_cases hk14 : k0 = 14
            · subst hk14; simp only [beq_self_eq_true, ↓reduceIte]
              simpa using (t3_2BVrf0Sub_eq_large 4 14 (rr0 - rq0) (Or.inr rfl) le_rfl).symm
            · simp [beq_false_of_ne hk14]
          rw [hq_eq, hg1_eq] at hrq_ok
          exact Nat.ble_eq.mp hrq_ok
    have hZ : ((c.vx : ℤ) * rankDiffNum 2 c.m c.s k0 +
        (max (0 : ℤ) ((c.ua : ℤ) - (c.vq : ℤ) * (rq0 : ℤ) -
            (c.vg1 : ℤ) * ((rr0 - rq0 : ℕ) : ℤ) - (c.vh1 : ℤ) * ((2 * k0 - 1 - rr0 : ℕ) : ℤ)) -
          (c.vu : ℤ) * ((2 * k0 - 2 - rr0 - rq0 : ℕ) : ℤ) -
          (c.vlcq : ℤ) * ((rq0 - 2 : ℕ) : ℤ) -
          (c.vlcg1 : ℤ) * ((rr0 - rq0 - 4 : ℕ) : ℤ) -
          (c.vlch1 : ℤ) * ((2 * k0 - 1 - rr0 - 4 : ℕ) : ℤ) -
          (c.vrq : ℤ) * (resOrdExact 4 (2 * k0 - 1 - rr0) 2 rq0 : ℤ) -
          (c.vrf0q : ℤ) * (t3_2BVrf0Sub 2 k0 rq0 : ℤ) -
          (c.vrf0g1 : ℤ) * (t3_2BVrf0Sub 4 k0 (rr0 - rq0) : ℤ)) * mDen : ℚ) ≤ (c.unNum : ℚ) := by
      have hNatZ : (c.vx : ℤ) * (rkN : ℤ) + (h1 : ℤ) * mDen ≤ c.unNum + (subTot : ℤ) * mDen := by
        have h' : ((c.vx * rkN + h1 * mDenNat : ℕ) : ℤ) ≤ ((c.unNum.toNat + subTot * mDenNat : ℕ) : ℤ) := by
          exact_mod_cast hNat
        push_cast at h'
        rwa [hun_toNat] at h'
      have hrkZ : (rkN : ℤ) = rankDiffNum 2 c.m c.s k0 := rkDiffNat_cast 2 c.m c.s k0
      have hh1Z : (h1 : ℤ) = max (0 : ℤ) ((c.ua : ℤ) - (c.vq : ℤ) * (rq0 : ℤ) -
          (c.vg1 : ℤ) * ((rr0 - rq0 : ℕ) : ℤ) - (c.vh1 : ℤ) * ((2 * k0 - 1 - rr0 : ℕ) : ℤ)) := by
        dsimp only [h1]; rw [nat_sub_cast_eq_max_zero]; congr 1; push_cast; ring
      have hsubZ : (subTot : ℤ) =
          (c.vu : ℤ) * ((2 * k0 - 2 - rr0 - rq0 : ℕ) : ℤ) +
          (c.vlcq : ℤ) * ((rq0 - 2 : ℕ) : ℤ) +
          (c.vlcg1 : ℤ) * ((rr0 - rq0 - 4 : ℕ) : ℤ) +
          (c.vlch1 : ℤ) * ((2 * k0 - 1 - rr0 - 4 : ℕ) : ℤ) +
          (c.vrq : ℤ) * (resOrdExact 4 (2 * k0 - 1 - rr0) 2 rq0 : ℤ) +
          (c.vrf0q : ℤ) * (t3_2BVrf0Sub 2 k0 rq0 : ℤ) +
          (c.vrf0g1 : ℤ) * (t3_2BVrf0Sub 4 k0 (rr0 - rq0) : ℤ) := by
        simp only [subTot, baseSub, Nat.cast_add, Nat.cast_mul]
      have hb' : (c.vx : ℤ) * rankDiffNum 2 c.m c.s k0 +
          (max (0 : ℤ) ((c.ua : ℤ) - (c.vq : ℤ) * (rq0 : ℤ) -
              (c.vg1 : ℤ) * ((rr0 - rq0 : ℕ) : ℤ) - (c.vh1 : ℤ) * ((2 * k0 - 1 - rr0 : ℕ) : ℤ)) -
            (c.vu : ℤ) * ((2 * k0 - 2 - rr0 - rq0 : ℕ) : ℤ) -
            (c.vlcq : ℤ) * ((rq0 - 2 : ℕ) : ℤ) -
            (c.vlcg1 : ℤ) * ((rr0 - rq0 - 4 : ℕ) : ℤ) -
            (c.vlch1 : ℤ) * ((2 * k0 - 1 - rr0 - 4 : ℕ) : ℤ) -
            (c.vrq : ℤ) * (resOrdExact 4 (2 * k0 - 1 - rr0) 2 rq0 : ℤ) -
            (c.vrf0q : ℤ) * (t3_2BVrf0Sub 2 k0 rq0 : ℤ) -
            (c.vrf0g1 : ℤ) * (t3_2BVrf0Sub 4 k0 (rr0 - rq0) : ℤ)) * mDen ≤ c.unNum := by
        rw [hrkZ, hh1Z, hsubZ] at hNatZ
        linarith
      exact_mod_cast hb'
    push_cast [Int.cast_max] at hZ
    rw [← hrk_eq k0]
    have hdiv := div_le_div_of_nonneg_right hZ hmDenQ.le
    rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
    linarith
  have hsl_mk : ∀ (rhs : ℤ), (c.vx : ℤ) * (rankDiffNum 2 c.m c.s 14 - rankDiffNum 2 c.m c.s 13) ≤ rhs * mDen →
      (c.vx : ℚ) * (rankDiffQ 2 c.m c.s 14 - rankDiffQ 2 c.m c.s 13) ≤ (rhs : ℚ) := by
    intro rhs hZ
    have hQ : (c.vx : ℚ) * ((rankDiffNum 2 c.m c.s 14 : ℚ) - (rankDiffNum 2 c.m c.s 13 : ℚ)) ≤ (rhs : ℚ) * (mDen : ℚ) := by
      exact_mod_cast hZ
    have hdiv := div_le_div_of_nonneg_right hQ hmDenQ.le
    rw [mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
    have h3 : (c.vx : ℚ) * ((rankDiffNum 2 c.m c.s 14 : ℚ) - (rankDiffNum 2 c.m c.s 13 : ℚ)) / (mDen : ℚ) =
        (c.vx : ℚ) * (rankDiffQ 2 c.m c.s 14 - rankDiffQ 2 c.m c.s 13) := by
      rw [mul_sub, sub_div, mul_div_assoc, mul_div_assoc, hrk_eq 14, hrk_eq 13, ← mul_sub]
    linarith
  have hslA : (c.vx : ℚ) * (rankDiffQ 2 c.m c.s 14 - rankDiffQ 2 c.m c.s 13) ≤
      2 * (c.vu : ℚ) + 2 * (c.vlch1 : ℚ) + 4 * (c.vrq : ℚ) + 4 * (c.vrf0q : ℚ) + 8 * (c.vrf0g1 : ℚ) := by
    simpa using hsl_mk _ (decide_eq_true_eq.mp hsA)
  have hslB : (c.vx : ℚ) * (rankDiffQ 2 c.m c.s 14 - rankDiffQ 2 c.m c.s 13) ≤
      2 * (c.vlcg1 : ℚ) + 4 * (c.vrf0q : ℚ) + 30 * (c.vrf0g1 : ℚ) := by
    simpa using hsl_mk _ (decide_eq_true_eq.mp hsB)
  have hslC : (c.vx : ℚ) * (rankDiffQ 2 c.m c.s 14 - rankDiffQ 2 c.m c.s 13) ≤
      2 * (c.vlcq : ℚ) + 8 * (c.vrq : ℚ) + 26 * (c.vrf0q : ℚ) + 8 * (c.vrf0g1 : ℚ) := by
    simpa using hsl_mk _ (decide_eq_true_eq.mp hsC)
  have hslD : (c.vx : ℚ) * (rankDiffQ 2 c.m c.s 14 - rankDiffQ 2 c.m c.s 13) ≤
      (c.vlcq : ℚ) + (c.vlch1 : ℚ) + 6 * (c.vrq : ℚ) + 15 * (c.vrf0q : ℚ) + 8 * (c.vrf0g1 : ℚ) := by
    simpa using hsl_mk _ (decide_eq_true_eq.mp hsD)
  -- Exact 4-ray decomposition for ALL unbounded k0 ≥ 14!
  have hpt_all : ∀ (k0 rr0 rq0 : ℕ) (hrr0 : rr0 ≤ 2 * k0) (hrq0 : rq0 ≤ rr0) (α : ℚ), (α = 0 ∨ α = 1) →
      (c.vx : ℚ) * rankDiffQ 2 c.m c.s k0 + (c.ua : ℚ) * α ≤
      (c.unNum : ℚ) / (mDen : ℚ) +
      (c.vq : ℚ) * (α * (rq0 : ℚ)) + (c.vg1 : ℚ) * (α * ((rr0 - rq0 : ℕ) : ℚ)) + (c.vh1 : ℚ) * (α * ((2 * k0 - 1 - rr0 : ℕ) : ℚ)) +
      (c.vu : ℚ) * ((2 * k0 - 2 - rr0 - rq0 : ℕ) : ℚ) +
      (c.vlcq : ℚ) * ((rq0 - 2 : ℕ) : ℚ) +
      (c.vlcg1 : ℚ) * ((rr0 - rq0 - 4 : ℕ) : ℚ) +
      (c.vlch1 : ℚ) * ((2 * k0 - 1 - rr0 - 4 : ℕ) : ℚ) +
      (c.vrq : ℚ) * (resOrdExact 4 (2 * k0 - 1 - rr0) 2 rq0 : ℚ) +
      (c.vrf0q : ℚ) * (t3_2BVrf0Sub 2 k0 rq0 : ℚ) +
      (c.vrf0g1 : ℚ) * (t3_2BVrf0Sub 4 k0 (rr0 - rq0) : ℚ) := by
    intro k0 rr0 rq0 hrr0 hrq0 α hα
    have hα_max : (c.ua : ℚ) * α - (c.vq : ℚ) * (α * (rq0 : ℚ)) - (c.vg1 : ℚ) * (α * ((rr0 - rq0 : ℕ) : ℚ)) -
        (c.vh1 : ℚ) * (α * ((2 * k0 - 1 - rr0 : ℕ) : ℚ)) ≤
        max (0 : ℚ) ((c.ua : ℚ) - (c.vq : ℚ) * (rq0 : ℚ) - (c.vg1 : ℚ) * ((rr0 - rq0 : ℕ) : ℚ) -
          (c.vh1 : ℚ) * ((2 * k0 - 1 - rr0 : ℕ) : ℚ)) := by
      rcases hα with rfl | rfl
      · simp only [mul_zero, zero_mul, sub_zero, le_max_left]
      · simp only [mul_one, one_mul, le_max_right]
    by_cases hk0 : k0 ≤ 14
    · linarith [hpt_le k0 hk0 rr0 hrr0 rq0 hrq0]
    · have hgt : 14 ≤ k0 := by omega
      set a : ℕ := 2 * k0 - rr0
      set b : ℕ := rr0 - rq0
      set d : ℕ := rq0
      have habd : a + b + d = 2 * k0 := by omega
      set Δ : ℕ := 2 * k0 - 28
      -- Step 1: reduce b down to at most 4
      set q1 : ℕ := min (b - 4) Δ
      set b0 : ℕ := b - q1
      set Δ1 : ℕ := Δ - q1
      -- Step 2: decompose Δ1 into (p, q2, r) with a = a0 + p + r, d = d0 + q2 + r, p + q2 + 2*r = Δ1
      have hdecomp : ∃ (a0 d0 p q2 r : ℕ),
          a0 + b0 + d0 = 28 ∧
          a = a0 + p + r ∧ d = d0 + q2 + r ∧
          p + q1 + q2 + 2 * r = 2 * (k0 - 14) ∧
          (0 < p + r → 5 ≤ a0) ∧
          (0 < q2 + r → 2 ≤ d0) ∧
          (a0 - 2 - d0) + p ≤ a - 2 - d := by
        have hsum_b0 : a + b0 + d = 28 + Δ1 := by dsimp [b0, Δ1, q1, Δ] at *; omega
        by_cases hΔ1 : Δ1 = 0
        · refine ⟨a, d, 0, 0, 0, by omega, by omega, by omega, by dsimp [Δ1, Δ] at hΔ1 ⊢; omega, by omega, by omega, by omega⟩
        · have hb0_le : b0 ≤ 4 := by dsimp [b0, q1, Δ1] at hΔ1 ⊢; omega
          have hstep_base : q1 + Δ1 = 2 * (k0 - 14) := by dsimp [q1, Δ1, Δ]; omega
          by_cases hA : d + 2 + Δ1 ≤ a
          · refine ⟨a - Δ1, d, Δ1, 0, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
          · by_cases hC : a + Δ1 ≤ d + 2
            · refine ⟨a, d - Δ1, 0, Δ1, 0, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
            · by_cases hpar : b0 % 2 = 0
              · by_cases hge2 : d + 2 ≤ a
                · set p := a - d - 2
                  have heven : (Δ1 - p) % 2 = 0 := by omega
                  set r := (Δ1 - p) / 2
                  refine ⟨a - p - r, d - r, p, 0, r, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                · set q2 := d + 2 - a
                  have heven : (Δ1 - q2) % 2 = 0 := by omega
                  set r := (Δ1 - q2) / 2
                  refine ⟨a - r, d - q2 - r, 0, q2, r, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
              · by_cases hge3 : d + 3 ≤ a
                · set p := a - d - 3
                  have heven : (Δ1 - p) % 2 = 0 := by omega
                  set r := (Δ1 - p) / 2
                  refine ⟨a - p - r, d - r, p, 0, r, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                · set q2 := d + 1 - a
                  have heven : (Δ1 - q2) % 2 = 0 := by omega
                  set r := (Δ1 - q2) / 2
                  refine ⟨a - r, d - q2 - r, 0, q2, r, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      obtain ⟨a0, d0, p, q2, r, hsum0, ha_eq, hd_eq, hstep_eq, ha_h, hd_h, hvu_h⟩ := hdecomp
      set rrB : ℕ := b0 + d0
      have hrrB_le : rrB ≤ 28 := by omega
      have hd0_le : d0 ≤ rrB := by omega
      have hbase := hpt_le 14 le_rfl rrB hrrB_le d0 hd0_le
      have ha0_eq : 28 - rrB = a0 := by omega
      have hb0_eq : rrB - d0 = b0 := by omega
      have hmax_mono : max (0 : ℚ) ((c.ua : ℚ) - (c.vq : ℚ) * (rq0 : ℚ) - (c.vg1 : ℚ) * ((rr0 - rq0 : ℕ) : ℚ) -
            (c.vh1 : ℚ) * ((2 * k0 - 1 - rr0 : ℕ) : ℚ)) ≤
          max (0 : ℚ) ((c.ua : ℚ) - (c.vq : ℚ) * (d0 : ℚ) - (c.vg1 : ℚ) * ((rrB - d0 : ℕ) : ℚ) -
            (c.vh1 : ℚ) * ((2 * 14 - 1 - rrB : ℕ) : ℚ)) := by
        apply max_le (le_max_left _ _)
        refine le_trans ?_ (le_max_right _ _)
        have h1 : (d0 : ℚ) ≤ (rq0 : ℚ) := by exact_mod_cast (by omega : d0 ≤ rq0)
        have h2 : ((rrB - d0 : ℕ) : ℚ) ≤ ((rr0 - rq0 : ℕ) : ℚ) := by exact_mod_cast (by omega : rrB - d0 ≤ rr0 - rq0)
        have h3 : ((2 * 14 - 1 - rrB : ℕ) : ℚ) ≤ ((2 * k0 - 1 - rr0 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * 14 - 1 - rrB ≤ 2 * k0 - 1 - rr0)
        have hm1 := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ (c.vq : ℚ) by positivity)
        have hm2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ (c.vg1 : ℚ) by positivity)
        have hm3 := mul_le_mul_of_nonneg_left h3 (show (0 : ℚ) ≤ (c.vh1 : ℚ) by positivity)
        linarith only [hm1, hm2, hm3]
      have htail_rk := rankDiffQ_le_linear_tail 2 c.m c.s 14 k0 (by omega) hgt
      have hstep_split : ((k0 - 14 : ℕ) : ℚ) = (p : ℚ) / 2 + (q1 : ℚ) / 2 + (q2 : ℚ) / 2 + (r : ℚ) := by
        have : (p : ℚ) + (q1 : ℚ) + (q2 : ℚ) + 2 * (r : ℚ) = 2 * ((k0 - 14 : ℕ) : ℚ) := by exact_mod_cast hstep_eq
        linarith
      -- Check growth of every term!
      have hvu_g : ((2 * 14 - 2 - rrB - d0 : ℕ) : ℚ) + (p : ℚ) ≤ ((2 * k0 - 2 - rr0 - rq0 : ℕ) : ℚ) := by
        have hvu_eq1 : 2 * 14 - 2 - rrB - d0 = a0 - 2 - d0 := by clear * - ha0_eq hrrB_le; omega
        have hvu_eq2 : 2 * k0 - 2 - rr0 - rq0 = a - 2 - d := by clear * - hrr0; dsimp [a, d]; omega
        rw [hvu_eq1, hvu_eq2]; exact_mod_cast hvu_h
      have hlcq_g : ((d0 - 2 : ℕ) : ℚ) + (q2 : ℚ) + (r : ℚ) ≤ ((rq0 - 2 : ℕ) : ℚ) := by
        have hd_d : d0 + q2 + r = rq0 := by clear * - hd_eq; dsimp [d] at hd_eq; omega
        by_cases h0 : q2 + r = 0
        · have : q2 = 0 ∧ r = 0 := by omega
          rw [this.1, this.2, Nat.cast_zero, add_zero, add_zero]
          exact_mod_cast (by clear * - hd_d; omega : d0 - 2 ≤ rq0 - 2)
        · have hd2 := hd_h (Nat.pos_of_ne_zero h0)
          exact_mod_cast (by clear * - hd_d hd2; omega : (d0 - 2) + q2 + r ≤ rq0 - 2)
      have hlcg1_g : ((rrB - d0 - 4 : ℕ) : ℚ) + (q1 : ℚ) ≤ ((rr0 - rq0 - 4 : ℕ) : ℚ) := by
        have hb_d : rrB - d0 + q1 = rr0 - rq0 := by
          clear * - hb0_eq hrr0 hrq0 hgt; dsimp [b0, b, q1, Δ] at hb0_eq ⊢; omega
        by_cases h0 : q1 = 0
        · rw [h0, Nat.cast_zero, add_zero]
          exact_mod_cast (by clear * - hb_d; omega : rrB - d0 - 4 ≤ rr0 - rq0 - 4)
        · have hb4 : 4 ≤ rrB - d0 := by
            clear * - hb0_eq h0; dsimp [b0, q1] at hb0_eq h0 ⊢; omega
          exact_mod_cast (by clear * - hb_d hb4; omega : (rrB - d0 - 4) + q1 ≤ rr0 - rq0 - 4)
      have hlch1_g : ((2 * 14 - 1 - rrB - 4 : ℕ) : ℚ) + (p : ℚ) + (r : ℚ) ≤ ((2 * k0 - 1 - rr0 - 4 : ℕ) : ℚ) := by
        have ha_d : a0 + p + r = 2 * k0 - rr0 := by
          clear * - ha_eq hrr0 hgt; dsimp [a] at ha_eq; omega
        have heq1 : 2 * 14 - 1 - rrB = a0 - 1 := by clear * - ha0_eq hrrB_le; omega
        have heq2 : 2 * k0 - 1 - rr0 = 2 * k0 - rr0 - 1 := by omega
        by_cases h0 : p + r = 0
        · have : p = 0 ∧ r = 0 := by omega
          rw [this.1, this.2, Nat.cast_zero, add_zero, add_zero]
          exact_mod_cast (by clear * - ha_d heq1 heq2; omega : 2 * 14 - 1 - rrB - 4 ≤ 2 * k0 - 1 - rr0 - 4)
        · have ha5 := ha_h (Nat.pos_of_ne_zero h0)
          exact_mod_cast (by clear * - ha_d heq1 heq2 ha5; omega : (2 * 14 - 1 - rrB - 4) + p + r ≤ 2 * k0 - 1 - rr0 - 4)
      have hrq_g : (resOrdExact 4 (2 * 14 - 1 - rrB) 2 d0 : ℚ) + 2 * (p : ℚ) + 4 * (q2 : ℚ) + 6 * (r : ℚ) ≤
          (resOrdExact 4 (2 * k0 - 1 - rr0) 2 rq0 : ℚ) := by
        have h1 : 2 * 14 - 1 - rrB = a0 - 1 := by omega
        have h2 : 2 * k0 - 1 - rr0 = a0 + p + r - 1 := by omega
        have h3 : rq0 = d0 + q2 + r := by omega
        rw [h1, h2, h3]
        exact_mod_cast resOrdExact_4_2_grow a0 d0 p q2 r ha_h hd_h
      have hrf0q_g : (t3_2BVrf0Sub 2 14 d0 : ℚ) + 2 * (p : ℚ) + 2 * (q1 : ℚ) + 13 * (q2 : ℚ) + 15 * (r : ℚ) ≤
          (t3_2BVrf0Sub 2 k0 rq0 : ℚ) := by
        rw [t3_2BVrf0Sub_eq_large 2 14 d0 (Or.inl rfl) le_rfl, t3_2BVrf0Sub_eq_large 2 k0 rq0 (Or.inl rfl) hgt]
        have hnat : (2 * 2 * 14 + 11 * d0 - 11 * 2) + 2 * p + 2 * q1 + 13 * q2 + 15 * r ≤
            2 * 2 * k0 + 11 * rq0 - 11 * 2 := by
          clear * - hgt hstep_eq hd_eq
          dsimp [d] at hd_eq; omega
        exact_mod_cast hnat
      have hrf0g1_g : (t3_2BVrf0Sub 4 14 (rrB - d0) : ℚ) + 4 * (p : ℚ) + 15 * (q1 : ℚ) + 4 * (q2 : ℚ) + 8 * (r : ℚ) ≤
          (t3_2BVrf0Sub 4 k0 (rr0 - rq0) : ℚ) := by
        rw [t3_2BVrf0Sub_eq_large 4 14 (rrB - d0) (Or.inr rfl) le_rfl,
          t3_2BVrf0Sub_eq_large 4 k0 (rr0 - rq0) (Or.inr rfl) hgt]
        have hnat : (2 * 4 * 14 + 11 * (rrB - d0) - 11 * 4) + 4 * p + 15 * q1 + 4 * q2 + 8 * r ≤
            2 * 4 * k0 + 11 * (rr0 - rq0) - 11 * 4 := by
          have hb_eq : rr0 - rq0 = (rrB - d0) + q1 := by
            clear * - hb0_eq hrr0 hrq0 hgt
            dsimp [b0, b, q1, Δ] at hb0_eq ⊢; omega
          clear * - hgt hstep_eq hb_eq; omega
        exact_mod_cast hnat
      have hrk_mul := mul_le_mul_of_nonneg_left htail_rk (show (0 : ℚ) ≤ (c.vx : ℚ) by positivity)
      have hA := mul_le_mul_of_nonneg_right hslA (show (0 : ℚ) ≤ (p : ℚ) / 2 by positivity)
      have hB := mul_le_mul_of_nonneg_right hslB (show (0 : ℚ) ≤ (q1 : ℚ) / 2 by positivity)
      have hC := mul_le_mul_of_nonneg_right hslC (show (0 : ℚ) ≤ (q2 : ℚ) / 2 by positivity)
      have hD := mul_le_mul_of_nonneg_right hslD (show (0 : ℚ) ≤ (r : ℚ) by positivity)
      have hcomb_sl : (c.vx : ℚ) * (rankDiffQ 2 c.m c.s 14 - rankDiffQ 2 c.m c.s 13) * ((k0 - 14 : ℕ) : ℚ) ≤
          (c.vu : ℚ) * (p : ℚ) + (c.vlcq : ℚ) * ((q2 : ℚ) + (r : ℚ)) + (c.vlcg1 : ℚ) * (q1 : ℚ) +
          (c.vlch1 : ℚ) * ((p : ℚ) + (r : ℚ)) +
          (c.vrq : ℚ) * (2 * (p : ℚ) + 4 * (q2 : ℚ) + 6 * (r : ℚ)) +
          (c.vrf0q : ℚ) * (2 * (p : ℚ) + 2 * (q1 : ℚ) + 13 * (q2 : ℚ) + 15 * (r : ℚ)) +
          (c.vrf0g1 : ℚ) * (4 * (p : ℚ) + 15 * (q1 : ℚ) + 4 * (q2 : ℚ) + 8 * (r : ℚ)) := by
        rw [hstep_split]; linarith only [hA, hB, hC, hD]
      have hm1 := mul_le_mul_of_nonneg_left hvu_g (show (0 : ℚ) ≤ (c.vu : ℚ) by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hlcq_g (show (0 : ℚ) ≤ (c.vlcq : ℚ) by positivity)
      have hm3 := mul_le_mul_of_nonneg_left hlcg1_g (show (0 : ℚ) ≤ (c.vlcg1 : ℚ) by positivity)
      have hm4 := mul_le_mul_of_nonneg_left hlch1_g (show (0 : ℚ) ≤ (c.vlch1 : ℚ) by positivity)
      have hm5 := mul_le_mul_of_nonneg_left hrq_g (show (0 : ℚ) ≤ (c.vrq : ℚ) by positivity)
      have hm6 := mul_le_mul_of_nonneg_left hrf0q_g (show (0 : ℚ) ≤ (c.vrf0q : ℚ) by positivity)
      have hm7 := mul_le_mul_of_nonneg_left hrf0g1_g (show (0 : ℚ) ≤ (c.vrf0g1 : ℚ) by positivity)
      linarith only [hα_max, hbase, hmax_mono, hrk_mul, hcomb_sl, hm1, hm2, hm3, hm4, hm5, hm6, hm7]
  -- Step 2: Sum over i : Idx and divide by N!
  let L (x y z : ℚ) : ℚ :=
    (c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((B6407HybridP64.A : ℚ) / (N : ℚ)) +
    (c.vq : ℚ) * (z * (wY : ℚ) / (N : ℚ)) +
    (c.vg1 : ℚ) * ((y - z) * (wY : ℚ) / (N : ℚ)) +
    (c.vh1 : ℚ) * (((x - 1 - y) * (wY : ℚ) + 1) / (N : ℚ)) +
    (c.vu : ℚ) * (((x - 2 - y - z) * (wY : ℚ) + 2) / (N : ℚ)) +
    (c.vlcq : ℚ) * ((z - 2) * (wY : ℚ) / (N : ℚ)) +
    (c.vlcg1 : ℚ) * ((y - z - 4) * (wY : ℚ) / (N : ℚ)) +
    (c.vlch1 : ℚ) * (((x - 5 - y) * (wY : ℚ) + 1) / (N : ℚ)) +
    (c.vrq : ℚ) * (((2 * (x - 1 - y) + 4 * z - 8) * (wY : ℚ) + 2) / (N : ℚ)) +
    (c.vrf0q : ℚ) * ((2 * (x - 11) + 11 * z) * (wY : ℚ) / (N : ℚ)) +
    (c.vrf0g1 : ℚ) * ((4 * (x - 11) + 11 * (y - z)) * (wY : ℚ) / (N : ℚ))
  have hsum_all : (c.vx : ℚ) * ((∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ)) ≤ L cVal cgVal cqVal := by
    have hpt_i : ∀ i : Idx,
        (c.vx : ℚ) * rankDiffQ 2 c.m c.s (k i) + (c.ua : ℚ) * (if i ∈ Az then (1 : ℚ) else 0) ≤
        (c.unNum : ℚ) / (mDen : ℚ) +
        (c.vq : ℚ) * ((if i ∈ Az then (1 : ℚ) else 0) * (rq i : ℚ)) +
        (c.vg1 : ℚ) * ((if i ∈ Az then (1 : ℚ) else 0) * ((rr i - rq i : ℕ) : ℚ)) +
        (c.vh1 : ℚ) * ((if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 1 - rr i : ℕ) : ℚ)) +
        (c.vu : ℚ) * ((2 * k i - 2 - rr i - rq i : ℕ) : ℚ) +
        (c.vlcq : ℚ) * ((rq i - 2 : ℕ) : ℚ) +
        (c.vlcg1 : ℚ) * ((rr i - rq i - 4 : ℕ) : ℚ) +
        (c.vlch1 : ℚ) * ((2 * k i - 1 - rr i - 4 : ℕ) : ℚ) +
        (c.vrq : ℚ) * (resOrdExact 4 (2 * k i - 1 - rr i) 2 (rq i) : ℚ) +
        (c.vrf0q : ℚ) * (t3_2BVrf0Sub 2 (k i) (rq i) : ℚ) +
        (c.vrf0g1 : ℚ) * (t3_2BVrf0Sub 4 (k i) (rr i - rq i) : ℚ) :=
      fun i => hpt_all (k i) (rr i) (rq i) (hrr_le i) (hrq_le i)
        (if i ∈ Az then 1 else 0) (by split_ifs <;> simp)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt_i i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcardIdx] at hsum
    have hAz_sum : (∑ i : Idx, if i ∈ Az then (1 : ℚ) else 0) = (Az.card : ℚ) := by simp [Finset.sum_ite_mem]
    have hq_sum : (∑ i : Idx, (if i ∈ Az then (1 : ℚ) else 0) * (rq i : ℚ)) = ∑ i ∈ Az, (rq i : ℚ) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    have hg1_sum : (∑ i : Idx, (if i ∈ Az then (1 : ℚ) else 0) * ((rr i - rq i : ℕ) : ℚ)) =
        ∑ i ∈ Az, ((rr i - rq i : ℕ) : ℚ) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    have hh1_sum : (∑ i : Idx, (if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 1 - rr i : ℕ) : ℚ)) =
        ∑ i ∈ Az, ((2 * k i - 1 - rr i : ℕ) : ℚ) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hAz_sum, hq_sum, hg1_sum, hh1_sum] at hsum
    have hAzQ : (B6407HybridP64.A : ℚ) ≤ (Az.card : ℚ) := by exact_mod_cast hAz
    have hcomb : (c.vx : ℚ) * (∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) ≤ (N : ℚ) * L cVal cgVal cqVal := by
      have hNL : (N : ℚ) * L cVal cgVal cqVal =
          (N : ℚ) * ((c.unNum : ℚ) / (mDen : ℚ)) - (c.ua : ℚ) * (B6407HybridP64.A : ℚ) +
          (c.vq : ℚ) * (cqVal * (wY : ℚ)) +
          (c.vg1 : ℚ) * ((cgVal - cqVal) * (wY : ℚ)) +
          (c.vh1 : ℚ) * ((cVal - 1 - cgVal) * (wY : ℚ) + 1) +
          (c.vu : ℚ) * ((cVal - 2 - cgVal - cqVal) * (wY : ℚ) + 2) +
          (c.vlcq : ℚ) * ((cqVal - 2) * (wY : ℚ)) +
          (c.vlcg1 : ℚ) * ((cgVal - cqVal - 4) * (wY : ℚ)) +
          (c.vlch1 : ℚ) * ((cVal - 5 - cgVal) * (wY : ℚ) + 1) +
          (c.vrq : ℚ) * ((2 * (cVal - 1 - cgVal) + 4 * cqVal - 8) * (wY : ℚ) + 2) +
          (c.vrf0q : ℚ) * ((2 * (cVal - 11) + 11 * cqVal) * (wY : ℚ)) +
          (c.vrf0g1 : ℚ) * ((4 * (cVal - 11) + 11 * (cgVal - cqVal)) * (wY : ℚ)) := by
        have hmN : ∀ a b : ℚ, (N : ℚ) * (a * (b / (N : ℚ))) = a * b := fun a b => by
          rw [← mul_assoc, mul_comm (N : ℚ) a, mul_assoc, mul_div_cancel₀ _ hNQ.ne']
        dsimp only [L]; simp only [mul_add, mul_sub, hmN]
      rw [hNL]
      have ha := mul_le_mul_of_nonneg_left hAzQ (show (0 : ℚ) ≤ (c.ua : ℚ) by positivity)
      have h1 := mul_le_mul_of_nonneg_left hq (show (0 : ℚ) ≤ (c.vq : ℚ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hg1 (show (0 : ℚ) ≤ (c.vg1 : ℚ) by positivity)
      have h3 := mul_le_mul_of_nonneg_left hh1 (show (0 : ℚ) ≤ (c.vh1 : ℚ) by positivity)
      have h4 := mul_le_mul_of_nonneg_left hu (show (0 : ℚ) ≤ (c.vu : ℚ) by positivity)
      have h5 := mul_le_mul_of_nonneg_left hlcq (show (0 : ℚ) ≤ (c.vlcq : ℚ) by positivity)
      have h6 := mul_le_mul_of_nonneg_left hlcg1 (show (0 : ℚ) ≤ (c.vlcg1 : ℚ) by positivity)
      have h7 := mul_le_mul_of_nonneg_left hlch1 (show (0 : ℚ) ≤ (c.vlch1 : ℚ) by positivity)
      have h8 := mul_le_mul_of_nonneg_left hrq_res (show (0 : ℚ) ≤ (c.vrq : ℚ) by positivity)
      have h9 := mul_le_mul_of_nonneg_left hrf0q (show (0 : ℚ) ≤ (c.vrf0q : ℚ) by positivity)
      have h10 := mul_le_mul_of_nonneg_left hrf0g1 (show (0 : ℚ) ≤ (c.vrf0g1 : ℚ) by positivity)
      linarith only [hsum, ha, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    rw [← mul_div_assoc, div_le_iff₀' hNQ]
    exact hcomb
  -- Step 3: Decode triangle vertices at cLo & cHi + barycentric convex combination!
  have hL_corner : ∀ (cNum cDen cgNum cgDen cqNum cqDen : ℕ)
      (hcD : 0 < cDen) (hcgD : 0 < cgDen) (hcqD : 0 < cqDen),
      checkT3_2BCorner c cNum cDen cgNum cgDen cqNum cqDen = true →
      (c.m = 0 → L ((cNum : ℚ) / (cDen : ℚ)) ((cgNum : ℚ) / (cgDen : ℚ)) ((cqNum : ℚ) / (cqDen : ℚ)) < 0) ∧
      (0 < c.m → L ((cNum : ℚ) / (cDen : ℚ)) ((cgNum : ℚ) / (cgDen : ℚ)) ((cqNum : ℚ) / (cqDen : ℚ)) -
          (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 2 c.m c.s ((cNum : ℚ) / (cDen : ℚ)) <
        -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ))) := by
    intro cNum cDen cgNum cgDen cqNum cqDen hcD hcgD hcqD hep
    have hcDQ : (0 : ℚ) < (cDen : ℚ) := by exact_mod_cast hcD
    have hcgDQ : (0 : ℚ) < (cgDen : ℚ) := by exact_mod_cast hcgD
    have hcqDQ : (0 : ℚ) < (cqDen : ℚ) := by exact_mod_cast hcqD
    unfold checkT3_2BCorner at hep; dsimp only at hep
    set uZ : ℤ := (cDen : ℤ) * (cgDen : ℤ) * (cqDen : ℤ)
    set cZ : ℤ := (cNum : ℤ) * (cgDen : ℤ) * (cqDen : ℤ)
    set cgZ : ℤ := (cgNum : ℤ) * (cDen : ℤ) * (cqDen : ℤ)
    set cqZ : ℤ := (cqNum : ℤ) * (cDen : ℤ) * (cgDen : ℤ)
    set linZ : ℤ :=
      -(c.ua : ℤ) * (B6407HybridP64.A : ℤ) * uZ +
      (c.vq : ℤ) * (cqZ * (wY : ℤ)) +
      (c.vg1 : ℤ) * ((cgZ - cqZ) * (wY : ℤ)) +
      (c.vh1 : ℤ) * ((cZ - uZ - cgZ) * (wY : ℤ) + uZ) +
      (c.vu : ℤ) * ((cZ - 2 * uZ - cgZ - cqZ) * (wY : ℤ) + 2 * uZ) +
      (c.vlcq : ℤ) * ((cqZ - 2 * uZ) * (wY : ℤ)) +
      (c.vlcg1 : ℤ) * ((cgZ - cqZ - 4 * uZ) * (wY : ℤ)) +
      (c.vlch1 : ℤ) * ((cZ - 5 * uZ - cgZ) * (wY : ℤ) + uZ) +
      (c.vrq : ℤ) * ((2 * (cZ - uZ - cgZ) + 4 * cqZ - 8 * uZ) * (wY : ℤ) + 2 * uZ) +
      (c.vrf0q : ℤ) * ((2 * (cZ - 11 * uZ) + 11 * cqZ) * (wY : ℤ)) +
      (c.vrf0g1 : ℤ) * ((4 * (cZ - 11 * uZ) + 11 * (cgZ - cqZ)) * (wY : ℤ))
    have huQ : (uZ : ℚ) = (cDen : ℚ) * (cgDen : ℚ) * (cqDen : ℚ) := by dsimp [uZ]; push_cast; ring
    have huPos : (0 : ℚ) < (uZ : ℚ) := by rw [huQ]; positivity
    have hL_eq : L ((cNum : ℚ) / (cDen : ℚ)) ((cgNum : ℚ) / (cgDen : ℚ)) ((cqNum : ℚ) / (cqDen : ℚ)) =
        ((c.unNum : ℚ) * (N : ℚ) * (uZ : ℚ) + (linZ : ℚ) * (mDen : ℚ)) / ((N : ℚ) * (mDen : ℚ) * (uZ : ℚ)) := by
      have hc_eq : (cNum : ℚ) / (cDen : ℚ) = (cZ : ℚ) / (uZ : ℚ) := by
        dsimp only [cZ, uZ]; push_cast; field_simp [hcDQ.ne', hcgDQ.ne', hcqDQ.ne']
      have hcg_eq : (cgNum : ℚ) / (cgDen : ℚ) = (cgZ : ℚ) / (uZ : ℚ) := by
        dsimp only [cgZ, uZ]; push_cast; field_simp [hcDQ.ne', hcgDQ.ne', hcqDQ.ne']
      have hcq_eq : (cqNum : ℚ) / (cqDen : ℚ) = (cqZ : ℚ) / (uZ : ℚ) := by
        dsimp only [cqZ, uZ]; push_cast; field_simp [hcDQ.ne', hcgDQ.ne', hcqDQ.ne']
      rw [hc_eq, hcg_eq, hcq_eq, eq_div_iff (by positivity)]
      set cQ : ℚ := (cZ : ℚ); set cgQ : ℚ := (cgZ : ℚ); set cqQ : ℚ := (cqZ : ℚ); set uQ : ℚ := (uZ : ℚ)
      have huQ_ne : uQ ≠ 0 := huPos.ne'
      have hcl : ∀ a b : ℚ, (a * (b / (N : ℚ))) * ((N : ℚ) * (mDen : ℚ) * uQ) = (a * (b * uQ)) * (mDen : ℚ) :=
        fun a b => by field_simp [hNQ.ne']
      have h0 : ((c.unNum : ℚ) / (mDen : ℚ)) * ((N : ℚ) * (mDen : ℚ) * uQ) = (c.unNum : ℚ) * (N : ℚ) * uQ := by
        field_simp [hmDenQ.ne']
      have ha : ((c.ua : ℚ) * ((B6407HybridP64.A : ℚ) / (N : ℚ))) * ((N : ℚ) * (mDen : ℚ) * uQ) = ((c.ua : ℚ) * (B6407HybridP64.A : ℚ) * uQ) * (mDen : ℚ) := by
        rw [hcl]; ring
      have h1 : (cqQ / uQ * (wY : ℚ)) * uQ = cqQ * (wY : ℚ) := by field_simp [huQ_ne]
      have h2 : ((cgQ / uQ - cqQ / uQ) * (wY : ℚ)) * uQ = (cgQ - cqQ) * (wY : ℚ) := by field_simp [huQ_ne]
      have h3 : ((cQ / uQ - 1 - cgQ / uQ) * (wY : ℚ) + 1) * uQ = (cQ - uQ - cgQ) * (wY : ℚ) + uQ := by
        field_simp [huQ_ne]
      have h4 : ((cQ / uQ - 2 - cgQ / uQ - cqQ / uQ) * (wY : ℚ) + 2) * uQ = (cQ - 2 * uQ - cgQ - cqQ) * (wY : ℚ) + 2 * uQ := by
        field_simp [huQ_ne]
      have h5 : ((cqQ / uQ - 2) * (wY : ℚ)) * uQ = (cqQ - 2 * uQ) * (wY : ℚ) := by field_simp [huQ_ne]
      have h6 : ((cgQ / uQ - cqQ / uQ - 4) * (wY : ℚ)) * uQ = (cgQ - cqQ - 4 * uQ) * (wY : ℚ) := by field_simp [huQ_ne]
      have h7 : ((cQ / uQ - 5 - cgQ / uQ) * (wY : ℚ) + 1) * uQ = (cQ - 5 * uQ - cgQ) * (wY : ℚ) + uQ := by
        field_simp [huQ_ne]
      have h8 : ((2 * (cQ / uQ - 1 - cgQ / uQ) + 4 * (cqQ / uQ) - 8) * (wY : ℚ) + 2) * uQ =
          (2 * (cQ - uQ - cgQ) + 4 * cqQ - 8 * uQ) * (wY : ℚ) + 2 * uQ := by field_simp [huQ_ne]
      have h9 : ((2 * (cQ / uQ - 11) + 11 * (cqQ / uQ)) * (wY : ℚ)) * uQ = (2 * (cQ - 11 * uQ) + 11 * cqQ) * (wY : ℚ) := by
        field_simp [huQ_ne]
      have h10 : ((4 * (cQ / uQ - 11) + 11 * (cgQ / uQ - cqQ / uQ)) * (wY : ℚ)) * uQ =
          (4 * (cQ - 11 * uQ) + 11 * (cgQ - cqQ)) * (wY : ℚ) := by field_simp [huQ_ne]
      have hlinQ : (linZ : ℚ) =
          -(c.ua : ℚ) * (B6407HybridP64.A : ℚ) * uQ +
          (c.vq : ℚ) * (cqQ * (wY : ℚ)) +
          (c.vg1 : ℚ) * ((cgQ - cqQ) * (wY : ℚ)) +
          (c.vh1 : ℚ) * ((cQ - uQ - cgQ) * (wY : ℚ) + uQ) +
          (c.vu : ℚ) * ((cQ - 2 * uQ - cgQ - cqQ) * (wY : ℚ) + 2 * uQ) +
          (c.vlcq : ℚ) * ((cqQ - 2 * uQ) * (wY : ℚ)) +
          (c.vlcg1 : ℚ) * ((cgQ - cqQ - 4 * uQ) * (wY : ℚ)) +
          (c.vlch1 : ℚ) * ((cQ - 5 * uQ - cgQ) * (wY : ℚ) + uQ) +
          (c.vrq : ℚ) * ((2 * (cQ - uQ - cgQ) + 4 * cqQ - 8 * uQ) * (wY : ℚ) + 2 * uQ) +
          (c.vrf0q : ℚ) * ((2 * (cQ - 11 * uQ) + 11 * cqQ) * (wY : ℚ)) +
          (c.vrf0g1 : ℚ) * ((4 * (cQ - 11 * uQ) + 11 * (cgQ - cqQ)) * (wY : ℚ)) := by
        dsimp only [linZ, cQ, cgQ, cqQ, uQ]; push_cast; rfl
      dsimp only [L]
      rw [hlinQ]
      have htop : ∀ x y : ℚ, (x + y) * ((N : ℚ) * (mDen : ℚ) * uQ) =
          x * ((N : ℚ) * (mDen : ℚ) * uQ) + y * ((N : ℚ) * (mDen : ℚ) * uQ) := fun _ _ => add_mul _ _ _
      have htopS : ∀ x y : ℚ, (x - y) * ((N : ℚ) * (mDen : ℚ) * uQ) =
          x * ((N : ℚ) * (mDen : ℚ) * uQ) - y * ((N : ℚ) * (mDen : ℚ) * uQ) := fun _ _ => sub_mul _ _ _
      have hrmul : ∀ x y : ℚ, (x + y) * (mDen : ℚ) = x * (mDen : ℚ) + y * (mDen : ℚ) := fun _ _ => add_mul _ _ _
      conv_lhs =>
        rw [htop, htop, htop, htop, htop, htop, htop, htop, htop, htop, htopS]
        rw [h0, ha, hcl, hcl, hcl, hcl, hcl, hcl, hcl, hcl, hcl, hcl]
        rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      conv_rhs =>
        rw [hrmul, hrmul, hrmul, hrmul, hrmul, hrmul, hrmul, hrmul, hrmul, hrmul]
      simp only [neg_mul, sub_eq_add_neg, add_assoc]
    constructor
    · intro hm0
      have hm0b : (c.m == 0) = true := beq_iff_eq.mpr hm0
      rw [if_pos hm0b] at hep
      have hZ : c.unNum * (N : ℤ) * uZ + linZ < 0 := by simpa [linZ, cZ, cgZ, cqZ, uZ] using decide_eq_true_eq.mp hep
      have hm1 : (mDen : ℚ) = 1 := by rw [hmDen_eq_orig]; simp [hm0b]
      rw [hL_eq, hm1, mul_one, mul_one]
      exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
    · intro hmpos
      have hm0b : (c.m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hmpos)
      rw [if_neg (by simp [hm0b])] at hep
      have hδD : 0 < c.δDen := by by_contra h; simp [Nat.ne_of_gt hmpos, show c.δDen = 0 by omega] at h4
      have hδDQ : (0 : ℚ) < (c.δDen : ℚ) := by exact_mod_cast hδD
      have hZ := decide_eq_true_eq.mp hep
      have hv := B6407SharpQuotient.vquotNum_div_eq 2 c.m c.s hmpos cNum cDen (by exact_mod_cast hcD)
      simp only [Int.cast_natCast] at hv
      have hmDen_eq : (mDen : ℚ) = (c.m : ℚ) * (c.m : ℚ) := by rw [hmDen_eq_orig]; simp [hm0b]
      have hvD_eq : (vquotDen c.m cDen : ℚ) = (N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ) := by
        unfold vquotDen; rw [hmDen_eq]; push_cast; ring
      have hsub_eq : L ((cNum : ℚ) / (cDen : ℚ)) ((cgNum : ℚ) / (cgDen : ℚ)) ((cqNum : ℚ) / (cqDen : ℚ)) -
            (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 2 c.m c.s ((cNum : ℚ) / (cDen : ℚ)) =
          (((c.unNum : ℚ) * (N : ℚ) * (uZ : ℚ) + (linZ : ℚ) * (mDen : ℚ)) * (8 * (wY : ℚ) * (cDen : ℚ)) -
            (c.vx : ℚ) * (B6407SharpQuotient.vquotNum 2 c.m c.s cNum cDen : ℚ) * ((cgDen : ℚ) * (cqDen : ℚ))) /
          ((N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (uZ : ℚ)) := by
        rw [hL_eq, ← hv, hvD_eq, huQ]
        field_simp [hNQ.ne', hmDenQ.ne', hcDQ.ne', hcgDQ.ne', hcqDQ.ne', hwYQ.ne']
      rw [hsub_eq]
      have hDpos : (0 : ℚ) < (N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (uZ : ℚ) := by positivity
      rw [show -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) = -((c.vx : ℚ) * (c.δNum : ℚ)) / (c.δDen : ℚ) by ring]
      rw [div_lt_div_iff₀ hDpos hδDQ]
      have hZ' : ((c.unNum * (N : ℤ) * uZ + linZ * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
          (c.vx : ℤ) * B6407SharpQuotient.vquotNum 2 c.m c.s cNum cDen * ((cgDen : ℤ) * (cqDen : ℤ))) * (c.δDen : ℤ) <
          -((c.vx : ℤ) * (c.δNum : ℤ) * ((N : ℤ) * mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * uZ)) := by
        rw [hmDen_eq_orig]
        simpa [linZ, cZ, cgZ, cqZ, uZ, hm0b] using hZ
      have hQ : (((c.unNum : ℚ) * (N : ℚ) * (uZ : ℚ) + (linZ : ℚ) * (mDen : ℚ)) * (8 * (wY : ℚ) * (cDen : ℚ)) -
          (c.vx : ℚ) * (B6407SharpQuotient.vquotNum 2 c.m c.s cNum cDen : ℚ) * ((cgDen : ℚ) * (cqDen : ℚ))) * (c.δDen : ℚ) <
          -((c.vx : ℚ) * (c.δNum : ℚ) * ((N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (uZ : ℚ))) := by
        exact_mod_cast hZ'
      linarith
  -- Unpack triangle checks at cLo and cHi!
  have hTri : ∀ (cNum cDen : ℕ) (hcD : 0 < cDen) (hT : checkT3_2BTri c cNum cDen = true),
      let x : ℚ := (cNum : ℚ) / (cDen : ℚ)
      11 ≤ x + 2 / (wY : ℚ) ∧
      (c.m = 0 → L x 6 2 < 0 ∧ L x (x - 5 + 2 / (wY : ℚ)) 2 < 0 ∧ L x (x - 5 + 2 / (wY : ℚ)) (x - 9 + 2 / (wY : ℚ)) < 0) ∧
      (0 < c.m →
        L x 6 2 - (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 2 c.m c.s x < -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) ∧
        L x (x - 5 + 2 / (wY : ℚ)) 2 - (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 2 c.m c.s x < -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) ∧
        L x (x - 5 + 2 / (wY : ℚ)) (x - 9 + 2 / (wY : ℚ)) - (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 2 c.m c.s x < -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ))) := by
    intro cNum cDen hcD hT
    unfold checkT3_2BTri at hT
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
    rcases hT with ⟨⟨⟨⟨h11, _⟩, hV1⟩, hV2⟩, hV3⟩
    have hdW : 0 < cDen * wY := Nat.mul_pos hcD (by norm_num [wY, D])
    have hcDQ : (0 : ℚ) < (cDen : ℚ) := by exact_mod_cast hcD
    have hsub5 : 5 * (cDen * wY) ≤ cNum * wY + 2 * cDen := by omega
    have hsub9 : 9 * (cDen * wY) ≤ cNum * wY + 2 * cDen := by omega
    have h5eq : ((cNum * wY + 2 * cDen - 5 * (cDen * wY) : ℕ) : ℚ) / ((cDen * wY : ℕ) : ℚ) =
        (cNum : ℚ) / (cDen : ℚ) - 5 + 2 / (wY : ℚ) := by
      rw [Nat.cast_sub hsub5]; push_cast; field_simp [hcDQ.ne', hwYQ.ne']; ring
    have h9eq : ((cNum * wY + 2 * cDen - 9 * (cDen * wY) : ℕ) : ℚ) / ((cDen * wY : ℕ) : ℚ) =
        (cNum : ℚ) / (cDen : ℚ) - 9 + 2 / (wY : ℚ) := by
      rw [Nat.cast_sub hsub9]; push_cast; field_simp [hcDQ.ne', hwYQ.ne']; ring
    have h11Q : 11 ≤ (cNum : ℚ) / (cDen : ℚ) + 2 / (wY : ℚ) := by
      have hQ : (11 : ℚ) * ((cDen : ℚ) * (wY : ℚ)) ≤ (cNum : ℚ) * (wY : ℚ) + 2 * (cDen : ℚ) := by exact_mod_cast h11
      rw [show (cNum : ℚ) / (cDen : ℚ) + 2 / (wY : ℚ) =
          ((cNum : ℚ) * (wY : ℚ) + 2 * (cDen : ℚ)) / ((cDen : ℚ) * (wY : ℚ)) by field_simp [hcDQ.ne', hwYQ.ne']]
      rw [le_div_iff₀ (by positivity)]; linarith
    have c1 := hL_corner cNum cDen 6 1 2 1 hcD (by norm_num) (by norm_num) hV1
    have c2 := hL_corner cNum cDen _ _ 2 1 hcD hdW (by norm_num) hV2
    have c3 := hL_corner cNum cDen _ _ _ _ hcD hdW hdW hV3
    simp only [Nat.cast_ofNat, Nat.cast_one, div_one, h5eq, h9eq] at c1 c2 c3
    exact ⟨h11Q, fun hm0 => ⟨c1.1 hm0, c2.1 hm0, c3.1 hm0⟩, fun hmpos => ⟨c1.2 hmpos, c2.2 hmpos, c3.2 hmpos⟩⟩
  have hTriLo := hTri c.cLoNum c.cLoDen hcLoD hepLo
  have hTriHi := hTri c.cHiNum c.cHiDen hcHiD hepHi
  set cLoQ : ℚ := (c.cLoNum : ℚ) / (c.cLoDen : ℚ)
  set cHiQ : ℚ := (c.cHiNum : ℚ) / (c.cHiDen : ℚ)
  set t : ℚ := (cVal - cLoQ) / (cHiQ - cLoQ)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hcltQ).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hcltQ)).mpr (sub_le_sub_right hhi _)
  have hcVal_eq : cVal = (1 - t) * cLoQ + t * cHiQ := by
    have hden : cHiQ - cLoQ ≠ 0 := (sub_pos.mpr hcltQ).ne'
    dsimp only [t]; field_simp [hden]; ring
  have hL_aff : ∀ x₁ y₁ z₁ x₂ y₂ z₂ s : ℚ,
      L ((1 - s) * x₁ + s * x₂) ((1 - s) * y₁ + s * y₂) ((1 - s) * z₁ + s * z₂) =
      (1 - s) * L x₁ y₁ z₁ + s * L x₂ y₂ z₂ := by
    intro x₁ y₁ z₁ x₂ y₂ z₂ s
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
    have t0 : (c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((B6407HybridP64.A : ℚ) / (N : ℚ)) =
        (1 - s) * ((c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((B6407HybridP64.A : ℚ) / (N : ℚ))) +
        s * ((c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((B6407HybridP64.A : ℚ) / (N : ℚ))) := hconst _
    have t1 : ((1 - s) * z₁ + s * z₂) * (wY : ℚ) / (N : ℚ) =
        (1 - s) * (z₁ * (wY : ℚ) / (N : ℚ)) + s * (z₂ * (wY : ℚ) / (N : ℚ)) := by rw [hrmul, hdiv]
    have t2 : (((1 - s) * y₁ + s * y₂) - ((1 - s) * z₁ + s * z₂)) * (wY : ℚ) / (N : ℚ) =
        (1 - s) * ((y₁ - z₁) * (wY : ℚ) / (N : ℚ)) + s * ((y₂ - z₂) * (wY : ℚ) / (N : ℚ)) := by
      rw [show ((1 - s) * y₁ + s * y₂) - ((1 - s) * z₁ + s * z₂) = (1 - s) * (y₁ - z₁) + s * (y₂ - z₂) by ring, hrmul, hdiv]
    have t3 : (((1 - s) * x₁ + s * x₂ - 1 - ((1 - s) * y₁ + s * y₂)) * (wY : ℚ) + 1) / (N : ℚ) =
        (1 - s) * (((x₁ - 1 - y₁) * (wY : ℚ) + 1) / (N : ℚ)) + s * (((x₂ - 1 - y₂) * (wY : ℚ) + 1) / (N : ℚ)) := by
      rw [show (1 - s) * x₁ + s * x₂ - 1 - ((1 - s) * y₁ + s * y₂) = (1 - s) * (x₁ - 1 - y₁) + s * (x₂ - 1 - y₂) by ring,
        hrmul, haddC, hdiv]
    have t4 : (((1 - s) * x₁ + s * x₂ - 2 - ((1 - s) * y₁ + s * y₂) - ((1 - s) * z₁ + s * z₂)) * (wY : ℚ) + 2) / (N : ℚ) =
        (1 - s) * (((x₁ - 2 - y₁ - z₁) * (wY : ℚ) + 2) / (N : ℚ)) + s * (((x₂ - 2 - y₂ - z₂) * (wY : ℚ) + 2) / (N : ℚ)) := by
      rw [show (1 - s) * x₁ + s * x₂ - 2 - ((1 - s) * y₁ + s * y₂) - ((1 - s) * z₁ + s * z₂) =
          (1 - s) * (x₁ - 2 - y₁ - z₁) + s * (x₂ - 2 - y₂ - z₂) by ring, hrmul, haddC, hdiv]
    have t5 : ((1 - s) * z₁ + s * z₂ - 2) * (wY : ℚ) / (N : ℚ) =
        (1 - s) * ((z₁ - 2) * (wY : ℚ) / (N : ℚ)) + s * ((z₂ - 2) * (wY : ℚ) / (N : ℚ)) := by
      rw [show (1 - s) * z₁ + s * z₂ - 2 = (1 - s) * (z₁ - 2) + s * (z₂ - 2) by ring, hrmul, hdiv]
    have t6 : (((1 - s) * y₁ + s * y₂) - ((1 - s) * z₁ + s * z₂) - 4) * (wY : ℚ) / (N : ℚ) =
        (1 - s) * ((y₁ - z₁ - 4) * (wY : ℚ) / (N : ℚ)) + s * ((y₂ - z₂ - 4) * (wY : ℚ) / (N : ℚ)) := by
      rw [show ((1 - s) * y₁ + s * y₂) - ((1 - s) * z₁ + s * z₂) - 4 =
          (1 - s) * (y₁ - z₁ - 4) + s * (y₂ - z₂ - 4) by ring, hrmul, hdiv]
    have t7 : (((1 - s) * x₁ + s * x₂ - 5 - ((1 - s) * y₁ + s * y₂)) * (wY : ℚ) + 1) / (N : ℚ) =
        (1 - s) * (((x₁ - 5 - y₁) * (wY : ℚ) + 1) / (N : ℚ)) + s * (((x₂ - 5 - y₂) * (wY : ℚ) + 1) / (N : ℚ)) := by
      rw [show (1 - s) * x₁ + s * x₂ - 5 - ((1 - s) * y₁ + s * y₂) = (1 - s) * (x₁ - 5 - y₁) + s * (x₂ - 5 - y₂) by ring,
        hrmul, haddC, hdiv]
    have t8 : ((2 * ((1 - s) * x₁ + s * x₂ - 1 - ((1 - s) * y₁ + s * y₂)) + 4 * ((1 - s) * z₁ + s * z₂) - 8) * (wY : ℚ) + 2) / (N : ℚ) =
        (1 - s) * (((2 * (x₁ - 1 - y₁) + 4 * z₁ - 8) * (wY : ℚ) + 2) / (N : ℚ)) +
        s * (((2 * (x₂ - 1 - y₂) + 4 * z₂ - 8) * (wY : ℚ) + 2) / (N : ℚ)) := by
      rw [show 2 * ((1 - s) * x₁ + s * x₂ - 1 - ((1 - s) * y₁ + s * y₂)) + 4 * ((1 - s) * z₁ + s * z₂) - 8 =
          (1 - s) * (2 * (x₁ - 1 - y₁) + 4 * z₁ - 8) + s * (2 * (x₂ - 1 - y₂) + 4 * z₂ - 8) by ring,
        hrmul, haddC, hdiv]
    have t9 : (2 * ((1 - s) * x₁ + s * x₂ - 11) + 11 * ((1 - s) * z₁ + s * z₂)) * (wY : ℚ) / (N : ℚ) =
        (1 - s) * ((2 * (x₁ - 11) + 11 * z₁) * (wY : ℚ) / (N : ℚ)) +
        s * ((2 * (x₂ - 11) + 11 * z₂) * (wY : ℚ) / (N : ℚ)) := by
      rw [show 2 * ((1 - s) * x₁ + s * x₂ - 11) + 11 * ((1 - s) * z₁ + s * z₂) =
          (1 - s) * (2 * (x₁ - 11) + 11 * z₁) + s * (2 * (x₂ - 11) + 11 * z₂) by ring, hrmul, hdiv]
    have t10 : (4 * ((1 - s) * x₁ + s * x₂ - 11) + 11 * (((1 - s) * y₁ + s * y₂) - ((1 - s) * z₁ + s * z₂))) * (wY : ℚ) / (N : ℚ) =
        (1 - s) * ((4 * (x₁ - 11) + 11 * (y₁ - z₁)) * (wY : ℚ) / (N : ℚ)) +
        s * ((4 * (x₂ - 11) + 11 * (y₂ - z₂)) * (wY : ℚ) / (N : ℚ)) := by
      rw [show 4 * ((1 - s) * x₁ + s * x₂ - 11) + 11 * (((1 - s) * y₁ + s * y₂) - ((1 - s) * z₁ + s * z₂)) =
          (1 - s) * (4 * (x₁ - 11) + 11 * (y₁ - z₁)) + s * (4 * (x₂ - 11) + 11 * (y₂ - z₂)) by ring, hrmul, hdiv]
    dsimp only [L]
    conv_lhs =>
      rw [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]
      rw [hlmul, hlmul, hlmul, hlmul, hlmul, hlmul, hlmul, hlmul, hlmul, hlmul]
      rw [hadd, hadd, hadd, hadd, hadd, hadd, hadd, hadd, hadd, hadd]
  -- Barycentric combination inside triangle `V1=(6,2), V2=(c-5+2/wY, 2), V3=(c-5+2/wY, c-9+2/wY)`!
  -- Let s := cVal - 11 + 2/wY ≥ 0:
  --   w1 = (cVal - 5 + 2/wY - cgVal) / s ≥ 0,
  --   w2 = (cgVal - cqVal - 4) / s ≥ 0,
  --   w3 = (cqVal - 2) / s ≥ 0,
  --   w1 + w2 + w3 = 1,
  --   w1 * (6, 2) + w2 * (cVal - 5 + 2/wY, 2) + w3 * (cVal - 5 + 2/wY, cVal - 9 + 2/wY) = (cgVal, cqVal)!!
  have hL_tri_bound : ∀ (B : ℚ),
      L cVal 6 2 < B → L cVal (cVal - 5 + 2 / (wY : ℚ)) 2 < B →
      L cVal (cVal - 5 + 2 / (wY : ℚ)) (cVal - 9 + 2 / (wY : ℚ)) < B →
      L cVal cgVal cqVal < B := by
    intro B hb1 hb2 hb3
    set s : ℚ := cVal - 11 + 2 / (wY : ℚ)
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    by_cases hs : s = 0
    · have hcq_eq : cqVal = 2 := by dsimp [s] at hs; linarith
      have hcg_eq : cgVal = 6 := by dsimp [s] at hs; linarith
      rwa [hcg_eq, hcq_eq]
    · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      set w1 : ℚ := (cVal - 5 + 2 / (wY : ℚ) - cgVal) / s
      set w2 : ℚ := (cgVal - cqVal - 4) / s
      set w3 : ℚ := (cqVal - 2) / s
      have hw1 : 0 ≤ w1 := div_nonneg (by linarith) hspos.le
      have hw2 : 0 ≤ w2 := div_nonneg (by linarith) hspos.le
      have hw3 : 0 ≤ w3 := div_nonneg (by linarith) hspos.le
      have hsum_w : w1 + w2 + w3 = 1 := by
        dsimp only [w1, w2, w3]; field_simp [hspos.ne']; dsimp only [s]; field_simp [hwYQ.ne']; ring
      have hL_bary : L cVal cgVal cqVal =
          w1 * L cVal 6 2 + w2 * L cVal (cVal - 5 + 2 / (wY : ℚ)) 2 +
          w3 * L cVal (cVal - 5 + 2 / (wY : ℚ)) (cVal - 9 + 2 / (wY : ℚ)) := by
        have hcg_id : cgVal = w1 * 6 + w2 * (cVal - 5 + 2 / (wY : ℚ)) + w3 * (cVal - 5 + 2 / (wY : ℚ)) := by
          dsimp only [w1, w2, w3]; field_simp [hspos.ne']; dsimp only [s]; field_simp [hwYQ.ne']; ring
        have hcq_id : cqVal = w1 * 2 + w2 * 2 + w3 * (cVal - 9 + 2 / (wY : ℚ)) := by
          dsimp only [w1, w2, w3]; field_simp [hspos.ne']; dsimp only [s]; field_simp [hwYQ.ne']; ring
        by_cases hw1_eq1 : w1 = 1
        · have hw2_0 : w2 = 0 := by linarith only [hw1_eq1, hw2, hw3, hsum_w]
          have hw3_0 : w3 = 0 := by linarith only [hw1_eq1, hw2, hw3, hsum_w]
          rw [hw1_eq1, hw2_0, hw3_0] at hcg_id hcq_id ⊢
          have hcg6 : cgVal = 6 := by linarith only [hcg_id]
          have hcq2 : cqVal = 2 := by linarith only [hcq_id]
          rw [hcg6, hcq2]; ring
        · have h1mw1 : 1 - w1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1_eq1)
          set u : ℚ := w3 / (1 - w1)
          have h1mu : 1 - u = w2 / (1 - w1) := by
            dsimp only [u]; field_simp [h1mw1]; linarith only [hsum_w]
          have hstep1 := hL_aff cVal (cVal - 5 + 2 / (wY : ℚ)) 2 cVal (cVal - 5 + 2 / (wY : ℚ)) (cVal - 9 + 2 / (wY : ℚ)) u
          have hstep2 := hL_aff cVal 6 2
            ((1 - u) * cVal + u * cVal)
            ((1 - u) * (cVal - 5 + 2 / (wY : ℚ)) + u * (cVal - 5 + 2 / (wY : ℚ)))
            ((1 - u) * 2 + u * (cVal - 9 + 2 / (wY : ℚ))) (1 - w1)
          rw [hstep1] at hstep2
          have hx_eq : (1 - (1 - w1)) * cVal + (1 - w1) * ((1 - u) * cVal + u * cVal) = cVal := by ring
          have hy_eq : (1 - (1 - w1)) * 6 + (1 - w1) * ((1 - u) * (cVal - 5 + 2 / (wY : ℚ)) + u * (cVal - 5 + 2 / (wY : ℚ))) = cgVal := by
            rw [h1mu, show u = w3 / (1 - w1) from rfl, hcg_id]; field_simp [h1mw1]; ring
          have hz_eq : (1 - (1 - w1)) * 2 + (1 - w1) * ((1 - u) * 2 + u * (cVal - 9 + 2 / (wY : ℚ))) = cqVal := by
            rw [h1mu, show u = w3 / (1 - w1) from rfl, hcq_id]; field_simp [h1mw1]; ring
          rw [hx_eq, hy_eq, hz_eq] at hstep2
          rw [hstep2, h1mu, show u = w3 / (1 - w1) from rfl]; field_simp [h1mw1]; ring
      rw [hL_bary]
      have h1 : w1 * L cVal 6 2 ≤ w1 * B := mul_le_mul_of_nonneg_left hb1.le hw1
      have h2 : w2 * L cVal (cVal - 5 + 2 / (wY : ℚ)) 2 ≤ w2 * B := mul_le_mul_of_nonneg_left hb2.le hw2
      have h3 : w3 * L cVal (cVal - 5 + 2 / (wY : ℚ)) (cVal - 9 + 2 / (wY : ℚ)) ≤ w3 * B := mul_le_mul_of_nonneg_left hb3.le hw3
      have hdist : (w1 + w2 + w3) * B = w1 * B + w2 * B + w3 * B := by ring
      -- At least one of w1, w2, w3 is > 0 since w1 + w2 + w3 = 1!
      have hstrict : w1 * L cVal 6 2 + w2 * L cVal (cVal - 5 + 2 / (wY : ℚ)) 2 +
          w3 * L cVal (cVal - 5 + 2 / (wY : ℚ)) (cVal - 9 + 2 / (wY : ℚ)) < (w1 + w2 + w3) * B := by
        by_cases hw1p : 0 < w1
        · have h1' := mul_lt_mul_of_pos_left hb1 hw1p; linarith only [h1', h2, h3, hdist]
        · by_cases hw2p : 0 < w2
          · have h2' := mul_lt_mul_of_pos_left hb2 hw2p; linarith only [h1, h2', h3, hdist]
          · have hw3p : 0 < w3 := by linarith only [hw1, hw2, hw1p, hw2p, hsum_w]
            have h3' := mul_lt_mul_of_pos_left hb3 hw3p; linarith only [h1, h2, h3', hdist]
      rw [hsum_w, one_mul] at hstrict; exact hstrict
  -- Interpolate each of the 3 vertices linearly in c from cLo to cHi!
  have hv1_eq : L cVal 6 2 = (1 - t) * L cLoQ 6 2 + t * L cHiQ 6 2 := by
    have h6 : (6 : ℚ) = (1 - t) * 6 + t * 6 := by ring
    have h2 : (2 : ℚ) = (1 - t) * 2 + t * 2 := by ring
    have h := hL_aff cLoQ 6 2 cHiQ 6 2 t
    rwa [← hcVal_eq, ← h6, ← h2] at h
  have hv2_eq : L cVal (cVal - 5 + 2 / (wY : ℚ)) 2 =
      (1 - t) * L cLoQ (cLoQ - 5 + 2 / (wY : ℚ)) 2 + t * L cHiQ (cHiQ - 5 + 2 / (wY : ℚ)) 2 := by
    have hy : cVal - 5 + 2 / (wY : ℚ) = (1 - t) * (cLoQ - 5 + 2 / (wY : ℚ)) + t * (cHiQ - 5 + 2 / (wY : ℚ)) := by
      rw [hcVal_eq]; ring
    have h2 : (2 : ℚ) = (1 - t) * 2 + t * 2 := by ring
    have h := hL_aff cLoQ (cLoQ - 5 + 2 / (wY : ℚ)) 2 cHiQ (cHiQ - 5 + 2 / (wY : ℚ)) 2 t
    rwa [← hcVal_eq, ← hy, ← h2] at h
  have hv3_eq : L cVal (cVal - 5 + 2 / (wY : ℚ)) (cVal - 9 + 2 / (wY : ℚ)) =
      (1 - t) * L cLoQ (cLoQ - 5 + 2 / (wY : ℚ)) (cLoQ - 9 + 2 / (wY : ℚ)) +
      t * L cHiQ (cHiQ - 5 + 2 / (wY : ℚ)) (cHiQ - 9 + 2 / (wY : ℚ)) := by
    have hy : cVal - 5 + 2 / (wY : ℚ) = (1 - t) * (cLoQ - 5 + 2 / (wY : ℚ)) + t * (cHiQ - 5 + 2 / (wY : ℚ)) := by
      rw [hcVal_eq]; ring
    have hz : cVal - 9 + 2 / (wY : ℚ) = (1 - t) * (cLoQ - 9 + 2 / (wY : ℚ)) + t * (cHiQ - 9 + 2 / (wY : ℚ)) := by
      rw [hcVal_eq]; ring
    have h := hL_aff cLoQ (cLoQ - 5 + 2 / (wY : ℚ)) (cLoQ - 9 + 2 / (wY : ℚ))
      cHiQ (cHiQ - 5 + 2 / (wY : ℚ)) (cHiQ - 9 + 2 / (wY : ℚ)) t
    rwa [← hcVal_eq, ← hy, ← hz] at h
  constructor
  · intro hm0
    have hvx0 : c.vx = 0 := by by_contra hne; simp [hm0, hne] at h3
    obtain ⟨lo1, lo2, lo3⟩ := hTriLo.2.1 hm0
    obtain ⟨hi1, hi2, hi3⟩ := hTriHi.2.1 hm0
    have hL_lt : L cVal cgVal cqVal < 0 := hL_tri_bound 0
      (by rw [hv1_eq]; exact convex_comb_lt ht0 ht1 lo1 hi1)
      (by rw [hv2_eq]; exact convex_comb_lt ht0 ht1 lo2 hi2)
      (by rw [hv3_eq]; exact convex_comb_lt ht0 ht1 lo3 hi3)
    have h0le : (0 : ℚ) ≤ L cVal cgVal cqVal := by simpa [hvx0] using hsum_all
    linarith
  · intro hmpos
    have hm0b : (c.m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hmpos)
    have hvxpos : 0 < c.vx := by by_contra h; simp [Nat.ne_of_gt hmpos, show c.vx = 0 by omega] at h4
    have hvxQ : (0 : ℚ) < (c.vx : ℚ) := by exact_mod_cast hvxpos
    have hsec := B6407SharpQuotient.vquotLbQ_ge_secant 2 c.m c.s hmpos hlo hhi hcltQ
    obtain ⟨lo1, lo2, lo3⟩ := hTriLo.2.2 hmpos
    obtain ⟨hi1, hi2, hi3⟩ := hTriHi.2.2 hmpos
    set B : ℚ := (c.vx : ℚ) * ((1 - t) * B6407SharpQuotient.vquotLbQ 2 c.m c.s cLoQ + t * B6407SharpQuotient.vquotLbQ 2 c.m c.s cHiQ) -
        (c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ))
    have hL_lt : L cVal cgVal cqVal < B := hL_tri_bound B
      (by rw [hv1_eq]; dsimp [B]; have hcc := convex_comb_lt ht0 ht1 lo1 hi1; linarith)
      (by rw [hv2_eq]; dsimp [B]; have hcc := convex_comb_lt ht0 ht1 lo2 hi2; linarith)
      (by rw [hv3_eq]; dsimp [B]; have hcc := convex_comb_lt ht0 ht1 lo3 hi3; linarith)
    rw [if_neg (by simp [hm0b])] at hcap
    refine ⟨?_, hcap⟩
    have h1 : (c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) <
        (c.vx : ℚ) * (B6407SharpQuotient.vquotLbQ 2 c.m c.s cVal - (∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ)) := by
      dsimp only [B] at hL_lt
      have hms := mul_le_mul_of_nonneg_left hsec hvxQ.le
      have hdist : (c.vx : ℚ) * (B6407SharpQuotient.vquotLbQ 2 c.m c.s cVal - (∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ)) =
          (c.vx : ℚ) * B6407SharpQuotient.vquotLbQ 2 c.m c.s cVal - (c.vx : ℚ) * ((∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ)) := by ring
      linarith only [hL_lt, hms, hsum_all, hdist]
    exact lt_of_mul_lt_mul_left h1 hvxQ.le


end B6407IntSmallCerts
end ProximityPrize.SubmissionBinaryLower
end UnitOfBinary6407IntSmallCerts

-- Source unit GridRouting6407.lean
section UnitOfGridRouting6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GridRouting
open B6401Params hiding A
open B6407T4Rows B6407IntFarkas B6407GridProfile B6407Table4Common B6407Table4K
open Native6407Grid
set_option autoImplicit false
set_option maxHeartbeats 2400000

def arity : Branch → ℕ
| .inl a => t4aNumVars a
| .inr _ => 49

def rows (k : Key) : Array SparseRow × Array SparseRow :=
  let build := match k.branch with | .inl a => buildT4ARows a | .inr b => buildT4BRows b
  build k.cLoNum k.cLoDen k.cHiNum k.cHiDen k.gap.1 k.gap.2.1 k.gap.2.2.1 k.gap.2.2.2

def Point (D : KerD45Data) (n : ℕ) (data : Array SparseRow × Array SparseRow) : Prop :=
  ∃ h : 5< n, ∃ x : Fin (n) → ℚ,
    (∀ j,0≤ x j) ∧ x ⟨0,by omega⟩=(D.n0:ℚ)/N ∧ x ⟨1,by omega⟩=(D.n1:ℚ)/N ∧
    x ⟨2,by omega⟩=(D.n2:ℚ)/N ∧ x ⟨3,by omega⟩=(D.n3:ℚ)/N ∧ x ⟨4,by omega⟩=(D.nt:ℚ)/N ∧
    x ⟨n-1,by omega⟩=(D.W_F:ℚ)/wY ∧
    (∀ r∈data.1.toList,RowValid (n) r ∧ RowSatLe x r) ∧
    (∀ r∈data.2.toList,RowValid (n) r ∧ RowSatEq x r)





end ProximityPrize.SubmissionBinaryLower.B6407GridRouting
end UnitOfGridRouting6407
