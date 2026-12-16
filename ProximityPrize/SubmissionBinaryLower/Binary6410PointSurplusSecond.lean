import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplusFirst

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410PointSurplus

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd B6401ResLineOrd
open B6401Params hiding A
open B6410WeightedQuadratic (A)
open B6407SharpQuotient (enabled upper upperSafe upperSafeNum upperSafe_convex upper_sound upperSafeNum_eq)
open B6407FarkasVerifier hiding vquotLbQ
open B6407IntFarkas hiding vquotNum
open B6407IntSmallCerts
open B6407QuotBridge hiding vquotLbQ_le_exact_any
open B6407HybridP64 (linePow BadOn6407)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BCHKSSubstitutionVanish P64Cofactor P64LineOrder
open scoped BigOperators

local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def checkT2Endpoint (c : T2Cert) (cNum cDen : ℕ) : Bool :=
  let hasRes : Bool := decide (1 ≤ c.d1 ∧ 2 ≤ c.d2)
  let mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
  let cZ : ℤ := (cNum : ℤ)
  let dZ : ℤ := (cDen : ℤ)
  let d1Z : ℤ := (c.d1 : ℤ)
  let d2Z : ℤ := (c.d2 : ℤ)
  let linNum : ℤ :=
    -(c.ua : ℤ) * (A : ℤ) * dZ +
    (c.vf1 : ℤ) * ((cZ - dZ) * (wY : ℤ) + dZ) +
    (c.vf2 : ℤ) * ((cZ - 2 * dZ) * (wY : ℤ) + 2 * dZ) +
    (c.vlc1 : ℤ) * ((cZ - (1 + d1Z) * dZ) * (wY : ℤ) + dZ) +
    (c.vlc2 : ℤ) * ((cZ - (2 + d2Z) * dZ) * (wY : ℤ) + 2 * dZ) +
    if hasRes then
      (c.vres : ℤ) * ((d2Z * (cZ - dZ) + d1Z * (cZ - 2 * dZ) - d1Z * d2Z * dZ) * (wY : ℤ) + (d2Z + 2 * d1Z) * dZ)
    else 0
  if c.m == 0 then
    c.unNum * (N : ℤ) * dZ + linNum < 0
  else
    let vN : ℤ := vquotNum 2 c.m c.s cZ dZ
    let scale : ℤ := 8 * (wY : ℤ) * dZ
    let objNum : ℤ := (c.unNum * (N : ℤ) * dZ + linNum * mDen) * scale - (c.vx : ℤ) * vN
    let D : ℤ := (N : ℤ) * mDen * scale * dZ
    objNum * (c.δDen : ℤ) < -((c.vx : ℤ) * (c.δNum : ℤ) * D)

def checkT2Cert (c : T2Cert) : Bool :=
  if c.cLoDen == 0 || c.cHiDen == 0 then false
  else if !decide ((c.cLoNum : ℤ) * (c.cHiDen : ℤ) < (c.cHiNum : ℤ) * (c.cLoDen : ℤ)) then false
  else if c.m == 0 && c.vx != 0 then false
  else if c.m != 0 && (c.s < 2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
  else
    let K0 : ℕ := max c.d1 c.d2 + 3
    let hasRes : Bool := decide (1 ≤ c.d1 ∧ 2 ≤ c.d2)
    let mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
    let slopeNum : ℤ := rankDiffNum 2 c.m c.s K0 - rankDiffNum 2 c.m c.s (K0 - 1)
    let slopeOk : Bool :=
      (c.vx : ℤ) * slopeNum ≤
        (2 * (c.vlc1 : ℤ) + 2 * (c.vlc2 : ℤ) +
          if hasRes then 2 * ((c.d1 : ℤ) + (c.d2 : ℤ)) * (c.vres : ℤ) else 0) * mDen
    let ptOk : Bool :=
      (List.range (K0 + 1)).all fun k =>
        let rkN : ℤ := rankDiffNum 2 c.m c.s k
        let h1 : ℤ := max 0 ((c.ua : ℤ) - (c.vf1 : ℤ) * ((2 * k - 1 : ℕ) : ℤ) - (c.vf2 : ℤ) * ((2 * k - 2 : ℕ) : ℤ))
        let resTerm : ℤ := if hasRes then (c.vres : ℤ) * (resOrdExact c.d1 (2 * k - 1) c.d2 (2 * k - 2) : ℤ) else 0
        let lhs : ℤ :=
          (c.vx : ℤ) * rkN +
            (h1 - (c.vlc1 : ℤ) * ((2 * k - 1 - c.d1 : ℕ) : ℤ) -
              (c.vlc2 : ℤ) * ((2 * k - 2 - c.d2 : ℕ) : ℤ) - resTerm) * mDen
        lhs ≤ c.unNum
    let epOk : Bool :=
      checkT2Endpoint c c.cLoNum c.cLoDen && checkT2Endpoint c c.cHiNum c.cHiDen
    let capOk : Bool :=
      if c.m == 0 then true
      else checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1
    slopeOk && ptOk && epOk && capOk

theorem checkT2Cert_sound (c : T2Cert) (hchk : checkT2Cert c = true)
    (cVal : ℚ) (hlo : (c.cLoNum : ℚ) / (c.cLoDen : ℚ) ≤ cVal)
    (hhi : cVal ≤ (c.cHiNum : ℚ) / (c.cHiDen : ℚ))
    (Az : Finset Idx) (hAz : A ≤ Az.card)
    (k : Idx → ℕ)
    (hf1 : (∑ i ∈ Az, ((2 * k i - 1 : ℕ) : ℚ)) ≤ (cVal - 1) * (wY : ℚ) + 1)
    (hf2 : (∑ i ∈ Az, ((2 * k i - 2 : ℕ) : ℚ)) ≤ (cVal - 2) * (wY : ℚ) + 2)
    (hlc1 : (∑ i : Idx, ((2 * k i - 1 - c.d1 : ℕ) : ℚ)) ≤ (cVal - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1)
    (hlc2 : (∑ i : Idx, ((2 * k i - 2 - c.d2 : ℕ) : ℚ)) ≤ (cVal - 2 - (c.d2 : ℚ)) * (wY : ℚ) + 2)
    (hres : 1 ≤ c.d1 ∧ 2 ≤ c.d2 →
      (∑ i : Idx, (resOrdExact c.d1 (2 * k i - 1) c.d2 (2 * k i - 2) : ℚ)) ≤
        ((c.d2 : ℚ) * (cVal - 1) + (c.d1 : ℚ) * (cVal - 2) - (c.d1 : ℚ) * (c.d2 : ℚ)) * (wY : ℚ) +
          ((c.d2 : ℚ) + 2 * (c.d1 : ℚ))) :
    (c.m = 0 → False) ∧
    (0 < c.m →
      (c.δNum : ℚ) / (c.δDen : ℚ) <
        vquotLbQ 2 c.m c.s cVal - (∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ) ∧
      checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 = true) := by
  unfold checkT2Cert at hchk
  dsimp only at hchk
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
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hslope, hpt⟩, ⟨hepLo, hepHi⟩⟩, hcap⟩
  set K0 : ℕ := max c.d1 c.d2 + 3
  set mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
  have hmDen_pos : 0 < mDen := by
    dsimp [mDen]; split_ifs with hm0
    · norm_num
    · have : 0 < c.m := Nat.pos_of_ne_zero (fun h => by simp [h] at hm0); positivity
  have hmDenQ : (0 : ℚ) < (mDen : ℚ) := by exact_mod_cast hmDen_pos
  have hNQ : (0 : ℚ) < (N : ℚ) := by norm_num [N]
  have hcardIdx : (Fintype.card Idx : ℚ) = (N : ℚ) := by
    have : Fintype.card Idx = N := by rw [BinaryIRSProfile.card_index]; rfl
    exact_mod_cast this
  have hrk_eq : ∀ k0 : ℕ, (c.vx : ℚ) * ((rankDiffNum 2 c.m c.s k0 : ℚ) / (mDen : ℚ)) =
      (c.vx : ℚ) * rankDiffQ 2 c.m c.s k0 := by
    intro k0
    by_cases hm0 : c.m = 0
    · have hvx0 : c.vx = 0 := by by_contra hne; simp [hm0, hne] at h3
      simp [hvx0]
    · have hmpos : 0 < c.m := Nat.pos_of_ne_zero hm0
      have hmne : (c.m == 0) = false := beq_false_of_ne hm0
      have hmDen_eq : (mDen : ℚ) = (c.m : ℚ) * (c.m : ℚ) := by dsimp [mDen]; simp [hmne]
      rw [hmDen_eq, rankDiffNum_div_eq 2 c.m c.s k0 hmpos]
  have hpt_all : ∀ (k0 : ℕ) (α : ℚ), (α = 0 ∨ α = 1) →
      (c.vx : ℚ) * rankDiffQ 2 c.m c.s k0 + (c.ua : ℚ) * α ≤
      (c.unNum : ℚ) / (mDen : ℚ) +
      (c.vf1 : ℚ) * (α * ((2 * k0 - 1 : ℕ) : ℚ)) +
      (c.vf2 : ℚ) * (α * ((2 * k0 - 2 : ℕ) : ℚ)) +
      (c.vlc1 : ℚ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) +
      (c.vlc2 : ℚ) * ((2 * k0 - 2 - c.d2 : ℕ) : ℚ) +
      (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℚ) * (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℚ) else 0) := by
    have hpt_le : ∀ k0 ≤ K0,
        (c.vx : ℚ) * rankDiffQ 2 c.m c.s k0 +
        max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ) - (c.vf2 : ℚ) * ((2 * k0 - 2 : ℕ) : ℚ)) ≤
        (c.unNum : ℚ) / (mDen : ℚ) +
        (c.vlc1 : ℚ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) +
        (c.vlc2 : ℚ) * ((2 * k0 - 2 - c.d2 : ℕ) : ℚ) +
        (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℚ) * (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℚ) else 0) := by
      intro k0 hk0
      have hmem : k0 ∈ List.range (K0 + 1) := List.mem_range.mpr (by omega)
      have hb := decide_eq_true_eq.mp (List.all_eq_true.mp hpt k0 hmem)
      have hQ : ((c.vx : ℚ) * (rankDiffNum 2 c.m c.s k0 : ℚ) +
          (max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ) - (c.vf2 : ℚ) * ((2 * k0 - 2 : ℕ) : ℚ)) -
            (c.vlc1 : ℚ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) -
            (c.vlc2 : ℚ) * ((2 * k0 - 2 - c.d2 : ℕ) : ℚ) -
            (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℚ) * (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℚ) else 0)) * (mDen : ℚ)) ≤
          (c.unNum : ℚ) := by
        have hZ : ((c.vx : ℤ) * rankDiffNum 2 c.m c.s k0 +
            (max (0 : ℤ) ((c.ua : ℤ) - (c.vf1 : ℤ) * ((2 * k0 - 1 : ℕ) : ℤ) - (c.vf2 : ℤ) * ((2 * k0 - 2 : ℕ) : ℤ)) -
              (c.vlc1 : ℤ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℤ) -
              (c.vlc2 : ℤ) * ((2 * k0 - 2 - c.d2 : ℕ) : ℤ) -
              (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℤ) * (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℤ) else 0)) * mDen : ℚ) ≤
            (c.unNum : ℚ) := by
          exact_mod_cast (by simpa [decide_eq_true_eq] using hb :
            (c.vx : ℤ) * rankDiffNum 2 c.m c.s k0 +
            (max (0 : ℤ) ((c.ua : ℤ) - (c.vf1 : ℤ) * ((2 * k0 - 1 : ℕ) : ℤ) - (c.vf2 : ℤ) * ((2 * k0 - 2 : ℕ) : ℤ)) -
              (c.vlc1 : ℤ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℤ) -
              (c.vlc2 : ℤ) * ((2 * k0 - 2 - c.d2 : ℕ) : ℤ) -
              (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℤ) * (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℤ) else 0)) * mDen ≤ c.unNum)
        push_cast [Int.cast_max] at hZ
        split_ifs at hZ ⊢ <;> linarith
      rw [← hrk_eq k0]
      have hdiv := div_le_div_of_nonneg_right hQ hmDenQ.le
      rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
      linarith
    intro k0 α hα
    have hα_max : (c.ua : ℚ) * α - (c.vf1 : ℚ) * (α * ((2 * k0 - 1 : ℕ) : ℚ)) - (c.vf2 : ℚ) * (α * ((2 * k0 - 2 : ℕ) : ℚ)) ≤
        max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ) - (c.vf2 : ℚ) * ((2 * k0 - 2 : ℕ) : ℚ)) := by
      rcases hα with rfl | rfl
      · simp only [mul_zero, zero_mul, sub_zero, le_max_left]
      · simp only [mul_one, one_mul, le_max_right]
    by_cases hk0 : k0 ≤ K0
    · linarith [hpt_le k0 hk0]
    · have hgt : K0 ≤ k0 := by omega
      have hbase := hpt_le K0 le_rfl
      have hmax_mono : max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ) - (c.vf2 : ℚ) * ((2 * k0 - 2 : ℕ) : ℚ)) ≤
          max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * K0 - 1 : ℕ) : ℚ) - (c.vf2 : ℚ) * ((2 * K0 - 2 : ℕ) : ℚ)) := by
        apply max_le (le_max_left _ _)
        refine le_trans ?_ (le_max_right _ _)
        have h1 : ((2 * K0 - 1 : ℕ) : ℚ) ≤ ((2 * k0 - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * K0 - 1 ≤ 2 * k0 - 1)
        have h2 : ((2 * K0 - 2 : ℕ) : ℚ) ≤ ((2 * k0 - 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * K0 - 2 ≤ 2 * k0 - 2)
        have hm1 := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ (c.vf1 : ℚ) by positivity)
        have hm2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ (c.vf2 : ℚ) by positivity)
        linarith only [hm1, hm2]
      have htail_rk := rankDiffQ_le_linear_tail 2 c.m c.s K0 k0 (by dsimp [K0]; omega) hgt
      have hslZ := decide_eq_true_eq.mp hslope
      have hslQ : (c.vx : ℚ) * (rankDiffQ 2 c.m c.s K0 - rankDiffQ 2 c.m c.s (K0 - 1)) ≤
          2 * (c.vlc1 : ℚ) + 2 * (c.vlc2 : ℚ) +
          (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then 2 * ((c.d1 : ℚ) + (c.d2 : ℚ)) * (c.vres : ℚ) else 0) := by
        have h1 : ((c.vx : ℚ) * ((rankDiffNum 2 c.m c.s K0 : ℚ) - (rankDiffNum 2 c.m c.s (K0 - 1) : ℚ))) ≤
            (2 * (c.vlc1 : ℚ) + 2 * (c.vlc2 : ℚ) +
              (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then 2 * ((c.d1 : ℚ) + (c.d2 : ℚ)) * (c.vres : ℚ) else 0)) * (mDen : ℚ) := by
          have hZ : ((c.vx : ℤ) * (rankDiffNum 2 c.m c.s K0 - rankDiffNum 2 c.m c.s (K0 - 1)) : ℚ) ≤
              ((2 * (c.vlc1 : ℤ) + 2 * (c.vlc2 : ℤ) +
                if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then 2 * ((c.d1 : ℤ) + (c.d2 : ℤ)) * (c.vres : ℤ) else 0) * mDen : ℚ) := by
            exact_mod_cast (by simpa [decide_eq_true_eq] using hslZ)
          push_cast at hZ
          split_ifs at hZ ⊢ <;> linarith
        have h2 := div_le_div_of_nonneg_right h1 hmDenQ.le
        rw [mul_div_cancel_right₀ _ hmDenQ.ne'] at h2
        have h3 : (c.vx : ℚ) * ((rankDiffNum 2 c.m c.s K0 : ℚ) - (rankDiffNum 2 c.m c.s (K0 - 1) : ℚ)) / (mDen : ℚ) =
            (c.vx : ℚ) * (rankDiffQ 2 c.m c.s K0 - rankDiffQ 2 c.m c.s (K0 - 1)) := by
          rw [mul_sub, sub_div, mul_div_assoc, mul_div_assoc, hrk_eq K0, hrk_eq (K0 - 1), ← mul_sub]
        linarith
      have hlc1_t : ((2 * K0 - 1 - c.d1 : ℕ) : ℚ) + 2 * ((k0 - K0 : ℕ) : ℚ) ≤ ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) := by
        exact_mod_cast (by dsimp [K0] at *; omega : (2 * K0 - 1 - c.d1) + 2 * (k0 - K0) ≤ 2 * k0 - 1 - c.d1)
      have hlc2_t : ((2 * K0 - 2 - c.d2 : ℕ) : ℚ) + 2 * ((k0 - K0 : ℕ) : ℚ) ≤ ((2 * k0 - 2 - c.d2 : ℕ) : ℚ) := by
        exact_mod_cast (by dsimp [K0] at *; omega : (2 * K0 - 2 - c.d2) + 2 * (k0 - K0) ≤ 2 * k0 - 2 - c.d2)
      have hres_t : (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then
          (c.vres : ℚ) * (resOrdExact c.d1 (2 * K0 - 1) c.d2 (2 * K0 - 2) : ℚ) +
          2 * ((c.d1 : ℚ) + (c.d2 : ℚ)) * (c.vres : ℚ) * ((k0 - K0 : ℕ) : ℚ) else 0) ≤
          (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℚ) * (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℚ) else 0) := by
        split_ifs with hr
        · have hre : resOrdExact c.d1 (2 * K0 - 1) c.d2 (2 * K0 - 2) + 2 * (c.d1 + c.d2) * (k0 - K0) ≤
              resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) := by
            unfold resOrdExact
            have hd1ne : c.d1 ≠ 0 := by omega
            have hd2ne : c.d2 ≠ 0 := by omega
            simp only [hd1ne, hd2ne, ↓reduceIte]
            have hza : c.d1 - (2 * K0 - 1) = 0 := by dsimp [K0]; omega
            have hzb : c.d2 - (2 * K0 - 2) = 0 := by dsimp [K0]; omega
            have hzc : c.d1 - (2 * k0 - 1) = 0 := by dsimp [K0] at hgt; omega
            have hzd : c.d2 - (2 * k0 - 2) = 0 := by dsimp [K0] at hgt; omega
            rw [hza, hzb, hzc, hzd, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
            have hK1 : c.d1 ≤ 2 * K0 - 2 := by dsimp [K0]; omega
            have hK2 : c.d2 ≤ 2 * K0 - 2 := by dsimp [K0]; omega
            have hk1 : c.d1 ≤ 2 * k0 - 2 := by omega
            have hk2 : c.d2 ≤ 2 * k0 - 2 := by omega
            have hle1 : c.d1 * c.d2 ≤ c.d2 * (2 * K0 - 1) + c.d1 * (2 * K0 - 2) := by nlinarith only [hK1, hK2]
            have hle2 : c.d1 * c.d2 ≤ c.d2 * (2 * k0 - 1) + c.d1 * (2 * k0 - 2) := by nlinarith only [hk1, hk2]
            have hK0_le : K0 ≤ k0 := hgt
            zify [hle1, hle2, hK0_le, show 1 ≤ 2 * K0 by dsimp [K0]; omega,
              show 1 ≤ 2 * k0 by dsimp [K0] at hgt; omega,
              show 2 ≤ 2 * K0 by dsimp [K0]; omega, show 2 ≤ 2 * k0 by dsimp [K0] at hgt; omega]
            ring_nf; linarith
          have hreQ : (resOrdExact c.d1 (2 * K0 - 1) c.d2 (2 * K0 - 2) : ℚ) +
              2 * ((c.d1 : ℚ) + (c.d2 : ℚ)) * ((k0 - K0 : ℕ) : ℚ) ≤
              (resOrdExact c.d1 (2 * k0 - 1) c.d2 (2 * k0 - 2) : ℚ) := by exact_mod_cast hre
          have hm := mul_le_mul_of_nonneg_left hreQ (show (0 : ℚ) ≤ (c.vres : ℚ) by positivity)
          linarith only [hm]
        · exact le_rfl
      have hstep_nn : (0 : ℚ) ≤ ((k0 - K0 : ℕ) : ℚ) := by positivity
      have hvx_nn : (0 : ℚ) ≤ (c.vx : ℚ) := by positivity
      have hvlc1_nn : (0 : ℚ) ≤ (c.vlc1 : ℚ) := by positivity
      have hvlc2_nn : (0 : ℚ) ≤ (c.vlc2 : ℚ) := by positivity
      have hrk_mul := mul_le_mul_of_nonneg_left htail_rk hvx_nn
      have hsl_mul := mul_le_mul_of_nonneg_right hslQ hstep_nn
      have hlc1_mul := mul_le_mul_of_nonneg_left hlc1_t hvlc1_nn
      have hlc2_mul := mul_le_mul_of_nonneg_left hlc2_t hvlc2_nn
      split_ifs at hbase hres_t hsl_mul ⊢ <;>
        linarith only [hα_max, hbase, hmax_mono, hrk_mul, hsl_mul, hlc1_mul, hlc2_mul, hres_t]
  -- Sum over i : Idx and divide by N!
  let L (x : ℚ) : ℚ :=
    (c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((A : ℚ) / (N : ℚ)) +
    (c.vf1 : ℚ) * (((x - 1) * (wY : ℚ) + 1) / (N : ℚ)) +
    (c.vf2 : ℚ) * (((x - 2) * (wY : ℚ) + 2) / (N : ℚ)) +
    (c.vlc1 : ℚ) * (((x - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1) / (N : ℚ)) +
    (c.vlc2 : ℚ) * (((x - 2 - (c.d2 : ℚ)) * (wY : ℚ) + 2) / (N : ℚ)) +
    (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then
      (c.vres : ℚ) * ((((c.d2 : ℚ) * (x - 1) + (c.d1 : ℚ) * (x - 2) - (c.d1 : ℚ) * (c.d2 : ℚ)) * (wY : ℚ) +
        ((c.d2 : ℚ) + 2 * (c.d1 : ℚ))) / (N : ℚ))
     else 0)
  have hsum_all : (c.vx : ℚ) * ((∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ)) ≤ L cVal := by
    have hpt_i : ∀ i : Idx,
        (c.vx : ℚ) * rankDiffQ 2 c.m c.s (k i) + (c.ua : ℚ) * (if i ∈ Az then (1 : ℚ) else 0) ≤
        (c.unNum : ℚ) / (mDen : ℚ) +
        (c.vf1 : ℚ) * ((if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 1 : ℕ) : ℚ)) +
        (c.vf2 : ℚ) * ((if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 2 : ℕ) : ℚ)) +
        (c.vlc1 : ℚ) * ((2 * k i - 1 - c.d1 : ℕ) : ℚ) + (c.vlc2 : ℚ) * ((2 * k i - 2 - c.d2 : ℕ) : ℚ) +
        (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then (c.vres : ℚ) * (resOrdExact c.d1 (2 * k i - 1) c.d2 (2 * k i - 2) : ℚ) else 0) :=
      fun i => hpt_all (k i) (if i ∈ Az then 1 else 0) (by split_ifs <;> simp)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt_i i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcardIdx] at hsum
    have hAz_sum : (∑ i : Idx, if i ∈ Az then (1 : ℚ) else 0) = (Az.card : ℚ) := by simp [Finset.sum_ite_mem]
    have hf1_sum : (∑ i : Idx, (if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 1 : ℕ) : ℚ)) =
        ∑ i ∈ Az, ((2 * k i - 1 : ℕ) : ℚ) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    have hf2_sum : (∑ i : Idx, (if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 2 : ℕ) : ℚ)) =
        ∑ i ∈ Az, ((2 * k i - 2 : ℕ) : ℚ) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hAz_sum, hf1_sum, hf2_sum] at hsum
    have hAzQ : (A : ℚ) ≤ (Az.card : ℚ) := by exact_mod_cast hAz
    have hres_sum : (∑ i : Idx, if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then
          (c.vres : ℚ) * (resOrdExact c.d1 (2 * k i - 1) c.d2 (2 * k i - 2) : ℚ) else 0) ≤
        (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then
          (c.vres : ℚ) * (((c.d2 : ℚ) * (cVal - 1) + (c.d1 : ℚ) * (cVal - 2) - (c.d1 : ℚ) * (c.d2 : ℚ)) * (wY : ℚ) +
            ((c.d2 : ℚ) + 2 * (c.d1 : ℚ))) else 0) := by
      split_ifs with hr
      · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hres hr) (by positivity)
      · simp
    have hcomb : (c.vx : ℚ) * (∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) ≤ (N : ℚ) * L cVal := by
      have hNL : (N : ℚ) * L cVal =
          (N : ℚ) * ((c.unNum : ℚ) / (mDen : ℚ)) - (c.ua : ℚ) * (A : ℚ) +
          (c.vf1 : ℚ) * ((cVal - 1) * (wY : ℚ) + 1) +
          (c.vf2 : ℚ) * ((cVal - 2) * (wY : ℚ) + 2) +
          (c.vlc1 : ℚ) * ((cVal - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1) +
          (c.vlc2 : ℚ) * ((cVal - 2 - (c.d2 : ℚ)) * (wY : ℚ) + 2) +
          (if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then
            (c.vres : ℚ) * (((c.d2 : ℚ) * (cVal - 1) + (c.d1 : ℚ) * (cVal - 2) - (c.d1 : ℚ) * (c.d2 : ℚ)) * (wY : ℚ) +
              ((c.d2 : ℚ) + 2 * (c.d1 : ℚ))) else 0) := by
        dsimp only [L]; split_ifs <;> (field_simp [hNQ.ne']; try ring)
      rw [hNL]
      have h1 := mul_le_mul_of_nonneg_left hAzQ (show (0 : ℚ) ≤ (c.ua : ℚ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hf1 (show (0 : ℚ) ≤ (c.vf1 : ℚ) by positivity)
      have h3 := mul_le_mul_of_nonneg_left hf2 (show (0 : ℚ) ≤ (c.vf2 : ℚ) by positivity)
      have h4 := mul_le_mul_of_nonneg_left hlc1 (show (0 : ℚ) ≤ (c.vlc1 : ℚ) by positivity)
      have h5 := mul_le_mul_of_nonneg_left hlc2 (show (0 : ℚ) ≤ (c.vlc2 : ℚ) by positivity)
      linarith
    rw [← mul_div_assoc, div_le_iff₀' hNQ]
    exact hcomb
  have hL_affine : ∀ (x y t : ℚ), L ((1 - t) * x + t * y) = (1 - t) * L x + t * L y := by
    intro x y t; dsimp only [L]; split_ifs <;> ring
  set t : ℚ := (cVal - (c.cLoNum : ℚ) / (c.cLoDen : ℚ)) /
      ((c.cHiNum : ℚ) / (c.cHiDen : ℚ) - (c.cLoNum : ℚ) / (c.cLoDen : ℚ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hcltQ).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hcltQ)).mpr (sub_le_sub_right hhi _)
  have hcVal_eq : cVal = (1 - t) * ((c.cLoNum : ℚ) / (c.cLoDen : ℚ)) + t * ((c.cHiNum : ℚ) / (c.cHiDen : ℚ)) :=
    linear_interp_eq hcltQ
  have hL_ep : ∀ (cNum cDen : ℕ) (hcD : 0 < cDen), checkT2Endpoint c cNum cDen = true →
      (c.m = 0 → L ((cNum : ℚ) / (cDen : ℚ)) < 0) ∧
      (0 < c.m → L ((cNum : ℚ) / (cDen : ℚ)) - (c.vx : ℚ) * vquotLbQ 2 c.m c.s ((cNum : ℚ) / (cDen : ℚ)) <
        -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ))) := by
    intro cNum cDen hcD hep
    have hcDQ : (0 : ℚ) < (cDen : ℚ) := by exact_mod_cast hcD
    have hwYQ : (0 : ℚ) < (wY : ℚ) := by norm_num [wY, D]
    unfold checkT2Endpoint at hep; dsimp only at hep
    set linZ : ℤ :=
      -(c.ua : ℤ) * (A : ℤ) * (cDen : ℤ) +
      (c.vf1 : ℤ) * (((cNum : ℤ) - (cDen : ℤ)) * (wY : ℤ) + (cDen : ℤ)) +
      (c.vf2 : ℤ) * (((cNum : ℤ) - 2 * (cDen : ℤ)) * (wY : ℤ) + 2 * (cDen : ℤ)) +
      (c.vlc1 : ℤ) * (((cNum : ℤ) - (1 + (c.d1 : ℤ)) * (cDen : ℤ)) * (wY : ℤ) + (cDen : ℤ)) +
      (c.vlc2 : ℤ) * (((cNum : ℤ) - (2 + (c.d2 : ℤ)) * (cDen : ℤ)) * (wY : ℤ) + 2 * (cDen : ℤ)) +
      if 1 ≤ c.d1 ∧ 2 ≤ c.d2 then
        (c.vres : ℤ) * (((c.d2 : ℤ) * ((cNum : ℤ) - (cDen : ℤ)) + (c.d1 : ℤ) * ((cNum : ℤ) - 2 * (cDen : ℤ)) -
          (c.d1 : ℤ) * (c.d2 : ℤ) * (cDen : ℤ)) * (wY : ℤ) + ((c.d2 : ℤ) + 2 * (c.d1 : ℤ)) * (cDen : ℤ))
      else 0
    have hL_eq : L ((cNum : ℚ) / (cDen : ℚ)) =
        ((c.unNum : ℚ) * (N : ℚ) * (cDen : ℚ) + (linZ : ℚ) * (mDen : ℚ)) / ((N : ℚ) * (mDen : ℚ) * (cDen : ℚ)) := by
      dsimp only [L, linZ]
      split_ifs <;> (push_cast; field_simp [hNQ.ne', hmDenQ.ne', hcDQ.ne']; ring)
    constructor
    · intro hm0
      have hm0b : (c.m == 0) = true := beq_iff_eq.mpr hm0
      rw [if_pos hm0b] at hep
      have hZ : c.unNum * (N : ℤ) * (cDen : ℤ) + linZ < 0 := by
        simpa [linZ, decide_eq_true_eq] using decide_eq_true_eq.mp hep
      have hm1 : (mDen : ℚ) = 1 := by dsimp [mDen]; simp [hm0b]
      rw [hL_eq, hm1, mul_one, mul_one]
      exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
    · intro hmpos
      have hm0b : (c.m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hmpos)
      rw [if_neg (by simp [hm0b])] at hep
      have hδD : 0 < c.δDen := by by_contra h; simp [Nat.ne_of_gt hmpos, show c.δDen = 0 by omega] at h4
      have hδDQ : (0 : ℚ) < (c.δDen : ℚ) := by exact_mod_cast hδD
      have hZ := decide_eq_true_eq.mp hep
      have hv := vquotNum_div_eq 2 c.m c.s hmpos cNum cDen (by exact_mod_cast hcD)
      simp only [Int.cast_natCast] at hv
      have hmDen_eq : (mDen : ℚ) = (c.m : ℚ) * (c.m : ℚ) := by dsimp [mDen]; simp [hm0b]
      have hvD_eq : (vquotDen c.m cDen : ℚ) = (N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ) := by
        unfold vquotDen; rw [hmDen_eq]; push_cast; ring
      have hsub_eq : L ((cNum : ℚ) / (cDen : ℚ)) - (c.vx : ℚ) * vquotLbQ 2 c.m c.s ((cNum : ℚ) / (cDen : ℚ)) =
          (((c.unNum : ℚ) * (N : ℚ) * (cDen : ℚ) + (linZ : ℚ) * (mDen : ℚ)) * (8 * (wY : ℚ) * (cDen : ℚ)) -
            (c.vx : ℚ) * (vquotNum 2 c.m c.s cNum cDen : ℚ)) /
          ((N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ)) := by
        rw [hL_eq, ← hv, hvD_eq]; field_simp [hNQ.ne', hmDenQ.ne', hcDQ.ne', hwYQ.ne']
      rw [hsub_eq]
      have hDpos : (0 : ℚ) < (N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ) := by positivity
      rw [show -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) = -((c.vx : ℚ) * (c.δNum : ℚ)) / (c.δDen : ℚ) by ring]
      rw [div_lt_div_iff₀ hDpos hδDQ]
      have hQ : (((c.unNum : ℤ) * (N : ℤ) * (cDen : ℤ) + linZ * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
          (c.vx : ℤ) * vquotNum 2 c.m c.s cNum cDen : ℚ) * (c.δDen : ℚ) <
          -((c.vx : ℚ) * (c.δNum : ℚ) * ((N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ))) := by
        have hZ' : ((c.unNum * (N : ℤ) * (cDen : ℤ) + linZ * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
            (c.vx : ℤ) * vquotNum 2 c.m c.s cNum cDen) * (c.δDen : ℤ) <
            -((c.vx : ℤ) * (c.δNum : ℤ) * ((N : ℤ) * mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * (cDen : ℤ))) := by
          simpa [linZ, mDen, hm0b, decide_eq_true_eq] using hZ
        exact_mod_cast hZ'
      push_cast at hQ; linarith
  have hLo := hL_ep c.cLoNum c.cLoDen hcLoD hepLo
  have hHi := hL_ep c.cHiNum c.cHiDen hcHiD hepHi
  constructor
  · intro hm0
    have hvx0 : c.vx = 0 := by by_contra hne; simp [hm0, hne] at h3
    have hL_lt : L cVal < 0 := by rw [hcVal_eq, hL_affine]; exact convex_comb_lt ht0 ht1 (hLo.1 hm0) (hHi.1 hm0)
    have h0le : (0 : ℚ) ≤ L cVal := by simpa [hvx0] using hsum_all
    linarith
  · intro hmpos
    have hm0b : (c.m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hmpos)
    have hvxpos : 0 < c.vx := by by_contra h; simp [Nat.ne_of_gt hmpos, show c.vx = 0 by omega] at h4
    have hvxQ : (0 : ℚ) < (c.vx : ℚ) := by exact_mod_cast hvxpos
    have hsec := vquotLbQ_ge_secant 2 c.m c.s hmpos hlo hhi hcltQ
    have hL_lt : L cVal - (c.vx : ℚ) * vquotLbQ 2 c.m c.s cVal < -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) := by
      have hlin : (1 - t) * (L ((c.cLoNum : ℚ) / (c.cLoDen : ℚ)) - (c.vx : ℚ) * vquotLbQ 2 c.m c.s ((c.cLoNum : ℚ) / (c.cLoDen : ℚ))) +
          t * (L ((c.cHiNum : ℚ) / (c.cHiDen : ℚ)) - (c.vx : ℚ) * vquotLbQ 2 c.m c.s ((c.cHiNum : ℚ) / (c.cHiDen : ℚ))) <
          -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) :=
        convex_comb_lt ht0 ht1 (hLo.2 hmpos) (hHi.2 hmpos)
      have hL_c : L cVal = (1 - t) * L ((c.cLoNum : ℚ) / (c.cLoDen : ℚ)) + t * L ((c.cHiNum : ℚ) / (c.cHiDen : ℚ)) := by
        rw [← hL_affine, ← hcVal_eq]
      have hsec_m := mul_le_mul_of_nonneg_left hsec hvxQ.le
      linarith only [hlin, hL_c, hsec_m]
    rw [if_neg (by simp [hm0b])] at hcap
    refine ⟨?_, hcap⟩
    have h1 : (c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) <
        (c.vx : ℚ) * (vquotLbQ 2 c.m c.s cVal - (∑ i : Idx, rankDiffQ 2 c.m c.s (k i)) / (N : ℚ)) := by
      linarith only [hL_lt, hsum_all]
    exact lt_of_mul_lt_mul_left h1 hvxQ.le



end ProximityPrize.SubmissionBinaryLower.B6410PointSurplus
