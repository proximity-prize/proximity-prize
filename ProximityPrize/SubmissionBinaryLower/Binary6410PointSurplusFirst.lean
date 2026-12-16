-- Check the largest proofs in sequence.
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410
import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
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

private def pointEnabled (d m s : ℕ) := enabled d m s || decide (d=2 ∧ m=170 ∧ s=12)

def vquotLbQ (d m s : ℕ) (c : ℚ) : ℚ :=
  if pointEnabled d m s then
    let W := 2*A*m-1
    ((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-c*wY))/((N:ℚ)*m*m)
  else B6402ProfileSecant.vquotLbQ (2*A*m-1) d m s c

def vquotNum (d m s : ℕ) (cNum cDen : ℤ) : ℤ :=
  if pointEnabled d m s then
    let W := 2*A*m-1
    (varsKerDExact wY W s:ℤ)*(8*(wY:ℤ)*cDen*cDen)-
      upperSafeNum wY W (s-d) ((W:ℤ)*cDen-cNum*wY) cDen
  else
    let W := 2*A*m-1
    (varsKerDExact wY W s:ℤ)*(8*(wY:ℤ)*cDen*cDen)-
      B6407IntFarkas.varsKerDUpperNum wY (s-d) ((W:ℤ)*cDen-cNum*wY) cDen

theorem vquotLbQ_ge_secant (d m s : ℕ) (hm : 0< m) {lo hi c : ℚ}
    (hlo : lo≤ c) (hhi : c≤ hi) (hlt : lo< hi) :
    let t := (c-lo)/(hi-lo)
    (1-t)*vquotLbQ d m s lo+t*vquotLbQ d m s hi ≤ vquotLbQ d m s c := by
  intro t
  unfold vquotLbQ
  split_ifs
  · let W := 2*A*m-1
    let D : ℚ := (N:ℚ)*m*m
    have npos : (0:ℚ)< N := by decide
    have mpos : (0:ℚ)< m := by exact_mod_cast hm
    have dpos : 0< D := by dsimp [D]; positivity
    have hden : 0< hi-lo := sub_pos.mpr hlt
    have ht0 : 0≤ t := div_nonneg (sub_nonneg.mpr hlo) hden.le
    have ht1 : t≤1 := (div_le_one hden).mpr (sub_le_sub_right hhi lo)
    have hx : c=(1-t)*lo+t*hi := by dsimp [t]; field_simp [hden.ne']; ring
    have hW : ((W:ℚ)-c*wY)=(1-t)*((W:ℚ)-lo*wY)+t*((W:ℚ)-hi*wY) := by
      rw [hx]
      ring
    have hconv := upperSafe_convex wY W (s-d) ((W:ℚ)-lo*wY) ((W:ℚ)-hi*wY) t ht0 ht1
    rw [←hW] at hconv
    change (1-t)*(((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-lo*wY))/D)+
      t*(((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-hi*wY))/D)≤_
    rw [show ∀ v l r : ℚ, (1-t)*((v-l)/D)+t*((v-r)/D)=(v-((1-t)*l+t*r))/D from
      fun _ _ _ => by ring]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hconv _) dpos.le
  · exact B6402ProfileSecant.vquotLbQ_ge_secant _ d m s hm hlo hhi hlt

theorem vquotLbQ_le_exact (d m s WF : ℕ) (hm : 0< m) (hW : WF≤2*A*m-1)
    {c : ℚ} (hc : c*wY≤ WF) :
    vquotLbQ d m s c ≤
      ((varsKerDExact wY (2*A*m-1) s-varsKerDExact wY (2*A*m-1-WF) (s-d):ℕ):ℚ)/
        ((N:ℚ)*m*m) := by
  unfold vquotLbQ
  split_ifs
  · let W := 2*A*m-1
    have sub_le : ((W-WF:ℕ):ℚ)≤(W:ℚ)-c*wY := by rw [Nat.cast_sub hW]; linarith only [hc]
    have hup := upper_sound wY W (W-WF) (s-d) ((W:ℚ)-c*wY) (by decide) (Nat.sub_le _ _) sub_le
    have exact_cast : (varsKerDExact wY W s:ℚ)-(varsKerDExact wY (W-WF) (s-d):ℚ) ≤
        ((varsKerDExact wY W s-varsKerDExact wY (W-WF) (s-d):ℕ):ℚ) := by
      by_cases h : varsKerDExact wY (W-WF) (s-d)≤ varsKerDExact wY W s
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
        exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)
    exact div_le_div_of_nonneg_right ((sub_le_sub_left (hup.trans (le_max_right (1:ℚ) _)) _).trans exact_cast) (by positivity)
  · have h := B6402ProfileSecant.vquotLbQ_le_exact _ d m s WF hm hW hc
    exact h.trans (div_le_div_of_nonneg_right (by
      by_cases h : varsKerDExact wY (2*A*m-1-WF) (s-d) ≤ varsKerDExact wY (2*A*m-1) s
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
        exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)) (by positivity))

theorem vquotNum_div_eq (d m s : ℕ) (hm : 0< m) (cNum cDen : ℤ) (hDen : 0< cDen) :
    (vquotNum d m s cNum cDen:ℚ)/(B6407IntFarkas.vquotDen m cDen:ℚ)=
      vquotLbQ d m s ((cNum:ℚ)/cDen) := by
  unfold vquotNum vquotLbQ
  split_ifs
  · unfold B6407IntFarkas.vquotDen
    dsimp only
    let W := 2*A*m-1
    have den : (0:ℚ)< cDen := by exact_mod_cast hDen
    have wm : (0:ℚ)< wY := by decide
    have nm : (0:ℚ)< N := by decide
    have mm : (0:ℚ)< m := by exact_mod_cast hm
    have hz : (W:ℚ)-(cNum:ℚ)/cDen*wY =
        ((((W:ℤ)*cDen-cNum*wY:ℤ):ℚ))/cDen := by
      push_cast
      field_simp [den.ne']
    change _=((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-(cNum:ℚ)/cDen*wY))/_
    rw [hz,←upperSafeNum_eq wY W (s-d) _ cDen (by decide) hDen]
    push_cast
    field_simp [den.ne',wm.ne',nm.ne',mm.ne']
    ring
  · unfold B6407IntFarkas.vquotDen B6402ProfileSecant.vquotLbQ
    dsimp only
    let W := 2*A*m-1
    have den : (0:ℚ)< cDen := by exact_mod_cast hDen
    have wm : (0:ℚ)< wY := by decide
    have nm : (0:ℚ)< N := by decide
    have mm : (0:ℚ)< m := by exact_mod_cast hm
    have hz : (W:ℚ)-(cNum:ℚ)/cDen*wY =
        ((((W:ℤ)*cDen-cNum*wY:ℤ):ℚ))/cDen := by
      push_cast
      field_simp [den.ne']
    change _=((varsKerDExact wY W s:ℚ)-varsKerDUpperQ wY ((W:ℚ)-(cNum:ℚ)/cDen*wY) (s-d))/_
    rw [hz,←B6407IntFarkas.varsKerDUpperNum_eq wY (s-d) (by decide) _ _ hDen]
    push_cast
    field_simp [den.ne',wm.ne',nm.ne',mm.ne']
    ring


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
    split_ifs
    · apply div_le_div_of_nonneg_right _ hNm2.le
      rw [Nat.cast_sub hv_ge1,Nat.cast_one]
      unfold B6407SharpQuotient.upperSafe
      linarith only [le_max_left (1:ℚ)
        (B6407SharpQuotient.upper wY (2*A*m-1) (s-d) (((2*A*m-1:ℕ):ℚ)-c*wY))]
    · unfold B6402ProfileSecant.vquotLbQ
      apply div_le_div_of_nonneg_right _ hNm2.le
      rw [Nat.cast_sub hv_ge1,Nat.cast_one]
      linarith only [h1_le]


/-- The resultant degree and an upper bound on the auxiliary coefficient height. -/
def interpolationWeight (m : ℕ) : ℕ := 2 * A * m - 1

def resultantDegree (d m s cHiNum cHiDen : ℕ) : ℕ :=
  (d * interpolationWeight m + s * (ceilDivNat (cHiNum * wY) cHiDen - d * (wY - 1))) / wY

def auxiliaryHeight (d m s cHiNum cHiDen δNum δDen q : ℕ) : ℕ :=
  let W := interpolationWeight m
  let V := varsKerDExact wY W s -
    varsKerDExact wY (W - ceilDivNat (cHiNum * wY) cHiDen) (s - d)
  max (349 + q * (W / wY))
    ⌈(((rankKerD m (s - d) : ℚ) * 349 + (q : ℚ) * (W / wY : ℕ) * V / (N : ℚ)) /
        ((m : ℚ) * m * ((δNum : ℚ) / δDen))) + 1⌉₊

def priceLimit (d : ℕ) : ℕ :=
  if d = 1 then 1199999999999980000 else 4999990000000000000

def checkPrice (d m s cHiNum cHiDen δNum δDen q : ℕ) : Bool :=
  let height := d * auxiliaryHeight d m s cHiNum cHiDen δNum δDen q + s * 349
  decide (max (height : ℚ)
    (B6410ArkLib.arklibBoundPowQ q (resultantDegree d m s cHiNum cHiDen) height)
      ≤ (priceLimit d : ℚ) ∧ resultantDegree d m s cHiNum cHiDen ≤ 1_500_000_000_000)

/-- Pure-`Int` endpoint check for Table 1 at `c = cNum / cDen`:
Verifies `un_req - ua * A/N + vf1 * ((c-1)*wY + 1)/N + vlc1 * ((c-1-d1)*wY + 1)/N +
  (if d1 ≥ 2 then vres * ((d1*c + dp*(c-1-d1))*wY + dp)/N else 0) - vx * vquotLbQ(1, m, s, c)
  ≤ -vx * δNum / δDen` (strict `< 0` when `m = 0`). -/
def checkT1Endpoint (c : T1Cert) (cNum cDen : ℕ) : Bool :=
  let dp : ℕ := max c.d0Eff (c.d1 + 1)
  let hasRes : Bool := decide (2 ≤ c.d1)
  let mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
  -- Common denominator without vquot: N * mDen * cDen
  -- Linear numerator over N * cDen (independent of m):
  let cZ : ℤ := (cNum : ℤ)
  let dZ : ℤ := (cDen : ℤ)
  let linNum : ℤ :=
    -(c.ua : ℤ) * (A : ℤ) * dZ +
    (c.vf1 : ℤ) * ((cZ - dZ) * (wY : ℤ) + dZ) +
    (c.vlc1 : ℤ) * ((cZ - (1 + (c.d1 : ℤ)) * dZ) * (wY : ℤ) + dZ) +
    if hasRes then
      (c.vres : ℤ) * (((c.d1 : ℤ) * cZ + (dp : ℤ) * (cZ - (1 + (c.d1 : ℤ)) * dZ)) * (wY : ℤ) + (dp : ℤ) * dZ)
    else 0
  if c.m == 0 then
    -- mDen = 1, vx = 0: check unNum * N * cDen + linNum < 0
    c.unNum * (N : ℤ) * dZ + linNum < 0
  else
    -- vquotLbQ = vN / (N * mDen * 8 * wY * cDen^2)
    let vN : ℤ := vquotNum 1 c.m c.s cZ dZ
    let scale : ℤ := 8 * (wY : ℤ) * dZ
    -- objNum over D = N * mDen * 8 * wY * dZ^2:
    let objNum : ℤ :=
      (c.unNum * (N : ℤ) * dZ + linNum * mDen) * scale - (c.vx : ℤ) * vN
    let D : ℤ := (N : ℤ) * mDen * scale * dZ
    -- Strict: objNum * δDen < -(vx * δNum) * D
    objNum * (c.δDen : ℤ) < -((c.vx : ℤ) * (c.δNum : ℤ) * D)

def checkT1Cert (c : T1Cert) : Bool :=
  if c.cLoDen == 0 || c.cHiDen == 0 then false
  else if !decide ((c.cLoNum : ℤ) * (c.cHiDen : ℤ) < (c.cHiNum : ℤ) * (c.cLoDen : ℤ)) then false
  else if c.m == 0 && c.vx != 0 then false
  else if c.m != 0 && (c.s < 1 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
  else
    let dp : ℕ := max c.d0Eff (c.d1 + 1)
    let K0 : ℕ := dp + 3
    let hasRes : Bool := decide (2 ≤ c.d1)
    let mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
    -- Slope check: -vx * (rks[K0] - rks[K0-1]) + 2*vlc1 + (if hasRes then 2*(d1+dp)*vres else 0) ≥ 0
    let slopeNum : ℤ := rankDiffNum 1 c.m c.s K0 - rankDiffNum 1 c.m c.s (K0 - 1)
    let slopeOk : Bool :=
      (c.vx : ℤ) * slopeNum ≤
        (2 * (c.vlc1 : ℤ) + if hasRes then 2 * ((c.d1 : ℤ) + (dp : ℤ)) * (c.vres : ℤ) else 0) * mDen
    -- Pointwise check for all k ∈ 0..K0:
    let ptOk : Bool :=
      (List.range (K0 + 1)).all fun k =>
        let rkN : ℤ := rankDiffNum 1 c.m c.s k
        let h1 : ℤ := max 0 ((c.ua : ℤ) - (c.vf1 : ℤ) * ((2 * k - 1 : ℕ) : ℤ))
        let resTerm : ℤ := if hasRes then (c.vres : ℤ) * (resYKerD1Fn c.d1 c.d0Eff k : ℤ) else 0
        let lhs : ℤ :=
          (c.vx : ℤ) * rkN + (h1 - (c.vlc1 : ℤ) * ((2 * k - 1 - c.d1 : ℕ) : ℤ) - resTerm) * mDen
        lhs ≤ c.unNum
    let epOk : Bool :=
      checkT1Endpoint c c.cLoNum c.cLoDen && checkT1Endpoint c c.cHiNum c.cHiDen
    let capOk : Bool :=
      if c.m == 0 then true
      else
        checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 &&
        (!c.hasCap2 || checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2)
    slopeOk && ptOk && epOk && capOk

/-- Soundness of `checkT1Cert`: for ANY point-order profile `k : Idx → ℕ` and bad set `Az ⊆ univ`
with `A ≤ Az.card` satisfying the three Table 1 algebraic sum bounds at `c ∈ [cLo, cHi]`:
- if `c.m = 0`, derives `False`;
- if `0 < c.m`, proves exact quotient-interpolation surplus `> δNum / δDen` and the resultant price bound. -/
theorem checkT1Cert_sound (c : T1Cert) (hchk : checkT1Cert c = true)
    (cVal : ℚ) (hlo : (c.cLoNum : ℚ) / (c.cLoDen : ℚ) ≤ cVal)
    (hhi : cVal ≤ (c.cHiNum : ℚ) / (c.cHiDen : ℚ))
    (Az : Finset Idx) (hAz : A ≤ Az.card)
    (k : Idx → ℕ)
    (hf1 : (∑ i ∈ Az, ((2 * k i - 1 : ℕ) : ℚ)) ≤ (cVal - 1) * (wY : ℚ) + 1)
    (hlc1 : (∑ i : Idx, ((2 * k i - 1 - c.d1 : ℕ) : ℚ)) ≤ (cVal - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1)
    (hres : 2 ≤ c.d1 →
      (∑ i : Idx, (resYKerD1Fn c.d1 c.d0Eff (k i) : ℚ)) ≤
        ((c.d1 : ℚ) * cVal + ((max c.d0Eff (c.d1 + 1) : ℕ) : ℚ) * (cVal - 1 - (c.d1 : ℚ))) * (wY : ℚ) +
          ((max c.d0Eff (c.d1 + 1) : ℕ) : ℚ)) :
    (c.m = 0 → False) ∧
    (0 < c.m →
      (c.δNum : ℚ) / (c.δDen : ℚ) <
        vquotLbQ 1 c.m c.s cVal - (∑ i : Idx, rankDiffQ 1 c.m c.s (k i)) / (N : ℚ) ∧
      checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 = true ∧
      (c.hasCap2 = true → checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2 = true)) := by
  unfold checkT1Cert at hchk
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
  by_cases h4 : (c.m != 0 && (c.s < 1 || c.vx == 0 || c.δNum == 0 || c.δDen == 0)) = true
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
  set dp : ℕ := max c.d0Eff (c.d1 + 1)
  set K0 : ℕ := dp + 3
  set mDen : ℤ := if c.m == 0 then 1 else (c.m : ℤ) * (c.m : ℤ)
  have hmDen_pos : 0 < mDen := by
    dsimp [mDen]; split_ifs with hm0
    · norm_num
    · have : 0 < c.m := Nat.pos_of_ne_zero (fun h => by simp [h] at hm0)
      positivity
  have hmDenQ : (0 : ℚ) < (mDen : ℚ) := by exact_mod_cast hmDen_pos
  have hNQ : (0 : ℚ) < (N : ℚ) := by norm_num [N]
  have hcardIdx : (Fintype.card Idx : ℚ) = (N : ℚ) := by
    have : Fintype.card Idx = N := by rw [BinaryIRSProfile.card_index]; rfl
    exact_mod_cast this
  -- Step 1: Pointwise bound for EVERY k0 : ℕ (both k0 ≤ K0 and k0 > K0)!
  have hrk_eq : ∀ k0 : ℕ, (c.vx : ℚ) * ((rankDiffNum 1 c.m c.s k0 : ℚ) / (mDen : ℚ)) =
      (c.vx : ℚ) * rankDiffQ 1 c.m c.s k0 := by
    intro k0
    by_cases hm0 : c.m = 0
    · have hvx0 : c.vx = 0 := by
        by_contra hne; simp [hm0, hne] at h3
      simp [hvx0]
    · have hmpos : 0 < c.m := Nat.pos_of_ne_zero hm0
      have hmne : (c.m == 0) = false := beq_false_of_ne hm0
      have hmDen_eq : (mDen : ℚ) = (c.m : ℚ) * (c.m : ℚ) := by
        dsimp [mDen]; simp [hmne]
      rw [hmDen_eq, rankDiffNum_div_eq 1 c.m c.s k0 hmpos]
  have hpt_all : ∀ (k0 : ℕ) (α : ℚ), (α = 0 ∨ α = 1) →
      (c.vx : ℚ) * rankDiffQ 1 c.m c.s k0 + (c.ua : ℚ) * α ≤
      (c.unNum : ℚ) / (mDen : ℚ) +
      (c.vf1 : ℚ) * (α * ((2 * k0 - 1 : ℕ) : ℚ)) +
      (c.vlc1 : ℚ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) +
      (if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff k0 : ℚ) else 0) := by
    have hpt_le : ∀ k0 ≤ K0,
        (c.vx : ℚ) * rankDiffQ 1 c.m c.s k0 +
        max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ)) ≤
        (c.unNum : ℚ) / (mDen : ℚ) +
        (c.vlc1 : ℚ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) +
        (if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff k0 : ℚ) else 0) := by
      intro k0 hk0
      have hmem : k0 ∈ List.range (K0 + 1) := List.mem_range.mpr (by omega)
      have hb := decide_eq_true_eq.mp (List.all_eq_true.mp hpt k0 hmem)
      have hQ : ((c.vx : ℚ) * (rankDiffNum 1 c.m c.s k0 : ℚ) +
          (max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ)) -
            (c.vlc1 : ℚ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) -
            (if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff k0 : ℚ) else 0)) * (mDen : ℚ)) ≤
          (c.unNum : ℚ) := by
        have hZ : ((c.vx : ℤ) * rankDiffNum 1 c.m c.s k0 +
            (max (0 : ℤ) ((c.ua : ℤ) - (c.vf1 : ℤ) * ((2 * k0 - 1 : ℕ) : ℤ)) -
              (c.vlc1 : ℤ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℤ) -
              (if 2 ≤ c.d1 then (c.vres : ℤ) * (resYKerD1Fn c.d1 c.d0Eff k0 : ℤ) else 0)) * mDen : ℚ) ≤
            (c.unNum : ℚ) := by
          exact_mod_cast (by simpa [decide_eq_true_eq] using hb :
            (c.vx : ℤ) * rankDiffNum 1 c.m c.s k0 +
            (max (0 : ℤ) ((c.ua : ℤ) - (c.vf1 : ℤ) * ((2 * k0 - 1 : ℕ) : ℤ)) -
              (c.vlc1 : ℤ) * ((2 * k0 - 1 - c.d1 : ℕ) : ℤ) -
              (if 2 ≤ c.d1 then (c.vres : ℤ) * (resYKerD1Fn c.d1 c.d0Eff k0 : ℤ) else 0)) * mDen ≤ c.unNum)
        push_cast [Int.cast_max] at hZ
        split_ifs at hZ ⊢ <;> linarith
      rw [← hrk_eq k0]
      have hdiv := div_le_div_of_nonneg_right hQ hmDenQ.le
      rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hmDenQ.ne'] at hdiv
      linarith
    intro k0 α hα
    have hα_max : (c.ua : ℚ) * α - (c.vf1 : ℚ) * (α * ((2 * k0 - 1 : ℕ) : ℚ)) ≤
        max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ)) := by
      rcases hα with rfl | rfl
      · simp only [mul_zero, zero_mul, sub_zero, le_max_left]
      · simp only [mul_one, one_mul, le_max_right]
    by_cases hk0 : k0 ≤ K0
    · linarith [hpt_le k0 hk0]
    · have hgt : K0 ≤ k0 := by omega
      have hbase := hpt_le K0 le_rfl
      have hmax_mono : max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * k0 - 1 : ℕ) : ℚ)) ≤
          max (0 : ℚ) ((c.ua : ℚ) - (c.vf1 : ℚ) * ((2 * K0 - 1 : ℕ) : ℚ)) := by
        apply max_le (le_max_left _ _)
        refine le_trans ?_ (le_max_right _ _)
        have h1 : ((2 * K0 - 1 : ℕ) : ℚ) ≤ ((2 * k0 - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * K0 - 1 ≤ 2 * k0 - 1)
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ (c.vf1 : ℚ) by positivity)
        linarith only [h2]
      have htail_rk := rankDiffQ_le_linear_tail 1 c.m c.s K0 k0 (by dsimp [K0]; omega) hgt
      have hslZ := decide_eq_true_eq.mp hslope
      have hslQ : (c.vx : ℚ) * (rankDiffQ 1 c.m c.s K0 - rankDiffQ 1 c.m c.s (K0 - 1)) ≤
          2 * (c.vlc1 : ℚ) + (if 2 ≤ c.d1 then 2 * ((c.d1 : ℚ) + (dp : ℚ)) * (c.vres : ℚ) else 0) := by
        have h1 : ((c.vx : ℚ) * ((rankDiffNum 1 c.m c.s K0 : ℚ) - (rankDiffNum 1 c.m c.s (K0 - 1) : ℚ))) ≤
            (2 * (c.vlc1 : ℚ) + (if 2 ≤ c.d1 then 2 * ((c.d1 : ℚ) + (dp : ℚ)) * (c.vres : ℚ) else 0)) * (mDen : ℚ) := by
          have hZ : ((c.vx : ℤ) * (rankDiffNum 1 c.m c.s K0 - rankDiffNum 1 c.m c.s (K0 - 1)) : ℚ) ≤
              ((2 * (c.vlc1 : ℤ) + if 2 ≤ c.d1 then 2 * ((c.d1 : ℤ) + (dp : ℤ)) * (c.vres : ℤ) else 0) * mDen : ℚ) := by
            exact_mod_cast (by simpa [decide_eq_true_eq] using hslZ)
          push_cast at hZ
          split_ifs at hZ ⊢ <;> linarith
        have h2 := div_le_div_of_nonneg_right h1 hmDenQ.le
        rw [mul_div_cancel_right₀ _ hmDenQ.ne'] at h2
        have h3 : (c.vx : ℚ) * ((rankDiffNum 1 c.m c.s K0 : ℚ) - (rankDiffNum 1 c.m c.s (K0 - 1) : ℚ)) / (mDen : ℚ) =
            (c.vx : ℚ) * (rankDiffQ 1 c.m c.s K0 - rankDiffQ 1 c.m c.s (K0 - 1)) := by
          rw [mul_sub, sub_div, mul_div_assoc, mul_div_assoc, hrk_eq K0, hrk_eq (K0 - 1), ← mul_sub]
        linarith
      have hlc1_tail : ((2 * K0 - 1 - c.d1 : ℕ) : ℚ) + 2 * ((k0 - K0 : ℕ) : ℚ) ≤ ((2 * k0 - 1 - c.d1 : ℕ) : ℚ) := by
        have : (2 * K0 - 1 - c.d1) + 2 * (k0 - K0) ≤ 2 * k0 - 1 - c.d1 := by dsimp [K0, dp] at *; omega
        exact_mod_cast this
      have hres_tail : (if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff K0 : ℚ) +
          2 * ((c.d1 : ℚ) + (dp : ℚ)) * (c.vres : ℚ) * ((k0 - K0 : ℕ) : ℚ) else 0) ≤
          (if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff k0 : ℚ) else 0) := by
        split_ifs with hd2
        · have hfn := resYKerD1Fn_ge_tail c.d1 c.d0Eff k0 hd2 hgt
          have hfnQ : (resYKerD1Fn c.d1 c.d0Eff K0 : ℚ) +
              2 * ((c.d1 : ℚ) + (dp : ℚ)) * ((k0 - K0 : ℕ) : ℚ) ≤ (resYKerD1Fn c.d1 c.d0Eff k0 : ℚ) := by
            exact_mod_cast hfn
          have hm := mul_le_mul_of_nonneg_left hfnQ (show (0 : ℚ) ≤ (c.vres : ℚ) by positivity)
          linarith only [hm]
        · exact le_rfl
      have hstep_nn : (0 : ℚ) ≤ ((k0 - K0 : ℕ) : ℚ) := by positivity
      have hvx_nn : (0 : ℚ) ≤ (c.vx : ℚ) := by positivity
      have hvlc1_nn : (0 : ℚ) ≤ (c.vlc1 : ℚ) := by positivity
      have hrk_mul := mul_le_mul_of_nonneg_left htail_rk hvx_nn
      have hsl_mul := mul_le_mul_of_nonneg_right hslQ hstep_nn
      have hlc1_mul := mul_le_mul_of_nonneg_left hlc1_tail hvlc1_nn
      split_ifs at hbase hres_tail hsl_mul ⊢ <;>
        linarith only [hα_max, hbase, hmax_mono, hrk_mul, hsl_mul, hlc1_mul, hres_tail]
  -- Step 2: Sum hpt_all over all i : Idx and divide by N!
  have hsum_all : (c.vx : ℚ) * ((∑ i : Idx, rankDiffQ 1 c.m c.s (k i)) / (N : ℚ)) ≤
      (c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((A : ℚ) / (N : ℚ)) +
      (c.vf1 : ℚ) * (((cVal - 1) * (wY : ℚ) + 1) / (N : ℚ)) +
      (c.vlc1 : ℚ) * (((cVal - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1) / (N : ℚ)) +
      (if 2 ≤ c.d1 then
        (c.vres : ℚ) * ((((c.d1 : ℚ) * cVal + (dp : ℚ) * (cVal - 1 - (c.d1 : ℚ))) * (wY : ℚ) + (dp : ℚ)) / (N : ℚ))
       else 0) := by
    have hpt_i : ∀ i : Idx,
        (c.vx : ℚ) * rankDiffQ 1 c.m c.s (k i) + (c.ua : ℚ) * (if i ∈ Az then (1 : ℚ) else 0) ≤
        (c.unNum : ℚ) / (mDen : ℚ) +
        (c.vf1 : ℚ) * ((if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 1 : ℕ) : ℚ)) +
        (c.vlc1 : ℚ) * ((2 * k i - 1 - c.d1 : ℕ) : ℚ) +
        (if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff (k i) : ℚ) else 0) := fun i =>
      hpt_all (k i) (if i ∈ Az then 1 else 0) (by split_ifs <;> simp)
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt_i i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcardIdx] at hsum
    have hAz_sum : (∑ i : Idx, if i ∈ Az then (1 : ℚ) else 0) = (Az.card : ℚ) := by
      simp [Finset.sum_ite_mem]
    have hf1_sum : (∑ i : Idx, (if i ∈ Az then (1 : ℚ) else 0) * ((2 * k i - 1 : ℕ) : ℚ)) =
        ∑ i ∈ Az, ((2 * k i - 1 : ℕ) : ℚ) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hAz_sum, hf1_sum] at hsum
    have hAzQ : (A : ℚ) ≤ (Az.card : ℚ) := by exact_mod_cast hAz
    have hres_sum : (∑ i : Idx, if 2 ≤ c.d1 then (c.vres : ℚ) * (resYKerD1Fn c.d1 c.d0Eff (k i) : ℚ) else 0) ≤
        (if 2 ≤ c.d1 then (c.vres : ℚ) * (((c.d1 : ℚ) * cVal + (dp : ℚ) * (cVal - 1 - (c.d1 : ℚ))) * (wY : ℚ) + (dp : ℚ)) else 0) := by
      split_ifs with hd2
      · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hres hd2) (by positivity)
      · simp
    have hcomb : (c.vx : ℚ) * (∑ i : Idx, rankDiffQ 1 c.m c.s (k i)) ≤
        (N : ℚ) * ((c.unNum : ℚ) / (mDen : ℚ)) - (c.ua : ℚ) * (A : ℚ) +
        (c.vf1 : ℚ) * ((cVal - 1) * (wY : ℚ) + 1) +
        (c.vlc1 : ℚ) * ((cVal - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1) +
        (if 2 ≤ c.d1 then (c.vres : ℚ) * (((c.d1 : ℚ) * cVal + (dp : ℚ) * (cVal - 1 - (c.d1 : ℚ))) * (wY : ℚ) + (dp : ℚ)) else 0) := by
      have ha := mul_le_mul_of_nonneg_left hAzQ (show (0 : ℚ) ≤ (c.ua : ℚ) by positivity)
      have hb := mul_le_mul_of_nonneg_left hf1 (show (0 : ℚ) ≤ (c.vf1 : ℚ) by positivity)
      have hc := mul_le_mul_of_nonneg_left hlc1 (show (0 : ℚ) ≤ (c.vlc1 : ℚ) by positivity)
      linarith only [hsum, hres_sum, ha, hb, hc]
    have hdiv := div_le_div_of_nonneg_right hcomb hNQ.le
    rw [mul_div_assoc] at hdiv
    refine hdiv.trans ?_
    split_ifs <;> (field_simp [hNQ.ne']; linarith)
  -- Step 3: Decode BOTH endpoint checks + affine/concave interpolation to cVal!
  let L (x : ℚ) : ℚ :=
    (c.unNum : ℚ) / (mDen : ℚ) - (c.ua : ℚ) * ((A : ℚ) / (N : ℚ)) +
    (c.vf1 : ℚ) * (((x - 1) * (wY : ℚ) + 1) / (N : ℚ)) +
    (c.vlc1 : ℚ) * (((x - 1 - (c.d1 : ℚ)) * (wY : ℚ) + 1) / (N : ℚ)) +
    (if 2 ≤ c.d1 then
      (c.vres : ℚ) * ((((c.d1 : ℚ) * x + (dp : ℚ) * (x - 1 - (c.d1 : ℚ))) * (wY : ℚ) + (dp : ℚ)) / (N : ℚ))
     else 0)
  have hL_affine : ∀ (x y t : ℚ), L ((1 - t) * x + t * y) = (1 - t) * L x + t * L y := by
    intro x y t; dsimp only [L]; split_ifs <;> ring
  set t : ℚ := (cVal - (c.cLoNum : ℚ) / (c.cLoDen : ℚ)) /
      ((c.cHiNum : ℚ) / (c.cHiDen : ℚ) - (c.cLoNum : ℚ) / (c.cLoDen : ℚ))
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hcltQ).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hcltQ)).mpr (sub_le_sub_right hhi _)
  have hcVal_eq : cVal = (1 - t) * ((c.cLoNum : ℚ) / (c.cLoDen : ℚ)) + t * ((c.cHiNum : ℚ) / (c.cHiDen : ℚ)) :=
    linear_interp_eq hcltQ
  have hL_ep : ∀ (cNum cDen : ℕ) (hcD : 0 < cDen), checkT1Endpoint c cNum cDen = true →
      (c.m = 0 → L ((cNum : ℚ) / (cDen : ℚ)) < 0) ∧
      (0 < c.m → L ((cNum : ℚ) / (cDen : ℚ)) - (c.vx : ℚ) * vquotLbQ 1 c.m c.s ((cNum : ℚ) / (cDen : ℚ)) <
        -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ))) := by
    intro cNum cDen hcD hep
    have hcDQ : (0 : ℚ) < (cDen : ℚ) := by exact_mod_cast hcD
    have hwYQ : (0 : ℚ) < (wY : ℚ) := by norm_num [wY, D]
    unfold checkT1Endpoint at hep
    dsimp only at hep
    set linZ : ℤ :=
      -(c.ua : ℤ) * (A : ℤ) * (cDen : ℤ) +
      (c.vf1 : ℤ) * (((cNum : ℤ) - (cDen : ℤ)) * (wY : ℤ) + (cDen : ℤ)) +
      (c.vlc1 : ℤ) * (((cNum : ℤ) - (1 + (c.d1 : ℤ)) * (cDen : ℤ)) * (wY : ℤ) + (cDen : ℤ)) +
      if 2 ≤ c.d1 then
        (c.vres : ℤ) * ((((c.d1 : ℤ) * (cNum : ℤ) + (dp : ℤ) * ((cNum : ℤ) - (1 + (c.d1 : ℤ)) * (cDen : ℤ))) * (wY : ℤ) + (dp : ℤ) * (cDen : ℤ)))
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
        simpa [linZ, dp, decide_eq_true_eq] using decide_eq_true_eq.mp hep
      have hm1 : (mDen : ℚ) = 1 := by dsimp [mDen]; simp [hm0b]
      rw [hL_eq, hm1, mul_one, mul_one]
      exact div_neg_of_neg_of_pos (by exact_mod_cast hZ) (by positivity)
    · intro hmpos
      have hm0b : (c.m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hmpos)
      rw [if_neg (by simp [hm0b])] at hep
      have hδD : 0 < c.δDen := by by_contra h; simp [Nat.ne_of_gt hmpos, show c.δDen = 0 by omega] at h4
      have hδDQ : (0 : ℚ) < (c.δDen : ℚ) := by exact_mod_cast hδD
      have hZ := decide_eq_true_eq.mp hep
      have hv := vquotNum_div_eq 1 c.m c.s hmpos cNum cDen (by exact_mod_cast hcD)
      simp only [Int.cast_natCast] at hv
      have hmDen_eq : (mDen : ℚ) = (c.m : ℚ) * (c.m : ℚ) := by dsimp [mDen]; simp [hm0b]
      have hvD_eq : (vquotDen c.m cDen : ℚ) = (N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ) := by
        unfold vquotDen; rw [hmDen_eq]; push_cast; ring
      have hsub_eq : L ((cNum : ℚ) / (cDen : ℚ)) - (c.vx : ℚ) * vquotLbQ 1 c.m c.s ((cNum : ℚ) / (cDen : ℚ)) =
          (((c.unNum : ℚ) * (N : ℚ) * (cDen : ℚ) + (linZ : ℚ) * (mDen : ℚ)) * (8 * (wY : ℚ) * (cDen : ℚ)) -
            (c.vx : ℚ) * (vquotNum 1 c.m c.s cNum cDen : ℚ)) /
          ((N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ)) := by
        rw [hL_eq, ← hv, hvD_eq]
        field_simp [hNQ.ne', hmDenQ.ne', hcDQ.ne', hwYQ.ne']
      rw [hsub_eq]
      have hDpos : (0 : ℚ) < (N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ) := by positivity
      rw [show -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) = -((c.vx : ℚ) * (c.δNum : ℚ)) / (c.δDen : ℚ) by ring]
      rw [div_lt_div_iff₀ hDpos hδDQ]
      have hQ : (((c.unNum : ℤ) * (N : ℤ) * (cDen : ℤ) + linZ * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
          (c.vx : ℤ) * vquotNum 1 c.m c.s cNum cDen : ℚ) * (c.δDen : ℚ) <
          -((c.vx : ℚ) * (c.δNum : ℚ) * ((N : ℚ) * (mDen : ℚ) * (8 * (wY : ℚ) * (cDen : ℚ)) * (cDen : ℚ))) := by
        have hZ' : ((c.unNum * (N : ℤ) * (cDen : ℤ) + linZ * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
            (c.vx : ℤ) * vquotNum 1 c.m c.s cNum cDen) * (c.δDen : ℤ) <
            -((c.vx : ℤ) * (c.δNum : ℤ) * ((N : ℤ) * mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * (cDen : ℤ))) := by
          simpa [linZ, dp, mDen, hm0b, decide_eq_true_eq] using hZ
        exact_mod_cast hZ'
      push_cast at hQ; linarith
  have hLo := hL_ep c.cLoNum c.cLoDen hcLoD hepLo
  have hHi := hL_ep c.cHiNum c.cHiDen hcHiD hepHi
  constructor
  · intro hm0
    have hvx0 : c.vx = 0 := by by_contra hne; simp [hm0, hne] at h3
    have hL_lt : L cVal < 0 := by
      rw [hcVal_eq, hL_affine]; exact convex_comb_lt ht0 ht1 (hLo.1 hm0) (hHi.1 hm0)
    have h0le : (0 : ℚ) ≤ L cVal := by simpa [hvx0, L] using hsum_all
    linarith
  · intro hmpos
    have hm0b : (c.m == 0) = false := beq_false_of_ne (Nat.ne_of_gt hmpos)
    have hvxpos : 0 < c.vx := by by_contra h; simp [Nat.ne_of_gt hmpos, show c.vx = 0 by omega] at h4
    have hvxQ : (0 : ℚ) < (c.vx : ℚ) := by exact_mod_cast hvxpos
    have hsec := vquotLbQ_ge_secant 1 c.m c.s hmpos hlo hhi hcltQ
    have hL_lt : L cVal - (c.vx : ℚ) * vquotLbQ 1 c.m c.s cVal < -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) := by
      have hlin : (1 - t) * (L ((c.cLoNum : ℚ) / (c.cLoDen : ℚ)) - (c.vx : ℚ) * vquotLbQ 1 c.m c.s ((c.cLoNum : ℚ) / (c.cLoDen : ℚ))) +
          t * (L ((c.cHiNum : ℚ) / (c.cHiDen : ℚ)) - (c.vx : ℚ) * vquotLbQ 1 c.m c.s ((c.cHiNum : ℚ) / (c.cHiDen : ℚ))) <
          -(c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) :=
        convex_comb_lt ht0 ht1 (hLo.2 hmpos) (hHi.2 hmpos)
      have hL_c : L cVal = (1 - t) * L ((c.cLoNum : ℚ) / (c.cLoDen : ℚ)) + t * L ((c.cHiNum : ℚ) / (c.cHiDen : ℚ)) := by
        rw [← hL_affine, ← hcVal_eq]
      have hsec_m := mul_le_mul_of_nonneg_left hsec hvxQ.le
      linarith only [hlin, hL_c, hsec_m]
    have hsurp : (c.δNum : ℚ) / (c.δDen : ℚ) <
        vquotLbQ 1 c.m c.s cVal - (∑ i : Idx, rankDiffQ 1 c.m c.s (k i)) / (N : ℚ) := by
      have h1 : (c.vx : ℚ) * ((c.δNum : ℚ) / (c.δDen : ℚ)) <
          (c.vx : ℚ) * (vquotLbQ 1 c.m c.s cVal - (∑ i : Idx, rankDiffQ 1 c.m c.s (k i)) / (N : ℚ)) := by
        dsimp only [L] at hL_lt; linarith only [hL_lt, hsum_all]
      exact lt_of_mul_lt_mul_left h1 hvxQ.le
    rw [if_neg (by simp [hm0b])] at hcap
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcap
    refine ⟨hsurp, hcap.1, fun h2 => ?_⟩
    rcases hcap.2 with hno | hok
    · rw [h2] at hno; cases hno
    · exact hok



end ProximityPrize.SubmissionBinaryLower.B6410PointSurplus
