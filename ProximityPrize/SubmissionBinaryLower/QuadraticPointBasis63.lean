import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6410PointSurplus
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd B6401ResLineOrd
open B6401Params
open B6410WeightedQuadratic (A)
open B6407SharpQuotient (enabled upper upperSafe upperSafeNum upperSafe_convex upper_sound upperSafeNum_eq)
open B6407FarkasVerifier
open B6407IntFarkas
open B6407IntSmallCerts
open B6407QuotBridge
open B6407HybridP64 (linePow BadOn6407)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BCHKSSubstitutionVanish P64Cofactor P64LineOrder
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
private def pointEnabled (d m s:ℕ):=enabled d m s || decide (d=2∧(m=170∧s=12∨m=264∧s=56∨m=70∧s=52∨m=250∧s=42∨m=120∧s=56∨m=220∧s=110∨m=8∧s=2∨m=10∧s=2∨m=8∧s=3∨m=14∧s=5∨m=14∧s=6∨m=18∧s=16∨m=10∧s=8∨m=10∧s=6∨m=10∧s=3))
def vquotLbQ (d m s:ℕ) (c:ℚ):ℚ:=
 if pointEnabled d m s then
  let W:=2*A*m-1
  ((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-c*wY))/((N:ℚ)*m*m)
 else B6402ProfileSecant.vquotLbQ (2*A*m-1) d m s c
def vquotNum (d m s:ℕ) (cNum cDen:ℤ):ℤ:=
 if pointEnabled d m s then
  let W:=2*A*m-1
  (varsKerDExact wY W s:ℤ)*(8*(wY:ℤ)*cDen*cDen)-
   upperSafeNum wY W (s-d) ((W:ℤ)*cDen-cNum*wY) cDen
 else
  let W:=2*A*m-1
  (varsKerDExact wY W s:ℤ)*(8*(wY:ℤ)*cDen*cDen)-
   B6407IntFarkas.varsKerDUpperNum wY (s-d) ((W:ℤ)*cDen-cNum*wY) cDen
theorem vquotLbQ_ge_secant (d m s:ℕ) (hm:0< m) {lo hi c:ℚ}
  (hlo:lo≤ c) (hhi:c≤ hi) (hlt:lo< hi):
  let t:=(c-lo)/(hi-lo)
  (1-t)*vquotLbQ d m s lo+t*vquotLbQ d m s hi≤vquotLbQ d m s c:=by
 intro t
 unfold vquotLbQ
 split_ifs
 ·let W:=2*A*m-1
  let D:ℚ:=(N:ℚ)*m*m
  have npos:(0:ℚ)< N:=by decide
  have mpos:(0:ℚ)< m:=by exact_mod_cast hm
  have dpos:0< D:=by dsimp[D];positivity
  have hden:0< hi-lo:=sub_pos.mpr hlt
  have ht0:0≤ t:=div_nonneg (sub_nonneg.mpr hlo) hden.le
  have ht1:t≤1:=(div_le_one hden).mpr (sub_le_sub_right hhi lo)
  have hx:c=(1-t)*lo+t*hi:=by dsimp[t];field_simp[hden.ne'];ring
  have hW:((W:ℚ)-c*wY)=(1-t)*((W:ℚ)-lo*wY)+t*((W:ℚ)-hi*wY):=by
   rw[hx]
   ring
  have hconv:=upperSafe_convex wY W (s-d) ((W:ℚ)-lo*wY) ((W:ℚ)-hi*wY) t ht0 ht1
  rw[←hW] at hconv
  change (1-t)*(((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-lo*wY))/D)+
   t*(((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-hi*wY))/D)≤_
  rw[show ∀ v l r:ℚ,(1-t)*((v-l)/D)+t*((v-r)/D)=(v-((1-t)*l+t*r))/D from
   fun _ _ _=> by ring]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hconv _) dpos.le
 ·exact B6402ProfileSecant.vquotLbQ_ge_secant _ d m s hm hlo hhi hlt
theorem vquotLbQ_le_exact (d m s WF:ℕ) (hm:0< m) (hW:WF≤2*A*m-1)
  {c:ℚ} (hc:c*wY≤ WF):
  vquotLbQ d m s c ≤
   ((varsKerDExact wY (2*A*m-1) s-varsKerDExact wY (2*A*m-1-WF) (s-d):ℕ):ℚ)/
    ((N:ℚ)*m*m):=by
 unfold vquotLbQ
 split_ifs
 ·let W:=2*A*m-1
  have sub_le:((W-WF:ℕ):ℚ)≤(W:ℚ)-c*wY:=by rw[Nat.cast_sub hW];linarith only[hc]
  have hup:=upper_sound wY W (W-WF) (s-d) ((W:ℚ)-c*wY) (by decide) (Nat.sub_le _ _) sub_le
  have exact_cast:(varsKerDExact wY W s:ℚ)-(varsKerDExact wY (W-WF) (s-d):ℚ) ≤
    ((varsKerDExact wY W s-varsKerDExact wY (W-WF) (s-d):ℕ):ℚ):=by
   by_cases h:varsKerDExact wY (W-WF) (s-d)≤ varsKerDExact wY W s
   ·rw[Nat.cast_sub h]
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)
  exact div_le_div_of_nonneg_right ((sub_le_sub_left (hup.trans (le_max_right (1:ℚ) _)) _).trans exact_cast) (by positivity)
 ·have h:=B6402ProfileSecant.vquotLbQ_le_exact _ d m s WF hm hW hc
  exact h.trans (div_le_div_of_nonneg_right (by
   by_cases h:varsKerDExact wY (2*A*m-1-WF) (s-d)≤varsKerDExact wY (2*A*m-1) s
   ·rw[Nat.cast_sub h]
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)) (by positivity))
theorem vquotNum_div_eq (d m s:ℕ) (hm:0< m) (cNum cDen:ℤ) (hDen:0< cDen):
  (vquotNum d m s cNum cDen:ℚ)/(B6407IntFarkas.vquotDen m cDen:ℚ)=
   vquotLbQ d m s ((cNum:ℚ)/cDen):=by
 unfold vquotNum vquotLbQ
 split_ifs
 ·unfold B6407IntFarkas.vquotDen
  dsimp only
  let W:=2*A*m-1
  have den:(0:ℚ)< cDen:=by exact_mod_cast hDen
  have wm:(0:ℚ)< wY:=by decide
  have nm:(0:ℚ)< N:=by decide
  have mm:(0:ℚ)< m:=by exact_mod_cast hm
  have hz:(W:ℚ)-(cNum:ℚ)/cDen*wY =
    ((((W:ℤ)*cDen-cNum*wY:ℤ):ℚ))/cDen:=by
   push_cast
   field_simp[den.ne']
  change _=((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-(cNum:ℚ)/cDen*wY))/_
  rw[hz,←upperSafeNum_eq wY W (s-d) _ cDen (by decide) hDen]
  push_cast
  field_simp[den.ne',wm.ne',nm.ne',mm.ne']
  ring
 ·unfold B6407IntFarkas.vquotDen B6402ProfileSecant.vquotLbQ
  dsimp only
  let W:=2*A*m-1
  have den:(0:ℚ)< cDen:=by exact_mod_cast hDen
  have wm:(0:ℚ)< wY:=by decide
  have nm:(0:ℚ)< N:=by decide
  have mm:(0:ℚ)< m:=by exact_mod_cast hm
  have hz:(W:ℚ)-(cNum:ℚ)/cDen*wY =
    ((((W:ℤ)*cDen-cNum*wY:ℤ):ℚ))/cDen:=by
   push_cast
   field_simp[den.ne']
  change _=((varsKerDExact wY W s:ℚ)-varsKerDUpperQ wY ((W:ℚ)-(cNum:ℚ)/cDen*wY) (s-d))/_
  rw[hz,←B6407IntFarkas.varsKerDUpperNum_eq wY (s-d) (by decide) _ _ hDen]
  push_cast
  field_simp[den.ne',wm.ne',nm.ne',mm.ne']
  ring
theorem vquotLbQ_le_exact_any (d m s W_F:ℕ) (hm:0 < m)
  {c:ℚ} (hc:c*(wY:ℚ)≤(W_F:ℚ)):
  vquotLbQ d m s c ≤
   ((varsKerDExact wY (2*A*m-1) s-varsKerDExact wY (2*A*m-1-W_F) (s-d):ℕ):ℚ) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
 by_cases hW:W_F≤2*A*m-1
 ·exact vquotLbQ_le_exact d m s W_F hm hW hc
 ·have hsub0:2*A*m-1-W_F=0:=by omega
  rw[hsub0,varsKerDExact_zero_W wY (s-d) (by norm_num[wY])]
  have hNm2:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
   have hN:(0:ℚ)<(N:ℚ):=by norm_num[N]
   have hmQ:(0:ℚ)<(m:ℚ):=by exact_mod_cast hm
   positivity
  have h1_le:(1:ℚ)≤varsKerDUpperQ wY (((2*A*m-1:ℕ):ℚ)-c*(wY:ℚ)) (s-d):=
   one_le_varsKerDUpperQ wY _ (s-d) (by norm_num[wY])
  have hv_ge1:1≤varsKerDExact wY (2*A*m-1) s:=by
   have:=varsKerDExact_mono_W wY s (by norm_num[wY]) (Nat.zero_le (2*A*m-1))
   rwa [varsKerDExact_zero_W wY s (by norm_num[wY])] at this
  unfold vquotLbQ
  split_ifs
  ·apply div_le_div_of_nonneg_right _ hNm2.le
   rw[Nat.cast_sub hv_ge1,Nat.cast_one]
   unfold B6407SharpQuotient.upperSafe
   linarith only[le_max_left (1:ℚ)
    (B6407SharpQuotient.upper wY (2*A*m-1) (s-d) (((2*A*m-1:ℕ):ℚ)-c*wY))]
  ·unfold B6402ProfileSecant.vquotLbQ
   apply div_le_div_of_nonneg_right _ hNm2.le
   rw[Nat.cast_sub hv_ge1,Nat.cast_one]
   linarith only[h1_le]
def interpolationWeight (m:ℕ):ℕ:=2*A*m-1
def resultantDegree (d m s cHiNum cHiDen:ℕ):ℕ:=
 (d*interpolationWeight m+s*(ceilDivNat (cHiNum*wY) cHiDen-d*(wY-1)))/wY
def auxiliaryHeight (d m s cHiNum cHiDen δNum δDen q:ℕ):ℕ:=
 let W:=interpolationWeight m
 let V:=varsKerDExact wY W s -
  varsKerDExact wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d)
 max (468+q*(W/wY))
  ⌈(((rankKerD m (s-d):ℚ)*468+(q:ℚ)*(W/wY:ℕ)*V/(N:ℚ)) /
    ((m:ℚ)*m*((δNum:ℚ)/δDen)))+1⌉₊
def priceLimit (d:ℕ):ℕ:=
 if d=1 then 1199999999999979000 else 8999990000000000000
def checkPrice (d m s cHiNum cHiDen δNum δDen q:ℕ):Bool:=
 let height:=d*auxiliaryHeight d m s cHiNum cHiDen δNum δDen q+s*468
 decide (max (height:ℚ)
  (B6410ArkLib.arklibBoundPowQ q (resultantDegree d m s cHiNum cHiDen) height)
   ≤ (priceLimit d:ℚ)∧resultantDegree d m s cHiNum cHiDen≤1_500_000_000_000)
end ProximityPrize.SubmissionBinaryLower.B6410PointSurplus
