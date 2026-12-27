import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410

set_option linter.all false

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
private def pointEnabled (d m s:ℕ):=enabled d m s || decide (d=1∧m=10∧s=1) || decide (d=1∧m=10∧s=8) || decide (d=2∧m=9∧s=7) || decide (d=2∧m=50∧s=9) || decide (d=2∧m=59∧s=14) || decide (d=2∧m=80∧s=16) || decide (d=2∧m=91∧s=32) || decide (d=2∧m=100∧s=15) || decide (d=2∧m=100∧s=36) || decide (d=2∧m=310∧s=56) || decide (d=1∧m=8∧s=6) || decide (d=1∧m=21∧s=11) || decide (d=1∧m=50∧s=14) || decide (d=2∧m=8∧s=5) || decide (d=2∧m=9∧s=2) || decide (d=2∧m=9∧s=6) || decide (d=2∧m=12∧s=10) || decide (d=2∧m=13∧s=12) || decide (d=2∧m=19∧s=17) || decide (d=2∧m=28∧s=4) || decide (d=2∧m=50∧s=7) || decide (d=2∧m=91∧s=30) || decide (d=2∧m=150∧s=56) || decide (d=2∧m=330∧s=55) || decide (d=1∧m=40∧s=12) || decide (d=2∧m=14∧s=2) || decide (d=2∧m=90∧s=18) || decide (d=2∧m=100∧s=12) || decide (d=1∧m=9∧s=9) || decide (d=2∧(m=170∧s=12∨m=264∧s=56∨m=70∧s=52∨m=250∧s=42∨m=120∧s=56∨m=220∧s=110∨m=8∧s=2∨m=10∧s=2∨m=8∧s=3∨m=14∧s=5∨m=14∧s=6∨m=18∧s=16∨m=10∧s=8∨m=10∧s=6∨m=10∧s=3)) || decide (d=2∧(m=12∧s=11∨m=70∧s=51∨m=74∧s=26∨m=80∧s=14∨m=91∧s=34∨m=100∧s=16∨m=125∧s=46∨m=240∧s=95∨m=310∧s=76)) || decide (d=2∧(m=74∧s=27∨m=75∧s=36∨m=85∧s=35∨m=99∧s=17∨m=250∧s=92∨m=310∧s=77)) || decide (d=2∧m=100∧s=13) || decide (d=2∧m=100∧s=14) || decide (d=2∧m=250∧s=44) || decide (d=2∧m=10∧s=9) || decide (d=2∧m=12∧s=3) || decide (d=2∧m=14∧s=12) || decide (d=2∧m=59∧s=17) || decide (d=2∧m=91∧s=45) || decide (d=2∧m=117∧s=49) || decide (d=1∧m=8∧s=1) || decide (d=1∧m=8∧s=6) || decide (d=1∧m=9∧s=9) || decide (d=1∧m=10∧s=1) || decide (d=1∧m=10∧s=8) || decide (d=1∧m=21∧s=11) || decide (d=1∧m=50∧s=15) || decide (d=1∧m=100∧s=12) || decide (d=2∧m=8∧s=2) || decide (d=2∧m=8∧s=3) || decide (d=2∧m=8∧s=5) || decide (d=2∧m=8∧s=6) || decide (d=2∧m=9∧s=2) || decide (d=2∧m=9∧s=7) || decide (d=2∧m=10∧s=2) || decide (d=2∧m=10∧s=3) || decide (d=2∧m=10∧s=6) || decide (d=2∧m=10∧s=7) || decide (d=2∧m=10∧s=8) || decide (d=2∧m=11∧s=7) || decide (d=2∧m=12∧s=6) || decide (d=2∧m=12∧s=7) || decide (d=2∧m=12∧s=11) || decide (d=2∧m=14∧s=5) || decide (d=2∧m=14∧s=6) || decide (d=2∧m=19∧s=17) || decide (d=2∧m=20∧s=12) || decide (d=2∧m=21∧s=4) || decide (d=2∧m=24∧s=22) || decide (d=2∧m=30∧s=9) || decide (d=2∧m=30∧s=12) || decide (d=2∧m=50∧s=8) || decide (d=2∧m=74∧s=28) || decide (d=2∧m=74∧s=59) || decide (d=2∧m=80∧s=16) || decide (d=2∧m=80∧s=18) || decide (d=2∧m=90∧s=18) || decide (d=2∧m=99∧s=18) || decide (d=2∧m=100∧s=12) || decide (d=2∧m=100∧s=13) || decide (d=2∧m=100∧s=14) || decide (d=2∧m=100∧s=16) || decide (d=2∧m=104∧s=18) || decide (d=2∧m=170∧s=17) || decide (d=2∧m=200∧s=42) || decide (d=2∧m=250∧s=109) || decide (d=2∧m=300∧s=68) || decide (d=2∧m=300∧s=133) || decide (d=2∧m=300∧s=152) || decide (d=2∧m=310∧s=75) || decide (d=2∧m=350∧s=64) || decide (d=2∧m=350∧s=105) || decide (d=2∧m=485∧s=84) || decide (d=2∧m=485∧s=89) || decide (d=2∧m=485∧s=93) || decide (d=2∧m=485∧s=368) || decide (d=2∧m=533∧s=101)
def vquotLbQ (d m s:ℕ) (c:ℚ):ℚ:=
 if pointEnabled d m s then
  let W:=2*A*m-1
  ((varsKerDExact wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-c*wY))/((N:ℚ)*m*m)
 else B6402ProfileSecant.vquotLbQ (2*A*m-1) d m s c
def vquotNum (d m s:ℕ) (cNum cDen:ℤ):ℤ:=
 if pointEnabled d m s then
  let W:=2*A*m-1
  (QuotRows67.exactCount wY W s:ℤ)*(8*(wY:ℤ)*cDen*cDen)-
   max (8*(wY:ℤ)*cDen*cDen) (QuotRows67.sharp wY W (s-d) ((W:ℤ)*cDen-cNum*wY) cDen)
 else
  let W:=2*A*m-1
  (QuotRows67.exactCount wY W s:ℤ)*(8*(wY:ℤ)*cDen*cDen)-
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
 simp only [QuotRows67.exactCount_eq, QuotRows67.sharp_eq wY _ _ _ _ (by decide) hDen]
 split_ifs
 ·unfold B6407IntFarkas.vquotDen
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
  unfold upperSafeNum
  push_cast
  field_simp[den.ne',wm.ne',nm.ne',mm.ne']
  ring
 ·unfold B6407IntFarkas.vquotDen B6402ProfileSecant.vquotLbQ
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
def seedBudget66 (d:ℕ):ℕ:=if d=1 then 468 else 195
/- The same exact count is used by both the height and endpoint
   certificates. It already combines the two values of the inner index. -/
def varsFast67 (w W s : ℕ) : ℕ := QuotRows67.exactCount w W s
theorem varsFast67_eq (w W s : ℕ) : varsFast67 w W s = varsKerDExact w W s :=
 QuotRows67.exactCount_eq w W s

/- Cross multiplication suffices for both upper bounds. The formulas are
   evaluated on naturals, so there are no intermediate rational reductions. -/
def capHeight67 (r u v m a b : ℕ) : ℕ :=
 ceilDivNat ((r*u*N+v)*b) (N*m*m*a) + 1
theorem capHeight67_bound (r u v m a b : ℕ) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
 ((r : ℚ)*u+(v:ℚ)/N)/((m:ℚ)*m*((a:ℚ)/b)) + 1 ≤ (capHeight67 r u v m a b : ℚ) := by
 have hN : 0 < N := by decide
 have dn : 0 < N*m*m*a := by positivity
 have divBound (x y : ℕ) (hy : 0 < y) : x ≤ ceilDivNat x y * y := by
  unfold ceilDivNat
  have high := Nat.mod_lt (x+y-1) hy
  have total := Nat.mod_add_div (x+y-1) y
  rw [Nat.mul_comm ((x+y-1)/y)]
  omega
 have h := divBound ((r*u*N+v)*b) _ dn
 let c := ceilDivNat ((r*u*N+v)*b) (N*m*m*a)
 have cast : ((r:ℚ)*u*N+v)*b ≤ (c:ℚ)*((N:ℚ)*m*m*a) := by
  exact_mod_cast h
 unfold capHeight67
 rw [Nat.cast_add, Nat.cast_one]
 refine add_le_add ?_ le_rfl
 change ((r:ℚ)*u+(v:ℚ)/N)/((m:ℚ)*m*((a:ℚ)/b)) ≤ (c:ℚ)
 have hNQ : (0:ℚ)<N := by exact_mod_cast hN
 have hmQ : (0:ℚ)<m := by exact_mod_cast hm
 have haQ : (0:ℚ)<a := by exact_mod_cast ha
 have hbQ : (0:ℚ)<b := by exact_mod_cast hb
 field_simp
 linarith only [cast]

theorem capHeight67_pay (r u q x v m a b : ℕ) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
 ((r : ℚ)*u+(q:ℚ)*x*v/N)/((m:ℚ)*m*((a:ℚ)/b)) + 1 ≤ (capHeight67 r u (q*x*v) m a b : ℚ) := by
 have h := capHeight67_bound r u (q*x*v) m a b hm ha hb
 simpa only [Nat.cast_mul] using h

def auxiliaryHeight (d m s cHiNum cHiDen δNum δDen q:ℕ):ℕ:=
 let W:=interpolationWeight m
 let V:=varsFast67 wY W s - varsFast67 wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d)
 max ((seedBudget66 d)+q*(W/wY))
  (capHeight67 (rankKerDFast m (s-d)) (seedBudget66 d) (q*(W/wY)*V) m δNum δDen)
def priceLimit (d:ℕ):ℕ:=
 if d=1 then 1199999999999979000 else 8999990000000000000
def priceNum67 (q B H : ℕ) : ℕ :=
 ((2*B-1)*H+q*1048576*B)*428565+
  1048577*(q*B+H*(1+2097149*(2*B-1)+2*(B-2097151)))
theorem priceNum67_bound (q B H L : ℕ) (hB : 0 < B) (h : priceNum67 q B H ≤ L*428565) :
 B6410ArkLib.arklibBoundPowQ q B H ≤ (L : ℚ) := by
 have hh : (priceNum67 q B H:ℚ) ≤ ((L*428565 : ℕ) : ℚ) := by exact_mod_cast h
 have hpos : 1 ≤ 2*B := by omega
 unfold priceNum67 at hh
 push_cast [Nat.cast_sub hpos] at hh
 change (2*(B:ℚ)-1)*(H:ℚ) + (((1048577:ℕ):ℚ)/((428565:ℕ):ℚ)) *
     ((q:ℚ)*(B:ℚ)+(H:ℚ)*(1+(2*((1048575:ℕ):ℚ)-1)*(2*(B:ℚ)-1)+
       2*((B-2097151:ℕ):ℚ))) + (q:ℚ)*((1048576:ℕ):ℚ)*(B:ℚ) ≤ (L:ℚ)
 simp only [Nat.cast_ofNat]
 linarith only [hh]
def checkPrice (d m s cHiNum cHiDen δNum δDen q:ℕ):Bool:=
 let H:=d*auxiliaryHeight d m s cHiNum cHiDen δNum δDen q+s*(seedBudget66 d)
 let B:=resultantDegree d m s cHiNum cHiDen
 decide (0 < B ∧ H ≤ priceLimit d ∧ priceNum67 q B H ≤ priceLimit d*428565 ∧ B≤1_500_000_000_000)
theorem checkPrice_sound67 {d m s cHiNum cHiDen δNum δDen q:ℕ}
 (hc : checkPrice d m s cHiNum cHiDen δNum δDen q=true) :
 let H:=d*auxiliaryHeight d m s cHiNum cHiDen δNum δDen q+s*(seedBudget66 d)
 let B:=resultantDegree d m s cHiNum cHiDen
 max (H:ℚ) (B6410ArkLib.arklibBoundPowQ q B H) ≤ (priceLimit d:ℚ)∧B≤1_500_000_000_000 := by
 unfold checkPrice at hc
 obtain ⟨pos, ht, hp, deg⟩ := of_decide_eq_true hc
 exact ⟨max_le (Nat.cast_le.mpr ht) (priceNum67_bound _ _ _ _ pos hp), deg⟩
def checkT1Endpoint (c:T1Cert) (cNum cDen:ℕ):Bool:=
 let dp:ℕ:=max c.d0Eff (c.d1+1)
 let hasRes:Bool:=decide (2≤c.d1)
 let mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 let cZ:ℤ:=(cNum:ℤ)
 let dZ:ℤ:=(cDen:ℤ)
 let linNum:ℤ:=
  -(c.ua:ℤ)*(A:ℤ)*dZ +
  (c.vf1:ℤ)*((cZ-dZ)*(wY:ℤ)+dZ) +
  (c.vlc1:ℤ)*((cZ-(1+(c.d1:ℤ))*dZ)*(wY:ℤ)+dZ) +
  if hasRes then
   (c.vres:ℤ)*(((c.d1:ℤ)*cZ+(dp:ℤ)*(cZ-(1+(c.d1:ℤ))*dZ))*(wY:ℤ)+(dp:ℤ)*dZ)
  else 0
 if c.m == 0 then
  c.unNum*(N:ℤ)*dZ+linNum<0
 else
  let vN:ℤ:=vquotNum 1 c.m c.s cZ dZ
  let scale:ℤ:=8*(wY:ℤ)*dZ
  let objNum:ℤ:=
   (c.unNum*(N:ℤ)*dZ+linNum*mDen)*scale-(c.vx:ℤ)*vN
  let D:ℤ:=(N:ℤ)*mDen*scale*dZ
  objNum*(c.δDen:ℤ) < -((c.vx:ℤ)*(c.δNum:ℤ)*D)
noncomputable def checkT1Cert (c:T1Cert):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<1 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else
  let dp:ℕ:=max c.d0Eff (c.d1+1)
  let K0:ℕ:=dp+3
  let hasRes:Bool:=decide (2≤c.d1)
  let mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
  let slopeNum:ℤ:=rankDiffNum 1 c.m c.s K0-rankDiffNum 1 c.m c.s (K0-1)
  let slopeOk:Bool:=
   (c.vx:ℤ)*slopeNum ≤
    (2*(c.vlc1:ℤ)+if hasRes then 2*((c.d1:ℤ)+(dp:ℤ))*(c.vres:ℤ) else 0)*mDen
  let ptOk:Bool:=
   allNat (K0+1) fun k=>
    let rkN:ℤ:=rankDiffNum 1 c.m c.s k
    let h1:ℤ:=max 0 ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k-1:ℕ):ℤ))
    let resTerm:ℤ:=if hasRes then (c.vres:ℤ)*(resYKerD1Fn c.d1 c.d0Eff k:ℤ) else 0
    let lhs:ℤ:=
     (c.vx:ℤ)*rkN+(h1-(c.vlc1:ℤ)*((2*k-1-c.d1:ℕ):ℤ)-resTerm)*mDen
    lhs≤c.unNum
  let epOk:Bool:=
   checkT1Endpoint c c.cLoNum c.cLoDen && checkT1Endpoint c c.cHiNum c.cHiDen
  let capOk:Bool:=
   if c.m == 0 then true
   else
    checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 &&
    (!c.hasCap2 || checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2)
  slopeOk && ptOk && epOk && capOk
def checkT2Endpoint (c:T2Cert) (cNum cDen:ℕ):Bool:=
 let hasRes:Bool:=decide (1≤c.d1∧2≤c.d2)
 let mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 let cZ:ℤ:=(cNum:ℤ)
 let dZ:ℤ:=(cDen:ℤ)
 let d1Z:ℤ:=(c.d1:ℤ)
 let d2Z:ℤ:=(c.d2:ℤ)
 let linNum:ℤ:=
  -(c.ua:ℤ)*(A:ℤ)*dZ +
  (c.vf1:ℤ)*((cZ-dZ)*(wY:ℤ)+dZ) +
  (c.vf2:ℤ)*((cZ-2*dZ)*(wY:ℤ)+2*dZ) +
  (c.vlc1:ℤ)*((cZ-(1+d1Z)*dZ)*(wY:ℤ)+dZ) +
  (c.vlc2:ℤ)*((cZ-(2+d2Z)*dZ)*(wY:ℤ)+2*dZ) +
  if hasRes then
   (c.vres:ℤ)*((d2Z*(cZ-dZ)+d1Z*(cZ-2*dZ)-d1Z*d2Z*dZ)*(wY:ℤ)+(d2Z+2*d1Z)*dZ)
  else 0
 if c.m == 0 then
  c.unNum*(N:ℤ)*dZ+linNum<0
 else
  let vN:ℤ:=vquotNum 2 c.m c.s cZ dZ
  let scale:ℤ:=8*(wY:ℤ)*dZ
  let objNum:ℤ:=(c.unNum*(N:ℤ)*dZ+linNum*mDen)*scale-(c.vx:ℤ)*vN
  let D:ℤ:=(N:ℤ)*mDen*scale*dZ
  objNum*(c.δDen:ℤ) < -((c.vx:ℤ)*(c.δNum:ℤ)*D)
noncomputable def checkT2Cert (c:T2Cert):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else
  let K0:ℕ:=max c.d1 c.d2+3
  let hasRes:Bool:=decide (1≤c.d1∧2≤c.d2)
  let mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
  let slopeNum:ℤ:=rankDiffNum 2 c.m c.s K0-rankDiffNum 2 c.m c.s (K0-1)
  let slopeOk:Bool:=
   (c.vx:ℤ)*slopeNum ≤
    (2*(c.vlc1:ℤ)+2*(c.vlc2:ℤ) +
     if hasRes then 2*((c.d1:ℤ)+(c.d2:ℤ))*(c.vres:ℤ) else 0)*mDen
  let ptOk:Bool:=
   allNat (K0+1) fun k=>
    let rkN:ℤ:=rankDiffNum 2 c.m c.s k
    let h1:ℤ:=max 0 ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*k-2:ℕ):ℤ))
    let resTerm:ℤ:=if hasRes then (c.vres:ℤ)*(resOrdExact c.d1 (2*k-1) c.d2 (2*k-2):ℤ) else 0
    let lhs:ℤ:=
     (c.vx:ℤ)*rkN +
      (h1-(c.vlc1:ℤ)*((2*k-1-c.d1:ℕ):ℤ) -
       (c.vlc2:ℤ)*((2*k-2-c.d2:ℕ):ℤ)-resTerm)*mDen
    lhs≤c.unNum
  let epOk:Bool:=
   checkT2Endpoint c c.cLoNum c.cLoDen && checkT2Endpoint c c.cHiNum c.cHiDen
  let capOk:Bool:=
   if c.m == 0 then true
   else checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1
  slopeOk && ptOk && epOk && capOk
def checkT3Corner (c:T3Cert) (cNum cDen cgNum cgDen:ℕ):Bool:=
 let dh2:ℤ:=(c.d2-c.dg:ℕ)
 let dh1:ℤ:=(c.d1-c.dg:ℕ)
 let hasRh:Bool:=decide (1≤c.d1-c.dg∧2≤c.d2-c.dg)
 let hasH11:Bool:=(c.mode == 2)
 let dStarEff:ℤ:=if c.mode == 3 then ((c.dStar-1:ℕ):ℤ) else (c.dStar:ℤ)
 let mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 let cZ:ℤ:=(cNum:ℤ)*(cgDen:ℤ)
 let cgZ:ℤ:=(cgNum:ℤ)*(cDen:ℤ)
 let uZ:ℤ:=(cDen:ℤ)*(cgDen:ℤ)
 let linNum:ℤ:=
  -(c.ua:ℤ)*(A:ℤ)*uZ +
  (c.vg:ℤ)*(cgZ*(wY:ℤ)) +
  (c.vh1:ℤ)*((cZ-uZ-cgZ)*(wY:ℤ)+uZ) +
  (c.vh2:ℤ)*((cZ-2*uZ-cgZ)*(wY:ℤ)+2*uZ) +
  (c.vlcg:ℤ)*((cgZ-(c.dg:ℤ)*uZ)*(wY:ℤ)) +
  (c.vlch1:ℤ)*((cZ-(1+dh1)*uZ-cgZ)*(wY:ℤ)+uZ) +
  (c.vlch2:ℤ)*((cZ-(2+dh2)*uZ-cgZ)*(wY:ℤ)+2*uZ) +
  (if hasRh then
   (c.vrh:ℤ)*((dh2*(cZ-uZ-cgZ)+dh1*(cZ-2*uZ-cgZ)-dh1*dh2*uZ)*(wY:ℤ) +
    (dh2+2*dh1)*uZ) else 0) +
  (if c.hasDStar then
   (c.vrf0:ℤ)*(((c.dg:ℤ)*(cZ-dStarEff*uZ)+dStarEff*cgZ)*(wY:ℤ)) else 0) +
  (if hasH11 then
   (c.vh11:ℤ)*((cZ-4*uZ-cgZ)*(wY:ℤ)+uZ) else 0)
 if c.m == 0 then
  c.unNum*(N:ℤ)*uZ+linNum<0
 else
  let vN:ℤ:=vquotNum 2 c.m c.s (cNum:ℤ) (cDen:ℤ)
  let scale:ℤ:=8*(wY:ℤ)*(cDen:ℤ)
  let objNum:ℤ:=(c.unNum*(N:ℤ)*uZ+linNum*mDen)*scale-(c.vx:ℤ)*vN*(cgDen:ℤ)
  let D:ℤ:=(N:ℤ)*mDen*scale*uZ
  objNum*(c.δDen:ℤ) < -((c.vx:ℤ)*(c.δNum:ℤ)*D)
noncomputable def checkT3Cert (c:T3Cert):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 || c.dg == 0 || c.dg>c.d1 || c.dg>c.d2 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.dg % 2 != 0 then false
 else if c.hasDStar && (if c.mode == 3 then c.dStar≤1 else c.dStar == 0) then false
 else if c.mode == 3 && (!c.hasDStar || c.dStar == 0 || (c.dStar-1) % 2 != 0) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else if decide (c.unNum<0) then false
 else
  let dh2:ℕ:=c.d2-c.dg
  let dh1:ℕ:=c.d1-c.dg
  let hasRh:Bool:=decide (1≤dh1∧2≤dh2)
  let hasH11:Bool:=(c.mode == 2)
  let dStarEff:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
  let K0:ℕ:=max (if c.hasDStar then c.dStar else 0) (max c.d1 c.d2)+3
  let mDenNat:ℕ:=if c.m == 0 then 1 else c.m*c.m
  let mDen:ℤ:=(mDenNat:ℤ)
  let unNat:ℕ:=c.unNum.toNat
  let slopeNum:ℤ:=rankDiffNum 2 c.m c.s K0-rankDiffNum 2 c.m c.s (K0-1)
  let slopeAOk:Bool:=
   (c.vx:ℤ)*slopeNum ≤
    (2*(c.vlch1:ℤ)+2*(c.vlch2:ℤ) +
     (if hasRh then 2*((dh1:ℤ)+(dh2:ℤ))*(c.vrh:ℤ) else 0) +
     (if c.hasDStar then 2*(c.dg:ℤ)*(c.vrf0:ℤ) else 0) +
     (if hasH11 then 2*(c.vh11:ℤ) else 0))*mDen
  let slopeBOk:Bool:=
   (c.vx:ℤ)*slopeNum ≤
    (2*(c.vlcg:ℤ) +
     (if c.hasDStar then 2*((c.dg:ℤ)+(dStarEff:ℤ))*(c.vrf0:ℤ) else 0))*mDen
  let doRh:Bool:=hasRh && (c.vrh != 0)
  let doRf0:Bool:=c.hasDStar && (c.vrf0 != 0)
  let doH11:Bool:=hasH11 && (c.vh11 != 0)
  let ptOk:Bool:=
   allNat (K0+1) fun k=>
    let rkN:ℕ:=rkDiffNat 2 c.m c.s k
    let h1U:ℕ:=c.ua-max (min c.vg c.vh1*(2*k-1)) (min c.vg (c.vh1+c.vh2)*(2*k-2))
    if Nat.ble (c.vx*rkN+h1U*mDenNat) unNat then true
    else
     allNat (2*k+1) fun rr=>
      let h1:ℕ:=c.ua-(c.vg*rr+c.vh1*(2*k-1-rr)+c.vh2*(2*k-2-rr))
      let baseSub:ℕ:=
       c.vlcg*(B6407ParityT3.charge c.d2 c.dg c.d1 (rr)) +
       c.vlch1*(2*k-1-rr-dh1) +
       c.vlch2*(2*k-2-rr-dh2) +
       (if doRh then c.vrh*resOrdExact dh1 (2*k-1-rr) dh2 (2*k-2-rr) else 0) +
       (if doH11 then c.vh11*(2*k-2-rr) else 0)
      if Nat.ble (c.vx*rkN+h1*mDenNat) (unNat+baseSub*mDenNat) then true
      else if doRf0 then
       let rf0:ℕ:=
        if Nat.ble (dStarEff+3) k then 2*c.dg*k+dStarEff*rr-dStarEff*c.dg
        else t3Vrf0Ord c.mode c.dg dStarEff k rr
       Nat.ble (c.vx*rkN+h1*mDenNat) (unNat+(baseSub+c.vrf0*rf0)*mDenNat)
      else false
  let capCg:ℕ:=max (2+dh2) (1+dh1)
  let cgHiPair (cNum cDen:ℕ):ℕ × ℕ:=
   let den:=wY*cDen
   let lhs:=wY*cNum+2*cDen
   let rhs:=(c.dg+capCg)*den
   if lhs≤rhs then (c.dg,1)
   else (lhs-capCg*den,den)
  let (cgLoHiN,cgLoHiD):=cgHiPair c.cLoNum c.cLoDen
  let (cgHiHiN,cgHiHiD):=cgHiPair c.cHiNum c.cHiDen
  let epOk:Bool:=
   checkT3Corner c c.cLoNum c.cLoDen c.dg 1 &&
   checkT3Corner c c.cLoNum c.cLoDen cgLoHiN cgLoHiD &&
   checkT3Corner c c.cHiNum c.cHiDen c.dg 1 &&
   checkT3Corner c c.cHiNum c.cHiDen cgHiHiN cgHiHiD
  let capOk:Bool:=
   if c.m == 0 then true
   else checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1
  slopeAOk && slopeBOk && ptOk && epOk && capOk
def checkT3_2BCorner (c:T3_2BCert) (cNum cDen cgNum cgDen cqNum cqDen:ℕ):Bool:=
 let mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 let uZ:ℤ:=(cDen:ℤ)*(cgDen:ℤ)*(cqDen:ℤ)
 let cZ:ℤ:=(cNum:ℤ)*(cgDen:ℤ)*(cqDen:ℤ)
 let cgZ:ℤ:=(cgNum:ℤ)*(cDen:ℤ)*(cqDen:ℤ)
 let cqZ:ℤ:=(cqNum:ℤ)*(cDen:ℤ)*(cgDen:ℤ)
 let linNum:ℤ:=
  -(c.ua:ℤ)*(A:ℤ)*uZ +
  (c.vq:ℤ)*(cqZ*(wY:ℤ)) +
  (c.vg1:ℤ)*((cgZ-cqZ)*(wY:ℤ)) +
  (c.vh1:ℤ)*((cZ-uZ-cgZ)*(wY:ℤ)+uZ) +
  (c.vu:ℤ)*((cZ-2*uZ-cgZ-cqZ)*(wY:ℤ)+2*uZ) +
  (c.vlcq:ℤ)*((cqZ-2*uZ)*(wY:ℤ)) +
  (c.vlcg1:ℤ)*((cgZ-cqZ-4*uZ)*(wY:ℤ)) +
  (c.vlch1:ℤ)*((cZ-5*uZ-cgZ)*(wY:ℤ)+uZ) +
  (c.vrq:ℤ)*((2*(cZ-uZ-cgZ)+4*cqZ-8*uZ)*(wY:ℤ)+2*uZ) +
  (c.vrf0q:ℤ)*((2*(cZ-11*uZ)+11*cqZ)*(wY:ℤ)) +
  (c.vrf0g1:ℤ)*((4*(cZ-11*uZ)+11*(cgZ-cqZ))*(wY:ℤ))
 if c.m == 0 then
  c.unNum*(N:ℤ)*uZ+linNum<0
 else
  let vN:ℤ:=vquotNum 2 c.m c.s (cNum:ℤ) (cDen:ℤ)
  let scale:ℤ:=8*(wY:ℤ)*(cDen:ℤ)
  let objNum:ℤ:=(c.unNum*(N:ℤ)*uZ+linNum*mDen)*scale -
   (c.vx:ℤ)*vN*((cgDen:ℤ)*(cqDen:ℤ))
  let D:ℤ:=(N:ℤ)*mDen*scale*uZ
  objNum*(c.δDen:ℤ) < -((c.vx:ℤ)*(c.δNum:ℤ)*D)
def checkT3_2BTri (c:T3_2BCert) (cNum cDen:ℕ):Bool:=
 let dW:=cDen*wY
 let cPlus2:=cNum*wY+2*cDen
 decide (11*dW≤cPlus2∧cPlus2≤12*dW) &&
 checkT3_2BCorner c cNum cDen 6 1 2 1 &&
 checkT3_2BCorner c cNum cDen (cPlus2-5*dW) dW 2 1 &&
 checkT3_2BCorner c cNum cDen (cPlus2-5*dW) dW (cPlus2-9*dW) dW
noncomputable def checkT3_2BCert (c:T3_2BCert):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else if decide (c.unNum<0) then false
 else
  let K0:ℕ:=14
  let mDenNat:ℕ:=if c.m == 0 then 1 else c.m*c.m
  let mDen:ℤ:=(mDenNat:ℤ)
  let unNat:ℕ:=c.unNum.toNat
  let slopeNum:ℤ:=rankDiffNum 2 c.m c.s K0-rankDiffNum 2 c.m c.s (K0-1)
  let sA:Bool:=(c.vx:ℤ)*slopeNum ≤
   (2*(c.vu:ℤ)+2*(c.vlch1:ℤ)+4*(c.vrq:ℤ)+4*(c.vrf0q:ℤ)+8*(c.vrf0g1:ℤ))*mDen
  let sB:Bool:=(c.vx:ℤ)*slopeNum ≤
   (2*(c.vlcg1:ℤ)+4*(c.vrf0q:ℤ)+30*(c.vrf0g1:ℤ))*mDen
  let sC:Bool:=(c.vx:ℤ)*slopeNum ≤
   (2*(c.vlcq:ℤ)+8*(c.vrq:ℤ)+26*(c.vrf0q:ℤ)+8*(c.vrf0g1:ℤ))*mDen
  let sD:Bool:=(c.vx:ℤ)*slopeNum ≤
   ((c.vlcq:ℤ)+(c.vlch1:ℤ)+6*(c.vrq:ℤ)+15*(c.vrf0q:ℤ)+8*(c.vrf0g1:ℤ))*mDen
  let ptOk:Bool:=
   allNat (K0+1) fun k=>
    let rkN:ℕ:=rkDiffNat 2 c.m c.s k
    if Nat.ble (c.vx*rkN+c.ua*mDenNat) unNat then true
    else
     allNat (2*k+1) fun rr=>
      allNat (rr+1) fun rq=>
       let h1:ℕ:=c.ua-(c.vq*rq+c.vg1*(rr-rq)+c.vh1*(2*k-1-rr))
       let baseSub:ℕ:=
        c.vu*(2*k-2-rr-rq) +
        c.vlcq*(rq-2) +
        c.vlcg1*(rr-rq-4) +
        c.vlch1*(2*k-1-rr-4) +
        c.vrq*resOrdExact 4 (2*k-1-rr) 2 rq
       if Nat.ble (c.vx*rkN+h1*mDenNat) (unNat+baseSub*mDenNat) then true
       else
        let rf0q:ℕ:=if k == 14 then 4*k+11*rq-22 else t3_2BVrf0Sub 2 k rq
        let rf0g1:ℕ:=if k == 14 then 8*k+11*(rr-rq)-44 else t3_2BVrf0Sub 4 k (rr-rq)
        Nat.ble (c.vx*rkN+h1*mDenNat)
         (unNat+(baseSub+c.vrf0q*rf0q+c.vrf0g1*rf0g1)*mDenNat)
  let epOk:Bool:=checkT3_2BTri c c.cLoNum c.cLoDen && checkT3_2BTri c c.cHiNum c.cHiDen
  let capOk:Bool:=
   if c.m == 0 then true
   else checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1
  sA && sB && sC && sD && ptOk && epOk && capOk
