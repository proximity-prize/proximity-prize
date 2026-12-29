import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ukI
open Polynomial ubi ubw umb ucq
open ubl
open ukM (A)
open u1Q (enabled upper upperSafe u5v uACb uACc uACa)
open usf
open udo
open uke
open u1P
open ubx (linePow ufs)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
private def pointEnabled (_ _ _:ℕ):Bool:=true
def vquotLbQ (d m s:ℕ) (c:ℚ):ℚ:=
 if pointEnabled d m s then
  let W:=2*A*m-1
  ((udw wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-c*wY))/((N:ℚ)*m*m)
 else uwN.vquotLbQ (2*A*m-1) d m s c
def vquotNum (d m s:ℕ) (cNum cDen:ℤ):ℤ:=
 if pointEnabled d m s then
  let W:=2*A*m-1
  (uz0.exactCount wY W s:ℤ)*(8*(wY:ℤ)*cDen*cDen)-
   max (8*(wY:ℤ)*cDen*cDen) (uz0.sharp wY W (s-d) ((W:ℤ)*cDen-cNum*wY) cDen)
 else
  let W:=2*A*m-1
  (uz0.exactCount wY W s:ℤ)*(8*(wY:ℤ)*cDen*cDen)-
   udo.uAP9 wY (s-d) ((W:ℤ)*cDen-cNum*wY) cDen
theorem u9G (d m s:ℕ) (hm:0< m) {lo hi c:ℚ}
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
  have hconv:=uACb wY W (s-d) ((W:ℚ)-lo*wY) ((W:ℚ)-hi*wY) t ht0 ht1
  rw[←hW] at hconv
  change (1-t)*(((udw wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-lo*wY))/D)+
   t*(((udw wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-hi*wY))/D)≤_
  rw[show ∀ v l r:ℚ,(1-t)*((v-l)/D)+t*((v-r)/D)=(v-((1-t)*l+t*r))/D from
   fun _ _ _=> by ring]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hconv _) dpos.le
 ·exact uwN.u9G _ d m s hm hlo hhi hlt
theorem uAQA (d m s WF:ℕ) (hm:0< m) (hW:WF≤2*A*m-1)
  {c:ℚ} (hc:c*wY≤ WF):
  vquotLbQ d m s c ≤
   ((udw wY (2*A*m-1) s-udw wY (2*A*m-1-WF) (s-d):ℕ):ℚ)/
    ((N:ℚ)*m*m):=by
 unfold vquotLbQ
 split_ifs
 ·let W:=2*A*m-1
  have sub_le:((W-WF:ℕ):ℚ)≤(W:ℚ)-c*wY:=by rw[Nat.cast_sub hW];linarith only[hc]
  have hup:=uACc wY W (W-WF) (s-d) ((W:ℚ)-c*wY) (by decide) (Nat.sub_le _ _) sub_le
  have exact_cast:(udw wY W s:ℚ)-(udw wY (W-WF) (s-d):ℚ) ≤
    ((udw wY W s-udw wY (W-WF) (s-d):ℕ):ℚ):=by
   by_cases h:udw wY (W-WF) (s-d)≤ udw wY W s
   ·rw[Nat.cast_sub h]
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)
  exact div_le_div_of_nonneg_right ((sub_le_sub_left (hup.trans (le_max_right (1:ℚ) _)) _).trans exact_cast) (by positivity)
 ·have h:=uwN.uAQA _ d m s WF hm hW hc
  exact h.trans (div_le_div_of_nonneg_right (by
   by_cases h:udw wY (2*A*m-1-WF) (s-d)≤udw wY (2*A*m-1) s
   ·rw[Nat.cast_sub h]
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)) (by positivity))
theorem uAnP (d m s:ℕ) (hm:0< m) (cNum cDen:ℤ) (hDen:0< cDen):
  (vquotNum d m s cNum cDen:ℚ)/(udo.vquotDen m cDen:ℚ)=
   vquotLbQ d m s ((cNum:ℚ)/cDen):=by
 unfold vquotNum vquotLbQ
 simp only [uz0.uAEt, uz0.sharp_eq wY _ _ _ _ (by decide) hDen]
 split_ifs
 ·unfold udo.vquotDen
  let W:=2*A*m-1
  have den:(0:ℚ)< cDen:=by exact_mod_cast hDen
  have wm:(0:ℚ)< wY:=by decide
  have nm:(0:ℚ)< N:=by decide
  have mm:(0:ℚ)< m:=by exact_mod_cast hm
  have hz:(W:ℚ)-(cNum:ℚ)/cDen*wY =
    ((((W:ℤ)*cDen-cNum*wY:ℤ):ℚ))/cDen:=by
   push_cast
   field_simp[den.ne']
  change _=((udw wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-(cNum:ℚ)/cDen*wY))/_
  rw[hz,←uACa wY W (s-d) _ cDen (by decide) hDen]
  unfold u5v
  push_cast
  field_simp[den.ne',wm.ne',nm.ne',mm.ne']
  ring
 ·unfold udo.vquotDen uwN.vquotLbQ
  let W:=2*A*m-1
  have den:(0:ℚ)< cDen:=by exact_mod_cast hDen
  have wm:(0:ℚ)< wY:=by decide
  have nm:(0:ℚ)< N:=by decide
  have mm:(0:ℚ)< m:=by exact_mod_cast hm
  have hz:(W:ℚ)-(cNum:ℚ)/cDen*wY =
    ((((W:ℤ)*cDen-cNum*wY:ℤ):ℚ))/cDen:=by
   push_cast
   field_simp[den.ne']
  change _=((udw wY W s:ℚ)-uqX wY ((W:ℚ)-(cNum:ℚ)/cDen*wY) (s-d))/_
  rw[hz,←udo.uBP4 wY (s-d) (by decide) _ _ hDen]
  push_cast
  field_simp[den.ne',wm.ne',nm.ne',mm.ne']
  ring
theorem uBP6 (d m s W_F:ℕ) (hm:0 < m)
  {c:ℚ} (hc:c*(wY:ℚ)≤(W_F:ℚ)):
  vquotLbQ d m s c ≤
   ((udw wY (2*A*m-1) s-udw wY (2*A*m-1-W_F) (s-d):ℕ):ℚ) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
 by_cases hW:W_F≤2*A*m-1
 ·exact uAQA d m s W_F hm hW hc
 ·have hsub0:2*A*m-1-W_F=0:=by omega
  rw[hsub0,u9F wY (s-d) (by norm_num[wY])]
  have hNm2:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
   have hN:(0:ℚ)<(N:ℚ):=by norm_num[N]
   have hmQ:(0:ℚ)<(m:ℚ):=by exact_mod_cast hm
   positivity
  have h1_le:(1:ℚ)≤uqX wY (((2*A*m-1:ℕ):ℚ)-c*(wY:ℚ)) (s-d):=
   uCcc wY _ (s-d) (by norm_num[wY])
  have hv_ge1:1≤udw wY (2*A*m-1) s:=by
   have:=uACd wY s (by norm_num[wY]) (Nat.zero_le (2*A*m-1))
   rwa [u9F wY s (by norm_num[wY])] at this
  unfold vquotLbQ
  split_ifs
  ·apply div_le_div_of_nonneg_right _ hNm2.le
   rw[Nat.cast_sub hv_ge1,Nat.cast_one]
   unfold u1Q.upperSafe
   linarith only[le_max_left (1:ℚ)
    (u1Q.upper wY (2*A*m-1) (s-d) (((2*A*m-1:ℕ):ℚ)-c*wY))]
  ·unfold uwN.vquotLbQ
   apply div_le_div_of_nonneg_right _ hNm2.le
   rw[Nat.cast_sub hv_ge1,Nat.cast_one]
   linarith only[h1_le]
def interpolationWeight (m:ℕ):ℕ:=2*A*m-1
def resultantDegree (d m s cHiNum cHiDen:ℕ):ℕ:=
 (d*interpolationWeight m+s*(ceilDivNat (cHiNum*wY) cHiDen-d*(wY-1)))/wY
def u8m (d:ℕ):ℕ:=if d=1 then 468 else 195
/- The same exact count is used by both the height and endpoint
   certificates. It already combines the two values of the inner index. -/
def uAnN (w W s : ℕ) : ℕ := uz0.exactCount w W s
theorem uD06 (w W s : ℕ) : uAnN w W s = udw w W s :=
 uz0.uAEt w W s
/- Cross multiplication suffices for both upper bounds. The formulas are
   evaluated on naturals, so there are no intermediate rational reductions. -/
def uASN (r u v m a b : ℕ) : ℕ :=
 ceilDivNat ((r*u*N+v)*b) (N*m*m*a) + 1
theorem uBW9 (r u v m a b : ℕ) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
 ((r : ℚ)*u+(v:ℚ)/N)/((m:ℚ)*m*((a:ℚ)/b)) + 1 ≤ (uASN r u v m a b : ℚ) := by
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
 unfold uASN
 rw [Nat.cast_add, Nat.cast_one]
 refine add_le_add ?_ le_rfl
 change ((r:ℚ)*u+(v:ℚ)/N)/((m:ℚ)*m*((a:ℚ)/b)) ≤ (c:ℚ)
 have hNQ : (0:ℚ)<N := by exact_mod_cast hN
 have hmQ : (0:ℚ)<m := by exact_mod_cast hm
 have haQ : (0:ℚ)<a := by exact_mod_cast ha
 have hbQ : (0:ℚ)<b := by exact_mod_cast hb
 field_simp
 linarith only [cast]
theorem uBXA (r u q x v m a b : ℕ) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
 ((r : ℚ)*u+(q:ℚ)*x*v/N)/((m:ℚ)*m*((a:ℚ)/b)) + 1 ≤ (uASN r u (q*x*v) m a b : ℚ) := by
 have h := uBW9 r u (q*x*v) m a b hm ha hb
 simpa only [Nat.cast_mul] using h
def auxiliaryHeight (d m s cHiNum cHiDen δNum δDen q:ℕ):ℕ:=
 let W:=interpolationWeight m
 let V:=uAnN wY W s - uAnN wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d)
 max ((u8m d)+q*(W/wY))
  (uASN (uun m (s-d)) (u8m d) (q*(W/wY)*V) m δNum δDen)
def priceLimit (d:ℕ):ℕ:=
 if d=1 then 1199999999999979000 else 8999990000000000000
def u2i (q B H : ℕ) : ℕ :=
 ((2*B-1)*H+q*1048576*B)*428245+
  1048577*(q*B+H*(1+2097149*(2*B-1)+2*(B-2097151)))
theorem uAkb (q B H L : ℕ) (hB : 0 < B) (h : u2i q B H ≤ L*428245) :
 urM.uhQ q B H ≤ (L : ℚ) := by
 have hh : (u2i q B H:ℚ) ≤ ((L*428245 : ℕ) : ℚ) := by exact_mod_cast h
 have hpos : 1 ≤ 2*B := by omega
 unfold u2i at hh
 push_cast [Nat.cast_sub hpos] at hh
 change (2*(B:ℚ)-1)*(H:ℚ) + (((1048577:ℕ):ℚ)/((428245:ℕ):ℚ)) *
     ((q:ℚ)*(B:ℚ)+(H:ℚ)*(1+(2*((1048575:ℕ):ℚ)-1)*(2*(B:ℚ)-1)+
       2*((B-2097151:ℕ):ℚ))) + (q:ℚ)*((1048576:ℕ):ℚ)*(B:ℚ) ≤ (L:ℚ)
 simp only [Nat.cast_ofNat]
 linarith only [hh]
def checkPrice (d m s cHiNum cHiDen δNum δDen q:ℕ):Bool:=
 let H:=d*auxiliaryHeight d m s cHiNum cHiDen δNum δDen q+s*(u8m d)
 let B:=resultantDegree d m s cHiNum cHiDen
 decide (0 < B ∧ H ≤ priceLimit d ∧ u2i q B H ≤ priceLimit d*428245 ∧ B≤1_500_000_000_000)
theorem uAri {d m s cHiNum cHiDen δNum δDen q:ℕ}
 (hc : checkPrice d m s cHiNum cHiDen δNum δDen q=true) :
 let H:=d*auxiliaryHeight d m s cHiNum cHiDen δNum δDen q+s*(u8m d)
 let B:=resultantDegree d m s cHiNum cHiDen
 max (H:ℚ) (urM.uhQ q B H) ≤ (priceLimit d:ℚ)∧B≤1_500_000_000_000 := by
 unfold checkPrice at hc
 obtain ⟨pos, ht, hp, deg⟩ := of_decide_eq_true hc
 exact ⟨max_le (Nat.cast_le.mpr ht) (uAkb _ _ _ _ pos hp), deg⟩
def uASZ (c:T1Cert) (cNum cDen:ℕ):Bool:=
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
noncomputable def u1l (c:T1Cert):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<1 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else
  let dp:ℕ:=max c.d0Eff (c.d1+1)
  let K0:ℕ:=dp+3
  let hasRes:Bool:=decide (2≤c.d1)
  let mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
  let slopeNum:ℤ:=ujd 1 c.m c.s K0-ujd 1 c.m c.s (K0-1)
  let slopeOk:Bool:=
   (c.vx:ℤ)*slopeNum ≤
    (2*(c.vlc1:ℤ)+if hasRes then 2*((c.d1:ℤ)+(dp:ℤ))*(c.vres:ℤ) else 0)*mDen
  let ptOk:Bool:=
   allNat (K0+1) fun k=>
    let rkN:ℤ:=ujd 1 c.m c.s k
    let h1:ℤ:=max 0 ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k-1:ℕ):ℤ))
    let resTerm:ℤ:=if hasRes then (c.vres:ℤ)*(upu c.d1 c.d0Eff k:ℤ) else 0
    let lhs:ℤ:=
     (c.vx:ℤ)*rkN+(h1-(c.vlc1:ℤ)*((2*k-1-c.d1:ℕ):ℤ)-resTerm)*mDen
    lhs≤c.unNum
  let epOk:Bool:=
   uASZ c c.cLoNum c.cLoDen && uASZ c c.cHiNum c.cHiDen
  let capOk:Bool:=
   if c.m == 0 then true
   else
    checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 &&
    (!c.hasCap2 || checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2)
  slopeOk && ptOk && epOk && capOk
def uASa (c:T2Cert) (cNum cDen:ℕ):Bool:=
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
noncomputable def uAD5 (c:T2Cert):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else
  let K0:ℕ:=max c.d1 c.d2+3
  let hasRes:Bool:=decide (1≤c.d1∧2≤c.d2)
  let mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
  let slopeNum:ℤ:=ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)
  let slopeOk:Bool:=
   (c.vx:ℤ)*slopeNum ≤
    (2*(c.vlc1:ℤ)+2*(c.vlc2:ℤ) +
     if hasRes then 2*((c.d1:ℤ)+(c.d2:ℤ))*(c.vres:ℤ) else 0)*mDen
  let ptOk:Bool:=
   allNat (K0+1) fun k=>
    let rkN:ℤ:=ujd 2 c.m c.s k
    let h1:ℤ:=max 0 ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*k-2:ℕ):ℤ))
    let resTerm:ℤ:=if hasRes then (c.vres:ℤ)*(ug0 c.d1 (2*k-1) c.d2 (2*k-2):ℤ) else 0
    let lhs:ℤ:=
     (c.vx:ℤ)*rkN +
      (h1-(c.vlc1:ℤ)*((2*k-1-c.d1:ℕ):ℤ) -
       (c.vlc2:ℤ)*((2*k-2-c.d2:ℕ):ℤ)-resTerm)*mDen
    lhs≤c.unNum
  let epOk:Bool:=
   uASa c c.cLoNum c.cLoDen && uASa c c.cHiNum c.cHiDen
  let capOk:Bool:=
   if c.m == 0 then true
   else checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1
  slopeOk && ptOk && epOk && capOk
def uAAA (c:T3Cert) (cNum cDen cgNum cgDen:ℕ):Bool:=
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
private lemma ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle; exact Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr (by omega)))
private lemma blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  by_contra hlt; exact Bool.false_ne_true (h.symm.trans (Nat.blt_eq.mpr (by omega)))
private lemma nbeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  beq_eq_false_iff_ne.mpr h
private def minN (a b : ℕ) : ℕ := @Bool.casesOn (fun _ => ℕ) (Nat.ble a b) b a
private def maxN (a b : ℕ) : ℕ := @Bool.casesOn (fun _ => ℕ) (Nat.ble a b) a b
private lemma minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN
  cases h : Nat.ble a b
  · have := ble_false h; dsimp only; omega
  · have := Nat.ble_eq.mp h; dsimp only; omega
private lemma maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN
  cases h : Nat.ble a b
  · have := ble_false h; dsimp only; omega
  · have := Nat.ble_eq.mp h; dsimp only; omega
private def sumTriF (n : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.mul n (Nat.add n 1)) (Nat.add n 2)) 6
private def uunF (m s : ℕ) : ℕ :=
  let n0 := minN (Nat.add s 1) m
  let n1 := minN s m
  let n2 := minN (Nat.sub s 1) m
  let stM := sumTriF m
  let a0 := Nat.sub stM (sumTriF (Nat.sub m n0))
  let a1 := Nat.sub stM (sumTriF (Nat.sub m n1))
  let sm := Nat.sub s 1
  let n2m1 := Nat.sub n2 1
  let sp := Nat.sub
    (Nat.add (Nat.mul (Nat.mul sm m) n2)
             (Nat.div (Nat.mul (Nat.mul n2 n2m1) (Nat.sub (Nat.add n2 n2) 1)) 6))
    (Nat.mul (Nat.add sm m) (Nat.div (Nat.mul n2 n2m1) 2))
  Nat.add (Nat.add a0 a1) sp
private lemma uunF_eq (m s : ℕ) : uunF m s = uun m s := by
  unfold uunF uun sumTriF sumTri sumProd
  simp only [minN_eq]
  have h2 : min (s - 1) m + min (s - 1) m = 2 * min (s - 1) m := by omega
  change (m * (m + 1) * (m + 2) / 6 - (m - min (s + 1) m) * (m - min (s + 1) m + 1) * (m - min (s + 1) m + 2) / 6) +
         (m * (m + 1) * (m + 2) / 6 - (m - min s m) * (m - min s m + 1) * (m - min s m + 2) / 6) +
         ((s - 1) * m * min (s - 1) m + min (s - 1) m * (min (s - 1) m - 1) * (min (s - 1) m + min (s - 1) m - 1) / 6 -
          (s - 1 + m) * (min (s - 1) m * (min (s - 1) m - 1) / 2)) = _
  rw [h2]
private def ug0F (df mf dg mg : ℕ) : ℕ :=
  @Bool.casesOn (fun _ => ℕ) (Nat.beq df 0)
    (@Bool.casesOn (fun _ => ℕ) (Nat.beq dg 0)
      (Nat.sub (Nat.add (Nat.add (Nat.mul dg mf) (Nat.mul df mg))
        (Nat.mul (Nat.sub df mf) (Nat.sub dg mg))) (Nat.mul df dg))
      (Nat.mul df mg))
    (Nat.mul dg mf)
private lemma ug0F_eq (df mf dg mg : ℕ) : ug0F df mf dg mg = ug0 df mf dg mg := by
  unfold ug0F ug0
  by_cases h1 : df = 0
  · subst h1; rfl
  · have hb1 : Nat.beq df 0 = false := nbeq_false h1
    rw [hb1]
    by_cases h2 : dg = 0
    · subst h2; simp only [h1, ↓reduceIte]; rfl
    · have hb2 : Nat.beq dg 0 = false := nbeq_false h2
      rw [hb2]; simp only [h1, h2, ↓reduceIte]; rfl
private def uttF (df mf dg mg : ℕ) : ℕ :=
  @Bool.casesOn (fun _ => ℕ) (Nat.beq df 0)
    (@Bool.casesOn (fun _ => ℕ) (Nat.beq dg 0)
      (let k := Nat.mul df dg
       let hf := Nat.div mf 2
       let hg := Nat.div mg 2
       let c2 := Nat.add (Nat.mul dg (minN df hf)) (Nat.mul df (minN dg hg))
       let c1f := @Bool.casesOn (fun _ => ℕ) (Nat.beq (Nat.mod mf 2) 1) 0
                    (@Bool.casesOn (fun _ => ℕ) (Nat.blt hf df) 0 dg)
       let c1g := @Bool.casesOn (fun _ => ℕ) (Nat.beq (Nat.mod mg 2) 1) 0
                    (@Bool.casesOn (fun _ => ℕ) (Nat.blt hg dg) 0 df)
       let t2 := minN k c2
       let t1 := minN (Nat.sub k t2) (Nat.add c1f c1g)
       Nat.sub (Nat.add (Nat.mul dg mf) (Nat.mul df mg)) (Nat.add (Nat.add t2 t2) t1))
      (Nat.mul df mg))
    (Nat.mul dg mf)
private lemma uttF_eq (df mf dg mg : ℕ) : uttF df mf dg mg = utt df mf dg mg := by
  unfold uttF utt
  by_cases h1 : df = 0
  · subst h1; rfl
  · have hb1 : Nat.beq df 0 = false := nbeq_false h1
    have h1b : (df == 0) = false := hb1
    rw [hb1, h1b]
    by_cases h2 : dg = 0
    · subst h2; rfl
    · have hb2 : Nat.beq dg 0 = false := nbeq_false h2
      have h2b : (dg == 0) = false := hb2
      rw [hb2, h2b]
      simp only [Bool.false_eq_true, ↓reduceIte, minN_eq]
      have hcf :
        (@Bool.casesOn (fun _ => ℕ) (Nat.beq (Nat.mod mf 2) 1) 0
          (@Bool.casesOn (fun _ => ℕ) (Nat.blt (Nat.div mf 2) df) 0 dg)) =
        (if (mf % 2 == 1 && decide (mf / 2 < df)) = true then dg else 0) := by
        cases hm : Nat.beq (mf % 2) 1
        · change 0 = if ((Nat.beq (mf % 2) 1) && decide (mf / 2 < df)) = true then dg else 0
          rw [hm]; rfl
        · cases hl : Nat.blt (mf / 2) df
          · have hnl : ¬ (mf / 2 < df) := by have := blt_false hl; omega
            change 0 = if ((Nat.beq (mf % 2) 1) && decide (mf / 2 < df)) = true then dg else 0
            rw [hm, decide_eq_false hnl]; rfl
          · have hlt : mf / 2 < df := Nat.blt_eq.mp hl
            change dg = if ((Nat.beq (mf % 2) 1) && decide (mf / 2 < df)) = true then dg else 0
            rw [hm, decide_eq_true hlt]; rfl
      have hcg :
        (@Bool.casesOn (fun _ => ℕ) (Nat.beq (Nat.mod mg 2) 1) 0
          (@Bool.casesOn (fun _ => ℕ) (Nat.blt (Nat.div mg 2) dg) 0 df)) =
        (if (mg % 2 == 1 && decide (mg / 2 < dg)) = true then df else 0) := by
        cases hm : Nat.beq (mg % 2) 1
        · change 0 = if ((Nat.beq (mg % 2) 1) && decide (mg / 2 < dg)) = true then df else 0
          rw [hm]; rfl
        · cases hl : Nat.blt (mg / 2) dg
          · have hnl : ¬ (mg / 2 < dg) := by have := blt_false hl; omega
            change 0 = if ((Nat.beq (mg % 2) 1) && decide (mg / 2 < dg)) = true then df else 0
            rw [hm, decide_eq_false hnl]; rfl
          · have hlt : mg / 2 < dg := Nat.blt_eq.mp hl
            change df = if ((Nat.beq (mg % 2) 1) && decide (mg / 2 < dg)) = true then df else 0
            rw [hm, decide_eq_true hlt]; rfl
      change dg * mf + df * mg -
        ((min (df * dg) (dg * min df (mf / 2) + df * min dg (mg / 2)) +
          min (df * dg) (dg * min df (mf / 2) + df * min dg (mg / 2))) +
         min (df * dg - min (df * dg) (dg * min df (mf / 2) + df * min dg (mg / 2)))
           ((@Bool.casesOn (fun _ => ℕ) (Nat.beq (Nat.mod mf 2) 1) 0
              (@Bool.casesOn (fun _ => ℕ) (Nat.blt (Nat.div mf 2) df) 0 dg)) +
            (@Bool.casesOn (fun _ => ℕ) (Nat.beq (Nat.mod mg 2) 1) 0
              (@Bool.casesOn (fun _ => ℕ) (Nat.blt (Nat.div mg 2) dg) 0 df)))) = _
      rw [hcf, hcg]
      have h2t : ∀ x : ℕ, x + x = 2 * x := fun x => by omega
      rw [h2t]
private lemma ug0_mono_d0 (d0 dS m1 dg rr : ℕ) (h : d0 ≤ dS) :
    ug0 dS m1 dg rr ≤ ug0 d0 m1 dg rr + (dS - d0) * (rr - dg) := by
  by_cases hdg : dg = 0
  · subst hdg; unfold ug0
    by_cases hd0 : d0 = 0 <;> by_cases hdS : dS = 0 <;>
      simp only [hd0, hdS, ↓reduceIte, Nat.sub_zero, Nat.zero_mul]
    · omega
    · omega
    · omega
    · zify [h]; ring_nf; omega
  · by_cases hr : dg ≤ rr
    · unfold ug0
      have hdg0 : dg - rr = 0 := by omega
      by_cases hd0 : d0 = 0 <;> by_cases hdS : dS = 0 <;>
        simp only [hd0, hdS, hdg, hdg0, ↓reduceIte, Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
      · omega
      · have hle : dS * dg ≤ dg * m1 + dS * rr := by nlinarith
        zify [hle, hr]; nlinarith
      · omega
      · have hle0 : d0 * dg ≤ dg * m1 + d0 * rr := by nlinarith
        have hleS : dS * dg ≤ dg * m1 + dS * rr := by nlinarith
        zify [hle0, hleS, h, hr]; nlinarith
    · have hrr0 : rr - dg = 0 := by omega
      rw [hrr0, Nat.mul_zero, Nat.add_zero]
      unfold ug0
      by_cases hd0 : d0 = 0
      · subst hd0; simp only [↓reduceIte]
        by_cases hdS : dS = 0
        · subst hdS; simp
        · simp only [hdS, hdg, ↓reduceIte]
          by_cases hSm : dS ≤ m1
          · have h0 : dS - m1 = 0 := by omega
            rw [h0, Nat.zero_mul, Nat.add_zero]
            have : dS * rr ≤ dS * dg := Nat.mul_le_mul_left dS (by omega)
            omega
          · have hlt : m1 ≤ dS := by omega
            have hle1 : rr ≤ dg := by omega
            have hle2 : dS * dg ≤ dg * m1 + dS * rr + (dS - m1) * (dg - rr) := by
              zify [hlt, hle1]; nlinarith
            zify [hlt, hle1, hle2]; nlinarith
      · have hdS : dS ≠ 0 := by omega
        simp only [hd0, hdS, hdg, ↓reduceIte]
        have hle1 : rr ≤ dg := by omega
        by_cases h0m : d0 ≤ m1 <;> by_cases hSm : dS ≤ m1
        · have e0 : d0 - m1 = 0 := by omega
          have eS : dS - m1 = 0 := by omega
          rw [e0, eS, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
          have a0 : d0 * dg ≤ dg * m1 + d0 * rr := by nlinarith
          have aS : dS * dg ≤ dg * m1 + dS * rr := by nlinarith
          zify [a0, aS, hle1, h]; nlinarith
        · have e0 : d0 - m1 = 0 := by omega
          rw [e0, Nat.zero_mul, Nat.add_zero]
          have hltS : m1 ≤ dS := by omega
          have a0 : d0 * dg ≤ dg * m1 + d0 * rr := by nlinarith
          have aS : dS * dg ≤ dg * m1 + dS * rr + (dS - m1) * (dg - rr) := by
            zify [hltS, hle1]; nlinarith
          zify [a0, aS, hltS, hle1, h0m]; nlinarith
        · omega
        · have hlt0 : m1 ≤ d0 := by omega
          have hltS : m1 ≤ dS := by omega
          have a0 : d0 * dg ≤ dg * m1 + d0 * rr + (d0 - m1) * (dg - rr) := by
            zify [hlt0, hle1]; nlinarith
          have aS : dS * dg ≤ dg * m1 + dS * rr + (dS - m1) * (dg - rr) := by
            zify [hltS, hle1]; nlinarith
          zify [a0, aS, hlt0, hltS, hle1]; nlinarith
private lemma foldl_min_le_mem (l : List ℕ) (init x : ℕ) (hx : x ∈ l) :
    l.foldl Nat.min init ≤ x := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | ht
    · have hle : ∀ (l' : List ℕ) (z : ℕ), l'.foldl Nat.min z ≤ z := by
        intro l'; induction l' with
        | nil => intro _; exact le_rfl
        | cons b bs ih' => intro z; simp only [List.foldl_cons]; exact (ih' _).trans (Nat.min_le_left _ _)
      exact (hle t _).trans (Nat.min_le_right _ _)
    · exact ih _ ht
private lemma le_foldl_min (l : List ℕ) (init a : ℕ) (hi : a ≤ init) (hl : ∀ x ∈ l, a ≤ x) :
    a ≤ l.foldl Nat.min init := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (Nat.min init x) (Nat.le_min.mpr ⟨hi, hl x (by simp)⟩) (fun y hy => hl y (by simp [hy]))
private def ujaF (mode dg dStarEff k rr : ℕ) : ℕ :=
  @Bool.casesOn (fun _ => ℕ) (Nat.beq k 0)
    (@Bool.casesOn (fun _ => ℕ) (Nat.beq mode 3)
      (@Bool.casesOn (fun _ => ℕ) (Nat.beq mode 1 || Nat.beq mode 2)
        (Nat.sub (uttF dStarEff (Nat.add (Nat.mul 4 k) 4) (Nat.div dg 2) rr) (Nat.add dg dg))
        (let vk := Nat.sub (uttF dStarEff (Nat.add (Nat.mul 4 k) 4) (Nat.div dg 2) rr) (Nat.add dg dg)
         let vp := ug0F dStarEff (Nat.sub (Nat.add k k) 2) dg rr
         maxN vk vp))
      (uja mode dg dStarEff k rr))
    0
private lemma ujaF_eq (mode dg dStarEff k rr : ℕ) : ujaF mode dg dStarEff k rr = uja mode dg dStarEff k rr := by
  unfold ujaF
  by_cases hk : k = 0
  · subst hk; rfl
  · have hkb : Nat.beq k 0 = false := nbeq_false hk
    rw [hkb]
    by_cases hm3 : mode = 3
    · subst hm3; rfl
    · have hm3b : Nat.beq mode 3 = false := nbeq_false hm3
      rw [hm3b]
      unfold uja
      have hkb' : (k == 0) = false := hkb
      have hm3b' : (mode == 3) = false := hm3b
      rw [hkb', hm3b']; simp only [Bool.false_eq_true, ↓reduceIte]
      have h2dg : dg + dg = 2 * dg := by omega
      have h2k : k + k = 2 * k := by omega
      by_cases hm12 : (mode == 1 || mode == 2) = true
      · have hm12' : (Nat.beq mode 1 || Nat.beq mode 2) = true := hm12
        rw [hm12', hm12]; simp only [↓reduceIte, maxN_eq, uttF_eq, ug0F_eq]
        change max (utt dStarEff (4 * k + 4) (dg / 2) rr - (dg + dg)) (ug0 dStarEff (k + k - 2) dg rr) = _
        rw [h2dg, h2k]; congr 1
        symm; apply le_antisymm
        · have hmem : ug0 dStarEff (2 * k - 2) dg rr + (dStarEff - dStarEff) * (rr - dg) ∈
            (List.range (dStarEff + 1)).map (fun d0 => ug0 d0 (2 * k - 2) dg rr + (dStarEff - d0) * (rr - dg)) :=
            List.mem_map.mpr ⟨dStarEff, List.mem_range.mpr (Nat.lt_succ_self _), rfl⟩
          have hle := foldl_min_le_mem _ (ug0 0 (2 * k - 2) dg rr + dStarEff * (rr - dg)) _ hmem
          simpa only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] using hle
        · apply le_foldl_min
          · simpa only [Nat.sub_zero] using ug0_mono_d0 0 dStarEff (2 * k - 2) dg rr (Nat.zero_le _)
          · intro x hx
            rcases List.mem_map.mp hx with ⟨d0, hd0, rfl⟩
            exact ug0_mono_d0 d0 dStarEff (2 * k - 2) dg rr (Nat.lt_succ_iff.mp (List.mem_range.mp hd0))
      · have hm12f : (mode == 1 || mode == 2) = false := Bool.eq_false_iff.mpr hm12
        have hm12f' : (Nat.beq mode 1 || Nat.beq mode 2) = false := hm12f
        rw [hm12f', hm12f]; simp only [Bool.false_eq_true, ↓reduceIte, uttF_eq]
        change utt dStarEff (4 * k + 4) (dg / 2) rr - (dg + dg) = _
        rw [h2dg]
private lemma uja_ge_lin (mode dg dStarEff k rr : ℕ)
    (hm3 : mode ≠ 3) (hdg : 0 < dg) (hds : 0 < dStarEff)
    (hdg2 : 2 * (dg / 2) = dg) (hk0 : 0 < k) (hk : dStarEff ≤ 2 * k + 2) :
    2 * dg * k + dStarEff * rr - dStarEff * dg ≤ uja mode dg dStarEff k rr := by
  have hvk : utt dStarEff (4 * k + 4) (dg / 2) rr - 2 * dg = 2 * dg * k + dStarEff * rr - dStarEff * dg := by
    rw [uABq, uAlE dStarEff (4 * k + 4) (dg / 2) rr hds (by omega) (by omega)]
    have ha : dg / 2 * (4 * k + 4) = 2 * dg * k + 2 * dg := by
      have : dg / 2 * (4 * k + 4) = 2 * (dg / 2) * (2 * k + 2) := by ring
      rw [this, hdg2]; ring
    have hb : 2 * dStarEff * (dg / 2) = dStarEff * dg := by
      have : 2 * dStarEff * (dg / 2) = dStarEff * (2 * (dg / 2)) := by ring
      rw [this, hdg2]
    rw [ha, hb, Nat.sub_sub]
    have hc : 2 * dg * k + 2 * dg + dStarEff * rr = (2 * dg * k + dStarEff * rr) + 2 * dg := by ring
    rw [hc, Nat.add_sub_add_right]
  unfold uja
  have hkb : (k == 0) = false := nbeq_false (Nat.ne_of_gt hk0)
  have hm3b : (mode == 3) = false := nbeq_false hm3
  rw [hkb, hm3b]; simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · rw [hvk]; exact Nat.le_max_left _ _
  · rw [hvk]
private noncomputable def allNatF (n : ℕ) (p : ℕ → Bool) : Bool :=
  @Nat.rec (fun _ => Bool) true (fun k ih => @Bool.casesOn (fun _ => Bool) (p k) false ih) n
private lemma allNatF_eq (n : ℕ) (p : ℕ → Bool) : allNatF n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allNatF]
  | succ n ih =>
    change (@Bool.casesOn (fun _ => Bool) (p n) false (allNatF n p)) = true ↔ ∀ i < n + 1, p i = true
    cases h : p n
    · simp only [Bool.false_eq_true, false_iff, not_forall]
      exact ⟨n, Nat.lt_succ_self n, by simp [h]⟩
    · simp only [ih]
      constructor
      · intro hlt i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
        · exact hlt i h1
        · exact h
      · intro hall i hi; exact hall i (Nat.lt_succ_of_lt hi)
private lemma int_aff_le {a b r : ℕ} (ha : a ≤ r) (hb : r ≤ b)
    {L A B : ℤ} (h1 : L ≤ A + B * (a : ℤ)) (h2 : L ≤ A + B * (b : ℤ)) :
    L ≤ A + B * (r : ℤ) := by
  by_cases hab : a = b
  · subst hab; rwa [show r = a by omega]
  · have hbr : (0 : ℤ) ≤ (b : ℤ) - (r : ℤ) := by omega
    have hra : (0 : ℤ) ≤ (r : ℤ) - (a : ℤ) := by omega
    have m1 := mul_le_mul_of_nonneg_left h1 hbr
    have m2 := mul_le_mul_of_nonneg_left h2 hra
    have hpos : (0 : ℤ) < (b : ℤ) - (a : ℤ) := by omega
    nlinarith
private def linOk (dg dh1 dh2 dStarEff vlcg vlch1 vlch2 vrh vrf0 mDen need k2m1 k2m2 dg2k dsdg : ℕ)
    (doRh useRf : Bool) (a b : ℕ) : Bool :=
  let cgOk := Nat.ble dg a
  let h1Ok := Nat.ble (Nat.add b dh1) k2m1
  let h2Ok := Nat.ble (Nat.add b dh2) k2m2
  let rhOk := @Bool.casesOn (fun _ => Bool) doRh false
    (@Bool.casesOn (fun _ => Bool) (Nat.ble b k2m2) false
      (Nat.ble (Nat.mul dh1 dh2) (Nat.add (Nat.mul dh2 (Nat.sub k2m1 b)) (Nat.mul dh1 (Nat.sub k2m2 b)))))
  let rfOk := @Bool.casesOn (fun _ => Bool) useRf false
    (Nat.ble dsdg (Nat.add dg2k (Nat.mul dStarEff a)))
  let va :=
    Nat.add (Nat.add (Nat.add (Nat.add
      (@Bool.casesOn (fun _ => ℕ) cgOk 0 (Nat.mul vlcg (Nat.sub a dg)))
      (@Bool.casesOn (fun _ => ℕ) h1Ok 0 (Nat.mul vlch1 (Nat.sub (Nat.sub k2m1 a) dh1))))
      (@Bool.casesOn (fun _ => ℕ) h2Ok 0 (Nat.mul vlch2 (Nat.sub (Nat.sub k2m2 a) dh2))))
      (@Bool.casesOn (fun _ => ℕ) rhOk 0
        (Nat.mul vrh (Nat.sub (Nat.add (Nat.mul dh2 (Nat.sub k2m1 a)) (Nat.mul dh1 (Nat.sub k2m2 a))) (Nat.mul dh1 dh2)))))
      (@Bool.casesOn (fun _ => ℕ) rfOk 0
        (Nat.mul vrf0 (Nat.sub (Nat.add dg2k (Nat.mul dStarEff a)) dsdg)))
  @Bool.casesOn (fun _ => Bool) (Nat.ble need (Nat.mul va mDen)) false
    (let vb :=
       Nat.add (Nat.add (Nat.add (Nat.add
         (@Bool.casesOn (fun _ => ℕ) cgOk 0 (Nat.mul vlcg (Nat.sub b dg)))
         (@Bool.casesOn (fun _ => ℕ) h1Ok 0 (Nat.mul vlch1 (Nat.sub (Nat.sub k2m1 b) dh1))))
         (@Bool.casesOn (fun _ => ℕ) h2Ok 0 (Nat.mul vlch2 (Nat.sub (Nat.sub k2m2 b) dh2))))
         (@Bool.casesOn (fun _ => ℕ) rhOk 0
           (Nat.mul vrh (Nat.sub (Nat.add (Nat.mul dh2 (Nat.sub k2m1 b)) (Nat.mul dh1 (Nat.sub k2m2 b))) (Nat.mul dh1 dh2)))))
         (@Bool.casesOn (fun _ => ℕ) rfOk 0
           (Nat.mul vrf0 (Nat.sub (Nat.add dg2k (Nat.mul dStarEff b)) dsdg)))
     Nat.ble need (Nat.mul vb mDen))
private def skipKFast (dg dh1 dh2 dStarEff vlcg vlch1 vlch2 vrh vrf0 mDen need k2 k2m1 k2m2 dg2k dsdg : ℕ)
    (doRh useRf : Bool) : Bool :=
  let chk := linOk dg dh1 dh2 dStarEff vlcg vlch1 vlch2 vrh vrf0 mDen need k2m1 k2m2 dg2k dsdg doRh useRf
  @Bool.casesOn (fun _ => Bool) (chk 0 k2)
    (let p1 := minN k2 dg
     @Bool.casesOn (fun _ => Bool) (@Bool.casesOn (fun _ => Bool) (chk 0 p1) false (chk p1 k2))
       (let p2 := Nat.sub k2m2 dh2
        let p3 := Nat.sub k2m1 dh1
        let lo := minN p1 p2
        let hi := maxN p1 p2
        @Bool.casesOn (fun _ => Bool)
          (@Bool.casesOn (fun _ => Bool) (chk 0 lo) false
            (@Bool.casesOn (fun _ => Bool) (chk lo hi) false (chk hi k2)))
          (let lo2 := minN p1 p3
           let hi2 := maxN p1 p3
           @Bool.casesOn (fun _ => Bool) (chk 0 lo2) false
             (@Bool.casesOn (fun _ => Bool) (chk lo2 hi2) false (chk hi2 k2)))
          true)
       true)
    true
private lemma linOk_sound (c : T3Cert) (k mDen need a b rr : ℕ)
    (hdg_pos : 0 < c.dg)
    (hds_pos : c.hasDStar = true → 0 < (if c.mode == 3 then c.dStar - 1 else c.dStar))
    (hdg_even : 2 * (c.dg / 2) = c.dg)
    (ha : a ≤ rr) (hb : rr ≤ b) :
    let dh2 := c.d2 - c.dg
    let dh1 := c.d1 - c.dg
    let dStarEff := if c.mode == 3 then c.dStar - 1 else c.dStar
    let doRh := decide (1 ≤ dh1 ∧ 2 ≤ dh2) && (c.vrh != 0)
    let doRf0 := c.hasDStar && (c.vrf0 != 0)
    let useRf := doRf0 && (!(c.mode == 3)) && Nat.blt 0 k && Nat.ble dStarEff (2 * k + 2)
    linOk c.dg dh1 dh2 dStarEff c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 mDen need
      (2 * k - 1) (2 * k - 2) (c.dg * (2 * k)) (dStarEff * c.dg) doRh useRf a b = true →
    need ≤
      (c.vlcg * (ul8.charge c.d2 c.dg c.d1 rr) +
       c.vlch1 * (2 * k - 1 - rr - dh1) +
       c.vlch2 * (2 * k - 2 - rr - dh2) +
       (if 1 ≤ dh1 ∧ 2 ≤ dh2 then c.vrh * ug0 dh1 (2 * k - 1 - rr) dh2 (2 * k - 2 - rr) else 0) +
       (if c.hasDStar = true then c.vrf0 * uja c.mode c.dg dStarEff k rr else 0) +
       (if c.mode = 2 then c.vh11 * (2 * k - 2 - rr) else 0)) * mDen := by
  intro dh2 dh1 dStarEff doRh doRf0 useRf hlin
  unfold linOk at hlin
  set cgOk := Nat.ble c.dg a
  set h1Ok := Nat.ble (b + dh1) (2 * k - 1)
  set h2Ok := Nat.ble (b + dh2) (2 * k - 2)
  set rhOk := @Bool.casesOn (fun _ => Bool) doRh false
    (@Bool.casesOn (fun _ => Bool) (Nat.ble b (2 * k - 2)) false
      (Nat.ble (dh1 * dh2) (dh2 * (2 * k - 1 - b) + dh1 * (2 * k - 2 - b))))
  set rfOk := @Bool.casesOn (fun _ => Bool) useRf false
    (Nat.ble (dStarEff * c.dg) (c.dg * (2 * k) + dStarEff * a))
  let f (x : ℕ) : ℕ :=
    (@Bool.casesOn (fun _ => ℕ) cgOk 0 (c.vlcg * (x - c.dg))) +
    (@Bool.casesOn (fun _ => ℕ) h1Ok 0 (c.vlch1 * (2 * k - 1 - x - dh1))) +
    (@Bool.casesOn (fun _ => ℕ) h2Ok 0 (c.vlch2 * (2 * k - 2 - x - dh2))) +
    (@Bool.casesOn (fun _ => ℕ) rhOk 0 (c.vrh * (dh2 * (2 * k - 1 - x) + dh1 * (2 * k - 2 - x) - dh1 * dh2))) +
    (@Bool.casesOn (fun _ => ℕ) rfOk 0 (c.vrf0 * (c.dg * (2 * k) + dStarEff * x - dStarEff * c.dg)))
  have hva_vb : need ≤ f a * mDen ∧ need ≤ f b * mDen := by
    cases h1 : Nat.ble need (f a * mDen)
    · change (@Bool.casesOn (fun _ => Bool) (Nat.ble need (f a * mDen)) false (Nat.ble need (f b * mDen))) = true at hlin
      rw [h1] at hlin; cases hlin
    · change (@Bool.casesOn (fun _ => Bool) (Nat.ble need (f a * mDen)) false (Nat.ble need (f b * mDen))) = true at hlin
      rw [h1] at hlin
      exact ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp hlin⟩
  let A1 : ℤ := if cgOk = true then -((c.vlcg : ℤ) * c.dg) else 0
  let B1 : ℤ := if cgOk = true then (c.vlcg : ℤ) else 0
  let A2 : ℤ := if h1Ok = true then (c.vlch1 : ℤ) * ((2 * k - 1 : ℕ) - (dh1 : ℤ)) else 0
  let B2 : ℤ := if h1Ok = true then -(c.vlch1 : ℤ) else 0
  let A3 : ℤ := if h2Ok = true then (c.vlch2 : ℤ) * ((2 * k - 2 : ℕ) - (dh2 : ℤ)) else 0
  let B3 : ℤ := if h2Ok = true then -(c.vlch2 : ℤ) else 0
  let A4 : ℤ := if rhOk = true then (c.vrh : ℤ) * ((dh2 : ℤ) * (2 * k - 1 : ℕ) + (dh1 : ℤ) * (2 * k - 2 : ℕ) - (dh1 : ℤ) * dh2) else 0
  let B4 : ℤ := if rhOk = true then -((c.vrh : ℤ) * ((dh2 : ℤ) + dh1)) else 0
  let A5 : ℤ := if rfOk = true then (c.vrf0 : ℤ) * ((c.dg : ℤ) * (2 * k : ℕ) - (dStarEff : ℤ) * c.dg) else 0
  let B5 : ℤ := if rfOk = true then (c.vrf0 : ℤ) * dStarEff else 0
  have hf_eq : ∀ x, a ≤ x → x ≤ b →
      (f x : ℤ) = (A1 + A2 + A3 + A4 + A5) + (B1 + B2 + B3 + B4 + B5) * (x : ℤ) := by
    intro x hax hxb
    have t1 : ((@Bool.casesOn (fun _ => ℕ) cgOk 0 (c.vlcg * (x - c.dg)) : ℕ) : ℤ) = A1 + B1 * (x : ℤ) := by
      cases h : cgOk
      · simp [A1, B1, h]
      · have hle : c.dg ≤ x := (Nat.ble_eq.mp h).trans hax
        simp only [A1, B1, h, ↓reduceIte]; zify [hle]; ring
    have t2 : ((@Bool.casesOn (fun _ => ℕ) h1Ok 0 (c.vlch1 * (2 * k - 1 - x - dh1)) : ℕ) : ℤ) = A2 + B2 * (x : ℤ) := by
      cases h : h1Ok
      · simp [A2, B2, h]
      · have hle : x + dh1 ≤ 2 * k - 1 := by have := Nat.ble_eq.mp h; omega
        simp only [A2, B2, h, ↓reduceIte]
        have hx1 : x ≤ 2 * k - 1 := by omega
        have hx2 : dh1 ≤ 2 * k - 1 - x := by omega
        zify [hx1, hx2]; ring
    have t3 : ((@Bool.casesOn (fun _ => ℕ) h2Ok 0 (c.vlch2 * (2 * k - 2 - x - dh2)) : ℕ) : ℤ) = A3 + B3 * (x : ℤ) := by
      cases h : h2Ok
      · simp [A3, B3, h]
      · have hle : x + dh2 ≤ 2 * k - 2 := by have := Nat.ble_eq.mp h; omega
        simp only [A3, B3, h, ↓reduceIte]
        have hx1 : x ≤ 2 * k - 2 := by omega
        have hx2 : dh2 ≤ 2 * k - 2 - x := by omega
        zify [hx1, hx2]; ring
    have t4 : ((@Bool.casesOn (fun _ => ℕ) rhOk 0
        (c.vrh * (dh2 * (2 * k - 1 - x) + dh1 * (2 * k - 2 - x) - dh1 * dh2)) : ℕ) : ℤ) = A4 + B4 * (x : ℤ) := by
      cases h : rhOk
      · simp [A4, B4, h]
      · have hcond : b ≤ 2 * k - 2 ∧ dh1 * dh2 ≤ dh2 * (2 * k - 1 - b) + dh1 * (2 * k - 2 - b) := by
          dsimp only [rhOk] at h
          cases hd : doRh <;> rw [hd] at h
          · cases h
          · cases hb2 : Nat.ble b (2 * k - 2) <;> rw [hb2] at h
            · cases h
            · exact ⟨Nat.ble_eq.mp hb2, Nat.ble_eq.mp h⟩
        have hx2 : x ≤ 2 * k - 2 := hxb.trans hcond.1
        have hx1 : x ≤ 2 * k - 1 := by omega
        have hge : dh1 * dh2 ≤ dh2 * (2 * k - 1 - x) + dh1 * (2 * k - 2 - x) := by
          have m1 : dh2 * (2 * k - 1 - b) ≤ dh2 * (2 * k - 1 - x) := Nat.mul_le_mul_left dh2 (by omega)
          have m2 : dh1 * (2 * k - 2 - b) ≤ dh1 * (2 * k - 2 - x) := Nat.mul_le_mul_left dh1 (by omega)
          omega
        simp only [A4, B4, h, ↓reduceIte]
        zify [hx1, hx2, hge]; ring
    have t5 : ((@Bool.casesOn (fun _ => ℕ) rfOk 0
        (c.vrf0 * (c.dg * (2 * k) + dStarEff * x - dStarEff * c.dg)) : ℕ) : ℤ) = A5 + B5 * (x : ℤ) := by
      cases h : rfOk
      · simp [A5, B5, h]
      · have hge : dStarEff * c.dg ≤ c.dg * (2 * k) + dStarEff * x := by
          dsimp only [rfOk] at h
          cases hu : useRf <;> rw [hu] at h
          · cases h
          · have ha0 := Nat.ble_eq.mp h
            have hm := Nat.mul_le_mul_left dStarEff hax
            omega
        simp only [A5, B5, h, ↓reduceIte]
        zify [hge]; ring
    dsimp only [f]
    simp only [Nat.cast_add]
    rw [t1, t2, t3, t4, t5]; ring
  have hneed_fr : need ≤ f rr * mDen := by
    have h1Z : (need : ℤ) ≤ ((A1 + A2 + A3 + A4 + A5) * mDen) + ((B1 + B2 + B3 + B4 + B5) * mDen) * (a : ℤ) := by
      have : (need : ℤ) ≤ (f a : ℤ) * (mDen : ℤ) := by exact_mod_cast hva_vb.1
      rw [hf_eq a le_rfl (ha.trans hb)] at this; linarith
    have h2Z : (need : ℤ) ≤ ((A1 + A2 + A3 + A4 + A5) * mDen) + ((B1 + B2 + B3 + B4 + B5) * mDen) * (b : ℤ) := by
      have : (need : ℤ) ≤ (f b : ℤ) * (mDen : ℤ) := by exact_mod_cast hva_vb.2
      rw [hf_eq b (ha.trans hb) le_rfl] at this; linarith
    have hrZ := int_aff_le ha hb h1Z h2Z
    have hrZ' : (need : ℤ) ≤ (f rr : ℤ) * (mDen : ℤ) := by
      rw [hf_eq rr ha hb]; linarith
    exact_mod_cast hrZ'
  refine hneed_fr.trans (Nat.mul_le_mul_right mDen ?_)
  dsimp only [f]
  have s1 : (@Bool.casesOn (fun _ => ℕ) cgOk 0 (c.vlcg * (rr - c.dg))) ≤
      c.vlcg * ul8.charge c.d2 c.dg c.d1 rr := by
    cases cgOk
    · exact Nat.zero_le _
    · apply Nat.mul_le_mul_left
      unfold ul8.charge; split_ifs
      · exact Nat.le_max_left _ _
      · exact le_rfl
  have s2 : (@Bool.casesOn (fun _ => ℕ) h1Ok 0 (c.vlch1 * (2 * k - 1 - rr - dh1))) ≤
      c.vlch1 * (2 * k - 1 - rr - dh1) := by
    cases h1Ok
    · exact Nat.zero_le _
    · exact le_rfl
  have s3 : (@Bool.casesOn (fun _ => ℕ) h2Ok 0 (c.vlch2 * (2 * k - 2 - rr - dh2))) ≤
      c.vlch2 * (2 * k - 2 - rr - dh2) := by
    cases h2Ok
    · exact Nat.zero_le _
    · exact le_rfl
  have s4 : (@Bool.casesOn (fun _ => ℕ) rhOk 0
      (c.vrh * (dh2 * (2 * k - 1 - rr) + dh1 * (2 * k - 2 - rr) - dh1 * dh2))) ≤
      (if 1 ≤ dh1 ∧ 2 ≤ dh2 then c.vrh * ug0 dh1 (2 * k - 1 - rr) dh2 (2 * k - 2 - rr) else 0) := by
    cases h : rhOk
    · exact Nat.zero_le _
    · have hrh : 1 ≤ dh1 ∧ 2 ≤ dh2 := by
        dsimp only [rhOk] at h
        cases hd : doRh <;> rw [hd] at h
        · cases h
        · dsimp only [doRh] at hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1
      rw [if_pos hrh]
      apply Nat.mul_le_mul_left
      unfold ug0
      have hd1ne : dh1 ≠ 0 := by omega
      have hd2ne : dh2 ≠ 0 := by omega
      simp only [hd1ne, hd2ne, ↓reduceIte]
      exact Nat.sub_le_sub_right (Nat.le_add_right _ _) _
  have s5 : (@Bool.casesOn (fun _ => ℕ) rfOk 0
      (c.vrf0 * (c.dg * (2 * k) + dStarEff * rr - dStarEff * c.dg))) ≤
      (if c.hasDStar = true then c.vrf0 * uja c.mode c.dg dStarEff k rr else 0) := by
    cases h : rfOk
    · exact Nat.zero_le _
    · have hu : useRf = true := by
        cases hu' : useRf
        · dsimp only [rfOk] at h; rw [hu'] at h; cases h
        · rfl
      dsimp only [useRf, doRf0] at hu
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hu
      rcases hu with ⟨⟨⟨⟨hds, _⟩, hm3⟩, hk0⟩, hk⟩
      rw [if_pos hds]
      apply Nat.mul_le_mul_left
      have hk0' : 0 < k := Nat.blt_eq.mp hk0
      have hk' : dStarEff ≤ 2 * k + 2 := Nat.ble_eq.mp hk
      have hcomm : c.dg * (2 * k) = 2 * c.dg * k := by ring
      rw [hcomm]
      exact uja_ge_lin c.mode c.dg dStarEff k rr hm3 hdg_pos (hds_pos hds) hdg_even hk0' hk'
  dsimp only at s1 s2 s3 s4 s5
  omega
private noncomputable def ptOkFast (c : T3Cert) : Bool :=
  let dh2 := Nat.sub c.d2 c.dg
  let dh1 := Nat.sub c.d1 c.dg
  let hasRh := @Bool.casesOn (fun _ => Bool) (Nat.ble 1 dh1) false (Nat.ble 2 dh2)
  let hasH11 := Nat.beq c.mode 2
  let notM3 := Bool.not (Nat.beq c.mode 3)
  let dStarEff := @Bool.casesOn (fun _ => ℕ) (Nat.beq c.mode 3) c.dStar (Nat.sub c.dStar 1)
  let K0 := Nat.add (maxN (@Bool.casesOn (fun _ => ℕ) c.hasDStar 0 c.dStar) (maxN c.d1 c.d2)) 3
  let m0 := Nat.beq c.m 0
  let mDen := @Bool.casesOn (fun _ => ℕ) m0 (Nat.mul c.m c.m) 1
  let unNat := c.unNum.toNat
  let uunMS := @Bool.casesOn (fun _ => ℕ) m0 (uunF c.m c.s) 0
  let s2 := Nat.sub c.s 2
  let doRh := @Bool.casesOn (fun _ => Bool) hasRh false (Bool.not (Nat.beq c.vrh 0))
  let doRf0 := @Bool.casesOn (fun _ => Bool) c.hasDStar false (Bool.not (Nat.beq c.vrf0 0))
  let doH11 := @Bool.casesOn (fun _ => Bool) hasH11 false (Bool.not (Nat.beq c.vh11 0))
  let is889 := @Bool.casesOn (fun _ => Bool) (Nat.beq c.d2 8) false
                (@Bool.casesOn (fun _ => Bool) (Nat.beq c.dg 8) false (Nat.beq c.d1 9))
  let vh12 := Nat.add c.vh1 c.vh2
  let minVg1 := minN c.vg c.vh1
  let minVg12 := minN c.vg vh12
  let dsdg := Nat.mul dStarEff c.dg
  allNatF (Nat.add K0 1) fun k =>
    let rkN := @Bool.casesOn (fun _ => ℕ) m0 (Nat.sub uunMS (uunF (Nat.sub c.m k) s2)) 0
    let vxRk := Nat.mul c.vx rkN
    let k2 := Nat.add k k
    let k2m1 := Nat.sub k2 1
    let k2m2 := Nat.sub k2 2
    let h1U := Nat.sub c.ua (maxN (Nat.mul minVg1 k2m1) (Nat.mul minVg12 k2m2))
    let lhsU := Nat.add vxRk (Nat.mul h1U mDen)
    @Bool.casesOn (fun _ => Bool) (Nat.ble lhsU unNat)
      (let need := Nat.sub lhsU unNat
       let dg2k := Nat.mul c.dg k2
       let useRf := @Bool.casesOn (fun _ => Bool) doRf0 false
                      (@Bool.casesOn (fun _ => Bool) notM3 false
                        (@Bool.casesOn (fun _ => Bool) (Nat.blt 0 k) false
                          (Nat.ble dStarEff (Nat.add k2 2))))
       @Bool.casesOn (fun _ => Bool)
         (skipKFast c.dg dh1 dh2 dStarEff c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 mDen need k2 k2m1 k2m2 dg2k dsdg doRh useRf)
         (allNatF (Nat.add k2 1) fun rr =>
           let r1 := Nat.sub k2m1 rr
           let r2 := Nat.sub k2m2 rr
           let h1 := Nat.sub c.ua (Nat.add (Nat.add (Nat.mul c.vg rr) (Nat.mul c.vh1 r1)) (Nat.mul c.vh2 r2))
           let lhs := Nat.add vxRk (Nat.mul h1 mDen)
           let chg := @Bool.casesOn (fun _ => ℕ) is889 (Nat.sub rr c.dg) (maxN (Nat.sub rr c.dg) (Nat.mod rr 2))
           let baseSub :=
             Nat.add (Nat.add (Nat.add (Nat.add
               (Nat.mul c.vlcg chg)
               (Nat.mul c.vlch1 (Nat.sub r1 dh1)))
               (Nat.mul c.vlch2 (Nat.sub r2 dh2)))
               (@Bool.casesOn (fun _ => ℕ) doRh 0 (Nat.mul c.vrh (ug0F dh1 r1 dh2 r2))))
               (@Bool.casesOn (fun _ => ℕ) doH11 0 (Nat.mul c.vh11 r2))
           @Bool.casesOn (fun _ => Bool) (Nat.ble lhs (Nat.add unNat (Nat.mul baseSub mDen)))
             (@Bool.casesOn (fun _ => Bool) doRf0 false
               (let rf0 := @Bool.casesOn (fun _ => ℕ) useRf
                  (ujaF c.mode c.dg dStarEff k rr)
                  (Nat.sub (Nat.add dg2k (Nat.mul dStarEff rr)) dsdg)
                Nat.ble lhs (Nat.add unNat (Nat.mul (Nat.add baseSub (Nat.mul c.vrf0 rf0)) mDen))))
             true)
         true)
      true
theorem ptOkFast_sound (c : T3Cert)
    (hdg_pos : 0 < c.dg)
    (hds_pos : c.hasDStar = true → 0 < (if c.mode == 3 then c.dStar - 1 else c.dStar))
    (hdg_even : 2 * (c.dg / 2) = c.dg)
    (hpt : ptOkFast c = true) :
    let dh2 := c.d2 - c.dg
    let dh1 := c.d1 - c.dg
    let dStarEff := if c.mode == 3 then c.dStar - 1 else c.dStar
    let K0 := max (if c.hasDStar then c.dStar else 0) (max c.d1 c.d2) + 3
    let mDenNat := if c.m == 0 then 1 else c.m * c.m
    ∀ k0 ≤ K0, ∀ rr0 ≤ 2 * k0,
      c.vx * rkDiffNat 2 c.m c.s k0 +
        (c.ua - (c.vg * rr0 + c.vh1 * (2 * k0 - 1 - rr0) + c.vh2 * (2 * k0 - 2 - rr0))) * mDenNat ≤
      c.unNum.toNat +
        (c.vlcg * (ul8.charge c.d2 c.dg c.d1 rr0) +
         c.vlch1 * (2 * k0 - 1 - rr0 - dh1) +
         c.vlch2 * (2 * k0 - 2 - rr0 - dh2) +
         (if 1 ≤ dh1 ∧ 2 ≤ dh2 then c.vrh * ug0 dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) else 0) +
         (if c.hasDStar = true then c.vrf0 * uja c.mode c.dg dStarEff k0 rr0 else 0) +
         (if c.mode = 2 then c.vh11 * (2 * k0 - 2 - rr0) else 0)) * mDenNat := by
  intro dh2 dh1 dStarEff K0 mDenNat k0 hk0 rr0 hrr0
  unfold ptOkFast at hpt
  have hhasRh : (@Bool.casesOn (fun _ => Bool) (Nat.ble 1 dh1) false (Nat.ble 2 dh2)) = decide (1 ≤ dh1 ∧ 2 ≤ dh2) := by
    cases h1 : Nat.ble 1 dh1 <;> cases h2 : Nat.ble 2 dh2
    · have a := ble_false h1; simp [show ¬(1 ≤ dh1 ∧ 2 ≤ dh2) by omega]
    · have a := ble_false h1; simp [show ¬(1 ≤ dh1 ∧ 2 ≤ dh2) by omega]
    · have b := ble_false h2; simp [show ¬(1 ≤ dh1 ∧ 2 ≤ dh2) by omega]
    · have a := Nat.ble_eq.mp h1; have b := Nat.ble_eq.mp h2; simp [show 1 ≤ dh1 ∧ 2 ≤ dh2 by omega]
  have hdSE : @Bool.rec (fun _ => ℕ) c.dStar (c.dStar.sub 1) (c.mode.beq 3) = dStarEff := by
    dsimp only [dStarEff]; cases h : c.mode.beq 3
    · change c.dStar = if (c.mode.beq 3) = true then _ else _; rw [h]; rfl
    · change c.dStar - 1 = if (c.mode.beq 3) = true then _ else _; rw [h]; rfl
  have hK0 : (maxN (@Bool.rec (fun _ => ℕ) 0 c.dStar c.hasDStar) (maxN c.d1 c.d2)).add 3 = K0 := by
    dsimp only [K0]; change maxN (@Bool.rec (fun _ => ℕ) 0 c.dStar c.hasDStar) (maxN c.d1 c.d2) + 3 = _
    rw [maxN_eq, maxN_eq]; cases c.hasDStar <;> rfl
  have hmDen : @Bool.rec (fun _ => ℕ) (c.m.mul c.m) 1 (c.m.beq 0) = mDenNat := by
    dsimp only [mDenNat]; cases h : c.m.beq 0
    · change c.m * c.m = if (c.m.beq 0) = true then 1 else _; rw [h]; rfl
    · change 1 = if (c.m.beq 0) = true then 1 else _; rw [h]; rfl
  have hrk : @Bool.rec (fun _ => ℕ) ((@Bool.rec (fun _ => ℕ) (uunF c.m c.s) 0 (c.m.beq 0)).sub (uunF (c.m.sub k0) (c.s.sub 2))) 0 (c.m.beq 0) =
      rkDiffNat 2 c.m c.s k0 := by
    unfold rkDiffNat; cases h : c.m.beq 0
    · change uunF c.m c.s - uunF (c.m - k0) (c.s - 2) = if (c.m.beq 0) = true then 0 else uun c.m c.s - uun (c.m - k0) (c.s - 2)
      rw [h, uunF_eq, uunF_eq]; rfl
    · change 0 = if (c.m.beq 0) = true then 0 else _; rw [h]; rfl
  have hdoRh : @Bool.rec (fun _ => Bool) false (!c.vrh.beq 0) (@Bool.rec (fun _ => Bool) false (Nat.ble 2 (c.d2.sub c.dg)) (Nat.ble 1 (c.d1.sub c.dg))) =
      (decide (1 ≤ dh1 ∧ 2 ≤ dh2) && (c.vrh != 0)) := by
    change @Bool.rec (fun _ => Bool) false (!c.vrh.beq 0) (@Bool.casesOn (fun _ => Bool) (Nat.ble 1 dh1) false (Nat.ble 2 dh2)) = _
    rw [hhasRh]; cases decide (1 ≤ dh1 ∧ 2 ≤ dh2) <;> rfl
  have hdoRf0 : @Bool.rec (fun _ => Bool) false (!c.vrf0.beq 0) c.hasDStar =
      (c.hasDStar && (c.vrf0 != 0)) := by cases c.hasDStar <;> rfl
  have hdoH11 : @Bool.rec (fun _ => Bool) false (!c.vh11.beq 0) (c.mode.beq 2) =
      ((c.mode == 2) && (c.vh11 != 0)) := by
    cases h : c.mode.beq 2
    · change false = ((c.mode.beq 2) && (c.vh11 != 0)); rw [h]; rfl
    · change (!c.vh11.beq 0) = ((c.mode.beq 2) && (c.vh11 != 0)); rw [h]; rfl
  have hk_ok := (allNatF_eq _ _).mp hpt k0 (by change k0 < (maxN (@Bool.rec (fun _ => ℕ) 0 c.dStar c.hasDStar) (maxN c.d1 c.d2)).add 3 + 1; rw [hK0]; omega)
  dsimp only at hk_ok
  rw [hdSE, hmDen, hrk, hdoRh, hdoRf0, hdoH11, minN_eq, minN_eq, maxN_eq] at hk_ok
  have h2k : k0.add k0 = 2 * k0 := by change k0 + k0 = 2 * k0; omega
  rw [h2k] at hk_ok
  set rkN := rkDiffNat 2 c.m c.s k0
  set h1U := c.ua - max (min c.vg c.vh1 * (2 * k0 - 1)) (min c.vg (c.vh1 + c.vh2) * (2 * k0 - 2))
  set h1 := c.ua - (c.vg * rr0 + c.vh1 * (2 * k0 - 1 - rr0) + c.vh2 * (2 * k0 - 2 - rr0))
  set subTot :=
    c.vlcg * (ul8.charge c.d2 c.dg c.d1 rr0) +
    c.vlch1 * (2 * k0 - 1 - rr0 - dh1) +
    c.vlch2 * (2 * k0 - 2 - rr0 - dh2) +
    (if 1 ≤ dh1 ∧ 2 ≤ dh2 then c.vrh * ug0 dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) else 0) +
    (if c.hasDStar = true then c.vrf0 * uja c.mode c.dg dStarEff k0 rr0 else 0) +
    (if c.mode = 2 then c.vh11 * (2 * k0 - 2 - rr0) else 0)
  have hh1_le : h1 ≤ h1U := uCNK c.ua c.vg c.vh1 c.vh2 k0 rr0 hrr0
  cases hU : Nat.ble (c.vx * rkN + h1U * mDenNat) c.unNum.toNat
  · change @Bool.rec (fun _ => Bool) _ true (Nat.ble (c.vx * rkN + h1U * mDenNat) c.unNum.toNat) = true at hk_ok
    rw [hU] at hk_ok
    have huseRf : @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (dStarEff.ble ((2 * k0).add 2)) (Nat.blt 0 k0)) (!c.mode.beq 3))
        (c.hasDStar && (c.vrf0 != 0)) =
        ((c.hasDStar && (c.vrf0 != 0)) && !(c.mode == 3) && Nat.blt 0 k0 && Nat.ble dStarEff (2 * k0 + 2)) := by
      cases (c.hasDStar && (c.vrf0 != 0)) <;> cases (!c.mode.beq 3) <;> cases (Nat.blt 0 k0) <;> rfl
    change @Bool.rec (fun _ => Bool) _ true (skipKFast _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = true at hk_ok
    rw [huseRf] at hk_ok
    set useRf := (c.hasDStar && (c.vrf0 != 0)) && !(c.mode == 3) && Nat.blt 0 k0 && Nat.ble dStarEff (2 * k0 + 2)
    set need := c.vx * rkN + h1U * mDenNat - c.unNum.toNat
    cases hsk : skipKFast c.dg dh1 dh2 dStarEff c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 mDenNat need
        (2 * k0) (2 * k0 - 1) (2 * k0 - 2) (c.dg * (2 * k0)) (dStarEff * c.dg)
        (decide (1 ≤ dh1 ∧ 2 ≤ dh2) && (c.vrh != 0)) useRf
    · change @Bool.rec (fun _ => Bool) (allNatF (2 * k0 + 1) _) true
        (skipKFast c.dg dh1 dh2 dStarEff c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 mDenNat need
          (2 * k0) (2 * k0 - 1) (2 * k0 - 2) (c.dg * (2 * k0)) (dStarEff * c.dg)
          (decide (1 ≤ dh1 ∧ 2 ≤ dh2) && (c.vrh != 0)) useRf) = true at hk_ok
      rw [hsk] at hk_ok
      have hrr_ok := (allNatF_eq _ _).mp hk_ok rr0 (by omega)
      have hchg : @Bool.rec (fun _ => ℕ) (rr0.sub c.dg) (maxN (rr0.sub c.dg) (rr0.mod 2))
          (@Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (c.d1.beq 9) (c.dg.beq 8)) (c.d2.beq 8)) =
          ul8.charge c.d2 c.dg c.d1 rr0 := by
        unfold ul8.charge
        by_cases h1 : c.d2 = 8 <;> by_cases h2 : c.dg = 8 <;> by_cases h3 : c.d1 = 9
        · rw [h1, h2, h3]; change maxN (rr0 - 8) (rr0 % 2) = _; rw [maxN_eq]; simp
        · have b3 : c.d1.beq 9 = false := nbeq_false h3
          rw [h1, h2, b3]; simp [h3]
        · have b2 : c.dg.beq 8 = false := nbeq_false h2
          rw [h1, b2]; simp [h2]
        · have b2 : c.dg.beq 8 = false := nbeq_false h2
          rw [h1, b2]; simp [h2]
        · have b1 : c.d2.beq 8 = false := nbeq_false h1
          rw [b1]; simp [h1]
        · have b1 : c.d2.beq 8 = false := nbeq_false h1
          rw [b1]; simp [h1]
        · have b1 : c.d2.beq 8 = false := nbeq_false h1
          rw [b1]; simp [h1]
        · have b1 : c.d2.beq 8 = false := nbeq_false h1
          rw [b1]; simp [h1]
      rw [hchg, ug0F_eq] at hrr_ok
      set baseSub :=
        c.vlcg * ul8.charge c.d2 c.dg c.d1 rr0 +
        c.vlch1 * (2 * k0 - 1 - rr0 - dh1) +
        c.vlch2 * (2 * k0 - 2 - rr0 - dh2) +
        (@Bool.rec (fun _ => ℕ) 0
          (c.vrh * ug0 dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0))
          (decide (1 ≤ dh1 ∧ 2 ≤ dh2) && (c.vrh != 0))) +
        (@Bool.rec (fun _ => ℕ) 0 (c.vh11 * (2 * k0 - 2 - rr0)) ((c.mode == 2) && (c.vh11 != 0)))
      have hbase_le : baseSub + (if c.hasDStar = true then c.vrf0 * uja c.mode c.dg dStarEff k0 rr0 else 0) = subTot := by
        dsimp only [baseSub, subTot]
        have e1 : (@Bool.rec (fun _ => ℕ) 0
            (c.vrh * ug0 dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0))
            (decide (1 ≤ dh1 ∧ 2 ≤ dh2) && (c.vrh != 0))) =
            (if 1 ≤ dh1 ∧ 2 ≤ dh2 then c.vrh * ug0 dh1 (2 * k0 - 1 - rr0) dh2 (2 * k0 - 2 - rr0) else 0) := by
          by_cases hp : 1 ≤ dh1 ∧ 2 ≤ dh2
          · by_cases hv : c.vrh = 0
            · rw [hv]; simp [hp]
            · have hb : (decide (1 ≤ dh1 ∧ 2 ≤ dh2) && (c.vrh != 0)) = true := by simp [hp, hv]
              rw [hb, if_pos hp]
          · have hb : (decide (1 ≤ dh1 ∧ 2 ≤ dh2) && (c.vrh != 0)) = false := by simp [hp]
            rw [hb, if_neg hp]
        have e2 : (@Bool.rec (fun _ => ℕ) 0 (c.vh11 * (2 * k0 - 2 - rr0)) ((c.mode == 2) && (c.vh11 != 0))) =
            (if c.mode = 2 then c.vh11 * (2 * k0 - 2 - rr0) else 0) := by
          by_cases hp : c.mode = 2
          · by_cases hv : c.vh11 = 0
            · rw [hv]; simp [hp]
            · have hb : ((c.mode == 2) && (c.vh11 != 0)) = true := by simp [hp, hv]
              rw [hb, if_pos hp]
          · have hb : ((c.mode == 2) && (c.vh11 != 0)) = false := by simp [hp]
            rw [hb, if_neg hp]
        rw [e1, e2]; ac_rfl
      cases hB : Nat.ble (c.vx * rkN + h1 * mDenNat) (c.unNum.toNat + baseSub * mDenNat)
      · change (@Bool.casesOn (fun _ => Bool)
          (Nat.ble (c.vx * rkN + h1 * mDenNat) (c.unNum.toNat + baseSub * mDenNat))
          (@Bool.casesOn (fun _ => Bool) (c.hasDStar && (c.vrf0 != 0)) false
            (Nat.ble (c.vx * rkN + h1 * mDenNat)
              (c.unNum.toNat + (baseSub + c.vrf0 *
                (@Bool.casesOn (fun _ => ℕ) useRf
                  (ujaF c.mode c.dg dStarEff k0 rr0)
                  (c.dg * (2 * k0) + dStarEff * rr0 - dStarEff * c.dg))) * mDenNat)))
          true) = true at hrr_ok
        rw [hB] at hrr_ok
        cases hRf : (c.hasDStar && (c.vrf0 != 0))
        · rw [hRf] at hrr_ok; cases hrr_ok
        · rw [hRf] at hrr_ok
          have hds : c.hasDStar = true := by simp at hRf; exact hRf.1
          have hleR := Nat.ble_eq.mp hrr_ok
          have hrf_le : (@Bool.casesOn (fun _ => ℕ) useRf
              (ujaF c.mode c.dg dStarEff k0 rr0)
              (c.dg * (2 * k0) + dStarEff * rr0 - dStarEff * c.dg)) ≤ uja c.mode c.dg dStarEff k0 rr0 := by
            cases hu : useRf
            · rw [ujaF_eq]
            · dsimp only [useRf] at hu
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hu
              rcases hu with ⟨⟨⟨_, hm3⟩, hk0'⟩, hk'⟩
              have hcomm : c.dg * (2 * k0) = 2 * c.dg * k0 := by ring
              rw [hcomm]
              exact uja_ge_lin c.mode c.dg dStarEff k0 rr0 hm3 hdg_pos (hds_pos hds) hdg_even
                (Nat.blt_eq.mp hk0') (Nat.ble_eq.mp hk')
          have hsub_le : baseSub + c.vrf0 * (@Bool.casesOn (fun _ => ℕ) useRf
              (ujaF c.mode c.dg dStarEff k0 rr0)
              (c.dg * (2 * k0) + dStarEff * rr0 - dStarEff * c.dg)) ≤ subTot := by
            rw [← hbase_le, if_pos hds]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left c.vrf0 hrf_le) baseSub
          exact hleR.trans (Nat.add_le_add_left (Nat.mul_le_mul_right mDenNat hsub_le) _)
      · have hleB := Nat.ble_eq.mp hB
        have hsub_le : baseSub ≤ subTot := by omega
        exact hleB.trans (Nat.add_le_add_left (Nat.mul_le_mul_right mDenNat hsub_le) _)
    ·
      have hneed_le : need ≤ subTot * mDenNat := by
        unfold skipKFast at hsk
        have hls := fun a b ha hb h => linOk_sound c k0 mDenNat need a b rr0 hdg_pos hds_pos hdg_even ha hb h
        set chk := linOk c.dg dh1 dh2 dStarEff c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 mDenNat need
          (2 * k0 - 1) (2 * k0 - 2) (c.dg * (2 * k0)) (dStarEff * c.dg)
          (decide (1 ≤ dh1 ∧ 2 ≤ dh2) && (c.vrh != 0)) useRf
        dsimp only at hsk
        cases hc0 : chk 0 (2 * k0)
        · rw [hc0] at hsk
          set p1 := minN (2 * k0) c.dg
          cases h1 : (@Bool.rec (fun _ => Bool) false (chk p1 (2 * k0)) (chk 0 p1))
          · rw [h1] at hsk
            set p2 := (2 * k0 - 2).sub dh2
            set p3 := (2 * k0 - 1).sub dh1
            set lo := minN p1 p2
            set hi := maxN p1 p2
            cases h2 : (@Bool.rec (fun _ => Bool) false
                (@Bool.rec (fun _ => Bool) false (chk hi (2 * k0)) (chk lo hi)) (chk 0 lo))
            · rw [h2] at hsk
              set lo2 := minN p1 p3
              set hi2 := maxN p1 p3
              have h3 : chk 0 lo2 = true ∧ chk lo2 hi2 = true ∧ chk hi2 (2 * k0) = true := by
                cases ca : chk 0 lo2 <;> rw [ca] at hsk
                · cases hsk
                · cases cb : chk lo2 hi2 <;> rw [cb] at hsk
                  · cases hsk
                  · exact ⟨rfl, rfl, hsk⟩
              rcases le_total rr0 lo2 with r1 | r1
              · exact hls 0 lo2 (Nat.zero_le _) r1 h3.1
              · rcases le_total rr0 hi2 with r2 | r2
                · exact hls lo2 hi2 r1 r2 h3.2.1
                · exact hls hi2 (2 * k0) r2 hrr0 h3.2.2
            · have h2' : chk 0 lo = true ∧ chk lo hi = true ∧ chk hi (2 * k0) = true := by
                cases ca : chk 0 lo <;> rw [ca] at h2
                · cases h2
                · cases cb : chk lo hi <;> rw [cb] at h2
                  · cases h2
                  · exact ⟨rfl, rfl, h2⟩
              rcases le_total rr0 lo with r1 | r1
              · exact hls 0 lo (Nat.zero_le _) r1 h2'.1
              · rcases le_total rr0 hi with r2 | r2
                · exact hls lo hi r1 r2 h2'.2.1
                · exact hls hi (2 * k0) r2 hrr0 h2'.2.2
          · have h1' : chk 0 p1 = true ∧ chk p1 (2 * k0) = true := by
              cases ca : chk 0 p1 <;> rw [ca] at h1
              · cases h1
              · exact ⟨rfl, h1⟩
            rcases le_total rr0 p1 with r1 | r1
            · exact hls 0 p1 (Nat.zero_le _) r1 h1'.1
            · exact hls p1 (2 * k0) r1 hrr0 h1'.2
        · exact hls 0 (2 * k0) (Nat.zero_le _) hrr0 hc0
      have hm := Nat.mul_le_mul_right mDenNat hh1_le
      omega
  · have hleU := Nat.ble_eq.mp hU
    have hm := Nat.mul_le_mul_right mDenNat hh1_le
    omega
private def exactAtF (w w2 W u : ℕ) : ℕ :=
  @Bool.casesOn (fun _ => ℕ) (Nat.ble u W) 0
    (let t := Nat.sub W u
     let b := Nat.div t w2
     Nat.sub (Nat.mul (Nat.add b 1) (Nat.add (Nat.div t 2) 1))
             (Nat.div (Nat.mul (Nat.mul w b) (Nat.add b 1)) 2))
private lemma exactAtF_eq (w W u : ℕ) : exactAtF w (w + w) W u = uz0.exactAt w W u := by
  unfold exactAtF uz0.exactAt
  have h2w : w + w = 2 * w := by omega
  cases h : Nat.ble u W
  · have hn : ¬(u ≤ W) := by have := ble_false h; omega
    simp only [hn, ↓reduceIte]
  · have hl : u ≤ W := Nat.ble_eq.mp h
    simp only [hl, ↓reduceIte]
    change (let t := W - u; let b := t / (w + w); (b + 1) * (t / 2 + 1) - w * b * (b + 1) / 2) = _
    rw [h2w]
private def exactCountLoop (w wm1 w2 W s : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | Nat.succ k, acc =>
    let u0 := Nat.mul k wm1
    let v0 := exactAtF w w2 W u0
    let v1 := @Bool.casesOn (fun _ => ℕ) (Nat.blt k s) 0 (exactAtF w w2 W (Nat.add u0 w))
    exactCountLoop w wm1 w2 W s k (Nat.add acc (Nat.add v0 v1))
private lemma exactCountLoop_eq (w W s : ℕ) : ∀ n acc,
    exactCountLoop w (w - 1) (w + w) W s n acc =
    acc + uz0.fold (fun k => uz0.exactAt w W (k * (w - 1)) +
      if k < s then uz0.exactAt w W (k * (w - 1) + w) else 0) n := by
  intro n
  induction n with
  | zero => intro acc; simp [exactCountLoop, uz0.fold]
  | succ k ih =>
    intro acc
    simp only [exactCountLoop, uz0.fold, ih]
    rw [exactAtF_eq, exactAtF_eq]
    have hlt : (@Bool.casesOn (fun _ => ℕ) (Nat.blt k s) 0 (uz0.exactAt w W (k * (w - 1) + w))) =
        (if k < s then uz0.exactAt w W (k * (w - 1) + w) else 0) := by
      cases h : Nat.blt k s
      · have hn : ¬(k < s) := by have := blt_false h; omega
        simp [hn]
      · simp [Nat.blt_eq.mp h]
    change acc + (uz0.exactAt w W (k * (w - 1)) +
      (@Bool.casesOn (fun _ => ℕ) (Nat.blt k s) 0 (uz0.exactAt w W (k * (w - 1) + w)))) + _ = _
    rw [hlt]; omega
private def exactCountF (w W s : ℕ) : ℕ :=
  exactCountLoop w (Nat.sub w 1) (Nat.add w w) W s (Nat.add s 1) 0
private lemma exactCountF_eq (w W s : ℕ) : exactCountF w W s = uz0.exactCount w W s := by
  unfold exactCountF uz0.exactCount
  change exactCountLoop w (w - 1) (w + w) W s (s + 1) 0 = _
  rw [exactCountLoop_eq, Nat.zero_add]
private def rowF (n a d : ℕ) : ℕ :=
  let t := minN n (Nat.add (Nat.div a d) 1)
  Nat.sub (Nat.mul t a) (Nat.mul (Nat.div (Nat.mul t (Nat.sub t 1)) 2) d)
private lemma rowF_eq (n a d : ℕ) : rowF n a d = uz0.row n a d := by
  unfold rowF uz0.row; simp only [minN_eq]; rfl
private def sharpLoop (nRow topZ step c0 cw s : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | Nat.succ k, acc =>
    let u0 := Nat.mul k c0
    let v0 := rowF nRow (Nat.sub topZ u0) step
    let v1 := @Bool.casesOn (fun _ => ℕ) (Nat.blt k s) 0 (rowF nRow (Nat.sub topZ (Nat.add u0 cw)) step)
    sharpLoop nRow topZ step c0 cw s k (Nat.add acc (Nat.add v0 v1))
private lemma sharpLoop_eq (w cap s D topZ : ℕ) : ∀ n acc,
    sharpLoop (cap / (w + w) + 1) topZ ((w + w) * D) ((w - 1) * D) (w * D) s n acc =
    acc + uz0.fold (fun k =>
      uz0.row (cap / (2 * w) + 1) (topZ - (k * (w - 1) + 0 * w) * D) (2 * w * D) +
      if k < s then uz0.row (cap / (2 * w) + 1) (topZ - (k * (w - 1) + 1 * w) * D) (2 * w * D) else 0) n := by
  have h2w : w + w = 2 * w := by omega
  intro n
  induction n with
  | zero => intro acc; simp [sharpLoop, uz0.fold]
  | succ k ih =>
    intro acc
    simp only [sharpLoop, uz0.fold, ih]
    rw [rowF_eq, rowF_eq]
    have h0 : k * ((w - 1) * D) = (k * (w - 1) + 0 * w) * D := by ring
    have h1 : k * ((w - 1) * D) + w * D = (k * (w - 1) + 1 * w) * D := by ring
    have hlt : (@Bool.casesOn (fun _ => ℕ) (Nat.blt k s) 0
        (uz0.row (cap / (w + w) + 1) (topZ - (k * ((w - 1) * D) + w * D)) ((w + w) * D))) =
        (if k < s then uz0.row (cap / (2 * w) + 1) (topZ - (k * (w - 1) + 1 * w) * D) (2 * w * D) else 0) := by
      rw [h2w, h1]
      cases h : Nat.blt k s
      · have hn : ¬(k < s) := by have := blt_false h; omega
        simp [hn]
      · simp [Nat.blt_eq.mp h]
    change acc + (uz0.row (cap / (w + w) + 1) (topZ - k * ((w - 1) * D)) ((w + w) * D) +
      (@Bool.casesOn (fun _ => ℕ) (Nat.blt k s) 0
        (uz0.row (cap / (w + w) + 1) (topZ - (k * ((w - 1) * D) + w * D)) ((w + w) * D)))) + _ = _
    rw [hlt, h2w, h0]; omega
private def sharpF (w cap s : ℕ) (z den : ℤ) : ℤ :=
  let D := den.toNat
  let topZ := (Int.add z (Int.mul 2 den)).toNat
  let nRow := Nat.add (Nat.div cap (Nat.add w w)) 1
  let step := Nat.mul (Nat.add w w) D
  let c0 := Nat.mul (Nat.sub w 1) D
  let cw := Nat.mul w D
  Int.mul (Int.mul (Int.ofNat (Nat.mul 4 w)) den)
    (Int.ofNat (sharpLoop nRow topZ step c0 cw s (Nat.add s 1) 0))
private lemma sharpF_eq (w cap s : ℕ) (z den : ℤ) : sharpF w cap s z den = uz0.sharp w cap s z den := by
  unfold sharpF uz0.sharp
  change (4 * w : ℕ) * den * (sharpLoop (cap / (w + w) + 1) (z + 2 * den).toNat ((w + w) * den.toNat)
    ((w - 1) * den.toNat) (w * den.toNat) s (s + 1) 0 : ℕ) = _
  rw [sharpLoop_eq, Nat.zero_add]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
private def intBle (a b : ℤ) : Bool :=
  @Int.casesOn (fun _ => Bool) a
    (fun m => @Int.casesOn (fun _ => Bool) b (fun n => Nat.ble m n) (fun _ => false))
    (fun m => @Int.casesOn (fun _ => Bool) b (fun _ => true) (fun n => Nat.ble n m))
private def intBlt (a b : ℤ) : Bool :=
  @Int.casesOn (fun _ => Bool) a
    (fun m => @Int.casesOn (fun _ => Bool) b (fun n => Nat.blt m n) (fun _ => false))
    (fun m => @Int.casesOn (fun _ => Bool) b (fun _ => true) (fun n => Nat.blt n m))
private def maxInt (a b : ℤ) : ℤ :=
  @Bool.casesOn (fun _ => ℤ) (intBle a b) a b
private lemma intBle_eq (a b : ℤ) : intBle a b = true ↔ a ≤ b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => unfold intBle; simp only [Nat.ble_eq, Int.ofNat_eq_natCast]; omega
    | negSucc n => unfold intBle; simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Bool.false_eq_true, false_iff]; omega
  | negSucc m =>
    cases b with
    | ofNat n => unfold intBle; simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, true_iff]; omega
    | negSucc n => unfold intBle; simp only [Nat.ble_eq, Int.negSucc_eq]; omega
private lemma intBlt_eq (a b : ℤ) : intBlt a b = true ↔ a < b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => unfold intBlt; simp only [Nat.blt_eq, Int.ofNat_eq_natCast]; omega
    | negSucc n => unfold intBlt; simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Bool.false_eq_true, false_iff]; omega
  | negSucc m =>
    cases b with
    | ofNat n => unfold intBlt; simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, true_iff]; omega
    | negSucc n => unfold intBlt; simp only [Nat.blt_eq, Int.negSucc_eq]; omega
private lemma maxInt_eq (a b : ℤ) : maxInt a b = max a b := by
  unfold maxInt
  cases h : intBle a b
  · have hgt : ¬(a ≤ b) := fun hle => Bool.false_ne_true (h.symm.trans ((intBle_eq a b).mpr hle))
    dsimp only; exact (max_eq_left (by omega)).symm
  · dsimp only; exact (max_eq_right ((intBle_eq a b).mp h)).symm
private def linNumF (c : T3Cert) (dh1 dh2 : ℤ) (hasRh hasH11 : Bool) (dStarEff : ℤ)
    (cNum cDen cgNum cgDen : ℕ) : ℤ :=
  let cZ := Int.ofNat (Nat.mul cNum cgDen)
  let cgZ := Int.ofNat (Nat.mul cgNum cDen)
  let uZ := Int.ofNat (Nat.mul cDen cgDen)
  let wYZ := Int.ofNat wY
  Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add
    (Int.neg (Int.mul (Int.mul (Int.ofNat c.ua) (Int.ofNat A)) uZ))
    (Int.mul (Int.ofNat c.vg) (Int.mul cgZ wYZ)))
    (Int.mul (Int.ofNat c.vh1) (Int.add (Int.mul (Int.sub (Int.sub cZ uZ) cgZ) wYZ) uZ)))
    (Int.mul (Int.ofNat c.vh2) (Int.add (Int.mul (Int.sub (Int.sub cZ (Int.mul 2 uZ)) cgZ) wYZ) (Int.mul 2 uZ))))
    (Int.mul (Int.ofNat c.vlcg) (Int.mul (Int.sub cgZ (Int.mul (Int.ofNat c.dg) uZ)) wYZ)))
    (Int.mul (Int.ofNat c.vlch1) (Int.add (Int.mul (Int.sub (Int.sub cZ (Int.mul (Int.add 1 dh1) uZ)) cgZ) wYZ) uZ)))
    (Int.mul (Int.ofNat c.vlch2) (Int.add (Int.mul (Int.sub (Int.sub cZ (Int.mul (Int.add 2 dh2) uZ)) cgZ) wYZ) (Int.mul 2 uZ))))
    (@Bool.casesOn (fun _ => ℤ) hasRh 0
      (Int.mul (Int.ofNat c.vrh)
        (Int.add (Int.mul (Int.sub (Int.add (Int.mul dh2 (Int.sub (Int.sub cZ uZ) cgZ))
                                           (Int.mul dh1 (Int.sub (Int.sub cZ (Int.mul 2 uZ)) cgZ)))
                                  (Int.mul (Int.mul dh1 dh2) uZ)) wYZ)
                 (Int.mul (Int.add dh2 (Int.mul 2 dh1)) uZ)))))
    (@Bool.casesOn (fun _ => ℤ) c.hasDStar 0
      (Int.mul (Int.ofNat c.vrf0)
        (Int.mul (Int.add (Int.mul (Int.ofNat c.dg) (Int.sub cZ (Int.mul dStarEff uZ)))
                          (Int.mul dStarEff cgZ)) wYZ))))
    (@Bool.casesOn (fun _ => ℤ) hasH11 0
      (Int.mul (Int.ofNat c.vh11) (Int.add (Int.mul (Int.sub (Int.sub cZ (Int.mul 4 uZ)) cgZ) wYZ) uZ)))
private def uAAAPair (c : T3Cert) (dh1 dh2 : ℤ) (hasRh hasH11 : Bool) (dStarEff mDen : ℤ)
    (cNum cDen cgHiN cgHiD : ℕ) : Bool :=
  let linA := Int.mul (linNumF c dh1 dh2 hasRh hasH11 dStarEff cNum cDen c.dg 1) (Int.ofNat cgHiD)
  let linB := linNumF c dh1 dh2 hasRh hasH11 dStarEff cNum cDen cgHiN cgHiD
  let linMax := maxInt linA linB
  let uZ := Int.ofNat (Nat.mul cDen cgHiD)
  @Bool.casesOn (fun _ => Bool) (Nat.beq c.m 0)
    (let W := Nat.sub (Nat.mul (Nat.mul 2 A) c.m) 1
     let scale := Int.ofNat (Nat.mul (Nat.mul 8 wY) cDen)
     let scale2 := Int.ofNat (Nat.mul (Nat.mul 8 wY) (Nat.mul cDen cDen))
     let ec := exactCountF wY W c.s
     let dZ := Int.ofNat cDen
     let sh := sharpF wY W (Nat.sub c.s 2) (Int.sub (Int.mul (Int.ofNat W) dZ) (Int.mul (Int.ofNat cNum) (Int.ofNat wY))) dZ
     let vN := Int.sub (Int.mul (Int.ofNat ec) scale2) (maxInt scale2 sh)
     let objNum := Int.sub (Int.mul (Int.add (Int.mul (Int.mul c.unNum (Int.ofNat N)) uZ) (Int.mul linMax mDen)) scale)
                           (Int.mul (Int.mul (Int.ofNat c.vx) vN) (Int.ofNat cgHiD))
     let D := Int.mul (Int.mul (Int.mul (Int.ofNat N) mDen) scale) uZ
     intBlt (Int.mul objNum (Int.ofNat c.δDen))
            (Int.neg (Int.mul (Int.mul (Int.ofNat c.vx) (Int.ofNat c.δNum)) D)))
    (intBlt (Int.add (Int.mul (Int.mul c.unNum (Int.ofNat N)) uZ) linMax) 0)
theorem uAAAPair_sound (c : T3Cert) (cNum cDen cgHiN cgHiD : ℕ)
    (hcD : 0 < cDen) (hcgD : 0 < cgHiD) (hδD : c.m = 0 ∨ 0 < c.δDen) :
    let dh2 : ℕ := c.d2 - c.dg
    let dh1 : ℕ := c.d1 - c.dg
    let hasRh : Bool := @Bool.casesOn (fun _ => Bool) (Nat.ble 1 dh1) false (Nat.ble 2 dh2)
    let hasH11 : Bool := Nat.beq c.mode 2
    let dStarEff : ℕ := @Bool.casesOn (fun _ => ℕ) (Nat.beq c.mode 3) c.dStar (Nat.sub c.dStar 1)
    let mDen : ℤ := Int.ofNat (@Bool.casesOn (fun _ => ℕ) (Nat.beq c.m 0) (Nat.mul c.m c.m) 1)
    uAAAPair c (Int.ofNat dh1) (Int.ofNat dh2) hasRh hasH11 (Int.ofNat dStarEff) mDen cNum cDen cgHiN cgHiD = true →
    uAAA c cNum cDen c.dg 1 = true ∧ uAAA c cNum cDen cgHiN cgHiD = true := by
  intro dh2 dh1 hasRh hasH11 dStarEff mDen hp
  have hhasRh : hasRh = decide (1 ≤ c.d1 - c.dg ∧ 2 ≤ c.d2 - c.dg) := by
    dsimp only [hasRh, dh1, dh2]
    cases h1 : Nat.ble 1 (c.d1 - c.dg) <;> cases h2 : Nat.ble 2 (c.d2 - c.dg)
    · have a := ble_false h1; simp [show ¬(1 ≤ c.d1 - c.dg ∧ 2 ≤ c.d2 - c.dg) by omega]
    · have a := ble_false h1; simp [show ¬(1 ≤ c.d1 - c.dg ∧ 2 ≤ c.d2 - c.dg) by omega]
    · have b := ble_false h2; simp [show ¬(1 ≤ c.d1 - c.dg ∧ 2 ≤ c.d2 - c.dg) by omega]
    · have a := Nat.ble_eq.mp h1; have b := Nat.ble_eq.mp h2; simp [show 1 ≤ c.d1 - c.dg ∧ 2 ≤ c.d2 - c.dg by omega]
  have hdSE : (Int.ofNat dStarEff) = if (c.mode == 3) = true then ((c.dStar - 1 : ℕ) : ℤ) else (c.dStar : ℤ) := by
    dsimp only [dStarEff]; cases h : Nat.beq c.mode 3
    · change (c.dStar : ℤ) = if (Nat.beq c.mode 3) = true then _ else _; rw [h]; rfl
    · change ((c.dStar - 1 : ℕ) : ℤ) = if (Nat.beq c.mode 3) = true then _ else _; rw [h]; rfl
  have hmDen : mDen = if (c.m == 0) = true then 1 else (c.m : ℤ) * (c.m : ℤ) := by
    dsimp only [mDen]; cases h : Nat.beq c.m 0
    · change ((c.m * c.m : ℕ) : ℤ) = if (Nat.beq c.m 0) = true then 1 else _; rw [h]; simp
    · change (1 : ℤ) = if (Nat.beq c.m 0) = true then 1 else _; rw [h]; rfl
  have hlin_eq : ∀ cgN cgD : ℕ,
      linNumF c (Int.ofNat dh1) (Int.ofNat dh2) hasRh hasH11 (Int.ofNat dStarEff) cNum cDen cgN cgD =
      (-(c.ua : ℤ) * (A : ℤ) * ((cDen : ℤ) * (cgD : ℤ)) +
       (c.vg : ℤ) * (((cgN : ℤ) * (cDen : ℤ)) * (wY : ℤ)) +
       (c.vh1 : ℤ) * ((((cNum : ℤ) * (cgD : ℤ)) - ((cDen : ℤ) * (cgD : ℤ)) - ((cgN : ℤ) * (cDen : ℤ))) * (wY : ℤ) + ((cDen : ℤ) * (cgD : ℤ))) +
       (c.vh2 : ℤ) * ((((cNum : ℤ) * (cgD : ℤ)) - 2 * ((cDen : ℤ) * (cgD : ℤ)) - ((cgN : ℤ) * (cDen : ℤ))) * (wY : ℤ) + 2 * ((cDen : ℤ) * (cgD : ℤ))) +
       (c.vlcg : ℤ) * ((((cgN : ℤ) * (cDen : ℤ)) - (c.dg : ℤ) * ((cDen : ℤ) * (cgD : ℤ))) * (wY : ℤ)) +
       (c.vlch1 : ℤ) * ((((cNum : ℤ) * (cgD : ℤ)) - (1 + ((c.d1 - c.dg : ℕ) : ℤ)) * ((cDen : ℤ) * (cgD : ℤ)) - ((cgN : ℤ) * (cDen : ℤ))) * (wY : ℤ) + ((cDen : ℤ) * (cgD : ℤ))) +
       (c.vlch2 : ℤ) * ((((cNum : ℤ) * (cgD : ℤ)) - (2 + ((c.d2 - c.dg : ℕ) : ℤ)) * ((cDen : ℤ) * (cgD : ℤ)) - ((cgN : ℤ) * (cDen : ℤ))) * (wY : ℤ) + 2 * ((cDen : ℤ) * (cgD : ℤ))) +
       (if 1 ≤ c.d1 - c.dg ∧ 2 ≤ c.d2 - c.dg then
         (c.vrh : ℤ) * ((((c.d2 - c.dg : ℕ) : ℤ) * (((cNum : ℤ) * (cgD : ℤ)) - ((cDen : ℤ) * (cgD : ℤ)) - ((cgN : ℤ) * (cDen : ℤ))) +
           ((c.d1 - c.dg : ℕ) : ℤ) * (((cNum : ℤ) * (cgD : ℤ)) - 2 * ((cDen : ℤ) * (cgD : ℤ)) - ((cgN : ℤ) * (cDen : ℤ))) -
           ((c.d1 - c.dg : ℕ) : ℤ) * ((c.d2 - c.dg : ℕ) : ℤ) * ((cDen : ℤ) * (cgD : ℤ))) * (wY : ℤ) +
          (((c.d2 - c.dg : ℕ) : ℤ) + 2 * ((c.d1 - c.dg : ℕ) : ℤ)) * ((cDen : ℤ) * (cgD : ℤ))) else 0) +
       (if c.hasDStar = true then
         (c.vrf0 : ℤ) * (((c.dg : ℤ) * (((cNum : ℤ) * (cgD : ℤ)) - (if (c.mode == 3) = true then ((c.dStar - 1 : ℕ) : ℤ) else (c.dStar : ℤ)) * ((cDen : ℤ) * (cgD : ℤ))) +
           (if (c.mode == 3) = true then ((c.dStar - 1 : ℕ) : ℤ) else (c.dStar : ℤ)) * ((cgN : ℤ) * (cDen : ℤ))) * (wY : ℤ)) else 0) +
       (if (c.mode == 2) = true then
         (c.vh11 : ℤ) * ((((cNum : ℤ) * (cgD : ℤ)) - 4 * ((cDen : ℤ) * (cgD : ℤ)) - ((cgN : ℤ) * (cDen : ℤ))) * (wY : ℤ) + ((cDen : ℤ) * (cgD : ℤ))) else 0)) := by
    intro cgN cgD
    unfold linNumF
    dsimp only
    rw [hhasRh, hdSE]
    have hbc : ∀ (b : Bool) (x : ℤ), @Bool.rec (fun _ => ℤ) 0 x b = if b = true then x else 0 := by
      intro b x; cases b <;> rfl
    rw [hbc, hbc, hbc]
    simp only [decide_eq_true_eq]
    have hmul : ∀ a b : ℕ, (Int.ofNat (a.mul b)) = (a : ℤ) * (b : ℤ) := fun a b => by
      change ((a * b : ℕ) : ℤ) = _; push_cast; rfl
    have hneg : ∀ a b c : ℤ, ((a.mul b).mul c).neg = -a * b * c := fun a b c => by
      change -((a * b) * c) = _; ring
    simp only [hmul, hneg, Int.ofNat_eq_natCast]
    rfl
  unfold uAAAPair at hp
  set linA0 := linNumF c (Int.ofNat dh1) (Int.ofNat dh2) hasRh hasH11 (Int.ofNat dStarEff) cNum cDen c.dg 1
  set linB := linNumF c (Int.ofNat dh1) (Int.ofNat dh2) hasRh hasH11 (Int.ofNat dStarEff) cNum cDen cgHiN cgHiD
  set linMax := maxInt (linA0 * (cgHiD : ℤ)) linB
  have hleA : linA0 * (cgHiD : ℤ) ≤ linMax := by dsimp only [linMax]; rw [maxInt_eq]; exact le_max_left _ _
  have hleB : linB ≤ linMax := by dsimp only [linMax]; rw [maxInt_eq]; exact le_max_right _ _
  have hcgPos : (0 : ℤ) < (cgHiD : ℤ) := by exact_mod_cast hcgD
  by_cases hm0 : c.m = 0
  · have hmb : Nat.beq c.m 0 = true := by rw [hm0]; rfl
    change (@Bool.casesOn (fun _ => Bool) (Nat.beq c.m 0) _
      (intBlt (c.unNum * (N : ℤ) * ((cDen * cgHiD : ℕ) : ℤ) + linMax) 0)) = true at hp
    rw [hmb] at hp
    have hlt := (intBlt_eq _ _).mp hp
    push_cast at hlt
    constructor <;> (unfold uAAA; dsimp only; rw [show (c.m == 0) = true from hmb]; simp only [↓reduceIte, decide_eq_true_eq])
    · rw [← hlin_eq c.dg 1]
      have h1 : (c.unNum * (N : ℤ) * ((cDen : ℤ) * (1 : ℕ)) + linA0) * (cgHiD : ℤ) < 0 := by
        have : (c.unNum * (N : ℤ) * ((cDen : ℤ) * (1 : ℕ)) + linA0) * (cgHiD : ℤ) =
            c.unNum * (N : ℤ) * ((cDen : ℤ) * (cgHiD : ℤ)) + linA0 * (cgHiD : ℤ) := by ring
        linarith
      nlinarith
    · rw [← hlin_eq cgHiN cgHiD]
      linarith
  · have hmb : Nat.beq c.m 0 = false := nbeq_false hm0
    have hδPos : (0 : ℤ) < (c.δDen : ℤ) := by
      rcases hδD with h0 | hp'; exact absurd h0 hm0; exact_mod_cast hp'
    have hmPos : (0 : ℤ) < mDen := by
      rw [hmDen, show (c.m == 0) = false from hmb]; simp only [Bool.false_eq_true, ↓reduceIte]
      have : (0 : ℤ) < (c.m : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      positivity
    have hscPos : (0 : ℤ) < 8 * (wY : ℤ) * (cDen : ℤ) := by
      have hw : (0 : ℤ) < (wY : ℤ) := by decide
      have hc : (0 : ℤ) < (cDen : ℤ) := by exact_mod_cast hcD
      positivity
    change (@Bool.casesOn (fun _ => Bool) (Nat.beq c.m 0) _ _) = true at hp
    rw [hmb] at hp
    have hlt := (intBlt_eq _ _).mp hp
    have hvN_eq :
        ((exactCountF wY (2 * A * c.m - 1) c.s : ℕ) : ℤ) * ((8 * wY * (cDen * cDen) : ℕ) : ℤ) -
          maxInt ((8 * wY * (cDen * cDen) : ℕ) : ℤ)
            (sharpF wY (2 * A * c.m - 1) (c.s - 2)
              (((2 * A * c.m - 1 : ℕ) : ℤ) * (cDen : ℤ) - (cNum : ℤ) * (wY : ℤ)) (cDen : ℤ)) =
        vquotNum 2 c.m c.s (cNum : ℤ) (cDen : ℤ) := by
      unfold vquotNum pointEnabled
      simp only [↓reduceIte, exactCountF_eq, sharpF_eq, maxInt_eq]
      push_cast; ring_nf
    have hlt0 :
        (((c.unNum * (N : ℤ) * ((cDen * cgHiD : ℕ) : ℤ) + linMax * mDen) * ((8 * wY * cDen : ℕ) : ℤ) -
          (c.vx : ℤ) *
            (((exactCountF wY (2 * A * c.m - 1) c.s : ℕ) : ℤ) * ((8 * wY * (cDen * cDen) : ℕ) : ℤ) -
              maxInt ((8 * wY * (cDen * cDen) : ℕ) : ℤ)
                (sharpF wY (2 * A * c.m - 1) (c.s - 2)
                  (((2 * A * c.m - 1 : ℕ) : ℤ) * (cDen : ℤ) - (cNum : ℤ) * (wY : ℤ)) (cDen : ℤ))) *
            (cgHiD : ℤ)) * (c.δDen : ℤ)) <
        -((c.vx : ℤ) * (c.δNum : ℤ) * ((N : ℤ) * mDen * ((8 * wY * cDen : ℕ) : ℤ) * ((cDen * cgHiD : ℕ) : ℤ))) := hlt
    rw [hvN_eq] at hlt0
    have hlt' :
        (((c.unNum * (N : ℤ) * ((cDen : ℤ) * (cgHiD : ℤ)) + linMax * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
          (c.vx : ℤ) * vquotNum 2 c.m c.s (cNum : ℤ) (cDen : ℤ) * (cgHiD : ℤ)) * (c.δDen : ℤ)) <
        -((c.vx : ℤ) * (c.δNum : ℤ) * ((N : ℤ) * mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * ((cDen : ℤ) * (cgHiD : ℤ)))) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hlt0
    have hmDen_val : (c.m : ℤ) * (c.m : ℤ) = mDen := by
      rw [hmDen, show (c.m == 0) = false from hmb]; rfl
    constructor <;> (unfold uAAA; dsimp only; rw [show (c.m == 0) = false from hmb]; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq])
    · rw [← hlin_eq c.dg 1, hmDen_val]
      have hsc_m : 0 < mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * (c.δDen : ℤ) := by positivity
      have hmul :
          (((c.unNum * (N : ℤ) * ((cDen : ℤ) * (1 : ℕ)) + linA0 * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
            (c.vx : ℤ) * vquotNum 2 c.m c.s (cNum : ℤ) (cDen : ℤ) * (1 : ℕ)) * (c.δDen : ℤ)) * (cgHiD : ℤ) <
          (-((c.vx : ℤ) * (c.δNum : ℤ) * ((N : ℤ) * mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * ((cDen : ℤ) * (1 : ℕ))))) * (cgHiD : ℤ) := by
        have hstep : linA0 * (cgHiD : ℤ) * (mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * (c.δDen : ℤ)) ≤
            linMax * (mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * (c.δDen : ℤ)) :=
          mul_le_mul_of_nonneg_right hleA hsc_m.le
        have hid1 :
            (((c.unNum * (N : ℤ) * ((cDen : ℤ) * (1 : ℕ)) + linA0 * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
              (c.vx : ℤ) * vquotNum 2 c.m c.s (cNum : ℤ) (cDen : ℤ) * (1 : ℕ)) * (c.δDen : ℤ)) * (cgHiD : ℤ) -
            (((c.unNum * (N : ℤ) * ((cDen : ℤ) * (cgHiD : ℤ)) + linMax * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
              (c.vx : ℤ) * vquotNum 2 c.m c.s (cNum : ℤ) (cDen : ℤ) * (cgHiD : ℤ)) * (c.δDen : ℤ)) =
            (linA0 * (cgHiD : ℤ) - linMax) * (mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * (c.δDen : ℤ)) := by push_cast; ring
        have hid2 :
            (-((c.vx : ℤ) * (c.δNum : ℤ) * ((N : ℤ) * mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * ((cDen : ℤ) * (1 : ℕ))))) * (cgHiD : ℤ) =
            -((c.vx : ℤ) * (c.δNum : ℤ) * ((N : ℤ) * mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * ((cDen : ℤ) * (cgHiD : ℤ)))) := by push_cast; ring
        linarith
      nlinarith
    · rw [← hlin_eq cgHiN cgHiD, hmDen_val]
      have hsc_m : 0 < mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * (c.δDen : ℤ) := by positivity
      have hstep : linB * (mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * (c.δDen : ℤ)) ≤
          linMax * (mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * (c.δDen : ℤ)) :=
        mul_le_mul_of_nonneg_right hleB hsc_m.le
      have hid :
          (((c.unNum * (N : ℤ) * ((cDen : ℤ) * (cgHiD : ℤ)) + linB * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
            (c.vx : ℤ) * vquotNum 2 c.m c.s (cNum : ℤ) (cDen : ℤ) * (cgHiD : ℤ)) * (c.δDen : ℤ)) -
          (((c.unNum * (N : ℤ) * ((cDen : ℤ) * (cgHiD : ℤ)) + linMax * mDen) * (8 * (wY : ℤ) * (cDen : ℤ)) -
            (c.vx : ℤ) * vquotNum 2 c.m c.s (cNum : ℤ) (cDen : ℤ) * (cgHiD : ℤ)) * (c.δDen : ℤ)) =
          (linB - linMax) * (mDen * (8 * (wY : ℤ) * (cDen : ℤ)) * (c.δDen : ℤ)) := by ring
      linarith
noncomputable def uAD6 (c:T3Cert):Bool:=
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
  let slopeNum:ℤ:=ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)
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
  let ptOk:Bool:=ptOkFast c
  let capCg:ℕ:=max (2+dh2) (1+dh1)
  let cgHiPair (cNum cDen:ℕ):ℕ × ℕ:=
   let den:=wY*cDen
   let lhs:=wY*cNum+2*cDen
   let rhs:=(c.dg+capCg)*den
   if lhs≤rhs then (c.dg,1)
   else (lhs-capCg*den,den)
  let (cgLoHiN,cgLoHiD):=cgHiPair c.cLoNum c.cLoDen
  let (cgHiHiN,cgHiHiD):=cgHiPair c.cHiNum c.cHiDen
  let hasRhF:Bool:=@Bool.casesOn (fun _ => Bool) (Nat.ble 1 dh1) false (Nat.ble 2 dh2)
  let dStarEffF:ℕ:=@Bool.casesOn (fun _ => ℕ) (Nat.beq c.mode 3) c.dStar (Nat.sub c.dStar 1)
  let mDenF:ℤ:=Int.ofNat (@Bool.casesOn (fun _ => ℕ) (Nat.beq c.m 0) (Nat.mul c.m c.m) 1)
  let epOk:Bool:=
   uAAAPair c (Int.ofNat dh1) (Int.ofNat dh2) hasRhF (Nat.beq c.mode 2) (Int.ofNat dStarEffF) mDenF c.cLoNum c.cLoDen cgLoHiN cgLoHiD &&
   uAAAPair c (Int.ofNat dh1) (Int.ofNat dh2) hasRhF (Nat.beq c.mode 2) (Int.ofNat dStarEffF) mDenF c.cHiNum c.cHiDen cgHiHiN cgHiHiD
  let capOk:Bool:=
   if c.m == 0 then true
   else checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1
  slopeAOk && slopeBOk && ptOk && epOk && capOk
