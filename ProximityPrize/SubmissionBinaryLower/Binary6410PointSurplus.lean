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
 ((2*B-1)*H+q*1048576*B)*428405+
  1048577*(q*B+H*(1+2097149*(2*B-1)+2*(B-2097151)))
theorem uAkb (q B H L : ℕ) (hB : 0 < B) (h : u2i q B H ≤ L*428405) :
 urM.uhQ q B H ≤ (L : ℚ) := by
 have hh : (u2i q B H:ℚ) ≤ ((L*428405 : ℕ) : ℚ) := by exact_mod_cast h
 have hpos : 1 ≤ 2*B := by omega
 unfold u2i at hh
 push_cast [Nat.cast_sub hpos] at hh
 change (2*(B:ℚ)-1)*(H:ℚ) + (((1048577:ℕ):ℚ)/((428405:ℕ):ℚ)) *
     ((q:ℚ)*(B:ℚ)+(H:ℚ)*(1+(2*((1048575:ℕ):ℚ)-1)*(2*(B:ℚ)-1)+
       2*((B-2097151:ℕ):ℚ))) + (q:ℚ)*((1048576:ℕ):ℚ)*(B:ℚ) ≤ (L:ℚ)
 simp only [Nat.cast_ofNat]
 linarith only [hh]
def checkPrice (d m s cHiNum cHiDen δNum δDen q:ℕ):Bool:=
 let H:=d*auxiliaryHeight d m s cHiNum cHiDen δNum δDen q+s*(u8m d)
 let B:=resultantDegree d m s cHiNum cHiDen
 decide (0 < B ∧ H ≤ priceLimit d ∧ u2i q B H ≤ priceLimit d*428405 ∧ B≤1_500_000_000_000)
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
  let unNat:ℕ:=c.unNum.toNat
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
       c.vlcg*(ul8.charge c.d2 c.dg c.d1 (rr)) +
       c.vlch1*(2*k-1-rr-dh1) +
       c.vlch2*(2*k-2-rr-dh2) +
       (if doRh then c.vrh*ug0 dh1 (2*k-1-rr) dh2 (2*k-2-rr) else 0) +
       (if doH11 then c.vh11*(2*k-2-rr) else 0)
      if Nat.ble (c.vx*rkN+h1*mDenNat) (unNat+baseSub*mDenNat) then true
      else if doRf0 then
       let rf0:ℕ:=
        if Nat.ble (dStarEff+3) k then 2*c.dg*k+dStarEff*rr-dStarEff*c.dg
        else uja c.mode c.dg dStarEff k rr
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
   uAAA c c.cLoNum c.cLoDen c.dg 1 &&
   uAAA c c.cLoNum c.cLoDen cgLoHiN cgLoHiD &&
   uAAA c c.cHiNum c.cHiDen c.dg 1 &&
   uAAA c c.cHiNum c.cHiDen cgHiHiN cgHiHiD
  let capOk:Bool:=
   if c.m == 0 then true
   else checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1
  slopeAOk && slopeBOk && ptOk && epOk && capOk
