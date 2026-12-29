import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.TipBranch60
import ProximityPrize.SubmissionBinaryLower.QuotRows67
set_option Elab.async false
set_option linter.all false
noncomputable section
section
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
local notation "Fld" =>BinaryIRSProfile.Field
local notation "Idx" =>BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
private def zDq (_ _ _:ℕ):Bool:=true
def vquotLbQ (d m s:ℕ) (c:ℚ):ℚ:=
 if zDq d m s then
  let W:=2*A*m-1
  ((udw wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-c*wY))/((N:ℚ)*m*m)
 else uwN.vquotLbQ (2*A*m-1) d m s c
def wqv (d m s:ℕ) (cNum cDen:ℤ):ℤ:=
 if zDq d m s then
  let W:=2*A*m-1
  (uz0.exactCount wY W s:ℤ)*(8*(wY:ℤ)*cDen*cDen)-
   max (8*(wY:ℤ)*cDen*cDen) (uz0.sharp wY W (s-d) ((W:ℤ)*cDen-cNum*wY) cDen)
 else
  let W:=2*A*m-1
  (uz0.exactCount wY W s:ℤ)*(8*(wY:ℤ)*cDen*cDen)-
   udo.uAP9 wY (s-d) ((W:ℤ)*cDen-cNum*wY) cDen
theorem u9G (d m s:ℕ) (hm:0< m) {lo hi c:ℚ}
  (hlo:lo<= c) (hhi:c<= hi) (hlt:lo< hi):
  let t:=(c-lo)/(hi-lo)
  (1-t)*vquotLbQ d m s lo+t*vquotLbQ d m s hi<=vquotLbQ d m s c:=by
 intro t
 unfold vquotLbQ
 split_ifs
 ·let W:=2*A*m-1
  let D:ℚ:=(N:ℚ)*m*m
  have npos:(0:ℚ)< N:=by decide
  have mpos:(0:ℚ)< m:=by exact_mod_cast hm
  have dpos:0< D:=by dsimp[D];positivity
  have hden:0< hi-lo:=sub_pos.mpr hlt
  have ht0:0<= t:=div_nonneg (sub_nonneg.mpr hlo) hden.le
  have ht1:t<=1:=(div_le_one hden).mpr (sub_le_sub_right hhi lo)
  have hx:c=(1-t)*lo+t*hi:=by dsimp[t];field_simp[hden.ne'];ring
  have hW:((W:ℚ)-c*wY)=(1-t)*((W:ℚ)-lo*wY)+t*((W:ℚ)-hi*wY):=by
   rw[hx]
   ring
  have hconv:=uACb wY W (s-d) ((W:ℚ)-lo*wY) ((W:ℚ)-hi*wY) t ht0 ht1
  rw[<-hW] at hconv
  change (1-t)*(((udw wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-lo*wY))/D)+
   t*(((udw wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-hi*wY))/D)<=_
  rw[show ∀ v l r:ℚ,(1-t)*((v-l)/D)+t*((v-r)/D)=(v-((1-t)*l+t*r))/D from
   fun _ _ _=>by ring]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hconv _) dpos.le
 ·exact uwN.u9G _ d m s hm hlo hhi hlt
theorem uAQA (d m s WF:ℕ) (hm:0< m) (hW:WF<=2*A*m-1)
  {c:ℚ} (hc:c*wY<= WF):
  vquotLbQ d m s c <=
   ((udw wY (2*A*m-1) s-udw wY (2*A*m-1-WF) (s-d):ℕ):ℚ)/
    ((N:ℚ)*m*m):=by
 unfold vquotLbQ
 split_ifs
 ·let W:=2*A*m-1
  have sub_le:((W-WF:ℕ):ℚ)<=(W:ℚ)-c*wY:=by rw[Nat.cast_sub hW];linarith only[hc]
  have hup:=uACc wY W (W-WF) (s-d) ((W:ℚ)-c*wY) (by decide) (Nat.sub_le _ _) sub_le
  have exact_cast:(udw wY W s:ℚ)-(udw wY (W-WF) (s-d):ℚ) <=
    ((udw wY W s-udw wY (W-WF) (s-d):ℕ):ℚ):=by
   by_cases h:udw wY (W-WF) (s-d)<= udw wY W s
   ·rw[Nat.cast_sub h]
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)
  exact div_le_div_of_nonneg_right ((sub_le_sub_left (hup.trans (le_max_right (1:ℚ) _)) _).trans exact_cast) (by positivity)
 ·have h:=uwN.uAQA _ d m s WF hm hW hc
  exact h.trans (div_le_div_of_nonneg_right (by
   by_cases h:udw wY (2*A*m-1-WF) (s-d)<=udw wY (2*A*m-1) s
   ·rw[Nat.cast_sub h]
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)) (by positivity))
theorem uAnP (d m s:ℕ) (hm:0< m) (cNum cDen:ℤ) (hDen:0< cDen):
  (wqv d m s cNum cDen:ℚ)/(udo.vquotDen m cDen:ℚ)=
   vquotLbQ d m s ((cNum:ℚ)/cDen):=by
 unfold wqv vquotLbQ
 simp only [uz0.uAEt,uz0.sharp_eq wY _ _ _ _ (by decide) hDen]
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
  rw[hz,<-uACa wY W (s-d) _ cDen (by decide) hDen]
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
  rw[hz,<-udo.uBP4 wY (s-d) (by decide) _ _ hDen]
  push_cast
  field_simp[den.ne',wm.ne',nm.ne',mm.ne']
  ring
theorem uBP6 (d m s W_F:ℕ) (hm:0 < m)
  {c:ℚ} (hc:c*(wY:ℚ)<=(W_F:ℚ)):
  vquotLbQ d m s c <=
   ((udw wY (2*A*m-1) s-udw wY (2*A*m-1-W_F) (s-d):ℕ):ℚ) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
 by_cases hW:W_F<=2*A*m-1
 ·exact uAQA d m s W_F hm hW hc
 ·have hsub0:2*A*m-1-W_F=0:=by omega
  rw[hsub0,u9F wY (s-d) (by norm_num[wY])]
  have hNm2:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
   have hN:(0:ℚ)<(N:ℚ):=by norm_num[N]
   have hmQ:(0:ℚ)<(m:ℚ):=by exact_mod_cast hm
   positivity
  have h1_le:(1:ℚ)<=uqX wY (((2*A*m-1:ℕ):ℚ)-c*(wY:ℚ)) (s-d):=
   uCcc wY _ (s-d) (by norm_num[wY])
  have hv_ge1:1<=udw wY (2*A*m-1) s:=by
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
def wo9 (m:ℕ):ℕ:=2*A*m-1
def wqN (d m s cHiNum cHiDen:ℕ):ℕ:=
 (d*wo9 m+s*(ceilDivNat (cHiNum*wY) cHiDen-d*(wY-1)))/wY
def u8m (d:ℕ):ℕ:=if d=1 then 468 else 195
def uAnN (w W s:ℕ):ℕ:=uz0.exactCount w W s
theorem uD06 (w W s:ℕ):uAnN w W s = udw w W s:=
 uz0.uAEt w W s
def VGR (r u v m a b:ℕ):ℕ:=
 ceilDivNat ((r*u*N+v)*b) (N*m*m*a) + 1
theorem uBW9 (r u v m a b:ℕ) (hm:0 < m) (ha:0 < a) (hb:0 < b):
 ((r:ℚ)*u+(v:ℚ)/N)/((m:ℚ)*m*((a:ℚ)/b)) + 1 <= (VGR r u v m a b:ℚ):=by
 have hN:0 < N:=by decide
 have dn:0 < N*m*m*a:=by positivity
 have divBound (x y:ℕ) (hy:0 < y):x <= ceilDivNat x y * y:=by
  unfold ceilDivNat
  have high:=Nat.mod_lt (x+y-1) hy
  have total:=Nat.mod_add_div (x+y-1) y
  rw [Nat.mul_comm ((x+y-1)/y)]
  omega
 have h:=divBound ((r*u*N+v)*b) _ dn
 let c:=ceilDivNat ((r*u*N+v)*b) (N*m*m*a)
 have cast:((r:ℚ)*u*N+v)*b <= (c:ℚ)*((N:ℚ)*m*m*a):=by
  exact_mod_cast h
 unfold VGR
 rw [Nat.cast_add,Nat.cast_one]
 refine add_le_add ?_ le_rfl
 change ((r:ℚ)*u+(v:ℚ)/N)/((m:ℚ)*m*((a:ℚ)/b)) <= (c:ℚ)
 have hNQ:(0:ℚ)<N:=by exact_mod_cast hN
 have hmQ:(0:ℚ)<m:=by exact_mod_cast hm
 have haQ:(0:ℚ)<a:=by exact_mod_cast ha
 have hbQ:(0:ℚ)<b:=by exact_mod_cast hb
 field_simp
 linarith only [cast]
theorem uBXA (r u q x v m a b:ℕ) (hm:0 < m) (ha:0 < a) (hb:0 < b):
 ((r:ℚ)*u+(q:ℚ)*x*v/N)/((m:ℚ)*m*((a:ℚ)/b)) + 1 <= (VGR r u (q*x*v) m a b:ℚ):=by
 have h:=uBW9 r u (q*x*v) m a b hm ha hb
 simpa only [Nat.cast_mul] using h
def wou (d m s cHiNum cHiDen δNum δDen q:ℕ):ℕ:=
 let W:=wo9 m
 let V:=uAnN wY W s - uAnN wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d)
 max ((u8m d)+q*(W/wY))
  (VGR (uun m (s-d)) (u8m d) (q*(W/wY)*V) m δNum δDen)
def wr2 (d:ℕ):ℕ:=
 if d=1 then 0x10a741a46277adf8 else 0x7ce6633894116000
def u2i (q B H:ℕ):ℕ:=
 ((2*B-1)*H+q*1048576*B)*428245+
  1048577*(q*B+H*(1+2097149*(2*B-1)+2*(B-2097151)))
theorem uAkb (q B H L:ℕ) (hB:0 < B) (h:u2i q B H <= L*428245):
 urM.uhQ q B H <= (L:ℚ):=by
 have hh:(u2i q B H:ℚ) <= ((L*428245:ℕ):ℚ):=by exact_mod_cast h
 have hpos:1 <= 2*B:=by omega
 unfold u2i at hh
 push_cast [Nat.cast_sub hpos] at hh
 change (2*(B:ℚ)-1)*(H:ℚ) + (((1048577:ℕ):ℚ)/((428245:ℕ):ℚ)) *
     ((q:ℚ)*(B:ℚ)+(H:ℚ)*(1+(2*((1048575:ℕ):ℚ)-1)*(2*(B:ℚ)-1)+
       2*((B-2097151:ℕ):ℚ))) + (q:ℚ)*((1048576:ℕ):ℚ)*(B:ℚ) <= (L:ℚ)
 simp only [Nat.cast_ofNat]
 linarith only [hh]
def wjf (d m s cHiNum cHiDen δNum δDen q:ℕ):Bool:=
 let H:=d*wou d m s cHiNum cHiDen δNum δDen q+s*(u8m d)
 let B:=wqN d m s cHiNum cHiDen
 decide (0 < B/\H <= wr2 d/\u2i q B H <= wr2 d*428245/\B<=1_500_000_000_000)
theorem uAri {d m s cHiNum cHiDen δNum δDen q:ℕ}
 (hc:wjf d m s cHiNum cHiDen δNum δDen q=true):
 let H:=d*wou d m s cHiNum cHiDen δNum δDen q+s*(u8m d)
 let B:=wqN d m s cHiNum cHiDen
 max (H:ℚ) (urM.uhQ q B H) <= (wr2 d:ℚ)/\B<=1_500_000_000_000:=by
 unfold wjf at hc
 obtain ⟨pos,ht,hp,deg⟩:=of_decide_eq_true hc
 exact ⟨max_le (Nat.cast_le.mpr ht) (uAkb _ _ _ _ pos hp),deg⟩
def VFt (c:T1Cert) (cNum cDen:ℕ):Bool:=
 let dp:ℕ:=max c.d0Eff (c.d1+1)
 let hasRes:Bool:=decide (2<=c.d1)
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
  let vN:ℤ:=wqv 1 c.m c.s cZ dZ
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
  let hasRes:Bool:=decide (2<=c.d1)
  let mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
  let slopeNum:ℤ:=ujd 1 c.m c.s K0-ujd 1 c.m c.s (K0-1)
  let slopeOk:Bool:=
   (c.vx:ℤ)*slopeNum <=
    (2*(c.vlc1:ℤ)+if hasRes then 2*((c.d1:ℤ)+(dp:ℤ))*(c.vres:ℤ) else 0)*mDen
  let ptOk:Bool:=
   allNat (K0+1) fun k=>
    let rkN:ℤ:=ujd 1 c.m c.s k
    let h1:ℤ:=max 0 ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k-1:ℕ):ℤ))
    let resTerm:ℤ:=if hasRes then (c.vres:ℤ)*(upu c.d1 c.d0Eff k:ℤ) else 0
    let lhs:ℤ:=
     (c.vx:ℤ)*rkN+(h1-(c.vlc1:ℤ)*((2*k-1-c.d1:ℕ):ℤ)-resTerm)*mDen
    lhs<=c.unNum
  let epOk:Bool:=
   VFt c c.cLoNum c.cLoDen && VFt c c.cHiNum c.cHiDen
  let capOk:Bool:=
   if c.m == 0 then true
   else
    wjf 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 &&
    (!c.hasCap2 || wjf 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2)
  slopeOk && ptOk && epOk && capOk
def VUf (c:T2Cert) (cNum cDen:ℕ):Bool:=
 let hasRes:Bool:=decide (1<=c.d1/\2<=c.d2)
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
  let vN:ℤ:=wqv 2 c.m c.s cZ dZ
  let scale:ℤ:=8*(wY:ℤ)*dZ
  let objNum:ℤ:=(c.unNum*(N:ℤ)*dZ+linNum*mDen)*scale-(c.vx:ℤ)*vN
  let D:ℤ:=(N:ℤ)*mDen*scale*dZ
  objNum*(c.δDen:ℤ) < -((c.vx:ℤ)*(c.δNum:ℤ)*D)
noncomputable def FG2 (c:T2Cert):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else
  let K0:ℕ:=max c.d1 c.d2+3
  let hasRes:Bool:=decide (1<=c.d1/\2<=c.d2)
  let mDen:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
  let slopeNum:ℤ:=ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)
  let slopeOk:Bool:=
   (c.vx:ℤ)*slopeNum <=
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
    lhs<=c.unNum
  let epOk:Bool:=
   VUf c c.cLoNum c.cLoDen && VUf c c.cHiNum c.cHiDen
  let capOk:Bool:=
   if c.m == 0 then true
   else wjf 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1
  slopeOk && ptOk && epOk && capOk
def FcM (c:T3Cert) (cNum cDen cgNum cgDen:ℕ):Bool:=
 let dh2:ℤ:=(c.d2-c.dg:ℕ)
 let dh1:ℤ:=(c.d1-c.dg:ℕ)
 let hasRh:Bool:=decide (1<=c.d1-c.dg/\2<=c.d2-c.dg)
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
  let vN:ℤ:=wqv 2 c.m c.s (cNum:ℤ) (cDen:ℤ)
  let scale:ℤ:=8*(wY:ℤ)*(cDen:ℤ)
  let objNum:ℤ:=(c.unNum*(N:ℤ)*uZ+linNum*mDen)*scale-(c.vx:ℤ)*vN*(cgDen:ℤ)
  let D:ℤ:=(N:ℤ)*mDen*scale*uZ
  objNum*(c.δDen:ℤ) < -((c.vx:ℤ)*(c.δNum:ℤ)*D)
noncomputable def FVT (c:T3Cert):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 || c.dg == 0 || c.dg>c.d1 || c.dg>c.d2 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.dg % 2 != 0 then false
 else if c.hasDStar && (if c.mode == 3 then c.dStar<=1 else c.dStar == 0) then false
 else if c.mode == 3 && (!c.hasDStar || c.dStar == 0 || (c.dStar-1) % 2 != 0) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else if decide (c.unNum<0) then false
 else
  let dh2:ℕ:=c.d2-c.dg
  let dh1:ℕ:=c.d1-c.dg
  let hasRh:Bool:=decide (1<=dh1/\2<=dh2)
  let hasH11:Bool:=(c.mode == 2)
  let dStarEff:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
  let K0:ℕ:=max (if c.hasDStar then c.dStar else 0) (max c.d1 c.d2)+3
  let mDenNat:ℕ:=if c.m == 0 then 1 else c.m*c.m
  let mDen:ℤ:=(mDenNat:ℤ)
  let unNat:ℕ:=c.unNum.toNat
  let slopeNum:ℤ:=ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)
  let slopeAOk:Bool:=
   (c.vx:ℤ)*slopeNum <=
    (2*(c.vlch1:ℤ)+2*(c.vlch2:ℤ) +
     (if hasRh then 2*((dh1:ℤ)+(dh2:ℤ))*(c.vrh:ℤ) else 0) +
     (if c.hasDStar then 2*(c.dg:ℤ)*(c.vrf0:ℤ) else 0) +
     (if hasH11 then 2*(c.vh11:ℤ) else 0))*mDen
  let slopeBOk:Bool:=
   (c.vx:ℤ)*slopeNum <=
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
   if lhs<=rhs then (c.dg,1)
   else (lhs-capCg*den,den)
  let (cgLoHiN,cgLoHiD):=cgHiPair c.cLoNum c.cLoDen
  let (cgHiHiN,cgHiHiD):=cgHiPair c.cHiNum c.cHiDen
  let epOk:Bool:=
   FcM c c.cLoNum c.cLoDen c.dg 1 &&
   FcM c c.cLoNum c.cLoDen cgLoHiN cgLoHiD &&
   FcM c c.cHiNum c.cHiDen c.dg 1 &&
   FcM c c.cHiNum c.cHiDen cgHiHiN cgHiHiD
  let capOk:Bool:=
   if c.m == 0 then true
   else wjf 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1
  slopeAOk && slopeBOk && ptOk && epOk && capOk
end ProximityPrize.SubmissionBinaryLower.ukI
end
section
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
structure Weights where
 ua:ℕ
 vg:ℕ
 vh1:ℕ
 vh2:ℕ
 vlcg:ℕ
 vlch1:ℕ
 vlch2:ℕ
 vrf0:ℕ
structure Plan where
 lo:ℚ
 hi:ℚ
 d:ℕ
 knee:ℕ
 d2:ℕ
 dg:ℕ
 d1:ℕ
 ds:ℕ
 mode:ℕ
 W:ℕ
 WFhi:ℕ
 T:ℕ
 scale:ℕ
 offset:ℕ
 delta:ℚ
 dual:Weights
def wnD (d knee k:ℕ):ℕ:=
 uun (mult 24 d knee k) 8-uun (mult 24 d knee k-k) 6
theorem zUD (d knee k:ℕ):
  wnD d knee k=rankKerD (mult 24 d knee k) 8-rankKerD (mult 24 d knee k-k) 6:=by
 simp only[wnD,u8M]
def fit (hit:Bool) (a:ℕ):=if hit then a else 0
def Shape (d2 dg d1 ds mode:ℕ):Prop:=
 (0<dg/\dg<=12/\2*(dg/2)=dg)/\(0<ds/\ds<=14)/\mode≠3/\dg<=d2/\dg<=d1
def ziF (p:Plan) (k r:ℕ):ℕ:=
 if p.ds+3<=k then 2*p.dg*k+p.ds*r-p.ds*p.dg
 else uja p.mode p.dg p.ds k r
private theorem uBFv (p:Plan) (shape:Shape p.d2 p.dg p.d1 p.ds p.mode):
  (0<p.dg/\p.dg<=12/\2*(p.dg/2)=p.dg)/\
  (0<p.ds/\p.ds<=14)/\p.mode≠3/\p.dg<=p.d2/\p.dg<=p.d1:=by
 exact shape
private theorem qJM (p:Plan) (shape:Shape p.d2 p.dg p.d1 p.ds p.mode) (k r:ℕ):
  ziF p k r=uja p.mode p.dg p.ds k r:=by
 obtain ⟨hg,hs,hm,_,_⟩:=uBFv p shape
 unfold ziF
 split_ifs with hk
 ·exact (uAXg _ _ _ _ _ hg.1 hs.1 hg.2.2 (fun e=>(hm e).elim) hk).symm
 ·rfl
def rhs (p:Plan) (k r:ℕ) (hit:Bool):ℕ:=
 p.dual.vg*fit hit r+p.dual.vh1*fit hit (2*k-1-r)+p.dual.vh2*fit hit (2*k-2-r)+
  p.dual.vlcg*ul8.charge p.d2 p.dg p.d1 r+
  p.dual.vlch1*(2*k-1-r-(p.d1-p.dg))+
  p.dual.vlch2*(2*k-2-r-(p.d2-p.dg))+
  p.dual.vrf0*ziF p k r
def point (p:Plan) (k r:ℕ) (hit:Bool):Prop:=
 p.scale*wnD p.d p.knee k+576*fit hit p.dual.ua<=p.offset+576*rhs p k r hit
instance (p:Plan) (k r:ℕ) (hit:Bool):Decidable (point p k r hit):=
 inferInstanceAs (Decidable (_<=_))
def wwH (p:Plan):Bool:=(List.range 25).all fun k=>
 (List.range (2*k+1)).all fun r=>decide (point p k r false) && decide (point p k r true)
private theorem uAuv (d knee k:ℕ) (hknee:2<=knee/\knee<=24)
  (h:24<=k):wnD d knee k=rankKerD (24-d) 8:=by
 rw[zUD]
 unfold mult
 rw[if_neg (by omega),Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero,
  Nat.sub_eq_zero_of_le ((Nat.sub_le _ _).trans h)]
 simp[rankKerD]
theorem uC7Z (p:Plan) (hknee:2<=p.knee/\p.knee<=24)
  (shape:Shape p.d2 p.dg p.d1 p.ds p.mode) (checked:wwH p=true)
  (k r:ℕ) (hr:r<=2*k) (hit:Bool):point p k r hit:=by
 obtain ⟨hdg,hds,_,_,_⟩:=uBFv p shape
 have bounded (a b:ℕ) (ha:a<=24) (hb:b<=2*a):point p a b hit:=by
  have h:=(List.all_eq_true.mp checked) a (List.mem_range.mpr (by omega))
  have e:=(Bool.and_eq_true _ _).mp ((List.all_eq_true.mp h) b (List.mem_range.mpr (by omega)))
  cases hit
  ·exact of_decide_eq_true e.1
  ·exact of_decide_eq_true e.2
 by_cases hk:k<=24
 ·exact bounded k r hk hr
 ·let r₀:=min r 48
  have rle:r₀<= r:=min_le_left _ _
  have hr₀:r₀<=48:=min_le_right _ _
  have a₁:2*24-1-r₀<=2*k-1-r:=by dsimp[r₀];omega
  have a₂:2*24-2-r₀<=2*k-2-r:=by dsimp[r₀];omega
  have a₃:ul8.charge p.d2 p.dg p.d1 r₀ <=
    ul8.charge p.d2 p.dg p.d1 r:=by
   have h:=ul8.uArc p.d2 p.dg p.d1 r₀ r (r-r₀)
    rle rfl (by dsimp[r₀];omega)
   omega
  have a₄:2*24-1-r₀-(p.d1-p.dg)<=2*k-1-r-(p.d1-p.dg):=by dsimp[r₀];omega
  have a₅:2*24-2-r₀-(p.d2-p.dg)<=2*k-2-r-(p.d2-p.dg):=by dsimp[r₀];omega
  have al:ziF p 24 r₀<=ziF p k r:=by
   simp only[ziF,if_pos (show p.ds+3<=24 by omega),
    if_pos (show p.ds+3<=k by omega)]
   exact Nat.sub_le_sub_right (Nat.add_le_add
    (Nat.mul_le_mul_left (2*p.dg) (by omega))
    (Nat.mul_le_mul_left p.ds rle)) _
  have fit_mono {a b:ℕ} (h:a<= b):fit hit a<= fit hit b:=by cases hit<;>simp[fit,h]
  have growth:rhs p 24 r₀ hit<= rhs p k r hit:=by
   unfold rhs
   gcongr
   ·exact fit_mono rle
   ·exact fit_mono a₁
   ·exact fit_mono a₂
  have h:=bounded 24 r₀ le_rfl (by exact hr₀)
  unfold point at h ⊢
  rw[uAuv p.d p.knee k hknee (by omega),<-uAuv p.d p.knee 24 hknee le_rfl]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ growth) _)
noncomputable def zvj (f:ℕ->Bool) (n:ℕ):Bool:=Nat.rec true (fun k acc=>acc && f k) n
theorem uAo3 (f:ℕ->Bool) (n:ℕ):zvj f n=(List.range n).all f:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  show (zvj f n && f n)=_
  rw[List.range_succ,List.all_append,ih]
  simp
noncomputable def xjt (p:Plan) (k r:ℕ) (hit:Bool):ℕ:=
 Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
  (Nat.mul p.dual.vg (fit hit r)) (Nat.mul p.dual.vh1 (fit hit (2*k-1-r))))
  (Nat.mul p.dual.vh2 (fit hit (2*k-2-r))))
  (Nat.mul p.dual.vlcg (ul8.charge p.d2 p.dg p.d1 r)))
  (Nat.mul p.dual.vlch1 (2*k-1-r-(p.d1-p.dg))))
  (Nat.mul p.dual.vlch2 (2*k-2-r-(p.d2-p.dg))))
  (Nat.mul p.dual.vrf0 (ziF p k r))
private theorem uDbE (a b c d:ℕ):
    c*b + a*d - 2*(a*c) <= utt a b c d:=by
 unfold utt
 by_cases ha:(a == 0) = true
 · have:a = 0:=by simpa using ha
   simp [this]
 by_cases hc:(c == 0) = true
 · have:c = 0:=by simpa using hc
   rw [if_neg ha,if_pos hc]
   simp [this]
 · rw [if_neg ha,if_neg hc]
   dsimp only
   have cap (v w:ℕ):
       2 * min (a*c) v + min (a*c - min (a*c) v) w <= 2*(a*c):=by
    have h₁:=min_le_left (a*c) v
    have h₂:=min_le_left (a*c - min (a*c) v) w
    omega
   exact Nat.sub_le_sub_left (cap _ _) _
private theorem uDHt (p:Plan) (k r:ℕ) (he:2*(p.dg/2) = p.dg)
    (hm:p.mode ≠ 3) (hk:0 < k):
    2*p.dg*k + p.ds*r - p.ds*p.dg <= ziF p k r:=by
 have x:p.dg/2 * (4*k+4) = 2*p.dg*k + 2*p.dg:=by
  calc
   _ = 2*(2*(p.dg/2))*k + 2*(2*(p.dg/2)):=by ring
   _ = _:=by rw [he]
 have y:2*(p.ds*(p.dg/2)) = p.ds*p.dg:=by
  rw [mul_left_comm,he]
 have bound:=uDbE p.ds (4*k+4) (p.dg/2) r
 rw [x,y] at bound
 have v:2*p.dg*k + p.ds*r - p.ds*p.dg <=
     utt p.ds (4*k+4) (p.dg/2) r - 2*p.dg:=by omega
 unfold ziF
 split
 · exact le_rfl
 · unfold uja
   rw [if_neg (by simpa using hk.ne'),if_neg (by simpa using hm)]
   split
   · exact v.trans (le_max_left _ _)
   · exact v
private noncomputable def xPA (p:Plan) (k:ℕ) (g:Bool->ℕ):Bool:=
 decide (Nat.add (Nat.mul p.scale (wnD p.d p.knee k)) (Nat.mul 576 (fit false p.dual.ua)) <=
   Nat.add p.offset (Nat.mul 576 (g false))) &&
 decide (Nat.add (Nat.mul p.scale (wnD p.d p.knee k)) (Nat.mul 576 (fit true p.dual.ua)) <=
   Nat.add p.offset (Nat.mul 576 (g true)))
private theorem uAp4 (p:Plan) (k:ℕ) (g:Bool->ℕ)
    (h:xPA p k g = true) (b:Bool):
    p.scale*wnD p.d p.knee k + 576*fit b p.dual.ua <= p.offset + 576*g b:=by
 have h':=(Bool.and_eq_true _ _).mp h
 cases b
 · exact of_decide_eq_true h'.1
 · exact of_decide_eq_true h'.2
structure znQ where
  a:ℕ
  b:ℕ
  c:ℕ
  d:ℕ
  e:ℕ
def XnB (p:Plan) (hit:Bool) (u:znQ):Bool:=
  decide (u.a <= fit hit p.dual.vh1/\u.b <= fit hit p.dual.vh2/\
    u.c <= p.dual.vlch1/\u.d <= p.dual.vlch2/\u.e <= p.dual.vlcg/\
    u.a + u.b + u.c + u.d <= fit hit p.dual.vg + u.e + p.dual.vrf0 * p.ds)
def uhy (p:Plan) (u:znQ) (k:ℕ):ℕ:=
  2*k*(u.a + u.b + u.c + u.d + p.dual.vrf0*p.dg) -
    (u.a + 2*u.b + u.c*(1+(p.d1-p.dg)) + u.d*(2+(p.d2-p.dg)) +
     u.e*p.dg + p.dual.vrf0*p.ds*p.dg)
private theorem VPV (n r d:ℕ) {m w:ℕ} (h:m <= w):
    m*n <= w*(n-d-r) + m*d + m*r:=by
  calc
    _ <= m*(n-d-r+d+r):=Nat.mul_le_mul_left _ (by omega)
    _ = m*(n-d-r) + m*d + m*r:=by rw [Nat.mul_add,Nat.mul_add]
    _ <= _:=Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _
private theorem uBOq (p:Plan) (hit:Bool) (u:znQ) (k r:ℕ)
    (he:2*(p.dg/2) = p.dg) (hm:p.mode ≠ 3)
    (ok:XnB p hit u = true):
    uhy p u k <= rhs p k r hit:=by
  by_cases h0:k = 0
  · subst k
    simp [uhy]
  unfold XnB at ok
  obtain ⟨ha,hb,hc,hd,he',bal⟩:=of_decide_eq_true ok
  have h₁:=VPV (2*k) r 1 ha
  have h₂:=VPV (2*k) r 2 hb
  have h₃:=VPV (2*k) r (1+(p.d1-p.dg)) hc
  have h₄:=VPV (2*k) r (2+(p.d2-p.dg)) hd
  rw [show 2*k-(1+(p.d1-p.dg))-r = 2*k-1-r-(p.d1-p.dg) by omega] at h₃
  rw [show 2*k-(2+(p.d2-p.dg))-r = 2*k-2-r-(p.d2-p.dg) by omega] at h₄
  have ch:r-p.dg <= ul8.charge p.d2 p.dg p.d1 r:=by
    unfold ul8.charge
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hg:u.e*r <= p.dual.vlcg * ul8.charge p.d2 p.dg p.d1 r + u.e*p.dg:=by
    calc
      _ <= u.e*(r-p.dg+p.dg):=Nat.mul_le_mul_left _ (by omega)
      _ <= _:=by
        rw [Nat.mul_add]
        exact Nat.add_le_add_right (Nat.mul_le_mul he' ch) _
  have hr:=Nat.mul_le_mul_left p.dual.vrf0
    (Nat.sub_le_iff_le_add.mp (uDHt p k r he hm (Nat.pos_of_ne_zero h0)))
  have hb':=Nat.mul_le_mul_right r bal
  have hall:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) (Nat.add_le_add h₃ h₄))
    (Nat.add_le_add (Nat.add_le_add hg hr) hb')
  have move (w z:ℕ):w * fit hit z = fit hit w * z:=by cases hit<;>simp [fit]
  let gap:=u.e*r + p.dual.vrf0*p.ds*r + (u.a+u.b+u.c+u.d)*r
  unfold uhy
  apply Nat.sub_le_iff_le_add.mpr
  suffices h:
      2*k*(u.a+u.b+u.c+u.d+p.dual.vrf0*p.dg) + gap <=
      rhs p k r hit + (u.a + 2*u.b + u.c*(1+(p.d1-p.dg)) + u.d*(2+(p.d2-p.dg)) +
       u.e*p.dg + p.dual.vrf0*p.ds*p.dg) + gap from Nat.le_of_add_le_add_right h
  unfold rhs
  rw [move,move,move]
  exact le_trans (le_of_eq (by dsimp only [gap];ring):_ <= _) (le_trans hall (le_of_eq (by dsimp only [gap];ring)))
noncomputable def wvL (p:Plan) (x y:znQ) (k:ℕ):Bool:=
  (decide (p.scale*wnD p.d p.knee k <= p.offset + 576*uhy p x k) &&
   decide (p.scale*wnD p.d p.knee k + 576*p.dual.ua <= p.offset + 576*uhy p y k)) ||
  zvj (fun r =>xPA p k (xjt p k r)) (2*k+1)
theorem ub8 (p:Plan) (x y:znQ)
    (h:((decide (2*(p.dg/2) = p.dg/\p.mode ≠ 3) && XnB p false x &&
       XnB p true y) && zvj (wvL p x y) 25) = true):
    wwH p = true:=by
  obtain ⟨h,rows⟩:=(Bool.and_eq_true _ _).mp h
  obtain ⟨h,hy⟩:=(Bool.and_eq_true _ _).mp h
  obtain ⟨h,hx⟩:=(Bool.and_eq_true _ _).mp h
  obtain ⟨he,hm⟩:=of_decide_eq_true h
  rw [uAo3] at rows
  unfold wwH
  apply List.all_eq_true.mpr
  intro k hk
  have row:=List.all_eq_true.mp rows k hk
  unfold wvL at row
  apply List.all_eq_true.mpr
  intro r hr
  apply (Bool.and_eq_true _ _).mpr
  rcases (Bool.or_eq_true _ _).mp row with line | exactRow
  · obtain ⟨h₁,h₂⟩:=(Bool.and_eq_true _ _).mp line
    have a:=(of_decide_eq_true h₁).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 576 (uBOq p false x k r he hm hx)) p.offset)
    have b:=(of_decide_eq_true h₂).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 576 (uBOq p true y k r he hm hy)) p.offset)
    constructor
    · apply decide_eq_true
      simpa only [point,fit,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero] using a
    · exact decide_eq_true b
  · rw [uAo3] at exactRow
    have h:=List.all_eq_true.mp exactRow r hr
    exact ⟨decide_eq_true (uAp4 _ _ _ h false),decide_eq_true (uAp4 _ _ _ h true)⟩
def wxP (p:Plan) (c g:ℚ):ℚ:=
 -(p.dual.ua:ℚ)*A+
 p.dual.vg*(g*wY)+p.dual.vh1*((c-1-g)*wY+1)+p.dual.vh2*((c-2-g)*wY+2)+
 p.dual.vlcg*((g-p.dg)*wY)+
 p.dual.vlch1*((c-1-g-((p.d1-p.dg:ℕ):ℚ))*wY+1)+
 p.dual.vlch2*((c-2-g-((p.d2-p.dg:ℕ):ℚ))*wY+2)+
 p.dual.vrf0*(((p.dg*(c-p.ds)+p.ds*g))*wY)
def wkR (p:Plan) (c g:ℚ):ℚ:=
 p.delta+(p.offset:ℚ)/(576*p.scale)+wxP p c g/((N:ℚ)*p.scale)
def top (d2 dg d1:ℕ) (c:ℚ):ℚ:=
 max (dg:ℚ) (c-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ))
def quotient (p:Plan) (c:ℚ):ℚ:=uwN.vquotLbQ p.W 2 24 8 c
def Corners (p:Plan):Prop:=
 wkR p p.lo (p.dg:ℚ)< quotient p p.lo/\wkR p p.lo (top p.d2 p.dg p.d1 p.lo)< quotient p p.lo/\
 wkR p p.hi (p.dg:ℚ)< quotient p p.hi/\wkR p p.hi (top p.d2 p.dg p.d1 p.hi)< quotient p p.hi
private theorem affine (p:Plan) (x y a b t:ℚ):
  wkR p ((1-t)*x+t*y) ((1-t)*a+t*b)=(1-t)*wkR p x a+t*wkR p y b:=by
 unfold wkR wxP
 ring
theorem between {a b c d t:ℚ} (h₀:0<= t) (h₁:t<=1) (hl:a< c) (hr:b< d):
  (1-t)*a+t*b<(1-t)*c+t*d:=by
 by_cases h:t=0
 ·simpa [h] using hl
 have pos:0< t:=lt_of_le_of_ne h₀ (Ne.symm h)
 have hm:=mul_lt_mul_of_pos_left hr pos
 have he:=mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr h₁)
 linarith
theorem qXx (p:Plan) (ok:Corners p) (span:p.lo< p.hi) (c g:ℚ)
  (low:p.lo<= c) (high:c<= p.hi) (gl:(p.dg:ℚ)<= g) (gu:g<= top p.d2 p.dg p.d1 c):
  wkR p c g< quotient p c:=by
 let t:=(c-p.lo)/(p.hi-p.lo)
 have den:0< p.hi-p.lo:=sub_pos.mpr span
 have t₀:0<= t:=div_nonneg (sub_nonneg.mpr low) den.le
 have t₁:t<=1:=(div_le_one den).mpr (sub_le_sub_right high _)
 have cl:c=(1-t)*p.lo+t*p.hi:=by dsimp[t];field_simp[den.ne'];ring
 let sh:ℚ:=((max (2+(p.d2-p.dg)) (1+(p.d1-p.dg)):ℕ):ℚ)
 let ceiling:=(1-t)*top p.d2 p.dg p.d1 p.lo+t*top p.d2 p.dg p.d1 p.hi
 have mb:(p.dg:ℚ)<= ceiling:=by
  have l:=mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr t₁)
  have r:=mul_le_mul_of_nonneg_left (le_max_left ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) t₀
  change (1-t)*(p.dg:ℚ)<=(1-t)*top p.d2 p.dg p.d1 p.lo at l
  change t*(p.dg:ℚ)<= t*top p.d2 p.dg p.d1 p.hi at r
  dsimp only[ceiling]
  nlinarith only[l,r]
 have mc:g<= ceiling:=by
  refine gu.trans (max_le mb ?_)
  have l:=mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.lo-sh+2/wY)) (sub_nonneg.mpr t₁)
  have r:=mul_le_mul_of_nonneg_left (le_max_right ((p.dg:ℚ):ℚ) (p.hi-sh+2/wY)) t₀
  change _<=(1-t)*top p.d2 p.dg p.d1 p.lo at l
  change _<= t*top p.d2 p.dg p.d1 p.hi at r
  rw[cl]
  dsimp only[ceiling,sh] at l r ⊢
  nlinarith only[l,r]
 have sec:(1-t)*quotient p p.lo+t*quotient p p.hi<= quotient p c:=
  uwN.u9G p.W 2 24 8 (by decide) low high span
 have bot:wkR p c (p.dg:ℚ)< quotient p c:=by
  have ax:=affine p p.lo p.hi (p.dg:ℚ) (p.dg:ℚ) t
  rw[<-cl,show (1-t)*((p.dg:ℚ):ℚ)+t*(p.dg:ℚ)=(p.dg:ℚ) by ring] at ax
  rw[ax]
  exact (between t₀ t₁ ok.1 ok.2.2.1).trans_le sec
 have cap:wkR p c ceiling< quotient p c:=by
  have ax:=affine p p.lo p.hi (top p.d2 p.dg p.d1 p.lo) (top p.d2 p.dg p.d1 p.hi) t
  rw[<-cl] at ax
  change wkR p c ceiling=_ at ax
  rw[ax]
  exact (between t₀ t₁ ok.2.1 ok.2.2.2).trans_le sec
 by_cases z:(p.dg:ℚ)=ceiling
 ·have eq:g=(p.dg:ℚ):=le_antisymm (mc.trans z.symm.le) gl
  rwa [eq]
 ·have pos:0< ceiling-(p.dg:ℚ):=sub_pos.mpr (lt_of_le_of_ne mb z)
  let u:=(g-(p.dg:ℚ))/(ceiling-(p.dg:ℚ))
  have u₀:0<= u:=div_nonneg (sub_nonneg.mpr gl) pos.le
  have u₁:u<=1:=(div_le_one pos).mpr (sub_le_sub_right mc _)
  have ge:g=(1-u)*(p.dg:ℚ)+u*ceiling:=by dsimp[u];field_simp[pos.ne'];ring
  have ax:=affine p c c (p.dg:ℚ) ceiling u
  rw[show (1-u)*c+u*c=c by ring,<-ge] at ax
  rw[ax,<-show (1-u)*quotient p c+u*quotient p c=quotient p c by ring]
  exact between u₀ u₁ bot cap
structure Profile {I:Type*} [Fintype I] (d2 dg d1 ds mode:ℕ) (k r:I->ℕ) (S:Finset I) (c g:ℚ):Prop where
 rcap: ∀ i,r i<=2*k i
 many:A<= S.card
 gFit:(∑ i∈S,(r i:ℚ))<= g*wY
 h1Fit:(∑ i∈S,((2*k i-1-r i:ℕ):ℚ))<=(c-1-g)*wY+1
 h2Fit:(∑ i∈S,((2*k i-2-r i:ℕ):ℚ))<=(c-2-g)*wY+2
 gLead:(∑ i,((ul8.charge d2 dg d1 (r i):ℕ):ℚ))<=(g-dg)*wY
 h1Lead:(∑ i,((2*k i-1-r i-(d1-dg):ℕ):ℚ))<=(c-1-g-((d1-dg:ℕ):ℚ))*wY+1
 h2Lead:(∑ i,((2*k i-2-r i-(d2-dg):ℕ):ℚ))<=(c-2-g-((d2-dg:ℕ):ℚ))*wY+2
 rf:(∑ i,(uja mode dg ds (k i) (r i):ℚ))<=((dg*(c-ds)+ds*g))*wY
theorem zo7 {I:Type*} [Fintype I] [DecidableEq I] (S:Finset I) (f:I->ℕ):
  (∑ i,fit (decide (i∈S)) (f i))=∑ i∈S,f i:=by
 rw[show S=Finset.univ.filter (·∈S) by ext i;simp,Finset.sum_filter]
 simp[fit]
theorem spatial {I:Type*} [Fintype I] [DecidableEq I] (n:Fintype.card I=N)
  (p:Plan) (hknee:2<=p.knee/\p.knee<=24)
  (shape:Shape p.d2 p.dg p.d1 p.ds p.mode) (points:wwH p=true) (ok:Corners p)
  (span:p.lo< p.hi) (scale:0< p.scale)
  (k r:I->ℕ) (S:Finset I) (c g:ℚ) (low:p.lo<= c) (high:c<= p.hi)
  (gl:(p.dg:ℚ)<= g) (gu:g<= top p.d2 p.dg p.d1 c) (h:Profile p.d2 p.dg p.d1 p.ds p.mode k r S c g):
  p.delta+(∑ i,(wnD p.d p.knee (k i):ℚ))/((N:ℚ)*576)< quotient p c:=by
 classical
 let v:=p.dual
 let u (i:I):=rhs p (k i) (r i) (decide (i∈S))
 have pt:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:I) _=>
  uC7Z p hknee shape points (k i) (r i) (h.rcap i) (decide (i∈S)))
 change (∑ i,(p.scale*wnD p.d p.knee (k i)+576*fit (decide (i∈S)) v.ua))<=
  (∑ i,(p.offset+576*u i)) at pt
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,zo7,Finset.sum_const,Finset.card_univ,n,
  nsmul_eq_mul,Nat.cast_id] at pt
 have pq:(p.scale:ℚ)*(∑ i,(wnD p.d p.knee (k i):ℚ))+576*(S.card:ℚ)*v.ua<=
   (N:ℚ)*p.offset+576*(∑ i,(u i:ℚ)):=by
  exact_mod_cast (show p.scale*(∑ i,wnD p.d p.knee (k i))+576*S.card*v.ua<= N*p.offset+576*(∑ i,u i) by
   simpa only [mul_assoc] using pt)
 have expr:(∑ i,u i) =
   v.vg*(∑ i∈S,r i)+v.vh1*(∑ i∈S,(2*k i-1-r i))+v.vh2*(∑ i∈S,(2*k i-2-r i))+
   v.vlcg*(∑ i,ul8.charge p.d2 p.dg p.d1 (r i))+
   v.vlch1*(∑ i,(2*k i-1-r i-(p.d1-p.dg)))+
   v.vlch2*(∑ i,(2*k i-2-r i-(p.d2-p.dg)))+
   v.vrf0*(∑ i,uja p.mode p.dg p.ds (k i) (r i)):=by
  dsimp only[u,v,rhs]
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,zo7,qJM p shape]
 have eq:=congrArg (fun n:ℕ=>(n:ℚ)) expr
 push_cast at eq
 have lin:(∑ i,(u i:ℚ))-(S.card:ℚ)*v.ua<= wxP p c g:=by
  rw[eq]
  change _<= wxP p c g
  unfold wxP
  have count:(A:ℚ)<= S.card:=by exact_mod_cast h.many
  have h0:=mul_le_mul_of_nonneg_right count (Nat.cast_nonneg (α:=ℚ) v.ua)
  have h1:=mul_le_mul_of_nonneg_left h.gFit (Nat.cast_nonneg (α:=ℚ) v.vg)
  have h2:=mul_le_mul_of_nonneg_left h.h1Fit (Nat.cast_nonneg (α:=ℚ) v.vh1)
  have h3:=mul_le_mul_of_nonneg_left h.h2Fit (Nat.cast_nonneg (α:=ℚ) v.vh2)
  have h4:=mul_le_mul_of_nonneg_left h.gLead (Nat.cast_nonneg (α:=ℚ) v.vlcg)
  have h5:=mul_le_mul_of_nonneg_left h.h1Lead (Nat.cast_nonneg (α:=ℚ) v.vlch1)
  have h6:=mul_le_mul_of_nonneg_left h.h2Lead (Nat.cast_nonneg (α:=ℚ) v.vlch2)
  have h7:=mul_le_mul_of_nonneg_left h.rf (Nat.cast_nonneg (α:=ℚ) v.vrf0)
  dsimp only[v] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  linarith only[h0,h1,h2,h3,h4,h5,h6,h7]
 have sp:(0:ℚ)< p.scale:=by exact_mod_cast scale
 have nn:(0:ℚ)< N:=by decide
 have un:(∑ i,(wnD p.d p.knee (k i):ℚ))/((N:ℚ)*576) <=
   (p.offset:ℚ)/(576*p.scale)+wxP p c g/((N:ℚ)*p.scale):=by
  have raw:(p.scale:ℚ)*(∑ i,(wnD p.d p.knee (k i):ℚ))<=(N:ℚ)*p.offset+576*wxP p c g:=by
   linarith only[pq,lin]
  apply (div_le_iff₀ (by positivity)).mpr
  have clean:=(le_div_iff₀ sp).mpr (by linarith only[raw]:
   (∑ i,(wnD p.d p.knee (k i):ℚ))*p.scale<=(N:ℚ)*p.offset+576*wxP p c g)
  exact clean.trans (by field_simp[sp.ne',nn.ne'];ring_nf;exact le_rfl)
 have h:=qXx p ok span c g low high gl gu
 unfold wkR at h
 linarith only[h,un]
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
def loss (p:Plan):ℕ:=
 udw wY p.W 8*(p.W/(wY-1))+N*rankKerD (24+(p.knee-1)*p.d) 6*(197+8+2*(24+(p.knee-1)*p.d))
def degree (p:Plan):ℕ:=(2*p.W+8*(p.WFhi-2*(wY-1)))/wY
noncomputable def height (p:Plan):ℕ:=2*p.T+8*197
structure Valid (p:Plan):Prop where
 span:p.lo< p.hi
 dcap:p.d<=24
 knee:2<=p.knee/\p.knee<=24
 shape:Shape p.d2 p.dg p.d1 p.ds p.mode
 scale:0< p.scale
 positive:0< p.delta
 upper:p.hi*wY<= p.WFhi
 space:p.WFhi<= p.W
 globalCap:p.W/(wY-1)+197<= p.T
 localCap:8+2*(24+(p.knee-1)*p.d)+197<= p.T
 cost:(loss p:ℚ)<= p.delta*N*576*p.T
 load:p.W+p.d*(p.WFhi-(wY-1))<(2*24+(2*p.knee-3)*p.d)*A
 points:wwH p=true
 corners:Corners p
theorem FdP (W s:ℕ):
  gMoment wY W s<= udw wY W s*(W/(wY-1)):=by
 unfold gMoment
 rw[<-uAg0 _ _ _ (by decide)]
 calc
  (∑ e:KerDIdx wY W s,grade e.1) <= ∑ _e:KerDIdx wY W s,W/(wY-1):=
  Finset.sum_le_sum fun e _=>u7P _ _ _ (by decide) e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3u _ _ _ (by decide),Nat.cast_id]
theorem za9 (m s:ℕ):localMoment m s<= rankKerD m s*(s+2*m):=by
 rw[<-uAUn]
 calc
  (∑ e:LocalBasisIdx m s,localWeight e.1) <= ∑ _e:LocalBasisIdx m s,(s+2*m):=
  Finset.sum_le_sum fun e _=>uAUm _ _ e
 _=_:=by rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u3v,Nat.cast_id]
private theorem xuH (μ k:ℕ):rankKerD (μ-k) 6<= rankKerD μ 8:=
 (u04 6 (Nat.sub_le μ k)).trans (uAHZ μ (by decide))
private theorem fee (d knee k T H:ℕ) (hd:d<=24) (ht:H<= T) (hh:H<=197):
  localSize (mult 24 d knee k) 8 1 T-localSize (mult 24 d knee k-k) 6 1 (T-H) <=
   (wnD d knee k:ℤ)*(T+1)+(rankKerD (24+(knee-1)*d) 6:ℤ)*((197+8+2*(24+(knee-1)*d):ℕ):ℤ):=by
 let μ:=mult 24 d knee k
 let a:=rankKerD (μ-k) 6
 have μmax:μ<=24+(knee-1)*d:=mult_le 24 d knee k hd
 have A:a<= rankKerD (24+(knee-1)*d) 6:=
  u04 6 ((Nat.sub_le μ k).trans μmax)
 have L:=za9 (μ-k) 6
 have LL:localMoment (μ-k) 6+a*H<= rankKerD (24+(knee-1)*d) 6*(197+8+2*(24+(knee-1)*d)):=by
  have h₁:6+2*(μ-k)+H<=197+8+2*(24+(knee-1)*d):=by omega
  have h₂:=Nat.mul_le_mul A h₁
  rw[Nat.mul_add] at h₂
  exact (Nat.add_le_add_right L _).trans h₂
 have e:(wnD d knee k:ℤ)=(rankKerD μ 8:ℤ)-a:=by
  rw[zUD]
  exact Nat.cast_sub (xuH μ k)
 have LC:(localMoment (μ-k) 6:ℤ)+a*H<=
   (rankKerD (24+(knee-1)*d) 6:ℤ)*((197+8+2*(24+(knee-1)*d):ℕ):ℤ):=by exact_mod_cast LL
 have nn:(0:ℤ)<= localMoment μ 8:=Int.natCast_nonneg _
 change localSize μ 8 1 T-localSize (μ-k) 6 1 (T-H)<=_
 unfold localSize
 rw[e,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]
theorem graded {E:Type*} [Fintype E] (n:Fintype.card E=N) (p:Plan) (ok:Valid p)
  (WF H:ℕ) (ht:H<= p.T) (hh:H<=197) (k:E->ℕ)
  (surplus:p.delta+(∑ i,(wnD p.d p.knee (k i):ℚ))/((N:ℚ)*576) <
   ((udw wY p.W 8:ℚ)-udw wY (p.W-WF) 6)/((N:ℚ)*576)):
  (∑ i,(localSize (mult 24 p.d p.knee (k i)) 8 1 p.T -
   localSize (mult 24 p.d p.knee (k i)-k i) 6 1 (p.T-H))) <
   sourceSize wY p.W 8 1 p.T-sourceSize wY (p.W-WF) 6 1 (p.T-H):=by
 have npos:(0:ℚ)<(N:ℚ)*576:=by norm_num[N]
 have paid:=mul_lt_mul_of_pos_right surplus npos
 rw[add_mul,div_mul_cancel₀ _ npos.ne',div_mul_cancel₀ _ npos.ne'] at paid
 have strict:=mul_lt_mul_of_pos_right paid (by positivity:(0:ℚ)< p.T+1)
 have slack:=mul_le_mul_of_nonneg_left
  (show (p.T:ℚ)<= p.T+1 by linarith) (mul_nonneg ok.positive.le npos.le)
 have lc:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset E))=>
  fee p.d p.knee (k i) p.T H ok.dcap ht hh)
 simp only[Finset.sum_add_distrib,<-Finset.sum_mul,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at lc
 have localQ:(∑ i,((localSize (mult 24 p.d p.knee (k i)) 8 1 p.T -
   localSize (mult 24 p.d p.knee (k i)-k i) 6 1 (p.T-H)):ℤ):ℚ) <=
   (∑ i,(wnD p.d p.knee (k i):ℚ))*(p.T+1)+(N:ℚ)*(rankKerD (24+(p.knee-1)*p.d) 6:ℚ)*((197+8+2*(24+(p.knee-1)*p.d):ℕ):ℚ):=by
  have hq:=(Int.cast_le (R:=ℚ)).mpr lc
  push_cast at hq ⊢
  nlinarith only[hq]
 have gc:(gMoment wY p.W 8:ℚ)<=(udw wY p.W 8:ℚ)*(p.W/(wY-1):ℕ):=by
  exact_mod_cast FdP p.W 8
 have cof:(udw wY (p.W-WF) 6:ℚ)*(p.T-H+1)<=
   (udw wY (p.W-WF) 6:ℚ)*(p.T+1):=by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
 have cm:(0:ℚ)<= gMoment wY (p.W-WF) 6:=by positivity
 have lossOK:=ok.cost
 unfold loss at lossOK
 push_cast at lossOK
 have sc:((sourceSize wY p.W 8 1 p.T-sourceSize wY (p.W-WF) 6 1 (p.T-H):ℤ):ℚ) =
   (udw wY p.W 8:ℚ)*(p.T+1)-gMoment wY p.W 8-
   ((udw wY (p.W-WF) 6:ℚ)*((p.T:ℚ)-H+1)-gMoment wY (p.W-WF) 6):=by
  unfold sourceSize
  push_cast [Nat.cast_sub ht]
  ring
 apply (Int.cast_lt (R:=ℚ)).mp
 rw[sc]
 push_cast at localQ ⊢
 nlinarith only[strict,slack,lossOK,localQ,gc,cof,cm]
theorem qk4 {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (p:Plan) (ok:Valid p) (r:I->ℕ) (S:Finset I) (g:ℚ)
  (lo:p.lo<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<= p.hi) (gl:(p.dg:ℚ)<= g) (gu:g<= top p.d2 p.dg p.d1 ((f.WF:ℚ)/wY))
  (geom:Profile p.d2 p.dg p.d1 p.ds p.mode f.k r S ((f.WF:ℚ)/wY) g):
  ∃ R:BiPoly (Polynomial K),R≠0/\R.natDegree<= degree p/\
   (∀ j a,((R.coeff j).coeff a).natDegree<= height p)/\
   ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree<= wY->A<= Az.card->
    (∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)->
    evalContact (ubu f.F z) P=0->triEval (f.F.coeff 1) z P≠0->triEval R z P=0:=by
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have pos:(0:ℚ)< wY:=by decide
 have wf:f.WF<= p.WFhi:=by
  exact_mod_cast ((div_le_iff₀ pos).mp hi).trans ok.upper
 have ww:=wf.trans ok.space
 have span:=spatial n p ok.knee ok.shape ok.points ok.corners ok.span ok.scale f.k r S _ g lo hi gl gu geom
 have hQ:=uwN.uAQA p.W 2 24 8 f.WF (by decide) ww
  (show (f.WF:ℚ)/wY*wY<= f.WF by rw[div_mul_cancel₀ _ pos.ne'])
 have hs:p.delta+(∑ i,(wnD p.d p.knee (f.k i):ℚ))/((N:ℚ)*576) <
   ((udw wY p.W 8:ℚ)-udw wY (p.W-f.WF) 6)/((N:ℚ)*576):=by
  change _<=((udw wY p.W 8:ℚ)-udw wY (p.W-f.WF) 6)/((N:ℚ)*24*24) at hQ
  rw[show (N:ℚ)*24*24=(N:ℚ)*576 by ring] at hQ
  exact span.trans_le hQ
 have ht:mixed 1 f.F<= p.T:=seed.trans ((Nat.le_add_left _ _).trans ok.globalCap)
 have cg:p.W/(wY-1)<= p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.globalCap)).trans (Nat.le_succ _)
 have cl:8+2*(24+(p.knee-1)*p.d)<= p.T-mixed 1 f.F+1:=
  (Nat.le_sub_of_add_le ((Nat.add_le_add_left seed _).trans ok.localCap)).trans (Nat.le_succ _)
 exact ukM.uBEr f 24 8 p.d p.knee p.W p.T p.WFhi ok.dcap (by decide)
  wf ok.space seed ht cg cl (graded n p ok f.WF _ ht seed f.k hs) ok.load
def Priced (p:Plan):Prop:=
 max (height p:ℚ) (urM.uhQ 1 (degree p) (height p))<=0x4563918244f40000/\
 degree p<=99950/\height p<2^192
namespace u6C
def fold (f:ℕ->ℕ):ℕ->ℕ
  | 0 =>0
  | n+1 =>fold f n + f n
theorem fold_eq (f:ℕ->ℕ) (n:ℕ):fold f n = ∑ i∈Finset.range n,f i:=by
  induction n with
  | zero =>simp [fold]
  | succ n ih =>rw [fold,ih,Finset.sum_range_succ]
noncomputable def exactAt (w W u:ℕ):ℕ:=
  if u <= W then
    let t:=W-u
    let b:=t/(2*w)
    (b+1)*(t/2+1)-w*b*(b+1)/2
  else 0
def exactCount (w W s:ℕ):ℕ:=
  fold (fun k =>exactAt w W (k*(w-1)) +
    if k < s then exactAt w W (k*(w-1)+w) else 0) (s+1)
theorem uAEt (w W s:ℕ):exactCount w W s = udw w W s:=by
  unfold exactCount udw
  rw [fold_eq]
  apply Finset.sum_congr rfl
  intro k hk
  have h:k <= s:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.sum_range_succ,Finset.sum_range_one,Nat.add_zero k,if_pos h,
      zero_mul,add_zero,one_mul]
  rfl
def u2i (q B H:ℕ):ℕ:=
 ((2*B-1)*H+q*1048576*B)*428245+
  1048577*(q*B+H*(1+2097149*(2*B-1)+2*(B-2097151)))
theorem uAkb (q B H L:ℕ) (hB:0 < B) (h:u2i q B H <= L*428245):
 urM.uhQ q B H <= (L:ℚ):=by
 have hh:(u2i q B H:ℚ) <= ((L*428245:ℕ):ℚ):=by exact_mod_cast h
 have hpos:1 <= 2*B:=by omega
 unfold u2i at hh
 push_cast [Nat.cast_sub hpos] at hh
 change (2*(B:ℚ)-1)*(H:ℚ) + (((1048577:ℕ):ℚ)/((428245:ℕ):ℚ)) *
     ((q:ℚ)*(B:ℚ)+(H:ℚ)*(1+(2*((1048575:ℕ):ℚ)-1)*(2*(B:ℚ)-1)+
       2*((B-2097151:ℕ):ℚ))) + (q:ℚ)*((1048576:ℕ):ℚ)*(B:ℚ) <= (L:ℚ)
 simp only [Nat.cast_ofNat]
 linarith only [hh]
end u6C
private def uAnH (z:ℚ):ℚ:=
  let d:ℤ:=z.den
  (udo.uAP9 wY (8-2) z.num d:ℚ) /
    ((8*(wY:ℤ)*d*d:ℤ):ℚ)
private theorem uD0L (z:ℚ):
    uAnH z = uqX wY z (8-2):=by
  have hd:0 < (z.den:ℤ):=by exact_mod_cast z.den_pos
  unfold uAnH
  dsimp only
  rw [udo.uBP4 wY (8-2) (by decide) z.num _ hd]
  rw [Int.cast_natCast,Rat.num_div_den]
private def zUK (p:Plan) (c:ℚ):ℚ:=
  ((u6C.exactCount wY p.W 8:ℚ)-uAnH ((p.W:ℚ)-c*(wY:ℚ))) /
    ((N:ℚ)*(24:ℚ)*(24:ℚ))
private theorem uDBF (p:Plan) (c:ℚ):zUK p c = quotient p c:=by
  simp only [zUK,uD0L,u6C.uAEt,quotient,
    uwN.vquotLbQ,Nat.cast_ofNat]
private def xbB (p:Plan):ℕ:=
  u6C.exactCount wY p.W 8*(p.W/(wY-1)) +
  N*uun (24+(p.knee-1)*p.d) 6*(197+8+2*(24+(p.knee-1)*p.d))
private theorem uCVv (p:Plan):xbB p = loss p:=by
  rw [xbB,loss,u6C.uAEt,u8M]
def uBPD (p:Plan):Bool:=
  decide (p.lo < p.hi/\p.d <= 24/\(2 <= p.knee/\p.knee <= 24)/\
    ((0<p.dg/\p.dg<=12/\2*(p.dg/2)=p.dg)/\(0<p.ds/\p.ds<=14)/\p.mode≠3/\
      p.dg<=p.d2/\p.dg<=p.d1)/\
    0 < p.scale/\0 < p.delta/\p.hi*wY <= p.WFhi/\p.WFhi <= p.W/\
    p.W/(wY-1)+197 <= p.T/\8+2*(24+(p.knee-1)*p.d)+197 <= p.T/\
    (xbB p:ℚ) <= p.delta*N*576*p.T/\
    p.W+p.d*(p.WFhi-(wY-1)) < (2*24+(2*p.knee-3)*p.d)*A/\
    (wkR p p.lo (p.dg:ℚ) < zUK p p.lo/\
     wkR p p.lo (top p.d2 p.dg p.d1 p.lo) < zUK p p.lo/\
     wkR p p.hi (p.dg:ℚ) < zUK p p.hi/\
     wkR p p.hi (top p.d2 p.dg p.d1 p.hi) < zUK p p.hi)/\
    0 < degree p/\height p <= 0x4563918244f40000/\
    u6C.u2i 1 (degree p) (height p) <= 0x4563918244f40000*428245/\
    degree p <= 99950/\height p < 2^192)
theorem ub9 (p:Plan) (h:uBPD p = true)
    (pts:wwH p = true):Valid p/\Priced p:=by
  unfold uBPD at h
  obtain ⟨l,d,k,s,sc,pos,up,sp,gc,lc,cost,load,corn,dpos,heightLe,price,deg,ht⟩:=
    of_decide_eq_true h
  rw [uCVv] at cost
  simp only [uDBF] at corn
  refine ⟨⟨l,d,k,s,sc,pos,up,sp,gc,lc,cost,load,pts,corn⟩,?_,deg,ht⟩
  have v:=u6C.uAkb 1 (degree p) (height p) 0x4563918244f40000 dpos price
  have q:=max_le (Nat.cast_le.mpr heightLe:(height p:ℚ) <= ((0x4563918244f40000:ℕ):ℚ)) v
  simpa only [Nat.cast_ofNat] using q
def Covers (d2 dg d1 ds mode:ℕ) (l u:ℚ):Prop:=
 ∀ c:ℚ,l<= c->c<= u->∃ p:Plan,Valid p/\Priced p/\
  p.d2=d2/\p.dg=dg/\p.d1=d1/\p.ds=ds/\p.mode=mode/\p.lo<= c/\c<= p.hi
theorem wce (p:Plan) (ok:Valid p) (price:Priced p):
  Covers p.d2 p.dg p.d1 p.ds p.mode p.lo p.hi:=
 fun _ lo hi=>⟨p,ok,price,rfl,rfl,rfl,rfl,rfl,lo,hi⟩
theorem join {d2 dg d1 ds mode:ℕ} {l p u:ℚ}
  (left:Covers d2 dg d1 ds mode l p) (right:Covers d2 dg d1 ds mode p u):
  Covers d2 dg d1 ds mode l u:=by
 intro c low high
 rcases le_total c p with mid | mid
 ·exact left c low mid
 ·exact right c mid high
theorem uCRy {d2 dg d1 ds mode:ℕ} {l u:ℚ} (cover:Covers d2 dg d1 ds mode l u)
  {u₀ u₁:I->K} (f:Model u₀ u₁) (seed:mixed 1 f.F<=197)
  (r:I->ℕ) (fits:Finset I) (g:ℚ)
  (lo:l<=(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY<= u)
  (gl:(dg:ℚ)<= g) (gu:g<= top d2 dg d1 ((f.WF:ℚ)/wY))
  (geom:Profile d2 dg d1 ds mode f.k r fits ((f.WF:ℚ)/wY) g)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<= wY) (many: ∀ z∈S,A<=(Az z).card)
  (matchP: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (nonzero: ∀ z∈S,triEval (f.F.coeff 1) z (P z)≠0) (bad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x4563918244f40000:=by
 obtain ⟨p,ok,price,rfl,rfl,rfl,rfl,rfl,low,high⟩:=cover _ lo hi
 obtain ⟨R,ne,rb,cap,zero⟩:=qk4 f seed p ok r fits g low high gl gu geom
 apply le_trans _ price.1
 exact urM.un4 u₀ u₁ 1 le_rfl R _ _ ne rb cap S P Az deg
  (fun z hz=>zero z _ _ (deg z hz) (many z hz) (matchP z hz) (onF z hz) (nonzero z hz))
  many (fun z hz i hi=>by simpa only [pow_one] using matchP z hz i hi) bad
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
end ProximityPrize.SubmissionBinaryLower.uje
end
