import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ukI
open Polynomial ubi ubw umb ucq
open ubl
open ukM (A)
open u1Q (enabled upper C6F u5v GA1 GA2 GA0)
open usf
open udo
open uke
open u1P
open ubx (Tg ufs)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
private def PL (_ _ _:ℕ):Bool:=true
def BF0 (d m s:ℕ) (c:ℚ):ℚ:=
 if PL d m s then
  let W:=2*A*m-1
  ((udw wY W s:ℚ)-C6F wY W (s-d) ((W:ℚ)-c*wY))/((N:ℚ)*m*m)
 else uwN.BF0 (2*A*m-1) d m s c
def CRM (d m s:ℕ) (AbZ AEx:ℤ):ℤ:=
 if PL d m s then
  let W:=2*A*m-1
  (uz0.DZW wY W s:ℤ)*(8*(wY:ℤ)*AEx*AEx)-
   max (8*(wY:ℤ)*AEx*AEx) (uz0.WW wY W (s-d) ((W:ℤ)*AEx-AbZ*wY) AEx)
 else
  let W:=2*A*m-1
  (uz0.DZW wY W s:ℤ)*(8*(wY:ℤ)*AEx*AEx)-
   udo.HCA wY (s-d) ((W:ℤ)*AEx-AbZ*wY) AEx
theorem u9G (d m s:ℕ) (hm:0<m) {lo hi c:ℚ}
  (hlo:lo<=c) (hhi:c<=hi) (hlt:lo<hi):
  let t:=(c-lo)/(hi-lo)
  (1-t)*BF0 d m s lo+t*BF0 d m s hi<=BF0 d m s c:=by
 intro t
 unfold BF0
 split_ifs
 .let W:=2*A*m-1
  let D:ℚ:=(N:ℚ)*m*m
  have Gzr:(0:ℚ)<N:=by decide
  have Bk7:(0:ℚ)<m:=by exact_mod_cast hm
  have EMn:0<D:=by dsimp[D];positivity
  have BSg:0<hi-lo:=sub_pos.mpr hlt
  have ht0:0<=t:=div_nonneg (sub_nonneg.mpr hlo) BSg.le
  have ht1:t<=1:=(div_le_one BSg).mpr (sub_le_sub_right hhi lo)
  have hx:c=(1-t)*lo+t*hi:=by dsimp[t];field_simp[BSg.ne'];ring
  have hW:((W:ℚ)-c*wY)=(1-t)*((W:ℚ)-lo*wY)+t*((W:ℚ)-hi*wY):=by
   rw[hx]
   ring
  have Heg:=GA1 wY W (s-d) ((W:ℚ)-lo*wY) ((W:ℚ)-hi*wY) t ht0 ht1
  rw[<-hW] at Heg
  change (1-t)*(((udw wY W s:ℚ)-C6F wY W (s-d) ((W:ℚ)-lo*wY))/D)+
   t*(((udw wY W s:ℚ)-C6F wY W (s-d) ((W:ℚ)-hi*wY))/D)<=_
  rw[show ∀ v l r:ℚ,(1-t)*((v-l)/D)+t*((v-r)/D)=(v-((1-t)*l+t*r))/D from
   fun _ _ _=>by ring]
  exact div_le_div_of_nonneg_right (sub_le_sub_left Heg _) EMn.le
 .exact uwN.u9G _ d m s hm hlo hhi hlt
theorem HCl (d m s WF:ℕ) (hm:0<m) (hW:WF<=2*A*m-1)
  {c:ℚ} (hc:c*wY<=WF):
  BF0 d m s c<=
   ((udw wY (2*A*m-1) s-udw wY (2*A*m-1-WF) (s-d):ℕ):ℚ)/
    ((N:ℚ)*m*m):=by
 unfold BF0
 split_ifs
 .let W:=2*A*m-1
  have sub_le:((W-WF:ℕ):ℚ)<=(W:ℚ)-c*wY:=by rw[Nat.cast_sub hW];linarith only[hc]
  have hup:=GA2 wY W (W-WF) (s-d) ((W:ℚ)-c*wY) (by decide) (Nat.sub_le _ _) sub_le
  have Sz:(udw wY W s:ℚ)-(udw wY (W-WF) (s-d):ℚ)<=
    ((udw wY W s-udw wY (W-WF) (s-d):ℕ):ℚ):=by
   by_cases h:udw wY (W-WF) (s-d)<=udw wY W s
   .rw[Nat.cast_sub h]
   .rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)
  exact div_le_div_of_nonneg_right ((sub_le_sub_left (hup.trans (le_max_right (1:ℚ) _)) _).trans Sz) (by positivity)
 .have h:=uwN.HCl _ d m s WF hm hW hc
  exact h.trans (div_le_div_of_nonneg_right (by
   by_cases h:udw wY (2*A*m-1-WF) (s-d)<=udw wY (2*A*m-1) s
   .rw[Nat.cast_sub h]
   .rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)) (by positivity))
theorem Jsa (d m s:ℕ) (hm:0<m) (AbZ AEx:ℤ) (D7E:0<AEx):
  (CRM d m s AbZ AEx:ℚ)/(udo.EXO m AEx:ℚ)=
   BF0 d m s ((AbZ:ℚ)/AEx):=by
 unfold CRM BF0
 simp only [uz0.G2O,uz0.Oo4 wY _ _ _ _ (by decide) D7E]
 split_ifs
 .unfold udo.EXO
  let W:=2*A*m-1
  have den:(0:ℚ)<AEx:=by exact_mod_cast D7E
  have wm:(0:ℚ)<wY:=by decide
  have nm:(0:ℚ)<N:=by decide
  have mm:(0:ℚ)<m:=by exact_mod_cast hm
  have hz:(W:ℚ)-(AbZ:ℚ)/AEx*wY=
    ((((W:ℤ)*AEx-AbZ*wY:ℤ):ℚ))/AEx:=by
   push_cast
   field_simp[den.ne']
  change _=((udw wY W s:ℚ)-C6F wY W (s-d) ((W:ℚ)-(AbZ:ℚ)/AEx*wY))/_
  rw[hz,<-GA0 wY W (s-d) _ AEx (by decide) D7E]
  unfold u5v
  push_cast
  field_simp[den.ne',wm.ne',nm.ne',mm.ne']
  ring
 .unfold udo.EXO uwN.BF0
  let W:=2*A*m-1
  have den:(0:ℚ)<AEx:=by exact_mod_cast D7E
  have wm:(0:ℚ)<wY:=by decide
  have nm:(0:ℚ)<N:=by decide
  have mm:(0:ℚ)<m:=by exact_mod_cast hm
  have hz:(W:ℚ)-(AbZ:ℚ)/AEx*wY=
    ((((W:ℤ)*AEx-AbZ*wY:ℤ):ℚ))/AEx:=by
   push_cast
   field_simp[den.ne']
  change _=((udw wY W s:ℚ)-uqX wY ((W:ℚ)-(AbZ:ℚ)/AEx*wY) (s-d))/_
  rw[hz,<-udo.M6I wY (s-d) (by decide) _ _ D7E]
  push_cast
  field_simp[den.ne',wm.ne',nm.ne',mm.ne']
  ring
theorem M6K (d m s Mg:ℕ) (hm:0<m)
  {c:ℚ} (hc:c*(wY:ℚ)<=(Mg:ℚ)):
  BF0 d m s c<=
   ((udw wY (2*A*m-1) s-udw wY (2*A*m-1-Mg) (s-d):ℕ):ℚ)/
    ((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
 by_cases hW:Mg<=2*A*m-1
 .exact HCl d m s Mg hm hW hc
 .have FKW:2*A*m-1-Mg=0:=by omega
  rw[FKW,u9F wY (s-d) (by norm_num[wY])]
  have F1l:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
   have hN:(0:ℚ)<(N:ℚ):=by norm_num[N]
   have hmQ:(0:ℚ)<(m:ℚ):=by exact_mod_cast hm
   positivity
  have U6:(1:ℚ)<=uqX wY (((2*A*m-1:ℕ):ℚ)-c*(wY:ℚ)) (s-d):=
   SUB wY _ (s-d) (by norm_num[wY])
  have HaJ:1<=udw wY (2*A*m-1) s:=by
   have:=E1w wY s (by norm_num[wY]) (Nat.zero_le (2*A*m-1))
   rwa [u9F wY s (by norm_num[wY])] at this
  unfold BF0
  split_ifs
  .apply div_le_div_of_nonneg_right _ F1l.le
   rw[Nat.cast_sub HaJ,Nat.cast_one]
   unfold u1Q.C6F
   linarith only[le_max_left (1:ℚ)
    (u1Q.upper wY (2*A*m-1) (s-d) (((2*A*m-1:ℕ):ℚ)-c*wY))]
  .unfold uwN.BF0
   apply div_le_div_of_nonneg_right _ F1l.le
   rw[Nat.cast_sub HaJ,Nat.cast_one]
   linarith only[U6]
def HRZ (m:ℕ):ℕ:=2*A*m-1
def GRi (d m s AIs AGM:ℕ):ℕ:=
 (d*HRZ m+s*(CRE (AIs*wY) AGM-d*(wY-1)))/wY
def u8m (d:ℕ):ℕ:=if d=1 then 468 else 195
def JsY (w W s:ℕ):ℕ:=uz0.DZW w W s
theorem Sd3 (w W s:ℕ):JsY w W s=udw w W s:=
 uz0.G2O w W s
def IAk (r u v m a b:ℕ):ℕ:=
 CRE ((r*u*N+v)*b) (N*m*m*a)+1
theorem Rjs (r u v m a b:ℕ) (hm:0<m) (ha:0<a) (hb:0<b):
 ((r:ℚ)*u+(v:ℚ)/N)/((m:ℚ)*m*((a:ℚ)/b))+1<=(IAk r u v m a b:ℚ):=by
 have hN:0<N:=by decide
 have dn:0<N*m*m*a:=by positivity
 have divBound (x y:ℕ) (hy:0<y):x<=CRE x y*y:=by
  unfold CRE
  have high:=Nat.mod_lt (x+y-1) hy
  have total:=Nat.mod_add_div (x+y-1) y
  rw [Nat.mul_comm ((x+y-1)/y)]
  omega
 have h:=divBound ((r*u*N+v)*b) _ dn
 let c:=CRE ((r*u*N+v)*b) (N*m*m*a)
 have cast:((r:ℚ)*u*N+v)*b<=(c:ℚ)*((N:ℚ)*m*m*a):=by
  exact_mod_cast h
 unfold IAk
 rw [Nat.cast_add,Nat.cast_one]
 refine add_le_add ?_ le_rfl
 change ((r:ℚ)*u+(v:ℚ)/N)/((m:ℚ)*m*((a:ℚ)/b))<=(c:ℚ)
 have hNQ:(0:ℚ)<N:=by exact_mod_cast hN
 have hmQ:(0:ℚ)<m:=by exact_mod_cast hm
 have Ve:(0:ℚ)<a:=by exact_mod_cast ha
 have hbQ:(0:ℚ)<b:=by exact_mod_cast hb
 field_simp
 linarith only [cast]
theorem Rkr (r u q x v m a b:ℕ) (hm:0<m) (ha:0<a) (hb:0<b):
 ((r:ℚ)*u+(q:ℚ)*x*v/N)/((m:ℚ)*m*((a:ℚ)/b))+1<=(IAk r u (q*x*v) m a b:ℚ):=by
 have h:=Rjs r u (q*x*v) m a b hm ha hb
 simpa only [Nat.cast_mul] using h
def Fj8 (d m s AIs AGM Agy AYm q:ℕ):ℕ:=
 let W:=HRZ m
 let V:=JsY wY W s -JsY wY (W-CRE (AIs*wY) AGM) (s-d)
 max ((u8m d)+q*(W/wY))
  (IAk (uun m (s-d)) (u8m d) (q*(W/wY)*V) m Agy AYm)
def EV6 (d:ℕ):ℕ:=
 if d=1 then 1199999999999979000 else 8999990000000000000
def u2i (q B H:ℕ):ℕ:=
 ((2*B-1)*H+q*1048576*B)*428085+
  1048577*(q*B+H*(1+2097149*(2*B-1)+2*(B-2097151)))
theorem Jqu (q B H L:ℕ) (hB:0<B) (h:u2i q B H<=L*428085):
 urM.uhQ q B H<=(L:ℚ):=by
 have hh:(u2i q B H:ℚ)<=((L*428085:ℕ):ℚ):=by exact_mod_cast h
 have AGG:1<=2*B:=by omega
 unfold u2i at hh
 push_cast [Nat.cast_sub AGG] at hh
 change (2*(B:ℚ)-1)*(H:ℚ)+(((1048577:ℕ):ℚ)/((428085:ℕ):ℚ))*
     ((q:ℚ)*(B:ℚ)+(H:ℚ)*(1+(2*((1048575:ℕ):ℚ)-1)*(2*(B:ℚ)-1)+
       2*((B-2097151:ℕ):ℚ)))+(q:ℚ)*((1048576:ℕ):ℚ)*(B:ℚ)<=(L:ℚ)
 simp only [Nat.cast_ofNat]
 linarith only [hh]
def Cwu (d m s AIs AGM Agy AYm q:ℕ):Bool:=
 let H:=d*Fj8 d m s AIs AGM Agy AYm q+s*(u8m d)
 let B:=GRi d m s AIs AGM
 decide (0<B/\ H<=EV6 d/\ u2i q B H<=EV6 d*428085/\ B<=1_500_000_000_000)
theorem Mvi {d m s AIs AGM Agy AYm q:ℕ}
 (hc:Cwu d m s AIs AGM Agy AYm q=true):
 let H:=d*Fj8 d m s AIs AGM Agy AYm q+s*(u8m d)
 let B:=GRi d m s AIs AGM
 max (H:ℚ) (urM.uhQ q B H)<=(EV6 d:ℚ)/\B<=1_500_000_000_000:=by
 unfold Cwu at hc
 obtain ⟨pos,ht,hp,deg⟩:=of_decide_eq_true hc
 exact ⟨max_le (Nat.cast_le.mpr ht) (Jqu _ _ _ _ pos hp),deg⟩
def IAv (c:DEz) (AbZ AEx:ℕ):Bool:=
 let dp:ℕ:=max c.ApO (c.d1+1)
 let Lg:Bool:=decide (2<=c.d1)
 let ALb:ℤ:=if c.m==0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 let cZ:ℤ:=(AbZ:ℤ)
 let dZ:ℤ:=(AEx:ℤ)
 let Lq:ℤ:=
  -(c.ua:ℤ)*(A:ℤ)*dZ+
  (c.vf1:ℤ)*((cZ-dZ)*(wY:ℤ)+dZ)+
  (c.Bge:ℤ)*((cZ-(1+(c.d1:ℤ))*dZ)*(wY:ℤ)+dZ)+
  if Lg then
   (c.BRQ:ℤ)*(((c.d1:ℤ)*cZ+(dp:ℤ)*(cZ-(1+(c.d1:ℤ))*dZ))*(wY:ℤ)+(dp:ℤ)*dZ)
  else 0
 if c.m==0 then
  c.Arw*(N:ℤ)*dZ+Lq<0
 else
  let vN:ℤ:=CRM 1 c.m c.s cZ dZ
  let scale:ℤ:=8*(wY:ℤ)*dZ
  let MM:ℤ:=
   (c.Arw*(N:ℤ)*dZ+Lq*ALb)*scale-(c.vx:ℤ)*vN
  let D:ℤ:=(N:ℤ)*ALb*scale*dZ
  MM*(c.AYm:ℤ)< -((c.vx:ℤ)*(c.Agy:ℤ)*D)
noncomputable def u1l (c:DEz):Bool:=
 if c.ANo==0 || c.AGM==0 then false
 else if !decide ((c.AP8:ℤ)*(c.AGM:ℤ)<(c.AIs:ℤ)*(c.ANo:ℤ)) then false
 else if c.m==0 && c.vx !=0 then false
 else if c.m !=0 && (c.s<1 || c.vx==0 || c.Agy==0 || c.AYm==0) then false
 else
  let dp:ℕ:=max c.ApO (c.d1+1)
  let K0:ℕ:=dp+3
  let Lg:Bool:=decide (2<=c.d1)
  let ALb:ℤ:=if c.m==0 then 1 else (c.m:ℤ)*(c.m:ℤ)
  let MZ:ℤ:=ujd 1 c.m c.s K0-ujd 1 c.m c.s (K0-1)
  let Po:Bool:=
   (c.vx:ℤ)*MZ<=
    (2*(c.Bge:ℤ)+if Lg then 2*((c.d1:ℤ)+(dp:ℤ))*(c.BRQ:ℤ) else 0)*ALb
  let N9:Bool:=
   GXo (K0+1) fun k=>
    let rkN:ℤ:=ujd 1 c.m c.s k
    let h1:ℤ:=max 0 ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k-1:ℕ):ℤ))
    let Pn:ℤ:=if Lg then (c.BRQ:ℤ)*(upu c.d1 c.ApO k:ℤ) else 0
    let lhs:ℤ:=
     (c.vx:ℤ)*rkN+(h1-(c.Bge:ℤ)*((2*k-1-c.d1:ℕ):ℤ)-Pn)*ALb
    lhs<=c.Arw
  let N6:Bool:=
   IAv c c.AP8 c.ANo && IAv c c.AIs c.AGM
  let N5:Bool:=
   if c.m==0 then true
   else
    Cwu 1 c.m c.s c.AIs c.AGM c.Agy c.AYm 1 &&
    (!c.IiO || Cwu 1 c.m c.s c.AIs c.AGM c.Agy c.AYm 2)
  Po && N9 && N6 && N5
def IAw (c:BQm) (AbZ AEx:ℕ):Bool:=
 let Lg:Bool:=decide (1<=c.d1/\2<=c.d2)
 let ALb:ℤ:=if c.m==0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 let cZ:ℤ:=(AbZ:ℤ)
 let dZ:ℤ:=(AEx:ℤ)
 let P7:ℤ:=(c.d1:ℤ)
 let P8:ℤ:=(c.d2:ℤ)
 let Lq:ℤ:=
  -(c.ua:ℤ)*(A:ℤ)*dZ+
  (c.vf1:ℤ)*((cZ-dZ)*(wY:ℤ)+dZ)+
  (c.vf2:ℤ)*((cZ-2*dZ)*(wY:ℤ)+2*dZ)+
  (c.Bge:ℤ)*((cZ-(1+P7)*dZ)*(wY:ℤ)+dZ)+
  (c.C2m:ℤ)*((cZ-(2+P8)*dZ)*(wY:ℤ)+2*dZ)+
  if Lg then
   (c.BRQ:ℤ)*((P8*(cZ-dZ)+P7*(cZ-2*dZ)-P7*P8*dZ)*(wY:ℤ)+(P8+2*P7)*dZ)
  else 0
 if c.m==0 then
  c.Arw*(N:ℤ)*dZ+Lq<0
 else
  let vN:ℤ:=CRM 2 c.m c.s cZ dZ
  let scale:ℤ:=8*(wY:ℤ)*dZ
  let MM:ℤ:=(c.Arw*(N:ℤ)*dZ+Lq*ALb)*scale-(c.vx:ℤ)*vN
  let D:ℤ:=(N:ℤ)*ALb*scale*dZ
  MM*(c.AYm:ℤ)< -((c.vx:ℤ)*(c.Agy:ℤ)*D)
noncomputable def G1D (c:BQm):Bool:=
 if c.ANo==0 || c.AGM==0 then false
 else if !decide ((c.AP8:ℤ)*(c.AGM:ℤ)<(c.AIs:ℤ)*(c.ANo:ℤ)) then false
 else if c.m==0 && c.vx !=0 then false
 else if c.m !=0 && (c.s<2 || c.vx==0 || c.Agy==0 || c.AYm==0) then false
 else
  let K0:ℕ:=max c.d1 c.d2+3
  let Lg:Bool:=decide (1<=c.d1/\2<=c.d2)
  let ALb:ℤ:=if c.m==0 then 1 else (c.m:ℤ)*(c.m:ℤ)
  let MZ:ℤ:=ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)
  let Po:Bool:=
   (c.vx:ℤ)*MZ<=
    (2*(c.Bge:ℤ)+2*(c.C2m:ℤ)+
     if Lg then 2*((c.d1:ℤ)+(c.d2:ℤ))*(c.BRQ:ℤ) else 0)*ALb
  let N9:Bool:=
   GXo (K0+1) fun k=>
    let rkN:ℤ:=ujd 2 c.m c.s k
    let h1:ℤ:=max 0 ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*k-2:ℕ):ℤ))
    let Pn:ℤ:=if Lg then (c.BRQ:ℤ)*(ug0 c.d1 (2*k-1) c.d2 (2*k-2):ℤ) else 0
    let lhs:ℤ:=
     (c.vx:ℤ)*rkN+
      (h1-(c.Bge:ℤ)*((2*k-1-c.d1:ℕ):ℤ) -
       (c.C2m:ℤ)*((2*k-2-c.d2:ℕ):ℤ)-Pn)*ALb
    lhs<=c.Arw
  let N6:Bool:=
   IAw c c.AP8 c.ANo && IAw c c.AIs c.AGM
  let N5:Bool:=
   if c.m==0 then true
   else Cwu 2 c.m c.s c.AIs c.AGM c.Agy c.AYm 1
  Po && N9 && N6 && N5
def F9Q (c:AX2) (AbZ AEx DoW CRs:ℕ):Bool:=
 let dh2:ℤ:=(c.d2-c.dg:ℕ)
 let dh1:ℤ:=(c.d1-c.dg:ℕ)
 let K5:Bool:=decide (1<=c.d1-c.dg/\2<=c.d2-c.dg)
 let K8:Bool:=(c.mode==2)
 let ABL:ℤ:=if c.mode==3 then ((c.AGg-1:ℕ):ℤ) else (c.AGg:ℤ)
 let ALb:ℤ:=if c.m==0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 let cZ:ℤ:=(AbZ:ℤ)*(CRs:ℤ)
 let cgZ:ℤ:=(DoW:ℤ)*(AEx:ℤ)
 let uZ:ℤ:=(AEx:ℤ)*(CRs:ℤ)
 let Lq:ℤ:=
  -(c.ua:ℤ)*(A:ℤ)*uZ+
  (c.vg:ℤ)*(cgZ*(wY:ℤ))+
  (c.vh1:ℤ)*((cZ-uZ-cgZ)*(wY:ℤ)+uZ)+
  (c.vh2:ℤ)*((cZ-2*uZ-cgZ)*(wY:ℤ)+2*uZ)+
  (c.BGe:ℤ)*((cgZ-(c.dg:ℤ)*uZ)*(wY:ℤ))+
  (c.BF8:ℤ)*((cZ-(1+dh1)*uZ-cgZ)*(wY:ℤ)+uZ)+
  (c.BHF:ℤ)*((cZ-(2+dh2)*uZ-cgZ)*(wY:ℤ)+2*uZ)+
  (if K5 then
   (c.vrh:ℤ)*((dh2*(cZ-uZ-cgZ)+dh1*(cZ-2*uZ-cgZ)-dh1*dh2*uZ)*(wY:ℤ)+
    (dh2+2*dh1)*uZ) else 0)+
  (if c.APQ then
   (c.AuP:ℤ)*(((c.dg:ℤ)*(cZ-ABL*uZ)+ABL*cgZ)*(wY:ℤ)) else 0)+
  (if K8 then
   (c.BGd:ℤ)*((cZ-4*uZ-cgZ)*(wY:ℤ)+uZ) else 0)
 if c.m==0 then
  c.Arw*(N:ℤ)*uZ+Lq<0
 else
  let vN:ℤ:=CRM 2 c.m c.s (AbZ:ℤ) (AEx:ℤ)
  let scale:ℤ:=8*(wY:ℤ)*(AEx:ℤ)
  let MM:ℤ:=(c.Arw*(N:ℤ)*uZ+Lq*ALb)*scale-(c.vx:ℤ)*vN*(CRs:ℤ)
  let D:ℤ:=(N:ℤ)*ALb*scale*uZ
  MM*(c.AYm:ℤ)< -((c.vx:ℤ)*(c.Agy:ℤ)*D)
private lemma LR {a b:ℕ} (h:Nat.ble a b=false):b<a:=by
  by_contra hle;exact Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr (by omega)))
private lemma NL {a b:ℕ} (h:Nat.blt a b=false):b<=a:=by
  by_contra hlt;exact Bool.false_ne_true (h.symm.trans (Nat.blt_eq.mpr (by omega)))
private lemma K7 {a b:ℕ} (h:a ≠ b):Nat.beq a b=false:=
  beq_eq_false_iff_ne.mpr h
private def K6 (a b:ℕ):ℕ:=@Bool.casesOn (fun _=>ℕ) (Nat.ble a b) b a
private def K4 (a b:ℕ):ℕ:=@Bool.casesOn (fun _=>ℕ) (Nat.ble a b) a b
private lemma N2 (a b:ℕ):K6 a b=min a b:=by
  unfold K6
  cases h:Nat.ble a b
  . have:=LR h;dsimp only;omega
  . have:=Nat.ble_eq.mp h;dsimp only;omega
private lemma N1 (a b:ℕ):K4 a b=max a b:=by
  unfold K4
  cases h:Nat.ble a b
  . have:=LR h;dsimp only;omega
  . have:=Nat.ble_eq.mp h;dsimp only;omega
private def Nz (n:ℕ):ℕ:=
  Nat.div (Nat.mul (Nat.mul n (Nat.add n 1)) (Nat.add n 2)) 6
private def Lx (m s:ℕ):ℕ:=
  let n0:=K6 (Nat.add s 1) m
  let n1:=K6 s m
  let n2:=K6 (Nat.sub s 1) m
  let stM:=Nz m
  let a0:=Nat.sub stM (Nz (Nat.sub m n0))
  let a1:=Nat.sub stM (Nz (Nat.sub m n1))
  let sm:=Nat.sub s 1
  let SE:=Nat.sub n2 1
  let sp:=Nat.sub
    (Nat.add (Nat.mul (Nat.mul sm m) n2)
             (Nat.div (Nat.mul (Nat.mul n2 SE) (Nat.sub (Nat.add n2 n2) 1)) 6))
    (Nat.mul (Nat.add sm m) (Nat.div (Nat.mul n2 SE) 2))
  Nat.add (Nat.add a0 a1) sp
private lemma Rf (m s:ℕ):Lx m s=uun m s:=by
  unfold Lx uun Nz CMM GW2
  simp only [N2]
  have h2:min (s -1) m+min (s -1) m=2*min (s -1) m:=by omega
  change (m*(m+1)*(m+2)/6 -(m -min (s+1) m)*(m -min (s+1) m+1)*(m -min (s+1) m+2)/6)+
         (m*(m+1)*(m+2)/6 -(m -min s m)*(m -min s m+1)*(m -min s m+2)/6)+
         ((s -1)*m*min (s -1) m+min (s -1) m*(min (s -1) m -1)*(min (s -1) m+min (s -1) m -1)/6 -
          (s -1+m)*(min (s -1) m*(min (s -1) m -1)/2))=_
  rw [h2]
private def P5 (df mf dg mg:ℕ):ℕ:=
  @Bool.casesOn (fun _=>ℕ) (Nat.beq df 0)
    (@Bool.casesOn (fun _=>ℕ) (Nat.beq dg 0)
      (Nat.sub (Nat.add (Nat.add (Nat.mul dg mf) (Nat.mul df mg))
        (Nat.mul (Nat.sub df mf) (Nat.sub dg mg))) (Nat.mul df dg))
      (Nat.mul df mg))
    (Nat.mul dg mf)
private lemma Rd (df mf dg mg:ℕ):P5 df mf dg mg=ug0 df mf dg mg:=by
  unfold P5 ug0
  by_cases h1:df=0
  . subst h1;rfl
  . have hb1:Nat.beq df 0=false:=K7 h1
    rw [hb1]
    by_cases h2:dg=0
    . subst h2;simp only [h1,↓reduceIte];rfl
    . have hb2:Nat.beq dg 0=false:=K7 h2
      rw [hb2];simp only [h1,h2,↓reduceIte];rfl
private def P6 (df mf dg mg:ℕ):ℕ:=
  @Bool.casesOn (fun _=>ℕ) (Nat.beq df 0)
    (@Bool.casesOn (fun _=>ℕ) (Nat.beq dg 0)
      (let k:=Nat.mul df dg
       let hf:=Nat.div mf 2
       let hg:=Nat.div mg 2
       let c2:=Nat.add (Nat.mul dg (K6 df hf)) (Nat.mul df (K6 dg hg))
       let c1f:=@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod mf 2) 1) 0
                    (@Bool.casesOn (fun _=>ℕ) (Nat.blt hf df) 0 dg)
       let Uk:=@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod mg 2) 1) 0
                    (@Bool.casesOn (fun _=>ℕ) (Nat.blt hg dg) 0 df)
       let t2:=K6 k c2
       let t1:=K6 (Nat.sub k t2) (Nat.add c1f Uk)
       Nat.sub (Nat.add (Nat.mul dg mf) (Nat.mul df mg)) (Nat.add (Nat.add t2 t2) t1))
      (Nat.mul df mg))
    (Nat.mul dg mf)
private lemma Re (df mf dg mg:ℕ):P6 df mf dg mg=utt df mf dg mg:=by
  unfold P6 utt
  by_cases h1:df=0
  . subst h1;rfl
  . have hb1:Nat.beq df 0=false:=K7 h1
    have Um:(df==0)=false:=hb1
    rw [hb1,Um]
    by_cases h2:dg=0
    . subst h2;rfl
    . have hb2:Nat.beq dg 0=false:=K7 h2
      have h2b:(dg==0)=false:=hb2
      rw [hb2,h2b]
      simp only [Bool.false_eq_true,↓reduceIte,N2]
      have hcf:
        (@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod mf 2) 1) 0
          (@Bool.casesOn (fun _=>ℕ) (Nat.blt (Nat.div mf 2) df) 0 dg))=
        (if (mf % 2==1 && decide (mf/2<df))=true then dg else 0):=by
        cases hm:Nat.beq (mf % 2) 1
        . change 0=if ((Nat.beq (mf % 2) 1) && decide (mf/2<df))=true then dg else 0
          rw [hm];rfl
        . cases hl:Nat.blt (mf/2) df
          . have Q4:¬ (mf/2<df):=by have:=NL hl;omega
            change 0=if ((Nat.beq (mf % 2) 1) && decide (mf/2<df))=true then dg else 0
            rw [hm,decide_eq_false Q4];rfl
          . have hlt:mf/2<df:=Nat.blt_eq.mp hl
            change dg=if ((Nat.beq (mf % 2) 1) && decide (mf/2<df))=true then dg else 0
            rw [hm,decide_eq_true hlt];rfl
      have hcg:
        (@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod mg 2) 1) 0
          (@Bool.casesOn (fun _=>ℕ) (Nat.blt (Nat.div mg 2) dg) 0 df))=
        (if (mg % 2==1 && decide (mg/2<dg))=true then df else 0):=by
        cases hm:Nat.beq (mg % 2) 1
        . change 0=if ((Nat.beq (mg % 2) 1) && decide (mg/2<dg))=true then df else 0
          rw [hm];rfl
        . cases hl:Nat.blt (mg/2) dg
          . have Q4:¬ (mg/2<dg):=by have:=NL hl;omega
            change 0=if ((Nat.beq (mg % 2) 1) && decide (mg/2<dg))=true then df else 0
            rw [hm,decide_eq_false Q4];rfl
          . have hlt:mg/2<dg:=Nat.blt_eq.mp hl
            change df=if ((Nat.beq (mg % 2) 1) && decide (mg/2<dg))=true then df else 0
            rw [hm,decide_eq_true hlt];rfl
      change dg*mf+df*mg -
        ((min (df*dg) (dg*min df (mf/2)+df*min dg (mg/2))+
          min (df*dg) (dg*min df (mf/2)+df*min dg (mg/2)))+
         min (df*dg -min (df*dg) (dg*min df (mf/2)+df*min dg (mg/2)))
           ((@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod mf 2) 1) 0
              (@Bool.casesOn (fun _=>ℕ) (Nat.blt (Nat.div mf 2) df) 0 dg))+
            (@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod mg 2) 1) 0
              (@Bool.casesOn (fun _=>ℕ) (Nat.blt (Nat.div mg 2) dg) 0 df))))=_
      rw [hcf,hcg]
      have Uo:∀ x:ℕ,x+x=2*x:=fun x=>by omega
      rw [Uo]
private lemma Q7 (d0 dS m1 dg rr:ℕ) (h:d0<=dS):
    ug0 dS m1 dg rr<=ug0 d0 m1 dg rr+(dS -d0)*(rr -dg):=by
  by_cases hdg:dg=0
  . subst hdg;unfold ug0
    by_cases hd0:d0=0<;>by_cases hdS:dS=0<;>
      simp only [hd0,hdS,↓reduceIte,Nat.sub_zero,Nat.zero_mul]
    . omega
    . omega
    . omega
    . zify [h];ring_nf;omega
  . by_cases hr:dg<=rr
    . unfold ug0
      have EMw:dg -rr=0:=by omega
      by_cases hd0:d0=0<;>by_cases hdS:dS=0<;>
        simp only [hd0,hdS,hdg,EMw,↓reduceIte,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
      . omega
      . have hle:dS*dg<=dg*m1+dS*rr:=by nlinarith
        zify [hle,hr];nlinarith
      . omega
      . have Hr3:d0*dg<=dg*m1+d0*rr:=by nlinarith
        have Ue:dS*dg<=dg*m1+dS*rr:=by nlinarith
        zify [Hr3,Ue,h,hr];nlinarith
    . have Cs0:rr -dg=0:=by omega
      rw [Cs0,Nat.mul_zero,Nat.add_zero]
      unfold ug0
      by_cases hd0:d0=0
      . subst hd0;simp only [↓reduceIte]
        by_cases hdS:dS=0
        . subst hdS;simp
        . simp only [hdS,hdg,↓reduceIte]
          by_cases hSm:dS<=m1
          . have h0:dS -m1=0:=by omega
            rw [h0,Nat.zero_mul,Nat.add_zero]
            have:dS*rr<=dS*dg:=Nat.mul_le_mul_left dS (by omega)
            omega
          . have hlt:m1<=dS:=by omega
            have B6h:rr<=dg:=by omega
            have CfE:dS*dg<=dg*m1+dS*rr+(dS -m1)*(dg -rr):=by
              zify [hlt,B6h];nlinarith
            zify [hlt,B6h,CfE];nlinarith
      . have hdS:dS ≠ 0:=by omega
        simp only [hd0,hdS,hdg,↓reduceIte]
        have B6h:rr<=dg:=by omega
        by_cases h0m:d0<=m1<;>by_cases hSm:dS<=m1
        . have e0:d0 -m1=0:=by omega
          have eS:dS -m1=0:=by omega
          rw [e0,eS,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
          have a0:d0*dg<=dg*m1+d0*rr:=by nlinarith
          have aS:dS*dg<=dg*m1+dS*rr:=by nlinarith
          zify [a0,aS,B6h,h];nlinarith
        . have e0:d0 -m1=0:=by omega
          rw [e0,Nat.zero_mul,Nat.add_zero]
          have N7:m1<=dS:=by omega
          have a0:d0*dg<=dg*m1+d0*rr:=by nlinarith
          have aS:dS*dg<=dg*m1+dS*rr+(dS -m1)*(dg -rr):=by
            zify [N7,B6h];nlinarith
          zify [a0,aS,N7,B6h,h0m];nlinarith
        . omega
        . have F1r:m1<=d0:=by omega
          have N7:m1<=dS:=by omega
          have a0:d0*dg<=dg*m1+d0*rr+(d0 -m1)*(dg -rr):=by
            zify [F1r,B6h];nlinarith
          have aS:dS*dg<=dg*m1+dS*rr+(dS -m1)*(dg -rr):=by
            zify [N7,B6h];nlinarith
          zify [a0,aS,F1r,N7,B6h];nlinarith
private lemma SW (l:List ℕ) (init x:ℕ) (hx:x∈l):
    l.foldl Nat.min init<=x:=by
  induction l generalizing init with
  | nil=>cases hx
  | cons a t ih=>
    simp only [List.foldl_cons,List.mem_cons] at hx ⊢
    rcases hx with rfl | ht
    . have hle:∀ (l':List ℕ) (z:ℕ),l'.foldl Nat.min z<=z:=by
        intro l';induction l' with
        | nil=>intro _;exact le_rfl
        | cons b bs ih'=>intro z;simp only [List.foldl_cons];exact (ih' _).trans (Nat.min_le_left _ _)
      exact (hle t _).trans (Nat.min_le_right _ _)
    . exact ih _ ht
private lemma Sn (l:List ℕ) (init a:ℕ) (hi:a<=init) (hl:∀ x∈l,a<=x):
    a<=l.foldl Nat.min init:=by
  induction l generalizing init with
  | nil=>exact hi
  | cons x xs ih=>
    simp only [List.foldl_cons]
    exact ih (Nat.min init x) (Nat.le_min.mpr ⟨hi,hl x (by simp)⟩) (fun y hy=>hl y (by simp [hy]))
private def Mp (mode dg ABL k rr:ℕ):ℕ:=
  @Bool.casesOn (fun _=>ℕ) (Nat.beq k 0)
    (@Bool.casesOn (fun _=>ℕ) (Nat.beq mode 3)
      (@Bool.casesOn (fun _=>ℕ) (Nat.beq mode 1 || Nat.beq mode 2)
        (Nat.sub (P6 ABL (Nat.add (Nat.mul 4 k) 4) (Nat.div dg 2) rr) (Nat.add dg dg))
        (let vk:=Nat.sub (P6 ABL (Nat.add (Nat.mul 4 k) 4) (Nat.div dg 2) rr) (Nat.add dg dg)
         let vp:=P5 ABL (Nat.sub (Nat.add k k) 2) dg rr
         K4 vk vp))
      (uja mode dg ABL k rr))
    0
private lemma TT (mode dg ABL k rr:ℕ):Mp mode dg ABL k rr=uja mode dg ABL k rr:=by
  unfold Mp
  by_cases hk:k=0
  . subst hk;rfl
  . have P9:Nat.beq k 0=false:=K7 hk
    rw [P9]
    by_cases hm3:mode=3
    . subst hm3;rfl
    . have FRq:Nat.beq mode 3=false:=K7 hm3
      rw [FRq]
      unfold uja
      have Ub:(k==0)=false:=P9
      have UE:(mode==3)=false:=FRq
      rw [Ub,UE];simp only [Bool.false_eq_true,↓reduceIte]
      have I7x:dg+dg=2*dg:=by omega
      have h2k:k+k=2*k:=by omega
      by_cases hm12:(mode==1 || mode==2)=true
      . have UD:(Nat.beq mode 1 || Nat.beq mode 2)=true:=hm12
        rw [UD,hm12];simp only [↓reduceIte,N1,Re,Rd]
        change max (utt ABL (4*k+4) (dg/2) rr -(dg+dg)) (ug0 ABL (k+k -2) dg rr)=_
        rw [I7x,h2k];congr 1
        symm;apply le_antisymm
        . have AEr:ug0 ABL (2*k -2) dg rr+(ABL -ABL)*(rr -dg)∈
            (List.range (ABL+1)).map (fun d0=>ug0 d0 (2*k -2) dg rr+(ABL -d0)*(rr -dg)):=
            List.mem_map.mpr ⟨ABL,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩
          have hle:=SW _ (ug0 0 (2*k -2) dg rr+ABL*(rr -dg)) _ AEr
          simpa only [Nat.sub_self,Nat.zero_mul,Nat.add_zero] using hle
        . apply Sn
          . simpa only [Nat.sub_zero] using Q7 0 ABL (2*k -2) dg rr (Nat.zero_le _)
          . intro x hx
            rcases List.mem_map.mp hx with ⟨d0,hd0,rfl⟩
            exact Q7 d0 ABL (2*k -2) dg rr (Nat.lt_succ_iff.mp (List.mem_range.mp hd0))
      . have S0:(mode==1 || mode==2)=false:=Bool.eq_false_iff.mpr hm12
        have Tf:(Nat.beq mode 1 || Nat.beq mode 2)=false:=S0
        rw [Tf,S0];simp only [Bool.false_eq_true,↓reduceIte,Re]
        change utt ABL (4*k+4) (dg/2) rr -(dg+dg)=_
        rw [I7x]
private lemma Q9 (mode dg ABL k rr:ℕ)
    (hm3:mode ≠ 3) (hdg:0<dg) (hds:0<ABL)
    (Gpv:2*(dg/2)=dg) (hk0:0<k) (hk:ABL<=2*k+2):
    2*dg*k+ABL*rr -ABL*dg<=uja mode dg ABL k rr:=by
  have hvk:utt ABL (4*k+4) (dg/2) rr -2*dg=2*dg*k+ABL*rr -ABL*dg:=by
    rw [FWn,IEl ABL (4*k+4) (dg/2) rr hds (by omega) (by omega)]
    have ha:dg/2*(4*k+4)=2*dg*k+2*dg:=by
      have:dg/2*(4*k+4)=2*(dg/2)*(2*k+2):=by ring
      rw [this,Gpv];ring
    have hb:2*ABL*(dg/2)=ABL*dg:=by
      have:2*ABL*(dg/2)=ABL*(2*(dg/2)):=by ring
      rw [this,Gpv]
    rw [ha,hb,Nat.sub_sub]
    have hc:2*dg*k+2*dg+ABL*rr=(2*dg*k+ABL*rr)+2*dg:=by ring
    rw [hc,Nat.add_sub_add_right]
  unfold uja
  have P9:(k==0)=false:=K7 (Nat.ne_of_gt hk0)
  have FRq:(mode==3)=false:=K7 hm3
  rw [P9,FRq];simp only [Bool.false_eq_true,↓reduceIte]
  split_ifs
  . rw [hvk];exact Nat.le_max_left _ _
  . rw [hvk]
private noncomputable def Mc (n:ℕ) (p:ℕ ->Bool):Bool:=
  @Nat.rec (fun _=>Bool) true (fun k ih=>@Bool.casesOn (fun _=>Bool) (p k) false ih) n
private lemma Q8 (n:ℕ) (p:ℕ ->Bool):Mc n p=true↔∀ i<n,p i=true:=by
  induction n with
  | zero=>simp [Mc]
  | succ n ih=>
    change (@Bool.casesOn (fun _=>Bool) (p n) false (Mc n p))=true↔∀ i<n+1,p i=true
    cases h:p n
    . simp only [Bool.false_eq_true,false_iff,not_forall]
      exact ⟨n,Nat.lt_succ_self n,by simp [h]⟩
    . simp only [ih]
      constructor
      . intro hlt i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
        . exact hlt i h1
        . exact h
      . intro A3f i hi;exact A3f i (Nat.lt_succ_of_lt hi)
private lemma T2 {a b r:ℕ} (ha:a<=r) (hb:r<=b)
    {L A B:ℤ} (h1:L<=A+B*(a:ℤ)) (h2:L<=A+B*(b:ℤ)):
    L<=A+B*(r:ℤ):=by
  by_cases hab:a=b
  . subst hab;rwa [show r=a by omega]
  . have hbr:(0:ℤ)<=(b:ℤ) -(r:ℤ):=by omega
    have hra:(0:ℤ)<=(r:ℤ) -(a:ℤ):=by omega
    have m1:=mul_le_mul_of_nonneg_left h1 hbr
    have m2:=mul_le_mul_of_nonneg_left h2 hra
    have AGG:(0:ℤ)<(b:ℤ) -(a:ℤ):=by omega
    nlinarith
private def O2 (dg dh1 dh2 ABL BGe BF8 BHF vrh AuP ALb BEI L6 Kj Ls Lw:ℕ)
    (L5 K3:Bool) (a b:ℕ):Bool:=
  let LI:=Nat.ble dg a
  let LL:=Nat.ble (Nat.add b dh1) L6
  let LP:=Nat.ble (Nat.add b dh2) Kj
  let L8:=@Bool.casesOn (fun _=>Bool) L5 false
    (@Bool.casesOn (fun _=>Bool) (Nat.ble b Kj) false
      (Nat.ble (Nat.mul dh1 dh2) (Nat.add (Nat.mul dh2 (Nat.sub L6 b)) (Nat.mul dh1 (Nat.sub Kj b)))))
  let L7:=@Bool.casesOn (fun _=>Bool) K3 false
    (Nat.ble Lw (Nat.add Ls (Nat.mul ABL a)))
  let va:=
    Nat.add (Nat.add (Nat.add (Nat.add
      (@Bool.casesOn (fun _=>ℕ) LI 0 (Nat.mul BGe (Nat.sub a dg)))
      (@Bool.casesOn (fun _=>ℕ) LL 0 (Nat.mul BF8 (Nat.sub (Nat.sub L6 a) dh1))))
      (@Bool.casesOn (fun _=>ℕ) LP 0 (Nat.mul BHF (Nat.sub (Nat.sub Kj a) dh2))))
      (@Bool.casesOn (fun _=>ℕ) L8 0
        (Nat.mul vrh (Nat.sub (Nat.add (Nat.mul dh2 (Nat.sub L6 a)) (Nat.mul dh1 (Nat.sub Kj a))) (Nat.mul dh1 dh2)))))
      (@Bool.casesOn (fun _=>ℕ) L7 0
        (Nat.mul AuP (Nat.sub (Nat.add Ls (Nat.mul ABL a)) Lw)))
  @Bool.casesOn (fun _=>Bool) (Nat.ble BEI (Nat.mul va ALb)) false
    (  let vb:=
       Nat.add (Nat.add (Nat.add (Nat.add
         (@Bool.casesOn (fun _=>ℕ) LI 0 (Nat.mul BGe (Nat.sub b dg)))
         (@Bool.casesOn (fun _=>ℕ) LL 0 (Nat.mul BF8 (Nat.sub (Nat.sub L6 b) dh1))))
         (@Bool.casesOn (fun _=>ℕ) LP 0 (Nat.mul BHF (Nat.sub (Nat.sub Kj b) dh2))))
         (@Bool.casesOn (fun _=>ℕ) L8 0
           (Nat.mul vrh (Nat.sub (Nat.add (Nat.mul dh2 (Nat.sub L6 b)) (Nat.mul dh1 (Nat.sub Kj b))) (Nat.mul dh1 dh2)))))
         (@Bool.casesOn (fun _=>ℕ) L7 0
           (Nat.mul AuP (Nat.sub (Nat.add Ls (Nat.mul ABL b)) Lw)))
     Nat.ble BEI (Nat.mul vb ALb))
private def N0 (dg dh1 dh2 ABL BGe BF8 BHF vrh AuP ALb BEI k2 L6 Kj Ls Lw:ℕ)
    (L5 K3:Bool):Bool:=
  let chk:=O2 dg dh1 dh2 ABL BGe BF8 BHF vrh AuP ALb BEI L6 Kj Ls Lw L5 K3
  @Bool.casesOn (fun _=>Bool) (chk 0 k2)
    (let p1:=K6 k2 dg
     @Bool.casesOn (fun _=>Bool) (@Bool.casesOn (fun _=>Bool) (chk 0 p1) false (chk p1 k2))
       (let p2:=Nat.sub Kj dh2
        let p3:=Nat.sub L6 dh1
        let lo:=K6 p1 p2
        let hi:=K4 p1 p2
        @Bool.casesOn (fun _=>Bool)
          (@Bool.casesOn (fun _=>Bool) (chk 0 lo) false
            (@Bool.casesOn (fun _=>Bool) (chk lo hi) false (chk hi k2)))
          (let lo2:=K6 p1 p3
           let hi2:=K4 p1 p3
           @Bool.casesOn (fun _=>Bool) (chk 0 lo2) false
             (@Bool.casesOn (fun _=>Bool) (chk lo2 hi2) false (chk hi2 k2)))
          true)
       true)
    true
private lemma Su (c:AX2) (k ALb BEI a b rr:ℕ)
    (DaW:0<c.dg)
    (EHQ:c.APQ=true ->0<(if c.mode==3 then c.AGg -1 else c.AGg))
    (DaB:2*(c.dg/2)=c.dg)
    (ha:a<=rr) (hb:rr<=b):
    let dh2:=c.d2 -c.dg
    let dh1:=c.d1 -c.dg
    let ABL:=if c.mode==3 then c.AGg -1 else c.AGg
    let L5:=decide (1<=dh1/\ 2<=dh2) && (c.vrh !=0)
    let Mo:=c.APQ && (c.AuP !=0)
    let K3:=Mo && (!(c.mode==3)) && Nat.blt 0 k && Nat.ble ABL (2*k+2)
    O2 c.dg dh1 dh2 ABL c.BGe c.BF8 c.BHF c.vrh c.AuP ALb BEI
      (2*k -1) (2*k -2) (c.dg*(2*k)) (ABL*c.dg) L5 K3 a b=true ->
    BEI<=
      (c.BGe*(ul8.charge c.d2 c.dg c.d1 rr)+
       c.BF8*(2*k -1 -rr -dh1)+
       c.BHF*(2*k -2 -rr -dh2)+
       (if 1<=dh1/\ 2<=dh2 then c.vrh*ug0 dh1 (2*k -1 -rr) dh2 (2*k -2 -rr) else 0)+
       (if c.APQ=true then c.AuP*uja c.mode c.dg ABL k rr else 0)+
       (if c.mode=2 then c.BGd*(2*k -2 -rr) else 0))*ALb:=by
  intro dh2 dh1 ABL L5 Mo K3 ASi
  unfold O2 at ASi
  set LI:=Nat.ble c.dg a
  set LL:=Nat.ble (b+dh1) (2*k -1)
  set LP:=Nat.ble (b+dh2) (2*k -2)
  set L8:=@Bool.casesOn (fun _=>Bool) L5 false
    (@Bool.casesOn (fun _=>Bool) (Nat.ble b (2*k -2)) false
      (Nat.ble (dh1*dh2) (dh2*(2*k -1 -b)+dh1*(2*k -2 -b))))
  set L7:=@Bool.casesOn (fun _=>Bool) K3 false
    (Nat.ble (ABL*c.dg) (c.dg*(2*k)+ABL*a))
  let f (x:ℕ):ℕ:=
    (@Bool.casesOn (fun _=>ℕ) LI 0 (c.BGe*(x -c.dg)))+
    (@Bool.casesOn (fun _=>ℕ) LL 0 (c.BF8*(2*k -1 -x -dh1)))+
    (@Bool.casesOn (fun _=>ℕ) LP 0 (c.BHF*(2*k -2 -x -dh2)))+
    (@Bool.casesOn (fun _=>ℕ) L8 0 (c.vrh*(dh2*(2*k -1 -x)+dh1*(2*k -2 -x) -dh1*dh2)))+
    (@Bool.casesOn (fun _=>ℕ) L7 0 (c.AuP*(c.dg*(2*k)+ABL*x -ABL*c.dg)))
  have Rv:BEI<=f a*ALb/\ BEI<=f b*ALb:=by
    cases h1:Nat.ble BEI (f a*ALb)
    . change (@Bool.casesOn (fun _=>Bool) (Nat.ble BEI (f a*ALb)) false (Nat.ble BEI (f b*ALb)))=true at ASi
      rw [h1] at ASi;cases ASi
    . change (@Bool.casesOn (fun _=>Bool) (Nat.ble BEI (f a*ALb)) false (Nat.ble BEI (f b*ALb)))=true at ASi
      rw [h1] at ASi
      exact ⟨Nat.ble_eq.mp h1,Nat.ble_eq.mp ASi⟩
  let A1:ℤ:=if LI=true then -((c.BGe:ℤ)*c.dg) else 0
  let B1:ℤ:=if LI=true then (c.BGe:ℤ) else 0
  let A2:ℤ:=if LL=true then (c.BF8:ℤ)*((2*k -1:ℕ) -(dh1:ℤ)) else 0
  let B2:ℤ:=if LL=true then -(c.BF8:ℤ) else 0
  let A3:ℤ:=if LP=true then (c.BHF:ℤ)*((2*k -2:ℕ) -(dh2:ℤ)) else 0
  let B3:ℤ:=if LP=true then -(c.BHF:ℤ) else 0
  let A4:ℤ:=if L8=true then (c.vrh:ℤ)*((dh2:ℤ)*(2*k -1:ℕ)+(dh1:ℤ)*(2*k -2:ℕ) -(dh1:ℤ)*dh2) else 0
  let B4:ℤ:=if L8=true then -((c.vrh:ℤ)*((dh2:ℤ)+dh1)) else 0
  let A5:ℤ:=if L7=true then (c.AuP:ℤ)*((c.dg:ℤ)*(2*k:ℕ) -(ABL:ℤ)*c.dg) else 0
  let B5:ℤ:=if L7=true then (c.AuP:ℤ)*ABL else 0
  have FKK:∀ x,a<=x ->x<=b ->
      (f x:ℤ)=(A1+A2+A3+A4+A5)+(B1+B2+B3+B4+B5)*(x:ℤ):=by
    intro x hax hxb
    have t1:((@Bool.casesOn (fun _=>ℕ) LI 0 (c.BGe*(x -c.dg)):ℕ):ℤ)=A1+B1*(x:ℤ):=by
      cases h:LI
      . simp [A1,B1,h]
      . have hle:c.dg<=x:=(Nat.ble_eq.mp h).trans hax
        simp only [A1,B1,h,↓reduceIte];zify [hle];ring
    have t2:((@Bool.casesOn (fun _=>ℕ) LL 0 (c.BF8*(2*k -1 -x -dh1)):ℕ):ℤ)=A2+B2*(x:ℤ):=by
      cases h:LL
      . simp [A2,B2,h]
      . have hle:x+dh1<=2*k -1:=by have:=Nat.ble_eq.mp h;omega
        simp only [A2,B2,h,↓reduceIte]
        have hx1:x<=2*k -1:=by omega
        have hx2:dh1<=2*k -1 -x:=by omega
        zify [hx1,hx2];ring
    have t3:((@Bool.casesOn (fun _=>ℕ) LP 0 (c.BHF*(2*k -2 -x -dh2)):ℕ):ℤ)=A3+B3*(x:ℤ):=by
      cases h:LP
      . simp [A3,B3,h]
      . have hle:x+dh2<=2*k -2:=by have:=Nat.ble_eq.mp h;omega
        simp only [A3,B3,h,↓reduceIte]
        have hx1:x<=2*k -2:=by omega
        have hx2:dh2<=2*k -2 -x:=by omega
        zify [hx1,hx2];ring
    have t4:((@Bool.casesOn (fun _=>ℕ) L8 0
        (c.vrh*(dh2*(2*k -1 -x)+dh1*(2*k -2 -x) -dh1*dh2)):ℕ):ℤ)=A4+B4*(x:ℤ):=by
      cases h:L8
      . simp [A4,B4,h]
      . have CjJ:b<=2*k -2/\ dh1*dh2<=dh2*(2*k -1 -b)+dh1*(2*k -2 -b):=by
          dsimp only [L8] at h
          cases hd:L5<;>rw [hd] at h
          . cases h
          . cases hb2:Nat.ble b (2*k -2)<;>rw [hb2] at h
            . cases h
            . exact ⟨Nat.ble_eq.mp hb2,Nat.ble_eq.mp h⟩
        have hx2:x<=2*k -2:=hxb.trans CjJ.1
        have hx1:x<=2*k -1:=by omega
        have hge:dh1*dh2<=dh2*(2*k -1 -x)+dh1*(2*k -2 -x):=by
          have m1:dh2*(2*k -1 -b)<=dh2*(2*k -1 -x):=Nat.mul_le_mul_left dh2 (by omega)
          have m2:dh1*(2*k -2 -b)<=dh1*(2*k -2 -x):=Nat.mul_le_mul_left dh1 (by omega)
          omega
        simp only [A4,B4,h,↓reduceIte]
        zify [hx1,hx2,hge];ring
    have t5:((@Bool.casesOn (fun _=>ℕ) L7 0
        (c.AuP*(c.dg*(2*k)+ABL*x -ABL*c.dg)):ℕ):ℤ)=A5+B5*(x:ℤ):=by
      cases h:L7
      . simp [A5,B5,h]
      . have hge:ABL*c.dg<=c.dg*(2*k)+ABL*x:=by
          dsimp only [L7] at h
          cases hu:K3<;>rw [hu] at h
          . cases h
          . have ha0:=Nat.ble_eq.mp h
            have hm:=Nat.mul_le_mul_left ABL hax
            omega
        simp only [A5,B5,h,↓reduceIte]
        zify [hge];ring
    dsimp only [f]
    simp only [Nat.cast_add]
    rw [t1,t2,t3,t4,t5];ring
  have T8:BEI<=f rr*ALb:=by
    have Ul:(BEI:ℤ)<=((A1+A2+A3+A4+A5)*ALb)+((B1+B2+B3+B4+B5)*ALb)*(a:ℤ):=by
      have:(BEI:ℤ)<=(f a:ℤ)*(ALb:ℤ):=by exact_mod_cast Rv.1
      rw [FKK a le_rfl (ha.trans hb)] at this;linarith
    have Un:(BEI:ℤ)<=((A1+A2+A3+A4+A5)*ALb)+((B1+B2+B3+B4+B5)*ALb)*(b:ℤ):=by
      have:(BEI:ℤ)<=(f b:ℤ)*(ALb:ℤ):=by exact_mod_cast Rv.2
      rw [FKK b (ha.trans hb) le_rfl] at this;linarith
    have Vn:=T2 ha hb Ul Un
    have Ug:(BEI:ℤ)<=(f rr:ℤ)*(ALb:ℤ):=by
      rw [FKK rr ha hb];linarith
    exact_mod_cast Ug
  refine T8.trans (Nat.mul_le_mul_right ALb ?_)
  dsimp only [f]
  have s1:(@Bool.casesOn (fun _=>ℕ) LI 0 (c.BGe*(rr -c.dg)))<=
      c.BGe*ul8.charge c.d2 c.dg c.d1 rr:=by
    cases LI
    . exact Nat.zero_le _
    . apply Nat.mul_le_mul_left
      unfold ul8.charge;split_ifs
      . exact Nat.le_max_left _ _
      . exact le_rfl
  have s2:(@Bool.casesOn (fun _=>ℕ) LL 0 (c.BF8*(2*k -1 -rr -dh1)))<=
      c.BF8*(2*k -1 -rr -dh1):=by
    cases LL
    . exact Nat.zero_le _
    . exact le_rfl
  have s3:(@Bool.casesOn (fun _=>ℕ) LP 0 (c.BHF*(2*k -2 -rr -dh2)))<=
      c.BHF*(2*k -2 -rr -dh2):=by
    cases LP
    . exact Nat.zero_le _
    . exact le_rfl
  have s4:(@Bool.casesOn (fun _=>ℕ) L8 0
      (c.vrh*(dh2*(2*k -1 -rr)+dh1*(2*k -2 -rr) -dh1*dh2)))<=
      (if 1<=dh1/\ 2<=dh2 then c.vrh*ug0 dh1 (2*k -1 -rr) dh2 (2*k -2 -rr) else 0):=by
    cases h:L8
    . exact Nat.zero_le _
    . have hrh:1<=dh1/\ 2<=dh2:=by
        dsimp only [L8] at h
        cases hd:L5<;>rw [hd] at h
        . cases h
        . dsimp only [L5] at hd;simp only [Bool.and_eq_true,decide_eq_true_eq] at hd;exact hd.1
      rw [if_pos hrh]
      apply Nat.mul_le_mul_left
      unfold ug0
      have FKG:dh1 ≠ 0:=by omega
      have GcE:dh2 ≠ 0:=by omega
      simp only [FKG,GcE,↓reduceIte]
      exact Nat.sub_le_sub_right (Nat.le_add_right _ _) _
  have s5:(@Bool.casesOn (fun _=>ℕ) L7 0
      (c.AuP*(c.dg*(2*k)+ABL*rr -ABL*c.dg)))<=
      (if c.APQ=true then c.AuP*uja c.mode c.dg ABL k rr else 0):=by
    cases h:L7
    . exact Nat.zero_le _
    . have hu:K3=true:=by
        cases hu':K3
        . dsimp only [L7] at h;rw [hu'] at h;cases h
        . rfl
      dsimp only [K3,Mo] at hu
      simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at hu
      rcases hu with ⟨⟨⟨⟨hds,_⟩,hm3⟩,hk0⟩,hk⟩
      rw [if_pos hds]
      apply Nat.mul_le_mul_left
      have Q1:0<k:=Nat.blt_eq.mp hk0
      have hk':ABL<=2*k+2:=Nat.ble_eq.mp hk
      have Bhj:c.dg*(2*k)=2*c.dg*k:=by ring
      rw [Bhj]
      exact Q9 c.mode c.dg ABL k rr hm3 DaW (EHQ hds) DaB Q1 hk'
  dsimp only at s1 s2 s3 s4 s5
  omega
private noncomputable def Pe (c:AX2):Bool:=
  let dh2:=Nat.sub c.d2 c.dg
  let dh1:=Nat.sub c.d1 c.dg
  let K5:=@Bool.casesOn (fun _=>Bool) (Nat.ble 1 dh1) false (Nat.ble 2 dh2)
  let K8:=Nat.beq c.mode 2
  let UR:=Bool.not (Nat.beq c.mode 3)
  let ABL:=@Bool.casesOn (fun _=>ℕ) (Nat.beq c.mode 3) c.AGg (Nat.sub c.AGg 1)
  let K0:=Nat.add (K4 (@Bool.casesOn (fun _=>ℕ) c.APQ 0 c.AGg) (K4 c.d1 c.d2)) 3
  let m0:=Nat.beq c.m 0
  let ALb:=@Bool.casesOn (fun _=>ℕ) m0 (Nat.mul c.m c.m) 1
  let On:=c.Arw.toNat
  let Ua:=@Bool.casesOn (fun _=>ℕ) m0 (Lx c.m c.s) 0
  let s2:=Nat.sub c.s 2
  let L5:=@Bool.casesOn (fun _=>Bool) K5 false (Bool.not (Nat.beq c.vrh 0))
  let Mo:=@Bool.casesOn (fun _=>Bool) c.APQ false (Bool.not (Nat.beq c.AuP 0))
  let U4:=@Bool.casesOn (fun _=>Bool) K8 false (Bool.not (Nat.beq c.BGd 0))
  let UN:=@Bool.casesOn (fun _=>Bool) (Nat.beq c.d2 8) false
                (@Bool.casesOn (fun _=>Bool) (Nat.beq c.dg 8) false (Nat.beq c.d1 9))
  let Uj:=Nat.add c.vh1 c.vh2
  let U1:=K6 c.vg c.vh1
  let TR:=K6 c.vg Uj
  let Lw:=Nat.mul ABL c.dg
  Mc (Nat.add K0 1) fun k=>
    let rkN:=@Bool.casesOn (fun _=>ℕ) m0 (Nat.sub Ua (Lx (Nat.sub c.m k) s2)) 0
    let SF:=Nat.mul c.vx rkN
    let k2:=Nat.add k k
    let L6:=Nat.sub k2 1
    let Kj:=Nat.sub k2 2
    let Mr:=Nat.sub c.ua (K4 (Nat.mul U1 L6) (Nat.mul TR Kj))
    let S5:=Nat.add SF (Nat.mul Mr ALb)
    @Bool.casesOn (fun _=>Bool) (Nat.ble S5 On)
      (let BEI:=Nat.sub S5 On
       let Ls:=Nat.mul c.dg k2
       let K3:=@Bool.casesOn (fun _=>Bool) Mo false
                      (@Bool.casesOn (fun _=>Bool) UR false
                        (@Bool.casesOn (fun _=>Bool) (Nat.blt 0 k) false
                          (Nat.ble ABL (Nat.add k2 2))))
       @Bool.casesOn (fun _=>Bool)
         (N0 c.dg dh1 dh2 ABL c.BGe c.BF8 c.BHF c.vrh c.AuP ALb BEI k2 L6 Kj Ls Lw L5 K3)
         (Mc (Nat.add k2 1) fun rr=>
           let r1:=Nat.sub L6 rr
           let r2:=Nat.sub Kj rr
           let h1:=Nat.sub c.ua (Nat.add (Nat.add (Nat.mul c.vg rr) (Nat.mul c.vh1 r1)) (Nat.mul c.vh2 r2))
           let lhs:=Nat.add SF (Nat.mul h1 ALb)
           let chg:=@Bool.casesOn (fun _=>ℕ) UN (Nat.sub rr c.dg) (K4 (Nat.sub rr c.dg) (Nat.mod rr 2))
           let DPg:=
             Nat.add (Nat.add (Nat.add (Nat.add
               (Nat.mul c.BGe chg)
               (Nat.mul c.BF8 (Nat.sub r1 dh1)))
               (Nat.mul c.BHF (Nat.sub r2 dh2)))
               (@Bool.casesOn (fun _=>ℕ) L5 0 (Nat.mul c.vrh (P5 dh1 r1 dh2 r2))))
               (@Bool.casesOn (fun _=>ℕ) U4 0 (Nat.mul c.BGd r2))
           @Bool.casesOn (fun _=>Bool) (Nat.ble lhs (Nat.add On (Nat.mul DPg ALb)))
             (@Bool.casesOn (fun _=>Bool) Mo false
               (let rf0:=@Bool.casesOn (fun _=>ℕ) K3
                  (Mp c.mode c.dg ABL k rr)
                  (Nat.sub (Nat.add Ls (Nat.mul ABL rr)) Lw)
                Nat.ble lhs (Nat.add On (Nat.mul (Nat.add DPg (Nat.mul c.AuP rf0)) ALb))))
             true)
         true)
      true
theorem ONZ (c:AX2)
    (DaW:0<c.dg)
    (EHQ:c.APQ=true ->0<(if c.mode==3 then c.AGg -1 else c.AGg))
    (DaB:2*(c.dg/2)=c.dg)
    (hpt:Pe c=true):
    let dh2:=c.d2 -c.dg
    let dh1:=c.d1 -c.dg
    let ABL:=if c.mode==3 then c.AGg -1 else c.AGg
    let K0:=max (if c.APQ then c.AGg else 0) (max c.d1 c.d2)+3
    let Bo5:=if c.m==0 then 1 else c.m*c.m
    ∀ k0≤K0,∀ rr0≤2*k0,
      c.vx*FEu 2 c.m c.s k0+
        (c.ua -(c.vg*rr0+c.vh1*(2*k0 -1 -rr0)+c.vh2*(2*k0 -2 -rr0)))*Bo5<=
      c.Arw.toNat+
        (c.BGe*(ul8.charge c.d2 c.dg c.d1 rr0)+
         c.BF8*(2*k0 -1 -rr0 -dh1)+
         c.BHF*(2*k0 -2 -rr0 -dh2)+
         (if 1<=dh1/\ 2<=dh2 then c.vrh*ug0 dh1 (2*k0 -1 -rr0) dh2 (2*k0 -2 -rr0) else 0)+
         (if c.APQ=true then c.AuP*uja c.mode c.dg ABL k0 rr0 else 0)+
         (if c.mode=2 then c.BGd*(2*k0 -2 -rr0) else 0))*Bo5:=by
  intro dh2 dh1 ABL K0 Bo5 k0 hk0 rr0 Cs0
  unfold Pe at hpt
  have Pq:(@Bool.casesOn (fun _=>Bool) (Nat.ble 1 dh1) false (Nat.ble 2 dh2))=decide (1<=dh1/\ 2<=dh2):=by
    cases h1:Nat.ble 1 dh1<;>cases h2:Nat.ble 2 dh2
    . have a:=LR h1;simp [show ¬(1<=dh1/\ 2<=dh2) by omega]
    . have a:=LR h1;simp [show ¬(1<=dh1/\ 2<=dh2) by omega]
    . have b:=LR h2;simp [show ¬(1<=dh1/\ 2<=dh2) by omega]
    . have a:=Nat.ble_eq.mp h1;have b:=Nat.ble_eq.mp h2;simp [show 1<=dh1/\ 2<=dh2 by omega]
  have Q0:@Bool.rec (fun _=>ℕ) c.AGg (c.AGg.sub 1) (c.mode.beq 3)=ABL:=by
    dsimp only [ABL];cases h:c.mode.beq 3
    . change c.AGg=if (c.mode.beq 3)=true then _ else _;rw [h];rfl
    . change c.AGg -1=if (c.mode.beq 3)=true then _ else _;rw [h];rfl
  have hK0:(K4 (@Bool.rec (fun _=>ℕ) 0 c.AGg c.APQ) (K4 c.d1 c.d2)).add 3=K0:=by
    dsimp only [K0];change K4 (@Bool.rec (fun _=>ℕ) 0 c.AGg c.APQ) (K4 c.d1 c.d2)+3=_
    rw [N1,N1];cases c.APQ<;>rfl
  have O0:@Bool.rec (fun _=>ℕ) (c.m.mul c.m) 1 (c.m.beq 0)=Bo5:=by
    dsimp only [Bo5];cases h:c.m.beq 0
    . change c.m*c.m=if (c.m.beq 0)=true then 1 else _;rw [h];rfl
    . change 1=if (c.m.beq 0)=true then 1 else _;rw [h];rfl
  have Up:@Bool.rec (fun _=>ℕ) ((@Bool.rec (fun _=>ℕ) (Lx c.m c.s) 0 (c.m.beq 0)).sub (Lx (c.m.sub k0) (c.s.sub 2))) 0 (c.m.beq 0)=
      FEu 2 c.m c.s k0:=by
    unfold FEu;cases h:c.m.beq 0
    . change Lx c.m c.s -Lx (c.m -k0) (c.s -2)=if (c.m.beq 0)=true then 0 else uun c.m c.s -uun (c.m -k0) (c.s -2)
      rw [h,Rf,Rf];rfl
    . change 0=if (c.m.beq 0)=true then 0 else _;rw [h];rfl
  have U7:@Bool.rec (fun _=>Bool) false (!c.vrh.beq 0) (@Bool.rec (fun _=>Bool) false (Nat.ble 2 (c.d2.sub c.dg)) (Nat.ble 1 (c.d1.sub c.dg)))=
      (decide (1<=dh1/\ 2<=dh2) && (c.vrh !=0)):=by
    change @Bool.rec (fun _=>Bool) false (!c.vrh.beq 0) (@Bool.casesOn (fun _=>Bool) (Nat.ble 1 dh1) false (Nat.ble 2 dh2))=_
    rw [Pq];cases decide (1<=dh1/\ 2<=dh2)<;>rfl
  have Te:@Bool.rec (fun _=>Bool) false (!c.AuP.beq 0) c.APQ=
      (c.APQ && (c.AuP !=0)):=by cases c.APQ<;>rfl
  have Td:@Bool.rec (fun _=>Bool) false (!c.BGd.beq 0) (c.mode.beq 2)=
      ((c.mode==2) && (c.BGd !=0)):=by
    cases h:c.mode.beq 2
    . change false=((c.mode.beq 2) && (c.BGd !=0));rw [h];rfl
    . change (!c.BGd.beq 0)=((c.mode.beq 2) && (c.BGd !=0));rw [h];rfl
  have LC:=(Q8 _ _).mp hpt k0 (by change k0<(K4 (@Bool.rec (fun _=>ℕ) 0 c.AGg c.APQ) (K4 c.d1 c.d2)).add 3+1;rw [hK0];omega)
  dsimp only at LC
  rw [Q0,O0,Up,U7,Te,Td,N2,N2,N1] at LC
  have h2k:k0.add k0=2*k0:=by change k0+k0=2*k0;omega
  rw [h2k] at LC
  set rkN:=FEu 2 c.m c.s k0
  set Mr:=c.ua -max (min c.vg c.vh1*(2*k0 -1)) (min c.vg (c.vh1+c.vh2)*(2*k0 -2))
  set h1:=c.ua -(c.vg*rr0+c.vh1*(2*k0 -1 -rr0)+c.vh2*(2*k0 -2 -rr0))
  set DbA:=
    c.BGe*(ul8.charge c.d2 c.dg c.d1 rr0)+
    c.BF8*(2*k0 -1 -rr0 -dh1)+
    c.BHF*(2*k0 -2 -rr0 -dh2)+
    (if 1<=dh1/\ 2<=dh2 then c.vrh*ug0 dh1 (2*k0 -1 -rr0) dh2 (2*k0 -2 -rr0) else 0)+
    (if c.APQ=true then c.AuP*uja c.mode c.dg ABL k0 rr0 else 0)+
    (if c.mode=2 then c.BGd*(2*k0 -2 -rr0) else 0)
  have Rt:h1<=Mr:=SLD c.ua c.vg c.vh1 c.vh2 k0 rr0 Cs0
  cases hU:Nat.ble (c.vx*rkN+Mr*Bo5) c.Arw.toNat
  . change @Bool.rec (fun _=>Bool) _ true (Nat.ble (c.vx*rkN+Mr*Bo5) c.Arw.toNat)=true at LC
    rw [hU] at LC
    have Tq:@Bool.rec (fun _=>Bool) false (@Bool.rec (fun _=>Bool) false (@Bool.rec (fun _=>Bool) false (ABL.ble ((2*k0).add 2)) (Nat.blt 0 k0)) (!c.mode.beq 3))
        (c.APQ && (c.AuP !=0))=
        ((c.APQ && (c.AuP !=0)) && !(c.mode==3) && Nat.blt 0 k0 && Nat.ble ABL (2*k0+2)):=by
      cases (c.APQ && (c.AuP !=0))<;>cases (!c.mode.beq 3)<;>cases (Nat.blt 0 k0)<;>rfl
    change @Bool.rec (fun _=>Bool) _ true (N0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)=true at LC
    rw [Tq] at LC
    set K3:=(c.APQ && (c.AuP !=0)) && !(c.mode==3) && Nat.blt 0 k0 && Nat.ble ABL (2*k0+2)
    set BEI:=c.vx*rkN+Mr*Bo5 -c.Arw.toNat
    cases hsk:N0 c.dg dh1 dh2 ABL c.BGe c.BF8 c.BHF c.vrh c.AuP Bo5 BEI
        (2*k0) (2*k0 -1) (2*k0 -2) (c.dg*(2*k0)) (ABL*c.dg)
        (decide (1<=dh1/\ 2<=dh2) && (c.vrh !=0)) K3
    . change @Bool.rec (fun _=>Bool) (Mc (2*k0+1) _) true
        (N0 c.dg dh1 dh2 ABL c.BGe c.BF8 c.BHF c.vrh c.AuP Bo5 BEI
          (2*k0) (2*k0 -1) (2*k0 -2) (c.dg*(2*k0)) (ABL*c.dg)
          (decide (1<=dh1/\ 2<=dh2) && (c.vrh !=0)) K3)=true at LC
      rw [hsk] at LC
      have M5:=(Q8 _ _).mp LC rr0 (by omega)
      have DeP:@Bool.rec (fun _=>ℕ) (rr0.sub c.dg) (K4 (rr0.sub c.dg) (rr0.mod 2))
          (@Bool.rec (fun _=>Bool) false (@Bool.rec (fun _=>Bool) false (c.d1.beq 9) (c.dg.beq 8)) (c.d2.beq 8))=
          ul8.charge c.d2 c.dg c.d1 rr0:=by
        unfold ul8.charge
        by_cases h1:c.d2=8<;>by_cases h2:c.dg=8<;>by_cases h3:c.d1=9
        . rw [h1,h2,h3];change K4 (rr0 -8) (rr0 % 2)=_;rw [N1];simp
        . have b3:c.d1.beq 9=false:=K7 h3
          rw [h1,h2,b3];simp [h3]
        . have b2:c.dg.beq 8=false:=K7 h2
          rw [h1,b2];simp [h2]
        . have b2:c.dg.beq 8=false:=K7 h2
          rw [h1,b2];simp [h2]
        . have b1:c.d2.beq 8=false:=K7 h1
          rw [b1];simp [h1]
        . have b1:c.d2.beq 8=false:=K7 h1
          rw [b1];simp [h1]
        . have b1:c.d2.beq 8=false:=K7 h1
          rw [b1];simp [h1]
        . have b1:c.d2.beq 8=false:=K7 h1
          rw [b1];simp [h1]
      rw [DeP,Rd] at M5
      set DPg:=
        c.BGe*ul8.charge c.d2 c.dg c.d1 rr0+
        c.BF8*(2*k0 -1 -rr0 -dh1)+
        c.BHF*(2*k0 -2 -rr0 -dh2)+
        (@Bool.rec (fun _=>ℕ) 0
          (c.vrh*ug0 dh1 (2*k0 -1 -rr0) dh2 (2*k0 -2 -rr0))
          (decide (1<=dh1/\ 2<=dh2) && (c.vrh !=0)))+
        (@Bool.rec (fun _=>ℕ) 0 (c.BGd*(2*k0 -2 -rr0)) ((c.mode==2) && (c.BGd !=0)))
      have T7:DPg+(if c.APQ=true then c.AuP*uja c.mode c.dg ABL k0 rr0 else 0)=DbA:=by
        dsimp only [DPg,DbA]
        have e1:(@Bool.rec (fun _=>ℕ) 0
            (c.vrh*ug0 dh1 (2*k0 -1 -rr0) dh2 (2*k0 -2 -rr0))
            (decide (1<=dh1/\ 2<=dh2) && (c.vrh !=0)))=
            (if 1<=dh1/\ 2<=dh2 then c.vrh*ug0 dh1 (2*k0 -1 -rr0) dh2 (2*k0 -2 -rr0) else 0):=by
          by_cases hp:1<=dh1/\ 2<=dh2
          . by_cases hv:c.vrh=0
            . rw [hv];simp [hp]
            . have hb:(decide (1<=dh1/\ 2<=dh2) && (c.vrh !=0))=true:=by simp [hp,hv]
              rw [hb,if_pos hp]
          . have hb:(decide (1<=dh1/\ 2<=dh2) && (c.vrh !=0))=false:=by simp [hp]
            rw [hb,if_neg hp]
        have e2:(@Bool.rec (fun _=>ℕ) 0 (c.BGd*(2*k0 -2 -rr0)) ((c.mode==2) && (c.BGd !=0)))=
            (if c.mode=2 then c.BGd*(2*k0 -2 -rr0) else 0):=by
          by_cases hp:c.mode=2
          . by_cases hv:c.BGd=0
            . rw [hv];simp [hp]
            . have hb:((c.mode==2) && (c.BGd !=0))=true:=by simp [hp,hv]
              rw [hb,if_pos hp]
          . have hb:((c.mode==2) && (c.BGd !=0))=false:=by simp [hp]
            rw [hb,if_neg hp]
        rw [e1,e2];ac_rfl
      cases hB:Nat.ble (c.vx*rkN+h1*Bo5) (c.Arw.toNat+DPg*Bo5)
      . change (@Bool.casesOn (fun _=>Bool)
          (Nat.ble (c.vx*rkN+h1*Bo5) (c.Arw.toNat+DPg*Bo5))
          (@Bool.casesOn (fun _=>Bool) (c.APQ && (c.AuP !=0)) false
            (Nat.ble (c.vx*rkN+h1*Bo5)
              (c.Arw.toNat+(DPg+c.AuP*
                (@Bool.casesOn (fun _=>ℕ) K3
                  (Mp c.mode c.dg ABL k0 rr0)
                  (c.dg*(2*k0)+ABL*rr0 -ABL*c.dg)))*Bo5)))
          true)=true at M5
        rw [hB] at M5
        cases hRf:(c.APQ && (c.AuP !=0))
        . rw [hRf] at M5;cases M5
        . rw [hRf] at M5
          have hds:c.APQ=true:=by simp at hRf;exact hRf.1
          have Ud:=Nat.ble_eq.mp M5
          have To:(@Bool.casesOn (fun _=>ℕ) K3
              (Mp c.mode c.dg ABL k0 rr0)
              (c.dg*(2*k0)+ABL*rr0 -ABL*c.dg))<=uja c.mode c.dg ABL k0 rr0:=by
            cases hu:K3
            . rw [TT]
            . dsimp only [K3] at hu
              simp only [Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at hu
              rcases hu with ⟨⟨⟨_,hm3⟩,Q1⟩,hk'⟩
              have Bhj:c.dg*(2*k0)=2*c.dg*k0:=by ring
              rw [Bhj]
              exact Q9 c.mode c.dg ABL k0 rr0 hm3 DaW (EHQ hds) DaB
                (Nat.blt_eq.mp Q1) (Nat.ble_eq.mp hk')
          have D1K:DPg+c.AuP*(@Bool.casesOn (fun _=>ℕ) K3
              (Mp c.mode c.dg ABL k0 rr0)
              (c.dg*(2*k0)+ABL*rr0 -ABL*c.dg))<=DbA:=by
            rw [<-T7,if_pos hds]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left c.AuP To) DPg
          exact Ud.trans (Nat.add_le_add_left (Nat.mul_le_mul_right Bo5 D1K) _)
      . have Hr4:=Nat.ble_eq.mp hB
        have D1K:DPg<=DbA:=by omega
        exact Hr4.trans (Nat.add_le_add_left (Nat.mul_le_mul_right Bo5 D1K) _)
    ·
      have Uq:BEI<=DbA*Bo5:=by
        unfold N0 at hsk
        have Ln:=fun a b ha hb h=>Su c k0 Bo5 BEI a b rr0 DaW EHQ DaB ha hb h
        set chk:=O2 c.dg dh1 dh2 ABL c.BGe c.BF8 c.BHF c.vrh c.AuP Bo5 BEI
          (2*k0 -1) (2*k0 -2) (c.dg*(2*k0)) (ABL*c.dg)
          (decide (1<=dh1/\ 2<=dh2) && (c.vrh !=0)) K3
        dsimp only at hsk
        cases hc0:chk 0 (2*k0)
        . rw [hc0] at hsk
          set p1:=K6 (2*k0) c.dg
          cases h1:(@Bool.rec (fun _=>Bool) false (chk p1 (2*k0)) (chk 0 p1))
          . rw [h1] at hsk
            set p2:=(2*k0 -2).sub dh2
            set p3:=(2*k0 -1).sub dh1
            set lo:=K6 p1 p2
            set hi:=K4 p1 p2
            cases h2:(@Bool.rec (fun _=>Bool) false
                (@Bool.rec (fun _=>Bool) false (chk hi (2*k0)) (chk lo hi)) (chk 0 lo))
            . rw [h2] at hsk
              set lo2:=K6 p1 p3
              set hi2:=K4 p1 p3
              have h3:chk 0 lo2=true/\ chk lo2 hi2=true/\ chk hi2 (2*k0)=true:=by
                cases ca:chk 0 lo2<;>rw [ca] at hsk
                . cases hsk
                . cases cb:chk lo2 hi2<;>rw [cb] at hsk
                  . cases hsk
                  . exact ⟨rfl,rfl,hsk⟩
              rcases le_total rr0 lo2 with r1 | r1
              . exact Ln 0 lo2 (Nat.zero_le _) r1 h3.1
              . rcases le_total rr0 hi2 with r2 | r2
                . exact Ln lo2 hi2 r1 r2 h3.2.1
                . exact Ln hi2 (2*k0) r2 Cs0 h3.2.2
            . have h2':chk 0 lo=true/\ chk lo hi=true/\ chk hi (2*k0)=true:=by
                cases ca:chk 0 lo<;>rw [ca] at h2
                . cases h2
                . cases cb:chk lo hi<;>rw [cb] at h2
                  . cases h2
                  . exact ⟨rfl,rfl,h2⟩
              rcases le_total rr0 lo with r1 | r1
              . exact Ln 0 lo (Nat.zero_le _) r1 h2'.1
              . rcases le_total rr0 hi with r2 | r2
                . exact Ln lo hi r1 r2 h2'.2.1
                . exact Ln hi (2*k0) r2 Cs0 h2'.2.2
          . have h1':chk 0 p1=true/\ chk p1 (2*k0)=true:=by
              cases ca:chk 0 p1<;>rw [ca] at h1
              . cases h1
              . exact ⟨rfl,h1⟩
            rcases le_total rr0 p1 with r1 | r1
            . exact Ln 0 p1 (Nat.zero_le _) r1 h1'.1
            . exact Ln p1 (2*k0) r1 Cs0 h1'.2
        . exact Ln 0 (2*k0) (Nat.zero_le _) Cs0 hc0
      have hm:=Nat.mul_le_mul_right Bo5 Rt
      omega
  . have V3:=Nat.ble_eq.mp hU
    have hm:=Nat.mul_le_mul_right Bo5 Rt
    omega
private def Nn (w w2 W u:ℕ):ℕ:=
  @Bool.casesOn (fun _=>ℕ) (Nat.ble u W) 0
    (let t:=Nat.sub W u
     let b:=Nat.div t w2
     Nat.sub (Nat.mul (Nat.add b 1) (Nat.add (Nat.div t 2) 1))
             (Nat.div (Nat.mul (Nat.mul w b) (Nat.add b 1)) 2))
private lemma Q6 (w W u:ℕ):Nn w (w+w) W u=uz0.DaM w W u:=by
  unfold Nn uz0.DaM
  have h2w:w+w=2*w:=by omega
  cases h:Nat.ble u W
  . have hn:¬(u<=W):=by have:=LR h;omega
    simp only [hn,↓reduceIte]
  . have hl:u<=W:=Nat.ble_eq.mp h
    simp only [hl,↓reduceIte]
    change (let t:=W -u;let b:=t/(w+w);(b+1)*(t/2+1) -w*b*(b+1)/2)=_
    rw [h2w]
private def MP (w wm1 w2 W s:ℕ):ℕ ->ℕ ->ℕ
  | 0,acc=>acc
  | Nat.succ k,acc=>
    let u0:=Nat.mul k wm1
    let v0:=Nn w w2 W u0
    let v1:=@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0 (Nn w w2 W (Nat.add u0 w))
    MP w wm1 w2 W s k (Nat.add acc (Nat.add v0 v1))
private lemma SS (w W s:ℕ):∀ n acc,
    MP w (w -1) (w+w) W s n acc=
    acc+uz0.fold (fun k=>uz0.DaM w W (k*(w -1))+
      if k<s then uz0.DaM w W (k*(w -1)+w) else 0) n:=by
  intro n
  induction n with
  | zero=>intro acc;simp [MP,uz0.fold]
  | succ k ih=>
    intro acc
    simp only [MP,uz0.fold,ih]
    rw [Q6,Q6]
    have hlt:(@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0 (uz0.DaM w W (k*(w -1)+w)))=
        (if k<s then uz0.DaM w W (k*(w -1)+w) else 0):=by
      cases h:Nat.blt k s
      . have hn:¬(k<s):=by have:=NL h;omega
        simp [hn]
      . simp [Nat.blt_eq.mp h]
    change acc+(uz0.DaM w W (k*(w -1))+
      (@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0 (uz0.DaM w W (k*(w -1)+w))))+_=_
    rw [hlt];omega
private def Mx (w W s:ℕ):ℕ:=
  MP w (Nat.sub w 1) (Nat.add w w) W s (Nat.add s 1) 0
private lemma Sm (w W s:ℕ):Mx w W s=uz0.DZW w W s:=by
  unfold Mx uz0.DZW
  change MP w (w -1) (w+w) W s (s+1) 0=_
  rw [SS,Nat.zero_add]
private def D83 (n a d:ℕ):ℕ:=
  let t:=K6 n (Nat.add (Nat.div a d) 1)
  Nat.sub (Nat.mul t a) (Nat.mul (Nat.div (Nat.mul t (Nat.sub t 1)) 2) d)
private lemma Ii8 (n a d:ℕ):D83 n a d=uz0.row n a d:=by
  unfold D83 uz0.row;simp only [N2];rfl
private def MT (N8 DJ7 step c0 cw s:ℕ):ℕ ->ℕ ->ℕ
  | 0,acc=>acc
  | Nat.succ k,acc=>
    let u0:=Nat.mul k c0
    let v0:=D83 N8 (Nat.sub DJ7 u0) step
    let v1:=@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0 (D83 N8 (Nat.sub DJ7 (Nat.add u0 cw)) step)
    MT N8 DJ7 step c0 cw s k (Nat.add acc (Nat.add v0 v1))
private lemma Sq (w Kw s D DJ7:ℕ):∀ n acc,
    MT (Kw/(w+w)+1) DJ7 ((w+w)*D) ((w -1)*D) (w*D) s n acc=
    acc+uz0.fold (fun k=>
      uz0.row (Kw/(2*w)+1) (DJ7 -(k*(w -1)+0*w)*D) (2*w*D)+
      if k<s then uz0.row (Kw/(2*w)+1) (DJ7 -(k*(w -1)+1*w)*D) (2*w*D) else 0) n:=by
  have h2w:w+w=2*w:=by omega
  intro n
  induction n with
  | zero=>intro acc;simp [MT,uz0.fold]
  | succ k ih=>
    intro acc
    simp only [MT,uz0.fold,ih]
    rw [Ii8,Ii8]
    have h0:k*((w -1)*D)=(k*(w -1)+0*w)*D:=by ring
    have h1:k*((w -1)*D)+w*D=(k*(w -1)+1*w)*D:=by ring
    have hlt:(@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0
        (uz0.row (Kw/(w+w)+1) (DJ7 -(k*((w -1)*D)+w*D)) ((w+w)*D)))=
        (if k<s then uz0.row (Kw/(2*w)+1) (DJ7 -(k*(w -1)+1*w)*D) (2*w*D) else 0):=by
      rw [h2w,h1]
      cases h:Nat.blt k s
      . have hn:¬(k<s):=by have:=NL h;omega
        simp [hn]
      . simp [Nat.blt_eq.mp h]
    change acc+(uz0.row (Kw/(w+w)+1) (DJ7 -k*((w -1)*D)) ((w+w)*D)+
      (@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0
        (uz0.row (Kw/(w+w)+1) (DJ7 -(k*((w -1)*D)+w*D)) ((w+w)*D))))+_=_
    rw [hlt,h2w,h0];omega
private def N4 (w Kw s:ℕ) (z den:ℤ):ℤ:=
  let D:=den.toNat
  let DJ7:=(Int.add z (Int.mul 2 den)).toNat
  let N8:=Nat.add (Nat.div Kw (Nat.add w w)) 1
  let step:=Nat.mul (Nat.add w w) D
  let c0:=Nat.mul (Nat.sub w 1) D
  let cw:=Nat.mul w D
  Int.mul (Int.mul (Int.ofNat (Nat.mul 4 w)) den)
    (Int.ofNat (MT N8 DJ7 step c0 cw s (Nat.add s 1) 0))
private lemma T4 (w Kw s:ℕ) (z den:ℤ):N4 w Kw s z den=uz0.WW w Kw s z den:=by
  unfold N4 uz0.WW
  change (4*w:ℕ)*den*(MT (Kw/(w+w)+1) (z+2*den).toNat ((w+w)*den.toNat)
    ((w -1)*den.toNat) (w*den.toNat) s (s+1) 0:ℕ)=_
  rw [Sq,Nat.zero_add]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
private def M8 (a b:ℤ):Bool:=
  @Int.casesOn (fun _=>Bool) a
    (fun m=>@Int.casesOn (fun _=>Bool) b (fun n=>Nat.ble m n) (fun _=>false))
    (fun m=>@Int.casesOn (fun _=>Bool) b (fun _=>true) (fun n=>Nat.ble n m))
private def Lo (a b:ℤ):Bool:=
  @Int.casesOn (fun _=>Bool) a
    (fun m=>@Int.casesOn (fun _=>Bool) b (fun n=>Nat.blt m n) (fun _=>false))
    (fun m=>@Int.casesOn (fun _=>Bool) b (fun _=>true) (fun n=>Nat.blt n m))
private def M9 (a b:ℤ):ℤ:=
  @Bool.casesOn (fun _=>ℤ) (M8 a b) a b
private lemma Qv (a b:ℤ):M8 a b=true↔a<=b:=by
  cases a with
  | ofNat m=>
    cases b with
    | ofNat n=>unfold M8;simp only [Nat.ble_eq,Int.ofNat_eq_natCast];omega
    | negSucc n=>unfold M8;simp only [Int.ofNat_eq_natCast,Int.negSucc_eq,Bool.false_eq_true,false_iff];omega
  | negSucc m=>
    cases b with
    | ofNat n=>unfold M8;simp only [Int.ofNat_eq_natCast,Int.negSucc_eq,true_iff];omega
    | negSucc n=>unfold M8;simp only [Nat.ble_eq,Int.negSucc_eq];omega
private lemma RK (a b:ℤ):Lo a b=true↔a<b:=by
  cases a with
  | ofNat m=>
    cases b with
    | ofNat n=>unfold Lo;simp only [Nat.blt_eq,Int.ofNat_eq_natCast];omega
    | negSucc n=>unfold Lo;simp only [Int.ofNat_eq_natCast,Int.negSucc_eq,Bool.false_eq_true,false_iff];omega
  | negSucc m=>
    cases b with
    | ofNat n=>unfold Lo;simp only [Int.ofNat_eq_natCast,Int.negSucc_eq,true_iff];omega
    | negSucc n=>unfold Lo;simp only [Nat.blt_eq,Int.negSucc_eq];omega
private lemma PR (a b:ℤ):M9 a b=max a b:=by
  unfold M9
  cases h:M8 a b
  . have hgt:¬(a<=b):=fun hle=>Bool.false_ne_true (h.symm.trans ((Qv a b).mpr hle))
    dsimp only;exact (max_eq_left (by omega)).symm
  . dsimp only;exact (max_eq_right ((Qv a b).mp h)).symm
private def Md (c:AX2) (dh1 dh2:ℤ) (K5 K8:Bool) (ABL:ℤ)
    (AbZ AEx DoW CRs:ℕ):ℤ:=
  let cZ:=Int.ofNat (Nat.mul AbZ CRs)
  let cgZ:=Int.ofNat (Nat.mul DoW AEx)
  let uZ:=Int.ofNat (Nat.mul AEx CRs)
  let wYZ:=Int.ofNat wY
  Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add
    (Int.neg (Int.mul (Int.mul (Int.ofNat c.ua) (Int.ofNat A)) uZ))
    (Int.mul (Int.ofNat c.vg) (Int.mul cgZ wYZ)))
    (Int.mul (Int.ofNat c.vh1) (Int.add (Int.mul (Int.sub (Int.sub cZ uZ) cgZ) wYZ) uZ)))
    (Int.mul (Int.ofNat c.vh2) (Int.add (Int.mul (Int.sub (Int.sub cZ (Int.mul 2 uZ)) cgZ) wYZ) (Int.mul 2 uZ))))
    (Int.mul (Int.ofNat c.BGe) (Int.mul (Int.sub cgZ (Int.mul (Int.ofNat c.dg) uZ)) wYZ)))
    (Int.mul (Int.ofNat c.BF8) (Int.add (Int.mul (Int.sub (Int.sub cZ (Int.mul (Int.add 1 dh1) uZ)) cgZ) wYZ) uZ)))
    (Int.mul (Int.ofNat c.BHF) (Int.add (Int.mul (Int.sub (Int.sub cZ (Int.mul (Int.add 2 dh2) uZ)) cgZ) wYZ) (Int.mul 2 uZ))))
    (@Bool.casesOn (fun _=>ℤ) K5 0
      (Int.mul (Int.ofNat c.vrh)
        (Int.add (Int.mul (Int.sub (Int.add (Int.mul dh2 (Int.sub (Int.sub cZ uZ) cgZ))
                                           (Int.mul dh1 (Int.sub (Int.sub cZ (Int.mul 2 uZ)) cgZ)))
                                  (Int.mul (Int.mul dh1 dh2) uZ)) wYZ)
                 (Int.mul (Int.add dh2 (Int.mul 2 dh1)) uZ)))))
    (@Bool.casesOn (fun _=>ℤ) c.APQ 0
      (Int.mul (Int.ofNat c.AuP)
        (Int.mul (Int.add (Int.mul (Int.ofNat c.dg) (Int.sub cZ (Int.mul ABL uZ)))
                          (Int.mul ABL cgZ)) wYZ))))
    (@Bool.casesOn (fun _=>ℤ) K8 0
      (Int.mul (Int.ofNat c.BGd) (Int.add (Int.mul (Int.sub (Int.sub cZ (Int.mul 4 uZ)) cgZ) wYZ) uZ)))
private def Nr (c:AX2) (dh1 dh2:ℤ) (K5 K8:Bool) (ABL ALb:ℤ)
    (AbZ AEx cgHiN K2:ℕ):Bool:=
  let Uh:=Int.mul (Md c dh1 dh2 K5 K8 ABL AbZ AEx c.dg 1) (Int.ofNat K2)
  let MN:=Md c dh1 dh2 K5 K8 ABL AbZ AEx cgHiN K2
  let K9:=M9 Uh MN
  let uZ:=Int.ofNat (Nat.mul AEx K2)
  @Bool.casesOn (fun _=>Bool) (Nat.beq c.m 0)
    (let W:=Nat.sub (Nat.mul (Nat.mul 2 A) c.m) 1
     let scale:=Int.ofNat (Nat.mul (Nat.mul 8 wY) AEx)
     let EH8:=Int.ofNat (Nat.mul (Nat.mul 8 wY) (Nat.mul AEx AEx))
     let ec:=Mx wY W c.s
     let dZ:=Int.ofNat AEx
     let sh:=N4 wY W (Nat.sub c.s 2) (Int.sub (Int.mul (Int.ofNat W) dZ) (Int.mul (Int.ofNat AbZ) (Int.ofNat wY))) dZ
     let vN:=Int.sub (Int.mul (Int.ofNat ec) EH8) (M9 EH8 sh)
     let MM:=Int.sub (Int.mul (Int.add (Int.mul (Int.mul c.Arw (Int.ofNat N)) uZ) (Int.mul K9 ALb)) scale)
                           (Int.mul (Int.mul (Int.ofNat c.vx) vN) (Int.ofNat K2))
     let D:=Int.mul (Int.mul (Int.mul (Int.ofNat N) ALb) scale) uZ
     Lo (Int.mul MM (Int.ofNat c.AYm))
            (Int.neg (Int.mul (Int.mul (Int.ofNat c.vx) (Int.ofNat c.Agy)) D)))
    (Lo (Int.add (Int.mul (Int.mul c.Arw (Int.ofNat N)) uZ) K9) 0)
theorem LEx (c:AX2) (AbZ AEx cgHiN K2:ℕ)
    (hcD:0<AEx) (Hrw:0<K2) (DIi:c.m=0 \/0<c.AYm):
    let dh2:ℕ:=c.d2 -c.dg
    let dh1:ℕ:=c.d1 -c.dg
    let K5:Bool:=@Bool.casesOn (fun _=>Bool) (Nat.ble 1 dh1) false (Nat.ble 2 dh2)
    let K8:Bool:=Nat.beq c.mode 2
    let ABL:ℕ:=@Bool.casesOn (fun _=>ℕ) (Nat.beq c.mode 3) c.AGg (Nat.sub c.AGg 1)
    let ALb:ℤ:=Int.ofNat (@Bool.casesOn (fun _=>ℕ) (Nat.beq c.m 0) (Nat.mul c.m c.m) 1)
    Nr c (Int.ofNat dh1) (Int.ofNat dh2) K5 K8 (Int.ofNat ABL) ALb AbZ AEx cgHiN K2=true ->
    F9Q c AbZ AEx c.dg 1=true/\ F9Q c AbZ AEx cgHiN K2=true:=by
  intro dh2 dh1 K5 K8 ABL ALb hp
  have Pq:K5=decide (1<=c.d1 -c.dg/\ 2<=c.d2 -c.dg):=by
    dsimp only [K5,dh1,dh2]
    cases h1:Nat.ble 1 (c.d1 -c.dg)<;>cases h2:Nat.ble 2 (c.d2 -c.dg)
    . have a:=LR h1;simp [show ¬(1<=c.d1 -c.dg/\ 2<=c.d2 -c.dg) by omega]
    . have a:=LR h1;simp [show ¬(1<=c.d1 -c.dg/\ 2<=c.d2 -c.dg) by omega]
    . have b:=LR h2;simp [show ¬(1<=c.d1 -c.dg/\ 2<=c.d2 -c.dg) by omega]
    . have a:=Nat.ble_eq.mp h1;have b:=Nat.ble_eq.mp h2;simp [show 1<=c.d1 -c.dg/\ 2<=c.d2 -c.dg by omega]
  have Q0:(Int.ofNat ABL)=if (c.mode==3)=true then ((c.AGg -1:ℕ):ℤ) else (c.AGg:ℤ):=by
    dsimp only [ABL];cases h:Nat.beq c.mode 3
    . change (c.AGg:ℤ)=if (Nat.beq c.mode 3)=true then _ else _;rw [h];rfl
    . change ((c.AGg -1:ℕ):ℤ)=if (Nat.beq c.mode 3)=true then _ else _;rw [h];rfl
  have O0:ALb=if (c.m==0)=true then 1 else (c.m:ℤ)*(c.m:ℤ):=by
    dsimp only [ALb];cases h:Nat.beq c.m 0
    . change ((c.m*c.m:ℕ):ℤ)=if (Nat.beq c.m 0)=true then 1 else _;rw [h];simp
    . change (1:ℤ)=if (Nat.beq c.m 0)=true then 1 else _;rw [h];rfl
  have Nt:∀ L9 cgD:ℕ,
      Md c (Int.ofNat dh1) (Int.ofNat dh2) K5 K8 (Int.ofNat ABL) AbZ AEx L9 cgD=
      (-(c.ua:ℤ)*(A:ℤ)*((AEx:ℤ)*(cgD:ℤ))+
       (c.vg:ℤ)*(((L9:ℤ)*(AEx:ℤ))*(wY:ℤ))+
       (c.vh1:ℤ)*((((AbZ:ℤ)*(cgD:ℤ)) -((AEx:ℤ)*(cgD:ℤ)) -((L9:ℤ)*(AEx:ℤ)))*(wY:ℤ)+((AEx:ℤ)*(cgD:ℤ)))+
       (c.vh2:ℤ)*((((AbZ:ℤ)*(cgD:ℤ)) -2*((AEx:ℤ)*(cgD:ℤ)) -((L9:ℤ)*(AEx:ℤ)))*(wY:ℤ)+2*((AEx:ℤ)*(cgD:ℤ)))+
       (c.BGe:ℤ)*((((L9:ℤ)*(AEx:ℤ)) -(c.dg:ℤ)*((AEx:ℤ)*(cgD:ℤ)))*(wY:ℤ))+
       (c.BF8:ℤ)*((((AbZ:ℤ)*(cgD:ℤ)) -(1+((c.d1 -c.dg:ℕ):ℤ))*((AEx:ℤ)*(cgD:ℤ)) -((L9:ℤ)*(AEx:ℤ)))*(wY:ℤ)+((AEx:ℤ)*(cgD:ℤ)))+
       (c.BHF:ℤ)*((((AbZ:ℤ)*(cgD:ℤ)) -(2+((c.d2 -c.dg:ℕ):ℤ))*((AEx:ℤ)*(cgD:ℤ)) -((L9:ℤ)*(AEx:ℤ)))*(wY:ℤ)+2*((AEx:ℤ)*(cgD:ℤ)))+
       (if 1<=c.d1 -c.dg/\ 2<=c.d2 -c.dg then
         (c.vrh:ℤ)*((((c.d2 -c.dg:ℕ):ℤ)*(((AbZ:ℤ)*(cgD:ℤ)) -((AEx:ℤ)*(cgD:ℤ)) -((L9:ℤ)*(AEx:ℤ)))+
           ((c.d1 -c.dg:ℕ):ℤ)*(((AbZ:ℤ)*(cgD:ℤ)) -2*((AEx:ℤ)*(cgD:ℤ)) -((L9:ℤ)*(AEx:ℤ))) -
           ((c.d1 -c.dg:ℕ):ℤ)*((c.d2 -c.dg:ℕ):ℤ)*((AEx:ℤ)*(cgD:ℤ)))*(wY:ℤ)+
          (((c.d2 -c.dg:ℕ):ℤ)+2*((c.d1 -c.dg:ℕ):ℤ))*((AEx:ℤ)*(cgD:ℤ))) else 0)+
       (if c.APQ=true then
         (c.AuP:ℤ)*(((c.dg:ℤ)*(((AbZ:ℤ)*(cgD:ℤ)) -(if (c.mode==3)=true then ((c.AGg -1:ℕ):ℤ) else (c.AGg:ℤ))*((AEx:ℤ)*(cgD:ℤ)))+
           (if (c.mode==3)=true then ((c.AGg -1:ℕ):ℤ) else (c.AGg:ℤ))*((L9:ℤ)*(AEx:ℤ)))*(wY:ℤ)) else 0)+
       (if (c.mode==2)=true then
         (c.BGd:ℤ)*((((AbZ:ℤ)*(cgD:ℤ)) -4*((AEx:ℤ)*(cgD:ℤ)) -((L9:ℤ)*(AEx:ℤ)))*(wY:ℤ)+((AEx:ℤ)*(cgD:ℤ))) else 0)):=by
    intro L9 cgD
    unfold Md
    dsimp only
    rw [Pq,Q0]
    have Q3:∀ (b:Bool) (x:ℤ),@Bool.rec (fun _=>ℤ) 0 x b=if b=true then x else 0:=by
      intro b x;cases b<;>rfl
    rw [Q3,Q3,Q3]
    simp only [decide_eq_true_eq]
    have hmul:∀ a b:ℕ,(Int.ofNat (a.mul b))=(a:ℤ)*(b:ℤ):=fun a b=>by
      change ((a*b:ℕ):ℤ)=_;push_cast;rfl
    have Aum:∀ a b c:ℤ,((a.mul b).mul c).neg= -a*b*c:=fun a b c=>by
      change -((a*b)*c)=_;ring
    simp only [hmul,Aum,Int.ofNat_eq_natCast]
    rfl
  unfold Nr at hp
  set linA0:=Md c (Int.ofNat dh1) (Int.ofNat dh2) K5 K8 (Int.ofNat ABL) AbZ AEx c.dg 1
  set MN:=Md c (Int.ofNat dh1) (Int.ofNat dh2) K5 K8 (Int.ofNat ABL) AbZ AEx cgHiN K2
  set K9:=M9 (linA0*(K2:ℤ)) MN
  have Uc:linA0*(K2:ℤ)<=K9:=by dsimp only [K9];rw [PR];exact le_max_left _ _
  have Hr4:MN<=K9:=by dsimp only [K9];rw [PR];exact le_max_right _ _
  have Ur:(0:ℤ)<(K2:ℤ):=by exact_mod_cast Hrw
  by_cases hm0:c.m=0
  . have hmb:Nat.beq c.m 0=true:=by rw [hm0];rfl
    change (@Bool.casesOn (fun _=>Bool) (Nat.beq c.m 0) _
      (Lo (c.Arw*(N:ℤ)*((AEx*K2:ℕ):ℤ)+K9) 0))=true at hp
    rw [hmb] at hp
    have hlt:=(RK _ _).mp hp
    push_cast at hlt
    constructor<;>(unfold F9Q;dsimp only;rw [show (c.m==0)=true from hmb];simp only [↓reduceIte,decide_eq_true_eq])
    . rw [<-Nt c.dg 1]
      have h1:(c.Arw*(N:ℤ)*((AEx:ℤ)*(1:ℕ))+linA0)*(K2:ℤ)<0:=by
        have:(c.Arw*(N:ℤ)*((AEx:ℤ)*(1:ℕ))+linA0)*(K2:ℤ)=
            c.Arw*(N:ℤ)*((AEx:ℤ)*(K2:ℤ))+linA0*(K2:ℤ):=by ring
        linarith
      nlinarith
    . rw [<-Nt cgHiN K2]
      linarith
  . have hmb:Nat.beq c.m 0=false:=K7 hm0
    have Ut:(0:ℤ)<(c.AYm:ℤ):=by
      rcases DIi with h0 | hp';exact absurd h0 hm0;exact_mod_cast hp'
    have Uv:(0:ℤ)<ALb:=by
      rw [O0,show (c.m==0)=false from hmb];simp only [Bool.false_eq_true,↓reduceIte]
      have:(0:ℤ)<(c.m:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero hm0
      positivity
    have Us:(0:ℤ)<8*(wY:ℤ)*(AEx:ℤ):=by
      have hw:(0:ℤ)<(wY:ℤ):=by decide
      have hc:(0:ℤ)<(AEx:ℤ):=by exact_mod_cast hcD
      positivity
    change (@Bool.casesOn (fun _=>Bool) (Nat.beq c.m 0) _ _)=true at hp
    rw [hmb] at hp
    have hlt:=(RK _ _).mp hp
    have Tu:
        ((Mx wY (2*A*c.m -1) c.s:ℕ):ℤ)*((8*wY*(AEx*AEx):ℕ):ℤ) -
          M9 ((8*wY*(AEx*AEx):ℕ):ℤ)
            (N4 wY (2*A*c.m -1) (c.s -2)
              (((2*A*c.m -1:ℕ):ℤ)*(AEx:ℤ) -(AbZ:ℤ)*(wY:ℤ)) (AEx:ℤ))=
        CRM 2 c.m c.s (AbZ:ℤ) (AEx:ℤ):=by
      unfold CRM PL
      simp only [↓reduceIte,Sm,T4,PR]
      push_cast;ring_nf
    have F1r:
        (((c.Arw*(N:ℤ)*((AEx*K2:ℕ):ℤ)+K9*ALb)*((8*wY*AEx:ℕ):ℤ) -
          (c.vx:ℤ)*
            (((Mx wY (2*A*c.m -1) c.s:ℕ):ℤ)*((8*wY*(AEx*AEx):ℕ):ℤ) -
              M9 ((8*wY*(AEx*AEx):ℕ):ℤ)
                (N4 wY (2*A*c.m -1) (c.s -2)
                  (((2*A*c.m -1:ℕ):ℤ)*(AEx:ℤ) -(AbZ:ℤ)*(wY:ℤ)) (AEx:ℤ)))*
            (K2:ℤ))*(c.AYm:ℤ))<
        -((c.vx:ℤ)*(c.Agy:ℤ)*((N:ℤ)*ALb*((8*wY*AEx:ℕ):ℤ)*((AEx*K2:ℕ):ℤ))):=hlt
    rw [Tu] at F1r
    have Hr5:
        (((c.Arw*(N:ℤ)*((AEx:ℤ)*(K2:ℤ))+K9*ALb)*(8*(wY:ℤ)*(AEx:ℤ)) -
          (c.vx:ℤ)*CRM 2 c.m c.s (AbZ:ℤ) (AEx:ℤ)*(K2:ℤ))*(c.AYm:ℤ))<
        -((c.vx:ℤ)*(c.Agy:ℤ)*((N:ℤ)*ALb*(8*(wY:ℤ)*(AEx:ℤ))*((AEx:ℤ)*(K2:ℤ)))):=by
      simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using F1r
    have Qn:(c.m:ℤ)*(c.m:ℤ)=ALb:=by
      rw [O0,show (c.m==0)=false from hmb];rfl
    constructor<;>(unfold F9Q;dsimp only;rw [show (c.m==0)=false from hmb];simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq])
    . rw [<-Nt c.dg 1,Qn]
      have Py:0<ALb*(8*(wY:ℤ)*(AEx:ℤ))*(c.AYm:ℤ):=by positivity
      have hmul:
          (((c.Arw*(N:ℤ)*((AEx:ℤ)*(1:ℕ))+linA0*ALb)*(8*(wY:ℤ)*(AEx:ℤ)) -
            (c.vx:ℤ)*CRM 2 c.m c.s (AbZ:ℤ) (AEx:ℤ)*(1:ℕ))*(c.AYm:ℤ))*(K2:ℤ)<
          (-((c.vx:ℤ)*(c.Agy:ℤ)*((N:ℤ)*ALb*(8*(wY:ℤ)*(AEx:ℤ))*((AEx:ℤ)*(1:ℕ)))))*(K2:ℤ):=by
        have A96:linA0*(K2:ℤ)*(ALb*(8*(wY:ℤ)*(AEx:ℤ))*(c.AYm:ℤ))<=
            K9*(ALb*(8*(wY:ℤ)*(AEx:ℤ))*(c.AYm:ℤ)):=
          mul_le_mul_of_nonneg_right Uc Py.le
        have V1:
            (((c.Arw*(N:ℤ)*((AEx:ℤ)*(1:ℕ))+linA0*ALb)*(8*(wY:ℤ)*(AEx:ℤ)) -
              (c.vx:ℤ)*CRM 2 c.m c.s (AbZ:ℤ) (AEx:ℤ)*(1:ℕ))*(c.AYm:ℤ))*(K2:ℤ) -
            (((c.Arw*(N:ℤ)*((AEx:ℤ)*(K2:ℤ))+K9*ALb)*(8*(wY:ℤ)*(AEx:ℤ)) -
              (c.vx:ℤ)*CRM 2 c.m c.s (AbZ:ℤ) (AEx:ℤ)*(K2:ℤ))*(c.AYm:ℤ))=
            (linA0*(K2:ℤ) -K9)*(ALb*(8*(wY:ℤ)*(AEx:ℤ))*(c.AYm:ℤ)):=by push_cast;ring
        have V2:
            (-((c.vx:ℤ)*(c.Agy:ℤ)*((N:ℤ)*ALb*(8*(wY:ℤ)*(AEx:ℤ))*((AEx:ℤ)*(1:ℕ)))))*(K2:ℤ)=
            -((c.vx:ℤ)*(c.Agy:ℤ)*((N:ℤ)*ALb*(8*(wY:ℤ)*(AEx:ℤ))*((AEx:ℤ)*(K2:ℤ)))):=by push_cast;ring
        linarith
      nlinarith
    . rw [<-Nt cgHiN K2,Qn]
      have Py:0<ALb*(8*(wY:ℤ)*(AEx:ℤ))*(c.AYm:ℤ):=by positivity
      have A96:MN*(ALb*(8*(wY:ℤ)*(AEx:ℤ))*(c.AYm:ℤ))<=
          K9*(ALb*(8*(wY:ℤ)*(AEx:ℤ))*(c.AYm:ℤ)):=
        mul_le_mul_of_nonneg_right Hr4 Py.le
      have hid:
          (((c.Arw*(N:ℤ)*((AEx:ℤ)*(K2:ℤ))+MN*ALb)*(8*(wY:ℤ)*(AEx:ℤ)) -
            (c.vx:ℤ)*CRM 2 c.m c.s (AbZ:ℤ) (AEx:ℤ)*(K2:ℤ))*(c.AYm:ℤ)) -
          (((c.Arw*(N:ℤ)*((AEx:ℤ)*(K2:ℤ))+K9*ALb)*(8*(wY:ℤ)*(AEx:ℤ)) -
            (c.vx:ℤ)*CRM 2 c.m c.s (AbZ:ℤ) (AEx:ℤ)*(K2:ℤ))*(c.AYm:ℤ))=
          (MN -K9)*(ALb*(8*(wY:ℤ)*(AEx:ℤ))*(c.AYm:ℤ)):=by ring
      linarith
noncomputable def G1E (c:AX2):Bool:=
 if c.ANo==0 || c.AGM==0 || c.dg==0 || c.dg>c.d1 || c.dg>c.d2 then false
 else if !decide ((c.AP8:ℤ)*(c.AGM:ℤ)<(c.AIs:ℤ)*(c.ANo:ℤ)) then false
 else if c.dg % 2 !=0 then false
 else if c.APQ && (if c.mode==3 then c.AGg<=1 else c.AGg==0) then false
 else if c.mode==3 && (!c.APQ || c.AGg==0 || (c.AGg-1) % 2 !=0) then false
 else if c.m==0 && c.vx !=0 then false
 else if c.m !=0 && (c.s<2 || c.vx==0 || c.Agy==0 || c.AYm==0) then false
 else if decide (c.Arw<0) then false
 else
  let dh2:ℕ:=c.d2-c.dg
  let dh1:ℕ:=c.d1-c.dg
  let K5:Bool:=decide (1<=dh1/\2<=dh2)
  let K8:Bool:=(c.mode==2)
  let ABL:ℕ:=if c.mode==3 then c.AGg-1 else c.AGg
  let K0:ℕ:=max (if c.APQ then c.AGg else 0) (max c.d1 c.d2)+3
  let Bo5:ℕ:=if c.m==0 then 1 else c.m*c.m
  let ALb:ℤ:=(Bo5:ℤ)
  let MZ:ℤ:=ujd 2 c.m c.s K0-ujd 2 c.m c.s (K0-1)
  let T9:Bool:=
   (c.vx:ℤ)*MZ<=
    (2*(c.BF8:ℤ)+2*(c.BHF:ℤ)+
     (if K5 then 2*((dh1:ℤ)+(dh2:ℤ))*(c.vrh:ℤ) else 0)+
     (if c.APQ then 2*(c.dg:ℤ)*(c.AuP:ℤ) else 0)+
     (if K8 then 2*(c.BGd:ℤ) else 0))*ALb
  let TH:Bool:=
   (c.vx:ℤ)*MZ<=
    (2*(c.BGe:ℤ)+
     (if c.APQ then 2*((c.dg:ℤ)+(ABL:ℤ))*(c.AuP:ℤ) else 0))*ALb
  let N9:Bool:=Pe c
  let CjG:ℕ:=max (2+dh2) (1+dh1)
  let cgHiPair (AbZ AEx:ℕ):ℕ × ℕ:=
   let den:=wY*AEx
   let lhs:=wY*AbZ+2*AEx
   let rhs:=(c.dg+CjG)*den
   if lhs<=rhs then (c.dg,1)
   else (lhs-CjG*den,den)
  let (cgLoHiN,cgLoHiD):=cgHiPair c.AP8 c.ANo
  let (cgHiHiN,cgHiHiD):=cgHiPair c.AIs c.AGM
  let Rh:Bool:=@Bool.casesOn (fun _=>Bool) (Nat.ble 1 dh1) false (Nat.ble 2 dh2)
  let QL:ℕ:=@Bool.casesOn (fun _=>ℕ) (Nat.beq c.mode 3) c.AGg (Nat.sub c.AGg 1)
  let S3:ℤ:=Int.ofNat (@Bool.casesOn (fun _=>ℕ) (Nat.beq c.m 0) (Nat.mul c.m c.m) 1)
  let N6:Bool:=
   Nr c (Int.ofNat dh1) (Int.ofNat dh2) Rh (Nat.beq c.mode 2) (Int.ofNat QL) S3 c.AP8 c.ANo cgLoHiN cgLoHiD &&
   Nr c (Int.ofNat dh1) (Int.ofNat dh2) Rh (Nat.beq c.mode 2) (Int.ofNat QL) S3 c.AIs c.AGM cgHiHiN cgHiHiD
  let N5:Bool:=
   if c.m==0 then true
   else Cwu 2 c.m c.s c.AIs c.AGM c.Agy c.AYm 1
  T9 && TH && N9 && N6 && N5
