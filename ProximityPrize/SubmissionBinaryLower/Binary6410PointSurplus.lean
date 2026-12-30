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
def vquotLbQ (d m s:ℕ)(c:ℚ):ℚ:=
 if pointEnabled d m s then
  let W:=2*A*m-1
  ((udw wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-c*wY))/((N:ℚ)*m*m)
 else uwN.vquotLbQ (2*A*m-1) d m s c
def vquotNum (d m s:ℕ)(b a:ℤ):ℤ:=
 if pointEnabled d m s then
  let W:=2*A*m-1
  (uz0.exactCount wY W s:ℤ)*(8*(wY:ℤ)*a*a)-
   max (8*(wY:ℤ)*a*a) (uz0.sharp wY W (s-d) ((W:ℤ)*a-b*wY) a)
 else
  let W:=2*A*m-1
  (uz0.exactCount wY W s:ℤ)*(8*(wY:ℤ)*a*a)-
   udo.uAP9 wY (s-d) ((W:ℤ)*a-b*wY) a
lemma u9G (d m s:ℕ)(j:0< m) {a b c:ℚ}(h:a<= c)(g:c<= b)(i:a< b):
  let t:=(c-a)/(b-a)
  (1-t)*vquotLbQ d m s a+t*vquotLbQ d m s b<=vquotLbQ d m s c:=by
 intro t;unfold vquotLbQ;split_ifs
 .let W:=2*A*m-1
  let D:ℚ:=(N:ℚ)*m*m;have x:(0:ℚ)< N:=by decide
  have w:(0:ℚ)< m:=by exact_mod_cast j
  have k:0< D:=by dsimp[D];positivity
  have e:0< b-a:=sub_pos.mpr i;have n:0<= t:=div_nonneg (sub_nonneg.mpr h) e.le;have o:t<=1:=(div_le_one e).mpr (sub_le_sub_right g a);have q:c=(1-t)*a+t*b:=by dsimp[t];field_simp[e.ne'];ring
  have p:((W:ℚ)-c*wY)=(1-t)*((W:ℚ)-a*wY)+t*((W:ℚ)-b*wY):=by
   rw[q];ring
  have f:=uACb wY W (s-d) ((W:ℚ)-a*wY) ((W:ℚ)-b*wY) t n o;rw[<-p] at f
  change (1-t)*(((udw wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-a*wY))/D)+
   t*(((udw wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-b*wY))/D)<=_
  rw[show ∀ v l r:ℚ,(1-t)*((v-l)/D)+t*((v-r)/D)=(v-((1-t)*l+t*r))/D from
   fun _ _ _=> by ring]
  exact div_le_div_of_nonneg_right (sub_le_sub_left f _) k.le
 .exact uwN.u9G _ d m s j h g i
lemma uAQA (d m s WF:ℕ)(g:0< m)(a:WF<=2*A*m-1)
  {c:ℚ}(b:c*wY<= WF):
  vquotLbQ d m s c <=
   ((udw wY (2*A*m-1) s-udw wY (2*A*m-1-WF) (s-d):ℕ):ℚ)/
    ((N:ℚ)*m*m):=by
 unfold vquotLbQ;split_ifs
 .let W:=2*A*m-1
  have sub_le:((W-WF:ℕ):ℚ)<=(W:ℚ)-c*wY:=by rw[Nat.cast_sub a];linarith only[b]
  have f:=uACc wY W (W-WF) (s-d) ((W:ℚ)-c*wY) (by decide) (Nat.sub_le _ _) sub_le
  have e:(udw wY W s:ℚ)-(udw wY (W-WF) (s-d):ℚ) <=
    ((udw wY W s-udw wY (W-WF) (s-d):ℕ):ℚ):=by
   by_cases h:udw wY (W-WF) (s-d)<= udw wY W s
   .rw[Nat.cast_sub h]
   .rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)
  exact div_le_div_of_nonneg_right ((sub_le_sub_left (f.trans (le_max_right (1:ℚ) _)) _).trans e) (by positivity)
 .have h:=uwN.uAQA _ d m s WF g a b
  exact h.trans (div_le_div_of_nonneg_right (by
   by_cases h:udw wY (2*A*m-1-WF) (s-d)<=udw wY (2*A*m-1) s
   .rw[Nat.cast_sub h]
   .rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)) (by positivity))
lemma uAnP (d m s:ℕ)(i:0< m)(b a:ℤ)(c:0< a):
  (vquotNum d m s b a:ℚ)/(udo.vquotDen m a:ℚ)=
   vquotLbQ d m s ((b:ℚ)/a):=by
 unfold vquotNum vquotLbQ;simp only[uz0.uAEt,uz0.sharp_eq wY _ _ _ _ (by decide) c]
 split_ifs
 .unfold udo.vquotDen
  let W:=2*A*m-1;have e:(0:ℚ)< a:=by exact_mod_cast c
  have h:(0:ℚ)< wY:=by decide
  have g:(0:ℚ)< N:=by decide
  have mm:(0:ℚ)< m:=by exact_mod_cast i
  have f:(W:ℚ)-(b:ℚ)/a*wY =
    ((((W:ℤ)*a-b*wY:ℤ):ℚ))/a:=by
   push_cast
   field_simp[e.ne']
  change _=((udw wY W s:ℚ)-upperSafe wY W (s-d) ((W:ℚ)-(b:ℚ)/a*wY))/_;rw[f,<-uACa wY W (s-d) _ a (by decide) c]
  unfold u5v
  push_cast
  field_simp[e.ne',h.ne',g.ne',mm.ne'];ring
 .unfold udo.vquotDen uwN.vquotLbQ
  let W:=2*A*m-1;have e:(0:ℚ)< a:=by exact_mod_cast c
  have h:(0:ℚ)< wY:=by decide
  have g:(0:ℚ)< N:=by decide
  have mm:(0:ℚ)< m:=by exact_mod_cast i
  have f:(W:ℚ)-(b:ℚ)/a*wY =
    ((((W:ℤ)*a-b*wY:ℤ):ℚ))/a:=by
   push_cast
   field_simp[e.ne']
  change _=((udw wY W s:ℚ)-uqX wY ((W:ℚ)-(b:ℚ)/a*wY) (s-d))/_;rw[f,<-udo.uBP4 wY (s-d) (by decide) _ _ c]
  push_cast
  field_simp[e.ne',h.ne',g.ne',mm.ne'];ring
lemma uBP6 (d m s W_F:ℕ)(e:0 < m)
  {c:ℚ}(i:c*(wY:ℚ)<=(W_F:ℚ)):
  vquotLbQ d m s c <=
   ((udw wY (2*A*m-1) s-udw wY (2*A*m-1-W_F) (s-d):ℕ):ℚ) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
 by_cases h:W_F<=2*A*m-1
 .exact uAQA d m s W_F e h i
 .have g:2*A*m-1-W_F=0:=by omega
  rw[g,u9F wY (s-d) (by norm_num[wY])]
  have b:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
   have hN:(0:ℚ)<(N:ℚ):=by norm_num[N]
   have j:(0:ℚ)<(m:ℚ):=by exact_mod_cast e
   positivity
  have f:(1:ℚ)<=uqX wY (((2*A*m-1:ℕ):ℚ)-c*(wY:ℚ)) (s-d):=
   uCcc wY _ (s-d) (by norm_num[wY])
  have a:1<=udw wY (2*A*m-1) s:=by
   have:=uACd wY s (by norm_num[wY]) (Nat.zero_le (2*A*m-1))
   rwa[u9F wY s (by norm_num[wY])] at this
  unfold vquotLbQ;split_ifs
  .apply div_le_div_of_nonneg_right _ b.le
   rw[Nat.cast_sub a,Nat.cast_one];unfold u1Q.upperSafe
   linarith only[le_max_left (1:ℚ)
    (u1Q.upper wY (2*A*m-1) (s-d) (((2*A*m-1:ℕ):ℚ)-c*wY))]
  .unfold uwN.vquotLbQ
   apply div_le_div_of_nonneg_right _ b.le;rw[Nat.cast_sub a,Nat.cast_one];linarith only[f]
def interpolationWeight (m:ℕ):ℕ:=2*A*m-1
def resultantDegree (d m s b a:ℕ):ℕ:=
 (d*interpolationWeight m+s*(ceilDivNat (b*wY) a-d*(wY-1)))/wY
def u8m (d:ℕ):ℕ:=if d=1 then 468 else 195
def uAnN (w W s:ℕ) : ℕ:=uz0.exactCount w W s
lemma uD06 (w W s:ℕ) : uAnN w W s = udw w W s :=
 uz0.uAEt w W s
def uASN (r u v m a b:ℕ) : ℕ :=
 ceilDivNat ((r*u*N+v)*b) (N*m*m*a) + 1
lemma uBW9 (r u v m a b:ℕ)(k : 0 < m)(i : 0 < a)(j : 0 < b) :
 ((r:ℚ)*u+(v:ℚ)/N)/((m:ℚ)*m*((a:ℚ)/b)) + 1 <= (uASN r u v m a b:ℚ):=by
 have g : 0 < N:=by decide
 have f : 0 < N*m*m*a:=by positivity
 have d (x y:ℕ) (hy : 0 < y) : x <= ceilDivNat x y * y:=by
  unfold ceilDivNat;have n:=Nat.mod_lt (x+y-1) hy;have l:=Nat.mod_add_div (x+y-1) y;rw[Nat.mul_comm ((x+y-1)/y)];omega
 have h:=d ((r*u*N+v)*b) _ f;let c:=ceilDivNat ((r*u*N+v)*b) (N*m*m*a)
 have e : ((r:ℚ)*u*N+v)*b <= (c:ℚ)*((N:ℚ)*m*m*a):=by
  exact_mod_cast h
 unfold uASN;rw[Nat.cast_add,Nat.cast_one];refine add_le_add ?_ le_rfl;change ((r:ℚ)*u+(v:ℚ)/N)/((m:ℚ)*m*((a:ℚ)/b)) <= (c:ℚ);have o : (0:ℚ)<N:=by exact_mod_cast g
 have s : (0:ℚ)<m:=by exact_mod_cast k
 have p : (0:ℚ)<a:=by exact_mod_cast i
 have q : (0:ℚ)<b:=by exact_mod_cast j
 field_simp;linarith only[e]
lemma uBXA (r u q x v m a b:ℕ)(e : 0 < m)(c : 0 < a)(d : 0 < b) :
 ((r:ℚ)*u+(q:ℚ)*x*v/N)/((m:ℚ)*m*((a:ℚ)/b)) + 1 <= (uASN r u (q*x*v) m a b:ℚ):=by have h:=uBW9 r u (q*x*v) m a b e c d;simpa only[Nat.cast_mul] using h
def auxiliaryHeight (d m s cHiNum cHiDen δNum δDen q:ℕ):ℕ:=
 let W:=interpolationWeight m;let V:=uAnN wY W s - uAnN wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d)
 max ((u8m d)+q*(W/wY))
  (uASN (uun m (s-d)) (u8m d) (q*(W/wY)*V) m δNum δDen)
def priceLimit (d:ℕ):ℕ:=
 if d=1 then 0x10a741a46277adf8 else 0x7ce6633894116000
def u2i (q B H:ℕ) : ℕ :=
 ((2*B-1)*H+q*1048576*B)*428085+
  1048577*(q*B+H*(1+2097149*(2*B-1)+2*(B-2097151)))
lemma uAkb (q B H L:ℕ)(c : 0 < B)(h:u2i q B H <= L*428085) :
 urM.uhQ q B H <= (L:ℚ):=by
 have a : (u2i q B H:ℚ) <= ((L*428085:ℕ) : ℚ):=by exact_mod_cast h
 have b : 1 <= 2*B:=by omega
 unfold u2i at a
 push_cast [Nat.cast_sub b] at a
 change (2*(B:ℚ)-1)*(H:ℚ) + (((1048577:ℕ):ℚ)/((428085:ℕ):ℚ)) *
     ((q:ℚ)*(B:ℚ)+(H:ℚ)*(1+(2*((1048575:ℕ):ℚ)-1)*(2*(B:ℚ)-1)+
       2*((B-2097151:ℕ):ℚ))) + (q:ℚ)*((1048576:ℕ):ℚ)*(B:ℚ) <= (L:ℚ)
 simp only[Nat.cast_ofNat];linarith only[a]
def checkPrice (d m s cHiNum cHiDen δNum δDen q:ℕ):Bool:=
 let H:=d*auxiliaryHeight d m s cHiNum cHiDen δNum δDen q+s*(u8m d);let B:=resultantDegree d m s cHiNum cHiDen;decide (0 < B /\ H <= priceLimit d /\ u2i q B H <= priceLimit d*428085 /\ B<=1_500_000_000_000)
lemma uAri {d m s cHiNum cHiDen δNum δDen q:ℕ}(a:checkPrice d m s cHiNum cHiDen δNum δDen q=true) :
 let H:=d*auxiliaryHeight d m s cHiNum cHiDen δNum δDen q+s*(u8m d)
 let B:=resultantDegree d m s cHiNum cHiDen
 max (H:ℚ) (urM.uhQ q B H) <= (priceLimit d:ℚ)/\B<=1_500_000_000_000:=by unfold checkPrice at a;obtain ⟨pos,ht,hp,deg⟩:=of_decide_eq_true a;exact ⟨max_le (Nat.cast_le.mpr ht) (uAkb _ _ _ _ pos hp),deg⟩
def uASZ (c:T1Cert)(k j:ℕ):Bool:=
 let g:ℕ:=max c.d0Eff (c.d1+1);let h:Bool:=decide (2<=c.d1);let f:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ);let b:ℤ:=(k:ℤ);let a:ℤ:=(j:ℤ)
 let d:ℤ:=
  -(c.ua:ℤ)*(A:ℤ)*a +
  (c.vf1:ℤ)*((b-a)*(wY:ℤ)+a) +
  (c.vlc1:ℤ)*((b-(1+(c.d1:ℤ))*a)*(wY:ℤ)+a) +
  if h then
   (c.vres:ℤ)*(((c.d1:ℤ)*b+(g:ℤ)*(b-(1+(c.d1:ℤ))*a))*(wY:ℤ)+(g:ℤ)*a)
  else 0
 if c.m == 0 then
  c.unNum*(N:ℤ)*a+d<0
 else
  let l:ℤ:=vquotNum 1 c.m c.s b a;let e:ℤ:=8*(wY:ℤ)*a
  let i:ℤ:=
   (c.unNum*(N:ℤ)*a+d*f)*e-(c.vx:ℤ)*l
  let D:ℤ:=(N:ℤ)*f*e*a
  i*(c.δDen:ℤ) < -((c.vx:ℤ)*(c.δNum:ℤ)*D)
noncomputable def u1l (c:T1Cert):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<1 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else
  let e:ℕ:=max c.d0Eff (c.d1+1);let a:ℕ:=e+3;let b:Bool:=decide (2<=c.d1);let d:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ);let f:ℤ:=ujd 1 c.m c.s a-ujd 1 c.m c.s (a-1)
  let h:Bool:=
   (c.vx:ℤ)*f <=
    (2*(c.vlc1:ℤ)+if b then 2*((c.d1:ℤ)+(e:ℤ))*(c.vres:ℤ) else 0)*d
  let l:Bool:=
   allNat (a+1) fun k=>
    let o:ℤ:=ujd 1 c.m c.s k;let h1:ℤ:=max 0 ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k-1:ℕ):ℤ));let g:ℤ:=if b then (c.vres:ℤ)*(upu c.d1 c.d0Eff k:ℤ) else 0
    let n:ℤ:=
     (c.vx:ℤ)*o+(h1-(c.vlc1:ℤ)*((2*k-1-c.d1:ℕ):ℤ)-g)*d
    n<=c.unNum
  let j:Bool:=
   uASZ c c.cLoNum c.cLoDen && uASZ c c.cHiNum c.cHiDen
  let i:Bool:=
   if c.m == 0 then true
   else
    checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 &&
    (!c.hasCap2 || checkPrice 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2)
  h && l && j && i
def uASa (c:T2Cert)(l k:ℕ):Bool:=
 let i:Bool:=decide (1<=c.d1/\2<=c.d2);let h:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ);let b:ℤ:=(l:ℤ);let a:ℤ:=(k:ℤ);let d:ℤ:=(c.d1:ℤ);let e:ℤ:=(c.d2:ℤ)
 let f:ℤ:=
  -(c.ua:ℤ)*(A:ℤ)*a +
  (c.vf1:ℤ)*((b-a)*(wY:ℤ)+a) +
  (c.vf2:ℤ)*((b-2*a)*(wY:ℤ)+2*a) +
  (c.vlc1:ℤ)*((b-(1+d)*a)*(wY:ℤ)+a) +
  (c.vlc2:ℤ)*((b-(2+e)*a)*(wY:ℤ)+2*a) +
  if i then
   (c.vres:ℤ)*((e*(b-a)+d*(b-2*a)-d*e*a)*(wY:ℤ)+(e+2*d)*a)
  else 0
 if c.m == 0 then
  c.unNum*(N:ℤ)*a+f<0
 else
  let n:ℤ:=vquotNum 2 c.m c.s b a;let g:ℤ:=8*(wY:ℤ)*a;let j:ℤ:=(c.unNum*(N:ℤ)*a+f*h)*g-(c.vx:ℤ)*n;let D:ℤ:=(N:ℤ)*h*g*a
  j*(c.δDen:ℤ) < -((c.vx:ℤ)*(c.δNum:ℤ)*D)
noncomputable def uAD5 (c:T2Cert):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else
  let a:ℕ:=max c.d1 c.d2+3;let b:Bool:=decide (1<=c.d1/\2<=c.d2);let d:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ);let e:ℤ:=ujd 2 c.m c.s a-ujd 2 c.m c.s (a-1)
  let g:Bool:=
   (c.vx:ℤ)*e <=
    (2*(c.vlc1:ℤ)+2*(c.vlc2:ℤ) +
     if b then 2*((c.d1:ℤ)+(c.d2:ℤ))*(c.vres:ℤ) else 0)*d
  let j:Bool:=
   allNat (a+1) fun k=>
    let n:ℤ:=ujd 2 c.m c.s k;let h1:ℤ:=max 0 ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*k-2:ℕ):ℤ));let f:ℤ:=if b then (c.vres:ℤ)*(ug0 c.d1 (2*k-1) c.d2 (2*k-2):ℤ) else 0
    let l:ℤ:=
     (c.vx:ℤ)*n +
      (h1-(c.vlc1:ℤ)*((2*k-1-c.d1:ℕ):ℤ) -
       (c.vlc2:ℤ)*((2*k-2-c.d2:ℕ):ℤ)-f)*d
    l<=c.unNum
  let i:Bool:=
   uASa c c.cLoNum c.cLoDen && uASa c c.cHiNum c.cHiDen
  let h:Bool:=
   if c.m == 0 then true
   else checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1
  g && j && i && h
def uAAA (c:T3Cert)(k d p g:ℕ):Bool:=
 let f:ℤ:=(c.d2-c.dg:ℕ);let e:ℤ:=(c.d1-c.dg:ℕ);let q:Bool:=decide (1<=c.d1-c.dg/\2<=c.d2-c.dg);let n:Bool:=(c.mode == 2);let h:ℤ:=if c.mode == 3 then ((c.dStar-1:ℕ):ℤ) else (c.dStar:ℤ);let l:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ);let b:ℤ:=(k:ℤ)*(g:ℤ);let a:ℤ:=(p:ℤ)*(d:ℤ);let uZ:ℤ:=(d:ℤ)*(g:ℤ)
 let i:ℤ:=
  -(c.ua:ℤ)*(A:ℤ)*uZ +
  (c.vg:ℤ)*(a*(wY:ℤ)) +
  (c.vh1:ℤ)*((b-uZ-a)*(wY:ℤ)+uZ) +
  (c.vh2:ℤ)*((b-2*uZ-a)*(wY:ℤ)+2*uZ) +
  (c.vlcg:ℤ)*((a-(c.dg:ℤ)*uZ)*(wY:ℤ)) +
  (c.vlch1:ℤ)*((b-(1+e)*uZ-a)*(wY:ℤ)+uZ) +
  (c.vlch2:ℤ)*((b-(2+f)*uZ-a)*(wY:ℤ)+2*uZ) +
  (if q then
   (c.vrh:ℤ)*((f*(b-uZ-a)+e*(b-2*uZ-a)-e*f*uZ)*(wY:ℤ) +
    (f+2*e)*uZ) else 0) +
  (if c.hasDStar then
   (c.vrf0:ℤ)*(((c.dg:ℤ)*(b-h*uZ)+h*a)*(wY:ℤ)) else 0) +
  (if n then
   (c.vh11:ℤ)*((b-4*uZ-a)*(wY:ℤ)+uZ) else 0)
 if c.m == 0 then
  c.unNum*(N:ℤ)*uZ+i<0
 else
  let r:ℤ:=vquotNum 2 c.m c.s (k:ℤ) (d:ℤ);let j:ℤ:=8*(wY:ℤ)*(d:ℤ);let o:ℤ:=(c.unNum*(N:ℤ)*uZ+i*l)*j-(c.vx:ℤ)*r*(g:ℤ);let D:ℤ:=(N:ℤ)*l*j*uZ
  o*(c.δDen:ℤ) < -((c.vx:ℤ)*(c.δNum:ℤ)*D)
private lemma ble_false {a b:ℕ}(h:Nat.ble a b = false) : b < a:=by
  by_contra hle;exact Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr (by omega)))
private lemma blt_false {a b:ℕ}(h:Nat.blt a b = false) : b <= a:=by
  by_contra hlt;exact Bool.false_ne_true (h.symm.trans (Nat.blt_eq.mpr (by omega)))
private lemma nbeq_false {a b:ℕ}(h:a ≠ b) : Nat.beq a b = false :=
  beq_eq_false_iff_ne.mpr h
private def minN (a b:ℕ) : ℕ:=@Bool.casesOn (fun _=>ℕ) (Nat.ble a b) b a
private def maxN (a b:ℕ) : ℕ:=@Bool.casesOn (fun _=>ℕ) (Nat.ble a b) a b
private lemma minN_eq (a b:ℕ) : minN a b = min a b:=by unfold minN;cases h:Nat.ble a b;{have:=ble_false h;dsimp only;omega};{have:=Nat.ble_eq.mp h;dsimp only;omega}
private lemma maxN_eq (a b:ℕ) : maxN a b = max a b:=by unfold maxN;cases h:Nat.ble a b;{have:=ble_false h;dsimp only;omega};{have:=Nat.ble_eq.mp h;dsimp only;omega}
private def sumTriF (n:ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.mul n (Nat.add n 1)) (Nat.add n 2)) 6
private def uunF (m s:ℕ) : ℕ :=
  let n0:=minN (Nat.add s 1) m;let n1:=minN s m;let a:=minN (Nat.sub s 1) m;let c:=sumTriF m;let e:=Nat.sub c (sumTriF (Nat.sub m n0));let f:=Nat.sub c (sumTriF (Nat.sub m n1));let d:=Nat.sub s 1;let b:=Nat.sub a 1
  let sp:=Nat.sub
    (Nat.add (Nat.mul (Nat.mul d m) a)
             (Nat.div (Nat.mul (Nat.mul a b) (Nat.sub (Nat.add a a) 1)) 6))
    (Nat.mul (Nat.add d m) (Nat.div (Nat.mul a b) 2))
  Nat.add (Nat.add e f) sp
private lemma uunF_eq (m s:ℕ) : uunF m s = uun m s:=by
  unfold uunF uun sumTriF sumTri sumProd;simp only[minN_eq];have h2:min (s - 1) m + min (s - 1) m = 2 * min (s - 1) m:=by omega
  change (m * (m + 1) * (m + 2) / 6 - (m - min (s + 1) m) * (m - min (s + 1) m + 1) * (m - min (s + 1) m + 2) / 6) +
         (m * (m + 1) * (m + 2) / 6 - (m - min s m) * (m - min s m + 1) * (m - min s m + 2) / 6) +
         ((s - 1) * m * min (s - 1) m + min (s - 1) m * (min (s - 1) m - 1) * (min (s - 1) m + min (s - 1) m - 1) / 6 -
          (s - 1 + m) * (min (s - 1) m * (min (s - 1) m - 1) / 2)) = _
  rw[h2]
private def ug0F (a c b d:ℕ) : ℕ :=
  @Bool.casesOn (fun _=>ℕ) (Nat.beq a 0)
    (@Bool.casesOn (fun _=>ℕ) (Nat.beq b 0)
      (Nat.sub (Nat.add (Nat.add (Nat.mul b c) (Nat.mul a d))
        (Nat.mul (Nat.sub a c) (Nat.sub b d))) (Nat.mul a b))
      (Nat.mul a d))
    (Nat.mul b c)
private lemma ug0F_eq (a c b d:ℕ) : ug0F a c b d = ug0 a c b d:=by unfold ug0F ug0;by_cases h1:a = 0;{subst h1;rfl};{have e:Nat.beq a 0 = false:=nbeq_false h1;rw[e];by_cases h2:b = 0;{subst h2;simp only[h1,↓reduceIte];rfl};{have f:Nat.beq b 0 = false:=nbeq_false h2;rw[f];simp only[h1,h2,↓reduceIte];rfl}}
private def uttF (a c b d:ℕ) : ℕ :=
  @Bool.casesOn (fun _=>ℕ) (Nat.beq a 0)
    (@Bool.casesOn (fun _=>ℕ) (Nat.beq b 0)
      (let k:=Nat.mul a b
       let f:=Nat.div c 2;let g:=Nat.div d 2;let j:=Nat.add (Nat.mul b (minN a f)) (Nat.mul a (minN b g))
       let h:=@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod c 2) 1) 0
                    (@Bool.casesOn (fun _=>ℕ) (Nat.blt f a) 0 b)
       let i:=@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod d 2) 1) 0
                    (@Bool.casesOn (fun _=>ℕ) (Nat.blt g b) 0 a)
       let e:=minN k j;let l:=minN (Nat.sub k e) (Nat.add h i)
       Nat.sub (Nat.add (Nat.mul b c) (Nat.mul a d)) (Nat.add (Nat.add e e) l))
      (Nat.mul a d))
    (Nat.mul b c)
private lemma uttF_eq (a c b d:ℕ) : uttF a c b d = utt a c b d:=by
  unfold uttF utt
  by_cases h1:a = 0
  . subst h1;rfl
  . have g:Nat.beq a 0 = false:=nbeq_false h1
    have i : (a == 0) = false:=g;rw[g,i]
    by_cases h2:b = 0
    . subst h2;rfl
    . have h:Nat.beq b 0 = false:=nbeq_false h2
      have j : (b == 0) = false:=h;rw[h,j];simp only[Bool.false_eq_true,↓reduceIte,minN_eq]
      have l :
        (@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod c 2) 1) 0
          (@Bool.casesOn (fun _=>ℕ) (Nat.blt (Nat.div c 2) a) 0 b)) =
        (if (c % 2 == 1 && decide (c / 2 < a)) = true then b else 0):=by
        cases hm:Nat.beq (c % 2) 1
        . change 0 = if ((Nat.beq (c % 2) 1) && decide (c / 2 < a)) = true then b else 0
          rw[hm];rfl
        . cases hl:Nat.blt (c / 2) a
          . have f : ¬ (c / 2 < a):=by have:=blt_false hl;omega
            change 0 = if ((Nat.beq (c % 2) 1) && decide (c / 2 < a)) = true then b else 0;rw[hm,decide_eq_false f];rfl
          . have e:c / 2 < a:=Nat.blt_eq.mp hl
            change b = if ((Nat.beq (c % 2) 1) && decide (c / 2 < a)) = true then b else 0;rw[hm,decide_eq_true e];rfl
      have m :
        (@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod d 2) 1) 0
          (@Bool.casesOn (fun _=>ℕ) (Nat.blt (Nat.div d 2) b) 0 a)) =
        (if (d % 2 == 1 && decide (d / 2 < b)) = true then a else 0):=by
        cases hm:Nat.beq (d % 2) 1
        . change 0 = if ((Nat.beq (d % 2) 1) && decide (d / 2 < b)) = true then a else 0
          rw[hm];rfl
        . cases hl:Nat.blt (d / 2) b
          . have f : ¬ (d / 2 < b):=by have:=blt_false hl;omega
            change 0 = if ((Nat.beq (d % 2) 1) && decide (d / 2 < b)) = true then a else 0;rw[hm,decide_eq_false f];rfl
          . have e:d / 2 < b:=Nat.blt_eq.mp hl
            change a = if ((Nat.beq (d % 2) 1) && decide (d / 2 < b)) = true then a else 0;rw[hm,decide_eq_true e];rfl
      change b * c + a * d -
        ((min (a * b) (b * min a (c / 2) + a * min b (d / 2)) +
          min (a * b) (b * min a (c / 2) + a * min b (d / 2))) +
         min (a * b - min (a * b) (b * min a (c / 2) + a * min b (d / 2)))
           ((@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod c 2) 1) 0
              (@Bool.casesOn (fun _=>ℕ) (Nat.blt (Nat.div c 2) a) 0 b)) +
            (@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod d 2) 1) 0
              (@Bool.casesOn (fun _=>ℕ) (Nat.blt (Nat.div d 2) b) 0 a)))) = _
      rw[l,m];have k : ∀ x:ℕ,x + x = 2 * x:=fun x=>by omega
      rw[k]
private lemma ug0_mono_d0 (e b c a d:ℕ)(h:e <= b) :
    ug0 b c a d <= ug0 e c a d + (b - e) * (d - a):=by
  by_cases m:a = 0
  . subst m;unfold ug0
    by_cases i:e = 0 <;> by_cases g:b = 0 <;>
      simp only[i,g,↓reduceIte,Nat.sub_zero,Nat.zero_mul]
    . omega
    . omega
    . omega
    . zify [h];ring_nf;omega
  . by_cases p:a <= d
    . unfold ug0
      have q:a - d = 0:=by omega
      by_cases i:e = 0 <;> by_cases g:b = 0 <;>
        simp only[i,g,m,q,↓reduceIte,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
      . omega
      . have y:b * a <= a * c + b * d:=by nlinarith
        zify [y,p];nlinarith
      . omega
      . have r:e * a <= a * c + e * d:=by nlinarith
        have t:b * a <= a * c + b * d:=by nlinarith
        zify [r,t,h,p];nlinarith
    . have v:d - a = 0:=by omega
      rw[v,Nat.mul_zero,Nat.add_zero];unfold ug0
      by_cases i:e = 0
      . subst i;simp only[↓reduceIte]
        by_cases g:b = 0
        . subst g;simp
        . simp only[g,m,↓reduceIte]
          by_cases x:b <= c
          . have h0:b - c = 0:=by omega
            rw[h0,Nat.zero_mul,Nat.add_zero];have:b * d <= b * a:=Nat.mul_le_mul_left b (by omega)
            omega
          . have o:c <= b:=by omega
            have f:d <= a:=by omega
            have s:b * a <= a * c + b * d + (b - c) * (a - d):=by
              zify [o,f];nlinarith
            zify [o,f,s];nlinarith
      . have g:b ≠ 0:=by omega
        simp only[i,g,m,↓reduceIte];have f:d <= a:=by omega
        by_cases w:e <= c <;> by_cases x:b <= c
        . have e0:e - c = 0:=by omega
          have eS:b - c = 0:=by omega
          rw[e0,eS,Nat.zero_mul,Nat.add_zero,Nat.add_zero];have k:e * a <= a * c + e * d:=by nlinarith
          have l:b * a <= a * c + b * d:=by nlinarith
          zify [k,l,f,h];nlinarith
        . have e0:e - c = 0:=by omega
          rw[e0,Nat.zero_mul,Nat.add_zero];have j:c <= b:=by omega
          have k:e * a <= a * c + e * d:=by nlinarith
          have l:b * a <= a * c + b * d + (b - c) * (a - d):=by
            zify [j,f];nlinarith
          zify [k,l,j,f,w];nlinarith
        . omega
        . have n:c <= e:=by omega
          have j:c <= b:=by omega
          have k:e * a <= a * c + e * d + (e - c) * (a - d):=by
            zify [n,f];nlinarith
          have l:b * a <= a * c + b * d + (b - c) * (a - d):=by
            zify [j,f];nlinarith
          zify [k,l,n,j,f];nlinarith
private lemma foldl_min_le_mem (l:List ℕ)(d x:ℕ)(c:x ∈ l) :
    l.foldl Nat.min d <= x:=by
  induction l generalizing d with
  | nil=>cases c
  | cons a t ih =>
    simp only[List.foldl_cons,List.mem_cons] at c ⊢;rcases c with rfl | ht
    . have e : ∀ (l' : List ℕ) (z:ℕ),l'.foldl Nat.min z <= z:=by
        intro l';induction l' with
        | nil=>intro _;exact le_rfl
        | cons b bs ih'=>intro z;simp only[List.foldl_cons];exact (ih' _).trans (Nat.min_le_left _ _)
      exact (e t _).trans (Nat.min_le_right _ _)
    . exact ih _ ht
private lemma le_foldl_min (l:List ℕ)(b a:ℕ)(c:a <= b)(d : ∀ x ∈ l,a <= x) :
    a <= l.foldl Nat.min b:=by
  induction l generalizing b with
  | nil=>exact c
  | cons x xs ih =>
    simp only[List.foldl_cons];exact ih (Nat.min b x) (Nat.le_min.mpr ⟨c,d x (by simp)⟩) (fun y hy=>d y (by simp[hy]))
private def ujaF (mode a b k c:ℕ) : ℕ :=
  @Bool.casesOn (fun _=>ℕ) (Nat.beq k 0)
    (@Bool.casesOn (fun _=>ℕ) (Nat.beq mode 3)
      (@Bool.casesOn (fun _=>ℕ) (Nat.beq mode 1 || Nat.beq mode 2)
        (Nat.sub (uttF b (Nat.add (Nat.mul 4 k) 4) (Nat.div a 2) c) (Nat.add a a))
        (let d:=Nat.sub (uttF b (Nat.add (Nat.mul 4 k) 4) (Nat.div a 2) c) (Nat.add a a)
         let e:=ug0F b (Nat.sub (Nat.add k k) 2) a c
         maxN d e))
      (uja mode a b k c))
    0
private lemma ujaF_eq (mode a b k c:ℕ) : ujaF mode a b k c = uja mode a b k c:=by
  unfold ujaF
  by_cases j:k = 0
  . subst j;rfl
  . have h:Nat.beq k 0 = false:=nbeq_false j
    rw[h]
    by_cases i:mode = 3
    . subst i;rfl
    . have g:Nat.beq mode 3 = false:=nbeq_false i
      rw[g];unfold uja;have o : (k == 0) = false:=h;have n : (mode == 3) = false:=g;rw[o,n];simp only[Bool.false_eq_true,↓reduceIte]
      have f:a + a = 2 * a:=by omega
      have q:k + k = 2 * k:=by omega
      by_cases d : (mode == 1 || mode == 2) = true
      . have m : (Nat.beq mode 1 || Nat.beq mode 2) = true:=d
        rw[m,d];simp only[↓reduceIte,maxN_eq,uttF_eq,ug0F_eq]
        change max (utt b (4 * k + 4) (a / 2) c - (a + a)) (ug0 b (k + k - 2) a c) = _;rw[f,q];congr 1
        symm;apply le_antisymm
        . have p:ug0 b (2 * k - 2) a c + (b - b) * (c - a) ∈
            (List.range (b + 1)).map (fun d0=>ug0 d0 (2 * k - 2) a c + (b - d0) * (c - a)) :=
            List.mem_map.mpr ⟨b,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩
          have r:=foldl_min_le_mem _ (ug0 0 (2 * k - 2) a c + b * (c - a)) _ p;simpa only[Nat.sub_self,Nat.zero_mul,Nat.add_zero] using r
        . apply le_foldl_min
          . simpa only[Nat.sub_zero] using ug0_mono_d0 0 b (2 * k - 2) a c (Nat.zero_le _)
          . intro x hx
            rcases List.mem_map.mp hx with ⟨d0,hd0,rfl⟩;exact ug0_mono_d0 d0 b (2 * k - 2) a c (Nat.lt_succ_iff.mp (List.mem_range.mp hd0))
      . have e : (mode == 1 || mode == 2) = false:=Bool.eq_false_iff.mpr d
        have l : (Nat.beq mode 1 || Nat.beq mode 2) = false:=e
        rw[l,e];simp only[Bool.false_eq_true,↓reduceIte,uttF_eq]
        change utt b (4 * k + 4) (a / 2) c - (a + a) = _;rw[f]
private lemma uja_ge_lin (mode a b k c:ℕ)(j:mode ≠ 3)(n : 0 < a)(g : 0 < b)(d : 2 * (a / 2) = a)(h : 0 < k)(o:b <= 2 * k + 2) :
    2 * a * k + b * c - b * a <= uja mode a b k c:=by
  have e:utt b (4 * k + 4) (a / 2) c - 2 * a = 2 * a * k + b * c - b * a:=by
    rw[uABq,uAlE b (4 * k + 4) (a / 2) c g (by omega) (by omega)]
    have ha:a / 2 * (4 * k + 4) = 2 * a * k + 2 * a:=by
      have:a / 2 * (4 * k + 4) = 2 * (a / 2) * (2 * k + 2):=by ring
      rw[this,d];ring
    have l : 2 * b * (a / 2) = b * a:=by
      have : 2 * b * (a / 2) = b * (2 * (a / 2)):=by ring
      rw[this,d]
    rw[ha,l,Nat.sub_sub];have m : 2 * a * k + 2 * a + b * c = (2 * a * k + b * c) + 2 * a:=by ring
    rw[m,Nat.add_sub_add_right]
  unfold uja;have i : (k == 0) = false:=nbeq_false (Nat.ne_of_gt h);have f : (mode == 3) = false:=nbeq_false j;rw[i,f];simp only[Bool.false_eq_true,↓reduceIte]
  split_ifs
  . rw[e];exact Nat.le_max_left _ _
  . rw[e]
private noncomputable def allNatF (n:ℕ)(p:ℕ -> Bool) : Bool :=
  @Nat.rec (fun _=>Bool) true (fun k ih=>@Bool.casesOn (fun _=>Bool) (p k) false ih) n
private lemma allNatF_eq (n:ℕ)(p:ℕ -> Bool) : allNatF n p = true ↔ ∀ i < n,p i = true:=by
  induction n with
  | zero=>simp[allNatF]
  | succ n ih =>
    change (@Bool.casesOn (fun _=>Bool) (p n) false (allNatF n p)) = true ↔ ∀ i < n + 1,p i = true
    cases h:p n
    . simp only[Bool.false_eq_true,false_iff,not_forall]
      exact ⟨n,Nat.lt_succ_self n,by simp[h]⟩
    . simp only[ih]
      constructor
      . intro b i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
        . exact b i h1
        . exact h
      . intro a i hi;exact a i (Nat.lt_succ_of_lt hi)
private lemma int_aff_le {a b r:ℕ}(g:a <= r)(h:r <= b)
    {L A B:ℤ}(h1:L <= A + B * (a:ℤ))(h2:L <= A + B * (b:ℤ)) :
    L <= A + B * (r:ℤ):=by
  by_cases c:a = b
  . subst c;rwa[show r = a by omega]
  . have d : (0:ℤ) <= (b:ℤ) - (r:ℤ):=by omega
    have e : (0:ℤ) <= (r:ℤ) - (a:ℤ):=by omega
    have i:=mul_le_mul_of_nonneg_left h1 d;have j:=mul_le_mul_of_nonneg_left h2 e;have f : (0:ℤ) < (b:ℤ) - (a:ℤ):=by omega
    nlinarith
private def linOk (j c d g t k l w v p q f e h i:ℕ)(x useRf:Bool)(a b:ℕ) : Bool :=
  let m:=Nat.ble j a;let n:=Nat.ble (Nat.add b c) f;let o:=Nat.ble (Nat.add b d) e
  let s:=@Bool.casesOn (fun _=>Bool) x false
    (@Bool.casesOn (fun _=>Bool) (Nat.ble b e) false
      (Nat.ble (Nat.mul c d) (Nat.add (Nat.mul d (Nat.sub f b)) (Nat.mul c (Nat.sub e b)))))
  let r:=@Bool.casesOn (fun _=>Bool) useRf false
    (Nat.ble i (Nat.add h (Nat.mul g a)))
  let va :=
    Nat.add (Nat.add (Nat.add (Nat.add
      (@Bool.casesOn (fun _=>ℕ) m 0 (Nat.mul t (Nat.sub a j)))
      (@Bool.casesOn (fun _=>ℕ) n 0 (Nat.mul k (Nat.sub (Nat.sub f a) c))))
      (@Bool.casesOn (fun _=>ℕ) o 0 (Nat.mul l (Nat.sub (Nat.sub e a) d))))
      (@Bool.casesOn (fun _=>ℕ) s 0
        (Nat.mul w (Nat.sub (Nat.add (Nat.mul d (Nat.sub f a)) (Nat.mul c (Nat.sub e a))) (Nat.mul c d)))))
      (@Bool.casesOn (fun _=>ℕ) r 0
        (Nat.mul v (Nat.sub (Nat.add h (Nat.mul g a)) i)))
  @Bool.casesOn (fun _=>Bool) (Nat.ble q (Nat.mul va p)) false
    (let y :=
       Nat.add (Nat.add (Nat.add (Nat.add
         (@Bool.casesOn (fun _=>ℕ) m 0 (Nat.mul t (Nat.sub b j)))
         (@Bool.casesOn (fun _=>ℕ) n 0 (Nat.mul k (Nat.sub (Nat.sub f b) c))))
         (@Bool.casesOn (fun _=>ℕ) o 0 (Nat.mul l (Nat.sub (Nat.sub e b) d))))
         (@Bool.casesOn (fun _=>ℕ) s 0
           (Nat.mul w (Nat.sub (Nat.add (Nat.mul d (Nat.sub f b)) (Nat.mul c (Nat.sub e b))) (Nat.mul c d)))))
         (@Bool.casesOn (fun _=>ℕ) r 0
           (Nat.mul v (Nat.sub (Nat.add h (Nat.mul g b)) i)))
     Nat.ble q (Nat.mul y p))
private def skipKFast (i e f m v n o x w s t b c d p r:ℕ)(q useRf:Bool) : Bool :=
  let a:=linOk i e f m v n o x w s t c d p r q useRf
  @Bool.casesOn (fun _=>Bool) (a 0 b)
    (let p1:=minN b i
     @Bool.casesOn (fun _=>Bool) (@Bool.casesOn (fun _=>Bool) (a 0 p1) false (a p1 b))
       (let p2:=Nat.sub d f
        let l:=Nat.sub c e;let k:=minN p1 p2;let j:=maxN p1 p2
        @Bool.casesOn (fun _=>Bool)
          (@Bool.casesOn (fun _=>Bool) (a 0 k) false
            (@Bool.casesOn (fun _=>Bool) (a k j) false (a j b)))
          (let h:=minN p1 l
           let g:=maxN p1 l
           @Bool.casesOn (fun _=>Bool) (a 0 h) false
             (@Bool.casesOn (fun _=>Bool) (a h g) false (a g b)))
          true)
       true)
    true
private lemma linOk_sound (c:T3Cert)(k j l a b g:ℕ)(ai : 0 < c.dg)(aj:c.hasDStar = true -> 0 < (if c.mode == 3 then c.dStar - 1 else c.dStar))(ag : 2 * (c.dg / 2) = c.dg)(ha:a <= g)(hb:g <= b) :
    let e:=c.d2 - c.dg;let d:=c.d1 - c.dg;let i:=if c.mode == 3 then c.dStar - 1 else c.dStar;let m:=decide (1 <= d /\ 2 <= e) && (c.vrh != 0);let ab:=c.hasDStar && (c.vrf0 != 0);let useRf:=ab && (!(c.mode == 3)) && Nat.blt 0 k && Nat.ble i (2 * k + 2)
    linOk c.dg d e i c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 j l
      (2 * k - 1) (2 * k - 2) (c.dg * (2 * k)) (i * c.dg) m useRf a b = true ->
    l <=
      (c.vlcg * (ul8.charge c.d2 c.dg c.d1 g) +
       c.vlch1 * (2 * k - 1 - g - d) +
       c.vlch2 * (2 * k - 2 - g - e) +
       (if 1 <= d /\ 2 <= e then c.vrh * ug0 d (2 * k - 1 - g) e (2 * k - 2 - g) else 0) +
       (if c.hasDStar = true then c.vrf0 * uja c.mode c.dg i k g else 0) +
       (if c.mode = 2 then c.vh11 * (2 * k - 2 - g) else 0)) * j:=by
  intro e d i m ab useRf hlin;unfold linOk at hlin
  set cgOk:=Nat.ble c.dg a
  set h1Ok:=Nat.ble (b + d) (2 * k - 1)
  set h2Ok:=Nat.ble (b + e) (2 * k - 2)
  set rhOk:=@Bool.casesOn (fun _=>Bool) m false
    (@Bool.casesOn (fun _=>Bool) (Nat.ble b (2 * k - 2)) false
      (Nat.ble (d * e) (e * (2 * k - 1 - b) + d * (2 * k - 2 - b))))
  set rfOk:=@Bool.casesOn (fun _=>Bool) useRf false
    (Nat.ble (i * c.dg) (c.dg * (2 * k) + i * a))
  let f (x:ℕ) : ℕ :=
    (@Bool.casesOn (fun _=>ℕ) cgOk 0 (c.vlcg * (x - c.dg))) +
    (@Bool.casesOn (fun _=>ℕ) h1Ok 0 (c.vlch1 * (2 * k - 1 - x - d))) +
    (@Bool.casesOn (fun _=>ℕ) h2Ok 0 (c.vlch2 * (2 * k - 2 - x - e))) +
    (@Bool.casesOn (fun _=>ℕ) rhOk 0 (c.vrh * (e * (2 * k - 1 - x) + d * (2 * k - 2 - x) - d * e))) +
    (@Bool.casesOn (fun _=>ℕ) rfOk 0 (c.vrf0 * (c.dg * (2 * k) + i * x - i * c.dg)))
  have af:l <= f a * j /\ l <= f b * j:=by
    cases h1:Nat.ble l (f a * j)
    . change (@Bool.casesOn (fun _=>Bool) (Nat.ble l (f a * j)) false (Nat.ble l (f b * j))) = true at hlin
      rw[h1] at hlin;cases hlin
    . change (@Bool.casesOn (fun _=>Bool) (Nat.ble l (f a * j)) false (Nat.ble l (f b * j))) = true at hlin
      rw[h1] at hlin;exact ⟨Nat.ble_eq.mp h1,Nat.ble_eq.mp hlin⟩
  let n:ℤ:=if cgOk = true then -((c.vlcg:ℤ) * c.dg) else 0;let s:ℤ:=if cgOk = true then (c.vlcg:ℤ) else 0;let o:ℤ:=if h1Ok = true then (c.vlch1:ℤ) * ((2 * k - 1:ℕ) - (d:ℤ)) else 0;let t:ℤ:=if h1Ok = true then -(c.vlch1:ℤ) else 0;let p:ℤ:=if h2Ok = true then (c.vlch2:ℤ) * ((2 * k - 2:ℕ) - (e:ℤ)) else 0;let v:ℤ:=if h2Ok = true then -(c.vlch2:ℤ) else 0;let q:ℤ:=if rhOk = true then (c.vrh:ℤ) * ((e:ℤ) * (2 * k - 1:ℕ) + (d:ℤ) * (2 * k - 2:ℕ) - (d:ℤ) * e) else 0;let w:ℤ:=if rhOk = true then -((c.vrh:ℤ) * ((e:ℤ) + d)) else 0;let r:ℤ:=if rfOk = true then (c.vrf0:ℤ) * ((c.dg:ℤ) * (2 * k:ℕ) - (i:ℤ) * c.dg) else 0;let y:ℤ:=if rfOk = true then (c.vrf0:ℤ) * i else 0
  have ac : ∀ x,a <= x -> x <= b ->
      (f x:ℤ) = (n + o + p + q + r) + (s + t + v + w + y) * (x:ℤ):=by
    intro x hax hxb
    have t1 : ((@Bool.casesOn (fun _=>ℕ) cgOk 0 (c.vlcg * (x - c.dg)) : ℕ) : ℤ) = n + s * (x:ℤ):=by
      cases h:cgOk
      . simp[n,s,h]
      . have ae:c.dg <= x:=(Nat.ble_eq.mp h).trans hax
        simp only[n,s,h,↓reduceIte];zify [ae];ring
    have t2 : ((@Bool.casesOn (fun _=>ℕ) h1Ok 0 (c.vlch1 * (2 * k - 1 - x - d)) : ℕ) : ℤ) = o + t * (x:ℤ):=by
      cases h:h1Ok
      . simp[o,t,h]
      . have ae:x + d <= 2 * k - 1:=by have:=Nat.ble_eq.mp h;omega
        simp only[o,t,h,↓reduceIte];have z:x <= 2 * k - 1:=by omega
        have aa:d <= 2 * k - 1 - x:=by omega
        zify [z,aa];ring
    have t3 : ((@Bool.casesOn (fun _=>ℕ) h2Ok 0 (c.vlch2 * (2 * k - 2 - x - e)) : ℕ) : ℤ) = p + v * (x:ℤ):=by
      cases h:h2Ok
      . simp[p,v,h]
      . have ae:x + e <= 2 * k - 2:=by have:=Nat.ble_eq.mp h;omega
        simp only[p,v,h,↓reduceIte];have z:x <= 2 * k - 2:=by omega
        have aa:e <= 2 * k - 2 - x:=by omega
        zify [z,aa];ring
    have t4 : ((@Bool.casesOn (fun _=>ℕ) rhOk 0
        (c.vrh * (e * (2 * k - 1 - x) + d * (2 * k - 2 - x) - d * e)) : ℕ) : ℤ) = q + w * (x:ℤ):=by
      cases h:rhOk
      . simp[q,w,h]
      . have al:b <= 2 * k - 2 /\ d * e <= e * (2 * k - 1 - b) + d * (2 * k - 2 - b):=by
          dsimp only[rhOk] at h
          cases hd:m <;> rw[hd] at h
          . cases h
          . cases hb2:Nat.ble b (2 * k - 2) <;> rw[hb2] at h
            . cases h
            . exact ⟨Nat.ble_eq.mp hb2,Nat.ble_eq.mp h⟩
        have aa:x <= 2 * k - 2:=hxb.trans al.1;have z:x <= 2 * k - 1:=by omega
        have ad:d * e <= e * (2 * k - 1 - x) + d * (2 * k - 2 - x):=by
          have m1:e * (2 * k - 1 - b) <= e * (2 * k - 1 - x):=Nat.mul_le_mul_left e (by omega)
          have m2:d * (2 * k - 2 - b) <= d * (2 * k - 2 - x):=Nat.mul_le_mul_left d (by omega)
          omega
        simp only[q,w,h,↓reduceIte]
        zify [z,aa,ad];ring
    have t5 : ((@Bool.casesOn (fun _=>ℕ) rfOk 0
        (c.vrf0 * (c.dg * (2 * k) + i * x - i * c.dg)) : ℕ) : ℤ) = r + y * (x:ℤ):=by
      cases h:rfOk
      . simp[r,y,h]
      . have ad:i * c.dg <= c.dg * (2 * k) + i * x:=by
          dsimp only[rfOk] at h
          cases hu:useRf <;> rw[hu] at h
          . cases h
          . have aw:=Nat.ble_eq.mp h
            have hm:=Nat.mul_le_mul_left i hax;omega
        simp only[r,y,h,↓reduceIte]
        zify [ad];ring
    dsimp only[f];simp only[Nat.cast_add];rw[t1,t2,t3,t4,t5];ring
  have ah:l <= f g * j:=by
    have aq : (l:ℤ) <= ((n + o + p + q + r) * j) + ((s + t + v + w + y) * j) * (a:ℤ):=by
      have : (l:ℤ) <= (f a:ℤ) * (j:ℤ):=by exact_mod_cast af.1
      rw[ac a le_rfl (ha.trans hb)] at this;linarith
    have ar : (l:ℤ) <= ((n + o + p + q + r) * j) + ((s + t + v + w + y) * j) * (b:ℤ):=by
      have : (l:ℤ) <= (f b:ℤ) * (j:ℤ):=by exact_mod_cast af.2
      rw[ac b (ha.trans hb) le_rfl] at this;linarith
    have ax:=int_aff_le ha hb aq ar
    have ap : (l:ℤ) <= (f g:ℤ) * (j:ℤ):=by
      rw[ac g ha hb];linarith
    exact_mod_cast ap
  refine ah.trans (Nat.mul_le_mul_right j ?_);dsimp only[f]
  have s1 : (@Bool.casesOn (fun _=>ℕ) cgOk 0 (c.vlcg * (g - c.dg))) <=
      c.vlcg * ul8.charge c.d2 c.dg c.d1 g:=by
    cases cgOk
    . exact Nat.zero_le _
    . apply Nat.mul_le_mul_left
      unfold ul8.charge;split_ifs
      . exact Nat.le_max_left _ _
      . exact le_rfl
  have s2 : (@Bool.casesOn (fun _=>ℕ) h1Ok 0 (c.vlch1 * (2 * k - 1 - g - d))) <=
      c.vlch1 * (2 * k - 1 - g - d):=by
    cases h1Ok
    . exact Nat.zero_le _
    . exact le_rfl
  have s3 : (@Bool.casesOn (fun _=>ℕ) h2Ok 0 (c.vlch2 * (2 * k - 2 - g - e))) <=
      c.vlch2 * (2 * k - 2 - g - e):=by
    cases h2Ok
    . exact Nat.zero_le _
    . exact le_rfl
  have s4 : (@Bool.casesOn (fun _=>ℕ) rhOk 0
      (c.vrh * (e * (2 * k - 1 - g) + d * (2 * k - 2 - g) - d * e))) <=
      (if 1 <= d /\ 2 <= e then c.vrh * ug0 d (2 * k - 1 - g) e (2 * k - 2 - g) else 0):=by
    cases h:rhOk
    . exact Nat.zero_le _
    . have av : 1 <= d /\ 2 <= e:=by
        dsimp only[rhOk] at h
        cases hd:m <;> rw[hd] at h
        . cases h
        . dsimp only[m] at hd;simp only[Bool.and_eq_true,decide_eq_true_eq] at hd;exact hd.1
      rw[if_pos av];apply Nat.mul_le_mul_left;unfold ug0;have am:d ≠ 0:=by omega
      have an:e ≠ 0:=by omega
      simp only[am,an,↓reduceIte];exact Nat.sub_le_sub_right (Nat.le_add_right _ _) _
  have s5 : (@Bool.casesOn (fun _=>ℕ) rfOk 0
      (c.vrf0 * (c.dg * (2 * k) + i * g - i * c.dg))) <=
      (if c.hasDStar = true then c.vrf0 * uja c.mode c.dg i k g else 0):=by
    cases h:rfOk
    . exact Nat.zero_le _
    . have hu:useRf = true:=by
        cases hu' : useRf
        . dsimp only[rfOk] at h;rw[hu'] at h;cases h
        . rfl
      dsimp only[useRf,ab] at hu;simp only[Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at hu;rcases hu with ⟨⟨⟨⟨hds,_⟩,hm3⟩,hk0⟩,hk⟩;rw[if_pos hds];apply Nat.mul_le_mul_left;have ao : 0 < k:=Nat.blt_eq.mp hk0;have au : i <= 2 * k + 2:=Nat.ble_eq.mp hk;have ak:c.dg * (2 * k) = 2 * c.dg * k:=by ring
      rw[ak];exact uja_ge_lin c.mode c.dg i k g hm3 ai (aj hds) ag ao au
  dsimp only at s1 s2 s3 s4 s5;omega
private noncomputable def ptOkFast (c:T3Cert) : Bool :=
  let f:=Nat.sub c.d2 c.dg;let e:=Nat.sub c.d1 c.dg;let z:=@Bool.casesOn (fun _=>Bool) (Nat.ble 1 e) false (Nat.ble 2 f)
  let w:=Nat.beq c.mode 2;let ab:=Bool.not (Nat.beq c.mode 3);let b:=@Bool.casesOn (fun _=>ℕ) (Nat.beq c.mode 3) c.dStar (Nat.sub c.dStar 1)
  let K0:=Nat.add (maxN (@Bool.casesOn (fun _=>ℕ) c.hasDStar 0 c.dStar) (maxN c.d1 c.d2)) 3
  let m0:=Nat.beq c.m 0;let d:=@Bool.casesOn (fun _=>ℕ) m0 (Nat.mul c.m c.m) 1
  let unNat:=c.unNum.toNat;let uunMS:=@Bool.casesOn (fun _=>ℕ) m0 (uunF c.m c.s) 0
  let s2:=Nat.sub c.s 2;let p:=@Bool.casesOn (fun _=>Bool) z false (Bool.not (Nat.beq c.vrh 0))
  let n:=@Bool.casesOn (fun _=>Bool) c.hasDStar false (Bool.not (Nat.beq c.vrf0 0))
  let y:=@Bool.casesOn (fun _=>Bool) w false (Bool.not (Nat.beq c.vh11 0))
  let aa:=@Bool.casesOn (fun _=>Bool) (Nat.beq c.d2 8) false
                (@Bool.casesOn (fun _=>Bool) (Nat.beq c.dg 8) false (Nat.beq c.d1 9))
  let ad:=Nat.add c.vh1 c.vh2;let x:=minN c.vg c.vh1;let v:=minN c.vg ad;let q:=Nat.mul b c.dg
  allNatF (Nat.add K0 1) fun k =>
    let ag:=@Bool.casesOn (fun _=>ℕ) m0 (Nat.sub uunMS (uunF (Nat.sub c.m k) s2)) 0
    let t:=Nat.mul c.vx ag;let a:=Nat.add k k;let h:=Nat.sub a 1;let i:=Nat.sub a 2;let af:=Nat.sub c.ua (maxN (Nat.mul x h) (Nat.mul v i));let r:=Nat.add t (Nat.mul af d)
    @Bool.casesOn (fun _=>Bool) (Nat.ble r unNat)
      (let ac:=Nat.sub r unNat
       let o:=Nat.mul c.dg a
       let useRf:=@Bool.casesOn (fun _=>Bool) n false
                      (@Bool.casesOn (fun _=>Bool) ab false
                        (@Bool.casesOn (fun _=>Bool) (Nat.blt 0 k) false
                          (Nat.ble b (Nat.add a 2))))
       @Bool.casesOn (fun _=>Bool)
         (skipKFast c.dg e f b c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 d ac a h i o q p useRf)
         (allNatF (Nat.add a 1) fun rr =>
           let j:=Nat.sub h rr;let g:=Nat.sub i rr;let h1:=Nat.sub c.ua (Nat.add (Nat.add (Nat.mul c.vg rr) (Nat.mul c.vh1 j)) (Nat.mul c.vh2 g));let lhs:=Nat.add t (Nat.mul h1 d);let ae:=@Bool.casesOn (fun _=>ℕ) aa (Nat.sub rr c.dg) (maxN (Nat.sub rr c.dg) (Nat.mod rr 2))
           let l :=
             Nat.add (Nat.add (Nat.add (Nat.add
               (Nat.mul c.vlcg ae)
               (Nat.mul c.vlch1 (Nat.sub j e)))
               (Nat.mul c.vlch2 (Nat.sub g f)))
               (@Bool.casesOn (fun _=>ℕ) p 0 (Nat.mul c.vrh (ug0F e j f g))))
               (@Bool.casesOn (fun _=>ℕ) y 0 (Nat.mul c.vh11 g))
           @Bool.casesOn (fun _=>Bool) (Nat.ble lhs (Nat.add unNat (Nat.mul l d)))
             (@Bool.casesOn (fun _=>Bool) n false
               (let rf0:=@Bool.casesOn (fun _=>ℕ) useRf
                  (ujaF c.mode c.dg b k rr)
                  (Nat.sub (Nat.add o (Nat.mul b rr)) q)
                Nat.ble lhs (Nat.add unNat (Nat.mul (Nat.add l (Nat.mul c.vrf0 rf0)) d))))
             true)
         true)
      true
lemma ptOkFast_sound (c:T3Cert)(v : 0 < c.dg)(w:c.hasDStar = true -> 0 < (if c.mode == 3 then c.dStar - 1 else c.dStar))(t : 2 * (c.dg / 2) = c.dg)(z:ptOkFast c = true) :
    let e:=c.d2 - c.dg
    let d:=c.d1 - c.dg
    let f:=if c.mode == 3 then c.dStar - 1 else c.dStar
    let o:=max (if c.hasDStar then c.dStar else 0) (max c.d1 c.d2) + 3
    let g:=if c.m == 0 then 1 else c.m * c.m
    ∀ k0 ≤ o,∀ rr0 ≤ 2 * k0,
      c.vx * rkDiffNat 2 c.m c.s k0 +
        (c.ua - (c.vg * rr0 + c.vh1 * (2 * k0 - 1 - rr0) + c.vh2 * (2 * k0 - 2 - rr0))) * g <=
      c.unNum.toNat +
        (c.vlcg * (ul8.charge c.d2 c.dg c.d1 rr0) +
         c.vlch1 * (2 * k0 - 1 - rr0 - d) +
         c.vlch2 * (2 * k0 - 2 - rr0 - e) +
         (if 1 <= d /\ 2 <= e then c.vrh * ug0 d (2 * k0 - 1 - rr0) e (2 * k0 - 2 - rr0) else 0) +
         (if c.hasDStar = true then c.vrf0 * uja c.mode c.dg f k0 rr0 else 0) +
         (if c.mode = 2 then c.vh11 * (2 * k0 - 2 - rr0) else 0)) * g:=by
  intro e d f o g k0 hk0 rr0 hrr0
  unfold ptOkFast at z
  have ad : (@Bool.casesOn (fun _=>Bool) (Nat.ble 1 d) false (Nat.ble 2 e)) = decide (1 <= d /\ 2 <= e):=by
    cases h1:Nat.ble 1 d <;> cases h2:Nat.ble 2 e
    . have a:=ble_false h1;simp[show ¬(1 <= d /\ 2 <= e) by omega]
    . have a:=ble_false h1;simp[show ¬(1 <= d /\ 2 <= e) by omega]
    . have b:=ble_false h2;simp[show ¬(1 <= d /\ 2 <= e) by omega]
    . have a:=Nat.ble_eq.mp h1;have b:=Nat.ble_eq.mp h2;simp[show 1 <= d /\ 2 <= e by omega]
  have ak : @Bool.rec (fun _=>ℕ) c.dStar (c.dStar.sub 1) (c.mode.beq 3) = f:=by
    dsimp only[f];cases h:c.mode.beq 3
    . change c.dStar = if (c.mode.beq 3) = true then _ else _;rw[h];rfl
    . change c.dStar - 1 = if (c.mode.beq 3) = true then _ else _;rw[h];rfl
  have ao : (maxN (@Bool.rec (fun _=>ℕ) 0 c.dStar c.hasDStar) (maxN c.d1 c.d2)).add 3 = o:=by
    dsimp only[o];change maxN (@Bool.rec (fun _=>ℕ) 0 c.dStar c.hasDStar) (maxN c.d1 c.d2) + 3 = _
    rw[maxN_eq,maxN_eq];cases c.hasDStar <;> rfl
  have ai : @Bool.rec (fun _=>ℕ) (c.m.mul c.m) 1 (c.m.beq 0) = g:=by
    dsimp only[g];cases h:c.m.beq 0
    . change c.m * c.m = if (c.m.beq 0) = true then 1 else _;rw[h];rfl
    . change 1 = if (c.m.beq 0) = true then 1 else _;rw[h];rfl
  have ap : @Bool.rec (fun _=>ℕ) ((@Bool.rec (fun _=>ℕ) (uunF c.m c.s) 0 (c.m.beq 0)).sub (uunF (c.m.sub k0) (c.s.sub 2))) 0 (c.m.beq 0) =
      rkDiffNat 2 c.m c.s k0:=by
    unfold rkDiffNat;cases h:c.m.beq 0
    . change uunF c.m c.s - uunF (c.m - k0) (c.s - 2) = if (c.m.beq 0) = true then 0 else uun c.m c.s - uun (c.m - k0) (c.s - 2)
      rw[h,uunF_eq,uunF_eq];rfl
    . change 0 = if (c.m.beq 0) = true then 0 else _;rw[h];rfl
  have ah : @Bool.rec (fun _=>Bool) false (!c.vrh.beq 0) (@Bool.rec (fun _=>Bool) false (Nat.ble 2 (c.d2.sub c.dg)) (Nat.ble 1 (c.d1.sub c.dg))) =
      (decide (1 <= d /\ 2 <= e) && (c.vrh != 0)):=by
    change @Bool.rec (fun _=>Bool) false (!c.vrh.beq 0) (@Bool.casesOn (fun _=>Bool) (Nat.ble 1 d) false (Nat.ble 2 e)) = _
    rw[ad];cases decide (1 <= d /\ 2 <= e) <;> rfl
  have ac : @Bool.rec (fun _=>Bool) false (!c.vrf0.beq 0) c.hasDStar =
      (c.hasDStar && (c.vrf0 != 0)):=by cases c.hasDStar <;> rfl
  have ab : @Bool.rec (fun _=>Bool) false (!c.vh11.beq 0) (c.mode.beq 2) =
      ((c.mode == 2) && (c.vh11 != 0)):=by
    cases h:c.mode.beq 2
    . change false = ((c.mode.beq 2) && (c.vh11 != 0));rw[h];rfl
    . change (!c.vh11.beq 0) = ((c.mode.beq 2) && (c.vh11 != 0));rw[h];rfl
  have i:=(allNatF_eq _ _).mp z k0 (by change k0 < (maxN (@Bool.rec (fun _=>ℕ) 0 c.dStar c.hasDStar) (maxN c.d1 c.d2)).add 3 + 1;rw[ao];omega)
  dsimp only at i
  rw[ak,ai,ap,ah,ac,ab,minN_eq,minN_eq,maxN_eq] at i
  have an:k0.add k0 = 2 * k0:=by change k0 + k0 = 2 * k0;omega
  rw[an] at i
  set rkN:=rkDiffNat 2 c.m c.s k0
  set h1U:=c.ua - max (min c.vg c.vh1 * (2 * k0 - 1)) (min c.vg (c.vh1 + c.vh2) * (2 * k0 - 2))
  set h1:=c.ua - (c.vg * rr0 + c.vh1 * (2 * k0 - 1 - rr0) + c.vh2 * (2 * k0 - 2 - rr0))
  set subTot :=
    c.vlcg * (ul8.charge c.d2 c.dg c.d1 rr0) +
    c.vlch1 * (2 * k0 - 1 - rr0 - d) +
    c.vlch2 * (2 * k0 - 2 - rr0 - e) +
    (if 1 <= d /\ 2 <= e then c.vrh * ug0 d (2 * k0 - 1 - rr0) e (2 * k0 - 2 - rr0) else 0) +
    (if c.hasDStar = true then c.vrf0 * uja c.mode c.dg f k0 rr0 else 0) +
    (if c.mode = 2 then c.vh11 * (2 * k0 - 2 - rr0) else 0)
  have x:h1 <= h1U:=uCNK c.ua c.vg c.vh1 c.vh2 k0 rr0 hrr0
  cases hU:Nat.ble (c.vx * rkN + h1U * g) c.unNum.toNat
  . change @Bool.rec (fun _=>Bool) _ true (Nat.ble (c.vx * rkN + h1U * g) c.unNum.toNat) = true at i
    rw[hU] at i
    have af : @Bool.rec (fun _=>Bool) false (@Bool.rec (fun _=>Bool) false (@Bool.rec (fun _=>Bool) false (f.ble ((2 * k0).add 2)) (Nat.blt 0 k0)) (!c.mode.beq 3))
        (c.hasDStar && (c.vrf0 != 0)) =
        ((c.hasDStar && (c.vrf0 != 0)) && !(c.mode == 3) && Nat.blt 0 k0 && Nat.ble f (2 * k0 + 2)):=by
      cases (c.hasDStar && (c.vrf0 != 0)) <;> cases (!c.mode.beq 3) <;> cases (Nat.blt 0 k0) <;> rfl
    change @Bool.rec (fun _=>Bool) _ true (skipKFast _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = true at i
    rw[af] at i
    set useRf:=(c.hasDStar && (c.vrf0 != 0)) && !(c.mode == 3) && Nat.blt 0 k0 && Nat.ble f (2 * k0 + 2)
    set need:=c.vx * rkN + h1U * g - c.unNum.toNat
    cases hsk:skipKFast c.dg d e f c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 g need
        (2 * k0) (2 * k0 - 1) (2 * k0 - 2) (c.dg * (2 * k0)) (f * c.dg)
        (decide (1 <= d /\ 2 <= e) && (c.vrh != 0)) useRf
    . change @Bool.rec (fun _=>Bool) (allNatF (2 * k0 + 1) _) true
        (skipKFast c.dg d e f c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 g need
          (2 * k0) (2 * k0 - 1) (2 * k0 - 2) (c.dg * (2 * k0)) (f * c.dg)
          (decide (1 <= d /\ 2 <= e) && (c.vrh != 0)) useRf) = true at i
      rw[hsk] at i
      have k:=(allNatF_eq _ _).mp i rr0 (by omega)
      have aj : @Bool.rec (fun _=>ℕ) (rr0.sub c.dg) (maxN (rr0.sub c.dg) (rr0.mod 2))
          (@Bool.rec (fun _=>Bool) false (@Bool.rec (fun _=>Bool) false (c.d1.beq 9) (c.dg.beq 8)) (c.d2.beq 8)) =
          ul8.charge c.d2 c.dg c.d1 rr0:=by
        unfold ul8.charge
        by_cases h1:c.d2 = 8 <;> by_cases h2:c.dg = 8 <;> by_cases h3:c.d1 = 9
        . rw[h1,h2,h3];change maxN (rr0 - 8) (rr0 % 2) = _;rw[maxN_eq];simp
        . have b3:c.d1.beq 9 = false:=nbeq_false h3
          rw[h1,h2,b3];simp[h3]
        . have r:c.dg.beq 8 = false:=nbeq_false h2
          rw[h1,r];simp[h2]
        . have r:c.dg.beq 8 = false:=nbeq_false h2
          rw[h1,r];simp[h2]
        . have l:c.d2.beq 8 = false:=nbeq_false h1
          rw[l];simp[h1]
        . have l:c.d2.beq 8 = false:=nbeq_false h1
          rw[l];simp[h1]
        . have l:c.d2.beq 8 = false:=nbeq_false h1
          rw[l];simp[h1]
        . have l:c.d2.beq 8 = false:=nbeq_false h1
          rw[l];simp[h1]
      rw[aj,ug0F_eq] at k
      set baseSub :=
        c.vlcg * ul8.charge c.d2 c.dg c.d1 rr0 +
        c.vlch1 * (2 * k0 - 1 - rr0 - d) +
        c.vlch2 * (2 * k0 - 2 - rr0 - e) +
        (@Bool.rec (fun _=>ℕ) 0
          (c.vrh * ug0 d (2 * k0 - 1 - rr0) e (2 * k0 - 2 - rr0))
          (decide (1 <= d /\ 2 <= e) && (c.vrh != 0))) +
        (@Bool.rec (fun _=>ℕ) 0 (c.vh11 * (2 * k0 - 2 - rr0)) ((c.mode == 2) && (c.vh11 != 0)))
      have aa:baseSub + (if c.hasDStar = true then c.vrf0 * uja c.mode c.dg f k0 rr0 else 0) = subTot:=by
        dsimp only[baseSub,subTot]
        have e1 : (@Bool.rec (fun _=>ℕ) 0
            (c.vrh * ug0 d (2 * k0 - 1 - rr0) e (2 * k0 - 2 - rr0))
            (decide (1 <= d /\ 2 <= e) && (c.vrh != 0))) =
            (if 1 <= d /\ 2 <= e then c.vrh * ug0 d (2 * k0 - 1 - rr0) e (2 * k0 - 2 - rr0) else 0):=by
          by_cases hp : 1 <= d /\ 2 <= e
          . by_cases n:c.vrh = 0
            . rw[n];simp[hp]
            . have hb : (decide (1 <= d /\ 2 <= e) && (c.vrh != 0)) = true:=by simp[hp,n]
              rw[hb,if_pos hp]
          . have hb : (decide (1 <= d /\ 2 <= e) && (c.vrh != 0)) = false:=by simp[hp]
            rw[hb,if_neg hp]
        have e2 : (@Bool.rec (fun _=>ℕ) 0 (c.vh11 * (2 * k0 - 2 - rr0)) ((c.mode == 2) && (c.vh11 != 0))) =
            (if c.mode = 2 then c.vh11 * (2 * k0 - 2 - rr0) else 0):=by
          by_cases hp:c.mode = 2
          . by_cases n:c.vh11 = 0
            . rw[n];simp[hp]
            . have hb : ((c.mode == 2) && (c.vh11 != 0)) = true:=by simp[hp,n]
              rw[hb,if_pos hp]
          . have hb : ((c.mode == 2) && (c.vh11 != 0)) = false:=by simp[hp]
            rw[hb,if_neg hp]
        rw[e1,e2];ac_rfl
      cases hB:Nat.ble (c.vx * rkN + h1 * g) (c.unNum.toNat + baseSub * g)
      . change (@Bool.casesOn (fun _=>Bool)
          (Nat.ble (c.vx * rkN + h1 * g) (c.unNum.toNat + baseSub * g))
          (@Bool.casesOn (fun _=>Bool) (c.hasDStar && (c.vrf0 != 0)) false
            (Nat.ble (c.vx * rkN + h1 * g)
              (c.unNum.toNat + (baseSub + c.vrf0 *
                (@Bool.casesOn (fun _=>ℕ) useRf
                  (ujaF c.mode c.dg f k0 rr0)
                  (c.dg * (2 * k0) + f * rr0 - f * c.dg))) * g)))
          true) = true at k
        rw[hB] at k
        cases hRf : (c.hasDStar && (c.vrf0 != 0))
        . rw[hRf] at k;cases k
        . rw[hRf] at k
          have hds:c.hasDStar = true:=by simp at hRf;exact hRf.1
          have am:=Nat.ble_eq.mp k
          have ae : (@Bool.casesOn (fun _=>ℕ) useRf
              (ujaF c.mode c.dg f k0 rr0)
              (c.dg * (2 * k0) + f * rr0 - f * c.dg)) <= uja c.mode c.dg f k0 rr0:=by
            cases hu:useRf
            . rw[ujaF_eq]
            . dsimp only[useRf] at hu
              simp only[Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at hu
              rcases hu with ⟨⟨⟨_,hm3⟩,hk0'⟩,hk'⟩
              have ag:c.dg * (2 * k0) = 2 * c.dg * k0:=by ring
              rw[ag]
              exact uja_ge_lin c.mode c.dg f k0 rr0 hm3 v (w hds) t
                (Nat.blt_eq.mp hk0') (Nat.ble_eq.mp hk')
          have p:baseSub + c.vrf0 * (@Bool.casesOn (fun _=>ℕ) useRf
              (ujaF c.mode c.dg f k0 rr0)
              (c.dg * (2 * k0) + f * rr0 - f * c.dg)) <= subTot:=by
            rw[<- aa,if_pos hds]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left c.vrf0 ae) baseSub
          exact am.trans (Nat.add_le_add_left (Nat.mul_le_mul_right g p) _)
      . have al:=Nat.ble_eq.mp hB
        have p:baseSub <= subTot:=by omega
        exact al.trans (Nat.add_le_add_left (Nat.mul_le_mul_right g p) _)
    ·
      have aq:need <= subTot * g:=by
        unfold skipKFast at hsk
        have j:=fun a b ha hb h=>linOk_sound c k0 g need a b rr0 v w t ha hb h
        set chk:=linOk c.dg d e f c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 g need
          (2 * k0 - 1) (2 * k0 - 2) (c.dg * (2 * k0)) (f * c.dg)
          (decide (1 <= d /\ 2 <= e) && (c.vrh != 0)) useRf
        dsimp only at hsk
        cases hc0:chk 0 (2 * k0)
        . rw[hc0] at hsk
          set p1:=minN (2 * k0) c.dg
          cases h1 : (@Bool.rec (fun _=>Bool) false (chk p1 (2 * k0)) (chk 0 p1))
          . rw[h1] at hsk
            set p2:=(2 * k0 - 2).sub e
            set p3:=(2 * k0 - 1).sub d
            set lo:=minN p1 p2
            set hi:=maxN p1 p2
            cases h2 : (@Bool.rec (fun _=>Bool) false
                (@Bool.rec (fun _=>Bool) false (chk hi (2 * k0)) (chk lo hi)) (chk 0 lo))
            . rw[h2] at hsk
              set lo2:=minN p1 p3
              set hi2:=maxN p1 p3
              have h3:chk 0 lo2 = true /\ chk lo2 hi2 = true /\ chk hi2 (2 * k0) = true:=by
                cases ca:chk 0 lo2 <;> rw[ca] at hsk
                . cases hsk
                . cases cb:chk lo2 hi2 <;> rw[cb] at hsk
                  . cases hsk
                  . exact ⟨rfl,rfl,hsk⟩
              rcases le_total rr0 lo2 with r1 | r1
              . exact j 0 lo2 (Nat.zero_le _) r1 h3.1
              . rcases le_total rr0 hi2 with r2 | r2
                . exact j lo2 hi2 r1 r2 h3.2.1
                . exact j hi2 (2 * k0) r2 hrr0 h3.2.2
            . have q : chk 0 lo = true /\ chk lo hi = true /\ chk hi (2 * k0) = true:=by
                cases ca:chk 0 lo <;> rw[ca] at h2
                . cases h2
                . cases cb:chk lo hi <;> rw[cb] at h2
                  . cases h2
                  . exact ⟨rfl,rfl,h2⟩
              rcases le_total rr0 lo with r1 | r1
              . exact j 0 lo (Nat.zero_le _) r1 q.1
              . rcases le_total rr0 hi with r2 | r2
                . exact j lo hi r1 r2 q.2.1
                . exact j hi (2 * k0) r2 hrr0 q.2.2
          . have y : chk 0 p1 = true /\ chk p1 (2 * k0) = true:=by
              cases ca:chk 0 p1 <;> rw[ca] at h1
              . cases h1
              . exact ⟨rfl,h1⟩
            rcases le_total rr0 p1 with r1 | r1
            . exact j 0 p1 (Nat.zero_le _) r1 y.1
            . exact j p1 (2 * k0) r1 hrr0 y.2
        . exact j 0 (2 * k0) (Nat.zero_le _) hrr0 hc0
      have hm:=Nat.mul_le_mul_right g x
      omega
  . have ar:=Nat.ble_eq.mp hU
    have hm:=Nat.mul_le_mul_right g x
    omega
private def exactAtF (w a W u:ℕ) : ℕ :=
  @Bool.casesOn (fun _=>ℕ) (Nat.ble u W) 0
    (let t:=Nat.sub W u
     let b:=Nat.div t a
     Nat.sub (Nat.mul (Nat.add b 1) (Nat.add (Nat.div t 2) 1))
             (Nat.div (Nat.mul (Nat.mul w b) (Nat.add b 1)) 2))
private lemma exactAtF_eq (w W u:ℕ) : exactAtF w (w + w) W u = uz0.exactAt w W u:=by
  unfold exactAtF uz0.exactAt;have a:w + w = 2 * w:=by omega
  cases h:Nat.ble u W
  . have d : ¬(u <= W):=by have:=ble_false h;omega
    simp only[d,↓reduceIte]
  . have c:u <= W:=Nat.ble_eq.mp h
    simp only[c,↓reduceIte];change (let t:=W - u;let b:=t / (w + w);(b + 1) * (t / 2 + 1) - w * b * (b + 1) / 2) = _
    rw[a]
private def exactCountLoop (w b a W s:ℕ) : ℕ -> ℕ -> ℕ
  | 0,acc=>acc
  | Nat.succ k,acc =>
    let u0:=Nat.mul k b;let c:=exactAtF w a W u0;let d:=@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0 (exactAtF w a W (Nat.add u0 w))
    exactCountLoop w b a W s k (Nat.add acc (Nat.add c d))
private lemma exactCountLoop_eq (w W s:ℕ) : ∀ n acc,
    exactCountLoop w (w - 1) (w + w) W s n acc =
    acc + uz0.fold (fun k=>uz0.exactAt w W (k * (w - 1)) +
      if k < s then uz0.exactAt w W (k * (w - 1) + w) else 0) n:=by
  intro n
  induction n with
  | zero=>intro acc;simp[exactCountLoop,uz0.fold]
  | succ k ih =>
    intro acc;simp only[exactCountLoop,uz0.fold,ih];rw[exactAtF_eq,exactAtF_eq]
    have a : (@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0 (uz0.exactAt w W (k * (w - 1) + w))) =
        (if k < s then uz0.exactAt w W (k * (w - 1) + w) else 0):=by
      cases h:Nat.blt k s
      . have b : ¬(k < s):=by have:=blt_false h;omega
        simp[b]
      . simp[Nat.blt_eq.mp h]
    change acc + (uz0.exactAt w W (k * (w - 1)) +
      (@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0 (uz0.exactAt w W (k * (w - 1) + w)))) + _ = _
    rw[a];omega
private def exactCountF (w W s:ℕ) : ℕ :=
  exactCountLoop w (Nat.sub w 1) (Nat.add w w) W s (Nat.add s 1) 0
private lemma exactCountF_eq (w W s:ℕ) : exactCountF w W s = uz0.exactCount w W s:=by unfold exactCountF uz0.exactCount;change exactCountLoop w (w - 1) (w + w) W s (s + 1) 0 = _;rw[exactCountLoop_eq,Nat.zero_add]
private def rowF (n a d:ℕ) : ℕ :=
  let t:=minN n (Nat.add (Nat.div a d) 1)
  Nat.sub (Nat.mul t a) (Nat.mul (Nat.div (Nat.mul t (Nat.sub t 1)) 2) d)
private lemma rowF_eq (n a d:ℕ) : rowF n a d = uz0.row n a d:=by unfold rowF uz0.row;simp only[minN_eq];rfl
private def sharpLoop (a c b d e s:ℕ) : ℕ -> ℕ -> ℕ
  | 0,acc=>acc
  | Nat.succ k,acc =>
    let u0:=Nat.mul k d;let f:=rowF a (Nat.sub c u0) b;let g:=@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0 (rowF a (Nat.sub c (Nat.add u0 e)) b)
    sharpLoop a c b d e s k (Nat.add acc (Nat.add f g))
private lemma sharpLoop_eq (w cap s D a:ℕ) : ∀ n acc,
    sharpLoop (cap / (w + w) + 1) a ((w + w) * D) ((w - 1) * D) (w * D) s n acc =
    acc + uz0.fold (fun k =>
      uz0.row (cap / (2 * w) + 1) (a - (k * (w - 1) + 0 * w) * D) (2 * w * D) +
      if k < s then uz0.row (cap / (2 * w) + 1) (a - (k * (w - 1) + 1 * w) * D) (2 * w * D) else 0) n:=by
  have b:w + w = 2 * w:=by omega
  intro n
  induction n with
  | zero=>intro acc;simp[sharpLoop,uz0.fold]
  | succ k ih =>
    intro acc;simp only[sharpLoop,uz0.fold,ih];rw[rowF_eq,rowF_eq];have h0:k * ((w - 1) * D) = (k * (w - 1) + 0 * w) * D:=by ring
    have h1:k * ((w - 1) * D) + w * D = (k * (w - 1) + 1 * w) * D:=by ring
    have c : (@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0
        (uz0.row (cap / (w + w) + 1) (a - (k * ((w - 1) * D) + w * D)) ((w + w) * D))) =
        (if k < s then uz0.row (cap / (2 * w) + 1) (a - (k * (w - 1) + 1 * w) * D) (2 * w * D) else 0):=by
      rw[b,h1]
      cases h:Nat.blt k s
      . have d : ¬(k < s):=by have:=blt_false h;omega
        simp[d]
      . simp[Nat.blt_eq.mp h]
    change acc + (uz0.row (cap / (w + w) + 1) (a - k * ((w - 1) * D)) ((w + w) * D) +
      (@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0
        (uz0.row (cap / (w + w) + 1) (a - (k * ((w - 1) * D) + w * D)) ((w + w) * D)))) + _ = _
    rw[c,b,h0];omega
private def sharpF (w cap s:ℕ)(z a:ℤ) : ℤ :=
  let D:=a.toNat;let d:=(Int.add z (Int.mul 2 a)).toNat;let b:=Nat.add (Nat.div cap (Nat.add w w)) 1;let c:=Nat.mul (Nat.add w w) D;let e:=Nat.mul (Nat.sub w 1) D;let f:=Nat.mul w D
  Int.mul (Int.mul (Int.ofNat (Nat.mul 4 w)) a)
    (Int.ofNat (sharpLoop b d c e f s (Nat.add s 1) 0))
private lemma sharpF_eq (w cap s:ℕ)(z a:ℤ) : sharpF w cap s z a = uz0.sharp w cap s z a:=by
  unfold sharpF uz0.sharp
  change (4 * w:ℕ) * a * (sharpLoop (cap / (w + w) + 1) (z + 2 * a).toNat ((w + w) * a.toNat)
    ((w - 1) * a.toNat) (w * a.toNat) s (s + 1) 0:ℕ) = _
  rw[sharpLoop_eq,Nat.zero_add];simp only[Nat.cast_mul,Nat.cast_ofNat]
private def intBle (a b:ℤ) : Bool :=
  @Int.casesOn (fun _=>Bool) a
    (fun m=>@Int.casesOn (fun _=>Bool) b (fun n=>Nat.ble m n) (fun _=>false))
    (fun m=>@Int.casesOn (fun _=>Bool) b (fun _=>true) (fun n=>Nat.ble n m))
private def intBlt (a b:ℤ) : Bool :=
  @Int.casesOn (fun _=>Bool) a
    (fun m=>@Int.casesOn (fun _=>Bool) b (fun n=>Nat.blt m n) (fun _=>false))
    (fun m=>@Int.casesOn (fun _=>Bool) b (fun _=>true) (fun n=>Nat.blt n m))
private def maxInt (a b:ℤ) : ℤ :=
  @Bool.casesOn (fun _=>ℤ) (intBle a b) a b
private lemma intBle_eq (a b:ℤ) : intBle a b = true ↔ a <= b:=by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n=>unfold intBle;simp only[Nat.ble_eq,Int.ofNat_eq_natCast];omega
    | negSucc n=>unfold intBle;simp only[Int.ofNat_eq_natCast,Int.negSucc_eq,Bool.false_eq_true,false_iff];omega
  | negSucc m =>
    cases b with
    | ofNat n=>unfold intBle;simp only[Int.ofNat_eq_natCast,Int.negSucc_eq,true_iff];omega
    | negSucc n=>unfold intBle;simp only[Nat.ble_eq,Int.negSucc_eq];omega
private lemma intBlt_eq (a b:ℤ) : intBlt a b = true ↔ a < b:=by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n=>unfold intBlt;simp only[Nat.blt_eq,Int.ofNat_eq_natCast];omega
    | negSucc n=>unfold intBlt;simp only[Int.ofNat_eq_natCast,Int.negSucc_eq,Bool.false_eq_true,false_iff];omega
  | negSucc m =>
    cases b with
    | ofNat n=>unfold intBlt;simp only[Int.ofNat_eq_natCast,Int.negSucc_eq,true_iff];omega
    | negSucc n=>unfold intBlt;simp only[Nat.blt_eq,Int.negSucc_eq];omega
private lemma maxInt_eq (a b:ℤ) : maxInt a b = max a b:=by unfold maxInt;cases h:intBle a b;{have c : ¬(a <= b):=fun hle=>Bool.false_ne_true (h.symm.trans ((intBle_eq a b).mpr hle));dsimp only;exact (max_eq_left (by omega)).symm};{dsimp only;exact (max_eq_right ((intBle_eq a b).mp h)).symm}
private def linNumF (c:T3Cert)(e f:ℤ)(l j:Bool)(g:ℤ)(m i k h:ℕ) : ℤ :=
  let d:=Int.ofNat (Nat.mul m h);let a:=Int.ofNat (Nat.mul k i);let uZ:=Int.ofNat (Nat.mul i h);let b:=Int.ofNat wY
  Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add
    (Int.neg (Int.mul (Int.mul (Int.ofNat c.ua) (Int.ofNat A)) uZ))
    (Int.mul (Int.ofNat c.vg) (Int.mul a b)))
    (Int.mul (Int.ofNat c.vh1) (Int.add (Int.mul (Int.sub (Int.sub d uZ) a) b) uZ)))
    (Int.mul (Int.ofNat c.vh2) (Int.add (Int.mul (Int.sub (Int.sub d (Int.mul 2 uZ)) a) b) (Int.mul 2 uZ))))
    (Int.mul (Int.ofNat c.vlcg) (Int.mul (Int.sub a (Int.mul (Int.ofNat c.dg) uZ)) b)))
    (Int.mul (Int.ofNat c.vlch1) (Int.add (Int.mul (Int.sub (Int.sub d (Int.mul (Int.add 1 e) uZ)) a) b) uZ)))
    (Int.mul (Int.ofNat c.vlch2) (Int.add (Int.mul (Int.sub (Int.sub d (Int.mul (Int.add 2 f) uZ)) a) b) (Int.mul 2 uZ))))
    (@Bool.casesOn (fun _=>ℤ) l 0
      (Int.mul (Int.ofNat c.vrh)
        (Int.add (Int.mul (Int.sub (Int.add (Int.mul f (Int.sub (Int.sub d uZ) a))
                                           (Int.mul e (Int.sub (Int.sub d (Int.mul 2 uZ)) a)))
                                  (Int.mul (Int.mul e f) uZ)) b)
                 (Int.mul (Int.add f (Int.mul 2 e)) uZ)))))
    (@Bool.casesOn (fun _=>ℤ) c.hasDStar 0
      (Int.mul (Int.ofNat c.vrf0)
        (Int.mul (Int.add (Int.mul (Int.ofNat c.dg) (Int.sub d (Int.mul g uZ)))
                          (Int.mul g a)) b))))
    (@Bool.casesOn (fun _=>ℤ) j 0
      (Int.mul (Int.ofNat c.vh11) (Int.add (Int.mul (Int.sub (Int.sub d (Int.mul 4 uZ)) a) b) uZ)))
private def uAAAPair (c:T3Cert)(l n:ℤ)(i f:Bool)(e k:ℤ)(d a q b:ℕ) : Bool :=
  let r:=Int.mul (linNumF c l n i f e d a c.dg 1) (Int.ofNat b);let t:=linNumF c l n i f e d a q b;let g:=maxInt r t;let uZ:=Int.ofNat (Nat.mul a b)
  @Bool.casesOn (fun _=>Bool) (Nat.beq c.m 0)
    (let W:=Nat.sub (Nat.mul (Nat.mul 2 A) c.m) 1
     let j:=Int.ofNat (Nat.mul (Nat.mul 8 wY) a);let h:=Int.ofNat (Nat.mul (Nat.mul 8 wY) (Nat.mul a a));let v:=exactCountF wY W c.s;let o:=Int.ofNat a;let sh:=sharpF wY W (Nat.sub c.s 2) (Int.sub (Int.mul (Int.ofNat W) o) (Int.mul (Int.ofNat d) (Int.ofNat wY))) o;let w:=Int.sub (Int.mul (Int.ofNat v) h) (maxInt h sh)
     let p:=Int.sub (Int.mul (Int.add (Int.mul (Int.mul c.unNum (Int.ofNat N)) uZ) (Int.mul g k)) j)
                           (Int.mul (Int.mul (Int.ofNat c.vx) w) (Int.ofNat b))
     let D:=Int.mul (Int.mul (Int.mul (Int.ofNat N) k) j) uZ
     intBlt (Int.mul p (Int.ofNat c.δDen))
            (Int.neg (Int.mul (Int.mul (Int.ofNat c.vx) (Int.ofNat c.δNum)) D)))
    (intBlt (Int.add (Int.mul (Int.mul c.unNum (Int.ofNat N)) uZ) g) 0)
lemma uAAAPair_sound (c:T3Cert)(g d p e:ℕ)(al : 0 < d)(af : 0 < e)(ak:c.m = 0 \/ 0 < c.δDen) :
    let l:ℕ:=c.d2 - c.dg;let k:ℕ:=c.d1 - c.dg;let j:Bool:=@Bool.casesOn (fun _=>Bool) (Nat.ble 1 k) false (Nat.ble 2 l)
    let o:Bool:=Nat.beq c.mode 2;let i:ℕ:=@Bool.casesOn (fun _=>ℕ) (Nat.beq c.mode 3) c.dStar (Nat.sub c.dStar 1)
    let f:ℤ:=Int.ofNat (@Bool.casesOn (fun _=>ℕ) (Nat.beq c.m 0) (Nat.mul c.m c.m) 1)
    uAAAPair c (Int.ofNat k) (Int.ofNat l) j o (Int.ofNat i) f g d p e = true ->
    uAAA c g d c.dg 1 = true /\ uAAA c g d p e = true:=by
  intro l k j o i f hp
  have ac:j = decide (1 <= c.d1 - c.dg /\ 2 <= c.d2 - c.dg):=by
    dsimp only[j,k,l]
    cases h1:Nat.ble 1 (c.d1 - c.dg) <;> cases h2:Nat.ble 2 (c.d2 - c.dg)
    . have a:=ble_false h1;simp[show ¬(1 <= c.d1 - c.dg /\ 2 <= c.d2 - c.dg) by omega]
    . have a:=ble_false h1;simp[show ¬(1 <= c.d1 - c.dg /\ 2 <= c.d2 - c.dg) by omega]
    . have b:=ble_false h2;simp[show ¬(1 <= c.d1 - c.dg /\ 2 <= c.d2 - c.dg) by omega]
    . have a:=Nat.ble_eq.mp h1;have b:=Nat.ble_eq.mp h2;simp[show 1 <= c.d1 - c.dg /\ 2 <= c.d2 - c.dg by omega]
  have ag : (Int.ofNat i) = if (c.mode == 3) = true then ((c.dStar - 1:ℕ) : ℤ) else (c.dStar:ℤ):=by
    dsimp only[i];cases h:Nat.beq c.mode 3
    . change (c.dStar:ℤ) = if (Nat.beq c.mode 3) = true then _ else _;rw[h];rfl
    . change ((c.dStar - 1:ℕ) : ℤ) = if (Nat.beq c.mode 3) = true then _ else _;rw[h];rfl
  have z:f = if (c.m == 0) = true then 1 else (c.m:ℤ) * (c.m:ℤ):=by
    dsimp only[f];cases h:Nat.beq c.m 0
    . change ((c.m * c.m:ℕ) : ℤ) = if (Nat.beq c.m 0) = true then 1 else _;rw[h];simp
    . change (1:ℤ) = if (Nat.beq c.m 0) = true then 1 else _;rw[h];rfl
  have q : ∀ cgN cgD:ℕ,
      linNumF c (Int.ofNat k) (Int.ofNat l) j o (Int.ofNat i) g d cgN cgD =
      (-(c.ua:ℤ) * (A:ℤ) * ((d:ℤ) * (cgD:ℤ)) +
       (c.vg:ℤ) * (((cgN:ℤ) * (d:ℤ)) * (wY:ℤ)) +
       (c.vh1:ℤ) * ((((g:ℤ) * (cgD:ℤ)) - ((d:ℤ) * (cgD:ℤ)) - ((cgN:ℤ) * (d:ℤ))) * (wY:ℤ) + ((d:ℤ) * (cgD:ℤ))) +
       (c.vh2:ℤ) * ((((g:ℤ) * (cgD:ℤ)) - 2 * ((d:ℤ) * (cgD:ℤ)) - ((cgN:ℤ) * (d:ℤ))) * (wY:ℤ) + 2 * ((d:ℤ) * (cgD:ℤ))) +
       (c.vlcg:ℤ) * ((((cgN:ℤ) * (d:ℤ)) - (c.dg:ℤ) * ((d:ℤ) * (cgD:ℤ))) * (wY:ℤ)) +
       (c.vlch1:ℤ) * ((((g:ℤ) * (cgD:ℤ)) - (1 + ((c.d1 - c.dg:ℕ) : ℤ)) * ((d:ℤ) * (cgD:ℤ)) - ((cgN:ℤ) * (d:ℤ))) * (wY:ℤ) + ((d:ℤ) * (cgD:ℤ))) +
       (c.vlch2:ℤ) * ((((g:ℤ) * (cgD:ℤ)) - (2 + ((c.d2 - c.dg:ℕ) : ℤ)) * ((d:ℤ) * (cgD:ℤ)) - ((cgN:ℤ) * (d:ℤ))) * (wY:ℤ) + 2 * ((d:ℤ) * (cgD:ℤ))) +
       (if 1 <= c.d1 - c.dg /\ 2 <= c.d2 - c.dg then
         (c.vrh:ℤ) * ((((c.d2 - c.dg:ℕ) : ℤ) * (((g:ℤ) * (cgD:ℤ)) - ((d:ℤ) * (cgD:ℤ)) - ((cgN:ℤ) * (d:ℤ))) +
           ((c.d1 - c.dg:ℕ) : ℤ) * (((g:ℤ) * (cgD:ℤ)) - 2 * ((d:ℤ) * (cgD:ℤ)) - ((cgN:ℤ) * (d:ℤ))) -
           ((c.d1 - c.dg:ℕ) : ℤ) * ((c.d2 - c.dg:ℕ) : ℤ) * ((d:ℤ) * (cgD:ℤ))) * (wY:ℤ) +
          (((c.d2 - c.dg:ℕ) : ℤ) + 2 * ((c.d1 - c.dg:ℕ) : ℤ)) * ((d:ℤ) * (cgD:ℤ))) else 0) +
       (if c.hasDStar = true then
         (c.vrf0:ℤ) * (((c.dg:ℤ) * (((g:ℤ) * (cgD:ℤ)) - (if (c.mode == 3) = true then ((c.dStar - 1:ℕ) : ℤ) else (c.dStar:ℤ)) * ((d:ℤ) * (cgD:ℤ))) +
           (if (c.mode == 3) = true then ((c.dStar - 1:ℕ) : ℤ) else (c.dStar:ℤ)) * ((cgN:ℤ) * (d:ℤ))) * (wY:ℤ)) else 0) +
       (if (c.mode == 2) = true then
         (c.vh11:ℤ) * ((((g:ℤ) * (cgD:ℤ)) - 4 * ((d:ℤ) * (cgD:ℤ)) - ((cgN:ℤ) * (d:ℤ))) * (wY:ℤ) + ((d:ℤ) * (cgD:ℤ))) else 0)):=by
    intro cgN cgD;unfold linNumF;dsimp only;rw[ac,ag]
    have v : ∀ (b:Bool) (x:ℤ),@Bool.rec (fun _=>ℤ) 0 x b = if b = true then x else 0:=by
      intro b x;cases b <;> rfl
    rw[v,v,v];simp only[decide_eq_true_eq]
    have ab : ∀ a b:ℕ,(Int.ofNat (a.mul b)) = (a:ℤ) * (b:ℤ):=fun a b=>by
      change ((a * b:ℕ) : ℤ) = _;push_cast;rfl
    have aj : ∀ a b c:ℤ,((a.mul b).mul c).neg = -a * b * c:=fun a b c=>by
      change -((a * b) * c) = _;ring
    simp only[ab,aj,Int.ofNat_eq_natCast]
    rfl
  unfold uAAAPair at hp
  set linA0:=linNumF c (Int.ofNat k) (Int.ofNat l) j o (Int.ofNat i) g d c.dg 1
  set linB:=linNumF c (Int.ofNat k) (Int.ofNat l) j o (Int.ofNat i) g d p e
  set linMax:=maxInt (linA0 * (e:ℤ)) linB
  have ah:linA0 * (e:ℤ) <= linMax:=by dsimp only[linMax];rw[maxInt_eq];exact le_max_left _ _
  have ai:linB <= linMax:=by dsimp only[linMax];rw[maxInt_eq];exact le_max_right _ _
  have am : (0:ℤ) < (e:ℤ):=by exact_mod_cast af
  by_cases r:c.m = 0
  . have n:Nat.beq c.m 0 = true:=by rw[r];rfl
    change (@Bool.casesOn (fun _=>Bool) (Nat.beq c.m 0) _
      (intBlt (c.unNum * (N:ℤ) * ((d * e:ℕ) : ℤ) + linMax) 0)) = true at hp
    rw[n] at hp;have w:=(intBlt_eq _ _).mp hp
    push_cast at w
    constructor <;> (unfold uAAA;dsimp only;rw[show (c.m == 0) = true from n];simp only[↓reduceIte,decide_eq_true_eq])
    . rw[<- q c.dg 1]
      have h1 : (c.unNum * (N:ℤ) * ((d:ℤ) * (1:ℕ)) + linA0) * (e:ℤ) < 0:=by
        have : (c.unNum * (N:ℤ) * ((d:ℤ) * (1:ℕ)) + linA0) * (e:ℤ) =
            c.unNum * (N:ℤ) * ((d:ℤ) * (e:ℤ)) + linA0 * (e:ℤ):=by ring
        linarith
      nlinarith
    . rw[<- q p e]
      linarith
  . have n:Nat.beq c.m 0 = false:=nbeq_false r
    have ao : (0:ℤ) < (c.δDen:ℤ):=by
      rcases ak with h0 | hp';exact absurd h0 r;exact_mod_cast hp'
    have ap : (0:ℤ) < f:=by
      rw[z,show (c.m == 0) = false from n];simp only[Bool.false_eq_true,↓reduceIte]
      have : (0:ℤ) < (c.m:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero r
      positivity
    have an : (0:ℤ) < 8 * (wY:ℤ) * (d:ℤ):=by
      have hw : (0:ℤ) < (wY:ℤ):=by decide
      have hc : (0:ℤ) < (d:ℤ):=by exact_mod_cast al
      positivity
    change (@Bool.casesOn (fun _=>Bool) (Nat.beq c.m 0) _ _) = true at hp
    rw[n] at hp;have w:=(intBlt_eq _ _).mp hp
    have ad :
        ((exactCountF wY (2 * A * c.m - 1) c.s:ℕ) : ℤ) * ((8 * wY * (d * d) : ℕ) : ℤ) -
          maxInt ((8 * wY * (d * d) : ℕ) : ℤ)
            (sharpF wY (2 * A * c.m - 1) (c.s - 2)
              (((2 * A * c.m - 1:ℕ) : ℤ) * (d:ℤ) - (g:ℤ) * (wY:ℤ)) (d:ℤ)) =
        vquotNum 2 c.m c.s (g:ℤ) (d:ℤ):=by
      unfold vquotNum pointEnabled;simp only[↓reduceIte,exactCountF_eq,sharpF_eq,maxInt_eq]
      push_cast;ring_nf
    have aa :
        (((c.unNum * (N:ℤ) * ((d * e:ℕ) : ℤ) + linMax * f) * ((8 * wY * d:ℕ) : ℤ) -
          (c.vx:ℤ) *
            (((exactCountF wY (2 * A * c.m - 1) c.s:ℕ) : ℤ) * ((8 * wY * (d * d) : ℕ) : ℤ) -
              maxInt ((8 * wY * (d * d) : ℕ) : ℤ)
                (sharpF wY (2 * A * c.m - 1) (c.s - 2)
                  (((2 * A * c.m - 1:ℕ) : ℤ) * (d:ℤ) - (g:ℤ) * (wY:ℤ)) (d:ℤ))) *
            (e:ℤ)) * (c.δDen:ℤ)) <
        -((c.vx:ℤ) * (c.δNum:ℤ) * ((N:ℤ) * f * ((8 * wY * d:ℕ) : ℤ) * ((d * e:ℕ) : ℤ))):=w
    rw[ad] at aa
    have au :
        (((c.unNum * (N:ℤ) * ((d:ℤ) * (e:ℤ)) + linMax * f) * (8 * (wY:ℤ) * (d:ℤ)) -
          (c.vx:ℤ) * vquotNum 2 c.m c.s (g:ℤ) (d:ℤ) * (e:ℤ)) * (c.δDen:ℤ)) <
        -((c.vx:ℤ) * (c.δNum:ℤ) * ((N:ℤ) * f * (8 * (wY:ℤ) * (d:ℤ)) * ((d:ℤ) * (e:ℤ)))):=by
      simpa only[Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using aa
    have y : (c.m:ℤ) * (c.m:ℤ) = f:=by
      rw[z,show (c.m == 0) = false from n];rfl
    constructor <;> (unfold uAAA;dsimp only;rw[show (c.m == 0) = false from n];simp only[Bool.false_eq_true,↓reduceIte,decide_eq_true_eq])
    . rw[<- q c.dg 1,y]
      have t : 0 < f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ):=by positivity
      have ab :
          (((c.unNum * (N:ℤ) * ((d:ℤ) * (1:ℕ)) + linA0 * f) * (8 * (wY:ℤ) * (d:ℤ)) -
            (c.vx:ℤ) * vquotNum 2 c.m c.s (g:ℤ) (d:ℤ) * (1:ℕ)) * (c.δDen:ℤ)) * (e:ℤ) <
          (-((c.vx:ℤ) * (c.δNum:ℤ) * ((N:ℤ) * f * (8 * (wY:ℤ) * (d:ℤ)) * ((d:ℤ) * (1:ℕ))))) * (e:ℤ):=by
        have ae:linA0 * (e:ℤ) * (f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ)) <=
            linMax * (f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ)) :=
          mul_le_mul_of_nonneg_right ah t.le
        have aq :
            (((c.unNum * (N:ℤ) * ((d:ℤ) * (1:ℕ)) + linA0 * f) * (8 * (wY:ℤ) * (d:ℤ)) -
              (c.vx:ℤ) * vquotNum 2 c.m c.s (g:ℤ) (d:ℤ) * (1:ℕ)) * (c.δDen:ℤ)) * (e:ℤ) -
            (((c.unNum * (N:ℤ) * ((d:ℤ) * (e:ℤ)) + linMax * f) * (8 * (wY:ℤ) * (d:ℤ)) -
              (c.vx:ℤ) * vquotNum 2 c.m c.s (g:ℤ) (d:ℤ) * (e:ℤ)) * (c.δDen:ℤ)) =
            (linA0 * (e:ℤ) - linMax) * (f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ)):=by push_cast;ring
        have ar :
            (-((c.vx:ℤ) * (c.δNum:ℤ) * ((N:ℤ) * f * (8 * (wY:ℤ) * (d:ℤ)) * ((d:ℤ) * (1:ℕ))))) * (e:ℤ) =
            -((c.vx:ℤ) * (c.δNum:ℤ) * ((N:ℤ) * f * (8 * (wY:ℤ) * (d:ℤ)) * ((d:ℤ) * (e:ℤ)))):=by push_cast;ring
        linarith
      nlinarith
    . rw[<- q p e,y]
      have t : 0 < f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ):=by positivity
      have ae:linB * (f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ)) <=
          linMax * (f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ)) :=
        mul_le_mul_of_nonneg_right ai t.le
      have hid :
          (((c.unNum * (N:ℤ) * ((d:ℤ) * (e:ℤ)) + linB * f) * (8 * (wY:ℤ) * (d:ℤ)) -
            (c.vx:ℤ) * vquotNum 2 c.m c.s (g:ℤ) (d:ℤ) * (e:ℤ)) * (c.δDen:ℤ)) -
          (((c.unNum * (N:ℤ) * ((d:ℤ) * (e:ℤ)) + linMax * f) * (8 * (wY:ℤ) * (d:ℤ)) -
            (c.vx:ℤ) * vquotNum 2 c.m c.s (g:ℤ) (d:ℤ) * (e:ℤ)) * (c.δDen:ℤ)) =
          (linB - linMax) * (f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ)):=by ring
      linarith
noncomputable def uAD6 (c:T3Cert):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 || c.dg == 0 || c.dg>c.d1 || c.dg>c.d2 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.dg % 2 != 0 then false
 else if c.hasDStar && (if c.mode == 3 then c.dStar<=1 else c.dStar == 0) then false
 else if c.mode == 3 && (!c.hasDStar || c.dStar == 0 || (c.dStar-1) % 2 != 0) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else if decide (c.unNum<0) then false
 else
  let b:ℕ:=c.d2-c.dg;let a:ℕ:=c.d1-c.dg;let v:Bool:=decide (1<=a/\2<=b);let r:Bool:=(c.mode == 2);let n:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar;let l:ℕ:=max (if c.hasDStar then c.dStar else 0) (max c.d1 c.d2)+3;let q:ℕ:=if c.m == 0 then 1 else c.m*c.m;let mDen:ℤ:=(q:ℤ);let g:ℤ:=ujd 2 c.m c.s l-ujd 2 c.m c.s (l-1)
  let o:Bool:=
   (c.vx:ℤ)*g <=
    (2*(c.vlch1:ℤ)+2*(c.vlch2:ℤ) +
     (if v then 2*((a:ℤ)+(b:ℤ))*(c.vrh:ℤ) else 0) +
     (if c.hasDStar then 2*(c.dg:ℤ)*(c.vrf0:ℤ) else 0) +
     (if r then 2*(c.vh11:ℤ) else 0))*mDen
  let p:Bool:=
   (c.vx:ℤ)*g <=
    (2*(c.vlcg:ℤ) +
     (if c.hasDStar then 2*((c.dg:ℤ)+(n:ℤ))*(c.vrf0:ℤ) else 0))*mDen
  let x:Bool:=ptOkFast c;let i:ℕ:=max (2+b) (1+a)
  let f (cNum cDen:ℕ):ℕ × ℕ:=
   let d:=wY*cDen;let k:=wY*cNum+2*cDen;let y:=(c.dg+i)*d
   if k<=y then (c.dg,1)
   else (k-i*d,d)
  let (cgLoHiN,cgLoHiD):=f c.cLoNum c.cLoDen;let (cgHiHiN,cgHiHiD):=f c.cHiNum c.cHiDen;let h:Bool:=@Bool.casesOn (fun _=>Bool) (Nat.ble 1 a) false (Nat.ble 2 b)
  let e:ℕ:=@Bool.casesOn (fun _=>ℕ) (Nat.beq c.mode 3) c.dStar (Nat.sub c.dStar 1)
  let j:ℤ:=Int.ofNat (@Bool.casesOn (fun _=>ℕ) (Nat.beq c.m 0) (Nat.mul c.m c.m) 1)
  let w:Bool:=
   uAAAPair c (Int.ofNat a) (Int.ofNat b) h (Nat.beq c.mode 2) (Int.ofNat e) j c.cLoNum c.cLoDen cgLoHiN cgLoHiD &&
   uAAAPair c (Int.ofNat a) (Int.ofNat b) h (Nat.beq c.mode 2) (Int.ofNat e) j c.cHiNum c.cHiDen cgHiHiN cgHiHiD
  let t:Bool:=
   if c.m == 0 then true
   else checkPrice 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1
  o && p && x && w && t
