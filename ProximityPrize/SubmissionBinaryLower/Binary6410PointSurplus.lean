import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.WeightedQuadraticK6410
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ukI
open Polynomial ubi ubw umb ucq
open ubl
open ukM (A)
open u1Q (enabled upper a8U u5v cMx cMy cMw)
open usf
open Og
open uke
open u1P
open ubx (linePow ufs)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BCHKSSubstitutionVanish uiw Fa
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
private def en8 (_ _ _:ℕ):Bool:=true
def aqM (d m s:ℕ) (c:ℚ):ℚ:=
 if en8 d m s then
  let W:=2*A*m-1
  ((udw wY W s:ℚ)-a8U wY W (s-d) ((W:ℚ)-c*wY))/((N:ℚ)*m*m)
 else uwN.aqM (2*A*m-1) d m s c
def aS1 (d m s:ℕ) (b a:ℤ):ℤ:=
 if en8 d m s then
  let W:=2*A*m-1
  (uz0.bsi wY W s:ℤ)*(8*(wY:ℤ)*a*a)-
   max (8*(wY:ℤ)*a*a) (uz0.sharp wY W (s-d) ((W:ℤ)*a-b*wY) a)
 else
  let W:=2*A*m-1
  (uz0.bsi wY W s:ℤ)*(8*(wY:ℤ)*a*a)-
   Og.dqT wY (s-d) ((W:ℤ)*a-b*wY) a
lemma u9G (d m s:ℕ) (p:0< m) {e f c:ℚ}
  (j:e<=c) (h:c<=f) (k:e< f):
  let t:=(c-e)/(f-e)
  (1-t)*aqM d m s e+t*aqM d m s f<=aqM d m s c:=by
 intro t
 unfold aqM
 split_ifs
 ·let W:=2*A*m-1
  let D:ℚ:=(N:ℚ)*m*m
  have u:(0:ℚ)< N:=by decide
  have q:(0:ℚ)< m:=by exact_mod_cast p
  have g:0< D:=by dsimp[D];positivity
  have b:0< f-e:=sub_pos.mpr k
  have n:0<=t:=div_nonneg (sub_nonneg.mpr j) b.le
  have o:t<=1:=(div_le_one b).mpr (sub_le_sub_right h e)
  have x:c=(1-t)*e+t*f:=by dsimp[t];field_simp[b.ne'];ring
  have w:((W:ℚ)-c*wY)=(1-t)*((W:ℚ)-e*wY)+t*((W:ℚ)-f*wY):=by
   rw[x]
   ring
  have a:=cMx wY W (s-d) ((W:ℚ)-e*wY) ((W:ℚ)-f*wY) t n o
  rw[<-w] at a
  change (1-t)*(((udw wY W s:ℚ)-a8U wY W (s-d) ((W:ℚ)-e*wY))/D)+
   t*(((udw wY W s:ℚ)-a8U wY W (s-d) ((W:ℚ)-f*wY))/D)<=_
  rw[show ∀ v l r:ℚ,(1-t)*((v-l)/D)+t*((v-r)/D)=(v-((1-t)*l+t*r))/D from
   fun _ _ _=>by ring]
  exact div_le_div_of_nonneg_right (sub_le_sub_left a _) g.le
 ·exact uwN.u9G _ d m s p j h k
lemma drG (d m s WF:ℕ) (g:0< m) (e:WF<=2*A*m-1)
  {c:ℚ} (f:c*wY<=WF):
  aqM d m s c <=
   ((udw wY (2*A*m-1) s-udw wY (2*A*m-1-WF) (s-d):ℕ):ℚ)/
    ((N:ℚ)*m*m):=by
 unfold aqM
 split_ifs
 ·let W:=2*A*m-1
  have sub_le:((W-WF:ℕ):ℚ)<=(W:ℚ)-c*wY:=by rw[Nat.cast_sub e];linarith only[f]
  have b:=cMy wY W (W-WF) (s-d) ((W:ℚ)-c*wY) (by decide) (Nat.sub_le _ _) sub_le
  have a:(udw wY W s:ℚ)-(udw wY (W-WF) (s-d):ℚ) <=
    ((udw wY W s-udw wY (W-WF) (s-d):ℕ):ℚ):=by
   by_cases h:udw wY (W-WF) (s-d)<=udw wY W s
   ·rw[Nat.cast_sub h]
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)
  exact div_le_div_of_nonneg_right ((sub_le_sub_left (b.trans (le_max_right (1:ℚ) _)) _).trans a) (by positivity)
 ·have h:=uwN.drG _ d m s WF g e f
  exact h.trans (div_le_div_of_nonneg_right (by
   by_cases h:udw wY (2*A*m-1-WF) (s-d)<=udw wY (2*A*m-1) s
   ·rw[Nat.cast_sub h]
   ·rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact sub_nonpos_of_le (by exact_mod_cast le_of_not_ge h)) (by positivity))
lemma fwL (d m s:ℕ) (k:0< m) (b a:ℤ) (c:0< a):
  (aS1 d m s b a:ℚ)/(Og.bO8 m a:ℚ)=
   aqM d m s ((b:ℚ)/a):=by
 unfold aS1 aqM
 simp only[uz0.dh3,uz0.iOZ wY _ _ _ _ (by decide) c]
 split_ifs
 ·unfold Og.bO8
  let W:=2*A*m-1
  have e:(0:ℚ)< a:=by exact_mod_cast c
  have j:(0:ℚ)< wY:=by decide
  have h:(0:ℚ)< N:=by decide
  have g:(0:ℚ)< m:=by exact_mod_cast k
  have f:(W:ℚ)-(b:ℚ)/a*wY =
    ((((W:ℤ)*a-b*wY:ℤ):ℚ))/a:=by
   push_cast
   field_simp[e.ne']
  change _=((udw wY W s:ℚ)-a8U wY W (s-d) ((W:ℚ)-(b:ℚ)/a*wY))/_
  rw[f,<-cMw wY W (s-d) _ a (by decide) c]
  unfold u5v
  push_cast
  field_simp[e.ne',j.ne',h.ne',g.ne']
  ring
 ·unfold Og.bO8 uwN.aqM
  let W:=2*A*m-1
  have e:(0:ℚ)< a:=by exact_mod_cast c
  have j:(0:ℚ)< wY:=by decide
  have h:(0:ℚ)< N:=by decide
  have g:(0:ℚ)< m:=by exact_mod_cast k
  have f:(W:ℚ)-(b:ℚ)/a*wY =
    ((((W:ℤ)*a-b*wY:ℤ):ℚ))/a:=by
   push_cast
   field_simp[e.ne']
  change _=((udw wY W s:ℚ)-uqX wY ((W:ℚ)-(b:ℚ)/a*wY) (s-d))/_
  rw[f,<-Og.hTC wY (s-d) (by decide) _ _ c]
  push_cast
  field_simp[e.ne',j.ne',h.ne',g.ne']
  ring
lemma hTE (d m s W_F:ℕ) (g:0 < m)
  {c:ℚ} (j:c*(wY:ℚ)<=(W_F:ℚ)):
  aqM d m s c <=
   ((udw wY (2*A*m-1) s-udw wY (2*A*m-1-W_F) (s-d):ℕ):ℚ) /
    ((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
 by_cases h:W_F<=2*A*m-1
 ·exact drG d m s W_F g h j
 ·have f:2*A*m-1-W_F=0:=by omega
  rw[f,u9F wY (s-d) (by norm_num[wY])]
  have b:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
   have l:(0:ℚ)<(N:ℚ):=by norm_num[N]
   have k:(0:ℚ)<(m:ℚ):=by exact_mod_cast g
   positivity
  have e:(1:ℚ)<=uqX wY (((2*A*m-1:ℕ):ℚ)-c*(wY:ℚ)) (s-d):=
   l7E wY _ (s-d) (by norm_num[wY])
  have a:1<=udw wY (2*A*m-1) s:=by
   have:=bNf wY s (by norm_num[wY]) (Nat.zero_le (2*A*m-1))
   rwa [u9F wY s (by norm_num[wY])] at this
  unfold aqM
  split_ifs
  ·apply div_le_div_of_nonneg_right _ b.le
   rw[Nat.cast_sub a,Nat.cast_one]
   unfold u1Q.a8U
   linarith only[le_max_left (1:ℚ)
    (u1Q.upper wY (2*A*m-1) (s-d) (((2*A*m-1:ℕ):ℚ)-c*wY))]
  ·unfold uwN.aqM
   apply div_le_div_of_nonneg_right _ b.le
   rw[Nat.cast_sub a,Nat.cast_one]
   linarith only[e]
def dtW (m:ℕ):ℕ:=2*A*m-1
def cOm (d m s b a:ℕ):ℕ:=
 (d*dtW m+s*(aSS (b*wY) a-d*(wY-1)))/wY
def u8m (d:ℕ):ℕ:=if d=1 then 468 else 195
def fwJ (w W s:ℕ):ℕ:=uz0.bsi w W s
lemma mez (w W s:ℕ):fwJ w W s=udw w W s:=
 uz0.dh3 w W s
def ed4 (r u v m a b:ℕ):ℕ:=
 aSS ((r*u*N+v)*b) (N*m*m*a) + 1
lemma ljw (r u v m a b:ℕ) (q:0 < m) (l:0 < a) (o:0 < b):
 ((r:ℚ)*u+(v:ℚ)/N)/((m:ℚ)*m*((a:ℚ)/b)) + 1<=(ed4 r u v m a b:ℚ):=by
 have j:0 < N:=by decide
 have g:0 < N*m*m*a:=by positivity
 have d (x y:ℕ) (hy:0 < y):x<=aSS x y * y:=by
  unfold aSS
  have f:=Nat.mod_lt (x+y-1) hy
  have e:=Nat.mod_add_div (x+y-1) y
  rw[Nat.mul_comm ((x+y-1)/y)]
  omega
 have h:=d ((r*u*N+v)*b) _ g
 let c:=aSS ((r*u*N+v)*b) (N*m*m*a)
 have cast:((r:ℚ)*u*N+v)*b<=(c:ℚ)*((N:ℚ)*m*m*a):=by
  exact_mod_cast h
 unfold ed4
 rw[Nat.cast_add,Nat.cast_one]
 refine add_le_add ?_ le_rfl
 change ((r:ℚ)*u+(v:ℚ)/N)/((m:ℚ)*m*((a:ℚ)/b))<=(c:ℚ)
 have k:(0:ℚ)<N:=by exact_mod_cast j
 have s:(0:ℚ)<m:=by exact_mod_cast q
 have n:(0:ℚ)<a:=by exact_mod_cast l
 have p:(0:ℚ)<b:=by exact_mod_cast o
 field_simp
 linarith only[cast]
lemma lkj (r u q x v m a b:ℕ) (e:0 < m) (c:0 < a) (d:0 < b):
 ((r:ℚ)*u+(q:ℚ)*x*v/N)/((m:ℚ)*m*((a:ℚ)/b)) + 1<=(ed4 r u (q*x*v) m a b:ℚ):=by
 have h:=ljw r u (q*x*v) m a b e c d
 simpa only[Nat.cast_mul] using h
def cqX (d m s b a δNum δDen q:ℕ):ℕ:=
 let W:=dtW m
 let V:=fwJ wY W s-fwJ wY (W-aSS (b*wY) a) (s-d)
 max ((u8m d)+q*(W/wY))
  (ed4 (uun m (s-d)) (u8m d) (q*(W/wY)*V) m δNum δDen)
def bOr (d:ℕ):ℕ:=
 if d=1 then 1199999999999979000 else 8999990000000000000
def u2i (q B H:ℕ):ℕ:=
 ((2*B-1)*H+q*1048576*B)*427846+
  1048577*(q*B+H*(1+2097149*(2*B-1)+2*(B-2097151)))
lemma fuW (q B H L:ℕ) (c:0 < B) (h:u2i q B H<=L*427846):
 urM.uhQ q B H<=(L:ℚ):=by
 have b:(u2i q B H:ℚ)<=((L*427846:ℕ):ℚ):=by exact_mod_cast h
 have a:1<=2*B:=by omega
 unfold u2i at b
 push_cast [Nat.cast_sub a] at b
 change (2*(B:ℚ)-1)*(H:ℚ) + (((1048577:ℕ):ℚ)/((427846:ℕ):ℚ)) *
     ((q:ℚ)*(B:ℚ)+(H:ℚ)*(1+(2*((1048575:ℕ):ℚ)-1)*(2*(B:ℚ)-1)+
       2*((B-2097151:ℕ):ℚ))) + (q:ℚ)*((1048576:ℕ):ℚ)*(B:ℚ)<=(L:ℚ)
 simp only[Nat.cast_ofNat]
 linarith only[b]
def a5h (d m s b a δNum δDen q:ℕ):Bool:=
 let H:=d*cqX d m s b a δNum δDen q+s*(u8m d)
 let B:=cOm d m s b a
 decide (0 < B/\H<=bOr d/\u2i q B H<=bOr d*427846/\B<=1_500_000_000_000)
lemma hG8 {d m s b a δNum δDen q:ℕ}
 (c:a5h d m s b a δNum δDen q=true):
 let H:=d*cqX d m s b a δNum δDen q+s*(u8m d)
 let B:=cOm d m s b a
 max (H:ℚ) (urM.uhQ q B H)<=(bOr d:ℚ)/\B<=1_500_000_000_000:=by
 unfold a5h at c
 obtain⟨pos,ht,hp,deg⟩ := of_decide_eq_true c
 exact⟨max_le (Nat.cast_le.mpr ht) (fuW _ _ _ _ pos hp),deg⟩
def eee (c:bnb) (j h:ℕ):Bool:=
 let l:ℕ:=max c.d0Eff (c.d1+1)
 let e:Bool:=decide (2<=c.d1)
 let g:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 let k:ℤ:=(j:ℤ)
 let b:ℤ:=(h:ℤ)
 let a:ℤ:=
  -(c.ua:ℤ)*(A:ℤ)*b +
  (c.vf1:ℤ)*((k-b)*(wY:ℤ)+b) +
  (c.vlc1:ℤ)*((k-(1+(c.d1:ℤ))*b)*(wY:ℤ)+b) +
  if e then
   (c.vres:ℤ)*(((c.d1:ℤ)*k+(l:ℤ)*(k-(1+(c.d1:ℤ))*b))*(wY:ℤ)+(l:ℤ)*b)
  else 0
 if c.m == 0 then
  c.unNum*(N:ℤ)*b+a<0
 else
  let n:ℤ:=aS1 1 c.m c.s k b
  let d:ℤ:=8*(wY:ℤ)*b
  let f:ℤ:=
   (c.unNum*(N:ℤ)*b+a*g)*d-(c.vx:ℤ)*n
  let D:ℤ:=(N:ℤ)*g*d*b
  f*(c.δDen:ℤ) < -((c.vx:ℤ)*(c.δNum:ℤ)*D)
noncomputable def u1l (c:bnb):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<1 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else
  let p:ℕ:=max c.d0Eff (c.d1+1)
  let l:ℕ:=p+3
  let a:Bool:=decide (2<=c.d1)
  let f:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
  let b:ℤ:=ujd 1 c.m c.s l-ujd 1 c.m c.s (l-1)
  let e:Bool:=
   (c.vx:ℤ)*b <=
    (2*(c.vlc1:ℤ)+if a then 2*((c.d1:ℤ)+(p:ℤ))*(c.vres:ℤ) else 0)*f
  let j:Bool:=
   cU4 (l+1) fun k=>
    let o:ℤ:=ujd 1 c.m c.s k
    let q:ℤ:=max 0 ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k-1:ℕ):ℤ))
    let d:ℤ:=if a then (c.vres:ℤ)*(upu c.d1 c.d0Eff k:ℤ) else 0
    let n:ℤ:=
     (c.vx:ℤ)*o+(q-(c.vlc1:ℤ)*((2*k-1-c.d1:ℕ):ℤ)-d)*f
    n<=c.unNum
  let h:Bool:=
   eee c c.cLoNum c.cLoDen && eee c c.cHiNum c.cHiDen
  let g:Bool:=
   if c.m == 0 then true
   else
    a5h 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1 &&
    (!c.hasCap2 || a5h 1 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 2)
  e && j && h && g
def eef (c:avh) (n l:ℕ):Bool:=
 let g:Bool:=decide (1<=c.d1/\2<=c.d2)
 let j:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 let k:ℤ:=(n:ℤ)
 let a:ℤ:=(l:ℤ)
 let e:ℤ:=(c.d1:ℤ)
 let f:ℤ:=(c.d2:ℤ)
 let b:ℤ:=
  -(c.ua:ℤ)*(A:ℤ)*a +
  (c.vf1:ℤ)*((k-a)*(wY:ℤ)+a) +
  (c.vf2:ℤ)*((k-2*a)*(wY:ℤ)+2*a) +
  (c.vlc1:ℤ)*((k-(1+e)*a)*(wY:ℤ)+a) +
  (c.vlc2:ℤ)*((k-(2+f)*a)*(wY:ℤ)+2*a) +
  if g then
   (c.vres:ℤ)*((f*(k-a)+e*(k-2*a)-e*f*a)*(wY:ℤ)+(f+2*e)*a)
  else 0
 if c.m == 0 then
  c.unNum*(N:ℤ)*a+b<0
 else
  let o:ℤ:=aS1 2 c.m c.s k a
  let d:ℤ:=8*(wY:ℤ)*a
  let h:ℤ:=(c.unNum*(N:ℤ)*a+b*j)*d-(c.vx:ℤ)*o
  let D:ℤ:=(N:ℤ)*j*d*a
  h*(c.δDen:ℤ) < -((c.vx:ℤ)*(c.δNum:ℤ)*D)
noncomputable def cMJ (c:avh):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else
  let l:ℕ:=max c.d1 c.d2+3
  let a:Bool:=decide (1<=c.d1/\2<=c.d2)
  let f:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
  let b:ℤ:=ujd 2 c.m c.s l-ujd 2 c.m c.s (l-1)
  let e:Bool:=
   (c.vx:ℤ)*b <=
    (2*(c.vlc1:ℤ)+2*(c.vlc2:ℤ) +
     if a then 2*((c.d1:ℤ)+(c.d2:ℤ))*(c.vres:ℤ) else 0)*f
  let j:Bool:=
   cU4 (l+1) fun k=>
    let o:ℤ:=ujd 2 c.m c.s k
    let p:ℤ:=max 0 ((c.ua:ℤ)-(c.vf1:ℤ)*((2*k-1:ℕ):ℤ)-(c.vf2:ℤ)*((2*k-2:ℕ):ℤ))
    let d:ℤ:=if a then (c.vres:ℤ)*(ug0 c.d1 (2*k-1) c.d2 (2*k-2):ℤ) else 0
    let n:ℤ:=
     (c.vx:ℤ)*o +
      (p-(c.vlc1:ℤ)*((2*k-1-c.d1:ℕ):ℤ) -
       (c.vlc2:ℤ)*((2*k-2-c.d2:ℕ):ℤ)-d)*f
    n<=c.unNum
  let h:Bool:=
   eef c c.cLoNum c.cLoDen && eef c c.cHiNum c.cHiDen
  let g:Bool:=
   if c.m == 0 then true
   else a5h 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1
  e && j && h && g
def cLa (c:aej) (o f r e:ℕ):Bool:=
 let k:ℤ:=(c.d2-c.dg:ℕ)
 let j:ℤ:=(c.d1-c.dg:ℕ)
 let t:Bool:=decide (1<=c.d1-c.dg/\2<=c.d2-c.dg)
 let l:Bool:=(c.mode == 2)
 let b:ℤ:=if c.mode == 3 then ((c.dStar-1:ℕ):ℤ) else (c.dStar:ℤ)
 let q:ℤ:=if c.m == 0 then 1 else (c.m:ℤ)*(c.m:ℤ)
 let p:ℤ:=(o:ℤ)*(e:ℤ)
 let a:ℤ:=(r:ℤ)*(f:ℤ)
 let d:ℤ:=(f:ℤ)*(e:ℤ)
 let g:ℤ:=
  -(c.ua:ℤ)*(A:ℤ)*d +
  (c.vg:ℤ)*(a*(wY:ℤ)) +
  (c.vh1:ℤ)*((p-d-a)*(wY:ℤ)+d) +
  (c.vh2:ℤ)*((p-2*d-a)*(wY:ℤ)+2*d) +
  (c.vlcg:ℤ)*((a-(c.dg:ℤ)*d)*(wY:ℤ)) +
  (c.vlch1:ℤ)*((p-(1+j)*d-a)*(wY:ℤ)+d) +
  (c.vlch2:ℤ)*((p-(2+k)*d-a)*(wY:ℤ)+2*d) +
  (if t then
   (c.vrh:ℤ)*((k*(p-d-a)+j*(p-2*d-a)-j*k*d)*(wY:ℤ) +
    (k+2*j)*d) else 0) +
  (if c.hasDStar then
   (c.vrf0:ℤ)*(((c.dg:ℤ)*(p-b*d)+b*a)*(wY:ℤ)) else 0) +
  (if l then
   (c.vh11:ℤ)*((p-4*d-a)*(wY:ℤ)+d) else 0)
 if c.m == 0 then
  c.unNum*(N:ℤ)*d+g<0
 else
  let u:ℤ:=aS1 2 c.m c.s (o:ℤ) (f:ℤ)
  let h:ℤ:=8*(wY:ℤ)*(f:ℤ)
  let n:ℤ:=(c.unNum*(N:ℤ)*d+g*q)*h-(c.vx:ℤ)*u*(e:ℤ)
  let D:ℤ:=(N:ℤ)*q*h*d
  n*(c.δDen:ℤ) < -((c.vx:ℤ)*(c.δNum:ℤ)*D)
private lemma bOA {a b:ℕ} (h:Nat.ble a b=false):b < a:=by
 by_contra c;exact Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr (by omega)))
private lemma dyy {a b:ℕ} (h:Nat.blt a b=false):b<=a:=by
 by_contra c;exact Bool.false_ne_true (h.symm.trans (Nat.blt_eq.mpr (by omega)))
private lemma a8R {a b:ℕ} (h:a≠b):Nat.beq a b=false:=
 beq_eq_false_iff_ne.mpr h
private def a4G (a b:ℕ):ℕ:= @Bool.casesOn (fun _=>ℕ) (Nat.ble a b) b a
private def a1x (a b:ℕ):ℕ:= @Bool.casesOn (fun _=>ℕ) (Nat.ble a b) a b
private lemma cTM (a b:ℕ):a4G a b=min a b:=by
 unfold a4G
 cases h:Nat.ble a b
 ·have:=bOA h;dsimp only;omega
 ·have:=Nat.ble_eq.mp h;dsimp only;omega
private lemma cTL (a b:ℕ):a1x a b=max a b:=by
 unfold a1x
 cases h:Nat.ble a b
 ·have:=bOA h;dsimp only;omega
 ·have:=Nat.ble_eq.mp h;dsimp only;omega
private def dDO (n:ℕ):ℕ:=
 Nat.div (Nat.mul (Nat.mul n (Nat.add n 1)) (Nat.add n 2)) 6
private def cai (m s:ℕ):ℕ:=
  let g:=a4G (Nat.add s 1) m
  let h:=a4G s m
  let b:=a4G (Nat.sub s 1) m
  let c:=dDO m
  let e:=Nat.sub c (dDO (Nat.sub m g))
  let f:=Nat.sub c (dDO (Nat.sub m h))
  let d:=Nat.sub s 1
  let a:=Nat.sub b 1
  let j:=Nat.sub
    (Nat.add (Nat.mul (Nat.mul d m) b)
             (Nat.div (Nat.mul (Nat.mul b a) (Nat.sub (Nat.add b b) 1)) 6))
    (Nat.mul (Nat.add d m) (Nat.div (Nat.mul b a) 2))
  Nat.add (Nat.add e f) j
private lemma f4h (m s:ℕ):cai m s=uun m s:=by
  unfold cai uun dDO aRm cTW
  simp only[cTM]
  have a:min (s-1) m + min (s-1) m=2 * min (s-1) m:=by omega
  change (m * (m + 1) * (m + 2)/6-(m-min (s + 1) m) * (m-min (s + 1) m + 1) * (m-min (s + 1) m + 2)/6) +
         (m * (m + 1) * (m + 2)/6-(m-min s m) * (m-min s m + 1) * (m-min s m + 2)/6) +
         ((s-1) * m * min (s-1) m + min (s-1) m * (min (s-1) m-1) * (min (s-1) m + min (s-1) m-1)/6 -
          (s-1 + m) * (min (s-1) m * (min (s-1) m-1)/2))=_
  rw[a]
private def ejM (a b dg c:ℕ):ℕ:=
  @Bool.casesOn (fun _=>ℕ) (Nat.beq a 0)
    (@Bool.casesOn (fun _=>ℕ) (Nat.beq dg 0)
      (Nat.sub (Nat.add (Nat.add (Nat.mul dg b) (Nat.mul a c))
        (Nat.mul (Nat.sub a b) (Nat.sub dg c))) (Nat.mul a dg))
      (Nat.mul a c))
    (Nat.mul dg b)
private lemma f4e (a f dg g:ℕ):ejM a f dg g=ug0 a f dg g:=by
  unfold ejM ug0
  by_cases b:a=0
  ·subst b;rfl
  · have d:Nat.beq a 0=false:=a8R b
    rw[d]
    by_cases c:dg=0
    ·subst c;simp only[b, ↓reduceIte];rfl
    · have e:Nat.beq dg 0=false:=a8R c
      rw[e];simp only[b,c, ↓reduceIte];rfl
private def ejN (a b dg c:ℕ):ℕ:=
  @Bool.casesOn (fun _=>ℕ) (Nat.beq a 0)
    (@Bool.casesOn (fun _=>ℕ) (Nat.beq dg 0)
      (let k:=Nat.mul a dg
       let g:=Nat.div b 2
       let h:=Nat.div c 2
       let j:=Nat.add (Nat.mul dg (a4G a g)) (Nat.mul a (a4G dg h))
       let d:= @Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod b 2) 1) 0
                    (@Bool.casesOn (fun _=>ℕ) (Nat.blt g a) 0 dg)
       let e:= @Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod c 2) 1) 0
                    (@Bool.casesOn (fun _=>ℕ) (Nat.blt h dg) 0 a)
       let f:=a4G k j
       let l:=a4G (Nat.sub k f) (Nat.add d e)
       Nat.sub (Nat.add (Nat.mul dg b) (Nat.mul a c)) (Nat.add (Nat.add f f) l))
      (Nat.mul a c))
    (Nat.mul dg b)
private lemma f4g (a b dg c:ℕ):ejN a b dg c=utt a b dg c:=by
  unfold ejN utt
  by_cases n:a=0
  ·subst n;rfl
  · have f:Nat.beq a 0=false:=a8R n
    have h:(a == 0)=false:=f
    rw[f,h]
    by_cases o:dg=0
    ·subst o;rfl
    · have g:Nat.beq dg 0=false:=a8R o
      have j:(dg == 0)=false:=g
      rw[g,j]
      simp only[Bool.false_eq_true, ↓reduceIte,cTM]
      have l:
        (@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod b 2) 1) 0
          (@Bool.casesOn (fun _=>ℕ) (Nat.blt (Nat.div b 2) a) 0 dg)) =
        (if (b % 2 == 1 && decide (b/2 < a))=true then dg else 0):=by
        cases hm:Nat.beq (b % 2) 1
        · change 0=if ((Nat.beq (b % 2) 1) && decide (b/2 < a))=true then dg else 0
          rw[hm];rfl
        · cases hl:Nat.blt (b/2) a
          · have e: ¬ (b/2 < a):=by have:=dyy hl;omega
            change 0=if ((Nat.beq (b % 2) 1) && decide (b/2 < a))=true then dg else 0
            rw[hm,decide_eq_false e];rfl
          · have d:b/2 < a:=Nat.blt_eq.mp hl
            change dg=if ((Nat.beq (b % 2) 1) && decide (b/2 < a))=true then dg else 0
            rw[hm,decide_eq_true d];rfl
      have m:
        (@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod c 2) 1) 0
          (@Bool.casesOn (fun _=>ℕ) (Nat.blt (Nat.div c 2) dg) 0 a)) =
        (if (c % 2 == 1 && decide (c/2 < dg))=true then a else 0):=by
        cases hm:Nat.beq (c % 2) 1
        · change 0=if ((Nat.beq (c % 2) 1) && decide (c/2 < dg))=true then a else 0
          rw[hm];rfl
        · cases hl:Nat.blt (c/2) dg
          · have e: ¬ (c/2 < dg):=by have:=dyy hl;omega
            change 0=if ((Nat.beq (c % 2) 1) && decide (c/2 < dg))=true then a else 0
            rw[hm,decide_eq_false e];rfl
          · have d:c/2 < dg:=Nat.blt_eq.mp hl
            change a=if ((Nat.beq (c % 2) 1) && decide (c/2 < dg))=true then a else 0
            rw[hm,decide_eq_true d];rfl
      change dg * b + a * c -
        ((min (a * dg) (dg * min a (b/2) + a * min dg (c/2)) +
          min (a * dg) (dg * min a (b/2) + a * min dg (c/2))) +
         min (a * dg-min (a * dg) (dg * min a (b/2) + a * min dg (c/2)))
           ((@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod b 2) 1) 0
              (@Bool.casesOn (fun _=>ℕ) (Nat.blt (Nat.div b 2) a) 0 dg)) +
            (@Bool.casesOn (fun _=>ℕ) (Nat.beq (Nat.mod c 2) 1) 0
              (@Bool.casesOn (fun _=>ℕ) (Nat.blt (Nat.div c 2) dg) 0 a))))=_
      rw[l,m]
      have k: ∀ x:ℕ,x + x=2 * x:=fun x=>by omega
      rw[k]
private lemma fJI (d0 a c dg d:ℕ) (h:d0<=a):
    ug0 a c dg d<=ug0 d0 c dg d + (a-d0) * (d-dg):=by
  by_cases j:dg=0
  · subst j;unfold ug0
    by_cases g:d0=0<;>by_cases e:a=0<;>
      simp only[g,e, ↓reduceIte,Nat.sub_zero,Nat.zero_mul]
    ·omega
    ·omega
    ·omega
    ·zify [h];ring_nf;omega
  · by_cases x:dg<=d
    · unfold ug0
      have n:dg-d=0:=by omega
      by_cases g:d0=0<;>by_cases e:a=0<;>
        simp only[g,e,j,n, ↓reduceIte,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
      ·omega
      · have w:a * dg<=dg * c + a * d:=by nlinarith
        zify [w,x];nlinarith
      ·omega
      · have o:d0 * dg<=dg * c + d0 * d:=by nlinarith
        have q:a * dg<=dg * c + a * d:=by nlinarith
        zify [o,q,h,x];nlinarith
    · have s:d-dg=0:=by omega
      rw[s,Nat.mul_zero,Nat.add_zero]
      unfold ug0
      by_cases g:d0=0
      · subst g;simp only[↓reduceIte]
        by_cases e:a=0
        ·subst e;simp
        · simp only[e,j, ↓reduceIte]
          by_cases v:a<=c
          · have z:a-c=0:=by omega
            rw[z,Nat.zero_mul,Nat.add_zero]
            have:a * d<=a * dg:=Nat.mul_le_mul_left a (by omega)
            omega
          · have r:c<=a:=by omega
            have b:d<=dg:=by omega
            have p:a * dg<=dg * c + a * d + (a-c) * (dg-d):=by
              zify [r,b];nlinarith
            zify [r,b,p];nlinarith
      · have e:a≠0:=by omega
        simp only[g,e,j, ↓reduceIte]
        have b:d<=dg:=by omega
        by_cases u:d0<=c<;>by_cases v:a<=c
        · have t:d0-c=0:=by omega
          have y:a-c=0:=by omega
          rw[t,y,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
          have l:d0 * dg<=dg * c + d0 * d:=by nlinarith
          have m:a * dg<=dg * c + a * d:=by nlinarith
          zify [l,m,b,h];nlinarith
        · have t:d0-c=0:=by omega
          rw[t,Nat.zero_mul,Nat.add_zero]
          have f:c<=a:=by omega
          have l:d0 * dg<=dg * c + d0 * d:=by nlinarith
          have m:a * dg<=dg * c + a * d + (a-c) * (dg-d):=by
            zify [f,b];nlinarith
          zify [l,m,f,b,u];nlinarith
        ·omega
        · have k:c<=d0:=by omega
          have f:c<=a:=by omega
          have l:d0 * dg<=dg * c + d0 * d + (d0-c) * (dg-d):=by
            zify [k,b];nlinarith
          have m:a * dg<=dg * c + a * d + (a-c) * (dg-d):=by
            zify [f,b];nlinarith
          zify [l,m,k,f,b];nlinarith
private lemma icF (l:List ℕ) (c x:ℕ) (e:x∈l):
    l.foldl Nat.min c<=x:=by
  induction l generalizing c with
  | nil=>cases e
  | cons a t ih =>
    simp only[List.foldl_cons,List.mem_cons] at e ⊢
    rcases e with rfl | g
    · have d: ∀ (f:List ℕ) (z:ℕ),f.foldl Nat.min z<=z:=by
        intro f;induction f with
        | nil=>intro _;exact le_rfl
        | cons b bs ih'=>intro z;simp only[List.foldl_cons];exact(ih' _).trans (Nat.min_le_left _ _)
      exact(d t _).trans (Nat.min_le_right _ _)
    ·exact ih _ g
private lemma ipO (l:List ℕ) (b a:ℕ) (c:a<=b) (d: ∀ x∈l,a<=x):
  a<=l.foldl Nat.min b:=by
 induction l generalizing b with
 | nil=>exact c
 | cons x xs ih =>
  simp only[List.foldl_cons]
  exact ih (Nat.min b x) (Nat.le_min.mpr ⟨c,d x (by simp)⟩) (fun y e=>d y (by simp[e]))
private def cNz (mode dg a k b:ℕ):ℕ:=
  @Bool.casesOn (fun _=>ℕ) (Nat.beq k 0)
    (@Bool.casesOn (fun _=>ℕ) (Nat.beq mode 3)
      (@Bool.casesOn (fun _=>ℕ) (Nat.beq mode 1 || Nat.beq mode 2)
        (Nat.sub (ejN a (Nat.add (Nat.mul 4 k) 4) (Nat.div dg 2) b) (Nat.add dg dg))
        (let c:=Nat.sub (ejN a (Nat.add (Nat.mul 4 k) 4) (Nat.div dg 2) b) (Nat.add dg dg)
         let d:=ejM a (Nat.sub (Nat.add k k) 2) dg b
         a1x c d))
      (uja mode dg a k b))
    0
private lemma i1j (mode dg a k b:ℕ):cNz mode dg a k b=uja mode dg a k b:=by
  unfold cNz
  by_cases t:k=0
  ·subst t;rfl
  · have l:Nat.beq k 0=false:=a8R t
    rw[l]
    by_cases n:mode=3
    ·subst n;rfl
    · have g:Nat.beq mode 3=false:=a8R n
      rw[g]
      unfold uja
      have m:(k == 0)=false:=l
      have j:(mode == 3)=false:=g
      rw[m,j];simp only[Bool.false_eq_true, ↓reduceIte]
      have f:dg + dg=2 * dg:=by omega
      have q:k + k=2 * k:=by omega
      by_cases c:(mode == 1 || mode == 2)=true
      · have h:(Nat.beq mode 1 || Nat.beq mode 2)=true:=c
        rw[h,c];simp only[↓reduceIte,cTL,f4g,f4e]
        change max (utt a (4 * k + 4) (dg/2) b-(dg + dg)) (ug0 a (k + k-2) dg b)=_
        rw[f,q];congr 1
        symm;apply le_antisymm
        · have o:ug0 a (2 * k-2) dg b + (a-a) * (b-dg) ∈
            (List.range (a + 1)).map (fun p=>ug0 p (2 * k-2) dg b + (a-p) * (b-dg)):=
            List.mem_map.mpr ⟨a,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩
          have s:=icF _ (ug0 0 (2 * k-2) dg b + a * (b-dg)) _ o
          simpa only[Nat.sub_self,Nat.zero_mul,Nat.add_zero] using s
        · apply ipO
          ·simpa only[Nat.sub_zero] using fJI 0 a (2 * k-2) dg b (Nat.zero_le _)
          · intro x u
            rcases List.mem_map.mp u with ⟨p,r,rfl⟩
            exact fJI p a (2 * k-2) dg b (Nat.lt_succ_iff.mp (List.mem_range.mp r))
      · have d:(mode == 1 || mode == 2)=false:=Bool.eq_false_iff.mpr c
        have e:(Nat.beq mode 1 || Nat.beq mode 2)=false:=d
        rw[e,d];simp only[Bool.false_eq_true, ↓reduceIte,f4g]
        change utt a (4 * k + 4) (dg/2) b-(dg + dg)=_
        rw[f]
private lemma fPl (mode dg a k c:ℕ)
  (j:mode≠3) (o:0 < dg) (f:0 < a)
  (b:2 * (dg/2)=dg) (g:0 < k) (p:a<=2 * k + 2):
  2 * dg * k + a * c-a * dg<=uja mode dg a k c:=by
 have e:utt a (4 * k + 4) (dg/2) c-2 * dg=2 * dg * k + a * c-a * dg:=by
  rw[cpc,ei0 a (4 * k + 4) (dg/2) c f (by omega) (by omega)]
  have l:dg/2 * (4 * k + 4)=2 * dg * k + 2 * dg:=by
   have:dg/2 * (4 * k + 4)=2 * (dg/2) * (2 * k + 2):=by ring
   rw[this,b];ring
  have m:2 * a * (dg/2)=a * dg:=by
   have:2 * a * (dg/2)=a * (2 * (dg/2)):=by ring
   rw[this,b]
  rw[l,m,Nat.sub_sub]
  have n:2 * dg * k + 2 * dg + a * c=(2 * dg * k + a * c) + 2 * dg:=by ring
  rw[n,Nat.add_sub_add_right]
 unfold uja
 have h:(k == 0)=false:=a8R (Nat.ne_of_gt g)
 have d:(mode == 3)=false:=a8R j
 rw[h,d];simp only[Bool.false_eq_true, ↓reduceIte]
 split_ifs
 ·rw[e];exact Nat.le_max_left _ _
 ·rw[e]
private noncomputable def cvs (n:ℕ) (p:ℕ->Bool):Bool:=
 @Nat.rec (fun _=>Bool) true (fun k a => @Bool.casesOn (fun _=>Bool) (p k) false a) n
private lemma fNE (n:ℕ) (p:ℕ->Bool):cvs n p=true ↔ ∀ i < n,p i=true:=by
  induction n with
  | zero=>simp[cvs]
  | succ n ih =>
    change (@Bool.casesOn (fun _=>Bool) (p n) false (cvs n p))=true ↔ ∀ i < n + 1,p i=true
    cases h:p n
    · simp only[Bool.false_eq_true,false_iff,not_forall]
      exact⟨n,Nat.lt_succ_self n,by simp[h]⟩
    · simp only[ih]
      constructor
      · intro c i b
        rcases Nat.lt_succ_iff_lt_or_eq.mp b with d | rfl
        ·exact c i d
        ·exact h
      ·intro a i b;exact a i (Nat.lt_succ_of_lt b)
private lemma izC {a b r:ℕ} (g:a<=r) (h:r<=b)
    {L A B:ℤ} (h1:L<=A + B * (a:ℤ)) (h2:L<=A + B * (b:ℤ)):
    L<=A + B * (r:ℤ):=by
  by_cases c:a=b
  ·subst c;rwa [show r=a by omega]
  · have d:(0:ℤ)<=(b:ℤ)-(r:ℤ):=by omega
    have e:(0:ℤ)<=(r:ℤ)-(a:ℤ):=by omega
    have j:=mul_le_mul_of_nonneg_left h1 d
    have k:=mul_le_mul_of_nonneg_left h2 e
    have f:(0:ℤ) < (b:ℤ)-(a:ℤ):=by omega
    nlinarith
private def dLZ (dg f g c t k l x u p q e d h j:ℕ)
    (w v:Bool) (a b:ℕ):Bool:=
  let m:=Nat.ble dg a
  let n:=Nat.ble (Nat.add b f) e
  let o:=Nat.ble (Nat.add b g) d
  let s:= @Bool.casesOn (fun _=>Bool) w false
    (@Bool.casesOn (fun _=>Bool) (Nat.ble b d) false
      (Nat.ble (Nat.mul f g) (Nat.add (Nat.mul g (Nat.sub e b)) (Nat.mul f (Nat.sub d b)))))
  let r:= @Bool.casesOn (fun _=>Bool) v false
    (Nat.ble j (Nat.add h (Nat.mul c a)))
  let y:=
    Nat.add (Nat.add (Nat.add (Nat.add
      (@Bool.casesOn (fun _=>ℕ) m 0 (Nat.mul t (Nat.sub a dg)))
      (@Bool.casesOn (fun _=>ℕ) n 0 (Nat.mul k (Nat.sub (Nat.sub e a) f))))
      (@Bool.casesOn (fun _=>ℕ) o 0 (Nat.mul l (Nat.sub (Nat.sub d a) g))))
      (@Bool.casesOn (fun _=>ℕ) s 0
        (Nat.mul x (Nat.sub (Nat.add (Nat.mul g (Nat.sub e a)) (Nat.mul f (Nat.sub d a))) (Nat.mul f g)))))
      (@Bool.casesOn (fun _=>ℕ) r 0
        (Nat.mul u (Nat.sub (Nat.add h (Nat.mul c a)) j)))
  @Bool.casesOn (fun _=>Bool) (Nat.ble q (Nat.mul y p)) false
    (let z:=
       Nat.add (Nat.add (Nat.add (Nat.add
         (@Bool.casesOn (fun _=>ℕ) m 0 (Nat.mul t (Nat.sub b dg)))
         (@Bool.casesOn (fun _=>ℕ) n 0 (Nat.mul k (Nat.sub (Nat.sub e b) f))))
         (@Bool.casesOn (fun _=>ℕ) o 0 (Nat.mul l (Nat.sub (Nat.sub d b) g))))
         (@Bool.casesOn (fun _=>ℕ) s 0
           (Nat.mul x (Nat.sub (Nat.add (Nat.mul g (Nat.sub e b)) (Nat.mul f (Nat.sub d b))) (Nat.mul f g)))))
         (@Bool.casesOn (fun _=>ℕ) r 0
           (Nat.mul u (Nat.sub (Nat.add h (Nat.mul c b)) j)))
     Nat.ble q (Nat.mul z p))
private def cQR (dg k l b t f g v u r s p c d j n:ℕ)
    (m e:Bool):Bool:=
  let a:=dLZ dg k l b t f g v u r s c d j n m e
  @Bool.casesOn (fun _=>Bool) (a 0 p)
    (let h:=a4G p dg
     @Bool.casesOn (fun _=>Bool) (@Bool.casesOn (fun _=>Bool) (a 0 h) false (a h p))
       (let y:=Nat.sub d l
        let z:=Nat.sub c k
        let x:=a4G h y
        let w:=a1x h y
        @Bool.casesOn (fun _=>Bool)
          (@Bool.casesOn (fun _=>Bool) (a 0 x) false
            (@Bool.casesOn (fun _=>Bool) (a x w) false (a w p)))
          (let q:=a4G h z
           let o:=a1x h z
           @Bool.casesOn (fun _=>Bool) (a 0 q) false
             (@Bool.casesOn (fun _=>Bool) (a q o) false (a o p)))
          true)
       true)
    true
private lemma isQ (c:aej) (k j l a b p:ℕ)
    (B:0 < c.dg)
    (C:c.hasDStar=true->0 < (if c.mode == 3 then c.dStar-1 else c.dStar))
    (z:2 * (c.dg/2)=c.dg)
    (ha:a<=p) (hb:p<=b):
    let g:=c.d2-c.dg
    let e:=c.d1-c.dg
    let d:=if c.mode == 3 then c.dStar-1 else c.dStar
    let u:=decide (1<=e/\2<=g) && (c.vrh != 0)
    let v:=c.hasDStar && (c.vrf0 != 0)
    let m:=v && (!(c.mode == 3)) && Nat.blt 0 k && Nat.ble d (2 * k + 2)
    dLZ c.dg e g d c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 j l
      (2 * k-1) (2 * k-2) (c.dg * (2 * k)) (d * c.dg) u m a b=true ->
    l <=
      (c.vlcg * (ul8.charge c.d2 c.dg c.d1 p) +
       c.vlch1 * (2 * k-1-p-e) +
       c.vlch2 * (2 * k-2-p-g) +
       (if 1<=e/\2<=g then c.vrh * ug0 e (2 * k-1-p) g (2 * k-2-p) else 0) +
       (if c.hasDStar=true then c.vrf0 * uja c.mode c.dg d k p else 0) +
       (if c.mode=2 then c.vh11 * (2 * k-2-p) else 0)) * j:=by
  intro g e d u v m t
  unfold dLZ at t
  set q:=Nat.ble c.dg a
  set r:=Nat.ble (b + e) (2 * k-1)
  set s:=Nat.ble (b + g) (2 * k-2)
  set o:= @Bool.casesOn (fun _=>Bool) u false
    (@Bool.casesOn (fun _=>Bool) (Nat.ble b (2 * k-2)) false
      (Nat.ble (e * g) (g * (2 * k-1-b) + e * (2 * k-2-b))))
  set n:= @Bool.casesOn (fun _=>Bool) m false
    (Nat.ble (d * c.dg) (c.dg * (2 * k) + d * a))
  let f (x:ℕ):ℕ:=
    (@Bool.casesOn (fun _=>ℕ) q 0 (c.vlcg * (x-c.dg))) +
    (@Bool.casesOn (fun _=>ℕ) r 0 (c.vlch1 * (2 * k-1-x-e))) +
    (@Bool.casesOn (fun _=>ℕ) s 0 (c.vlch2 * (2 * k-2-x-g))) +
    (@Bool.casesOn (fun _=>ℕ) o 0 (c.vrh * (g * (2 * k-1-x) + e * (2 * k-2-x)-e * g))) +
    (@Bool.casesOn (fun _=>ℕ) n 0 (c.vrf0 * (c.dg * (2 * k) + d * x-d * c.dg)))
  have y:l<=f a * j/\l<=f b * j:=by
    cases h1:Nat.ble l (f a * j)
    · change (@Bool.casesOn (fun _=>Bool) (Nat.ble l (f a * j)) false (Nat.ble l (f b * j)))=true at t
      rw[h1] at t;cases t
    · change (@Bool.casesOn (fun _=>Bool) (Nat.ble l (f a * j)) false (Nat.ble l (f b * j)))=true at t
      rw[h1] at t
      exact⟨Nat.ble_eq.mp h1,Nat.ble_eq.mp t⟩
  let M:ℤ:=if q=true then -((c.vlcg:ℤ) * c.dg) else 0
  let R:ℤ:=if q=true then (c.vlcg:ℤ) else 0
  let N:ℤ:=if r=true then (c.vlch1:ℤ) * ((2 * k-1:ℕ)-(e:ℤ)) else 0
  let S:ℤ:=if r=true then -(c.vlch1:ℤ) else 0
  let O:ℤ:=if s=true then (c.vlch2:ℤ) * ((2 * k-2:ℕ)-(g:ℤ)) else 0
  let T:ℤ:=if s=true then -(c.vlch2:ℤ) else 0
  let P:ℤ:=if o=true then (c.vrh:ℤ) * ((g:ℤ) * (2 * k-1:ℕ) + (e:ℤ) * (2 * k-2:ℕ)-(e:ℤ) * g) else 0
  let U:ℤ:=if o=true then -((c.vrh:ℤ) * ((g:ℤ) + e)) else 0
  let Q:ℤ:=if n=true then (c.vrf0:ℤ) * ((c.dg:ℤ) * (2 * k:ℕ)-(d:ℤ) * c.dg) else 0
  let V:ℤ:=if n=true then (c.vrf0:ℤ) * d else 0
  have w: ∀ x,a<=x->x<=b ->
      (f x:ℤ)=(M + N + O + P + Q) + (R + S + T + U + V) * (x:ℤ):=by
    intro x W wh
    have t1:((@Bool.casesOn (fun _=>ℕ) q 0 (c.vlcg * (x-c.dg)):ℕ):ℤ)=M + R * (x:ℤ):=by
      cases h:q
      ·simp[M,R,h]
      · have L:c.dg<=x:=(Nat.ble_eq.mp h).trans W
        simp only[M,R,h, ↓reduceIte];zify [L];ring
    have t2:((@Bool.casesOn (fun _=>ℕ) r 0 (c.vlch1 * (2 * k-1-x-e)):ℕ):ℤ)=N + S * (x:ℤ):=by
      cases h:r
      ·simp[N,S,h]
      · have L:x + e<=2 * k-1:=by have:=Nat.ble_eq.mp h;omega
        simp only[N,S,h, ↓reduceIte]
        have D:x<=2 * k-1:=by omega
        have E:e<=2 * k-1-x:=by omega
        zify [D,E];ring
    have t3:((@Bool.casesOn (fun _=>ℕ) s 0 (c.vlch2 * (2 * k-2-x-g)):ℕ):ℤ)=O + T * (x:ℤ):=by
      cases h:s
      ·simp[O,T,h]
      · have L:x + g<=2 * k-2:=by have:=Nat.ble_eq.mp h;omega
        simp only[O,T,h, ↓reduceIte]
        have D:x<=2 * k-2:=by omega
        have E:g<=2 * k-2-x:=by omega
        zify [D,E];ring
    have t4:((@Bool.casesOn (fun _=>ℕ) o 0
        (c.vrh * (g * (2 * k-1-x) + e * (2 * k-2-x)-e * g)):ℕ):ℤ)=P + U * (x:ℤ):=by
      cases h:o
      ·simp[P,U,h]
      · have H:b<=2 * k-2/\e * g<=g * (2 * k-1-b) + e * (2 * k-2-b):=by
          dsimp only[o] at h
          cases hd:u<;>rw[hd] at h
          ·cases h
          · cases hb2:Nat.ble b (2 * k-2)<;>rw[hb2] at h
            ·cases h
            ·exact⟨Nat.ble_eq.mp hb2,Nat.ble_eq.mp h⟩
        have E:x<=2 * k-2:=wh.trans H.1
        have D:x<=2 * k-1:=by omega
        have K:e * g<=g * (2 * k-1-x) + e * (2 * k-2-x):=by
          have m1:g * (2 * k-1-b)<=g * (2 * k-1-x):=Nat.mul_le_mul_left g (by omega)
          have m2:e * (2 * k-2-b)<=e * (2 * k-2-x):=Nat.mul_le_mul_left e (by omega)
          omega
        simp only[P,U,h, ↓reduceIte]
        zify [D,E,K];ring
    have t5:((@Bool.casesOn (fun _=>ℕ) n 0
        (c.vrf0 * (c.dg * (2 * k) + d * x-d * c.dg)):ℕ):ℤ)=Q + V * (x:ℤ):=by
      cases h:n
      ·simp[Q,V,h]
      · have K:d * c.dg<=c.dg * (2 * k) + d * x:=by
          dsimp only[n] at h
          cases hu:m<;>rw[hu] at h
          ·cases h
          · have wi:=Nat.ble_eq.mp h
            have hm:=Nat.mul_le_mul_left d W
            omega
        simp only[Q,V,h, ↓reduceIte]
        zify [K];ring
    dsimp only[f]
    simp only[Nat.cast_add]
    rw[t1,t2,t3,t4,t5];ring
  have A:l<=f p * j:=by
    have wb:(l:ℤ)<=((M + N + O + P + Q) * j) + ((R + S + T + U + V) * j) * (a:ℤ):=by
      have:(l:ℤ)<=(f a:ℤ) * (j:ℤ):=by exact_mod_cast y.1
      rw[w a le_rfl (ha.trans hb)] at this;linarith
    have wc:(l:ℤ)<=((M + N + O + P + Q) * j) + ((R + S + T + U + V) * j) * (b:ℤ):=by
      have:(l:ℤ)<=(f b:ℤ) * (j:ℤ):=by exact_mod_cast y.2
      rw[w b (ha.trans hb) le_rfl] at this;linarith
    have wj:=izC ha hb wb wc
    have wa:(l:ℤ)<=(f p:ℤ) * (j:ℤ):=by
      rw[w p ha hb];linarith
    exact_mod_cast wa
  refine A.trans (Nat.mul_le_mul_right j ?_)
  dsimp only[f]
  have s1:(@Bool.casesOn (fun _=>ℕ) q 0 (c.vlcg * (p-c.dg))) <=
      c.vlcg * ul8.charge c.d2 c.dg c.d1 p:=by
    cases q
    ·exact Nat.zero_le _
    · apply Nat.mul_le_mul_left
      unfold ul8.charge;split_ifs
      ·exact Nat.le_max_left _ _
      ·exact le_rfl
  have s2:(@Bool.casesOn (fun _=>ℕ) r 0 (c.vlch1 * (2 * k-1-p-e))) <=
      c.vlch1 * (2 * k-1-p-e):=by
    cases r
    ·exact Nat.zero_le _
    ·exact le_rfl
  have s3:(@Bool.casesOn (fun _=>ℕ) s 0 (c.vlch2 * (2 * k-2-p-g))) <=
      c.vlch2 * (2 * k-2-p-g):=by
    cases s
    ·exact Nat.zero_le _
    ·exact le_rfl
  have s4:(@Bool.casesOn (fun _=>ℕ) o 0
      (c.vrh * (g * (2 * k-1-p) + e * (2 * k-2-p)-e * g))) <=
      (if 1<=e/\2<=g then c.vrh * ug0 e (2 * k-1-p) g (2 * k-2-p) else 0):=by
    cases h:o
    ·exact Nat.zero_le _
    · have wg:1<=e/\2<=g:=by
        dsimp only[o] at h
        cases hd:u<;>rw[hd] at h
        ·cases h
        ·dsimp only[u] at hd;simp only[Bool.and_eq_true,decide_eq_true_eq] at hd;exact hd.1
      rw[if_pos wg]
      apply Nat.mul_le_mul_left
      unfold ug0
      have I:e≠0:=by omega
      have J:g≠0:=by omega
      simp only[I,J, ↓reduceIte]
      exact Nat.sub_le_sub_right (Nat.le_add_right _ _) _
  have s5:(@Bool.casesOn (fun _=>ℕ) n 0
      (c.vrf0 * (c.dg * (2 * k) + d * p-d * c.dg))) <=
      (if c.hasDStar=true then c.vrf0 * uja c.mode c.dg d k p else 0):=by
    cases h:n
    ·exact Nat.zero_le _
    · have hu:m=true:=by
        cases hu':m
        ·dsimp only[n] at h;rw[hu'] at h;cases h
        ·rfl
      dsimp only[m,v] at hu
      simp only[Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at hu
      rcases hu with ⟨⟨⟨⟨i,_⟩,wf⟩,we⟩,hk⟩
      rw[if_pos i]
      apply Nat.mul_le_mul_left
      have F:0 < k:=Nat.blt_eq.mp we
      have wd:d<=2 * k + 2:=Nat.ble_eq.mp hk
      have G:c.dg * (2 * k)=2 * c.dg * k:=by ring
      rw[G]
      exact fPl c.mode c.dg d k p wf B (C i) z F wd
  dsimp only at s1 s2 s3 s4 s5
  omega
private noncomputable def esB (c:aej):Bool:=
  let o:=Nat.sub c.d2 c.dg
  let n:=Nat.sub c.d1 c.dg
  let z:= @Bool.casesOn (fun _=>Bool) (Nat.ble 1 n) false (Nat.ble 2 o)
  let p:=Nat.beq c.mode 2
  let B:=Bool.not (Nat.beq c.mode 3)
  let a:= @Bool.casesOn (fun _=>ℕ) (Nat.beq c.mode 3) c.dStar (Nat.sub c.dStar 1)
  let P:=Nat.add (a1x (@Bool.casesOn (fun _=>ℕ) c.hasDStar 0 c.dStar) (a1x c.d1 c.d2)) 3
  let L:=Nat.beq c.m 0
  let e:= @Bool.casesOn (fun _=>ℕ) L (Nat.mul c.m c.m) 1
  let b:=c.unNum.toNat
  let C:= @Bool.casesOn (fun _=>ℕ) L (cai c.m c.s) 0
  let R:=Nat.sub c.s 2
  let t:= @Bool.casesOn (fun _=>Bool) z false (Bool.not (Nat.beq c.vrh 0))
  let f:= @Bool.casesOn (fun _=>Bool) c.hasDStar false (Bool.not (Nat.beq c.vrf0 0))
  let y:= @Bool.casesOn (fun _=>Bool) p false (Bool.not (Nat.beq c.vh11 0))
  let A:= @Bool.casesOn (fun _=>Bool) (Nat.beq c.d2 8) false
                (@Bool.casesOn (fun _=>Bool) (Nat.beq c.dg 8) false (Nat.beq c.d1 9))
  let H:=Nat.add c.vh1 c.vh2
  let q:=a4G c.vg c.vh1
  let j:=a4G c.vg H
  let u:=Nat.mul a c.dg
  cvs (Nat.add P 1) fun k =>
    let O:= @Bool.casesOn (fun _=>ℕ) L (Nat.sub C (cai (Nat.sub c.m k) R)) 0
    let x:=Nat.mul c.vx O
    let D:=Nat.add k k
    let g:=Nat.sub D 1
    let h:=Nat.sub D 2
    let K:=Nat.sub c.ua (a1x (Nat.mul q g) (Nat.mul j h))
    let v:=Nat.add x (Nat.mul K e)
    @Bool.casesOn (fun _=>Bool) (Nat.ble v b)
      (let G:=Nat.sub v b
       let r:=Nat.mul c.dg D
       let l:= @Bool.casesOn (fun _=>Bool) f false
                      (@Bool.casesOn (fun _=>Bool) B false
                        (@Bool.casesOn (fun _=>Bool) (Nat.blt 0 k) false
                          (Nat.ble a (Nat.add D 2))))
       @Bool.casesOn (fun _=>Bool)
         (cQR c.dg n o a c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 e G D g h r u t l)
         (cvs (Nat.add D 1) fun w =>
           let M:=Nat.sub g w
           let I:=Nat.sub h w
           let Q:=Nat.sub c.ua (Nat.add (Nat.add (Nat.mul c.vg w) (Nat.mul c.vh1 M)) (Nat.mul c.vh2 I))
           let E:=Nat.add x (Nat.mul Q e)
           let J:= @Bool.casesOn (fun _=>ℕ) A (Nat.sub w c.dg) (a1x (Nat.sub w c.dg) (Nat.mod w 2))
           let d:=
             Nat.add (Nat.add (Nat.add (Nat.add
               (Nat.mul c.vlcg J)
               (Nat.mul c.vlch1 (Nat.sub M n)))
               (Nat.mul c.vlch2 (Nat.sub I o)))
               (@Bool.casesOn (fun _=>ℕ) t 0 (Nat.mul c.vrh (ejM n M o I))))
               (@Bool.casesOn (fun _=>ℕ) y 0 (Nat.mul c.vh11 I))
           @Bool.casesOn (fun _=>Bool) (Nat.ble E (Nat.add b (Nat.mul d e)))
             (@Bool.casesOn (fun _=>Bool) f false
               (let N:= @Bool.casesOn (fun _=>ℕ) l
                  (cNz c.mode c.dg a k w)
                  (Nat.sub (Nat.add r (Nat.mul a w)) u)
                Nat.ble E (Nat.add b (Nat.mul (Nat.add d (Nat.mul c.vrf0 N)) e))))
             true)
         true)
      true
lemma iiy (c:aej)
    (w:0 < c.dg)
    (x:c.hasDStar=true->0 < (if c.mode == 3 then c.dStar-1 else c.dStar))
    (u:2 * (c.dg/2)=c.dg)
    (wi:esB c=true):
    let k:=c.d2-c.dg
    let j:=c.d1-c.dg
    let d:=if c.mode == 3 then c.dStar-1 else c.dStar
    let K0:=max (if c.hasDStar then c.dStar else 0) (max c.d1 c.d2) + 3
    let e:=if c.m == 0 then 1 else c.m * c.m
    ∀ g ≤ K0, ∀ f ≤ 2 * g,
      c.vx * ccf 2 c.m c.s g +
        (c.ua-(c.vg * f + c.vh1 * (2 * g-1-f) + c.vh2 * (2 * g-2-f))) * e <=
      c.unNum.toNat +
        (c.vlcg * (ul8.charge c.d2 c.dg c.d1 f) +
         c.vlch1 * (2 * g-1-f-j) +
         c.vlch2 * (2 * g-2-f-k) +
         (if 1<=j/\2<=k then c.vrh * ug0 j (2 * g-1-f) k (2 * g-2-f) else 0) +
         (if c.hasDStar=true then c.vrf0 * uja c.mode c.dg d g f else 0) +
         (if c.mode=2 then c.vh11 * (2 * g-2-f) else 0)) * e:=by
  intro k j d K0 e g wp f y
  unfold esB at wi
  have N:(@Bool.casesOn (fun _=>Bool) (Nat.ble 1 j) false (Nat.ble 2 k))=decide (1<=j/\2<=k):=by
    cases h1:Nat.ble 1 j<;>cases h2:Nat.ble 2 k
    ·have a:=bOA h1;simp[show ¬(1<=j/\2<=k) by omega]
    ·have a:=bOA h1;simp[show ¬(1<=j/\2<=k) by omega]
    ·have b:=bOA h2;simp[show ¬(1<=j/\2<=k) by omega]
    ·have a:=Nat.ble_eq.mp h1;have b:=Nat.ble_eq.mp h2;simp[show 1<=j/\2<=k by omega]
  have wd: @Bool.rec (fun _=>ℕ) c.dStar (c.dStar.sub 1) (c.mode.beq 3)=d:=by
    dsimp only[d];cases h:c.mode.beq 3
    ·change c.dStar=if (c.mode.beq 3)=true then _ else _;rw[h];rfl
    ·change c.dStar-1=if (c.mode.beq 3)=true then _ else _;rw[h];rfl
  have wk:(a1x (@Bool.rec (fun _=>ℕ) 0 c.dStar c.hasDStar) (a1x c.d1 c.d2)).add 3=K0:=by
    dsimp only[K0];change a1x (@Bool.rec (fun _=>ℕ) 0 c.dStar c.hasDStar) (a1x c.d1 c.d2) + 3=_
    rw[cTL,cTL];cases c.hasDStar<;>rfl
  have i: @Bool.rec (fun _=>ℕ) (c.m.mul c.m) 1 (c.m.beq 0)=e:=by
    dsimp only[e];cases h:c.m.beq 0
    ·change c.m * c.m=if (c.m.beq 0)=true then 1 else _;rw[h];rfl
    ·change 1=if (c.m.beq 0)=true then 1 else _;rw[h];rfl
  have wn: @Bool.rec (fun _=>ℕ) ((@Bool.rec (fun _=>ℕ) (cai c.m c.s) 0 (c.m.beq 0)).sub (cai (c.m.sub g) (c.s.sub 2))) 0 (c.m.beq 0) =
      ccf 2 c.m c.s g:=by
    unfold ccf;cases h:c.m.beq 0
    · change cai c.m c.s-cai (c.m-g) (c.s-2)=if (c.m.beq 0)=true then 0 else uun c.m c.s-uun (c.m-g) (c.s-2)
      rw[h,f4h,f4h];rfl
    ·change 0=if (c.m.beq 0)=true then 0 else _;rw[h];rfl
  have W: @Bool.rec (fun _=>Bool) false (!c.vrh.beq 0) (@Bool.rec (fun _=>Bool) false (Nat.ble 2 (c.d2.sub c.dg)) (Nat.ble 1 (c.d1.sub c.dg))) =
      (decide (1<=j/\2<=k) && (c.vrh != 0)):=by
    change @Bool.rec (fun _=>Bool) false (!c.vrh.beq 0) (@Bool.casesOn (fun _=>Bool) (Nat.ble 1 j) false (Nat.ble 2 k))=_
    rw[N];cases decide (1<=j/\2<=k)<;>rfl
  have M: @Bool.rec (fun _=>Bool) false (!c.vrf0.beq 0) c.hasDStar =
      (c.hasDStar && (c.vrf0 != 0)):=by cases c.hasDStar<;>rfl
  have L: @Bool.rec (fun _=>Bool) false (!c.vh11.beq 0) (c.mode.beq 2) =
      ((c.mode == 2) && (c.vh11 != 0)):=by
    cases h:c.mode.beq 2
    ·change false=((c.mode.beq 2) && (c.vh11 != 0));rw[h];rfl
    ·change (!c.vh11.beq 0)=((c.mode.beq 2) && (c.vh11 != 0));rw[h];rfl
  have n:=(fNE _ _).mp wi g (by change g < (a1x (@Bool.rec (fun _=>ℕ) 0 c.dStar c.hasDStar) (a1x c.d1 c.d2)).add 3 + 1;rw[wk];omega)
  dsimp only at n
  rw[wd,i,wn,W,M,L,cTM,cTM,cTL] at n
  have wj:g.add g=2 * g:=by change g + g=2 * g;omega
  rw[wj] at n
  set E:=ccf 2 c.m c.s g
  set J:=c.ua-max (min c.vg c.vh1 * (2 * g-1)) (min c.vg (c.vh1 + c.vh2) * (2 * g-2))
  set h1:=c.ua-(c.vg * f + c.vh1 * (2 * g-1-f) + c.vh2 * (2 * g-2-f))
  set r:=
    c.vlcg * (ul8.charge c.d2 c.dg c.d1 f) +
    c.vlch1 * (2 * g-1-f-j) +
    c.vlch2 * (2 * g-2-f-k) +
    (if 1<=j/\2<=k then c.vrh * ug0 j (2 * g-1-f) k (2 * g-2-f) else 0) +
    (if c.hasDStar=true then c.vrf0 * uja c.mode c.dg d g f else 0) +
    (if c.mode=2 then c.vh11 * (2 * g-2-f) else 0)
  have B:h1<=J:=lWV c.ua c.vg c.vh1 c.vh2 g f y
  cases hU:Nat.ble (c.vx * E + J * e) c.unNum.toNat
  · change @Bool.rec (fun _=>Bool) _ true (Nat.ble (c.vx * E + J * e) c.unNum.toNat)=true at n
    rw[hU] at n
    have P: @Bool.rec (fun _=>Bool) false (@Bool.rec (fun _=>Bool) false (@Bool.rec (fun _=>Bool) false (d.ble ((2 * g).add 2)) (Nat.blt 0 g)) (!c.mode.beq 3))
        (c.hasDStar && (c.vrf0 != 0)) =
        ((c.hasDStar && (c.vrf0 != 0)) && !(c.mode == 3) && Nat.blt 0 g && Nat.ble d (2 * g + 2)):=by
      cases(c.hasDStar && (c.vrf0 != 0))<;>cases(!c.mode.beq 3)<;>cases(Nat.blt 0 g)<;>rfl
    change @Bool.rec (fun _=>Bool) _ true (cQR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)=true at n
    rw[P] at n
    set q:=(c.hasDStar && (c.vrf0 != 0)) && !(c.mode == 3) && Nat.blt 0 g && Nat.ble d (2 * g + 2)
    set z:=c.vx * E + J * e-c.unNum.toNat
    cases hsk:cQR c.dg j k d c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 e z
        (2 * g) (2 * g-1) (2 * g-2) (c.dg * (2 * g)) (d * c.dg)
        (decide (1<=j/\2<=k) && (c.vrh != 0)) q
    · change @Bool.rec (fun _=>Bool) (cvs (2 * g + 1) _) true
        (cQR c.dg j k d c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 e z
          (2 * g) (2 * g-1) (2 * g-2) (c.dg * (2 * g)) (d * c.dg)
          (decide (1<=j/\2<=k) && (c.vrh != 0)) q)=true at n
      rw[hsk] at n
      have p:=(fNE _ _).mp n f (by omega)
      have wc: @Bool.rec (fun _=>ℕ) (f.sub c.dg) (a1x (f.sub c.dg) (f.mod 2))
          (@Bool.rec (fun _=>Bool) false (@Bool.rec (fun _=>Bool) false (c.d1.beq 9) (c.dg.beq 8)) (c.d2.beq 8)) =
          ul8.charge c.d2 c.dg c.d1 f:=by
        unfold ul8.charge
        by_cases h1:c.d2=8<;>by_cases h2:c.dg=8<;>by_cases U:c.d1=9
        ·rw[h1,h2,U];change a1x (f-8) (f % 2)=_;rw[cTL];simp
        · have b3:c.d1.beq 9=false:=a8R U
          rw[h1,h2,b3];simp[U]
        · have b2:c.dg.beq 8=false:=a8R h2
          rw[h1,b2];simp[h2]
        · have b2:c.dg.beq 8=false:=a8R h2
          rw[h1,b2];simp[h2]
        · have S:c.d2.beq 8=false:=a8R h1
          rw[S];simp[h1]
        · have S:c.d2.beq 8=false:=a8R h1
          rw[S];simp[h1]
        · have S:c.d2.beq 8=false:=a8R h1
          rw[S];simp[h1]
        · have S:c.d2.beq 8=false:=a8R h1
          rw[S];simp[h1]
      rw[wc,f4e] at p
      set l:=
        c.vlcg * ul8.charge c.d2 c.dg c.d1 f +
        c.vlch1 * (2 * g-1-f-j) +
        c.vlch2 * (2 * g-2-f-k) +
        (@Bool.rec (fun _=>ℕ) 0
          (c.vrh * ug0 j (2 * g-1-f) k (2 * g-2-f))
          (decide (1<=j/\2<=k) && (c.vrh != 0))) +
        (@Bool.rec (fun _=>ℕ) 0 (c.vh11 * (2 * g-2-f)) ((c.mode == 2) && (c.vh11 != 0)))
      have C:l + (if c.hasDStar=true then c.vrf0 * uja c.mode c.dg d g f else 0)=r:=by
        dsimp only[l,r]
        have e1:(@Bool.rec (fun _=>ℕ) 0
            (c.vrh * ug0 j (2 * g-1-f) k (2 * g-2-f))
            (decide (1<=j/\2<=k) && (c.vrh != 0))) =
            (if 1<=j/\2<=k then c.vrh * ug0 j (2 * g-1-f) k (2 * g-2-f) else 0):=by
          by_cases H:1<=j/\2<=k
          · by_cases hv:c.vrh=0
            ·rw[hv];simp[H]
            · have K:(decide (1<=j/\2<=k) && (c.vrh != 0))=true:=by simp[H,hv]
              rw[K,if_pos H]
          · have K:(decide (1<=j/\2<=k) && (c.vrh != 0))=false:=by simp[H]
            rw[K,if_neg H]
        have e2:(@Bool.rec (fun _=>ℕ) 0 (c.vh11 * (2 * g-2-f)) ((c.mode == 2) && (c.vh11 != 0))) =
            (if c.mode=2 then c.vh11 * (2 * g-2-f) else 0):=by
          by_cases H:c.mode=2
          · by_cases hv:c.vh11=0
            ·rw[hv];simp[H]
            · have K:((c.mode == 2) && (c.vh11 != 0))=true:=by simp[H,hv]
              rw[K,if_pos H]
          · have K:((c.mode == 2) && (c.vh11 != 0))=false:=by simp[H]
            rw[K,if_neg H]
        rw[e1,e2];ac_rfl
      cases hB:Nat.ble (c.vx * E + h1 * e) (c.unNum.toNat + l * e)
      · change (@Bool.casesOn (fun _=>Bool)
          (Nat.ble (c.vx * E + h1 * e) (c.unNum.toNat + l * e))
          (@Bool.casesOn (fun _=>Bool) (c.hasDStar && (c.vrf0 != 0)) false
            (Nat.ble (c.vx * E + h1 * e)
              (c.unNum.toNat + (l + c.vrf0 *
                (@Bool.casesOn (fun _=>ℕ) q
                  (cNz c.mode c.dg d g f)
                  (c.dg * (2 * g) + d * f-d * c.dg))) * e)))
          true)=true at p
        rw[hB] at p
        cases hRf:(c.hasDStar && (c.vrf0 != 0))
        ·rw[hRf] at p;cases p
        · rw[hRf] at p
          have we:c.hasDStar=true:=by simp at hRf;exact hRf.1
          have wh:=Nat.ble_eq.mp p
          have O:(@Bool.casesOn (fun _=>ℕ) q
              (cNz c.mode c.dg d g f)
              (c.dg * (2 * g) + d * f-d * c.dg))<=uja c.mode c.dg d g f:=by
            cases hu:q
            ·rw[i1j]
            · dsimp only[q] at hu
              simp only[Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at hu
              rcases hu with ⟨⟨⟨_,wm⟩,wf⟩,wl⟩
              have V:c.dg * (2 * g)=2 * c.dg * g:=by ring
              rw[V]
              exact fPl c.mode c.dg d g f wm w (x we) u
                (Nat.blt_eq.mp wf) (Nat.ble_eq.mp wl)
          have t:l + c.vrf0 * (@Bool.casesOn (fun _=>ℕ) q
              (cNz c.mode c.dg d g f)
              (c.dg * (2 * g) + d * f-d * c.dg))<=r:=by
            rw[<- C,if_pos we]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left c.vrf0 O) l
          exact wh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right e t) _)
      · have wg:=Nat.ble_eq.mp hB
        have t:l<=r:=by omega
        exact wg.trans (Nat.add_le_add_left (Nat.mul_le_mul_right e t) _)
    ·
      have wa:z<=r * e:=by
        unfold cQR at hsk
        have v:=fun a b ha K h=>isQ c g e z a b f w x u ha K h
        set o:=dLZ c.dg j k d c.vlcg c.vlch1 c.vlch2 c.vrh c.vrf0 e z
          (2 * g-1) (2 * g-2) (c.dg * (2 * g)) (d * c.dg)
          (decide (1<=j/\2<=k) && (c.vrh != 0)) q
        dsimp only at hsk
        cases hc0:o 0 (2 * g)
        · rw[hc0] at hsk
          set G:=a4G (2 * g) c.dg
          cases h1:(@Bool.rec (fun _=>Bool) false (o G (2 * g)) (o 0 G))
          · rw[h1] at hsk
            set p2:=(2 * g-2).sub k
            set p3:=(2 * g-1).sub j
            set Q:=a4G G p2
            set R:=a1x G p2
            cases h2:(@Bool.rec (fun _=>Bool) false
                (@Bool.rec (fun _=>Bool) false (o R (2 * g)) (o Q R)) (o 0 Q))
            · rw[h2] at hsk
              set A:=a4G G p3
              set D:=a1x G p3
              have U:o 0 A=true/\o A D=true/\o D (2 * g)=true:=by
                cases ca:o 0 A<;>rw[ca] at hsk
                ·cases hsk
                · cases cb:o A D<;>rw[cb] at hsk
                  ·cases hsk
                  ·exact⟨rfl,rfl,hsk⟩
              rcases le_total f A with I | I
              ·exact v 0 A (Nat.zero_le _) I U.1
              · rcases le_total f D with F | F
                ·exact v A D I F U.2.1
                ·exact v D (2 * g) F y U.2.2
            · have T:o 0 Q=true/\o Q R=true/\o R (2 * g)=true:=by
                cases ca:o 0 Q<;>rw[ca] at h2
                ·cases h2
                · cases cb:o Q R<;>rw[cb] at h2
                  ·cases h2
                  ·exact⟨rfl,rfl,h2⟩
              rcases le_total f Q with I | I
              ·exact v 0 Q (Nat.zero_le _) I T.1
              · rcases le_total f R with F | F
                ·exact v Q R I F T.2.1
                ·exact v R (2 * g) F y T.2.2
          · have wb:o 0 G=true/\o G (2 * g)=true:=by
              cases ca:o 0 G<;>rw[ca] at h1
              ·cases h1
              ·exact⟨rfl,h1⟩
            rcases le_total f G with I | I
            ·exact v 0 G (Nat.zero_le _) I wb.1
            ·exact v G (2 * g) I y wb.2
        ·exact v 0 (2 * g) (Nat.zero_le _) y hc0
      have hm:=Nat.mul_le_mul_right e B
      omega
  · have wo:=Nat.ble_eq.mp hU
    have hm:=Nat.mul_le_mul_right e B
    omega
private def dzK (w a W u:ℕ):ℕ:=
  @Bool.casesOn (fun _=>ℕ) (Nat.ble u W) 0
    (let t:=Nat.sub W u
     let b:=Nat.div t a
     Nat.sub (Nat.mul (Nat.add b 1) (Nat.add (Nat.div t 2) 1))
             (Nat.div (Nat.mul (Nat.mul w b) (Nat.add b 1)) 2))
private lemma fI6 (w W u:ℕ):dzK w (w + w) W u=uz0.bm0 w W u:=by
  unfold dzK uz0.bm0
  have a:w + w=2 * w:=by omega
  cases h:Nat.ble u W
  · have d: ¬(u<=W):=by have:=bOA h;omega
    simp only[d, ↓reduceIte]
  · have c:u<=W:=Nat.ble_eq.mp h
    simp only[c, ↓reduceIte]
    change (let t:=W-u;let b:=t/(w + w);(b + 1) * (t/2 + 1)-w * b * (b + 1)/2)=_
    rw[a]
private def cri (w a b W s:ℕ):ℕ->ℕ->ℕ
 | 0,acc=>acc
 | Nat.succ k,acc =>
  let c:=Nat.mul k a
  let d:=dzK w b W c
  let e:= @Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0 (dzK w b W (Nat.add c w))
  cri w a b W s k (Nat.add acc (Nat.add d e))
private lemma ib5 (w W s:ℕ): ∀ n a,
    cri w (w-1) (w + w) W s n a =
    a + uz0.fold (fun k=>uz0.bm0 w W (k * (w-1)) +
      if k < s then uz0.bm0 w W (k * (w-1) + w) else 0) n:=by
  intro n
  induction n with
  | zero=>intro a;simp[cri,uz0.fold]
  | succ k ih =>
    intro a
    simp only[cri,uz0.fold,ih]
    rw[fI6,fI6]
    have b:(@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0 (uz0.bm0 w W (k * (w-1) + w))) =
        (if k < s then uz0.bm0 w W (k * (w-1) + w) else 0):=by
      cases h:Nat.blt k s
      · have c: ¬(k < s):=by have:=dyy h;omega
        simp[c]
      ·simp[Nat.blt_eq.mp h]
    change a + (uz0.bm0 w W (k * (w-1)) +
      (@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0 (uz0.bm0 w W (k * (w-1) + w)))) + _=_
    rw[b];omega
private def cPE (w W s:ℕ):ℕ:=
 cri w (Nat.sub w 1) (Nat.add w w) W s (Nat.add s 1) 0
private lemma ihF (w W s:ℕ):cPE w W s=uz0.bsi w W s:=by
 unfold cPE uz0.bsi
 change cri w (w-1) (w + w) W s (s + 1) 0=_
 rw[ib5,Nat.zero_add]
private def blu (n a d:ℕ):ℕ:=
 let t:=a4G n (Nat.add (Nat.div a d) 1)
 Nat.sub (Nat.mul t a) (Nat.mul (Nat.div (Nat.mul t (Nat.sub t 1)) 2) d)
private lemma dDB (n a d:ℕ):blu n a d=uz0.row n a d:=by
 unfold blu uz0.row;simp only[cTM];rfl
private def cuj (a c b d e s:ℕ):ℕ->ℕ->ℕ
 | 0,acc=>acc
 | Nat.succ k,acc =>
  let f:=Nat.mul k d
  let g:=blu a (Nat.sub c f) b
  let h:= @Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0 (blu a (Nat.sub c (Nat.add f e)) b)
  cuj a c b d e s k (Nat.add acc (Nat.add g h))
private lemma iqq (w cap s D a:ℕ): ∀ n b,
    cuj (cap/(w + w) + 1) a ((w + w) * D) ((w-1) * D) (w * D) s n b =
    b + uz0.fold (fun k =>
      uz0.row (cap/(2 * w) + 1) (a-(k * (w-1) + 0 * w) * D) (2 * w * D) +
      if k < s then uz0.row (cap/(2 * w) + 1) (a-(k * (w-1) + 1 * w) * D) (2 * w * D) else 0) n:=by
  have c:w + w=2 * w:=by omega
  intro n
  induction n with
  | zero=>intro b;simp[cuj,uz0.fold]
  | succ k ih =>
    intro b
    simp only[cuj,uz0.fold,ih]
    rw[dDB,dDB]
    have e:k * ((w-1) * D)=(k * (w-1) + 0 * w) * D:=by ring
    have f:k * ((w-1) * D) + w * D=(k * (w-1) + 1 * w) * D:=by ring
    have d:(@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0
        (uz0.row (cap/(w + w) + 1) (a-(k * ((w-1) * D) + w * D)) ((w + w) * D))) =
        (if k < s then uz0.row (cap/(2 * w) + 1) (a-(k * (w-1) + 1 * w) * D) (2 * w * D) else 0):=by
      rw[c,f]
      cases h:Nat.blt k s
      · have g: ¬(k < s):=by have:=dyy h;omega
        simp[g]
      ·simp[Nat.blt_eq.mp h]
    change b + (uz0.row (cap/(w + w) + 1) (a-k * ((w-1) * D)) ((w + w) * D) +
      (@Bool.casesOn (fun _=>ℕ) (Nat.blt k s) 0
        (uz0.row (cap/(w + w) + 1) (a-(k * ((w-1) * D) + w * D)) ((w + w) * D)))) + _=_
    rw[d,c,e];omega
private def cVR (w cap s:ℕ) (z a:ℤ):ℤ:=
 let D:=a.toNat
 let d:=(Int.add z (Int.mul 2 a)).toNat
 let b:=Nat.add (Nat.div cap (Nat.add w w)) 1
 let c:=Nat.mul (Nat.add w w) D
 let e:=Nat.mul (Nat.sub w 1) D
 let f:=Nat.mul w D
 Int.mul (Int.mul (Int.ofNat (Nat.mul 4 w)) a)
  (Int.ofNat (cuj b d c e f s (Nat.add s 1) 0))
private lemma iH0 (w cap s:ℕ) (z a:ℤ):cVR w cap s z a=uz0.sharp w cap s z a:=by
  unfold cVR uz0.sharp
  change (4 * w:ℕ) * a * (cuj (cap/(w + w) + 1) (z + 2 * a).toNat ((w + w) * a.toNat)
    ((w-1) * a.toNat) (w * a.toNat) s (s + 1) 0:ℕ)=_
  rw[iqq,Nat.zero_add]
  simp only[Nat.cast_mul,Nat.cast_ofNat]
private def ceF (a b:ℤ):Bool:=
 @Int.casesOn (fun _=>Bool) a
  (fun m => @Int.casesOn (fun _=>Bool) b (fun n=>Nat.ble m n) (fun _=>false))
  (fun m => @Int.casesOn (fun _=>Bool) b (fun _=>true) (fun n=>Nat.ble n m))
private def b1Z (a b:ℤ):Bool:=
 @Int.casesOn (fun _=>Bool) a
  (fun m => @Int.casesOn (fun _=>Bool) b (fun n=>Nat.blt m n) (fun _=>false))
  (fun m => @Int.casesOn (fun _=>Bool) b (fun _=>true) (fun n=>Nat.blt n m))
private def ceI (a b:ℤ):ℤ:=
 @Bool.casesOn (fun _=>ℤ) (ceF a b) a b
private lemma fQD (a b:ℤ):ceF a b=true↔a<=b:=by
 cases a with
 | ofNat m =>
  cases b with
  | ofNat n=>unfold ceF;simp only[Nat.ble_eq,Int.ofNat_eq_natCast];omega
  | negSucc n=>unfold ceF;simp only[Int.ofNat_eq_natCast,Int.negSucc_eq,Bool.false_eq_true,false_iff];omega
 | negSucc m =>
  cases b with
  | ofNat n=>unfold ceF;simp only[Int.ofNat_eq_natCast,Int.negSucc_eq,true_iff];omega
  | negSucc n=>unfold ceF;simp only[Nat.ble_eq,Int.negSucc_eq];omega
private lemma fQE (a b:ℤ):b1Z a b=true↔a < b:=by
 cases a with
 | ofNat m =>
  cases b with
  | ofNat n=>unfold b1Z;simp only[Nat.blt_eq,Int.ofNat_eq_natCast];omega
  | negSucc n=>unfold b1Z;simp only[Int.ofNat_eq_natCast,Int.negSucc_eq,Bool.false_eq_true,false_iff];omega
 | negSucc m =>
  cases b with
  | ofNat n=>unfold b1Z;simp only[Int.ofNat_eq_natCast,Int.negSucc_eq,true_iff];omega
  | negSucc n=>unfold b1Z;simp only[Nat.blt_eq,Int.negSucc_eq];omega
private lemma eqQ (a b:ℤ):ceI a b=max a b:=by
  unfold ceI
  cases h:ceF a b
  · have d: ¬(a<=b):=fun c=>Bool.false_ne_true (h.symm.trans ((fQD a b).mpr c))
    dsimp only;exact(max_eq_left (by omega)).symm
  ·dsimp only;exact(max_eq_right ((fQD a b).mp h)).symm
private def cvI (c:aej) (g h:ℤ) (n j:Bool) (b:ℤ)
    (o k m f:ℕ):ℤ:=
  let l:=Int.ofNat (Nat.mul o f)
  let a:=Int.ofNat (Nat.mul m k)
  let e:=Int.ofNat (Nat.mul k f)
  let d:=Int.ofNat wY
  Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add
    (Int.neg (Int.mul (Int.mul (Int.ofNat c.ua) (Int.ofNat A)) e))
    (Int.mul (Int.ofNat c.vg) (Int.mul a d)))
    (Int.mul (Int.ofNat c.vh1) (Int.add (Int.mul (Int.sub (Int.sub l e) a) d) e)))
    (Int.mul (Int.ofNat c.vh2) (Int.add (Int.mul (Int.sub (Int.sub l (Int.mul 2 e)) a) d) (Int.mul 2 e))))
    (Int.mul (Int.ofNat c.vlcg) (Int.mul (Int.sub a (Int.mul (Int.ofNat c.dg) e)) d)))
    (Int.mul (Int.ofNat c.vlch1) (Int.add (Int.mul (Int.sub (Int.sub l (Int.mul (Int.add 1 g) e)) a) d) e)))
    (Int.mul (Int.ofNat c.vlch2) (Int.add (Int.mul (Int.sub (Int.sub l (Int.mul (Int.add 2 h) e)) a) d) (Int.mul 2 e))))
    (@Bool.casesOn (fun _=>ℤ) n 0
      (Int.mul (Int.ofNat c.vrh)
        (Int.add (Int.mul (Int.sub (Int.add (Int.mul h (Int.sub (Int.sub l e) a))
                                           (Int.mul g (Int.sub (Int.sub l (Int.mul 2 e)) a)))
                                  (Int.mul (Int.mul g h) e)) d)
                 (Int.mul (Int.add h (Int.mul 2 g)) e)))))
    (@Bool.casesOn (fun _=>ℤ) c.hasDStar 0
      (Int.mul (Int.ofNat c.vrf0)
        (Int.mul (Int.add (Int.mul (Int.ofNat c.dg) (Int.sub l (Int.mul b e)))
                          (Int.mul b a)) d))))
    (@Bool.casesOn (fun _=>ℤ) j 0
      (Int.mul (Int.ofNat c.vh11) (Int.add (Int.mul (Int.sub (Int.sub l (Int.mul 4 e)) a) d) e)))
private def dAa (c:aej) (p q:ℤ) (j e:Bool) (b n:ℤ)
    (h a o d:ℕ):Bool:=
  let r:=Int.mul (cvI c p q j e b h a c.dg 1) (Int.ofNat d)
  let t:=cvI c p q j e b h a o d
  let f:=ceI r t
  let u:=Int.ofNat (Nat.mul a d)
  @Bool.casesOn (fun _=>Bool) (Nat.beq c.m 0)
    (let W:=Nat.sub (Nat.mul (Nat.mul 2 A) c.m) 1
     let k:=Int.ofNat (Nat.mul (Nat.mul 8 wY) a)
     let g:=Int.ofNat (Nat.mul (Nat.mul 8 wY) (Nat.mul a a))
     let w:=cPE wY W c.s
     let v:=Int.ofNat a
     let x:=cVR wY W (Nat.sub c.s 2) (Int.sub (Int.mul (Int.ofNat W) v) (Int.mul (Int.ofNat h) (Int.ofNat wY))) v
     let y:=Int.sub (Int.mul (Int.ofNat w) g) (ceI g x)
     let l:=Int.sub (Int.mul (Int.add (Int.mul (Int.mul c.unNum (Int.ofNat N)) u) (Int.mul f n)) k)
                           (Int.mul (Int.mul (Int.ofNat c.vx) y) (Int.ofNat d))
     let D:=Int.mul (Int.mul (Int.mul (Int.ofNat N) n) k) u
     b1Z (Int.mul l (Int.ofNat c.δDen))
            (Int.neg (Int.mul (Int.mul (Int.ofNat c.vx) (Int.ofNat c.δNum)) D)))
    (b1Z (Int.add (Int.mul (Int.mul c.unNum (Int.ofNat N)) u) f) 0)
lemma fE3 (c:aej) (g d t e:ℕ)
    (i:0 < d) (O:0 < e) (T:c.m=0\/0 < c.δDen):
    let y:ℕ:=c.d2-c.dg
    let w:ℕ:=c.d1-c.dg
    let o:Bool:= @Bool.casesOn (fun _=>Bool) (Nat.ble 1 w) false (Nat.ble 2 y)
    let p:Bool:=Nat.beq c.mode 2
    let l:ℕ:= @Bool.casesOn (fun _=>ℕ) (Nat.beq c.mode 3) c.dStar (Nat.sub c.dStar 1)
    let f:ℤ:=Int.ofNat (@Bool.casesOn (fun _=>ℕ) (Nat.beq c.m 0) (Nat.mul c.m c.m) 1)
    dAa c (Int.ofNat w) (Int.ofNat y) o p (Int.ofNat l) f g d t e=true ->
    cLa c g d c.dg 1=true/\cLa c g d t e=true:=by
  intro y w o p l f L
  have D:o=decide (1<=c.d1-c.dg/\2<=c.d2-c.dg):=by
    dsimp only[o,w,y]
    cases h1:Nat.ble 1 (c.d1-c.dg)<;>cases h2:Nat.ble 2 (c.d2-c.dg)
    ·have a:=bOA h1;simp[show ¬(1<=c.d1-c.dg/\2<=c.d2-c.dg) by omega]
    ·have a:=bOA h1;simp[show ¬(1<=c.d1-c.dg/\2<=c.d2-c.dg) by omega]
    ·have b:=bOA h2;simp[show ¬(1<=c.d1-c.dg/\2<=c.d2-c.dg) by omega]
    ·have a:=Nat.ble_eq.mp h1;have b:=Nat.ble_eq.mp h2;simp[show 1<=c.d1-c.dg/\2<=c.d2-c.dg by omega]
  have P:(Int.ofNat l)=if (c.mode == 3)=true then ((c.dStar-1:ℕ):ℤ) else (c.dStar:ℤ):=by
    dsimp only[l];cases h:Nat.beq c.mode 3
    ·change (c.dStar:ℤ)=if (Nat.beq c.mode 3)=true then _ else _;rw[h];rfl
    ·change ((c.dStar-1:ℕ):ℤ)=if (Nat.beq c.mode 3)=true then _ else _;rw[h];rfl
  have C:f=if (c.m == 0)=true then 1 else (c.m:ℤ) * (c.m:ℤ):=by
    dsimp only[f];cases h:Nat.beq c.m 0
    ·change ((c.m * c.m:ℕ):ℤ)=if (Nat.beq c.m 0)=true then 1 else _;rw[h];simp
    ·change (1:ℤ)=if (Nat.beq c.m 0)=true then 1 else _;rw[h];rfl
  have q: ∀ r k:ℕ,
      cvI c (Int.ofNat w) (Int.ofNat y) o p (Int.ofNat l) g d r k =
      (-(c.ua:ℤ) * (A:ℤ) * ((d:ℤ) * (k:ℤ)) +
       (c.vg:ℤ) * (((r:ℤ) * (d:ℤ)) * (wY:ℤ)) +
       (c.vh1:ℤ) * ((((g:ℤ) * (k:ℤ))-((d:ℤ) * (k:ℤ))-((r:ℤ) * (d:ℤ))) * (wY:ℤ) + ((d:ℤ) * (k:ℤ))) +
       (c.vh2:ℤ) * ((((g:ℤ) * (k:ℤ))-2 * ((d:ℤ) * (k:ℤ))-((r:ℤ) * (d:ℤ))) * (wY:ℤ) + 2 * ((d:ℤ) * (k:ℤ))) +
       (c.vlcg:ℤ) * ((((r:ℤ) * (d:ℤ))-(c.dg:ℤ) * ((d:ℤ) * (k:ℤ))) * (wY:ℤ)) +
       (c.vlch1:ℤ) * ((((g:ℤ) * (k:ℤ))-(1 + ((c.d1-c.dg:ℕ):ℤ)) * ((d:ℤ) * (k:ℤ))-((r:ℤ) * (d:ℤ))) * (wY:ℤ) + ((d:ℤ) * (k:ℤ))) +
       (c.vlch2:ℤ) * ((((g:ℤ) * (k:ℤ))-(2 + ((c.d2-c.dg:ℕ):ℤ)) * ((d:ℤ) * (k:ℤ))-((r:ℤ) * (d:ℤ))) * (wY:ℤ) + 2 * ((d:ℤ) * (k:ℤ))) +
       (if 1<=c.d1-c.dg/\2<=c.d2-c.dg then
         (c.vrh:ℤ) * ((((c.d2-c.dg:ℕ):ℤ) * (((g:ℤ) * (k:ℤ))-((d:ℤ) * (k:ℤ))-((r:ℤ) * (d:ℤ))) +
           ((c.d1-c.dg:ℕ):ℤ) * (((g:ℤ) * (k:ℤ))-2 * ((d:ℤ) * (k:ℤ))-((r:ℤ) * (d:ℤ))) -
           ((c.d1-c.dg:ℕ):ℤ) * ((c.d2-c.dg:ℕ):ℤ) * ((d:ℤ) * (k:ℤ))) * (wY:ℤ) +
          (((c.d2-c.dg:ℕ):ℤ) + 2 * ((c.d1-c.dg:ℕ):ℤ)) * ((d:ℤ) * (k:ℤ))) else 0) +
       (if c.hasDStar=true then
         (c.vrf0:ℤ) * (((c.dg:ℤ) * (((g:ℤ) * (k:ℤ))-(if (c.mode == 3)=true then ((c.dStar-1:ℕ):ℤ) else (c.dStar:ℤ)) * ((d:ℤ) * (k:ℤ))) +
           (if (c.mode == 3)=true then ((c.dStar-1:ℕ):ℤ) else (c.dStar:ℤ)) * ((r:ℤ) * (d:ℤ))) * (wY:ℤ)) else 0) +
       (if (c.mode == 2)=true then
         (c.vh11:ℤ) * ((((g:ℤ) * (k:ℤ))-4 * ((d:ℤ) * (k:ℤ))-((r:ℤ) * (d:ℤ))) * (wY:ℤ) + ((d:ℤ) * (k:ℤ))) else 0)):=by
    intro r k
    unfold cvI
    dsimp only
    rw[D,P]
    have J: ∀ (b:Bool) (x:ℤ), @Bool.rec (fun _=>ℤ) 0 x b=if b=true then x else 0:=by
      intro b x;cases b<;>rfl
    rw[J,J,J]
    simp only[decide_eq_true_eq]
    have I: ∀ a b:ℕ,(Int.ofNat (a.mul b))=(a:ℤ) * (b:ℤ):=fun a b=>by
      change ((a * b:ℕ):ℤ)=_;push_cast;rfl
    have S: ∀ a b c:ℤ,((a.mul b).mul c).neg=-a * b * c:=fun a b c=>by
      change -((a * b) * c)=_;ring
    simp only[I,S,Int.ofNat_eq_natCast]
    rfl
  unfold dAa at L
  set n:=cvI c (Int.ofNat w) (Int.ofNat y) o p (Int.ofNat l) g d c.dg 1
  set v:=cvI c (Int.ofNat w) (Int.ofNat y) o p (Int.ofNat l) g d t e
  set j:=ceI (n * (e:ℤ)) v
  have Q:n * (e:ℤ)<=j:=by dsimp only[j];rw[eqQ];exact le_max_left _ _
  have R:v<=j:=by dsimp only[j];rw[eqQ];exact le_max_right _ _
  have U:(0:ℤ) < (e:ℤ):=by exact_mod_cast O
  by_cases E:c.m=0
  · have z:Nat.beq c.m 0=true:=by rw[E];rfl
    change (@Bool.casesOn (fun _=>Bool) (Nat.beq c.m 0) _
      (b1Z (c.unNum * (N:ℤ) * ((d * e:ℕ):ℤ) + j) 0))=true at L
    rw[z] at L
    have K:=(fQE _ _).mp L
    push_cast at K
    constructor<;>(unfold cLa;dsimp only;rw[show (c.m == 0)=true from z];simp only[↓reduceIte,decide_eq_true_eq])
    · rw[<- q c.dg 1]
      have h1:(c.unNum * (N:ℤ) * ((d:ℤ) * (1:ℕ)) + n) * (e:ℤ) < 0:=by
        have:(c.unNum * (N:ℤ) * ((d:ℤ) * (1:ℕ)) + n) * (e:ℤ) =
            c.unNum * (N:ℤ) * ((d:ℤ) * (e:ℤ)) + n * (e:ℤ):=by ring
        linarith
      nlinarith
    · rw[<- q t e]
      linarith
  · have z:Nat.beq c.m 0=false:=a8R E
    have W:(0:ℤ) < (c.δDen:ℤ):=by
      rcases T with h0 | wa;exact absurd h0 E;exact_mod_cast wa
    have F:(0:ℤ) < f:=by
      rw[C,show (c.m == 0)=false from z];simp only[Bool.false_eq_true, ↓reduceIte]
      have:(0:ℤ) < (c.m:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero E
      positivity
    have V:(0:ℤ) < 8 * (wY:ℤ) * (d:ℤ):=by
      have hw:(0:ℤ) < (wY:ℤ):=by decide
      have hc:(0:ℤ) < (d:ℤ):=by exact_mod_cast i
      positivity
    change (@Bool.casesOn (fun _=>Bool) (Nat.beq c.m 0) _ _)=true at L
    rw[z] at L
    have K:=(fQE _ _).mp L
    have G:
        ((cPE wY (2 * A * c.m-1) c.s:ℕ):ℤ) * ((8 * wY * (d * d):ℕ):ℤ) -
          ceI ((8 * wY * (d * d):ℕ):ℤ)
            (cVR wY (2 * A * c.m-1) (c.s-2)
              (((2 * A * c.m-1:ℕ):ℤ) * (d:ℤ)-(g:ℤ) * (wY:ℤ)) (d:ℤ)) =
        aS1 2 c.m c.s (g:ℤ) (d:ℤ):=by
      unfold aS1 en8
      simp only[↓reduceIte,ihF,iH0,eqQ]
      push_cast;ring_nf
    have H:
        (((c.unNum * (N:ℤ) * ((d * e:ℕ):ℤ) + j * f) * ((8 * wY * d:ℕ):ℤ) -
          (c.vx:ℤ) *
            (((cPE wY (2 * A * c.m-1) c.s:ℕ):ℤ) * ((8 * wY * (d * d):ℕ):ℤ) -
              ceI ((8 * wY * (d * d):ℕ):ℤ)
                (cVR wY (2 * A * c.m-1) (c.s-2)
                  (((2 * A * c.m-1:ℕ):ℤ) * (d:ℤ)-(g:ℤ) * (wY:ℤ)) (d:ℤ))) *
            (e:ℤ)) * (c.δDen:ℤ)) <
        -((c.vx:ℤ) * (c.δNum:ℤ) * ((N:ℤ) * f * ((8 * wY * d:ℕ):ℤ) * ((d * e:ℕ):ℤ))):=K
    rw[G] at H
    have wd:
        (((c.unNum * (N:ℤ) * ((d:ℤ) * (e:ℤ)) + j * f) * (8 * (wY:ℤ) * (d:ℤ)) -
          (c.vx:ℤ) * aS1 2 c.m c.s (g:ℤ) (d:ℤ) * (e:ℤ)) * (c.δDen:ℤ)) <
        -((c.vx:ℤ) * (c.δNum:ℤ) * ((N:ℤ) * f * (8 * (wY:ℤ) * (d:ℤ)) * ((d:ℤ) * (e:ℤ)))):=by
      simpa only[Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using H
    have u:(c.m:ℤ) * (c.m:ℤ)=f:=by
      rw[C,show (c.m == 0)=false from z];rfl
    constructor<;>(unfold cLa;dsimp only;rw[show (c.m == 0)=false from z];simp only[Bool.false_eq_true, ↓reduceIte,decide_eq_true_eq])
    · rw[<- q c.dg 1,u]
      have B:0 < f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ):=by positivity
      have I:
          (((c.unNum * (N:ℤ) * ((d:ℤ) * (1:ℕ)) + n * f) * (8 * (wY:ℤ) * (d:ℤ)) -
            (c.vx:ℤ) * aS1 2 c.m c.s (g:ℤ) (d:ℤ) * (1:ℕ)) * (c.δDen:ℤ)) * (e:ℤ) <
          (-((c.vx:ℤ) * (c.δNum:ℤ) * ((N:ℤ) * f * (8 * (wY:ℤ) * (d:ℤ)) * ((d:ℤ) * (1:ℕ))))) * (e:ℤ):=by
        have M:n * (e:ℤ) * (f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ)) <=
            j * (f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ)):=
          mul_le_mul_of_nonneg_right Q B.le
        have wb:
            (((c.unNum * (N:ℤ) * ((d:ℤ) * (1:ℕ)) + n * f) * (8 * (wY:ℤ) * (d:ℤ)) -
              (c.vx:ℤ) * aS1 2 c.m c.s (g:ℤ) (d:ℤ) * (1:ℕ)) * (c.δDen:ℤ)) * (e:ℤ) -
            (((c.unNum * (N:ℤ) * ((d:ℤ) * (e:ℤ)) + j * f) * (8 * (wY:ℤ) * (d:ℤ)) -
              (c.vx:ℤ) * aS1 2 c.m c.s (g:ℤ) (d:ℤ) * (e:ℤ)) * (c.δDen:ℤ)) =
            (n * (e:ℤ)-j) * (f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ)):=by push_cast;ring
        have wc:
            (-((c.vx:ℤ) * (c.δNum:ℤ) * ((N:ℤ) * f * (8 * (wY:ℤ) * (d:ℤ)) * ((d:ℤ) * (1:ℕ))))) * (e:ℤ) =
            -((c.vx:ℤ) * (c.δNum:ℤ) * ((N:ℤ) * f * (8 * (wY:ℤ) * (d:ℤ)) * ((d:ℤ) * (e:ℤ)))):=by push_cast;ring
        linarith
      nlinarith
    · rw[<- q t e,u]
      have B:0 < f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ):=by positivity
      have M:v * (f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ)) <=
          j * (f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ)):=
        mul_le_mul_of_nonneg_right R B.le
      have we:
          (((c.unNum * (N:ℤ) * ((d:ℤ) * (e:ℤ)) + v * f) * (8 * (wY:ℤ) * (d:ℤ)) -
            (c.vx:ℤ) * aS1 2 c.m c.s (g:ℤ) (d:ℤ) * (e:ℤ)) * (c.δDen:ℤ)) -
          (((c.unNum * (N:ℤ) * ((d:ℤ) * (e:ℤ)) + j * f) * (8 * (wY:ℤ) * (d:ℤ)) -
            (c.vx:ℤ) * aS1 2 c.m c.s (g:ℤ) (d:ℤ) * (e:ℤ)) * (c.δDen:ℤ)) =
          (v-j) * (f * (8 * (wY:ℤ) * (d:ℤ)) * (c.δDen:ℤ)):=by ring
      linarith
noncomputable def cMK (c:aej):Bool:=
 if c.cLoDen == 0 || c.cHiDen == 0 || c.dg == 0 || c.dg>c.d1 || c.dg>c.d2 then false
 else if !decide ((c.cLoNum:ℤ)*(c.cHiDen:ℤ)<(c.cHiNum:ℤ)*(c.cLoDen:ℤ)) then false
 else if c.dg % 2 != 0 then false
 else if c.hasDStar && (if c.mode == 3 then c.dStar<=1 else c.dStar == 0) then false
 else if c.mode == 3 && (!c.hasDStar || c.dStar == 0 || (c.dStar-1) % 2 != 0) then false
 else if c.m == 0 && c.vx != 0 then false
 else if c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0) then false
 else if decide (c.unNum<0) then false
 else
  let h:ℕ:=c.d2-c.dg
  let g:ℕ:=c.d1-c.dg
  let u:Bool:=decide (1<=g/\2<=h)
  let p:Bool:=(c.mode == 2)
  let f:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
  let z:ℕ:=max (if c.hasDStar then c.dStar else 0) (max c.d1 c.d2)+3
  let o:ℕ:=if c.m == 0 then 1 else c.m*c.m
  let q:ℤ:=(o:ℤ)
  let d:ℤ:=ujd 2 c.m c.s z-ujd 2 c.m c.s (z-1)
  let j:Bool:=
   (c.vx:ℤ)*d <=
    (2*(c.vlch1:ℤ)+2*(c.vlch2:ℤ) +
     (if u then 2*((g:ℤ)+(h:ℤ))*(c.vrh:ℤ) else 0) +
     (if c.hasDStar then 2*(c.dg:ℤ)*(c.vrf0:ℤ) else 0) +
     (if p then 2*(c.vh11:ℤ) else 0))*q
  let k:Bool:=
   (c.vx:ℤ)*d <=
    (2*(c.vlcg:ℤ) +
     (if c.hasDStar then 2*((c.dg:ℤ)+(f:ℤ))*(c.vrf0:ℤ) else 0))*q
  let x:Bool:=esB c
  let l:ℕ:=max (2+h) (1+g)
  let b (cNum cDen:ℕ):ℕ×ℕ:=
   let t:=wY*cDen
   let w:=wY*cNum+2*cDen
   let y:=(c.dg+l)*t
   if w<=y then (c.dg,1)
   else (w-l*t,t)
  let(cgLoHiN,cgLoHiD):=b c.cLoNum c.cLoDen
  let(cgHiHiN,cgHiHiD):=b c.cHiNum c.cHiDen
  let e:Bool:=@Bool.casesOn (fun _=>Bool) (Nat.ble 1 g) false (Nat.ble 2 h)
  let a:ℕ:=@Bool.casesOn (fun _=>ℕ) (Nat.beq c.mode 3) c.dStar (Nat.sub c.dStar 1)
  let n:ℤ:=Int.ofNat (@Bool.casesOn (fun _=>ℕ) (Nat.beq c.m 0) (Nat.mul c.m c.m) 1)
  let v:Bool:=
   dAa c (Int.ofNat g) (Int.ofNat h) e (Nat.beq c.mode 2) (Int.ofNat a) n c.cLoNum c.cLoDen cgLoHiN cgLoHiD &&
   dAa c (Int.ofNat g) (Int.ofNat h) e (Nat.beq c.mode 2) (Int.ofNat a) n c.cHiNum c.cHiDen cgHiHiN cgHiHiD
  let r:Bool:=
   if c.m == 0 then true
   else a5h 2 c.m c.s c.cHiNum c.cHiDen c.δNum c.δDen 1
  j && k && x && v && r
