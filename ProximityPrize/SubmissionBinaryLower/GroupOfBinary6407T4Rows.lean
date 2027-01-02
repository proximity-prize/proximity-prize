import ProximityPrize.SubmissionBinaryLower.GroupOfP64StripOrders41
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
set_option Elab.async false
set_option linter.all false
section UnitGroupOfBinary6407T4Rows
section
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace ProximityPrize.SubmissionBinaryLower
namespace Og
open ubl ubi umb usf ubx
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish uiw Fa
open scoped BigOperators
def dqT(wY s:ℕ)(c a:ℤ):ℤ:=
 (List.range (s+1)).foldl (fun e k=>
  (List.range 2).foldl (fun b r=>
   if k+r<=s then
    let g:ℤ:=c-((k*(wY-1)+r*wY:ℕ):ℤ)*a
    let d:ℤ:=max 0 (g+(wY:ℤ)*a)
    let f:ℤ:=max 0 g
    b+(d*d+4*a*f+8*(wY:ℤ)*a*a)
   else b) e) 0
private lemma hzV{α:Type*}(l:List α)(f:α->ℤ)(b:ℤ):
  l.foldl (fun c x=>c+f x) b=b+(l.map f).sum:=by
 induction l generalizing b with
 | nil=>simp
 | cons a t ih=>
   simp only[List.foldl_cons,List.map_cons,List.sum_cons,ih]
   ring
private lemma hzX(n:ℕ)(f:ℕ->ℤ):
  ((List.range n).map f).sum = ∑ i∈Finset.range n,f i:=by
 induction n with
 | zero=>simp
 | succ k ih=>
   rw[List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
   simp
lemma hTC(wY s:ℕ)(z:0<wY)(b a:ℤ)(u:0<a):
  (dqT wY s b a:ℚ)/((8*(wY:ℤ)*a*a:ℤ):ℚ) =
   uqX wY ((b:ℚ)/(a:ℚ)) s:=by
 have y:(0:ℚ)<(wY:ℚ):=by exact_mod_cast z
 have h:(0:ℚ)<(a:ℚ):=by exact_mod_cast u
 let e (k r:ℕ):ℤ:=
  if k+r<=s then
   let n:ℤ:=b-((k*(wY-1)+r*wY:ℕ):ℤ)*a
   let f:ℤ:=max 0 (n+(wY:ℤ)*a)
   let l:ℤ:=max 0 n
   f*f+4*a*l+8*(wY:ℤ)*a*a
  else 0
 have q:dqT wY s b a =
   ∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2,e k r:=by
  unfold dqT
  have m: ∀ (o:ℤ)(k:ℕ),
    (List.range 2).foldl (fun d r=>
     if k+r<=s then
      let n:ℤ:=b-((k*(wY-1)+r*wY:ℕ):ℤ)*a
      let f:ℤ:=max 0 (n+(wY:ℤ)*a)
      let l:ℤ:=max 0 n
      d+(f*f+4*a*l+8*(wY:ℤ)*a*a)
     else d) o =
    o + ∑ r∈Finset.range 2,e k r:=by
   intro o k
   have v: ∀ (d:ℤ)(r:ℕ),
     (if k+r<=s then
      let n:ℤ:=b-((k*(wY-1)+r*wY:ℕ):ℤ)*a
      let f:ℤ:=max 0 (n+(wY:ℤ)*a)
      let l:ℤ:=max 0 n
      d+(f*f+4*a*l+8*(wY:ℤ)*a*a)
     else d)=d+e k r:=fun d r=>by dsimp[e];split_ifs<;>ring
   simp_rw[v]
   rw[hzV,hzX]
  simp_rw[m]
  rw[hzV,hzX,zero_add]
 rw[q,Int.cast_sum,Finset.sum_div]
 unfold uqX
 apply Finset.sum_congr rfl;intro k _
 rw[Int.cast_sum,Finset.sum_div]
 apply Finset.sum_congr rfl;intro r _
 dsimp only[e]
 split_ifs with A
 ·set c:ℕ:=k*(wY-1)+r*wY
  have B:(b:ℚ)/(a:ℚ)-(c:ℚ)=((b-(c:ℤ)*a:ℤ):ℚ)/(a:ℚ):=by
   push_cast;field_simp[h.ne']
  have x:max (0:ℚ) (((b-(c:ℤ)*a:ℤ):ℚ)/(a:ℚ)+(wY:ℚ)) =
    ((max (0:ℤ) (b-(c:ℤ)*a+(wY:ℤ)*a):ℤ):ℚ)/(a:ℚ):=by
   have t:((b-(c:ℤ)*a:ℤ):ℚ)/(a:ℚ)+(wY:ℚ) =
     ((b-(c:ℤ)*a+(wY:ℤ)*a:ℤ):ℚ)/(a:ℚ):=by
    push_cast;field_simp[h.ne']
   rw[t,Int.cast_max,Int.cast_zero]
   by_cases p:(0:ℚ)<=((b-(c:ℤ)*a+(wY:ℤ)*a:ℤ):ℚ)
   ·have g:(0:ℚ)<=((b-(c:ℤ)*a+(wY:ℤ)*a:ℤ):ℚ)/(a:ℚ):=
     div_nonneg p h.le
    rw[max_eq_right p,max_eq_right g]
   ·have j:((b-(c:ℤ)*a+(wY:ℤ)*a:ℤ):ℚ)<=0:=le_of_not_ge p
    have g:((b-(c:ℤ)*a+(wY:ℤ)*a:ℤ):ℚ)/(a:ℚ)<=0:=
     div_nonpos_of_nonpos_of_nonneg j h.le
    rw[max_eq_left j,max_eq_left g,zero_div]
  have w:max (0:ℚ) (((b-(c:ℤ)*a:ℤ):ℚ)/(a:ℚ)) =
    ((max (0:ℤ) (b-(c:ℤ)*a):ℤ):ℚ)/(a:ℚ):=by
   rw[Int.cast_max,Int.cast_zero]
   by_cases p:(0:ℚ)<=((b-(c:ℤ)*a:ℤ):ℚ)
   ·have g:(0:ℚ)<=((b-(c:ℤ)*a:ℤ):ℚ)/(a:ℚ):=
     div_nonneg p h.le
    rw[max_eq_right p,max_eq_right g]
   ·have j:((b-(c:ℤ)*a:ℤ):ℚ)<=0:=le_of_not_ge p
    have g:((b-(c:ℤ)*a:ℤ):ℚ)/(a:ℚ)<=0:=
     div_nonpos_of_nonpos_of_nonneg j h.le
    rw[max_eq_left j,max_eq_left g,zero_div]
  rw[B,x,w]
  push_cast
  field_simp[y.ne',h.ne']
  ring
 ·simp
def bO8(m:ℕ)(a:ℤ):ℤ:=
 (N:ℤ)*(m:ℤ)*(m:ℤ)*(8*(wY:ℤ)*a*a)
def aSS(p q:ℕ):ℕ:=(p+q-1)/q
structure aax where
 useP64:Bool
 h0:ℕ
 q_aux:ℕ
 slack:ℕ
 P0:ℕ
 M0:ℕ
 Cd:ℕ
 Ch:ℕ
 c1Bkt:ℕ
 c0Bkt:ℕ
 deriving Repr
def eed(d m B f e a:ℕ)(w:aax):Bool:=
 let h:ℕ:=(4*f)/wY
 let k:ℕ:=max h (4*B)
 let c:ℕ:=(ubx.A-wY)+e
 let g:ℕ:=N-wY
 let b:ℕ:=ubx.A-wY
 let j:ℕ:=1+(2*wY-1)*(2*w.h0-1)+2*(w.h0-(2*wY+1))
 (d == 1) && (a == 1 || a == 2) &&
 (2*B*f<2^64) &&
 ((h+B)*(4*f)<2^64) &&
 (1<=w.h0) && (1<=w.q_aux) && (0<w.M0) &&
 (B<=2*m*(w.h0+1)) &&
 (ubx.A+4*e+1<=4*(w.h0+1)*wY) &&
 (4*B<=w.q_aux) &&
 (h*(8*N)<=w.q_aux*w.slack) &&
 (8*wY*w.slack*(w.h0+1)^2 +
  16*wY*(ubx.A-wY+10000)*(w.h0+1)+(wY+2)^2 <=
  64*wY*w.P0*(w.h0+1)^2) &&
 (w.M0+w.P0 == ubx.A-wY) &&
 ((79<=w.h0) && (w.P0<=1500) &&
  ((2*(ubx.A-wY)<=w.M0*(w.h0+1)) &&
   ((2*w.h0-1)*b+g*j+k*b<=w.Cd*b) &&
   (1+k<=w.Cd) &&
   (2*c*(if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ)*4+(N+k)*w.M0<=w.Cd*w.M0) &&
   (a*(g+(N-wY-1)*b)+a*(w.q_aux+h)*b<=w.Ch*b) &&
   (2*c*(if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ)*(2*a+2)+a*(w.q_aux+h)*w.M0<=w.Ch*w.M0))) &&
 ((2*w.h0-1)*b+g*j<=w.Cd*b) &&
 (208984<=w.Cd) &&
 (2*c*(if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ)*4+N*w.M0<=w.Cd*w.M0) &&
 (16*c*N+N*10000^2<=w.Cd*10000^2) &&
 (a*(w.q_aux+h)<=w.Ch) &&
 (a*(g+(N-wY-1)*b)<=w.Ch*b) &&
 (2*c*(if 839<=w.h0/\w.P0<=160 then 1687800 else if 565<=w.h0 then 1704700 else if 199<=w.h0 then 1704700 else 1788000:ℕ)*(2*a+2)<=w.Ch*w.M0) &&
 (2*c*(4*a+1)<=w.Ch*10000)
structure nuG where
 entries:List (Nat×Int)
 rhsNum:Int
 rhsDen:Int
 deriving Repr
def al3(d m s k:ℕ):ℚ:=
 ((rankKerD m s-rankKerD (m-k) (s-d):ℕ):ℚ)/((m:ℚ)*(m:ℚ))
end Og
end ProximityPrize.SubmissionBinaryLower
end
section
open ProximityPrize.SubmissionBinaryLower Og
namespace uhe
def ail(m B W D q H cap:ℕ)(c:aax):Bool:=
 if c.useP64 then
  let e:=max (4*W/1048575) (4*B)
  eed 1 m B W D q c &&
  decide ((c.Cd+e+B+1)*H+(c.Cd+e+B)*q*B+c.Ch*B<=cap)
 else
  let a:=1476421-1048575
  let b:=2097152-1048575
  let d:=1+(2*1048575-1)*(2*B-1)+2*(B-(2*1048575+1))
  decide (1<=B/\(((2*B-1)*a+b*d)*H+b*q*B+q*(2097152-1048575-1)*B*a<=cap*a))
end uhe
end
namespace ProximityPrize.SubmissionBinaryLower
namespace u3W
open ubl
open ubx (A)
open Og
inductive iDb where
 | det
 | p0Zero
 | p0 (m21Nz rGt p0M10D4 q2M21M10:Bool)
 | b1c1 (rGt r4g4:Bool)(bCase:Nat)
 deriving Repr,DecidableEq
structure iDc where
 rGt:Bool
 vCancel:Bool
 q1Case:Nat
 odeCase:Nat
 deriving Repr,DecidableEq
