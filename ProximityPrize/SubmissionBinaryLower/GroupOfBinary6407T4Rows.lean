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
namespace udo
open ubl ubi umb usf ubx
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
def uAP9 (wY s:ℕ)(b a:ℤ):ℤ:=
 (List.range (s+1)).foldl (fun acc k=>
  (List.range 2).foldl (fun acc2 r=>
   if k+r<=s then
    let uN:ℤ:=b-((k*(wY-1)+r*wY:ℕ):ℤ)*a;let u1N:ℤ:=max 0 (uN+(wY:ℤ)*a);let u0N:ℤ:=max 0 uN
    acc2+(u1N*u1N+4*a*u0N+8*(wY:ℤ)*a*a)
   else acc2) acc) 0
private lemma uA3O {α:Type*}(l:List α)(f:α->ℤ)(b:ℤ):
  l.foldl (fun acc x=> acc+f x) b=b+(l.map f).sum:=by
 induction l generalizing b with
 | nil=> simp
 | cons a t ih=>
   simp only[List.foldl_cons,List.map_cons,List.sum_cons,ih];ring
private lemma uA3Q (n:ℕ)(f:ℕ->ℤ):
  ((List.range n).map f).sum = ∑ i∈Finset.range n,f i:=by
 induction n with
 | zero=> simp
 | succ k ih=>
   rw[List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ];simp
lemma uBP4 (wY s:ℕ)(q:0<wY)(b a:ℤ)(l:0<a):
  (uAP9 wY s b a:ℚ)/((8*(wY:ℤ)*a*a:ℤ):ℚ) =
   uqX wY ((b:ℚ)/(a:ℚ)) s:=by
 have p:(0:ℚ)<(wY:ℚ):=by exact_mod_cast q
 have e:(0:ℚ)<(a:ℚ):=by exact_mod_cast l
 let f (k r:ℕ):ℤ:=
  if k+r<=s then
   let uN:ℤ:=b-((k*(wY-1)+r*wY:ℕ):ℤ)*a;let u1N:ℤ:=max 0 (uN+(wY:ℤ)*a);let u0N:ℤ:=max 0 uN
   u1N*u1N+4*a*u0N+8*(wY:ℤ)*a*a
  else 0
 have i:uAP9 wY s b a =
   ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,f k r:=by
  unfold uAP9
  have h: ∀ (acc:ℤ) (k:ℕ),
    (List.range 2).foldl (fun acc2 r=>
     if k+r<=s then
      let uN:ℤ:=b-((k*(wY-1)+r*wY:ℕ):ℤ)*a;let u1N:ℤ:=max 0 (uN+(wY:ℤ)*a);let u0N:ℤ:=max 0 uN
      acc2+(u1N*u1N+4*a*u0N+8*(wY:ℤ)*a*a)
     else acc2) acc =
    acc + ∑ r∈Finset.range 2,f k r:=by
   intro acc k
   have m: ∀ (acc2:ℤ) (r:ℕ),
     (if k+r<=s then
      let uN:ℤ:=b-((k*(wY-1)+r*wY:ℕ):ℤ)*a;let u1N:ℤ:=max 0 (uN+(wY:ℤ)*a);let u0N:ℤ:=max 0 uN
      acc2+(u1N*u1N+4*a*u0N+8*(wY:ℤ)*a*a)
     else acc2)=acc2+f k r:=fun acc2 r=> by dsimp[f];split_ifs<;>ring
   simp_rw[m]
   rw[uA3O,uA3Q]
  simp_rw[h]
  rw[uA3O,uA3Q,zero_add]
 rw[i,Int.cast_sum,Finset.sum_div];unfold uqX;apply Finset.sum_congr rfl;intro k _
 rw[Int.cast_sum,Finset.sum_div];apply Finset.sum_congr rfl;intro r _
 dsimp only[f];split_ifs with hkr
 .set c:ℕ:=k*(wY-1)+r*wY
  have t:(b:ℚ)/(a:ℚ)-(c:ℚ)=((b-(c:ℤ)*a:ℤ):ℚ)/(a:ℚ):=by
   push_cast;field_simp[e.ne']
  have o:max (0:ℚ) (((b-(c:ℤ)*a:ℤ):ℚ)/(a:ℚ)+(wY:ℚ)) =
    ((max (0:ℤ) (b-(c:ℤ)*a+(wY:ℤ)*a):ℤ):ℚ)/(a:ℚ):=by
   have j:((b-(c:ℤ)*a:ℤ):ℚ)/(a:ℚ)+(wY:ℚ) =
     ((b-(c:ℤ)*a+(wY:ℤ)*a:ℤ):ℚ)/(a:ℚ):=by
    push_cast;field_simp[e.ne']
   rw[j,Int.cast_max,Int.cast_zero]
   by_cases h0:(0:ℚ)<=((b-(c:ℤ)*a+(wY:ℤ)*a:ℤ):ℚ)
   .have d:(0:ℚ)<=((b-(c:ℤ)*a+(wY:ℤ)*a:ℤ):ℚ)/(a:ℚ):=
     div_nonneg h0 e.le
    rw[max_eq_right h0,max_eq_right d]
   .have g:((b-(c:ℤ)*a+(wY:ℤ)*a:ℤ):ℚ)<=0:=le_of_not_ge h0
    have d:((b-(c:ℤ)*a+(wY:ℤ)*a:ℤ):ℚ)/(a:ℚ)<=0:=
     div_nonpos_of_nonpos_of_nonneg g e.le
    rw[max_eq_left g,max_eq_left d,zero_div]
  have n:max (0:ℚ) (((b-(c:ℤ)*a:ℤ):ℚ)/(a:ℚ)) =
    ((max (0:ℤ) (b-(c:ℤ)*a):ℤ):ℚ)/(a:ℚ):=by
   rw[Int.cast_max,Int.cast_zero]
   by_cases h0:(0:ℚ)<=((b-(c:ℤ)*a:ℤ):ℚ)
   .have d:(0:ℚ)<=((b-(c:ℤ)*a:ℤ):ℚ)/(a:ℚ):=
     div_nonneg h0 e.le
    rw[max_eq_right h0,max_eq_right d]
   .have g:((b-(c:ℤ)*a:ℤ):ℚ)<=0:=le_of_not_ge h0
    have d:((b-(c:ℤ)*a:ℤ):ℚ)/(a:ℚ)<=0:=
     div_nonpos_of_nonpos_of_nonneg g e.le
    rw[max_eq_left g,max_eq_left d,zero_div]
  rw[t,o,n]
  push_cast
  field_simp[p.ne',e.ne'];ring
 .simp
def vquotDen (m:ℕ)(a:ℤ):ℤ:=
 (N:ℤ)*(m:ℤ)*(m:ℤ)*(8*(wY:ℤ)*a*a)
def ceilDivNat (p q:ℕ):ℕ:=(p+q-1)/q
structure CapWitness where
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
def uASY (d m B f h q₀:ℕ)(w:CapWitness):Bool:=
 let c:ℕ:=(4*f)/wY;let g:ℕ:=max c (4*B);let b:ℕ:=(ubx.A-wY)+h;let e:ℕ:=N-wY;let a:ℕ:=ubx.A-wY;let i:ℕ:=1+(2*wY-1)*(2*w.h0-1)+2*(w.h0-(2*wY+1))
 (d == 1) && (q₀ == 1 || q₀ == 2) &&
 (2*B*f<2^64) &&
 ((c+B)*(4*f)<2^64) &&
 (1<=w.h0) && (1<=w.q_aux) && (0<w.M0) &&
 (B<=2*m*(w.h0+1)) &&
 (ubx.A+4*h+1<=4*(w.h0+1)*wY) &&
 (4*B<=w.q_aux) &&
 (c*(8*N)<=w.q_aux*w.slack) &&
 (8*wY*w.slack*(w.h0+1)^2 +
  16*wY*(ubx.A-wY+10000)*(w.h0+1)+(wY+2)^2 <=
  64*wY*w.P0*(w.h0+1)^2) &&
 (w.M0+w.P0 == ubx.A-wY) &&
 ((79<=w.h0) && (w.P0<=1500) &&
  ((2*(ubx.A-wY)<=w.M0*(w.h0+1)) &&
   ((2*w.h0-1)*a+e*i+g*a<=w.Cd*a) &&
   (1+g<=w.Cd) &&
   (2*b*2003000*4+(N+g)*w.M0<=w.Cd*w.M0) &&
   (q₀*(e+(N-wY-1)*a)+q₀*(w.q_aux+c)*a<=w.Ch*a) &&
   (2*b*2003000*(2*q₀+2)+q₀*(w.q_aux+c)*w.M0<=w.Ch*w.M0))) &&
 ((2*w.h0-1)*a+e*i<=w.Cd*a) &&
 (208984<=w.Cd) &&
 (2*b*2003000*4+N*w.M0<=w.Cd*w.M0) &&
 (16*b*N+N*10000^2<=w.Cd*10000^2) &&
 (q₀*(w.q_aux+c)<=w.Ch) &&
 (q₀*(e+(N-wY-1)*a)<=w.Ch*a) &&
 (2*b*2003000*(2*q₀+2)<=w.Ch*w.M0) &&
 (2*b*(4*q₀+1)<=w.Ch*10000)
structure SparseRow where
 entries:List (Nat × Int)
 rhsNum:Int
 rhsDen:Int
 deriving Repr
def rankDiffQ (d m s k:ℕ):ℚ:=
 ((rankKerD m s-rankKerD (m-k) (s-d):ℕ):ℚ)/((m:ℚ)*(m:ℚ))
end udo
end ProximityPrize.SubmissionBinaryLower
end
section
open ProximityPrize.SubmissionBinaryLower udo
namespace uhe
def allowance (m B W D q H cap:ℕ)(c:CapWitness):Bool:=
 if c.useP64 then
  let b:=max (4*W/1048575) (4*B)
  uASY 1 m B W D q c &&
  decide ((c.Cd+b+B+1)*H+(c.Cd+b+B)*q*B+c.Ch*B<= cap)
 else
  let a:=1476660-1048575;let num:=2097152-1048575;let d:=1+(2*1048575-1)*(2*B-1)+2*(B-(2*1048575+1));decide (1<= B/\(((2*B-1)*a+num*d)*H+num*q*B+q*(2097152-1048575-1)*B*a<=cap*a))
end uhe
end
namespace ProximityPrize.SubmissionBinaryLower
namespace u3W
open ubl
open ubx (A)
open udo
inductive T4ABranch where
 | det
 | p0Zero
 | p0 (m21Nz rGt p0M10D4 q2M21M10:Bool)
 | b1c1 (rGt r4g4:Bool)(bCase:Nat)
 deriving Repr,DecidableEq
structure T4BBranch where
 rGt:Bool
 vCancel:Bool
 q1Case:Nat
 odeCase:Nat
 deriving Repr,DecidableEq
end u3W
end ProximityPrize.SubmissionBinaryLower
end
end UnitGroupOfBinary6407T4Rows
