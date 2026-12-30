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
def HCA (wY s:ℕ) (K3 K2:ℤ):ℤ:=
 (List.range (s+1)).foldl (fun acc k=>
  (List.range 2).foldl (fun K4 r=>
   if k+r<=s then
    let uN:ℤ:=K3-((k*(wY-1)+r*wY:ℕ):ℤ)*K2
    let u1N:ℤ:=max 0 (uN+(wY:ℤ)*K2)
    let K6:ℤ:=max 0 uN
    K4+(u1N*u1N+4*K2*K6+8*(wY:ℤ)*K2*K2)
   else K4) acc) 0
private lemma K7 {α:Type*} (l:List α) (f:α->ℤ) (init:ℤ):
  l.foldl (fun acc x=>acc+f x) init=init+(l.map f).sum:=by
 induction l generalizing init with
 | nil=>simp
 | cons a t ih=>
   simp only[List.foldl_cons,List.map_cons,List.sum_cons,ih]
   ring
private lemma K8 (n:ℕ) (f:ℕ->ℤ):
  ((List.range n).map f).sum=∑ i∈Finset.range n,f i:=by
 induction n with
 | zero=>simp
 | succ k ih=>
   rw[List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
   simp
lemma M6I (wY s:ℕ) (hwY:0<wY) (K3 K2:ℤ) (BSg:0<K2):
  (HCA wY s K3 K2:ℚ)/((8*(wY:ℤ)*K2*K2:ℤ):ℚ)=
   uqX wY ((K3:ℚ)/(K2:ℚ)) s:=by
 have hwQ:(0:ℚ)<(wY:ℚ):=by exact_mod_cast hwY
 have hdQ:(0:ℚ)<(K2:ℚ):=by exact_mod_cast BSg
 let term (k r:ℕ):ℤ:=
  if k+r<=s then
   let uN:ℤ:=K3-((k*(wY-1)+r*wY:ℕ):ℤ)*K2
   let u1N:ℤ:=max 0 (uN+(wY:ℤ)*K2)
   let K6:ℤ:=max 0 uN
   u1N*u1N+4*K2*K6+8*(wY:ℤ)*K2*K2
  else 0
 have K9:HCA wY s K3 K2=
   ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,term k r:=by
  unfold HCA
  have GYW:∀ (acc:ℤ) (k:ℕ),
    (List.range 2).foldl (fun K4 r=>
     if k+r<=s then
      let uN:ℤ:=K3-((k*(wY-1)+r*wY:ℕ):ℤ)*K2
      let u1N:ℤ:=max 0 (uN+(wY:ℤ)*K2)
      let K6:ℤ:=max 0 uN
      K4+(u1N*u1N+4*K2*K6+8*(wY:ℤ)*K2*K2)
     else K4) acc=
    acc+∑ r∈Finset.range 2,term k r:=by
   intro acc k
   have FRo:∀ (K4:ℤ) (r:ℕ),
     (if k+r<=s then
      let uN:ℤ:=K3-((k*(wY-1)+r*wY:ℕ):ℤ)*K2
      let u1N:ℤ:=max 0 (uN+(wY:ℤ)*K2)
      let K6:ℤ:=max 0 uN
      K4+(u1N*u1N+4*K2*K6+8*(wY:ℤ)*K2*K2)
     else K4)=K4+term k r:=fun K4 r=>by dsimp[term];split_ifs<;>ring
   simp_rw[FRo]
   rw[K7,K8]
  simp_rw[GYW]
  rw[K7,K8,zero_add]
 rw[K9,Int.cast_sum,Finset.sum_div]
 unfold uqX
 apply Finset.sum_congr rfl;intro k _
 rw[Int.cast_sum,Finset.sum_div]
 apply Finset.sum_congr rfl;intro r _
 dsimp only[term]
 split_ifs with hkr
 .set c:ℕ:=k*(wY-1)+r*wY
  have hu:(K3:ℚ)/(K2:ℚ)-(c:ℚ)=((K3-(c:ℤ)*K2:ℤ):ℚ)/(K2:ℚ):=by
   push_cast;field_simp[hdQ.ne']
  have hu1:max (0:ℚ) (((K3-(c:ℤ)*K2:ℤ):ℚ)/(K2:ℚ)+(wY:ℚ))=
    ((max (0:ℤ) (K3-(c:ℤ)*K2+(wY:ℤ)*K2):ℤ):ℚ)/(K2:ℚ):=by
   have AyQ:((K3-(c:ℤ)*K2:ℤ):ℚ)/(K2:ℚ)+(wY:ℚ)=
     ((K3-(c:ℤ)*K2+(wY:ℤ)*K2:ℤ):ℚ)/(K2:ℚ):=by
    push_cast;field_simp[hdQ.ne']
   rw[AyQ,Int.cast_max,Int.cast_zero]
   by_cases h0:(0:ℚ)<=((K3-(c:ℤ)*K2+(wY:ℤ)*K2:ℤ):ℚ)
   .have K5:(0:ℚ)<=((K3-(c:ℤ)*K2+(wY:ℤ)*K2:ℤ):ℚ)/(K2:ℚ):=
     div_nonneg h0 hdQ.le
    rw[max_eq_right h0,max_eq_right K5]
   .have h0':((K3-(c:ℤ)*K2+(wY:ℤ)*K2:ℤ):ℚ)<=0:=le_of_not_ge h0
    have K5:((K3-(c:ℤ)*K2+(wY:ℤ)*K2:ℤ):ℚ)/(K2:ℚ)<=0:=
     div_nonpos_of_nonpos_of_nonneg h0' hdQ.le
    rw[max_eq_left h0',max_eq_left K5,zero_div]
  have hu0:max (0:ℚ) (((K3-(c:ℤ)*K2:ℤ):ℚ)/(K2:ℚ))=
    ((max (0:ℤ) (K3-(c:ℤ)*K2):ℤ):ℚ)/(K2:ℚ):=by
   rw[Int.cast_max,Int.cast_zero]
   by_cases h0:(0:ℚ)<=((K3-(c:ℤ)*K2:ℤ):ℚ)
   .have K5:(0:ℚ)<=((K3-(c:ℤ)*K2:ℤ):ℚ)/(K2:ℚ):=
     div_nonneg h0 hdQ.le
    rw[max_eq_right h0,max_eq_right K5]
   .have h0':((K3-(c:ℤ)*K2:ℤ):ℚ)<=0:=le_of_not_ge h0
    have K5:((K3-(c:ℤ)*K2:ℤ):ℚ)/(K2:ℚ)<=0:=
     div_nonpos_of_nonpos_of_nonneg h0' hdQ.le
    rw[max_eq_left h0',max_eq_left K5,zero_div]
  rw[hu,hu1,hu0]
  push_cast
  field_simp[hwQ.ne',hdQ.ne']
  ring
 .simp
def EXO (m:ℕ) (AEx:ℤ):ℤ:=
 (N:ℤ)*(m:ℤ)*(m:ℤ)*(8*(wY:ℤ)*AEx*AEx)
def CRE (p q:ℕ):ℕ:=(p+q-1)/q
structure AQc where
 Inb:Bool
 h0:ℕ
 Arv:ℕ
 A2o:ℕ
 P0:ℕ
 M0:ℕ
 Cd:ℕ
 Ch:ℕ
 TGt:ℕ
 TGs:ℕ
 deriving Repr
def IAu (d m B W_Phi Dmr q₀:ℕ) (w:AQc):Bool:=
 let M_W:ℕ:=(4*W_Phi)/wY
 let mb:ℕ:=max M_W (4*B)
 let AOF:ℕ:=(ubx.A-wY)+Dmr
 let BeK:ℕ:=N-wY
 let Azu:ℕ:=ubx.A-wY
 let DgU:ℕ:=1+(2*wY-1)*(2*w.h0-1)+2*(w.h0-(2*wY+1))
 (d==1) && (q₀==1 || q₀==2) &&
 (2*B*W_Phi<2^64) &&
 ((M_W+B)*(4*W_Phi)<2^64) &&
 (1<=w.h0) && (1<=w.Arv) && (0<w.M0) &&
 (B<=2*m*(w.h0+1)) &&
 (ubx.A+4*Dmr+1<=4*(w.h0+1)*wY) &&
 (4*B<=w.Arv) &&
 (M_W*(8*N)<=w.Arv*w.A2o) &&
 (8*wY*w.A2o*(w.h0+1)^2+
  16*wY*(ubx.A-wY+10000)*(w.h0+1)+(wY+2)^2<=
  64*wY*w.P0*(w.h0+1)^2) &&
 (w.M0+w.P0==ubx.A-wY) &&
 ((79<=w.h0) && (w.P0<=1500) &&
  ((2*(ubx.A-wY)<=w.M0*(w.h0+1)) &&
   ((2*w.h0-1)*Azu+BeK*DgU+mb*Azu<=w.Cd*Azu) &&
   (1+mb<=w.Cd) &&
   (2*AOF*2003000*4+(N+mb)*w.M0<=w.Cd*w.M0) &&
   (q₀*(BeK+(N-wY-1)*Azu)+q₀*(w.Arv+M_W)*Azu<=w.Ch*Azu) &&
   (2*AOF*2003000*(2*q₀+2)+q₀*(w.Arv+M_W)*w.M0<=w.Ch*w.M0))) &&
 ((2*w.h0-1)*Azu+BeK*DgU<=w.Cd*Azu) &&
 (208984<=w.Cd) &&
 (2*AOF*2003000*4+N*w.M0<=w.Cd*w.M0) &&
 (16*AOF*N+N*10000^2<=w.Cd*10000^2) &&
 (q₀*(w.Arv+M_W)<=w.Ch) &&
 (q₀*(BeK+(N-wY-1)*Azu)<=w.Ch*Azu) &&
 (2*AOF*2003000*(2*q₀+2)<=w.Ch*w.M0) &&
 (2*AOF*(4*q₀+1)<=w.Ch*10000)
structure TF9 where
 entries:List (Nat × Int)
 TGn:Int
 TGm:Int
 deriving Repr
def A1f (d m s k:ℕ):ℚ:=
 ((Qc m s-Qc (m-k) (s-d):ℕ):ℚ)/((m:ℚ)*(m:ℚ))
end udo
end ProximityPrize.SubmissionBinaryLower
end
section
open ProximityPrize.SubmissionBinaryLower udo
namespace uhe
def A1e (m B W D q H Kw:ℕ) (c:AQc):Bool:=
 if c.Inb then
  let mb:=max (4*W/1048575) (4*B)
  IAu 1 m B W D q c &&
  decide ((c.Cd+mb+B+1)*H+(c.Cd+mb+B)*q*B+c.Ch*B<=Kw)
 else
  let den:=1476660-1048575
  let num:=2097152-1048575
  let WV:=1+(2*1048575-1)*(2*B-1)+2*(B-(2*1048575+1))
  decide (1<=B/\(((2*B-1)*den+num*WV)*H+num*q*B+q*(2097152-1048575-1)*B*den<=Kw*den))
end uhe
end
namespace ProximityPrize.SubmissionBinaryLower
namespace u3W
open ubl
open ubx (A)
open udo
inductive Ogb where
 | det
 | p0Zero
 | p0 (m21Nz rGt p0M10D4 q2M21M10:Bool)
 | b1c1 (rGt r4g4:Bool) (Kj:Nat)
 deriving Repr,DecidableEq
structure Ogc where
 rGt:Bool
 TGe:Bool
 TGl:Nat
 TGc:Nat
 deriving Repr,DecidableEq
end u3W
end ProximityPrize.SubmissionBinaryLower
end
end UnitGroupOfBinary6407T4Rows
