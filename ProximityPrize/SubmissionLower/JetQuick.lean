import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace Aster71.Jet
section
open Finset
section
set_option maxHeartbeats 900000
private theorem cut_sum(d l i:ℕ)(hl:i≤l):
  (∑j∈range i,(l+1-(1+j-d)))+(i-d+1).choose 2=(l+1)*i:=by
 induction i with
 | zero=>simp
 | succ i ih=>
  specialize ih (by omega)
  rw[sum_range_succ,Nat.mul_succ]
  by_cases hd:i<d
  · rw[show 1+i-d=0 by omega,show i+1-d=i-d by omega]
    omega
  rw[show i+1-d=i-d+1 by omega,Nat.choose_succ_succ (i-d+1) 1,
   Nat.choose_one_right,show Nat.succ 1=2 by rfl]
  omega

theorem col_sum(A L l i:ℕ)(hi:i≤A)(hi':2*i≤L)(hl:A≤l):
  (∑j∈Icc 1 i,(min (A-i) (L-2*i)+1)*(l+1-(j-((A-i)-(L-2*i))))) =
   (min (A-i) (L-2*i)+1)*((l+1)*i-(min i (L-A)+1).choose 2):=by
 rw[show Icc 1 i=Ico 1 (i+1) by ext;simp[Nat.lt_succ_iff],
  ←Finset.mul_sum,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel]
 congr 1
 have h:=cut_sum ((A-i)-(L-2*i)) l i (hi.trans hl)
 rw[show i-((A-i)-(L-2*i))=min i (L-A) by omega] at h
 omega

end
section
set_option maxHeartbeats 950000
section Differences
variable{M N:Type} [AddCommMonoid M][AddCommMonoid N]

def delta(f:M→ℤ)(v x:M):=f (x+v)-f x

def Poly:ℕ→(M→ℤ)→ Prop
| 0,f=> ∀v x,delta f v x=0
| n+1,f=> ∀v,Poly n (delta f v)

namespace Poly
variable{f g:M→ℤ}{m n:ℕ}

theorem const(z:ℤ):Poly 0 (fun _:M=>z):=by
 intro v x
 simp[delta]

theorem linear(f:M→ℤ)(h:∀v x,f (x+v)=f x+f v):Poly 1 f:=by
 intro v
 have:delta f v=fun _=>f v:=by ext x;simp[delta,h]
 rw[this]
 exact const _

theorem step(h:Poly n f):Poly (n+1) f:=by
 induction n generalizing f with
 | zero=>
  intro v
  rw[show delta f v=fun _=>0 by exact funext (h v)]
  exact const _
 | succ n ih=>
  intro v
  exact ih (h v)

theorem raise(h:Poly n f)(hn:n≤ m):Poly m f:=by
 induction hn with
 | refl=>exact h
 | step _ ih=>exact ih.step

theorem add(h:Poly n f)(k:Poly n g):Poly n (fun x=>f x+g x):=by
 induction n generalizing f g with
 | zero=>
  intro v x
  have h₀:delta f v x=0:=h v x
  have k₀:delta g v x=0:=k v x
  simp only[delta] at h₀ k₀ ⊢
  omega
 | succ n ih=>
  intro v
  rw[show delta (fun x=>f x+g x) v=fun x=>delta f v x+delta g v x by
   ext;unfold delta;ring]
  exact ih (h v) (k v)

theorem sub(h:Poly n f)(k:Poly n g):Poly n (fun x=>f x-g x):=by
 induction n generalizing f g with
 | zero=>
  intro v x
  have h₀:delta f v x=0:=h v x
  have k₀:delta g v x=0:=k v x
  simp only[delta] at h₀ k₀ ⊢
  omega
 | succ n ih=>
  intro v
  rw[show delta (fun x=>f x-g x) v=fun x=>delta f v x-delta g v x by
   ext;unfold delta;ring]
  exact ih (h v) (k v)


theorem along(h:Poly n f)(g:N→M)(a:N→M)
  (ha:∀v x,g (x+v)=g x+a v):Poly n (fun x=>f (g x)):=by
 induction n generalizing f with
 | zero=>
  intro v x
  simpa only[delta,ha] using (show delta f (a v) (g x)=0 from h (a v) (g x))
 | succ n ih=>
  intro v
  change Poly n (fun x=>f (g (x+v))-f (g x))
  simp only[ha]
  exact ih (h (a v))

theorem stripShift(h:Poly n f)(v:M):Poly n (fun x=>f (x+v)):=
 h.along (fun x=>x+v) id (by intro x y;simp[add_right_comm])

theorem times(h:Poly n f)(z:ℤ):Poly n (fun x=>z*f x):=by
 induction n generalizing f with
 | zero=>
  intro v x
  change z*f (x+v)-z*f x=0
  rw[←mul_sub,show f (x+v)-f x=0 from h v x,mul_zero]
 | succ n ih=>
  intro v
  change Poly n (fun x=>z*f (x+v)-z*f x)
  simp only[←mul_sub]
  exact ih (h v)

theorem mul(h:Poly n f)(k:Poly m g):Poly (n+m) (fun x=>f x*g x):=by
 induction n generalizing m f g with
 | zero=>
  have hf:f=fun _=>f 0:=by
   ext x
   exact sub_eq_zero.mp (by simpa only[delta,zero_add] using
    (show delta f x 0=0 from h x 0))
  rw[hf,zero_add]
  exact k.times _
 | succ n ih=>
  induction m generalizing f g with
  | zero=>
   have hg:g=fun _=>g 0:=by
    ext x
    exact sub_eq_zero.mp (by simpa only[delta,zero_add] using
     (show delta g x 0=0 from k x 0))
   rw[hg,add_zero]
   simp only[mul_comm _ (g 0)]
   exact h.times _
  | succ m ik=>
   rw[Nat.add_succ]
   intro v
   have hu:delta (fun x=>f x*g x) v =
     fun x=>delta f v x*g x+f (x+v)*delta g v x:=by
    ext;unfold delta;ring
   have h₁:=ih (h v) k
   rw[Nat.add_succ, ←Nat.succ_add] at h₁
   rw[hu]
   exact h₁.add (ik (h.stripShift v) (k v))

end Poly
end Differences
end
section
variable{m n d:ℕ}
set_option maxHeartbeats 1400000
def stripLine(f:ℕ×ℕ→ℤ)(x:ℕ×ℕ):= ∑i∈range x.2,f (x.1,i)

theorem Poly.lines{f:ℕ×ℕ→ℤ}(h:Poly d f):Poly (d+1) (stripLine f):=by
 induction d generalizing f with
 | zero=>
  have hf:f=fun _=>f 0:=by
   ext x
   exact sub_eq_zero.mp (by simpa only[delta,zero_add] using
    (show delta f x 0=0 from h x 0))
  rw[hf]
  apply Poly.linear
  intros v x
  simp[stripLine,add_mul]
 | succ d ih=>
  intro v
  have e:delta (stripLine f) v=fun x=>
    stripLine (delta f (v.1,0)) x + ∑k∈range v.2,f (x+(v.1,k)):=by
   ext x
   simp only[delta,stripLine,Prod.fst_add,Prod.snd_add,sum_range_add,sum_sub_distrib,
    Prod.mk_add_mk,add_zero]
   have aux:∀k,x+(v.1,k)=(x.1+v.1,x.2+k):=fun k=>rfl
   simp only[aux]
   ring
  rw[e]
  apply(ih (h (v.1,0))).add
  generalize v.2=n
  induction n with
  | zero=>simp only[sum_range_zero];exact(Poly.const _).raise (Nat.zero_le _)
  | succ n ik=>
   simp only[sum_range_succ]
   exact ik.add (h.stripShift _)

def chooseFast(n k:ℕ):ℤ:=(n.choose k:ℤ)

def diffSum:ℕ→(ℕ→ℤ)→ℕ→ℕ→ℤ
| 0,f,n,b=>chooseFast n b*f 0
| d+1,f,n,b=>chooseFast n b*f 0+diffSum d (delta f 1) n (b+1)

theorem diffSum_step(f:ℕ→ℤ)(d n b:ℕ):
  diffSum d f (n+1) (b+1)=diffSum d f n (b+1)+diffSum d f n b:=by
 induction d generalizing f b with
 | zero=>simp[diffSum,chooseFast,Nat.choose_succ_succ',add_mul,add_comm]
 | succ d ih=>
  simp only[diffSum,ih]
  rw[show chooseFast (n+1) (b+1)=chooseFast n b+chooseFast n (b+1)
   by simp[chooseFast,Nat.choose_succ_succ']]
  ring

theorem diffSum_zero(f:ℕ→ℤ)(d n:ℕ)(hn:n≠0):
  diffSum d f 0 n=0:=by
 induction d generalizing f n with
 | zero=>simp[diffSum,chooseFast,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hn)]
 | succ d ih=>simp[diffSum,chooseFast,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hn),ih _ _ (Nat.succ_ne_zero _)]

theorem diffSum_point{f:ℕ→ℤ}(h:Poly d f)(n:ℕ):diffSum d f n 0=f n:=by
 induction d generalizing f n with
 | zero=>
  have h₀:=show delta f n 0=0 from h n 0
  simp[diffSum,chooseFast]
  simp[delta] at h₀
  exact(sub_eq_zero.mp h₀).symm
 | succ d ih=>
  induction n with
  | zero=>simp[diffSum,chooseFast,diffSum_zero]
  | succ n ik=>
   rw[diffSum,diffSum_step _ _ _ 0,ih (h 1)]
   rw[diffSum] at ik
   simp only[chooseFast,Nat.choose_zero_right,Nat.cast_one,one_mul,delta] at ik ⊢
   omega

theorem diffSum_eq{f:ℕ→ℤ}(h:Poly d f)(n:ℕ):
  diffSum d f n 1= ∑i∈range n,f i:=by
 induction n with
 | zero=>simp[diffSum_zero]
 | succ n ih=>rw[sum_range_succ,diffSum_step _ _ _ 0,ih,diffSum_point h]

end
section
set_option maxHeartbeats 1850000
def cN(n k:ℕ):ℤ:=(↑(n.descFactorial k/k.factorial):ℤ)

theorem cN_eq(n k:ℕ):cN n k=chooseFast n k:=by
 simp[cN,chooseFast,Nat.choose_eq_descFactorial_div_factorial]

def fast4(f:ℕ→ℤ)(n:ℕ):ℤ:=
 let a:=cN n 1
 let b:=cN n 2
 let c:=cN n 3
 let d:=cN n 4
 let e:=cN n 5
 (a-b+c-d+e)*f 0+(b-2*c+3*d-4*e)*f 1+(c-3*d+6*e)*f 2 +
  (d-4*e)*f 3+e*f 4

def fast5(f:ℕ→ℤ)(n:ℕ):ℤ:=
 let a:=cN n 1
 let b:=cN n 2
 let c:=cN n 3
 let d:=cN n 4
 let e:=cN n 5
 let g:=cN n 6
 (a-b+c-d+e-g)*f 0+(b-2*c+3*d-4*e+5*g)*f 1+(c-3*d+6*e-10*g)*f 2 +
  (d-4*e+10*g)*f 3+(e-5*g)*f 4+g*f 5

theorem fast4_eq{f:ℕ→ℤ}(h:Poly 4 f)(n:ℕ):
  fast4 f n= ∑i∈range n,f i:=by
 rw[←diffSum_eq h]
 simp only[fast4,cN_eq,diffSum,delta]
 ring

theorem fast5_eq{f:ℕ→ℤ}(h:Poly 5 f)(n:ℕ):
  fast5 f n= ∑i∈range n,f i:=by
 rw[←diffSum_eq h]
 simp only[fast5,cN_eq,diffSum,delta]
 ring

def sumAlong(f:ℕ×ℕ→ℤ)(a b n:ℕ):=
 fast5 (fun i=>fast4 (fun k=>f (i,k)) (a+b*i)) n

theorem sumAlong_eq{f:ℕ×ℕ→ℤ}(h:Poly 4 f)(a b n:ℕ):
  sumAlong f a b n= ∑i∈range n, ∑j∈range (a+b*i),f (i,j):=by
 have hk:∀i,Poly 4 (fun j=>f (i,j)):=fun i=>
  h.along (fun j=>(i,j)) (fun t=>(0,t)) (by intro t j;simp)
 have hf:=h.lines.along (fun i=>(i,a+b*i)) (fun t=>(t,b*t))
  (by intro t i;simp[mul_add,add_assoc])
 simp only[sumAlong,fast4_eq (hk _)]
 exact fast5_eq hf n

end
section
set_option maxHeartbeats 1050000
def column(A L l i:ℕ):=
 (min (A-i) (L-2*i)+1)*((l+1)*i-(min i (L-A)+1).choose 2)

def sumColumn(A L l D:ℕ):= ∑i∈range (D+1),column A L l i

def stripPowers(a b c n:ℤ):=
 n*(n+1)*(6*a+2*b*(2*n+1)+3*c*n*(n+1))

def mono(a b c n:ℤ):=n*(a+b*n+c*n*n)

theorem stripPowers_eq(a b c:ℤ)(n:ℕ):
  stripPowers a b c n=12*(∑i∈range (n+1),mono a b c i):=by
 induction n with
 | zero=>simp[stripPowers,mono]
 | succ n ih=>
  rw[sum_range_succ,mul_add, ←ih]
  push_cast
  unfold stripPowers mono
  ring

def whole(A l n:ℤ):=
 stripPowers ((A+1)*(2*l+1)) (-(A+2*l+2)) 1 n

def patch(A l T n:ℤ):=
 stripPowers ((A+1-T)*(2*T+1)-2*(l+1)*T+T*(T+1)) (A-3*T-2*l-2) (-1) n

def baseCost(A l i:ℤ):=mono ((A+1)*(2*l+1)) (-(A+2*l+2)) 1 i
def moreCost(A l T i:ℤ):=
 mono ((A+1-T)*(2*T+1)-2*(l+1)*T+T*(T+1)) (A-3*T-2*l-2) (-1) i

theorem twice_choose(i:ℕ):2*((i+1).choose 2:ℤ)=i*(i+1:ℤ):=by
 have h:=Nat.add_one_mul_choose_eq i 1
 rw[Nat.choose_one_right] at h
 have h':((i:ℤ)+1)*i=((i+1).choose 2:ℤ)*2:=by exact_mod_cast h
 rw[mul_comm 2, ←h']
 ring

theorem column_eq(A L l i:ℕ)(ha:i≤A)(hs:2*i≤L)
  (hl:A≤l)(hL:A≤L):
  2*(column A L l i:ℤ)=baseCost A l i+moreCost A l (L-A:ℕ) (i-(L-A):ℕ):=by
 have c:(min i (L-A)+1).choose 2≤(l+1)*i:=by
  rw[Nat.choose_two_right,Nat.add_sub_cancel]
  have hb:=Nat.mul_le_mul (show min i (L-A)+1≤l+1 by omega) (show min i (L-A)≤ i by omega)
  omega
 unfold column
 rw[Nat.cast_mul,Nat.cast_sub c]
 by_cases h:i≤L-A
 · rw[min_eq_left h,min_eq_left (show A-i≤L-2*i by omega),Nat.sub_eq_zero_of_le h]
   have h₀:=twice_choose i
   simp only[baseCost,moreCost,mono]
   push_cast [Nat.cast_sub ha]
   linear_combination -(A+1-i:ℤ)*h₀
 · rw[min_eq_right (show L-A≤ i by omega),min_eq_right (show L-2*i≤A-i by omega)]
   have h₀:=twice_choose (L-A)
   rw[Nat.cast_sub hL] at h₀
   simp only[baseCost,moreCost,mono]
   push_cast [Nat.cast_sub hs,Nat.cast_sub hL,Nat.cast_sub (show L-A≤ i by omega)]
   linear_combination -(L+1-2*i:ℤ)*h₀

theorem sum_shift(f:ℕ→ℤ)(hf:f 0=0)(D T:ℕ):
  ∑i∈range (D+1),f (i-T)= ∑i∈range (D-T+1),f i:=by
 induction D with
 | zero=>simp
 | succ D ih=>
  rw[sum_range_succ,ih]
  rcases lt_or_ge D T with h|h
  · simp only[show D+1-T=0 by omega,show D-T=0 by omega,hf,add_zero]
  rw[show D+1-T=D-T+1 by omega,sum_range_succ _ (D-T+1)]

theorem strip_eq(A L l D:ℕ)(ha:D≤A)(hs:2*D≤L)
  (hl:A≤l)(hL:A≤L):
  24*(sumColumn A L l D:ℤ) =
   whole A l D+patch A l (L-A:ℕ) (D-(L-A):ℕ):=by
 have h:2*(sumColumn A L l D:ℤ)=(∑i∈range (D+1),baseCost A l i) +
   ∑i∈range (D+1),moreCost A l (L-A:ℕ) (i-(L-A):ℕ):=by
  rw[sumColumn,Nat.cast_sum,Finset.mul_sum, ←sum_add_distrib]
  refine sum_congr rfl fun i hi=> ?_
  rw[mem_range] at hi
  exact column_eq _ _ _ _ (by omega) (by omega) hl hL
 rw[sum_shift (fun i=>moreCost A l (L-A:ℕ) i) (by simp[moreCost,mono])] at h
 unfold whole patch
 rw[stripPowers_eq,stripPowers_eq]
 unfold baseCost moreCost at h
 linear_combination 12*h

end
section
set_option maxHeartbeats 1650000
section
section Costs

variable{M:Type} [AddCommMonoid M]{A T N:M→ℤ}

theorem Poly.neg{m:ℕ}(h:Poly m A):Poly m (fun x=> - A x):=by
 simpa only[neg_one_mul] using h.times (-1)

theorem Poly.stripPowers{a b:M→ℤ}(ha:Poly 2 a)(hb:Poly 1 b)
  (c:ℤ)(hn:Poly 1 N):Poly 4 (fun x=>stripPowers (a x) (b x) c (N x)):=by
 have h₁:=hn.add ((Poly.const 1).step)
 have h₂:=(hn.times 2).add ((Poly.const 1).step)
 exact(hn.mul h₁).mul (((ha.times 6).add ((hb.times 2).mul h₂)).add
   ((hn.times (3*c)).mul h₁))

theorem Poly.whole(ha:Poly 1 A)(l:ℤ)(hn:Poly 1 N):
  Poly 4 (fun x=>whole (A x) l (N x)):=
 Poly.stripPowers (((ha.add (Poly.const 1).step).mul (Poly.const (2*l+1)).step))
  (((ha.add (Poly.const (2*l)).step).add (Poly.const 2).step).neg) 1 hn

theorem Poly.patch(ha:Poly 1 A)(l:ℤ)(ht:Poly 1 T)(hn:Poly 1 N):
  Poly 4 (fun x=>patch (A x) l (T x) (N x)):=by
 have h₁:=(ha.add (Poly.const 1).step).sub ht
 have h₂:=(ht.times 2).add (Poly.const 1).step
 have h₃:=(h₁.mul h₂).sub (ht.times (2*(l+1))).step
 have h₄:=h₃.add (ht.mul (ht.add (Poly.const 1).step))
 exact Poly.stripPowers h₄ (((ha.sub (ht.times 3)).sub (Poly.const (2*l)).step).sub
   (Poly.const 2).step) (-1) hn

end Costs

theorem sum_prefix(g:ℕ→ℤ){b n:ℕ}(h:b≤n):
  ∑i∈range b,g i= ∑i∈range n,if i<b then g i else 0:=by
 rw[←sum_filter]
 have hh:(range n).filter (fun i=>i<b)=range b:=by
  ext x
  simp only[mem_filter,mem_range]
  omega
 rw[hh]

def fanLo(A B C n:ℕ):=min n (min ((A+2-B)/2) (C+1-B))
def fanHi(A B C n:ℕ):=min n (max ((A+2-B)/2) (A+1-C))

def fan(f:ℕ×ℕ→ℤ)(A B C n:ℕ):=
 let i:=fanLo A B C n
 let j:=fanHi A B C n
 sumAlong f B 4 i+(sumAlong f C 3 j-sumAlong f C 3 i) +
  (sumAlong f A 2 n-sumAlong f A 2 j)

theorem fan_eq{f:ℕ×ℕ→ℤ}(h:Poly 4 f)(A B C n:ℕ):
  fan f A B C n= ∑i∈range n,
   ∑k∈range (min (min (A+2*i) (B+4*i)) (C+3*i)),f (i,k):=by
 let u:=fanLo A B C n
 let v:=fanHi A B C n
 have hu:u≤n:=min_le_left _ _
 have hv:v≤n:=min_le_left _ _
 unfold fan
 simp only[sumAlong_eq h]
 rw[sum_prefix _ hu,sum_prefix _ hv,sum_prefix _ hu,sum_prefix _ hv,
  ←sum_sub_distrib, ←sum_sub_distrib, ←sum_add_distrib, ←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 by_cases h₁:i<u
 · have h₂:i<v:=by unfold u v fanLo fanHi at *;omega
   have hm:min (min (A+2*i) (B+4*i)) (C+3*i)=B+4*i:=by
    unfold u fanLo at h₁;omega
   simp[if_pos h₁,if_pos h₂,hm]
 by_cases h₂:i<v
 · have hm:min (min (A+2*i) (B+4*i)) (C+3*i)=C+3*i:=by
    unfold u fanLo at h₁;unfold v fanHi at h₂;omega
   simp[if_neg h₁,if_pos h₂,hm]
 have hm:min (min (A+2*i) (B+4*i)) (C+3*i)=A+2*i:=by
  unfold v fanHi at h₂;omega
 simp[if_neg h₁,if_neg h₂,hm]

end
section
def rowCap(w z p R:ℕ):=min (min z p) (min (R/2) (w/3))
def colCap(w p R r:ℕ):=min (min (p-r) (R-2*r)) ((w-3*r)/2)
def first(a w z p R L l:ℕ):=
 ∑r∈range (rowCap w z p R+1), ∑k∈range (colCap w p R r+1),
  sumColumn (a-r-k) (L-2*(r+k)) l (w-2*k-3*r)

def outer(a w l d:ℕ)(x:ℕ×ℕ):=
 let r:=(d:ℤ)-2*x.1
 whole (a-r-x.2) l (w-2*(x.2:ℤ)-3*r)

def inner(a y L l d:ℕ)(x:ℕ×ℕ):=
 let r:=(d:ℤ)-x.1
 patch (a-r-x.2) l (L-(a:ℤ)-r-x.2) (y-(x.2:ℤ)-2*r)

theorem firstLinear:Poly 1 (fun x:ℕ×ℕ=>(x.1:ℤ)):=by
 apply Poly.linear
 intros
 simp

theorem secondLinear:Poly 1 (fun x:ℕ×ℕ=>(x.2:ℤ)):=by
 apply Poly.linear
 intros
 simp

theorem outer_poly(a w l d:ℕ):Poly 4 (outer a w l d):=by
 have hr:=((Poly.const (d:ℤ)).step).sub (firstLinear.times 2)
 exact Poly.whole ((((Poly.const (a:ℤ)).step).sub hr).sub secondLinear) l
  ((((Poly.const (w:ℤ)).step).sub (secondLinear.times 2)).sub (hr.times 3))

theorem inner_poly(a y L l d:ℕ):Poly 4 (inner a y L l d):=by
 have hr:=((Poly.const (d:ℤ)).step).sub firstLinear
 exact Poly.patch ((((Poly.const (a:ℤ)).step).sub hr).sub secondLinear) l
  ((((Poly.const ((L:ℤ)-a)).step).sub hr).sub secondLinear)
  ((((Poly.const (y:ℤ)).step).sub secondLinear).sub (hr.times 2))

def bulk(a w p R l r:ℕ):=
 ∑k∈range (colCap w p R r+1),whole ((a:ℤ)-r-k) l ((w:ℤ)-2*k-3*r)

def stripBlock(a w p R l e n:ℕ):=
 let d:=e+2*(n-1)
 fan (outer a w l d) (p-d+1) (R-2*d+1) ((w-3*d)/2+1) n

theorem block_eq(a w p R l e n:ℕ)(hmax:n≠0 →
  e+2*(n-1)≤p∧2*(e+2*(n-1))≤R∧3*(e+2*(n-1))≤w):
  stripBlock a w p R l e n= ∑i∈range n,bulk a w p R l (e+2*i):=by
 let d:=e+2*(n-1)
 unfold stripBlock
 rw[fan_eq (outer_poly _ _ _ _), ←sum_range_reflect (fun i=>bulk a w p R l (e+2*i)) n]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 obtain⟨hp,hR,hw⟩:=hmax (by omega)
 have he:e+2*(n-1-i)=d-2*i:=by dsimp[d];omega
 have hs:min (min (p-d+1+2*i) (R-2*d+1+4*i)) ((w-3*d)/2+1+3*i) =
   colCap w p R (d-2*i)+1:=by
  unfold colCap
  dsimp[d]
  omega
 rw[he,hs]
 refine sum_congr rfl fun k hk=> ?_
 have hx:2*i≤d:=by dsimp[d];omega
 simp only[outer,Nat.cast_sub hx,Nat.cast_mul,Nat.cast_ofNat]
 rfl


private theorem halves(f:ℕ→ℤ)(n:ℕ):
  ∑i∈range n,f i =
   (∑i∈range ((n+1)/2),f (0+2*i)) + ∑i∈range (n/2),f (1+2*i):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,ih]
  by_cases he:n%2=0
  · rw[show(n+1+1)/2=(n+1)/2+1 by omega,show n/2=(n+1)/2 by omega,
     sum_range_succ,show 0+2*((n+1)/2)=n by omega,add_right_comm]
  rw[show(n+1+1)/2=(n+1)/2 by omega,show(n+1)/2=n/2+1 by omega,
   sum_range_succ (f:=fun i=>f (1+2*i)),show 1+2*(n/2)=n by omega,add_assoc]

def upperSum(a w z p R l:ℕ):=
 let m:=rowCap w z p R
 stripBlock a w p R l 0 ((m+2)/2)+stripBlock a w p R l 1 ((m+1)/2)

theorem upperSum_eq(a w z p R l:ℕ):
  upperSum a w z p R l= ∑r∈range (rowCap w z p R+1),bulk a w p R l r:=by
 rw[halves]
 unfold upperSum
 dsimp only
 rw[block_eq,block_eq]<;>intro h<;>unfold rowCap at *<;>omega

def edgeCost(a y L l r k:ℕ):=
 patch ((a:ℤ)-r-k) l (L-(a:ℤ)-r-k) (y-k-2*r:ℕ)

def rim(a y L l:ℕ):=
 let n:=y/2
 sumAlong (inner a y L l n) (y-2*n+1) 2 (n+1)

theorem rim_eq(a y L l:ℕ):
  rim a y L l =
   ∑r∈range (y/2+1), ∑k∈range (y-2*r+1),edgeCost a y L l r k:=by
 unfold rim
 rw[sumAlong_eq (inner_poly _ _ _ _ _), ←sum_range_reflect (fun r=>
  ∑k∈range (y-2*r+1),edgeCost a y L l r k) (y/2+1)]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[show y-2*(y/2)+1+2*i=y-2*(y/2+1-1-i)+1 by omega]
 refine sum_congr rfl fun k hk=> ?_
 rw[mem_range] at hk
 have hi':i≤y/2:=by omega
 have hk':k≤y:=by omega
 have hx:2*(y/2-i)≤y-k:=by omega
 simp only[inner,edgeCost,Nat.add_sub_cancel,Nat.cast_sub hx,Nat.cast_sub hk',
  Nat.cast_sub hi',Nat.cast_mul,Nat.cast_ofNat]

end
section
theorem shrink(f:ℕ→ℤ){m n:ℕ}(h:m≤n)
  (hz:∀i,m≤ i→f i=0):
  ∑i∈range n,f i= ∑i∈range m,f i:=by
 rw[sum_prefix _ h]
 refine sum_congr rfl fun i _=> ?_
 split
 · rfl
 exact hz i (by omega)

structure WindowFits(a w z p R L l:ℕ):Prop where
 tall:2*w≤a
 labels:a≤l
 narrow:2*(a+w-L)≤w
 third:a+w-L≤2*z
 pair:a+w-L≤p
 fourth:a+w-L≤R

variable{a w z p R L l:ℕ}

theorem rim_all(h:WindowFits a w z p R L l):
  (∑r∈range (rowCap w z p R+1), ∑k∈range (colCap w p R r+1),
   edgeCost a (a+w-L) L l r k)=rim a (a+w-L) L l:=by
 rw[rim_eq]
 let y:=a+w-L
 obtain⟨_,_,hw,hz,hp,hR⟩:=h
 have hr:y/2+1≤rowCap w z p R+1:=by unfold rowCap;dsimp[y];omega
 have he:∀r k,a+w-L≤k+2*r→edgeCost a (a+w-L) L l r k=0:=by
  intro r k hk
  simp only[edgeCost,show a+w-L-k-2*r=0 by omega,patch,stripPowers,Nat.cast_zero,
   zero_mul]
 rw[shrink _ hr]
 · refine sum_congr rfl fun r hi=> ?_
   rw[mem_range] at hi
   have hb:a+w-L-2*r+1≤colCap w p R r+1:=by
    unfold colCap;omega
   rw[shrink _ hb]
   exact fun k hk=>he r k (by omega)
 intro r hr'
 exact sum_eq_zero fun k _=>he r k (by dsimp[y] at hr';omega)

def fastFirst(a w z p R L l:ℕ):=
 (upperSum a w z p R l+rim a (a+w-L) L l).toNat/24

theorem first_total(h:WindowFits a w z p R L l):
  24*(first a w z p R L l:ℤ) =
   upperSum a w z p R l+rim a (a+w-L) L l:=by
 rw[upperSum_eq, ←rim_all h,first,Nat.cast_sum,mul_sum, ←sum_add_distrib]
 refine sum_congr rfl fun r hr=> ?_
 rw[bulk,Nat.cast_sum,mul_sum, ←sum_add_distrib]
 refine sum_congr rfl fun k hk=> ?_
 rw[mem_range,rowCap] at hr
 rw[mem_range,colCap] at hk
 have ha:=h.tall
 have hl:=h.labels
 have hw:=h.narrow
 have h₁:w-2*k-3*r≤a-r-k:=by omega
 have h₂:2*(w-2*k-3*r)≤L-2*(r+k):=by omega
 have h₃:a-r-k≤l:=by omega
 have h₄:a-r-k≤L-2*(r+k):=by omega
 rw[strip_eq _ _ _ _ h₁ h₂ h₃ h₄,
  show w-2*k-3*r-(L-2*(r+k)-(a-r-k))=a+w-L-k-2*r by omega]
 have he:((L-2*(r+k)-(a-r-k):ℕ):ℤ)=L-(a:ℤ)-r-k:=by omega
 have he':((w-2*k-3*r:ℕ):ℤ)=w-(2:ℤ)*k-3*r:=by omega
 have he'':((a-r-k:ℕ):ℤ)=a-(r:ℤ)-k:=by omega
 rw[he,he',he'']
 rfl

theorem first_eq(h:WindowFits a w z p R L l):
  first a w z p R L l=fastFirst a w z p R L l:=by
 rw[fastFirst, ←first_total h]
 omega

end
end
end
section
set_option maxHeartbeats 2000000
def offset (z u e C₀ C₁:ℕ):=z*u*(C₁-e*(C₀-C₁))

theorem offset_ge{C₀ C₁ κ u h:ℕ}(hC:C₁≤C₀)
  (hκ:κ≤u*h)(z e:ℕ):
  z*κ*C₁+z*e*κ*C₁≤z*e*κ*C₀+h*offset z u e C₀ C₁:=by
 have ht:C₁+e*C₁≤e*C₀+(C₁-e*(C₀-C₁)):=by
  rw[Nat.mul_sub]
  have:=Nat.mul_le_mul_left e hC
  omega
 have h₁:=Nat.mul_le_mul_left (z*κ) ht
 have h₂:=Nat.mul_le_mul_left (z*(C₁-e*(C₀-C₁))) hκ
 unfold offset
 generalize C₁-e*(C₀-C₁)= O at *
 ring_nf at h₁ h₂ ⊢
 omega

theorem paid(z B n L h δ c u e κ x y t s v r C₀ C₁ T₀ T₁ P₀ P₁ E₀ E₁ F₀ F₁:ℕ)
  (hC:C₁≤C₀)(hκ:κ≤u*h)
  (h₁:(n+e*κ+h*B)*C₀≤x+(131071+h)*T₀)
  (h₂:(n+e*κ+h*B)*C₁=y+(131071+h)*T₁+L*C₁)
  (h₃:t+h*(z*T₀)+h*F₀+h*(z*(B*C₁+P₁)+E₁) ≤
   s+h*(z*T₁)+h*F₁+z*κ*C₁+h*(z*(B*C₀+P₀)+E₀))
  (h₅:x≤262144*δ+v)(h₆:z*v+s≤t+r)
  (h₇:z*(n*C₁+131071*T₀+h*P₀+262144*δ+c)+h*E₀+h*F₁+h*offset z u e C₀ C₁ <
   z*(n*C₀+L*C₁+131071*T₁+h*P₁)+h*E₁+h*F₀):
  z*c+z*y<r:=by
 have hu:=Nat.mul_le_mul_left z (h₁.trans (Nat.add_le_add_right h₅ _))
 have hv:=congrArg (z * ·) h₂
 have hw:=offset_ge hC hκ z e
 clear h₁ h₂ h₅
 generalize offset z u e C₀ C₁=G at *
 ring_nf at hu hv hw h₃ h₆ h₇ ⊢
 omega

end
section
set_option maxHeartbeats 1800000
structure Measures where
 size:ℕ
 degree:ℕ
 depth:ℕ
 poles:ℕ
 gain:ℕ

structure Budget where
 full:Measures
 rest:Measures
 width:ℕ
 index:ℕ
 stride:ℕ
 voters:ℕ
 level:ℕ
 cost:ℕ
 roof:ℕ
 decay:ℕ
 base:ℕ

namespace Budget

variable(b:Budget)

def levelAt(L h:ℕ):=
 b.level*b.voters-b.stride*(L+b.voters-(131071+h))

def charge(h:ℕ):=b.base+(b.roof-h)*b.decay

def loss:=offset b.width b.index b.stride b.full.size b.rest.size

def OK(L h:ℕ):Prop:=
 let n:=b.levelAt L h
 b.width*(n*b.rest.size+131071*b.full.degree+h*b.full.depth+262144*b.charge h+b.cost)
   + h*b.full.poles+h*b.rest.gain+h*b.loss <
  b.width*(n*b.full.size+L*b.rest.size+131071*b.rest.degree+h*b.rest.depth)
   + h*b.rest.poles+h*b.full.gain

instance (L h:ℕ):Decidable (b.OK L h):=by unfold OK;infer_instance

def dx:ℤ:=
 (b.width:ℤ)*(b.rest.size-b.stride*((b.full.size:ℤ)-b.rest.size))
def dy:ℤ:=
 (b.width:ℤ)*(b.stride*((b.full.size:ℤ)-b.rest.size)
  + b.rest.depth-b.full.depth+262144*(b.decay:ℤ))
  + b.rest.poles-b.full.poles+b.full.gain-b.rest.gain-b.loss
def val₀:ℤ:=
 (b.width:ℤ)*((b.level*(b.voters:ℤ)-b.stride*((b.voters:ℤ)-131071))*
  ((b.full.size:ℤ)-b.rest.size)+131071*((b.rest.degree:ℤ)-b.full.degree)
  - 262144*(b.base+b.roof*(b.decay:ℤ))-b.cost)

def net(L h:ℕ):=b.dx*L+b.dy*h+b.val₀

theorem test_ok{L h:ℕ}(hl:h≤b.roof)
  (hv:131071+b.roof≤b.voters)
  (he:b.stride*(L+b.voters-131071)≤b.level*b.voters):
  b.OK L h↔0<b.net L h:=by
 have hn:b.stride*(L+b.voters-(131071+h))≤b.level*b.voters:=
  (Nat.mul_le_mul_left _ (by omega:L+b.voters-(131071+h)≤L+b.voters-131071)).trans he
 have hu:131071+h≤L+b.voters:=by omega
 unfold OK levelAt charge
 dsimp only
 rw[←Int.ofNat_lt, ←sub_pos]
 push_cast [Nat.cast_sub hn,Nat.cast_sub hl,Nat.cast_sub hu]
 unfold net dx dy val₀
 congr 1
 ring

private theorem between{a c:ℤ}{x i j:ℕ}(hi:i≤x)(hj:x≤j)
  (hl:0<a*i+c)(hr:0<a*j+c):0<a*x+c:=by
 rcases le_total 0 a with ha | ha
 · exact hl.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) ha) _)
 exact hr.trans_le (add_le_add_left (mul_le_mul_of_nonpos_left (by exact_mod_cast hj) ha) _)


theorem trapezoid{N h L i j t:ℕ}(hn:N≤h)(hh:h≤b.roof)
  (hi:i≤(131071+N)*t∨(131071+b.roof)*t≤ i)
  (hj:max i ((131071+b.roof)*t)≤j)
  (hL:max i ((131071+h)*t)≤L)(hR:L≤j)
  (hv:131071+b.roof≤b.voters)
  (he:b.stride*(j+b.voters-131071)≤b.level*b.voters)
  (h₀:b.OK (max i ((131071+N)*t)) N)
  (h₁:b.OK (max i ((131071+b.roof)*t)) b.roof)
  (h₂:b.OK j N)(h₃:b.OK j b.roof):b.OK L h:=by
 have hs (x:ℕ) (hx:x≤j):b.stride*(x+b.voters-131071)≤b.level*b.voters:=
  (Nat.mul_le_mul_left _ (by omega:x+b.voters-131071≤j+b.voters-131071)).trans he
 have hm (x y:ℕ) (hxy:x≤y):(131071+x)*t≤(131071+y)*t:=
  Nat.mul_le_mul_right t (by omega)
 have hN:=hn.trans hh
 have hN':=max_le_max_left i (hm _ _ hN)
 rw[test_ok b hN hv (hs _ (hN'.trans hj))] at h₀
 rw[test_ok b le_rfl hv (hs _ hj)] at h₁
 rw[test_ok b hN hv he] at h₂
 rw[test_ok b le_rfl hv he] at h₃
 rw[test_ok b hh hv (hs _ hR)]
 have right (x:ℕ) (hu:0<b.net x N) (ht:0<b.net x b.roof):
   0<b.net x h:=by
  have e (q:ℕ):b.net x q=b.dy*q+(b.dx*x+b.val₀):=by unfold net;ring
  rw[e] at hu ht ⊢
  exact between hn hh hu ht
 have lower:0<b.net (max i ((131071+h)*t)) h:=by
  rcases hi with hi|hi
  · rw[max_eq_right hi] at h₀
    rw[max_eq_right (hi.trans (hm _ _ hN))] at h₁
    rw[max_eq_right (hi.trans (hm _ _ hn))]
    have key (x:ℕ):b.net ((131071+x)*t) x =
      (b.dx*t+b.dy)*x+(b.dx*131071*t+b.val₀):=by
     unfold net
     push_cast
     ring
    rw[key] at h₀ h₁ ⊢
    exact between hn hh h₀ h₁
  rw[max_eq_left ((hm _ _ hN).trans hi)] at h₀
  rw[max_eq_left hi] at h₁
  rw[max_eq_left ((hm _ _ hh).trans hi)]
  exact right _ h₀ h₁
 have upper:=right _ h₂ h₃
 simp only[net,add_assoc] at lower upper ⊢
 exact between hL hR lower upper

end Budget
end
end Aster71.Jet
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

namespace Aster71.Jet.Quick
open Finset
def width(x t l:ℤ):=
 x*(x+2)*(((2*x+1-5*l-5*t)*x+(20*l-10)*t+10*l-12)*x
  +(50*l+10)*t+60*l+4)

theorem width_step(a x l:ℤ):
  width x (2*a-x) l-width (x-2) (2*a-x) l=20*whole a l x:=by
 unfold width whole stripPowers
 ring

theorem width_total(a x l:ℤ)(m:ℕ):
  20*(∑k∈range m,whole (a-k) l (x-2*k)) =
   width x (2*a-x) l-width (x-2*m) (2*a-x) l:=by
 induction m with
 | zero=>simp
 | succ m ih=>
  rw[sum_range_succ,mul_add,ih,←width_step]
  push_cast
  rw[show 2*(a-m)-(x-2*m)=2*a-x by ring,
   show x-2*((m:ℤ)+1)=x-2*m-2 by ring]
  ring

def pSix(x t l:ℤ):=
 x*(x-6)*(((((5*x-66-12*l-18*t)*x+90*l*t+243*l+72*t-86)*x
  +598*l+372*t+1364)*x -720*l*t-1272*l-288*t+2064))

def pTwo(x t l:ℤ):=
 9*x*(x-2)*(x+2)*(((x-12-6*t)*x+30*l*t+75*l-16)*x+60*l*t+180*l+36*t+72)

def pZero(x t l:ℤ):=
 -27*t*x*(x+2)*(2*(((2*x+1-5*l)*x+10*l-12)*x+60*l+4)
  +(t+2)*((-5*x+20*l-10)*x+50*l+10))

def pBack(x t l:ℤ):=
 -27*x*(x+2)*(x+4)*(((x+2-4*l-2*t)*x+10*l*t-l-8*t-10)*x+40*l*t+58*l+4*t+4)

def primitive(b:ℕ)(x t l:ℤ):=
 if b=0 then pSix x t l
 else if b=2 then pTwo x t l
 else if b=3 then pZero x t l
 else pBack x t l

theorem advance(b:ℕ)(hb:b=0∨b=2∨b=3∨b=4)(x t l:ℤ):
  primitive b (x+(6-2*(b:ℤ))) (t-2) l-primitive b x t l =
   108*width x t l:=by
 rcases hb with rfl|rfl|rfl|rfl <;>
  norm_num[primitive,pSix,pTwo,pZero,pBack,width]<;>ring

def atIndex(b:ℕ)(x t l:ℤ)(i:ℕ):=
 primitive b (x+(6-2*(b:ℤ))*i) (t-2*i) l

def gap(b:ℕ)(x t l:ℤ)(i j:ℕ):=
 if i=j then 0 else atIndex b x t l j-atIndex b x t l i

theorem gap_eq(b:ℕ)(x t l:ℤ)(i j:ℕ):
  gap b x t l i j=atIndex b x t l j-atIndex b x t l i:=by
 unfold gap
 split<;>simp_all

theorem gap_add(b:ℕ)(hb:b=0∨b=2∨b=3∨b=4)(x t l:ℤ)(n:ℕ):
  gap b x t l 0 (n+1) =
   gap b x t l 0 n+108*width (x+(6-2*(b:ℤ))*n) (t-2*n) l:=by
 rw[gap_eq,gap_eq, ←advance b hb]
 unfold atIndex
 push_cast
 rw[show x+(6-2*(b:ℤ))*(n+1)=x+(6-2*(b:ℤ))*n+(6-2*b) by ring,
  show t-2*((n:ℤ)+1)=t-2*n-2 by ring]
 ring


theorem summed(A x t l:ℤ)(a b n:ℕ)(hb:b=2∨b=3∨b=4)
  (h:t+x=2*A):
  2160*(∑i∈range n, ∑k∈range (a+b*i),whole (A+2*i-k) l (x+6*i-2*k)) =
    gap 0 x t l 0 n-gap b (x-2*a) t l 0 n:=by
 induction n with
 | zero=>simp[gap]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih,gap_add 0 (.inl rfl),gap_add b (.inr hb),
   show(2160:ℤ)=108*20 by decide,mul_assoc 108,width_total]
  push_cast
  rw[show 2*(A+2*n)-(x+6*n)=t-2*n by omega,
   show x+6*n-2*((a:ℤ)+b*n)=x-2*a+(6-2*(b:ℤ))*n by ring]
  norm_num
  ring


theorem along(a w l d:ℕ)(A b n:ℕ)(hb:b=2∨b=3∨b=4):
  2160*sumAlong (outer a w l d) A b n =
   gap 0 ((w:ℤ)-3*d) (2*(a:ℤ)-w+d) l 0 n -
   gap b ((w:ℤ)-3*d-2*A) (2*(a:ℤ)-w+d) l 0 n:=by
 rw[sumAlong_eq (outer_poly a w l d),
  ←summed ((a:ℤ)-d) _ _ _ _ _ _ hb (by omega)]
 congr 1
 refine sum_congr rfl fun i _=>sum_congr rfl fun k _=> ?_
 unfold outer
 dsimp only
 congr 1<;>ring

def sweep(x t l:ℤ)(A B C n:ℕ):=
 let i:=fanLo A B C n
 let j:=fanHi A B C n
 gap 0 x t l 0 n-gap 4 (x-2*B) t l 0 i-gap 3 (x-2*C) t l i j -
  gap 2 (x-2*A) t l j n

theorem sweep_eq(a w l d A B C n:ℕ):
  sweep ((w:ℤ)-3*d) (2*(a:ℤ)-w+d) l A B C n =
   2160*fan (outer a w l d) A B C n:=by
 unfold sweep fan
 simp only[mul_add,mul_sub]
 simp only[along a w l d _ 4 _ (by decide),along a w l d _ 3 _ (by decide),
  along a w l d _ 2 _ (by decide),gap_eq]
 ring

def sweepPart(a w p R l e n:ℕ):=
 let d:=e+2*(n-1)
 sweep ((w:ℤ)-3*d) (2*(a:ℤ)-w+d) l (p-d+1) (R-2*d+1) ((w-3*d)/2+1) n

def upper(a w z p R l:ℕ):=
 let m:=rowCap w z p R
 sweepPart a w p R l 0 ((m+2)/2)+sweepPart a w p R l 1 ((m+1)/2)

theorem upper_eq(a w z p R l:ℕ):
  upper a w z p R l=2160*upperSum a w z p R l:=by
 simp only[upper,sweepPart,sweep_eq,upperSum,stripBlock,mul_add]


def stairRim(g u l y:ℤ):=
 -y*(y+1)*(y+2)*(-4*g*u-4*g+4*l*u+l*y+3*l-2*u^2+3*u*y-u+4*y)

def antiRim(g u l y:ℤ):=
 y*(y+2)*(y+4)*(((7*y-108-12*g-12*l-84*u)*y+120*(g-l)*u+
  132*g-168*l+60*u^2-156*u-283)*y+
   240*(g-l)*u+264*g-216*l+120*u^2+48*u-18)

theorem stairRim_step(g u l y:ℤ):
  stairRim g u l y-stairRim g (u-1) l (y-1)=patch (g+u) l u y:=by
 unfold stairRim patch stripPowers
 ring

theorem stairRim_sum(g u l y:ℤ)(n:ℕ):
  (∑i∈range n,patch (g+(u-i)) l (u-i) (y-i)) =
   stairRim g u l y-stairRim g (u-n) l (y-n):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,ih,←stairRim_step]
  push_cast
  rw[show u-((n:ℤ)+1)=u-n-1 by ring,show y-((n:ℤ)+1)=y-n-1 by ring]
  ring

theorem edge_eq(a y L l r:ℕ)(hr:2*r≤y):
  (∑k∈range (y-2*r+1),edgeCost a y L l r k) =
   stairRim (2*(a:ℤ)-L) (L-(a:ℤ)-r) l ((y:ℤ)-2*r):=by
 have h:=stairRim_sum (2*(a:ℤ)-L) (L-(a:ℤ)-r) l ((y:ℤ)-2*r) (y-2*r+1)
 rw[show(y:ℤ)-2*r-((y-2*r+1:ℕ):ℤ)= -1 by omega,
  show ∀x t e,stairRim x t e (-1)=0 by intro x t e;unfold stairRim;ring,
  sub_zero] at h
 rw[←h]
 refine sum_congr rfl fun k hk=> ?_
 rw[mem_range] at hk
 unfold edgeCost
 congr 1<;>omega

theorem antiRim_step(g u l y:ℤ):
  antiRim g u l y-antiRim g (u-1) l (y-2)=240*stairRim g u l y:=by
 unfold antiRim stairRim
 ring

theorem antiRim_sum(g u l y:ℤ)(n:ℕ):
  240*(∑r∈range n,stairRim g (u-r) l (y-2*r)) =
   antiRim g u l y-antiRim g (u-n) l (y-2*n):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih,←antiRim_step]
  push_cast
  rw[show u-((n:ℤ)+1)=u-n-1 by ring,show y-2*((n:ℤ)+1)=y-2*n-2 by ring]
  ring

def edge(a y L l:ℕ):=
 let n:=y/2+1
 let g:=2*(a:ℤ)-L
 let u:=(L:ℤ)-a
 9*(antiRim g u l y-antiRim g (u-n) l (y-2*(n:ℤ)))

theorem edge_total(a y L l:ℕ):
  edge a y L l=2160*rim a y L l:=by
 unfold edge
 dsimp only
 rw[←antiRim_sum,←mul_assoc,rim_eq]
 congr 1
 refine sum_congr rfl fun r hr=>(edge_eq _ _ _ _ _ ?_).symm
 rw[mem_range] at hr
 omega

end Aster71.Jet.Quick
namespace Aster71.Jet
def quickFirst(a w z p R L l:ℕ):=
 (Quick.upper a w z p R l+Quick.edge a (a+w-L) L l).toNat/51840

theorem first_quick{a w z p R L l:ℕ}(h:WindowFits a w z p R L l):
  first a w z p R L l=quickFirst a w z p R L l:=by
 rw[quickFirst,Quick.upper_eq,Quick.edge_total, ←mul_add, ←first_total h]
 omega

end Aster71.Jet
