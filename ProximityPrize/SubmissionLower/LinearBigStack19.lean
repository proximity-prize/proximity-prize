import Mathlib.Data.Nat.Bitwise
import ProximityPrize.SubmissionLower.LinearBigRow19
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 28000
namespace mZK
open Finset
section
abbrev base:ℕ:=4294967296
def enc(n:ℕ)(f:ℕ→ℕ):= ∑j∈range n,f j*base^j
variable{n m:ℕ}{f g:ℕ→ℕ}
theorem m0E(h:∀j,j<n→f j=g j):enc n f=enc n g:=by
 unfold enc
 refine sum_congr rfl fun j hj=> ?_
 rw[h _ (mem_range.mp hj)]
theorem m0F(n:ℕ)(f:ℕ→ℕ):
  enc (n+1) f=f 0+base*enc n (fun j=>f (j+1)):=by
 rw[enc,sum_range_succ',pow_zero,mul_one,add_comm,enc,mul_sum]
 congr 1
 refine sum_congr rfl fun j _=> ?_
 rw[pow_succ]
 ring
theorem m0K(n m:ℕ)(f:ℕ→ℕ):
  enc (n+m) f=enc n f+base^n*enc m (fun j=>f (n+j)):=by
 rw[enc,sum_range_add,enc,enc,mul_sum]
 congr 1
 refine sum_congr rfl fun j _=> ?_
 rw[pow_add]
 ring
theorem m0A(n:ℕ)(f g:ℕ→ℕ):
  enc n f+enc n g=enc n (fun j=>f j+g j):=by
 simp only[enc,add_mul,sum_add_distrib]
theorem m0L(h:∀j,j<n→ g j≤f j):
  enc n f-enc n g=enc n (fun j=>f j-g j):=by
 have e:enc n (fun j=>f j-g j)+enc n g=enc n f:=by
  rw[m0A]
  exact m0E fun j hj=>Nat.sub_add_cancel (h _ hj)
 omega
theorem m0G(n x:ℕ)(f:ℕ→ℕ):
  x*enc n f=enc n (fun j=>x*f j):=by
 simp only[enc,mul_sum,mul_assoc]
theorem m0B(hf:∀j,j<n→f j<base)(hg:∀j,j<n→ g j<base):
  enc n f &&& enc n g=enc n (fun j=>f j &&& g j):=by
 induction n generalizing f g with
 | zero=>simp[enc]
 | succ n ih=>
  have h1:=ih (f:=fun j=>f (j+1)) (g:=fun j=>g (j+1))
   (fun j hj=>hf _ (by omega)) (fun j hj=>hg _ (by omega))
  rw[m0F,m0F _ g,m0F _ (fun j=>f j &&& g j),←h1]
  let x:=f 0+base*enc n (fun j=>f (j+1))
  let y:=g 0+base*enc n (fun j=>g (j+1))
  have hf0:=hf 0 (by omega)
  have hg0:=hg 0 (by omega)
  have hm:(x &&& y)%base=f 0 &&& g 0:=by
   rw[show(x &&& y)%base=x%base &&& y%base from Nat.and_mod_two_pow (n:=32)]
   simp only[x,y,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hf0,Nat.mod_eq_of_lt hg0]
  have hd:(x &&& y)/base =
    enc n (fun j=>f (j+1)) &&& enc n (fun j=>g (j+1)):=by
   rw[show(x &&& y)/base=x/base &&& y/base from Nat.and_div_two_pow (n:=32)]
   simp only[x,y,Nat.add_mul_div_left _ _ (by decide:0<base),
    Nat.div_eq_of_lt hf0,Nat.div_eq_of_lt hg0,zero_add]
  exact(Nat.mod_add_div (x &&& y) base).symm.trans (by rw[hm,hd])
theorem m0D(x:ℕ)(hx:0<x)(h:∀j,j<n→x∣f j):
  enc n f/x=enc n (fun j=>f j/x):=by
 have hp:x*enc n (fun j=>f j/x)=enc n f:=by
  rw[m0G]
  exact m0E fun j hj=>Nat.mul_div_cancel' (h _ hj)
 exact(congrArg (· / x) hp.symm).trans (Nat.mul_div_cancel_left _ hx)
theorem m0I(r:ℕ)(hr:r≤14)(hf:∀j,j<n→f j<4096*2^r):
  enc n (fun _=>4095) &&& (enc n f >>> r) =
   enc n (fun j=>f j/2^r):=by
 have hlat:(enc n (fun _=>4095*2^r)) >>> r=enc n (fun _=>4095):=by
  rw[Nat.shiftRight_eq_div_pow,m0D _ (by positivity)
   (fun _ _=>dvd_mul_left _ _)]
  exact m0E fun j _=>Nat.mul_div_cancel _ (by positivity)
 have hl (a:ℕ) (ha:a<4096*2^r):
   ((4095*2^r) &&& a)/2^r=a/2^r:=by
  rw[Nat.and_div_two_pow,Nat.mul_div_cancel _ (by positivity),Nat.and_comm]
  have hq:a/2^r<2^12:=Nat.div_lt_of_lt_mul (by rw[mul_comm];exact ha)
  exact Nat.and_two_pow_sub_one_of_lt_two_pow hq
 have db (j:ℕ) (hj:j<n):(2^r)∣(4095*2^r &&& f j):=by
  rw[Nat.dvd_iff_mod_eq_zero,Nat.and_mod_two_pow,Nat.mul_mod_left,Nat.zero_and]
 have ht:2^r≤16384:=Nat.pow_le_pow_right (by decide:0<2) hr
 rw[←hlat, ←Nat.shiftRight_and_distrib,m0B
   (fun _ _=>by unfold base;omega) (fun j hj=>by have:=hf j hj;unfold base;omega),
   Nat.shiftRight_eq_div_pow,m0D _ (by positivity) db]
 exact m0E fun j hj=>hl _ (hf j hj)
theorem m0H(hf:∀j,j<n→f j<16384)(hg:∀j,j<n→ g j<16384):
  ps (enc n (fun _=>16384)) (enc n f) (enc n g) =
   enc n (fun j=>f j-g j):=by
 let d (j:ℕ):=16384+f j-g j
 let z (j:ℕ):=d j/16384
 have hd (j:ℕ) (hj:j<n):d j<32768:=by
  unfold d;have:=hf j hj;omega
 have hz (j:ℕ) (hj:j<n):z j≤1:=by unfold z;have:=hd j hj;omega
 have hD:enc n (fun _=>16384)+enc n f-enc n g=enc n d:=by
  rw[m0A,m0L (fun j hj=>by have:=hg j hj;omega)]
 have hQ:enc n d &&& enc n (fun _=>16384)=16384*enc n z:=by
  rw[m0B (fun j hj=>by have:=hd j hj;unfold base;omega)
     (fun _ _=>by decide),m0G]
  refine m0E fun j hj=> ?_
  have HH:=hd j hj
  change d j &&& (2^14)=16384*(d j/16384)
  rw[Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
  by_cases b:d j/16384=1
  · rw[show(2:ℕ)^14=16384 by decide,b];decide
  · rw[show(2:ℕ)^14=16384 by decide,show d j/16384=0 by omega];decide
 have hS:(16384*enc n z) >>> 14=enc n z:=by
  rw[Nat.shiftRight_eq_div_pow,show(2:ℕ)^14=16384 by decide,Nat.mul_div_cancel_left _ Dp]
 change (enc n (fun _=>16384)+enc n f-enc n g) &&&
   (((enc n (fun _=>16384)+enc n f-enc n g) &&& enc n (fun _=>16384)) -
   (((enc n (fun _=>16384)+enc n f-enc n g) &&& enc n (fun _=>16384)) >>> 14))=_
 rw[hD,hQ,hS,m0G,m0L (fun j _=>by omega),
  m0B (fun j hj=>by have:=hd j hj;unfold base;omega)
   (fun j hj=>by have:=hz j hj;unfold base;omega)]
 refine m0E fun j hj=> ?_
 have h1:=hf j hj
 have h2:=hg j hj
 by_cases hb:g j≤f j
 · rw[show z j=1 by unfold z d;omega]
   change d j &&& (2^14-1)=f j-g j
   rw[Nat.and_two_pow_sub_one_eq_mod]
   unfold d;omega
 · rw[show z j=0 by unfold z d;omega]
   simp[Nat.sub_eq_zero_of_le (le_of_not_ge hb)]
end
section
variable{n m:ℕ}{f g:ℕ→ℕ}
theorem m0J(hf:∀j,j<n→f j<1024):
  4194304*enc n f<base^n:=by
 induction n with
 | zero=>simp[enc]
 | succ n ih=>
  have hs:=ih (fun j hj=>hf j (by omega))
  have hh:=Nat.mul_le_mul_right (base^n) (show f n≤1023 by have hh:=hf n (by omega);omega)
  rw[show enc (n+1) f=enc n f+f n*base^n from sum_range_succ _ _,pow_succ]
  unfold base at *
  omega
theorem m0C(hn:0<n)(ht:n≤4096)
  (hf:∀j,j<n→f j<1024)(hg:∀j,j<n→ g j<1024):
  enc n f*enc n g/base^(n-1)%base =
   ∑j∈range n,f j*g (n-1-j):=by
 let r (j:ℕ):=n-1-j
 let ajE (j:ℕ):=f j*base^j*enc (r j) g
 let tail (j:ℕ):=f j*enc j (fun k=>g (r j+(k+1)))
 have er (j:ℕ) (hj:j<n):r j+j=n-1:=by unfold r;omega
 have key (j:ℕ) (hj:j<n):
   f j*base^j*enc n g =
    ajE j+base^(n-1)*(f j*g (r j)+base*tail j):=by
  have et:enc n g=enc (r j) g+base^r j *
    (g (r j)+base*enc j (fun k=>g (r j+(k+1)))):=by
   have h:=m0K (r j) (j+1) g
   rw[show r j+(j+1)=n by unfold r;omega,m0F] at h
   simpa only[Nat.add_zero] using h
  rw[et, ←er j hj,pow_add]
  unfold ajE tail
  ring
 have low:(∑j∈range n,ajE j)<base^(n-1):=by
  apply Nat.lt_of_mul_lt_mul_left (a:=n)
  rw[mul_sum]
  calc
   _ < ∑_j∈range n,base^(n-1):=by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun j hj=> ?_
    have hj:=mem_range.mp hj
    have hm:n*f j≤4194304:=
     Nat.mul_le_mul ht (show f j≤1024 from le_of_lt (hf _ hj))
    have hs:=m0J (n:=r j) (f:=g) (fun k hk=>hg k (by unfold r at hk;omega))
    rw[←er j hj,pow_add]
    calc
     n*ajE j=(n*f j*enc (r j) g)*base^j:=by unfold ajE;ring
     _≤(4194304*enc (r j) g)*base^j:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
     _<base^r j*base^j:=Nat.mul_lt_mul_of_pos_right hs (by unfold base;positivity)
   _=_:=by simp
 have high:(∑j∈range n,f j*g (r j))<base:=by
  calc
   _≤ ∑_j∈range n,1023*1023:=by
    refine sum_le_sum fun j hj=> ?_
    have hj:=mem_range.mp hj
    have h1:=hf _ hj
    have h2:=hg (r j) (by unfold r;omega)
    exact Nat.mul_le_mul (by omega:f j≤1023) (by omega:g (r j)≤1023)
   _=n*(1023*1023):=by simp
   _<base:=by unfold base;omega
 have eq:enc n f*enc n g=(∑j∈range n,ajE j)+base^(n-1) *
   ((∑j∈range n,f j*g (r j))+base*(∑j∈range n,tail j)):=by
  rw[enc,sum_mul]
  simp only[mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun j hj=>key j (mem_range.mp hj)
 rw[eq,Nat.add_mul_div_left _ _ (by unfold base;positivity),Nat.div_eq_of_lt low,zero_add,
  Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt high]
theorem m0S(n:ℕ):4294967295*enc n (fun _=>1)+1=base^n:=by
 induction n with
 | zero=>simp[enc]
 | succ n ih=>
  rw[m0F,pow_succ]
  unfold base at *
  omega
theorem m0Q(n:ℕ):
  4294967295*enc n (fun j=>j)+base*enc n (fun _=>1)=n*base^n:=by
 induction n with
 | zero=>simp[enc]
 | succ n ih=>
  rw[show enc (n+1) (fun j=>j)=enc n (fun j=>j)+n*base^n from sum_range_succ _ _,
   show enc (n+1) (fun _=>1)=enc n (fun _=>1)+1*base^n from sum_range_succ _ _,
   pow_succ]
  unfold base at *
  nlinarith only[ih]
theorem m0y(n:ℕ):blk n=base^n:=by
 change (1:ℕ) <<< (32*n)=base^n
 rw[Nat.shiftLeft_eq,one_mul,pow_mul]
 rfl
theorem unit_eq(n:ℕ):unit n=enc n (fun _=>1):=by
 change (blk n-1)/4294967295=_
 rw[m0y, ←m0S n,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ Dp]
theorem aQb(n:ℕ):aOe n=enc n (fun j=>j):=by
 change (n*blk n-base*unit n)/4294967295=_
 rw[m0y,unit_eq, ←m0Q n,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ Dp]
def mirror(n j:ℕ):=min j (2*n-1-j)
def pack(n:ℕ)(f:ℕ→ℕ):=enc (2*n) (fun j=>f (mirror n j))
theorem m0M{j:ℕ}(hj:j<2*n):mirror n j<n:=by unfold mirror;omega
theorem m0O(h:∀j,j<n→f j=g j):pack n f=pack n g:=
 m0E fun j hj=>h _ (m0M hj)
theorem m0N(n:ℕ)(f:ℕ→ℕ):
  (∑j∈range (2*n),f (mirror n j))=2 * ∑j∈range n,f j:=by
 rw[two_mul n,sum_range_add,two_mul]
 congr 1
 · refine sum_congr rfl fun j hj=> ?_
   rw[show mirror n j=j by have:=mem_range.mp hj;unfold mirror;omega]
 · refine Eq.trans ?_ (sum_range_reflect f n)
   refine sum_congr rfl fun j hj=> ?_
   rw[show mirror n (n+j)=n-1-j by have:=mem_range.mp hj;unfold mirror;omega]
theorem m0R(ht:n≤4096)(hf:∀j,j<n→f j<1024):
  sm (pack n f)= ∑j∈range n,f j:=by
 have hc (m:ℕ) (g:ℕ→ℕ) (hmg:∀j,j< m→ g j<1024) (hm:m≤8192):
   enc m g%4294967295= ∑j∈range m,g j:=by
  induction m with
  | zero=>simp[enc]
  | succ m ih=>
   have bh: ∑j∈range (m+1),g j<4294967295:=by
    calc
     _≤ ∑_j∈range (m+1),1024:=sum_le_sum fun j hj=>le_of_lt (hmg _ (mem_range.mp hj))
     _=(m+1)*1024:=by simp
     _<_:=by omega
   rw[sum_range_succ] at bh
   rw[show enc (m+1) g=enc m g+g m*base^m from sum_range_succ _ _,sum_range_succ,
    Nat.add_mod,ih (fun j hj=>hmg _ (by omega)) (by omega),Nat.mul_mod,Nat.pow_mod,
    show base%4294967295=1 by decide,one_pow,
    show 1%4294967295=1 by decide,mul_one,Nat.mod_mod,
    Nat.mod_eq_of_lt (show g m<4294967295 by omega),Nat.mod_eq_of_lt bh]
 change pack n f%4294967295/2=_
 rw[pack,hc _ _ (fun j hj=>hf _ (m0M hj)) (by omega),m0N,
  Nat.mul_div_cancel_left _ Dp]
theorem m0P(n:ℕ)(f:ℕ→ℕ):
  pack n f=enc n f+base^n*enc n (fun j=>f (n-1-j)):=by
 unfold pack
 rw[two_mul n,m0K]
 congr 1
 · refine m0E fun j hj=> ?_
   rw[show mirror n j=j by unfold mirror;omega]
 · congr 1
   refine m0E fun j hj=> ?_
   rw[show mirror n (n+j)=n-1-j by unfold mirror;omega]
theorem m0z(hn:0<n)(ht:n≤4096)
  (hf:∀j,j<n→f j<1024)(hg:∀j,j<n→ g j<1024):
  dot n (pack n f) (pack n g)= ∑j∈range n,f j*g j:=by
 change (2^32-1) &&& (((pack n f &&& ((1 <<< (32*n))-1))*(pack n g >>> (32*n))) >>> (32*n-32))=_
 rw[Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod]
 have lf:=m0J hf
 have lg:=m0J hg
 have hp:0<base^n:=by unfold base;positivity
 rw[m0P,m0P,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,
  Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,show 32*n-32=32*(n-1) by omega,
  pow_mul,pow_mul,show(2:ℕ)^32=base by decide,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show enc n f<base^n by omega),
  Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (show enc n g<base^n by omega),zero_add]
 have hr:∀j,j<n→ g (n-1-j)<1024:=fun j hj=>hg _ (by omega)
 rw[m0C hn ht hf hr]
 refine sum_congr rfl fun j hj=> ?_
 rw[show n-1-(n-1-j)=j by have:=mem_range.mp hj;omega]
end
section
def m0T(n:ℕ)(f g:ℕ→ℕ)(j:ℕ):=if j<n then f j else g (j-n)
def mZJ(n x y:ℕ)(f:ℕ→ℕ):=
 x=enc n f∧y=enc n (fun j=>f (n-1-j))
variable{n m x y z t:ℕ}{f g:ℕ→ℕ}
theorem push(x n:ℕ):Nat.shiftLeft x (32*n)=base^n*x:=by
 change x <<< (32*n)=_
 rw[Nat.shiftLeft_eq,pow_mul,mul_comm];rfl
theorem mZJ.whole(h:mZJ n x y f):
  x+Nat.shiftLeft y (32*n)=pack n f:=by
 rw[h.1,h.2,push,m0P]
theorem mZJ.sum(h:mZJ n x y f)(q:mZJ m z t g):
  mZJ (n+m) (x+Nat.shiftLeft z (32*n)) (Nat.shiftLeft y (32*m)+t) (m0T n f g):=by
 rw[h.1,h.2,q.1,q.2,push,push]
 constructor
 · rw[m0K]
   apply congrArg₂ Nat.add
   · exact m0E fun j hj=>by simp[m0T,hj]
   · congr 1
     exact m0E fun j hj=>by simp[m0T]
 · rw[Nat.add_comm n m,m0K,add_comm]
   apply congrArg₂ Nat.add
   · refine m0E fun j hj=> ?_
     simp only[m0T,if_neg (show ¬m+n-1-j<n by omega),show m+n-1-j-n=m-1-j by omega]
   · congr 1
     refine m0E fun j hj=> ?_
     simp only[m0T,show m+n-1-(m+j)=n-1-j by omega,if_pos (show n-1-j<n by omega)]
theorem mZJ.gxA(n:ℕ):
  mZJ n (aOe n) ((n-1)*unit n-aOe n) (fun j=>j):=by
 rw[aQb,unit_eq,m0G]
 exact⟨rfl,by simp only[mul_one];exact m0L (fun j hj=>by omega)⟩
theorem mZJ.flat(n x:ℕ):
  mZJ n (x*unit n) (x*unit n) (fun _=>x):=by
 rw[unit_eq,m0G];simp only[mul_one];exact⟨rfl,rfl⟩
def m0w(w p q:ℕ)(X:Blocks):Prop:=
 ∃b c:ℕ→ℕ,
  mZJ X.n X.b X.br b∧mZJ X.n X.c X.cr c ∧
  (∀j,j<X.n→p≤c j∧c j<p+q∧b j<w-2*c j+1) ∧
  ∀F:ℕ→ℕ→ℕ,(∑j∈range X.n,F (c j) (b j)) =
   ∑a∈range q, ∑j∈range (w-2*(p+a)+1),F (p+a) j
theorem mZ1(w p q:ℕ):m0w w p q (block w p q):=by
 induction q with
 | zero=>
  refine⟨fun _=>0,fun _=>0,?_,?_,?_,?_⟩<;>simp[mZJ,block,enc]
 | succ q ih=>
  let X:=block w p q
  let m:=w-2*(p+q)+1
  obtain⟨b,c,hb,hc,hlim,hs⟩:=ih
  refine⟨m0T X.n b (fun j=>j),m0T X.n c (fun _=>p+q),
   hb.sum (mZJ.gxA m),hc.sum (mZJ.flat m (p+q)),?_,?_⟩
  · intro j hj
    change j<X.n+m at hj
    by_cases hd:j<X.n
    · obtain⟨h1,h2,h3⟩:=hlim j hd
      simp only[m0T,if_pos hd]
      exact⟨h1,by omega,h3⟩
    · simp only[m0T,if_neg hd]
      exact⟨by omega,by omega,show j-X.n< m by omega⟩
  intro F
  change (∑j∈range (X.n+m),F _ _)=_
  rw[sum_range_add,sum_range_succ _ q,←hs F]
  apply congrArg₂ Nat.add
  · exact sum_congr rfl fun j hj=>by simp only[m0T,if_pos (show j<X.n from mem_range.mp hj)]
  · exact sum_congr rfl fun j hj=>by simp[m0T]
theorem mZN(w p q:ℕ)(h:0<q)(h':q*(w+1)≤4096):
  0<(block w p q).n∧(block w p q).n≤4096:=by
 obtain⟨_,_,_,_,_,s⟩:=mZ1 w p q
 have sub:=s fun _ _=>1
 simp only[sum_const,card_range,smul_eq_mul,mul_one] at sub
 rw[sub]
 constructor
 · exact sum_pos (fun j _=>Nat.succ_pos _) (nonempty_range_iff.mpr (by omega))
 calc
  _≤ ∑_j∈range q,(w+1):=sum_le_sum fun _ _=>by omega
  _=q*(w+1):=by simp
  _≤_:=h'
end
section
structure Fit(n k x:ℕ) (f:ℕ→ℕ):Prop where
 eq:x=pack n f
 le:∀j,j<n→f j≤k
namespace Fit
variable{n k l x y:ℕ}{f g:ℕ→ℕ}
theorem coe(a:Fit n k x f)(h:k≤l):Fit n l x f:=
 ⟨a.eq,fun j hj=>(a.le j hj).trans h⟩
theorem item(n x:ℕ)(h:x≤k):
  Fit n k (x*unit (2*n)) (fun _=>x):=by
 refine⟨?_,fun _ _=>h⟩
 rw[unit_eq,m0G]
 simp only[mul_one]
 rfl
theorem one(n:ℕ):Fit n 1 (unit (2*n)) (fun _=>1):=
 ⟨unit_eq _,fun _ _=>le_rfl⟩
theorem add(a:Fit n k x f)(b:Fit n l y g):
  Fit n (k+l) (x+y) (fun j=>f j+g j):=by
 refine⟨?_,fun j hj=>Nat.add_le_add (a.le j hj) (b.le j hj)⟩
 rw[a.eq,b.eq,pack,pack,m0A]
 rfl
theorem mul(a:Fit n k x f)(v:ℕ):
  Fit n (v*k) (v*x) (fun j=>v*f j):=by
 refine⟨?_,fun j hj=>Nat.mul_le_mul_left _ (a.le j hj)⟩
 rw[a.eq,pack,m0G]
 rfl
theorem sub(a:Fit n k x f)(b:Fit n l y g)(h:∀j,j<n→ g j≤f j):
  Fit n k (x-y) (fun j=>f j-g j):=by
 refine⟨?_,fun j hj=>(Nat.sub_le _ _).trans (a.le j hj)⟩
 rw[a.eq,b.eq,pack,pack,m0L (fun j hj=>h _ (m0M hj))]
 rfl
theorem cons(n x:ℕ):x*unit (2*n)=enc (2*n) (fun _=>x):=by
 rw[unit_eq,m0G]
 simp only[mul_one]
theorem diff(a:Fit n k x f)(b:Fit n l y g)
  (ha:k<16384:=by decide) (hb:l<16384:=by decide):
  Fit n k (ps (16384*unit (2*n)) x y) (fun j=>f j-g j):=by
 refine⟨?_,fun j hj=>(Nat.sub_le _ _).trans (a.le j hj)⟩
 rw[a.eq,b.eq,cons,pack,pack]
 exact m0H (fun j hj=>(a.le _ (m0M hj)).trans_lt ha)
  (fun j hj=>(b.le _ (m0M hj)).trans_lt hb)
theorem low(a:Fit n k x f)(b:Fit n l y g)
  (ha:k<16384:=by decide) (hb:l<16384:=by decide):
  Fit n (min k l) (mn (16384*unit (2*n)) x y) (fun j=>min (f j) (g j)):=by
 refine⟨?_,fun j hj=>min_le_min (a.le j hj) (b.le j hj)⟩
 have h:=a.sub (a.diff b ha hb) fun _ _=>Nat.sub_le _ _
 exact h.eq.trans (m0O fun j _=>by omega)
theorem high(a:Fit n k x f)(b:Fit n l y g)
  (ha:k<16384:=by decide) (hb:l<16384:=by decide):
  Fit n (max k l) (mx (16384*unit (2*n)) x y) (fun j=>max (f j) (g j)):=by
 refine⟨?_,fun j hj=>max_le_max (a.le j hj) (b.le j hj)⟩
 exact(b.add (a.diff b ha hb)).eq.trans (m0O fun j _=>by omega)
theorem abu(a:Fit n k x f)(ha:k<8192:=by decide):
  Fit n (k/2) (hf (4095*unit (2*n)) x) (fun j=>f j/2):=by
 refine⟨?_,fun j hj=>Nat.div_le_div_right (a.le j hj)⟩
 rw[cons,a.eq,pack]
 exact m0I 1 Dp (fun j hj=>(a.le _ (m0M hj)).trans_lt ha)
theorem quarter(a:Fit n k x f)(ha:k<16384:=by decide):
  Fit n (k/4) (qr (4095*unit (2*n)) x) (fun j=>f j/4):=by
 refine⟨?_,fun j hj=>Nat.div_le_div_right (a.le j hj)⟩
 rw[cons,a.eq,pack]
 exact m0I 2 Dp (fun j hj=>(a.le _ (m0M hj)).trans_lt ha)
theorem arP(a:Fit n k x f)(ha:k<8192:=by decide):
  Fit n (k/3) (th (4095*unit (2*n)) x) (fun j=>f j/3):=by
 refine⟨?_,fun j hj=>Nat.div_le_div_right (a.le j hj)⟩
 rw[cons,a.eq,pack]
 have hm:5462*enc (2*n) (fun j=>f (mirror n j)) =
   enc (2*n) (fun j=>5462*f (mirror n j)):=m0G ..
 have hs:=m0I (n:=2*n) (f:=fun j=>5462*f (mirror n j)) 14 Dp (fun j hj=>by
  have hx:=(a.le _ (m0M hj)).trans_lt ha
  omega)
 rw[←hm,mul_comm 5462] at hs
 refine hs.trans (m0E ?_)
 intro j hj
 have hx:=(a.le _ (m0M hj)).trans_lt ha
 first | omega | (dsimp only;omega)
theorem linear(a:Fit n k x f)(ht:n≤4096)(ha:k<1024:=by decide):
  sm x= ∑j∈range n,f j:=by
 rw[a.eq]
 exact m0R ht fun j hj=>(a.le _ hj).trans_lt ha
theorem m0x(a:Fit n k x f)(b:Fit n l y g)
  (hn:0<n)(ht:n≤4096)(ha:k<1024:=by decide) (hb:l<1024:=by decide):
  dot n x y= ∑j∈range n,f j*g j:=by
 rw[a.eq,b.eq]
 exact m0z hn ht (fun j hj=>(a.le _ hj).trans_lt ha)
   (fun j hj=>(b.le _ hj).trans_lt hb)
theorem square(a:Fit n k x f)(hn:0<n)(ht:n≤4096)(ha:k<1024:=by decide):
  sq n x= ∑j∈range n,f j*f j:=a.m0x a hn ht ha ha
theorem tri(a:Fit n k x f)(hn:0<n)(ht:n≤4096)(ha:k<1024:=by decide):
  tp n x= ∑j∈range n,qt (f j):=by
 rw[tp,a.square hn ht ha,a.linear ht ha]
 simp only[qt,sum_add_distrib]
 rfl
end Fit
end
section
def collect(n i y z v uH h l lA lC hI h5 k5 k Y gap fail U g:ℕ):ℕ:=
 let a:=unit (2*n)
 let reg:=tp n y+tp n z+tp n v+tp n uH+2*dot n h l +
  tp n lA+tp n lC
 let penalty:=5*tp n h+sq n h5+5*sm (h+a)+2*(sq n k+5*sm k5)+18*n
 let aqm:=5*tp n hI+sq n (h+a)+5*sm h5+2*(sq n k5+5*sm k)
 let fee:=10*reg+penalty+30*n*i*(i+1)+10*sq n Y+20*i*(sm gap+526*sm fail)
       - (aqm+10*sm Y+20*i*(sm U+n+sm Y))
 let idx:=sq n l+2*dot n g l-sm l
 132167*10*idx+262144*fee+20*(525*178276-14*46109)*(704*n-sm l)
def gV2(i y z v uH h l lA lC hI h5 k5 k Y gap fail U g:ℕ):Cell:=
 let reg:=qt y+qt z+qt v+qt uH+2*h*l+qt lA+qt lC
 let penalty:=5*qt h+h5*h5+5*(h+1)+2*(k*k+5*k5)+18
 let aqm:=5*qt hI+(h+1)*(h+1)+5*h5+2*(k5*k5+5*k)
 ⟨10*reg+penalty+30*i*(i+1)+10*Y*Y+20*i*(gap+526*fail),
  aqm+10*Y+20*i*(U+1+Y)⟩
def group(n i:ℕ)(y z v uH h l lA lC hI h5 k5 k Y gap fail U g:ℕ→ℕ):ℕ:=
 let L:=range n
 let vals (j:ℕ):=gV2 i (y j) (z j) (v j) (uH j) (h j) (l j) (lA j) (lC j) (hI j) (h5 j) (k5 j) (k j) (Y j) (gap j) (fail j) (U j) (g j)
 132167*10*(∑j∈L,(l j*l j+2*g j*l j-l j)) +
  262144*((∑j∈L,(vals j).aDc)-(∑j∈L,(vals j).gXi)) +
  20*(525*178276-14*46109)*(704*n - ∑j∈L,l j)
theorem idx_eq(n:ℕ)(l g:ℕ→ℕ):
  (∑j∈range n,(l j*l j+2*g j*l j-l j)) =
   (∑j∈range n,l j*l j)+2*(∑j∈range n,g j*l j)-(∑j∈range n,l j):=by
 have h (j:ℕ):l j≤l j*l j+2*g j*l j:=by
  apply Nat.le_add_right_of_le
  cases l j with
  | zero=>simp
  | succ k=>nlinarith
 have E:(∑j∈range n,(l j*l j+2*g j*l j-l j))+(∑j∈range n,l j) =
   (∑j∈range n,l j*l j)+2*(∑j∈range n,g j*l j):=by
  rw[←sum_add_distrib,mul_sum, ←sum_add_distrib]
  refine sum_congr rfl fun j _=> ?_
  rw[Nat.sub_add_cancel (h j),mul_assoc]
 omega
theorem m0u(n i:ℕ)(hn:0<n)(ht:n≤4096)
  {yV zV vV uHV hV lV lAV lCV hIV h5V k5V kV YV gapV failV UV gV:ℕ}{y z v uH h l lA lC hI h5 k5 k Y gap fail U g:ℕ→ℕ}
  (sy:Fit n 1023 yV y)
  (sz:Fit n 1023 zV z)
  (sv:Fit n 1023 vV v)
  (suH:Fit n 1023 uHV uH)
  (sh:Fit n 525 hV h)
  (sl:Fit n 1023 lV l)
  (slA:Fit n 1023 lAV lA)
  (slC:Fit n 1023 lCV lC)
  (shI:Fit n 1023 hIV hI)
  (sh5:Fit n 1023 h5V h5)
  (sk5:Fit n 1023 k5V k5)
  (sk:Fit n 1023 kV k)
  (sY:Fit n 1023 YV Y)
  (sgap:Fit n 1023 gapV gap)
  (sfail:Fit n 1023 failV fail)
  (sU:Fit n 1023 UV U)
  (sg:Fit n 1023 gV g)
  : collect n i yV zV vV uHV hV lV lAV lCV hIV h5V k5V kV YV gapV failV UV gV=group n i y z v uH h l lA lC hI h5 k5 k Y gap fail U g:=by
 have sh1:=sh.add (Fit.one n)
 have h1:Fit n 1023 (hV+unit (2*n)) (fun j=>h j+1):=by
  refine⟨sh1.eq,?_⟩
  intro j hj
  have:=sh.le j hj
  omega
 unfold collect group
 dsimp only
 rw[sy.tri hn ht,sz.tri hn ht,sv.tri hn ht,suH.tri hn ht,sh.m0x sl hn ht,
  slA.tri hn ht,slC.tri hn ht,sh.tri hn ht,sh5.square hn ht,h1.linear ht,
  sk.square hn ht,sk5.linear ht,shI.tri hn ht,h1.square hn ht,sh5.linear ht,
  sk5.square hn ht,sk.linear ht,sY.square hn ht,sgap.linear ht,sfail.linear ht,sY.linear ht,
  sU.linear ht,sl.square hn ht,sg.m0x sl hn ht,sl.linear ht,idx_eq]
 simp only[gV2,mul_assoc,sum_add_distrib, ←mul_sum,sum_const,card_range,smul_eq_mul]
 simp only[Nat.mul_one,mul_comm 18 n,show n*(i*(i+1))=i*(n*i+n) by ring]
end
end mZK
