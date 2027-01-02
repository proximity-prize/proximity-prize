import ProximityPrize.SubmissionLower.JointTable
import ProximityPrize.SubmissionLower.MultiRelay20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
noncomputable section
namespace aaa.adI.bfA
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Above degree t, keep only terms with at most q factors in the last three coordinates. -/
def supportSet(a w t q:ℕ):=(entries a w w).filter fun x=>
 x.degree≤t∨x 1+x 2+x 3≤q
def skipped(a w t q:ℕ):=entries a w w \ supportSet a w t q
theorem bf9:x∈skipped a w t q↔
  x.degree≤a∧ord x≤w∧t<x.degree∧q<x 1+x 2+x 3:=by
 simp only[skipped,mem_sdiff,supportSet,mem_filter,entry,ad8]
 omega
/-- Compress the unused index into the third coordinate, keeping the remainder separately.
The weight of the new vector is strictly below the drop in the cap. -/
def pack(w:ℕ)(x:Shape):ℕ×Shape:=
 let s:=w-ord x
 (s%3,vec (x.degree-(x 2+x 3+s/3)) (x 2) (x 3) (s/3))
theorem m6w(hx:x∈skipped a w t q)(hw:w≤t):
  (pack w x).2.degree=x.degree:=by
 obtain⟨_,_,ht,_⟩:=bf9.mp hx
 have hs:x 2+x 3+(w-ord x)/3≤x.degree:=by rw[adW,ad8] at *;omega
 rw[adW]
 change x.degree-(x 2+x 3+(w-ord x)/3)+x 2+x 3+(w-ord x)/3=x.degree
 omega
theorem mME(hw:w≤t):
  Set.InjOn (pack w) ↑(skipped a w t q):=by
 intro x hx y hy he
 have hd:x.degree=y.degree:=(m6w hx hw).symm.trans
  ((congrArg (fun p:ℕ×Shape=>p.2.degree) he).trans (m6w hy hw))
 have h₀:(w-ord x)%3=(w-ord y)%3:=congrArg Prod.fst he
 have h₁:x 2=y 2:=congrArg (fun p:ℕ×Shape=>p.2 1) he
 have h₂:x 3=y 3:=congrArg (fun p:ℕ×Shape=>p.2 2) he
 have h₃:(w-ord x)/3=(w-ord y)/3:=congrArg (fun p:ℕ×Shape=>p.2 3) he
 have h₄:=(bf9.mp hx).2.1
 have h₅:=(bf9.mp hy).2.1
 simp only[adW,ad8] at h₀ h₃ h₄ h₅ hd
 ext j
 fin_cases j
 · change x 0=y 0
   omega
 · change x 1=y 1
   omega
 · exact h₁
 · exact h₂
theorem vuk(hw:w≤t)(hv:q+v+1=w):
  (skipped a w t q).image (pack w)⊆range 3 ×ˢ (entries a v v \ entries t v v):=by
 intro z hz
 obtain⟨x,hx,rfl⟩:=mem_image.mp hz
 rw[mem_product,mem_range,mem_sdiff,entry,entry,m6w hx hw,ad8]
 obtain⟨ha,ho,ht,hq⟩:=bf9.mp hx
 change (w-ord x)%3<3∧(x.degree≤a∧x 2+2*x 3+3*((w-ord x)/3)≤v ∧
  (w-ord x)/3≤v)∧ ¬(x.degree≤t∧_)
 rw[ad8] at *
 omega
theorem bfV(hw:w≤t)(ht:t≤a)(hv:q+v+1=w)(d n:ℕ):
  (∑x∈skipped a w t q,(n-d*x.degree))+3*aFJ t v v d n ≤
   3*aFJ a v v d n:=by
 let fee:ℕ×Shape→ℕ:=fun z=>n-d*z.2.degree
 have h:=sum_le_sum_of_subset_of_nonneg (f:=fee)
  (vuk (a:=a) hw hv) (fun _ _ _=>Nat.zero_le _)
 rw[sum_image (mME hw),sum_product] at h
 have he:(∑x∈skipped a w t q,fee (pack w x)) =
   ∑x∈skipped a w t q,(n-d*x.degree):=
  sum_congr rfl fun x hx=>by simp only[fee,m6w hx hw]
 rw[he] at h
 simp only[fee,sum_const,card_range,smul_eq_mul] at h
 refine(Nat.add_le_add_right h _).trans_eq ?_
 have hi:entries t v v⊆entries a v v:=fun x hx=>
  entry.mpr ⟨(entry.mp hx).1.trans ht,(entry.mp hx).2⟩
 rw[aFJ,aFJ,←Nat.mul_add,sum_sdiff hi]
end aaa.adI.bfA
end
end
section
noncomputable section
namespace aaa.adI.blI
open Finset
open scoped Classical
variable{i j m n r s t y:ℕ}
/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem bgl(h:r≤4*n):
  (r:ℤ)^2≤8 * ∑s∈range n,((r-4*s:ℕ):ℤ) ∧
  8 * ∑s∈range n,((r-4*s:ℕ):ℤ)≤(r:ℤ)^2+8*r:=by
 induction n generalizing r with
 | zero=>
  have:r=0:=by omega
  simp[this]
 | succ n ih=>
  rw[sum_range_succ']
  have hp (s:ℕ):r-4*(s+1)=r-4-4*s:=by omega
  simp only[hp,mul_zero,tsub_zero]
  obtain⟨h₁,h₂⟩:=ih (r:=r-4) (by omega)
  by_cases hr:4≤r
  · rw[Nat.cast_sub hr] at h₁ h₂
    push_cast at h₁ h₂
    constructor<;>linarith
  have hz:r-4=0:=by omega
  simp only[hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
  interval_cases r<;>norm_num
def release(r j s:ℕ):=r-j-4*s
def aK5(y r j s:ℕ):=if y≤ s+j then r-y-4*(s+j-y) else 0
theorem bgi(hy:y≤23600)(hj:j<y):
  (∑s∈range (30000-j),(aK5 y r j s:ℤ)) =
   ∑s∈range ((30000-j)-(y-j)),((r-y-4*s:ℕ):ℤ):=by
 conv_lhs=>rw[show(30000-j)=y-j+((30000-j)-(y-j)) by omega,sum_range_add]
 rw[sum_eq_zero (f:=fun s=>(aK5 y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
 · refine sum_congr rfl fun s hs=> ?_
   rw[aK5,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
 intro s hs
 rw[mem_range] at hs
 rw[aK5,ite_eq_right (by omega),Nat.cast_zero]
/-- A lower bound for one row, with parity rounded in opposite directions. -/
def aaP(y r j:ℤ):=j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem bgj(hy:y≤23600)(hr:26030≤r)(hr':r≤44000)(hj:j<y):
  aaP y r j≤16 * ∑_d∈range (j/2+1), ∑s∈range (30000-j),
   ((release r j s:ℤ)-(aK5 y r j s:ℤ)):=by
 rw[sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,bgi hy hj]
 obtain⟨h₁,_⟩:=bgl (r:=r-j) (n:=(30000-j)) (by omega)
 obtain⟨_,h₂⟩:=bgl (r:=r-y) (n:=(30000-j)-(y-j)) (by omega)
 unfold aaP release
 have hh:(j:ℤ)≤2*((j/2+1:ℕ):ℤ):=by omega
 have hv:2*((j/2+1:ℕ):ℤ)≤(j:ℤ)+2:=by omega
 have h₃:=mul_le_mul_of_nonneg_left h₁ (show(0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
 have h₄:=mul_le_mul_of_nonneg_left h₂ (show(0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
 have h₅:=mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
 have h₆:=mul_le_mul_of_nonneg_right hv
  (show 0≤((r:ℤ)-y)^2+8*((r:ℤ)-y) by
   have:(0:ℤ)≤(r:ℤ)-y:=by omega
   positivity)
 rw[Nat.cast_sub (show j≤r by omega)] at h₃
 rw[Nat.cast_sub (show y≤r by omega)] at h₄
 linarith only[h₃,h₄,h₅,h₆]
/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def bgh(y r l:ℤ):=
 6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
  (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))
theorem row_sum(y r:ℤ)(l:ℕ):
  12*(∑j∈range l,aaP y r j)=bgh y r l:=by
 induction l with
 | zero=>simp[bgh]
 | succ l ih=>
  rw[sum_range_succ,mul_add,ih,Nat.cast_succ]
  unfold bgh aaP
  ring
def bgf(y r n:ℤ):ℤ:=
 let f:=fun i=>bgh y (r+i) y
 6*n*f 0+3*n*(n-1)*(f 1-f 0)+n*(n-1)*(n-2)*(f 2-2*f 1+f 0)
theorem bgk(r y n:ℕ):
  72*(∑i∈range n, ∑j∈range y,aaP y ((r+i:ℕ):ℤ) j)=bgf y r n:=by
 induction n with
 | zero=>simp[bgf]
 | succ i ih=>
  rw[sum_range_succ,mul_add,ih,show(72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
  unfold bgf bgh
  push_cast
  ring
def bfY(i:ℕ):=
 if i<1902 then 23528 else
 if i<3920 then 21537 else
 if i<6082 then 19413 else
 if i<8433 then 17119 else
 if i<11047 then 14593 else
 if i<14065 then 11721 else 8226
theorem bfZ(i:ℕ):bfY i≤23600:=by
 unfold bfY
 split_ifs<;>decide
theorem bf0:Antitone bfY:=by
 intro i j hij
 unfold bfY
 split_ifs<;>omega
def bgg(i:ℕ):= ∑j∈range (bfY i),aaP (bfY i) ((26030+i:ℕ):ℤ) j
theorem bmf(a n y:ℕ)(ok:∀i<n,bfY (a+i)=y):
  72*(∑i∈range (a+n),bgg i) =
   72*(∑i∈range a,bgg i)+bgf y (26030+a:ℕ) n:=by
 rw[sum_range_add,mul_add, ←bgk]
 refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi=> ?_))
 rw[bgg,ok i (mem_range.mp hi), ←Nat.add_assoc]
theorem amv:16*29405339901726933349≤ ∑i∈range 17857,bgg i:=by
 have step0:=bmf 0 1902 23528 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step1:=bmf 1902 2018 21537 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step2:=bmf 3920 2162 19413 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step3:=bmf 6082 2351 17119 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step4:=bmf 8433 2614 14593 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step5:=bmf 11047 3018 11721 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step6:=bmf 14065 3792 8226 (by intro i h;unfold bfY;split_ifs<;>omega)
 refine le_of_mul_le_mul_left ?_ (by decide:(0:ℤ)<72)
 rw[show 17857=14065+3792 by decide,step6,
   show 14065=11047+3018 by decide,step5,
   show 11047=8433+2614 by decide,step4,
   show 8433=6082+2351 by decide,step3,
   show 6082=3920+2162 by decide,step2,
   show 3920=1902+2018 by decide,step1,
   show 1902=0+1902 by decide,step0]
 rw[sum_range_zero]
 decide+kernel
theorem bge:
  (29405339901726933349:ℤ) ≤
   ∑i∈range 17857, ∑j∈range (bfY i), ∑_d∈range (j/2+1), ∑s∈range (30000-j),
    ((release (26030+i) j s:ℤ)-(aK5 (bfY i) (26030+i) j s:ℤ)):=by
 have hh:=amv
 unfold bgg at hh
 have h:=sum_le_sum (s:=range 17857) (fun i hi=>
  sum_le_sum (s:=range (bfY i)) (fun j hj=>bgj (r:=26030+i) (bfZ i)
   (by omega) (by rw[mem_range] at hi;omega) (mem_range.mp hj)))
 simp only[←Finset.mul_sum] at h
 exact le_of_mul_le_mul_left (hh.trans h) (by decide:(0:ℤ)<16)
end aaa.adI.blI
end
end
section
section MidCost
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.blI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
@[irreducible] def bfB:=entries 144500 63000 63000
def bfR(n g:ℕ):=n≤126643∨g≤63000-bfY (144500-n)
@[irreducible] def kept:=bfB.filter fun x=>bfR x.degree (x 1+x 2+x 3)
def old(x:Shape):=ajE 63000 63000 107530 x
def bfX(x:Shape):=
 if x.degree≤126643 then old x else
 max (old x) (107530-(x 0+3*(63000-bfY (144500-x.degree)-(x 1+x 2+x 3))))
def aKV(x:Shape):=if x∈kept then bfX x else 0
def diff(x:Shape):ℤ:=(old x:ℤ)-(aKV x:ℤ)
theorem bfO(x:Shape):107530-(x 0+3*(63000-ord x))≤old x:=by
 rw[ad8,old,ajE,asd.fee,asd.auT,asd.aaK,asd.limit]
 exact Nat.sub_le_sub_left (Nat.add_le_add_left
  (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _
abbrev Tag:=Σ _i:ℕ,Σ _j:ℕ,ℕ×ℕ
@[irreducible] def bfP:Finset Tag:=
 (range 17857).sigma fun i=>(range (bfY i)).sigma fun j=>
  range (j/2+1) ×ˢ range (30000-j)
def point(i j d s:ℕ):Shape:=
 vec (81500-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint(z:Tag):=point z.1 z.2.1 z.2.2.1 z.2.2.2
def bfN(x:Shape):Tag:=
 ⟨144500-x.degree,x 2+2*x 3,x 3,63000-ord x⟩
theorem bfC:⟨i,j,d,s⟩∈bfP↔
  i<17857∧j<(bfY i)∧d<j/2+1∧s<(30000-j):=by
 unfold bfP
 simp only[mem_sigma,mem_product,mem_range]
theorem bf3(hi:i<17857)(hj:j<(bfY i))(hd:d<j/2+1)
  (hs:s<(30000-j)):
  (point i j d s).degree=144500-i∧ord (point i j d s)=63000-s ∧
  point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j:=by
 have hn:=bfZ i
 rw[adW,ad8]
 change 81500-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=144500-i ∧
  63000-s-2*j+d+2*(j-2*d)+3*d=63000-s ∧
  63000-s-2*j+d+(j-2*d)+d=63000-s-j
 omega
theorem bfQ{z:Tag}(hz:z∈bfP):bfN (toPoint z)=z:=by
 rcases z with ⟨i,j,d,s⟩
 obtain⟨hi,hj,hd,hs⟩:=bfC.mp hz
 obtain⟨ha,hw,_⟩:=bf3 hi hj hd hs
 change bfN (point i j d s)=_
 have hn:=bfZ i
 rw[bfN,ha,hw]
 change (⟨144500-(144500-i),j-2*d+2*d,d,63000-(63000-s)⟩:Tag)=_
 rw[show 144500-(144500-i)=i by omega,show j-2*d+2*d=j by omega,
  show 63000-(63000-s)=s by omega]
theorem auA:bfP.image toPoint⊆bfB:=by
 intro x hx
 obtain⟨⟨i,j,d,s⟩,hz,rfl⟩:=mem_image.mp hx
 obtain⟨hi,hj,hd,hs⟩:=bfC.mp hz
 obtain⟨ha,hw,_⟩:=bf3 hi hj hd hs
 rw[bfB]
 refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
 have hn:=bfZ i
 change d≤63000
 omega
theorem covered(hx:x∈bfB)(ht:126643<x.degree)
  (hj:x 2+2*x 3<bfY (144500-x.degree))(hs:63000-ord x<30000-(x 2+2*x 3)):
  x∈bfP.image toPoint:=by
 have hn:=bfZ (144500-x.degree)
 rw[bfB] at hx
 obtain⟨ha,hw,_⟩:=entry.mp hx
 refine mem_image.mpr ⟨bfN x,bfC.mpr (by omega),?_⟩
 simp only[bfN,toPoint,point]
 rw[adW,ad8]
 rw[adW] at ht ha
 rw[ad8] at hs hw
 have he:vec (x 0) (x 1) (x 2) (x 3)=x:=by
  ext j
  fin_cases j<;>rfl
 refine Eq.trans ?_ he
 congr 1<;>omega
theorem bf1(hx:x∈bfB)(hz:x∉bfP.image toPoint):
  0≤diff x:=by
 have ho:=bfO x
 have hw:=(entry.mp (show x∈entries 144500 63000 63000 by rwa[bfB] at hx)).2.1
 rw[diff,aKV]
 split
 · rename_i hk
   rw[kept] at hk
   obtain⟨_,hg⟩:=mem_filter.mp hk
   rw[bfX]
   split
   · omega
   rename_i ht
   have h:=fun h₁ h₂=>hz (covered hx (by omega) h₁ h₂)
   have hn:=bfZ (144500-x.degree)
   unfold bfR at hg
   have he:=adW x
   simp only[ad8] at h ho hw
   by_cases hj:x 2+2*x 3<bfY (144500-x.degree)
   · have hs:30000-(x 2+2*x 3)≤63000-(x 1+2*x 2+3*x 3):=le_of_not_gt (h hj)
     omega
   omega
 omega
theorem bf2(hi:i<17857)(hj:j<(bfY i))(hd:d<j/2+1)
  (hs:s<(30000-j)):
  (release (26030+i) j s:ℤ)-(aK5 (bfY i) (26030+i) j s:ℤ)≤diff (point i j d s):=by
 obtain⟨ha,hw,hg⟩:=bf3 hi hj hd hs
 have ho:=bfO (point i j d s)
 rw[hw] at ho
 have hj₀:point i j d s 0=81500-i+s+j:=rfl
 rw[hj₀] at ho
 have h₀:point i j d s∈bfB:=auA
  (mem_image.mpr ⟨⟨i,j,d,s⟩,bfC.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
 have hn:=bfZ i
 have hi₀:144500-(144500-i)=i:=by omega
 have hk:point i j d s∈kept↔(bfY i)≤ s+j:=by
  rw[kept,mem_filter,bfR,ha,hg,hi₀]
  exact⟨fun h=>by omega,fun h=>⟨h₀,by omega⟩⟩
 rw[diff,aKV,release,aK5,bfX,hj₀,hg,ha,hi₀,ite_eq_right (by omega:¬144500-i≤126643)]
 by_cases h:(bfY i)≤ s+j
 · rw[ite_eq_left h,ite_eq_left (hk.mpr h)]
   omega
 rw[ite_eq_right h,ite_eq_right (mt hk.mp h)]
 omega
theorem bfJ:
  (29405339901726933349:ℤ)≤ ∑x∈bfB,diff x:=by
 have hh:Set.InjOn toPoint ↑bfP:=fun x hx y hy h=>
  (bfQ hx).symm.trans ((congrArg bfN h).trans (bfQ hy))
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
  auA (fun _ hx hn=>bf1 hx hn))
 rw[sum_image hh]
 refine le_trans ?_ (show(∑i∈range 17857, ∑j∈range (bfY i), ∑d∈range (j/2+1), ∑s∈range (30000-j),diff (point i j d s))≤ ∑z∈bfP,diff (toPoint z) from ?_)
 swap
 · unfold bfP
   simp only[Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
 refine bge.trans (sum_le_sum fun i hi=>sum_le_sum fun j hj=>
  sum_le_sum fun d hd=>sum_le_sum fun s hs=> ?_)
 exact bf2 (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)
theorem bfF:
  29405339901726933349 + ∑x∈kept,bfX x≤cost 144500 63000 63000 107530:=by
 have h:=bfJ
 have hp: ∑x∈bfB,aKV x= ∑x∈kept,bfX x:=by
  have hk:kept⊆bfB:=by rw[kept];exact filter_subset _ _
  rw[←sum_subset hk (f:=aKV) (fun x _ hx=>by rw[aKV,ite_eq_right hx])]
  exact sum_congr rfl fun x hx=>by rw[aKV,ite_eq_left hx]
 rw[show cost 144500 63000 63000 107530= ∑x∈bfB,old x from by rw[bfB];rfl,←hp]
 unfold diff at h
 rw[sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
 omega
end aaa.adI.blI
end
end MidCost
section MidBridge
noncomputable section
namespace aaa.adI.blI
open aaa.adI.bfA (bfV skipped bf9)
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def offset (n : ℕ) := if n ≤ 126643 then 0 else n-(63000-bfY (144500-n))
def tiles:=kept
theorem afH:x∈tiles↔x.degree≤144500∧ord x≤63000 ∧
  x 3≤63000∧bfR x.degree (x 1+x 2+x 3):=by
 rw[tiles,kept,bfB,mem_filter,entry,bfR]
 tauto
def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 asd.fee 63000 63000 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def aav(m:ℕ):= ∑x∈tiles,charge m x
def keys(m:ℕ):=tiles.sigma (fun x=>range (charge m x))
theorem bfU(m:ℕ):(keys m).card=aav m:=by
 simp[keys,card_sigma,aav]
def targets(α:k)(m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys m)=>col α m j.val.1 j.val.2)
instance bfM:Module.Finite k (targets α m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bgc(α:k)(m:ℕ):
  finrank k (targets α m)≤aav m:=by
 rw[targets,←bfU,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem bfT(hx:x∈tiles)(hi:i<charge m x)(α:k):
  col α m x i∈targets α m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem bf6(α:k)(h m:ℕ)(ha:a+b+c+d≤144500)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:bfR (a+b+c+d) (b+c+d)):project α m ((aHr α).raw h a b c d)∈targets α m:=by
 let q:=a+b+c+d
 let i:=offset q
 have hi:i≤a:=by
  unfold i offset q
  unfold bfR at htop
  split<;>omega
 let J:=aHr α
 let U:=(targets α m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[aGV]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (adO α).first _) hv
   change aGg α^m∣ _ at hh
   rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤63000→d≤63000 →
   h<asd.fee 63000 63000 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (aGX ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine bfT (x:=vec (i+a) b c d) (afH.mpr ?_) ?_ α
    · have he':bfR (i+a+b+c+d) (b+c+d):=by
       have:q≤126643∨i=q-(63000-bfY (144500-q)):=by unfold i offset;split<;>omega
       unfold bfR
       rw[heq]
       omega
      have hq:q≤144500:=ha
      rw[adW,ad8]
      exact⟨show i+a+b+c+d≤144500 by omega,hw,hd,he'⟩
    rw[charge,adW]
    change h<asd.fee 63000 63000 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=asd.reduce (h:=h) (a:=a-i) (adO α) hz hs hw hd
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (aGX ..)] at hh
theorem bf7(α:k)(h m:ℕ)(ha:a+b+c+d≤144500)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(aHr α).raw h a b c d)∈targets α m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (bf6 α h m ha hw hd htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:ahI k):Q*cc Polynomial.X*(aHr α).raw h a b c d =
    Q*(aHr α).raw (h+1) a b c d+α•(Q*(aHr α).raw h a b c d):=by
   rw[aG0,aGd,aGg,aGn,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem bf8(α β:k)(m:ℕ)(ha:a+b+c+d≤144500)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=bf7 α 0 m (a:=i) (by omega:i+b+c+d≤144500) hw hd
  (by
   rcases htop with hl|hg
   · exact Or.inl (by omega)
   exact Or.inr (hg.trans (Nat.sub_le_sub_left (bf0
    (show 144500-(a+b+c+d)≤144500-(i+b+c+d) by omega)) 63000)))
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[aHr,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem bfW(α β:k)(m:ℕ)(hx:x∈tiles)(P:Polynomial k):
  aFD α β m (monomial x P)∈targets α m:=by
 obtain⟨ha,hw,hl,htop⟩:=afH.mp hx
 rw[adW] at ha
 rw[ad8] at hw
 rw[adW] at htop
 change project α m (aHn α β (monomial x P))∈_
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val]
 have ht:=bf8 α β m ha hw hl htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
variable{ι:Type}{pin msg:ι→k}
def collect(k:Type)[Field k](d n:ℕ):=
 aG5 k tiles (fun x=>n-d*x.degree)
def bfS(d n:ℕ):= ∑x∈tiles,(n-d*x.degree)
instance bfG:Module.Finite k (collect k d n):=aHg
theorem bfH:collect k d n≤awu k 144500 63000 63000 d n:=by
 intro F hF
 apply aG7.mpr
 intro x hx
 obtain⟨ha,hb⟩:=aG7.mp hF x hx
 rw[tiles,kept,bfB] at ha
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem bcQ(α β:k)(m d n:ℕ):
  (collect k d n).map (aFD α β m)≤targets α m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>bfW α β m (aG7.mp hF x hx).1 _
theorem bfK[Fintype ι](pin msg:ι→k)(m d n:ℕ):
  bfS d n≤Fintype.card ι*aav m+finrank k (aHu pin msg m 144500 63000 63000 d n):=by
 rw[show bfS d n=finrank k (collect k d n) from (aG6 ..).symm]
 refine(aHb (P:=fun i=>Image (pin i) m) (V:=collect k d n)
  (W:=aHu pin msg m 144500 63000 63000 d n) (fun i=>aFD (pin i) (msg i) m)
  (fun G hG he=>aGp.mpr
   ⟨bfH hG,fun i=>aFE.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (bcQ ..)).trans (bgc ..)
/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem bfL(hx:x∈tiles):charge 107530 x≤bfX x:=by
 have h:=afH.mp hx
 unfold bfR at h
 rw[charge,bfX,old,ajE]
 simp only[asd.fee,asd.auT,asd.aaK,offset]
 rw[adW] at h ⊢
 split
 · simp
 omega
theorem aln:aav 107530+29405339901726933349≤cost 144500 63000 63000 107530:=by
 rw[add_comm]
 refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx=>bfL hx)) _) ?_
 exact bfF
theorem bfI[Fintype ι](pin msg:ι→k)(d n:ℕ):
  aFJ 144500 63000 63000 d n+3*aFJ 142598 23527 23527 d n +
   3*aFJ 140580 21536 21536 d n +
   3*aFJ 138418 19412 19412 d n +
   3*aFJ 136067 17118 17118 d n +
   3*aFJ 133453 14592 14592 d n +
   3*aFJ 130435 11720 11720 d n +
   3*aFJ 126643 8225 8225 d n +
   Fintype.card ι*29405339901726933349 ≤
  3*aFJ 144500 23527 23527 d n +
   3*aFJ 142598 21536 21536 d n +
   3*aFJ 140580 19412 19412 d n +
   3*aFJ 138418 17118 17118 d n +
   3*aFJ 136067 14592 14592 d n +
   3*aFJ 133453 11720 11720 d n +
   3*aFJ 130435 8225 8225 d n +
   Fintype.card ι*cost 144500 63000 63000 107530 +
   finrank k (aHu pin msg 107530 144500 63000 63000 d n):=by
 have he:=bfK pin msg 107530 d n
 have hs:=Nat.mul_le_mul_left (Fintype.card ι) aln
 rw[Nat.mul_add] at hs
 have hl0:=bfV (by decide:63000≤142598) (by decide:142598≤144500)
  (by decide:39472+23527+1=63000) d n
 have hl1:=bfV (by decide:63000≤140580) (by decide:140580≤142598)
  (by decide:41463+21536+1=63000) d n
 have hl2:=bfV (by decide:63000≤138418) (by decide:138418≤140580)
  (by decide:43587+19412+1=63000) d n
 have hl3:=bfV (by decide:63000≤136067) (by decide:136067≤138418)
  (by decide:45881+17118+1=63000) d n
 have hl4:=bfV (by decide:63000≤133453) (by decide:133453≤136067)
  (by decide:48407+14592+1=63000) d n
 have hl5:=bfV (by decide:63000≤130435) (by decide:130435≤133453)
  (by decide:51279+11720+1=63000) d n
 have hl6:=bfV (by decide:63000≤126643) (by decide:126643≤130435)
  (by decide:54774+8225+1=63000) d n
 have hx:(∑x∈bfB \ kept,(n-d*x.degree)) +
   bfS d n=aFJ 144500 63000 63000 d n:=by
  have hk:kept⊆bfB:=by rw[kept];exact filter_subset ..
  rw[bfS,tiles,sum_sdiff hk,aFJ,bfB]
 have hu:bfB \ kept⊆skipped 144500 63000 142598 39472 ∪
   skipped 142598 63000 140580 41463 ∪
   skipped 140580 63000 138418 43587 ∪
   skipped 138418 63000 136067 45881 ∪
   skipped 136067 63000 133453 48407 ∪
   skipped 133453 63000 130435 51279 ∪
   skipped 130435 63000 126643 54774:=by
  intro x h
  rw[kept,mem_sdiff,mem_filter] at h
  obtain⟨h,h'⟩:=h
  have hn:¬bfR x.degree (x 1+x 2+x 3):=fun g=>h' ⟨h,g⟩
  rw[bfB,entry] at h
  simp only[mem_union,bf9]
  unfold bfR bfY at hn
  split_ifs at hn<;>omega
 have hh:=sum_le_sum_of_subset_of_nonneg (f:=fun x=>n-d*x.degree)
  hu (fun _ _ _=>Nat.zero_le _)
 have bgb (A B:Finset Shape) (f:Shape→ℕ):
   ∑x∈A ∪ B,f x≤ ∑x∈A,f x + ∑x∈B,f x:=by
  rw[←Finset.sum_union_inter (f:=f) (s₁:=A) (s₂:=B)]
  exact Nat.le_add_right ..
 have hm1:=bgb (skipped 144500 63000 142598 39472)
  (skipped 142598 63000 140580 41463) (fun x=>n-d*x.degree)
 have hm2:=bgb (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463)
  (skipped 140580 63000 138418 43587) (fun x=>n-d*x.degree)
 have hm3:=bgb (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587)
  (skipped 138418 63000 136067 45881) (fun x=>n-d*x.degree)
 have hm4:=bgb (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587 ∪ skipped 138418 63000 136067 45881)
  (skipped 136067 63000 133453 48407) (fun x=>n-d*x.degree)
 have hm5:=bgb (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587 ∪ skipped 138418 63000 136067 45881 ∪ skipped 136067 63000 133453 48407)
  (skipped 133453 63000 130435 51279) (fun x=>n-d*x.degree)
 have hm6:=bgb (skipped 144500 63000 142598 39472 ∪ skipped 142598 63000 140580 41463 ∪ skipped 140580 63000 138418 43587 ∪ skipped 138418 63000 136067 45881 ∪ skipped 136067 63000 133453 48407 ∪ skipped 133453 63000 130435 51279)
  (skipped 130435 63000 126643 54774) (fun x=>n-d*x.degree)
 omega
end aaa.adI.blI
end
end MidBridge
end
section
noncomputable section
namespace aaa.adI.bfz
open Finset
open scoped Classical
variable{i j m n r s t y:ℕ}
/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem bgl(h:r≤4*n):
  (r:ℤ)^2≤8 * ∑s∈range n,((r-4*s:ℕ):ℤ) ∧
  8 * ∑s∈range n,((r-4*s:ℕ):ℤ)≤(r:ℤ)^2+8*r:=by
 induction n generalizing r with
 | zero=>
  have:r=0:=by omega
  simp[this]
 | succ n ih=>
  rw[sum_range_succ']
  have hp (s:ℕ):r-4*(s+1)=r-4-4*s:=by omega
  simp only[hp,mul_zero,tsub_zero]
  obtain⟨h₁,h₂⟩:=ih (r:=r-4) (by omega)
  by_cases hr:4≤r
  · rw[Nat.cast_sub hr] at h₁ h₂
    push_cast at h₁ h₂
    constructor<;>linarith
  have hz:r-4=0:=by omega
  simp only[hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
  interval_cases r<;>norm_num
def release(r j s:ℕ):=r-j-4*s
def aK5(y r j s:ℕ):=if y≤ s+j then r-y-4*(s+j-y) else 0
theorem bgi(hy:y≤1138)(hj:j<y):
  (∑s∈range (1642-j),(aK5 y r j s:ℤ)) =
   ∑s∈range ((1642-j)-(y-j)),((r-y-4*s:ℕ):ℤ):=by
 conv_lhs=>rw[show(1642-j)=y-j+((1642-j)-(y-j)) by omega,sum_range_add]
 rw[sum_eq_zero (f:=fun s=>(aK5 y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
 · refine sum_congr rfl fun s hs=> ?_
   rw[aK5,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
 intro s hs
 rw[mem_range] at hs
 rw[aK5,ite_eq_right (by omega),Nat.cast_zero]
/-- A lower bound for one row, with parity rounded in opposite directions. -/
def aaP(y r j:ℤ):=j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem bgj(hy:y≤1138)(hr:1349≤r)(hr':r≤1996)(hj:j<y):
  aaP y r j≤16 * ∑_d∈range (j/2+1), ∑s∈range (1642-j),
   ((release r j s:ℤ)-(aK5 y r j s:ℤ)):=by
 rw[sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,bgi hy hj]
 obtain⟨h₁,_⟩:=bgl (r:=r-j) (n:=(1642-j)) (by omega)
 obtain⟨_,h₂⟩:=bgl (r:=r-y) (n:=(1642-j)-(y-j)) (by omega)
 unfold aaP release
 have hh:(j:ℤ)≤2*((j/2+1:ℕ):ℤ):=by omega
 have hv:2*((j/2+1:ℕ):ℤ)≤(j:ℤ)+2:=by omega
 have h₃:=mul_le_mul_of_nonneg_left h₁ (show(0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
 have h₄:=mul_le_mul_of_nonneg_left h₂ (show(0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
 have h₅:=mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
 have h₆:=mul_le_mul_of_nonneg_right hv
  (show 0≤((r:ℤ)-y)^2+8*((r:ℤ)-y) by
   have:(0:ℤ)≤(r:ℤ)-y:=by omega
   positivity)
 rw[Nat.cast_sub (show j≤r by omega)] at h₃
 rw[Nat.cast_sub (show y≤r by omega)] at h₄
 linarith only[h₃,h₄,h₅,h₆]
/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def bgh(y r l:ℤ):=
 6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
  (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))
theorem row_sum(y r:ℤ)(l:ℕ):
  12*(∑j∈range l,aaP y r j)=bgh y r l:=by
 induction l with
 | zero=>simp[bgh]
 | succ l ih=>
  rw[sum_range_succ,mul_add,ih,Nat.cast_succ]
  unfold bgh aaP
  ring
def bgf(y r n:ℤ):ℤ:=
 let f:=fun i=>bgh y (r+i) y
 6*n*f 0+3*n*(n-1)*(f 1-f 0)+n*(n-1)*(n-2)*(f 2-2*f 1+f 0)
theorem bgk(r y n:ℕ):
  72*(∑i∈range n, ∑j∈range y,aaP y ((r+i:ℕ):ℤ) j)=bgf y r n:=by
 induction n with
 | zero=>simp[bgf]
 | succ i ih=>
  rw[sum_range_succ,mul_add,ih,show(72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
  unfold bgf bgh
  push_cast
  ring
def bfY(i:ℕ):=if i<185 then 1138 else if i<395 then 932 else 684
theorem bfZ(i:ℕ):bfY i≤1138:=by
 unfold bfY
 split_ifs<;>decide
theorem bf0:Antitone bfY:=by
 intro i j hij
 unfold bfY
 split_ifs<;>omega
def bgg(i:ℕ):= ∑j∈range (bfY i),aaP (bfY i) ((1349+i:ℕ):ℤ) j
theorem amv:16*8812806547418≤ ∑i∈range 647,bgg i:=by
 rw[show 647=185+(210+252) by decide,sum_range_add,sum_range_add]
 have h₀:=bgk 1349 1138 185
 have h₁:=bgk 1534 932 210
 have h₂:=bgk 1744 684 252
 have g₀: ∑i∈range 185,bgg i =
   ∑i∈range 185, ∑j∈range 1138,aaP 1138 ((1349+i:ℕ):ℤ) j:=by
  refine sum_congr rfl fun i hi=> ?_
  have hh:bfY i=1138:=ite_eq_left (mem_range.mp hi)
  rw[bgg,hh]
  rfl
 have g₁: ∑i∈range 210,bgg (185+i) =
   ∑i∈range 210, ∑j∈range 932,aaP 932 ((1534+i:ℕ):ℤ) j:=by
  refine sum_congr rfl fun i hi=> ?_
  have hh:bfY (185+i)=932:=by
   rw[mem_range] at hi
   unfold bfY
   split_ifs<;>omega
  rw[bgg,hh,show 1349+(185+i)=1534+i by omega]
  rfl
 have g₂: ∑i∈range 252,bgg (185+(210+i)) =
   ∑i∈range 252, ∑j∈range 684,aaP 684 ((1744+i:ℕ):ℤ) j:=by
  refine sum_congr rfl fun i hi=> ?_
  have hh:bfY (185+(210+i))=684:=by unfold bfY;split_ifs<;>omega
  rw[bgg,hh,show 1349+(185+(210+i))=1744+i by omega]
  rfl
 rw[g₀,g₁,g₂]
 have ht:72*(16*8812806547418:ℤ) ≤
   bgf 1138 1349 185+bgf 932 1534 210+bgf 684 1744 252:=by
  decide+kernel
 refine le_of_mul_le_mul_left ?_ (by decide:(0:ℤ)<72)
 norm_num only[Nat.cast_ofNat] at h₀ h₁ h₂
 rw[mul_add,mul_add,h₀,h₁,h₂,←add_assoc]
 exact ht
theorem bge:
  (8812806547418:ℤ) ≤
   ∑i∈range 647, ∑j∈range (bfY i), ∑_d∈range (j/2+1), ∑s∈range (1642-j),
    ((release (1349+i) j s:ℤ)-(aK5 (bfY i) (1349+i) j s:ℤ)):=by
 have hh:=amv
 unfold bgg at hh
 have h:=sum_le_sum (s:=range 647) (fun i hi=>
  sum_le_sum (s:=range (bfY i)) (fun j hj=>bgj (r:=1349+i) (bfZ i)
   (by omega) (by rw[mem_range] at hi;omega) (mem_range.mp hj)))
 simp only[←Finset.mul_sum] at h
 exact le_of_mul_le_mul_left (hh.trans h) (by decide:(0:ℤ)<16)
end aaa.adI.bfz
end
end
section
section BriefCost
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.bfz
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
@[irreducible] def bfB:=entries 7619 3284 3284
def bfR(n g:ℕ):=n≤6972∨g≤3284-bfY (7619-n)
@[irreducible] def kept:=bfB.filter fun x=>bfR x.degree (x 1+x 2+x 3)
def old(x:Shape):=ajE 3284 3284 5684 x
def bfX(x:Shape):=
 if x.degree≤6972 then old x else
 max (old x) (5684-(x 0+3*(3284-bfY (7619-x.degree)-(x 1+x 2+x 3))))
def aKV(x:Shape):=if x∈kept then bfX x else 0
def diff(x:Shape):ℤ:=(old x:ℤ)-(aKV x:ℤ)
theorem bfO(x:Shape):5684-(x 0+3*(3284-ord x))≤old x:=by
 rw[ad8,old,ajE,asd.fee,asd.auT,asd.aaK,asd.limit]
 exact Nat.sub_le_sub_left (Nat.add_le_add_left
  (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _
abbrev Tag:=Σ _i:ℕ,Σ _j:ℕ,ℕ×ℕ
@[irreducible] def bfP:Finset Tag:=
 (range 647).sigma fun i=>(range (bfY i)).sigma fun j=>
  range (j/2+1) ×ˢ range (1642-j)
def point(i j d s:ℕ):Shape:=
 vec (4335-i+s+j) (3284-s-2*j+d) (j-2*d) d
def toPoint(z:Tag):=point z.1 z.2.1 z.2.2.1 z.2.2.2
def bfN(x:Shape):Tag:=
 ⟨7619-x.degree,x 2+2*x 3,x 3,3284-ord x⟩
theorem bfC:⟨i,j,d,s⟩∈bfP↔
  i<647∧j<(bfY i)∧d<j/2+1∧s<(1642-j):=by
 unfold bfP
 simp only[mem_sigma,mem_product,mem_range]
theorem bf3(hi:i<647)(hj:j<(bfY i))(hd:d<j/2+1)
  (hs:s<(1642-j)):
  (point i j d s).degree=7619-i∧ord (point i j d s)=3284-s ∧
  point i j d s 1+point i j d s 2+point i j d s 3=3284-s-j:=by
 have hn:=bfZ i
 rw[adW,ad8]
 change 4335-i+s+j+(3284-s-2*j+d)+(j-2*d)+d=7619-i ∧
  3284-s-2*j+d+2*(j-2*d)+3*d=3284-s ∧
  3284-s-2*j+d+(j-2*d)+d=3284-s-j
 omega
theorem bfQ{z:Tag}(hz:z∈bfP):bfN (toPoint z)=z:=by
 rcases z with ⟨i,j,d,s⟩
 obtain⟨hi,hj,hd,hs⟩:=bfC.mp hz
 obtain⟨ha,hw,_⟩:=bf3 hi hj hd hs
 change bfN (point i j d s)=_
 have hn:=bfZ i
 rw[bfN,ha,hw]
 change (⟨7619-(7619-i),j-2*d+2*d,d,3284-(3284-s)⟩:Tag)=_
 rw[show 7619-(7619-i)=i by omega,show j-2*d+2*d=j by omega,
  show 3284-(3284-s)=s by omega]
theorem auA:bfP.image toPoint⊆bfB:=by
 intro x hx
 obtain⟨⟨i,j,d,s⟩,hz,rfl⟩:=mem_image.mp hx
 obtain⟨hi,hj,hd,hs⟩:=bfC.mp hz
 obtain⟨ha,hw,_⟩:=bf3 hi hj hd hs
 rw[bfB]
 refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
 have hn:=bfZ i
 change d≤3284
 omega
theorem covered(hx:x∈bfB)(ht:6972<x.degree)
  (hj:x 2+2*x 3<bfY (7619-x.degree))(hs:3284-ord x<1642-(x 2+2*x 3)):
  x∈bfP.image toPoint:=by
 have hn:=bfZ (7619-x.degree)
 rw[bfB] at hx
 obtain⟨ha,hw,_⟩:=entry.mp hx
 refine mem_image.mpr ⟨bfN x,bfC.mpr (by omega),?_⟩
 simp only[bfN,toPoint,point]
 rw[adW,ad8]
 rw[adW] at ht ha
 rw[ad8] at hs hw
 have he:vec (x 0) (x 1) (x 2) (x 3)=x:=by
  ext j
  fin_cases j<;>rfl
 refine Eq.trans ?_ he
 congr 1<;>omega
theorem bf1(hx:x∈bfB)(hz:x∉bfP.image toPoint):
  0≤diff x:=by
 have ho:=bfO x
 have hw:=(entry.mp (show x∈entries 7619 3284 3284 by rwa[bfB] at hx)).2.1
 rw[diff,aKV]
 split
 · rename_i hk
   rw[kept] at hk
   obtain⟨_,hg⟩:=mem_filter.mp hk
   rw[bfX]
   split
   · omega
   rename_i ht
   have h:=fun h₁ h₂=>hz (covered hx (by omega) h₁ h₂)
   have hn:=bfZ (7619-x.degree)
   unfold bfR at hg
   have he:=adW x
   simp only[ad8] at h ho hw
   by_cases hj:x 2+2*x 3<bfY (7619-x.degree)
   · have hs:1642-(x 2+2*x 3)≤3284-(x 1+2*x 2+3*x 3):=le_of_not_gt (h hj)
     omega
   omega
 omega
theorem bf2(hi:i<647)(hj:j<(bfY i))(hd:d<j/2+1)
  (hs:s<(1642-j)):
  (release (1349+i) j s:ℤ)-(aK5 (bfY i) (1349+i) j s:ℤ)≤diff (point i j d s):=by
 obtain⟨ha,hw,hg⟩:=bf3 hi hj hd hs
 have ho:=bfO (point i j d s)
 rw[hw] at ho
 have hj₀:point i j d s 0=4335-i+s+j:=rfl
 rw[hj₀] at ho
 have h₀:point i j d s∈bfB:=auA
  (mem_image.mpr ⟨⟨i,j,d,s⟩,bfC.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
 have hn:=bfZ i
 have hi₀:7619-(7619-i)=i:=by omega
 have hk:point i j d s∈kept↔(bfY i)≤ s+j:=by
  rw[kept,mem_filter,bfR,ha,hg,hi₀]
  exact⟨fun h=>by omega,fun h=>⟨h₀,by omega⟩⟩
 rw[diff,aKV,release,aK5,bfX,hj₀,hg,ha,hi₀,ite_eq_right (by omega:¬7619-i≤6972)]
 by_cases h:(bfY i)≤ s+j
 · rw[ite_eq_left h,ite_eq_left (hk.mpr h)]
   omega
 rw[ite_eq_right h,ite_eq_right (mt hk.mp h)]
 omega
theorem bfJ:
  (8812806547418:ℤ)≤ ∑x∈bfB,diff x:=by
 have hh:Set.InjOn toPoint ↑bfP:=fun x hx y hy h=>
  (bfQ hx).symm.trans ((congrArg bfN h).trans (bfQ hy))
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
  auA (fun _ hx hn=>bf1 hx hn))
 rw[sum_image hh]
 refine le_trans ?_ (show(∑i∈range 647, ∑j∈range (bfY i), ∑d∈range (j/2+1), ∑s∈range (1642-j),diff (point i j d s))≤ ∑z∈bfP,diff (toPoint z) from ?_)
 swap
 · unfold bfP
   simp only[Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
 refine bge.trans (sum_le_sum fun i hi=>sum_le_sum fun j hj=>
  sum_le_sum fun d hd=>sum_le_sum fun s hs=> ?_)
 exact bf2 (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)
theorem bfF:
  8812806547418 + ∑x∈kept,bfX x≤cost 7619 3284 3284 5684:=by
 have h:=bfJ
 have hp: ∑x∈bfB,aKV x= ∑x∈kept,bfX x:=by
  have hk:kept⊆bfB:=by rw[kept];exact filter_subset _ _
  rw[←sum_subset hk (f:=aKV) (fun x _ hx=>by rw[aKV,ite_eq_right hx])]
  exact sum_congr rfl fun x hx=>by rw[aKV,ite_eq_left hx]
 rw[show cost 7619 3284 3284 5684= ∑x∈bfB,old x from by rw[bfB];rfl,←hp]
 unfold diff at h
 rw[sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
 omega
end aaa.adI.bfz
end
end BriefCost
section BriefBridge
noncomputable section
namespace aaa.adI.bfz
open aaa.adI.bfA (bfV skipped bf9)
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def offset (n : ℕ) := if n ≤ 6972 then 0 else n-(3284-bfY (7619-n))
def tiles:=kept
theorem afH:x∈tiles↔x.degree≤7619∧ord x≤3284 ∧
  x 3≤3284∧bfR x.degree (x 1+x 2+x 3):=by
 rw[tiles,kept,bfB,mem_filter,entry,bfR]
 tauto
def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 asd.fee 3284 3284 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def aav(m:ℕ):= ∑x∈tiles,charge m x
def keys(m:ℕ):=tiles.sigma (fun x=>range (charge m x))
theorem bfU(m:ℕ):(keys m).card=aav m:=by
 simp[keys,card_sigma,aav]
def targets(α:k)(m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys m)=>col α m j.val.1 j.val.2)
instance bfM:Module.Finite k (targets α m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bgc(α:k)(m:ℕ):
  finrank k (targets α m)≤aav m:=by
 rw[targets,←bfU,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem bfT(hx:x∈tiles)(hi:i<charge m x)(α:k):
  col α m x i∈targets α m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem bf6(α:k)(h m:ℕ)(ha:a+b+c+d≤7619)(hw:b+2*c+3*d≤3284)
  (hd:d≤3284)(htop:bfR (a+b+c+d) (b+c+d)):project α m ((aHr α).raw h a b c d)∈targets α m:=by
 let q:=a+b+c+d
 let i:=offset q
 have hi:i≤a:=by
  unfold i offset q
  unfold bfR at htop
  split<;>omega
 let J:=aHr α
 let U:=(targets α m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[aGV]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (adO α).first _) hv
   change aGg α^m∣ _ at hh
   rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤3284→d≤3284 →
   h<asd.fee 3284 3284 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (aGX ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine bfT (x:=vec (i+a) b c d) (afH.mpr ?_) ?_ α
    · have he':bfR (i+a+b+c+d) (b+c+d):=by
       have:q≤6972∨i=q-(3284-bfY (7619-q)):=by unfold i offset;split<;>omega
       unfold bfR
       rw[heq]
       omega
      have hq:q≤7619:=ha
      rw[adW,ad8]
      exact⟨show i+a+b+c+d≤7619 by omega,hw,hd,he'⟩
    rw[charge,adW]
    change h<asd.fee 3284 3284 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=asd.reduce (h:=h) (a:=a-i) (adO α) hz hs hw hd
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (aGX ..)] at hh
theorem bf7(α:k)(h m:ℕ)(ha:a+b+c+d≤7619)(hw:b+2*c+3*d≤3284)
  (hd:d≤3284)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(aHr α).raw h a b c d)∈targets α m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (bf6 α h m ha hw hd htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:ahI k):Q*cc Polynomial.X*(aHr α).raw h a b c d =
    Q*(aHr α).raw (h+1) a b c d+α•(Q*(aHr α).raw h a b c d):=by
   rw[aG0,aGd,aGg,aGn,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem bf8(α β:k)(m:ℕ)(ha:a+b+c+d≤7619)(hw:b+2*c+3*d≤3284)
  (hd:d≤3284)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=bf7 α 0 m (a:=i) (by omega:i+b+c+d≤7619) hw hd
  (by
   rcases htop with hl|hg
   · exact Or.inl (by omega)
   exact Or.inr (hg.trans (Nat.sub_le_sub_left (bf0
    (show 7619-(a+b+c+d)≤7619-(i+b+c+d) by omega)) 3284)))
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[aHr,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem bfW(α β:k)(m:ℕ)(hx:x∈tiles)(P:Polynomial k):
  aFD α β m (monomial x P)∈targets α m:=by
 obtain⟨ha,hw,hl,htop⟩:=afH.mp hx
 rw[adW] at ha
 rw[ad8] at hw
 rw[adW] at htop
 change project α m (aHn α β (monomial x P))∈_
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val]
 have ht:=bf8 α β m ha hw hl htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
variable{ι:Type}{pin msg:ι→k}
def collect(k:Type)[Field k](d n:ℕ):=
 aG5 k tiles (fun x=>n-d*x.degree)
def bfS(d n:ℕ):= ∑x∈tiles,(n-d*x.degree)
instance bfG:Module.Finite k (collect k d n):=aHg
theorem bfH:collect k d n≤awu k 7619 3284 3284 d n:=by
 intro F hF
 apply aG7.mpr
 intro x hx
 obtain⟨ha,hb⟩:=aG7.mp hF x hx
 rw[tiles,kept,bfB] at ha
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem bcQ(α β:k)(m d n:ℕ):
  (collect k d n).map (aFD α β m)≤targets α m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>bfW α β m (aG7.mp hF x hx).1 _
theorem bfK[Fintype ι](pin msg:ι→k)(m d n:ℕ):
  bfS d n≤Fintype.card ι*aav m+finrank k (aHu pin msg m 7619 3284 3284 d n):=by
 rw[show bfS d n=finrank k (collect k d n) from (aG6 ..).symm]
 refine(aHb (P:=fun i=>Image (pin i) m) (V:=collect k d n)
  (W:=aHu pin msg m 7619 3284 3284 d n) (fun i=>aFD (pin i) (msg i) m)
  (fun G hG he=>aGp.mpr
   ⟨bfH hG,fun i=>aFE.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (bcQ ..)).trans (bgc ..)
/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem bfL(hx:x∈tiles):charge 5684 x≤bfX x:=by
 have h:=afH.mp hx
 unfold bfR at h
 rw[charge,bfX,old,ajE]
 simp only[asd.fee,asd.auT,asd.aaK,offset]
 rw[adW] at h ⊢
 split
 · simp
 omega
theorem aln:aav 5684+8812806547418≤cost 7619 3284 3284 5684:=by
 rw[add_comm]
 refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx=>bfL hx)) _) ?_
 exact bfF
theorem bfI[Fintype ι](pin msg:ι→k)(d n:ℕ):
  aFJ 7619 3284 3284 d n+3*aFJ 7434 1137 1137 d n +
   3*aFJ 7224 931 931 d n +
   3*aFJ 6972 683 683 d n +
   Fintype.card ι*8812806547418 ≤
  3*aFJ 7619 1137 1137 d n +
   3*aFJ 7434 931 931 d n +
   3*aFJ 7224 683 683 d n +
   Fintype.card ι*cost 7619 3284 3284 5684 +
   finrank k (aHu pin msg 5684 7619 3284 3284 d n):=by
 have he:=bfK pin msg 5684 d n
 have hs:=Nat.mul_le_mul_left (Fintype.card ι) aln
 rw[Nat.mul_add] at hs
 have hl0:=bfV (by decide:3284≤7434) (by decide:7434≤7619)
  (by decide:2146+1137+1=3284) d n
 have hl1:=bfV (by decide:3284≤7224) (by decide:7224≤7434)
  (by decide:2352+931+1=3284) d n
 have hl2:=bfV (by decide:3284≤6972) (by decide:6972≤7224)
  (by decide:2600+683+1=3284) d n
 have hx:(∑x∈bfB \ kept,(n-d*x.degree)) +
   bfS d n=aFJ 7619 3284 3284 d n:=by
  have hk:kept⊆bfB:=by rw[kept];exact filter_subset ..
  rw[bfS,tiles,sum_sdiff hk,aFJ,bfB]
 have hu:bfB \ kept⊆skipped 7619 3284 7434 2146 ∪
   skipped 7434 3284 7224 2352 ∪ skipped 7224 3284 6972 2600:=by
  intro x h
  rw[kept,mem_sdiff,mem_filter] at h
  obtain⟨h,h'⟩:=h
  have hn:¬bfR x.degree (x 1+x 2+x 3):=fun g=>h' ⟨h,g⟩
  rw[bfB,entry] at h
  simp only[mem_union,bf9]
  unfold bfR bfY at hn
  split_ifs at hn<;>omega
 have hh:=sum_le_sum_of_subset_of_nonneg (f:=fun x=>n-d*x.degree)
  hu (fun _ _ _=>Nat.zero_le _)
 have bgb (A B:Finset Shape) (f:Shape→ℕ):
   ∑x∈A ∪ B,f x≤ ∑x∈A,f x + ∑x∈B,f x:=by
  rw[←Finset.sum_union_inter (f:=f) (s₁:=A) (s₂:=B)]
  exact Nat.le_add_right ..
 have hm:=bgb (skipped 7619 3284 7434 2146 ∪ skipped 7434 3284 7224 2352)
  (skipped 7224 3284 6972 2600) (fun x=>n-d*x.degree)
 have hm':=bgb (skipped 7619 3284 7434 2146)
  (skipped 7434 3284 7224 2352) (fun x=>n-d*x.degree)
 omega
end aaa.adI.bfz
end
end BriefBridge
section BriefTable
namespace aaa.adI.bfz
open aaa.Biv
theorem bfE:
  3*aFJ 7619 1137 1137 131961 (5684*178276) +
   3*aFJ 7434 931 931 131961 (5684*178276) +
   3*aFJ 7224 683 683 131961 (5684*178276) +
    262144*cost 7619 3284 3284 5684+16255233345608229130 ≤
  aFJ 7619 3284 3284 131961 (5684*178276) +
    3*aFJ 7434 1137 1137 131961 (5684*178276) +
   3*aFJ 7224 931 931 131961 (5684*178276) +
   3*aFJ 6972 683 683 131961 (5684*178276) +
    262144*8812806547418:=by
 rewrite [aGU,aGl Dp Dp,
  aGl Dp Dp,
  aGl Dp Dp,
  aGl Dp Dp,
  aGl Dp Dp,
  aGl Dp Dp,aGl Dp Dp]
 decide+kernel
theorem bfD:
  3*aFJ 7619 1137 1137 131961 (5684*178276) +
   3*aFJ 7434 931 931 131961 (5684*178276) +
   3*aFJ 7224 683 683 131961 (5684*178276) +
    262144*cost 7619 3284 3284 5684+16255233345608229130 ≤
  aFJ 7619 3284 3284 131961 (5684*178276) +
    3*aFJ 7434 1137 1137 131961 (5684*178276) +
   3*aFJ 7224 931 931 131961 (5684*178276) +
   3*aFJ 6972 683 683 131961 (5684*178276) +
    262144*8812806547418:=by
 rewrite [aGU,aGl Dp Dp,
  aGl Dp Dp,
  aGl Dp Dp,
  aGl Dp Dp,
  aGl Dp Dp,
  aGl Dp Dp,aGl Dp Dp]
 decide+kernel
end aaa.adI.bfz
end BriefTable
section BriefVault
noncomputable section
namespace aaa.adI.bfz
open Module
private theorem bga{x y u v p q:ℕ}
  (ha:u+v+p≤x+y)(hb:x+y≤u+v+q):p≤q:=
 Nat.le_of_add_le_add_left (ha.trans hb)
theorem bf5{k ι:Type} [Field k][Fintype ι]
  (pin msg:ι→k)(hc:Fintype.card ι=262144):
  16255233345608229130≤finrank k (aHu pin msg 5684 7619 3284 3284 131961 (5684*178276)):=by
 have h:=bfI pin msg 131961 (5684*178276)
 rw[hc] at h
 exact bga bfE h
theorem bf4{k ι:Type} [Field k][Fintype ι]
  (pin msg:ι→k)(hc:Fintype.card ι=262144):
  16255233345608229130≤finrank k (aHu pin msg 5684 7619 3284 3284 131961 (5684*178276)):=by
 have h:=bfI pin msg 131961 (5684*178276)
 rw[hc] at h
 exact bga bfD h
end aaa.adI.bfz
end
end BriefVault
end
section
noncomputable section
namespace aaa.adI.bfA
open Finset
open scoped Classical
variable{i j m n r s t y:ℕ}
/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem bgl(h:r≤4*n):
  (r:ℤ)^2≤8 * ∑s∈range n,((r-4*s:ℕ):ℤ) ∧
  8 * ∑s∈range n,((r-4*s:ℕ):ℤ)≤(r:ℤ)^2+8*r:=by
 induction n generalizing r with
 | zero=>
  have:r=0:=by omega
  simp[this]
 | succ n ih=>
  rw[sum_range_succ']
  have hp (s:ℕ):r-4*(s+1)=r-4-4*s:=by omega
  simp only[hp,mul_zero,tsub_zero]
  obtain⟨h₁,h₂⟩:=ih (r:=r-4) (by omega)
  by_cases hr:4≤r
  · rw[Nat.cast_sub hr] at h₁ h₂
    push_cast at h₁ h₂
    constructor<;>linarith
  have hz:r-4=0:=by omega
  simp only[hz,zero_tsub,Nat.cast_zero,sum_const_zero,zero_add]
  interval_cases r<;>norm_num
def release(r j s:ℕ):=r-j-4*s
def aK5(y r j s:ℕ):=if y≤ s+j then r-y-4*(s+j-y) else 0
theorem bgi(hy:y≤23000)(hj:j<y):
  (∑s∈range (30000-j),(aK5 y r j s:ℤ)) =
   ∑s∈range ((30000-j)-(y-j)),((r-y-4*s:ℕ):ℤ):=by
 conv_lhs=>rw[show(30000-j)=y-j+((30000-j)-(y-j)) by omega,sum_range_add]
 rw[sum_eq_zero (f:=fun s=>(aK5 y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
 · refine sum_congr rfl fun s hs=> ?_
   rw[aK5,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
 intro s hs
 rw[mem_range] at hs
 rw[aK5,ite_eq_right (by omega),Nat.cast_zero]
/-- A lower bound for one row, with parity rounded in opposite directions. -/
def aaP(y r j:ℤ):=j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem bgj(hy:y≤23000)(hr:26030≤r)(hr':r≤41000)(hj:j<y):
  aaP y r j≤16 * ∑_d∈range (j/2+1), ∑s∈range (30000-j),
   ((release r j s:ℤ)-(aK5 y r j s:ℤ)):=by
 rw[sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,bgi hy hj]
 obtain⟨h₁,_⟩:=bgl (r:=r-j) (n:=(30000-j)) (by omega)
 obtain⟨_,h₂⟩:=bgl (r:=r-y) (n:=(30000-j)-(y-j)) (by omega)
 unfold aaP release
 have hh:(j:ℤ)≤2*((j/2+1:ℕ):ℤ):=by omega
 have hv:2*((j/2+1:ℕ):ℤ)≤(j:ℤ)+2:=by omega
 have h₃:=mul_le_mul_of_nonneg_left h₁ (show(0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
 have h₄:=mul_le_mul_of_nonneg_left h₂ (show(0:ℤ)≤2*((j/2+1:ℕ):ℤ) by omega)
 have h₅:=mul_le_mul_of_nonneg_right hh (sq_nonneg ((r:ℤ)-j))
 have h₆:=mul_le_mul_of_nonneg_right hv
  (show 0≤((r:ℤ)-y)^2+8*((r:ℤ)-y) by
   have:(0:ℤ)≤(r:ℤ)-y:=by omega
   positivity)
 rw[Nat.cast_sub (show j≤r by omega)] at h₃
 rw[Nat.cast_sub (show y≤r by omega)] at h₄
 linarith only[h₃,h₄,h₅,h₆]
/-- Summing the cubic in the pair weight and then the quadratic in height. -/
def bgh(y r l:ℤ):=
 6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
  (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))
theorem row_sum(y r:ℤ)(l:ℕ):
  12*(∑j∈range l,aaP y r j)=bgh y r l:=by
 induction l with
 | zero=>simp[bgh]
 | succ l ih=>
  rw[sum_range_succ,mul_add,ih,Nat.cast_succ]
  unfold bgh aaP
  ring
def bgf(y r n:ℤ):ℤ:=
 let f:=fun i=>bgh y (r+i) y
 6*n*f 0+3*n*(n-1)*(f 1-f 0)+n*(n-1)*(n-2)*(f 2-2*f 1+f 0)
theorem bgk(r y n:ℕ):
  72*(∑i∈range n, ∑j∈range y,aaP y ((r+i:ℕ):ℤ) j)=bgf y r n:=by
 induction n with
 | zero=>simp[bgf]
 | succ i ih=>
  rw[sum_range_succ,mul_add,ih,show(72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
  unfold bgf bgh
  push_cast
  ring
def bfY(i:ℕ):=if i<4085 then 22368 else if i<8823 then 17886 else 12415
theorem bfZ(i:ℕ):bfY i≤23000:=by
 unfold bfY
 split_ifs<;>decide
theorem bf0:Antitone bfY:=by
 intro i j hij
 unfold bfY
 split_ifs<;>omega
def bgg(i:ℕ):= ∑j∈range (bfY i),aaP (bfY i) ((26030+i:ℕ):ℤ) j
theorem amv:16*28345171074405416078≤ ∑i∈range 14833,bgg i:=by
 rw[show 14833=4085+(4738+6010) by decide,sum_range_add,sum_range_add]
 have h₀:=bgk 26030 22368 4085
 have h₁:=bgk 30115 17886 4738
 have h₂:=bgk 34853 12415 6010
 have g₀: ∑i∈range 4085,bgg i =
   ∑i∈range 4085, ∑j∈range 22368,aaP 22368 ((26030+i:ℕ):ℤ) j:=by
  refine sum_congr rfl fun i hi=> ?_
  have hh:bfY i=22368:=ite_eq_left (mem_range.mp hi)
  rw[bgg,hh]
  rfl
 have g₁: ∑i∈range 4738,bgg (4085+i) =
   ∑i∈range 4738, ∑j∈range 17886,aaP 17886 ((30115+i:ℕ):ℤ) j:=by
  refine sum_congr rfl fun i hi=> ?_
  have hh:bfY (4085+i)=17886:=by
   rw[mem_range] at hi
   unfold bfY
   split_ifs<;>omega
  rw[bgg,hh,show 26030+(4085+i)=30115+i by omega]
  rfl
 have g₂: ∑i∈range 6010,bgg (4085+(4738+i)) =
   ∑i∈range 6010, ∑j∈range 12415,aaP 12415 ((34853+i:ℕ):ℤ) j:=by
  refine sum_congr rfl fun i hi=> ?_
  have hh:bfY (4085+(4738+i))=12415:=by unfold bfY;split_ifs<;>omega
  rw[bgg,hh,show 26030+(4085+(4738+i))=34853+i by omega]
  rfl
 rw[g₀,g₁,g₂]
 have ht:72*(16*28345171074405416078:ℤ) ≤
   bgf 22368 26030 4085+bgf 17886 30115 4738+bgf 12415 34853 6010:=by
  decide+kernel
 refine le_of_mul_le_mul_left ?_ (by decide:(0:ℤ)<72)
 norm_num only[Nat.cast_ofNat] at h₀ h₁ h₂
 rw[mul_add,mul_add,h₀,h₁,h₂,←add_assoc]
 exact ht
theorem bge:
  (28345171074405416078:ℤ) ≤
   ∑i∈range 14833, ∑j∈range (bfY i), ∑_d∈range (j/2+1), ∑s∈range (30000-j),
    ((release (26030+i) j s:ℤ)-(aK5 (bfY i) (26030+i) j s:ℤ)):=by
 have hh:=amv
 unfold bgg at hh
 have h:=sum_le_sum (s:=range 14833) (fun i hi=>
  sum_le_sum (s:=range (bfY i)) (fun j hj=>bgj (r:=26030+i) (bfZ i)
   (by omega) (by rw[mem_range] at hi;omega) (mem_range.mp hj)))
 simp only[←Finset.mul_sum] at h
 exact le_of_mul_le_mul_left (hh.trans h) (by decide:(0:ℤ)<16)
end aaa.adI.bfA
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.bfA
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
@[irreducible] def bfB:=entries 144500 63000 63000
def bfR(n g:ℕ):=n≤129667∨g≤63000-bfY (144500-n)
@[irreducible] def kept:=bfB.filter fun x=>bfR x.degree (x 1+x 2+x 3)
def old(x:Shape):=ajE 63000 63000 107530 x
def bfX(x:Shape):=
 if x.degree≤129667 then old x else
 max (old x) (107530-(x 0+3*(63000-bfY (144500-x.degree)-(x 1+x 2+x 3))))
def aKV(x:Shape):=if x∈kept then bfX x else 0
def diff(x:Shape):ℤ:=(old x:ℤ)-(aKV x:ℤ)
theorem bfO(x:Shape):107530-(x 0+3*(63000-ord x))≤old x:=by
 rw[ad8,old,ajE,asd.fee,asd.auT,asd.aaK,asd.limit]
 exact Nat.sub_le_sub_left (Nat.add_le_add_left
  (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _
abbrev Tag:=Σ _i:ℕ,Σ _j:ℕ,ℕ×ℕ
@[irreducible] def bfP:Finset Tag:=
 (range 14833).sigma fun i=>(range (bfY i)).sigma fun j=>
  range (j/2+1) ×ˢ range (30000-j)
def point(i j d s:ℕ):Shape:=
 vec (81500-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint(z:Tag):=point z.1 z.2.1 z.2.2.1 z.2.2.2
def bfN(x:Shape):Tag:=
 ⟨144500-x.degree,x 2+2*x 3,x 3,63000-ord x⟩
theorem bfC:⟨i,j,d,s⟩∈bfP↔
  i<14833∧j<(bfY i)∧d<j/2+1∧s<(30000-j):=by
 unfold bfP
 simp only[mem_sigma,mem_product,mem_range]
theorem bf3(hi:i<14833)(hj:j<(bfY i))(hd:d<j/2+1)
  (hs:s<(30000-j)):
  (point i j d s).degree=144500-i∧ord (point i j d s)=63000-s ∧
  point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j:=by
 have hn:=bfZ i
 rw[adW,ad8]
 change 81500-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=144500-i ∧
  63000-s-2*j+d+2*(j-2*d)+3*d=63000-s ∧
  63000-s-2*j+d+(j-2*d)+d=63000-s-j
 omega
theorem bfQ{z:Tag}(hz:z∈bfP):bfN (toPoint z)=z:=by
 rcases z with ⟨i,j,d,s⟩
 obtain⟨hi,hj,hd,hs⟩:=bfC.mp hz
 obtain⟨ha,hw,_⟩:=bf3 hi hj hd hs
 change bfN (point i j d s)=_
 have hn:=bfZ i
 rw[bfN,ha,hw]
 change (⟨144500-(144500-i),j-2*d+2*d,d,63000-(63000-s)⟩:Tag)=_
 rw[show 144500-(144500-i)=i by omega,show j-2*d+2*d=j by omega,
  show 63000-(63000-s)=s by omega]
theorem auA:bfP.image toPoint⊆bfB:=by
 intro x hx
 obtain⟨⟨i,j,d,s⟩,hz,rfl⟩:=mem_image.mp hx
 obtain⟨hi,hj,hd,hs⟩:=bfC.mp hz
 obtain⟨ha,hw,_⟩:=bf3 hi hj hd hs
 rw[bfB]
 refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
 have hn:=bfZ i
 change d≤63000
 omega
theorem covered(hx:x∈bfB)(ht:129667<x.degree)
  (hj:x 2+2*x 3<bfY (144500-x.degree))(hs:63000-ord x<30000-(x 2+2*x 3)):
  x∈bfP.image toPoint:=by
 have hn:=bfZ (144500-x.degree)
 rw[bfB] at hx
 obtain⟨ha,hw,_⟩:=entry.mp hx
 refine mem_image.mpr ⟨bfN x,bfC.mpr (by omega),?_⟩
 simp only[bfN,toPoint,point]
 rw[adW,ad8]
 rw[adW] at ht ha
 rw[ad8] at hs hw
 have he:vec (x 0) (x 1) (x 2) (x 3)=x:=by
  ext j
  fin_cases j<;>rfl
 refine Eq.trans ?_ he
 congr 1<;>omega
theorem bf1(hx:x∈bfB)(hz:x∉bfP.image toPoint):
  0≤diff x:=by
 have ho:=bfO x
 have hw:=(entry.mp (show x∈entries 144500 63000 63000 by rwa[bfB] at hx)).2.1
 rw[diff,aKV]
 split
 · rename_i hk
   rw[kept] at hk
   obtain⟨_,hg⟩:=mem_filter.mp hk
   rw[bfX]
   split
   · omega
   rename_i ht
   have h:=fun h₁ h₂=>hz (covered hx (by omega) h₁ h₂)
   have hn:=bfZ (144500-x.degree)
   unfold bfR at hg
   have he:=adW x
   simp only[ad8] at h ho hw
   by_cases hj:x 2+2*x 3<bfY (144500-x.degree)
   · have hs:30000-(x 2+2*x 3)≤63000-(x 1+2*x 2+3*x 3):=le_of_not_gt (h hj)
     omega
   omega
 omega
theorem bf2(hi:i<14833)(hj:j<(bfY i))(hd:d<j/2+1)
  (hs:s<(30000-j)):
  (release (26030+i) j s:ℤ)-(aK5 (bfY i) (26030+i) j s:ℤ)≤diff (point i j d s):=by
 obtain⟨ha,hw,hg⟩:=bf3 hi hj hd hs
 have ho:=bfO (point i j d s)
 rw[hw] at ho
 have hj₀:point i j d s 0=81500-i+s+j:=rfl
 rw[hj₀] at ho
 have h₀:point i j d s∈bfB:=auA
  (mem_image.mpr ⟨⟨i,j,d,s⟩,bfC.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
 have hn:=bfZ i
 have hi₀:144500-(144500-i)=i:=by omega
 have hk:point i j d s∈kept↔(bfY i)≤ s+j:=by
  rw[kept,mem_filter,bfR,ha,hg,hi₀]
  exact⟨fun h=>by omega,fun h=>⟨h₀,by omega⟩⟩
 rw[diff,aKV,release,aK5,bfX,hj₀,hg,ha,hi₀,ite_eq_right (by omega:¬144500-i≤129667)]
 by_cases h:(bfY i)≤ s+j
 · rw[ite_eq_left h,ite_eq_left (hk.mpr h)]
   omega
 rw[ite_eq_right h,ite_eq_right (mt hk.mp h)]
 omega
theorem bfJ:
  (28345171074405416078:ℤ)≤ ∑x∈bfB,diff x:=by
 have hh:Set.InjOn toPoint ↑bfP:=fun x hx y hy h=>
  (bfQ hx).symm.trans ((congrArg bfN h).trans (bfQ hy))
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
  auA (fun _ hx hn=>bf1 hx hn))
 rw[sum_image hh]
 refine le_trans ?_ (show(∑i∈range 14833, ∑j∈range (bfY i), ∑d∈range (j/2+1), ∑s∈range (30000-j),diff (point i j d s))≤ ∑z∈bfP,diff (toPoint z) from ?_)
 swap
 · unfold bfP
   simp only[Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
 refine bge.trans (sum_le_sum fun i hi=>sum_le_sum fun j hj=>
  sum_le_sum fun d hd=>sum_le_sum fun s hs=> ?_)
 exact bf2 (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)
theorem bfF:
  28345171074405416078 + ∑x∈kept,bfX x≤cost 144500 63000 63000 107530:=by
 have h:=bfJ
 have hp: ∑x∈bfB,aKV x= ∑x∈kept,bfX x:=by
  have hk:kept⊆bfB:=by rw[kept];exact filter_subset _ _
  rw[←sum_subset hk (f:=aKV) (fun x _ hx=>by rw[aKV,ite_eq_right hx])]
  exact sum_congr rfl fun x hx=>by rw[aKV,ite_eq_left hx]
 rw[show cost 144500 63000 63000 107530= ∑x∈bfB,old x from by rw[bfB];rfl,←hp]
 unfold diff at h
 rw[sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
 omega
end aaa.adI.bfA
end
noncomputable section
namespace aaa.adI.bfA
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def offset (n : ℕ) := if n ≤ 129667 then 0 else n-(63000-bfY (144500-n))
def tiles:=kept
theorem afH:x∈tiles↔x.degree≤144500∧ord x≤63000 ∧
  x 3≤63000∧bfR x.degree (x 1+x 2+x 3):=by
 rw[tiles,kept,bfB,mem_filter,entry,bfR]
 tauto
def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 asd.fee 63000 63000 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def aav(m:ℕ):= ∑x∈tiles,charge m x
def keys(m:ℕ):=tiles.sigma (fun x=>range (charge m x))
theorem bfU(m:ℕ):(keys m).card=aav m:=by
 simp[keys,card_sigma,aav]
def targets(α:k)(m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys m)=>col α m j.val.1 j.val.2)
instance bfM:Module.Finite k (targets α m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bgc(α:k)(m:ℕ):
  finrank k (targets α m)≤aav m:=by
 rw[targets,←bfU,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem bfT(hx:x∈tiles)(hi:i<charge m x)(α:k):
  col α m x i∈targets α m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem bf6(α:k)(h m:ℕ)(ha:a+b+c+d≤144500)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:bfR (a+b+c+d) (b+c+d)):project α m ((aHr α).raw h a b c d)∈targets α m:=by
 let q:=a+b+c+d
 let i:=offset q
 have hi:i≤a:=by
  unfold i offset q
  unfold bfR at htop
  split<;>omega
 let J:=aHr α
 let U:=(targets α m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[aGV]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (adO α).first _) hv
   change aGg α^m∣ _ at hh
   rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤63000→d≤63000 →
   h<asd.fee 63000 63000 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (aGX ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine bfT (x:=vec (i+a) b c d) (afH.mpr ?_) ?_ α
    · have he':bfR (i+a+b+c+d) (b+c+d):=by
       have:q≤129667∨i=q-(63000-bfY (144500-q)):=by unfold i offset;split<;>omega
       unfold bfR
       rw[heq]
       omega
      have hq:q≤144500:=ha
      rw[adW,ad8]
      exact⟨show i+a+b+c+d≤144500 by omega,hw,hd,he'⟩
    rw[charge,adW]
    change h<asd.fee 63000 63000 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=asd.reduce (h:=h) (a:=a-i) (adO α) hz hs hw hd
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (aGX ..)] at hh
theorem bf7(α:k)(h m:ℕ)(ha:a+b+c+d≤144500)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(aHr α).raw h a b c d)∈targets α m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (bf6 α h m ha hw hd htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:ahI k):Q*cc Polynomial.X*(aHr α).raw h a b c d =
    Q*(aHr α).raw (h+1) a b c d+α•(Q*(aHr α).raw h a b c d):=by
   rw[aG0,aGd,aGg,aGn,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem bf8(α β:k)(m:ℕ)(ha:a+b+c+d≤144500)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=bf7 α 0 m (a:=i) (by omega:i+b+c+d≤144500) hw hd
  (by
   rcases htop with hl|hg
   · exact Or.inl (by omega)
   exact Or.inr (hg.trans (Nat.sub_le_sub_left (bf0
    (show 144500-(a+b+c+d)≤144500-(i+b+c+d) by omega)) 63000)))
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[aHr,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem bfW(α β:k)(m:ℕ)(hx:x∈tiles)(P:Polynomial k):
  aFD α β m (monomial x P)∈targets α m:=by
 obtain⟨ha,hw,hl,htop⟩:=afH.mp hx
 rw[adW] at ha
 rw[ad8] at hw
 rw[adW] at htop
 change project α m (aHn α β (monomial x P))∈_
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val]
 have ht:=bf8 α β m ha hw hl htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
variable{ι:Type}{pin msg:ι→k}
def collect(k:Type)[Field k](d n:ℕ):=
 aG5 k tiles (fun x=>n-d*x.degree)
def bfS(d n:ℕ):= ∑x∈tiles,(n-d*x.degree)
instance bfG:Module.Finite k (collect k d n):=aHg
theorem bfH:collect k d n≤awu k 144500 63000 63000 d n:=by
 intro F hF
 apply aG7.mpr
 intro x hx
 obtain⟨ha,hb⟩:=aG7.mp hF x hx
 rw[tiles,kept,bfB] at ha
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem bcQ(α β:k)(m d n:ℕ):
  (collect k d n).map (aFD α β m)≤targets α m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>bfW α β m (aG7.mp hF x hx).1 _
theorem bfK[Fintype ι](pin msg:ι→k)(m d n:ℕ):
  bfS d n≤Fintype.card ι*aav m+finrank k (aHu pin msg m 144500 63000 63000 d n):=by
 rw[show bfS d n=finrank k (collect k d n) from (aG6 ..).symm]
 refine(aHb (P:=fun i=>Image (pin i) m) (V:=collect k d n)
  (W:=aHu pin msg m 144500 63000 63000 d n) (fun i=>aFD (pin i) (msg i) m)
  (fun G hG he=>aGp.mpr
   ⟨bfH hG,fun i=>aFE.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (bcQ ..)).trans (bgc ..)
/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem bfL(hx:x∈tiles):charge 107530 x≤bfX x:=by
 have h:=afH.mp hx
 unfold bfR at h
 rw[charge,bfX,old,ajE]
 simp only[asd.fee,asd.auT,asd.aaK,offset]
 rw[adW] at h ⊢
 split
 · simp
 omega
theorem aln:aav 107530+28345171074405416078≤cost 144500 63000 63000 107530:=by
 rw[add_comm]
 refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx=>bfL hx)) _) ?_
 exact bfF
theorem bfI[Fintype ι](pin msg:ι→k)(d n:ℕ):
  aFJ 144500 63000 63000 d n+3*aFJ 140415 22367 22367 d n +
   3*aFJ 135677 17885 17885 d n +
   3*aFJ 129667 12414 12414 d n +
   Fintype.card ι*28345171074405416078 ≤
  3*aFJ 144500 22367 22367 d n +
   3*aFJ 140415 17885 17885 d n +
   3*aFJ 135677 12414 12414 d n +
   Fintype.card ι*cost 144500 63000 63000 107530 +
   finrank k (aHu pin msg 107530 144500 63000 63000 d n):=by
 have he:=bfK pin msg 107530 d n
 have hs:=Nat.mul_le_mul_left (Fintype.card ι) aln
 rw[Nat.mul_add] at hs
 have hl0:=bfV (by decide:63000≤140415) (by decide:140415≤144500)
  (by decide:40632+22367+1=63000) d n
 have hl1:=bfV (by decide:63000≤135677) (by decide:135677≤140415)
  (by decide:45114+17885+1=63000) d n
 have hl2:=bfV (by decide:63000≤129667) (by decide:129667≤135677)
  (by decide:50585+12414+1=63000) d n
 have hx:(∑x∈bfB \ kept,(n-d*x.degree)) +
   bfS d n=aFJ 144500 63000 63000 d n:=by
  have hk:kept⊆bfB:=by rw[kept];exact filter_subset ..
  rw[bfS,tiles,sum_sdiff hk,aFJ,bfB]
 have hu:bfB \ kept⊆skipped 144500 63000 140415 40632 ∪
   skipped 140415 63000 135677 45114 ∪ skipped 135677 63000 129667 50585:=by
  intro x h
  rw[kept,mem_sdiff,mem_filter] at h
  obtain⟨h,h'⟩:=h
  have hn:¬bfR x.degree (x 1+x 2+x 3):=fun g=>h' ⟨h,g⟩
  rw[bfB,entry] at h
  simp only[mem_union,bf9]
  unfold bfR bfY at hn
  split_ifs at hn<;>omega
 have hh:=sum_le_sum_of_subset_of_nonneg (f:=fun x=>n-d*x.degree)
  hu (fun _ _ _=>Nat.zero_le _)
 have bgb (A B:Finset Shape) (f:Shape→ℕ):
   ∑x∈A ∪ B,f x≤ ∑x∈A,f x + ∑x∈B,f x:=by
  rw[←Finset.sum_union_inter (f:=f) (s₁:=A) (s₂:=B)]
  exact Nat.le_add_right ..
 have hm:=bgb (skipped 144500 63000 140415 40632 ∪ skipped 140415 63000 135677 45114)
  (skipped 135677 63000 129667 50585) (fun x=>n-d*x.degree)
 have hm':=bgb (skipped 144500 63000 140415 40632)
  (skipped 140415 63000 135677 45114) (fun x=>n-d*x.degree)
 omega
end aaa.adI.bfA
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
/- AsterSmallSource71 -/
section
/-! Sample jets, interpolation order, and the initial physical polynomial. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
def aSW(ρ:K →+* k):=fun i=>ρ (P1.node i)
def word(ρ:K →+* k)(fam:Family):=fun i=>ρ (fam.r i)
def ajD(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(z:K):=point E ((fam.g z).map ρ)
theorem aTl(ρ:K →+* k):Function.Injective (aSW ρ):=
 ρ.injective.comp P1.node.injective
variable[CharP k 2130706433]
theorem bfg{g:ℕ}(hz:z∈fam.aaR)
  (hp:(fam.g z).natDegree≤d)(hg:d+g=178276)
  (hf:altitude d F+g*j< m*178276)(ha:accepts (aSW ρ) (word ρ fam) m F):
  toE F∈afE (ajD E ρ fam z) (j+1):=by
 obtain⟨s,hs,hc⟩:=fam.aTi hz
 refine aJA (aTl ρ) ((Polynomial.natDegree_map_le ..).trans hp)
  (hc.trans hg.symm) ?_ (by rw[hc];exact hf) ha
 intro i hi
 rw[aSW,Polynomial.eval_map_apply,fam.am3.mp (hs hi)]
 rfl
theorem a6l(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961)(hcount:264940000000000000=fam.aaR.card):
  ∃F:ahI k,Seed fam (ajD E ρ fam) F∧accepts (aSW ρ) (word ρ fam) 186 F:=by
 obtain⟨F,hF,hn⟩:=be3.bfi (aSW ρ) (word ρ fam) IRSProfile.card_index
 obtain⟨hp,ha⟩:=aGp.mp hF
 obtain⟨hb,hh⟩:=(aGA (by decide)).mp hp
 obtain⟨hd,hi⟩:=aF7.mp (aFB le_rfl le_rfl (by decide:30≤109) hb)
 refine⟨F,⟨hn,hd,hi,hh,fun z hz=> ?_,hcount⟩,ha⟩
 rw[←aeval_eq_eval,←afF]
 exact bfg (j:=0) (g:=46315) hz (hdeg hz) (by decide)
  (by rw[mul_zero,add_zero];exact hh) ha
end aaa.adI
end
end
section
/-! The weighted leading coefficient identifies the successive layers of physical height. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
def be4(k:Type)[Field k](d n:ℕ):ahI k →ₗ[k] (Shape→k) where
 toFun R x:=(R.coeff x).coeff (n-d*x.degree)
 map_add' R S:=by
  ext x:1
  rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add,Pi.add_apply]
 map_smul' c R:=by
  ext x:1
  rw[aGd,MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,Pi.smul_apply,
   RingHom.id_apply,smul_eq_mul]
theorem be9(hp:F∈awu k a w l d (n+1))(x:Shape):
  (F.coeff x).natDegree≤n-d*x.degree:=by
 by_cases hx:x∈F.support
 · have:=(aGx.mp hp _ hx).2
   omega
 rw[notMem_support_iff.mp hx,Polynomial.natDegree_zero]
 exact Nat.zero_le _
theorem be5(hf:F∈aHu pin msg m a w l d (n+1))
  (he:be4 k d n F=0):F∈aHu pin msg m a w l d n:=by
 obtain⟨hp,ha⟩:=aGp.mp hf
 refine aGp.mpr ⟨aGx.mpr fun x hx=> ?_,ha⟩
 obtain⟨hb,hh⟩:=aGx.mp hp _ hx
 refine⟨hb,?_⟩
 by_contra he'
 have h₀:(F.coeff x).coeff (n-d*x.degree)=0:=congrFun he x
 rw[show n-d*x.degree=(F.coeff x).natDegree by omega,Polynomial.coeff_natDegree] at h₀
 exact Polynomial.leadingCoeff_ne_zero.mpr (mem_support_iff.mp hx) h₀
theorem be7(pin msg:ι→k)(m a w l d n:ℕ):
  finrank k (aHu pin msg m a w l d (n+1)) ≤
   finrank k ((aHu pin msg m a w l d (n+1)).map (be4 k d n)) +
   finrank k (aHu pin msg m a w l d n):=
 aFO _ fun _ hf he=>be5 hf he
end aaa.adI
end
end
section
/-! A linear dependence over the fraction field would induce one among the boundary rows. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{ι:Type} [Fintype ι]{W:ι→ahI k}
theorem bfa(hf:∀i,W i∈awu k a w l d (n+1))
  (hi:LinearIndependent k (fun i=>be4 k d n (W i)))
  (p:ι→ Polynomial k)(hh: ∑i,cc (p i)*W i=0)(i:ι):p i=0:=by
 by_contra he
 let S:=Finset.univ.filter (fun j=>p j≠0)
 obtain⟨j,hj,hmax⟩:=Finset.exists_max_image S (fun j=>(p j).natDegree)
  ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
 have hj':=(mem_filter.mp hj).2
 have hle (i:ι):(p i).natDegree≤(p j).natDegree:=by
  by_cases h:p i=0
  · rw[h,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  exact hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)
 apply Polynomial.leadingCoeff_ne_zero.mpr hj'
 rw[←Polynomial.coeff_natDegree]
 refine Fintype.linearIndependent_iff.mp hi (fun i=>(p i).coeff (p j).natDegree) ?_ j
 ext x:1
 have hh':=congrArg (fun P:ahI k=>
  (P.coeff x).coeff ((p j).natDegree+(n-d*x.degree))) hh
 simp only[MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,Polynomial.finsetSum_coeff,
  MvPolynomial.coeff_zero,Polynomial.coeff_zero] at hh'
 rw[Finset.sum_apply]
 refine Eq.trans (sum_congr rfl fun i _=> ?_) hh'
 rw[Polynomial.coeff_mul_add_eq_of_natDegree_le (hle i) (be9 (hf i) x)]
 rfl
theorem be6(hf:∀i,W i∈awu k a w l d (n+1))
  (hi:LinearIndependent k (fun i=>be4 k d n (W i))):
  LinearIndependent E (fun i=>toE (W i)):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 obtain⟨q,hq,p,hp⟩:=atR (E:=k) c
 have hh: ∑j,cc (p j)*W j=0:=by
  apply aEo (E:=E)
  rw[map_sum,map_zero]
  have he:=congrArg (fun F:MvPolynomial Coord E=>ν q•F) hc
  rw[smul_zero,Finset.smul_sum] at he
  refine Eq.trans (sum_congr rfl fun j _=> ?_) he
  rw[map_mul,map_C,hp,smul_smul,Algebra.smul_def,algebraMap_eq]
 have he:=bfa hf hi p hh i
 exact(mul_eq_zero.mp ((hp i).symm.trans (by rw[he,map_zero]))).resolve_left hq
end aaa.adI
end
end
section
/-! Passing from a physical height step to the rational function span of any larger height. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{ι:Type}{pin msg:ι→k}
def bfj(E:Type)[Field E][Algebra (Polynomial k) E](pin msg:ι→k)(m a w d n:ℕ):=
 Submodule.span E ((MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)) ''
  (aHu pin msg m a w w d n:Set (ahI k)))
theorem bfo(hF:F∈aHu pin msg m a w w d n):
  toE F∈flat.frame E a w:=by
 rw[aCi,ajn,ajo]
 exact aF7.mp (aGw (aGp.mp hF).1)
theorem bfk:bfj E pin msg m a w d n≤flat.frame E a w:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨F,hF,rfl⟩
 exact bfo hF
instance bfl:Module.Finite E (bfj E pin msg m a w d n):=
 Submodule.finiteDimensional_of_le bfk
theorem bfm(hn:n<t):
  finrank k (aHu pin msg m a w w d (n+1)) ≤
   finrank E (bfj E pin msg m a w d t)+finrank k (aHu pin msg m a w w d n):=by
 refine(be7 ..).trans (Nat.add_le_add_right ?_ _)
 let V:=aHu pin msg m a w w d (n+1)
 let W:=V.map (be4 k d n)
 let B:=Module.finBasis k W
 have hm (i:Fin (finrank k W)):
   ∃p∈V,be4 k d n p=(B i).val:=(B i).property
 choose p hp he using hm
 have hi:LinearIndependent k (fun i=>be4 k d n (p i)):=by
  simp_rw [he]
  exact B.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
 have hj:=be6 (E:=E) (fun i=>(aGp.mp (hp i)).1) hi
 have hs:Submodule.span E (Set.range fun i=>toE (p i))≤bfj E pin msg m a w d t:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine Submodule.subset_span ⟨p i,?_,rfl⟩
  obtain⟨h₁,h₂⟩:=aGp.mp (hp i)
  obtain⟨h₃,h₄⟩:=(aGA (Nat.succ_pos _)).mp h₁
  exact aGp.mpr ⟨(aGA ((Nat.zero_le _).trans_lt hn)).mpr
   ⟨h₃,h₄.trans_le hn⟩,h₂⟩
 have h:=Submodule.finrank_mono hs
 rw[finrank_span_eq_card hj,Fintype.card_fin] at h
 exact h
end aaa.adI
end
end
section
/-! Filtering by physical height gives the required multiplicity and short-equation certificates at the two scales. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
def be8(m j:ℕ):=m*178276-46315*j
def aTa(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(m a w j:ℕ):=
 bfj E (aSW ρ) (word ρ fam) m a w 131961 (be8 m j)
theorem bfh(hf:F∈awu k 7619 3284 3284 131961 n)
  (hn:n≤5656*178276):aeU k (toE F):=by
 refine⟨F,10903,5656*178276+119*7619,⟨?_,?_⟩,by decide,rfl⟩
 · intro x hx
   obtain⟨he,ht⟩:=aGx.mp hf x hx
   have hd:=(entry.mp he).1
   omega
 intro x hx
 obtain⟨hd,hw,_⟩:=entry.mp (aGx.mp hf x hx).1
 exact Nat.add_le_add hd hw
variable[CharP k 2130706433]
theorem bfp(hf:F∈aHu (aSW ρ) (word ρ fam) m a w w 131961 (be8 m j))
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961)
  (hz:z∈fam.aaR):toE F∈afE (ajD E ρ fam z) (j+1):=by
 by_cases hh:0<be8 m j
 · obtain⟨hp,ha⟩:=aGp.mp hf
   have ht:=((aGA hh).mp hp).2
   exact bfg (g:=46315) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
 rw[Nat.eq_zero_of_not_pos hh,aHx,Submodule.mem_bot] at hf
 rw[hf,map_zero]
 exact zero_mem _
theorem aTd(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961)(m a w j:ℕ):
  aCN fam.aaR (ajD E ρ fam) a w (j+1) (aTa E ρ fam m a w j):=by
 refine⟨bfk,?_⟩
 intro R hR z hz
 have hs:aTa E ρ fam m a w j≤(afE (ajD E ρ fam z) (j+1)).restrictScalars E:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  exact bfp hF hdeg hz
 exact hs hR
theorem aTc(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961)(j:ℕ):
  aTa E ρ fam 5656 7619 3284 j ≤
   Submodule.span E {F | aEs k fam.aaR (ajD E ρ fam) 7619 (j+1) F}:=by
 apply Submodule.span_mono
 rintro _ ⟨F,hF,rfl⟩
 exact⟨(aCi.mp (bfo (E:=E) hF)).1,
  Finset.sup_le_iff.mp (aCi.mp (bfo (E:=E) hF)).2,
  bfh (aGp.mp hF).1 (Nat.sub_le ..),fun z hz=>bfp hF hdeg hz⟩
end aaa.adI
end
end
section
/-! Telescope the physical height filtration and charge each block of heights to its rational span. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem bfn{U:ℕ→ℕ}(h:∀i<n,U (i+1)≤ m+U i)(hj:j≤n):
  U n≤U j+(n-j)*m:=by
 induction n,hj using Nat.le_induction with
 | base=>simp
 | succ n hle ih=>
  have hh:=ih (fun i hi=>h i (hi.trans (Nat.lt_succ_self _)))
  rw[Nat.succ_sub hle,Nat.succ_mul]
  exact(h n (Nat.lt_succ_self _)).trans (by omega)
theorem aid(U V:ℕ→ℕ)(n g N:ℕ)(h₀:U 0=0)
  (h:∀j,∀i<n-g*j,U (i+1)≤V j+U i)(hl:V N=0):
  U n≤g * ∑j∈range N,V j:=by
 have hh (a:ℕ):U n≤U (n-g*a)+g * ∑j∈range a,V j:=by
  induction a with
  | zero=>simp
  | succ a ih=>
   have he:=bfn (h a)
    (show n-g*(a+1)≤n-g*a by rw[Nat.mul_succ];omega)
   have hb:n-g*a-(n-g*(a+1))≤g:=by rw[Nat.mul_succ];omega
   rw[sum_range_succ,mul_add g _ (V a)]
   have hm:=Nat.mul_le_mul_right (V a) hb
   omega
 have he:=bfn (h N) (Nat.zero_le _)
 rw[hl,h₀,mul_zero,add_zero] at he
 have:=hh N
 omega
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433]
theorem aTb(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961)(m a w:ℕ):
  finrank k (aHu (aSW ρ) (word ρ fam) m a w w 131961 (m*178276)) ≤
   46315*∑j∈range a,finrank E (aTa E ρ fam m a w j):=by
 apply aid (fun n=>finrank k (aHu (aSW ρ) (word ρ fam) m a w w 131961 n))
  (fun j=>finrank E (aTa E ρ fam m a w j)) (m*178276) 46315 a
 · rw[aHx,finrank_bot]
 · exact fun j i hi=>bfm hi
 obtain⟨z,hz,_⟩:=fam.pair
 rw[(aTd ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
end aaa.adI
end
end
section
/-! The ordinary derivatives in the contact argument give the full jet data for the geometric estimates. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable{δ:Derivation ℤ E E}
theorem bfb(hd:afS k δ)(P:Polynomial k):
  Aligned δ (point E P) 3:=by
 intro i hi
 unfold point
 rw[hd]
 fin_cases i<;>first | rfl | exact(lt_irrefl _ hi).elim
theorem bfe(ρ:K →+* k)(fam:Family)(z:K):
  ajD E ρ fam z 0 =
   (translate ((afd E).comp ρ) (ν Polynomial.X) (fam.g z)).coeff 0:=by
 rw[translate,Polynomial.taylor_coeff_zero,←Polynomial.map_map,awg]
 rfl
theorem bff(ρ:K →+* k)(fam:Family):
  Set.InjOn (fun z=>ajD E ρ fam z 0) (fam.aaR:Set K):=by
 intro x hx y hy he
 exact fam.inj hx hy
  (Polynomial.map_injective _ ρ.injective (IsFractionRing.injective (Polynomial k) E he))
theorem bfd(ρ:K →+* k)(i:I):
  ak0 ((afd E).comp ρ) (ν Polynomial.X) i≠0:=by
 intro he
 exact Polynomial.X_ne_C (ρ (P1.node i))
  (IsFractionRing.injective (Polynomial k) E (sub_eq_zero.mp he).symm)
variable[CharP E 2130706433]
theorem bfc(n:ℕ)(hn:n+1<2130706433):(n+1:E)≠0:=by
 rw[←Nat.cast_add_one]
 exact fun he=>Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn
  ((CharP.cast_eq_zero_iff E 2130706433 _).mp he)
theorem aS2(ρ:K →+* k)(hd:afS k δ):
  afT k δ ((afd E).comp ρ) 2130706433:=
 ⟨⟨ρ,rfl⟩,hd,bfc,by decide,le_rfl⟩
theorem aS3(ρ:K →+* k)(hd:afS k δ)(fam:Family):
  afR fam ((afd E).comp ρ) (ν Polynomial.X) δ (ajD E ρ fam)
   fam.aaR 3 2130706433:=
 ⟨fun c=>hd.constant (ρ c),hd.var,bfc,bfd ρ,Subset.rfl,
  bff ρ fam,fun z _=>bfe ρ fam z,fun _ _=>bfb hd _⟩
end aaa.adI
end
end
end
end
section
section
section
section
/-! The only input for the two generic interpolation spaces is the numerical surplus in each box. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
structure aSx:Prop where
 one:∀{K₀ I:Type} [Field K₀] [Fintype I] (pin msg:I→K₀),
  Fintype.card I=262144 →
   16660167134212416409≤finrank K₀ (aHu pin msg 5656 7619 3284 3284 131961 (5656*178276))
 two:∀{K₀ I:Type} [Field K₀] [Fintype I] (pin msg:I→K₀),
  Fintype.card I=262144 →
   43833660221348959227106596≤finrank K₀ (aHu pin msg 107381 144500 63000 63000 131961 (107381*178276))
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
def aSY(h:aSx)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961):
  aCO fam.aaR (ajD E ρ fam) 144500 63000 144500 (fun _ _=>True) aES where
 aDZ:=aTa E ρ fam 107381 144500 63000
 proper:=fun j _=>aTd ρ fam hdeg 107381 144500 63000 j
 rows:=fun _ _ _ _=>Submodule.subset_span trivial
 lower:=by
  have hr:=(h.two (aSW ρ) (word ρ fam) IRSProfile.card_index).trans
   (aTb (E:=E) ρ fam hdeg 107381 144500 63000)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46315)
  unfold aES
  rw[mul_div_cancel₀ _ (by decide:(46315:ℚ)≠0)]
  exact_mod_cast hr
def aS4(h:aSx)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961):
  aCO fam.aaR (ajD E ρ fam) 7619 3284 7619
   (aEs k fam.aaR (ajD E ρ fam) 7619) aFf where
 aDZ:=aTa E ρ fam 5656 7619 3284
 proper:=fun j _=>aTd ρ fam hdeg 5656 7619 3284 j
 rows:=fun j _=>aTc ρ fam hdeg j
 lower:=by
  have hr:=(h.one (aSW ρ) (word ρ fam) IRSProfile.card_index).trans
   (aTb (E:=E) ρ fam hdeg 5656 7619 3284)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46315)
  unfold aFf
  rw[mul_div_cancel₀ _ (by decide:(46315:ℚ)≠0)]
  exact_mod_cast hr
theorem aS1(h:aSx)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961):
  Nonempty (Concrete k fam (ajD E ρ fam)):=by
 obtain⟨δ,hd⟩:=auD k E
 obtain⟨B⟩:=fam.basis hdeg
 obtain⟨rate,hr⟩:=aeQ.valid B.range
 exact⟨⟨⟨B,rate,hr,(afd E).comp ρ,ν Polynomial.X,δ,aS3 ρ hd fam,
  aSY h ρ fam hdeg⟩,rfl,aS2 ρ hd,aS4 h ρ fam hdeg⟩⟩
end aaa.adI
end
end
end
section
section
/-! Trim the unbounded formula along the degree axis. The first correction is a triangle. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def wedge(x:ℤ):ℚ:=
 if 0≤x then (x:ℚ)*(x+1)/2 else 0
theorem aSX(a b:ℕ):
  (line a b:ℚ)=((b:ℚ)+1)*(a+1-(b:ℚ)/2)+wedge (b-a-1):=by
 by_cases h:b≤a
 · rw[aij h,wedge,ite_eq_right (by omega),add_zero]
 have h₀:line a b=line a a:=by
  unfold line
  symm
  apply sum_subset (range_mono (by omega))
  intro i hi hn
  rw[mem_range] at hi hn
  omega
 rw[h₀,aij le_rfl,wedge,ite_eq_left (by omega)]
 push_cast
 ring
theorem slice_zero(b:ℕ):slice 0 b=1:=by
 unfold slice
 rw[sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
 · rw[sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
   intros;omega
 intro i _ hn
 exact sum_eq_zero fun j _=>by omega
theorem aS0(b:ℕ):raw 1 3 0 b=1:=by
 unfold raw
 rw[sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
 · simpa only[slice,mul_zero,Nat.sub_zero,zero_add] using slice_zero b
 intro i _ hn
 exact sum_eq_zero fun j _=>sum_eq_zero fun k _=>by omega
def aQ3(x:ℤ):ℤ:=
 if 0≤x then 18*x*(x+2)^2*(x+4)+54*(x%2) else 0
def aRm(x:ℤ):ℤ:=
 if 0≤x then 9*x*(x-2)*(x+2)^2+27*(x%2)*(1+2*x) else 0
def aS6(x:ℤ):ℤ:=if 0≤x then 144*x*(x+1)*(x+2) else 0
theorem aS7(x:ℤ):
  (aS6 x:ℚ)-aS6 (x-1)=864*wedge x:=by
 rcases lt_trichotomy x 0 with h|rfl|h
 · simp[aS6,wedge,h.not_ge,show ¬1≤x by omega]
 · norm_num[aS6,wedge]
 simp only[aS6,wedge,ite_eq_left h.le,ite_eq_left (show 0≤x-1 by omega)]
 push_cast
 ring
theorem aSV(x:ℤ):aQ3 x-aQ3 (x-2)=aS6 x:=by
 by_cases h:x<0
 · simp[aQ3,aS6,h.not_ge,show ¬2≤x by omega]
 by_cases h':x<2
 · interval_cases x<;>decide
 simp only[aQ3,aS6,ite_eq_left (show 0≤x by omega),ite_eq_left (show 0≤x-2 by omega),
  show(x-2)%2=x%2 by omega]
 ring
end aaa.aae
end
end
section
/-! Two periodic corrections give the exact truncated count for a slice. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def aSZ(x:ℤ):=aRm x-aRm (x-1)
theorem aS9(b:ℕ):
  1=tri 0 b (b%2:ℕ)+((aS6 (b-1):ℚ)-aSZ (b-2))/864:=by
 by_cases h:b<3
 · interval_cases b<;>norm_num[tri,aS6,aSZ,aRm]
 have he:((b:ℤ)-2)%2= ↑(b%2:ℕ):=by omega
 have he':((b:ℤ)-2-1)%2=1-↑(b%2:ℕ):=by omega
 simp only[tri,aS6,aSZ,aRm,ite_eq_left (show 0≤(b:ℤ)-1 by omega),
  ite_eq_left (show 0≤(b:ℤ)-2 by omega),ite_eq_left (show 0≤(b:ℤ)-2-1 by omega),he,he']
 generalize hq:b%2=r
 push_cast
 ring
theorem aS5(a b:ℕ):
  (slice a b:ℚ)=tri a b (b%2:ℕ) +
   ((aS6 (b-a-1):ℚ)-aSZ (b-2*(a+1)))/864:=by
 induction a generalizing b with
 | zero=>
  rw[slice_zero,Nat.cast_one,Nat.cast_zero]
  simpa only[Nat.cast_zero,sub_zero,zero_add,mul_one] using aS9 b
 | succ a ih=>
  by_cases hb:b<2
  · rw[slice_eq (by omega),aS6,ite_eq_right (by omega),aSZ,aRm,
     ite_eq_right (by omega),aRm,ite_eq_right (by omega)]
    norm_num
  obtain⟨b,rfl⟩:∃t,b=t+2:=⟨b-2,by omega⟩
  rw[aAm,Nat.cast_add,aSX,ih,Nat.add_mod_right]
  rw[show((b+2:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a by omega,
   show((b+2:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*(a+1) by omega]
  unfold tri
  push_cast
  linear_combination -(1/864)*aS7 ((b:ℤ)-a)
end aaa.aae
end
end
section
/-! The degree-zero boundary of the two-cap formula. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def aQZ:ℕ→ℤ
 | 0=>0 | 1=> -22 | 2=>64 | 3=> -54 | 4=>32 | _=>10
def aRr(x:ℤ):ℤ:=
 if 0≤x then 2*x^4-8*x^3-12*x^2+(72-32*(x%3))*x+aQZ (x%6).toNat else 0
def extra(a b:ℤ):=
 aQ3 (b-(a+1))-aRm (b-2*(a+1))+aRr (b-3*(a+1))
theorem aS8(b:ℕ):
  1=aos 0 b (b%6)+(extra 0 b:ℚ)/864:=by
 by_cases h:b<3
 · interval_cases b<;>norm_num[aos,quartic,azu,azv,azw,
    extra,aQ3,aRm,aRr,aQZ]
 have he:((b:ℤ)-1)%2= ↑((b%6+1)%2:ℕ):=by omega
 have hf:((b:ℤ)-2)%2= ↑((b%6)%2:ℕ):=by omega
 have hg:((b:ℤ)-3)%3= ↑((b%6)%3:ℕ):=by omega
 have hh:(((b:ℤ)-3)%6).toNat=(b%6+3)%6:=by omega
 simp only[extra,zero_add,mul_one,aQ3,aRm,aRr,
  ite_eq_left (show 0≤(b:ℤ)-1 by omega),ite_eq_left (show 0≤(b:ℤ)-2 by omega),
  ite_eq_left (show 0≤(b:ℤ)-3 by omega),he,hf,hg,hh]
 have hb:b%6<6:=by omega
 generalize b%6=r at hb ⊢
 interval_cases r<;>norm_num[aos,quartic,azu,azv,azw,aQZ]<;>ring
theorem aSU(a b:ℤ):
  extra (a+1) (b+3)-extra a b=aS6 (b-a+1)-aSZ (b-2*a-1):=by
 unfold extra aSZ
 rw[←aSV,show b+3-(a+1+1)=b-a+1 by ring,
  show b-(a+1)=b-a+1-2 by ring,show b+3-2*(a+1+1)=b-2*a-1 by ring,
  show b-2*(a+1)=b-2*a-1-1 by ring,show b+3-3*(a+1+1)=b-3*(a+1) by ring]
 ring
end aaa.aae
end
end
section
/-! Exact count with arbitrary independent caps, including the thin transverse region. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem aRg(a b:ℕ):
  (raw 1 3 a b:ℚ)=aos a b (b%6)+(extra a b:ℚ)/864:=by
 induction a generalizing b with
 | zero=>
  rw[aS0,Nat.cast_one,Nat.cast_zero,Nat.cast_zero]
  exact aS8 b
 | succ a ih=>
  by_cases hb:b≤a+1
  · rw[aBP hb,extra,aQ3,ite_eq_right (by omega),aRm,
     ite_eq_right (by omega),aRr,ite_eq_right (by omega)]
    norm_num
  by_cases hb':b<3
  · obtain rfl:a=0:=by omega
    obtain rfl:b=2:=by omega
    rw[show raw 1 3 (0+1) 2=4 by decide]
    norm_num[aos,quartic,azu,azv,azw,extra,aQ3,aRm,aRr]
  obtain⟨b,rfl⟩:∃t,b=t+3:=⟨b-3,by omega⟩
  rw[aAb (by decide),Nat.cast_add,aS5,ih,show(b+3)%6=(b%6+3)%6 by omega,
   show(b+3)%2=(b%6+3)%2 by omega]
  rw[show((b+3:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a+1 by omega,
   show((b+3:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*a-1 by omega]
  have he:=congrArg (Int.cast (R:=ℚ)) (aSU (a:ℤ) b)
  simp only[Int.cast_sub] at he
  simp only[Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  rw[aBH _ _ _ (by omega)]
  linarith only[he]
end aaa.aae
end
end
end
end
end
section
noncomputable section
namespace aaa.adI.Entry
def aES:ℚ:=30135781660525573698315329/46115
def aFf:ℚ:=11227362655419141938/46108
end aaa.adI.Entry
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Finset Polynomial ProximityPrize.Benchmark abk.Protocol
open scoped Classical
namespace Family
variable(f:Family){z y:K}
theorem f2G(hdeg:∀{z},z∈f.aaR→(f.g z).natDegree≤132168)(hz:z∈f.aaR):
  Fit 132168 216036 (f.g z*f.akO z) (f.akO z):=by
 have h:=f.a5P hz
 refine⟨natDegree_mul_le.trans ?_, .inr (by omega)⟩
 have:=hdeg hz
 omega
structure bom extends Duo P1.node f.r univ 132168 where
 d:ℕ
 akD:a+d=197156
 ali:b=197156+d
 range:d≤18880
 aj9:∀{z},z∈f.aaR→(f.g z).natDegree≤132168
theorem f2F(hdeg:∀{z},z∈f.aaR→(f.g z).natDegree≤132168):Nonempty f.bom:=by
 obtain⟨b,hle⟩:=Duo.ordered P1.node f.r univ 132168
 obtain⟨z,hz,y,hy,hne⟩:=f.pair
 have bound:=b.bound P1.node.injective (f.akl z) (f.f2G hdeg hz)
  (f.akl y) (f.f2G hdeg hy) (f.independent hz hy hne)
 have ht:=b.sum
 rw[card_univ,IRSProfile.card_index] at ht
 exact⟨⟨b,b.b-197156,by omega,by omega,by omega,hdeg⟩⟩
end Family
end aaa
section
namespace aaa
structure bon where
 lo:ℕ
 hi:ℕ
 x:ℕ
 c:ℕ
 agK:ℕ
 graph:ℕ
 alpha:ℕ
 beta:ℕ
 cross:ℕ
namespace bon
def wt(r:bon)(d:ℕ):=r.x*r.x+2*r.x-d*d
def amg(r:bon):Prop:=
  r.lo≤r.hi∧r.hi≤18880 ∧
  31008≤r.x∧r.x≤37212 ∧
  95000≤r.c∧r.c+2≤118040 ∧
  49584≤r.agK∧64000≤r.graph∧r.c≤r.cross ∧
  18880<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<64988 ∧
  r.alpha+r.beta+2=r.c ∧
  r.alpha*r.alpha+2*r.alpha+10≤r.c*(r.alpha-18880)+r.lo*r.lo ∧
  r.beta*r.beta+2*r.beta+10≤r.c*(r.beta-18880)+r.lo*r.lo ∧
  64986+r.hi≤r.cross∧r.cross≤262144 ∧
  (r.cross=262144∨(r.hi≤13500∧r.cross=178276+(64986+r.hi))) ∧
  (r.alpha+r.hi+2)*r.cross≤r.c*(64986+r.hi) ∧
  r.wt r.lo<r.agK*(r.x-18880) ∧
  r.wt r.lo+1100010≤r.graph*(r.x-18880) ∧
  (r.c+1)*r.agK+118040<7770000000 ∧
  (r.c+1)*r.graph*r.graph≤573680000000000 ∧
  (r.x+r.hi+2)*1000000+r.wt r.lo≤51000000000 ∧
  r.wt r.lo+21000000≤(r.x-18880)*(r.agK+1240) ∧
  (r.c+1)*(r.agK+1240)≤89000^2∧r.agK≤75541 ∧
  79000*r.agK+(r.c+1)*1380≤6101300000 ∧
  77000*r.agK+(r.c+1)*1510≤77000*75521+1510*100000
instance (r:bon):Decidable r.amg:=by unfold amg;infer_instance
def chain:ℕ→ List bon→Bool
 | l,[]=>decide (18880<l)
 | l,r :: rs=>decide (r.lo=l∧r.amg) && chain (r.hi+1) rs
theorem amI{d l:ℕ}{rs:List bon}
  (h:chain l rs=true)(h₁:l≤d)(h₂:d≤18880):
  ∃r:bon,r.amg∧r.lo≤d∧d≤r.hi:=by
 induction rs generalizing l with
 | nil=>
  simp[chain] at h
  omega
 | cons r rs ih=>
  rw[chain,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨hl,hr⟩,ht⟩
  by_cases h':d≤r.hi
  · exact⟨r,hr,hl.symm ▸ h₁,h'⟩
  · exact ih ht (by omega)
private def table:List bon:=[
 ⟨0,200,37212,96782,75541,75601,25711,71069,243462⟩,
 ⟨201,268,37212,96895,75539,75599,25693,71200,243530⟩,
 ⟨269,337,37212,97011,75537,75597,25675,71334,243599⟩,
 ⟨338,404,37212,97124,75535,75595,25658,71464,243666⟩,
 ⟨405,507,37212,97295,75532,75592,25631,71662,243769⟩,
 ⟨508,678,37212,97583,75527,75587,25587,71994,243940⟩,
 ⟨679,1050,37212,98212,75516,75576,25494,72716,244312⟩,
 ⟨1051,2035,37212,99889,75481,75541,25255,74632,245297⟩,
 ⟨2036,2248,37212,100109,75315,75375,25165,74942,245510⟩,
 ⟨2249,2300,37212,100154,75265,75325,25141,75011,245562⟩,
 ⟨2301,2865,37212,101142,75252,75312,25015,76125,246127⟩,
 ⟨2866,3186,37212,101570,75093,75153,24908,76660,246448⟩,
 ⟨3187,3399,37212,101857,74987,75047,24838,77017,246661⟩,
 ⟨3400,3555,37212,102068,74910,74970,24787,77279,246817⟩,
 ⟨3556,3674,37212,102228,74851,74911,24748,77478,246936⟩,
 ⟨3675,3768,37212,102357,74804,74864,24718,77637,247030⟩,
 ⟨3769,3845,37212,102461,74766,74826,24693,77766,247107⟩,
 ⟨3846,3908,37212,102547,74734,74794,24673,77872,247170⟩,
 ⟨3909,3964,37212,102623,74707,74767,24655,77966,247226⟩,
 ⟨3965,4011,37212,102688,74683,74743,24640,78046,247273⟩,
 ⟨4012,4052,37212,102744,74663,74723,24627,78115,247314⟩,
 ⟨4053,4087,37212,102793,74645,74705,24616,78175,247349⟩,
 ⟨4088,4119,37212,102837,74629,74689,24606,78229,247381⟩,
 ⟨4120,4149,37212,102876,74615,74675,24596,78278,247411⟩,
 ⟨4150,4175,37212,102913,74601,74661,24588,78323,247437⟩,
 ⟨4176,4198,37212,102945,74590,74650,24581,78362,247460⟩,
 ⟨4199,4219,37212,102973,74579,74639,24574,78397,247481⟩,
 ⟨4220,4238,37212,102999,74570,74630,24568,78429,247500⟩,
 ⟨4239,4257,37212,103025,74561,74621,24562,78461,247519⟩,
 ⟨4258,4274,37212,103050,74552,74612,24557,78491,247536⟩,
 ⟨4275,4290,37212,103072,74544,74604,24552,78518,247552⟩,
 ⟨4291,4304,37212,103089,74537,74597,24547,78540,247566⟩,
 ⟨4305,4318,37212,103110,74530,74590,24543,78565,247580⟩,
 ⟨4319,4333,37212,103130,74523,74583,24538,78590,247595⟩,
 ⟨4334,4346,37212,103148,74516,74576,24534,78612,247608⟩,
 ⟨4347,4359,37212,103166,74510,74570,24530,78634,247621⟩,
 ⟨4360,4371,37212,103182,74504,74564,24526,78654,247633⟩,
 ⟨4372,4382,37212,103199,74498,74558,24523,78674,247644⟩,
 ⟨4383,4392,37212,103213,74493,74553,24520,78691,247654⟩,
 ⟨4393,4403,37212,103227,74488,74548,24516,78709,247665⟩,
 ⟨4404,4413,37212,103240,74483,74543,24513,78725,247675⟩,
 ⟨4414,4422,37212,103252,74478,74538,24510,78740,247684⟩,
 ⟨4423,4430,37212,103265,74474,74534,24508,78755,247692⟩,
 ⟨4431,4438,37212,103274,74470,74530,24505,78767,247700⟩,
 ⟨4439,4446,37212,103287,74466,74526,24503,78782,247708⟩,
 ⟨4447,4455,37212,103299,74462,74522,24500,78797,247717⟩,
 ⟨4456,4462,37212,103309,74458,74518,24498,78809,247724⟩,
 ⟨4463,4471,37212,103321,74454,74514,24495,78824,247733⟩,
 ⟨4472,4478,37212,103331,74450,74510,24493,78836,247740⟩,
 ⟨4479,4484,37212,103339,74447,74507,24491,78846,247746⟩,
 ⟨4485,4491,37212,103349,74444,74504,24489,78858,247753⟩,
 ⟨4492,4499,37212,103360,74440,74500,24486,78872,247761⟩,
 ⟨4500,4506,37212,103369,74436,74496,24484,78883,247768⟩,
 ⟨4507,4513,37212,103379,74433,74493,24482,78895,247775⟩,
 ⟨4514,4520,37212,103390,74429,74489,24480,78908,247782⟩,
 ⟨4521,4526,37211,103398,74426,74486,24478,78918,247788⟩,
 ⟨4527,4532,37210,103405,74423,74483,24476,78927,247794⟩,
 ⟨4533,4538,37208,103413,74420,74480,24474,78937,247800⟩,
 ⟨4539,4544,37207,103421,74417,74477,24472,78947,247806⟩,
 ⟨4545,4551,37205,103431,74414,74474,24470,78959,247813⟩,
 ⟨4552,4557,37204,103439,74411,74471,24468,78969,247819⟩,
 ⟨4558,4563,37202,103448,74408,74468,24466,78980,247825⟩,
 ⟨4564,4568,37201,103456,74405,74465,24465,78989,247830⟩,
 ⟨4569,4574,37199,103464,74402,74462,24463,78999,247836⟩,
 ⟨4575,4580,37198,103472,74399,74459,24461,79009,247842⟩,
 ⟨4581,4587,37196,103482,74396,74456,24459,79021,247849⟩,
 ⟨4588,4593,37195,103490,74393,74453,24457,79031,247855⟩,
 ⟨4594,4599,37193,103498,74390,74450,24455,79041,247861⟩,
 ⟨4600,4605,37192,103506,74387,74447,24453,79051,247867⟩,
 ⟨4606,4610,37190,103514,74384,74444,24452,79060,247872⟩,
 ⟨4611,4616,37189,103522,74381,74441,24450,79070,247878⟩,
 ⟨4617,4622,37187,103530,74378,74438,24448,79080,247884⟩,
 ⟨4623,4629,37186,103540,74375,74435,24446,79092,247891⟩,
 ⟨4630,4635,37184,103548,74372,74432,24444,79102,247897⟩,
 ⟨4636,4641,37182,103556,74368,74429,24442,79112,247903⟩,
 ⟨4642,4647,37181,103564,74365,74426,24440,79122,247909⟩,
 ⟨4648,4654,37179,103574,74362,74423,24438,79134,247916⟩,
 ⟨4655,4661,37178,103584,74359,74419,24436,79146,247923⟩,
 ⟨4662,4668,37176,103595,74355,74415,24434,79159,247930⟩,
 ⟨4669,4674,37174,103603,74352,74412,24432,79169,247936⟩,
 ⟨4675,4681,37173,103613,74349,74409,24430,79181,247943⟩,
 ⟨4682,4688,37171,103623,74345,74405,24428,79193,247950⟩,
 ⟨4689,4694,37169,103631,74341,74402,24426,79203,247956⟩,
 ⟨4695,4700,37167,103639,74338,74399,24424,79213,247962⟩,
 ⟨4701,4709,37166,103652,74335,74395,24421,79229,247971⟩,
 ⟨4710,4717,37164,103663,74331,74391,24419,79242,247979⟩,
 ⟨4718,4725,37162,103673,74327,74387,24416,79255,247987⟩,
 ⟨4726,4733,37159,103685,74322,74383,24414,79269,247995⟩,
 ⟨4734,4742,37157,103697,74318,74378,24411,79284,248004⟩,
 ⟨4743,4751,37155,103709,74314,74374,24408,79299,248013⟩,
 ⟨4752,4761,37153,103724,74309,74369,24405,79317,248023⟩,
 ⟨4762,4771,37150,103737,74304,74364,24402,79333,248033⟩,
 ⟨4772,4781,37148,103751,74299,74359,24399,79350,248043⟩,
 ⟨4782,4791,37145,103766,74293,74354,24396,79368,248053⟩,
 ⟨4792,4802,37142,103782,74288,74348,24393,79387,248064⟩,
 ⟨4803,4813,37139,103795,74282,74343,24389,79404,248075⟩,
 ⟨4814,4824,37136,103812,74276,74337,24386,79424,248086⟩,
 ⟨4825,4837,37134,103830,74271,74331,24382,79446,248099⟩,
 ⟨4838,4850,37130,103848,74264,74324,24378,79468,248112⟩,
 ⟨4851,4864,37127,103869,74257,74317,24374,79493,248126⟩,
 ⟨4865,4879,37123,103888,74249,74310,24369,79517,248141⟩,
 ⟨4880,4895,37119,103910,74241,74302,24364,79544,248157⟩,
 ⟨4896,4912,37115,103935,74233,74293,24359,79574,248174⟩,
 ⟨4913,4931,37110,103962,74224,74284,24353,79607,248193⟩,
 ⟨4932,4951,37105,103989,74213,74274,24347,79640,248213⟩,
 ⟨4952,4972,37100,104020,74203,74263,24341,79677,248234⟩,
 ⟨4973,4994,37094,104049,74191,74252,24334,79713,248256⟩,
 ⟨4995,5018,37088,104084,74179,74240,24327,79755,248280⟩,
 ⟨5019,5047,37081,104124,74166,74226,24318,79804,248309⟩,
 ⟨5048,5078,37073,104169,74150,74210,24309,79858,248340⟩,
 ⟨5079,5113,37065,104217,74133,74193,24298,79917,248375⟩,
 ⟨5114,5151,37055,104272,74113,74173,24287,79983,248413⟩,
 ⟨5152,5194,37044,104332,74091,74152,24274,80056,248456⟩,
 ⟨5195,5243,37032,104400,74067,74128,24259,80139,248505⟩,
 ⟨5244,5300,37018,104481,74039,74099,24242,80237,248562⟩,
 ⟨5301,5365,37001,104574,74006,74066,24223,80349,248627⟩,
 ⟨5366,5441,36982,104681,73967,74028,24200,80479,248703⟩,
 ⟨5442,5530,36959,104808,73922,73983,24174,80632,248792⟩,
 ⟨5531,5638,36932,104961,73868,73929,24142,80817,248900⟩,
 ⟨5639,5767,36899,105144,73801,73862,24104,81038,249029⟩,
 ⟨5768,5866,36858,105261,73719,73780,24068,81191,249128⟩,
 ⟨5867,5945,36826,105352,73655,73716,24039,81311,249207⟩,
 ⟨5946,6008,36800,105426,73603,73664,24016,81408,249270⟩,
 ⟨6009,6059,36779,105488,73561,73623,23998,81488,249321⟩,
 ⟨6060,6100,36762,105535,73527,73588,23983,81550,249362⟩,
 ⟨6101,6135,36748,105577,73499,73560,23970,81605,249397⟩,
 ⟨6136,6164,36736,105611,73475,73536,23960,81649,249426⟩,
 ⟨6165,6188,36726,105639,73455,73516,23951,81686,249450⟩,
 ⟨6189,6200,36717,105649,73438,73500,23945,81702,249462⟩,
 ⟨6201,6290,36713,105810,73430,73492,23929,81879,249552⟩,
 ⟨6291,6368,36682,105903,73367,73429,23901,82000,249630⟩,
 ⟨6369,6435,36654,105983,73311,73373,23877,82104,249697⟩,
 ⟨6436,6492,36630,106051,73263,73325,23857,82192,249754⟩,
 ⟨6493,6543,36609,106112,73221,73283,23839,82271,249805⟩,
 ⟨6544,6589,36590,106168,73184,73246,23823,82343,249851⟩,
 ⟨6590,6629,36573,106217,73150,73212,23809,82406,249891⟩,
 ⟨6630,6666,36558,106261,73120,73182,23796,82463,249928⟩,
 ⟨6667,6699,36544,106300,73092,73154,23784,82514,249961⟩,
 ⟨6700,6729,36532,106338,73067,73129,23774,82562,249991⟩,
 ⟨6730,6757,36520,106371,73044,73107,23764,82605,250019⟩,
 ⟨6758,6782,36510,106400,73023,73085,23755,82643,250044⟩,
 ⟨6783,6805,36500,106428,73004,73066,23747,82679,250067⟩,
 ⟨6806,6828,36491,106456,72986,73048,23739,82715,250090⟩,
 ⟨6829,6848,36482,106480,72968,73030,23732,82746,250110⟩,
 ⟨6849,6868,36474,106505,72952,73015,23725,82778,250130⟩,
 ⟨6869,6886,36467,106527,72937,72999,23719,82806,250148⟩,
 ⟨6887,6903,36460,106547,72923,72985,23713,82832,250165⟩,
 ⟨6904,6918,36453,106566,72909,72972,23708,82856,250180⟩,
 ⟨6919,6932,36447,106583,72898,72960,23703,82878,250194⟩,
 ⟨6933,6946,36442,106599,72887,72949,23698,82899,250208⟩,
 ⟨6947,6958,36436,106615,72876,72938,23694,82919,250220⟩,
 ⟨6959,6972,36431,106631,72866,72929,23689,82940,250234⟩,
 ⟨6973,6984,36426,106646,72855,72918,23685,82959,250246⟩,
 ⟨6985,6996,36421,106661,72845,72908,23681,82978,250258⟩,
 ⟨6997,7007,36416,106674,72836,72899,23677,82995,250269⟩,
 ⟨7008,7018,36412,106687,72827,72890,23673,83012,250280⟩,
 ⟨7019,7028,36407,106701,72818,72881,23670,83029,250290⟩,
 ⟨7029,7039,36403,106713,72810,72873,23666,83045,250301⟩,
 ⟨7040,7048,36399,106725,72801,72864,23663,83060,250310⟩,
 ⟨7049,7057,36395,106736,72794,72857,23660,83074,250319⟩,
 ⟨7058,7066,36392,106747,72787,72850,23657,83088,250328⟩,
 ⟨7067,7074,36388,106756,72780,72842,23654,83100,250336⟩,
 ⟨7075,7082,36385,106765,72773,72836,23651,83112,250344⟩,
 ⟨7083,7090,36382,106776,72767,72830,23648,83126,250352⟩,
 ⟨7091,7097,36378,106784,72760,72823,23646,83136,250359⟩,
 ⟨7098,7105,36376,106794,72755,72817,23643,83149,250367⟩,
 ⟨7106,7112,36372,106803,72748,72811,23641,83160,250374⟩,
 ⟨7113,7120,36369,106812,72742,72805,23638,83172,250382⟩,
 ⟨7121,7127,36366,106822,72736,72799,23636,83184,250389⟩,
 ⟨7128,7134,36363,106829,72730,72793,23633,83194,250396⟩,
 ⟨7135,7141,36360,106838,72724,72787,23631,83205,250403⟩,
 ⟨7142,7147,36358,106846,72719,72782,23629,83215,250409⟩,
 ⟨7148,7153,36355,106854,72714,72777,23627,83225,250415⟩,
 ⟨7154,7159,36353,106861,72709,72772,23625,83234,250421⟩,
 ⟨7160,7165,36350,106869,72704,72767,23623,83244,250427⟩,
 ⟨7166,7171,36348,106876,72699,72762,23621,83253,250433⟩,
 ⟨7172,7176,36345,106881,72694,72757,23619,83260,250438⟩,
 ⟨7177,7182,36343,106889,72690,72753,23617,83270,250444⟩,
 ⟨7183,7188,36341,106897,72685,72748,23615,83280,250450⟩,
 ⟨7189,7194,36338,106904,72680,72743,23613,83289,250456⟩,
 ⟨7195,7199,36336,106909,72675,72738,23611,83296,250461⟩,
 ⟨7200,7205,36334,106917,72671,72734,23609,83306,250467⟩,
 ⟨7206,7211,36331,106924,72666,72729,23607,83315,250473⟩,
 ⟨7212,7217,36329,106932,72661,72724,23605,83325,250479⟩,
 ⟨7218,7223,36326,106939,72656,72719,23603,83334,250485⟩,
 ⟨7224,7229,36324,106947,72651,72714,23601,83344,250491⟩,
 ⟨7230,7234,36321,106952,72646,72709,23599,83351,250496⟩,
 ⟨7235,7240,36319,106960,72642,72705,23597,83361,250502⟩,
 ⟨7241,7246,36317,106967,72637,72700,23595,83370,250508⟩,
 ⟨7247,7252,36314,106975,72632,72695,23593,83380,250514⟩,
 ⟨7253,7258,36312,106982,72627,72690,23591,83389,250520⟩,
 ⟨7259,7263,36309,106987,72622,72685,23589,83396,250525⟩,
 ⟨7264,7267,36307,106994,72618,72681,23588,83404,250529⟩,
 ⟨7268,7272,36306,106999,72615,72678,23586,83411,250534⟩,
 ⟨7273,7278,36303,107006,72610,72674,23584,83420,250540⟩,
 ⟨7279,7284,36301,107014,72605,72669,23582,83430,250546⟩,
 ⟨7285,7290,36298,107021,72600,72664,23580,83439,250552⟩,
 ⟨7291,7296,36296,107029,72595,72659,23578,83449,250558⟩,
 ⟨7297,7302,36293,107036,72590,72654,23576,83458,250564⟩,
 ⟨7303,7308,36291,107044,72585,72649,23574,83468,250570⟩,
 ⟨7309,7313,36288,107049,72580,72644,23572,83475,250575⟩,
 ⟨7314,7317,36286,107055,72576,72639,23571,83482,250579⟩,
 ⟨7318,7322,36285,107060,72573,72636,23569,83489,250584⟩,
 ⟨7323,7326,36283,107067,72569,72632,23568,83497,250588⟩,
 ⟨7327,7331,36281,107072,72565,72628,23566,83504,250593⟩,
 ⟨7332,7337,36279,107079,72561,72624,23564,83513,250599⟩,
 ⟨7338,7343,36276,107087,72556,72619,23562,83523,250605⟩,
 ⟨7344,7349,36274,107094,72551,72614,23560,83532,250611⟩,
 ⟨7350,7354,36271,107100,72546,72609,23558,83540,250616⟩,
 ⟨7355,7358,36269,107106,72542,72605,23557,83547,250620⟩,
 ⟨7359,7364,36267,107113,72538,72601,23555,83556,250626⟩,
 ⟨7365,7370,36265,107121,72533,72596,23553,83566,250632⟩,
 ⟨7371,7376,36262,107128,72528,72591,23551,83575,250638⟩,
 ⟨7377,7381,36260,107133,72523,72586,23549,83582,250643⟩,
 ⟨7382,7387,36258,107141,72519,72582,23547,83592,250649⟩,
 ⟨7388,7393,36255,107149,72514,72577,23545,83602,250655⟩,
 ⟨7394,7399,36252,107156,72508,72572,23543,83611,250661⟩,
 ⟨7400,7405,36250,107164,72503,72567,23541,83621,250667⟩,
 ⟨7406,7411,36247,107171,72498,72562,23539,83630,250673⟩,
 ⟨7412,7417,36245,107179,72493,72556,23537,83640,250679⟩,
 ⟨7418,7423,36242,107186,72488,72551,23535,83649,250685⟩,
 ⟨7424,7429,36240,107194,72483,72546,23533,83659,250691⟩,
 ⟨7430,7435,36237,107201,72478,72541,23531,83668,250697⟩,
 ⟨7436,7441,36235,107209,72473,72536,23529,83678,250703⟩,
 ⟨7442,7447,36232,107216,72467,72531,23527,83687,250709⟩,
 ⟨7448,7453,36229,107224,72462,72526,23525,83697,250715⟩,
 ⟨7454,7461,36227,107233,72457,72521,23522,83709,250723⟩,
 ⟨7462,7468,36223,107243,72450,72514,23520,83721,250730⟩,
 ⟨7469,7476,36220,107252,72444,72508,23517,83733,250738⟩,
 ⟨7477,7484,36217,107262,72437,72501,23514,83746,250746⟩,
 ⟨7485,7492,36213,107273,72430,72494,23512,83759,250754⟩,
 ⟨7493,7500,36210,107282,72424,72487,23509,83771,250762⟩,
 ⟨7501,7508,36207,107291,72417,72480,23506,83783,250770⟩,
 ⟨7509,7517,36203,107302,72410,72473,23503,83797,250779⟩,
 ⟨7518,7526,36199,107313,72402,72465,23500,83811,250788⟩,
 ⟨7527,7535,36195,107324,72394,72458,23497,83825,250797⟩,
 ⟨7536,7545,36191,107338,72386,72450,23494,83842,250807⟩,
 ⟨7546,7554,36187,107349,72378,72441,23491,83856,250816⟩,
 ⟨7555,7565,36183,107362,72370,72433,23487,83873,250827⟩,
 ⟨7566,7577,36178,107377,72360,72424,23483,83892,250839⟩,
 ⟨7578,7588,36173,107390,72350,72413,23479,83909,250850⟩,
 ⟨7589,7600,36168,107406,72340,72404,23475,83929,250862⟩,
 ⟨7601,7613,36163,107422,72329,72393,23471,83949,250875⟩,
 ⟨7614,7625,36157,107437,72318,72382,23467,83968,250887⟩,
 ⟨7626,7639,36152,107455,72307,72371,23462,83991,250901⟩,
 ⟨7640,7653,36146,107473,72295,72359,23458,84013,250915⟩,
 ⟨7654,7667,36140,107490,72283,72346,23453,84035,250929⟩,
 ⟨7668,7682,36133,107508,72270,72334,23448,84058,250944⟩,
 ⟨7683,7699,36127,107529,72257,72321,23442,84085,250961⟩,
 ⟨7700,7717,36119,107552,72242,72305,23436,84114,250979⟩,
 ⟨7718,7736,36111,107576,72226,72289,23430,84144,250998⟩,
 ⟨7737,7757,36102,107602,72208,72272,23423,84177,251019⟩,
 ⟨7758,7778,36093,107629,72190,72253,23416,84211,251040⟩,
 ⟨7779,7802,36084,107658,72171,72235,23408,84248,251064⟩,
 ⟨7803,7827,36073,107691,72149,72213,23400,84289,251089⟩,
 ⟨7828,7854,36061,107725,72126,72190,23391,84332,251116⟩,
 ⟨7855,7884,36049,107762,72101,72166,23381,84379,251146⟩,
 ⟨7885,7917,36035,107803,72074,72138,23370,84431,251179⟩,
 ⟨7918,7951,36020,107847,72044,72108,23359,84486,251213⟩,
 ⟨7952,7990,36004,107895,72012,72076,23346,84547,251252⟩,
 ⟨7991,8033,35986,107950,71976,72040,23332,84616,251295⟩,
 ⟨8034,8080,35966,108011,71935,72000,23317,84692,251342⟩,
 ⟨8081,8133,35944,108076,71891,71956,23299,84775,251395⟩,
 ⟨8134,8192,35919,108151,71841,71905,23280,84869,251454⟩,
 ⟨8193,8200,35890,108124,71784,71849,23266,84856,251462⟩,
 ⟨8201,8211,35886,108138,71776,71841,23263,84873,251473⟩,
 ⟨8212,8223,35881,108153,71766,71830,23259,84892,251485⟩,
 ⟨8224,8236,35875,108171,71754,71819,23255,84914,251498⟩,
 ⟨8237,8251,35869,108189,71742,71806,23250,84937,251513⟩,
 ⟨8252,8269,35862,108212,71727,71792,23244,84966,251531⟩,
 ⟨8270,8289,35853,108239,71709,71774,23238,84999,251551⟩,
 ⟨8290,8313,35843,108268,71690,71755,23230,85036,251575⟩,
 ⟨8314,8341,35831,108304,71666,71731,23221,85081,251603⟩,
 ⟨8342,8373,35818,108346,71639,71704,23211,85133,251635⟩,
 ⟨8374,8410,35802,108393,71608,71672,23199,85192,251672⟩,
 ⟨8411,8452,35784,108445,71573,71636,23185,85258,251714⟩,
 ⟨8453,8499,35763,108506,71533,71594,23170,85334,251761⟩,
 ⟨8500,8554,35739,108575,71487,71547,23152,85421,251816⟩,
 ⟨8555,8619,35711,108658,71433,71491,23131,85525,251881⟩,
 ⟨8620,8694,35678,108754,71370,71425,23107,85645,251956⟩,
 ⟨8695,8782,35639,108867,71295,71348,23079,85786,252044⟩,
 ⟨8783,8888,35593,109002,71207,71256,23045,85955,252150⟩,
 ⟨8889,9016,35537,109169,71099,71144,23005,86162,252278⟩,
 ⟨9017,9174,35468,109372,70966,71006,22955,86415,252436⟩,
 ⟨9175,9371,35381,109630,70799,70833,22894,86734,252633⟩,
 ⟨9372,9625,35270,109963,70585,70611,22816,87145,252887⟩,
 ⟨9626,9853,35122,110197,70301,70316,22727,87468,253115⟩,
 ⟨9854,9900,34985,110096,70038,70042,22664,87430,253162⟩,
 ⟨9901,9957,34956,110167,69982,69984,22646,87519,253219⟩,
 ⟨9958,10037,34921,110273,69915,69914,22622,87649,253299⟩,
 ⟨10038,10149,34871,110424,69819,69814,22589,87833,253411⟩,
 ⟨10150,10309,34800,110641,69683,69673,22542,88097,253571⟩,
 ⟨10310,10541,34697,110955,69485,69467,22475,88478,253803⟩,
 ⟨10542,10885,34543,111426,69191,69161,22377,89047,254147⟩,
 ⟨10886,11415,34306,112160,68738,68687,22230,89928,254677⟩,
 ⟨11416,12281,33918,113384,67997,67913,22000,91382,255543⟩,
 ⟨12282,12764,33220,113498,66668,66520,21701,91795,256026⟩,
 ⟨12765,13000,32792,113473,65856,65666,21530,91941,256262⟩,
 ⟨13001,13500,32571,114233,65440,65227,21416,92815,256762⟩,
 ⟨13501,13747,32079,116254,64512,64244,21167,95085,262144⟩,
 ⟨13748,14435,31821,117132,64028,64000,21050,96080,262144⟩,
 ⟨14436,15443,31049,118037,62587,64000,20770,97265,262144⟩,
 ⟨15444,16157,31008,118038,60110,64000,20378,97658,262144⟩,
 ⟨16158,16686,31008,118038,58249,64000,20087,97949,262144⟩,
 ⟨16687,17090,31008,118038,56816,64000,19865,98171,262144⟩,
 ⟨17091,17406,31008,118037,55691,64000,19691,98344,262144⟩,
 ⟨17407,17659,31008,118037,54792,64000,19552,98483,262144⟩,
 ⟨17660,17863,31008,118038,54061,64000,19440,98596,262144⟩,
 ⟨17864,18028,31008,118037,53463,64000,19349,98686,262144⟩,
 ⟨18029,18165,31008,118038,52975,64000,19274,98762,262144⟩,
 ⟨18166,18278,31008,118038,52566,64000,19212,98824,262144⟩,
 ⟨18279,18372,31008,118037,52227,64000,19160,98875,262144⟩,
 ⟨18373,18450,31008,118037,51942,64000,19117,98918,262144⟩,
 ⟨18451,18516,31008,118038,51706,64000,19081,98955,262144⟩,
 ⟨18517,18572,31008,118037,51504,64000,19050,98985,262144⟩,
 ⟨18573,18620,31008,118038,51333,64000,19024,99012,262144⟩,
 ⟨18621,18660,31008,118038,51186,64000,19002,99034,262144⟩,
 ⟨18661,18692,31008,118037,51063,64000,18984,99051,262144⟩,
 ⟨18693,18720,31008,118038,50964,64000,18969,99067,262144⟩,
 ⟨18721,18743,31008,118037,50878,64000,18956,99079,262144⟩,
 ⟨18744,18763,31008,118037,50807,64000,18945,99090,262144⟩,
 ⟨18764,18781,31008,118037,50745,64000,18935,99100,262144⟩,
 ⟨18782,18796,31008,118038,50689,64000,18927,99109,262144⟩,
 ⟨18797,18809,31008,118038,50643,64000,18920,99116,262144⟩,
 ⟨18810,18820,31008,118038,50603,64000,18914,99122,262144⟩,
 ⟨18821,18829,31008,118038,50569,64000,18909,99127,262144⟩,
 ⟨18830,18838,31008,118038,50541,64000,18904,99132,262144⟩,
 ⟨18839,18845,31008,118037,50513,64000,18900,99135,262144⟩,
 ⟨18846,18851,31008,118038,50491,64000,18897,99139,262144⟩,
 ⟨18852,18856,31008,118038,50472,64000,18894,99142,262144⟩,
 ⟨18857,18860,31008,118038,50457,64000,18892,99144,262144⟩,
 ⟨18861,18863,31008,118037,50444,64000,18890,99145,262144⟩,
 ⟨18864,18867,31008,118038,50435,64000,18888,99148,262144⟩,
 ⟨18868,18869,31008,118038,50422,64000,18887,99149,262144⟩,
 ⟨18870,18871,31008,118038,50416,64000,18886,99150,262144⟩,
 ⟨18872,18872,31008,118037,50410,64000,18885,99150,262144⟩,
 ⟨18873,18874,31008,118037,50407,64000,18884,99151,262144⟩,
 ⟨18875,18876,31008,118038,50401,64000,18883,99153,262144⟩,
 ⟨18877,18878,31008,118038,50394,64000,18882,99154,262144⟩,
 ⟨18879,18880,31008,118038,50388,64000,18881,99155,262144⟩]
set_option maxHeartbeats 16000000 in
private theorem anB:chain 0 table=true:=by decide+kernel
theorem amE{d:ℕ}(hd:d≤18880):
  ∃r:bon,r.amg∧r.lo≤d∧d≤r.hi:=
 amI anB (Nat.zero_le d) hd
structure Valid(r:bon) (d:ℕ):Prop where
 good:r.amg
 left:r.lo≤d
 right:d≤r.hi
theorem valid{d:ℕ}(hd:d≤18880):∃r:bon,r.Valid d:=by
 obtain⟨r,hr,h₁,h₂⟩:=amE hd
 exact⟨r,hr,h₁,h₂⟩
namespace Valid
variable{r:bon}{d:ℕ}(h:r.Valid d)
include h in
theorem aay:
  d≤18880∧31008≤r.x∧r.x≤37212 ∧
  95000≤r.c∧r.c+1≤118040∧49584≤r.agK∧64000≤r.graph ∧
  18880<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<64988 ∧
  r.alpha+r.beta+2=r.c:=by
 obtain⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩:=h.good
 exact⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩
include h in
theorem anE:r.c+2≤118040:=h.good.2.2.2.2.2.1
include h in
/-- The two pole estimates share a surcharge. Charge the larger loss
    against the actual width at the left endpoint of this row. -/
theorem amH:r.wt d+21000000≤(r.x-18880)*(r.agK+1240):=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 have hw:r.wt d≤r.wt r.lo:=
  Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
 exact(Nat.add_le_add_right hw _).trans hp.1
include h in
/-- The adjusted surface charge and the first coordinate of this row
    must be multiplied before taking the maximum over all rows. -/
theorem anc:(r.c+1)*(r.agK+1240)≤89000^2:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.1
include h in
theorem af6:r.agK≤75541:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.1
include h in
theorem amU:79000*r.agK+(r.c+1)*1380≤6101300000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.2.1
include h in
theorem anl:77000*r.agK+(r.c+1)*1510≤77000*75521+1510*100000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.2.2
include h in
theorem af7:
  r.wt d<r.agK*(r.x-18880) ∧
  r.wt d+1100010≤r.graph*(r.x-18880) ∧
  (r.c+1)*r.agK+118040<7770000000 ∧
  (r.c+1)*r.graph*r.graph≤573680000000000 ∧
  (r.x+d+2)*1000000+r.wt d≤51000000000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,h5,_⟩:=h.good
 have hw:r.wt d≤r.wt r.lo:=
  Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
 have hr:r.x+d+2≤r.x+r.hi+2:=
  Nat.add_le_add_right (Nat.add_le_add_left h.right _) _
 exact⟨lt_of_le_of_lt hw h1,(Nat.add_le_add_right hw _).trans h2,h3,h4,
  (Nat.add_le_add (Nat.mul_le_mul_right 1000000 hr) hw).trans h5⟩
include h in
theorem determinant{y:ℕ}(ha:r.alpha≤y)(hb:y≤r.beta):
  y*y+2*y+10≤r.c*(y-18880)+d*d:=by
 obtain⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩:=h.good
 have h2:=Nat.mul_le_mul h.left h.left
 have h4:r.c*18880+r.c*(y-18880)=r.c*y:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h5:r.c*18880+r.c*(r.alpha-18880)=r.c*r.alpha:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h6:y*y+r.alpha*r.beta≤y*r.alpha+y*r.beta:=by
  have hm:=Nat.mul_le_mul_left (r.beta-y) ha
  rw[Nat.sub_mul,Nat.sub_mul] at hm
  have h₁:=Nat.mul_le_mul_right r.alpha hb
  have h₂:=Nat.mul_le_mul_right y hb
  rw[mul_comm r.beta r.alpha] at h₁ hm
  rw[mul_comm r.beta y] at h₂ hm
  omega
 have h7:r.c*y=y*r.alpha+y*r.beta+2*y:=by rw[←he];ring
 have h8:r.c*r.alpha=r.alpha*r.alpha+r.alpha*r.beta+2*r.alpha:=by rw[←he];ring
 omega
end Valid
end bon
end aaa
end
section
/-! The crossing bound for the weighted miss fraction, and the terminal
inequality excluding the rectangular Taylor minor with additional order. -/
noncomputable section
namespace aaa.bon
private theorem amQ{m c H h u t μ:ℝ}
  (hm:0< m)(hc:0≤c)(hcm:c≤ m)(hh:h≤H)
  (hμ:h≤ m*μ)(hprice:(u+H-t)*m≤c*H):
  u+h-t≤c*μ:=by
 apply le_of_mul_le_mul_right _ hm
 have h1:=mul_le_mul_of_nonneg_left hμ hc
 have h2:=mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hh)
 linarith only[h1,h2,hprice]
namespace Valid
variable{r:bon}{d:ℕ}(h:r.Valid d)
include h in
/-- An additional match improves the minor order and can be charged as
a fractional miss. On the lower rows this gives a direct crossing bound. -/
theorem ami{n μ u δ:ℝ}
  (hu:u≤64988+d)(hn:n≤262144)(hμ:0≤μ)(hle:μ≤1)
  (hδ:0≤δ)(hfloor:u-2≤n*μ)
  (hbulk:d≤13500→μ≤1/3→n*(1-μ)≤178276+4*δ):
  u-2≤(r.cross:ℝ)*(μ+δ/120000):=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩:=h.good
 rcases hcr with hfull | ⟨hsmall,hcross⟩
 · rw[hfull,Nat.cast_ofNat]
   linarith only[hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
 have hc:(r.cross:ℝ)=178276+(64986+r.hi:ℝ):=by exact_mod_cast hcross
 have hl:(243262:ℝ)≤r.cross:=by
  linarith only[hc,Nat.cast_nonneg (α:=ℝ) r.hi]
 have ha:u-2≤64986+(r.hi:ℝ):=by
  have hd:(d:ℝ)≤r.hi:=by exact_mod_cast h.right
  linarith only[hu,hd]
 have hx:=mul_le_mul_of_nonneg_right hl hδ
 rcases le_or_gt μ (1/3) with hm|hm
 · have hb:=hbulk (h.right.trans hsmall) hm
   have h₁:=mul_le_mul_of_nonneg_right hfloor (sub_nonneg.mpr hle)
   have h₂:=mul_le_mul_of_nonneg_right hb hμ
   have h₃:=mul_le_mul_of_nonneg_right ha hμ
   have h₄:=mul_le_mul_of_nonneg_right hm hδ
   have h₅:=congrArg (fun v:ℝ=>v*μ) hc
   linarith only[h₁,h₂,h₃,h₄,h₅,hx,hδ]
 · have hh:(r.hi:ℝ)≤13500:=by exact_mod_cast hsmall
   linarith only[ha,hh,hm,hx,hδ,mul_le_mul_of_nonneg_right hl hμ]
include h in
theorem am5{μ h':ℝ}
  (hmax:h'≤64988+d)(hbound:h'-2≤r.cross*μ):
  (r.alpha:ℝ)+h'-64986≤r.c*μ:=by
 obtain⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩:=h.good
 have hm:(0:ℝ)<r.cross:=by exact_mod_cast (show 0<r.cross by omega)
 have hm':(64986:ℝ)+r.hi≤r.cross:=by exact_mod_cast hh
 have hh':h'-2≤(64986:ℝ)+r.hi:=by
  have h':(d:ℝ)≤r.hi:=by exact_mod_cast h.right
  linarith only[h',hmax]
 have hp':((r.alpha:ℝ)+r.hi+2)*r.cross≤(r.c:ℝ)*(64986+r.hi):=by
  exact_mod_cast hp
 have hfinal:=amQ (u:=(r.alpha:ℝ)) (t:=64984) (c:=(r.c:ℝ))
  hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only[hp'])
 linarith only[hfinal]
include h in
theorem impossible{μ u s:ℝ}
  (hs:s≤r.alpha)(hu:u≤64988+d)(hcross:u-2≤(r.cross:ℝ)*μ)
  (hminor:(r.c:ℝ)*(s-18880+(r.beta-s)*μ) ≤
   s*s-(d:ℝ)*d+2*s+(r.beta-s)*(s+u-64987)):False:=by
 obtain⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩:=h.aay
 have hA:(r.alpha:ℝ)≤r.beta:=by exact_mod_cast hb.le
 have he':(r.alpha:ℝ)+r.beta+2=r.c:=by exact_mod_cast he
 have amJ:=h.determinant (le_refl _) hb.le
 have hl:(r.alpha:ℝ)*r.alpha+2*r.alpha+10 ≤
   (r.c:ℝ)*((r.alpha-18880:ℕ):ℝ)+(d:ℝ)*d:=by exact_mod_cast amJ
 rw[Nat.cast_sub ha.le,Nat.cast_ofNat] at hl
 have h1:=mul_le_mul_of_nonneg_left (h.am5 hu hcross)
  (sub_nonneg.mpr (hs.trans hA))
 have h2:=congrArg (fun x:ℝ=>x*(s-r.alpha)) he'
 linarith only[hminor,hl,h1,h2,hs,hA]
end Valid
end aaa.bon
end
end
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
abbrev f2H:ℚ:=adI.Entry.aES
abbrev f2I:ℚ:=adI.Entry.aFf
structure MidSetup(f:Family) (y:K→ Coord→E) where
 basis:f.bom
 rate:bon
 afn:rate.Valid basis.d
 ι:K →+* E
 base:E
 d:Derivation ℤ E E
 jets:afR f ι base d y f.aaR 3 2130706433
 abd:aCO f.aaR y 144500 63000 144500 (fun _ _=>True) f2H
structure bGa(k:Type) [Field k] [Algebra (Polynomial k) E]
  (f:Family)(y:K→ Coord→E) extends MidSetup f y where
 aj4:base=algebraMap (Polynomial k) E Polynomial.X
 properties:afT k d ι 2130706433
 supply':aCO f.aaR y 7619 3284 7619 (aEs k f.aaR y 7619) f2I
theorem bGa.afc(g:bGa k f y)(hS:S⊆f.aaR):
  afR f g.ι (ν Polynomial.X) g.d y S 3 2130706433:=by
 rw[←g.aj4]
 exact g.jets.sub hS le_rfl
end aaa.aeP
namespace aaa.adI.Entry
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
theorem aS1(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤132168):
  ∀(_:aCO fam.aaR (ajD E ρ fam) 144500 63000 144500 (fun _ _=>True) aES)
   (_:aCO fam.aaR (ajD E ρ fam) 7619 3284 7619 (aEs k fam.aaR (ajD E ρ fam) 7619) aFf),
  Nonempty (bGa k fam (ajD E ρ fam)):=by
 intro long short
 obtain⟨δ,hd⟩:=auD k E
 obtain⟨B⟩:=fam.f2F hdeg
 obtain⟨rate,hr⟩:=bon.valid B.range
 exact⟨⟨⟨B,rate,hr,(afd E).comp ρ,ν Polynomial.X,δ,aS3 ρ hd fam,
  long⟩,rfl,aS2 ρ hd,short⟩⟩
end aaa.adI.Entry
end
end
section
section
section
/-! Sum any sequence with vanishing fifth differences from just five samples. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def aQA(n:ℕ)(f:ℕ→ℤ):=
 ∀i:ℕ,i+5<n→f (i+5)+10*f (i+3)+5*f (i+1) =
   f i+5*f (i+4)+10*f (i+2)
def interp(a b c d e p q r s t:ℤ):ℤ:=
 a*p+b*(q-p)+c*(r-2*q+p)+d*(s-3*r+3*q-p)+e*(t-4*s+6*r-4*q+p)
def mid(n:ℕ)(f:ℕ→ℤ):=
 interp n (n.choose 2) (n.choose 3) (n.choose 4) (n.choose 5) (f 0) (f 1) (f 2) (f 3) (f 4)
theorem aRd{f:ℕ→ℤ}(h:aQA (n+1) f):
  mid (n+1) f=mid n (fun i=>f (i+1))+f 0:=by
 have he:(n.choose 5:ℤ)*(f 5+10*f 3+5*f 1-(f 0+5*f 4+10*f 2))=0:=by
  by_cases hn:5≤n
  · rw[h 0 (by omega),sub_self,mul_zero]
  rw[Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
 unfold mid interp
 simp only[show ∀i,(n+1).choose (i+1)=n.choose i+n.choose (i+1) from
  fun i=>Nat.choose_succ_succ' n i,Nat.choose_one_right]
 push_cast
 linear_combination -he
theorem aRc{f:ℕ→ℤ}(h:aQA n f):
  mid n f= ∑i∈range n,f i:=by
 induction n generalizing f with
 | zero=>simp[mid,interp]
 | succ n ih=>
  rw[aRd h,sum_range_succ',ih]
  intro i hi
  simpa only[Nat.add_right_comm _ 1] using h (i+1) (by omega)
end aaa.aae
end
end
section
/-! An integer-pair evaluator for sums over polynomial progressions. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
abbrev aQB:=ℕ×ℕ
def amt(x:aQB):ℤ:=(x.1:ℤ)-x.2
def aQ4(x:aQB):aQB:=(x.2,x.1)
def aRe(x y:aQB):aQB:=(x.1+y.1,x.2+y.2)
def aRs(x y:aQB):aQB:=(x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)
def aRt(f:ℕ→aQB):ℕ→aQB
 | 0=>(0,0)
 | n+1=>aRe (aRt f n) (f n)
theorem aQL(x:aQB):amt (aQ4 x)= -amt x:=by
 unfold amt aQ4;dsimp only;ring
theorem aQO(x y:aQB):amt (aRe x y)=amt x+amt y:=by
 unfold amt aRe;dsimp only;push_cast;ring
theorem aQU(x y:aQB):amt (aRs x y)=amt x*amt y:=by
 unfold amt aRs;dsimp only;push_cast;ring
theorem aQV(f:ℕ→aQB)(n:ℕ):
  amt (aRt f n)= ∑i∈range n,amt (f i):=by
 induction n with
 | zero=>simp[aRt,amt]
 | succ n ih=>rw[aRt,aQO,ih,sum_range_succ]
def bin(n k:ℕ):=n.descFactorial k/k.factorial
def aAd(n:ℕ)(f:ℕ→aQB):aQB:=
 if n=0 then (0,0) else
 let b:=bin n 2
 let c:=bin n 3
 let d:=bin n 4
 let e:=bin n 5
 aRe (aRs (n+c+e,b+d) (f 0))
  (aRe (aRs (b+3*d,2*c+4*e) (f 1))
   (aRe (aRs (c+6*e,3*d) (f 2))
    (aRe (aRs (d,4*e) (f 3)) (aRs (e,0) (f 4)))))
theorem aQR{f:ℕ→aQB}(h:aQA n (fun i=>amt (f i))):
  amt (aAd n f)= ∑i∈range n,amt (f i):=by
 by_cases hn:n=0
 · subst n;simp[aAd,amt]
 rw[aAd,ite_eq_right hn,←aRc h]
 simp only[aQO,aQU,bin,←Nat.choose_eq_descFactorial_div_factorial,mid,interp]
 unfold amt
 push_cast
 ring
end aaa.aae
end
end
section
/-! Split an arbitrary finite interval by periods, then use the five-sample formula in each residue. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def aQ9(n m r:ℕ):=(n+m-1-r)/m
theorem aRa(hm:0< m):j<aQ9 n m r↔r+m*j<n:=by
 change j+1≤(n+m-1-r)/m↔_
 rw[Nat.le_div_iff_mul_le hm,Nat.add_mul,one_mul,mul_comm j m]
 omega
theorem aQX{M:Type} [AddCommMonoid M](hm:0< m)(f:ℕ→M)(n:ℕ):
  ∑r∈range m,∑j∈range (aQ9 n m r),f (r+m*j)= ∑i∈range n,f i:=by
 rw[sum_sigma']
 refine sum_bij' (fun x _=>x.1+m*x.2) (fun i _=>⟨i%m,i/m⟩) ?_ ?_ ?_ ?_ ?_
 · intro x hx
   exact mem_range.mpr ((aRa hm).mp (mem_range.mp (mem_sigma.mp hx).2))
 · intro i hi
   exact mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt i hm),mem_range.mpr
    ((aRa hm).mpr (by rw[Nat.mod_add_div];exact mem_range.mp hi))⟩
 · rintro ⟨r,j⟩ hx
   have hr:r< m:=mem_range.mp (mem_sigma.mp hx).1
   dsimp only
   rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt hr,zero_add]
 · exact fun i _=>Nat.mod_add_div i m
 exact fun _ _=>rfl
def grouped(n m:ℕ)(f:ℕ→aQB):=
 if n=0 then (0,0) else
  aRt (fun r=>aAd (aQ9 n m r) (fun i=>f (r+m*i))) m
theorem aQM{f:ℕ→aQB}(hm:0< m)
  (h:∀r:ℕ,r< m→aQA (aQ9 n m r) (fun i=>amt (f (r+m*i)))):
  amt (grouped n m f)= ∑i∈range n,amt (f i):=by
 by_cases hn:n=0
 · subst n;simp[grouped,amt]
 rw[grouped,ite_eq_right hn,aQV,←aQX hm (fun i=>amt (f i)) n]
 exact sum_congr rfl fun r hr=>aQR (h r (mem_range.mp hr))
end aaa.aae
end
end
section
/-! Integral evaluator for the three truncation terms. Every expression is a difference of naturals. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def aQ0:ℕ→ℕ
 | 0=>54 | 1=>32 | 2=>118 | 3=>0 | 4=>86 | _=>64
theorem aRf(r:ℕ):(aQ0 r:ℤ)-54=aQZ r:=by
 by_cases hr:r<5
 · interval_cases r<;>decide
 obtain⟨r,rfl⟩:∃i,r=i+5:=⟨r-5,by omega⟩
 rfl
def aQC(x:ℕ):aQB:=
 (18*x*(x+2)^2*(x+4)+54*(x%2),0)
def aQE(x:ℕ):aQB:=
 (9*x^2*(x+2)^2+27*(x%2)*(1+2*x),18*x*(x+2)^2)
def aQD(x:ℕ):aQB:=
 (2*x^4+72*x+aQ0 (x%6),8*x^3+12*x^2+32*(x%3)*x+54)
theorem aQN(x:ℕ):
  amt (aQC x)=18*(x:ℤ)*(x+2)^2*(x+4)+54*(x%2:ℕ):=by
 simp only[aQC,amt];push_cast;ring
theorem aQW(x:ℕ):
  amt (aQE x)=9*(x:ℤ)*(x-2)*(x+2)^2+27*(x%2:ℕ)*(1+2*x):=by
 simp only[aQE,amt];push_cast;ring
theorem aQT(x:ℕ):
  amt (aQD x)=2*(x:ℤ)^4-8*x^3-12*x^2+(72-32*(x%3:ℕ))*x+aQZ (x%6):=by
 simp only[aQD,amt,←aRf];push_cast;ring
def aQI(f:ℕ→aQB)(x y:ℕ):aQB:=
 if y≤x then f (x-y) else (0,0)
theorem aQJ{F:ℤ→ℤ}{f:ℕ→aQB}(ht:∀x:ℕ,amt (f x)=F x)
  (hn:∀x:ℤ,x<0→F x=0)(x y:ℕ):
  amt (aQI f x y)=F ((x:ℤ)-y):=by
 unfold aQI
 split
 · rw[ht,Nat.cast_sub (by assumption)]
 rw[hn _ (by omega)]
 rfl
theorem aQF:∀x:ℕ,amt (aQC x)=aQ3 x:=by
 intro x
 rw[aQN,aQ3,ite_eq_left (by omega)]
 push_cast
 rfl
theorem aQH:∀x:ℕ,amt (aQE x)=aRm x:=by
 intro x
 rw[aQW,aRm,ite_eq_left (by omega)]
 push_cast
 rfl
theorem aQG:∀x:ℕ,amt (aQD x)=aRr x:=by
 intro x
 rw[aQT,aRr,ite_eq_left (by omega)]
 push_cast
 rw[show((x:ℤ)%6).toNat=x%6 by omega]
end aaa.aae
end
end
section
/-! The full integer two-cap count as the sum of four signed contributions. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def aQ5:ℕ→ℕ
 | 0=>864 | 1=>660 | 2=>672 | 3=>756 | 4=>768 | _=>564
def aQ6:ℕ→ℕ
 | 0=>360 | 1=>446 | 2=>424 | 3=>414 | 4=>392 | _=>478
def aQ7:ℕ→ℕ
 | 0=>864 | 1=>655 | 2=>608 | 3=>783 | 4=>736 | _=>527
def aRn(a b:ℕ):aQB:=
 let r:=b%6
 (a*(24*b^3+252*b^2+792*b+aQ5 r)+b*aQ6 r+aQ7 r,11*b^4+94*b^3+132*b^2)
def aRl(a b:ℕ):aQB:=
 aRe (aRe (aRn a b) (aQI aQC b (a+1)))
  (aRe (aQ4 (aQI aQE b (2*(a+1)))) (aQI aQD b (3*(a+1))))
theorem aQS(a b:ℕ):
  amt (aRn a b) =
   a*(24*(b:ℤ)^3+252*b^2+792*b+aQ5 (b%6))+b*aQ6 (b%6)+aQ7 (b%6)
   -(11*b^4+94*b^3+132*b^2):=by
 simp only[amt,aRn]
 push_cast
 ring
theorem grade_eq(hr:r<6):
  (aQ5 r:ℚ)=azu r∧(aQ6 r:ℚ)=azv r∧(aQ7 r:ℚ)=azw r:=by
 interval_cases r<;>norm_num[aQ5,aQ6,aQ7,azu,azv,azw]
theorem source_eq(a b:ℕ):
  (amt (aRn a b):ℚ)=864*aos a b (b%6):=by
 obtain⟨ha,hb,hc⟩:=grade_eq (show b%6<6 by omega)
 rw[aQS]
 unfold aos quartic
 push_cast
 rw[ha,hb,hc]
 ring
theorem aQP(a b:ℕ):amt (aRl a b)=864*raw 1 3 a b:=by
 simp only[aRl,aQO,aQL,
  aQJ aQF (fun x hx=>by rw[aQ3,ite_eq_right hx.not_ge]),
  aQJ aQH (fun x hx=>by rw[aRm,ite_eq_right hx.not_ge]),
  aQJ aQG (fun x hx=>by rw[aRr,ite_eq_right hx.not_ge])]
 apply Int.cast_injective (α:=ℚ)
 push_cast
 rw[source_eq,aRg,extra]
 push_cast
 ring
end aaa.aae
end
end
section
/-! Fourth differences on affine sequences. Residues remain fixed along each lane. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem aQA.transfer{f g:ℕ→ℤ}(h:aQA n g)
  (he:∀i:ℕ,i<n→f i=g i):aQA n f:=by
 intro i hi
 rw[he _ hi,he (i+3) (by omega),he (i+1) (by omega),he i (by omega),
  he (i+4) (by omega),he (i+2) (by omega)]
 exact h i hi
theorem aRb{x:ℕ}{z t:ℤ}(hx:(x:ℤ)=z+m*t):
  x%m=(z%m).toNat:=by
 rw[←Int.toNat_natCast (x%m)]
 simp only[Int.natCast_emod,hx,Int.add_mul_emod_self_left]
def Regular(m:ℕ)(f:ℕ→aQB):=
 ∀{n:ℕ} {x:ℕ→ℕ} (z t:ℤ),
  (∀i:ℕ,i<n→(x i:ℤ)=z+m*(i*t))→aQA n (fun i=>amt (f (x i)))
theorem aRh:Regular 2 aQC:=by
 intro n x z t hx
 let r:=(z%2).toNat
 apply aQA.transfer (g:=fun i=>
  let y:ℤ:=z+2*(i*t)
  18*y*(y+2)^2*(y+4)+54*r)
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw[aQN,aRb (m:=2) (hx i hi),hx i hi]
 rfl
theorem aRk:Regular 2 aQE:=by
 intro n x z t hx
 let r:=(z%2).toNat
 apply aQA.transfer (g:=fun i=>
  let y:ℤ:=z+2*(i*t)
  9*y*(y-2)*(y+2)^2+27*r*(1+2*y))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw[aQW,aRb (m:=2) (hx i hi),hx i hi]
 rfl
theorem aRj:Regular 6 aQD:=by
 intro n x z t hx
 let r:=(z%6).toNat
 let s:=(z%3).toNat
 apply aQA.transfer (g:=fun i=>
  let y:ℤ:=z+6*(i*t)
  2*y^4-8*y^3-12*y^2+(72-32*s)*y+aQZ r)
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 have he:(x i:ℤ)=z+(↑(3:ℕ):ℤ)*(2*(i*t)):=by rw[hx i hi];push_cast;ring
 rw[aQT,aRb (m:=6) (hx i hi),aRb (m:=3) he,hx i hi]
 rfl
end aaa.aae
end
end
/- AsterSourceSum71 -/
section
/-! Sum the main term, which is affine in the first cap and quartic in both caps. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem aRi{x y:ℕ→ℕ}(a b z t:ℤ)
  (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
  (hy:∀i:ℕ,i<n→(y i:ℤ)=z+(↑(6:ℕ):ℤ)*(i*t)):
  aQA n (fun i=>amt (aRn (x i) (y i))):=by
 let r:=(z%6).toNat
 apply aQA.transfer (g:=fun i=>
  let w:ℤ:=z+6*(i*t)
  (a+i*b)*(24*w^3+252*w^2+792*w+aQ5 r)+w*aQ6 r+aQ7 r
   -(11*w^4+94*w^3+132*w^2))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw[aQS,aRb (m:=6) (hy i hi)]
 push_cast
 rw[hx i hi,hy i hi]
 rfl
theorem aQ8{x y:ℕ→ℕ}(a b z t:ℤ)
  (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
  (hy:∀i:ℕ,i<n→(y i:ℤ)=z+i*t):
  amt (grouped n 6 (fun i=>aRn (x i) (y i))) =
   ∑i∈range n,amt (aRn (x i) (y i)):=by
 apply aQM Dp
 intro r _
 apply aRi (a+r*b) (6*b) (z+r*t) t
 · intro i hi
   rw[hx _ ((aRa Dp).mp hi)];push_cast;ring
 intro i hi
 rw[hy _ ((aRa Dp).mp hi)];push_cast;ring
theorem Regular.group{f:ℕ→aQB}{x:ℕ→ℕ}(h:Regular m f)(hm:0< m)
  (z t:ℤ)(hx:∀i:ℕ,i<n→(x i:ℤ)=z+i*t):
  amt (grouped n m (fun i=>f (x i)))= ∑i∈range n,amt (f (x i)):=by
 apply aQM hm
 intro r _
 apply h (z+r*t) t
 intro i hi
 rw[hx _ ((aRa hm).mp hi)];push_cast;ring
end aaa.aae
end
end
section
/-! Exact clipping of a progression to the nonnegative part of an affine function. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def enter(a b p q:ℕ):=
 if q<p then (b-a+(p-q)-1)/(p-q) else 0
def leave(a b p q n:ℕ):=
 if p<q then min n ((a+(q-p)-b)/(q-p))
  else if p=q∧a<b then 0 else n
theorem clip(a b p q i n:ℕ):
  enter a b p q≤ i∧i<leave a b p q n↔i<n∧b+i*q≤a+i*p:=by
 unfold enter leave
 rcases lt_trichotomy p q with h|rfl|h
 · rw[ite_eq_right h.not_gt,ite_eq_left h,lt_min_iff,Nat.lt_iff_add_one_le,
    Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (show 0<q-p by omega),
    Nat.add_mul,one_mul,Nat.mul_sub]
   have he:=Nat.mul_le_mul_left i h.le
   omega
 · split_ifs<;>omega
 rw[ite_eq_left h,ite_eq_right h.not_gt,ite_eq_right (by omega),
  ←not_lt,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le (show 0<p-q by omega),
  Nat.add_mul,one_mul,Nat.mul_sub]
 have he:=Nat.mul_le_mul_left i h.le
 omega
theorem aRo{M:Type} [AddCommMonoid M]{lo hi:ℕ}{g:ℕ→M}
  (hc:∀i:ℕ,lo≤ i→i<hi→i<n)
  (hz:∀i:ℕ,i<n→ ¬(lo≤ i∧i<hi)→ g i=0):
  ∑i∈range (hi-lo),g (lo+i)= ∑j∈range n,g j:=by
 let s:=(range n).filter (fun j=>lo≤j∧j<hi)
 have he: ∑i∈range (hi-lo),g (lo+i)= ∑j∈s,g j:=by
  refine sum_bij' (fun x _=>lo+x) (fun y _=>y-lo) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
  · intro x hx
    rw[mem_range] at hx
    exact mem_filter.mpr ⟨mem_range.mpr (hc _ (by omega) (by omega)),by omega⟩
  · intro y hy
    have:=(mem_filter.mp hy).2
    rw[mem_range];omega
  · intros;omega
  intro y hy
  have:=(mem_filter.mp hy).2
  omega
 rw[he]
 refine sum_subset (filter_subset _ _) fun i hi hn=>hz i (mem_range.mp hi) ?_
 exact fun h=>hn (mem_filter.mpr ⟨hi,h⟩)
end aaa.aae
end
end
section
/-! Evaluate one truncation term over a whole progression by restricting to its nonzero interval. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def clipped(f:ℕ→aQB)(m a b p q n:ℕ):aQB:=
 let lo:=enter a b p q
 let hi:=leave a b p q n
 grouped (hi-lo) m (fun i=>f (a+(lo+i)*p-(b+(lo+i)*q)))
theorem aQK{f:ℕ→aQB}(hf:Regular m f)(hm:0< m)
  {x y:ℕ→ℕ}(hxy:∀i:ℕ,i<n→x i+(b+i*q)=y i+(a+i*p)):
  amt (clipped f m a b p q n)= ∑i∈range n,amt (aQI f (x i) (y i)):=by
 let lo:=enter a b p q
 let hi:=leave a b p q n
 have hc:∀i:ℕ,lo≤ i→i<hi→i<n∧b+i*q≤a+i*p:=
  fun i h₁ h₂=>(clip a b p q i n).mp ⟨h₁,h₂⟩
 have hz:∀i:ℕ,i<n→ ¬(lo≤ i∧i<hi)→amt (aQI f (x i) (y i))=0:=by
  intro i hn hi
  rw[clip] at hi
  have:=hxy i hn
  rw[aQI,ite_eq_right (by omega)]
  rfl
 rw[←aRo (hi:=hi) (lo:=lo) (fun i h₁ h₂=>(hc i h₁ h₂).1) hz]
 unfold clipped
 dsimp only
 rw[hf.group hm (a+(lo:ℤ)*p-(b+(lo:ℤ)*q)) ((p:ℤ)-q)]
 · refine sum_congr rfl fun i hi'=> ?_
   rw[mem_range] at hi'
   obtain⟨hn,he⟩:=hc (lo+i) (by omega) (by omega)
   have hh:=hxy (lo+i) hn
   rw[aQI,ite_eq_left (by omega),show x (lo+i)-y (lo+i)=a+(lo+i)*p-(b+(lo+i)*q) by omega]
 intro i hi'
 obtain⟨_,he⟩:=hc (lo+i) (by omega) (by omega)
 rw[Nat.cast_sub he]
 push_cast
 ring
end aaa.aae
end
end
section
/-! Exact sum of the two-cap count along an affine progression of nonnegative caps. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def running(a w b u n:ℕ):aQB:=
 aRe (aRe (grouped n 6 (fun i=>aRn (a-i*b) (w-i*u)))
  (clipped aQC 2 w (a+1) b u n))
  (aRe (aQ4 (clipped aQE 2 w (2*(a+1)) (2*b) u n))
   (clipped aQD 6 w (3*(a+1)) (3*b) u n))
theorem aQQ(ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w):
  amt (running a w b u n)= ∑i∈range n,amt (aRl (a-i*b) (w-i*u)):=by
 have hs:=aQ8 (x:=fun i=>a-i*b) (y:=fun i=>w-i*u) (n:=n)
  a (-(b:ℤ)) w (-(u:ℤ))
  (fun i hi=>by rw[Nat.cast_sub (ha i hi)];push_cast;ring)
  (fun i hi=>by rw[Nat.cast_sub (hw i hi)];push_cast;ring)
 have hx:∀i:ℕ,i<n→w-i*u+(a+1+i*u)=(a-i*b+1)+(w+i*b):=by
  intro i hi
  have:=ha i hi
  have:=hw i hi
  omega
 have h₁:=aQK (x:=fun i=>w-i*u) (y:=fun i=>a-i*b+1)
  (a:=w) (b:=a+1) (p:=b) (q:=u) aRh Dp hx
 have hh (t:ℕ):∀i:ℕ,i<n→w-i*u+(t*(a+1)+i*u)=t*(a-i*b+1)+(w+i*(t*b)):=by
  intro i hi
  have he:=Nat.sub_add_cancel (hw i hi)
  have hf:=congrArg (fun v=>t*v) (Nat.sub_add_cancel (ha i hi))
  linarith only[he,hf]
 have h₂:=aQK (x:=fun i=>w-i*u) (y:=fun i=>2*(a-i*b+1))
  (a:=w) (b:=2*(a+1)) (p:=2*b) (q:=u) aRk Dp (hh 2)
 have h₃:=aQK (x:=fun i=>w-i*u) (y:=fun i=>3*(a-i*b+1))
  (a:=w) (b:=3*(a+1)) (p:=3*b) (q:=u) aRj Dp (hh 3)
 simp only[running,aRl,aQO,aQL,hs,h₁,h₂,h₃,sum_add_distrib,sum_neg_distrib]
end aaa.aae
end
end
section
/-! Tail occupancy at a constant rate of decrease in both caps. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
def aQ1(a w c d:ℕ):aQB:=
 if c≤a∧d≤w then aRl (a-c) (w-d) else (0,0)
theorem aQ2(a w c d:ℕ):amt (aQ1 a w c d)=864*aDc a w c d:=by
 unfold aQ1 aDc
 split
 · rw[aQP,azx (aBX aCj) (aBY aCj) Dp]
 simp[amt]
def aRp(a w b u n:ℕ):=
 running (a-b) (w-u) b u (min n (min (a/b) (w/u)))
theorem aRq(hb:0<b)(hu:0<u)(a w n:ℕ):
  amt (aRp a w b u n) =
   864*∑i∈range n,(aDc a w ((i+1)*b) ((i+1)*u):ℤ):=by
 let m:=min n (min (a/b) (w/u))
 have hc (i:ℕ):i< m↔i<n∧(i+1)*b≤a∧(i+1)*u≤w:=by
  unfold m
  rw[lt_min_iff,lt_min_iff,←Nat.le_div_iff_mul_le hb,←Nat.le_div_iff_mul_le hu]
  rfl
 have ha (i:ℕ) (hi:i<m):i*b≤a-b:=by
  have:=((hc i).mp hi).2.1
  rw[Nat.add_mul,one_mul] at this
  omega
 have hw (i:ℕ) (hi:i<m):i*u≤w-u:=by
  have:=((hc i).mp hi).2.2
  rw[Nat.add_mul,one_mul] at this
  omega
 change amt (running (a-b) (w-u) b u m)=_
 rw[aQQ ha hw,mul_sum]
 refine Eq.trans ?_ (sum_subset (range_mono (show m≤n from min_le_left ..)) ?_)
 · refine sum_congr rfl fun i hi=> ?_
   obtain⟨_,hg⟩:=(hc i).mp (mem_range.mp hi)
   rw[←aQ2,aQ1,ite_eq_left hg,Nat.add_mul,Nat.add_mul,one_mul,one_mul]
   rw[show a-(i*b+b)=a-b-i*b by omega,show w-(i*u+u)=w-u-i*u by omega]
 intro i hi hn
 rw[mem_range] at hi hn
 rw[hc] at hn
 rw[aDc,ite_eq_right (by tauto)]
 simp
end aaa.aaq
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
section
/-! Exact occupancy with a prescribed number of initial rows at the unshifted rate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
/-- Evaluate a long prefix in residue classes, by the same quartic
formula as for the tail. Keep direct addition on short prefixes. -/
def headI(a w b u z:ℕ):aQB:=
 if z≤24 then aRt (fun i=>aQ1 a w ((i+1)*b) ((i+1)*u)) z
 else aRp a w b u z
theorem aRR(hb:0<b)(hu:0<u)(a w z:ℕ):
  amt (headI a w b u z) =
  ∑i∈range z,amt (aQ1 a w ((i+1)*b) ((i+1)*u)):=by
 unfold headI
 split
 · exact aQV _ _
 rw[aRq hb hu,mul_sum]
 exact sum_congr rfl (fun _ _=>(aQ2 ..).symm)
def aRH(a w b u r t z:ℕ):aQB:=
 aRe (headI a w b u z)
  (aRp (a-z*b) (w-z*u) (b+r) (u+t) (a-z))
def aRY(a w b u r t z:ℕ):=
 let x:=aRH a w b u r t z
 (x.1-x.2)/864
theorem aSd(ha:z*b≤a)(hw:z*u≤w)(r t i:ℕ):
  aDR a w b u r t z (z+i+1) =
   aDc (a-z*b) (w-z*u) ((i+1)*(b+r)) ((i+1)*(u+t)):=by
 rw[aDR,show z+i+1-z=i+1 by omega,
  show(i+1)*r+(z+i+1)*b=z*b+(i+1)*(b+r) by ring,
  show(i+1)*t+(z+i+1)*u=z*u+(i+1)*(u+t) by ring]
 unfold aDc
 simp only[show z*b+(i+1)*(b+r)≤a↔(i+1)*(b+r)≤a-z*b by omega,
  show z*u+(i+1)*(u+t)≤w↔(i+1)*(u+t)≤w-z*u by omega,
  Nat.sub_add_eq]
theorem aRI(hb:0<b)(hu:0<u)(ha:z*b≤a)(hw:z*u≤w)(r t:ℕ):
  amt (aRH a w b u r t z)=864*aDE a w b u r t z a:=by
 have hz:=(Nat.le_mul_of_pos_right z hb).trans ha
 have he:∀f:ℕ→ℕ,∑i∈range a,f i=(∑i∈range z,f i)+
   ∑j∈range (a-z),f (z+j):=fun f=>by
  rw[←sum_range_add,Nat.add_sub_of_le hz]
 rw[aRH,aQO,aRR hb hu,aRq (by omega) (by omega),aDE,he]
 simp only[Nat.cast_add,Nat.cast_sum,mul_add,aSd ha hw]
 congr 1
 rw[mul_sum]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[aQ2,aDR,Nat.sub_eq_zero_of_le (show i+1≤z from hi)]
 simp
theorem aRZ(hb:0<b)(hu:0<u)(ha:z*b≤a)(hw:z*u≤w)(r t:ℕ):
  aRY a w b u r t z=aDE a w b u r t z a:=by
 have he:=aRI hb hu ha hw r t
 unfold amt at he
 unfold aRY
 dsimp only
 omega
end aaa.aaq
end
end
section
/-! Five evaluations suffice for each truncated cubic or quartic cost. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
variable{k:ℕ}
/-- Sum a positive part by telescoping two natural polynomials. The last
argument of each polynomial stays nonnegative, including the zero term. -/
private theorem aSk(P Q:ℕ→ℕ)(d:ℕ)(hd:0<d)(hk:0<k)
  (z n m:ℕ)(hm:0< m)
  (step:∀x,P (x+k)+Q x=Q (x+k)+P x+d*x^m):
  (P (z+k)+Q (z+k-min n (z/k+1)*k) -
    (Q (z+k)+P (z+k-min n (z/k+1)*k)))/d =
   ∑i∈range n,(z-i*k)^m:=by
 have total (l:ℕ) (hl:l≤z/k+1):
   P (z+k)+Q (z+k-l*k) =
    Q (z+k)+P (z+k-l*k)+d*(∑i∈range l,(z-i*k)^m):=by
  induction l with
  | zero=>simp[add_comm]
  | succ l ih=>
   have he:=ih (by omega)
   have hz:l*k≤z:=(Nat.le_div_iff_mul_le hk).mp (by omega)
   have hb:=step (z-l*k)
   rw[show z+k-l*k=z-l*k+k by omega] at he
   rw[show z+k-(l+1)*k=z-l*k by rw[Nat.add_mul,one_mul];omega,
     sum_range_succ,Nat.mul_add]
   omega
 have hh:=total (min n (z/k+1)) (min_le_right ..)
 rw[hh,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hd]
 refine sum_subset (range_mono (min_le_left ..)) fun i hi hn=> ?_
 rw[mem_range] at hi hn
 have hx:z< i*k:=by
  rw[←not_le, ←Nat.le_div_iff_mul_le hk]
  omega
 rw[Nat.sub_eq_zero_of_le hx.le,zero_pow hm.ne']
def aRK(k x:ℕ):=6*x^5+10*k^2*x^3
def aRJ(k x:ℕ):=15*k*x^4+k^4*x
def aSo(k x:ℕ):=x^4+k^2*x^2
def aSn(k x:ℕ):=2*k*x^3
def aR3(z k n m:ℕ):=
 let x:=z+k
 let y:=x-(n-(n-(z/k+1)))*k
 if m=4∧0<k then
  (aRK k x+aRJ k y-(aRJ k x+aRK k y))/(30*k)
 else if m=3∧0<k then
  (aSo k x+aSn k y-(aSn k x+aSo k y))/(4*k)
 else
  let g:=aAd (min n (z/k+1)) (fun i=>((z-i*k)^m,0))
  g.1-g.2
theorem aR4(hk:0<k)(hm:m=3∨m=4)(z n:ℕ):
  aR3 z k n m= ∑i∈range n,(z-i*k)^m:=by
 dsimp only[aR3]
 have low (i j:ℕ):i-(i-j)=min i j:=by omega
 rw[low]
 rcases hm with rfl|rfl
 · rw[ite_eq_right (by omega),ite_eq_left (And.intro rfl hk)]
   apply aSk _ _ _ (by omega) hk _ _ _ (by decide)
   intro x
   unfold aSo aSn
   ring
 rw[ite_eq_left (And.intro rfl hk)]
 apply aSk _ _ _ (by omega) hk _ _ _ (by decide)
 intro x
 unfold aRK aRJ
 ring
theorem aR6(hk:0<k)(hm:m=3∨m=4)(z n:ℕ):
  (aR3 z k n m:ℚ)=powers z k n m:=by
 rw[aR4 hk hm,powers,Nat.cast_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[Nat.cast_pow]
 by_cases h:i*k≤z
 · rw[Nat.cast_sub h,Nat.cast_mul,max_eq_right]
   exact sub_nonneg.mpr (by exact_mod_cast h)
 rw[Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_left]
 exact sub_nonpos.mpr (by exact_mod_cast (show z≤ i*k by omega))
end aaa.aaq
end
end
section
/-! Clear the denominator of the translated quartic. This covers centers to the left of zero. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
variable{f q k:ℕ}
theorem aRx(a b:ℕ):
  ((a-b:ℕ):ℚ)=max 0 ((a:ℚ)-b):=by
 by_cases he:b≤a
 · rw[Nat.cast_sub he,max_eq_right (sub_nonneg.mpr (by exact_mod_cast he))]
 rw[Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,
  max_eq_left (sub_nonpos.mpr (by exact_mod_cast (show a≤b by omega)))]
theorem aR5(hk:0<k)(hf:0<f)(z q n:ℕ):
  (aR3 (z*f-q) (k*f) n 4:ℚ) =
   powers (z-(q:ℚ)/f) k n 4*(f:ℚ)^4:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 rw[aR4 (Nat.mul_pos hk hf) (Or.inr rfl),powers,sum_mul,Nat.cast_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[Nat.cast_pow,←Nat.sub_add_eq,aRx,←mul_pow,max_mul_of_nonneg _ _ hf'.le,
  zero_mul]
 push_cast
 rw[sub_mul,sub_mul,div_mul_cancel₀ _ hf'.ne']
 congr 2
 ring
def aRW(h:ℕ):=24*720*h^2
theorem aRP(hk:0<k)(h z n:ℕ):
  aaL h z k n=(aR3 z k n 4:ℚ)/aRW h:=by
 rw[aaL,←aR6 hk (Or.inr rfl),aRW]
 norm_num
theorem aRQ(hk:0<k)(hf:0<f)(h z q n:ℕ):
  aaL h (z-(q:ℚ)/(2*f)) k n =
   (aR3 (z*(2*f)-q) (k*(2*f)) n 4:ℚ)/(aRW h*(2*f:ℚ)^4):=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 rw[aaL,aR5 hk (show 0<2*f by omega),aRW]
 push_cast
 rw[mul_div_mul_right _ _ (by positivity:(2*(f:ℚ))^4≠0)]
 norm_num
end aaa.aaq
end
end
section
/-! One-unit rounding brackets for the costs and centered costs. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
variable{f q k h:ℕ}
def Step(n:ℕ)(x:ℚ):=(n:ℚ)≤x∧x≤(n:ℚ)+1
theorem aRv(a:ℕ)(hb:0<b):Step (a/b) ((a:ℚ)/b):=by
 have hb':(0:ℚ)<b:=by exact_mod_cast hb
 constructor
 · rw[le_div_iff₀ hb']
   exact_mod_cast Nat.div_mul_le_self a b
 rw[div_le_iff₀ hb']
 have h₁:a<(a/b+1)*b:=by
  by_contra! hn
  have:=(Nat.le_div_iff_mul_le hb).mpr hn
  omega
 exact_mod_cast h₁.le
def aRN(h z k n:ℕ):=aR3 z k n 4/aRW h
def aSb(h z k f q n:ℕ):=
 aR3 z k n 4*f/(aRW h*q)
def aRy(h z k f q n:ℕ):=
 aR3 (z*(2*f)-q) (k*(2*f)) n 4*f/(aRW h*(2*f)^4*q)
theorem aRX(hh:0<h):0<aRW h:=by unfold aRW;positivity
theorem aRO(hh:0<h)(hk:0<k)(z n:ℕ):
  Step (aRN h z k n) (aaL h z k n):=by
 rw[aRN,aRP hk]
 exact aRv _ (aRX hh)
theorem aSc(hh:0<h)(hk:0<k)(hf:0<f)(hq:0<q)(z n:ℕ):
  Step (aSb h z k f q n) (aaL h z k n/((q:ℚ)/f)):=by
 rw[aSb,aRP hk]
 rw[div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
 have he:=aRv (aR3 z k n 4*f) (Nat.mul_pos (aRX hh) hq)
 simpa only[Nat.cast_mul] using he
theorem aRz(hh:0<h)(hk:0<k)(hf:0<f)(hq:0<q)(z n:ℕ):
  Step (aRy h z k f q n) (basic h z k ((q:ℚ)/f) n):=by
 rw[aRy,basic,div_div,show(q:ℚ)/(f*2)=(q:ℚ)/(2*f) by ring,
  aRQ hk hf]
 have hx:=aRX hh
 rw[div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
 have he:=aRv (aR3 (z*(2*f)-q) (k*(2*f)) n 4*f)
  (show 0<aRW h*(2*f)^4*q by positivity)
 simpa only[Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using he
end aaa.aaq
end
end
section
/-! Reserve the rounded base payment, then spend the residual allowance on singular samples. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
variable{A f κ k h:ℕ}{x:ℚ}
def aR7(h z k n:ℕ):=
 (z*aR3 z k n 3-aR3 z k n 4)/(6*720*k*h^2)+1
theorem aR8(hh:0<h)(hk:0<k)(z n:ℕ):
  aDI h z k n≤aR7 h z k n:=by
 have he:=(aRv (z*aR3 z k n 3-aR3 z k n 4)
  (show 0<6*720*k*h^2 by positivity)).2
 rw[aR7,Nat.cast_add,Nat.cast_one]
 refine le_trans ?_ he
 rw[aDI,←aR6 hk (Or.inl rfl),←aR6 hk (Or.inr rfl),
  aRx,Nat.cast_mul]
 simp only[Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 exact div_le_div_of_nonneg_right (le_max_right ..) (by positivity)
def budget:=946424705200236623709
theorem aRw:(budget:ℚ)<aES:=by norm_num[budget,aES]
def pay(A a κ d f:ℕ):=(budget-A-a-2)*d/(κ*f)
theorem aR2(hd:0<d)(hf:0<f)(ha:A+a+2≤budget)
  (hx:Step a x)(κ:ℕ):
  (A:ℚ)+x+κ*pay A a κ d f/((d:ℚ)/f)<aES:=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:pay A a κ d f*(κ*f)≤(budget-A-a-2)*d:=Nat.div_mul_le_self ..
 have he:(pay A a κ d f:ℚ)*(κ*f)≤((budget-A-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(κ:ℚ)*pay A a κ d f/((d:ℚ)/f)≤((budget-A-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(A:ℚ)+a+2+((budget-A-a-2:ℕ):ℚ)=(budget:ℚ):=by
  exact_mod_cast (show A+a+2+(budget-A-a-2)=budget by omega)
 linarith only[ha',hx.2,ht',aRw]
end aaa.aaq
end
end
section
/-! A single integer test covers either excess estimate from the centered quartic. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
variable{A f κ k h p q:ℕ}{x y:ℚ}
def aR9(b p t q d:ℕ):=
 p≤t∨p^2*q≤4*b*t*d
instance:Decidable (aR9 b p t q d):=by unfold aR9;infer_instance
theorem aR9.sound(ht:aR9 b p t q d)(hf:0<f)
  (hp:x≤p)(hx:0≤x)(hb:Step b y):
  x≤t∨x^2*((q:ℚ)/f)≤4*y*t*((d:ℚ)/f):=by
 rcases ht with ht|ht
 · left;exact hp.trans (by exact_mod_cast ht)
 right
 rw[←mul_div_assoc,←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have ht':(p:ℚ)^2*q≤4*(b:ℚ)*t*d:=by exact_mod_cast ht
 exact(mul_le_mul_of_nonneg_right (sq_le_sq₀ hx (hx.trans hp) |>.mpr hp)
  (Nat.cast_nonneg q)).trans (ht'.trans
   (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb.1 (by norm_num)) (Nat.cast_nonneg t)) (Nat.cast_nonneg d)))
def aRA(A h k c z d f κ n:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=aRy h z g f q n
 A+b+2≤budget∧aR9 b (aR7 h z g n) (pay A b κ d f) q d
instance:Decidable (aRA A h k c z d f κ n):=by
 unfold aRA;dsimp only;infer_instance
theorem aRu(hf:0<f)(c d:ℕ):
  (((c*f+d:ℕ):ℚ)/f)=c+(d:ℚ)/f:=by
 push_cast
 rw[add_div,mul_div_cancel_right₀ _ (by positivity)]
theorem aRA.sound(hg:aRA A h k c z d f κ n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ aES:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=aRz hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (aR8 hh (show 0<k+c by omega) z n)
  (aDJ (by positivity) z h n) hb
 rw[aRu hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 exact(aCW (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m).valid hr (aR2 hd hf ha hb κ)
end aaa.aaq
end
end
section
/-! Test a singular multiplicity directly, or pay for the entire tail with one comparison. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
variable{A f κ k h p q e:ℕ}{x y:ℚ}
theorem aSl(hx:Step u x)(hy:Step v y)
  (he:d*(u+1)≤d*(e*v)+p):
  d*(x-e*y)≤(p:ℚ):=by
 have he':(d:ℚ)*(u+1)≤d*(e*v)+p:=by exact_mod_cast he
 have h₁:=mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg (α:=ℚ) d)
 have h₂:=mul_le_mul_of_nonneg_left hy.1 (show 0≤(d:ℚ)*e by positivity)
 linarith only[he',h₁,h₂]
def aRT(a h k c z d f n t e:ℕ):=
 d*(a+1)≤d*(e*aSb h z (k+e*c) f (c*f+e*d) n)+t*c*e*(e-1)*f
def aR1(h k c z d f n t e:ℕ):=
 d*(aRN h z (k+c) n+1) ≤
  d*aRN h z (k+e*c) n+t*c*(c*f+d)*e*(e-1)
instance:Decidable (aRT a h k c z d f n t e):=by unfold aRT;infer_instance
instance:Decidable (aR1 h k c z d f n t e):=by unfold aR1;infer_instance
theorem aRT.sound(hg:aRT (aSb h z (k+c) f (c*f+d) n) h k c z d f n t e)
  (hh:0<h)(hk:0<k)(hd:0<d)(hf:0<f)(he:2≤e):
  (d:ℚ)/f*(aaL h z (k+c) n/(c+(d:ℚ)/f)-e*aaL h z (k+e*c) n/(c+e*((d:ℚ)/f))) ≤
   (t:ℚ)*c*e*((e:ℚ)-1):=by
 have hi:=aSl (aSc hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n)
  (aSc hh (show 0<k+e*c by omega) hf (show 0<c*f+e*d by positivity) z n)
  (d:=d) (e:=e) (p:=t*c*e*(e-1)*f) hg
 rw[aRu hf,aRu hf] at hi
 push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 simpa only[←mul_div_assoc] using hi
theorem aR1.sound(hg:aR1 h k c z d f n t e)(hh:0<h)
  (hk:0<k)(hf:0<f)(he:2≤e):
  (d:ℚ)/f*(aaL h z (k+c) n-aaL h z (k+e*c) n) ≤
   (t:ℚ)*c*(c+(d:ℚ)/f)*e*((e:ℚ)-1):=by
 have hg':=hg
 unfold aR1 at hg'
 have hi:=aSl (aRO hh (show 0<k+c by omega) z n)
  (aRO hh (show 0<k+e*c by omega) z n)
  (d:=d) (e:=1) (p:=t*c*(c*f+d)*e*(e-1)) (by simpa using hg')
 push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
 rw[one_mul] at hi
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 refine hi.trans_eq ?_
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 field_simp
end aaa.aaq
end
end
section
/-! Integer certificate for a full endpoint, with either centered or split bounds. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
variable{A f κ k h:ℕ}
def aSj(A h k c z d f κ n m l:ℕ):=
 let b:=aSb h z (k+c) f (c*f+d) n
 let t:=pay A b κ d f
 0<c∧2≤ m∧A+b+2≤budget ∧
  check (fun i=>decide (aRT b h k c z d f n t (i+2))) (m-2)=true ∧
  (m≤l→aR1 h k c z d f n t m)
instance:Decidable (aSj A h k c z d f κ n m l):=by unfold aSj;dsimp only;infer_instance
theorem aSj.sound(hg:aSj A h k c z d f κ n m l)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f):
  Valid h k c z ((d:ℚ)/f) n l A κ aES:=by
 obtain⟨hc,hm,ha,hi,ho⟩:=hg
 have hb:=aSc hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 rw[aRu hf,Nat.cast_add] at hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 refine(aD4 (by positivity:(0:ℚ)<c) hr (by positivity:(0:ℚ)<h) hm
  (Nat.cast_nonneg (pay A (aSb h z (k+c) f (c*f+d) n) κ d f))
  ?_ ?_).valid hr (aR2 hd hf ha hb κ)
 · intro e he he'
   obtain⟨i,rfl⟩:∃i,e=i+2:=⟨e-2,by omega⟩
   exact aRT.sound (of_decide_eq_true (checked hi (show i<m-2 by omega))) hh hk hd hf he
 exact fun hm'=>(ho hm').sound hh hk hf hm
def aSq(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j≤2 then aRA A h k c z d f κ n else aSj A h k c z d f κ n (j-2) l)
instance:Decidable (aSq A h k c z d f κ n l j):=by unfold aSq;infer_instance
theorem aSq.sound(hg:aSq A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ aES:=by
 obtain⟨hh,hk,hd,hf,he⟩:=hg
 split at he
 · exact aRA.sound he hh hk hd hf l
 exact aSj.sound he hh hk hd hf
end aaa.aaq
end
end
section
/-! Clearing the two denominators in the common endpoint error margin. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
variable{f κ p q ε:ℕ}
theorem aRF(n f:ℕ):density f n=(↑(720*n:ℕ):ℚ)/f:=by
 rw[density,div_mul_eq_mul_div,Nat.cast_mul,Nat.cast_ofNat]
theorem aRV(hf:0<f)(hq:0<q)
  (hh:117765*y*p*(2*(720*n)+κ*f)≤ε^2*f*(q*2*f)):
  117765*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have he:117765*(y:ℚ)*p*(2*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*2*f):=by exact_mod_cast hh
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
 rw[aRF,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]
theorem aRS(hq:0<q)(hh:144503*20*q≤p*s):
  ((144500+3:ℕ):ℚ)*20≤(p:ℚ)/q*s:=by
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rw[div_mul_eq_mul_div,le_div_iff₀ hq']
 exact_mod_cast hh
theorem aSs(hq:0<q)(hh:63003*q≤p*v):
  ((63000+3:ℕ):ℚ)≤(p:ℚ)/q*v:=by
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rw[div_mul_eq_mul_div,le_div_iff₀ hq']
 exact_mod_cast hh
end aaa.aaq
end
end
section
/-! Endpoint test using only natural operations. The occupation and all row payments are evaluated internally. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
variable{f κ p q ε:ℕ}
variable{L₀:ℕ}
def aRM(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=mv b u s b u
 let c:=mv b u s r t
 let y:=mv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*ajQ u≤ s∧40*b≤ s+40∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*ajQ u ∧
  117765*y*p*(2*(720*n)+κ*f)≤ε^2*f*(q*2*f) ∧
  aSq (aRY 144500 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ (aDe 144500 r z L₀) m j
instance:Decidable (aRM b u r t z n m L₀ s f κ ε p q j):=by
 unfold aRM;dsimp only;infer_instance
theorem aRM.sound(hg:aRM b u r t z n m L₀ s f κ ε p q j):
  Gate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) aES:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  aRS hq hh,aSs hq ht,?_,?_,le_rfl⟩
 · rw[←aPv hs]
   exact_mod_cast hg'.1
 · rw[←ajK hs]
   exact_mod_cast hk
 · rw[←ajK hs]
   exact aRV hg'.2.2.2.1 hq he
 rw[←aPv hs,←ajK hs,←ajK hs,←ajK hs,aRF,
  ←aRZ hb hu ha hw]
 have hh':Valid (hv b u s) (mv b u s b u) (mv b u s r t)
   (↑(mv b u s 144503 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (aDe 144500 r z L₀) m (aRY 144500 63000 b u r t z) κ aES:=aSq.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
end aaa.aaq
end
end
section
/-! Width windows share an error radius and a singular budget. The short-scale test is needed at only the left endpoint. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
structure aj0 where
 lo:ℕ
 hi:ℕ
 left:ℕ
 right:ℕ
 eps:ℕ
 first:ℕ
 last:ℕ
variable{D:aj0}{f:ℕ}
def aSu(D:aj0)(u r t z n f:ℕ):=
 let κ:=max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=ajQ u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤251∧0<D.eps ∧
  aRM D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  aRM D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (aSu D u r t z n f):=by
 unfold aSu;dsimp only;infer_instance
theorem aSu.sound(h:aSu D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  aEj 144500 63000 b u r t z n f aES:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact aEj.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv
/-- If the initial segment already exhausts a box, later
shifts have no effect on its occupancy. -/
theorem aR0{a w b u z:ℕ}
  (h:¬ (z*b≤a∧z*u≤w))(r t n:ℕ):
  aDE a w b u r t z n=aDE a w b u 0 0 0 n:=by
 refine sum_congr rfl fun i _=> ?_
 by_cases h₁:i+1≤z
 · simp[aDR,Nat.sub_eq_zero_of_le h₁]
 have hb:=Nat.mul_le_mul_right b (le_of_not_ge h₁)
 have hu:=Nat.mul_le_mul_right u (le_of_not_ge h₁)
 have hp:¬ ((i+1-z)*r+(i+1)*b≤a∧(i+1-z)*t+(i+1)*u≤w):=by omega
 have hq:¬ ((i+1)*b≤a∧(i+1)*u≤w):=by omega
 unfold aDR aDc
 rw[if_neg hp]
 simp only[Nat.mul_zero,Nat.zero_add,if_neg hq]
private theorem aRC(l:ℕ)(hi:l*46315<16660167134212416409):l*46315<16660167134212416409:=hi
def asH(l u r t z:ℕ):=
 0<l∧0<u ∧
  (if z*l≤7619∧z*u≤3284 then aRY 7619 3284 l u r t z
   else aRY 7619 3284 l u 0 0 0)*46315<16660167134212416409
instance:Decidable (asH l u r t z):=by unfold asH;infer_instance
theorem asH.sound(h:asH l u r t z)(hl:l≤b):
  (aDE 7619 3284 b u r t z 7619:ℚ)<aFf:=by
 obtain⟨hb,hu,hh⟩:=h
 replace hh:=aRC _ hh
 refine lt_of_le_of_lt (Nat.cast_le.mpr (aE1 hl ..)) ?_
 split at hh
 · rename_i ha
   rw[←aRZ hb hu ha.1 ha.2,aFf,lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh
 · rename_i ha
   rw[aR0 ha,←aRZ hb hu (by simp) (by simp),aFf,
     lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh
theorem aRG(h:b≤v)(u:ℕ):fee b u b u≤fee v u v u:=by
 unfold fee mv ajL
 dsimp only
 gcongr
end aaa.aaq
end
end
section
/-! Coverage of consecutive width windows for one index, in the original field or after conjugation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
variable{D:aj0}{aEG:Bool}{L:List aj0}
def aSa(W:aEl)(aEG:Bool)(u:ℕ):=W.agx (if aEG then 2*u else u)
def aSm(W:aEl)(aEG:Bool)(u:ℕ)(D:aj0):=
 let n:=aSa W aEG u
 if aEG=true∧D.first=0 then Below D.hi u D.hi u n
 else if aEG=false∧(D.hi≤229∨229<D.lo)∧asH D.lo u W.r W.t W.z then
  aSu D u W.r W.t W.z n (if D.hi≤229 then aFl u else 7732000000)
 else aSu D u W.r W.t W.z n (117765^2)
instance:Decidable (aSm W aEG u D):=by unfold aSm;dsimp only;infer_instance
def allowed(W:aEl)(aEG:Bool)(u b:ℕ):=
 let n:=aSa W aEG u
 if aEG then discard b u<n∨aEk b u W.r W.t W.z n
 else aEf b u W.r W.t W.z n
theorem aSm.sound(h:aSm W aEG u D)
  (hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):allowed W aEG u b:=by
 unfold aSm at h
 dsimp only at h
 split at h
 · rename_i hh
   rw[allowed,hh.1]
   left
   exact Below.sound (lt_of_le_of_lt (aRG hv u) (by simpa[hh.1] using
    (show fee D.hi u D.hi u<720*aSa W aEG u from h)))
 split at h
 · rename_i hh
   rw[hh.1] at h ⊢
   have eq:(b≤229)=(D.hi≤229):=propext (by have:=hh.2.1;omega)
   refine Or.inr ⟨hh.2.2.sound hl,?_⟩
   simp only[eq]
   simpa only[apply_ite (Nat.cast:ℕ→ℚ),Nat.cast_ofNat] using h.sound hu hl hv
 have he:aEk b u W.r W.t W.z (aSa W aEG u):=by
  simpa only[aEk,Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv
 cases aEG
 · exact Or.inl he
 exact Or.inr he
def aRE(W:aEl)(aEG:Bool)(u v:ℕ):ℕ→ List aj0→Bool
 | l,[]=>decide (v<l)
 | l,D::L=>decide (D.lo≤l∧aSm W aEG u D) && aRE W aEG u v (D.hi+1) L
theorem covered(h:aRE W aEG u v l L=true)
  (hu:3≤u)(hl:l≤b)(hv:b≤v):allowed W aEG u b:=by
 induction L generalizing l with
 | nil=>
  have:=of_decide_eq_true (show decide (v<l)=true from h)
  omega
 | cons D L ih=>
  rw[aRE,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases le_or_gt b D.hi with he|he
  · exact h.1.2.sound hu (h.1.1.trans hl) he
  exact ih h.2 he
end aaa.aaq
end
end
section
/-! Index scans certify the two price obligations for a complete trial. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
variable{aEG:Bool}{L M:List (List aj0)}
def aSt(aEG:Bool)(u:ℕ):=if aEG then 2*u else u
def aSp(W:aEl)(aEG:Bool):=if aEG then (251-W.r)/2 else 251-W.r
def aRU(W:aEl)(aEG:Bool)(u:ℕ):=
 if aEG then (u+2)/3 else max ((u+2)/3) (W.limit u+1)
def aSf(W:aEl)(aEG:Bool):ℕ→ List (List aj0)→Bool
 | i,[]=>decide (109<aSt aEG i+W.t)
 | i,L::M=>aRE W aEG i (aSp W aEG) (aRU W aEG i) L &&
  aSf W aEG (i+1) M
def aSe(W:aEl)(aEG:Bool)(stop:ℕ):ℕ→ List (List aj0)→Bool
 | i,[]=>decide (i=stop)
 | i,L::M=>aRE W aEG i (aSp W aEG) (aRU W aEG i) L &&
  aSe W aEG stop (i+1) M
theorem aSg{j:ℕ}
  (h:aSe W aEG j i L=true)(g:aSf W aEG j M=true):
  aSf W aEG i (L++M)=true:=by
 induction L generalizing i with
 | nil=>
  rw[aSe,decide_eq_true_eq] at h
  rwa[List.nil_append,h]
 | cons x xs ih=>
  rw[aSe,Bool.and_eq_true] at h
  rw[List.cons_append,aSf,Bool.and_eq_true]
  exact⟨h.1,ih h.2⟩
theorem aSh(h:aSf W aEG i L=true)
  (hi:i≤u)(hu:3≤u)(hw:aSt aEG u+W.t≤109)
  (hl:aRU W aEG u≤b)(hv:b≤aSp W aEG):
  allowed W aEG u b:=by
 induction L generalizing i with
 | nil=>
  rw[aSf,decide_eq_true_eq] at h
  unfold aSt at hw h
  split_ifs at hw h<;>omega
 | cons L M ih=>
  rw[aSf,Bool.and_eq_true] at h
  rcases eq_or_lt_of_le hi with rfl|he
  · exact covered h.1 hu hl hv
  exact ih h.2 he
def aSi(W:aEl)(L M:List (List aj0)):=
 decide (0<W.c) && aSf W false 3 L && aSf W true 3 M
theorem aSr(hp:aQz.all aP2=true)(hw:W∈aQz)(h:aSi W L M=true):W.aEg:=by
 simp only[aSi,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,aP3 hp hw,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact aSh h.1.2 hu hu ht (b:=b)
    (by simp[aRU];omega) (by simp[aSp];omega)
 intro b u hu he hb ht
 exact aSh h.2 hu hu ht (b:=b)
  (by simp[aRU];omega) (by simp[aSp];omega)
end aaa.aaq
end
end
end
end
section
section Arc033
section
/-! Truncated columns and both scalar interpolation surpluses. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem aST(hd:0<d)(a w n:ℕ):
  adI.aFJ a w w d n=adI.aFJ (min a (n/d)) w w d n:=by
 unfold adI.aFJ
 symm
 refine sum_subset ?_ ?_
 · intro x hx
   obtain⟨h₁,h₂⟩:=adI.entry.mp hx
   exact adI.entry.mpr ⟨h₁.trans (min_le_left _ _),h₂⟩
 intro x hx he
 obtain⟨h₁,h₂⟩:=adI.entry.mp hx
 apply Nat.sub_eq_zero_of_le
 by_contra! h
 apply he
 exact adI.entry.mpr ⟨le_min h₁ ((Nat.le_div_iff_mul_le hd).mpr (by
  rw[mul_comm];exact h.le)),h₂⟩
def aSB(a w d n:ℕ):=
 let k:=min a (n/d)
 n*aiJ k w-d*aFQ k w
theorem aSC(hd:0<d)(ha:w≤a)(hw:d*w≤n):
  adI.aFJ a w w d n=aSB a w d n:=by
 have hh:=(Nat.le_div_iff_mul_le hd).mpr (show w*d≤n by rw[mul_comm];exact hw)
 rw[aST hd,aGl (le_min ha hh)
  (show d*min a (n/d)≤n from (Nat.mul_le_mul_left d (min_le_right _ _)).trans
   (Nat.mul_div_le n d))]
 rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sources:adI.aSx:=
 ⟨@aaa.adH.Tilt.Mix.aSR,@aaa.adH.Tilt.Mix.aSQ⟩
end aaa.Biv
end
end
end Arc033
section Arc034
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
def aSz(h:ℕ):ℕ→ℕ→ℕ→ List (List aj0)
 | 0,_,_=>[]
 | n+1,i,v=>
  [⟨(i+5)/3,h,66*i+33,40*(h-1),v%549755813888,
   (v/549755813888)%64,(v/35184372088832)%32⟩] ::
  aSz h n (i+1) (v/1125899906842624)
def aSy(h:ℕ)(xs:List (List aj0)):ℕ→ℕ→ List (List aj0)
 | 0,_=>xs
 | n+1,i=>[⟨(i+5)/3,h,0,0,0,0,0⟩] :: aSy h xs n (i+1)
def aSE:aEl:=⟨2000,0,0,0,List.replicate 107 251⟩
namespace aSv
theorem aSJ:aP2 aSE=true:=by decide+kernel
def aSG:List (List aj0):=List.replicate 107 []
def far:List (List aj0):=[
 [⟨1,125,0,0,0,0,0⟩],
 [⟨2,125,0,0,0,0,0⟩],
 [⟨2,125,0,0,0,0,0⟩],
 [⟨2,125,0,0,0,0,0⟩],
 [⟨3,125,0,0,0,0,0⟩],
 [⟨3,125,0,0,0,0,0⟩],
 [⟨3,125,0,0,0,0,0⟩],
 [⟨4,125,0,0,0,0,0⟩],
 [⟨4,125,0,0,0,0,0⟩],
 [⟨4,125,0,0,0,0,0⟩],
 [⟨5,125,0,0,0,0,0⟩],
 [⟨5,125,0,0,0,0,0⟩],
 [⟨5,125,0,0,0,0,0⟩],
 [⟨6,125,0,0,0,0,0⟩],
 [⟨6,125,0,0,0,0,0⟩],
 [⟨6,125,0,0,0,0,0⟩],
 [⟨7,125,0,0,0,0,0⟩],
 [⟨7,125,0,0,0,0,0⟩],
 [⟨7,125,0,0,0,0,0⟩],
 [⟨8,125,0,0,0,0,0⟩],
 [⟨8,125,0,0,0,0,0⟩],
 [⟨8,125,0,0,0,0,0⟩],
 [⟨9,125,0,0,0,0,0⟩],
 [⟨9,125,0,0,0,0,0⟩],
 [⟨9,125,0,0,0,0,0⟩],
 [⟨10,125,0,0,0,0,0⟩],
 [⟨10,125,0,0,0,0,0⟩],
 [⟨10,125,4960,4960,40463990419,1,1⟩],
 [⟨11,125,4960,4960,41595709188,1,1⟩],
 [⟨11,125,4960,4960,42729598715,1,1⟩],
 [⟨11,125,4960,4960,43865786359,1,1⟩],
 [⟨12,125,4960,4960,45004386283,1,1⟩],
 [⟨12,125,4960,4960,46145501011,1,1⟩],
 [⟨12,125,4960,4960,47289222785,1,1⟩],
 [⟨13,125,4960,4960,48435634719,1,1⟩],
 [⟨13,125,4960,4960,49584811815,1,1⟩],
 [⟨13,125,4960,4960,50736821835,1,1⟩],
 [⟨14,125,4960,4960,51891726066,1,1⟩],
 [⟨14,125,4960,4960,53049579991,1,1⟩],
 [⟨14,125,4960,4960,54210733879,1,1⟩],
 [⟨15,125,4960,4960,55374333300,1,1⟩],
 [⟨15,125,4960,4960,56541319585,1,1⟩],
 [⟨15,125,4960,4960,57711430231,1,1⟩],
 [⟨16,125,4960,4960,58884699261,1,1⟩],
 [⟨16,125,4960,4960,60061157545,1,1⟩],
 [⟨16,125,4960,4960,61240833086,1,1⟩],
 [⟨17,125,4960,4960,62423751275,1,1⟩],
 [⟨17,125,4960,4960,63609935123,1,1⟩],
 [⟨17,125,4960,4960,64799405461,1,1⟩],
 [⟨18,125,4960,4960,65992181132,1,1⟩],
 [⟨18,125,4960,4960,67188279155,1,1⟩],
 [⟨18,125,4960,4960,68387714874,1,1⟩]]
theorem coverage:aSi aSE aSG far=true:=by decide+kernel
theorem valid:aSE.aEg:=by
 have h:=coverage
 let W:=aSE
 simp only[aSi,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>aQa aSJ hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact aSh h.1.2 hu hu ht (b:=b)
    (by simp[aRU];omega) (by simp[aSp];omega)
 intro b u hu he hb ht
 exact aSh h.2 hu hu ht (b:=b)
  (by simp[aRU];omega) (by simp[aSp];omega)
end aSv
def aSA:aEl:=⟨2360,0,0,0,[45,42,40,38,36,33,30,35,31,26]⟩
end aaa.aaq
end
end Arc034
section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Factors
namespace aEl
variable{W:aEl}
 {L:Type} [Field L][Algebra E L][IsGalois E L][IsSepClosed L]
 [CharP L 2130706433][Infinite L]
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
structure aSw(W:aEl) (v:ℕ):Prop where
 rate:0<W.c
 project:∀u:ℕ,0<u→u+W.t≤109→u≤v →
  2*u-1<2*(W.width-1) ∧
  aFb W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ))<W.agx u
 aEP:∀b u,W.aEh b u→ W.limit u<b →
  aEf b u W.r W.t W.z (W.agx u)
 aEG:∀b u,3≤u→u≤3*b→2*b+W.r≤251→2*u+W.t≤109→2*u≤v →
  discard b u<W.agx (2*u)∨aEk b u W.r W.t W.z (W.agx (2*u))
namespace aSw
variable{V:ℕ}
theorem positive(h:aSw W V)(hu:0<u):0<W.agx u:=by
 have:=h.rate
 unfold agx
 positivity
theorem full(h:aSw W V)(g:Concrete k f y)
  (hF:ayJ k m H)(hm:m≤1100000000)
  (hh:Incidence f y H b u T)(hu:0<u)
  (hb:b+W.r≤251)(hw:u+W.t≤109)(hx:W.agx u≤T.card)(hv:u≤V):
  Full f y H b u T:=by
 refine⟨hh,?_,by omega⟩
 by_contra hn
 obtain⟨h₁,h₂⟩:=h.project u hu hw hv
 exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.apx g hF hm hu hn
  (show b≤W.width by unfold width;omega) (Nat.sub_le ..) h₁))
theorem ayS(h:W.aSw V)(g:Setup f y)(hh:Full f y H b u T)
  (hp:aB4 D f.aaR y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hb:b+W.r≤251)(hw:u+W.t≤109)(hx:W.agx u≤T.card)(hv:u≤V):
  Prime (ρ H):=by
 by_contra hn
 obtain⟨P,hP,hp'⟩:=aEC (L:=L) hh.toTypeCap
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 obtain⟨hb',hu',Q,hQ,hq,hq'⟩:=aE3 hh.toTypeCap ht hp' hn
 have hg:=Factors.full hh ht hp' hb'
 have hx':=(W.aE6 hu').trans hx
 rcases h.aEG _ _ hg.low ht.aCp (by omega) (by omega) (by omega) with he|he
 · exact he.not_ge ((Nat.cast_le.mpr hx').trans (aFp hh g ht hp' hb' hQ hq hq'))
 obtain⟨g'⟩:=aFd L g
 have hd' (x) (h₀:x∈T):eval (extended L y x) (ρ D)≠0:=by
  rw[extended,aCd]
  exact(map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
 exact hx'.not_gt (hg.plain g' (aEL hp) hd'
  (accessible hP hg.derivative) (h.positive (by have:=hg.low;omega)) he)
theorem focus(h:W.aSw V)(g:Concrete k f y)(hh:Incidence f y H b u T)
  (hp:aB4 D f.aaR y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hu:0<u)(hb:b+W.r≤251)(hw:u+W.t≤109)
  (hF:ayJ k m H)(hm:m≤1100000000)
  (hx:W.agx u≤T.card)(hv:u≤V):
  Full f y H b u T∧Accessible (Ideal.span {H})∧b≤W.limit u:=by
 have hf:=h.full g hF hm hh hu hb hw hx hv
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have hL:=h.ayS (L:=L) g.toSetup hf hp hd hb hw hx hv
 have ha:=Accessible.of_map hh.prime hL hf.derivative
 refine⟨hf,ha,le_of_not_gt fun hn=> ?_⟩
 exact hx.not_gt (hf.aEm g hp hd ha hF hm (h.positive hu)
  (h.aEP _ _ ⟨hf.low,hh.aCp,hb,hw⟩ hn))
end aSw
end aEl
end aaa.aeP
end
end
section TrimTrial
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
variable{b u v i j a r t:ℕ}{W:aEl}
def aSH(W:aEl)(a:ℕ):=if a=0 then 251-W.r else a
def aSI(W:aEl)(v:ℕ):=if v=0 then 109-W.t else v
def aSD(W:aEl):aEl:=⟨W.c,W.r,W.t,W.z,List.replicate 107 251⟩
def aSO(W:aEl)(v:ℕ):=
 check (fun i=>
  let u:=i+1
  let s:=2*(W.width-1)
  let v:=2*u-1
  decide (v<s∧aPJ W.width u s v (W.agx u))) (aSI W v)
theorem aSP(h:aSO W v=true)
  (hu:0<u)(hv:u≤aSI W v):
  2*u-1<2*(W.width-1) ∧
  aFb W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ))<W.agx u:=by
 obtain⟨i,rfl⟩:∃i,u=i+1:=⟨u-1,by omega⟩
 have hh:=checked h (show i<aSI W v by omega)
 dsimp only at hh
 exact⟨(of_decide_eq_true hh).1,aPK (of_decide_eq_true hh).2⟩
structure Trimmed(W:aEl) (a v:ℕ):Prop where
 aSF:(aSD W).aSw (aSI W v)
 charge:∀b u,3≤u→u≤3*b→ b≤aSH W a→u≤aSI W v→ W.limit u<b →
  aEf b u W.r W.t W.z (W.agx u)
theorem Trimmed.checked(h:Trimmed W 0 0):W.aEg:=by
 refine⟨h.aSF.rate,fun u hu hv=>h.aSF.project u hu hv (by simp[aSI];omega),?_,fun b u hu he hb ht=>h.aSF.aEG b u hu he hb ht (by simp[aSI];omega)⟩
 rintro b u ⟨hu,hb,hr,ht⟩ hl
 exact h.charge b u hu hb (by simp[aSH];omega) (by simp[aSI];omega) hl
def aSN(W:aEl)(a v:ℕ):ℕ→ List (List aj0)→Bool
 | i,[]=>decide (aSI W v< i)
 | i,L::M=>aRE W false i (aSH W a) (aRU W false i) L &&
  aSN W a v (i+1) M
theorem aSN.sound{M:List (List aj0)}(h:aSN W a v i M=true)
  (hi:i≤u)(hu:3≤u)(hb:u≤3*b)(ha:b≤aSH W a)(hv:u≤aSI W v)
  (hl:W.limit u<b):aEf b u W.r W.t W.z (W.agx u):=by
 induction M generalizing i with
 | nil=>
  rw[aSN,decide_eq_true_eq] at h
  omega
 | cons M N ih=>
  rw[aSN,Bool.and_eq_true] at h
  rcases eq_or_lt_of_le hi with rfl|he
  · exact covered h.1 hu (by simp[aRU];omega) ha
  exact ih h.2 he
def aSK(v:ℕ)(W:aEl)(aEG:Bool):ℕ→ List (List aj0)→Bool
 | i,[]=>decide (aSI W v<aSt aEG i)
 | i,L::M=>aRE W aEG i (aSp W aEG) (aRU W aEG i) L &&
  aSK v W aEG (i+1) M
theorem aSM{aEG:Bool}{L:List (List aj0)}(h:aSK v W aEG i L=true)
  (hi:i≤u)(hu:3≤u)(hw:aSt aEG u≤aSI W v)
  (hl:aRU W aEG u≤b)(hv:b≤aSp W aEG):
  allowed W aEG u b:=by
 induction L generalizing i with
 | nil=>
  rw[aSK,decide_eq_true_eq] at h
  unfold aSt at hw h
  split_ifs at hw h<;>omega
 | cons L M ih=>
  rw[aSK,Bool.and_eq_true] at h
  rcases eq_or_lt_of_le hi with rfl|he
  · exact covered h.1 hu hl hv
  exact ih h.2 he
def aSS(W:aEl)(a v:ℕ)(M N:List (List aj0)):=
 decide (0<W.c) && aSO W v && aSN W a v 3 M && aSK v W true 3 N
theorem aSS.sound{M N:List (List aj0)}(h:aSS W a v M N=true):
  Trimmed W a v:=by
 simp only[aSS,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hc,hp⟩,hs⟩,hf⟩:=h
 refine⟨⟨hc,fun _ hu _ hv=>aSP hp hu hv,?_,?_⟩,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   change b+W.r≤251 at hb
   change u+W.t≤109 at ht
   have hh:u-3<107:=by omega
   simp only[aEl.limit,aSD,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
   omega
 · intro b u hu he hb ht hv
   exact aSM hf hu hu hv (b:=b)
    (by simp[aRU];omega) (by simp[aSp];change 2*b+W.r≤251 at hb;omega)
 exact fun _ _ hu=>aSN.sound hs hu hu
end aaa.aaq
end
end TrimTrial
end
section
noncomputable section
namespace aaa.Raw
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aeP abk.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:aEl}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
open aaq
def priority(b u:ℕ):=211*u+b
def aVM(f:Family)(y:K→ Coord→E)(R H:MvPolynomial Coord (Polynomial k)):=
 (∀G,Atom R G→(index G≤12∧G.totalDegree≤aSA.limit (index G))→priority H.totalDegree (index H)<priority G.totalDegree (index G) →
  (akt f y G).card≤primary.agx (index G)) ∧
 (∀G,Atom R G→G.totalDegree=H.totalDegree→index G=index H →
  (akt f y G).card≤(akt f y H).card)
end aaa.Raw
end
end
section
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset
def fXt:aEl:=⟨1600,22,11,203,[7,3]⟩
namespace fXr
theorem aSJ:aP2 fXt=true :=Kq
def fZF:List (List aj0):=[
 [⟨8,33,280,1280,651808954,4,1⟩,⟨34,229,1320,9120,1737303557,1,1⟩],
 [⟨4,81,120,3200,1543222283,4,1⟩,⟨82,229,3240,9120,4365295248,1,1⟩],
 [⟨2,155,165,6160,3040279987,4,1⟩,⟨156,229,6200,9120,5622125220,1,1⟩],
 [⟨2,229,231,9120,4570382748,4,4⟩],
 [⟨3,229,297,9120,5456847552,4,5⟩],
 [⟨3,219,363,8720,6223385076,4,5⟩,⟨220,229,8760,9120,9519988969,1,1⟩],
 [⟨3,210,429,8360,6988859980,1,5⟩,⟨211,229,8400,9120,10879579579,1,1⟩],
 [⟨4,203,495,8080,7780929367,1,5⟩,⟨204,229,8120,9120,12277073147,1,1⟩]]
theorem fZI:aSe fXt false 11 3 fZF=true :=Kq
def fZz:List (List aj0):=[
 [⟨4,198,561,7880,8616838929,1,5⟩,⟨199,229,7920,9120,13716637898,1,1⟩],
 [⟨4,194,627,7720,9487434135,1,5⟩,⟨195,229,7760,9120,15202157930,1,1⟩],
 [⟨5,191,693,7600,10403157516,4,5⟩,⟨192,229,7640,9120,16737242546,1,1⟩],
 [⟨5,189,759,7520,19249756205,1,1⟩,⟨190,229,7560,9120,18325233685,1,1⟩],
 [⟨5,187,825,7440,22590579704,1,1⟩,⟨188,229,7480,9120,21639947991,1,1⟩],
 [⟨6,229,891,9120,27660569145,1,4⟩],
 [⟨6,229,957,9120,29881102113,4,4⟩],
 [⟨6,229,1023,9120,32178161800,4,4⟩]]
theorem fZA:aSe fXt false 19 11 fZz=true :=Kq
def fZB:List (List aj0):=[
 [⟨7,229,1089,9120,34554440182,4,4⟩],
 [⟨7,229,1155,9120,37012390710,4,4⟩],
 [⟨7,229,1221,9120,39554242708,4,4⟩],
 [⟨8,229,1287,9120,42182015972,4,5⟩],
 [⟨8,229,1353,9120,44897535313,4,5⟩],
 [⟨8,229,1419,9120,47702444828,4,5⟩],
 [⟨9,229,1485,9120,50598221702,4,5⟩],
 [⟨9,229,1551,9120,53586189442,4,5⟩]]
theorem fZC:aSe fXt false 27 19 fZB=true :=Kq
def fZD:List (List aj0):=[
 [⟨9,229,1617,9120,56667530425,4,5⟩],
 [⟨10,229,1683,9120,59843297716,4,5⟩],
 [⟨10,229,1749,9120,63114426118,4,5⟩],
 [⟨10,229,1815,9120,70885196053,4,5⟩],
 [⟨11,229,1881,9120,74525284689,4,5⟩],
 [⟨11,229,1947,9120,78265977059,4,5⟩],
 [⟨11,229,2013,9120,82107919116,4,5⟩],
 [⟨12,229,2079,9120,86051676556,4,5⟩]]
theorem fZE:aSe fXt false 35 27 fZD=true :=Kq
def fZG:List (List aj0):=[
 [⟨12,229,2145,9120,90097741731,4,5⟩],
 [⟨12,229,2211,9120,94246539995,4,5⟩],
 [⟨13,229,2277,9120,98498435502,4,5⟩],
 [⟨13,229,2343,9120,102853736512,4,5⟩],
 [⟨13,229,2409,9120,107312700220,5,5⟩],
 [⟨14,229,2475,9120,111875537162,5,5⟩],
 [⟨14,229,2541,9120,116542415217,5,5⟩],
 [⟨14,229,2607,9120,121313463256,5,5⟩]]
theorem fZH:aSe fXt false 43 35 fZG=true :=Kq
def fZJ:List (List aj0):=[
 [⟨15,229,2673,9120,126188774448,5,5⟩],
 [⟨15,229,2739,9120,131168409266,5,5⟩],
 [⟨15,229,2805,9120,136252398220,5,5⟩],
 [⟨16,229,2871,9120,141440744334,5,5⟩],
 [⟨16,229,2937,9120,146733425394,5,5⟩],
 [⟨16,229,3003,9120,152130395991,5,5⟩],
 [⟨17,229,3069,9120,157631589374,5,5⟩],
 [⟨17,229,3135,9120,163236919135,5,5⟩]]
theorem fZK:aSe fXt false 51 43 fZJ=true :=Kq
def fZL:List (List aj0):=[
 [⟨17,229,3201,9120,173767370382,5,1⟩],
 [⟨18,229,3267,9120,179716603893,5,1⟩],
 [⟨18,229,3333,9120,185771724292,5,1⟩],
 [⟨18,229,3399,9120,191932587991,5,1⟩],
 [⟨19,229,3465,9120,198199037173,6,1⟩],
 [⟨19,229,3531,9120,204570900804,6,1⟩],
 [⟨19,229,3597,9120,211047995551,6,1⟩],
 [⟨20,229,3663,9120,217630126625,6,5⟩]]
theorem fZM:aSe fXt false 59 51 fZL=true :=Kq
def fZN:List (List aj0):=[
 [⟨20,229,3729,9120,224317088543,6,5⟩],
 [⟨20,229,3795,9120,231108665832,6,5⟩],
 [⟨21,229,3861,9120,238004633664,6,5⟩],
 [⟨21,229,3927,9120,245004758445,6,5⟩],
 [⟨21,229,3993,9120,252108798342,6,5⟩],
 [⟨22,229,4059,9120,259316503779,6,5⟩],
 [⟨22,229,4125,9120,266627617880,7,5⟩],
 [⟨22,229,4191,9120,274041876877,7,5⟩]]
theorem fZO:aSe fXt false 67 59 fZN=true :=Kq
def fZP:List (List aj0):=[
 [⟨23,229,4257,9120,281559010489,7,6⟩],
 [⟨23,229,4323,9120,289178742265,7,6⟩],
 [⟨23,229,4389,9120,296900789896,7,6⟩],
 [⟨24,229,4455,9120,304724865508,7,6⟩],
 [⟨24,229,4521,9120,312650675928,7,6⟩],
 [⟨24,229,4587,9120,320677922924,8,6⟩],
 [⟨25,229,4653,9120,328806303434,8,6⟩],
 [⟨25,229,4719,9120,337035509768,8,6⟩]]
theorem fZQ:aSe fXt false 75 67 fZP=true :=Kq
def fZR:List (List aj0):=[
 [⟨25,229,4785,9120,345365229800,8,6⟩],
 [⟨26,229,4851,9120,353795147140,8,6⟩],
 [⟨26,229,4917,9120,362324941296,9,6⟩],
 [⟨26,229,4983,9120,370954287822,9,6⟩],
 [⟨27,229,5049,9120,379682858451,9,6⟩],
 [⟨27,229,5115,9120,388510321223,9,6⟩],
 [⟨27,229,5181,9120,397436340598,10,6⟩],
 [⟨28,229,5247,9120,406460577563,10,6⟩]]
theorem fZS:aSe fXt false 83 75 fZR=true :=Kq
def fZT:List (List aj0):=[
 [⟨28,229,5313,9120,415582689729,10,6⟩],
 [⟨28,229,5379,9120,424802331422,11,6⟩],
 [⟨29,229,5445,9120,437862503131,8,1⟩],
 [⟨29,229,5511,9120,447350283756,9,1⟩],
 [⟨29,229,5577,9120,456935276618,9,1⟩],
 [⟨30,229,5643,9120,466617121403,9,1⟩],
 [⟨30,229,5709,9120,476395454816,9,1⟩],
 [⟨30,229,5775,9120,486269910637,10,1⟩]]
theorem fZU:aSe fXt false 91 83 fZT=true :=Kq
def fZV:List (List aj0):=[
 [⟨31,229,9120,9120,420897191797,6,1⟩],
 [⟨31,229,9120,9120,429434548263,6,1⟩],
 [⟨31,229,9120,9120,438052486803,6,1⟩],
 [⟨32,229,9120,9120,446750687291,7,1⟩],
 [⟨32,229,9120,9120,455528827303,7,5⟩],
 [⟨32,229,9120,9120,464386582156,7,5⟩],
 [⟨33,229,9120,9120,473323624926,7,5⟩],
 [⟨33,229,9120,9120,482339626474,7,5⟩]]
theorem fZW:aSe fXt false 99 91 fZV=true :=Kq
def aSG:List (List aj0):=(fZF++(fZz++(fZB++(fZD++(fZG++(fZJ++(fZL++(fZN++(fZP++(fZR++(fZT++(fZV++[]))))))))))))
def fZr:List (List aj0):=[
 [⟨1,114,0,0,0,0,0⟩],
 [⟨2,114,0,0,0,0,0⟩],
 [⟨2,114,0,0,0,0,0⟩],
 [⟨2,114,0,0,0,0,0⟩],
 [⟨3,114,0,0,0,0,0⟩],
 [⟨3,114,0,0,0,0,0⟩],
 [⟨3,114,0,0,0,0,0⟩],
 [⟨4,114,0,0,0,0,0⟩]]
theorem fZu:aSe fXt true 11 3 fZr=true :=Kq
def fZl:List (List aj0):=[
 [⟨4,114,0,0,0,0,0⟩],
 [⟨4,114,0,0,0,0,0⟩],
 [⟨5,114,0,0,0,0,0⟩],
 [⟨5,114,0,0,0,0,0⟩],
 [⟨5,114,0,0,0,0,0⟩],
 [⟨6,114,0,0,0,0,0⟩],
 [⟨6,114,0,0,0,0,0⟩],
 [⟨6,114,0,0,0,0,0⟩]]
theorem fZm:aSe fXt true 19 11 fZl=true :=Kq
def fZn:List (List aj0):=[
 [⟨7,114,0,0,0,0,0⟩],
 [⟨7,114,0,0,0,0,0⟩],
 [⟨7,114,0,0,0,0,0⟩],
 [⟨8,114,0,0,0,0,0⟩],
 [⟨8,114,0,0,0,0,0⟩],
 [⟨8,114,0,0,0,0,0⟩],
 [⟨9,114,0,0,0,0,0⟩],
 [⟨9,114,0,0,0,0,0⟩]]
theorem fZo:aSe fXt true 27 19 fZn=true :=Kq
def fZp:List (List aj0):=[
 [⟨9,114,0,0,0,0,0⟩],
 [⟨10,114,0,0,0,0,0⟩],
 [⟨10,114,0,0,0,0,0⟩],
 [⟨10,114,0,0,0,0,0⟩],
 [⟨11,114,0,0,0,0,0⟩],
 [⟨11,114,1947,4520,31756093715,4,1⟩],
 [⟨11,114,2013,4520,33131700510,4,1⟩],
 [⟨12,114,2079,4520,34535548253,4,1⟩]]
theorem fZq:aSe fXt true 35 27 fZp=true :=Kq
def fZs:List (List aj0):=[
 [⟨12,114,2145,4520,35967801855,4,1⟩],
 [⟨12,114,2211,4520,37428599587,4,1⟩],
 [⟨13,114,2277,4520,38918054546,4,1⟩],
 [⟨13,114,2343,4520,40436256035,4,1⟩],
 [⟨13,114,2409,4520,41983270890,4,1⟩],
 [⟨14,114,2475,4520,43559144721,1,1⟩],
 [⟨14,114,2541,4520,45163903089,1,1⟩],
 [⟨14,114,2607,4520,46797552618,4,1⟩]]
theorem fZt:aSe fXt true 43 35 fZs=true :=Kq
def fZv:List (List aj0):=[
 [⟨15,114,2673,4520,48460082036,1,1⟩],
 [⟨15,114,2739,4520,50151463154,1,1⟩],
 [⟨15,114,2805,4520,51871651783,1,1⟩],
 [⟨16,114,2871,4520,53620588596,1,1⟩],
 [⟨16,114,2937,4520,55398199928,1,1⟩],
 [⟨16,114,3003,4520,57204398526,4,1⟩],
 [⟨17,114,3069,4520,59039084250,1,1⟩]]
theorem fZw:aSe fXt true 50 43 fZv=true :=Kq
def far:List (List aj0):=(fZr++(fZl++(fZn++(fZp++(fZs++(fZv++[]))))))
theorem coverage:aSi fXt aSG far=true:=by
 rw[aSi,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(aSg fZI (aSg fZA (aSg fZC (aSg fZE (aSg fZH (aSg fZK (aSg fZM (aSg fZO (aSg fZQ (aSg fZS (aSg fZU (aSg (M:=[]) fZW Kq))))))))))))⟩,(aSg fZu (aSg fZm (aSg fZo (aSg fZq (aSg fZt (aSg (M:=[]) fZw Kq))))))⟩
theorem valid:fXt.aEg:=by
 have h:=coverage
 let W:=fXt
 simp only[aSi,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>aQa aSJ hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact aSh h.1.2 hu hu ht (b:=b)
    (by simp[aRU];omega) (by simp[aSp];omega)
 intro b u hu he hb ht
 exact aSh h.2 hu hu ht (b:=b)
  (by simp[aRU];omega) (by simp[aSp];omega)
end fXr
def fW0:aEl:=⟨1500,16,12,196,[6,3]⟩
namespace fWI
theorem aSJ:aP2 fW0=true :=Kq
def fZF:List (List aj0):=[
 [⟨7,17,240,640,447497339,1,1⟩,⟨18,235,680,9360,1704293707,4,1⟩],
 [⟨4,91,120,3600,1584964278,4,1⟩,⟨92,229,3640,9120,4227519921,1,1⟩,⟨230,235,9160,9360,4283035957,1,1⟩],
 [⟨2,156,165,6200,2955002244,4,1⟩,⟨157,229,6240,9120,5446037107,1,1⟩,⟨230,235,9160,9360,5518070861,1,1⟩],
 [⟨2,235,231,9360,4491709686,4,4⟩],
 [⟨3,232,297,9240,5331584045,4,5⟩,⟨233,235,9280,9360,8050658848,1,1⟩],
 [⟨3,220,363,8760,6057687162,4,5⟩,⟨221,229,8800,9120,9233309926,1,1⟩,⟨230,235,9160,9360,9360115814,1,1⟩],
 [⟨3,211,429,8400,6808928163,4,5⟩,⟨212,229,8440,9120,10557845833,1,1⟩,⟨230,235,9160,9360,10705292387,1,1⟩],
 [⟨4,204,495,8120,7587704197,4,5⟩,⟨205,229,8160,9120,11921346696,1,1⟩,⟨230,235,9160,9360,12090907470,1,1⟩]]
theorem fZI:aSe fW0 false 11 3 fZF=true :=Kq
def fZz:List (List aj0):=[
 [⟨4,199,561,7920,8410979454,4,5⟩,⟨200,229,7960,9120,13328052236,1,1⟩,⟨230,235,9160,9360,13521347395,1,1⟩],
 [⟨4,195,627,7760,9269909774,4,5⟩,⟨196,229,7800,9120,14781901214,1,1⟩,⟨230,235,9160,9360,15000682786,1,1⟩],
 [⟨5,192,693,7640,10174815256,4,5⟩,⟨193,229,7680,9120,16286541167,1,1⟩,⟨230,235,9160,9360,16532678680,1,1⟩],
 [⟨5,190,759,7560,18786879995,1,1⟩,⟨191,229,7600,9120,17845336822,1,1⟩,⟨230,235,9160,9360,18120803567,1,1⟩],
 [⟨5,188,825,7480,22053709860,1,1⟩,⟨189,229,7520,9120,21080156955,1,1⟩,⟨230,235,9160,9360,19768239418,1,1⟩],
 [⟨6,229,891,9120,26965160953,4,4⟩,⟨230,235,9160,9360,21477893348,1,1⟩],
 [⟨6,229,957,9120,29151817642,4,4⟩,⟨230,235,9160,9360,23252410845,1,1⟩],
 [⟨6,229,1023,9120,31416515137,4,4⟩,⟨230,235,9160,9360,25094190286,1,1⟩]]
theorem fZA:aSe fW0 false 19 11 fZz=true :=Kq
def fZB:List (List aj0):=[
 [⟨7,229,1089,9120,33761914719,4,4⟩,⟨230,235,9160,9360,27005398306,1,1⟩],
 [⟨7,229,1155,9120,36190431294,4,4⟩,⟨230,235,9160,9360,28987985630,1,1⟩],
 [⟨7,229,1221,9120,38704249422,4,4⟩,⟨230,235,9160,9360,31043702983,1,1⟩],
 [⟨8,229,1287,9120,41305339405,4,5⟩,⟨230,235,9160,9360,33174116773,1,1⟩],
 [⟨8,229,1353,9120,43995473148,4,5⟩,⟨230,235,9160,9360,35380624298,1,1⟩],
 [⟨8,229,1419,9120,46776239586,4,5⟩,⟨230,235,9160,9360,37664468293,1,1⟩],
 [⟨9,229,1485,9120,49649059476,4,5⟩,⟨230,235,9160,9360,40026750685,1,1⟩],
 [⟨9,229,1551,9120,52615199463,4,5⟩,⟨230,235,9160,9360,42468445473,1,1⟩]]
theorem fZC:aSe fW0 false 27 19 fZB=true :=Kq
def fZD:List (List aj0):=[
 [⟨9,229,1617,9120,55675785322,4,5⟩,⟨230,235,9160,9360,44990410700,1,1⟩],
 [⟨10,229,1683,9120,58831814326,4,5⟩,⟨230,235,9160,9360,47593399497,1,1⟩],
 [⟨10,229,1749,9120,62084166747,4,5⟩,⟨230,235,9160,9360,50278070214,1,1⟩],
 [⟨10,229,1815,9120,69719901269,4,5⟩,⟨230,235,9160,9360,53044995672,1,5⟩],
 [⟨11,229,1881,9120,73340228728,4,5⟩,⟨230,235,9160,9360,55894671575,1,5⟩],
 [⟨11,229,1947,9120,77062064819,4,5⟩,⟨230,235,9160,9360,58827524132,5,5⟩],
 [⟨11,229,2013,9120,80886006120,4,5⟩,⟨230,235,9160,9360,61843916944,5,5⟩],
 [⟨12,229,2079,9120,84812570973,4,5⟩,⟨230,235,9160,9360,64944157216,5,6⟩]]
theorem fZE:aSe fW0 false 35 27 fZD=true :=Kq
def fZG:List (List aj0):=[
 [⟨12,229,2145,9120,88842206471,4,5⟩,⟨230,235,9160,9360,68128501344,5,6⟩],
 [⟨12,229,2211,9120,92975294840,5,5⟩,⟨230,235,9160,9360,71397159934,6,6⟩],
 [⟨13,229,2277,9120,97212159242,5,5⟩,⟨230,235,9160,9360,74750302309,6,6⟩],
 [⟨13,229,2343,9120,101553069056,5,5⟩,⟨230,235,9160,9360,78188060544,6,6⟩],
 [⟨13,229,2409,9120,105998244672,5,5⟩,⟨230,235,9160,9360,81710533091,6,6⟩],
 [⟨14,229,2475,9120,110547861837,5,5⟩,⟨230,235,9160,9360,85317788011,6,6⟩],
 [⟨14,229,2541,9120,115202055597,5,5⟩,⟨230,235,9160,9360,89009865884,6,6⟩],
 [⟨14,229,9120,9120,101747549154,5,5⟩,⟨230,235,9160,9360,92786782402,6,6⟩]]
theorem fZH:aSe fW0 false 43 35 fZG=true :=Kq
def fZJ:List (List aj0):=[
 [⟨15,229,9120,9120,105872726369,5,5⟩,⟨230,235,9160,9360,96648530693,6,6⟩],
 [⟨15,229,9120,9120,110086767921,5,5⟩,⟨230,235,9160,9360,100595083408,6,7⟩],
 [⟨15,229,9120,9120,114389677791,5,5⟩,⟨230,235,9160,9360,104626394582,6,7⟩],
 [⟨16,229,9120,9120,118781437960,5,5⟩,⟨230,235,9160,9360,108742401307,6,7⟩],
 [⟨16,229,9120,9120,123262010244,5,5⟩,⟨230,235,9160,9360,112943025231,6,7⟩],
 [⟨16,229,9120,9120,127831337959,5,5⟩,⟨230,235,9160,9360,117228173898,6,7⟩],
 [⟨17,229,9120,9120,132489347420,5,5⟩,⟨230,235,9160,9360,121597741958,6,7⟩],
 [⟨17,229,9120,9120,137235949310,5,5⟩,⟨230,235,9160,9360,126051612249,7,7⟩]]
theorem fZK:aSe fW0 false 51 43 fZJ=true :=Kq
def fZL:List (List aj0):=[
 [⟨17,229,9120,9120,146084228121,5,5⟩,⟨230,235,9160,9360,130589656766,7,7⟩],
 [⟨18,229,9120,9120,151122348347,5,5⟩,⟨230,235,9160,9360,135211737542,7,7⟩],
 [⟨18,229,9120,9120,156250523007,5,5⟩,⟨230,235,9160,9360,139917707430,7,7⟩],
 [⟨18,229,9120,9120,161468616958,5,5⟩,⟨230,235,9160,9360,144707410815,7,7⟩],
 [⟨19,229,9120,9120,166776483779,5,5⟩,⟨230,235,9160,9360,149580684252,7,7⟩],
 [⟨19,229,9120,9120,172173966587,5,5⟩,⟨230,235,9160,9360,154537357044,7,7⟩],
 [⟨19,229,9120,9120,177660898763,5,5⟩,⟨230,235,9160,9360,159577251759,7,7⟩],
 [⟨20,229,9120,9120,183237104627,5,5⟩,⟨230,235,9160,9360,164700184703,7,7⟩]]
theorem fZM:aSe fW0 false 59 51 fZL=true :=Kq
def fZN:List (List aj0):=[
 [⟨20,229,9120,9120,188902400043,5,5⟩,⟨230,235,9160,9360,169905966341,7,7⟩],
 [⟨20,229,9120,9120,194656592977,5,5⟩,⟨230,235,9160,9360,175194401686,7,7⟩],
 [⟨21,229,3861,9120,236390001868,7,5⟩,⟨230,235,9160,9360,180565290645,7,8⟩],
 [⟨21,229,3927,9120,243383134975,7,5⟩,⟨230,235,9160,9360,186018428334,7,8⟩],
 [⟨21,229,3993,9120,250480349341,7,6⟩,⟨230,235,9160,9360,191553605362,7,8⟩],
 [⟨22,229,4059,9120,257681386765,7,6⟩,⟨230,235,9160,9360,197170608097,7,8⟩],
 [⟨22,229,4125,9120,264985982235,7,6⟩,⟨230,235,9160,9360,202869218893,7,8⟩],
 [⟨22,229,4191,9120,272393864311,8,6⟩,⟨230,235,9160,9360,208649216310,7,8⟩]]
theorem fZO:aSe fW0 false 67 59 fZN=true :=Kq
def fZP:List (List aj0):=[
 [⟨23,229,4257,9120,279904755467,8,6⟩,⟨230,235,9160,9360,214510375308,8,8⟩],
 [⟨23,229,4323,9120,287518372410,8,6⟩,⟨230,235,9160,9360,220452467423,8,8⟩],
 [⟨23,229,4389,9120,295234426370,8,6⟩,⟨230,235,9160,9360,226475260927,8,8⟩],
 [⟨24,229,4455,9120,303052623365,8,6⟩,⟨230,235,9160,9360,232578520979,8,8⟩],
 [⟨24,229,4521,9120,310972664446,9,6⟩,⟨230,235,9160,9360,238762009754,8,8⟩],
 [⟨24,229,4587,9120,318994245922,9,6⟩,⟨230,235,9160,9360,245025486569,8,8⟩],
 [⟨25,229,4653,9120,327117059559,9,6⟩,⟨230,235,9160,9360,251368707992,8,8⟩],
 [⟨25,229,4719,9120,335340792776,9,6⟩,⟨230,235,9160,9360,257791427947,8,9⟩]]
theorem fZQ:aSe fW0 false 75 67 fZP=true :=Kq
def fZR:List (List aj0):=[
 [⟨25,229,4785,9120,343665128811,10,6⟩,⟨230,235,9160,9360,264293397800,8,9⟩],
 [⟨26,229,4851,9120,352089746883,10,6⟩,⟨230,235,9160,9360,270874366452,8,9⟩],
 [⟨26,229,4917,9120,360614322337,10,6⟩,⟨230,235,9160,9360,277534080411,8,9⟩],
 [⟨26,229,4983,9120,369238526778,11,6⟩,⟨230,235,9160,9360,284272283863,9,9⟩],
 [⟨27,229,9120,9120,320576974597,7,6⟩,⟨230,235,9160,9360,291088718741,9,9⟩],
 [⟨27,229,9120,9120,328059944432,7,6⟩,⟨230,235,9160,9360,297983124778,9,9⟩],
 [⟨27,229,9120,9120,335626563187,7,6⟩,⟨230,235,9160,9360,304955239564,9,9⟩],
 [⟨28,229,9120,9120,343276540598,7,6⟩,⟨230,235,9160,9360,312004798598,9,10⟩]]
theorem fZS:aSe fW0 false 83 75 fZR=true :=Kq
def fZT:List (List aj0):=[
 [⟨28,229,9120,9120,351009583674,7,6⟩,⟨230,235,9160,9360,319131535326,9,10⟩],
 [⟨28,229,9120,9120,358825396761,7,7⟩,⟨230,235,9160,9360,326335181189,9,10⟩],
 [⟨29,229,9120,9120,369868689777,6,1⟩,⟨230,235,9160,9360,333615465656,10,10⟩],
 [⟨29,229,9120,9120,377911917274,6,1⟩,⟨230,235,9160,9360,340972116260,10,10⟩],
 [⟨29,229,9120,9120,386037640373,6,1⟩,⟨230,235,9160,9360,348404858631,10,11⟩],
 [⟨30,229,9120,9120,394245551384,6,5⟩,⟨230,235,9160,9360,355913416520,10,11⟩],
 [⟨30,229,9120,9120,402535340186,7,5⟩,⟨230,235,9160,9360,363497511827,11,11⟩],
 [⟨30,229,9120,9120,410906694271,7,5⟩,⟨230,235,9160,9360,371156864625,11,12⟩]]
theorem fZU:aSe fW0 false 91 83 fZT=true :=Kq
def fZV:List (List aj0):=[
 [⟨31,229,9120,9120,419359298781,7,5⟩,⟨230,235,9160,9360,378891193181,11,12⟩],
 [⟨31,229,9120,9120,427892836547,7,5⟩,⟨230,235,9160,9360,386700213975,12,12⟩],
 [⟨31,229,9120,9120,436506988119,7,5⟩,⟨230,235,9160,9360,394583641716,12,14⟩],
 [⟨32,229,9120,9120,445201431796,7,6⟩,⟨230,235,9160,9360,402541189359,12,14⟩],
 [⟨32,229,9120,9120,453975843655,7,6⟩,⟨230,235,9160,9360,410572568121,14,14⟩],
 [⟨32,229,9120,9120,462829897572,8,6⟩,⟨230,235,9160,9360,418677487488,14,14⟩],
 [⟨33,229,9120,9120,471763265249,8,6⟩,⟨230,235,9160,9360,426855655232,14,16⟩]]
theorem fZW:aSe fW0 false 98 91 fZV=true :=Kq
def aSG:List (List aj0):=(fZF++(fZz++(fZB++(fZD++(fZG++(fZJ++(fZL++(fZN++(fZP++(fZR++(fZT++(fZV++[]))))))))))))
def fZr:List (List aj0):=[
 [⟨1,117,0,0,0,0,0⟩],
 [⟨2,117,0,0,0,0,0⟩],
 [⟨2,117,0,0,0,0,0⟩],
 [⟨2,117,0,0,0,0,0⟩],
 [⟨3,117,0,0,0,0,0⟩],
 [⟨3,117,0,0,0,0,0⟩],
 [⟨3,117,0,0,0,0,0⟩],
 [⟨4,117,0,0,0,0,0⟩]]
theorem fZu:aSe fW0 true 11 3 fZr=true :=Kq
def fZl:List (List aj0):=[
 [⟨4,117,0,0,0,0,0⟩],
 [⟨4,117,0,0,0,0,0⟩],
 [⟨5,117,0,0,0,0,0⟩],
 [⟨5,117,0,0,0,0,0⟩],
 [⟨5,117,0,0,0,0,0⟩],
 [⟨6,117,0,0,0,0,0⟩],
 [⟨6,117,0,0,0,0,0⟩],
 [⟨6,117,0,0,0,0,0⟩]]
theorem fZm:aSe fW0 true 19 11 fZl=true :=Kq
def fZn:List (List aj0):=[
 [⟨7,117,0,0,0,0,0⟩],
 [⟨7,117,0,0,0,0,0⟩],
 [⟨7,117,0,0,0,0,0⟩],
 [⟨8,117,0,0,0,0,0⟩],
 [⟨8,117,0,0,0,0,0⟩],
 [⟨8,117,0,0,0,0,0⟩],
 [⟨9,117,0,0,0,0,0⟩],
 [⟨9,117,0,0,0,0,0⟩]]
theorem fZo:aSe fW0 true 27 19 fZn=true :=Kq
def fZp:List (List aj0):=[
 [⟨9,117,0,0,0,0,0⟩],
 [⟨10,117,0,0,0,0,0⟩],
 [⟨10,117,0,0,0,0,0⟩],
 [⟨10,117,1815,4640,28958922516,4,1⟩],
 [⟨11,117,1881,4640,30293550702,4,1⟩],
 [⟨11,117,1947,4640,31657457037,4,1⟩],
 [⟨11,117,2013,4640,33050860613,4,1⟩],
 [⟨12,117,2079,4640,34473949796,4,1⟩]]
theorem fZq:aSe fW0 true 35 27 fZp=true :=Kq
def fZs:List (List aj0):=[
 [⟨12,117,2145,4640,35926884003,4,1⟩],
 [⟨12,117,2211,4640,37409795381,4,1⟩],
 [⟨13,117,2277,4640,38922790409,4,1⟩],
 [⟨13,117,2343,4640,40465951409,4,1⟩],
 [⟨13,117,2409,4640,42039337974,4,1⟩],
 [⟨14,117,2475,4640,43642988305,4,1⟩],
 [⟨14,117,2541,4640,45276920476,4,1⟩],
 [⟨14,117,2607,4640,46941133614,4,1⟩]]
theorem fZt:aSe fW0 true 43 35 fZs=true :=Kq
def fZv:List (List aj0):=[
 [⟨15,117,2673,4640,48635609005,4,1⟩],
 [⟨15,117,2739,4640,50360311125,4,1⟩],
 [⟨15,117,2805,4640,52115188606,4,1⟩],
 [⟨16,117,2871,4640,53900175129,4,1⟩],
 [⟨16,117,2937,4640,55715190268,4,1⟩],
 [⟨16,117,3003,4640,57560140259,4,1⟩]]
theorem fZw:aSe fW0 true 49 43 fZv=true :=Kq
def far:List (List aj0):=(fZr++(fZl++(fZn++(fZp++(fZs++(fZv++[]))))))
theorem coverage:aSi fW0 aSG far=true:=by
 rw[aSi,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(aSg fZI (aSg fZA (aSg fZC (aSg fZE (aSg fZH (aSg fZK (aSg fZM (aSg fZO (aSg fZQ (aSg fZS (aSg fZU (aSg (M:=[]) fZW Kq))))))))))))⟩,(aSg fZu (aSg fZm (aSg fZo (aSg fZq (aSg fZt (aSg (M:=[]) fZw Kq))))))⟩
theorem valid:fW0.aEg:=by
 have h:=coverage
 let W:=fW0
 simp only[aSi,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>aQa aSJ hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact aSh h.1.2 hu hu ht (b:=b)
    (by simp[aRU];omega) (by simp[aSp];omega)
 intro b u hu he hb ht
 exact aSh h.2 hu hu ht (b:=b)
  (by simp[aRU];omega) (by simp[aSp];omega)
end fWI
def fXu:aEl:=⟨1000,21,13,180,[5,3]⟩
namespace fXs
theorem aSJ:aP2 fXu=true :=Kq
def fZF:List (List aj0):=[
 [⟨6,108,200,4280,941050568,4,1⟩,⟨109,229,4320,9120,2465866594,1,1⟩,⟨230,230,9160,9160,2471275008,1,1⟩],
 [⟨4,189,120,7520,1876963917,4,1⟩,⟨190,229,7560,9120,3457243856,1,1⟩,⟨230,230,9160,9160,3464874927,1,1⟩],
 [⟨2,230,165,9160,2961621728,4,5⟩],
 [⟨2,211,231,8400,3502044012,4,5⟩,⟨212,229,8440,9120,5490364234,1,1⟩,⟨230,230,9160,9160,5502798102,1,1⟩],
 [⟨3,198,297,7880,4059222305,1,5⟩,⟨199,229,7920,9120,6547549820,1,1⟩,⟨230,230,9160,9160,6562649406,1,1⟩],
 [⟨3,188,363,7480,4629310511,1,5⟩,⟨189,229,7520,9120,7640230580,1,1⟩,⟨230,230,9160,9160,7658221324,1,1⟩],
 [⟨3,181,429,7200,5231695850,1,5⟩,⟨182,229,7240,9120,8773961058,1,1⟩,⟨230,230,9160,9160,8795100471,1,1⟩],
 [⟨4,176,495,7000,5869821991,1,5⟩,⟨177,229,7040,9120,9953814193,1,1⟩,⟨230,230,9160,9160,9978388120,1,1⟩]]
theorem fZI:aSe fXu false 11 3 fZF=true :=Kq
def fZz:List (List aj0):=[
 [⟨4,172,561,6840,6537878777,1,5⟩,⟨173,229,6880,9120,11184412469,1,1⟩,⟨230,230,9160,9160,11212731445,1,1⟩],
 [⟨4,170,627,6760,7271424518,4,5⟩,⟨171,229,6800,9120,12469947566,1,1⟩,⟨230,230,9160,9160,12502343356,1,1⟩],
 [⟨5,168,693,6680,8031712977,4,6⟩,⟨169,229,6720,9120,13814199176,1,1⟩,⟨230,230,9160,9160,13851021550,1,1⟩],
 [⟨5,167,759,6640,14733617365,1,1⟩,⟨168,229,6680,9120,15220556160,1,4⟩,⟨230,230,9160,9160,15262169966,1,1⟩],
 [⟨5,167,825,6640,17426084173,1,1⟩,⟨168,229,6680,9120,18022246203,1,1⟩,⟨230,230,9160,9160,16738823017,1,1⟩],
 [⟨6,225,891,8960,22914465763,4,6⟩,⟨226,229,9000,9120,19658287902,1,1⟩,⟨230,230,9160,9160,18283671974,1,1⟩],
 [⟨6,224,957,8920,24825432226,4,6⟩,⟨225,229,8960,9120,21366026215,1,1⟩,⟨230,230,9160,9160,19899092557,1,1⟩],
 [⟨6,224,1023,8920,26886964870,4,6⟩,⟨225,229,8960,9120,23147712899,1,1⟩,⟨230,230,9160,9160,21587172815,1,1⟩]]
theorem fZA:aSe fXu false 19 11 fZz=true :=Kq
def fZB:List (List aj0):=[
 [⟨7,225,1089,8960,29124824338,4,7⟩,⟨226,229,9000,9120,25005335134,1,1⟩,⟨230,230,9160,9160,23349740493,1,1⟩],
 [⟨7,226,1155,9000,31469336208,4,7⟩,⟨227,229,9040,9120,26940640028,1,1⟩,⟨230,230,9160,9160,25188389302,5,5⟩],
 [⟨7,227,1221,9040,33923806462,4,8⟩,⟨228,229,9080,9120,28955158053,1,1⟩,⟨230,230,9160,9160,27104503650,5,5⟩],
 [⟨8,228,9080,9080,30950942209,6,8⟩,⟨229,229,9120,9120,31050225101,5,5⟩,⟨230,230,9160,9160,29099281584,6,6⟩],
 [⟨8,229,9120,9120,33227002958,6,9⟩,⟨230,230,9160,9160,31173755797,6,6⟩],
 [⟨8,229,1419,9120,41838777781,4,9⟩,⟨230,230,9160,9160,33328812685,6,6⟩],
 [⟨9,229,1485,9120,44601282986,4,9⟩,⟨230,230,9160,9160,35565209479,7,7⟩],
 [⟨9,229,1551,9120,47463215153,4,9⟩,⟨230,230,9160,9160,37883589547,7,7⟩]]
theorem fZC:aSe fXu false 27 19 fZB=true :=Kq
def fZD:List (List aj0):=[
 [⟨9,229,1617,9120,50425325031,4,9⟩,⟨230,230,9160,9160,40284495989,7,7⟩],
 [⟨10,229,1683,9120,53488249679,4,9⟩,⟨230,230,9160,9160,42768383660,8,8⟩],
 [⟨10,229,1749,9120,56652525478,5,9⟩,⟨230,230,9160,9160,45335629769,8,8⟩],
 [⟨10,229,1815,9120,63573836599,4,7⟩,⟨230,230,9160,9160,47986543192,8,8⟩],
 [⟨11,229,1881,9120,67101748182,5,7⟩,⟨230,230,9160,9160,50721372647,8,8⟩],
 [⟨11,229,1947,9120,70735812571,5,7⟩,⟨230,230,9160,9160,53540313849,9,9⟩],
 [⟨11,229,2013,9120,74476331868,5,7⟩,⟨230,230,9160,9160,56443515775,9,9⟩],
 [⟨12,229,2079,9120,78323546776,5,7⟩,⟨230,230,9160,9160,59431086133,9,9⟩]]
theorem fZE:aSe fXu false 35 27 fZD=true :=Kq
def fZG:List (List aj0):=[
 [⟨12,229,2145,9120,82277643248,5,7⟩,⟨230,230,9160,9160,62503096158,9,9⟩],
 [⟨12,229,9120,9120,73230155114,5,7⟩,⟨230,230,9160,9160,65659584787,9,9⟩],
 [⟨13,229,9120,9120,76765530565,5,7⟩,⟨230,230,9160,9160,68900562323,9,9⟩],
 [⟨13,229,9120,9120,80391801691,5,7⟩,⟨230,230,9160,9160,72226013627,10,10⟩],
 [⟨13,229,9120,9120,84108984973,5,7⟩,⟨230,230,9160,9160,75635900924,10,10⟩],
 [⟨14,229,9120,9120,87917070289,5,7⟩,⟨230,230,9160,9160,79130166250,10,10⟩],
 [⟨14,229,9120,9120,91816023617,5,7⟩,⟨230,230,9160,9160,82708733603,10,10⟩],
 [⟨14,229,9120,9120,95805789431,5,7⟩,⟨230,230,9160,9160,86371510826,10,10⟩]]
theorem fZH:aSe fXu false 43 35 fZG=true :=Kq
def fZJ:List (List aj0):=[
 [⟨15,229,9120,9120,99886292819,5,7⟩,⟨230,230,9160,9160,90118391262,10,10⟩],
 [⟨15,229,9120,9120,104057441365,5,7⟩,⟨230,230,9160,9160,93949255211,10,10⟩],
 [⟨15,229,9120,9120,108319126812,5,7⟩,⟨230,230,9160,9160,97863971208,10,10⟩],
 [⟨16,229,9120,9120,112671226548,5,7⟩,⟨230,230,9160,9160,101862397153,9,9⟩],
 [⟨16,229,9120,9120,117113604912,6,7⟩,⟨230,230,9160,9160,105944381306,9,9⟩],
 [⟨16,229,9120,9120,121646114373,6,7⟩,⟨230,230,9160,9160,110109763165,9,9⟩],
 [⟨17,229,9120,9120,126268596563,6,7⟩,⟨230,230,9160,9160,114358374245,9,9⟩],
 [⟨17,229,9120,9120,130980883206,6,7⟩,⟨230,230,9160,9160,118690038764,9,9⟩]]
theorem fZK:aSe fXu false 51 43 fZJ=true :=Kq
def fZL:List (List aj0):=[
 [⟨17,229,9120,9120,139400036083,6,6⟩,⟨230,230,9160,9160,123104574256,9,9⟩],
 [⟨18,229,9120,9120,144403044847,6,6⟩,⟨230,230,9160,9160,127601792109,9,9⟩],
 [⟨18,229,9120,9120,149497207771,6,6⟩,⟨230,230,9160,9160,132181498049,9,9⟩],
 [⟨18,229,3399,9120,182371317852,7,7⟩,⟨230,230,9160,9160,136843492566,9,9⟩],
 [⟨19,229,3465,9120,188591591873,7,7⟩,⟨230,230,9160,9160,141587571296,9,9⟩],
 [⟨19,229,3531,9120,194918606273,7,7⟩,⟨230,230,9160,9160,146413525363,9,9⟩],
 [⟨19,229,3597,9120,201352102283,7,7⟩,⟨230,230,9160,9160,151321141677,9,9⟩],
 [⟨20,229,3663,9120,207891814424,8,7⟩,⟨230,230,9160,9160,156310203212,9,9⟩]]
theorem fZM:aSe fXu false 59 51 fZL=true :=Kq
def fZN:List (List aj0):=[
 [⟨20,229,3729,9120,214537470944,8,7⟩,⟨230,230,9160,9160,161380489242,9,9⟩],
 [⟨20,229,3795,9120,221288794217,8,7⟩,⟨230,230,9160,9160,166531775564,9,9⟩],
 [⟨21,229,3861,9120,228145501099,8,7⟩,⟨230,230,9160,9160,171763834687,9,9⟩],
 [⟨21,229,3927,9120,235107303245,8,7⟩,⟨230,230,9160,9160,177076436013,9,9⟩],
 [⟨21,229,3993,9120,242173907406,9,7⟩,⟨230,230,9160,9160,182469345986,9,9⟩],
 [⟨22,229,4059,9120,249345015686,9,7⟩,⟨230,230,9160,9160,187942328241,9,9⟩],
 [⟨22,229,4125,9120,256620325783,9,7⟩,⟨230,230,9160,9160,193495143724,9,9⟩],
 [⟨22,229,4191,9120,263999531203,10,7⟩,⟨230,230,9160,9160,199127550810,9,9⟩]]
theorem fZO:aSe fXu false 67 59 fZN=true :=Kq
def fZP:List (List aj0):=[
 [⟨23,229,4257,9120,271482321452,10,7⟩,⟨230,230,9160,9160,204839305403,9,9⟩],
 [⟨23,229,4323,9120,279068382213,10,7⟩,⟨230,230,9160,9160,210630161032,9,9⟩],
 [⟨23,229,4389,9120,286757395511,11,7⟩,⟨230,230,9160,9160,216499868930,9,9⟩],
 [⟨24,229,4455,9120,294549039847,11,7⟩,⟨230,230,9160,9160,222448178110,9,9⟩],
 [⟨24,229,4521,9120,302442990341,12,7⟩,⟨230,230,9160,9160,228474835437,9,9⟩],
 [⟨24,229,9120,9120,263305734378,7,7⟩,⟨230,230,9160,9160,234579585682,9,9⟩],
 [⟨25,229,9120,9120,270173874472,7,7⟩,⟨230,230,9160,9160,240762171584,9,9⟩],
 [⟨25,229,9120,9120,277127944893,7,7⟩,⟨230,230,9160,9160,247022333893,9,9⟩]]
theorem fZQ:aSe fXu false 75 67 fZP=true :=Kq
def fZR:List (List aj0):=[
 [⟨25,229,9120,9120,284167659518,7,7⟩,⟨230,230,9160,9160,253359811420,9,9⟩],
 [⟨26,229,9120,9120,291292729774,7,7⟩,⟨230,230,9160,9160,259774341076,9,9⟩],
 [⟨26,229,9120,9120,298502864697,7,7⟩,⟨230,230,9160,9160,266265657907,9,9⟩],
 [⟨26,229,9120,9120,305797770994,8,7⟩,⟨230,230,9160,9160,272833495125,9,9⟩],
 [⟨27,229,9120,9120,313177153087,8,7⟩,⟨230,230,9160,9160,279477584143,9,9⟩],
 [⟨27,229,9120,9120,320640713168,8,7⟩,⟨230,230,9160,9160,286197654596,10,10⟩],
 [⟨27,229,9120,9120,328188151235,8,7⟩,⟨230,230,9160,9160,292993434368,10,10⟩],
 [⟨28,229,9120,9120,335819165134,8,7⟩,⟨230,230,9160,9160,299864649610,10,10⟩]]
theorem fZS:aSe fXu false 83 75 fZR=true :=Kq
def fZT:List (List aj0):=[
 [⟨28,229,9120,9120,343533450594,8,7⟩,⟨230,230,9160,9160,306811024762,10,10⟩],
 [⟨28,229,9120,9120,351330701254,9,7⟩,⟨230,230,9160,9160,313832282569,10,10⟩],
 [⟨29,229,9120,9120,362202664526,7,5⟩,⟨230,230,9160,9160,320928144092,10,10⟩],
 [⟨29,229,9120,9120,370227219708,7,6⟩,⟨230,230,9160,9160,328098328729,10,10⟩],
 [⟨29,229,9120,9120,378334442566,7,6⟩,⟨230,230,9160,9160,335342554219,10,10⟩],
 [⟨30,229,9120,9120,386524016408,7,6⟩,⟨230,230,9160,9160,342660536655,11,11⟩],
 [⟨30,229,9120,9120,394795622543,7,6⟩,⟨230,230,9160,9160,350051990493,11,11⟩],
 [⟨30,229,9120,9120,403148940305,7,6⟩,⟨230,230,9160,9160,357516628561,11,11⟩]]
theorem fZU:aSe fXu false 91 83 fZT=true :=Kq
def fZV:List (List aj0):=[
 [⟨31,229,9120,9120,411583647062,7,6⟩,⟨230,230,9160,9160,365054162062,11,11⟩],
 [⟨31,229,9120,9120,420099418234,8,6⟩,⟨230,230,9160,9160,372664300580,11,11⟩],
 [⟨31,229,9120,9120,428695927304,8,6⟩,⟨230,230,9160,9160,380346752089,12,12⟩],
 [⟨32,229,9120,9120,437372845827,8,6⟩,⟨230,230,9160,9160,388101222948,12,12⟩],
 [⟨32,229,9120,9120,446129843442,8,6⟩,⟨230,230,9160,9160,395927417912,12,12⟩],
 [⟨32,229,9120,9120,454966587877,8,6⟩,⟨230,230,9160,9160,403825040129,14,14⟩]]
theorem fZW:aSe fXu false 97 91 fZV=true :=Kq
def aSG:List (List aj0):=(fZF++(fZz++(fZB++(fZD++(fZG++(fZJ++(fZL++(fZN++(fZP++(fZR++(fZT++(fZV++[]))))))))))))
def fZr:List (List aj0):=[
 [⟨1,115,0,0,0,0,0⟩],
 [⟨2,115,0,0,0,0,0⟩],
 [⟨2,115,0,0,0,0,0⟩],
 [⟨2,115,0,0,0,0,0⟩],
 [⟨3,115,0,0,0,0,0⟩],
 [⟨3,115,0,0,0,0,0⟩],
 [⟨3,115,0,0,0,0,0⟩],
 [⟨4,115,0,0,0,0,0⟩]]
theorem fZu:aSe fXu true 11 3 fZr=true :=Kq
def fZl:List (List aj0):=[
 [⟨4,115,0,0,0,0,0⟩],
 [⟨4,115,0,0,0,0,0⟩],
 [⟨5,115,0,0,0,0,0⟩],
 [⟨5,115,0,0,0,0,0⟩],
 [⟨5,115,0,0,0,0,0⟩],
 [⟨6,115,0,0,0,0,0⟩],
 [⟨6,115,0,0,0,0,0⟩],
 [⟨6,115,0,0,0,0,0⟩]]
theorem fZm:aSe fXu true 19 11 fZl=true :=Kq
def fZn:List (List aj0):=[
 [⟨7,115,0,0,0,0,0⟩],
 [⟨7,115,0,0,0,0,0⟩],
 [⟨7,115,0,0,0,0,0⟩],
 [⟨8,115,0,0,0,0,0⟩],
 [⟨8,115,0,0,0,0,0⟩],
 [⟨8,115,0,0,0,0,0⟩],
 [⟨9,115,1485,4560,19474684694,4,1⟩],
 [⟨9,115,1551,4560,20564553287,4,1⟩]]
theorem fZo:aSe fXu true 27 19 fZn=true :=Kq
def fZp:List (List aj0):=[
 [⟨9,115,1617,4560,21684147923,4,1⟩],
 [⟨10,115,1683,4560,22833775956,4,1⟩],
 [⟨10,115,1749,4560,24013701866,4,1⟩],
 [⟨10,115,1815,4560,25224150327,4,1⟩],
 [⟨11,115,1881,4560,26465309089,4,1⟩],
 [⟨11,115,1947,4560,27737331683,4,1⟩],
 [⟨11,115,2013,4560,29040339940,4,1⟩],
 [⟨12,115,2079,4560,30374426338,4,1⟩]]
theorem fZq:aSe fXu true 35 27 fZp=true :=Kq
def fZs:List (List aj0):=[
 [⟨12,115,2145,4560,31739656177,4,1⟩],
 [⟨12,115,2211,4560,33136069588,4,1⟩],
 [⟨13,115,2277,4560,34563683391,4,1⟩],
 [⟨13,115,2343,4560,36022492799,4,1⟩],
 [⟨13,115,2409,4560,37512472993,4,1⟩],
 [⟨14,115,2475,4560,39033580559,4,1⟩],
 [⟨14,115,2541,4560,40585754809,4,1⟩],
 [⟨14,115,2607,4560,42168918990,4,1⟩]]
theorem fZt:aSe fXu true 43 35 fZs=true :=Kq
def fZv:List (List aj0):=[
 [⟨15,115,2673,4560,43782981388,4,1⟩],
 [⟨15,115,2739,4560,45427836339,4,1⟩],
 [⟨15,115,2805,4560,47103365150,5,1⟩],
 [⟨16,115,2871,4560,48809436941,5,1⟩],
 [⟨16,115,2937,4560,50545909412,5,1⟩],
 [⟨16,115,3003,4560,52312629539,5,1⟩]]
theorem fZw:aSe fXu true 49 43 fZv=true :=Kq
def far:List (List aj0):=(fZr++(fZl++(fZn++(fZp++(fZs++(fZv++[]))))))
theorem coverage:aSi fXu aSG far=true:=by
 rw[aSi,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(aSg fZI (aSg fZA (aSg fZC (aSg fZE (aSg fZH (aSg fZK (aSg fZM (aSg fZO (aSg fZQ (aSg fZS (aSg fZU (aSg (M:=[]) fZW Kq))))))))))))⟩,(aSg fZu (aSg fZm (aSg fZo (aSg fZq (aSg fZt (aSg (M:=[]) fZw Kq))))))⟩
theorem valid:fXu.aEg:=by
 have h:=coverage
 let W:=fXu
 simp only[aSi,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>aQa aSJ hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact aSh h.1.2 hu hu ht (b:=b)
    (by simp[aRU];omega) (by simp[aSp];omega)
 intro b u hu he hb ht
 exact aSh h.2 hu hu ht (b:=b)
  (by simp[aRU];omega) (by simp[aSp];omega)
end fXs
def fW1:aEl:=⟨900,27,12,170,[4,3]⟩
namespace fWJ
theorem aSJ:aP2 fW1=true :=Kq
def fZF:List (List aj0):=[
 [⟨5,94,160,3720,832389801,4,1⟩,⟨95,224,3760,8920,2313759032,1,1⟩],
 [⟨4,205,120,8160,1857372666,4,1⟩,⟨206,224,8200,8920,3245076002,1,1⟩],
 [⟨2,212,165,8440,2698478572,4,5⟩,⟨213,224,8480,8920,4190881532,1,1⟩],
 [⟨2,194,231,7720,3187533939,1,5⟩,⟨195,224,7760,8920,5159675936,1,1⟩],
 [⟨3,182,297,7240,3695185095,1,5⟩,⟨183,224,7280,8920,6158374666,1,1⟩],
 [⟨3,173,363,6880,4217982736,1,5⟩,⟨174,224,6920,8920,7193104552,1,1⟩],
 [⟨3,167,429,6640,4775603912,1,5⟩,⟨168,224,6680,8920,8269417296,1,1⟩],
 [⟨4,163,495,6480,5371986818,1,5⟩,⟨164,224,6520,8920,9392359648,1,1⟩]]
theorem fZI:aSe fW1 false 11 3 fZF=true :=Kq
def fZz:List (List aj0):=[
 [⟨4,159,561,6320,5979253218,1,5⟩,⟨160,224,6360,8920,10566504189,1,1⟩],
 [⟨4,157,627,6240,6648901991,1,5⟩,⟨158,224,6280,8920,11795971070,1,1⟩],
 [⟨5,155,693,6160,7342294553,4,5⟩,⟨156,224,6200,8920,13084450166,1,5⟩],
 [⟨5,155,759,6160,13506564090,1,1⟩,⟨156,224,6200,8920,14435226108,1,6⟩],
 [⟨5,155,825,6160,15977360935,1,1⟩,⟨156,224,6200,8920,17101742809,1,5⟩],
 [⟨6,209,891,8320,21045707512,4,6⟩,⟨210,224,8360,8920,18677080960,1,1⟩],
 [⟨6,209,957,8320,22877515411,4,6⟩,⟨210,224,8360,8920,20324017106,1,1⟩],
 [⟨6,209,1023,8320,24788850967,4,6⟩,⟨210,224,8360,8920,22044678036,1,1⟩]]
theorem fZA:aSe fW1 false 19 11 fZz=true :=Kq
def fZB:List (List aj0):=[
 [⟨7,210,1089,8360,26870620796,4,7⟩,⟨211,224,8400,8920,23840926220,1,5⟩],
 [⟨7,211,1155,8400,29053430216,4,7⟩,⟨212,224,8440,8920,25714386253,1,5⟩],
 [⟨7,211,1221,8400,31233557245,4,8⟩,⟨212,224,8440,8920,27666469792,1,6⟩],
 [⟨8,213,8480,8480,28612672811,6,8⟩,⟨214,224,8520,8920,29698398721,5,6⟩],
 [⟨8,213,1353,8480,36111501411,4,9⟩,⟨214,224,8520,8920,31811226394,5,6⟩],
 [⟨8,214,1419,8520,38717097090,4,9⟩,⟨215,224,8560,8920,34005856921,6,7⟩],
 [⟨9,215,8560,8560,35145802865,6,10⟩,⟨216,224,8600,8920,36283062530,6,7⟩],
 [⟨9,215,1551,8560,44112773118,4,10⟩,⟨216,224,8600,8920,38643499096,6,8⟩]]
theorem fZC:aSe fW1 false 27 19 fZB=true :=Kq
def fZD:List (List aj0):=[
 [⟨9,216,1617,8600,47056046248,4,11⟩,⟨217,224,8640,8920,41087719945,6,8⟩],
 [⟨10,217,8640,8640,42510270151,6,11⟩,⟨218,224,8680,8920,43616188084,7,8⟩],
 [⟨10,218,8680,8680,45212834095,6,12⟩,⟨219,224,8720,8920,46229286980,7,9⟩],
 [⟨10,224,1815,8920,61154267734,4,11⟩],
 [⟨11,224,1881,8920,64589856501,5,10⟩],
 [⟨11,224,1947,8920,68129818204,5,10⟩],
 [⟨11,224,2013,8920,71774387804,5,10⟩],
 [⟨12,224,2079,8920,75523744065,5,10⟩]]
theorem fZE:aSe fW1 false 35 27 fZD=true :=Kq
def fZG:List (List aj0):=[
 [⟨12,224,2145,8920,79378015841,5,10⟩],
 [⟨12,224,2211,8920,83337287604,5,10⟩],
 [⟨13,224,2277,8920,87401604308,5,9⟩],
 [⟨13,224,2343,8920,91570975664,5,9⟩],
 [⟨13,224,8920,8920,81293409466,6,9⟩],
 [⟨14,224,8920,8920,85007884990,6,9⟩],
 [⟨14,224,8920,8920,88811340420,6,9⟩],
 [⟨14,224,8920,8920,92703692773,6,9⟩]]
theorem fZH:aSe fW1 false 43 35 fZG=true :=Kq
def fZJ:List (List aj0):=[
 [⟨15,224,8920,8920,96684841769,6,9⟩],
 [⟨15,224,8920,8920,100754671523,6,9⟩],
 [⟨15,224,8920,8920,104913052049,6,8⟩],
 [⟨16,224,8920,8920,109159840591,6,8⟩],
 [⟨16,224,8920,8920,113494882796,6,8⟩],
 [⟨16,224,8920,8920,117918013758,6,8⟩],
 [⟨17,224,3069,8920,144344538424,6,8⟩],
 [⟨17,224,3135,8920,149766520872,6,8⟩]]
theorem fZK:aSe fW1 false 51 43 fZJ=true :=Kq
def fZL:List (List aj0):=[
 [⟨17,224,3201,8920,159385582785,6,8⟩],
 [⟨18,224,3267,8920,165141882712,6,7⟩],
 [⟨18,224,3333,8920,171003121676,7,7⟩],
 [⟨18,224,3399,8920,176969049485,7,7⟩],
 [⟨19,224,3465,8920,183039408488,7,7⟩],
 [⟨19,224,3531,8920,189213934104,7,7⟩],
 [⟨19,224,3597,8920,195492355297,7,7⟩],
 [⟨20,224,3663,8920,201874395000,7,7⟩]]
theorem fZM:aSe fW1 false 59 51 fZL=true :=Kq
def fZN:List (List aj0):=[
 [⟨20,224,3729,8920,208359770500,8,7⟩],
 [⟨20,224,3795,8920,214948193772,8,7⟩],
 [⟨21,224,3861,8920,221639371796,8,7⟩],
 [⟨21,224,3927,8920,228433006830,8,7⟩],
 [⟨21,224,3993,8920,235328796660,8,7⟩],
 [⟨22,224,4059,8920,242326434826,9,7⟩],
 [⟨22,224,4125,8920,249425610825,9,7⟩],
 [⟨22,224,4191,8920,256626010293,9,7⟩]]
theorem fZO:aSe fW1 false 67 59 fZN=true :=Kq
def fZP:List (List aj0):=[
 [⟨23,224,4257,8920,263927315173,9,7⟩],
 [⟨23,224,4323,8920,271329203862,10,7⟩],
 [⟨23,224,4389,8920,278831351348,10,7⟩],
 [⟨24,224,4455,8920,286433429332,10,7⟩],
 [⟨24,224,4521,8920,294135106340,11,7⟩],
 [⟨24,224,4587,8920,301936047819,12,7⟩],
 [⟨25,224,4653,8920,309835916232,12,7⟩],
 [⟨25,224,4719,8920,317834371139,14,7⟩]]
theorem fZQ:aSe fW1 false 75 67 fZP=true :=Kq
def fZR:List (List aj0):=[
 [⟨25,224,4785,8920,325931069270,14,7⟩],
 [⟨26,224,4851,8920,334125664593,14,8⟩],
 [⟨26,224,4917,8920,342417808375,16,8⟩],
 [⟨26,224,8920,8920,297544954733,8,8⟩],
 [⟨27,224,8920,8920,304742702069,8,8⟩],
 [⟨27,224,8920,8920,312022286658,8,8⟩],
 [⟨27,224,8920,8920,319383403974,8,8⟩],
 [⟨28,224,8920,8920,326825747391,8,8⟩]]
theorem fZS:aSe fW1 false 83 75 fZR=true :=Kq
def fZT:List (List aj0):=[
 [⟨28,224,8920,8920,334349008210,9,8⟩],
 [⟨28,224,8920,8920,341952875687,9,8⟩],
 [⟨29,224,8920,8920,352535665473,7,6⟩],
 [⟨29,224,8920,8920,360360521109,7,6⟩],
 [⟨29,224,8920,8920,368265655190,7,6⟩],
 [⟨30,224,8920,8920,376250746677,7,6⟩],
 [⟨30,224,8920,8920,384315472549,7,6⟩],
 [⟨30,224,8920,8920,392459507819,7,6⟩]]
theorem fZU:aSe fW1 false 91 83 fZT=true :=Kq
def fZV:List (List aj0):=[
 [⟨31,224,8920,8920,400682525542,7,6⟩],
 [⟨31,224,8920,8920,408984196824,8,6⟩],
 [⟨31,224,8920,8920,417364190834,8,6⟩],
 [⟨32,224,8920,8920,425822174809,8,6⟩],
 [⟨32,224,8920,8920,434357814057,8,6⟩],
 [⟨32,224,8920,8920,442970771967,8,6⟩],
 [⟨33,224,8920,8920,451660710007,8,6⟩]]
theorem fZW:aSe fW1 false 98 91 fZV=true :=Kq
def aSG:List (List aj0):=(fZF++(fZz++(fZB++(fZD++(fZG++(fZJ++(fZL++(fZN++(fZP++(fZR++(fZT++(fZV++[]))))))))))))
def fZr:List (List aj0):=[
 [⟨1,112,0,0,0,0,0⟩],
 [⟨2,112,0,0,0,0,0⟩],
 [⟨2,112,0,0,0,0,0⟩],
 [⟨2,112,0,0,0,0,0⟩],
 [⟨3,112,0,0,0,0,0⟩],
 [⟨3,112,0,0,0,0,0⟩],
 [⟨3,112,0,0,0,0,0⟩],
 [⟨4,112,0,0,0,0,0⟩]]
theorem fZu:aSe fW1 true 11 3 fZr=true :=Kq
def fZl:List (List aj0):=[
 [⟨4,112,0,0,0,0,0⟩],
 [⟨4,112,0,0,0,0,0⟩],
 [⟨5,112,0,0,0,0,0⟩],
 [⟨5,112,0,0,0,0,0⟩],
 [⟨5,112,0,0,0,0,0⟩],
 [⟨6,112,0,0,0,0,0⟩],
 [⟨6,112,0,0,0,0,0⟩],
 [⟨6,112,0,0,0,0,0⟩]]
theorem fZm:aSe fW1 true 19 11 fZl=true :=Kq
def fZn:List (List aj0):=[
 [⟨7,112,0,0,0,0,0⟩],
 [⟨7,112,0,0,0,0,0⟩],
 [⟨7,112,0,0,0,0,0⟩],
 [⟨8,112,0,0,0,0,0⟩],
 [⟨8,112,0,0,0,0,0⟩],
 [⟨8,112,1419,4440,17461389084,1,1⟩],
 [⟨9,112,1485,4440,18480094519,4,1⟩],
 [⟨9,112,1551,4440,19527789595,4,1⟩]]
theorem fZo:aSe fW1 true 27 19 fZn=true :=Kq
def fZp:List (List aj0):=[
 [⟨9,112,1617,4440,20604790939,4,1⟩],
 [⟨10,112,1683,4440,21711369968,4,1⟩],
 [⟨10,112,1749,4440,22847756246,4,1⟩],
 [⟨10,112,1815,4440,24014140644,4,1⟩],
 [⟨11,112,1881,4440,25210678288,4,1⟩],
 [⟨11,112,1947,4440,26437491304,4,1⟩],
 [⟨11,112,2013,4440,27694671360,4,1⟩],
 [⟨12,112,2079,4440,28982282017,4,1⟩]]
theorem fZq:aSe fW1 true 35 27 fZp=true :=Kq
def fZs:List (List aj0):=[
 [⟨12,112,2145,4440,30300360895,4,1⟩],
 [⟨12,112,2211,4440,31648921664,4,1⟩],
 [⟨13,112,2277,4440,33027955867,4,1⟩],
 [⟨13,112,2343,4440,34437434594,4,1⟩],
 [⟨13,112,2409,4440,35877310007,4,1⟩],
 [⟨14,112,2475,4440,37347516736,4,1⟩],
 [⟨14,112,2541,4440,38847973149,4,1⟩],
 [⟨14,112,2607,4440,40378582512,4,1⟩]]
theorem fZt:aSe fW1 true 43 35 fZs=true :=Kq
def fZv:List (List aj0):=[
 [⟨15,112,2673,4440,41939234040,4,1⟩],
 [⟨15,112,2739,4440,43529803857,4,1⟩],
 [⟨15,112,2805,4440,45150155868,4,1⟩],
 [⟨16,112,2871,4440,46800142547,5,1⟩],
 [⟨16,112,2937,4440,48479605655,5,1⟩],
 [⟨16,112,3003,4440,50188376896,5,1⟩]]
theorem fZw:aSe fW1 true 49 43 fZv=true :=Kq
def far:List (List aj0):=(fZr++(fZl++(fZn++(fZp++(fZs++(fZv++[]))))))
theorem coverage:aSi fW1 aSG far=true:=by
 rw[aSi,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(aSg fZI (aSg fZA (aSg fZC (aSg fZE (aSg fZH (aSg fZK (aSg fZM (aSg fZO (aSg fZQ (aSg fZS (aSg fZU (aSg (M:=[]) fZW Kq))))))))))))⟩,(aSg fZu (aSg fZm (aSg fZo (aSg fZq (aSg fZt (aSg (M:=[]) fZw Kq))))))⟩
theorem valid:fW1.aEg:=by
 have h:=coverage
 let W:=fW1
 simp only[aSi,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>aQa aSJ hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact aSh h.1.2 hu hu ht (b:=b)
    (by simp[aRU];omega) (by simp[aSp];omega)
 intro b u hu he hb ht
 exact aSh h.2 hu hu ht (b:=b)
  (by simp[aRU];omega) (by simp[aSp];omega)
end fWJ
def fZi:aEl:=⟨2360,25,7,74,[14,10,5]⟩
namespace fZg
theorem aSJ:aP2 fZi=true :=Kq
def fZF:List (List aj0):=[
 [⟨15,123,560,4880,1542832318,4,1⟩,⟨124,226,4920,9000,3760919570,1,1⟩],
 [⟨11,226,400,9000,2934890855,4,1⟩],
 [⟨6,132,200,5240,3083731853,4,1⟩,⟨133,226,5280,9000,6768005708,1,1⟩],
 [⟨2,143,231,5680,4332388046,4,1⟩,⟨144,226,5720,9000,8287967717,1,1⟩],
 [⟨3,226,297,9000,6514763372,4,4⟩],
 [⟨3,226,363,9000,7580370725,4,4⟩],
 [⟨3,226,429,9000,8677464595,4,4⟩],
 [⟨4,226,495,9000,9810137640,1,5⟩]]
theorem fZI:aSe fZi false 11 3 fZF=true :=Kq
def fZz:List (List aj0):=[
 [⟨4,221,561,8800,10845023003,1,5⟩,⟨222,226,8840,9000,16255799871,1,1⟩],
 [⟨4,217,627,8640,11916189320,1,5⟩,⟨218,226,8680,9000,17950385757,1,1⟩],
 [⟨5,214,693,8520,22426036058,1,1⟩,⟨215,226,8560,9000,19686701522,1,1⟩],
 [⟨5,226,759,9000,25310676694,1,1⟩],
 [⟨5,226,825,9000,29836716392,1,1⟩],
 [⟨6,226,891,9000,32217890385,1,1⟩],
 [⟨6,226,957,9000,34662278546,1,1⟩],
 [⟨6,226,1023,9000,37172790830,1,1⟩]]
theorem fZA:aSe fZi false 19 11 fZz=true :=Kq
def fZB:List (List aj0):=[
 [⟨7,226,1089,9000,39752148795,1,1⟩],
 [⟨7,226,1155,9000,42402891317,1,1⟩],
 [⟨7,226,1221,9000,45127380962,1,1⟩],
 [⟨8,226,1287,9000,47927810930,1,1⟩],
 [⟨8,226,1353,9000,50806212413,1,1⟩],
 [⟨8,226,1419,9000,53764462256,4,1⟩],
 [⟨9,226,1485,9000,56804290793,4,1⟩],
 [⟨9,226,1551,9000,59927289743,4,1⟩]]
theorem fZC:aSe fZi false 27 19 fZB=true :=Kq
def fZD:List (List aj0):=[
 [⟨9,226,1617,9000,63134920080,4,1⟩],
 [⟨10,226,1683,9000,66428519789,4,1⟩],
 [⟨10,226,1749,9000,69809311437,4,1⟩],
 [⟨10,226,1815,9000,78460464483,4,1⟩],
 [⟨11,226,1881,9000,82213873597,4,1⟩],
 [⟨11,226,1947,9000,86059915882,4,1⟩],
 [⟨11,226,2013,9000,89999517907,4,1⟩],
 [⟨12,226,2079,9000,94033520526,4,1⟩]]
theorem fZE:aSe fZi false 35 27 fZD=true :=Kq
def fZG:List (List aj0):=[
 [⟨12,226,2145,9000,98162684567,4,1⟩],
 [⟨12,226,2211,9000,102387696207,4,1⟩],
 [⟨13,226,2277,9000,106709172057,4,1⟩],
 [⟨13,226,2343,9000,111127663938,4,1⟩],
 [⟨13,226,2409,9000,115643663364,4,1⟩],
 [⟨14,226,2475,9000,120257605745,4,1⟩],
 [⟨14,226,2541,9000,124969874310,4,1⟩],
 [⟨14,226,2607,9000,129780803764,4,1⟩]]
theorem fZH:aSe fZi false 43 35 fZG=true :=Kq
def fZJ:List (List aj0):=[
 [⟨15,226,2673,9000,134690683698,4,1⟩],
 [⟨15,226,2739,9000,139699761759,4,1⟩],
 [⟨15,226,2805,9000,144808246591,4,1⟩],
 [⟨16,226,2871,9000,150016310569,4,1⟩],
 [⟨16,226,2937,9000,155324092329,4,1⟩],
 [⟨16,226,3003,9000,160731699115,4,1⟩],
 [⟨17,226,3069,9000,166239208949,4,1⟩],
 [⟨17,226,3135,9000,171846672641,4,1⟩]]
theorem fZK:aSe fZi false 51 43 fZJ=true :=Kq
def fZL:List (List aj0):=[
 [⟨17,226,3201,9000,182972987521,4,1⟩],
 [⟨18,226,3267,9000,188921166044,4,1⟩],
 [⟨18,226,3333,9000,194971204949,4,1⟩],
 [⟨18,226,3399,9000,201123077680,4,1⟩],
 [⟨19,226,3465,9000,207376737317,5,1⟩],
 [⟨19,226,3531,9000,213732117883,5,1⟩],
 [⟨19,226,3597,9000,220189135558,5,1⟩],
 [⟨20,226,3663,9000,226747689795,5,1⟩]]
theorem fZM:aSe fZi false 59 51 fZL=true :=Kq
def fZN:List (List aj0):=[
 [⟨20,226,3729,9000,233407664364,5,1⟩],
 [⟨20,226,3795,9000,240168928303,5,1⟩],
 [⟨21,226,3861,9000,247031336816,5,1⟩],
 [⟨21,226,3927,9000,253994732089,5,1⟩],
 [⟨21,226,3993,9000,261058944052,5,1⟩],
 [⟨22,226,4059,9000,268223791086,5,1⟩],
 [⟨22,226,4125,9000,275489080678,5,1⟩],
 [⟨22,226,4191,9000,282854610020,5,1⟩]]
theorem fZO:aSe fZi false 67 59 fZN=true :=Kq
def fZP:List (List aj0):=[
 [⟨23,226,4257,9000,290320166573,5,1⟩],
 [⟨23,226,4323,9000,297885528586,5,1⟩],
 [⟨23,226,4389,9000,305550465578,5,1⟩],
 [⟨24,226,4455,9000,313314738784,5,1⟩],
 [⟨24,226,4521,9000,321178101567,5,1⟩],
 [⟨24,226,4587,9000,329140299805,5,1⟩],
 [⟨25,226,4653,9000,337201072244,6,1⟩],
 [⟨25,226,4719,9000,345360150834,6,1⟩]]
theorem fZQ:aSe fZi false 75 67 fZP=true :=Kq
def fZR:List (List aj0):=[
 [⟨25,226,4785,9000,353617261029,6,1⟩],
 [⟨26,226,4851,9000,361972122079,6,1⟩],
 [⟨26,226,4917,9000,370424447288,6,1⟩],
 [⟨26,226,4983,9000,378973944267,6,1⟩],
 [⟨27,226,5049,9000,387620315158,6,1⟩],
 [⟨27,226,5115,9000,396363256845,6,1⟩],
 [⟨27,226,5181,9000,405202461159,6,1⟩],
 [⟨28,226,5247,9000,414137615053,6,1⟩]]
theorem fZS:aSe fZi false 83 75 fZR=true :=Kq
def fZT:List (List aj0):=[
 [⟨28,226,5313,9000,423168400778,6,1⟩],
 [⟨28,226,5379,9000,432294496040,6,1⟩],
 [⟨29,226,5445,9000,445476666544,6,1⟩],
 [⟨29,226,5511,9000,454866509571,6,1⟩],
 [⟨29,226,5577,9000,464351380184,6,1⟩],
 [⟨30,226,5643,9000,473930937588,6,1⟩],
 [⟨30,226,5709,9000,483604837016,6,1⟩],
 [⟨30,226,5775,9000,493372729831,6,1⟩]]
theorem fZU:aSe fZi false 91 83 fZT=true :=Kq
def fZV:List (List aj0):=[
 [⟨31,226,5841,9000,503234263633,6,1⟩],
 [⟨31,226,5907,9000,513189082340,6,1⟩],
 [⟨31,226,5973,9000,523236826282,6,1⟩],
 [⟨32,226,6039,9000,533377132275,6,1⟩],
 [⟨32,226,6105,9000,543609633696,7,1⟩],
 [⟨32,226,6171,9000,553933960552,7,1⟩],
 [⟨33,226,6237,9000,564349739542,7,1⟩],
 [⟨33,226,6303,9000,574856594118,7,1⟩]]
theorem fZW:aSe fZi false 99 91 fZV=true :=Kq
def fZX:List (List aj0):=[
 [⟨33,226,6369,9000,513150776739,12,7⟩],
 [⟨34,226,6435,9000,522641712832,14,7⟩],
 [⟨34,226,6501,9000,532212829466,14,7⟩],
 [⟨34,226,6567,9000,541863773466,14,8⟩]]
theorem fZY:aSe fZi false 103 99 fZX=true :=Kq
def aSG:List (List aj0):=(fZF++(fZz++(fZB++(fZD++(fZG++(fZJ++(fZL++(fZN++(fZP++(fZR++(fZT++(fZV++(fZX++[])))))))))))))
def fZr:List (List aj0):=[
 [⟨1,113,0,0,0,0,0⟩],
 [⟨2,113,0,0,0,0,0⟩],
 [⟨2,113,0,0,0,0,0⟩],
 [⟨2,113,0,0,0,0,0⟩],
 [⟨3,113,0,0,0,0,0⟩],
 [⟨3,113,0,0,0,0,0⟩],
 [⟨3,113,0,0,0,0,0⟩],
 [⟨4,113,0,0,0,0,0⟩]]
theorem fZu:aSe fZi true 11 3 fZr=true :=Kq
def fZl:List (List aj0):=[
 [⟨4,113,0,0,0,0,0⟩],
 [⟨4,113,0,0,0,0,0⟩],
 [⟨5,113,0,0,0,0,0⟩],
 [⟨5,113,0,0,0,0,0⟩],
 [⟨5,113,0,0,0,0,0⟩],
 [⟨6,113,0,0,0,0,0⟩],
 [⟨6,113,0,0,0,0,0⟩],
 [⟨6,113,0,0,0,0,0⟩]]
theorem fZm:aSe fZi true 19 11 fZl=true :=Kq
def fZn:List (List aj0):=[
 [⟨7,113,0,0,0,0,0⟩],
 [⟨7,113,0,0,0,0,0⟩],
 [⟨7,113,0,0,0,0,0⟩],
 [⟨8,113,0,0,0,0,0⟩],
 [⟨8,113,0,0,0,0,0⟩],
 [⟨8,113,0,0,0,0,0⟩],
 [⟨9,113,0,0,0,0,0⟩],
 [⟨9,113,0,0,0,0,0⟩]]
theorem fZo:aSe fZi true 27 19 fZn=true :=Kq
def fZp:List (List aj0):=[
 [⟨9,113,0,0,0,0,0⟩],
 [⟨10,113,0,0,0,0,0⟩],
 [⟨10,113,0,0,0,0,0⟩],
 [⟨10,113,0,0,0,0,0⟩],
 [⟨11,113,0,0,0,0,0⟩],
 [⟨11,113,0,0,0,0,0⟩],
 [⟨11,113,0,0,0,0,0⟩],
 [⟨12,113,0,0,0,0,0⟩]]
theorem fZq:aSe fZi true 35 27 fZp=true :=Kq
def fZs:List (List aj0):=[
 [⟨12,113,0,0,0,0,0⟩],
 [⟨12,113,0,0,0,0,0⟩],
 [⟨13,113,0,0,0,0,0⟩],
 [⟨13,113,0,0,0,0,0⟩],
 [⟨13,113,2409,4480,47021393358,1,1⟩],
 [⟨14,113,2475,4480,48674558855,1,1⟩],
 [⟨14,113,2541,4480,50354299670,1,1⟩],
 [⟨14,113,2607,4480,52060686520,1,1⟩]]
theorem fZt:aSe fZi true 43 35 fZs=true :=Kq
def fZv:List (List aj0):=[
 [⟨15,113,2673,4480,53793771653,1,1⟩],
 [⟨15,113,2739,4480,55553589639,1,1⟩],
 [⟨15,113,2805,4480,57340158128,1,1⟩],
 [⟨16,113,2871,4480,59153478570,1,1⟩],
 [⟨16,113,2937,4480,60993536909,1,1⟩],
 [⟨16,113,3003,4480,62860304240,1,1⟩],
 [⟨17,113,3069,4480,64753737430,1,1⟩],
 [⟨17,113,3135,4480,66673779719,1,1⟩]]
theorem fZw:aSe fZi true 51 43 fZv=true :=Kq
def fZx:List (List aj0):=[
 [⟨17,113,3201,4480,68620361278,1,1⟩]]
theorem fZy:aSe fZi true 52 51 fZx=true :=Kq
def far:List (List aj0):=(fZr++(fZl++(fZn++(fZp++(fZs++(fZv++(fZx++[])))))))
theorem coverage:aSi fZi aSG far=true:=by
 rw[aSi,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(aSg fZI (aSg fZA (aSg fZC (aSg fZE (aSg fZH (aSg fZK (aSg fZM (aSg fZO (aSg fZQ (aSg fZS (aSg fZU (aSg fZW (aSg (M:=[]) fZY Kq)))))))))))))⟩,(aSg fZu (aSg fZm (aSg fZo (aSg fZq (aSg fZt (aSg fZw (aSg (M:=[]) fZy Kq)))))))⟩
theorem valid:fZi.aEg:=by
 have h:=coverage
 let W:=fZi
 simp only[aSi,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>aQa aSJ hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact aSh h.1.2 hu hu ht (b:=b)
    (by simp[aRU];omega) (by simp[aSp];omega)
 intro b u hu he hb ht
 exact aSh h.2 hu hu ht (b:=b)
  (by simp[aRU];omega) (by simp[aSp];omega)
end fZg
def fZh:aEl:=⟨1600,8,12,105,[7,3]⟩
namespace fZf
theorem aSJ:aP2 fZh=true :=Kq
def fZF:List (List aj0):=[
 [⟨8,57,280,2240,861314103,4,1⟩,⟨58,229,2280,9120,3117909626,1,1⟩,⟨230,243,9160,9680,3212260203,1,1⟩],
 [⟨4,97,120,3840,1690368455,4,1⟩,⟨98,229,3880,9120,4365295248,1,1⟩,⟨230,243,9160,9680,4497892278,1,1⟩],
 [⟨2,150,165,5960,2989938453,4,1⟩,⟨151,229,6000,9120,5622125220,1,1⟩,⟨230,243,9160,9680,5794080693,1,1⟩],
 [⟨2,243,231,9680,4714142499,4,4⟩],
 [⟨3,243,297,9680,5632119850,4,4⟩],
 [⟨3,240,363,9560,6541374853,4,5⟩,⟨241,243,9600,9680,9821914669,1,1⟩],
 [⟨3,231,429,9200,7369131284,4,5⟩,⟨232,243,9240,9680,11230273468,1,1⟩],
 [⟨4,224,495,8920,8228634668,4,5⟩,⟨225,229,8960,9120,12277073147,1,1⟩,⟨230,243,9160,9680,12679908226,1,1⟩]]
theorem fZI:aSe fZh false 11 3 fZF=true :=Kq
def fZz:List (List aj0):=[
 [⟨4,218,561,8680,9112617042,4,5⟩,⟨219,229,8720,9120,13716637898,1,1⟩,⟨230,243,9160,9680,14175327414,1,1⟩],
 [⟨4,214,627,8520,10057799714,4,5⟩,⟨215,229,8560,9120,15202157930,1,1⟩,⟨230,243,9160,9680,15720722484,1,1⟩],
 [⟨5,211,693,8400,18750880026,1,1⟩,⟨212,229,8440,9120,16737242546,1,1⟩,⟨230,243,9160,9680,17319977936,1,1⟩],
 [⟨5,209,759,8320,20399107604,1,1⟩,⟨210,229,8360,9120,18325233685,1,1⟩,⟨230,243,9160,9680,18976679984,1,1⟩],
 [⟨5,229,825,9120,25513618509,4,1⟩,⟨230,243,9160,9680,20694126062,1,1⟩],
 [⟨6,229,891,9120,27660569145,4,1⟩,⟨230,243,9160,9680,22475335927,1,1⟩],
 [⟨6,229,957,9120,29881102113,4,1⟩,⟨230,243,9160,9680,24323064352,1,1⟩],
 [⟨6,229,1023,9120,32178161800,4,1⟩,⟨230,243,9160,9680,26239815159,1,1⟩]]
theorem fZA:aSe fZh false 19 11 fZz=true :=Kq
def fZB:List (List aj0):=[
 [⟨7,229,1089,9120,34554440182,4,1⟩,⟨230,243,9160,9680,28227856194,1,1⟩],
 [⟨7,229,1155,9120,37012390710,4,1⟩,⟨230,243,9160,9680,30289234845,1,1⟩],
 [⟨7,229,1221,9120,39554242708,4,1⟩,⟨230,243,9160,9680,32425793738,1,1⟩],
 [⟨8,229,1287,9120,42182015972,4,1⟩,⟨230,243,9160,9680,34639186295,1,1⟩],
 [⟨8,229,1353,9120,44897535313,4,1⟩,⟨230,243,9160,9680,36930891888,1,1⟩],
 [⟨8,229,1419,9120,47702444828,4,1⟩,⟨230,243,9160,9680,39302230410,1,1⟩],
 [⟨9,229,1485,9120,50598221702,4,1⟩,⟨230,243,9160,9680,41754376111,1,1⟩],
 [⟨9,229,1551,9120,53586189442,4,1⟩,⟨230,243,9160,9680,44288370605,1,1⟩]]
theorem fZC:aSe fZh false 27 19 fZB=true :=Kq
def fZD:List (List aj0):=[
 [⟨9,229,1617,9120,56667530425,4,1⟩,⟨230,243,9160,9680,46905135012,1,1⟩],
 [⟨10,229,1683,9120,59843297716,4,1⟩,⟨230,243,9160,9680,49605481192,1,1⟩],
 [⟨10,229,1749,9120,63114426118,4,1⟩,⟨230,243,9160,9680,52390122093,1,1⟩],
 [⟨10,229,1815,9120,70885196053,4,1⟩,⟨230,243,9160,9680,55259681228,1,1⟩],
 [⟨11,229,1881,9120,74525284689,4,1⟩,⟨230,243,9160,9680,58214701319,1,1⟩],
 [⟨11,229,1947,9120,78265977059,4,1⟩,⟨230,243,9160,9680,61255652154,1,1⟩],
 [⟨11,229,2013,9120,82107919116,4,1⟩,⟨230,243,9160,9680,64382937700,1,1⟩],
 [⟨12,229,2079,9120,86051676556,4,1⟩,⟨230,243,9160,9680,67596902548,1,1⟩]]
theorem fZE:aSe fZh false 35 27 fZD=true :=Kq
def fZG:List (List aj0):=[
 [⟨12,229,2145,9120,90097741731,5,1⟩,⟨230,243,9160,9680,70897837707,1,1⟩],
 [⟨12,229,2211,9120,94246539995,5,1⟩,⟨230,243,9160,9680,74285985836,1,5⟩],
 [⟨13,229,2277,9120,98498435502,5,1⟩,⟨230,243,9160,9680,77761545948,1,5⟩],
 [⟨13,229,2343,9120,102853736512,5,1⟩,⟨230,243,9160,9680,81324677628,1,5⟩],
 [⟨13,229,2409,9120,107312700220,5,1⟩,⟨230,243,9160,9680,84975504831,1,5⟩],
 [⟨14,229,9120,9120,94889747011,1,1⟩,⟨230,243,9160,9680,88714119282,1,5⟩],
 [⟨14,229,9120,9120,98848064345,1,1⟩,⟨230,243,9160,9680,92540583527,1,5⟩],
 [⟨14,229,9120,9120,102894735788,1,1⟩,⟨230,243,9160,9680,96454933675,1,5⟩]]
theorem fZH:aSe fZh false 43 35 fZG=true :=Kq
def fZJ:List (List aj0):=[
 [⟨15,229,9120,9120,107029840363,1,1⟩,⟨230,243,9160,9680,100457181851,1,6⟩],
 [⟨15,229,9120,9120,111253429362,1,1⟩,⟨230,243,9160,9680,104547318395,5,6⟩],
 [⟨15,229,9120,9120,115565528664,1,1⟩,⟨230,243,9160,9680,108725313841,5,6⟩],
 [⟨16,229,9120,9120,119966140832,1,1⟩,⟨230,243,9160,9680,112991120687,5,6⟩],
 [⟨16,229,9120,9120,124455247026,1,1⟩,⟨230,243,9160,9680,117344674989,5,6⟩],
 [⟨16,229,9120,9120,129032808730,1,1⟩,⟨230,243,9160,9680,121785897788,5,6⟩],
 [⟨17,229,9120,9120,133698769329,1,1⟩,⟨230,243,9160,9680,126314696392,5,6⟩],
 [⟨17,229,9120,9120,138453055534,1,1⟩,⟨230,243,9160,9680,130930965535,5,6⟩]]
theorem fZK:aSe fZh false 51 43 fZJ=true :=Kq
def fZL:List (List aj0):=[
 [⟨17,229,9120,9120,147384694032,1,1⟩,⟨230,243,9160,9680,135634588416,5,6⟩],
 [⟨18,229,9120,9120,152430669918,1,1⟩,⟨230,243,9160,9680,140425437628,5,6⟩],
 [⟨18,229,9120,9120,157566456144,1,1⟩,⟨230,243,9160,9680,145303376008,6,6⟩],
 [⟨18,229,9120,9120,162791930922,1,1⟩,⟨230,243,9160,9680,150268257391,6,6⟩],
 [⟨19,229,9120,9120,168106960397,1,1⟩,⟨230,243,9160,9680,155319927298,6,6⟩],
 [⟨19,229,9120,9120,173511399502,1,1⟩,⟨230,243,9160,9680,160458223556,6,6⟩],
 [⟨19,229,9120,9120,179005092740,1,1⟩,⟨230,243,9160,9680,165682976853,6,6⟩],
 [⟨20,229,9120,9120,184587874894,1,1⟩,⟨230,243,9160,9680,170994011246,6,6⟩]]
theorem fZM:aSe fZh false 59 51 fZL=true :=Kq
def fZN:List (List aj0):=[
 [⟨20,229,9120,9120,190259571681,1,1⟩,⟨230,243,9160,9680,176391144620,6,6⟩],
 [⟨20,229,9120,9120,196020000342,1,1⟩,⟨230,243,9160,9680,181874189099,6,6⟩],
 [⟨21,229,9120,9120,201868970185,1,1⟩,⟨230,243,9160,9680,187442951424,6,6⟩],
 [⟨21,229,9120,9120,207806283080,1,1⟩,⟨230,243,9160,9680,193097233293,6,6⟩],
 [⟨21,229,9120,9120,213831733913,1,1⟩,⟨230,243,9160,9680,198836831668,6,7⟩],
 [⟨22,229,4059,9120,259316503779,7,1⟩,⟨230,243,9160,9680,204661539061,6,7⟩],
 [⟨22,229,9120,9120,226146196465,1,1⟩,⟨230,243,9160,9680,210571143781,6,7⟩],
 [⟨22,229,9120,9120,232434766588,1,1⟩,⟨230,243,9160,9680,216565430177,6,7⟩]]
theorem fZO:aSe fZh false 67 59 fZN=true :=Kq
def fZP:List (List aj0):=[
 [⟨23,229,9120,9120,238810592125,5,1⟩,⟨230,243,9160,9680,222644178838,6,7⟩],
 [⟨23,229,9120,9120,245273438595,5,1⟩,⟨230,243,9160,9680,228807166794,6,7⟩],
 [⟨23,229,9120,9120,251823066554,5,1⟩,⟨230,243,9160,9680,235054167688,6,7⟩],
 [⟨24,229,9120,9120,258459231834,5,1⟩,⟨230,243,9160,9680,241384951936,6,7⟩],
 [⟨24,229,9120,9120,265181685774,6,1⟩,⟨230,243,9160,9680,247799286872,7,7⟩],
 [⟨24,229,9120,9120,271990175422,6,1⟩,⟨230,243,9160,9680,254296936884,7,7⟩],
 [⟨25,229,9120,9120,278884443730,6,1⟩,⟨230,243,9160,9680,260877663534,7,7⟩],
 [⟨25,229,9120,9120,285864229722,6,1⟩,⟨230,243,9160,9680,267541225670,7,7⟩]]
theorem fZQ:aSe fZh false 75 67 fZP=true :=Kq
def fZR:List (List aj0):=[
 [⟨25,229,9120,9120,292929268661,6,1⟩,⟨230,243,9160,9680,274287379526,7,7⟩],
 [⟨26,229,9120,9120,300079292196,6,1⟩,⟨230,243,9160,9680,281115878818,7,8⟩],
 [⟨26,229,9120,9120,307314028494,6,1⟩,⟨230,243,9160,9680,288026474824,7,8⟩],
 [⟨26,229,9120,9120,314633202368,6,1⟩,⟨230,243,9160,9680,295018916468,7,8⟩],
 [⟨27,229,9120,9120,322036535391,6,1⟩,⟨230,243,9160,9680,302092950388,7,8⟩],
 [⟨27,229,9120,9120,329523746004,6,1⟩,⟨230,243,9160,9680,309248321001,7,8⟩],
 [⟨27,229,9120,9120,337094549612,7,1⟩,⟨230,243,9160,9680,316484770563,8,8⟩],
 [⟨28,229,9120,9120,344748658671,7,1⟩,⟨230,243,9160,9680,323802039225,8,8⟩]]
theorem fZS:aSe fZh false 83 75 fZR=true :=Kq
def fZT:List (List aj0):=[
 [⟨28,229,9120,9120,352485782779,7,6⟩,⟨230,243,9160,9680,331199865080,8,8⟩],
 [⟨28,229,9120,9120,360305628744,7,6⟩,⟨230,243,9160,9680,338677984214,8,9⟩],
 [⟨29,229,9120,9120,371382906412,6,1⟩,⟨230,243,9160,9680,346236130743,8,9⟩],
 [⟨29,229,9120,9120,379430180427,6,1⟩,⟨230,243,9160,9680,353874036852,8,9⟩],
 [⟨29,229,9120,9120,387559907183,6,1⟩,⟨230,243,9160,9680,361591432834,8,9⟩],
 [⟨30,229,9120,9120,395771781070,6,1⟩,⟨230,243,9160,9680,369388047117,9,9⟩],
 [⟨30,229,9120,9120,404065493952,6,1⟩,⟨230,243,9160,9680,377263606296,9,10⟩],
 [⟨30,229,9120,9120,412440735211,7,1⟩,⟨230,243,9160,9680,385217835160,9,10⟩]]
theorem fZU:aSe fZh false 91 83 fZT=true :=Kq
def fZV:List (List aj0):=[
 [⟨31,229,9120,9120,420897191797,7,1⟩,⟨230,243,9160,9680,393250456716,9,10⟩],
 [⟨31,229,9120,9120,429434548263,7,1⟩,⟨230,243,9160,9680,401361192209,10,10⟩],
 [⟨31,229,9120,9120,438052486803,7,1⟩,⟨230,243,9160,9680,409549761145,10,11⟩],
 [⟨32,229,9120,9120,446750687291,7,1⟩,⟨230,243,9160,9680,417815881308,10,11⟩],
 [⟨32,229,9120,9120,455528827303,7,1⟩,⟨230,243,9160,9680,426159268777,11,12⟩],
 [⟨32,229,9120,9120,464386582156,8,1⟩,⟨230,243,9160,9680,434579637941,11,12⟩],
 [⟨33,229,9120,9120,473323624926,8,1⟩,⟨230,243,9160,9680,443076701510,12,14⟩]]
theorem fZW:aSe fZh false 98 91 fZV=true :=Kq
def aSG:List (List aj0):=(fZF++(fZz++(fZB++(fZD++(fZG++(fZJ++(fZL++(fZN++(fZP++(fZR++(fZT++(fZV++[]))))))))))))
def fZr:List (List aj0):=[
 [⟨1,121,0,0,0,0,0⟩],
 [⟨2,121,0,0,0,0,0⟩],
 [⟨2,121,0,0,0,0,0⟩],
 [⟨2,121,0,0,0,0,0⟩],
 [⟨3,121,0,0,0,0,0⟩],
 [⟨3,121,0,0,0,0,0⟩],
 [⟨3,121,0,0,0,0,0⟩],
 [⟨4,121,0,0,0,0,0⟩]]
theorem fZu:aSe fZh true 11 3 fZr=true :=Kq
def fZl:List (List aj0):=[
 [⟨4,121,0,0,0,0,0⟩],
 [⟨4,121,0,0,0,0,0⟩],
 [⟨5,121,0,0,0,0,0⟩],
 [⟨5,121,0,0,0,0,0⟩],
 [⟨5,121,0,0,0,0,0⟩],
 [⟨6,121,0,0,0,0,0⟩],
 [⟨6,121,0,0,0,0,0⟩],
 [⟨6,121,0,0,0,0,0⟩]]
theorem fZm:aSe fZh true 19 11 fZl=true :=Kq
def fZn:List (List aj0):=[
 [⟨7,121,0,0,0,0,0⟩],
 [⟨7,121,0,0,0,0,0⟩],
 [⟨7,121,0,0,0,0,0⟩],
 [⟨8,121,0,0,0,0,0⟩],
 [⟨8,121,0,0,0,0,0⟩],
 [⟨8,121,0,0,0,0,0⟩],
 [⟨9,121,0,0,0,0,0⟩],
 [⟨9,121,0,0,0,0,0⟩]]
theorem fZo:aSe fZh true 27 19 fZn=true :=Kq
def fZp:List (List aj0):=[
 [⟨9,121,0,0,0,0,0⟩],
 [⟨10,121,0,0,0,0,0⟩],
 [⟨10,121,0,0,0,0,0⟩],
 [⟨10,121,0,0,0,0,0⟩],
 [⟨11,121,1881,4800,31656112508,4,1⟩],
 [⟨11,121,1947,4800,33075392921,4,1⟩],
 [⟨11,121,2013,4800,34525186545,4,1⟩],
 [⟨12,121,2079,4800,36005705798,4,1⟩]]
theorem fZq:aSe fZh true 35 27 fZp=true :=Kq
def fZs:List (List aj0):=[
 [⟨12,121,2145,4800,37517133265,4,1⟩],
 [⟨12,121,2211,4800,39059623405,4,1⟩],
 [⟨13,121,2277,4800,40633304180,4,1⟩],
 [⟨13,121,2343,4800,42238278587,4,1⟩],
 [⟨13,121,2409,4800,43874626118,4,1⟩],
 [⟨14,121,2475,4800,45542404134,4,1⟩],
 [⟨14,121,2541,4800,47241649153,4,1⟩],
 [⟨14,121,2607,4800,48972378066,4,1⟩]]
theorem fZt:aSe fZh true 43 35 fZs=true :=Kq
def fZv:List (List aj0):=[
 [⟨15,121,2673,4800,50734589279,4,1⟩],
 [⟨15,121,2739,4800,52528263773,4,1⟩],
 [⟨15,121,2805,4800,54353366106,4,1⟩],
 [⟨16,121,2871,4800,56209845342,4,1⟩],
 [⟨16,121,2937,4800,58097635917,4,1⟩],
 [⟨16,121,3003,4800,60016658451,4,1⟩]]
theorem fZw:aSe fZh true 49 43 fZv=true :=Kq
def far:List (List aj0):=(fZr++(fZl++(fZn++(fZp++(fZs++(fZv++[]))))))
theorem coverage:aSi fZh aSG far=true:=by
 rw[aSi,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(aSg fZI (aSg fZA (aSg fZC (aSg fZE (aSg fZH (aSg fZK (aSg fZM (aSg fZO (aSg fZQ (aSg fZS (aSg fZU (aSg (M:=[]) fZW Kq))))))))))))⟩,(aSg fZu (aSg fZm (aSg fZo (aSg fZq (aSg fZt (aSg (M:=[]) fZw Kq))))))⟩
theorem valid:fZh.aEg:=by
 have h:=coverage
 let W:=fZh
 simp only[aSi,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>aQa aSJ hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact aSh h.1.2 hu hu ht (b:=b)
    (by simp[aRU];omega) (by simp[aSp];omega)
 intro b u hu he hb ht
 exact aSh h.2 hu hu ht (b:=b)
  (by simp[aRU];omega) (by simp[aSp];omega)
end fZf
theorem fY0{b u:ℕ}(h:possible fXt b u):aPo b u (fXt.agx u) true:=
 of_decide_eq_true (aP7 (by decide+kernel:aEO fXt (fun e v=>decide (aPo e v (fXt.agx v) true))=true) h)
theorem fW2{b u:ℕ}(h:possible fW0 b u):aPo b u (fW0.agx u) true:=
 of_decide_eq_true (aP7 (by decide+kernel:aEO fW0 (fun e v=>decide (aPo e v (fW0.agx v) true))=true) h)
theorem fY1{b u:ℕ}(h:possible fXu b u):aPo b u (fXu.agx u) true:=
 of_decide_eq_true (aP7 (by decide+kernel:aEO fXu (fun e v=>decide (aPo e v (fXu.agx v) true))=true) h)
theorem fW3{b u:ℕ}(h:possible fW1 b u):aPo b u (fW1.agx u) true:=
 of_decide_eq_true (aP7 (by decide+kernel:aEO fW1 (fun e v=>decide (aPo e v (fW1.agx v) true))=true) h)
theorem fZj{b u:ℕ}(h:possible fZh b u):aPo b u (fZh.agx u) true:=
 of_decide_eq_true (aP7 (by decide+kernel:aEO fZh (fun e v=>decide (aPo e v (fZh.agx v) true))=true) h)
theorem fZk{b u:ℕ}(h:possible fZi b u):
  aPo b u (fZi.agx u) true ∨
  (u≤4∧b≤14) ∨
  (u=5∧2≤b∧b≤5∧aPo b 5 35487508103831250 true):=
 of_decide_eq_true (aP7 (by decide+kernel:
  aEO fZi (fun e v=>decide (aPo e v (fZi.agx v) true ∨
   (v≤4∧e≤14) ∨
   (v=5∧2≤e∧e≤5∧aPo e 5 35487508103831250 true)))=true) h)
end aaa.aaq
namespace aaa.aap
def fWZ(b u:ℕ):=u=12∧(b=27∨b=28)
end aaa.aap
end
end
end
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{f h M g l τ X₀ S₀ Y₀ ε κ:ℚ}
theorem gkq(hl:0<l)(hf:0<f)
  (hτ:0≤τ)(hy:0≤Y₀)
  (hs:S₀≤(f/720)*M)
  (hε:354069*Y₀*τ*M≤ε^2*f):
  2*(354069/l*(τ/l))*(Y₀*l^2/(2*720))*S₀≤((f/720)*ε)^2:=by
 calc
  _≤2*(354069/l*(τ/l))*(Y₀*l^2/(2*720))*((f/720)*M):=
   mul_le_mul_of_nonneg_left hs (by positivity)
  _=f/720^2*(354069*Y₀*τ*M):=by field_simp<;>ring
  _≤f/720^2*(ε^2*f):=mul_le_mul_of_nonneg_left hε (by positivity)
  _=_:=by ring
end aaa.aeP
end
section
/-! The multiplicity budget and the maximum error allowed for
the moving part, uniform over all residual layers. -/
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{l:ℕ}{f τ Y₀ ε κ:ℚ}
structure gjU(B:Box Coord) (H:MvPolynomial Coord E) (b u l:ℕ)
  (T:Finset J)(y:J→ Coord→E)(e:J→ℕ)(f κ:ℚ):Prop where
 model:Model B H b u
 aeX:Accessible (Ideal.span {H})
 sep:pderiv 3 H≠0
 scale:0<l
 agx:0<f
 aCF:B.aeS H T y e (f/(l:ℚ)^2) (354069/(l:ℚ))
 orders:∀x∈T,Exact (y x) H (e x)
 positive:∀x∈T,0<e x
 top:charge B l b u b u≤κ
structure gke(B:Box Coord) (b u l a w:ℕ) (N:ℕ) (f κ ε:ℚ):Prop where
 pos:0<ε
 aEe:∃τ:ℚ,0≤τ∧((a+3:ℕ):ℚ)≤(τ/l)*B.a∧((w+3:ℕ):ℚ)≤(τ/l)*B.b ∧
  354069*charge B l b u (a+3) (w+3)*τ*min ((720/f)*N+κ/2) (2*((720/f)*N)+κ/6)≤ε^2*f
namespace gjU
variable(h:gjU B H b u l T y e f κ)
include h
theorem singular:((∑x∈T,(e x-1)*e x:ℕ):ℚ)≤(f/720)*κ:=by
 have hf:=B.azZ.mp h.model.frame
 have hf':pderiv 3 H∈B.frame E b u:=B.azZ.mpr
  ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩
 have hh:=h.aCF.proper (v:=fun x=>e x-1) (afh h.sep) hf' (h.model.cost b u)
  (fun x hx=>Ideal.mem_sup_right (Box.aBk 3 (h.aCF.orders x hx)))
 rw[aDN h.scale] at hh
 exact hh.trans (mul_le_mul_of_nonneg_left h.top (div_nonneg h.agx.le (by norm_num)))
theorem total:((∑x∈T,e x:ℕ):ℚ)≤T.card+(f/720)*κ/2:=by
 linarith only[Box.aBZ e T,h.singular]
theorem aEc:((∑x∈T,e x:ℕ):ℚ)≤(f/720) *
  min ((720/f)*T.card+κ/2) (2*((720/f)*T.card)+κ/6):=by
 have hf:=h.agx
 have one:f/720*(720/f)=1:=by field_simp
 have hi (n:ℕ):6*n≤(n-1)*n+12:=by
  by_cases he:n≤3
  · interval_cases n<;>decide
  have hn:(n-1)*n+n=n*n:=by
   rw[←Nat.succ_mul,show Nat.succ (n-1)=n by omega]
  nlinarith
 have hn:=Finset.sum_le_sum (s:=T) (fun x _=>hi (e x))
 rw[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hn
 have hr:6*((∑x∈T,e x:ℕ):ℚ) ≤
   ((∑x∈T,(e x-1)*e x:ℕ):ℚ)+T.card*12:=by exact_mod_cast hn
 rw[mul_min_of_nonneg _ _ (show 0≤f/720 by positivity)]
 refine le_min ?_ ?_
 · rw[mul_add,←mul_assoc,one,one_mul]
   linarith only[h.total]
 rw[mul_add,mul_left_comm (f/720) 2,←mul_assoc (f/720) (720/f),one,one_mul]
 linarith only[hr,h.singular]
theorem error(hm:gke B b u l a w T.card f κ ε):
  ∃L:ℚ,0≤L∧((a+3:ℕ):ℚ)≤L*B.a∧((w+3:ℕ):ℚ)≤L*B.b ∧
   2*(354069/l*L)*(charge B l b u (a+3) (w+3)*(l:ℚ)^2/(2*720))*((∑x∈T,e x:ℕ):ℚ) ≤
   ((f/720)*ε)^2:=by
 obtain⟨τ,hτ,h₁,h₂,hε⟩:=hm.aEe
 exact⟨τ/l,div_nonneg hτ (Nat.cast_nonneg _),h₁,h₂,
  gkq (Nat.cast_pos.mpr h.scale) h.agx hτ
   (aC2 h.model.agE _ _ _ _ _) h.aEc hε⟩
end gjU
end aaa.aeP
end
end
section
/-! The normalized positive-part cube bounds the rank surviving
each power of the tested factor. A missing box contributes zero. -/
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{l a₀ w₀:ℕ}{f τ Y₀ ε κ:ℚ}{v:J→ℕ}
namespace gjU
variable(h:gjU B H b u l S y e f κ)
include h
theorem bound[Infinite E](hm:gke B b u l a w S.card f κ ε)
  (ha:a₀≤a)(hw:w₀≤w)(hV:V≤flat.frame E a₀ w₀)
  (hv:∀F∈V,∀x∈S,F∈afE (y x) (v x)):
  6*720*(aD7 B l b u)^2*Box.aBu (Ideal.span {H}) V ≤
   aqf (charge B l b u (a₀+3) (w₀+3)+ε -
    (720/f)*((∑x∈S,v x*e x:ℕ):ℚ)):=by
 obtain⟨L,hL,h₁,h₂,h₃⟩:=h.error hm
 have ha':=Nat.add_le_add_right ha 3
 have hw':=Nat.add_le_add_right hw 3
 rw[←aCa h.model.agE.toStandard] at hV
 have he:=h.aCF.bound h.aeX hV (h.model.cost _ _) (h.model.cost _ _)
  (aC1 h.scale (charge_mono h.model.agE _ _ _ ha' hw'))
  hL ((Nat.cast_le.mpr ha').trans h₁) ((Nat.cast_le.mpr hw').trans h₂)
  (mul_pos (div_pos h.agx (by norm_num)) hm.pos) h₃
  (v:=v) (fun F hF x hx=>Ideal.mem_sup_right (hv F hF x hx))
 rw[h.model.leading,aDN h.scale] at he
 exact aC7 (Nat.cast_pos.mpr h.scale) h.agx he
theorem aDO[Infinite E](hm:gke B b u l a w S.card f κ ε)
  (hp:aB4 D T y a w r t z)(hV:aCN T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(aD7 B l b u)^2*aDG H D V j z i ≤
   aqf (charge B l b u (a+3) (w+3)+ε+z*charge B l b u r t -
    i*charge B l b u b u-j*charge B l b u r t -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.agE.first,aCu] at h₁
  rw[h.model.agE.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=aDf hV.cap hp hH j i
 by_cases h₀:residual D H V j z i= ⊥
 · rw[aDG,h₀,Box.aBu,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact aDa _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun F hF x hx=>hV.aDP hS hd h.orders hF _ hx)
 refine h₁.trans (aC9 (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 linarith only[aC0 h.model.agE l ha hw]
end gjU
end aaa.aeP
end
end
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
section
variable{g h d k c p Z₀:ℚ}{l:ℕ}{f κ ε:ℚ}
theorem gjU.budget(h:gjU B H b u l S y e f κ):
  density f S.card*(∑x∈S,((e x:ℚ)-1)*e x)≤S.card*κ:=by
 have he:(∑x∈S,((e x:ℚ)-1)*e x)=((∑x∈S,(e x-1)*e x:ℕ):ℚ):=by
  rw[Nat.cast_sum]
  refine sum_congr rfl fun x hx=> ?_
  rw[Nat.cast_mul,Nat.cast_sub (h.positive x hx),Nat.cast_one]
 rw[he,density]
 have hf:=h.agx
 refine(mul_le_mul_of_nonneg_left h.singular (by positivity:0≤(720/f)*(S.card:ℚ))).trans ?_
 exact le_of_eq (by field_simp)
end
section
variable{P:ℕ→MvPolynomial Coord E→ Prop}{N l:ℕ}{f κ ε σ:ℚ}
namespace aCO
variable(h:aCO T y a w N P σ)
include h
theorem gkr[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)
  (hd:gjU B H b u l S y e f κ)
  (hp:aB4 D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:gke B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<aD7 B l b u)(hj:j<N):
  finrank E (h.aDZ j) ≤
   aDR a w b u r t z (j+1) +
   ∑i∈range (min (j+1) (aDe a r z L)),
    aDy (aD7 B l b u) (charge B l b u b u) (charge B l b u r t)
     (center B l b u a w r t z ε) (density f S.card) S e i (j+1):=by
 have hH:TypeCap H b u:=by
  have h₁:=hd.model.degree
  have h₂:=hd.model.index
  rw[hd.model.agE.first,aCu] at h₁
  rw[hd.model.agE.second] at h₂
  exact⟨hd.model.prime,h₁,h₂⟩
 refine(Nat.cast_le.mpr ((h.proper j hj).aDK hp hH hl hb)).trans ?_
 rw[Nat.cast_add,Nat.cast_sum]
 refine add_le_add le_rfl (sum_le_sum fun i _=> ?_)
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS₀)
 have hdens:density f S.card*aDz S e i (j+1) =
   (720/f)*((∑x∈S,((j+1)-i*e x)*e x:ℕ):ℚ):=by
  unfold density aDz aDd
  rw[←Nat.cast_sum]
  field_simp
 unfold aDy aDU center
 rw[hdens,le_div_iff₀ (by positivity),mul_comm]
 exact hd.aDO hm hp (h.proper j hj) hS hD i
theorem gko[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)(hn:N≤144500)
  (hd:gjU B H b u l S y e f κ)
  (hp:aB4 D T y a w r t z)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:gke B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<aD7 B l b u):
  σ≤aDE a w b u r t z N +
   aDx (aD7 B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t z ε) (density f S.card) (aDe a r z L) S e:=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.gkr hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
 rw[sum_add_distrib,←Nat.cast_sum,←Nat.cast_sum] at h₀
 have h₁:=aEd
  (aDy (aD7 B l b u) (charge B l b u b u) (charge B l b u r t)
   (center B l b u a w r t z ε) (density f S.card) S e)
  (fun i j=>aDY ..) N (aDe a r z L) hn
 unfold aDx aDE
 exact h.lower.trans (h₀.trans (add_le_add le_rfl h₁))
end aCO
end
section
variable{s:ℚ}{l:ℕ}
def gkn(_:ℕ):=126
def gkl(_ _:ℕ):=291
def gkg(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=gkn u
 ((6*b-11*u)*20*v+18*u*s)*v^2
def gki(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=gkn u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)
structure gkc(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:af0 B l (gkl b u) (gkn u)
 scale:l≤49584
 auB:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*gkn u
 low:3≤u
 high:b≤303
namespace gkc
variable(h:gkc B b u l s)
include h
theorem volume_eq:aD7 B l b u=gkg b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold aD7 aae.volume gkg
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
theorem aDD(a w:ℕ):charge B l b u a w=gki b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed gki
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
end gkc
theorem gkk{j:ℕ}(hu:3≤u)(hb:b≤303)
  (hv:33*(gkn u:ℚ)≤ s)(hs:5820≤ s)
  (hl:1≤l)(hl':l≤303)(he:l*s=j):
  ∃B:Box Coord,∃l,gkc B b u l s:=by
 have h₁:33*(l*gkn u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*gkn u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:5820*l≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 5820*(l:ℚ)≤(j:ℚ) by linarith only[hh,he])
 have hv':0<gkn u:=by unfold gkn;omega
 have hp:0<l*gkn u:=by positivity
 have hm:120*l*gkn u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*gkn u)=120*l*gkn u:=by ring
 have hd:6*(20*l*gkn u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*gkl b u≤6*j:=by
  unfold gkl
  omega
 have h₀:=standard (show 0<20*l*gkn u by positivity) hd
 refine⟨aox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold gkl;omega,hv',hq,hn.ge⟩,
  by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]
variable{v:ℕ}{p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)
include hs hb he
theorem gkh(u:ℕ):
  gkg b u s=p₀*gkg l u s₁+q₀*gkg v u s₂:=by
 unfold gkg
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(gkn u:ℚ)^3*hs.symm
theorem gkj(u a w:ℕ):
  gki b u s a w=p₀*gki l u s₁ a w+q₀*gki v u s₂ a w:=by
 unfold gki
 rw[hb,he]
 linear_combination 20*(gkn u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm
theorem gkm(u:ℕ):
  gki b u s b u=p₀*gki l u s₁ l u+q₀*gki v u s₂ v u:=by
 unfold gki
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(gkn u:ℚ)^2*hs.symm
theorem gkf(u a w r t z:ℕ)(ε:ℚ):
  gki b u s (a+3) (w+3)+ε+z*gki b u s r t =
   p₀*(gki l u s₁ (a+3) (w+3)+ε+z*gki l u s₁ r t)+
   q₀*(gki v u s₂ (a+3) (w+3)+ε+z*gki v u s₂ r t):=by
 rw[gkj hs hb he,gkj hs hb he]
 linear_combination ε*hs.symm
end
section
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
structure gkb(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(gkn u:ℚ)≤ s
 second:5820≤ s
 pos:0<gkg b u s
 cap:gki b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*gkn u
 aEZ:354069*gki b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (gkg b u s) (gki b u s b u) (gki b u s r t)
  (gki b u s (a+3) (w+3)+ε+z*gki b u s r t) (density f n)
  (aDe a r z L₀) m (aDE a w b u r t z a) κ σ
 size:a≤144500
namespace gkb
theorem aax(h₁:gkb a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:gkb a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  gkb a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=gkh hs hb he u
 have hk:=gkm hs hb he u
 have hm:=gkj hs hb he u (a+3) (w+3)
 have h₀:=aEr h₁.pos h₂.pos hp hq hs hh
 refine⟨aEq h₁.first h₂.first hp hq (aEp hs _) he,
  aEq h₁.second h₂.second hp hq (aEp hs _) he,h₀,
  aEq h₁.cap h₂.cap hp hq hk (aEp hs _),
  aEq h₁.horizontal h₂.horizontal hp hq (aEp hs _) ?_,h₁.vertical,
  aEq h₁.aEZ h₂.aEZ hp hq ?_ (aEp hs _),
  Valid.aax h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (gkj hs hb he ..) (gkf hs hb he ..) (aE0 hp hq hs hb ..),h₁.size⟩
 · rw[he];ring
 rw[hm];ring
variable(h:gkb a w b u r t z n m L₀ s f κ ε τ σ)
include h
theorem aEJ{j:ℕ}(hu:3≤u)(hb:b≤303)
  (hl:1≤l)(hl':l≤303)(he:l*s=j):
  ∃B:Box Coord,∃l,gkc B b u l s:=by
 exact gkk hu hb h.first h.second hl hl' he
theorem fit(hg:gkc B b u l s)(ht:0≤τ)(hε:0<ε):
  gke B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.aDD]
 exact h.aEZ
end gkb
end
section
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
theorem gkp{s₁ s₂:ℕ}(hl:l≤b)(hv:b≤v)(hc:v≤303):
  ∃(p q:ℚ) (i j:ℕ),0≤p∧0≤q∧p+q=1∧(b:ℚ)=p*l+q*v ∧
   1≤ i∧i≤303∧i*(p*s₁+q*s₂)=(j:ℚ):=by
 rcases lt_or_eq_of_le (hl.trans hv) with ht|ht
 · have h₀:(0:ℚ)<(v:ℚ)-l:=sub_pos.mpr (by exact_mod_cast ht)
   have h₁:(l:ℚ)≤b:=by exact_mod_cast hl
   have h₂:(b:ℚ)≤v:=by exact_mod_cast hv
   refine⟨((v:ℚ)-b)/(v-l),((b:ℚ)-l)/(v-l),v-l,(v-b)*s₁+(b-l)*s₂,
    div_nonneg (sub_nonneg.mpr h₂) h₀.le,div_nonneg (sub_nonneg.mpr h₁) h₀.le,
    ?_,?_,by omega,by omega,?_⟩
   · field_simp
     ring
   · field_simp
     ring
   rw[Nat.cast_sub ht.le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hv,
    Nat.cast_sub hl]
   field_simp
 have he:b=l:=by omega
 exact⟨1,0,1,s₁,by decide,by decide,by norm_num,by simp[he],
  by decide,by decide,by simp⟩
def gkd(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧gkc B b u l s∧gkb a w b u r t z n m L₀ s f κ ε τ σ
theorem gkd.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:gkb a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:gkb a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤303)(hl:l≤b)(hv:b≤v):
  gkd a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=gkp (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=gkb.aax h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.aEJ hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩
end
section
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
theorem gkb.aEz{L₀:ℕ}(h:gkb a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:aCO T y a w a P σ)(hp:aB4 D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:gkc B b u l s)
  (ht:gjU B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<aD7 B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.gko hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,aCu] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.aDD] at h₁
 exact h₂.not_ge h₁
theorem gkd.aEz(h:gkd a w b u r t z n f σ)
  (hh:aCO T y a w a P σ)(hp:aB4 D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},gkc B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈afE (y x) (e x))→0 < ∑x∈S,e x →
    B.aeS H S y e (f/(l:ℚ)^2) (354069/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.aAQ (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).afN.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:gjU B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).adO) hsum,fun x _=>he x,hv,
   (hg.aDD _ _).le.trans ha'.cap⟩
 exact ha'.aEz hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD
end
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open Finset
variable{J:Type}{S:Finset J}{w:J→ℕ}
section
variable{y h k c z d U W a κ R:ℚ}{i j N m:ℕ}
/-- Sum with two certified slopes, meeting exactly at column M. -/
theorem hfk(F:ℕ→ℚ)(hf:∀j,0≤F j)(y:ℚ)(hd:0<d)
  (ha:0≤a)(M N:ℕ)
  (hl:∀j,F j≤aqf (y-(j+1:ℕ)*d))
  (hr:∀j,F (M+j)≤aqf (y-M*d-(j+1:ℕ)*((1+a)*d))):
  ∑j∈range N,F j≤tail y d-a/(1+a)*tail (y-M*d) d:=by
 have hq:0<(1+a)*d:=by positivity
 have head (j:ℕ):
   F j≤tail (y-j*d) d-tail (y-(j+1:ℕ)*d) d:=by
  have hs:=aDQ (y-(j+1:ℕ)*d) hd
  rw[show y-(j+1:ℕ)*d+d=y-j*d by push_cast;ring] at hs
  exact(hl j).trans hs
 have ht:=sum_le_sum (s:=range M) (fun j _=>head j)
 rw[sum_range_sub' (fun j:ℕ=>tail (y-j*d) d),Nat.cast_zero,zero_mul,sub_zero] at ht
 have last (j:ℕ):
   F (M+j)≤tail (y-M*d-j*((1+a)*d)) ((1+a)*d) -
    tail (y-M*d-(j+1:ℕ)*((1+a)*d)) ((1+a)*d):=by
  have hs:=aDQ (y-M*d-(j+1:ℕ)*((1+a)*d)) hq
  rw[show y-M*d-(j+1:ℕ)*((1+a)*d)+(1+a)*d=y-M*d-j*((1+a)*d) by push_cast;ring] at hs
  exact(hr j).trans hs
 have hlast:=telescope (F:=fun j=>F (M+j))
  (P:=fun j=>tail (y-M*d-j*((1+a)*d)) ((1+a)*d)) (fun _=>aEb _ hq) last N
 rw[Nat.cast_zero,zero_mul,sub_zero] at hlast
 have hm:range N⊆range (M+N):=range_mono (by omega)
 refine(sum_le_sum_of_subset_of_nonneg hm (fun j _ _=>hf j)).trans ?_
 rw[sum_range_add]
 refine(add_le_add ht hlast).trans_eq ?_
 unfold tail
 field_simp
<;>ring
def hfo(S:Finset J)(w:J→ℕ):=(∑x∈S,((w x:ℚ)-1))/(S.card:ℚ)
theorem hfF(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ):
  0≤hfo S w∧6*d*hfo S w≤6*d+κ:=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 unfold hfo
 constructor
 · apply div_nonneg _ hn.le
   exact sum_nonneg (fun x hx=>sub_nonneg.mpr (by exact_mod_cast (hw x hx).1))
 have he (e:ℕ):6*((e:ℚ)-1)≤6+((e:ℚ)-1)*e:=by
  by_cases hl:e≤3
  · interval_cases e<;>norm_num
  have hu:(4:ℚ)≤e:=by exact_mod_cast (show 4≤e by omega)
  nlinarith
 have hi:=sum_le_sum (s:=S) fun x _=>he (w x)
 rw[←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hi
 rw[←mul_div_assoc,div_le_iff₀ hn]
 linarith only[mul_le_mul_of_nonneg_left hi hd.le,hb]
theorem bbG(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (i j:ℕ):
  (j:ℚ)-i*hfo S w≤aDz S w i (i+j):=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 have hp (x:J) (hx:x∈S):(j:ℚ)-i*((w x:ℚ)-1)≤aDd (i+j) i (w x):=by
  have hz:i+j≤(i+j-i*w x)*w x+i*w x:=by
   have hi:=Nat.mul_le_mul_left (i+j-i*w x) (hw x hx).1
   rw[Nat.mul_one] at hi
   omega
  have hz':(i:ℚ)+j≤aDd (i+j) i (w x)+i*w x:=by unfold aDd;exact_mod_cast hz
  linarith only[hz']
 have he:=sum_le_sum (s:=S) hp
 rw[sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at he
 unfold aDz hfo
 field_simp
 linarith only[he]
theorem hfL(hs:S.Nonempty)(hd:0<d)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)(i j:ℕ):
  (1+hfo S w)*d*j-i*κ≤d*aDz S w i (i+j):=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 have hp (x:J):(j:ℚ)+j*((w x:ℚ)-1)-i*(((w x:ℚ)-1)*w x)≤aDd (i+j) i (w x):=by
  have hz:=Nat.mul_le_mul_right (w x) (show i+j≤(i+j-i*w x)+i*w x by omega)
  have hz':((i:ℚ)+j)*w x≤aDd (i+j) i (w x)+i*w x*w x:=by
   unfold aDd
   rw[Nat.add_mul (i+j-i*w x)] at hz
   exact_mod_cast hz
  linarith only[hz']
 have he:=sum_le_sum (s:=S) fun x _=>hp x
 rw[sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at he
 unfold aDz hfo
 field_simp
 linarith only[mul_le_mul_of_nonneg_left he hd.le,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg i)]
end
section
variable{h k c z d U W a κ A σ:ℚ}{N m M:ℕ}
theorem hfH(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hc:0≤c)(ha:0≤a)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hu:U+d*hfo S w≤k+c)(ha':a≤hfo S w)
  (ht:a=0∨U+κ≤k+c+M*a*d)(hv:U+M*(d+c)≤W)(z:ℚ)(i:ℕ)(R:ℕ):
  ∑j∈range R,aqf (z-i*k-(i+j+1:ℕ)*c-d*aDz S w i (i+j+1)) ≤
   tail (z-i*U) (d+c)-a*d/(d+c+a*d)*tail (z-i*W) (d+c):=by
 have hq:0<d+c:=by positivity
 have hx:0≤a*d/(d+c):=by positivity
 have h₀ (j:ℕ):
   z-i*k-(i+j+1:ℕ)*c-d*aDz S w i (i+j+1)≤z-i*U-(j+1:ℕ)*(d+c):=by
  rw[Nat.add_assoc]
  have hh:=mul_le_mul_of_nonneg_left (bbG hs hw i (j+1)) hd.le
  push_cast at hh ⊢
  linarith only[mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg i),hh]
 have h₁ (j:ℕ):
   aqf (z-i*k-(i+(M*i+j)+1:ℕ)*c-d*aDz S w i (i+(M*i+j)+1)) ≤
    aqf (z-i*U-(M*i:ℕ)*(d+c)-(j+1:ℕ)*((1+a*d/(d+c))*(d+c))):=by
  apply aC9
  rw[show(1+a*d/(d+c))*(d+c)=d+c+a*d by field_simp]
  rcases ht with hz|ht
  · subst a
    refine(h₀ (M*i+j)).trans ?_
    push_cast;linarith only
  have h':=hfL hs hd hb i (M*i+j+1)
  rw[Nat.add_assoc i]
  have h₂:=mul_le_mul_of_nonneg_right ha' (show(0:ℚ)≤d*(M*i+j+1:ℕ) by positivity)
  have h₃:=mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg i:(0:ℚ)≤ i)
  push_cast at h' h₂ ⊢
  linarith only[h',h₂,h₃]
 refine(hfk _ (fun _=>aDa _) (z-i*U) hq hx (M*i) R
  (fun j=>aC9 (h₀ j)) h₁).trans ?_
 have e:a*d/(d+c)/(1+a*d/(d+c))=a*d/(d+c+a*d):=by
  have pos:0<1+a*d/(d+c):=by positivity
  field_simp
 <;>ring
 rw[e]
 refine sub_le_sub_left (mul_le_mul_of_nonneg_left (ah2 ?_ hq) (by positivity)) _
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i:(0:ℚ)≤ i)]
theorem hfG(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hc:0≤c)(ha:0≤a)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hu:U+d*hfo S w≤k+c)(ha':a≤hfo S w)
  (ht:a=0∨U+κ≤k+c+M*a*d)(hv:U+M*(d+c)≤W)(z:ℚ)(N:ℕ)(h:ℚ):
  aDx h k c z d N S w≤(aaL h z U N-a*d/(d+c+a*d)*aaL h z W N)/(d+c):=by
 have hh:=sum_le_sum (s:=range N)
  (fun i _=>hfH hs hw hd hc ha hb hu ha' ht hv z i 144500)
 unfold aDx aDy aDU
 simp only[←sum_div]
 refine(div_le_div_of_nonneg_right hh (by positivity:(0:ℚ)≤6*720*h^2)).trans_eq ?_
 unfold tail aum
 rw[sum_sub_distrib,←mul_sum,←sum_div,←sum_div,aaL,aaL,powers,powers]
 generalize d+c=q
 ring
end
end aaa.aeP
end
noncomputable section
namespace aaa.aaq
open aeP Finset
structure gw9 where
 hi:ℕ
 cut:ℕ
 before:ℕ
 far:ℕ
variable{h k c z d f κ n m A L p:ℕ}{B:gw9}{σ:ℚ}
def gw9.test(B:gw9)(L A h k c z d f κ n p:ℕ):=
 0<B.before∧0<B.far ∧
 B.before*f*1000+d*B.hi≤(k+c)*f*1000 ∧
 (p=0∨(B.before+κ)*f*1000≤(k+c)*f*1000+B.cut*p*d) ∧
 B.before*f+B.cut*(d+c*f)≤B.far*f ∧
 A*aRW h*(d+c*f)*(1000*(d+c*f)+p*d)+(1000*(d+c*f)+p*d)*aR3 z B.before n 4*f <
  L*aRW h*(d+c*f)*(1000*(d+c*f)+p*d)+p*d*aR3 z B.far n 4*f
instance hfM:Decidable (B.test L A h k c z d f κ n p):=by
 unfold gw9.test
 infer_instance
theorem gw9.sound(ht:B.test L A h k c z d f κ n p)
  (hh:0<h)(hd:0<d)(hf:0<f)
  {J:Type}{S:Finset J}{w:J→ℕ}
  (hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hb:((d:ℚ)/f)*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hl:(p:ℚ)/1000≤hfo S w)(hr:hfo S w≤(B.hi:ℚ)/1000):
  (A:ℚ)+aDx h k c z ((d:ℚ)/f) n S w<L:=by
 obtain⟨hu,hv,h₁,h₂,h₃,h₄⟩:=ht
 have hf':(0:ℚ)<f:=by positivity
 have hd':(0:ℚ)<d:=by positivity
 have hr':0<(d:ℚ)/f:=by positivity
 have h₁':(B.before:ℚ)+d/(f:ℚ)*hfo S w≤k+c:=by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hr'.le)) ?_
  have hi:(B.before:ℚ)*f*1000+d*B.hi≤((k:ℚ)+c)*f*1000:=by exact_mod_cast h₁
  field_simp
  linarith only[hi]
 have h₂':(p:ℚ)/1000=0∨(B.before:ℚ)+κ≤(k:ℚ)+c+B.cut*((p:ℚ)/1000)*((d:ℚ)/f):=by
  rcases h₂ with eq|ineq
  · left;simp[eq]
  right
  have hi:((B.before:ℚ)+κ)*f*1000≤((k:ℚ)+c)*f*1000+B.cut*(p:ℚ)*d:=by exact_mod_cast ineq
  field_simp
  linarith only[hi]
 have h₃':(B.before:ℚ)+B.cut*((d:ℚ)/f+c)≤B.far:=by
  have hi:(B.before:ℚ)*f+B.cut*((d:ℚ)+c*f)≤B.far*(f:ℚ):=by exact_mod_cast h₃
  field_simp
  linarith only[hi]
 have he:=hfG hs hw hr' (Nat.cast_nonneg c) (by positivity:0≤(p:ℚ)/1000)
  hb h₁' hl h₂' h₃' z n h
 refine lt_of_le_of_lt (add_le_add le_rfl he) ?_
 rw[aRP hu,aRP hv]
 have h₄':(A:ℚ)*aRW h*(d+c*f)*(1000*(d+c*f)+p*d)+(1000*((d:ℚ)+c*f)+p*d)*aR3 z B.before n 4*f <
   (L:ℚ)*aRW h*(d+c*f)*(1000*(d+c*f)+p*d)+(p:ℚ)*d*aR3 z B.far n 4*f:=by exact_mod_cast h₄
 have hn:(0:ℚ)<aRW h:=by unfold aRW;positivity
 have hdq:((d:ℚ)/f+c)=(d+c*f)/f:=by field_simp
 rw[hdq]
 have hq:0<(d:ℚ)+c*f:=by positivity
 have ha:0<1000*((d:ℚ)+c*f)+p*d:=by positivity
 have heq:(p:ℚ)/1000*((d:ℚ)/f)/(((d:ℚ)+c*f)/f+(p:ℚ)/1000*(d/f)) =
   p*d/(1000*((d:ℚ)+c*f)+p*d):=by
  field_simp
 <;>ring
 rw[heq]
 field_simp
 linarith only[h₄']
def gWI(L A h k c z d f κ n:ℕ):ℕ→ List gw9→Bool
 | p,[]=>decide (6000*d+1000*κ*f≤6*d*p)
 | p,B::bs=>decide (B.test L A h k c z d f κ n p) && gWI L A h k c z d f κ n B.hi bs
theorem gWI.sound{bs:List gw9}(ht:gWI L A h k c z d f κ n p bs)
  (hh:0<h)(hd:0<d)(hf:0<f)
  {J:Type}{S:Finset J}{w:J→ℕ}
  (hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hb:((d:ℚ)/f)*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hl:(p:ℚ)/1000≤hfo S w)(hp:p=0∨(p:ℚ)/1000<hfo S w):
  (A:ℚ)+aDx h k c z ((d:ℚ)/f) n S w<L:=by
 induction bs generalizing p with
 | nil=>
  simp only[gWI,decide_eq_true_eq] at ht
  have hi:(6000:ℚ)*d+1000*κ*f≤6*(d:ℚ)*p:=by exact_mod_cast ht
  have hr:=(hfF hs hw (by positivity) hb).2
  have hf':(0:ℚ)<f:=by positivity
  field_simp at hr
  rcases hp with hp|hp
  · subst p
    rw[Nat.cast_zero,mul_zero] at hi
    exact False.elim ((not_le.mpr (by positivity)) hi)
  have hw':=mul_lt_mul_of_pos_left hp (show(0:ℚ)<d by positivity)
  linarith only[hr,hi,hw']
 | cons B bs ih=>
  simp only[gWI,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases le_or_gt (hfo S w) ((B.hi:ℚ)/1000) with he|he
  · exact gw9.sound ht.1 hh hd hf hs hw hb hl he
  exact ih ht.2 he.le (Or.inr he)
theorem gWI.valid{bs:List gw9}
  (ht:gWI L A h k c z d f κ n 0 bs)
  (hh:0<h)(hd:0<d)(hf:0<f)(hσ:(L:ℚ)<σ)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ σ:=by
 intro J S w hs hw hb
 have hl:=(hfF hs hw (by positivity) hb).1
 exact lt_trans (gWI.sound ht hh hd hf hs hw hb (by simpa using hl) (Or.inl rfl)) hσ
end aaa.aaq
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{s:ℚ}{l:ℕ}
variable{ν L₀:ℕ}{κ ε τ f σ:ℚ}
def gTX(ν b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=ν
 ((6*b-11*u)*20*v+18*u*s)*v^2
def gjT(ν b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=ν
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)
structure gjP(ν:ℕ) (B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 pos:0<l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*ν
namespace gjP
variable(h:gjP ν B b u l s)
include h
theorem volume_eq:aD7 B l b u=gTX ν b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold aD7 aae.volume gTX
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
theorem aDD(a w:ℕ):charge B l b u a w=gjT ν b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed gjT
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
end gjP
structure gWf(ν a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(ν:ℚ)≤ s
 second:0<ν
 pos:0<gTX ν b u s
 cap:gjT ν b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*ν
 aEZ:354069*gjT ν b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (gTX ν b u s) (gjT ν b u s b u) (gjT ν b u s r t)
  (gjT ν b u s (a+3) (w+3)+ε+z*gjT ν b u s r t) (density f n)
  (aDe a r z L₀) m (aDE a w b u r t z a) κ σ
 size:a≤144500
namespace gWf
variable(h:gWf ν a w b u r t z n m L₀ s f κ ε τ σ)
include h
theorem fit(hg:gjP ν B b u l s)(ht:0≤τ)(hε:0<ε):
  gke B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.aDD]
 exact h.aEZ
end gWf
variable{P:ℕ→MvPolynomial Coord E→ Prop} [Infinite E]
theorem gWf.aEz{L₀:ℕ}(h:gWf ν a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:aCO T y a w a P σ)(hp:aB4 D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:gjP ν B b u l s)
  (ht:gjU B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<aD7 B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.gko hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,aCu] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.aDD] at h₁
 exact h₂.not_ge h₁
end aaa.aeP
end
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset adI.Entry
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{x:ℚ}
variable{bs:List gw9}
def gjN(v b u s:ℕ):=
 (120*b*v+18*u*s-220*u*v)*v^2
def gjO(v b u s a w:ℕ):=
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)
theorem gjR(hs:33*v≤ s)(b:ℕ):(gjN v b u s:ℚ)=gTX v b u s:=by
 have he:220*u*v≤120*b*v+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*v),Nat.zero_le (b*v)]
 unfold gjN gTX
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
theorem gjS(hs:33*v≤ s)(b a w:ℕ):
  (gjO v b u s a w:ℚ)=gjT v b u s a w:=by
 have he:220*u*w*v≤20*v*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*v*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*v)]
 unfold gjO gjT
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def gjo(a w b u z:ℕ):=min z (min (a/b) (w/u))
def dLX(a w b u r t z:ℕ):=aRY a w b u r t (gjo a w b u z)
theorem gj4(hb:0<b)(hu:0<u)(a w r t z:ℕ):
  dLX a w b u r t z=aDE a w b u r t z a:=by
 have ha:gjo a w b u z*b≤a:=
  (Nat.le_div_iff_mul_le hb).mp (le_trans (min_le_right _ _) (min_le_left _ _))
 have hw:gjo a w b u z*u≤w:=
  (Nat.le_div_iff_mul_le hu).mp (le_trans (min_le_right _ _) (min_le_right _ _))
 rw[dLX,aRZ hb hu ha hw,aDE,aDE]
 apply sum_congr rfl
 intro i _
 by_cases hc:(i+1)*b≤a∧(i+1)*u≤w
 · have h₁:=(Nat.le_div_iff_mul_le hb).mpr hc.1
   have h₂:=(Nat.le_div_iff_mul_le hu).mpr hc.2
   have he:i+1-gjo a w b u z=i+1-z:=by unfold gjo;omega
   rw[aDR,aDR,he]
 have hzero (j:ℕ):aDR a w b u r t j (i+1)=0:=by
  unfold aDR aDc
  rw[if_neg (by omega)]
 rw[hzero,hzero]
def gjs:=652593292134934952252
theorem gWD:(gjs:ℚ)<adI.Entry.aES:=by norm_num[gjs,adI.Entry.aES]
def gWF(A a κ d f:ℕ):=(gjs-A-a-2)*d/(κ*f)
theorem gWG(hd:0<d)(hf:0<f)(ha:A+a+2≤gjs)
  (hx:Step a x)(κ:ℕ):
  (A:ℚ)+x+κ*gWF A a κ d f/((d:ℚ)/f)<adI.Entry.aES:=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:gWF A a κ d f*(κ*f)≤(gjs-A-a-2)*d:=Nat.div_mul_le_self ..
 have he:(gWF A a κ d f:ℚ)*(κ*f)≤((gjs-A-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(κ:ℚ)*gWF A a κ d f/((d:ℚ)/f)≤((gjs-A-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(A:ℚ)+a+2+((gjs-A-a-2:ℕ):ℚ)=(gjs:ℚ):=by
  exact_mod_cast (show A+a+2+(gjs-A-a-2)=gjs by omega)
 linarith only[ha',hx.2,ht',gWD]
def gWE(A h k c z d f κ n:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=aRy h z g f q n
 A+b+2≤gjs∧aR9 b (aR7 h z g n) (gWF A b κ d f) q d
instance:Decidable (gWE A h k c z d f κ n):=by
 unfold gWE;dsimp only;infer_instance
theorem gWE.sound(hg:gWE A h k c z d f κ n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ adI.Entry.aES:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=aRz hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (aR8 hh (show 0<k+c by omega) z n)
  (aDJ (by positivity) z h n) hb
 rw[aRu hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 exact(aCW (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m).valid hr (gWG hd hf ha hb κ)
def gWH(A h k c z d f κ n l:ℕ)(bs:List gw9):=
 0<h∧0<k∧0<d∧0<f ∧
  (if bs.isEmpty then gWE A h k c z d f κ n
   else gWI gjs A h k c z d f κ n 0 bs=true)
instance:Decidable (gWH A h k c z d f κ n l bs):=by unfold gWH;infer_instance
theorem gWH.sound(hv:gWH A h k c z d f κ n l bs):
  Valid h k c z ((d:ℚ)/f) n l A κ adI.Entry.aES:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=hv
  split at h₅
  · exact gWE.sound h₅ h₁ h₂ h₃ h₄ l
  exact gWI.valid h₅ h₁ h₃ h₄ gWD l
theorem gWC{y:ℕ}(hf:0<f)(hq:0<q)
  (hh:354069*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f)):
  354069*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
 · rw[min_eq_left ha] at hh
   have he:354069*(y:ℚ)*p*(6*(720*n)+3*κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[aRF,Nat.cast_mul,Nat.cast_ofNat]
   field_simp
   linarith only[he]
 rw[min_eq_right ha] at hh
 have he:354069*(y:ℚ)*p*(12*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
 rw[aRF,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]
def gWh(v b u r t z n m L₀ s f κ ε p q:ℕ)(bs:List gw9):=
 let k:=gjO v b u s b u
 let c:=gjO v b u s r t
 let y:=gjO v b u s 144503 63003
 0<b∧0<u∧0<ε∧0<f ∧
  33*v≤ s∧0<v∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*v ∧
  354069*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  gWH (dLX 144500 63000 b u r t z) (gjN v b u s) k c (y+ε+z*c) (720*n) f κ (aDe 144500 r z L₀) m bs
instance:Decidable (gWh v b u r t z n m L₀ s f κ ε p q bs):=by
 unfold gWh;dsimp only;infer_instance
theorem gWh.sound(hg:gWh v b u r t z n m L₀ s f κ ε p q bs):
  gWf v 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) adI.Entry.aES:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  aRS hq hh,aSs hq ht,?_,?_,le_rfl⟩
 · rw[←gjR hs]
   exact_mod_cast hg'.1
 · rw[←gjS hs]
   exact_mod_cast hk
 · rw[←gjS hs]
   exact gWC hg'.2.2.2.1 hq he
 rw[←gjR hs,←gjS hs,←gjS hs,←gjS hs,aRF,
  ←gj4 hb hu]
 have hh':Valid (gjN v b u s) (gjO v b u s b u) (gjO v b u s r t)
   (↑(gjO v b u s 144503 63003+ε+z*gjO v b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (aDe 144500 r z L₀) m (dLX 144500 63000 b u r t z) κ adI.Entry.aES:=gWH.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
end aaa.aaq
end
end
section
noncomputable section
namespace aaa.adI.Mix.Profile
open aaa.aaq aaa.aeP
/-- The long chart uses the speed s without its denominator factor of twenty. -/
def gWg(s v f ε:ℕ):Prop:=
 gWh v 335 145 0 0 0 264940000000000000 335 335 (20*s) f
  (gjO v 335 145 (20*s) 335 145) ε
  (max (144503*20*v) (63003*(20*s))) (20*s*v) []
instance (s v f ε:ℕ):Decidable (gWg s v f ε):=by
 unfold gWg
 infer_instance
def gjV(s v f:ℕ):Prop:= ∃ε,gWg s v f ε
theorem gjV.sound{s v f:ℕ}(h:gjV s v f):
  ∃κ ε τ:ℚ,0<ε∧0≤τ ∧
  gWf v 144500 63000 335 145 0 0 0 264940000000000000 335 335
   (↑(20*s:ℕ)) f κ ε τ Entry.aES:=by
 obtain⟨ε,hε⟩:=h
 unfold gWg at hε
 refine⟨_,_,_,Nat.cast_pos.mpr hε.2.2.1, ?_,hε.sound⟩
 positivity
theorem gjV.fields{s v f:ℕ}(h:gjV s v f):
  33*v≤20*s∧0<v∧0<f:=by
 obtain⟨ε,_,_,_,hf,hs,hv,_⟩:=h
 exact⟨hs,hv,hf⟩
end aaa.adI.Mix.Profile
end
end
section
noncomputable section
namespace aaa.adI.Mix.Profile
open MvPolynomial Finset abk.Geometry abk.agR aae aeP aaq
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{s v f l:ℕ}{B:Box Coord}
theorem gjV.measure(h:gjV s v f):
  ∃B:Box Coord,gjP v B 335 145 120 (↑(20*s:ℕ)) ∧
   af0 B 120 s v∧B.a=120*s∧B.b=120*v:=by
 obtain⟨hs,hv,_⟩:=h.fields
 have hp:0<20*v:=by omega
 have hd:6*(20*v)≤120*s:=by omega
 have h₀:=standard hp hd
 refine⟨aox _ _ hp hd,⟨⟨h₀,?_,dvd_mul_right ..⟩,by decide,?_,?_⟩,
  ⟨h₀.first,h₀.second,by decide,by omega,hv,le_rfl,?_⟩,rfl,?_⟩
 · change 6*(20*v)<120*s
   omega
 · change ((120*s:ℕ):ℚ)*20=120*↑(20*s:ℕ)
   push_cast
   ring
 · change 6*(20*v)=120*v
   omega
 · change 120*v≤6*(20*v)
   omega
 · change 6*(20*v)=120*v
   omega
variable{E J:Type} [Field E][Infinite E]{H:MvPolynomial Coord E}
 {P:ℕ→MvPolynomial Coord E→ Prop}{T T₀:Finset J}{y:J→ Coord→E}
/-- A direct count at the full price, without previously removed factors. -/
theorem gjV.count(h:gjV s v f)
  (abd:aCO T₀ y 144500 63000 144500 P Entry.aES)
  (hH:TypeCap H 335 145)(hd:pderiv 3 H≠0)(ha:Accessible (Ideal.span {H}))
  (hS:T⊆T₀)(hX:∀x∈T,eval (y x) H=0)
  (hg:gjP v B 335 145 l (↑(20*s:ℕ)))
  (hc:∀S⊆T,S.card=264940000000000000→ ∀e:J→ℕ,
    (∀x∈S,H∈afE (y x) (e x))→0 < ∑x∈S,e x →
     B.aeS H S y e ((f:ℚ)/(l:ℚ)^2) (354069/(l:ℚ))):
  T.card<264940000000000000:=by
 by_contra! hn
 obtain⟨S,hs,hsn⟩:=exists_subset_card_eq hn
 have hS':S.Nonempty:=card_pos.mp (hsn.symm ▸ (by decide:0<264940000000000000))
 choose e he using fun x=>Exact.aAQ (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).afN.mp (hX x (hs hx))
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have hf:0<(f:ℚ):=Nat.cast_pos.mpr h.fields.2.2
 obtain⟨κ,ε,τ,hε,hτ,hr⟩:=h.sound
 have ht:gjU B H 335 145 l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.pos,hf,
   hc S hs hsn e (fun x _=>(he x).adO) hsum,fun x _=>he x,hv,
   (hg.aDD _ _).le.trans hr.cap⟩
 exact hr.aEz abd (aB4.none ..) hε hτ le_rfl (by decide) le_rfl hg ht
  (hs.trans hS) hsn hS' (fun _ _=>by simp)
end aaa.adI.Mix.Profile
end
end
section
noncomputable section
namespace aaa.adI.Mix.Profile
theorem gkv:gjV 272 117 5821000000:=
 ⟨628629114560,by decide+kernel⟩
theorem gkw:gjV 366 185 2370000000:=
 ⟨1960000050161,by decide+kernel⟩
end aaa.adI.Mix.Profile
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
variable{J:Type}{S T:Finset J}{e g:J→ℕ}{n i j:ℕ}{D f κ:ℚ}
/-- The proportion of a label assigned to a factor is its local order
divided by the order of the product at that label. -/
def giy(S:Finset J)(e g:J→ℕ):ℚ:=
 ∑x∈S,(e x:ℚ)/g x
theorem giy.slice(he:∀x∈T,e x≤g x)(hn:n≤giy T e g):
  ∃S⊆T,n≤giy S e g∧giy S e g≤(n+1:ℕ):=by
 induction T using Finset.induction_on with
 | empty=>exact⟨∅,Subset.rfl,hn,by simp[giy]<;>positivity⟩
 | @insert x T hx ih=>
  by_cases h:n≤giy T e g
  · obtain⟨S,hS,h₁,h₂⟩:=ih (fun z hz=>he z (mem_insert_of_mem hz)) h
    exact⟨S,hS.trans (subset_insert _ _),h₁,h₂⟩
  refine⟨_,Subset.rfl,hn,?_⟩
  have hx':(e x:ℚ)/g x≤1:=by
   by_cases hz:g x=0
   · simp[hz]
   exact(div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr
    (by rw[one_mul];exact Nat.cast_le.mpr (he x (mem_insert_self _ _)))
  unfold giy at *
  rw[sum_insert hx,Nat.cast_add,Nat.cast_one]
  linarith only[hx',h]
abbrev gXb(J:Type):=Σ _:J,ℕ
/-- Clearing denominators gives an ordinary finite multiset to which
the uniform, finite-sample bound applies without any limiting argument. -/
structure gXc(S:Finset J) (e g:J→ℕ) (D:ℚ)
  (P:Finset (gXb J)):Prop where
 pos:0<D
 mem:∀x∈P,x.1∈S
 ord:∀x∈S,0<g x
 aDU:∀p:J→ℚ,(∑x∈P,p x.1) =
  D * ∑x∈S,((e x:ℚ)/g x)*p x
theorem gix(hg:∀x∈S,0<g x):∃D P,gXc S e g D P:=by
 let D:= ∏x∈S,g x
 let c (x:J):=e x*(D/g x)
 refine⟨D,S.sigma (fun x=>range (c x)),Nat.cast_pos.mpr (prod_pos hg),
  fun x hx=>(mem_sigma.mp hx).1,hg,?_⟩
 intro p
 rw[sum_sigma,mul_sum]
 apply sum_congr rfl
 intro x hx
 have hp:(0:ℚ)<g x:=Nat.cast_pos.mpr (hg x hx)
 have hm:(g x:ℚ)*((D/g x:ℕ):ℚ)=D:=
  by exact_mod_cast (Nat.mul_div_cancel' (dvd_prod_of_mem g hx))
 change (∑_∈range (c x),p x)=_
 rw[sum_const,card_range,nsmul_eq_mul]
 dsimp[c]
 rw[Nat.cast_mul,←hm]
 field_simp
<;>ring
namespace gXc
variable{P:Finset (gXb J)}(h:gXc S e g D P)
include h
theorem size:(P.card:ℚ)=D*giy S e g:=by
 simpa[giy] using h.aDU (fun _=>1)
theorem nonempty(hn:0<giy S e g):P.Nonempty:=
 Finset.card_pos.mp (Nat.cast_pos (α:=ℚ) |>.mp (h.size.symm ▸ mul_pos h.pos hn))
theorem orders(q:J→ℕ):
  ((∑x∈P,q x.1*g x.1:ℕ):ℚ)=D*((∑x∈S,q x*e x:ℕ):ℚ):=by
 rw[Nat.cast_sum,Nat.cast_sum]
 refine(h.aDU (fun x=>((q x*g x:ℕ):ℚ))).trans ?_
 congr 1
 apply sum_congr rfl
 intro x hx
 have hh:(0:ℚ)<g x:=Nat.cast_pos.mpr (h.ord x hx)
 push_cast
 field_simp
theorem total:((∑x∈P,g x.1:ℕ):ℚ)=D*((∑x∈S,e x:ℕ):ℚ):=by
 simpa using h.orders (fun _=>1)
theorem gxf:
  2*((∑x∈S,e x:ℕ):ℚ)≤2*giy S e g+((∑x∈S,(g x-1)*e x:ℕ):ℚ) ∧
  6*((∑x∈S,e x:ℕ):ℚ)≤12*giy S e g+((∑x∈S,(g x-1)*e x:ℕ):ℚ):=by
 have hi (k:ℕ):6*k≤(k-1)*k+12:=by
  by_cases he:k≤3
  · interval_cases k<;>decide
  have hn:(k-1)*k+k=k*k:=by
   rw[←Nat.succ_mul,show Nat.succ (k-1)=k by omega]
  nlinarith
 have hn:=Finset.sum_le_sum (s:=P) (fun x _=>hi (g x.1))
 rw[←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hn
 have hr:6*((∑x∈P,g x.1:ℕ):ℚ) ≤
   ((∑x∈P,(g x.1-1)*g x.1:ℕ):ℚ)+P.card*12:=by exact_mod_cast hn
 have ht:=Box.aBZ (fun x:gXb J=>g x.1) P
 rw[h.size,h.total,h.orders (fun x=>g x-1)] at hr ht
 constructor<;>apply le_of_mul_le_mul_left _ h.pos
 · linarith only[ht]
 · linarith only[hr]
theorem budget(hf:0<f)(hn:n≤giy S e g)(hk:0≤κ)
  (hs:((∑x∈S,(g x-1)*e x:ℕ):ℚ)≤(f/720)*κ):
  density f n*(∑x∈P,((g x.1:ℚ)-1)*g x.1)≤P.card*κ:=by
 have he:(∑x∈P,((g x.1:ℚ)-1)*g x.1) =
   ((∑x∈P,(g x.1-1)*g x.1:ℕ):ℚ):=by
  rw[Nat.cast_sum]
  refine sum_congr rfl fun x hx=> ?_
  rw[Nat.cast_mul,Nat.cast_sub (h.ord x.1 (h.mem x hx)),Nat.cast_one]
 rw[he,h.orders (fun x=>g x-1),h.size,density]
 calc
  _≤720/f*n*(D*(f/720*κ)):=mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left hs h.pos.le) (by positivity)
  _=D*n*κ:=by field_simp
  _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn h.pos.le) hk
theorem cost(hf:0<f)(hn:n≤giy S e g)
  (hS:0<giy S e g)(i j:ℕ):
  density f n*aDz P (fun x=>g x.1) i j ≤
   (720/f)*((∑x∈S,(j-i*g x)*e x:ℕ):ℚ):=by
 have hp:=h.pos
 unfold density aDz aDd
 rw[←Nat.cast_sum,h.orders (fun x=>j-i*g x),h.size]
 rw[←mul_div_assoc,div_le_iff₀ (mul_pos hp hS)]
 refine(mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left hn (by positivity:(0:ℚ)≤720/f))
  (by positivity)).trans ?_
 exact le_of_eq (by ring)
end gXc
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{f M g l τ X₀ S₀ Y₀ ε κ:ℚ}
theorem gxe{R:ℚ}(hr:0<R)(hl:0<l)(hf:0<f)
  (hτ:0≤τ)(hy:0≤Y₀)
  (hs:S₀≤(f/720)*M)
  (hε:R*Y₀*τ*M≤ε^2*f):
  2*(R/l*(τ/l))*(Y₀*l^2/(2*720))*S₀≤((f/720)*ε)^2:=by
 calc
  _≤2*(R/l*(τ/l))*(Y₀*l^2/(2*720))*((f/720)*M):=
   mul_le_mul_of_nonneg_left hs (by positivity)
  _=f/720^2*(R*Y₀*τ*M):=by field_simp<;>ring
  _≤f/720^2*(ε^2*f):=mul_le_mul_of_nonneg_left hε (by positivity)
  _=_:=by ring
variable{ℓ a₀ w₀:ℕ}{R:ℚ}{k v:J→ℕ}
structure git(B:Box Coord) (H F:MvPolynomial Coord E) (b u ℓ:ℕ)
  (S:Finset J)(y:J→ Coord→E)(e k:J→ℕ)(f R:ℚ):Prop where
 model:Model B H b u
 aeX:Accessible (Ideal.span {H})
 sep:pderiv 3 F∉Ideal.span {H}
 scale:0<ℓ
 agx:0<f
 rate:0<R
 aCF:B.aeS H S y e (f/(ℓ:ℚ)^2) (R/(ℓ:ℚ))
 orders:∀x∈S,Exact (y x) F (k x)
 positive:∀x∈S,0<k x
structure gis(B:Box Coord) (b u ℓ a w:ℕ) (N:ℕ) (f R κ ε:ℚ):Prop where
 pos:0<ε
 aEe:∃τ:ℚ,0≤τ∧((a+3:ℕ):ℚ)≤(τ/ℓ)*B.a∧((w+3:ℕ):ℚ)≤(τ/ℓ)*B.b ∧
  R*charge B ℓ b u (a+3) (w+3)*τ*min ((720/f)*N+κ/2) (2*((720/f)*N)+κ/6)≤ε^2*f
namespace git
variable(h:git B H F b u ℓ S y e k f R)
include h
theorem singular:((∑x∈S,(k x-1)*e x:ℕ):ℚ) ≤
  (f/720)*charge B ℓ b u F.totalDegree (idx F):=by
 have hf:F∈B.frame E F.totalDegree (idx F):=by
  rw[aCa h.model.agE.toStandard]
  exact aCi.mpr ⟨le_rfl,le_rfl⟩
 obtain⟨h₁,h₂⟩:=B.azZ.mp hf
 have hf':pderiv 3 F∈B.frame E F.totalDegree (idx F):=B.azZ.mpr
  ⟨(h₁.pd 3).mono (Nat.sub_le ..),(h₂.pd 3).mono (Nat.sub_le ..)⟩
 have hh:=h.aCF.proper (v:=fun x=>k x-1) h.sep hf' (h.model.cost _ _)
  (fun x hx=>Ideal.mem_sup_right (Box.aBk 3 (h.orders x hx).adO))
 rwa[aDN h.scale] at hh
theorem aEc(hn:giy S e k≤n):
  ((∑x∈S,e x:ℕ):ℚ)≤(f/720) *
   min ((720/f)*n+charge B ℓ b u F.totalDegree (idx F)/2)
    (2*((720/f)*n)+charge B ℓ b u F.totalDegree (idx F)/6):=by
 have hf:=h.agx
 have one:f/720*(720/f)=1:=by field_simp
 obtain⟨D,P,hP⟩:=gix (e:=e) h.positive
 obtain⟨ht,hr⟩:=hP.gxf
 rw[mul_min_of_nonneg _ _ (show 0≤f/720 by positivity)]
 refine le_min ?_ ?_
 · rw[mul_add,←mul_assoc,one,one_mul]
   linarith only[ht,h.singular,hn]
 rw[mul_add,mul_left_comm (f/720) 2,←mul_assoc (f/720) (720/f),one,one_mul]
 linarith only[hr,h.singular,hn]
theorem error(hm:gis B b u ℓ a w n f R (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hn:giy S e k≤n):
  ∃L:ℚ,0≤L∧((a+3:ℕ):ℚ)≤L*B.a∧((w+3:ℕ):ℚ)≤L*B.b ∧
   2*(R/ℓ*L)*(charge B ℓ b u (a+3) (w+3)*(ℓ:ℚ)^2/(2*720))*((∑x∈S,e x:ℕ):ℚ) ≤
   ((f/720)*ε)^2:=by
 obtain⟨τ,hτ,h₁,h₂,hε⟩:=hm.aEe
 exact⟨τ/ℓ,div_nonneg hτ (Nat.cast_nonneg _),h₁,h₂,
  gxe h.rate (Nat.cast_pos.mpr h.scale) h.agx hτ
   (aC2 h.model.agE _ _ _ _ _) (h.aEc hn) hε⟩
theorem bound[Infinite E](hm:gis B b u ℓ a w n f R (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hn:giy S e k≤n)(ha:a₀≤a)(hw:w₀≤w)(hV:V≤flat.frame E a₀ w₀)
  (hv:∀F∈V,∀x∈S,F∈afE (y x) (v x)):
  6*720*(aD7 B ℓ b u)^2*Box.aBu (Ideal.span {H}) V ≤
   aqf (charge B ℓ b u (a₀+3) (w₀+3)+ε -
    (720/f)*((∑x∈S,v x*e x:ℕ):ℚ)):=by
 obtain⟨L,hL,h₁,h₂,h₃⟩:=h.error hm hn
 have ha':=Nat.add_le_add_right ha 3
 have hw':=Nat.add_le_add_right hw 3
 rw[←aCa h.model.agE.toStandard] at hV
 have he:=h.aCF.bound h.aeX hV (h.model.cost _ _) (h.model.cost _ _)
  (aC1 h.scale (charge_mono h.model.agE _ _ _ ha' hw'))
  hL ((Nat.cast_le.mpr ha').trans h₁) ((Nat.cast_le.mpr hw').trans h₂)
  (mul_pos (div_pos h.agx (by norm_num)) hm.pos) h₃
  (v:=v) (fun F hF x hx=>Ideal.mem_sup_right (hv F hF x hx))
 rw[h.model.leading,aDN h.scale] at he
 exact aC7 (Nat.cast_pos.mpr h.scale) h.agx he
theorem aDO[Infinite E]
  (hm:gis B b u ℓ a w n f R (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hn:giy S e k≤n)(hF:F≠0)(hV:aCN T y a w j V)
  (hS:S⊆T)(i:ℕ):
  6*720*(aD7 B ℓ b u)^2*Box.aBu (Ideal.span {H}) (extract (F^i) V) ≤
   aqf (charge B ℓ b u (a+3) (w+3)+ε-i*charge B ℓ b u F.totalDegree (idx F) -
    (720/f)*((∑x∈S,(j-i*k x)*e x:ℕ):ℚ)):=by
 have hh:=Envelope.aDF hV.cap (pow_ne_zero i hF)
  (aDH hF i).ge (aDv hF i).ge
 by_cases h₀:extract (F^i) V= ⊥
 · rw[h₀,Box.aBu,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact aDa _
 have h₁:=h.bound hm hn (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*k x) (fun G hG x hx=>
   ((h.orders x hx).pow i).divide (hV.adO _ (aDC.mp hG) _ (hS hx)))
 refine h₁.trans (aC9 (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 have eq:=aCZ B ℓ b u (i*F.totalDegree) (i*idx F)
  (a-i*F.totalDegree+3) (w-i*idx F+3)
 rw[←add_assoc,←add_assoc,Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,charge_mul] at eq
 linarith only[eq]
end git
end aaa.aeP
end
end
section
/- The extraction and residual-envelope bounds are the ones in Arc019,
   originating in espitau's Proximity Prize submission #1015,
   a12a547da9757db47b87bd1545a094bec36fa519. Here we first project
   simultaneously on the pairwise relatively prime factors. -/
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E]{F G H:Poly E}{I:Finset (Poly E)}
  {a w j:ℕ}{V:Submodule E (Poly E)}
private def inside(V:Submodule E (Poly E))(F:Poly E):=
 V⊓LinearMap.ker (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap
private theorem gkA:G∈inside V F↔G∈V∧F∣G:=by
 rw[inside,Submodule.mem_inf,LinearMap.mem_ker]
 change G∈V∧Ideal.Quotient.mk _ G=0↔_
 rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
private theorem gkB(V:Submodule E (Poly E))(F:Poly E):inside V F≤V:=
 inf_le_left
private theorem gkC[FiniteDimensional E V](F:Poly E):
  Box.aBu (Ideal.span {F}) V+finrank E (inside V F)=finrank E V:=
 azM (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap V
theorem gky[FiniteDimensional E V](h:IsRelPrime F G):
  Box.aBu (Ideal.span {F*G}) V ≤
   Box.aBu (Ideal.span {F}) V+Box.aBu (Ideal.span {G}) V:=by
 letI:=Submodule.finiteDimensional_of_le (gkB V F)
 letI:=Submodule.finiteDimensional_of_le (gkB V G)
 letI:=Submodule.finiteDimensional_of_le (gkB V (F*G))
 have hsup:=Submodule.finrank_mono (sup_le (gkB V F) (gkB V G))
 have hinf:inside V F⊓inside V G≤ inside V (F*G):=by
  intro y hX
  exact gkA.mpr ⟨(gkA.mp hX.1).1,
   h.mul_dvd (gkA.mp hX.1).2 (gkA.mp hX.2).2⟩
 have hi:=Submodule.finrank_mono hinf
 have hdim:=Submodule.finrank_sup_add_finrank_inf_eq (inside V F) (inside V G)
 have hF:=gkC (V:=V) F
 have hG:=gkC (V:=V) G
 have hFG:=gkC (V:=V) (F*G)
 omega
theorem gkx[FiniteDimensional E V](h:(↑I:Set (Poly E)).Pairwise IsRelPrime):
  Box.aBu (Ideal.span {∏H∈I,H}) V ≤
   ∑H∈I,Box.aBu (Ideal.span {H}) V:=by
 induction I using Finset.induction_on with
 | empty=>
  rw[prod_empty,sum_empty]
  have he:=aDl (V:=V) (show(1:Poly E)≠0 from one_ne_zero)
  rw[aDk] at he
  omega
 | @insert H S hx ih=>
  have hp:IsRelPrime H (∏G∈S,G):=by
   refine IsRelPrime.prod_right ?_
   intro G hG
   exact h (mem_insert_self ..) (mem_insert_of_mem hG) (by rintro rfl;exact hx hG)
  rw[prod_insert hx,sum_insert hx]
  exact(gky hp).trans (Nat.add_le_add_left (ih (h.mono (by
   intro G hG;exact mem_insert_of_mem hG))) _)
/-- The main factor and each individual summand are measured at the
    same extracted space. Truncation is by the degree of the product. -/
theorem giu(h₁:∀H∈I,H≠0)(h₂:(↑I:Set (Poly E)).Pairwise IsRelPrime)
  (hb:0<(∏H∈I,H).totalDegree)
  (hV:V≤flat.frame E a w):
  let F:= ∏H∈I,H
  let B:=F.totalDegree
  let U:=idx F
  finrank E V≤aDc a w (j*B) (j*U) +
   ∑H∈I, ∑i∈range (min j (a/B+1)),
    Box.aBu (Ideal.span {H}) (extract (F^i) V):=by
 let F:= ∏H∈I,H
 let B:=F.totalDegree
 let k:=min j (a/B+1)
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 have total:=aDm hV hF (show(1:Poly E)≠0 from one_ne_zero)
  (fun _ _=>one_dvd _) k
 have clean (i:ℕ):(1:Poly E)*F^i=F^i:=one_mul _
 rw[clean k] at total
 simp only[clean] at total
 have adu:finrank E (extract (F^k) V)≤aDc a w (j*B) (j*idx F):=by
  have env:Envelope (extract (F^k) V) a w (k*B) (k*idx F):=
   Envelope.aDF hV (pow_ne_zero k hF)
    (aDH hF k).ge (aDv hF k).ge
  by_cases hj:j≤a/B+1
  · have hk:k=j:=min_eq_left hj
    rw[←hk]
    exact env.rank
  have hk:k=a/B+1:=min_eq_right (by omega)
  have hb':0<B:=hb
  have hg:a<k*B:=(Nat.div_lt_iff_lt_mul hb').mp (by rw[hk];exact Nat.lt_succ_self _)
  have hr:=env.rank
  rw[aDc,if_neg (fun h=>hg.not_ge h.1)] at hr
  exact hr.trans (Nat.zero_le _)
 dsimp only
 rw[←total,add_comm,sum_comm]
 refine Nat.add_le_add adu (sum_le_sum ?_)
 intro i _
 letI:=Submodule.finiteDimensional_of_le (aDi (pow_ne_zero i hF) hV)
 exact gkx h₂
private theorem gkz(hp:Prime H)(hd:pderiv 3 H≠0)
  (h:IsRelPrime H F):pderiv 3 (F*H)∉Ideal.span {H}:=by
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 intro he
 have hx:F*pderiv 3 H∈Ideal.span {H}:=by
  have hh:=(Ideal.span {H}).sub_mem he
   (Ideal.mul_mem_right (pderiv 3 F) _ (Ideal.mem_span_singleton_self H))
  rwa[add_sub_cancel_right] at hh
 have hmem:=Ideal.mem_span_singleton.mp hx
 rcases hp.dvd_or_dvd hmem with he' | he'
 · exact hp.not_unit (h.isUnit_of_dvd he')
 exact afh hd (Ideal.mem_span_singleton.mpr he')
theorem gj1(h₁:∀H∈I,Prime H)
  (h₂:(↑I:Set (Poly E)).Pairwise IsRelPrime)
  (h₃:∀H∈I,pderiv 3 H≠0)(hH:H∈I):
  pderiv 3 (∏G∈I,G)∉Ideal.span {H}:=by
 let F:= ∏G∈I.erase H,G
 have hr:IsRelPrime H F:=by
  refine IsRelPrime.prod_right (s:=fun G:Poly E=>G) (t:=I.erase H) ?_
  intro G hG
  exact h₂ hH (mem_erase.mp hG).2 (mem_erase.mp hG).1.symm
 have hm:F*H= ∏G∈I,G:=prod_erase_mul I (fun G=>G) hH
 rw[←hm]
 exact gkz (h₁ _ hH) (h₃ _ hH) hr
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{ℓ N:ℕ}{f R ε μ σ:ℚ}{k:J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}{I:Finset (MvPolynomial Coord E)}
/-- All terms in the rank filtration contributed by one prime. -/
def giw(F H:MvPolynomial Coord E)
  (s:ℕ→ Submodule E (MvPolynomial Coord E))(a N:ℕ):ℚ:=
 ∑j∈range N, ∑i∈range (min (j+1) (a/F.totalDegree+1)),
  (Box.aBu (Ideal.span {H}) (extract (F^i) (s j)):ℚ)
theorem aCO.giv(h:aCO T y a w N P σ)
  (h₁:∀H∈I,H≠0)
  (h₂:(↑I:Set (MvPolynomial Coord E)).Pairwise IsRelPrime)
  (hb:0<(∏H∈I,H).totalDegree):
  let F:= ∏H∈I,H
  σ≤aDE a w F.totalDegree (idx F) 0 0 0 N +
   ∑H∈I,giw F H h.aDZ a N:=by
 dsimp only
 refine h.lower.trans ?_
 unfold aDE giw
 rw[sum_comm (s:=I),Nat.cast_sum,Nat.cast_sum,←sum_add_distrib]
 apply sum_le_sum
 intro j hj
 have hr:=giu (j:=j+1) h₁ h₂ hb (h.proper j (mem_range.mp hj)).cap
 dsimp only at hr
 have hc:=(Nat.cast_le (α:=ℚ)).mpr hr
 simpa only[aDR,mul_zero,zero_add,Nat.cast_add,Nat.cast_sum] using hc
theorem git.cfa[Infinite E](h:git B H F b u ℓ S y e k f R)
  (hs:aCO T y a w N P σ)(hn:N≤144500)(hS:S⊆T)
  (hF:F≠0)(hm:gis B b u ℓ a w (n+1) f R
   (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hpos:0<n)(hlo:n≤giy S e k)(hhi:giy S e k≤(n+1:ℕ))
  (hc:∀x∈S,k x≤ m)(hh:0<aD7 B ℓ b u)
  (hv:Valid (aD7 B ℓ b u) (charge B ℓ b u F.totalDegree (idx F))
   0 (charge B ℓ b u (a+3) (w+3)+ε) (density f n)
   (a/F.totalDegree+1) m 0 (charge B ℓ b u F.totalDegree (idx F)) μ):
  giw F H hs.aDZ a N<μ:=by
 obtain⟨D,Q,hQ⟩:=gix (e:=e) h.positive
 have h₀:0<giy S e k:=lt_of_lt_of_le (Nat.cast_pos.mpr hpos) hlo
 have h₁:=hv Q (fun x=>k x.1) (hQ.nonempty h₀)
  (fun x hx=>⟨h.positive _ (hQ.mem x hx),hc _ (hQ.mem x hx)⟩)
  (hQ.budget h.agx hlo (aC2 h.model.agE _ _ _ _ _) h.singular)
 rw[zero_add] at h₁
 refine lt_of_le_of_lt ?_ h₁
 unfold aDx
 refine le_trans ?_ (aEd
  (aDy (aD7 B ℓ b u) (charge B ℓ b u F.totalDegree (idx F)) 0
   (charge B ℓ b u (a+3) (w+3)+ε) (density f n) Q (fun x=>k x.1))
  (fun _ _=>aDY ..) N (a/F.totalDegree+1) hn)
 unfold giw
 refine sum_le_sum fun j hj=>sum_le_sum fun i _=> ?_
 unfold aDy aDU
 rw[mul_zero,sub_zero,le_div_iff₀ (by positivity),mul_comm]
 refine(h.aDO hm hhi hF (hs.proper _ (mem_range.mp hj)) hS i).trans ?_
 exact aC9 (sub_le_sub le_rfl (hQ.cost h.agx hlo h₀ i (j+1)))
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{ℓ N:ℕ}{f R ε μ σ:ℚ}{k:J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}{I:Finset (MvPolynomial Coord E)}
namespace gjI
theorem aRF(f:ℚ)(n:ℕ):density (fee*f) n=density f n/fee:=by
 unfold density
 ring
theorem aba(hm:gis B b u ℓ a w N f R A ε)
  (hn:0≤charge B ℓ b u (a+3) (w+3))(hf:0<f)(hr:0<R):
  gis B b u ℓ a w N (fee*f) (fee*R) A ε:=by
 obtain⟨t,ht,ha,hw,hc⟩:=hm.aEe
 refine⟨hm.pos,t,ht,ha,hw,?_⟩
 have hd:(720/(fee*f))*N≤(720/f)*N:=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hf
   (le_mul_of_one_le_left hf.le neZ)) (Nat.cast_nonneg _)
 rw[mul_assoc fee R,mul_assoc fee,mul_assoc fee,mul_left_comm (ε^2) fee]
 refine mul_le_mul_of_nonneg_left (le_trans ?_ hc) ne0.le
 exact mul_le_mul_of_nonneg_left (min_le_min
  (add_le_add_left hd _) (add_le_add_left (mul_le_mul_of_nonneg_left hd (by norm_num:(0:ℚ)≤2)) _))
   (by positivity)
theorem aCF{U₀ V₀:ℚ}(h:B.aeS H S y e U₀ V₀)
  (hx:U₀≤A)(hy:V₀≤C):B.aeS H S y e A C:=
 ⟨h.prime,h.standard,h.orders,h.weight,h.fixed.mono hx,h.mobile.mono hy,
  h.aBq.trans hx,h.aBz.trans hy⟩
def gj7(F H:MvPolynomial Coord E)
  (s:ℕ→ Submodule E (MvPolynomial Coord E))(a N:ℕ):ℚ:=
 giw F H s a N/scale
structure git(B:Box Coord) (H F:MvPolynomial Coord E) (b u ℓ:ℕ)
  (S:Finset J)(y:J→ Coord→E)(e k:J→ℕ)(f R:ℚ):Prop where
 model:Model B H b u
 aeX:Accessible (Ideal.span {H})
 sep:pderiv 3 F∉Ideal.span {H}
 scale:0<ℓ
 agx:0<f
 rate:0<R
 aCF:B.aeS H S y e (fee*f/(ℓ:ℚ)^2) (fee*R/(ℓ:ℚ))
 orders:∀x∈S,Exact (y x) F (k x)
 positive:∀x∈S,0<k x
theorem git.real(h:git B H F b u ℓ S y e k f R):
  aeP.git B H F b u ℓ S y e k (fee*f) (fee*R):=
 ⟨h.model,h.aeX,h.sep,h.scale,mul_pos ne0 h.agx,mul_pos ne0 h.rate,
  h.aCF,h.orders,h.positive⟩
theorem a9j{h k c z d:ℚ}(hv:Valid h k c z (density f n) N m 0 d μ):
  aeP.Valid h k c z (density (fee*f) n) N m 0 d (scale*μ):=by
 rw[aRF]
 unfold Valid at hv
 rwa[mul_zero] at hv
theorem git.cfa[Infinite E](h:git B H F b u ℓ S y e k f R)
  (hs:aCO T y a w N P σ)(hn:N≤144500)(hS:S⊆T)
  (hF:F≠0)(hm:gis B b u ℓ a w (n+1) f R
   (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hpos:0<n)(hlo:n≤giy S e k)(hhi:giy S e k≤(n+1:ℕ))
  (hc:∀x∈S,k x≤ m)(hh:0<aD7 B ℓ b u)
  (hv:Valid (aD7 B ℓ b u) (charge B ℓ b u F.totalDegree (idx F))
   0 (charge B ℓ b u (a+3) (w+3)+ε) (density f n)
   (a/F.totalDegree+1) m 0 (charge B ℓ b u F.totalDegree (idx F)) μ):
  gj7 F H hs.aDZ a N<μ:=by
 rw[gj7,div_lt_iff₀ gj8,mul_comm μ gjI.scale]
 exact h.real.cfa hs hn hS hF
  (aba hm (aC2 h.model.agE _ _ _ _ _) h.agx h.rate)
  hpos hlo hhi hc hh (a9j hv)
def asW:ℚ:=653491958376354194910
theorem budget:(aaq.gjs:ℚ)<asW/scale:=by
 norm_num[aaq.gjs,asW,scale,bGl,ati,fee]
theorem neY(h:asW≤σ):(aaq.gjs:ℚ)<σ/scale:=
 lt_of_lt_of_le budget (div_le_div_of_nonneg_right h gj8.le)
end gjI
theorem aCO.gj2(h:aCO T y a w N P σ)
  (h₁:∀H∈I,H≠0)
  (h₂:(↑I:Set (MvPolynomial Coord E)).Pairwise IsRelPrime)
  (hb:0<(∏H∈I,H).totalDegree):
  let F:= ∏H∈I,H
  σ/gjI.scale≤aDE a w F.totalDegree (idx F) 0 0 0 N +
   ∑H∈I,gjI.gj7 F H h.aDZ a N:=by
 have hh:=h.giv h₁ h₂ hb
 dsimp only at hh ⊢
 unfold gjI.gj7
 rw[←sum_div]
 refine(div_le_div_of_nonneg_right hh gjI.gj8.le).trans ?_
 rw[add_div]
 exact add_le_add_left (div_le_self (Nat.cast_nonneg _) gjI.ne1) _
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP.gjI
theorem amB:(aaq.gjs:ℚ)<adI.Entry.aES/scale:=by
 apply neY
 norm_num[asW,adI.Entry.aES]
end aaa.aeP.gjI
end
end
section
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset adI.Entry
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{x:ℚ}
variable{bs:List gw9}
variable{R μ β ι:ℕ}
def gxc(μ a k d f:ℕ):=(μ-a-2)*d/(k*f)
theorem gxd(hd:0<d)(hf:0<f)(ha:a+2≤μ)
  (hx:Step a x)(k:ℕ):
  (↑(0:ℕ):ℚ)+x+k*gxc μ a k d f/((d:ℚ)/f)<μ:=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:gxc μ a k d f*(k*f)≤(μ-a-2)*d:=Nat.div_mul_le_self ..
 have he:(gxc μ a k d f:ℚ)*(k*f)≤((μ-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(k:ℚ)*gxc μ a k d f/((d:ℚ)/f)≤((μ-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(a:ℚ)+2+((μ-a-2:ℕ):ℚ)=(μ:ℚ):=by
  exact_mod_cast (show a+2+(μ-a-2)=μ by omega)
 rw[Nat.cast_zero]
 linarith only[ha',hx.2,ht']
def gxb(μ h k z d f n:ℕ):=
 let b:=aRy h z k f d n
 b+2≤μ∧aR9 b (aR7 h z k n) (gxc μ b k d f) d d
instance:Decidable (gxb μ h k z d f n):=by
 unfold gxb;dsimp only;infer_instance
theorem gxb.sound(hg:gxb μ h k z d f n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  gjI.Valid h k 0 z ((d:ℚ)/f) n m 0 k μ:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=aRz hh hk hf hd z n
 have ht:=hp.sound hf (aR8 hh hk z n)
  (aDJ (by positivity) z h n) hb
 have hr:0<(d:ℚ)/f:=by positivity
 have ht':=gjI.aCW (c:=0) (k:=(k:ℚ)) (z:=z) (N:=n)
  le_rfl hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg (gxc μ (aRy h z k f d n) k d f))
  (by simpa only[add_zero,zero_add] using ht) m
 rw[add_zero,zero_add] at ht'
 have hs:=gxd hd hf ha hb k
 rw[Nat.cast_zero] at hs
 intro J
 exact ht'.valid hr hs
theorem gjQ{y:ℕ}(hf:0<f)(hq:0<q)
  (hh:R*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f)):
  (R:ℚ)*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
 · rw[min_eq_left ha] at hh
   have he:(R:ℚ)*(y:ℚ)*p*(6*(720*n)+3*κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[aRF,Nat.cast_mul,Nat.cast_ofNat]
   field_simp
   linarith only[he]
 rw[min_eq_right ha] at hh
 have he:(R:ℚ)*(y:ℚ)*p*(12*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
 rw[aRF,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]
/-- Arithmetic certificate for a single factor (b,u) under a product of
total bidegree (β,ι). The threshold n counts effective, possibly fractional
labels. A slice with mass in [n,n+1] is retained for the geometric bound. -/
def gxa(b u β ι n s v f R μ ε:ℕ):=
 let k:=gjO v b u s β ι
 let y:=gjO v b u s 144503 63003
 let h:=gjN v b u s
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 0<n∧0<v∧33*v≤ s∧0<f∧0<R∧0<ε∧0<h∧0<k ∧
  R*y*p*min (6*(720*(n+1))+3*k*f) (12*(720*(n+1))+k*f)≤ε^2*f*(q*6*f) ∧
  gxb μ h k (y+ε) (720*n) f (144500/β+1)
instance:Decidable (gxa b u β ι n s v f R μ ε):=by
 unfold gxa;dsimp only;infer_instance
theorem gxa.sound{B:Box (Fin 4)}(h:gxa b u β ι n s v f R μ ε)
  (hg:gjP v B b u l s):
  0<n∧0<(f:ℚ)∧0<(R:ℚ)∧0<aD7 B l b u ∧
  gis B b u l 144500 63000 (n+1) f R (charge B l b u β ι) ε ∧
  gjI.Valid (aD7 B l b u) (charge B l b u β ι)
   0 (charge B l b u (144500+3) (63000+3)+ε) (density f n)
   (144500/β+1) β 0 (charge B l b u β ι) μ:=by
 obtain⟨hn,hv,hs,hf,hr,he,hh,hk,hm,hc⟩:=h
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤p*s:=by
  dsimp[q,p]
  exact(show 144503*20*(s*v)=144503*20*v*s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤p*v:=by
  rw[show 63003*q=63003*s*v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ht:0≤(p:ℚ)/q:=by positivity
 refine⟨hn,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq,←gjR hs]
   exact Nat.cast_pos.mpr hh
 · refine⟨Nat.cast_pos.mpr he,(p:ℚ)/q,ht,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (aRS hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((p:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact aSs hq h₂
   rw[hg.aDD,hg.aDD,←gjS hs,←gjS hs]
   exact gjQ hf hq hm
 rw[hg.volume_eq,hg.aDD,hg.aDD,←gjR hs,←gjS hs,
  ←gjS hs,aRF]
 have h₀:gjI.Valid (gjN v b u s) (gjO v b u s β ι) 0
   (↑(gjO v b u s 144503 63003+ε:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (144500/β+1) β 0 (gjO v b u s β ι) μ:=
  hc.sound hh hk (Nat.mul_pos (by decide) hn) hf β
 rw[Nat.cast_add] at h₀
 intro J
 exact h₀
end aaa.aaq
end
end
section
/- Split unit mass among factors in proportion to their exact orders.
   Uses the exact-order calculus of Arc018, based on espitau's Proximity
   Prize submission #1015, a12a547da9757db47b87bd1545a094bec36fa519. -/
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E]{I:Finset (Poly E)}{T:Finset J}
  {y:J→ Coord→E}{e:Poly E→J→ℕ}
theorem gks{x:Coord→E}{u:Poly E→ℕ}
  (h:∀H∈I,Exact x H (u H)):
  Exact x (∏H∈I,H) (∑H∈I,u H):=by
 induction I using Finset.induction_on with
 | empty=>
  obtain⟨n,hn⟩:=Exact.aAQ x (show(1:Poly E)≠0 from one_ne_zero)
  have he:=hn.upper
  rw[totalDegree_one] at he
  rw[prod_empty,sum_empty,←Nat.eq_zero_of_le_zero he]
  exact hn
 | @insert H I hn ih=>
  rw[prod_insert hn,sum_insert hn]
  exact(h H (mem_insert_self ..)).mul (ih (fun G hG=>h G (mem_insert_of_mem hG)))
theorem gku(hp:∀x∈T,0 < ∑H∈I,e H x):
  (∑H∈I, ∑x∈T.filter (fun x=>0<e H x),
   (e H x:ℚ)/(∑G∈I,e G x:ℕ))=(T.card:ℚ):=by
 let f:=fun H x=>(e H x:ℚ)/(∑G∈I,e G x:ℕ)
 have hs (H):(∑x∈T.filter (fun x=>0<e H x),f H x)= ∑x∈T,f H x:=by
  refine sum_subset (filter_subset _ _) ?_
  intro x hx hn
  have h0:=Nat.eq_zero_of_not_pos (fun hv=>hn (mem_filter.mpr ⟨hx,hv⟩))
  simp only[f,h0,Nat.cast_zero,zero_div]
 change (∑H∈I, ∑x∈T.filter (fun x=>0<e H x),f H x)=_
 simp_rw [hs]
 rw[sum_comm]
 calc
  _= ∑_x∈T,(1:ℚ):=by
   refine sum_congr rfl ?_
   intro x hx
   have h₀:(↑(∑H∈I,e H x:ℕ):ℚ)≠0:=Nat.cast_ne_zero.mpr (hp x hx).ne'
   unfold f
   rw[←sum_div,←Nat.cast_sum,div_self h₀]
  _=(T.card:ℚ):=by simp
theorem gkt
  (h:∀H∈I, ∀x∈T,Exact (y x) H (e H x))
  (ha:∀x∈T,eval (y x) (∏H∈I,H)=0):
  let g:=fun x=> ∑H∈I,e H x
  let S:=fun H=>T.filter (fun x=>0<e H x)
  (∀x∈T,Exact (y x) (∏H∈I,H) (g x)∧0<g x∧g x≤(∏H∈I,H).totalDegree) ∧
  (∀H∈I, ∀x∈T,e H x≤g x) ∧
  (∑H∈I, ∑x∈S H,(e H x:ℚ)/(g x:ℚ))=(T.card:ℚ):=by
 have he (x) (hx:x∈T):=gks (I:=I) (u:=fun H=>e H x)
  (fun H hH=>h H hH x hx)
 have hp (x) (hx:x∈T):=(he x hx).afN.mp (ha x hx)
 exact⟨fun x hx=>⟨he x hx,hp x hx,(he x hx).upper⟩,
  fun H hH x _=>single_le_sum (f:=fun G=>e G x) (fun _ _=>Nat.zero_le _) hH,
  gku hp⟩
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae aaq
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E]
 {H F:Poly E}{I:Finset (Poly E)}
 {β ι n μ:ℕ}{m:ℚ}{T T₀ S:Finset J}
 {y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}
/-- The graph estimate for one prime, at the rates and axes of its choice.
Only labels where this prime vanishes are passed to the graph estimate. -/
def gWp(H:Poly E)(T:Finset J)(y:J→ Coord→E)(s v f R:ℕ):Prop:=
 ∃(ℓ:ℕ) (B:Box Coord),gjP v B H.totalDegree (idx H) ℓ s ∧
  ∀S⊆T,(∀x∈S,eval (y x) H=0) →
   ∀e:J→ℕ,(∀x∈S,H∈afE (y x) (e x))→0 < ∑x∈S,e x →
    B.aeS H S y e (gjI.fee*(f:ℚ)/(ℓ:ℚ)^2) (gjI.fee*(R:ℚ)/(ℓ:ℚ))
def gWt(H:Poly E)(T:Finset J)(y:J→ Coord→E)
  (β ι:ℕ)(m:ℚ)(μ:ℕ):Prop:=
 ∃n s v f R ε:ℕ,(n:ℚ)≤ m ∧
  gxa H.totalDegree (idx H) β ι n s v f R μ ε∧gWp H T y s v f R
theorem giy.gj3(hk:∀x∈S,0<k x)(he:∀x∈S,e x≤k x):
  giy S e k≤S.card:=by
 unfold giy
 calc
  _≤ ∑_x∈S,(1:ℚ):=sum_le_sum fun x hx=>
   (div_le_iff₀ (Nat.cast_pos.mpr (hk x hx))).mpr
    (by rw[one_mul];exact Nat.cast_le.mpr (he x hx))
  _=_:=by simp
theorem gWt.project[Infinite E](h:gWt H T y F.totalDegree (idx F)
  (giy S e k) μ)
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hS:S⊆T)(hF:F≠0)(hp:Prime H)
  (hd:pderiv 3 F∉Ideal.span {H})(ha:Accessible (Ideal.span {H}))
  (hk:∀x∈S,Exact (y x) F (k x)∧0<k x∧k x≤F.totalDegree)
  (he:∀x∈S,Exact (y x) H (e x)∧0<e x∧e x≤k x):
  gjI.gj7 F H hs.aDZ 144500 144500<μ:=by
 obtain⟨n,s,v,f,R,ε,hn,hi,ℓ,B,hg,hc⟩:=h
 obtain⟨hpos,hf,hr,hh,hm,hv⟩:=hi.sound hg
 obtain⟨U,hU,hlo,hhi⟩:=giy.slice (fun x hx=>(he x hx).2.2) hn
 have hne:U.Nonempty:=card_pos.mp (Nat.cast_pos (α:=ℚ) |>.mp
  ((Nat.cast_pos.mpr hpos).trans_le (hlo.trans
   (giy.gj3 (fun x hx=>(hk x (hU hx)).2.1)
    (fun x hx=>(he x (hU hx)).2.2)))))
 have hscene:=hc U (hU.trans hS)
  (fun x hx=>(he x (hU hx)).1.afN.mpr (he x (hU hx)).2.1) e
  (fun x hx=>(he x (hU hx)).1.adO)
  (sum_pos (fun x hx=>(he x (hU hx)).2.1) hne)
 have hcap:TypeCap H H.totalDegree (idx H):=⟨hp,rfl,rfl⟩
 have ht:gjI.git B H F H.totalDegree (idx H) ℓ U y e k f R:=
  ⟨hcap.model hg.toRoom,ha,hd,hg.pos,hf,hr,hscene,
   fun x hx=>(hk x (hU hx)).1,fun x hx=>(hk x (hU hx)).2.1⟩
 exact ht.cfa hs le_rfl ((hU.trans hS).trans hT) hF hm hpos hlo hhi
  (fun x hx=>(hk x (hU hx)).2.2) hh hv
def hC6(I:Finset (Poly E))(T:Finset J)(y:J→ Coord→E)
  (m:Poly E→ℚ):Prop:=
 let F:= ∏H∈I,H
 ∃μ:Poly E→ℕ,
  dLX 144500 63000 F.totalDegree (idx F) 0 0 0 + ∑H∈I,μ H≤gjs ∧
  ∀H∈I,gWt H T y F.totalDegree (idx F) (m H) (μ H)
def gWq(T:Finset J)(y:J→ Coord→E)(H:Poly E):Finset J:=
 T.filter fun x=>eval (y x) H=0
theorem aCO.hC5[Infinite E]
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(h₁:∀H∈I,Prime H)(h₂:(↑I:Set (Poly E)).Pairwise IsRelPrime)
  (hd:∀H∈I,pderiv 3 H≠0)(ha:∀H∈I,Accessible (Ideal.span {H}))
  (hb:0<(∏H∈I,H).totalDegree)(hu:0< idx (∏H∈I,H))
  (hv:∀x∈T,eval (y x) (∏H∈I,H)=0)
  (pay:∀m:Poly E→ℚ,(∀H∈I,0≤ m H∧m H≤(gWq T y H).card) →
   (∑H∈I,m H)=(T.card:ℚ)→hC6 I T y m):False:=by
 let F:= ∏H∈I,H
 have nz:∀H∈I,H≠0:=fun H hH=>(h₁ H hH).ne_zero
 have hn:F≠0:=prod_ne_zero_iff.mpr nz
 have hex (H:Poly E) (x:J):∃n,H∈I→Exact (y x) H n:=by
  by_cases hi:H∈I
  · obtain⟨n,he⟩:=Exact.aAQ (y x) (nz H hi)
    exact⟨n,fun _=>he⟩
  exact⟨0,fun hH=>(hi hH).elim⟩
 choose e he using hex
 let k:=fun x=> ∑H∈I,e H x
 let S:=fun H=>T.filter fun x=>0<e H x
 let m:=fun H=>giy (S H) (e H) k
 obtain⟨hk,hle,hsum⟩:=gkt (e:=e) (fun H hH x _=>he H x hH) hv
 have sub (H:Poly E):S H⊆T:=filter_subset _ _
 have aay (H) (hH:H∈I):0≤ m H∧m H≤(gWq T y H).card:=by
  have eq:gWq T y H=S H:=by
   exact filter_congr fun x _=>(he H x hH).afN
  rw[eq]
  exact⟨sum_nonneg (fun _ _=>by positivity),
   giy.gj3 (fun x hx=>(hk x (sub H hx)).2.1)
    (fun x hx=>hle H hH x (sub H hx))⟩
 obtain⟨μ,hpay,hc⟩:=pay m aay hsum
 have hr:=hs.gj2 nz h₂ hb
 have dGy (H) (hH:H∈I):gjI.gj7 F H hs.aDZ 144500 144500≤μ H:=
  ((hc H hH).project hs hT (sub H) hn (h₁ H hH) (gj1 h₁ h₂ hd hH) (ha H hH)
   (fun x hx=>hk x (sub H hx))
   (fun x hx=>⟨he H x hH,(mem_filter.mp hx).2,hle H hH x (sub H hx)⟩)).le
 rw[gj4 hb hu] at hpay
 have hq:=(Nat.cast_le (α:=ℚ)).mpr hpay
 rw[Nat.cast_add,Nat.cast_sum] at hq
 exact gjI.amB.not_ge (hr.trans ((add_le_add le_rfl (sum_le_sum dGy)).trans hq))
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{ℓ N:ℕ}{f R ε μ σ:ℚ}{k:J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}{I:Finset (MvPolynomial Coord E)}
variable{L:Finset (MvPolynomial Coord E)}
theorem gWn(hV:V≤flat.frame E a w)
  (h₁:∀H∈I,H≠0)(h₂:(↑I:Set (MvPolynomial Coord E)).Pairwise IsRelPrime)
  (hb:0<(∏H∈I,H).totalDegree)(j:ℕ):
  let F:= ∏H∈I,H
  finrank E V≤finrank E (extract (F^j) V) +
   ∑H∈I, ∑i∈range (min j (a/F.totalDegree+1)),
    Box.aBu (Ideal.span {H}) (extract (F^i) V):=by
 let F:= ∏H∈I,H
 let q:=min j (a/F.totalDegree+1)
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 have he:=aDm hV hF (one_ne_zero (α:=MvPolynomial Coord E)) (fun _ _=>one_dvd _) q
 have clean (i:ℕ):(1:MvPolynomial Coord E)*F^i=F^i:=one_mul _
 rw[clean q] at he
 simp only[clean] at he
 have hr:finrank E (extract (F^q) V)≤finrank E (extract (F^j) V):=by
  by_cases hj:j≤a/F.totalDegree+1
  · rw[show q=j from min_eq_left hj]
  have ho:a<q*F.totalDegree:=(Nat.div_lt_iff_lt_mul hb).mp
   (by change a/F.totalDegree<q;rw[show q=a/F.totalDegree+1 from min_eq_right (by omega)];omega)
  have hk:=(Envelope.aDF hV (pow_ne_zero q hF)
   (aDH hF q).ge (aDv hF q).ge).rank
  rw[aDc,if_neg (fun h=>ho.not_ge h.1)] at hk
  exact hk.trans (Nat.zero_le _)
 dsimp only
 rw[←he,add_comm,sum_comm]
 refine Nat.add_le_add hr (sum_le_sum ?_)
 intro i _
 letI:=Submodule.finiteDimensional_of_le (aDi (pow_ne_zero i hF) hV)
 exact gkx h₂
theorem gWm(hV:V≤flat.frame E a w)
  (hD:D≠0)(hF:F≠0)(j i:ℕ):
  Envelope (extract (F^i) (extract (D^j) V)) a w
   (j*D.totalDegree+i*F.totalDegree) (j*idx D+i*idx F):=by
 rw[aDj]
 have hd:=pow_ne_zero j hD
 have hf:=pow_ne_zero i hF
 refine Envelope.aDF hV (mul_ne_zero hd hf) ?_ ?_
 · rw[totalDegree_mul_of_isDomain hd hf,aDH hD,aDH hF]
 change _≤weightedTotalDegree Fin.val (D^j*F^i)
 rw[aia _ hd hf,←idx,←idx,aDv hD,aDv hF]
theorem aCO.gWo(h:aCO T y a w N P σ)
  (h₁:∀H∈I,H≠0)(h₂:(↑I:Set (MvPolynomial Coord E)).Pairwise IsRelPrime)
  (hb:0<(∏H∈I,H).totalDegree)
  (g₁:∀H∈L,H≠0)(g₂:(↑L:Set (MvPolynomial Coord E)).Pairwise IsRelPrime)
  (gr:0<(∏H∈L,H).totalDegree):
  let F:= ∏H∈I,H
  let D:= ∏H∈L,H
  σ≤aDE a w F.totalDegree (idx F) D.totalDegree (idx D) 0 N +
   (∑H∈I,giw F H (fun j=>extract (D^(j+1)) (h.aDZ j)) a N) +
   ∑H∈L,giw D H h.aDZ a N:=by
 let F:= ∏H∈I,H
 let D:= ∏H∈L,H
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 have hD:D≠0:=prod_ne_zero_iff.mpr g₁
 dsimp only
 refine h.lower.trans ?_
 unfold aDE giw
 rw[sum_comm (s:=I),sum_comm (s:=L),Nat.cast_sum,Nat.cast_sum,←sum_add_distrib,←sum_add_distrib]
 apply sum_le_sum
 intro j hj
 have hcap:=(h.proper j (mem_range.mp hj)).cap
 have left:=gWn hcap g₁ g₂ gr (j+1)
 have right:=gWn (aDi (pow_ne_zero (j+1) hD) hcap) h₁ h₂ hb (j+1)
 have adu:=(gWm hcap hD hF (j+1) (j+1)).rank
 dsimp only at left right
 have hq:=(Nat.cast_le (α:=ℚ)).mpr
  (left.trans (Nat.add_le_add_right (right.trans (Nat.add_le_add_right adu _)) _))
 simpa only[aDR,Nat.sub_zero,Nat.cast_add,Nat.cast_sum] using hq
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{ℓ N:ℕ}{f R ε μ σ:ℚ}{k:J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}{I:Finset (MvPolynomial Coord E)}
theorem git.shift[Infinite E](h:git B H F b u ℓ S y e k f R)
  (hm:gis B b u ℓ a w n f R (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hn:giy S e k≤n)(hF:F≠0)(hV:aCN T y a w j V)
  (hS:S⊆T)(hD:D≠0)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(aD7 B ℓ b u)^2*Box.aBu (Ideal.span {H})
   (extract (F^i) (extract (D^j) V)) ≤
   aqf (charge B ℓ b u (a+3) (w+3)+ε-i*charge B ℓ b u F.totalDegree (idx F) -
    j*charge B ℓ b u D.totalDegree (idx D) -
    (720/f)*((∑x∈S,(j-i*k x)*e x:ℕ):ℚ)):=by
 have hh:=gWm hV.cap hD hF j i
 by_cases h₀:extract (F^i) (extract (D^j) V)= ⊥
 · rw[h₀,Box.aBu,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact aDa _
 have hv (G) (hG:G∈extract (F^i) (extract (D^j) V)) (x) (hx:x∈S):
   G∈afE (y x) (j-i*k x):=by
  have ht:=((Exact.absent (hd x hx)).pow j).divide
   (hV.adO _ (aDC.mp (aDC.mp hG)) _ (hS hx))
  rw[mul_zero,Nat.sub_zero] at ht
  exact((h.orders x hx).pow i).divide ht
 have hr:=h.bound hm hn (Nat.sub_le ..) (Nat.sub_le ..) hh.frame (v:=fun x=>j-i*k x) hv
 refine hr.trans (aC9 (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 have eq:=aCZ B ℓ b u (j*D.totalDegree+i*F.totalDegree) (j*idx D+i*idx F)
  (a-(j*D.totalDegree+i*F.totalDegree)+3) (w-(j*idx D+i*idx F)+3)
 rw[←add_assoc,←add_assoc,Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,
  aCZ B ℓ b u (j*D.totalDegree),charge_mul,charge_mul] at eq
 linarith only[eq]
theorem git.gj5[Infinite E](h:git B H F b u ℓ S y e k f R)
  (hs:aCO T y a w N P σ)(hn:N≤144500)(hS:S⊆T)
  (hD:D≠0)(hd:∀x∈S,eval (y x) D≠0)
  (hF:F≠0)(hm:gis B b u ℓ a w (n+1) f R
   (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hpos:0<n)(hlo:n≤giy S e k)(hhi:giy S e k≤(n+1:ℕ))
  (hp:0<F.totalDegree)(hc:∀x∈S,k x≤ m)(hh:0<aD7 B ℓ b u)
  (hv:Valid (aD7 B ℓ b u) (charge B ℓ b u F.totalDegree (idx F))
   (charge B ℓ b u D.totalDegree (idx D)) (charge B ℓ b u (a+3) (w+3)+ε) (density f n)
   (a/(D.totalDegree+F.totalDegree)+1) m 0 (charge B ℓ b u F.totalDegree (idx F)) μ):
  giw F H (fun j=>extract (D^(j+1)) (hs.aDZ j)) a N<μ:=by
 obtain⟨den,Q,hQ⟩:=gix (e:=e) h.positive
 have h₀:0<giy S e k:=lt_of_lt_of_le (Nat.cast_pos.mpr hpos) hlo
 have h₁:=hv Q (fun x=>k x.1) (hQ.nonempty h₀)
  (fun x hx=>⟨h.positive _ (hQ.mem x hx),hc _ (hQ.mem x hx)⟩)
  (hQ.budget h.agx hlo (aC2 h.model.agE _ _ _ _ _) h.singular)
 rw[zero_add] at h₁
 refine lt_of_le_of_lt ?_ h₁
 unfold aDx
 refine le_trans ?_ (aEd
  (aDy (aD7 B ℓ b u) (charge B ℓ b u F.totalDegree (idx F)) (charge B ℓ b u D.totalDegree (idx D))
   (charge B ℓ b u (a+3) (w+3)+ε) (density f n) Q (fun x=>k x.1))
  (fun _ _=>aDY ..) N (a/(D.totalDegree+F.totalDegree)+1) hn)
 unfold giw
 refine sum_le_sum fun j hj=> ?_
 let r:=a/(D.totalDegree+F.totalDegree)+1
 have he:min (j+1) r≤ min (j+1) (a/F.totalDegree+1):=
  min_le_min_left _ (Nat.add_le_add_right
   (Nat.div_le_div_left (Nat.le_add_left _ _) hp) _)
 have hsub:range (min (j+1) r)⊆range (min (j+1) (a/F.totalDegree+1)):=
  range_mono he
 let g (i:ℕ):ℚ:=Box.aBu (Ideal.span {H})
  (extract (F^i) (extract (D^(j+1)) (hs.aDZ j)))
 have hz (i) (hi:i∈range (min (j+1) (a/F.totalDegree+1)))
   (hi':i∉range (min (j+1) r)):g i=0:=by
  have h₁:=mem_range.mp hi
  have h₂:¬ i< min (j+1) r:=fun h=>hi' (mem_range.mpr h)
  have hx:a/(D.totalDegree+F.totalDegree)< i:=by unfold r at h₂;omega
  have hy:=(Nat.div_lt_iff_lt_mul (by omega:0<D.totalDegree+F.totalDegree)).mp hx
  rw[Nat.mul_add] at hy
  have hb:extract (F^i) (extract (D^(j+1)) (hs.aDZ j))= ⊥ := by
   by_contra hn'
   have hf:=((gWm (hs.proper j (mem_range.mp hj)).cap hD hF (j+1) i).fit hn').1
   have hw:=Nat.mul_le_mul_right D.totalDegree (show i≤j+1 by omega)
   omega
  unfold g
  rw[hb,Box.aBu,Submodule.map_bot,finrank_bot,Nat.cast_zero]
 rw[←sum_subset hsub hz]
 unfold g
 refine sum_le_sum fun i _=> ?_
 unfold aDy aDU
 rw[le_div_iff₀ (by positivity),mul_comm]
 refine(h.shift hm hhi hF (hs.proper _ (mem_range.mp hj)) hS hD hd i).trans ?_
 exact aC9 (sub_le_sub le_rfl (hQ.cost h.agx hlo h₀ i (j+1)))
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{ℓ N:ℕ}{f R ε μ σ:ℚ}{k:J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}{I:Finset (MvPolynomial Coord E)}
variable{L:Finset (MvPolynomial Coord E)}
namespace gjI
theorem git.gj5[Infinite E](h:git B H F b u ℓ S y e k f R)
  (hs:aCO T y a w N P σ)(hn:N≤144500)(hS:S⊆T)
  (hD:D≠0)(hd:∀x∈S,eval (y x) D≠0)
  (hF:F≠0)(hm:gis B b u ℓ a w (n+1) f R
   (charge B ℓ b u F.totalDegree (idx F)) ε)
  (hpos:0<n)(hlo:n≤giy S e k)(hhi:giy S e k≤(n+1:ℕ))
  (hp:0<F.totalDegree)(hc:∀x∈S,k x≤ m)(hh:0<aD7 B ℓ b u)
  (hv:Valid (aD7 B ℓ b u) (charge B ℓ b u F.totalDegree (idx F))
   (charge B ℓ b u D.totalDegree (idx D)) (charge B ℓ b u (a+3) (w+3)+ε) (density f n)
   (a/(D.totalDegree+F.totalDegree)+1) m 0 (charge B ℓ b u F.totalDegree (idx F)) μ):
  gj7 F H (fun j=>extract (D^(j+1)) (hs.aDZ j)) a N<μ:=by
 rw[gj7,div_lt_iff₀ gj8,mul_comm μ gjI.scale]
 exact h.real.gj5 hs hn hS hD hd hF
  (aba hm (aC2 h.model.agE _ _ _ _ _) h.agx h.rate)
  hpos hlo hhi hp hc hh (a9j hv)
end gjI
theorem aCO.gka(h:aCO T y a w N P σ)
  (h₁:∀H∈I,H≠0)(h₂:(↑I:Set (MvPolynomial Coord E)).Pairwise IsRelPrime)
  (hb:0<(∏H∈I,H).totalDegree)
  (g₁:∀H∈L,H≠0)(g₂:(↑L:Set (MvPolynomial Coord E)).Pairwise IsRelPrime)
  (gr:0<(∏H∈L,H).totalDegree):
  let F:= ∏H∈I,H
  let D:= ∏H∈L,H
  σ/gjI.scale≤aDE a w F.totalDegree (idx F) D.totalDegree (idx D) 0 N +
   (∑H∈I,gjI.gj7 F H (fun j=>extract (D^(j+1)) (h.aDZ j)) a N) +
   ∑H∈L,gjI.gj7 D H h.aDZ a N:=by
 have hh:=h.gWo h₁ h₂ hb g₁ g₂ gr
 dsimp only at hh ⊢
 unfold gjI.gj7
 rw[←sum_div,←sum_div]
 refine(div_le_div_of_nonneg_right hh gjI.gj8.le).trans ?_
 rw[add_div,add_div]
 exact add_le_add_left (add_le_add_left (div_le_self (Nat.cast_nonneg _) gjI.ne1) _) _
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset adI.Entry
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{x:ℚ}
variable{bs:List gw9}
variable{R μ β ι:ℕ}
def gWk(μ h k c z d f n:ℕ):=
 let b:=aRy h z (k+c) f (c*f+d) n
 b+2≤μ∧aR9 b (aR7 h z (k+c) n) (gxc μ b k d f) (c*f+d) d
instance:Decidable (gWk μ h k c z d f n):=by
 unfold gWk;dsimp only;infer_instance
theorem gWk.sound(hg:gWk μ h k c z d f n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  gjI.Valid h k c z ((d:ℚ)/f) n m 0 k μ:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=aRz hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (aR8 hh (show 0<k+c by omega) z n)
  (aDJ (by positivity) z h n) hb
 rw[aRu hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 have hs:=gxd hd hf ha hb k
 rw[Nat.cast_zero] at hs
 intro J
 exact(gjI.aCW (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m).valid hr hs
def gWl(b u β ι r t n s v f R μ ε:ℕ):=
 let k:=gjO v b u s β ι
 let y:=gjO v b u s 144503 63003
 let h:=gjN v b u s
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 0<n∧0<v∧33*v≤ s∧0<f∧0<R∧0<ε∧0<h∧0<k ∧
  R*y*p*min (6*(720*(n+1))+3*k*f) (12*(720*(n+1))+k*f)≤ε^2*f*(q*6*f) ∧
  gWk μ h k (gjO v b u s r t) (y+ε) (720*n) f (144500/(r+β)+1)
instance:Decidable (gWl b u β ι r t n s v f R μ ε):=by
 unfold gWl;dsimp only;infer_instance
theorem gWl.sound{B:Box (Fin 4)}(h:gWl b u β ι r t n s v f R μ ε)
  (hg:gjP v B b u l s):
  0<n∧0<(f:ℚ)∧0<(R:ℚ)∧0<aD7 B l b u ∧
  gis B b u l 144500 63000 (n+1) f R (charge B l b u β ι) ε ∧
  gjI.Valid (aD7 B l b u) (charge B l b u β ι)
   (charge B l b u r t) (charge B l b u (144500+3) (63000+3)+ε) (density f n)
   (144500/(r+β)+1) β 0 (charge B l b u β ι) μ:=by
 obtain⟨hn,hv,hs,hf,hr,he,hh,hk,hm,hc⟩:=h
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤p*s:=by
  dsimp[q,p]
  exact(show 144503*20*(s*v)=144503*20*v*s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤p*v:=by
  rw[show 63003*q=63003*s*v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ht:0≤(p:ℚ)/q:=by positivity
 refine⟨hn,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq,←gjR hs]
   exact Nat.cast_pos.mpr hh
 · refine⟨Nat.cast_pos.mpr he,(p:ℚ)/q,ht,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (aRS hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((p:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact aSs hq h₂
   rw[hg.aDD,hg.aDD,←gjS hs,←gjS hs]
   exact gjQ hf hq hm
 rw[hg.volume_eq,hg.aDD,hg.aDD,hg.aDD,←gjR hs,←gjS hs,←gjS hs,
  ←gjS hs,aRF]
 have h₀:gjI.Valid (gjN v b u s) (gjO v b u s β ι) (gjO v b u s r t)
   (↑(gjO v b u s 144503 63003+ε:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (144500/(r+β)+1) β 0 (gjO v b u s β ι) μ:=
  hc.sound hh hk (Nat.mul_pos (by decide) hn) hf β
 rw[Nat.cast_add] at h₀
 intro J
 exact h₀
end aaa.aaq
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae aaq
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E]
 {H F D:Poly E}{I L:Finset (Poly E)}
 {β ι r t n μ:ℕ}{m:ℚ}{T T₀ S:Finset J}
 {y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}
def gWs(H:Poly E)(T:Finset J)(y:J→ Coord→E)
  (β ι r t:ℕ)(m:ℚ)(μ:ℕ):Prop:=
 ∃n s v f R ε:ℕ,(n:ℚ)≤ m ∧
  gWl H.totalDegree (idx H) β ι r t n s v f R μ ε∧gWp H T y s v f R
theorem gWs.project[Infinite E](h:gWs H T y F.totalDegree (idx F) D.totalDegree (idx D)
  (giy S e k) μ)
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hS:S⊆T)(hF:F≠0)(hD:D≠0)(hp:Prime H)
  (hb:0<F.totalDegree)(hz:∀x∈S,eval (y x) D≠0)
  (hd:pderiv 3 F∉Ideal.span {H})(ha:Accessible (Ideal.span {H}))
  (hk:∀x∈S,Exact (y x) F (k x)∧0<k x∧k x≤F.totalDegree)
  (he:∀x∈S,Exact (y x) H (e x)∧0<e x∧e x≤k x):
  gjI.gj7 F H (fun j=>extract (D^(j+1)) (hs.aDZ j)) 144500 144500<μ:=by
 obtain⟨n,s,v,f,R,ε,hn,hi,ℓ,B,hg,hc⟩:=h
 obtain⟨hpos,hf,hr,hh,hm,hv⟩:=hi.sound hg
 obtain⟨U,hU,hlo,hhi⟩:=giy.slice (fun x hx=>(he x hx).2.2) hn
 have hne:U.Nonempty:=card_pos.mp (Nat.cast_pos (α:=ℚ) |>.mp
  ((Nat.cast_pos.mpr hpos).trans_le (hlo.trans
   (giy.gj3 (fun x hx=>(hk x (hU hx)).2.1)
    (fun x hx=>(he x (hU hx)).2.2)))))
 have hscene:=hc U (hU.trans hS)
  (fun x hx=>(he x (hU hx)).1.afN.mpr (he x (hU hx)).2.1) e
  (fun x hx=>(he x (hU hx)).1.adO)
  (sum_pos (fun x hx=>(he x (hU hx)).2.1) hne)
 have hcap:TypeCap H H.totalDegree (idx H):=⟨hp,rfl,rfl⟩
 have ht:gjI.git B H F H.totalDegree (idx H) ℓ U y e k f R:=
  ⟨hcap.model hg.toRoom,ha,hd,hg.pos,hf,hr,hscene,
   fun x hx=>(hk x (hU hx)).1,fun x hx=>(hk x (hU hx)).2.1⟩
 exact ht.gj5 hs le_rfl ((hU.trans hS).trans hT) hD (fun x hx=>hz x (hU hx)) hF hm hpos hlo hhi hb
  (fun x hx=>(hk x (hU hx)).2.2) hh hv
/-- The effective number of labels assigned to any group of factors
cannot exceed the number of labels where their product vanishes. -/
structure gjX(I:Finset (Poly E)) (T:Finset J) (y:J→ Coord→E)
  (m:Poly E→ℚ):Prop where
 aay:∀H∈I,0≤ m H∧m H≤(gWq T y H).card
 total:(∑H∈I,m H)=(T.card:ℚ)
 part:∀L⊆I,(∑H∈L,m H)≤(gWq T y (∏H∈L,H)).card
theorem gWr.part{z:Poly E→J→ℕ}
  (he:∀H∈I,∀x∈T,Exact (y x) H (z H x))
  (hk:∀x∈T,0 < ∑H∈I,z H x)(hL:L⊆I):
  (∑H∈L,giy (T.filter fun x=>0<z H x) (z H) (fun x=> ∑G∈I,z G x))
   ≤ (gWq T y (∏H∈L,H)).card:=by
 let k x:= ∑H∈I,z H x
 have hz (H):giy (T.filter fun x=>0<z H x) (z H) k =
   ∑x∈T,(z H x:ℚ)/k x:=by
  refine sum_subset (filter_subset _ _) fun x hx hn=> ?_
  have hw:=Nat.eq_zero_of_not_pos (fun hp=>hn (mem_filter.mpr ⟨hx,hp⟩))
  simp only[hw,Nat.cast_zero,zero_div]
 change (∑H∈L,giy (T.filter fun x=>0<z H x) (z H) k)≤_
 simp_rw [hz]
 rw[sum_comm]
 have heq:((gWq T y (∏H∈L,H)).card:ℚ) =
   ∑x∈T,if eval (y x) (∏H∈L,H)=0 then (1:ℚ) else 0:=by
  rw[←sum_filter]
  simp[gWq]
 rw[heq]
 apply sum_le_sum
 intro x hx
 rw[←sum_div,←Nat.cast_sum]
 have hv:=gks (I:=L) (u:=fun H=>z H x)
  (fun H hH=>he H (hL hH) x hx)
 split
 · rw[div_le_iff₀ (Nat.cast_pos.mpr (hk x hx)),one_mul]
   exact Nat.cast_le.mpr (sum_le_sum_of_subset_of_nonneg hL (fun _ _ _=>Nat.zero_le _))
 · rename_i hh
   have h₀:=Nat.eq_zero_of_not_pos (fun hp=>hh (hv.afN.mpr hp))
   rw[h₀,Nat.cast_zero,zero_div]
structure gjW(I:Finset (Poly E)):Prop where
 prime:∀H∈I,Prime H
 pair:(↑I:Set (Poly E)).Pairwise IsRelPrime
 agt:∀H∈I,pderiv 3 H≠0
 aeX:∀H∈I,Accessible (Ideal.span {H})
 degree:0<(∏H∈I,H).totalDegree
 index:0< idx (∏H∈I,H)
theorem gjW.orders(h:gjW I)
  (hv:∀x∈T,eval (y x) (∏H∈I,H)=0):
  ∃(k:J→ℕ) (e:Poly E→J→ℕ) (S:Poly E→Finset J),
   gjX I T y (fun H=>giy (S H) (e H) k) ∧
   (∀x∈T,Exact (y x) (∏H∈I,H) (k x)∧0<k x∧k x≤(∏H∈I,H).totalDegree) ∧
   (∀H∈I,S H⊆T∧ ∀x∈S H,Exact (y x) H (e H x)∧0<e H x∧e H x≤k x):=by
 have hex (H:Poly E) (x:J):∃n,H∈I→Exact (y x) H n:=by
  by_cases hi:H∈I
  · obtain⟨n,he⟩:=Exact.aAQ (y x) (h.prime H hi).ne_zero
    exact⟨n,fun _=>he⟩
  exact⟨0,fun hH=>(hi hH).elim⟩
 choose e he using hex
 let k:=fun x=> ∑H∈I,e H x
 let S:=fun H=>T.filter fun x=>0<e H x
 let m:=fun H=>giy (S H) (e H) k
 obtain⟨hk,hle,hsum⟩:=gkt (e:=e) (fun H hH x _=>he H x hH) hv
 have sub (H:Poly E):S H⊆T:=filter_subset _ _
 have aay (H) (hH:H∈I):0≤ m H∧m H≤(gWq T y H).card:=by
  have eq:gWq T y H=S H:=by
   exact filter_congr fun x _=>(he H x hH).afN
  rw[eq]
  exact⟨sum_nonneg (fun _ _=>by positivity),
   giy.gj3 (fun x hx=>(hk x (sub H hx)).2.1)
    (fun x hx=>hle H hH x (sub H hx))⟩
 refine⟨k,e,S,⟨aay,hsum,?_⟩,hk,?_⟩
 · intro L hL
   exact gWr.part (fun H hH x _=>he H x hH)
    (fun x hx=>(hk x hx).2.1) hL
 · exact fun H hH=>⟨sub H,fun x hx=>
    ⟨he H x hH,(mem_filter.mp hx).2,hle H hH x (sub H hx)⟩⟩
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae aaq
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E]
 {H F D:Poly E}{I L:Finset (Poly E)}
 {β ι r t n μ:ℕ}{m:ℚ}{T T₀ S:Finset J}
 {y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}{U:Finset J}
/-- First remove the factors L to the full order j. Then use the order
filtration of the product of I on what remains. The order j contribution
of L is priced at its own ranks and credited to every subsequent cell. -/
def gWu(L I:Finset (Poly E))(T:Finset J)(y:J→ Coord→E)
  (p m:Poly E→ℚ):Prop:=
 let D:= ∏H∈L,H
 let F:= ∏H∈I,H
 ∃μ ν:Poly E→ℕ,
  dLX 144500 63000 F.totalDegree (idx F) D.totalDegree (idx D) 0 +
    (∑H∈I,ν H) + ∑H∈L,μ H≤gjs ∧
  (∀H∈L,gWt H T y D.totalDegree (idx D) (p H) (μ H)) ∧
  (∀H∈I,gWs H T y F.totalDegree (idx F) D.totalDegree (idx D) (m H) (ν H))
end aaa.aeP
end
end
end
