import ProximityPrize.SubmissionLower.FixedPriorUnion19
import ProximityPrize.SubmissionLower.Scalar029
import ProximityPrize.SubmissionLower.DoubleRowThree
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
noncomputable section
namespace aaa.adI.tKn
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
theorem bgj(hy:y≤23600)(hr:24847≤r)(hr':r≤45000)(hj:j<y):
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
 if i<1902 then 20814 else
 if i<3920 then 18852 else
 if i<6082 then 16758 else
 if i<8433 then 14496 else
 if i<11047 then 12004 else
 if i<14065 then 9165 else 5674
theorem bfZ(i:ℕ):bfY i≤23600:=by
 unfold bfY
 split_ifs<;>decide
theorem bf0:Antitone bfY:=by
 intro i j hij
 unfold bfY
 split_ifs<;>omega
def bgg(i:ℕ):= ∑j∈range (bfY i),aaP (bfY i) ((24847+i:ℕ):ℤ) j
theorem bmf(a n y:ℕ)(ok:∀i<n,bfY (a+i)=y):
  72*(∑i∈range (a+n),bgg i) =
   72*(∑i∈range a,bgg i)+bgf y (24847+a:ℕ) n:=by
 rw[sum_range_add,mul_add, ←bgk]
 refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi=> ?_))
 rw[bgg,ok i (mem_range.mp hi), ←Nat.add_assoc]
theorem amv:16*18698897990438665334≤ ∑i∈range 17857,bgg i:=by
 have step0:=bmf 0 1902 20814 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step1:=bmf 1902 2018 18852 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step2:=bmf 3920 2162 16758 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step3:=bmf 6082 2351 14496 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step4:=bmf 8433 2614 12004 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step5:=bmf 11047 3018 9165 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step6:=bmf 14065 3792 5674 (by intro i h;unfold bfY;split_ifs<;>omega)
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
  (18698897990438665334:ℤ) ≤
   ∑i∈range 17857, ∑j∈range (bfY i), ∑_d∈range (j/2+1), ∑s∈range (30000-j),
    ((release (24847+i) j s:ℤ)-(aK5 (bfY i) (24847+i) j s:ℤ)):=by
 have hh:=amv
 unfold bgg at hh
 have h:=sum_le_sum (s:=range 17857) (fun i hi=>
  sum_le_sum (s:=range (bfY i)) (fun j hj=>bgj (r:=24847+i) (bfZ i)
   (by omega) (by rw[mem_range] at hi;omega) (mem_range.mp hj)))
 simp only[←Finset.mul_sum] at h
 exact le_of_mul_le_mul_left (hh.trans h) (by decide:(0:ℤ)<16)
end aaa.adI.tKn
end
end
section
section MidCost
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.tKn
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
@[irreducible] def bfB:=entries 148213 63000 63000
def bfR(n g:ℕ):=n≤130356∨g≤63000-bfY (148213-n)
@[irreducible] def kept:=bfB.filter fun x=>bfR x.degree (x 1+x 2+x 3)
def old(x:Shape):=ajE 63000 63000 110060 x
def bfX(x:Shape):=
 if x.degree≤130356 then old x else
 max (old x) (110060-(x 0+3*(63000-bfY (148213-x.degree)-(x 1+x 2+x 3))))
def aKV(x:Shape):=if x∈kept then bfX x else 0
def diff(x:Shape):ℤ:=(old x:ℤ)-(aKV x:ℤ)
theorem bfO(x:Shape):110060-(x 0+3*(63000-ord x))≤old x:=by
 rw[ad8,old,ajE,asd.fee,asd.auT,asd.aaK,asd.limit]
 exact Nat.sub_le_sub_left (Nat.add_le_add_left
  (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _
abbrev Tag:=Σ _i:ℕ,Σ _j:ℕ,ℕ×ℕ
@[irreducible] def bfP:Finset Tag:=
 (range 17857).sigma fun i=>(range (bfY i)).sigma fun j=>
  range (j/2+1) ×ˢ range (30000-j)
def point(i j d s:ℕ):Shape:=
 vec (85213-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint(z:Tag):=point z.1 z.2.1 z.2.2.1 z.2.2.2
def bfN(x:Shape):Tag:=
 ⟨148213-x.degree,x 2+2*x 3,x 3,63000-ord x⟩
theorem bfC:⟨i,j,d,s⟩∈bfP↔
  i<17857∧j<(bfY i)∧d<j/2+1∧s<(30000-j):=by
 unfold bfP
 simp only[mem_sigma,mem_product,mem_range]
theorem bf3(hi:i<17857)(hj:j<(bfY i))(hd:d<j/2+1)
  (hs:s<(30000-j)):
  (point i j d s).degree=148213-i∧ord (point i j d s)=63000-s ∧
  point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j:=by
 have hn:=bfZ i
 rw[adW,ad8]
 change 85213-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=148213-i ∧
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
 change (⟨148213-(148213-i),j-2*d+2*d,d,63000-(63000-s)⟩:Tag)=_
 rw[show 148213-(148213-i)=i by omega,show j-2*d+2*d=j by omega,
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
theorem covered(hx:x∈bfB)(ht:130356<x.degree)
  (hj:x 2+2*x 3<bfY (148213-x.degree))(hs:63000-ord x<30000-(x 2+2*x 3)):
  x∈bfP.image toPoint:=by
 have hn:=bfZ (148213-x.degree)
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
 have hw:=(entry.mp (show x∈entries 148213 63000 63000 by rwa[bfB] at hx)).2.1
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
   have hn:=bfZ (148213-x.degree)
   unfold bfR at hg
   have he:=adW x
   simp only[ad8] at h ho hw
   by_cases hj:x 2+2*x 3<bfY (148213-x.degree)
   · have hs:30000-(x 2+2*x 3)≤63000-(x 1+2*x 2+3*x 3):=le_of_not_gt (h hj)
     omega
   omega
 omega
theorem bf2(hi:i<17857)(hj:j<(bfY i))(hd:d<j/2+1)
  (hs:s<(30000-j)):
  (release (24847+i) j s:ℤ)-(aK5 (bfY i) (24847+i) j s:ℤ)≤diff (point i j d s):=by
 obtain⟨ha,hw,hg⟩:=bf3 hi hj hd hs
 have ho:=bfO (point i j d s)
 rw[hw] at ho
 have hj₀:point i j d s 0=85213-i+s+j:=rfl
 rw[hj₀] at ho
 have h₀:point i j d s∈bfB:=auA
  (mem_image.mpr ⟨⟨i,j,d,s⟩,bfC.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
 have hn:=bfZ i
 have hi₀:148213-(148213-i)=i:=by omega
 have hk:point i j d s∈kept↔(bfY i)≤ s+j:=by
  rw[kept,mem_filter,bfR,ha,hg,hi₀]
  exact⟨fun h=>by omega,fun h=>⟨h₀,by omega⟩⟩
 rw[diff,aKV,release,aK5,bfX,hj₀,hg,ha,hi₀,ite_eq_right (by omega:¬148213-i≤130356)]
 by_cases h:(bfY i)≤ s+j
 · rw[ite_eq_left h,ite_eq_left (hk.mpr h)]
   omega
 rw[ite_eq_right h,ite_eq_right (mt hk.mp h)]
 omega
theorem bfJ:
  (18698897990438665334:ℤ)≤ ∑x∈bfB,diff x:=by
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
  18698897990438665334 + ∑x∈kept,bfX x≤cost 148213 63000 63000 110060:=by
 have h:=bfJ
 have hp: ∑x∈bfB,aKV x= ∑x∈kept,bfX x:=by
  have hk:kept⊆bfB:=by rw[kept];exact filter_subset _ _
  rw[←sum_subset hk (f:=aKV) (fun x _ hx=>by rw[aKV,ite_eq_right hx])]
  exact sum_congr rfl fun x hx=>by rw[aKV,ite_eq_left hx]
 rw[show cost 148213 63000 63000 110060= ∑x∈bfB,old x from by rw[bfB];rfl,←hp]
 unfold diff at h
 rw[sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
 omega
end aaa.adI.tKn
end
end MidCost
section MidBridge
noncomputable section
namespace aaa.adI.tKn
open aaa.adI.bfA (bfV skipped bf9)
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def offset (n : ℕ) := if n ≤ 130356 then 0 else n-(63000-bfY (148213-n))
def tiles:=kept
theorem afH:x∈tiles↔x.degree≤148213∧ord x≤63000 ∧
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
theorem bf6(α:k)(h m:ℕ)(ha:a+b+c+d≤148213)(hw:b+2*c+3*d≤63000)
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
       have:q≤130356∨i=q-(63000-bfY (148213-q)):=by unfold i offset;split<;>omega
       unfold bfR
       rw[heq]
       omega
      have hq:q≤148213:=ha
      rw[adW,ad8]
      exact⟨show i+a+b+c+d≤148213 by omega,hw,hd,he'⟩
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
theorem bf7(α:k)(h m:ℕ)(ha:a+b+c+d≤148213)(hw:b+2*c+3*d≤63000)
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
theorem bf8(α β:k)(m:ℕ)(ha:a+b+c+d≤148213)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=bf7 α 0 m (a:=i) (by omega:i+b+c+d≤148213) hw hd
  (by
   rcases htop with hl|hg
   · exact Or.inl (by omega)
   exact Or.inr (hg.trans (Nat.sub_le_sub_left (bf0
    (show 148213-(a+b+c+d)≤148213-(i+b+c+d) by omega)) 63000)))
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
theorem bfH:collect k d n≤awu k 148213 63000 63000 d n:=by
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
  bfS d n≤Fintype.card ι*aav m+finrank k (aHu pin msg m 148213 63000 63000 d n):=by
 rw[show bfS d n=finrank k (collect k d n) from (aG6 ..).symm]
 refine(aHb (P:=fun i=>Image (pin i) m) (V:=collect k d n)
  (W:=aHu pin msg m 148213 63000 63000 d n) (fun i=>aFD (pin i) (msg i) m)
  (fun G hG he=>aGp.mpr
   ⟨bfH hG,fun i=>aFE.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (bcQ ..)).trans (bgc ..)
/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem bfL(hx:x∈tiles):charge 110060 x≤bfX x:=by
 have h:=afH.mp hx
 unfold bfR at h
 rw[charge,bfX,old,ajE]
 simp only[asd.fee,asd.auT,asd.aaK,offset]
 rw[adW] at h ⊢
 split
 · simp
 omega
theorem aln:aav 110060+18698897990438665334≤cost 148213 63000 63000 110060:=by
 rw[add_comm]
 refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx=>bfL hx)) _) ?_
 exact bfF
theorem bfI[Fintype ι](pin msg:ι→k)(d n:ℕ):
  aFJ 148213 63000 63000 d n+3*aFJ 146311 20813 20813 d n +
   3*aFJ 144293 18851 18851 d n +
   3*aFJ 142131 16757 16757 d n +
   3*aFJ 139780 14495 14495 d n +
   3*aFJ 137166 12003 12003 d n +
   3*aFJ 134148 9164 9164 d n +
   3*aFJ 130356 5673 5673 d n +
   Fintype.card ι*18698897990438665334 ≤
  3*aFJ 148213 20813 20813 d n +
   3*aFJ 146311 18851 18851 d n +
   3*aFJ 144293 16757 16757 d n +
   3*aFJ 142131 14495 14495 d n +
   3*aFJ 139780 12003 12003 d n +
   3*aFJ 137166 9164 9164 d n +
   3*aFJ 134148 5673 5673 d n +
   Fintype.card ι*cost 148213 63000 63000 110060 +
   finrank k (aHu pin msg 110060 148213 63000 63000 d n):=by
 have he:=bfK pin msg 110060 d n
 have hs:=Nat.mul_le_mul_left (Fintype.card ι) aln
 rw[Nat.mul_add] at hs
 have hl0:=bfV (by decide:63000≤146311) (by decide:146311≤148213)
  (by decide:42186+20813+1=63000) d n
 have hl1:=bfV (by decide:63000≤144293) (by decide:144293≤146311)
  (by decide:44148+18851+1=63000) d n
 have hl2:=bfV (by decide:63000≤142131) (by decide:142131≤144293)
  (by decide:46242+16757+1=63000) d n
 have hl3:=bfV (by decide:63000≤139780) (by decide:139780≤142131)
  (by decide:48504+14495+1=63000) d n
 have hl4:=bfV (by decide:63000≤137166) (by decide:137166≤139780)
  (by decide:50996+12003+1=63000) d n
 have hl5:=bfV (by decide:63000≤134148) (by decide:134148≤137166)
  (by decide:53835+9164+1=63000) d n
 have hl6:=bfV (by decide:63000≤130356) (by decide:130356≤134148)
  (by decide:57326+5673+1=63000) d n
 have hx:(∑x∈bfB \ kept,(n-d*x.degree)) +
   bfS d n=aFJ 148213 63000 63000 d n:=by
  have hk:kept⊆bfB:=by rw[kept];exact filter_subset ..
  rw[bfS,tiles,sum_sdiff hk,aFJ,bfB]
 have hu:bfB \ kept⊆skipped 148213 63000 146311 42186 ∪
   skipped 146311 63000 144293 44148 ∪
   skipped 144293 63000 142131 46242 ∪
   skipped 142131 63000 139780 48504 ∪
   skipped 139780 63000 137166 50996 ∪
   skipped 137166 63000 134148 53835 ∪
   skipped 134148 63000 130356 57326:=by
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
 have hm1:=bgb (skipped 148213 63000 146311 42186)
  (skipped 146311 63000 144293 44148) (fun x=>n-d*x.degree)
 have hm2:=bgb (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148)
  (skipped 144293 63000 142131 46242) (fun x=>n-d*x.degree)
 have hm3:=bgb (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242)
  (skipped 142131 63000 139780 48504) (fun x=>n-d*x.degree)
 have hm4:=bgb (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504)
  (skipped 139780 63000 137166 50996) (fun x=>n-d*x.degree)
 have hm5:=bgb (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504 ∪ skipped 139780 63000 137166 50996)
  (skipped 137166 63000 134148 53835) (fun x=>n-d*x.degree)
 have hm6:=bgb (skipped 148213 63000 146311 42186 ∪ skipped 146311 63000 144293 44148 ∪ skipped 144293 63000 142131 46242 ∪ skipped 142131 63000 139780 48504 ∪ skipped 139780 63000 137166 50996 ∪ skipped 137166 63000 134148 53835)
  (skipped 134148 63000 130356 57326) (fun x=>n-d*x.degree)
 omega
end aaa.adI.tKn
end
end MidBridge
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
open aaa
section
noncomputable section
open aaa
namespace ce2.adI.be3
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aaa.aeP (aB4)
open aaa.aae
open ce2.aeP ce2.Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Above the base degrees retain a nonincreasing cap on the last three exponents.
At a fixed degree this is equivalent to reserving a minimum first exponent.
This condition is preserved under translations in the first variable. -/
def hM3(n:ℕ):=
 if n≤87 then 37 else if n≤89 then 35 else if n≤91 then 33 else if n≤93 then 31 else if n≤95 then 29 else if n≤97 then 27 else 25
theorem hM4:Antitone hM3:=by
 intro i j hij
 unfold hM3
 split_ifs<;>omega
def offset (n : ℕ) := if n ≤ 85 then 0 else n-hM3 n
def bfR(n g:ℕ):Prop:=n≤85∨g≤hM3 n
instance:Decidable (bfR n m):=by unfold bfR;infer_instance
def tiles:=(entries 99 40 11).filter
 (fun x=>x 2+x 3≤17∧bfR x.degree (x 1+x 2+x 3))
theorem afH:x∈tiles↔x.degree≤99∧ord x≤40 ∧
  x 3≤11∧x 2+x 3≤17∧bfR x.degree (x 1+x 2+x 3):=by
 rw[tiles,mem_filter,entry]
 tauto
def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 aaa.asd.bg6.fee 40 11 17 (m-i) (x 0-i) (x 1) (x 2) (x 3)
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
theorem bf6(α:k)(h m:ℕ)(ha:a+b+c+d≤99)(hw:b+2*c+3*d≤40)
  (hd:d≤11)(hc:c+d≤17)(htop:bfR (a+b+c+d) (b+c+d)):project α m ((aHr α).raw h a b c d)∈targets α m:=by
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
 have hs:∀h a b c d,b+2*c+3*d≤40→d≤11→c+d≤17 →
   h<aaa.asd.bg6.fee 40 11 17 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (aGX ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine bfT (x:=vec (i+a) b c d) (afH.mpr ?_) ?_ α
    · have he':bfR (i+a+b+c+d) (b+c+d):=by
       have:q≤85∨i=q-hM3 q:=by unfold i offset;split<;>omega
       unfold bfR
       rw[heq]
       omega
      have hq:q≤99:=ha
      rw[adW,ad8]
      exact⟨show i+a+b+c+d≤99 by omega,hw,hd,hc,he'⟩
    rw[charge,adW]
    change h<aaa.asd.bg6.fee 40 11 17 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=aaa.asd.bg6.reduce (h:=h) (a:=a-i) (adO α) hz hs hw hd hc
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (aGX ..)] at hh
theorem bf7(α:k)(h m:ℕ)(ha:a+b+c+d≤99)(hw:b+2*c+3*d≤40)
  (hd:d≤11)(hc:c+d≤17)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(aHr α).raw h a b c d)∈targets α m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (bf6 α h m ha hw hd hc htop)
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
theorem bf8(α β:k)(m:ℕ)(ha:a+b+c+d≤99)(hw:b+2*c+3*d≤40)
  (hd:d≤11)(hc:c+d≤17)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=bf7 α 0 m (a:=i) (by omega:i+b+c+d≤99) hw hd hc
  (by
   rcases htop with hl|hg
   · exact Or.inl (by omega)
   exact Or.inr (hg.trans (hM4 (by omega))))
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[aHr,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem bfW(α β:k)(m:ℕ)(hx:x∈tiles)(P:Polynomial k):
  aFD α β m (monomial x P)∈targets α m:=by
 obtain⟨ha,hw,hl,hc,htop⟩:=afH.mp hx
 rw[adW] at ha
 rw[ad8] at hw
 rw[adW] at htop
 change project α m (aHn α β (monomial x P))∈_
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val]
 have ht:=bf8 α β m ha hw hl hc htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
variable{ι:Type}{pin msg:ι→k}
def tKi(d n:ℕ)(x:Shape):=
 n-d*x.degree
def collect(k:Type)[Field k](d n:ℕ):=
 aG5 k tiles (tKi d n)
def bfS(d n:ℕ):= ∑x∈tiles,tKi d n x
instance bfG:Module.Finite k (collect k d n):=aaa.adI.aHg
theorem bfH:collect k d n≤awu k 99 40 11 d n:=by
 intro F hF
 apply aG7.mpr
 intro x hx
 obtain⟨ha,hb⟩:=aG7.mp hF x hx
 refine⟨(mem_filter.mp ha).1,?_⟩
 exact hb
theorem bcQ(α β:k)(m d n:ℕ):
  (collect k d n).map (aFD α β m)≤targets α m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>bfW α β m (aG7.mp hF x hx).1 _
theorem bfK[Fintype ι](pin msg:ι→k)(m d n:ℕ):
  bfS d n≤Fintype.card ι*aav m+finrank k (aHu pin msg m 99 40 11 d n⊓collect k d n:Submodule k (ahI k)):=by
 rw[show bfS d n=finrank k (collect k d n) from (aG6 ..).symm]
 refine(aHb (P:=fun i=>Image (pin i) m) (V:=collect k d n)
  (W:=(aHu pin msg m 99 40 11 d n⊓collect k d n)) (fun i=>aFD (pin i) (msg i) m)
  (fun G hG he=>⟨aGp.mpr
   ⟨bfH hG,fun i=>aFE.mp (LinearMap.mem_ker.mpr (he i))⟩,hG⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (bcQ ..)).trans (bgc ..)
theorem kBL[Fintype ι](pin msg:ι→k)(hh:Fintype.card ι*aav m<bfS d n):
  ∃F∈(aHu pin msg m 99 40 11 d n⊓collect k d n),F≠0:=by
 by_contra! he
 have hz:(aHu pin msg m 99 40 11 d n⊓collect k d n)= ⊥ :=
  eq_bot_iff.mpr fun F hF=>(Submodule.mem_bot _).mpr (he F hF)
 have ht:=bfK pin msg m d n
 rw[hz,finrank_bot,Nat.add_zero] at ht
 exact hh.not_ge ht
end ce2.adI.be3
end
end
noncomputable section
open aaa
namespace ce2.adI.be3
open Finset abk.Geometry.anM abk.Geometry abk.asb
open scoped Classical
section
/-- The cap on c+d adds the segment of slope two to the original row. -/
def hMe(m n r f u:ℕ):=
 let l:=min n (min r (u/3)+1)
 let h:=min n (max l (min f ((u-r)/2)+1))
 let j:=min n (max h (u-(f+r)+1))
 aOe m 4 l+aOe (m-r-3*l) 3 (h-l) +
  aOe (m-(f+r)-2*h) 2 (j-h)+aOe (m-u-j) 1 (n-j)
theorem kD2(m n r f u:ℕ)(hr:r≤f)(l h j:ℕ)
  (hl:l≤h)(hh:h≤j)(hj:j≤n)
  (el:∀a,a<n→(a<l↔a≤r∧3*a≤u))
  (eh:∀a,a<n→l≤a→(a<h↔a≤f∧2*a≤u-r))
  (ej:∀a,a<n→h≤a→(a<j↔a≤u-(f+r))):
  aOe m 4 l+aOe (m-r-3*l) 3 (h-l) +
   aOe (m-(f+r)-2*h) 2 (j-h)+aOe (m-u-j) 1 (n-j) =
   ∑i∈range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))):=by
 rw[aQb Dp,aQb Dp,aQb Dp,aQb Dp]
 conv_rhs=>rw[←Nat.add_sub_of_le hj,sum_range_add,aP4 _ hl hh]
 refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   obtain⟨h1,h2⟩:=(el i (hi.trans_le (hl.trans (hh.trans hj)))).mp hi
   rw[min_eq_left (show 3*i≤2*i+r by omega),
    min_eq_left (le_min (show 3*i≤ i+f+r by omega) h2)]
   omega
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have hn:l+i<n:=by omega
   have h1:=mt (el (l+i) hn).mpr (by omega)
   obtain⟨h2,h3⟩:=(eh (l+i) hn (by omega)).mp (by omega)
   rw[min_eq_right (show 2*(l+i)+r≤3*(l+i) by omega),
    min_eq_left (le_min (show 2*(l+i)+r≤l+i+f+r by omega) (show 2*(l+i)+r≤u by omega))]
   omega
 · refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   have hn:h+i<n:=by omega
   have h1:=mt (el (h+i) hn).mpr (by omega)
   have h2:=mt (eh (h+i) hn (by omega)).mpr (by omega)
   have h3:=(ej (h+i) hn (by omega)).mp (by omega)
   rw[min_eq_left (show h+i+f+r≤u by omega),
     min_eq_right (le_min (show h+i+f+r≤3*(h+i) by omega) (show h+i+f+r≤2*(h+i)+r by omega))]
   omega
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 have hn:j+i<n:=by omega
 have h1:=mt (el (j+i) hn).mpr (by omega)
 have h2:=mt (eh (j+i) hn (by omega)).mpr (by omega)
 have h3:=mt (ej (j+i) hn (by omega)).mpr (by omega)
 rw[min_eq_right (show u≤j+i+f+r by omega),
   min_eq_right (le_min (show u≤3*(j+i) by omega) (show u≤2*(j+i)+r by omega))]
 omega
theorem hMh(m n r f u:ℕ)(hr:r≤f):
  hMe m n r f u =
   ∑i∈range n,(m-(i+min (min (3*i) (2*i+r)) (min (i+f+r) u))):=by
 let l:=min n (min r (u/3)+1)
 let h:=min n (max l (min f ((u-r)/2)+1))
 let j:=min n (max h (u-(f+r)+1))
 have hl:l≤h:=le_min (min_le_left ..) (le_max_left ..)
 have hh:h≤j:=le_min (min_le_left ..) (le_max_left ..)
 have hj:j≤n:=min_le_left ..
 have el (a:ℕ) (ha:a<n):a<l↔a≤r∧3*a≤u:=by
  unfold l
  rw[lt_min_iff,and_iff_right ha,Nat.lt_succ_iff,le_min_iff,
   Nat.le_div_iff_mul_le Dp,mul_comm]
 have eh (a:ℕ) (ha:a<n) (hb:l≤a):a<h↔a≤f∧2*a≤u-r:=by
  unfold h
  rw[lt_min_iff,and_iff_right ha,lt_max_iff,
   or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff,le_min_iff,
   Nat.le_div_iff_mul_le Dp,mul_comm]
 have ej (a:ℕ) (ha:a<n) (hb:h≤a):a<j↔a≤u-(f+r):=by
  unfold j
  rw[lt_min_iff,and_iff_right ha,lt_max_iff,
   or_iff_right (not_lt.mpr hb),Nat.lt_succ_iff]
 exact kD2 m n r f u hr l h j hl hh hj el eh ej
def hGv(m b c d:ℕ):=
 let s:=40-(b+2*c+3*d)
 let f:=17-(c+d)
 let r:=min (11-d) f
 let u:=min (aaa.asd.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 hMe m (86-(b+c+d)) r f u
theorem aj4(m b c d:ℕ):
  hGv m b c d= ∑i∈range (86-(b+c+d)),aaa.asd.bg6.fee 40 11 17 m i b c d:=by
 dsimp only[hGv]
 rw[hMh _ _ _ _ _ (min_le_right ..)]
 refine sum_congr rfl fun i _=> ?_
 dsimp only[aaa.asd.bg6.fee,aaa.asd.bg6.auT,aaa.asd.bhn,aaa.asd.aaK]
 simp only[min_assoc,min_comm,min_left_comm]
end
section
abbrev tKh:=ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ
def chunk(extra:tKh)(b c d n v l:ℕ):=
 if b+c+d≤v then extra b c d n v l else 0
def clipped(base:ℕ→ℕ→ℕ→ℕ)(extra:tKh)(b c d:ℕ):=
 if c+d≤17 then
  base b c d +
   chunk extra b c d 86 37 2 +
   chunk extra b c d 88 35 2 +
   chunk extra b c d 90 33 2 +
   chunk extra b c d 92 31 2 +
   chunk extra b c d 94 29 2 +
   chunk extra b c d 96 27 2 +
   chunk extra b c d 98 25 2
 else 0
def tKm(n v l:ℕ):Prop:=v≤n∧85<n∧ ∀j<l,hM3 (n+j)=v
def tKj(F:Shape→ℕ)(extra:tKh):Prop:=
 ∀b c d n v l,tKm n v l→ b+c+d≤v →
  extra b c d n v l= ∑j∈range l,F (vec (n-(b+c+d)+j) b c d)
theorem hMj(F:Shape→ℕ)(base:ℕ→ℕ→ℕ→ℕ)(extra:tKh)
  (hs:∀b c d,base b c d= ∑i∈range (86-(b+c+d)),F (vec i b c d))
  (he:tKj F extra):
  rows 40 11 (clipped base extra)= ∑x∈tiles,F x:=by
 rw[tiles,sum_filter]
 refine aG2 fun b c d hw _=> ?_
 have h0:∀a,(vec a b c d).degree=a+b+c+d:=by intro a;rw[adW];rfl
 have h1:∀a,(vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3=b+c+d:=fun _=>rfl
 have h2:∀a,(vec a b c d) 2+(vec a b c d) 3=c+d:=fun _=>rfl
 simp only[h0,h1,h2,clipped]
 by_cases hc:c+d≤17
 · simp only[hc,true_and,ite_true]
   have dGy (n v l:ℕ) (ok:tKm n v l):
     chunk extra b c d n v l =
      ∑j∈range l,if bfR (n-(b+c+d)+j+b+c+d) (b+c+d)
       then F (vec (n-(b+c+d)+j) b c d) else 0:=by
    have hn:=ok.2.1
    have cond (j:ℕ) (hj:j∈range l):
      bfR (n-(b+c+d)+j+b+c+d) (b+c+d)↔b+c+d≤v:=by
     rw[bfR,show n-(b+c+d)+j+b+c+d=n+j by omega,ok.2.2 j (mem_range.mp hj)]
     omega
    by_cases hv:b+c+d≤v
    · rw[chunk,ite_eq_left hv,he b c d n v l ok hv]
      refine sum_congr rfl fun j hj=> ?_
      rw[ite_eq_left ((cond j hj).mpr hv)]
    rw[chunk,ite_eq_right hv]
    symm
    refine sum_eq_zero fun j hj=> ?_
    rw[ite_eq_right (mt (cond j hj).mp hv)]
   rw[show 99+1-(b+c+d)=98-(b+c+d)+2 by omega,sum_range_add,
     show 98-(b+c+d)=96-(b+c+d)+2 by omega,sum_range_add,
     show 96-(b+c+d)=94-(b+c+d)+2 by omega,sum_range_add,
     show 94-(b+c+d)=92-(b+c+d)+2 by omega,sum_range_add,
     show 92-(b+c+d)=90-(b+c+d)+2 by omega,sum_range_add,
     show 90-(b+c+d)=88-(b+c+d)+2 by omega,sum_range_add,
     show 88-(b+c+d)=86-(b+c+d)+2 by omega,sum_range_add]
   refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
   · rw[hs]
     refine sum_congr rfl fun i hi=> ?_
     rw[mem_range] at hi
     rw[ite_eq_left (show bfR (i+b+c+d) (b+c+d) from Or.inl (by omega))]
   · exact dGy 86 37 2 (by unfold tKm;decide)
   · rw[show 86-(b+c+d)+2=88-(b+c+d) by omega]
     exact dGy 88 35 2 (by unfold tKm;decide)
   · rw[show 86-(b+c+d)+2+2=90-(b+c+d) by omega]
     exact dGy 90 33 2 (by unfold tKm;decide)
   · rw[show 86-(b+c+d)+2+2+2=92-(b+c+d) by omega]
     exact dGy 92 31 2 (by unfold tKm;decide)
   · rw[show 86-(b+c+d)+2+2+2+2=94-(b+c+d) by omega]
     exact dGy 94 29 2 (by unfold tKm;decide)
   · rw[show 86-(b+c+d)+2+2+2+2+2=96-(b+c+d) by omega]
     exact dGy 96 27 2 (by unfold tKm;decide)
   · rw[show 86-(b+c+d)+2+2+2+2+2+2=98-(b+c+d) by omega]
     exact dGy 98 25 2 (by unfold tKm;decide)
 simp only[hc,false_and,ite_false,sum_const_zero]
def tKl(m b c d n v l:ℕ):=
 aOe (m-(n-v)-asd.bg6.auT 40 11 17 (v-(b+c+d)) b c d) 1 l
def tKk(p q _ c d n _ l:ℕ):=
 loop (fun i=>q-p*(n+i)) l
theorem hMo(m:ℕ):rows 40 11 (clipped (hGv m) (tKl m))=aav m:=by
 refine hMj _ _ _ ?_ ?_
 · intro b c d
   rw[aj4]
   refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   rw[charge,adW]
   change _=asd.bg6.fee 40 11 17 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
   rw[offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]
 intro b c d n v l ok h
 obtain⟨hv,hn,hh⟩:=ok
 rw[tKl,aQb Dp]
 refine sum_congr rfl fun j hj=> ?_
 rw[charge,adW]
 let i:=n-(b+c+d)+j
 change _=asd.bg6.fee 40 11 17 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
 have he:offset (i+b+c+d)=n-v+j:=by
  rw[offset,show i+b+c+d=n+j by unfold i;omega,ite_eq_right (by omega),hh j (mem_range.mp hj)]
  omega
 rw[he,show i-(n-v+j)=v-(b+c+d) by unfold i;omega,asd.bg6.fee]
 omega
theorem hMi{p:ℕ}(hp:0<p)(q:ℕ):
  rows 40 11 (clipped (aQf 85 p q) (tKk p q))=bfS p q:=by
 refine hMj _ _ _ ?_ ?_
 · intro b c d
   rw[aQf,aQb hp]
   refine sum_congr rfl fun i hi=> ?_
   rw[mem_range] at hi
   rw[tKi,adW,←Nat.sub_add_eq]
   change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
   rw[show(b+c+d)*p+i*p=p*(i+b+c+d) by ring]
 intro b c d n v l ok h
 have hv:=ok.1
 rw[tKk,loop_eq]
 refine sum_congr rfl fun j _=> ?_
 rw[tKi,adW]
 change _=q-p*(n-(b+c+d)+j+b+c+d)
 rw[show n-(b+c+d)+j+b+c+d=n+j by omega]
end
end ce2.adI.be3
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
open aaa
noncomputable section
section
open aaa
namespace ce2.adI.be3
open Finset
open scoped Classical
def fRc(g:ℕ→ℕ→ℕ→ℕ)(d:ℕ):=
 if d≤11 then
  loop (fun c=>loop (fun b=>g b c d) (40-3*d-2*c+1)) ((40-3*d)/2+1) else 0
def capacity:=clipped (aQf 85 131071 (73*178276)) (tKk 131071 (73*178276))
def hMk:=clipped (hGv 73) (tKl 73)
theorem hMs:fRc capacity 0=181982147161∧fRc hMk 0=616050 :=Kq
theorem hMt:fRc capacity 1=159353677969∧fRc hMk 1=557513 :=Kq
theorem hMG:fRc capacity 2=137900269951∧fRc hMk 2=499406 :=Kq
theorem hMT:fRc capacity 3=117673498225∧fRc hMk 3=441706 :=Kq
theorem hMU:fRc capacity 4=98728815206∧fRc hMk 4=384525 :=Kq
theorem hMV:fRc capacity 5=81121673309∧fRc hMk 5=328095 :=Kq
theorem hMW:fRc capacity 6=64907524949∧fRc hMk 6=272768 :=Kq
theorem hMX:fRc capacity 7=50141822541∧fRc hMk 7=219016 :=Kq
theorem hMY:fRc capacity 8=37340134002∧fRc hMk 8=169687 :=Kq
theorem hMZ:fRc capacity 9=26108844328∧fRc hMk 9=123490 :=Kq
theorem hMv:fRc capacity 10=16975651515∧fRc hMk 10=83716 :=Kq
theorem hMw:fRc capacity 11=9538995370∧fRc hMk 11=49190 :=Kq
theorem hMx:fRc capacity 12=0∧fRc hMk 12=0 :=Kq
theorem hMy:fRc capacity 13=0∧fRc hMk 13=0 :=Kq
def kE2:List (ℕ×ℕ):=[
 (181982147161,616050),
 (159353677969,557513),
 (137900269951,499406),
 (117673498225,441706),
 (98728815206,384525),
 (81121673309,328095),
 (64907524949,272768),
 (50141822541,219016),
 (37340134002,169687),
 (26108844328,123490),
 (16975651515,83716),
 (9538995370,49190),
 (0,0),
 (0,0)]
def kcB(i:ℕ):=(kE2[i]?.getD (0,0)).1
def ajC(i:ℕ):=(kE2[i]?.getD (0,0)).2
theorem kE1(i:ℕ)(hi:i<14):
  fRc capacity i=kcB i∧fRc hMk i=ajC i:=by
 interval_cases i
 · exact hMs
 · exact hMt
 · exact hMG
 · exact hMT
 · exact hMU
 · exact hMV
 · exact hMW
 · exact hMX
 · exact hMY
 · exact hMZ
 · exact hMv
 · exact hMw
 · exact hMx
 · exact hMy
theorem table(g:ℕ→ℕ→ℕ→ℕ)(data:ℕ→ℕ)(h:∀i:ℕ,i<14→fRc g i=data i):
  rows 40 11 g=loop data 14:=by
 unfold rows
 rw[show 40/3+1=14 by decide,loop_eq,loop_eq]
 exact sum_congr rfl fun i hi=>h i (mem_range.mp hi)
theorem join{a b c d:ℕ}(ha:a=c)(hb:b=d)(he:c=262144*d+1307198):
  a=262144*b+1307198:=by rw[ha,hb,he]
theorem bhu:
  bfS 131071 (73*178276)=262144*aav 73+1307198:=by
 have hc:=table capacity kcB (fun i hi=>(kE1 i hi).1)
 have hf:=table hMk ajC (fun i hi=>(kE1 i hi).2)
 have ha:=(hMi (show 0<131071 by decide) (73*178276)).symm.trans hc
 have hb:=(hMo 73).symm.trans hf
 exact join ha hb Kq
theorem bfi{k ι:Type} [Field k][Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144):
  ∃F∈(aHu pin msg 73 99 40 11 131071 (73*178276)⊓collect k 131071 (73*178276)),F≠0:=by
 apply kBL
 rewrite [hn,bhu]
 exact Nat.lt_add_of_pos_right (by decide)
end ce2.adI.be3
end
namespace ce2.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aaa.aeP (aB4 flat aCi aCj)
open aaa.aae
open ce2.aeP ce2.Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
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
theorem a6l(ρ:K →+* k)(fam:Family)(hcount:10000000000000000=fam.aaR.card)(hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131071):
  ∃F:ahI k,Seed fam (ajD E ρ fam) F∧accepts (aSW ρ) (word ρ fam) 73 F:=by
 obtain⟨F,hF,hn⟩:=be3.bfi (aSW ρ) (word ρ fam) IRSProfile.card_index
 obtain⟨hp,ha⟩:=aGp.mp hF.1
 obtain⟨hb,hh⟩:=(aGA (by decide)).mp hp
 obtain⟨hd,hi⟩:=aF7.mp (aFB le_rfl le_rfl (by decide:11≤40) hb)
 refine⟨F,⟨hn,hd,hi,hh,(fun z hz=> ?_),hcount⟩,ha⟩
 rw[←aeval_eq_eval,←afF]
 exact bfg (j:=0) (g:=47205) hz (hdeg hz) (by decide)
  (by rw[mul_zero,add_zero];exact hh) ha
end
section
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
end
section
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
end
section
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
end
section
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
def be8(m j:ℕ):=m*178276-47205*j
def aTa(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(m a w j:ℕ):=
 bfj E (aSW ρ) (word ρ fam) m a w 131071 (be8 m j)
theorem bfh(hf:F∈awu k 7619 3284 3284 131071 n)
  (hn:n≤5645*178276):aeU k (toE F):=by
 refine⟨F,10903,5645*178276+1055*7619,⟨?_,?_⟩,by decide,rfl⟩
 · intro x hx
   obtain⟨he,ht⟩:=aGx.mp hf x hx
   have hd:=(entry.mp he).1
   omega
 intro x hx
 obtain⟨hd,hw,_⟩:=entry.mp (aGx.mp hf x hx).1
 exact Nat.add_le_add hd hw
variable[CharP k 2130706433]
theorem bfp(hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131071)(hf:F∈aHu (aSW ρ) (word ρ fam) m a w w 131071 (be8 m j))
  (hz:z∈fam.aaR):toE F∈afE (ajD E ρ fam z) (j+1):=by
 by_cases hh:0<be8 m j
 · obtain⟨hp,ha⟩:=aGp.mp hf
   have ht:=((aGA hh).mp hp).2
   exact bfg (g:=47205) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
 rw[Nat.eq_zero_of_not_pos hh,aHx,Submodule.mem_bot] at hf
 rw[hf,map_zero]
 exact zero_mem _
theorem aTd(ρ:K →+* k)(fam:Family)(hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131071)(m a w j:ℕ):
  aCN fam.aaR (ajD E ρ fam) a w (j+1) (aTa E ρ fam m a w j):=by
 refine⟨bfk,?_⟩
 intro R hR z hz
 have hs:aTa E ρ fam m a w j≤(afE (ajD E ρ fam z) (j+1)).restrictScalars E:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  exact bfp hdeg hF hz
 exact hs hR
theorem aTc(ρ:K →+* k)(fam:Family)(hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131071)(j:ℕ):
  aTa E ρ fam 5645 7619 3284 j ≤
   Submodule.span E {F | aEs k fam.aaR (ajD E ρ fam) 7619 (j+1) F}:=by
 apply Submodule.span_mono
 rintro _ ⟨F,hF,rfl⟩
 exact⟨(aCi.mp (bfo (E:=E) hF)).1,
  Finset.sup_le_iff.mp (aCi.mp (bfo (E:=E) hF)).2,
  bfh (aGp.mp hF).1 (Nat.sub_le ..),fun z hz=>bfp hdeg hF hz⟩
end
section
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
theorem aTb(ρ:K →+* k)(fam:Family)(hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131071)(m a w:ℕ):
  aFJ a w w 131071 (m*178276) ≤
   262144*cost a w w m+47205*∑j∈range a,finrank E (aTa E ρ fam m a w j):=by
 have h:=aHv (aSW ρ) (word ρ fam) m a w w 131071 (m*178276)
 rw[IRSProfile.card_index] at h
 refine h.trans (Nat.add_le_add_left ?_ _)
 apply aid (fun n=>finrank k (aHu (aSW ρ) (word ρ fam) m a w w 131071 n))
  (fun j=>finrank E (aTa E ρ fam m a w j)) (m*178276) 47205 a
 · rw[aHx,finrank_bot]
 · exact fun j i hi=>bfm hi
 obtain⟨z,hz,_⟩:=fam.pair
 rw[(aTd ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
end
end ce2.adI
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
open aaa
noncomputable section
namespace ce2.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aaa.aeP (aB4 flat aCi aCj)
open aaa.aae
open ce2.aeP ce2.Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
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
 rw[aaa.translate,Polynomial.taylor_coeff_zero,←Polynomial.map_map,awg]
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
end
section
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
 one:262144*cost 7619 3284 3284 5645+39807622824859078509 ≤
  aFJ 7619 3284 3284 131071 (5645*178276)
 two:3*aFJ 148213 20813 20813 131071 (110060*178276) +
  3*aFJ 146311 18851 18851 131071 (110060*178276) +
  3*aFJ 144293 16757 16757 131071 (110060*178276) +
  3*aFJ 142131 14495 14495 131071 (110060*178276) +
  3*aFJ 139780 12003 12003 131071 (110060*178276) +
  3*aFJ 137166 9164 9164 131071 (110060*178276) +
  3*aFJ 134148 5673 5673 131071 (110060*178276) +
  262144*cost 148213 63000 63000 110060+108593493564593317213554324 ≤
  aFJ 148213 63000 63000 131071 (110060*178276)+3*aFJ 146311 20813 20813 131071 (110060*178276) +
  3*aFJ 144293 18851 18851 131071 (110060*178276) +
  3*aFJ 142131 16757 16757 131071 (110060*178276) +
  3*aFJ 139780 14495 14495 131071 (110060*178276) +
  3*aFJ 137166 12003 12003 131071 (110060*178276) +
  3*aFJ 134148 9164 9164 131071 (110060*178276) +
  3*aFJ 130356 5673 5673 131071 (110060*178276) +
  262144*18698897990438665334
theorem tKo{r a b n:ℕ}{s:ℚ}(he:47205*s=(r:ℚ))
  (hh:a+r≤b)(ht:b≤a+47205*n):s≤(n:ℚ):=by
 apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<47205)
 rw[he]
 have hx:r≤47205*n:=Nat.le_of_add_le_add_left (hh.trans ht)
 exact_mod_cast hx
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
def aSY(h:aSx)(ρ:K →+* k)(fam:Family)(hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131071):
  aCO fam.aaR (ajD E ρ fam) 148213 63000 148213 (fun _ _=>True) aES where
 aDZ:=aTa E ρ fam 110060 148213 63000
 proper:=fun j _=>aTd ρ fam hdeg 110060 148213 63000 j
 rows:=fun _ _ _ _=>Submodule.subset_span trivial
 lower:=by
  have hr:=aaa.adI.tKn.bfI (aSW ρ) (word ρ fam) 131071 (110060*178276)
  rw[IRSProfile.card_index] at hr
  have ht:finrank k (aHu (aSW ρ) (word ρ fam) 110060 148213 63000 63000 131071 (110060*178276)) ≤
    47205*∑j∈range 148213,finrank E (aTa E ρ fam 110060 148213 63000 j):=by
   apply aid (fun n=>finrank k (aHu (aSW ρ) (word ρ fam) 110060 148213 63000 63000 131071 n))
    (fun j=>finrank E (aTa E ρ fam 110060 148213 63000 j)) (110060*178276) 47205 148213
   · rw[aHx,finrank_bot]
   · exact fun j i hi=>bfm hi
   obtain⟨z,hz,_⟩:=fam.pair
   rw[(aTd ρ fam hdeg 110060 148213 63000 148213).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
  have hx:=h.two
  exact tKo (r:=108593493564593317213554324) (a:=0) (b:=finrank k (aHu (aSW ρ) (word ρ fam) 110060 148213 63000 63000 131071 (110060*178276))) (by unfold aES;norm_num) (by omega) (by simpa using ht)
def aS4(h:aSx)(ρ:K →+* k)(fam:Family)(hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131071):
  aCO fam.aaR (ajD E ρ fam) 7619 3284 7619
   (aEs k fam.aaR (ajD E ρ fam) 7619) aFf where
 aDZ:=aTa E ρ fam 5645 7619 3284
 proper:=fun j _=>aTd ρ fam hdeg 5645 7619 3284 j
 rows:=fun j _=>aTc ρ fam hdeg j
 lower:=tKo (by unfold aFf;norm_num) h.one (aTb ρ fam hdeg 5645 7619 3284)
theorem aS1(h:aSx)(ρ:K →+* k)(fam:Family)(hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131071):
  Nonempty (Concrete k fam (ajD E ρ fam)):=by
 obtain⟨δ,hd⟩:=auD k E
 obtain⟨B⟩:=fam.basis (fun {_} hz=>(hdeg hz).trans (by decide))
 obtain⟨rate,hr⟩:=aeQ.valid B.range
 exact⟨⟨⟨B,rate,hr,(afd E).comp ρ,ν Polynomial.X,δ,aS3 ρ hd fam,
  aSY h ρ fam hdeg⟩,hdeg,rfl,aS2 ρ hd,aS4 h ρ fam hdeg⟩⟩
end
end ce2.adI
namespace ce2.aae
open aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
section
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
end
section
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
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def aQZ:ℕ→ℤ
 | 0=>0 | 1=> -22 | 2=>64 | 3=> -54 | 4=>32 | _=>10
def aRr(x:ℤ):ℤ:=
 if 0≤x then 2*x^4-8*x^3-12*x^2+(72-32*(x%3))*x+aQZ (x%6).toNat else 0
def extra(a b:ℤ):=
 aQ3 (b-(a+1))-aRm (b-2*(a+1))+aRr (b-3*(a+1))
theorem aS8(b:ℕ):
  1=aaa.aae.aos 0 b (b%6)+(extra 0 b:ℚ)/864:=by
 by_cases h:b<3
 · interval_cases b<;>norm_num[aaa.aae.aos,quartic,azu,azv,azw,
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
 interval_cases r<;>norm_num[aaa.aae.aos,quartic,azu,azv,azw,aQZ]<;>ring
theorem aSU(a b:ℤ):
  extra (a+1) (b+3)-extra a b=aS6 (b-a+1)-aSZ (b-2*a-1):=by
 unfold extra aSZ
 rw[←aSV,show b+3-(a+1+1)=b-a+1 by ring,
  show b-(a+1)=b-a+1-2 by ring,show b+3-2*(a+1+1)=b-2*a-1 by ring,
  show b-2*(a+1)=b-2*a-1-1 by ring,show b+3-3*(a+1+1)=b-3*(a+1) by ring]
 ring
end
section
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem aRg(a b:ℕ):
  (raw 1 3 a b:ℚ)=aaa.aae.aos a b (b%6)+(extra a b:ℚ)/864:=by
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
    norm_num[aaa.aae.aos,quartic,azu,azv,azw,extra,aQ3,aRm,aRr]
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
end
section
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
end
section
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
end
section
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
end
section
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
end
end ce2.aae
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
open aaa
noncomputable section
namespace ce2.aae
open aaa.aae
open Finset Filter MvPolynomial abk.Geometry abk.Geometry.anM
open scoped Classical
section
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
  (amt (aRn a b):ℚ)=864*aaa.aae.aos a b (b%6):=by
 obtain⟨ha,hb,hc⟩:=grade_eq (show b%6<6 by omega)
 rw[aQS]
 unfold aaa.aae.aos quartic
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
end
section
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
end
section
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
end
section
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
end
section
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
end
section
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
end
end ce2.aae
section
namespace ce2.aaq
open aaa.aeP (aB4 flat aCi aCj)
open aaa.aae
open ce2.aeP ce2.Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
def aQ1(a w c d:ℕ):ce2.aae.aQB:=
 if c≤a∧d≤w then ce2.aae.aRl (a-c) (w-d) else (0,0)
theorem aQ2(a w c d:ℕ):ce2.aae.amt (aQ1 a w c d)=864*aDc a w c d:=by
 unfold aQ1 aDc
 split
 · rw[ce2.aae.aQP,azx (aBX aCj) (aBY aCj) Dp]
 simp[ce2.aae.amt]
def aRp(a w b u n:ℕ):=
 ce2.aae.running (a-b) (w-u) b u (min n (min (a/b) (w/u)))
theorem aRq(hb:0<b)(hu:0<u)(a w n:ℕ):
  ce2.aae.amt (aRp a w b u n) =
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
 change ce2.aae.amt (ce2.aae.running (a-b) (w-u) b u m)=_
 rw[ce2.aae.aQQ ha hw,mul_sum]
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
end ce2.aaq
end
end
open aaa
noncomputable section
namespace ce2.aaq
open aaa.aeP (aB4 flat aCi aCj)
open aaa.aae
open ce2.aeP ce2.Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
section
def aRH(a w b u r t z:ℕ):ce2.aae.aQB:=
 ce2.aae.aRe (ce2.aae.aRt (fun i=>aQ1 a w ((i+1)*b) ((i+1)*u)) z)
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
  ce2.aae.amt (aRH a w b u r t z)=864*aDE a w b u r t z a:=by
 have hz:=(Nat.le_mul_of_pos_right z hb).trans ha
 have he:∀f:ℕ→ℕ,∑i∈range a,f i=(∑i∈range z,f i)+
   ∑j∈range (a-z),f (z+j):=fun f=>by
  rw[←sum_range_add,Nat.add_sub_of_le hz]
 rw[aRH,ce2.aae.aQO,ce2.aae.aQV,aRq (by omega) (by omega),aDE,he]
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
 unfold ce2.aae.amt at he
 unfold aRY
 dsimp only
 omega
end
section
variable{k:ℕ}
def aR3(z k n m:ℕ):=
 let x:=ce2.aae.aAd (min n (z/k+1)) (fun i=>((z-i*k)^m,0))
 x.1-x.2
theorem aR4(hk:0<k)(hm:m=3∨m=4)(z n:ℕ):
  aR3 z k n m= ∑i∈range n,(z-i*k)^m:=by
 let l:=min n (z/k+1)
 let f:ℕ→ce2.aae.aQB:=fun i=>((z-i*k)^m,0)
 have hi (i:ℕ):i<l↔i<n∧i*k≤z:=by
  unfold l
  rw[lt_min_iff,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hk]
 have hf:ce2.aae.aQA l (fun i=>ce2.aae.amt (f i)):=by
  apply ce2.aae.aQA.transfer (g:=fun i=>((z:ℤ)-i*k)^m)
  · intro i _
    rcases hm with rfl|rfl<;>push_cast<;>ring
  intro i hj
  simp only[ce2.aae.amt,f,Nat.cast_zero,sub_zero,Nat.cast_pow,Nat.cast_sub ((hi i).mp hj).2,
   Nat.cast_mul]
 have he:=ce2.aae.aQR hf
 simp only[ce2.aae.amt,f,Nat.cast_zero,sub_zero,←Nat.cast_sum] at he
 change (ce2.aae.aAd l f).1-(ce2.aae.aAd l f).2=_
 refine Eq.trans (show(ce2.aae.aAd l f).1-(ce2.aae.aAd l f).2= ∑i∈range l,(z-i*k)^m by
  unfold f at *
  omega) ?_
 refine sum_subset (range_mono (min_le_left ..)) fun i hin hn=> ?_
 rw[mem_range] at hin hn
 rw[hi] at hn
 rw[Nat.sub_eq_zero_of_le (by omega),zero_pow (by omega)]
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
end
section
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
end
section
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
end
end ce2.aaq
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
open aaa
noncomputable section
namespace ce2.aaq
open aaa.aeP (aB4 flat aCi aCj)
open aaa.aae
open ce2.aeP ce2.Raw aae Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:aEl}
section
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
def budget:=2300465915996045275152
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
end
section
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
end
section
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
end
section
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
end
section
variable{f κ p q ε:ℕ}
theorem aRF(n f:ℕ):density f n=(↑(720*n:ℕ):ℚ)/f:=by
 rw[density,div_mul_eq_mul_div,Nat.cast_mul,Nat.cast_ofNat]
theorem aRV(hf:0<f)(hq:0<q)
  (hh:117765*y*p*(2*(720*n)+κ*f)≤ε^2*f*(q*2*f)):
  117765*(y:ℚ)*(p/q)*(density f n+κ/2)≤(ε:ℚ)^2*f:=by
 have he:117765*(y:ℚ)*p*(2*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*2*f):=by exact_mod_cast hh
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rw[aRF,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]
theorem aRS(hq:0<q)(hh:148216*20*q≤p*s):
  ((148213+3:ℕ):ℚ)*20≤(p:ℚ)/q*s:=by
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rw[div_mul_eq_mul_div,le_div_iff₀ hq']
 exact_mod_cast hh
theorem aSs(hq:0<q)(hh:63003*q≤p*v):
  ((63000+3:ℕ):ℚ)≤(p:ℚ)/q*v:=by
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rw[div_mul_eq_mul_div,le_div_iff₀ hq']
 exact_mod_cast hh
end
section
variable{f κ p q ε:ℕ}
def aRM(b u r t z n m s f κ ε p q j:ℕ):=
 let k:=mv b u s b u
 let c:=mv b u s r t
 let y:=mv b u s 148216 63003
 0<b∧0<u∧z*b≤148213∧z*u≤63000 ∧
  33*ajQ u≤ s∧40*b≤ s+40∧k≤κ ∧
  0<q∧148216*20*q≤p*s∧63003*q≤p*ajQ u ∧
  117765*y*p*(2*(720*n)+κ*f)≤ε^2*f*(q*2*f) ∧
  aSq (aRY 148213 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ 148213 m j
instance:Decidable (aRM b u r t z n m s f κ ε p q j):=by
 unfold aRM;dsimp only;infer_instance
theorem aRM.sound(hg:aRM b u r t z n m s f κ ε p q j):
  Gate 148213 63000 b u r t z n m s f κ ε ((p:ℚ)/q) aES:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  aRS hq hh,aSs hq ht,?_,?_⟩
 · rw[←aPv hs]
   exact_mod_cast hg'.1
 · rw[←ajK hs]
   exact_mod_cast hk
 · rw[←ajK hs]
   exact aRV hg'.2.2.2.1 hq he
 rw[←aPv hs,←ajK hs,←ajK hs,←ajK hs,aRF,
  ←aRZ hb hu ha hw]
 have hh':Valid (hv b u s) (mv b u s b u) (mv b u s r t)
   (↑(mv b u s 148216 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   148213 m (aRY 148213 63000 b u r t z) κ aES:=aSq.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
end
section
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
 let p:=max (148216*20*v) (63003*s)
 let q:=s*v
 D.hi≤229∧0<D.eps ∧
  aRM D.lo u r t z n D.hi D.left f κ D.eps p q D.first ∧
  aRM D.hi u r t z n D.hi D.right f κ D.eps p q D.last
instance:Decidable (aSu D u r t z n f):=by
 unfold aSu;dsimp only;infer_instance
theorem aSu.sound(h:aSu D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  aEj 148213 63000 b u r t z n f aES:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact aEj.between h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv
def asH(l u r t z:ℕ):=
 0<l∧0<u∧z*l≤7619∧z*u≤3284 ∧
  aRY 7619 3284 l u r t z*47205<39807622824859078509
instance:Decidable (asH l u r t z):=by unfold asH;infer_instance
theorem asH.sound(h:asH l u r t z)(hl:l≤b):
  (aDE 7619 3284 b u r t z 7619:ℚ)<aFf:=by
 obtain⟨hb,hu,ha,hw,hh⟩:=h
 refine lt_of_le_of_lt (Nat.cast_le.mpr (aE1 hl ..)) ?_
 rw[←aRZ hb hu ha hw,aFf,lt_div_iff₀ (by norm_num)]
 exact_mod_cast hh
theorem aRG(h:b≤v)(u:ℕ):fee b u b u≤fee v u v u:=by
 unfold fee mv ajL
 dsimp only
 gcongr
end
section
variable{D:aj0}{aEG:Bool}{L:List aj0}
def aSa(W:aEl)(aEG:Bool)(u:ℕ):=W.agx (if aEG then 2*u else u)
def tKp(W:aEl)(aEG:Bool)(u b:ℕ):=
 if aEG then W.agx (2*u) else W.tJ3 b u
theorem tKq(W:aEl)(aEG:Bool)(u:ℕ){b d:ℕ}(h:b≤d):
  tKp W aEG u b≤tKp W aEG u d:=by
 cases aEG
 · exact W.tJ4 u h
 exact le_rfl
def aSm(W:aEl)(aEG:Bool)(u:ℕ)(D:aj0):=
 tKp W aEG u D.lo=tKp W aEG u D.hi ∧
 let n:=tKp W aEG u D.lo
 if aEG=true∧D.first=0 then Below D.hi u D.hi u n
 else if aEG=false∧asH D.lo u W.r W.t W.z then
  aSu D u W.r W.t W.z n (tJW u)
 else aSu D u W.r W.t W.z n (117765^2)
instance:Decidable (aSm W aEG u D):=by unfold aSm;dsimp only;infer_instance
def allowed(W:aEl)(aEG:Bool)(u b:ℕ):=
 let n:=tKp W aEG u b
 if aEG then discard b u<n∨aEk b u W.r W.t W.z n
 else aEf b u W.r W.t W.z n
theorem aSm.sound(h:aSm W aEG u D)
  (hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):allowed W aEG u b:=by
 obtain⟨hprice,h⟩:=h
 have heq:tKp W aEG u D.lo=tKp W aEG u b:=
  le_antisymm (tKq W aEG u hl) (by rw[hprice];exact tKq W aEG u hv)
 dsimp only at h
 rw[heq] at h
 split at h
 · rename_i hh
   rw[allowed,hh.1]
   left
   exact Below.sound (lt_of_le_of_lt (aRG hv u) (by simpa[hh.1] using
    (show fee D.hi u D.hi u<720*tKp W aEG u b from h)))
 split at h
 · rename_i hh
   rw[hh.1] at h ⊢
   exact Or.inr ⟨hh.2.sound hl,h.sound hu hl hv⟩
 have he:aEk b u W.r W.t W.z (tKp W aEG u b):=by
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
end
section
variable{aEG:Bool}{L M:List (List aj0)}
def aSt(aEG:Bool)(u:ℕ):=if aEG then 2*u else u
def aSp(W:aEl)(aEG:Bool):=if aEG then (99-W.r)/2 else 99-W.r
def aRU(W:aEl)(aEG:Bool)(u:ℕ):=
 if aEG then (u+2)/3 else max ((u+2)/3) (W.limit u+1)
def aSf(W:aEl)(aEG:Bool):ℕ→ List (List aj0)→Bool
 | i,[]=>decide (40<aSt aEG i+W.t)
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
  (hi:i≤u)(hu:3≤u)(hw:aSt aEG u+W.t≤40)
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
end
end ce2.aaq
end
end
section
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option backward.isDefEq.respectTransparency false
open aaa
noncomputable section
namespace ce2.aaq
open aaa.aeP (aB4 flat aCi aCj)
open aaa.aae
open ce2.aeP ce2.Raw aae Finset
theorem tRW:aQz.all aP2=true :=Kq
def tRU:List (List aj0):=[
 [⟨17,18,640,680,336592219,1,1⟩,⟨19,44,720,1720,533715855,1,1⟩,⟨45,99,1760,3920,805495624,1,1⟩],
 [⟨14,25,520,960,561616381,1,1⟩,⟨26,99,1000,3920,1133381580,1,1⟩],
 [⟨9,11,320,400,265971597,1,1⟩,⟨12,67,440,2640,1201360502,1,1⟩,⟨68,99,2680,3920,1470126799,1,1⟩],
 [⟨2,9,231,320,633648311,1,1⟩,⟨10,87,360,3440,1699292033,1,1⟩,⟨88,99,3480,3920,1819827859,1,1⟩],
 [⟨3,33,297,1280,1459832572,1,1⟩,⟨34,97,1320,3840,2161604137,1,1⟩,⟨98,99,3880,3920,2225574062,1,1⟩],
 [⟨3,42,363,1640,1926200636,1,1⟩,⟨43,97,1680,3840,2541743933,1,1⟩,⟨98,99,3880,3920,2616107592,1,1⟩],
 [⟨3,45,429,1760,2289445888,1,1⟩,⟨46,99,1800,3920,2978298961,1,1⟩],
 [⟨4,51,495,2000,2775679547,1,1⟩,⟨52,99,2040,3920,3409484034,1,1⟩],
 [⟨4,50,561,1960,3079192699,1,1⟩,⟨51,99,2000,3920,3866635533,1,1⟩],
 [⟨4,47,627,1840,3305764346,1,1⟩,⟨48,99,1880,3920,4351382145,1,1⟩],
 [⟨5,49,693,1920,3740600764,1,1⟩,⟨50,99,1960,3920,4865095765,1,1⟩],
 [⟨5,46,759,1800,3955844373,1,1⟩,⟨47,99,1840,3920,5408919910,1,1⟩],
 [⟨5,44,825,1720,4204805421,1,1⟩,⟨45,99,1760,3920,5983797535,1,1⟩],
 [⟨6,44,891,1720,4569346794,1,1⟩,⟨45,99,1760,3920,6590497287,1,1⟩],
 [⟨6,41,957,1600,4731570984,1,1⟩,⟨42,99,1640,3920,7229637574,1,1⟩],
 [⟨6,39,1023,1520,4940227411,1,1⟩,⟨40,99,1560,3920,7901708108,1,1⟩],
 [⟨7,39,1089,1520,5304260893,1,1⟩,⟨40,99,1560,3920,8607088851,1,1⟩],
 [⟨7,39,1155,1520,5678927476,1,1⟩,⟨40,99,1560,3920,9602460168,1,1⟩],
 [⟨7,41,1221,1600,6272600293,1,1⟩,⟨42,99,1640,3920,10425381338,1,1⟩],
 [⟨8,46,1287,1800,7249409111,1,1⟩,⟨47,99,1840,3920,10925574513,1,1⟩],
 [⟨8,48,1353,1880,7966559090,1,1⟩,⟨49,99,1920,3920,11794083495,1,1⟩],
 [⟨8,49,1419,1920,8606417843,1,1⟩,⟨50,99,1960,3920,12843236688,1,1⟩],
 [⟨9,54,1485,2120,9850705648,1,1⟩,⟨55,99,2160,3920,13550013988,1,1⟩],
 [⟨9,55,1551,2160,10609347932,1,1⟩,⟨56,99,2200,3920,14530304387,1,1⟩],
 [⟨9,56,1617,2200,11409195960,1,1⟩,⟨57,99,2240,3920,15694170963,1,1⟩],
 [⟨10,60,1683,2360,12783779436,1,1⟩,⟨61,99,2400,3920,16480381363,1,1⟩],
 [⟨10,59,1749,2320,13328534493,1,1⟩,⟨60,99,2360,3920,18014242169,1,1⟩],
 [⟨10,70,1815,2760,19123710199,1,1⟩,⟨71,99,2800,3920,21580383734,1,1⟩],
 [⟨11,74,1881,2920,21144745224,1,1⟩,⟨75,99,2960,3920,22835331165,1,1⟩],
 [⟨11,74,1947,2920,22277527923,1,1⟩,⟨75,99,2960,3920,24127234777,1,1⟩],
 [⟨11,73,2013,2880,23161357717,1,1⟩,⟨74,99,2920,3920,25455917317,1,1⟩],
 [⟨12,76,2079,3000,25222951580,1,1⟩,⟨77,99,3040,3920,26821184554,1,1⟩],
 [⟨12,74,2145,2920,25851495071,1,1⟩,⟨75,99,2960,3920,28687537041,1,1⟩],
 [⟨12,71,2211,2800,26102370489,1,1⟩,⟨72,99,2840,3920,31249307926,1,1⟩],
 [⟨13,72,2277,2840,27673674879,1,1⟩,⟨73,99,2880,3920,33055960355,1,1⟩],
 [⟨13,68,2343,2680,27451707513,1,1⟩,⟨69,99,2720,3920,36176469109,1,1⟩],
 [⟨13,63,2409,2480,26699946278,1,1⟩,⟨64,99,2520,3920,39913807099,1,1⟩],
 [⟨14,64,2475,2520,28586242429,1,1⟩,⟨65,98,2560,3880,42054759552,1,1⟩,⟨99,99,3920,3920,36169127293,1,1⟩]]
def tRV:List (List aj0):=[
 [⟨1,49,0,0,0,0,0⟩],
 [⟨2,49,0,0,0,0,0⟩],
 [⟨2,49,0,0,0,0,0⟩],
 [⟨2,49,0,0,0,0,0⟩],
 [⟨3,49,0,0,0,0,0⟩],
 [⟨3,49,0,0,0,0,0⟩],
 [⟨3,49,0,0,0,0,0⟩],
 [⟨4,49,0,0,0,0,0⟩],
 [⟨4,49,0,0,0,0,0⟩],
 [⟨4,49,0,0,0,0,0⟩],
 [⟨5,49,0,0,0,0,0⟩],
 [⟨5,49,0,0,0,0,0⟩],
 [⟨5,49,0,0,0,0,0⟩],
 [⟨6,49,0,0,0,0,0⟩],
 [⟨6,49,0,0,0,0,0⟩],
 [⟨6,49,0,0,0,0,0⟩],
 [⟨7,49,0,0,0,0,0⟩],
 [⟨7,49,0,0,0,0,0⟩]]
theorem tR2:aSi primary tRU tRV=true :=Kq
def tRK:List (List aj0):=[
 [⟨1,9,33,320,121216460,4,1⟩,⟨10,97,360,3840,625286077,1,1⟩],
 [⟨2,67,99,2640,871841309,4,1⟩,⟨68,97,2680,3840,883174203,1,1⟩],
 [⟨2,97,165,3840,1375882850,4,1⟩],
 [⟨2,97,231,3840,1715999275,4,1⟩],
 [⟨3,97,297,3840,2079359289,4,1⟩],
 [⟨3,97,363,3840,2469702936,4,1⟩],
 [⟨3,97,429,3840,2890149182,4,1⟩],
 [⟨4,97,495,3840,3343262573,4,1⟩],
 [⟨4,97,561,3840,3831120385,4,1⟩],
 [⟨4,97,627,3840,4355380744,4,1⟩],
 [⟨5,97,693,3840,4917348145,4,1⟩],
 [⟨5,97,759,3840,5518033311,4,1⟩],
 [⟨5,97,825,3840,6158205720,5,1⟩],
 [⟨6,97,891,3840,6838438295,5,1⟩],
 [⟨6,93,957,3680,7308242303,5,1⟩,⟨94,97,3720,3840,6330641140,1,1⟩],
 [⟨6,87,1023,3440,7614982589,5,1⟩,⟨88,97,3480,3840,6968353471,1,1⟩],
 [⟨7,86,1089,3400,8255857657,5,1⟩,⟨87,97,3440,3840,7640351284,1,1⟩],
 [⟨7,81,1155,3200,8564109719,5,1⟩,⟨82,97,3240,3840,8346714973,1,1⟩],
 [⟨7,77,1221,3040,8912076188,5,1⟩,⟨78,97,3080,3840,9087467499,1,1⟩],
 [⟨8,78,1287,3080,9749308210,5,1⟩,⟨79,97,3120,3840,9862584967,1,1⟩],
 [⟨8,75,1353,2960,10169429217,5,1⟩,⟨76,97,3000,3840,10672005055,1,1⟩],
 [⟨8,72,1419,2840,10556222362,6,1⟩,⟨73,97,2880,3840,11515633731,1,1⟩],
 [⟨9,76,1485,3000,11878975541,6,1⟩,⟨77,97,3040,3840,12393350604,1,1⟩],
 [⟨9,75,1551,2960,12569232712,6,1⟩,⟨76,97,3000,3840,13305013201,1,1⟩],
 [⟨9,75,1617,2960,13427755819,7,1⟩,⟨76,97,3000,3840,14250460391,1,1⟩],
 [⟨10,83,1683,3280,15722463865,7,1⟩,⟨84,97,3320,3840,15229515131,1,1⟩],
 [⟨10,79,1749,3120,15988206070,8,1⟩,⟨80,97,3160,3840,16241986677,1,1⟩],
 [⟨10,95,1815,3760,23256834142,7,1⟩,⟨96,97,3800,3840,19858927801,1,1⟩],
 [⟨11,97,1881,3840,25162683726,8,1⟩],
 [⟨11,95,1947,3760,26135302835,8,1⟩,⟨96,97,3800,3840,22324241445,1,1⟩],
 [⟨11,93,2013,3680,27082680562,9,1⟩,⟨94,97,3720,3840,23611591333,1,1⟩],
 [⟨12,96,2079,3800,29478422155,9,1⟩,⟨97,97,3840,3840,24935071775,1,1⟩],
 [⟨12,90,2145,3560,29200511775,10,1⟩,⟨91,97,3600,3840,26294421802,1,1⟩],
 [⟨12,84,2211,3320,28737658304,10,1⟩,⟨85,97,3360,3840,27689371586,1,1⟩],
 [⟨13,83,2277,3280,29840014062,11,1⟩,⟨84,97,3320,3840,29119643131,1,1⟩]]
def tRL:List (List aj0):=[
 [⟨1,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨5,48,0,0,0,0,0⟩],
 [⟨5,48,0,0,0,0,0⟩],
 [⟨5,48,0,0,0,0,0⟩],
 [⟨6,48,0,0,0,0,0⟩],
 [⟨6,48,957,1880,3429031920,4,1⟩],
 [⟨6,48,1023,1880,3721950587,4,1⟩]]
theorem tRX:aSi sfr tRK tRL=true :=Kq
def tRM:List (List aj0):=[
 [⟨1,13,33,480,202732874,4,1⟩,⟨14,91,520,3600,463520957,1,1⟩],
 [⟨2,91,99,3600,786541149,4,1⟩],
 [⟨2,91,165,3600,1035576517,1,4⟩],
 [⟨2,91,231,3600,1306249980,1,4⟩],
 [⟨3,91,297,3600,1603076270,1,4⟩],
 [⟨3,91,363,3600,1929627098,4,5⟩],
 [⟨3,91,429,3600,2288669919,4,5⟩],
 [⟨4,91,495,3600,2682302419,4,5⟩],
 [⟨4,91,561,3600,3112081518,4,6⟩],
 [⟨4,91,627,3600,3579138434,4,6⟩],
 [⟨5,91,693,3600,4084275189,4,6⟩],
 [⟨5,91,759,3600,4628042057,4,7⟩],
 [⟨5,91,825,3600,5210797884,5,7⟩],
 [⟨6,91,891,3600,5832756155,5,7⟩],
 [⟨6,90,957,3560,6432318247,5,7⟩,⟨91,91,3600,3600,5438619146,7,7⟩],
 [⟨6,85,1023,3360,6777067739,5,1⟩,⟨86,91,3400,3600,6025347732,6,7⟩],
 [⟨7,86,1089,3400,7544718647,5,6⟩,⟨87,91,3440,3600,6644969927,7,8⟩],
 [⟨7,84,1155,3320,8105747644,6,1⟩,⟨85,91,3360,3600,7297404207,6,8⟩],
 [⟨7,82,1221,3240,8665830376,6,1⟩,⟨83,91,3280,3600,7982535831,6,8⟩],
 [⟨8,89,1287,3520,10176443342,6,8⟩,⟨90,91,3560,3600,8700223695,8,8⟩],
 [⟨8,91,1353,3600,11284200787,7,9⟩],
 [⟨8,91,1419,3600,12218306759,7,9⟩],
 [⟨9,91,1485,3600,13190646974,7,9⟩],
 [⟨9,91,1551,3600,14200975559,8,10⟩],
 [⟨9,91,1617,3600,15249034377,9,10⟩],
 [⟨10,91,1683,3600,16334554643,9,10⟩],
 [⟨10,91,1749,3600,17457258176,10,11⟩],
 [⟨10,91,1815,3600,21226967027,8,1⟩],
 [⟨11,91,1881,3600,22571556595,9,7⟩],
 [⟨11,91,1947,3600,23956812244,10,7⟩],
 [⟨11,91,2013,3600,25382398152,11,7⟩],
 [⟨12,91,2079,3600,26847970205,11,8⟩],
 [⟨12,91,2145,3600,28353176503,13,8⟩],
 [⟨12,85,2211,3360,27897421349,15,7⟩,⟨86,91,3400,3600,25038724922,7,8⟩],
 [⟨13,76,2277,3000,26184503372,16,1⟩,⟨77,91,3040,3600,27245444674,7,9⟩]]
def tRN:List (List aj0):=[
 [⟨1,45,0,0,0,0,0⟩],
 [⟨2,45,0,0,0,0,0⟩],
 [⟨2,45,0,0,0,0,0⟩],
 [⟨2,45,0,0,0,0,0⟩],
 [⟨3,45,0,0,0,0,0⟩],
 [⟨3,45,0,0,0,0,0⟩],
 [⟨3,45,0,0,0,0,0⟩],
 [⟨4,45,0,0,0,0,0⟩],
 [⟨4,45,0,0,0,0,0⟩],
 [⟨4,45,0,0,0,0,0⟩],
 [⟨5,45,0,0,0,0,0⟩],
 [⟨5,45,759,1760,2089154201,4,1⟩],
 [⟨5,45,825,1760,2312096511,4,1⟩],
 [⟨6,45,891,1760,2546727783,1,1⟩],
 [⟨6,45,957,1760,2793107126,1,1⟩],
 [⟨6,45,1023,1760,3051240563,1,1⟩]]
theorem tRY:aSi corner tRM tRN=true :=Kq
def tR6:List (List aj0):=[
 [⟨1,24,33,920,150896808,4,1⟩,⟨25,94,960,3720,455606162,1,1⟩],
 [⟨2,94,99,3720,774373484,4,1⟩],
 [⟨2,94,165,3720,1022046806,4,4⟩],
 [⟨2,94,231,3720,1293039636,4,4⟩],
 [⟨3,94,297,3720,1592075354,4,4⟩],
 [⟨3,94,363,3720,1922831931,4,4⟩],
 [⟨3,94,429,3720,2288107681,4,5⟩],
 [⟨4,94,495,3720,2689982813,4,5⟩],
 [⟨4,94,561,3720,3129970195,4,5⟩],
 [⟨4,94,627,3720,3609145594,4,5⟩],
 [⟨5,94,693,3720,4128253616,5,6⟩],
 [⟨5,94,759,3720,4687790381,5,6⟩],
 [⟨5,86,825,3400,4909021847,5,1⟩,⟨87,94,3440,3720,4428655876,5,6⟩],
 [⟨6,84,891,3320,5386630533,5,1⟩,⟨85,94,3360,3720,4965637645,1,6⟩],
 [⟨6,78,957,3080,5624774517,5,1⟩,⟨79,94,3120,3720,5536937871,1,6⟩],
 [⟨6,74,1023,2920,5943514256,5,1⟩,⟨75,94,2960,3720,6142547137,1,6⟩],
 [⟨7,75,1089,2960,6618192515,5,1⟩,⟨76,94,3000,3720,6782405854,1,6⟩],
 [⟨7,73,1155,2880,7080759057,6,1⟩,⟨74,94,2920,3720,7456415829,1,6⟩],
 [⟨7,71,1221,2800,7536949092,6,1⟩,⟨72,94,2840,3720,8164448814,1,7⟩],
 [⟨8,78,1287,3080,8938125966,6,1⟩,⟨79,94,3120,3720,8906352851,1,7⟩],
 [⟨8,81,1353,3200,10047393276,7,1⟩,⟨82,94,3240,3720,9681957010,6,7⟩],
 [⟨8,80,1419,3160,10744695900,8,1⟩,⟨81,94,3200,3720,10491074940,6,7⟩],
 [⟨9,84,1485,3320,12145925411,8,6⟩,⟨85,94,3360,3720,11333507547,6,7⟩],
 [⟨9,83,1551,3280,12921848546,9,6⟩,⟨84,94,3320,3720,12209045032,6,7⟩],
 [⟨9,76,1617,3000,12729267496,9,1⟩,⟨77,94,3040,3720,13117468435,6,8⟩],
 [⟨10,77,1683,3040,13796581362,10,1⟩,⟨78,94,3080,3720,14058550831,6,8⟩],
 [⟨10,68,1749,2680,13026865191,11,1⟩,⟨69,94,2720,3720,15032058235,6,8⟩],
 [⟨10,91,1815,3600,21120575302,10,1⟩,⟨92,94,3640,3720,18260704704,1,6⟩],
 [⟨11,92,1881,3640,22708506866,11,6⟩,⟨93,94,3680,3720,19426738730,6,6⟩],
 [⟨11,82,1947,3240,21501673594,12,1⟩,⟨83,94,3280,3720,20628282306,1,6⟩],
 [⟨11,70,2013,2760,19431975988,13,1⟩,⟨71,94,2800,3720,22136981109,1,6⟩],
 [⟨12,63,2079,2480,18446088617,14,1⟩,⟨64,94,2520,3720,25093117988,1,7⟩],
 [⟨12,35,2145,2145,14241489783,15,1⟩,⟨36,94,2145,3720,29186484010,10,7⟩],
 [⟨12,23,2278,2278,13679903326,16,8⟩,⟨24,94,2211,3720,30787369555,15,7⟩]]
def tR7:List (List aj0):=[
 [⟨1,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨5,47,693,1840,1891938606,4,1⟩],
 [⟨5,47,759,1840,2109606839,4,1⟩],
 [⟨5,47,825,1840,2339731486,4,1⟩],
 [⟨6,47,891,1840,2582428597,4,1⟩],
 [⟨6,47,957,1840,2837750884,4,1⟩],
 [⟨6,47,1023,1840,3105697527,4,1⟩]]
theorem tR3:aSi rVw tR6 tR7=true :=Kq
def tRS:List (List aj0):=[
 [⟨1,13,33,480,217347877,4,1⟩,⟨14,95,520,3760,507666888,1,1⟩],
 [⟨2,95,99,3760,860148298,4,1⟩],
 [⟨2,95,165,3760,1130013152,4,1⟩],
 [⟨2,95,231,3760,1421585212,1,1⟩],
 [⟨3,95,297,3760,1739534126,1,1⟩],
 [⟨3,95,363,3760,2087611734,4,1⟩],
 [⟨3,95,429,3760,2468778150,4,1⟩],
 [⟨4,95,495,3760,2885322118,4,1⟩],
 [⟨4,95,561,3760,3338979386,4,1⟩],
 [⟨4,95,627,3760,3831041633,4,1⟩],
 [⟨5,95,693,3760,4362450580,4,1⟩],
 [⟨5,95,759,3760,4933875629,4,1⟩],
 [⟨5,95,825,3760,5545775813,5,1⟩],
 [⟨6,95,891,3760,6198448181,5,1⟩],
 [⟨6,88,957,3480,6458808023,5,1⟩,⟨89,95,3520,3760,5771974558,1,1⟩],
 [⟨6,82,1023,3240,6719645485,5,1⟩,⟨83,95,3280,3760,6387219365,1,1⟩],
 [⟨7,82,1089,3240,7386896696,5,1⟩,⟨83,95,3280,3760,7036818865,1,1⟩],
 [⟨7,78,1155,3080,7740444027,5,1⟩,⟨79,95,3120,3760,7720724991,1,1⟩],
 [⟨7,75,1221,2960,8149954189,6,1⟩,⟨76,95,3000,3760,8438851079,1,1⟩],
 [⟨8,80,1287,3160,9382322870,6,1⟩,⟨81,95,3200,3760,9191079756,1,1⟩],
 [⟨8,79,1353,3120,10049267277,6,1⟩,⟨80,95,3160,3760,9977268946,1,1⟩],
 [⟨8,81,1419,3200,11109450850,7,1⟩,⟨82,95,3240,3760,10797256478,1,1⟩],
 [⟨9,91,1485,3600,13356910145,7,1⟩,⟨92,95,3640,3760,11650863614,1,1⟩],
 [⟨9,87,1551,3440,13766254825,8,1⟩,⟨88,95,3480,3760,12537897778,1,1⟩],
 [⟨9,85,1617,3360,14440210874,8,1⟩,⟨86,95,3400,3760,13458154674,1,6⟩],
 [⟨10,90,1683,3560,16328883258,9,1⟩,⟨91,95,3600,3760,14411419927,1,6⟩],
 [⟨10,84,1749,3320,16304074221,10,1⟩,⟨85,95,3360,3760,15397470376,1,6⟩],
 [⟨10,95,1815,3760,22378032673,9,1⟩],
 [⟨11,95,1881,3760,23788815113,9,1⟩],
 [⟨11,95,1947,3760,25242481292,10,1⟩],
 [⟨11,95,2013,3760,26738707994,11,1⟩],
 [⟨12,93,2079,3680,27685708831,12,1⟩,⟨94,95,3720,3760,23681591191,1,1⟩],
 [⟨12,83,2145,3280,26087391048,13,1⟩,⟨84,95,3320,3760,25005098840,1,1⟩],
 [⟨12,68,2211,2680,22480026880,13,1⟩,⟨69,95,2720,3760,28381557270,1,1⟩]]
def tRT:List (List aj0):=[
 [⟨1,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨2,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨3,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨4,47,0,0,0,0,0⟩],
 [⟨5,47,0,0,0,0,0⟩],
 [⟨5,47,759,1840,2251478730,4,1⟩],
 [⟨5,47,825,1840,2488013919,4,1⟩],
 [⟨6,47,891,1840,2736678107,1,1⟩],
 [⟨6,47,957,1840,2997568489,1,1⟩],
 [⟨6,47,1023,1840,3270726286,1,1⟩]]
theorem tR1:aSi medium tRS tRT=true :=Kq
def tRO:List (List aj0):=[
 [⟨1,25,33,960,156314037,4,1⟩,⟨26,97,1000,3840,469478732,1,1⟩],
 [⟨2,97,99,3840,797966170,4,1⟩],
 [⟨2,97,165,3840,1053252967,4,1⟩],
 [⟨2,97,231,3840,1332650708,4,1⟩],
 [⟨3,97,297,3840,1641046257,4,1⟩],
 [⟨3,97,363,3840,1982245446,4,1⟩],
 [⟨3,97,429,3840,2359144503,4,4⟩],
 [⟨4,97,495,3840,2773897394,4,4⟩],
 [⟨4,97,561,3840,3228072000,4,4⟩],
 [⟨4,97,627,3840,3722784977,4,5⟩],
 [⟨5,97,693,3840,4258811383,5,5⟩],
 [⟨5,90,759,3560,4549612443,5,1⟩,⟨91,97,3600,3840,4050620118,1,5⟩],
 [⟨5,82,825,3240,4745179634,5,1⟩,⟨83,97,3280,3840,4569874272,1,5⟩],
 [⟨6,80,891,3160,5195777514,5,1⟩,⟨81,97,3200,3840,5124591599,1,5⟩],
 [⟨6,74,957,2920,5404492147,5,1⟩,⟨75,97,2960,3840,5714837313,1,5⟩],
 [⟨6,69,1023,2720,5622281645,5,1⟩,⟨70,97,2760,3840,6340609011,1,5⟩],
 [⟨7,70,1089,2760,6255879740,5,1⟩,⟨71,97,2800,3840,7001852862,1,5⟩],
 [⟨7,67,1155,2640,6587623313,6,1⟩,⟨68,97,2680,3840,7698475534,1,5⟩],
 [⟨7,65,1221,2560,6988062994,6,1⟩,⟨66,97,2600,3840,8430352994,1,5⟩],
 [⟨8,71,1287,2800,8224742611,6,1⟩,⟨72,97,2840,3840,9197337051,1,5⟩],
 [⟨8,72,1353,2840,9028961632,7,1⟩,⟨73,97,2880,3840,9999260219,1,5⟩],
 [⟨8,71,1419,2800,9628681006,7,1⟩,⟨72,97,2840,3840,10835939386,1,5⟩],
 [⟨9,74,1485,2920,10789075168,8,1⟩,⟨75,97,2960,3840,11707178559,1,5⟩],
 [⟨9,70,1551,2760,10994597670,9,1⟩,⟨71,97,2800,3840,12612770968,1,6⟩],
 [⟨9,64,1617,2520,10804041292,9,1⟩,⟨65,97,2560,3840,13552500656,1,6⟩],
 [⟨10,63,1683,2480,11364763684,10,1⟩,⟨64,97,2520,3840,14526143702,1,6⟩],
 [⟨10,53,1749,2080,10217174280,11,1⟩,⟨54,97,2120,3840,16846915255,1,6⟩],
 [⟨10,76,1815,3000,17745150174,10,1⟩,⟨77,97,3040,3840,18869555603,1,1⟩],
 [⟨11,76,1881,3000,18846925648,11,1⟩,⟨77,97,3040,3840,20076375014,1,1⟩],
 [⟨11,65,1947,2560,17110685632,12,1⟩,⟨66,97,2600,3840,22029821919,1,1⟩],
 [⟨11,52,2013,2040,14464206073,12,1⟩,⟨53,97,2080,3840,26548116835,1,5⟩],
 [⟨12,33,2079,2079,13086977885,14,1⟩,⟨34,97,2079,3840,28558609295,9,6⟩],
 [⟨12,24,2210,2210,12948537196,15,7⟩,⟨25,97,2145,3840,30173991060,14,6⟩]]
def tRP:List (List aj0):=[
 [⟨1,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨2,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨3,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨4,48,0,0,0,0,0⟩],
 [⟨5,48,693,1880,1937187801,4,1⟩],
 [⟨5,48,759,1880,2159922120,4,1⟩],
 [⟨5,48,825,1880,2395418156,4,1⟩],
 [⟨6,48,891,1880,2643803076,4,1⟩],
 [⟨6,48,957,1880,2905139434,4,1⟩]]
theorem tRZ:aSi m0p tRO tRP=true :=Kq
def tR8:List (List aj0):=[
 [⟨1,16,33,600,215741480,4,1⟩,⟨17,88,640,3480,434516807,1,1⟩],
 [⟨2,88,99,3480,738108423,4,1⟩],
 [⟨2,88,165,3480,973287570,1,4⟩],
 [⟨2,88,231,3480,1229926419,1,4⟩],
 [⟨3,88,297,3480,1512408545,1,4⟩],
 [⟨3,88,363,3480,1824164191,1,5⟩],
 [⟨3,88,429,3480,2167817718,4,5⟩],
 [⟨4,88,495,3480,2545330812,4,5⟩],
 [⟨4,88,561,3480,2958137328,4,6⟩],
 [⟨4,88,627,3480,3407261080,4,6⟩],
 [⟨5,88,693,3480,3893412714,4,6⟩],
 [⟨5,88,759,3480,4417066083,4,6⟩],
 [⟨5,88,825,3480,4978516795,4,7⟩],
 [⟨6,88,891,3480,5577926290,5,7⟩],
 [⟨6,88,957,3480,6215354678,5,7⟩],
 [⟨6,88,1023,3480,6890785075,5,7⟩],
 [⟨7,88,1089,3480,7604141603,5,7⟩],
 [⟨7,88,1155,3480,8355302729,5,7⟩],
 [⟨7,88,1221,3480,9144111159,6,7⟩],
 [⟨8,88,1287,3480,9970381228,6,7⟩],
 [⟨8,88,1353,3480,10833904422,6,8⟩],
 [⟨8,88,1419,3480,11734453547,6,8⟩],
 [⟨9,88,1485,3480,12671785872,7,8⟩],
 [⟨9,88,1551,3480,13645645530,7,8⟩],
 [⟨9,88,1617,3480,14655765347,7,8⟩],
 [⟨10,88,1683,3480,15701868248,8,8⟩],
 [⟨10,88,1749,3480,16783668335,8,8⟩],
 [⟨10,88,1815,3480,20395158832,7,1⟩],
 [⟨11,88,1881,3480,21690279918,8,1⟩],
 [⟨11,88,1947,3480,23024387723,8,6⟩],
 [⟨11,88,2013,3480,24397137786,9,6⟩],
 [⟨12,88,2079,3480,25808177616,9,6⟩],
 [⟨12,88,2145,3480,27257147123,10,6⟩],
 [⟨12,88,2211,3480,28743678952,11,7⟩],
 [⟨13,88,2277,3480,30267398754,12,7⟩]]
def tR9:List (List aj0):=[
 [⟨1,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨2,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨3,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨4,44,0,0,0,0,0⟩],
 [⟨5,44,693,1720,1791568191,1,1⟩],
 [⟨5,44,759,1720,1995787491,1,1⟩],
 [⟨5,44,825,1720,2211416190,1,1⟩],
 [⟨6,44,891,1720,2438549794,1,1⟩],
 [⟨6,44,957,1720,2677223602,1,1⟩],
 [⟨6,44,1023,1720,2927421663,1,1⟩]]
theorem tR4:aSi tKf tR8 tR9=true :=Kq
def tSa:List (List aj0):=[
 [⟨1,30,33,1160,169388678,4,1⟩,⟨31,90,1200,3560,445626506,1,1⟩],
 [⟨2,90,99,3560,429107919,1,5⟩],
 [⟨2,90,165,3560,997907882,1,1⟩],
 [⟨2,90,231,3560,1260835254,1,1⟩],
 [⟨3,90,297,3560,1550161018,1,1⟩],
 [⟨3,90,363,3560,1869402907,1,1⟩],
 [⟨3,90,429,3560,2221256755,4,4⟩],
 [⟨4,90,495,3560,2607741665,4,4⟩],
 [⟨4,90,561,3560,3030337025,4,5⟩],
 [⟨4,90,627,3560,3490102463,4,5⟩],
 [⟨5,90,693,3560,3987776695,4,5⟩],
 [⟨5,90,759,3560,4523855593,4,5⟩],
 [⟨5,90,825,3560,5098652110,4,5⟩],
 [⟨6,90,891,3560,5712341458,5,5⟩],
 [⟨6,90,957,3560,6364994800,5,5⟩],
 [⟨6,90,1023,3560,7056604244,5,5⟩],
 [⟨7,90,1089,3560,7787101347,5,5⟩],
 [⟨7,90,1155,3560,8556370831,5,5⟩],
 [⟨7,90,1221,3560,9364260779,6,5⟩],
 [⟨8,90,1287,3560,10210590237,6,5⟩],
 [⟨8,90,1353,3560,11095154914,6,5⟩],
 [⟨8,90,1419,3560,12017731475,7,6⟩],
 [⟨9,90,1485,3560,12978080793,7,6⟩],
 [⟨9,90,1551,3560,13975950427,7,6⟩],
 [⟨9,90,1617,3560,15011076507,8,6⟩],
 [⟨10,90,1683,3560,16083185196,8,6⟩],
 [⟨10,90,1749,3560,17191993805,9,6⟩],
 [⟨10,90,1815,3560,20892657913,7,1⟩],
 [⟨11,90,1881,3560,22220373187,8,1⟩],
 [⟨11,31,2298,2298,7026720355,28,8⟩,⟨32,90,1947,3560,15114955287,20,19⟩],
 [⟨11,34,2517,2517,7958095660,32,9⟩,⟨35,90,2013,3560,16048450513,24,20⟩],
 [⟨12,33,2724,2724,8658139496,36,10⟩,⟨34,54,2079,2120,9879500201,39,10⟩,⟨55,90,2160,3560,16686289017,14,21⟩],
 [⟨12,31,3025,3025,9431120191,34,11⟩,⟨32,59,2339,2339,11045028391,44,11⟩,⟨60,90,2360,3560,17154863945,14,23⟩],
 [⟨12,20,3472,3472,10226231973,23,19⟩,⟨21,30,2941,2941,9894596600,33,16⟩,⟨31,58,2609,2609,11918998318,51,12⟩,⟨59,90,2320,3560,18553875113,20,27⟩]]
def tSb:List (List aj0):=[
 [⟨1,45,0,0,0,0,0⟩],
 [⟨2,45,0,0,0,0,0⟩],
 [⟨2,45,0,0,0,0,0⟩],
 [⟨2,45,0,0,0,0,0⟩],
 [⟨3,45,0,0,0,0,0⟩],
 [⟨3,45,0,0,0,0,0⟩],
 [⟨3,45,0,0,0,0,0⟩],
 [⟨4,45,0,0,0,0,0⟩],
 [⟨4,45,0,0,0,0,0⟩],
 [⟨4,45,0,0,0,0,0⟩],
 [⟨5,45,693,1760,1836046592,1,1⟩],
 [⟨5,45,759,1760,2045296761,1,1⟩],
 [⟨5,45,825,1760,2266265185,1,1⟩],
 [⟨6,45,891,1760,2499058380,1,1⟩],
 [⟨6,45,957,1760,2743721434,1,1⟩],
 [⟨6,45,1023,1760,3000247171,1,1⟩]]
theorem tR5:aSi tKg tSa tSb=true :=Kq
def tRQ:List (List aj0):=[
 [⟨1,32,33,1240,177606295,4,1⟩,⟨33,92,1280,3640,456996370,1,1⟩],
 [⟨2,92,99,3640,776098527,4,1⟩],
 [⟨2,92,165,3640,1023062398,1,1⟩],
 [⟨2,92,231,3640,1292374919,1,1⟩],
 [⟨3,92,297,3640,1588629774,1,1⟩],
 [⟨3,92,363,3640,1915432389,1,1⟩],
 [⟨3,92,429,3640,2275550824,4,1⟩],
 [⟨4,92,495,3640,2671062644,4,1⟩],
 [⟨4,92,561,3640,3103493914,4,1⟩],
 [⟨4,92,627,3640,3573941193,4,1⟩],
 [⟨5,92,693,3640,4083172286,4,1⟩],
 [⟨5,92,759,3640,4631705967,4,1⟩],
 [⟨5,92,825,3640,5219873287,4,1⟩],
 [⟨6,92,891,3640,5847863846,5,1⟩],
 [⟨6,92,957,3640,6515760365,5,1⟩],
 [⟨6,92,1023,3640,7223564344,5,1⟩],
 [⟨7,92,1089,3640,7971215092,5,1⟩],
 [⟨7,92,1155,3640,8758603834,5,1⟩],
 [⟨7,92,1221,3640,9585584210,6,1⟩],
 [⟨8,92,1287,3640,10451980114,6,1⟩],
 [⟨8,92,1353,3640,11357591567,6,1⟩],
 [⟨8,92,1419,3640,12302199152,7,1⟩],
 [⟨9,92,1485,3640,13285567373,7,5⟩],
 [⟨9,92,1551,3640,14307447207,7,5⟩],
 [⟨9,92,1617,3640,15367578071,8,5⟩],
 [⟨10,92,1683,3640,16465689320,8,5⟩],
 [⟨10,92,1749,3640,17601501413,9,5⟩],
 [⟨10,25,1924,1924,5434508881,20,7⟩,⟨26,92,1815,3640,13645010005,13,7⟩],
 [⟨11,31,2051,2051,6352787851,23,6⟩,⟨32,92,1881,3640,14546836809,13,7⟩],
 [⟨11,24,2201,2201,6471048280,26,8⟩,⟨25,92,1947,3640,15476197365,25,7⟩],
 [⟨11,37,2376,2376,8062431684,29,7⟩,⟨38,92,2013,3640,16432854513,15,7⟩],
 [⟨12,35,2516,2516,8619910640,33,7⟩,⟨36,92,2079,3640,17416567646,21,7⟩],
 [⟨12,45,2703,2703,10203846902,37,7⟩,⟨46,92,2145,3640,18427092732,16,8⟩]]
def tRR:List (List aj0):=[
 [⟨1,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨2,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨3,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨4,46,0,0,0,0,0⟩],
 [⟨5,46,693,1800,1881226103,1,1⟩],
 [⟨5,46,759,1800,2095540850,1,1⟩],
 [⟨5,46,825,1800,2321879686,1,1⟩],
 [⟨6,46,891,1800,2560360322,1,1⟩],
 [⟨6,46,957,1800,2811037786,1,1⟩]]
theorem tR0:aSi tKa tRQ tRR=true :=Kq
theorem complete:Complete:=by
 intro W hw
 have hi:=hw
 simp[aQz] at hi
 rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact aSr tRW hw tR2
 · exact aSr tRW hw tRX
 · exact aSr tRW hw tRY
 · exact aSr tRW hw tR3
 · exact aSr tRW hw tR1
 · exact aSr tRW hw tRZ
 · exact aSr tRW hw tR4
 · exact aSr tRW hw tR5
 · exact aSr tRW hw tR0
end ce2.aaq
end
end
