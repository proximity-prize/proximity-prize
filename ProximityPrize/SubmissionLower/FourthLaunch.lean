import ProximityPrize.SubmissionLower.Arc037
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 56000000
set_option maxRecDepth 30000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
section
noncomputable section
namespace aaa.adI.kaK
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
theorem bgi(hy:y≤1200)(hj:j<y):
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
theorem bgj(hy:y≤1200)(hr:1349≤r)(hr':r≤2053)(hj:j<y):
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
def bfY(i:ℕ):=
 if i<63 then 1200 else
 if i<136 then 1129 else
 if i<220 then 1048 else
 if i<317 then 953 else
 if i<429 then 843 else
 if i<557 then 714 else 557
theorem bfZ(i:ℕ):bfY i≤1200:=by
 unfold bfY
 split_ifs<;>decide
theorem bf0:Antitone bfY:=by
 intro i j hij
 unfold bfY
 split_ifs<;>omega
def bgg(i:ℕ):= ∑j∈range (bfY i),aaP (bfY i) ((1349+i:ℕ):ℤ) j
theorem bmf(a n y:ℕ)(ok:∀i<n,bfY (a+i)=y):
  72*(∑i∈range (a+n),bgg i) =
   72*(∑i∈range a,bgg i)+bgf y (1349+a:ℕ) n:=by
 rw[sum_range_add,mul_add, ←bgk]
 refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi=> ?_))
 rw[bgg,ok i (mem_range.mp hi), ←Nat.add_assoc]
theorem amv:16*8947782165515≤ ∑i∈range 704,bgg i:=by
 have step0:=bmf 0 63 1200 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step1:=bmf 63 73 1129 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step2:=bmf 136 84 1048 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step3:=bmf 220 97 953 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step4:=bmf 317 112 843 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step5:=bmf 429 128 714 (by intro i h;unfold bfY;split_ifs<;>omega)
 have step6:=bmf 557 147 557 (by intro i h;unfold bfY;split_ifs<;>omega)
 refine le_of_mul_le_mul_left ?_ (by decide:(0:ℤ)<72)
 rw[show 704=557+147 by decide,step6,
   show 557=429+128 by decide,step5,
   show 429=317+112 by decide,step4,
   show 317=220+97 by decide,step3,
   show 220=136+84 by decide,step2,
   show 136=63+73 by decide,step1,
   show 63=0+63 by decide,step0]
 rw[sum_range_zero]
 decide+kernel
theorem bge:
  (8947782165515:ℤ) ≤
   ∑i∈range 704, ∑j∈range (bfY i), ∑_d∈range (j/2+1), ∑s∈range (1642-j),
    ((release (1349+i) j s:ℤ)-(aK5 (bfY i) (1349+i) j s:ℤ)):=by
 have hh:=amv
 unfold bgg at hh
 have h:=sum_le_sum (s:=range 704) (fun i hi=>
  sum_le_sum (s:=range (bfY i)) (fun j hj=>bgj (r:=1349+i) (bfZ i)
   (by omega) (by rw[mem_range] at hi;omega) (mem_range.mp hj)))
 simp only[←Finset.mul_sum] at h
 exact le_of_mul_le_mul_left (hh.trans h) (by decide:(0:ℤ)<16)
end aaa.adI.kaK
end
end
section
section ShortCost
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.kaK
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
@[irreducible] def bfB:=entries 7619 3284 3284
def bfR(n g:ℕ):=n≤6915∨g≤3284-bfY (7619-n)
@[irreducible] def kept:=bfB.filter fun x=>bfR x.degree (x 1+x 2+x 3)
def old(x:Shape):=ajE 3284 3284 5684 x
def bfX(x:Shape):=
 if x.degree≤6915 then old x else
 max (old x) (5684-(x 0+3*(3284-bfY (7619-x.degree)-(x 1+x 2+x 3))))
def aKV(x:Shape):=if x∈kept then bfX x else 0
def diff(x:Shape):ℤ:=(old x:ℤ)-(aKV x:ℤ)
theorem bfO(x:Shape):5684-(x 0+3*(3284-ord x))≤old x:=by
 rw[ad8,old,ajE,asd.fee,asd.auT,asd.aaK,asd.limit]
 exact Nat.sub_le_sub_left (Nat.add_le_add_left
  (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _
abbrev Tag:=Σ _i:ℕ,Σ _j:ℕ,ℕ×ℕ
@[irreducible] def bfP:Finset Tag:=
 (range 704).sigma fun i=>(range (bfY i)).sigma fun j=>
  range (j/2+1) ×ˢ range (1642-j)
def point(i j d s:ℕ):Shape:=
 vec (4335-i+s+j) (3284-s-2*j+d) (j-2*d) d
def toPoint(z:Tag):=point z.1 z.2.1 z.2.2.1 z.2.2.2
def bfN(x:Shape):Tag:=
 ⟨7619-x.degree,x 2+2*x 3,x 3,3284-ord x⟩
theorem bfC:⟨i,j,d,s⟩∈bfP↔
  i<704∧j<(bfY i)∧d<j/2+1∧s<(1642-j):=by
 unfold bfP
 simp only[mem_sigma,mem_product,mem_range]
theorem bf3(hi:i<704)(hj:j<(bfY i))(hd:d<j/2+1)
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
theorem covered(hx:x∈bfB)(ht:6915<x.degree)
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
theorem bf2(hi:i<704)(hj:j<(bfY i))(hd:d<j/2+1)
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
 rw[diff,aKV,release,aK5,bfX,hj₀,hg,ha,hi₀,ite_eq_right (by omega:¬7619-i≤6915)]
 by_cases h:(bfY i)≤ s+j
 · rw[ite_eq_left h,ite_eq_left (hk.mpr h)]
   omega
 rw[ite_eq_right h,ite_eq_right (mt hk.mp h)]
 omega
theorem bfJ:
  (8947782165515:ℤ)≤ ∑x∈bfB,diff x:=by
 have hh:Set.InjOn toPoint ↑bfP:=fun x hx y hy h=>
  (bfQ hx).symm.trans ((congrArg bfN h).trans (bfQ hy))
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
  auA (fun _ hx hn=>bf1 hx hn))
 rw[sum_image hh]
 refine le_trans ?_ (show(∑i∈range 704, ∑j∈range (bfY i), ∑d∈range (j/2+1), ∑s∈range (1642-j),diff (point i j d s))≤ ∑z∈bfP,diff (toPoint z) from ?_)
 swap
 · unfold bfP
   simp only[Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
 refine bge.trans (sum_le_sum fun i hi=>sum_le_sum fun j hj=>
  sum_le_sum fun d hd=>sum_le_sum fun s hs=> ?_)
 exact bf2 (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)
theorem bfF:
  8947782165515 + ∑x∈kept,bfX x≤cost 7619 3284 3284 5684:=by
 have h:=bfJ
 have hp: ∑x∈bfB,aKV x= ∑x∈kept,bfX x:=by
  have hk:kept⊆bfB:=by rw[kept];exact filter_subset _ _
  rw[←sum_subset hk (f:=aKV) (fun x _ hx=>by rw[aKV,ite_eq_right hx])]
  exact sum_congr rfl fun x hx=>by rw[aKV,ite_eq_left hx]
 rw[show cost 7619 3284 3284 5684= ∑x∈bfB,old x from by rw[bfB];rfl,←hp]
 unfold diff at h
 rw[sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
 omega
end aaa.adI.kaK
end
end ShortCost
section ShortBridge
noncomputable section
namespace aaa.adI.kaK
open aaa.adI.bfA (bfV skipped bf9)
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def offset (n : ℕ) := if n ≤ 6915 then 0 else n-(3284-bfY (7619-n))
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
       have:q≤6915∨i=q-(3284-bfY (7619-q)):=by unfold i offset;split<;>omega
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
theorem aln:aav 5684+8947782165515≤cost 7619 3284 3284 5684:=by
 rw[add_comm]
 refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx=>bfL hx)) _) ?_
 exact bfF
theorem bfI[Fintype ι](pin msg:ι→k)(d n:ℕ):
  aFJ 7619 3284 3284 d n+3*aFJ 7556 1199 1199 d n +
   3*aFJ 7483 1128 1128 d n +
   3*aFJ 7399 1047 1047 d n +
   3*aFJ 7302 952 952 d n +
   3*aFJ 7190 842 842 d n +
   3*aFJ 7062 713 713 d n +
   3*aFJ 6915 556 556 d n +
   Fintype.card ι*8947782165515 ≤
  3*aFJ 7619 1199 1199 d n +
   3*aFJ 7556 1128 1128 d n +
   3*aFJ 7483 1047 1047 d n +
   3*aFJ 7399 952 952 d n +
   3*aFJ 7302 842 842 d n +
   3*aFJ 7190 713 713 d n +
   3*aFJ 7062 556 556 d n +
   Fintype.card ι*cost 7619 3284 3284 5684 +
   finrank k (aHu pin msg 5684 7619 3284 3284 d n):=by
 have he:=bfK pin msg 5684 d n
 have hs:=Nat.mul_le_mul_left (Fintype.card ι) aln
 rw[Nat.mul_add] at hs
 have hl0:=bfV (by decide:3284≤7556) (by decide:7556≤7619)
  (by decide:2084+1199+1=3284) d n
 have hl1:=bfV (by decide:3284≤7483) (by decide:7483≤7556)
  (by decide:2155+1128+1=3284) d n
 have hl2:=bfV (by decide:3284≤7399) (by decide:7399≤7483)
  (by decide:2236+1047+1=3284) d n
 have hl3:=bfV (by decide:3284≤7302) (by decide:7302≤7399)
  (by decide:2331+952+1=3284) d n
 have hl4:=bfV (by decide:3284≤7190) (by decide:7190≤7302)
  (by decide:2441+842+1=3284) d n
 have hl5:=bfV (by decide:3284≤7062) (by decide:7062≤7190)
  (by decide:2570+713+1=3284) d n
 have hl6:=bfV (by decide:3284≤6915) (by decide:6915≤7062)
  (by decide:2727+556+1=3284) d n
 have hx:(∑x∈bfB \ kept,(n-d*x.degree)) +
   bfS d n=aFJ 7619 3284 3284 d n:=by
  have hk:kept⊆bfB:=by rw[kept];exact filter_subset ..
  rw[bfS,tiles,sum_sdiff hk,aFJ,bfB]
 have hu:bfB \ kept⊆skipped 7619 3284 7556 2084 ∪
   skipped 7556 3284 7483 2155 ∪
   skipped 7483 3284 7399 2236 ∪
   skipped 7399 3284 7302 2331 ∪
   skipped 7302 3284 7190 2441 ∪
   skipped 7190 3284 7062 2570 ∪
   skipped 7062 3284 6915 2727:=by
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
 have hm1:=bgb (skipped 7619 3284 7556 2084)
  (skipped 7556 3284 7483 2155) (fun x=>n-d*x.degree)
 have hm2:=bgb (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155)
  (skipped 7483 3284 7399 2236) (fun x=>n-d*x.degree)
 have hm3:=bgb (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236)
  (skipped 7399 3284 7302 2331) (fun x=>n-d*x.degree)
 have hm4:=bgb (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236 ∪ skipped 7399 3284 7302 2331)
  (skipped 7302 3284 7190 2441) (fun x=>n-d*x.degree)
 have hm5:=bgb (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236 ∪ skipped 7399 3284 7302 2331 ∪ skipped 7302 3284 7190 2441)
  (skipped 7190 3284 7062 2570) (fun x=>n-d*x.degree)
 have hm6:=bgb (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236 ∪ skipped 7399 3284 7302 2331 ∪ skipped 7302 3284 7190 2441 ∪ skipped 7190 3284 7062 2570)
  (skipped 7062 3284 6915 2727) (fun x=>n-d*x.degree)
 omega
end aaa.adI.kaK
end
end ShortBridge
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.kaK
open aaa.Biv Module
theorem kaR:∀{K₀ I:Type} [Field K₀][Fintype I](pin msg:I→K₀),
  Fintype.card I=262144 →
   16660167134212416409≤finrank K₀ (aHu pin msg 5656 7619 3284 3284 131961 (5656*178276)):=
 @aaa.adH.Tilt.Mix.aSR
end aaa.adI.kaK
end
section
/-! The smaller interpolation scale produces an independent physical equation of degree at most 7619. -/
set_option backward.isDefEq.respectTransparency false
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
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 [CharP E 2130706433]{σ:ℚ}
def kaN(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a j:ℕ)(F:MvPolynomial Coord E):=
 F.totalDegree≤a∧abo Fin.val 110 F∧aeU k F∧ ∀x∈T,F∈afE (y x) j
def kaO(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a:ℕ)(H:MvPolynomial Coord E):=
 ∃F,F∉Ideal.span {H}∧F.totalDegree≤a∧abo Fin.val 110 F∧aeU k F∧ ∀x∈T,eval (y x) F=0
theorem kaN.lower(h:kaN k T y a (j+1) F):kaN k T y a j F:=
 ⟨h.1,h.2.1,h.2.2.1,fun x hx=>al0 _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩
theorem kaN.diff(h:kaN k T y a (j+1) F):kaN k T y a j (pderiv 3 F):=by
 refine⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),aFg h.2.2.1,fun x hx=>aBG 3 (h.2.2.2 x hx)⟩
 exact acP (((abo.acJ h.1).pd _).mono (Nat.sub_le ..))
theorem kaN.extract(h:kaN k T y a (j+1) F)(hh:Prime H)
  (hd:pderiv 3 H≠0)(hj:j<2130706433)(hf:¬H^(j+1)∣F):
  kaO k T y a H:=by
 induction j generalizing F with
 | zero=>
  rw[zero_add,pow_one] at hf
  refine⟨F,fun he=>hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx=> ?_⟩
  rw[←aeval_eq_eval,←afF]
  exact h.2.2.2 x hx
 | succ j ih=>
  by_cases hn:H^(j+1)∣F
  · exact ih h.diff (by omega) (aEA hh hd (by omega) hj hf hn)
  exact ih h.lower (by omega) hn
theorem aCO.kaM(h:aCO T y a w a (kaN k T y a) σ)
  (hp:aB4 D T y a w r t z)(hH:TypeCap H b u)(hd:pderiv 3 H≠0)
  (hc:IsRelPrime D H)(ha:a≤2130706433)
  (hs:(aDE a w b u r t z a:ℚ)<σ):
  kaO k T y a H:=by
 obtain⟨j,hj,F,hF,hn⟩:=h.extra hp hH hc hs
 exact hF.extract hH.prime hd (hj.trans_le ha) hn
end aaa.aeP
end
end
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
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
def hLV:ℚ:=43833660221348959227106596/46315
def kaQ(m j:ℕ):=m*178276-46315*j
def kaU(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(m a w j:ℕ):=
 bfj E (aSW ρ) (word ρ fam) m a w 131961 (kaQ m j)
theorem kaV(hf:F∈aHu (aSW ρ) (word ρ fam) m a w w 131961 (kaQ m j))
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961)
  (hz:z∈fam.aaR):toE F∈afE (ajD E ρ fam z) (j+1):=by
 by_cases hh:0<kaQ m j
 · obtain⟨hp,ha⟩:=aGp.mp hf
   have ht:=((aGA hh).mp hp).2
   exact bfg (g:=46315) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
 rw[Nat.eq_zero_of_not_pos hh,aHx,Submodule.mem_bot] at hf
 rw[hf,map_zero]
 exact zero_mem _
theorem kaT(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961)(m a w j:ℕ):
  aCN fam.aaR (ajD E ρ fam) a w (j+1) (kaU E ρ fam m a w j):=by
 refine⟨bfk,?_⟩
 intro R hR z hz
 have hs:kaU E ρ fam m a w j≤(afE (ajD E ρ fam z) (j+1)).restrictScalars E:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  exact kaV hF hdeg hz
 exact hs hR
structure kaJ:Prop where
 two:∀{K₀ I:Type} [Field K₀] [Fintype I] (pin msg:I→K₀),
  Fintype.card I=262144 →
   43833660221348959227106596≤finrank K₀ (aHu pin msg 107381 144500 63000 63000 131961 (107381*178276))
theorem fSt(hf:F∈awu k 7619 3284 3284 131961 n)
  (hn:n≤5656*178276):aeU k (toE F):=by
 refine⟨F,10903,5656*178276+119*7619,⟨?_,?_⟩,by decide,rfl⟩
 · intro x hx
   obtain⟨he,ht⟩:=aGx.mp hf x hx
   have hd:=(entry.mp he).1
   omega
 intro x hx
 obtain⟨hd,hw,_⟩:=entry.mp (aGx.mp hf x hx).1
 exact Nat.add_le_add hd hw
theorem kaS(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961)(j:ℕ):
  kaU E ρ fam 5656 7619 3284 j ≤
   Submodule.span E {F | aEs k fam.aaR (ajD E ρ fam) 7619 (j+1) F}:=by
 apply Submodule.span_mono
 rintro _ ⟨F,hF,rfl⟩
 exact⟨(aCi.mp (bfo (E:=E) hF)).1,
  Finset.sup_le_iff.mp (aCi.mp (bfo (E:=E) hF)).2,
  fSt (aGp.mp hF).1 (Nat.sub_le ..),fun z hz=>kaV hF hdeg hz⟩
theorem kaP(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961)(m a w:ℕ):
  finrank k (aHu (aSW ρ) (word ρ fam) m a w w 131961 (m*178276)) ≤
   46315*∑j∈range a,finrank E (kaU E ρ fam m a w j):=by
 apply aid (fun n=>finrank k (aHu (aSW ρ) (word ρ fam) m a w w 131961 n))
  (fun j=>finrank E (kaU E ρ fam m a w j)) (m*178276) 46315 a
 · rw[aHx,finrank_bot]
 · exact fun j i hi=>bfm hi
 obtain⟨z,hz,_⟩:=fam.pair
 rw[(kaT ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
def hL8:ℚ:=16660167134212416409/46315
def hLQ(h:kaJ)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961):
  aCO fam.aaR (ajD E ρ fam) 144500 63000 144500 (fun _ _=>True) hLV where
 aDZ:=kaU E ρ fam 107381 144500 63000
 proper:=fun j _=>kaT ρ fam hdeg 107381 144500 63000 j
 rows:=fun _ _ _ _=>Submodule.subset_span trivial
 lower:=by
  have hr:=(h.two (aSW ρ) (word ρ fam) IRSProfile.card_index).trans
   (kaP (E:=E) ρ fam hdeg 107381 144500 63000)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46315)
  unfold hLV
  rw[mul_div_cancel₀ _ (by decide:(46315:ℚ)≠0)]
  exact_mod_cast hr
def hL9(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.aaR→(fam.g z).natDegree≤131961):
  aCO fam.aaR (ajD E ρ fam) 7619 3284 7619
   (aEs k fam.aaR (ajD E ρ fam) 7619) hL8 where
 aDZ:=kaU E ρ fam 5656 7619 3284
 proper:=fun j _=>kaT ρ fam hdeg 5656 7619 3284 j
 rows:=fun j _=>kaS ρ fam hdeg j
 lower:=by
  have hr:=(kaK.kaR (aSW ρ) (word ρ fam) IRSProfile.card_index).trans
   (kaP (E:=E) ρ fam hdeg 5656 7619 3284)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46315)
  unfold hL8
  rw[mul_div_cancel₀ _ (by decide:(46315:ℚ)≠0)]
  exact_mod_cast hr
end aaa.adI
end
noncomputable section
namespace aaa.Biv
open Finset adI
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 30000 in
theorem hLX:adI.kaJ:=
 ⟨@aaa.adH.Tilt.Mix.aSQ⟩
end aaa.Biv
end
noncomputable section
namespace aaa.aeP
set_option backward.isDefEq.respectTransparency false
open Finset
variable{J:Type}{S:Finset J}{w:J→ℕ}
section
variable{y h k c z d U W a κ R:ℚ}{i j N m:ℕ}
/-- Sum with two certified slopes, meeting exactly at column M. -/
theorem kaW(F:ℕ→ℚ)(hf:∀j,0≤F j)(y:ℚ)(hd:0<d)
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
def kaY(S:Finset J)(w:J→ℕ):=(∑x∈S,((w x:ℚ)-1))/(S.card:ℚ)
theorem kaZ(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ):
  0≤kaY S w∧6*d*kaY S w≤6*d+κ:=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 unfold kaY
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
theorem ka1(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (i j:ℕ):
  (j:ℚ)-i*kaY S w≤aDz S w i (i+j):=by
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
 unfold aDz kaY
 field_simp
 linarith only[he]
theorem ka3(hs:S.Nonempty)(hd:0<d)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)(i j:ℕ):
  (1+kaY S w)*d*j-i*κ≤d*aDz S w i (i+j):=by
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
 unfold aDz kaY
 field_simp
 linarith only[mul_le_mul_of_nonneg_left he hd.le,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg i)]
end
section
variable{h k c z d U W a κ A σ:ℚ}{N m M:ℕ}
theorem ka2(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hc:0≤c)(ha:0≤a)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hu:U+d*kaY S w≤k)(ha':a≤kaY S w)
  (ht:a=0∨U+κ≤k+M*a*d)(hv:U+M*d≤W)(z:ℚ)(i:ℕ)(R:ℕ):
  ∑j∈range R,aqf (z-i*k-(i+j+1:ℕ)*c-d*aDz S w i (i+j+1)) ≤
   tail (z-i*U) d-a/(1+a)*tail (z-i*W) d:=by
 have h₀ (j:ℕ):
   z-i*k-(i+j+1:ℕ)*c-d*aDz S w i (i+j+1)≤z-i*U-(j+1:ℕ)*d:=by
  rw[Nat.add_assoc]
  linarith only[mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg i),
   mul_le_mul_of_nonneg_left (ka1 hs hw i (j+1)) hd.le,
   show(0:ℚ)≤(i+(j+1):ℕ)*c by positivity]
 have h₁ (j:ℕ):
   aqf (z-i*k-(i+(M*i+j)+1:ℕ)*c-d*aDz S w i (i+(M*i+j)+1)) ≤
    aqf (z-i*U-(M*i:ℕ)*d-(j+1:ℕ)*((1+a)*d)):=by
  apply aC9
  rcases ht with hz|ht
  · subst a
    refine(h₀ (M*i+j)).trans ?_
    push_cast;linarith only
  have h':=ka3 hs hd hb i (M*i+j+1)
  rw[Nat.add_assoc i]
  have h₂:=mul_le_mul_of_nonneg_right ha' (show(0:ℚ)≤d*(M*i+j+1:ℕ) by positivity)
  have h₃:=mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg i:(0:ℚ)≤ i)
  have h₄:(0:ℚ)≤(i+(M*i+j+1):ℕ)*c:=by positivity
  push_cast at h' h₂ h₄ ⊢
  linarith only[h',h₂,h₃,h₄]
 refine(kaW _ (fun _=>aDa _) (z-i*U) hd ha (M*i) R
  (fun j=>aC9 (h₀ j)) h₁).trans ?_
 refine sub_le_sub_left (mul_le_mul_of_nonneg_left (ah2 ?_ hd) (by positivity)) _
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i:(0:ℚ)≤ i)]
theorem ka0(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hc:0≤c)(ha:0≤a)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hu:U+d*kaY S w≤k)(ha':a≤kaY S w)
  (ht:a=0∨U+κ≤k+M*a*d)(hv:U+M*d≤W)(z:ℚ)(N:ℕ)(h:ℚ):
  aDx h k c z d N S w≤(aaL h z U N-a/(1+a)*aaL h z W N)/d:=by
 have hh:=sum_le_sum (s:=range N)
  (fun i _=>ka2 hs hw hd hc ha hb hu ha' ht hv z i 144500)
 unfold aDx aDy aDU
 simp only[←sum_div]
 refine(div_le_div_of_nonneg_right hh (by positivity:(0:ℚ)≤6*720*h^2)).trans_eq ?_
 unfold tail aum
 rw[sum_sub_distrib,←mul_sum,←sum_div,←sum_div,aaL,aaL,powers,powers]
 ring
end
end aaa.aeP
end
noncomputable section
namespace aaa.aaq
set_option backward.isDefEq.respectTransparency false
open aeP Finset
structure hNL where
 hi:ℕ
 cut:ℕ
 before:ℕ
 far:ℕ
variable{h k c z d f κ n m A L p:ℕ}{B:hNL}{σ:ℚ}
def hNL.test(B:hNL)(L A h k z d f κ n p:ℕ):=
 0<B.before∧0<B.far ∧
 B.before*f*1000+d*B.hi≤k*f*1000 ∧
 (p=0∨(B.before+κ)*f*1000≤k*f*1000+B.cut*p*d) ∧
 B.before*f+B.cut*d≤B.far*f ∧
 A*aRW h*d*(1000+p)+(1000+p)*aR3 z B.before n 4*f <
  L*aRW h*d*(1000+p)+p*aR3 z B.far n 4*f
instance ka4:Decidable (B.test L A h k z d f κ n p):=by
 unfold hNL.test
 infer_instance
theorem hNL.sound(ht:B.test L A h k z d f κ n p)
  (hh:0<h)(hd:0<d)(hf:0<f)
  {J:Type}{S:Finset J}{w:J→ℕ}
  (hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hb:((d:ℚ)/f)*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hl:(p:ℚ)/1000≤kaY S w)(hr:kaY S w≤(B.hi:ℚ)/1000)(c:ℕ):
  (A:ℚ)+aDx h k c z ((d:ℚ)/f) n S w<L:=by
 obtain⟨hu,hv,h₁,h₂,h₃,h₄⟩:=ht
 have hf':(0:ℚ)<f:=by positivity
 have hd':(0:ℚ)<d:=by positivity
 have hr':0<(d:ℚ)/f:=by positivity
 have h₁':(B.before:ℚ)+d/(f:ℚ)*kaY S w≤k:=by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hr'.le)) ?_
  have hi:(B.before:ℚ)*f*1000+d*B.hi≤(k:ℚ)*f*1000:=by exact_mod_cast h₁
  field_simp
  linarith only[hi]
 have h₂':(p:ℚ)/1000=0∨(B.before:ℚ)+κ≤k+B.cut*((p:ℚ)/1000)*((d:ℚ)/f):=by
  rcases h₂ with eq|ineq
  · left;simp[eq]
  right
  have hi:((B.before:ℚ)+κ)*f*1000≤(k:ℚ)*f*1000+B.cut*(p:ℚ)*d:=by exact_mod_cast ineq
  field_simp
  linarith only[hi]
 have h₃':(B.before:ℚ)+B.cut*((d:ℚ)/f)≤B.far:=by
  have hi:(B.before:ℚ)*f+B.cut*(d:ℚ)≤B.far*(f:ℚ):=by exact_mod_cast h₃
  field_simp
  linarith only[hi]
 have he:=ka0 hs hw hr' (Nat.cast_nonneg c) (by positivity:0≤(p:ℚ)/1000)
  hb h₁' hl h₂' h₃' z n h
 refine lt_of_le_of_lt (add_le_add le_rfl he) ?_
 rw[aRP hu,aRP hv]
 have h₄':(A:ℚ)*aRW h*d*(1000+p)+(1000+(p:ℚ))*aR3 z B.before n 4*f <
   (L:ℚ)*aRW h*d*(1000+p)+(p:ℚ)*aR3 z B.far n 4*f:=by exact_mod_cast h₄
 have hn:(0:ℚ)<aRW h:=by unfold aRW;positivity
 field_simp
 linarith only[h₄']
def hNX(L A h k z d f κ n:ℕ):ℕ→ List hNL→Bool
 | p,[]=>decide (6000*d+1000*κ*f≤6*d*p)
 | p,B::bs=>decide (B.test L A h k z d f κ n p) && hNX L A h k z d f κ n B.hi bs
theorem hNX.sound{bs:List hNL}(ht:hNX L A h k z d f κ n p bs)
  (hh:0<h)(hd:0<d)(hf:0<f)
  {J:Type}{S:Finset J}{w:J→ℕ}
  (hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hb:((d:ℚ)/f)*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hl:(p:ℚ)/1000≤kaY S w)(c:ℕ)(hp:p=0∨(p:ℚ)/1000<kaY S w):
  (A:ℚ)+aDx h k c z ((d:ℚ)/f) n S w<L:=by
 induction bs generalizing p with
 | nil=>
  simp only[hNX,decide_eq_true_eq] at ht
  have hi:(6000:ℚ)*d+1000*κ*f≤6*(d:ℚ)*p:=by exact_mod_cast ht
  have hr:=(kaZ hs hw (by positivity) hb).2
  have hf':(0:ℚ)<f:=by positivity
  field_simp at hr
  rcases hp with hp|hp
  · subst p
    rw[Nat.cast_zero,mul_zero] at hi
    exact False.elim ((not_le.mpr (by positivity)) hi)
  have hw':=mul_lt_mul_of_pos_left hp (show(0:ℚ)<d by positivity)
  linarith only[hr,hi,hw']
 | cons B bs ih=>
  simp only[hNX,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases le_or_gt (kaY S w) ((B.hi:ℚ)/1000) with he|he
  · exact hNL.sound ht.1 hh hd hf hs hw hb hl he c
  exact ih ht.2 he.le (Or.inr he)
theorem hNX.valid{bs:List hNL}
  (ht:hNX L A h k z d f κ n 0 bs)
  (hh:0<h)(hd:0<d)(hf:0<f)(hσ:(L:ℚ)<σ)(c m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ σ:=by
 intro J S w hs hw hb
 have hl:=(kaZ hs hw (by positivity) hb).1
 exact lt_trans (hNX.sound ht hh hd hf hs hw hb (by simpa using hl) c (Or.inl rfl)) hσ
end aaa.aaq
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset adI
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:aEl}{D:aj0}{x:ℚ}
def hNY:=946424705200236623709
theorem hNZ:(hNY:ℚ)<hLV:=by norm_num[hNY,hLV]
def kba(A a κ d f:ℕ):=(hNY-A-a-2)*d/(κ*f)
theorem kbb(hd:0<d)(hf:0<f)(ha:A+a+2≤hNY)
  (hx:Step a x)(κ:ℕ):
  (A:ℚ)+x+κ*kba A a κ d f/((d:ℚ)/f)<hLV:=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:kba A a κ d f*(κ*f)≤(hNY-A-a-2)*d:=Nat.div_mul_le_self ..
 have he:(kba A a κ d f:ℚ)*(κ*f)≤((hNY-A-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(κ:ℚ)*kba A a κ d f/((d:ℚ)/f)≤((hNY-A-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(A:ℚ)+a+2+((hNY-A-a-2:ℕ):ℚ)=(hNY:ℚ):=by
  exact_mod_cast (show A+a+2+(hNY-A-a-2)=hNY by omega)
 linarith only[ha',hx.2,ht',hNZ]
def hN3(A h k c z d f κ n:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=aRy h z g f q n
 A+b+2≤hNY∧aR9 b (aR7 h z g n) (kba A b κ d f) q d
instance:Decidable (hN3 A h k c z d f κ n):=by
 unfold hN3;dsimp only;infer_instance
theorem hN3.sound(hg:hN3 A h k c z d f κ n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ hLV:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=aRz hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (aR8 hh (show 0<k+c by omega) z n)
  (aDJ (by positivity) z h n) hb
 rw[aRu hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 exact(aCW (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m).valid hr (kbb hd hf ha hb κ)
def ka5:ℕ→ List hNL
 | _=>[]
def kbc(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j=1 then hN3 A h k c z d f κ n
   else hNX hNY A h k z d f κ n 0 (ka5 j)=true)
instance:Decidable (kbc A h k c z d f κ n l j):=by unfold kbc;infer_instance
theorem kbc.sound(hv:kbc A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ hLV:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=hv
  split at h₅
  · exact hN3.sound h₅ h₁ h₂ h₃ h₄ l
  exact hNX.valid h₅ h₁ h₃ h₄ hNZ c l
theorem hNV{y:ℕ}(hf:0<f)(hq:0<q)
  (hh:117765*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f)):
  117765*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
 · rw[min_eq_left ha] at hh
   have he:117765*(y:ℚ)*p*(6*(720*n)+3*κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[aRF,Nat.cast_mul,Nat.cast_ofNat]
   field_simp
   linarith only[he]
 rw[min_eq_right ha] at hh
 have he:117765*(y:ℚ)*p*(12*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
 rw[aRF,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]
def ka9(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=mv b u s b u
 let c:=mv b u s r t
 let y:=mv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*ajQ u≤ s∧40*b≤ s+40∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*ajQ u ∧
  117765*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  kbc (aRY 144500 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ (aDe 144500 r z L₀) m j
instance:Decidable (ka9 b u r t z n m L₀ s f κ ε p q j):=by
 unfold ka9;dsimp only;infer_instance
theorem ka9.sound(hg:ka9 b u r t z n m L₀ s f κ ε p q j):
  Gate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) hLV:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  aRS hq hh,aSs hq ht,?_,?_,le_rfl⟩
 · rw[←aPv hs]
   exact_mod_cast hg'.1
 · rw[←ajK hs]
   exact_mod_cast hk
 · rw[←ajK hs]
   exact hNV hg'.2.2.2.1 hq he
 rw[←aPv hs,←ajK hs,←ajK hs,←ajK hs,aRF,
  ←aRZ hb hu ha hw]
 have hh':Valid (hv b u s) (mv b u s b u) (mv b u s r t)
   (↑(mv b u s 144503 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (aDe 144500 r z L₀) m (aRY 144500 63000 b u r t z) κ hLV:=kbc.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def kbd(D:aj0)(u r t z n f:ℕ):=
 let κ:=max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=ajQ u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤251∧0<D.eps ∧
  ka9 D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  ka9 D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (kbd D u r t z n f):=by
 unfold kbd;dsimp only;infer_instance
theorem kbd.sound(h:kbd D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  aEj 144500 63000 b u r t z n f hLV:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact aEj.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv
private theorem kaL(l:ℕ)(hi:l*46315<16660167134212416409):l*46315<16660167134212416409:=hi
def hNW(l u r t z:ℕ):=
 0<l∧0<u ∧
  (if z*l≤7619∧z*u≤3284 then aRY 7619 3284 l u r t z
   else aRY 7619 3284 l u 0 0 0)*46315<16660167134212416409
instance:Decidable (hNW l u r t z):=by unfold hNW;infer_instance
theorem hNW.sound(h:hNW l u r t z)(hl:l≤b):
  (aDE 7619 3284 b u r t z 7619:ℚ)<hL8:=by
 obtain⟨hb,hu,hh⟩:=h
 replace hh:=kaL _ hh
 refine lt_of_le_of_lt (Nat.cast_le.mpr (aE1 hl ..)) ?_
 split at hh
 · rename_i ha
   rw[←aRZ hb hu ha.1 ha.2,hL8,lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh
 · rename_i ha
   rw[aR0 ha,←aRZ hb hu (by simp) (by simp),hL8,
     lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh
def kaG(b u:ℕ):ℕ:=
 if b≤229∧15≤u∧u≤98 then Trace.ae6 (ajQ u) false else 7732000000
theorem kaH(b u:ℕ):0<(kaG b u:ℚ):=by
 unfold kaG
 split
 · unfold Trace.ae6 Trace.a4T
   positivity
 norm_num
def kaF(b u n:ℕ):=
 aEj 144500 63000 b u 0 0 0 n (117765^2) hLV ∨
  ((aDE 7619 3284 b u 0 0 0 7619:ℚ)<hL8 ∧
   aEj 144500 63000 b u 0 0 0 n (kaG b u) hLV)
end aaa.aaq
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset adI
variable{u b l i:ℕ}{D:aj0}
def a6m(b u:ℕ):=(1980*max u (3*b-644)+137*b)*1000000000000
def a6b(u:ℕ):ℕ:=([51,50,49,47,45,42,40,37,34,29,24,17,11,6,6,6,7,7,7,8,8,8,9,9,9,10,10,10,11,11,11,12,12,12,13,13,13,14,14,14,15,15,15,16,16,16,17,17,17,18,18,18,19,19,19,20,20,20,21,21,21,22,22,22,23,23,23,24,24,24,25,25,25,26,26,26,27,27,27,28,28,28,29,29,29,30,30,30,31,31,31,32,32,32,33,33,33,34,34,34,35,35,35,36,36,36,37]:List ℕ)[u-3]?.getD 1
def hMc(u:ℕ):ℕ:=([251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,35,33,30,28,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:List ℕ)[u-3]?.getD 0
def ka8(b u:ℕ):=a6m b u
def initialBound(b u:ℕ):= ∃n,0<n∧n≤a6m b u∧kaF b u n
def ka7(u:ℕ)(D:aj0):=
 if hNW D.lo u 0 0 0 then
  (D.hi≤229∨229<D.lo) ∧
   kbd D u 0 0 0 (ka8 D.lo u) (kaG D.lo u)
 else kbd D u 0 0 0 (ka8 D.lo u) (117765^2)
instance:Decidable (ka7 u D):=by unfold ka7;infer_instance
theorem ka7.sound(h:ka7 u D)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  initialBound b u:=by
 refine⟨ka8 D.lo u, ?_, ?_, ?_⟩
 · unfold ka8 a6m
   have:0< max u (3*D.lo-644):=by omega
   positivity
 · unfold ka8 a6m
   apply Nat.mul_le_mul_right
   omega
 unfold ka7 at h
 split at h
 · rename_i hh
   obtain⟨hc,ht⟩:=h
   have eq:kaG D.lo u=kaG b u:=by unfold kaG;split_ifs<;>first | rfl | omega
   rw[eq] at ht
   exact Or.inr ⟨hh.sound hl,ht.sound hu hl hv⟩
 exact Or.inl (by simpa only[Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv)
def ka6(u:ℕ):ℕ→ List aj0→Bool
 | l,[]=>decide (hMc u<l)
 | l,D::L=>decide (D.lo≤l∧ka7 u D) && ka6 u (D.hi+1) L
theorem ka6.sound{L:List aj0}(hc:ka6 u l L=true)
  (hu:3≤u)(hl:l≤b)(hb:b≤hMc u):initialBound b u:=by
 induction L generalizing l with
 | nil=>
  rw[ka6,decide_eq_true_eq] at hc
  omega
 | cons D L ih=>
  rw[ka6,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases le_or_gt b D.hi with he|he
  · exact hc.1.2.sound hu (hc.1.1.trans hl) he
  exact ih hc.2 he
def hL5:ℕ→ List (List aj0)→Bool
 | i,[]=>decide (109< i)
 | i,L::M=>ka6 i (a6b i) L && hL5 (i+1) M
theorem hL5.sound{M:List (List aj0)}(hc:hL5 i M=true)
  (hi:i≤u)(hu:3≤u)(hu':u≤109)(hh:a6b u≤b)
  (hb:b≤hMc u):initialBound b u:=by
 induction M generalizing i with
 | nil=>
  rw[hL5,decide_eq_true_eq] at hc
  omega
 | cons L M ih=>
  rw[hL5,Bool.and_eq_true] at hc
  rcases eq_or_lt_of_le hi with rfl|he
  · exact ka6.sound hc.1 hu hh hb
  exact ih hc.2 he
def kaX:List (List aj0):=[
 [⟨51,195,2000,7760,4696223288,1,1⟩,⟨196,229,7800,9120,8107231690,1,1⟩,⟨230,251,9160,10000,16412493233,1,1⟩],
 [⟨50,229,1960,9120,6589664278,1,1⟩,⟨230,251,9160,10000,19855145836,1,1⟩],
 [⟨49,229,1920,9120,8036217282,1,1⟩,⟨230,251,9160,10000,22792266371,1,1⟩],
 [⟨47,229,1840,9120,9429369437,1,1⟩,⟨230,251,9160,10000,25403944600,1,1⟩],
 [⟨45,229,1760,9120,10819096211,1,1⟩,⟨230,251,9160,10000,27786973403,1,1⟩],
 [⟨42,175,1640,6960,10609972663,1,1⟩,⟨176,229,7000,9120,16449867305,1,1⟩,⟨230,251,9160,10000,30001416086,1,1⟩],
 [⟨40,159,1560,6320,11257789092,1,1⟩,⟨160,229,6360,9120,17598673570,1,1⟩,⟨230,251,9160,10000,32088305187,1,1⟩],
 [⟨37,137,1440,5440,11474398338,1,1⟩,⟨138,229,5480,9120,18521696740,1,1⟩,⟨230,251,9160,10000,34077718392,1,1⟩],
 [⟨34,127,1320,5040,12047955533,1,1⟩,⟨128,229,5080,9120,19800828741,1,1⟩,⟨230,251,9160,10000,35992935090,1,1⟩],
 [⟨29,106,1120,4200,11843656212,1,1⟩,⟨107,229,4240,9120,20714426879,1,1⟩,⟨230,251,9160,10000,37852766438,1,1⟩],
 [⟨24,91,920,3600,12025119757,1,1⟩,⟨92,229,3640,9120,21835587335,1,1⟩,⟨230,251,9160,10000,39672946635,1,1⟩],
 [⟨17,58,759,2280,11691749376,1,1⟩,⟨59,181,2320,7200,19596462299,1,1⟩,⟨182,229,7240,9120,26545888326,1,1⟩,⟨230,251,9160,10000,41467004226,1,1⟩],
 [⟨11,61,2400,2400,11802758992,1,1⟩,⟨62,189,2440,7520,23610772192,1,1⟩,⟨190,229,7560,9120,31106020170,1,1⟩,⟨230,251,9160,10000,43246827887,1,1⟩],
 [⟨6,63,2480,2480,12733276699,1,1⟩,⟨64,193,2520,7680,25662485522,1,1⟩,⟨194,229,7720,9120,33178468657,1,1⟩,⟨230,251,9160,10000,45023044064,1,1⟩],
 [⟨6,75,2960,2960,14901222369,1,1⟩,⟨76,209,3000,8320,29149575053,1,1⟩,⟨210,229,8360,9120,35716513026,1,1⟩,⟨230,251,9160,10000,46805274258,1,1⟩],
 [⟨6,83,3280,3280,16755360625,1,1⟩,⟨84,219,3320,8720,32212236846,1,1⟩,⟨220,229,8760,9120,38094488780,1,1⟩,⟨230,251,9160,10000,48602313030,1,1⟩],
 [⟨7,91,3600,3600,18745709995,1,1⟩,⟨92,227,3640,9040,35276193514,1,1⟩,⟨228,229,9080,9120,49828856712,1,1⟩,⟨230,251,9160,10000,50422252590,1,1⟩],
 [⟨7,96,3800,3800,20469422129,1,1⟩,⟨97,229,3840,9120,37798273335,1,1⟩,⟨230,251,9160,10000,52272570892,1,1⟩],
 [⟨7,100,3960,3960,22158502580,1,1⟩,⟨101,229,4000,9120,40159265034,1,1⟩,⟨230,251,9160,10000,54160194613,1,1⟩],
 [⟨8,104,4120,4120,23960612163,1,1⟩,⟨105,229,4160,9120,42584262360,1,1⟩,⟨230,251,9160,10000,56091544872,1,1⟩],
 [⟨8,106,4200,4200,25539403605,1,1⟩,⟨107,229,4240,9120,44999321426,1,1⟩,⟨230,251,9160,10000,58072571228,1,1⟩],
 [⟨8,108,4280,4280,27177217053,1,1⟩,⟨109,229,4320,9120,47483319837,1,1⟩,⟨230,251,9160,10000,60108777913,1,1⟩],
 [⟨9,112,4440,4440,29221138925,1,1⟩,⟨113,229,4480,9120,50112253321,1,1⟩,⟨230,251,9160,10000,62205245107,1,1⟩],
 [⟨9,124,4920,4920,32640913886,1,1⟩,⟨125,229,4960,9120,53104795807,1,1⟩,⟨230,251,9160,10000,64366647286,1,1⟩],
 [⟨9,134,5320,5320,35953403037,1,1⟩,⟨135,229,5360,9120,56089066454,1,1⟩,⟨230,251,9160,10000,66597270042,1,1⟩],
 [⟨10,145,5760,5760,39698431735,1,1⟩,⟨146,229,5800,9120,59176098609,1,1⟩,⟨230,251,9160,10000,68901026332,1,1⟩],
 [⟨10,152,6040,6040,42915424282,1,1⟩,⟨153,229,6080,9120,62190799298,1,1⟩,⟨230,251,9160,10000,71281472748,1,1⟩],
 [⟨10,167,6640,6640,51382128914,1,1⟩,⟨168,229,6680,9120,70288853311,1,1⟩,⟨230,251,9160,10000,73741826172,1,1⟩],
 [⟨11,175,6960,6960,55548097973,1,1⟩,⟨176,229,7000,9120,73664012113,1,1⟩,⟨230,251,9160,10000,76284980945,1,1⟩],
 [⟨11,180,7160,7160,59233602492,1,1⟩,⟨181,229,7200,9120,77003125502,1,1⟩,⟨230,251,9160,10000,78913526567,1,1⟩],
 [⟨11,185,7360,7360,63107085683,1,1⟩,⟨186,229,7400,9120,80421050595,1,1⟩,⟨230,251,9160,10000,81629765828,1,1⟩],
 [⟨12,191,7600,7600,67470609517,1,1⟩,⟨192,229,7640,9120,83954892992,1,1⟩,⟨230,251,9160,10000,84435733229,1,1⟩],
 [⟨12,194,7720,7720,71215938605,1,1⟩,⟨195,229,7760,9120,87460560626,1,1⟩,⟨230,251,9160,10000,87333213503,1,1⟩],
 [⟨12,198,7880,7880,75400469495,1,1⟩,⟨199,229,7920,9120,91084344918,1,1⟩,⟨230,251,9160,10000,90323760026,1,1⟩],
 [⟨13,202,8040,8040,79810605085,1,1⟩,⟨203,229,8080,9120,94790537641,1,1⟩,⟨230,251,9160,10000,93408712957,1,1⟩],
 [⟨13,204,8120,8120,83748803302,1,1⟩,⟨205,229,8160,9120,98510187179,1,1⟩,⟨230,251,9160,10000,96589216889,1,1⟩],
 [⟨13,206,8200,8200,87824535018,1,1⟩,⟨207,229,8240,9120,102314781463,1,1⟩,⟨230,251,9160,10000,99866237897,1,1⟩],
 [⟨14,208,8280,8280,92076596817,1,1⟩,⟨209,229,8320,9120,106204738233,1,1⟩,⟨230,251,9160,10000,103240579834,1,1⟩],
 [⟨14,207,8240,8240,95343971861,1,1⟩,⟨208,229,8280,9120,110079427752,1,1⟩,⟨230,250,9160,9960,106378230712,1,1⟩,⟨251,251,10000,10000,129282403892,1,1⟩],
 [⟨14,197,7840,7840,95215148641,1,1⟩],
 [⟨15,197,7840,7840,98838337089,1,1⟩],
 [⟨15,197,7840,7840,102499390213,1,1⟩],
 [⟨15,197,7840,7840,106232882939,1,1⟩],
 [⟨16,197,7840,7840,110071718054,1,1⟩],
 [⟨16,197,7840,7840,113553529749,1,1⟩],
 [⟨16,197,7840,7840,116507349276,1,1⟩],
 [⟨17,197,7840,7840,119555652980,1,1⟩],
 [⟨17,197,7840,7840,122569223232,1,1⟩],
 [⟨17,197,7840,7840,130629040984,1,1⟩],
 [⟨18,197,7840,7840,133873606728,1,1⟩],
 [⟨18,197,7840,7840,137081971033,1,1⟩],
 [⟨18,197,7840,7840,140321716337,1,1⟩],
 [⟨19,197,7840,7840,143659419355,1,1⟩],
 [⟨19,196,7800,7800,146493806972,1,1⟩,⟨197,197,7840,7840,158291814743,1,1⟩],
 [⟨19,195,7760,7760,149332677281,1,1⟩,⟨196,197,7800,7840,161533782234,1,1⟩],
 [⟨20,193,7680,7680,151743537583,1,1⟩,⟨194,197,7720,7840,164746324854,1,1⟩],
 [⟨20,192,7640,7640,154574955592,1,1⟩,⟨193,197,7680,7840,168052153447,1,1⟩],
 [⟨20,190,7560,7560,156882165793,1,1⟩,⟨191,197,7600,7840,171329215628,1,1⟩],
 [⟨21,189,7520,7520,159767243137,1,1⟩,⟨190,197,7560,7840,174699804949,1,1⟩],
 [⟨21,187,7440,7440,162031713332,1,1⟩,⟨188,197,7480,7840,178042255326,1,1⟩],
 [⟨21,185,7360,7360,164265468067,1,1⟩,⟨186,197,7400,7840,181417746566,1,1⟩],
 [⟨22,184,7320,7320,167119333554,1,1⟩,⟨185,197,7360,7840,184886994930,1,1⟩],
 [⟨22,35,4125,4125,105409574207,1,1⟩],
 [⟨22,33,4191,4191,107739601579,1,1⟩],
 [⟨23,30,4257,4257,109640275059,1,1⟩],
 [⟨23,28,4323,4323,111974419550,1,1⟩],
 [⟨23,26,4389,4389,114316684931,1,1⟩],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 [],
 []
]
theorem hL6:hL5 3 kaX=true:=by decide+kernel
end aaa.aaq
end
end
section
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
open aaq adI
namespace Full
variable(h:Full f y H b u T)
include h
theorem kaI(new:aCO f.aaR y 144500 63000 144500 (fun _ _=>True) hLV)(g:Setup f y)(hp:aB4 D f.aaR y 144500 63000 0 0 0)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(h₀:0<n)
  (he:aEj 144500 63000 b u 0 0 0 n (117765^2) hLV):T.card<n:=by
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine aEj.aEz he new hp h.toTypeCap h.active h.derivative ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.afN x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets.sub (hS.trans h.inside) (le_refl (3:Coord))
 exact hb.aCF g.afn Dp hj ho hw (by positivity)
  (hb.agv g.afn Dp hj)
theorem hL4(mini:aCO f.aaR y 7619 3284 7619 (aEs k f.aaR y 7619) hL8)(new:aCO f.aaR y 144500 63000 144500 (fun _ _=>True) hLV)(g:Concrete k f y)(hp:aB4 D f.aaR y 144500 63000 0 0 0)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:ayJ k m H)
  (hm:m≤1100000000)(h₀:0<n)(he:kaF b u n)(hu:3≤u):
  T.card<n:=by
 rcases he with he|⟨hs₀,he⟩
 · exact h.kaI new g.toSetup hp hd ha h₀ he
 have hx:=mini.aEn (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) Dp hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine aEj.aEz he new hp h.toTypeCap h.active h.derivative ha
  (kaH b u) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.afN x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.afc (hS.trans h.inside)
 obtain⟨F,hF,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 refine hb.aCF g.afn Dp hj ho hw (kaH b u).le ?_
 unfold kaG
 split
 · rename_i hu
   obtain⟨κ₀,hι⟩:=g.properties.inclusion
   have hn':=g.properties.length
   have hx':=g.afn.aay.2.2.1
   obtain⟨hcap,hu⟩:=hu
   exact hj.aFt hb.speed hι g.properties.deriv g.properties.char g.afn
    (by omega) g.properties.upper g.afn.af6 hb.scale hb.auB
    (hb.speed.vertical.trans hb.agE.flat.le)
    (by unfold aDT ajQ;omega) (by unfold ajQ;omega) (by unfold aDT ajQ;omega)
    hb.law hb.deg hb.aCo (by unfold aDT ajQ;omega) hb.active hcap hu.2 hb.prime hR hm
    ⟨F,hF,hdeg.trans Dp,hfw,by simp,hsf,hv⟩
 exact hb.solid g.afn g.properties hj hR hm ⟨F,hF,hdeg.trans Dp,hsf,hv⟩
end Full
end aaa.aeP
end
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
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
variable{p q:ℕ}
structure hLL(ρ:K →+* k) (fam:Family) (F:ahI k) (E:Type) [Field E]
  [Algebra (Polynomial k) E]:Prop where
 ne:F≠0
 low:F.totalDegree≤251
 thin:Raw.index F≤109
 head:altitude 131961 F<186*178276
 afN:∀z∈fam.aaR,eval (ajD E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) F)=0
theorem cfW(ρ:K →+* k)(fam:Family)(fit:ajh fam 131961):
  ∃F:ahI k,hLL ρ fam F E:=by
 obtain⟨F,hF,hn⟩:=be3.bfi (aSW ρ) (word ρ fam) IRSProfile.card_index
 obtain⟨hp,ha⟩:=aGp.mp hF
 obtain⟨hb,hh⟩:=(aGA Dp).mp hp
 obtain⟨hd,hi⟩:=aF7.mp (aFB le_rfl le_rfl (by decide:30≤109) hb)
 refine⟨F,⟨hn,hd,hi,hh,fun z hz=> ?_⟩⟩
 rw[←aeval_eq_eval,←afF]
 exact bfg (j:=0) (g:=46315) hz (fit z hz) Dp
  (by rw[mul_zero,add_zero];exact hh) ha
theorem hLL.higher(h:hLL ρ fam F E):altitude 131961 F<186*178276:=by
 suffices altitude 131961 F≤186*178276-1 by omega
 apply aFw.mpr
 intro i hi
 have he:=af6 131961 F i hi
 have hh:=h.head
 omega
def Edge(b u:ℕ):=
 3≤u∧u≤15∧u≤3*b∧aSA.limit u<b∧b<a6b u
theorem hLY{u:ℕ}(h:3≤u)(hi:u≤109):
  (if u≤41 then 251 else if u≤64 then 197 else 0)≤hMc u∧(u≤15∨a6b u≤(u+2)/3):=by
 have hc:check (fun i=>decide ((if i+3≤41 then 251 else if i+3≤64 then 197 else 0)≤hMc (i+3) ∧
   (i+3≤15∨a6b (i+3)≤(i+3+2)/3))) 107=true:=by decide+kernel
 obtain⟨i,rfl⟩:∃i,u=i+3:=⟨u-3,by omega⟩
 exact of_decide_eq_true (checked hc (show i<107 by omega))
end aaa.adI
end
end
section
/-!
The graph of the fourth derivative gives a second chart on each regular
surface. This file works in the original chart. A graph cut that exceeds
its budget supplies a curve with half the graph threshold in this chart
and a string of vanishing derivatives of the shifted determinant. These are
the only two inputs needed from the graph in the curve argument.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem nbQ{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤1913000)(hm:a≤251*m)
  (hb:40000≤b)(hb':b≤4180*a):
  ∃n c k j:ℕ,2*n≤k*109∧k+j≤42000∧j≤33335∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/20∧(n:ℚ)*b+1<19*c*(n:ℚ)^2/40):=by
 by_cases hhi:1800*a≤b
 · refine⟨2220000,min m 111000,40740,1260,by decide,by decide,by decide,
    min_le_left _ _,by omega,?_,?_⟩
   · push_cast;linarith
   right
   refine⟨by omega,?_⟩
   rcases le_total m 111000 with h|h
   · rw[min_eq_left h];push_cast;linarith
   rw[min_eq_right h];push_cast;linarith
 by_cases hmid:625*a≤b
 · refine⟨1000000,min m 50000,18400,1700,by decide,by decide,by decide,
    min_le_left _ _,by omega,?_,?_⟩
   · push_cast;linarith
   right
   refine⟨by omega,?_⟩
   rcases le_total m 50000 with h|h
   · rw[min_eq_left h];push_cast;linarith
   rw[min_eq_right h];push_cast;linarith
 let t:=min 118000 ⌊8330*b/a⌋₊
 have ht:t≤118000:=min_le_left _ _
 have hta:(t:ℚ)*a≤8330*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith);positivity)))
 have hlo:174≤(t:ℚ):=by
  have hh:(174:ℚ)≤8330*b/a:=(le_div_iff₀ ha).mpr (by linarith)
  exact_mod_cast (le_min (by decide:174≤118000) (Nat.le_floor hh))
 have hm':3*b+3<4*(t:ℚ)*m∧3*b+3<4*(t:ℚ)*t:=by
  have hx:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
  rcases le_total 118000 ⌊8330*b/a⌋₊ with hh|hh
  · have he:(t:ℚ)=118000:=by rw[show t=118000 from min_eq_left hh];norm_num
    rw[he] at hx ⊢
    constructor<;>linarith
  have hh':=(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (8330*b/a))
  rw[show ⌊8330*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
  have hta':=mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
  have ht':=mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
  constructor<;>linarith
 refine⟨4*t,min m t,8665,33335,by omega,by decide,by decide,min_le_left _ _,by omega,?_,?_⟩
 · push_cast;linarith
 left
 have hc:3*b+3<4*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 rw[Nat.cast_mul,Nat.cast_ofNat]
 linarith only[hlo,mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)]
theorem nbN[CharP E 2130706433][Infinite E](h:Trace B P T j l s v r)
  (hc:avf B D T j s v)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤251)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤1913000)
  (hz:40000≤affineDegree P)(hx:affineDegree P≤4180*affineDegree I)
  (hs:109≤ s)(hv:109≤v)(hf:42000≤r):Tangent D P:=by
 have he:=Projection.aoV hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.apw hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤251*p.totalDegree:=by
  apply(bpu hd hr hm (Projection.independent hp₁ (Projection.apj _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  nbQ (affineDegree_pos hi.ne_top) ha hbound hz hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.agd
  exact agq h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=dQs h.prime h.dim_eq (h.agI z hz) n
 have abw:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (hOX hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (hOU hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at abw
 norm_num[Nat.factorial] at abw
 rw[←hp'] at abw
 have hrank:=((Nat.cast_le.mpr (Projection.aoU P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt abw
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=hOZ hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have ad3:af2 B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn.trans (Nat.mul_le_mul_left k hv)
  constructor
  · rw[h.boX.first]
    exact abo.acJ (by omega)
  rw[h.boX.second]
  have hcap:abo (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   agO (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change abo Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact abo.const _
  intro i
  change abo Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact abo.var _
 have hc':af1 D P j₁ L:=h.agJ ad3 (t:=1) Dp (by omega)
  (fun z hz=>afF.mpr (h.agI z hz L hg)) hc.afs hc.deriv
 apply dQq hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'
end aaa.Trace
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E}{s v l r:ℕ}{i:Coord}{w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
theorem nbO [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : avf B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 109 ≤ s) (hv : 109 ≤ v) (hf : 42000 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.agd
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.boX.pos),one_mul]
      exact_mod_cast hl
    exact agq h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [dP5 h.prime (h.agI _ hx) (h.agI _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := dQl h.prime h.dim_eq (h.agI _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        dQn h.prime (h.agI _ hx) (h.agI _ hy) hm hwg hg hg₀ hdg
      have hd := h.avw hc hf' (k:=2640) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact dQi h.prime ih hi' hh hf' hfp (hd 1 Dp)
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg
end aaa.Trace
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
theorem Trace.nbH[CharP E 2130706433](h:Trace B₀ D T j₀ l s v₀ 42000)
  {i:Coord}(hjet:afR f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s)(h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.agK≤75359)
  (hs:109≤ s)(hv:109≤v₀)(hs':s≤500)(hl:l≤35000)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1913000)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤251)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.check d b ι u n r.x∉G)
  (hstill:af1 (M.differential d) D (9015*(r.x-18836)) (M.check d b ι u n r.x)):
  M.check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.aay
 change b.d≤18836 at hb
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hc:=aeH.aga h₁ h₂ hreg
 have hc':=hr.af7.1
 change r.wt b.d<r.agK*(r.x-18836) at hc'
 generalize hδ:(18836:ℕ)=δ at hc' hb hstill
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:9015*t<2130706433:=by unfold t;omega
 have hw:r.wt b.d≤75359*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.nbO hc hz hs hv Dp (by omega) hjet.values
 by_cases hmid:affineDegree D≤4180*affineDegree G
 · exact h.nbN hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hmid hs hv Dp
 refine dQq hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have ad3:H.totalDegree≤9015*t*4180:=by
  have hh:=hfee.first
  rw[h.boX.first] at hh
  exact(acP hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
 calc
  _≤((9015*t*4180:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ad3) (affineDegree_nonneg _)
  _=((9015*t:ℕ):ℚ)*(4180*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem Trace.nbE(h:Trace B₀ D T j₀ l s v₀ 42000)
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D)(hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hsp:(agF d R).Small B₀.T v₀)
  (htan:Tangent ((agF d R).differential d) D)
  (hsing:(agF d R).check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤35000)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:Trace.Cut k D ((agF d R).differential d) ((agF d R).check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.boX.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=agh D h.prime
 have hD:φ (agF d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh htan hD (by rw[aaa.agH,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠af4 φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.agI z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.agd (agq h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤42000 from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.ae6 hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:afV φ b ι (ν Polynomial.X) (agF d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase hjet rfl hreg hs h.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 1 (4*L):=by
  refine g.hOO hbase hι hd hjet.ae6 hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) hv hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.dQo h.prime h.dim_eq (h.agI z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq Dp he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.agd
 refine af5 hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.aeX E) (RingHom.ker φ) 1:=by
  apply Box.agk hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 linarith only[show 0<L*(w:ℚ) by positivity]
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
theorem Trace.nbD[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤35000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:109≤ s)(hv:109≤v₀)(hs':s≤500)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤1913000)
  (ht:Tangent ((agF d R).differential d) G)
  (h₁:(agF d R).Small B₀.S s)(h₂:(agF d R).Small B₀.T v₀)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤251)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U})(hV':V∈G)
  (hRk:aeU k R)(hUk:aeU k U)(hVk:aeU k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:∀J:Ideal (MvPolynomial Coord E),J.IsPrime→dim J=2→R∈J →
   pderiv 3 R∉J→Tangent ((agF d R).differential d) J →
   U∈J→V∈J→ L∉J→J≤G)
  (hcheck:(agF d R).check d b ι (ν Polynomial.X) n r.x∉G)
  (hle:G≤D)(h:Trace B₀ D (agn D T j₀) j₀ l s v₀ 42000)
  (hstill:af1 ((agF d R).differential d) D (9015*(r.x-18836))
   ((agF d R).check d b ι (ν Polynomial.X) n r.x)):
  False:=by
 let U₁:=agn D T j₀
 have hY:U₁⊆T:=ago
 have hj:=hjet.sub hY (le_refl 3)
 have hex:=h.agd
 have hdim:=h.dim_eq
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (agq hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.agI y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 obtain⟨hc,hc'⟩:=h.nbH hj rfl hreg' h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hcheck hstill
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 refine h.nbE hj (hle hR) hrd hreg' h₂ hc' hc
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=axv hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end aaa
end
noncomputable section
namespace aaa
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{R:MvPolynomial Coord E}{c:ℚ}{m:ℕ}
variable{H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
theorem afQ.nbJ[CharP E p][Infinite E]
  (h:afQ B P T j s v l c m)(hs:af0 B l s v)(hc:avf B D T j s v)
  (hp:10000<p)(hr:35000≤ m)
  (hH:H∈P)(hH':pderiv 3 H∉P)(hb:H.totalDegree≤251)
  (hD:D H∈Ideal.span {H})
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤7619∧ ∀z∈T,eval (j z) F=0):
  Tangent D P:=by
 have ht:=(Tangent.principal hD).inside ((Ideal.span_singleton_le_iff_mem _).mpr hH)
  (Ideal.mem_span_singleton_self H) 10000
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=avH h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤200
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤200:=by exact_mod_cast hf'.trans he
   exact h.avw hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.avw hs hc hfv (n:=10000) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤251:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤7619:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
theorem afQ.nbG[CharP E p][Infinite E]
  (h:afQ B P T j s v l c m)(hs:af0 B l s v)(hp:10000<p)
  (hr:35000≤ m)
  (hQ:Law Q 3 b w)(hb:2*(b-1)≤ s)(hw:2*(w-3)+1≤v)
  (hx:∀z∈T,Aligned d (j z) 3)
  (ha:∀z∈T,eval (j z) (pderiv 3 Q)≠0)
  (hH:Q∈P)(hH':pderiv 3 Q∉P)(bmax:b≤251)
  (hR:R∈P)(hR':Prime R)(hR'':R.totalDegree≤251)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7619 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent ((agF d Q).differential d) P:=by
 have hv (z:K) (hz:z∈T):eval (j z) Q=0:=by
  rw[←aeval_eq_eval];exact h.agI z hz Q hH
 refine h.nbJ hs (hQ.aga hs hb hw hx hv ha) hp hr hH hH'
  (hQ.agv.trans bmax) (by rw[avK];exact Ideal.zero_mem _) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans Dp,
  fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz R hR⟩
end aaa
end
/-!
Apply the graph cut on the regular component. The two exceptional loci use
the old curve estimate. The preliminary tangency test costs 35000 on this
chart. All the geometric work specific to the new chart is isolated in the
hypothesis MidCut of JetData.midgraph_reduced.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}
theorem ayJ.nbM(h:ayJ k w₀ R)
  (hw:w₀≤1100000000)(ht:R.totalDegree≤251):aeU k R:=by
 obtain⟨F,rfl,hF⟩:=h.ayS
 have hf:F.support=(MvPolynomial.map ν F).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤251:=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine⟨F,1004,1150000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':abo Fin.val (251*3) (MvPolynomial.map ν F):=
    (agO (k:=3) (fun j:Coord=>by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega
theorem Derived.nbM(h:Derived d R S)(hd:afS k d)
  (hR:ayJ k w₀ R)(hw:w₀≤1100000000)(ht:R.totalDegree≤251):
  aeU k S:=(h.azd hd hR).nbM hw (h.total ht)
end aaa
end
section GraphGuardProof
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:aeQ}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure nbC(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:aeQ)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 agl:afQ B P S j s v l ((r.c+1:ℚ)/l) 35000
 jets:afR f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(agF d Q).Regular d (j z)
 speed₁:(agF d Q).Small B.S s
 speed₂:(agF d Q).Small B.T v
 tangent:Tangent ((agF d Q).differential d) P
 singular:(agF d Q).check d basis ι u n r.x∈P
theorem nbC.agB(h:nbC P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤35000):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (afV φ basis ι u (agF d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P h.agl.prime
 have hD:φ (agF d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[aaa.agH,map_mul])
 have hl':=h.agl.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(35000:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.agl.agu (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.ae6 hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end aaa
end
end GraphGuardProof
noncomputable section
namespace aaa
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem nbK(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:35000≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  30000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(35000:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(270000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*35000*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=270000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem nbC.closed(h:nbC D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(afd E).comp κ₀)(hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤35000)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((agF d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 have ht:35000≤35000:=by decide
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hr (by omega) (by omega) (by omega)
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase h.jets rfl h.regular hs h.agl.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.agl.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 2 (204000*v₀*L):=by
  refine g.agG hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.law hR hcut h.agl.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=by
  apply agC h.agl.prime h.agl.dim_eq (h.agl.agI z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.agl.prime h.agl.dim_eq Dp he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply nbK _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Shadow
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{s v b w l:ℕ}
theorem nbL[Infinite E][CharP E 2130706433]
  (hp:P.IsPrime)(hd:dim P=2)(hm:R∈P)(hr:pderiv 3 R∉P)
  (ht:Tangent ((agF d R).differential d) P)
  (he:af0 B l s v)(hs:109≤ s)(hmax:s≤500)(hv:109≤v)
  (hq:Prime Q)(ha:3∈Q.vars)(hl:Law Q 3 b w)
  (hb:2*(b-1)≤ s)(hb':b≤251)(hw:w≤64)(hws:33*v≤20*s+19)(hwv:2*(w-3)+1≤v)
  (hF:F∉Ideal.span {Q})(hF':F.totalDegree≤7619)(hfw:abo Fin.val 3284 F)
  (hqp:Q∈P)(hfp:F∈P):
  ∃L∉P,af2 B s v L 1900 ∧
   (∃g∈P,active g 2∧ ∀x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
   ∀J:Ideal (MvPolynomial Coord E),
   J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
   Tangent ((agF d R).differential d) J →
   Q∈J→F∈J→ L∉J→J≤P:=by
 have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
 have hn:=dP7 hq hu hF
 have pd:=Projection.aoV hp hd hm hr
 have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨L,hL,hL',hsep⟩:=remove pp pd hn
 have hq':abo Fin.val w Q:=hl.index
 have h₁:=dQm hq'
 have h₂:=dQm hfw
 change (roll E 3 Q).natDegree*3≤w at h₁
 change (roll E 3 F).natDegree*3≤3284 at h₂
 have hfull:af2 B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 1900:=by
  refine⟨?_,?_⟩
  · rw[he.first]
    apply charge (abo.acJ hl.agv) (abo.acJ hF') hn (dvd_refl _)
    have:=Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤1094 by omega)
    omega
  · rw[he.second]
    apply charge hq' hfw hn (dvd_refl _)
    have:=Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤1094 by omega)
    omega
 have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=ab6 hqp hu hfp
 obtain⟨a,heq⟩:=hL
 rw[heq] at hm' hn
 rw[heq,map_mul] at hfull
 have ha':Projection.lower E a∈P:=(pp.mem_or_mem hm').resolve_left hL'
 have hne:Projection.lower E a≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
   (right_ne_zero_of_mul hn)
 have hne':Projection.lower E L≠0:=fun h=>hL' (show Projection.lower E L∈P by
  rw[h];exact Ideal.zero_mem _)
 have H:=hfull.first
 have K:=hfull.second
 rw[he.first] at H
 rw[he.second] at K
 have hd':=acP H
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤1900*v:=
  Finset.sup_le_iff.mpr K
 rw[totalDegree_mul_of_isDomain hne' hne] at hd'
 rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
 obtain⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.apj _)
  (by omega)
 refine⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
 · rw[he.first]
   exact abo.acJ ((totalDegree_mul ..).trans (by omega))
 · rw[he.second]
   exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
 · intro x hx
   rw[map_mul] at hx
   exact right_ne_zero_of_mul hx
 intro J hj hjd hjr hjr' hjt hjq hjf hjl
 have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
 have heq':=hsep _ pj (Projection.aoV hj hjd hjr hjr') (ab6 hjq hu hjf)
  (fun h=>hjl (Ideal.mul_mem_right _ _ h))
 exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end aaa.Shadow
end
noncomputable section
namespace aaa.Trace
theorem nbF{r:aeQ}{l:ℕ}(hc:r.c+1≤117765):
  ((r.c+1:ℚ)/l)*(35000/l)≤4458408118/(l:ℚ)^2 ∧
  4234654618/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1900/l)≤4458408118/(l:ℚ)^2 ∧
  4458408118/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1/l)≤4458525883/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117765:=by exact_mod_cast hc
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 all_goals linarith only[hh]
end aaa.Trace
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
/-- Persistence on a curve forced by a cut on the derivative graph. -/
def blI(B₀:Box Coord)(j₀:K→ Coord→E)(l s v₀:ℕ)
  (d:Derivation ℤ E E)(b:f.Basis)(ι:K →+* E)(u:E)(n:ℕ)(r:aeQ):Prop:=
 ∀(R:MvPolynomial Coord E) (b₀ w₁:ℕ) (G:Ideal (MvPolynomial Coord E)) (T:Finset K),
  Law R 3 b₀ w₁→2*(b₀-1)≤ s→2*(w₁-3)+1≤v₀ →
  G.IsPrime→dim G=2→pderiv 3 R∉G →
  (∀z∈T,j₀ z∈zeroLocus E G) →
  (∀z∈T,eval (j₀ z) (pderiv 3 R)≠0) →
  (∀z∈T,(agF d R).Regular d (j₀ z)) →
  afR f ι u d j₀ T 3 n →
  (agF d R).check d b ι u n r.x∉G →
  ¬ Cap (load G T j₀ (fun _=>1)) 2 ((4234654618/(l:ℚ)^2)*coeff (B₀.aeX E) G 2) →
  ∃D,G≤D∧Trace B₀ D (agn D T j₀) j₀ l s v₀ 42000 ∧
   af1 ((agF d R).differential d) D (9015*(r.x-18836))
    ((agF d R).check d b ι u n r.x)
theorem Trace.nbP[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤35000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:109≤ s)(hv:109≤v₀)(hs':s≤500)
  (graph:blI B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
  (hh:afQ B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 35000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hb':b₀≤251)(hw:w₀≤64)(hws:33*v₀≤20*s+19)(hwv:2*(w₀-3)+1≤v₀)
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7619)(hVw:abo Fin.val 3284 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hLaw:Law R 3 b₀ w₁)(hw':2*(w₁-3)+1≤v₀)
  (hRk:aeU k R)(hUk:aeU k U)(hVk:aeU k V):
  Cap (load G T j₀ (fun _=>1)) 2 ((4458408118/(l:ℚ)^2)*coeff (B₀.aeX E) G 2):=by
 have hc:r.c+1≤117765:=by have:=hr.anE;omega
 have h₁:(agF d R).Small B₀.S s:=by
  rw[he.first];exact hLaw.first he.agv hb
 have h₂:(agF d R).Small B₀.T v₀:=by
  rw[he.second];exact hLaw.second hw'
 have hreg' (z:K) (hz:z∈T):(agF d R).Regular d (j₀ z):=
  (hjet.aeW z hz).agj (by rw[←aeval_eq_eval];exact hh.agI z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.avy V)
  (t:=1) Dp (by omega)
  (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.agv.trans hb'
 have ht:=hh.nbG he (p:=2130706433) Dp Dp
  hLaw hb hw' hjet.aeW hreg hR hR' hb' hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hcheck:(agF d R).check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:nbC G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R:=
   ⟨hh,hjet,hR,hR',hreg',h₁,h₂,ht,h'⟩
  exact hstable.closed hι hd' hchar hr hn hn' he.index hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (af8 hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨L,hL,ad3,haux,hsep⟩:=Shadow.nbL hh.prime hh.dim_eq hR hR' ht he hs hs' hv
  hU hi hu hb (by omega) hw hws hwv hV hVd hVw hU' hmem
 have hgd:affineDegree G≤1913000:=by
  refine(bpu hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:251*7619≤1913000)
 have hpd:=aoT (hdeg.trans_lt (by decide:251<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 refine af5 ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (nbF (l:=l) hc).2.1 (amq hh.dim_eq.le))
 refine hh.avr.discard (d:=2) hh.pos Dp le_rfl hh.prime hh.dim_eq hL
  (ad3.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 obtain⟨P,hle,htrace,hstill⟩:=graph R b₀ w₁ G Y₀ hLaw hb hw' hh.prime hh.dim_eq hR'
  (fun z hz=>hh.agI z (hy hz)) (fun z hz=>hreg z (hy hz)) hreg₁ hj hcheck hex
 exact Trace.nbD hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' hh.prime hh.dim_eq hgd
  ht h₁ h₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck hle htrace hstill
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem afR.nbI[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤35000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:109≤ s)(hv:109≤v₀)(hs':s≤500)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤251)(hw':w₀≤64)(hq:Prime U)
  (graph:blI B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
  (hU:ayJ k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7619∧abo Fin.val 3284 V ∧
   aeU k V∧ ∀z∈T,eval (j₀ z) V=0):
  aeR (B₀.aeX E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (4458525883/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hc':=hr.aay.2.2.2.1
 have hc:r.c+1≤117765:=by have:=hr.anE;omega
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 obtain⟨ad3,_,hend⟩:=Trace.nbF (l:=l) hc
 intro P hP hprime hdim
 let W₀:=agn P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(35000/l)
 let M₀:=coeff (B₀.aeX E) P 2
 have hm:0≤M₀:=amq hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=ago
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(agr.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:=((hj.curve hu hi (by omega:b₀<2130706433) he hb hw hr
  (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←agp]
 have hdir:4458408118/(l:ℚ)^2≤4458525883/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact af5 hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (ad3.trans hdir) hm)
 have hh₀:afQ B₀ P W₀ j₀ s v₀ l C₀ 35000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh₀.full he hj.aeW (by omega) hu hi (by omega:b₀<2130706433) hbase
 let S₀:=W₀.filter (fun z=>eval (j₀ z) (pderiv 3 R)≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 have hwt:2*(a-3)+1≤v₀:=by omega
 refine af5 ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact af5 hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ad3 hm)
 have hh₁:afQ B₀ P S₀ j₀ s v₀ l C₀ 35000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.nbP (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
  graph hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(mem_filter.mp hz).2) hf hwt (hder.nbM hd' hU hu' (hu.agv.trans hb'))
  (hU.nbM hu' (hu.agv.trans hb')) hVk
end aaa
end
end
section
/-!
A filtration for the implicit derivative graph. It lives in the original
polynomial ring, so every equality here also holds on non-invariant curves.
Write L for the shift through order three, D for the separant, A for L R
and S for the last partial of D. Read a piece with first index e after
division by D^e. The generators A/D and S*A/D have vertical costs 2 and 1.
The latter consumes a full unit of both base degrees. These two constraints
force a triangular upper half in the sequence of coefficient spaces.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.nbu
open Finset MvPolynomial abk.Geometry abk.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]{d:Derivation ℤ E E}{R F G:Poly E}
 {a w i j e o t h h' g g' k k':ℕ}
abbrev hOY(d:Derivation ℤ E E):=dr d (1:Poly E) (after 3)
abbrev sep(R:Poly E):=pderiv 3 R
abbrev num(d:Derivation ℤ E E) (R:Poly E):=hOY d R
abbrev last(R:Poly E):=pderiv 3 (sep R)
abbrev vel(d:Derivation ℤ E E) (R:Poly E):=Implicit.delta d (after 3) R 3
abbrev deriv(d:Derivation ℤ E E) (R:Poly E):=(agF d R).differential d
/-- e is the denominator exponent. The next three indices bound the
vertical cost, ordinary degree and derivative index, respectively. -/
inductive hOb(d:Derivation ℤ E E) (R:Poly E) (a w:ℕ):
  ℕ→ℕ→ℕ→ℕ→ Poly E→ Prop
 | base {o t:ℕ} {P:Poly E} (ho:abo (fun _=>1) o P)
   (ht:abo Fin.val t P):hOb d R a w 0 0 o t P
 | unitD:hOb d R a w 1 0 0 0 (sep R)
 | slotW:hOb d R a w 1 2 1 4 (num d R)
 | slotV:hOb d R a w 1 1 a w (last R*num d R)
 | zero {e h g k:ℕ}:hOb d R a w e h g k 0
 | sub {e h g k:ℕ} {P Q:Poly E} (hp:hOb d R a w e h g k P)
   (hq:hOb d R a w e h g k Q):hOb d R a w e h g k (P-Q)
 | mul {e h g k i j o t:ℕ} {P Q:Poly E} (hp:hOb d R a w e h g k P)
   (hq:hOb d R a w i j o t Q):hOb d R a w (e+i) (h+j) (g+o) (k+t) (P*Q)
 | mono {e h g k i o t:ℕ} {P:Poly E} (hp:hOb d R a w e h g k P)
   (hh:h≤ i)(hg:g≤o)(hk:k≤t):hOb d R a w e i o t P
namespace hOb
theorem fit(hp:hOb d R a w e h g k F)(he:e=i)(hh:h≤h')(hg:g≤g')
  (hk:k≤k'):hOb d R a w i h' g' k' F:=he ▸ hp.mono hh hg hk
theorem add(hp:hOb d R a w e h g k F)(hq:hOb d R a w e h g k G):
  hOb d R a w e h g k (F+G):=by
 simpa only[zero_sub,sub_neg_eq_add] using hp.sub (zero.sub hq)
theorem alo(hp:hOb d R a w e h g k F)(c:E):
  hOb d R a w e h g k (C c*F):=by
 simpa only[Nat.zero_add] using
  (hOb.base (d:=d) (R:=R) (a:=a) (w:=w) (abo.const c) (abo.const c)).mul hp
theorem sum{ι:Type}{s:Finset ι}{f:ι→ Poly E}
  (hf:∀i∈s,hOb d R a w e h g k (f i)):
  hOb d R a w e h g k (∑i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using (zero:hOb d R a w e h g k 0)
 | @insert x s hx ih=>
  rw[sum_insert hx]
  exact(hf x (mem_insert_self ..)).add (ih fun y hy=>hf y (mem_insert_of_mem hy))
end hOb
/-- a = floor(s/2), w = ceil(v/2) are sufficient. -/
structure Data(R:Poly E) (a w:ℕ):Prop where
 ha:1≤a
 hw:4≤w
 agv:abo (fun _=>1) (a+1) R
 index:abo Fin.val (w+2) R
theorem boE{b u s v:ℕ}(hr:Law R 3 b u)(hb:2*(b-1)≤ s)
  (hu:2*(u-3)+1≤v)(hs:109≤ s)(hv:109≤v):
  Data R (s/2) ((v+1)/2):=
 ⟨by omega,by omega,abo.acJ (hr.agv.trans (by omega)),
   hr.index.mono (by omega)⟩
theorem aDU(d:Derivation ℤ E E)(R F:Poly E):
  deriv d R F=sep R*vel d R F:=by
 unfold deriv agF aeH.differential vel Implicit.delta
 rw[aeJ,aeJ]
 simp only[Implicit.agt,sep,mul_assoc,mul_add,mul_sum]
theorem hO3(d:Derivation ℤ E E)(R F:Poly E):
  vel d R F=sep R*hOY d F-num d R*pderiv 3 F:=
 Implicit.agb ..
namespace Data
variable(z:Data R a w)
include z
theorem shift{o t:ℕ}(ho:abo (fun _=>1) o F)(ht:abo Fin.val t F):
  hOb d R a w 0 0 o (t+1) (hOY d F):=
 .base (adX d _ _ abo.one (adL 3) ho)
  (adX d _ _ (abo.one.mono (by decide:0≤1)) (adK 3) ht)
theorem hOf{o t:ℕ}(ho:abo (fun _=>1) o F)(ht:abo Fin.val t F):
  hOb d R a w 0 0 (o+a) (t+w) (vel d R F):=by
 refine .base ?_ ?_
 · exact(Implicit.aoS d _ _ _ (adL 3) z.agv ho).mono (by omega)
 · exact(Implicit.aoS d _ _ _ (adK 3) z.index ht).mono (by
    change t+(w+2-3+1)≤t+w
    have:=z.hw
    omega)
theorem bou:abo (fun _=>1) a (sep R) ∧
  abo Fin.val (w-1) (sep R):=
 ⟨(z.agv.pd 3).mono (by omega),(z.index.pd 3).mono (by
  change w+2-3≤w-1
  omega)⟩
theorem hOH:abo (fun _=>1) (a-1) (last R) ∧
  abo Fin.val (w-4) (last R):=
 ⟨z.bou.1.pd 3,(z.bou.2.pd 3).mono (by
  change w-1-3≤w-4
  omega)⟩
theorem boI(d:Derivation ℤ E E):abo (fun _=>1) (a+1) (num d R) ∧
  abo Fin.val (w+3) (num d R):=
 ⟨adX (n:=a+1) (c:=0) d _ _ abo.one (adL 3) z.agv,
  adX (n:=w+2) (c:=1) d _ _ (abo.one.mono (by decide:0≤1)) (adK 3) z.index⟩
theorem hON(d:Derivation ℤ E E):
  hOb d R a w 0 0 a w (pderiv 3 (num d R)):=
 .base (((z.boI d).1.pd 3).mono (by omega))
  (((z.boI d).2.pd 3).mono (by change w+3-3≤w;omega))
theorem rate(d:Derivation ℤ E E):
  hOb d R a w 1 1 a w (vel d R (sep R)):=by
 rw[hO3,mul_comm (num d R)]
 refine hOb.sub ?_ hOb.slotV
 have hw:=z.hw
 exact(hOb.unitD.mul (z.shift z.bou.1 z.bou.2)).mono
  Dp (by omega) (by omega)
theorem hOR(d:Derivation ℤ E E):
  hOb d R a w (1+1) (2+1) (1+a) (4+w) (deriv d R (num d R)):=by
 rw[aDU,hO3,mul_sub]
 have H:=z.shift (d:=d) (z.boI d).1 (z.boI d).2
 exact((hOb.unitD.mul (hOb.unitD.mul H)).mono Dp (by omega) (by omega)).sub
  ((hOb.unitD.mul (hOb.slotW.mul (z.hON d))).mono Dp (by omega) (by omega))
theorem hOQ(d:Derivation ℤ E E):
  hOb d R a w (1+1) (1+1) (a+a) (w+w) (deriv d R (last R*num d R)):=by
 have ha:=z.ha
 have hw:=z.hw
 have hl:hOb d R a w 0 0 (a-1) (w-4) (last R):= .base z.hOH.1 z.hOH.2
 have H:=z.shift (d:=d) (z.boI d).1 (z.boI d).2
 have h₁:=hOb.unitD.mul ((z.hOf (d:=d) z.hOH.1 z.hOH.2).mul hOb.slotW)
 have h₂:=hl.mul (hOb.unitD.mul (hOb.unitD.mul H))
 have h₃:=hOb.unitD.mul (hOb.slotV.mul (z.hON d))
 have he:deriv d R (last R*num d R) =
   sep R*(vel d R (last R)*num d R) +
   (last R*(sep R*(sep R*hOY d (num d R))) -
    sep R*((last R*num d R)*pderiv 3 (num d R))):=by
  rw[aDU,Derivation.leibniz,hO3 d R (num d R)]
  simp only[smul_eq_mul]
  ring
 rw[he]
 exact(h₁.mono Dp (by omega) (by omega)).add
  ((h₂.mono Dp (by omega) (by omega)).sub
   (h₃.mono Dp (by omega) (by omega)))
end Data
namespace hOb
theorem arh(hp:hOb d R a w e h g k F)(z:Data R a w):
  hOb d R a w (e+1) (h+1) (g+a) (k+w) (deriv d R F):=by
 induction hp with
 | base ho ht=>
  rw[aDU]
  exact(hOb.unitD.mul (z.hOf ho ht)).mono Dp (by omega) (by omega)
 | unitD=>
  rw[aDU]
  exact(hOb.unitD.mul (z.rate d)).mono Dp (by omega) (by omega)
 | slotW=>exact z.hOR d
 | slotV=>exact z.hOQ d
 | zero=>rw[map_zero];exact .zero
 | sub _ _ ih iq=>rw[map_sub];exact ih.sub iq
 | mul hp hq ih iq=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact((hp.mul iq).fit (by omega) (by omega) (by omega) (by omega)).add
   ((hq.mul ih).fit (by omega) (by omega) (by omega) (by omega))
 | mono _ _ _ _ ih=>exact ih.mono (by omega) (by omega) (by omega)
theorem hOG(hp:hOb d R a w e h g k F)(z:Data R a w)(i:ℕ):
  hOb d R a w (e+i) (h+i) (g+i*a) (k+i*w) ((deriv d R)^[i] F):=by
 induction i with
 | zero=>simpa
 | succ i ih=>
  rw[Function.iterate_succ_apply']
  simp only[Nat.succ_mul,←Nat.add_assoc]
  exact ih.arh z
end hOb
/-- At cost n the residual ordinary and index widths are bounded by a*n
and w*n. The exponent e is tracked exactly along each matrix diagonal. -/
abbrev Section(d:Derivation ℤ E E) (R:Poly E) (a w e n:ℕ) (F:Poly E):=
 hOb d R a w e n (n*a) (n*w) F
namespace Section
theorem mul(hp:Section d R a w e h F)(hq:Section d R a w i j G):
  Section d R a w (e+i) (h+j) (F*G):=by
 unfold Section
 rw[add_mul,add_mul]
 exact hOb.mul hp hq
theorem pow(hp:Section d R a w e h F)(n:ℕ):
  Section d R a w (n*e) (n*h) (F^n):=by
 induction n with
 | zero=>
  simp only[pow_zero,zero_mul,Section]
  exact hOb.base abo.one abo.one
 | succ n ih=>rw[pow_succ,Nat.succ_mul,Nat.succ_mul];exact Section.mul ih hp
theorem prod{ι:Type}{s:Finset ι}{f:ι→ Poly E}{p q:ι→ℕ}
  (hf:∀i∈s,Section d R a w (p i) (q i) (f i)):
  Section d R a w (∑i∈s,p i) (∑i∈s,q i) (∏i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>
  simp only[sum_empty,prod_empty,Section,zero_mul]
  exact hOb.base abo.one abo.one
 | @insert x s hx ih=>
  rw[sum_insert hx,sum_insert hx,prod_insert hx]
  exact Section.mul (hf x (mem_insert_self ..)) (ih fun y hy=>hf y (mem_insert_of_mem hy))
theorem iterate(hp:Section d R a w e h F)(z:Data R a w)(i:ℕ):
  Section d R a w (e+i) (h+i) ((deriv d R)^[i] F):=by
 unfold Section
 rw[add_mul,add_mul]
 exact hp.hOG z i
end Section
namespace Data
variable(z:Data R a w)
include z
theorem denom(d:Derivation ℤ E E):
  Section d R a w 1 1 (agF d R).D:=by
 have hd:hOb d R a w 0 0 a (w-1) (sep R):= .base z.bou.1 z.bou.2
 change hOb d R a w 1 1 (1*a) (1*w) (sep R*sep R)
 rw[one_mul,one_mul]
 exact(hOb.unitD.mul hd).mono Dp (by omega) (by omega)
theorem flow(d:Derivation ℤ E E)(i:ℕ):
  Section d R a w i (i+1) ((agF d R).flow d i):=by
 induction i with
 | zero=>
  have ha:=z.ha
  rw[aeH.flow]
  change hOb d R a w 0 1 (1*a) (1*w) (MvPolynomial.X 0)
  rw[one_mul,one_mul]
  have h₀:hOb d R a w 0 0 1 0 (MvPolynomial.X 0):=
   .base (abo.var _) (abo.var _)
  exact h₀.mono Dp ha (Nat.zero_le _)
 | succ i ih=>
  have ht:Section d R a w 1 1 (agF d R).R:=by
   unfold Section
   rw[one_mul,one_mul]
   exact(z.rate d).add (z.rate d)
  rw[aeH.flow,aeH.step]
  have h₀:=ih.arh z
  have h₁:=Section.mul ht ih
  rw[Nat.add_comm 1 i,Nat.add_comm 1 (i+1)] at h₁
  apply hOb.alo
  refine hOb.sub ?_ (h₁.alo _)
  simp only[Nat.succ_mul] at h₀ ⊢
  exact h₀
omit z in
theorem hOj{σ:Type}(D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)
  (P Q:Polynomial E){n i:ℕ}(hi:i<n):
  (aaa.defect D G n P Q).coeff i =
   D^i*MvPolynomial.C (P.coeff i) -
   ∑j∈antidiagonal i,(D^j.1*MvPolynomial.C (Q.coeff j.1))*G j.2:=by
 rw[aaa.defect,Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
theorem defect(d:Derivation ℤ E E)(P Q:Polynomial E){n i:ℕ}(hi:i<n):
  Section d R a w i (i+1)
   ((aaa.defect (agF d R).D ((agF d R).flow d) n P Q).coeff i):=by
 rw[hOj _ _ _ _ hi]
 have hd (j:ℕ) (c:E):Section d R a w j j ((agF d R).D^j*C c):=by
  rw[mul_comm]
  have hh:=Section.pow (z.denom d) j
  rw[mul_one] at hh
  exact hh.alo _
 refine hOb.sub ?_ (hOb.sum (fun j hj=> ?_))
 · have hb:=hd i (P.coeff i)
   simp only[Nat.succ_mul]
   exact hb.mono (by omega) (by omega) (by omega)
 · have he:j.1+j.2=i:=mem_antidiagonal.mp hj
   have hh:=Section.mul (hd j.1 (Q.coeff j.1)) (z.flow d j.2)
   rw[←Nat.add_assoc,he] at hh
   exact hh
end Data
open Matrix
variable{I:Type} [Fintype I][DecidableEq I]{V W:Polynomial (Poly E)}
 {n r x y:ℕ}
def Entry(d:Derivation ℤ E E)(R:Poly E)(a w i j:ℕ)(F:Poly E):=
 F≠0→j≤ i∧Section d R a w (i-j) (i-j+1) F
theorem det{M:Matrix I I (Poly E)}(u v:I→ℕ)
  (hp:∀i j,Entry d R a w (u i) (v j) (M i j))
  (hu:(∑i,u i)=r + ∑i,v i):
  Section d R a w r (r+Fintype.card I) M.det:=by
 rw[Matrix.det_apply']
 refine hOb.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=J) (R:=E))]
 refine hOb.alo ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he];exact hOb.zero
 have hc (i:I):=hp (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 have hu':(∑i,(u (π i)-v i))+(∑i,v i)=r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 have hv:(∑i,(u (π i)-v i))=r:=by omega
 have hm:=Section.prod (p:=fun i=>u (π i)-v i) (q:=fun i=>u (π i)-v i+1)
  (s:=univ) (f:=fun i=>M (π i) i) (fun i _=>(hc i).2)
 rw[sum_add_distrib,hv,sum_const,card_univ,smul_eq_mul,mul_one] at hm
 exact hm
theorem ak9(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))(hi:i<n):
  Entry d R a w i j ((V*Polynomial.X^j).coeff i):=by
 rw[Polynomial.coeff_mul_X_pow']
 split_ifs with hj
 · exact fun _=>⟨hj,hV _ (by omega)⟩
 exact fun hn=>(hn rfl).elim
theorem row(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))
  (hW:∀i<n,Section d R a w i (i+1) (W.coeff i))(hi:i<n)(j:Col x y):
  Entry d R a w i (index j) (alu V W i j):=by
 cases j with
 | inl j=>exact ak9 hV hi
 | inr j=>exact ak9 hW hi
theorem aD6(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))
  (hW:∀i<n,Section d R a w i (i+1) (W.coeff i))(hy:y≤x)(hn:2*x≤n):
  Section d R a w (x*x-y*y) (x*x-y*y+2*x) (square V W (x+y) (x-y)).det:=by
 have hcard:Fintype.card (Col (x+y) (x-y))=2*x:=by
  unfold Col
  rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega
 have hc:=det (M:=square V W (x+y) (x-y)) (fun i=>(finSumFinEquiv i).val)
  index (fun i j=>row hV hW ((finSumFinEquiv i).isLt.trans_le (by omega)) j)
  (r:=x*x-y*y) (by
   rw[Equiv.sum_comp finSumFinEquiv Fin.val]
   exact(alE hy).trans (add_comm _ _))
 rwa[hcard] at hc
variable{f:Family}{basis:f.Basis}{ι:K →+* E}{u:E}{q:aeQ}
theorem Data.check(z:Data R a w)(d:Derivation ℤ E E)(basis:f.Basis)
  (ι:K →+* E)(u:E)(hq:q.Valid basis.d)(hn:2*q.x≤n):
  Section d R a w (q.x*q.x-basis.d*basis.d) (q.wt basis.d)
   ((agF d R).check d basis ι u n q.x):=by
 have hd:basis.d≤q.x:=by
  obtain⟨hl,hx,_⟩:=hq.aay
  omega
 have he:q.wt basis.d=q.x*q.x-basis.d*basis.d+2*q.x:=by
  unfold aeQ.wt
  have:=Nat.mul_le_mul hd hd
  omega
 rw[he]
 unfold aeH.check Family.Basis.anr Family.Basis.ans
 exact aD6 (fun _ hi=>z.defect d _ _ hi) (fun _ hi=>z.defect d _ _ hi) hd hn
theorem Data.dO8(z:Data R a w)(d:Derivation ℤ E E)(basis:f.Basis)
  (ι:K →+* E)(u:E)(hq:q.Valid basis.d)(hn:2*q.x≤n)(i:ℕ):
  Section d R a w (q.x*q.x-basis.d*basis.d+i) (q.wt basis.d+i)
   ((deriv d R)^[i] ((agF d R).check d basis ι u n q.x)):=
 Section.iterate (z.check d basis ι u hq hn) z i
end aaa.nbu
end
/-! Normal forms and the chart on D W = A. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.nbu
open MvPolynomial Finset abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]{d:Derivation ℤ E E}{R F G:Poly E}
 {a w e h g k i j o t r n m:ℕ}
/-- The span of products D^i A^r (S A)^j F. The three resource
inequalities are independent. -/
inductive Span(d:Derivation ℤ E E) (R:Poly E) (a w e h g k:ℕ):Poly E→ Prop
 | term (i r j o t:ℕ) (F:Poly E)
   (ho:abo (fun _=>1) o F)(ht:abo Fin.val t F)
   (he:i+r+j=e)(hh:2*r+j≤h)(hg:o+r+j*a≤g)(hk:t+4*r+j*w≤k):
   Span d R a w e h g k (sep R^i*num d R^r*(last R*num d R)^j*F)
 | sub {F G:Poly E} (hf:Span d R a w e h g k F) (hg:Span d R a w e h g k G):
   Span d R a w e h g k (F-G)
namespace Span
theorem mono(hf:Span d R a w e h g k F)(hh:h≤ i)(hg:g≤j)(hk:k≤t):
  Span d R a w e i j t F:=by
 induction hf with
 | term _ _ _ _ _ _ ho ht he hx hy hz=>
  exact .term _ _ _ _ _ _ ho ht he (hx.trans hh) (hy.trans hg) (hz.trans hk)
 | sub _ _ ih iq=>exact ih.sub iq
theorem hOM(hf:Span d R a w e h g k F){p q s u v b c:ℕ}
  (ho:abo (fun _=>1) o G)(ht:abo Fin.val t G)
  (he:p+q+s=u)(hh:2*q+s≤v)(hg:o+q+s*a≤b)(hk:t+4*q+s*w≤c):
  Span d R a w (e+u) (h+v) (g+b) (k+c)
   (F*(sep R^p*num d R^q*(last R*num d R)^s*G)):=by
 induction hf with
 | term i r j o' t' H ho' ht' he' hh' hg' hk'=>
  have hz:Span d R a w (e+u) (h+v) (g+b) (k+c)
    (sep R^(i+p)*num d R^(r+q)*(last R*num d R)^(j+s)*(H*G)):=
   .term _ _ _ _ _ _ (ho'.mul ho) (ht'.mul ht) (by omega) (by omega)
    (by rw[add_mul];omega) (by rw[add_mul];omega)
  rw[pow_add,pow_add,pow_add] at hz
  convert hz using 1
  ring
 | sub _ _ ih iq=>rw[sub_mul];exact ih.sub iq
theorem mul(hf:Span d R a w e h g k F)(hg:Span d R a w i j o t G):
  Span d R a w (e+i) (h+j) (g+o) (k+t) (F*G):=by
 induction hg with
 | term p q s _ _ _ ho ht he hh hg hk=>exact hf.hOM ho ht he hh hg hk
 | sub _ _ ih iq=>rw[mul_sub];exact ih.sub iq
end Span
theorem hOb.normal(hf:hOb d R a w e h g k F):Span d R a w e h g k F:=by
 induction hf with
 | @base g k F ho ht=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=0) (h:=0)
   (g:=g) (k:=k) 0 0 0 _ _ _ ho ht rfl le_rfl
   (by simp) (by simp):Span d R a w 0 0 _ _ _)
 | unitD=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=0) (g:=0) (k:=0)
   1 0 0 0 0 1 abo.one abo.one rfl Dp (by simp) (by simp))
 | slotW=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=2) (g:=1) (k:=4)
   0 1 0 0 0 1 abo.one abo.one rfl Dp (by simp) (by simp))
 | slotV=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=1) (g:=a) (k:=w)
   0 0 1 0 0 1 abo.one abo.one rfl Dp (by simp) (by simp))
 | @zero e h g k=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=e) (h:=h) (g:=g) (k:=k)
   e 0 0 0 0 0 abo.zero abo.zero (by omega) (by omega) (by simp) (by simp))
 | sub _ _ ih iq=>exact ih.sub iq
 | mul _ _ ih iq=>exact ih.mul iq
 | mono _ hh hg hk ih=>exact ih.mono hh hg hk
section Lift
variable{σ τ:Type}{B:Embedding E σ τ}{P Q:MvPolynomial σ E}
theorem dTm(hp:B.lifts P i)(he:i≤j):B.lifts P j:=by
 obtain⟨g,hg,h⟩:=hp
 exact⟨g,hg.trans he,h⟩
theorem dTn(hp:B.lifts P i)(hq:B.lifts Q j):B.lifts (P*Q) (i+j):=by
 obtain⟨g,hg,h⟩:=hp
 obtain⟨f,hf,h'⟩:=hq
 exact⟨g*f,(totalDegree_mul ..).trans (Nat.add_le_add hg hf),by rw[map_mul,h,h']⟩
theorem hOL(hp:B.lifts P i)(hq:B.lifts Q i):B.lifts (P-Q) i:=by
 obtain⟨g,hg,h⟩:=hp
 obtain⟨f,hf,h'⟩:=hq
 exact⟨g-f,(totalDegree_sub ..).trans (max_le hg hf),by rw[map_sub,h,h']⟩
end Lift
variable(B:Box J)
local notation "Y" => Option J
/-- One block costs 500*l. In the lower half of the polygon W and
the old chart can be used independently. The other slots are powers of V. -/
abbrev hOd(l:ℕ):=(B.anL 253×Fin (250*l+1)) ⊕ Fin (500*l+1)
abbrev inc(E:Type) [Field E]:Poly E →ₐ[E] MvPolynomial Y E:=
 rename (some:J→Y)
abbrev W(E:Type) [Field E]:MvPolynomial Y E:=MvPolynomial.X none
abbrev V(R:Poly E):=inc E (last R)*W E
def flat(B:Box J):B.anL 253:=⟨0,by simp[Box.mem,inside]⟩
def origin(B:Box J)(i:J):B.anL 253:=⟨Finsupp.single i 1,by
 rw[Box.mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul]
 exact⟨(B.first i).trans (by omega),(B.second i).trans (by omega)⟩⟩
def afH(l:ℕ)(R:Poly E):hOd B l→MvPolynomial Y E
 | .inl (x,i)=>inc E (monomial x.val 1)*W E^i.val
 | .inr j=>V R^j.val
def aeX{l:ℕ}(hl:0<l)(R:Poly E):Embedding E Y (hOd B l) where
 afH:=aeval (afH B l R)
 anp
  | .some i=> .inl (origin B i,0)
  | .none=> .inl (flat B,⟨1,by omega⟩)
 unit:=by
  intro i
  cases i with
  | none=>simp[afH,flat,monomial_zero',W]
  | some i=>
   rw[aeval_X]
   change inc E (MvPolynomial.X i)*W E^0=_
   simp[inc]
theorem hO2{x:J →₀ ℕ}(hx:B.mem (n+m) x):
  ∃u v,x=u+v∧B.mem n u∧B.mem m v:=by
 induction m generalizing x with
 | zero=>exact⟨x,0,by simp,hx,by simp[Box.mem,inside]⟩
 | succ m ih=>
  obtain⟨u,v,rfl,hu,hv⟩:=B.split hx
  obtain⟨u',v',rfl,hu',hv'⟩:=ih hu
  refine⟨u',v'+v,by rw[add_assoc],hu',?_⟩
  unfold Box.mem inside at hv' ⊢
  rw[map_add,map_add,Nat.mul_succ,Nat.mul_succ]
  exact⟨Nat.add_le_add hv'.1 (by simpa using hv.1),Nat.add_le_add hv'.2 (by simpa using hv.2)⟩
variable{l:ℕ}
theorem hOh(hl:0<l){x:J →₀ ℕ}(hx:B.mem (253*n) x)
  (hr:r≤250*l*n)(c:E):
  (aeX B hl R).lifts (inc E (monomial x c)*W E^r) n:=by
 induction n generalizing x r with
 | zero=>
  have he:x=0:=(Finsupp.degree_eq_zero_iff _).mp
   (Nat.eq_zero_of_le_zero (by simpa using B.degree hx))
  have hr':r=0:=by omega
  subst x r
  rw[monomial_zero',pow_zero,mul_one]
  exact⟨C c,by simp,((aeX B hl R).afH.commutes c).trans ((inc E).commutes c).symm⟩
 | succ n ih=>
  rw[Nat.mul_succ] at hx hr
  obtain⟨u,v,rfl,hu,hv⟩:=hO2 B hx
  let k:=min r (250*l)
  have hk:k≤r:=min_le_left _ _
  have hk':k≤250*l:=min_le_right _ _
  obtain⟨P,hP,he⟩:=ih hu (show r-k≤250*l*n by unfold k;omega)
  let I:hOd B l:= .inl (⟨v,hv⟩,⟨k,by omega⟩)
  refine⟨P*MvPolynomial.X I,(totalDegree_mul ..).trans
   (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
  rw[map_mul,he]
  have hi:(aeX B hl R).afH (MvPolynomial.X I) =
    inc E (monomial v 1)*W E^k:=by
   unfold aeX
   rw[aeval_X]
   rfl
  rw[hi,mul_mul_mul_comm,←map_mul,monomial_mul_monomial,mul_one,←pow_add,Nat.sub_add_cancel hk]
theorem ady(hl:0<l)(hs:abo B.S (B.a*(253*n)) F)
  (ht:abo B.T (B.b*(253*n)) F)(hr:r≤250*l*n):
  (aeX B hl R).lifts (inc E F*W E^r) n:=by
 choose P hP he using fun x: ↥F.support=>
  hOh B (R:=R) hl (n:=n) (x:=x.val) ⟨hs x.val x.property,ht x.val x.property⟩
   hr (F.coeff x.val)
 refine⟨∑x,P x,totalDegree_finsetSum_le fun i _=>hP i,?_⟩
 rw[map_sum]
 simp_rw [he]
 rw[←sum_mul,←map_sum]
 exact congrArg (fun y=>inc E y*W E^r)
  ((sum_attach F.support (fun x=>monomial x (F.coeff x))).trans (as_sum F).symm)
theorem hOg(hl:0<l)(hj:j≤500*l*n):
  (aeX B hl R).lifts (V R^j) n:=by
 induction n generalizing j with
 | zero=>
  rw[show j=0 by omega,pow_zero]
  exact⟨1,by simp,map_one _⟩
 | succ n ih=>
  rw[Nat.mul_succ] at hj
  let k:=min j (500*l)
  have hk:k≤j:=min_le_left _ _
  have hk':k≤500*l:=min_le_right _ _
  obtain⟨P,hP,he⟩:=ih (show j-k≤500*l*n by unfold k;omega)
  let I:hOd B l:= .inr ⟨k,by omega⟩
  refine⟨P*MvPolynomial.X I,(totalDegree_mul ..).trans
   (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
  have hi:(aeX B hl R).afH (MvPolynomial.X I)=V R^k:=by
   unfold aeX
   rw[aeval_X]
   rfl
  rw[map_mul,he,hi,←pow_add,Nat.sub_add_cancel hk]
theorem pack(hl:0<l)(hj:2*r+j≤n*(500*l)):
  ∃u v,u+v≤n+1∧r≤250*l*u∧j≤500*l*v∧n*(500*l)-j≤500*l*u:=by
 let k:=j/(500*l)
 have h:0<500*l:=by omega
 have hk:500*l*k≤j:=Nat.mul_div_le _ _
 have hk':j<500*l*(k+1):=Nat.lt_mul_div_succ _ h
 have hkn:k≤n:=by
  apply Nat.le_of_mul_le_mul_left _ h
  rw[mul_comm _ n]
  omega
 have hh:500*l*(n-k)+500*l*k=n*(500*l):=by
  rw[←mul_add,Nat.sub_add_cancel hkn,mul_comm]
 have hu:2*(250*l*(n-k))=500*l*(n-k):=by ring
 exact⟨n-k,k+1,by omega,by omega,by omega,by omega⟩
theorem hOm{x:ℕ}(ha:500*l*a≤253*x)
  (hg:g+j*a≤n*(500*l)*a)(hu:n*(500*l)-j≤500*l*o):
  g≤x*(253*o):=by
 have h:n*(500*l)≤500*l*o+j:=by omega
 have ht:=Nat.mul_le_mul_right a h
 rw[add_mul,mul_right_comm (500*l) o a] at ht
 have hz:=Nat.mul_le_mul_right o ha
 rw[mul_comm 253 x,mul_assoc x] at hz
 omega
/-- Termwise graph lifting. The quotient map can take values in any
commutative ring satisfying the graph equation. -/
theorem hOW{s v:ℕ}(hs:af0 B l s v)
  (ha:500*l*a≤253*B.a)(hw:500*l*w≤253*B.b)
  {U:Type} [CommRing U](φ:MvPolynomial Y E →+* U)
  (hW:φ (inc E (sep R))*φ (W E)=φ (inc E (num d R)))
  (hf:Section d R a w e (n*(500*l)) F):
  ∃P,(aeX B hs.pos R).lifts P (n+1) ∧
   φ (inc E F)=φ (inc E (sep R))^e*φ P:=by
 have hh:=hf.normal
 clear hf
 induction hh with
 | term i r j o t G ho ht he hv hg hk=>
  obtain⟨p,q,hpq,hr,hj,amP⟩:=pack hs.pos hv
  have hz:abo B.S (B.a*(253*p)) G:=by
   rw[hs.first]
   exact ho.mono (hOm ha (by omega) amP)
  have hy:abo B.T (B.b*(253*p)) G:=by
   rw[hs.second]
   exact ht.mono (hOm hw (by omega) amP)
  refine⟨(inc E G*W E^r)*V R^j,dTm
   (dTn (ady B hs.pos hz hy hr) (hOg B hs.pos hj)) hpq,?_⟩
  rw[←he]
  simp only[V,map_mul,map_pow,←hW,pow_add,mul_pow]
  ring
 | sub _ _ ih iq=>
  obtain⟨P,hp,he⟩:=ih
  obtain⟨Q,hq,he'⟩:=iq
  exact⟨P-Q,hOL hp hq,by rw[map_sub,map_sub,map_sub,he,he',mul_sub]⟩
theorem dPa{s v:ℕ}(hs:af0 B l s v)(hs':109≤ s)(hv:109≤v)
  {U:Type} [CommRing U](φ:MvPolynomial Y E →+* U)
  (hW:φ (inc E (sep R))*φ (W E)=φ (inc E (num d R)))
  (hf:Section d R (s/2) ((v+1)/2) e n F):
  ∃P,(aeX B hs.pos R).lifts P (n+1) ∧
   φ (inc E (F^(500*l)))=φ (inc E (sep R))^((500*l)*e)*φ P:=by
 have hp:=Section.pow hf (500*l)
 rw[mul_comm (500*l) n] at hp
 refine hOW B hs ?_ ?_ φ hW hp
 · rw[mul_comm 500 l,mul_assoc]
   exact(Nat.mul_le_mul_left l (show 500*(s/2)≤253*s by omega)).trans
    (by rw[mul_left_comm];exact Nat.mul_le_mul_left _ hs.horizontal)
 · rw[mul_comm 500 l,mul_assoc]
   exact(Nat.mul_le_mul_left l (show 500*((v+1)/2)≤253*v by omega)).trans
    (by rw[mul_left_comm];exact Nat.mul_le_mul_left _ hs.vertical)
end aaa.nbu
end
/-! Projection of the regular graph to its four original coordinates.
The fifth coordinate is W = A / D. All comparisons below take place on
the open set D ≠ 0. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.nbu
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{F D A:Poly E}{f:Ext E}
 {P:Ideal (Poly E)}{Q:Ideal (Ext E)}{x:J→E}{n k:ℕ}
theorem hOk{σ:Type}(T:ℕ→MvPolynomial σ E→ Prop)
  (c:∀n a,T n (C a))(add:∀n p q,T n p→T n q→T n (p+q))
  (step:∀n p i,T n p→T (n+1) (p*MvPolynomial.X i))
  {p:MvPolynomial σ E}(hp:p.totalDegree≤n):T n p:=by
 have mono (m:σ →₀ ℕ) (a:E) (h:m.degree≤n):T n (monomial m a):=by
  clear hp
  induction n generalizing m with
  | zero=>
   have hm:=(Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h)
   rw[hm,monomial_zero']
   exact c _ _
  | succ n ih=>
   by_cases hm:m=0
   · rw[hm,monomial_zero'];exact c _ _
   obtain⟨i,hi⟩:∃i,m i≠0:=by
    by_contra! h'
    exact hm (by ext i;exact h' i)
   let u:=m-Finsupp.single i 1
   have he:m=u+Finsupp.single i 1:=by
    ext j
    by_cases hj:i=j
    · subst j
      simp[u];omega
    simp[u,Finsupp.single_apply,hj]
   rw[he,map_add,Finsupp.degree_single] at h
   rw[he,monomial_add_single,pow_one]
   exact step n _ _ (ih u (by omega))
 have hs (s:Finset (σ →₀ ℕ)) (hh:s⊆p.support):
   T n (∑m∈s,monomial m (p.coeff m)):=by
  induction s using Finset.induction_on with
  | empty=>rw[sum_empty];simpa using c n 0
  | @insert m s hm ih=>
   rw[sum_insert hm]
   exact add n _ _ (mono m _ ((le_totalDegree (hh (mem_insert_self ..))).trans hp))
    (ih fun _ hx=>hh (mem_insert_of_mem hx))
 exact(as_sum p).symm ▸ hs p.support le_rfl
def base(Q:Ideal (Ext E)):Ideal (Poly E):=Ideal.comap (inc E) Q
def inclusion(Q:Ideal (Ext E)):Poly E ⧸ base Q →ₐ[E] Ext E ⧸ Q:=
 Ideal.quotientMapₐ _ (inc E) le_rfl
theorem inclusion_inj(Q:Ideal (Ext E)):Function.Injective (inclusion Q):=by
 intro x y h
 obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective y
 change Ideal.Quotient.mk Q (inc E a)=Ideal.Quotient.mk Q (inc E b) at h
 rw[Ideal.Quotient.eq,←map_sub] at h
 exact Ideal.Quotient.eq.mpr h
def eqn(D A:Poly E):=inc E D*W E-inc E A
def dO1(D A:Poly E)(x:J→E):Y→E
 | some i=>x i
 | none=>eval x A/eval x D
theorem dOZ(y:Y→E)(F:Poly E):
  eval y (inc E F)=eval (y ∘ some) F:=by
 simp[inc,eval_rename]
theorem dO0{y:Y→E}(hf:F∈afE (y ∘ some) n):
  inc E F∈afE y n:=by
 have h:Ideal.map (inc E) (afE (y ∘ some) 1)≤afE y 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro G hG
  change inc E G∈afE y 1
  rw[afF,aeval_eq_eval,dOZ,←aeval_eq_eval]
  exact afF.mp hG
 have he:Ideal.map (inc E) (afE (y ∘ some) n)≤afE y n:=by
  rw[anC,anC y,Ideal.map_pow]
  exact Ideal.pow_right_mono h _
 exact he (Ideal.mem_map_of_mem _ hf)
theorem nbx(hp:P.IsPrime)(hs:D∉P)(A:Poly E):
  ∃Q:Ideal (Ext E),Q.IsPrime∧base Q=P∧eqn D A∈Q:=by
 obtain⟨K,inst,φ,rfl⟩:=aot hp
 let v:Y→K:=fun i=>Option.elim i (φ A/φ D) (fun j=>φ (MvPolynomial.X j))
 let ψ:Ext E →+* K:=eval₂Hom (φ.comp MvPolynomial.C) v
 have he:ψ.comp (inc E).toRingHom=φ:=by
  ext
  · simp[ψ,inc]
  · simp[ψ,inc,v,eval₂Hom_X']
 have hf (p:Poly E):ψ (inc E p)=φ p:=DFunLike.congr_fun he p
 refine⟨RingHom.ker ψ,RingHom.ker_isPrime _,?_,?_⟩
 · ext p
   change ψ (inc E p)=0↔φ p=0
   rw[hf]
 change ψ (eqn D A)=0
 have hd:φ D≠0:=hs
 have hw:ψ (W E)=φ A/φ D:=by simp[ψ,v,W,eval₂Hom_X']
 rw[eqn,map_sub,map_mul,hf,hf,hw,mul_div_cancel₀ _ hd,sub_self]
theorem nbR(D A:Poly E)(hd:D.totalDegree+1≤k)(ha:A.totalDegree≤k)
  (hf:f.totalDegree≤n):
  ∃g:Poly E,g.totalDegree≤n*k ∧
   inc E D^n*f-inc E g∈Ideal.span {eqn D A}:=by
 let I:=Ideal.span {eqn D A}
 let φ:=Ideal.Quotient.mk I
 have he:φ (inc E D)*φ (W E)=φ (inc E A):=by
  rw[←map_mul]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
 have ht:∃g:Poly E,g.totalDegree≤n*k ∧
   φ (inc E D)^n*φ f=φ (inc E g):=by
  refine hOk (fun m p=> ∃g:Poly E,g.totalDegree≤ m*k ∧
   φ (inc E D)^m*φ p=φ (inc E g)) ?_ ?_ ?_ hf
  · intro m c
    refine⟨D^m*C c,(totalDegree_mul ..).trans ?_,?_⟩
    · rw[totalDegree_C,add_zero]
      exact(totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (by omega))
    · rw[map_mul (inc E),map_pow (inc E),show inc E (C c)=C c from (inc E).commutes _,
       map_mul φ,map_pow]
  · rintro m p q ⟨g,hg,hp⟩ ⟨g',hg',hq⟩
    exact⟨g+g',(totalDegree_add ..).trans (max_le hg hg'),
     by rw[map_add,mul_add,hp,hq,map_add,map_add]⟩
  · rintro m p i ⟨g,hg,hp⟩
    rw[Nat.succ_mul]
    cases i with
    | none=>
     refine⟨g*A,(totalDegree_mul ..).trans (Nat.add_le_add hg ha),?_⟩
     rw[pow_succ,map_mul,mul_mul_mul_comm,hp,he,map_mul,map_mul]
    | some i=>
     refine⟨g*(D*MvPolynomial.X i),(totalDegree_mul ..).trans
      (Nat.add_le_add hg ((totalDegree_mul ..).trans ?_)),?_⟩
     · rw[totalDegree_X];exact hd
     rw[pow_succ,map_mul,mul_mul_mul_comm,hp,map_mul (inc E),map_mul (inc E)]
     simp only[inc,rename_X,map_mul]
 obtain⟨g,hg,heq⟩:=ht
 refine⟨g,hg,Ideal.Quotient.eq.mp ?_⟩
 rw[map_mul,map_pow]
 exact heq
theorem hOK(he:eqn D A∈Q)(hd:eval x D≠0)
  (hx:x∈zeroLocus E (base Q)):dO1 D A x∈zeroLocus E Q:=by
 let y:=dO1 D A x
 have hi:Ideal.span {eqn D A}≤RingHom.ker (eval y):=by
  rw[Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,eqn,map_sub,map_mul,dOZ,dOZ]
  change eval x D*eval y (MvPolynomial.X none)-eval x A=0
  rw[eval_X]
  change eval x D*(eval x A/eval x D)-eval x A=0
  rw[mul_div_cancel₀ _ hd,sub_self]
 intro p hp
 obtain⟨g,_,hg⟩:=nbR D A (k:=D.totalDegree+1+A.totalDegree)
  (by omega) (by omega) (le_refl p.totalDegree)
 have hh:g∈base Q:=by
  have h:=(Ideal.span_singleton_le_iff_mem _).mpr he hg
  have hh:=Q.sub_mem (Q.mul_mem_left (inc E D^p.totalDegree) hp) h
  rw[sub_sub_cancel] at hh
  exact hh
 have h₀:eval x g=0:=by rw[←aeval_eq_eval];exact hx g hh
 have h:=hi hg
 rw[RingHom.mem_ker,map_sub,map_mul,map_pow,dOZ,dOZ] at h
 rw[aeval_eq_eval]
 change eval x D^p.totalDegree*eval y p-eval x g=0 at h
 rw[h₀,sub_zero] at h
 exact(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hd)
theorem nbw(hp:Q.IsPrime)(he:eqn D A∈Q)(hd:D∉base Q):
  dim (base Q)=dim Q:=by
 refine le_antisymm (natDegree_affineHilbertPolynomial_le_of_injective _ (inclusion_inj Q)) ?_
 let c:=D.totalDegree+1+A.totalDegree
 letI:=hp
 let δ:=Ideal.Quotient.mk Q (inc E D)
 have hδ:δ≠0:=fun h=>hd (show inc E D∈Q from Ideal.Quotient.eq_zero_iff_mem.mp h)
 have hh (n:ℕ):affineHilbertFunction Q n≤affineHilbertFunction (base Q) (n*c):=by
  let U:=quotientDegreeLE Q n
  let T:=quotientDegreeLE (base Q) (n*c)
  let μ:=LinearMap.mulLeft E (δ^n)
  have hi:Function.Injective μ:=fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ hδ) h
  have hs:U.map μ≤T.map (inclusion Q).toLinearMap:=by
   rintro _ ⟨z,hz,rfl⟩
   obtain⟨p,hp',rfl⟩:=mem_quotientDegreeLE.mp hz
   obtain⟨g,hg,h⟩:=nbR D A (k:=c) (by unfold c;omega) (by unfold c;omega) hp'
   refine⟨_,mk_mem_quotientDegreeLE hg,?_⟩
   change Ideal.Quotient.mk Q (inc E g)=δ^n*Ideal.Quotient.mk Q p
   unfold δ
   rw[←map_pow,←map_mul]
   exact(Ideal.Quotient.eq.mpr ((Ideal.span_singleton_le_iff_mem _).mpr he h)).symm
  change finrank E U≤finrank E T
  rw[(Submodule.equivMapOfInjective μ hi U).finrank_eq,
   (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) T).finrank_eq]
  exact Submodule.finrank_mono hs
 let M:=(affineHilbertPolynomial (base Q)).comp (Polynomial.X*Polynomial.C (c:ℚ))
 have ht:Tendsto (fun n:ℕ=>n*c) atTop atTop:=by
  exact tendsto_atTop_mono (f:=fun n:ℕ=>n)
   (fun n=>Nat.le_mul_of_pos_right _ (by unfold c;omega)) tendsto_id
 have hb:∀ᶠ n:ℕ in atTop,(affineHilbertPolynomial Q).eval (n:ℚ)≤M.eval (n:ℚ):=by
  filter_upwards [eventually_eval_affineHilbertPolynomial Q,
   ht.eventually (eventually_eval_affineHilbertPolynomial (base Q))] with n hq hl
  unfold M
  rw[hq,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
   ←Nat.cast_mul,hl]
  exact_mod_cast hh n
 have hn:=(Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg Q) hb).1
 apply hn.trans
 unfold M
 rw[Polynomial.natDegree_comp]
 have hb':(Polynomial.X*Polynomial.C (c:ℚ)).natDegree≤1:=
  (Polynomial.natDegree_mul_le ..).trans (by simp)
 simpa[dim] using Nat.mul_le_mul_left (affineHilbertPolynomial (base Q)).natDegree hb'
section dHa
variable{σ:Type}{U:Ideal (MvPolynomial σ E)}{y:σ→E}
  {H G:MvPolynomial σ E}
theorem hOF(h:eval y H≠0)(n:ℕ):
  ∃F,1-H*F∈afE y (n+1):=by
 let c:=C (σ:=σ) (eval y H)⁻¹
 have h₁:1-H*c∈afE y 1:=by
  rw[afF,aeval_eq_eval,map_sub,map_one,map_mul,eval_C,mul_inv_cancel₀ h,sub_self]
 induction n with
 | zero=>exact⟨c,h₁⟩
 | succ n ih=>
  obtain⟨F,hF⟩:=ih
  refine⟨c+(1-H*c)*F,?_⟩
  rw[show 1-H*(c+(1-H*c)*F)=(1-H*F)*(1-H*c) by ring]
  rw[anC] at hF ⊢
  rw[pow_succ]
  exact Ideal.mul_mem_mul hF h₁
theorem dOS(hh:eval y H≠0)(hu:afE y (n+1)≤U)
  (hf:H*G∈U):G∈U:=by
 obtain⟨F,hF⟩:=hOF hh n
 rw[show G=F*(H*G)+G*(1-H*F) by ring]
 exact U.add_mem (U.mul_mem_left F hf) (U.mul_mem_left G (hu hF))
end dHa
def apF(F:Poly E):Embedding E J Y where
 afH:=aeval (fun i=>Option.elim i F MvPolynomial.X)
 anp:=some
 unit:=by intro i;rw[aeval_X];rfl
theorem hOT(F G:Poly E):(apF F).afH (inc E G)=G:=by
 have he:(apF F).afH.comp (inc E)=AlgHom.id E (Poly E):=by
  ext i
  simp[apF,inc]
 exact DFunLike.congr_fun he G
theorem hOe(hd:eval x D≠0)(A:Poly E)(n:ℕ):
  ∃F:Poly E,(apF F).image x=dO1 D A x∧D*F-A∈afE x (n+1):=by
 obtain⟨g,hg⟩:=hOF hd n
 have he:D*(g*A)-A∈afE x (n+1):=by
  rw[show D*(g*A)-A=(-A)*(1-D*g) by ring]
  exact Ideal.mul_mem_left _ _ hg
 refine⟨g*A,?_,he⟩
 have h₁:D*(g*A)-A∈afE x 1:=by
  rw[anC] at he
  have hl:=Ideal.pow_le_pow_right (I:=afE x 1) (show 1≤n+1 by omega)
  rw[pow_one] at hl
  exact hl he
 rw[afF,aeval_eq_eval,map_sub,map_mul,sub_eq_zero] at h₁
 funext i
 cases i with
 | some i=>exact(apF (g*A)).value x i
 | none=>
  change eval x ((apF (g*A)).afH (MvPolynomial.X none))=eval x A/eval x D
  rw[apF,aeval_X]
  exact(eq_div_iff hd).mpr ((mul_comm _ _).trans h₁)
theorem dO5(he:eqn D A∈Q)(hd:eval x D≠0)(n:ℕ):
  amX Q (dO1 D A x) n=amX (base Q) x n:=by
 obtain⟨g,hg,hg'⟩:=hOe hd A n
 let B:=apF g
 let U:=base Q⊔afE x (n+1)
 let y:=dO1 D A x
 let L:=Q⊔afE y (n+1)
 have hEq:B.afH (eqn D A)∈afE x (n+1):=by
  unfold B
  rw[eqn,map_sub,map_mul,hOT,hOT]
  change D*aeval (fun i:Y=>Option.elim i g MvPolynomial.X) (MvPolynomial.X none)-A∈_
  rw[aeval_X]
  exact hg'
 have hloc:L=B.pull U:=by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro p hp
    obtain⟨q,_,h⟩:=nbR D A (k:=D.totalDegree+1+A.totalDegree)
     (by omega) (by omega) (le_refl p.totalDegree)
    have hq:q∈base Q:=by
     have hh:=Q.sub_mem (Q.mul_mem_left (inc E D^p.totalDegree) hp)
      ((Ideal.span_singleton_le_iff_mem _).mpr he h)
     rw[sub_sub_cancel] at hh
     exact hh
    have h':B.afH (inc E D^p.totalDegree*p-inc E q)∈U:=by
     have hle:Ideal.span {eqn D A}≤B.pull (afE x (n+1)):=
      (Ideal.span_singleton_le_iff_mem _).mpr hEq
     exact Ideal.mem_sup_right (hle h)
    have hac (f:Poly E):B.afH (inc E f)=f:=hOT g f
    rw[map_sub,map_mul,map_pow,hac,hac] at h'
    have h'':=U.add_mem h' (show q∈U from Ideal.mem_sup_left hq)
    rw[sub_add_cancel] at h''
    exact dOS (H:=D^p.totalDegree) (by rw[map_pow];exact pow_ne_zero _ hd)
     (show afE x (n+1)≤U from le_sup_right) h''
  · change afE y (n+1)≤B.pull U
    rw[show y=B.image x from hg.symm]
    exact(B.anD x _).trans (Ideal.comap_mono le_sup_right)
  intro p hp
  have hi:∀t∈U,inc E t∈L:=by
   intro t ht
   obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp ht
   rw[map_add]
   exact L.add_mem (Ideal.mem_sup_left ha)
    (Ideal.mem_sup_right (dO0 (y:=y) hb))
  have hw:inc E g-W E∈L:=by
   have hm:=hi _ (Ideal.mem_sup_right hg')
   rw[map_sub,map_mul] at hm
   refine dOS (y:=y) (H:=inc E D) (by rw[dOZ];exact hd)
    (show afE y (n+1)≤L from le_sup_right) ?_
   rw[mul_sub]
   have h₀:=L.sub_mem hm (show eqn D A∈L from Ideal.mem_sup_left he)
   rw[eqn,sub_sub_sub_cancel_right] at h₀
   exact h₀
  have hc:inc E (B.afH p)-p∈L:=by
   let π:=Ideal.Quotient.mkₐ E L
   have hh:π.comp ((inc E).comp B.afH)=π:=by
    ext i
    cases i with
    | some i=>
     rw[AlgHom.comp_apply,AlgHom.comp_apply,show B.afH (MvPolynomial.X (some i)) =
      MvPolynomial.X i from B.unit i]
     simp[inc]
    | none=>
     rw[AlgHom.comp_apply,AlgHom.comp_apply]
     change Ideal.Quotient.mk L (inc E (aeval
      (fun i:Y=>Option.elim i g MvPolynomial.X) (MvPolynomial.X none))) =
      Ideal.Quotient.mk L (W E)
     rw[aeval_X]
     exact Ideal.Quotient.eq.mpr hw
   exact Ideal.Quotient.eq.mp (DFunLike.congr_fun hh p)
  have ht:=L.sub_mem (hi (B.afH p) hp) hc
  rw[sub_sub_cancel] at ht
  exact ht
 rw[←B.amY (base Q) x n]
 unfold amX
 rw[B.anh]
 exact congrArg (fun I:Ideal (Ext E)=>finrank E (Ext E ⧸ I)) hloc
end aaa.nbu
end
end
section
/-! Filtered rank on the derivative graph. A layer with W exponent k
has the forced factor S^(2*k-m) when k is above m/2. Multiples of D in
this layer reduce to the preceding layer by D W = A. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.nbu
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
section Subspace
variable{E U:Type} [Field E][CommRing U][Algebra E U]
def times(x:U)(V:Submodule E U):=V.map (LinearMap.mul E U x)
instance hO4 {x:U} {V:Submodule E U} [FiniteDimensional E V]:
  FiniteDimensional E (times x V):=by unfold times;infer_instance
theorem dP0[IsDomain U]{x:U}(hx:x≠0)(V:Submodule E U):
  finrank E (times x V)=finrank E V:=
 (Submodule.equivMapOfInjective (LinearMap.mul E U x)
  (fun _ _ h=>mul_left_cancel₀ hx h) V).finrank_eq.symm
theorem dPK[IsDomain U]{D x:U}(hD:D≠0)
  {V M P:Submodule E U} [FiniteDimensional E V][FiniteDimensional E M]
  (h₁:∀z∈P,D*z∈V)(h₂:∀z∈P,x*(D*z)∈M):
  finrank E (M⊔times x V:Submodule E U)+finrank E P≤finrank E M+finrank E V:=by
 by_cases hx:x=0
 · have h:times x V= ⊥ := by simp[times,hx]
   rw[h,sup_bot_eq]
   have h':times D P≤V:=by rintro _ ⟨z,hz,rfl⟩;exact h₁ z hz
   exact Nat.add_le_add_left ((dP0 hD P).ge.trans (Submodule.finrank_mono h')) _
 have hi:times (x*D) P≤M⊓times x V:=by
  rintro _ ⟨z,hz,rfl⟩
  change x*D*z∈M⊓times x V
  rw[mul_assoc]
  exact⟨h₂ z hz,D*z,h₁ z hz,rfl⟩
 have he:=Submodule.finrank_sup_add_finrank_inf_eq M (times x V)
 have hr:=Submodule.finrank_mono hi
 rw[dP0 (mul_ne_zero hx hD)] at hr
 rw[dP0 hx V] at he
 omega
end Subspace
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t:ℕ}{B:Box J}
abbrev up(Q:Ideal (Ext E)) (F:Poly E):=Ideal.Quotient.mk Q (inc E F)
abbrev pole(Q:Ideal (Ext E)):=Ideal.Quotient.mk Q (W E)
def level(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(n:ℕ):=
 (B.view (base Q) (B.a*n/(500*l)) (B.b*n/(500*l))).map (inclusion Q).toLinearMap
def H(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(n:ℕ):=finrank E (level B l Q n)
instance hOI:FiniteDimensional E (level B l Q n):=by unfold level;infer_instance
theorem hOJ:x∈level B l Q n↔
  ∃f∈B.frame E (B.a*n/(500*l)) (B.b*n/(500*l)),up Q f=x:=by
 constructor
 · rintro ⟨u,hu,rfl⟩
   obtain⟨f,hf,rfl⟩:=B.az0.mp hu
   exact⟨f,hf,rfl⟩
 · rintro ⟨f,hf,rfl⟩
   exact⟨_,B.az0.mpr ⟨f,hf,rfl⟩,rfl⟩
theorem hOa:H B l Q n =
  B.size (base Q) (B.a*n/(500*l)) (B.b*n/(500*l)):=
 (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.symm
theorem dQx(hl:0<l)(B:Box J)(Q:Ideal (Ext E))(n:ℕ):
  H B l Q (n*(500*l))=affineHilbertFunction ((B.aeX E).pull (base Q)) n:=by
 rw[hOa,←mul_assoc B.a n,←mul_assoc B.b n,Nat.mul_div_cancel _ (by omega:0<500*l),
  Nat.mul_div_cancel _ (by omega:0<500*l),B.aAf]
theorem dPV(hm:n≤ m):level B l Q n≤level B l Q m:=
 Submodule.map_mono (B.ah8
  (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm))
  (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)))
theorem dPD(B:Box J)(l:ℕ)(Q:Ideal (Ext E)):Monotone (H B l Q):=
 fun _ _ h=>Submodule.finrank_mono (dPV h)
theorem dPW(hl:0<l)(hx:x∈level B l Q i)(hy:y∈level B l Q j):
  x*y∈level B l Q (i+j):=by
 obtain⟨p,hp,rfl⟩:=hOJ.mp hx
 obtain⟨q,hq,rfl⟩:=hOJ.mp hy
 have hb (b:ℕ):b*i/(500*l)+b*j/(500*l)≤b*(i+j)/(500*l):=by
  rw[Nat.le_div_iff_mul_le (by omega:0<500*l),add_mul,mul_add]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
 exact hOJ.mpr ⟨_,B.azR (hb _) (hb _) (B.azS hp hq),
  by simp only[up,map_mul]⟩
theorem level_one(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(n:ℕ):
  (1:Ext E ⧸ Q)∈level B l Q n:=
 hOJ.mpr ⟨_,B.az2 E _ _,by simp[up]⟩
theorem dOv(hl:0<l)(hx:x∈level B l Q i)(n:ℕ):
  x^n∈level B l Q (n*i):=by
 induction n with
 | zero=>rw[pow_zero];exact level_one ..
 | succ n ih=>rw[pow_succ,Nat.succ_mul];exact dPW hl ih hx
theorem dOC(hs:af0 B l s v)(ho:abo (fun _=>1) a F)
  (ht:abo Fin.val w F)(ha:500*a≤n*s)(hw:500*w≤n*v):
  up Q F∈level B l Q n:=by
 have hl:0<500*l:=by have:=hs.pos;omega
 refine hOJ.mpr ⟨F,B.azZ.mpr ⟨?_,?_⟩,rfl⟩
 · rw[hs.first]
   apply ho.mono
   rw[Nat.le_div_iff_mul_le hl]
   calc
    _=l*(500*a):=by ring
    _≤l*(n*s):=Nat.mul_le_mul_left _ ha
    _=l*s*n:=by ring
    _≤_:=Nat.mul_le_mul_right _ hs.horizontal
 · rw[hs.second]
   apply ht.mono
   rw[Nat.le_div_iff_mul_le hl]
   calc
    _=l*(500*w):=by ring
    _≤l*(n*v):=Nat.mul_le_mul_left _ hw
    _=l*v*n:=by ring
    _≤_:=Nat.mul_le_mul_right _ hs.vertical
/-- D and A can use the wider allowance 270. S always fits in 253. -/
structure Room(B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (D A S:Poly E):Prop where
 pos:0<l
 nonzero:up Q D≠0
 graph:pole Q*up Q D=up Q A
 den:up Q D∈level B l Q 270
 num:up Q A∈level B l Q 270
 dOt:up Q S∈level B l Q 253
theorem agE(hs:af0 B l s v)(hs':109≤ s)(hv:109≤v)
  (hz:Data R (s/2) ((v+1)/2))(hd:sep R∉base Q)(he:eqn (sep R) (num d R)∈Q):
  Room B l Q (sep R) (num d R) (last R):=by
 refine⟨hs.pos,fun h=>hd (show inc E (sep R)∈Q from Ideal.Quotient.eq_zero_iff_mem.mp h),?_,?_,?_,?_⟩
 · rw[mul_comm]
   exact(show up Q (sep R)*pole Q=up Q (num d R) by
    unfold up pole
    rw[←map_mul]
    exact Ideal.Quotient.eq.mpr he)
 · exact dOC hs hz.bou.1 hz.bou.2 (by omega) (by omega)
 · exact dOC hs (hz.boI d).1 (hz.boI d).2 (by omega) (by omega)
 · exact dOC hs hz.hOH.1 hz.hOH.2 (by omega) (by omega)
/-- Exponent of S that is present after combining W and V powers. -/
def asW(m k:ℕ):=2*k-m
def width(m k:ℕ):=253*(m-asW m k)
def factor(Q:Ideal (Ext E))(S:Poly E)(m k:ℕ):=pole Q^k*up Q S^asW m k
def axa(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(m z k:ℕ):=
 times (factor Q S m k) (level B l Q (width m k+270*(z+1)))
def rows(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(m z:ℕ):
  ℕ→ Submodule E (Ext E ⧸ Q)
 | 0=>axa B l Q S m z 0
 | k+1=>rows B l Q S m z k⊔axa B l Q S m z (k+1)
instance aKL:FiniteDimensional E (axa B l Q S m z k):=by unfold axa;infer_instance
instance hOS:FiniteDimensional E (rows B l Q S m z k):=by
 induction k with
 | zero=>rw[rows];infer_instance
 | succ k ih=>rw[rows];infer_instance
theorem hOE(h:i≤k):axa B l Q S m z i≤rows B l Q S m z k:=by
 induction k with
 | zero=>rw[show i=0 by omega,rows]
 | succ k ih=>
  rw[rows]
  rcases eq_or_lt_of_le h with he|he
  · rw[he];exact le_sup_right
  exact(ih (by omega)).trans le_sup_left
theorem Room.reduction(h:Room B l Q D A S)(hk:k+1≤ m)
  (hx:x∈level B l Q (width m (k+1)+270*z)):
  factor Q S m (k+1)*(up Q D*x)∈rows B l Q S m z k:=by
 let j:=asW m (k+1)-asW m k
 have hsum:asW m k+j=asW m (k+1):=by unfold j asW;omega
 have hn:253*j+(270+(width m (k+1)+270*z))≤width m k+270*(z+1):=by
  unfold width j asW
  omega
 have hy:=dPW h.pos (dOv h.pos h.dOt j) (dPW h.pos h.num hx)
 apply hOE (le_refl k)
 refine⟨_,dPV (by rw[mul_comm j];exact hn) hy,?_⟩
 change factor Q S m k*_=_
 rw[factor,factor,←hsum,pow_add,pow_succ,←h.graph]
 ring
theorem Room.bound[Q.IsPrime](h:Room B l Q D A S)(hk:k≤ m)(z:ℕ):
  finrank E (rows B l Q S m z k) +
    ∑i∈range k,H B l Q (width m (i+1)+270*z) ≤
   H B l Q (253*m+270*(z+1)) + ∑i∈range k,H B l Q (width m (i+1)+270*(z+1)):=by
 induction k with
 | zero=>
  have he:factor Q S m 0=1:=by simp[factor,asW]
  rw[rows,axa,he,dP0 one_ne_zero,
   show width m 0=253*m by unfold width asW;omega]
  simp[H]
 | succ k ih=>
  have step:=dPK (M:=rows B l Q S m z k)
   (V:=level B l Q (width m (k+1)+270*(z+1)))
   (P:=level B l Q (width m (k+1)+270*z)) h.nonzero
   (fun _ hx=>dPV (by omega) (dPW h.pos h.den hx))
   (fun _ hx=>h.reduction hk hx)
  rw[rows,sum_range_succ,sum_range_succ]
  simp only[axa,H] at *
  have hb:=ih (by omega)
  omega
/-- Products of chart slots, before collecting equal powers of W. -/
inductive Cover(B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (S:Poly E) (m:ℕ):
  (Ext E ⧸ Q)→ Prop
 | single (r j:ℕ) (x:Ext E ⧸ Q) (hr:2*r+j≤ m)
   (hx:x∈level B l Q (253*(m-j))):
   Cover B l Q S m (pole Q^r*(up Q S*pole Q)^j*x)
 | add {x y:Ext E ⧸ Q} (hx:Cover B l Q S m x) (hy:Cover B l Q S m y):
   Cover B l Q S m (x+y)
namespace Cover
theorem mul_single(hl:0<l)(hx:Cover B l Q S m x)(hr:2*r+j≤n)
  (hy:y∈level B l Q (253*(n-j))):
  Cover B l Q S (m+n) (x*(pole Q^r*(up Q S*pole Q)^j*y)):=by
 induction hx with
 | single p q u hp hu=>
  have hz:=single (S:=S) (m:=m+n) (p+r) (q+j) (u*y)
   (by omega) (dPV (by omega) (dPW hl hu hy))
  rw[pow_add,pow_add] at hz
  convert hz using 1
  ring
 | add _ _ ih iq=>rw[add_mul];exact ih.add iq
theorem mul(hl:0<l)(hx:Cover B l Q S m x)(hy:Cover B l Q S n y):
  Cover B l Q S (m+n) (x*y):=by
 induction hy with
 | single r j u hr hu=>exact mul_single hl hx hr hu
 | add _ _ ih iq=>rw[mul_add];exact ih.add iq
theorem collect(hl:0<l)(hS:up Q S∈level B l Q 253)(hx:Cover B l Q S m x)(z:ℕ):
  x∈rows B l Q S m z m:=by
 induction hx with
 | single r j u hr hu=>
  let k:=r+j
  have hk:k≤ m:=by unfold k;omega
  have hj:asW m k≤j:=by unfold asW k;omega
  let p:=j-asW m k
  have hj':asW m k+p=j:=by unfold p;omega
  have hv:=dPW hl (dOv hl (show up Q S∈level B l Q 253 from by
   exact hS) p) hu
  have hw:p*253+253*(m-j)≤width m k+270*(z+1):=by unfold width;omega
  apply hOE hk
  refine⟨_,dPV hw hv,?_⟩
  change factor Q S m k*_=_
  rw[factor,show k=r+j from rfl,pow_add,mul_pow]
  have he:up Q S^asW m k*up Q S^p=up Q S^j:=by rw[←pow_add,hj']
  rw[←he]
  ring
 | add _ _ ih iq=>exact Submodule.add_mem _ ih iq
theorem anp(hl:0<l)(i:hOd B l):
  Cover B l Q (last R) (500*l) (Ideal.Quotient.mk Q ((aeX B hl R).afH (MvPolynomial.X i))):=by
 have he:(aeX B hl R).afH (MvPolynomial.X i)=afH B l R i:=aeval_X ..
 rw[he]
 cases i with
 | inr j=>
  have h:=single (S:=last R) (m:=500*l) 0 j.val 1 (by omega)
   (level_one B l Q (253*(500*l-j.val)))
  simpa[afH,V,up,pole] using h
 | inl z=>
  obtain⟨p,i⟩:=z
  have hm:monomial p.val 1∈B.frame E (B.a*253) (B.b*253):=by
   rw[Box.frame,mem_restrictSupport_iff]
   rw[support_monomial,ite_eq_right one_ne_zero,Finset.coe_singleton,Set.singleton_subset_iff]
   exact p.property
  have hz:up Q (monomial p.val 1)∈level B l Q (253*(500*l-0)):=by
   apply hOJ.mpr
   rw[Nat.sub_zero,←mul_assoc B.a 253,←mul_assoc B.b 253,Nat.mul_div_cancel _ (by omega:0<500*l),
    Nat.mul_div_cancel _ (by omega:0<500*l)]
   exact⟨_,hm,rfl⟩
  have h:=single (S:=last R) (m:=500*l) i.val 0 _ (by omega) hz
  simpa[afH,up,pole,mul_comm] using h
theorem polynomial(hl:0<l){p:MvPolynomial (hOd B l) E}(hp:p.totalDegree≤n):
  Cover B l Q (last R) (n*(500*l)) (Ideal.Quotient.mk Q ((aeX B hl R).afH p)):=by
 refine hOk (fun k f=>
  Cover B l Q (last R) (k*(500*l)) (Ideal.Quotient.mk Q ((aeX B hl R).afH f))) ?_ ?_ ?_ hp
 · intro k c
   have hh:up Q (C c)∈level B l Q (253*(k*(500*l)-0)):=by
    exact hOJ.mpr ⟨_,B.azZ.mpr ⟨(abo.const c).mono (Nat.zero_le _),
     (abo.const c).mono (Nat.zero_le _)⟩,rfl⟩
   have h:=single (S:=last R) (m:=k*(500*l)) 0 0 _ (by omega) hh
   rw[show(aeX B hl R).afH (C c)=C c from (aeX B hl R).afH.commutes c]
   simpa[up,inc] using h
 · intro k p q hp hq
   rw[map_add,map_add]
   exact hp.add hq
 · intro k p i hp
   rw[map_mul,map_mul,Nat.succ_mul]
   exact mul hl hp (anp hl i)
end Cover
def nbB(hl:0<l)(R:Poly E)(Q:Ideal (Ext E))(n:ℕ):=
 (quotientDegreeLE ((aeX B hl R).pull Q) n).map ((aeX B hl R).factor Q).toLinearMap
instance nbA {hl:0<l}:
  FiniteDimensional E (nbB (B:=B) hl R Q n):=by unfold nbB;infer_instance
def dPG(B:Box J)(hl:0<l)(R:Poly E)(Q:Ideal (Ext E))(n:ℕ):=
 affineHilbertFunction ((aeX B hl R).pull Q) n
theorem dPH(hl:0<l)(R:Poly E)(Q:Ideal (Ext E))(n:ℕ):
  dPG B hl R Q n=finrank E (nbB (B:=B) hl R Q n):=
 (Submodule.equivMapOfInjective ((aeX B hl R).factor Q).toLinearMap
  ((aeX B hl R).amF Q).1 _).finrank_eq
theorem hOn(hl:0<l)(B:Box J)(R:Poly E)(Q:Ideal (Ext E))(n:ℕ):
  affineHilbertFunction ((B.aeX E).pull (base Q)) (253*n)≤dPG B hl R Q n:=by
 rw[←B.aAf,dPH]
 have hle:(B.view (base Q) (B.a*(253*n)) (B.b*(253*n))).map
   (inclusion Q).toLinearMap≤nbB (B:=B) hl R Q n:=by
  rintro _ ⟨x,hx,rfl⟩
  obtain⟨p,hp,rfl⟩:=B.az0.mp hx
  obtain⟨hp₁,hp₂⟩:=B.azZ.mp hp
  obtain⟨g,hg,he⟩:=ady B (R:=R) hl hp₁ hp₂ (r:=0) (by omega)
  rw[pow_zero,mul_one] at he
  refine⟨_,mk_mem_quotientDegreeLE hg,?_⟩
  change Ideal.Quotient.mk Q ((aeX B hl R).afH g)=Ideal.Quotient.mk Q (inc E p)
  rw[he]
 exact(Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.trans_le
  (Submodule.finrank_mono hle)
theorem Room.raw[Q.IsPrime](h:Room B l Q D A (last R))(n z:ℕ):
  dPG B h.pos R Q n + ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+270*z) ≤
   H B l Q (253*(n*(500*l))+270*(z+1)) +
   ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+270*(z+1)):=by
 have hle:nbB (B:=B) h.pos R Q n≤rows B l Q (last R) (n*(500*l)) z (n*(500*l)):=by
  rintro _ ⟨u,hu,rfl⟩
  obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hu
  exact Cover.collect h.pos h.dOt (Cover.polynomial h.pos hp) z
 rw[dPH]
 exact(Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans (h.bound le_rfl z)
theorem Room.telescope[Q.IsPrime](h:Room B l Q D A (last R))(n z:ℕ):
  z*dPG B h.pos R Q n + ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)) ≤
   z*H B l Q (253*(n*(500*l))+270*z) +
   ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+270*z):=by
 induction z with
 | zero=>simp
 | succ z ih=>
  have hm:=Nat.mul_le_mul_left z (dPD B l Q
   (show 253*(n*(500*l))+270*z≤253*(n*(500*l))+270*(z+1) by omega))
  have hs:=h.raw n z
  rw[Nat.succ_mul z,Nat.succ_mul z]
  omega
end aaa.nbu
end
/-! A common shift of all layers makes the lost ranks telescope before
we round to the original chart. This removes the need to control any
quasipolynomial of the fractional degree. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.nbu
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
section Estimates
open Polynomial
variable{P:Polynomial ℚ}
theorem dON(h:P.natDegree≤2)(x:ℚ):
  P.eval x=P.coeff 2*x^2+P.coeff 1*x+P.coeff 0:=by
 rw[Polynomial.eval_eq_sum_range' (show P.natDegree<3 by omega)]
 simp[sum_range_succ]
 ring
theorem hOl(h:P.natDegree≤1)(x:ℚ):
  P.eval x=P.coeff 1*x+P.coeff 0:=by
 rw[Polynomial.eval_eq_sum_range' (show P.natDegree<2 by omega)]
 simp[sum_range_succ]
 ring
theorem dOM(h:P.natDegree≤2){a b c:ℚ}
  (he:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)≤a*(n:ℚ)^2+b*n+c):
  P.coeff 2≤a:=by
 let M:=Polynomial.monomial 2 a+Polynomial.monomial 1 b+Polynomial.C c
 have hm:M.natDegree≤2:=by
  refine(Polynomial.natDegree_add_le ..).trans (max_le ?_ (by simp))
  exact(Polynomial.natDegree_add_le ..).trans
   (max_le (Polynomial.natDegree_monomial_le _) ((Polynomial.natDegree_monomial_le _).trans (by decide)))
 have hh:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)≤M.eval (n:ℚ):=by
  simpa only[M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
 have ht:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le h hm hh
 simpa[M,Polynomial.coeff_monomial] using ht
theorem hOi(h:P.natDegree≤1){a b:ℚ}
  (he:∀ᶠ n:ℕ in atTop,a*(n:ℚ)+b≤P.eval (n:ℚ)):
  a≤P.coeff 1:=by
 let M:=Polynomial.monomial 1 a+Polynomial.C b
 have hm:M.natDegree≤1:=
  (Polynomial.natDegree_add_le ..).trans (max_le (Polynomial.natDegree_monomial_le _) (by simp))
 have hh:∀ᶠ n:ℕ in atTop,M.eval (n:ℚ)≤P.eval (n:ℚ):=by
  simpa only[M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
 have ht:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm h hh
 simpa[M,Polynomial.coeff_monomial] using ht
theorem hOP(n:ℕ):
  (∑i∈range n,((n:ℚ)-i-1))=n*(n-1:ℚ)/2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_succ]
  have hh: ∑i∈range n,((n:ℚ)+1-i-1) =
    ∑i∈range n,(((n:ℚ)-i-1)+1):=by
   exact sum_congr rfl fun i _=>by ring
  rw[hh,sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul]
  ring
theorem area(n:ℕ):
  (∑i∈range (n+n),(width (n+n) (i+1):ℚ))≤253*3*((n+n:ℕ):ℚ)^2/4:=by
 rw[sum_range_add]
 have hf:(∑i∈range n,(width (n+n) (i+1):ℚ))=n*(253*(n+n:ℚ)):=by
  have hh (i:ℕ) (hi:i∈range n):width (n+n) (i+1)=253*(n+n):=by
   have:=mem_range.mp hi
   unfold width asW
   omega
  rw[sum_congr rfl (fun i hi=>Nat.cast_inj (R:=ℚ) |>.mpr (hh i hi)),sum_const,card_range,nsmul_eq_mul]
  push_cast
  rfl
 have ht:(∑i∈range n,(width (n+n) (n+i+1):ℚ)) =
   506*(∑i∈range n,((n:ℚ)-i-1)):=by
  rw[mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have he:=mem_range.mp hi
  have hh:width (n+n) (n+i+1)=506*(n-(i+1)):=by unfold width asW;omega
  rw[hh,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  ring
 rw[hf,ht,hOP]
 push_cast
 linarith [Nat.cast_nonneg (α:=ℚ) n]
/-- Bound the error of one long difference. Only finitely many initial
values can be off the Hilbert polynomial. -/
theorem difference{f:ℕ→ℕ}(hm:Monotone f)(hp:P.natDegree≤2)
  (he:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)=(f n:ℚ)):
  ∃d:ℚ, ∀n:ℕ,(f (n+27001):ℚ)≤(f n:ℚ)+2*P.coeff 2*27001*n+d:=by
 obtain⟨k,hk⟩:=eventually_atTop.1 he
 let D:=fun n:ℕ=>(f (n+27001):ℚ)-f n-2*P.coeff 2*27001*n
 let u:=P.coeff 2*27001^2+P.coeff 1*27001
 refine⟨max u (∑i∈range k, |D i|),fun n=> ?_⟩
 by_cases h:n<k
 · have hh: |D n| ≤ ∑i∈range k, |D i| :=
    single_le_sum (f:=fun i=> |D i|) (fun _ _=>abs_nonneg _) (mem_range.mpr h)
   have hx:=(le_abs_self (D n)).trans (hh.trans (le_max_right u _))
   unfold D at hx ⊢
   linarith only[hx]
 have h₁:=hk n (by omega)
 have h₂:=hk (n+27001) (by omega)
 rw[←h₁,←h₂,dON hp,dON hp]
 push_cast
 have hh:=le_max_left u (∑i∈range k, |D i|)
 unfold u at hh ⊢
 linarith only[hh]
end Estimates
local notation "J" => Fin 4
local notation "Y" => Option J
variable{E:Type} [Field E]{Q:Ideal (MvPolynomial Y E)}
 {D A R:MvPolynomial J E}{B:Box J}{l:ℕ}
theorem dQy(hl:0<l)(hd:dim (base Q)=2)(B:Box J):
  ∃d:ℚ, ∀t:ℕ,(H B l Q (t+270*(100*(500*l))):ℚ) ≤
   H B l Q t+(2*coeff (B.aeX E) (base Q) 2*27001/(500*l:ℚ))*t+d:=by
 let P:=(B.aeX E).pull (base Q)
 have hm:Monotone (affineHilbertFunction P):=by
  intro i j h
  unfold P
  rw[←dQx hl,←dQx hl]
  exact dPD B l Q (Nat.mul_le_mul_right _ h)
 have hp:dim P=2:=((B.aeX E).dimension (base Q)).trans hd
 obtain⟨d,h⟩:=difference hm hp.le (eventually_eval_affineHilbertPolynomial P)
 refine⟨d,fun t=> ?_⟩
 let n:=t/(500*l)
 have h₁:n*(500*l)≤t:=Nat.div_mul_le_self ..
 have h₂:t<(n+1)*(500*l):=by
  rw[mul_comm]
  exact Nat.lt_mul_div_succ _ (by omega)
 have hu:=dPD B l Q
  (show t+270*(100*(500*l))≤(n+27001)*(500*l) by
   rw[add_mul] at h₂ ⊢
   omega)
 have hv:=dPD B l Q h₁
 rw[dQx hl] at hu hv
 let c:=coeff (B.aeX E) (base Q) 2
 have hc:0≤c:=amq hd.le
 have ht:(n:ℚ)≤t/(500*l:ℚ):=by
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast h₁
 have hz:=mul_le_mul_of_nonneg_left ht (show 0≤2*c*27001 by positivity)
 rw[←mul_div_assoc,mul_comm (2*c*27001) (t:ℚ),mul_div_assoc,mul_comm (t:ℚ)] at hz
 exact(Nat.cast_le.mpr hu).trans ((h n).trans
  (add_le_add (add_le_add (Nat.cast_le.mpr hv) hz) le_rfl))
theorem dIs{N m n:ℕ}(hN:0<N)(hm:m=n*N)
  (h2:∃z,m=z+z){c d b u f:ℚ}(hc:0≤c)
  (hs:(100*N:ℚ)*f ≤
   (100*N:ℚ)*(c*(253*n+27000:ℚ)^2+b*(253*n+27000:ℚ)+u) +
   (2*c*27001/N)*(∑i∈range m,(width m (i+1):ℚ))+m*d):
  f≤(166500*c)*(n:ℚ)^2 +
    (2*c*253*27000+b*253+d/100)*(n:ℚ) +
    (c*27000^2+b*27000+u):=by
 have hw:(∑i∈range m,(width m (i+1):ℚ))≤253*3*(m:ℚ)^2/4:=by
  obtain⟨z,hz⟩:=h2
  rw[hz]
  exact area z
 have ht:=mul_le_mul_of_nonneg_left hw (show 0≤2*c*27001/(N:ℚ) by positivity)
 apply le_of_mul_le_mul_left _ (by positivity:0<(100*N:ℚ))
 refine hs.trans ?_
 refine(add_le_add (add_le_add le_rfl ht) le_rfl).trans ?_
 rw[hm,Nat.cast_mul]
 have he:(2*c*27001/N)*(253*3*((n:ℚ)*N)^2/4) =
   2*c*27001*253*3*(n:ℚ)^2*N/4:=by
  field_simp
 <;>ring
 rw[he]
 linarith only[show 0≤c*(n:ℚ)^2*N by positivity]
theorem Room.bfK[Q.IsPrime](h:Room B l Q D A (last R))
  (hd:dim (base Q)=2):
  ∃a b:ℚ, ∀ᶠ n:ℕ in atTop,(dPG B h.pos R Q n:ℚ) ≤
   (166500*coeff (B.aeX E) (base Q) 2)*(n:ℚ)^2+a*n+b:=by
 let N:=500*l
 let T:=100*N
 let p:=affineHilbertPolynomial ((B.aeX E).pull (base Q))
 let c:=coeff (B.aeX E) (base Q) 2
 have hc:0≤c:=amq hd.le
 have hp:p.natDegree≤2:=((B.aeX E).dimension _).trans_le hd.le
 have hl:=h.pos
 have hN:0<N:=by unfold N;omega
 obtain⟨d,hf⟩:=dQy h.pos hd B
 refine⟨2*c*253*27000+p.coeff 1*253+d/100,
  c*27000^2+p.coeff 1*27000+p.coeff 0,?_⟩
 obtain⟨r,hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial
  ((B.aeX E).pull (base Q)))
 filter_upwards [eventually_ge_atTop r] with n hn
 let m:=n*N
 have hm:∃z,m=z+z:=⟨n*(250*l),by unfold m N;ring⟩
 refine dIs (N:=N) (m:=m) hN rfl hm hc ?_
 have ht:=h.telescope n T
 have hv:(H B l Q (253*m+270*T):ℚ) =
   c*(253*n+27000:ℚ)^2+p.coeff 1*(253*n+27000:ℚ)+p.coeff 0:=by
  rw[show 253*m+270*T=(253*n+27000)*(500*l) by unfold m T N;ring,dQx h.pos,
    ←hr _ (show r≤253*n+27000 by omega)]
  rw[dON hp]
  push_cast
  rfl
 have hsum:(∑i∈range m,(H B l Q (width m (i+1)+270*T):ℚ)) ≤
   ∑i∈range m,((H B l Q (width m (i+1)):ℚ) +
    (2*c*27001/(N:ℚ))*(width m (i+1):ℚ)+d):=by
  refine sum_le_sum fun i hi=> ?_
  have h':=hf (width m (i+1))
  simpa only[T,N,Nat.cast_mul,Nat.cast_ofNat] using h'
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
 have ht':(T:ℚ)*dPG B h.pos R Q n+(∑i∈range m,(H B l Q (width m (i+1)):ℚ)) ≤
   T*(H B l Q (253*m+270*T):ℚ) +
   ∑i∈range m,(H B l Q (width m (i+1)+270*T):ℚ):=by
  exact_mod_cast ht
 rw[hv] at ht'
 rw[show(100:ℚ)*N=T by unfold T;push_cast;rfl]
 linarith only[ht',hsum]
theorem Room.upper[Q.IsPrime](h:Room B l Q D A (last R))
  (hd:dim (base Q)=2)(hq:dim Q=2):
  coeff (aeX B h.pos R) Q 2≤166500*coeff (B.aeX E) (base Q) 2:=by
 obtain⟨a,b,he⟩:=h.bfK hd
 let I:=(aeX B h.pos R).pull Q
 have hi:(affineHilbertPolynomial I).natDegree≤2:=
  ((aeX B h.pos R).dimension Q).trans_le hq.le
 apply dOM hi (b:=a) (c:=b)
 filter_upwards [he,eventually_eval_affineHilbertPolynomial I] with n hn hl
 rw[hl]
 exact hn
theorem lower(hl:0<l)(B:Box J)(R:MvPolynomial J E)
  (hd:dim (base Q)=1)(hq:dim Q=1):
  251*coeff (B.aeX E) (base Q) 1≤coeff (aeX B hl R) Q 1:=by
 let I:=(aeX B hl R).pull Q
 let P:=(B.aeX E).pull (base Q)
 have hi:(affineHilbertPolynomial I).natDegree≤1:=
  ((aeX B hl R).dimension Q).trans_le hq.le
 have hp:(affineHilbertPolynomial P).natDegree≤1:=
  ((B.aeX E).dimension _).trans_le hd.le
 refine le_trans (mul_le_mul_of_nonneg_right (by norm_num:(251:ℚ)≤253)
  (amq (B:=B.aeX E) hd.le)) ?_
 apply hOi hi (b:=(affineHilbertPolynomial P).coeff 0)
 obtain⟨r,hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial P)
 filter_upwards [eventually_ge_atTop r,eventually_eval_affineHilbertPolynomial I] with n hn he
 have ht:=hr (253*n) (by omega)
 rw[hOl hp] at ht
 push_cast at ht
 rw[he]
 have hu:(affineHilbertFunction P (253*n):ℚ)≤affineHilbertFunction I n:=
  Nat.cast_le.mpr (hOn hl B R Q n)
 change 253*(affineHilbertPolynomial P).coeff 1*n+(affineHilbertPolynomial P).coeff 0≤_
 linarith only[ht,hu]
end aaa.nbu
end
end
section
/-! Transfer the determinant cuts through the regular graph and discharge
the hypothesis of JetData.midgraph_reduced. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.nbu
open MvPolynomial Finset Filter Module abk.Geometry abk.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {D A F R:Poly E}{P Q:Ideal (Ext E)}{g:Ext E}
 {x:J→E}{s v e l i t n N:ℕ}{B:Box J}
 {T:Finset K}{j:K→J→E}{r:aeQ}
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}
theorem nbz(he:eqn D A∈Q)(hd:∀z∈T,eval (j z) D≠0):
  load Q T (dO1 D A ∘ j) (fun _=>1)=load (base Q) T j (fun _=>1):=by
 funext n
 unfold load
 refine sum_congr rfl fun z hz=> ?_
 rw[Function.comp_apply,dO5 he (hd z hz)]
theorem nby(D A:Poly E)(hj:Set.InjOn j (T:Set K)):
  Set.InjOn (dO1 D A ∘ j) (T:Set K):=by
 intro z hz y hy h
 exact hj hz hy (funext fun i=>congrFun h (some i))
theorem dO2
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g)
  (hv:eval x D≠0)(ht:0<t)(hn:0<N)
  (hf:F∈afE x t)(A:Poly E):
  g∈Q⊔afE (dO1 D A x) (t*N):=by
 let y:=dO1 D A x
 let I:=Q⊔afE y (t*N)
 have h₁:inc E (F^N)∈I:=by
  apply Ideal.mem_sup_right
  apply dO0
  change F^N∈afE x (t*N)
  rw[anC,pow_mul]
  rw[anC] at hf
  exact Ideal.pow_mem_pow hf _
 have h₂:inc E D^e*g-inc E (F^N)∈Q:=by
  apply Ideal.Quotient.eq.mp
  rw[map_mul,map_pow]
  exact he.symm
 have h₃:inc E D^e*g∈I:=by
  have hh:=I.add_mem (show inc E D^e*g-inc E (F^N)∈I from Ideal.mem_sup_left h₂) h₁
  rwa[sub_add_cancel] at hh
 have hv':eval y (inc E D^e)≠0:=by
  rw[map_pow,dOZ]
  exact pow_ne_zero _ hv
 refine dOS (n:=t*N-1) hv' ?_ h₃
 rw[Nat.sub_add_cancel (by exact Nat.mul_pos ht hn:1≤t*N)]
 exact le_sup_right
theorem dO3(hp:Q.IsPrime)(hf:F∉base Q)
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g):g∉Q:=by
 intro hg
 rw[Ideal.Quotient.eq_zero_iff_mem.mpr hg,mul_zero] at he
 have hz:inc E F^N∈Q:=by
  rw[←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mp he
 exact hf (hp.mem_of_pow_mem _ hz)
theorem dO4(he:eqn (sep R) (num d R)∈Q)
  (hs:af0 B l s v)(hs':109≤ s)(hv:109≤v)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F)
  (ht:0<t)(hf:∀z∈T,F∈afE (j z) t):
  ∃g,(aeX B hs.pos R).lifts g (n+1) ∧
   (∀z∈T,g∈Q⊔afE (dO1 (sep R) (num d R) (j z)) (t*(500*l))) ∧
   ∀P:Ideal (Ext E),Q≤P→ P.IsPrime→F∉base P→ g∉P:=by
 have he':up Q (sep R)*pole Q=up Q (num d R):=by
  unfold up pole
  rw[←map_mul]
  exact Ideal.Quotient.eq.mpr he
 obtain⟨g,hg,hu⟩:=dPa B hs hs' hv (Ideal.Quotient.mk Q) he' hh
 refine⟨g,hg,fun z hz=>dO2 hu (hD z hz) ht (by have:=hs.pos;omega)
  (hf z hz) _,?_⟩
 intro P hP hp hF
 apply dO3 (N:=500*l) (D:=sep R) (e:=500*l*e) hp hF
 have h:=congrArg (Ideal.Quotient.factor hP) hu
 rw[map_mul,map_pow (Ideal.Quotient.factor hP)] at h
 exact h
theorem dOU(hl:0<l){x y:ℚ}(hx:0≤x)(hy:y≤166500*x):
  (84374/(500*l:ℚ))*(75359/(500*l:ℚ))*y≤4234654618/(l:ℚ)^2*x:=by
 field_simp
 linarith only[hx,hy]
theorem dOT(hl:0<l){x y:ℚ}(hx:0≤x)(hy:251*x≤y):
  42000/(l:ℚ)*x≤84374/(500*l:ℚ)*y:=by
 field_simp
 linarith only[hx,hy]
theorem dO7(hl:0<l)(ht:n+1≤75359*t):
  (84374/(500*l:ℚ))*(↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*
   ((84374/(500*l:ℚ))*(75359/(500*l:ℚ))):=by
 have hh:(↑(n+1):ℚ)≤75359*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
theorem dO6(hl:0<l)(ht:n+1≤84374*t):
  (↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*(84374/(500*l:ℚ)):=by
 have hh:(↑(n+1):ℚ)≤84374*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
/-- A failed surface cut gives one expensive graph curve. -/
theorem dOW(hs:af0 B l s v)(hs':109≤ s)(hv:109≤v)
  (h:Room B l Q (sep R) (num d R) (last R))(hq:Q.IsPrime)
  (he:eqn (sep R) (num d R)∈Q)
  (hd:dim (base Q)=2)(hq':dim Q=2)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F)(hne:F∉base Q)
  (ht:0<t)(ht':n+1≤75359*t)(hf:∀z∈T,F∈afE (j z) t)
  (hex:¬ Cap (load (base Q) T j (fun _=>1)) 2
   ((4234654618/(l:ℚ)^2)*coeff (B.aeX E) (base Q) 2)):
  ∃P:Ideal (Ext E),Q≤P∧P.IsPrime∧dim P=1 ∧
   ¬ Cap (load P T (dO1 (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((84374/(500*l:ℚ))*coeff (aeX B hs.pos R) P 1):=by
 have hl:=hs.pos
 by_contra! H
 have hu:aeR (aeX B hl R) Q T (dO1 (sep R) (num d R) ∘ j)
   (fun _=>1) 1 (84374/(500*l:ℚ)):=H
 obtain⟨g,hg,hg',hg₀⟩:=dO4 he hs hs' hv hD hh ht hf
 have hc:=hu.uniform (P:=Q) (d:=2) (by positivity) (by decide) le_rfl hq hq'
  (hg₀ Q le_rfl hq hne) (apf hg) hg' (by positivity) (dO7 hl ht')
 rw[nbz he hD] at hc
 exact hex (af5 hc (fun _=>le_rfl) (dOU hl (amq hd.le) (h.upper hd hq')))
/-- Every affordable graph section specializing to a shifted determinant
vanishes on an expensive curve. The curve need not yet be tangent. -/
theorem force(hs:af0 B l s v)(hs':109≤ s)(hv:109≤v)
  (he:eqn (sep R) (num d R)∈Q)(hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime)(hd:dim Q=1)
  (hex:¬ Cap (load Q T (dO1 (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((84374/(500*l:ℚ))*coeff (aeX B hs.pos R) Q 1))
  (hh:Section d R (s/2) ((v+1)/2) e n F)(ht:0<t)
  (ht':n+1≤84374*t)(hf:∀z∈T,F∈afE (j z) t):
  F∈base Q:=by
 by_contra hne
 have hl:=hs.pos
 obtain⟨g,hg,hg',hg₀⟩:=dO4 he hs hs' hv hD hh ht hf
 have hc:=ao1 (v:=fun _=>t*(500*l)*1) (nby _ _ hj) hp hd
  (hg₀ Q le_rfl hp hne) (apf hg) (fun z hz=>by simpa using hg' z hz)
 rw[api (w:=fun _=>1)] at hc
 apply hex
 refine aoX hc (by positivity) ?_
 rw[←mul_assoc]
 exact mul_le_mul_of_nonneg_right (dO6 hl ht') (amq hd.le)
theorem dO9(hs:af0 B l s v)
  (he:eqn (sep R) (num d R)∈Q)(hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime)(hd:dim Q=1)
  (hex:¬ Cap (load Q T (dO1 (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((84374/(500*l:ℚ))*coeff (aeX B hs.pos R) Q 1)):
  Trace B (base Q) (agn (base Q) T j) j l s v 42000:=by
 have hl:=hs.pos
 have hsep:sep R∉base Q:=by
  intro hz
  have hm:agn Q T (dO1 (sep R) (num d R) ∘ j)= ∅ := by
   apply eq_empty_iff_forall_notMem.mpr
   intro z h
   obtain⟨hT,hj'⟩:=agr.mp h
   apply hD z hT
   have hv:=hj' (inc E (sep R)) hz
   rw[aeval_eq_eval,dOZ] at hv
   exact hv
  apply hex
  rw[←agp Q,hm]
  exact agq hd (by rw[card_empty,Nat.cast_zero];positivity)
 have hh:=(nbw hp he hsep).trans hd
 have hb:(base Q).IsPrime:=Ideal.comap_isPrime _ _
 refine⟨hb,hh,hs,hj.mono ago,fun z hz=>(agr.mp hz).2,?_⟩
 rw[agp]
 intro hx
 apply hex
 rw[nbz he hD]
 exact af5 hx (fun _=>le_rfl)
  (dOT hl (amq hh.le) (lower hl B R hh hd))
/-- Both chart comparisons and the derivative filtration are now
instantiated on the law supplied by the preliminary surface test. -/
theorem nbv(hs:af0 B l s v)(hs':109≤ s)(hv:109≤v)
  (hr:r.Valid b.d)(hmax:r.agK≤75359)(hn:2*r.x≤n):
  blI B j l s v d b ι u n r:=by
 intro R a w G T hR ha hw hp hd hsep _hsite hD hreg hj hcheck hex
 have hdata:=boE hR ha hw hs' hv
 obtain⟨Q,hq,hbase,he⟩:=nbx hp hsep (num d R)
 rw[←hbase] at hsep hd hcheck hex
 have hd':=(nbw hq he hsep).symm.trans hd
 have hh:=agE hs hs' hv hdata hsep he
 have ht:0<r.x-18836:=by
  obtain⟨_,hx,_⟩:=hr.aay
  omega
 have ad3:r.wt b.d+1≤75359*(r.x-18836):=
  ((show r.wt b.d<r.agK*(r.x-18836) from hr.af7.1)).trans_le (Nat.mul_le_mul_right _ hmax)
 generalize hδ:(18836:ℕ)=δ at ht ad3 ⊢
 have hvan:=hj.check hreg rfl b (y:=r.x) hδ (by omega) hn
 obtain⟨P,hle,hprime,h₁,hheavy⟩:=
  dOW hs hs' hv hh hq he hd hd' hD (hdata.check d b ι u hr hn)
   hcheck ht ad3 hvan hex
 have h₀:eqn (sep R) (num d R)∈P:=hle he
 refine⟨base P,?_,dO9 hs h₀ hj.inj hD hprime h₁ hheavy,?_⟩
 · rw[←hbase]
   exact Ideal.comap_mono hle
 intro i hi
 apply force hs hs' hv h₀ hj.inj hD hprime h₁ hheavy (hdata.dO8 d b ι u hr hn i) ht (by omega)
 intro z hz
 exact(Tangent.agM (hreg z hz).acz _).agJ (hvan z hz) _ i hi
end aaa.nbu
end
end
section
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
local notation "Coord" => Fin 4
/-- The graph estimate needed only in the range of indices 52 through 64. -/
structure nbd:Prop where
 reduced {E k:Type} [Field E] [Field k] [Infinite E] [CharP E 2130706433]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {d:Derivation ℤ E E}{n l s v₀ b₀ w₀ w₁:ℕ}
  {f:Family}{b:f.Basis}{ι:K →+* E}{κ₀:K →+* k}
  {r:aeQ}{U:MvPolynomial Coord E}{T:Finset K}
  {j₀:K→ Coord→E}{B₀:Box Coord}
  (hjet:afR f ι (algebraMap (Polynomial k) E Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤35000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:109≤ s)(hv:109≤v₀)(hs':s≤500)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤251)(hw':w₀≤64)(hq:Prime U)
  (hU:ayJ k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7619∧abo Fin.val 3284 V ∧
   aeU k V∧ ∀z∈T,eval (j₀ z) V=0):
  aeR (B₀.aeX E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (4458525883/(l:ℚ)^2)
end aaa
end
end
section
noncomputable section
namespace aaa
open abk.Geometry
theorem nbd.proved:nbd:=by
 constructor
 intro E k _ _ _ _ _ _ d n l s v₀ b₀ w₀ w₁ f b ι κ₀ r U T j₀ B₀
  hj he hι hd hc hr hn hn' hmax hl h3 ha hs hv hs' hu hb hw hws hi hb' hw' hq hU hu' haux
 have hG:=hj.nbI he hι hd hc hr hn hn' hmax hl h3 ha hs hv hs'
  hu hb hw hws hi hb' hw' hq (nbu.nbv he hs hv hr hmax (by omega)) hU hu' haux
 intro P hP hp hdim
 exact af5 (hG P hP hp hdim) (fun _=>le_rfl) (mul_le_mul_of_nonneg_right
  (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (amq hdim.le))
end aaa
end
end
section
set_option backward.isDefEq.respectTransparency false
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
variable{s:ℚ}{l:ℕ}
def nbt(u:ℕ):=max 109 (2*u-5)
def nbr(b u:ℕ):=max (33*nbt u/20) (2*(b-1))
def nbm(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=nbt u
 ((6*b-11*u)*20*v+18*u*s)*v^2
def nbo(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=nbt u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)
structure nbj(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:af0 B l (nbr b u) (nbt u)
 scale:l≤35000
 auB:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*nbt u
 low:3≤u
 high:b≤251
namespace nbj
variable(h:nbj B b u l s)
include h
theorem volume_eq:aD7 B l b u=nbm b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold aD7 aae.volume nbm
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
theorem aDD(a w:ℕ):charge B l b u a w=nbo b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed nbo
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
end nbj
theorem nbq{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hv:33*(nbt u:ℚ)≤ s)(hs:40*((b-1:ℕ):ℚ)≤ s)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,nbj B b u l s:=by
 have h₁:33*(l*nbt u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*nbt u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:40*(l*(b-1))≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 40*((l:ℚ)*((b-1:ℕ):ℚ))≤(j:ℚ) by linarith only[hh,he])
 have hv':0<nbt u:=by unfold nbt;omega
 have hp:0<l*nbt u:=by positivity
 have hm:120*l*nbt u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*nbt u)=120*l*nbt u:=by ring
 have hd:6*(20*l*nbt u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*nbr b u≤6*j:=by
  unfold nbr
  rw[mul_max_of_nonneg _ _ (show 0≤120*l by omega)]
  refine max_le ?_ ?_
  · have h₃:20*(33*nbt u/20)≤33*nbt u:=by omega
    have h₄:=Nat.mul_le_mul_left l h₃
    rw[show 120*l*(33*nbt u/20)=6*(l*(20*(33*nbt u/20))) by ring]
    rw[show l*(33*nbt u)=33*(l*nbt u) by ring] at h₄
    omega
  rw[show 120*l*(2*(b-1))=240*(l*(b-1)) by ring]
  omega
 have h₀:=standard (show 0<20*l*nbt u by positivity) hd
 refine⟨aox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold nbr;omega,hv',hq,hn.ge⟩,
  by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]
variable{v:ℕ}{p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)
include hs hb he
theorem nbn(u:ℕ):
  nbm b u s=p₀*nbm l u s₁+q₀*nbm v u s₂:=by
 unfold nbm
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(nbt u:ℚ)^3*hs.symm
theorem nbp(u a w:ℕ):
  nbo b u s a w=p₀*nbo l u s₁ a w+q₀*nbo v u s₂ a w:=by
 unfold nbo
 rw[hb,he]
 linear_combination 20*(nbt u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm
theorem nbs(u:ℕ):
  nbo b u s b u=p₀*nbo l u s₁ l u+q₀*nbo v u s₂ v u:=by
 unfold nbo
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(nbt u:ℚ)^2*hs.symm
theorem nbl(u a w r t z:ℕ)(ε:ℚ):
  nbo b u s (a+3) (w+3)+ε+z*nbo b u s r t =
   p₀*(nbo l u s₁ (a+3) (w+3)+ε+z*nbo l u s₁ r t)+
   q₀*(nbo v u s₂ (a+3) (w+3)+ε+z*nbo v u s₂ r t):=by
 rw[nbp hs hb he,nbp hs hb he]
 linear_combination ε*hs.symm
end
section
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
structure nbi(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(nbt u:ℚ)≤ s
 second:40*(b:ℚ)≤ s+40
 pos:0<nbm b u s
 cap:nbo b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*nbt u
 aEZ:117765*nbo b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (nbm b u s) (nbo b u s b u) (nbo b u s r t)
  (nbo b u s (a+3) (w+3)+ε+z*nbo b u s r t) (density f n)
  (aDe a r z L₀) m (aDE a w b u r t z a) κ σ
 size:a≤144500
namespace nbi
theorem aax(h₁:nbi a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:nbi a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  nbi a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=nbn hs hb he u
 have hk:=nbs hs hb he u
 have hm:=nbp hs hb he u (a+3) (w+3)
 have h₀:=aEr h₁.pos h₂.pos hp hq hs hh
 refine⟨aEq h₁.first h₂.first hp hq (aEp hs _) he,
  aEq h₁.second h₂.second hp hq ?_ ?_,h₀,
  aEq h₁.cap h₂.cap hp hq hk (aEp hs _),
  aEq h₁.horizontal h₂.horizontal hp hq (aEp hs _) ?_,h₁.vertical,
  aEq h₁.aEZ h₂.aEZ hp hq ?_ (aEp hs _),
  Valid.aax h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (nbp hs hb he ..) (nbl hs hb he ..) (aE0 hp hq hs hb ..),h₁.size⟩
 · rw[hb];ring
 · rw[he];linarith only[hs]
 · rw[he];ring
 rw[hm];ring
variable(h:nbi a w b u r t z n m L₀ s f κ ε τ σ)
include h
theorem aEJ{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,nbj B b u l s:=by
 apply nbq hu hb h.first _ hl hl' he
 rcases b with _|b
 · simp only[Nat.zero_sub,Nat.cast_zero,mul_zero]
   exact le_trans (by positivity) h.first
 have hh:=h.second
 rw[Nat.add_sub_cancel]
 push_cast at hh
 linarith only[hh]
theorem fit(hg:nbj B b u l s)(ht:0≤τ)(hε:0<ε):
  aCM B b u l a w n f κ ε:=by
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
end nbi
end
section
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
def nbk(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧nbj B b u l s∧nbi a w b u r t z n m L₀ s f κ ε τ σ
theorem nbk.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:nbi a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:nbi a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤251)(hl:l≤b)(hv:b≤v):
  nbk a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=nbi.aax h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.aEJ hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩
end
section
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
theorem nbi.aEz{L₀:ℕ}(h:nbi a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:aCO T y a w a P σ)(hp:aB4 D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:nbj B b u l s)
  (ht:aCP B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<aD7 B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.aCQ hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,aCu] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.aDD] at h₁
 exact h₂.not_ge h₁
theorem nbk.aEz(h:nbk a w b u r t z n f σ)
  (hh:aCO T y a w a P σ)(hp:aB4 D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},nbj B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈afE (y x) (e x))→0 < ∑x∈S,e x →
    B.aeS H S y e (f/(l:ℚ)^2) (117765/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.aAQ (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).afN.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:aCP B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).adO) hsum,fun x _=>he x,hv,
   (hg.aDD _ _).le.trans ha'.cap⟩
 exact ha'.aEz hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD
end
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset adI
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:aEl}{D:aj0}{x:ℚ}
def nb4(b u s:ℕ):=
 let v:=nbt u
 (120*b*v+18*u*s-220*u*v)*v^2
def nb6(b u s a w:ℕ):=
 let v:=nbt u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)
theorem nb5(hs:33*nbt u≤ s)(b:ℕ):(nb4 b u s:ℚ)=nbm b u s:=by
 have he:220*u*nbt u≤120*b*nbt u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*nbt u),Nat.zero_le (b*nbt u)]
 unfold nb4 nbm
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
theorem nb7(hs:33*nbt u≤ s)(b a w:ℕ):
  (nb6 b u s a w:ℚ)=nbo b u s a w:=by
 have he:220*u*w*nbt u≤20*nbt u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*nbt u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*nbt u)]
 unfold nb6 nbo
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def nca(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=nb6 b u s b u
 let c:=nb6 b u s r t
 let y:=nb6 b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*nbt u≤ s∧40*b≤ s+40∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*nbt u ∧
  117765*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  kbc (aRY 144500 63000 b u r t z) (nb4 b u s) k c (y+ε+z*c) (720*n) f κ (aDe 144500 r z L₀) m j
instance:Decidable (nca b u r t z n m L₀ s f κ ε p q j):=by
 unfold nca;dsimp only;infer_instance
theorem nca.sound(hg:nca b u r t z n m L₀ s f κ ε p q j):
  nbi 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) hLV:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  aRS hq hh,aSs hq ht,?_,?_,le_rfl⟩
 · rw[←nb5 hs]
   exact_mod_cast hg'.1
 · rw[←nb7 hs]
   exact_mod_cast hk
 · rw[←nb7 hs]
   exact hNV hg'.2.2.2.1 hq he
 rw[←nb5 hs,←nb7 hs,←nb7 hs,←nb7 hs,aRF,
  ←aRZ hb hu ha hw]
 have hh':Valid (nb4 b u s) (nb6 b u s b u) (nb6 b u s r t)
   (↑(nb6 b u s 144503 63003+ε+z*nb6 b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (aDe 144500 r z L₀) m (aRY 144500 63000 b u r t z) κ hLV:=kbc.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def ncd(D:aj0)(u r t z n f:ℕ):=
 let κ:=max (nb6 D.lo u D.left D.lo u) (nb6 D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=nbt u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤251∧0<D.eps ∧
  nca D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  nca D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (ncd D u r t z n f):=by
 unfold ncd;dsimp only;infer_instance
theorem ncd.sound(h:ncd D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(nb4:b≤D.hi):
  nbk 144500 63000 b u r t z n f hLV:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact nbk.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl nb4
def nb9(b u:ℕ):=
 ∃n:ℕ,0<n∧n≤a6m b u ∧
  (aDE 7619 3284 b u 0 0 0 7619:ℚ)<hL8 ∧
  nbk 144500 63000 b u 0 0 0 n 4458525883 hLV
def ncb(u:ℕ)(D:aj0):=
 hNW D.lo u 0 0 0∧ncd D u 0 0 0 (a6m D.lo u) 4458525883
instance:Decidable (ncb u D):=by unfold ncb;infer_instance
theorem ncb.sound(h:ncb u D)(hu:3≤u)(hl:D.lo≤b)(hh:b≤D.hi):
  nb9 b u:=by
 refine⟨_,?_,?_,h.1.sound hl,h.2.sound hu hl hh⟩
 · unfold a6m
   have:0< max u (3*D.lo-644):=by omega
   positivity
 unfold a6m
 apply Nat.mul_le_mul_right
 omega
def nb8(u v:ℕ):ℕ→ List aj0→Bool
 | l,[]=>decide (v<l)
 | l,D::L=>decide (D.lo≤l∧ncb u D) && nb8 u v (D.hi+1) L
theorem nb8.sound{L:List aj0}(hc:nb8 u v l L=true)
  (hu:3≤u)(hl:l≤b)(hb:b≤v):nb9 b u:=by
 induction L generalizing l with
 | nil=>
  rw[nb8,decide_eq_true_eq] at hc
  omega
 | cons D L ih=>
  rw[nb8,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases le_or_gt b D.hi with he|he
  · exact hc.1.2.sound hu (hc.1.1.trans hl) he
  exact ih hc.2 he
def nbV:ℕ→ List (List aj0)→Bool
 | i,[]=>decide (64< i)
 | i,L::M=>nb8 i 251 198 L && nbV (i+1) M
theorem nbV.sound{M:List (List aj0)}(hc:nbV i M=true)
  (hi:i≤u)(hu:42≤u)(hu':u≤64)(hl:198≤b)(hb:b≤251):nb9 b u:=by
 induction M generalizing i with
 | nil=>
  rw[nbV,decide_eq_true_eq] at hc
  omega
 | cons L M ih=>
  rw[nbV,Bool.and_eq_true] at hc
  rcases eq_or_lt_of_le hi with rfl|he
  · exact nb8.sound hc.1 (by omega) hl hb
  exact ih hc.2 he
def ncc:List (List aj0):=[
 [⟨198,251,7880,10000,194493779385,1,1⟩],
 [⟨198,251,7880,10000,198513822325,1,1⟩],
 [⟨198,251,7880,10000,202551208913,1,1⟩],
 [⟨198,251,7880,10000,206605926363,1,1⟩],
 [⟨198,251,7880,10000,210677958597,1,1⟩],
 [⟨198,251,7880,10000,214767286564,1,1⟩],
 [⟨198,251,7880,10000,218873888536,1,1⟩],
 [⟨198,251,7880,10000,222957152296,1,1⟩],
 [⟨198,251,7880,10000,226513162925,1,1⟩],
 [⟨198,251,7880,10000,230075422790,1,1⟩],
 [⟨198,251,7880,10000,233643941986,1,1⟩],
 [⟨198,251,7880,10000,237218729504,1,1⟩],
 [⟨198,251,7880,10000,240799793314,1,1⟩],
 [⟨198,251,7880,10000,244387140432,1,1⟩],
 [⟨198,251,7880,10000,247980776995,1,1⟩],
 [⟨198,251,7880,10000,251580708315,1,1⟩],
 [⟨198,251,7880,10000,256721973518,1,1⟩],
 [⟨198,251,7880,10000,261911906124,1,1⟩],
 [⟨198,251,7880,10000,267150902423,1,1⟩],
 [⟨198,251,7880,10000,272439341343,1,1⟩],
 [⟨198,251,7880,10000,277777584890,1,1⟩],
 [⟨198,251,7880,10000,283165978571,1,1⟩],
 [⟨198,251,7880,10000,288604851815,1,1⟩]
]
theorem nbU:nbV 42 ncc=true:=by decide+kernel
end aaa.aaq
end
end
section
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
open aaq adI
namespace Full
variable(h:Full f y H b u T)
include h
theorem hL3(mini:aCO f.aaR y 7619 3284 7619 (aEs k f.aaR y 7619) hL8)(new:aCO f.aaR y 144500 63000 144500 (fun _ _=>True) hLV)(g:Concrete k f y)(hp:aB4 D f.aaR y 144500 63000 0 0 0)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:ayJ k m H)
  (hm:m≤1100000000)(hu:42≤u)(hu':u≤64)(hb':198≤b)(hb'':b≤251):
  T.card≤a6m b u:=by
 obtain⟨n,h₀,hnn,hs₀,he⟩:=nbV.sound nbU hu hu hu' hb' hb''
 refine le_trans (le_of_lt ?_) hnn
 have hx:=mini.aEn (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine nbk.aEz he new hp h.toTypeCap h.active h.derivative ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.afN x (hS hx)) ?_
 intro B l s hb e ho hw
 have hj:=g.afc (hS.trans h.inside)
 obtain⟨F,hF,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 have hm₀:aB3 B H b u (nbr b u) (nbt u) l:=
  ⟨h.toTypeCap.model hb.toRoom,h.active,hb'',hb.speed,hb.scale.trans (by decide),hb.auB,
   by unfold nbr;omega,by unfold nbt;omega⟩
 refine hm₀.aCF g.afn (by decide) hj ho hw (by positivity) ?_
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hn':=g.properties.length
 have hx':=g.afn.aay.2.2.1
 exact nbd.proved.reduced hj hb.speed hι g.properties.deriv g.properties.char g.afn
  (by omega) g.properties.upper g.afn.af6 hb.scale hb.auB
  (hb.speed.vertical.trans hb.toRoom.flat.le)
  (by unfold nbr nbt;omega) (by unfold nbt;omega) (by unfold nbr nbt;omega)
  hm₀.law hm₀.deg hm₀.aCo (by unfold nbr nbt;omega) h.active hb'' hu' h.prime hR hm
  ⟨F,hF,hdeg,hfw,hsf,hv⟩
end Full
end aaa.aeP
end
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.be3.hN4
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
/-- Retain the exponents with n + b + c + d ≤ 247. Decreasing the first
exponent preserves this inequality, as required by translation. -/
def hM3(n:ℕ):=247-n
theorem hM4:Antitone hM3:=by
 intro i j hij
 unfold hM3
 omega
def offset (n : ℕ) := if n ≤ 163 then 0 else n-hM3 n
def bfR(n g:ℕ):Prop:=n≤163∨g≤hM3 n
instance:Decidable (bfR n m):=by unfold bfR;infer_instance
def tiles:=(entries 197 84 23).filter
 (fun x=>x 2+x 3≤37∧bfR x.degree (x 1+x 2+x 3))
theorem afH:x∈tiles↔x.degree≤197∧ord x≤84 ∧
  x 3≤23∧x 2+x 3≤37∧bfR x.degree (x 1+x 2+x 3):=by
 rw[tiles,mem_filter,entry]
 tauto
def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 asd.bg6.fee 84 23 37 (m-i) (x 0-i) (x 1) (x 2) (x 3)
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
theorem bf6(α:k)(h m:ℕ)(ha:a+b+c+d≤197)(hw:b+2*c+3*d≤84)
  (hd:d≤23)(hc:c+d≤37)(htop:bfR (a+b+c+d) (b+c+d)):project α m ((aHr α).raw h a b c d)∈targets α m:=by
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
 have hs:∀h a b c d,b+2*c+3*d≤84→d≤23→c+d≤37 →
   h<asd.bg6.fee 84 23 37 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hc hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (aGX ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine bfT (x:=vec (i+a) b c d) (afH.mpr ?_) ?_ α
    · have he':bfR (i+a+b+c+d) (b+c+d):=by
       have:q≤163∨i=q-hM3 q:=by unfold i offset;split<;>omega
       unfold bfR
       rw[heq]
       omega
      have hq:q≤197:=ha
      rw[adW,ad8]
      exact⟨show i+a+b+c+d≤197 by omega,hw,hd,hc,he'⟩
    rw[charge,adW]
    change h<asd.bg6.fee 84 23 37 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=asd.bg6.reduce (h:=h) (a:=a-i) (adO α) hz hs hw hd hc
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (aGX ..)] at hh
theorem bf7(α:k)(h m:ℕ)(ha:a+b+c+d≤197)(hw:b+2*c+3*d≤84)
  (hd:d≤23)(hc:c+d≤37)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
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
theorem bf8(α β:k)(m:ℕ)(ha:a+b+c+d≤197)(hw:b+2*c+3*d≤84)
  (hd:d≤23)(hc:c+d≤37)(htop:bfR (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=bf7 α 0 m (a:=i) (by omega:i+b+c+d≤197) hw hd hc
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
def collect(k:Type)[Field k](d n:ℕ):=
 aG5 k tiles (fun x=>n-d*x.degree)
def bfS(d n:ℕ):= ∑x∈tiles,(n-d*x.degree)
instance bfG:Module.Finite k (collect k d n):=aHg
theorem bfH:collect k d n≤awu k 197 84 23 d n:=by
 intro F hF
 apply aG7.mpr
 intro x hx
 obtain⟨ha,hb⟩:=aG7.mp hF x hx
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem bcQ(α β:k)(m d n:ℕ):
  (collect k d n).map (aFD α β m)≤targets α m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>bfW α β m (aG7.mp hF x hx).1 _
end aaa.adI.be3.hN4
end
section JointRamp
noncomputable section
namespace aaa.adI.be3.hN4
open Finset abk.Geometry.anM abk.Geometry abk.asb
open scoped Classical
def hGv(m b c d:ℕ):=
 let s:=84-(b+2*c+3*d)
 let f:=37-(c+d)
 let r:=min (23-d) f
 let u:=min (asd.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 hMe m (164-(b+c+d)) r f u
theorem aj4(m b c d:ℕ):
  hGv m b c d= ∑i∈range (164-(b+c+d)),asd.bg6.fee 84 23 37 m i b c d:=by
 dsimp only[hGv]
 rw[hMh _ _ _ _ _ (min_le_right ..)]
 refine sum_congr rfl fun i _=> ?_
 dsimp only[asd.bg6.fee,asd.bg6.auT,asd.bhn,asd.aaK]
 simp only[min_assoc,min_comm,min_left_comm]
end aaa.adI.be3.hN4
end
end JointRamp
section JointRows
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.be3.hN4
open Finset abk.Geometry.anM abk.Geometry abk.asb
open scoped Classical
/-- Above degree 163 the edge n + b + c + d = 247 cuts each row once. -/
def hM2(g:ℕ):=min (197-163) (84-g)
def clipped(row:ℕ→ℕ→ℕ→ℕ)(b c d:ℕ):=
 if c+d≤37 then row b c d else 0
theorem hMj(F:Shape→ℕ)(row:ℕ→ℕ→ℕ→ℕ)
  (hs:∀b c d,b+2*c+3*d≤84 →
   row b c d= ∑i∈range (164-(b+c+d)+hM2 (b+c+d)),F (vec i b c d)):
  rows 84 23 (clipped row)= ∑x∈tiles,F x:=by
 rw[tiles,sum_filter]
 refine aG2 fun b c d hw _=> ?_
 have h0:∀a,(vec a b c d).degree=a+b+c+d:=by intro a;rw[adW];rfl
 have h1:∀a,(vec a b c d) 1+(vec a b c d) 2+(vec a b c d) 3=b+c+d:=fun _=>rfl
 have h2:∀a,(vec a b c d) 2+(vec a b c d) 3=c+d:=fun _=>rfl
 simp only[h0,h1,h2,clipped]
 by_cases hc:c+d≤37
 · simp only[hc,true_and,ite_true,hs b c d hw]
   let t:=164-(b+c+d)+hM2 (b+c+d)
   have ht:t≤197+1-(b+c+d):=by unfold t hM2;omega
   have eq (i:ℕ) (hi:i<197+1-(b+c+d)):
     bfR (i+b+c+d) (b+c+d)↔i<t:=by
    unfold t hM2 bfR hM3
    omega
   refine Eq.trans ?_ (sum_subset (range_mono ht) ?_)
   · refine sum_congr rfl fun i hi=> ?_
     rw[ite_eq_left ((eq i ((mem_range.mp hi).trans_le ht)).mpr (mem_range.mp hi))]
   intro i hi hn
   rw[ite_eq_right (mt (eq i (mem_range.mp hi)).mp (mt mem_range.mpr hn))]
 simp only[hc,false_and,ite_false,sum_const_zero]
def hMq(p q b c d:ℕ):=
 aOe (q-(b+c+d)*p) p (164-(b+c+d)+hM2 (b+c+d))
theorem hMi{p:ℕ}(hp:0<p)(q:ℕ):
  rows 84 23 (clipped (hMq p q))=bfS p q:=by
 refine hMj _ _ ?_
 intro b c d hw
 rw[hMq,aQb hp]
 refine sum_congr rfl fun i _=> ?_
 rw[adW,←Nat.sub_add_eq]
 change q-((b+c+d)*p+i*p)=q-p*(i+b+c+d)
 rw[show(b+c+d)*p+i*p=p*(i+b+c+d) by ring]
/-- Sum a final interval by subtracting its complementary prefix. -/
theorem hMn(F:ℕ→ℕ){t n:ℕ}(h:t≤n):
  (∑i∈range n,F i)-(∑i∈range (n-t),F i) =
  ∑i∈range t,F (n-1-i):=by
 conv_lhs=>lhs;rw[show n=n-t+t by omega,sum_range_add]
 rw[Nat.add_sub_cancel_left]
 conv_lhs=>rw[←sum_range_reflect]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[show n-t+(t-1-i)=n-1-i by omega]
def hMl(m b c d:ℕ):=
 let g:=b+c+d
 let s:=84-(b+2*c+3*d)
 let f:=37-(c+d)
 let r:=min (23-d) f
 let u:=min (asd.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 hMp (m+2*g) 247 (84-g) r f u -
  hMp (m+2*g) 247 (84-g-hM2 g) r f u
theorem hMm(m b c d:ℕ)(hw:b+2*c+3*d≤84):
  hMl m b c d =
   ∑j∈range (hM2 (b+c+d)),charge m (vec (164-(b+c+d)+j) b c d):=by
 let g:=b+c+d
 let s:=84-(b+2*c+3*d)
 let f:=37-(c+d)
 let r:=min (23-d) f
 let u:=min (asd.limit b c s r) (min (s+f+r) ((2*s+b+f+r)/2))
 change hMp (m+2*g) 247 (84-g) r f u-hMp (m+2*g) 247 (84-g-hM2 g) r f u=_
 have hr:r≤f:=min_le_right ..
 have hlen:hM2 g≤84-g:=min_le_right ..
 rw[reverse_eq _ _ _ _ _ _ hr,reverse_eq _ _ _ _ _ _ hr,hMn _ hlen]
 refine sum_congr rfl fun j hj=> ?_
 have hj':j<hM2 g:=mem_range.mp hj
 have hg:g≤84:=by unfold g;omega
 let i:=84-g-1-j
 let a:=164-g+j
 have he:a+b+c+d=164+j:=by unfold a g;omega
 have ho:offset (a+b+c+d)=2*(164+j)-247:=by
  rw[offset,he,ite_eq_right (by omega),hM3]
  omega
 have hi:a-(2*(164+j)-247)=i:=by unfold a i;omega
 have hg':asd.bhn i b c s (23-d) f =
   min (min (3*i) (2*i+r)) (min (i+f+r) u):=by
  dsimp only[asd.bhn,asd.aaK,r,u]
  simp only[min_assoc,min_comm,min_left_comm]
 rw[charge,adW]
 change m+2*g+i-(247+min (min (3*i) (2*i+r)) (min (i+f+r) u)) =
  asd.bg6.fee 84 23 37 (m-offset (a+b+c+d)) (a-offset (a+b+c+d)) b c d
 rw[ho,hi,asd.bg6.fee,asd.bg6.auT,←hg']
 have hrel:2*g+i+(2*(164+j)-247)+i=247:=by unfold i;omega
 generalize asd.bhn i b c s (23-d) f=v
 omega
def hMr(m b c d:ℕ):=hGv m b c d+hMl m b c d
theorem hMo(m:ℕ):rows 84 23 (clipped (hMr m))=aav m:=by
 refine hMj _ _ ?_
 intro b c d hw
 rw[hMr,aj4,hMm m b c d hw,sum_range_add]
 refine congrArg₂ Nat.add ?_ rfl
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[charge,adW]
 change _=asd.bg6.fee 84 23 37 (m-offset (i+b+c+d)) (i-offset (i+b+c+d)) b c d
 rw[offset,ite_eq_left (by omega),Nat.sub_zero,Nat.sub_zero]
def fRc(g:ℕ→ℕ→ℕ→ℕ)(d:ℕ):=
 if d≤23 then
  loop (fun c=>loop (fun b=>g b c d) (84-3*d-2*c+1)) ((84-3*d)/2+1) else 0
def capacity:=clipped (hMq 131961 (147*178276-131961))
def hMk(m:ℕ):=clipped (hMr m)

-- Proof-evaluation ideas from iwantaname21's PR #1027, adapted for 71.20.
namespace RowFast
private def low (x y : ℕ) := Nat.sub x (Nat.sub x y)
private def high (x y : ℕ) := Nat.add y (Nat.sub x y)
private theorem low_eq (x y : ℕ) : low x y = min x y := by
  change x - (x - y) = _
  omega
private theorem high_eq (x y : ℕ) : high x y = max x y := by
  change y + (x - y) = _
  omega
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
local infixl:70 (priority:=high) "/" => Nat.div
private def rampN (m s n : ℕ) :=
  let j := low n (m/s+1)
  (2*j*m-j*(j-1)*s)/2
private def front (m n r f u : ℕ) :=
  let l := low n (low r (u/3)+1)
  let h := low n (high l (low f ((u-r)/2)+1))
  let j := low n (high h (u-(f+r)+1))
  rampN m 4 l + rampN (m-r-3*l) 3 (h-l) +
    rampN (m-(f+r)-2*h) 2 (j-h) + rampN (m-u-j) 1 (n-j)
private def back (m z n r f u : ℕ) :=
  let l := low n (low r (u/3)+1)
  let h := low n (high l (low f ((u-r)/2)+1))
  let j := low n (high h (u-(f+r)+1))
  rampN (m-z) 2 l + rampN (m-z-r-l) 1 (h-l) +
    (j-h)*(m-z-(f+r)) + rampN (m+n-1-z-u) 1 (n-j)
private def limitN (b c s e : ℕ) :=
  low (low (low (3*s) (2*s+e)) (low (s+b+c) (s+b+e)))
    (low ((6*s+3*b)/4) ((4*s+2*b+e)/3))
private def checkFast (m b c d : ℕ) :=
  if c+d ≤ 37 then
    let g := b+c+d
    let s := 84-(b+2*c+3*d)
    let f := 37-(c+d)
    let r := low (23-d) f
    let u := low (limitN b c s r) (low (s+f+r) ((2*s+b+f+r)/2))
    front m (164-g) r f u + (back (m+2*g) 247 (84-g) r f u -
      back (m+2*g) 247 (84-g-low 34 (84-g)) r f u)
  else 0
end
private theorem checkFast_sound (m : ℕ) : checkFast m = hMk m := by
  funext b c d
  simp only [checkFast, front, back, rampN, limitN, low_eq, high_eq]
  rfl
end RowFast
end aaa.adI.be3.hN4
end
end JointRows
noncomputable section
namespace aaa.adI.be3.hN4
open Finset
open scoped Classical
theorem hMs:fRc capacity 0=2961539760687∧fRc (hMk 147) 0=10077496∧fRc (hMk 143) 0=9402361∧fRc (hMk 142) 0=9237844 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMt:fRc capacity 1=2779736809776∧fRc (hMk 147) 1=9611807∧fRc (hMk 143) 1=8967915∧fRc (hMk 142) 1=8810937 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMG:fRc capacity 2=2602203707556∧fRc (hMk 147) 2=9147603∧fRc (hMk 143) 2=8535446∧fRc (hMk 142) 2=8386138 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMT:fRc capacity 3=2429050681890∧fRc (hMk 147) 3=8684578∧fRc (hMk 143) 3=8104544∧fRc (hMk 142) 3=7963011 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMU:fRc capacity 4=2260387960641∧fRc (hMk 147) 4=8222546∧fRc (hMk 143) 4=7674919∧fRc (hMk 142) 4=7541240 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMV:fRc capacity 5=2096325771672∧fRc (hMk 147) 5=7761441∧fRc (hMk 143) 5=7246401∧fRc (hMk 142) 5=7120629 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMW:fRc capacity 6=1936974342846∧fRc (hMk 147) 6=7301317∧fRc (hMk 143) 6=6818940∧fRc (hMk 142) 6=6701102 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMX:fRc capacity 7=1782443902026∧fRc (hMk 147) 7=6842348∧fRc (hMk 143) 7=6392606∧fRc (hMk 142) 7=6282703 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
end aaa.adI.be3.hN4
end
noncomputable section
namespace aaa.adI.be3.hN4
open Finset
open scoped Classical
theorem hMY:fRc capacity 8=1632844677075∧fRc (hMk 147) 8=6384828∧fRc (hMk 143) 8=5967589∧fRc (hMk 142) 8=5865596 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMZ:fRc capacity 9=1488286895856∧fRc (hMk 147) 9=5929171∧fRc (hMk 143) 9=5544199∧fRc (hMk 142) 9=5450065 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMv:fRc capacity 10=1348880786232∧fRc (hMk 147) 10=5475911∧fRc (hMk 143) 10=5122866∧fRc (hMk 142) 10=5036514 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMw:fRc capacity 11=1214736576066∧fRc (hMk 147) 11=5025702∧fRc (hMk 143) 11=4704140∧fRc (hMk 142) 11=4625467 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMx:fRc capacity 12=1087698080250∧fRc (hMk 147) 12=4587393∧fRc (hMk 143) 12=4296276∧fRc (hMk 142) 12=4225033 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMy:fRc capacity 13=966163395594∧fRc (hMk 147) 13=4154256∧fRc (hMk 143) 13=3892916∧fRc (hMk 142) 13=3828944 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMz:fRc capacity 14=851997924927∧fRc (hMk 147) 14=3735702∧fRc (hMk 143) 14=3502865∧fRc (hMk 142) 14=3445856 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMA:fRc capacity 15=743578573005∧fRc (hMk 147) 15=3324971∧fRc (hMk 143) 15=3119745∧fRc (hMk 142) 15=3069484 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
end aaa.adI.be3.hN4
end
noncomputable section
namespace aaa.adI.be3.hN4
open Finset
open scoped Classical
theorem hMC:fRc capacity 16=642792462555∧fRc (hMk 147) 16=2932054∧fRc (hMk 143) 16=2752929∧fRc (hMk 142) 16=2709049 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMD:fRc capacity 17=547995174318∧fRc (hMk 147) 17=2550141∧fRc (hMk 143) 17=2396001∧fRc (hMk 142) 17=2358231 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hME:fRc capacity 18=461095682880∧fRc (hMk 147) 18=2189821∧fRc (hMk 143) 18=2058921∧fRc (hMk 142) 18=2026836 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMF:fRc capacity 19=380428459635∧fRc (hMk 147) 19=1844217∧fRc (hMk 143) 19=1735229∧fRc (hMk 142) 19=1708507 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMH:fRc capacity 20=307926475857∧fRc (hMk 147) 20=1524546∧fRc (hMk 143) 20=1435516∧fRc (hMk 142) 20=1413681 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMI:fRc capacity 21=241906392618∧fRc (hMk 147) 21=1223872∧fRc (hMk 143) 21=1153280∧fRc (hMk 142) 21=1135962 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMK:fRc capacity 22=184327519725∧fRc (hMk 147) 22=954078∧fRc (hMk 143) 22=899766∧fRc (hMk 142) 22=886438 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hML:fRc capacity 23=133489021104∧fRc (hMk 147) 23=708156∧fRc (hMk 143) 23=668412∧fRc (hMk 142) 23=658656 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
end aaa.adI.be3.hN4
end
noncomputable section
namespace aaa.adI.be3.hN4
open Finset
open scoped Classical
theorem hMM:fRc capacity 24=0∧fRc (hMk 147) 24=0∧fRc (hMk 143) 24=0∧fRc (hMk 142) 24=0 := by
 simp only [← RowFast.checkFast_sound]
 exact Kq
theorem hMO:fRc capacity 25=0∧fRc (hMk 147) 25=0∧fRc (hMk 143) 25=0∧fRc (hMk 142) 25=0 :=Kq
theorem hMP:fRc capacity 26=0∧fRc (hMk 147) 26=0∧fRc (hMk 143) 26=0∧fRc (hMk 142) 26=0 :=Kq
theorem hMQ:fRc capacity 27=0∧fRc (hMk 147) 27=0∧fRc (hMk 143) 27=0∧fRc (hMk 142) 27=0 :=Kq
theorem hMR:fRc capacity 28=0∧fRc (hMk 147) 28=0∧fRc (hMk 143) 28=0∧fRc (hMk 142) 28=0 :=Kq
end aaa.adI.be3.hN4
end
noncomputable section
namespace aaa.adI.be3.hN4
open Finset
open scoped Classical
theorem table(g:ℕ→ℕ→ℕ→ℕ)(data:ℕ→ℕ)(h:∀i:ℕ,i<29→fRc g i=data i):
  rows 84 23 g=loop data 29:=by
 unfold rows
 rw[show 84/3+1=29 by decide,loop_eq,loop_eq]
 exact sum_congr rfl fun i hi=>h i (mem_range.mp hi)
def hM5(i:ℕ):=([2961539760687,2779736809776,2602203707556,2429050681890,2260387960641,2096325771672,1936974342846,1782443902026,1632844677075,1488286895856,1348880786232,1214736576066,1087698080250,966163395594,851997924927,743578573005,642792462555,547995174318,461095682880,380428459635,307926475857,241906392618,184327519725,133489021104,0,0,0,0,0]:List ℕ)[i]?.getD 0
def hM6(i:ℕ):=([10077496,9611807,9147603,8684578,8222546,7761441,7301317,6842348,6384828,5929171,5475911,5025702,4587393,4154256,3735702,3324971,2932054,2550141,2189821,1844217,1524546,1223872,954078,708156,0,0,0,0,0]:List ℕ)[i]?.getD 0
def hN6(i:ℕ):=([9402361,8967915,8535446,8104544,7674919,7246401,6818940,6392606,5967589,5544199,5122866,4704140,4296276,3892916,3502865,3119745,2752929,2396001,2058921,1735229,1435516,1153280,899766,668412,0,0,0,0,0]:List ℕ)[i]?.getD 0
def hN7(i:ℕ):=([9237844,8810937,8386138,7963011,7541240,7120629,6701102,6282703,5865596,5450065,5036514,4625467,4225033,3828944,3445856,3069484,2709049,2358231,2026836,1708507,1413681,1135962,886438,658656,0,0,0,0,0]:List ℕ)[i]?.getD 0
theorem values(i:ℕ)(hi:i<29):
  fRc capacity i=hM5 i∧fRc (hMk 147) i=hM6 i∧fRc (hMk 143) i=hN6 i∧fRc (hMk 142) i=hN7 i:=by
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
 · exact hMz
 · exact hMA
 · exact hMC
 · exact hMD
 · exact hME
 · exact hMF
 · exact hMH
 · exact hMI
 · exact hMK
 · exact hML
 · exact hMM
 · exact hMO
 · exact hMP
 · exact hMQ
 · exact hMR
theorem ftB:bfS 131961 (147*178276-131961)=31082811034791:=by
 rw[←hMi (show 0<131961 by decide) _]
 refine Eq.trans (table capacity hM5 (fun i hi=>(values i hi).1)) ?_
 decide+kernel
theorem ftC:aav 147=120193955:=by
 rw[←hMo 147]
 refine Eq.trans (table (hMk 147) hM6 (fun i hi=>(values i hi).2.1)) ?_
 decide+kernel
theorem ftD:aav 143=112393782:=by
 rw[←hMo 143]
 refine Eq.trans (table (hMk 143) hN6 (fun i hi=>(values i hi).2.2.1)) ?_
 decide+kernel
theorem hN5:aav 142=110487923:=by
 rw[←hMo 142]
 refine Eq.trans (table (hMk 142) hN7 (fun i hi=>(values i hi).2.2.2)) ?_
 decide+kernel
end aaa.adI.be3.hN4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.be3.hKR
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev Pair(α:k):=Image α 147×Image α 146
def rhs(α:k):ahI k →ₗ[k] Pair α:=
 ((project α 147).comp (LinearMap.mulLeft k (xx 3))).prod (project α 146)
theorem hLl(α:k)(G:ahI k):
  rhs α G=(project α 147 (xx 3*G),project α 146 G):=rfl
def descend(α:k):Image α 147 →ₗ[k] Pair α:=
 ((closed α 147).restrictScalars k).liftQ (rhs α) (by
  intro G hG
  have h:aGg α^147∣G:=Ideal.mem_span_singleton.mp hG
  rw[LinearMap.mem_ker,hLl,Prod.mk_eq_zero,aGV,aGV]
  exact⟨dvd_mul_of_dvd_right h _,(pow_dvd_pow _ (by decide:146≤147)).trans h⟩)
theorem hK6(α:k)(G:ahI k):descend α (project α 147 G)=rhs α G:=rfl
def up(α:k):Image α 142 →ₗ[k] Image α 146:=
 ((closed α 142).restrictScalars k).liftQ
  ((project α 146).comp (LinearMap.mulLeft k (aGg α^4))) (by
   intro G hG
   have h:aGg α^142∣G:=Ideal.mem_span_singleton.mp hG
   rw[LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,aGV]
   rw[show 146=4+142 by decide,pow_add]
   exact mul_dvd_mul dvd_rfl h)
theorem hLv(α:k)(G:ahI k):
  up α (project α 142 G)=project α 146 (aGg α^4*G):=rfl
def hK7:=(adH.Tilt.Mix.tiles 197 84 adH.Tilt.Mix.hK4 247).sigma fun x=>range (min 4 (adH.Tilt.Mix.charge 84 adH.Tilt.Mix.hK4 247 147 x))
theorem hK8:hK7.card+adH.Tilt.Mix.aav 197 84 adH.Tilt.Mix.hK4 247 143=adH.Tilt.Mix.aav 197 84 adH.Tilt.Mix.hK4 247 147:=by
 simp only[hK7,card_sigma,card_range,adH.Tilt.Mix.aav,←sum_add_distrib]
 refine sum_congr rfl fun x _=> ?_
 unfold adH.Tilt.Mix.charge adH.Tilt.Mix.fee asd.aQA.fee
 dsimp only
 split_ifs<;>omega
def a4b(α:k):Submodule k (Pair α):=
 Submodule.span k (Set.range fun j: ↥hK7=>descend α (col α 147 j.val.1 j.val.2))
instance hLe:Module.Finite k (a4b α):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bmh(α:k):finrank k (a4b α)≤hK7.card:=by
 rw[a4b,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
def hLr(α:k):Submodule k (Pair α):=
 ((adH.Tilt.Mix.targets α 198 87 adH.Tilt.Mix.hK3 249 147).map (LinearMap.inl k _ _) ⊔
  (adH.Tilt.Mix.targets α 197 84 adH.Tilt.Mix.hK4 247 142).map ((LinearMap.inr k _ _).comp (up α)))⊔a4b α
instance hLf:Module.Finite k (hLr α):=by
 unfold hLr
 infer_instance
private theorem hLq{M:Type} [AddCommGroup M][Module k M](S T:Submodule k M)
  [Module.Finite k S][Module.Finite k T]:
  finrank k (S⊔T:Submodule k M)≤finrank k S+finrank k T:=
 (Nat.le_add_right ..).trans (Submodule.finrank_sup_add_finrank_inf_eq S T).le
theorem hLs(α:k):
  finrank k (hLr α)≤adH.Tilt.Mix.aav 198 87 adH.Tilt.Mix.hK3 249 147+adH.Tilt.Mix.aav 197 84 adH.Tilt.Mix.hK4 247 142+hK7.card:=by
 unfold hLr
 refine(hLq _ _).trans (Nat.add_le_add ?_ (bmh _))
 refine(hLq _ _).trans (Nat.add_le_add ?_ ?_)
 · exact(Submodule.finrank_map_le _ _).trans (adH.Tilt.Mix.bgc ..)
 · exact(Submodule.finrank_map_le _ _).trans (adH.Tilt.Mix.bgc ..)
theorem hLg{v:Image α 147}(h:v∈adH.Tilt.Mix.targets α 198 87 adH.Tilt.Mix.hK3 249 147):
  (v,(0:Image α 146))∈hLr α:=
 Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v,h,rfl⟩)
theorem hLh{v:Image α 142}(h:v∈adH.Tilt.Mix.targets α 197 84 adH.Tilt.Mix.hK4 247 142):
  ((0:Image α 147),up α v)∈hLr α:=
 Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v,h,rfl⟩)
theorem hLp(α:k)(h:ℕ)(ha:a+b+c+d≤197)(hw:b+2*c+3*d≤84)
  (hc:adH.Tilt.Mix.pass adH.Tilt.Mix.hK4 c d)(htop:a+b+c+d+(b+c+d)≤247):
  project α 147 (xx 3*(aHr α).raw (h+4) a b c d)∈adH.Tilt.Mix.targets α 198 87 adH.Tilt.Mix.hK3 249 147:=by
 have hh:a+b+c+d+(b+c+d)≤247:=by
  omega
 have ok (i j:ℕ) (h₁:i+j≤c+d+1) (h₂:j≤d+1) (h₃:i+2*j≤c+2*d+2):
   adH.Tilt.Mix.pass adH.Tilt.Mix.hK3 i j:=by
  simp only[adH.Tilt.Mix.pass,adH.Tilt.Mix.first,adH.Tilt.Mix.second,adH.Tilt.Mix.hK3,adH.Tilt.Mix.hK4] at hc ⊢
  omega
 have M:=adH.Tilt.Mix.bf6 (n:=198) (w:=87) (cutFrame:=adH.Tilt.Mix.hK3) (L:=249) α h 147 (a:=a+1) (b:=b) (c:=c) (d:=d)
  (by omega) (by omega) (ok _ _ (by omega) (by omega) (by omega)) (by omega)
 have N:=adH.Tilt.Mix.bf6 (n:=198) (w:=87) (cutFrame:=adH.Tilt.Mix.hK3) (L:=249) α (h+1) 147 (a:=a) (b:=b+1) (c:=c) (d:=d)
  (by omega) (by omega) (ok _ _ (by omega) (by omega) (by omega)) (by omega)
 have P:=adH.Tilt.Mix.bf6 (n:=198) (w:=87) (cutFrame:=adH.Tilt.Mix.hK3) (L:=249) α (h+2) 147 (a:=a) (b:=b) (c:=c+1) (d:=d)
  (by omega) (by omega) (ok _ _ (by omega) (by omega) (by omega)) (by omega)
 have S:=adH.Tilt.Mix.bf6 (n:=198) (w:=87) (cutFrame:=adH.Tilt.Mix.hK3) (L:=249) α (h+3) 147 (a:=a) (b:=b) (c:=c) (d:=d+1)
  (by omega) (by omega) (ok _ _ (by omega) (by omega) (by omega)) (by omega)
 have L:=Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ M N) P) S
 rw[←map_sub,←map_add,←map_sub] at L
 convert L using 2
 simp only[Jet.raw,aHr,pow_add,pow_one]
 unfold aGe
 ring
theorem hLi(α:k)(h:ℕ)(ha:a+b+c+d≤197)(hw:b+2*c+3*d≤84)
  (hc:adH.Tilt.Mix.pass adH.Tilt.Mix.hK4 c d)(htop:a+b+c+d+(b+c+d)≤247):
  rhs α ((aHr α).raw (h+4) a b c d)∈hLr α:=by
 have H:=hLg (hLp α h ha hw hc htop)
 have G:=hLh (adH.Tilt.Mix.bf6 (n:=197) (w:=84) (cutFrame:=adH.Tilt.Mix.hK4) (L:=247) α h 142 ha hw hc htop)
 rw[hLv] at G
 have HH:=Submodule.add_mem _ H G
 rw[Prod.mk_add_mk,add_zero,zero_add] at HH
 rw[hLl]
 convert HH using 3
 simp only[aHr,Jet.raw,pow_add]
 ring
theorem hK5(α:k):
  adH.Tilt.Mix.targets α 197 84 adH.Tilt.Mix.hK4 247 147≤(hLr α).comap (descend α):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨⟨⟨x,h⟩,hx⟩,rfl⟩
 rw[adH.Tilt.Mix.keys,mem_sigma,mem_range] at hx
 change descend α (col α 147 x h)∈hLr α
 by_cases hh:h<4
 · have H:(⟨x,h⟩:Σ _:Shape,ℕ)∈hK7:=
    mem_sigma.mpr ⟨hx.1,mem_range.mpr (lt_min hh hx.2)⟩
   exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,H⟩,rfl⟩))
 obtain⟨hl,hw,hc,ht⟩:=adH.Tilt.Mix.afH.mp hx.1
 rw[adW] at hl ht
 rw[ad8] at hw
 rw[col,hK6,←Nat.sub_add_cancel (Nat.le_of_not_gt hh)]
 exact hLi α (h-4) hl hw hc ht
def hLn(α β:k):ahI k×ahI k →ₗ[k] Pair α:=
 ((LinearMap.inl k _ _).comp (aFD α β 147)).coprod
  ((descend α).comp (aFD α β 147))
theorem hLo(α β:k)(F G:ahI k):
  hLn α β (F,G) =
   (project α 147 (aHn α β F+xx 3*aHn α β G),project α 146 (aHn α β G)):=by
 rw[map_add]
 change (((project α 147 (aHn α β F),0):Pair α)+rhs α (aHn α β G))=_
 rw[hLl,Prod.mk_add_mk,zero_add]
abbrev Left(k:Type) [Field k]:=adH.Tilt.Mix.hLa k 198 87 adH.Tilt.Mix.hK3 249 131961 (147*178276-0)
abbrev Right(k:Type) [Field k]:=adH.Tilt.Mix.hLa k 197 84 adH.Tilt.Mix.hK4 247 131961 (147*178276-131961)
abbrev hKQ(k:Type) [Field k]:= ↥(Left k) × ↥(Right k)
def send(α β:k):hKQ k →ₗ[k] Pair α:=
 (hLn α β).comp ((Left k).subtype.prodMap (Right k).subtype)
theorem sent(α β:k):
  (⊤ : Submodule k (hKQ k)).map (send α β)≤hLr α:=by
 rintro _ ⟨⟨F,G⟩,_,rfl⟩
 have L:=adH.Tilt.Mix.hLb α β 198 87 adH.Tilt.Mix.hK3 249 147 131961 (147*178276-0) ⟨F.1,F.2,rfl⟩
 have H:=adH.Tilt.Mix.hLb α β 197 84 adH.Tilt.Mix.hK4 247 147 131961 (147*178276-131961) ⟨G.1,G.2,rfl⟩
 exact Submodule.add_mem _ (hLg L) (hK5 α H)
theorem hLm(α β:k):
  finrank k ↥((⊤ : Submodule k (hKQ k)).map (send α β)) ≤
   adH.Tilt.Mix.aav 198 87 adH.Tilt.Mix.hK3 249 147+adH.Tilt.Mix.aav 197 84 adH.Tilt.Mix.hK4 247 142+hK7.card:=
 (Submodule.finrank_mono (sent α β)).trans (hLs _)
theorem hKZ:
  adH.Tilt.Mix.volume 198 87 adH.Tilt.Mix.hK3 249 131961 (147*178276-0) +
   adH.Tilt.Mix.volume 197 84 adH.Tilt.Mix.hK4 247 131961 (147*178276-131961) =
   262144*(adH.Tilt.Mix.aav 198 87 adH.Tilt.Mix.hK3 249 147+adH.Tilt.Mix.aav 197 84 adH.Tilt.Mix.hK4 247 142+hK7.card)+39121473041:=by
 have he:=hK8
 rw[adH.Tilt.Mix.hKW,adH.Tilt.Mix.hKX] at he
 rw[adH.Tilt.Mix.hKU,adH.Tilt.Mix.hKY,adH.Tilt.Mix.hKS,adH.Tilt.Mix.hKV]
 omega
private theorem hLj{U V:Type} [AddCommGroup U][AddCommGroup V]
  [Module k U][Module k V][Module.Finite k U][Module.Finite k V]:
  finrank k (U×V)=finrank k U+finrank k V:=Module.finrank_prod
theorem interpolate{ι:Type} [Fintype ι](pin msg:ι→k)
  (hn:Fintype.card ι=262144):
  ∃F∈Left k, ∃G∈Right k,(F≠0∨G≠0) ∧
   ∀i,aGg (pin i)^147∣aHn (pin i) (msg i) F+xx 3*aHn (pin i) (msg i) G ∧
    aGg (pin i)^146∣aHn (pin i) (msg i) G:=by
 by_contra he
 have hk (x:hKQ k) (_:x∈(⊤ : Submodule k (hKQ k)))
   (hx:∀i,send (pin i) (msg i) x=0):x∈(⊥ : Submodule k (hKQ k)):=by
  refine(Submodule.mem_bot k).mpr ?_
  by_contra h₀
  apply he
  refine⟨x.1.1,x.1.2,x.2.1,x.2.2,?_,?_⟩
  · by_contra! h
    exact h₀ (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  intro i
  have H:=hx i
  change hLn (pin i) (msg i) (x.1.val,x.2.val)=0 at H
  rwa[hLo,Prod.mk_eq_zero,aGV,aGV] at H
 let:∀i:ι,Module k (Pair (pin i)):=fun i=>inferInstanceAs (Module k (Pair (pin i)))
 have H:=aHb (k:=k) (M:=hKQ k) (V:=⊤) (W:=⊥) (I:=ι) (P:=fun i=>Pair (pin i)) (fun i=>send (pin i) (msg i)) hk
 have h₀:finrank k (hKQ k) =
   adH.Tilt.Mix.volume 198 87 adH.Tilt.Mix.hK3 249 131961 (147*178276-0) +
   adH.Tilt.Mix.volume 197 84 adH.Tilt.Mix.hK4 247 131961 (147*178276-131961):=by
  exact(hLj (k:=k) (U:=↥(Left k)) (V:=↥(Right k))).trans
   (congrArg₂ Nat.add (aG6 k (adH.Tilt.Mix.tiles 198 87 adH.Tilt.Mix.hK3 249) (fun x=>147*178276-0-131961*x.degree))
    (aG6 k (adH.Tilt.Mix.tiles 197 84 adH.Tilt.Mix.hK4 247) (fun x=>147*178276-131961-131961*x.degree)))
 rw[finrank_bot,Nat.add_zero,finrank_top,h₀,hKZ] at H
 have ht:=H.trans (sum_le_sum (fun i _=>hLm (pin i) (msg i)))
 rw[sum_const,card_univ,hn,smul_eq_mul] at ht
 omega
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable{P:Polynomial k}
def last(P:Polynomial k):=Polynomial.derivative (state P 3)
theorem higher(α:k)(P:Polynomial k):
  aGn α^5∣4*defect (aGn α) (Polynomial.C (P.eval α)) (state P)+aGn α^4*last P:=by
 induction P using Polynomial.induction_on with
 | C x=>simp[last,defect,state]
 | add P Q hp hq=>
  convert dvd_add hp hq using 1
  simp only[last,Polynomial.eval_add,aI8,defect,map_add,Pi.add_apply]
  ring
 | monomial n x hp=>
  generalize he:Polynomial.C x*Polynomial.X^n=P at hp
  rw[pow_succ _ n,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X]
  have h:4*defect (aGn α) (Polynomial.C (P.eval α*α)) (state (P*Polynomial.X)) +
    aGn α^4*last (P*Polynomial.X)=Polynomial.C α *
    (4*defect (aGn α) (Polynomial.C (P.eval α)) (state P)+aGn α^4*last P) +
    aGn α^5*last P:=by
   rw[last,last,aJa]
   simp only[defect,tick,Matrix.cons_val,Pi.add_apply,aGn,map_mul,
    Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,state,
    Polynomial.derivative_ofNat]
   ring
  rw[h]
  exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)
variable[CharP k 2130706433]
theorem hLk(hp:P.eval α=β)
  (hF:aGg α^147∣aHn α β F+xx 3*aHn α β G)
  (hG:aGg α^146∣aHn α β G):
  aGn α^147∣24*eval (state P) F-last P*eval (state P) G:=by
 subst β
 obtain⟨y,h₁,h₂,h₃,h₄⟩:=
  (aI9 α P).output (aI7 (RingHom.id (Polynomial k)))
 have ht (U:ahI k):eval y (aHn α (P.eval α) U)=eval (state P) U:=by
  induction U using MvPolynomial.induction_on with
  | C p=>rw[aHo,eval_C,eval_C]
  | add U V h k=>rw[map_add,map_add,map_add,h,k]
  | mul_X U i ih=>
   rw[map_mul,map_mul,map_mul,ih,aHp,eval_X]
   congr 1
   fin_cases i<;>simp[aGe,aGg,eval_C,eval_X,h₁,h₂,h₃,h₄]
 have h:=higher α P
 rw[defect,h₁,h₂,h₃,h₄,show aGn α^5=aGn α^4*aGn α by ring] at h
 have he:aGn α∣24*y 3+last P:=by
  apply(mul_dvd_mul_iff_left (pow_ne_zero 4 (show aGn α≠0 from Polynomial.X_sub_C_ne_zero α))).mp
  convert h using 1
  ring
 have hy:=map_dvd (eval y) hF
 rw[map_pow,aGg,eval_C,map_add,map_mul,ht,ht,eval_X] at hy
 have hh:=mul_dvd_mul he (aK1 (P:=P) rfl hG)
 rw[←pow_succ'] at hh
 convert dvd_sub (dvd_mul_of_dvd_right hy 24) hh using 1
 ring
theorem vanishing(ρ:K →+* k)(fam:Family)(fit:ajh fam 131961)
  (hF:altitude 131961 F<147*178276)
  (hG:altitude 131961 G<147*178276-131961)
  (h:∀i,aGg (aSW ρ i)^147∣aHn (aSW ρ i) (word ρ fam i) F +
    xx 3*aHn (aSW ρ i) (word ρ fam i) G ∧
    aGg (aSW ρ i)^146∣aHn (aSW ρ i) (word ρ fam i) G)
  {z:K}(hz:z∈fam.aaR):
  let P:=(fam.g z).map ρ
  24*eval (state P) F=last P*eval (state P) G:=by
 intro P
 have hd:P.natDegree≤131961:=(Polynomial.natDegree_map_le ..).trans (fit z hz)
 have he:(last P).natDegree≤131961:=
  (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (aKb hd 3))
 by_contra ht
 obtain⟨s,hs,hq⟩:=aTj ρ fam hz
 have hb:=aLh (J:=s) (μ:=fun _=>147) (aTl ρ) (sub_ne_zero.mpr ht)
  (fun i hi=>hLk (hq i hi) (h i).1 (h i).2)
 rw[sum_const,hs,smul_eq_mul] at hb
 have ha:=Polynomial.natDegree_sub_le (24*eval (state P) F) (last P*eval (state P) G)
 have h1:=Polynomial.natDegree_mul_le (p:=(24:Polynomial k)) (q:=eval (state P) F)
 have h2:=Polynomial.natDegree_mul_le (p:=last P) (q:=eval (state P) G)
 have h3:=aKZ hd F
 have h4:=aKZ hd G
 have h₀:(24:Polynomial k).natDegree=0:=by
  rw[←map_ofNat (Polynomial.C (R:=k)),Polynomial.natDegree_C]
 omega
structure Result(ρ:K →+* k) (fam:Family) (F G:ahI k):Prop where
 akE:F≠0∨G≠0
 left:F.totalDegree≤198∧Raw.index F≤87
 right:G.totalDegree≤197∧Raw.index G≤84
 fh:altitude 131961 F<147*178276
 gh:altitude 131961 G<147*178276-131961
 akt:∀z∈fam.aaR,let P:=(fam.g z).map ρ
  24*eval (state P) F=last P*eval (state P) G
theorem hK9(ρ:K →+* k)(fam:Family)(fit:ajh fam 131961):
  ∃F G,Result ρ fam F G:=by
 obtain⟨F,hF,G,hG,ne,hit⟩:=interpolate (aSW ρ) (word ρ fam) IRSProfile.card_index
 obtain⟨hf,ha⟩:=(aGA (by decide:0<147*178276-0)).mp (adH.Tilt.Mix.hLd (cutFrame:=adH.Tilt.Mix.hK3) (by decide:24≤24) hF)
 obtain⟨hg,hb⟩:=(aGA (by decide:0<147*178276-131961)).mp (adH.Tilt.Mix.hLd (cutFrame:=adH.Tilt.Mix.hK4) (by decide:23≤23) hG)
 exact⟨F,G,ne,aF7.mp (aFB le_rfl le_rfl (by decide:24≤87) hf),
  aF7.mp (aFB le_rfl le_rfl (by decide:23≤84) hg),
  ha,hb,fun _ hz=>vanishing ρ fam fit ha hb hit hz⟩
end aaa.adI.be3.hKR
end
end
section
/-!
A filtration for the implicit derivative graph. It lives in the original
polynomial ring, so every equality here also holds on non-invariant curves.
Write L for the shift through order three, D for the separant, A for L R
and S for the last partial of D. Read a piece with first index e after
division by D^e. The generators A/D and S*A/D have vertical costs 2 and 1.
The latter consumes a full unit of both base degrees. These two constraints
force a triangular upper half in the sequence of coefficient spaces.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.hOc
open Finset MvPolynomial abk.Geometry abk.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable {E:Type} [Field E] {d:Derivation ℤ E E}
/-- The fourth derivative is computed as minus the numerator over the denominator. -/
structure boj (E:Type) [Field E] where
 den:Poly E
 top:Derivation ℤ E E→ Poly E
variable {R:boj E} {F G:Poly E} {a w i j e o t h h' g g' k k':ℕ}
abbrev hOY (d:Derivation ℤ E E):=dr d (1:Poly E) (after 3)
abbrev sep (R:boj E):=R.den
abbrev num (d:Derivation ℤ E E) (R:boj E):=R.top d
abbrev last (R:boj E):=pderiv 3 (sep R)
def field (d:Derivation ℤ E E) (R:boj E) (j:J):=
 sep R*after 3 j-if j=3 then num d R else 0
abbrev vel (d:Derivation ℤ E E) (R:boj E):=dr d (sep R) (field d R)
def bos (d:Derivation ℤ E E) (R:boj E):aeH E J where
 D:=sep R*sep R
 R:=vel d R (sep R)+vel d R (sep R)
 v:=fun j=>sep R*field d R j
 value:=0
abbrev deriv (d:Derivation ℤ E E) (R:boj E):=(bos d R).differential d
def boF (P:Poly E):boj E:=⟨pderiv 3 P,fun d=>hOY d P⟩
theorem boG (d:Derivation ℤ E E) (P:Poly E):
  bos d (boF P)=agF d P:=by
 have he:field d (boF P)=Implicit.W d (after 3) P 3:=by
  funext i
  by_cases h:i=3<;>simp[field,boF,Implicit.W,h,num,sep,hOY]
 simp only[bos,vel,he,agF,Implicit.agt,Implicit.delta]
 rfl
/-- e is the denominator exponent. The next three indices bound the
vertical cost, ordinary degree and derivative index, respectively. -/
inductive hOb (d:Derivation ℤ E E) (R:boj E) (a w:ℕ):
  ℕ→ℕ→ℕ→ℕ→ Poly E→ Prop
 | base {o t:ℕ} {P:Poly E} (ho:abo (fun _=>1) o P)
   (ht:abo Fin.val t P):hOb d R a w 0 0 o t P
 | unitD:hOb d R a w 1 0 0 0 (sep R)
 | slotW:hOb d R a w 1 2 1 4 (num d R)
 | slotV:hOb d R a w 1 1 a w (last R*num d R)
 | zero {e h g k:ℕ}:hOb d R a w e h g k 0
 | sub {e h g k:ℕ} {P Q:Poly E} (hp:hOb d R a w e h g k P)
   (hq:hOb d R a w e h g k Q):hOb d R a w e h g k (P-Q)
 | mul {e h g k i j o t:ℕ} {P Q:Poly E} (hp:hOb d R a w e h g k P)
   (hq:hOb d R a w i j o t Q):hOb d R a w (e+i) (h+j) (g+o) (k+t) (P*Q)
 | mono {e h g k i o t:ℕ} {P:Poly E} (hp:hOb d R a w e h g k P)
   (hh:h≤ i) (hg:g≤o) (hk:k≤t):hOb d R a w e i o t P
namespace hOb
theorem fit (hp:hOb d R a w e h g k F) (he:e=i) (hh:h≤h') (hg:g≤g')
  (hk:k≤k'):hOb d R a w i h' g' k' F:=he ▸ hp.mono hh hg hk
theorem add (hp:hOb d R a w e h g k F) (hq:hOb d R a w e h g k G):
  hOb d R a w e h g k (F+G):=by
 simpa only[zero_sub,sub_neg_eq_add] using hp.sub (zero.sub hq)
theorem alo (hp:hOb d R a w e h g k F) (c:E):
  hOb d R a w e h g k (C c*F):=by
 simpa only[Nat.zero_add] using
  (hOb.base (d:=d) (R:=R) (a:=a) (w:=w) (abo.const c) (abo.const c)).mul hp
theorem sum {ι:Type} {s:Finset ι} {f:ι→ Poly E}
  (hf:∀i∈s,hOb d R a w e h g k (f i)):
  hOb d R a w e h g k (∑i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using (zero:hOb d R a w e h g k 0)
 | @insert x s hx ih=>
  rw[sum_insert hx]
  exact(hf x (mem_insert_self ..)).add (ih fun y hy=>hf y (mem_insert_of_mem hy))
end hOb
/-- a = floor(s/2), w = ceil(v/2) are sufficient. -/
structure Data (R:boj E) (a w:ℕ):Prop where
 ha:1≤a
 hw:4≤w
 bou:abo (fun _=>1) a (sep R)∧abo Fin.val (w-1) (sep R)
 boI:∀d,abo (fun _=>1) (a+1) (num d R)∧abo Fin.val (w+3) (num d R)
theorem boE {P:Poly E} {b u s v:ℕ} (hr:Law P 3 b u) (hb:2*(b-1)≤ s)
  (hu:2*(u-3)+1≤v) (hs:161≤ s) (hv:161≤v):
  Data (boF P) (s/2) ((v+1)/2):=by
 have ho:abo (fun _=>1) (s/2+1) P:=
  abo.acJ (hr.agv.trans (by omega))
 have hi:abo Fin.val ((v+1)/2+2) P:=hr.index.mono (by omega)
 refine⟨by omega,by omega,⟨(ho.pd 3).mono (by omega),(hi.pd 3).mono ?_⟩,fun d=> ?_⟩
 · change (v+1)/2+2-3≤(v+1)/2-1
   omega
 exact⟨adX (n:=s/2+1) (c:=0) d _ _ abo.one (adL 3) ho,
  adX (n:=(v+1)/2+2) (c:=1) d _ _ (abo.one.mono (by decide:0≤1)) (adK 3) hi⟩
theorem aDU (d:Derivation ℤ E E) (R:boj E) (F:Poly E):
  deriv d R F=sep R*vel d R F:=by
 unfold deriv aeH.differential vel
 rw[aeJ,aeJ d (sep R) (field d R) F]
 simp only[bos,mul_assoc,mul_add,mul_sum]
theorem hO3 (d:Derivation ℤ E E) (R:boj E) (F:Poly E):
  vel d R F=sep R*hOY d F-num d R*pderiv 3 F:=by
 rw[vel,hOY,aeJ,aeJ d 1 (after 3) F,one_mul,mul_add,mul_sum]
 simp only[field,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
  mem_univ,if_true,mul_assoc]
 ring
namespace Data
variable (z:Data R a w)
include z
theorem shift {o t:ℕ} (ho:abo (fun _=>1) o F) (ht:abo Fin.val t F):
  hOb d R a w 0 0 o (t+1) (hOY d F):=
 .base (adX d _ _ abo.one (adL 3) ho)
  (adX d _ _ (abo.one.mono (by decide:0≤1)) (adK 3) ht)
theorem hOf {o t:ℕ} (ho:abo (fun _=>1) o F) (ht:abo Fin.val t F):
  hOb d R a w 0 0 (o+a) (t+w) (vel d R F):=by
 refine .base (adX d _ _ z.bou.1 ?_ ho)
  (adX d _ _ (z.bou.2.mono (Nat.sub_le w 1)) ?_ ht)
 · intro i
   unfold field
   apply abo.sub
   · exact(z.bou.1.mul (adL 3 i)).mono (by omega)
   split
   · exact(z.boI d).1.mono (by omega)
   · exact abo.zero
 · intro i
   unfold field
   apply abo.sub
   · have:=z.hw
     exact(z.bou.2.mul (adK 3 i)).mono (by omega)
   split
   · subst i
     exact(z.boI d).2.mono (by change w+3≤3+w;omega)
   · exact abo.zero
theorem hOH:abo (fun _=>1) (a-1) (last R) ∧
  abo Fin.val (w-4) (last R):=
 ⟨z.bou.1.pd 3,(z.bou.2.pd 3).mono (by
  change w-1-3≤w-4
  omega)⟩
theorem hON (d:Derivation ℤ E E):
  hOb d R a w 0 0 a w (pderiv 3 (num d R)):=
 .base (((z.boI d).1.pd 3).mono (by omega))
  (((z.boI d).2.pd 3).mono (by change w+3-3≤w;omega))
theorem rate (d:Derivation ℤ E E):
  hOb d R a w 1 1 a w (vel d R (sep R)):=by
 rw[hO3,mul_comm (num d R)]
 refine hOb.sub ?_ hOb.slotV
 have hw:=z.hw
 exact(hOb.unitD.mul (z.shift z.bou.1 z.bou.2)).mono
  Dp (by omega) (by omega)
theorem hOR (d:Derivation ℤ E E):
  hOb d R a w (1+1) (2+1) (1+a) (4+w) (deriv d R (num d R)):=by
 rw[aDU,hO3,mul_sub]
 have H:=z.shift (d:=d) (z.boI d).1 (z.boI d).2
 exact((hOb.unitD.mul (hOb.unitD.mul H)).mono Dp (by omega) (by omega)).sub
  ((hOb.unitD.mul (hOb.slotW.mul (z.hON d))).mono Dp (by omega) (by omega))
theorem hOQ (d:Derivation ℤ E E):
  hOb d R a w (1+1) (1+1) (a+a) (w+w) (deriv d R (last R*num d R)):=by
 have ha:=z.ha
 have hw:=z.hw
 have hl:hOb d R a w 0 0 (a-1) (w-4) (last R):= .base z.hOH.1 z.hOH.2
 have H:=z.shift (d:=d) (z.boI d).1 (z.boI d).2
 have h₁:=hOb.unitD.mul ((z.hOf (d:=d) z.hOH.1 z.hOH.2).mul hOb.slotW)
 have h₂:=hl.mul (hOb.unitD.mul (hOb.unitD.mul H))
 have h₃:=hOb.unitD.mul (hOb.slotV.mul (z.hON d))
 have he:deriv d R (last R*num d R) =
   sep R*(vel d R (last R)*num d R) +
   (last R*(sep R*(sep R*hOY d (num d R))) -
    sep R*((last R*num d R)*pderiv 3 (num d R))):=by
  rw[aDU,Derivation.leibniz,hO3 d R (num d R)]
  simp only[smul_eq_mul]
  ring
 rw[he]
 exact(h₁.mono Dp (by omega) (by omega)).add
  ((h₂.mono Dp (by omega) (by omega)).sub
   (h₃.mono Dp (by omega) (by omega)))
end Data
namespace hOb
theorem arh (hp:hOb d R a w e h g k F) (z:Data R a w):
  hOb d R a w (e+1) (h+1) (g+a) (k+w) (deriv d R F):=by
 induction hp with
 | base ho ht=>
  rw[aDU]
  exact(hOb.unitD.mul (z.hOf ho ht)).mono Dp (by omega) (by omega)
 | unitD=>
  rw[aDU]
  exact(hOb.unitD.mul (z.rate d)).mono Dp (by omega) (by omega)
 | slotW=>exact z.hOR d
 | slotV=>exact z.hOQ d
 | zero=>rw[map_zero];exact .zero
 | sub _ _ ih iq=>rw[map_sub];exact ih.sub iq
 | mul hp hq ih iq=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact((hp.mul iq).fit (by omega) (by omega) (by omega) (by omega)).add
   ((hq.mul ih).fit (by omega) (by omega) (by omega) (by omega))
 | mono _ _ _ _ ih=>exact ih.mono (by omega) (by omega) (by omega)
theorem hOG (hp:hOb d R a w e h g k F) (z:Data R a w) (i:ℕ):
  hOb d R a w (e+i) (h+i) (g+i*a) (k+i*w) ((deriv d R)^[i] F):=by
 induction i with
 | zero=>simpa
 | succ i ih=>
  rw[Function.iterate_succ_apply']
  simp only[Nat.succ_mul,←Nat.add_assoc]
  exact ih.arh z
end hOb
/-- At cost n the residual ordinary and index widths are bounded by a*n
and w*n. The exponent e is tracked exactly along each matrix diagonal. -/
abbrev Section (d:Derivation ℤ E E) (R:boj E) (a w e n:ℕ) (F:Poly E):=
 hOb d R a w e n (n*a) (n*w) F
namespace Section
theorem mul (hp:Section d R a w e h F) (hq:Section d R a w i j G):
  Section d R a w (e+i) (h+j) (F*G):=by
 unfold Section
 rw[add_mul,add_mul]
 exact hOb.mul hp hq
theorem pow (hp:Section d R a w e h F) (n:ℕ):
  Section d R a w (n*e) (n*h) (F^n):=by
 induction n with
 | zero=>
  simp only[pow_zero,zero_mul,Section]
  exact hOb.base abo.one abo.one
 | succ n ih=>rw[pow_succ,Nat.succ_mul,Nat.succ_mul];exact Section.mul ih hp
theorem prod {ι:Type} {s:Finset ι} {f:ι→ Poly E} {p q:ι→ℕ}
  (hf:∀i∈s,Section d R a w (p i) (q i) (f i)):
  Section d R a w (∑i∈s,p i) (∑i∈s,q i) (∏i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>
  simp only[sum_empty,prod_empty,Section,zero_mul]
  exact hOb.base abo.one abo.one
 | @insert x s hx ih=>
  rw[sum_insert hx,sum_insert hx,prod_insert hx]
  exact Section.mul (hf x (mem_insert_self ..)) (ih fun y hy=>hf y (mem_insert_of_mem hy))
theorem iterate (hp:Section d R a w e h F) (z:Data R a w) (i:ℕ):
  Section d R a w (e+i) (h+i) ((deriv d R)^[i] F):=by
 unfold Section
 rw[add_mul,add_mul]
 exact hp.hOG z i
end Section
namespace Data
variable (z:Data R a w)
include z
theorem denom (d:Derivation ℤ E E):
  Section d R a w 1 1 (bos d R).D:=by
 have hd:hOb d R a w 0 0 a (w-1) (sep R):= .base z.bou.1 z.bou.2
 change hOb d R a w 1 1 (1*a) (1*w) (sep R*sep R)
 rw[one_mul,one_mul]
 exact(hOb.unitD.mul hd).mono Dp (by omega) (by omega)
theorem flow (d:Derivation ℤ E E) (i:ℕ):
  Section d R a w i (i+1) ((bos d R).flow d i):=by
 induction i with
 | zero=>
  have ha:=z.ha
  rw[aeH.flow]
  change hOb d R a w 0 1 (1*a) (1*w) (MvPolynomial.X 0)
  rw[one_mul,one_mul]
  have h₀:hOb d R a w 0 0 1 0 (MvPolynomial.X 0):=
   .base (abo.var _) (abo.var _)
  exact h₀.mono Dp ha (Nat.zero_le _)
 | succ i ih=>
  have ht:Section d R a w 1 1 (bos d R).R:=by
   unfold Section
   rw[one_mul,one_mul]
   exact(z.rate d).add (z.rate d)
  rw[aeH.flow,aeH.step]
  have h₀:=ih.arh z
  have h₁:=Section.mul ht ih
  rw[Nat.add_comm 1 i,Nat.add_comm 1 (i+1)] at h₁
  apply hOb.alo
  refine hOb.sub ?_ (h₁.alo _)
  simp only[Nat.succ_mul] at h₀ ⊢
  exact h₀
omit z in
theorem hOj {σ:Type} (D:MvPolynomial σ E) (G:ℕ→MvPolynomial σ E)
  (P Q:Polynomial E) {n i:ℕ} (hi:i<n):
  (aaa.defect D G n P Q).coeff i =
   D^i*MvPolynomial.C (P.coeff i) -
   ∑j∈antidiagonal i,(D^j.1*MvPolynomial.C (Q.coeff j.1))*G j.2:=by
 rw[aaa.defect,Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
theorem defect (d:Derivation ℤ E E) (P Q:Polynomial E) {n i:ℕ} (hi:i<n):
  Section d R a w i (i+1)
   ((aaa.defect (bos d R).D ((bos d R).flow d) n P Q).coeff i):=by
 rw[hOj _ _ _ _ hi]
 have hd (j:ℕ) (c:E):Section d R a w j j ((bos d R).D^j*C c):=by
  rw[mul_comm]
  have hh:=Section.pow (z.denom d) j
  rw[mul_one] at hh
  exact hh.alo _
 refine hOb.sub ?_ (hOb.sum (fun j hj=> ?_))
 · have hb:=hd i (P.coeff i)
   simp only[Nat.succ_mul]
   exact hb.mono (by omega) (by omega) (by omega)
 · have he:j.1+j.2=i:=mem_antidiagonal.mp hj
   have hh:=Section.mul (hd j.1 (Q.coeff j.1)) (z.flow d j.2)
   rw[←Nat.add_assoc,he] at hh
   exact hh
end Data
open Matrix
variable {I:Type} [Fintype I] [DecidableEq I] {V W:Polynomial (Poly E)}
 {n r x y:ℕ}
def Entry (d:Derivation ℤ E E) (R:boj E) (a w i j:ℕ) (F:Poly E):=
 F≠0→j≤ i∧Section d R a w (i-j) (i-j+1) F
theorem det {M:Matrix I I (Poly E)} (u v:I→ℕ)
  (hp:∀i j,Entry d R a w (u i) (v j) (M i j))
  (hu:(∑i,u i)=r + ∑i,v i):
  Section d R a w r (r+Fintype.card I) M.det:=by
 rw[Matrix.det_apply']
 refine hOb.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=J) (R:=E))]
 refine hOb.alo ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he];exact hOb.zero
 have hc (i:I):=hp (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 have hu':(∑i,(u (π i)-v i))+(∑i,v i)=r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 have hv:(∑i,(u (π i)-v i))=r:=by omega
 have hm:=Section.prod (p:=fun i=>u (π i)-v i) (q:=fun i=>u (π i)-v i+1)
  (s:=univ) (f:=fun i=>M (π i) i) (fun i _=>(hc i).2)
 rw[sum_add_distrib,hv,sum_const,card_univ,smul_eq_mul,mul_one] at hm
 exact hm
theorem ak9 (hV:∀i<n,Section d R a w i (i+1) (V.coeff i)) (hi:i<n):
  Entry d R a w i j ((V*Polynomial.X^j).coeff i):=by
 rw[Polynomial.coeff_mul_X_pow']
 split_ifs with hj
 · exact fun _=>⟨hj,hV _ (by omega)⟩
 exact fun hn=>(hn rfl).elim
theorem row (hV:∀i<n,Section d R a w i (i+1) (V.coeff i))
  (hW:∀i<n,Section d R a w i (i+1) (W.coeff i)) (hi:i<n) (j:Col x y):
  Entry d R a w i (index j) (alu V W i j):=by
 cases j with
 | inl j=>exact ak9 hV hi
 | inr j=>exact ak9 hW hi
theorem aD6 (hV:∀i<n,Section d R a w i (i+1) (V.coeff i))
  (hW:∀i<n,Section d R a w i (i+1) (W.coeff i)) (hy:y≤x) (hn:2*x≤n):
  Section d R a w (x*x-y*y) (x*x-y*y+2*x) (square V W (x+y) (x-y)).det:=by
 have hcard:Fintype.card (Col (x+y) (x-y))=2*x:=by
  unfold Col
  rw[Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega
 have hc:=det (M:=square V W (x+y) (x-y)) (fun i=>(finSumFinEquiv i).val)
  index (fun i j=>row hV hW ((finSumFinEquiv i).isLt.trans_le (by omega)) j)
  (r:=x*x-y*y) (by
   rw[Equiv.sum_comp finSumFinEquiv Fin.val]
   exact(alE hy).trans (add_comm _ _))
 rwa[hcard] at hc
variable {f:Family} {basis:f.Basis} {ι:K →+* E} {u:E} {q:aeQ}
theorem Data.check (z:Data R a w) (d:Derivation ℤ E E) (basis:f.Basis)
  (ι:K →+* E) (u:E) (hq:q.Valid basis.d) (hn:2*q.x≤n):
  Section d R a w (q.x*q.x-basis.d*basis.d) (q.wt basis.d)
   ((bos d R).check d basis ι u n q.x):=by
 have hd:basis.d≤q.x:=by
  obtain⟨hl,hx,_⟩:=hq.aay
  omega
 have he:q.wt basis.d=q.x*q.x-basis.d*basis.d+2*q.x:=by
  unfold aeQ.wt
  have:=Nat.mul_le_mul hd hd
  omega
 rw[he]
 unfold aeH.check Family.Basis.anr Family.Basis.ans
 exact aD6 (fun _ hi=>z.defect d _ _ hi) (fun _ hi=>z.defect d _ _ hi) hd hn
theorem Data.dO8 (z:Data R a w) (d:Derivation ℤ E E) (basis:f.Basis)
  (ι:K →+* E) (u:E) (hq:q.Valid basis.d) (hn:2*q.x≤n) (i:ℕ):
  Section d R a w (q.x*q.x-basis.d*basis.d+i) (q.wt basis.d+i)
   ((deriv d R)^[i] ((bos d R).check d basis ι u n q.x)):=
 Section.iterate (z.check d basis ι u hq hn) z i
end aaa.hOc
end
/-! Normal forms and the chart on D W = A. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.hOc
open MvPolynomial Finset abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable {E:Type} [Field E] {d:Derivation ℤ E E} {R:boj E} {F G:Poly E}
 {a w e h g k i j o t r n m:ℕ}
/-- The span of products D^i A^r (S A)^j F. The three resource
inequalities are independent. -/
inductive Span (d:Derivation ℤ E E) (R:boj E) (a w e h g k:ℕ):Poly E→ Prop
 | term (i r j o t:ℕ) (F:Poly E)
   (ho:abo (fun _=>1) o F) (ht:abo Fin.val t F)
   (he:i+r+j=e) (hh:2*r+j≤h) (hg:o+r+j*a≤g) (hk:t+4*r+j*w≤k):
   Span d R a w e h g k (sep R^i*num d R^r*(last R*num d R)^j*F)
 | sub {F G:Poly E} (hf:Span d R a w e h g k F) (hg:Span d R a w e h g k G):
   Span d R a w e h g k (F-G)
namespace Span
theorem mono (hf:Span d R a w e h g k F) (hh:h≤ i) (hg:g≤j) (hk:k≤t):
  Span d R a w e i j t F:=by
 induction hf with
 | term _ _ _ _ _ _ ho ht he hx hy hz=>
  exact .term _ _ _ _ _ _ ho ht he (hx.trans hh) (hy.trans hg) (hz.trans hk)
 | sub _ _ ih iq=>exact ih.sub iq
theorem hOM (hf:Span d R a w e h g k F) {p q s u v b c:ℕ}
  (ho:abo (fun _=>1) o G) (ht:abo Fin.val t G)
  (he:p+q+s=u) (hh:2*q+s≤v) (hg:o+q+s*a≤b) (hk:t+4*q+s*w≤c):
  Span d R a w (e+u) (h+v) (g+b) (k+c)
   (F*(sep R^p*num d R^q*(last R*num d R)^s*G)):=by
 induction hf with
 | term i r j o' t' H ho' ht' he' hh' hg' hk'=>
  have hz:Span d R a w (e+u) (h+v) (g+b) (k+c)
    (sep R^(i+p)*num d R^(r+q)*(last R*num d R)^(j+s)*(H*G)):=
   .term _ _ _ _ _ _ (ho'.mul ho) (ht'.mul ht) (by omega) (by omega)
    (by rw[add_mul];omega) (by rw[add_mul];omega)
  rw[pow_add,pow_add,pow_add] at hz
  convert hz using 1
  ring
 | sub _ _ ih iq=>rw[sub_mul];exact ih.sub iq
theorem mul (hf:Span d R a w e h g k F) (hg:Span d R a w i j o t G):
  Span d R a w (e+i) (h+j) (g+o) (k+t) (F*G):=by
 induction hg with
 | term p q s _ _ _ ho ht he hh hg hk=>exact hf.hOM ho ht he hh hg hk
 | sub _ _ ih iq=>rw[mul_sub];exact ih.sub iq
end Span
theorem hOb.normal (hf:hOb d R a w e h g k F):Span d R a w e h g k F:=by
 induction hf with
 | @base g k F ho ht=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=0) (h:=0)
   (g:=g) (k:=k) 0 0 0 _ _ _ ho ht rfl le_rfl
   (by simp) (by simp):Span d R a w 0 0 _ _ _)
 | unitD=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=0) (g:=0) (k:=0)
   1 0 0 0 0 1 abo.one abo.one rfl Dp (by simp) (by simp))
 | slotW=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=2) (g:=1) (k:=4)
   0 1 0 0 0 1 abo.one abo.one rfl Dp (by simp) (by simp))
 | slotV=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=1) (g:=a) (k:=w)
   0 0 1 0 0 1 abo.one abo.one rfl Dp (by simp) (by simp))
 | @zero e h g k=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=e) (h:=h) (g:=g) (k:=k)
   e 0 0 0 0 0 abo.zero abo.zero (by omega) (by omega) (by simp) (by simp))
 | sub _ _ ih iq=>exact ih.sub iq
 | mul _ _ ih iq=>exact ih.mul iq
 | mono _ hh hg hk ih=>exact ih.mono hh hg hk
section Lift
variable {σ τ:Type} {B:Embedding E σ τ} {P Q:MvPolynomial σ E}
theorem dTm (hp:B.lifts P i) (he:i≤j):B.lifts P j:=by
 obtain⟨g,hg,h⟩:=hp
 exact⟨g,hg.trans he,h⟩
theorem dTn (hp:B.lifts P i) (hq:B.lifts Q j):B.lifts (P*Q) (i+j):=by
 obtain⟨g,hg,h⟩:=hp
 obtain⟨f,hf,h'⟩:=hq
 exact⟨g*f,(totalDegree_mul ..).trans (Nat.add_le_add hg hf),by rw[map_mul,h,h']⟩
theorem hOL (hp:B.lifts P i) (hq:B.lifts Q i):B.lifts (P-Q) i:=by
 obtain⟨g,hg,h⟩:=hp
 obtain⟨f,hf,h'⟩:=hq
 exact⟨g-f,(totalDegree_sub ..).trans (max_le hg hf),by rw[map_sub,h,h']⟩
end Lift
variable (B:Box J)
local notation "Y" => Option J
/-- One block costs 500*l. In the lower half of the polygon W and
the old chart can be used independently. The other slots are powers of V. -/
abbrev hOd (l:ℕ):=(B.anL 252×Fin (250*l+1)) ⊕ Fin (500*l+1)
abbrev inc (E:Type) [Field E]:Poly E →ₐ[E] MvPolynomial Y E:=
 rename (some:J→Y)
abbrev W (E:Type) [Field E]:MvPolynomial Y E:=MvPolynomial.X none
abbrev V (R:boj E):=inc E (last R)*W E
def flat (B:Box J):B.anL 252:=⟨0,by simp[Box.mem,inside]⟩
def origin (B:Box J) (i:J):B.anL 252:=⟨Finsupp.single i 1,by
 rw[Box.mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul]
 exact⟨(B.first i).trans (by omega),(B.second i).trans (by omega)⟩⟩
def afH (l:ℕ) (R:boj E):hOd B l→MvPolynomial Y E
 | .inl (x,i)=>inc E (monomial x.val 1)*W E^i.val
 | .inr j=>V R^j.val
def aeX {l:ℕ} (hl:0<l) (R:boj E):Embedding E Y (hOd B l) where
 afH:=aeval (afH B l R)
 anp
  | .some i=> .inl (origin B i,0)
  | .none=> .inl (flat B,⟨1,by omega⟩)
 unit:=by
  intro i
  cases i with
  | none=>simp[afH,flat,monomial_zero',W]
  | some i=>
   rw[aeval_X]
   change inc E (MvPolynomial.X i)*W E^0=_
   simp[inc]
theorem hO2 {x:J →₀ ℕ} (hx:B.mem (n+m) x):
  ∃u v,x=u+v∧B.mem n u∧B.mem m v:=by
 induction m generalizing x with
 | zero=>exact⟨x,0,by simp,hx,by simp[Box.mem,inside]⟩
 | succ m ih=>
  obtain⟨u,v,rfl,hu,hv⟩:=B.split hx
  obtain⟨u',v',rfl,hu',hv'⟩:=ih hu
  refine⟨u',v'+v,by rw[add_assoc],hu',?_⟩
  unfold Box.mem inside at hv' ⊢
  rw[map_add,map_add,Nat.mul_succ,Nat.mul_succ]
  exact⟨Nat.add_le_add hv'.1 (by simpa using hv.1),Nat.add_le_add hv'.2 (by simpa using hv.2)⟩
variable {l:ℕ}
theorem hOh (hl:0<l) {x:J →₀ ℕ} (hx:B.mem (252*n) x)
  (hr:r≤250*l*n) (c:E):
  (aeX B hl R).lifts (inc E (monomial x c)*W E^r) n:=by
 induction n generalizing x r with
 | zero=>
  have he:x=0:=(Finsupp.degree_eq_zero_iff _).mp
   (Nat.eq_zero_of_le_zero (by simpa using B.degree hx))
  have hr':r=0:=by omega
  subst x r
  rw[monomial_zero',pow_zero,mul_one]
  exact⟨C c,by simp,((aeX B hl R).afH.commutes c).trans ((inc E).commutes c).symm⟩
 | succ n ih=>
  rw[Nat.mul_succ] at hx hr
  obtain⟨u,v,rfl,hu,hv⟩:=hO2 B hx
  let k:=min r (250*l)
  have hk:k≤r:=min_le_left _ _
  have hk':k≤250*l:=min_le_right _ _
  obtain⟨P,hP,he⟩:=ih hu (show r-k≤250*l*n by unfold k;omega)
  let I:hOd B l:= .inl (⟨v,hv⟩,⟨k,by omega⟩)
  refine⟨P*MvPolynomial.X I,(totalDegree_mul ..).trans
   (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
  rw[map_mul,he]
  have hi:(aeX B hl R).afH (MvPolynomial.X I) =
    inc E (monomial v 1)*W E^k:=by
   unfold aeX
   rw[aeval_X]
   rfl
  rw[hi,mul_mul_mul_comm,←map_mul,monomial_mul_monomial,mul_one,←pow_add,Nat.sub_add_cancel hk]
theorem ady (hl:0<l) (hs:abo B.S (B.a*(252*n)) F)
  (ht:abo B.T (B.b*(252*n)) F) (hr:r≤250*l*n):
  (aeX B hl R).lifts (inc E F*W E^r) n:=by
 choose P hP he using fun x: ↥F.support=>
  hOh B (R:=R) hl (n:=n) (x:=x.val) ⟨hs x.val x.property,ht x.val x.property⟩
   hr (F.coeff x.val)
 refine⟨∑x,P x,totalDegree_finsetSum_le fun i _=>hP i,?_⟩
 rw[map_sum]
 simp_rw [he]
 rw[←sum_mul,←map_sum]
 exact congrArg (fun y=>inc E y*W E^r)
  ((sum_attach F.support (fun x=>monomial x (F.coeff x))).trans (as_sum F).symm)
theorem hOg (hl:0<l) (hj:j≤500*l*n):
  (aeX B hl R).lifts (V R^j) n:=by
 induction n generalizing j with
 | zero=>
  rw[show j=0 by omega,pow_zero]
  exact⟨1,by simp,map_one _⟩
 | succ n ih=>
  rw[Nat.mul_succ] at hj
  let k:=min j (500*l)
  have hk:k≤j:=min_le_left _ _
  have hk':k≤500*l:=min_le_right _ _
  obtain⟨P,hP,he⟩:=ih (show j-k≤500*l*n by unfold k;omega)
  let I:hOd B l:= .inr ⟨k,by omega⟩
  refine⟨P*MvPolynomial.X I,(totalDegree_mul ..).trans
   (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
  have hi:(aeX B hl R).afH (MvPolynomial.X I)=V R^k:=by
   unfold aeX
   rw[aeval_X]
   rfl
  rw[map_mul,he,hi,←pow_add,Nat.sub_add_cancel hk]
theorem pack (hl:0<l) (hj:2*r+j≤n*(500*l)):
  ∃u v,u+v≤n+1∧r≤250*l*u∧j≤500*l*v∧n*(500*l)-j≤500*l*u:=by
 let k:=j/(500*l)
 have h:0<500*l:=by omega
 have hk:500*l*k≤j:=Nat.mul_div_le _ _
 have hk':j<500*l*(k+1):=Nat.lt_mul_div_succ _ h
 have hkn:k≤n:=by
  apply Nat.le_of_mul_le_mul_left _ h
  rw[mul_comm _ n]
  omega
 have hh:500*l*(n-k)+500*l*k=n*(500*l):=by
  rw[←mul_add,Nat.sub_add_cancel hkn,mul_comm]
 have hu:2*(250*l*(n-k))=500*l*(n-k):=by ring
 exact⟨n-k,k+1,by omega,by omega,by omega,by omega⟩
theorem hOm {x:ℕ} (ha:500*l*a≤252*x)
  (hg:g+j*a≤n*(500*l)*a) (hu:n*(500*l)-j≤500*l*o):
  g≤x*(252*o):=by
 have h:n*(500*l)≤500*l*o+j:=by omega
 have ht:=Nat.mul_le_mul_right a h
 rw[add_mul,mul_right_comm (500*l) o a] at ht
 have hz:=Nat.mul_le_mul_right o ha
 rw[mul_comm 252 x,mul_assoc x] at hz
 omega
/-- Termwise graph lifting. The quotient map can take values in any
commutative ring satisfying the graph equation. -/
theorem hOW {s v:ℕ} (hs:af0 B l s v)
  (ha:500*l*a≤252*B.a) (hw:500*l*w≤252*B.b)
  {U:Type} [CommRing U] (φ:MvPolynomial Y E →+* U)
  (hW:φ (inc E (sep R))*φ (W E)=φ (inc E (num d R)))
  (hf:Section d R a w e (n*(500*l)) F):
  ∃P,(aeX B hs.pos R).lifts P (n+1) ∧
   φ (inc E F)=φ (inc E (sep R))^e*φ P:=by
 have hh:=hf.normal
 clear hf
 induction hh with
 | term i r j o t G ho ht he hv hg hk=>
  obtain⟨p,q,hpq,hr,hj,amP⟩:=pack hs.pos hv
  have hz:abo B.S (B.a*(252*p)) G:=by
   rw[hs.first]
   exact ho.mono (hOm ha (by omega) amP)
  have hy:abo B.T (B.b*(252*p)) G:=by
   rw[hs.second]
   exact ht.mono (hOm hw (by omega) amP)
  refine⟨(inc E G*W E^r)*V R^j,dTm
   (dTn (ady B hs.pos hz hy hr) (hOg B hs.pos hj)) hpq,?_⟩
  rw[←he]
  simp only[V,map_mul,map_pow,←hW,pow_add,mul_pow]
  ring
 | sub _ _ ih iq=>
  obtain⟨P,hp,he⟩:=ih
  obtain⟨Q,hq,he'⟩:=iq
  exact⟨P-Q,hOL hp hq,by rw[map_sub,map_sub,map_sub,he,he',mul_sub]⟩
theorem dPa {s v:ℕ} (hs:af0 B l s v) (hs':161≤ s) (hv:161≤v)
  {U:Type} [CommRing U] (φ:MvPolynomial Y E →+* U)
  (hW:φ (inc E (sep R))*φ (W E)=φ (inc E (num d R)))
  (hf:Section d R (s/2) ((v+1)/2) e n F):
  ∃P,(aeX B hs.pos R).lifts P (n+1) ∧
   φ (inc E (F^(500*l)))=φ (inc E (sep R))^((500*l)*e)*φ P:=by
 have hp:=Section.pow hf (500*l)
 rw[mul_comm (500*l) n] at hp
 refine hOW B hs ?_ ?_ φ hW hp
 · rw[mul_comm 500 l,mul_assoc]
   exact(Nat.mul_le_mul_left l (show 500*(s/2)≤252*s by omega)).trans
    (by rw[mul_left_comm];exact Nat.mul_le_mul_left _ hs.horizontal)
 · rw[mul_comm 500 l,mul_assoc]
   exact(Nat.mul_le_mul_left l (show 500*((v+1)/2)≤252*v by omega)).trans
    (by rw[mul_left_comm];exact Nat.mul_le_mul_left _ hs.vertical)
end aaa.hOc
end
/-! Projection of the regular graph to its four original coordinates.
The fifth coordinate is W = A / D. All comparisons below take place on
the open set D ≠ 0. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.hOc
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable {E:Type} [Field E] {F D A:Poly E} {f:Ext E}
 {P:Ideal (Poly E)} {Q:Ideal (Ext E)} {x:J→E} {n k:ℕ}
theorem hOk {σ:Type} (T:ℕ→MvPolynomial σ E→ Prop)
  (c:∀n a,T n (C a)) (add:∀n p q,T n p→T n q→T n (p+q))
  (step:∀n p i,T n p→T (n+1) (p*MvPolynomial.X i))
  {p:MvPolynomial σ E} (hp:p.totalDegree≤n):T n p:=by
 have mono (m:σ →₀ ℕ) (a:E) (h:m.degree≤n):T n (monomial m a):=by
  clear hp
  induction n generalizing m with
  | zero=>
   have hm:=(Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h)
   rw[hm,monomial_zero']
   exact c _ _
  | succ n ih=>
   by_cases hm:m=0
   · rw[hm,monomial_zero'];exact c _ _
   obtain⟨i,hi⟩:∃i,m i≠0:=by
    by_contra! h'
    exact hm (by ext i;exact h' i)
   let u:=m-Finsupp.single i 1
   have he:m=u+Finsupp.single i 1:=by
    ext j
    by_cases hj:i=j
    · subst j
      simp[u];omega
    simp[u,Finsupp.single_apply,hj]
   rw[he,map_add,Finsupp.degree_single] at h
   rw[he,monomial_add_single,pow_one]
   exact step n _ _ (ih u (by omega))
 have hs (s:Finset (σ →₀ ℕ)) (hh:s⊆p.support):
   T n (∑m∈s,monomial m (p.coeff m)):=by
  induction s using Finset.induction_on with
  | empty=>rw[sum_empty];simpa using c n 0
  | @insert m s hm ih=>
   rw[sum_insert hm]
   exact add n _ _ (mono m _ ((le_totalDegree (hh (mem_insert_self ..))).trans hp))
    (ih fun _ hx=>hh (mem_insert_of_mem hx))
 exact(as_sum p).symm ▸ hs p.support le_rfl
def base (Q:Ideal (Ext E)):Ideal (Poly E):=Ideal.comap (inc E) Q
def inclusion (Q:Ideal (Ext E)):Poly E ⧸ base Q →ₐ[E] Ext E ⧸ Q:=
 Ideal.quotientMapₐ _ (inc E) le_rfl
theorem inclusion_inj (Q:Ideal (Ext E)):Function.Injective (inclusion Q):=by
 intro x y h
 obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective y
 change Ideal.Quotient.mk Q (inc E a)=Ideal.Quotient.mk Q (inc E b) at h
 rw[Ideal.Quotient.eq,←map_sub] at h
 exact Ideal.Quotient.eq.mpr h
def eqn (D A:Poly E):=inc E D*W E-inc E A
def dO1 (D A:Poly E) (x:J→E):Y→E
 | some i=>x i
 | none=>eval x A/eval x D
theorem dOZ (y:Y→E) (F:Poly E):
  eval y (inc E F)=eval (y ∘ some) F:=by
 simp[inc,eval_rename]
theorem dO0 {y:Y→E} (hf:F∈afE (y ∘ some) n):
  inc E F∈afE y n:=by
 have h:Ideal.map (inc E) (afE (y ∘ some) 1)≤afE y 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro G hG
  change inc E G∈afE y 1
  rw[afF,aeval_eq_eval,dOZ,←aeval_eq_eval]
  exact afF.mp hG
 have he:Ideal.map (inc E) (afE (y ∘ some) n)≤afE y n:=by
  rw[anC,anC y,Ideal.map_pow]
  exact Ideal.pow_right_mono h _
 exact he (Ideal.mem_map_of_mem _ hf)
theorem dOY (hp:P.IsPrime) (hs:D∉P) (A:Poly E):
  ∃Q:Ideal (Ext E),Q.IsPrime∧base Q=P∧eqn D A∈Q:=by
 obtain⟨K,inst,φ,rfl⟩:=aot hp
 let v:Y→K:=fun i=>Option.elim i (φ A/φ D) (fun j=>φ (MvPolynomial.X j))
 let ψ:Ext E →+* K:=eval₂Hom (φ.comp MvPolynomial.C) v
 have he:ψ.comp (inc E).toRingHom=φ:=by
  ext
  · simp[ψ,inc]
  · simp[ψ,inc,v,eval₂Hom_X']
 have hf (p:Poly E):ψ (inc E p)=φ p:=DFunLike.congr_fun he p
 refine⟨RingHom.ker ψ,RingHom.ker_isPrime _,?_,?_⟩
 · ext p
   change ψ (inc E p)=0↔φ p=0
   rw[hf]
 change ψ (eqn D A)=0
 have hd:φ D≠0:=hs
 have hw:ψ (W E)=φ A/φ D:=by simp[ψ,v,W,eval₂Hom_X']
 rw[eqn,map_sub,map_mul,hf,hf,hw,mul_div_cancel₀ _ hd,sub_self]
theorem hOp (D A:Poly E) (hd:D.totalDegree+1≤k) (ha:A.totalDegree≤k)
  (hf:f.totalDegree≤n):
  ∃g:Poly E,g.totalDegree≤n*k ∧
   inc E D^n*f-inc E g∈Ideal.span {eqn D A}:=by
 let I:=Ideal.span {eqn D A}
 let φ:=Ideal.Quotient.mk I
 have he:φ (inc E D)*φ (W E)=φ (inc E A):=by
  rw[←map_mul]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
 have ht:∃g:Poly E,g.totalDegree≤n*k ∧
   φ (inc E D)^n*φ f=φ (inc E g):=by
  refine hOk (fun m p=> ∃g:Poly E,g.totalDegree≤ m*k ∧
   φ (inc E D)^m*φ p=φ (inc E g)) ?_ ?_ ?_ hf
  · intro m c
    refine⟨D^m*C c,(totalDegree_mul ..).trans ?_,?_⟩
    · rw[totalDegree_C,add_zero]
      exact(totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (by omega))
    · rw[map_mul (inc E),map_pow (inc E),show inc E (C c)=C c from (inc E).commutes _,
       map_mul φ,map_pow]
  · rintro m p q ⟨g,hg,hp⟩ ⟨g',hg',hq⟩
    exact⟨g+g',(totalDegree_add ..).trans (max_le hg hg'),
     by rw[map_add,mul_add,hp,hq,map_add,map_add]⟩
  · rintro m p i ⟨g,hg,hp⟩
    rw[Nat.succ_mul]
    cases i with
    | none=>
     refine⟨g*A,(totalDegree_mul ..).trans (Nat.add_le_add hg ha),?_⟩
     rw[pow_succ,map_mul,mul_mul_mul_comm,hp,he,map_mul,map_mul]
    | some i=>
     refine⟨g*(D*MvPolynomial.X i),(totalDegree_mul ..).trans
      (Nat.add_le_add hg ((totalDegree_mul ..).trans ?_)),?_⟩
     · rw[totalDegree_X];exact hd
     rw[pow_succ,map_mul,mul_mul_mul_comm,hp,map_mul (inc E),map_mul (inc E)]
     simp only[inc,rename_X,map_mul]
 obtain⟨g,hg,heq⟩:=ht
 refine⟨g,hg,Ideal.Quotient.eq.mp ?_⟩
 rw[map_mul,map_pow]
 exact heq
theorem hOK (he:eqn D A∈Q) (hd:eval x D≠0)
  (hx:x∈zeroLocus E (base Q)):dO1 D A x∈zeroLocus E Q:=by
 let y:=dO1 D A x
 have hi:Ideal.span {eqn D A}≤RingHom.ker (eval y):=by
  rw[Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,eqn,map_sub,map_mul,dOZ,dOZ]
  change eval x D*eval y (MvPolynomial.X none)-eval x A=0
  rw[eval_X]
  change eval x D*(eval x A/eval x D)-eval x A=0
  rw[mul_div_cancel₀ _ hd,sub_self]
 intro p hp
 obtain⟨g,_,hg⟩:=hOp D A (k:=D.totalDegree+1+A.totalDegree)
  (by omega) (by omega) (le_refl p.totalDegree)
 have hh:g∈base Q:=by
  have h:=(Ideal.span_singleton_le_iff_mem _).mpr he hg
  have hh:=Q.sub_mem (Q.mul_mem_left (inc E D^p.totalDegree) hp) h
  rw[sub_sub_cancel] at hh
  exact hh
 have h₀:eval x g=0:=by rw[←aeval_eq_eval];exact hx g hh
 have h:=hi hg
 rw[RingHom.mem_ker,map_sub,map_mul,map_pow,dOZ,dOZ] at h
 rw[aeval_eq_eval]
 change eval x D^p.totalDegree*eval y p-eval x g=0 at h
 rw[h₀,sub_zero] at h
 exact(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hd)
theorem dOX (hp:Q.IsPrime) (he:eqn D A∈Q) (hd:D∉base Q):
  dim (base Q)=dim Q:=by
 refine le_antisymm (natDegree_affineHilbertPolynomial_le_of_injective _ (inclusion_inj Q)) ?_
 let c:=D.totalDegree+1+A.totalDegree
 letI:=hp
 let δ:=Ideal.Quotient.mk Q (inc E D)
 have hδ:δ≠0:=fun h=>hd (show inc E D∈Q from Ideal.Quotient.eq_zero_iff_mem.mp h)
 have hh (n:ℕ):affineHilbertFunction Q n≤affineHilbertFunction (base Q) (n*c):=by
  let U:=quotientDegreeLE Q n
  let T:=quotientDegreeLE (base Q) (n*c)
  let μ:=LinearMap.mulLeft E (δ^n)
  have hi:Function.Injective μ:=fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ hδ) h
  have hs:U.map μ≤T.map (inclusion Q).toLinearMap:=by
   rintro _ ⟨z,hz,rfl⟩
   obtain⟨p,hp',rfl⟩:=mem_quotientDegreeLE.mp hz
   obtain⟨g,hg,h⟩:=hOp D A (k:=c) (by unfold c;omega) (by unfold c;omega) hp'
   refine⟨_,mk_mem_quotientDegreeLE hg,?_⟩
   change Ideal.Quotient.mk Q (inc E g)=δ^n*Ideal.Quotient.mk Q p
   unfold δ
   rw[←map_pow,←map_mul]
   exact(Ideal.Quotient.eq.mpr ((Ideal.span_singleton_le_iff_mem _).mpr he h)).symm
  change finrank E U≤finrank E T
  rw[(Submodule.equivMapOfInjective μ hi U).finrank_eq,
   (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) T).finrank_eq]
  exact Submodule.finrank_mono hs
 let M:=(affineHilbertPolynomial (base Q)).comp (Polynomial.X*Polynomial.C (c:ℚ))
 have ht:Tendsto (fun n:ℕ=>n*c) atTop atTop:=by
  exact tendsto_atTop_mono (f:=fun n:ℕ=>n)
   (fun n=>Nat.le_mul_of_pos_right _ (by unfold c;omega)) tendsto_id
 have hb:∀ᶠ n:ℕ in atTop,(affineHilbertPolynomial Q).eval (n:ℚ)≤M.eval (n:ℚ):=by
  filter_upwards [eventually_eval_affineHilbertPolynomial Q,
   ht.eventually (eventually_eval_affineHilbertPolynomial (base Q))] with n hq hl
  unfold M
  rw[hq,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
   ←Nat.cast_mul,hl]
  exact_mod_cast hh n
 have hn:=(Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg Q) hb).1
 apply hn.trans
 unfold M
 rw[Polynomial.natDegree_comp]
 have hb':(Polynomial.X*Polynomial.C (c:ℚ)).natDegree≤1:=
  (Polynomial.natDegree_mul_le ..).trans (by simp)
 simpa[dim] using Nat.mul_le_mul_left (affineHilbertPolynomial (base Q)).natDegree hb'
section dHa
variable {σ:Type} {U:Ideal (MvPolynomial σ E)} {y:σ→E}
  {H G:MvPolynomial σ E}
theorem hOF (h:eval y H≠0) (n:ℕ):
  ∃F,1-H*F∈afE y (n+1):=by
 let c:=C (σ:=σ) (eval y H)⁻¹
 have h₁:1-H*c∈afE y 1:=by
  rw[afF,aeval_eq_eval,map_sub,map_one,map_mul,eval_C,mul_inv_cancel₀ h,sub_self]
 induction n with
 | zero=>exact⟨c,h₁⟩
 | succ n ih=>
  obtain⟨F,hF⟩:=ih
  refine⟨c+(1-H*c)*F,?_⟩
  rw[show 1-H*(c+(1-H*c)*F)=(1-H*F)*(1-H*c) by ring]
  rw[anC] at hF ⊢
  rw[pow_succ]
  exact Ideal.mul_mem_mul hF h₁
theorem dOS (hh:eval y H≠0) (hu:afE y (n+1)≤U)
  (hf:H*G∈U):G∈U:=by
 obtain⟨F,hF⟩:=hOF hh n
 rw[show G=F*(H*G)+G*(1-H*F) by ring]
 exact U.add_mem (U.mul_mem_left F hf) (U.mul_mem_left G (hu hF))
end dHa
def apF (F:Poly E):Embedding E J Y where
 afH:=aeval (fun i=>Option.elim i F MvPolynomial.X)
 anp:=some
 unit:=by intro i;rw[aeval_X];rfl
theorem hOT (F G:Poly E):(apF F).afH (inc E G)=G:=by
 have he:(apF F).afH.comp (inc E)=AlgHom.id E (Poly E):=by
  ext i
  simp[apF,inc]
 exact DFunLike.congr_fun he G
theorem hOe (hd:eval x D≠0) (A:Poly E) (n:ℕ):
  ∃F:Poly E,(apF F).image x=dO1 D A x∧D*F-A∈afE x (n+1):=by
 obtain⟨g,hg⟩:=hOF hd n
 have he:D*(g*A)-A∈afE x (n+1):=by
  rw[show D*(g*A)-A=(-A)*(1-D*g) by ring]
  exact Ideal.mul_mem_left _ _ hg
 refine⟨g*A,?_,he⟩
 have h₁:D*(g*A)-A∈afE x 1:=by
  rw[anC] at he
  have hl:=Ideal.pow_le_pow_right (I:=afE x 1) (show 1≤n+1 by omega)
  rw[pow_one] at hl
  exact hl he
 rw[afF,aeval_eq_eval,map_sub,map_mul,sub_eq_zero] at h₁
 funext i
 cases i with
 | some i=>exact(apF (g*A)).value x i
 | none=>
  change eval x ((apF (g*A)).afH (MvPolynomial.X none))=eval x A/eval x D
  rw[apF,aeval_X]
  exact(eq_div_iff hd).mpr ((mul_comm _ _).trans h₁)
theorem dO5 (he:eqn D A∈Q) (hd:eval x D≠0) (n:ℕ):
  amX Q (dO1 D A x) n=amX (base Q) x n:=by
 obtain⟨g,hg,hg'⟩:=hOe hd A n
 let B:=apF g
 let U:=base Q⊔afE x (n+1)
 let y:=dO1 D A x
 let L:=Q⊔afE y (n+1)
 have hEq:B.afH (eqn D A)∈afE x (n+1):=by
  unfold B
  rw[eqn,map_sub,map_mul,hOT,hOT]
  change D*aeval (fun i:Y=>Option.elim i g MvPolynomial.X) (MvPolynomial.X none)-A∈_
  rw[aeval_X]
  exact hg'
 have hloc:L=B.pull U:=by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro p hp
    obtain⟨q,_,h⟩:=hOp D A (k:=D.totalDegree+1+A.totalDegree)
     (by omega) (by omega) (le_refl p.totalDegree)
    have hq:q∈base Q:=by
     have hh:=Q.sub_mem (Q.mul_mem_left (inc E D^p.totalDegree) hp)
      ((Ideal.span_singleton_le_iff_mem _).mpr he h)
     rw[sub_sub_cancel] at hh
     exact hh
    have h':B.afH (inc E D^p.totalDegree*p-inc E q)∈U:=by
     have hle:Ideal.span {eqn D A}≤B.pull (afE x (n+1)):=
      (Ideal.span_singleton_le_iff_mem _).mpr hEq
     exact Ideal.mem_sup_right (hle h)
    have hac (f:Poly E):B.afH (inc E f)=f:=hOT g f
    rw[map_sub,map_mul,map_pow,hac,hac] at h'
    have h'':=U.add_mem h' (show q∈U from Ideal.mem_sup_left hq)
    rw[sub_add_cancel] at h''
    exact dOS (H:=D^p.totalDegree) (by rw[map_pow];exact pow_ne_zero _ hd)
     (show afE x (n+1)≤U from le_sup_right) h''
  · change afE y (n+1)≤B.pull U
    rw[show y=B.image x from hg.symm]
    exact(B.anD x _).trans (Ideal.comap_mono le_sup_right)
  intro p hp
  have hi:∀t∈U,inc E t∈L:=by
   intro t ht
   obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp ht
   rw[map_add]
   exact L.add_mem (Ideal.mem_sup_left ha)
    (Ideal.mem_sup_right (dO0 (y:=y) hb))
  have hw:inc E g-W E∈L:=by
   have hm:=hi _ (Ideal.mem_sup_right hg')
   rw[map_sub,map_mul] at hm
   refine dOS (y:=y) (H:=inc E D) (by rw[dOZ];exact hd)
    (show afE y (n+1)≤L from le_sup_right) ?_
   rw[mul_sub]
   have h₀:=L.sub_mem hm (show eqn D A∈L from Ideal.mem_sup_left he)
   rw[eqn,sub_sub_sub_cancel_right] at h₀
   exact h₀
  have hc:inc E (B.afH p)-p∈L:=by
   let π:=Ideal.Quotient.mkₐ E L
   have hh:π.comp ((inc E).comp B.afH)=π:=by
    ext i
    cases i with
    | some i=>
     rw[AlgHom.comp_apply,AlgHom.comp_apply,show B.afH (MvPolynomial.X (some i)) =
      MvPolynomial.X i from B.unit i]
     simp[inc]
    | none=>
     rw[AlgHom.comp_apply,AlgHom.comp_apply]
     change Ideal.Quotient.mk L (inc E (aeval
      (fun i:Y=>Option.elim i g MvPolynomial.X) (MvPolynomial.X none))) =
      Ideal.Quotient.mk L (W E)
     rw[aeval_X]
     exact Ideal.Quotient.eq.mpr hw
   exact Ideal.Quotient.eq.mp (DFunLike.congr_fun hh p)
  have ht:=L.sub_mem (hi (B.afH p) hp) hc
  rw[sub_sub_cancel] at ht
  exact ht
 rw[←B.amY (base Q) x n]
 unfold amX
 rw[B.anh]
 exact congrArg (fun I:Ideal (Ext E)=>finrank E (Ext E ⧸ I)) hloc
end aaa.hOc
end
/-! Filtered rank on the derivative graph. A layer with W exponent k
has the forced factor S^(2*k-m) when k is above m/2. Multiples of D in
this layer reduce to the preceding layer by D W = A. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.hOc
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
section Subspace
variable {E U:Type} [Field E] [CommRing U] [Algebra E U]
def times (x:U) (V:Submodule E U):=V.map (LinearMap.mul E U x)
instance hO4 {x:U} {V:Submodule E U} [FiniteDimensional E V]:
  FiniteDimensional E (times x V):=by unfold times;infer_instance
theorem dP0 [IsDomain U] {x:U} (hx:x≠0) (V:Submodule E U):
  finrank E (times x V)=finrank E V:=
 (Submodule.equivMapOfInjective (LinearMap.mul E U x)
  (fun _ _ h=>mul_left_cancel₀ hx h) V).finrank_eq.symm
theorem dPK [IsDomain U] {D x:U} (hD:D≠0)
  {V M P:Submodule E U} [FiniteDimensional E V] [FiniteDimensional E M]
  (h₁:∀z∈P,D*z∈V) (h₂:∀z∈P,x*(D*z)∈M):
  finrank E (M⊔times x V:Submodule E U)+finrank E P≤finrank E M+finrank E V:=by
 by_cases hx:x=0
 · have h:times x V= ⊥ := by simp[times,hx]
   rw[h,sup_bot_eq]
   have h':times D P≤V:=by rintro _ ⟨z,hz,rfl⟩;exact h₁ z hz
   exact Nat.add_le_add_left ((dP0 hD P).ge.trans (Submodule.finrank_mono h')) _
 have hi:times (x*D) P≤M⊓times x V:=by
  rintro _ ⟨z,hz,rfl⟩
  change x*D*z∈M⊓times x V
  rw[mul_assoc]
  exact⟨h₂ z hz,D*z,h₁ z hz,rfl⟩
 have he:=Submodule.finrank_sup_add_finrank_inf_eq M (times x V)
 have hr:=Submodule.finrank_mono hi
 rw[dP0 (mul_ne_zero hx hD)] at hr
 rw[dP0 hx V] at he
 omega
end Subspace
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {R:boj E} {D A S F:Poly E} {Q:Ideal (Ext E)} {x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t:ℕ} {B:Box J}
abbrev up (Q:Ideal (Ext E)) (F:Poly E):=Ideal.Quotient.mk Q (inc E F)
abbrev pole (Q:Ideal (Ext E)):=Ideal.Quotient.mk Q (W E)
def level (B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (n:ℕ):=
 (B.view (base Q) (B.a*n/(500*l)) (B.b*n/(500*l))).map (inclusion Q).toLinearMap
def H (B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (n:ℕ):=finrank E (level B l Q n)
instance hOI:FiniteDimensional E (level B l Q n):=by unfold level;infer_instance
theorem hOJ:x∈level B l Q n↔
  ∃f∈B.frame E (B.a*n/(500*l)) (B.b*n/(500*l)),up Q f=x:=by
 constructor
 · rintro ⟨u,hu,rfl⟩
   obtain⟨f,hf,rfl⟩:=B.az0.mp hu
   exact⟨f,hf,rfl⟩
 · rintro ⟨f,hf,rfl⟩
   exact⟨_,B.az0.mpr ⟨f,hf,rfl⟩,rfl⟩
theorem hOa:H B l Q n =
  B.size (base Q) (B.a*n/(500*l)) (B.b*n/(500*l)):=
 (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.symm
theorem dQx (hl:0<l) (B:Box J) (Q:Ideal (Ext E)) (n:ℕ):
  H B l Q (n*(500*l))=affineHilbertFunction ((B.aeX E).pull (base Q)) n:=by
 rw[hOa,←mul_assoc B.a n,←mul_assoc B.b n,Nat.mul_div_cancel _ (by omega:0<500*l),
  Nat.mul_div_cancel _ (by omega:0<500*l),B.aAf]
theorem dPV (hm:n≤ m):level B l Q n≤level B l Q m:=
 Submodule.map_mono (B.ah8
  (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm))
  (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)))
theorem dPD (B:Box J) (l:ℕ) (Q:Ideal (Ext E)):Monotone (H B l Q):=
 fun _ _ h=>Submodule.finrank_mono (dPV h)
theorem dPW (hl:0<l) (hx:x∈level B l Q i) (hy:y∈level B l Q j):
  x*y∈level B l Q (i+j):=by
 obtain⟨p,hp,rfl⟩:=hOJ.mp hx
 obtain⟨q,hq,rfl⟩:=hOJ.mp hy
 have hb (b:ℕ):b*i/(500*l)+b*j/(500*l)≤b*(i+j)/(500*l):=by
  rw[Nat.le_div_iff_mul_le (by omega:0<500*l),add_mul,mul_add]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
 exact hOJ.mpr ⟨_,B.azR (hb _) (hb _) (B.azS hp hq),
  by simp only[up,map_mul]⟩
theorem level_one (B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (n:ℕ):
  (1:Ext E ⧸ Q)∈level B l Q n:=
 hOJ.mpr ⟨_,B.az2 E _ _,by simp[up]⟩
theorem dOv (hl:0<l) (hx:x∈level B l Q i) (n:ℕ):
  x^n∈level B l Q (n*i):=by
 induction n with
 | zero=>rw[pow_zero];exact level_one ..
 | succ n ih=>rw[pow_succ,Nat.succ_mul];exact dPW hl ih hx
theorem dOC (hs:af0 B l s v) (ho:abo (fun _=>1) a F)
  (ht:abo Fin.val w F) (ha:500*a≤n*s) (hw:500*w≤n*v):
  up Q F∈level B l Q n:=by
 have hl:0<500*l:=by have:=hs.pos;omega
 refine hOJ.mpr ⟨F,B.azZ.mpr ⟨?_,?_⟩,rfl⟩
 · rw[hs.first]
   apply ho.mono
   rw[Nat.le_div_iff_mul_le hl]
   calc
    _=l*(500*a):=by ring
    _≤l*(n*s):=Nat.mul_le_mul_left _ ha
    _=l*s*n:=by ring
    _≤_:=Nat.mul_le_mul_right _ hs.horizontal
 · rw[hs.second]
   apply ht.mono
   rw[Nat.le_div_iff_mul_le hl]
   calc
    _=l*(500*w):=by ring
    _≤l*(n*v):=Nat.mul_le_mul_left _ hw
    _=l*v*n:=by ring
    _≤_:=Nat.mul_le_mul_right _ hs.vertical
/-- D and A can use the wider allowance 261. S always fits in 252. -/
structure Room (B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (D A S:Poly E):Prop where
 pos:0<l
 nonzero:up Q D≠0
 graph:pole Q*up Q D=up Q A
 den:up Q D∈level B l Q 261
 num:up Q A∈level B l Q 261
 dOt:up Q S∈level B l Q 252
theorem agE (hs:af0 B l s v) (hs':161≤ s) (hv:161≤v)
  (hz:Data R (s/2) ((v+1)/2)) (hd:sep R∉base Q) (he:eqn (sep R) (num d R)∈Q):
  Room B l Q (sep R) (num d R) (last R):=by
 refine⟨hs.pos,fun h=>hd (show inc E (sep R)∈Q from Ideal.Quotient.eq_zero_iff_mem.mp h),?_,?_,?_,?_⟩
 · rw[mul_comm]
   exact(show up Q (sep R)*pole Q=up Q (num d R) by
    unfold up pole
    rw[←map_mul]
    exact Ideal.Quotient.eq.mpr he)
 · exact dOC hs hz.bou.1 hz.bou.2 (by omega) (by omega)
 · exact dOC hs (hz.boI d).1 (hz.boI d).2 (by omega) (by omega)
 · exact dOC hs hz.hOH.1 hz.hOH.2 (by omega) (by omega)
/-- Exponent of S that is present after combining W and V powers. -/
def asW (m k:ℕ):=2*k-m
def width (m k:ℕ):=252*(m-asW m k)
def factor (Q:Ideal (Ext E)) (S:Poly E) (m k:ℕ):=pole Q^k*up Q S^asW m k
def axa (B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (S:Poly E) (m z k:ℕ):=
 times (factor Q S m k) (level B l Q (width m k+261*(z+1)))
def rows (B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (S:Poly E) (m z:ℕ):
  ℕ→ Submodule E (Ext E ⧸ Q)
 | 0=>axa B l Q S m z 0
 | k+1=>rows B l Q S m z k⊔axa B l Q S m z (k+1)
instance aKL:FiniteDimensional E (axa B l Q S m z k):=by unfold axa;infer_instance
instance hOS:FiniteDimensional E (rows B l Q S m z k):=by
 induction k with
 | zero=>rw[rows];infer_instance
 | succ k ih=>rw[rows];infer_instance
theorem hOE (h:i≤k):axa B l Q S m z i≤rows B l Q S m z k:=by
 induction k with
 | zero=>rw[show i=0 by omega,rows]
 | succ k ih=>
  rw[rows]
  rcases eq_or_lt_of_le h with he|he
  · rw[he];exact le_sup_right
  exact(ih (by omega)).trans le_sup_left
theorem Room.reduction (h:Room B l Q D A S) (hk:k+1≤ m)
  (hx:x∈level B l Q (width m (k+1)+261*z)):
  factor Q S m (k+1)*(up Q D*x)∈rows B l Q S m z k:=by
 let j:=asW m (k+1)-asW m k
 have hsum:asW m k+j=asW m (k+1):=by unfold j asW;omega
 have hn:252*j+(261+(width m (k+1)+261*z))≤width m k+261*(z+1):=by
  unfold width j asW
  omega
 have hy:=dPW h.pos (dOv h.pos h.dOt j) (dPW h.pos h.num hx)
 apply hOE (le_refl k)
 refine⟨_,dPV (by rw[mul_comm j];exact hn) hy,?_⟩
 change factor Q S m k*_=_
 rw[factor,factor,←hsum,pow_add,pow_succ,←h.graph]
 ring
theorem Room.bound [Q.IsPrime] (h:Room B l Q D A S) (hk:k≤ m) (z:ℕ):
  finrank E (rows B l Q S m z k) +
    ∑i∈range k,H B l Q (width m (i+1)+261*z) ≤
   H B l Q (252*m+261*(z+1)) + ∑i∈range k,H B l Q (width m (i+1)+261*(z+1)):=by
 induction k with
 | zero=>
  have he:factor Q S m 0=1:=by simp[factor,asW]
  rw[rows,axa,he,dP0 one_ne_zero,
   show width m 0=252*m by unfold width asW;omega]
  simp[H]
 | succ k ih=>
  have step:=dPK (M:=rows B l Q S m z k)
   (V:=level B l Q (width m (k+1)+261*(z+1)))
   (P:=level B l Q (width m (k+1)+261*z)) h.nonzero
   (fun _ hx=>dPV (by omega) (dPW h.pos h.den hx))
   (fun _ hx=>h.reduction hk hx)
  rw[rows,sum_range_succ,sum_range_succ]
  simp only[axa,H] at *
  have hb:=ih (by omega)
  omega
/-- Products of chart slots, before collecting equal powers of W. -/
inductive Cover (B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (S:Poly E) (m:ℕ):
  (Ext E ⧸ Q)→ Prop
 | single (r j:ℕ) (x:Ext E ⧸ Q) (hr:2*r+j≤ m)
   (hx:x∈level B l Q (252*(m-j))):
   Cover B l Q S m (pole Q^r*(up Q S*pole Q)^j*x)
 | add {x y:Ext E ⧸ Q} (hx:Cover B l Q S m x) (hy:Cover B l Q S m y):
   Cover B l Q S m (x+y)
namespace Cover
theorem mul_single (hl:0<l) (hx:Cover B l Q S m x) (hr:2*r+j≤n)
  (hy:y∈level B l Q (252*(n-j))):
  Cover B l Q S (m+n) (x*(pole Q^r*(up Q S*pole Q)^j*y)):=by
 induction hx with
 | single p q u hp hu=>
  have hz:=single (S:=S) (m:=m+n) (p+r) (q+j) (u*y)
   (by omega) (dPV (by omega) (dPW hl hu hy))
  rw[pow_add,pow_add] at hz
  convert hz using 1
  ring
 | add _ _ ih iq=>rw[add_mul];exact ih.add iq
theorem mul (hl:0<l) (hx:Cover B l Q S m x) (hy:Cover B l Q S n y):
  Cover B l Q S (m+n) (x*y):=by
 induction hy with
 | single r j u hr hu=>exact mul_single hl hx hr hu
 | add _ _ ih iq=>rw[mul_add];exact ih.add iq
theorem collect (hl:0<l) (hS:up Q S∈level B l Q 252) (hx:Cover B l Q S m x) (z:ℕ):
  x∈rows B l Q S m z m:=by
 induction hx with
 | single r j u hr hu=>
  let k:=r+j
  have hk:k≤ m:=by unfold k;omega
  have hj:asW m k≤j:=by unfold asW k;omega
  let p:=j-asW m k
  have hj':asW m k+p=j:=by unfold p;omega
  have hv:=dPW hl (dOv hl (show up Q S∈level B l Q 252 from by
   exact hS) p) hu
  have hw:p*252+252*(m-j)≤width m k+261*(z+1):=by unfold width;omega
  apply hOE hk
  refine⟨_,dPV hw hv,?_⟩
  change factor Q S m k*_=_
  rw[factor,show k=r+j from rfl,pow_add,mul_pow]
  have he:up Q S^asW m k*up Q S^p=up Q S^j:=by rw[←pow_add,hj']
  rw[←he]
  ring
 | add _ _ ih iq=>exact Submodule.add_mem _ ih iq
theorem anp (hl:0<l) (i:hOd B l):
  Cover B l Q (last R) (500*l) (Ideal.Quotient.mk Q ((aeX B hl R).afH (MvPolynomial.X i))):=by
 have he:(aeX B hl R).afH (MvPolynomial.X i)=afH B l R i:=aeval_X ..
 rw[he]
 cases i with
 | inr j=>
  have h:=single (S:=last R) (m:=500*l) 0 j.val 1 (by omega)
   (level_one B l Q (252*(500*l-j.val)))
  simpa[afH,V,up,pole] using h
 | inl z=>
  obtain⟨p,i⟩:=z
  have hm:monomial p.val 1∈B.frame E (B.a*252) (B.b*252):=by
   rw[Box.frame,mem_restrictSupport_iff]
   rw[support_monomial,ite_eq_right one_ne_zero,Finset.coe_singleton,Set.singleton_subset_iff]
   exact p.property
  have hz:up Q (monomial p.val 1)∈level B l Q (252*(500*l-0)):=by
   apply hOJ.mpr
   rw[Nat.sub_zero,←mul_assoc B.a 252,←mul_assoc B.b 252,Nat.mul_div_cancel _ (by omega:0<500*l),
    Nat.mul_div_cancel _ (by omega:0<500*l)]
   exact⟨_,hm,rfl⟩
  have h:=single (S:=last R) (m:=500*l) i.val 0 _ (by omega) hz
  simpa[afH,up,pole,mul_comm] using h
theorem polynomial (hl:0<l) {p:MvPolynomial (hOd B l) E} (hp:p.totalDegree≤n):
  Cover B l Q (last R) (n*(500*l)) (Ideal.Quotient.mk Q ((aeX B hl R).afH p)):=by
 refine hOk (fun k f=>
  Cover B l Q (last R) (k*(500*l)) (Ideal.Quotient.mk Q ((aeX B hl R).afH f))) ?_ ?_ ?_ hp
 · intro k c
   have hh:up Q (C c)∈level B l Q (252*(k*(500*l)-0)):=by
    exact hOJ.mpr ⟨_,B.azZ.mpr ⟨(abo.const c).mono (Nat.zero_le _),
     (abo.const c).mono (Nat.zero_le _)⟩,rfl⟩
   have h:=single (S:=last R) (m:=k*(500*l)) 0 0 _ (by omega) hh
   rw[show(aeX B hl R).afH (C c)=C c from (aeX B hl R).afH.commutes c]
   simpa[up,inc] using h
 · intro k p q hp hq
   rw[map_add,map_add]
   exact hp.add hq
 · intro k p i hp
   rw[map_mul,map_mul,Nat.succ_mul]
   exact mul hl hp (anp hl i)
end Cover
def dPI (hl:0<l) (R:boj E) (Q:Ideal (Ext E)) (n:ℕ):=
 (quotientDegreeLE ((aeX B hl R).pull Q) n).map ((aeX B hl R).factor Q).toLinearMap
instance hOu {hl:0<l}:
  FiniteDimensional E (dPI (B:=B) hl R Q n):=by unfold dPI;infer_instance
def dPG (B:Box J) (hl:0<l) (R:boj E) (Q:Ideal (Ext E)) (n:ℕ):=
 affineHilbertFunction ((aeX B hl R).pull Q) n
theorem dPH (hl:0<l) (R:boj E) (Q:Ideal (Ext E)) (n:ℕ):
  dPG B hl R Q n=finrank E (dPI (B:=B) hl R Q n):=
 (Submodule.equivMapOfInjective ((aeX B hl R).factor Q).toLinearMap
  ((aeX B hl R).amF Q).1 _).finrank_eq
theorem hOn (hl:0<l) (B:Box J) (R:boj E) (Q:Ideal (Ext E)) (n:ℕ):
  affineHilbertFunction ((B.aeX E).pull (base Q)) (252*n)≤dPG B hl R Q n:=by
 rw[←B.aAf,dPH]
 have hle:(B.view (base Q) (B.a*(252*n)) (B.b*(252*n))).map
   (inclusion Q).toLinearMap≤dPI (B:=B) hl R Q n:=by
  rintro _ ⟨x,hx,rfl⟩
  obtain⟨p,hp,rfl⟩:=B.az0.mp hx
  obtain⟨hp₁,hp₂⟩:=B.azZ.mp hp
  obtain⟨g,hg,he⟩:=ady B (R:=R) hl hp₁ hp₂ (r:=0) (by omega)
  rw[pow_zero,mul_one] at he
  refine⟨_,mk_mem_quotientDegreeLE hg,?_⟩
  change Ideal.Quotient.mk Q ((aeX B hl R).afH g)=Ideal.Quotient.mk Q (inc E p)
  rw[he]
 exact(Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.trans_le
  (Submodule.finrank_mono hle)
theorem Room.raw [Q.IsPrime] (h:Room B l Q D A (last R)) (n z:ℕ):
  dPG B h.pos R Q n + ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+261*z) ≤
   H B l Q (252*(n*(500*l))+261*(z+1)) +
   ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+261*(z+1)):=by
 have hle:dPI (B:=B) h.pos R Q n≤rows B l Q (last R) (n*(500*l)) z (n*(500*l)):=by
  rintro _ ⟨u,hu,rfl⟩
  obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hu
  exact Cover.collect h.pos h.dOt (Cover.polynomial h.pos hp) z
 rw[dPH]
 exact(Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans (h.bound le_rfl z)
theorem Room.telescope [Q.IsPrime] (h:Room B l Q D A (last R)) (n z:ℕ):
  z*dPG B h.pos R Q n + ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)) ≤
   z*H B l Q (252*(n*(500*l))+261*z) +
   ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+261*z):=by
 induction z with
 | zero=>simp
 | succ z ih=>
  have hm:=Nat.mul_le_mul_left z (dPD B l Q
   (show 252*(n*(500*l))+261*z≤252*(n*(500*l))+261*(z+1) by omega))
  have hs:=h.raw n z
  rw[Nat.succ_mul z,Nat.succ_mul z]
  omega
end aaa.hOc
end
/-! A common shift of all layers makes the lost ranks telescope before
we round to the original chart. This removes the need to control any
quasipolynomial of the fractional degree. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.hOc
open MvPolynomial Finset Filter Module abk.Geometry
open scoped Classical
section Estimates
open Polynomial
variable {P:Polynomial ℚ}
theorem dON (h:P.natDegree≤2) (x:ℚ):
  P.eval x=P.coeff 2*x^2+P.coeff 1*x+P.coeff 0:=by
 rw[Polynomial.eval_eq_sum_range' (show P.natDegree<3 by omega)]
 simp[sum_range_succ]
 ring
theorem hOl (h:P.natDegree≤1) (x:ℚ):
  P.eval x=P.coeff 1*x+P.coeff 0:=by
 rw[Polynomial.eval_eq_sum_range' (show P.natDegree<2 by omega)]
 simp[sum_range_succ]
 ring
theorem dOM (h:P.natDegree≤2) {a b c:ℚ}
  (he:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)≤a*(n:ℚ)^2+b*n+c):
  P.coeff 2≤a:=by
 let M:=Polynomial.monomial 2 a+Polynomial.monomial 1 b+Polynomial.C c
 have hm:M.natDegree≤2:=by
  refine(Polynomial.natDegree_add_le ..).trans (max_le ?_ (by simp))
  exact(Polynomial.natDegree_add_le ..).trans
   (max_le (Polynomial.natDegree_monomial_le _) ((Polynomial.natDegree_monomial_le _).trans Dp))
 have hh:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)≤M.eval (n:ℚ):=by
  simpa only[M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
 have ht:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le h hm hh
 simpa[M,Polynomial.coeff_monomial] using ht
theorem hOi (h:P.natDegree≤1) {a b:ℚ}
  (he:∀ᶠ n:ℕ in atTop,a*(n:ℚ)+b≤P.eval (n:ℚ)):
  a≤P.coeff 1:=by
 let M:=Polynomial.monomial 1 a+Polynomial.C b
 have hm:M.natDegree≤1:=
  (Polynomial.natDegree_add_le ..).trans (max_le (Polynomial.natDegree_monomial_le _) (by simp))
 have hh:∀ᶠ n:ℕ in atTop,M.eval (n:ℚ)≤P.eval (n:ℚ):=by
  simpa only[M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
 have ht:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm h hh
 simpa[M,Polynomial.coeff_monomial] using ht
theorem hOP (n:ℕ):
  (∑i∈range n,((n:ℚ)-i-1))=n*(n-1:ℚ)/2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,Nat.cast_succ]
  have hh: ∑i∈range n,((n:ℚ)+1-i-1) =
    ∑i∈range n,(((n:ℚ)-i-1)+1):=by
   exact sum_congr rfl fun i _=>by ring
  rw[hh,sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul]
  ring
theorem area (n:ℕ):
  (∑i∈range (n+n),(width (n+n) (i+1):ℚ))≤252*3*((n+n:ℕ):ℚ)^2/4:=by
 rw[sum_range_add]
 have hf:(∑i∈range n,(width (n+n) (i+1):ℚ))=n*(252*(n+n:ℚ)):=by
  have hh (i:ℕ) (hi:i∈range n):width (n+n) (i+1)=252*(n+n):=by
   have:=mem_range.mp hi
   unfold width asW
   omega
  rw[sum_congr rfl (fun i hi=>Nat.cast_inj (R:=ℚ) |>.mpr (hh i hi)),sum_const,card_range,nsmul_eq_mul]
  push_cast
  rfl
 have ht:(∑i∈range n,(width (n+n) (n+i+1):ℚ)) =
   504*(∑i∈range n,((n:ℚ)-i-1)):=by
  rw[mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have he:=mem_range.mp hi
  have hh:width (n+n) (n+i+1)=504*(n-(i+1)):=by unfold width asW;omega
  rw[hh,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  ring
 rw[hf,ht,hOP]
 push_cast
 linarith [Nat.cast_nonneg (α:=ℚ) n]
/-- Bound the error of one long difference. Only finitely many initial
values can be off the Hilbert polynomial. -/
theorem difference {f:ℕ→ℕ} (hm:Monotone f) (hp:P.natDegree≤2)
  (he:∀ᶠ n:ℕ in atTop,P.eval (n:ℚ)=(f n:ℚ)):
  ∃d:ℚ, ∀n:ℕ,(f (n+26101):ℚ)≤(f n:ℚ)+2*P.coeff 2*26101*n+d:=by
 obtain⟨k,hk⟩:=eventually_atTop.1 he
 let D:=fun n:ℕ=>(f (n+26101):ℚ)-f n-2*P.coeff 2*26101*n
 let u:=P.coeff 2*26101^2+P.coeff 1*26101
 refine⟨max u (∑i∈range k, |D i|),fun n=> ?_⟩
 by_cases h:n<k
 · have hh: |D n| ≤ ∑i∈range k, |D i| :=
    single_le_sum (f:=fun i=> |D i|) (fun _ _=>abs_nonneg _) (mem_range.mpr h)
   have hx:=(le_abs_self (D n)).trans (hh.trans (le_max_right u _))
   unfold D at hx ⊢
   linarith only[hx]
 have h₁:=hk n (by omega)
 have h₂:=hk (n+26101) (by omega)
 rw[←h₁,←h₂,dON hp,dON hp]
 push_cast
 have hh:=le_max_left u (∑i∈range k, |D i|)
 unfold u at hh ⊢
 linarith only[hh]
end Estimates
local notation "J" => Fin 4
local notation "Y" => Option J
variable {E:Type} [Field E] {Q:Ideal (MvPolynomial Y E)}
 {R:boj E} {D A:MvPolynomial J E} {B:Box J} {l:ℕ}
theorem dQy (hl:0<l) (hd:dim (base Q)=2) (B:Box J):
  ∃d:ℚ, ∀t:ℕ,(H B l Q (t+261*(100*(500*l))):ℚ) ≤
   H B l Q t+(2*coeff (B.aeX E) (base Q) 2*26101/(500*l:ℚ))*t+d:=by
 let P:=(B.aeX E).pull (base Q)
 have hm:Monotone (affineHilbertFunction P):=by
  intro i j h
  unfold P
  rw[←dQx hl,←dQx hl]
  exact dPD B l Q (Nat.mul_le_mul_right _ h)
 have hp:dim P=2:=((B.aeX E).dimension (base Q)).trans hd
 obtain⟨d,h⟩:=difference hm hp.le (eventually_eval_affineHilbertPolynomial P)
 refine⟨d,fun t=> ?_⟩
 let n:=t/(500*l)
 have h₁:n*(500*l)≤t:=Nat.div_mul_le_self ..
 have h₂:t<(n+1)*(500*l):=by
  rw[mul_comm]
  exact Nat.lt_mul_div_succ _ (by omega)
 have hu:=dPD B l Q
  (show t+261*(100*(500*l))≤(n+26101)*(500*l) by
   rw[add_mul] at h₂ ⊢
   omega)
 have hv:=dPD B l Q h₁
 rw[dQx hl] at hu hv
 let c:=coeff (B.aeX E) (base Q) 2
 have hc:0≤c:=amq hd.le
 have ht:(n:ℚ)≤t/(500*l:ℚ):=by
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast h₁
 have hz:=mul_le_mul_of_nonneg_left ht (show 0≤2*c*26101 by positivity)
 rw[←mul_div_assoc,mul_comm (2*c*26101) (t:ℚ),mul_div_assoc,mul_comm (t:ℚ)] at hz
 exact(Nat.cast_le.mpr hu).trans ((h n).trans
  (add_le_add (add_le_add (Nat.cast_le.mpr hv) hz) le_rfl))
theorem dIs {N m n:ℕ} (hN:0<N) (hm:m=n*N)
  (h2:∃z,m=z+z) {c d b u f:ℚ} (hc:0≤c)
  (hs:(100*N:ℚ)*f ≤
   (100*N:ℚ)*(c*(252*n+26100:ℚ)^2+b*(252*n+26100:ℚ)+u) +
   (2*c*26101/N)*(∑i∈range m,(width m (i+1):ℚ))+m*d):
  f≤(162200*c)*(n:ℚ)^2 +
    (2*c*252*26100+b*252+d/100)*(n:ℚ) +
    (c*26100^2+b*26100+u):=by
 have hw:(∑i∈range m,(width m (i+1):ℚ))≤252*3*(m:ℚ)^2/4:=by
  obtain⟨z,hz⟩:=h2
  rw[hz]
  exact area z
 have ht:=mul_le_mul_of_nonneg_left hw (show 0≤2*c*26101/(N:ℚ) by positivity)
 apply le_of_mul_le_mul_left _ (by positivity:0<(100*N:ℚ))
 refine hs.trans ?_
 refine(add_le_add (add_le_add le_rfl ht) le_rfl).trans ?_
 rw[hm,Nat.cast_mul]
 have he:(2*c*26101/N)*(252*3*((n:ℚ)*N)^2/4) =
   2*c*26101*252*3*(n:ℚ)^2*N/4:=by
  field_simp
 <;>ring
 rw[he]
 linarith only[show 0≤c*(n:ℚ)^2*N by positivity]
theorem Room.bfK [Q.IsPrime] (h:Room B l Q D A (last R))
  (hd:dim (base Q)=2):
  ∃a b:ℚ, ∀ᶠ n:ℕ in atTop,(dPG B h.pos R Q n:ℚ) ≤
   (162200*coeff (B.aeX E) (base Q) 2)*(n:ℚ)^2+a*n+b:=by
 let N:=500*l
 let T:=100*N
 let p:=affineHilbertPolynomial ((B.aeX E).pull (base Q))
 let c:=coeff (B.aeX E) (base Q) 2
 have hc:0≤c:=amq hd.le
 have hp:p.natDegree≤2:=((B.aeX E).dimension _).trans_le hd.le
 have hl:=h.pos
 have hN:0<N:=by unfold N;omega
 obtain⟨d,hf⟩:=dQy h.pos hd B
 refine⟨2*c*252*26100+p.coeff 1*252+d/100,
  c*26100^2+p.coeff 1*26100+p.coeff 0,?_⟩
 obtain⟨r,hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial
  ((B.aeX E).pull (base Q)))
 filter_upwards [eventually_ge_atTop r] with n hn
 let m:=n*N
 have hm:∃z,m=z+z:=⟨n*(250*l),by unfold m N;ring⟩
 refine dIs (N:=N) (m:=m) hN rfl hm hc ?_
 have ht:=h.telescope n T
 have hv:(H B l Q (252*m+261*T):ℚ) =
   c*(252*n+26100:ℚ)^2+p.coeff 1*(252*n+26100:ℚ)+p.coeff 0:=by
  rw[show 252*m+261*T=(252*n+26100)*(500*l) by unfold m T N;ring,dQx h.pos,
    ←hr _ (show r≤252*n+26100 by omega)]
  rw[dON hp]
  push_cast
  rfl
 have hsum:(∑i∈range m,(H B l Q (width m (i+1)+261*T):ℚ)) ≤
   ∑i∈range m,((H B l Q (width m (i+1)):ℚ) +
    (2*c*26101/(N:ℚ))*(width m (i+1):ℚ)+d):=by
  refine sum_le_sum fun i hi=> ?_
  have h':=hf (width m (i+1))
  simpa only[T,N,Nat.cast_mul,Nat.cast_ofNat] using h'
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
 have ht':(T:ℚ)*dPG B h.pos R Q n+(∑i∈range m,(H B l Q (width m (i+1)):ℚ)) ≤
   T*(H B l Q (252*m+261*T):ℚ) +
   ∑i∈range m,(H B l Q (width m (i+1)+261*T):ℚ):=by
  exact_mod_cast ht
 rw[hv] at ht'
 rw[show(100:ℚ)*N=T by unfold T;push_cast;rfl]
 linarith only[ht',hsum]
theorem Room.upper [Q.IsPrime] (h:Room B l Q D A (last R))
  (hd:dim (base Q)=2) (hq:dim Q=2):
  coeff (aeX B h.pos R) Q 2≤162200*coeff (B.aeX E) (base Q) 2:=by
 obtain⟨a,b,he⟩:=h.bfK hd
 let I:=(aeX B h.pos R).pull Q
 have hi:(affineHilbertPolynomial I).natDegree≤2:=
  ((aeX B h.pos R).dimension Q).trans_le hq.le
 apply dOM hi (b:=a) (c:=b)
 filter_upwards [he,eventually_eval_affineHilbertPolynomial I] with n hn hl
 rw[hl]
 exact hn
theorem lower (hl:0<l) (B:Box J) (R:boj E)
  (hd:dim (base Q)=1) (hq:dim Q=1):
  251*coeff (B.aeX E) (base Q) 1≤coeff (aeX B hl R) Q 1:=by
 let I:=(aeX B hl R).pull Q
 let P:=(B.aeX E).pull (base Q)
 have hi:(affineHilbertPolynomial I).natDegree≤1:=
  ((aeX B hl R).dimension Q).trans_le hq.le
 have hp:(affineHilbertPolynomial P).natDegree≤1:=
  ((B.aeX E).dimension _).trans_le hd.le
 refine le_trans (mul_le_mul_of_nonneg_right (by norm_num:(251:ℚ)≤252)
  (amq (B:=B.aeX E) hd.le)) ?_
 apply hOi hi (b:=(affineHilbertPolynomial P).coeff 0)
 obtain⟨r,hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial P)
 filter_upwards [eventually_ge_atTop r,eventually_eval_affineHilbertPolynomial I] with n hn he
 have ht:=hr (252*n) (by omega)
 rw[hOl hp] at ht
 push_cast at ht
 rw[he]
 have hu:(affineHilbertFunction P (252*n):ℚ)≤affineHilbertFunction I n:=
  Nat.cast_le.mpr (hOn hl B R Q n)
 change 252*(affineHilbertPolynomial P).coeff 1*n+(affineHilbertPolynomial P).coeff 0≤_
 linarith only[ht,hu]
end aaa.hOc
end
/-!
The graph of the fourth derivative gives a second chart on each regular
surface. This file works in the original chart. A graph cut that exceeds
its budget supplies a curve with half the graph threshold in this chart
and a string of vanishing derivatives of the shifted determinant. These are
the only two inputs needed from the graph in the curve argument.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E} {s v l r:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord} {j:K→ Coord→E} {T:Finset K}
theorem hOD {a b:ℚ} {m:ℕ}
  (ha:0<a) (ha':a≤1921000) (hm:a≤251*m)
  (hb:40000≤b) (hb':b≤5000*a):
  ∃n c k j:ℕ,2*n≤k*161∧k+j≤39000∧j≤33630∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/20∧(n:ℚ)*b+1<19*c*(n:ℚ)^2/40):=by
 by_cases hhi:1200*a≤b
 · refine⟨2935000,min m 146750,36500,2450,by decide,by decide,by decide,
    min_le_left _ _,by omega,?_,?_⟩
   · push_cast;linarith
   right
   refine⟨by omega,?_⟩
   rcases le_total m 146750 with h|h
   · rw[min_eq_left h];push_cast;linarith
   rw[min_eq_right h];push_cast;linarith
 by_cases hmid:550*a≤b
 · refine⟨640000,min m 32000,14000,1200,by decide,by decide,by decide,
    min_le_left _ _,by omega,?_,?_⟩
   · push_cast;linarith
   right
   refine⟨by omega,?_⟩
   rcases le_total m 32000 with h|h
   · rw[min_eq_left h];push_cast;linarith
   rw[min_eq_right h];push_cast;linarith
 let t:=min 108000 ⌊8400*b/a⌋₊
 have ht:t≤108000:=min_le_left _ _
 have hta:(t:ℚ)*a≤8400*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith);positivity)))
 have hlo:174≤(t:ℚ):=by
  have hh:(174:ℚ)≤8400*b/a:=(le_div_iff₀ ha).mpr (by linarith)
  exact_mod_cast (le_min (by decide:174≤108000) (Nat.le_floor hh))
 have hm':3*b+3<4*(t:ℚ)*m∧3*b+3<4*(t:ℚ)*t:=by
  have hx:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
  rcases le_total 108000 ⌊8400*b/a⌋₊ with hh|hh
  · have he:(t:ℚ)=108000:=by rw[show t=108000 from min_eq_left hh];norm_num
    rw[he] at hx ⊢
    constructor<;>linarith
  have hh':=(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (8400*b/a))
  rw[show ⌊8400*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
  have hta':=mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
  have ht':=mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
  constructor<;>linarith
 refine⟨4*t,min m t,5370,33630,by omega,by decide,by decide,min_le_left _ _,by omega,?_,?_⟩
 · push_cast;linarith
 left
 have hc:3*b+3<4*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 rw[Nat.cast_mul,Nat.cast_ofNat]
 linarith only[hlo,mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)]
theorem hOB [CharP E 2130706433] [Infinite E] (h:Trace B P T j l s v r)
  (hc:avf B D T j s v) (hi:I.IsPrime) (hd:dim I=2)
  (hip:I≤P) (ht:Tangent D I) (hr:Prime R) (hm:R∈I)
  (hr':pderiv 3 R≠0) (h₀:R.totalDegree≤251)
  (hh:H∈I) (hh':pderiv 3 H∉I)
  (ha:affineDegree I≤1921000)
  (hz:40000≤affineDegree P) (hx:affineDegree P≤5000*affineDegree I)
  (hs:161≤ s) (hv:161≤v) (hf:39000≤r):Tangent D P:=by
 have he:=Projection.aoV hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.apw hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤251*p.totalDegree:=by
  apply(bpu hd hr hm (Projection.independent hp₁ (Projection.apj _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  hOD (affineDegree_pos hi.ne_top) ha hbound hz hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.agd
  exact agq h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=dQs h.prime h.dim_eq (h.agI z hz) n
 have abw:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (hOX hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (hOU hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at abw
 norm_num[Nat.factorial] at abw
 rw[←hp'] at abw
 have hrank:=((Nat.cast_le.mpr (Projection.aoU P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt abw
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=hOZ hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have ad3:af2 B s v L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*v:=hn.trans (Nat.mul_le_mul_left k hv)
  constructor
  · rw[h.boX.first]
    exact abo.acJ (by omega)
  rw[h.boX.second]
  have hcap:abo (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   agO (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*v by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change abo Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact abo.const _
  intro i
  change abo Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact abo.var _
 have hc':af1 D P j₁ L:=h.agJ ad3 (t:=1) Dp (by omega)
  (fun z hz=>afF.mpr (h.agI z hz L hg)) hc.afs hc.deriv
 apply dQq hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'
end aaa.Trace
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Trace
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P:Ideal (MvPolynomial Coord E)}
 {F G:MvPolynomial Coord E} {s v l r:ℕ} {i:Coord} {w:Set Coord}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord} {j:K→ Coord→E} {T:Finset K}
theorem hOC [CharP E 2130706433] (h:Trace B P T j l s v r)
  (hc:avf B D T j s v) (hz:affineDegree P≤40000)
  (hs:161≤ s) (hv:161≤v) (hf:39000≤r) (hl:l≤r)
  (hj:Set.InjOn (fun z=>j z 0) (T:Set K)):Tangent D P:=by
 have hmany:1<T.card:=by
  by_contra! h'
  apply h.agd
  have he:1≤(r:ℚ)/l:=by
   rw[le_div_iff₀ (by exact_mod_cast h.boX.pos),one_mul]
   exact_mod_cast hl
  exact agq h.dim_eq ((show(T.card:ℚ)≤1 by exact_mod_cast h').trans he)
 obtain⟨x,hx,y,hy,hne⟩:=Finset.one_lt_card.mp hmany
 have hm:j x 0≠j y 0:=fun he=>hne (hj hx hy he)
 have hu:∀w:Finset Coord, ∀g∈supported E (insert 0 (w:Set Coord)),g∈P→D g∈P:=by
  intro w
  induction w using Finset.induction_on with
  | empty=>
   intro g hg hgp
   rw[Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord)={0} by ext;simp] at hg
   rw[dP5 h.prime (h.agI _ hx) (h.agI _ hy) hm hg hgp,map_zero]
   exact Ideal.zero_mem _
  | @insert i w hi ih=>
   rw[coe_insert,Set.insert_comm]
   by_cases hed:i=0
   · subst i
     simpa using ih
   let u:=insert (0:Coord) (w:Set Coord)
   have hw₀:(0:Coord)∈u:=Set.mem_insert _ _
   have hi':i∉u:=by simp[u,hi,hed]
   obtain⟨g,hg,hwg,hg₀,hdg⟩:=dQl h.prime h.dim_eq (h.agI _ hx) hz hed
   obtain⟨f,hf',hfw,hfd,hfp⟩:=
    dQn h.prime (h.agI _ hx) (h.agI _ hy) hm hwg hg hg₀ hdg
   have hd:=h.avw hc hf' (k:=2640) (n:=2) (by omega) (by omega) (by omega)
   have hh:f∈supported E (insert i u):=
    supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
   exact dQi h.prime ih hi' hh hf' hfp (hd 1 Dp)
 intro g hg
 exact hu univ g (mem_supported.mpr (by simp)) hg
end aaa.Trace
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
  {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord} {f:Family} {b:f.Basis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:aeQ} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
variable {U V:MvPolynomial Coord E}
theorem Trace.hOw [CharP E 2130706433] (h:Trace B₀ D T j₀ l s v₀ 39000)
  {i:Coord} (hjet:afR f ι u d j₀ T i n) (h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hr:r.Valid b.d) (hn:2*r.x≤n) (hmax:r.agK≤75359)
  (hs:161≤ s) (hv:161≤v₀) (hs':s≤395) (hl:l≤34000)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤1921000) (hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤251)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hcheck:M.check d b ι u n r.x∉G)
  (hstill:af1 (M.differential d) D (5954*(r.x-18836)) (M.check d b ι u n r.x)):
  M.check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 let H:=M.check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.aay
 change b.d≤18836 at hb
 have h':b.d≤r.x:=by omega
 have hfee:af2 B₀ s v₀ H (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hc:=aeH.aga h₁ h₂ hreg
 have hc':=hr.af7.1
 change r.wt b.d<r.agK*(r.x-18836) at hc'
 generalize hδ:(18836:ℕ)=δ at hc' hb hstill
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega
 have hlen:5954*t<2130706433:=by unfold t;omega
 have hw:r.wt b.d≤75359*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 refine⟨by simpa using hstill 0 (by omega),?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.hOC hc hz hs hv Dp (by omega) hjet.values
 by_cases hmid:affineDegree D≤5000*affineDegree G
 · exact h.hOB hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hmid hs hv Dp
 refine dQq hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have ad3:H.totalDegree≤5954*t*5000:=by
  have hh:=hfee.first
  rw[h.boX.first] at hh
  exact(acP hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
 calc
  _≤((5954*t*5000:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ad3) (affineDegree_nonneg _)
  _=((5954*t:ℕ):ℚ)*(5000*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
  {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord} {f:Family} {b:f.Basis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:aeQ} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
theorem Trace.hOq (h:Trace B₀ D T j₀ l s v₀ 39000)
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlaw:R∈D) (hsep:pderiv 3 R∉D)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hsp:(agF d R).Small B₀.T 213)
  (htan:Tangent ((agF d R).differential d) D)
  (hsing:(agF d R).check d b ι (ν Polynomial.X) n r.x∈D)
  (haux:∃S∈D,active S 2∧ ∀z∈T,eval (j₀ z) (pderiv 2 S)≠0)
  (hι:ι=(afd E).comp κ₀) (hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:0<v₀) (hl:l≤34000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:Trace.Cut k D ((agF d R).differential d) ((agF d R).check d b ι (ν Polynomial.X) n r.x) 0):
  False:=by
 have hl':=h.boX.pos
 obtain⟨F,inst,φ,rfl,hh⟩:=agh D h.prime
 have hD:φ (agF d R).D≠0:=by
  have h₀:φ (pderiv 3 R)≠0:=hsep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh htan hD (by rw[aaa.agH,map_mul])
 have hm:∀a,φ (MvPolynomial.X 0)≠af4 φ a:=by
  intro a ha'
  have hx:MvPolynomial.X 0-C a∈RingHom.ker φ:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr ha'
  have he (z:K) (hz:z∈T):j₀ z 0=a:=by
   have h':=h.agI z hz _ hx
   rwa[aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
  have ht:T.card≤1:=card_le_one.mpr fun z hz y hy=>hjet.values hz hy
   ((he z hz).trans (he y hy).symm)
  refine h.agd (agq h.dim_eq ?_)
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast (show T.card*l≤39000 from
   (Nat.mul_le_mul_right l ht).trans (by omega))
 obtain⟨hd',hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=b) hjet.constant hjet.unit
  hjet.char hjet.ae6 hm (by omega:b.d<r.x) (by omega:2*r.x≤n)
  (RingHom.mem_ker.mp hsing)
 let g:afV φ b ι (ν Polynomial.X) (agF d R) d n r.x:=
  ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase hjet rfl hreg hs h.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 1 (4*L):=by
  refine g.hOO hbase hι hd hjet.ae6 hchar hr hn hn' hsp
   (fun i hi'=>by rw[hi];omega) (by decide:0<213) hlaw hR hcut h.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 1 t:=by
  obtain⟨S,hS,hA,hV⟩:=haux
  refine Trace.dQo h.prime h.dim_eq (h.agI z hz) hlaw ?_ hS hA (hV z hz)
  have hi':=(hreg z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm':=hg.mass h.prime h.dim_eq Dp he hu
  (b:=45*L) (by
   norm_num[Nat.factorial]
   linarith only[hp])
 apply h.agd
 refine af5 hm' (fun _=>le_rfl) ?_
 obtain⟨w,hw⟩:=h3
 have hw':0<w:=by omega
 have hbase':L*(w:ℚ)^1≤coeff (B₀.aeX E) (RingHom.ker φ) 1:=by
  apply Box.agk hw' _ _ h.dim_eq
  · exact fun i=>(Nat.mul_le_mul_right _ (show w≤l*v₀ from
     (show w≤l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
  intro i
  rw[hi,mul_comm]
  refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
  rw[←hw]
  exact(Nat.le_mul_of_pos_right l hv).trans hb
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
 rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
 push_cast
 linarith only[show 0<L*(w:ℚ) by positivity]
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
  {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord} {f:Family} {b:f.Basis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:aeQ} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
variable {U V:MvPolynomial Coord E}
variable {L:MvPolynomial Coord E}
theorem Trace.hOo [CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀) (hι:ι=(afd E).comp κ₀) (hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hmax:r.agK≤75359) (hl:l≤34000) (h3:3∣l) (ha:l*v₀≤B₀.a)
  (hs:161≤ s) (hv:161≤v₀) (hs':s≤395)
  (hp:G.IsPrime) (hd:dim G=2) (hgd:affineDegree G≤1921000)
  {M:aeH E Coord} (h₀:M.value=0)
  (ht:Tangent (M.differential d) G)
  (h₁:M.Small B₀.S s) (h₂:M.Small B₀.T v₀)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hM:Normal d M) (hcros:Parallel d G M (agF d R))
  (hsp:(agF d R).Small B₀.T 213)
  (hreg:∀z∈T,(agF d R).Regular d (j₀ z))
  (hU:Prime U) (hU':U∈G) (hU'':pderiv 3 U≠0) (hdeg:U.totalDegree≤251)
  (hR:R∈G) (hR':pderiv 3 R∉G)
  (hV:V∉Ideal.span {U}) (hV':V∈G)
  (hRk:aeU k R) (hUk:aeU k U) (hVk:aeU k V)
  (hL:∀z∈T,eval (j₀ z) L≠0)
  (haux:∃S∈G,active S 2∧ ∀x,eval x L≠0→eval x (pderiv 2 S)≠0)
  (hsep:∀J:Ideal (MvPolynomial Coord E),J.IsPrime→dim J=2→R∈J →
   pderiv 3 R∉J→Tangent ((agF d R).differential d) J →
   U∈J→V∈J→ L∉J→J≤G)
  (hcheck:(agF d R).check d b ι (ν Polynomial.X) n r.x∉G)
  (hle:G≤D) (h:Trace B₀ D (agn D T j₀) j₀ l s v₀ 39000)
  (hnc:M.check d b ι (ν Polynomial.X) n r.x∉G)
  (hstill:af1 (M.differential d) D (5954*(r.x-18836))
   (M.check d b ι (ν Polynomial.X) n r.x)):
  False:=by
 let U₁:=agn D T j₀
 have hY:U₁⊆T:=ago
 have hj:=hjet.sub hY (le_refl 3)
 have hex:=h.agd
 have hdim:=h.dim_eq
 have hy:U₁.Nonempty:=by
  by_contra! hh
  exact hex (agq hdim (by change (U₁.card:ℚ)≤_;rw[hh,card_empty,Nat.cast_zero];positivity))
 obtain⟨y,hy⟩:=hy
 have hz:=h.agI y hy
 have hrd:pderiv 3 R∉D:=by
  intro h'
  have hu:eval (j₀ y) (pderiv 3 R*pderiv 3 R)≠0:=(hreg y (hY hy)).unit
  rw[map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
  exact hu rfl
 have hld:L∉D:=fun h'=>hL _ (hY hy) (by rw[←aeval_eq_eval];exact hz _ h')
 have hreg':=fun z hz=>hreg z (hY hz)
 have hmD:M.D∉D:=fun h'=>(hm y (hY hy)).unit (by rw[←aeval_eq_eval];exact hz _ h')
 have hsD:(agF d R).D∉D:=fun h'=>(hreg' y hy).unit (by rw[←aeval_eq_eval];exact hz _ h')
 obtain⟨hc,hc'⟩:=h.hOw hj h₀ (fun z hz=>hm z (hY hz)) h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
  ht hU hU' hU'' hdeg hR hR' hnc hstill
 obtain⟨Z₀,hZ,hZ',hZ''⟩:=haux
 have htD:=hcros.tangent h.prime hle hmD hc'
 obtain⟨hb₀,hx,_⟩:=hr.aay
 have hcD:=(hcros.check h.prime hle hmD hsD hc' hM (aaa.agH d R)
  (show M.value=(agF d R).value from h₀)
  hj.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp hc
 refine h.hOq hj (hle hR) hrd hreg' hsp htD hcD
  ⟨Z₀,hle hZ,hZ',fun z hz=>hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
  he.index hl h3 he.second (by intro i;rwa[he.first,mul_one]) he.vertical hRk ?_
 intro J hjp hjd hgen hcheck' hjt
 have hju:=hgen _ (hle hU') hUk
 have hjv:=hgen _ (hle hV') hVk
 have hjdim:=axv hU hju hV hjv
 by_contra! hdim'
 have hjg:=hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h'=>hrd (hjd h'))
  hjt hju hjv (fun h'=>hld (hjd h'))
 exact hcheck (hjg hcheck')
end aaa
end
noncomputable section
namespace aaa
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {n b s v l w p:ℕ} {Q:MvPolynomial Coord E} {x:Coord→E} {i:Coord}
 {f:Family} {ι:K →+* E} {u:E} {j:K→ Coord→E}
 {T S:Finset K} {B:Box Coord} {r:aeQ} {basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable {R:MvPolynomial Coord E} {c:ℚ} {m:ℕ}
variable {H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
theorem afQ.hOx [CharP E p] [Infinite E]
  (h:afQ B P T j s v l c m) (hs:af0 B l s v) (hc:avf B D T j s v)
  (hp:10000<p) (hr:34000≤ m)
  (hH:H∈P) (hH':pderiv 3 H∉P) (hb:H.totalDegree≤251)
  (haux:∀Q∈P,Prime Q→Q∣H→pderiv 3 Q∉P →
   ∃F,F∉Ideal.span {Q}∧F.totalDegree≤7652∧ ∀z∈T,eval (j z) F=0):
  Tangent D P:=by
 have ht:=h.avw hs hc (F:=H) (n:=10000)
  (fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz H hH) (by omega)
 obtain⟨Q,hq,hq',hd,hq₁,hq₂⟩:=avH h.prime hH hH' ht
 have h₀:H≠0:=by rintro rfl;exact hH' (by simp)
 have hb':=(totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
 by_cases he:affineDegree P≤200
 · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
   intro F hf hf'
   have hl:F.totalDegree≤200:=by exact_mod_cast hf'.trans he
   exact h.avw hs hc (fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz F hf) (by omega)
 obtain⟨F,hf,hf',hfv⟩:=haux Q hq hq' hd hq₁
 have t:=h.avw hs hc hfv (n:=10000) (by omega)
 apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
 have h₁:(Q.totalDegree:ℚ)≤251:=by exact_mod_cast hb'
 have h₂:(F.totalDegree:ℚ)≤7652:=by exact_mod_cast hf'
 have h₃:=mul_le_mul h₁ h₂ (by positivity) (by positivity)
 norm_num
 linarith only[h₃,he]
theorem afQ.hOv [CharP E p] [Infinite E]
  (h:afQ B P T j s v l c m) (hs:af0 B l s v) (hp:10000<p)
  (hr:34000≤ m)
  {M:aeH E Coord} (hQ:Law Q 3 b w)
  (h₁:M.Small B.S s) (h₂:M.Small B.T v) (hx:∀z∈T,M.Regular d (j z))
  (hH:Q∈P) (hH':pderiv 3 Q∉P) (bmax:b≤251)
  (hR:R∈P) (hR':Prime R) (hR'':R.totalDegree≤251)
  (haux:∃F,F∉Ideal.span {R}∧F.totalDegree≤7652 ∧
   ∀z∈T,eval (j z) F=0):
  Tangent (M.differential d) P:=by
 refine h.hOx hs (aeH.aga h₁ h₂ hx) hp hr hH hH'
  (hQ.agv.trans bmax) ?_
 intro F _ hF _ _
 by_cases hd:F∣R
 · obtain⟨L,hL,hL',hs⟩:=haux
   have hd':R∣F:=(hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
   exact⟨L,fun he=>hL (Ideal.mem_span_singleton.mpr (hd'.trans
    (Ideal.mem_span_singleton.mp he))),hL',hs⟩
 exact⟨R,fun he=>hd (Ideal.mem_span_singleton.mp he),hR''.trans Dp,
  fun z hz=>by rw[←aeval_eq_eval];exact h.agI z hz R hR⟩
end aaa
end
/-!
Apply the graph cut on the regular component. The two exceptional loci use
the old curve estimate. The preliminary tangency test costs 34000 on this
chart. All the geometric work specific to the new chart is isolated in the
hypothesis GraphCutLow18 of JetData.graph_reducedLow18.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
  {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord} {f:Family} {b:f.Basis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:aeQ} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {Z₀:MvPolynomial Coord (Polynomial k)} {w₀ h₀:ℕ}
theorem ayJ.hOA (h:ayJ k w₀ R)
  (hw:w₀≤1100000000) (ht:R.totalDegree≤251):aeU k R:=by
 obtain⟨F,rfl,hF⟩:=h.ayS
 have hf:F.support=(MvPolynomial.map ν F).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤251:=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine⟨F,1004,1150000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':abo Fin.val (251*3) (MvPolynomial.map ν F):=
    (agO (k:=3) (fun j:Coord=>by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega
theorem Derived.hOA (h:Derived d R S) (hd:afS k d)
  (hR:ayJ k w₀ R) (hw:w₀≤1100000000) (ht:R.totalDegree≤251):
  aeU k S:=(h.azd hd hR).hOA hw (h.total ht)
end aaa
end
section GraphGuardProof
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {n b s v l w p:ℕ} {Q:MvPolynomial Coord E} {x:Coord→E} {i:Coord}
 {f:Family} {ι:K →+* E} {u:E} {j:K→ Coord→E}
 {T S:Finset K} {B:Box Coord} {r:aeQ} {basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
variable {F:Type} [Field F] {φ:MvPolynomial Coord E →+* F} {c:ℚ} {m:ℕ}
structure hN9 (P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis) (ι:K →+* E) (u:E) (d:Derivation ℤ E E)
  (j:K→ Coord→E) (n:ℕ) (r:aeQ) (B:Box Coord) (l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 agl:afQ B P S j s v l ((r.c+1:ℚ)/l) 34000
 jets:afR f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(agF d Q).Regular d (j z)
 speed₂:(agF d Q).Small B.T 213
 tangent:Tangent ((agF d Q).differential d) P
 singular:(agF d Q).check d basis ι u n r.x∈P
theorem hN9.agB (h:hN9 P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d) (hn:2*r.x≤n) (hl:l≤r.c) (ht:l≤34000):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (afV φ basis ι u (agF d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=agh P h.agl.prime
 have hD:φ (agF d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[agF,Implicit.agt,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.agf hh h.tangent hD (by rw[aaa.agH,map_mul])
 have hl':=h.agl.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(34000:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.agl.agu (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.aay
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.ae6 hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end aaa
end
end GraphGuardProof
noncomputable section
namespace aaa
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
  {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord} {f:Family} {b:f.Basis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:aeQ} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
theorem hOy (c r l q v:ℕ) (L C₀:ℚ)
  (hc:95000≤c) (hr:34000≤r) (hl:0<l)
  (hs:l=3*q) (hv:0<v) (hp:0<L) (he:L*((q*v:ℕ):ℚ)^2≤C₀):
  60000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(34000:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(540000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*34000*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=540000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem hN9.closed (h:hN9 D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(afd E).comp κ₀) (hd:afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
  (hv:161≤v₀) (hl:l≤34000) (h3:3∣l) (hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a) (hb:l*v₀≤B₀.b)
  (hR:aeU k R)
  (hcut:afO k D ((agF d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.aay.2.2.2.1
 have ht:34000≤34000:=by decide
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.agB hr (by omega) (by omega) (by omega)
 letI:=((af4 φ).comp (afd E:k →+* E)).toAlgebra
 have hbase:∀c:k,af4 φ (afd E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,afX φ (agF d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact agw fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (afd E) hbase h.jets rfl h.regular hs h.agl.agI
  hr.aay.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.agl.prime.ne_top
 have hu:Cap (af9 k g.A g.B) 2 (204000*(213:ℚ)*L):=by
  refine g.agG hbase hι hd h.jets.ae6 hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) (by decide:0<213) h.law hR hcut h.agl.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,afW (RingHom.ker φ) (j₀ z) 2 t:=by
  apply agC h.agl.prime h.agl.dim_eq (h.agl.agI z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.agl.prime h.agl.dim_eq Dp he hu
  (b:=60000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hv':(161:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith only[hp,hv'])
 apply h.agl.agd
 refine af5 hm (fun _=>le_rfl) ?_
 have hl':=h.agl.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply hOy _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.agk (by positivity) _ _ h.agl.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Shadow
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E} {B:Box Coord}
 {d:Derivation ℤ E E} {s v b w l:ℕ}
theorem hOz [Infinite E] [CharP E 2130706433]
  (hp:P.IsPrime) (hd:dim P=2) (hm:R∈P) (hr:pderiv 3 R∉P)
  (ht:Tangent ((agF d R).differential d) P)
  (he:af0 B l s v) (hs:161≤ s) (hmax:s≤395) (hv:161≤v)
  (hq:Prime Q) (ha:3∈Q.vars) (hl:Law Q 3 b w)
  (hb:394≤ s) (hb':b≤251) (hw:w≤109) (hwv:169≤v)
  (hF:F∉Ideal.span {Q}) (hF':F.totalDegree≤7652) (hfw:abo Fin.val 3284 F)
  (hqp:Q∈P) (hfp:F∈P):
  ∃L∉P,af2 B s v L 1410 ∧
   (∃g∈P,active g 2∧ ∀x,eval x L≠0→eval x (pderiv 2 g)≠0) ∧
   ∀J:Ideal (MvPolynomial Coord E),
   J.IsPrime→dim J=2→R∈J→pderiv 3 R∉J →
   Tangent ((agF d R).differential d) J →
   Q∈J→F∈J→ L∉J→J≤P:=by
 have hu:0<Q.degreeOf (Fin.last 3):=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
 have hn:=dP7 hq hu hF
 have pd:=Projection.aoV hp hd hm hr
 have pp:(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨L,hL,hL',hsep⟩:=remove pp pd hn
 have hq':abo Fin.val w Q:=hl.index
 have h₁:=dQm hq'
 have h₂:=dQm hfw
 change (roll E 3 Q).natDegree*3≤w at h₁
 change (roll E 3 F).natDegree*3≤3284 at h₂
 have hfull:af2 B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 1410:=by
  refine⟨?_,?_⟩
  · rw[he.first]
    apply charge (abo.acJ hl.agv) (abo.acJ hF') hn (dvd_refl _)
    have:=Nat.mul_le_mul_right b (show(roll E 3 F).natDegree≤1094 by omega)
    omega
  · rw[he.second]
    apply charge hq' hfw hn (dvd_refl _)
    have:=Nat.mul_le_mul_right w (show(roll E 3 F).natDegree≤1094 by omega)
    omega
 have hm':(roll E 3 Q).resultant (roll E 3 F)∈Projection.base P:=ab6 hqp hu hfp
 obtain⟨a,heq⟩:=hL
 rw[heq] at hm' hn
 rw[heq,map_mul] at hfull
 have ha':Projection.lower E a∈P:=(pp.mem_or_mem hm').resolve_left hL'
 have hne:Projection.lower E a≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
   (right_ne_zero_of_mul hn)
 have hne':Projection.lower E L≠0:=fun h=>hL' (show Projection.lower E L∈P by
  rw[h];exact Ideal.zero_mem _)
 have H:=hfull.first
 have K:=hfull.second
 rw[he.first] at H
 rw[he.second] at K
 have hd':=acP H
 have hw':weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a)≤1410*v:=
  Finset.sup_le_iff.mpr K
 rw[totalDegree_mul_of_isDomain hne' hne] at hd'
 rw[weightedTotalDegree_mul _ _ _ hne' hne] at hw'
 obtain⟨g,hg,hU,hV,hj,hk⟩:=Trace.parameter hp hr ht ha' hne (Projection.apj _)
  (by omega)
 refine⟨Projection.lower E L*pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
 · rw[he.first]
   exact abo.acJ ((totalDegree_mul ..).trans (by omega))
 · rw[he.second]
   exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
 · intro x hx
   rw[map_mul] at hx
   exact right_ne_zero_of_mul hx
 intro J hj hjd hjr hjr' hjt hjq hjf hjl
 have pj:(Projection.base J).IsPrime:=Ideal.comap_isPrime _ _
 have heq':=hsep _ pj (Projection.aoV hj hjd hjr hjr') (ab6 hjq hu hjf)
  (fun h=>hjl (Ideal.mul_mem_right _ _ h))
 exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end aaa.Shadow
end
noncomputable section
namespace aaa.Trace
theorem hOs {r:aeQ} {l:ℕ} (hc:r.c+1≤117765):
  ((r.c+1:ℚ)/l)*(34000/l)≤4141678589/(l:ℚ)^2 ∧
  3975629939/(l:ℚ)^2+((r.c+1:ℚ)/l)*(1410/l)≤4141678589/(l:ℚ)^2 ∧
  4141678589/(l:ℚ)^2+((r.c+1:ℚ)/l)*(2/l)≤4141914119/(l:ℚ)^2:=by
 have hh:(r.c:ℚ)+1≤117765:=by exact_mod_cast hc
 rw[pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
 refine⟨div_le_div_of_nonneg_right ?_ (by positivity),
  div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
 all_goals linarith only[hh]
end aaa.Trace
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
  {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+* F} {ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord} {f:Family} {b:f.Basis} {ι:K →+* E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+* H} {z w:H}
variable {r:aeQ} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
 {κ₀:K →+* k} {a e:ℚ}
variable {T:Finset K} {j₀:K→ Coord→E} {B₀:Box Coord} {v₀:ℕ}
 [Infinite E]
variable {U V:MvPolynomial Coord E}
variable {L:MvPolynomial Coord E}
variable {b₀ w₀ w₁:ℕ}
/-- Persistence on a curve forced by a cut on the derivative graph. -/
def hN8 (B₀:Box Coord) (j₀:K→ Coord→E) (l s v₀:ℕ)
  (d:Derivation ℤ E E) (b:f.Basis) (ι:K →+* E) (u:E) (n:ℕ) (r:aeQ):Prop:=
 ∀(R:hOc.boj E) (G:Ideal (MvPolynomial Coord E)) (T:Finset K),
  hOc.Data R (s/2) ((v₀+1)/2) →
  G.IsPrime→dim G=2→hOc.sep R∉G →
  (∀z∈T,j₀ z∈zeroLocus E G) →
  (∀z∈T,eval (j₀ z) (hOc.sep R)≠0) →
  (∀z∈T,(hOc.bos d R).Regular d (j₀ z)) →
  afR f ι u d j₀ T 3 n →
  (hOc.bos d R).check d b ι u n r.x∉G →
  ¬ Cap (load G T j₀ (fun _=>1)) 2 ((3975629939/(l:ℚ)^2)*coeff (B₀.aeX E) G 2) →
  ∃D,G≤D∧Trace B₀ D (agn D T j₀) j₀ l s v₀ 39000 ∧
   af1 ((hOc.bos d R).differential d) D (5954*(r.x-18836))
    ((hOc.bos d R).check d b ι u n r.x)
end aaa
end
/-! Transfer the determinant cuts through the regular graph and discharge
the hypothesis of JetData.graph_reducedLow18. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.hOc
open MvPolynomial Finset Filter Module abk.Geometry abk.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {D A F:Poly E} {R:boj E} {P Q:Ideal (Ext E)} {g:Ext E}
 {x:J→E} {s v e l i t n N:ℕ} {B:Box J}
 {T:Finset K} {j:K→J→E} {r:aeQ}
 {f:Family} {b:f.Basis} {ι:K →+* E} {u:E}
theorem ayZ (he:eqn D A∈Q) (hd:∀z∈T,eval (j z) D≠0):
  load Q T (dO1 D A ∘ j) (fun _=>1)=load (base Q) T j (fun _=>1):=by
 funext n
 unfold load
 refine sum_congr rfl fun z hz=> ?_
 rw[Function.comp_apply,dO5 he (hd z hz)]
theorem graph_inj (D A:Poly E) (hj:Set.InjOn j (T:Set K)):
  Set.InjOn (dO1 D A ∘ j) (T:Set K):=by
 intro z hz y hy h
 exact hj hz hy (funext fun i=>congrFun h (some i))
theorem dO2
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g)
  (hv:eval x D≠0) (ht:0<t) (hn:0<N)
  (hf:F∈afE x t) (A:Poly E):
  g∈Q⊔afE (dO1 D A x) (t*N):=by
 let y:=dO1 D A x
 let I:=Q⊔afE y (t*N)
 have h₁:inc E (F^N)∈I:=by
  apply Ideal.mem_sup_right
  apply dO0
  change F^N∈afE x (t*N)
  rw[anC,pow_mul]
  rw[anC] at hf
  exact Ideal.pow_mem_pow hf _
 have h₂:inc E D^e*g-inc E (F^N)∈Q:=by
  apply Ideal.Quotient.eq.mp
  rw[map_mul,map_pow]
  exact he.symm
 have h₃:inc E D^e*g∈I:=by
  have hh:=I.add_mem (show inc E D^e*g-inc E (F^N)∈I from Ideal.mem_sup_left h₂) h₁
  rwa[sub_add_cancel] at hh
 have hv':eval y (inc E D^e)≠0:=by
  rw[map_pow,dOZ]
  exact pow_ne_zero _ hv
 refine dOS (n:=t*N-1) hv' ?_ h₃
 rw[Nat.sub_add_cancel (by exact Nat.mul_pos ht hn:1≤t*N)]
 exact le_sup_right
theorem dO3 (hp:Q.IsPrime) (hf:F∉base Q)
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g):g∉Q:=by
 intro hg
 rw[Ideal.Quotient.eq_zero_iff_mem.mpr hg,mul_zero] at he
 have hz:inc E F^N∈Q:=by
  rw[←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mp he
 exact hf (hp.mem_of_pow_mem _ hz)
theorem dO4 (he:eqn (sep R) (num d R)∈Q)
  (hs:af0 B l s v) (hs':161≤ s) (hv:161≤v)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F)
  (ht:0<t) (hf:∀z∈T,F∈afE (j z) t):
  ∃g,(aeX B hs.pos R).lifts g (n+1) ∧
   (∀z∈T,g∈Q⊔afE (dO1 (sep R) (num d R) (j z)) (t*(500*l))) ∧
   ∀P:Ideal (Ext E),Q≤P→ P.IsPrime→F∉base P→ g∉P:=by
 have he':up Q (sep R)*pole Q=up Q (num d R):=by
  unfold up pole
  rw[←map_mul]
  exact Ideal.Quotient.eq.mpr he
 obtain⟨g,hg,hu⟩:=dPa B hs hs' hv (Ideal.Quotient.mk Q) he' hh
 refine⟨g,hg,fun z hz=>dO2 hu (hD z hz) ht (by have:=hs.pos;omega)
  (hf z hz) _,?_⟩
 intro P hP hp hF
 apply dO3 (N:=500*l) (D:=sep R) (e:=500*l*e) hp hF
 have h:=congrArg (Ideal.Quotient.factor hP) hu
 rw[map_mul,map_pow (Ideal.Quotient.factor hP)] at h
 exact h
theorem dOU (hl:0<l) {x y:ℚ} (hx:0≤x) (hy:y≤162200*x):
  (81313/(500*l:ℚ))*(75359/(500*l:ℚ))*y≤3975629939/(l:ℚ)^2*x:=by
 field_simp
 linarith only[hx,hy]
theorem dOT (hl:0<l) {x y:ℚ} (hx:0≤x) (hy:251*x≤y):
  39000/(l:ℚ)*x≤81313/(500*l:ℚ)*y:=by
 field_simp
 linarith only[hx,hy]
theorem dO7 (hl:0<l) (ht:n+1≤75359*t):
  (81313/(500*l:ℚ))*(↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*
   ((81313/(500*l:ℚ))*(75359/(500*l:ℚ))):=by
 have hh:(↑(n+1):ℚ)≤75359*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
theorem dO6 (hl:0<l) (ht:n+1≤81313*t):
  (↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*(81313/(500*l:ℚ)):=by
 have hh:(↑(n+1):ℚ)≤81313*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
/-- A failed surface cut gives one expensive graph curve. -/
theorem dOW (hs:af0 B l s v) (hs':161≤ s) (hv:161≤v)
  (h:Room B l Q (sep R) (num d R) (last R)) (hq:Q.IsPrime)
  (he:eqn (sep R) (num d R)∈Q)
  (hd:dim (base Q)=2) (hq':dim Q=2)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F) (hne:F∉base Q)
  (ht:0<t) (ht':n+1≤75359*t) (hf:∀z∈T,F∈afE (j z) t)
  (hex:¬ Cap (load (base Q) T j (fun _=>1)) 2
   ((3975629939/(l:ℚ)^2)*coeff (B.aeX E) (base Q) 2)):
  ∃P:Ideal (Ext E),Q≤P∧P.IsPrime∧dim P=1 ∧
   ¬ Cap (load P T (dO1 (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((81313/(500*l:ℚ))*coeff (aeX B hs.pos R) P 1):=by
 have hl:=hs.pos
 by_contra! H
 have hu:aeR (aeX B hl R) Q T (dO1 (sep R) (num d R) ∘ j)
   (fun _=>1) 1 (81313/(500*l:ℚ)):=H
 obtain⟨g,hg,hg',hg₀⟩:=dO4 he hs hs' hv hD hh ht hf
 have hc:=hu.uniform (P:=Q) (d:=2) (by positivity) Dp le_rfl hq hq'
  (hg₀ Q le_rfl hq hne) (apf hg) hg' (by positivity) (dO7 hl ht')
 rw[ayZ he hD] at hc
 exact hex (af5 hc (fun _=>le_rfl) (dOU hl (amq hd.le) (h.upper hd hq')))
/-- Every affordable graph section specializing to a shifted determinant
vanishes on an expensive curve. The curve need not yet be tangent. -/
theorem force (hs:af0 B l s v) (hs':161≤ s) (hv:161≤v)
  (he:eqn (sep R) (num d R)∈Q) (hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime) (hd:dim Q=1)
  (hex:¬ Cap (load Q T (dO1 (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((81313/(500*l:ℚ))*coeff (aeX B hs.pos R) Q 1))
  (hh:Section d R (s/2) ((v+1)/2) e n F) (ht:0<t)
  (ht':n+1≤81313*t) (hf:∀z∈T,F∈afE (j z) t):
  F∈base Q:=by
 by_contra hne
 have hl:=hs.pos
 obtain⟨g,hg,hg',hg₀⟩:=dO4 he hs hs' hv hD hh ht hf
 have hc:=ao1 (v:=fun _=>t*(500*l)*1) (graph_inj _ _ hj) hp hd
  (hg₀ Q le_rfl hp hne) (apf hg) (fun z hz=>by simpa using hg' z hz)
 rw[api (w:=fun _=>1)] at hc
 apply hex
 refine aoX hc (by positivity) ?_
 rw[←mul_assoc]
 exact mul_le_mul_of_nonneg_right (dO6 hl ht') (amq hd.le)
theorem dO9 (hs:af0 B l s v)
  (he:eqn (sep R) (num d R)∈Q) (hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime) (hd:dim Q=1)
  (hex:¬ Cap (load Q T (dO1 (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((81313/(500*l:ℚ))*coeff (aeX B hs.pos R) Q 1)):
  Trace B (base Q) (agn (base Q) T j) j l s v 39000:=by
 have hl:=hs.pos
 have hsep:sep R∉base Q:=by
  intro hz
  have hm:agn Q T (dO1 (sep R) (num d R) ∘ j)= ∅ := by
   apply eq_empty_iff_forall_notMem.mpr
   intro z h
   obtain⟨hT,hj'⟩:=agr.mp h
   apply hD z hT
   have hv:=hj' (inc E (sep R)) hz
   rw[aeval_eq_eval,dOZ] at hv
   exact hv
  apply hex
  rw[←agp Q,hm]
  exact agq hd (by rw[card_empty,Nat.cast_zero];positivity)
 have hh:=(dOX hp he hsep).trans hd
 have hb:(base Q).IsPrime:=Ideal.comap_isPrime _ _
 refine⟨hb,hh,hs,hj.mono ago,fun z hz=>(agr.mp hz).2,?_⟩
 rw[agp]
 intro hx
 apply hex
 rw[ayZ he hD]
 exact af5 hx (fun _=>le_rfl)
  (dOT hl (amq hh.le) (lower hl B R hh hd))
/-- Both chart comparisons and the derivative filtration are now
instantiated on the law supplied by the preliminary surface test. -/
theorem hOt (hs:af0 B l s v) (hs':161≤ s) (hv:161≤v)
  (hr:r.Valid b.d) (hmax:r.agK≤75359) (hn:2*r.x≤n):
  hN8 B j l s v d b ι u n r:=by
 intro R G T hdata hp hd hsep _hsite hD hreg hj hcheck hex
 obtain⟨Q,hq,hbase,he⟩:=dOY hp hsep (num d R)
 rw[←hbase] at hsep hd hcheck hex
 have hd':=(dOX hq he hsep).symm.trans hd
 have hh:=agE hs hs' hv hdata hsep he
 have ht:0<r.x-18836:=by
  obtain⟨_,hx,_⟩:=hr.aay
  omega
 have ad3:r.wt b.d+1≤75359*(r.x-18836):=
  ((show r.wt b.d<r.agK*(r.x-18836) from hr.af7.1)).trans_le (Nat.mul_le_mul_right _ hmax)
 generalize hδ:(18836:ℕ)=δ at ht ad3 ⊢
 have hvan:=hj.check hreg rfl b (y:=r.x) hδ (by omega) hn
 obtain⟨P,hle,hprime,h₁,hheavy⟩:=
  dOW hs hs' hv hh hq he hd hd' hD (hdata.check d b ι u hr hn)
   hcheck ht ad3 hvan hex
 have h₀:eqn (sep R) (num d R)∈P:=hle he
 refine⟨base P,?_,dO9 hs h₀ hj.inj hD hprime h₁ hheavy,?_⟩
 · rw[←hbase]
   exact Ideal.comap_mono hle
 intro i hi
 apply force hs hs' hv h₀ hj.inj hD hprime h₁ hheavy (hdata.dO8 d b ι u hr hn i) ht (by omega)
 intro z hz
 exact(Tangent.agM (hreg z hz).acz _).agJ (hvan z hz) _ i hi
end aaa.hOc
end
end
section
set_option backward.isDefEq.respectTransparency false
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
variable{s:ℚ}{l:ℕ}
def hLK(_:ℕ):=169
def hLH(_ _:ℕ):=394
def hLC(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=hLK u
 ((6*b-11*u)*20*v+18*u*s)*v^2
def hLE(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=hLK u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)
structure hLy(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:af0 B l (hLH b u) (hLK u)
 scale:l≤34000
 auB:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*hLK u
 low:3≤u
 high:b≤251
namespace hLy
variable(h:hLy B b u l s)
include h
theorem volume_eq:aD7 B l b u=hLC b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold aD7 aae.volume hLC
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
theorem aDD(a w:ℕ):charge B l b u a w=hLE b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed hLE
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
end hLy
theorem hLG{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hv:33*(hLK u:ℚ)≤ s)(hs:7880≤ s)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,hLy B b u l s:=by
 have h₁:33*(l*hLK u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*hLK u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:7880*l≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 7880*(l:ℚ)≤(j:ℚ) by linarith only[hh,he])
 have hv':0<hLK u:=by unfold hLK;omega
 have hp:0<l*hLK u:=by positivity
 have hm:120*l*hLK u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*hLK u)=120*l*hLK u:=by ring
 have hd:6*(20*l*hLK u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*hLH b u≤6*j:=by
  unfold hLH
  omega
 have h₀:=standard (show 0<20*l*hLK u by positivity) hd
 refine⟨aox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold hLH;omega,hv',hq,hn.ge⟩,
  by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]
variable{v:ℕ}{p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)
include hs hb he
theorem hLD(u:ℕ):
  hLC b u s=p₀*hLC l u s₁+q₀*hLC v u s₂:=by
 unfold hLC
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(hLK u:ℚ)^3*hs.symm
theorem hLF(u a w:ℕ):
  hLE b u s a w=p₀*hLE l u s₁ a w+q₀*hLE v u s₂ a w:=by
 unfold hLE
 rw[hb,he]
 linear_combination 20*(hLK u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm
theorem hLI(u:ℕ):
  hLE b u s b u=p₀*hLE l u s₁ l u+q₀*hLE v u s₂ v u:=by
 unfold hLE
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(hLK u:ℚ)^2*hs.symm
theorem hLB(u a w r t z:ℕ)(ε:ℚ):
  hLE b u s (a+3) (w+3)+ε+z*hLE b u s r t =
   p₀*(hLE l u s₁ (a+3) (w+3)+ε+z*hLE l u s₁ r t)+
   q₀*(hLE v u s₂ (a+3) (w+3)+ε+z*hLE v u s₂ r t):=by
 rw[hLF hs hb he,hLF hs hb he]
 linear_combination ε*hs.symm
end
section
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
structure hLx(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(hLK u:ℚ)≤ s
 second:7880≤ s
 pos:0<hLC b u s
 cap:hLE b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*hLK u
 aEZ:117765*hLE b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (hLC b u s) (hLE b u s b u) (hLE b u s r t)
  (hLE b u s (a+3) (w+3)+ε+z*hLE b u s r t) (density f n)
  (aDe a r z L₀) m (aDE a w b u r t z a) κ σ
 size:a≤144500
namespace hLx
theorem aax(h₁:hLx a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:hLx a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  hLx a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=hLD hs hb he u
 have hk:=hLI hs hb he u
 have hm:=hLF hs hb he u (a+3) (w+3)
 have h₀:=aEr h₁.pos h₂.pos hp hq hs hh
 refine⟨aEq h₁.first h₂.first hp hq (aEp hs _) he,
  aEq h₁.second h₂.second hp hq (aEp hs _) he,h₀,
  aEq h₁.cap h₂.cap hp hq hk (aEp hs _),
  aEq h₁.horizontal h₂.horizontal hp hq (aEp hs _) ?_,h₁.vertical,
  aEq h₁.aEZ h₂.aEZ hp hq ?_ (aEp hs _),
  Valid.aax h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (hLF hs hb he ..) (hLB hs hb he ..) (aE0 hp hq hs hb ..),h₁.size⟩
 · rw[he];ring
 rw[hm];ring
variable(h:hLx a w b u r t z n m L₀ s f κ ε τ σ)
include h
theorem aEJ{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,hLy B b u l s:=by
 exact hLG hu hb h.first h.second hl hl' he
theorem fit(hg:hLy B b u l s)(ht:0≤τ)(hε:0<ε):
  aCM B b u l a w n f κ ε:=by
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
end hLx
end
section
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
def hLA(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧hLy B b u l s∧hLx a w b u r t z n m L₀ s f κ ε τ σ
theorem hLA.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:hLx a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:hLx a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤251)(hl:l≤b)(hv:b≤v):
  hLA a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=hLx.aax h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.aEJ hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩
end
section
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
theorem hLx.aEz{L₀:ℕ}(h:hLx a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:aCO T y a w a P σ)(hp:aB4 D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:hLy B b u l s)
  (ht:aCP B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<aD7 B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.aCQ hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,aCu] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.aDD] at h₁
 exact h₂.not_ge h₁
theorem hLA.aEz(h:hLA a w b u r t z n f σ)
  (hh:aCO T y a w a P σ)(hp:aB4 D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},hLy B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈afE (y x) (e x))→0 < ∑x∈S,e x →
    B.aeS H S y e (f/(l:ℚ)^2) (117765/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.aAQ (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).afN.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:aCP B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).adO) hsum,fun x _=>he x,hv,
   (hg.aDD _ _).le.trans ha'.cap⟩
 exact ha'.aEz hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD
end
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset adI
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:aEl}{D:aj0}{x:ℚ}
def hNQ:ℕ→ List hNL
 | _=>[]
def hNG(b u s:ℕ):=
 let v:=hLK u
 (120*b*v+18*u*s-220*u*v)*v^2
def hNI(b u s a w:ℕ):=
 let v:=hLK u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)
theorem hNH(hs:33*hLK u≤ s)(b:ℕ):(hNG b u s:ℚ)=hLC b u s:=by
 have he:220*u*hLK u≤120*b*hLK u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*hLK u),Nat.zero_le (b*hLK u)]
 unfold hNG hLC
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
theorem hNJ(hs:33*hLK u≤ s)(b a w:ℕ):
  (hNI b u s a w:ℚ)=hLE b u s a w:=by
 have he:220*u*w*hLK u≤20*hLK u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*hLK u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*hLK u)]
 unfold hNI hLE
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def hNR(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j=1 then hN3 A h k c z d f κ n
   else hNX hNY A h k z d f κ n 0 (hNQ j)=true)
instance:Decidable (hNR A h k c z d f κ n l j):=by unfold hNR;infer_instance
theorem hNR.sound(hNG:hNR A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ hLV:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=hNG
  split at h₅
  · exact hN3.sound h₅ h₁ h₂ h₃ h₄ l
  exact hNX.valid h₅ h₁ h₃ h₄ hNZ c l
def hNO(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=hNI b u s b u
 let c:=hNI b u s r t
 let y:=hNI b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*hLK u≤ s∧7880≤ s∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*hLK u ∧
  117765*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  hNR (aRY 144500 63000 b u r t z) (hNG b u s) k c (y+ε+z*c) (720*n) f κ (aDe 144500 r z L₀) m j
instance:Decidable (hNO b u r t z n m L₀ s f κ ε p q j):=by
 unfold hNO;dsimp only;infer_instance
theorem hNO.sound(hg:hNO b u r t z n m L₀ s f κ ε p q j):
  hLx 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) hLV:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  aRS hq hh,aSs hq ht,?_,?_,le_rfl⟩
 · rw[←hNH hs]
   exact_mod_cast hg'.1
 · rw[←hNJ hs]
   exact_mod_cast hk
 · rw[←hNJ hs]
   exact hNV hg'.2.2.2.1 hq he
 rw[←hNH hs,←hNJ hs,←hNJ hs,←hNJ hs,aRF,
  ←aRZ hb hu ha hw]
 have hh':Valid (hNG b u s) (hNI b u s b u) (hNI b u s r t)
   (↑(hNI b u s 144503 63003+ε+z*hNI b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (aDe 144500 r z L₀) m (aRY 144500 63000 b u r t z) κ hLV:=hNR.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def hNU(D:aj0)(u r t z n f:ℕ):=
 let κ:=max (hNI D.lo u D.left D.lo u) (hNI D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=hLK u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤251∧0<D.eps ∧
  hNO D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  hNO D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (hNU D u r t z n f):=by
 unfold hNU;dsimp only;infer_instance
theorem hNU.sound(h:hNU D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(hNG:b≤D.hi):
  hLA 144500 63000 b u r t z n f hLV:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact hLA.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hNG
def hLR(b u:ℕ):=
 ∃n:ℕ,0<n∧n≤a6m b u ∧
  (aDE 7619 3284 b u 0 0 0 7619:ℚ)<hL8 ∧
  hLA 144500 63000 b u 0 0 0 n 4141914119 hLV
def hNP(u:ℕ)(D:aj0):=
 hNW D.lo u 0 0 0∧hNU D u 0 0 0 (a6m D.lo u) 4141914119
instance:Decidable (hNP u D):=by unfold hNP;infer_instance
theorem hNP.sound(h:hNP u D)(hu:3≤u)(hl:D.lo≤b)(hh:b≤D.hi):
  hLR b u:=by
 refine⟨_,?_,?_,h.1.sound hl,h.2.sound hu hl hh⟩
 · unfold a6m
   have:0< max u (3*D.lo-644):=by omega
   positivity
 unfold a6m
 apply Nat.mul_le_mul_right
 omega
def hNN(u v:ℕ):ℕ→ List aj0→Bool
 | l,[]=>decide (v<l)
 | l,D::L=>decide (D.lo≤l∧hNP u D) && hNN u v (D.hi+1) L
theorem hNN.sound{L:List aj0}(hc:hNN u v l L=true)
  (hu:3≤u)(hl:l≤b)(hb:b≤v):hLR b u:=by
 induction L generalizing l with
 | nil=>
  rw[hNN,decide_eq_true_eq] at hc
  omega
 | cons D L ih=>
  rw[hNN,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases le_or_gt b D.hi with he|he
  · exact hc.1.2.sound hu (hc.1.1.trans hl) he
  exact ih hc.2 he
def hLT:ℕ→ List (List aj0)→Bool
 | i,[]=>decide (109< i)
 | i,L::M=>hNN i 251 (max ((i+2)/3) (hMc i+1)) L && hLT (i+1) M
theorem hLT.sound{M:List (List aj0)}(hc:hLT i M=true)
  (hi:i≤u)(hu':u≤109)(hh:u≤3*b)(htop:hMc u<b)(hb:b≤251)(hl:3≤u):hLR b u:=by
 induction M generalizing i with
 | nil=>
  rw[hLT,decide_eq_true_eq] at hc
  omega
 | cons L M ih=>
  rw[hLT,Bool.and_eq_true] at hc
  rcases eq_or_lt_of_le hi with rfl|hi'
  · exact hNN.sound hc.1 hl (by omega) hb
  exact ih hc.2 hi'
def bjp:List (List aj0):=[
 [⟨36,166,7880,7880,273747710480,1,1⟩,⟨167,238,7880,7880,317635621203,1,1⟩,⟨239,251,7880,7880,341210331366,1,1⟩],
 [⟨34,170,7880,7880,278953746226,1,1⟩,⟨171,244,7880,7880,324462445704,1,1⟩,⟨245,251,7880,7880,367709870652,1,1⟩],
 [⟨31,172,7880,7880,283217884174,1,1⟩,⟨173,249,7880,7880,330691483794,1,1⟩,⟨250,251,7880,7880,389148335017,1,1⟩],
 [⟨29,173,7880,7880,287160053343,1,1⟩,⟨174,251,7880,7880,335536091427,1,1⟩],
 [⟨27,170,7880,7880,289354576526,1,1⟩,⟨171,251,7880,7880,339123206720,1,1⟩],
 [⟨24,160,7880,7880,288342633177,1,1⟩,⟨161,251,7880,7880,342036039985,1,1⟩],
 [⟨24,169,7880,7880,296033484533,1,1⟩,⟨170,251,7880,7880,346796132939,1,1⟩],
 [⟨24,178,7880,7880,303773280199,1,1⟩,⟨179,251,7880,7880,351552717568,1,1⟩],
 [⟨25,193,7880,7880,314356994301,1,1⟩,⟨194,251,7880,7880,356879286624,1,1⟩],
 [⟨25,199,7880,7880,320853646987,1,1⟩,⟨200,251,7880,7880,361341806796,1,1⟩],
 [⟨25,203,7880,7880,326476229575,1,1⟩,⟨204,251,7880,7880,365614988420,1,1⟩],
 [⟨26,208,7880,7880,332678056060,1,1⟩,⟨209,251,7880,7880,369984142840,1,1⟩],
 [⟨26,212,7880,7880,338351897580,1,1⟩,⟨213,251,7880,7880,374260333189,1,1⟩],
 [⟨26,217,7880,7880,344511961921,1,1⟩,⟨218,251,7880,7880,378632011583,1,1⟩],
 [⟨27,221,7880,7880,350334252920,1,1⟩,⟨222,251,7880,7880,382911606881,1,1⟩],
 [⟨27,225,7880,7880,356083160809,1,1⟩,⟨226,251,7880,7880,387193197524,1,1⟩],
 [⟨27,230,7880,7880,362325555304,1,1⟩,⟨231,251,7880,7880,391569578038,1,1⟩],
 [⟨28,234,7880,7880,368221867789,1,1⟩,⟨235,251,7880,7880,395855096766,1,1⟩],
 [⟨28,238,7880,7880,374045077448,1,1⟩,⟨239,251,7880,7880,400142845711,1,1⟩],
 [⟨28,242,7880,7880,379892118648,1,1⟩,⟨243,251,7880,7880,405757853591,1,1⟩],
 [⟨29,247,7880,7880,386338555107,1,1⟩,⟨248,251,7880,7880,428198936513,1,1⟩],
 [⟨29,251,7880,7880,392235310728,1,1⟩],
 [⟨29,251,7880,7880,396218365590,1,1⟩],
 [⟨30,251,7880,7880,400300604091,1,1⟩],
 [⟨30,251,7880,7880,404290654945,1,1⟩],
 [⟨30,251,7880,7880,408284383643,1,1⟩],
 [⟨31,251,7880,7880,412376629908,1,1⟩],
 [⟨31,251,7880,7880,416377565630,1,1⟩],
 [⟨31,251,7880,7880,420382272161,1,1⟩],
 [⟨32,251,7880,7880,424484854396,1,1⟩],
 [⟨32,251,7880,7880,428496953825,1,1⟩],
 [⟨32,251,7880,7880,432512905814,1,1⟩],
 [⟨33,251,7880,7880,436626114419,1,1⟩],
 [⟨33,251,7880,7880,440649623299,1,1⟩],
 [⟨33,251,7880,7880,444677056726,1,1⟩],
 [⟨34,251,7880,7880,448801149110,1,1⟩],
 [⟨34,251,7880,7880,452836284316,1,1⟩],
 [⟨34,251,7880,7880,456875407523,1,1⟩],
 [⟨35,251,7880,7880,461010612205,1,1⟩],
 [⟨35,251,7880,7880,465057565341,1,1⟩],
 [⟨35,251,7880,7880,469108562450,1,1⟩],
 [⟨36,251,7880,7880,473255082558,1,1⟩],
 [⟨36,251,7880,7880,477314023030,1,1⟩],
 [⟨36,251,7880,7880,481377056864,1,1⟩],
 [⟨37,251,7880,7880,485535073142,1,1⟩]
]
set_option maxHeartbeats 48000000 in
theorem hLS:hLT 65 bjp=true:=by decide+kernel
end aaa.aaq
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.be3.hKR
open MvPolynomial Finset Module abk.Geometry
open scoped Classical Pointwise
open ProximityPrize.Benchmark abk.Protocol
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {F G:MvPolynomial Coord E}{x:Coord→E}{w:Coord→ℕ}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {a b c s v l m n:ℕ}
def dir(F G:MvPolynomial Coord E)(i:Coord):=
 if i=3 then 24*F else G*after 3 i
def hO8(d:Derivation ℤ E E)(F G:MvPolynomial Coord E):aeH E Coord where
 D:=G*G
 R:=dr d G (dir F G) G+dr d G (dir F G) G
 v:=fun i=>G*dir F G i
 value:=0
theorem small (d : Derivation ℤ E E) (hG : abo w a G)
    (hF : abo w (w 3 + b) F) (hab : a ≤ b) (h : a+b ≤ c) (hc : w 0 ≤ c)
    (hw : ∀ i, abo w (w i + (b-a)) (after 3 i : MvPolynomial Coord E)) :
    (hO8 d F G).Small w c := by
  have hd (i) : abo w (w i + b) (dir F G i) := by
    unfold dir
    split
    · subst i
      simpa only [zero_add,map_ofNat] using ((abo.const (w:=w) (24:E)).mul hF)
    exact (hG.mul (hw i)).mono (by omega)
  have he := adX d G (dir F G) (hG.mono hab) hd hG
  exact ⟨(hG.mul hG).mono (by omega),(he.add he).mono h,
    fun i => (hG.mul (hd i)).mono (by omega),hc⟩
theorem regular(h:Aligned d x 3)(hn:eval x G≠0)
  (he:24*eval x F=eval x G*d (x 3)):(hO8 d F G).Regular d x:=by
 have hv (i:Coord):eval x (dir F G i)=eval x G*d (x i):=by
  unfold dir
  split
  · subst i
    rw[eval_mul,map_ofNat,he]
  rename_i hi
  have hh:=h.trimmed i hi
  rw[agi] at hh
  rw[eval_mul,hh]
 refine⟨?_,?_,?_⟩
 · exact show eval x (G*G)≠0 by rw[map_mul];exact mul_ne_zero hn hn
 · simp only[hO8,eval_add,agc d _ _ x hv,eval_mul,Derivation.leibniz,smul_eq_mul]
 intro i
 simp only[hO8,eval_mul,hv,mul_assoc]
structure Bounds(F G:MvPolynomial Coord E):Prop where
 first:abo (fun _=>1) 198 F
 next:abo Fin.val 87 F
 aGe:abo (fun _=>1) 197 G
 hO7:abo Fin.val 84 G
theorem Bounds.one(h:Bounds F G)(d:Derivation ℤ E E)(hb:394≤ s):
  (hO8 d F G).Small (fun _=>1) s:=
 small d (a:=197) (b:=197) h.aGe h.first le_rfl hb (by omega) (adL 3)
theorem Bounds.idx(h:Bounds F G)(d:Derivation ℤ E E)(hb:169≤v):
  (hO8 d F G).Small Fin.val v:=
 small d (a:=84) (b:=85) h.hO7 (h.next.mono Dp) Dp hb
  ((show(0:Coord).val≤169 by decide).trans hb) (adK 3)
theorem Bounds.stream(h:Bounds F G)(hj:afR f ι u d j T 3 n)
  (hc:af0 B l s v)(hs:394≤ s)(hv:169≤v)
  (hn:∀z∈T,eval (j z) G≠0)
  (he:∀z∈T,24*eval (j z) F=eval (j z) G*d (j z 3)):
  anN f ι u j T B l n (hO8 d F G).D ((hO8 d F G).flow d):=
 (hO8 d F G).afe (d:=d) (fun z hz=>regular (hj.aeW z hz) (hn z hz) (he z hz))
  hj.init hj.constant hj.unit hj.char hj.ae6 hj.inside hj.inj hc.pos
  (by rw[hc.first];exact h.one d hs) (by rw[hc.second];exact h.idx d hv)
  hc.horizontal hc.vertical
variable{basis:f.Basis}{r:aeQ}{I₀ P:Ideal (MvPolynomial Coord E)}
theorem Bounds.allowed(h:Bounds F G)(hc:af0 B l s v)(hs:394≤ s)
  (hv:169≤v):anJ (B.aeX E) G (1/(l:ℚ)):=by
 have hl:=hc.pos
 refine⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
 · rw[hc.first,one_mul]
   exact h.aGe.mono (by omega)
 · rw[hc.second,one_mul]
   exact h.hO7.mono (by omega)
 rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
theorem Bounds.avr[CharP E 2130706433](h:Bounds F G)
  (hj:afR f ι u d j T 3 n)(hc:af0 B l s v)
  (hs:394≤ s)(hv:169≤v)(hg:G≠0)
  (he:∀z∈T,24*eval (j z) F=eval (j z) G*d (j z 3))
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  aeR (B.aeX E) I₀ T j (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P _ hp hd
 by_cases hG:G∈P
 · have hh:=apa hp.ne_top hG hg
   let i:=G.vars.max' hh
   have hi:i∈G.vars:=max'_mem _ _
   have hlaw:Law G i 197 84:=
    ⟨acP h.aGe,h.hO7,fun _ ha=>le_max' _ _ ha⟩
   exact(hj.sub (Subset.refl _) (by omega:i≤3)).curve hlaw hi (by decide:197<2130706433)
    hc (by omega) (by omega) hr hn hl P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hG)) hp hd
 rw[←agp,add_div]
 let S:=agn P T j
 have hi:S⊆T:=ago
 have hz:∀z∈S,j z∈zeroLocus E P:=fun _ h=>(agr.mp h).2
 apply ao8 (hj.inj.mono hi) hp hd hG (h.allowed hc hs hv)
 let W:=S.filter fun z=>eval (j z) G≠0
 have hw:W⊆S:=filter_subset _ _
 have sub:=hj.sub (hw.trans hi) (le_refl 3)
 have hc':=h.stream sub hc hs hv (fun z hz=>(mem_filter.mp hz).2)
  (fun z hz=>he z (hi (hw hz)))
 refine hc'.apr hr hn hl ?_ hp hd (fun z hz'=>hz z (hw hz'))
 simpa only[aeH.flow,eval_X,hO8] using sub.values
def dOB(F G:MvPolynomial Coord E):hOc.boj E:=
 ⟨G,fun _=> -(24*F)⟩
theorem hO6(d:Derivation ℤ E E)(F G:MvPolynomial Coord E):
  hOc.bos d (dOB F G)=hO8 d F G:=by
 have he:hOc.field d (dOB F G)=dir F G:=by
  funext i
  by_cases hi:i=3
  · subst i
    simp[hOc.field,dOB,hOc.sep,hOc.num,dir,after]
  simp[hOc.field,dOB,hOc.sep,dir,hi]
 simp only[hOc.bos,hOc.vel,he,hO8]
 rfl
theorem Bounds.data(h:Bounds F G)(hs:394≤ s)(hv:169≤v):
  hOc.Data (dOB F G) (s/2) ((v+1)/2):=by
 refine⟨by omega,by omega,⟨h.aGe.mono (by omega),h.hO7.mono (by omega)⟩,fun d=> ?_⟩
 change abo _ _ (-(24*F))∧abo _ _ (-(24*F))
 rw[←neg_mul]
 have he: -(24:MvPolynomial Coord E)=C (-(24:E)):=by simp[map_ofNat]
 rw[he]
 exact⟨(h.first.alo _).mono (by omega),(h.next.alo _).mono (by omega)⟩
end aaa.adI.be3.hKR
namespace aaa.hOc
open MvPolynomial abk.Geometry
theorem bpw{E:Type} [Field E](d:Derivation ℤ E E)(R:boj E):
  Normal d (bos d R):=by
 change deriv d R (sep R*sep R)=(sep R*sep R)*(vel d R (sep R)+vel d R (sep R))
 rw[aDU,Derivation.leibniz]
 simp only[smul_eq_mul]
 ring
end aaa.hOc
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F}{M N:aeH E Coord}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {s v l n y:ℕ}{a:ℚ}{P Q:Ideal (MvPolynomial Coord E)}
theorem afQ.hO9(h:afQ B P T j s v l a 34000)(hs:af0 B l s v)
  (hu:s≤500)(hM:M.Small B.S s)(hN:N.Small B.S 500)
  (hm:∀z∈T,M.Regular d (j z))(hn:∀z∈T,N.Regular d (j z)):
  Parallel d P M N:=by
 rw[hs.first] at hM hN
 have hh (i:Coord):N.D*M.v i-M.D*N.v i∈P:=by
  refine h.contains (hs.avy _) (t:=1) Dp ?_ ?_
  · have h₀:=acP (hN.denom.mul (hM.acz i))
    have h₁:=acP (hM.denom.mul (hN.acz i))
    have h₂:=(totalDegree_sub ..).trans (max_le_max h₀ h₁)
    omega
  intro z hz
  rw[afF,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).acz,(hn z hz).acz,
   mul_left_comm,sub_self]
 intro A
 unfold aeH.differential
 rw[aeJ,aeJ,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
  add_sub_add_left_eq_sub,←sum_sub_distrib]
 apply Ideal.sum_mem
 intro i _
 rw[←mul_assoc,←mul_assoc,←sub_mul]
 exact Ideal.mul_mem_right _ _ (hh i)
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem Trace.hPc[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤34000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:394≤ s)(hv:169≤v₀)(hs':s≤395)
  (graph:hN8 B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
  (hh:afQ B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 34000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤251)(hw:w₀≤109)
  {A₀:hOc.boj E}(hdata:hOc.Data A₀ (s/2) ((v₀+1)/2))
  (h₁:(hOc.bos d A₀).Small B₀.S s)(h₂:(hOc.bos d A₀).Small B₀.T v₀)
  (hm:∀z∈T,(hOc.bos d A₀).Regular d (j₀ z))
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:abo Fin.val 3284 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  {b₁:ℕ}(hLaw:Law R 3 b₁ w₁)(hb₁:b₁≤251)(ha₁:w₁≤109)
  (hRk:aeU k R)(hUk:aeU k U)(hVk:aeU k V):
  Cap (load G T j₀ (fun _=>1)) 2 ((4141678589/(l:ℚ)^2)*coeff (B₀.aeX E) G 2):=by
 have hc:r.c+1≤117765:=by have:=hr.anE;omega
 let M:=hOc.bos d A₀
 have hM:Normal d M:=hOc.bpw d A₀
 have h₀:M.value=0:=rfl
 have hD (z:K) (hz:z∈T):eval (j₀ z) (hOc.sep A₀)≠0:=by
  intro he'
  apply(hm z hz).unit
  change eval _ (hOc.sep A₀*hOc.sep A₀)=0
  rw[map_mul,he',zero_mul]
 have hs₁:(agF d R).Small B₀.S 500:=by
  rw[he.first];exact hLaw.first Dp (by omega)
 have hs₂:(agF d R).Small B₀.T 213:=by
  rw[he.second];exact hLaw.second (by omega)
 have hreg' (z:K) (hz:z∈T):(agF d R).Regular d (j₀ z):=
  (hjet.aeW z hz).agj (by rw[←aeval_eq_eval];exact hh.agI z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.avy V)
  (t:=1) Dp (by omega)
  (fun z hz=>afF.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.agv.trans hb'
 have ht:=hh.hOv he (p:=2130706433) Dp Dp
  hLaw h₁ h₂ hm hR hR' hb₁ hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hpar:=hh.hO9 he (by omega) h₁ hs₁ hm hreg'
 have ht₀:T.Nonempty:=by
  by_contra! h
  apply hh.agd
  apply agq hh.dim_eq
  rw[h,card_empty,Nat.cast_zero]
  positivity
 obtain⟨y,hy⟩:=ht₀
 have hmG:M.D∉G:=fun h'=>(hm y hy).unit (by rw[←aeval_eq_eval];exact hh.agI y hy _ h')
 have hsG:(agF d R).D∉G:=fun h'=>(hreg' y hy).unit
  (by rw[←aeval_eq_eval];exact hh.agI y hy _ h')
 have hst:=hpar.tangent hh.prime (le_refl _) hmG ht
 have hsepD:hOc.sep A₀∉G:=fun he'=>hD y hy (by rw[←aeval_eq_eval];exact hh.agI y hy _ he')
 have hcheck:(agF d R).check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:hN9 G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R:=
   ⟨hh,hjet,hR,hR',hreg',hs₂,hst,h'⟩
  exact hstable.closed hι hd' hchar hr hn hn' (by omega) hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (af8 hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨hb₂,hx,_⟩:=hr.aay
 have hnc:M.check d b ι (ν Polynomial.X) n r.x∉G:=fun h'=>
  hcheck ((hpar.check hh.prime (le_refl _) hmG hsG ht hM (aaa.agH d R)
   (show M.value=(agF d R).value from h₀)
   hjet.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp h')
 obtain⟨L,hL,ad3,haux,hsep⟩:=Shadow.hOz hh.prime hh.dim_eq hR hR' hst he (by omega) hs' (by omega)
  hU hi hu hs hb' hw hv hV hVd hVw hU' hmem
 have hgd:affineDegree G≤1921000:=by
  refine(bpu hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:251*7652≤1921000)
 have hpd:=aoT (hdeg.trans_lt (by decide:251<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 refine af5 ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (hOs (l:=l) hc).2.1 (amq hh.dim_eq.le))
 refine hh.avr.discard (d:=2) hh.pos Dp le_rfl hh.prime hh.dim_eq hL
  (ad3.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 obtain⟨P,hle,htrace,hstill⟩:=graph A₀ G Y₀ hdata hh.prime hh.dim_eq hsepD
  (fun z hz=>hh.agI z (hy hz)) (fun z hz=>hD z (hy hz)) (fun z hz=>hm z (hy hz)) hj hnc hex
 exact Trace.hOo hj he hι hd' hchar hr hn hn' hmax hl h3 ha (by omega) (by omega) hs' hh.prime hh.dim_eq hgd
  h₀ ht h₁ h₂ (fun z hz=>hm z (hy hz)) hM hpar hs₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck hle htrace hnc hstill
end aaa
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
open adI.be3.hKR
variable{X₀ Y₀:MvPolynomial Coord E}{c:ℚ}{w₂:ℕ}
theorem afQ.hPg[CharP E 2130706433]
  (hh:afQ B₀ G T j₀ s v₀ l c 34000)(he:af0 B₀ l s v₀)
  (hj:afR f ι u d j₀ T 3 n)
  (hs:394≤ s)(hv:169≤v₀)(hd:afS k d)
  (hu:Law U 3 b₀ w₀)(hi:3∈U.vars)(hb':b₀≤251)(hw':w₀≤109)
  (hU:ayJ k w₁ U)(hu':w₁≤1100000000)(hUg:U∈G)
  (mode:(b₀≤198∧w₀≤87)∨ ∃X₀ Y₀ w₂,Bounds X₀ Y₀∧Y₀≠0 ∧
   ayJ k w₂ Y₀∧w₂≤1100000000 ∧
   ∀z∈T,24*eval (j₀ z) X₀=eval (j₀ z) Y₀*d (j₀ z 3)):
  ∃(A₀:hOc.boj E), ∃R L b₁ a,Law R 3 b₁ a∧b₁≤251∧a≤109 ∧
   R∈G∧pderiv 3 R∉G∧aeU k R ∧
   hOc.Data A₀ (s/2) ((v₀+1)/2)∧(hOc.bos d A₀).Small B₀.S s∧(hOc.bos d A₀).Small B₀.T v₀ ∧
   L∉G∧af2 B₀ s v₀ L 2 ∧
   ∀z∈T,eval (j₀ z) L≠0→eval (j₀ z) (pderiv 3 R)≠0∧(hOc.bos d A₀).Regular d (j₀ z):=by
 have small (R:MvPolynomial Coord E) (b₁ a:ℕ) (hf:Law R 3 b₁ a)
   (hb₁:b₁≤198)(ha₁:a≤87)(hmem:R∈G)(hunk:pderiv 3 R∉G)
   (hRk:aeU k R):
   ∃(A₀:hOc.boj E), ∃R L b₁ a,Law R 3 b₁ a∧b₁≤251∧a≤109 ∧
   R∈G∧pderiv 3 R∉G∧aeU k R ∧
   hOc.Data A₀ (s/2) ((v₀+1)/2)∧(hOc.bos d A₀).Small B₀.S s∧(hOc.bos d A₀).Small B₀.T v₀ ∧
   L∉G∧af2 B₀ s v₀ L 2 ∧
   ∀z∈T,eval (j₀ z) L≠0→eval (j₀ z) (pderiv 3 R)≠0∧(hOc.bos d A₀).Regular d (j₀ z):=by
  refine⟨hOc.boF R,R,pderiv 3 R,b₁,a,hf,by omega,by omega,hmem,hunk,hRk,
   hOc.boE hf (by omega) (by omega) (by omega) (by omega),?_,?_,hunk,⟨?_,?_⟩,?_⟩
  · rw[he.first,hOc.boG];exact hf.first he.agv (by omega)
  · rw[he.second,hOc.boG];exact hf.second (by omega)
  · rw[he.first];exact((abo.acJ hf.agv).pd 3).mono (by omega)
  · rw[he.second];exact(hf.index.pd 3).mono (by omega)
  rw[hOc.boG]
  exact fun z hz hx=>⟨hx,(hj.aeW z hz).agj
   (by rw[←aeval_eq_eval];exact hh.agI z hz _ hmem) hx⟩
 rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hrel⟩
 · obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
    hh.full he hj.aeW (by omega) hu hi (by omega:b₀<2130706433) hUg
   exact small R b₀ a hf hb (by omega) hmem hunk (hder.hOA hd hU hu' (hu.agv.trans hb'))
 by_cases hY:Y₀∈G
 · have hm:=apa hh.prime.ne_top hY hy
   let i:=Y₀.vars.max' hm
   have hi':i∈Y₀.vars:=max'_mem _ _
   have hlaw:Law Y₀ i 197 84:=
    ⟨acP hh₁.aGe,hh₁.hO7,fun _ ha=>le_max' _ _ ha⟩
   obtain⟨F,k',t,hF,_,h₁,h₂,h₃,h₄⟩:=
    hlaw.trace hi' (Derived.base (d:=d) (H:=Y₀)) (by decide:197<2130706433) hh.prime.ne_top hY
   obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=hh.avF he hj.aeW Dp hF h₂ h₃ h₄
   exact small R 197 a hf Dp (by omega) hmem hunk
    (hder.hOA hd hy' hy'' (hlaw.agv.trans Dp))
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh.full he hj.aeW (by omega) hu hi (by omega:b₀<2130706433) hUg
 refine⟨dOB X₀ Y₀,R,Y₀*pderiv 3 R,b₀,a,hf,hb',by omega,hmem,hunk,
  hder.hOA hd hU hu' (hu.agv.trans hb'),hh₁.data hs hv,
  ?_,?_,hh.prime.mul_notMem hY hunk,⟨?_,?_⟩,?_⟩
 · rw[he.first,hO6];exact hh₁.one d hs
 · rw[he.second,hO6];exact hh₁.idx d hv
 · rw[he.first];exact(hh₁.aGe.mul ((abo.acJ hf.agv).pd 3)).mono (by omega)
 · rw[he.second];exact(hh₁.hO7.mul (hf.index.pd 3)).mono (by omega)
 rw[hO6]
 intro z hz hx
 rw[map_mul] at hx
 exact⟨right_ne_zero_of_mul hx,regular (hj.aeW z hz) (left_ne_zero_of_mul hx) (hrel z hz)⟩
theorem afR.hLW[CharP E 2130706433]
  (hjet:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:af0 B₀ l s v₀)(hι:ι=(afd E).comp κ₀)(hd':afS k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.agK≤75359)(hl:l≤34000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:394≤ s)(hv:169≤v₀)(hs':s≤395)
  (hu:Law U 3 b₀ w₀)(mode:(b₀≤198∧w₀≤87)∨ ∃X₀ Y₀ w₂,Bounds X₀ Y₀∧Y₀≠0 ∧
   ayJ k w₂ Y₀∧w₂≤1100000000 ∧
   ∀z∈T,24*eval (j₀ z) X₀=eval (j₀ z) Y₀*d (j₀ z 3))
  (hi:3∈U.vars)(hb':b₀≤251)(hw':w₀≤109)(hq:Prime U)
  (hU:ayJ k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧abo Fin.val 3284 V ∧
   aeU k V∧ ∀z∈T,eval (j₀ z) V=0):
  aeR (B₀.aeX E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (4141914119/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hc':=hr.aay.2.2.2.1
 have hc:r.c+1≤117765:=by have:=hr.anE;omega
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 obtain⟨ad3,_,hend⟩:=Trace.hOs (l:=l) hc
 intro P hP hprime hdim
 let W₀:=agn P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(34000/l)
 let M₀:=coeff (B₀.aeX E) P 2
 have hm:0≤M₀:=amq hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=ago
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(agr.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:aeR (B₀.aeX E) P W₀ j₀ (fun _=>1) 1 C₀:=by
  rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hrel⟩
  · exact((hj.curve hu hi (by omega:b₀<2130706433) he (by omega) (by omega) hr
     (by omega) (by omega)).restrict hP)
  exact hh₁.avr (I₀:=P) hj he hs hv hy
   (fun z hz=>hrel z (hW hz)) hr (by omega) (by omega)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←agp]
 have hdir:4141678589/(l:ℚ)^2≤4141914119/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact af5 hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (ad3.trans hdir) hm)
 have hh₀:afQ B₀ P W₀ j₀ s v₀ l C₀ 34000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨A,R,L,b₁,a,hf,hb₁,ha₁,hmem,hunk,hRk,hdata,h₁,h₂,hL,hcostL,hreg⟩:=
  hh₀.hPg he hj hs hv hd' hu hi hb' hw' hU hu' hbase
   (mode.imp_right (by
    rintro ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅⟩
    exact⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,fun z hz=>h₅ z (hW hz)⟩))
 let S₀:=W₀.filter (fun z=>eval (j₀ z) L≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 refine af5 ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hL
  (hcostL.allowed he.pos he.horizontal he.vertical) ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact af5 hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ad3 hm)
 have hheavy:afQ B₀ P S₀ j₀ s v₀ l C₀ 34000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.hPc (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
  (hOc.hOt he (by omega) (by omega) hr hmax (by omega)) hheavy hq hbase hi hu hb' hw'
  hdata h₁ h₂ (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).2)
  hV hVd hVw (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).1) hf hb₁ ha₁
  hRk (hU.hOA hu' (hu.agv.trans hb')) hVk
end aaa
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.be3.hKR
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
open ProximityPrize.Benchmark abk.Protocol
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {F G:MvPolynomial Coord E} {x:Coord→E} {w:Coord→ℕ}
 {T:Finset K} {f:Family} {ι:K →+* E} {u:E}
 {j:K→ Coord→E} {B:Box Coord}
 {a b c s v l m n:ℕ}
section
variable {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 {ρ:K →+* k} {A Q:ahI k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ f
theorem Result.aay (h:Result ρ f A Q):Bounds (toE A) (toE Q):=by
 refine⟨abo.acJ ?_,?_,abo.acJ ?_,?_⟩
 · rw[ajn];exact h.left.1
 · have hh:=h.left.2
   rw[←ajo (E:=E)] at hh
   exact fun a ha=>(Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh
 · rw[ajn];exact h.right.1
 · have hh:=h.right.2
   rw[←ajo (E:=E)] at hh
   exact fun a ha=>(Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh
theorem Result.law (h:Result ρ f A Q) (hd:afS k d):
  ∀z∈f.aaR,24*eval (jets z) (toE A)=eval (jets z) (toE Q)*d (jets z 3):=by
 intro z hz
 let L:=(f.g z).map ρ
 change 24*eval (point E L) (toE A)=eval (point E L) (toE Q) *
   d (algebraMap (Polynomial k) E (state L 3))
 rw[aK0,aK0,hd,←map_ofNat (algebraMap (Polynomial k) E),
  ←map_mul,←map_mul]
 exact congrArg _ ((h.akt z hz).trans (mul_comm ..))
end
end aaa.adI.be3.hKR
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] [Infinite E] [CharP E 2130706433]
 {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E} {x:Coord→E}
 {B:Box Coord} {b u i j m n a w q r t z l v:ℕ}
 {f:Family} {T S:Finset K} {y:K→ Coord→E} {e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open aaq adI
namespace Full
variable (h:Full f y H b u T)
include h
open adI.be3.hKR
theorem hLZ (mini:aCO f.aaR y 7619 3284 7619 (aEs k f.aaR y 7619) hL8) (new:aCO f.aaR y 144500 63000 144500 (fun _ _=>True) hLV) (g:Concrete k f y) (hp:aB4 D f.aaR y 144500 63000 0 0 0)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H})) (hR:ayJ k m H)
  (hm:m≤1100000000) (he:hLR b u) (hu:u≤109)
  (mode:(b≤198∧u≤87)∨ ∃F G q,Bounds F G∧G≠0∧ayJ k q G ∧
   q≤1100000000∧ ∀z∈f.aaR,24*eval (y z) F=eval (y z) G*g.d (y z 3)):
  T.card≤a6m b u:=by
 obtain⟨n,h₀,hnn,hs₀,he⟩:=he
 refine le_trans (le_of_lt ?_) hnn
 have hx:=mini.aEn (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) Dp hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine hLA.aEz he new hp h.toTypeCap h.active h.derivative ha
  (by norm_num) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.afN x (hS hx)) ?_
 intro B l s ht e ho hw
 have hj:=g.afc (hS.trans h.inside)
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 have he:af0 B l 394 169:=ht.speed
 have ha:=ht.scale
 have hc:g.rate.c+1≤117765:=by have:=g.afn.anE;omega
 have hn':=g.properties.length
 have hx':=g.afn.aay.2.2.1
 have hβ:=g.afn.aay.2.2.2.2.2.2.2.2.2.1
 have he':=g.afn.aay.2.2.2.1
 have hs₁:=h.small
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 refine⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact hj.hLW he hι g.properties.deriv g.properties.char g.afn
    (by omega) g.properties.upper g.afn.af6 ht.scale ht.auB
    (he.vertical.trans ht.toRoom.flat.le) Dp Dp Dp
    (h.toTypeCap.model ht.toRoom).law
    (mode.imp_right (by
     rintro ⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,h₅⟩
     exact⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,fun z hz=>h₅ z (h.inside (hS hz))⟩))
    h.active h.small hu h.prime hR hm
    ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩
 rcases mode with ⟨hb,hu'⟩ | ⟨X₀,Y₀,q,hb,hg,hG,hq,hlaw⟩
 · exact(hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
    (by omega) he (by omega) (by omega) g.afn (by omega) (by omega)).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
 exact(hb.avr hj he Dp Dp hg
  (fun z hz=>hlaw z (h.inside (hS hz))) g.afn (by omega) (by omega)).mono
  (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
end Full
end aaa.aeP
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Raw
open MvPolynomial Finset abk.Geometry abk.agR aae
open scoped Classical
local notation "Coord" => Fin 4
variable {k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] {b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open aeP abk.Protocol
variable {f:Family} {y:K→ Coord→E} {T S₀:Finset K}
 {W:aEl} {D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433] [Infinite E]
open aaq
theorem hLO (hF:F≠0) (hG:G≠0):
  a6m F.totalDegree (index F)+a6m G.totalDegree (index G) ≤
  a6m (F*G).totalDegree (index (F*G)):=by
 rw[totalDegree_mul_of_isDomain hF hG,aGc hF hG]
 have h₀:=aGb F
 have h₁:=aGb G
 unfold a6m
 omega
theorem hL7 (hr:R≠0)
  (hj:Set.InjOn (fun z=>y z 0) (T:Set K))
  (h:∀H,Atom R H→(aPx y T H).card≤a6m H.totalDegree (index H)):
  (aPx y T R).card≤R.totalDegree+a6m R.totalDegree (index R):=by
 induction R using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact False.elim (hr rfl)
 | h₂ F hF=>simp[aPz hF]
 | h₃ F H hF hp ih=>
  have h₀:(aPx y T H).card≤H.totalDegree+a6m H.totalDegree (index H):=by
   rcases Nat.eq_zero_or_pos (index H) with he|he
   · exact(aPA hp he hj).trans (Nat.le_add_right ..)
   exact(h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
  have h₁:=ih hF (fun G hG=>
   h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
  rw[aPy]
  have h₃:=hLO hp.ne_zero hF
  have h₄:=totalDegree_mul_of_isDomain hp.ne_zero hF
  exact(card_union_le ..).trans (by omega)
end aaa.Raw
end
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable {fam:Family} {ρ:K →+* k} {z:K}
variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
variable {p q:ℕ}
open be3.hKR
def hLN (g:Concrete k fam jets):Prop:=
 ∃(X₀ Y₀:MvPolynomial Coord E) (w:ℕ),Bounds X₀ Y₀∧Y₀≠0∧ayJ k w Y₀ ∧
  w≤1100000000∧ ∀z∈fam.aaR,24*eval (jets z) X₀=eval (jets z) Y₀*g.d (jets z 3)
set_option maxHeartbeats 3200000 in
theorem a6g (ρ:K →+* k) (fam:Family) (fit:ajh fam 131961) (g:Concrete k fam (ajD E ρ fam)):
  ∃F,hLL ρ fam F E∧((F.totalDegree≤198∧Raw.index F≤87)∨hLN (ρ:=ρ) g):=by
 obtain⟨A,Q,h⟩:=hK9 ρ fam fit
 by_cases hQ:Q=0
 · subst Q
   have hn:A≠0:=h.akE.resolve_right (by simp)
   refine⟨A,⟨hn,h.left.1.trans Dp,h.left.2.trans Dp,h.fh.trans Dp,?_⟩,
    Or.inl h.left⟩
   intro z hz
   have hh:=h.law g.properties.deriv z hz
   rw[map_zero,map_zero,zero_mul] at hh
   have h₂:(24:E)≠0:=by
    simpa only[Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr Dp
   exact(mul_eq_zero.mp hh).resolve_left h₂
 obtain⟨F,hF⟩:=cfW (E:=E) ρ fam fit
 have hQ':toE Q≠0:=(map_ne_zero_iff _ (MvPolynomial.map_injective _
  (IsFractionRing.injective (Polynomial k) E))).mpr hQ
 exact⟨F,hF,Or.inr ⟨toE A,toE Q,147*178276-131961,h.aay,hQ',
  aze (aFw.mp h.gh.le),by decide,h.law g.properties.deriv⟩⟩
theorem hLL.a6f (h:hLL ρ fam F E) (hc:fam.aaR.card=264940000000000000)
  (fit:ajh fam 131961) (g:Concrete k fam jets)
  (mode:(F.totalDegree≤198∧Raw.index F≤87)∨hLN g):
  ∃H,Atom F H∧((Raw.index H≤12∧H.totalDegree≤aSA.limit (Raw.index H)) ∨
   Edge H.totalDegree (Raw.index H)) ∧
   a6m H.totalDegree (Raw.index H)<(akt fam jets H).card:=by
 by_contra! no
 have cap (H) (hH:Atom F H):(aPx jets fam.aaR H).card≤a6m H.totalDegree (Raw.index H):=by
  by_contra! hn
  have hl:aSE.agx (Raw.index H)<(akt fam jets H).card:=by
   have hle:aSE.agx (Raw.index H)≤a6m H.totalDegree (Raw.index H):=by
    have hd:=aGb H
    change 2000*Raw.index H*1000000000000≤(1980*max (Raw.index H) (3*H.totalDegree-644)+137*H.totalDegree)*1000000000000
    omega
   exact hle.trans_lt hn
  have hg:aPg fam jets F 1 H aSE:=by
   refine⟨hH,by simpa using hH.divides,?_⟩
   rw[aPT]
   exact hl
  have hd:=asc.one (W:=aSE) fam jets F rfl rfl
  have hq:=fun x hx=>(aPS.mp (show x∈agI fam jets 1 H from hx)).1.2
  have hx:=(aFU h.ne hH.divides).trans h.low
  have hi:=(aGa h.ne hH.divides).trans h.thin
  have hu:ayJ k (186*178276) (toE H):=
   aze (aFw.mp ((aFv _ h.ne hH.divides).trans h.head.le))
  obtain⟨hf,ha,_⟩:=aSv.valid.focus g hg.aPw hd.aE7 hq hg.positive
   (by change H.totalDegree+0≤251;omega) (by change Raw.index H+0≤109;omega)
   hu Dp hg.aaS.le
  have low:=hf.low
  have he:aSA.limit (Raw.index H)<H.totalDegree:=by
   by_contra! hh
   have small:Raw.index H≤12:=by
    by_contra! hbig
    have hu:aSA.limit (Raw.index H)=0:=by
     unfold aSA aEl.limit
     rw[List.getElem?_eq_none (by simp;omega)]
     rfl
    exact hH.degree_pos.not_ge (hh.trans hu.le)
   exact(no H hH (Or.inl ⟨small,hh⟩)).not_gt hn
  by_cases hover:65≤Raw.index H∧hMc (Raw.index H)<H.totalDegree
  · have htest:=hLT.sound hLS hover.1 hi (aGb H) hover.2 hx low
    have hh:=hf.hLZ (hL9 ρ fam (fun {_} hz=>fit _ hz))
     (hLQ Biv.hLX ρ fam (fun {_} hz=>fit _ hz))
     g hd.aE7 hq ha hu Dp htest hi
     (mode.imp_left (fun hsmall=>⟨(aFU h.ne hH.divides).trans hsmall.1,
      (aGa h.ne hH.divides).trans hsmall.2⟩))
    rw[aPT] at hh
    exact hn.not_ge hh
  by_cases hmid:42≤Raw.index H∧Raw.index H≤64∧198≤H.totalDegree
  · have hh:=hf.hL3 (hL9 ρ fam (fun {_} hz=>fit _ hz))
     (hLQ Biv.hLX ρ fam (fun {_} hz=>fit _ hz))
     g hd.aE7 hq ha hu Dp hmid.1 hmid.2.1 hmid.2.2 hx
    rw[aPT] at hh
    exact hn.not_ge hh
  have clear:a6b (Raw.index H)≤H.totalDegree∧H.totalDegree≤hMc (Raw.index H):=by
   by_contra! hbad
   have hw:=hLY low hi
   have hd:=aGb H
   split at hw
   · exact(no H hH (Or.inr ⟨low,by omega,hd,he,by omega⟩)).not_gt hn
   · split at hw
     · exact(no H hH (Or.inr ⟨low,by omega,hd,he,by omega⟩)).not_gt hn
     · omega
  obtain⟨n₀,hpos,hle,Hstart⟩:=hL5.sound hL6 low low hi clear.1 clear.2
  have hh:=hf.hL4 (hL9 ρ fam (fun {_} hz=>fit _ hz))
   (hLQ Biv.hLX ρ fam (fun {_} hz=>fit _ hz))
   g hd.aE7 hq ha hu Dp hpos Hstart low
  rw[aPT] at hh
  exact hn.not_ge (hh.le.trans hle)
 have ht:=hL7 h.ne g.jets.values cap
 have he:aPx jets fam.aaR F=fam.aaR:=filter_true_of_mem h.afN
 rw[he,hc] at ht
 change 264940000000000000≤F.totalDegree+(1980*max (Raw.index F) (3*F.totalDegree-644)+137*F.totalDegree)*1000000000000 at ht
 have:=h.low
 have:=h.thin
 omega
end aaa.adI
end
end
end
