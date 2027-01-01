import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.Grid01
import ProximityPrize.SubmissionLower.SurfacePersist
import ProximityPrize.SubmissionLower.Arc014
import ProximityPrize.SubmissionLower.PlaneCurve
import ProximityPrize.SubmissionLower.JointTable
import ProximityPrize.SubmissionLower.EntryPocket
import ProximityPrize.SubmissionLower.Slateord7_3
import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.Arc052
import ProximityPrize.SubmissionLower.OrdinaryGrid
import ProximityPrize.SubmissionLower.FourthEquation
import ProximityPrize.SubmissionLower.BevelRetries
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
section
-- ShortSum
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ShortCut
open Finset
open scoped Classical
variable{i j m n r s t y:ℕ}
/-- The integral and its upper endpoint differ by at most one initial height. -/
theorem wedge_sum(h:r≤4*n):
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
def reserve(y r j s:ℕ):=if y≤ s+j then r-y-4*(s+j-y) else 0
theorem reserve_sum(hy:y≤1200)(hj:j<y):
  (∑s∈range (1642-j),(reserve y r j s:ℤ)) =
   ∑s∈range ((1642-j)-(y-j)),((r-y-4*s:ℕ):ℤ):=by
 conv_lhs=>rw[show(1642-j)=y-j+((1642-j)-(y-j)) by omega,sum_range_add]
 rw[sum_eq_zero (f:=fun s=>(reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
 · refine sum_congr rfl fun s hs=> ?_
   rw[reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
 intro s hs
 rw[mem_range] at hs
 rw[reserve,ite_eq_right (by omega),Nat.cast_zero]
/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income(y r j:ℤ):=j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower(hy:y≤1200)(hr:1349≤r)(hr':r≤2053)(hj:j<y):
  income y r j≤16 * ∑_d∈range (j/2+1), ∑s∈range (1642-j),
   ((release r j s:ℤ)-(reserve y r j s:ℤ)):=by
 rw[sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
 obtain⟨h₁,_⟩:=wedge_sum (r:=r-j) (n:=(1642-j)) (by omega)
 obtain⟨_,h₂⟩:=wedge_sum (r:=r-y) (n:=(1642-j)-(y-j)) (by omega)
 unfold income release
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
def prefixIncome(y r l:ℤ):=
 6*l*(l-1)*r^2-4*r*l*(l-1)*(2*l-1)+3*l^2*(l-1)^2-
  (6*l*(l-1)+24*l)*((r-y)^2+8*(r-y))
theorem row_sum(y r:ℤ)(l:ℕ):
  12*(∑j∈range l,income y r j)=prefixIncome y r l:=by
 induction l with
 | zero=>simp[prefixIncome]
 | succ l ih=>
  rw[sum_range_succ,mul_add,ih,Nat.cast_succ]
  unfold prefixIncome income
  ring
def allIncome(y r n:ℤ):ℤ:=
 let f:=fun i=>prefixIncome y (r+i) y
 6*n*f 0+3*n*(n-1)*(f 1-f 0)+n*(n-1)*(n-2)*(f 2-2*f 1+f 0)
theorem total_sum(r y n:ℕ):
  72*(∑i∈range n, ∑j∈range y,income y ((r+i:ℕ):ℤ) j)=allIncome y r n:=by
 induction n with
 | zero=>simp[allIncome]
 | succ i ih=>
  rw[sum_range_succ,mul_add,ih,show(72:ℤ)=6*12 by norm_num,mul_assoc,row_sum]
  unfold allIncome prefixIncome
  push_cast
  ring
def notch(i:ℕ):=
 if i<63 then 1200 else
 if i<136 then 1129 else
 if i<220 then 1048 else
 if i<317 then 953 else
 if i<429 then 843 else
 if i<557 then 714 else 557
theorem notch_hi(i:ℕ):notch i≤1200:=by
 unfold notch
 split_ifs<;>decide
theorem notch_mono:Antitone notch:=by
 intro i j hij
 unfold notch
 split_ifs<;>omega
def gainRow(i:ℕ):= ∑j∈range (notch i),income (notch i) ((1349+i:ℕ):ℤ) j
theorem add_band(a n y:ℕ)(ok:∀i<n,notch (a+i)=y):
  72*(∑i∈range (a+n),gainRow i) =
   72*(∑i∈range a,gainRow i)+allIncome y (1349+a:ℕ) n:=by
 rw[sum_range_add,mul_add, ←total_sum]
 refine congrArg (_ + ·) (congrArg (72 * ·) (sum_congr rfl fun i hi=> ?_))
 rw[gainRow,ok i (mem_range.mp hi), ←Nat.add_assoc]
theorem credit:16*8947782165515≤ ∑i∈range 704,gainRow i:=by
 have step0:=add_band 0 63 1200 (by intro i h;unfold notch;split_ifs<;>omega)
 have step1:=add_band 63 73 1129 (by intro i h;unfold notch;split_ifs<;>omega)
 have step2:=add_band 136 84 1048 (by intro i h;unfold notch;split_ifs<;>omega)
 have step3:=add_band 220 97 953 (by intro i h;unfold notch;split_ifs<;>omega)
 have step4:=add_band 317 112 843 (by intro i h;unfold notch;split_ifs<;>omega)
 have step5:=add_band 429 128 714 (by intro i h;unfold notch;split_ifs<;>omega)
 have step6:=add_band 557 147 557 (by intro i h;unfold notch;split_ifs<;>omega)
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
theorem total_bound:
  (8947782165515:ℤ) ≤
   ∑i∈range 704, ∑j∈range (notch i), ∑_d∈range (j/2+1), ∑s∈range (1642-j),
    ((release (1349+i) j s:ℤ)-(reserve (notch i) (1349+i) j s:ℤ)):=by
 have hh:=credit
 unfold gainRow at hh
 have h:=sum_le_sum (s:=range 704) (fun i hi=>
  sum_le_sum (s:=range (notch i)) (fun j hj=>row_lower (r:=1349+i) (notch_hi i)
   (by omega) (by rw[mem_range] at hi;omega) (mem_range.mp hj)))
 simp only[←Finset.mul_sum] at h
 exact le_of_mul_le_mul_left (hh.trans h) (by decide:(0:ℤ)<16)
end Aster71.Contact.ShortCut
end
end
section
-- ShortCost
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section ShortCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ShortCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
@[irreducible] def allBox:=entries 7619 3284 3284
def headroom(n g:ℕ):=n≤6915∨g≤3284-notch (7619-n)
@[irreducible] def kept:=allBox.filter fun x=>headroom x.degree (x 1+x 2+x 3)
def old(x:Shape):=loss 3284 3284 5684 x
def newFee(x:Shape):=
 if x.degree≤6915 then old x else
 max (old x) (5684-(x 0+3*(3284-notch (7619-x.degree)-(x 1+x 2+x 3))))
def paid(x:Shape):=if x∈kept then newFee x else 0
def diff(x:Shape):ℤ:=(old x:ℤ)-(paid x:ℤ)
theorem full_cost(x:Shape):5684-(x 0+3*(3284-ord x))≤old x:=by
 rw[ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
 exact Nat.sub_le_sub_left (Nat.add_le_add_left
  (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _
abbrev Tag:=Σ _i:ℕ,Σ _j:ℕ,ℕ×ℕ
@[irreducible] def gridSet:Finset Tag:=
 (range 704).sigma fun i=>(range (notch i)).sigma fun j=>
  range (j/2+1) ×ˢ range (1642-j)
def point(i j d s:ℕ):Shape:=
 vec (4335-i+s+j) (3284-s-2*j+d) (j-2*d) d
def toPoint(z:Tag):=point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint(x:Shape):Tag:=
 ⟨7619-x.degree,x 2+2*x 3,x 3,3284-ord x⟩
theorem box_iff:⟨i,j,d,s⟩∈gridSet↔
  i<704∧j<(notch i)∧d<j/2+1∧s<(1642-j):=by
 unfold gridSet
 simp only[mem_sigma,mem_product,mem_range]
theorem point_props(hi:i<704)(hj:j<(notch i))(hd:d<j/2+1)
  (hs:s<(1642-j)):
  (point i j d s).degree=7619-i∧ord (point i j d s)=3284-s ∧
  point i j d s 1+point i j d s 2+point i j d s 3=3284-s-j:=by
 have hn:=notch_hi i
 rw[deg_eq,ord_eq]
 change 4335-i+s+j+(3284-s-2*j+d)+(j-2*d)+d=7619-i ∧
  3284-s-2*j+d+2*(j-2*d)+3*d=3284-s ∧
  3284-s-2*j+d+(j-2*d)+d=3284-s-j
 omega
theorem grid_inverse{z:Tag}(hz:z∈gridSet):fromPoint (toPoint z)=z:=by
 rcases z with ⟨i,j,d,s⟩
 obtain⟨hi,hj,hd,hs⟩:=box_iff.mp hz
 obtain⟨ha,hw,_⟩:=point_props hi hj hd hs
 change fromPoint (point i j d s)=_
 have hn:=notch_hi i
 rw[fromPoint,ha,hw]
 change (⟨7619-(7619-i),j-2*d+2*d,d,3284-(3284-s)⟩:Tag)=_
 rw[show 7619-(7619-i)=i by omega,show j-2*d+2*d=j by omega,
  show 3284-(3284-s)=s by omega]
theorem mapped:gridSet.image toPoint⊆allBox:=by
 intro x hx
 obtain⟨⟨i,j,d,s⟩,hz,rfl⟩:=mem_image.mp hx
 obtain⟨hi,hj,hd,hs⟩:=box_iff.mp hz
 obtain⟨ha,hw,_⟩:=point_props hi hj hd hs
 rw[allBox]
 refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
 have hn:=notch_hi i
 change d≤3284
 omega
theorem covered(hx:x∈allBox)(ht:6915<x.degree)
  (hj:x 2+2*x 3<notch (7619-x.degree))(hs:3284-ord x<1642-(x 2+2*x 3)):
  x∈gridSet.image toPoint:=by
 have hn:=notch_hi (7619-x.degree)
 rw[allBox] at hx
 obtain⟨ha,hw,_⟩:=entry.mp hx
 refine mem_image.mpr ⟨fromPoint x,box_iff.mpr (by omega),?_⟩
 simp only[fromPoint,toPoint,point]
 rw[deg_eq,ord_eq]
 rw[deg_eq] at ht ha
 rw[ord_eq] at hs hw
 have he:vec (x 0) (x 1) (x 2) (x 3)=x:=by
  ext j
  fin_cases j<;>rfl
 refine Eq.trans ?_ he
 congr 1<;>omega
theorem off_grid(hx:x∈allBox)(hz:x∉gridSet.image toPoint):
  0≤diff x:=by
 have ho:=full_cost x
 have hw:=(entry.mp (show x∈entries 7619 3284 3284 by rwa[allBox] at hx)).2.1
 rw[diff,paid]
 split
 · rename_i hk
   rw[kept] at hk
   obtain⟨_,hg⟩:=mem_filter.mp hk
   rw[newFee]
   split
   · omega
   rename_i ht
   have h:=fun h₁ h₂=>hz (covered hx (by omega) h₁ h₂)
   have hn:=notch_hi (7619-x.degree)
   unfold headroom at hg
   have he:=deg_eq x
   simp only[ord_eq] at h ho hw
   by_cases hj:x 2+2*x 3<notch (7619-x.degree)
   · have hs:1642-(x 2+2*x 3)≤3284-(x 1+2*x 2+3*x 3):=le_of_not_gt (h hj)
     omega
   omega
 omega
theorem on_grid(hi:i<704)(hj:j<(notch i))(hd:d<j/2+1)
  (hs:s<(1642-j)):
  (release (1349+i) j s:ℤ)-(reserve (notch i) (1349+i) j s:ℤ)≤diff (point i j d s):=by
 obtain⟨ha,hw,hg⟩:=point_props hi hj hd hs
 have ho:=full_cost (point i j d s)
 rw[hw] at ho
 have hj₀:point i j d s 0=4335-i+s+j:=rfl
 rw[hj₀] at ho
 have h₀:point i j d s∈allBox:=mapped
  (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
 have hn:=notch_hi i
 have hi₀:7619-(7619-i)=i:=by omega
 have hk:point i j d s∈kept↔(notch i)≤ s+j:=by
  rw[kept,mem_filter,headroom,ha,hg,hi₀]
  exact⟨fun h=>by omega,fun h=>⟨h₀,by omega⟩⟩
 rw[diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega:¬7619-i≤6915)]
 by_cases h:(notch i)≤ s+j
 · rw[ite_eq_left h,ite_eq_left (hk.mpr h)]
   omega
 rw[ite_eq_right h,ite_eq_right (mt hk.mp h)]
 omega
theorem cost_drop:
  (8947782165515:ℤ)≤ ∑x∈allBox,diff x:=by
 have hh:Set.InjOn toPoint ↑gridSet:=fun x hx y hy h=>
  (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
  mapped (fun _ hx hn=>off_grid hx hn))
 rw[sum_image hh]
 refine le_trans ?_ (show(∑i∈range 704, ∑j∈range (notch i), ∑d∈range (j/2+1), ∑s∈range (1642-j),diff (point i j d s))≤ ∑z∈gridSet,diff (toPoint z) from ?_)
 swap
 · unfold gridSet
   simp only[Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
 refine total_bound.trans (sum_le_sum fun i hi=>sum_le_sum fun j hj=>
  sum_le_sum fun d hd=>sum_le_sum fun s hs=> ?_)
 exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)
theorem charge_drop:
  8947782165515 + ∑x∈kept,newFee x≤cost 7619 3284 3284 5684:=by
 have h:=cost_drop
 have hp: ∑x∈allBox,paid x= ∑x∈kept,newFee x:=by
  have hk:kept⊆allBox:=by rw[kept];exact filter_subset _ _
  rw[←sum_subset hk (f:=paid) (fun x _ hx=>by rw[paid,ite_eq_right hx])]
  exact sum_congr rfl fun x hx=>by rw[paid,ite_eq_left hx]
 rw[show cost 7619 3284 3284 5684= ∑x∈allBox,old x from by rw[allBox];rfl,←hp]
 unfold diff at h
 rw[sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
 omega
end Aster71.Contact.ShortCut
end
end ShortCost
section ShortBridge
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.ShortCut
open Aster71.Contact.UpperCut (lost_bound skipped skipped_iff)
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def offset (n : ℕ) := if n ≤ 6915 then 0 else n-(3284-notch (7619-n))
def tiles:=kept
theorem tile:x∈tiles↔x.degree≤7619∧ord x≤3284 ∧
  x 3≤3284∧headroom x.degree (x 1+x 2+x 3):=by
 rw[tiles,kept,allBox,mem_filter,entry,headroom]
 tauto
def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 Tickets.fee 3284 3284 (m-i) (x 0-i) (x 1) (x 2) (x 3)
def bill(m:ℕ):= ∑x∈tiles,charge m x
def keys(m:ℕ):=tiles.sigma (fun x=>range (charge m x))
theorem keys_card(m:ℕ):(keys m).card=bill m:=by
 simp[keys,card_sigma,bill]
def targets(α:k)(m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys m)=>col α m j.val.1 j.val.2)
instance finite_targets:Module.Finite k (targets α m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem targets_bound(α:k)(m:ℕ):
  finrank k (targets α m)≤bill m:=by
 rw[targets,←keys_card,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem key_mem(hx:x∈tiles)(hi:i<charge m x)(α:k):
  col α m x i∈targets α m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem raw_tile(α:k)(h m:ℕ)(ha:a+b+c+d≤7619)(hw:b+2*c+3*d≤3284)
  (hd:d≤3284)(htop:headroom (a+b+c+d) (b+c+d)):project α m ((unitJet α).raw h a b c d)∈targets α m:=by
 let q:=a+b+c+d
 let i:=offset q
 have hi:i≤a:=by
  unfold i offset q
  unfold headroom at htop
  split<;>omega
 let J:=unitJet α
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
   rw[project_zero]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
   change lineX α^m∣ _ at hh
   rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤3284→d≤3284 →
   h<Tickets.fee 3284 3284 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (raw_hom ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
    · have he':headroom (i+a+b+c+d) (b+c+d):=by
       have:q≤6915∨i=q-(3284-notch (7619-q)):=by unfold i offset;split<;>omega
       unfold headroom
       rw[heq]
       omega
      have hq:q≤7619:=ha
      rw[deg_eq,ord_eq]
      exact⟨show i+a+b+c+d≤7619 by omega,hw,hd,he'⟩
    rw[charge,deg_eq]
    change h<Tickets.fee 3284 3284 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=Tickets.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (raw_hom ..)] at hh
theorem raw_times(α:k)(h m:ℕ)(ha:a+b+c+d≤7619)(hw:b+2*c+3*d≤3284)
  (hd:d≤3284)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(unitJet α).raw h a b c d)∈targets α m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←inner_smul,map_smul]
  exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hd htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
    Q*(unitJet α).raw (h+1) a b c d+α•(Q*(unitJet α).raw h a b c d):=by
   rw[raw_succ,inner_smul,lineX,localX,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_times(α β:k)(m:ℕ)(ha:a+b+c+d≤7619)(hw:b+2*c+3*d≤3284)
  (hd:d≤3284)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=raw_times α 0 m (a:=i) (by omega:i+b+c+d≤7619) hw hd
  (by
   rcases htop with hl|hg
   · exact Or.inl (by omega)
   exact Or.inr (hg.trans (Nat.sub_le_sub_left (notch_mono
    (show 7619-(a+b+c+d)≤7619-(i+b+c+d) by omega)) 3284)))
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[unitJet,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem mono_tile(α β:k)(m:ℕ)(hx:x∈tiles)(P:Polynomial k):
  channel α β m (monomial x P)∈targets α m:=by
 obtain⟨ha,hw,hl,htop⟩:=tile.mp hx
 rw[deg_eq] at ha
 rw[ord_eq] at hw
 rw[deg_eq] at htop
 change project α m (tube α β (monomial x P))∈_
 rw[mono_eq]
 simp only[map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
 have ht:=shifted_times α β m ha hw hl htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
variable{ι:Type}{pin msg:ι→k}
def collect(k:Type)[Field k](d n:ℕ):=
 seriesSpace k tiles (fun x=>n-d*x.degree)
def heightSum(d n:ℕ):= ∑x∈tiles,(n-d*x.degree)
instance collect_finite:Module.Finite k (collect k d n):=space_finite
theorem collect_physical:collect k d n≤physical k 7619 3284 3284 d n:=by
 intro F hF
 apply series_mem.mpr
 intro x hx
 obtain⟨ha,hb⟩:=series_mem.mp hF x hx
 rw[tiles,kept,allBox] at ha
 exact⟨(mem_filter.mp ha).1,hb⟩
theorem collected(α β:k)(m d n:ℕ):
  (collect k d n).map (channel α β m)≤targets α m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>mono_tile α β m (series_mem.mp hF x hx).1 _
theorem estimate[Fintype ι](pin msg:ι→k)(m d n:ℕ):
  heightSum d n≤Fintype.card ι*bill m+finrank k (vault pin msg m 7619 3284 3284 d n):=by
 rw[show heightSum d n=finrank k (collect k d n) from (series_dim ..).symm]
 refine(simultaneous (P:=fun i=>Image (pin i) m) (V:=collect k d n)
  (W:=vault pin msg m 7619 3284 3284 d n) (fun i=>channel (pin i) (msg i) m)
  (fun G hG he=>mem_vault.mpr
   ⟨collect_physical hG,fun i=>channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)
/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem fee_lift(hx:x∈tiles):charge 5684 x≤newFee x:=by
 have h:=tile.mp hx
 unfold headroom at h
 rw[charge,newFee,old,loss]
 simp only[Tickets.fee,Tickets.saved,Tickets.gain,offset]
 rw[deg_eq] at h ⊢
 split
 · simp
 omega
theorem saving:bill 5684+8947782165515≤cost 7619 3284 3284 5684:=by
 rw[add_comm]
 refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx=>fee_lift hx)) _) ?_
 exact charge_drop
theorem corner_bound[Fintype ι](pin msg:ι→k)(d n:ℕ):
  columns 7619 3284 3284 d n+3*columns 7556 1199 1199 d n +
   3*columns 7483 1128 1128 d n +
   3*columns 7399 1047 1047 d n +
   3*columns 7302 952 952 d n +
   3*columns 7190 842 842 d n +
   3*columns 7062 713 713 d n +
   3*columns 6915 556 556 d n +
   Fintype.card ι*8947782165515 ≤
  3*columns 7619 1199 1199 d n +
   3*columns 7556 1128 1128 d n +
   3*columns 7483 1047 1047 d n +
   3*columns 7399 952 952 d n +
   3*columns 7302 842 842 d n +
   3*columns 7190 713 713 d n +
   3*columns 7062 556 556 d n +
   Fintype.card ι*cost 7619 3284 3284 5684 +
   finrank k (vault pin msg 5684 7619 3284 3284 d n):=by
 have he:=estimate pin msg 5684 d n
 have hs:=Nat.mul_le_mul_left (Fintype.card ι) saving
 rw[Nat.mul_add] at hs
 have hl0:=lost_bound (by decide:3284≤7556) (by decide:7556≤7619)
  (by decide:2084+1199+1=3284) d n
 have hl1:=lost_bound (by decide:3284≤7483) (by decide:7483≤7556)
  (by decide:2155+1128+1=3284) d n
 have hl2:=lost_bound (by decide:3284≤7399) (by decide:7399≤7483)
  (by decide:2236+1047+1=3284) d n
 have hl3:=lost_bound (by decide:3284≤7302) (by decide:7302≤7399)
  (by decide:2331+952+1=3284) d n
 have hl4:=lost_bound (by decide:3284≤7190) (by decide:7190≤7302)
  (by decide:2441+842+1=3284) d n
 have hl5:=lost_bound (by decide:3284≤7062) (by decide:7062≤7190)
  (by decide:2570+713+1=3284) d n
 have hl6:=lost_bound (by decide:3284≤6915) (by decide:6915≤7062)
  (by decide:2727+556+1=3284) d n
 have hx:(∑x∈allBox \ kept,(n-d*x.degree)) +
   heightSum d n=columns 7619 3284 3284 d n:=by
  have hk:kept⊆allBox:=by rw[kept];exact filter_subset ..
  rw[heightSum,tiles,sum_sdiff hk,columns,allBox]
 have hu:allBox \ kept⊆skipped 7619 3284 7556 2084 ∪
   skipped 7556 3284 7483 2155 ∪
   skipped 7483 3284 7399 2236 ∪
   skipped 7399 3284 7302 2331 ∪
   skipped 7302 3284 7190 2441 ∪
   skipped 7190 3284 7062 2570 ∪
   skipped 7062 3284 6915 2727:=by
  intro x h
  rw[kept,mem_sdiff,mem_filter] at h
  obtain⟨h,h'⟩:=h
  have hn:¬headroom x.degree (x 1+x 2+x 3):=fun g=>h' ⟨h,g⟩
  rw[allBox,entry] at h
  simp only[mem_union,skipped_iff]
  unfold headroom notch at hn
  split_ifs at hn<;>omega
 have hh:=sum_le_sum_of_subset_of_nonneg (f:=fun x=>n-d*x.degree)
  hu (fun _ _ _=>Nat.zero_le _)
 have sum_union_le (A B:Finset Shape) (f:Shape→ℕ):
   ∑x∈A ∪ B,f x≤ ∑x∈A,f x + ∑x∈B,f x:=by
  rw[←Finset.sum_union_inter (f:=f) (s₁:=A) (s₂:=B)]
  exact Nat.le_add_right ..
 have hm1:=sum_union_le (skipped 7619 3284 7556 2084)
  (skipped 7556 3284 7483 2155) (fun x=>n-d*x.degree)
 have hm2:=sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155)
  (skipped 7483 3284 7399 2236) (fun x=>n-d*x.degree)
 have hm3:=sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236)
  (skipped 7399 3284 7302 2331) (fun x=>n-d*x.degree)
 have hm4:=sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236 ∪ skipped 7399 3284 7302 2331)
  (skipped 7302 3284 7190 2441) (fun x=>n-d*x.degree)
 have hm5:=sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236 ∪ skipped 7399 3284 7302 2331 ∪ skipped 7302 3284 7190 2441)
  (skipped 7190 3284 7062 2570) (fun x=>n-d*x.degree)
 have hm6:=sum_union_le (skipped 7619 3284 7556 2084 ∪ skipped 7556 3284 7483 2155 ∪ skipped 7483 3284 7399 2236 ∪ skipped 7399 3284 7302 2331 ∪ skipped 7302 3284 7190 2441 ∪ skipped 7190 3284 7062 2570)
  (skipped 7062 3284 6915 2727) (fun x=>n-d*x.degree)
 omega
end Aster71.Contact.ShortCut
end
end ShortBridge
end
section
-- PrimeSupply
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4800000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Contact.ShortCut
open Aster71.Biv Module
theorem firstRank:∀{K₀ I:Type} [Field K₀][Fintype I](pin msg:I→K₀),
  Fintype.card I=262144 →
   16116338473829753210≤finrank K₀ (vault pin msg 5656 7619 3284 3284 131994 (5656*178286)):=
 @Aster71.Bevel.Tilt.Mix.towerSmall
end Aster71.Contact.ShortCut
end
section
/-! The smaller interpolation scale produces an independent physical equation of degree at most 7619. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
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
def compactRow(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a j:ℕ)(F:MvPolynomial Coord E):=
 F.totalDegree≤a∧WeightCap Fin.val 110 F∧ShortEq k F∧ ∀x∈T,F∈thick (y x) j
def compactWitness(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a:ℕ)(H:MvPolynomial Coord E):=
 ∃F,F∉Ideal.span {H}∧F.totalDegree≤a∧WeightCap Fin.val 110 F∧ShortEq k F∧ ∀x∈T,eval (y x) F=0
theorem compactRow.lower(h:compactRow k T y a (j+1) F):compactRow k T y a j F:=
 ⟨h.1,h.2.1,h.2.2.1,fun x hx=>thick_anti _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩
theorem compactRow.diff(h:compactRow k T y a (j+1) F):compactRow k T y a j (pderiv 3 F):=by
 refine⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),short_partial h.2.2.1,fun x hx=>partial_thick 3 (h.2.2.2 x hx)⟩
 exact total_of_cap (((WeightCap.of_total h.1).pd _).mono (Nat.sub_le ..))
theorem compactRow.extract(h:compactRow k T y a (j+1) F)(hh:Prime H)
  (hd:pderiv 3 H≠0)(hj:j<2130706433)(hf:¬H^(j+1)∣F):
  compactWitness k T y a H:=by
 induction j generalizing F with
 | zero=>
  rw[zero_add,pow_one] at hf
  refine⟨F,fun he=>hf (Ideal.mem_span_singleton.mp he),h.1,h.2.1,h.2.2.1,fun x hx=> ?_⟩
  rw[←aeval_eq_eval,←thick_one]
  exact h.2.2.2 x hx
 | succ j ih=>
  by_cases hn:H^(j+1)∣F
  · exact ih h.diff (by omega) (drop_power hh hd (by omega) hj hf hn)
  exact ih h.lower (by omega) hn
theorem Supply.compactAux(h:Supply T y a w a (compactRow k T y a) σ)
  (hp:Prior D T y a w r t z)(hH:TypeCap H b u)(hd:pderiv 3 H≠0)
  (hc:IsRelPrime D H)(ha:a≤2130706433)
  (hs:(occupancy a w b u r t z a:ℚ)<σ):
  compactWitness k T y a H:=by
 obtain⟨j,hj,F,hF,hn⟩:=h.extra hp hH hc hs
 exact hF.extract hH.prime hd (hj.trans_le ha) hn
end Aster71.Layers
end
end
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
def freshSum:ℚ:=42457520162049006948398016/46292
def firstHeight(m j:ℕ):=m*178286-46292*j
def firstTier(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(m a w j:ℕ):=
 strata E (grid ρ) (word ρ fam) m a w 131994 (firstHeight m j)
theorem firstVault(hf:F∈vault (grid ρ) (word ρ fam) m a w w 131994 (firstHeight m j))
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994)
  (hz:z∈fam.labels):toE F∈thick (fieldJet E ρ fam z) (j+1):=by
 by_cases hh:0<firstHeight m j
 · obtain⟨hp,ha⟩:=mem_vault.mp hf
   have ht:=((physical_iff hh).mp hp).2
   exact sample_order (g:=46292) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
 rw[Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
 rw[hf,map_zero]
 exact zero_mem _
theorem firstStage(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994)(m a w j:ℕ):
  Stage fam.labels (fieldJet E ρ fam) a w (j+1) (firstTier E ρ fam m a w j):=by
 refine⟨strata_cap,?_⟩
 intro R hR z hz
 have hs:firstTier E ρ fam m a w j≤(thick (fieldJet E ρ fam z) (j+1)).restrictScalars E:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  exact firstVault hF hdeg hz
 exact hs hR
structure OpeningSurplus:Prop where
 two:∀{K₀ I:Type} [Field K₀] [Fintype I] (pin msg:I→K₀),
  Fintype.card I=262144 →
   42457520162049006948398016≤finrank K₀ (vault pin msg 107381 144500 63000 63000 131994 (107381*178286))
theorem firstRow(hf:F∈physical k 7619 3284 3284 131994 n)
  (hn:n≤5656*178286):ShortEq k (toE F):=by
 refine⟨F,10903,5656*178286+86*7619,⟨?_,?_⟩,by decide,rfl⟩
 · intro x hx
   obtain⟨he,ht⟩:=phys_mem.mp hf x hx
   have hd:=(entry.mp he).1
   omega
 intro x hx
 obtain⟨hd,hw,_⟩:=entry.mp (phys_mem.mp hf x hx).1
 exact Nat.add_le_add hd hw
theorem firstShort(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994)(j:ℕ):
  firstTier E ρ fam 5656 7619 3284 j ≤
   Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F}:=by
 apply Submodule.span_mono
 rintro _ ⟨F,hF,rfl⟩
 exact⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
  Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
  firstRow (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz=>firstVault hF hdeg hz⟩
theorem firstBill(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994)(m a w:ℕ):
  finrank k (vault (grid ρ) (word ρ fam) m a w w 131994 (m*178286)) ≤
   46292*∑j∈range a,finrank E (firstTier E ρ fam m a w j):=by
 apply tally (fun n=>finrank k (vault (grid ρ) (word ρ fam) m a w w 131994 n))
  (fun j=>finrank E (firstTier E ρ fam m a w j)) (m*178286) 46292 a
 · rw[vault_zero,finrank_bot]
 · exact fun j i hi=>strata_step hi
 obtain⟨z,hz,_⟩:=fam.pair
 rw[(firstStage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
def tinySum:ℚ:=16116338473829753210/46292
def early_supply(h:OpeningSurplus)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994):
  Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _=>True) freshSum where
 spaces:=firstTier E ρ fam 107381 144500 63000
 proper:=fun j _=>firstStage ρ fam hdeg 107381 144500 63000 j
 rows:=fun _ _ _ _=>Submodule.subset_span trivial
 lower:=by
  have hr:=(h.two (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (firstBill (E:=E) ρ fam hdeg 107381 144500 63000)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46292)
  unfold freshSum
  rw[mul_div_cancel₀ _ (by decide:(46292:ℚ)≠0)]
  exact_mod_cast hr
def tiny_supply(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994):
  Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
   (brief k fam.labels (fieldJet E ρ fam) 7619) tinySum where
 spaces:=firstTier E ρ fam 5656 7619 3284
 proper:=fun j _=>firstStage ρ fam hdeg 5656 7619 3284 j
 rows:=fun j _=>firstShort ρ fam hdeg j
 lower:=by
  have hr:=(ShortCut.firstRank (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (firstBill (E:=E) ρ fam hdeg 5656 7619 3284)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46292)
  unfold tinySum
  rw[mul_div_cancel₀ _ (by decide:(46292:ℚ)≠0)]
  exact_mod_cast hr
end Aster71.Contact
end
noncomputable section
namespace Aster71.Biv
open Finset Contact
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 30000 in
theorem launch_surplus:Contact.OpeningSurplus:=
 ⟨@Aster71.Bevel.Tilt.Mix.towerLarge⟩
end Aster71.Biv
end
noncomputable section
namespace Aster71.Layers
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset
variable{J:Type}{S:Finset J}{w:J→ℕ}
set_option maxHeartbeats 1200000
section
variable{y h k c z d U W a κ R:ℚ}{i j N m:ℕ}
/-- Sum with two certified slopes, meeting exactly at column M. -/
theorem not2(F:ℕ→ℚ)(hf:∀j,0≤F j)(y:ℚ)(hd:0<d)
  (ha:0≤a)(M N:ℕ)
  (hl:∀j,F j≤cube (y-(j+1:ℕ)*d))
  (hr:∀j,F (M+j)≤cube (y-M*d-(j+1:ℕ)*((1+a)*d))):
  ∑j∈range N,F j≤tail y d-a/(1+a)*tail (y-M*d) d:=by
 have hq:0<(1+a)*d:=by positivity
 have head (j:ℕ):
   F j≤tail (y-j*d) d-tail (y-(j+1:ℕ)*d) d:=by
  have hs:=right_end (y-(j+1:ℕ)*d) hd
  rw[show y-(j+1:ℕ)*d+d=y-j*d by push_cast;ring] at hs
  exact(hl j).trans hs
 have ht:=sum_le_sum (s:=range M) (fun j _=>head j)
 rw[sum_range_sub' (fun j:ℕ=>tail (y-j*d) d),Nat.cast_zero,zero_mul,sub_zero] at ht
 have last (j:ℕ):
   F (M+j)≤tail (y-M*d-j*((1+a)*d)) ((1+a)*d) -
    tail (y-M*d-(j+1:ℕ)*((1+a)*d)) ((1+a)*d):=by
  have hs:=right_end (y-M*d-(j+1:ℕ)*((1+a)*d)) hq
  rw[show y-M*d-(j+1:ℕ)*((1+a)*d)+(1+a)*d=y-M*d-j*((1+a)*d) by push_cast;ring] at hs
  exact(hr j).trans hs
 have hlast:=telescope (F:=fun j=>F (M+j))
  (P:=fun j=>tail (y-M*d-j*((1+a)*d)) ((1+a)*d)) (fun _=>tail_pos _ hq) last N
 rw[Nat.cast_zero,zero_mul,sub_zero] at hlast
 have hm:range N⊆range (M+N):=range_mono (by omega)
 refine(sum_le_sum_of_subset_of_nonneg hm (fun j _ _=>hf j)).trans ?_
 rw[sum_range_add]
 refine(add_le_add ht hlast).trans_eq ?_
 unfold tail
 field_simp
<;>ring
def naV0(S:Finset J)(w:J→ℕ):=(∑x∈S,((w x:ℚ)-1))/(S.card:ℚ)
theorem ndb3(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ):
  0≤naV0 S w∧6*d*naV0 S w≤6*d+κ:=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 unfold naV0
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
theorem np6H(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (i j:ℕ):
  (j:ℚ)-i*naV0 S w≤ meanDebt S w i (i+j):=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 have hp (x:J) (hx:x∈S):(j:ℚ)-i*((w x:ℚ)-1)≤debt (i+j) i (w x):=by
  have hz:i+j≤(i+j-i*w x)*w x+i*w x:=by
   have hi:=Nat.mul_le_mul_left (i+j-i*w x) (hw x hx).1
   rw[Nat.mul_one] at hi
   omega
  have hz':(i:ℚ)+j≤debt (i+j) i (w x)+i*w x:=by unfold debt;exact_mod_cast hz
  linarith only[hz']
 have he:=sum_le_sum (s:=S) hp
 rw[sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at he
 unfold meanDebt naV0
 field_simp
 linarith only[he]
theorem np6K(hs:S.Nonempty)(hd:0<d)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)(i j:ℕ):
  (1+naV0 S w)*d*j-i*κ≤d*meanDebt S w i (i+j):=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 have hp (x:J):(j:ℚ)+j*((w x:ℚ)-1)-i*(((w x:ℚ)-1)*w x)≤debt (i+j) i (w x):=by
  have hz:=Nat.mul_le_mul_right (w x) (show i+j≤(i+j-i*w x)+i*w x by omega)
  have hz':((i:ℚ)+j)*w x≤debt (i+j) i (w x)+i*w x*w x:=by
   unfold debt
   rw[Nat.add_mul (i+j-i*w x)] at hz
   exact_mod_cast hz
  linarith only[hz']
 have he:=sum_le_sum (s:=S) fun x _=>hp x
 rw[sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at he
 unfold meanDebt naV0
 field_simp
 linarith only[mul_le_mul_of_nonneg_left he hd.le,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg i)]
end
section
variable{h k c z d U W a κ A σ:ℚ}{N m M:ℕ}
theorem mean_limit(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hc:0≤c)(ha:0≤a)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hu:U+d*naV0 S w≤k)(ha':a≤naV0 S w)
  (ht:a=0∨U+κ≤k+M*a*d)(hv:U+M*d≤W)(z:ℚ)(i:ℕ)(R:ℕ):
  ∑j∈range R,cube (z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1)) ≤
   tail (z-i*U) d-a/(1+a)*tail (z-i*W) d:=by
 have h₀ (j:ℕ):
   z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1)≤z-i*U-(j+1:ℕ)*d:=by
  rw[Nat.add_assoc]
  linarith only[mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg i),
   mul_le_mul_of_nonneg_left (np6H hs hw i (j+1)) hd.le,
   show(0:ℚ)≤(i+(j+1):ℕ)*c by positivity]
 have h₁ (j:ℕ):
   cube (z-i*k-(i+(M*i+j)+1:ℕ)*c-d*meanDebt S w i (i+(M*i+j)+1)) ≤
    cube (z-i*U-(M*i:ℕ)*d-(j+1:ℕ)*((1+a)*d)):=by
  apply cube_mono
  rcases ht with hz|ht
  · subst a
    refine(h₀ (M*i+j)).trans ?_
    push_cast;linarith only
  have h':=np6K hs hd hb i (M*i+j+1)
  rw[Nat.add_assoc i]
  have h₂:=mul_le_mul_of_nonneg_right ha' (show(0:ℚ)≤d*(M*i+j+1:ℕ) by positivity)
  have h₃:=mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg i:(0:ℚ)≤ i)
  have h₄:(0:ℚ)≤(i+(M*i+j+1):ℕ)*c:=by positivity
  push_cast at h' h₂ h₄ ⊢
  linarith only[h',h₂,h₃,h₄]
 refine(not2 _ (fun _=>cube_pos _) (z-i*U) hd ha (M*i) R
  (fun j=>cube_mono (h₀ j)) h₁).trans ?_
 refine sub_le_sub_left (mul_le_mul_of_nonneg_left (tail_mono ?_ hd) (by positivity)) _
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i:(0:ℚ)≤ i)]
theorem mean_cost(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hc:0≤c)(ha:0≤a)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hu:U+d*naV0 S w≤k)(ha':a≤naV0 S w)
  (ht:a=0∨U+κ≤k+M*a*d)(hv:U+M*d≤W)(z:ℚ)(N:ℕ)(h:ℚ):
  meanBill h k c z d N S w≤(gross h z U N-a/(1+a)*gross h z W N)/d:=by
 have hh:=sum_le_sum (s:=range N)
  (fun i _=>mean_limit hs hw hd hc ha hb hu ha' ht hv z i 144500)
 unfold meanBill meanCell scaled
 simp only[←sum_div]
 refine(div_le_div_of_nonneg_right hh (by positivity:(0:ℚ)≤6*720*h^2)).trans_eq ?_
 unfold tail fourth
 rw[sum_sub_distrib,←mul_sum,←sum_div,←sum_div,gross,gross,powers,powers]
 ring
end
end Aster71.Layers
end
-- PrimeWindow
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Tests
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Layers Finset
set_option maxHeartbeats 2000000
structure SlopeBand where
 hi:ℕ
 cut:ℕ
 before:ℕ
 far:ℕ
variable{h k c z d f κ n m A L p:ℕ}{B:SlopeBand}{σ:ℚ}
def SlopeBand.test(B:SlopeBand)(L A h k z d f κ n p:ℕ):=
 0<B.before∧0<B.far ∧
 B.before*f*1000+d*B.hi≤k*f*1000 ∧
 (p=0∨(B.before+κ)*f*1000≤k*f*1000+B.cut*p*d) ∧
 B.before*f+B.cut*d≤B.far*f ∧
 A*normI h*d*(1000+p)+(1000+p)*powerI z B.before n 4*f <
  L*normI h*d*(1000+p)+p*powerI z B.far n 4*f
instance openingSlopeDecision:Decidable (B.test L A h k z d f κ n p):=by
 unfold SlopeBand.test
 infer_instance
theorem SlopeBand.sound(ht:B.test L A h k z d f κ n p)
  (hh:0<h)(hd:0<d)(hf:0<f)
  {J:Type}{S:Finset J}{w:J→ℕ}
  (hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hb:((d:ℚ)/f)*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hl:(p:ℚ)/1000≤naV0 S w)(hr:naV0 S w≤(B.hi:ℚ)/1000)(c:ℕ):
  (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w<L:=by
 obtain⟨hu,hv,h₁,h₂,h₃,h₄⟩:=ht
 have hf':(0:ℚ)<f:=by positivity
 have hd':(0:ℚ)<d:=by positivity
 have hr':0<(d:ℚ)/f:=by positivity
 have h₁':(B.before:ℚ)+d/(f:ℚ)*naV0 S w≤k:=by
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
 have he:=mean_cost hs hw hr' (Nat.cast_nonneg c) (by positivity:0≤(p:ℚ)/1000)
  hb h₁' hl h₂' h₃' z n h
 refine lt_of_le_of_lt (add_le_add le_rfl he) ?_
 rw[gross_score hu,gross_score hv]
 have h₄':(A:ℚ)*normI h*d*(1000+p)+(1000+(p:ℚ))*powerI z B.before n 4*f <
   (L:ℚ)*normI h*d*(1000+p)+(p:ℚ)*powerI z B.far n 4*f:=by exact_mod_cast h₄
 have hn:(0:ℚ)<normI h:=by unfold normI;positivity
 field_simp
 linarith only[h₄']
def scanSlope(L A h k z d f κ n:ℕ):ℕ→ List SlopeBand→Bool
 | p,[]=>decide (6000*d+1000*κ*f≤6*d*p)
 | p,B::bs=>decide (B.test L A h k z d f κ n p) && scanSlope L A h k z d f κ n B.hi bs
theorem scanSlope.sound{bs:List SlopeBand}(ht:scanSlope L A h k z d f κ n p bs)
  (hh:0<h)(hd:0<d)(hf:0<f)
  {J:Type}{S:Finset J}{w:J→ℕ}
  (hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hb:((d:ℚ)/f)*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hl:(p:ℚ)/1000≤naV0 S w)(c:ℕ)(hp:p=0∨(p:ℚ)/1000<naV0 S w):
  (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w<L:=by
 induction bs generalizing p with
 | nil=>
  simp only[scanSlope,decide_eq_true_eq] at ht
  have hi:(6000:ℚ)*d+1000*κ*f≤6*(d:ℚ)*p:=by exact_mod_cast ht
  have hr:=(ndb3 hs hw (by positivity) hb).2
  have hf':(0:ℚ)<f:=by positivity
  field_simp at hr
  rcases hp with hp|hp
  · subst p
    rw[Nat.cast_zero,mul_zero] at hi
    exact False.elim ((not_le.mpr (by positivity)) hi)
  have hw':=mul_lt_mul_of_pos_left hp (show(0:ℚ)<d by positivity)
  linarith only[hr,hi,hw']
 | cons B bs ih=>
  simp only[scanSlope,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases le_or_gt (naV0 S w) ((B.hi:ℚ)/1000) with he|he
  · exact SlopeBand.sound ht.1 hh hd hf hs hw hb hl he c
  exact ih ht.2 he.le (Or.inr he)
theorem scanSlope.valid{bs:List SlopeBand}
  (ht:scanSlope L A h k z d f κ n 0 bs)
  (hh:0<h)(hd:0<d)(hf:0<f)(hσ:(L:ℚ)<σ)(c m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ σ:=by
 intro J S w hs hw hb
 have hl:=(ndb3 hs hw (by positivity) hb).1
 exact lt_trans (scanSlope.sound ht hh hd hf hs hw hb (by simpa using hl) c (Or.inl rfl)) hσ
end Aster71.Tests
end
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
def startBudget:=917167548648773156234
theorem startBudget_lt:(startBudget:ℚ)<freshSum:=by norm_num[startBudget,freshSum]
def startPay(A a κ d f:ℕ):=(startBudget-A-a-2)*d/(κ*f)
theorem startPay_ok(hd:0<d)(hf:0<f)(ha:A+a+2≤ startBudget)
  (hx:Step a x)(κ:ℕ):
  (A:ℚ)+x+κ*startPay A a κ d f/((d:ℚ)/f)<freshSum:=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:startPay A a κ d f*(κ*f)≤(startBudget-A-a-2)*d:=Nat.div_mul_le_self ..
 have he:(startPay A a κ d f:ℚ)*(κ*f)≤((startBudget-A-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(κ:ℚ)*startPay A a κ d f/((d:ℚ)/f)≤((startBudget-A-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(A:ℚ)+a+2+((startBudget-A-a-2:ℕ):ℚ)=(startBudget:ℚ):=by
  exact_mod_cast (show A+a+2+(startBudget-A-a-2)=startBudget by omega)
 linarith only[ha',hx.2,ht',startBudget_lt]
def startCenteredI(A h k c z d f κ n:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=centerI h z g f q n
 A+b+2≤ startBudget∧premiumOK b (premI h z g n) (startPay A b κ d f) q d
instance:Decidable (startCenteredI A h k c z d f κ n):=by
 unfold startCenteredI;dsimp only;infer_instance
theorem startCenteredI.sound(hg:startCenteredI A h k c z d f κ n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ freshSum:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=centerI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (premI_ok hh (show 0<k+c by omega) z n)
  (premium_pos (by positivity) z h n) hb
 rw[add_ratio hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 exact(centered_bound (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m).valid hr (startPay_ok hd hf ha hb κ)
def openingSlopes:ℕ→ List SlopeBand
 | _=>[]
def startValidI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j=1 then startCenteredI A h k c z d f κ n
   else scanSlope startBudget A h k z d f κ n 0 (openingSlopes j)=true)
instance:Decidable (startValidI A h k c z d f κ n l j):=by unfold startValidI;infer_instance
theorem startValidI.sound(hv:startValidI A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ freshSum:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=hv
  split at h₅
  · exact startCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
  exact scanSlope.valid h₅ h₁ h₃ h₄ startBudget_lt c l
theorem improvedMargin{y:ℕ}(hf:0<f)(hq:0<q)
  (hh:117717*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f)):
  117717*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
 · rw[min_eq_left ha] at hh
   have he:117717*(y:ℚ)*p*(6*(720*n)+3*κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
   field_simp
   linarith only[he]
 rw[min_eq_right ha] at hh
 have he:117717*(y:ℚ)*p*(12*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
 rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]
def startGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=mv b u s b u
 let c:=mv b u s r t
 let y:=mv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*vRate u≤ s∧40*b≤ s+40∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*vRate u ∧
  117717*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  startValidI (occI 144500 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j
instance:Decidable (startGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold startGateI;dsimp only;infer_instance
theorem startGateI.sound(hg:startGateI b u r t z n m L₀ s f κ ε p q j):
  Gate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←hv_eq hs]
   exact_mod_cast hg'.1
 · rw[←mv_eq hs]
   exact_mod_cast hk
 · rw[←mv_eq hs]
   exact improvedMargin hg'.2.2.2.1 hq he
 rw[←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (hv b u s) (mv b u s b u) (mv b u s r t)
   (↑(mv b u s 144503 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum:=startValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def startWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=vRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤251∧0<D.eps ∧
  startGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  startGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (startWindowI D u r t z n f):=by
 unfold startWindowI;dsimp only;infer_instance
theorem startWindowI.sound(h:startWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  Licensed 144500 63000 b u r t z n f freshSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv
private theorem cheapMixedChain(l:ℕ)(hi:l*46292<16116338473829753210):l*46292<16116338473829753210:=hi
def openingLight(l u r t z:ℕ):=
 0<l∧0<u ∧
  (if z*l≤7619∧z*u≤3284 then occI 7619 3284 l u r t z
   else occI 7619 3284 l u 0 0 0)*46292<16116338473829753210
instance:Decidable (openingLight l u r t z):=by unfold openingLight;infer_instance
theorem openingLight.sound(h:openingLight l u r t z)(hl:l≤b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)<tinySum:=by
 obtain⟨hb,hu,hh⟩:=h
 replace hh:=cheapMixedChain _ hh
 refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
 split at hh
 · rename_i ha
   rw[←occI_eq hb hu ha.1 ha.2,tinySum,lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh
 · rename_i ha
   rw[occupancy_unshifted ha,←occI_eq hb hu (by simp) (by simp),tinySum,
     lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh
def peakFee(b u:ℕ):ℕ:=
 if b≤229∧15≤u∧u≤98 then Trace.fresh (vRate u) false else 7724500000
theorem peak_pos(b u:ℕ):0<(peakFee b u:ℚ):=by
 unfold peakFee
 split
 · unfold Trace.fresh Trace.cash
   positivity
 norm_num
def firstFee(b u n:ℕ):=
 Licensed 144500 63000 b u 0 0 0 n (117717^2) freshSum ∨
  ((occupancy 7619 3284 b u 0 0 0 7619:ℚ)<tinySum ∧
   Licensed 144500 63000 b u 0 0 0 n (peakFee b u) freshSum)
end Aster71.Tests
end
-- PrimeScan
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 56000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{u b l i:ℕ}{D:Window}
def nab5(b u:ℕ):=(1980*max u (3*b-644)+137*b)*1000000000000
def nau1(u:ℕ):ℕ:=([51,50,49,47,45,42,40,37,34,29,24,17,11,6,6,6,7,7,7,8,8,8,9,9,9,10,10,10,11,11,11,12,12,12,13,13,13,14,14,14,15,15,15,16,16,16,17,17,17,18,18,18,19,19,19,20,20,20,21,21,21,22,22,22,23,23,23,24,24,24,25,25,25,26,26,26,27,27,27,28,28,28,29,29,29,30,30,30,31,31,31,32,32,32,33,33,33,34,34,34,35,35,35,36,36,36,37]:List ℕ)[u-3]?.getD 1
def na6v(u:ℕ):ℕ:=([251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,35,33,30,28,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:List ℕ)[u-3]?.getD 0
def screenPrice(b u:ℕ):=nab5 b u
def initialBound(b u:ℕ):= ∃n,0<n∧n≤nab5 b u∧firstFee b u n
def screenI(u:ℕ)(D:Window):=
 if openingLight D.lo u 0 0 0 then
  (D.hi≤229∨229<D.lo) ∧
   startWindowI D u 0 0 0 (screenPrice D.lo u) (peakFee D.lo u)
 else startWindowI D u 0 0 0 (screenPrice D.lo u) (117717^2)
instance:Decidable (screenI u D):=by unfold screenI;infer_instance
theorem screenI.sound(h:screenI u D)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  initialBound b u:=by
 refine⟨screenPrice D.lo u, ?_, ?_, ?_⟩
 · unfold screenPrice nab5
   have:0< max u (3*D.lo-644):=by omega
   positivity
 · unfold screenPrice nab5
   apply Nat.mul_le_mul_right
   omega
 unfold screenI at h
 split at h
 · rename_i hh
   obtain⟨hc,ht⟩:=h
   have eq:peakFee D.lo u=peakFee b u:=by unfold peakFee;split_ifs<;>first | rfl | omega
   rw[eq] at ht
   exact Or.inr ⟨hh.sound hl,ht.sound hu hl hv⟩
 exact Or.inl (by simpa only[Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv)
def screenCover(u:ℕ):ℕ→ List Window→Bool
 | l,[]=>decide (na6v u<l)
 | l,D::L=>decide (D.lo≤l∧screenI u D) && screenCover u (D.hi+1) L
theorem screenCover.sound{L:List Window}(hc:screenCover u l L=true)
  (hu:3≤u)(hl:l≤b)(hb:b≤na6v u):initialBound b u:=by
 induction L generalizing l with
 | nil=>
  rw[screenCover,decide_eq_true_eq] at hc
  omega
 | cons D L ih=>
  rw[screenCover,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases le_or_gt b D.hi with he|he
  · exact hc.1.2.sound hu (hc.1.1.trans hl) he
  exact ih hc.2 he
def screenScan:ℕ→ List (List Window)→Bool
 | i,[]=>decide (109< i)
 | i,L::M=>screenCover i (nau1 i) L && screenScan (i+1) M
theorem screenScan.sound{M:List (List Window)}(hc:screenScan i M=true)
  (hi:i≤u)(hu:3≤u)(hu':u≤109)(hh:nau1 u≤b)
  (hb:b≤na6v u):initialBound b u:=by
 induction M generalizing i with
 | nil=>
  rw[screenScan,decide_eq_true_eq] at hc
  omega
 | cons L M ih=>
  rw[screenScan,Bool.and_eq_true] at hc
  rcases eq_or_lt_of_le hi with rfl|he
  · exact screenCover.sound hc.1 hu hh hb
  exact ih hc.2 he
def noW9:List (List Window):=[
 [⟨51,153,2000,6080,4160447413,1,1⟩,⟨154,229,6120,9120,7367455002,1,1⟩,⟨230,251,9160,10000,16425079900,1,1⟩],
 [⟨50,229,1960,9120,6594709688,1,1⟩,⟨230,251,9160,10000,19870369857,1,1⟩],
 [⟨49,229,1920,9120,8042354871,1,1⟩,⟨230,251,9160,10000,22809735428,1,1⟩],
 [⟨47,224,1840,8920,9331595265,1,1⟩,⟨225,229,8960,9120,21064308607,1,1⟩,⟨230,251,9160,10000,25423401817,1,1⟩],
 [⟨45,178,1760,7080,9523714990,1,1⟩,⟨179,229,7120,9120,14915979531,1,1⟩,⟨230,251,9160,10000,27808233121,1,1⟩],
 [⟨42,128,1640,5080,9053199391,1,1⟩,⟨129,229,5120,9120,15102048583,1,1⟩,⟨230,251,9160,10000,30024335405,1,1⟩],
 [⟨40,118,1560,4680,9670682518,1,1⟩,⟨119,229,4720,9120,16354439951,1,1⟩,⟨230,251,9160,10000,32112769142,1,1⟩],
 [⟨37,101,1440,4000,9819567905,1,1⟩,⟨102,229,4040,9120,17362041853,1,1⟩,⟨230,251,9160,10000,34103631361,1,1⟩],
 [⟨34,95,1320,3760,10380396791,1,1⟩,⟨96,229,3800,9120,18737528720,1,1⟩,⟨230,251,9160,10000,36020215448,1,1⟩],
 [⟨29,78,1120,3080,10119537319,1,1⟩,⟨79,215,3120,8560,19086099317,1,1⟩,⟨216,229,8600,9120,24193266493,1,1⟩,⟨230,251,9160,10000,37881343042,1,1⟩],
 [⟨24,68,920,2680,10356723021,1,1⟩,⟨69,193,2720,7680,19153514818,1,1⟩,⟨194,229,7720,9120,25223742140,1,1⟩,⟨230,251,9160,10000,39702756429,1,1⟩],
 [⟨17,46,1800,1800,8824545569,1,1⟩,⟨47,169,1840,6720,18492736709,1,1⟩,⟨170,229,6760,9120,26181737776,1,1⟩,⟨230,251,9160,10000,41497990564,1,1⟩],
 [⟨11,49,1920,1920,10567191540,1,1⟩,⟨50,177,1960,7040,22347587625,1,1⟩,⟨178,229,7080,9120,30710127281,1,1⟩,⟨230,251,9160,10000,43278939341,1,1⟩],
 [⟨6,52,2040,2040,11550077320,1,1⟩,⟨53,178,2080,7080,24142572650,1,1⟩,⟨179,229,7120,9120,32675681613,1,1⟩,⟨230,251,9160,10000,45056233570,1,1⟩],
 [⟨6,65,2560,2560,13837722624,1,1⟩,⟨66,192,2600,7640,27423890397,1,1⟩,⟨193,229,7680,9120,35150189412,1,1⟩,⟨230,251,9160,10000,46839498513,1,1⟩],
 [⟨6,75,2960,2960,15887771471,1,1⟩,⟨76,204,3000,8120,30635044822,1,1⟩,⟨205,229,8160,9120,37602577067,1,1⟩,⟨230,251,9160,10000,48637532060,1,1⟩],
 [⟨7,84,3320,3320,17963489694,1,1⟩,⟨85,214,3360,8520,33827474256,1,1⟩,⟨215,229,8560,9120,40036510809,1,1⟩,⟨230,251,9160,10000,50458429459,1,1⟩],
 [⟨7,89,3520,3520,19648437755,1,1⟩,⟨90,218,3560,8680,36458036033,1,1⟩,⟨219,229,8720,9120,42316205236,1,1⟩,⟨230,251,9160,10000,52309671513,1,1⟩],
 [⟨7,93,3680,3680,21293217004,1,1⟩,⟨94,221,3720,8800,39060116018,1,1⟩,⟨222,229,8840,9120,45119419011,1,1⟩,⟨230,251,9160,10000,54198187631,1,1⟩],
 [⟨8,98,3880,3880,23182001947,1,1⟩,⟨99,224,3920,8920,41808742859,1,1⟩,⟨225,229,8960,9120,51299296447,1,1⟩,⟨230,251,9160,10000,56130401603,1,1⟩],
 [⟨8,100,3960,3960,24713967909,1,1⟩,⟨101,225,4000,8960,44308675670,1,1⟩,⟨226,229,9000,9120,54569897836,1,1⟩,⟨230,251,9160,10000,58112265638,1,1⟩],
 [⟨8,102,4040,4040,26302907955,1,1⟩,⟨103,225,4080,8960,46760444739,1,1⟩,⟨226,229,9000,9120,56503182614,1,1⟩,⟨230,251,9160,10000,60149286618,1,1⟩],
 [⟨9,104,4120,4120,27982131467,1,1⟩,⟨105,226,4160,9000,49423459635,1,1⟩,⟨227,229,9040,9120,59892795667,1,1⟩,⟨230,251,9160,10000,62246547389,1,1⟩],
 [⟨9,109,4320,4320,30195566299,1,1⟩,⟨110,227,4360,9040,52286981557,1,1⟩,⟨228,229,9080,9120,63333658438,1,1⟩,⟨230,251,9160,10000,64408725112,1,1⟩],
 [⟨9,121,4800,4800,33748308326,1,1⟩,⟨122,229,4840,9120,55657720970,1,1⟩,⟨230,251,9160,10000,66640108081,1,1⟩],
 [⟨10,133,5280,5280,37572751836,1,1⟩,⟨134,229,5320,9120,58789512251,1,1⟩,⟨230,251,9160,10000,68944611960,1,1⟩],
 [⟨10,141,5600,5600,40867647089,1,1⟩,⟨142,229,5640,9120,61846571557,1,1⟩,⟨230,251,9160,10000,71325796047,1,1⟩],
 [⟨10,156,6200,6200,49120195613,1,1⟩,⟨157,229,6240,9120,69916314144,1,1⟩,⟨230,251,9160,10000,73786879908,1,1⟩],
 [⟨11,164,6520,6520,53166988398,1,1⟩,⟨165,229,6560,9120,73298471771,1,1⟩,⟨230,251,9160,10000,76330760532,1,1⟩],
 [⟨11,170,6760,6760,56954757895,1,1⟩,⟨171,229,6800,9120,76681162201,1,1⟩,⟨230,251,9160,10000,78960030014,1,1⟩],
 [⟨11,175,6960,6960,60704674962,1,1⟩,⟨176,229,7000,9120,80104877002,1,1⟩,⟨230,251,9160,10000,81676993671,1,1⟩],
 [⟨12,180,7160,7160,64682358075,1,1⟩,⟨181,229,7200,9120,83608203509,1,1⟩,⟨230,251,9160,10000,84483688450,1,1⟩],
 [⟨12,184,7320,7320,68549109687,1,1⟩,⟨185,229,7360,9120,87155769440,1,1⟩,⟨230,251,9160,10000,87381901429,1,1⟩],
 [⟨12,188,7480,7480,72593456346,1,1⟩,⟨189,229,7520,9120,90785153218,1,1⟩,⟨230,251,9160,10000,90373188228,1,1⟩],
 [⟨13,192,7640,7640,76858033564,1,1⟩,⟨193,229,7680,9120,94496944463,1,1⟩,⟨230,251,9160,10000,93458891128,1,1⟩],
 [⟨13,194,7720,7720,80643972962,1,1⟩,⟨195,229,7760,9120,98221861929,1,1⟩,⟨230,251,9160,10000,96640156729,1,1⟩],
 [⟨13,197,7840,7840,84894394125,1,1⟩,⟨198,229,7880,9120,102066277309,1,1⟩,⟨230,251,9160,10000,99917952983,1,1⟩],
 [⟨14,199,7920,7920,89000771420,1,1⟩,⟨200,229,7960,9120,105961154569,1,1⟩,⟨230,250,9160,9960,102973416751,1,1⟩,⟨251,251,10000,10000,125968249844,1,1⟩],
 [⟨14,201,8000,8000,93210692130,1,1⟩,⟨202,229,8040,9120,109941764113,1,1⟩,⟨230,244,9160,9720,104421397253,1,1⟩,⟨245,251,9760,10000,123326233280,1,1⟩],
 [⟨14,197,7840,7840,95269196044,1,1⟩],
 [⟨15,197,7840,7840,98893848673,1,1⟩],
 [⟨15,197,7840,7840,102556341758,1,1⟩],
 [⟨15,197,7840,7840,106291290410,1,1⟩],
 [⟨16,196,7800,7800,109674754189,1,1⟩,⟨197,197,7840,7840,115927926423,1,1⟩],
 [⟨16,195,7760,7760,112947942901,1,1⟩,⟨196,197,7800,7840,119714246322,1,1⟩],
 [⟨16,194,7720,7720,115523805096,1,1⟩,⟨195,197,7760,7840,123574494708,1,1⟩],
 [⟨17,193,7680,7680,118170027241,1,1⟩,⟨194,197,7720,7840,127508706197,1,1⟩],
 [⟨17,192,7640,7640,120757441871,1,1⟩,⟨193,197,7680,7840,131516887622,1,1⟩],
 [⟨17,197,7840,7840,130725901933,1,1⟩],
 [⟨18,196,7800,7800,133555592233,1,1⟩,⟨197,197,7840,7840,144337013599,1,1⟩],
 [⟨18,194,7720,7720,135893072527,1,1⟩,⟨195,197,7760,7840,148557305345,1,1⟩],
 [⟨18,193,7680,7680,138652616252,1,1⟩,⟨194,197,7720,7840,151707747203,1,1⟩],
 [⟨19,192,7640,7640,141482323799,1,1⟩,⟨193,197,7680,7840,154889201653,1,1⟩],
 [⟨19,190,7560,7560,143778239724,1,1⟩,⟨191,197,7600,7840,158040381014,1,1⟩],
 [⟨19,189,7520,7520,146534856701,1,1⟩,⟨190,197,7560,7840,161284768572,1,1⟩],
 [⟨20,187,7440,7440,148858460353,1,1⟩,⟨188,197,7480,7840,164499573127,1,1⟩],
 [⟨20,186,7400,7400,151604733770,1,1⟩,⟨187,197,7440,7840,167807900927,1,1⟩],
 [⟨20,184,7320,7320,153822333548,1,1⟩,⟨185,197,7360,7840,171087306299,1,1⟩],
 [⟨21,183,7280,7280,156618763922,1,1⟩,⟨184,197,7320,7840,174460466441,1,1⟩],
 [⟨21,181,7200,7200,158790650527,1,1⟩,⟨182,197,7240,7840,177805333831,1,1⟩],
 [⟨21,179,7120,7120,160930308646,1,1⟩,⟨180,197,7160,7840,181183277741,1,1⟩],
 [⟨22,177,7040,7040,163098440700,1,1⟩,⟨178,197,7080,7840,184594478845,1,1⟩],
 [⟨22,35,4125,4125,105477902246,1,1⟩],
 [⟨22,33,4191,4191,107809211062,1,1⟩],
 [⟨23,30,4257,4257,109711079796,1,1⟩],
 [⟨23,28,4323,4323,112046516947,1,1⟩],
 [⟨23,26,4389,4389,114390081514,1,1⟩],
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
theorem screened:screenScan 3 noW9=true:=by decide+kernel
end Aster71.Tests
end
end
section
set_option linter.all false

set_option Elab.async false

/-!
The graph of the fourth derivative gives a second chart on each regular
surface. This file works in the original chart. A graph cut that exceeds
its budget supplies a curve with half the graph threshold in this chart
and a string of vanishing derivatives of the shifted determinant. These are
the only two inputs needed from the graph in the curve argument.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {R H : MvPolynomial Coord E} {s v l r : ℕ}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem midgraph_window {a b : ℚ} {m : ℕ}
    (ha : 0 < a) (ha' : a ≤ 1913000) (hm : a ≤ 251*m)
    (hb : 40000 ≤ b) (hb' : b ≤ 4180*a) :
    ∃ n c k j : ℕ, 2*n ≤ k*109 ∧ k+j ≤ 42000 ∧ j ≤ 33335 ∧ c ≤ m ∧ c ≤ n/4 ∧
      (n:ℚ)*a < j*b ∧ ((n:ℚ)*b+1 < c*(n:ℚ)^2/3 ∨
        c ≤ n/20 ∧ (n:ℚ)*b+1 < 19*c*(n:ℚ)^2/40) := by
  by_cases hhi : 1800*a ≤ b
  · refine ⟨2220000,min m 111000,40740,1260,by decide,by decide,by decide,
      min_le_left _ _,by omega,?_,?_⟩
    · push_cast;linarith
    right
    refine ⟨by omega,?_⟩
    rcases le_total m 111000 with h|h
    · rw [min_eq_left h];push_cast;linarith
    rw [min_eq_right h];push_cast;linarith
  by_cases hmid : 625*a ≤ b
  · refine ⟨1000000,min m 50000,18400,1700,by decide,by decide,by decide,
      min_le_left _ _,by omega,?_,?_⟩
    · push_cast;linarith
    right
    refine ⟨by omega,?_⟩
    rcases le_total m 50000 with h|h
    · rw [min_eq_left h];push_cast;linarith
    rw [min_eq_right h];push_cast;linarith
  let t := min 118000 ⌊8330*b/a⌋₊
  have ht : t ≤ 118000 := min_le_left _ _
  have hta : (t:ℚ)*a ≤ 8330*b :=
    (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (by have : 0 < b := (by linarith); positivity)))
  have hlo : 174 ≤ (t:ℚ) := by
    have hh : (174:ℚ) ≤ 8330*b/a := (le_div_iff₀ ha).mpr (by linarith)
    exact_mod_cast (le_min (by decide : 174 ≤ 118000) (Nat.le_floor hh))
  have hm' : 3*b+3 < 4*(t:ℚ)*m ∧ 3*b+3 < 4*(t:ℚ)*t := by
    have hx := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
    rcases le_total 118000 ⌊8330*b/a⌋₊ with hh|hh
    · have he : (t:ℚ) = 118000 := by rw [show t = 118000 from min_eq_left hh];norm_num
      rw [he] at hx ⊢
      constructor <;> linarith
    have hh' := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (8330*b/a))
    rw [show ⌊8330*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
    have hta' := mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
    have ht' := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
    constructor <;> linarith
  refine ⟨4*t,min m t,8665,33335,by omega,by decide,by decide,min_le_left _ _,by omega,?_,?_⟩
  · push_cast; linarith
  left
  have hc : 3*b+3 < 4*(t:ℚ)*(min m t:ℕ) := by
    rcases le_total m t with h|h
    · rw [min_eq_left h];exact hm'.1
    rw [min_eq_right h];exact hm'.2
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hlo,mul_lt_mul_of_pos_left hc (show (0:ℚ)<t by linarith)]

theorem midgraph_tangent_mid [CharP E 2130706433] [Infinite E] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hi : I.IsPrime) (hd : dim I = 2)
    (hip : I ≤ P) (ht : Tangent D I) (hr : Prime R) (hm : R ∈ I)
    (hr' : pderiv 3 R ≠ 0) (h₀ : R.totalDegree ≤ 251)
    (hh : H ∈ I) (hh' : pderiv 3 H ∉ I)
    (ha : affineDegree I ≤ 1913000)
    (hz : 40000 ≤ affineDegree P) (hx : affineDegree P ≤ 4180*affineDegree I)
    (hs : 109 ≤ s) (hv : 109 ≤ v) (hf : 42000 ≤ r) : Tangent D P := by
  have he := Projection.base_dim hi hd hh hh'
  have hb : (Projection.base I).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨p,hp,hp'⟩ := Projection.prime_surface hb he
  have hp₀ : Projection.lower E p ∈ I := by
    change p ∈ Projection.base I
    rw [hp'];exact Ideal.mem_span_singleton_self _
  have hp₁ : Projection.lower E p ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
  have hbound : affineDegree I ≤ 251*p.totalDegree := by
    apply (joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
    exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
      (by positivity) (by norm_num)
  obtain ⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩ :=
    midgraph_window (affineDegree_pos hi.ne_top) ha hbound hz hx
  have hne : T.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    apply h.excess
    exact load_unit h.dim_eq (by rw [hh,card_empty,Nat.cast_zero]; positivity)
  obtain ⟨z,hz⟩ := hne
  have hsmall := curve_section_bound h.prime h.dim_eq (h.sites z hz) n
  have hlarge : (n:ℚ)*affineDegree P+1 <
      (affineHilbertFunction (Ideal.span {p}) n:ℚ) := by
    rcases hspace with h₀|⟨hd₀,h₀⟩
    · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
    exact h₀.trans_le (section_deep hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from h.dim_eq] at hlarge
  norm_num [Nat.factorial] at hlarge
  rw [←hp'] at hlarge
  have hrank := ((Nat.cast_le.mpr (Projection.base_bound P n) :
      (affineHilbertFunction (Projection.base P) n:ℚ) ≤ affineHilbertFunction P n).trans
      hsmall).trans_lt hlarge
  have hsub : Projection.base I ≤ Projection.base P := fun _ hg => hip hg
  obtain ⟨g,hg,hg',hdg⟩ := shrink_section hsub (Nat.cast_lt.mp hrank)
  let L := Projection.lower E g
  have hdg' : L.totalDegree ≤ n := (totalDegree_rename_le _ _).trans hdg
  have hcost : Tariff B s v L k := by
    have hk : 2*n ≤ k*s := hn.trans (Nat.mul_le_mul_left k hs)
    have hk' : 2*n ≤ k*v := hn.trans (Nat.mul_le_mul_left k hv)
    constructor
    · rw [h.speeds.first]
      exact WeightCap.of_total (by omega)
    rw [h.speeds.second]
    have hcap : WeightCap (fun i : Fin 3 => i.val) (g.totalDegree*2) g :=
      weight_ordinary (k:=2) (fun i : Fin 3 => show i.val ≤ 2 by omega) g
    apply (hcap.mono (show g.totalDegree*2 ≤ k*v by omega)).substitute (Projection.lower E).toRingHom
    · intro x
      change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
      rw [rename_C];exact WeightCap.const _
    intro i
    change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
    rw [rename_X];exact WeightCap.var _
  have hc' : Still D P j₁ L := h.still hcost (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
  apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L ∉ I from hg') hc' (by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
    (affineDegree_pos hi.ne_top).le) ht'

end Aster71.Trace
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem midgraph_tangent_small [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 109 ≤ s) (hv : 109 ≤ v) (hf : 42000 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=2640) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg

end Aster71.Trace
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}

theorem Trace.midgraph_long [CharP E 2130706433] (h : Trace B₀ D T j₀ l s v₀ 42000)
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 75318)
    (hs : 109 ≤ s) (hv : 109 ≤ v₀) (hs' : s ≤ 500) (hl : l ≤ 35000)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1913000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 251)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G)
    (hstill : Still (M.differential d) D (9010*(r.x-18826)) (M.check d b ι u n r.x)) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D := by
  let H := M.check d b ι u n r.x
  obtain ⟨hb,hx,hx',_⟩ := hr.bounds
  change b.d ≤ 18826 at hb
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ H (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hc := Motion.controlled h₁ h₂ hreg
  have hc' := hr.charges.1
  change r.wt b.d < r.surface * (r.x - 18826) at hc'
  generalize hδ : (18826:ℕ) = δ at hc' hb hstill
  let t := r.x-δ
  have ht' : 0 < t := by unfold t;omega
  have hlen : 9010*t < 2130706433 := by unfold t;omega
  have hw : r.wt b.d ≤ 75318*t :=
    hc'.le.trans (Nat.mul_le_mul_right t hmax)
  refine ⟨by simpa using hstill 0 (by omega),?_⟩
  by_cases hz : affineDegree D ≤ 40000
  · exact h.midgraph_tangent_small hc hz hs hv (by decide) (by omega) hjet.values
  by_cases hmid : affineDegree D ≤ 4180*affineDegree G
  · exact h.midgraph_tangent_mid hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
      (le_of_not_ge hz) hmid hs hv (by decide)
  refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
  have hcost : H.totalDegree ≤ 9010*t*4180 := by
    have hh := hfee.first
    rw [h.speeds.first] at hh
    exact (total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
  calc
    _ ≤ ((9010*t*4180:ℕ):ℚ)*affineDegree G :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
    _ = ((9010*t:ℕ):ℚ)*(4180*affineDegree G) := by push_cast;ring
    _ < _ := mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)

end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem Trace.midgraph_closed (h : Trace B₀ D T j₀ l s v₀ 42000)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hlaw : R ∈ D) (hsep : pderiv 3 R ∉ D)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hsp : (scalarMotion d R).Small B₀.T v₀)
    (htan : Tangent ((scalarMotion d R).differential d) D)
    (hsing : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ D)
    (haux : ∃ S ∈ D, active S 2 ∧ ∀ z ∈ T, eval (j₀ z) (pderiv 2 S) ≠ 0)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 35000) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 0) :
    False := by
  have hl' := h.speeds.pos
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point D h.prime
  have hD : φ (scalarMotion d R).D ≠ 0 := by
    have h₀ : φ (pderiv 3 R) ≠ 0 := hsep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh htan hD (by rw [Aster71.scalar_rate,map_mul])
  have hm : ∀ a, φ (MvPolynomial.X 0) ≠ baseMap φ a := by
    intro a ha'
    have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr ha'
    have he (z : K) (hz : z ∈ T) : j₀ z 0 = a := by
      have h' := h.sites z hz _ hx
      rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
    have ht : T.card ≤ 1 := card_le_one.mpr fun z hz y hy => hjet.values hz hy
      ((he z hz).trans (he y hy).symm)
    refine h.excess (load_unit h.dim_eq ?_)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show T.card*l ≤ 42000 from
      (Nat.mul_le_mul_right l ht).trans (by omega))
  obtain ⟨hd',hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=b) hjet.constant hjet.unit
    hjet.char hjet.fresh hm (by omega : b.d < r.x) (by omega : 2*r.x ≤ n)
    (RingHom.mem_ker.mp hsing)
  let g : Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x :=
    ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase hjet rfl hreg hs h.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 1 (4*L) := by
    refine g.orbit_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
      (fun i hi' => by rw [hi];omega) hv hlaw hR hcut h.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t := by
    obtain ⟨S,hS,hA,hV⟩ := haux
    refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
    have hi' := (hreg z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm' := hg.mass h.prime h.dim_eq (by decide) he hu
    (b:=45*L) (by
      norm_num [Nat.factorial]
      linarith only [hp])
  apply h.excess
  refine cap_mono hm' (fun _ => le_rfl) ?_
  obtain ⟨w,hw⟩ := h3
  have hw' : 0 < w := by omega
  have hbase' : L * (w:ℚ)^1 ≤ coeff (B₀.chart E) (RingHom.ker φ) 1 := by
    apply Box.grow_coeff hw' _ _ h.dim_eq
    · exact fun i => (Nat.mul_le_mul_right _ (show w ≤ l*v₀ from
        (show w ≤ l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
    intro i
    rw [hi,mul_comm]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rw [←hw]
    exact (Nat.le_mul_of_pos_right l hv).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
  rw [pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
  push_cast
  linarith only [show 0 < L*(w:ℚ) by positivity]

end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

theorem Trace.midgraph_absurd [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75318) (hl : l ≤ 35000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 109 ≤ s) (hv : 109 ≤ v₀) (hs' : s ≤ 500)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1913000)
    (ht : Tangent ((scalarMotion d R).differential d) G)
    (h₁ : (scalarMotion d R).Small B₀.S s) (h₂ : (scalarMotion d R).Small B₀.T v₀)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 251)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hV : V ∉ Ideal.span {U}) (hV' : V ∈ G)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V)
    (hL : ∀ z ∈ T, eval (j₀ z) L ≠ 0)
    (haux : ∃ S ∈ G, active S 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 S) ≠ 0)
    (hsep : ∀ J : Ideal (MvPolynomial Coord E), J.IsPrime → dim J = 2 → R ∈ J →
      pderiv 3 R ∉ J → Tangent ((scalarMotion d R).differential d) J →
      U ∈ J → V ∈ J → L ∉ J → J ≤ G)
    (hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G)
    (hle : G ≤ D) (h : Trace B₀ D (incident D T j₀) j₀ l s v₀ 42000)
    (hstill : Still ((scalarMotion d R).differential d) D (9010*(r.x-18826))
      ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x)) :
    False := by
  let U₁ := incident D T j₀
  have hY : U₁ ⊆ T := incident_sub
  have hj := hjet.sub hY (le_refl 3)
  have hex := h.excess
  have hdim := h.dim_eq
  have hy : U₁.Nonempty := by
    by_contra! hh
    exact hex (load_unit hdim (by change (U₁.card:ℚ) ≤ _;rw [hh,card_empty,Nat.cast_zero];positivity))
  obtain ⟨y,hy⟩ := hy
  have hz := h.sites y hy
  have hrd : pderiv 3 R ∉ D := by
    intro h'
    have hu : eval (j₀ y) (pderiv 3 R * pderiv 3 R) ≠ 0 := (hreg y (hY hy)).unit
    rw [map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
    exact hu rfl
  have hld : L ∉ D := fun h' => hL _ (hY hy) (by rw [←aeval_eq_eval];exact hz _ h')
  have hreg' := fun z hz => hreg z (hY hz)
  obtain ⟨hc,hc'⟩ := h.midgraph_long hj rfl hreg' h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
    ht hU hU' hU'' hdeg hR hR' hcheck hstill
  obtain ⟨Z₀,hZ,hZ',hZ''⟩ := haux
  refine h.midgraph_closed hj (hle hR) hrd hreg' h₂ hc' hc
    ⟨Z₀,hle hZ,hZ',fun z hz => hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
    he.index hl h3 he.second (by intro i;rwa [he.first,mul_one]) he.vertical hRk ?_
  intro J hjp hjd hgen hcheck' hjt
  have hju := hgen _ (hle hU') hUk
  have hjv := hgen _ (hle hV') hVk
  have hjdim := prime_second hU hju hV hjv
  by_contra! hdim'
  have hjg := hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h' => hrd (hjd h'))
    hjt hju hjv (fun h' => hld (hjd h'))
  exact hcheck (hjg hcheck')

end Aster71
end


/- Tangency at the lower surface threshold for the derivative graph. A
   degree-200 split lets us use 10000 derivative steps on both branches. -/
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {R : MvPolynomial Coord E} {c : ℚ} {m : ℕ}


variable {H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

theorem Heavy.midgraph_scalar_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hc : Controlled B D T j s v)
    (hp : 10000 < p) (hr : 35000 ≤ m)
    (hH : H ∈ P) (hH' : pderiv 3 H ∉ P) (hb : H.totalDegree ≤ 251)
    (hD : D H ∈ Ideal.span {H})
    (haux : ∀ Q ∈ P, Prime Q → Q ∣ H → pderiv 3 Q ∉ P →
      ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 7619 ∧ ∀ z ∈ T, eval (j z) F = 0) :
    Tangent D P := by
  have ht := (Tangent.principal hD).inside ((Ideal.span_singleton_le_iff_mem _).mpr hH)
    (Ideal.mem_span_singleton_self H) 10000
  obtain ⟨Q,hq,hq',hd,hq₁,hq₂⟩ := regular_factor h.prime hH hH' ht
  have h₀ : H ≠ 0 := by rintro rfl; exact hH' (by simp)
  have hb' := (totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
  by_cases he : affineDegree P ≤ 200
  · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
    intro F hf hf'
    have hl : F.totalDegree ≤ 200 := by exact_mod_cast hf'.trans he
    exact h.impose hs hc (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz F hf) (by omega)
  obtain ⟨F,hf,hf',hfv⟩ := haux Q hq hq' hd hq₁
  have t := h.impose hs hc hfv (n:=10000) (by omega)
  apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
  have h₁ : (Q.totalDegree:ℚ) ≤ 251 := by exact_mod_cast hb'
  have h₂ : (F.totalDegree:ℚ) ≤ 7619 := by exact_mod_cast hf'
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  norm_num
  linarith only [h₃,he]

theorem Heavy.midgraph_implies_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hp : 10000 < p)
    (hr : 35000 ≤ m)
    (hQ : Law Q 3 b w) (hb : 2*(b-1) ≤ s) (hw : 2*(w-3)+1 ≤ v)
    (hx : ∀ z ∈ T, Aligned d (j z) 3)
    (ha : ∀ z ∈ T, eval (j z) (pderiv 3 Q) ≠ 0)
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 251)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 251)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7619 ∧
      ∀ z ∈ T, eval (j z) F = 0) :
    Tangent ((scalarMotion d Q).differential d) P := by
  have hv (z : K) (hz : z ∈ T) : eval (j z) Q = 0 := by
    rw [←aeval_eq_eval];exact h.sites z hz Q hH
  refine h.midgraph_scalar_tangent hs (hQ.controlled hs hb hw hx hv ha) hp hr hH hH'
    (hQ.ordinary.trans bmax) (by rw [scalar_fixed]; exact Ideal.zero_mem _) ?_
  intro F _ hF _ _
  by_cases hd : F ∣ R
  · obtain ⟨L,hL,hL',hs⟩ := haux
    have hd' : R ∣ F := (hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
    exact ⟨L,fun he => hL (Ideal.mem_span_singleton.mpr (hd'.trans
      (Ideal.mem_span_singleton.mp he))),hL',hs⟩
  exact ⟨R,fun he => hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
    fun z hz => by rw [←aeval_eq_eval];exact h.sites z hz R hR⟩

end Aster71
end
end

/-!
Apply the graph cut on the regular component. The two exceptional loci use
the old curve estimate. The preliminary tangency test costs 35000 on this
chart. All the geometric work specific to the new chart is isolated in the
hypothesis MidCut of JetData.midgraph_reduced.
-/
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {Z₀ : MvPolynomial Coord (Polynomial k)} {w₀ h₀ : ℕ}

theorem PolyBox.midgraph_short (h : PolyBox k w₀ R)
    (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 251) : ShortEq k R := by
  obtain ⟨F,rfl,hF⟩ := h.descent
  have hf : F.support = (MvPolynomial.map ν F).support :=
    (support_map_of_injective _ (IsFractionRing.injective ..)).symm
  have hm (i) (hi : i ∈ F.support) : Finsupp.degree i ≤ 251 :=
    (le_totalDegree (hf ▸ hi)).trans ht
  refine ⟨F,1004,1150000000,⟨?_,?_⟩,by decide,rfl⟩
  · intro i hi
    have he := hm i hi
    have hw' := hF i
    omega
  · intro i hi
    have ht' : WeightCap Fin.val (251*3) (MvPolynomial.map ν F) :=
      (weight_ordinary (k:=3) (fun j : Coord => by omega) _).mono
        (Nat.mul_le_mul_right _ ht)
    have hx := ht' i (hf ▸ hi)
    have hdeg := hm i hi
    omega

theorem Derived.midgraph_short (h : Derived d R S) (hd : NaturalDeriv k d)
    (hR : PolyBox k w₀ R) (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 251) :
    ShortEq k S := (h.polyBox hd hR).midgraph_short hw (h.total ht)

end Aster71
end

section GraphGuardProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {F : Type} [Field F] {φ : MvPolynomial Coord E →+* F} {c : ℚ} {m : ℕ}

structure MidStable (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) 35000
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₁ : (scalarMotion d Q).Small B.S s
  speed₂ : (scalarMotion d Q).Small B.T v
  tangent : Tangent ((scalarMotion d Q).differential d) P
  singular : (scalarMotion d Q).check d basis ι u n r.x ∈ P

theorem MidStable.reconstruct (h : MidStable P T basis ι u d j n r B l s v Q)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ 35000) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d Q) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P h.heavy.prime
  have hD : φ (scalarMotion d Q).D ≠ 0 := by
    have h₀ : φ (pderiv 3 Q) ≠ 0 := h.sep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [Aster71.scalar_rate,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (35000:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

end Aster71
end
end GraphGuardProof

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem midgraph_scale_price (c r l q v : ℕ) (L C₀ : ℚ)
    (hc : 95000 ≤ c) (hr : 35000 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    30000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (35000:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (270000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*35000*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 270000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem MidStable.closed (h : MidStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 35000) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht : 35000 ≤ 35000 := by decide
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*v₀*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) hv h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=30000000*v₀*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)*L by positivity])
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply midgraph_scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

end Aster71
end

end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P J : Ideal (MvPolynomial Coord E)}
  {R F G Q : MvPolynomial Coord E} {B : Box Coord}
  {d : Derivation ℤ E E} {s v b w l : ℕ}

theorem midgraph_separate [Infinite E] [CharP E 2130706433]
    (hp : P.IsPrime) (hd : dim P = 2) (hm : R ∈ P) (hr : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (he : Speeds B l s v) (hs : 109 ≤ s) (hmax : s ≤ 500) (hv : 109 ≤ v)
    (hq : Prime Q) (ha : 3 ∈ Q.vars) (hl : Law Q 3 b w)
    (hb : 2*(b-1) ≤ s) (hb' : b ≤ 251) (hw : w ≤ 64) (hws : 33*v ≤ 20*s+19) (hwv : 2*(w-3)+1 ≤ v)
    (hF : F ∉ Ideal.span {Q}) (hF' : F.totalDegree ≤ 7619) (hfw : WeightCap Fin.val 3284 F)
    (hqp : Q ∈ P) (hfp : F ∈ P) :
    ∃ L ∉ P, Tariff B s v L 1900 ∧
      (∃ g ∈ P, active g 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 g) ≠ 0) ∧
      ∀ J : Ideal (MvPolynomial Coord E),
      J.IsPrime → dim J = 2 → R ∈ J → pderiv 3 R ∉ J →
      Tangent ((scalarMotion d R).differential d) J →
      Q ∈ J → F ∈ J → L ∉ J → J ≤ P := by
  have hu : 0 < Q.degreeOf (Fin.last 3) := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
  have hn := exact_elim hq hu hF
  have pd := Projection.base_dim hp hd hm hr
  have pp : (Projection.base P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨L,hL,hL',hsep⟩ := remove pp pd hn
  have hq' : WeightCap Fin.val w Q := hl.index
  have h₁ := order_cap hq'
  have h₂ := order_cap hfw
  change (roll E 3 Q).natDegree * 3 ≤ w at h₁
  change (roll E 3 F).natDegree * 3 ≤ 3284 at h₂
  have hfull : Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 1900 := by
    refine ⟨?_,?_⟩
    · rw [he.first]
      apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
      have := Nat.mul_le_mul_right b (show (roll E 3 F).natDegree ≤ 1094 by omega)
      omega
    · rw [he.second]
      apply charge hq' hfw hn (dvd_refl _)
      have := Nat.mul_le_mul_right w (show (roll E 3 F).natDegree ≤ 1094 by omega)
      omega
  have hm' : (roll E 3 Q).resultant (roll E 3 F) ∈ Projection.base P := eliminate hqp hu hfp
  obtain ⟨a,heq⟩ := hL
  rw [heq] at hm' hn
  rw [heq,map_mul] at hfull
  have ha' : Projection.lower E a ∈ P := (pp.mem_or_mem hm').resolve_left hL'
  have hne : Projection.lower E a ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
      (right_ne_zero_of_mul hn)
  have hne' : Projection.lower E L ≠ 0 := fun h => hL' (show Projection.lower E L ∈ P by
    rw [h];exact Ideal.zero_mem _)
  have H := hfull.first
  have K := hfull.second
  rw [he.first] at H
  rw [he.second] at K
  have hd' := total_of_cap H
  have hw' : weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a) ≤ 1900*v :=
    Finset.sup_le_iff.mpr K
  rw [totalDegree_mul_of_isDomain hne' hne] at hd'
  rw [weightedTotalDegree_mul _ _ _ hne' hne] at hw'
  obtain ⟨g,hg,hU,hV,hj,hk⟩ := Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
    (by omega)
  refine ⟨Projection.lower E L * pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
  · rw [he.first]
    exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
  · rw [he.second]
    exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
  · intro x hx
    rw [map_mul] at hx
    exact right_ne_zero_of_mul hx
  intro J hj hjd hjr hjr' hjt hjq hjf hjl
  have pj : (Projection.base J).IsPrime := Ideal.comap_isPrime _ _
  have heq' := hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
    (fun h => hjl (Ideal.mul_mem_right _ _ h))
  exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end

set_option maxHeartbeats 1250000
noncomputable section
namespace Aster71.Trace

theorem midgraph_costs {r : Rate} {l : ℕ} (hc : r.c+1 ≤ 117717) :
    ((r.c+1:ℚ)/l)*(35000/l) ≤ 4453705559/(l:ℚ)^2 ∧
    4230043259/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(1900/l) ≤ 4453705559/(l:ℚ)^2 ∧
    4453705559/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(1/l) ≤ 4453823276/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117717 := by exact_mod_cast hc
  rw [pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ (by positivity),
    div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
  all_goals linarith only [hh]

end Aster71.Trace
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

/-- Persistence on a curve forced by a cut on the derivative graph. -/
def MidCut (B₀ : Box Coord) (j₀ : K → Coord → E) (l s v₀ : ℕ)
    (d : Derivation ℤ E E) (b : f.Basis) (ι : K →+* E) (u : E) (n : ℕ) (r : Rate) : Prop :=
  ∀ (R : MvPolynomial Coord E) (b₀ w₁ : ℕ) (G : Ideal (MvPolynomial Coord E)) (T : Finset K),
    Law R 3 b₀ w₁ → 2*(b₀-1) ≤ s → 2*(w₁-3)+1 ≤ v₀ →
    G.IsPrime → dim G = 2 → pderiv 3 R ∉ G →
    (∀ z ∈ T, j₀ z ∈ zeroLocus E G) →
    (∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0) →
    (∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z)) →
    JetData f ι u d j₀ T 3 n →
    (scalarMotion d R).check d b ι u n r.x ∉ G →
    ¬ Cap (load G T j₀ (fun _ => 1)) 2 ((4230043259/(l:ℚ)^2)*coeff (B₀.chart E) G 2) →
    ∃ D, G ≤ D ∧ Trace B₀ D (incident D T j₀) j₀ l s v₀ 42000 ∧
      Still ((scalarMotion d R).differential d) D (9010*(r.x-18826))
        ((scalarMotion d R).check d b ι u n r.x)

theorem Trace.midgraph_trim [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75318) (hl : l ≤ 35000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 109 ≤ s) (hv : 109 ≤ v₀) (hs' : s ≤ 500)
    (graph : MidCut B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
    (hh : Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 35000)
    (hU : Prime U) (hU' : U ∈ G) (hi : 3 ∈ U.vars)
    (hu : Law U 3 b₀ w₀) (hb : 2*(b₀-1) ≤ s) (hb' : b₀ ≤ 251) (hw : w₀ ≤ 64) (hws : 33*v₀ ≤ 20*s+19) (hwv : 2*(w₀-3)+1 ≤ v₀)
    (hV : V ∉ Ideal.span {U}) (hVd : V.totalDegree ≤ 7619) (hVw : WeightCap Fin.val 3284 V)
    (hVz : ∀ z ∈ T, eval (j₀ z) V = 0)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G) (hreg : ∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hLaw : Law R 3 b₀ w₁) (hw' : 2*(w₁-3)+1 ≤ v₀)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V) :
    Cap (load G T j₀ (fun _ => 1)) 2 ((4453705559/(l:ℚ)^2)*coeff (B₀.chart E) G 2) := by
  have hc : r.c+1 ≤ 117717 := by have := hr.tight; omega
  have h₁ : (scalarMotion d R).Small B₀.S s := by
    rw [he.first];exact hLaw.first he.ordinary hb
  have h₂ : (scalarMotion d R).Small B₀.T v₀ := by
    rw [he.second];exact hLaw.second hw'
  have hreg' (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (hjet.aligned z hz).full_regular (by rw [←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
  have hmem : V ∈ G := hh.contains (he.ordinary_charge V)
    (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hVz z hz))
  have hdeg := hu.ordinary.trans hb'
  have ht := hh.midgraph_implies_tangent he (p:=2130706433) (by decide) (by decide)
    hLaw hb hw' hjet.aligned hreg hR hR' hb' hU' hU hdeg ⟨V,hV,hVd,hVz⟩
  have hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G := by
    intro h'
    have hstable : MidStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R :=
      ⟨hh,hjet,hR,hR',hreg',h₁,h₂,ht,h'⟩
    exact hstable.closed hι hd' hchar hr hn hn' he.index hl h3 he.second
      (by intro i;rwa [he.first,mul_one]) he.vertical hRk
      (chart_two hU' hUk hU hV hmem (Or.inl hVk))
  obtain ⟨L,hL,hcost,haux,hsep⟩ := Shadow.midgraph_separate hh.prime hh.dim_eq hR hR' ht he hs hs' hv
    hU hi hu hb (by omega) hw hws hwv hV hVd hVw hU' hmem
  have hgd : affineDegree G ≤ 1913000 := by
    refine (joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
    exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide : 251*7619 ≤ 1913000)
  have hpd := active_partial (hdeg.trans_lt (by decide : 251 < 2130706433)) hi
  let Y₀ := T.filter (fun z => eval (j₀ z) L ≠ 0)
  have hy : Y₀ ⊆ T := filter_subset _ _
  have hj := hjet.sub hy (le_refl 3)
  have hreg₁ := fun z hz => hreg' z (hy hz)
  refine cap_mono ?_ (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right (midgraph_costs (l:=l) hc).2.1 (coeff_nonneg hh.dim_eq.le))
  refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
    (hcost.allowed he.pos he.horizontal he.vertical) ?_
  by_contra hex
  obtain ⟨P,hle,htrace,hstill⟩ := graph R b₀ w₁ G Y₀ hLaw hb hw' hh.prime hh.dim_eq hR'
    (fun z hz => hh.sites z (hy hz)) (fun z hz => hreg z (hy hz)) hreg₁ hj hcheck hex
  exact Trace.midgraph_absurd hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs' hh.prime hh.dim_eq hgd
    ht h₁ h₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
    (L:=L) (fun z hz => (mem_filter.mp hz).2) haux hsep hcheck hle htrace hstill

end Aster71
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

theorem JetData.midgraph_reduced [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75318) (hl : l ≤ 35000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 109 ≤ s) (hv : 109 ≤ v₀) (hs' : s ≤ 500)
    (hu : Law U 3 b₀ w₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(w₀-3)+1 ≤ v₀) (hws : 33*v₀ ≤ 20*s+19)
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 251) (hw' : w₀ ≤ 64) (hq : Prime U)
    (graph : MidCut B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 7619 ∧ WeightCap Fin.val 3284 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 (4453823276/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117717 := by have := hr.tight; omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,hend⟩ := Trace.midgraph_costs (l:=l) hc
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(35000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur := ((hj.curve hu hi (by omega : b₀<2130706433) he hb hw hr
    (by omega) (by omega)).restrict hP)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : 4453705559/(l:ℚ)^2 ≤ 4453823276/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 35000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh₀.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hbase
  let S₀ := W₀.filter (fun z => eval (j₀ z) (pderiv 3 R) ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  have hwt : 2*(a-3)+1 ≤ v₀ := by omega
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hend hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hunk (hf.allowed he hb hwt) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hh₁ : Heavy B₀ P S₀ j₀ s v₀ l C₀ 35000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  exact Trace.midgraph_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
    graph hh₁ hq hbase hi hu hb hb' hw' hws hw hV hVd hVw (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (mem_filter.mp hz).2) hf hwt (hder.midgraph_short hd' hU hu' (hu.ordinary.trans hb'))
    (hU.midgraph_short hu' (hu.ordinary.trans hb')) hVk

end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
/-!
A filtration for the implicit derivative graph. It lives in the original
polynomial ring, so every equality here also holds on non-invariant curves.
Write L for the shift through order three, D for the separant, A for L R
and S for the last partial of D. Read a piece with first index e after
division by D^e. The generators A/D and S*A/D have vertical costs 2 and 1.
The latter consumes a full unit of both base degrees. These two constraints
force a triangular upper half in the sequence of coefficient spaces.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open Finset MvPolynomial Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]{d:Derivation ℤ E E}{R F G:Poly E}
 {a w i j e o t h h' g g' k k':ℕ}
abbrev shift3(d:Derivation ℤ E E):=dr d (1:Poly E) (after 3)
abbrev sep(R:Poly E):=pderiv 3 R
abbrev num(d:Derivation ℤ E E) (R:Poly E):=shift3 d R
abbrev last(R:Poly E):=pderiv 3 (sep R)
abbrev vel(d:Derivation ℤ E E) (R:Poly E):=Implicit.delta d (after 3) R 3
abbrev deriv(d:Derivation ℤ E E) (R:Poly E):=(scalarMotion d R).differential d
/-- e is the denominator exponent. The next three indices bound the
vertical cost, ordinary degree and derivative index, respectively. -/
inductive Piece(d:Derivation ℤ E E) (R:Poly E) (a w:ℕ):
  ℕ→ℕ→ℕ→ℕ→ Poly E→ Prop
 | base {o t:ℕ} {P:Poly E} (ho:WeightCap (fun _=>1) o P)
   (ht:WeightCap Fin.val t P):Piece d R a w 0 0 o t P
 | unitD:Piece d R a w 1 0 0 0 (sep R)
 | slotW:Piece d R a w 1 2 1 4 (num d R)
 | slotV:Piece d R a w 1 1 a w (last R*num d R)
 | zero {e h g k:ℕ}:Piece d R a w e h g k 0
 | sub {e h g k:ℕ} {P Q:Poly E} (hp:Piece d R a w e h g k P)
   (hq:Piece d R a w e h g k Q):Piece d R a w e h g k (P-Q)
 | mul {e h g k i j o t:ℕ} {P Q:Poly E} (hp:Piece d R a w e h g k P)
   (hq:Piece d R a w i j o t Q):Piece d R a w (e+i) (h+j) (g+o) (k+t) (P*Q)
 | mono {e h g k i o t:ℕ} {P:Poly E} (hp:Piece d R a w e h g k P)
   (hh:h≤ i)(hg:g≤o)(hk:k≤t):Piece d R a w e i o t P
namespace Piece
theorem fit(hp:Piece d R a w e h g k F)(he:e=i)(hh:h≤h')(hg:g≤g')
  (hk:k≤k'):Piece d R a w i h' g' k' F:=he ▸ hp.mono hh hg hk
theorem add(hp:Piece d R a w e h g k F)(hq:Piece d R a w e h g k G):
  Piece d R a w e h g k (F+G):=by
 simpa only[zero_sub,sub_neg_eq_add] using hp.sub (zero.sub hq)
theorem scal(hp:Piece d R a w e h g k F)(c:E):
  Piece d R a w e h g k (C c*F):=by
 simpa only[Nat.zero_add] using
  (Piece.base (d:=d) (R:=R) (a:=a) (w:=w) (WeightCap.const c) (WeightCap.const c)).mul hp
theorem sum{ι:Type}{s:Finset ι}{f:ι→ Poly E}
  (hf:∀i∈s,Piece d R a w e h g k (f i)):
  Piece d R a w e h g k (∑i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using (zero:Piece d R a w e h g k 0)
 | @insert x s hx ih=>
  rw[sum_insert hx]
  exact(hf x (mem_insert_self ..)).add (ih fun y hy=>hf y (mem_insert_of_mem hy))
end Piece
/-- a = floor(s/2), w = ceil(v/2) are sufficient. -/
structure Data(R:Poly E) (a w:ℕ):Prop where
 ha:1≤a
 hw:4≤w
 ordinary:WeightCap (fun _=>1) (a+1) R
 index:WeightCap Fin.val (w+2) R
theorem from_law{b u s v:ℕ}(hr:Law R 3 b u)(hb:2*(b-1)≤ s)
  (hu:2*(u-3)+1≤v)(hs:109≤ s)(hv:109≤v):
  Data R (s/2) ((v+1)/2):=
 ⟨by omega,by omega,WeightCap.of_total (hr.ordinary.trans (by omega)),
   hr.index.mono (by omega)⟩
theorem scaled(d:Derivation ℤ E E)(R F:Poly E):
  deriv d R F=sep R*vel d R F:=by
 unfold deriv scalarMotion Motion.differential vel Implicit.delta
 rw[dr_apply,dr_apply]
 simp only[Implicit.motion,sep,mul_assoc,mul_add,mul_sum]
theorem split_vel(d:Derivation ℤ E E)(R F:Poly E):
  vel d R F=sep R*shift3 d F-num d R*pderiv 3 F:=
 Implicit.delta_formula ..
namespace Data
variable(z:Data R a w)
include z
theorem shift{o t:ℕ}(ho:WeightCap (fun _=>1) o F)(ht:WeightCap Fin.val t F):
  Piece d R a w 0 0 o (t+1) (shift3 d F):=
 .base (dr_cap d _ _ WeightCap.one (after_one 3) ho)
  (dr_cap d _ _ (WeightCap.one.mono (by decide:0≤1)) (after_index 3) ht)
theorem base_vel{o t:ℕ}(ho:WeightCap (fun _=>1) o F)(ht:WeightCap Fin.val t F):
  Piece d R a w 0 0 (o+a) (t+w) (vel d R F):=by
 refine .base ?_ ?_
 · exact(Implicit.weight_delta d _ _ _ (after_one 3) z.ordinary ho).mono (by omega)
 · exact(Implicit.weight_delta d _ _ _ (after_index 3) z.index ht).mono (by
    change t+(w+2-3+1)≤t+w
    have:=z.hw
    omega)
theorem sep_bounds:WeightCap (fun _=>1) a (sep R) ∧
  WeightCap Fin.val (w-1) (sep R):=
 ⟨(z.ordinary.pd 3).mono (by omega),(z.index.pd 3).mono (by
  change w+2-3≤w-1
  omega)⟩
theorem last_bounds:WeightCap (fun _=>1) (a-1) (last R) ∧
  WeightCap Fin.val (w-4) (last R):=
 ⟨z.sep_bounds.1.pd 3,(z.sep_bounds.2.pd 3).mono (by
  change w-1-3≤w-4
  omega)⟩
theorem num_bounds(d:Derivation ℤ E E):WeightCap (fun _=>1) (a+1) (num d R) ∧
  WeightCap Fin.val (w+3) (num d R):=
 ⟨dr_cap (n:=a+1) (c:=0) d _ _ WeightCap.one (after_one 3) z.ordinary,
  dr_cap (n:=w+2) (c:=1) d _ _ (WeightCap.one.mono (by decide:0≤1)) (after_index 3) z.index⟩
theorem num_last(d:Derivation ℤ E E):
  Piece d R a w 0 0 a w (pderiv 3 (num d R)):=
 .base (((z.num_bounds d).1.pd 3).mono (by omega))
  (((z.num_bounds d).2.pd 3).mono (by change w+3-3≤w;omega))
theorem rate(d:Derivation ℤ E E):
  Piece d R a w 1 1 a w (vel d R (sep R)):=by
 rw[split_vel,mul_comm (num d R)]
 refine Piece.sub ?_ Piece.slotV
 have hw:=z.hw
 exact(Piece.unitD.mul (z.shift z.sep_bounds.1 z.sep_bounds.2)).mono
  Dp (by omega) (by omega)
theorem riseW(d:Derivation ℤ E E):
  Piece d R a w (1+1) (2+1) (1+a) (4+w) (deriv d R (num d R)):=by
 rw[scaled,split_vel,mul_sub]
 have H:=z.shift (d:=d) (z.num_bounds d).1 (z.num_bounds d).2
 exact((Piece.unitD.mul (Piece.unitD.mul H)).mono Dp (by omega) (by omega)).sub
  ((Piece.unitD.mul (Piece.slotW.mul (z.num_last d))).mono Dp (by omega) (by omega))
theorem riseV(d:Derivation ℤ E E):
  Piece d R a w (1+1) (1+1) (a+a) (w+w) (deriv d R (last R*num d R)):=by
 have ha:=z.ha
 have hw:=z.hw
 have hl:Piece d R a w 0 0 (a-1) (w-4) (last R):= .base z.last_bounds.1 z.last_bounds.2
 have H:=z.shift (d:=d) (z.num_bounds d).1 (z.num_bounds d).2
 have h₁:=Piece.unitD.mul ((z.base_vel (d:=d) z.last_bounds.1 z.last_bounds.2).mul Piece.slotW)
 have h₂:=hl.mul (Piece.unitD.mul (Piece.unitD.mul H))
 have h₃:=Piece.unitD.mul (Piece.slotV.mul (z.num_last d))
 have he:deriv d R (last R*num d R) =
   sep R*(vel d R (last R)*num d R) +
   (last R*(sep R*(sep R*shift3 d (num d R))) -
    sep R*((last R*num d R)*pderiv 3 (num d R))):=by
  rw[scaled,Derivation.leibniz,split_vel d R (num d R)]
  simp only[smul_eq_mul]
  ring
 rw[he]
 exact(h₁.mono Dp (by omega) (by omega)).add
  ((h₂.mono Dp (by omega) (by omega)).sub
   (h₃.mono Dp (by omega) (by omega)))
end Data
namespace Piece
theorem rise(hp:Piece d R a w e h g k F)(z:Data R a w):
  Piece d R a w (e+1) (h+1) (g+a) (k+w) (deriv d R F):=by
 induction hp with
 | base ho ht=>
  rw[scaled]
  exact(Piece.unitD.mul (z.base_vel ho ht)).mono Dp (by omega) (by omega)
 | unitD=>
  rw[scaled]
  exact(Piece.unitD.mul (z.rate d)).mono Dp (by omega) (by omega)
 | slotW=>exact z.riseW d
 | slotV=>exact z.riseV d
 | zero=>rw[map_zero];exact .zero
 | sub _ _ ih iq=>rw[map_sub];exact ih.sub iq
 | mul hp hq ih iq=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact((hp.mul iq).fit (by omega) (by omega) (by omega) (by omega)).add
   ((hq.mul ih).fit (by omega) (by omega) (by omega) (by omega))
 | mono _ _ _ _ ih=>exact ih.mono (by omega) (by omega) (by omega)
theorem iterated(hp:Piece d R a w e h g k F)(z:Data R a w)(i:ℕ):
  Piece d R a w (e+i) (h+i) (g+i*a) (k+i*w) ((deriv d R)^[i] F):=by
 induction i with
 | zero=>simpa
 | succ i ih=>
  rw[Function.iterate_succ_apply']
  simp only[Nat.succ_mul,←Nat.add_assoc]
  exact ih.rise z
end Piece
/-- At cost n the residual ordinary and index widths are bounded by a*n
and w*n. The exponent e is tracked exactly along each matrix diagonal. -/
abbrev Section(d:Derivation ℤ E E) (R:Poly E) (a w e n:ℕ) (F:Poly E):=
 Piece d R a w e n (n*a) (n*w) F
namespace Section
theorem mul(hp:Section d R a w e h F)(hq:Section d R a w i j G):
  Section d R a w (e+i) (h+j) (F*G):=by
 unfold Section
 rw[add_mul,add_mul]
 exact Piece.mul hp hq
theorem pow(hp:Section d R a w e h F)(n:ℕ):
  Section d R a w (n*e) (n*h) (F^n):=by
 induction n with
 | zero=>
  simp only[pow_zero,zero_mul,Section]
  exact Piece.base WeightCap.one WeightCap.one
 | succ n ih=>rw[pow_succ,Nat.succ_mul,Nat.succ_mul];exact Section.mul ih hp
theorem prod{ι:Type}{s:Finset ι}{f:ι→ Poly E}{p q:ι→ℕ}
  (hf:∀i∈s,Section d R a w (p i) (q i) (f i)):
  Section d R a w (∑i∈s,p i) (∑i∈s,q i) (∏i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>
  simp only[sum_empty,prod_empty,Section,zero_mul]
  exact Piece.base WeightCap.one WeightCap.one
 | @insert x s hx ih=>
  rw[sum_insert hx,sum_insert hx,prod_insert hx]
  exact Section.mul (hf x (mem_insert_self ..)) (ih fun y hy=>hf y (mem_insert_of_mem hy))
theorem iterate(hp:Section d R a w e h F)(z:Data R a w)(i:ℕ):
  Section d R a w (e+i) (h+i) ((deriv d R)^[i] F):=by
 unfold Section
 rw[add_mul,add_mul]
 exact hp.iterated z i
end Section
namespace Data
variable(z:Data R a w)
include z
theorem denom(d:Derivation ℤ E E):
  Section d R a w 1 1 (scalarMotion d R).D:=by
 have hd:Piece d R a w 0 0 a (w-1) (sep R):= .base z.sep_bounds.1 z.sep_bounds.2
 change Piece d R a w 1 1 (1*a) (1*w) (sep R*sep R)
 rw[one_mul,one_mul]
 exact(Piece.unitD.mul hd).mono Dp (by omega) (by omega)
theorem flow(d:Derivation ℤ E E)(i:ℕ):
  Section d R a w i (i+1) ((scalarMotion d R).flow d i):=by
 induction i with
 | zero=>
  have ha:=z.ha
  rw[Motion.flow]
  change Piece d R a w 0 1 (1*a) (1*w) (MvPolynomial.X 0)
  rw[one_mul,one_mul]
  have h₀:Piece d R a w 0 0 1 0 (MvPolynomial.X 0):=
   .base (WeightCap.var _) (WeightCap.var _)
  exact h₀.mono Dp ha (Nat.zero_le _)
 | succ i ih=>
  have ht:Section d R a w 1 1 (scalarMotion d R).R:=by
   unfold Section
   rw[one_mul,one_mul]
   exact(z.rate d).add (z.rate d)
  rw[Motion.flow,Motion.step]
  have h₀:=ih.rise z
  have h₁:=Section.mul ht ih
  rw[Nat.add_comm 1 i,Nat.add_comm 1 (i+1)] at h₁
  apply Piece.scal
  refine Piece.sub ?_ (h₁.scal _)
  simp only[Nat.succ_mul] at h₀ ⊢
  exact h₀
omit z in
theorem defect_coeff{σ:Type}(D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)
  (P Q:Polynomial E){n i:ℕ}(hi:i<n):
  (Aster71.defect D G n P Q).coeff i =
   D^i*MvPolynomial.C (P.coeff i) -
   ∑j∈antidiagonal i,(D^j.1*MvPolynomial.C (Q.coeff j.1))*G j.2:=by
 rw[Aster71.defect,Polynomial.ofFn_coeff_eq_val_of_lt _ hi]
theorem defect(d:Derivation ℤ E E)(P Q:Polynomial E){n i:ℕ}(hi:i<n):
  Section d R a w i (i+1)
   ((Aster71.defect (scalarMotion d R).D ((scalarMotion d R).flow d) n P Q).coeff i):=by
 rw[defect_coeff _ _ _ _ hi]
 have hd (j:ℕ) (c:E):Section d R a w j j ((scalarMotion d R).D^j*C c):=by
  rw[mul_comm]
  have hh:=Section.pow (z.denom d) j
  rw[mul_one] at hh
  exact hh.scal _
 refine Piece.sub ?_ (Piece.sum (fun j hj=> ?_))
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
 refine Piece.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=J) (R:=E))]
 refine Piece.scal ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he];exact Piece.zero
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
theorem price_shift(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))(hi:i<n):
  Entry d R a w i j ((V*Polynomial.X^j).coeff i):=by
 rw[Polynomial.coeff_mul_X_pow']
 split_ifs with hj
 · exact fun _=>⟨hj,hV _ (by omega)⟩
 exact fun hn=>(hn rfl).elim
theorem row(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))
  (hW:∀i<n,Section d R a w i (i+1) (W.coeff i))(hi:i<n)(j:Col x y):
  Entry d R a w i (index j) (shiftRow V W i j):=by
 cases j with
 | inl j=>exact price_shift hV hi
 | inr j=>exact price_shift hW hi
theorem square_bound(hV:∀i<n,Section d R a w i (i+1) (V.coeff i))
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
   exact(square_identity hy).trans (add_comm _ _))
 rwa[hcard] at hc
variable{f:Family}{basis:f.Basis}{ι:K →+* E}{u:E}{q:Rate}
theorem Data.check(z:Data R a w)(d:Derivation ℤ E E)(basis:f.Basis)
  (ι:K →+* E)(u:E)(hq:q.Valid basis.d)(hn:2*q.x≤n):
  Section d R a w (q.x*q.x-basis.d*basis.d) (q.wt basis.d)
   ((scalarMotion d R).check d basis ι u n q.x):=by
 have hd:basis.d≤q.x:=by
  obtain⟨hl,hx,_⟩:=hq.bounds
  omega
 have he:q.wt basis.d=q.x*q.x-basis.d*basis.d+2*q.x:=by
  unfold Rate.wt
  have:=Nat.mul_le_mul hd hd
  omega
 rw[he]
 unfold Motion.check Family.Basis.sourceL Family.Basis.sourceR
 exact square_bound (fun _ hi=>z.defect d _ _ hi) (fun _ hi=>z.defect d _ _ hi) hd hn
theorem Data.persist(z:Data R a w)(d:Derivation ℤ E E)(basis:f.Basis)
  (ι:K →+* E)(u:E)(hq:q.Valid basis.d)(hn:2*q.x≤n)(i:ℕ):
  Section d R a w (q.x*q.x-basis.d*basis.d+i) (q.wt basis.d+i)
   ((deriv d R)^[i] ((scalarMotion d R).check d basis ι u n q.x)):=
 Section.iterate (z.check d basis ι u hq hn) z i
end Aster71.MidPole
end
/-! Normal forms and the chart on D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable{E:Type} [Field E]{d:Derivation ℤ E E}{R F G:Poly E}
 {a w e h g k i j o t r n m:ℕ}
/-- The span of products D^i A^r (S A)^j F. The three resource
inequalities are independent. -/
inductive Span(d:Derivation ℤ E E) (R:Poly E) (a w e h g k:ℕ):Poly E→ Prop
 | term (i r j o t:ℕ) (F:Poly E)
   (ho:WeightCap (fun _=>1) o F)(ht:WeightCap Fin.val t F)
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
theorem mul_term(hf:Span d R a w e h g k F){p q s u v b c:ℕ}
  (ho:WeightCap (fun _=>1) o G)(ht:WeightCap Fin.val t G)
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
 | term p q s _ _ _ ho ht he hh hg hk=>exact hf.mul_term ho ht he hh hg hk
 | sub _ _ ih iq=>rw[mul_sub];exact ih.sub iq
end Span
theorem Piece.normal(hf:Piece d R a w e h g k F):Span d R a w e h g k F:=by
 induction hf with
 | @base g k F ho ht=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=0) (h:=0)
   (g:=g) (k:=k) 0 0 0 _ _ _ ho ht rfl le_rfl
   (by simp) (by simp):Span d R a w 0 0 _ _ _)
 | unitD=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=0) (g:=0) (k:=0)
   1 0 0 0 0 1 WeightCap.one WeightCap.one rfl Dp (by simp) (by simp))
 | slotW=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=2) (g:=1) (k:=4)
   0 1 0 0 0 1 WeightCap.one WeightCap.one rfl Dp (by simp) (by simp))
 | slotV=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=1) (g:=a) (k:=w)
   0 0 1 0 0 1 WeightCap.one WeightCap.one rfl Dp (by simp) (by simp))
 | @zero e h g k=>
  simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=e) (h:=h) (g:=g) (k:=k)
   e 0 0 0 0 0 WeightCap.zero WeightCap.zero (by omega) (by omega) (by simp) (by simp))
 | sub _ _ ih iq=>exact ih.sub iq
 | mul _ _ ih iq=>exact ih.mul iq
 | mono _ hh hg hk ih=>exact ih.mono hh hg hk
section Lift
variable{σ τ:Type}{B:Embedding E σ τ}{P Q:MvPolynomial σ E}
theorem lifts_mono(hp:B.lifts P i)(he:i≤j):B.lifts P j:=by
 obtain⟨g,hg,h⟩:=hp
 exact⟨g,hg.trans he,h⟩
theorem lifts_mul(hp:B.lifts P i)(hq:B.lifts Q j):B.lifts (P*Q) (i+j):=by
 obtain⟨g,hg,h⟩:=hp
 obtain⟨f,hf,h'⟩:=hq
 exact⟨g*f,(totalDegree_mul ..).trans (Nat.add_le_add hg hf),by rw[map_mul,h,h']⟩
theorem lifts_sub(hp:B.lifts P i)(hq:B.lifts Q i):B.lifts (P-Q) i:=by
 obtain⟨g,hg,h⟩:=hp
 obtain⟨f,hf,h'⟩:=hq
 exact⟨g-f,(totalDegree_sub ..).trans (max_le hg hf),by rw[map_sub,h,h']⟩
end Lift
variable(B:Box J)
local notation "Y" => Option J
/-- One block costs 500*l. In the lower half of the polygon W and
the old chart can be used independently. The other slots are powers of V. -/
abbrev Slots(l:ℕ):=(B.Exps 253×Fin (250*l+1)) ⊕ Fin (500*l+1)
abbrev inc(E:Type) [Field E]:Poly E →ₐ[E] MvPolynomial Y E:=
 rename (some:J→Y)
abbrev W(E:Type) [Field E]:MvPolynomial Y E:=MvPolynomial.X none
abbrev V(R:Poly E):=inc E (last R)*W E
def flat(B:Box J):B.Exps 253:=⟨0,by simp[Box.mem,inside]⟩
def origin(B:Box J)(i:J):B.Exps 253:=⟨Finsupp.single i 1,by
 rw[Box.mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul]
 exact⟨(B.first i).trans (by omega),(B.second i).trans (by omega)⟩⟩
def tile(l:ℕ)(R:Poly E):Slots B l→MvPolynomial Y E
 | .inl (x,i)=>inc E (monomial x.val 1)*W E^i.val
 | .inr j=>V R^j.val
def chart{l:ℕ}(hl:0<l)(R:Poly E):Embedding E Y (Slots B l) where
 tile:=aeval (tile B l R)
 slot
  | .some i=> .inl (origin B i,0)
  | .none=> .inl (flat B,⟨1,by omega⟩)
 unit:=by
  intro i
  cases i with
  | none=>simp[tile,flat,monomial_zero',W]
  | some i=>
   rw[aeval_X]
   change inc E (MvPolynomial.X i)*W E^0=_
   simp[inc]
theorem split_box{x:J →₀ ℕ}(hx:B.mem (n+m) x):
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
theorem chart_mono(hl:0<l){x:J →₀ ℕ}(hx:B.mem (253*n) x)
  (hr:r≤250*l*n)(c:E):
  (chart B hl R).lifts (inc E (monomial x c)*W E^r) n:=by
 induction n generalizing x r with
 | zero=>
  have he:x=0:=(Finsupp.degree_eq_zero_iff _).mp
   (Nat.eq_zero_of_le_zero (by simpa using B.degree hx))
  have hr':r=0:=by omega
  subst x r
  rw[monomial_zero',pow_zero,mul_one]
  exact⟨C c,by simp,((chart B hl R).tile.commutes c).trans ((inc E).commutes c).symm⟩
 | succ n ih=>
  rw[Nat.mul_succ] at hx hr
  obtain⟨u,v,rfl,hu,hv⟩:=split_box B hx
  let k:=min r (250*l)
  have hk:k≤r:=min_le_left _ _
  have hk':k≤250*l:=min_le_right _ _
  obtain⟨P,hP,he⟩:=ih hu (show r-k≤250*l*n by unfold k;omega)
  let I:Slots B l:= .inl (⟨v,hv⟩,⟨k,by omega⟩)
  refine⟨P*MvPolynomial.X I,(totalDegree_mul ..).trans
   (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
  rw[map_mul,he]
  have hi:(chart B hl R).tile (MvPolynomial.X I) =
    inc E (monomial v 1)*W E^k:=by
   unfold chart
   rw[aeval_X]
   rfl
  rw[hi,mul_mul_mul_comm,←map_mul,monomial_mul_monomial,mul_one,←pow_add,Nat.sub_add_cancel hk]
theorem chart_base(hl:0<l)(hs:WeightCap B.S (B.a*(253*n)) F)
  (ht:WeightCap B.T (B.b*(253*n)) F)(hr:r≤250*l*n):
  (chart B hl R).lifts (inc E F*W E^r) n:=by
 choose P hP he using fun x: ↥F.support=>
  chart_mono B (R:=R) hl (n:=n) (x:=x.val) ⟨hs x.val x.property,ht x.val x.property⟩
   hr (F.coeff x.val)
 refine⟨∑x,P x,totalDegree_finsetSum_le fun i _=>hP i,?_⟩
 rw[map_sum]
 simp_rw [he]
 rw[←sum_mul,←map_sum]
 exact congrArg (fun y=>inc E y*W E^r)
  ((sum_attach F.support (fun x=>monomial x (F.coeff x))).trans (as_sum F).symm)
theorem chart_high(hl:0<l)(hj:j≤500*l*n):
  (chart B hl R).lifts (V R^j) n:=by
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
  let I:Slots B l:= .inr ⟨k,by omega⟩
  refine⟨P*MvPolynomial.X I,(totalDegree_mul ..).trans
   (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
  have hi:(chart B hl R).tile (MvPolynomial.X I)=V R^k:=by
   unfold chart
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
theorem fits_limit{x:ℕ}(ha:500*l*a≤253*x)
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
theorem section_lift{s v:ℕ}(hs:Speeds B l s v)
  (ha:500*l*a≤253*B.a)(hw:500*l*w≤253*B.b)
  {U:Type} [CommRing U](φ:MvPolynomial Y E →+* U)
  (hW:φ (inc E (sep R))*φ (W E)=φ (inc E (num d R)))
  (hf:Section d R a w e (n*(500*l)) F):
  ∃P,(chart B hs.pos R).lifts P (n+1) ∧
   φ (inc E F)=φ (inc E (sep R))^e*φ P:=by
 have hh:=hf.normal
 clear hf
 induction hh with
 | term i r j o t G ho ht he hv hg hk=>
  obtain⟨p,q,hpq,hr,hj,hwidth⟩:=pack hs.pos hv
  have hz:WeightCap B.S (B.a*(253*p)) G:=by
   rw[hs.first]
   exact ho.mono (fits_limit ha (by omega) hwidth)
  have hy:WeightCap B.T (B.b*(253*p)) G:=by
   rw[hs.second]
   exact ht.mono (fits_limit hw (by omega) hwidth)
  refine⟨(inc E G*W E^r)*V R^j,lifts_mono
   (lifts_mul (chart_base B hs.pos hz hy hr) (chart_high B hs.pos hj)) hpq,?_⟩
  rw[←he]
  simp only[V,map_mul,map_pow,←hW,pow_add,mul_pow]
  ring
 | sub _ _ ih iq=>
  obtain⟨P,hp,he⟩:=ih
  obtain⟨Q,hq,he'⟩:=iq
  exact⟨P-Q,lifts_sub hp hq,by rw[map_sub,map_sub,map_sub,he,he',mul_sub]⟩
theorem scaled_lift{s v:ℕ}(hs:Speeds B l s v)(hs':109≤ s)(hv:109≤v)
  {U:Type} [CommRing U](φ:MvPolynomial Y E →+* U)
  (hW:φ (inc E (sep R))*φ (W E)=φ (inc E (num d R)))
  (hf:Section d R (s/2) ((v+1)/2) e n F):
  ∃P,(chart B hs.pos R).lifts P (n+1) ∧
   φ (inc E (F^(500*l)))=φ (inc E (sep R))^((500*l)*e)*φ P:=by
 have hp:=Section.pow hf (500*l)
 rw[mul_comm (500*l) n] at hp
 refine section_lift B hs ?_ ?_ φ hW hp
 · rw[mul_comm 500 l,mul_assoc]
   exact(Nat.mul_le_mul_left l (show 500*(s/2)≤253*s by omega)).trans
    (by rw[mul_left_comm];exact Nat.mul_le_mul_left _ hs.horizontal)
 · rw[mul_comm 500 l,mul_assoc]
   exact(Nat.mul_le_mul_left l (show 500*((v+1)/2)≤253*v by omega)).trans
    (by rw[mul_left_comm];exact Nat.mul_le_mul_left _ hs.vertical)
end Aster71.MidPole
end
/-! Projection of the regular graph to its four original coordinates.
The fifth coordinate is W = A / D. All comparisons below take place on
the open set D ≠ 0. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{F D A:Poly E}{f:Ext E}
 {P:Ideal (Poly E)}{Q:Ideal (Ext E)}{x:J→E}{n k:ℕ}
theorem degree_induct{σ:Type}(T:ℕ→MvPolynomial σ E→ Prop)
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
def liftPoint(D A:Poly E)(x:J→E):Y→E
 | some i=>x i
 | none=>eval x A/eval x D
theorem inc_eval(y:Y→E)(F:Poly E):
  eval y (inc E F)=eval (y ∘ some) F:=by
 simp[inc,eval_rename]
theorem inc_thick{y:Y→E}(hf:F∈thick (y ∘ some) n):
  inc E F∈thick y n:=by
 have h:Ideal.map (inc E) (thick (y ∘ some) 1)≤thick y 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro G hG
  change inc E G∈thick y 1
  rw[thick_one,aeval_eq_eval,inc_eval,←aeval_eq_eval]
  exact thick_one.mp hG
 have he:Ideal.map (inc E) (thick (y ∘ some) n)≤thick y n:=by
  rw[thick_eq_pow,thick_eq_pow y,Ideal.map_pow]
  exact Ideal.pow_right_mono h _
 exact he (Ideal.mem_map_of_mem _ hf)
theorem midgraph_exists(hp:P.IsPrime)(hs:D∉P)(A:Poly E):
  ∃Q:Ideal (Ext E),Q.IsPrime∧base Q=P∧eqn D A∈Q:=by
 obtain⟨K,inst,φ,rfl⟩:=prime_map hp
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
theorem midgraph_clear(D A:Poly E)(hd:D.totalDegree+1≤k)(ha:A.totalDegree≤k)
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
  refine degree_induct (fun m p=> ∃g:Poly E,g.totalDegree≤ m*k ∧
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
theorem midgraph_dimension(hp:Q.IsPrime)(he:eqn D A∈Q)(hd:D∉base Q):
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
   obtain⟨g,hg,h⟩:=midgraph_clear D A (k:=c) (by unfold c;omega) (by unfold c;omega) hp'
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
section Jets
variable{σ:Type}{U:Ideal (MvPolynomial σ E)}{y:σ→E}
  {H G:MvPolynomial σ E}
theorem inverse_jet(h:eval y H≠0)(n:ℕ):
  ∃F,1-H*F∈thick y (n+1):=by
 let c:=C (σ:=σ) (eval y H)⁻¹
 have h₁:1-H*c∈thick y 1:=by
  rw[thick_one,aeval_eq_eval,map_sub,map_one,map_mul,eval_C,mul_inv_cancel₀ h,sub_self]
 induction n with
 | zero=>exact⟨c,h₁⟩
 | succ n ih=>
  obtain⟨F,hF⟩:=ih
  refine⟨c+(1-H*c)*F,?_⟩
  rw[show 1-H*(c+(1-H*c)*F)=(1-H*F)*(1-H*c) by ring]
  rw[thick_eq_pow] at hF ⊢
  rw[pow_succ]
  exact Ideal.mul_mem_mul hF h₁
theorem cancel_jet(hh:eval y H≠0)(hu:thick y (n+1)≤U)
  (hf:H*G∈U):G∈U:=by
 obtain⟨F,hF⟩:=inverse_jet hh n
 rw[show G=F*(H*G)+G*(1-H*F) by ring]
 exact U.add_mem (U.mul_mem_left F hf) (U.mul_mem_left G (hu hF))
end Jets
def sectionAt(F:Poly E):Embedding E J Y where
 tile:=aeval (fun i=>Option.elim i F MvPolynomial.X)
 slot:=some
 unit:=by intro i;rw[aeval_X];rfl
theorem sectionAt_inc(F G:Poly E):(sectionAt F).tile (inc E G)=G:=by
 have he:(sectionAt F).tile.comp (inc E)=AlgHom.id E (Poly E):=by
  ext i
  simp[sectionAt,inc]
 exact DFunLike.congr_fun he G
theorem approximate(hd:eval x D≠0)(A:Poly E)(n:ℕ):
  ∃F:Poly E,(sectionAt F).image x=liftPoint D A x∧D*F-A∈thick x (n+1):=by
 obtain⟨g,hg⟩:=inverse_jet hd n
 have he:D*(g*A)-A∈thick x (n+1):=by
  rw[show D*(g*A)-A=(-A)*(1-D*g) by ring]
  exact Ideal.mul_mem_left _ _ hg
 refine⟨g*A,?_,he⟩
 have h₁:D*(g*A)-A∈thick x 1:=by
  rw[thick_eq_pow] at he
  have hl:=Ideal.pow_le_pow_right (I:=thick x 1) (show 1≤n+1 by omega)
  rw[pow_one] at hl
  exact hl he
 rw[thick_one,aeval_eq_eval,map_sub,map_mul,sub_eq_zero] at h₁
 funext i
 cases i with
 | some i=>exact(sectionAt (g*A)).value x i
 | none=>
  change eval x ((sectionAt (g*A)).tile (MvPolynomial.X none))=eval x A/eval x D
  rw[sectionAt,aeval_X]
  exact(eq_div_iff hd).mpr ((mul_comm _ _).trans h₁)
theorem local_size(he:eqn D A∈Q)(hd:eval x D≠0)(n:ℕ):
  localSize Q (liftPoint D A x) n=localSize (base Q) x n:=by
 obtain⟨g,hg,hg'⟩:=approximate hd A n
 let B:=sectionAt g
 let U:=base Q⊔thick x (n+1)
 let y:=liftPoint D A x
 let L:=Q⊔thick y (n+1)
 have hEq:B.tile (eqn D A)∈thick x (n+1):=by
  unfold B
  rw[eqn,map_sub,map_mul,sectionAt_inc,sectionAt_inc]
  change D*aeval (fun i:Y=>Option.elim i g MvPolynomial.X) (MvPolynomial.X none)-A∈_
  rw[aeval_X]
  exact hg'
 have hloc:L=B.pull U:=by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro p hp
    obtain⟨q,_,h⟩:=midgraph_clear D A (k:=D.totalDegree+1+A.totalDegree)
     (by omega) (by omega) (le_refl p.totalDegree)
    have hq:q∈base Q:=by
     have hh:=Q.sub_mem (Q.mul_mem_left (inc E D^p.totalDegree) hp)
      ((Ideal.span_singleton_le_iff_mem _).mpr he h)
     rw[sub_sub_cancel] at hh
     exact hh
    have h':B.tile (inc E D^p.totalDegree*p-inc E q)∈U:=by
     have hle:Ideal.span {eqn D A}≤B.pull (thick x (n+1)):=
      (Ideal.span_singleton_le_iff_mem _).mpr hEq
     exact Ideal.mem_sup_right (hle h)
    have hac (f:Poly E):B.tile (inc E f)=f:=sectionAt_inc g f
    rw[map_sub,map_mul,map_pow,hac,hac] at h'
    have h'':=U.add_mem h' (show q∈U from Ideal.mem_sup_left hq)
    rw[sub_add_cancel] at h''
    exact cancel_jet (H:=D^p.totalDegree) (by rw[map_pow];exact pow_ne_zero _ hd)
     (show thick x (n+1)≤U from le_sup_right) h''
  · change thick y (n+1)≤B.pull U
    rw[show y=B.image x from hg.symm]
    exact(B.thick_map x _).trans (Ideal.comap_mono le_sup_right)
  intro p hp
  have hi:∀t∈U,inc E t∈L:=by
   intro t ht
   obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp ht
   rw[map_add]
   exact L.add_mem (Ideal.mem_sup_left ha)
    (Ideal.mem_sup_right (inc_thick (y:=y) hb))
  have hw:inc E g-W E∈L:=by
   have hm:=hi _ (Ideal.mem_sup_right hg')
   rw[map_sub,map_mul] at hm
   refine cancel_jet (y:=y) (H:=inc E D) (by rw[inc_eval];exact hd)
    (show thick y (n+1)≤L from le_sup_right) ?_
   rw[mul_sub]
   have h₀:=L.sub_mem hm (show eqn D A∈L from Ideal.mem_sup_left he)
   rw[eqn,sub_sub_sub_cancel_right] at h₀
   exact h₀
  have hc:inc E (B.tile p)-p∈L:=by
   let π:=Ideal.Quotient.mkₐ E L
   have hh:π.comp ((inc E).comp B.tile)=π:=by
    ext i
    cases i with
    | some i=>
     rw[AlgHom.comp_apply,AlgHom.comp_apply,show B.tile (MvPolynomial.X (some i)) =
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
  have ht:=L.sub_mem (hi (B.tile p) hp) hc
  rw[sub_sub_cancel] at ht
  exact ht
 rw[←B.local_eq (base Q) x n]
 unfold localSize
 rw[B.pull_local]
 exact congrArg (fun I:Ideal (Ext E)=>finrank E (Ext E ⧸ I)) hloc
end Aster71.MidPole
end
end
section
set_option linter.all false
set_option Elab.async false
/-! Filtered rank on the derivative graph. A layer with W exponent k
has the forced factor S^(2*k-m) when k is above m/2. Multiples of D in
this layer reduce to the preceding layer by D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
section Subspace
variable{E U:Type} [Field E][CommRing U][Algebra E U]
def times(x:U)(V:Submodule E U):=V.map (LinearMap.mul E U x)
instance times_finite {x:U} {V:Submodule E U} [FiniteDimensional E V]:
  FiniteDimensional E (times x V):=by unfold times;infer_instance
theorem times_rank[IsDomain U]{x:U}(hx:x≠0)(V:Submodule E U):
  finrank E (times x V)=finrank E V:=
 (Submodule.equivMapOfInjective (LinearMap.mul E U x)
  (fun _ _ h=>mul_left_cancel₀ hx h) V).finrank_eq.symm
theorem residual_rank[IsDomain U]{D x:U}(hD:D≠0)
  {V M P:Submodule E U} [FiniteDimensional E V][FiniteDimensional E M]
  (h₁:∀z∈P,D*z∈V)(h₂:∀z∈P,x*(D*z)∈M):
  finrank E (M⊔times x V:Submodule E U)+finrank E P≤finrank E M+finrank E V:=by
 by_cases hx:x=0
 · have h:times x V= ⊥ := by simp[times,hx]
   rw[h,sup_bot_eq]
   have h':times D P≤V:=by rintro _ ⟨z,hz,rfl⟩;exact h₁ z hz
   exact Nat.add_le_add_left ((times_rank hD P).ge.trans (Submodule.finrank_mono h')) _
 have hi:times (x*D) P≤M⊓times x V:=by
  rintro _ ⟨z,hz,rfl⟩
  change x*D*z∈M⊓times x V
  rw[mul_assoc]
  exact⟨h₂ z hz,D*z,h₁ z hz,rfl⟩
 have he:=Submodule.finrank_sup_add_finrank_inf_eq M (times x V)
 have hr:=Submodule.finrank_mono hi
 rw[times_rank (mul_ne_zero hx hD)] at hr
 rw[times_rank hx V] at he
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
instance level_finite:FiniteDimensional E (level B l Q n):=by unfold level;infer_instance
theorem level_iff:x∈level B l Q n↔
  ∃f∈B.frame E (B.a*n/(500*l)) (B.b*n/(500*l)),up Q f=x:=by
 constructor
 · rintro ⟨u,hu,rfl⟩
   obtain⟨f,hf,rfl⟩:=B.mem_view.mp hu
   exact⟨f,hf,rfl⟩
 · rintro ⟨f,hf,rfl⟩
   exact⟨_,B.mem_view.mpr ⟨f,hf,rfl⟩,rfl⟩
theorem H_eq:H B l Q n =
  B.size (base Q) (B.a*n/(500*l)) (B.b*n/(500*l)):=
 (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.symm
theorem H_chart(hl:0<l)(B:Box J)(Q:Ideal (Ext E))(n:ℕ):
  H B l Q (n*(500*l))=affineHilbertFunction ((B.chart E).pull (base Q)) n:=by
 rw[H_eq,←mul_assoc B.a n,←mul_assoc B.b n,Nat.mul_div_cancel _ (by omega:0<500*l),
  Nat.mul_div_cancel _ (by omega:0<500*l),B.size_chart]
theorem level_mono(hm:n≤ m):level B l Q n≤level B l Q m:=
 Submodule.map_mono (B.view_mono
  (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm))
  (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)))
theorem H_mono(B:Box J)(l:ℕ)(Q:Ideal (Ext E)):Monotone (H B l Q):=
 fun _ _ h=>Submodule.finrank_mono (level_mono h)
theorem level_mul(hl:0<l)(hx:x∈level B l Q i)(hy:y∈level B l Q j):
  x*y∈level B l Q (i+j):=by
 obtain⟨p,hp,rfl⟩:=level_iff.mp hx
 obtain⟨q,hq,rfl⟩:=level_iff.mp hy
 have hb (b:ℕ):b*i/(500*l)+b*j/(500*l)≤b*(i+j)/(500*l):=by
  rw[Nat.le_div_iff_mul_le (by omega:0<500*l),add_mul,mul_add]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
 exact level_iff.mpr ⟨_,B.frame_mono (hb _) (hb _) (B.frame_mul hp hq),
  by simp only[up,map_mul]⟩
theorem level_one(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(n:ℕ):
  (1:Ext E ⧸ Q)∈level B l Q n:=
 level_iff.mpr ⟨_,B.one_frame E _ _,by simp[up]⟩
theorem level_pow(hl:0<l)(hx:x∈level B l Q i)(n:ℕ):
  x^n∈level B l Q (n*i):=by
 induction n with
 | zero=>rw[pow_zero];exact level_one ..
 | succ n ih=>rw[pow_succ,Nat.succ_mul];exact level_mul hl ih hx
theorem level_of_cap(hs:Speeds B l s v)(ho:WeightCap (fun _=>1) a F)
  (ht:WeightCap Fin.val w F)(ha:500*a≤n*s)(hw:500*w≤n*v):
  up Q F∈level B l Q n:=by
 have hl:0<500*l:=by have:=hs.pos;omega
 refine level_iff.mpr ⟨F,B.mem_frame.mpr ⟨?_,?_⟩,rfl⟩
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
 lastSlot:up Q S∈level B l Q 253
theorem room(hs:Speeds B l s v)(hs':109≤ s)(hv:109≤v)
  (hz:Data R (s/2) ((v+1)/2))(hd:sep R∉base Q)(he:eqn (sep R) (num d R)∈Q):
  Room B l Q (sep R) (num d R) (last R):=by
 refine⟨hs.pos,fun h=>hd (show inc E (sep R)∈Q from Ideal.Quotient.eq_zero_iff_mem.mp h),?_,?_,?_,?_⟩
 · rw[mul_comm]
   exact(show up Q (sep R)*pole Q=up Q (num d R) by
    unfold up pole
    rw[←map_mul]
    exact Ideal.Quotient.eq.mpr he)
 · exact level_of_cap hs hz.sep_bounds.1 hz.sep_bounds.2 (by omega) (by omega)
 · exact level_of_cap hs (hz.num_bounds d).1 (hz.num_bounds d).2 (by omega) (by omega)
 · exact level_of_cap hs hz.last_bounds.1 hz.last_bounds.2 (by omega) (by omega)
/-- Exponent of S that is present after combining W and V powers. -/
def need(m k:ℕ):=2*k-m
def width(m k:ℕ):=253*(m-need m k)
def factor(Q:Ideal (Ext E))(S:Poly E)(m k:ℕ):=pole Q^k*up Q S^need m k
def layer(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(m z k:ℕ):=
 times (factor Q S m k) (level B l Q (width m k+270*(z+1)))
def rows(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(m z:ℕ):
  ℕ→ Submodule E (Ext E ⧸ Q)
 | 0=>layer B l Q S m z 0
 | k+1=>rows B l Q S m z k⊔layer B l Q S m z (k+1)
instance layer_finite:FiniteDimensional E (layer B l Q S m z k):=by unfold layer;infer_instance
instance rows_finite:FiniteDimensional E (rows B l Q S m z k):=by
 induction k with
 | zero=>rw[rows];infer_instance
 | succ k ih=>rw[rows];infer_instance
theorem inside_rows(h:i≤k):layer B l Q S m z i≤rows B l Q S m z k:=by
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
 let j:=need m (k+1)-need m k
 have hsum:need m k+j=need m (k+1):=by unfold j need;omega
 have hn:253*j+(270+(width m (k+1)+270*z))≤width m k+270*(z+1):=by
  unfold width j need
  omega
 have hy:=level_mul h.pos (level_pow h.pos h.lastSlot j) (level_mul h.pos h.num hx)
 apply inside_rows (le_refl k)
 refine⟨_,level_mono (by rw[mul_comm j];exact hn) hy,?_⟩
 change factor Q S m k*_=_
 rw[factor,factor,←hsum,pow_add,pow_succ,←h.graph]
 ring
theorem Room.bound[Q.IsPrime](h:Room B l Q D A S)(hk:k≤ m)(z:ℕ):
  finrank E (rows B l Q S m z k) +
    ∑i∈range k,H B l Q (width m (i+1)+270*z) ≤
   H B l Q (253*m+270*(z+1)) + ∑i∈range k,H B l Q (width m (i+1)+270*(z+1)):=by
 induction k with
 | zero=>
  have he:factor Q S m 0=1:=by simp[factor,need]
  rw[rows,layer,he,times_rank one_ne_zero,
   show width m 0=253*m by unfold width need;omega]
  simp[H]
 | succ k ih=>
  have step:=residual_rank (M:=rows B l Q S m z k)
   (V:=level B l Q (width m (k+1)+270*(z+1)))
   (P:=level B l Q (width m (k+1)+270*z)) h.nonzero
   (fun _ hx=>level_mono (by omega) (level_mul h.pos h.den hx))
   (fun _ hx=>h.reduction hk hx)
  rw[rows,sum_range_succ,sum_range_succ]
  simp only[layer,H] at *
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
   (by omega) (level_mono (by omega) (level_mul hl hu hy))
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
  have hj:need m k≤j:=by unfold need k;omega
  let p:=j-need m k
  have hj':need m k+p=j:=by unfold p;omega
  have hv:=level_mul hl (level_pow hl (show up Q S∈level B l Q 253 from by
   exact hS) p) hu
  have hw:p*253+253*(m-j)≤width m k+270*(z+1):=by unfold width;omega
  apply inside_rows hk
  refine⟨_,level_mono hw hv,?_⟩
  change factor Q S m k*_=_
  rw[factor,show k=r+j from rfl,pow_add,mul_pow]
  have he:up Q S^need m k*up Q S^p=up Q S^j:=by rw[←pow_add,hj']
  rw[←he]
  ring
 | add _ _ ih iq=>exact Submodule.add_mem _ ih iq
theorem slot(hl:0<l)(i:Slots B l):
  Cover B l Q (last R) (500*l) (Ideal.Quotient.mk Q ((chart B hl R).tile (MvPolynomial.X i))):=by
 have he:(chart B hl R).tile (MvPolynomial.X i)=tile B l R i:=aeval_X ..
 rw[he]
 cases i with
 | inr j=>
  have h:=single (S:=last R) (m:=500*l) 0 j.val 1 (by omega)
   (level_one B l Q (253*(500*l-j.val)))
  simpa[tile,V,up,pole] using h
 | inl z=>
  obtain⟨p,i⟩:=z
  have hm:monomial p.val 1∈B.frame E (B.a*253) (B.b*253):=by
   rw[Box.frame,mem_restrictSupport_iff]
   rw[support_monomial,ite_eq_right one_ne_zero,Finset.coe_singleton,Set.singleton_subset_iff]
   exact p.property
  have hz:up Q (monomial p.val 1)∈level B l Q (253*(500*l-0)):=by
   apply level_iff.mpr
   rw[Nat.sub_zero,←mul_assoc B.a 253,←mul_assoc B.b 253,Nat.mul_div_cancel _ (by omega:0<500*l),
    Nat.mul_div_cancel _ (by omega:0<500*l)]
   exact⟨_,hm,rfl⟩
  have h:=single (S:=last R) (m:=500*l) i.val 0 _ (by omega) hz
  simpa[tile,up,pole,mul_comm] using h
theorem polynomial(hl:0<l){p:MvPolynomial (Slots B l) E}(hp:p.totalDegree≤n):
  Cover B l Q (last R) (n*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile p)):=by
 refine degree_induct (fun k f=>
  Cover B l Q (last R) (k*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile f))) ?_ ?_ ?_ hp
 · intro k c
   have hh:up Q (C c)∈level B l Q (253*(k*(500*l)-0)):=by
    exact level_iff.mpr ⟨_,B.mem_frame.mpr ⟨(WeightCap.const c).mono (Nat.zero_le _),
     (WeightCap.const c).mono (Nat.zero_le _)⟩,rfl⟩
   have h:=single (S:=last R) (m:=k*(500*l)) 0 0 _ (by omega) hh
   rw[show(chart B hl R).tile (C c)=C c from (chart B hl R).tile.commutes c]
   simpa[up,inc] using h
 · intro k p q hp hq
   rw[map_add,map_add]
   exact hp.add hq
 · intro k p i hp
   rw[map_mul,map_mul,Nat.succ_mul]
   exact mul hl hp (slot hl i)
end Cover
def midgraph_view(hl:0<l)(R:Poly E)(Q:Ideal (Ext E))(n:ℕ):=
 (quotientDegreeLE ((chart B hl R).pull Q) n).map ((chart B hl R).factor Q).toLinearMap
instance midgraph_finite {hl:0<l}:
  FiniteDimensional E (midgraph_view (B:=B) hl R Q n):=by unfold midgraph_view;infer_instance
def graphH(B:Box J)(hl:0<l)(R:Poly E)(Q:Ideal (Ext E))(n:ℕ):=
 affineHilbertFunction ((chart B hl R).pull Q) n
theorem graphH_rank(hl:0<l)(R:Poly E)(Q:Ideal (Ext E))(n:ℕ):
  graphH B hl R Q n=finrank E (midgraph_view (B:=B) hl R Q n):=
 (Submodule.equivMapOfInjective ((chart B hl R).factor Q).toLinearMap
  ((chart B hl R).factor_bij Q).1 _).finrank_eq
theorem graphH_lower(hl:0<l)(B:Box J)(R:Poly E)(Q:Ideal (Ext E))(n:ℕ):
  affineHilbertFunction ((B.chart E).pull (base Q)) (253*n)≤graphH B hl R Q n:=by
 rw[←B.size_chart,graphH_rank]
 have hle:(B.view (base Q) (B.a*(253*n)) (B.b*(253*n))).map
   (inclusion Q).toLinearMap≤ midgraph_view (B:=B) hl R Q n:=by
  rintro _ ⟨x,hx,rfl⟩
  obtain⟨p,hp,rfl⟩:=B.mem_view.mp hx
  obtain⟨hp₁,hp₂⟩:=B.mem_frame.mp hp
  obtain⟨g,hg,he⟩:=chart_base B (R:=R) hl hp₁ hp₂ (r:=0) (by omega)
  rw[pow_zero,mul_one] at he
  refine⟨_,mk_mem_quotientDegreeLE hg,?_⟩
  change Ideal.Quotient.mk Q ((chart B hl R).tile g)=Ideal.Quotient.mk Q (inc E p)
  rw[he]
 exact(Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.trans_le
  (Submodule.finrank_mono hle)
theorem Room.raw[Q.IsPrime](h:Room B l Q D A (last R))(n z:ℕ):
  graphH B h.pos R Q n + ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+270*z) ≤
   H B l Q (253*(n*(500*l))+270*(z+1)) +
   ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+270*(z+1)):=by
 have hle:midgraph_view (B:=B) h.pos R Q n≤rows B l Q (last R) (n*(500*l)) z (n*(500*l)):=by
  rintro _ ⟨u,hu,rfl⟩
  obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hu
  exact Cover.collect h.pos h.lastSlot (Cover.polynomial h.pos hp) z
 rw[graphH_rank]
 exact(Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans (h.bound le_rfl z)
theorem Room.telescope[Q.IsPrime](h:Room B l Q D A (last R))(n z:ℕ):
  z*graphH B h.pos R Q n + ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)) ≤
   z*H B l Q (253*(n*(500*l))+270*z) +
   ∑i∈range (n*(500*l)),H B l Q (width (n*(500*l)) (i+1)+270*z):=by
 induction z with
 | zero=>simp
 | succ z ih=>
  have hm:=Nat.mul_le_mul_left z (H_mono B l Q
   (show 253*(n*(500*l))+270*z≤253*(n*(500*l))+270*(z+1) by omega))
  have hs:=h.raw n z
  rw[Nat.succ_mul z,Nat.succ_mul z]
  omega
end Aster71.MidPole
end
/-! A common shift of all layers makes the lost ranks telescope before
we round to the original chart. This removes the need to control any
quasipolynomial of the fractional degree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
section Estimates
open Polynomial
variable{P:Polynomial ℚ}
theorem eval_quad(h:P.natDegree≤2)(x:ℚ):
  P.eval x=P.coeff 2*x^2+P.coeff 1*x+P.coeff 0:=by
 rw[Polynomial.eval_eq_sum_range' (show P.natDegree<3 by omega)]
 simp[sum_range_succ]
 ring
theorem eval_line(h:P.natDegree≤1)(x:ℚ):
  P.eval x=P.coeff 1*x+P.coeff 0:=by
 rw[Polynomial.eval_eq_sum_range' (show P.natDegree<2 by omega)]
 simp[sum_range_succ]
 ring
theorem coeff_quad_le(h:P.natDegree≤2){a b c:ℚ}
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
theorem coeff_line_ge(h:P.natDegree≤1){a b:ℚ}
  (he:∀ᶠ n:ℕ in atTop,a*(n:ℚ)+b≤P.eval (n:ℚ)):
  a≤P.coeff 1:=by
 let M:=Polynomial.monomial 1 a+Polynomial.C b
 have hm:M.natDegree≤1:=
  (Polynomial.natDegree_add_le ..).trans (max_le (Polynomial.natDegree_monomial_le _) (by simp))
 have hh:∀ᶠ n:ℕ in atTop,M.eval (n:ℚ)≤P.eval (n:ℚ):=by
  simpa only[M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
 have ht:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm h hh
 simpa[M,Polynomial.coeff_monomial] using ht
theorem ramp_sum(n:ℕ):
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
   unfold width need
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
  have hh:width (n+n) (n+i+1)=506*(n-(i+1)):=by unfold width need;omega
  rw[hh,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  ring
 rw[hf,ht,ramp_sum]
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
 rw[←h₁,←h₂,eval_quad hp,eval_quad hp]
 push_cast
 have hh:=le_max_left u (∑i∈range k, |D i|)
 unfold u at hh ⊢
 linarith only[hh]
end Estimates
local notation "J" => Fin 4
local notation "Y" => Option J
variable{E:Type} [Field E]{Q:Ideal (MvPolynomial Y E)}
 {D A R:MvPolynomial J E}{B:Box J}{l:ℕ}
theorem H_diff(hl:0<l)(hd:dim (base Q)=2)(B:Box J):
  ∃d:ℚ, ∀t:ℕ,(H B l Q (t+270*(100*(500*l))):ℚ) ≤
   H B l Q t+(2*coeff (B.chart E) (base Q) 2*27001/(500*l:ℚ))*t+d:=by
 let P:=(B.chart E).pull (base Q)
 have hm:Monotone (affineHilbertFunction P):=by
  intro i j h
  unfold P
  rw[←H_chart hl,←H_chart hl]
  exact H_mono B l Q (Nat.mul_le_mul_right _ h)
 have hp:dim P=2:=((B.chart E).dimension (base Q)).trans hd
 obtain⟨d,h⟩:=difference hm hp.le (eventually_eval_affineHilbertPolynomial P)
 refine⟨d,fun t=> ?_⟩
 let n:=t/(500*l)
 have h₁:n*(500*l)≤t:=Nat.div_mul_le_self ..
 have h₂:t<(n+1)*(500*l):=by
  rw[mul_comm]
  exact Nat.lt_mul_div_succ _ (by omega)
 have hu:=H_mono B l Q
  (show t+270*(100*(500*l))≤(n+27001)*(500*l) by
   rw[add_mul] at h₂ ⊢
   omega)
 have hv:=H_mono B l Q h₁
 rw[H_chart hl] at hu hv
 let c:=coeff (B.chart E) (base Q) 2
 have hc:0≤c:=coeff_nonneg hd.le
 have ht:(n:ℚ)≤t/(500*l:ℚ):=by
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast h₁
 have hz:=mul_le_mul_of_nonneg_left ht (show 0≤2*c*27001 by positivity)
 rw[←mul_div_assoc,mul_comm (2*c*27001) (t:ℚ),mul_div_assoc,mul_comm (t:ℚ)] at hz
 exact(Nat.cast_le.mpr hu).trans ((h n).trans
  (add_le_add (add_le_add (Nat.cast_le.mpr hv) hz) le_rfl))
theorem fraction_bound{N m n:ℕ}(hN:0<N)(hm:m=n*N)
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
theorem Room.estimate[Q.IsPrime](h:Room B l Q D A (last R))
  (hd:dim (base Q)=2):
  ∃a b:ℚ, ∀ᶠ n:ℕ in atTop,(graphH B h.pos R Q n:ℚ) ≤
   (166500*coeff (B.chart E) (base Q) 2)*(n:ℚ)^2+a*n+b:=by
 let N:=500*l
 let T:=100*N
 let p:=affineHilbertPolynomial ((B.chart E).pull (base Q))
 let c:=coeff (B.chart E) (base Q) 2
 have hc:0≤c:=coeff_nonneg hd.le
 have hp:p.natDegree≤2:=((B.chart E).dimension _).trans_le hd.le
 have hl:=h.pos
 have hN:0<N:=by unfold N;omega
 obtain⟨d,hf⟩:=H_diff h.pos hd B
 refine⟨2*c*253*27000+p.coeff 1*253+d/100,
  c*27000^2+p.coeff 1*27000+p.coeff 0,?_⟩
 obtain⟨r,hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial
  ((B.chart E).pull (base Q)))
 filter_upwards [eventually_ge_atTop r] with n hn
 let m:=n*N
 have hm:∃z,m=z+z:=⟨n*(250*l),by unfold m N;ring⟩
 refine fraction_bound (N:=N) (m:=m) hN rfl hm hc ?_
 have ht:=h.telescope n T
 have hv:(H B l Q (253*m+270*T):ℚ) =
   c*(253*n+27000:ℚ)^2+p.coeff 1*(253*n+27000:ℚ)+p.coeff 0:=by
  rw[show 253*m+270*T=(253*n+27000)*(500*l) by unfold m T N;ring,H_chart h.pos,
    ←hr _ (show r≤253*n+27000 by omega)]
  rw[eval_quad hp]
  push_cast
  rfl
 have hsum:(∑i∈range m,(H B l Q (width m (i+1)+270*T):ℚ)) ≤
   ∑i∈range m,((H B l Q (width m (i+1)):ℚ) +
    (2*c*27001/(N:ℚ))*(width m (i+1):ℚ)+d):=by
  refine sum_le_sum fun i hi=> ?_
  have h':=hf (width m (i+1))
  simpa only[T,N,Nat.cast_mul,Nat.cast_ofNat] using h'
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
 have ht':(T:ℚ)*graphH B h.pos R Q n+(∑i∈range m,(H B l Q (width m (i+1)):ℚ)) ≤
   T*(H B l Q (253*m+270*T):ℚ) +
   ∑i∈range m,(H B l Q (width m (i+1)+270*T):ℚ):=by
  exact_mod_cast ht
 rw[hv] at ht'
 rw[show(100:ℚ)*N=T by unfold T;push_cast;rfl]
 linarith only[ht',hsum]
theorem Room.upper[Q.IsPrime](h:Room B l Q D A (last R))
  (hd:dim (base Q)=2)(hq:dim Q=2):
  coeff (chart B h.pos R) Q 2≤166500*coeff (B.chart E) (base Q) 2:=by
 obtain⟨a,b,he⟩:=h.estimate hd
 let I:=(chart B h.pos R).pull Q
 have hi:(affineHilbertPolynomial I).natDegree≤2:=
  ((chart B h.pos R).dimension Q).trans_le hq.le
 apply coeff_quad_le hi (b:=a) (c:=b)
 filter_upwards [he,eventually_eval_affineHilbertPolynomial I] with n hn hl
 rw[hl]
 exact hn
theorem lower(hl:0<l)(B:Box J)(R:MvPolynomial J E)
  (hd:dim (base Q)=1)(hq:dim Q=1):
  251*coeff (B.chart E) (base Q) 1≤coeff (chart B hl R) Q 1:=by
 let I:=(chart B hl R).pull Q
 let P:=(B.chart E).pull (base Q)
 have hi:(affineHilbertPolynomial I).natDegree≤1:=
  ((chart B hl R).dimension Q).trans_le hq.le
 have hp:(affineHilbertPolynomial P).natDegree≤1:=
  ((B.chart E).dimension _).trans_le hd.le
 refine le_trans (mul_le_mul_of_nonneg_right (by norm_num:(251:ℚ)≤253)
  (coeff_nonneg (B:=B.chart E) hd.le)) ?_
 apply coeff_line_ge hi (b:=(affineHilbertPolynomial P).coeff 0)
 obtain⟨r,hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial P)
 filter_upwards [eventually_ge_atTop r,eventually_eval_affineHilbertPolynomial I] with n hn he
 have ht:=hr (253*n) (by omega)
 rw[eval_line hp] at ht
 push_cast at ht
 rw[he]
 have hu:(affineHilbertFunction P (253*n):ℚ)≤affineHilbertFunction I n:=
  Nat.cast_le.mpr (graphH_lower hl B R Q n)
 change 253*(affineHilbertPolynomial P).coeff 1*n+(affineHilbertPolynomial P).coeff 0≤_
 linarith only[ht,hu]
end Aster71.MidPole
end
end
section
set_option linter.all false
set_option Elab.async false
/-! Transfer the determinant cuts through the regular graph and discharge
the hypothesis of JetData.midgraph_reduced. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.MidPole
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {D A F R:Poly E}{P Q:Ideal (Ext E)}{g:Ext E}
 {x:J→E}{s v e l i t n N:ℕ}{B:Box J}
 {T:Finset K}{j:K→J→E}{r:Rate}
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}
theorem midgraph_load(he:eqn D A∈Q)(hd:∀z∈T,eval (j z) D≠0):
  load Q T (liftPoint D A ∘ j) (fun _=>1)=load (base Q) T j (fun _=>1):=by
 funext n
 unfold load
 refine sum_congr rfl fun z hz=> ?_
 rw[Function.comp_apply,local_size he (hd z hz)]
theorem midgraph_inj(D A:Poly E)(hj:Set.InjOn j (T:Set K)):
  Set.InjOn (liftPoint D A ∘ j) (T:Set K):=by
 intro z hz y hy h
 exact hj hz hy (funext fun i=>congrFun h (some i))
theorem lift_order
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g)
  (hv:eval x D≠0)(ht:0<t)(hn:0<N)
  (hf:F∈thick x t)(A:Poly E):
  g∈Q⊔thick (liftPoint D A x) (t*N):=by
 let y:=liftPoint D A x
 let I:=Q⊔thick y (t*N)
 have h₁:inc E (F^N)∈I:=by
  apply Ideal.mem_sup_right
  apply inc_thick
  change F^N∈thick x (t*N)
  rw[thick_eq_pow,pow_mul]
  rw[thick_eq_pow] at hf
  exact Ideal.pow_mem_pow hf _
 have h₂:inc E D^e*g-inc E (F^N)∈Q:=by
  apply Ideal.Quotient.eq.mp
  rw[map_mul,map_pow]
  exact he.symm
 have h₃:inc E D^e*g∈I:=by
  have hh:=I.add_mem (show inc E D^e*g-inc E (F^N)∈I from Ideal.mem_sup_left h₂) h₁
  rwa[sub_add_cancel] at hh
 have hv':eval y (inc E D^e)≠0:=by
  rw[map_pow,inc_eval]
  exact pow_ne_zero _ hv
 refine cancel_jet (n:=t*N-1) hv' ?_ h₃
 rw[Nat.sub_add_cancel (by exact Nat.mul_pos ht hn:1≤t*N)]
 exact le_sup_right
theorem lift_proper(hp:Q.IsPrime)(hf:F∉base Q)
  (he:up Q (F^N)=up Q D^e*Ideal.Quotient.mk Q g):g∉Q:=by
 intro hg
 rw[Ideal.Quotient.eq_zero_iff_mem.mpr hg,mul_zero] at he
 have hz:inc E F^N∈Q:=by
  rw[←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mp he
 exact hf (hp.mem_of_pow_mem _ hz)
theorem lift_section(he:eqn (sep R) (num d R)∈Q)
  (hs:Speeds B l s v)(hs':109≤ s)(hv:109≤v)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F)
  (ht:0<t)(hf:∀z∈T,F∈thick (j z) t):
  ∃g,(chart B hs.pos R).lifts g (n+1) ∧
   (∀z∈T,g∈Q⊔thick (liftPoint (sep R) (num d R) (j z)) (t*(500*l))) ∧
   ∀P:Ideal (Ext E),Q≤P→ P.IsPrime→F∉base P→ g∉P:=by
 have he':up Q (sep R)*pole Q=up Q (num d R):=by
  unfold up pole
  rw[←map_mul]
  exact Ideal.Quotient.eq.mpr he
 obtain⟨g,hg,hu⟩:=scaled_lift B hs hs' hv (Ideal.Quotient.mk Q) he' hh
 refine⟨g,hg,fun z hz=>lift_order hu (hD z hz) ht (by have:=hs.pos;omega)
  (hf z hz) _,?_⟩
 intro P hP hp hF
 apply lift_proper (N:=500*l) (D:=sep R) (e:=500*l*e) hp hF
 have h:=congrArg (Ideal.Quotient.factor hP) hu
 rw[map_mul,map_pow (Ideal.Quotient.factor hP)] at h
 exact h
theorem cost_surface(hl:0<l){x y:ℚ}(hx:0≤x)(hy:y≤166500*x):
  (84328/(500*l:ℚ))*(75318/(500*l:ℚ))*y≤4230043259/(l:ℚ)^2*x:=by
 field_simp
 linarith only[hx,hy]
theorem cost_curve(hl:0<l){x y:ℚ}(hx:0≤x)(hy:251*x≤y):
  42000/(l:ℚ)*x≤84328/(500*l:ℚ)*y:=by
 field_simp
 linarith only[hx,hy]
theorem pay_surface(hl:0<l)(ht:n+1≤75318*t):
  (84328/(500*l:ℚ))*(↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*
   ((84328/(500*l:ℚ))*(75318/(500*l:ℚ))):=by
 have hh:(↑(n+1):ℚ)≤75318*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
theorem pay_curve(hl:0<l)(ht:n+1≤84328*t):
  (↑(n+1):ℚ)≤(↑(t*(500*l)):ℚ)*(84328/(500*l:ℚ)):=by
 have hh:(↑(n+1):ℚ)≤84328*(t:ℚ):=by exact_mod_cast ht
 push_cast
 push_cast at hh
 field_simp
 linarith only[hh]
/-- A failed surface cut gives one expensive graph curve. -/
theorem expensive(hs:Speeds B l s v)(hs':109≤ s)(hv:109≤v)
  (h:Room B l Q (sep R) (num d R) (last R))(hq:Q.IsPrime)
  (he:eqn (sep R) (num d R)∈Q)
  (hd:dim (base Q)=2)(hq':dim Q=2)
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hh:Section d R (s/2) ((v+1)/2) e n F)(hne:F∉base Q)
  (ht:0<t)(ht':n+1≤75318*t)(hf:∀z∈T,F∈thick (j z) t)
  (hex:¬ Cap (load (base Q) T j (fun _=>1)) 2
   ((4230043259/(l:ℚ)^2)*coeff (B.chart E) (base Q) 2)):
  ∃P:Ideal (Ext E),Q≤P∧P.IsPrime∧dim P=1 ∧
   ¬ Cap (load P T (liftPoint (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((84328/(500*l:ℚ))*coeff (chart B hs.pos R) P 1):=by
 have hl:=hs.pos
 by_contra! H
 have hu:RateCap (chart B hl R) Q T (liftPoint (sep R) (num d R) ∘ j)
   (fun _=>1) 1 (84328/(500*l:ℚ)):=H
 obtain⟨g,hg,hg',hg₀⟩:=lift_section he hs hs' hv hD hh ht hf
 have hc:=hu.uniform (P:=Q) (d:=2) (by positivity) (by decide) le_rfl hq hq'
  (hg₀ Q le_rfl hq hne) (lift_allowed hg) hg' (by positivity) (pay_surface hl ht')
 rw[midgraph_load he hD] at hc
 exact hex (cap_mono hc (fun _=>le_rfl) (cost_surface hl (coeff_nonneg hd.le) (h.upper hd hq')))
/-- Every affordable graph section specializing to a shifted determinant
vanishes on an expensive curve. The curve need not yet be tangent. -/
theorem force(hs:Speeds B l s v)(hs':109≤ s)(hv:109≤v)
  (he:eqn (sep R) (num d R)∈Q)(hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime)(hd:dim Q=1)
  (hex:¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((84328/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1))
  (hh:Section d R (s/2) ((v+1)/2) e n F)(ht:0<t)
  (ht':n+1≤84328*t)(hf:∀z∈T,F∈thick (j z) t):
  F∈base Q:=by
 by_contra hne
 have hl:=hs.pos
 obtain⟨g,hg,hg',hg₀⟩:=lift_section he hs hs' hv hD hh ht hf
 have hc:=curve_cut (v:=fun _=>t*(500*l)*1) (midgraph_inj _ _ hj) hp hd
  (hg₀ Q le_rfl hp hne) (lift_allowed hg) (fun z hz=>by simpa using hg' z hz)
 rw[load_scale (w:=fun _=>1)] at hc
 apply hex
 refine cap_cancel hc (by positivity) ?_
 rw[←mul_assoc]
 exact mul_le_mul_of_nonneg_right (pay_curve hl ht') (coeff_nonneg hd.le)
theorem project_trace(hs:Speeds B l s v)
  (he:eqn (sep R) (num d R)∈Q)(hj:Set.InjOn j (T:Set K))
  (hD:∀z∈T,eval (j z) (sep R)≠0)
  (hp:Q.IsPrime)(hd:dim Q=1)
  (hex:¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _=>1)) 1
    ((84328/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1)):
  Trace B (base Q) (incident (base Q) T j) j l s v 42000:=by
 have hl:=hs.pos
 have hsep:sep R∉base Q:=by
  intro hz
  have hm:incident Q T (liftPoint (sep R) (num d R) ∘ j)= ∅ := by
   apply eq_empty_iff_forall_notMem.mpr
   intro z h
   obtain⟨hT,hj'⟩:=mem_incident.mp h
   apply hD z hT
   have hv:=hj' (inc E (sep R)) hz
   rw[aeval_eq_eval,inc_eval] at hv
   exact hv
  apply hex
  rw[←load_incident Q,hm]
  exact load_unit hd (by rw[card_empty,Nat.cast_zero];positivity)
 have hh:=(midgraph_dimension hp he hsep).trans hd
 have hb:(base Q).IsPrime:=Ideal.comap_isPrime _ _
 refine⟨hb,hh,hs,hj.mono incident_sub,fun z hz=>(mem_incident.mp hz).2,?_⟩
 rw[load_incident]
 intro hx
 apply hex
 rw[midgraph_load he hD]
 exact cap_mono hx (fun _=>le_rfl)
  (cost_curve hl (coeff_nonneg hh.le) (lower hl B R hh hd))
/-- Both chart comparisons and the derivative filtration are now
instantiated on the law supplied by the preliminary surface test. -/
theorem midgraph_cut(hs:Speeds B l s v)(hs':109≤ s)(hv:109≤v)
  (hr:r.Valid b.d)(hmax:r.surface≤75318)(hn:2*r.x≤n):
  MidCut B j l s v d b ι u n r:=by
 intro R a w G T hR ha hw hp hd hsep _hsite hD hreg hj hcheck hex
 have hdata:=from_law hR ha hw hs' hv
 obtain⟨Q,hq,hbase,he⟩:=midgraph_exists hp hsep (num d R)
 rw[←hbase] at hsep hd hcheck hex
 have hd':=(midgraph_dimension hq he hsep).symm.trans hd
 have hh:=room hs hs' hv hdata hsep he
 have ht:0<r.x-18826:=by
  obtain⟨_,hx,_⟩:=hr.bounds
  omega
 have hcost:r.wt b.d+1≤75318*(r.x-18826):=
  ((show r.wt b.d<r.surface*(r.x-18826) from hr.charges.1)).trans_le (Nat.mul_le_mul_right _ hmax)
 generalize hδ:(18826:ℕ)=δ at ht hcost ⊢
 have hvan:=hj.check hreg rfl b (y:=r.x) hδ (by omega) hn
 obtain⟨P,hle,hprime,h₁,hheavy⟩:=
  expensive hs hs' hv hh hq he hd hd' hD (hdata.check d b ι u hr hn)
   hcheck ht hcost hvan hex
 have h₀:eqn (sep R) (num d R)∈P:=hle he
 refine⟨base P,?_,project_trace hs h₀ hj.inj hD hprime h₁ hheavy,?_⟩
 · rw[←hbase]
   exact Ideal.comap_mono hle
 intro i hi
 apply force hs hs' hv h₀ hj.inj hD hprime h₁ hheavy (hdata.persist d b ι u hr hn i) ht (by omega)
 intro z hz
 exact(Tangent.thickened (hreg z hz).velocity _).still (hvan z hz) _ i hi
end Aster71.MidPole
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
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
def MidvRate(u:ℕ):=max 109 (2*u-5)
def MidsRate(b u:ℕ):=max (33*MidvRate u/20) (2*(b-1))
def MidcostH(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=MidvRate u
 ((6*b-11*u)*20*v+18*u*s)*v^2
def MidcostM(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=MidvRate u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)
structure MidGauge(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:Speeds B l (MidsRate b u) (MidvRate u)
 scale:l≤35000
 multiple:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*MidvRate u
 low:3≤u
 high:b≤251
namespace MidGauge
variable(h:MidGauge B b u l s)
include h
theorem volume_eq:strength B l b u=MidcostH b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold strength Census.volume MidcostH
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
theorem mixed_eq(a w:ℕ):charge B l b u a w=MidcostM b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed MidcostM
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
end MidGauge
theorem Midgauge{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hv:33*(MidvRate u:ℚ)≤ s)(hs:40*((b-1:ℕ):ℚ)≤ s)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,MidGauge B b u l s:=by
 have h₁:33*(l*MidvRate u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*MidvRate u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:40*(l*(b-1))≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 40*((l:ℚ)*((b-1:ℕ):ℚ))≤(j:ℚ) by linarith only[hh,he])
 have hv':0<MidvRate u:=by unfold MidvRate;omega
 have hp:0<l*MidvRate u:=by positivity
 have hm:120*l*MidvRate u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*MidvRate u)=120*l*MidvRate u:=by ring
 have hd:6*(20*l*MidvRate u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*MidsRate b u≤6*j:=by
  unfold MidsRate
  rw[mul_max_of_nonneg _ _ (show 0≤120*l by omega)]
  refine max_le ?_ ?_
  · have h₃:20*(33*MidvRate u/20)≤33*MidvRate u:=by omega
    have h₄:=Nat.mul_le_mul_left l h₃
    rw[show 120*l*(33*MidvRate u/20)=6*(l*(20*(33*MidvRate u/20))) by ring]
    rw[show l*(33*MidvRate u)=33*(l*MidvRate u) by ring] at h₄
    omega
  rw[show 120*l*(2*(b-1))=240*(l*(b-1)) by ring]
  omega
 have h₀:=standard (show 0<20*l*MidvRate u by positivity) hd
 refine⟨scalarBox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold MidsRate;omega,hv',hq,hn.ge⟩,
  by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]
variable{v:ℕ}{p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)
include hs hb he
theorem MidcostH_blend(u:ℕ):
  MidcostH b u s=p₀*MidcostH l u s₁+q₀*MidcostH v u s₂:=by
 unfold MidcostH
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(MidvRate u:ℚ)^3*hs.symm
theorem MidcostM_blend(u a w:ℕ):
  MidcostM b u s a w=p₀*MidcostM l u s₁ a w+q₀*MidcostM v u s₂ a w:=by
 unfold MidcostM
 rw[hb,he]
 linear_combination 20*(MidvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm
theorem Midself_blend(u:ℕ):
  MidcostM b u s b u=p₀*MidcostM l u s₁ l u+q₀*MidcostM v u s₂ v u:=by
 unfold MidcostM
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(MidvRate u:ℚ)^2*hs.symm
theorem Midcenter_blend(u a w r t z:ℕ)(ε:ℚ):
  MidcostM b u s (a+3) (w+3)+ε+z*MidcostM b u s r t =
   p₀*(MidcostM l u s₁ (a+3) (w+3)+ε+z*MidcostM l u s₁ r t)+
   q₀*(MidcostM v u s₂ (a+3) (w+3)+ε+z*MidcostM v u s₂ r t):=by
 rw[MidcostM_blend hs hb he,MidcostM_blend hs hb he]
 linear_combination ε*hs.symm
end
section
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
structure MidGate(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(MidvRate u:ℚ)≤ s
 second:40*(b:ℚ)≤ s+40
 pos:0<MidcostH b u s
 cap:MidcostM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*MidvRate u
 margin:117717*MidcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (MidcostH b u s) (MidcostM b u s b u) (MidcostM b u s r t)
  (MidcostM b u s (a+3) (w+3)+ε+z*MidcostM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500
namespace MidGate
theorem blend(h₁:MidGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:MidGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  MidGate a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=MidcostH_blend hs hb he u
 have hk:=Midself_blend hs hb he u
 have hm:=MidcostM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq ?_ ?_,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (MidcostM_blend hs hb he ..) (Midcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
 · rw[hb];ring
 · rw[he];linarith only[hs]
 · rw[he];ring
 rw[hm];ring
variable(h:MidGate a w b u r t z n m L₀ s f κ ε τ σ)
include h
theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,MidGauge B b u l s:=by
 apply Midgauge hu hb h.first _ hl hl' he
 rcases b with _|b
 · simp only[Nat.zero_sub,Nat.cast_zero,mul_zero]
   exact le_trans (by positivity) h.first
 have hh:=h.second
 rw[Nat.add_sub_cancel]
 push_cast at hh
 linarith only[hh]
theorem fit(hg:MidGauge B b u l s)(ht:0≤τ)(hε:0<ε):
  Margin B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.mixed_eq]
 exact h.margin
end MidGate
end
section
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
def MidLicensed(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧MidGauge B b u l s∧MidGate a w b u r t z n m L₀ s f κ ε τ σ
theorem MidLicensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:MidGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:MidGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤251)(hl:l≤b)(hv:b≤v):
  MidLicensed a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=MidGate.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.gauge_for hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩
end
section
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
theorem MidGate.deny{L₀:ℕ}(h:MidGate a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:MidGauge B b u l s)
  (ht:Tested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact h₂.not_ge h₁
theorem MidLicensed.deny(h:MidLicensed a w b u r t z n f σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},MidGauge B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117717/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:Tested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD
end
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
local notation "Coord" => Fin 4
/-- The graph estimate needed only in the range of indices 52 through 64. -/
structure MidBound:Prop where
 reduced {E k:Type} [Field E] [Field k] [Infinite E] [CharP E 2130706433]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {d:Derivation ℤ E E}{n l s v₀ b₀ w₀ w₁:ℕ}
  {f:Family}{b:f.Basis}{ι:K →+* E}{κ₀:K →+* k}
  {r:Rate}{U:MvPolynomial Coord E}{T:Finset K}
  {j₀:K→ Coord→E}{B₀:Box Coord}
  (hjet:JetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75318)(hl:l≤35000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:109≤ s)(hv:109≤v₀)(hs':s≤500)
  (hu:Law U 3 b₀ w₀)(hb:2*(b₀-1)≤ s)(hw:2*(w₀-3)+1≤v₀)(hws:33*v₀≤20*s+19)
  (hi:3∈U.vars)(hb':b₀≤251)(hw':w₀≤64)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7619∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (4453823276/(l:ℚ)^2)
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71
open Koala73.Geometry
theorem MidBound.proved:MidBound:=by
 constructor
 intro E k _ _ _ _ _ _ d n l s v₀ b₀ w₀ w₁ f b ι κ₀ r U T j₀ B₀
  hj he hι hd hc hr hn hn' hmax hl h3 ha hs hv hs' hu hb hw hws hi hb' hw' hq hU hu' haux
 have hG:=hj.midgraph_reduced he hι hd hc hr hn hn' hmax hl h3 ha hs hv hs'
  hu hb hw hws hi hb' hw' hq (MidPole.midgraph_cut he hs hv hr hmax (by omega)) hU hu' haux
 intro P hP hp hdim
 exact cap_mono (hG P hP hp hdim) (fun _=>le_rfl) (mul_le_mul_of_nonneg_right
  (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (coeff_nonneg hdim.le))
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
def Midhv(b u s:ℕ):=
 let v:=MidvRate u
 (120*b*v+18*u*s-220*u*v)*v^2
def Midmv(b u s a w:ℕ):=
 let v:=MidvRate u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)
theorem Midhv_eq(hs:33*MidvRate u≤ s)(b:ℕ):(Midhv b u s:ℚ)=MidcostH b u s:=by
 have he:220*u*MidvRate u≤120*b*MidvRate u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*MidvRate u),Nat.zero_le (b*MidvRate u)]
 unfold Midhv MidcostH
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
theorem Midmv_eq(hs:33*MidvRate u≤ s)(b a w:ℕ):
  (Midmv b u s a w:ℚ)=MidcostM b u s a w:=by
 have he:220*u*w*MidvRate u≤20*MidvRate u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*MidvRate u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*MidvRate u)]
 unfold Midmv MidcostM
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def midGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=Midmv b u s b u
 let c:=Midmv b u s r t
 let y:=Midmv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*MidvRate u≤ s∧40*b≤ s+40∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*MidvRate u ∧
  117717*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  startValidI (occI 144500 63000 b u r t z) (Midhv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j
instance:Decidable (midGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold midGateI;dsimp only;infer_instance
theorem midGateI.sound(hg:midGateI b u r t z n m L₀ s f κ ε p q j):
  MidGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Midhv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Midmv_eq hs]
   exact_mod_cast hk
 · rw[←Midmv_eq hs]
   exact improvedMargin hg'.2.2.2.1 hq he
 rw[←Midhv_eq hs,←Midmv_eq hs,←Midmv_eq hs,←Midmv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (Midhv b u s) (Midmv b u s b u) (Midmv b u s r t)
   (↑(Midmv b u s 144503 63003+ε+z*Midmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum:=startValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def midWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (Midmv D.lo u D.left D.lo u) (Midmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=MidvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤251∧0<D.eps ∧
  midGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  midGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (midWindowI D u r t z n f):=by
 unfold midWindowI;dsimp only;infer_instance
theorem midWindowI.sound(h:midWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(Midhv:b≤D.hi):
  MidLicensed 144500 63000 b u r t z n f freshSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact MidLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Midhv
def midFee(b u:ℕ):=
 ∃n:ℕ,0<n∧n≤nab5 b u ∧
  (occupancy 7619 3284 b u 0 0 0 7619:ℚ)<tinySum ∧
  MidLicensed 144500 63000 b u 0 0 0 n 4453823276 freshSum
def midI(u:ℕ)(D:Window):=
 openingLight D.lo u 0 0 0∧midWindowI D u 0 0 0 (nab5 D.lo u) 4453823276
instance:Decidable (midI u D):=by unfold midI;infer_instance
theorem midI.sound(h:midI u D)(hu:3≤u)(hl:D.lo≤b)(hh:b≤D.hi):
  midFee b u:=by
 refine⟨_,?_,?_,h.1.sound hl,h.2.sound hu hl hh⟩
 · unfold nab5
   have:0< max u (3*D.lo-644):=by omega
   positivity
 unfold nab5
 apply Nat.mul_le_mul_right
 omega
def midCover(u v:ℕ):ℕ→ List Window→Bool
 | l,[]=>decide (v<l)
 | l,D::L=>decide (D.lo≤l∧midI u D) && midCover u v (D.hi+1) L
theorem midCover.sound{L:List Window}(hc:midCover u v l L=true)
  (hu:3≤u)(hl:l≤b)(hb:b≤v):midFee b u:=by
 induction L generalizing l with
 | nil=>
  rw[midCover,decide_eq_true_eq] at hc
  omega
 | cons D L ih=>
  rw[midCover,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases le_or_gt b D.hi with he|he
  · exact hc.1.2.sound hu (hc.1.1.trans hl) he
  exact ih hc.2 he
def midScan:ℕ→ List (List Window)→Bool
 | i,[]=>decide (64< i)
 | i,L::M=>midCover i 251 198 L && midScan (i+1) M
theorem midScan.sound{M:List (List Window)}(hc:midScan i M=true)
  (hi:i≤u)(hu:42≤u)(hu':u≤64)(hl:198≤b)(hb:b≤251):midFee b u:=by
 induction M generalizing i with
 | nil=>
  rw[midScan,decide_eq_true_eq] at hc
  omega
 | cons L M ih=>
  rw[midScan,Bool.and_eq_true] at hc
  rcases eq_or_lt_of_le hi with rfl|he
  · exact midCover.sound hc.1 (by omega) hl hb
  exact ih hc.2 he
def midRows:List (List Window):=[
 [⟨198,251,7880,10000,194600245545,1,1⟩],
 [⟨198,251,7880,10000,198622111963,1,1⟩],
 [⟨198,251,7880,10000,202661325159,1,1⟩],
 [⟨198,251,7880,10000,206717872365,1,1⟩],
 [⟨198,251,7880,10000,210791737513,1,1⟩],
 [⟨198,251,7880,10000,214882901567,1,1⟩],
 [⟨198,251,7880,10000,218991342810,1,1⟩],
 [⟨198,251,7880,10000,223117037106,1,1⟩],
 [⟨198,251,7880,10000,226681935357,1,1⟩],
 [⟨198,251,7880,10000,230246600881,1,1⟩],
 [⟨198,251,7880,10000,233817525155,1,1⟩],
 [⟨198,251,7880,10000,237394717186,1,1⟩],
 [⟨198,251,7880,10000,240978184962,1,1⟩],
 [⟨198,251,7880,10000,244567935518,1,1⟩],
 [⟨198,251,7880,10000,248163975005,1,1⟩],
 [⟨198,251,7880,10000,251766308751,1,1⟩],
 [⟨198,251,7880,10000,256910502146,1,1⟩],
 [⟨198,251,7880,10000,262103363563,1,1⟩],
 [⟨198,251,7880,10000,267345289551,1,1⟩],
 [⟨198,251,7880,10000,272636659295,1,1⟩],
 [⟨198,251,7880,10000,277977835056,1,1⟩],
 [⟨198,251,7880,10000,283369162602,1,1⟩],
 [⟨198,251,7880,10000,288810971617,1,1⟩]
]
theorem midReady:midScan 42 midRows=true:=by decide+kernel
end Aster71.Tests
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Tests Contact
namespace Full
variable(h:Full f y H b u T)
include h
theorem price_mid(mini:Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum)(new:Supply f.labels y 144500 63000 144500 (fun _ _=>True) freshSum)(g:Concrete k f y)(hp:Prior D f.labels y 144500 63000 0 0 0)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(hu:42≤u)(hu':u≤64)(hb':198≤b)(hb'':b≤251):
  T.card≤nab5 b u:=by
 obtain⟨n,h₀,hnn,hs₀,he⟩:=midScan.sound midReady hu hu hu' hb' hb''
 refine le_trans (le_of_lt ?_) hnn
 have hx:=mini.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine MidLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l s hb e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨F,hF,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 have hm₀:Band B H b u (MidsRate b u) (MidvRate u) l:=
  ⟨h.toTypeCap.model hb.toRoom,h.active,hb'',hb.speed,hb.scale.trans (by decide),hb.multiple,
   by unfold MidsRate;omega,by unfold MidvRate;omega⟩
 refine hm₀.scene g.rates (by decide) hj ho hw (by positivity) ?_
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hn':=g.properties.length
 have hx':=g.rates.bounds.2.2.1
 exact MidBound.proved.reduced hj hb.speed hι g.properties.deriv g.properties.char g.rates
  (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
  (hb.speed.vertical.trans hb.toRoom.flat.le)
  (by unfold MidsRate MidvRate;omega) (by unfold MidvRate;omega) (by unfold MidsRate MidvRate;omega)
  hm₀.law hm₀.deg hm₀.indexSpeed (by unfold MidsRate MidvRate;omega) h.active hb'' hu' h.prime hR hm
  ⟨F,hF,hdeg,hfw,hsf,hv⟩
end Full
end Aster71.Layers
end
end
end
section
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def naA4:Trial:=⟨1600,22,11,203,[7,3]⟩
namespace PassedgeTry11
theorem projection_ok:checkProjection naA4=true :=Kq
def home3:List (List Window):=[
 [⟨8,33,280,1280,651808954,4,1⟩,⟨34,229,1320,9120,1737303557,1,1⟩],
 [⟨4,81,120,3200,1543222283,4,1⟩,⟨82,229,3240,9120,4365295248,1,1⟩],
 [⟨2,155,165,6160,3040279987,4,1⟩,⟨156,229,6200,9120,5622125220,1,1⟩],
 [⟨2,229,231,9120,4570382748,4,4⟩],
 [⟨3,229,297,9120,5456847552,4,5⟩],
 [⟨3,219,363,8720,6223385076,4,5⟩,⟨220,229,8760,9120,9519988969,1,1⟩],
 [⟨3,210,429,8360,6988859980,1,5⟩,⟨211,229,8400,9120,10879579579,1,1⟩],
 [⟨4,203,495,8080,7780929367,1,5⟩,⟨204,229,8120,9120,12277073147,1,1⟩]]
theorem home3_ok:scanChunk naA4 false 11 3 home3=true :=Kq
def home11:List (List Window):=[
 [⟨4,198,561,7880,8616838929,1,5⟩,⟨199,229,7920,9120,13716637898,1,1⟩],
 [⟨4,194,627,7720,9487434135,1,5⟩,⟨195,229,7760,9120,15202157930,1,1⟩],
 [⟨5,191,693,7600,10403157516,4,5⟩,⟨192,229,7640,9120,16737242546,1,1⟩],
 [⟨5,189,759,7520,11375757838,4,5⟩,⟨190,229,7560,9120,18325233685,1,1⟩],
 [⟨5,187,825,7440,22608190589,1,1⟩,⟨188,229,7480,9120,21639947991,1,1⟩],
 [⟨6,229,891,9120,27660569145,1,4⟩],
 [⟨6,229,957,9120,29881102113,4,4⟩],
 [⟨6,229,1023,9120,32178161800,4,4⟩]]
theorem home11_ok:scanChunk naA4 false 19 11 home11=true :=Kq
def home19:List (List Window):=[
 [⟨7,229,1089,9120,34554440182,4,4⟩],
 [⟨7,229,1155,9120,37012390710,4,4⟩],
 [⟨7,229,1221,9120,39554242708,4,4⟩],
 [⟨8,229,1287,9120,42182015972,4,5⟩],
 [⟨8,229,1353,9120,44897535313,4,5⟩],
 [⟨8,229,1419,9120,47702444828,4,5⟩],
 [⟨9,229,1485,9120,50598221702,4,5⟩],
 [⟨9,229,1551,9120,53586189442,4,5⟩]]
theorem home19_ok:scanChunk naA4 false 27 19 home19=true :=Kq
def home27:List (List Window):=[
 [⟨9,229,1617,9120,56667530425,4,5⟩],
 [⟨10,229,1683,9120,59843297716,4,5⟩],
 [⟨10,229,1749,9120,63114426118,4,5⟩],
 [⟨10,229,1815,9120,70885196053,4,5⟩],
 [⟨11,229,1881,9120,74525284689,4,5⟩],
 [⟨11,229,1947,9120,78265977059,4,5⟩],
 [⟨11,229,2013,9120,82107919116,4,5⟩],
 [⟨12,229,2079,9120,86051676556,4,5⟩]]
theorem home27_ok:scanChunk naA4 false 35 27 home27=true :=Kq
def home35:List (List Window):=[
 [⟨12,229,2145,9120,90097741731,4,5⟩],
 [⟨12,229,2211,9120,94246539995,4,5⟩],
 [⟨13,229,2277,9120,98498435502,4,5⟩],
 [⟨13,229,2343,9120,102853736512,4,5⟩],
 [⟨13,229,2409,9120,107312700220,5,5⟩],
 [⟨14,229,2475,9120,111875537162,5,5⟩],
 [⟨14,229,2541,9120,116542415217,5,5⟩],
 [⟨14,229,2607,9120,121313463256,5,5⟩]]
theorem home35_ok:scanChunk naA4 false 43 35 home35=true :=Kq
def home43:List (List Window):=[
 [⟨15,229,2673,9120,126188774448,5,5⟩],
 [⟨15,229,2739,9120,131168409266,5,5⟩],
 [⟨15,229,2805,9120,136252398220,5,5⟩],
 [⟨16,229,2871,9120,141440744334,5,5⟩],
 [⟨16,229,2937,9120,146733425394,5,5⟩],
 [⟨16,229,3003,9120,152130395991,5,5⟩],
 [⟨17,229,3069,9120,157631589374,5,5⟩],
 [⟨17,229,3135,9120,163236919135,5,5⟩]]
theorem home43_ok:scanChunk naA4 false 51 43 home43=true :=Kq
def home51:List (List Window):=[
 [⟨17,229,3201,9120,173767370382,5,1⟩],
 [⟨18,229,3267,9120,179716603893,5,1⟩],
 [⟨18,229,3333,9120,185771724292,5,1⟩],
 [⟨18,229,3399,9120,191932587991,5,1⟩],
 [⟨19,229,3465,9120,198199037173,6,1⟩],
 [⟨19,229,3531,9120,204570900804,6,1⟩],
 [⟨19,229,3597,9120,211047995551,6,1⟩],
 [⟨20,229,3663,9120,217630126625,6,5⟩]]
theorem home51_ok:scanChunk naA4 false 59 51 home51=true :=Kq
def home59:List (List Window):=[
 [⟨20,229,3729,9120,224317088543,6,5⟩],
 [⟨20,229,3795,9120,231108665832,6,5⟩],
 [⟨21,229,3861,9120,238004633664,6,5⟩],
 [⟨21,229,3927,9120,245004758445,6,5⟩],
 [⟨21,229,3993,9120,252108798342,6,5⟩],
 [⟨22,229,4059,9120,259316503779,6,5⟩],
 [⟨22,229,4125,9120,266627617880,7,5⟩],
 [⟨22,229,4191,9120,274041876877,7,5⟩]]
theorem home59_ok:scanChunk naA4 false 67 59 home59=true :=Kq
def home67:List (List Window):=[
 [⟨23,229,4257,9120,281559010489,7,6⟩],
 [⟨23,229,4323,9120,289178742265,7,6⟩],
 [⟨23,229,4389,9120,296900789896,7,6⟩],
 [⟨24,229,4455,9120,304724865508,7,6⟩],
 [⟨24,229,4521,9120,312650675928,7,6⟩],
 [⟨24,229,4587,9120,320677922924,8,6⟩],
 [⟨25,229,4653,9120,328806303434,8,6⟩],
 [⟨25,229,4719,9120,337035509768,8,6⟩]]
theorem home67_ok:scanChunk naA4 false 75 67 home67=true :=Kq
def home75:List (List Window):=[
 [⟨25,229,4785,9120,345365229800,8,6⟩],
 [⟨26,229,4851,9120,353795147140,8,6⟩],
 [⟨26,229,4917,9120,362324941296,9,6⟩],
 [⟨26,229,4983,9120,370954287822,9,6⟩],
 [⟨27,229,5049,9120,379682858451,9,6⟩],
 [⟨27,229,5115,9120,388510321223,9,6⟩],
 [⟨27,229,5181,9120,397436340598,10,6⟩],
 [⟨28,229,5247,9120,406460577563,10,6⟩]]
theorem home75_ok:scanChunk naA4 false 83 75 home75=true :=Kq
def home83:List (List Window):=[
 [⟨28,229,5313,9120,415582689729,10,6⟩],
 [⟨28,229,5379,9120,424802331422,11,6⟩],
 [⟨29,229,5445,9120,437773259543,9,1⟩],
 [⟨29,229,5511,9120,447259106402,9,5⟩],
 [⟨29,229,5577,9120,456842145685,10,5⟩],
 [⟨30,229,5643,9120,466522017151,10,5⟩],
 [⟨30,229,5709,9120,476298357578,10,6⟩],
 [⟨30,229,5775,9120,486170800823,11,6⟩]]
theorem home83_ok:scanChunk naA4 false 91 83 home83=true :=Kq
def home91:List (List Window):=[
 [⟨31,229,9120,9120,420811406019,7,6⟩],
 [⟨31,229,9120,9120,429347022431,7,6⟩],
 [⟨31,229,9120,9120,437963204494,7,6⟩],
 [⟨32,229,9120,9120,446659632145,7,6⟩],
 [⟨32,229,9120,9120,455435983028,7,6⟩],
 [⟨32,229,9120,9120,464291932525,7,6⟩],
 [⟨33,229,9120,9120,473227153778,8,6⟩],
 [⟨33,229,9120,9120,482241317716,8,6⟩]]
theorem home91_ok:scanChunk naA4 false 99 91 home91=true :=Kq
def home:List (List Window):=(home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++[]))))))))))))
def far3:List (List Window):=[
 [⟨1,114,0,0,0,0,0⟩],
 [⟨2,114,0,0,0,0,0⟩],
 [⟨2,114,0,0,0,0,0⟩],
 [⟨2,114,0,0,0,0,0⟩],
 [⟨3,114,0,0,0,0,0⟩],
 [⟨3,114,0,0,0,0,0⟩],
 [⟨3,114,0,0,0,0,0⟩],
 [⟨4,114,0,0,0,0,0⟩]]
theorem far3_ok:scanChunk naA4 true 11 3 far3=true :=Kq
def far11:List (List Window):=[
 [⟨4,114,0,0,0,0,0⟩],
 [⟨4,114,0,0,0,0,0⟩],
 [⟨5,114,0,0,0,0,0⟩],
 [⟨5,114,0,0,0,0,0⟩],
 [⟨5,114,0,0,0,0,0⟩],
 [⟨6,114,0,0,0,0,0⟩],
 [⟨6,114,0,0,0,0,0⟩],
 [⟨6,114,0,0,0,0,0⟩]]
theorem far11_ok:scanChunk naA4 true 19 11 far11=true :=Kq
def far19:List (List Window):=[
 [⟨7,114,0,0,0,0,0⟩],
 [⟨7,114,0,0,0,0,0⟩],
 [⟨7,114,0,0,0,0,0⟩],
 [⟨8,114,0,0,0,0,0⟩],
 [⟨8,114,0,0,0,0,0⟩],
 [⟨8,114,0,0,0,0,0⟩],
 [⟨9,114,0,0,0,0,0⟩],
 [⟨9,114,0,0,0,0,0⟩]]
theorem far19_ok:scanChunk naA4 true 27 19 far19=true :=Kq
def far27:List (List Window):=[
 [⟨9,114,0,0,0,0,0⟩],
 [⟨10,114,0,0,0,0,0⟩],
 [⟨10,114,0,0,0,0,0⟩],
 [⟨10,114,0,0,0,0,0⟩],
 [⟨11,114,0,0,0,0,0⟩],
 [⟨11,114,1947,4520,31756093715,4,1⟩],
 [⟨11,114,2013,4520,33131700510,4,1⟩],
 [⟨12,114,2079,4520,34535548253,4,1⟩]]
theorem far27_ok:scanChunk naA4 true 35 27 far27=true :=Kq
def far35:List (List Window):=[
 [⟨12,114,2145,4520,35967801855,4,1⟩],
 [⟨12,114,2211,4520,37428599587,4,1⟩],
 [⟨13,114,2277,4520,38918054546,4,1⟩],
 [⟨13,114,2343,4520,40436256035,4,1⟩],
 [⟨13,114,2409,4520,41983270890,4,1⟩],
 [⟨14,114,2475,4520,43559144721,1,1⟩],
 [⟨14,114,2541,4520,45163903089,1,1⟩],
 [⟨14,114,2607,4520,46797552618,4,1⟩]]
theorem far35_ok:scanChunk naA4 true 43 35 far35=true :=Kq
def far43:List (List Window):=[
 [⟨15,114,2673,4520,48460082036,1,1⟩],
 [⟨15,114,2739,4520,50151463154,1,1⟩],
 [⟨15,114,2805,4520,51871651783,1,1⟩],
 [⟨16,114,2871,4520,53620588596,1,1⟩],
 [⟨16,114,2937,4520,55398199928,1,1⟩],
 [⟨16,114,3003,4520,57204398526,4,1⟩],
 [⟨17,114,3069,4520,59039084250,1,1⟩]]
theorem far43_ok:scanChunk naA4 true 50 43 far43=true :=Kq
def far:List (List Window):=(far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage:scans naA4 home far=true:=by
 rw[scans,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin (M:=[]) home91_ok Kq))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok Kq))))))⟩
theorem valid:naA4.Checked:=by
 have h:=coverage
 let W:=naA4
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassedgeTry11
def nap3:Trial:=⟨1500,16,12,196,[6,3]⟩
namespace PassedgeTry1212
theorem projection_ok:checkProjection nap3=true :=Kq
def home3:List (List Window):=[
 [⟨7,17,240,640,447497339,1,1⟩,⟨18,235,680,9360,1704293707,4,1⟩],
 [⟨4,91,120,3600,1584964278,4,1⟩,⟨92,229,3640,9120,4227519921,1,1⟩,⟨230,235,9160,9360,4283035957,1,1⟩],
 [⟨2,156,165,6200,2955002244,4,1⟩,⟨157,229,6240,9120,5446037107,1,1⟩,⟨230,235,9160,9360,5518070861,1,1⟩],
 [⟨2,235,231,9360,4491709686,4,4⟩],
 [⟨3,232,297,9240,5331584045,4,5⟩,⟨233,235,9280,9360,8050658848,1,1⟩],
 [⟨3,220,363,8760,6057687162,4,5⟩,⟨221,229,8800,9120,9233309926,1,1⟩,⟨230,235,9160,9360,9360115814,1,1⟩],
 [⟨3,211,429,8400,6808928163,4,5⟩,⟨212,229,8440,9120,10557845833,1,1⟩,⟨230,235,9160,9360,10705292387,1,1⟩],
 [⟨4,204,495,8120,7587704197,4,5⟩,⟨205,229,8160,9120,11921346696,1,1⟩,⟨230,235,9160,9360,12090907470,1,1⟩]]
theorem home3_ok:scanChunk nap3 false 11 3 home3=true :=Kq
def home11:List (List Window):=[
 [⟨4,199,561,7920,8410979454,4,5⟩,⟨200,229,7960,9120,13328052236,1,1⟩,⟨230,235,9160,9360,13521347395,1,1⟩],
 [⟨4,195,627,7760,9269909774,4,5⟩,⟨196,229,7800,9120,14781901214,1,1⟩,⟨230,235,9160,9360,15000682786,1,1⟩],
 [⟨5,192,693,7640,10174815256,4,5⟩,⟨193,229,7680,9120,16286541167,1,1⟩,⟨230,235,9160,9360,16532678680,1,1⟩],
 [⟨5,190,759,7560,11137342754,4,5⟩,⟨191,229,7600,9120,17845336822,1,1⟩,⟨230,235,9160,9360,18120803567,1,1⟩],
 [⟨5,188,825,7480,22070792141,1,1⟩,⟨189,229,7520,9120,21080156955,1,1⟩,⟨230,235,9160,9360,19768239418,1,1⟩],
 [⟨6,229,891,9120,26965160953,4,4⟩,⟨230,235,9160,9360,21477893348,1,1⟩],
 [⟨6,229,957,9120,29151817642,4,4⟩,⟨230,235,9160,9360,23252410845,1,1⟩],
 [⟨6,229,1023,9120,31416515137,4,4⟩,⟨230,235,9160,9360,25094190286,1,1⟩]]
theorem home11_ok:scanChunk nap3 false 19 11 home11=true :=Kq
def home19:List (List Window):=[
 [⟨7,229,1089,9120,33761914719,4,4⟩,⟨230,235,9160,9360,27005398306,1,1⟩],
 [⟨7,229,1155,9120,36190431294,4,4⟩,⟨230,235,9160,9360,28987985630,1,1⟩],
 [⟨7,229,1221,9120,38704249422,4,4⟩,⟨230,235,9160,9360,31043702983,1,1⟩],
 [⟨8,229,1287,9120,41305339405,4,5⟩,⟨230,235,9160,9360,33174116773,1,1⟩],
 [⟨8,229,1353,9120,43995473148,4,5⟩,⟨230,235,9160,9360,35380624298,1,1⟩],
 [⟨8,229,1419,9120,46776239586,4,5⟩,⟨230,235,9160,9360,37664468293,1,1⟩],
 [⟨9,229,1485,9120,49649059476,4,5⟩,⟨230,235,9160,9360,40026750685,1,1⟩],
 [⟨9,229,1551,9120,52615199463,4,5⟩,⟨230,235,9160,9360,42468445473,1,1⟩]]
theorem home19_ok:scanChunk nap3 false 27 19 home19=true :=Kq
def home27:List (List Window):=[
 [⟨9,229,1617,9120,55675785322,4,5⟩,⟨230,235,9160,9360,44990410700,1,1⟩],
 [⟨10,229,1683,9120,58831814326,4,5⟩,⟨230,235,9160,9360,47593399497,1,1⟩],
 [⟨10,229,1749,9120,62084166747,4,5⟩,⟨230,235,9160,9360,50278070214,1,1⟩],
 [⟨10,229,1815,9120,69719901269,4,5⟩,⟨230,235,9160,9360,53044995672,1,5⟩],
 [⟨11,229,1881,9120,73340228728,4,5⟩,⟨230,235,9160,9360,55894671575,1,5⟩],
 [⟨11,229,1947,9120,77062064819,4,5⟩,⟨230,235,9160,9360,58827524132,5,5⟩],
 [⟨11,229,2013,9120,80886006120,4,5⟩,⟨230,235,9160,9360,61843916944,5,5⟩],
 [⟨12,229,2079,9120,84812570973,4,5⟩,⟨230,235,9160,9360,64944157216,5,6⟩]]
theorem home27_ok:scanChunk nap3 false 35 27 home27=true :=Kq
def home35:List (List Window):=[
 [⟨12,229,2145,9120,88842206471,4,5⟩,⟨230,235,9160,9360,68128501344,5,6⟩],
 [⟨12,229,2211,9120,92975294840,5,5⟩,⟨230,235,9160,9360,71397159934,6,6⟩],
 [⟨13,229,2277,9120,97212159242,5,5⟩,⟨230,235,9160,9360,74750302309,6,6⟩],
 [⟨13,229,2343,9120,101553069056,5,5⟩,⟨230,235,9160,9360,78188060544,6,6⟩],
 [⟨13,229,2409,9120,105998244672,5,5⟩,⟨230,235,9160,9360,81710533091,6,6⟩],
 [⟨14,229,2475,9120,110547861837,5,5⟩,⟨230,235,9160,9360,85317788011,6,6⟩],
 [⟨14,229,2541,9120,115202055597,5,5⟩,⟨230,235,9160,9360,89009865884,6,6⟩],
 [⟨14,229,9120,9120,101747549154,5,5⟩,⟨230,235,9160,9360,92786782402,6,6⟩]]
theorem home35_ok:scanChunk nap3 false 43 35 home35=true :=Kq
def home43:List (List Window):=[
 [⟨15,229,9120,9120,105872726369,5,5⟩,⟨230,235,9160,9360,96648530693,6,6⟩],
 [⟨15,229,9120,9120,110086767921,5,5⟩,⟨230,235,9160,9360,100595083408,6,7⟩],
 [⟨15,229,9120,9120,114389677791,5,5⟩,⟨230,235,9160,9360,104626394582,6,7⟩],
 [⟨16,229,9120,9120,118781437960,5,5⟩,⟨230,235,9160,9360,108742401307,6,7⟩],
 [⟨16,229,9120,9120,123262010244,5,5⟩,⟨230,235,9160,9360,112943025231,6,7⟩],
 [⟨16,229,9120,9120,127831337959,5,5⟩,⟨230,235,9160,9360,117228173898,6,7⟩],
 [⟨17,229,9120,9120,132489347420,5,5⟩,⟨230,235,9160,9360,121597741958,6,7⟩],
 [⟨17,229,9120,9120,137235949310,5,5⟩,⟨230,235,9160,9360,126051612249,7,7⟩]]
theorem home43_ok:scanChunk nap3 false 51 43 home43=true :=Kq
def home51:List (List Window):=[
 [⟨17,229,9120,9120,146084228121,5,5⟩,⟨230,235,9160,9360,130589656766,7,7⟩],
 [⟨18,229,9120,9120,151122348347,5,5⟩,⟨230,235,9160,9360,135211737542,7,7⟩],
 [⟨18,229,9120,9120,156250523007,5,5⟩,⟨230,235,9160,9360,139917707430,7,7⟩],
 [⟨18,229,9120,9120,161468616958,5,5⟩,⟨230,235,9160,9360,144707410815,7,7⟩],
 [⟨19,229,9120,9120,166776483779,5,5⟩,⟨230,235,9160,9360,149580684252,7,7⟩],
 [⟨19,229,9120,9120,172173966587,5,5⟩,⟨230,235,9160,9360,154537357044,7,7⟩],
 [⟨19,229,9120,9120,177660898763,5,5⟩,⟨230,235,9160,9360,159577251759,7,7⟩],
 [⟨20,229,9120,9120,183237104627,5,5⟩,⟨230,235,9160,9360,164700184703,7,7⟩]]
theorem home51_ok:scanChunk nap3 false 59 51 home51=true :=Kq
def home59:List (List Window):=[
 [⟨20,229,9120,9120,188902400043,5,5⟩,⟨230,235,9160,9360,169905966341,7,7⟩],
 [⟨20,229,9120,9120,194656592977,5,5⟩,⟨230,235,9160,9360,175194401686,7,7⟩],
 [⟨21,229,3861,9120,236390001868,7,5⟩,⟨230,235,9160,9360,180565290645,7,8⟩],
 [⟨21,229,3927,9120,243383134975,7,5⟩,⟨230,235,9160,9360,186018428334,7,8⟩],
 [⟨21,229,3993,9120,250480349341,7,6⟩,⟨230,235,9160,9360,191553605362,7,8⟩],
 [⟨22,229,4059,9120,257681386765,7,6⟩,⟨230,235,9160,9360,197170608097,7,8⟩],
 [⟨22,229,4125,9120,264985982235,7,6⟩,⟨230,235,9160,9360,202869218893,7,8⟩],
 [⟨22,229,4191,9120,272393864311,8,6⟩,⟨230,235,9160,9360,208649216310,7,8⟩]]
theorem home59_ok:scanChunk nap3 false 67 59 home59=true :=Kq
def home67:List (List Window):=[
 [⟨23,229,4257,9120,279904755467,8,6⟩,⟨230,235,9160,9360,214510375308,8,8⟩],
 [⟨23,229,4323,9120,287518372410,8,6⟩,⟨230,235,9160,9360,220452467423,8,8⟩],
 [⟨23,229,4389,9120,295234426370,8,6⟩,⟨230,235,9160,9360,226475260927,8,8⟩],
 [⟨24,229,4455,9120,303052623365,8,6⟩,⟨230,235,9160,9360,232578520979,8,8⟩],
 [⟨24,229,4521,9120,310972664446,9,6⟩,⟨230,235,9160,9360,238762009754,8,8⟩],
 [⟨24,229,4587,9120,318994245922,9,6⟩,⟨230,235,9160,9360,245025486569,8,8⟩],
 [⟨25,229,4653,9120,327117059559,9,6⟩,⟨230,235,9160,9360,251368707992,8,8⟩],
 [⟨25,229,4719,9120,335340792776,9,6⟩,⟨230,235,9160,9360,257791427947,8,9⟩]]
theorem home67_ok:scanChunk nap3 false 75 67 home67=true :=Kq
def home75:List (List Window):=[
 [⟨25,229,4785,9120,343665128811,10,6⟩,⟨230,235,9160,9360,264293397800,8,9⟩],
 [⟨26,229,4851,9120,352089746883,10,6⟩,⟨230,235,9160,9360,270874366452,8,9⟩],
 [⟨26,229,4917,9120,360614322337,10,6⟩,⟨230,235,9160,9360,277534080411,8,9⟩],
 [⟨26,229,4983,9120,369238526778,11,6⟩,⟨230,235,9160,9360,284272283863,9,9⟩],
 [⟨27,229,9120,9120,320576974597,7,6⟩,⟨230,235,9160,9360,291088718741,9,9⟩],
 [⟨27,229,9120,9120,328059944432,7,6⟩,⟨230,235,9160,9360,297983124778,9,9⟩],
 [⟨27,229,9120,9120,335626563187,7,6⟩,⟨230,235,9160,9360,304955239564,9,9⟩],
 [⟨28,229,9120,9120,343276540598,7,6⟩,⟨230,235,9160,9360,312004798598,9,10⟩]]
theorem home75_ok:scanChunk nap3 false 83 75 home75=true :=Kq
def home83:List (List Window):=[
 [⟨28,229,9120,9120,351009583674,7,6⟩,⟨230,235,9160,9360,319131535326,9,10⟩],
 [⟨28,229,9120,9120,358825396761,7,7⟩,⟨230,235,9160,9360,326335181189,9,10⟩],
 [⟨29,229,9120,9120,369793304448,7,6⟩,⟨230,235,9160,9360,333615465656,10,10⟩],
 [⟨29,229,9120,9120,377834892603,7,6⟩,⟨230,235,9160,9360,340972116260,10,10⟩],
 [⟨29,229,9120,9120,385958959546,7,6⟩,⟨230,235,9160,9360,348404858631,10,11⟩],
 [⟨30,229,9120,9120,394165197650,7,6⟩,⟨230,235,9160,9360,355913416520,10,11⟩],
 [⟨30,229,9120,9120,402453296856,7,6⟩,⟨230,235,9160,9360,363497511827,11,11⟩],
 [⟨30,229,9120,9120,410822944720,7,6⟩,⟨230,235,9160,9360,371156864625,11,12⟩]]
theorem home83_ok:scanChunk nap3 false 91 83 home83=true :=Kq
def home91:List (List Window):=[
 [⟨31,229,9120,9120,419273826451,7,6⟩,⟨230,235,9160,9360,378891193181,11,12⟩],
 [⟨31,229,9120,9120,427805624941,8,6⟩,⟨230,235,9160,9360,386700213975,12,12⟩],
 [⟨31,229,9120,9120,436418020808,8,6⟩,⟨230,235,9160,9360,394583641716,12,14⟩],
 [⟨32,229,9120,9120,445110692414,8,6⟩,⟨230,235,9160,9360,402541189359,12,14⟩],
 [⟨32,229,9120,9120,453883315903,8,6⟩,⟨230,235,9160,9360,410572568121,14,14⟩],
 [⟨32,229,9120,9120,462735565218,9,6⟩,⟨230,235,9160,9360,418677487488,14,14⟩],
 [⟨33,229,9120,9120,471667112128,9,6⟩,⟨230,235,9160,9360,426855655232,14,16⟩]]
theorem home91_ok:scanChunk nap3 false 98 91 home91=true :=Kq
def home:List (List Window):=(home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++[]))))))))))))
def far3:List (List Window):=[
 [⟨1,117,0,0,0,0,0⟩],
 [⟨2,117,0,0,0,0,0⟩],
 [⟨2,117,0,0,0,0,0⟩],
 [⟨2,117,0,0,0,0,0⟩],
 [⟨3,117,0,0,0,0,0⟩],
 [⟨3,117,0,0,0,0,0⟩],
 [⟨3,117,0,0,0,0,0⟩],
 [⟨4,117,0,0,0,0,0⟩]]
theorem far3_ok:scanChunk nap3 true 11 3 far3=true :=Kq
def far11:List (List Window):=[
 [⟨4,117,0,0,0,0,0⟩],
 [⟨4,117,0,0,0,0,0⟩],
 [⟨5,117,0,0,0,0,0⟩],
 [⟨5,117,0,0,0,0,0⟩],
 [⟨5,117,0,0,0,0,0⟩],
 [⟨6,117,0,0,0,0,0⟩],
 [⟨6,117,0,0,0,0,0⟩],
 [⟨6,117,0,0,0,0,0⟩]]
theorem far11_ok:scanChunk nap3 true 19 11 far11=true :=Kq
def far19:List (List Window):=[
 [⟨7,117,0,0,0,0,0⟩],
 [⟨7,117,0,0,0,0,0⟩],
 [⟨7,117,0,0,0,0,0⟩],
 [⟨8,117,0,0,0,0,0⟩],
 [⟨8,117,0,0,0,0,0⟩],
 [⟨8,117,0,0,0,0,0⟩],
 [⟨9,117,0,0,0,0,0⟩],
 [⟨9,117,0,0,0,0,0⟩]]
theorem far19_ok:scanChunk nap3 true 27 19 far19=true :=Kq
def far27:List (List Window):=[
 [⟨9,117,0,0,0,0,0⟩],
 [⟨10,117,0,0,0,0,0⟩],
 [⟨10,117,0,0,0,0,0⟩],
 [⟨10,117,1815,4640,28958922516,4,1⟩],
 [⟨11,117,1881,4640,30293550702,4,1⟩],
 [⟨11,117,1947,4640,31657457037,4,1⟩],
 [⟨11,117,2013,4640,33050860613,4,1⟩],
 [⟨12,117,2079,4640,34473949796,4,1⟩]]
theorem far27_ok:scanChunk nap3 true 35 27 far27=true :=Kq
def far35:List (List Window):=[
 [⟨12,117,2145,4640,35926884003,4,1⟩],
 [⟨12,117,2211,4640,37409795381,4,1⟩],
 [⟨13,117,2277,4640,38922790409,4,1⟩],
 [⟨13,117,2343,4640,40465951409,4,1⟩],
 [⟨13,117,2409,4640,42039337974,4,1⟩],
 [⟨14,117,2475,4640,43642988305,4,1⟩],
 [⟨14,117,2541,4640,45276920476,4,1⟩],
 [⟨14,117,2607,4640,46941133614,4,1⟩]]
theorem far35_ok:scanChunk nap3 true 43 35 far35=true :=Kq
def far43:List (List Window):=[
 [⟨15,117,2673,4640,48635609005,4,1⟩],
 [⟨15,117,2739,4640,50360311125,4,1⟩],
 [⟨15,117,2805,4640,52115188606,4,1⟩],
 [⟨16,117,2871,4640,53900175129,4,1⟩],
 [⟨16,117,2937,4640,55715190268,4,1⟩],
 [⟨16,117,3003,4640,57560140259,4,1⟩]]
theorem far43_ok:scanChunk nap3 true 49 43 far43=true :=Kq
def far:List (List Window):=(far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage:scans nap3 home far=true:=by
 rw[scans,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin (M:=[]) home91_ok Kq))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok Kq))))))⟩
theorem valid:nap3.Checked:=by
 have h:=coverage
 let W:=nap3
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassedgeTry1212
def naz0:Trial:=⟨1000,21,13,180,[5,3]⟩
namespace PassedgeTry21_13
theorem projection_ok:checkProjection naz0=true :=Kq
def home3:List (List Window):=[
 [⟨6,108,200,4280,941050568,4,1⟩,⟨109,229,4320,9120,2465866594,1,1⟩,⟨230,230,9160,9160,2471275008,1,1⟩],
 [⟨4,189,120,7520,1876963917,4,1⟩,⟨190,229,7560,9120,3457243856,1,1⟩,⟨230,230,9160,9160,3464874927,1,1⟩],
 [⟨2,230,165,9160,2961621728,4,5⟩],
 [⟨2,211,231,8400,3502044012,4,5⟩,⟨212,229,8440,9120,5490364234,1,1⟩,⟨230,230,9160,9160,5502798102,1,1⟩],
 [⟨3,198,297,7880,4059222305,1,5⟩,⟨199,229,7920,9120,6547549820,1,1⟩,⟨230,230,9160,9160,6562649406,1,1⟩],
 [⟨3,188,363,7480,4629310511,1,5⟩,⟨189,229,7520,9120,7640230580,1,1⟩,⟨230,230,9160,9160,7658221324,1,1⟩],
 [⟨3,181,429,7200,5231695850,1,5⟩,⟨182,229,7240,9120,8773961058,1,1⟩,⟨230,230,9160,9160,8795100471,1,1⟩],
 [⟨4,176,495,7000,5869821991,1,5⟩,⟨177,229,7040,9120,9953814193,1,1⟩,⟨230,230,9160,9160,9978388120,1,1⟩]]
theorem home3_ok:scanChunk naz0 false 11 3 home3=true :=Kq
def home11:List (List Window):=[
 [⟨4,172,561,6840,6537878777,1,5⟩,⟨173,229,6880,9120,11184412469,1,1⟩,⟨230,230,9160,9160,11212731445,1,1⟩],
 [⟨4,170,627,6760,7271424518,4,5⟩,⟨171,229,6800,9120,12469947566,1,1⟩,⟨230,230,9160,9160,12502343356,1,1⟩],
 [⟨5,168,693,6680,8031712977,4,6⟩,⟨169,229,6720,9120,13814199176,1,1⟩,⟨230,230,9160,9160,13851021550,1,1⟩],
 [⟨5,167,759,6640,8853464155,4,6⟩,⟨168,229,6680,9120,15220556160,1,4⟩,⟨230,230,9160,9160,15262169966,1,1⟩],
 [⟨5,167,825,6640,17439188444,1,1⟩,⟨168,229,6680,9120,18022246203,1,1⟩,⟨230,230,9160,9160,16738823017,1,1⟩],
 [⟨6,225,891,8960,22914465763,4,6⟩,⟨226,229,9000,9120,19658287902,1,1⟩,⟨230,230,9160,9160,18283671974,1,1⟩],
 [⟨6,224,957,8920,24825432226,4,6⟩,⟨225,229,8960,9120,21366026215,1,1⟩,⟨230,230,9160,9160,19899092557,1,1⟩],
 [⟨6,224,1023,8920,26886964870,4,6⟩,⟨225,229,8960,9120,23147712899,1,1⟩,⟨230,230,9160,9160,21587172815,1,1⟩]]
theorem home11_ok:scanChunk naz0 false 19 11 home11=true :=Kq
def home19:List (List Window):=[
 [⟨7,225,1089,8960,29124824338,4,7⟩,⟨226,229,9000,9120,25005335134,1,1⟩,⟨230,230,9160,9160,23349740493,1,1⟩],
 [⟨7,226,1155,9000,31469336208,4,7⟩,⟨227,229,9040,9120,26940640028,1,1⟩,⟨230,230,9160,9160,25188389302,5,5⟩],
 [⟨7,227,1221,9040,33923806462,4,8⟩,⟨228,229,9080,9120,28955158053,1,1⟩,⟨230,230,9160,9160,27104503650,5,5⟩],
 [⟨8,228,9080,9080,30950942209,6,8⟩,⟨229,229,9120,9120,31050225101,5,5⟩,⟨230,230,9160,9160,29099281584,6,6⟩],
 [⟨8,229,9120,9120,33227002958,6,9⟩,⟨230,230,9160,9160,31173755797,6,6⟩],
 [⟨8,229,1419,9120,41838777781,4,9⟩,⟨230,230,9160,9160,33328812685,6,6⟩],
 [⟨9,229,1485,9120,44601282986,4,9⟩,⟨230,230,9160,9160,35565209479,7,7⟩],
 [⟨9,229,1551,9120,47463215153,4,9⟩,⟨230,230,9160,9160,37883589547,7,7⟩]]
theorem home19_ok:scanChunk naz0 false 27 19 home19=true :=Kq
def home27:List (List Window):=[
 [⟨9,229,1617,9120,50425325031,4,9⟩,⟨230,230,9160,9160,40284495989,7,7⟩],
 [⟨10,229,1683,9120,53488249679,4,9⟩,⟨230,230,9160,9160,42768383660,8,8⟩],
 [⟨10,229,1749,9120,56652525478,5,9⟩,⟨230,230,9160,9160,45335629769,8,8⟩],
 [⟨10,229,1815,9120,63573836599,4,7⟩,⟨230,230,9160,9160,47986543192,8,8⟩],
 [⟨11,229,1881,9120,67101748182,5,7⟩,⟨230,230,9160,9160,50721372647,8,8⟩],
 [⟨11,229,1947,9120,70735812571,5,7⟩,⟨230,230,9160,9160,53540313849,9,9⟩],
 [⟨11,229,2013,9120,74476331868,5,7⟩,⟨230,230,9160,9160,56443515775,9,9⟩],
 [⟨12,229,2079,9120,78323546776,5,7⟩,⟨230,230,9160,9160,59431086133,9,9⟩]]
theorem home27_ok:scanChunk naz0 false 35 27 home27=true :=Kq
def home35:List (List Window):=[
 [⟨12,229,2145,9120,82277643248,5,7⟩,⟨230,230,9160,9160,62503096158,9,9⟩],
 [⟨12,229,9120,9120,73230155114,5,7⟩,⟨230,230,9160,9160,65659584787,9,9⟩],
 [⟨13,229,9120,9120,76765530565,5,7⟩,⟨230,230,9160,9160,68900562323,9,9⟩],
 [⟨13,229,9120,9120,80391801691,5,7⟩,⟨230,230,9160,9160,72226013627,10,10⟩],
 [⟨13,229,9120,9120,84108984973,5,7⟩,⟨230,230,9160,9160,75635900924,10,10⟩],
 [⟨14,229,9120,9120,87917070289,5,7⟩,⟨230,230,9160,9160,79130166250,10,10⟩],
 [⟨14,229,9120,9120,91816023617,5,7⟩,⟨230,230,9160,9160,82708733603,10,10⟩],
 [⟨14,229,9120,9120,95805789431,5,7⟩,⟨230,230,9160,9160,86371510826,10,10⟩]]
theorem home35_ok:scanChunk naz0 false 43 35 home35=true :=Kq
def home43:List (List Window):=[
 [⟨15,229,9120,9120,99886292819,5,7⟩,⟨230,230,9160,9160,90118391262,10,10⟩],
 [⟨15,229,9120,9120,104057441365,5,7⟩,⟨230,230,9160,9160,93949255211,10,10⟩],
 [⟨15,229,9120,9120,108319126812,5,7⟩,⟨230,230,9160,9160,97863971208,10,10⟩],
 [⟨16,229,9120,9120,112671226548,5,7⟩,⟨230,230,9160,9160,101862397153,9,9⟩],
 [⟨16,229,9120,9120,117113604912,6,7⟩,⟨230,230,9160,9160,105944381306,9,9⟩],
 [⟨16,229,9120,9120,121646114373,6,7⟩,⟨230,230,9160,9160,110109763165,9,9⟩],
 [⟨17,229,9120,9120,126268596563,6,7⟩,⟨230,230,9160,9160,114358374245,9,9⟩],
 [⟨17,229,9120,9120,130980883206,6,7⟩,⟨230,230,9160,9160,118690038764,9,9⟩]]
theorem home43_ok:scanChunk naz0 false 51 43 home43=true :=Kq
def home51:List (List Window):=[
 [⟨17,229,9120,9120,139400036083,6,6⟩,⟨230,230,9160,9160,123104574256,9,9⟩],
 [⟨18,229,9120,9120,144403044847,6,6⟩,⟨230,230,9160,9160,127601792109,9,9⟩],
 [⟨18,229,9120,9120,149497207771,6,6⟩,⟨230,230,9160,9160,132181498049,9,9⟩],
 [⟨18,229,3399,9120,182371317852,7,7⟩,⟨230,230,9160,9160,136843492566,9,9⟩],
 [⟨19,229,3465,9120,188591591873,7,7⟩,⟨230,230,9160,9160,141587571296,9,9⟩],
 [⟨19,229,3531,9120,194918606273,7,7⟩,⟨230,230,9160,9160,146413525363,9,9⟩],
 [⟨19,229,3597,9120,201352102283,7,7⟩,⟨230,230,9160,9160,151321141677,9,9⟩],
 [⟨20,229,3663,9120,207891814424,8,7⟩,⟨230,230,9160,9160,156310203212,9,9⟩]]
theorem home51_ok:scanChunk naz0 false 59 51 home51=true :=Kq
def home59:List (List Window):=[
 [⟨20,229,3729,9120,214537470944,8,7⟩,⟨230,230,9160,9160,161380489242,9,9⟩],
 [⟨20,229,3795,9120,221288794217,8,7⟩,⟨230,230,9160,9160,166531775564,9,9⟩],
 [⟨21,229,3861,9120,228145501099,8,7⟩,⟨230,230,9160,9160,171763834687,9,9⟩],
 [⟨21,229,3927,9120,235107303245,8,7⟩,⟨230,230,9160,9160,177076436013,9,9⟩],
 [⟨21,229,3993,9120,242173907406,9,7⟩,⟨230,230,9160,9160,182469345986,9,9⟩],
 [⟨22,229,4059,9120,249345015686,9,7⟩,⟨230,230,9160,9160,187942328241,9,9⟩],
 [⟨22,229,4125,9120,256620325783,9,7⟩,⟨230,230,9160,9160,193495143724,9,9⟩],
 [⟨22,229,4191,9120,263999531203,10,7⟩,⟨230,230,9160,9160,199127550810,9,9⟩]]
theorem home59_ok:scanChunk naz0 false 67 59 home59=true :=Kq
def home67:List (List Window):=[
 [⟨23,229,4257,9120,271482321452,10,7⟩,⟨230,230,9160,9160,204839305403,9,9⟩],
 [⟨23,229,4323,9120,279068382213,10,7⟩,⟨230,230,9160,9160,210630161032,9,9⟩],
 [⟨23,229,4389,9120,286757395511,11,7⟩,⟨230,230,9160,9160,216499868930,9,9⟩],
 [⟨24,229,4455,9120,294549039847,11,7⟩,⟨230,230,9160,9160,222448178110,9,9⟩],
 [⟨24,229,4521,9120,302442990341,12,7⟩,⟨230,230,9160,9160,228474835437,9,9⟩],
 [⟨24,229,9120,9120,263305734378,7,7⟩,⟨230,230,9160,9160,234579585682,9,9⟩],
 [⟨25,229,9120,9120,270173874472,7,7⟩,⟨230,230,9160,9160,240762171584,9,9⟩],
 [⟨25,229,9120,9120,277127944893,7,7⟩,⟨230,230,9160,9160,247022333893,9,9⟩]]
theorem home67_ok:scanChunk naz0 false 75 67 home67=true :=Kq
def home75:List (List Window):=[
 [⟨25,229,9120,9120,284167659518,7,7⟩,⟨230,230,9160,9160,253359811420,9,9⟩],
 [⟨26,229,9120,9120,291292729774,7,7⟩,⟨230,230,9160,9160,259774341076,9,9⟩],
 [⟨26,229,9120,9120,298502864697,7,7⟩,⟨230,230,9160,9160,266265657907,9,9⟩],
 [⟨26,229,9120,9120,305797770994,8,7⟩,⟨230,230,9160,9160,272833495125,9,9⟩],
 [⟨27,229,9120,9120,313177153087,8,7⟩,⟨230,230,9160,9160,279477584143,9,9⟩],
 [⟨27,229,9120,9120,320640713168,8,7⟩,⟨230,230,9160,9160,286197654596,10,10⟩],
 [⟨27,229,9120,9120,328188151235,8,7⟩,⟨230,230,9160,9160,292993434368,10,10⟩],
 [⟨28,229,9120,9120,335819165134,8,7⟩,⟨230,230,9160,9160,299864649610,10,10⟩]]
theorem home75_ok:scanChunk naz0 false 83 75 home75=true :=Kq
def home83:List (List Window):=[
 [⟨28,229,9120,9120,343533450594,8,7⟩,⟨230,230,9160,9160,306811024762,10,10⟩],
 [⟨28,229,9120,9120,351330701254,9,7⟩,⟨230,230,9160,9160,313832282569,10,10⟩],
 [⟨29,229,9120,9120,362128841659,7,6⟩,⟨230,230,9160,9160,320928144092,10,10⟩],
 [⟨29,229,9120,9120,370151761305,7,6⟩,⟨230,230,9160,9160,328098328729,10,10⟩],
 [⟨29,229,9120,9120,378257331777,8,6⟩,⟨230,230,9160,9160,335342554219,10,10⟩],
 [⟨30,229,9120,9120,386445236449,8,6⟩,⟨230,230,9160,9160,342660536655,11,11⟩],
 [⟨30,229,9120,9120,394715156695,8,6⟩,⟨230,230,9160,9160,350051990493,11,11⟩],
 [⟨30,229,9120,9120,403066771913,8,6⟩,⟨230,230,9160,9160,357516628561,11,11⟩]]
theorem home83_ok:scanChunk naz0 false 91 83 home83=true :=Kq
def home91:List (List Window):=[
 [⟨31,229,9120,9120,411499759538,8,6⟩,⟨230,230,9160,9160,365054162062,11,11⟩],
 [⟨31,229,9120,9120,420013795055,9,6⟩,⟨230,230,9160,9160,372664300580,11,11⟩],
 [⟨31,229,9120,9120,428608552015,9,6⟩,⟨230,230,9160,9160,380346752089,12,12⟩],
 [⟨32,229,9120,9120,437283702040,9,6⟩,⟨230,230,9160,9160,388101222948,12,12⟩],
 [⟨32,229,9120,9120,446038914835,9,6⟩,⟨230,230,9160,9160,395927417912,12,12⟩],
 [⟨32,229,9120,9120,454873858195,10,7⟩,⟨230,230,9160,9160,403825040129,14,14⟩]]
theorem home91_ok:scanChunk naz0 false 97 91 home91=true :=Kq
def home:List (List Window):=(home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++[]))))))))))))
def far3:List (List Window):=[
 [⟨1,115,0,0,0,0,0⟩],
 [⟨2,115,0,0,0,0,0⟩],
 [⟨2,115,0,0,0,0,0⟩],
 [⟨2,115,0,0,0,0,0⟩],
 [⟨3,115,0,0,0,0,0⟩],
 [⟨3,115,0,0,0,0,0⟩],
 [⟨3,115,0,0,0,0,0⟩],
 [⟨4,115,0,0,0,0,0⟩]]
theorem far3_ok:scanChunk naz0 true 11 3 far3=true :=Kq
def far11:List (List Window):=[
 [⟨4,115,0,0,0,0,0⟩],
 [⟨4,115,0,0,0,0,0⟩],
 [⟨5,115,0,0,0,0,0⟩],
 [⟨5,115,0,0,0,0,0⟩],
 [⟨5,115,0,0,0,0,0⟩],
 [⟨6,115,0,0,0,0,0⟩],
 [⟨6,115,0,0,0,0,0⟩],
 [⟨6,115,0,0,0,0,0⟩]]
theorem far11_ok:scanChunk naz0 true 19 11 far11=true :=Kq
def far19:List (List Window):=[
 [⟨7,115,0,0,0,0,0⟩],
 [⟨7,115,0,0,0,0,0⟩],
 [⟨7,115,0,0,0,0,0⟩],
 [⟨8,115,0,0,0,0,0⟩],
 [⟨8,115,0,0,0,0,0⟩],
 [⟨8,115,0,0,0,0,0⟩],
 [⟨9,115,1485,4560,19474684694,4,1⟩],
 [⟨9,115,1551,4560,20564553287,4,1⟩]]
theorem far19_ok:scanChunk naz0 true 27 19 far19=true :=Kq
def far27:List (List Window):=[
 [⟨9,115,1617,4560,21684147923,4,1⟩],
 [⟨10,115,1683,4560,22833775956,4,1⟩],
 [⟨10,115,1749,4560,24013701866,4,1⟩],
 [⟨10,115,1815,4560,25224150327,4,1⟩],
 [⟨11,115,1881,4560,26465309089,4,1⟩],
 [⟨11,115,1947,4560,27737331683,4,1⟩],
 [⟨11,115,2013,4560,29040339940,4,1⟩],
 [⟨12,115,2079,4560,30374426338,4,1⟩]]
theorem far27_ok:scanChunk naz0 true 35 27 far27=true :=Kq
def far35:List (List Window):=[
 [⟨12,115,2145,4560,31739656177,4,1⟩],
 [⟨12,115,2211,4560,33136069588,4,1⟩],
 [⟨13,115,2277,4560,34563683391,4,1⟩],
 [⟨13,115,2343,4560,36022492799,4,1⟩],
 [⟨13,115,2409,4560,37512472993,4,1⟩],
 [⟨14,115,2475,4560,39033580559,4,1⟩],
 [⟨14,115,2541,4560,40585754809,4,1⟩],
 [⟨14,115,2607,4560,42168918990,4,1⟩]]
theorem far35_ok:scanChunk naz0 true 43 35 far35=true :=Kq
def far43:List (List Window):=[
 [⟨15,115,2673,4560,43782981388,4,1⟩],
 [⟨15,115,2739,4560,45427836339,4,1⟩],
 [⟨15,115,2805,4560,47103365150,5,1⟩],
 [⟨16,115,2871,4560,48809436941,5,1⟩],
 [⟨16,115,2937,4560,50545909412,5,1⟩],
 [⟨16,115,3003,4560,52312629539,5,1⟩]]
theorem far43_ok:scanChunk naz0 true 49 43 far43=true :=Kq
def far:List (List Window):=(far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage:scans naz0 home far=true:=by
 rw[scans,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin (M:=[]) home91_ok Kq))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok Kq))))))⟩
theorem valid:naz0.Checked:=by
 have h:=coverage
 let W:=naz0
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassedgeTry21_13
def nap4:Trial:=⟨900,27,12,170,[4,3]⟩
namespace PassedgeTry27_12
theorem projection_ok:checkProjection nap4=true :=Kq
def home3:List (List Window):=[
 [⟨5,94,160,3720,832389801,4,1⟩,⟨95,224,3760,8920,2313759032,1,1⟩],
 [⟨4,205,120,8160,1857372666,4,1⟩,⟨206,224,8200,8920,3245076002,1,1⟩],
 [⟨2,212,165,8440,2698478572,4,5⟩,⟨213,224,8480,8920,4190881532,1,1⟩],
 [⟨2,194,231,7720,3187533939,1,5⟩,⟨195,224,7760,8920,5159675936,1,1⟩],
 [⟨3,182,297,7240,3695185095,1,5⟩,⟨183,224,7280,8920,6158374666,1,1⟩],
 [⟨3,173,363,6880,4217982736,1,5⟩,⟨174,224,6920,8920,7193104552,1,1⟩],
 [⟨3,167,429,6640,4775603912,1,5⟩,⟨168,224,6680,8920,8269417296,1,1⟩],
 [⟨4,163,495,6480,5371986818,1,5⟩,⟨164,224,6520,8920,9392359648,1,1⟩]]
theorem home3_ok:scanChunk nap4 false 11 3 home3=true :=Kq
def home11:List (List Window):=[
 [⟨4,159,561,6320,5979253218,1,5⟩,⟨160,224,6360,8920,10566504189,1,1⟩],
 [⟨4,157,627,6240,6648901991,1,5⟩,⟨158,224,6280,8920,11795971070,1,1⟩],
 [⟨5,155,693,6160,7342294553,4,5⟩,⟨156,224,6200,8920,13084450166,1,5⟩],
 [⟨5,155,759,6160,8128262600,4,6⟩,⟨156,224,6200,8920,14435226108,1,6⟩],
 [⟨5,155,825,6160,15989337161,1,1⟩,⟨156,224,6200,8920,17101742809,1,5⟩],
 [⟨6,209,891,8320,21045707512,4,6⟩,⟨210,224,8360,8920,18677080960,1,1⟩],
 [⟨6,209,957,8320,22877515411,4,6⟩,⟨210,224,8360,8920,20324017106,1,1⟩],
 [⟨6,209,1023,8320,24788850967,4,6⟩,⟨210,224,8360,8920,22044678036,1,1⟩]]
theorem home11_ok:scanChunk nap4 false 19 11 home11=true :=Kq
def home19:List (List Window):=[
 [⟨7,210,1089,8360,26870620796,4,7⟩,⟨211,224,8400,8920,23840926220,1,5⟩],
 [⟨7,211,1155,8400,29053430216,4,7⟩,⟨212,224,8440,8920,25714386253,1,5⟩],
 [⟨7,211,1221,8400,31233557245,4,8⟩,⟨212,224,8440,8920,27666469792,1,6⟩],
 [⟨8,213,8480,8480,28612672811,6,8⟩,⟨214,224,8520,8920,29698398721,5,6⟩],
 [⟨8,213,1353,8480,36111501411,4,9⟩,⟨214,224,8520,8920,31811226394,5,6⟩],
 [⟨8,214,1419,8520,38717097090,4,9⟩,⟨215,224,8560,8920,34005856921,6,7⟩],
 [⟨9,215,8560,8560,35145802865,6,10⟩,⟨216,224,8600,8920,36283062530,6,7⟩],
 [⟨9,215,1551,8560,44112773118,4,10⟩,⟨216,224,8600,8920,38643499096,6,8⟩]]
theorem home19_ok:scanChunk nap4 false 27 19 home19=true :=Kq
def home27:List (List Window):=[
 [⟨9,216,1617,8600,47056046248,4,11⟩,⟨217,224,8640,8920,41087719945,6,8⟩],
 [⟨10,217,8640,8640,42510270151,6,11⟩,⟨218,224,8680,8920,43616188084,7,8⟩],
 [⟨10,218,8680,8680,45212834095,6,12⟩,⟨219,224,8720,8920,46229286980,7,9⟩],
 [⟨10,224,1815,8920,61154267734,4,11⟩],
 [⟨11,224,1881,8920,64589856501,5,10⟩],
 [⟨11,224,1947,8920,68129818204,5,10⟩],
 [⟨11,224,2013,8920,71774387804,5,10⟩],
 [⟨12,224,2079,8920,75523744065,5,10⟩]]
theorem home27_ok:scanChunk nap4 false 35 27 home27=true :=Kq
def home35:List (List Window):=[
 [⟨12,224,2145,8920,79378015841,5,10⟩],
 [⟨12,224,2211,8920,83337287604,5,10⟩],
 [⟨13,224,2277,8920,87401604308,5,9⟩],
 [⟨13,224,2343,8920,91570975664,5,9⟩],
 [⟨13,224,8920,8920,81293409466,6,9⟩],
 [⟨14,224,8920,8920,85007884990,6,9⟩],
 [⟨14,224,8920,8920,88811340420,6,9⟩],
 [⟨14,224,8920,8920,92703692773,6,9⟩]]
theorem home35_ok:scanChunk nap4 false 43 35 home35=true :=Kq
def home43:List (List Window):=[
 [⟨15,224,8920,8920,96684841769,6,9⟩],
 [⟨15,224,8920,8920,100754671523,6,9⟩],
 [⟨15,224,8920,8920,104913052049,6,8⟩],
 [⟨16,224,8920,8920,109159840591,6,8⟩],
 [⟨16,224,8920,8920,113494882796,6,8⟩],
 [⟨16,224,8920,8920,117918013758,6,8⟩],
 [⟨17,224,3069,8920,144344538424,6,8⟩],
 [⟨17,224,3135,8920,149766520872,6,8⟩]]
theorem home43_ok:scanChunk nap4 false 51 43 home43=true :=Kq
def home51:List (List Window):=[
 [⟨17,224,3201,8920,159385582785,6,8⟩],
 [⟨18,224,3267,8920,165141882712,6,7⟩],
 [⟨18,224,3333,8920,171003121676,7,7⟩],
 [⟨18,224,3399,8920,176969049485,7,7⟩],
 [⟨19,224,3465,8920,183039408488,7,7⟩],
 [⟨19,224,3531,8920,189213934104,7,7⟩],
 [⟨19,224,3597,8920,195492355297,7,7⟩],
 [⟨20,224,3663,8920,201874395000,7,7⟩]]
theorem home51_ok:scanChunk nap4 false 59 51 home51=true :=Kq
def home59:List (List Window):=[
 [⟨20,224,3729,8920,208359770500,8,7⟩],
 [⟨20,224,3795,8920,214948193772,8,7⟩],
 [⟨21,224,3861,8920,221639371796,8,7⟩],
 [⟨21,224,3927,8920,228433006830,8,7⟩],
 [⟨21,224,3993,8920,235328796660,8,7⟩],
 [⟨22,224,4059,8920,242326434826,9,7⟩],
 [⟨22,224,4125,8920,249425610825,9,7⟩],
 [⟨22,224,4191,8920,256626010293,9,7⟩]]
theorem home59_ok:scanChunk nap4 false 67 59 home59=true :=Kq
def home67:List (List Window):=[
 [⟨23,224,4257,8920,263927315173,9,7⟩],
 [⟨23,224,4323,8920,271329203862,10,7⟩],
 [⟨23,224,4389,8920,278831351348,10,7⟩],
 [⟨24,224,4455,8920,286433429332,10,7⟩],
 [⟨24,224,4521,8920,294135106340,11,7⟩],
 [⟨24,224,4587,8920,301936047819,12,7⟩],
 [⟨25,224,4653,8920,309835916232,12,7⟩],
 [⟨25,224,4719,8920,317834371139,14,7⟩]]
theorem home67_ok:scanChunk nap4 false 75 67 home67=true :=Kq
def home75:List (List Window):=[
 [⟨25,224,4785,8920,325931069270,14,7⟩],
 [⟨26,224,4851,8920,334125664593,14,8⟩],
 [⟨26,224,4917,8920,342417808375,16,8⟩],
 [⟨26,224,8920,8920,297544954733,8,8⟩],
 [⟨27,224,8920,8920,304742702069,8,8⟩],
 [⟨27,224,8920,8920,312022286658,8,8⟩],
 [⟨27,224,8920,8920,319383403974,8,8⟩],
 [⟨28,224,8920,8920,326825747391,8,8⟩]]
theorem home75_ok:scanChunk nap4 false 83 75 home75=true :=Kq
def home83:List (List Window):=[
 [⟨28,224,8920,8920,334349008210,9,8⟩],
 [⟨28,224,8920,8920,341952875687,9,8⟩],
 [⟨29,224,8920,8920,352463812900,7,6⟩],
 [⟨29,224,8920,8920,360287073701,7,6⟩],
 [⟨29,224,8920,8920,368190596586,8,6⟩],
 [⟨30,224,8920,8920,376174060579,8,6⟩],
 [⟨30,224,8920,8920,384237142728,8,6⟩],
 [⟨30,224,8920,8920,392379518110,8,6⟩]]
theorem home83_ok:scanChunk nap4 false 91 83 home83=true :=Kq
def home91:List (List Window):=[
 [⟨31,224,8920,8920,400600859846,8,6⟩],
 [⟨31,224,8920,8920,408900839111,8,6⟩],
 [⟨31,224,8920,8920,417279125140,9,6⟩],
 [⟨32,224,8920,8920,425735385238,9,6⟩],
 [⟨32,224,8920,8920,434269284783,9,7⟩],
 [⟨32,224,8920,8920,442880487230,9,7⟩],
 [⟨33,224,8920,8920,451568654118,10,7⟩]]
theorem home91_ok:scanChunk nap4 false 98 91 home91=true :=Kq
def home:List (List Window):=(home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++[]))))))))))))
def far3:List (List Window):=[
 [⟨1,112,0,0,0,0,0⟩],
 [⟨2,112,0,0,0,0,0⟩],
 [⟨2,112,0,0,0,0,0⟩],
 [⟨2,112,0,0,0,0,0⟩],
 [⟨3,112,0,0,0,0,0⟩],
 [⟨3,112,0,0,0,0,0⟩],
 [⟨3,112,0,0,0,0,0⟩],
 [⟨4,112,0,0,0,0,0⟩]]
theorem far3_ok:scanChunk nap4 true 11 3 far3=true :=Kq
def far11:List (List Window):=[
 [⟨4,112,0,0,0,0,0⟩],
 [⟨4,112,0,0,0,0,0⟩],
 [⟨5,112,0,0,0,0,0⟩],
 [⟨5,112,0,0,0,0,0⟩],
 [⟨5,112,0,0,0,0,0⟩],
 [⟨6,112,0,0,0,0,0⟩],
 [⟨6,112,0,0,0,0,0⟩],
 [⟨6,112,0,0,0,0,0⟩]]
theorem far11_ok:scanChunk nap4 true 19 11 far11=true :=Kq
def far19:List (List Window):=[
 [⟨7,112,0,0,0,0,0⟩],
 [⟨7,112,0,0,0,0,0⟩],
 [⟨7,112,0,0,0,0,0⟩],
 [⟨8,112,0,0,0,0,0⟩],
 [⟨8,112,0,0,0,0,0⟩],
 [⟨8,112,1419,4440,17461389084,1,1⟩],
 [⟨9,112,1485,4440,18480094519,4,1⟩],
 [⟨9,112,1551,4440,19527789595,4,1⟩]]
theorem far19_ok:scanChunk nap4 true 27 19 far19=true :=Kq
def far27:List (List Window):=[
 [⟨9,112,1617,4440,20604790939,4,1⟩],
 [⟨10,112,1683,4440,21711369968,4,1⟩],
 [⟨10,112,1749,4440,22847756246,4,1⟩],
 [⟨10,112,1815,4440,24014140644,4,1⟩],
 [⟨11,112,1881,4440,25210678288,4,1⟩],
 [⟨11,112,1947,4440,26437491304,4,1⟩],
 [⟨11,112,2013,4440,27694671360,4,1⟩],
 [⟨12,112,2079,4440,28982282017,4,1⟩]]
theorem far27_ok:scanChunk nap4 true 35 27 far27=true :=Kq
def far35:List (List Window):=[
 [⟨12,112,2145,4440,30300360895,4,1⟩],
 [⟨12,112,2211,4440,31648921664,4,1⟩],
 [⟨13,112,2277,4440,33027955867,4,1⟩],
 [⟨13,112,2343,4440,34437434594,4,1⟩],
 [⟨13,112,2409,4440,35877310007,4,1⟩],
 [⟨14,112,2475,4440,37347516736,4,1⟩],
 [⟨14,112,2541,4440,38847973149,4,1⟩],
 [⟨14,112,2607,4440,40378582512,4,1⟩]]
theorem far35_ok:scanChunk nap4 true 43 35 far35=true :=Kq
def far43:List (List Window):=[
 [⟨15,112,2673,4440,41939234040,4,1⟩],
 [⟨15,112,2739,4440,43529803857,4,1⟩],
 [⟨15,112,2805,4440,45150155868,4,1⟩],
 [⟨16,112,2871,4440,46800142547,5,1⟩],
 [⟨16,112,2937,4440,48479605655,5,1⟩],
 [⟨16,112,3003,4440,50188376896,5,1⟩]]
theorem far43_ok:scanChunk nap4 true 49 43 far43=true :=Kq
def far:List (List Window):=(far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage:scans nap4 home far=true:=by
 rw[scans,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin (M:=[]) home91_ok Kq))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok Kq))))))⟩
theorem valid:nap4.Checked:=by
 have h:=coverage
 let W:=nap4
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassedgeTry27_12
def boxTry7:Trial:=⟨2360,25,7,74,[14,10,5]⟩
namespace PassboxTry7
theorem projection_ok:checkProjection boxTry7=true :=Kq
def home3:List (List Window):=[
 [⟨15,123,560,4880,1542832318,4,1⟩,⟨124,226,4920,9000,3760919570,1,1⟩],
 [⟨11,226,400,9000,2934890855,4,1⟩],
 [⟨6,132,200,5240,3083731853,4,1⟩,⟨133,226,5280,9000,6768005708,1,1⟩],
 [⟨2,143,231,5680,4332388046,4,1⟩,⟨144,226,5720,9000,8287967717,1,1⟩],
 [⟨3,226,297,9000,6514763372,4,4⟩],
 [⟨3,226,363,9000,7580370725,4,4⟩],
 [⟨3,226,429,9000,8677464595,4,4⟩],
 [⟨4,226,495,9000,9810137640,1,5⟩]]
theorem home3_ok:scanChunk boxTry7 false 11 3 home3=true :=Kq
def home11:List (List Window):=[
 [⟨4,221,561,8800,10845023003,1,5⟩,⟨222,226,8840,9000,16255799871,1,1⟩],
 [⟨4,217,627,8640,11916189320,1,5⟩,⟨218,226,8680,9000,17950385757,1,1⟩],
 [⟨5,214,693,8520,22442137267,1,1⟩,⟨215,226,8560,9000,19686701522,1,1⟩],
 [⟨5,226,759,9000,25310676694,1,1⟩],
 [⟨5,226,825,9000,29836716392,1,1⟩],
 [⟨6,226,891,9000,32217890385,1,1⟩],
 [⟨6,226,957,9000,34662278546,1,1⟩],
 [⟨6,226,1023,9000,37172790830,1,1⟩]]
theorem home11_ok:scanChunk boxTry7 false 19 11 home11=true :=Kq
def home19:List (List Window):=[
 [⟨7,226,1089,9000,39752148795,1,1⟩],
 [⟨7,226,1155,9000,42402891317,1,1⟩],
 [⟨7,226,1221,9000,45127380962,1,1⟩],
 [⟨8,226,1287,9000,47927810930,1,1⟩],
 [⟨8,226,1353,9000,50806212413,1,1⟩],
 [⟨8,226,1419,9000,53764462256,4,1⟩],
 [⟨9,226,1485,9000,56804290793,4,1⟩],
 [⟨9,226,1551,9000,59927289743,4,1⟩]]
theorem home19_ok:scanChunk boxTry7 false 27 19 home19=true :=Kq
def home27:List (List Window):=[
 [⟨9,226,1617,9000,63134920080,4,1⟩],
 [⟨10,226,1683,9000,66428519789,4,1⟩],
 [⟨10,226,1749,9000,69809311437,4,1⟩],
 [⟨10,226,1815,9000,78460464483,4,1⟩],
 [⟨11,226,1881,9000,82213873597,4,1⟩],
 [⟨11,226,1947,9000,86059915882,4,1⟩],
 [⟨11,226,2013,9000,89999517907,4,1⟩],
 [⟨12,226,2079,9000,94033520526,4,1⟩]]
theorem home27_ok:scanChunk boxTry7 false 35 27 home27=true :=Kq
def home35:List (List Window):=[
 [⟨12,226,2145,9000,98162684567,4,1⟩],
 [⟨12,226,2211,9000,102387696207,4,1⟩],
 [⟨13,226,2277,9000,106709172057,4,1⟩],
 [⟨13,226,2343,9000,111127663938,4,1⟩],
 [⟨13,226,2409,9000,115643663364,4,1⟩],
 [⟨14,226,2475,9000,120257605745,4,1⟩],
 [⟨14,226,2541,9000,124969874310,4,1⟩],
 [⟨14,226,2607,9000,129780803764,4,1⟩]]
theorem home35_ok:scanChunk boxTry7 false 43 35 home35=true :=Kq
def home43:List (List Window):=[
 [⟨15,226,2673,9000,134690683698,4,1⟩],
 [⟨15,226,2739,9000,139699761759,4,1⟩],
 [⟨15,226,2805,9000,144808246591,4,1⟩],
 [⟨16,226,2871,9000,150016310569,4,1⟩],
 [⟨16,226,2937,9000,155324092329,4,1⟩],
 [⟨16,226,3003,9000,160731699115,4,1⟩],
 [⟨17,226,3069,9000,166239208949,4,1⟩],
 [⟨17,226,3135,9000,171846672641,4,1⟩]]
theorem home43_ok:scanChunk boxTry7 false 51 43 home43=true :=Kq
def home51:List (List Window):=[
 [⟨17,226,3201,9000,182972987521,4,1⟩],
 [⟨18,226,3267,9000,188921166044,4,1⟩],
 [⟨18,226,3333,9000,194971204949,4,1⟩],
 [⟨18,226,3399,9000,201123077680,4,1⟩],
 [⟨19,226,3465,9000,207376737317,5,1⟩],
 [⟨19,226,3531,9000,213732117883,5,1⟩],
 [⟨19,226,3597,9000,220189135558,5,1⟩],
 [⟨20,226,3663,9000,226747689795,5,1⟩]]
theorem home51_ok:scanChunk boxTry7 false 59 51 home51=true :=Kq
def home59:List (List Window):=[
 [⟨20,226,3729,9000,233407664364,5,1⟩],
 [⟨20,226,3795,9000,240168928303,5,1⟩],
 [⟨21,226,3861,9000,247031336816,5,1⟩],
 [⟨21,226,3927,9000,253994732089,5,1⟩],
 [⟨21,226,3993,9000,261058944052,5,1⟩],
 [⟨22,226,4059,9000,268223791086,5,1⟩],
 [⟨22,226,4125,9000,275489080678,5,1⟩],
 [⟨22,226,4191,9000,282854610020,5,1⟩]]
theorem home59_ok:scanChunk boxTry7 false 67 59 home59=true :=Kq
def home67:List (List Window):=[
 [⟨23,226,4257,9000,290320166573,5,1⟩],
 [⟨23,226,4323,9000,297885528586,5,1⟩],
 [⟨23,226,4389,9000,305550465578,5,1⟩],
 [⟨24,226,4455,9000,313314738784,5,1⟩],
 [⟨24,226,4521,9000,321178101567,5,1⟩],
 [⟨24,226,4587,9000,329140299805,5,1⟩],
 [⟨25,226,4653,9000,337201072244,6,1⟩],
 [⟨25,226,4719,9000,345360150834,6,1⟩]]
theorem home67_ok:scanChunk boxTry7 false 75 67 home67=true :=Kq
def home75:List (List Window):=[
 [⟨25,226,4785,9000,353617261029,6,1⟩],
 [⟨26,226,4851,9000,361972122079,6,1⟩],
 [⟨26,226,4917,9000,370424447288,6,1⟩],
 [⟨26,226,4983,9000,378973944267,6,1⟩],
 [⟨27,226,5049,9000,387620315158,6,1⟩],
 [⟨27,226,5115,9000,396363256845,6,1⟩],
 [⟨27,226,5181,9000,405202461159,6,1⟩],
 [⟨28,226,5247,9000,414137615053,6,1⟩]]
theorem home75_ok:scanChunk boxTry7 false 83 75 home75=true :=Kq
def home83:List (List Window):=[
 [⟨28,226,5313,9000,423168400778,6,1⟩],
 [⟨28,226,5379,9000,432294496040,6,1⟩],
 [⟨29,226,5445,9000,445385871064,6,1⟩],
 [⟨29,226,5511,9000,454773800286,6,1⟩],
 [⟨29,226,5577,9000,464256737727,6,1⟩],
 [⟨30,226,5643,9000,473834342660,6,1⟩],
 [⟨30,226,5709,9000,483506270387,6,1⟩],
 [⟨30,226,5775,9000,493272172345,6,1⟩]]
theorem home83_ok:scanChunk boxTry7 false 91 83 home83=true :=Kq
def home91:List (List Window):=[
 [⟨31,226,5841,9000,503131696204,6,1⟩],
 [⟨31,226,5907,9000,513084485955,7,1⟩],
 [⟨31,226,5973,9000,523130182001,7,1⟩],
 [⟨32,226,6039,9000,533268421233,7,1⟩],
 [⟨32,226,6105,9000,543498837102,7,1⟩],
 [⟨32,226,6171,9000,553821059690,7,1⟩],
 [⟨33,226,6237,9000,564234715773,7,1⟩],
 [⟨33,226,6303,9000,574739428879,7,1⟩]]
theorem home91_ok:scanChunk boxTry7 false 99 91 home91=true :=Kq
def home99:List (List Window):=[
 [⟨33,226,6369,9000,513150776739,12,7⟩],
 [⟨34,226,6435,9000,522641712832,14,7⟩],
 [⟨34,226,6501,9000,532212829466,14,7⟩],
 [⟨34,226,6567,9000,541863773466,14,8⟩]]
theorem nob1:scanChunk boxTry7 false 103 99 home99=true :=Kq
def home:List (List Window):=(home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++(home99++[])))))))))))))
def far3:List (List Window):=[
 [⟨1,113,0,0,0,0,0⟩],
 [⟨2,113,0,0,0,0,0⟩],
 [⟨2,113,0,0,0,0,0⟩],
 [⟨2,113,0,0,0,0,0⟩],
 [⟨3,113,0,0,0,0,0⟩],
 [⟨3,113,0,0,0,0,0⟩],
 [⟨3,113,0,0,0,0,0⟩],
 [⟨4,113,0,0,0,0,0⟩]]
theorem far3_ok:scanChunk boxTry7 true 11 3 far3=true :=Kq
def far11:List (List Window):=[
 [⟨4,113,0,0,0,0,0⟩],
 [⟨4,113,0,0,0,0,0⟩],
 [⟨5,113,0,0,0,0,0⟩],
 [⟨5,113,0,0,0,0,0⟩],
 [⟨5,113,0,0,0,0,0⟩],
 [⟨6,113,0,0,0,0,0⟩],
 [⟨6,113,0,0,0,0,0⟩],
 [⟨6,113,0,0,0,0,0⟩]]
theorem far11_ok:scanChunk boxTry7 true 19 11 far11=true :=Kq
def far19:List (List Window):=[
 [⟨7,113,0,0,0,0,0⟩],
 [⟨7,113,0,0,0,0,0⟩],
 [⟨7,113,0,0,0,0,0⟩],
 [⟨8,113,0,0,0,0,0⟩],
 [⟨8,113,0,0,0,0,0⟩],
 [⟨8,113,0,0,0,0,0⟩],
 [⟨9,113,0,0,0,0,0⟩],
 [⟨9,113,0,0,0,0,0⟩]]
theorem far19_ok:scanChunk boxTry7 true 27 19 far19=true :=Kq
def far27:List (List Window):=[
 [⟨9,113,0,0,0,0,0⟩],
 [⟨10,113,0,0,0,0,0⟩],
 [⟨10,113,0,0,0,0,0⟩],
 [⟨10,113,0,0,0,0,0⟩],
 [⟨11,113,0,0,0,0,0⟩],
 [⟨11,113,0,0,0,0,0⟩],
 [⟨11,113,0,0,0,0,0⟩],
 [⟨12,113,0,0,0,0,0⟩]]
theorem far27_ok:scanChunk boxTry7 true 35 27 far27=true :=Kq
def far35:List (List Window):=[
 [⟨12,113,0,0,0,0,0⟩],
 [⟨12,113,0,0,0,0,0⟩],
 [⟨13,113,0,0,0,0,0⟩],
 [⟨13,113,0,0,0,0,0⟩],
 [⟨13,113,2409,4480,47021393358,1,1⟩],
 [⟨14,113,2475,4480,48674558855,1,1⟩],
 [⟨14,113,2541,4480,50354299670,1,1⟩],
 [⟨14,113,2607,4480,52060686520,1,1⟩]]
theorem far35_ok:scanChunk boxTry7 true 43 35 far35=true :=Kq
def far43:List (List Window):=[
 [⟨15,113,2673,4480,53793771653,1,1⟩],
 [⟨15,113,2739,4480,55553589639,1,1⟩],
 [⟨15,113,2805,4480,57340158128,1,1⟩],
 [⟨16,113,2871,4480,59153478570,1,1⟩],
 [⟨16,113,2937,4480,60993536909,1,1⟩],
 [⟨16,113,3003,4480,62860304240,1,1⟩],
 [⟨17,113,3069,4480,64753737430,1,1⟩],
 [⟨17,113,3135,4480,66673779719,1,1⟩]]
theorem far43_ok:scanChunk boxTry7 true 51 43 far43=true :=Kq
def far51:List (List Window):=[
 [⟨17,113,3201,4480,68620361278,1,1⟩]]
theorem nl2D:scanChunk boxTry7 true 52 51 far51=true :=Kq
def far:List (List Window):=(far3++(far11++(far19++(far27++(far35++(far43++(far51++[])))))))
theorem coverage:scans boxTry7 home far=true:=by
 rw[scans,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin home91_ok (scanJoin (M:=[]) nob1 Kq)))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin far43_ok (scanJoin (M:=[]) nl2D Kq)))))))⟩
theorem valid:boxTry7.Checked:=by
 have h:=coverage
 let W:=boxTry7
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassboxTry7
def nax8:Trial:=⟨1600,8,12,105,[7,3]⟩
namespace PassboxTry12
theorem projection_ok:checkProjection nax8=true :=Kq
def home3:List (List Window):=[
 [⟨8,57,280,2240,861314103,4,1⟩,⟨58,229,2280,9120,3117909626,1,1⟩,⟨230,243,9160,9680,3212260203,1,1⟩],
 [⟨4,97,120,3840,1690368455,4,1⟩,⟨98,229,3880,9120,4365295248,1,1⟩,⟨230,243,9160,9680,4497892278,1,1⟩],
 [⟨2,150,165,5960,2989938453,4,1⟩,⟨151,229,6000,9120,5622125220,1,1⟩,⟨230,243,9160,9680,5794080693,1,1⟩],
 [⟨2,243,231,9680,4714142499,4,4⟩],
 [⟨3,243,297,9680,5632119850,4,4⟩],
 [⟨3,240,363,9560,6541374853,4,5⟩,⟨241,243,9600,9680,9821914669,1,1⟩],
 [⟨3,231,429,9200,7369131284,4,5⟩,⟨232,243,9240,9680,11230273468,1,1⟩],
 [⟨4,224,495,8920,8228634668,4,5⟩,⟨225,229,8960,9120,12277073147,1,1⟩,⟨230,243,9160,9680,12679908226,1,1⟩]]
theorem home3_ok:scanChunk nax8 false 11 3 home3=true :=Kq
def home11:List (List Window):=[
 [⟨4,218,561,8680,9112617042,4,5⟩,⟨219,229,8720,9120,13716637898,1,1⟩,⟨230,243,9160,9680,14175327414,1,1⟩],
 [⟨4,214,627,8520,10057799714,4,5⟩,⟨215,229,8560,9120,15202157930,1,1⟩,⟨230,243,9160,9680,15720722484,1,1⟩],
 [⟨5,211,693,8400,11053716381,4,5⟩,⟨212,229,8440,9120,16737242546,1,1⟩,⟨230,243,9160,9680,17319977936,1,1⟩],
 [⟨5,209,759,8320,20413160979,1,1⟩,⟨210,229,8360,9120,18325233685,1,1⟩,⟨230,243,9160,9680,18976679984,1,1⟩],
 [⟨5,229,825,9120,25513618509,4,1⟩,⟨230,243,9160,9680,20694126062,1,1⟩],
 [⟨6,229,891,9120,27660569145,4,1⟩,⟨230,243,9160,9680,22475335927,1,1⟩],
 [⟨6,229,957,9120,29881102113,4,1⟩,⟨230,243,9160,9680,24323064352,1,1⟩],
 [⟨6,229,1023,9120,32178161800,4,1⟩,⟨230,243,9160,9680,26239815159,1,1⟩]]
theorem home11_ok:scanChunk nax8 false 19 11 home11=true :=Kq
def home19:List (List Window):=[
 [⟨7,229,1089,9120,34554440182,4,1⟩,⟨230,243,9160,9680,28227856194,1,1⟩],
 [⟨7,229,1155,9120,37012390710,4,1⟩,⟨230,243,9160,9680,30289234845,1,1⟩],
 [⟨7,229,1221,9120,39554242708,4,1⟩,⟨230,243,9160,9680,32425793738,1,1⟩],
 [⟨8,229,1287,9120,42182015972,4,1⟩,⟨230,243,9160,9680,34639186295,1,1⟩],
 [⟨8,229,1353,9120,44897535313,4,1⟩,⟨230,243,9160,9680,36930891888,1,1⟩],
 [⟨8,229,1419,9120,47702444828,4,1⟩,⟨230,243,9160,9680,39302230410,1,1⟩],
 [⟨9,229,1485,9120,50598221702,4,1⟩,⟨230,243,9160,9680,41754376111,1,1⟩],
 [⟨9,229,1551,9120,53586189442,4,1⟩,⟨230,243,9160,9680,44288370605,1,1⟩]]
theorem home19_ok:scanChunk nax8 false 27 19 home19=true :=Kq
def home27:List (List Window):=[
 [⟨9,229,1617,9120,56667530425,4,1⟩,⟨230,243,9160,9680,46905135012,1,1⟩],
 [⟨10,229,1683,9120,59843297716,4,1⟩,⟨230,243,9160,9680,49605481192,1,1⟩],
 [⟨10,229,1749,9120,63114426118,4,1⟩,⟨230,243,9160,9680,52390122093,1,1⟩],
 [⟨10,229,1815,9120,70885196053,4,1⟩,⟨230,243,9160,9680,55259681228,1,1⟩],
 [⟨11,229,1881,9120,74525284689,4,1⟩,⟨230,243,9160,9680,58214701319,1,1⟩],
 [⟨11,229,1947,9120,78265977059,4,1⟩,⟨230,243,9160,9680,61255652154,1,1⟩],
 [⟨11,229,2013,9120,82107919116,4,1⟩,⟨230,243,9160,9680,64382937700,1,1⟩],
 [⟨12,229,2079,9120,86051676556,4,1⟩,⟨230,243,9160,9680,67596902548,1,1⟩]]
theorem home27_ok:scanChunk nax8 false 35 27 home27=true :=Kq
def home35:List (List Window):=[
 [⟨12,229,2145,9120,90097741731,5,1⟩,⟨230,243,9160,9680,70897837707,1,1⟩],
 [⟨12,229,2211,9120,94246539995,5,1⟩,⟨230,243,9160,9680,74285985836,1,5⟩],
 [⟨13,229,2277,9120,98498435502,5,1⟩,⟨230,243,9160,9680,77761545948,1,5⟩],
 [⟨13,229,2343,9120,102853736512,5,1⟩,⟨230,243,9160,9680,81324677628,1,5⟩],
 [⟨13,229,2409,9120,107312700220,5,1⟩,⟨230,243,9160,9680,84975504831,1,5⟩],
 [⟨14,229,9120,9120,94889747011,1,1⟩,⟨230,243,9160,9680,88714119282,1,5⟩],
 [⟨14,229,9120,9120,98848064345,1,1⟩,⟨230,243,9160,9680,92540583527,1,5⟩],
 [⟨14,229,9120,9120,102894735788,1,1⟩,⟨230,243,9160,9680,96454933675,1,5⟩]]
theorem home35_ok:scanChunk nax8 false 43 35 home35=true :=Kq
def home43:List (List Window):=[
 [⟨15,229,9120,9120,107029840363,1,1⟩,⟨230,243,9160,9680,100457181851,1,6⟩],
 [⟨15,229,9120,9120,111253429362,1,1⟩,⟨230,243,9160,9680,104547318395,5,6⟩],
 [⟨15,229,9120,9120,115565528664,1,1⟩,⟨230,243,9160,9680,108725313841,5,6⟩],
 [⟨16,229,9120,9120,119966140832,1,1⟩,⟨230,243,9160,9680,112991120687,5,6⟩],
 [⟨16,229,9120,9120,124455247026,1,1⟩,⟨230,243,9160,9680,117344674989,5,6⟩],
 [⟨16,229,9120,9120,129032808730,1,1⟩,⟨230,243,9160,9680,121785897788,5,6⟩],
 [⟨17,229,9120,9120,133698769329,1,1⟩,⟨230,243,9160,9680,126314696392,5,6⟩],
 [⟨17,229,9120,9120,138453055534,1,1⟩,⟨230,243,9160,9680,130930965535,5,6⟩]]
theorem home43_ok:scanChunk nax8 false 51 43 home43=true :=Kq
def home51:List (List Window):=[
 [⟨17,229,9120,9120,147384694032,1,1⟩,⟨230,243,9160,9680,135634588416,5,6⟩],
 [⟨18,229,9120,9120,152430669918,1,1⟩,⟨230,243,9160,9680,140425437628,5,6⟩],
 [⟨18,229,9120,9120,157566456144,1,1⟩,⟨230,243,9160,9680,145303376008,6,6⟩],
 [⟨18,229,9120,9120,162791930922,1,1⟩,⟨230,243,9160,9680,150268257391,6,6⟩],
 [⟨19,229,9120,9120,168106960397,1,1⟩,⟨230,243,9160,9680,155319927298,6,6⟩],
 [⟨19,229,9120,9120,173511399502,1,1⟩,⟨230,243,9160,9680,160458223556,6,6⟩],
 [⟨19,229,9120,9120,179005092740,1,1⟩,⟨230,243,9160,9680,165682976853,6,6⟩],
 [⟨20,229,9120,9120,184587874894,1,1⟩,⟨230,243,9160,9680,170994011246,6,6⟩]]
theorem home51_ok:scanChunk nax8 false 59 51 home51=true :=Kq
def home59:List (List Window):=[
 [⟨20,229,9120,9120,190259571681,1,1⟩,⟨230,243,9160,9680,176391144620,6,6⟩],
 [⟨20,229,9120,9120,196020000342,1,1⟩,⟨230,243,9160,9680,181874189099,6,6⟩],
 [⟨21,229,9120,9120,201868970185,1,1⟩,⟨230,243,9160,9680,187442951424,6,6⟩],
 [⟨21,229,9120,9120,207806283080,1,1⟩,⟨230,243,9160,9680,193097233293,6,6⟩],
 [⟨21,229,9120,9120,213831733913,1,1⟩,⟨230,243,9160,9680,198836831668,6,7⟩],
 [⟨22,229,4059,9120,259316503779,7,1⟩,⟨230,243,9160,9680,204661539061,6,7⟩],
 [⟨22,229,9120,9120,226146196465,1,1⟩,⟨230,243,9160,9680,210571143781,6,7⟩],
 [⟨22,229,9120,9120,232434766588,1,1⟩,⟨230,243,9160,9680,216565430177,6,7⟩]]
theorem home59_ok:scanChunk nax8 false 67 59 home59=true :=Kq
def home67:List (List Window):=[
 [⟨23,229,9120,9120,238810592125,5,1⟩,⟨230,243,9160,9680,222644178838,6,7⟩],
 [⟨23,229,9120,9120,245273438595,5,1⟩,⟨230,243,9160,9680,228807166794,6,7⟩],
 [⟨23,229,9120,9120,251823066554,5,1⟩,⟨230,243,9160,9680,235054167688,6,7⟩],
 [⟨24,229,9120,9120,258459231834,5,1⟩,⟨230,243,9160,9680,241384951936,6,7⟩],
 [⟨24,229,9120,9120,265181685774,6,1⟩,⟨230,243,9160,9680,247799286872,7,7⟩],
 [⟨24,229,9120,9120,271990175422,6,1⟩,⟨230,243,9160,9680,254296936884,7,7⟩],
 [⟨25,229,9120,9120,278884443730,6,1⟩,⟨230,243,9160,9680,260877663534,7,7⟩],
 [⟨25,229,9120,9120,285864229722,6,1⟩,⟨230,243,9160,9680,267541225670,7,7⟩]]
theorem home67_ok:scanChunk nax8 false 75 67 home67=true :=Kq
def home75:List (List Window):=[
 [⟨25,229,9120,9120,292929268661,6,1⟩,⟨230,243,9160,9680,274287379526,7,7⟩],
 [⟨26,229,9120,9120,300079292196,6,1⟩,⟨230,243,9160,9680,281115878818,7,8⟩],
 [⟨26,229,9120,9120,307314028494,6,1⟩,⟨230,243,9160,9680,288026474824,7,8⟩],
 [⟨26,229,9120,9120,314633202368,6,1⟩,⟨230,243,9160,9680,295018916468,7,8⟩],
 [⟨27,229,9120,9120,322036535391,6,1⟩,⟨230,243,9160,9680,302092950388,7,8⟩],
 [⟨27,229,9120,9120,329523746004,6,1⟩,⟨230,243,9160,9680,309248321001,7,8⟩],
 [⟨27,229,9120,9120,337094549612,7,1⟩,⟨230,243,9160,9680,316484770563,8,8⟩],
 [⟨28,229,9120,9120,344748658671,7,1⟩,⟨230,243,9160,9680,323802039225,8,8⟩]]
theorem home75_ok:scanChunk nax8 false 83 75 home75=true :=Kq
def home83:List (List Window):=[
 [⟨28,229,9120,9120,352485782779,7,6⟩,⟨230,243,9160,9680,331199865080,8,8⟩],
 [⟨28,229,9120,9120,360305628744,7,6⟩,⟨230,243,9160,9680,338677984214,8,9⟩],
 [⟨29,229,9120,9120,371307212460,6,1⟩,⟨230,243,9160,9680,346236130743,8,9⟩],
 [⟨29,229,9120,9120,379352846309,6,1⟩,⟨230,243,9160,9680,353874036852,8,9⟩],
 [⟨29,229,9120,9120,387480916093,7,1⟩,⟨230,243,9160,9680,361591432834,8,9⟩],
 [⟨30,229,9120,9120,395691116265,7,1⟩,⟨230,243,9160,9680,369388047117,9,9⟩],
 [⟨30,229,9120,9120,403983138751,7,1⟩,⟨230,243,9160,9680,377263606296,9,10⟩],
 [⟨30,229,9120,9120,412356672999,7,1⟩,⟨230,243,9160,9680,385217835160,9,10⟩]]
theorem home83_ok:scanChunk nax8 false 91 83 home83=true :=Kq
def home91:List (List Window):=[
 [⟨31,229,9120,9120,420811406019,7,1⟩,⟨230,243,9160,9680,393250456716,9,10⟩],
 [⟨31,229,9120,9120,429347022431,7,1⟩,⟨230,243,9160,9680,401361192209,10,10⟩],
 [⟨31,229,9120,9120,437963204494,8,1⟩,⟨230,243,9160,9680,409549761145,10,11⟩],
 [⟨32,229,9120,9120,446659632145,8,1⟩,⟨230,243,9160,9680,417815881308,10,11⟩],
 [⟨32,229,9120,9120,455435983028,8,1⟩,⟨230,243,9160,9680,426159268777,11,12⟩],
 [⟨32,229,9120,9120,464291932525,8,1⟩,⟨230,243,9160,9680,434579637941,11,12⟩],
 [⟨33,229,9120,9120,473227153778,9,1⟩,⟨230,243,9160,9680,443076701510,12,14⟩]]
theorem home91_ok:scanChunk nax8 false 98 91 home91=true :=Kq
def home:List (List Window):=(home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++[]))))))))))))
def far3:List (List Window):=[
 [⟨1,121,0,0,0,0,0⟩],
 [⟨2,121,0,0,0,0,0⟩],
 [⟨2,121,0,0,0,0,0⟩],
 [⟨2,121,0,0,0,0,0⟩],
 [⟨3,121,0,0,0,0,0⟩],
 [⟨3,121,0,0,0,0,0⟩],
 [⟨3,121,0,0,0,0,0⟩],
 [⟨4,121,0,0,0,0,0⟩]]
theorem far3_ok:scanChunk nax8 true 11 3 far3=true :=Kq
def far11:List (List Window):=[
 [⟨4,121,0,0,0,0,0⟩],
 [⟨4,121,0,0,0,0,0⟩],
 [⟨5,121,0,0,0,0,0⟩],
 [⟨5,121,0,0,0,0,0⟩],
 [⟨5,121,0,0,0,0,0⟩],
 [⟨6,121,0,0,0,0,0⟩],
 [⟨6,121,0,0,0,0,0⟩],
 [⟨6,121,0,0,0,0,0⟩]]
theorem far11_ok:scanChunk nax8 true 19 11 far11=true :=Kq
def far19:List (List Window):=[
 [⟨7,121,0,0,0,0,0⟩],
 [⟨7,121,0,0,0,0,0⟩],
 [⟨7,121,0,0,0,0,0⟩],
 [⟨8,121,0,0,0,0,0⟩],
 [⟨8,121,0,0,0,0,0⟩],
 [⟨8,121,0,0,0,0,0⟩],
 [⟨9,121,0,0,0,0,0⟩],
 [⟨9,121,0,0,0,0,0⟩]]
theorem far19_ok:scanChunk nax8 true 27 19 far19=true :=Kq
def far27:List (List Window):=[
 [⟨9,121,0,0,0,0,0⟩],
 [⟨10,121,0,0,0,0,0⟩],
 [⟨10,121,0,0,0,0,0⟩],
 [⟨10,121,0,0,0,0,0⟩],
 [⟨11,121,1881,4800,31656112508,4,1⟩],
 [⟨11,121,1947,4800,33075392921,4,1⟩],
 [⟨11,121,2013,4800,34525186545,4,1⟩],
 [⟨12,121,2079,4800,36005705798,4,1⟩]]
theorem far27_ok:scanChunk nax8 true 35 27 far27=true :=Kq
def far35:List (List Window):=[
 [⟨12,121,2145,4800,37517133265,4,1⟩],
 [⟨12,121,2211,4800,39059623405,4,1⟩],
 [⟨13,121,2277,4800,40633304180,4,1⟩],
 [⟨13,121,2343,4800,42238278587,4,1⟩],
 [⟨13,121,2409,4800,43874626118,4,1⟩],
 [⟨14,121,2475,4800,45542404134,4,1⟩],
 [⟨14,121,2541,4800,47241649153,4,1⟩],
 [⟨14,121,2607,4800,48972378066,4,1⟩]]
theorem far35_ok:scanChunk nax8 true 43 35 far35=true :=Kq
def far43:List (List Window):=[
 [⟨15,121,2673,4800,50734589279,4,1⟩],
 [⟨15,121,2739,4800,52528263773,4,1⟩],
 [⟨15,121,2805,4800,54353366106,4,1⟩],
 [⟨16,121,2871,4800,56209845342,4,1⟩],
 [⟨16,121,2937,4800,58097635917,4,1⟩],
 [⟨16,121,3003,4800,60016658451,4,1⟩]]
theorem far43_ok:scanChunk nax8 true 49 43 far43=true :=Kq
def far:List (List Window):=(far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage:scans nax8 home far=true:=by
 rw[scans,Bool.and_eq_true,Bool.and_eq_true]
 exact⟨⟨by decide+kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin (M:=[]) home91_ok Kq))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok Kq))))))⟩
theorem valid:nax8.Checked:=by
 have h:=coverage
 let W:=nax8
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassboxTry12
theorem nc5I{b u:ℕ}(h:possible naA4 b u):graphI b u (naA4.price u) true:=
 of_decide_eq_true (limits_sound (by decide+kernel:limits naA4 (fun e v=>decide (graphI e v (naA4.price v) true))=true) h)
theorem na9x{b u:ℕ}(h:possible nap3 b u):graphI b u (nap3.price u) true:=
 of_decide_eq_true (limits_sound (by decide+kernel:limits nap3 (fun e v=>decide (graphI e v (nap3.price v) true))=true) h)
theorem nca1{b u:ℕ}(h:possible naz0 b u):graphI b u (naz0.price u) true:=
 of_decide_eq_true (limits_sound (by decide+kernel:limits naz0 (fun e v=>decide (graphI e v (naz0.price v) true))=true) h)
theorem nc5J{b u:ℕ}(h:possible nap4 b u):graphI b u (nap4.price u) true:=
 of_decide_eq_true (limits_sound (by decide+kernel:limits nap4 (fun e v=>decide (graphI e v (nap4.price v) true))=true) h)
theorem ngt6{b u:ℕ}(h:possible nax8 b u):graphI b u (nax8.price u) true:=
 of_decide_eq_true (limits_sound (by decide+kernel:limits nax8 (fun e v=>decide (graphI e v (nax8.price v) true))=true) h)
theorem box_small_7{b u:ℕ}(h:possible boxTry7 b u):
  graphI b u (boxTry7.price u) true ∨
  (u≤4∧b≤14) ∨
  (u=5∧2≤b∧b≤5∧graphI b 5 35440816522143250 true):=
 of_decide_eq_true (limits_sound (by decide+kernel:
  limits boxTry7 (fun e v=>decide (graphI e v (boxTry7.price v) true ∨
   (v≤4∧e≤14) ∨
   (v=5∧2≤e∧e≤5∧graphI e 5 35440816522143250 true)))=true) h)
end Aster71.Tests
namespace Aster71.Swell
def edgeCore(b u:ℕ):=u=12∧(b=27∨b=28)
end Aster71.Swell
end
end
section
set_option linter.all false
set_option Elab.async false

/-!
A filtration for the implicit derivative graph. It lives in the original
polynomial ring, so every equality here also holds on non-invariant curves.

Write L for the shift through order three, D for the separant, A for L R
and S for the last partial of D. Read a piece with first index e after
division by D^e. The generators A/D and S*A/D have vertical costs 2 and 1.
The latter consumes a full unit of both base degrees. These two constraints
force a triangular upper half in the sequence of coefficient spaces.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.PoleLow18
open Finset MvPolynomial Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable {E : Type} [Field E] {d : Derivation ℤ E E}

/-- The fourth derivative is computed as minus the numerator over the denominator. -/
structure Driver (E : Type) [Field E] where
  den : Poly E
  top : Derivation ℤ E E → Poly E

variable {R : Driver E} {F G : Poly E} {a w i j e o t h h' g g' k k' : ℕ}

abbrev shift3 (d : Derivation ℤ E E) := dr d (1 : Poly E) (after 3)
abbrev sep (R : Driver E) := R.den
abbrev num (d : Derivation ℤ E E) (R : Driver E) := R.top d
abbrev last (R : Driver E) := pderiv 3 (sep R)
def field (d : Derivation ℤ E E) (R : Driver E) (j : J) :=
  sep R * after 3 j - if j = 3 then num d R else 0
abbrev vel (d : Derivation ℤ E E) (R : Driver E) := dr d (sep R) (field d R)
def mover (d : Derivation ℤ E E) (R : Driver E) : Motion E J where
  D := sep R * sep R
  R := vel d R (sep R) + vel d R (sep R)
  v := fun j => sep R * field d R j
  value := 0
abbrev deriv (d : Derivation ℤ E E) (R : Driver E) := (mover d R).differential d

def implicitDriver (P : Poly E) : Driver E := ⟨pderiv 3 P, fun d => shift3 d P⟩

theorem implicit_mover (d : Derivation ℤ E E) (P : Poly E) :
    mover d (implicitDriver P) = scalarMotion d P := by
  have he : field d (implicitDriver P) = Implicit.W d (after 3) P 3 := by
    funext i
    by_cases h : i=3 <;> simp [field,implicitDriver,Implicit.W,h,num,sep,shift3]
  simp only [mover,vel,he,scalarMotion,Implicit.motion,Implicit.delta]
  rfl

/-- e is the denominator exponent. The next three indices bound the
vertical cost, ordinary degree and derivative index, respectively. -/
inductive Piece (d : Derivation ℤ E E) (R : Driver E) (a w : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Poly E → Prop
  | base {o t : ℕ} {P : Poly E} (ho : WeightCap (fun _ => 1) o P)
      (ht : WeightCap Fin.val t P) : Piece d R a w 0 0 o t P
  | unitD : Piece d R a w 1 0 0 0 (sep R)
  | slotW : Piece d R a w 1 2 1 4 (num d R)
  | slotV : Piece d R a w 1 1 a w (last R * num d R)
  | zero {e h g k : ℕ} : Piece d R a w e h g k 0
  | sub {e h g k : ℕ} {P Q : Poly E} (hp : Piece d R a w e h g k P)
      (hq : Piece d R a w e h g k Q) : Piece d R a w e h g k (P-Q)
  | mul {e h g k i j o t : ℕ} {P Q : Poly E} (hp : Piece d R a w e h g k P)
      (hq : Piece d R a w i j o t Q) : Piece d R a w (e+i) (h+j) (g+o) (k+t) (P*Q)
  | mono {e h g k i o t : ℕ} {P : Poly E} (hp : Piece d R a w e h g k P)
      (hh : h ≤ i) (hg : g ≤ o) (hk : k ≤ t) : Piece d R a w e i o t P

namespace Piece
theorem fit (hp : Piece d R a w e h g k F) (he : e = i) (hh : h ≤ h') (hg : g ≤ g')
    (hk : k ≤ k') : Piece d R a w i h' g' k' F := he ▸ hp.mono hh hg hk

theorem add (hp : Piece d R a w e h g k F) (hq : Piece d R a w e h g k G) :
    Piece d R a w e h g k (F+G) := by
  simpa only [zero_sub, sub_neg_eq_add] using hp.sub (zero.sub hq)

theorem scal (hp : Piece d R a w e h g k F) (c : E) :
    Piece d R a w e h g k (C c * F) := by
  simpa only [Nat.zero_add] using
    (Piece.base (d:=d) (R:=R) (a:=a) (w:=w) (WeightCap.const c) (WeightCap.const c)).mul hp

theorem sum {ι : Type} {s : Finset ι} {f : ι → Poly E}
    (hf : ∀ i ∈ s, Piece d R a w e h g k (f i)) :
    Piece d R a w e h g k (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Piece d R a w e h g k 0)
  | @insert x s hx ih =>
    rw [sum_insert hx]
    exact (hf x (mem_insert_self ..)).add (ih fun y hy => hf y (mem_insert_of_mem hy))

end Piece

/-- a = floor(s/2), w = ceil(v/2) are sufficient. -/
structure Data (R : Driver E) (a w : ℕ) : Prop where
  ha : 1 ≤ a
  hw : 4 ≤ w
  sep_bounds : WeightCap (fun _ => 1) a (sep R) ∧ WeightCap Fin.val (w-1) (sep R)
  num_bounds : ∀ d, WeightCap (fun _ => 1) (a+1) (num d R) ∧ WeightCap Fin.val (w+3) (num d R)

theorem from_law {P : Poly E} {b u s v : ℕ} (hr : Law P 3 b u) (hb : 2*(b-1) ≤ s)
    (hu : 2*(u-3)+1 ≤ v) (hs : 161 ≤ s) (hv : 161 ≤ v) :
    Data (implicitDriver P) (s/2) ((v+1)/2) := by
  have ho : WeightCap (fun _ => 1) (s/2+1) P :=
    WeightCap.of_total (hr.ordinary.trans (by omega))
  have hi : WeightCap Fin.val ((v+1)/2+2) P := hr.index.mono (by omega)
  refine ⟨by omega,by omega,⟨(ho.pd 3).mono (by omega),(hi.pd 3).mono ?_⟩,fun d => ?_⟩
  · change (v+1)/2+2-3 ≤ (v+1)/2-1
    omega
  exact ⟨dr_cap (n:=s/2+1) (c:=0) d _ _ WeightCap.one (after_one 3) ho,
    dr_cap (n:=(v+1)/2+2) (c:=1) d _ _ (WeightCap.one.mono (by decide : 0 ≤ 1)) (after_index 3) hi⟩

theorem scaled (d : Derivation ℤ E E) (R : Driver E) (F : Poly E) :
    deriv d R F = sep R * vel d R F := by
  unfold deriv Motion.differential vel
  rw [dr_apply,dr_apply d (sep R) (field d R) F]
  simp only [mover,mul_assoc,mul_add,mul_sum]

theorem split_vel (d : Derivation ℤ E E) (R : Driver E) (F : Poly E) :
    vel d R F = sep R * shift3 d F - num d R * pderiv 3 F := by
  rw [vel,shift3,dr_apply,dr_apply d 1 (after 3) F,one_mul,mul_add,mul_sum]
  simp only [field,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
    mem_univ,if_true,mul_assoc]
  ring

namespace Data
variable (z : Data R a w)
include z

theorem shift {o t : ℕ} (ho : WeightCap (fun _ => 1) o F) (ht : WeightCap Fin.val t F) :
    Piece d R a w 0 0 o (t+1) (shift3 d F) :=
  .base (dr_cap d _ _ WeightCap.one (after_one 3) ho)
    (dr_cap d _ _ (WeightCap.one.mono (by decide : 0 ≤ 1)) (after_index 3) ht)

theorem base_vel {o t : ℕ} (ho : WeightCap (fun _ => 1) o F) (ht : WeightCap Fin.val t F) :
    Piece d R a w 0 0 (o+a) (t+w) (vel d R F) := by
  refine .base (dr_cap d _ _ z.sep_bounds.1 ?_ ho)
    (dr_cap d _ _ (z.sep_bounds.2.mono (Nat.sub_le w 1)) ?_ ht)
  · intro i
    unfold field
    apply WeightCap.sub
    · exact (z.sep_bounds.1.mul (after_one 3 i)).mono (by omega)
    split
    · exact (z.num_bounds d).1.mono (by omega)
    · exact WeightCap.zero
  · intro i
    unfold field
    apply WeightCap.sub
    · have := z.hw
      exact (z.sep_bounds.2.mul (after_index 3 i)).mono (by omega)
    split
    · subst i
      exact (z.num_bounds d).2.mono (by change w+3 ≤ 3+w;omega)
    · exact WeightCap.zero

theorem last_bounds : WeightCap (fun _ => 1) (a-1) (last R) ∧
    WeightCap Fin.val (w-4) (last R) :=
  ⟨z.sep_bounds.1.pd 3,(z.sep_bounds.2.pd 3).mono (by
    change w-1-3 ≤ w-4
    omega)⟩

theorem num_last (d : Derivation ℤ E E) :
    Piece d R a w 0 0 a w (pderiv 3 (num d R)) :=
  .base (((z.num_bounds d).1.pd 3).mono (by omega))
    (((z.num_bounds d).2.pd 3).mono (by change w+3-3 ≤ w;omega))

theorem rate (d : Derivation ℤ E E) :
    Piece d R a w 1 1 a w (vel d R (sep R)) := by
  rw [split_vel,mul_comm (num d R)]
  refine Piece.sub ?_ Piece.slotV
  have hw := z.hw
  exact (Piece.unitD.mul (z.shift z.sep_bounds.1 z.sep_bounds.2)).mono
    (by decide) (by omega) (by omega)

theorem riseW (d : Derivation ℤ E E) :
    Piece d R a w (1+1) (2+1) (1+a) (4+w) (deriv d R (num d R)) := by
  rw [scaled,split_vel,mul_sub]
  have H := z.shift (d:=d) (z.num_bounds d).1 (z.num_bounds d).2
  exact ((Piece.unitD.mul (Piece.unitD.mul H)).mono (by decide) (by omega) (by omega)).sub
    ((Piece.unitD.mul (Piece.slotW.mul (z.num_last d))).mono (by decide) (by omega) (by omega))

theorem riseV (d : Derivation ℤ E E) :
    Piece d R a w (1+1) (1+1) (a+a) (w+w) (deriv d R (last R * num d R)) := by
  have ha := z.ha
  have hw := z.hw
  have hl : Piece d R a w 0 0 (a-1) (w-4) (last R) := .base z.last_bounds.1 z.last_bounds.2
  have H := z.shift (d:=d) (z.num_bounds d).1 (z.num_bounds d).2
  have h₁ := Piece.unitD.mul ((z.base_vel (d:=d) z.last_bounds.1 z.last_bounds.2).mul Piece.slotW)
  have h₂ := hl.mul (Piece.unitD.mul (Piece.unitD.mul H))
  have h₃ := Piece.unitD.mul (Piece.slotV.mul (z.num_last d))
  have he : deriv d R (last R * num d R) =
      sep R * (vel d R (last R) * num d R) +
      (last R * (sep R * (sep R * shift3 d (num d R))) -
        sep R * ((last R * num d R) * pderiv 3 (num d R))) := by
    rw [scaled,Derivation.leibniz,split_vel d R (num d R)]
    simp only [smul_eq_mul]
    ring
  rw [he]
  exact (h₁.mono (by decide) (by omega) (by omega)).add
    ((h₂.mono (by decide) (by omega) (by omega)).sub
      (h₃.mono (by decide) (by omega) (by omega)))

end Data

namespace Piece

theorem rise (hp : Piece d R a w e h g k F) (z : Data R a w) :
    Piece d R a w (e+1) (h+1) (g+a) (k+w) (deriv d R F) := by
  induction hp with
  | base ho ht =>
    rw [scaled]
    exact (Piece.unitD.mul (z.base_vel ho ht)).mono (by decide) (by omega) (by omega)
  | unitD =>
    rw [scaled]
    exact (Piece.unitD.mul (z.rate d)).mono (by decide) (by omega) (by omega)
  | slotW => exact z.riseW d
  | slotV => exact z.riseV d
  | zero => rw [map_zero];exact .zero
  | sub _ _ ih iq => rw [map_sub];exact ih.sub iq
  | mul hp hq ih iq =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact ((hp.mul iq).fit (by omega) (by omega) (by omega) (by omega)).add
      ((hq.mul ih).fit (by omega) (by omega) (by omega) (by omega))
  | mono _ _ _ _ ih => exact ih.mono (by omega) (by omega) (by omega)

theorem iterated (hp : Piece d R a w e h g k F) (z : Data R a w) (i : ℕ) :
    Piece d R a w (e+i) (h+i) (g+i*a) (k+i*w) ((deriv d R)^[i] F) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simp only [Nat.succ_mul,← Nat.add_assoc]
    exact ih.rise z

end Piece

/-- At cost n the residual ordinary and index widths are bounded by a*n
and w*n. The exponent e is tracked exactly along each matrix diagonal. -/
abbrev Section (d : Derivation ℤ E E) (R : Driver E) (a w e n : ℕ) (F : Poly E) :=
  Piece d R a w e n (n*a) (n*w) F

namespace Section
theorem mul (hp : Section d R a w e h F) (hq : Section d R a w i j G) :
    Section d R a w (e+i) (h+j) (F*G) := by
  unfold Section
  rw [add_mul,add_mul]
  exact Piece.mul hp hq

theorem pow (hp : Section d R a w e h F) (n : ℕ) :
    Section d R a w (n*e) (n*h) (F^n) := by
  induction n with
  | zero =>
    simp only [pow_zero,zero_mul,Section]
    exact Piece.base WeightCap.one WeightCap.one
  | succ n ih => rw [pow_succ,Nat.succ_mul,Nat.succ_mul];exact Section.mul ih hp

theorem prod {ι : Type} {s : Finset ι} {f : ι → Poly E} {p q : ι → ℕ}
    (hf : ∀ i ∈ s, Section d R a w (p i) (q i) (f i)) :
    Section d R a w (∑ i ∈ s, p i) (∑ i ∈ s, q i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,prod_empty,Section,zero_mul]
    exact Piece.base WeightCap.one WeightCap.one
  | @insert x s hx ih =>
    rw [sum_insert hx,sum_insert hx,prod_insert hx]
    exact Section.mul (hf x (mem_insert_self ..)) (ih fun y hy => hf y (mem_insert_of_mem hy))

theorem iterate (hp : Section d R a w e h F) (z : Data R a w) (i : ℕ) :
    Section d R a w (e+i) (h+i) ((deriv d R)^[i] F) := by
  unfold Section
  rw [add_mul,add_mul]
  exact hp.iterated z i

end Section

namespace Data
variable (z : Data R a w)
include z

theorem denom (d : Derivation ℤ E E) :
    Section d R a w 1 1 (mover d R).D := by
  have hd : Piece d R a w 0 0 a (w-1) (sep R) := .base z.sep_bounds.1 z.sep_bounds.2
  change Piece d R a w 1 1 (1*a) (1*w) (sep R * sep R)
  rw [one_mul,one_mul]
  exact (Piece.unitD.mul hd).mono (by decide) (by omega) (by omega)

theorem flow (d : Derivation ℤ E E) (i : ℕ) :
    Section d R a w i (i+1) ((mover d R).flow d i) := by
  induction i with
  | zero =>
    have ha := z.ha
    rw [Motion.flow]
    change Piece d R a w 0 1 (1*a) (1*w) (MvPolynomial.X 0)
    rw [one_mul,one_mul]
    have h₀ : Piece d R a w 0 0 1 0 (MvPolynomial.X 0) :=
      .base (WeightCap.var _) (WeightCap.var _)
    exact h₀.mono (by decide) ha (Nat.zero_le _)
  | succ i ih =>
    have ht : Section d R a w 1 1 (mover d R).R := by
      unfold Section
      rw [one_mul,one_mul]
      exact (z.rate d).add (z.rate d)
    rw [Motion.flow,Motion.step]
    have h₀ := ih.rise z
    have h₁ := Section.mul ht ih
    rw [Nat.add_comm 1 i,Nat.add_comm 1 (i+1)] at h₁
    apply Piece.scal
    refine Piece.sub ?_ (h₁.scal _)
    simp only [Nat.succ_mul] at h₀ ⊢
    exact h₀

omit z in
theorem defect_coeff {σ : Type} (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E)
    (P Q : Polynomial E) {n i : ℕ} (hi : i < n) :
    (Aster71.defect D G n P Q).coeff i =
      D^i * MvPolynomial.C (P.coeff i) -
      ∑ j ∈ antidiagonal i, (D^j.1 * MvPolynomial.C (Q.coeff j.1)) * G j.2 := by
  rw [Aster71.defect,Polynomial.ofFn_coeff_eq_val_of_lt _ hi]

theorem defect (d : Derivation ℤ E E) (P Q : Polynomial E) {n i : ℕ} (hi : i < n) :
    Section d R a w i (i+1)
      ((Aster71.defect (mover d R).D ((mover d R).flow d) n P Q).coeff i) := by
  rw [defect_coeff _ _ _ _ hi]
  have hd (j : ℕ) (c : E) : Section d R a w j j ((mover d R).D^j * C c) := by
    rw [mul_comm]
    have hh := Section.pow (z.denom d) j
    rw [mul_one] at hh
    exact hh.scal _
  refine Piece.sub ?_ (Piece.sum (fun j hj => ?_))
  · have hb := hd i (P.coeff i)
    simp only [Nat.succ_mul]
    exact hb.mono (by omega) (by omega) (by omega)
  · have he : j.1+j.2=i := mem_antidiagonal.mp hj
    have hh := Section.mul (hd j.1 (Q.coeff j.1)) (z.flow d j.2)
    rw [← Nat.add_assoc,he] at hh
    exact hh
end Data

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {V W : Polynomial (Poly E)}
  {n r x y : ℕ}

def Entry (d : Derivation ℤ E E) (R : Driver E) (a w i j : ℕ) (F : Poly E) :=
  F ≠ 0 → j ≤ i ∧ Section d R a w (i-j) (i-j+1) F

theorem det {M : Matrix I I (Poly E)} (u v : I → ℕ)
    (hp : ∀ i j, Entry d R a w (u i) (v j) (M i j))
    (hu : (∑ i,u i) = r + ∑ i,v i) :
    Section d R a w r (r+Fintype.card I) M.det := by
  rw [Matrix.det_apply']
  refine Piece.sum fun π _ => ?_
  rw [←map_intCast (MvPolynomial.C (σ:=J) (R:=E))]
  refine Piece.scal ?_ _
  by_cases he : ∏ i, M (π i) i = 0
  · rw [he];exact Piece.zero
  have hc (i : I) := hp (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
  have hu' : (∑ i,(u (π i)-v i))+(∑ i,v i) = r + ∑ i,v i := by
    rw [←sum_add_distrib]
    simp_rw [fun i => Nat.sub_add_cancel (hc i).1]
    rwa [Equiv.sum_comp π u]
  have hv : (∑ i,(u (π i)-v i)) = r := by omega
  have hm := Section.prod (p:=fun i => u (π i)-v i) (q:=fun i => u (π i)-v i+1)
    (s:=univ) (f:=fun i => M (π i) i) (fun i _ => (hc i).2)
  rw [sum_add_distrib,hv,sum_const,card_univ,smul_eq_mul,mul_one] at hm
  exact hm

theorem price_shift (hV : ∀ i < n, Section d R a w i (i+1) (V.coeff i)) (hi : i < n) :
    Entry d R a w i j ((V*Polynomial.X^j).coeff i) := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs with hj
  · exact fun _ => ⟨hj,hV _ (by omega)⟩
  exact fun hn => (hn rfl).elim

theorem row (hV : ∀ i < n, Section d R a w i (i+1) (V.coeff i))
    (hW : ∀ i < n, Section d R a w i (i+1) (W.coeff i)) (hi : i < n) (j : Col x y) :
    Entry d R a w i (index j) (shiftRow V W i j) := by
  cases j with
  | inl j => exact price_shift hV hi
  | inr j => exact price_shift hW hi

theorem square_bound (hV : ∀ i < n, Section d R a w i (i+1) (V.coeff i))
    (hW : ∀ i < n, Section d R a w i (i+1) (W.coeff i)) (hy : y ≤ x) (hn : 2*x ≤ n) :
    Section d R a w (x*x-y*y) (x*x-y*y+2*x) (square V W (x+y) (x-y)).det := by
  have hcard : Fintype.card (Col (x+y) (x-y)) = 2*x := by
    unfold Col
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  have hc := det (M:=square V W (x+y) (x-y)) (fun i => (finSumFinEquiv i).val)
    index (fun i j => row hV hW ((finSumFinEquiv i).isLt.trans_le (by omega)) j)
    (r:=x*x-y*y) (by
      rw [Equiv.sum_comp finSumFinEquiv Fin.val]
      exact (square_identity hy).trans (add_comm _ _))
  rwa [hcard] at hc

variable {f : Family} {basis : f.Basis} {ι : K →+* E} {u : E} {q : Rate}

theorem Data.check (z : Data R a w) (d : Derivation ℤ E E) (basis : f.Basis)
    (ι : K →+* E) (u : E) (hq : q.Valid basis.d) (hn : 2*q.x ≤ n) :
    Section d R a w (q.x*q.x-basis.d*basis.d) (q.wt basis.d)
      ((mover d R).check d basis ι u n q.x) := by
  have hd : basis.d ≤ q.x := by
    obtain ⟨hl,hx,_⟩ := hq.bounds
    omega
  have he : q.wt basis.d = q.x*q.x-basis.d*basis.d+2*q.x := by
    unfold Rate.wt
    have := Nat.mul_le_mul hd hd
    omega
  rw [he]
  unfold Motion.check Family.Basis.sourceL Family.Basis.sourceR
  exact square_bound (fun _ hi => z.defect d _ _ hi) (fun _ hi => z.defect d _ _ hi) hd hn

theorem Data.persist (z : Data R a w) (d : Derivation ℤ E E) (basis : f.Basis)
    (ι : K →+* E) (u : E) (hq : q.Valid basis.d) (hn : 2*q.x ≤ n) (i : ℕ) :
    Section d R a w (q.x*q.x-basis.d*basis.d+i) (q.wt basis.d+i)
      ((deriv d R)^[i] ((mover d R).check d basis ι u n q.x)) :=
  Section.iterate (z.check d basis ι u hq hn) z i

end Aster71.PoleLow18
end

set_option linter.all false
set_option Elab.async false

/-! Normal forms and the chart on D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.PoleLow18
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J

variable {E : Type} [Field E] {d : Derivation ℤ E E} {R : Driver E} {F G : Poly E}
  {a w e h g k i j o t r n m : ℕ}

/-- The span of products D^i A^r (S A)^j F. The three resource
inequalities are independent. -/
inductive Span (d : Derivation ℤ E E) (R : Driver E) (a w e h g k : ℕ) : Poly E → Prop
  | term (i r j o t : ℕ) (F : Poly E)
      (ho : WeightCap (fun _ => 1) o F) (ht : WeightCap Fin.val t F)
      (he : i+r+j = e) (hh : 2*r+j ≤ h) (hg : o+r+j*a ≤ g) (hk : t+4*r+j*w ≤ k) :
      Span d R a w e h g k (sep R ^ i * num d R ^ r * (last R * num d R) ^ j * F)
  | sub {F G : Poly E} (hf : Span d R a w e h g k F) (hg : Span d R a w e h g k G) :
      Span d R a w e h g k (F-G)

namespace Span
theorem mono (hf : Span d R a w e h g k F) (hh : h ≤ i) (hg : g ≤ j) (hk : k ≤ t) :
    Span d R a w e i j t F := by
  induction hf with
  | term _ _ _ _ _ _ ho ht he hx hy hz =>
    exact .term _ _ _ _ _ _ ho ht he (hx.trans hh) (hy.trans hg) (hz.trans hk)
  | sub _ _ ih iq => exact ih.sub iq

theorem mul_term (hf : Span d R a w e h g k F) {p q s u v b c : ℕ}
    (ho : WeightCap (fun _ => 1) o G) (ht : WeightCap Fin.val t G)
    (he : p+q+s = u) (hh : 2*q+s ≤ v) (hg : o+q+s*a ≤ b) (hk : t+4*q+s*w ≤ c) :
    Span d R a w (e+u) (h+v) (g+b) (k+c)
      (F * (sep R ^ p * num d R ^ q * (last R * num d R) ^ s * G)) := by
  induction hf with
  | term i r j o' t' H ho' ht' he' hh' hg' hk' =>
    have hz : Span d R a w (e+u) (h+v) (g+b) (k+c)
        (sep R ^ (i+p) * num d R ^ (r+q) * (last R * num d R) ^ (j+s) * (H*G)) :=
      .term _ _ _ _ _ _ (ho'.mul ho) (ht'.mul ht) (by omega) (by omega)
        (by rw [add_mul];omega) (by rw [add_mul];omega)
    rw [pow_add,pow_add,pow_add] at hz
    convert hz using 1
    ring
  | sub _ _ ih iq => rw [sub_mul];exact ih.sub iq

theorem mul (hf : Span d R a w e h g k F) (hg : Span d R a w i j o t G) :
    Span d R a w (e+i) (h+j) (g+o) (k+t) (F*G) := by
  induction hg with
  | term p q s _ _ _ ho ht he hh hg hk => exact hf.mul_term ho ht he hh hg hk
  | sub _ _ ih iq => rw [mul_sub];exact ih.sub iq

end Span

theorem Piece.normal (hf : Piece d R a w e h g k F) : Span d R a w e h g k F := by
  induction hf with
  | @base g k F ho ht =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=0) (h:=0)
      (g:=g) (k:=k) 0 0 0 _ _ _ ho ht rfl le_rfl
      (by simp) (by simp) : Span d R a w 0 0 _ _ _)
  | unitD =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=0) (g:=0) (k:=0)
      1 0 0 0 0 1 WeightCap.one WeightCap.one rfl (by decide) (by simp) (by simp))
  | slotW =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=2) (g:=1) (k:=4)
      0 1 0 0 0 1 WeightCap.one WeightCap.one rfl (by decide) (by simp) (by simp))
  | slotV =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=1) (g:=a) (k:=w)
      0 0 1 0 0 1 WeightCap.one WeightCap.one rfl (by decide) (by simp) (by simp))
  | @zero e h g k =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=e) (h:=h) (g:=g) (k:=k)
      e 0 0 0 0 0 WeightCap.zero WeightCap.zero (by omega) (by omega) (by simp) (by simp))
  | sub _ _ ih iq => exact ih.sub iq
  | mul _ _ ih iq => exact ih.mul iq
  | mono _ hh hg hk ih => exact ih.mono hh hg hk

section Lift
variable {σ τ : Type} {B : Embedding E σ τ} {P Q : MvPolynomial σ E}

theorem lifts_mono (hp : B.lifts P i) (he : i ≤ j) : B.lifts P j := by
  obtain ⟨g,hg,h⟩ := hp
  exact ⟨g,hg.trans he,h⟩

theorem lifts_mul (hp : B.lifts P i) (hq : B.lifts Q j) : B.lifts (P*Q) (i+j) := by
  obtain ⟨g,hg,h⟩ := hp
  obtain ⟨f,hf,h'⟩ := hq
  exact ⟨g*f,(totalDegree_mul ..).trans (Nat.add_le_add hg hf),by rw [map_mul,h,h']⟩

theorem lifts_sub (hp : B.lifts P i) (hq : B.lifts Q i) : B.lifts (P-Q) i := by
  obtain ⟨g,hg,h⟩ := hp
  obtain ⟨f,hf,h'⟩ := hq
  exact ⟨g-f,(totalDegree_sub ..).trans (max_le hg hf),by rw [map_sub,h,h']⟩

end Lift

variable (B : Box J)
local notation "Y" => Option J

/-- One block costs 500*l. In the lower half of the polygon W and
the old chart can be used independently. The other slots are powers of V. -/
abbrev Slots (l : ℕ) := (B.Exps 252 × Fin (250*l+1)) ⊕ Fin (500*l+1)

abbrev inc (E : Type) [Field E] : Poly E →ₐ[E] MvPolynomial Y E :=
  rename (some : J → Y)

abbrev W (E : Type) [Field E] : MvPolynomial Y E := MvPolynomial.X none

abbrev V (R : Driver E) := inc E (last R) * W E

def flat (B : Box J) : B.Exps 252 := ⟨0,by simp [Box.mem,inside]⟩

def origin (B : Box J) (i : J) : B.Exps 252 := ⟨Finsupp.single i 1,by
  rw [Box.mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul]
  exact ⟨(B.first i).trans (by omega),(B.second i).trans (by omega)⟩⟩

def tile (l : ℕ) (R : Driver E) : Slots B l → MvPolynomial Y E
  | .inl (x,i) => inc E (monomial x.val 1) * W E ^ i.val
  | .inr j => V R ^ j.val

def chart {l : ℕ} (hl : 0 < l) (R : Driver E) : Embedding E Y (Slots B l) where
  tile := aeval (tile B l R)
  slot
    | .some i => .inl (origin B i,0)
    | .none => .inl (flat B,⟨1,by omega⟩)
  unit := by
    intro i
    cases i with
    | none => simp [tile,flat,monomial_zero',W]
    | some i =>
      rw [aeval_X]
      change inc E (MvPolynomial.X i) * W E ^ 0 = _
      simp [inc]

theorem split_box {x : J →₀ ℕ} (hx : B.mem (n+m) x) :
    ∃ u v, x=u+v ∧ B.mem n u ∧ B.mem m v := by
  induction m generalizing x with
  | zero => exact ⟨x,0,by simp,hx,by simp [Box.mem,inside]⟩
  | succ m ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := B.split hx
    obtain ⟨u',v',rfl,hu',hv'⟩ := ih hu
    refine ⟨u',v'+v,by rw [add_assoc],hu',?_⟩
    unfold Box.mem inside at hv' ⊢
    rw [map_add,map_add,Nat.mul_succ,Nat.mul_succ]
    exact ⟨Nat.add_le_add hv'.1 (by simpa using hv.1),Nat.add_le_add hv'.2 (by simpa using hv.2)⟩

variable {l : ℕ}

theorem chart_mono (hl : 0 < l) {x : J →₀ ℕ} (hx : B.mem (252*n) x)
    (hr : r ≤ 250*l*n) (c : E) :
    (chart B hl R).lifts (inc E (monomial x c) * W E ^ r) n := by
  induction n generalizing x r with
  | zero =>
    have he : x=0 := (Finsupp.degree_eq_zero_iff _).mp
      (Nat.eq_zero_of_le_zero (by simpa using B.degree hx))
    have hr' : r=0 := by omega
    subst x r
    rw [monomial_zero',pow_zero,mul_one]
    exact ⟨C c,by simp,((chart B hl R).tile.commutes c).trans ((inc E).commutes c).symm⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hx hr
    obtain ⟨u,v,rfl,hu,hv⟩ := split_box B hx
    let k := min r (250*l)
    have hk : k ≤ r := min_le_left _ _
    have hk' : k ≤ 250*l := min_le_right _ _
    obtain ⟨P,hP,he⟩ := ih hu (show r-k ≤ 250*l*n by unfold k;omega)
    let I : Slots B l := .inl (⟨v,hv⟩,⟨k,by omega⟩)
    refine ⟨P * MvPolynomial.X I,(totalDegree_mul ..).trans
      (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
    rw [map_mul,he]
    have hi : (chart B hl R).tile (MvPolynomial.X I) =
        inc E (monomial v 1) * W E ^ k := by
      unfold chart
      rw [aeval_X]
      rfl
    rw [hi,mul_mul_mul_comm,←map_mul,monomial_mul_monomial,mul_one,←pow_add,Nat.sub_add_cancel hk]

theorem chart_base (hl : 0 < l) (hs : WeightCap B.S (B.a*(252*n)) F)
    (ht : WeightCap B.T (B.b*(252*n)) F) (hr : r ≤ 250*l*n) :
    (chart B hl R).lifts (inc E F * W E ^ r) n := by
  choose P hP he using fun x : ↥F.support =>
    chart_mono B (R:=R) hl (n:=n) (x:=x.val) ⟨hs x.val x.property,ht x.val x.property⟩
      hr (F.coeff x.val)
  refine ⟨∑ x, P x,totalDegree_finsetSum_le fun i _ => hP i,?_⟩
  rw [map_sum]
  simp_rw [he]
  rw [←sum_mul,←map_sum]
  exact congrArg (fun y => inc E y * W E ^ r)
    ((sum_attach F.support (fun x => monomial x (F.coeff x))).trans (as_sum F).symm)

theorem chart_high (hl : 0 < l) (hj : j ≤ 500*l*n) :
    (chart B hl R).lifts (V R ^ j) n := by
  induction n generalizing j with
  | zero =>
    rw [show j = 0 by omega,pow_zero]
    exact ⟨1,by simp,map_one _⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hj
    let k := min j (500*l)
    have hk : k ≤ j := min_le_left _ _
    have hk' : k ≤ 500*l := min_le_right _ _
    obtain ⟨P,hP,he⟩ := ih (show j-k ≤ 500*l*n by unfold k;omega)
    let I : Slots B l := .inr ⟨k,by omega⟩
    refine ⟨P * MvPolynomial.X I,(totalDegree_mul ..).trans
      (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
    have hi : (chart B hl R).tile (MvPolynomial.X I) = V R ^ k := by
      unfold chart
      rw [aeval_X]
      rfl
    rw [map_mul,he,hi,←pow_add,Nat.sub_add_cancel hk]

theorem pack (hl : 0 < l) (hj : 2*r+j ≤ n*(500*l)) :
    ∃ u v, u+v ≤ n+1 ∧ r ≤ 250*l*u ∧ j ≤ 500*l*v ∧ n*(500*l)-j ≤ 500*l*u := by
  let k := j / (500*l)
  have h : 0 < 500*l := by omega
  have hk : 500*l*k ≤ j := Nat.mul_div_le _ _
  have hk' : j < 500*l*(k+1) := Nat.lt_mul_div_succ _ h
  have hkn : k ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ h
    rw [mul_comm _ n]
    omega
  have hh : 500*l*(n-k)+500*l*k = n*(500*l) := by
    rw [←mul_add,Nat.sub_add_cancel hkn,mul_comm]
  have hu : 2*(250*l*(n-k)) = 500*l*(n-k) := by ring
  exact ⟨n-k,k+1,by omega,by omega,by omega,by omega⟩

theorem fits_limit {x : ℕ} (ha : 500*l*a ≤ 252*x)
    (hg : g+j*a ≤ n*(500*l)*a) (hu : n*(500*l)-j ≤ 500*l*o) :
    g ≤ x*(252*o) := by
  have h : n*(500*l) ≤ 500*l*o+j := by omega
  have ht := Nat.mul_le_mul_right a h
  rw [add_mul,mul_right_comm (500*l) o a] at ht
  have hz := Nat.mul_le_mul_right o ha
  rw [mul_comm 252 x,mul_assoc x] at hz
  omega

/-- Termwise graph lifting. The quotient map can take values in any
commutative ring satisfying the graph equation. -/
theorem section_lift {s v : ℕ} (hs : Speeds B l s v)
    (ha : 500*l*a ≤ 252*B.a) (hw : 500*l*w ≤ 252*B.b)
    {U : Type} [CommRing U] (φ : MvPolynomial Y E →+* U)
    (hW : φ (inc E (sep R)) * φ (W E) = φ (inc E (num d R)))
    (hf : Section d R a w e (n*(500*l)) F) :
    ∃ P, (chart B hs.pos R).lifts P (n+1) ∧
      φ (inc E F) = φ (inc E (sep R)) ^ e * φ P := by
  have hh := hf.normal
  clear hf
  induction hh with
  | term i r j o t G ho ht he hv hg hk =>
    obtain ⟨p,q,hpq,hr,hj,hwidth⟩ := pack hs.pos hv
    have hz : WeightCap B.S (B.a*(252*p)) G := by
      rw [hs.first]
      exact ho.mono (fits_limit ha (by omega) hwidth)
    have hy : WeightCap B.T (B.b*(252*p)) G := by
      rw [hs.second]
      exact ht.mono (fits_limit hw (by omega) hwidth)
    refine ⟨(inc E G * W E ^ r) * V R ^ j, lifts_mono
      (lifts_mul (chart_base B hs.pos hz hy hr) (chart_high B hs.pos hj)) hpq,?_⟩
    rw [←he]
    simp only [V,map_mul,map_pow,←hW,pow_add,mul_pow]
    ring
  | sub _ _ ih iq =>
    obtain ⟨P,hp,he⟩ := ih
    obtain ⟨Q,hq,he'⟩ := iq
    exact ⟨P-Q,lifts_sub hp hq,by rw [map_sub,map_sub,map_sub,he,he',mul_sub]⟩

theorem scaled_lift {s v : ℕ} (hs : Speeds B l s v) (hs' : 161 ≤ s) (hv : 161 ≤ v)
    {U : Type} [CommRing U] (φ : MvPolynomial Y E →+* U)
    (hW : φ (inc E (sep R)) * φ (W E) = φ (inc E (num d R)))
    (hf : Section d R (s/2) ((v+1)/2) e n F) :
    ∃ P, (chart B hs.pos R).lifts P (n+1) ∧
      φ (inc E (F^(500*l))) = φ (inc E (sep R)) ^ ((500*l)*e) * φ P := by
  have hp := Section.pow hf (500*l)
  rw [mul_comm (500*l) n] at hp
  refine section_lift B hs ?_ ?_ φ hW hp
  · rw [mul_comm 500 l,mul_assoc]
    exact (Nat.mul_le_mul_left l (show 500*(s/2) ≤ 252*s by omega)).trans
      (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hs.horizontal)
  · rw [mul_comm 500 l,mul_assoc]
    exact (Nat.mul_le_mul_left l (show 500*((v+1)/2) ≤ 252*v by omega)).trans
      (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hs.vertical)

end Aster71.PoleLow18
end

set_option linter.all false
set_option Elab.async false

/-! Projection of the regular graph to its four original coordinates.
The fifth coordinate is W = A / D. All comparisons below take place on
the open set D ≠ 0. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.PoleLow18
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical

local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable {E : Type} [Field E] {F D A : Poly E} {f : Ext E}
  {P : Ideal (Poly E)} {Q : Ideal (Ext E)} {x : J → E} {n k : ℕ}

theorem degree_induct {σ : Type} (T : ℕ → MvPolynomial σ E → Prop)
    (c : ∀ n a, T n (C a)) (add : ∀ n p q, T n p → T n q → T n (p+q))
    (step : ∀ n p i, T n p → T (n+1) (p*MvPolynomial.X i))
    {p : MvPolynomial σ E} (hp : p.totalDegree ≤ n) : T n p := by
  have mono (m : σ →₀ ℕ) (a : E) (h : m.degree ≤ n) : T n (monomial m a) := by
    clear hp
    induction n generalizing m with
    | zero =>
      have hm := (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h)
      rw [hm,monomial_zero']
      exact c _ _
    | succ n ih =>
      by_cases hm : m=0
      · rw [hm,monomial_zero'];exact c _ _
      obtain ⟨i,hi⟩ : ∃ i,m i ≠ 0 := by
        by_contra! h'
        exact hm (by ext i;exact h' i)
      let u := m - Finsupp.single i 1
      have he : m = u + Finsupp.single i 1 := by
        ext j
        by_cases hj : i=j
        · subst j
          simp [u];omega
        simp [u,Finsupp.single_apply,hj]
      rw [he,map_add,Finsupp.degree_single] at h
      rw [he,monomial_add_single,pow_one]
      exact step n _ _ (ih u (by omega))
  have hs (s : Finset (σ →₀ ℕ)) (hh : s ⊆ p.support) :
      T n (∑ m ∈ s,monomial m (p.coeff m)) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty];simpa using c n 0
    | @insert m s hm ih =>
      rw [sum_insert hm]
      exact add n _ _ (mono m _ ((le_totalDegree (hh (mem_insert_self ..))).trans hp))
        (ih fun _ hx => hh (mem_insert_of_mem hx))
  exact (as_sum p).symm ▸ hs p.support le_rfl

def base (Q : Ideal (Ext E)) : Ideal (Poly E) := Ideal.comap (inc E) Q

def inclusion (Q : Ideal (Ext E)) : Poly E ⧸ base Q →ₐ[E] Ext E ⧸ Q :=
  Ideal.quotientMapₐ _ (inc E) le_rfl

theorem inclusion_inj (Q : Ideal (Ext E)) : Function.Injective (inclusion Q) := by
  intro x y h
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk Q (inc E a) = Ideal.Quotient.mk Q (inc E b) at h
  rw [Ideal.Quotient.eq,←map_sub] at h
  exact Ideal.Quotient.eq.mpr h

def eqn (D A : Poly E) := inc E D * W E - inc E A

def liftPoint (D A : Poly E) (x : J → E) : Y → E
  | some i => x i
  | none => eval x A / eval x D

theorem inc_eval (y : Y → E) (F : Poly E) :
    eval y (inc E F) = eval (y ∘ some) F := by
  simp [inc,eval_rename]

theorem inc_thick {y : Y → E} (hf : F ∈ thick (y ∘ some) n) :
    inc E F ∈ thick y n := by
  have h : Ideal.map (inc E) (thick (y ∘ some) 1) ≤ thick y 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro G hG
    change inc E G ∈ thick y 1
    rw [thick_one,aeval_eq_eval,inc_eval,←aeval_eq_eval]
    exact thick_one.mp hG
  have he : Ideal.map (inc E) (thick (y ∘ some) n) ≤ thick y n := by
    rw [thick_eq_pow,thick_eq_pow y,Ideal.map_pow]
    exact Ideal.pow_right_mono h _
  exact he (Ideal.mem_map_of_mem _ hf)

theorem graph_exists (hp : P.IsPrime) (hs : D ∉ P) (A : Poly E) :
    ∃ Q : Ideal (Ext E), Q.IsPrime ∧ base Q = P ∧ eqn D A ∈ Q := by
  obtain ⟨K,inst,φ,rfl⟩ := prime_map hp
  let v : Y → K := fun i => Option.elim i (φ A / φ D) (fun j => φ (MvPolynomial.X j))
  let ψ : Ext E →+* K := eval₂Hom (φ.comp MvPolynomial.C) v
  have he : ψ.comp (inc E).toRingHom = φ := by
    ext
    · simp [ψ,inc]
    · simp [ψ,inc,v,eval₂Hom_X']
  have hf (p : Poly E) : ψ (inc E p) = φ p := DFunLike.congr_fun he p
  refine ⟨RingHom.ker ψ,RingHom.ker_isPrime _,?_,?_⟩
  · ext p
    change ψ (inc E p) = 0 ↔ φ p = 0
    rw [hf]
  change ψ (eqn D A) = 0
  have hd : φ D ≠ 0 := hs
  have hw : ψ (W E) = φ A / φ D := by simp [ψ,v,W,eval₂Hom_X']
  rw [eqn,map_sub,map_mul,hf,hf,hw,mul_div_cancel₀ _ hd,sub_self]

theorem graph_clear (D A : Poly E) (hd : D.totalDegree+1 ≤ k) (ha : A.totalDegree ≤ k)
    (hf : f.totalDegree ≤ n) :
    ∃ g : Poly E, g.totalDegree ≤ n*k ∧
      inc E D ^ n * f - inc E g ∈ Ideal.span {eqn D A} := by
  let I := Ideal.span {eqn D A}
  let φ := Ideal.Quotient.mk I
  have he : φ (inc E D) * φ (W E) = φ (inc E A) := by
    rw [←map_mul]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
  have ht : ∃ g : Poly E, g.totalDegree ≤ n*k ∧
      φ (inc E D) ^ n * φ f = φ (inc E g) := by
    refine degree_induct (fun m p => ∃ g : Poly E, g.totalDegree ≤ m*k ∧
      φ (inc E D) ^ m * φ p = φ (inc E g)) ?_ ?_ ?_ hf
    · intro m c
      refine ⟨D^m*C c,(totalDegree_mul ..).trans ?_,?_⟩
      · rw [totalDegree_C,add_zero]
        exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (by omega))
      · rw [map_mul (inc E),map_pow (inc E),show inc E (C c) = C c from (inc E).commutes _,
          map_mul φ,map_pow]
    · rintro m p q ⟨g,hg,hp⟩ ⟨g',hg',hq⟩
      exact ⟨g+g',(totalDegree_add ..).trans (max_le hg hg'),
        by rw [map_add,mul_add,hp,hq,map_add,map_add]⟩
    · rintro m p i ⟨g,hg,hp⟩
      rw [Nat.succ_mul]
      cases i with
      | none =>
        refine ⟨g*A,(totalDegree_mul ..).trans (Nat.add_le_add hg ha),?_⟩
        rw [pow_succ,map_mul,mul_mul_mul_comm,hp,he,map_mul,map_mul]
      | some i =>
        refine ⟨g*(D*MvPolynomial.X i),(totalDegree_mul ..).trans
          (Nat.add_le_add hg ((totalDegree_mul ..).trans ?_)),?_⟩
        · rw [totalDegree_X];exact hd
        rw [pow_succ,map_mul,mul_mul_mul_comm,hp,map_mul (inc E),map_mul (inc E)]
        simp only [inc,rename_X,map_mul]
  obtain ⟨g,hg,heq⟩ := ht
  refine ⟨g,hg,Ideal.Quotient.eq.mp ?_⟩
  rw [map_mul,map_pow]
  exact heq

theorem lift_site (he : eqn D A ∈ Q) (hd : eval x D ≠ 0)
    (hx : x ∈ zeroLocus E (base Q)) : liftPoint D A x ∈ zeroLocus E Q := by
  let y := liftPoint D A x
  have hi : Ideal.span {eqn D A} ≤ RingHom.ker (eval y) := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,eqn,map_sub,map_mul,inc_eval,inc_eval]
    change eval x D * eval y (MvPolynomial.X none) - eval x A = 0
    rw [eval_X]
    change eval x D * (eval x A / eval x D) - eval x A = 0
    rw [mul_div_cancel₀ _ hd,sub_self]
  intro p hp
  obtain ⟨g,_,hg⟩ := graph_clear D A (k:=D.totalDegree+1+A.totalDegree)
    (by omega) (by omega) (le_refl p.totalDegree)
  have hh : g ∈ base Q := by
    have h := (Ideal.span_singleton_le_iff_mem _).mpr he hg
    have hh := Q.sub_mem (Q.mul_mem_left (inc E D ^ p.totalDegree) hp) h
    rw [sub_sub_cancel] at hh
    exact hh
  have h₀ : eval x g = 0 := by rw [←aeval_eq_eval];exact hx g hh
  have h := hi hg
  rw [RingHom.mem_ker,map_sub,map_mul,map_pow,inc_eval,inc_eval] at h
  rw [aeval_eq_eval]
  change eval x D ^ p.totalDegree * eval y p - eval x g = 0 at h
  rw [h₀,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hd)

theorem graph_dimension (hp : Q.IsPrime) (he : eqn D A ∈ Q) (hd : D ∉ base Q) :
    dim (base Q) = dim Q := by
  refine le_antisymm (natDegree_affineHilbertPolynomial_le_of_injective _ (inclusion_inj Q)) ?_
  let c := D.totalDegree+1+A.totalDegree
  letI := hp
  let δ := Ideal.Quotient.mk Q (inc E D)
  have hδ : δ ≠ 0 := fun h => hd (show inc E D ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hh (n : ℕ) : affineHilbertFunction Q n ≤ affineHilbertFunction (base Q) (n*c) := by
    let U := quotientDegreeLE Q n
    let T := quotientDegreeLE (base Q) (n*c)
    let μ := LinearMap.mulLeft E (δ^n)
    have hi : Function.Injective μ := fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ hδ) h
    have hs : U.map μ ≤ T.map (inclusion Q).toLinearMap := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨p,hp',rfl⟩ := mem_quotientDegreeLE.mp hz
      obtain ⟨g,hg,h⟩ := graph_clear D A (k:=c) (by unfold c;omega) (by unfold c;omega) hp'
      refine ⟨_,mk_mem_quotientDegreeLE hg,?_⟩
      change Ideal.Quotient.mk Q (inc E g) = δ^n * Ideal.Quotient.mk Q p
      unfold δ
      rw [←map_pow,←map_mul]
      exact (Ideal.Quotient.eq.mpr ((Ideal.span_singleton_le_iff_mem _).mpr he h)).symm
    change finrank E U ≤ finrank E T
    rw [(Submodule.equivMapOfInjective μ hi U).finrank_eq,
      (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) T).finrank_eq]
    exact Submodule.finrank_mono hs
  let M := (affineHilbertPolynomial (base Q)).comp (Polynomial.X * Polynomial.C (c:ℚ))
  have ht : Tendsto (fun n : ℕ => n*c) atTop atTop := by
    exact tendsto_atTop_mono (f:=fun n : ℕ => n)
      (fun n => Nat.le_mul_of_pos_right _ (by unfold c;omega)) tendsto_id
  have hb : ∀ᶠ n : ℕ in atTop, (affineHilbertPolynomial Q).eval (n:ℚ) ≤ M.eval (n:ℚ) := by
    filter_upwards [eventually_eval_affineHilbertPolynomial Q,
      ht.eventually (eventually_eval_affineHilbertPolynomial (base Q))] with n hq hl
    unfold M
    rw [hq,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
      ←Nat.cast_mul,hl]
    exact_mod_cast hh n
  have hn := (Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg Q) hb).1
  apply hn.trans
  unfold M
  rw [Polynomial.natDegree_comp]
  have hb' : (Polynomial.X * Polynomial.C (c:ℚ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le ..).trans (by simp)
  simpa [dim] using Nat.mul_le_mul_left (affineHilbertPolynomial (base Q)).natDegree hb'

section Jets
variable {σ : Type} {U : Ideal (MvPolynomial σ E)} {y : σ → E}
    {H G : MvPolynomial σ E}

theorem inverse_jet (h : eval y H ≠ 0) (n : ℕ) :
    ∃ F, 1-H*F ∈ thick y (n+1) := by
  let c := C (σ:=σ) (eval y H)⁻¹
  have h₁ : 1-H*c ∈ thick y 1 := by
    rw [thick_one,aeval_eq_eval,map_sub,map_one,map_mul,eval_C,mul_inv_cancel₀ h,sub_self]
  induction n with
  | zero => exact ⟨c,h₁⟩
  | succ n ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨c+(1-H*c)*F,?_⟩
    rw [show 1-H*(c+(1-H*c)*F) = (1-H*F)*(1-H*c) by ring]
    rw [thick_eq_pow] at hF ⊢
    rw [pow_succ]
    exact Ideal.mul_mem_mul hF h₁

theorem cancel_jet (hh : eval y H ≠ 0) (hu : thick y (n+1) ≤ U)
    (hf : H*G ∈ U) : G ∈ U := by
  obtain ⟨F,hF⟩ := inverse_jet hh n
  rw [show G = F*(H*G)+G*(1-H*F) by ring]
  exact U.add_mem (U.mul_mem_left F hf) (U.mul_mem_left G (hu hF))

end Jets

def sectionAt (F : Poly E) : Embedding E J Y where
  tile := aeval (fun i => Option.elim i F MvPolynomial.X)
  slot := some
  unit := by intro i;rw [aeval_X];rfl

theorem sectionAt_inc (F G : Poly E) : (sectionAt F).tile (inc E G) = G := by
  have he : (sectionAt F).tile.comp (inc E) = AlgHom.id E (Poly E) := by
    ext i
    simp [sectionAt,inc]
  exact DFunLike.congr_fun he G

theorem approximate (hd : eval x D ≠ 0) (A : Poly E) (n : ℕ) :
    ∃ F : Poly E, (sectionAt F).image x = liftPoint D A x ∧ D*F-A ∈ thick x (n+1) := by
  obtain ⟨g,hg⟩ := inverse_jet hd n
  have he : D*(g*A)-A ∈ thick x (n+1) := by
    rw [show D*(g*A)-A = (-A)*(1-D*g) by ring]
    exact Ideal.mul_mem_left _ _ hg
  refine ⟨g*A,?_,he⟩
  have h₁ : D*(g*A)-A ∈ thick x 1 := by
    rw [thick_eq_pow] at he
    have hl := Ideal.pow_le_pow_right (I:=thick x 1) (show 1 ≤ n+1 by omega)
    rw [pow_one] at hl
    exact hl he
  rw [thick_one,aeval_eq_eval,map_sub,map_mul,sub_eq_zero] at h₁
  funext i
  cases i with
  | some i => exact (sectionAt (g*A)).value x i
  | none =>
    change eval x ((sectionAt (g*A)).tile (MvPolynomial.X none)) = eval x A / eval x D
    rw [sectionAt,aeval_X]
    exact (eq_div_iff hd).mpr ((mul_comm _ _).trans h₁)

theorem local_size (he : eqn D A ∈ Q) (hd : eval x D ≠ 0) (n : ℕ) :
    localSize Q (liftPoint D A x) n = localSize (base Q) x n := by
  obtain ⟨g,hg,hg'⟩ := approximate hd A n
  let B := sectionAt g
  let U := base Q ⊔ thick x (n+1)
  let y := liftPoint D A x
  let L := Q ⊔ thick y (n+1)
  have hEq : B.tile (eqn D A) ∈ thick x (n+1) := by
    unfold B
    rw [eqn,map_sub,map_mul,sectionAt_inc,sectionAt_inc]
    change D * aeval (fun i : Y => Option.elim i g MvPolynomial.X) (MvPolynomial.X none) - A ∈ _
    rw [aeval_X]
    exact hg'
  have hloc : L = B.pull U := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · intro p hp
      obtain ⟨q,_,h⟩ := graph_clear D A (k:=D.totalDegree+1+A.totalDegree)
        (by omega) (by omega) (le_refl p.totalDegree)
      have hq : q ∈ base Q := by
        have hh := Q.sub_mem (Q.mul_mem_left (inc E D ^ p.totalDegree) hp)
          ((Ideal.span_singleton_le_iff_mem _).mpr he h)
        rw [sub_sub_cancel] at hh
        exact hh
      have h' : B.tile (inc E D ^ p.totalDegree * p - inc E q) ∈ U := by
        have hle : Ideal.span {eqn D A} ≤ B.pull (thick x (n+1)) :=
          (Ideal.span_singleton_le_iff_mem _).mpr hEq
        exact Ideal.mem_sup_right (hle h)
      have hac (f : Poly E) : B.tile (inc E f) = f := sectionAt_inc g f
      rw [map_sub,map_mul,map_pow,hac,hac] at h'
      have h'' := U.add_mem h' (show q ∈ U from Ideal.mem_sup_left hq)
      rw [sub_add_cancel] at h''
      exact cancel_jet (H:=D ^ p.totalDegree) (by rw [map_pow];exact pow_ne_zero _ hd)
        (show thick x (n+1) ≤ U from le_sup_right) h''
    · change thick y (n+1) ≤ B.pull U
      rw [show y = B.image x from hg.symm]
      exact (B.thick_map x _).trans (Ideal.comap_mono le_sup_right)
    intro p hp
    have hi : ∀ t ∈ U, inc E t ∈ L := by
      intro t ht
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ht
      rw [map_add]
      exact L.add_mem (Ideal.mem_sup_left ha)
        (Ideal.mem_sup_right (inc_thick (y:=y) hb))
    have hw : inc E g - W E ∈ L := by
      have hm := hi _ (Ideal.mem_sup_right hg')
      rw [map_sub,map_mul] at hm
      refine cancel_jet (y:=y) (H:=inc E D) (by rw [inc_eval];exact hd)
        (show thick y (n+1) ≤ L from le_sup_right) ?_
      rw [mul_sub]
      have h₀ := L.sub_mem hm (show eqn D A ∈ L from Ideal.mem_sup_left he)
      rw [eqn,sub_sub_sub_cancel_right] at h₀
      exact h₀
    have hc : inc E (B.tile p) - p ∈ L := by
      let π := Ideal.Quotient.mkₐ E L
      have hh : π.comp ((inc E).comp B.tile) = π := by
        ext i
        cases i with
        | some i =>
          rw [AlgHom.comp_apply,AlgHom.comp_apply,show B.tile (MvPolynomial.X (some i)) =
            MvPolynomial.X i from B.unit i]
          simp [inc]
        | none =>
          rw [AlgHom.comp_apply,AlgHom.comp_apply]
          change Ideal.Quotient.mk L (inc E (aeval
            (fun i : Y => Option.elim i g MvPolynomial.X) (MvPolynomial.X none))) =
            Ideal.Quotient.mk L (W E)
          rw [aeval_X]
          exact Ideal.Quotient.eq.mpr hw
      exact Ideal.Quotient.eq.mp (DFunLike.congr_fun hh p)
    have ht := L.sub_mem (hi (B.tile p) hp) hc
    rw [sub_sub_cancel] at ht
    exact ht
  rw [←B.local_eq (base Q) x n]
  unfold localSize
  rw [B.pull_local]
  exact congrArg (fun I : Ideal (Ext E) => finrank E (Ext E ⧸ I)) hloc

end Aster71.PoleLow18
end

set_option linter.all false
set_option Elab.async false

/-! Filtered rank on the derivative graph. A layer with W exponent k
has the forced factor S^(2*k-m) when k is above m/2. Multiples of D in
this layer reduce to the preceding layer by D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.PoleLow18
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

section Subspace
variable {E U : Type} [Field E] [CommRing U] [Algebra E U]

def times (x : U) (V : Submodule E U) := V.map (LinearMap.mul E U x)

instance times_finite {x : U} {V : Submodule E U} [FiniteDimensional E V] :
    FiniteDimensional E (times x V) := by unfold times;infer_instance

theorem times_rank [IsDomain U] {x : U} (hx : x ≠ 0) (V : Submodule E U) :
    finrank E (times x V) = finrank E V :=
  (Submodule.equivMapOfInjective (LinearMap.mul E U x)
    (fun _ _ h => mul_left_cancel₀ hx h) V).finrank_eq.symm

theorem residual_rank [IsDomain U] {D x : U} (hD : D ≠ 0)
    {V M P : Submodule E U} [FiniteDimensional E V] [FiniteDimensional E M]
    (h₁ : ∀ z ∈ P, D*z ∈ V) (h₂ : ∀ z ∈ P, x*(D*z) ∈ M) :
    finrank E (M ⊔ times x V : Submodule E U) + finrank E P ≤ finrank E M + finrank E V := by
  by_cases hx : x = 0
  · have h : times x V = ⊥ := by simp [times,hx]
    rw [h,sup_bot_eq]
    have h' : times D P ≤ V := by rintro _ ⟨z,hz,rfl⟩;exact h₁ z hz
    exact Nat.add_le_add_left ((times_rank hD P).ge.trans (Submodule.finrank_mono h')) _
  have hi : times (x*D) P ≤ M ⊓ times x V := by
    rintro _ ⟨z,hz,rfl⟩
    change x*D*z ∈ M ⊓ times x V
    rw [mul_assoc]
    exact ⟨h₂ z hz,D*z,h₁ z hz,rfl⟩
  have he := Submodule.finrank_sup_add_finrank_inf_eq M (times x V)
  have hr := Submodule.finrank_mono hi
  rw [times_rank (mul_ne_zero hx hD)] at hr
  rw [times_rank hx V] at he
  omega
end Subspace

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {R : Driver E} {D A S F : Poly E} {Q : Ideal (Ext E)} {x y : Ext E ⧸ Q}
  {s v a w l m n i j k z r t : ℕ} {B : Box J}

abbrev up (Q : Ideal (Ext E)) (F : Poly E) := Ideal.Quotient.mk Q (inc E F)
abbrev pole (Q : Ideal (Ext E)) := Ideal.Quotient.mk Q (W E)

def level (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (n : ℕ) :=
  (B.view (base Q) (B.a*n/(500*l)) (B.b*n/(500*l))).map (inclusion Q).toLinearMap

def H (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (n : ℕ) := finrank E (level B l Q n)

instance level_finite : FiniteDimensional E (level B l Q n) := by unfold level;infer_instance

theorem level_iff : x ∈ level B l Q n ↔
    ∃ f ∈ B.frame E (B.a*n/(500*l)) (B.b*n/(500*l)), up Q f = x := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨f,hf,rfl⟩ := B.mem_view.mp hu
    exact ⟨f,hf,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,B.mem_view.mpr ⟨f,hf,rfl⟩,rfl⟩

theorem H_eq : H B l Q n =
    B.size (base Q) (B.a*n/(500*l)) (B.b*n/(500*l)) :=
  (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.symm

theorem H_chart (hl : 0 < l) (B : Box J) (Q : Ideal (Ext E)) (n : ℕ) :
    H B l Q (n*(500*l)) = affineHilbertFunction ((B.chart E).pull (base Q)) n := by
  rw [H_eq,←mul_assoc B.a n,←mul_assoc B.b n, Nat.mul_div_cancel _ (by omega : 0 < 500*l),
    Nat.mul_div_cancel _ (by omega : 0 < 500*l),B.size_chart]

theorem level_mono (hm : n ≤ m) : level B l Q n ≤ level B l Q m :=
  Submodule.map_mono (B.view_mono
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm))
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)))

theorem H_mono (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) : Monotone (H B l Q) :=
  fun _ _ h => Submodule.finrank_mono (level_mono h)

theorem level_mul (hl : 0 < l) (hx : x ∈ level B l Q i) (hy : y ∈ level B l Q j) :
    x*y ∈ level B l Q (i+j) := by
  obtain ⟨p,hp,rfl⟩ := level_iff.mp hx
  obtain ⟨q,hq,rfl⟩ := level_iff.mp hy
  have hb (b : ℕ) : b*i/(500*l) + b*j/(500*l) ≤ b*(i+j)/(500*l) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 500*l),add_mul,mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
  exact level_iff.mpr ⟨_,B.frame_mono (hb _) (hb _) (B.frame_mul hp hq),
    by simp only [up,map_mul]⟩

theorem level_one (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (n : ℕ) :
    (1 : Ext E ⧸ Q) ∈ level B l Q n :=
  level_iff.mpr ⟨_,B.one_frame E _ _,by simp [up]⟩

theorem level_pow (hl : 0 < l) (hx : x ∈ level B l Q i) (n : ℕ) :
    x^n ∈ level B l Q (n*i) := by
  induction n with
  | zero => rw [pow_zero];exact level_one ..
  | succ n ih => rw [pow_succ,Nat.succ_mul];exact level_mul hl ih hx

theorem level_of_cap (hs : Speeds B l s v) (ho : WeightCap (fun _ => 1) a F)
    (ht : WeightCap Fin.val w F) (ha : 500*a ≤ n*s) (hw : 500*w ≤ n*v) :
    up Q F ∈ level B l Q n := by
  have hl : 0 < 500*l := by have := hs.pos;omega
  refine level_iff.mpr ⟨F,B.mem_frame.mpr ⟨?_,?_⟩,rfl⟩
  · rw [hs.first]
    apply ho.mono
    rw [Nat.le_div_iff_mul_le hl]
    calc
      _ = l*(500*a) := by ring
      _ ≤ l*(n*s) := Nat.mul_le_mul_left _ ha
      _ = l*s*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs.horizontal
  · rw [hs.second]
    apply ht.mono
    rw [Nat.le_div_iff_mul_le hl]
    calc
      _ = l*(500*w) := by ring
      _ ≤ l*(n*v) := Nat.mul_le_mul_left _ hw
      _ = l*v*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs.vertical

/-- D and A can use the wider allowance 261. S always fits in 252. -/
structure Room (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (D A S : Poly E) : Prop where
  pos : 0 < l
  nonzero : up Q D ≠ 0
  graph : pole Q * up Q D = up Q A
  den : up Q D ∈ level B l Q 261
  num : up Q A ∈ level B l Q 261
  lastSlot : up Q S ∈ level B l Q 252

theorem room (hs : Speeds B l s v) (hs' : 161 ≤ s) (hv : 161 ≤ v)
    (hz : Data R (s/2) ((v+1)/2)) (hd : sep R ∉ base Q) (he : eqn (sep R) (num d R) ∈ Q) :
    Room B l Q (sep R) (num d R) (last R) := by
  refine ⟨hs.pos,fun h => hd (show inc E (sep R) ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp h),?_,?_,?_,?_⟩
  · rw [mul_comm]
    exact (show up Q (sep R) * pole Q = up Q (num d R) by
      unfold up pole
      rw [←map_mul]
      exact Ideal.Quotient.eq.mpr he)
  · exact level_of_cap hs hz.sep_bounds.1 hz.sep_bounds.2 (by omega) (by omega)
  · exact level_of_cap hs (hz.num_bounds d).1 (hz.num_bounds d).2 (by omega) (by omega)
  · exact level_of_cap hs hz.last_bounds.1 hz.last_bounds.2 (by omega) (by omega)

/-- Exponent of S that is present after combining W and V powers. -/
def need (m k : ℕ) := 2*k-m
def width (m k : ℕ) := 252*(m-need m k)
def factor (Q : Ideal (Ext E)) (S : Poly E) (m k : ℕ) := pole Q ^ k * up Q S ^ need m k
def layer (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m z k : ℕ) :=
  times (factor Q S m k) (level B l Q (width m k + 261*(z+1)))

def rows (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m z : ℕ) :
    ℕ → Submodule E (Ext E ⧸ Q)
  | 0 => layer B l Q S m z 0
  | k+1 => rows B l Q S m z k ⊔ layer B l Q S m z (k+1)

instance layer_finite : FiniteDimensional E (layer B l Q S m z k) := by unfold layer;infer_instance
instance rows_finite : FiniteDimensional E (rows B l Q S m z k) := by
  induction k with
  | zero => rw [rows];infer_instance
  | succ k ih => rw [rows];infer_instance

theorem inside_rows (h : i ≤ k) : layer B l Q S m z i ≤ rows B l Q S m z k := by
  induction k with
  | zero => rw [show i=0 by omega,rows]
  | succ k ih =>
    rw [rows]
    rcases eq_or_lt_of_le h with he|he
    · rw [he];exact le_sup_right
    exact (ih (by omega)).trans le_sup_left

theorem Room.reduction (h : Room B l Q D A S) (hk : k+1 ≤ m)
    (hx : x ∈ level B l Q (width m (k+1)+261*z)) :
    factor Q S m (k+1) * (up Q D*x) ∈ rows B l Q S m z k := by
  let j := need m (k+1)-need m k
  have hsum : need m k+j = need m (k+1) := by unfold j need;omega
  have hn : 252*j+(261+(width m (k+1)+261*z)) ≤ width m k + 261*(z+1) := by
    unfold width j need
    omega
  have hy := level_mul h.pos (level_pow h.pos h.lastSlot j) (level_mul h.pos h.num hx)
  apply inside_rows (le_refl k)
  refine ⟨_,level_mono (by rw [mul_comm j];exact hn) hy,?_⟩
  change factor Q S m k * _ = _
  rw [factor,factor,←hsum,pow_add,pow_succ,←h.graph]
  ring

theorem Room.bound [Q.IsPrime] (h : Room B l Q D A S) (hk : k ≤ m) (z : ℕ) :
    finrank E (rows B l Q S m z k) +
        ∑ i ∈ range k, H B l Q (width m (i+1)+261*z) ≤
      H B l Q (252*m+261*(z+1)) + ∑ i ∈ range k, H B l Q (width m (i+1)+261*(z+1)) := by
  induction k with
  | zero =>
    have he : factor Q S m 0 = 1 := by simp [factor,need]
    rw [rows,layer,he,times_rank one_ne_zero,
      show width m 0 = 252*m by unfold width need;omega]
    simp [H]
  | succ k ih =>
    have step := residual_rank (M:=rows B l Q S m z k)
      (V:=level B l Q (width m (k+1)+261*(z+1)))
      (P:=level B l Q (width m (k+1)+261*z)) h.nonzero
      (fun _ hx => level_mono (by omega) (level_mul h.pos h.den hx))
      (fun _ hx => h.reduction hk hx)
    rw [rows,sum_range_succ,sum_range_succ]
    simp only [layer,H] at *
    have hb := ih (by omega)
    omega

/-- Products of chart slots, before collecting equal powers of W. -/
inductive Cover (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m : ℕ) :
    (Ext E ⧸ Q) → Prop
  | single (r j : ℕ) (x : Ext E ⧸ Q) (hr : 2*r+j ≤ m)
      (hx : x ∈ level B l Q (252*(m-j))) :
      Cover B l Q S m (pole Q ^ r * (up Q S * pole Q)^j * x)
  | add {x y : Ext E ⧸ Q} (hx : Cover B l Q S m x) (hy : Cover B l Q S m y) :
      Cover B l Q S m (x+y)

namespace Cover
theorem mul_single (hl : 0 < l) (hx : Cover B l Q S m x) (hr : 2*r+j ≤ n)
    (hy : y ∈ level B l Q (252*(n-j))) :
    Cover B l Q S (m+n) (x * (pole Q ^ r * (up Q S*pole Q)^j * y)) := by
  induction hx with
  | single p q u hp hu =>
    have hz := single (S:=S) (m:=m+n) (p+r) (q+j) (u*y)
      (by omega) (level_mono (by omega) (level_mul hl hu hy))
    rw [pow_add,pow_add] at hz
    convert hz using 1
    ring
  | add _ _ ih iq => rw [add_mul];exact ih.add iq

theorem mul (hl : 0 < l) (hx : Cover B l Q S m x) (hy : Cover B l Q S n y) :
    Cover B l Q S (m+n) (x*y) := by
  induction hy with
  | single r j u hr hu => exact mul_single hl hx hr hu
  | add _ _ ih iq => rw [mul_add];exact ih.add iq

theorem collect (hl : 0 < l) (hS : up Q S ∈ level B l Q 252) (hx : Cover B l Q S m x) (z : ℕ) :
    x ∈ rows B l Q S m z m := by
  induction hx with
  | single r j u hr hu =>
    let k := r+j
    have hk : k ≤ m := by unfold k;omega
    have hj : need m k ≤ j := by unfold need k;omega
    let p := j-need m k
    have hj' : need m k+p=j := by unfold p;omega
    have hv := level_mul hl (level_pow hl (show up Q S ∈ level B l Q 252 from by
      exact hS) p) hu
    have hw : p*252+252*(m-j) ≤ width m k+261*(z+1) := by unfold width;omega
    apply inside_rows hk
    refine ⟨_,level_mono hw hv,?_⟩
    change factor Q S m k * _ = _
    rw [factor,show k = r+j from rfl,pow_add,mul_pow]
    have he : up Q S ^ need m k * up Q S ^ p = up Q S ^ j := by rw [←pow_add,hj']
    rw [←he]
    ring
  | add _ _ ih iq => exact Submodule.add_mem _ ih iq

theorem slot (hl : 0 < l) (i : Slots B l) :
    Cover B l Q (last R) (500*l) (Ideal.Quotient.mk Q ((chart B hl R).tile (MvPolynomial.X i))) := by
  have he : (chart B hl R).tile (MvPolynomial.X i) = tile B l R i := aeval_X ..
  rw [he]
  cases i with
  | inr j =>
    have h := single (S:=last R) (m:=500*l) 0 j.val 1 (by omega)
      (level_one B l Q (252*(500*l-j.val)))
    simpa [tile,V,up,pole] using h
  | inl z =>
    obtain ⟨p,i⟩ := z
    have hm : monomial p.val 1 ∈ B.frame E (B.a*252) (B.b*252) := by
      rw [Box.frame,mem_restrictSupport_iff]
      rw [support_monomial,ite_eq_right one_ne_zero,Finset.coe_singleton,Set.singleton_subset_iff]
      exact p.property
    have hz : up Q (monomial p.val 1) ∈ level B l Q (252*(500*l-0)) := by
      apply level_iff.mpr
      rw [Nat.sub_zero,←mul_assoc B.a 252,←mul_assoc B.b 252,Nat.mul_div_cancel _ (by omega : 0 < 500*l),
        Nat.mul_div_cancel _ (by omega : 0 < 500*l)]
      exact ⟨_,hm,rfl⟩
    have h := single (S:=last R) (m:=500*l) i.val 0 _ (by omega) hz
    simpa [tile,up,pole,mul_comm] using h

theorem polynomial (hl : 0 < l) {p : MvPolynomial (Slots B l) E} (hp : p.totalDegree ≤ n) :
    Cover B l Q (last R) (n*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile p)) := by
  refine degree_induct (fun k f =>
    Cover B l Q (last R) (k*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile f))) ?_ ?_ ?_ hp
  · intro k c
    have hh : up Q (C c) ∈ level B l Q (252*(k*(500*l)-0)) := by
      exact level_iff.mpr ⟨_,B.mem_frame.mpr ⟨(WeightCap.const c).mono (Nat.zero_le _),
        (WeightCap.const c).mono (Nat.zero_le _)⟩,rfl⟩
    have h := single (S:=last R) (m:=k*(500*l)) 0 0 _ (by omega) hh
    rw [show (chart B hl R).tile (C c) = C c from (chart B hl R).tile.commutes c]
    simpa [up,inc] using h
  · intro k p q hp hq
    rw [map_add,map_add]
    exact hp.add hq
  · intro k p i hp
    rw [map_mul,map_mul,Nat.succ_mul]
    exact mul hl hp (slot hl i)

end Cover

def graph_view (hl : 0 < l) (R : Driver E) (Q : Ideal (Ext E)) (n : ℕ) :=
  (quotientDegreeLE ((chart B hl R).pull Q) n).map ((chart B hl R).factor Q).toLinearMap

instance graph_finite {hl : 0 < l} :
    FiniteDimensional E (graph_view (B:=B) hl R Q n) := by unfold graph_view;infer_instance

def graphH (B : Box J) (hl : 0 < l) (R : Driver E) (Q : Ideal (Ext E)) (n : ℕ) :=
  affineHilbertFunction ((chart B hl R).pull Q) n

theorem graphH_rank (hl : 0 < l) (R : Driver E) (Q : Ideal (Ext E)) (n : ℕ) :
    graphH B hl R Q n = finrank E (graph_view (B:=B) hl R Q n) :=
  (Submodule.equivMapOfInjective ((chart B hl R).factor Q).toLinearMap
    ((chart B hl R).factor_bij Q).1 _).finrank_eq

theorem graphH_lower (hl : 0 < l) (B : Box J) (R : Driver E) (Q : Ideal (Ext E)) (n : ℕ) :
    affineHilbertFunction ((B.chart E).pull (base Q)) (252*n) ≤ graphH B hl R Q n := by
  rw [← B.size_chart,graphH_rank]
  have hle : (B.view (base Q) (B.a*(252*n)) (B.b*(252*n))).map
      (inclusion Q).toLinearMap ≤ graph_view (B:=B) hl R Q n := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,hp,rfl⟩ := B.mem_view.mp hx
    obtain ⟨hp₁,hp₂⟩ := B.mem_frame.mp hp
    obtain ⟨g,hg,he⟩ := chart_base B (R:=R) hl hp₁ hp₂ (r:=0) (by omega)
    rw [pow_zero,mul_one] at he
    refine ⟨_,mk_mem_quotientDegreeLE hg,?_⟩
    change Ideal.Quotient.mk Q ((chart B hl R).tile g) = Ideal.Quotient.mk Q (inc E p)
    rw [he]
  exact (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.trans_le
    (Submodule.finrank_mono hle)

theorem Room.raw [Q.IsPrime] (h : Room B l Q D A (last R)) (n z : ℕ) :
    graphH B h.pos R Q n + ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+261*z) ≤
      H B l Q (252*(n*(500*l))+261*(z+1)) +
      ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+261*(z+1)) := by
  have hle : graph_view (B:=B) h.pos R Q n ≤ rows B l Q (last R) (n*(500*l)) z (n*(500*l)) := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hu
    exact Cover.collect h.pos h.lastSlot (Cover.polynomial h.pos hp) z
  rw [graphH_rank]
  exact (Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans (h.bound le_rfl z)

theorem Room.telescope [Q.IsPrime] (h : Room B l Q D A (last R)) (n z : ℕ) :
    z*graphH B h.pos R Q n + ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)) ≤
      z*H B l Q (252*(n*(500*l))+261*z) +
      ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+261*z) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hm := Nat.mul_le_mul_left z (H_mono B l Q
      (show 252*(n*(500*l))+261*z ≤ 252*(n*(500*l))+261*(z+1) by omega))
    have hs := h.raw n z
    rw [Nat.succ_mul z,Nat.succ_mul z]
    omega

end Aster71.PoleLow18
end

set_option linter.all false
set_option Elab.async false

/-! A common shift of all layers makes the lost ranks telescope before
we round to the original chart. This removes the need to control any
quasipolynomial of the fractional degree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.PoleLow18
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical

section Estimates
open Polynomial
variable {P : Polynomial ℚ}

theorem eval_quad (h : P.natDegree ≤ 2) (x : ℚ) :
    P.eval x = P.coeff 2*x^2 + P.coeff 1*x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 3 by omega)]
  simp [sum_range_succ]
  ring

theorem eval_line (h : P.natDegree ≤ 1) (x : ℚ) :
    P.eval x = P.coeff 1*x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 2 by omega)]
  simp [sum_range_succ]
  ring

theorem coeff_quad_le (h : P.natDegree ≤ 2) {a b c : ℚ}
    (he : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) ≤ a*(n:ℚ)^2+b*n+c) :
    P.coeff 2 ≤ a := by
  let M := Polynomial.monomial 2 a + Polynomial.monomial 1 b + Polynomial.C c
  have hm : M.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le ..).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_add_le ..).trans
      (max_le (Polynomial.natDegree_monomial_le _) ((Polynomial.natDegree_monomial_le _).trans (by decide)))
  have hh : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) ≤ M.eval (n:ℚ) := by
    simpa only [M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
  have ht := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le h hm hh
  simpa [M,Polynomial.coeff_monomial] using ht

theorem coeff_line_ge (h : P.natDegree ≤ 1) {a b : ℚ}
    (he : ∀ᶠ n : ℕ in atTop, a*(n:ℚ)+b ≤ P.eval (n:ℚ)) :
    a ≤ P.coeff 1 := by
  let M := Polynomial.monomial 1 a + Polynomial.C b
  have hm : M.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le ..).trans (max_le (Polynomial.natDegree_monomial_le _) (by simp))
  have hh : ∀ᶠ n : ℕ in atTop, M.eval (n:ℚ) ≤ P.eval (n:ℚ) := by
    simpa only [M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
  have ht := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm h hh
  simpa [M,Polynomial.coeff_monomial] using ht

theorem ramp_sum (n : ℕ) :
    (∑ i ∈ range n, ((n:ℚ) - i - 1)) = n*(n-1:ℚ)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have hh : ∑ i ∈ range n, ((n:ℚ)+1-i-1) =
        ∑ i ∈ range n, (((n:ℚ)-i-1)+1) := by
      exact sum_congr rfl fun i _ => by ring
    rw [hh,sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul]
    ring

theorem area (n : ℕ) :
    (∑ i ∈ range (n+n), (width (n+n) (i+1) : ℚ)) ≤ 252*3*((n+n:ℕ):ℚ)^2/4 := by
  rw [sum_range_add]
  have hf : (∑ i ∈ range n, (width (n+n) (i+1) : ℚ)) = n*(252*(n+n:ℚ)) := by
    have hh (i : ℕ) (hi : i ∈ range n) : width (n+n) (i+1) = 252*(n+n) := by
      have := mem_range.mp hi
      unfold width need
      omega
    rw [sum_congr rfl (fun i hi => Nat.cast_inj (R:=ℚ) |>.mpr (hh i hi)),sum_const,card_range,nsmul_eq_mul]
    push_cast
    rfl
  have ht : (∑ i ∈ range n, (width (n+n) (n+i+1) : ℚ)) =
      504*(∑ i ∈ range n, ((n:ℚ)-i-1)) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have he := mem_range.mp hi
    have hh : width (n+n) (n+i+1) = 504*(n-(i+1)) := by unfold width need;omega
    rw [hh,Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hf,ht,ramp_sum]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℚ) n]

/-- Bound the error of one long difference. Only finitely many initial
values can be off the Hilbert polynomial. -/
theorem difference {f : ℕ → ℕ} (hm : Monotone f) (hp : P.natDegree ≤ 2)
    (he : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) = (f n:ℚ)) :
    ∃ d : ℚ, ∀ n : ℕ, (f (n+26101):ℚ) ≤ (f n:ℚ) + 2*P.coeff 2*26101*n + d := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  let D := fun n : ℕ => (f (n+26101):ℚ) - f n - 2*P.coeff 2*26101*n
  let u := P.coeff 2 * 26101^2 + P.coeff 1 * 26101
  refine ⟨max u (∑ i ∈ range k, |D i|),fun n => ?_⟩
  by_cases h : n < k
  · have hh : |D n| ≤ ∑ i ∈ range k, |D i| :=
      single_le_sum (f:=fun i => |D i|) (fun _ _ => abs_nonneg _) (mem_range.mpr h)
    have hx := (le_abs_self (D n)).trans (hh.trans (le_max_right u _))
    unfold D at hx ⊢
    linarith only [hx]
  have h₁ := hk n (by omega)
  have h₂ := hk (n+26101) (by omega)
  rw [←h₁,←h₂,eval_quad hp,eval_quad hp]
  push_cast
  have hh := le_max_left u (∑ i ∈ range k, |D i|)
  unfold u at hh ⊢
  linarith only [hh]

end Estimates

local notation "J" => Fin 4
local notation "Y" => Option J
variable {E : Type} [Field E] {Q : Ideal (MvPolynomial Y E)}
  {R : Driver E} {D A : MvPolynomial J E} {B : Box J} {l : ℕ}

theorem H_diff (hl : 0 < l) (hd : dim (base Q) = 2) (B : Box J) :
    ∃ d : ℚ, ∀ t : ℕ, (H B l Q (t+261*(100*(500*l))):ℚ) ≤
      H B l Q t + (2 * coeff (B.chart E) (base Q) 2 * 26101 / (500*l:ℚ))*t + d := by
  let P := (B.chart E).pull (base Q)
  have hm : Monotone (affineHilbertFunction P) := by
    intro i j h
    unfold P
    rw [←H_chart hl,←H_chart hl]
    exact H_mono B l Q (Nat.mul_le_mul_right _ h)
  have hp : dim P = 2 := ((B.chart E).dimension (base Q)).trans hd
  obtain ⟨d,h⟩ := difference hm hp.le (eventually_eval_affineHilbertPolynomial P)
  refine ⟨d,fun t => ?_⟩
  let n := t/(500*l)
  have h₁ : n*(500*l) ≤ t := Nat.div_mul_le_self ..
  have h₂ : t < (n+1)*(500*l) := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ (by omega)
  have hu := H_mono B l Q
    (show t+261*(100*(500*l)) ≤ (n+26101)*(500*l) by
      rw [add_mul] at h₂ ⊢
      omega)
  have hv := H_mono B l Q h₁
  rw [H_chart hl] at hu hv
  let c := coeff (B.chart E) (base Q) 2
  have hc : 0 ≤ c := coeff_nonneg hd.le
  have ht : (n:ℚ) ≤ t/(500*l:ℚ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h₁
  have hz := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*c*26101 by positivity)
  rw [←mul_div_assoc,mul_comm (2*c*26101) (t:ℚ),mul_div_assoc,mul_comm (t:ℚ)] at hz
  exact (Nat.cast_le.mpr hu).trans ((h n).trans
    (add_le_add (add_le_add (Nat.cast_le.mpr hv) hz) le_rfl))

theorem fraction_bound {N m n : ℕ} (hN : 0 < N) (hm : m = n*N)
    (h2 : ∃ z, m=z+z) {c d b u f : ℚ} (hc : 0 ≤ c)
    (hs : (100*N:ℚ)*f ≤
      (100*N:ℚ)*(c*(252*n+26100:ℚ)^2+b*(252*n+26100:ℚ)+u) +
      (2*c*26101/N)*(∑ i ∈ range m,(width m (i+1):ℚ)) + m*d) :
    f ≤ (162200*c)*(n:ℚ)^2 +
        (2*c*252*26100 + b*252+d/100)*(n:ℚ) +
        (c*26100^2 + b*26100+u) := by
  have hw : (∑ i ∈ range m,(width m (i+1):ℚ)) ≤ 252*3*(m:ℚ)^2/4 := by
    obtain ⟨z,hz⟩ := h2
    rw [hz]
    exact area z
  have ht := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*c*26101/(N:ℚ) by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (100*N:ℚ))
  refine hs.trans ?_
  refine (add_le_add (add_le_add le_rfl ht) le_rfl).trans ?_
  rw [hm,Nat.cast_mul]
  have he : (2*c*26101/N)*(252*3*((n:ℚ)*N)^2/4) =
      2*c*26101*252*3*(n:ℚ)^2*N/4 := by
    field_simp
    <;> ring
  rw [he]
  linarith only [show 0 ≤ c*(n:ℚ)^2*N by positivity]

theorem Room.estimate [Q.IsPrime] (h : Room B l Q D A (last R))
    (hd : dim (base Q) = 2) :
    ∃ a b : ℚ, ∀ᶠ n : ℕ in atTop, (graphH B h.pos R Q n : ℚ) ≤
      (162200*coeff (B.chart E) (base Q) 2)*(n:ℚ)^2+a*n+b := by
  let N := 500*l
  let T := 100*N
  let p := affineHilbertPolynomial ((B.chart E).pull (base Q))
  let c := coeff (B.chart E) (base Q) 2
  have hc : 0 ≤ c := coeff_nonneg hd.le
  have hp : p.natDegree ≤ 2 := ((B.chart E).dimension _).trans_le hd.le
  have hl := h.pos
  have hN : 0 < N := by unfold N;omega
  obtain ⟨d,hf⟩ := H_diff h.pos hd B
  refine ⟨2*c*252*26100+p.coeff 1*252+d/100,
    c*26100^2+p.coeff 1*26100+p.coeff 0,?_⟩
  obtain ⟨r,hr⟩ := eventually_atTop.1 (eventually_eval_affineHilbertPolynomial
    ((B.chart E).pull (base Q)))
  filter_upwards [eventually_ge_atTop r] with n hn
  let m := n*N
  have hm : ∃ z,m=z+z := ⟨n*(250*l),by unfold m N;ring⟩
  refine fraction_bound (N:=N) (m:=m) hN rfl hm hc ?_
  have ht := h.telescope n T
  have hv : (H B l Q (252*m+261*T):ℚ) =
      c*(252*n+26100:ℚ)^2+p.coeff 1*(252*n+26100:ℚ)+p.coeff 0 := by
    rw [show 252*m+261*T = (252*n+26100)*(500*l) by unfold m T N;ring,H_chart h.pos,
        ←hr _ (show r ≤ 252*n+26100 by omega)]
    rw [eval_quad hp]
    push_cast
    rfl
  have hsum : (∑ i ∈ range m,(H B l Q (width m (i+1)+261*T):ℚ)) ≤
      ∑ i ∈ range m, ((H B l Q (width m (i+1)):ℚ) +
        (2*c*26101/(N:ℚ))*(width m (i+1):ℚ)+d) := by
    refine sum_le_sum fun i hi => ?_
    have h' := hf (width m (i+1))
    simpa only [T,N,Nat.cast_mul,Nat.cast_ofNat] using h'
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
  have ht' : (T:ℚ)*graphH B h.pos R Q n + (∑ i ∈ range m, (H B l Q (width m (i+1)):ℚ)) ≤
      T*(H B l Q (252*m+261*T):ℚ) +
      ∑ i ∈ range m, (H B l Q (width m (i+1)+261*T):ℚ) := by
    exact_mod_cast ht
  rw [hv] at ht'
  rw [show (100:ℚ)*N = T by unfold T;push_cast;rfl]
  linarith only [ht',hsum]

theorem Room.upper [Q.IsPrime] (h : Room B l Q D A (last R))
    (hd : dim (base Q) = 2) (hq : dim Q = 2) :
    coeff (chart B h.pos R) Q 2 ≤ 162200 * coeff (B.chart E) (base Q) 2 := by
  obtain ⟨a,b,he⟩ := h.estimate hd
  let I := (chart B h.pos R).pull Q
  have hi : (affineHilbertPolynomial I).natDegree ≤ 2 :=
    ((chart B h.pos R).dimension Q).trans_le hq.le
  apply coeff_quad_le hi (b:=a) (c:=b)
  filter_upwards [he,eventually_eval_affineHilbertPolynomial I] with n hn hl
  rw [hl]
  exact hn

theorem lower (hl : 0 < l) (B : Box J) (R : Driver E)
    (hd : dim (base Q) = 1) (hq : dim Q = 1) :
    251 * coeff (B.chart E) (base Q) 1 ≤ coeff (chart B hl R) Q 1 := by
  let I := (chart B hl R).pull Q
  let P := (B.chart E).pull (base Q)
  have hi : (affineHilbertPolynomial I).natDegree ≤ 1 :=
    ((chart B hl R).dimension Q).trans_le hq.le
  have hp : (affineHilbertPolynomial P).natDegree ≤ 1 :=
    ((B.chart E).dimension _).trans_le hd.le
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num : (251:ℚ) ≤ 252)
    (coeff_nonneg (B:=B.chart E) hd.le)) ?_
  apply coeff_line_ge hi (b:=(affineHilbertPolynomial P).coeff 0)
  obtain ⟨r,hr⟩ := eventually_atTop.1 (eventually_eval_affineHilbertPolynomial P)
  filter_upwards [eventually_ge_atTop r,eventually_eval_affineHilbertPolynomial I] with n hn he
  have ht := hr (252*n) (by omega)
  rw [eval_line hp] at ht
  push_cast at ht
  rw [he]
  have hu : (affineHilbertFunction P (252*n):ℚ) ≤ affineHilbertFunction I n :=
    Nat.cast_le.mpr (graphH_lower hl B R Q n)
  change 252*(affineHilbertPolynomial P).coeff 1*n+(affineHilbertPolynomial P).coeff 0 ≤ _
  linarith only [ht,hu]

end Aster71.PoleLow18
end

set_option linter.all false
set_option Elab.async false

/-!
The graph of the fourth derivative gives a second chart on each regular
surface. This file works in the original chart. A graph cut that exceeds
its budget supplies a curve with half the graph threshold in this chart
and a string of vanishing derivatives of the shifted determinant. These are
the only two inputs needed from the graph in the curve argument.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {R H : MvPolynomial Coord E} {s v l r : ℕ}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem graph_window {a b : ℚ} {m : ℕ}
    (ha : 0 < a) (ha' : a ≤ 1921000) (hm : a ≤ 251*m)
    (hb : 40000 ≤ b) (hb' : b ≤ 5000*a) :
    ∃ n c k j : ℕ, 2*n ≤ k*161 ∧ k+j ≤ 39000 ∧ j ≤ 33630 ∧ c ≤ m ∧ c ≤ n/4 ∧
      (n:ℚ)*a < j*b ∧ ((n:ℚ)*b+1 < c*(n:ℚ)^2/3 ∨
        c ≤ n/20 ∧ (n:ℚ)*b+1 < 19*c*(n:ℚ)^2/40) := by
  by_cases hhi : 1200*a ≤ b
  · refine ⟨2935000,min m 146750,36500,2450,by decide,by decide,by decide,
      min_le_left _ _,by omega,?_,?_⟩
    · push_cast;linarith
    right
    refine ⟨by omega,?_⟩
    rcases le_total m 146750 with h|h
    · rw [min_eq_left h];push_cast;linarith
    rw [min_eq_right h];push_cast;linarith
  by_cases hmid : 550*a ≤ b
  · refine ⟨640000,min m 32000,14000,1200,by decide,by decide,by decide,
      min_le_left _ _,by omega,?_,?_⟩
    · push_cast;linarith
    right
    refine ⟨by omega,?_⟩
    rcases le_total m 32000 with h|h
    · rw [min_eq_left h];push_cast;linarith
    rw [min_eq_right h];push_cast;linarith
  let t := min 108000 ⌊8400*b/a⌋₊
  have ht : t ≤ 108000 := min_le_left _ _
  have hta : (t:ℚ)*a ≤ 8400*b :=
    (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (by have : 0 < b := (by linarith); positivity)))
  have hlo : 174 ≤ (t:ℚ) := by
    have hh : (174:ℚ) ≤ 8400*b/a := (le_div_iff₀ ha).mpr (by linarith)
    exact_mod_cast (le_min (by decide : 174 ≤ 108000) (Nat.le_floor hh))
  have hm' : 3*b+3 < 4*(t:ℚ)*m ∧ 3*b+3 < 4*(t:ℚ)*t := by
    have hx := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
    rcases le_total 108000 ⌊8400*b/a⌋₊ with hh|hh
    · have he : (t:ℚ) = 108000 := by rw [show t = 108000 from min_eq_left hh];norm_num
      rw [he] at hx ⊢
      constructor <;> linarith
    have hh' := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (8400*b/a))
    rw [show ⌊8400*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
    have hta' := mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
    have ht' := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
    constructor <;> linarith
  refine ⟨4*t,min m t,5370,33630,by omega,by decide,by decide,min_le_left _ _,by omega,?_,?_⟩
  · push_cast; linarith
  left
  have hc : 3*b+3 < 4*(t:ℚ)*(min m t:ℕ) := by
    rcases le_total m t with h|h
    · rw [min_eq_left h];exact hm'.1
    rw [min_eq_right h];exact hm'.2
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hlo,mul_lt_mul_of_pos_left hc (show (0:ℚ)<t by linarith)]

theorem graph_tangent_mid [CharP E 2130706433] [Infinite E] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hi : I.IsPrime) (hd : dim I = 2)
    (hip : I ≤ P) (ht : Tangent D I) (hr : Prime R) (hm : R ∈ I)
    (hr' : pderiv 3 R ≠ 0) (h₀ : R.totalDegree ≤ 251)
    (hh : H ∈ I) (hh' : pderiv 3 H ∉ I)
    (ha : affineDegree I ≤ 1921000)
    (hz : 40000 ≤ affineDegree P) (hx : affineDegree P ≤ 5000*affineDegree I)
    (hs : 161 ≤ s) (hv : 161 ≤ v) (hf : 39000 ≤ r) : Tangent D P := by
  have he := Projection.base_dim hi hd hh hh'
  have hb : (Projection.base I).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨p,hp,hp'⟩ := Projection.prime_surface hb he
  have hp₀ : Projection.lower E p ∈ I := by
    change p ∈ Projection.base I
    rw [hp'];exact Ideal.mem_span_singleton_self _
  have hp₁ : Projection.lower E p ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
  have hbound : affineDegree I ≤ 251*p.totalDegree := by
    apply (joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
    exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
      (by positivity) (by norm_num)
  obtain ⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩ :=
    graph_window (affineDegree_pos hi.ne_top) ha hbound hz hx
  have hne : T.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    apply h.excess
    exact load_unit h.dim_eq (by rw [hh,card_empty,Nat.cast_zero]; positivity)
  obtain ⟨z,hz⟩ := hne
  have hsmall := curve_section_bound h.prime h.dim_eq (h.sites z hz) n
  have hlarge : (n:ℚ)*affineDegree P+1 <
      (affineHilbertFunction (Ideal.span {p}) n:ℚ) := by
    rcases hspace with h₀|⟨hd₀,h₀⟩
    · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
    exact h₀.trans_le (section_deep hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from h.dim_eq] at hlarge
  norm_num [Nat.factorial] at hlarge
  rw [←hp'] at hlarge
  have hrank := ((Nat.cast_le.mpr (Projection.base_bound P n) :
      (affineHilbertFunction (Projection.base P) n:ℚ) ≤ affineHilbertFunction P n).trans
      hsmall).trans_lt hlarge
  have hsub : Projection.base I ≤ Projection.base P := fun _ hg => hip hg
  obtain ⟨g,hg,hg',hdg⟩ := shrink_section hsub (Nat.cast_lt.mp hrank)
  let L := Projection.lower E g
  have hdg' : L.totalDegree ≤ n := (totalDegree_rename_le _ _).trans hdg
  have hcost : Tariff B s v L k := by
    have hk : 2*n ≤ k*s := hn.trans (Nat.mul_le_mul_left k hs)
    have hk' : 2*n ≤ k*v := hn.trans (Nat.mul_le_mul_left k hv)
    constructor
    · rw [h.speeds.first]
      exact WeightCap.of_total (by omega)
    rw [h.speeds.second]
    have hcap : WeightCap (fun i : Fin 3 => i.val) (g.totalDegree*2) g :=
      weight_ordinary (k:=2) (fun i : Fin 3 => show i.val ≤ 2 by omega) g
    apply (hcap.mono (show g.totalDegree*2 ≤ k*v by omega)).substitute (Projection.lower E).toRingHom
    · intro x
      change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
      rw [rename_C];exact WeightCap.const _
    intro i
    change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
    rw [rename_X];exact WeightCap.var _
  have hc' : Still D P j₁ L := h.still hcost (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
  apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L ∉ I from hg') hc' (by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
    (affineDegree_pos hi.ne_top).le) ht'

end Aster71.Trace
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem nnb8 [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 161 ≤ s) (hv : 161 ≤ v) (hf : 39000 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=2640) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg

end Aster71.Trace
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}

theorem Trace.nna4 [CharP E 2130706433] (h : Trace B₀ D T j₀ l s v₀ 39000)
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 75318)
    (hs : 161 ≤ s) (hv : 161 ≤ v₀) (hs' : s ≤ 395) (hl : l ≤ 34000)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1921000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 251)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G)
    (hstill : Still (M.differential d) D (5951*(r.x-18826)) (M.check d b ι u n r.x)) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D := by
  let H := M.check d b ι u n r.x
  obtain ⟨hb,hx,hx',_⟩ := hr.bounds
  change b.d ≤ 18826 at hb
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ H (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hc := Motion.controlled h₁ h₂ hreg
  have hc' := hr.charges.1
  change r.wt b.d < r.surface * (r.x - 18826) at hc'
  generalize hδ : (18826:ℕ) = δ at hc' hb hstill
  let t := r.x-δ
  have ht' : 0 < t := by unfold t;omega
  have hlen : 5951*t < 2130706433 := by unfold t;omega
  have hw : r.wt b.d ≤ 75318*t :=
    hc'.le.trans (Nat.mul_le_mul_right t hmax)
  refine ⟨by simpa using hstill 0 (by omega),?_⟩
  by_cases hz : affineDegree D ≤ 40000
  · exact h.nnb8 hc hz hs hv (by decide) (by omega) hjet.values
  by_cases hmid : affineDegree D ≤ 5000*affineDegree G
  · exact h.graph_tangent_mid hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
      (le_of_not_ge hz) hmid hs hv (by decide)
  refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
  have hcost : H.totalDegree ≤ 5951*t*5000 := by
    have hh := hfee.first
    rw [h.speeds.first] at hh
    exact (total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
  calc
    _ ≤ ((5951*t*5000:ℕ):ℚ)*affineDegree G :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
    _ = ((5951*t:ℕ):ℚ)*(5000*affineDegree G) := by push_cast;ring
    _ < _ := mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)

end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem Trace.nm99 (h : Trace B₀ D T j₀ l s v₀ 39000)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hlaw : R ∈ D) (hsep : pderiv 3 R ∉ D)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hsp : (scalarMotion d R).Small B₀.T 213)
    (htan : Tangent ((scalarMotion d R).differential d) D)
    (hsing : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ D)
    (haux : ∃ S ∈ D, active S 2 ∧ ∀ z ∈ T, eval (j₀ z) (pderiv 2 S) ≠ 0)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 34000) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 0) :
    False := by
  have hl' := h.speeds.pos
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point D h.prime
  have hD : φ (scalarMotion d R).D ≠ 0 := by
    have h₀ : φ (pderiv 3 R) ≠ 0 := hsep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh htan hD (by rw [Aster71.scalar_rate,map_mul])
  have hm : ∀ a, φ (MvPolynomial.X 0) ≠ baseMap φ a := by
    intro a ha'
    have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr ha'
    have he (z : K) (hz : z ∈ T) : j₀ z 0 = a := by
      have h' := h.sites z hz _ hx
      rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
    have ht : T.card ≤ 1 := card_le_one.mpr fun z hz y hy => hjet.values hz hy
      ((he z hz).trans (he y hy).symm)
    refine h.excess (load_unit h.dim_eq ?_)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show T.card*l ≤ 39000 from
      (Nat.mul_le_mul_right l ht).trans (by omega))
  obtain ⟨hd',hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=b) hjet.constant hjet.unit
    hjet.char hjet.fresh hm (by omega : b.d < r.x) (by omega : 2*r.x ≤ n)
    (RingHom.mem_ker.mp hsing)
  let g : Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x :=
    ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase hjet rfl hreg hs h.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 1 (4*L) := by
    refine g.orbit_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
      (fun i hi' => by rw [hi];omega) (by decide : 0 < 213) hlaw hR hcut h.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t := by
    obtain ⟨S,hS,hA,hV⟩ := haux
    refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
    have hi' := (hreg z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm' := hg.mass h.prime h.dim_eq (by decide) he hu
    (b:=45*L) (by
      norm_num [Nat.factorial]
      linarith only [hp])
  apply h.excess
  refine cap_mono hm' (fun _ => le_rfl) ?_
  obtain ⟨w,hw⟩ := h3
  have hw' : 0 < w := by omega
  have hbase' : L * (w:ℚ)^1 ≤ coeff (B₀.chart E) (RingHom.ker φ) 1 := by
    apply Box.grow_coeff hw' _ _ h.dim_eq
    · exact fun i => (Nat.mul_le_mul_right _ (show w ≤ l*v₀ from
        (show w ≤ l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
    intro i
    rw [hi,mul_comm]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rw [←hw]
    exact (Nat.le_mul_of_pos_right l hv).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
  rw [pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
  push_cast
  linarith only [show 0 < L*(w:ℚ) by positivity]

end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

theorem Trace.nm98 [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75318) (hl : l ≤ 34000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 161 ≤ s) (hv : 161 ≤ v₀) (hs' : s ≤ 395)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1921000)
    {M : Motion E Coord} (h₀ : M.value = 0)
    (ht : Tangent (M.differential d) G)
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hm : ∀ z ∈ T, M.Regular d (j₀ z))
    (hM : Normal d M) (hcros : Parallel d G M (scalarMotion d R))
    (hsp : (scalarMotion d R).Small B₀.T 213)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 251)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hV : V ∉ Ideal.span {U}) (hV' : V ∈ G)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V)
    (hL : ∀ z ∈ T, eval (j₀ z) L ≠ 0)
    (haux : ∃ S ∈ G, active S 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 S) ≠ 0)
    (hsep : ∀ J : Ideal (MvPolynomial Coord E), J.IsPrime → dim J = 2 → R ∈ J →
      pderiv 3 R ∉ J → Tangent ((scalarMotion d R).differential d) J →
      U ∈ J → V ∈ J → L ∉ J → J ≤ G)
    (hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G)
    (hle : G ≤ D) (h : Trace B₀ D (incident D T j₀) j₀ l s v₀ 39000)
    (hnc : M.check d b ι (ν Polynomial.X) n r.x ∉ G)
    (hstill : Still (M.differential d) D (5951*(r.x-18826))
      (M.check d b ι (ν Polynomial.X) n r.x)) :
    False := by
  let U₁ := incident D T j₀
  have hY : U₁ ⊆ T := incident_sub
  have hj := hjet.sub hY (le_refl 3)
  have hex := h.excess
  have hdim := h.dim_eq
  have hy : U₁.Nonempty := by
    by_contra! hh
    exact hex (load_unit hdim (by change (U₁.card:ℚ) ≤ _;rw [hh,card_empty,Nat.cast_zero];positivity))
  obtain ⟨y,hy⟩ := hy
  have hz := h.sites y hy
  have hrd : pderiv 3 R ∉ D := by
    intro h'
    have hu : eval (j₀ y) (pderiv 3 R * pderiv 3 R) ≠ 0 := (hreg y (hY hy)).unit
    rw [map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
    exact hu rfl
  have hld : L ∉ D := fun h' => hL _ (hY hy) (by rw [←aeval_eq_eval];exact hz _ h')
  have hreg' := fun z hz => hreg z (hY hz)
  have hmD : M.D ∉ D := fun h' => (hm y (hY hy)).unit (by rw [←aeval_eq_eval];exact hz _ h')
  have hsD : (scalarMotion d R).D ∉ D := fun h' => (hreg' y hy).unit (by rw [←aeval_eq_eval];exact hz _ h')
  obtain ⟨hc,hc'⟩ := h.nna4 hj h₀ (fun z hz => hm z (hY hz)) h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
    ht hU hU' hU'' hdeg hR hR' hnc hstill
  obtain ⟨Z₀,hZ,hZ',hZ''⟩ := haux
  have htD := hcros.tangent h.prime hle hmD hc'
  obtain ⟨hb₀,hx,_⟩ := hr.bounds
  have hcD := (hcros.check h.prime hle hmD hsD hc' hM (Aster71.scalar_rate d R)
    (show M.value = (scalarMotion d R).value from h₀)
    hj.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp hc
  refine h.nm99 hj (hle hR) hrd hreg' hsp htD hcD
    ⟨Z₀,hle hZ,hZ',fun z hz => hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
    he.index hl h3 he.second (by intro i;rwa [he.first,mul_one]) he.vertical hRk ?_
  intro J hjp hjd hgen hcheck' hjt
  have hju := hgen _ (hle hU') hUk
  have hjv := hgen _ (hle hV') hVk
  have hjdim := prime_second hU hju hV hjv
  by_contra! hdim'
  have hjg := hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h' => hrd (hjd h'))
    hjt hju hjv (fun h' => hld (hjd h'))
  exact hcheck (hjg hcheck')

end Aster71
end


/- Tangency at the lower surface threshold for the derivative graph. A
   degree-200 split lets us use 10000 derivative steps on both branches. -/
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {R : MvPolynomial Coord E} {c : ℚ} {m : ℕ}


variable {H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

theorem Heavy.nnb3 [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hc : Controlled B D T j s v)
    (hp : 10000 < p) (hr : 34000 ≤ m)
    (hH : H ∈ P) (hH' : pderiv 3 H ∉ P) (hb : H.totalDegree ≤ 251)
    (haux : ∀ Q ∈ P, Prime Q → Q ∣ H → pderiv 3 Q ∉ P →
      ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 7652 ∧ ∀ z ∈ T, eval (j z) F = 0) :
    Tangent D P := by
  have ht := h.impose hs hc (F:=H) (n:=10000)
    (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz H hH) (by omega)
  obtain ⟨Q,hq,hq',hd,hq₁,hq₂⟩ := regular_factor h.prime hH hH' ht
  have h₀ : H ≠ 0 := by rintro rfl; exact hH' (by simp)
  have hb' := (totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
  by_cases he : affineDegree P ≤ 200
  · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
    intro F hf hf'
    have hl : F.totalDegree ≤ 200 := by exact_mod_cast hf'.trans he
    exact h.impose hs hc (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz F hf) (by omega)
  obtain ⟨F,hf,hf',hfv⟩ := haux Q hq hq' hd hq₁
  have t := h.impose hs hc hfv (n:=10000) (by omega)
  apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
  have h₁ : (Q.totalDegree:ℚ) ≤ 251 := by exact_mod_cast hb'
  have h₂ : (F.totalDegree:ℚ) ≤ 7652 := by exact_mod_cast hf'
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  norm_num
  linarith only [h₃,he]


theorem Heavy.nna2 [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hp : 10000 < p)
    (hr : 34000 ≤ m)
    {M : Motion E Coord} (hQ : Law Q 3 b w)
    (h₁ : M.Small B.S s) (h₂ : M.Small B.T v) (hx : ∀ z ∈ T, M.Regular d (j z))
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 251)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 251)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧
      ∀ z ∈ T, eval (j z) F = 0) :
    Tangent (M.differential d) P := by
  refine h.nnb3 hs (Motion.controlled h₁ h₂ hx) hp hr hH hH'
    (hQ.ordinary.trans bmax) ?_
  intro F _ hF _ _
  by_cases hd : F ∣ R
  · obtain ⟨L,hL,hL',hs⟩ := haux
    have hd' : R ∣ F := (hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
    exact ⟨L,fun he => hL (Ideal.mem_span_singleton.mpr (hd'.trans
      (Ideal.mem_span_singleton.mp he))),hL',hs⟩
  exact ⟨R,fun he => hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
    fun z hz => by rw [←aeval_eq_eval];exact h.sites z hz R hR⟩

end Aster71
end
end

set_option linter.all false
set_option Elab.async false

/-!
Apply the graph cut on the regular component. The two exceptional loci use
the old curve estimate. The preliminary tangency test costs 34000 on this
chart. All the geometric work specific to the new chart is isolated in the
hypothesis GraphCutLow18 of JetData.graph_reducedLow18.
-/
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {Z₀ : MvPolynomial Coord (Polynomial k)} {w₀ h₀ : ℕ}

theorem PolyBox.graph_shortLow18 (h : PolyBox k w₀ R)
    (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 251) : ShortEq k R := by
  obtain ⟨F,rfl,hF⟩ := h.descent
  have hf : F.support = (MvPolynomial.map ν F).support :=
    (support_map_of_injective _ (IsFractionRing.injective ..)).symm
  have hm (i) (hi : i ∈ F.support) : Finsupp.degree i ≤ 251 :=
    (le_totalDegree (hf ▸ hi)).trans ht
  refine ⟨F,1004,1150000000,⟨?_,?_⟩,by decide,rfl⟩
  · intro i hi
    have he := hm i hi
    have hw' := hF i
    omega
  · intro i hi
    have ht' : WeightCap Fin.val (251*3) (MvPolynomial.map ν F) :=
      (weight_ordinary (k:=3) (fun j : Coord => by omega) _).mono
        (Nat.mul_le_mul_right _ ht)
    have hx := ht' i (hf ▸ hi)
    have hdeg := hm i hi
    omega

theorem Derived.graph_shortLow18 (h : Derived d R S) (hd : NaturalDeriv k d)
    (hR : PolyBox k w₀ R) (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 251) :
    ShortEq k S := (h.polyBox hd hR).graph_shortLow18 hw (h.total ht)

end Aster71
end

section GraphGuardProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {F : Type} [Field F] {φ : MvPolynomial Coord E →+* F} {c : ℚ} {m : ℕ}

structure GraphStableLow18 (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) 34000
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₂ : (scalarMotion d Q).Small B.T 213
  tangent : Tangent ((scalarMotion d Q).differential d) P
  singular : (scalarMotion d Q).check d basis ι u n r.x ∈ P

theorem GraphStableLow18.reconstruct (h : GraphStableLow18 P T basis ι u d j n r B l s v Q)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ 34000) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d Q) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P h.heavy.prime
  have hD : φ (scalarMotion d Q).D ≠ 0 := by
    have h₀ : φ (pderiv 3 Q) ≠ 0 := h.sep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [Aster71.scalar_rate,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (34000:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

end Aster71
end
end GraphGuardProof

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem nnb4 (c r l q v : ℕ) (L C₀ : ℚ)
    (hc : 95000 ≤ c) (hr : 34000 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    60000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (34000:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (540000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*34000*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 540000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem GraphStableLow18.closed (h : GraphStableLow18 D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 161 ≤ v₀) (hl : l ≤ 34000) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht : 34000 ≤ 34000 := by decide
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*(213:ℚ)*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) (by decide : 0 < 213) h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=60000000*v₀*L) (by
      norm_num [Nat.factorial]
      have hv' : (161:ℚ)*L ≤ v₀*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
      linarith only [hp,hv'])
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply nnb4 _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

end Aster71
end

end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P J : Ideal (MvPolynomial Coord E)}
  {R F G Q : MvPolynomial Coord E} {B : Box Coord}
  {d : Derivation ℤ E E} {s v b w l : ℕ}

theorem nnb7 [Infinite E] [CharP E 2130706433]
    (hp : P.IsPrime) (hd : dim P = 2) (hm : R ∈ P) (hr : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (he : Speeds B l s v) (hs : 161 ≤ s) (hmax : s ≤ 395) (hv : 161 ≤ v)
    (hq : Prime Q) (ha : 3 ∈ Q.vars) (hl : Law Q 3 b w)
    (hb : 394 ≤ s) (hb' : b ≤ 251) (hw : w ≤ 109) (hwv : 169 ≤ v)
    (hF : F ∉ Ideal.span {Q}) (hF' : F.totalDegree ≤ 7652) (hfw : WeightCap Fin.val 3284 F)
    (hqp : Q ∈ P) (hfp : F ∈ P) :
    ∃ L ∉ P, Tariff B s v L 1410 ∧
      (∃ g ∈ P, active g 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 g) ≠ 0) ∧
      ∀ J : Ideal (MvPolynomial Coord E),
      J.IsPrime → dim J = 2 → R ∈ J → pderiv 3 R ∉ J →
      Tangent ((scalarMotion d R).differential d) J →
      Q ∈ J → F ∈ J → L ∉ J → J ≤ P := by
  have hu : 0 < Q.degreeOf (Fin.last 3) := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
  have hn := exact_elim hq hu hF
  have pd := Projection.base_dim hp hd hm hr
  have pp : (Projection.base P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨L,hL,hL',hsep⟩ := remove pp pd hn
  have hq' : WeightCap Fin.val w Q := hl.index
  have h₁ := order_cap hq'
  have h₂ := order_cap hfw
  change (roll E 3 Q).natDegree * 3 ≤ w at h₁
  change (roll E 3 F).natDegree * 3 ≤ 3284 at h₂
  have hfull : Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 1410 := by
    refine ⟨?_,?_⟩
    · rw [he.first]
      apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
      have := Nat.mul_le_mul_right b (show (roll E 3 F).natDegree ≤ 1094 by omega)
      omega
    · rw [he.second]
      apply charge hq' hfw hn (dvd_refl _)
      have := Nat.mul_le_mul_right w (show (roll E 3 F).natDegree ≤ 1094 by omega)
      omega
  have hm' : (roll E 3 Q).resultant (roll E 3 F) ∈ Projection.base P := eliminate hqp hu hfp
  obtain ⟨a,heq⟩ := hL
  rw [heq] at hm' hn
  rw [heq,map_mul] at hfull
  have ha' : Projection.lower E a ∈ P := (pp.mem_or_mem hm').resolve_left hL'
  have hne : Projection.lower E a ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
      (right_ne_zero_of_mul hn)
  have hne' : Projection.lower E L ≠ 0 := fun h => hL' (show Projection.lower E L ∈ P by
    rw [h];exact Ideal.zero_mem _)
  have H := hfull.first
  have K := hfull.second
  rw [he.first] at H
  rw [he.second] at K
  have hd' := total_of_cap H
  have hw' : weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a) ≤ 1410*v :=
    Finset.sup_le_iff.mpr K
  rw [totalDegree_mul_of_isDomain hne' hne] at hd'
  rw [weightedTotalDegree_mul _ _ _ hne' hne] at hw'
  obtain ⟨g,hg,hU,hV,hj,hk⟩ := Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
    (by omega)
  refine ⟨Projection.lower E L * pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
  · rw [he.first]
    exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
  · rw [he.second]
    exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
  · intro x hx
    rw [map_mul] at hx
    exact right_ne_zero_of_mul hx
  intro J hj hjd hjr hjr' hjt hjq hjf hjl
  have pj : (Projection.base J).IsPrime := Ideal.comap_isPrime _ _
  have heq' := hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
    (fun h => hjl (Ideal.mul_mem_right _ _ h))
  exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end

set_option maxHeartbeats 1250000
noncomputable section
namespace Aster71.Trace

theorem nc9i {r : Rate} {l : ℕ} (hc : r.c+1 ≤ 117717) :
    ((r.c+1:ℚ)/l)*(34000/l) ≤ 4137297801/(l:ℚ)^2 ∧
    3971316831/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(1410/l) ≤ 4137297801/(l:ℚ)^2 ∧
    4137297801/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(2/l) ≤ 4137533235/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117717 := by exact_mod_cast hc
  rw [pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ (by positivity),
    div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
  all_goals linarith only [hh]

end Aster71.Trace
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

/-- Persistence on a curve forced by a cut on the derivative graph. -/
def nc0r (B₀ : Box Coord) (j₀ : K → Coord → E) (l s v₀ : ℕ)
    (d : Derivation ℤ E E) (b : f.Basis) (ι : K →+* E) (u : E) (n : ℕ) (r : Rate) : Prop :=
  ∀ (R : PoleLow18.Driver E) (G : Ideal (MvPolynomial Coord E)) (T : Finset K),
    PoleLow18.Data R (s/2) ((v₀+1)/2) →
    G.IsPrime → dim G = 2 → PoleLow18.sep R ∉ G →
    (∀ z ∈ T, j₀ z ∈ zeroLocus E G) →
    (∀ z ∈ T, eval (j₀ z) (PoleLow18.sep R) ≠ 0) →
    (∀ z ∈ T, (PoleLow18.mover d R).Regular d (j₀ z)) →
    JetData f ι u d j₀ T 3 n →
    (PoleLow18.mover d R).check d b ι u n r.x ∉ G →
    ¬ Cap (load G T j₀ (fun _ => 1)) 2 ((3971316831/(l:ℚ)^2)*coeff (B₀.chart E) G 2) →
    ∃ D, G ≤ D ∧ Trace B₀ D (incident D T j₀) j₀ l s v₀ 39000 ∧
      Still ((PoleLow18.mover d R).differential d) D (5951*(r.x-18826))
        ((PoleLow18.mover d R).check d b ι u n r.x)

end Aster71
end

set_option linter.all false
set_option Elab.async false

/-! Transfer the determinant cuts through the regular graph and discharge
the hypothesis of JetData.graph_reducedLow18. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.PoleLow18
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {D A F : Poly E} {R : Driver E} {P Q : Ideal (Ext E)} {g : Ext E}
  {x : J → E} {s v e l i t n N : ℕ} {B : Box J}
  {T : Finset K} {j : K → J → E} {r : Rate}
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E}

theorem graph_load (he : eqn D A ∈ Q) (hd : ∀ z ∈ T, eval (j z) D ≠ 0) :
    load Q T (liftPoint D A ∘ j) (fun _ => 1) = load (base Q) T j (fun _ => 1) := by
  funext n
  unfold load
  refine sum_congr rfl fun z hz => ?_
  rw [Function.comp_apply,local_size he (hd z hz)]

theorem graph_inj (D A : Poly E) (hj : Set.InjOn j (T : Set K)) :
    Set.InjOn (liftPoint D A ∘ j) (T : Set K) := by
  intro z hz y hy h
  exact hj hz hy (funext fun i => congrFun h (some i))

theorem lift_order
    (he : up Q (F^N) = up Q D ^ e * Ideal.Quotient.mk Q g)
    (hv : eval x D ≠ 0) (ht : 0 < t) (hn : 0 < N)
    (hf : F ∈ thick x t) (A : Poly E) :
    g ∈ Q ⊔ thick (liftPoint D A x) (t*N) := by
  let y := liftPoint D A x
  let I := Q ⊔ thick y (t*N)
  have h₁ : inc E (F^N) ∈ I := by
    apply Ideal.mem_sup_right
    apply inc_thick
    change F^N ∈ thick x (t*N)
    rw [thick_eq_pow,pow_mul]
    rw [thick_eq_pow] at hf
    exact Ideal.pow_mem_pow hf _
  have h₂ : inc E D ^ e * g - inc E (F^N) ∈ Q := by
    apply Ideal.Quotient.eq.mp
    rw [map_mul,map_pow]
    exact he.symm
  have h₃ : inc E D ^ e * g ∈ I := by
    have hh := I.add_mem (show inc E D ^ e * g - inc E (F^N) ∈ I from Ideal.mem_sup_left h₂) h₁
    rwa [sub_add_cancel] at hh
  have hv' : eval y (inc E D ^ e) ≠ 0 := by
    rw [map_pow,inc_eval]
    exact pow_ne_zero _ hv
  refine cancel_jet (n:=t*N-1) hv' ?_ h₃
  rw [Nat.sub_add_cancel (by exact Nat.mul_pos ht hn : 1 ≤ t*N)]
  exact le_sup_right

theorem lift_proper (hp : Q.IsPrime) (hf : F ∉ base Q)
    (he : up Q (F^N) = up Q D ^ e * Ideal.Quotient.mk Q g) : g ∉ Q := by
  intro hg
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg,mul_zero] at he
  have hz : inc E F ^ N ∈ Q := by
    rw [←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mp he
  exact hf (hp.mem_of_pow_mem _ hz)

theorem lift_section (he : eqn (sep R) (num d R) ∈ Q)
    (hs : Speeds B l s v) (hs' : 161 ≤ s) (hv : 161 ≤ v)
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hh : Section d R (s/2) ((v+1)/2) e n F)
    (ht : 0 < t) (hf : ∀ z ∈ T,F ∈ thick (j z) t) :
    ∃ g, (chart B hs.pos R).lifts g (n+1) ∧
      (∀ z ∈ T,g ∈ Q ⊔ thick (liftPoint (sep R) (num d R) (j z)) (t*(500*l))) ∧
      ∀ P : Ideal (Ext E), Q ≤ P → P.IsPrime → F ∉ base P → g ∉ P := by
  have he' : up Q (sep R) * pole Q = up Q (num d R) := by
    unfold up pole
    rw [←map_mul]
    exact Ideal.Quotient.eq.mpr he
  obtain ⟨g,hg,hu⟩ := scaled_lift B hs hs' hv (Ideal.Quotient.mk Q) he' hh
  refine ⟨g,hg,fun z hz => lift_order hu (hD z hz) ht (by have := hs.pos;omega)
    (hf z hz) _,?_⟩
  intro P hP hp hF
  apply lift_proper (N:=500*l) (D:=sep R) (e:=500*l*e) hp hF
  have h := congrArg (Ideal.Quotient.factor hP) hu
  rw [map_mul,map_pow (Ideal.Quotient.factor hP)] at h
  exact h

theorem cost_surface (hl : 0 < l) {x y : ℚ} (hx : 0 ≤ x) (hy : y ≤ 162200*x) :
    (81269/(500*l:ℚ)) * (75318/(500*l:ℚ)) * y ≤ 3971316831/(l:ℚ)^2*x := by
  field_simp
  linarith only [hx,hy]

theorem cost_curve (hl : 0 < l) {x y : ℚ} (hx : 0 ≤ x) (hy : 251*x ≤ y) :
    39000/(l:ℚ)*x ≤ 81269/(500*l:ℚ)*y := by
  field_simp
  linarith only [hx,hy]

theorem pay_surface (hl : 0 < l) (ht : n+1 ≤ 75318*t) :
    (81269/(500*l:ℚ))*(↑(n+1):ℚ) ≤ (↑(t*(500*l)):ℚ)*
      ((81269/(500*l:ℚ))*(75318/(500*l:ℚ))) := by
  have hh : (↑(n+1):ℚ) ≤ 75318*(t:ℚ) := by exact_mod_cast ht
  push_cast
  push_cast at hh
  field_simp
  linarith only [hh]

theorem pay_curve (hl : 0 < l) (ht : n+1 ≤ 81269*t) :
    (↑(n+1):ℚ) ≤ (↑(t*(500*l)):ℚ)*(81269/(500*l:ℚ)) := by
  have hh : (↑(n+1):ℚ) ≤ 81269*(t:ℚ) := by exact_mod_cast ht
  push_cast
  push_cast at hh
  field_simp
  linarith only [hh]

/-- A failed surface cut gives one expensive graph curve. -/
theorem expensive (hs : Speeds B l s v) (hs' : 161 ≤ s) (hv : 161 ≤ v)
    (h : Room B l Q (sep R) (num d R) (last R)) (hq : Q.IsPrime)
    (he : eqn (sep R) (num d R) ∈ Q)
    (hd : dim (base Q) = 2) (hq' : dim Q = 2)
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hh : Section d R (s/2) ((v+1)/2) e n F) (hne : F ∉ base Q)
    (ht : 0 < t) (ht' : n+1 ≤ 75318*t) (hf : ∀ z ∈ T,F ∈ thick (j z) t)
    (hex : ¬ Cap (load (base Q) T j (fun _ => 1)) 2
      ((3971316831/(l:ℚ)^2)*coeff (B.chart E) (base Q) 2)) :
    ∃ P : Ideal (Ext E), Q ≤ P ∧ P.IsPrime ∧ dim P = 1 ∧
      ¬ Cap (load P T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((81269/(500*l:ℚ))*coeff (chart B hs.pos R) P 1) := by
  have hl := hs.pos
  by_contra! H
  have hu : RateCap (chart B hl R) Q T (liftPoint (sep R) (num d R) ∘ j)
      (fun _ => 1) 1 (81269/(500*l:ℚ)) := H
  obtain ⟨g,hg,hg',hg₀⟩ := lift_section he hs hs' hv hD hh ht hf
  have hc := hu.uniform (P:=Q) (d:=2) (by positivity) (by decide) le_rfl hq hq'
    (hg₀ Q le_rfl hq hne) (lift_allowed hg) hg' (by positivity) (pay_surface hl ht')
  rw [graph_load he hD] at hc
  exact hex (cap_mono hc (fun _ => le_rfl) (cost_surface hl (coeff_nonneg hd.le) (h.upper hd hq')))

/-- Every affordable graph section specializing to a shifted determinant
vanishes on an expensive curve. The curve need not yet be tangent. -/
theorem force (hs : Speeds B l s v) (hs' : 161 ≤ s) (hv : 161 ≤ v)
    (he : eqn (sep R) (num d R) ∈ Q) (hj : Set.InjOn j (T : Set K))
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hp : Q.IsPrime) (hd : dim Q = 1)
    (hex : ¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((81269/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1))
    (hh : Section d R (s/2) ((v+1)/2) e n F) (ht : 0 < t)
    (ht' : n+1 ≤ 81269*t) (hf : ∀ z ∈ T,F ∈ thick (j z) t) :
    F ∈ base Q := by
  by_contra hne
  have hl := hs.pos
  obtain ⟨g,hg,hg',hg₀⟩ := lift_section he hs hs' hv hD hh ht hf
  have hc := curve_cut (v:=fun _ => t*(500*l)*1) (graph_inj _ _ hj) hp hd
    (hg₀ Q le_rfl hp hne) (lift_allowed hg) (fun z hz => by simpa using hg' z hz)
  rw [load_scale (w:=fun _ => 1)] at hc
  apply hex
  refine cap_cancel hc (by positivity) ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (pay_curve hl ht') (coeff_nonneg hd.le)

theorem project_trace (hs : Speeds B l s v)
    (he : eqn (sep R) (num d R) ∈ Q) (hj : Set.InjOn j (T : Set K))
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hp : Q.IsPrime) (hd : dim Q = 1)
    (hex : ¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((81269/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1)) :
    Trace B (base Q) (incident (base Q) T j) j l s v 39000 := by
  have hl := hs.pos
  have hsep : sep R ∉ base Q := by
    intro hz
    have hm : incident Q T (liftPoint (sep R) (num d R) ∘ j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z h
      obtain ⟨hT,hj'⟩ := mem_incident.mp h
      apply hD z hT
      have hv := hj' (inc E (sep R)) hz
      rw [aeval_eq_eval,inc_eval] at hv
      exact hv
    apply hex
    rw [←load_incident Q,hm]
    exact load_unit hd (by rw [card_empty,Nat.cast_zero];positivity)
  have hh := (graph_dimension hp he hsep).trans hd
  have hb : (base Q).IsPrime := Ideal.comap_isPrime _ _
  refine ⟨hb,hh,hs,hj.mono incident_sub,fun z hz => (mem_incident.mp hz).2,?_⟩
  rw [load_incident]
  intro hx
  apply hex
  rw [graph_load he hD]
  exact cap_mono hx (fun _ => le_rfl)
    (cost_curve hl (coeff_nonneg hh.le) (lower hl B R hh hd))

/-- Both chart comparisons and the derivative filtration are now
instantiated on the law supplied by the preliminary surface test. -/
theorem graph_cut (hs : Speeds B l s v) (hs' : 161 ≤ s) (hv : 161 ≤ v)
    (hr : r.Valid b.d) (hmax : r.surface ≤ 75318) (hn : 2*r.x ≤ n) :
    nc0r B j l s v d b ι u n r := by
  intro R G T hdata hp hd hsep _hsite hD hreg hj hcheck hex
  obtain ⟨Q,hq,hbase,he⟩ := graph_exists hp hsep (num d R)
  rw [←hbase] at hsep hd hcheck hex
  have hd' := (graph_dimension hq he hsep).symm.trans hd
  have hh := room hs hs' hv hdata hsep he
  have ht : 0 < r.x-18826 := by
    obtain ⟨_,hx,_⟩ := hr.bounds
    omega
  have hcost : r.wt b.d + 1 ≤ 75318*(r.x-18826) :=
    ((show r.wt b.d < r.surface * (r.x - 18826) from hr.charges.1)).trans_le (Nat.mul_le_mul_right _ hmax)
  generalize hδ : (18826:ℕ) = δ at ht hcost ⊢
  have hvan := hj.check hreg rfl b (y:=r.x) hδ (by omega) hn
  obtain ⟨P,hle,hprime,h₁,hheavy⟩ :=
    expensive hs hs' hv hh hq he hd hd' hD (hdata.check d b ι u hr hn)
      hcheck ht hcost hvan hex
  have h₀ : eqn (sep R) (num d R) ∈ P := hle he
  refine ⟨base P,?_,project_trace hs h₀ hj.inj hD hprime h₁ hheavy,?_⟩
  · rw [←hbase]
    exact Ideal.comap_mono hle
  intro i hi
  apply force hs hs' hv h₀ hj.inj hD hprime h₁ hheavy (hdata.persist d b ι u hr hn i) ht (by omega)
  intro z hz
  exact (Tangent.thickened (hreg z hz).velocity _).still (hvan z hz) _ i hi

end Aster71.PoleLow18
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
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
def FastvRate(_:ℕ):=169
def FastsRate(_ _:ℕ):=394
def FastcostH(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=FastvRate u
 ((6*b-11*u)*20*v+18*u*s)*v^2
def FastcostM(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=FastvRate u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)
structure FastGauge(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:Speeds B l (FastsRate b u) (FastvRate u)
 scale:l≤34000
 multiple:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*FastvRate u
 low:3≤u
 high:b≤251
namespace FastGauge
variable(h:FastGauge B b u l s)
include h
theorem volume_eq:strength B l b u=FastcostH b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold strength Census.volume FastcostH
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
theorem mixed_eq(a w:ℕ):charge B l b u a w=FastcostM b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed FastcostM
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring
end FastGauge
theorem Fastgauge{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hv:33*(FastvRate u:ℚ)≤ s)(hs:7880≤ s)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,FastGauge B b u l s:=by
 have h₁:33*(l*FastvRate u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*FastvRate u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:7880*l≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 7880*(l:ℚ)≤(j:ℚ) by linarith only[hh,he])
 have hv':0<FastvRate u:=by unfold FastvRate;omega
 have hp:0<l*FastvRate u:=by positivity
 have hm:120*l*FastvRate u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*FastvRate u)=120*l*FastvRate u:=by ring
 have hd:6*(20*l*FastvRate u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*FastsRate b u≤6*j:=by
  unfold FastsRate
  omega
 have h₀:=standard (show 0<20*l*FastvRate u by positivity) hd
 refine⟨scalarBox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold FastsRate;omega,hv',hq,hn.ge⟩,
  by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]
variable{v:ℕ}{p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)
include hs hb he
theorem FastcostH_blend(u:ℕ):
  FastcostH b u s=p₀*FastcostH l u s₁+q₀*FastcostH v u s₂:=by
 unfold FastcostH
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(FastvRate u:ℚ)^3*hs.symm
theorem FastcostM_blend(u a w:ℕ):
  FastcostM b u s a w=p₀*FastcostM l u s₁ a w+q₀*FastcostM v u s₂ a w:=by
 unfold FastcostM
 rw[hb,he]
 linear_combination 20*(FastvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm
theorem Fastself_blend(u:ℕ):
  FastcostM b u s b u=p₀*FastcostM l u s₁ l u+q₀*FastcostM v u s₂ v u:=by
 unfold FastcostM
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(FastvRate u:ℚ)^2*hs.symm
theorem Fastcenter_blend(u a w r t z:ℕ)(ε:ℚ):
  FastcostM b u s (a+3) (w+3)+ε+z*FastcostM b u s r t =
   p₀*(FastcostM l u s₁ (a+3) (w+3)+ε+z*FastcostM l u s₁ r t)+
   q₀*(FastcostM v u s₂ (a+3) (w+3)+ε+z*FastcostM v u s₂ r t):=by
 rw[FastcostM_blend hs hb he,FastcostM_blend hs hb he]
 linear_combination ε*hs.symm
end
section
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
structure FastGate(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(FastvRate u:ℚ)≤ s
 second:7880≤ s
 pos:0<FastcostH b u s
 cap:FastcostM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*FastvRate u
 margin:117717*FastcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (FastcostH b u s) (FastcostM b u s b u) (FastcostM b u s r t)
  (FastcostM b u s (a+3) (w+3)+ε+z*FastcostM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500
namespace FastGate
theorem blend(h₁:FastGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:FastGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  FastGate a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=FastcostH_blend hs hb he u
 have hk:=Fastself_blend hs hb he u
 have hm:=FastcostM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq (blend_const hs _) he,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (FastcostM_blend hs hb he ..) (Fastcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
 · rw[he];ring
 rw[hm];ring
variable(h:FastGate a w b u r t z n m L₀ s f κ ε τ σ)
include h
theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤251)
  (hl:1≤l)(hl':l≤251)(he:l*s=j):
  ∃B:Box Coord,∃l,FastGauge B b u l s:=by
 exact Fastgauge hu hb h.first h.second hl hl' he
theorem fit(hg:FastGauge B b u l s)(ht:0≤τ)(hε:0<ε):
  Margin B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.mixed_eq]
 exact h.margin
end FastGate
end
section
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
def FastLicensed(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧FastGauge B b u l s∧FastGate a w b u r t z n m L₀ s f κ ε τ σ
theorem FastLicensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:FastGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:FastGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤251)(hl:l≤b)(hv:b≤v):
  FastLicensed a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=FastGate.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.gauge_for hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩
end
section
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
theorem FastGate.deny{L₀:ℕ}(h:FastGate a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:FastGauge B b u l s)
  (ht:Tested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact h₂.not_ge h₁
theorem FastLicensed.deny(h:FastLicensed a w b u r t z n f σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},FastGauge B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117717/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:Tested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD
end
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
def fastSlopes:ℕ→ List SlopeBand
 | _=>[]
def Fasthv(b u s:ℕ):=
 let v:=FastvRate u
 (120*b*v+18*u*s-220*u*v)*v^2
def Fastmv(b u s a w:ℕ):=
 let v:=FastvRate u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)
theorem Fasthv_eq(hs:33*FastvRate u≤ s)(b:ℕ):(Fasthv b u s:ℚ)=FastcostH b u s:=by
 have he:220*u*FastvRate u≤120*b*FastvRate u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*FastvRate u),Nat.zero_le (b*FastvRate u)]
 unfold Fasthv FastcostH
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
theorem Fastmv_eq(hs:33*FastvRate u≤ s)(b a w:ℕ):
  (Fastmv b u s a w:ℚ)=FastcostM b u s a w:=by
 have he:220*u*w*FastvRate u≤20*FastvRate u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*FastvRate u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*FastvRate u)]
 unfold Fastmv FastcostM
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def fastValidI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j=1 then startCenteredI A h k c z d f κ n
   else scanSlope startBudget A h k z d f κ n 0 (fastSlopes j)=true)
instance:Decidable (fastValidI A h k c z d f κ n l j):=by unfold fastValidI;infer_instance
theorem fastValidI.sound(Fasthv:fastValidI A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ freshSum:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=Fasthv
  split at h₅
  · exact startCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
  exact scanSlope.valid h₅ h₁ h₃ h₄ startBudget_lt c l
def fastGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=Fastmv b u s b u
 let c:=Fastmv b u s r t
 let y:=Fastmv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*FastvRate u≤ s∧7880≤ s∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*FastvRate u ∧
  117717*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  fastValidI (occI 144500 63000 b u r t z) (Fasthv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j
instance:Decidable (fastGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold fastGateI;dsimp only;infer_instance
theorem fastGateI.sound(hg:fastGateI b u r t z n m L₀ s f κ ε p q j):
  FastGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) freshSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Fasthv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Fastmv_eq hs]
   exact_mod_cast hk
 · rw[←Fastmv_eq hs]
   exact improvedMargin hg'.2.2.2.1 hq he
 rw[←Fasthv_eq hs,←Fastmv_eq hs,←Fastmv_eq hs,←Fastmv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (Fasthv b u s) (Fastmv b u s b u) (Fastmv b u s r t)
   (↑(Fastmv b u s 144503 63003+ε+z*Fastmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ freshSum:=fastValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def fastWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (Fastmv D.lo u D.left D.lo u) (Fastmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=FastvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤251∧0<D.eps ∧
  fastGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  fastGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (fastWindowI D u r t z n f):=by
 unfold fastWindowI;dsimp only;infer_instance
theorem fastWindowI.sound(h:fastWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(Fasthv:b≤D.hi):
  FastLicensed 144500 63000 b u r t z n f freshSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact FastLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Fasthv
def fastFee(b u:ℕ):=
 ∃n:ℕ,0<n∧n≤nab5 b u ∧
  (occupancy 7619 3284 b u 0 0 0 7619:ℚ)<tinySum ∧
  FastLicensed 144500 63000 b u 0 0 0 n 4137533235 freshSum
def fastI(u:ℕ)(D:Window):=
 openingLight D.lo u 0 0 0∧fastWindowI D u 0 0 0 (nab5 D.lo u) 4137533235
instance:Decidable (fastI u D):=by unfold fastI;infer_instance
theorem fastI.sound(h:fastI u D)(hu:3≤u)(hl:D.lo≤b)(hh:b≤D.hi):
  fastFee b u:=by
 refine⟨_,?_,?_,h.1.sound hl,h.2.sound hu hl hh⟩
 · unfold nab5
   have:0< max u (3*D.lo-644):=by omega
   positivity
 unfold nab5
 apply Nat.mul_le_mul_right
 omega
def fastCover(u v:ℕ):ℕ→ List Window→Bool
 | l,[]=>decide (v<l)
 | l,D::L=>decide (D.lo≤l∧fastI u D) && fastCover u v (D.hi+1) L
theorem fastCover.sound{L:List Window}(hc:fastCover u v l L=true)
  (hu:3≤u)(hl:l≤b)(hb:b≤v):fastFee b u:=by
 induction L generalizing l with
 | nil=>
  rw[fastCover,decide_eq_true_eq] at hc
  omega
 | cons D L ih=>
  rw[fastCover,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases le_or_gt b D.hi with he|he
  · exact hc.1.2.sound hu (hc.1.1.trans hl) he
  exact ih hc.2 he
def fastScan:ℕ→ List (List Window)→Bool
 | i,[]=>decide (109< i)
 | i,L::M=>fastCover i 251 (max ((i+2)/3) (na6v i+1)) L && fastScan (i+1) M
theorem fastScan.sound{M:List (List Window)}(hc:fastScan i M=true)
  (hi:i≤u)(hu':u≤109)(hh:u≤3*b)(htop:na6v u<b)(hb:b≤251)(hl:3≤u):fastFee b u:=by
 induction M generalizing i with
 | nil=>
  rw[fastScan,decide_eq_true_eq] at hc
  omega
 | cons L M ih=>
  rw[fastScan,Bool.and_eq_true] at hc
  rcases eq_or_lt_of_le hi with rfl|hi'
  · exact fastCover.sound hc.1 hl (by omega) hb
  exact ih hc.2 hi'
def fastRows:List (List Window):=[
 [⟨36,130,7880,7880,258445512494,1,1⟩,⟨131,199,7880,7880,297506911430,1,1⟩,⟨200,234,7880,7880,319344314991,1,1⟩,⟨235,251,7880,7880,330089343964,1,1⟩],
 [⟨34,128,7880,7880,260963691349,1,1⟩,⟨129,202,7880,7880,302356157723,1,1⟩,⟨203,239,7880,7880,325626984735,1,1⟩,⟨240,251,7880,7880,348046681699,1,1⟩],
 [⟨31,121,7880,7880,261194835950,1,1⟩,⟨122,202,7880,7880,305428697206,1,1⟩,⟨203,243,7880,7880,331210827753,1,1⟩,⟨244,251,7880,7880,366587699242,1,1⟩],
 [⟨29,119,7880,7880,263690014636,1,1⟩,⟨120,205,7880,7880,310311645260,1,1⟩,⟨206,248,7880,7880,337548772929,1,1⟩,⟨249,251,7880,7880,388271291977,1,1⟩],
 [⟨27,117,7880,7880,266180453430,1,1⟩,⟨118,208,7880,7880,315214823693,1,1⟩,⟨209,251,7880,7880,343029695171,1,1⟩],
 [⟨24,108,7880,7880,265453391165,1,1⟩,⟨109,207,7880,7880,317682245681,1,1⟩,⟨208,251,7880,7880,346808538837,1,1⟩],
 [⟨24,116,7880,7880,272586371441,1,1⟩,⟨117,215,7880,7880,325819150224,1,1⟩,⟨216,251,7880,7880,351452307717,1,1⟩],
 [⟨24,123,7880,7880,279312582768,1,1⟩,⟨124,223,7880,7880,333901222652,1,1⟩,⟨224,251,7880,7880,356094192017,1,1⟩],
 [⟨25,137,7880,7880,289337257647,1,1⟩,⟨138,234,7880,7880,344056184344,1,1⟩,⟨235,251,7880,7880,361018101008,1,1⟩],
 [⟨25,144,7880,7880,296156930221,1,1⟩,⟨145,241,7880,7880,351774422155,1,1⟩,⟨242,251,7880,7880,376285560732,1,1⟩],
 [⟨25,152,7880,7880,303471851863,1,1⟩,⟨153,249,7880,7880,360082262575,1,1⟩,⟨250,251,7880,7880,410030956350,1,1⟩],
 [⟨26,166,7880,7880,313678085951,1,1⟩,⟨167,251,7880,7880,366247343619,1,1⟩],
 [⟨26,175,7880,7880,321554648446,1,1⟩,⟨176,251,7880,7880,371015907677,1,1⟩],
 [⟨26,183,7880,7880,329016404672,1,1⟩,⟨184,251,7880,7880,375687414627,1,1⟩],
 [⟨27,196,7880,7880,338945214890,1,1⟩,⟨197,251,7880,7880,380827878481,1,1⟩],
 [⟨27,200,7880,7880,344635065793,1,1⟩,⟨201,251,7880,7880,385120139493,1,1⟩],
 [⟨27,204,7880,7880,350349120384,1,1⟩,⟨205,251,7880,7880,389414311694,1,1⟩],
 [⟨28,209,7880,7880,356656300973,1,1⟩,⟨210,251,7880,7880,393803533900,1,1⟩],
 [⟨28,213,7880,7880,362420835371,1,1⟩,⟨214,251,7880,7880,398101468703,1,1⟩],
 [⟨28,217,7880,7880,368209338670,1,1⟩,⟨218,251,7880,7880,402401556015,1,1⟩],
 [⟨29,221,7880,7880,374117553563,1,1⟩,⟨222,251,7880,7880,406703867438,1,1⟩],
 [⟨29,225,7880,7880,379953605564,1,1⟩,⟨226,251,7880,7880,411008471543,1,1⟩],
 [⟨29,229,7880,7880,385813397475,1,1⟩,⟨230,251,7880,7880,415315434017,1,1⟩],
 [⟨30,234,7880,7880,392279564813,1,1⟩,⟨235,251,7880,7880,419716127796,1,1⟩],
 [⟨30,238,7880,7880,398188874078,1,1⟩,⟨239,251,7880,7880,424027724425,1,1⟩],
 [⟨30,242,7880,7880,404121691186,1,1⟩,⟨243,251,7880,7880,428341865484,1,1⟩],
 [⟨31,246,7880,7880,410172756929,1,1⟩,⟨247,251,7880,7880,440437153253,1,1⟩],
 [⟨31,250,7880,7880,416152200381,1,1⟩,⟨251,251,7880,7880,458617017950,1,1⟩],
 [⟨31,251,7880,7880,420656390972,1,1⟩],
 [⟨32,251,7880,7880,424761477776,1,1⟩],
 [⟨32,251,7880,7880,428775981394,1,1⟩],
 [⟨32,251,7880,7880,432794336950,1,1⟩],
 [⟨33,251,7880,7880,436910047444,1,1⟩],
 [⟨33,251,7880,7880,440935958524,1,1⟩],
 [⟨33,251,7880,7880,444965793598,1,1⟩],
 [⟨34,251,7880,7880,449092385439,1,1⟩],
 [⟨34,251,7880,7880,453129921067,1,1⟩],
 [⟨34,251,7880,7880,457171444206,1,1⟩],
 [⟨35,251,7880,7880,461309146139,1,1⟩],
 [⟨35,251,7880,7880,465358498110,1,1⟩],
 [⟨35,251,7880,7880,469411893622,1,1⟩],
 [⟨36,251,7880,7880,473560908981,1,1⟩],
 [⟨36,251,7880,7880,477622246879,1,1⟩],
 [⟨36,251,7880,7880,481687677758,1,1⟩],
 [⟨37,251,7880,7880,485848187476,1,1⟩]
]
set_option maxHeartbeats 48000000 in
theorem fastReady:fastScan 65 fastRows=true:=by decide+kernel
end Aster71.Tests
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Deck Gauge Pool Finset Module MvPolynomial Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests Clipped Bevel
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section EdgeSelect
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {a b c d e i j k l m n p q r s t u v w:ℕ}
 {f g h:Polynomial Φ}{x y z:Φ}
 {μ τ κ:ℚ}{φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {family:Family}{J:K→ Coord→E}{I₀:Finset K}
 {B₁:Box Coord}{u₁:ℕ}
 {k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
theorem bounds_edge(hp:edgeCore b u₁):
  2≤b∧b≤39∧5≤u₁∧u₁≤12 ∧
  0<vertical u₁∧vertical u₁<horizontal b u₁ ∧
  b-1≤horizontal b u₁∧u₁-3+1≤vertical u₁∧horizontal b u₁≤76 ∧
  (u₁≠5→2*(b-1)≤horizontal b u₁∧2*(u₁-3)+1≤vertical u₁∧7≤vertical u₁):=by
 rcases hp with ⟨rfl,rfl|rfl⟩<;>decide
theorem price_le_edge(hp:edgeCore b u₁)(a w:ℕ):
  price b u₁ a w≤1000000*(bill b u₁ a w:ℚ):=by
 have he:=gross_identity (bounds_edge hp).2.2.2.2.2.1.le a w
 have hh:(gross b u₁ a w:ℚ)≤36000000*(bill b u₁ a w:ℚ):=by
  exact_mod_cast (show gross b u₁ a w≤36000000*bill b u₁ a w by unfold bill;omega)
 linarith only[he,hh]
private theorem wideCore_clear_edge(hp:edgeCore b u₁):
  13700000000000*(vertical u₁)^2*b≤1000000*(cash b u₁+18):=by
 rcases hp with ⟨rfl,rfl|rfl⟩<;>decide
theorem tile_rates_edge(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hp:edgeCore b u₁)(hx:Tile B₁ (horizontal b u₁) (vertical u₁))
  (ht₀:1<I₀.card)(ht:13700000000000*(vertical u₁)^2*b<I₀.card)(hr:ShortEq k₀ H)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  B₁.Scene H I₀ J (fun _=>1) (((rate b u₁:ℚ)^2)/(6:ℚ)^2) (117717/(6:ℚ)):=by
 obtain⟨_,hb,_,_,_,hv,hs,_,hw,hg⟩:=bounds_edge hp
 have hu:u₁≠5:=by rcases hp with ⟨rfl,_⟩;decide
 obtain⟨h₃,h₄,h₅⟩:=hg hu
 have hm:=h.model hx.toRoom
 have h₁:∀z∈I₀,H∈thick (J z) 1:=fun z hz=>by
  rw[thick_one,aeval_eq_eval];exact h.vanishes z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 have hB:Band B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6:=
  ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
 have hj:=g.jets.sub h.inside (le_refl 3)
 rw[g.base_eq] at hj
 rw[rate,ite_eq_right hu]
 exact hB.scene g.rates Dp hj h₁ h₂ (by positivity)
  (hB.poleFresh g.rates g.properties hj ht₀ ht hr h.vanishes he hb h₅ hv.le hw)
theorem regular_edge(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:edgeCore b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
   Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117717/6):=by
 have hs:clearSet H J I₀⊆I₀:=filter_subset _ _
 have ht':1000000*(cash b u₁+18)<(clearSet H J I₀).card:=by
  exact_mod_cast (clear_price h g hn hx).1
 have ht:=(wideCore_clear_edge hp).trans_lt ht'
 have ht₀:1<(clearSet H J I₀).card:=by
  have h₀:=(clear_price h g hn hx).2.1
  omega
 have hh:=h.restrict hs (card_pos.mp (Nat.zero_lt_of_lt ht))
 have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz=>(mem_filter.mp hz).2
 obtain⟨_,_,_,_,hv,hs',_⟩:=bounds_edge hp
 obtain⟨B,hB⟩:=tile hv hs'
 have hT:=tile_rates_edge hh g hp hB ht₀ ht hr he
 obtain⟨v,hv⟩:=has_setting (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
  (h.model hB.toRoom) Dp (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩
theorem Slash.toll_edge(hp:edgeCore b u)(hl:l<18000000)(hμ:0<μ)(hk:k<τ)
  (hh:Slash (cash b u) (both b u a w l) (drift b u l) k μ τ):
  Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
   1000000*((cash b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*τ*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hD:0<D:=mul_pos (mul_pos hμ hτ) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*price b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both;push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le_edge hp a w) (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*price b u (b-1) (u-2)≤1000000*x*(drift b u l:ℚ):=by
  unfold drift billRate;push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le_edge hp (b-1) (u-2)) (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ):=by
  field_simp<;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
theorem SlashF.toll_edge(hp:edgeCore b u)(hl:l<18000000)(hμ:0<μ)(hk₀:0<k)(hk:k<τ)
  (hh:SlashF (cash b u) (both b u a w l) (drift b u l) k μ τ):
  Deck.sharpened l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
   1000000*((cash b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.shiftWidth μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hD:0<D:=mul_pos (mul_pos hμ (Gauge.shiftWidth_pos μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*price b u a w≤1000000*(both b u a w l:ℚ):=by
  unfold both;push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le_edge hp a w) (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*price b u (b-1) (u-2)≤1000000*x*(drift b u l:ℚ):=by
  unfold drift billRate;push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le_edge hp (b-1) (u-2)) (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
   1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ):=by
  field_simp<;>ring
 rw[he,mul_div_assoc]
 change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
theorem select_edge(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:edgeCore b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius u₁*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<shared l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular_edge hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  have hne:u₁≠5:=by rcases hp with ⟨rfl,_⟩;decide
  rw[radius,if_neg hne]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds_edge hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem selectBF_edge(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:edgeCore b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:Banner.width H*n<6*radius u₁*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular_edge hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  have hne:u₁≠5:=by rcases hp with ⟨rfl,_⟩;decide
  rw[radius,if_neg hne]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds_edge hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem rejectB_edge(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hp:edgeCore b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Basics b u₁ a w l e)
  (hs:Mixed b u₁ a w l e (Banner.width H) n r)
  (hd:d≤923)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47215*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll_edge hp page.bound hμ hk).not_gt
    (select_edge hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll_edge hp page.bound hμ hk₀ hk).not_gt
    (selectBF_edge hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end EdgeSelect
section EdgeHalt
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}
 {a b c d e h i j l m n p q r s t u v w:ℕ}{μ:I→ℕ}
 {E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
theorem Trace.further_edge(τ:Trace ρ fam D S)
  (hu:Raw.index H≤12)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hφ:principal φ (toE H))
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hy:y∈towerSpace φ (grid ρ) (word ρ fam) (fun i=>m-e*μ i) H D
   (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
  (hz:z∈clearSet (toE H) jets (hits fam jets H))
  (h₁:47215*j+D.natDegree*i≤r)(h₂:hazard (Raw.index H)*j≤e):
  y∈Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1):=by
 obtain⟨hz',hr⟩:=mem_filter.mp hz
 obtain⟨hl,hv⟩:=mem_filter.mp hz'
 rw[pderiv_map] at hr
 obtain⟨J,δ,hc,ctx⟩:=τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
 have hε:hazard (Raw.index H)=1∧Raw.index H≤5∨hazard (Raw.index H)=2:=by
  unfold hazard;split<;>omega
 have hzero:φ (toE H)=0:=(hφ _).mpr dvd_rfl
 have hne:=mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
 by_cases hh8:Raw.index H≤8
 · exact ctx.triangle hne hzero hh8 hε τ.nonzero
    (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
    (τ.cost_eq ha hc a) h₁ h₂ hy
 rw[hazard,if_neg (by omega:Raw.index H≠5)] at h₂
 exact ctx.triangle_four hne hzero hu τ.nonzero
  (dvd_mul_left ..) (fun i _=>τ.sites i) τ.clean (τ.residue z hl)
  (τ.cost_eq ha hc a) h₁ h₂ hy
theorem Trace.haltB_edge(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hr:Rich fam jets R H (income H.totalDegree (Raw.index H)))
  (hecore:edgeCore H.totalDegree (Raw.index H))
  (hp:PlanB H.totalDegree (Raw.index H)):False:=by
 have hu:Raw.index H≤12:=by rcases hecore with ⟨hu,_⟩;omega
 have hhigh:slice H.totalDegree (Raw.index H) (251+H.totalDegree) (109+Raw.index H) <
   income H.totalDegree (Raw.index H):=by
  rcases hecore with ⟨hu',hb'|hb'⟩<;>rw[hu',hb']<;>decide+kernel
 let d:=131071+D.natDegree
 have hd:d≤131994:=(Nat.add_le_add_left τ.short 131071).trans Dp
 have hL:altitude d H≤(H.totalDegree+Raw.index H)*178286:=by
  by_contra! he
  exact hhigh.not_ge (Inlet.tall_cost hr g he.le hd τ.fits).le
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=Bevel.choose_funds hfund
  τ.short (altitude_degree d hr.prime.ne_zero) hL H rfl rfl
 have hfw:start (Raw.index H)≤Banner.width (toE H):=by
  rcases hecore with ⟨hu',_⟩
  rw[hu']
  exact Plane.partial_width hr.full.derivative
 have hq:=(Banner.width_bound (toE H)).trans hr.full.index.le
 obtain⟨r,hr',hs⟩:=p.supply _ hfw hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hr.full.prime
 choose μ hμ using fun i=>precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=Bevel.interpolateFull hr.toAtom τ.positive
  (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr'
 obtain⟨table⟩:=g.table
 exact rejectB_edge hr.full table hr.large hecore (hr.toAtom.short g.seed) hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.further_edge hu hμ hφ hallow hy hz h₁ h₂)
-- begin ordinary ext_12_27
private def nr31:List Swell.Node:=[⟨10,5408648⟩,⟨20,5413098⟩,⟨30,5417553⟩,⟨41,5422457⟩,⟨51,5426921⟩,⟨61,5431388⟩,⟨71,5435860⟩,⟨82,5440783⟩,⟨92,5445264⟩,⟨102,5449748⟩,⟨112,5454237⟩,⟨123,5459179⟩,⟨133,5463676⟩,⟨143,5468178⟩,⟨154,5473134⟩,⟨155,5473134⟩,⟨1176,5552994⟩,⟨2198,5791157⟩,⟨3219,6166725⟩,⟨4241,6738732⟩,⟨5262,7555786⟩,⟨6284,8409982⟩,⟨7305,9286414⟩,⟨8327,10179096⟩,⟨9348,11081585⟩,⟨10370,11992648⟩,⟨11391,12908513⟩,⟨12413,13829606⟩,⟨13434,14753158⟩,⟨14456,15680275⟩,⟨15477,16608624⟩,⟨16499,17539626⟩,⟨17520,18471158⟩,⟨18542,19404806⟩,⟨19563,20338555⟩,⟨20585,21274083⟩,⟨21606,22209435⟩,⟨22628,23146345⟩,⟨23649,24082894⟩,⟨24671,25020849⟩,⟨25692,25958315⟩,⟨26714,26897079⟩,⟨27735,27835262⟩,⟨28757,28774665⟩,⟨29778,29713418⟩,⟨30800,30653335⟩]
private theorem ngB9:Swell.Card 27 12 38000 15400 75000 275 127121358726597685270:=by
 have hp:Swell.pageMix 27 12 38000 15400 75000 275 0 5404201 nr31=true:=by decide+kernel
 refine Swell.plainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem nh4H:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 127121358726597685270 3538917 4417622 0 12:=
 Bevel.agree (xs:=[⟨34825,325,3730609,92422241162202269,0⟩,⟨35062,322,3896549,94391859917415793,0⟩,⟨35013,313,3981759,95407817342929556,0⟩,⟨35164,313,4067519,96417497098671780,0⟩,⟨35245,310,4153658,97443511716767475,0⟩,⟨35325,307,4240897,98477782802399382,0⟩,⟨35403,304,4328682,99525398089584098,0⟩,⟨35480,301,4417621,100585751089314698,0⟩]) Kq
private theorem nh4N:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 127121358726597685270 4417622 5154713 0 12:=
 Bevel.agree (xs:=[⟨35555,298,4507152,101649480166574598,0⟩,⟨35706,298,4597214,102708472046372132,0⟩,⟨35726,293,4688333,103807873708927369,0⟩,⟨35823,291,4780010,104896460320113977,0⟩,⟨35919,289,4872336,105990375232996280,0⟩,⟨35987,286,4966013,107109056859745239,0⟩,⟨36081,284,5060013,108227119625023707,0⟩,⟨36174,282,5154712,109347182059241794,0⟩]) Kq
private theorem nh4I:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 127121358726597685270 5154713 5931492 0 12:=
 Bevel.agree (xs:=[⟨36266,280,5250123,110483237760763175,0⟩,⟨36327,277,5346420,111634803231207352,0⟩,⟨36417,275,5443657,112789404039960696,0⟩,⟨36568,275,5541224,113926357719291642,0⟩,⟨36719,275,5638791,115071318172128685,0⟩,⟨36870,275,5736358,116224000985817566,0⟩,⟨37021,275,5833924,117381398756222149,0⟩,⟨37172,275,5931491,118543470701157471,0⟩]) Kq
private theorem nh4J:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 127121358726597685270 5931492 6595722 0 12:=
 Bevel.agree (xs:=[⟨37323,275,6029058,119710174868695965,0⟩,⟨37475,275,6126625,120889240244463127,0⟩,⟨37626,275,6224192,122067887712427225,0⟩,⟨37777,275,6321758,123254727175517993,0⟩,⟨37928,275,6419325,124446054971780944,0⟩,⟨38079,275,6516892,125641822889573962,0⟩,⟨38201,275,6595721,126611149153032898,0⟩]) Kq
private theorem nh4K:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 127121358726597685270 6595722 6885191 0 12:=
 Bevel.agree (xs:=[⟨38323,275,6674550,127583314910457859,0⟩,⟨38384,275,6713964,128070454122039439,0⟩,⟨38445,275,6753378,128558292968503631,0⟩,⟨38506,275,6792793,129049310008106600,0⟩,⟨38567,275,6832207,129541248817859541,0⟩,⟨38597,275,6851914,129783441302660251,0⟩,⟨38628,275,6871621,130033883145476919,0⟩,⟨38649,275,6885190,130203638853117754,0⟩]) Kq
private theorem nh4L:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 127121358726597685270 6885191 6953155 0 12:=
 Bevel.agree (xs:=[⟨38670,275,6898759,130373476414999986,0⟩,⟨38691,275,6912328,130543395682310920,0⟩,⟨38712,275,6925897,130713396505751661,0⟩,⟨38733,275,6939466,130883478735537109,0⟩,⟨38743,275,6946251,130964498842161449,0⟩,⟨38754,275,6953154,131053642221395964,0⟩]) Kq
private theorem nh4M:Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 127121358726597685270 6953155 6953155 0 12:=
 Bevel.agree (xs:=[]) Kq
theorem nu5v:Bevel.PlanB 27 12:=⟨38000,15400,75000,275,127121358726597685270,ngB9,((((((nh4H.join nh4N).join nh4I).join nh4J).join nh4K).join nh4L).join nh4M)⟩
-- end ordinary ext_12_27
-- begin ordinary ext_12_28
private def nr32:List Swell.Node:=[⟨14,8111473⟩,⟨29,8118143⟩,⟨44,8124819⟩,⟨59,8131502⟩,⟨74,8138190⟩,⟨89,8144885⟩,⟨104,8151586⟩,⟨119,8158294⟩,⟨134,8165007⟩,⟨149,8171727⟩,⟨164,8178453⟩,⟨179,8185185⟩,⟨194,8191924⟩,⟨209,8198669⟩,⟨224,8205420⟩,⟨225,8205420⟩,⟨1710,8319837⟩,⟨3196,8655102⟩,⟨4682,9186578⟩,⟨6168,10175632⟩,⟨7654,11342851⟩,⟨9140,12568065⟩,⟨10625,13829753⟩,⟨12111,15117391⟩,⟨13597,16422579⟩,⟨15083,17740448⟩,⟨16569,19067745⟩,⟨18055,20402226⟩,⟨19540,21741393⟩,⟨21026,23085891⟩,⟨22512,24433954⟩,⟨23998,25784930⟩,⟨25484,27138313⟩,⟨26970,28493707⟩,⟨28455,29849885⟩,⟨29941,31208422⟩,⟨31427,32568199⟩,⟨32913,33929049⟩,⟨34399,35290832⟩,⟨35885,36653432⟩,⟨37370,38015834⟩,⟨38856,39379790⟩,⟨40342,40744312⟩,⟨41828,42109339⟩,⟨43314,43474820⟩,⟨44800,44840708⟩]
private theorem ngC0:Swell.Card 28 12 55000 22400 112000 395 582540485372119580473:=by
 have hp:Swell.pageMix 28 12 55000 22400 112000 395 0 8105254 nr32=true:=by decide+kernel
 refine Swell.plainCard hp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem nh4O:Bevel.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 582540485372119580473 3669988 4769505 0 12:=
 Bevel.agree (xs:=[⟨50888,469,3925877,420101659169214163,0⟩,⟨50921,457,4042826,426237492399416708,0⟩,⟨51222,457,4160028,432432329124760851,0⟩,⟨51381,451,4278610,438677261255404425,0⟩,⟨51463,442,4399504,445051340452962995,0⟩,⟨51689,439,4521422,451475958539282598,0⟩,⟨51836,433,4644987,457998394957923273,0⟩,⟨52058,430,4769504,464562884466818833,0⟩]) Kq
private theorem nh4U:Bevel.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 582540485372119580473 4769505 5814445 0 12:=
 Bevel.agree (xs:=[⟨52196,424,4895412,471219525881010148,0⟩,⟨52413,421,5022252,477896832515819257,0⟩,⟨52544,415,5151099,484732515766834675,0⟩,⟨52728,411,5281213,491587533081913335,0⟩,⟨52909,407,5412567,498530202450245174,0⟩,⟨53087,403,5545198,505529117563641810,0⟩,⟨53262,399,5679143,512588045600649313,0⟩,⟨53434,395,5814444,519719149940503743,0⟩]) Kq
private theorem nh4P:Bevel.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 582540485372119580473 5814445 6696208 0 12:=
 Bevel.agree (xs:=[⟨53735,395,5949996,526850457110966121,0⟩,⟨54036,395,6085548,534029513390008689,0⟩,⟨54337,395,6221100,541247494667389846,0⟩,⟨54638,395,6356651,548503900832282740,0⟩,⟨54939,395,6492203,555817366491246480,0⟩,⟨55090,395,6560204,559511110018560026,0⟩,⟨55241,395,6628206,563214261627105388,0⟩,⟨55392,395,6696207,566926749898890327,0⟩]) Kq
private theorem nh4R:Bevel.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 582540485372119580473 6696208 7050624 0 12:=
 Bevel.agree (xs:=[⟨55543,395,6764208,570648502181192099,0⟩,⟨55694,395,6832209,574379444586561898,0⟩,⟨55845,395,6900210,578119501992820338,0⟩,⟨55921,395,6934211,580005339293358663,0⟩,⟨55996,395,6968211,581868598043062046,0⟩,⟨56057,395,6995682,583386377873612853,0⟩,⟨56118,395,7023152,584913405958411528,0⟩,⟨56180,395,7050623,586466968606235874,0⟩]) Kq
private theorem nh4S:Bevel.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 582540485372119580473 7050624 7078095 0 12:=
 Bevel.agree (xs:=[⟨56241,395,7078094,587996945530668465,0⟩]) Kq
private theorem nh4Q:Bevel.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 582540485372119580473 6696208 7078095 0 12:=
 (nh4R.join nh4S)
private theorem nh4T:Bevel.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 582540485372119580473 7078095 7131441 0 12:=
 Bevel.agree (xs:=[⟨56302,395,7105564,589528376874771378,0⟩,⟨56323,395,7115021,590055926513360938,0⟩,⟨56364,395,7131440,591086398508299720,0⟩]) Kq
theorem nu5w:Bevel.PlanB 28 12:=⟨55000,22400,112000,395,582540485372119580473,ngC0,((((nh4O.join nh4U).join nh4P).join nh4Q).join nh4T)⟩
-- end ordinary ext_12_28
theorem nD1v:Contact.TwinPlan 27 12 162900000000000000 196 82:=
 Biv.twinTest.sound (xs:=[⟨4294582,4506,1982,3758,18,170,1,1,148540,39811977867357⟩,⟨5218937,3984,2071,3393,16,170,1,1,143086,36913184292023⟩,⟨6479632,3984,2071,3452,15,182,1,1,132861,40125859103292⟩,⟨6953154,4506,1982,4011,18,186,1,1,107449,42715815733025⟩]) Kq
theorem nD1w:Contact.TwinPlan 28 12 162900000000000000 196 82:=
 Biv.twinTest.sound (xs:=[⟨4466855,4078,1956,3407,16,170,1,1,131123,33425866378009⟩,⟨5507812,3838,1995,3275,15,174,1,1,121018,32667262894945⟩,⟨6812836,3838,1995,3368,15,182,1,1,105061,33783620025631⟩,⟨7131440,4349,1913,3909,18,186,1,1,74710,35155976648960⟩]) Kq
theorem not1(τ:Trace ρ fam D S)(src:Source ρ fam R E)
  (fit:Contact.Fits fam 131994)(hr:Rich fam jets R H (primary.price (Raw.index H)))
  (hecore:edgeCore H.totalDegree (Raw.index H)):False:=by
 obtain⟨q⟩:=src.table
 have h0:Rich fam jets R H 104700000000000000:=by
  refine⟨hr.toAtom,hr.full,lt_of_not_ge fun hn₀=> ?_⟩
  have hre:nap3.r≤H.totalDegree:=by rcases hecore with ⟨_,h|h⟩<;>rw[h]<;>decide
  have hte:nap3.t≤Raw.index H:=by rcases hecore with ⟨h,_⟩;rw[h];decide
  have hah:Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) nap3.z:=by
   rcases hecore with ⟨hu,hb|hb⟩<;>rw[hu,hb]<;>decide+kernel
  have hbd:104700000000000000+251+nap3.price (109-Raw.index H)<target:=by
   rcases hecore with ⟨hu,_⟩;rw[hu];decide+kernel
  have hd:=hr.reserve q.toSetup hre hte hah.sound
  obtain⟨G,hG⟩:=src.seed.retry (W:=nap3) q.toSetup hr.divides
   (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
  obtain⟨hg,hk⟩:=hG.focus q src.seed PassedgeTry1212.valid hd
  exact hg.reject q src.seed (graph_sound (na9x (hg.possible src.seed hk)))
 have h1:Rich fam jets R H 162900000000000000:=by
  refine⟨h0.toAtom,h0.full,lt_of_not_ge fun hn₀=> ?_⟩
  have hre:nap4.r≤H.totalDegree:=by rcases hecore with ⟨_,h|h⟩<;>rw[h]<;>decide
  have hte:nap4.t≤Raw.index H:=by rcases hecore with ⟨h,_⟩;rw[h];decide
  have hah:Ahead H.totalDegree (Raw.index H) 104700000000000000 nap4.z:=by
   rcases hecore with ⟨hu,hb|hb⟩<;>rw[hu,hb]<;>decide+kernel
  have hbd:162900000000000000+251+nap4.price (109-Raw.index H)<target:=by
   rcases hecore with ⟨hu,_⟩;rw[hu];decide+kernel
  have hd:=h0.reserve q.toSetup hre hte hah.sound
  obtain⟨G,hG⟩:=src.seed.retry (W:=nap4) q.toSetup h0.divides
   (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
  obtain⟨hg,hk⟩:=hG.focus q src.seed PassedgeTry27_12.valid hd
  exact hg.reject q src.seed (graph_sound (nc5J (hg.possible src.seed hk)))
 have h2:Rich fam jets R H (income H.totalDegree (Raw.index H)):=by
  refine⟨h1.toAtom,h1.full,lt_of_not_ge fun hn₀=> ?_⟩
  have htw:Contact.TwinPlan H.totalDegree (Raw.index H) 162900000000000000 196 82:=by
   rcases hecore with ⟨hu,hb|hb⟩
   · rw[hu,hb];exact nD1v
   · rw[hu,hb];exact nD1w
  obtain⟨F,hF,_,huF⟩:=htw.seed src h1 fit
  have hnF:=right_ne_zero_of_mul hF.ne
  have hy:Raw.index (H*F)≤82+Raw.index H:=by
   rw[index_mul h1.prime.ne_zero hnF,add_comm];exact Nat.add_le_add_right huF _
  have h':Rich fam jets (H*F) H 162900000000000000:=
   ⟨⟨h1.prime,dvd_mul_right ..,h1.positive⟩,h1.full,h1.large⟩
  have hre:nap4.r≤H.totalDegree:=by rcases hecore with ⟨_,h|h⟩<;>rw[h]<;>decide
  have hte:nap4.t≤Raw.index H:=by rcases hecore with ⟨h,_⟩;rw[h];decide
  have hah:Ahead H.totalDegree (Raw.index H) 162900000000000000 nap4.z:=by
   rcases hecore with ⟨hu,hb|hb⟩<;>rw[hu,hb]<;>decide+kernel
  have hbd:income H.totalDegree (Raw.index H)+251+nap4.price 82<target:=by
   rcases hecore with ⟨hu,hb|hb⟩<;>rw[hu,hb]<;>decide+kernel
  obtain⟨G,hG⟩:=hF.retry_cap (W:=nap4) q.toSetup h'.divides hy
   (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
  obtain⟨hg,hk⟩:=hG.focus q hF PassedgeTry27_12.valid (h'.reserve q.toSetup hre hte hah.sound)
  exact hg.reject q hF (graph_sound (nc5J (hg.possible hF hk)))
 have hplan:PlanB H.totalDegree (Raw.index H):=by
  rcases hecore with ⟨hu,hb|hb⟩
  · rw[hu,hb];exact nu5v
  · rw[hu,hb];exact nu5w
 exact τ.haltB_edge ⟨src.seed,fit,src.table⟩ h2 hecore hplan
end EdgeHalt
end Aster71.Swell
namespace Aster71.Biv
theorem nD1z:Contact.TwinPlan 25 7 16520000000000000 145 61:=
 twinTest.sound (xs:=[⟨4827839,1526,884,1373,9,145,2,1,7002,610930206114⟩,⟨5705152,1799,862,1475,5,135,1,1,19498,1145989232402⟩]) Kq
theorem nD1x:Contact.TwinPlan 8 12 28320000000000000 151 63:=
 twinTest.sound (xs:=[⟨1847866,1318,500,1080,10,145,4,1,196,94463154361⟩,⟨2239743,1545,586,1266,10,145,3,1,685,197287489358⟩,⟨2532825,1545,586,1266,9,155,3,1,750,208465836689⟩,⟨2812027,1545,586,1266,8,145,2,1,1318,235194934491⟩,⟨3219912,1492,611,1223,7,165,3,1,1116,237893123338⟩,⟨3565720,1492,611,1223,6,165,3,1,1284,250098705050⟩]) Kq
theorem nD1y:Contact.TwinPlan 9 12 28320000000000000 151 63:=
 twinTest.sound (xs:=[⟨2007378,1517,576,1183,6,135,2,1,1798,215796828813⟩,⟨2331217,1465,599,1201,9,145,3,1,861,191828552004⟩,⟨2722820,1465,599,1201,8,155,3,1,927,204174168473⟩,⟨3159269,1465,599,1201,7,165,3,1,1008,218806730915⟩,⟨3676924,1207,530,989,5,155,2,1,946,136567963390⟩,⟨3744006,1517,576,1183,3,155,2,1,1968,264996088358⟩]) Kq
theorem nD1t:Contact.TwinPlan 10 12 28320000000000000 151 63:=
 twinTest.sound (xs:=[⟨2143907,1491,565,1222,10,155,4,1,422,164058143635⟩,⟨2448713,1491,565,1222,9,165,4,1,469,172099490746⟩,⟨2727333,1491,565,1222,8,155,3,1,754,186788779296⟩,⟨3103893,1438,589,1179,7,165,3,1,917,202343420676⟩,⟨3413302,1438,589,1179,6,145,2,1,1702,230252682168⟩,⟨3922292,1328,636,1089,5,155,2,1,1985,253875052947⟩]) Kq
theorem nD1u:Contact.TwinPlan 11 12 28320000000000000 151 63:=
 twinTest.sound (xs:=[⟨2388874,1412,578,1158,8,145,3,1,861,171749467659⟩,⟨2691046,1465,556,1202,8,155,3,1,685,173735324771⟩,⟨3019829,1412,578,1158,7,165,3,1,828,186485200235⟩,⟨3381970,1204,493,987,5,145,2,1,827,112513206612⟩,⟨4100578,1052,557,862,4,155,2,1,1031,123856491486⟩]) Kq
end Aster71.Biv
end
end
section
-- PrimeFactor
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Tests Contact
namespace Full
variable(h:Full f y H b u T)
include h
theorem price_plain(new:Supply f.labels y 144500 63000 144500 (fun _ _=>True) freshSum)(g:Setup f y)(hp:Prior D f.labels y 144500 63000 0 0 0)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(h₀:0<n)
  (he:Licensed 144500 63000 b u 0 0 0 n (117717^2) freshSum):T.card<n:=by
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
  (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets.sub (hS.trans h.inside) (le_refl (3:Coord))
 exact hb.scene g.rates Dp hj ho hw (by positivity)
  (hb.ordinary g.rates Dp hj)
theorem price_start(mini:Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum)(new:Supply f.labels y 144500 63000 144500 (fun _ _=>True) freshSum)(g:Concrete k f y)(hp:Prior D f.labels y 144500 63000 0 0 0)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H}))(hR:PolyBox k m H)
  (hm:m≤1100000000)(h₀:0<n)(he:firstFee b u n)(hu:3≤u):
  T.card<n:=by
 rcases he with he|⟨hs₀,he⟩
 · exact h.price_plain new g.toSetup hp hd ha h₀ he
 have hx:=mini.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) Dp hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
  (peak_pos b u) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l hb e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨F,hF,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 refine hb.scene g.rates Dp hj ho hw (peak_pos b u).le ?_
 unfold peakFee
 split
 · rename_i hu
   obtain⟨κ₀,hι⟩:=g.properties.inclusion
   have hn':=g.properties.length
   have hx':=g.rates.bounds.2.2.1
   obtain⟨hcap,hu⟩:=hu
   exact hj.wide_reduced hb.speed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
    (hb.speed.vertical.trans hb.room.flat.le)
    (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
    hb.law hb.deg hb.indexSpeed (by unfold sRate vRate;omega) hb.active hcap hu.2 hb.prime hR hm
    ⟨F,hF,hdeg.trans Dp,hfw,by simp,hsf,hv⟩
 exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans Dp,hsf,hv⟩
end Full
end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
variable{p q:ℕ}
structure Launch(ρ:K →+* k) (fam:Family) (F:Form k) (E:Type) [Field E]
  [Algebra (Polynomial k) E]:Prop where
 ne:F≠0
 low:F.totalDegree≤251
 thin:Raw.index F≤109
 head:altitude 131994 F<186*178286
 vanishes:∀z∈fam.labels,eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) F)=0
theorem launch(ρ:K →+* k)(fam:Family)(fit:Fits fam 131994):
  ∃F:Form k,Launch ρ fam F E:=by
 obtain⟨F,hF,hn⟩:=JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
 obtain⟨hp,ha⟩:=mem_vault.mp hF
 obtain⟨hb,hh⟩:=(physical_iff Dp).mp hp
 obtain⟨hd,hi⟩:=full_box.mp (box_mono le_rfl le_rfl (by decide:30≤109) hb)
 refine⟨F,⟨hn,hd,hi,hh,fun z hz=> ?_⟩⟩
 rw[←aeval_eq_eval,←thick_one]
 exact sample_order (j:=0) (g:=46292) hz (fit z hz) Dp
  (by rw[mul_zero,add_zero];exact hh) ha
theorem Launch.higher(h:Launch ρ fam F E):altitude 131994 F<186*178286:=by
 suffices altitude 131994 F≤186*178286-1 by omega
 apply altitude_iff.mpr
 intro i hi
 have he:=ceiling 131994 F i hi
 have hh:=h.head
 omega
def Edge(b u:ℕ):=
 3≤u∧u≤15∧u≤3*b∧broad.limit u<b∧b<nau1 u
theorem low_window{u:ℕ}(h:3≤u)(hi:u≤109):
  (if u≤41 then 251 else if u≤64 then 197 else 0)≤na6v u∧(u≤15∨nau1 u≤(u+2)/3):=by
 have hc:check (fun i=>decide ((if i+3≤41 then 251 else if i+3≤64 then 197 else 0)≤na6v (i+3) ∧
   (i+3≤15∨nau1 (i+3)≤(i+3+2)/3))) 107=true:=by decide+kernel
 obtain⟨i,rfl⟩:∃i,u=i+3:=⟨u-3,by omega⟩
 exact of_decide_eq_true (checked hc (show i<107 by omega))
end Aster71.Contact
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLow
open MvPolynomial Finset Module Koala73.Geometry
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {F G:MvPolynomial Coord E}{x:Coord→E}{w:Coord→ℕ}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {a b c s v l m n:ℕ}
def dir(F G:MvPolynomial Coord E)(i:Coord):=
 if i=3 then 24*F else G*after 3 i
def engine(d:Derivation ℤ E E)(F G:MvPolynomial Coord E):Motion E Coord where
 D:=G*G
 R:=dr d G (dir F G) G+dr d G (dir F G) G
 v:=fun i=>G*dir F G i
 value:=0
theorem small (d : Derivation ℤ E E) (hG : WeightCap w a G)
    (hF : WeightCap w (w 3 + b) F) (hab : a ≤ b) (h : a+b ≤ c) (hc : w 0 ≤ c)
    (hw : ∀ i, WeightCap w (w i + (b-a)) (after 3 i : MvPolynomial Coord E)) :
    (engine d F G).Small w c := by
  have hd (i) : WeightCap w (w i + b) (dir F G i) := by
    unfold dir
    split
    · subst i
      simpa only [zero_add,map_ofNat] using ((WeightCap.const (w:=w) (24:E)).mul hF)
    exact (hG.mul (hw i)).mono (by omega)
  have he := dr_cap d G (dir F G) (hG.mono hab) hd hG
  exact ⟨(hG.mul hG).mono (by omega),(he.add he).mono h,
    fun i => (hG.mul (hd i)).mono (by omega),hc⟩
theorem regular(h:Aligned d x 3)(hn:eval x G≠0)
  (he:24*eval x F=eval x G*d (x 3)):(engine d F G).Regular d x:=by
 have hv (i:Coord):eval x (dir F G i)=eval x G*d (x i):=by
  unfold dir
  split
  · subst i
    rw[eval_mul,map_ofNat,he]
  rename_i hi
  have hh:=h.trimmed i hi
  rw[freeze_full] at hh
  rw[eval_mul,hh]
 refine⟨?_,?_,?_⟩
 · exact show eval x (G*G)≠0 by rw[map_mul];exact mul_ne_zero hn hn
 · simp only[engine,eval_add,dr_eval d _ _ x hv,eval_mul,Derivation.leibniz,smul_eq_mul]
 intro i
 simp only[engine,eval_mul,hv,mul_assoc]
structure Bounds(F G:MvPolynomial Coord E):Prop where
 first:WeightCap (fun _=>1) 198 F
 next:WeightCap Fin.val 87 F
 lead:WeightCap (fun _=>1) 197 G
 endCap:WeightCap Fin.val 84 G
theorem Bounds.one(h:Bounds F G)(d:Derivation ℤ E E)(hb:394≤ s):
  (engine d F G).Small (fun _=>1) s:=
 small d (a:=197) (b:=197) h.lead h.first le_rfl hb (by omega) (after_one 3)
theorem Bounds.idx(h:Bounds F G)(d:Derivation ℤ E E)(hb:169≤v):
  (engine d F G).Small Fin.val v:=
 small d (a:=84) (b:=85) h.endCap (h.next.mono Dp) Dp hb
  ((show(0:Coord).val≤169 by decide).trans hb) (after_index 3)
theorem Bounds.stream(h:Bounds F G)(hj:JetData f ι u d j T 3 n)
  (hc:Speeds B l s v)(hs:394≤ s)(hv:169≤v)
  (hn:∀z∈T,eval (j z) G≠0)
  (he:∀z∈T,24*eval (j z) F=eval (j z) G*d (j z 3)):
  OnCurve f ι u j T B l n (engine d F G).D ((engine d F G).flow d):=
 (engine d F G).onCurve (d:=d) (fun z hz=>regular (hj.aligned z hz) (hn z hz) (he z hz))
  hj.init hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj hc.pos
  (by rw[hc.first];exact h.one d hs) (by rw[hc.second];exact h.idx d hv)
  hc.horizontal hc.vertical
variable{basis:f.Basis}{r:Rate}{I₀ P:Ideal (MvPolynomial Coord E)}
theorem Bounds.allowed(h:Bounds F G)(hc:Speeds B l s v)(hs:394≤ s)
  (hv:169≤v):Allowed (B.chart E) G (1/(l:ℚ)):=by
 have hl:=hc.pos
 refine⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
 · rw[hc.first,one_mul]
   exact h.lead.mono (by omega)
 · rw[hc.second,one_mul]
   exact h.endCap.mono (by omega)
 rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
theorem Bounds.curves[CharP E 2130706433](h:Bounds F G)
  (hj:JetData f ι u d j T 3 n)(hc:Speeds B l s v)
  (hs:394≤ s)(hv:169≤v)(hg:G≠0)
  (he:∀z∈T,24*eval (j z) F=eval (j z) G*d (j z 3))
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  RateCap (B.chart E) I₀ T j (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P _ hp hd
 by_cases hG:G∈P
 · have hh:=has_variable hp.ne_top hG hg
   let i:=G.vars.max' hh
   have hi:i∈G.vars:=max'_mem _ _
   have hlaw:Law G i 197 84:=
    ⟨total_of_cap h.lead,h.endCap,fun _ ha=>le_max' _ _ ha⟩
   exact(hj.sub (Subset.refl _) (by omega:i≤3)).curve hlaw hi (by decide:197<2130706433)
    hc (by omega) (by omega) hr hn hl P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hG)) hp hd
 rw[←load_incident,add_div]
 let S:=incident P T j
 have hi:S⊆T:=incident_sub
 have hz:∀z∈S,j z∈zeroLocus E P:=fun _ h=>(mem_incident.mp h).2
 apply discard_one (hj.inj.mono hi) hp hd hG (h.allowed hc hs hv)
 let W:=S.filter fun z=>eval (j z) G≠0
 have hw:W⊆S:=filter_subset _ _
 have sub:=hj.sub (hw.trans hi) (le_refl 3)
 have hc':=h.stream sub hc hs hv (fun z hz=>(mem_filter.mp hz).2)
  (fun z hz=>he z (hi (hw hz)))
 refine hc'.onPrime hr hn hl ?_ hp hd (fun z hz'=>hz z (hw hz'))
 simpa only[Motion.flow,eval_X,engine] using sub.values
def driver(F G:MvPolynomial Coord E):PoleLow18.Driver E:=
 ⟨G,fun _=> -(24*F)⟩
theorem driver_mover(d:Derivation ℤ E E)(F G:MvPolynomial Coord E):
  PoleLow18.mover d (driver F G)=engine d F G:=by
 have he:PoleLow18.field d (driver F G)=dir F G:=by
  funext i
  by_cases hi:i=3
  · subst i
    simp[PoleLow18.field,driver,PoleLow18.sep,PoleLow18.num,dir,after]
  simp[PoleLow18.field,driver,PoleLow18.sep,dir,hi]
 simp only[PoleLow18.mover,PoleLow18.vel,he,engine]
 rfl
theorem Bounds.data(h:Bounds F G)(hs:394≤ s)(hv:169≤v):
  PoleLow18.Data (driver F G) (s/2) ((v+1)/2):=by
 refine⟨by omega,by omega,⟨h.lead.mono (by omega),h.endCap.mono (by omega)⟩,fun d=> ?_⟩
 change WeightCap _ _ (-(24*F))∧WeightCap _ _ (-(24*F))
 rw[←neg_mul]
 have he: -(24:MvPolynomial Coord E)=C (-(24:E)):=by simp[map_ofNat]
 rw[he]
 exact⟨(h.first.scal _).mono (by omega),(h.next.scal _).mono (by omega)⟩
end Aster71.Contact.JointSeed.FourthLow
namespace Aster71.PoleLow18
open MvPolynomial Koala73.Geometry
theorem mover_normal{E:Type} [Field E](d:Derivation ℤ E E)(R:Driver E):
  Normal d (mover d R):=by
 change deriv d R (sep R*sep R)=(sep R*sep R)*(vel d R (sep R)+vel d R (sep R))
 rw[scaled,Derivation.leibniz]
 simp only[smul_eq_mul]
 ring
end Aster71.PoleLow18
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
 {φ:MvPolynomial Coord E →+* F}{M N:Motion E Coord}
 {T:Finset K}{f:Family}{ι:K →+* E}{u:E}
 {j:K→ Coord→E}{B:Box Coord}
 {s v l n y:ℕ}{a:ℚ}{P Q:Ideal (MvPolynomial Coord E)}
theorem Heavy.nna8(h:Heavy B P T j s v l a 34000)(hs:Speeds B l s v)
  (hu:s≤500)(hM:M.Small B.S s)(hN:N.Small B.S 500)
  (hm:∀z∈T,M.Regular d (j z))(hn:∀z∈T,N.Regular d (j z)):
  Parallel d P M N:=by
 rw[hs.first] at hM hN
 have hh (i:Coord):N.D*M.v i-M.D*N.v i∈P:=by
  refine h.contains (hs.ordinary_charge _) (t:=1) Dp ?_ ?_
  · have h₀:=total_of_cap (hN.denom.mul (hM.velocity i))
    have h₁:=total_of_cap (hM.denom.mul (hN.velocity i))
    have h₂:=(totalDegree_sub ..).trans (max_le_max h₀ h₁)
    omega
  intro z hz
  rw[thick_one,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).velocity,(hn z hz).velocity,
   mul_left_comm,sub_self]
 intro A
 unfold Motion.differential
 rw[dr_apply,dr_apply,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
  add_sub_add_left_eq_sub,←sum_sub_distrib]
 apply Ideal.sum_mem
 intro i _
 rw[←mul_assoc,←mul_assoc,←sub_mul]
 exact Ideal.mul_mem_right _ _ (hh i)
end Aster71
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
theorem Trace.nnc1[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75318)(hl:l≤34000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:394≤ s)(hv:169≤v₀)(hs':s≤395)
  (graph:nc0r B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
  (hh:Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 34000)
  (hU:Prime U)(hU':U∈G)(hi:3∈U.vars)
  (hu:Law U 3 b₀ w₀)(hb':b₀≤251)(hw:w₀≤109)
  {A₀:PoleLow18.Driver E}(hdata:PoleLow18.Data A₀ (s/2) ((v₀+1)/2))
  (h₁:(PoleLow18.mover d A₀).Small B₀.S s)(h₂:(PoleLow18.mover d A₀).Small B₀.T v₀)
  (hm:∀z∈T,(PoleLow18.mover d A₀).Regular d (j₀ z))
  (hV:V∉Ideal.span {U})(hVd:V.totalDegree≤7652)(hVw:WeightCap Fin.val 3284 V)
  (hVz:∀z∈T,eval (j₀ z) V=0)
  (hR:R∈G)(hR':pderiv 3 R∉G)(hreg:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  {b₁:ℕ}(hLaw:Law R 3 b₁ w₁)(hb₁:b₁≤251)(ha₁:w₁≤109)
  (hRk:ShortEq k R)(hUk:ShortEq k U)(hVk:ShortEq k V):
  Cap (load G T j₀ (fun _=>1)) 2 ((4137297801/(l:ℚ)^2)*coeff (B₀.chart E) G 2):=by
 have hc:r.c+1≤117717:=by have:=hr.tight;omega
 let M:=PoleLow18.mover d A₀
 have hM:Normal d M:=PoleLow18.mover_normal d A₀
 have h₀:M.value=0:=rfl
 have hD (z:K) (hz:z∈T):eval (j₀ z) (PoleLow18.sep A₀)≠0:=by
  intro he'
  apply(hm z hz).unit
  change eval _ (PoleLow18.sep A₀*PoleLow18.sep A₀)=0
  rw[map_mul,he',zero_mul]
 have hs₁:(scalarMotion d R).Small B₀.S 500:=by
  rw[he.first];exact hLaw.first Dp (by omega)
 have hs₂:(scalarMotion d R).Small B₀.T 213:=by
  rw[he.second];exact hLaw.second (by omega)
 have hreg' (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (hjet.aligned z hz).full_regular (by rw[←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
 have hmem:V∈G:=hh.contains (he.ordinary_charge V)
  (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (by rw[aeval_eq_eval];exact hVz z hz))
 have hdeg:=hu.ordinary.trans hb'
 have ht:=hh.nna2 he (p:=2130706433) Dp Dp
  hLaw h₁ h₂ hm hR hR' hb₁ hU' hU hdeg ⟨V,hV,hVd,hVz⟩
 have hpar:=hh.nna8 he (by omega) h₁ hs₁ hm hreg'
 have ht₀:T.Nonempty:=by
  by_contra! h
  apply hh.excess
  apply load_unit hh.dim_eq
  rw[h,card_empty,Nat.cast_zero]
  positivity
 obtain⟨y,hy⟩:=ht₀
 have hmG:M.D∉G:=fun h'=>(hm y hy).unit (by rw[←aeval_eq_eval];exact hh.sites y hy _ h')
 have hsG:(scalarMotion d R).D∉G:=fun h'=>(hreg' y hy).unit
  (by rw[←aeval_eq_eval];exact hh.sites y hy _ h')
 have hst:=hpar.tangent hh.prime (le_refl _) hmG ht
 have hsepD:PoleLow18.sep A₀∉G:=fun he'=>hD y hy (by rw[←aeval_eq_eval];exact hh.sites y hy _ he')
 have hcheck:(scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∉G:=by
  intro h'
  have hstable:GraphStableLow18 G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R:=
   ⟨hh,hjet,hR,hR',hreg',hs₂,hst,h'⟩
  exact hstable.closed hι hd' hchar hr hn hn' (by omega) hl h3 he.second
   (by intro i;rwa[he.first,mul_one]) he.vertical hRk
   (chart_two hU' hUk hU hV hmem (Or.inl hVk))
 obtain⟨hb₂,hx,_⟩:=hr.bounds
 have hnc:M.check d b ι (ν Polynomial.X) n r.x∉G:=fun h'=>
  hcheck ((hpar.check hh.prime (le_refl _) hmG hsG ht hM (Aster71.scalar_rate d R)
   (show M.value=(scalarMotion d R).value from h₀)
   hjet.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp h')
 obtain⟨L,hL,hcost,haux,hsep⟩:=Shadow.nnb7 hh.prime hh.dim_eq hR hR' hst he (by omega) hs' (by omega)
  hU hi hu hs hb' hw hv hV hVd hVw hU' hmem
 have hgd:affineDegree G≤1921000:=by
  refine(joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
  exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide:251*7652≤1921000)
 have hpd:=active_partial (hdeg.trans_lt (by decide:251<2130706433)) hi
 let Y₀:=T.filter (fun z=>eval (j₀ z) L≠0)
 have hy:Y₀⊆T:=filter_subset _ _
 have hj:=hjet.sub hy (le_refl 3)
 have hreg₁:=fun z hz=>hreg' z (hy hz)
 refine cap_mono ?_ (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right (nc9i (l:=l) hc).2.1 (coeff_nonneg hh.dim_eq.le))
 refine hh.curves.discard (d:=2) hh.pos Dp le_rfl hh.prime hh.dim_eq hL
  (hcost.allowed he.pos he.horizontal he.vertical) ?_
 by_contra hex
 obtain⟨P,hle,htrace,hstill⟩:=graph A₀ G Y₀ hdata hh.prime hh.dim_eq hsepD
  (fun z hz=>hh.sites z (hy hz)) (fun z hz=>hD z (hy hz)) (fun z hz=>hm z (hy hz)) hj hnc hex
 exact Trace.nm98 hj he hι hd' hchar hr hn hn' hmax hl h3 ha (by omega) (by omega) hs' hh.prime hh.dim_eq hgd
  h₀ ht h₁ h₂ (fun z hz=>hm z (hy hz)) hM hpar hs₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
  (L:=L) (fun z hz=>(mem_filter.mp hz).2) haux hsep hcheck hle htrace hnc hstill
end Aster71
end
set_option linter.all false
set_option Elab.async false
-- SweepReduced
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
open Contact.JointSeed.FourthLow
variable{X₀ Y₀:MvPolynomial Coord E}{c:ℚ}{w₂:ℕ}
theorem Heavy.nuU8[CharP E 2130706433]
  (hh:Heavy B₀ G T j₀ s v₀ l c 34000)(he:Speeds B₀ l s v₀)
  (hj:JetData f ι u d j₀ T 3 n)
  (hs:394≤ s)(hv:169≤v₀)(hd:NaturalDeriv k d)
  (hu:Law U 3 b₀ w₀)(hi:3∈U.vars)(hb':b₀≤251)(hw':w₀≤109)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)(hUg:U∈G)
  (mode:(b₀≤198∧w₀≤87)∨ ∃X₀ Y₀ w₂,Bounds X₀ Y₀∧Y₀≠0 ∧
   PolyBox k w₂ Y₀∧w₂≤1100000000 ∧
   ∀z∈T,24*eval (j₀ z) X₀=eval (j₀ z) Y₀*d (j₀ z 3)):
  ∃(A₀:PoleLow18.Driver E), ∃R L b₁ a,Law R 3 b₁ a∧b₁≤251∧a≤109 ∧
   R∈G∧pderiv 3 R∉G∧ShortEq k R ∧
   PoleLow18.Data A₀ (s/2) ((v₀+1)/2)∧(PoleLow18.mover d A₀).Small B₀.S s∧(PoleLow18.mover d A₀).Small B₀.T v₀ ∧
   L∉G∧Tariff B₀ s v₀ L 2 ∧
   ∀z∈T,eval (j₀ z) L≠0→eval (j₀ z) (pderiv 3 R)≠0∧(PoleLow18.mover d A₀).Regular d (j₀ z):=by
 have small (R:MvPolynomial Coord E) (b₁ a:ℕ) (hf:Law R 3 b₁ a)
   (hb₁:b₁≤198)(ha₁:a≤87)(hmem:R∈G)(hunk:pderiv 3 R∉G)
   (hRk:ShortEq k R):
   ∃(A₀:PoleLow18.Driver E), ∃R L b₁ a,Law R 3 b₁ a∧b₁≤251∧a≤109 ∧
   R∈G∧pderiv 3 R∉G∧ShortEq k R ∧
   PoleLow18.Data A₀ (s/2) ((v₀+1)/2)∧(PoleLow18.mover d A₀).Small B₀.S s∧(PoleLow18.mover d A₀).Small B₀.T v₀ ∧
   L∉G∧Tariff B₀ s v₀ L 2 ∧
   ∀z∈T,eval (j₀ z) L≠0→eval (j₀ z) (pderiv 3 R)≠0∧(PoleLow18.mover d A₀).Regular d (j₀ z):=by
  refine⟨PoleLow18.implicitDriver R,R,pderiv 3 R,b₁,a,hf,by omega,by omega,hmem,hunk,hRk,
   PoleLow18.from_law hf (by omega) (by omega) (by omega) (by omega),?_,?_,hunk,⟨?_,?_⟩,?_⟩
  · rw[he.first,PoleLow18.implicit_mover];exact hf.first he.ordinary (by omega)
  · rw[he.second,PoleLow18.implicit_mover];exact hf.second (by omega)
  · rw[he.first];exact((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
  · rw[he.second];exact(hf.index.pd 3).mono (by omega)
  rw[PoleLow18.implicit_mover]
  exact fun z hz hx=>⟨hx,(hj.aligned z hz).full_regular
   (by rw[←aeval_eq_eval];exact hh.sites z hz _ hmem) hx⟩
 rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hrel⟩
 · obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
    hh.full he hj.aligned (by omega) hu hi (by omega:b₀<2130706433) hUg
   exact small R b₀ a hf hb (by omega) hmem hunk (hder.graph_shortLow18 hd hU hu' (hu.ordinary.trans hb'))
 by_cases hY:Y₀∈G
 · have hm:=has_variable hh.prime.ne_top hY hy
   let i:=Y₀.vars.max' hm
   have hi':i∈Y₀.vars:=max'_mem _ _
   have hlaw:Law Y₀ i 197 84:=
    ⟨total_of_cap hh₁.lead,hh₁.endCap,fun _ ha=>le_max' _ _ ha⟩
   obtain⟨F,k',t,hF,_,h₁,h₂,h₃,h₄⟩:=
    hlaw.trace hi' (Derived.base (d:=d) (H:=Y₀)) (by decide:197<2130706433) hh.prime.ne_top hY
   obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=hh.prolonged he hj.aligned Dp hF h₂ h₃ h₄
   exact small R 197 a hf Dp (by omega) hmem hunk
    (hder.graph_shortLow18 hd hy' hy'' (hlaw.ordinary.trans Dp))
 obtain⟨R,a,hf,hf',hder,hmem,hunk⟩:=
  hh.full he hj.aligned (by omega) hu hi (by omega:b₀<2130706433) hUg
 refine⟨driver X₀ Y₀,R,Y₀*pderiv 3 R,b₀,a,hf,hb',by omega,hmem,hunk,
  hder.graph_shortLow18 hd hU hu' (hu.ordinary.trans hb'),hh₁.data hs hv,
  ?_,?_,hh.prime.mul_notMem hY hunk,⟨?_,?_⟩,?_⟩
 · rw[he.first,driver_mover];exact hh₁.one d hs
 · rw[he.second,driver_mover];exact hh₁.idx d hv
 · rw[he.first];exact(hh₁.lead.mul ((WeightCap.of_total hf.ordinary).pd 3)).mono (by omega)
 · rw[he.second];exact(hh₁.endCap.mul (hf.index.pd 3)).mono (by omega)
 rw[driver_mover]
 intro z hz hx
 rw[map_mul] at hx
 exact⟨right_ne_zero_of_mul hx,regular (hj.aligned z hz) (left_ne_zero_of_mul hx) (hrel z hz)⟩
theorem JetData.nnb0[CharP E 2130706433]
  (hjet:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (he:Speeds B₀ l s v₀)(hι:ι=(lifted E).comp κ₀)(hd':NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hmax:r.surface≤75318)(hl:l≤34000)(h3:3∣l)(ha:l*v₀≤B₀.a)
  (hs:394≤ s)(hv:169≤v₀)(hs':s≤395)
  (hu:Law U 3 b₀ w₀)(mode:(b₀≤198∧w₀≤87)∨ ∃X₀ Y₀ w₂,Bounds X₀ Y₀∧Y₀≠0 ∧
   PolyBox k w₂ Y₀∧w₂≤1100000000 ∧
   ∀z∈T,24*eval (j₀ z) X₀=eval (j₀ z) Y₀*d (j₀ z 3))
  (hi:3∈U.vars)(hb':b₀≤251)(hw':w₀≤109)(hq:Prime U)
  (hU:PolyBox k w₁ U)(hu':w₁≤1100000000)
  (haux:∃V,V∉Ideal.span {U}∧V.totalDegree≤7652∧WeightCap Fin.val 3284 V ∧
   ShortEq k V∧ ∀z∈T,eval (j₀ z) V=0):
  RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _=>1) 2 (4137533235/(l:ℚ)^2):=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=haux
 have hc':=hr.bounds.2.2.2.1
 have hc:r.c+1≤117717:=by have:=hr.tight;omega
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 obtain⟨hcost,_,hend⟩:=Trace.nc9i (l:=l) hc
 intro P hP hprime hdim
 let W₀:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/l
 let A₀:=C₀*(34000/l)
 let M₀:=coeff (B₀.chart E) P 2
 have hm:0≤M₀:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hW:W₀⊆T:=incident_sub
 have hz (z:K) (hw:z∈W₀):j₀ z∈zeroLocus E P:=(mem_incident.mp hw).2
 have hj:=hjet.sub hW (le_refl 3)
 have hcur:RateCap (B₀.chart E) P W₀ j₀ (fun _=>1) 1 C₀:=by
  rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hrel⟩
  · exact((hj.curve hu hi (by omega:b₀<2130706433) he (by omega) (by omega) hr
     (by omega) (by omega)).restrict hP)
  exact hh₁.curves (I₀:=P) hj he hs hv hy
   (fun z hz=>hrel z (hW hz)) hr (by omega) (by omega)
 have hbase:=hP (Ideal.mem_span_singleton_self U)
 rw[←load_incident]
 have hdir:4137297801/(l:ℚ)^2≤4137533235/(l:ℚ)^2:=
  div_le_div_of_nonneg_right (by norm_num) (by positivity)
 by_cases hh:Cap (load P W₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
 have hh₀:Heavy B₀ P W₀ j₀ s v₀ l C₀ 34000:=
  ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa[A₀,M₀] using hh⟩
 obtain⟨A,R,L,b₁,a,hf,hb₁,ha₁,hmem,hunk,hRk,hdata,h₁,h₂,hL,hcostL,hreg⟩:=
  hh₀.nuU8 he hj hs hv hd' hu hi hb' hw' hU hu' hbase
   (mode.imp_right (by
    rintro ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅⟩
    exact⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,fun z hz=>h₅ z (hW hz)⟩))
 let S₀:=W₀.filter (fun z=>eval (j₀ z) L≠0)
 have hS:S₀⊆W₀:=filter_subset _ _
 refine cap_mono ?_ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hend hm)
 refine hcur.discard (d:=2) hC Dp le_rfl hprime hdim hL
  (hcostL.allowed he.pos he.horizontal he.vertical) ?_
 by_cases hex:Cap (load P S₀ j₀ (fun _=>1)) 2 (A₀*M₀)
 · exact cap_mono hex (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
 have hheavy:Heavy B₀ P S₀ j₀ s v₀ l C₀ 34000:=
  ⟨hprime,hdim,fun z hz'=>hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
   by simpa[A₀,M₀] using hex⟩
 exact Trace.nnc1 (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
  (PoleLow18.graph_cut he (by omega) (by omega) hr hmax (by omega)) hheavy hq hbase hi hu hb' hw'
  hdata h₁ h₂ (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).2)
  hV hVd hVw (fun z hz=>hVz _ (hW (hS hz))) hmem hunk
  (fun z hz=>(hreg z (hS hz) (mem_filter.mp hz).2).1) hf hb₁ ha₁
  hRk (hU.graph_shortLow18 hu' (hu.ordinary.trans hb')) hVk
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.FourthLow
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
 {F G:MvPolynomial Coord E} {x:Coord→E} {w:Coord→ℕ}
 {T:Finset K} {f:Family} {ι:K →+* E} {u:E}
 {j:K→ Coord→E} {B:Box Coord}
 {a b c s v l m n:ℕ}
section
variable {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 {ρ:K →+* k} {A Q:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
theorem Result.bounds (h:Result ρ f A Q):Bounds (toE A) (toE Q):=by
 refine⟨WeightCap.of_total ?_,?_,WeightCap.of_total ?_,?_⟩
 · rw[base_degree];exact h.left.1
 · have hh:=h.left.2
   rw[←base_index (E:=E)] at hh
   exact fun a ha=>(Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh
 · rw[base_degree];exact h.right.1
 · have hh:=h.right.2
   rw[←base_index (E:=E)] at hh
   exact fun a ha=>(Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh
theorem Result.law (h:Result ρ f A Q) (hd:NaturalDeriv k d):
  ∀z∈f.labels,24*eval (jets z) (toE A)=eval (jets z) (toE Q)*d (jets z 3):=by
 intro z hz
 let L:=(f.g z).map ρ
 change 24*eval (point E L) (toE A)=eval (point E L) (toE Q) *
   d (algebraMap (Polynomial k) E (state L 3))
 rw[read_field,read_field,hd,←map_ofNat (algebraMap (Polynomial k) E),
  ←map_mul,←map_mul]
 exact congrArg _ ((h.hits z hz).trans (mul_comm ..))
end
end Aster71.Contact.JointSeed.FourthLow
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] [Infinite E] [CharP E 2130706433]
 {k:Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E} {x:Coord→E}
 {B:Box Coord} {b u i j m n a w q r t z l v:ℕ}
 {f:Family} {T S:Finset K} {y:K→ Coord→E} {e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
open Tests Contact
namespace Full
variable (h:Full f y H b u T)
include h
open Contact.JointSeed.FourthLow
theorem price_fast (mini:Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum) (new:Supply f.labels y 144500 63000 144500 (fun _ _=>True) freshSum) (g:Concrete k f y) (hp:Prior D f.labels y 144500 63000 0 0 0)
  (hd:∀x∈T,eval (y x) D≠0)
  (ha:Accessible (Ideal.span {H})) (hR:PolyBox k m H)
  (hm:m≤1100000000) (he:fastFee b u) (hu:u≤109)
  (mode:(b≤198∧u≤87)∨ ∃F G q,Bounds F G∧G≠0∧PolyBox k q G ∧
   q≤1100000000∧ ∀z∈f.labels,24*eval (y z) F=eval (y z) G*g.d (y z 3)):
  T.card≤nab5 b u:=by
 obtain⟨n,h₀,hnn,hs₀,he⟩:=he
 refine le_trans (le_of_lt ?_) hnn
 have hx:=mini.auxiliary (hp.narrow Dp Dp le_rfl le_rfl le_rfl)
  h.toTypeCap h.derivative (h.coprime hd) Dp hs₀
 by_contra! hn
 obtain⟨S,hS,hs⟩:=exists_subset_card_eq hn
 refine FastLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
  (by norm_num) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
  (fun x hx=>hd x (hS hx)) (fun x hx=>h.vanishes x (hS hx)) ?_
 intro B l s ht e ho hw
 have hj:=g.jets_at (hS.trans h.inside)
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
 have he:Speeds B l 394 169:=ht.speed
 have ha:=ht.scale
 have hc:g.rate.c+1≤117717:=by have:=g.rates.tight;omega
 have hn':=g.properties.length
 have hx':=g.rates.bounds.2.2.1
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have he':=g.rates.bounds.2.2.2.1
 have hs₁:=h.small
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 refine⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact hj.nnb0 he hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
    (he.vertical.trans ht.toRoom.flat.le) Dp Dp Dp
    (h.toTypeCap.model ht.toRoom).law
    (mode.imp_right (by
     rintro ⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,h₅⟩
     exact⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,fun z hz=>h₅ z (h.inside (hS hz))⟩))
    h.active h.small hu h.prime hR hm
    ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩
 rcases mode with ⟨hb,hu'⟩ | ⟨X₀,Y₀,q,hb,hg,hG,hq,hlaw⟩
 · exact(hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
    (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
 exact(hb.curves hj he Dp Dp hg
  (fun z hz=>hlaw z (h.inside (hS hz))) g.rates (by omega) (by omega)).mono
  (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
end Full
end Aster71.Layers
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable {k E:Type} [Field k] [Field E] [Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E] {b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Layers Koala73.Protocol
variable {f:Family} {y:K→ Coord→E} {T S₀:Finset K}
 {W:Trial} {D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433] [Infinite E]
open Tests
theorem credit_add (hF:F≠0) (hG:G≠0):
  nab5 F.totalDegree (index F)+nab5 G.totalDegree (index G) ≤
  nab5 (F*G).totalDegree (index (F*G)):=by
 rw[totalDegree_mul_of_isDomain hF hG,index_mul hF hG]
 have h₀:=index_le_degree F
 have h₁:=index_le_degree G
 unfold nab5
 omega
theorem spread_fast (hr:R≠0)
  (hj:Set.InjOn (fun z=>y z 0) (T:Set K))
  (h:∀H,Atom R H→(locus y T H).card≤nab5 H.totalDegree (index H)):
  (locus y T R).card≤R.totalDegree+nab5 R.totalDegree (index R):=by
 induction R using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>exact False.elim (hr rfl)
 | h₂ F hF=>simp[locus_unit hF]
 | h₃ F H hF hp ih=>
  have h₀:(locus y T H).card≤H.totalDegree+nab5 H.totalDegree (index H):=by
   rcases Nat.eq_zero_or_pos (index H) with he|he
   · exact(locus_zero hp he hj).trans (Nat.le_add_right ..)
   exact(h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
  have h₁:=ih hF (fun G hG=>
   h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
  rw[locus_mul]
  have h₃:=credit_add hp.ne_zero hF
  have h₄:=totalDegree_mul_of_isDomain hp.ne_zero hF
  exact(card_union_le ..).trans (by omega)
end Aster71.Raw
end
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable {E:Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable {fam:Family} {ρ:K →+* k} {z:K}
variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
variable {p q:ℕ}
open JointSeed.FourthLow
def nc0u (g:Concrete k fam jets):Prop:=
 ∃(X₀ Y₀:MvPolynomial Coord E) (w:ℕ),Bounds X₀ Y₀∧Y₀≠0∧PolyBox k w Y₀ ∧
  w≤1100000000∧ ∀z∈fam.labels,24*eval (jets z) X₀=eval (jets z) Y₀*g.d (jets z 3)
set_option maxHeartbeats 3200000 in
theorem nl2K (ρ:K →+* k) (fam:Family) (fit:Fits fam 131994) (g:Concrete k fam (fieldJet E ρ fam)):
  ∃F,Launch ρ fam F E∧((F.totalDegree≤198∧Raw.index F≤87)∨nc0u (ρ:=ρ) g):=by
 obtain⟨A,Q,h⟩:=exists_equation ρ fam fit
 by_cases hQ:Q=0
 · subst Q
   have hn:A≠0:=h.live.resolve_right (by simp)
   refine⟨A,⟨hn,h.left.1.trans Dp,h.left.2.trans Dp,h.fh.trans Dp,?_⟩,
    Or.inl h.left⟩
   intro z hz
   have hh:=h.law g.properties.deriv z hz
   rw[map_zero,map_zero,zero_mul] at hh
   have h₂:(24:E)≠0:=by
    simpa only[Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr Dp
   exact(mul_eq_zero.mp hh).resolve_left h₂
 obtain⟨F,hF⟩:=launch (E:=E) ρ fam fit
 have hQ':toE Q≠0:=(map_ne_zero_iff _ (MvPolynomial.map_injective _
  (IsFractionRing.injective (Polynomial k) E))).mpr hQ
 exact⟨F,hF,Or.inr ⟨toE A,toE Q,147*178286-131994,h.bounds,hQ',
  polyBox_map (altitude_iff.mp h.gh.le),by decide,h.law g.properties.deriv⟩⟩
theorem Launch.fast_first (h:Launch ρ fam F E) (hc:fam.labels.card=264940000000000000)
  (fit:Fits fam 131994) (g:Concrete k fam jets)
  (mode:(F.totalDegree≤198∧Raw.index F≤87)∨nc0u g):
  ∃H,Atom F H∧((Raw.index H≤12∧H.totalDegree≤broad.limit (Raw.index H)) ∨
   Edge H.totalDegree (Raw.index H)) ∧
   nab5 H.totalDegree (Raw.index H)<(hits fam jets H).card:=by
 by_contra! no
 have cap (H) (hH:Atom F H):(locus jets fam.labels H).card≤nab5 H.totalDegree (Raw.index H):=by
  by_contra! hn
  have hl:focusOnly.price (Raw.index H)<(hits fam jets H).card:=by
   have hle:focusOnly.price (Raw.index H)≤nab5 H.totalDegree (Raw.index H):=by
    have hd:=index_le_degree H
    change 2000*Raw.index H*1000000000000≤(1980*max (Raw.index H) (3*H.totalDegree-644)+137*H.totalDegree)*1000000000000
    omega
   exact hle.trans_lt hn
  have hg:Excess fam jets F 1 H focusOnly:=by
   refine⟨hH,by simpa using hH.divides,?_⟩
   rw[sites_one]
   exact hl
  have hd:=Reserve.one (W:=focusOnly) fam jets F rfl rfl
  have hq:=fun x hx=>(site_mem.mp (show x∈sites fam jets 1 H from hx)).1.2
  have hx:=(degree_factor h.ne hH.divides).trans h.low
  have hi:=(index_factor h.ne hH.divides).trans h.thin
  have hu:PolyBox k (186*178286) (toE H):=
   polyBox_map (altitude_iff.mp ((altitude_factors _ h.ne hH.divides).trans h.head.le))
  obtain⟨hf,ha,_⟩:=PassfocusOnly.valid.focus g hg.incidence hd.prior hq hg.positive
   (by change H.totalDegree+0≤251;omega) (by change Raw.index H+0≤109;omega)
   hu Dp hg.large.le
  have low:=hf.low
  have he:broad.limit (Raw.index H)<H.totalDegree:=by
   by_contra! hh
   have small:Raw.index H≤12:=by
    by_contra! hbig
    have hu:broad.limit (Raw.index H)=0:=by
     unfold broad Trial.limit
     rw[List.getElem?_eq_none (by simp;omega)]
     rfl
    exact hH.degree_pos.not_ge (hh.trans hu.le)
   exact(no H hH (Or.inl ⟨small,hh⟩)).not_gt hn
  by_cases hover:65≤Raw.index H∧na6v (Raw.index H)<H.totalDegree
  · have htest:=fastScan.sound fastReady hover.1 hi (index_le_degree H) hover.2 hx low
    have hh:=hf.price_fast (tiny_supply ρ fam (fun {_} hz=>fit _ hz))
     (early_supply Biv.launch_surplus ρ fam (fun {_} hz=>fit _ hz))
     g hd.prior hq ha hu Dp htest hi
     (mode.imp_left (fun hsmall=>⟨(degree_factor h.ne hH.divides).trans hsmall.1,
      (index_factor h.ne hH.divides).trans hsmall.2⟩))
    rw[sites_one] at hh
    exact hn.not_ge hh
  by_cases hmid:42≤Raw.index H∧Raw.index H≤64∧198≤H.totalDegree
  · have hh:=hf.price_mid (tiny_supply ρ fam (fun {_} hz=>fit _ hz))
     (early_supply Biv.launch_surplus ρ fam (fun {_} hz=>fit _ hz))
     g hd.prior hq ha hu Dp hmid.1 hmid.2.1 hmid.2.2 hx
    rw[sites_one] at hh
    exact hn.not_ge hh
  have clear:nau1 (Raw.index H)≤H.totalDegree∧H.totalDegree≤na6v (Raw.index H):=by
   by_contra! hbad
   have hw:=low_window low hi
   have hd:=index_le_degree H
   split at hw
   · exact(no H hH (Or.inr ⟨low,by omega,hd,he,by omega⟩)).not_gt hn
   · split at hw
     · exact(no H hH (Or.inr ⟨low,by omega,hd,he,by omega⟩)).not_gt hn
     · omega
  obtain⟨n₀,hpos,hle,Hstart⟩:=screenScan.sound screened low low hi clear.1 clear.2
  have hh:=hf.price_start (tiny_supply ρ fam (fun {_} hz=>fit _ hz))
   (early_supply Biv.launch_surplus ρ fam (fun {_} hz=>fit _ hz))
   g hd.prior hq ha hu Dp hpos Hstart low
  rw[sites_one] at hh
  exact hn.not_ge (hh.le.trans hle)
 have ht:=spread_fast h.ne g.jets.values cap
 have he:locus jets fam.labels F=fam.labels:=filter_true_of_mem h.vanishes
 rw[he,hc] at ht
 change 264940000000000000≤F.totalDegree+(1980*max (Raw.index F) (3*F.totalDegree-644)+137*F.totalDegree)*1000000000000 at ht
 have:=h.low
 have:=h.thin
 omega
end Aster71.Contact
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section
namespace Aster71.Contact
open Layers Tests Raw Biv
private def EdgeGoal(b u:ℕ):Prop:=
 Below b u (251+b) (109+u) (primary.price u) ∧
 (GridCertificate 131994 b u (primary.price u) ∨
  (∃(W:Trial)(_:W.Checked)(_:∀{e v},possible W e v→ graphI e v (W.price v) true)(n:ℕ),
   W.r≤b∧W.t≤u∧Ahead b u (primary.price u) W.z ∧
   n+251+W.price (109-u)<target∧GridCertificate 131994 b u n) ∨
  Swell.edgeCore b u)
private theorem edge_u3{b:ℕ}(h₃:3≤3*b)(h₄:broad.limit 3<b)(h₅:b<nau1 3):EdgeGoal b 3:=by
 unfold EdgeGoal
 rw[show broad.limit 3=45 by decide+kernel] at h₄
 rw[show nau1 3=51 by decide+kernel] at h₅
 have hl:46≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl nk23⟩
 · exact⟨by decide+kernel,Or.inl nk27⟩
 · exact⟨by decide+kernel,Or.inl nk3a⟩
 · exact⟨by decide+kernel,Or.inl nk3d⟩
 · exact⟨by decide+kernel,Or.inl nk3f⟩
private theorem edge_u4{b:ℕ}(h₃:4≤3*b)(h₄:broad.limit 4<b)(h₅:b<nau1 4):EdgeGoal b 4:=by
 unfold EdgeGoal
 rw[show broad.limit 4=42 by decide+kernel] at h₄
 rw[show nau1 4=50 by decide+kernel] at h₅
 have hl:43≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl nk2S⟩
 · exact⟨by decide+kernel,Or.inl nk2W⟩
 · exact⟨by decide+kernel,Or.inl nk20⟩
 · exact⟨by decide+kernel,Or.inl nk24⟩
 · exact⟨by decide+kernel,Or.inl nk28⟩
 · exact⟨by decide+kernel,Or.inl nk3b⟩
 · exact⟨by decide+kernel,Or.inl nk3e⟩
private theorem edge_u5{b:ℕ}(h₃:5≤3*b)(h₄:broad.limit 5<b)(h₅:b<nau1 5):EdgeGoal b 5:=by
 unfold EdgeGoal
 rw[show broad.limit 5=40 by decide+kernel] at h₄
 rw[show nau1 5=49 by decide+kernel] at h₅
 have hl:41≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl nk2L⟩
 · exact⟨by decide+kernel,Or.inl nk2P⟩
 · exact⟨by decide+kernel,Or.inl nk2T⟩
 · exact⟨by decide+kernel,Or.inl nk2X⟩
 · exact⟨by decide+kernel,Or.inl nk21⟩
 · exact⟨by decide+kernel,Or.inl nk25⟩
 · exact⟨by decide+kernel,Or.inl nk29⟩
 · exact⟨by decide+kernel,Or.inl nk3c⟩
private theorem edge_u6{b:ℕ}(h₃:6≤3*b)(h₄:broad.limit 6<b)(h₅:b<nau1 6):EdgeGoal b 6:=by
 unfold EdgeGoal
 rw[show broad.limit 6=38 by decide+kernel] at h₄
 rw[show nau1 6=47 by decide+kernel] at h₅
 have hl:39≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl nk2E⟩
 · exact⟨by decide+kernel,Or.inl nk2I⟩
 · exact⟨by decide+kernel,Or.inl nk2M⟩
 · exact⟨by decide+kernel,Or.inl nk2Q⟩
 · exact⟨by decide+kernel,Or.inl nk2U⟩
 · exact⟨by decide+kernel,Or.inl nk2Y⟩
 · exact⟨by decide+kernel,Or.inl nk22⟩
 · exact⟨by decide+kernel,Or.inl nk26⟩
private theorem edge_u7{b:ℕ}(h₃:7≤3*b)(h₄:broad.limit 7<b)(h₅:b<nau1 7):EdgeGoal b 7:=by
 unfold EdgeGoal
 rw[show broad.limit 7=36 by decide+kernel] at h₄
 rw[show nau1 7=45 by decide+kernel] at h₅
 have hl:37≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl nk2y⟩
 · exact⟨by decide+kernel,Or.inl nk2B⟩
 · exact⟨by decide+kernel,Or.inl nk2F⟩
 · exact⟨by decide+kernel,Or.inl nk2J⟩
 · exact⟨by decide+kernel,Or.inl nk2N⟩
 · exact⟨by decide+kernel,Or.inl nk2R⟩
 · exact⟨by decide+kernel,Or.inl nk2V⟩
 · exact⟨by decide+kernel,Or.inl nk2Z⟩
private theorem edge_u8{b:ℕ}(h₃:8≤3*b)(h₄:broad.limit 8<b)(h₅:b<nau1 8):EdgeGoal b 8:=by
 unfold EdgeGoal
 rw[show broad.limit 8=33 by decide+kernel] at h₄
 rw[show nau1 8=42 by decide+kernel] at h₅
 have hl:34≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl nk2r⟩
 · exact⟨by decide+kernel,Or.inl nk2t⟩
 · exact⟨by decide+kernel,Or.inl nk2w⟩
 · exact⟨by decide+kernel,Or.inl nk2z⟩
 · exact⟨by decide+kernel,Or.inl nk2C⟩
 · exact⟨by decide+kernel,Or.inl nk2G⟩
 · exact⟨by decide+kernel,Or.inl nk2K⟩
 · exact⟨by decide+kernel,Or.inl nk2O⟩
private theorem edge_u9{b:ℕ}(h₃:9≤3*b)(h₄:broad.limit 9<b)(h₅:b<nau1 9):EdgeGoal b 9:=by
 unfold EdgeGoal
 rw[show broad.limit 9=30 by decide+kernel] at h₄
 rw[show nau1 9=40 by decide+kernel] at h₅
 have hl:31≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl nk2m⟩
 · exact⟨by decide+kernel,Or.inl nk2o⟩
 · exact⟨by decide+kernel,Or.inl nk2q⟩
 · exact⟨by decide+kernel,Or.inl nk2s⟩
 · exact⟨by decide+kernel,Or.inl nk2u⟩
 · exact⟨by decide+kernel,Or.inl nk2x⟩
 · exact⟨by decide+kernel,Or.inl nk2A⟩
 · exact⟨by decide+kernel,Or.inl nk2D⟩
 · exact⟨by decide+kernel,Or.inl nk2H⟩
private theorem nk3w{b:ℕ}(h₃:10≤3*b)(h₄:broad.limit 10<b)(h₅:b<nau1 10):EdgeGoal b 10:=by
 unfold EdgeGoal
 rw[show broad.limit 10=35 by decide+kernel] at h₄
 rw[show nau1 10=37 by decide+kernel] at h₅
 have hl:36≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl nk2v⟩
private theorem nk3x{b:ℕ}(h₃:11≤3*b)(h₄:broad.limit 11<b)(h₅:b<nau1 11):EdgeGoal b 11:=by
 unfold EdgeGoal
 rw[show broad.limit 11=31 by decide+kernel] at h₄
 rw[show nau1 11=34 by decide+kernel] at h₅
 have hl:32≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨naA4,PassedgeTry11.valid,fun h=>nc5I h,93400000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,nk2n⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨naA4,PassedgeTry11.valid,fun h=>nc5I h,93400000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,nk2p⟩)⟩
private theorem nk3y{b:ℕ}(h₃:12≤3*b)(h₄:broad.limit 12<b)(h₅:b<nau1 12):EdgeGoal b 12:=by
 unfold EdgeGoal
 rw[show broad.limit 12=26 by decide+kernel] at h₄
 rw[show nau1 12=29 by decide+kernel] at h₅
 have hl:27≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inr (Or.inr ⟨rfl,Or.inl rfl⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inr ⟨rfl,Or.inr rfl⟩)⟩
private theorem nk3z{b:ℕ}(h₃:13≤3*b)(h₄:broad.limit 13<b)(h₅:b<nau1 13):EdgeGoal b 13:=by
 unfold EdgeGoal
 rw[show broad.limit 13=0 by decide+kernel] at h₄
 rw[show nau1 13=24 by decide+kernel] at h₅
 have hl:5≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl nk3g⟩
 · exact⟨by decide+kernel,Or.inl nk3j⟩
 · exact⟨by decide+kernel,Or.inl nk3m⟩
 · exact⟨by decide+kernel,Or.inl nk3p⟩
 · exact⟨by decide+kernel,Or.inl nk3s⟩
 · exact⟨by decide+kernel,Or.inl nk10⟩
 · exact⟨by decide+kernel,Or.inl nk13⟩
 · exact⟨by decide+kernel,Or.inl nk15⟩
 · exact⟨by decide+kernel,Or.inl nk17⟩
 · exact⟨by decide+kernel,Or.inl nk19⟩
 · exact⟨by decide+kernel,Or.inl nk2b⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨nap3,PassedgeTry1212.valid,fun h=>na9x h,106200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,nk2d⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨nap3,PassedgeTry1212.valid,fun h=>na9x h,106200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,nk2f⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨nap3,PassedgeTry1212.valid,fun h=>na9x h,106200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,nk2g⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨nap3,PassedgeTry1212.valid,fun h=>na9x h,106200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,nk2h⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨nap3,PassedgeTry1212.valid,fun h=>na9x h,60000000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,nk2i⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨naz0,PassedgeTry21_13.valid,fun h=>nca1 h,154200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,nk2j⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨naz0,PassedgeTry21_13.valid,fun h=>nca1 h,154200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,nk2k⟩)⟩
 · exact⟨by decide+kernel,Or.inr (Or.inl ⟨naz0,PassedgeTry21_13.valid,fun h=>nca1 h,154200000000000000,by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel,nk2l⟩)⟩
private theorem nk3A{b:ℕ}(h₃:14≤3*b)(h₄:broad.limit 14<b)(h₅:b<nau1 14):EdgeGoal b 14:=by
 unfold EdgeGoal
 rw[show broad.limit 14=0 by decide+kernel] at h₄
 rw[show nau1 14=17 by decide+kernel] at h₅
 have hl:5≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl nk3h⟩
 · exact⟨by decide+kernel,Or.inl nk3k⟩
 · exact⟨by decide+kernel,Or.inl nk3n⟩
 · exact⟨by decide+kernel,Or.inl nk3q⟩
 · exact⟨by decide+kernel,Or.inl nk3t⟩
 · exact⟨by decide+kernel,Or.inl nk11⟩
 · exact⟨by decide+kernel,Or.inl nk14⟩
 · exact⟨by decide+kernel,Or.inl nk16⟩
 · exact⟨by decide+kernel,Or.inl nk18⟩
 · exact⟨by decide+kernel,Or.inl nk2a⟩
 · exact⟨by decide+kernel,Or.inl nk2c⟩
 · exact⟨by decide+kernel,Or.inl nk2e⟩
private theorem nk3B{b:ℕ}(h₃:15≤3*b)(h₄:broad.limit 15<b)(h₅:b<nau1 15):EdgeGoal b 15:=by
 unfold EdgeGoal
 rw[show broad.limit 15=0 by decide+kernel] at h₄
 rw[show nau1 15=11 by decide+kernel] at h₅
 have hl:5≤b:=by omega
 interval_cases b
 · exact⟨by decide+kernel,Or.inl nk3i⟩
 · exact⟨by decide+kernel,Or.inl nk3l⟩
 · exact⟨by decide+kernel,Or.inl nk3o⟩
 · exact⟨by decide+kernel,Or.inl nk3r⟩
 · exact⟨by decide+kernel,Or.inl nk3u⟩
 · exact⟨by decide+kernel,Or.inl nk12⟩
theorem edge_options{b u:ℕ}(h:Edge b u):
  Below b u (251+b) (109+u) (primary.price u) ∧
  (GridCertificate 131994 b u (primary.price u) ∨
   (∃(W:Trial)(_:W.Checked)(_:∀{e v},possible W e v→ graphI e v (W.price v) true)(n:ℕ),
    W.r≤b∧W.t≤u∧Ahead b u (primary.price u) W.z ∧
    n+251+W.price (109-u)<target∧GridCertificate 131994 b u n) ∨
   Swell.edgeCore b u):=by
 obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=h
 interval_cases u
 · exact edge_u3 h₃ h₄ h₅
 · exact edge_u4 h₃ h₄ h₅
 · exact edge_u5 h₃ h₄ h₅
 · exact edge_u6 h₃ h₄ h₅
 · exact edge_u7 h₃ h₄ h₅
 · exact edge_u8 h₃ h₄ h₅
 · exact edge_u9 h₃ h₄ h₅
 · exact nk3w h₃ h₄ h₅
 · exact nk3x h₃ h₄ h₅
 · exact nk3y h₃ h₄ h₅
 · exact nk3z h₃ h₄ h₅
 · exact nk3A h₃ h₄ h₅
 · exact nk3B h₃ h₄ h₅
end Aster71.Contact
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
variable{p q:ℕ}
variable{D:Polynomial k}{S:Banner.Axis k}
theorem entryGuard:limits broad (fun b u=>
  decide (Below b u (251+b) (109+u) (primary.price u)))=true:=by decide+kernel
def lightBand:Trial:=⟨0,0,0,0,[8,11,13,16,19,22,24,27,30,28,23,16,10]⟩
theorem lightGuard:limits lightBand (fun b u=>
  decide (Below b u (251+b) (109+u) (nab5 b u)))=true:=by decide+kernel
private theorem lightPossible{b u:ℕ}(h:3≤u)(hd:u≤3*b)
  (hc:(u≤12∧b≤broad.limit u)∨Edge b u)
  (hn:nab5 b u<primary.price u):possible lightBand b u:=by
 have hi:u≤15:=hc.elim (fun a=>a.1.trans (by decide)) (fun a=>a.2.1)
 have hl:137*b<380*u:=by
  change (1980*max u (3*b-644)+137*b)*1000000000000<2360*u*1000000000000 at hn
  omega
 refine⟨h,by omega,hd,?_⟩
 have aux:check (fun i=>
   let v:=i+3
   decide (min (max (broad.limit v) (nau1 v-1)) ((380*v-1)/137)≤lightBand.limit v))
   13=true:=by decide+kernel
 obtain⟨i,rfl⟩:∃i,u=i+3:=⟨u-3,by omega⟩
 have bound:=of_decide_eq_true (checked aux (show i<13 by omega))
 refine le_trans ?_ bound
 apply le_min
 · rcases hc with he|he
   · exact he.2.trans (le_max_left ..)
   · exact(Nat.le_sub_one_of_lt he.2.2.2.2).trans (le_max_right ..)
 · omega
def PrimaryHit(ρ:K →+* k)(f:Family)(R:Form k)(E:Type)[Field E]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]:Prop:=
 ∃H,Excess f (fieldJet E ρ f) R 1 H primary ∧
  (Raw.index H≤12∧H.totalDegree≤broad.limit (Raw.index H))
def LightTransfer(ρ:K →+* k)(E:Type)[Field E][Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E]:Prop:=
 ∀{f:Family} {R H:Form k} {D:Polynomial k} {S:Banner.Axis k},
  Swell.Trace ρ f D S→ Source ρ f R E→Fits f 131994 →
  Rich f (fieldJet E ρ f) R H (nab5 H.totalDegree (Raw.index H)) →
  possible lightBand H.totalDegree (Raw.index H) →
  (hits f (fieldJet E ρ f) H).card≤primary.price (Raw.index H)→ PrimaryHit ρ f R E
theorem entryPoint(ρ:K →+* k)(fam:Family)(fit:Fits fam 131994)
  (hc:fam.labels.card=264940000000000000)(τ:Swell.Trace ρ fam D S)
  (move:LightTransfer ρ E):
  ∃R:Form k,Source ρ fam R E∧PrimaryHit ρ fam R E:=by
 obtain⟨q⟩:=realized (E:=E) Biv.sources ρ fam (fun {_} hz=>fit _ hz)
 obtain⟨F,h,mode⟩:=nl2K ρ fam fit q
 obtain⟨H,hH,cap,large⟩:=h.fast_first hc fit q mode
 have hf:Seed fam (fieldJet E ρ fam) F:=⟨h.ne,h.low,h.thin,h.higher,h.vanishes,hc.symm⟩
 have hx:Excess fam (fieldJet E ρ fam) F 1 H focusOnly:=by
  refine⟨hH,by simpa using hH.divides,?_⟩
  rw[sites_one]
  refine lt_of_le_of_lt ?_ large
  have hd:=index_le_degree H
  change 2000*Raw.index H*1000000000000 ≤
   (1980*max (Raw.index H) (3*H.totalDegree-644)+137*H.totalDegree)*1000000000000
  omega
 obtain⟨active,_⟩:=hx.focus q hf PassfocusOnly.valid (Reserve.one _ _ _ rfl rfl)
 obtain⟨R,hR,ha⟩:=new_seed (E:=E) ρ fam (fun {_} hz=>fit _ hz) hc.symm
 have src:Source ρ fam R E:=⟨hR,ha,⟨q⟩⟩
 refine⟨R,src,?_⟩
 by_cases high:primary.price (Raw.index H)<(hits fam (fieldJet E ρ fam) H).card
 case neg=>
  have bound:=le_of_not_gt high
  have band:=lightPossible active.full.low (index_le_degree H) cap (large.trans_le bound)
  have safe:=of_decide_eq_true (limits_sound lightGuard band)
  have light:Rich fam (fieldJet E ρ fam) F H (nab5 H.totalDegree (Raw.index H)):=
   ⟨hH,active.full,large⟩
  have div:=return_factor hR q.toSetup light safe
  exact move τ src fit ⟨⟨hH.prime,div,hH.positive⟩,active.full,large⟩ band bound
 have rich:Rich fam (fieldJet E ρ fam) F H (primary.price (Raw.index H)):=⟨hH,active.full,high⟩
 have first:Excess fam (fieldJet E ρ fam) F 1 H primary:=
  ⟨hH,hx.joint,by rw[sites_one];exact high⟩
 rcases cap with cap | cap
 · have safe:=of_decide_eq_true (limits_sound entryGuard (rich.possible (W:=broad) hf cap.2))
   exact⟨H,first.return_to hR (one_dvd _) q.toSetup rich safe,cap⟩
 obtain⟨safe,plan⟩:=edge_options cap
 have hr:Rich fam (fieldJet E ρ fam) R H (primary.price (Raw.index H)):=
  ⟨(first.return_to hR (one_dvd _) q.toSetup rich safe).toAtom,rich.full,rich.large⟩
 exfalso
 rcases plan with hc | ⟨W,hW,hsmall,n,he,hj,ho,hb,hc⟩ | hecore
 · exact grid_reject src hr hc le_rfl fit
 · apply grid_reject src _ hc le_rfl fit
   refine⟨hr.toAtom,hr.full,lt_of_not_ge fun hn₀=> ?_⟩
   have hd:=hr.reserve q.toSetup he hj ho.sound
   obtain⟨G,hG⟩:=hR.retry (W:=W) q.toSetup hr.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hb)
   obtain⟨hg,hk⟩:=hG.focus q hR hW hd
   exact hg.reject q hR (graph_sound (hsmall (hg.possible hR hk)))
 · exact Swell.not1 τ src fit hr hecore
end Aster71.Contact
end
end
end
