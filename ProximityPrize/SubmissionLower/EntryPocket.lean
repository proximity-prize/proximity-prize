import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.JointTable
import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.Arc005
import ProximityPrize.SubmissionLower.Arc014
import ProximityPrize.SubmissionLower.PlaneCurve
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
section
-- BriefSum
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.BriefTrim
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
theorem reserve_sum(hy:y≤1138)(hj:j<y):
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
theorem row_lower(hy:y≤1138)(hr:1349≤r)(hr':r≤1996)(hj:j<y):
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
def notch(i:ℕ):=if i<185 then 1138 else if i<395 then 932 else 684
theorem notch_hi(i:ℕ):notch i≤1138:=by
 unfold notch
 split_ifs<;>decide
theorem notch_mono:Antitone notch:=by
 intro i j hij
 unfold notch
 split_ifs<;>omega
def gainRow(i:ℕ):= ∑j∈range (notch i),income (notch i) ((1349+i:ℕ):ℤ) j
theorem credit:16*8812806547418≤ ∑i∈range 647,gainRow i:=by
 rw[show 647=185+(210+252) by decide,sum_range_add,sum_range_add]
 have h₀:=total_sum 1349 1138 185
 have h₁:=total_sum 1534 932 210
 have h₂:=total_sum 1744 684 252
 have g₀: ∑i∈range 185,gainRow i =
   ∑i∈range 185, ∑j∈range 1138,income 1138 ((1349+i:ℕ):ℤ) j:=by
  refine sum_congr rfl fun i hi=> ?_
  have hh:notch i=1138:=ite_eq_left (mem_range.mp hi)
  rw[gainRow,hh]
  rfl
 have g₁: ∑i∈range 210,gainRow (185+i) =
   ∑i∈range 210, ∑j∈range 932,income 932 ((1534+i:ℕ):ℤ) j:=by
  refine sum_congr rfl fun i hi=> ?_
  have hh:notch (185+i)=932:=by
   rw[mem_range] at hi
   unfold notch
   split_ifs<;>omega
  rw[gainRow,hh,show 1349+(185+i)=1534+i by omega]
  rfl
 have g₂: ∑i∈range 252,gainRow (185+(210+i)) =
   ∑i∈range 252, ∑j∈range 684,income 684 ((1744+i:ℕ):ℤ) j:=by
  refine sum_congr rfl fun i hi=> ?_
  have hh:notch (185+(210+i))=684:=by unfold notch;split_ifs<;>omega
  rw[gainRow,hh,show 1349+(185+(210+i))=1744+i by omega]
  rfl
 rw[g₀,g₁,g₂]
 have ht:72*(16*8812806547418:ℤ) ≤
   allIncome 1138 1349 185+allIncome 932 1534 210+allIncome 684 1744 252:=by
  decide+kernel
 refine le_of_mul_le_mul_left ?_ (by decide:(0:ℤ)<72)
 norm_num only[Nat.cast_ofNat] at h₀ h₁ h₂
 rw[mul_add,mul_add,h₀,h₁,h₂,←add_assoc]
 exact ht
theorem total_bound:
  (8812806547418:ℤ) ≤
   ∑i∈range 647, ∑j∈range (notch i), ∑_d∈range (j/2+1), ∑s∈range (1642-j),
    ((release (1349+i) j s:ℤ)-(reserve (notch i) (1349+i) j s:ℤ)):=by
 have hh:=credit
 unfold gainRow at hh
 have h:=sum_le_sum (s:=range 647) (fun i hi=>
  sum_le_sum (s:=range (notch i)) (fun j hj=>row_lower (r:=1349+i) (notch_hi i)
   (by omega) (by rw[mem_range] at hi;omega) (mem_range.mp hj)))
 simp only[←Finset.mul_sum] at h
 exact le_of_mul_le_mul_left (hh.trans h) (by decide:(0:ℤ)<16)
end Aster71.Contact.BriefTrim
end
end
section
-- BriefCost
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section BriefCost
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.BriefTrim
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
@[irreducible] def allBox:=entries 7619 3284 3284
def headroom(n g:ℕ):=n≤6972∨g≤3284-notch (7619-n)
@[irreducible] def kept:=allBox.filter fun x=>headroom x.degree (x 1+x 2+x 3)
def old(x:Shape):=loss 3284 3284 5684 x
def newFee(x:Shape):=
 if x.degree≤6972 then old x else
 max (old x) (5684-(x 0+3*(3284-notch (7619-x.degree)-(x 1+x 2+x 3))))
def paid(x:Shape):=if x∈kept then newFee x else 0
def diff(x:Shape):ℤ:=(old x:ℤ)-(paid x:ℤ)
theorem full_cost(x:Shape):5684-(x 0+3*(3284-ord x))≤old x:=by
 rw[ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
 exact Nat.sub_le_sub_left (Nat.add_le_add_left
  (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _
abbrev Tag:=Σ _i:ℕ,Σ _j:ℕ,ℕ×ℕ
@[irreducible] def gridSet:Finset Tag:=
 (range 647).sigma fun i=>(range (notch i)).sigma fun j=>
  range (j/2+1) ×ˢ range (1642-j)
def point(i j d s:ℕ):Shape:=
 vec (4335-i+s+j) (3284-s-2*j+d) (j-2*d) d
def toPoint(z:Tag):=point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint(x:Shape):Tag:=
 ⟨7619-x.degree,x 2+2*x 3,x 3,3284-ord x⟩
theorem box_iff:⟨i,j,d,s⟩∈gridSet↔
  i<647∧j<(notch i)∧d<j/2+1∧s<(1642-j):=by
 unfold gridSet
 simp only[mem_sigma,mem_product,mem_range]
theorem point_props(hi:i<647)(hj:j<(notch i))(hd:d<j/2+1)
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
theorem covered(hx:x∈allBox)(ht:6972<x.degree)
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
theorem on_grid(hi:i<647)(hj:j<(notch i))(hd:d<j/2+1)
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
 rw[diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega:¬7619-i≤6972)]
 by_cases h:(notch i)≤ s+j
 · rw[ite_eq_left h,ite_eq_left (hk.mpr h)]
   omega
 rw[ite_eq_right h,ite_eq_right (mt hk.mp h)]
 omega
theorem cost_drop:
  (8812806547418:ℤ)≤ ∑x∈allBox,diff x:=by
 have hh:Set.InjOn toPoint ↑gridSet:=fun x hx y hy h=>
  (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
  mapped (fun _ hx hn=>off_grid hx hn))
 rw[sum_image hh]
 refine le_trans ?_ (show(∑i∈range 647, ∑j∈range (notch i), ∑d∈range (j/2+1), ∑s∈range (1642-j),diff (point i j d s))≤ ∑z∈gridSet,diff (toPoint z) from ?_)
 swap
 · unfold gridSet
   simp only[Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
 refine total_bound.trans (sum_le_sum fun i hi=>sum_le_sum fun j hj=>
  sum_le_sum fun d hd=>sum_le_sum fun s hs=> ?_)
 exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)
theorem charge_drop:
  8812806547418 + ∑x∈kept,newFee x≤cost 7619 3284 3284 5684:=by
 have h:=cost_drop
 have hp: ∑x∈allBox,paid x= ∑x∈kept,newFee x:=by
  have hk:kept⊆allBox:=by rw[kept];exact filter_subset _ _
  rw[←sum_subset hk (f:=paid) (fun x _ hx=>by rw[paid,ite_eq_right hx])]
  exact sum_congr rfl fun x hx=>by rw[paid,ite_eq_left hx]
 rw[show cost 7619 3284 3284 5684= ∑x∈allBox,old x from by rw[allBox];rfl,←hp]
 unfold diff at h
 rw[sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
 omega
end Aster71.Contact.BriefTrim
end
end BriefCost
section BriefBridge
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.BriefTrim
open Aster71.Contact.UpperCut (lost_bound skipped skipped_iff)
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def offset (n : ℕ) := if n ≤ 6972 then 0 else n-(3284-notch (7619-n))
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
       have:q≤6972∨i=q-(3284-notch (7619-q)):=by unfold i offset;split<;>omega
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
theorem saving:bill 5684+8812806547418≤cost 7619 3284 3284 5684:=by
 rw[add_comm]
 refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx=>fee_lift hx)) _) ?_
 exact charge_drop
theorem corner_bound[Fintype ι](pin msg:ι→k)(d n:ℕ):
  columns 7619 3284 3284 d n+3*columns 7434 1137 1137 d n +
   3*columns 7224 931 931 d n +
   3*columns 6972 683 683 d n +
   Fintype.card ι*8812806547418 ≤
  3*columns 7619 1137 1137 d n +
   3*columns 7434 931 931 d n +
   3*columns 7224 683 683 d n +
   Fintype.card ι*cost 7619 3284 3284 5684 +
   finrank k (vault pin msg 5684 7619 3284 3284 d n):=by
 have he:=estimate pin msg 5684 d n
 have hs:=Nat.mul_le_mul_left (Fintype.card ι) saving
 rw[Nat.mul_add] at hs
 have hl0:=lost_bound (by decide:3284≤7434) (by decide:7434≤7619)
  (by decide:2146+1137+1=3284) d n
 have hl1:=lost_bound (by decide:3284≤7224) (by decide:7224≤7434)
  (by decide:2352+931+1=3284) d n
 have hl2:=lost_bound (by decide:3284≤6972) (by decide:6972≤7224)
  (by decide:2600+683+1=3284) d n
 have hx:(∑x∈allBox \ kept,(n-d*x.degree)) +
   heightSum d n=columns 7619 3284 3284 d n:=by
  have hk:kept⊆allBox:=by rw[kept];exact filter_subset ..
  rw[heightSum,tiles,sum_sdiff hk,columns,allBox]
 have hu:allBox \ kept⊆skipped 7619 3284 7434 2146 ∪
   skipped 7434 3284 7224 2352 ∪ skipped 7224 3284 6972 2600:=by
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
 have hm:=sum_union_le (skipped 7619 3284 7434 2146 ∪ skipped 7434 3284 7224 2352)
  (skipped 7224 3284 6972 2600) (fun x=>n-d*x.degree)
 have hm':=sum_union_le (skipped 7619 3284 7434 2146)
  (skipped 7434 3284 7224 2352) (fun x=>n-d*x.degree)
 omega
end Aster71.Contact.BriefTrim
end
end BriefBridge
section BriefTable
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 30000
namespace Aster71.Contact.BriefTrim
open Aster71.Biv
theorem nEG5:
  3*columns 7619 1137 1137 131994 (5684*178286) +
   3*columns 7434 931 931 131994 (5684*178286) +
   3*columns 7224 683 683 131994 (5684*178286) +
    262144*cost 7619 3284 3284 5684+15702509799831890348 ≤
  columns 7619 3284 3284 131994 (5684*178286) +
    3*columns 7434 1137 1137 131994 (5684*178286) +
   3*columns 7224 931 931 131994 (5684*178286) +
   3*columns 6972 683 683 131994 (5684*178286) +
    262144*8812806547418:=by
 rewrite [primary_cost,linear_fast Dp Dp,
  linear_fast Dp Dp,
  linear_fast Dp Dp,
  linear_fast Dp Dp,
  linear_fast Dp Dp,
  linear_fast Dp Dp,linear_fast Dp Dp]
 decide+kernel
theorem nEG4:
  3*columns 7619 1137 1137 131994 (5684*178286) +
   3*columns 7434 931 931 131994 (5684*178286) +
   3*columns 7224 683 683 131994 (5684*178286) +
    262144*cost 7619 3284 3284 5684+15702509799831890348 ≤
  columns 7619 3284 3284 131994 (5684*178286) +
    3*columns 7434 1137 1137 131994 (5684*178286) +
   3*columns 7224 931 931 131994 (5684*178286) +
   3*columns 6972 683 683 131994 (5684*178286) +
    262144*8812806547418:=by
 rewrite [primary_cost,linear_fast Dp Dp,
  linear_fast Dp Dp,
  linear_fast Dp Dp,
  linear_fast Dp Dp,
  linear_fast Dp Dp,
  linear_fast Dp Dp,linear_fast Dp Dp]
 decide+kernel
end Aster71.Contact.BriefTrim
end BriefTable
section BriefVault
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Contact.BriefTrim
open Module
private theorem subtract_common{x y u v p q:ℕ}
  (ha:u+v+p≤x+y)(hb:x+y≤u+v+q):p≤q:=
 Nat.le_of_add_le_add_left (ha.trans hb)
theorem nEH9{k ι:Type} [Field k][Fintype ι]
  (pin msg:ι→k)(hc:Fintype.card ι=262144):
  15702509799831890348≤finrank k (vault pin msg 5684 7619 3284 3284 131994 (5684*178286)):=by
 have h:=corner_bound pin msg 131994 (5684*178286)
 rw[hc] at h
 exact subtract_common nEG5 h
theorem nEH8{k ι:Type} [Field k][Fintype ι]
  (pin msg:ι→k)(hc:Fintype.card ι=262144):
  15702509799831890348≤finrank k (vault pin msg 5684 7619 3284 3284 131994 (5684*178286)):=by
 have h:=corner_bound pin msg 131994 (5684*178286)
 rw[hc] at h
 exact subtract_common nEG4 h
end Aster71.Contact.BriefTrim
end
end BriefVault
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.UpperCut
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
theorem reserve_sum(hy:y≤23000)(hj:j<y):
  (∑s∈range (30000-j),(reserve y r j s:ℤ)) =
   ∑s∈range ((30000-j)-(y-j)),((r-y-4*s:ℕ):ℤ):=by
 conv_lhs=>rw[show(30000-j)=y-j+((30000-j)-(y-j)) by omega,sum_range_add]
 rw[sum_eq_zero (f:=fun s=>(reserve y r j s:ℤ)) (s:=range (y-j)) ?_,zero_add]
 · refine sum_congr rfl fun s hs=> ?_
   rw[reserve,ite_eq_left (by omega),show y-j+s+j-y=s by omega]
 intro s hs
 rw[mem_range] at hs
 rw[reserve,ite_eq_right (by omega),Nat.cast_zero]
/-- A lower bound for one row, with parity rounded in opposite directions. -/
def income(y r j:ℤ):=j*(r-j)^2-(j+2)*((r-y)^2+8*(r-y))
theorem row_lower(hy:y≤23000)(hr:26030≤r)(hr':r≤41000)(hj:j<y):
  income y r j≤16 * ∑_d∈range (j/2+1), ∑s∈range (30000-j),
   ((release r j s:ℤ)-(reserve y r j s:ℤ)):=by
 rw[sum_const,card_range,nsmul_eq_mul,sum_sub_distrib,reserve_sum hy hj]
 obtain⟨h₁,_⟩:=wedge_sum (r:=r-j) (n:=(30000-j)) (by omega)
 obtain⟨_,h₂⟩:=wedge_sum (r:=r-y) (n:=(30000-j)-(y-j)) (by omega)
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
def notch(i:ℕ):=if i<4085 then 22368 else if i<8823 then 17886 else 12415
theorem notch_hi(i:ℕ):notch i≤23000:=by
 unfold notch
 split_ifs<;>decide
theorem notch_mono:Antitone notch:=by
 intro i j hij
 unfold notch
 split_ifs<;>omega
def gainRow(i:ℕ):= ∑j∈range (notch i),income (notch i) ((26030+i:ℕ):ℤ) j
theorem credit:16*28345171074405416078≤ ∑i∈range 14833,gainRow i:=by
 rw[show 14833=4085+(4738+6010) by decide,sum_range_add,sum_range_add]
 have h₀:=total_sum 26030 22368 4085
 have h₁:=total_sum 30115 17886 4738
 have h₂:=total_sum 34853 12415 6010
 have g₀: ∑i∈range 4085,gainRow i =
   ∑i∈range 4085, ∑j∈range 22368,income 22368 ((26030+i:ℕ):ℤ) j:=by
  refine sum_congr rfl fun i hi=> ?_
  have hh:notch i=22368:=ite_eq_left (mem_range.mp hi)
  rw[gainRow,hh]
  rfl
 have g₁: ∑i∈range 4738,gainRow (4085+i) =
   ∑i∈range 4738, ∑j∈range 17886,income 17886 ((30115+i:ℕ):ℤ) j:=by
  refine sum_congr rfl fun i hi=> ?_
  have hh:notch (4085+i)=17886:=by
   rw[mem_range] at hi
   unfold notch
   split_ifs<;>omega
  rw[gainRow,hh,show 26030+(4085+i)=30115+i by omega]
  rfl
 have g₂: ∑i∈range 6010,gainRow (4085+(4738+i)) =
   ∑i∈range 6010, ∑j∈range 12415,income 12415 ((34853+i:ℕ):ℤ) j:=by
  refine sum_congr rfl fun i hi=> ?_
  have hh:notch (4085+(4738+i))=12415:=by unfold notch;split_ifs<;>omega
  rw[gainRow,hh,show 26030+(4085+(4738+i))=34853+i by omega]
  rfl
 rw[g₀,g₁,g₂]
 have ht:72*(16*28345171074405416078:ℤ) ≤
   allIncome 22368 26030 4085+allIncome 17886 30115 4738+allIncome 12415 34853 6010:=by
  decide+kernel
 refine le_of_mul_le_mul_left ?_ (by decide:(0:ℤ)<72)
 norm_num only[Nat.cast_ofNat] at h₀ h₁ h₂
 rw[mul_add,mul_add,h₀,h₁,h₂,←add_assoc]
 exact ht
theorem total_bound:
  (28345171074405416078:ℤ) ≤
   ∑i∈range 14833, ∑j∈range (notch i), ∑_d∈range (j/2+1), ∑s∈range (30000-j),
    ((release (26030+i) j s:ℤ)-(reserve (notch i) (26030+i) j s:ℤ)):=by
 have hh:=credit
 unfold gainRow at hh
 have h:=sum_le_sum (s:=range 14833) (fun i hi=>
  sum_le_sum (s:=range (notch i)) (fun j hj=>row_lower (r:=26030+i) (notch_hi i)
   (by omega) (by rw[mem_range] at hi;omega) (mem_range.mp hj)))
 simp only[←Finset.mul_sum] at h
 exact le_of_mul_le_mul_left (hh.trans h) (by decide:(0:ℤ)<16)
end Aster71.Contact.UpperCut
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.UpperCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
@[irreducible] def allBox:=entries 144500 63000 63000
def headroom(n g:ℕ):=n≤129667∨g≤63000-notch (144500-n)
@[irreducible] def kept:=allBox.filter fun x=>headroom x.degree (x 1+x 2+x 3)
def old(x:Shape):=loss 63000 63000 107530 x
def newFee(x:Shape):=
 if x.degree≤129667 then old x else
 max (old x) (107530-(x 0+3*(63000-notch (144500-x.degree)-(x 1+x 2+x 3))))
def paid(x:Shape):=if x∈kept then newFee x else 0
def diff(x:Shape):ℤ:=(old x:ℤ)-(paid x:ℤ)
theorem full_cost(x:Shape):107530-(x 0+3*(63000-ord x))≤old x:=by
 rw[ord_eq,old,loss,Tickets.fee,Tickets.saved,Tickets.gain,Tickets.limit]
 exact Nat.sub_le_sub_left (Nat.add_le_add_left
  (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))) _) _
abbrev Tag:=Σ _i:ℕ,Σ _j:ℕ,ℕ×ℕ
@[irreducible] def gridSet:Finset Tag:=
 (range 14833).sigma fun i=>(range (notch i)).sigma fun j=>
  range (j/2+1) ×ˢ range (30000-j)
def point(i j d s:ℕ):Shape:=
 vec (81500-i+s+j) (63000-s-2*j+d) (j-2*d) d
def toPoint(z:Tag):=point z.1 z.2.1 z.2.2.1 z.2.2.2
def fromPoint(x:Shape):Tag:=
 ⟨144500-x.degree,x 2+2*x 3,x 3,63000-ord x⟩
theorem box_iff:⟨i,j,d,s⟩∈gridSet↔
  i<14833∧j<(notch i)∧d<j/2+1∧s<(30000-j):=by
 unfold gridSet
 simp only[mem_sigma,mem_product,mem_range]
theorem point_props(hi:i<14833)(hj:j<(notch i))(hd:d<j/2+1)
  (hs:s<(30000-j)):
  (point i j d s).degree=144500-i∧ord (point i j d s)=63000-s ∧
  point i j d s 1+point i j d s 2+point i j d s 3=63000-s-j:=by
 have hn:=notch_hi i
 rw[deg_eq,ord_eq]
 change 81500-i+s+j+(63000-s-2*j+d)+(j-2*d)+d=144500-i ∧
  63000-s-2*j+d+2*(j-2*d)+3*d=63000-s ∧
  63000-s-2*j+d+(j-2*d)+d=63000-s-j
 omega
theorem grid_inverse{z:Tag}(hz:z∈gridSet):fromPoint (toPoint z)=z:=by
 rcases z with ⟨i,j,d,s⟩
 obtain⟨hi,hj,hd,hs⟩:=box_iff.mp hz
 obtain⟨ha,hw,_⟩:=point_props hi hj hd hs
 change fromPoint (point i j d s)=_
 have hn:=notch_hi i
 rw[fromPoint,ha,hw]
 change (⟨144500-(144500-i),j-2*d+2*d,d,63000-(63000-s)⟩:Tag)=_
 rw[show 144500-(144500-i)=i by omega,show j-2*d+2*d=j by omega,
  show 63000-(63000-s)=s by omega]
theorem mapped:gridSet.image toPoint⊆allBox:=by
 intro x hx
 obtain⟨⟨i,j,d,s⟩,hz,rfl⟩:=mem_image.mp hx
 obtain⟨hi,hj,hd,hs⟩:=box_iff.mp hz
 obtain⟨ha,hw,_⟩:=point_props hi hj hd hs
 rw[allBox]
 refine entry.mpr ⟨ha.trans_le (Nat.sub_le ..),hw.trans_le (Nat.sub_le ..),?_⟩
 have hn:=notch_hi i
 change d≤63000
 omega
theorem covered(hx:x∈allBox)(ht:129667<x.degree)
  (hj:x 2+2*x 3<notch (144500-x.degree))(hs:63000-ord x<30000-(x 2+2*x 3)):
  x∈gridSet.image toPoint:=by
 have hn:=notch_hi (144500-x.degree)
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
 have hw:=(entry.mp (show x∈entries 144500 63000 63000 by rwa[allBox] at hx)).2.1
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
   have hn:=notch_hi (144500-x.degree)
   unfold headroom at hg
   have he:=deg_eq x
   simp only[ord_eq] at h ho hw
   by_cases hj:x 2+2*x 3<notch (144500-x.degree)
   · have hs:30000-(x 2+2*x 3)≤63000-(x 1+2*x 2+3*x 3):=le_of_not_gt (h hj)
     omega
   omega
 omega
theorem on_grid(hi:i<14833)(hj:j<(notch i))(hd:d<j/2+1)
  (hs:s<(30000-j)):
  (release (26030+i) j s:ℤ)-(reserve (notch i) (26030+i) j s:ℤ)≤diff (point i j d s):=by
 obtain⟨ha,hw,hg⟩:=point_props hi hj hd hs
 have ho:=full_cost (point i j d s)
 rw[hw] at ho
 have hj₀:point i j d s 0=81500-i+s+j:=rfl
 rw[hj₀] at ho
 have h₀:point i j d s∈allBox:=mapped
  (mem_image.mpr ⟨⟨i,j,d,s⟩,box_iff.mpr ⟨hi,hj,hd,hs⟩,rfl⟩)
 have hn:=notch_hi i
 have hi₀:144500-(144500-i)=i:=by omega
 have hk:point i j d s∈kept↔(notch i)≤ s+j:=by
  rw[kept,mem_filter,headroom,ha,hg,hi₀]
  exact⟨fun h=>by omega,fun h=>⟨h₀,by omega⟩⟩
 rw[diff,paid,release,reserve,newFee,hj₀,hg,ha,hi₀,ite_eq_right (by omega:¬144500-i≤129667)]
 by_cases h:(notch i)≤ s+j
 · rw[ite_eq_left h,ite_eq_left (hk.mpr h)]
   omega
 rw[ite_eq_right h,ite_eq_right (mt hk.mp h)]
 omega
theorem cost_drop:
  (28345171074405416078:ℤ)≤ ∑x∈allBox,diff x:=by
 have hh:Set.InjOn toPoint ↑gridSet:=fun x hx y hy h=>
  (grid_inverse hx).symm.trans ((congrArg fromPoint h).trans (grid_inverse hy))
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=diff)
  mapped (fun _ hx hn=>off_grid hx hn))
 rw[sum_image hh]
 refine le_trans ?_ (show(∑i∈range 14833, ∑j∈range (notch i), ∑d∈range (j/2+1), ∑s∈range (30000-j),diff (point i j d s))≤ ∑z∈gridSet,diff (toPoint z) from ?_)
 swap
 · unfold gridSet
   simp only[Finset.sum_sigma,Finset.sum_product,toPoint,le_refl]
 refine total_bound.trans (sum_le_sum fun i hi=>sum_le_sum fun j hj=>
  sum_le_sum fun d hd=>sum_le_sum fun s hs=> ?_)
 exact on_grid (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd) (mem_range.mp hs)
theorem charge_drop:
  28345171074405416078 + ∑x∈kept,newFee x≤cost 144500 63000 63000 107530:=by
 have h:=cost_drop
 have hp: ∑x∈allBox,paid x= ∑x∈kept,newFee x:=by
  have hk:kept⊆allBox:=by rw[kept];exact filter_subset _ _
  rw[←sum_subset hk (f:=paid) (fun x _ hx=>by rw[paid,ite_eq_right hx])]
  exact sum_congr rfl fun x hx=>by rw[paid,ite_eq_left hx]
 rw[show cost 144500 63000 63000 107530= ∑x∈allBox,old x from by rw[allBox];rfl,←hp]
 unfold diff at h
 rw[sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at h
 omega
end Aster71.Contact.UpperCut
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.UpperCut
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Koala73.Geometry.Halyard71
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d h i j l m n p q r t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def offset (n : ℕ) := if n ≤ 129667 then 0 else n-(63000-notch (144500-n))
def tiles:=kept
theorem tile:x∈tiles↔x.degree≤144500∧ord x≤63000 ∧
  x 3≤63000∧headroom x.degree (x 1+x 2+x 3):=by
 rw[tiles,kept,allBox,mem_filter,entry,headroom]
 tauto
def charge(m:ℕ)(x:Shape):=
 let i:=offset x.degree
 Tickets.fee 63000 63000 (m-i) (x 0-i) (x 1) (x 2) (x 3)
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
theorem raw_tile(α:k)(h m:ℕ)(ha:a+b+c+d≤144500)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:headroom (a+b+c+d) (b+c+d)):project α m ((unitJet α).raw h a b c d)∈targets α m:=by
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
 have hs:∀h a b c d,b+2*c+3*d≤63000→d≤63000 →
   h<Tickets.fee 63000 63000 (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hd hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α m
  rw[raw,homogeneousComponent_of_mem (raw_hom ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
    · have he':headroom (i+a+b+c+d) (b+c+d):=by
       have:q≤129667∨i=q-(63000-notch (144500-q)):=by unfold i offset;split<;>omega
       unfold headroom
       rw[heq]
       omega
      have hq:q≤144500:=ha
      rw[deg_eq,ord_eq]
      exact⟨show i+a+b+c+d≤144500 by omega,hw,hd,he'⟩
    rw[charge,deg_eq]
    change h<Tickets.fee 63000 63000 (m-offset (i+a+b+c+d)) (i+a-offset (i+a+b+c+d)) b c d
    rw[heq,show offset q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=Tickets.reduce (h:=h) (a:=a-i) (contact α) hz hs hw hd
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (raw_hom ..)] at hh
theorem raw_times(α:k)(h m:ℕ)(ha:a+b+c+d≤144500)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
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
theorem shifted_times(α β:k)(m:ℕ)(ha:a+b+c+d≤144500)(hw:b+2*c+3*d≤63000)
  (hd:d≤63000)(htop:headroom (a+b+c+d) (b+c+d))(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α m:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=raw_times α 0 m (a:=i) (by omega:i+b+c+d≤144500) hw hd
  (by
   rcases htop with hl|hg
   · exact Or.inl (by omega)
   exact Or.inr (hg.trans (Nat.sub_le_sub_left (notch_mono
    (show 144500-(a+b+c+d)≤144500-(i+b+c+d) by omega)) 63000)))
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
theorem collect_physical:collect k d n≤physical k 144500 63000 63000 d n:=by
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
  heightSum d n≤Fintype.card ι*bill m+finrank k (vault pin msg m 144500 63000 63000 d n):=by
 rw[show heightSum d n=finrank k (collect k d n) from (series_dim ..).symm]
 refine(simultaneous (P:=fun i=>Image (pin i) m) (V:=collect k d n)
  (W:=vault pin msg m 144500 63000 63000 d n) (fun i=>channel (pin i) (msg i) m)
  (fun G hG he=>mem_vault.mpr
   ⟨collect_physical hG,fun i=>channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (collected ..)).trans (targets_bound ..)
/-- After factoring out the shared first power, only the bound on single
slots can increase the local charge. -/
theorem fee_lift(hx:x∈tiles):charge 107530 x≤newFee x:=by
 have h:=tile.mp hx
 unfold headroom at h
 rw[charge,newFee,old,loss]
 simp only[Tickets.fee,Tickets.saved,Tickets.gain,offset]
 rw[deg_eq] at h ⊢
 split
 · simp
 omega
theorem saving:bill 107530+28345171074405416078≤cost 144500 63000 63000 107530:=by
 rw[add_comm]
 refine le_trans (Nat.add_le_add_left (sum_le_sum (s:=tiles) (fun x hx=>fee_lift hx)) _) ?_
 exact charge_drop
theorem corner_bound[Fintype ι](pin msg:ι→k)(d n:ℕ):
  columns 144500 63000 63000 d n+3*columns 140415 22367 22367 d n +
   3*columns 135677 17885 17885 d n +
   3*columns 129667 12414 12414 d n +
   Fintype.card ι*28345171074405416078 ≤
  3*columns 144500 22367 22367 d n +
   3*columns 140415 17885 17885 d n +
   3*columns 135677 12414 12414 d n +
   Fintype.card ι*cost 144500 63000 63000 107530 +
   finrank k (vault pin msg 107530 144500 63000 63000 d n):=by
 have he:=estimate pin msg 107530 d n
 have hs:=Nat.mul_le_mul_left (Fintype.card ι) saving
 rw[Nat.mul_add] at hs
 have hl0:=lost_bound (by decide:63000≤140415) (by decide:140415≤144500)
  (by decide:40632+22367+1=63000) d n
 have hl1:=lost_bound (by decide:63000≤135677) (by decide:135677≤140415)
  (by decide:45114+17885+1=63000) d n
 have hl2:=lost_bound (by decide:63000≤129667) (by decide:129667≤135677)
  (by decide:50585+12414+1=63000) d n
 have hx:(∑x∈allBox \ kept,(n-d*x.degree)) +
   heightSum d n=columns 144500 63000 63000 d n:=by
  have hk:kept⊆allBox:=by rw[kept];exact filter_subset ..
  rw[heightSum,tiles,sum_sdiff hk,columns,allBox]
 have hu:allBox \ kept⊆skipped 144500 63000 140415 40632 ∪
   skipped 140415 63000 135677 45114 ∪ skipped 135677 63000 129667 50585:=by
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
 have hm:=sum_union_le (skipped 144500 63000 140415 40632 ∪ skipped 140415 63000 135677 45114)
  (skipped 135677 63000 129667 50585) (fun x=>n-d*x.degree)
 have hm':=sum_union_le (skipped 144500 63000 140415 40632)
  (skipped 140415 63000 135677 45114) (fun x=>n-d*x.degree)
 omega
end Aster71.Contact.UpperCut
end
end
section
-- ArcSupply
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterSmallSource71 -/
section
/-! Sample jets, interpolation order, and the initial physical polynomial. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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
def grid(ρ:K →+* k):=fun i=>ρ (P1.node i)
def word(ρ:K →+* k)(fam:Family):=fun i=>ρ (fam.r i)
def fieldJet(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(z:K):=point E ((fam.g z).map ρ)
theorem grid_inj(ρ:K →+* k):Function.Injective (grid ρ):=
 ρ.injective.comp P1.node.injective
variable[CharP k 2130706433]
theorem sample_order{g:ℕ}(hz:z∈fam.labels)
  (hp:(fam.g z).natDegree≤d)(hg:d+g=178286)
  (hf:altitude d F+g*j< m*178286)(ha:accepts (grid ρ) (word ρ fam) m F):
  toE F∈thick (fieldJet E ρ fam z) (j+1):=by
 obtain⟨s,hs,hc⟩:=fam.choose_hits hz
 refine order_at (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans hp)
  (hc.trans hg.symm) ?_ (by rw[hc];exact hf) ha
 intro i hi
 rw[grid,Polynomial.eval_map_apply,fam.mem_hits.mp (hs hi)]
 rfl
theorem new_seed(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994)(hcount:264940000000000000=fam.labels.card):
  ∃F:Form k,Seed fam (fieldJet E ρ fam) F∧accepts (grid ρ) (word ρ fam) 186 F:=by
 obtain⟨F,hF,hn⟩:=JointSeed.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
 obtain⟨hp,ha⟩:=mem_vault.mp hF
 obtain⟨hb,hh⟩:=(physical_iff (by decide)).mp hp
 obtain⟨hd,hi⟩:=full_box.mp (box_mono le_rfl le_rfl (by decide:30≤109) hb)
 refine⟨F,⟨hn,hd,hi,hh,fun z hz=> ?_,hcount⟩,ha⟩
 rw[←aeval_eq_eval,←thick_one]
 exact sample_order (j:=0) (g:=46292) hz (hdeg hz) (by decide)
  (by rw[mul_zero,add_zero];exact hh) ha
end Aster71.Contact
end
end
/- AsterBoundaryRow71 -/
section
/-! The weighted leading coefficient identifies the successive layers of physical height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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
variable{ι:Type}{pin msg:ι→k}
def boundaryRow(k:Type)[Field k](d n:ℕ):Form k →ₗ[k] (Shape→k) where
 toFun R x:=(R.coeff x).coeff (n-d*x.degree)
 map_add' R S:=by
  ext x:1
  rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Polynomial.coeff_add,Pi.add_apply]
 map_smul' c R:=by
  ext x:1
  rw[inner_smul,MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,Pi.smul_apply,
   RingHom.id_apply,smul_eq_mul]
theorem physical_height(hp:F∈physical k a w l d (n+1))(x:Shape):
  (F.coeff x).natDegree≤n-d*x.degree:=by
 by_cases hx:x∈F.support
 · have:=(phys_mem.mp hp _ hx).2
   omega
 rw[notMem_support_iff.mp hx,Polynomial.natDegree_zero]
 exact Nat.zero_le _
theorem boundary_fall(hf:F∈vault pin msg m a w l d (n+1))
  (he:boundaryRow k d n F=0):F∈vault pin msg m a w l d n:=by
 obtain⟨hp,ha⟩:=mem_vault.mp hf
 refine mem_vault.mpr ⟨phys_mem.mpr fun x hx=> ?_,ha⟩
 obtain⟨hb,hh⟩:=phys_mem.mp hp _ hx
 refine⟨hb,?_⟩
 by_contra he'
 have h₀:(F.coeff x).coeff (n-d*x.degree)=0:=congrFun he x
 rw[show n-d*x.degree=(F.coeff x).natDegree by omega,Polynomial.coeff_natDegree] at h₀
 exact Polynomial.leadingCoeff_ne_zero.mpr (mem_support_iff.mp hx) h₀
theorem boundary_rank(pin msg:ι→k)(m a w l d n:ℕ):
  finrank k (vault pin msg m a w l d (n+1)) ≤
   finrank k ((vault pin msg m a w l d (n+1)).map (boundaryRow k d n)) +
   finrank k (vault pin msg m a w l d n):=
 cut_dim _ fun _ hf he=>boundary_fall hf he
end Aster71.Contact
end
end
/- AsterBoundaryLift71 -/
section
/-! A linear dependence over the fraction field would induce one among the boundary rows. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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
variable{ι:Type} [Fintype ι]{W:ι→Form k}
theorem physical_relation(hf:∀i,W i∈physical k a w l d (n+1))
  (hi:LinearIndependent k (fun i=>boundaryRow k d n (W i)))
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
 have hh':=congrArg (fun P:Form k=>
  (P.coeff x).coeff ((p j).natDegree+(n-d*x.degree))) hh
 simp only[MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,Polynomial.finsetSum_coeff,
  MvPolynomial.coeff_zero,Polynomial.coeff_zero] at hh'
 rw[Finset.sum_apply]
 refine Eq.trans (sum_congr rfl fun i _=> ?_) hh'
 rw[Polynomial.coeff_mul_add_eq_of_natDegree_le (hle i) (physical_height (hf i) x)]
 rfl
theorem boundary_independent(hf:∀i,W i∈physical k a w l d (n+1))
  (hi:LinearIndependent k (fun i=>boundaryRow k d n (W i))):
  LinearIndependent E (fun i=>toE (W i)):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 obtain⟨q,hq,p,hp⟩:=clear_scalar (E:=k) c
 have hh: ∑j,cc (p j)*W j=0:=by
  apply base_inj (E:=E)
  rw[map_sum,map_zero]
  have he:=congrArg (fun F:MvPolynomial Coord E=>ν q•F) hc
  rw[smul_zero,Finset.smul_sum] at he
  refine Eq.trans (sum_congr rfl fun j _=> ?_) he
  rw[map_mul,map_C,hp,smul_smul,Algebra.smul_def,algebraMap_eq]
 have he:=physical_relation hf hi p hh i
 exact(mul_eq_zero.mp ((hp i).symm.trans (by rw[he,map_zero]))).resolve_left hq
end Aster71.Contact
end
end
/- AsterVaultLayers71 -/
section
/-! Passing from a physical height step to the rational function span of any larger height. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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
variable{ι:Type}{pin msg:ι→k}
def strata(E:Type)[Field E][Algebra (Polynomial k) E](pin msg:ι→k)(m a w d n:ℕ):=
 Submodule.span E ((MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)) ''
  (vault pin msg m a w w d n:Set (Form k)))
theorem vault_cap(hF:F∈vault pin msg m a w w d n):
  toE F∈flat.frame E a w:=by
 rw[flat_mem,base_degree,base_index]
 exact full_box.mp (phys_le (mem_vault.mp hF).1)
theorem strata_cap:strata E pin msg m a w d n≤flat.frame E a w:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨F,hF,rfl⟩
 exact vault_cap hF
instance strata_finite:Module.Finite E (strata E pin msg m a w d n):=
 Submodule.finiteDimensional_of_le strata_cap
theorem strata_step(hn:n<t):
  finrank k (vault pin msg m a w w d (n+1)) ≤
   finrank E (strata E pin msg m a w d t)+finrank k (vault pin msg m a w w d n):=by
 refine(boundary_rank ..).trans (Nat.add_le_add_right ?_ _)
 let V:=vault pin msg m a w w d (n+1)
 let W:=V.map (boundaryRow k d n)
 let B:=Module.finBasis k W
 have hm (i:Fin (finrank k W)):
   ∃p∈V,boundaryRow k d n p=(B i).val:=(B i).property
 choose p hp he using hm
 have hi:LinearIndependent k (fun i=>boundaryRow k d n (p i)):=by
  simp_rw [he]
  exact B.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
 have hj:=boundary_independent (E:=E) (fun i=>(mem_vault.mp (hp i)).1) hi
 have hs:Submodule.span E (Set.range fun i=>toE (p i))≤ strata E pin msg m a w d t:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine Submodule.subset_span ⟨p i,?_,rfl⟩
  obtain⟨h₁,h₂⟩:=mem_vault.mp (hp i)
  obtain⟨h₃,h₄⟩:=(physical_iff (Nat.succ_pos _)).mp h₁
  exact mem_vault.mpr ⟨(physical_iff ((Nat.zero_le _).trans_lt hn)).mpr
   ⟨h₃,h₄.trans_le hn⟩,h₂⟩
 have h:=Submodule.finrank_mono hs
 rw[finrank_span_eq_card hj,Fintype.card_fin] at h
 exact h
end Aster71.Contact
end
end
/- AsterSampleStage71 -/
section
/-! Filtering by physical height gives the required multiplicity and short-equation certificates at the two scales. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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
def heightAt(m j:ℕ):=m*178286-46292*j
def tier(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(m a w j:ℕ):=
 strata E (grid ρ) (word ρ fam) m a w 131994 (heightAt m j)
theorem short_row(hf:F∈physical k 7619 3284 3284 131994 n)
  (hn:n≤5656*178286):ShortEq k (toE F):=by
 refine⟨F,10903,5656*178286+86*7619,⟨?_,?_⟩,by decide,rfl⟩
 · intro x hx
   obtain⟨he,ht⟩:=phys_mem.mp hf x hx
   have hd:=(entry.mp he).1
   omega
 intro x hx
 obtain⟨hd,hw,_⟩:=entry.mp (phys_mem.mp hf x hx).1
 exact Nat.add_le_add hd hw
variable[CharP k 2130706433]
theorem vault_order(hf:F∈vault (grid ρ) (word ρ fam) m a w w 131994 (heightAt m j))
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994)
  (hz:z∈fam.labels):toE F∈thick (fieldJet E ρ fam z) (j+1):=by
 by_cases hh:0<heightAt m j
 · obtain⟨hp,ha⟩:=mem_vault.mp hf
   have ht:=((physical_iff hh).mp hp).2
   exact sample_order (g:=46292) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
 rw[Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
 rw[hf,map_zero]
 exact zero_mem _
theorem tier_stage(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994)(m a w j:ℕ):
  Stage fam.labels (fieldJet E ρ fam) a w (j+1) (tier E ρ fam m a w j):=by
 refine⟨strata_cap,?_⟩
 intro R hR z hz
 have hs:tier E ρ fam m a w j≤(thick (fieldJet E ρ fam z) (j+1)).restrictScalars E:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  exact vault_order hF hdeg hz
 exact hs hR
theorem tier_short(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994)(j:ℕ):
  tier E ρ fam 5656 7619 3284 j ≤
   Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F}:=by
 apply Submodule.span_mono
 rintro _ ⟨F,hF,rfl⟩
 exact⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
  Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
  short_row (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz=>vault_order hF hdeg hz⟩
end Aster71.Contact
end
end
/- AsterLayerTally71 -/
section
/-! Telescope the physical height filtration and charge each block of heights to its rational span. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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
theorem tally_step{U:ℕ→ℕ}(h:∀i<n,U (i+1)≤ m+U i)(hj:j≤n):
  U n≤U j+(n-j)*m:=by
 induction n,hj using Nat.le_induction with
 | base=>simp
 | succ n hle ih=>
  have hh:=ih (fun i hi=>h i (hi.trans (Nat.lt_succ_self _)))
  rw[Nat.succ_sub hle,Nat.succ_mul]
  exact(h n (Nat.lt_succ_self _)).trans (by omega)
theorem tally(U V:ℕ→ℕ)(n g N:ℕ)(h₀:U 0=0)
  (h:∀j,∀i<n-g*j,U (i+1)≤V j+U i)(hl:V N=0):
  U n≤g * ∑j∈range N,V j:=by
 have hh (a:ℕ):U n≤U (n-g*a)+g * ∑j∈range a,V j:=by
  induction a with
  | zero=>simp
  | succ a ih=>
   have he:=tally_step (h a)
    (show n-g*(a+1)≤n-g*a by rw[Nat.mul_succ];omega)
   have hb:n-g*a-(n-g*(a+1))≤g:=by rw[Nat.mul_succ];omega
   rw[sum_range_succ,mul_add g _ (V a)]
   have hm:=Nat.mul_le_mul_right (V a) hb
   omega
 have he:=tally_step (h N) (Nat.zero_le _)
 rw[hl,h₀,mul_zero,add_zero] at he
 have:=hh N
 omega
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark Koala73.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433]
theorem tier_bill(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994)(m a w:ℕ):
  finrank k (vault (grid ρ) (word ρ fam) m a w w 131994 (m*178286)) ≤
   46292*∑j∈range a,finrank E (tier E ρ fam m a w j):=by
 apply tally (fun n=>finrank k (vault (grid ρ) (word ρ fam) m a w w 131994 n))
  (fun j=>finrank E (tier E ρ fam m a w j)) (m*178286) 46292 a
 · rw[vault_zero,finrank_bot]
 · exact fun j i hi=>strata_step hi
 obtain⟨z,hz,_⟩:=fam.pair
 rw[(tier_stage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
end Aster71.Contact
end
end
/- AsterSampleFlow71 -/
section
/-! The ordinary derivatives in the contact argument give the full jet data for the geometric estimates. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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
variable{δ:Derivation ℤ E E}
theorem point_aligned(hd:NaturalDeriv k δ)(P:Polynomial k):
  Aligned δ (point E P) 3:=by
 intro i hi
 unfold point
 rw[hd]
 fin_cases i<;>first | rfl | exact(lt_irrefl _ hi).elim
theorem sample_init(ρ:K →+* k)(fam:Family)(z:K):
  fieldJet E ρ fam z 0 =
   (translate ((lifted E).comp ρ) (ν Polynomial.X) (fam.g z)).coeff 0:=by
 rw[translate,Polynomial.taylor_coeff_zero,←Polynomial.map_map,fresh_eval]
 rfl
theorem sample_inj(ρ:K →+* k)(fam:Family):
  Set.InjOn (fun z=>fieldJet E ρ fam z 0) (fam.labels:Set K):=by
 intro x hx y hy he
 exact fam.inj hx hy
  (Polynomial.map_injective _ ρ.injective (IsFractionRing.injective (Polynomial k) E he))
theorem sample_fresh(ρ:K →+* k)(i:I):
  nodeAt ((lifted E).comp ρ) (ν Polynomial.X) i≠0:=by
 intro he
 exact Polynomial.X_ne_C (ρ (P1.node i))
  (IsFractionRing.injective (Polynomial k) E (sub_eq_zero.mp he).symm)
variable[CharP E 2130706433]
theorem sample_char(n:ℕ)(hn:n+1<2130706433):(n+1:E)≠0:=by
 rw[←Nat.cast_add_one]
 exact fun he=>Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn
  ((CharP.cast_eq_zero_iff E 2130706433 _).mp he)
theorem sample_base(ρ:K →+* k)(hd:NaturalDeriv k δ):
  PhysicalBase k δ ((lifted E).comp ρ) 2130706433:=
 ⟨⟨ρ,rfl⟩,hd,sample_char,by decide,le_rfl⟩
theorem sample_data(ρ:K →+* k)(hd:NaturalDeriv k δ)(fam:Family):
  JetData fam ((lifted E).comp ρ) (ν Polynomial.X) δ (fieldJet E ρ fam)
   fam.labels 3 2130706433:=
 ⟨fun c=>hd.constant (ρ c),hd.var,sample_char,sample_fresh ρ,Subset.rfl,
  sample_inj ρ fam,fun z _=>sample_init ρ fam z,fun _ _=>point_aligned hd _⟩
end Aster71.Contact
end
end
end
end
section
-- ArcCounting
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/- AsterScaleBridge71 -/
section
/-! The only input for the two generic interpolation spaces is the numerical surplus in each box. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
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
structure TwoSurpluses:Prop where
 one:∀{K₀ I:Type} [Field K₀] [Fintype I] (pin msg:I→K₀),
  Fintype.card I=262144 →
   16116338473829753210≤finrank K₀ (vault pin msg 5656 7619 3284 3284 131994 (5656*178286))
 two:∀{K₀ I:Type} [Field K₀] [Fintype I] (pin msg:I→K₀),
  Fintype.card I=262144 →
   42457520162049006948398016≤finrank K₀ (vault pin msg 107381 144500 63000 63000 131994 (107381*178286))
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
def long_supply(h:TwoSurpluses)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994):
  Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _=>True) longSum where
 spaces:=tier E ρ fam 107381 144500 63000
 proper:=fun j _=>tier_stage ρ fam hdeg 107381 144500 63000 j
 rows:=fun _ _ _ _=>Submodule.subset_span trivial
 lower:=by
  have hr:=(h.two (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (tier_bill (E:=E) ρ fam hdeg 107381 144500 63000)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46292)
  unfold longSum
  rw[mul_div_cancel₀ _ (by decide:(46292:ℚ)≠0)]
  exact_mod_cast hr
def short_supply(h:TwoSurpluses)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994):
  Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
   (brief k fam.labels (fieldJet E ρ fam) 7619) shortSum where
 spaces:=tier E ρ fam 5656 7619 3284
 proper:=fun j _=>tier_stage ρ fam hdeg 5656 7619 3284 j
 rows:=fun j _=>tier_short ρ fam hdeg j
 lower:=by
  have hr:=(h.one (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (tier_bill (E:=E) ρ fam hdeg 5656 7619 3284)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46292)
  unfold shortSum
  rw[mul_div_cancel₀ _ (by decide:(46292:ℚ)≠0)]
  exact_mod_cast hr
theorem realized(h:TwoSurpluses)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤131994):
  Nonempty (Concrete k fam (fieldJet E ρ fam)):=by
 obtain⟨δ,hd⟩:=natural_exists k E
 obtain⟨B⟩:=fam.basis hdeg
 obtain⟨rate,hr⟩:=Rate.valid B.range
 exact⟨⟨⟨B,rate,hr,(lifted E).comp ρ,ν Polynomial.X,δ,sample_data ρ hd fam,
  long_supply h ρ fam hdeg⟩,rfl,sample_base ρ hd,short_supply h ρ fam hdeg⟩⟩
end Aster71.Contact
end
end
end
section
/- AsterLineCut71 -/
section
/-! Trim the unbounded formula along the degree axis. The first correction is a triangle. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def wedge(x:ℤ):ℚ:=
 if 0≤x then (x:ℚ)*(x+1)/2 else 0
theorem line_cut(a b:ℕ):
  (line a b:ℚ)=((b:ℚ)+1)*(a+1-(b:ℚ)/2)+wedge (b-a-1):=by
 by_cases h:b≤a
 · rw[line_eq h,wedge,ite_eq_right (by omega),add_zero]
 have h₀:line a b=line a a:=by
  unfold line
  symm
  apply sum_subset (range_mono (by omega))
  intro i hi hn
  rw[mem_range] at hi hn
  omega
 rw[h₀,line_eq le_rfl,wedge,ite_eq_left (by omega)]
 push_cast
 ring
theorem slice_zero(b:ℕ):slice 0 b=1:=by
 unfold slice
 rw[sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
 · rw[sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
   intros;omega
 intro i _ hn
 exact sum_eq_zero fun j _=>by omega
theorem raw_zero(b:ℕ):raw 1 3 0 b=1:=by
 unfold raw
 rw[sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
 · simpa only[slice,mul_zero,Nat.sub_zero,zero_add] using slice_zero b
 intro i _ hn
 exact sum_eq_zero fun j _=>sum_eq_zero fun k _=>by omega
def firstCut(x:ℤ):ℤ:=
 if 0≤x then 18*x*(x+2)^2*(x+4)+54*(x%2) else 0
def secondCut(x:ℤ):ℤ:=
 if 0≤x then 9*x*(x-2)*(x+2)^2+27*(x%2)*(1+2*x) else 0
def stair(x:ℤ):ℤ:=if 0≤x then 144*x*(x+1)*(x+2) else 0
theorem stair_diff(x:ℤ):
  (stair x:ℚ)-stair (x-1)=864*wedge x:=by
 rcases lt_trichotomy x 0 with h|rfl|h
 · simp[stair,wedge,h.not_ge,show ¬1≤x by omega]
 · norm_num[stair,wedge]
 simp only[stair,wedge,ite_eq_left h.le,ite_eq_left (show 0≤x-1 by omega)]
 push_cast
 ring
theorem first_diff(x:ℤ):firstCut x-firstCut (x-2)=stair x:=by
 by_cases h:x<0
 · simp[firstCut,stair,h.not_ge,show ¬2≤x by omega]
 by_cases h':x<2
 · interval_cases x<;>decide
 simp only[firstCut,stair,ite_eq_left (show 0≤x by omega),ite_eq_left (show 0≤x-2 by omega),
  show(x-2)%2=x%2 by omega]
 ring
end Aster71.Census
end
end
/- AsterSliceCut71 -/
section
/-! Two periodic corrections give the exact truncated count for a slice. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def rail(x:ℤ):=secondCut x-secondCut (x-1)
theorem start_slice(b:ℕ):
  1=tri 0 b (b%2:ℕ)+((stair (b-1):ℚ)-rail (b-2))/864:=by
 by_cases h:b<3
 · interval_cases b<;>norm_num[tri,stair,rail,secondCut]
 have he:((b:ℤ)-2)%2= ↑(b%2:ℕ):=by omega
 have he':((b:ℤ)-2-1)%2=1-↑(b%2:ℕ):=by omega
 simp only[tri,stair,rail,secondCut,ite_eq_left (show 0≤(b:ℤ)-1 by omega),
  ite_eq_left (show 0≤(b:ℤ)-2 by omega),ite_eq_left (show 0≤(b:ℤ)-2-1 by omega),he,he']
 generalize hq:b%2=r
 push_cast
 ring
theorem slice_cut(a b:ℕ):
  (slice a b:ℚ)=tri a b (b%2:ℕ) +
   ((stair (b-a-1):ℚ)-rail (b-2*(a+1)))/864:=by
 induction a generalizing b with
 | zero=>
  rw[slice_zero,Nat.cast_one,Nat.cast_zero]
  simpa only[Nat.cast_zero,sub_zero,zero_add,mul_one] using start_slice b
 | succ a ih=>
  by_cases hb:b<2
  · rw[slice_eq (by omega),stair,ite_eq_right (by omega),rail,secondCut,
     ite_eq_right (by omega),secondCut,ite_eq_right (by omega)]
    norm_num
  obtain⟨b,rfl⟩:∃t,b=t+2:=⟨b-2,by omega⟩
  rw[slice_step,Nat.cast_add,line_cut,ih,Nat.add_mod_right]
  rw[show((b+2:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a by omega,
   show((b+2:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*(a+1) by omega]
  unfold tri
  push_cast
  linear_combination -(1/864)*stair_diff ((b:ℤ)-a)
end Aster71.Census
end
end
/- AsterCutBase71 -/
section
/-! The degree-zero boundary of the two-cap formula. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def coefD:ℕ→ℤ
 | 0=>0 | 1=> -22 | 2=>64 | 3=> -54 | 4=>32 | _=>10
def thirdCut(x:ℤ):ℤ:=
 if 0≤x then 2*x^4-8*x^3-12*x^2+(72-32*(x%3))*x+coefD (x%6).toNat else 0
def extra(a b:ℤ):=
 firstCut (b-(a+1))-secondCut (b-2*(a+1))+thirdCut (b-3*(a+1))
theorem start_raw(b:ℕ):
  1=portion 0 b (b%6)+(extra 0 b:ℚ)/864:=by
 by_cases h:b<3
 · interval_cases b<;>norm_num[portion,quartic,coefA,coefB,coefC,
    extra,firstCut,secondCut,thirdCut,coefD]
 have he:((b:ℤ)-1)%2= ↑((b%6+1)%2:ℕ):=by omega
 have hf:((b:ℤ)-2)%2= ↑((b%6)%2:ℕ):=by omega
 have hg:((b:ℤ)-3)%3= ↑((b%6)%3:ℕ):=by omega
 have hh:(((b:ℤ)-3)%6).toNat=(b%6+3)%6:=by omega
 simp only[extra,zero_add,mul_one,firstCut,secondCut,thirdCut,
  ite_eq_left (show 0≤(b:ℤ)-1 by omega),ite_eq_left (show 0≤(b:ℤ)-2 by omega),
  ite_eq_left (show 0≤(b:ℤ)-3 by omega),he,hf,hg,hh]
 have hb:b%6<6:=by omega
 generalize b%6=r at hb ⊢
 interval_cases r<;>norm_num[portion,quartic,coefA,coefB,coefC,coefD]<;>ring
theorem extra_diff(a b:ℤ):
  extra (a+1) (b+3)-extra a b=stair (b-a+1)-rail (b-2*a-1):=by
 unfold extra rail
 rw[←first_diff,show b+3-(a+1+1)=b-a+1 by ring,
  show b-(a+1)=b-a+1-2 by ring,show b+3-2*(a+1+1)=b-2*a-1 by ring,
  show b-2*(a+1)=b-2*a-1-1 by ring,show b+3-3*(a+1+1)=b-3*(a+1) by ring]
 ring
end Aster71.Census
end
end
/- AsterCutCount71 -/
section
/-! Exact count with arbitrary independent caps, including the thin transverse region. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem raw_cut(a b:ℕ):
  (raw 1 3 a b:ℚ)=portion a b (b%6)+(extra a b:ℚ)/864:=by
 induction a generalizing b with
 | zero=>
  rw[raw_zero,Nat.cast_one,Nat.cast_zero,Nat.cast_zero]
  exact start_raw b
 | succ a ih=>
  by_cases hb:b≤a+1
  · rw[raw_eq hb,extra,firstCut,ite_eq_right (by omega),secondCut,
     ite_eq_right (by omega),thirdCut,ite_eq_right (by omega)]
    norm_num
  by_cases hb':b<3
  · obtain rfl:a=0:=by omega
    obtain rfl:b=2:=by omega
    rw[show raw 1 3 (0+1) 2=4 by decide]
    norm_num[portion,quartic,coefA,coefB,coefC,extra,firstCut,secondCut,thirdCut]
  obtain⟨b,rfl⟩:∃t,b=t+3:=⟨b-3,by omega⟩
  rw[raw_step (by decide),Nat.cast_add,slice_cut,ih,show(b+3)%6=(b%6+3)%6 by omega,
   show(b+3)%2=(b%6+3)%2 by omega]
  rw[show((b+3:ℕ):ℤ)-(a+1:ℕ)-1=(b:ℤ)-a+1 by omega,
   show((b+3:ℕ):ℤ)-2*((a+1:ℕ)+1)=(b:ℤ)-2*a-1 by omega]
  have he:=congrArg (Int.cast (R:=ℚ)) (extra_diff (a:ℤ) b)
  simp only[Int.cast_sub] at he
  simp only[Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  rw[portion_step _ _ _ (by omega)]
  linarith only[he]
end Aster71.Census
end
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterNewton71 -/
section
/-! Sum any sequence with vanishing fifth differences from just five samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def Fourth(n:ℕ)(f:ℕ→ℤ):=
 ∀i:ℕ,i+5<n→f (i+5)+10*f (i+3)+5*f (i+1) =
   f i+5*f (i+4)+10*f (i+2)
def interp(a b c d e p q r s t:ℤ):ℤ:=
 a*p+b*(q-p)+c*(r-2*q+p)+d*(s-3*r+3*q-p)+e*(t-4*s+6*r-4*q+p)
def mid(n:ℕ)(f:ℕ→ℤ):=
 interp n (n.choose 2) (n.choose 3) (n.choose 4) (n.choose 5) (f 0) (f 1) (f 2) (f 3) (f 4)
theorem mid_succ{f:ℕ→ℤ}(h:Fourth (n+1) f):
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
theorem mid_eq{f:ℕ→ℤ}(h:Fourth n f):
  mid n f= ∑i∈range n,f i:=by
 induction n generalizing f with
 | zero=>simp[mid,interp]
 | succ n ih=>
  rw[mid_succ h,sum_range_succ',ih]
  intro i hi
  simpa only[Nat.add_right_comm _ 1] using h (i+1) (by omega)
end Aster71.Census
end
end
/- AsterSeries71 -/
section
/-! An integer-pair evaluator for sums over polynomial progressions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
abbrev PairN:=ℕ×ℕ
def amt(x:PairN):ℤ:=(x.1:ℤ)-x.2
def flipN(x:PairN):PairN:=(x.2,x.1)
def plusN(x y:PairN):PairN:=(x.1+y.1,x.2+y.2)
def timesN(x y:PairN):PairN:=(x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)
def totalN(f:ℕ→ PairN):ℕ→ PairN
 | 0=>(0,0)
 | n+1=>plusN (totalN f n) (f n)
theorem amt_flip(x:PairN):amt (flipN x)= -amt x:=by
 unfold amt flipN;dsimp only;ring
theorem amt_plus(x y:PairN):amt (plusN x y)=amt x+amt y:=by
 unfold amt plusN;dsimp only;push_cast;ring
theorem amt_times(x y:PairN):amt (timesN x y)=amt x*amt y:=by
 unfold amt timesN;dsimp only;push_cast;ring
theorem amt_total(f:ℕ→ PairN)(n:ℕ):
  amt (totalN f n)= ∑i∈range n,amt (f i):=by
 induction n with
 | zero=>simp[totalN,amt]
 | succ n ih=>rw[totalN,amt_plus,ih,sum_range_succ]
def bin(n k:ℕ):=n.descFactorial k/k.factorial
def series(n:ℕ)(f:ℕ→ PairN):PairN:=
 if n=0 then (0,0) else
 let b:=bin n 2
 let c:=bin n 3
 let d:=bin n 4
 let e:=bin n 5
 plusN (timesN (n+c+e,b+d) (f 0))
  (plusN (timesN (b+3*d,2*c+4*e) (f 1))
   (plusN (timesN (c+6*e,3*d) (f 2))
    (plusN (timesN (d,4*e) (f 3)) (timesN (e,0) (f 4)))))
theorem amt_series{f:ℕ→ PairN}(h:Fourth n (fun i=>amt (f i))):
  amt (series n f)= ∑i∈range n,amt (f i):=by
 by_cases hn:n=0
 · subst n;simp[series,amt]
 rw[series,ite_eq_right hn,←mid_eq h]
 simp only[amt_plus,amt_times,bin,←Nat.choose_eq_descFactorial_div_factorial,mid,interp]
 unfold amt
 push_cast
 ring
end Aster71.Census
end
end
/- AsterLane71 -/
section
/-! Split an arbitrary finite interval by periods, then use the five-sample formula in each residue. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def lane(n m r:ℕ):=(n+m-1-r)/m
theorem lane_lt(hm:0< m):j<lane n m r↔r+m*j<n:=by
 change j+1≤(n+m-1-r)/m↔_
 rw[Nat.le_div_iff_mul_le hm,Nat.add_mul,one_mul,mul_comm j m]
 omega
theorem by_lane{M:Type} [AddCommMonoid M](hm:0< m)(f:ℕ→M)(n:ℕ):
  ∑r∈range m,∑j∈range (lane n m r),f (r+m*j)= ∑i∈range n,f i:=by
 rw[sum_sigma']
 refine sum_bij' (fun x _=>x.1+m*x.2) (fun i _=>⟨i%m,i/m⟩) ?_ ?_ ?_ ?_ ?_
 · intro x hx
   exact mem_range.mpr ((lane_lt hm).mp (mem_range.mp (mem_sigma.mp hx).2))
 · intro i hi
   exact mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt i hm),mem_range.mpr
    ((lane_lt hm).mpr (by rw[Nat.mod_add_div];exact mem_range.mp hi))⟩
 · rintro ⟨r,j⟩ hx
   have hr:r< m:=mem_range.mp (mem_sigma.mp hx).1
   dsimp only
   rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt hr,zero_add]
 · exact fun i _=>Nat.mod_add_div i m
 exact fun _ _=>rfl
def grouped(n m:ℕ)(f:ℕ→ PairN):=
 if n=0 then (0,0) else
  totalN (fun r=>series (lane n m r) (fun i=>f (r+m*i))) m
theorem amt_grouped{f:ℕ→ PairN}(hm:0< m)
  (h:∀r:ℕ,r< m→Fourth (lane n m r) (fun i=>amt (f (r+m*i)))):
  amt (grouped n m f)= ∑i∈range n,amt (f i):=by
 by_cases hn:n=0
 · subst n;simp[grouped,amt]
 rw[grouped,ite_eq_right hn,amt_total,←by_lane hm (fun i=>amt (f i)) n]
 exact sum_congr rfl fun r hr=>amt_series (h r (mem_range.mp hr))
end Aster71.Census
end
end
/- AsterCutPair71 -/
section
/-! Integral evaluator for the three truncation terms. Every expression is a difference of naturals. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def coefPlus:ℕ→ℕ
 | 0=>54 | 1=>32 | 2=>118 | 3=>0 | 4=>86 | _=>64
theorem plus_eq(r:ℕ):(coefPlus r:ℤ)-54=coefD r:=by
 by_cases hr:r<5
 · interval_cases r<;>decide
 obtain⟨r,rfl⟩:∃i,r=i+5:=⟨r-5,by omega⟩
 rfl
def adjOne(x:ℕ):PairN:=
 (18*x*(x+2)^2*(x+4)+54*(x%2),0)
def adjTwo(x:ℕ):PairN:=
 (9*x^2*(x+2)^2+27*(x%2)*(1+2*x),18*x*(x+2)^2)
def adjThree(x:ℕ):PairN:=
 (2*x^4+72*x+coefPlus (x%6),8*x^3+12*x^2+32*(x%3)*x+54)
theorem amt_one(x:ℕ):
  amt (adjOne x)=18*(x:ℤ)*(x+2)^2*(x+4)+54*(x%2:ℕ):=by
 simp only[adjOne,amt];push_cast;ring
theorem amt_two(x:ℕ):
  amt (adjTwo x)=9*(x:ℤ)*(x-2)*(x+2)^2+27*(x%2:ℕ)*(1+2*x):=by
 simp only[adjTwo,amt];push_cast;ring
theorem amt_three(x:ℕ):
  amt (adjThree x)=2*(x:ℤ)^4-8*x^3-12*x^2+(72-32*(x%3:ℕ))*x+coefD (x%6):=by
 simp only[adjThree,amt,←plus_eq];push_cast;ring
def adjust(f:ℕ→ PairN)(x y:ℕ):PairN:=
 if y≤x then f (x-y) else (0,0)
theorem adjust_eq{F:ℤ→ℤ}{f:ℕ→ PairN}(ht:∀x:ℕ,amt (f x)=F x)
  (hn:∀x:ℤ,x<0→F x=0)(x y:ℕ):
  amt (adjust f x y)=F ((x:ℤ)-y):=by
 unfold adjust
 split
 · rw[ht,Nat.cast_sub (by assumption)]
 rw[hn _ (by omega)]
 rfl
theorem adj_one:∀x:ℕ,amt (adjOne x)=firstCut x:=by
 intro x
 rw[amt_one,firstCut,ite_eq_left (by omega)]
 push_cast
 rfl
theorem adj_two:∀x:ℕ,amt (adjTwo x)=secondCut x:=by
 intro x
 rw[amt_two,secondCut,ite_eq_left (by omega)]
 push_cast
 rfl
theorem adj_three:∀x:ℕ,amt (adjThree x)=thirdCut x:=by
 intro x
 rw[amt_three,thirdCut,ite_eq_left (by omega)]
 push_cast
 rw[show((x:ℤ)%6).toNat=x%6 by omega]
end Aster71.Census
end
end
/- AsterRubric71 -/
section
/-! The full integer two-cap count as the sum of four signed contributions. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def gradeA:ℕ→ℕ
 | 0=>864 | 1=>660 | 2=>672 | 3=>756 | 4=>768 | _=>564
def gradeB:ℕ→ℕ
 | 0=>360 | 1=>446 | 2=>424 | 3=>414 | 4=>392 | _=>478
def gradeC:ℕ→ℕ
 | 0=>864 | 1=>655 | 2=>608 | 3=>783 | 4=>736 | _=>527
def sourceN(a b:ℕ):PairN:=
 let r:=b%6
 (a*(24*b^3+252*b^2+792*b+gradeA r)+b*gradeB r+gradeC r,11*b^4+94*b^3+132*b^2)
def rubric(a b:ℕ):PairN:=
 plusN (plusN (sourceN a b) (adjust adjOne b (a+1)))
  (plusN (flipN (adjust adjTwo b (2*(a+1)))) (adjust adjThree b (3*(a+1))))
theorem amt_source(a b:ℕ):
  amt (sourceN a b) =
   a*(24*(b:ℤ)^3+252*b^2+792*b+gradeA (b%6))+b*gradeB (b%6)+gradeC (b%6)
   -(11*b^4+94*b^3+132*b^2):=by
 simp only[amt,sourceN]
 push_cast
 ring
theorem grade_eq(hr:r<6):
  (gradeA r:ℚ)=coefA r∧(gradeB r:ℚ)=coefB r∧(gradeC r:ℚ)=coefC r:=by
 interval_cases r<;>norm_num[gradeA,gradeB,gradeC,coefA,coefB,coefC]
theorem source_eq(a b:ℕ):
  (amt (sourceN a b):ℚ)=864*portion a b (b%6):=by
 obtain⟨ha,hb,hc⟩:=grade_eq (show b%6<6 by omega)
 rw[amt_source]
 unfold portion quartic
 push_cast
 rw[ha,hb,hc]
 ring
theorem amt_rubric(a b:ℕ):amt (rubric a b)=864*raw 1 3 a b:=by
 simp only[rubric,amt_plus,amt_flip,
  adjust_eq adj_one (fun x hx=>by rw[firstCut,ite_eq_right hx.not_ge]),
  adjust_eq adj_two (fun x hx=>by rw[secondCut,ite_eq_right hx.not_ge]),
  adjust_eq adj_three (fun x hx=>by rw[thirdCut,ite_eq_right hx.not_ge])]
 apply Int.cast_injective (α:=ℚ)
 push_cast
 rw[source_eq,raw_cut,extra]
 push_cast
 ring
end Aster71.Census
end
end
/- AsterFourth71 -/
section
/-! Fourth differences on affine sequences. Residues remain fixed along each lane. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem Fourth.transfer{f g:ℕ→ℤ}(h:Fourth n g)
  (he:∀i:ℕ,i<n→f i=g i):Fourth n f:=by
 intro i hi
 rw[he _ hi,he (i+3) (by omega),he (i+1) (by omega),he i (by omega),
  he (i+4) (by omega),he (i+2) (by omega)]
 exact h i hi
theorem lane_mod{x:ℕ}{z t:ℤ}(hx:(x:ℤ)=z+m*t):
  x%m=(z%m).toNat:=by
 rw[←Int.toNat_natCast (x%m)]
 simp only[Int.natCast_emod,hx,Int.add_mul_emod_self_left]
def Regular(m:ℕ)(f:ℕ→ PairN):=
 ∀{n:ℕ} {x:ℕ→ℕ} (z t:ℤ),
  (∀i:ℕ,i<n→(x i:ℤ)=z+m*(i*t))→Fourth n (fun i=>amt (f (x i)))
theorem reg_one:Regular 2 adjOne:=by
 intro n x z t hx
 let r:=(z%2).toNat
 apply Fourth.transfer (g:=fun i=>
  let y:ℤ:=z+2*(i*t)
  18*y*(y+2)^2*(y+4)+54*r)
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw[amt_one,lane_mod (m:=2) (hx i hi),hx i hi]
 rfl
theorem reg_two:Regular 2 adjTwo:=by
 intro n x z t hx
 let r:=(z%2).toNat
 apply Fourth.transfer (g:=fun i=>
  let y:ℤ:=z+2*(i*t)
  9*y*(y-2)*(y+2)^2+27*r*(1+2*y))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw[amt_two,lane_mod (m:=2) (hx i hi),hx i hi]
 rfl
theorem reg_three:Regular 6 adjThree:=by
 intro n x z t hx
 let r:=(z%6).toNat
 let s:=(z%3).toNat
 apply Fourth.transfer (g:=fun i=>
  let y:ℤ:=z+6*(i*t)
  2*y^4-8*y^3-12*y^2+(72-32*s)*y+coefD r)
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 have he:(x i:ℤ)=z+(↑(3:ℕ):ℤ)*(2*(i*t)):=by rw[hx i hi];push_cast;ring
 rw[amt_three,lane_mod (m:=6) (hx i hi),lane_mod (m:=3) he,hx i hi]
 rfl
end Aster71.Census
end
end
/- AsterSourceSum71 -/
section
/-! Sum the main term, which is affine in the first cap and quartic in both caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
theorem reg_source{x y:ℕ→ℕ}(a b z t:ℤ)
  (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
  (hy:∀i:ℕ,i<n→(y i:ℤ)=z+(↑(6:ℕ):ℤ)*(i*t)):
  Fourth n (fun i=>amt (sourceN (x i) (y i))):=by
 let r:=(z%6).toNat
 apply Fourth.transfer (g:=fun i=>
  let w:ℤ:=z+6*(i*t)
  (a+i*b)*(24*w^3+252*w^2+792*w+gradeA r)+w*gradeB r+gradeC r
   -(11*w^4+94*w^3+132*w^2))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw[amt_source,lane_mod (m:=6) (hy i hi)]
 push_cast
 rw[hx i hi,hy i hi]
 rfl
theorem grouped_source{x y:ℕ→ℕ}(a b z t:ℤ)
  (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
  (hy:∀i:ℕ,i<n→(y i:ℤ)=z+i*t):
  amt (grouped n 6 (fun i=>sourceN (x i) (y i))) =
   ∑i∈range n,amt (sourceN (x i) (y i)):=by
 apply amt_grouped Dp
 intro r _
 apply reg_source (a+r*b) (6*b) (z+r*t) t
 · intro i hi
   rw[hx _ ((lane_lt Dp).mp hi)];push_cast;ring
 intro i hi
 rw[hy _ ((lane_lt Dp).mp hi)];push_cast;ring
theorem Regular.group{f:ℕ→ PairN}{x:ℕ→ℕ}(h:Regular m f)(hm:0< m)
  (z t:ℤ)(hx:∀i:ℕ,i<n→(x i:ℤ)=z+i*t):
  amt (grouped n m (fun i=>f (x i)))= ∑i∈range n,amt (f (x i)):=by
 apply amt_grouped hm
 intro r _
 apply h (z+r*t) t
 intro i hi
 rw[hx _ ((lane_lt hm).mp hi)];push_cast;ring
end Aster71.Census
end
end
/- AsterWindowBounds71 -/
section
/-! Exact clipping of a progression to the nonnegative part of an affine function. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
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
theorem sum_interval{M:Type} [AddCommMonoid M]{lo hi:ℕ}{g:ℕ→M}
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
end Aster71.Census
end
end
/- AsterClipSeries71 -/
section
/-! Evaluate one truncation term over a whole progression by restricting to its nonzero interval. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def clipped(f:ℕ→ PairN)(m a b p q n:ℕ):PairN:=
 let lo:=enter a b p q
 let hi:=leave a b p q n
 grouped (hi-lo) m (fun i=>f (a+(lo+i)*p-(b+(lo+i)*q)))
theorem amt_clipped{f:ℕ→ PairN}(hf:Regular m f)(hm:0< m)
  {x y:ℕ→ℕ}(hxy:∀i:ℕ,i<n→x i+(b+i*q)=y i+(a+i*p)):
  amt (clipped f m a b p q n)= ∑i∈range n,amt (adjust f (x i) (y i)):=by
 let lo:=enter a b p q
 let hi:=leave a b p q n
 have hc:∀i:ℕ,lo≤ i→i<hi→i<n∧b+i*q≤a+i*p:=
  fun i h₁ h₂=>(clip a b p q i n).mp ⟨h₁,h₂⟩
 have hz:∀i:ℕ,i<n→ ¬(lo≤ i∧i<hi)→amt (adjust f (x i) (y i))=0:=by
  intro i hn hi
  rw[clip] at hi
  have:=hxy i hn
  rw[adjust,ite_eq_right (by omega)]
  rfl
 rw[←sum_interval (hi:=hi) (lo:=lo) (fun i h₁ h₂=>(hc i h₁ h₂).1) hz]
 unfold clipped
 dsimp only
 rw[hf.group hm (a+(lo:ℤ)*p-(b+(lo:ℤ)*q)) ((p:ℤ)-q)]
 · refine sum_congr rfl fun i hi'=> ?_
   rw[mem_range] at hi'
   obtain⟨hn,he⟩:=hc (lo+i) (by omega) (by omega)
   have hh:=hxy (lo+i) hn
   rw[adjust,ite_eq_left (by omega),show x (lo+i)-y (lo+i)=a+(lo+i)*p-(b+(lo+i)*q) by omega]
 intro i hi'
 obtain⟨_,he⟩:=hc (lo+i) (by omega) (by omega)
 rw[Nat.cast_sub he]
 push_cast
 ring
end Aster71.Census
end
end
/- AsterProgression71 -/
section
/-! Exact sum of the two-cap count along an affine progression of nonnegative caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical
local notation "Coord" => Fin 4
variable{B:Box Coord}{a b c d e i j k m n p q r s t u v w:ℕ}
def running(a w b u n:ℕ):PairN:=
 plusN (plusN (grouped n 6 (fun i=>sourceN (a-i*b) (w-i*u)))
  (clipped adjOne 2 w (a+1) b u n))
  (plusN (flipN (clipped adjTwo 2 w (2*(a+1)) (2*b) u n))
   (clipped adjThree 6 w (3*(a+1)) (3*b) u n))
theorem amt_running(ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w):
  amt (running a w b u n)= ∑i∈range n,amt (rubric (a-i*b) (w-i*u)):=by
 have hs:=grouped_source (x:=fun i=>a-i*b) (y:=fun i=>w-i*u) (n:=n)
  a (-(b:ℤ)) w (-(u:ℤ))
  (fun i hi=>by rw[Nat.cast_sub (ha i hi)];push_cast;ring)
  (fun i hi=>by rw[Nat.cast_sub (hw i hi)];push_cast;ring)
 have hx:∀i:ℕ,i<n→w-i*u+(a+1+i*u)=(a-i*b+1)+(w+i*b):=by
  intro i hi
  have:=ha i hi
  have:=hw i hi
  omega
 have h₁:=amt_clipped (x:=fun i=>w-i*u) (y:=fun i=>a-i*b+1)
  (a:=w) (b:=a+1) (p:=b) (q:=u) reg_one Dp hx
 have hh (t:ℕ):∀i:ℕ,i<n→w-i*u+(t*(a+1)+i*u)=t*(a-i*b+1)+(w+i*(t*b)):=by
  intro i hi
  have he:=Nat.sub_add_cancel (hw i hi)
  have hf:=congrArg (fun v=>t*v) (Nat.sub_add_cancel (ha i hi))
  linarith only[he,hf]
 have h₂:=amt_clipped (x:=fun i=>w-i*u) (y:=fun i=>2*(a-i*b+1))
  (a:=w) (b:=2*(a+1)) (p:=2*b) (q:=u) reg_two Dp (hh 2)
 have h₃:=amt_clipped (x:=fun i=>w-i*u) (y:=fun i=>3*(a-i*b+1))
  (a:=w) (b:=3*(a+1)) (p:=3*b) (q:=u) reg_three Dp (hh 3)
 simp only[running,rubric,amt_plus,amt_flip,hs,h₁,h₂,h₃,sum_add_distrib,sum_neg_distrib]
end Aster71.Census
end
end
/- AsterTailCount71 -/
section
/-! Tail occupancy at a constant rate of decrease in both caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
def debitI(a w c d:ℕ):PairN:=
 if c≤a∧d≤w then rubric (a-c) (w-d) else (0,0)
theorem debitI_eq(a w c d:ℕ):amt (debitI a w c d)=864*debit a w c d:=by
 unfold debitI debit
 split
 · rw[amt_rubric,count_raw (standardS flat_standard) (standardT flat_standard) Dp]
 simp[amt]
def tailI(a w b u n:ℕ):=
 running (a-b) (w-u) b u (min n (min (a/b) (w/u)))
theorem tailI_eq(hb:0<b)(hu:0<u)(a w n:ℕ):
  amt (tailI a w b u n) =
   864*∑i∈range n,(debit a w ((i+1)*b) ((i+1)*u):ℤ):=by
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
 rw[amt_running ha hw,mul_sum]
 refine Eq.trans ?_ (sum_subset (range_mono (show m≤n from min_le_left ..)) ?_)
 · refine sum_congr rfl fun i hi=> ?_
   obtain⟨_,hg⟩:=(hc i).mp (mem_range.mp hi)
   rw[←debitI_eq,debitI,ite_eq_left hg,Nat.add_mul,Nat.add_mul,one_mul,one_mul]
   rw[show a-(i*b+b)=a-b-i*b by omega,show w-(i*u+u)=w-u-i*u by omega]
 intro i hi hn
 rw[mem_range] at hi hn
 rw[hc] at hn
 rw[debit,ite_eq_right (by tauto)]
 simp
end Aster71.Tests
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterFloorCount71 -/
section
/-! Exact occupancy with a prescribed number of initial rows at the unshifted rate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
/-- Evaluate a long prefix in residue classes, by the same quartic
formula as for the tail. Keep direct addition on short prefixes. -/
def headI(a w b u z:ℕ):PairN:=
 if z≤24 then totalN (fun i=>debitI a w ((i+1)*b) ((i+1)*u)) z
 else tailI a w b u z
theorem headI_eq(hb:0<b)(hu:0<u)(a w z:ℕ):
  amt (headI a w b u z) =
  ∑i∈range z,amt (debitI a w ((i+1)*b) ((i+1)*u)):=by
 unfold headI
 split
 · exact amt_total _ _
 rw[tailI_eq hb hu,mul_sum]
 exact sum_congr rfl (fun _ _=>(debitI_eq ..).symm)
def floorN(a w b u r t z:ℕ):PairN:=
 plusN (headI a w b u z)
  (tailI (a-z*b) (w-z*u) (b+r) (u+t) (a-z))
def occI(a w b u r t z:ℕ):=
 let x:=floorN a w b u r t z
 (x.1-x.2)/864
theorem roomAt_tail(ha:z*b≤a)(hw:z*u≤w)(r t i:ℕ):
  roomAt a w b u r t z (z+i+1) =
   debit (a-z*b) (w-z*u) ((i+1)*(b+r)) ((i+1)*(u+t)):=by
 rw[roomAt,show z+i+1-z=i+1 by omega,
  show(i+1)*r+(z+i+1)*b=z*b+(i+1)*(b+r) by ring,
  show(i+1)*t+(z+i+1)*u=z*u+(i+1)*(u+t) by ring]
 unfold debit
 simp only[show z*b+(i+1)*(b+r)≤a↔(i+1)*(b+r)≤a-z*b by omega,
  show z*u+(i+1)*(u+t)≤w↔(i+1)*(u+t)≤w-z*u by omega,
  Nat.sub_add_eq]
theorem floorN_eq(hb:0<b)(hu:0<u)(ha:z*b≤a)(hw:z*u≤w)(r t:ℕ):
  amt (floorN a w b u r t z)=864*occupancy a w b u r t z a:=by
 have hz:=(Nat.le_mul_of_pos_right z hb).trans ha
 have he:∀f:ℕ→ℕ,∑i∈range a,f i=(∑i∈range z,f i)+
   ∑j∈range (a-z),f (z+j):=fun f=>by
  rw[←sum_range_add,Nat.add_sub_of_le hz]
 rw[floorN,amt_plus,headI_eq hb hu,tailI_eq (by omega) (by omega),occupancy,he]
 simp only[Nat.cast_add,Nat.cast_sum,mul_add,roomAt_tail ha hw]
 congr 1
 rw[mul_sum]
 refine sum_congr rfl fun i hi=> ?_
 rw[mem_range] at hi
 rw[debitI_eq,roomAt,Nat.sub_eq_zero_of_le (show i+1≤z from hi)]
 simp
theorem occI_eq(hb:0<b)(hu:0<u)(ha:z*b≤a)(hw:z*u≤w)(r t:ℕ):
  occI a w b u r t z= occupancy a w b u r t z a:=by
 have he:=floorN_eq hb hu ha hw r t
 unfold amt at he
 unfold occI
 dsimp only
 omega
end Aster71.Tests
end
end
/- AsterPowerCount71 -/
section
/-! Five evaluations suffice for each truncated cubic or quartic cost. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{k:ℕ}
/-- Sum a positive part by telescoping two natural polynomials. The last
argument of each polynomial stays nonnegative, including the zero term. -/
private theorem sum_endpoints(P Q:ℕ→ℕ)(d:ℕ)(hd:0<d)(hk:0<k)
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
def fourthPos(k x:ℕ):=6*x^5+10*k^2*x^3
def fourthNeg(k x:ℕ):=15*k*x^4+k^4*x
def thirdPos(k x:ℕ):=x^4+k^2*x^2
def thirdNeg(k x:ℕ):=2*k*x^3
def powerI(z k n m:ℕ):=
 let x:=z+k
 let y:=x-(n-(n-(z/k+1)))*k
 if m=4∧0<k then
  (fourthPos k x+fourthNeg k y-(fourthNeg k x+fourthPos k y))/(30*k)
 else if m=3∧0<k then
  (thirdPos k x+thirdNeg k y-(thirdNeg k x+thirdPos k y))/(4*k)
 else
  let g:=series (min n (z/k+1)) (fun i=>((z-i*k)^m,0))
  g.1-g.2
theorem powerI_eq(hk:0<k)(hm:m=3∨m=4)(z n:ℕ):
  powerI z k n m= ∑i∈range n,(z-i*k)^m:=by
 dsimp only[powerI]
 have low (i j:ℕ):i-(i-j)=min i j:=by omega
 rw[low]
 rcases hm with rfl|rfl
 · rw[ite_eq_right (by omega),ite_eq_left (And.intro rfl hk)]
   apply sum_endpoints _ _ _ (by omega) hk _ _ _ (by decide)
   intro x
   unfold thirdPos thirdNeg
   ring
 rw[ite_eq_left (And.intro rfl hk)]
 apply sum_endpoints _ _ _ (by omega) hk _ _ _ (by decide)
 intro x
 unfold fourthPos fourthNeg
 ring
theorem powerI_score(hk:0<k)(hm:m=3∨m=4)(z n:ℕ):
  (powerI z k n m:ℚ)=powers z k n m:=by
 rw[powerI_eq hk hm,powers,Nat.cast_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[Nat.cast_pow]
 by_cases h:i*k≤z
 · rw[Nat.cast_sub h,Nat.cast_mul,max_eq_right]
   exact sub_nonneg.mpr (by exact_mod_cast h)
 rw[Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_left]
 exact sub_nonpos.mpr (by exact_mod_cast (show z≤ i*k by omega))
end Aster71.Tests
end
end
/- AsterPowerScale71 -/
section
/-! Clear the denominator of the translated quartic. This covers centers to the left of zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{f q k:ℕ}
theorem cast_pospart(a b:ℕ):
  ((a-b:ℕ):ℚ)=max 0 ((a:ℚ)-b):=by
 by_cases he:b≤a
 · rw[Nat.cast_sub he,max_eq_right (sub_nonneg.mpr (by exact_mod_cast he))]
 rw[Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,
  max_eq_left (sub_nonpos.mpr (by exact_mod_cast (show a≤b by omega)))]
theorem powerI_scale(hk:0<k)(hf:0<f)(z q n:ℕ):
  (powerI (z*f-q) (k*f) n 4:ℚ) =
   powers (z-(q:ℚ)/f) k n 4*(f:ℚ)^4:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 rw[powerI_eq (Nat.mul_pos hk hf) (Or.inr rfl),powers,sum_mul,Nat.cast_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[Nat.cast_pow,←Nat.sub_add_eq,cast_pospart,←mul_pow,max_mul_of_nonneg _ _ hf'.le,
  zero_mul]
 push_cast
 rw[sub_mul,sub_mul,div_mul_cancel₀ _ hf'.ne']
 congr 2
 ring
def normI(h:ℕ):=24*720*h^2
theorem gross_score(hk:0<k)(h z n:ℕ):
  gross h z k n=(powerI z k n 4:ℚ)/normI h:=by
 rw[gross,←powerI_score hk (Or.inr rfl),normI]
 norm_num
theorem gross_shift(hk:0<k)(hf:0<f)(h z q n:ℕ):
  gross h (z-(q:ℚ)/(2*f)) k n =
   (powerI (z*(2*f)-q) (k*(2*f)) n 4:ℚ)/(normI h*(2*f:ℚ)^4):=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 rw[gross,powerI_scale hk (show 0<2*f by omega),normI]
 push_cast
 rw[mul_div_mul_right _ _ (by positivity:(2*(f:ℚ))^4≠0)]
 norm_num
end Aster71.Tests
end
end
/- AsterCostBand71 -/
section
/-! One-unit rounding brackets for the costs and centered costs. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{f q k h:ℕ}
def Step(n:ℕ)(x:ℚ):=(n:ℚ)≤x∧x≤(n:ℚ)+1
theorem band_div(a:ℕ)(hb:0<b):Step (a/b) ((a:ℚ)/b):=by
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
def grossI(h z k n:ℕ):=powerI z k n 4/normI h
def rawI(h z k f q n:ℕ):=
 powerI z k n 4*f/(normI h*q)
def centerI(h z k f q n:ℕ):=
 powerI (z*(2*f)-q) (k*(2*f)) n 4*f/(normI h*(2*f)^4*q)
theorem normI_pos(hh:0<h):0<normI h:=by unfold normI;positivity
theorem grossI_ok(hh:0<h)(hk:0<k)(z n:ℕ):
  Step (grossI h z k n) (gross h z k n):=by
 rw[grossI,gross_score hk]
 exact band_div _ (normI_pos hh)
theorem rawI_ok(hh:0<h)(hk:0<k)(hf:0<f)(hq:0<q)(z n:ℕ):
  Step (rawI h z k f q n) (gross h z k n/((q:ℚ)/f)):=by
 rw[rawI,gross_score hk]
 rw[div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
 have he:=band_div (powerI z k n 4*f) (Nat.mul_pos (normI_pos hh) hq)
 simpa only[Nat.cast_mul] using he
theorem centerI_ok(hh:0<h)(hk:0<k)(hf:0<f)(hq:0<q)(z n:ℕ):
  Step (centerI h z k f q n) (basic h z k ((q:ℚ)/f) n):=by
 rw[centerI,basic,div_div,show(q:ℚ)/(f*2)=(q:ℚ)/(2*f) by ring,
  gross_shift hk hf]
 have hx:=normI_pos hh
 rw[div_div_eq_mul_div,div_mul_eq_mul_div,div_div]
 have he:=band_div (powerI (z*(2*f)-q) (k*(2*f)) n 4*f)
  (show 0<normI h*(2*f)^4*q by positivity)
 simpa only[Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using he
end Aster71.Tests
end
end
/- AsterPay71 -/
section
/-! Reserve the rounded base payment, then spend the residual allowance on singular samples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{A f κ k h:ℕ}{x:ℚ}
def premI(h z k n:ℕ):=
 (z*powerI z k n 3-powerI z k n 4)/(6*720*k*h^2)+1
theorem premI_ok(hh:0<h)(hk:0<k)(z n:ℕ):
  premium h z k n≤premI h z k n:=by
 have he:=(band_div (z*powerI z k n 3-powerI z k n 4)
  (show 0<6*720*k*h^2 by positivity)).2
 rw[premI,Nat.cast_add,Nat.cast_one]
 refine le_trans ?_ he
 rw[premium,←powerI_score hk (Or.inl rfl),←powerI_score hk (Or.inr rfl),
  cast_pospart,Nat.cast_mul]
 simp only[Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 exact div_le_div_of_nonneg_right (le_max_right ..) (by positivity)
def budget:=917167548648773156234
theorem budget_lt:(budget:ℚ)<longSum:=by norm_num[budget,longSum]
def pay(A a κ d f:ℕ):=(budget-A-a-2)*d/(κ*f)
theorem pay_ok(hd:0<d)(hf:0<f)(ha:A+a+2≤budget)
  (hx:Step a x)(κ:ℕ):
  (A:ℚ)+x+κ*pay A a κ d f/((d:ℚ)/f)<longSum:=by
 have hd':(0:ℚ)<d:=by exact_mod_cast hd
 have ht:pay A a κ d f*(κ*f)≤(budget-A-a-2)*d:=Nat.div_mul_le_self ..
 have he:(pay A a κ d f:ℚ)*(κ*f)≤((budget-A-a-2:ℕ):ℚ)*d:=by exact_mod_cast ht
 have ht':(κ:ℚ)*pay A a κ d f/((d:ℚ)/f)≤((budget-A-a-2:ℕ):ℚ):=by
  rw[div_div_eq_mul_div,div_le_iff₀ hd']
  linarith only[he]
 have ha':(A:ℚ)+a+2+((budget-A-a-2:ℕ):ℚ)=(budget:ℚ):=by
  exact_mod_cast (show A+a+2+(budget-A-a-2)=budget by omega)
 linarith only[ha',hx.2,ht',budget_lt]
end Aster71.Tests
end
end
/- AsterCenterCheck71 -/
section
/-! A single integer test covers either excess estimate from the centered quartic. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{A f κ k h p q:ℕ}{x y:ℚ}
def premiumOK(b p t q d:ℕ):=
 p≤t∨p^2*q≤4*b*t*d
instance:Decidable (premiumOK b p t q d):=by unfold premiumOK;infer_instance
theorem premiumOK.sound(ht:premiumOK b p t q d)(hf:0<f)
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
def centeredI(A h k c z d f κ n:ℕ):=
 let g:=k+c
 let q:=c*f+d
 let b:=centerI h z g f q n
 A+b+2≤budget∧premiumOK b (premI h z g n) (pay A b κ d f) q d
instance:Decidable (centeredI A h k c z d f κ n):=by
 unfold centeredI;dsimp only;infer_instance
theorem add_ratio(hf:0<f)(c d:ℕ):
  (((c*f+d:ℕ):ℚ)/f)=c+(d:ℚ)/f:=by
 push_cast
 rw[add_div,mul_div_cancel_right₀ _ (by positivity)]
theorem centeredI.sound(hg:centeredI A h k c z d f κ n)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f)(m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ longSum:=by
 obtain⟨ha,hp⟩:=hg
 have hb:=centerI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (premI_ok hh (show 0<k+c by omega) z n)
  (premium_pos (by positivity) z h n) hb
 rw[add_ratio hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 exact(centered_bound (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m).valid hr (pay_ok hd hf ha hb κ)
end Aster71.Tests
end
end
/- AsterSplitTest71 -/
section
/-! Test a singular multiplicity directly, or pay for the entire tail with one comparison. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{A f κ k h p q e:ℕ}{x y:ℚ}
theorem surcharge(hx:Step u x)(hy:Step v y)
  (he:d*(u+1)≤d*(e*v)+p):
  d*(x-e*y)≤(p:ℚ):=by
 have he':(d:ℚ)*(u+1)≤d*(e*v)+p:=by exact_mod_cast he
 have h₁:=mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg (α:=ℚ) d)
 have h₂:=mul_le_mul_of_nonneg_left hy.1 (show 0≤(d:ℚ)*e by positivity)
 linarith only[he',h₁,h₂]
def insideI(a h k c z d f n t e:ℕ):=
 d*(a+1)≤d*(e*rawI h z (k+e*c) f (c*f+e*d) n)+t*c*e*(e-1)*f
def outsideI(h k c z d f n t e:ℕ):=
 d*(grossI h z (k+c) n+1) ≤
  d*grossI h z (k+e*c) n+t*c*(c*f+d)*e*(e-1)
instance:Decidable (insideI a h k c z d f n t e):=by unfold insideI;infer_instance
instance:Decidable (outsideI h k c z d f n t e):=by unfold outsideI;infer_instance
theorem insideI.sound(hg:insideI (rawI h z (k+c) f (c*f+d) n) h k c z d f n t e)
  (hh:0<h)(hk:0<k)(hd:0<d)(hf:0<f)(he:2≤e):
  (d:ℚ)/f*(gross h z (k+c) n/(c+(d:ℚ)/f)-e*gross h z (k+e*c) n/(c+e*((d:ℚ)/f))) ≤
   (t:ℚ)*c*e*((e:ℚ)-1):=by
 have hi:=surcharge (rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n)
  (rawI_ok hh (show 0<k+e*c by omega) hf (show 0<c*f+e*d by positivity) z n)
  (d:=d) (e:=e) (p:=t*c*e*(e-1)*f) hg
 rw[add_ratio hf,add_ratio hf] at hi
 push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 simpa only[←mul_div_assoc] using hi
theorem outsideI.sound(hg:outsideI h k c z d f n t e)(hh:0<h)
  (hk:0<k)(hf:0<f)(he:2≤e):
  (d:ℚ)/f*(gross h z (k+c) n-gross h z (k+e*c) n) ≤
   (t:ℚ)*c*(c+(d:ℚ)/f)*e*((e:ℚ)-1):=by
 have hg':=hg
 unfold outsideI at hg'
 have hi:=surcharge (grossI_ok hh (show 0<k+c by omega) z n)
  (grossI_ok hh (show 0<k+e*c by omega) z n)
  (d:=d) (e:=1) (p:=t*c*(c*f+d)*e*(e-1)) (by simpa using hg')
 push_cast [Nat.cast_sub (show 1≤e by omega)] at hi
 rw[one_mul] at hi
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 refine hi.trans_eq ?_
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 field_simp
end Aster71.Tests
end
end
/- AsterValidCheck71 -/
section
/-! Integer certificate for a full endpoint, with either centered or split bounds. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{A f κ k h:ℕ}
def splitI(A h k c z d f κ n m l:ℕ):=
 let b:=rawI h z (k+c) f (c*f+d) n
 let t:=pay A b κ d f
 0<c∧2≤ m∧A+b+2≤budget ∧
  check (fun i=>decide (insideI b h k c z d f n t (i+2))) (m-2)=true ∧
  (m≤l→ outsideI h k c z d f n t m)
instance:Decidable (splitI A h k c z d f κ n m l):=by unfold splitI;dsimp only;infer_instance
theorem splitI.sound(hg:splitI A h k c z d f κ n m l)(hh:0<h)
  (hk:0<k)(hd:0<d)(hf:0<f):
  Valid h k c z ((d:ℚ)/f) n l A κ longSum:=by
 obtain⟨hc,hm,ha,hi,ho⟩:=hg
 have hb:=rawI_ok hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 rw[add_ratio hf,Nat.cast_add] at hb
 have hr:0<(d:ℚ)/f:=by positivity
 intro J
 refine(split_bound (by positivity:(0:ℚ)<c) hr (by positivity:(0:ℚ)<h) hm
  (Nat.cast_nonneg (pay A (rawI h z (k+c) f (c*f+d) n) κ d f))
  ?_ ?_).valid hr (pay_ok hd hf ha hb κ)
 · intro e he he'
   obtain⟨i,rfl⟩:∃i,e=i+2:=⟨e-2,by omega⟩
   exact insideI.sound (of_decide_eq_true (checked hi (show i<m-2 by omega))) hh hk hd hf he
 exact fun hm'=>(ho hm').sound hh hk hf hm
def validI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j≤2 then centeredI A h k c z d f κ n else splitI A h k c z d f κ n (j-2) l)
instance:Decidable (validI A h k c z d f κ n l j):=by unfold validI;infer_instance
theorem validI.sound(hg:validI A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ longSum:=by
 obtain⟨hh,hk,hd,hf,he⟩:=hg
 split at he
 · exact centeredI.sound he hh hk hd hf l
 exact splitI.sound he hh hk hd hf
end Aster71.Tests
end
end
/- AsterErrorBound71 -/
section
/-! Clearing the two denominators in the common endpoint error margin. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{f κ p q ε:ℕ}
theorem density_eq(n f:ℕ):density f n=(↑(720*n:ℕ):ℚ)/f:=by
 rw[density,div_mul_eq_mul_div,Nat.cast_mul,Nat.cast_ofNat]
theorem marginI(hf:0<f)(hq:0<q)
  (hh:117717*y*p*(2*(720*n)+κ*f)≤ε^2*f*(q*2*f)):
  117717*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have he:117717*(y:ℚ)*p*(2*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*2*f):=by exact_mod_cast hh
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
 rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
 field_simp
 linarith only[he]
theorem horizontalI(hq:0<q)(hh:144503*20*q≤p*s):
  ((144500+3:ℕ):ℚ)*20≤(p:ℚ)/q*s:=by
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rw[div_mul_eq_mul_div,le_div_iff₀ hq']
 exact_mod_cast hh
theorem verticalI(hq:0<q)(hh:63003*q≤p*v):
  ((63000+3:ℕ):ℚ)≤(p:ℚ)/q*v:=by
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rw[div_mul_eq_mul_div,le_div_iff₀ hq']
 exact_mod_cast hh
end Aster71.Tests
end
end
/- AsterGateCheck71 -/
section
/-! Endpoint test using only natural operations. The occupation and all row payments are evaluated internally. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{f κ p q ε:ℕ}
variable{L₀:ℕ}
def gateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=mv b u s b u
 let c:=mv b u s r t
 let y:=mv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*vRate u≤ s∧40*b≤ s+40∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*vRate u ∧
  117717*y*p*(2*(720*n)+κ*f)≤ε^2*f*(q*2*f) ∧
  validI (occI 144500 63000 b u r t z) (hv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j
instance:Decidable (gateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold gateI;dsimp only;infer_instance
theorem gateI.sound(hg:gateI b u r t z n m L₀ s f κ ε p q j):
  Gate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) longSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←hv_eq hs]
   exact_mod_cast hg'.1
 · rw[←mv_eq hs]
   exact_mod_cast hk
 · rw[←mv_eq hs]
   exact marginI hg'.2.2.2.1 hq he
 rw[←hv_eq hs,←mv_eq hs,←mv_eq hs,←mv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (hv b u s) (mv b u s b u) (mv b u s r t)
   (↑(mv b u s 144503 63003+ε+z*mv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ longSum:=validI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
end Aster71.Tests
end
end
/- AsterWindowTest71 -/
section
/-! Width windows share an error radius and a singular budget. The short-scale test is needed at only the left endpoint. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
structure Window where
 lo:ℕ
 hi:ℕ
 left:ℕ
 right:ℕ
 eps:ℕ
 first:ℕ
 last:ℕ
variable{D:Window}{f:ℕ}
def windowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (mv D.lo u D.left D.lo u) (mv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=vRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤251∧0<D.eps ∧
  gateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  gateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last
instance:Decidable (windowI D u r t z n f):=by
 unfold windowI;dsimp only;infer_instance
theorem windowI.sound(h:windowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  Licensed 144500 63000 b u r t z n f longSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact Licensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl hv
/-- If the initial segment already exhausts a box, later
shifts have no effect on its occupancy. -/
theorem occupancy_unshifted{a w b u z:ℕ}
  (h:¬ (z*b≤a∧z*u≤w))(r t n:ℕ):
  occupancy a w b u r t z n= occupancy a w b u 0 0 0 n:=by
 refine sum_congr rfl fun i _=> ?_
 by_cases h₁:i+1≤z
 · simp[roomAt,Nat.sub_eq_zero_of_le h₁]
 have hb:=Nat.mul_le_mul_right b (le_of_not_ge h₁)
 have hu:=Nat.mul_le_mul_right u (le_of_not_ge h₁)
 have hp:¬ ((i+1-z)*r+(i+1)*b≤a∧(i+1-z)*t+(i+1)*u≤w):=by omega
 have hq:¬ ((i+1)*b≤a∧(i+1)*u≤w):=by omega
 unfold roomAt debit
 rw[if_neg hp]
 simp only[Nat.mul_zero,Nat.zero_add,if_neg hq]
private theorem nhx0(l:ℕ)(hi:l*46292<16116338473829753210):l*46292<16116338473829753210:=hi
def light(l u r t z:ℕ):=
 0<l∧0<u ∧
  (if z*l≤7619∧z*u≤3284 then occI 7619 3284 l u r t z
   else occI 7619 3284 l u 0 0 0)*46292<16116338473829753210
instance:Decidable (light l u r t z):=by unfold light;infer_instance
theorem light.sound(h:light l u r t z)(hl:l≤b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)<shortSum:=by
 obtain⟨hb,hu,hh⟩:=h
 replace hh:=nhx0 _ hh
 refine lt_of_le_of_lt (Nat.cast_le.mpr (occupancy_width hl ..)) ?_
 split at hh
 · rename_i ha
   rw[←occI_eq hb hu ha.1 ha.2,shortSum,lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh
 · rename_i ha
   rw[occupancy_unshifted ha,←occI_eq hb hu (by simp) (by simp),shortSum,
     lt_div_iff₀ (by norm_num)]
   exact_mod_cast hh
theorem fee_mono(h:b≤v)(u:ℕ):fee b u b u≤fee v u v u:=by
 unfold fee mv originRate
 dsimp only
 gcongr
end Aster71.Tests
end
end
/- AsterWindowRows71 -/
section
/-! Coverage of consecutive width windows for one index, in the original field or after conjugation. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{D:Window}{foreign:Bool}{L:List Window}
def prize(W:Trial)(foreign:Bool)(u:ℕ):=W.price (if foreign then 2*u else u)
def testI(W:Trial)(foreign:Bool)(u:ℕ)(D:Window):=
 let n:=prize W foreign u
 if foreign=true∧D.first=0 then Below D.hi u D.hi u n
 else if foreign=false∧(D.hi≤229∨229<D.lo)∧light D.lo u W.r W.t W.z then
  windowI D u W.r W.t W.z n (if D.hi≤229 then tierFee u else 7724500000)
 else windowI D u W.r W.t W.z n (117717^2)
instance:Decidable (testI W foreign u D):=by unfold testI;dsimp only;infer_instance
def allowed(W:Trial)(foreign:Bool)(u b:ℕ):=
 let n:=prize W foreign u
 if foreign then discard b u<n∨Plain b u W.r W.t W.z n
 else Afford b u W.r W.t W.z n
theorem testI.sound(h:testI W foreign u D)
  (hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):allowed W foreign u b:=by
 unfold testI at h
 dsimp only at h
 split at h
 · rename_i hh
   rw[allowed,hh.1]
   left
   exact Below.sound (lt_of_le_of_lt (fee_mono hv u) (by simpa[hh.1] using
    (show fee D.hi u D.hi u<720*prize W foreign u from h)))
 split at h
 · rename_i hh
   rw[hh.1] at h ⊢
   have eq:(b≤229)=(D.hi≤229):=propext (by have:=hh.2.1;omega)
   refine Or.inr ⟨hh.2.2.sound hl,?_⟩
   simp only[eq]
   simpa only[apply_ite (Nat.cast:ℕ→ℚ),Nat.cast_ofNat] using h.sound hu hl hv
 have he:Plain b u W.r W.t W.z (prize W foreign u):=by
  simpa only[Plain,Nat.cast_pow,Nat.cast_ofNat] using h.sound hu hl hv
 cases foreign
 · exact Or.inl he
 exact Or.inr he
def coverI(W:Trial)(foreign:Bool)(u v:ℕ):ℕ→ List Window→Bool
 | l,[]=>decide (v<l)
 | l,D::L=>decide (D.lo≤l∧testI W foreign u D) && coverI W foreign u v (D.hi+1) L
theorem covered(h:coverI W foreign u v l L=true)
  (hu:3≤u)(hl:l≤b)(hv:b≤v):allowed W foreign u b:=by
 induction L generalizing l with
 | nil=>
  have:=of_decide_eq_true (show decide (v<l)=true from h)
  omega
 | cons D L ih=>
  rw[coverI,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases le_or_gt b D.hi with he|he
  · exact h.1.2.sound hu (h.1.1.trans hl) he
  exact ih h.2 he
end Aster71.Tests
end
end
/- AsterWindowScan71 -/
section
/-! Index scans certify the two price obligations for a complete trial. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{a b u v i j m n l r t z s y w d c:ℕ}{W V:Trial}
variable{foreign:Bool}{L M:List (List Window)}
def weightI(foreign:Bool)(u:ℕ):=if foreign then 2*u else u
def upperI(W:Trial)(foreign:Bool):=if foreign then (251-W.r)/2 else 251-W.r
def lowerI(W:Trial)(foreign:Bool)(u:ℕ):=
 if foreign then (u+2)/3 else max ((u+2)/3) (W.limit u+1)
def scanI(W:Trial)(foreign:Bool):ℕ→ List (List Window)→Bool
 | i,[]=>decide (109<weightI foreign i+W.t)
 | i,L::M=>coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
  scanI W foreign (i+1) M
def scanChunk(W:Trial)(foreign:Bool)(stop:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (i=stop)
 | i,L::M=>coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
  scanChunk W foreign stop (i+1) M
theorem scanJoin{j:ℕ}
  (h:scanChunk W foreign j i L=true)(g:scanI W foreign j M=true):
  scanI W foreign i (L++M)=true:=by
 induction L generalizing i with
 | nil=>
  rw[scanChunk,decide_eq_true_eq] at h
  rwa[List.nil_append,h]
 | cons x xs ih=>
  rw[scanChunk,Bool.and_eq_true] at h
  rw[List.cons_append,scanI,Bool.and_eq_true]
  exact⟨h.1,ih h.2⟩
theorem scan_ok(h:scanI W foreign i L=true)
  (hi:i≤u)(hu:3≤u)(hw:weightI foreign u+W.t≤109)
  (hl:lowerI W foreign u≤b)(hv:b≤upperI W foreign):
  allowed W foreign u b:=by
 induction L generalizing i with
 | nil=>
  rw[scanI,decide_eq_true_eq] at h
  unfold weightI at hw h
  split_ifs at hw h<;>omega
 | cons L M ih=>
  rw[scanI,Bool.and_eq_true] at h
  rcases eq_or_lt_of_le hi with rfl|he
  · exact covered h.1 hu hl hv
  exact ih h.2 he
def scans(W:Trial)(L M:List (List Window)):=
 decide (0<W.c) && scanI W false 3 L && scanI W true 3 M
theorem verify_trial(hp:trials.all checkProjection=true)(hw:W∈trials)(h:scans W L M=true):W.Checked:=by
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,complete_projection hp hw,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end Aster71.Tests
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section Arc033
set_option autoImplicit false
/- AsterSurpluses71 -/
section
/-! Truncated columns and both scalar interpolation surpluses. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
theorem trunc_columns(hd:0<d)(a w n:ℕ):
  Contact.columns a w w d n=Contact.columns (min a (n/d)) w w d n:=by
 unfold Contact.columns
 symm
 refine sum_subset ?_ ?_
 · intro x hx
   obtain⟨h₁,h₂⟩:=Contact.entry.mp hx
   exact Contact.entry.mpr ⟨h₁.trans (min_le_left _ _),h₂⟩
 intro x hx he
 obtain⟨h₁,h₂⟩:=Contact.entry.mp hx
 apply Nat.sub_eq_zero_of_le
 by_contra! h
 apply he
 exact Contact.entry.mpr ⟨le_min h₁ ((Nat.le_div_iff_mul_le hd).mpr (by
  rw[mul_comm];exact h.le)),h₂⟩
def columnsFast(a w d n:ℕ):=
 let k:=min a (n/d)
 n*massFast k w-d*degFast k w
theorem columns_fast(hd:0<d)(ha:w≤a)(hw:d*w≤n):
  Contact.columns a w w d n=columnsFast a w d n:=by
 have hh:=(Nat.le_div_iff_mul_le hd).mpr (show w*d≤n by rw[mul_comm];exact hw)
 rw[trunc_columns hd,linear_fast (le_min ha hh)
  (show d*min a (n/d)≤n from (Nat.mul_le_mul_left d (min_le_right _ _)).trans
   (Nat.mul_div_le n d))]
 rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem sources:Contact.TwoSurpluses:=
 ⟨@Aster71.Bevel.Tilt.Mix.towerSmall,@Aster71.Bevel.Tilt.Mix.towerLarge⟩
end Aster71.Biv
end
end
end Arc033
section Arc034
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
-- A run of singleton windows with a common upper endpoint. The lower
-- endpoint and both abscissae depend only on the row and the endpoint.
-- Each 50-bit record holds eps, first and last in 39, 6 and 5 bits.
def arcRows(h:ℕ):ℕ→ℕ→ℕ→ List (List Window)
 | 0,_,_=>[]
 | n+1,i,v=>
  [⟨(i+5)/3,h,66*i+33,40*(h-1),v%549755813888,
   (v/549755813888)%64,(v/35184372088832)%32⟩] ::
  arcRows h n (i+1) (v/1125899906842624)
def arcBlanks(h:ℕ)(xs:List (List Window)):ℕ→ℕ→ List (List Window)
 | 0,_=>xs
 | n+1,i=>[⟨(i+5)/3,h,0,0,0,0,0⟩] :: arcBlanks h xs n (i+1)
def focusOnly:Trial:=⟨2000,0,0,0,List.replicate 107 251⟩
namespace PassfocusOnly
theorem projection_ok:checkProjection focusOnly=true:=by decide+kernel
def home:List (List Window):=List.replicate 107 []
def far:List (List Window):=[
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
theorem coverage:scans focusOnly home far=true:=by decide+kernel
theorem valid:focusOnly.Checked:=by
 have h:=coverage
 let W:=focusOnly
 simp only[scans,Bool.and_eq_true,decide_eq_true_eq] at h
 refine⟨h.1.1,fun _ hu hv=>projection_sound projection_ok hu hv,?_,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   exact scan_ok h.1.2 hu hu ht (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];omega)
 intro b u hu he hb ht
 exact scan_ok h.2 hu hu ht (b:=b)
  (by simp[lowerI];omega) (by simp[upperI];omega)
end PassfocusOnly
def broad:Trial:=⟨2360,0,0,0,[45,42,40,38,36,33,30,35,31,26]⟩
end Aster71.Tests
end
end Arc034
/- AsterFocus71 -/
section
/-! Any factor exceeding the tested per-index cost is active, admits the required chart, and lies within the exceptional width. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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
open Factors
namespace Trial
variable{W:Trial}
 {L:Type} [Field L][Algebra E L][IsGalois E L][IsSepClosed L]
 [CharP L 2130706433][Infinite L]
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
structure Scoped(W:Trial) (v:ℕ):Prop where
 rate:0<W.c
 project:∀u:ℕ,0<u→u+W.t≤109→u≤v →
  2*u-1<2*(W.width-1) ∧
  projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ))<W.price u
 localPrice:∀b u,W.Conditions b u→ W.limit u<b →
  Afford b u W.r W.t W.z (W.price u)
 foreign:∀b u,3≤u→u≤3*b→2*b+W.r≤251→2*u+W.t≤109→2*u≤v →
  discard b u<W.price (2*u)∨Plain b u W.r W.t W.z (W.price (2*u))
namespace Scoped
variable{V:ℕ}
theorem positive(h:Scoped W V)(hu:0<u):0<W.price u:=by
 have:=h.rate
 unfold price
 positivity
theorem full(h:Scoped W V)(g:Concrete k f y)
  (hF:PolyBox k m H)(hm:m≤1100000000)
  (hh:Incidence f y H b u T)(hu:0<u)
  (hb:b+W.r≤251)(hw:u+W.t≤109)(hx:W.price u≤T.card)(hv:u≤V):
  Full f y H b u T:=by
 refine⟨hh,?_,by omega⟩
 by_contra hn
 obtain⟨h₁,h₂⟩:=h.project u hu hw hv
 exact h₂.not_ge ((Nat.cast_le.mpr hx).trans (hh.projected g hF hm hu hn
  (show b≤W.width by unfold width;omega) (Nat.sub_le ..) h₁))
theorem descent(h:W.Scoped V)(g:Setup f y)(hh:Full f y H b u T)
  (hp:Prior D f.labels y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hb:b+W.r≤251)(hw:u+W.t≤109)(hx:W.price u≤T.card)(hv:u≤V):
  Prime (ρ H):=by
 by_contra hn
 obtain⟨P,hP,hp'⟩:=first_factor (L:=L) hh.toTypeCap
 have ht:TypeCap P P.totalDegree (idx P):=⟨hP,rfl,rfl⟩
 obtain⟨hb',hu',Q,hQ,hq,hq'⟩:=paired hh.toTypeCap ht hp' hn
 have hg:=Factors.full hh ht hp' hb'
 have hx':=(W.price_mono hu').trans hx
 rcases h.foreign _ _ hg.low ht.index_le (by omega) (by omega) (by omega) with he|he
 · exact he.not_ge ((Nat.cast_le.mpr hx').trans (two_cost hh g ht hp' hb' hQ hq hq'))
 obtain⟨g'⟩:=setup_lift L g
 have hd' (x) (h₀:x∈T):eval (extended L y x) (ρ D)≠0:=by
  rw[extended,eval_base]
  exact(map_ne_zero_iff _ (algebraMap E L).injective).mpr (hd x h₀)
 exact hx'.not_gt (hg.plain g' (lift_prior hp) hd'
  (accessible hP hg.derivative) (h.positive (by have:=hg.low;omega)) he)
theorem focus(h:W.Scoped V)(g:Concrete k f y)(hh:Incidence f y H b u T)
  (hp:Prior D f.labels y 144500 63000 W.r W.t W.z)
  (hd:∀x∈T,eval (y x) D≠0)
  (hu:0<u)(hb:b+W.r≤251)(hw:u+W.t≤109)
  (hF:PolyBox k m H)(hm:m≤1100000000)
  (hx:W.price u≤T.card)(hv:u≤V):
  Full f y H b u T∧Accessible (Ideal.span {H})∧b≤W.limit u:=by
 have hf:=h.full g hF hm hh hu hb hw hx hv
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 have hL:=h.descent (L:=L) g.toSetup hf hp hd hb hw hx hv
 have ha:=Accessible.of_map hh.prime hL hf.derivative
 refine⟨hf,ha,le_of_not_gt fun hn=> ?_⟩
 exact hx.not_gt (hf.afford g hp hd ha hF hm (h.positive hu)
  (h.localPrice _ _ ⟨hf.low,hh.index_le,hb,hw⟩ hn))
end Scoped
end Trial
end Aster71.Layers
end
end
section TrimTrial
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
variable{b u v i j a r t:ℕ}{W:Trial}
def limitA(W:Trial)(a:ℕ):=if a=0 then 251-W.r else a
def limitU(W:Trial)(v:ℕ):=if v=0 then 109-W.t else v
def flood(W:Trial):Trial:=⟨W.c,W.r,W.t,W.z,List.replicate 107 251⟩
def smallProjection(W:Trial)(v:ℕ):=
 check (fun i=>
  let u:=i+1
  let s:=2*(W.width-1)
  let v:=2*u-1
  decide (v<s∧projectedI W.width u s v (W.price u))) (limitU W v)
theorem small_sound(h:smallProjection W v=true)
  (hu:0<u)(hv:u≤limitU W v):
  2*u-1<2*(W.width-1) ∧
  projectedCost W.width u (↑(2*(W.width-1):ℕ)) (↑(2*u-1:ℕ))<W.price u:=by
 obtain⟨i,rfl⟩:∃i,u=i+1:=⟨u-1,by omega⟩
 have hh:=checked h (show i<limitU W v by omega)
 dsimp only at hh
 exact⟨(of_decide_eq_true hh).1,projected_sound (of_decide_eq_true hh).2⟩
structure Trimmed(W:Trial) (a v:ℕ):Prop where
 globalCheck:(flood W).Scoped (limitU W v)
 charge:∀b u,3≤u→u≤3*b→ b≤limitA W a→u≤limitU W v→ W.limit u<b →
  Afford b u W.r W.t W.z (W.price u)
theorem Trimmed.checked(h:Trimmed W 0 0):W.Checked:=by
 refine⟨h.globalCheck.rate,fun u hu hv=>h.globalCheck.project u hu hv (by simp[limitU];omega),?_,fun b u hu he hb ht=>h.globalCheck.foreign b u hu he hb ht (by simp[limitU];omega)⟩
 rintro b u ⟨hu,hb,hr,ht⟩ hl
 exact h.charge b u hu hb (by simp[limitA];omega) (by simp[limitU];omega) hl
def scanHere(W:Trial)(a v:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (limitU W v< i)
 | i,L::M=>coverI W false i (limitA W a) (lowerI W false i) L &&
  scanHere W a v (i+1) M
theorem scanHere.sound{M:List (List Window)}(h:scanHere W a v i M=true)
  (hi:i≤u)(hu:3≤u)(hb:u≤3*b)(ha:b≤limitA W a)(hv:u≤limitU W v)
  (hl:W.limit u<b):Afford b u W.r W.t W.z (W.price u):=by
 induction M generalizing i with
 | nil=>
  rw[scanHere,decide_eq_true_eq] at h
  omega
 | cons M N ih=>
  rw[scanHere,Bool.and_eq_true] at h
  rcases eq_or_lt_of_le hi with rfl|he
  · exact covered h.1 hu (by simp[lowerI];omega) ha
  exact ih h.2 he
def scanCap(v:ℕ)(W:Trial)(foreign:Bool):ℕ→ List (List Window)→Bool
 | i,[]=>decide (limitU W v<weightI foreign i)
 | i,L::M=>coverI W foreign i (upperI W foreign) (lowerI W foreign i) L &&
  scanCap v W foreign (i+1) M
theorem scanCap_ok{foreign:Bool}{L:List (List Window)}(h:scanCap v W foreign i L=true)
  (hi:i≤u)(hu:3≤u)(hw:weightI foreign u≤limitU W v)
  (hl:lowerI W foreign u≤b)(hv:b≤upperI W foreign):
  allowed W foreign u b:=by
 induction L generalizing i with
 | nil=>
  rw[scanCap,decide_eq_true_eq] at h
  unfold weightI at hw h
  split_ifs at hw h<;>omega
 | cons L M ih=>
  rw[scanCap,Bool.and_eq_true] at h
  rcases eq_or_lt_of_le hi with rfl|he
  · exact covered h.1 hu hl hv
  exact ih h.2 he
def trimTest(W:Trial)(a v:ℕ)(M N:List (List Window)):=
 decide (0<W.c) && smallProjection W v && scanHere W a v 3 M && scanCap v W true 3 N
theorem trimTest.sound{M N:List (List Window)}(h:trimTest W a v M N=true):
  Trimmed W a v:=by
 simp only[trimTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hc,hp⟩,hs⟩,hf⟩:=h
 refine⟨⟨hc,fun _ hu _ hv=>small_sound hp hu hv,?_,?_⟩,?_⟩
 · rintro b u ⟨hu,he,hb,ht⟩ hl
   change b+W.r≤251 at hb
   change u+W.t≤109 at ht
   have hh:u-3<107:=by omega
   simp only[Trial.limit,flood,List.getElem?_replicate,ite_eq_left hh,Option.getD_some] at hl
   omega
 · intro b u hu he hb ht hv
   exact scanCap_ok hf hu hu hv (b:=b)
    (by simp[lowerI];omega) (by simp[upperI];change 2*b+W.r≤251 at hb;omega)
 exact fun _ _ hu=>scanHere.sound hs hu hu
end Aster71.Tests
end
end TrimTrial
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{b u a w m n i j d:ℕ}
 {R S H F G Q:MvPolynomial Coord (Polynomial k)}
 {x:Coord→E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Layers Koala73.Protocol
variable{f:Family}{y:K→ Coord→E}{T S₀:Finset K}
 {W:Trial}{D:MvPolynomial Coord (Polynomial k)}
 [CharP E 2130706433][Infinite E]
open Tests
def priority(b u:ℕ):=211*u+b
def ShortPick(f:Family)(y:K→ Coord→E)(R H:MvPolynomial Coord (Polynomial k)):=
 (∀G,Atom R G→(index G≤12∧G.totalDegree≤broad.limit (index G))→priority H.totalDegree (index H)<priority G.totalDegree (index G) →
  (hits f y G).card≤primary.price (index G)) ∧
 (∀G,Atom R G→G.totalDegree=H.totalDegree→index G=index H →
  (hits f y G).card≤(hits f y H).card)
end Aster71.Raw
end
end
end
section
-- Adapted from Mahmoud514, PR 1028, for the existing 71.19 volume checks at height 132178.
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Mix
open Aster71.Contact Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
theorem entryLargeVolumeA:Tilt.volume 144500 63000 15903 28475 31807 182707 132178 (107381*178286-0)=5824665909745632834254063778:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.largeA
theorem entryLargeVolumeB:Tilt.volume 144500 63000 18369 25880 36738 182707 132178 (107381*178286-0)=6059288307330092564542355368:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.largeB
theorem entryLargeVolumeI:Tilt.volume 144500 63000 15903 25880 31807 182707 132178 (107381*178286-0)=5756952941643588008323136298:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.largeI
theorem entryLargeVolume:volume 144500 63000 cuttowerLarge 182707 132178 (107381*178286-0)=6127001275432137390473282848:=by
 have h:=volumeSplit 144500 63000 cuttowerLarge 182707 132178 (107381*178286-0)
 rw[show cuttowerLarge.z=15903 from rfl,show cuttowerLarge.zBound=18369 from rfl,
  show cuttowerLarge.p=25880 from rfl,show cuttowerLarge.P=28475 from rfl,
  show cuttowerLarge.r=31807 from rfl,show cuttowerLarge.R=36738 from rfl,
  entryLargeVolumeA,entryLargeVolumeB,entryLargeVolumeI] at h
 exact splitSolve h Kq
theorem entryLarge[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144):
  30089771513757580778472736≤finrank k (vault pin msg 107381 144500 63000 63000 132178 (107381*178286)):=
 facetBound (cutFrame:=cuttowerLarge) pin msg hi Dp nez1 entryLargeVolume Kq
theorem entrySmallVolumeA:Tilt.volume 7619 3284 840 1481 1680 9622 132178 (5656*178286-0)=2324682583549319058226:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.smallA
theorem entrySmallVolumeB:Tilt.volume 7619 3284 955 1320 1910 9622 132178 (5656*178286-0)=2386104255534752828470:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.smallB
theorem entrySmallVolumeI:Tilt.volume 7619 3284 840 1320 1680 9622 132178 (5656*178286-0)=2285927638224099151926:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.smallI
theorem entrySmallVolume:volume 7619 3284 cuttowerSmall 9622 132178 (5656*178286-0)=2424859200859972734770:=by
 have h:=volumeSplit 7619 3284 cuttowerSmall 9622 132178 (5656*178286-0)
 rw[show cuttowerSmall.z=840 from rfl,show cuttowerSmall.zBound=955 from rfl,
  show cuttowerSmall.p=1320 from rfl,show cuttowerSmall.P=1481 from rfl,
  show cuttowerSmall.r=1680 from rfl,show cuttowerSmall.R=1910 from rfl,
  entrySmallVolumeA,entrySmallVolumeB,entrySmallVolumeI] at h
 exact splitSolve h Kq
theorem entrySmall[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144):
  11227362655419141938≤finrank k (vault pin msg 5656 7619 3284 3284 132178 (5656*178286)):=
 facetBound (cutFrame:=cuttowerSmall) pin msg hi Dp nez2 entrySmallVolume Kq
end Aster71.Bevel.Tilt.Mix
end
noncomputable section
namespace Aster71.Contact.Entry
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
def heightAt(m j:ℕ):=m*178286-46108*j
def tier(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(m a w j:ℕ):=
 strata E (grid ρ) (word ρ fam) m a w 132178 (heightAt m j)
theorem short_row(hf:F∈physical k 7619 3284 3284 132178 n)
  (hn:n≤5656*178286):ShortEq k (toE F):=by
 refine⟨F,10903,5656*178286+50*7619,⟨?_,?_⟩,by decide,rfl⟩
 · intro x hx
   obtain⟨he,ht⟩:=phys_mem.mp hf x hx
   have hd:=(entry.mp he).1
   omega
 intro x hx
 obtain⟨hd,hw,_⟩:=entry.mp (phys_mem.mp hf x hx).1
 exact Nat.add_le_add hd hw
variable[CharP k 2130706433]
theorem vault_order(hf:F∈vault (grid ρ) (word ρ fam) m a w w 132178 (heightAt m j))
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132178)
  (hz:z∈fam.labels):toE F∈thick (fieldJet E ρ fam z) (j+1):=by
 by_cases hh:0<heightAt m j
 · obtain⟨hp,ha⟩:=mem_vault.mp hf
   have ht:=((physical_iff hh).mp hp).2
   exact sample_order (g:=46108) hz (hdeg hz) Dp (Nat.lt_sub_iff_add_lt.mp ht) ha
 rw[Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
 rw[hf,map_zero]
 exact zero_mem _
theorem tier_stage(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132178)(m a w j:ℕ):
  Stage fam.labels (fieldJet E ρ fam) a w (j+1) (tier E ρ fam m a w j):=by
 refine⟨strata_cap,?_⟩
 intro R hR z hz
 have hs:tier E ρ fam m a w j≤(thick (fieldJet E ρ fam z) (j+1)).restrictScalars E:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨F,hF,rfl⟩
  exact vault_order hF hdeg hz
 exact hs hR
theorem tier_short(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132178)(j:ℕ):
  tier E ρ fam 5656 7619 3284 j ≤
   Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F}:=by
 apply Submodule.span_mono
 rintro _ ⟨F,hF,rfl⟩
 exact⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
  Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
  short_row (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz=>vault_order hF hdeg hz⟩
theorem tier_bill(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132178)(m a w:ℕ):
  finrank k (vault (grid ρ) (word ρ fam) m a w w 132178 (m*178286)) ≤
   46108*∑j∈range a,finrank E (tier E ρ fam m a w j):=by
 apply tally (fun n=>finrank k (vault (grid ρ) (word ρ fam) m a w w 132178 n))
  (fun j=>finrank E (tier E ρ fam m a w j)) (m*178286) 46108 a
 · rw[vault_zero,finrank_bot]
 · exact fun j i hi=>strata_step hi
 obtain⟨z,hz,_⟩:=fam.pair
 rw[(tier_stage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
def longSum:ℚ:=30089771513757580778472736/46108
def shortSum:ℚ:=11227362655419141938/46108
structure TwoSurpluses:Prop where
 one:∀{K₀ I:Type} [Field K₀] [Fintype I] (pin msg:I→K₀),
  Fintype.card I=262144 →
   11227362655419141938≤finrank K₀ (vault pin msg 5656 7619 3284 3284 132178 (5656*178286))
 two:∀{K₀ I:Type} [Field K₀] [Fintype I] (pin msg:I→K₀),
  Fintype.card I=262144 →
   30089771513757580778472736≤finrank K₀ (vault pin msg 107381 144500 63000 63000 132178 (107381*178286))
variable[CharP E 2130706433][Infinite E]
def long_supply(h:TwoSurpluses)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132178):
  Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _=>True) longSum where
 spaces:=tier E ρ fam 107381 144500 63000
 proper:=fun j _=>tier_stage ρ fam hdeg 107381 144500 63000 j
 rows:=fun _ _ _ _=>Submodule.subset_span trivial
 lower:=by
  have hr:=(h.two (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (tier_bill (E:=E) ρ fam hdeg 107381 144500 63000)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46108)
  unfold longSum
  rw[mul_div_cancel₀ _ (by decide:(46108:ℚ)≠0)]
  exact_mod_cast hr
def short_supply(h:TwoSurpluses)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132178):
  Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
   (brief k fam.labels (fieldJet E ρ fam) 7619) shortSum where
 spaces:=tier E ρ fam 5656 7619 3284
 proper:=fun j _=>tier_stage ρ fam hdeg 5656 7619 3284 j
 rows:=fun j _=>tier_short ρ fam hdeg j
 lower:=by
  have hr:=(h.one (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (tier_bill (E:=E) ρ fam hdeg 5656 7619 3284)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46108)
  unfold shortSum
  rw[mul_div_cancel₀ _ (by decide:(46108:ℚ)≠0)]
  exact_mod_cast hr
theorem verified:TwoSurpluses where
 one:=Bevel.Tilt.Mix.entrySmall
 two:=Bevel.Tilt.Mix.entryLarge
end Aster71.Contact.Entry
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
namespace Family
variable(f:Family){z y:K}
theorem midFits(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤132178)(hz:z∈f.labels):
  Fit 132178 216036 (f.g z*f.missLoc z) (f.missLoc z):=by
 have h:=f.miss_degree hz
 refine⟨natDegree_mul_le.trans ?_, .inr (by omega)⟩
 have:=hdeg hz
 omega
structure MidBasis extends Duo P1.node f.r univ 132178 where
 d:ℕ
 leftSize:a+d=197161
 rightSize:b=197161+d
 range:d≤18875
 capDegree:∀{z},z∈f.labels→(f.g z).natDegree≤132178
theorem midBasis(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤132178):Nonempty f.MidBasis:=by
 obtain⟨b,hle⟩:=Duo.ordered P1.node f.r univ 132178
 obtain⟨z,hz,y,hy,hne⟩:=f.pair
 have bound:=b.bound P1.node.injective (f.fits_matches z) (f.midFits hdeg hz)
  (f.fits_matches y) (f.midFits hdeg hy) (f.independent hz hy hne)
 have ht:=b.sum
 rw[card_univ,IRSProfile.card_index] at ht
 exact⟨⟨b,b.b-197161,by omega,by omega,by omega,hdeg⟩⟩
end Family
end Aster71
section
namespace Aster71
structure MidRate where
 lo:ℕ
 hi:ℕ
 x:ℕ
 c:ℕ
 surface:ℕ
 graph:ℕ
 alpha:ℕ
 beta:ℕ
 cross:ℕ
namespace MidRate
def wt(r:MidRate)(d:ℕ):=r.x*r.x+2*r.x-d*d
def Good(r:MidRate):Prop:=
  r.lo≤r.hi∧r.hi≤18875 ∧
  31008≤r.x∧r.x≤37207 ∧
  95000≤r.c∧r.c+2≤118023 ∧
  49584≤r.surface∧64000≤r.graph∧r.c≤r.cross ∧
  18875<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<64983 ∧
  r.alpha+r.beta+2=r.c ∧
  r.alpha*r.alpha+2*r.alpha+10≤r.c*(r.alpha-18875)+r.lo*r.lo ∧
  r.beta*r.beta+2*r.beta+10≤r.c*(r.beta-18875)+r.lo*r.lo ∧
  64981+r.hi≤r.cross∧r.cross≤262144 ∧
  (r.cross=262144∨(r.hi≤13500∧r.cross=178286+(64981+r.hi))) ∧
  (r.alpha+r.hi+2)*r.cross≤r.c*(64981+r.hi) ∧
  r.wt r.lo<r.surface*(r.x-18875) ∧
  r.wt r.lo+1600010≤r.graph*(r.x-18875) ∧
  (r.c+1)*r.surface+118023<7766500000 ∧
  (r.c+1)*r.graph*r.graph≤573750000000000 ∧
  (r.x+r.hi+2)*1000000+r.wt r.lo≤51000000000 ∧
  r.wt r.lo+21000000≤(r.x-18875)*(r.surface+1240) ∧
  (r.c+1)*(r.surface+1240)≤89000^2∧r.surface≤75521 ∧
  79000*r.surface+(r.c+1)*1380≤6099600000 ∧
  77000*r.surface+(r.c+1)*1510≤77000*75521+1510*100000
instance (r:MidRate):Decidable r.Good:=by unfold Good;infer_instance
def chain:ℕ→ List MidRate→Bool
 | l,[]=>decide (18875<l)
 | l,r :: rs=>decide (r.lo=l∧r.Good) && chain (r.hi+1) rs
theorem from_chain{d l:ℕ}{rs:List MidRate}
  (h:chain l rs=true)(h₁:l≤d)(h₂:d≤18875):
  ∃r:MidRate,r.Good∧r.lo≤d∧d≤r.hi:=by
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
private def table:List MidRate:=[
 ⟨0,159,37207,96695,75521,75608,25714,70979,243426⟩,
 ⟨160,227,37207,96807,75519,75607,25696,71109,243494⟩,
 ⟨228,262,37207,96866,75518,75605,25687,71177,243529⟩,
 ⟨263,296,37207,96923,75517,75604,25678,71243,243563⟩,
 ⟨297,330,37207,96979,75516,75603,25669,71308,243597⟩,
 ⟨331,365,37207,97038,75515,75602,25660,71376,243632⟩,
 ⟨366,434,37207,97153,75513,75601,25642,71509,243701⟩,
 ⟨435,536,37207,97325,75510,75598,25616,71707,243803⟩,
 ⟨537,706,37207,97610,75505,75592,25572,72036,243973⟩,
 ⟨707,1113,37207,98298,75493,75581,25470,72826,244380⟩,
 ⟨1114,2423,37207,100545,75453,75540,25159,75384,245690⟩,
 ⟨2424,2935,37207,101220,75200,75287,24985,76233,246202⟩,
 ⟨2936,3237,37207,101622,75050,75138,24884,76736,246504⟩,
 ⟨3238,3442,37207,101900,74949,75036,24817,77081,246709⟩,
 ⟨3443,3594,37207,102105,74874,74961,24767,77336,246861⟩,
 ⟨3595,3710,37207,102263,74816,74903,24730,77531,246977⟩,
 ⟨3711,3802,37207,102387,74769,74857,24700,77685,247069⟩,
 ⟨3803,3879,37207,102491,74732,74819,24675,77814,247146⟩,
 ⟨3880,3943,37207,102580,74699,74787,24655,77923,247210⟩,
 ⟨3944,3999,37207,102656,74672,74759,24637,78017,247266⟩,
 ⟨4000,4048,37207,102723,74648,74735,24621,78100,247315⟩,
 ⟨4049,4090,37207,102781,74626,74714,24608,78171,247357⟩,
 ⟨4091,4128,37207,102833,74608,74695,24596,78235,247395⟩,
 ⟨4129,4162,37207,102879,74591,74678,24585,78292,247429⟩,
 ⟨4163,4193,37207,102921,74575,74663,24575,78344,247460⟩,
 ⟨4194,4222,37207,102961,74561,74648,24566,78393,247489⟩,
 ⟨4223,4248,37207,102998,74548,74635,24558,78438,247515⟩,
 ⟨4249,4273,37207,103032,74536,74623,24550,78480,247540⟩,
 ⟨4274,4296,37207,103064,74524,74611,24543,78519,247563⟩,
 ⟨4297,4317,37207,103092,74513,74601,24536,78554,247584⟩,
 ⟨4318,4336,37207,103118,74504,74591,24530,78586,247603⟩,
 ⟨4337,4355,37207,103145,74495,74582,24524,78619,247622⟩,
 ⟨4356,4372,37207,103169,74486,74573,24519,78648,247639⟩,
 ⟨4373,4388,37207,103191,74477,74565,24514,78675,247655⟩,
 ⟨4389,4404,37207,103213,74470,74557,24509,78702,247671⟩,
 ⟨4405,4420,37207,103235,74462,74549,24504,78729,247687⟩,
 ⟨4421,4435,37207,103255,74454,74542,24499,78754,247702⟩,
 ⟨4436,4450,37207,103278,74447,74534,24495,78781,247717⟩,
 ⟨4451,4464,37207,103295,74440,74527,24490,78803,247731⟩,
 ⟨4465,4478,37207,103316,74433,74520,24486,78828,247745⟩,
 ⟨4479,4490,37207,103332,74426,74514,24482,78848,247757⟩,
 ⟨4491,4503,37207,103350,74420,74508,24478,78870,247770⟩,
 ⟨4504,4516,37205,103368,74414,74501,24474,78892,247783⟩,
 ⟨4517,4529,37202,103386,74408,74495,24470,78914,247796⟩,
 ⟨4530,4541,37199,103402,74401,74489,24466,78934,247808⟩,
 ⟨4542,4552,37196,103419,74395,74483,24463,78954,247819⟩,
 ⟨4553,4564,37193,103434,74390,74477,24459,78973,247831⟩,
 ⟨4565,4577,37190,103452,74384,74471,24455,78995,247844⟩,
 ⟨4578,4589,37187,103469,74377,74465,24451,79016,247856⟩,
 ⟨4590,4600,37184,103485,74371,74459,24448,79035,247867⟩,
 ⟨4601,4613,37181,103503,74366,74453,24444,79057,247880⟩,
 ⟨4614,4625,37178,103519,74359,74447,24440,79077,247892⟩,
 ⟨4626,4636,37175,103535,74353,74441,24437,79096,247903⟩,
 ⟨4637,4649,37172,103553,74348,74435,24433,79118,247916⟩,
 ⟨4650,4661,37169,103569,74341,74429,24429,79138,247928⟩,
 ⟨4662,4674,37166,103587,74335,74422,24425,79160,247941⟩,
 ⟨4675,4687,37162,103605,74328,74416,24421,79182,247954⟩,
 ⟨4688,4700,37159,103623,74322,74409,24417,79204,247967⟩,
 ⟨4701,4713,37156,103642,74315,74403,24413,79227,247980⟩,
 ⟨4714,4726,37152,103660,74308,74396,24409,79249,247993⟩,
 ⟨4727,4740,37149,103680,74302,74389,24405,79273,248007⟩,
 ⟨4741,4755,37145,103700,74294,74382,24400,79298,248022⟩,
 ⟨4756,4771,37142,103722,74287,74374,24395,79325,248038⟩,
 ⟨4772,4787,37137,103745,74278,74366,24390,79353,248054⟩,
 ⟨4788,4804,37133,103768,74270,74357,24385,79381,248071⟩,
 ⟨4805,4821,37129,103793,74261,74349,24380,79411,248088⟩,
 ⟨4822,4839,37124,103817,74252,74340,24374,79441,248106⟩,
 ⟨4840,4859,37119,103846,74242,74330,24368,79476,248126⟩,
 ⟨4860,4880,37114,103875,74232,74319,24362,79511,248147⟩,
 ⟨4881,4902,37109,103905,74221,74308,24355,79548,248169⟩,
 ⟨4903,4926,37103,103940,74209,74296,24348,79590,248193⟩,
 ⟨4927,4951,37096,103974,74196,74284,24340,79632,248218⟩,
 ⟨4952,4978,37089,104012,74182,74270,24332,79678,248245⟩,
 ⟨4979,5008,37082,104055,74167,74255,24323,79730,248275⟩,
 ⟨5009,5040,37074,104099,74151,74239,24313,79784,248307⟩,
 ⟨5041,5077,37065,104151,74133,74221,24302,79847,248344⟩,
 ⟨5078,5116,37055,104205,74113,74201,24290,79913,248383⟩,
 ⟨5117,5160,37044,104268,74091,74179,24277,79989,248427⟩,
 ⟨5161,5210,37031,104339,74066,74154,24262,80075,248477⟩,
 ⟨5211,5266,37017,104417,74037,74126,24245,80170,248533⟩,
 ⟨5267,5331,37001,104511,74005,74093,24226,80283,248598⟩,
 ⟨5332,5407,36982,104618,73967,74055,24203,80413,248674⟩,
 ⟨5408,5496,36959,104744,73922,74010,24177,80565,248763⟩,
 ⟨5497,5602,36932,104896,73868,73957,24146,80748,248869⟩,
 ⟨5603,5731,36900,105080,73803,73892,24108,80970,248998⟩,
 ⟨5732,5892,36859,105309,73722,73811,24061,81246,249159⟩,
 ⟨5893,6037,36807,105493,73618,73707,24012,81479,249304⟩,
 ⟨6038,6154,36759,105631,73521,73610,23970,81659,249421⟩,
 ⟨6155,6252,36719,105748,73441,73531,23935,81811,249519⟩,
 ⟨6253,6335,36685,105846,73373,73463,23905,81939,249602⟩,
 ⟨6336,6406,36655,105931,73314,73404,23880,82049,249673⟩,
 ⟨6407,6467,36630,106003,73263,73353,23858,82143,249734⟩,
 ⟨6468,6521,36608,106068,73219,73309,23839,82227,249788⟩,
 ⟨6522,6569,36588,106126,73179,73270,23822,82302,249836⟩,
 ⟨6570,6612,36570,106178,73144,73234,23807,82369,249879⟩,
 ⟨6613,6649,36554,106223,73112,73202,23794,82427,249916⟩,
 ⟨6650,6683,36540,106263,73084,73175,23782,82479,249950⟩,
 ⟨6684,6715,36527,106303,73058,73149,23771,82530,249982⟩,
 ⟨6716,6744,36515,106338,73034,73125,23761,82575,250011⟩,
 ⟨6745,6770,36504,106370,73012,73103,23752,82616,250037⟩,
 ⟨6771,6795,36494,106399,72992,73083,23743,82654,250062⟩,
 ⟨6796,6818,36485,106427,72973,73064,23735,82690,250085⟩,
 ⟨6819,6838,36476,106452,72955,73046,23728,82722,250105⟩,
 ⟨6839,6857,36468,106473,72940,73030,23721,82750,250124⟩,
 ⟨6858,6875,36461,106496,72925,73016,23715,82779,250142⟩,
 ⟨6876,6892,36454,106516,72911,73002,23709,82805,250159⟩,
 ⟨6893,6908,36447,106538,72897,72988,23704,82832,250175⟩,
 ⟨6909,6923,36441,106554,72885,72976,23698,82854,250190⟩,
 ⟨6924,6938,36435,106572,72873,72964,23693,82877,250205⟩,
 ⟨6939,6951,36429,106590,72861,72952,23689,82899,250218⟩,
 ⟨6952,6964,36424,106604,72851,72942,23684,82918,250231⟩,
 ⟨6965,6976,36419,106619,72841,72932,23680,82937,250243⟩,
 ⟨6977,6988,36414,106634,72831,72922,23676,82956,250255⟩,
 ⟨6989,7000,36409,106649,72821,72913,23672,82975,250267⟩,
 ⟨7001,7011,36404,106662,72812,72903,23668,82992,250278⟩,
 ⟨7012,7022,36400,106675,72803,72894,23664,83009,250289⟩,
 ⟨7023,7031,36395,106686,72794,72886,23661,83023,250298⟩,
 ⟨7032,7040,36392,106698,72787,72878,23658,83038,250307⟩,
 ⟨7041,7049,36388,106709,72780,72871,23655,83052,250316⟩,
 ⟨7050,7057,36385,106718,72773,72864,23652,83064,250324⟩,
 ⟨7058,7066,36381,106729,72766,72857,23649,83078,250333⟩,
 ⟨7067,7075,36378,106740,72759,72850,23646,83092,250342⟩,
 ⟨7076,7083,36374,106749,72752,72843,23643,83104,250350⟩,
 ⟨7084,7090,36371,106759,72745,72837,23641,83116,250357⟩,
 ⟨7091,7098,36368,106768,72739,72831,23638,83128,250365⟩,
 ⟨7099,7105,36365,106778,72733,72824,23636,83140,250372⟩,
 ⟨7106,7113,36362,106787,72727,72819,23633,83152,250380⟩,
 ⟨7114,7119,36359,106795,72721,72812,23631,83162,250386⟩,
 ⟨7120,7125,36356,106802,72716,72807,23629,83171,250392⟩,
 ⟨7126,7131,36354,106810,72711,72802,23627,83181,250398⟩,
 ⟨7132,7136,36351,106815,72706,72798,23625,83188,250403⟩,
 ⟨7137,7142,36349,106823,72702,72794,23623,83198,250409⟩,
 ⟨7143,7148,36347,106830,72697,72789,23621,83207,250415⟩,
 ⟨7149,7154,36344,106838,72692,72784,23619,83217,250421⟩,
 ⟨7155,7160,36342,106845,72687,72779,23617,83226,250427⟩,
 ⟨7161,7166,36339,106853,72682,72774,23615,83236,250433⟩,
 ⟨7167,7172,36337,106860,72677,72769,23613,83245,250439⟩,
 ⟨7173,7177,36334,106866,72672,72764,23611,83253,250444⟩,
 ⟨7178,7183,36332,106873,72668,72760,23609,83262,250450⟩,
 ⟨7184,7189,36330,106881,72663,72755,23607,83272,250456⟩,
 ⟨7190,7194,36328,106886,72659,72750,23605,83279,250461⟩,
 ⟨7195,7200,36325,106893,72654,72746,23603,83288,250467⟩,
 ⟨7201,7206,36323,106901,72649,72741,23601,83298,250473⟩,
 ⟨7207,7212,36320,106909,72644,72736,23599,83308,250479⟩,
 ⟨7213,7217,36318,106914,72640,72731,23597,83315,250484⟩,
 ⟨7218,7223,36316,106922,72635,72727,23595,83325,250490⟩,
 ⟨7224,7229,36313,106929,72630,72722,23593,83334,250496⟩,
 ⟨7230,7235,36311,106936,72625,72717,23591,83343,250502⟩,
 ⟨7236,7241,36308,106944,72620,72712,23589,83353,250508⟩,
 ⟨7242,7247,36306,106951,72615,72707,23587,83362,250514⟩,
 ⟨7248,7253,36303,106959,72610,72702,23585,83372,250520⟩,
 ⟨7254,7258,36301,106964,72605,72697,23583,83379,250525⟩,
 ⟨7259,7262,36299,106970,72601,72693,23582,83386,250529⟩,
 ⟨7263,7267,36297,106975,72598,72690,23580,83393,250534⟩,
 ⟨7268,7271,36295,106982,72594,72686,23579,83401,250538⟩,
 ⟨7272,7276,36293,106987,72590,72682,23577,83408,250543⟩,
 ⟨7277,7280,36291,106993,72586,72678,23576,83415,250547⟩,
 ⟨7281,7285,36290,106998,72583,72675,23574,83422,250552⟩,
 ⟨7286,7289,36288,107004,72579,72671,23573,83429,250556⟩,
 ⟨7290,7294,36286,107009,72575,72667,23571,83436,250561⟩,
 ⟨7295,7299,36284,107015,72571,72663,23569,83444,250566⟩,
 ⟨7300,7303,36282,107021,72567,72659,23568,83451,250570⟩,
 ⟨7304,7308,36280,107026,72564,72656,23566,83458,250575⟩,
 ⟨7309,7312,36278,107032,72560,72651,23565,83465,250579⟩,
 ⟨7313,7317,36276,107037,72556,72648,23563,83472,250584⟩,
 ⟨7318,7321,36274,107043,72552,72644,23562,83479,250588⟩,
 ⟨7322,7326,36273,107048,72549,72641,23560,83486,250593⟩,
 ⟨7327,7332,36270,107056,72544,72636,23558,83496,250599⟩,
 ⟨7333,7337,36268,107063,72539,72631,23556,83505,250604⟩,
 ⟨7338,7341,36266,107067,72535,72627,23555,83510,250608⟩,
 ⟨7342,7346,36264,107073,72532,72624,23553,83518,250613⟩,
 ⟨7347,7351,36262,107081,72527,72620,23552,83527,250618⟩,
 ⟨7352,7356,36260,107086,72523,72615,23550,83534,250623⟩,
 ⟨7357,7361,36258,107091,72519,72611,23548,83541,250628⟩,
 ⟨7362,7365,36256,107097,72515,72607,23547,83548,250632⟩,
 ⟨7366,7371,36254,107105,72511,72603,23545,83558,250638⟩,
 ⟨7372,7376,36251,107110,72506,72598,23543,83565,250643⟩,
 ⟨7377,7382,36249,107118,72502,72594,23541,83575,250649⟩,
 ⟨7383,7388,36247,107125,72497,72589,23539,83584,250655⟩,
 ⟨7389,7394,36244,107133,72492,72584,23537,83594,250661⟩,
 ⟨7395,7400,36242,107140,72487,72579,23535,83603,250667⟩,
 ⟨7401,7406,36239,107148,72482,72574,23533,83613,250673⟩,
 ⟨7407,7412,36237,107155,72477,72569,23531,83622,250679⟩,
 ⟨7413,7418,36234,107163,72471,72564,23529,83632,250685⟩,
 ⟨7419,7424,36231,107170,72466,72558,23527,83641,250691⟩,
 ⟨7425,7430,36229,107178,72461,72553,23525,83651,250697⟩,
 ⟨7431,7436,36226,107185,72456,72548,23523,83660,250703⟩,
 ⟨7437,7442,36224,107193,72451,72543,23521,83670,250709⟩,
 ⟨7443,7448,36221,107201,72446,72538,23519,83680,250715⟩,
 ⟨7449,7454,36219,107208,72441,72533,23517,83689,250721⟩,
 ⟨7455,7462,36216,107217,72435,72528,23514,83701,250729⟩,
 ⟨7463,7468,36213,107225,72429,72521,23512,83711,250735⟩,
 ⟨7469,7475,36210,107234,72423,72516,23510,83722,250742⟩,
 ⟨7476,7483,36207,107243,72417,72510,23507,83734,250750⟩,
 ⟨7484,7491,36203,107254,72410,72503,23504,83748,250758⟩,
 ⟨7492,7498,36200,107262,72404,72496,23502,83758,250765⟩,
 ⟨7499,7507,36197,107273,72397,72490,23499,83772,250774⟩,
 ⟨7508,7515,36193,107282,72390,72482,23496,83784,250782⟩,
 ⟨7516,7524,36190,107294,72383,72475,23493,83799,250791⟩,
 ⟨7525,7533,36186,107305,72375,72467,23490,83813,250800⟩,
 ⟨7534,7542,36182,107316,72367,72460,23487,83827,250809⟩,
 ⟨7543,7552,36178,107330,72359,72452,23484,83844,250819⟩,
 ⟨7553,7563,36174,107342,72351,72443,23480,83860,250830⟩,
 ⟨7564,7573,36169,107356,72341,72433,23477,83877,250840⟩,
 ⟨7574,7584,36164,107369,72332,72425,23473,83894,250851⟩,
 ⟨7585,7596,36159,107384,72322,72415,23469,83913,250863⟩,
 ⟨7597,7608,36154,107399,72312,72405,23465,83932,250875⟩,
 ⟨7609,7621,36149,107416,72301,72394,23461,83953,250888⟩,
 ⟨7622,7634,36143,107430,72290,72383,23456,83972,250901⟩,
 ⟨7635,7648,36137,107450,72278,72371,23452,83996,250915⟩,
 ⟨7649,7662,36131,107466,72266,72359,23447,84017,250929⟩,
 ⟨7663,7677,36125,107485,72254,72346,23442,84041,250944⟩,
 ⟨7678,7693,36118,107506,72240,72333,23437,84067,250960⟩,
 ⟨7694,7710,36111,107527,72226,72319,23431,84094,250977⟩,
 ⟨7711,7728,36104,107549,72211,72304,23425,84122,250995⟩,
 ⟨7729,7747,36096,107574,72195,72288,23419,84153,251014⟩,
 ⟨7748,7767,36087,107598,72178,72271,23412,84184,251034⟩,
 ⟨7768,7789,36078,107626,72160,72253,23405,84219,251056⟩,
 ⟨7790,7813,36068,107656,72140,72233,23397,84257,251080⟩,
 ⟨7814,7839,36057,107688,72118,72211,23388,84298,251106⟩,
 ⟨7840,7867,36045,107724,72094,72187,23379,84343,251134⟩,
 ⟨7868,7897,36033,107761,72069,72162,23369,84390,251164⟩,
 ⟨7898,7930,36019,107803,72041,72134,23358,84443,251197⟩,
 ⟨7931,7967,36003,107850,72010,72104,23346,84502,251234⟩,
 ⟨7968,8007,35986,107901,71976,72070,23333,84566,251274⟩,
 ⟨8008,8051,35968,107956,71939,72032,23318,84636,251318⟩,
 ⟨8052,8101,35947,108019,71897,71991,23302,84715,251368⟩,
 ⟨8102,8156,35923,108089,71850,71944,23284,84803,251423⟩,
 ⟨8157,8218,35897,108168,71798,71892,23264,84902,251485⟩,
 ⟨8219,8289,35867,108259,71738,71832,23241,85016,251556⟩,
 ⟨8290,8370,35833,108362,71669,71763,23215,85145,251637⟩,
 ⟨8371,8463,35793,108481,71590,71684,23185,85294,251730⟩,
 ⟨8464,8571,35746,108618,71501,71591,23150,85466,251838⟩,
 ⟨8572,8695,35692,108776,71396,71482,23110,85664,251962⟩,
 ⟨8696,8842,35628,108964,71273,71355,23063,85899,252109⟩,
 ⟨8843,9018,35551,109190,71125,71201,23007,86181,252285⟩,
 ⟨9019,9233,35456,109470,70943,71013,22940,86528,252500⟩,
 ⟨9234,9505,35338,109826,70714,70776,22856,86968,252772⟩,
 ⟨9506,9858,35182,110290,70416,70466,22748,87540,253125⟩,
 ⟨9859,10335,34971,110929,70011,70045,22607,88320,253602⟩,
 ⟨10336,11017,34669,111855,69431,69443,22411,89442,254284⟩,
 ⟨11018,12068,34201,113317,68536,68510,22124,91191,255335⟩,
 ⟨12069,13500,33388,115168,66987,66890,21699,93467,256767⟩,
 ⟨13501,14821,32066,118021,64488,64258,21105,96914,262144⟩,
 ⟨14822,15712,31008,118021,61636,64000,20615,97404,262144⟩,
 ⟨15713,16354,31008,118021,59393,64000,20262,97757,262144⟩,
 ⟨16355,16834,31008,118021,57697,64000,19998,98021,262144⟩,
 ⟨16835,17205,31008,118020,56384,64000,19794,98224,262144⟩,
 ⟨17206,17498,31008,118021,55343,64000,19633,98386,262144⟩,
 ⟨17499,17733,31008,118021,54505,64000,19504,98515,262144⟩,
 ⟨17734,17922,31008,118021,53822,64000,19400,98619,262144⟩,
 ⟨17923,18076,31008,118020,53267,64000,19315,98703,262144⟩,
 ⟨18077,18204,31008,118021,52810,64000,19245,98774,262144⟩,
 ⟨18205,18309,31008,118020,52427,64000,19187,98831,262144⟩,
 ⟨18310,18396,31008,118020,52111,64000,19139,98879,262144⟩,
 ⟨18397,18469,31008,118020,51848,64000,19099,98919,262144⟩,
 ⟨18470,18531,31008,118021,51626,64000,19065,98954,262144⟩,
 ⟨18532,18584,31008,118021,51437,64000,19036,98983,262144⟩,
 ⟨18585,18627,31008,118020,51275,64000,19012,99006,262144⟩,
 ⟨18628,18664,31008,118021,51143,64000,18992,99027,262144⟩,
 ⟨18665,18697,31008,118021,51029,64000,18974,99045,262144⟩,
 ⟨18698,18724,31008,118021,50928,64000,18959,99060,262144⟩,
 ⟨18725,18748,31008,118021,50844,64000,18946,99073,262144⟩,
 ⟨18749,18768,31008,118021,50770,64000,18935,99084,262144⟩,
 ⟨18769,18784,31008,118021,50708,64000,18926,99093,262144⟩,
 ⟨18785,18798,31008,118020,50659,64000,18918,99100,262144⟩,
 ⟨18799,18809,31008,118020,50615,64000,18912,99106,262144⟩,
 ⟨18810,18820,31008,118020,50581,64000,18906,99112,262144⟩,
 ⟨18821,18829,31008,118020,50547,64000,18901,99117,262144⟩,
 ⟨18830,18837,31008,118021,50519,64000,18897,99122,262144⟩,
 ⟨18838,18844,31008,118021,50494,64000,18893,99126,262144⟩,
 ⟨18845,18849,31008,118020,50473,64000,18890,99128,262144⟩,
 ⟨18850,18853,31008,118021,50457,64000,18888,99131,262144⟩,
 ⟨18854,18857,31008,118021,50445,64000,18886,99133,262144⟩,
 ⟨18858,18860,31008,118020,50432,64000,18884,99134,262144⟩,
 ⟨18861,18862,31008,118020,50423,64000,18883,99135,262144⟩,
 ⟨18863,18864,31008,118021,50417,64000,18882,99137,262144⟩,
 ⟨18865,18866,31008,118021,50411,64000,18881,99138,262144⟩,
 ⟨18867,18868,31008,118021,50404,64000,18880,99139,262144⟩,
 ⟨18869,18869,31008,118020,50398,64000,18879,99139,262144⟩,
 ⟨18870,18871,31008,118020,50395,64000,18878,99140,262144⟩,
 ⟨18872,18873,31008,118021,50389,64000,18877,99142,262144⟩,
 ⟨18874,18875,31008,118021,50383,64000,18876,99143,262144⟩]
set_option maxHeartbeats 16000000 in
private theorem table_ok:chain 0 table=true:=by decide+kernel
theorem exists_good{d:ℕ}(hd:d≤18875):
  ∃r:MidRate,r.Good∧r.lo≤d∧d≤r.hi:=
 from_chain table_ok (Nat.zero_le d) hd
structure Valid(r:MidRate) (d:ℕ):Prop where
 good:r.Good
 left:r.lo≤d
 right:d≤r.hi
theorem valid{d:ℕ}(hd:d≤18875):∃r:MidRate,r.Valid d:=by
 obtain⟨r,hr,h₁,h₂⟩:=exists_good hd
 exact⟨r,hr,h₁,h₂⟩
namespace Valid
variable{r:MidRate}{d:ℕ}(h:r.Valid d)
include h in
theorem bounds:
  d≤18875∧31008≤r.x∧r.x≤37207 ∧
  95000≤r.c∧r.c+1≤118023∧49584≤r.surface∧64000≤r.graph ∧
  18875<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<64983 ∧
  r.alpha+r.beta+2=r.c:=by
 obtain⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩:=h.good
 exact⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩
include h in
theorem tight:r.c+2≤118023:=h.good.2.2.2.2.2.1
include h in
/-- The two pole estimates share a surcharge. Charge the larger loss
    against the actual width at the left endpoint of this row. -/
theorem fresh_cost:r.wt d+21000000≤(r.x-18875)*(r.surface+1240):=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 have hw:r.wt d≤r.wt r.lo:=
  Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
 exact(Nat.add_le_add_right hw _).trans hp.1
include h in
/-- The adjusted surface charge and the first coordinate of this row
    must be multiplied before taking the maximum over all rows. -/
theorem pole_product:(r.c+1)*(r.surface+1240)≤89000^2:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.1
include h in
theorem ceiling:r.surface≤75521:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.1
include h in
theorem joint_price:79000*r.surface+(r.c+1)*1380≤6099600000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.2.1
include h in
theorem shield:77000*r.surface+(r.c+1)*1510≤77000*75521+1510*100000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.2.2
include h in
theorem charges:
  r.wt d<r.surface*(r.x-18875) ∧
  r.wt d+1600010≤r.graph*(r.x-18875) ∧
  (r.c+1)*r.surface+118023<7766500000 ∧
  (r.c+1)*r.graph*r.graph≤573750000000000 ∧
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
  y*y+2*y+10≤r.c*(y-18875)+d*d:=by
 obtain⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩:=h.good
 have h2:=Nat.mul_le_mul h.left h.left
 have h4:r.c*18875+r.c*(y-18875)=r.c*y:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h5:r.c*18875+r.c*(r.alpha-18875)=r.c*r.alpha:=by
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
end MidRate
end Aster71
end
/- AsterMiss71 -/
section
/-! The crossing bound for the weighted miss fraction, and the terminal
inequality excluding the rectangular Taylor minor with additional order. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.MidRate
private theorem interpolate_price{m c H h u t μ:ℝ}
  (hm:0< m)(hc:0≤c)(hcm:c≤ m)(hh:h≤H)
  (hμ:h≤ m*μ)(hprice:(u+H-t)*m≤c*H):
  u+h-t≤c*μ:=by
 apply le_of_mul_le_mul_right _ hm
 have h1:=mul_le_mul_of_nonneg_left hμ hc
 have h2:=mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hh)
 linarith only[h1,h2,hprice]
namespace Valid
variable{r:MidRate}{d:ℕ}(h:r.Valid d)
include h in
/-- An additional match improves the minor order and can be charged as
a fractional miss. On the lower rows this gives a direct crossing bound. -/
theorem adjusted_cross{n μ u δ:ℝ}
  (hu:u≤64983+d)(hn:n≤262144)(hμ:0≤μ)(hle:μ≤1)
  (hδ:0≤δ)(hfloor:u-2≤n*μ)
  (hbulk:d≤13500→μ≤1/3→n*(1-μ)≤178286+4*δ):
  u-2≤(r.cross:ℝ)*(μ+δ/120000):=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩:=h.good
 rcases hcr with hfull | ⟨hsmall,hcross⟩
 · rw[hfull,Nat.cast_ofNat]
   linarith only[hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
 have hc:(r.cross:ℝ)=178286+(64981+r.hi:ℝ):=by exact_mod_cast hcross
 have hl:(243267:ℝ)≤r.cross:=by
  linarith only[hc,Nat.cast_nonneg (α:=ℝ) r.hi]
 have ha:u-2≤64981+(r.hi:ℝ):=by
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
theorem miss{μ h':ℝ}
  (hmax:h'≤64983+d)(hbound:h'-2≤r.cross*μ):
  (r.alpha:ℝ)+h'-64981≤r.c*μ:=by
 obtain⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩:=h.good
 have hm:(0:ℝ)<r.cross:=by exact_mod_cast (show 0<r.cross by omega)
 have hm':(64981:ℝ)+r.hi≤r.cross:=by exact_mod_cast hh
 have hh':h'-2≤(64981:ℝ)+r.hi:=by
  have h':(d:ℝ)≤r.hi:=by exact_mod_cast h.right
  linarith only[h',hmax]
 have hp':((r.alpha:ℝ)+r.hi+2)*r.cross≤(r.c:ℝ)*(64981+r.hi):=by
  exact_mod_cast hp
 have hfinal:=interpolate_price (u:=(r.alpha:ℝ)) (t:=64979) (c:=(r.c:ℝ))
  hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only[hp'])
 linarith only[hfinal]
include h in
theorem impossible{μ u s:ℝ}
  (hs:s≤r.alpha)(hu:u≤64983+d)(hcross:u-2≤(r.cross:ℝ)*μ)
  (hminor:(r.c:ℝ)*(s-18875+(r.beta-s)*μ) ≤
   s*s-(d:ℝ)*d+2*s+(r.beta-s)*(s+u-64982)):False:=by
 obtain⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩:=h.bounds
 have hA:(r.alpha:ℝ)≤r.beta:=by exact_mod_cast hb.le
 have he':(r.alpha:ℝ)+r.beta+2=r.c:=by exact_mod_cast he
 have hdet:=h.determinant (le_refl _) hb.le
 have hl:(r.alpha:ℝ)*r.alpha+2*r.alpha+10 ≤
   (r.c:ℝ)*((r.alpha-18875:ℕ):ℝ)+(d:ℝ)*d:=by exact_mod_cast hdet
 rw[Nat.cast_sub ha.le,Nat.cast_ofNat] at hl
 have h1:=mul_le_mul_of_nonneg_left (h.miss hu hcross)
  (sub_nonneg.mpr (hs.trans hA))
 have h2:=congrArg (fun x:ℝ=>x*(s-r.alpha)) he'
 linarith only[hminor,hl,h1,h2,hs,hA]
end Valid
end Aster71.MidRate
end
end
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
abbrev midLongSum:ℚ:=Contact.Entry.longSum
abbrev midShortSum:ℚ:=Contact.Entry.shortSum
structure MidSetup(f:Family) (y:K→ Coord→E) where
 basis:f.MidBasis
 rate:MidRate
 rates:rate.Valid basis.d
 ι:K →+* E
 base:E
 d:Derivation ℤ E E
 jets:JetData f ι base d y f.labels 3 2130706433
 supply:Supply f.labels y 144500 63000 144500 (fun _ _=>True) midLongSum
structure MidConcrete(k:Type) [Field k] [Algebra (Polynomial k) E]
  (f:Family)(y:K→ Coord→E) extends MidSetup f y where
 base_eq:base=algebraMap (Polynomial k) E Polynomial.X
 properties:PhysicalBase k d ι 2130706433
 supply':Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) midShortSum
theorem MidConcrete.jets_at(g:MidConcrete k f y)(hS:S⊆f.labels):
  JetData f g.ι (ν Polynomial.X) g.d y S 3 2130706433:=by
 rw[←g.base_eq]
 exact g.jets.sub hS le_rfl
end Aster71.Layers
namespace Aster71.Contact.Entry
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
theorem realized(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132178):
  Nonempty (MidConcrete k fam (fieldJet E ρ fam)):=by
 obtain⟨δ,hd⟩:=natural_exists k E
 obtain⟨B⟩:=fam.midBasis hdeg
 obtain⟨rate,hr⟩:=MidRate.valid B.range
 exact⟨⟨⟨B,rate,hr,(lifted E).comp ρ,ν Polynomial.X,δ,sample_data ρ hd fam,
  long_supply verified ρ fam hdeg⟩,rfl,sample_base ρ hd,short_supply verified ρ fam hdeg⟩⟩
end Aster71.Contact.Entry
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
-- Arc178
noncomputable section
namespace Aster71
section
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
namespace Family.MidBasis
variable{f:Family}(b:f.MidBasis){z:K}
structure Locator(z:K) where
 L:Polynomial K
 M:Polynomial K
 smallL:Small b.a 216036 L
 smallM:Small b.b 216036 M
 numerator:f.g z*f.missLoc z=L*b.P+M*b.R
 denominator:f.missLoc z=L*b.Q+M*b.S
theorem exists_locator(hz:z∈f.labels):Nonempty (b.Locator z):=by
 obtain⟨L,M,hL,hM,hp,hq⟩:=
  b.solve P1.node.injective (f.fits_matches z) (f.midFits b.capDegree hz)
 exact⟨⟨L,M,hL,hM,hp,hq⟩⟩
namespace Locator
variable{b}(h:b.Locator z)
theorem at_miss{i:I}(hi:i∈f.misses z):
  eval (P1.node i) h.L≠0∨eval (P1.node i) h.M≠0:=by
 by_contra! hn
 have hl:=dvd_iff_isRoot.mpr (show IsRoot h.L (P1.node i) from hn.1)
 have hm:=dvd_iff_isRoot.mpr (show IsRoot h.M (P1.node i) from hn.2)
 have hb (P Q:Polynomial K) (hv:Matches P1.node f.r univ P Q):
   (Polynomial.X-C (P1.node i))∣P-C (f.r i)*Q:=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_mul,eval_C,hv i (mem_univ _),sub_self]
 apply f.simple_defect hi
 rw[h.numerator,h.denominator,show h.L*b.P+h.M*b.R -
   C (f.r i)*(h.L*b.Q+h.M*b.S) =
   h.L*(b.P-C (f.r i)*b.Q)+h.M*(b.R-C (f.r i)*b.S) by ring]
 exact dvd_add (mul_dvd_mul hl (hb _ _ b.left)) (mul_dvd_mul hm (hb _ _ b.right))
end Locator
end Family.MidBasis
end
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E:Type} [Field E]{f:Family}{z:K}{b:f.MidBasis}
variable(ρ:K →+* E)(u:E)(P Q:Polynomial K)
namespace Family
namespace MidBasis.Locator
variable(l:b.Locator z)
theorem splitL:b.P-f.g z*b.Q=f.hitLoc z*l.M:=by
 apply mul_left_cancel₀ (f.miss_ne z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.P*l.denominator-b.Q*l.numerator
theorem splitR:b.R-f.g z*b.S=f.hitLoc z*(-l.L):=by
 apply mul_left_cancel₀ (f.miss_ne z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.R*l.denominator-b.S*l.numerator
theorem heightM:l.M.natDegree+b.d≤18875:=by
 have:=b.rightSize
 rcases l.smallM with h|h
 · rw[h,natDegree_zero,zero_add]
   exact b.range
 omega
theorem heightL:l.L.natDegree≤18875+b.d:=by
 have:=b.leftSize
 rcases l.smallL with h|h
 · rw[h,natDegree_zero]
   omega
 omega
theorem miss_proportional{i:I}(hi:i∈f.misses z):
  ∃c:K,c≠0∧eval (P1.node i) l.M=c*eval (P1.node i) b.Q ∧
   -eval (P1.node i) l.L=c*eval (P1.node i) b.S:=by
 let a:=P1.node i
 have hid:eval a l.L*eval a b.Q+eval a l.M*eval a b.S=0:=by
  have h:=(f.miss_eval z i).mpr hi
  rw[l.denominator,eval_add,eval_mul,eval_mul] at h
  exact h
 have hne:=l.at_miss hi
 rcases b.clean P1.node.injective (mem_univ i) with h|h
 · have hm:eval a l.M≠0:=by
    intro h0
    rw[h0,zero_mul,add_zero] at hid
    exact hne.elim (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h)) (fun h'=>h' h0)
   refine⟨eval a l.M/eval a b.Q,div_ne_zero hm h,(div_mul_cancel₀ _ h).symm,?_⟩
   rw[div_mul_eq_mul_div,eq_div_iff h]
   rw[neg_mul]
   exact(eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)).symm
 · have hl:eval a l.L≠0:=by
    intro h0
    rw[h0,zero_mul,zero_add] at hid
    exact hne.elim (fun h'=>h' h0) (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h))
   refine⟨-eval a l.L/eval a b.S,div_ne_zero (neg_ne_zero.mpr hl) h,?_,
    (div_mul_cancel₀ _ h).symm⟩
   rw[div_mul_eq_mul_div,eq_div_iff h,neg_mul]
   exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)
end MidBasis.Locator
end Family
end
end Aster71
end
-- Arc002
noncomputable section
namespace Aster71
section
open Matrix Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]
 {f:Family}{b:f.MidBasis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 132178}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {j:σ→E}{A B:Polynomial F}{n t y a k m:ℕ}
namespace Family.MidBasis
def Sample(b:f.MidBasis)(ι:K →+* E)(u:E)(D:MvPolynomial σ E)
  (V W:Polynomial (MvPolynomial σ E))(n:ℕ)(z:K)(j:σ→E):Prop:=
 Presents (MvPolynomial.eval j) D V W
  (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n
theorem Sample.present(h:b.Sample ι u D V W n z j)(l:b.Locator z):
  Presents (MvPolynomial.eval j) D V W
   (translate ι u (f.hitLoc z)*translate ι u l.M)
   (translate ι u (f.hitLoc z)*translate ι u (-l.L)) n:=by
 rw[←translate_mul,←translate_mul,←l.splitL,←l.splitR]
 exact h
theorem Locator.short(l:b.Locator z)(ι:K →+* E)(u:E)(hy:b.d≤y):
  Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+18875):=by
 constructor
 · rw[translate_degree]
   have:=l.heightM
   omega
 rw[translate_degree,natDegree_neg]
 have:=l.heightL
 omega
theorem Sample.square(h:b.Sample ι u D V W n z j)(hz:z∈f.labels)
  {δ:ℕ}(hδ:18875=δ)(hy:δ≤y)(hn:2*y≤n):
  (Aster71.square V W (y+b.d) (y-b.d)).det∈thick j (y-δ):=by
 let l:b.Locator z:=Classical.choice (b.exists_locator hz)
 have hb:b.d≤δ:=b.range.trans_eq hδ
 have hd:=hb.trans hy
 have hs:=l.short ι u hd
 rw[hδ] at hs
 exact basic_order (Sample.present h l) hn hb hy hs
theorem Locator.matched(l:b.Locator z)
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  {i:I}(hi:i∈s)(hm:i∈f.misses z):
  ∃c:E,c≠0 ∧
   eval (ρ (nodeAt ι u i)) ((translate ι u l.M).map ρ*A+(translate ι u (-l.L)).map ρ*B) =
    ρ c*eval (ρ (nodeAt ι u i)) (r.scalar i):=by
 obtain⟨c,hc,hM,hL⟩:=l.miss_proportional hm
 have hne:eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ)≠0:=by
  intro he
  exact(mem_compl.mp ((locator_eval _ _ (nodeAt_inj ι u) _).mp he)) hi
 refine⟨ι c*eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ),
  mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hc) hne,?_⟩
 rw[map_mul,mul_assoc]
 refine Eq.trans ?_ (congrArg (ρ (ι c) * ·) (r.at_site i))
 change _=ρ (ι c)*eval (ρ (nodeAt ι u i))
  ((translate ι u b.Q).map ρ*A+(translate ι u b.S).map ρ*B)
 simp only[eval_add,eval_mul,eval_map_apply,nodeAt,translate_eval,eval_neg,hM,hL,map_mul]
 ring
end Family.MidBasis
end
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.MidBasis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
structure MidGeneric(b:f.MidBasis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(ρ:E →+* F)
  (D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (V W:Polynomial F)(v:F)(n:ℕ):Prop where
 coeff:∀y,φ (MvPolynomial.C y)=ρ y
 fresh:∀i,nodeAt ι u i≠0
 moving:∀c,v≠ρ c
 presents:Presents φ D P Q V W n
 left:eval 0 V=eval 0 ((b.shift ι u).P.map ρ)-v*eval 0 ((b.shift ι u).Q.map ρ)
 right:eval 0 W=eval 0 ((b.shift ι u).R.map ρ)-v*eval 0 ((b.shift ι u).S.map ρ)
namespace MidGeneric
variable(h:MidGeneric b ι u φ ρ D P Q V W v n)
include h in
theorem liveL:¬ Polynomial.X∣V:=by
 refine moving_first h.moving ?_ h.left
 intro hq hp
 have H:=(b.shift ι u).unit_at_zero h.fresh
 apply H
 rw[hp,hq,zero_mul,zero_mul,sub_zero]
include h in
theorem liveR:¬ Polynomial.X∣W:=by
 refine moving_first h.moving ?_ h.right
 intro hs hr
 have H:=(b.shift ι u).unit_at_zero h.fresh
 apply H
 rw[hs,hr,mul_zero,mul_zero,sub_zero]
end MidGeneric
end
section
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]
 {f:Family}{b:f.MidBasis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 132178}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{A B:Polynomial F}{n t y x:ℕ}
namespace Family.MidBasis
/-- Extra hits lower the degree of the two locator coefficients. We only
need a bounded fraction of the improvement in the rectangular minor. -/
def saving(b:f.MidBasis)(z:K):ℕ:=
 min (18875-b.d) (min 5000 ((f.hits z).card-178286))
def heightDiscount(b:f.MidBasis)(z:K):=18875-b.saving z
theorem smallLocator(b:f.MidBasis)(hz:z∈f.labels)(ι:K →+* E)(u:E)
  (hy:b.d≤y):
  ∃l:b.Locator z,Short (translate ι u l.M) (translate ι u (-l.L))
   (y+b.d) (y-b.d) (y+b.heightDiscount z):=by
 have hmass:178286≤(f.hits z).card:=f.mass z hz
 have hmiss:(f.missLoc z).natDegree+(f.hits z).card=262144:=by
  rw[Family.missLoc,locator_degree,Family.misses,card_compl,IRSProfile.card_index]
  have h:(f.hits z).card≤262144:=by rw[←IRSProfile.card_index];exact card_le_univ _
  omega
 have hfit:Fit 132178 (216036-b.saving z) (f.g z*f.missLoc z) (f.missLoc z):=by
  have hd:=b.capDegree hz
  unfold saving
  exact⟨natDegree_mul_le.trans (by omega),.inr (by omega)⟩
 obtain⟨L,M,hL,hM,hp,hq⟩:=b.solve P1.node.injective (f.fits_matches z) hfit
 have hL':Small b.a 216036 L:=hL.imp_right (fun h=>h.trans (Nat.sub_le ..))
 have hM':Small b.b 216036 M:=hM.imp_right (fun h=>h.trans (Nat.sub_le ..))
 let l:b.Locator z:=⟨L,M,hL',hM',hp,hq⟩
 refine⟨l,?_,?_⟩
 · rw[translate_degree]
   dsimp only[l,heightDiscount]
   have:=b.rightSize
   have hr:=b.range
   unfold Small at hM
   have hs:b.saving z≤18875-b.d:=min_le_left ..
   generalize b.saving z=k at hs hM ⊢
   rcases hM with e|e
   · rw[e,natDegree_zero];omega
   omega
 · rw[translate_degree,natDegree_neg]
   dsimp only[l,heightDiscount]
   have:=b.leftSize
   unfold Small at hL
   have hs:b.saving z≤18875-b.d:=min_le_left ..
   generalize b.saving z=k at hs hL ⊢
   rcases hL with e|e
   · rw[e,natDegree_zero];omega
   omega
theorem rectangular_witness
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  (hnz:∀i,nodeAt ι u i≠0)
  (hx:b.d≤x)(hxy:x<y)(hy:18875≤y)(hn:2*y≤n)
  (e:(Fin (x+y) ⊕ Fin (y-x)) ≃ Col (y+b.d) (y-b.d))
  (h:Common φ ρ e D V W A B){i:I}(hi:i∈s):
  ∃P,φ P≠0∧Cost D V W n (x*x-b.d*b.d+2*x+(y-x)*(t+1)) P ∧
   ∀z∈f.labels, ∀j,b.Sample ι u D V W n z j →
    Near φ j (if i∈f.hits z then x-b.heightDiscount z else y-b.heightDiscount z) P:=by
 obtain⟨L,M,hLM⟩:=r.make hnz i (t+(y-x))
 let v:=nodeAt ι u i
 have hd:b.d≤y:=hx.trans hxy.le
 refine⟨witness e D V W t L M v,h.proper _ _ _ _ (r.scalar_cap i) (r.live hi) hLM,
  ?_,fun z hz j hj=> ?_⟩
 · intro w c hD hB
   have hw:=hB.witness hD e L M v (d:=b.d) (x:=x) (t:=t)
    (by omega) (by omega) (by omega) hx (by omega)
   rw[←add_mul] at hw
   have he:tariff b.d x (y-x) t+(x+y)=x*x-b.d*b.d+2*x+(y-x)*(t+1):=by
    rw[tariff,mul_add (y-x) t 1,mul_one]
    omega
   rwa[he] at hw
 obtain⟨l,ht⟩:=b.smallLocator hz ι u hd
 have hy0:b.heightDiscount z≤y:=(Nat.sub_le ..).trans hy
 have hh:=hj.present l
 generalize hδ:b.heightDiscount z=δ at ht hy0 ⊢
 split_ifs with hm
 · apply Ideal.mem_sup_right
   by_cases hl:δ≤x
   · exact witness_at_hit L M v hh (by omega) ht (by omega)
   rw[show x-δ=0 by omega]
   exact in_thick.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim
 have hm':i∈f.misses z:=mem_compl.mpr hm
 obtain⟨c,hc,hvalue⟩:=l.matched r hi hm'
 exact h.at_miss L M _ _ _ v _ (r.scalar_cap i) hLM hh (by omega) ht (by omega) hc hvalue
end Family.MidBasis
end
end Aster71
end
-- Arc003
noncomputable section
namespace Aster71
section
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.MidBasis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c:ℕ}{w:σ→ℕ}
namespace Family.MidBasis
def sourceL(b:f.MidBasis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.P) (translate ι u b.Q)
def sourceR(b:f.MidBasis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.R) (translate ι u b.S)
theorem source_budget(b:f.MidBasis)(ι:K →+* E)(u:E)
  (hD:WeightCap w c D)(hG:∀i<n,WeightCap w (i*c+c) (G i)):
  Budget w c c n (b.sourceL ι u D G n) (b.sourceR ι u D G n):=
 ⟨defect_cap hD hG _ _,defect_cap hD hG _ _⟩
theorem source_sample(b:f.MidBasis)(ι:K →+* E)(u:E)(z:K){j:σ→E}
  (hD:MvPolynomial.eval j D≠0)
  (hG:∀i<n,MvPolynomial.eval j (G i) =
   (MvPolynomial.eval j D)^i*(translate ι u (f.g z)).coeff i):
  b.Sample ι u D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n z j:=by
 have H (P Q:Polynomial K) (i:ℕ) (hi:i<n):
   MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
   (MvPolynomial.eval j D)^i*(translate ι u (P-f.g z*Q)).coeff i:=by
  have hh:=defect_eval (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c=>MvPolynomial.eval_C c) hG
   (translate ι u P) (translate ι u Q) i hi
  rw[Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
   ←translate_mul,←translate_sub] at hh
  exact hh
 exact⟨hD,H _ _,H _ _⟩
end Family.MidBasis
end
section
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
namespace Distribution
variable{f:Family}(p:Distribution f){s:Finset I}
/-- At large minimum hit probability, the pair-intersection bound controls
the contribution of each individual label, even after truncating the saving. -/
theorem mid_hit_cap(b:f.MidBasis)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3)
  (z:K)(hz:z∈p.support):
  (s ∩ f.hits z).card≤178286+4*b.saving z:=by
 have hs: ∑j∈s ∩ f.hits z,p.hit j≤132183:=by
  rw[p.sum_hit]
  have hh:=p.except (fun y=>((s ∩ f.hits z) ∩ f.hits y).card) 132178 z
   (by rw[←IRSProfile.card_index];exact card_le_univ _) (by
     intro y hy hne
     have hd:=f.pair_hits (p.inside hz) (p.inside hy) hne.symm
     rw[inter_assoc]
     exact(card_le_card (inter_subset_right (s₁:=s))).trans (hd.trans (by decide)))
  exact hh.trans_eq (by norm_num)
 have hf:∀j∈s ∩ f.hits z,(2:ℝ)/3≤p.hit j:=by
  intro j hj
  exact le_trans (by linarith only[hi]) (hmin j (mem_inter.mp hj).1)
 have hconst:=(sum_le_sum hf).trans hs
 rw[sum_const,nsmul_eq_mul] at hconst
 have hu:(s ∩ f.hits z).card≤198286:=by
  exact_mod_cast (show((s ∩ f.hits z).card:ℝ)≤198286 by linarith only[hconst])
 have ht:(s ∩ f.hits z).card≤(f.hits z).card:=card_le_card inter_subset_right
 unfold Family.MidBasis.saving
 omega
def mid_credit(b:f.MidBasis):= ∑z∈p.support,p.weight z*(b.saving z:ℝ)
theorem mid_bulk(b:f.MidBasis)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3):
  (s.card:ℝ)*(1-(1-p.hit i))≤178286+4*p.mid_credit b:=by
 rw[sub_sub_cancel]
 have h:=sum_le_sum hmin
 rw[sum_const,nsmul_eq_mul,p.sum_hit] at h
 refine h.trans ?_
 calc
  _≤ ∑z∈p.support,(p.weight z*178286+4*(p.weight z*(b.saving z:ℝ))):=by
   apply sum_le_sum
   intro z hz
   have hc:((s ∩ f.hits z).card:ℝ)≤178286+4*(b.saving z:ℝ):=by
    exact_mod_cast (p.mid_hit_cap b hd hmin hi z hz).trans (Nat.add_le_add_right (by decide:178286≤178286) _)
   exact(mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
  _=_:=by rw[sum_add_distrib, ←sum_mul, ←mul_sum,p.total,one_mul];rfl
theorem mid_reduced(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤132178)
  (b:Duo P1.node f.r s 132178)(hsz:s.card≤b.a+83858):
  ∑i∈s,p.hit i≤(b.a:ℝ)+2:=by
 let v (y:K):=(s ∩ f.hits y).card
 rw[p.sum_hit]
 have singled:∃z:K, ∀y,y∈p.support→y≠z→ b.P≠f.g y*b.Q:=by
  by_cases he:∃z∈p.support,b.P=f.g z*b.Q
  · obtain⟨z,hz,hp⟩:=he
    refine⟨z,fun y hy hne H=> ?_⟩
    have hq:b.Q≠0:=by
     intro h
     apply b.det_ne
     simp[hp,h]
    exact f.distinct (p.inside hy) (p.inside hz) hne
     (mul_right_cancel₀ hq (H.symm.trans hp))
  · exact⟨0,fun y hy _ hp=>he ⟨y,hy,hp⟩⟩
 obtain⟨z,hz⟩:=singled
 apply p.except_restricted v b.a z
 · exact(card_le_card (inter_subset_left (s₁:=s) (s₂:=f.hits z))).trans hsz
 intro y hy hne
 have ht:v y≤(b.P-f.g y*b.Q).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (hz y hy hne)) P1.node.injective.injOn
  intro i hi
  obtain⟨hi,hj⟩:=mem_inter.mp hi
  rw[eval_sub,eval_mul,f.mem_hits.mp hj,b.left i hi,sub_self]
 apply ht.trans
 apply(natDegree_sub_le ..).trans
 refine max_le b.fitL.num ?_
 rcases b.fitL.den with hq|hq
 · simp[hq]
 apply natDegree_mul_le.trans
 have:=hdeg (p.inside hy)
 omega
theorem mid_find_site(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤132178)
  (b:Duo P1.node f.r s 132178)(hs:s.Nonempty)
  (hsz:s.card≤b.a+83858):
  ∃i∈s,0≤1-p.hit i ∧
   (s.card:ℝ)-b.a-2≤ s.card*(1-p.hit i)∧(∀j∈s,p.hit i≤p.hit j):=by
 obtain⟨i,hi,hmin⟩:=exists_min_image s p.hit hs
 refine⟨i,hi,sub_nonneg.mpr (p.hit_le i),?_,hmin⟩
 · have hx:=(sum_le_sum hmin).trans (p.mid_reduced hdeg b hsz)
   rw[sum_const,nsmul_eq_mul] at hx
   linarith only[hx]
/-- A rectangular minor of order at least x₀−Δ on the hits and β−Δ on
misses contradicts the distribution inequality. The use of natural truncated
subtraction at the hits includes the case x₀<Δ. -/
theorem mid_minor_false(b:f.MidBasis){r:MidRate}(hr:r.Valid b.d)
  (g:Duo P1.node f.r s 132178)(hs:s.Nonempty){x₀ A:ℕ}
  (hx₁:b.d≤x₀)(hx₂:x₀≤r.alpha)
  (ha:A+g.a+64983≤x₀+s.card)
  (hm:∀i∈s,(r.c:ℝ) *
    ∑z∈p.support,p.weight z*(if i∈f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
     else ((r.beta-b.heightDiscount z:ℕ):ℝ)) ≤
    ((x₀*x₀-b.d*b.d+2*x₀+(r.beta-x₀)*(A+1):ℕ):ℝ)):False:=by
 have bound:=b.restrict_bound P1.node.injective g (subset_univ _)
 have hsize:s.card≤64983+b.d+g.a:=by
  have:=b.leftSize
  have:=b.rightSize
  have:=g.sum
  omega
 have hsz:s.card≤g.a+83858:=by have:=b.range;omega
 obtain⟨i,hi,hμ,hfloor,hmin⟩:=p.mid_find_site b.capDegree g hs hsz
 have hu:(s.card:ℝ)-g.a≤64983+b.d:=by
  rw[sub_le_iff_le_add]
  exact_mod_cast hsize
 have hn:(s.card:ℝ)≤262144:=by
  exact_mod_cast (show s.card≤262144 by rw[←IRSProfile.card_index];exact card_le_univ _)
 have hδ:0≤p.mid_credit b:=
  sum_nonneg (fun z hz=>mul_nonneg (p.pos z hz) (Nat.cast_nonneg _))
 have hcross:=hr.adjusted_cross hu hn hμ
  (by linarith only[p.hit_nonneg i]) hδ hfloor (fun hd=>p.mid_bulk b hd hmin)
 apply hr.impossible (s:=(x₀:ℝ)) (by exact_mod_cast hx₂) hu hcross
 obtain⟨_,_,_,_,hwidth,_,_,hα,hβ,_,_,he⟩:=hr.bounds
 have hbx:x₀≤r.beta:=hx₂.trans hβ.le
 have hbx':(x₀:ℝ)≤r.beta:=by exact_mod_cast hbx
 have hA:(A:ℝ)+g.a+64983≤x₀+(s.card:ℝ):=by exact_mod_cast ha
 have hA':=mul_le_mul_of_nonneg_left
  (show(A:ℝ)+1≤x₀+((s.card:ℝ)-g.a)-64982 by linarith only[hA])
  (sub_nonneg.mpr hbx')
 have hc:=hm i hi
 have hupper:(r.beta:ℝ)≤120000:=by
  exact_mod_cast (show r.beta≤120000 by omega)
 have hgap:(r.beta:ℝ)-x₀≤120000:=by
  linarith only[hupper,Nat.cast_nonneg (α:=ℝ) x₀]
 have hgain:(x₀:ℝ)-18875+(r.beta-x₀)*(1-p.hit i+p.mid_credit b/120000) ≤
   ∑z∈p.support,p.weight z*(if i∈f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
     else ((r.beta-b.heightDiscount z:ℕ):ℝ)):=by
  calc
   _≤(x₀:ℝ)-18875+(r.beta-x₀)*(1-p.hit i)+p.mid_credit b:=by
    linarith only[mul_le_mul_of_nonneg_right hgap hδ]
   _=(∑z∈p.support,p.weight z*(if i∈f.hits z then (x₀:ℝ)-18875
     else (r.beta:ℝ)-18875))+p.mid_credit b:=by rw[p.sum_base];ring
   _≤_:=by
    unfold mid_credit
    rw[←sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw[←mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
    have hbase (w:ℕ):(w:ℝ)-18875+b.saving z≤((w-b.heightDiscount z:ℕ):ℝ):=by
     have h:w+b.saving z≤w-b.heightDiscount z+18875:=by
      unfold Family.MidBasis.heightDiscount
      have hh:b.saving z≤18875:=(min_le_left ..).trans (Nat.sub_le ..)
      omega
     have h':=(Nat.cast_le (α:=ℝ)).mpr h
     rw[Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at h'
     linarith only[h']
    split_ifs<;>exact hbase _
 have hw:=(mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α:=ℝ) r.c)).trans hc
 rw[Nat.cast_add,Nat.cast_add,Nat.cast_sub (Nat.mul_le_mul hx₁ hx₁)] at hw
 push_cast at hw
 rw[Nat.cast_sub hbx] at hw
 linarith only[hw,hA']
end Distribution
end
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.MidBasis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
section
namespace MidGeneric
variable(h:MidGeneric b ι u φ ρ D P Q V W v n)
include h in
theorem proper_mix(p:Primitive V W b.d x t)(ht:0<t):
  (b.shift ι u).mixQ ρ p.A p.B≠0:=by
 let d:=b.shift ι u
 exact p.mix_nonzero d ρ v h.fresh ht h.left h.right
end MidGeneric
end
section
theorem mid_size_bound{k:ℕ}(hk:k=262144)(hx:x≤64983):
  197161+x<k+132178:=by omega
theorem mid_price_bound{s:Finset I}{a t:ℕ}(h:t+a+sᶜ.card=197161+x):
  t+a+64983≤x+s.card:=by
 have hs:=card_add_card_compl s
 rw[IRSProfile.card_index] at hs
 omega
namespace MidGeneric
variable(h:MidGeneric b ι u φ ρ D P Q V W v n)
include h in
theorem residual(p:Primitive V W b.d x t)(ht:0<t)(hx:x≤64983):
  ∃(s:Finset I) (g:Duo P1.node f.r s 132178) (A:ℕ),
   s.Nonempty∧A+g.a+64983≤x+s.card ∧
   Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A):=by
 let d:=b.shift ι u
 have hq:=h.proper_mix p ht
 have ha:d.a+p.A.natDegree≤197161+x:=by
  change b.a+p.A.natDegree≤_
  have:=b.leftSize
  have:=p.capA
  omega
 have hb:d.b+p.B.natDegree≤197161+x:=by
  change b.b+p.B.natDegree≤_
  have:=b.rightSize
  have:=p.capB
  omega
 have hn:=mid_size_bound (k:=Fintype.card I) IRSProfile.card_index hx
 obtain⟨s,g,A,hs,hA,hG⟩:=d.retain (n:=197161+x) ha hb hq hn
 exact⟨s,g,A,hs,mid_price_bound hA,hG⟩
end MidGeneric
end
end
section
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
section
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.MidBasis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}{r:MidRate}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
structure MidCurve(b:f.MidBasis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (n:ℕ)(r:MidRate) where
 valid:r.Valid b.d
 enough:2*r.beta≤n
 p:Distribution f
 j:K→σ→E
 samples:∀z∈p.support,b.Sample ι u D P Q n z (j z)
 cut:∀(R:MvPolynomial σ E) (height:ℕ) (order:K→ℕ),
  φ R≠0→ Cost D P Q n height R→(∀z∈p.support,order z≤262144) →
  (∀z∈p.support,Near φ (j z) (order z) R) →
  (r.c:ℝ)*(∑z∈p.support,p.weight z*(order z:ℝ))≤(height:ℝ)
namespace MidCurve
variable(C:MidCurve b ι u φ D P Q n r)
 (h:MidGeneric b ι u φ ρ D P Q V W v n)
include C in
theorem singular(h₁:r.alpha≤y)(h₂:y≤r.beta):
  φ (square P Q (y+b.d) (y-b.d)).det=0:=by
 by_contra hne
 obtain⟨hd,_,_,_,_,_,_,ha,_,hbeta,_,_⟩:=C.valid.bounds
 have hy:18875≤y:=ha.le.trans h₁
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.enough
 generalize hδ:(18875:ℕ)=δ at hd hy
 have hs (z:K) (hz:z∈C.p.support):=
  Family.MidBasis.Sample.square (C.samples z hz) (C.p.inside hz) hδ hy hn
 have hk:=C.cut _ _ (fun _=>y-δ) hne (square_cost (hd.trans hy) hn)
  (fun _ _=>by omega) (fun z hz=>Ideal.mem_sup_right (hs z hz))
 rw[←hδ,←sum_mul,C.p.total,one_mul] at hk
 have hx:r.c*(y-18875)≤y*y-b.d*b.d+2*y:=by exact_mod_cast hk
 have hdy:=Nat.mul_le_mul (hd.trans hy) (hd.trans hy)
 have he:=C.valid.determinant h₁ h₂
 omega
include C h in
theorem primitive:∃x,b.d≤x∧x<r.alpha ∧
  Nonempty (Primitive V W b.d x (r.beta+x)):=by
 obtain⟨hd,_,_,_,_,_,_,ha,hb,_,_,_⟩:=C.valid.bounds
 refine jet_of_square_run (hd.trans_lt ha) hb.le h.liveL h.liveR ?_
 intro y h₁ h₂
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.enough
 exact(h.presents.square_zero (by omega:y+b.d+(y-b.d)≤n)).mp (C.singular h₁ h₂)
include C h in
theorem impossible : False := by
  obtain ⟨hd,_,_,_,_,_,_,ha,hb,hbeta,halpha,_⟩ := C.valid.bounds
  obtain ⟨x,hx,hx',p⟩ := C.primitive h
  let p' := Classical.choice p
  obtain ⟨s,g,T,hs,hT,H⟩ := h.residual p' (by omega) (by omega)
  let e : (Fin (x+r.beta) ⊕ Fin (r.beta-x)) ≃ Col (r.beta+b.d) (r.beta-b.d) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hm : x+r.beta ≤ n := (show x+r.beta ≤ 2*r.beta by omega).trans C.enough
  let c := Classical.choice (p'.common h.coeff h.presents h.liveL
    (by omega) (by omega) (by omega) (by omega) hm (by omega) e)
  apply C.p.mid_minor_false b C.valid g hs hx hx'.le hT
  intro i hi
  obtain ⟨R,hne,hw,ho⟩ := Family.MidBasis.rectangular_witness (Classical.choice H)
    h.fresh hx (hx'.trans hb) (ha.trans hb).le C.enough e c hi
  have hc := C.cut R _ (fun z => if i ∈ f.hits z then x-b.heightDiscount z else r.beta-b.heightDiscount z) hne hw
    (fun z _ => by split_ifs <;> omega) (fun z hz => ho z (C.p.inside hz) _ (C.samples z hz))
  simpa only [Nat.cast_ite] using hc
end MidCurve
end
section
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t l h c:ℕ}
 {T:Finset K}{S:Ideal (MvPolynomial τ E)}{r:MidRate}{j:K→τ→E}
namespace MidGeneric
variable(H:MidGeneric b ι u φ ρ D P Q V W v n)
include H in
theorem moving_polynomial(hn:0<n):
  ∃G,Cost D P Q n 1 G∧ ∀c,φ G≠ρ c:=by
 have hL:=H.presents.left 0 hn
 have hR:=H.presents.right 0 hn
 rw[pow_zero,one_mul] at hL hR
 let d:=b.shift ι u
 by_cases hq:eval 0 d.Q≠0
 · refine⟨P.coeff 0,fun w c _ hB=> ?_,?_⟩
   · simpa only[zero_mul,zero_add,one_mul] using hB.left 0 hn
   rw[hL]
   exact moving_base H.moving hq H.left
 have hs:eval 0 d.S≠0:=by
  intro hs
  apply d.unit_at_zero H.fresh
  rw[not_not.mp hq,hs,mul_zero,zero_mul,sub_zero]
 refine⟨Q.coeff 0,fun w c _ hB=> ?_,?_⟩
 · simpa only[zero_mul,zero_add,one_mul] using hB.right 0 hn
 rw[hR]
 exact moving_base H.moving hs H.right
include H in
theorem separator(hn:0<n)(x:σ→E):
  ∃G,φ G≠0∧Cost D P Q n 1 G∧Near φ x 1 G:=by
 obtain⟨G,hG,hc⟩:=H.moving_polynomial hn
 refine⟨G-MvPolynomial.C (MvPolynomial.eval x G),?_,fun w c hD hB=> ?_,?_⟩
 · rw[map_sub,H.coeff,sub_ne_zero]
   exact hc _
 · exact(hG w c hD hB).sub ((WeightCap.const _).mono (Nat.zero_le _))
 apply Ideal.mem_sup_right
 rw[thick_one,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
end MidGeneric
namespace Chart
variable(C:Chart φ S D P Q n l)
 (hl:CurveLevel S T j l r.c 262144 t)
 (H:MidGeneric b ι u φ ρ D P Q V W v n)
include C H hl in
theorem mid_atom(hr:r.Valid b.d)(hn:0<n){z:K}(hz:z∈T):
  262144*CurveLevel.weight S T j t z≤5:=by
 let ord:=fun y:K=>if z=y then 1 else (0:ℕ)
 obtain⟨G,hG,hc,he⟩:=H.separator hn (C.point (j z))
 have hh:=C.counted hl (ord:=ord) hG hc
  (fun _ _=>by unfold ord;split_ifs<;>decide) (by
   intro y hy
   unfold ord
   split_ifs with h
   · subst y
     exact he
   apply Ideal.mem_sup_right
   exact in_thick.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim)
 have hh':(r.c:ℝ)*CurveLevel.weight S T j t z≤1:=by
  simpa[ord,mul_ite,hz] using hh
 have hc:(95000:ℝ)≤r.c:=by exact_mod_cast hr.bounds.2.2.2.1
 have hp:0≤CurveLevel.weight S T j t z:=by unfold CurveLevel.weight;positivity
 linarith only[hh',mul_le_mul_of_nonneg_right hc hp,hp]
include C H in
theorem mid_curve(hr:r.Valid b.d)(hn:2*r.beta≤n)
  (ht:T⊆f.labels)(hu:Set.InjOn j (T:Set K))(hs:S.IsPrime)(hd:dim S=1)
  (hj:∀z∈T,b.Sample ι u D P Q n z (C.point (j z))):
  Cap (volume S (T.image j)) 1 (curveRate S l r.c):=by
 by_contra heavy
 obtain⟨m,hm⟩:=not_linear_bound heavy (262144*l)
 rw[Nat.cast_mul,Nat.cast_ofNat] at hm
 have h₀:CurveLevel S T j l r.c 262144 m:=⟨hs,hd,hu,C.scale,hm⟩
 have hp:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.bounds
  omega
 let p:Distribution f:=⟨T,ht,CurveLevel.weight S T j m,
  fun z _=>by unfold CurveLevel.weight;positivity,h₀.total,
  fun z hz=>C.mid_atom h₀ H hr hp hz⟩
 let mid_curve:MidCurve b ι u φ D P Q n r:=
  ⟨hr,hn,p,fun z=>C.point (j z),hj,fun R h order hne hc ho hv=>
   C.counted h₀ hne hc ho hv⟩
 exact mid_curve.impossible H
end Chart
end
section
variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
namespace Family.MidBasis
theorem source_generic(b:f.MidBasis)(ι:K →+* E)(u:E)
  (hf:∀i,nodeAt ι u i≠0)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)(hn:0<n):
  MidGeneric b ι u φ ρ D (b.sourceL ι u D G n) (b.sourceR ι u D G n)
   ((translate ι u b.P).map ρ-(translate ι u b.Q).map ρ*unwind φ D G n)
   ((translate ι u b.R).map ρ-(translate ι u b.S).map ρ*unwind φ D G n)
   (φ (G 0)) n:=by
 refine⟨hφ,hf,hm,⟨hD,defect_eval hφ (unwind_coeff hD G) _ _,
  defect_eval hφ (unwind_coeff hD G) _ _⟩,?_,?_⟩
 · rw[eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
   rfl
 rw[eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
 rfl
end Family.MidBasis
end
end
section
open MvPolynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable{E F σ τ:Type} [Field E][Field F]
 {f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}
namespace Embedding
variable(B:Embedding E σ τ)
variable[Finite τ]{r:MidRate}{T:Finset K}{j:K→σ→E}
theorem mid_curve(hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:0<l)
  (hf:∀i,nodeAt ι u i≠0)(hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)
  (h:B.Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l)
  (hd:dim (B.pull (RingHom.ker φ))=1)
  (ht:T⊆f.labels)(hj:Set.InjOn j (T:Set K))
  (hu:∀z∈T,eval (j z) D≠0)
  (hG:∀z∈T, ∀i<n,eval (j z) (G i) =
   (eval (j z) D)^i*(translate ι u (f.g z)).coeff i):
  Cap (volume (B.pull (RingHom.ker φ)) (T.image (B.image ∘ j))) 1
   (curveRate (B.pull (RingHom.ker φ)) l r.c):=by
 have hi:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.bounds
  omega
 have H:=b.source_generic ι u hf hφ hD hm hi
 have hp:(B.pull (RingHom.ker φ)).IsPrime:=
  (RingHom.ker_isPrime φ).comap B.tile
 have hji:Set.InjOn (B.image ∘ j) (T:Set K):=
  fun _ hx _ hy he=>hj hx hy (B.image_inj he)
 refine(B.chart φ hl h).mid_curve H hr hn ht hji hp hd (fun z hz=> ?_)
 rw[Function.comp_apply,B.chart_point]
 exact b.source_sample ι u z (hu z hz) (hG z hz)
end Embedding
end
end Aster71
end
-- Arc004
noncomputable section
namespace Aster71
section
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{n a b c l:ℕ}
namespace Box
variable(p:Box σ)
theorem mid_realizes{f:Family}(B:f.MidBasis)(ι:Koala73.Protocol.K →+* E)
  (u:E){D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
  (ha:l*a≤p.a)(hb:l*b≤p.b)
  (h₁:WeightCap p.S a D)(h₂:WeightCap p.T b D)
  (h₃:∀i<n,WeightCap p.S (i*a+a) (G i))
  (h₄:∀i<n,WeightCap p.T (i*b+b) (G i)):
  (p.chart E).Realizes D (B.sourceL ι u D G n) (B.sourceR ι u D G n) n l:=by
 intro R h hR
 exact p.power (hR _ _ h₁ (B.source_budget ι u h₁ h₃))
  (hR _ _ h₂ (B.source_budget ι u h₂ h₄)) ha hb
end Box
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F][Fintype σ]
 {f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n a c l:ℕ}{r:MidRate}
 {T:Finset K}{j:K→σ→E}{B:Box σ}
attribute [-instance] Fintype.decidablePiFintype in
theorem OnCurve.mid_cap(h:OnCurve f ι u j T B l n D G)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)
  (hd:dim (RingHom.ker φ)=1):
  Cap (volume (RingHom.ker φ) (T.image j)) 1
   (((r.c:ℚ)*leading B (RingHom.ker φ))/l):=by
 obtain⟨a,ha,h₁,h₃⟩:=h.first
 obtain⟨c,hc,h₂,h₄⟩:=h.second
 have H:(B.chart E).Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l:=
  B.mid_realizes b ι u ha hc h₁ h₂ h₃ h₄
 have he:=(B.chart E).mid_curve hr hn h.scale h.fresh hφ hD hm H
  (((B.chart E).dimension _).trans hd) h.inside h.inj h.unit h.motion
 rw[←Finset.image_image,(B.chart E).volume_eq] at he
 exact he
end
end Aster71
end
-- Arc005
noncomputable section
namespace Aster71
section
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Fintype σ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}
open Koala73.Protocol
variable{f:Family}{basis:f.MidBasis}{ι:K →+* E}{X₀:E}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}{n:ℕ}{r:MidRate}
 {U S:Finset K}{j:K→σ→E}{B:Box σ}
attribute [-instance] Fintype.decidablePiFintype in
theorem OnCurve.mid_onPrime (h : OnCurve f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K))
    (hp : P.IsPrime) (hd : dim P = 1) (hs : ∀ z ∈ U, j z ∈ zeroLocus E P) :
    Cap (load P U j (fun _ => 1)) 1 (((r.c:ℚ)/l)*coeff (B.chart E) P 1) := by
  by_cases hu : U.card ≤ 1
  · refine load_unit hd ?_
    rw [le_div_iff₀ (Nat.cast_pos.mpr h.scale)]
    exact_mod_cast (Nat.mul_le_mul_right l hu).trans (by simpa using hl)
  obtain ⟨z,hz,z',hz',hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hu)
  obtain ⟨F,inst,φ,rfl⟩ := prime_map hp
  let ρ : E →+* F := φ.comp MvPolynomial.C
  have he {p : MvPolynomial σ E} (a : K) (ha : a ∈ U) (h₀ : φ p = 0) :
      eval (j a) p = 0 := by
    rw [←aeval_eq_eval]
    exact hs a ha p h₀
  have hD : φ D ≠ 0 := fun h₀ => h.unit z hz (he z hz h₀)
  have hm (c : E) : φ (G 0) ≠ ρ c := by
    intro h₀
    have h₁ : φ (G 0 - MvPolynomial.C c) = 0 := by rw [map_sub];exact sub_eq_zero.mpr h₀
    have h₂ (a : K) (ha : a ∈ U) : eval (j a) (G 0) = c := by
      have h₃ := he a ha h₁
      rwa [eval_sub,eval_C,sub_eq_zero] at h₃
    exact hne (hv hz hz' ((h₂ z hz).trans (h₂ z' hz').symm))
  have hh := h.mid_cap hr hn (ρ:=ρ) (fun _ => rfl) hD hm hd
  have hq : leading B (RingHom.ker φ) = coeff (B.chart E) (RingHom.ker φ) 1 := by
    rw [leading,Polynomial.leadingCoeff,coeff]
    exact congrArg _ (((B.chart E).dimension _).trans hd)
  rw [load_one h.inj,div_mul_eq_mul_div,←hq]
  exact hh
theorem OnCurve.mid_all (h : OnCurve f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K)) :
    RateCap (B.chart E) I U j (fun _ => 1) 1 ((r.c:ℚ)/l) := by
  intro P _ hp hd
  rw [←load_incident]
  exact (h.sub incident_sub).mid_onPrime hr hn hl (hv.mono incident_sub) hp hd
    (fun _ hz => (mem_incident.mp hz).2)
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
theorem JetData.mid_onPrime(h:JetData f ι u d j T i n)
  (hQ:Law Q i b w)(hc:Speeds B l s v)(hb:2*(b-1)≤ s)
  (hw:2*(w-i.val)+1≤v)(hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c)
  (hp:P.IsPrime)(hd:dim P=1)
  (hs:∀z∈T,j z∈zeroLocus E P)(hq:Q∈P)(ha:pderiv i Q∉P):
  Cap (load P T j (fun _=>1)) 1 (((r.c+1:ℚ)/l)*coeff (B.chart E) P 1):=by
 rw[add_div]
 apply discard_one h.inj hp hd ha (hQ.allowed hc hb hw)
 let S:=T.filter fun z=>eval (j z) (pderiv i Q)≠0
 have hs':S⊆T:=filter_subset _ _
 have H:=h.sub hs' (le_refl i)
 have hv (z:K) (hz:z∈S):eval (j z) Q=0:=by
  rw[←aeval_eq_eval]
  exact hs _ (hs' hz) Q hq
 have hon:=H.onCurve hQ hc hb hw hv (fun z hz=>(mem_filter.mp hz).2)
 refine hon.mid_onPrime hr hn hl ?_ hp hd (fun z hz=>hs z (hs' hz))
 simpa only[Motion.flow,eval_X,Implicit.motion] using H.values
theorem JetData.mid_curve[CharP E p](h:JetData f ι u d j T i n)
  (hQ:Law Q i b w)(hi:i∈Q.vars)(hchar:b<p)
  (hc:Speeds B l s v)(hb:2*(b-1)≤ s)(hw:2*(w-i.val)+1≤v)
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P hP hp hd
 obtain⟨F,k,a,H,hk,ha,h₁,h₂⟩:=hQ.descend hi hchar hp.ne_top
  (hP (Ideal.mem_span_singleton_self Q))
 rw[←load_incident]
 exact(h.sub incident_sub hk).mid_onPrime H hc hb (by omega) hr hn hl hp hd
  (fun _ hz=>(mem_incident.mp hz).2) h₁ h₂
theorem JetData.mid_surface[CharP E p](h:JetData f ι u d j T i n)
  (hQ:Law Q i b w)(hi:i∈Q.vars)(hchar:b<p)
  (hc:Speeds B l s v)(hb:2*(b-1)≤ s)(hw:2*(w-i.val)+1≤v)
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 2 (((118023:ℚ)/l)^2):=by
 have h₁:RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 1 (↑(r.c+1:ℕ)/(l:ℚ)):=
  by simpa using h.mid_curve hQ hi hchar hc hb hw hr hn hl
 refine(h₁.surface (by omega) hc.pos).mono ?_
 have h₂:=hr.bounds
 have h₃:(r.c:ℚ)+1≤118023:=by exact_mod_cast h₂.2.2.2.2.1
 rw[Nat.cast_add,Nat.cast_one,pow_two,div_mul_div_comm,div_mul_div_comm]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have h₄:(r.c:ℚ)+2≤118023:=by
  exact_mod_cast hr.tight
 exact mul_le_mul h₃ (by linarith) (by positivity) (by positivity)
end
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
-- Arc018
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
namespace Band
variable(h:Band B₀ R b₀ u₀ s v₀ l)
section
include h
theorem mid_curve(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 (118023/(l:ℚ)):=by
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.bounds.2.2.2.1
 have hb:=h.small
 have hl:=h.scale
 refine(hj.mid_curve h.law h.active (p:=2130706433) (by omega) h.speed h.deg
  h.indexSpeed hr (by omega) (by omega)).mono ?_
 exact div_le_div_of_nonneg_right (by exact_mod_cast hr.bounds.2.2.2.2.1) (by positivity)
theorem mid_scene(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n)
  (ho:∀z∈T,R∈thick (j₀ z) (w₀ z))(hw:0 < ∑z∈T,w₀ z)
  (ha:0≤a₀)
  (hh:RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (a₀/(l:ℚ)^2)):
  B₀.Scene R T j₀ w₀ (a₀/(l:ℚ)^2) (118023/(l:ℚ)):=
 ⟨h.prime,h.room.toStandard,ho,hw,hh,h.mid_curve hr hn hj,by positivity,by positivity⟩
theorem mid_ordinary(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (118023^2/(l:ℚ)^2):=by
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=hr.bounds.2.2.2.1
 have hb:=h.small
 have hl:=h.scale
 exact(hj.mid_surface h.law h.active (p:=2130706433) (by omega) h.speed h.deg h.indexSpeed
  hr (by omega) (by omega)).mono (by rw[div_pow])
end
section
include h
theorem mid_unit(hr:r.Valid b.d)(hn:1074472≤n)
  (hj:JetData f ι u d j₀ T 3 n)
  (hv:∀z∈T,eval (j₀ z) R=0)(ht:T.Nonempty):
  B₀.Scene R T j₀ (fun _=>1) (118023^2/(l:ℚ)^2) (118023/(l:ℚ)):=by
 apply h.mid_scene hr hn hj _ _ (by norm_num) (h.mid_ordinary hr hn hj)
 · intro z hz
   rw[thick_one,aeval_eq_eval]
   exact hv z hz
 simpa using card_pos.mpr ht
end
end Band
end Census
end Aster71
end
-- Arc020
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
section
namespace Full
variable(h:Full f y H b u T)
include h
theorem mid_unit(g:MidSetup f y)(hg:Gauge B b u l s):
  B.Scene H T y (fun _=>1) (118023^2/(l:ℚ)^2) (118023/(l:ℚ)):=
 (hg.band h.toTypeCap h.active).mid_unit g.rates (by decide)
  (g.jets.sub h.inside le_rfl) h.vanishes h.nonempty
end Full
end
section
def mid_slice(b u a w:ℕ):ℚ:=
 (118023^2/720)*costM b u (originRate b u) a w
def mid_discard(b u:ℕ):ℚ:=mid_slice b u b u
theorem Gauge.mid_convert(h:Gauge B b u l (originRate b u))(a w:ℕ):
  (118023^2/(l:ℚ)^2)*mixed B.a B.b b u a w=mid_slice b u a w:=by
 rw[mid_slice,←h.mixed_eq,←renormalize h.speed.pos]
 ring
theorem mid_slice_pos(hu:3≤u)(hb:b≤251)(a w:ℕ):0≤ mid_slice b u a w:=by
 obtain⟨B,l,hg⟩:=origin_gauge hu hb
 rw[mid_slice,←hg.mixed_eq]
 exact mul_nonneg (by positivity) (charge_nonneg hg.toRoom ..)
namespace Full
variable(h:Full f y H b u T)
include h
theorem mid_singular(g:MidSetup f y):
  ((T.filter (fun z=>eval (y z) (pderiv 3 H)=0)).card:ℚ)≤ mid_discard b u:=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 exact((h.model hg.toRoom).derivative_bound (h.mid_unit g hg) h.derivative).trans_eq
  (hg.mid_convert ..)
theorem mid_intersection(g:MidSetup f y)(hG:G∈flat.frame E a w)(hn:¬H∣G)
  (hh:∀z∈T,eval (y z) G=0):
  (T.card:ℚ)≤ mid_slice b u a w:=by
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 rw[←cap_eq hg.toStandard] at hG
 have he:=(h.model hg.toRoom).portion_bound (h.mid_unit g hg)
  (fun h'=>hn (Ideal.mem_span_singleton.mp h')) hG
 rw[filter_true_of_mem hh,hg.mid_convert] at he
 exact he
end Full
end
end Aster71.Layers
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
section
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
section
variable{M:Motion E Coord}{c:ℚ}
def Motion.mid_check(M:Motion E Coord)(d:Derivation ℤ E E)
  {f:Family}(basis:f.MidBasis)(ι:K →+* E)(u:E)(n y:ℕ):=
 (square (basis.sourceL ι u M.D (M.flow d) n) (basis.sourceR ι u M.D (M.flow d) n)
  (y+basis.d) (y-basis.d)).det
theorem Motion.Small.mid_check{W:Coord→ℕ}(h:M.Small W s)(d:Derivation ℤ E E)
  (basis:f.MidBasis)(ι:K →+* E)(u:E){y:ℕ}
  (hy:basis.d≤y)(hn:2*y≤n):
  WeightCap W ((y*y+2*y-basis.d*basis.d)*s) (M.mid_check d basis ι u n y):=by
 have hh:=(basis.source_budget (G:=M.flow d) (n:=n) ι u h.denom
  (fun _ _=>h.flow d _)).square hy hn
 have he:y*y+2*y-basis.d*basis.d=y*y-basis.d*basis.d+2*y:=by
  have:=Nat.mul_le_mul hy hy
  omega
 rw[he,add_mul]
 exact hh
theorem JetData.mid_check(h:JetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (basis:f.MidBasis){y δ:ℕ}(hδ:18875=δ)(hy:δ≤y)(hn:2*y≤n):
  ∀z∈T,M.mid_check d basis ι u n y∈thick (j z) (y-δ):=by
 intro z hz
 have hc:∀a∈T,j a M.value=(translate ι u (f.g a)).coeff 0:=
  by rw[h₀];exact h.init
 have hh:=M.sample_stream hm hc h.constant h.unit h.char z hz
 exact(basis.source_sample ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn
theorem Heavy.mid_singular(h:Heavy B P T j s v l c r.surface)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  M.mid_check d basis ι u n r.x∈P:=by
 obtain⟨hd,hx,_⟩:=hr.bounds
 have h':basis.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:Tariff B s v (M.mid_check d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.mid_check _ _ _ _ h' hn,hv.mid_check _ _ _ _ h' hn⟩
 have ht:=hr.charges.1
 have hw:18875<r.x:=by omega
 generalize hδ:(18875:ℕ)=δ at hw ht
 exact h.contains hfee (t:=r.x-δ) (by omega)
  (ht.le.trans_eq (mul_comm _ _)) (hJ.mid_check hm h₀ basis hδ hw.le hn)
theorem Heavy.mid_singular_graph(h:Heavy B P T j s v l c r.graph)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j T i n)
  (hm:∀z∈T,M.Regular d (j z))(h₀:M.value=0)
  (hs:M.Small B.S s)(hv:M.Small B.T v):
  Still (M.differential d) P 1600000 (M.mid_check d basis ι u n r.x):=by
 obtain⟨hd,hx,_⟩:=hr.bounds
 have h':basis.d≤r.x:=hd.trans (le_trans (by decide) hx)
 have hfee:Tariff B s v (M.mid_check d basis ι u n r.x) (r.wt basis.d):=
  ⟨hs.mid_check _ _ _ _ h' hn,hv.mid_check _ _ _ _ h' hn⟩
 have ht:=hr.charges.2.1
 have hw:18875<r.x:=by omega
 generalize hδ:(18875:ℕ)=δ at hw ht
 exact h.still hfee (t:=r.x-δ) (by omega)
  (by rw[mul_comm _ r.graph];omega)
  (hJ.mid_check hm h₀ basis hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) (Motion.controlled hs hv hm).deriv
end
section
variable{R:MvPolynomial Coord E}{c:ℚ}
structure MidInvariant(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:MidRate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₁:(scalarMotion d Q).Small B.S s
 speed₂:(scalarMotion d Q).Small B.T v
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).mid_check d basis ι u n r.x∈P
end
section
theorem MidRate.Valid.scalar_end{m:ℕ}(h:r.Valid m):
  ((r.c+1:ℚ)/l)*(r.surface/l)+((r.c+1:ℚ)/l)*(1/l) ≤
   7766500000/(l:ℚ)^2:=by
 rw[div_mul_div_comm,div_mul_div_comm,←add_div,pow_two]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have hh:=h.charges.2.2.1
 have hk:=h.tight
 have ht:(r.c+1)*r.surface+(r.c+1)*1≤7766500000:=by omega
 exact_mod_cast ht
end
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a b k x:ℕ}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.MidBasis}
abbrev MidProjectivePair(φ:MvPolynomial (Fin 4) E →+* F) (b:f.MidBasis)
  (ι:K →+* E)(u:E)(G:Polynomial F)(x n:ℕ):=
 Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n
namespace Orbit
variable(h:Orbit φ M d δ)
include h
theorem mid_pair (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ baseMap φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.mid_check d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : MidProjectivePair φ b ι u (unwind φ M.D (M.flow d) n) y n,
        sweep δ q.A = 0 ∧ sweep δ q.B = 0 := by
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [Motion.flow];exact hm) (by omega : 0<n)
  have hv := (hh.presents.square_zero (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr (hchar i hi)
  have hm₁ := h.horizontal_row hc hu hchar b.P b.Q
  have hm₂ := h.horizontal_row hc hu hchar b.R b.S
  exact continue_n (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.liveL hh.liveR hm₁ hm₂ hx hv
end Orbit
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure MidReconstruction(φ:MvPolynomial Coord E →+* F) (basis:f.MidBasis)
  (ι:K →+* E)(u:E)(M:Motion E Coord)(d:Derivation ℤ E E)
  (n x:ℕ) where
 deriv:Derivation ℤ F F
 orbit:Orbit φ M d deriv
 moving:∀a,φ (MvPolynomial.X M.value)≠baseMap φ a
 clear:Fractions φ
 size:ℕ
 lower:basis.d≤ size
 upper:size<x
 pair:MidProjectivePair φ basis ι u (unwind φ M.D (M.flow d) n) size n
 left:sweep deriv pair.A=0
 right:sweep deriv pair.B=0
theorem MidInvariant.reconstruct(h:MidInvariant P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.surface):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.surface:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:MidRate}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.MidBasis}
theorem MidRate.Valid.block(h:r.Valid a)(hk:k=1000000)
  (hd:a≤x)(hx:x<r.x)(s:ℕ):
  tariff a x k (x+a)*s+(2*x+k)*s≤k*(51000*s):=by
 rw[←add_mul,←mul_assoc]
 apply Nat.mul_le_mul_right
 obtain⟨_,_,_,_,hh⟩:=h.charges
 have h1:=Nat.mul_le_mul hd hd
 have h2:=Nat.mul_le_mul hx.le hx.le
 unfold MidRate.wt at hh
 unfold tariff
 rw[←hk] at hh
 have he:k*51000=51000000000:=by rw[hk]
 rw[he]
 have h3:=Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
 rw[mul_comm k (x+a)]
 rw[show r.x+a+2=(r.x+a)+2 from rfl,add_mul] at hh
 omega
namespace MidReconstruction
variable(h:MidReconstruction φ b ι u M d n x)
def A:=back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.A
def B:=back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.B
include h in
theorem center(hu:d u=1):h.deriv (baseMap φ u)=1:=by
 have he:h.deriv (baseMap φ u)=baseMap φ (d u):=h.orbit.base _
 rw[he,hu,map_one]
include h in
theorem fixed(hu:d u=1):coeffDer h.deriv h.A=0∧coeffDer h.deriv h.B=0:=
 let hf:=back_scale_fixed (h.center hu) h.left
 ⟨back_fixed (h.center hu) h.left hf,back_fixed (h.center hu) h.right hf⟩
include h in
theorem normalized:h.A.coeff h.pair.A.natDegree=1:=
 back_unit _ _ h.pair.nonzeroA
end MidReconstruction
end
end
section
section
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial (Fin 4) E →+* F}{δ:Derivation ℤ F F}{M:Motion E (Fin 4)}
 {n a k x s:ℕ}{w:Fin 4→ℕ}{r:MidRate}{u:E}{ι:K →+* E}
variable{f:Family}{b:f.MidBasis}
variable{χ:K →+* F}{z v:F}{P Q A B:Polynomial F}
section
theorem mid_mix_unit(b:f.MidBasis)(h:IsCoprime A B)
  (hf:∀i,χ (P1.node i)≠v)
  (hv:eval v (b.mixP χ A B)=z*eval v (b.mixQ χ A B)):
  eval v (b.mixQ χ A B)≠0:=by
 have hh:eval v (b.P.map χ)*eval v (b.S.map χ) -
   eval v (b.Q.map χ)*eval v (b.R.map χ)≠0:=by
  rw[←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
   ←Polynomial.map_sub,b.det,locator,Polynomial.map_prod,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by
   rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   exact sub_ne_zero.mpr (hf i).symm
 intro hq
 rw[hq,mul_zero] at hv
 simp only[Duo.mixP,Duo.mixQ,eval_add,eval_mul] at hv hq
 have ha:eval v A=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.S.map χ)*hv-eval v (b.R.map χ)*hq
 have hb:eval v B=0:=by
  apply mul_left_cancel₀ hh
  rw[mul_zero]
  linear_combination eval v (b.P.map χ)*hq-eval v (b.Q.map χ)*hv
 obtain⟨x,y,he⟩:=h
 have he':=congrArg (eval v) he
 rw[eval_add,eval_mul,eval_mul,ha,hb,mul_zero,mul_zero,zero_add,eval_one] at he'
 exact zero_ne_one he'
end
namespace MidReconstruction
variable(h:MidReconstruction φ b ι u M d n x)
section
def num:=b.mixP ((baseMap φ).comp ι) h.A h.B
def den:=b.mixQ ((baseMap φ).comp ι) h.A h.B
theorem normalizer:h.pair.A.leadingCoeff⁻¹≠0:=
 inv_ne_zero (leadingCoeff_ne_zero.mpr h.pair.nonzeroA)
theorem coprime:IsCoprime h.A h.B:=
 back_coprime h.pair.gcd _ _ h.normalizer
theorem neA:h.A≠0:=back_ne _ _ h.normalizer h.pair.nonzeroA
theorem neB:h.B≠0:=back_ne _ _ h.normalizer h.pair.nonzeroB
theorem value(hf:∀i,nodeAt ι u i≠0)(hn:0<n):
  eval (baseMap φ u) h.num=φ (MvPolynomial.X M.value)*eval (baseMap φ u) h.den:=by
 have hh:=b.source_generic ι u hf (φ:=φ)
  (ρ:=baseMap φ) (G:=M.flow d) (fun _=>rfl) h.orbit.denom
  (by rw[Motion.flow];exact h.moving) hn
 obtain⟨G,hG⟩:=h.pair.contact
 have hc:=congrArg (eval (0:F)) hG
 unfold row at hc
 rw[eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
  hh.left,hh.right] at hc
 change (eval 0 ((translate ι u b.P).map (baseMap φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (baseMap φ)))*eval 0 h.pair.A +
  (eval 0 ((translate ι u b.R).map (baseMap φ)) -
  φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (baseMap φ)))*eval 0 h.pair.B=0 at hc
 simp only[shifted_value] at hc
 simp only[num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,A,B,back_value]
 linear_combination h.pair.A.leadingCoeff⁻¹*hc
theorem unit(hf:∀i,nodeAt ι u i≠0)(hn:0<n):
  eval (baseMap φ u) h.den≠0:=by
 apply mid_mix_unit _ h.coprime _ (h.value hf hn)
 intro i he
 apply hf i
 exact sub_eq_zero.mpr ((baseMap φ).injective he)
theorem constMap(hc:∀a,d (ι a)=0):
  ∀a,h.deriv (((baseMap φ).comp ι) a)=0:=by
 intro a
 have he:h.deriv (baseMap φ (ι a))=baseMap φ (d (ι a)):=h.orbit.base _
 rw[RingHom.comp_apply,he,hc,map_zero]
theorem constants(hc:∀a,d (ι a)=0)(hu:d u=1):
  coeffDer h.deriv h.num=0∧coeffDer h.deriv h.den=0:=by
 obtain⟨ha,hb⟩:=h.fixed hu
 constructor<;>simp only[num,den,Duo.mixP,Duo.mixQ,map_add,Derivation.leibniz,ha,hb,
  coeffDer_map _ (h.constMap hc),smul_zero,zero_add]
end
section
theorem pair_deg:
  h.A.natDegree=h.pair.A.natDegree∧h.B.natDegree=h.pair.B.natDegree:=
 ⟨back_degree _ _ h.normalizer _,back_degree _ _ h.normalizer _⟩
theorem fit(hx:x≤37207):Fit 132178 234368 h.num h.den:=by
 let g:=b.lift ((baseMap φ).comp ι)
 apply g.fitL.combine g.fitR h.A h.B
 · change b.a+h.A.natDegree≤_
   rw[h.pair_deg.1]
   have:=b.leftSize
   have:=h.pair.capA
   have:=h.upper
   omega
 · change b.b+h.B.natDegree≤_
   rw[h.pair_deg.2]
   have:=b.rightSize
   have:=h.pair.capB
   have:=h.upper
   omega
theorem physical(hc:∀a,d (ι a)=0)(hu:d u=1)
  (hf:∀i,nodeAt ι u i≠0)(hn:0<n)(hx:x≤37207):
  Physical h.deriv (baseMap φ u) (φ (MvPolynomial.X M.value)) h.num h.den:=by
 obtain⟨ha,hb⟩:=h.constants hc hu
 have hq:=h.unit hf hn
 have hz:h.den≠0:=fun he=>hq (by rw[he,eval_zero])
 have hh:=(h.fit hx).den.resolve_left hz
 exact⟨h.center hu,ha,hb,hq,h.value hf hn,(h.fit hx).num,by omega⟩
end
end MidReconstruction
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
variable[Algebra k F][Algebra E H]
theorem MidReconstruction.old(h:MidReconstruction φ b ι (ν Polynomial.X)
  (scalarMotion d R) d n s)(he:NaturalDeriv k d)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37207):
  OldPoint k φ h.deriv h.num h.den:=by
 refine⟨h.physical hc' he.var hf hn hs,hc,?_,h.orbit.lower⟩
 intro c
 have hd:h.deriv (baseMap φ (lifted E c)) =
   baseMap φ (d (lifted E c)):=h.orbit.base _
 rw[←hc,hd,he.constant,map_zero]
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
section
structure MidFixedPair(δ:Derivation ℤ H H) (b:f.MidBasis) (A B:Polynomial H) (y:ℕ):Prop where
 neA:A≠0
 neB:B≠0
 coprime:IsCoprime A B
 capA:A.natDegree≤y+b.d
 capB:B.natDegree+b.d≤y
 full:A.natDegree=y+b.d∨B.natDegree+b.d=y
 left:coeffDer δ A=0
 right:coeffDer δ B=0
theorem MidReconstruction.mapped_pair(h:MidReconstruction φ b ι u M d n s)
  (hd:NaturalDeriv F δ):
  MidFixedPair δ b (h.A.map (lifted H)) (h.B.map (lifted H)) h.size:=by
 let ρ:Polynomial F →+* Polynomial H:=mapRingHom (lifted H)
 have ha:(h.A.map (lifted H)).natDegree=h.pair.A.natDegree:=
  (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.A).trans h.pair_deg.1
 have hb:(h.B.map (lifted H)).natDegree=h.pair.B.natDegree:=
  (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.B).trans h.pair_deg.2
 exact⟨(Polynomial.map_ne_zero h.neA),(Polynomial.map_ne_zero h.neB),
  h.coprime.map ρ,ha.trans_le h.pair.capA,by rw[hb];exact h.pair.capB,
  by rw[ha,hb];exact h.pair.full,
  coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _⟩
theorem MidFixedPair.candidate(h:MidFixedPair δ b A B y)
  (r:Orbit ψ M d δ)
  (hc:∀a,d (ι a)=0)(hu:d u=1)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hf:∀i,nodeAt ι u i≠0)
  (hm:∀a,ψ (MvPolynomial.X M.value)≠baseMap ψ a)
  (hn:0<n)
  (he:eval (baseMap ψ u) (b.mixP ((baseMap ψ).comp ι) A B) =
   ψ (MvPolynomial.X M.value)*eval (baseMap ψ u) (b.mixQ ((baseMap ψ).comp ι) A B)):
  ∃p:MidProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
   p.A=taylor (baseMap ψ u) A∧p.B=taylor (baseMap ψ u) B:=by
 let T:=taylorAlgHom (baseMap ψ u)
 have hd:δ (baseMap ψ u)=1:=by
  have h':δ (baseMap ψ u)=baseMap ψ (d u):=r.base _
  rw[h',hu,map_one]
 have hi:Function.Injective T:=(taylorEquiv _).injective
 have hT (P:Polynomial H):(T P).natDegree=P.natDegree:=natDegree_taylor ..
 refine⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
  h.coprime.map T.toRingHom,(hT _).trans_le h.capA,
  by rw[hT];exact h.capB,by rw[hT,hT];exact h.full,?_⟩,rfl,rfl⟩
 have horizontal (P:Polynomial H) (hP:coeffDer δ P=0):
   Horizontal δ (n-1) (T P):=by
  apply Horizontal.of_zero
  change sweep δ (taylor _ P)=0
  rw[translate_sweep hd,hP,map_zero]
 have hh:=((r.horizontal_row hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
  ((r.horizontal_row hc hu hchar b.R b.S).mul (horizontal _ h.right))
 have hl:∀i<n-1,(i+1:H)≠0:=by
  intro i hi
  simpa only[map_add,map_natCast,map_one] using
   (map_ne_zero_iff (baseMap ψ) (baseMap ψ).injective).mpr (hchar i (by omega))
 have h₀:=b.source_generic ι u hf (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
  (fun _=>rfl) r.denom (by rw[Motion.flow];exact hm) hn
 have hc':=hh.extend_order
 rw[Nat.sub_add_cancel hn] at hc'
 refine hc' ?_ hl
 unfold row
 rw[coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
 have ht (P:Polynomial H):eval 0 (T P)=eval (baseMap ψ u) P:=by
  change eval _ (taylor _ _)=_
  rw[taylor_eval,zero_add]
 have hP:eval 0 ((b.shift ι u).P.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.P.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.P
 have hQ:eval 0 ((b.shift ι u).Q.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.Q.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.Q
 have hR:eval 0 ((b.shift ι u).R.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.R.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.R
 have hS:eval 0 ((b.shift ι u).S.map (baseMap ψ)) =
   eval (baseMap ψ u) (b.S.map ((baseMap ψ).comp ι)):=shifted_value (baseMap ψ) ι u b.S
 simp only[ht,Motion.flow,hP,hQ,hR,hS]
 simp only[Duo.mixP,Duo.mixQ,eval_add,eval_mul] at he
 linear_combination he
end
section
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
section
structure MidContinued(ψ:MvPolynomial Coord E →+* H) (b:f.MidBasis)
  (ι:K →+* E)(u:E)(M:Motion E Coord)(d:Derivation ℤ E E)
  (A B:Polynomial H)(y n:ℕ):Prop where
 denom:ψ M.D≠0
 moving:∀a,ψ (MvPolynomial.X M.value)≠baseMap ψ a
 fresh:∀i,nodeAt ι u i≠0
 pair:∃p:MidProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
   p.A=taylor (baseMap ψ u) A∧p.B=taylor (baseMap ψ u) B
theorem MidContinued.block [Infinite E] (g : MidContinued ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      Fits ψ W (l*(51000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.capB
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩
end
section
theorem MidContinued.singular (g : MidContinued ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.mid_check d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.capB
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  exact (hh.presents.square_zero (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)
end
section
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
theorem MidReconstruction.fresh_value
  (g:MidReconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  eval (baseMap θ.toRingHom (ν Polynomial.X))
   (b.mixP ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) =
  θ.toRingHom (MvPolynomial.X M.value) *
   eval (baseMap θ.toRingHom (ν Polynomial.X))
   (b.mixQ ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))):=by
 rw[base_is,Duo.mixP,Duo.mixQ,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
 exact(div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)
theorem MidReconstruction.continued
  (g:MidReconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (he:NaturalDeriv k d)(hd:NaturalDeriv F δ)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)(hn:0<n)
  (hchar:∀i,i+1<n→(i+1:E)≠0)
  (hor:Orbit θ.toRingHom M d δ)
  (hker:RingHom.ker θ.toRingHom≤RingHom.ker φ)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den):
  MidContinued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n:=by
 have hm (a:E):θ.toRingHom (MvPolynomial.X M.value)≠baseMap θ.toRingHom a:=by
  intro hh
  apply g.moving a
  have hr:MvPolynomial.X M.value-MvPolynomial.C a∈RingHom.ker θ.toRingHom:=by
   rw[RingHom.mem_ker,map_sub]
   exact sub_eq_zero.mpr hh
  have hh':=RingHom.mem_ker.mp (hker hr)
  rw[map_sub] at hh'
  exact sub_eq_zero.mp hh'
 have hQ:κ g.den≠0:=
  (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hn (by rw[h',eval_zero])
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,he.constant]
 exact⟨hor.denom,hm,hf,(g.mapped_pair hd).candidate hor hι he.var hchar hf hm hn
  (g.fresh_value h hc hi hQ hθ)⟩
end
end
end
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable[Algebra E H][Algebra k F]
 {θ:MvPolynomial Coord E →ₐ[E] H}{κ₀:K →+* k}
section
local notation "β₀" => algebraMap E H
theorem MidReconstruction.ratio(g:MidReconstruction φ b ι (ν Polynomial.X) M d n s)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:MidContinued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n):
  ∃x y:H,Aff E (θ (MvPolynomial.X M.value)) x∧Aff E (θ (MvPolynomial.X M.value)) y ∧
   y*(κ g.A/κ g.B)=x∧y≠0:=by
 have hh:κ g.num=θ (MvPolynomial.X M.value)*κ g.den:=by
  rw[hθ,div_mul_cancel₀ _ hQ]
 have hm:=hg.moving
 rw[base_is] at hm
 unfold num den Duo.mixP Duo.mixQ at hh
 simp only[map_add,map_mul,h.lift_entry _ (h.const_map hc hi)] at hh
 exact aff_ratio _ _ _ _ _ _ _ hm
  ((b.shift ι (ν Polynomial.X)).unit_at_zero hg.fresh)
  ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh
end
section
variable{e a:ℚ}
theorem MidReconstruction.rank[Infinite E](g:MidReconstruction φ b ι (ν Polynomial.X) M d n r.x)
  (h:Fresh k F E H)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)
  (hQ:κ g.den≠0)
  (hθ:θ (MvPolynomial.X M.value)=κ g.num/κ g.den)
  (hg:MidContinued θ.toRingHom b ι (ν Polynomial.X) M d
   (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n)
  (hr:r.Valid b.d)(hk:l=1000000)(hn:2*r.x+l≤n)
  (hW:M.Small W s)(hw:∀j,j≠M.value→1≤W j)(hs:0<s)
  (hp:RingHom.ker θ.toRingHom=RingHom.ker φ)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 obtain⟨x,y,hx,hy,hxy,hy'⟩:=g.ratio h hc hi hQ hθ hg
 have hu:κ g.B*(κ g.A/κ g.B)=κ g.A:=
  mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
 have h1:1∈tableSpace k g.A g.B:=
  Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
 have hi':=h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
  (show 0<l by omega) (hg.block hr hk g.upper hn hW)
 rw[hp] at hi'
 have hh:Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
   (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff:=by
  rw[←hm]
  exact⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
   fun _ h=>h.ge⟩
 exact cap_from_increment (k:=l) (D:=51000*s) (by positivity) hi' hh he ha
end
end
section
section
open ProximityPrize.Benchmark Koala73.Protocol Polynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
section
variable{E σ:Type} [Field E]
 {P J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→σ→E}
 {V U:Submodule E (MvPolynomial σ E)}{z y:K}{F:I→MvPolynomial σ E}
variable{p q:Polynomial (MvPolynomial σ E)}{w:Polynomial E}
 {i:ℕ}{c:E}{φ:MvPolynomial σ E →+* E}{m:ℕ}
variable{L:MvPolynomial σ E}{H:ℕ→MvPolynomial σ E}
variable{ρ:K →+* E}{v:E}
variable[Fintype σ]{G:Type} [Field G]{π:MvPolynomial σ E →+* G}
 {M:Motion E σ}{d:Derivation ℤ E E}
theorem mid_at_regular(hM:M.Regular d x)(hd:π M.D≠0)
  (hw:∀i<n,MvPolynomial.eval x (M.flow d i) =
   (MvPolynomial.eval x M.D)^i*w.coeff i)
  (hc:CoveredRows (RingHom.ker π) x M d w n)
  (h:∀i<n,π (p.coeff i)=((q.map π)*unwind π M.D (M.flow d) n).coeff i)
  (hp:p.natDegree≤234368)(hq:q.natDegree≤102332)(hw':w.natDegree≤132178)
  (hn:234520<n):
  LocalData (RingHom.ker π) x p q w (M.D^n) (rawError M d w n) n:=by
 refine⟨hq,?_,by omega,?_,rawError_zero hw,hc.enough,fun i hi=>
  cleared_convolution hd w i hi (h i hi)⟩
 · have h':(w.map (MvPolynomial.C (σ:=σ))).natDegree≤132178:=(natDegree_map_le ..).trans hw'
   exact(natDegree_sub_le ..).trans_lt (max_lt (hp.trans_lt (by omega))
    ((natDegree_mul_le ..).trans_lt (by omega)))
 · rw[map_pow]
   exact pow_ne_zero _ hM.unit
end
section
variable{E:Type} [Field E]
 {P J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{f:Family}{T:Finset K}{u:K→Fin 4→E}
 {V U:Submodule E (MvPolynomial (Fin 4) E)}{z y:K}{F:I→MvPolynomial (Fin 4) E}
variable{p q:Polynomial (MvPolynomial (Fin 4) E)}{w:Polynomial E}
 {i:ℕ}{c:E}  {m:ℕ}
variable{L:MvPolynomial (Fin 4) E}{H:ℕ→MvPolynomial (Fin 4) E}
variable{G:Type} [Field G]{π:MvPolynomial (Fin 4) E →+* G}
 {M:Motion E (Fin 4)}{d:Derivation ℤ E E}{ρ:K →+* E}{v:E}
variable{A₀ B₀:Polynomial G}{s:ℕ}{b:f.MidBasis}{c₀:G}
section
namespace MidReconstruction
variable(r:MidReconstruction π b ρ v M d n s)
def tp:=taylor (baseMap π v) r.num
def tq:=taylor (baseMap π v) r.den
theorem shifted_contact:
  Polynomial.X^n∣r.tp-r.tq*unwind π M.D (M.flow d) n:=by
 let U:=unwind π M.D (M.flow d) n
 have hh:r.tp-r.tq*U=C r.pair.A.leadingCoeff⁻¹ *
   (row π ρ v U b.P b.Q*r.pair.A+row π ρ v U b.R b.S*r.pair.B):=by
  simp only[tp,tq,num,den,Duo.mixP,Duo.mixQ,row,translate,A,B,back,
   map_add,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero,map_taylor,
   Polynomial.map_map]
  ring
 exact hh.symm ▸ dvd_mul_of_dvd_right r.pair.contact _
theorem shifted_grid(i:I):
  eval (baseMap π (nodeAt ρ v i)) r.tp =
   eval (baseMap π (nodeAt ρ v i)) r.tq*baseMap π (ρ (f.r i)):=by
 simp only[tp,tq,taylor_eval,nodeAt,map_sub,sub_add_cancel]
 change eval (((baseMap π).comp ρ) (P1.node i)) _ =
  eval (((baseMap π).comp ρ) (P1.node i)) _*((baseMap π).comp ρ) (f.r i)
 simp only[num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,eval_map_apply,
  b.left i (mem_univ _),b.right i (mem_univ _),map_mul]
 ring
theorem lifted_contact(h:LiftsPair π p q r.tp r.tq c₀)(i:ℕ)(hi:i<n):
  π (p.coeff i)=((q.map π)*unwind π M.D (M.flow d) n).coeff i:=by
 have he:=Polynomial.X_pow_dvd_iff.mp r.shifted_contact i hi
 rw[coeff_sub,sub_eq_zero] at he
 rw[←coeff_map,h.left,h.right,mul_assoc,coeff_C_mul,coeff_C_mul,he]
theorem lifted_grid(h:LiftsPair π p q r.tp r.tq c₀)(i:I):
  gridValue ρ v p i-gridValue ρ v q i*MvPolynomial.C (ρ (f.r i))∈RingHom.ker π:=by
 rw[RingHom.mem_ker,map_sub,map_mul,gridValue,gridValue,←eval_map_apply,←eval_map_apply,
  h.left,h.right,eval_mul,eval_mul,eval_C]
 change c₀*eval (baseMap π (nodeAt ρ v i)) r.tp -
  c₀*eval (baseMap π (nodeAt ρ v i)) r.tq*baseMap π (ρ (f.r i))=0
 rw[r.shifted_grid,mul_assoc,sub_self]
theorem sites{a₀:Fin 4}(h:LiftsPair π p q r.tp r.tq c₀)
  (hjet:JetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤37207)(hn:234520<n):
  Sites f (RingHom.ker π) (pool p q) T u (gridValue ρ v q):=by
 have hphy:=r.physical hjet.constant hjet.unit hjet.fresh (by omega:0<n) hs
 have hp:p.natDegree≤234368:=h.psize.trans (by rw[tp,natDegree_taylor];exact hphy.num)
 have hq:q.natDegree≤102332:=h.qsize.trans (by rw[tq,natDegree_taylor];exact hphy.den)
 apply local_sites (n:=n) hjet.inside _ (r.lifted_grid h)
 intro z hz
 have hw:=(hreg z hz).run (fun i=>(translate ρ v (f.g z)).coeff i)
  (by rw[hval];exact hjet.init _ hz)
  (translated_derivative hjet.constant hjet.unit (f.g z)) hjet.char
 have ho:=r.orbit.covers hjet.char (by omega:4≤n) (hx _ hz)
  (hreg z hz).unit hw (hsee _ hz)
 have hw':(translate ρ v (f.g z)).natDegree≤132178:=by
  rw[translate,natDegree_taylor]
  exact(natDegree_map_le ..).trans (b.capDegree (hjet.inside hz))
 exact⟨_,_,mid_at_regular (hreg z hz) r.orbit.denom hw ho (r.lifted_contact h) hp hq hw' hn⟩
end MidReconstruction
end
section
section
variable{k:Type} [Field k][Algebra k E][Algebra k G][Algebra E G]
 [IsScalarTower k E G]{θ:MvPolynomial (Fin 4) E →ₐ[E] G}
 {a₀:Fin 4}
namespace MidReconstruction
variable(r:MidReconstruction θ.toRingHom b ρ v M d n s)
theorem lifted_span(h:LiftsPair θ.toRingHom p q r.tp r.tq c₀):
  ∀g∈pool p q,c₀⁻¹*θ g∈tableSpace E r.A r.B:=by
 let L:=(LinearMap.mul E G c₀⁻¹).comp θ.toLinearMap
 change pool p q≤(tableSpace E r.A r.B).comap L
 apply Submodule.span_le.mpr
 rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
 · change c₀⁻¹*θ.toRingHom (p.coeff i)∈tableSpace E r.A r.B
   rw[←coeff_map,h.left,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tp,num,Duo.mixP,base_is]
   exact mix_in_table _ _ _ _ _ _ _
 · change c₀⁻¹*θ.toRingHom (q.coeff i)∈tableSpace E r.A r.B
   rw[←coeff_map,h.right,coeff_C_mul,←mul_assoc,inv_mul_cancel₀ h.unit,one_mul]
   rw[tq,den,Duo.mixQ,base_is]
   exact mix_in_table _ _ _ _ _ _ _
theorem cover_theta(hjet:JetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees θ.toRingHom M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker θ.toRingHom))
  (hs:s≤37207)(hn:234520<n):
  Covered (RingHom.ker θ.toRingHom) T u (coeffRank k r.A r.B):=by
 obtain⟨p,q,c,h⟩:=r.clear.lifts_pair r.tp r.tq
 apply(r.sites h hjet hval hreg hsee hx hs hn).cover _ (inv_ne_zero h.unit) (r.lifted_span h)
 refine⟨q.coeff 0,pool_right p q 0,?_⟩
 change θ.toRingHom (q.coeff 0)≠0
 rw[←coeff_map,h.right,coeff_C_mul,tq,taylor_coeff_zero]
 exact mul_ne_zero h.unit (r.unit hjet.fresh (by omega))
end MidReconstruction
end
section
variable{a₀:Fin 4}
variable{k₀:Type} [Field k₀][Algebra k₀ G]
theorem MidReconstruction.covered(r:MidReconstruction π b ρ v M d n s)
  (κ:k₀ →+* E)
  (hκ:∀c:k₀,baseMap π (κ c)=algebraMap k₀ G c)
  (hjet:JetData f ρ v d u T a₀ n)(hval:M.value=0)
  (hreg:∀z∈T,M.Regular d (u z))
  (hsee:∀z∈T,Sees π M r.deriv (u z))
  (hx:∀z∈T,u z∈MvPolynomial.zeroLocus E (RingHom.ker π))
  (hs:s≤37207)(hn:234520<n):
  Covered (RingHom.ker π) T u (coeffRank k₀ r.A r.B):=by
 letI:=κ.toAlgebra
 letI:=(baseMap π).toAlgebra
 letI:IsScalarTower k₀ E G:=IsScalarTower.of_algebraMap_eq fun a=>(hκ a).symm
 let θ₀:MvPolynomial (Fin 4) E →ₐ[E] G:={π with commutes':=fun _=>rfl}
 exact MidReconstruction.cover_theta (θ:=θ₀) (k:=k₀) r hjet hval hreg hsee hx hs hn
end
end
end
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem MidReconstruction.scalar_rank
  (g:MidReconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(scalarMotion d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hR:R∈RingHom.ker φ)(hR':ShortEq k R)
  (hcut:ChartBound k (RingHom.ker φ)
   ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ:=newPoint E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.old hd hc hι hf hp hr.bounds.2.2.1
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,ShortEq k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 3 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (scalarMotion d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change newPoint E H _ _ (MvPolynomial.X 0)=_
  rw[newPoint_var]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end
end
end Aster71
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitQuinticLocal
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
namespace Aster71.Pole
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
    (hu : 2*(u-3)+1 ≤ v) (hs : 76 ≤ s) (hv : v=62 ∨ v=76 ∨ v=84 ∨ 84 ≤ v) :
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

variable {f : Family} {basis : f.MidBasis} {ι : K →+* E} {u : E} {q : MidRate}

theorem Data.check (z : Data R a w) (d : Derivation ℤ E E) (basis : f.MidBasis)
    (ι : K →+* E) (u : E) (hq : q.Valid basis.d) (hn : 2*q.x ≤ n) :
    Section d R a w (q.x*q.x-basis.d*basis.d) (q.wt basis.d)
      ((mover d R).mid_check d basis ι u n q.x) := by
  have hd : basis.d ≤ q.x := by
    obtain ⟨hl,hx,_⟩ := hq.bounds
    omega
  have he : q.wt basis.d = q.x*q.x-basis.d*basis.d+2*q.x := by
    unfold MidRate.wt
    have := Nat.mul_le_mul hd hd
    omega
  rw [he]
  unfold Motion.mid_check Family.MidBasis.sourceL Family.MidBasis.sourceR
  exact square_bound (fun _ hi => z.defect d _ _ hi) (fun _ hi => z.defect d _ _ hi) hd hn

theorem Data.persist (z : Data R a w) (d : Derivation ℤ E E) (basis : f.MidBasis)
    (ι : K →+* E) (u : E) (hq : q.Valid basis.d) (hn : 2*q.x ≤ n) (i : ℕ) :
    Section d R a w (q.x*q.x-basis.d*basis.d+i) (q.wt basis.d+i)
      ((deriv d R)^[i] ((mover d R).mid_check d basis ι u n q.x)) :=
  Section.iterate (z.check d basis ι u hq hn) z i

end Aster71.Pole
end


/-! Normal forms and the chart on D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Pole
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
abbrev Slots (l : ℕ) := (B.Exps 253 × Fin (250*l+1)) ⊕ Fin (500*l+1)

abbrev inc (E : Type) [Field E] : Poly E →ₐ[E] MvPolynomial Y E :=
  rename (some : J → Y)

abbrev W (E : Type) [Field E] : MvPolynomial Y E := MvPolynomial.X none

abbrev V (R : Driver E) := inc E (last R) * W E

def flat (B : Box J) : B.Exps 253 := ⟨0,by simp [Box.mem,inside]⟩

def origin (B : Box J) (i : J) : B.Exps 253 := ⟨Finsupp.single i 1,by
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

theorem chart_mono (hl : 0 < l) {x : J →₀ ℕ} (hx : B.mem (253*n) x)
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

theorem chart_base (hl : 0 < l) (hs : WeightCap B.S (B.a*(253*n)) F)
    (ht : WeightCap B.T (B.b*(253*n)) F) (hr : r ≤ 250*l*n) :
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

theorem fits_limit {x : ℕ} (ha : 500*l*a ≤ 253*x)
    (hg : g+j*a ≤ n*(500*l)*a) (hu : n*(500*l)-j ≤ 500*l*o) :
    g ≤ x*(253*o) := by
  have h : n*(500*l) ≤ 500*l*o+j := by omega
  have ht := Nat.mul_le_mul_right a h
  rw [add_mul,mul_right_comm (500*l) o a] at ht
  have hz := Nat.mul_le_mul_right o ha
  rw [mul_comm 253 x,mul_assoc x] at hz
  omega

/-- Termwise graph lifting. The quotient map can take values in any
commutative ring satisfying the graph equation. -/
theorem section_lift {s v : ℕ} (hs : Speeds B l s v)
    (ha : 500*l*a ≤ 253*B.a) (hw : 500*l*w ≤ 253*B.b)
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
    have hz : WeightCap B.S (B.a*(253*p)) G := by
      rw [hs.first]
      exact ho.mono (fits_limit ha (by omega) hwidth)
    have hy : WeightCap B.T (B.b*(253*p)) G := by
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

theorem scaled_lift {s v : ℕ} (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=62 ∨ v=76 ∨ v=84 ∨ 84 ≤ v)
    {U : Type} [CommRing U] (φ : MvPolynomial Y E →+* U)
    (hW : φ (inc E (sep R)) * φ (W E) = φ (inc E (num d R)))
    (hf : Section d R (s/2) ((v+1)/2) e n F) :
    ∃ P, (chart B hs.pos R).lifts P (n+1) ∧
      φ (inc E (F^(500*l))) = φ (inc E (sep R)) ^ ((500*l)*e) * φ P := by
  have hp := Section.pow hf (500*l)
  rw [mul_comm (500*l) n] at hp
  refine section_lift B hs ?_ ?_ φ hW hp
  · rw [mul_comm 500 l,mul_assoc]
    exact (Nat.mul_le_mul_left l (show 500*(s/2) ≤ 253*s by omega)).trans
      (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hs.horizontal)
  · rw [mul_comm 500 l,mul_assoc]
    exact (Nat.mul_le_mul_left l (show 500*((v+1)/2) ≤ 253*v by omega)).trans
      (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hs.vertical)

end Aster71.Pole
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
namespace Aster71.Pole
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

end Aster71.Pole
end


/-! Filtered rank on the derivative graph. A layer with W exponent k
has the forced factor S^(2*k-m) when k is above m/2. Multiples of D in
this layer reduce to the preceding layer by D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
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

/-- D and A can use the wider allowance 280. S always fits in 253. -/
structure Room (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (D A S : Poly E) : Prop where
  pos : 0 < l
  nonzero : up Q D ≠ 0
  graph : pole Q * up Q D = up Q A
  den : up Q D ∈ level B l Q 280
  num : up Q A ∈ level B l Q 280
  lastSlot : up Q S ∈ level B l Q 253

theorem room (hs : Speeds B l s v) (hs' : 76 ≤ s) (hv : v=62 ∨ v=76 ∨ v=84 ∨ 84 ≤ v)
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
def width (m k : ℕ) := 253*(m-need m k)
def factor (Q : Ideal (Ext E)) (S : Poly E) (m k : ℕ) := pole Q ^ k * up Q S ^ need m k
def layer (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m z k : ℕ) :=
  times (factor Q S m k) (level B l Q (width m k + z))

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

/-- Products of chart slots, before collecting equal powers of W. -/
inductive Cover (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m : ℕ) :
    (Ext E ⧸ Q) → Prop
  | single (r j : ℕ) (x : Ext E ⧸ Q) (hr : 2*r+j ≤ m)
      (hx : x ∈ level B l Q (253*(m-j))) :
      Cover B l Q S m (pole Q ^ r * (up Q S * pole Q)^j * x)
  | add {x y : Ext E ⧸ Q} (hx : Cover B l Q S m x) (hy : Cover B l Q S m y) :
      Cover B l Q S m (x+y)

namespace Cover
theorem mul_single (hl : 0 < l) (hx : Cover B l Q S m x) (hr : 2*r+j ≤ n)
    (hy : y ∈ level B l Q (253*(n-j))) :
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

theorem collect (hl : 0 < l) (hS : up Q S ∈ level B l Q 253) (hx : Cover B l Q S m x) (z : ℕ) :
    x ∈ rows B l Q S m z m := by
  induction hx with
  | single r j u hr hu =>
    let k := r+j
    have hk : k ≤ m := by unfold k;omega
    have hj : need m k ≤ j := by unfold need k;omega
    let p := j-need m k
    have hj' : need m k+p=j := by unfold p;omega
    have hv := level_mul hl (level_pow hl (show up Q S ∈ level B l Q 253 from by
      exact hS) p) hu
    have hw : p*253+253*(m-j) ≤ width m k+z := by unfold width;omega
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
      (level_one B l Q (253*(500*l-j.val)))
    simpa [tile,V,up,pole] using h
  | inl z =>
    obtain ⟨p,i⟩ := z
    have hm : monomial p.val 1 ∈ B.frame E (B.a*253) (B.b*253) := by
      rw [Box.frame,mem_restrictSupport_iff]
      rw [support_monomial,ite_eq_right one_ne_zero,Finset.coe_singleton,Set.singleton_subset_iff]
      exact p.property
    have hz : up Q (monomial p.val 1) ∈ level B l Q (253*(500*l-0)) := by
      apply level_iff.mpr
      rw [Nat.sub_zero,←mul_assoc B.a 253,←mul_assoc B.b 253,Nat.mul_div_cancel _ (by omega : 0 < 500*l),
        Nat.mul_div_cancel _ (by omega : 0 < 500*l)]
      exact ⟨_,hm,rfl⟩
    have h := single (S:=last R) (m:=500*l) i.val 0 _ (by omega) hz
    simpa [tile,up,pole,mul_comm] using h

theorem polynomial (hl : 0 < l) {p : MvPolynomial (Slots B l) E} (hp : p.totalDegree ≤ n) :
    Cover B l Q (last R) (n*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile p)) := by
  refine degree_induct (fun k f =>
    Cover B l Q (last R) (k*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile f))) ?_ ?_ ?_ hp
  · intro k c
    have hh : up Q (C c) ∈ level B l Q (253*(k*(500*l)-0)) := by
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
    affineHilbertFunction ((B.chart E).pull (base Q)) (253*n) ≤ graphH B hl R Q n := by
  rw [← B.size_chart,graphH_rank]
  have hle : (B.view (base Q) (B.a*(253*n)) (B.b*(253*n))).map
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

end Aster71.Pole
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
namespace Aster71.Pole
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
    (∑ i ∈ range (n+n), (width (n+n) (i+1) : ℚ)) ≤ 253*3*((n+n:ℕ):ℚ)^2/4 := by
  rw [sum_range_add]
  have hf : (∑ i ∈ range n, (width (n+n) (i+1) : ℚ)) = n*(253*(n+n:ℚ)) := by
    have hh (i : ℕ) (hi : i ∈ range n) : width (n+n) (i+1) = 253*(n+n) := by
      have := mem_range.mp hi
      unfold width need
      omega
    rw [sum_congr rfl (fun i hi => Nat.cast_inj (R:=ℚ) |>.mpr (hh i hi)),sum_const,card_range,nsmul_eq_mul]
    push_cast
    rfl
  have ht : (∑ i ∈ range n, (width (n+n) (n+i+1) : ℚ)) =
      506*(∑ i ∈ range n, ((n:ℚ)-i-1)) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have he := mem_range.mp hi
    have hh : width (n+n) (n+i+1) = 506*(n-(i+1)) := by unfold width need;omega
    rw [hh,Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hf,ht,ramp_sum]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℚ) n]

/-- Bound the error of one long difference. Only finitely many initial
values can be off the Hilbert polynomial. -/
theorem difference (K : ℕ) {f : ℕ → ℕ} (hm : Monotone f) (hp : P.natDegree ≤ 2)
    (he : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) = (f n:ℚ)) :
    ∃ d : ℚ, ∀ n : ℕ, (f (n+K):ℚ) ≤ (f n:ℚ) + 2*P.coeff 2*(K:ℚ)*n + d := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  let D := fun n : ℕ => (f (n+K):ℚ) - f n - 2*P.coeff 2*(K:ℚ)*n
  let u := P.coeff 2 * (K:ℚ)^2 + P.coeff 1 * (K:ℚ)
  refine ⟨max u (∑ i ∈ range k, |D i|),fun n => ?_⟩
  by_cases h : n < k
  · have hh : |D n| ≤ ∑ i ∈ range k, |D i| :=
      single_le_sum (f:=fun i => |D i|) (fun _ _ => abs_nonneg _) (mem_range.mpr h)
    have hx := (le_abs_self (D n)).trans (hh.trans (le_max_right u _))
    unfold D at hx ⊢
    linarith only [hx]
  have h₁ := hk n (by omega)
  have h₂ := hk (n+K) (by omega)
  rw [←h₁,←h₂,eval_quad hp,eval_quad hp]
  push_cast
  have hh := le_max_left u (∑ i ∈ range k, |D i|)
  unfold u at hh ⊢
  linarith only [hh]

end Estimates


end Aster71.Pole
end
end UnitQuinticLocal
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitQuinticRoom
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {R : Driver E} {D A S F : Poly E} {Q : Ideal (Ext E)} {x y : Ext E ⧸ Q}
  {s v a w l m n i j k z r t c q : ℕ} {B : Box J}


/-- The extra equation only has to bound the cost of decreasing the
power of the pole. A coefficient can vanish on the entire surface. -/
def Relation (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (c : ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ 8 ∧ ∃ x ∈ level B l Q c, x ≠ 0 ∧
    ∃ f : ℕ → (Ext E ⧸ Q), (∀ i < q, f i ∈ level B l Q c) ∧
      pole Q ^ q * x = ∑ i ∈ range q, pole Q ^ i * f i

theorem simple_relation (hx : x ∈ level B l Q c) (hy : y ∈ level B l Q c)
    (hx' : x ≠ 0) (he : pole Q * x = y) : Relation B l Q c := by
  refine ⟨1,by decide,by decide,x,hx,hx',fun _ => y,fun _ _ => hy,?_⟩
  simp [he]

theorem Room.basic (h : Room B l Q D A S) : Relation B l Q 280 :=
  simple_relation h.den h.num h.nonzero h.graph

theorem Room.step (h : Room B l Q D A S) (hk : k+1 ≤ m) (hi : i ≤ k)
    (hx : x ∈ level B l Q (width m (k+1)+z)) (hy : y ∈ level B l Q c) :
    pole Q ^ i * y * (up Q S ^ need m (k+1) * x) ∈ rows B l Q S m (c+z) k := by
  let j := need m (k+1)-need m i
  have hsum : need m i+j = need m (k+1) := by unfold j need;omega
  have hn : j*253+(c+(width m (k+1)+z)) ≤ width m i + (c+z) := by
    unfold width j need
    omega
  have hm := level_mul h.pos (level_pow h.pos h.lastSlot j) (level_mul h.pos hy hx)
  apply inside_rows hi
  refine ⟨_,level_mono hn hm,?_⟩
  change factor Q S m i * _ = _
  rw [factor,←hsum,pow_add]
  ring

theorem Room.reduction (h : Room B l Q D A S) (hk : k+1 ≤ m) (h₀ : 8 ≤ k+1)
    (hx : x ∈ level B l Q (width m (k+1)+z)) (hq : 0 < q) (hq' : q ≤ 8)
    {f : ℕ → Ext E ⧸ Q} (hf : ∀ i < q, f i ∈ level B l Q c)
    (he : pole Q ^ q * y = ∑ i ∈ range q, pole Q ^ i * f i) :
    factor Q S m (k+1) * (y*x) ∈ rows B l Q S m (c+z) k := by
  have hr : factor Q S m (k+1) * (y*x) =
      pole Q ^ (k+1-q) * (pole Q ^ q*y) * (up Q S ^ need m (k+1)*x) := by
    rw [←mul_assoc (pole Q ^ (k+1-q)),←pow_add,Nat.sub_add_cancel (by omega : q ≤ k+1),factor]
    ring
  rw [hr,he,mul_sum,sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [←mul_assoc (pole Q ^ (k+1-q)),←pow_add]
  rw [mem_range] at hi
  exact h.step hk (by omega) hx (hf i hi)

theorem Room.clear (h : Room B l Q D A S) (hk : k ≤ 7) (hm : k ≤ m)
    (hx : x ∈ rows B l Q S m z k) :
    up Q D ^ 8 * x ∈ level B l Q (253*m+2240+z) := by
  have clear (i : ℕ) (hi : i ≤ 8) (hi' : i ≤ m) (y) (hy : y ∈ layer B l Q S m z i) :
      up Q D ^ 8 * y ∈ level B l Q (253*m+2240+z) := by
    obtain ⟨v,hv,rfl⟩ := hy
    change up Q D ^ 8 * (factor Q S m i*v) ∈ _
    have ht := level_mul h.pos (level_pow h.pos h.den (8-i)) <|
      level_mul h.pos (level_pow h.pos h.num i) <|
        level_mul h.pos (level_pow h.pos h.lastSlot (need m i)) hv
    have hu : up Q D ^ 8 * (factor Q S m i*v) =
        up Q D ^ (8-i)*(up Q A ^ i*(up Q S ^ (need m i)*v)) := by
      conv_lhs => lhs;rw [show 8=8-i+i by omega,pow_add]
      rw [←h.graph,mul_pow,factor]
      ring
    rw [hu]
    exact level_mono (by unfold width need;omega) ht
  induction k generalizing x with
  | zero =>
    rw [rows] at hx
    exact clear 0 (by decide) hm x hx
  | succ k ih =>
    rw [rows] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [mul_add]
    exact Submodule.add_mem _ (ih (by omega) (by omega) hu) (clear _ (by omega) hm _ hv)

theorem Room.bound [Q.IsPrime] (h : Room B l Q D A S) (hr : Relation B l Q c)
    (hk : k ≤ m) (z : ℕ) :
    finrank E (rows B l Q S m (c+z) k) +
        ∑ i ∈ range k, H B l Q (width m (i+1)+z) ≤
      H B l Q (253*m+2240+(c+z)) + ∑ i ∈ range k, H B l Q (width m (i+1)+(c+z)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h₀ : k ≤ 7
    · have hle : times (up Q D ^ 8) (rows B l Q S m (c+z) k) ≤
          level B l Q (253*m+2240+(c+z)) := by
        rintro _ ⟨x,hx,rfl⟩
        exact h.clear h₀ hk hx
      have hh := Submodule.finrank_mono hle
      rw [times_rank (pow_ne_zero 8 h.nonzero)] at hh
      exact Nat.add_le_add hh (sum_le_sum fun i _ => H_mono B l Q (by omega))
    obtain _|k := k
    · omega
    obtain ⟨q,hq,hq',x,hx,hx',f,hf,he⟩ := hr
    have step := residual_rank (M:=rows B l Q S m (c+z) k)
      (V:=level B l Q (width m (k+1)+(c+z)))
      (P:=level B l Q (width m (k+1)+z)) hx'
      (fun _ hy => level_mono (by omega) (level_mul h.pos hx hy))
      (fun _ hy => h.reduction hk (by omega) hy hq hq' hf he)
    have hb := ih k (by omega) (by omega)
    rw [rows,sum_range_succ,sum_range_succ]
    simp only [layer,H] at *
    omega

theorem Room.raw [Q.IsPrime] (h : Room B l Q D A (last R)) (hr : Relation B l Q c) (n z : ℕ) :
    graphH B h.pos R Q n + ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+c*z) ≤
      H B l Q (253*(n*(500*l))+2240+c*(z+1)) +
      ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+c*(z+1)) := by
  have hle : graph_view (B:=B) h.pos R Q n ≤
      rows B l Q (last R) (n*(500*l)) (c+c*z) (n*(500*l)) := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hu
    exact Cover.collect h.pos h.lastSlot (Cover.polynomial h.pos hp) _
  rw [graphH_rank,show c*(z+1)=c+c*z by ring]
  exact (Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans (h.bound hr le_rfl _)

theorem Room.telescope [Q.IsPrime] (h : Room B l Q D A (last R))
    (hr : Relation B l Q c) (n z : ℕ) :
    z*graphH B h.pos R Q n + ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)) ≤
      z*H B l Q (253*(n*(500*l))+2240+c*z) +
      ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+c*z) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hm := Nat.mul_le_mul_left z (H_mono B l Q
      (show 253*(n*(500*l))+2240+c*z ≤ 253*(n*(500*l))+2240+c*(z+1) by rw [Nat.mul_succ];omega))
    have hs := h.raw hr n z
    rw [Nat.succ_mul z,Nat.succ_mul z]
    omega

end Aster71.Pole
end
end UnitQuinticRoom
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
/- Pole geometry adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup.
Reparameterized for the 71.18 degree and rate bounds. -/
section UnitQuinticVolume
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q:ℕ}{B:Box J}
theorem H_diff(r:ℕ)(hl:0<l)(hd:dim (base Q)=2)(B:Box J):
  ∃d:ℚ, ∀t:ℕ,(H B l Q (t+r*(100*(500*l))):ℚ) ≤
   H B l Q t+(2*coeff (B.chart E) (base Q) 2*(100*(r:ℚ)+1)/(500*l:ℚ))*t+d:=by
 let P:=(B.chart E).pull (base Q)
 have hm:Monotone (affineHilbertFunction P):=by
  intro i j h
  unfold P
  rw[←H_chart hl,←H_chart hl]
  exact H_mono B l Q (Nat.mul_le_mul_right _ h)
 have hp:dim P=2:=((B.chart E).dimension (base Q)).trans hd
 obtain⟨d,h⟩:=difference (100*r+1) hm hp.le (eventually_eval_affineHilbertPolynomial P)
 refine⟨d,fun t=> ?_⟩
 let n:=t/(500*l)
 have h₁:n*(500*l)≤t:=Nat.div_mul_le_self ..
 have h₂:t<(n+1)*(500*l):=by
  rw[mul_comm]
  exact Nat.lt_mul_div_succ _ (by omega)
 have hu:=H_mono B l Q
  (show t+r*(100*(500*l))≤(n+(100*r+1))*(500*l) by
   calc
    _≤(n+1)*(500*l)+r*(100*(500*l)):=Nat.add_le_add_right h₂.le _
    _=_:=by ring)
 have hv:=H_mono B l Q h₁
 rw[H_chart hl] at hu hv
 let c:=coeff (B.chart E) (base Q) 2
 have hc:0≤c:=coeff_nonneg hd.le
 have ht:(n:ℚ)≤t/(500*l:ℚ):=by
  rw[le_div_iff₀ (by positivity)]
  exact_mod_cast h₁
 have hz:=mul_le_mul_of_nonneg_left ht (show 0≤2*c*(100*(r:ℚ)+1) by positivity)
 rw[←mul_div_assoc,mul_comm (2*c*(100*(r:ℚ)+1)) (t:ℚ),mul_div_assoc,mul_comm (t:ℚ)] at hz
 have h':=h n
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h'
 exact(Nat.cast_le.mpr hu).trans (h'.trans
  (add_le_add (add_le_add (Nat.cast_le.mpr hv) hz) le_rfl))
theorem fraction_bound(r:ℕ){N m n:ℕ}(hN:0<N)(hm:m=n*N)
  (h2:∃z,m=z+z){c d b u f:ℚ}(hc:0≤c)
  (hs:(100*N:ℚ)*f ≤
   (100*N:ℚ)*(c*(253*n+(100*(r:ℚ)+5):ℚ)^2+b*(253*n+(100*(r:ℚ)+5):ℚ)+u) +
   (2*c*(100*(r:ℚ)+1)/N)*(∑i∈range m,(width m (i+1):ℚ))+m*d):
  f≤((64013+380*(r:ℚ))*c)*(n:ℚ)^2 +
    (2*c*253*(100*(r:ℚ)+5)+b*253+d/100)*(n:ℚ) +
    (c*(100*(r:ℚ)+5)^2+b*(100*(r:ℚ)+5)+u):=by
 have hw:(∑i∈range m,(width m (i+1):ℚ))≤253*3*(m:ℚ)^2/4:=by
  obtain⟨z,hz⟩:=h2
  rw[hz]
  exact area z
 have ht:=mul_le_mul_of_nonneg_left hw (show 0≤2*c*(100*(r:ℚ)+1)/(N:ℚ) by positivity)
 apply le_of_mul_le_mul_left _ (by positivity:0<(100*N:ℚ))
 refine hs.trans ?_
 refine(add_le_add (add_le_add le_rfl ht) le_rfl).trans ?_
 rw[hm,Nat.cast_mul]
 have he:(2*c*(100*(r:ℚ)+1)/N)*(253*3*((n:ℚ)*N)^2/4) =
   2*c*(100*(r:ℚ)+1)*253*3*(n:ℚ)^2*N/4:=by
  field_simp
 <;>ring
 rw[he]
 linarith only[show 0≤c*(n:ℚ)^2*N by positivity,show 0≤c*r*(n:ℚ)^2*N by positivity]
theorem Room.estimate[Q.IsPrime](h:Room B l Q D A (last R))
  (hrel:Relation B l Q r)(hd:dim (base Q)=2):
  ∃a b:ℚ, ∀ᶠ n:ℕ in atTop,(graphH B h.pos R Q n:ℚ) ≤
   ((64013+380*(r:ℚ))*coeff (B.chart E) (base Q) 2)*(n:ℚ)^2+a*n+b:=by
 let N:=500*l
 let T:=100*N
 let p:=affineHilbertPolynomial ((B.chart E).pull (base Q))
 let c:=coeff (B.chart E) (base Q) 2
 have hc:0≤c:=coeff_nonneg hd.le
 have hp:p.natDegree≤2:=((B.chart E).dimension _).trans_le hd.le
 have hl:=h.pos
 have hN:0<N:=by unfold N;omega
 obtain⟨d,hf⟩:=H_diff r h.pos hd B
 refine⟨2*c*253*(100*(r:ℚ)+5)+p.coeff 1*253+d/100,
  c*(100*(r:ℚ)+5)^2+p.coeff 1*(100*(r:ℚ)+5)+p.coeff 0,?_⟩
 obtain⟨r',hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial
  ((B.chart E).pull (base Q)))
 filter_upwards [eventually_ge_atTop r'] with n hn
 let m:=n*N
 have hm:∃z,m=z+z:=⟨n*(250*l),by unfold m N;ring⟩
 refine fraction_bound r (N:=N) (m:=m) hN rfl hm hc ?_
 have ht:=h.telescope hrel n T
 have hv:(H B l Q (253*m+2240+r*T):ℚ) ≤
   c*(253*n+(100*(r:ℚ)+5):ℚ)^2+p.coeff 1*(253*n+(100*(r:ℚ)+5):ℚ)+p.coeff 0:=by
  have hle:253*m+2240+r*T≤(253*n+(100*r+5))*(500*l):=by
   rw[show(253*n+(100*r+5))*(500*l)=253*m+5*(500*l)+r*T by unfold m T N;ring]
   omega
  refine(Nat.cast_le.mpr (H_mono B l Q hle)).trans ?_
  rw[H_chart h.pos,←hr _ (show r'≤253*n+(100*r+5) by omega),eval_quad hp]
  push_cast
  exact le_rfl
 have hsum:(∑i∈range m,(H B l Q (width m (i+1)+r*T):ℚ)) ≤
   ∑i∈range m,((H B l Q (width m (i+1)):ℚ) +
    (2*c*(100*(r:ℚ)+1)/(N:ℚ))*(width m (i+1):ℚ)+d):=by
  refine sum_le_sum fun i hi=> ?_
  have h':=hf (width m (i+1))
  simpa only[T,N,Nat.cast_mul,Nat.cast_ofNat] using h'
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
 have ht':(T:ℚ)*graphH B h.pos R Q n+(∑i∈range m,(H B l Q (width m (i+1)):ℚ)) ≤
   T*(H B l Q (253*m+2240+r*T):ℚ) +
   ∑i∈range m,(H B l Q (width m (i+1)+r*T):ℚ):=by
  exact_mod_cast ht
 have hv':=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℚ) T)
 rw[show(100:ℚ)*N=T by unfold T;push_cast;rfl]
 linarith only[ht',hsum,hv']
theorem Room.upper[Q.IsPrime](h:Room B l Q D A (last R))
  (hrel:Relation B l Q r)(hd:dim (base Q)=2)(hq:dim Q=2):
  coeff (chart B h.pos R) Q 2≤(64013+380*(r:ℚ))*coeff (B.chart E) (base Q) 2:=by
 obtain⟨a,b,he⟩:=h.estimate hrel hd
 let I:=(chart B h.pos R).pull Q
 have hi:(affineHilbertPolynomial I).natDegree≤2:=
  ((chart B h.pos R).dimension Q).trans_le hq.le
 apply coeff_quad_le hi (b:=a) (c:=b)
 filter_upwards [he,eventually_eval_affineHilbertPolynomial I] with n hn hl
 rw[hl]
 exact hn
theorem lower(hl:0<l)(B:Box J)(R:Driver E)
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
end Aster71.Pole
end
end UnitQuinticVolume
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
/-- A step costs r times the average fee and drops at least r powers.
The degree q is allowed to be larger than the number of positions dropped. -/
structure Jump(B:Box J) (l:ℕ) (Q:Ideal (Ext E)) (q r δ:ℕ) where
 positive:0<r
 bound:r≤q
 top:Ext E ⧸ Q
 near:top∈level B l Q (r*δ)
 live:top≠0
 lower:ℕ→Ext E ⧸ Q
 slots:∀i≤q-r,lower i∈level B l Q (r*δ)
 drop:pole Q^q*top= ∑i∈range (q-r+1),pole Q^i*lower i
/-- Use all powers below the actual degree, at a common level.
Index k includes the term of degree k. -/
def pool(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(t:ℕ):
  ℕ→ Submodule E (Ext E ⧸ Q)
 | 0=>level B l Q t
 | k+1=>pool B l Q t k⊔times (pole Q^(k+1)) (level B l Q t)
instance pool_finite:FiniteDimensional E (pool B l Q t k):=by
 induction k with
 | zero=>rw[pool];infer_instance
 | succ k ih=>rw[pool];infer_instance
theorem pool_base:level B l Q t≤pool B l Q t k:=by
 induction k with
 | zero=>rw[pool]
 | succ k ih=>rw[pool];exact ih.trans le_sup_left
theorem pool_term(hi:i≤k)(hx:x∈level B l Q t):
  pole Q^i*x∈pool B l Q t k:=by
 induction k with
 | zero=>rw[show i=0 by omega,pow_zero,one_mul,pool];exact hx
 | succ k ih=>
  rw[pool]
  by_cases ht:i=k+1
  · subst i
    exact Submodule.mem_sup_right ⟨x,hx,rfl⟩
  exact Submodule.mem_sup_left (ih (by omega))
theorem pool_induction(hx:x∈pool B l Q t k)(P:Ext E ⧸ Q→ Prop)
  (base:∀i≤k, ∀y∈level B l Q t,P (pole Q^i*y))
  (add:∀x y,P x→ P y→ P (x+y)):P x:=by
 induction k generalizing x with
 | zero=>
  rw[pool] at hx
  simpa only[pow_zero,one_mul] using base 0 le_rfl x hx
 | succ k ih=>
  rw[pool] at hx
  obtain⟨y,hy,z,⟨u,hu,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hx
  exact add _ _ (ih hy (fun i hi=>base i (by omega))) (base _ le_rfl u hu)
theorem pool_mono(h:t≤n):pool B l Q t k≤pool B l Q n k:=by
 intro x hx
 refine pool_induction hx (fun y=>y∈pool B l Q n k) ?_
  (fun _ _ hx hy=>Submodule.add_mem _ hx hy)
 exact fun i hi y hy=>pool_term hi (level_mono h hy)
theorem pool_mul(hl:0<l)(hx:x∈pool B l Q t k)(hy:y∈level B l Q n):
  y*x∈pool B l Q (n+t) k:=by
 refine pool_induction hx (fun z=>y*z∈pool B l Q (n+t) k) ?_
  (fun _ _ ha hb=>by rw[mul_add];exact Submodule.add_mem _ ha hb)
 intro i hi z hz
 rw[mul_left_comm]
 exact pool_term hi (level_mul hl hy hz)
/-- The term W^(j+r) either remains below q or reduces to powers at most j. -/
theorem Jump.advance(h:Jump B l Q q r δ)(hl:0<l)
  (hx:x∈pool B l Q t (q-1)):
  pole Q^r*(h.top*x)∈pool B l Q (r*δ+t) (q-1):=by
 refine pool_induction hx (fun z=>pole Q^r*(h.top*z)∈pool B l Q (r*δ+t) (q-1))
  ?_ (fun _ _ ha hb=>by rw[mul_add,mul_add];exact Submodule.add_mem _ ha hb)
 intro i hi y hy
 by_cases hlow:i+r<q
 · rw[show pole Q^r*(h.top*(pole Q^i*y))=pole Q^(i+r)*(h.top*y) by rw[pow_add];ring]
   exact pool_term (by omega) (level_mul hl h.near hy)
 have he:pole Q^r*(h.top*(pole Q^i*y)) =
   pole Q^(i+r-q)*(pole Q^q*h.top)*y:=by
  rw[←mul_assoc (pole Q^(i+r-q)),←pow_add,Nat.sub_add_cancel (by omega:q≤ i+r),pow_add]
  ring
 rw[he,h.drop,mul_sum,sum_mul]
 apply Submodule.sum_mem
 intro j hj
 have hh:=mem_range.mp hj
 have hq:=h.bound
 rw[←mul_assoc (pole Q^(i+r-q)),←pow_add,mul_assoc]
 exact pool_term (by omega) (level_mul hl (h.slots j (by omega)) hy)
def count(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(q t:ℕ):=
 finrank E (pool B l Q t (q-1))
theorem count_mono(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(q:ℕ):
  Monotone (count B l Q q):=fun _ _ h=>Submodule.finrank_mono (pool_mono h)
theorem count_low:H B l Q t≤count B l Q q t:=Submodule.finrank_mono pool_base
theorem clear(h:Room B l Q D A S)(hx:x∈pool B l Q t (q-1)):
  up Q D^q*x∈level B l Q (t+280*q):=by
 refine pool_induction hx (fun z=>up Q D^q*z∈level B l Q (t+280*q)) ?_
  (fun _ _ ha hb=>by rw[mul_add];exact Submodule.add_mem _ ha hb)
 intro i hi y hy
 have hi':i≤q:=by omega
 have hu:=level_mul h.pos (level_pow h.pos h.den (q-i))
  (level_mul h.pos (level_pow h.pos h.num i) hy)
 have he:up Q D^q*(pole Q^i*y)=up Q D^(q-i)*(up Q A^i*y):=by
  conv_lhs=>lhs;rw[←Nat.sub_add_cancel hi',pow_add]
  rw[←h.graph,mul_pow]
  ring
 rw[he]
 exact level_mono (by omega) hu
theorem count_high[Q.IsPrime](h:Room B l Q D A S):
  count B l Q q t≤H B l Q (t+280*q):=by
 have hs:times (up Q D^q) (pool B l Q t (q-1))≤level B l Q (t+280*q):=by
  rintro _ ⟨x,hx,rfl⟩
  exact clear h hx
 have hh:=Submodule.finrank_mono hs
 rw[times_rank (pow_ne_zero q h.nonzero)] at hh
 exact hh
end Aster71.Pole.Cluster
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
/-- One block starts at index k*r. Covering up to r original columns is
possible because the pool contains every degree from 0 through q−1. -/
def strand(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(q r m z k:ℕ):=
 times (factor Q S m (k*r)) (pool B l Q (width m (k*r)+z) (q-1))
def bands(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(q r m z:ℕ):
  ℕ→ Submodule E (Ext E ⧸ Q)
 | 0=>strand B l Q S q r m z 0
 | k+1=>bands B l Q S q r m z k⊔strand B l Q S q r m z (k+1)
instance strand_finite:FiniteDimensional E (strand B l Q S q r m z k):=by
 unfold strand
 infer_instance
instance bands_finite:FiniteDimensional E (bands B l Q S q r m z k):=by
 induction k with
 | zero=>rw[bands];infer_instance
 | succ k ih=>rw[bands];infer_instance
theorem inside(hi:i≤k):strand B l Q S q r m z i≤bands B l Q S q r m z k:=by
 induction k with
 | zero=>rw[show i=0 by omega,bands]
 | succ k ih=>
  rw[bands]
  by_cases he:i=k+1
  · rw[he];exact le_sup_right
  exact(ih (by omega)).trans le_sup_left
theorem offset (hi : i ≤ j) (hj : j ≤ m) (z : ℕ) :
    (need m j-need m i)*253 + (width m j+z) = width m i+z := by
  unfold width need
  omega
theorem align(hi:i≤j)(Q:Ideal (Ext E))(S:Poly E)(m:ℕ)(x:Ext E ⧸ Q):
  factor Q S m i*(up Q S^(need m j-need m i)*(pole Q^(j-i)*x)) =
   factor Q S m j*x:=by
 have hw:pole Q^i*pole Q^(j-i)=pole Q^j:=by rw[←pow_add,Nat.add_sub_of_le hi]
 have hv:up Q S^need m i*up Q S^(need m j-need m i)=up Q S^need m j:=by
  rw[←pow_add,Nat.add_sub_of_le (by unfold need;omega)]
 unfold factor
 rw[←hw,←hv]
 ring
theorem layer_inside(h:Room B l Q D A S)(jump:Jump B l Q q r δ)(hi:i≤ m):
  layer B l Q S m z i≤ strand B l Q S q r m z (i/r):=by
 rintro _ ⟨x,hx,rfl⟩
 have hdiv:i/r*r≤ i:=Nat.div_mul_le_self ..
 have hrem:i-i/r*r<r:=by
  have he:=Nat.mod_add_div i r
  have hh:=Nat.mod_lt i jump.positive
  rw[Nat.mul_comm (i/r) r]
  omega
 refine⟨up Q S^(need m i-need m (i/r*r))*(pole Q^(i-i/r*r)*x),?_,
  align hdiv _ _ _ _⟩
 rw[←offset hdiv hi z]
 have hq:=jump.bound
 exact pool_mul h.pos (pool_term (by omega) hx) (level_pow h.pos h.lastSlot _)
theorem rows_inside(h:Room B l Q D A S)(jump:Jump B l Q q r δ)(hk:k≤ m):
  rows B l Q S m z k≤bands B l Q S q r m z (m/r):=by
 have hs (i) (hi:i≤ m):layer B l Q S m z i≤bands B l Q S q r m z (m/r):=
  (layer_inside h jump hi).trans (inside (Nat.div_le_div_right hi))
 induction k with
 | zero=>rw[rows];exact hs _ hk
 | succ k ih=>rw[rows];exact sup_le (ih (by omega)) (hs _ hk)
theorem fold_down(h:Room B l Q D A S)(jump:Jump B l Q q r δ)(hk:(k+1)*r≤ m)
  (hx:x∈pool B l Q (width m ((k+1)*r)+z) (q-1)):
  factor Q S m ((k+1)*r)*(jump.top*x)∈bands B l Q S q r m (r*δ+z) k:=by
 have hle:k*r≤(k+1)*r:=Nat.mul_le_mul_right _ (by omega)
 have hd:(k+1)*r-k*r=r:=by rw[Nat.succ_mul,Nat.add_sub_cancel_left]
 apply inside le_rfl
 refine⟨up Q S^(need m ((k+1)*r)-need m (k*r))*(pole Q^((k+1)*r-k*r)*(jump.top*x)),
  ?_,align hle _ _ _ _⟩
 rw[←offset hle hk (r*δ+z),hd,show width m ((k+1)*r)+(r*δ+z) =
  r*δ+(width m ((k+1)*r)+z) by omega]
 exact pool_mul h.pos (jump.advance h.pos hx) (level_pow h.pos h.lastSlot _)
theorem zeroth(B:Box J)(l:ℕ)(Q:Ideal (Ext E))(S:Poly E)(q r m z:ℕ):
  bands B l Q S q r m z 0=pool B l Q (253*m+z) (q-1):=by
 have he:LinearMap.mul E (Ext E ⧸ Q) 1=LinearMap.id:=by ext;simp
 simp[bands,strand,factor,times,width,need,he]
end Aster71.Pole.Cluster
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
theorem bound[Q.IsPrime](h:Room B l Q D A S)(jump:Jump B l Q q r δ)
  (hk:k*r≤ m)(z:ℕ):
  finrank E (bands B l Q S q r m (r*δ+z) k) +
   ∑i∈range k,count B l Q q (width m ((i+1)*r)+z) ≤
  count B l Q q (253*m+(r*δ+z)) +
   ∑i∈range k,count B l Q q (width m ((i+1)*r)+(r*δ+z)):=by
 induction k with
 | zero=>rw[zeroth];exact le_rfl
 | succ k ih=>
  have hh:=ih ((Nat.mul_le_mul_right r (Nat.le_succ _)).trans hk)
  have step:=residual_rank (M:=bands B l Q S q r m (r*δ+z) k)
   (V:=pool B l Q (width m ((k+1)*r)+(r*δ+z)) (q-1))
   (P:=pool B l Q (width m ((k+1)*r)+z) (q-1))
   (x:=factor Q S m ((k+1)*r)) jump.live
   (fun _ hy=>pool_mono (by omega) (pool_mul h.pos hy jump.near))
   (fun _ hy=>fold_down h jump hk hy)
  rw[bands,sum_range_succ,sum_range_succ]
  simp only[strand,count] at hh ⊢
  omega
theorem raw[Q.IsPrime](h:Room B l Q D A (last R))(jump:Jump B l Q q r δ)
  {n m:ℕ}(hm:m=n*(500*l))(z:ℕ):
  graphH B h.pos R Q n +
   ∑i∈range (m/r),count B l Q q (width m ((i+1)*r)+r*δ*z) ≤
  count B l Q q (253*m+r*δ*(z+1)) +
   ∑i∈range (m/r),count B l Q q (width m ((i+1)*r)+r*δ*(z+1)):=by
 have hle:graph_view (B:=B) h.pos R Q n ≤
   bands B l Q (last R) q r m (r*δ+r*δ*z) (m/r):=by
  refine le_trans ?_ (rows_inside h jump le_rfl)
  subst m
  rintro _ ⟨u,hu,rfl⟩
  obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hu
  exact Cover.collect h.pos h.lastSlot (Cover.polynomial h.pos hp) _
 rw[graphH_rank,show r*δ*(z+1)=r*δ+r*δ*z by ring]
 exact(Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans
  (bound h jump (Nat.div_mul_le_self m r) _)
theorem telescope[Q.IsPrime](h:Room B l Q D A (last R))(jump:Jump B l Q q r δ)
  {n m:ℕ}(hm:m=n*(500*l))(z:ℕ):
  z*graphH B h.pos R Q n +
   ∑i∈range (m/r),count B l Q q (width m ((i+1)*r)) ≤
  z*count B l Q q (253*m+r*δ*z) +
   ∑i∈range (m/r),count B l Q q (width m ((i+1)*r)+r*δ*z):=by
 induction z with
 | zero=>simp
 | succ z ih=>
  have hu:=Nat.mul_le_mul_left z (count_mono B l Q q
   (show 253*m+r*δ*z≤253*m+r*δ*(z+1) by rw[Nat.mul_succ];omega))
  have hs:=raw h jump hm z
  rw[Nat.succ_mul z,Nat.succ_mul z]
  omega
/-- Eliminate the auxiliary ranks by clearing one fixed power of D.
The shift is incurred once at each endpoint, independent of the number of groups. -/
theorem bill[Q.IsPrime](h:Room B l Q D A (last R))(jump:Jump B l Q q r δ)
  {n m c:ℕ}(hm:m=n*(500*l))(z:ℕ)(hc:r*δ*z+280*q≤c):
  z*graphH B h.pos R Q n + ∑i∈range (m/r),H B l Q (width m ((i+1)*r)) ≤
  z*H B l Q (253*m+c) + ∑i∈range (m/r),H B l Q (width m ((i+1)*r)+c):=by
 have hh (u:ℕ):count B l Q q (u+r*δ*z)≤H B l Q (u+c):=
  (count_high h).trans (H_mono B l Q (by omega))
 refine le_trans (Nat.add_le_add_left (sum_le_sum (fun i _=>count_low (q:=q))) _) ?_
 exact(telescope h jump hm z).trans (Nat.add_le_add (Nat.mul_le_mul_left z (hh _))
  (sum_le_sum fun _ _=>hh _))
end Aster71.Pole.Cluster
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
/-- The kth paid group is attached to the *right* endpoint of the
preceding r positions. The group at zero is paid separately. -/
theorem endpoints(m r k:ℕ):
  r*(∑i∈range k,width m ((i+1)*r))≤ ∑i∈range (k*r),width m (i+1):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[sum_range_succ,Nat.mul_add,Nat.succ_mul,sum_range_add]
  refine Nat.add_le_add ih ?_
  rw[show r*width m (k*r+r)=∑_i∈range r,width m (k*r+r) by simp]
  apply sum_le_sum
  intro i hi
  have hh:=mem_range.mp hi
  unfold width need
  omega
theorem right_area(m r:ℕ):
  (r:ℚ)*(∑i∈range (m/r),(width m ((i+1)*r):ℚ)) ≤
   ∑i∈range m,(width m (i+1):ℚ):=by
 have hh:=(endpoints m r (m/r)).trans
  (sum_le_sum_of_subset (range_mono (Nat.div_mul_le_self m r)))
 exact_mod_cast hh
theorem enlarged(hr:0<r)(q δ:ℕ):
  100*((r*δ*(100*q+1)+q:ℕ):ℚ)+1 ≤
   (100*(δ:ℚ)+1)*r*((100*q+1:ℕ):ℚ):=by
 have hh:(1:ℚ)≤r:=by exact_mod_cast (show 1≤r from hr)
 push_cast
 linarith only[mul_le_mul_of_nonneg_right hh (by positivity:0≤100*(q:ℚ)+1)]
theorem absorb(hr:0<r)(hN:0<n)(δ q m:ℕ){c:ℚ}(hc:0≤c):
  (2*c*(100*((r*δ*(100*q+1)+q:ℕ):ℚ)+1)/n) *
    (∑i∈range (m/r),(width m ((i+1)*r):ℚ)) ≤
  ((100*q+1:ℕ):ℚ) *
    ((2*c*(100*(δ:ℚ)+1)/n) * ∑i∈range m,(width m (i+1):ℚ)):=by
 have hh:=mul_le_mul_of_nonneg_left (enlarged hr q δ) (show 0≤2*c by positivity)
 have he:=div_le_div_of_nonneg_right hh (show(0:ℚ)≤n by positivity)
 refine(mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
 calc
  _=((100*q+1:ℕ):ℚ)*((2*c*(100*(δ:ℚ)+1)/n) *
     ((r:ℚ) * ∑i∈range (m/r),(width m ((i+1)*r):ℚ))):=by ring
  _≤_:=mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left (right_area m r) (by positivity)) (by positivity)
theorem divide(hr:0<r)(hN:0<n)(δ q m:ℕ){c d f g:ℚ}(hc:0≤c)
  (hs:((100*n*(100*q+1):ℕ):ℚ)*f≤((100*n*(100*q+1):ℕ):ℚ)*g+
   (2*c*(100*((r*δ*(100*q+1)+q:ℕ):ℚ)+1)/n)*(∑i∈range (m/r),(width m ((i+1)*r):ℚ)) +
   ((m/r:ℕ):ℚ)*d):
  (100*n:ℚ)*f≤(100*n:ℚ)*g +
   (2*c*(100*(δ:ℚ)+1)/n)*(∑i∈range m,(width m (i+1):ℚ))+m*|d| := by
 have hu:((m/r:ℕ):ℚ)*d≤((100*q+1:ℕ):ℚ)*(m*|d|):=by
  rw[←mul_assoc]
  refine(mul_le_mul_of_nonneg_left (le_abs_self d) (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ((Nat.div_le_self m r).trans
   (Nat.le_mul_of_pos_left m (Nat.succ_pos (100*q))))) (abs_nonneg _)
 have hb:=(hs.trans (add_le_add (add_le_add le_rfl (absorb hr hN δ q m hc)) hu))
 apply le_of_mul_le_mul_left _ (by positivity:(0:ℚ)<((100*q+1:ℕ):ℚ))
 push_cast at hb ⊢
 linarith only[hb]
theorem leading(δ:ℕ){N m n:ℕ}(hN:0<N)(hm:m=n*N)
  (h2:∃z,m=z+z){c d a b u f:ℚ}(hc:0≤c)
  (hs:(100*N:ℚ)*f ≤
   (100*N:ℚ)*(c*(253*n+a:ℚ)^2+b*(253*n+a:ℚ)+u) +
   (2*c*(100*(δ:ℚ)+1)/N)*(∑i∈range m,(width m (i+1):ℚ))+m*d):
  f≤((64013+380*(δ:ℚ))*c)*(n:ℚ)^2 +
    (2*c*253*a+b*253+d/100)*(n:ℚ)+(c*a^2+b*a+u):=by
 have hw:(∑i∈range m,(width m (i+1):ℚ))≤253*3*(m:ℚ)^2/4:=by
  obtain⟨z,hz⟩:=h2
  rw[hz]
  exact area z
 have ht:=mul_le_mul_of_nonneg_left hw (show 0≤2*c*(100*(δ:ℚ)+1)/(N:ℚ) by positivity)
 apply le_of_mul_le_mul_left _ (by positivity:0<(100*N:ℚ))
 refine hs.trans ?_
 refine(add_le_add (add_le_add le_rfl ht) le_rfl).trans ?_
 rw[hm,Nat.cast_mul]
 have he:(2*c*(100*(δ:ℚ)+1)/N)*(253*3*((n:ℚ)*N)^2/4) =
   2*c*(100*(δ:ℚ)+1)*253*3*(n:ℚ)^2*N/4:=by
  field_simp
 <;>ring
 rw[he]
 linarith only[show 0≤c*(n:ℚ)^2*N by positivity,show 0≤c*δ*(n:ℚ)^2*N by positivity]
end Aster71.Pole.Cluster
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
/-- A long telescope absorbs the single denominator-clearance shift.
The degree of the auxiliary relation occurs only in lower-order terms. -/
theorem estimate[Q.IsPrime](h:Room B l Q D A (last R))
  (jump:Jump B l Q q r δ)(hd:dim (base Q)=2):
  ∃a b:ℚ, ∀ᶠ n:ℕ in atTop,(graphH B h.pos R Q n:ℚ) ≤
   ((64013+380*(δ:ℚ))*coeff (B.chart E) (base Q) 2)*(n:ℚ)^2+a*n+b:=by
 let N:=500*l
 let T:=100*N*(100*q+1)
 let K:=r*δ*(100*q+1)+q
 let C₀:=K*(100*N)
 let p:=affineHilbertPolynomial ((B.chart E).pull (base Q))
 let c:=coeff (B.chart E) (base Q) 2
 let b:ℚ:=100*K
 have hc:0≤c:=coeff_nonneg hd.le
 have hp:p.natDegree≤2:=((B.chart E).dimension _).trans_le hd.le
 have hl:=h.pos
 have hN:0<N:=by unfold N;omega
 have hs:r*δ*T+280*q≤C₀:=by
  have he:C₀=r*δ*T+(100*N)*q:=by unfold C₀ K T;ring
  rw[he]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right q (by unfold N;omega)) _
 obtain⟨d,hf⟩:=H_diff K h.pos hd B
 refine⟨2*c*253*b+p.coeff 1*253+|d|/100,c*b^2+p.coeff 1*b+p.coeff 0,?_⟩
 obtain⟨r',hr⟩:=eventually_atTop.1 (eventually_eval_affineHilbertPolynomial
  ((B.chart E).pull (base Q)))
 filter_upwards [eventually_ge_atTop r'] with n hn
 let m:=n*N
 have hm:∃z,m=z+z:=⟨n*(250*l),by unfold m N;ring⟩
 refine leading δ (N:=N) (m:=m) hN rfl hm hc ?_
 refine divide jump.positive hN δ q m hc ?_
 have hbill:=bill h jump (n:=n) (m:=m) rfl T hs
 have hv:(H B l Q (253*m+C₀):ℚ) ≤
   c*(253*n+b:ℚ)^2+p.coeff 1*(253*n+b:ℚ)+p.coeff 0:=by
  rw[show 253*m+C₀=(253*n+100*K)*(500*l) by unfold m C₀ N;ring,
   H_chart h.pos,←hr _ (show r'≤253*n+100*K by omega),eval_quad hp]
  push_cast
  exact le_rfl
 have hsum:(∑i∈range (m/r),(H B l Q (width m ((i+1)*r)+C₀):ℚ)) ≤
   ∑i∈range (m/r),((H B l Q (width m ((i+1)*r)):ℚ) +
    (2*c*(100*(K:ℚ)+1)/(N:ℚ))*(width m ((i+1)*r):ℚ)+d):=by
  refine sum_le_sum fun i hi=> ?_
  have h':=hf (width m ((i+1)*r))
  simpa only[C₀,N,Nat.cast_mul,Nat.cast_ofNat] using h'
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
 have ht:(T:ℚ)*graphH B h.pos R Q n +
   (∑i∈range (m/r),(H B l Q (width m ((i+1)*r)):ℚ)) ≤
   T*(H B l Q (253*m+C₀):ℚ) +
   ∑i∈range (m/r),(H B l Q (width m ((i+1)*r)+C₀):ℚ):=by
  exact_mod_cast hbill
 have hv':=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℚ) T)
 change (T:ℚ)*graphH B h.pos R Q n ≤
  T*(c*(253*n+b:ℚ)^2+p.coeff 1*(253*n+b:ℚ)+p.coeff 0) +
  (2*c*(100*(K:ℚ)+1)/(N:ℚ))*(∑i∈range (m/r),(width m ((i+1)*r):ℚ)) +
  ((m/r:ℕ):ℚ)*d
 linarith only[ht,hsum,hv']
theorem upper[Q.IsPrime](h:Room B l Q D A (last R))
  (jump:Jump B l Q q r δ)(hd:dim (base Q)=2)(hq:dim Q=2):
  coeff (chart B h.pos R) Q 2≤(64013+380*(δ:ℚ))*coeff (B.chart E) (base Q) 2:=by
 obtain⟨a,b,he⟩:=estimate h jump hd
 let I:=(chart B h.pos R).pull Q
 have hi:(affineHilbertPolynomial I).natDegree≤2:=
  ((chart B h.pos R).dimension Q).trans_le hq.le
 apply coeff_quad_le hi (b:=a) (c:=b)
 filter_upwards [he,eventually_eval_affineHilbertPolynomial I] with n hn hl
 rw[hl]
 exact hn
end Aster71.Pole.Cluster
end
end
section
/- Uses the graph spaces and rank method of espitau, Proximity Prize
submission #1015, a12a547da9757db47b87bd1545a094bec36fa519, as adapted
in QuinticLocal18, QuinticRoom18 and QuinticVolume18 of #1020.
The grouping by root multiplicity is specific to this argument. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole.Cluster
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {R:Driver E}{D A S F:Poly E}{Q:Ideal (Ext E)}{x y:Ext E ⧸ Q}
 {s v a w l m n i j k z r t c q δ:ℕ}{B:Box J}
open Koala73.Protocol
variable{T:Finset K}{j₀:K→J→E}{G:Ideal (Poly E)}
/-- A regular graph above G admits a multiplicity jump.  Only the
restriction to regular samples needs to be heavy. -/
def Supply(B:Box J)(G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)
  (l s v δ:ℕ)(d:Derivation ℤ E E):Prop:=
 ∀(R:Driver E),Data R (s/2) ((v+1)/2) →
  (∀z∈T,(mover d R).Regular d (j₀ z)) →
  ∀(Q:Ideal (Ext E)),Q.IsPrime→ base Q=G →
   Room B l Q (sep R) (num d R) (last R) →
   ∃q r,Nonempty (Jump B l Q q r δ)
/-- The offer is required only after filtering out the irregular points. -/
def Offer(B:Box J)(G:Ideal (Poly E))(T:Finset K)(j₀:K→J→E)
  (l s v δ:ℕ)(d:Derivation ℤ E E)(fee:ℚ):Prop:=
 ∀T'⊆T,Heavy B G T' j₀ s v l fee 18000→ Supply B G T' j₀ l s v δ d
end Aster71.Pole.Cluster
end
end
section
/- The graph argument follows espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P16Arc015 and P17SurfaceSquareGroup,
as specialized to 71.18 by QuinticSurface18. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j₀:K→ Coord→E}{G:Ideal (Poly E)}
  {B₀:Box Coord}{r:MidRate}{δ₁ g n l s v₀ b₀ w₀ b₁ w₁:ℕ}
  {U V R L:Poly E}{A₀:Pole.Driver E}
local notation "ν" => algebraMap (Polynomial k) E
variable{H F:Poly E}
/-- A separable equation has a prime component in G.  No descent of its
coefficients to the polynomial ring is needed. -/
theorem Law.ncY8(h:Law R 3 b₁ w₁)(hp:G.IsPrime)(hm:R∈G)
  (he:pderiv 3 R∉G):
  ∃U∈G,Prime U∧U∣R∧pderiv 3 U∉G∧3∈U.vars∧Law U 3 b₁ w₁:=by
 have hr:R≠0:=by rintro rfl;exact he (by simp)
 obtain⟨U,hU,hu,g,hg⟩:=prime_at hp hm hr
 have hd:pderiv 3 U∉G:=by
  intro he'
  apply he
  rw[hg,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact G.add_mem (Ideal.mul_mem_right _ _ hU) (Ideal.mul_mem_left _ _ he')
 have hi:3∈U.vars:=by
  by_contra hz
  exact hd (by rw[pderiv_eq_zero_of_notMem_vars hz];exact G.zero_mem)
 refine⟨U,hU,hu,⟨g,hg⟩,hd,hi,?_,?_,fun i _=>by omega⟩
 · have hd:=h.ordinary
   rw[hg] at hr hd
   rw[totalDegree_mul_of_isDomain hu.ne_zero (right_ne_zero_of_mul hr)] at hd
   omega
 have hw:weightedTotalDegree Fin.val R≤w₁:=Finset.sup_le_iff.mpr h.index
 rw[hg] at hr hw
 rw[weightedTotalDegree_mul _ _ _ hu.ne_zero (right_ne_zero_of_mul hr)] at hw
 exact Finset.sup_le_iff.mp (show weightedTotalDegree Fin.val U≤w₁ by omega)
/-- Given the first prime equation and one independent auxiliary equation,
one of the same two remains independent of any new prime. -/
theorem nr75(hU:Prime U)
  (hH:Prime H)(hH':H∈G)(hHd:H.totalDegree≤540)
  (hHw:WeightCap Fin.val 235 H)(hHk:ShortEq k H)
  (hF:F∉Ideal.span {H})(hF':F∈G)(hFd:F.totalDegree≤540)
  (hFw:WeightCap Fin.val 235 F)(hFk:ShortEq k F):
  ∃V∈G,V∉Ideal.span {U}∧V.totalDegree≤540 ∧
   WeightCap Fin.val 235 V∧ShortEq k V:=by
 by_cases h:H∈Ideal.span {U}
 · refine⟨F,hF',?_,hFd,hFw,hFk⟩
   obtain⟨a,ha⟩:=Ideal.mem_span_singleton.mp h
   have hu:IsUnit a:=(hH.irreducible.isUnit_or_isUnit ha).resolve_left hU.not_unit
   have he:U∈Ideal.span {H}:=by
    rw[←Ideal.mul_unit_mem_iff_mem _ hu,←ha]
    exact Ideal.mem_span_singleton_self _
   exact fun hf=>hF ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he)) hf)
 exact⟨H,hH',h,hHd,hHw,hHk⟩
end Aster71
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
section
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{Z₀:MvPolynomial Coord (Polynomial k)}{w₀ h₀:ℕ}
theorem PolyBox.mid_short(h:PolyBox k w₀ R)
  (hw:w₀≤1100000000)(ht:R.totalDegree≤593):ShortEq k R:=by
 obtain⟨F,rfl,hF⟩:=h.descent
 have hf:F.support=(MvPolynomial.map ν F).support:=
  (support_map_of_injective _ (IsFractionRing.injective ..)).symm
 have hm (i) (hi:i∈F.support):Finsupp.degree i≤593:=
  (le_totalDegree (hf ▸ hi)).trans ht
 refine⟨F,2372,1180000000,⟨?_,?_⟩,by decide,rfl⟩
 · intro i hi
   have he:=hm i hi
   have hw':=hF i
   omega
 · intro i hi
   have ht':WeightCap Fin.val (593*3) (MvPolynomial.map ν F):=
    (weight_ordinary (k:=3) (fun j:Coord=>by omega) _).mono
     (Nat.mul_le_mul_right _ ht)
   have hx:=ht' i (hf ▸ hi)
   have hdeg:=hm i hi
   omega
end
section
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}{x y:F}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s:ℕ}
variable{R:MvPolynomial Coord E}
variable[Algebra k F][Algebra E H]
theorem MidReconstruction.plane_old(h:MidReconstruction φ b ι (ν Polynomial.X)
  (planeMotion d R) d n s)(he:NaturalDeriv k d)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hc':∀a,d (ι a)=0)(hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hn:0<n)(hs:s≤37207)
  (hx:φ (MvPolynomial.X 3)=0):
  PlaneOld k φ h.deriv h.num h.den:=by
 refine⟨h.physical hc' he.var hf hn hs,hc,?_,?_⟩
 · intro c
   have hd:h.deriv (baseMap φ (lifted E c)) =
     baseMap φ (d (lifted E c)):=h.orbit.base _
   rw[←hc,hd,he.constant,map_zero]
 intro i
 split
 · subst i
   exact hx
 exact h.orbit.plane_lower i (by omega)
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable[Algebra k F][Infinite E]
theorem MidReconstruction.plane_rank
  (g:MidReconstruction φ b ι (ν Polynomial.X) (planeMotion d R) d n r.x)
  (hc:∀c:k,baseMap φ (lifted E c)=algebraMap k F c)
  (hi:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hf:∀i,nodeAt ι (ν Polynomial.X) i≠0)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hW:(planeMotion d R).Small W s)(hw:∀j,j≠0→1≤W j)(hs:0<s)
  (hz:φ (MvPolynomial.X 3)=0)
  (hR:R∈RingHom.ker φ)(hR':ShortEq k R)
  (hcut:ChartBound k (RingHom.ker φ)
   ((planeMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) m)
  (hm:dim (RingHom.ker φ)=m+1)
  (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff<e)
  (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a):
  Cap (coeffRank k g.A g.B) (m+1) a:=by
 let H:=FractionRing (Polynomial F)
 letI:=(freshMap k E F H).toAlgebra
 have h:Fresh k F E H:=fun p=>freshMap_apply p
 obtain⟨δ,hδ⟩:=natural_exists F H
 let θ:=planePoint E H g.num g.den
 have hp:0<n:=by omega
 have hι (a:K):d (ι a)=0:=by rw[hi,RingHom.comp_apply,hd.constant]
 have ho:=g.plane_old hd hc hι hf hp hr.bounds.2.2.1 hz
 have hker:=ho.specialize h
 have hgen:∀S∈RingHom.ker φ,ShortEq k S→ S∈RingHom.ker θ.toRingHom:=
  fun _=>ho.extend h hchar
 have hsep:φ (MvPolynomial.pderiv 2 R)≠0:=by
  have h0:φ (MvPolynomial.pderiv 2 R*MvPolynomial.pderiv 2 R)≠0:=g.orbit.denom
  rw[map_mul] at h0
  exact left_ne_zero_of_mul h0
 have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
 have hθ:θ (MvPolynomial.X (planeMotion d R).value) =
   algebraMap (Polynomial F) H g.num/algebraMap (Polynomial F) H g.den:=by
  change planePoint E H _ _ (MvPolynomial.X 0)=_
  rw[planePoint_var,ite_eq_right (by decide:(0:Fin 4)≠3)]
  change newJet H g.num g.den 0=_
  rw[newJet,rawJet,pow_one]
 have hQ:algebraMap (Polynomial F) H g.den≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h'=>
   g.unit hf hp (by rw[h',eval_zero])
 have hg:=g.continued h hc hi hd hδ hf hp
  (fun i hi'=>hchar i (by omega)) hor hker hθ
 refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
 apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
 rw[hm]
 exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
variable{F:Type} [Field F]{φ:MvPolynomial Coord E →+* F}{c:ℚ}{m:ℕ}
structure MidPlaneStable(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:MidRate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E)(p₀:ℕ):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) p₀
 jets:JetData f ι u d j S 2 n
 top:MvPolynomial.X 3∈P
 law:Q∈P
 sep:pderiv 2 Q∉P
 regular:∀z∈S,(planeMotion d Q).Regular d (j z)
 speed₁:(planeMotion d Q).Small B.S s
 speed₂:(planeMotion d Q).Small B.T v
 tangent:Tangent ((planeMotion d Q).differential d) P
 singular:(planeMotion d Q).mid_check d basis ι u n r.x∈P
variable{p₀:ℕ}
theorem MidPlaneStable.reconstruct(h:MidPlaneStable P T basis ι u d j n r B l s v Q p₀)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤p₀):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (planeMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (planeMotion d Q).D≠0:=by
  have h₀:φ (pderiv 2 Q)≠0:=h.sep
  simpa only[planeMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[plane_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(p₀:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
variable{p₀:ℕ}
theorem MidPlaneStable.closed(h:MidPlaneStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R p₀)
  (ht:49584≤p₀)(hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((planeMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (planeMotion d R) g.deriv (j₀ z):=by
  intro z hz A hA _ he
  apply point_le
  intro i
  by_cases hi:i=3
  · subst i
    have hx:j₀ z 3=0:=by
     simpa using (show MvPolynomial.aeval (j₀ z) (MvPolynomial.X 3)=(0:E) from
      h.heavy.sites z hz _ h.top)
    rw[offset,hx,map_zero,sub_zero]
    exact hA h.top
  exact he i (g.orbit.plane_lower i (by omega))
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*v₀*L):=by
  refine g.plane_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) hv h.top h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.top
  simp
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
  (b:=30000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end
end
end Aster71
end
section PlaneCap
section
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
def mid_planeFee(s v:ℕ):ℕ:=
 7766500000
theorem mid_planeFee_pos(s v:ℕ):0< mid_planeFee s v:=by
 unfold mid_planeFee
 decide
theorem mid_thin_surface(hm:Model B₀ R b₀ u₀)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T i₀ n)
  (hr:r.Valid b.d)(hd:PhysicalBase k d ι n)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (hz:∀z∈T, ∀i:Coord,i₀< i→j₀ z i=0)
  (hs:Speeds B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤593)(hR:ShortEq k R):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((mid_planeFee s v₀:ℚ)/(6:ℚ)^2):=by
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.ordinary,hm.law.index,ha⟩
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hc₀:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have hn:=hd.length
 intro P hP hprime hdim
 let U:=incident P T j₀
 let C₀:=(r.c+1:ℚ)/6
 let A:=C₀*((r.surface:ℚ)/6)
 have hc':(r.c:ℚ)+1≤118023:=by exact_mod_cast (show r.c+1≤118023 by have:=hr.tight;omega)
 have ha':C₀*(49584/6)≤A:=by
  unfold A
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
   (by exact_mod_cast (show 49584≤r.surface from ht)) (by norm_num)) (by unfold C₀;positivity)
 have hent:A+C₀*(1/6)≤(mid_planeFee s v₀:ℚ)/6^2:=by
  unfold mid_planeFee A
  exact hr.scalar_end (l:=6)
 have hdirect:A≤(mid_planeFee s v₀:ℚ)/6^2:=le_trans (le_add_of_nonneg_right
  (by unfold C₀;positivity)) hent
 let M:=coeff (B₀.chart E) P 2
 have hm₀:0≤M:=coeff_nonneg hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hU:U⊆T:=incident_sub
 have hv (z:K) (hu:z∈U):j₀ z∈zeroLocus E P:=(mem_incident.mp hu).2
 have h:=hj.sub hU (le_refl i₀)
 have hc:=((h.mid_curve hl hvar (by omega:b₀<2130706433) hs hb hw hr (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self R)
 rw[←load_incident]
 by_cases hh:Cap (load P U j₀ (fun _=>1)) 2 (A*M)
 · exact cap_mono hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hdirect hm₀)
 have he:Heavy B₀ P U j₀ s v₀ 6 C₀ 49584:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,fun h₀=>
   hh (cap_mono h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
 have htop (i:Coord) (hi':i₀< i):MvPolynomial.X i∈P:=by
  apply he.contains (hs.ordinary_charge _) (t:=1) (by decide)
  · rw[totalDegree_X];omega
  intro z hu
  rw[thick_one,aeval_eq_eval,eval_X,hz _ (hU hu) _ hi']
 have h₃:=htop 3 hi
 have ha₂:active R 2:=fun a ha'=>(ha _ ha').trans (by omega)
 have hi₂:i₀=2:=by
  by_contra hne
  have hh':i₀<2:=by omega
  have hm':=Plane.divisible hprime hdim h₃ hm.prime hbase ha₂ (htop 2 hh')
   (by simp[active])
  obtain⟨F,hf⟩:=Ideal.mem_span_singleton.mp hm'
  have hh'':=congrArg (pderiv 2) hf
  rw[pderiv_X_self,pderiv_mul,ha.silent hh',zero_mul,zero_add] at hh''
  exact hm.prime.not_isUnit (isUnit_of_dvd_one ⟨_,hh''⟩)
 subst i₀
 have hsep:pderiv 2 R∉P:=fun h'=>
  partial_out (active_partial (hl.ordinary.trans_lt (by omega:b₀<2130706433)) hvar)
   (Plane.divisible hprime hdim h₃ hm.prime hbase ha₂ h' (active_pd ha₂))
 let S:=U.filter (fun z=>eval (j₀ z) (pderiv 2 R)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hcap:Cap (load P S j₀ (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':Heavy B₀ P S j₀ s v₀ 6 C₀ 49584:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,fun h₀=>
    h' (cap_mono h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
  have hj':=h.sub hS le_rfl
  have hreg (z:K) (hu:z∈S):(planeMotion d R).Regular d (j₀ z):=by
   have hm':eval (j₀ z) R=0:=by
    rw[←aeval_eq_eval];exact hv z (hS hu) _ hbase
   have heq:freeze 2 (j₀ z)=j₀ z:=by
    funext i
    unfold freeze
    split
    · rfl
    exact(hz _ (hU (hS hu)) _ (by omega)).symm
   have ha':=(hj'.aligned z hu).regular ha hm' (mem_filter.mp hu).2
   rwa[heq] at ha'
  have h₁:(planeMotion d R).Small B₀.S s:=by
   rw[hs.first];exact hl.first hs.ordinary hb
  have h₂:(planeMotion d R).Small B₀.T v₀:=by
   rw[hs.second];exact hl.second hw
  have htan:=Plane.tangent (d:=d) hprime hdim h₃ hm.prime hbase ha
  obtain⟨κ',hι⟩:=hd.inclusion
  have hwidth:6*v₀≤B₀.a:=hs.vertical.trans hm.room.flat.le
  have hneq:(planeMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉P:=by
   intro hsing
   have hg:MidPlaneStable P S b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R 49584:=
    ⟨he',hj',h₃,hbase,hsep,hreg,h₁,h₂,htan,hsing⟩
   refine hg.closed le_rfl hι hd.deriv hd.char hr (by omega) hd.upper hs.index (by decide)
    (by decide) hs.second ?_ hs.vertical hR
    (chart_two hbase hR hm.prime (outside hm.prime (ha.silent (by decide))) h₃
     (Or.inl (Plane.short_top k)))
   intro i
   rw[hs.first,mul_one]
   exact hwidth
  apply hneq
  have heavy:Heavy B₀ P S j₀ s v₀ 6 C₀ r.surface:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,h'⟩
  exact heavy.mid_singular hr (by omega) hj' hreg rfl h₁ h₂
 have he':=hc.discard (d:=2) hC (by decide) le_rfl hprime hdim hsep
  (hl.allowed hs hb hw) (a:=A) hcap
 exact cap_mono he' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hent hm₀)
theorem Model.mid_thin
  (hm:Model B₀ R b₀ u₀)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hd:PhysicalBase k d ι n)(hR:ShortEq k R)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hs:Speeds B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤593):
  (T.card:ℚ)≤((mid_planeFee s v₀:ℚ)/(6:ℚ)^2)*mixed B₀.a B₀.b b₀ u₀ 1 3:=by
 have hn:=hd.length
 have h₀:=frozen hj i₀
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.ordinary,hm.law.index,ha⟩
 have hc:=hr.bounds.2.2.2.1
 have hβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hchar:b₀<2130706433:=by omega
 have hscene:B₀.Scene R T (freeze i₀ ∘ j₀) (fun _=>1)
   (((mid_planeFee s v₀:ℚ)/(6:ℚ)^2)) ((r.c+1:ℚ)/6):=by
  refine⟨hm.prime,hm.room.toStandard,?_,?_,?_,?_,by have:=mid_planeFee_pos s v₀;positivity,by positivity⟩
  · intro z hz
    rw[thick_one,aeval_eq_eval,Function.comp_apply,kept_value (kept_iff.mpr ha),he _ hz]
  · simpa using card_pos.mpr ht
  · exact mid_thin_surface hm h₀ hr hd hvar ha hi
     (by intro z _ i hi';simp[freeze,hi'.not_ge]) hs hb hw hdeg hR
  simpa only[Nat.cast_ofNat] using h₀.mid_curve hl hvar hchar hs hb hw hr (by omega) (by omega)
 have hf:MvPolynomial.X 3∈B₀.frame E 1 3:=by
  rw[B₀.mem_frame,hs.first,hs.second]
  exact⟨WeightCap.var _,WeightCap.var _⟩
 have hh:=hm.portion_bound hscene (outside hm.prime (ha.silent hi)) hf
 simpa[freeze,hi.not_ge] using hh
end Census
end Aster71
end
end
end PlaneCap
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
def mid_projectedCost(b u:ℚ)(s v:ℕ):=
 (mid_planeFee s v:ℚ)*((2*b-u)*(v:ℚ)^2+2*u*v*(2*(s:ℚ)-v))/4
theorem TypeCap.mid_lower_count
  (hc:TypeCap R b₀ u₀)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hd:PhysicalBase k d ι n)(h₀:ShortEq k R)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hu:0<u₀)(h3:3∉R.vars)
  (hb:b₀≤y)(hdeg:y≤593)(hs:2*(y-1)≤ s)
  (hv:2*u₀-1≤v₀)(hw:v₀<s):
  (T.card:ℚ)≤ mid_projectedCost y u₀ s v₀:=by
 obtain⟨i,hi,ha⟩:=hc.active_last
 have hi':=hc.variable_pos hu ha
 have hne:i≠3:=by rintro rfl;exact h3 hi
 have h₃:i<3:=by fin_cases i<;>first | decide | contradiction
 let B₀:=scalarBox (6*s) v₀ (by omega) (by omega)
 have hR:Room B₀:=⟨standard _ _,show 6*v₀<6*s by omega,dvd_mul_right _ _⟩
 have hsp:Speeds B₀ 6 s v₀:=
  ⟨hR.first,hR.second,by decide,by omega,by omega,le_rfl,le_rfl⟩
 have hl:=(hc.model hR).mid_thin hj hr hd h₀ hi ha h₃ ht he hsp (by omega) (by omega) (by omega)
 refine hl.trans ?_
 change ((mid_planeFee s v₀:ℚ)/(6:ℚ)^2)*mixed (↑(6*s:ℕ)) (↑(6*v₀:ℕ)) b₀ u₀ 1 3≤_
 unfold mixed mid_projectedCost
 push_cast
 have hb':(b₀:ℚ)≤y:=by exact_mod_cast hb
 linarith only[mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (sq_nonneg (v₀:ℚ))) (Nat.cast_nonneg (mid_planeFee s v₀):(0:ℚ)≤_)]
end Census
end Aster71
end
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
theorem Incidence.mid_projected(h:Incidence f y H b u T)(g:MidConcrete k f y)
  (hpoly:PolyBox k q H)(hq:q≤1100000000)
  (hu:0<u)(h₀:3∉H.vars)(hb:b≤ m)(hm:m≤593)
  (hw:2*u-1<2*(m-1)):
  (T.card:ℚ)≤ mid_projectedCost m u (↑(2*(m-1):ℕ)) (↑(2*u-1:ℕ)):=
 h.toTypeCap.mid_lower_count (g.jets_at h.inside) g.rates g.properties
  (hpoly.mid_short hq (h.degree.le.trans (hb.trans hm)))
  h.nonempty h.vanishes hu h₀ hb hm le_rfl le_rfl hw
end Aster71.Layers
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Mix
open Aster71.Contact Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
def cutPocket:Cuts:=⟨58,69,95,105,117,138,by decide,by decide,by decide,by decide⟩
theorem PocketVolumeA:Tilt.volume 540 235 58 105 117 681 132178 (401*178286-0)=4382518088728900:=
 facetVolume Dp Dp Dp Kq
theorem PocketVolumeB:Tilt.volume 540 235 69 95 138 681 132178 (401*178286-0)=4582917285645152:=
 facetVolume Dp Dp Dp Kq
theorem PocketVolumeI:Tilt.volume 540 235 58 95 117 681 132178 (401*178286-0)=4324393095047910:=
 facetVolume Dp Dp Dp Kq
theorem PocketVolume:volume 540 235 cutPocket 681 132178 (401*178286-0)=4641042279326142:=by
 have h:=volumeSplit 540 235 cutPocket 681 132178 (401*178286-0)
 rw[show cutPocket.z=58 from rfl,show cutPocket.zBound=69 from rfl,
  show cutPocket.p=95 from rfl,show cutPocket.P=105 from rfl,
  show cutPocket.r=117 from rfl,show cutPocket.R=138 from rfl,
  PocketVolumeA,PocketVolumeB,PocketVolumeI] at h
 exact splitSolve h Kq
theorem ne7F:Tilt.bill 540 235 58 105 117 681 401=16692022410:=by
 have hg:Guards 540 235 58 105 117 94 401:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 540 235 58 105 117 401:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=16692022410) (C:=858318490) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 540+235-94=681 from rfl] at hbill
 exact hbill
theorem ne7G:Tilt.bill 540 235 69 95 138 681 401=17452468459:=by
 have hg:Guards 540 235 69 95 138 94 401:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 540 235 69 95 138 401:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=17452468459) (C:=101444941) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 540+235-94=681 from rfl] at hbill
 exact hbill
theorem ne7H:Tilt.bill 540 235 58 95 117 681 401=16473294263:=by
 have hg:Guards 540 235 58 95 117 94 401:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 540 235 58 95 117 401:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=16473294263) (C:=778020653) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 540+235-94=681 from rfl] at hbill
 exact hbill
theorem ne7E:bill 540 235 cutPocket 681 401=17671196606:=by
 have h:=billSplit 540 235 cutPocket 681 401
 rw[show cutPocket.z=58 from rfl,show cutPocket.zBound=69 from rfl,
  show cutPocket.p=95 from rfl,show cutPocket.P=105 from rfl,
  show cutPocket.r=117 from rfl,show cutPocket.R=138 from rfl,
  ne7F,ne7G,ne7H] at h
 exact splitSolve h Kq
theorem rankPocket[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144):
  8644116242878≤finrank k (vault pin msg 401 540 235 235 132178 (401*178286)):=
 facetBound (cutFrame:=cutPocket) pin msg hi Dp ne7E PocketVolume Kq
end Aster71.Bevel.Tilt.Mix
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 21000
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
def pocketRow(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a j:ℕ)(F:MvPolynomial Coord E):=
 F.totalDegree≤a∧WeightCap Fin.val 235 F∧ShortEq k F∧ ∀x∈T,F∈thick (y x) j
def pocketWitness(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset J)
  (y:J→ Coord→E)(a:ℕ)(H:MvPolynomial Coord E):=
 ∃F,F∉Ideal.span {H}∧F.totalDegree≤a∧WeightCap Fin.val 235 F∧ShortEq k F∧ ∀x∈T,eval (y x) F=0
theorem pocketRow.lower(h:pocketRow k T y a (j+1) F):pocketRow k T y a j F:=
 ⟨h.1,h.2.1,h.2.2.1,fun x hx=>thick_anti _ (Nat.le_succ j) (h.2.2.2 _ hx)⟩
theorem pocketRow.diff(h:pocketRow k T y a (j+1) F):pocketRow k T y a j (pderiv 3 F):=by
 refine⟨?_,((h.2.1.pd 3).mono (Nat.sub_le ..)),short_partial h.2.2.1,fun x hx=>partial_thick 3 (h.2.2.2 x hx)⟩
 exact total_of_cap (((WeightCap.of_total h.1).pd _).mono (Nat.sub_le ..))
theorem pocketRow.extract(h:pocketRow k T y a (j+1) F)(hh:Prime H)
  (hd:pderiv 3 H≠0)(hj:j<2130706433)(hf:¬H^(j+1)∣F):
  pocketWitness k T y a H:=by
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
theorem Supply.pocketAux(h:Supply T y a w a (pocketRow k T y a) σ)
  (hp:Prior D T y a w r t z)(hH:TypeCap H b u)(hd:pderiv 3 H≠0)
  (hc:IsRelPrime D H)(ha:a≤2130706433)
  (hs:(occupancy a w b u r t z a:ℚ)<σ):
  pocketWitness k T y a H:=by
 obtain⟨j,hj,F,hF,hn⟩:=h.extra hp hH hc hs
 exact hF.extract hH.prime hd (hj.trans_le ha) hn
end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact.Entry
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
theorem pocket_row(hf:F∈physical k 540 235 235 132178 n)
  (hn:n≤401*178286):ShortEq k (toE F):=by
 refine⟨F,775,401*178286+50*540,⟨?_,?_⟩,by decide,rfl⟩
 · intro x hx
   obtain⟨he,ht⟩:=phys_mem.mp hf x hx
   have hd:=(entry.mp he).1
   omega
 intro x hx
 obtain⟨hd,hw,_⟩:=entry.mp (phys_mem.mp hf x hx).1
 exact Nat.add_le_add hd hw
variable[CharP k 2130706433]
theorem tier_pocket(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132178)(j:ℕ):
  tier E ρ fam 401 540 235 j ≤
   Submodule.span E {F | pocketRow k fam.labels (fieldJet E ρ fam) 540 (j+1) F}:=by
 apply Submodule.span_mono
 rintro _ ⟨F,hF,rfl⟩
 exact⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
  Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
  pocket_row (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz=>vault_order hF hdeg hz⟩
def pocketSum:ℚ:=8644116242878/46108
variable[CharP E 2130706433][Infinite E]
def pocket_supply(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132178):
  Supply fam.labels (fieldJet E ρ fam) 540 235 540
   (pocketRow k fam.labels (fieldJet E ρ fam) 540) pocketSum where
 spaces:=tier E ρ fam 401 540 235
 proper:=fun j _=>tier_stage ρ fam hdeg 401 540 235 j
 rows:=fun j _=>tier_pocket ρ fam hdeg j
 lower:=by
  have hr:=(Bevel.Tilt.Mix.rankPocket (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (tier_bill (E:=E) ρ fam hdeg 401 540 235)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46108)
  unfold pocketSum
  rw[mul_div_cancel₀ _ (by decide:(46108:ℚ)≠0)]
  exact_mod_cast hr
end Aster71.Contact.Entry
end
end
end
