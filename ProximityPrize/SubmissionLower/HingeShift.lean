import ProximityPrize.SubmissionLower.CroppedDifference
import ProximityPrize.SubmissionLower.UpperCut
import ProximityPrize.SubmissionLower.TowerReserve
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.CoupledSeed
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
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


def offset (n:ℕ):=if n≤6915 then 0 else n-(3284-notch (7619-n))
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
   15234515987390413155≤finrank K₀ (vault pin msg 5656 7619 3284 3284 132051 (5656*178305)):=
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
def freshSum:ℚ:=40225985393375082016507008/46254

def firstHeight(m j:ℕ):=m*178305-46254*j

def firstTier(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(m a w j:ℕ):=
 strata E (grid ρ) (word ρ fam) m a w 132051 (firstHeight m j)

theorem firstVault(hf:F∈vault (grid ρ) (word ρ fam) m a w w 132051 (firstHeight m j))
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132051)
  (hz:z∈fam.labels):toE F∈thick (fieldJet E ρ fam z) (j+1):=by
 by_cases hh:0<firstHeight m j
 · obtain⟨hp,ha⟩:=mem_vault.mp hf
   have ht:=((physical_iff hh).mp hp).2
   exact sample_order (g:=46254) hz (hdeg hz) (by decide) (Nat.lt_sub_iff_add_lt.mp ht) ha
 rw[Nat.eq_zero_of_not_pos hh,vault_zero,Submodule.mem_bot] at hf
 rw[hf,map_zero]
 exact zero_mem _

theorem firstStage(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132051)(m a w j:ℕ):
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
   40225985393375082016507008≤finrank K₀ (vault pin msg 107381 144500 63000 63000 132051 (107381*178305))

theorem firstRow(hf:F∈physical k 7619 3284 3284 132051 n)
  (hn:n≤5656*178305):ShortEq k (toE F):=by
 refine⟨F,10903,5656*178305+50*7619,⟨?_,?_⟩,by decide,rfl⟩
 · intro x hx
   obtain⟨he,ht⟩:=phys_mem.mp hf x hx
   have hd:=(entry.mp he).1
   omega
 intro x hx
 obtain⟨hd,hw,_⟩:=entry.mp (phys_mem.mp hf x hx).1
 exact Nat.add_le_add hd hw
theorem firstShort(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132051)(j:ℕ):
  firstTier E ρ fam 5656 7619 3284 j ≤
   Submodule.span E {F | brief k fam.labels (fieldJet E ρ fam) 7619 (j+1) F}:=by
 apply Submodule.span_mono
 rintro _ ⟨F,hF,rfl⟩
 exact⟨(flat_mem.mp (vault_cap (E:=E) hF)).1,
  Finset.sup_le_iff.mp (flat_mem.mp (vault_cap (E:=E) hF)).2,
  firstRow (mem_vault.mp hF).1 (Nat.sub_le ..),fun z hz=>firstVault hF hdeg hz⟩
theorem firstBill(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132051)(m a w:ℕ):
  finrank k (vault (grid ρ) (word ρ fam) m a w w 132051 (m*178305)) ≤
   46254*∑j∈range a,finrank E (firstTier E ρ fam m a w j):=by
 apply tally (fun n=>finrank k (vault (grid ρ) (word ρ fam) m a w w 132051 n))
  (fun j=>finrank E (firstTier E ρ fam m a w j)) (m*178305) 46254 a
 · rw[vault_zero,finrank_bot]
 · exact fun j i hi=>strata_step hi
 obtain⟨z,hz,_⟩:=fam.pair
 rw[(firstStage ρ fam hdeg m a w a).small (Nat.lt_succ_self _) ⟨z,hz⟩,finrank_bot]
def tinySum:ℚ:=15234515987390413155/46254

def early_supply(h:OpeningSurplus)(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132051):
  Supply fam.labels (fieldJet E ρ fam) 144500 63000 144500 (fun _ _=>True) freshSum where
 spaces:=firstTier E ρ fam 107381 144500 63000
 proper:=fun j _=>firstStage ρ fam hdeg 107381 144500 63000 j
 rows:=fun _ _ _ _=>Submodule.subset_span trivial
 lower:=by
  have hr:=(h.two (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (firstBill (E:=E) ρ fam hdeg 107381 144500 63000)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46254)
  unfold freshSum
  rw[mul_div_cancel₀ _ (by decide:(46254:ℚ)≠0)]
  exact_mod_cast hr

def tiny_supply(ρ:K →+* k)(fam:Family)
  (hdeg:∀{z},z∈fam.labels→(fam.g z).natDegree≤132051):
  Supply fam.labels (fieldJet E ρ fam) 7619 3284 7619
   (brief k fam.labels (fieldJet E ρ fam) 7619) tinySum where
 spaces:=firstTier E ρ fam 5656 7619 3284
 proper:=fun j _=>firstStage ρ fam hdeg 5656 7619 3284 j
 rows:=fun j _=>firstShort ρ fam hdeg j
 lower:=by
  have hr:=(ShortCut.firstRank (grid ρ) (word ρ fam) IRSProfile.card_index).trans
   (firstBill (E:=E) ρ fam hdeg 5656 7619 3284)
  apply le_of_mul_le_mul_left _ (by decide:(0:ℚ)<46254)
  unfold tinySum
  rw[mul_div_cancel₀ _ (by decide:(46254:ℚ)≠0)]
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
theorem kink_sum(F:ℕ→ℚ)(hf:∀j,0≤F j)(y:ℚ)(hd:0<d)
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

def meanExtra(S:Finset J)(w:J→ℕ):=(∑x∈S,((w x:ℚ)-1))/(S.card:ℚ)

theorem mean_bounds(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ):
  0≤ meanExtra S w∧6*d*meanExtra S w≤6*d+κ:=by
 have hn:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hs)
 unfold meanExtra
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

theorem mean_first(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (i j:ℕ):
  (j:ℚ)-i*meanExtra S w≤ meanDebt S w i (i+j):=by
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
 unfold meanDebt meanExtra
 field_simp
 linarith only[he]

theorem mean_second(hs:S.Nonempty)(hd:0<d)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)(i j:ℕ):
  (1+meanExtra S w)*d*j-i*κ≤d*meanDebt S w i (i+j):=by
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
 unfold meanDebt meanExtra
 field_simp
 linarith only[mul_le_mul_of_nonneg_left he hd.le,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg i)]

end

section
variable{h k c z d U W a κ A σ:ℚ}{N m M:ℕ}

theorem mean_limit(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hc:0≤c)(ha:0≤a)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hu:U+d*meanExtra S w≤k)(ha':a≤ meanExtra S w)
  (ht:a=0∨U+κ≤k+M*a*d)(hv:U+M*d≤W)(z:ℚ)(i:ℕ)(R:ℕ):
  ∑j∈range R,cube (z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1)) ≤
   tail (z-i*U) d-a/(1+a)*tail (z-i*W) d:=by
 have h₀ (j:ℕ):
   z-i*k-(i+j+1:ℕ)*c-d*meanDebt S w i (i+j+1)≤z-i*U-(j+1:ℕ)*d:=by
  rw[Nat.add_assoc]
  linarith only[mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg i),
   mul_le_mul_of_nonneg_left (mean_first hs hw i (j+1)) hd.le,
   show(0:ℚ)≤(i+(j+1):ℕ)*c by positivity]
 have h₁ (j:ℕ):
   cube (z-i*k-(i+(M*i+j)+1:ℕ)*c-d*meanDebt S w i (i+(M*i+j)+1)) ≤
    cube (z-i*U-(M*i:ℕ)*d-(j+1:ℕ)*((1+a)*d)):=by
  apply cube_mono
  rcases ht with hz|ht
  · subst a
    refine(h₀ (M*i+j)).trans ?_
    push_cast;linarith only
  have h':=mean_second hs hd hb i (M*i+j+1)
  rw[Nat.add_assoc i]
  have h₂:=mul_le_mul_of_nonneg_right ha' (show(0:ℚ)≤d*(M*i+j+1:ℕ) by positivity)
  have h₃:=mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg i:(0:ℚ)≤ i)
  have h₄:(0:ℚ)≤(i+(M*i+j+1):ℕ)*c:=by positivity
  push_cast at h' h₂ h₄ ⊢
  linarith only[h',h₂,h₃,h₄]
 refine(kink_sum _ (fun _=>cube_pos _) (z-i*U) hd ha (M*i) R
  (fun j=>cube_mono (h₀ j)) h₁).trans ?_
 refine sub_le_sub_left (mul_le_mul_of_nonneg_left (tail_mono ?_ hd) (by positivity)) _
 push_cast
 linarith only[mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i:(0:ℚ)≤ i)]

theorem mean_cost(hs:S.Nonempty)(hw:∀x∈S,1≤w x∧w x≤ m)
  (hd:0<d)(hc:0≤c)(ha:0≤a)
  (hb:d*(∑x∈S,((w x:ℚ)-1)*w x)≤S.card*κ)
  (hu:U+d*meanExtra S w≤k)(ha':a≤ meanExtra S w)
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
  (hl:(p:ℚ)/1000≤ meanExtra S w)(hr:meanExtra S w≤(B.hi:ℚ)/1000)(c:ℕ):
  (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w<L:=by
 obtain⟨hu,hv,h₁,h₂,h₃,h₄⟩:=ht
 have hf':(0:ℚ)<f:=by positivity
 have hd':(0:ℚ)<d:=by positivity
 have hr':0<(d:ℚ)/f:=by positivity
 have h₁':(B.before:ℚ)+d/(f:ℚ)*meanExtra S w≤k:=by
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
  (hl:(p:ℚ)/1000≤ meanExtra S w)(c:ℕ)(hp:p=0∨(p:ℚ)/1000< meanExtra S w):
  (A:ℚ)+meanBill h k c z ((d:ℚ)/f) n S w<L:=by
 induction bs generalizing p with
 | nil=>
  simp only[scanSlope,decide_eq_true_eq] at ht
  have hi:(6000:ℚ)*d+1000*κ*f≤6*(d:ℚ)*p:=by exact_mod_cast ht
  have hr:=(mean_bounds hs hw (by positivity) hb).2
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
  rcases le_or_gt (meanExtra S w) ((B.hi:ℚ)/1000) with he|he
  · exact SlopeBand.sound ht.1 hh hd hf hs hw hb hl he c
  exact ih ht.2 he.le (Or.inr he)

theorem scanSlope.valid{bs:List SlopeBand}
  (ht:scanSlope L A h k z d f κ n 0 bs)
  (hh:0<h)(hd:0<d)(hf:0<f)(hσ:(L:ℚ)<σ)(c m:ℕ):
  Valid h k c z ((d:ℚ)/f) n m A κ σ:=by
 intro J S w hs hw hb
 have hl:=(mean_bounds hs hw (by positivity) hb).1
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
def startBudget:=869675820326351926676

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
 | 2=>[⟨214,0,75248937055,75248937055⟩,
   ⟨344,20,72927641562,430050025149⟩,
   ⟨488,12,70356360400,284629790552⟩,
   ⟨669,8,67124402829,209973356264⟩,
   ⟨867,6,63588891231,170725606307⟩,
   ⟨1142,4,58678458457,130102935175⟩,
   ⟨1421,3,53696601206,107264958744⟩,
   ⟨1743,2,47946930830,83659169189⟩]
 | 3=>[⟨190,0,76151693195,76151693195⟩,
   ⟨301,22,74169663967,467004285913⟩,
   ⟨416,14,72116210261,322101878772⟩,
   ⟨551,10,69705634172,248266825966⟩,
   ⟨732,7,66473676600,191466510856⟩,
   ⟨961,5,62384625308,151665221205⟩,
   ⟨1180,4,58474135208,129898611926⟩,
   ⟨1432,3,53974393175,107542750713⟩,
   ⟨1743,2,48421140110,84133378469⟩]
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
  (hh:117624*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f)):
  117624*(y:ℚ)*(p/q)*min (density f n+κ/2) (2*density f n+κ/6)≤(ε:ℚ)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*n)+3*κ*f) (12*(720*n)+κ*f) with ha|ha
 · rw[min_eq_left ha] at hh
   have he:117624*(y:ℚ)*p*(6*(720*n)+3*κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[density_eq,Nat.cast_mul,Nat.cast_ofNat]
   field_simp
   linarith only[he]
 rw[min_eq_right ha] at hh
 have he:117624*(y:ℚ)*p*(12*(720*n)+κ*f)≤(ε:ℚ)^2*f*(q*6*f):=by exact_mod_cast hh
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
  117624*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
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

private theorem cheapMixedChain(l:ℕ)(hi:l*46254<15234515987390413155):l*46254<15234515987390413155:=hi

def openingLight(l u r t z:ℕ):=
 0<l∧0<u ∧
  (if z*l≤7619∧z*u≤3284 then occI 7619 3284 l u r t z
   else occI 7619 3284 l u 0 0 0)*46254<15234515987390413155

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
 if b≤229∧15≤u∧u≤98 then Trace.fresh (vRate u) false else 7709500000

theorem peak_pos(b u:ℕ):0<(peakFee b u:ℚ):=by
 unfold peakFee
 split
 · unfold Trace.fresh Trace.cash
   positivity
 norm_num

def firstFee(b u n:ℕ):=
 Licensed 144500 63000 b u 0 0 0 n (117624^2) freshSum ∨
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
def price7110(b u:ℕ):=(1980*max u (3*b-644)+137*b)*1000000000000
def bottom7110(u:ℕ):ℕ:=([51,50,49,47,45,42,40,37,34,29,24,17,11,6,6,6,7,7,7,8,8,8,9,9,9,10,10,10,11,11,11,12,12,12,13,13,13,14,14,14,15,15,15,16,16,16,17,17,17,18,18,18,19,19,19,20,20,20,21,21,21,22,22,22,23,23,23,24,24,24,25,25,25,26,26,26,27,27,27,28,28,28,29,29,29,30,30,30,31,31,31,32,32,32,33,33,33,34,34,34,35,35,35,36,36,36,37]:List ℕ)[u-3]?.getD 1
def top7110(u:ℕ):ℕ:=([251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,251,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,197,35,33,30,28,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]:List ℕ)[u-3]?.getD 0
def screenPrice(b u:ℕ):=price7110 b u
def initialBound(b u:ℕ):= ∃n,0<n∧n≤price7110 b u∧firstFee b u n

def screenI(u:ℕ)(D:Window):=
 if openingLight D.lo u 0 0 0 then
  (D.hi≤229∨229<D.lo) ∧
   startWindowI D u 0 0 0 (screenPrice D.lo u) (peakFee D.lo u)
 else startWindowI D u 0 0 0 (screenPrice D.lo u) (117624^2)

instance:Decidable (screenI u D):=by unfold screenI;infer_instance

theorem screenI.sound(h:screenI u D)(hu:3≤u)(hl:D.lo≤b)(hv:b≤D.hi):
  initialBound b u:=by
 refine⟨screenPrice D.lo u, ?_, ?_, ?_⟩
 · unfold screenPrice price7110
   have:0< max u (3*D.lo-644):=by omega
   positivity
 · unfold screenPrice price7110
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
 | l,[]=>decide (top7110 u<l)
 | l,D::L=>decide (D.lo≤l∧screenI u D) && screenCover u (D.hi+1) L

theorem screenCover.sound{L:List Window}(hc:screenCover u l L=true)
  (hu:3≤u)(hl:l≤b)(hb:b≤top7110 u):initialBound b u:=by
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
 | i,L::M=>screenCover i (bottom7110 i) L && screenScan (i+1) M

theorem screenScan.sound{M:List (List Window)}(hc:screenScan i M=true)
  (hi:i≤u)(hu:3≤u)(hu':u≤109)(hh:bottom7110 u≤b)
  (hb:b≤top7110 u):initialBound b u:=by
 induction M generalizing i with
 | nil=>
  rw[screenScan,decide_eq_true_eq] at hc
  omega
 | cons L M ih=>
  rw[screenScan,Bool.and_eq_true] at hc
  rcases eq_or_lt_of_le hi with rfl|he
  · exact screenCover.sound hc.1 hu hh hb
  exact ih hc.2 he

def launch7110:List (List Window):=[
 [⟨51,65,2000,2560,1507846218,1,1⟩,⟨66,229,2600,9120,5493223356,1,1⟩,⟨230,251,9160,10000,16450534437,1,1⟩],
 [⟨50,137,1960,5440,5101859260,1,1⟩,⟨138,229,5480,9120,8896120555,1,1⟩,⟨230,251,9160,10000,19901158074,1,1⟩],
 [⟨49,145,1920,5760,6398910912,1,1⟩,⟨146,229,5800,9120,10790647399,1,1⟩,⟨230,251,9160,10000,22845064005,1,1⟩],
 [⟨47,103,1840,4080,6313767750,1,1⟩,⟨104,229,4120,9120,11265979648,1,1⟩,⟨230,251,9160,10000,25462751393,1,1⟩],
 [⟨45,79,1760,3120,6326173903,1,1⟩,⟨80,229,3160,9120,12048512532,1,1⟩,⟨230,251,9160,10000,27851228410,1,1⟩],
 [⟨42,44,1640,1720,5292708793,1,1⟩,⟨45,115,1760,4560,8667379075,1,1⟩,⟨116,229,4600,9120,14726077368,1,1⟩,⟨230,251,9160,10000,30070687659,1,1⟩],
 [⟨40,47,1560,1840,6084140750,1,1⟩,⟨48,190,1880,7560,12646491205,1,1⟩,⟨191,229,7600,9120,18534369245,1,1⟩,⟨230,251,9160,10000,32162246161,1,1⟩],
 [⟨37,39,1440,1520,6085906770,1,1⟩,⟨40,85,1560,3360,9079855871,1,1⟩,⟨86,229,3400,9120,16839516615,1,1⟩,⟨230,251,9160,10000,34156040135,1,1⟩],
 [⟨34,41,1320,1600,6798130792,1,1⟩,⟨42,135,1640,5360,12709154435,1,1⟩,⟨136,229,5400,9120,20106130443,1,1⟩,⟨230,251,9160,10000,36075391339,1,1⟩],
 [⟨29,29,1120,1120,6168224836,1,1⟩,⟨30,39,1160,1520,7160284022,1,1⟩,⟨40,133,1560,5280,13702314433,1,1⟩,⟨134,229,5320,9120,21671523277,1,1⟩,⟨230,251,9160,10000,37939142677,1,1⟩],
 [⟨24,29,920,1120,6766383213,1,1⟩,⟨30,74,1160,2920,10728775347,1,1⟩,⟨75,191,2960,7600,19278240120,1,1⟩,⟨192,229,7640,9120,25199339953,1,1⟩,⟨230,251,9160,10000,39763052862,1,1⟩],
 [⟨17,17,759,759,6767717084,1,1⟩,⟨18,25,960,960,6866728857,1,1⟩,⟨26,71,1000,2800,11544572181,1,1⟩,⟨72,180,2840,7160,20016905275,1,1⟩,⟨181,229,7200,9120,26572444577,1,1⟩,⟨230,251,9160,10000,41560669877,1,1⟩],
 [⟨11,16,825,825,8025745534,1,1⟩,⟨17,46,1800,1800,10382527388,1,1⟩,⟨47,167,1840,6640,21570067627,1,1⟩,⟨168,229,6680,9120,30401409697,1,1⟩,⟨230,251,9160,10000,43343898235,1,1⟩],
 [⟨6,14,891,891,8620372193,1,1⟩,⟨15,56,2200,2200,12230769939,1,1⟩,⟨57,169,2240,6720,23639776308,1,1⟩,⟨170,229,6760,9120,32403214942,1,1⟩,⟨230,251,9160,10000,45123377641,1,1⟩],
 [⟨6,46,1800,1800,11606853468,1,1⟩,⟨47,171,1840,6800,25033678092,1,1⟩,⟨172,229,6840,9120,34452873864,1,1⟩,⟨230,251,9160,10000,46908741013,1,1⟩],
 [⟨6,59,2320,2320,14031482498,1,1⟩,⟨60,181,2360,7200,28055423266,1,1⟩,⟨182,229,7240,9120,36842330763,1,1⟩,⟨230,251,9160,10000,48708793034,1,1⟩],
 [⟨7,70,2760,2760,16318690119,1,1⟩,⟨71,191,2800,7600,31178300064,1,1⟩,⟨192,229,7640,9120,39284343674,1,1⟩,⟨230,251,9160,10000,50531635149,1,1⟩],
 [⟨7,76,3000,3000,18059334100,1,1⟩,⟨77,197,3040,7840,33891208588,1,1⟩,⟨198,229,7880,9120,41639204317,1,1⟩,⟨230,251,9160,10000,52384753964,1,1⟩],
 [⟨7,81,3200,3200,19758762061,1,1⟩,⟨82,202,3240,8040,36596424724,1,1⟩,⟨203,229,8080,9120,44017235194,1,1⟩,⟨230,251,9160,10000,54275084453,1,1⟩],
 [⟨8,86,3400,3400,21574230537,1,1⟩,⟨87,206,3440,8200,39316428318,1,1⟩,⟨207,229,8240,9120,46421101071,1,1⟩,⟨230,251,9160,10000,56209055840,1,1⟩],
 [⟨8,89,3520,3520,23160546987,1,1⟩,⟨90,208,3560,8280,41833603885,1,1⟩,⟨209,229,8320,9120,48818291832,1,1⟩,⟨230,251,9160,10000,58192625720,1,1⟩],
 [⟨8,91,3600,3600,24660758174,1,1⟩,⟨92,209,3640,8320,44274313782,1,1⟩,⟨210,229,8360,9120,51246718881,1,1⟩,⟨230,251,9160,10000,60231306354,1,1⟩],
 [⟨9,93,3680,3680,26246180144,1,1⟩,⟨94,210,3720,8360,46795857004,1,1⟩,⟨211,229,8400,9120,53743685007,1,1⟩,⟨230,251,9160,10000,62330185994,1,1⟩],
 [⟨9,94,3720,3720,27687362168,1,1⟩,⟨95,210,3760,8360,49211189290,1,1⟩,⟨211,229,8400,9120,56276434433,1,1⟩,⟨230,251,9160,10000,64493947239,1,1⟩],
 [⟨9,95,3760,3760,29170246040,1,1⟩,⟨96,210,3800,8360,51692893083,1,1⟩,⟨211,229,8400,9120,58881733961,1,1⟩,⟨230,251,9160,10000,66726883850,1,1⟩],
 [⟨10,109,4320,4320,33201057502,1,1⟩,⟨110,215,4360,8560,55575294069,1,1⟩,⟨216,229,8600,9120,61732182022,1,1⟩,⟨230,251,9160,10000,69032916967,1,1⟩],
 [⟨10,119,4720,4720,36681280377,1,1⟩,⟨120,218,4760,8680,59115344776,1,1⟩,⟨219,229,8720,9120,64587774505,1,1⟩,⟨230,251,9160,10000,71415611349,1,1⟩],
 [⟨10,135,5360,5360,44727111163,1,1⟩,⟨136,229,5400,9120,69196041037,1,1⟩,⟨230,251,9160,10000,73878191983,1,1⟩],
 [⟨11,144,5720,5720,48778912611,1,1⟩,⟨145,229,5760,9120,72630376899,1,1⟩,⟨230,251,9160,10000,76423561200,1,1⟩],
 [⟨11,151,6000,6000,52574269226,1,1⟩,⟨152,229,6040,9120,76063164029,1,1⟩,⟨230,251,9160,10000,79054316328,1,1⟩],
 [⟨11,156,6200,6200,56092979314,1,1⟩,⟨157,229,6240,9120,79498241089,1,1⟩,⟨230,251,9160,10000,81772767779,1,1⟩],
 [⟨12,162,6440,6440,60089399603,1,1⟩,⟨163,229,6480,9120,83049789358,1,1⟩,⟨230,251,9160,10000,84580957423,1,1⟩],
 [⟨12,167,6640,6640,63989772341,1,1⟩,⟨168,229,6680,9120,86644311877,1,1⟩,⟨230,251,9160,10000,87480677067,1,1⟩],
 [⟨12,170,6760,6760,67509954946,1,1⟩,⟨171,229,6800,9120,90247757715,1,1⟩,⟨230,251,9160,10000,90473486844,1,1⟩],
 [⟨13,175,6960,6960,71817663871,1,1⟩,⟨176,229,7000,9120,94005642437,1,1⟩,⟨230,251,9160,10000,93560733313,1,1⟩],
 [⟨13,177,7040,7040,75346369949,1,1⟩,⟨178,229,7080,9120,97740033105,1,1⟩,⟨230,251,9160,10000,96743567106,1,1⟩],
 [⟨13,180,7160,7160,79333483495,1,1⟩,⟨181,229,7200,9120,101594219199,1,1⟩,⟨230,246,9160,9800,98495982956,1,1⟩,⟨247,251,9840,10000,118809660537,1,1⟩],
 [⟨14,183,7280,7280,83515630532,1,1⟩,⟨184,229,7320,9120,105533002704,1,1⟩,⟨230,240,9160,9560,99877042784,1,1⟩,⟨241,251,9600,10000,115857641450,1,1⟩],
 [⟨14,184,7320,7320,87094127085,1,1⟩,⟨185,229,7360,9120,109488696587,1,1⟩,⟨230,234,9160,9320,101170288061,1,1⟩,⟨235,251,9360,10000,112677473647,1,1⟩],
 [⟨14,186,7400,7400,91156741133,1,1⟩,⟨187,197,7440,7840,101181870734,1,1⟩],
 [⟨15,187,7440,7440,94988978765,1,1⟩,⟨188,197,7480,7840,104744812947,1,1⟩],
 [⟨15,188,7480,7480,98890819145,1,1⟩,⟨189,197,7520,7840,108380023439,1,1⟩],
 [⟨15,188,7480,7480,102459474887,1,1⟩,⟨189,197,7520,7840,112056005694,1,1⟩],
 [⟨16,187,7440,7440,105671394927,1,1⟩,⟨188,197,7480,7840,115773814450,1,1⟩],
 [⟨16,185,7360,7360,108401547022,1,1⟩,⟨186,197,7400,7840,119534441256,1,1⟩],
 [⟨16,184,7320,7320,111616803932,1,1⟩,⟨185,197,7360,7840,123400392153,1,1⟩],
 [⟨17,183,7280,7280,114618559374,1,1⟩,⟨184,197,7320,7840,127340326038,1,1⟩],
 [⟨17,182,7240,7240,117088000131,1,1⟩,⟨183,197,7280,7840,131354246723,1,1⟩],
 [⟨17,187,7440,7440,126842572267,1,1⟩,⟨188,197,7480,7840,139914830443,1,1⟩],
 [⟨18,186,7400,7400,129545914113,1,1⟩,⟨187,197,7440,7840,144173841697,1,1⟩],
 [⟨18,184,7320,7320,131750756811,1,1⟩,⟨185,197,7360,7840,148149643091,1,1⟩],
 [⟨18,183,7280,7280,134380351656,1,1⟩,⟨184,197,7320,7840,151304372131,1,1⟩],
 [⟨19,182,7240,7240,137076675714,1,1⟩,⟨183,197,7280,7840,154490188264,1,1⟩],
 [⟨19,180,7160,7160,139232672480,1,1⟩,⟨181,197,7200,7840,157645443986,1,1⟩],
 [⟨19,179,7120,7120,141852218381,1,1⟩,⟨180,197,7160,7840,160894337029,1,1⟩],
 [⟨20,177,7040,7040,144029930969,1,1⟩,⟨178,197,7080,7840,164113365327,1,1⟩],
 [⟨20,175,6960,6960,146113744143,1,1⟩,⟨176,197,7000,7840,167364695047,1,1⟩],
 [⟨20,174,6920,6920,148702163853,1,1⟩,⟨175,197,6960,7840,170710092044,1,1⟩],
 [⟨21,172,6840,6840,150799926258,1,1⟩,⟨173,197,6880,7840,174026601037,1,1⟩],
 [⟨21,68,3927,3927,109415154809,1,1⟩,⟨69,179,7120,7120,160870906121,1,1⟩,⟨180,196,7160,7800,177356370757,1,1⟩,⟨197,197,7840,7840,178962846899,1,1⟩],
 [⟨21,62,3993,3993,110439548526,1,1⟩,⟨63,176,7000,7000,162009717185,1,1⟩,⟨177,194,7040,7720,179491025004,1,1⟩,⟨195,197,7760,7840,182342536918,1,1⟩],
 [⟨22,61,4059,4059,113540052420,1,1⟩,⟨62,174,6920,6920,163991132321,1,1⟩,⟨175,191,6960,7600,181056370351,1,1⟩,⟨192,194,7640,7720,183889004579,1,1⟩,⟨195,195,7760,7760,184672454945,1,1⟩,⟨196,197,7800,7840,185936943212,2,3⟩],
 [⟨22,35,4125,4125,105607897907,1,1⟩],
 [⟨22,33,4191,4191,107941642450,1,1⟩],
 [⟨23,30,4257,4257,109845784820,1,1⟩],
 [⟨23,28,4323,4323,112183679115,1,1⟩],
 [⟨23,26,4389,4389,114529713258,1,1⟩],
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
theorem screened:screenScan 3 launch7110=true:=by decide+kernel
end Aster71.Tests
end
