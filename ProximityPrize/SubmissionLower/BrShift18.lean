import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.Grid01
import ProximityPrize.SubmissionLower.ThreeRoot18
set_option autoImplicit false
section
set_option autoImplicit false
section
/-! Exact counts for x₂ + p x₃ = t, simultaneously for p = 2 and p = 3. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Slope18
open Finset Module Contact
open scoped Classical
variable{a b w p i j k t h:ℕ}
def grade(p:ℕ)(x:Shape):=x 2+p*x 3
noncomputable def slice(p a w t:ℕ):=(Contact.entries a w w).filter (fun x=>grade p x=t)
def lo(p w t:ℕ):=(2*t+(2*p-3)-1-w)/(2*p-3)
def hi(p t:ℕ):=t/p+1
def span(p w t j:ℕ):=w+1+(2*p-3)*j-2*t
def height(p a t j k:ℕ):=a+1+(p-1)*j-t-k
abbrev Slots:=(Σ _:ℕ,Σ _:ℕ,ℕ)
def slots(p a w t:ℕ):Finset Slots:=
 (Ico (lo p w t) (hi p t)).sigma fun j=>
  (range (span p w t j)).sigma fun k=>range (height p a t j k)
theorem in_slice(hp:p=2∨p=3)(x:Shape):
  x∈slice p a w t↔x 0+x 1+x 2+x 3≤a∧x 1+2*x 2+3*x 3≤w∧x 2+p*x 3=t:=by
 rw[slice,mem_filter,entry,deg_eq,ord_eq,grade]
 omega
theorem in_slots(q:Slots):
  q∈slots p a w t↔
   (lo p w t≤q.1∧q.1<hi p t)∧q.2.1<span p w t q.1 ∧
    q.2.2<height p a t q.1 q.2.1:=by
 rw[slots,mem_sigma,mem_Ico,mem_sigma,mem_range,mem_range]
private noncomputable def make(p t:ℕ)(k:Slots):Shape:=
 Finsupp.equivFunOnFinite.symm ![k.2.2,k.2.1,t-p*k.1,k.1]
theorem slice_card(hp:p=2∨p=3)(a w t:ℕ):
  (slice p a w t).card= ∑j∈Ico (lo p w t) (hi p t),
   ∑k∈range (span p w t j),height p a t j k:=by
 have he:(slice p a w t).card=(slots p a w t).card:=by
  refine card_nbij' (fun x=>⟨x 3,x 1,x 0⟩) (make p t) ?_ ?_ ?_ ?_
  · intro x hx
    have hx':=(in_slice hp x).mp hx
    apply(in_slots _).mpr
    dsimp only[lo,hi,span,height]
    rcases hp with rfl|rfl<;>omega
  · intro k hk
    have hk':=(in_slots _).mp hk
    unfold lo hi span height at hk'
    apply(in_slice hp _).mpr
    change k.2.2+k.2.1+(t-p*k.1)+k.1≤a ∧
     k.2.1+2*(t-p*k.1)+3*k.1≤w∧t-p*k.1+p*k.1=t
    rcases hp with rfl|rfl<;>omega
  · intro x hx
    have hv:=((in_slice hp x).mp hx).2.2
    ext i
    fin_cases i
    · rfl
    · rfl
    · change t-p*x 3=x 2
      omega
    rfl
  · intro k hk
    rfl
 rw[he,slots,card_sigma]
 simp only[card_sigma,card_range]
def line(d a w t j:ℤ):=(w+1-2*t+d*j)*(2*a+2-w+j)
/-- Six times the full sum of line values for j ranging from zero to n-1. -/
def partialLine(d a w t n:ℤ):=
 let u:=w+1-2*t
 let v:=2*a+2-w
 6*u*v*n+(3*(u+d*v)+d*(2*n-1))*n*(n-1)
theorem partial_eq(d a w t:ℤ)(n:ℕ):
  partialLine d a w t n=6 * ∑j∈range n,line d a w t j:=by
 induction n with
 | zero=>simp[partialLine]
 | succ n ih=>
  rw[sum_range_succ,mul_add,←ih]
  unfold partialLine line
  push_cast
  ring
private theorem triangle(b:ℤ)(h:ℕ):
  2*(∑k∈range h,(b-k))=h*(2*b+1-h):=by
 induction h with
 | zero=>simp
 | succ h ih=>
  rw[sum_range_succ,mul_add,ih]
  push_cast
  ring
theorem line_eq(hp:p=2∨p=3)(ha:w≤a)
  (hj:j∈Ico (lo p w t) (hi p t)):
  2*(∑k∈range (span p w t j),(height p a t j k:ℤ)) =
   line (2*p-3) a w t j:=by
 rw[mem_Ico] at hj
 unfold lo hi at hj
 have hb:2*t≤w+1+(2*p-3)*j:=by rcases hp with rfl|rfl<;>omega
 have hc:∀k∈range (span p w t j),(height p a t j k:ℤ) =
   (a+1+((p:ℤ)-1)*j-t)-k:=by
  intro k hk
  rw[mem_range,span] at hk
  unfold height
  rcases hp with rfl|rfl<;>simp only[Nat.cast_ofNat]<;>omega
 rw[sum_congr rfl hc,triangle]
 unfold line span
 rw[Nat.cast_sub hb]
 rcases hp with rfl|rfl<;>norm_num<;>ring
theorem slice_formula(hp:p=2∨p=3)(ha:w≤a)(ht:3*t≤p*w):
  12*((slice p a w t).card:ℤ) =
   partialLine (2*p-3) a w t (hi p t)-partialLine (2*p-3) a w t (lo p w t):=by
 have hl:lo p w t≤hi p t:=by
  unfold lo hi
  rcases hp with rfl|rfl<;>omega
 rw[slice_card hp,partial_eq,partial_eq,←mul_sub,←sum_Ico_eq_sub _ hl]
 push_cast
 rw[show(12:ℤ)=6*2 by decide,mul_assoc,Finset.mul_sum]
 exact congrArg (fun x:ℤ=>6*x)
  (sum_congr rfl (fun _ hj=>line_eq hp ha hj))
end Aster71.Banner.Slope18
end
section
/-! A constant-size exact sum for a cubic sampled on one residue class. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Slope18
open Finset
def polynomialSum(f₀ f₁ f₂ f₃ m:ℤ):=
 m*(12*f₀+(m-1)*(6*f₁+2*(2*m-1)*f₂+3*m*(m-1)*f₃))
theorem polynomialSum_succ(f₀ f₁ f₂ f₃ m:ℤ):
  polynomialSum f₀ f₁ f₂ f₃ (m+1)=polynomialSum f₀ f₁ f₂ f₃ m +
    12*(f₀+m*(f₁+m*(f₂+m*f₃))):=by
 unfold polynomialSum
 ring
def chunk(d a w t n h r m:ℤ):=
 let u:=w+1-2*t
 let v:=2*a+2-w
 let b:=3*(u+d*v)+d*(2*n-1)
 let c:=2*d*r-6*h
 polynomialSum
  (6*u*v*n+b*n*(n-1))
  (6*u*v*r-12*h*v*n+b*r*(2*n-1)+c*n*(n-1))
  (-(12*h*v*r)+b*r*r+c*r*(2*n-1))
  (c*r*r) m
theorem chunk_succ(d a w t n h r m:ℤ):
  chunk d a w t n h r (m+1)=chunk d a w t n h r m +
    12*partialLine d a w (t+h*m) (n+r*m):=by
 unfold chunk
 dsimp only
 rw[polynomialSum_succ]
 unfold partialLine
 ring
def strand(d a w s p r c m i:ℕ):ℤ:=
 chunk d a w (s+i:ℕ) ((r*i+c)/p:ℕ) p r ((m+p-1-i)/p:ℕ)
def batch(d a w s p r c m:ℕ):ℤ:=
 let f:=strand d a w s p r c m
 if p=1 then f 0 else if p=2 then f 0+f 1 else f 0+f 1+f 2
variable{p i m:ℕ}
theorem batch_sum(hp:p=1∨p=2∨p=3)(d a w s r c m:ℕ):
  batch d a w s p r c m= ∑i∈range p,strand d a w s p r c m i:=by
 rcases hp with rfl|rfl|rfl<;>simp[batch,sum_range_succ]
theorem batch_zero(hp:p=1∨p=2∨p=3)(d a w s r c:ℕ):
  batch d a w s p r c 0=0:=by
 rw[batch_sum hp]
 refine sum_eq_zero (fun i hi=> ?_)
 unfold strand
 rw[show(0+p-1-i)/p=0 by rcases hp with rfl|rfl|rfl<;>omega]
 simp[chunk,polynomialSum]
theorem strand_succ(hp:p=1∨p=2∨p=3)(d a w s r c m:ℕ)
  (hi:i∈range p):
  strand d a w s p r c (m+1) i=strand d a w s p r c m i +
    if i=m%p then 12*partialLine d a w (s+m:ℕ) ((r*m+c)/p:ℕ) else 0:=by
 rw[mem_range] at hi
 by_cases h:i=m%p
 · have h0:(m+p-1-i)/p=m/p:=by rcases hp with rfl|rfl|rfl<;>omega
   have h1:(m+1+p-1-i)/p=m/p+1:=by rcases hp with rfl|rfl|rfl<;>omega
   have hc:s+m=s+i+p*(m/p):=by rw[h,add_assoc,Nat.mod_add_div]
   have he:(r*m+c)/p=(r*i+c)/p+r*(m/p):=by
    have hp0:0<p:=by omega
    have hr:r*m+c=r*i+c+p*(r*(m/p)):=by
     calc
      _=r*(i+p*(m/p))+c:=by rw[h,Nat.mod_add_div]
      _=_:=by ring
    rw[hr,Nat.add_mul_div_left _ _ hp0]
   unfold strand
   rw[if_pos h,h0,h1,Nat.cast_succ,chunk_succ,hc,he]
   push_cast<;>rfl
 · have h0:(m+1+p-1-i)/p=(m+p-1-i)/p:=by rcases hp with rfl|rfl|rfl<;>omega
   unfold strand
   rw[if_neg h,add_zero,h0]
theorem batch_succ(hp:p=1∨p=2∨p=3)(d a w s r c m:ℕ):
  batch d a w s p r c (m+1)=batch d a w s p r c m +
   12*partialLine d a w (s+m:ℕ) ((r*m+c)/p:ℕ):=by
 have hq:m%p∈range p:=mem_range.mpr (Nat.mod_lt _ (by omega))
 rw[batch_sum hp,batch_sum hp,sum_congr rfl (fun _ hi=>strand_succ hp d a w s r c m hi),
  sum_add_distrib]
 simp[hq]
end Aster71.Banner.Slope18
end
section
/-! Kernel-computable prefixes for the weights (1,2) and (1,3). -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Slope18
open Finset Contact
open scoped Classical
variable{p a w t h:ℕ}
def lower(p a w h:ℕ):ℤ:=
 let d:=2*p-3
 let s:=w/2+1
 batch d a w s d 2 (2*s+d-1-w) (h-s)
def raw(p a w h:ℕ):ℤ:=
 batch (2*p-3) a w 0 p 1 p h-lower p a w h
def tally(p a w h:ℕ):ℕ:=
 (raw p a w (min h (p*w/3+1))).toNat/144
noncomputable def strip(p a w h:ℕ):=
 (Contact.entries a w w).filter (fun x=>grade p x<h)
theorem low_succ(hp:p=2∨p=3)(a w h:ℕ):
  lower p a w (h+1)=lower p a w h +
   12*partialLine (2*p-3) a w h (lo p w h):=by
 set s:=w/2+1
 set d:=2*p-3
 have hd:d=1∨d=2∨d=3:=by omega
 have he:(d:ℤ)=2*(p:ℤ)-3:=by omega
 change batch d a w s d 2 (2*s+d-1-w) (h+1-s) =
   batch d a w s d 2 (2*s+d-1-w) (h-s)+_
 by_cases h0:h<s
 · have hlo:lo p w h=0:=by unfold lo;rcases hp with rfl|rfl<;>omega
   rw[show h+1-s=0 by omega,show h-s=0 by omega,hlo]
   simp[partialLine]
 · have hlo:(2*(h-s)+(2*s+d-1-w))/d=lo p w h:=by
    unfold lo
    rw[show 2*(h-s)+(2*s+d-1-w)=2*h+d-1-w by omega]
   rw[show h+1-s=h-s+1 by omega,batch_succ hd,show s+(h-s)=h by omega,hlo,he]
theorem raw_succ(hp:p=2∨p=3)(ha:w≤a)(ht:3*h≤p*w):
  raw p a w (h+1)=raw p a w h+144*((slice p a w h).card:ℤ):=by
 have hi':(1*h+p)/p=hi p h:=by unfold hi;rcases hp with rfl|rfl<;>omega
 have he:((2*p-3:ℕ):ℤ)=2*(p:ℤ)-3:=by omega
 unfold raw
 rw[batch_succ (Or.inr hp),zero_add,hi',he,low_succ hp]
 have hsl:=slice_formula hp ha ht
 linarith
theorem strip_succ(p a w h:ℕ):
  (strip p a w (h+1)).card=(strip p a w h).card+(slice p a w h).card:=by
 have he:strip p a w (h+1)=strip p a w h ∪ slice p a w h:=by
  ext x
  by_cases hx:x∈Contact.entries a w w<;>simp only[strip,slice,mem_union,mem_filter,hx,true_and,false_and,or_self]<;>try omega
 rw[he,card_union_of_disjoint]
 apply disjoint_left.mpr
 intro x hx hy
 have h0:=(mem_filter.mp hx).2
 have h1:=(mem_filter.mp hy).2
 omega
theorem raw_eq(hp:p=2∨p=3)(ha:w≤a)(hh:h≤p*w/3+1):
  raw p a w h=144*((strip p a w h).card:ℤ):=by
 induction h with
 | zero=>
  have hd:2*p-3=1∨2*p-3=2∨2*p-3=3:=by omega
  simp only[raw,lower,zero_tsub,batch_zero (Or.inr hp),batch_zero hd]
  simp[strip]
 | succ h ih=>
  rw[raw_succ hp ha (by omega),ih (by omega),strip_succ,Nat.cast_add,mul_add]
theorem strip_min(hp:p=2∨p=3)(a w h:ℕ):
  strip p a w h=strip p a w (min h (p*w/3+1)):=by
 ext x
 simp only[strip,mem_filter,entry,ord_eq,grade]
 rcases hp with rfl|rfl<;>omega
theorem tally_eq(hp:p=2∨p=3)(ha:w≤a)(h:ℕ):
  (strip p a w h).card=tally p a w h:=by
 rw[strip_min hp,tally,raw_eq hp ha (min_le_right _ _)]
 omega
end Aster71.Banner.Slope18
end
section
/-! Adapted from the Banner filtration of Arc024 and Arc025. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Angle18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def scale(i:Coord):ℕ:=if i=2 then 1 else if i=3 then 2 else 0
def tail(x:Shape):=Finsupp.weight scale x
theorem tail_eq(x:Shape):tail x=x 2+2*x 3:=by
 rw[tail,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,scale]
 omega
def width(F:MvPolynomial Coord E):=weightedTotalDegree scale F
theorem width_bound(F:MvPolynomial Coord E):width F≤ idx F:=by
 refine cap_equiv.mpr fun x hx=> ?_
 have hh:ord x≤ idx F:=highest Fin.val F _ hx
 change tail x≤_
 rw[tail_eq]
 rw[ord_eq] at hh
 omega
def strip(a w r:ℕ):=(Contact.entries a w w).filter (fun x=>tail x<r)
def tailBox(E:Type)[Field E](a w r:ℕ):=
 restrictSupport E (↑(strip a w r):Set Shape)
theorem strip_mem:x∈strip a w r↔x.degree≤a∧ord x≤w∧tail x<r:=by
 rw[strip,mem_filter,entry,ord_eq]
 omega
theorem tail_mem:F∈tailBox E a w r↔ ∀x∈F.support,x∈strip a w r:=
 mem_restrictSupport_iff E
theorem tail_mono(a w:ℕ):Monotone (tailBox E a w):=by
 intro r s hrs F hF
 refine tail_mem.mpr fun x hx=> ?_
 obtain⟨hx,hh,ht⟩:=strip_mem.mp (tail_mem.mp hF x hx)
 exact strip_mem.mpr ⟨hx,hh,ht.trans_le hrs⟩
theorem tail_iff(hn:F≠0):F∈tailBox E a w r↔
  F.totalDegree≤a∧idx F≤w∧width F<r:=by
 rw[tail_mem]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight scale y)
   refine⟨Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).2.1,?_⟩
   rw[width,weightedTotalDegree,hg]
   exact(strip_mem.mp (h x hx)).2.2
 rintro ⟨ha,hw,hr⟩ x hx
 exact strip_mem.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (highest scale F _ hx).trans_lt hr⟩
instance tail_finite_space:Module.Finite E (tailBox E a w r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem tail_size(E:Type)[Field E](a w r:ℕ):
  finrank E (tailBox E a w r)=(strip a w r).card:=by
 rw[tailBox,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end Aster71.Banner.Angle18
end
end
/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Angle18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def residualTail(H:MvPolynomial Coord E)(a w r:ℕ):=
 tailBox E (a-H.totalDegree) (w-idx H) (r-width H)
def tailView(φ:MvPolynomial Coord E →ₐ[E] L)(a w r:ℕ):=
 (tailBox E a w r).map φ.toLinearMap
instance view_finite:Module.Finite E (tailView φ a w r):=by
 unfold tailView
 infer_instance
theorem tail_product(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w):
  H*F∈tailBox E a w r↔F∈residualTail H a w r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[tail_iff (mul_ne_zero hh he),residualTail,tail_iff he,totalDegree_mul_of_isDomain hh he,
  idx,width,weight_mul _ hh he,weight_mul _ hh he]
 unfold idx width at *
 omega
theorem tail_kernel(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):tailBox E a w r⊓LinearMap.ker φ.toLinearMap =
   (residualTail H a w r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈tailBox E a w r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(tail_product hh hb hu).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(tail_product hh hb hu).mpr hG,dvd_mul_right _ G⟩
theorem tail_rank_sum(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):finrank E (tailView φ a w r)+(strip (a-H.totalDegree) (w-idx H) (r-width H)).card =
   (strip a w r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (tailBox E a w r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,tail_kernel hp hh hb hu,inj_map_dim _ hx,
  residualTail,tail_size,tail_size] at hg
 exact hg
end Aster71.Banner.Angle18
end
end
/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Angle18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def row(a w q t:ℕ):=(Contact.entries a w w).filter (fun x=>tail x+q=t)
theorem row_split(a w q t:ℕ):
  (strip a w (t+1-q)).card=(strip a w (t-q)).card+(row a w q t).card:=by
 have he:strip a w (t+1-q)=strip a w (t-q) ∪ row a w q t:=by
  ext x
  by_cases hx:x∈Contact.entries a w w<;>simp[row,strip,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem view_mono(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  Monotone (tailView φ a w):=
 fun _ _ hrs=>Submodule.map_mono (tail_mono a w hrs)
theorem view_start(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  tailView φ a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((tail_iff he).mp hF).2.2
 rw[hz,map_zero]
 exact zero_mem _
def increment(a w b u q t:ℕ):=(row a w 0 t).card-(row (a-b) (w-u) q t).card
theorem view_increment(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(t:ℕ):
  finrank E (tailView φ a w (t+1))=finrank E (tailView φ a w t)+
   increment a w H.totalDegree (idx H) (width H) t ∧
  (row (a-H.totalDegree) (w-idx H) (width H) t).card≤(row a w 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_mono φ a w (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=tail_rank_sum hp hh hb hu t
 have h₂:=tail_rank_sum hp hh hb hu (t+1)
 have he:=row_split a w 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 unfold increment
 omega
def roof(φ:MvPolynomial Coord E →ₐ[E] L)(l a w t:ℕ):=
 palette l (tailView φ a w t)
theorem roof_mono(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):
  Monotone (roof φ l a w):=fun _ _ ht=>palette_mono le_rfl (view_mono φ a w ht)
theorem roof_start(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):roof φ l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roof,view_start] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i
instance roof_finite:Module.Finite E (roof φ l a w t):=palette_finite
theorem roof_increment(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(l t:ℕ):
  finrank E (roof φ l a w (t+1))=finrank E (roof φ l a w t)+
   (l+1)*increment a w H.totalDegree (idx H) (width H) t:=by
 rw[roof,roof,palette_dim,palette_dim,(view_increment hp hh hb hu t).1,mul_add]
end Aster71.Banner.Angle18
end
end
/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Angle18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
theorem project_cap(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈rack k l a w):
  project k φ P∈roof φ l a w (w+1):=by
 obtain⟨hd,hf⟩:=in_rack.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply tail_mem.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨ha,hw,_⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact strip_mem.mpr ⟨ha,hw,by rw[tail_eq];rw[ord_eq] at hw;omega⟩
end Aster71.Banner.Angle18
end
end
end
section
/-! Kernel-computable prefixes for the weight (1,2). -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Angle18
open Finset Contact
open scoped Classical
def «prefix» (a w h : ℕ) := Slope18.tally 2 a w h
theorem prefix_eq{a w:ℕ}(ha:w≤a)(h:ℕ):
  (strip a w h).card = «prefix» a w h := by
 rw [«prefix»,←Slope18.tally_eq (Or.inl rfl) ha]
 congr 1
 ext x
 simp only[strip,mem_filter,tail_eq,Slope18.strip,Slope18.grade]
end Aster71.Banner.Angle18
end
section
/-! Relate the new roof to the full space and the (1,2) guard. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Angle18
open Finset Module Deck Gauge Pool Koala73.Geometry Koala73.Loom MvPolynomial
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {i k l a w n m p r:ℕ}{f h:Polynomial Φ}
theorem width_lower(hn:pderiv 3 H≠0):2≤width H:=by
 have hi:=mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hn)
 obtain⟨ν,hν,h⟩:=(mem_vars_iff_mem_support 3).mp hi
 have ht:tail ν≤width H:=highest scale H _ hν
 rw[tail_eq] at ht
 have:=Finsupp.mem_support_iff.mp h
 omega
theorem roof_full(hr:h∈roof φ l a w n):h∈Banner.roof φ l a w (w+1):=by
 obtain⟨hh,hp⟩:=mem_palette.mp hr
 refine mem_palette.mpr ⟨hh,fun i=> ?_⟩
 obtain⟨P,hP,he⟩:=hp i
 refine⟨P,Banner.tail_mem.mpr (fun x hx=> ?_),he⟩
 obtain⟨ha,hw,_⟩:=strip_mem.mp (tail_mem.mp hP x hx)
 exact Banner.strip_mem.mpr ⟨ha,hw,by rw[Banner.tail_eq];rw[Contact.ord_eq] at hw;omega⟩
theorem view_le(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w n:ℕ):
  tailView φ a w n≤Banner.tailView φ a w (w+1):=by
 apply Submodule.map_mono
 intro F hF
 refine Banner.tail_mem.mpr (fun x hx=> ?_)
 obtain⟨ha,hw,_⟩:=strip_mem.mp (tail_mem.mp hF x hx)
 exact Banner.strip_mem.mpr ⟨ha,hw,by rw[Banner.tail_eq];rw[Contact.ord_eq] at hw;omega⟩
theorem last_cap(hr:h∈roof φ l a w (n+1)):
  cloud E h≤sheet φ scale scale n n:=by
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(mem_palette.mp hr).2 i
 have hv:WeightCap scale n P:=fun x hx=>
  Nat.le_of_lt_succ (strip_mem.mp (tail_mem.mp hP x hx)).2.2
 exact⟨P,hv,hv,he⟩
open Plane in
theorem copy_width(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hh:h≠0)(hf:f∈parts h)
  (hr:h∈roof φ l a w (n+1))(hx:Transcendental (base φ 2) (f.coeff i))
  {u:Fin r→Φ}
  (hi:LinearIndependent (IntermediateField.adjoin (base φ 2) {f.coeff i}) u):
  r*copies h f*2≤width H*n:=by
 have hc:Cut φ 2 scale (width H):=
  make_cut (by decide) (by decide) (by decide) (cap_equiv.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 simpa only[show scale 2*scale 3=2 by decide] using hc.width_bound hφ (ribbon_factor hφ hh hf (last_cap hr) i) (trans_block hx hi)
open Plane in
theorem guarded[CharP Φ p](hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*a<p)
  (hm:Multiplicity φ δ r)(hu:width H*n<2*r*(k+1))
  (hh:h≠0)(hr:h∈roof φ l a w (n+1)):Guarded E δ h k:=by
 intro f hf he hk i
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf (roof_full hr) i)
  (copies_pos hf) ht ?_ hz
 by_contra hx
 obtain⟨u,hi⟩:=hm _ hz hx
 have hw:=copy_width hp hφ hn hh hf hr hx hi
 rw[show r*copies h f*2=2*r*copies h f by ring] at hw
 exact hu.not_ge ((Nat.mul_le_mul_left (2*r) hk).trans hw)
end Aster71.Banner.Angle18
end
end
section
/-! A layer with a fixed divisor.
To avoid a scalar extension, take N simultaneous input rows and compare
their first few diagonal Hasse derivatives. The extra width l in the
output is independent of N. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Divisor18
open Polynomial Finset Module
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{N l k:ℕ}{f:Φ[X]}{U Q:Submodule E Φ}
variable{V:Submodule E Φ[X]}
def diagonal(P:Fin N→Φ[X])(i:ℕ):Φ[X]:=
 ∑j,hasseDeriv i (P j)*(Polynomial.X:Φ[X])^j.val
theorem diagonal_degree(P:Fin N→Φ[X])(h:∀j,(P j).natDegree≤l)(i:ℕ):
  (diagonal P i).natDegree≤N+l:=by
 apply natDegree_sum_le_of_forall_le
 intro j _
 apply(natDegree_mul_le ..).trans
 rw[natDegree_X_pow]
 have h₁:=natDegree_hasseDeriv_le (P j) i
 have h₂:=h j
 omega
theorem diagonal_mem(P:Fin N→Φ[X])(h:∀j n,(P j).coeff n∈Q)(i n:ℕ):
  (diagonal P i).coeff n∈Q:=by
 rw[diagonal,finsetSum_coeff]
 refine Q.sum_mem fun j _=> ?_
 rw[coeff_mul_X_pow']
 split
 · rw[hasseDeriv_coeff,←nsmul_eq_mul]
   exact Q.toAddSubmonoid.nsmul_mem (h _ _) _
 exact Q.zero_mem
theorem diagonal_mul(P:Fin N→Φ[X])(F:Φ[X])(i:ℕ):
  diagonal (fun j=>F*P j) i =
   ∑ij∈antidiagonal i,hasseDeriv ij.1 F*diagonal P ij.2:=by
 simp only[diagonal,hasseDeriv_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
 exact Finset.sum_comm
theorem diagonal_top(P:Fin N→Φ[X])(h:∀j,(P j).natDegree≤l)
  (hz:diagonal P l=0)(j:Fin N):(P j).coeff l=0:=by
 have hh (i:Fin N):hasseDeriv l (P i)=C ((P i).coeff l):=by
  rw[eq_C_of_natDegree_le_zero ((natDegree_hasseDeriv_le (P i) l).trans
   (Nat.sub_eq_zero_of_le (h i)).le),hasseDeriv_coeff]
  simp
 have hz':=congrArg (fun p:Φ[X]=>p.coeff j.val) hz
 simp only[diagonal,hh,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,coeff_zero] at hz'
 simpa using hz'
theorem diagonal_injective(P:Fin N→Φ[X])(h:∀j,(P j).natDegree≤l)
  (hz:∀i,diagonal P i=0):∀j,P j=0:=by
 induction l with
 | zero=>
  intro j
  rw[eq_C_of_natDegree_le_zero (h j),diagonal_top P h (hz 0),map_zero]
 | succ l ih=>
  refine ih fun j=>natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro r hr
  by_cases he:r=l+1
  · subst r;exact diagonal_top P h (hz _) j
  exact coeff_eq_zero_of_natDegree_lt ((h j).trans_lt (by omega))
theorem diagonal_detect(F:Φ[X])(hf:k<F.natDegree)
  (hu:∀R:Φ[X],(∀n,R.coeff n∈U)→F∣R→R=0)
  (P:Fin N→Φ[X])(h:∀j,(P j).natDegree≤l)(hd:∀j,F∣P j)
  (hz:∀i,i<l-k→ ∀n,(diagonal P i).coeff n∈U):
  ∀j,P j=0:=by
 have hf₀:F≠0:=by rintro rfl;simp at hf
 choose R hR using hd
 have hR':P=fun j=>F*R j:=funext hR
 have ha (i:ℕ):diagonal R i=0:=by
  induction i using Nat.strong_induction_on with
  | ind i ih=>
   by_cases hi:i<l-k
   · have he:diagonal P i=F*diagonal R i:=by
      rw[hR',diagonal_mul,Finset.sum_eq_single (0,i),hasseDeriv_zero']
      · intro q hq hn
        have hq':=mem_antidiagonal.mp hq
        have ht:q.2< i:=by
         by_contra! hv
         exact hn (Prod.ext (by omega) (by omega))
        rw[ih _ ht,mul_zero]
      · simp
     have hv:=hu _ (hz i hi) (by rw[he];exact dvd_mul_right F _)
     rw[he] at hv
     exact(mul_eq_zero.mp hv).resolve_left hf₀
   · unfold diagonal
     apply Finset.sum_eq_zero
     intro j _
     by_cases hj:R j=0
     · simp[hj]
     have he:=h j
     rw[hR j,natDegree_mul hf₀ hj] at he
     rw[hasseDeriv_eq_zero_of_lt_natDegree (R j) i (by omega),zero_mul]
 have hm (j:Fin N):(R j).natDegree≤l:=by
  by_cases hj:R j=0
  · simp[hj]
  have he:=h j
  rw[hR j,natDegree_mul hf₀ hj] at he
  omega
 intro j
 rw[hR j,diagonal_injective R hm ha j,mul_zero]
def entry(V:Submodule E Φ[X])(N i n:ℕ):(Fin N→V) →ₗ[E] Φ where
 toFun P:=(diagonal (fun j=>(P j).val) i).coeff n
 map_add' P R:=by
  simp only[Pi.add_apply,Submodule.coe_add,diagonal,map_add,add_mul,
   Finset.sum_add_distrib,Polynomial.coeff_add]
 map_smul' c P:=by
  simp only[Pi.smul_apply,Submodule.coe_smul_of_tower,diagonal,
   LinearMap.map_smul_of_tower,smul_mul_assoc,←Finset.smul_sum,
   Polynomial.coeff_smul,RingHom.id_apply]
def table(V:Submodule E Φ[X])(U Q:Submodule E Φ)
  (hQ:∀P:Φ[X],P∈V→ ∀n,P.coeff n∈Q)(N l k:ℕ):
  (Fin N→V) →ₗ[E] (Fin (l-k)→Fin (N+l+1)→(Q ⧸ U.comap Q.subtype)):=
 LinearMap.pi fun i=>LinearMap.pi fun n=>
  (U.comap Q.subtype).mkQ.comp ((entry V N i.val n.val).codRestrict Q
   fun P=>diagonal_mem (fun j=>(P j).val)
    (fun j=>hQ _ (P j).property) _ _)
theorem table_injective(F:Φ[X])(hf:k<F.natDegree)
  (hu:∀R:Φ[X],(∀n,R.coeff n∈U)→F∣R→R=0)
  (hl:∀P∈V,Polynomial.natDegree P≤l)
  (hd:∀P∈V,F∣P)
  (hQ:∀P:Φ[X],P∈V→ ∀n,P.coeff n∈Q)(N:ℕ):
  Function.Injective (table V U Q hQ N l k):=by
 rw[←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
 intro P hP
 let A:Fin N→Φ[X]:=fun j=>(P j).val
 have ht (j:Fin N):(A j).natDegree≤l:=hl _ (P j).property
 have hz (i:ℕ) (hi:i<l-k) (n:ℕ):(diagonal A i).coeff n∈U:=by
  by_cases hb:n<N+l+1
  · have hh:=congrFun (congrFun hP ⟨i,hi⟩) ⟨n,hb⟩
    exact(Submodule.Quotient.mk_eq_zero (U.comap Q.subtype)).mp hh
  rw[coeff_eq_zero_of_natDegree_lt ((diagonal_degree A ht i).trans_lt (by omega))]
  exact U.zero_mem
 funext j
 exact Subtype.ext (diagonal_detect F hf hu A ht (fun j=>hd _ (P j).property) hz j)
theorem eventual(x y l:ℕ)(h:∀N,N*x≤(N+l+1)*y):x≤y:=by
 by_contra! hf
 let N:=(l+1)*y+1
 have hh:=(Nat.mul_le_mul_left N (show y+1≤x from hf)).trans (h N)
 unfold N at hh
 nlinarith
/-- A common divisor removes at least k+1 Taylor coefficients and every
remaining coefficient can be projected to the smaller space Q/U. -/
theorem bound[Module.Finite E Q][Module.Finite E V]
  (hU:U≤Q)(F:Φ[X])(hf:k<F.natDegree)
  (hu:∀R:Φ[X],(∀n,R.coeff n∈U)→F∣R→R=0)
  (hl:∀P∈V,Polynomial.natDegree P≤l)
  (hd:∀P∈V,F∣P)
  (hQ:∀P:Φ[X],P∈V→ ∀n,P.coeff n∈Q):
  finrank E V≤(l-k)*(finrank E Q-finrank E U):=by
 let S:=U.comap Q.subtype
 let ι:U →ₗ[E] S:=
  (Submodule.inclusion hU).codRestrict S (fun u=>u.property)
 have hi:Function.Injective ι:=by
  intro x y h
  exact(Submodule.inclusion_injective hU) (congrArg Subtype.val h)
 have hr:finrank E (Q ⧸ S)≤finrank E Q-finrank E U:=by
  have:=S.finrank_quotient_add_finrank
  have h:=LinearMap.finrank_le_finrank_of_injective hi
  omega
 refine(eventual _ ((l-k)*finrank E (Q ⧸ S)) l ?_).trans (Nat.mul_le_mul_left _ hr)
 intro N
 have h:=LinearMap.finrank_le_finrank_of_injective (table_injective F hf hu hl hd hQ N)
 simp only[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
  Fintype.card_fin,smul_eq_mul] at h
 apply h.trans_eq
 change (l-k)*finrank E (Fin (N+l+1)→(Q ⧸ S))=_
 letI hz:Module.Free E (Q ⧸ S):=Module.Free.of_divisionRing E (Q ⧸ S)
 rw[Module.finrank_pi_fintype]
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
 ring
end Aster71.Banner.Divisor18
end
end
section
/-! A uniform heavy factor for a linear space of polynomial rows. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Divisor18
open Polynomial Finset Module Pool UniqueFactorizationMonoid
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{p l k:ℕ}{f g h:Φ[X]}{U Q:Submodule E Φ}
variable{V:Submodule E Φ[X]}
theorem part_of_dvd(hh:h≠0)(hi:Irreducible f)(hm:f.Monic)(hd:f∣h):
  f∈parts h:=
 Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hh).mpr ⟨hi,hm,hd⟩)
theorem copies_of_dvd(hh:h≠0)(hi:Irreducible f)(hm:f.Monic)(hd:f^k∣h):
  k≤copies h f:=by
 have hr:=(dvd_iff_normalizedFactors_le_normalizedFactors
  (pow_ne_zero k hi.ne_zero) hh).mp hd
 rw[normalizedFactors_pow,normalizedFactors_irreducible hi,hm.normalize_eq_self] at hr
 simpa[copies] using Multiset.count_le_of_le f hr
theorem dvd_of_copies(hf:f∈parts h)(hk:k≤copies h f):f^k∣h:=
 (pow_dvd_pow f hk).trans ⟨rest h f,(Pool.join hf).symm⟩
theorem weighted_derivative(f:Φ[X]):
  (Polynomial.X*derivative f).natDegree≤f.natDegree ∧
  (Polynomial.X*derivative f).coeff f.natDegree=f.leadingCoeff*f.natDegree:=by
 constructor
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   rintro (_ | n) hn
   · omega
   rw[coeff_X_mul,coeff_derivative,coeff_eq_zero_of_natDegree_lt hn,zero_mul]
 · rw[←coeff_natDegree]
   generalize f.natDegree=n
   cases n with
   | zero=>simp[coeff_X_mul_zero]
   | succ n=>rw[coeff_X_mul,coeff_derivative,Nat.cast_succ]
theorem derivative_degree[CharP Φ p](hg:g≠0)(hh:h≠0)
  (h₁:g.natDegree<p)(h₂:h.natDegree<p)
  (he:derivative g*h=g*derivative h):
  g.natDegree=h.natDegree:=by
 have hm:Polynomial.X*derivative g*h=g*(Polynomial.X*derivative h):=by
  rw[mul_assoc,he,mul_left_comm]
 have hz:=congrArg (fun t:Φ[X]=>t.coeff (g.natDegree+h.natDegree)) hm
 rw[coeff_mul_add_eq_of_natDegree_le (weighted_derivative g).1 le_rfl,
   coeff_mul_add_eq_of_natDegree_le le_rfl (weighted_derivative h).1,
   (weighted_derivative g).2,(weighted_derivative h).2,coeff_natDegree,coeff_natDegree] at hz
 exact CharP.natCast_injOn_Iio Φ p h₁ h₂
  (mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hg) (leadingCoeff_ne_zero.mpr hh))
   (by linear_combination hz))
theorem proportional[CharP Φ p](hg:g≠0)(hh:h≠0)
  (h₁:g.natDegree<p)(h₂:h.natDegree<p)
  (he:derivative g*h=g*derivative h):h∣g:=by
 have hd:=derivative_degree hg hh h₁ h₂ he
 let a:=g.leadingCoeff/h.leadingCoeff
 have ha:a≠0:=div_ne_zero (leadingCoeff_ne_zero.mpr hg) (leadingCoeff_ne_zero.mpr hh)
 have hn:=mul_ne_zero (C_eq_zero.not.mpr ha) hh
 have hl:(g-C a*h).degree<g.degree:=by
  apply degree_sub_lt _ hg
  · rw[leadingCoeff_mul,leadingCoeff_C]
    exact(div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hh)).symm
  rw[degree_eq_natDegree hg,degree_eq_natDegree hn,natDegree_C_mul ha,hd]
 by_cases hz:g-C a*h=0
 · exact⟨C a,(sub_eq_zero.mp hz).trans (mul_comm ..)⟩
 have hl':=natDegree_lt_natDegree hz hl
 have hq:derivative (g-C a*h)*h=(g-C a*h)*derivative h:=by
  rw[map_sub,derivative_mul,derivative_C]
  linear_combination he
 have:=derivative_degree hz hh (hl'.trans h₁) h₂ hq
 omega
def minors(h g:Φ[X]):Φ[X]:=derivative h*g-h*derivative g
def pencil(h g:Φ[X])(a:E):=h+C (algebraMap E Φ a)*g
theorem pencil_minors(h g:Φ[X])(a:E):minors (pencil h g a) g=minors h g:=by
 rw[minors,minors,pencil,map_add,derivative_mul,derivative_C]
 ring
theorem pencil_ne(hn:minors h g≠0)(a:E):pencil h g a≠0:=by
 intro hz
 apply hn
 rw[←pencil_minors h g a,hz]
 simp[minors]
theorem square_minor(F P G:Φ[X])(hf:F^2∣P):F∣minors P G:=by
 obtain⟨W,rfl⟩:=hf
 rw[minors,pow_two,derivative_mul,derivative_mul]
 exact dvd_sub
  (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left (dvd_add
   (dvd_mul_left ..) (dvd_mul_right ..)) _) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)) _)
  (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _)
def heavy(h:Φ[X])(k:ℕ):=(parts h).filter (fun f=>f^(k+1)∣h)
theorem pencil_share{a b:E}(hne:a≠b)(ha:f∣pencil h g a)
  (hb:f∣pencil h g b):f∣g:=by
 have hu:IsUnit (C (algebraMap E Φ (a-b))):=isUnit_C.mpr
  (isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero (algebraMap E Φ)).mpr (sub_ne_zero.mpr hne)))
 apply hu.dvd_mul_left.mp
 rw[map_sub,map_sub,sub_mul]
 simpa only[pencil,add_sub_add_left_eq_sub] using dvd_sub ha hb
theorem pencil_generic[Infinite E](hk:0<k)(hn:minors h g≠0):
  ∃a:E, ∀f∈heavy (pencil h g a) k,f^(k+1)∣g:=by
 by_contra! hx
 choose u hu hv using hx
 have hmap:Set.MapsTo u Set.univ (parts (minors h g):Set Φ[X]):=by
  intro a _
  obtain⟨ha,hb⟩:=mem_filter.mp (hu a)
  obtain⟨hi,hm,_⟩:=good (pencil_ne hn a) ha
  apply part_of_dvd hn hi hm
  rw[←pencil_minors h g a]
  exact square_minor _ _ _ ((pow_dvd_pow _ (show 2≤k+1 by omega)).trans hb)
 obtain⟨a,_,b,_,hne,he⟩:=Set.infinite_univ.exists_ne_map_eq_of_mapsTo hmap
  (Finset.finite_toSet _)
 exact hv a (pencil_share hne (mem_filter.mp (hu a)).2 (by rw[he];exact(mem_filter.mp (hu b)).2))
theorem common[Infinite E][CharP Φ p](hk:0<k)(hp:l<p)
  (hl:∀P∈V,Polynomial.natDegree P≤l)(hv:∃P∈V,P≠0):
  ∃P∈V,P≠0∧ ∀f∈parts P,k<copies P f→ ∀G∈V,f^(k+1)∣G:=by
 have ex:∃n, ∃P∈V,P≠0∧(heavy P k).card=n:=by
  obtain⟨P,hP,hz⟩:=hv
  exact⟨_,P,hP,hz,rfl⟩
 obtain⟨P,hP,hz,hd⟩:=Nat.find_spec ex
 refine⟨P,hP,hz,?_⟩
 intro f hf hm G hG
 by_cases hg:G=0
 · rw[hg];exact dvd_zero _
 by_cases hn:minors P G=0
 · have hdiv:=proportional hg hz ((hl G hG).trans_lt hp) ((hl P hP).trans_lt hp)
    (by rw[mul_comm,mul_comm G];exact(sub_eq_zero.mp hn).symm)
   exact(dvd_of_copies hf hm).trans hdiv
 obtain⟨a,ha⟩:=pencil_generic (E:=E) hk hn
 have hsub:heavy (pencil P G a) k⊆heavy P k:=by
  intro u hu
  obtain⟨hc,hd⟩:=mem_filter.mp hu
  obtain⟨hi,hm,_⟩:=good (pencil_ne hn a) hc
  have ht:u^(k+1)∣P:=by
   have hs:=dvd_sub hd (dvd_mul_of_dvd_right (ha u hu) (C (algebraMap E Φ a)))
   simpa only[pencil,add_sub_cancel_right] using hs
  exact mem_filter.mpr ⟨part_of_dvd hz hi hm ((dvd_pow_self _ (by omega)).trans ht),ht⟩
 have hv':pencil P G a∈V:=by
  have hc:=V.smul_mem a hG
  rw[Algebra.smul_def,Polynomial.algebraMap_apply] at hc
  exact V.add_mem hP hc
 have he:=Finset.eq_of_subset_of_card_le hsub (hd.le.trans
  (Nat.find_min' ex ⟨_,hv',pencil_ne hn a,rfl⟩))
 exact ha _ (by rw[he];exact mem_filter.mpr ⟨hf,dvd_of_copies hf hm⟩)
theorem narrow[Infinite E][CharP Φ p][Module.Finite E Q][Module.Finite E V]
  (hU:U≤Q)(hk:0<k)(hp:l<p)
  (hl:∀P∈V,Polynomial.natDegree P≤l)
  (hQ:∀P:Φ[X],P∈V→ ∀n,P.coeff n∈Q)
  (he:∀P∈V,P≠0→ ∃f∈parts P,k<copies P f ∧
   ∀R:Φ[X],R≠0→(∀n,R.coeff n∈U)→f∈parts R→copies R f≤k):
  finrank E V≤(l-k)*(finrank E Q-finrank E U):=by
 by_cases hv:∃P∈V,P≠0
 · obtain⟨P,hP,hz,hc⟩:=common hk hp hl hv
   obtain⟨f,hf,hm,hu⟩:=he P hP hz
   obtain⟨hi,hmon,_⟩:=good hz hf
   have hdeg:k<(f^(k+1)).natDegree:=by
    rw[natDegree_pow]
    exact Nat.le_mul_of_pos_right _ (size_pos hz hf)
   refine bound hU _ hdeg ?_ hl (hc f hf hm) hQ
   intro R hr hd
   by_contra hn
   have hpart:=part_of_dvd hn hi hmon ((dvd_pow_self _ (by omega)).trans hd)
   exact(hu R hn hr hpart).not_gt (copies_of_dvd hn hi hmon hd)
 push Not at hv
 have hv':V=⊥ := eq_bot_iff.mpr (fun P hP=>by rw[hv P hP];exact Submodule.zero_mem _)
 subst V
 simp
end Aster71.Banner.Divisor18
end
end
section
/-! Rank of a (1,2) slice and its contribution after removal of a common factor. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Angle18
open Finset Module Census Biv Contact Swell.Tiers MvPolynomial Deck Gauge Pool Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E} {δ : Derivation ℤ Φ Φ}
  {a b u w i j t z n k q r l p : ℕ} {f h : Polynomial Φ}

def stop (q r k : ℕ) := (2*r*(k+1)-1)/q

def drop (a w b u q r k : ℕ) :=
  let n := stop q r k
  «prefix» a w (n+1) - «prefix» (a-b) (w-u) (n+1-q)

def left (a w b u q r l k : ℕ) :=
  (l-k)*(massFast a w-massFast (a-b) (w-u)-drop a w b u q r k)

theorem stop_lt (hq : 0<q) (hr : 0<r) (k : ℕ) : q*stop q r k < 2*r*(k+1) := by
  have h := Nat.mul_div_le (2*r*(k+1)-1) q
  unfold stop
  have h0 : 0<2*r*(k+1) := by positivity
  omega

theorem rank_drop (hp : Banner.principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ha : w≤a) (hw : w-idx H≤a-H.totalDegree) (r k : ℕ) :
    finrank E (tailView φ a w (stop (width H) r k+1)) =
       drop a w H.totalDegree (idx H) (width H) r k := by
  have hc := tail_rank_sum hp hh hb hu (stop (width H) r k+1)
  rw [prefix_eq hw,prefix_eq ha] at hc
  dsimp only [drop]
  omega

theorem rank_main (hp : Banner.principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ha : w≤a) (hw : w-idx H≤a-H.totalDegree) :
    finrank E (Banner.tailView φ a w (w+1)) =
       massFast a w-massFast (a-H.totalDegree) (w-idx H) := by
  have hs : Banner.strip (a-H.totalDegree) (w-idx H) (w+1-Banner.width H) =
      Banner.strip (a-H.totalDegree) (w-idx H) (w-idx H+1) := by
    have hu' := Banner.width_bound H
    ext ν
    rw [Banner.strip_mem,Banner.strip_mem,Banner.tail_eq,Contact.ord_eq]
    omega
  have hc := Banner.tail_rank_sum hp hh hb hu (w+1)
  rw [hs,Swell.strip_all hw,Swell.strip_all ha] at hc
  omega

theorem left_eq (hp : Banner.principal φ H) (hh : H≠0) (hb : H.totalDegree≤a)
    (hu : idx H≤w) (ha : w≤a) (hw : w-idx H≤a-H.totalDegree) (r l k : ℕ) :
    (l-k)*(finrank E (Banner.tailView φ a w (w+1)) -
      finrank E (tailView φ a w (stop (width H) r k+1))) =
      left a w H.totalDegree (idx H) (width H) r l k := by
  rw [rank_main hp hh hb hu ha hw,rank_drop hp hh hb hu ha hw,left]

open Plane in
theorem no_copy (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) (hh : h≠0) (hf : f∈parts h) (hr : 0<r)
    (hroof : h∈roof φ l a w (stop (width H) r k+1))
    (hx : Transcendental (base φ 2) (f.coeff i))
    {v : Fin r → Φ}
    (hi : LinearIndependent (IntermediateField.adjoin (base φ 2) {f.coeff i}) v) :
    copies h f ≤ k := by
  have hq := width_lower (show pderiv 3 H≠0 by intro he;exact hn (by rw [he,map_zero]))
  have hlt := stop_lt (q:=width H) (by omega) hr k
  have hc := copy_width hp hφ hn hh hf hroof hx hi
  by_contra! hg
  rw [show r*copies h f*2=2*r*copies h f by ring] at hc
  exact hlt.not_ge ((Nat.mul_le_mul_left (2*r) hg).trans hc)

theorem width_band (hd : H.degreeOf 3 = 2) :
    4 ≤ width H ∧ 2*width H ≤ Banner.width H+2 := by
  have h3 : ∃ ν∈H.support, ν 3 = 2 := by
    have hv : (3:Coord) ∈ H.vars := mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
    obtain ⟨v,hv,_⟩ := (mem_vars_iff_mem_support 3).mp hv
    obtain ⟨ν,hν,he⟩ := H.support.exists_mem_eq_sup ⟨v,hv⟩ (fun x => x 3)
    refine ⟨ν,hν,?_⟩
    rw [degreeOf_eq_sup,he] at hd; exact hd
  constructor
  · obtain ⟨ν,hν,he⟩ := h3
    have ht : tail ν≤width H := highest scale H _ hν
    rw [tail_eq] at ht
    omega
  · obtain ⟨v,hv,_⟩ := h3
    obtain ⟨ν,hν,he⟩ := H.support.exists_mem_eq_sup ⟨v,hv⟩ (fun x => Finsupp.weight scale x)
    have hw : width H = tail ν := he
    have ht : Banner.tail ν ≤ Banner.width H := highest Banner.scale H _ hν
    have hu : ν 3 ≤ H.degreeOf 3 := monomial_le_degreeOf 3 hν
    rw [hw,tail_eq]
    rw [Banner.tail_eq] at ht
    omega

theorem width_range (hd : H.degreeOf 3 = 2) (hn : ∀ ν ∈ H.support, ν 3 = 2 → ν 2 = 0) :
    4 ≤ width H ∧ width H ≤ max 4 ((Banner.width H+1)/2) := by
  refine ⟨(width_band hd).1,Finset.sup_le fun ν hν => ?_⟩
  change tail ν ≤ _
  have ht : Banner.tail ν ≤ Banner.width H := highest Banner.scale H _ hν
  have hu : ν 3 ≤ H.degreeOf 3 := monomial_le_degreeOf 3 hν
  have hv := hn ν hν
  rw [tail_eq]
  rw [Banner.tail_eq] at ht
  omega

end Aster71.Banner.Angle18
end
section
/-! Turning either a heavy-factor witness or a failure of Guarded
into a rank bound for a polynomial layer. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Divisor18
open Finset Module Census Plane Pool Gauge Deck MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a w n i p l k r:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
def Witness(φ:MvPolynomial Coord E →ₐ[E] Φ)(r k:ℕ)(h:Polynomial Φ):=
 ∃f∈parts h,k<copies h f ∧
  ∃i,Transcendental (base φ 2) (f.coeff i) ∧
   ∃v:Fin r→Φ,LinearIndependent (IntermediateField.adjoin (base φ 2) {f.coeff i}) v
theorem witness[CharP Φ p](hp:principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*a<p)
  (hm:Multiplicity φ δ r)(hh:h≠0)(hr:h∈roof φ l a w (w+1))
  (hb:¬Guarded E δ h k):Witness φ r k h:=by
 unfold Guarded at hb
 push Not at hb
 obtain⟨f,hf,he,hk,i,hi⟩:=hb
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 have hx:Transcendental (base φ 2) (f.coeff i):=fun ha=>
  hi (constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr i) (copies_pos hf) ht ha hz)
 exact⟨f,hf,hk,i,hx,hm _ hz hx⟩
theorem rows[CharP Φ p](hk:0<k)(hl:l<p)(hv:V≤roof φ l a w (w+1))
  (hw:∀P∈V,P≠0→ Witness φ r k P)
  {U:Submodule E Φ}(hu:U≤tailView φ a w (w+1))
  (hn:∀R:Polynomial Φ,R≠0→(∀n,R.coeff n∈U)→ ¬Witness φ r k R):
  finrank E V≤(l-k)*(finrank E (tailView φ a w (w+1))-finrank E U):=by
 letI:Module.Finite E V:=Submodule.finiteDimensional_of_le hv
 refine narrow hu hk hl (fun _ h=>(mem_palette.mp (hv h)).1)
  (fun _ h=>(mem_palette.mp (hv h)).2) ?_
 intro P hP hz
 obtain⟨f,hf,hd,hi⟩:=hw P hP hz
 refine⟨f,hf,hd,?_⟩
 intro R hR hR' hf'
 by_contra! he
 exact hn R hR hR' ⟨f,hf',he,hi⟩
theorem angle[CharP Φ p](hk:0<k)(hl:l<p)(hr:0<r)
  (hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ha:w≤a)
  (hw:w-idx H≤a-H.totalDegree)(hv:V≤roof φ l a w (w+1))
  (hwit:∀P∈V,P≠0→ Witness φ r k P):
  finrank E V≤Angle18.left a w H.totalDegree (idx H) (Angle18.width H) r l k:=by
 rw[←Angle18.left_eq hp hh hb hu ha hw]
 refine rows hk hl hv hwit (Angle18.view_le ..) ?_
 rintro R hR hmem ⟨f,hf,hd,i,hx,v,hi⟩
 exact hd.not_ge (Angle18.no_copy (a:=a) (w:=w) (l:=R.natDegree)
  hp hφ hn hR hf hr (mem_palette.mpr ⟨le_rfl,hmem⟩) hx hi)
theorem ordinary[CharP Φ p](hk:0<k)(hl:l<p)
  (hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hnw:n≤w)(hnr:width H*n<6*r*(k+1))
  (hv:V≤roof φ l a w (w+1))
  (hwit:∀P∈V,P≠0→ Witness φ r k P):
  finrank E V≤(l-k)*(finrank E (tailView φ a w (w+1)) -
    finrank E (tailView φ a w (n+1))):=by
 refine rows hk hl hv hwit (view_mono _ _ _ (Nat.add_le_add_right hnw _)) ?_
 rintro R hR hmem ⟨f,hf,hd,i,hx,v,hi⟩
 have hr:R∈roof φ R.natDegree a w (n+1):=mem_palette.mpr ⟨le_rfl,hmem⟩
 have hc:Cut φ 2 Banner.scale (Banner.width H):=
  make_cut (by decide) (by decide) (by decide) (cap_equiv.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.width_bound hφ (ribbon_factor hφ hR hf (last_cap hr) i) (trans_block hx hi)
 change r*copies R f*(2*3)≤_ at hw
 rw[show r*copies R f*(2*3)=6*r*copies R f by ring] at hw
 exact hnr.not_ge ((Nat.mul_le_mul_left (6*r) hd).trans hw)
end Aster71.Banner.Divisor18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
def Within(Q:Submodule E Φ)(P:Φ[X]):Prop:= ∀j,P.coeff j∈Q
theorem Within.mult{P H:Φ[X]}(hP:Within Q P)(hH:Within S H)
  (hm:∀u∈Q,∀v∈S,u*v∈U):Within U (P*H):=by
 intro j
 rw[coeff_mul]
 exact U.sum_mem fun t _=>hm _ (hP _) _ (hH _)
def Flag(Q:Submodule E Φ)(f:Φ[X])(d:ℕ)(x:Φ):=
 ∃P:Φ[X],Within Q P∧f∣P∧P.natDegree≤d∧P.coeff d=x
theorem Flag.extend{x:Φ}(h:Flag Q f i x)(hi:i≤d):Flag Q f d x:=by
 obtain⟨P,hP,hf,hp,rfl⟩:=h
 refine⟨P*Polynomial.X^(d-i),?_,dvd_mul_of_dvd_left hf _,?_,?_⟩
 · intro n
   rw[coeff_mul_X_pow']
   split
   · exact hP _
   exact Q.zero_mem
 · exact natDegree_mul_le.trans (by rw[natDegree_X_pow];omega)
 rw[coeff_mul_X_pow',if_pos (Nat.sub_le _ _),show d-(d-i)=i by omega]
def leader(Q:Submodule E Φ)(f:Φ[X]):Submodule E Φ where
 carrier:={x | ∃d,Flag Q f d x}
 zero_mem':=⟨0,0,fun _=>by simp,dvd_zero _,by simp,by simp⟩
 add_mem':=by
  rintro x y ⟨i,hi⟩ ⟨j,hj⟩
  obtain⟨P,hP,hf,hp,rfl⟩:=hi.extend (le_max_left i j)
  obtain⟨H,hH,hg,hh,rfl⟩:=hj.extend (le_max_right i j)
  exact⟨max i j,P+H,fun k=>by rw[coeff_add];exact Q.add_mem (hP k) (hH k),
   dvd_add hf hg,natDegree_add_le_of_degree_le hp hh,coeff_add ..⟩
 smul_mem':=by
  rintro a x ⟨d,P,hP,hf,hp,rfl⟩
  refine⟨d,a•P,fun k=> ?_,?_,(natDegree_smul_le a P).trans hp,Polynomial.coeff_smul ..⟩
  · rw[Polynomial.coeff_smul];exact Q.smul_mem a (hP k)
  rw[Algebra.smul_def]
  exact dvd_mul_of_dvd_right hf _
theorem leader_le:leader Q f≤Q:=by
 rintro x ⟨d,P,hP,hf,hp,rfl⟩
 exact hP _
theorem leader_product(hm:∀u∈Q,∀v∈S,u*v∈U)
  {x y:Φ}(hx:x∈leader Q f)(hy:y∈S):x*y∈leader U f:=by
 obtain⟨d,P,hP,hf,hp,rfl⟩:=hx
 refine⟨d,P*C y,?_,dvd_mul_of_dvd_left hf _,natDegree_mul_le.trans ?_,?_⟩
 · intro n;rw[coeff_mul_C];exact hm _ (hP _) _ hy
 · simpa only[natDegree_C,add_zero] using hp
 rw[coeff_mul_C]
theorem separate(h:Disjoint (leader Q f) S)
  (P:Φ[X])(hP:∀n,P.coeff n∈S)(hQ:S≤Q)(hd:f∣P):P=0:=by
 have hh:P.coeff P.natDegree∈leader Q f:=
  ⟨P.natDegree,P,fun n=>hQ (hP n),hd,le_rfl,rfl⟩
 have he:=Submodule.disjoint_def.mp h _ hh (hP P.natDegree)
 rwa[coeff_natDegree,leadingCoeff_eq_zero] at he
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Koala73.Geometry Koala73.Loom
open Aster71.Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
abbrev face(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ) (a w:ℕ):=tailView φ a w (w+1)
theorem boxed(ha:H.totalDegree≤a)(hw:idx H≤w):
  φ H∈face φ a w:=by
 refine⟨H,?_,rfl⟩
 by_cases h:H=0
 · rw[h];exact Submodule.zero_mem _
 exact(tail_iff h).mpr ⟨ha,hw,Nat.lt_succ_of_le ((width_bound _).trans hw)⟩
theorem open_face{x:Φ}(hx:x∈face φ a w):
  ∃P,φ P=x∧P.totalDegree≤a∧idx P≤w:=by
 obtain⟨P,hP,hx⟩:=hx
 refine⟨P,hx,?_⟩
 by_cases h:P=0
 · rw[h];simp[idx,MvPolynomial.weightedTotalDegree]
 obtain⟨ha,hw,_⟩:=(tail_iff h).mp hP
 exact⟨ha,hw⟩
theorem face_mono(ha:a≤a')(hw:w≤w'):face φ a w≤face φ a' w':=by
 intro x hx
 obtain⟨P,rfl,hP,hQ⟩:=open_face hx
 exact boxed (hP.trans ha) (hQ.trans hw)
theorem face_mult(x:Φ)(hx:x∈face φ a w)(y:Φ)(hy:y∈face φ a' w'):
  x*y∈face φ (a+a') (w+w'):=by
 obtain⟨P,rfl,hP,hQ⟩:=open_face hx
 obtain⟨R,rfl,hR,hS⟩:=open_face hy
 rw[←map_mul]
 by_cases hp:P=0
 · simp[hp]
 by_cases hr:R=0
 · simp[hr]
 apply boxed
 · rw[MvPolynomial.totalDegree_mul_of_isDomain hp hr]
   exact Nat.add_le_add hP hR
 rw[idx,weight_mul _ hp hr]
 exact Nat.add_le_add hQ hS
theorem face_ne:face φ a w≠ ⊥ := by
 have h:φ 1∈face φ a w:=boxed (by simp) (by simp[idx,MvPolynomial.weightedTotalDegree])
 intro hh
 simpa[hh] using h
end Aster71.Banner.Brunn18
end
end
end
section
set_option autoImplicit false
section
/-! Normal forms of a cubic graph. Every leading term has a uniquely
determined pair of exponents and a polynomial coefficient of bounded degree. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cubic18
open Polynomial Finset
open scoped Classical
variable{F K:Type} [Field F][Field K][Algebra F K]
 {v a b c d e z:K}{i j k l p q r s W T R:ℕ}{P Q U V:K[X]}
/-- Polynomial of degree at most p in v. -/
def Small(F:Type)[Field F][Algebra F K](v:K)(p:ℕ)(a:K):=
 ∃f:F[X],f.natDegree≤p∧aeval v f=a
theorem Small.mono(ha:Small F v p a)(hp:p≤q):Small F v q a:=by
 obtain⟨f,hf,rfl⟩:=ha
 exact⟨f,hf.trans hp,rfl⟩
theorem Small.zero:Small F v p 0:=⟨0,by simp,by simp⟩
theorem Small.const(x:F):Small F v 0 (algebraMap F K x):=
 ⟨C x,by simp,aeval_C ..⟩
theorem Small.self(F:Type)[Field F][Algebra F K](v:K):Small F v 1 v:=
 ⟨(Polynomial.X:Polynomial F),by simp,by simp⟩
theorem Small.add(ha:Small F v p a)(hb:Small F v p b):Small F v p (a+b):=by
 obtain⟨f,hf,rfl⟩:=ha
 obtain⟨g,hg,rfl⟩:=hb
 exact⟨f+g,(natDegree_add_le ..).trans (max_le hf hg),map_add ..⟩
theorem Small.neg(ha:Small F v p a):Small F v p (-a):=by
 obtain⟨f,hf,rfl⟩:=ha
 exact⟨-f,by simpa using hf,map_neg ..⟩
theorem Small.mul(ha:Small F v p a)(hb:Small F v q b):Small F v (p+q) (a*b):=by
 obtain⟨f,hf,rfl⟩:=ha
 obtain⟨g,hg,rfl⟩:=hb
 exact⟨f*g,natDegree_mul_le.trans (Nat.add_le_add hf hg),map_mul ..⟩
theorem Small.pow(ha:Small F v p a)(n:ℕ):Small F v (n*p) (a^n):=by
 obtain⟨f,hf,rfl⟩:=ha
 exact⟨f^n,by rw[natDegree_pow];exact Nat.mul_le_mul_left _ hf,map_pow ..⟩
def weight(r:ℕ):=3*(r%3)+5*(r/3)
def atom(U V:K[X])(r:ℕ):=U^(r%3)*V^(r/3)
theorem weight_le(r:ℕ):5*r≤3*weight r:=by unfold weight;omega
def Reduced(F:Type)[Field F][Algebra F K](v:K)(U V:K[X])
  (l:ℕ)(P:K[X]):=
 ∃f:ℕ→K,(∀r,Small F v (l-weight r) (f r)) ∧
  (∀r,f r≠0→weight r≤l) ∧
  P= ∑r∈range (l+1),C (f r)*atom U V r
theorem Reduced.zero:Reduced F v U V l 0:=
 ⟨fun _=>0,fun _=>Small.zero,fun _ h=>False.elim (h rfl),by simp⟩
theorem Reduced.add(hP:Reduced F v U V l P)(hQ:Reduced F v U V l Q):
  Reduced F v U V l (P+Q):=by
 obtain⟨f,hf,hf',rfl⟩:=hP
 obtain⟨g,hg,hg',rfl⟩:=hQ
 refine⟨fun r=>f r+g r,fun r=>(hf r).add (hg r),?_,?_⟩
 · intro r h
   by_contra he
   exact h (by dsimp;rw[not_ne_iff.mp (mt (hf' r) he),not_ne_iff.mp (mt (hg' r) he),add_zero])
 simp only[map_add,add_mul,Finset.sum_add_distrib]
theorem Reduced.basic(hi:i<3)(hz:Small F v p z)
  (hl:p+3*i+5*j≤l):Reduced F v U V l (C z*U^i*V^j):=by
 let n:=i+3*j
 have hn:n<l+1:=by unfold n;omega
 have h₁:n%3=i:=by unfold n;omega
 have h₂:n/3=j:=by unfold n;omega
 have hw:weight n=3*i+5*j:=by rw[weight,h₁,h₂]
 refine⟨fun r=>if r=n then z else 0, ?_, ?_, ?_⟩
 · intro r
   dsimp
   split
   · subst r
     exact hz.mono (by omega)
   exact Small.zero
 · intro r h
   dsimp at h
   split at h
   · subst r;omega
   exact False.elim (h rfl)
 rw[sum_eq_single_of_mem n (mem_range.mpr hn)]
 · simp[atom,h₁,h₂,mul_assoc]
 intro r hr he
 simp[he]
/-- Coefficient bounds for a monic cubic relation of weighted degree nine. -/
structure Law(F:Type) [Field F] [Algebra F K] (v:K) (U V:K[X]):Prop where
 degreeU:U.natDegree=1
 degreeV:V.natDegree=3
 cubic:∃a b c d:K,Small F v 4 a∧Small F v 3 b∧Small F v 6 c ∧
  Small F v 9 d∧U^3=C a*V+C b*U^2+C c*U+C d
theorem Law.term(h:Law F v U V)(hz:Small F v p z)
  (hl:p+3*i+5*j≤l):Reduced F v U V l (C z*U^i*V^j):=by
 induction i using Nat.strong_induction_on generalizing j p z with
 | ind i ih=>
  by_cases hi:i<3
  · exact Reduced.basic hi hz hl
  obtain⟨a,b,c,d,ha,hb,hc,hd,he⟩:=h.cubic
  have h₀:=ih (i-3) (by omega) (j:=j+1) (hz.mul ha) (by omega)
  have h₁:=ih (i-3+2) (by omega) (j:=j) (hz.mul hb) (by omega)
  have h₂:=ih (i-3+1) (by omega) (j:=j) (hz.mul hc) (by omega)
  have h₃:=ih (i-3) (by omega) (j:=j) (hz.mul hd) (by omega)
  have eq:U^i=U^(i-3)*U^3:=by rw[←pow_add,Nat.sub_add_cancel (by omega)]
  rw[eq,he]
  convert ((h₀.add h₁).add h₂).add h₃ using 1
  simp only[pow_add,map_mul,pow_one]
  ring
theorem atom_degree(h:Law F v U V)(r:ℕ)(hz:z≠0):
  (C z*atom U V r).natDegree=r:=by
 have hu:U≠0:=fun e=>by have:=h.degreeU;simp[e] at this
 have hv:V≠0:=fun e=>by have:=h.degreeV;simp[e] at this
 rw[atom,natDegree_mul (C_ne_zero.mpr hz) (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)),
  natDegree_mul (pow_ne_zero _ hu) (pow_ne_zero _ hv),natDegree_C,natDegree_pow,natDegree_pow,
  h.degreeU,h.degreeV]
 omega
theorem Reduced.leading(hP:Reduced F v U V l P)(h:Law F v U V)(hp:P≠0):
  weight P.natDegree≤l∧ ∃z:K,Small F v (l-weight P.natDegree) z∧z≠0 ∧
   P.leadingCoeff=z*(atom U V P.natDegree).leadingCoeff:=by
 obtain⟨f,hf,hw,he⟩:=hP
 let S:=(range (l+1)).filter fun r=>f r≠0
 have hS:S.Nonempty:=by
  by_contra hh
  apply hp
  rw[he]
  refine Finset.sum_eq_zero fun r hr=> ?_
  have:f r=0:=by_contra fun h₁=>hh ⟨r,mem_filter.mpr ⟨hr,h₁⟩⟩
  simp[this]
 obtain⟨r,hr,hm⟩:=exists_max_image S id hS
 obtain⟨hr,hne⟩:=mem_filter.mp hr
 let g (s:ℕ):=C (f s)*atom U V s
 have hd:P.natDegree≤r:=by
  rw[he]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  by_cases hz:f s=0
  · simp[hz]
  rw[atom_degree h _ hz]
  exact hm s (mem_filter.mpr ⟨hs,hz⟩)
 have hc:P.coeff r=f r*(atom U V r).leadingCoeff:=by
  rw[he,finsetSum_coeff,sum_eq_single_of_mem r hr]
  · have hj:(g r).leadingCoeff=f r*(atom U V r).leadingCoeff:=by
     unfold g
     rw[leadingCoeff_mul,leadingCoeff_C]
    rw[leadingCoeff] at hj
    have hgr:(g r).natDegree=r:=atom_degree h _ hne
    rw[hgr] at hj
    exact hj
  intro s hs he'
  by_cases hz:f s=0
  · simp[hz]
  apply coeff_eq_zero_of_natDegree_lt
  rw[atom_degree h _ hz]
  exact lt_of_le_of_ne (hm s (mem_filter.mpr ⟨hs,hz⟩)) he'
 have hu:U≠0:=fun e=>by have:=h.degreeU;simp[e] at this
 have hv:V≠0:=fun e=>by have:=h.degreeV;simp[e] at this
 have hh:P.natDegree=r:=natDegree_eq_of_le_of_coeff_ne_zero hd (by
  rw[hc]
  exact mul_ne_zero hne (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv))))
 rw[hh]
 exact⟨hw r hne,f r,hf r,hne,by rw[leadingCoeff,hh,hc]⟩
end Aster71.Plane.Cubic18
end
end
section
/-! A multiplicity estimate for a pencil of polynomials on a cubic graph. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cubic18
open Polynomial Finset Module
open scoped Classical
variable{F K:Type} [Field F][Field K][Algebra F K]
 {v a b c d e z B:K}{i j k l p q r s W T R M:ℕ}{P Q U V Y₃ D:K[X]}
inductive Stripe(F:Type) [Field F] [Algebra F K] (v:K) (Y₃:K[X])
  (W T:ℕ):K[X]→ Prop where
 | zero:Stripe F v Y₃ W T 0
 | add {P Q:K[X]}:Stripe F v Y₃ W T P→ Stripe F v Y₃ W T Q→ Stripe F v Y₃ W T (P+Q)
 | term {p i j:ℕ} {z:K}:Small F v p z→p+2*i+3*j≤W→i+3*j≤T →
   Stripe F v Y₃ W T (C z*Polynomial.X^i*Y₃^j)
theorem Stripe.clear(hP:Stripe F v Y₃ W T P)(hB:Small F v 1 B)
  (h:Law F v (C B*Polynomial.X) (C B^2*Y₃))(hR:R=(W+T)/3):
  Reduced F v (C B*Polynomial.X) (C B^2*Y₃) (W+R) (C (B^R)*P):=by
 induction hP with
 | zero=>rw[mul_zero];exact Reduced.zero
 | add _ _ ih jh=>rw[mul_add];exact ih.add jh
 | @term p i j z hz hp ht=>
  have hr:i+2*j≤R:=by omega
  have he:C (B^R)*(C z*Polynomial.X^i*Y₃^j) =
    C (B^(R-(i+2*j))*z)*(C B*Polynomial.X)^i*(C B^2*Y₃)^j:=by
   rw[map_mul,map_pow,map_pow,mul_pow,mul_pow,←pow_mul]
   have hr':(C B)^R=(C B)^(R-(i+2*j))*((C B)^i*(C B)^(2*j)):=by
    rw[←pow_add,←pow_add,Nat.sub_add_cancel hr]
   rw[hr']
   ring
  rw[he]
  exact h.term ((hB.pow _).mul hz) (by omega)
theorem Small.rays{x u:K}(hx:Transcendental F x)(hu:u≠0)
  (hr:∀i≤M,Small F v p (u*x^i)):M≤p:=by
 choose f hdeg hf using fun i:Fin (M+1)=>hr i.val (by omega)
 let g (i:Fin (M+1)):degreeLT F (p+1):=
  ⟨f i,by rw[degreeLT_succ_eq_degreeLE,mem_degreeLE,←natDegree_le_iff_degree_le];exact hdeg i⟩
 have hi:LinearIndependent F g:=by
  apply LinearIndependent.of_comp ((aeval v).toLinearMap.comp (degreeLT F (p+1)).subtype)
  convert independent_times (trans_powers hx (M+1)) hu using 1
  funext i
  exact hf i
 have hi':=hi.map' (degreeLTEquiv F (p+1)).toLinearMap
  (LinearMap.ker_eq_bot.mpr (degreeLTEquiv F (p+1)).injective)
 have h:=hi'.fintype_card_le_finrank
 rw[finrank_pi,Fintype.card_fin,Fintype.card_fin] at h
 omega
theorem linear_coprime(hd:a*d-b*c≠0):
  IsCoprime (C c*Polynomial.X+C d) (C a*Polynomial.X+C b):=by
 refine⟨C ((a*d-b*c)⁻¹*a),C ((a*d-b*c)⁻¹*(-c)),?_⟩
 have hi:=congrArg (C:K →+* K[X]) (inv_mul_cancel₀ hd)
 simp only[map_neg,map_sub,map_mul,map_one] at hi ⊢
 linear_combination hi
theorem Law.bound(h:Law F v U V)(hD:Reduced F v U V l D)(hd:D≠0)
  (ha:a≠0)(hc:c≠0)(hdet:a*d-b*c≠0)
  (hx:Transcendental F (a/c))
  (hr:∀j≤M, ∃P,Reduced F v U V l P ∧
   P*(C c*Polynomial.X+C d)^j=D*(C a*Polynomial.X+C b)^j):
  8*M≤3*l:=by
 have hn:C a*Polynomial.X+C b≠0:=fun he=>by
  have ht:=natDegree_linear (b:=b) ha
  rw[he,natDegree_zero] at ht;omega
 have hq:C c*Polynomial.X+C d≠0:=fun he=>by
  have ht:=natDegree_linear (b:=d) hc
  rw[he,natDegree_zero] at ht;omega
 have hm:M≤D.natDegree:=by
  obtain⟨P,_,he⟩:=hr M le_rfl
  have h₀:(C c*Polynomial.X+C d)^M∣D*(C a*Polynomial.X+C b)^M:=by rw[←he];exact dvd_mul_left ..
  have h₁:IsCoprime ((C c*Polynomial.X+C d)^M) ((C a*Polynomial.X+C b)^M):=(linear_coprime hdet).pow
  have h₂:=natDegree_le_of_dvd (h₁.dvd_of_dvd_mul_right h₀) hd
  rwa[natDegree_pow,natDegree_linear hc,mul_one] at h₂
 obtain⟨hw,z,hz,hzne,hz'⟩:=hD.leading h hd
 have hA:(atom U V D.natDegree).leadingCoeff≠0:=by
  intro he
  rw[he,mul_zero] at hz'
  exact leadingCoeff_ne_zero.mpr hd hz'
 have hh:∀j≤M,Small F v (l-weight D.natDegree) (z*(a/c)^j):=by
  intro j hj
  obtain⟨P,hP,he⟩:=hr j hj
  have hp:P≠0:=fun he₀=>
   (mul_ne_zero hd (pow_ne_zero _ hn)) (by rw[←he,he₀,zero_mul])
  have hdg:P.natDegree=D.natDegree:=by
   have hdg:=congrArg Polynomial.natDegree he
   rw[natDegree_mul hp (pow_ne_zero _ hq),natDegree_mul hd (pow_ne_zero _ hn),
    natDegree_pow,natDegree_pow,natDegree_linear hc,natDegree_linear ha] at hdg
   omega
  obtain⟨_,x,hx',_,hx''⟩:=hP.leading h hp
  rw[hdg] at hx' hx''
  have hlead:=congrArg Polynomial.leadingCoeff he
  rw[leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_pow,
   leadingCoeff_linear ha,leadingCoeff_linear hc,hz',hx''] at hlead
  have heq:z*(a/c)^j=x:=by
   rw[div_pow,←mul_div_assoc]
   apply(div_eq_iff (pow_ne_zero j hc)).mpr
   apply mul_right_cancel₀ hA
   linear_combination -hlead
  rw[heq]
  exact hx'
 have:=Small.rays hx hzne hh
 have:=weight_le D.natDegree
 omega
/-- The slope bound for powers of a fractional linear generator. -/
theorem Stripe.bound(hD:Stripe F v Y₃ W T D)(hd:D≠0)(hB:Small F v 1 B)(hB₀:B≠0)
  (h:Law F v (C B*Polynomial.X) (C B^2*Y₃))
  (ha:a≠0)(hc:c≠0)(hdet:a*d-b*c≠0)
  (hx:Transcendental F (a/c))
  (hr:∀j≤M, ∃P,Stripe F v Y₃ W T P ∧
   P*(C c*Polynomial.X+C d)^j=D*(C a*Polynomial.X+C b)^j):
  8*M≤4*W+T:=by
 let R:=(W+T)/3
 have he:∀j≤M, ∃P,Reduced F v (C B*Polynomial.X) (C B^2*Y₃) (W+R) P ∧
   P*(C c*Polynomial.X+C d)^j=C (B^R)*D*(C a*Polynomial.X+C b)^j:=by
  intro j hj
  obtain⟨P,hP,hP'⟩:=hr j hj
  exact⟨_,hP.clear hB h rfl,by rw[mul_assoc,mul_assoc,hP']⟩
 have hh:=h.bound (hD.clear hB h (R:=R) rfl)
  (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hB₀)) hd) ha hc hdet hx he
 unfold R at hh
 omega
end Aster71.Plane.Cubic18
end
end
section
/-! A cubic vector field forces a fractional-linear first integral to have
a nonconstant value at infinity. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cubic18
open Polynomial Finset Module
open scoped Classical
variable{F K Φ:Type} [Field F][Field K][Field Φ][Algebra F K][Algebra K Φ]
 {x z:Φ}{D:Derivation ℤ Φ Φ}{a b c d r:K}{Y₃:K[X]}
local notation "ι" => algebraMap K Φ
private theorem not_quadratic(hx:Transcendental K x)(hd:Y₃.natDegree=3)
  (hy:aeval x Y₃=D x)(hr:r≠0)
  (P:K[X])(hp:P.natDegree≤2)(he:ι r*D x=aeval x P):False:=by
 have hi:C r*Y₃=P:=transcendental_iff_injective.mp hx
  (by rw[map_mul,aeval_C,hy,he])
 rw[←hi,natDegree_C_mul hr,hd] at hp
 omega
theorem generator_data(hx:Transcendental K x)(hd:Y₃.natDegree=3)
  (hy:aeval x Y₃=D x)
  (hK:∀r:K, ∃P:K[X],P.natDegree≤1∧aeval x P=D (ι r))
  (hF:∀r:K,IsAlgebraic F r→ ∃s:K,D (ι r)=ι s)
  (hz:Transcendental K z)(hfix:D z=0)
  (hm:z*(ι c*x+ι d)=ι a*x+ι b)(hn:ι c*x+ι d≠0):
  a≠0∧c≠0∧a*d-b*c≠0∧Transcendental F (a/c):=by
 have hdet:a*d-b*c≠0:=by
  have h:ι (a*d-b*c)≠0:=by
   rw[map_sub,map_mul,map_mul]
   have he:ι a*ι d-ι b*ι c=(ι a-z*ι c)*(ι c*x+ι d):=by
    linear_combination ι c*hm
   rw[he]
   exact mul_ne_zero (denom_ne hz hm hn) hn
  exact fun he=>h (by rw[he,map_zero])
 obtain⟨P,hp,hP⟩:=hK a
 obtain⟨Q,hq,hQ⟩:=hK b
 obtain⟨S,hs,hS⟩:=hK c
 obtain⟨T,ht,hT⟩:=hK d
 have hc:c≠0:=by
  intro hc
  rw[hc,map_zero,zero_mul,zero_add] at hm hn
  rw[hc,mul_zero,sub_zero] at hdet
  have hv:=congrArg D hm
  simp only[map_add,D.leibniz,hfix,smul_zero,add_zero,smul_eq_mul] at hv
  refine not_quadratic hx hd hy hdet ((C a*Polynomial.X+C b)*T -
   C d*(P*Polynomial.X+Q)) ?_ ?_
  · refine(natDegree_sub_le ..).trans (max_le
     (natDegree_mul_le.trans (Nat.add_le_add natDegree_linear_le ht)) ?_)
    refine natDegree_mul_le.trans ?_
    have hh:=natDegree_add_le (P*Polynomial.X) Q
    have hh':=natDegree_mul_le (p:=P) (q:=Polynomial.X)
    rw[natDegree_C]
    rw[natDegree_X] at hh'
    omega
  simp only[map_sub,map_add,map_mul,aeval_C,aeval_X,hP,hQ,hT]
  linear_combination D (ι d)*hm-ι d*hv
 have hu:Transcendental F (a/c):=by
  intro hu
  let u:=a/c
  obtain⟨f,hf⟩:=hF u hu
  let e:=b-u*d
  have hn':e≠0:=by
   intro hh
   apply hdet
   have he:b=a/c*d:=sub_eq_zero.mp hh
   rw[he];field_simp;ring
  have hh:(z-ι u)*(ι c*x+ι d)=ι e:=by
   have h:ι u*ι c=ι a:=by rw[←map_mul,show u*c=a from div_mul_cancel₀ _ hc]
   unfold e
   rw[map_sub,map_mul]
   linear_combination hm-x*h
  have hv:=congrArg D hh
  simp only[map_add,map_sub,D.leibniz,hfix,hf,zero_sub,smul_eq_mul] at hv
  obtain⟨L,hL₀,hL⟩:=hK e
  let J:K[X]:=C c*Polynomial.X+C d
  have hJ:J.natDegree≤1:=natDegree_linear_le
  refine not_quadratic hx hd hy (mul_ne_zero hn' hc)
   (L*J+C f*J^2-C e*(S*Polynomial.X+T)) ?_ ?_
  · have ht₀:=natDegree_mul_le (p:=S) (q:=Polynomial.X)
    rw[natDegree_X] at ht₀
    have h₁:(S*Polynomial.X+T).natDegree≤2:=
     (natDegree_add_le ..).trans (by omega)
    have h₂:(C f*J^2).natDegree≤2:=natDegree_mul_le.trans
     (by rw[natDegree_C,natDegree_pow];omega)
    refine(natDegree_sub_le ..).trans (max_le ((natDegree_add_le ..).trans
     (max_le (natDegree_mul_le.trans (Nat.add_le_add hL₀ hJ)) h₂)) ?_)
    exact natDegree_mul_le.trans (by rw[natDegree_C];omega)
  simp only[J,map_sub,map_add,map_mul,map_pow,aeval_C,aeval_X,hL,hS,hT]
  linear_combination -(ι c*D x+x*D (ι c)+D (ι d))*hh+(ι c*x+ι d)*hv
 exact⟨fun he=>hu.ne_zero (by rw[he,zero_div]),hc,hdet,hu⟩
theorem law_of_graph{v e:K}(hb:b≠0)
  (h₁:Small F v 4 a)(h₂:Small F v 1 b)(h₃:Small F v 3 c)
  (h₄:Small F v 5 d)(h₅:Small F v 7 e)
  (hd:Y₃.natDegree=3)
  (he:C a*Y₃+C b*Polynomial.X^3+C c*Polynomial.X^2 +
    C d*Polynomial.X+C e=0):
  Law F v (C b*Polynomial.X) (C b^2*Y₃):=by
 refine⟨natDegree_C_mul_X _ hb,?_, -a,-c,-(d*b),-(e*b^2),
  h₁.neg,h₃.neg,(h₄.mul h₂).neg,(h₅.mul (h₂.pow 2)).neg,?_⟩
 · rw[←map_pow,natDegree_C_mul (pow_ne_zero _ hb),hd]
 simp only[map_neg,map_mul,map_pow]
 linear_combination (C b)^2*he
end Aster71.Plane.Cubic18
end
end
section
/-! The first two coordinates give a rational tower, and the vector field
is affine in the next coordinate on the second field. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cubic18
open Polynomial Finset Module Deck
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {d₀:Derivation ℤ E E}{D:Derivation ℤ Φ Φ}{x y:Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
def uv(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(i:Fin 2):base φ 2:=
 ⟨axis φ i.castSucc.castSucc,base_axis (ι:=2) (j:=i.castSucc.castSucc) φ ⟨by fin_cases i<;>decide,by fin_cases i<;>decide⟩⟩
def ground(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ):IntermediateField E (base φ 2):=
 IntermediateField.adjoin E {uv φ 0}
theorem ground_trans(hi:AlgebraicIndependent E (first φ)):
  Transcendental (ground φ) (uv φ 1):=by
 have hh:AlgebraicIndependent E (uv φ):=
  AlgebraicIndependent.of_comp (base φ 2).val
   (hi.comp Fin.castSucc (Fin.castSucc_injective 2))
 have ht:=hh.transcendental_adjoin (i:=1) (s:={0}) (by decide)
 rw[Set.image_singleton] at ht
 rw[ground,IntermediateField.transcendental_adjoin_iff]
 exact ht
theorem ground_all(r:K):r∈IntermediateField.adjoin (ground φ) {uv φ 1}:=by
 change r∈(IntermediateField.adjoin (ground φ) {uv φ 1}).restrictScalars E
 rw[ground,IntermediateField.adjoin_adjoin_left]
 let S:=IntermediateField.adjoin E ({uv φ 0} ∪ {uv φ 1}:Set K)
 have he:K≤S.map (base φ 2).val:=by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
  apply IntermediateField.mem_map S |>.mpr
  rcases (show i=0∨i=1 by omega) with rfl|rfl
  · exact⟨uv φ 0,IntermediateField.subset_adjoin E _ (by simp),rfl⟩
  exact⟨uv φ 1,IntermediateField.subset_adjoin E _ (by simp),rfl⟩
 obtain⟨s,hs,he'⟩:=(IntermediateField.mem_map S).mp (he r.property)
 exact(show s=r from Subtype.ext he') ▸ hs
private theorem pure_simple{F L:Type} [Field F][Field L][Algebra F L]
  {v r:L}(hz:Transcendental F v)
  (ha:r∈IntermediateField.adjoin F {v})(hy:IsAlgebraic F r):
  ∃c:F,r=algebraMap F L c:=by
 obtain⟨R,hR⟩:=transfer_rat hz
 obtain⟨p,q,he⟩:=(IntermediateField.mem_adjoin_simple_iff F r).mp ha
 let f:=aeval (RatFunc.X:RatFunc F) p/aeval (RatFunc.X:RatFunc F) q
 have hf:R f=r:=by
  rw[he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have hg:IsAlgebraic F f:=(isAlgebraic_algHom_iff R R.injective).mp (hf.symm ▸ hy)
 have hc:∃c,f=RatFunc.C c:=by
  by_contra h
  exact f.transcendental_of_ne_C h hg
 obtain⟨c,hc⟩:=hc
 refine⟨c,?_⟩
 rw[←hf,hc]
 exact R.commutes c
theorem ground_motion(hi:AlgebraicIndependent E (first φ))(hf:Flow φ d₀ D)
  (r:K)(hr:IsAlgebraic (ground φ) r):∃s:K,D (κ r)=κ s:=by
 obtain⟨f,rfl⟩:=pure_simple (ground_trans hi) (ground_all r) hr
 have hh:D (κ f.val)∈K:=by
  refine IntermediateField.adjoin_induction (F:=E)
   (motive:=fun u _=>D (κ u)∈K) ?_ ?_ ?_ ?_ ?_ f.property
  · rintro _ (rfl:_=_)
    change D (axis φ 0)∈K
    rw[hf.next 0 (by decide)]
    exact base_axis φ ⟨by decide,by decide⟩
  · intro c
    rw[←IsScalarTower.algebraMap_apply,hf.start]
    exact(base φ 2).algebraMap_mem _
  · intro x y _ _ hx hy
    rw[map_add,map_add]
    exact add_mem hx hy
  · intro x _ hx
    rw[map_inv₀,D.leibniz_inv,smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem x.property) _)) hx
  intro x y _ _ hx hy
  rw[map_mul,D.leibniz,smul_eq_mul,smul_eq_mul]
  exact add_mem (mul_mem x.property hy) (mul_mem y.property hx)
 exact⟨⟨_,hh⟩,rfl⟩
def Affine(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(z:Φ):=
 ∃P:Polynomial (base φ 2),P.natDegree≤1∧aeval (axis φ 2) P=z
theorem Affine.constant(hz:x∈K):Affine φ x:=
 ⟨C ⟨_,hz⟩,by simp,aeval_C ..⟩
theorem Affine.mul(hz:x∈K)(hy:Affine φ y):Affine φ (x*y):=by
 obtain⟨P,hp,he⟩:=hy
 refine⟨C ⟨_,hz⟩*P,natDegree_mul_le.trans (by rw[natDegree_C];omega),?_⟩
 rw[map_mul,aeval_C,he]
 rfl
theorem Affine.add(hx:Affine φ x)(hy:Affine φ y):Affine φ (x+y):=by
 obtain⟨P,hp,he⟩:=hx
 obtain⟨Q,hq,hf⟩:=hy
 exact⟨P+Q,(natDegree_add_le ..).trans (max_le hp hq),by rw[map_add,he,hf]⟩
theorem base_motion(hf:Flow φ d₀ D)(r:K):Affine φ (D (κ r)):=by
 change Affine φ (D r.val)
 refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _=>Affine φ (D x))
  ?_ ?_ ?_ ?_ ?_ r.property
 · rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
   rcases (show i=0∨i=1 by omega) with rfl|rfl
   · rw[hf.next 0 (by decide)]
     exact Affine.constant (base_axis φ ⟨by decide,by decide⟩)
   rw[hf.next 1 (by decide)]
   exact⟨Polynomial.X,by simp,aeval_X ..⟩
 · intro c
   rw[hf.start]
   exact Affine.constant ((base φ 2).algebraMap_mem _)
 · intro x y _ _ hx hy
   rw[map_add]
   exact hx.add hy
 · intro x hx h
   rw[D.leibniz_inv,smul_eq_mul]
   exact Affine.mul (neg_mem (pow_mem (inv_mem hx) _)) h
 intro x y hx hy h k
 rw[D.leibniz,smul_eq_mul,smul_eq_mul]
 exact(Affine.mul hx k).add (Affine.mul hy h)
end Aster71.Plane.Cubic18
end
end
section
/-! Passage from the graph's bihomogeneous bounds to the cubic chart. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cubic18
open Finset Module Deck Koala73.Geometry Koala73.Loom
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {i j k W T:ℕ}{z:Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
def tilt(i:Coord):ℕ:=if i=2 then 1 else if i=3 then 3 else 0
theorem tilt_eq(x:Coord →₀ ℕ):Finsupp.weight tilt x=x 2+3*x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,tilt]
 omega
def entry(φ:MvPolynomial Coord E →ₐ[E] Φ)(e:E)(ν:Coord →₀ ℕ):base φ 2:=
 algebraMap E (base φ 2) e*uv φ 0^ν 0*uv φ 1^ν 1
theorem entry_small(e:E)(ν:Coord →₀ ℕ):
  Small F (uv φ 1) (ν 1) (entry φ e ν):=by
 let a:=algebraMap E (base φ 2) e*uv φ 0^ν 0
 have ha:a∈F:=mul_mem ((ground φ).algebraMap_mem _)
  (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) _)
 have h₀:Small F (uv φ 1) 0 a:=Small.const (⟨a,ha⟩:F)
 exact(h₀.mul ((Small.self F (uv φ 1)).pow (ν 1))).mono (by omega)
theorem entry_value(e:E)(ν:Coord →₀ ℕ):
  φ (MvPolynomial.monomial ν e) =
   κ (entry φ e ν)*axis φ 2^ν 2*axis φ 3^ν 3:=by
 rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
   MvPolynomial.C_eq_algebraMap,φ.commutes,entry,map_mul,map_mul,
   ←IsScalarTower.algebraMap_apply]
 simp only[Fin.prod_univ_succ,map_mul,map_pow]
 change algebraMap E Φ e*(axis φ 0^ν 0*(axis φ 1^ν 1 *
  (axis φ 2^ν 2*(axis φ 3^ν 3*_))))=_
 simp only[Fin.prod_univ_zero,map_one,mul_one,mul_assoc]
 rfl
theorem sheet_lift{Y₃:Polynomial K}(hY:Polynomial.aeval (axis φ 2) Y₃=axis φ 3)
  (hz:z∈sheet φ Fin.val tilt W T):
  ∃P,Stripe F (uv φ 1) Y₃ W T P∧Polynomial.aeval (axis φ 2) P=z:=by
 obtain⟨Q,hq,ht,rfl⟩:=hz
 have lift (s:Finset (Coord →₀ ℕ)) (hs:s⊆Q.support):
   ∃P,Stripe F (uv φ 1) Y₃ W T P∧Polynomial.aeval (axis φ 2) P =
    φ (∑ν∈s,MvPolynomial.monomial ν (Q.coeff ν)):=by
  induction s using Finset.induction_on with
  | empty=>exact⟨0,.zero,by simp⟩
  | @insert ν s hn ih=>
   have hν:=hs (mem_insert_self ν s)
   have hu:Contact.ord ν≤W:=hq ν hν
   rw[Contact.ord_eq] at hu
   have hv:=ht ν hν
   rw[tilt_eq] at hv
   obtain⟨P,hP,he⟩:=ih (fun _ h=>hs (mem_insert_of_mem h))
   refine⟨_,(Stripe.term (entry_small (φ:=φ) (Q.coeff ν) ν) hu hv).add hP,?_⟩
   rw[sum_insert hn,map_add,he,map_add,map_mul,map_mul,map_pow,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X,hY,entry_value]
 simpa only[←MvPolynomial.as_sum] using lift Q.support (fun _ h=>h)
def part(φ:MvPolynomial Coord E →ₐ[E] Φ)(H:MvPolynomial Coord E)
  (i j:ℕ):base φ 2:=
 ∑ν∈H.support,if ν 2=i∧ν 3=j then entry φ (H.coeff ν) ν else 0
theorem part_small(hw:WeightCap Fin.val 7 H)(i j:ℕ):
  Small F (uv φ 1) (7-2*i-3*j) (part φ H i j):=by
 let f (ν:Coord →₀ ℕ):=if ν 2=i∧ν 3=j then entry φ (H.coeff ν) ν else 0
 have aux (s:Finset (Coord →₀ ℕ)) (hs:s⊆H.support):
   Small F (uv φ 1) (7-2*i-3*j) (∑ν∈s,f ν):=by
  induction s using Finset.induction_on with
  | empty=>rw[sum_empty];exact Small.zero
  | @insert ν s hν ih=>
   rw[sum_insert hν]
   refine Small.add ?_ (ih (fun _ h=>hs (mem_insert_of_mem h)))
   have hj:Contact.ord ν≤7:=hw ν (hs (mem_insert_self ν s))
   rw[Contact.ord_eq] at hj
   unfold f
   split
   · exact(entry_small _ _).mono (by omega)
   exact Small.zero
 exact aux _ (fun _ h=>h)
theorem top_nonzero(hp:Banner.principal φ H)(hn:φ (MvPolynomial.pderiv 3 H)≠0)
  (ht:WeightCap tilt 3 H)(h:4<Banner.width H):part φ H 3 0≠0:=by
 have hh:H≠0:=fun he=>hn (by rw[he,map_zero,map_zero])
 obtain⟨ν,hν,hmax⟩:=H.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hh)
  (fun x=>Finsupp.weight Banner.scale x)
 have hv:4<Banner.tail ν:=by
  change 4<H.support.sup (fun x=>Finsupp.weight Banner.scale x) at h
  rwa[hmax] at h
 rw[Banner.tail_eq] at hv
 have hu:=ht ν hν
 rw[tilt_eq] at hu
 have h₂:ν 2=3:=by omega
 have h₃:ν 3=0:=by omega
 let S:=H.support.filter fun μ=>μ 2=3∧μ 3=0
 let P:= ∑μ∈S,MvPolynomial.monomial μ (H.coeff μ)
 have hP:P≠0:=by
  intro he
  have hh':P.coeff ν=H.coeff ν:=by
   unfold P
   rw[MvPolynomial.coeff_sum]
   simp only[MvPolynomial.coeff_monomial,sum_ite_eq',S,mem_filter,hν,h₂,h₃,
    and_self,↓reduceIte]
  exact MvPolynomial.mem_support_iff.mp hν (by rw[←hh',he,MvPolynomial.coeff_zero];rfl)
 have hd:P.degreeOf 3=0:=by
  refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le ..).trans
   (Finset.sup_le fun μ hμ=> ?_))
  obtain⟨hm,_,h₀⟩:=mem_filter.mp hμ
  rw[MvPolynomial.degreeOf_monomial_eq _ _ (MvPolynomial.mem_support_iff.mp hm),h₀]
 intro he
 have hd₃:MvPolynomial.pderiv 3 H≠0:=fun h=>hn (by rw[h,map_zero])
 apply Projection.independent hP hd hd₃
 apply Ideal.mem_span_singleton.mpr
 apply(hp P).mp
 have ht':φ P=κ (part φ H 3 0)*axis φ 2^3:=by
  unfold part P S
  rw[←sum_filter,map_sum,map_sum,sum_mul]
  apply sum_congr rfl
  intro μ hμ
  obtain⟨_,h₁,h₂⟩:=mem_filter.mp hμ
  rw[entry_value,h₁,h₂,pow_zero,mul_one]
 rw[ht',he,map_zero,zero_mul]
theorem part_total(ht:WeightCap tilt 3 H):
  φ H=κ (part φ H 0 1)*axis φ 3+κ (part φ H 3 0)*axis φ 2^3 +
   κ (part φ H 2 0)*axis φ 2^2+κ (part φ H 1 0)*axis φ 2 +
   κ (part φ H 0 0):=by
 conv_lhs=>rw[H.as_sum,map_sum]
 simp only[part,map_sum,sum_mul,←sum_add_distrib]
 refine Finset.sum_congr rfl fun ν hν=> ?_
 have hu:=ht ν hν
 rw[tilt_eq] at hu
 rw[entry_value]
 have hh:(ν 2=0∧ν 3=1)∨(ν 2=3∧ν 3=0)∨(ν 2=2∧ν 3=0) ∨
   (ν 2=1∧ν 3=0)∨(ν 2=0∧ν 3=0):=by omega
 rcases hh with ⟨h₂,h₃⟩|⟨h₂,h₃⟩|⟨h₂,h₃⟩|⟨h₂,h₃⟩|⟨h₂,h₃⟩<;>simp[h₂,h₃]
open Polynomial in
theorem chart(hp:Banner.principal φ H)(hn:φ (MvPolynomial.pderiv 3 H)≠0)
  (hw:WeightCap Fin.val 7 H)(ht:WeightCap tilt 3 H)(h:4<Banner.width H):
  ∃(B:K) (Y₃:Polynomial K),B≠0∧Small F (uv φ 1) 1 B ∧
   Y₃.natDegree=3∧Polynomial.aeval (axis φ 2) Y₃=axis φ 3 ∧
   Law F (uv φ 1) (C B*Polynomial.X) (C B^2*Y₃):=by
 let a:=part φ H 0 1
 let b:=part φ H 3 0
 let c:=part φ H 2 0
 let d:=part φ H 1 0
 let e:=part φ H 0 0
 let Q:Polynomial K:=C b*Polynomial.X^3+C c*Polynomial.X^2+C d*Polynomial.X+C e
 have hb:b≠0:=top_nonzero hp hn ht h
 have hQ:Q.natDegree=3:=natDegree_cubic hb
 have he:κ a*axis φ 3+aeval (axis φ 2) Q=0:=by
  unfold Q
  rw[map_add,map_add,map_add,map_mul,map_mul,map_mul,map_pow,map_pow,
   aeval_X,aeval_C,aeval_C,aeval_C,aeval_C]
  rw[←add_assoc,←add_assoc,←add_assoc]
  exact(part_total (φ:=φ) ht).symm.trans ((hp H).mpr (dvd_refl _))
 have ha:a≠0:=by
  intro ha
  rw[ha,map_zero,zero_mul,zero_add] at he
  have hz:Transcendental K (axis φ 2):=axis_trans (independent hp hn) 2
  have he':Q=0:=transcendental_iff_injective.mp hz (by rw[he,map_zero])
  rw[he',natDegree_zero] at hQ
  omega
 let Y₃:=C (-a⁻¹)*Q
 have hd:Y₃.natDegree=3:=by
  unfold Y₃
  rwa[natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero ha))]
 refine⟨b,Y₃,hb,part_small hw 3 0,hd,?_,law_of_graph (a:=a) (c:=c) (d:=d) (e:=e)
  hb (part_small hw 0 1) (part_small hw 3 0) (part_small hw 2 0)
  (part_small hw 1 0) (part_small hw 0 0) hd ?_⟩
 · have hne:κ a≠0:=(map_ne_zero_iff _ (algebraMap (base φ 2) Φ).injective).mpr ha
   unfold Y₃
   rw[map_mul,aeval_C,map_neg,map_inv₀,eq_neg_of_add_eq_zero_right he]
   field_simp
 have hy:C a*Y₃= -Q:=by
  unfold Y₃
  rw[←mul_assoc,←map_mul,mul_neg,mul_inv_cancel₀ ha,map_neg,map_one]
  ring
 rw[hy]
 unfold Q
 ring
end Aster71.Plane.Cubic18
end
end
section
/-! Multiplicities of constant factors on a cubic graph. The two weights
are the usual index and the exponents of the last two axes with weights 1 and 3. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cubic18
open Finset Module Deck Gauge Pool Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {i k W T M a w n m p:ℕ}{z u:Φ}{f h:Polynomial Φ}
local notation "K" => base φ 2
local notation "κ" => algebraMap (base φ 2) Φ
local notation "F" => ground φ
private theorem graph_mem(hφ:Fractions φ.toRingHom){Y₃:Polynomial K}
  (hy:Polynomial.aeval (axis φ 2) Y₃=axis φ 3)(z:Φ):z∈roofField φ:=by
 have hi (i:Coord):axis φ i∈roofField φ:=by
  by_cases h:i=3
  · rw[h,←hy]
    apply floor_le
    rw[floorRing,Algebra.adjoin_singleton_eq_range_aeval]
    exact⟨Y₃,rfl⟩
  exact floor_le (floor_axis φ (by omega))
 have hv (P:MvPolynomial Coord E):φ P∈roofField φ:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact floor_le (floor_active φ (kept_iff.mp (WeightCap.const _)))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (hi i)
 obtain⟨P,Q,hq,he⟩:=hφ z
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
open Polynomial in
theorem pencil(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hw:WeightCap Fin.val 7 H)(ht:WeightCap tilt 3 H)(hq:4<Banner.width H)
  (hz:δ z=0)(htr:Transcendental K z)(hg:axis φ 2∈IntermediateField.adjoin K {z})
  (hu:u≠0)(hs:∀j≤M,u*z^j∈sheet φ Fin.val tilt W T):
  8*M≤4*W+T:=by
 obtain⟨B,Y₃,hB,hB',hd₃,hy,hL⟩:=chart hp hn hw ht hq
 have hi:=independent hp hn
 have hx:Transcendental K (axis φ 2):=axis_trans hi 2
 obtain⟨D,hD,hDz⟩:=has_flow hd hn
 obtain⟨a,b,c,d,he,hne⟩:=mobius hx (graph_mem hφ hy z) hg
 have hxy:aeval (axis φ 2) Y₃=D (axis φ 2):=by
  rw[hD.next 2 (by decide)]
  exact hy
 obtain⟨ha,hc,hdet,htrans⟩:=generator_data hx hd₃ hxy (base_motion hD)
  (ground_motion hi hD) htr (hDz z hz) he hne
 obtain⟨Q,hQ,hQe⟩:=sheet_lift hy (show u∈sheet φ Fin.val tilt W T by
  simpa using hs 0 (Nat.zero_le M))
 have hQ₀:Q≠0:=fun he=>hu (by rw[←hQe,he,map_zero])
 refine hQ.bound hQ₀ hB' hB hL ha hc hdet htrans ?_
 intro j hj
 obtain⟨P,hP,hPe⟩:=sheet_lift hy (hs j hj)
 refine⟨P,hP,transcendental_iff_injective.mp hx ?_⟩
 simp only[map_mul,map_pow,map_add,aeval_C,aeval_X,hPe,hQe]
 rw[mul_assoc,←mul_pow,he]
theorem copy_bound(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hw:WeightCap Fin.val 7 H)(ht:WeightCap tilt 3 H)(hq:4<Banner.width H)
  (hh:h≠0)(hf:f∈parts h)
  (hcloud:cloud E h≤ sheet φ Fin.val tilt w n)
  (hz:δ (f.coeff i)=0)(htr:Transcendental K (f.coeff i))
  (hg:axis φ 2∈IntermediateField.adjoin K {f.coeff i}):
  8*copies h f≤4*w+n:=by
 obtain⟨y,c,hy,hs⟩:=asymptotic_spread hφ hh hcloud
 apply natural_coeff (c:=5*c)
 intro N
 have ht' (j:ℕ) (hj:j≤N*copies h f):
   y*h.leadingCoeff^N*f.coeff i^j∈sheet φ Fin.val tilt (N*w+c) (N*n+c):=by
  rw[mul_assoc]
  exact hs N _ (factor_member E hh hf i N j hj)
 have h:=pencil hp hφ hn hd hw ht hq hz htr hg
  (mul_ne_zero hy (pow_ne_zero N (Polynomial.leadingCoeff_ne_zero.mpr hh))) ht'
 convert h using 1<;>ring
/-- The only extra cost beyond the two affine sheets is a bound on total degree,
as in the ordinary guard. -/
theorem guarded[CharP Φ p](hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hv:H.totalDegree<p)(ha:H.totalDegree*a<p)
  (hw:WeightCap Fin.val 7 H)(ht:WeightCap tilt 3 H)(hq:4<Banner.width H)
  (hh:h≠0)(hmain:cloud E h≤ sheet φ (fun _=>1) (fun _=>1) a a)
  (hcloud:cloud E h≤ sheet φ Fin.val tilt w n)
  (hk:n≤k∨(n<2*(k+1)∧4*w+n<8*(k+1))):
  Guarded E δ h k:=by
 intro f hf he hm i
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 refine constant_of_fixed hp hφ hn hd hv (ribbon_factor hφ hh hf hmain i)
  (copies_pos hf) ha ?_ hz
 by_contra htr
 change Transcendental K (f.coeff i) at htr
 have hcut:Cut φ 2 tilt 3:=make_cut (by decide) (by decide) (by decide) ht
  ((hp H).mpr (dvd_refl _)) hn
 have hlast:cloud E h≤ sheet φ tilt tilt n n:=by
  intro z hz
  obtain⟨P,_,hP,he⟩:=hcloud hz
  exact⟨P,hP,hP,he⟩
 have hr:=ribbon_factor hφ hh hf hlast i
 rcases hk with hk | ⟨hk,hk'⟩
 · obtain⟨v,hv⟩:=single φ δ _ hz htr
   have h:=hcut.width_bound hφ hr (trans_block htr hv)
   change 1*copies _ _*(1*3)≤3*n at h
   omega
 by_cases hg:axis φ 2∈IntermediateField.adjoin K {f.coeff i}
 · have:=copy_bound hp hφ hn hd hw ht hq hh hf hcloud hz htr hg
   omega
 have hi:LinearIndependent (IntermediateField.adjoin K {f.coeff i})
   (fun j:Fin 2=>if j=0 then axis φ 2 else 1):=by
  apply linearIndependent_fin2.mpr
  simp only[one_ne_zero,↓reduceIte]
  refine⟨one_ne_zero,fun b hb=>hg ?_⟩
  rw[←hb,Algebra.smul_def,mul_one]
  exact b.property
 have h:=hcut.width_bound hφ hr (trans_block htr hi)
 change 2*copies _ _*(1*3)≤3*n at h
 omega
end Aster71.Plane.Cubic18
end
end
section
/-! Adapted from the Banner filtration of Arc024 and Arc025. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Tilt18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
abbrev scale:=Plane.Cubic18.tilt
def tail(x:Shape):=Finsupp.weight scale x
theorem tail_eq(x:Shape):tail x=x 2+3*x 3:=Plane.Cubic18.tilt_eq x
def width(F:MvPolynomial Coord E):=weightedTotalDegree scale F
theorem width_bound(F:MvPolynomial Coord E):width F≤ idx F:=by
 refine cap_equiv.mpr fun x hx=> ?_
 have hh:ord x≤ idx F:=highest Fin.val F _ hx
 change tail x≤_
 rw[tail_eq]
 rw[ord_eq] at hh
 omega
def strip(a w r:ℕ):=(Contact.entries a w w).filter (fun x=>tail x<r)
def tailBox(E:Type)[Field E](a w r:ℕ):=
 restrictSupport E (↑(strip a w r):Set Shape)
theorem strip_mem:x∈strip a w r↔x.degree≤a∧ord x≤w∧tail x<r:=by
 rw[strip,mem_filter,entry,ord_eq]
 omega
theorem tail_mem:F∈tailBox E a w r↔ ∀x∈F.support,x∈strip a w r:=
 mem_restrictSupport_iff E
theorem tail_mono(a w:ℕ):Monotone (tailBox E a w):=by
 intro r s hrs F hF
 refine tail_mem.mpr fun x hx=> ?_
 obtain⟨hx,hh,ht⟩:=strip_mem.mp (tail_mem.mp hF x hx)
 exact strip_mem.mpr ⟨hx,hh,ht.trans_le hrs⟩
theorem tail_iff(hn:F≠0):F∈tailBox E a w r↔
  F.totalDegree≤a∧idx F≤w∧width F<r:=by
 rw[tail_mem]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight scale y)
   refine⟨Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(strip_mem.mp (h x hx)).2.1,?_⟩
   rw[width,weightedTotalDegree,hg]
   exact(strip_mem.mp (h x hx)).2.2
 rintro ⟨ha,hw,hr⟩ x hx
 exact strip_mem.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (highest scale F _ hx).trans_lt hr⟩
instance tail_finite_space:Module.Finite E (tailBox E a w r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem tail_size(E:Type)[Field E](a w r:ℕ):
  finrank E (tailBox E a w r)=(strip a w r).card:=by
 rw[tailBox,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end Aster71.Banner.Tilt18
end
end
/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Tilt18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def residualTail(H:MvPolynomial Coord E)(a w r:ℕ):=
 tailBox E (a-H.totalDegree) (w-idx H) (r-width H)
def tailView(φ:MvPolynomial Coord E →ₐ[E] L)(a w r:ℕ):=
 (tailBox E a w r).map φ.toLinearMap
instance view_finite:Module.Finite E (tailView φ a w r):=by
 unfold tailView
 infer_instance
theorem tail_product(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w):
  H*F∈tailBox E a w r↔F∈residualTail H a w r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[tail_iff (mul_ne_zero hh he),residualTail,tail_iff he,totalDegree_mul_of_isDomain hh he,
  idx,width,weight_mul _ hh he,weight_mul _ hh he]
 unfold idx width at *
 omega
theorem tail_kernel(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):tailBox E a w r⊓LinearMap.ker φ.toLinearMap =
   (residualTail H a w r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈tailBox E a w r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(tail_product hh hb hu).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(tail_product hh hb hu).mpr hG,dvd_mul_right _ G⟩
theorem tail_rank_sum(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):finrank E (tailView φ a w r)+(strip (a-H.totalDegree) (w-idx H) (r-width H)).card =
   (strip a w r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (tailBox E a w r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,tail_kernel hp hh hb hu,inj_map_dim _ hx,
  residualTail,tail_size,tail_size] at hg
 exact hg
end Aster71.Banner.Tilt18
end
end
/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Tilt18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv MvPolynomial Census Koala73.Geometry Koala73.Loom
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def row(a w q t:ℕ):=(Contact.entries a w w).filter (fun x=>tail x+q=t)
theorem row_split(a w q t:ℕ):
  (strip a w (t+1-q)).card=(strip a w (t-q)).card+(row a w q t).card:=by
 have he:strip a w (t+1-q)=strip a w (t-q) ∪ row a w q t:=by
  ext x
  by_cases hx:x∈Contact.entries a w w<;>simp[row,strip,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem view_mono(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  Monotone (tailView φ a w):=
 fun _ _ hrs=>Submodule.map_mono (tail_mono a w hrs)
theorem view_start(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  tailView φ a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((tail_iff he).mp hF).2.2
 rw[hz,map_zero]
 exact zero_mem _
def increment(a w b u q t:ℕ):=(row a w 0 t).card-(row (a-b) (w-u) q t).card
theorem view_increment(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(t:ℕ):
  finrank E (tailView φ a w (t+1))=finrank E (tailView φ a w t)+
   increment a w H.totalDegree (idx H) (width H) t ∧
  (row (a-H.totalDegree) (w-idx H) (width H) t).card≤(row a w 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_mono φ a w (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=tail_rank_sum hp hh hb hu t
 have h₂:=tail_rank_sum hp hh hb hu (t+1)
 have he:=row_split a w 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_split,he] at h₂
 unfold increment
 omega
def roof(φ:MvPolynomial Coord E →ₐ[E] L)(l a w t:ℕ):=
 palette l (tailView φ a w t)
theorem roof_mono(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):
  Monotone (roof φ l a w):=fun _ _ ht=>palette_mono le_rfl (view_mono φ a w ht)
theorem roof_start(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):roof φ l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roof,view_start] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i
instance roof_finite:Module.Finite E (roof φ l a w t):=palette_finite
theorem roof_increment(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(l t:ℕ):
  finrank E (roof φ l a w (t+1))=finrank E (roof φ l a w t)+
   (l+1)*increment a w H.totalDegree (idx H) (width H) t:=by
 rw[roof,roof,palette_dim,palette_dim,(view_increment hp hh hb hu t).1,mul_add]
end Aster71.Banner.Tilt18
end
end
/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Tilt18
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Contact Biv
local notation "Coord" => Fin 4
variable{F G H R:Form k}{P Q S:Labels k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
theorem project_cap(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈rack k l a w):
  project k φ P∈roof φ l a w (w+1):=by
 obtain⟨hd,hf⟩:=in_rack.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply tail_mem.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨ha,hw,_⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact strip_mem.mpr ⟨ha,hw,by rw[tail_eq];rw[ord_eq] at hw;omega⟩
end Aster71.Banner.Tilt18
end
end
end
section
/-! Relate the new roof to the full space and the cubic guard. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Tilt18
open Finset Module Deck Gauge Pool Koala73.Geometry Koala73.Loom MvPolynomial
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {k l a w n m p:ℕ}{h:Polynomial Φ}
theorem width_lower(hn:pderiv 3 H≠0):3≤width H:=by
 have hi:=mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hn)
 obtain⟨ν,hν,h⟩:=(mem_vars_iff_mem_support 3).mp hi
 have ht:tail ν≤width H:=highest scale H _ hν
 rw[tail_eq] at ht
 have:=Finsupp.mem_support_iff.mp h
 omega
theorem width_three(hn:pderiv 3 H≠0)
  (ht:∀ν∈H.support,ν 2+3*ν 3≤3):width H=3:=by
 refine le_antisymm (Finset.sup_le fun ν hν=> ?_) (width_lower hn)
 change tail ν≤3
 rw[tail_eq]
 exact ht ν hν
theorem roof_full(hr:h∈roof φ l a w n):h∈Banner.roof φ l a w (w+1):=by
 obtain⟨hh,hp⟩:=mem_palette.mp hr
 refine mem_palette.mpr ⟨hh,fun i=> ?_⟩
 obtain⟨P,hP,he⟩:=hp i
 refine⟨P,Banner.tail_mem.mpr (fun x hx=> ?_),he⟩
 obtain⟨ha,hw,_⟩:=strip_mem.mp (tail_mem.mp hP x hx)
 exact Banner.strip_mem.mpr ⟨ha,hw,by rw[Banner.tail_eq];rw[Contact.ord_eq] at hw;omega⟩
theorem roof_cloud(hr:h∈roof φ l a w (n+1)):
  cloud E h≤ sheet φ Fin.val scale w n:=by
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(mem_palette.mp hr).2 i
 exact⟨P,fun x hx=>(strip_mem.mp (tail_mem.mp hP x hx)).2.1,
  fun x hx=>Nat.le_of_lt_succ (strip_mem.mp (tail_mem.mp hP x hx)).2.2,he⟩
theorem guarded[CharP Φ p](hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hv:H.totalDegree<p)(ha:H.totalDegree*a<p)
  (hw:WeightCap Fin.val 7 H)(ht:width H=3)(hq:4<Banner.width H)
  (hh:h≠0)(hr:h∈roof φ l a w (n+1))
  (hk:n≤k∨(n<2*(k+1)∧4*w+n<8*(k+1))):
  Guarded E δ h k:=by
 refine Plane.Cubic18.guarded hp hφ hn hd hv ha hw
  (cap_equiv.mp ht.le) hq hh ?_ (roof_cloud hr) hk
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(mem_palette.mp hr).2 i
 have hA:WeightCap (fun _=>1) a P:=by
  intro x hx
  rw[←Finsupp.degree_eq_weight_one]
  exact(strip_mem.mp (tail_mem.mp hP x hx)).1
 exact⟨P,hA,hA,he⟩
end Aster71.Banner.Tilt18
end
end
section
/-! Kernel-computable prefixes for the weight (1,3). -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Tilt18
open Finset Contact
open scoped Classical
def «prefix» (a w h : ℕ) := Slope18.tally 3 a w h
theorem prefix_eq{a w:ℕ}(ha:w≤a)(h:ℕ):
  (strip a w h).card = «prefix» a w h := by
 rw [«prefix»,←Slope18.tally_eq (Or.inr rfl) ha]
 congr 1
 ext x
 simp only[strip,mem_filter,tail_eq,Slope18.strip,Slope18.grade]
end Aster71.Banner.Tilt18
end
section
/-! Tiers with inclusive thresholds in the (1,3) weight. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Banner.Tilt18
open Finset Biv Contact Swell.Tiers
open scoped Classical
variable{a b u w i j t z n k q:ℕ}{o:Swell.Tiers}
theorem strip_all(ha:w≤a):(strip a w (w+1)).card=massFast a w:=by
 rw[←mass_fast ha,sizeBox]
 refine congrArg Finset.card (filter_true_of_mem ?_)
 intro x hx
 rw[tail_eq]
 rw[entry,ord_eq] at hx
 omega
theorem row_sum(a w q j:ℕ):
  (∑t∈range j,(row a w q t).card)=(strip a w (j-q)).card:=by
 induction j with
 | zero=>simp[strip]
 | succ j ih=>rw[sum_range_succ,ih,row_split]
theorem inc_sum(hf:∀t,(row (a-b) (w-u) q t).card≤(row a w 0 t).card)(j:ℕ):
  (∑t∈range j,increment a w b u q t) =
   (strip a w j).card-(strip (a-b) (w-u) (j-q)).card:=by
 have he:=sum_congr (s₁:=range j) rfl (fun t _=>
  show increment a w b u q t+(row (a-b) (w-u) q t).card=(row a w 0 t).card from
   Nat.sub_add_cancel (hf t))
 rw[sum_add_distrib,row_sum,row_sum,Nat.sub_zero] at he
 omega
theorem strip_mono(a w:ℕ)(h:i≤ j):
  (strip a w i).card≤(strip a w j).card:=
 card_le_card (fun _ hx=>mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le
  (mem_filter.mp hx).2 h⟩)
theorem inc_full(hf:∀t,(row (a-b) (w-u) q t).card≤(row a w 0 t).card)
  (ha:w≤a)(hr:w-u≤a-b)(hq:q≤u)(hu:u≤w):
  (∑t∈range (w+1),increment a w b u q t)≤ massFast a w-massFast (a-b) (w-u):=by
 rw[inc_sum hf,strip_all ha,←strip_all hr]
 exact Nat.sub_le_sub_left (strip_mono _ _ (by omega)) _
def reach(w r:ℕ):=min w r
def mark(w r:ℕ):=min r ((4*w+r)/8)
def feeAt(w z t:ℕ):List (ℕ×ℕ)→ℕ
 | []=>z
 | p::ps=>if t≤reach w p.1 then p.2 else feeAt w z t ps
def rowFee(o:Swell.Tiers)(w t:ℕ):=feeAt w o.z t o.levels
def rebate(a w b u z q:ℕ):List (ℕ×ℕ)→ℕ
 | []=>0
 | p::ps=>
  let s:=reach w p.1
  («prefix» a w (s+1) - «prefix» (a-b) (w-u) (s+1-q))*(first z ps-p.2) +
   rebate a w b u z q ps
theorem lowFee{ps:List (ℕ×ℕ)}(hv:valid z ps):
  first z ps≤feeAt w z t ps:=by
 induction ps with
 | nil=>exact le_rfl
 | cons p ps ih=>
  simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  rw[feeAt,first]
  split
  · exact le_rfl
  exact hv.1.trans (ih hv.2)
theorem savings{ps:List (ℕ×ℕ)}
  (hf:∀t,(row (a-b) (w-u) q t).card≤(row a w 0 t).card)
  (ha:w≤a)(hr:w-u≤a-b)(hu:q≤u)(huw:u≤w)
  (hv:valid z ps):
  (∑t∈range (w+1),increment a w b u q t*feeAt w z t ps) +
   rebate a w b u z q ps≤(massFast a w-massFast (a-b) (w-u))*z:=by
 induction ps with
 | nil=>
  simp only[rebate,feeAt,add_zero,←sum_mul]
  exact Nat.mul_le_mul_right _ (inc_full hf ha hr hu huw)
 | cons p ps ih=>
  simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  let s:=reach w p.1
  have hs:s≤w:=min_le_left ..
  let g:=first z ps-p.2
  let f:=increment a w b u q
  have h₁:=sum_le_sum (s:=range (w+1)) (fun t _=>
   show f t*feeAt w z t (p::ps)+f t*(if t≤s then g else 0) ≤
    f t*feeAt w z t ps by
    rw[←mul_add,feeAt]
    have ht:=lowFee (w:=w) (t:=t) hv.2
    change f t*((if t≤s then p.2 else _)+_)≤_
    apply Nat.mul_le_mul_left
    unfold g
    split<;>omega)
  rw[sum_add_distrib,Swell.piece_sum f (by omega:s≤w)] at h₁
  have h₂:=ih hv.2
  unfold f g at h₁
  rw[inc_sum hf,prefix_eq ha,prefix_eq hr] at h₁
  unfold s at h₁
  rw[rebate]
  omega
def test(o:Swell.Tiers)(N:ℕ→ℕ→Bool)(a w b u:ℕ):Bool:=
 decide (w≤a∧3≤u∧u≤w∧w-u≤a-b) &&
 (valid o.z o.levels &&
  decide ((massFast a w-massFast (a-b) (w-u))*o.z≤o.cap+rebate a w b u o.z 3 o.levels)) &&
 N (mark w w) o.z &&
 o.levels.all (fun p=>N (mark w (reach w p.1)) p.2)
theorem bound{N:ℕ→ℕ→Bool}(h:test o N a w b u=true)
  (hf:∀t,(row (a-b) (w-u) 3 t).card≤(row a w 0 t).card):
  (∑t∈range (w+1),increment a w b u 3 t*rowFee o w t)≤o.cap:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨ha,h3,hu,hr⟩,hv,hc⟩,_⟩,_⟩:=h
 exact Nat.le_of_add_le_add_right ((savings hf ha hr h3 hu hv).trans hc)
theorem mark_valid(hn:n≤t)(ht:t≤w):
  n≤mark w t∨(n<2*(mark w t+1)∧4*w+n<8*(mark w t+1)):=by
 unfold mark
 omega
theorem node{N:ℕ→ℕ→Bool}(h:test o N a w b u=true)(hn:n≤w):
  ∃k,(n≤k∨(n<2*(k+1)∧4*w+n<8*(k+1)))∧N k (rowFee o w n)=true:=by
 simp only[test,Bool.and_eq_true] at h
 obtain⟨⟨_,hz⟩,hs⟩:=h
 unfold rowFee
 generalize o.levels=xs at hs ⊢
 induction xs with
 | nil=>exact⟨mark w w,mark_valid hn le_rfl,hz⟩
 | cons p ps ih=>
  simp only[List.all_cons,Bool.and_eq_true] at hs
  rw[feeAt]
  split
  · rename_i ht
    exact⟨_,mark_valid ht (min_le_left ..),hs.1⟩
  exact ih hs.2
end Aster71.Banner.Tilt18
end
section
/-! Strengthening the (1,3) slice by adjoining a narrow strip on each higher row. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Ridge18
open Finset Module Contact Biv Census MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{F H:MvPolynomial Coord E}
 {x:Shape}{a b u w i j t z n k q r l p:ℕ}
def strip(a w k n:ℕ):=
 (Tilt18.strip a w (n+1)).filter (fun x=>Tilt18.tail x≤k∨x 2<3∧x 1≤k)
def box(E:Type)[Field E](a w k n:ℕ):=
 restrictSupport E (↑(strip a w k n):Set Shape)
def view(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w k n:ℕ):=
 (box E a w k n).map φ.toLinearMap
theorem strip_mem:x∈strip a w k n↔x.degree≤a∧ord x≤w∧Tilt18.tail x≤n ∧
  (Tilt18.tail x≤k∨x 2<3∧x 1≤k):=by
 rw[strip,mem_filter,Tilt18.strip_mem]
 omega
theorem box_mem:F∈box E a w k n↔ ∀x∈F.support,x∈strip a w k n:=
 mem_restrictSupport_iff E
instance finite_box:Module.Finite E (box E a w k n):=
 Module.Finite.of_basis (basisRestrictSupport E _)
instance finite_view:Module.Finite E (view φ a w k n):=by unfold view;infer_instance
theorem box_size(E:Type)[Field E](a w k n:ℕ):
  finrank E (box E a w k n)=(strip a w k n).card:=by
 rw[box,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
theorem box_le(E:Type)[Field E](a w k n:ℕ):
  box E a w k n≤Tilt18.tailBox E a w (n+1):=by
 intro P hP
 exact Tilt18.tail_mem.mpr (fun x hx=>(mem_filter.mp (box_mem.mp hP x hx)).1)
theorem view_le_tilt(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w k n:ℕ):
  view φ a w k n≤Tilt18.tailView φ a w (n+1):=
 Submodule.map_mono (box_le ..)
theorem view_le(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w k n:ℕ):
  view φ a w k n≤Banner.tailView φ a w (w+1):=by
 apply Submodule.map_mono
 intro P hP
 refine Banner.tail_mem.mpr (fun x hx=> ?_)
 obtain⟨ha,hw,_⟩:=strip_mem.mp (box_mem.mp hP x hx)
 exact Banner.strip_mem.mpr ⟨ha,hw,by rw[Banner.tail_eq];rw[ord_eq] at hw;omega⟩
theorem small_le(E:Type)[Field E](a w k n:ℕ)(h:k≤n):
  Tilt18.tailBox E a w (k+1)≤box E a w k n:=by
 intro P hP
 refine box_mem.mpr (fun x hx=> ?_)
 obtain⟨ha,hw,ht⟩:=Tilt18.strip_mem.mp (Tilt18.tail_mem.mp hP x hx)
 exact strip_mem.mpr ⟨ha,hw,by omega,Or.inl (by omega)⟩
def slope(k:ℕ)(i:Coord):ℕ:=if i=2 then k+2 else if i=3 then 3*(k+1) else 0
theorem slope_eq(k:ℕ)(x:Shape):
  Finsupp.weight (slope k) x=(k+1)*Tilt18.tail x+x 2:=by
 rw[Finsupp.weight_eq_sum,Tilt18.tail_eq]
 simp[Fin.sum_univ_succ,smul_eq_mul,slope]
 ring
theorem slope_lower(ht:Tilt18.width H=3)(hq:4<Banner.width H)(k:ℕ):
  (k+1)*3+3≤weightedTotalDegree (slope k) H:=by
 have hh:H≠0:=fun he=>by simp[he,Banner.width,weightedTotalDegree] at hq
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hh)
  (fun x=>Finsupp.weight Banner.scale x)
 have hz:4<Banner.tail x:=by rw[Banner.width,weightedTotalDegree,he] at hq;exact hq
 have hu:Tilt18.tail x≤3:=(highest Tilt18.scale H _ hx).trans ht.le
 rw[Banner.tail_eq] at hz
 rw[Tilt18.tail_eq] at hu
 refine le_trans ?_ (highest (slope k) H _ hx)
 rw[slope_eq,Tilt18.tail_eq,show x 2=3 by omega,show x 3=0 by omega]
theorem slope_floor(hF:F≠0)(k:ℕ):
  (k+1)*Tilt18.width F≤weightedTotalDegree (slope k) F:=by
 obtain⟨x,hx,he⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hF)
  (fun x=>Finsupp.weight Tilt18.scale x)
 refine le_trans ?_ (highest (slope k) F _ hx)
 rw[slope_eq,Tilt18.width,weightedTotalDegree,he]
 exact Nat.le_add_right ..
theorem slope_upper(hf:F∈box E a w k n)(hr:k<Tilt18.width F):
  weightedTotalDegree (slope k) F≤(k+1)*Tilt18.width F+2:=by
 refine Finset.sup_le fun x hx=> ?_
 rw[slope_eq]
 have ht:Tilt18.tail x≤Tilt18.width F:=highest Tilt18.scale F _ hx
 rcases (strip_mem.mp (box_mem.mp hf x hx)).2.2.2 with h|h
 · have hh:=Nat.mul_le_mul_left (k+1) (show Tilt18.tail x+1≤Tilt18.width F by omega)
   rw[Nat.mul_add,Nat.mul_one] at hh
   rw[Tilt18.tail_eq] at h hh ⊢
   omega
 exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) (by omega)
theorem product(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (ht:Tilt18.width H=3)(hq:4<Banner.width H):
  H*F∈box E a w k (2*k)↔F∈Tilt18.residualTail H a w (k+1):=by
 rw[←Tilt18.tail_product hh hb hu]
 refine⟨fun hf=> ?_,fun hf=>small_le E a w k (2*k) (by omega) hf⟩
 by_cases hF:F=0
 · rw[hF,mul_zero];exact zero_mem _
 have hc:=box_le _ _ _ _ _ hf
 rw[Tilt18.tail_iff (mul_ne_zero hh hF)] at hc ⊢
 refine⟨hc.1,hc.2.1,?_⟩
 by_contra! hn
 have h:=slope_upper hf (by omega)
 rw[weight_mul _ hh hF,Tilt18.width,weight_mul _ hh hF] at h
 have he:weightedTotalDegree Tilt18.scale H=3:=ht
 rw[he,Nat.mul_add] at h
 have h₀:=slope_lower ht hq k
 have h₁:=slope_floor hF k
 unfold Tilt18.width at h₁
 omega
theorem rank_sum(hp:Banner.principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:Tilt18.width H=3)(hq:4<Banner.width H)(k:ℕ):
  finrank E (view φ a w k (2*k))+
   (Tilt18.strip (a-H.totalDegree) (w-idx H) (k+1-3)).card =
   (strip a w k (2*k)).card:=by
 have hk:box E a w k (2*k)⊓LinearMap.ker φ.toLinearMap =
   (Tilt18.residualTail H a w (k+1)).map (LinearMap.mulLeft E H):=by
  ext F
  rw[Submodule.mem_inf,LinearMap.mem_ker]
  change F∈box E a w k (2*k)∧φ F=0↔_
  rw[hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact⟨G,(product hh hb hu ht hq).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact⟨(product hh hb hu ht hq).mpr hG,dvd_mul_right _ G⟩
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (box E a w k (2*k))).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,hk,inj_map_dim _ hx,
  Tilt18.residualTail,Tilt18.tail_size,box_size,ht] at hg
 exact hg
end Aster71.Banner.Ridge18
end
end
end
section
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
variable{ι κ:Type} [Fintype ι][Fintype κ]{P:ι→Φ[X]}{G:κ→Φ[X]}
def packed(P:ι→Φ[X])(c:ι→Fin N→E):Φ[X]:=
 ∑i, ∑j,c i j•(P i*Polynomial.X^j.val)
def FreeOver(E:Type)[Field E][Algebra E Φ](f:Φ[X])(P:ι→Φ[X]):=
 ∀N:ℕ, ∀c:ι→Fin N→E,f∣packed P c→ ∀i j,c i j=0
theorem packed_sum(P:ι→Φ[X])(G:κ→Φ[X])(c:ι ⊕ κ→Fin N→E):
  packed (Sum.elim P G) c =
  packed P (fun i=>c (.inl i))+packed G (fun i=>c (.inr i)):=by
 simp[packed,Fintype.sum_sum_type]
theorem packed_zero{c:ι→Fin N→E}(h:∀i j,c i j=0):packed P c=0:=by
 simp[packed,h]
theorem free_pair(hp:FreeOver E f P)(hg:FreeOver E 0 G)
  (hd:∀i,f∣G i):FreeOver E 0 (Sum.elim P G):=by
 intro N c h
 rw[zero_dvd_iff,packed_sum] at h
 have hm:f∣packed G (fun i=>c (.inr i)):=by
  apply Finset.dvd_sum
  intro i _
  apply Finset.dvd_sum
  intro j _
  rw[Algebra.smul_def]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hd i) _) _
 have h₁:=hp N (fun i=>c (.inl i)) (by rw[eq_neg_of_add_eq_zero_left h];exact dvd_neg.mpr hm)
 rw[packed_zero h₁,zero_add] at h
 rintro (i|i)
 · exact h₁ i
 exact hg N (fun i=>c (.inr i)) (zero_dvd_iff.mpr h) i
theorem packed_mult(g:Φ[X])(c:ι→Fin N→E):
  packed (fun i=>g*P i) c=g*packed P c:=by
 simp only[packed,Finset.mul_sum,mul_assoc,mul_smul_comm]
theorem free_step{z:Φ}(hz:z≠0)(hf:f≠0)
  (hp:FreeOver E f P)(hg:FreeOver E (f^k) G):
  FreeOver E (f^(k+1)) (Sum.elim P (fun i=>(f*C z)*G i)):=by
 intro N c h
 rw[packed_sum,packed_mult,pow_succ',mul_assoc f] at h
 have ht:=(dvd_mul_right f (f^k)).trans h
 have h₁:=hp N (fun i=>c (.inl i))
  (by simpa using dvd_sub ht (dvd_mul_right f (C z*packed G (fun i=>c (.inr i)))))
 rw[packed_zero h₁,zero_add] at h
 have h₂:=(mul_dvd_mul_iff_left hf).mp h
 have h₃:f^k∣packed G (fun i=>c (.inr i)):=by
  have hx:=dvd_mul_of_dvd_left h₂ (C z⁻¹)
  rwa[mul_comm _ (C z⁻¹),←mul_assoc,←map_mul,inv_mul_cancel₀ hz,map_one,one_mul] at hx
 rintro (i|i)
 · exact h₁ i
 exact hg N (fun i=>c (.inr i)) h₃ i
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
variable{ι κ:Type} [Fintype ι][Fintype κ]{P:ι→Φ[X]}{G:κ→Φ[X]}
theorem shifted_independent(hp:FreeOver E 0 P)(N:ℕ):
  LinearIndependent E (fun i:ι×Fin N=>P i.1*Polynomial.X^i.2.val):=by
 apply Fintype.linearIndependent_iff.mpr
 intro c h
 rw[Fintype.sum_prod_type] at h
 have hh:=hp N (fun i j=>c (i,j)) (zero_dvd_iff.mpr h)
 exact fun i=>hh i.1 i.2
def window(Q:Submodule E Φ)(l:ℕ):Submodule E Φ[X] where
 carrier:={P | Within Q P∧P.natDegree≤l}
 zero_mem':=⟨fun _=>by simp,by simp⟩
 add_mem':=by
  rintro P R ⟨hP,ht⟩ ⟨hR,hs⟩
  exact⟨fun i=>by rw[coeff_add];exact Q.add_mem (hP _) (hR _),
   natDegree_add_le_of_degree_le ht hs⟩
 smul_mem':=by
  rintro a P ⟨hp,ht⟩
  exact⟨fun i=>by rw[Polynomial.coeff_smul];exact Q.smul_mem _ (hp _),
   (natDegree_smul_le _ _).trans ht⟩
def record(Q:Submodule E Φ)(l:ℕ):window Q l →ₗ[E] (Fin (l+1)→Q) where
 toFun P j:=⟨P.val.coeff j.val,P.property.1 _⟩
 map_add' P H:=by funext i;apply Subtype.ext;exact coeff_add ..
 map_smul' a P:=by funext i;apply Subtype.ext;exact Polynomial.coeff_smul ..
theorem record_inj:Function.Injective (record Q l):=by
 rw[←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
 intro P hp
 apply Subtype.ext
 change P.val=0
 ext i
 rw[coeff_zero]
 by_cases hi:i<l+1
 · exact congrArg Subtype.val (congrFun hp ⟨i,hi⟩)
 exact coeff_eq_zero_of_natDegree_lt (P.property.2.trans_lt (by omega))
theorem free_bound[Module.Finite E Q](hp:FreeOver E 0 P)
  (hq:∀i,Within Q (P i)):Fintype.card ι≤finrank E Q:=by
 let l:=Finset.univ.sup (fun i=>(P i).natDegree)
 refine eventual _ _ l ?_
 intro N
 have hb:∀i:ι×Fin N,P i.1*Polynomial.X^i.2.val∈window Q (N+l):=by
  intro i
  constructor
  · intro j
    rw[coeff_mul_X_pow']
    split
    · exact hq _ _
    exact Q.zero_mem
  have hi:(P i.1).natDegree≤l:=Finset.le_sup
   (f:=fun a=>(P a).natDegree) (Finset.mem_univ i.1)
  exact natDegree_mul_le.trans (by rw[natDegree_X_pow];omega)
 let v:ι×Fin N→window Q (N+l):=fun i=>⟨_,hb i⟩
 have hv:LinearIndependent E v:=
  LinearIndependent.of_comp (window Q (N+l)).subtype (shifted_independent hp N)
 have hm:=(hv.map' (record Q (N+l)) (LinearMap.ker_eq_bot.mpr record_inj)).fintype_card_le_finrank
 rw[Fintype.card_prod,Fintype.card_fin,mul_comm] at hm
 simpa only[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
  Fintype.card_fin,smul_eq_mul] using hm
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
variable{ι κ:Type} [Fintype ι][Fintype κ]{P:ι→Φ[X]}{G:κ→Φ[X]}
theorem free_leads{v:ι→Φ}(h:LinearIndependent E v)
  (ht:∀i,(P i).natDegree≤d)(htop:∀i,(P i).coeff d=v i):
  FreeOver E 0 P:=by
 intro N
 induction N with
 | zero=>intro c _ i j;exact Fin.elim0 j
 | succ N ih=>
  intro c hc
  rw[zero_dvd_iff] at hc
  let u:=fun i (j:Fin N)=>c i (Fin.castSucc j)
  have hs:packed P u + ∑i,c i (Fin.last N)•(P i*Polynomial.X^N)=0:=by
   simpa only[packed,Fin.sum_univ_castSucc,Finset.sum_add_distrib,Fin.val_last,
    Fin.val_castSucc,u] using hc
  have h0:(packed P u).coeff (d+N)=0:=by
   simp only[packed,Polynomial.finsetSum_coeff,Polynomial.coeff_smul]
   refine Finset.sum_eq_zero fun i _=>Finset.sum_eq_zero fun j _=> ?_
   rw[coeff_eq_zero_of_natDegree_lt,smul_zero]
   exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];have:=ht i;omega)
  have he:=congrArg (fun p:Φ[X]=>p.coeff (d+N)) hs
  simp only[coeff_add,h0,zero_add,finsetSum_coeff,Polynomial.coeff_smul,
   coeff_mul_X_pow,htop,coeff_zero] at he
  have hh:=Fintype.linearIndependent_iff.mp h (fun i=>c i (Fin.last N)) he
  simp only[hh,zero_smul,Finset.sum_const_zero,add_zero] at hs
  intro i j
  refine Fin.lastCases (hh i) ?_ j
  exact fun j=>ih u (zero_dvd_iff.mpr hs) i j
theorem free_lift[Module.Finite E Q](f:Φ[X]):
  ∃P:Fin (finrank E (leader Q f))→Φ[X],
   FreeOver E 0 P∧(∀i,Within Q (P i))∧ ∀i,f∣P i:=by
 letI:Module.Finite E (leader Q f):=Submodule.finiteDimensional_of_le leader_le
 let B:=Module.finBasis E (leader Q f)
 let v:=(leader Q f).subtype ∘ B
 have hb:LinearIndependent E v:=B.linearIndependent.map' _
  (LinearMap.ker_eq_bot.mpr (leader Q f).subtype_injective)
 have hv:∀i,∃d,Flag Q f d (v i):=fun i=>(B i).property
 choose d hd using hv
 let A:=Finset.univ.sup d
 have hw:=fun i=>(hd i).extend (show d i≤A from Finset.le_sup (Finset.mem_univ i))
 unfold Flag at hw
 choose P hp hf ht hh using hw
 exact⟨P,free_leads hb ht hh,hp,hf⟩
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
variable{ι κ:Type} [Fintype ι][Fintype κ]{P:ι→Φ[X]}{G:κ→Φ[X]}
open Plane.BM18
theorem free_root[Fact (Irreducible f)]{v:ι→Φ}
  (ht:Transcendental E (AdjoinRoot.root f))
  (hi:LinearIndependent (RootBase E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i))):
  FreeOver E f (fun i=>C (v i)):=by
 intro N c hc
 let K:=RootBase E f
 let x:K:=⟨AdjoinRoot.root f,IntermediateField.mem_adjoin_simple_self E _⟩
 let p:ι→ Polynomial E:=fun i=> ∑j,C (c i j)*Polynomial.X^j.val
 let t (i:ι):=aeval x (p i)
 have hval (i:ι):algebraMap K (AdjoinRoot f) (t i) =
   aeval (AdjoinRoot.root f) (p i):=by
  simp only[t,p,map_sum,map_mul,aeval_C,map_pow,aeval_X,←IsScalarTower.algebraMap_apply]
  rfl
 have hsum: ∑i,t i•algebraMap Φ (AdjoinRoot f) (v i)=0:=by
  have hh:=AdjoinRoot.mk_eq_zero.mpr hc
  rw[packed,map_sum] at hh
  refine Eq.trans (Finset.sum_congr rfl fun i _=> ?_) hh
  rw[Algebra.smul_def,hval]
  simp only[p,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _=> ?_
  simp only[map_mul,aeval_C,map_pow,aeval_X,Algebra.smul_def,Polynomial.algebraMap_apply,
   AdjoinRoot.mk_C,AdjoinRoot.mk_X]
  rw[mul_assoc,mul_comm (AdjoinRoot.root f^_),IsScalarTower.algebraMap_apply E Φ (AdjoinRoot f)]
  rfl
 intro i j
 have hu:=Fintype.linearIndependent_iff.mp hi t hsum i
 have hp:p i=0:=transcendental_iff_injective.mp ht (by rw[←hval,hu,map_zero,map_zero])
 have hj:=congrArg (fun w:E[X]=>w.coeff j.val) hp
 simpa[p,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using hj
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
def Stretch(Q:Submodule E Φ)(f:Φ[X])(r:ℕ):Prop:=
 ∃(ι:Type) (_inst:Fintype ι) (P:ι→Φ[X]),Fintype.card ι=r ∧
  FreeOver E f P∧ ∀i,Within Q (P i)
theorem Stretch.bound[Module.Finite E Q](hs:Stretch Q f r):
  finrank E (leader Q f)+r≤finrank E Q:=by
 obtain⟨ι,hι,P,hc,hp,hq⟩:=hs
 obtain⟨G,hg,hG,hd⟩:=free_lift (Q:=Q) f
 have hu:∀i,Within Q (Sum.elim P G i):=by
  rintro (i|i)
  · exact hq i
  exact hG i
 have hw:=free_bound (free_pair hp hg hd) hu
 rwa[Fintype.card_sum,Fintype.card_fin,hc,add_comm] at hw
theorem stretchPow{z:Φ}(hz:z≠0)(hf:f≠0)(hB:Within (face φ d d) (f*C z))
  (hS:Stretch (face φ a w) f r)(m:ℕ):
  Stretch (face φ (d*m+a) (d*m+w)) (f^m) (m*r):=by
 induction m with
 | zero=>
  refine⟨Fin 0,inferInstance,fun _=>0,by simp,?_,?_⟩
  · intro N c h i;exact Fin.elim0 i
  intro i;exact Fin.elim0 i
 | succ m ih=>
  obtain⟨ι,hι,P,hc,hp,hq⟩:=hS
  obtain⟨κ,hκ,G,hn,hg,hv⟩:=ih
  refine⟨ι ⊕ κ,inferInstance,_,?_,free_step hz hf hp hg,?_⟩
  · rw[Fintype.card_sum,hc,hn,Nat.succ_mul,add_comm]
  rintro (i|i)
  · intro j
    exact face_mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (hq i j)
  · change Within (face φ (d*(m+1)+a) (d*(m+1)+w)) ((f*C z)*G i)
    rw[Nat.mul_succ,Nat.add_comm (d*m),Nat.add_assoc,Nat.add_assoc]
    exact hB.mult (hv i) face_mult
open Plane.BM18
theorem stretchRoot[Fact (Irreducible f)]{v:Fin r→Φ}
  (ht:Transcendental E (AdjoinRoot.root f))
  (hi:LinearIndependent (RootBase E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i)))
  (hv:∀i,v i∈face φ a w):Stretch (face φ a w) f r:=by
 refine⟨Fin r,inferInstance,_,Fintype.card_fin r,free_root ht hi,?_⟩
 intro i n
 rw[coeff_C]
 split
 · exact hv _
 exact Submodule.zero_mem _
end Aster71.Banner.Brunn18
end
end
section
/-! Exact leading terms for four-variable degree and weight boxes modulo one relation. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Contact Layers Biv
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
local notation "A₄" => MvPolynomial (Fin 4) E
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{x:Fin 4→E}
 {S T U:Submodule E Φ}
variable{a b u w A W m n r:ℕ}
def volume(b u A W:ℕ):=18*u*A*W^2+6*b*W^3-11*u*W^3
def slope(b u A W a w:ℕ):=
 6*u*W^2*a+(12*u*A*W+6*b*W^2-11*u*W^2)*w
def size(φ:A₄ →ₐ[E] Φ)(a w:ℕ):=finrank E (tailView φ a w (w+1))
theorem strip_size(a w r:ℕ)(hr:w<r):(strip a w r).card=sizeBox a w:=by
 unfold strip sizeBox
 rw[filter_eq_self.mpr]
 intro x hx
 have hh:=(entry.mp hx).2.1
 rw[ord_eq] at hh
 rw[tail_eq]
 omega
theorem size_add(hp:principal φ H)(hn:H≠0)
  (hb:H.totalDegree≤a)(hu:idx H≤w):
  size φ a w+sizeBox (a-H.totalDegree) (w-idx H)=sizeBox a w:=by
 have hw:=width_bound H
 have he:=tail_rank_sum hp hn hb hu (w+1)
 rwa[strip_size _ _ _ (by omega),strip_size _ _ _ (by omega)] at he
private theorem fast3(n:ℕ):
  6*chooseFast 3 n=(n+1)*(n+2)*(n+3):=by
 have he:=Nat.descFactorial_eq_factorial_mul_choose (n+3) 3
 have hh:=rise_fast 3 n
 unfold rise at hh
 rw[show chooseFast 3 n=(n+3).choose 3 from by exact_mod_cast hh,
  ←show Nat.factorial 3=6 by decide,←he]
 rw[Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
  Nat.descFactorial_zero,show n+3-2=n+1 by omega,show n+3-1=n+2 by omega,Nat.sub_zero]
 ring
private theorem fast4(n:ℕ):
  24*chooseFast 4 n=(n+1)*(n+2)*(n+3)*(n+4):=by
 have he:=Nat.descFactorial_eq_factorial_mul_choose (n+4) 4
 have hh:=rise_fast 4 n
 unfold rise at hh
 rw[show chooseFast 4 n=(n+4).choose 4 from by exact_mod_cast hh,
  ←show Nat.factorial 4=24 by decide,←he]
 rw[Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
  Nat.descFactorial_succ,Nat.descFactorial_zero,show n+4-3=n+1 by omega,
  show n+4-2=n+2 by omega,show n+4-1=n+3 by omega,Nat.sub_zero]
 ring
def main0(w:ℕ):=24*w^3+252*w^2+792*w
def main1(w:ℕ):=11*w^4+118*w^3+384*w^2
private theorem basis3(q r s t:ℕ):
  unsigned (shortTune 3 [(r,0),(s,0),(t,0)] (q+4)) =
  chooseFast 3 (q+4)*r+(chooseFast 3 (q+3)*s+chooseFast 3 (q+2)*t):=by
 rw[shortTune_eq]
 simp only[tune,show q+4-1=q+3 by omega,show q+3-1=q+2 by omega,
  ite_eq_right (show q+4≠0 by omega),ite_eq_right (show q+3≠0 by omega),
  ite_eq_right (show q+2≠0 by omega),quiet,unsigned,blend,amplify,add_zero,mul_zero,Nat.sub_zero]
private theorem basis4(q r s t u:ℕ):
  unsigned (shortTune 4 [(r,0),(s,0),(t,0),(u,0)] (q+4)) =
  chooseFast 4 (q+4)*r+(chooseFast 4 (q+3)*s+(chooseFast 4 (q+2)*t+chooseFast 4 (q+1)*u)):=by
 rw[shortTune_eq]
 simp only[tune,show q+4-1=q+3 by omega,show q+3-1=q+2 by omega,show q+2-1=q+1 by omega,
  ite_eq_right (show q+4≠0 by omega),ite_eq_right (show q+3≠0 by omega),
  ite_eq_right (show q+2≠0 by omega),ite_eq_right (show q+1≠0 by omega),
  quiet,unsigned,blend,amplify,add_zero,mul_zero,Nat.sub_zero]
private theorem row0(q:ℕ):
  864*momentN 0 (6*(q+4)+0)=main0 (6*(q+4)+0)+864 ∧
  864*momentN 1 (6*(q+4)+0)+27=main1 (6*(q+4)+0)+432*(6*(q+4)+0)+27:=by
 have hd:(6*(q+4)+0)/6=q+4:=by omega
 have hm:(6*(q+4)+0)%6=0:=by omega
 constructor
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main0
   linear_combination (norm:=ring) 144*fast3 (q+4)+2736*fast3 (q+3)+2304*fast3 (q+2)
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main1
   linear_combination (norm:=ring) 0*fast4 (q+4)+2340*fast4 (q+3)+8820*fast4 (q+2)+3096*fast4 (q+1)
private theorem row1(q:ℕ):
  864*momentN 0 (6*(q+4)+1)=main0 (6*(q+4)+1)+660 ∧
  864*momentN 1 (6*(q+4)+1)+27=main1 (6*(q+4)+1)+346*(6*(q+4)+1)+32:=by
 have hd:(6*(q+4)+1)/6=q+4:=by omega
 have hm:(6*(q+4)+1)%6=1:=by omega
 constructor
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main0
   linear_combination (norm:=ring) 288*fast3 (q+4)+3312*fast3 (q+3)+1584*fast3 (q+2)
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main1
   linear_combination (norm:=ring) 36*fast4 (q+4)+3492*fast4 (q+3)+8784*fast4 (q+2)+1944*fast4 (q+1)
private theorem row2(q:ℕ):
  864*momentN 0 (6*(q+4)+2)=main0 (6*(q+4)+2)+672 ∧
  864*momentN 1 (6*(q+4)+2)+27=main1 (6*(q+4)+2)+368*(6*(q+4)+2)+91:=by
 have hd:(6*(q+4)+2)/6=q+4:=by omega
 have hm:(6*(q+4)+2)%6=2:=by omega
 constructor
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main0
   linear_combination (norm:=ring) 576*fast3 (q+4)+3600*fast3 (q+3)+1008*fast3 (q+2)
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main1
   linear_combination (norm:=ring) 144*fast4 (q+4)+4824*fast4 (q+3)+8172*fast4 (q+2)+1116*fast4 (q+1)
private theorem row3(q:ℕ):
  864*momentN 0 (6*(q+4)+3)=main0 (6*(q+4)+3)+756 ∧
  864*momentN 1 (6*(q+4)+3)+27=main1 (6*(q+4)+3)+378*(6*(q+4)+3)+0:=by
 have hd:(6*(q+4)+3)/6=q+4:=by omega
 have hm:(6*(q+4)+3)%6=3:=by omega
 constructor
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main0
   linear_combination (norm:=ring) 1008*fast3 (q+4)+3600*fast3 (q+3)+576*fast3 (q+2)
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main1
   linear_combination (norm:=ring) 360*fast4 (q+4)+6228*fast4 (q+3)+7092*fast4 (q+2)+576*fast4 (q+1)
private theorem row4(q:ℕ):
  864*momentN 0 (6*(q+4)+4)=main0 (6*(q+4)+4)+768 ∧
  864*momentN 1 (6*(q+4)+4)+27=main1 (6*(q+4)+4)+400*(6*(q+4)+4)+59:=by
 have hd:(6*(q+4)+4)/6=q+4:=by omega
 have hm:(6*(q+4)+4)%6=4:=by omega
 constructor
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main0
   linear_combination (norm:=ring) 1584*fast3 (q+4)+3312*fast3 (q+3)+288*fast3 (q+2)
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main1
   linear_combination (norm:=ring) 756*fast4 (q+4)+7488*fast4 (q+3)+5760*fast4 (q+2)+252*fast4 (q+1)
private theorem row5(q:ℕ):
  864*momentN 0 (6*(q+4)+5)=main0 (6*(q+4)+5)+564 ∧
  864*momentN 1 (6*(q+4)+5)+27=main1 (6*(q+4)+5)+314*(6*(q+4)+5)+64:=by
 have hd:(6*(q+4)+5)/6=q+4:=by omega
 have hm:(6*(q+4)+5)%6=5:=by omega
 constructor
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main0
   linear_combination (norm:=ring) 2304*fast3 (q+4)+2736*fast3 (q+3)+144*fast3 (q+2)
 · rw[momentN,hd,hm]
   simp only[powerTable,toneAt,Nat.reduceAdd,basis3,basis4]
   unfold main1
   linear_combination (norm:=ring) 1368*fast4 (q+4)+8496*fast4 (q+3)+4284*fast4 (q+2)+108*fast4 (q+1)
private theorem moment_bounds(hw:24≤w):
  main0 w≤864*momentN 0 w∧864*momentN 0 w≤ main0 w+864 ∧
  main1 w≤864*momentN 1 w+27∧864*momentN 1 w≤main1 w+432*w+100:=by
 obtain⟨q,r,hr,rfl⟩:∃q r:ℕ,r<6∧w=6*(q+4)+r:=
  ⟨w/6-4,w%6,by omega,by omega⟩
 interval_cases r
 · have h:=row0 q
   omega
 · have h:=row1 q
   omega
 · have h:=row2 q
   omega
 · have h:=row3 q
   omega
 · have h:=row4 q
   omega
 · have h:=row5 q
   omega
def whole(a w:ℤ):ℤ:=
 (a+1)*(24*w^3+252*w^2+792*w)-(11*w^4+118*w^3+384*w^2)
theorem box_approx(ha:w≤a)(hw:24≤w):
  |864*(sizeBox a w:ℤ)-whole a w| ≤ 1000*((a:ℤ)+1):=by
 have he:sizeBox a w+momentN 1 w=(a+1)*momentN 0 w:=by
  rw[size_sheet,←moment_eq (by decide),←moment_eq (by decide),mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x hx=> ?_
  have:=(prefix_le hx).trans ha
  rw[pow_one,pow_zero,mul_one]
  omega
 obtain⟨h₀,h₁,h₂,h₃⟩:=moment_bounds hw
 have h4:=Nat.mul_le_mul_left (a+1) h₀
 have h5:=Nat.mul_le_mul_left (a+1) h₁
 rw[Nat.mul_left_comm (a+1) 864,←he,Nat.mul_add] at h4 h5
 rw[Nat.mul_add (a+1) (main0 w)] at h5
 have h6:whole a w=((a:ℤ)+1)*main0 w-main1 w:=by simp[whole,main0,main1]
 rw[h6,abs_le]
 rw[←Nat.cast_one (R:=ℤ), ←Nat.cast_add, ←Nat.cast_mul]
 omega
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Contact Layers Biv
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
local notation "A₄" => MvPolynomial (Fin 4) E
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{x:Fin 4→E}
 {S T U:Submodule E Φ}
variable{a b u w A W m n r:ℕ}
private def lin(A W a w:ℤ):ℤ:=
 6*A*(24*w^3+252*w^2+792*w)+6*W*((a+1)*(72*w^2+504*w+792)-44*w^3-354*w^2-768*w)
private def quad(A W a w:ℤ):ℤ:=
 36*A*W*(72*w^2+504*w+792)+36*W^2*((a+1)*(72*w+252)-66*w^2-354*w-384)
private def cub(A W a w:ℤ):ℤ:=
 216*A*W^2*(72*w+252)+216*W^3*(24*(a+1)-44*w-118)
private def baseQuad(b u A W:ℤ):ℤ:=quad A W 0 0-quad A W (-b) (-u)
private theorem expand(A W a w n:ℤ):
  whole (6*A*n+a) (6*W*n+w) =
   1296*W^3*(24*A-11*W)*n^4+cub A W a w*n^3+quad A W a w*n^2 +
    lin A W a w*n+whole a w:=by
 unfold whole cub quad lin
 ring
theorem volume_z(b u:ℕ)(hA:W≤A):
  (volume b u A W:ℤ)=18*(u:ℤ)*A*W^2+6*b*W^3-11*u*W^3:=by
 have hc:11*u*W^3≤18*u*A*W^2+6*b*W^3:=by
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw[show 11*u*W^3=11*u*W*W^2 by ring]
  gcongr
  all_goals omega
 unfold volume
 rw[Nat.cast_sub hc]
 push_cast
 rfl
theorem slope_z(b u a w:ℕ)(hA:W≤A):
  (slope b u A W a w:ℤ) =
   6*(u:ℤ)*W^2*a+(12*u*A*W+6*b*W^2-11*u*W^2)*w:=by
 have hc:11*u*W^2≤12*u*A*W+6*b*W^2:=by
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw[show 11*u*W^2=11*u*W*W by ring]
  gcongr
  all_goals omega
 unfold slope
 push_cast [Nat.cast_sub hc]
 rfl
private theorem expand_difference(a b u w n:ℕ)(hA:W≤A):
  whole (6*(A:ℤ)*n+a) (6*W*n+w)-whole (6*A*n+a-b) (6*W*n+w-u) =
   864*volume b u A W*n^3 +
   (baseQuad b u A W+432*slope b u A W a w)*n^2 +
   (lin A W a w-lin A W (a-b) (w-u))*n+(whole a w-whole (a-b) (w-u)):=by
 rw[add_sub_assoc (6*(A:ℤ)*n) a b,add_sub_assoc (6*(W:ℤ)*n) w u,
  expand,expand,volume_z _ _ hA,slope_z _ _ _ _ hA]
 have h1:cub A W a w-cub A W (a-b) (w-u) =
   864*(18*(u:ℤ)*A*W^2+6*b*W^3-11*u*W^3):=by
  unfold cub
  ring
 have h2:quad A W a w-quad A W (a-b) (w-u) =
   baseQuad b u A W+432*(6*(u:ℤ)*W^2*a+(12*u*A*W+6*b*W^2-11*u*W^2)*w):=by
  unfold baseQuad quad
  ring
 rw[←h1,←h2]
 ring
private theorem discrepancy(hp:principal φ H)(hn:H≠0)(a w:ℕ)
  (ha:w+H.totalDegree≤a)(hw:24+idx H≤w):
  |864*(size φ a w:ℤ)-(whole a w-whole ((a:ℤ)-H.totalDegree) ((w:ℤ)-idx H))| ≤
   2000*((a:ℤ)+1):=by
 have h0:=abs_le.mp (box_approx (a:=a) (w:=w) (by omega) (by omega))
 have h1:=abs_le.mp (box_approx (a:=a-H.totalDegree) (w:=w-idx H) (by omega) (by omega))
 rw[Nat.cast_sub (show H.totalDegree≤a by omega),Nat.cast_sub (show idx H≤w by omega)] at h1
 have h2:=size_add hp hn (show H.totalDegree≤a by omega) (show idx H≤w by omega)
 rw[abs_le]
 omega
private theorem main_bound(hp:principal φ H)(hn:H≠0)(a w:ℕ)
  (hW:0<W)(hA:W<A)(hN:24+idx H+w+H.totalDegree≤n):
  |864*(size φ (6*A*n+a) (6*W*n+w):ℤ)
   - 864*volume H.totalDegree (idx H) A W*n^3
   - (baseQuad H.totalDegree (idx H) A W+432*slope H.totalDegree (idx H) A W a w)*n^2
   - (lin A W a w-lin A W (a-H.totalDegree) (w-idx H))*n
   - (whole a w-whole (a-H.totalDegree) (w-idx H))| ≤
    2000*(6*(A:ℤ)*n+a+1):=by
 have hw:n≤W*n:=Nat.le_mul_of_pos_left _ hW
 have ha:W*n+n≤A*n:=by
  rw[←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hA
 have h:=discrepancy hp hn (6*A*n+a) (6*W*n+w)
  (by simp only[mul_assoc];omega) (by simp only[mul_assoc];omega)
 push_cast at h
 rw[expand_difference _ _ _ _ _ hA.le] at h
 rwa[sub_add_eq_sub_sub,sub_add_eq_sub_sub,sub_add_eq_sub_sub] at h
private theorem linear_error(F:ℕ→ℤ)(N:ℕ)(d e z y:ℤ)
  (h:∀n,N≤n→ |F n-z*n-y| ≤ d*n+e):
  ∃C:ℕ, ∀n:ℕ, |F n| ≤ (C:ℤ)*(n+1):=by
 let c:= |d|+|e|+|z|+|y|
 have hc:0≤c:=by unfold c;positivity
 have hi (n:ℕ) (hn:N≤n): |F n| ≤ c*(n+1):=by
  calc
   |F n| = |(F n-z*n-y)+z*n+y| := by congr 1;ring
   _≤ |F n-z*n-y| + |z*n| + |y| := by
    apply(abs_add_le ..).trans
    gcongr
    exact abs_add_le ..
   _≤d*n+e + |z| *n+|y| := by
    rw[abs_mul,abs_of_nonneg (Int.natCast_nonneg n)]
    gcongr
    exact h n hn
   _=(d+|z|)*n+(e+|y|):=by ring
   _≤c*n+c:=by
    have h₁:d+|z| ≤ c:=by unfold c;linarith only[le_abs_self d,abs_nonneg e,abs_nonneg y]
    have h₂:e+|y| ≤ c:=by unfold c;linarith only[le_abs_self e,abs_nonneg d,abs_nonneg z]
    gcongr
   _=c*(n+1):=by ring
 let low:=(range N).sup (fun i=>(F i).natAbs)
 refine⟨c.natAbs+low,fun n=> ?_⟩
 by_cases hn:N≤n
 · exact(hi n hn).trans <| mul_le_mul_of_nonneg_right (by omega) (by omega)
 · have hh:(F n).natAbs≤low:=Finset.le_sup (f:=fun i=>(F i).natAbs)
     (mem_range.mpr (show n<N by omega))
   exact(show |F n| ≤ (↑(c.natAbs+low):ℤ) by rw[←Int.natCast_natAbs];omega).trans <|
    le_mul_of_one_le_right (by positivity) (by omega)
private theorem uniform_error(hp:principal φ H)(hn:H≠0)(a w:ℕ)
  (hW:0<W)(hA:W<A):
  ∃C:ℕ, ∀n:ℕ, |864*(size φ (6*A*n+a) (6*W*n+w):ℤ)
   - 864*volume H.totalDegree (idx H) A W*n^3
   - (baseQuad H.totalDegree (idx H) A W+432*slope H.totalDegree (idx H) A W a w)*n^2| ≤
    (C:ℤ)*(n+1):=by
 apply linear_error _ (24+idx H+w+H.totalDegree) (12000*A) (2000*((a:ℤ)+1))
  (lin A W a w-lin A W (a-H.totalDegree) (w-idx H))
  (whole a w-whole (a-H.totalDegree) (w-idx H))
 intro n hN
 exact(main_bound hp hn a w hW hA hN).trans_eq (by ring)
private theorem compare_error(v s t r c d n:ℕ)(q:ℤ)
  (hs: |864*(s:ℤ)-864*v*n^3-q*n^2| ≤ (c:ℤ)*(n+1))
  (ht: |864*(t:ℤ)-864*v*n^3-(q+432*r)*n^2| ≤ (d:ℤ)*(n+1)):
  v*n^3≤ s+(c+d+q.natAbs)*(n+1)^2 ∧
  2*t≤2*s+r*n^2+(c+d+q.natAbs)*(n+1):=by
 let m:=c+d+q.natAbs
 have h₁:=(abs_le.mp hs).1
 have h₂:=(abs_le.mp ht).2
 constructor
 · have h₃: -q*(n:ℤ)^2≤q.natAbs*(n:ℤ)^2:=by
    apply mul_le_mul_of_nonneg_right (by omega) (by positivity)
   have h₄:(c:ℤ)*(n+1)+q.natAbs*(n:ℤ)^2≤864*(m:ℤ)*(n+1)^2:=by
    calc
     _≤(c:ℤ)*((n:ℤ)+1)^2+q.natAbs*((n:ℤ)+1)^2:=by
      have hn:(n:ℤ)+1≤((n:ℤ)+1)^2:=by nlinarith
      gcongr
      all_goals omega
     _=((c:ℤ)+q.natAbs)*((n:ℤ)+1)^2:=by ring
     _≤_:=mul_le_mul_of_nonneg_right (by unfold m;omega) (by positivity)
   have he:(v:ℤ)*n^3≤ s+(m:ℤ)*(n+1)^2:=by
    linarith only[h₁,h₃,h₄]
   exact_mod_cast he
 · have h₃:((c:ℤ)+d)*(n+1)≤432*(m:ℤ)*(n+1):=by
    apply mul_le_mul_of_nonneg_right (by unfold m;omega) (by positivity)
   have he:2*(t:ℤ)≤2*s+(r:ℤ)*n^2+(m:ℤ)*(n+1):=by
    linarith only[h₁,h₂,h₃]
   exact_mod_cast he
/-- The cubic term of the rank and the quadratic term of its translated difference. -/
theorem growth(hp:principal φ H)(hn:H≠0)(A W a w:ℕ)(hW:0<W)(hA:W<A):
  ∃C:ℕ, ∀n:ℕ,
   volume H.totalDegree (idx H) A W*n^3≤ size φ (6*A*n) (6*W*n)+C*(n+1)^2 ∧
   2*size φ (6*A*n+a) (6*W*n+w)≤2*size φ (6*A*n) (6*W*n) +
    slope H.totalDegree (idx H) A W a w*n^2+C*(n+1):=by
 obtain⟨c,hc⟩:=uniform_error hp hn 0 0 hW hA
 obtain⟨d,hd⟩:=uniform_error hp hn a w hW hA
 have hz:slope H.totalDegree (idx H) A W 0 0=0:=by simp[slope]
 simp only[Nat.add_zero,hz,Nat.cast_zero,mul_zero,add_zero] at hc
 exact⟨c+d+(baseQuad H.totalDegree (idx H) A W).natAbs,
  fun n=>compare_error _ _ _ _ c d n _ (hc n) (hd n)⟩
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Banner.Brunn18
theorem cubic_estimate{X₀ Y₀ n C D T V z:ℕ}(hn:0<n)
  (hX:X₀*n^3≤T+C*n^2)(hY:V≤Y₀*n^2+D*n)(hz:z*T^2≤V^3):
  (z*X₀^2)*n^6≤(Y₀^3)*n^6+(z*(2*X₀*C)+3*Y₀^2*D+3*Y₀*D^2+D^3)*n^5:=by
 have ht:X₀^2*n^6≤T^2+2*X₀*C*n^5:=by
  by_cases hx:X₀*n^3≤T
  · exact(show X₀^2*n^6≤T^2 from by
     convert Nat.pow_le_pow_left hx 2 using 1;ring).trans (Nat.le_add_right _ _)
  have h₁:=Nat.mul_le_mul_right (X₀*n^3+T) hX
  have h₂:=Nat.mul_le_mul_left (C*n^2) (show X₀*n^3+T≤2*(X₀*n^3) by omega)
  nlinarith only[h₁,h₂]
 have hv:V^3≤Y₀^3*n^6+(3*Y₀^2*D+3*Y₀*D^2+D^3)*n^5:=by
  have hu:=Nat.pow_le_pow_left hY 3
  have h₁:=Nat.mul_le_mul_left (3*Y₀*D^2) (Nat.pow_le_pow_right hn (by decide:4≤5))
  have h₂:=Nat.mul_le_mul_left (D^3) (Nat.pow_le_pow_right hn (by decide:3≤5))
  nlinarith only[hu,h₁,h₂]
 nlinarith only[hz,Nat.mul_le_mul_left z ht,hv]
theorem cubic_limit{X₀ Y₀ C D z:ℕ}
  (h:∀n:ℕ,0<n→ ∃T V:ℕ,
   X₀*n^3≤T+C*n^2∧V≤Y₀*n^2+D*n∧z*T^2≤V^3):
  z*X₀^2≤Y₀^3:=by
 let L:=z*(2*X₀*C)+3*Y₀^2*D+3*Y₀*D^2+D^3
 let n:=L+1
 have hn:0<n:=Nat.succ_pos _
 obtain⟨T,V,ht,hv,hh⟩:=h n hn
 have h₀:z*X₀^2*n^6≤Y₀^3*n^6+L*n^5:=cubic_estimate hn ht hv hh
 by_contra! hs
 have h₁:=(Nat.mul_le_mul_right (n^6) (show Y₀^3+1≤z*X₀^2 by omega)).trans h₀
 have h₂:=Nat.mul_lt_mul_of_pos_right (show L<n from Nat.lt_succ_self _) (pow_pos hn 5)
 nlinarith only[h₁,h₂]
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Banner.Brunn18
theorem scale_input{T X₀ C n c:ℕ}(hn:0<n)
  (h:X₀*(n+c)^3≤T+C*(n+c+1)^2):
  X₀*n^3≤T+C*(c+2)^2*n^2:=by
 have hc:n+c+1≤(c+2)*n:=by nlinarith
 refine(Nat.mul_le_mul_left X₀ (Nat.pow_le_pow_left (Nat.le_add_right n c) 3)).trans (h.trans ?_)
 rw[Nat.mul_assoc C,←mul_pow]
 exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)) _
theorem scale_output{Y₀ J U R T C D n c r m:ℕ}(hn:0<n)
  (hY:2*U≤2*T+Y₀*(n+c)^2+C*(n+c+1))
  (hJ:J*n^2≤2*r+D*(n+1))(hR:R+m*r≤U):
  2*(R-T)≤(Y₀-m*J)*n^2+(Y₀*(2*c+c^2)+C*(c+2)+m*D*2)*n:=by
 have hc:n+c+1≤(c+2)*n:=by nlinarith
 have hw:(n+c)^2≤n^2+(2*c+c^2)*n:=by nlinarith [Nat.mul_le_mul_left (c^2) hn]
 have hc':n+1≤2*n:=by omega
 have hm:Y₀≤Y₀-m*J+m*J:=by omega
 by_cases h:R≤T
 · simp[Nat.sub_eq_zero_of_le h]
 rw[Nat.mul_sub,Nat.sub_le_iff_le_add]
 nlinarith only[hY,Nat.mul_le_mul_left m hJ,hR,Nat.mul_le_mul_left C hc,
  Nat.mul_le_mul_left Y₀ hw,Nat.mul_le_mul_left (m*D) hc',Nat.mul_le_mul_right (n^2) hm]
theorem scale_join{X₀ Y₀ U R T J C D m n c r z:ℕ}(hn:0<n)
  (hx:X₀*(n+c)^3≤T+C*(n+c+1)^2)
  (hy:2*U≤2*T+Y₀*(n+c)^2+C*(n+c+1))
  (hj:J*n^2≤2*r+D*(n+1))(hr:R+m*r≤U)
  (hz:27*z*T^2≤(R-T)^3):
  ∃P V:ℕ,X₀*n^3≤P+C*(c+2)^2*n^2 ∧
   V≤(Y₀-m*J)*n^2+(Y₀*(2*c+c^2)+C*(c+2)+m*D*2)*n∧216*z*P^2≤V^3:=
 ⟨T,2*(R-T),scale_input hn hx,scale_output hn hy hj hr,by
  rw[mul_pow];nlinarith only[hz]⟩
end Aster71.Banner.Brunn18
end
end
section
/-! A three-dimensional product-rank inequality at a smooth chart point. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Layers BM
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
local notation "A₄" => MvPolynomial (Fin 4) E
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{x:Fin 4→E}
 {S T U:Submodule E Φ}
/-- Pull a finite space of regular functions back into the coordinate ring. -/
theorem pull{V:Type} [AddCommGroup V][Module E V](ι:V →ₗ[E] Φ)
  (hi:Function.Injective ι)(W:Submodule E Φ)[Module.Finite E W]
  (hW:∀w∈W, ∃z,ι z=w):
  Module.Finite E (W.comap ι)∧finrank E (W.comap ι)=finrank E W:=by
 let f:(W.comap ι) →ₗ[E] W:=
  (ι.domRestrict (W.comap ι)).codRestrict W fun z=>z.property
 have hf:Function.Bijective f:=by
  constructor
  · exact fun x y h=>Subtype.ext (hi (congrArg Subtype.val h))
  · intro w
    obtain⟨z,hz⟩:=hW w w.property
    exact⟨⟨z,show ι z∈W from hz.symm ▸ w.property⟩,Subtype.ext hz⟩
 exact⟨Module.Finite.of_injective f hf.1,(LinearEquiv.ofBijective f hf).finrank_eq⟩
theorem three(hp:principal φ H)(hx:eval x H=0)(hs:eval x (pderiv 3 H)≠0)
  [Module.Finite E S][Module.Finite E T][Module.Finite E U]
  (hS:S≠⊥)(hT:T≠⊥)
  (hSr:∀f∈S,∃p,φ p=f)(hTr:∀f∈T,∃p,φ p=f)(hUr:∀f∈U,∃p,φ p=f)
  (hm:∀f∈S,∀g∈T,∀p,p.totalDegree≤3→idx p≤3→f*g*φ p∈U):
  27*finrank E S*(finrank E T)^2≤(finrank E U-finrank E T)^3:=by
 let P:=Ideal.span {H}
 have hz (p:A₄):φ p=0↔p∈P:=(hp p).trans Ideal.mem_span_singleton.symm
 have hprime:Prime H:=by
  rw[←Ideal.span_singleton_prime (show H≠0 by intro h;simp[h] at hs)]
  have he:P=RingHom.ker φ.toRingHom:=by ext p;exact(hz p).symm
  change P.IsPrime
  rw[he]
  exact RingHom.ker_isPrime _
 let q:=Ideal.Quotient.liftₐ P φ fun p h=>(hz p).mpr h
 have hq:Function.Injective q:=by
  refine(injective_iff_map_eq_zero q).mpr ?_
  intro z
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective z
  exact fun h=>Ideal.Quotient.eq_zero_iff_mem.mpr ((hz p).mp h)
 have hs' (W:Submodule E Φ) [Module.Finite E W] (hr:∀f∈W,∃p,φ p=f):
   Module.Finite E (W.comap q.toLinearMap) ∧
    finrank E (W.comap q.toLinearMap)=finrank E W:=by
  apply pull _ hq
  intro f hf
  obtain⟨p,rfl⟩:=hr _ hf
  exact⟨Ideal.Quotient.mk P p,rfl⟩
 obtain⟨h₁,e₁⟩:=hs' S hSr
 obtain⟨h₂,e₂⟩:=hs' T hTr
 obtain⟨h₃,e₃⟩:=hs' U hUr
 have ht (W:Submodule E Φ) [Module.Finite E W] (hw:W≠⊥):0<finrank E W:=
  Nat.pos_of_ne_zero fun he=>hw (Submodule.finrank_eq_zero.mp he)
 have hB:=(marked hprime hx hs).product (D:=U.comap q.toLinearMap)
  (show 0<finrank E (T.comap q.toLinearMap) by rw[e₂];exact ht T hT)
  (show 0<finrank E (S.comap q.toLinearMap) by rw[e₁];exact ht S hS)
 have hF:∀u∈T.comap q.toLinearMap,∀v∈S.comap q.toLinearMap,∀a:Grid,
   Cube 3 2 a→u*v*boxTerm P x a∈U.comap q.toLinearMap:=by
  intro u hu v hv a ha
  have hp':=flat_mem.mp (flat_standard.cube x ha)
  change q (u*v*boxTerm P x a)∈U
  rw[map_mul,map_mul,mul_comm (q u)]
  exact hm _ hv _ hu _ hp'.1 hp'.2
 specialize hB hF
 rw[e₁,e₂,e₃] at hB
 have hr:finrank E T≤finrank E U:=by
  by_contra! hh
  have hneg:((finrank E U:ℚ)-finrank E T)^3<0:=by
   have hw:=sub_neg.mpr (show(finrank E U:ℚ)<finrank E T from by exact_mod_cast hh)
   rw[pow_succ]
   exact mul_neg_of_pos_of_neg (sq_pos_of_neg hw) hw
  exact hneg.not_ge (le_trans (by positivity) hB)
 rw[←Nat.cast_sub hr,mul_right_comm] at hB
 exact_mod_cast hB
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
theorem denom(hφ:Fractions φ.toRingHom)(f:Φ[X])(s:Finset ℕ):
  ∃z:Φ,z≠0∧ ∃d:ℕ,z∈face φ d d∧ ∀i∈s,f.coeff i*z∈face φ d d:=by
 induction s using Finset.induction_on with
 | empty=>exact⟨1,one_ne_zero,0,by simpa only[map_one] using (boxed (φ:=φ) (H:=1) (a:=0) (w:=0) (by simp) (by simp[idx,MvPolynomial.weightedTotalDegree])),by simp⟩
 | @insert k s hk ih=>
  obtain⟨z,hz,d,hzd,hd⟩:=ih
  obtain⟨P,R,hR,hP⟩:=hφ (f.coeff k)
  change φ R≠0 at hR
  change φ P=f.coeff k*φ R at hP
  let c:=P.totalDegree+R.totalDegree+idx P+idx R
  have hs:φ R∈face φ c c:=boxed (by unfold c;omega) (by unfold c;omega)
  have ht:φ P∈face φ c c:=boxed (by unfold c;omega) (by unfold c;omega)
  refine⟨z*φ R,mul_ne_zero hz hR,d+c,face_mult _ hzd _ hs,?_⟩
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · rw[mul_left_comm,←hP];exact face_mult _ hzd _ ht
  rw[←mul_assoc]
  exact face_mult _ (hd i hi) _ hs
theorem payDenom(hφ:Fractions φ.toRingHom)(f:Φ[X]):
  ∃z:Φ,z≠0∧ ∃d:ℕ,Within (face φ d d) (f*C z):=by
 obtain⟨z,hz,d,_,h⟩:=denom hφ f f.support
 refine⟨z,hz,d,?_⟩
 intro n
 rw[coeff_mul_C]
 by_cases hn:n∈f.support
 · exact h n hn
 simp[notMem_support_iff.mp hn]
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
theorem leader_narrow[Module.Finite E Q][Module.Finite E V](hf:k<f.natDegree)
  (hl:∀P∈V,Polynomial.natDegree P≤l)
  (hd:∀P∈V,f∣P)
  (hQ:∀P:Φ[X],P∈V→ ∀n,P.coeff n∈Q):
  finrank E V≤(l-k)*finrank E (leader Q f):=by
 let W:=leader Q f
 have hw:W≤Q:=leader_le
 obtain⟨S,hs⟩:=W.exists_isCompl
 let U:=S⊓Q
 have huv:U≤Q:=inf_le_right
 have hu:Disjoint W U:=hs.disjoint.mono_right inf_le_left
 have hsup:W⊔U=Q:=by
  unfold U
  rw[←sup_inf_assoc_of_le _ hw,hs.sup_eq_top,top_inf_eq]
 letI:Module.Finite E W:=Submodule.finiteDimensional_of_le hw
 letI:Module.Finite E U:=Submodule.finiteDimensional_of_le huv
 have he:=Submodule.finrank_sup_add_finrank_inf_eq W U
 rw[hsup,hu.eq_bot,finrank_bot,add_zero] at he
 have h:=Divisor18.bound huv f hf (fun P hp=>separate hu P hp huv) hl hd hQ
 rwa[he,Nat.add_sub_cancel] at h
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
variable{x:Fin 4→E}{A W j n c:ℕ}
abbrev rows(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ) (f:Φ[X]) (a w:ℕ):=
 finrank E (leader (face φ a w) f)
instance finite_leader [Module.Finite E Q]:Module.Finite E (leader Q f):=
 Submodule.finiteDimensional_of_le leader_le
theorem rows_mul(hp:principal φ H)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0):
  27*rows φ f a w*size φ b u^2 ≤
   (rows φ f (b+(a+3)) (u+(w+3))-size φ b u)^3:=by
 by_cases hz:leader (face φ a w) f= ⊥
 · have hzero:rows φ f a w=0:=by unfold rows;rw[hz,finrank_bot]
   rw[hzero,mul_zero,zero_mul]
   exact Nat.zero_le _
 apply three hp hx hs hz face_ne
 · intro y hy
   obtain⟨P,h,_⟩:=open_face (leader_le hy)
   exact⟨P,h⟩
 · intro y hy
   obtain⟨P,h,_⟩:=open_face hy
   exact⟨P,h⟩
 · intro y hy
   obtain⟨P,h,_⟩:=open_face (leader_le hy)
   exact⟨P,h⟩
 intro y hy z hz' P hd hw
 have h₁:=leader_product face_mult hy hz'
 have h₂:=leader_product face_mult h₁ (boxed (φ:=φ) hd hw)
 rwa[Nat.add_comm a b,Nat.add_assoc,Nat.add_comm w u,Nat.add_assoc u] at h₂
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane.BM18
variable{x:Fin 4→E}{A W j n c:ℕ}
theorem Stretch.mono(hq:Q≤U)(hs:Stretch Q f r):Stretch U f r:=by
 obtain⟨ι,hι,P,hc,hp,hv⟩:=hs
 exact⟨ι,hι,P,hc,hp,fun i j=>hq (hv i j)⟩
theorem spaceShift(hw:0<W)(hc:c=d*m):
  d*m+6*W*n≤6*W*(n+c)+a:=by
 have hh:=Nat.le_mul_of_pos_left c (show 0<6*W by omega)
 rw[Nat.mul_add]
 omega
theorem stretchLoss[hI:Fact (Irreducible f)]{z:Φ}(hz:z≠0)
  (hz':Within (face φ c c) (f*C z))(hW:0<W)(hA:W<A)
  (ht:Transcendental E (AdjoinRoot.root f))
  {v:Fin r→Φ}(hv:∀i,v i∈face φ (6*A*n) (6*W*n))
  (hi:LinearIndependent (RootBase E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i))):
  rows φ (f^m) (6*A*(n+c*m)+a) (6*W*(n+c*m)+w)+m*r ≤
   size φ (6*A*(n+c*m)+a) (6*W*(n+c*m)+w):=by
 have hi':=stretchPow hz hI.out.ne_zero hz' (stretchRoot ht hi hv) m
 exact(hi'.mono (face_mono (spaceShift (hW.trans hA) rfl) (spaceShift hW rfl))).bound
def gain(d j A W:ℕ):=9*(2*d*W^2+j*W*(4*A-3*W))
def Limit(b u d j m a w r:ℕ):Prop:=
 ∀A W:ℕ,0<W→ W<A →
  216*r*volume b u A W^2≤(slope b u A W (a+3) (w+3)-m*gain d j A W)^3
end Aster71.Banner.Brunn18
end
end
end
