import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.AngleLayer18
set_option linter.all false

set_option Elab.async false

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
