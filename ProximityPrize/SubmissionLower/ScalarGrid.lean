-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import ProximityPrize.SubmissionLower.ScalarSection
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000
open aaa
noncomputable section
section
namespace ce2.Biv
open aaa.Biv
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
theorem sources:adI.aSx:=by
 constructor
 · rewrite [aGU,aGl Dp Dp]
   decide+kernel
 rewrite [aFM (by decide:63000≤148213) 110060,
  aGl (a:=148213) (w:=20813) Dp Dp,
  aGl (a:=146311) (w:=18851) Dp Dp,
  aGl (a:=144293) (w:=16757) Dp Dp,
  aGl (a:=142131) (w:=14495) Dp Dp,
  aGl (a:=139780) (w:=12003) Dp Dp,
  aGl (a:=137166) (w:=9164) Dp Dp,
  aGl (a:=134148) (w:=5673) Dp Dp,
  aGl (a:=146311) (w:=20813) Dp Dp,
  aGl (a:=144293) (w:=18851) Dp Dp,
  aGl (a:=142131) (w:=16757) Dp Dp,
  aGl (a:=139780) (w:=14495) Dp Dp,
  aGl (a:=137166) (w:=12003) Dp Dp,
  aGl (a:=134148) (w:=9164) Dp Dp,
  aGl (a:=130356) (w:=5673) Dp Dp,
  aGl (a:=148213) (w:=63000) Dp Dp]
 decide+kernel
end ce2.Biv
end
section
namespace aaa.adH.Flat
open aaa.adH aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
structure aEk(a w z p Y₀ m:ℕ):Prop extends Fit a w z p Y₀ where
 tMx:w≤z
 tMw:w≤p
 bound:3*m+5*Y₀≤3*a+w
/-- Truncation only has to bound the effective gain, up to the remaining demand. -/
theorem tMu{A B C D T P W Z₀ J:ℕ}
  (hJ:J=C+2*D)(hS:B+2*C+3*D+s=W)
  (hA:T=min A s)
  (hw:0< m→3*(m+s)+8*J≤4*W)
  (hp:W≤P)(hz:W≤Z₀):
  m-asd.bhn A B C s (Z₀-D) (P-(C+D))=m-edge T (Z₀-D):=by
 rcases Nat.eq_zero_or_pos m with he|he
 · simp[he]
 let U:=min m (edge T (Z₀-D))
 have h₁:U≤ m:=min_le_left ..
 have h₂:U≤3*T:=(min_le_right ..).trans (min_le_left ..)
 have h₃:=hw he
 have h₄:U≤asd.bhn A B C s (Z₀-D) (P-(C+D)):=by
  have h₀:U+2*J≤W:=by omega
  unfold asd.bhn asd.aaK asd.limit
  dsimp only
  repeat' first | apply le_min | rw[Nat.le_div_iff_mul_le Dp]
  all_goals omega
 have h₅:asd.bhn A B C s (Z₀-D) (P-(C+D))≤edge T (Z₀-D):=by
  let e:=min (Z₀-D) (P-(C+D))
  have he:asd.bhn A B C s (Z₀-D) (P-(C+D))≤asd.aaK A B C s e:=min_le_left ..
  have ht:asd.aaK A B C s e≤edge T e:=by
   rw[hA]
   rcases le_total A s with h|h
   · rw[min_eq_left h]
     exact min_le_left ..
   rw[min_eq_right h]
   exact(min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
  refine(he.trans ht).trans ?_
  exact min_le_min le_rfl (Nat.add_le_add_left (min_le_left ..) _)
 unfold U at h₄
 omega
theorem tMy(hn:h+3*q≤3*n)(e:ℕ):
  (∑s∈range n,(h-level e s)) =
   (∑s∈range n,bg4 e q h s)+bg2 e h q:=by
 have ha:=ahY (show h≤n+h by omega) (show q≤n+h by omega) e
 rw[sum_range_add,sum_range_add] at ha
 have hl:(∑s∈range h,(h-level e (n+s)))=0:=by
  refine sum_eq_zero fun s _=> ?_
  unfold level;omega
 have hr:(∑s∈range h,bg4 e q h (n+s))=0:=by
  refine sum_eq_zero fun s _=> ?_
  unfold bg4 level
  split<;>omega
 rwa[hl,hr,add_zero,add_zero] at ha
theorem bmn(h:aEk a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1)
  (ht:t≤a-w-i+s+j)
  (ht':min (a-w-i+s+j-t) s=q):
  asd.bg6.fee w z p (m-t) (a-w-i+s+j-t) (w+d-2*j-s) (j-2*d) d =
   height a w i j m-(s+edge q (z-d)):=by
 have ha:=h.aTs
 have hw:=h.narrow
 have h₀:=h.bound
 have h₁:=h.tMw
 have h₂:=h.tMx
 have hm:w+d-2*j-s+2*(j-2*d)+3*d+s=w:=by omega
 have hs':w-(w+d-2*j-s+2*(j-2*d)+3*d)=s:=by omega
 rw[asd.bg6.fee,asd.bg6.auT,hs',←Nat.sub_sub]
 rw[tMu (W:=w) (P:=p) (Z₀:=z) (J:=j) (by omega) hm ht'.symm
  (by omega) h₁ h₂]
 unfold height
 omega
theorem bg1(h:aEk a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  bgQ.charge w z p m (point a w i j d s)=height a w i j m-arf (z-d) s:=by
 have hh:=bmn h hi hj hd hs (t:=0) (q:=s) (by omega) (by omega)
 simp only[Nat.sub_zero] at hh
 exact hh
theorem take_eq(h:aEk a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1)(hs:s<w+d-2*j+1):
  aKV a w z p Y₀ m (point a w i j d s) =
   if Y₀-i-j≤ s then height a w i j m-((Y₀-i-j)+arf (z-d) (s-(Y₀-i-j))) else 0:=by
 have ha:=h.aTs
 have hw:=h.narrow
 simp only[aKV,aca h.toFit hi hj hd hs]
 split
 next hv=>
  have hdg:=(info h.toFit hi hj hd hs).1
  let r:=offset (a+w-Y₀) (a-i)
  have hr:a-w-i+s+j-r=s-(Y₀-i-j):=by unfold r offset;omega
  rw[charge,hdg]
  have hh:=bmn h hi hj hd hs (t:=r) (q:=s-(Y₀-i-j)) (by unfold r offset;omega)
   (by omega)
  unfold arf
  rw[←add_assoc,Nat.add_sub_of_le hv]
  exact hh
 rfl
theorem bg0(h:aEk a w z p Y₀ m)(hi:i<Y₀)(hj:j<Y₀-i)
  (hd:d<j/2+1):
  (∑s∈range (w+d-2*j+1),bgQ.charge w z p m (point a w i j d s)) =
   (∑s∈range (w+d-2*j+1),aKV a w z p Y₀ m (point a w i j d s)) +
    bg2 (z-d) (height a w i j m) (Y₀-i-j):=by
 have hh:=h.bound
 have hw:=h.narrow
 have he:=tMy (n:=w+d-2*j+1) (h:=height a w i j m) (q:=Y₀-i-j)
  (by unfold height;omega) (z-d)
 refine(sum_congr rfl fun s hs=>bg1 h hi hj hd (mem_range.mp hs)).trans
  (he.trans (congrArg (fun n=>n+bg2 (z-d) (height a w i j m) (Y₀-i-j)) ?_))
 exact sum_congr rfl fun s hs=>(take_eq h hi hj hd (mem_range.mp hs)).symm
theorem bgX(h:aEk a w z p Y₀ m):
  (∑x∈(a6V w Y₀).image (display a w),bgQ.charge w z p m x) =
   (∑x∈(a6V w Y₀).image (display a w),aKV a w z p Y₀ m x) +
   bg3 a w z Y₀ m:=by
 rw[sum_image (bgW h.toFit),sum_image (bgW h.toFit)]
 unfold a6V bg3
 simp only[sum_sigma,display]
 rw[←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[←sum_add_distrib]
 refine sum_congr rfl fun j hj=> ?_
 rw[←sum_add_distrib]
 exact sum_congr rfl fun d hd=>bg0 h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hd)
/-- Identity for the full top-degree correction. The two sides use the same
basis outside the listed rows. -/
theorem bgU(h:aEk a w z p Y₀ m):
  (∑x∈bgQ.ayn a w z p,bgQ.charge w z p m x) =
   aav a w z p (a+w-Y₀) m+bg3 a w z Y₀ m:=by
 have hs:tiles a w z p (a+w-Y₀)⊆bgQ.ayn a w z p:=by
  rw[tiles];exact filter_subset _ _
 have hp: ∑x∈bgQ.ayn a w z p,aKV a w z p Y₀ m x=aav a w z p (a+w-Y₀) m:=by
  rw[←sum_subset hs (f:=aKV a w z p Y₀ m) (fun x _ hx=>by rw[aKV,if_neg hx])]
  exact sum_congr rfl fun x hx=>by rw[aKV,if_pos hx]
 have hv:=bgS h.toFit
 rw[←hp,←sum_sdiff hv,←sum_sdiff hv (f:=aKV a w z p Y₀ m),bgX h,add_assoc]
 exact congrArg (fun n=>n+_) (sum_congr rfl fun x hx=>bgZ h.toFit
  (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
end aaa.adH.Flat
end
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
open aaa
noncomputable section
namespace aaa.adH.Flat
open aaa.adH aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
open aaa.Biv
variable{Y₁ δ:ℕ}
theorem aEk.lower(h:aEk a w z p Y₀ m)(hh:n≤ m):aEk a w z p Y₀ n:=by
 have:=h.bound
 exact⟨h.toFit,h.tMx,h.tMw,by omega⟩
theorem aEk.exact(h:aEk a w z p Y₀ m):
  aml a w z p m=aav a w z p (a+w-Y₀) m+bhh a w Y₀ m:=by
 have hz:bhu a w z Y₀ m=0:=by
  refine sum_eq_zero ?_
  rintro ⟨i,j,d,r⟩ hv
  have ht:=h.tMx
  have hr:=h.bound
  have hw:=h.narrow
  obtain⟨hi,hj,hd,hh⟩:=bhm.mp hv
  have hl:corner a w z m ⟨i,j,d,r⟩=0:=by
   change height a w i j m-r-4*(z-d)=0
   unfold height;omega
  rw[hl];rfl
 unfold aml
 rw[Flat.bgU h,bht,hz,add_zero,bhj]
def nPC(a w y m:ℕ):=3*w≤2*a∧2*y≤w∧3*m+5*y≤3*a+w
instance:Decidable (nPC a w Y₀ m):=by unfold nPC;infer_instance
theorem bki(h:nPC a w Y₀ m):aEk a w w w Y₀ m:=by
 obtain⟨ha,hy,hm⟩:=h
 exact⟨⟨ha,hy,by omega,by omega⟩,le_rfl,le_rfl,hm⟩
def check(p:ℕ→Bool):ℕ→Bool
 | 0=>true
 | n+1=>p n && check p n
theorem checked{p:ℕ→Bool}(h:check p n=true)(hi:i<n):p i=true:=by
 induction n with
 | zero=>omega
 | succ n ih=>
  rw[check,Bool.and_eq_true] at h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
  · exact h.1
  exact ih h.2 he
def biL(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (w≤a∧aFL a w n≤n*aiJ a w-aFQ a w)
theorem biM(h:biL a w m=true):
  ∃n,m≤n∧aag.biy a w w w n:=by
 simp only[biL,decide_eq_true_eq] at h
 refine⟨max m (a+2*w),le_max_left ..,biH (by omega) le_rfl (z:=w) ?_⟩
 refine⟨le_max_right ..,?_⟩
 rw[aFM h.1,aGl h.1 (show 1*a≤max m (a+2*w) by omega),one_mul]
 exact h.2
def bhb(b u a w m j δ:ℕ):=
 decide (w≤a∧w-u≤a-b∧aFL a w m≤δ+aFL (a-b) (w-u) (m-j))
theorem bhc(h:bhb b u a w m j δ=true):
  aml a w w w m≤δ+aml (a-b) (w-u) (w-u) (w-u) (m-j):=by
 simp only[bhb,decide_eq_true_eq] at h
 rw[biI (by omega) le_rfl,biI (by omega) le_rfl,aFM h.1,aFM h.2.1]
 exact h.2.2
def step(b u a w Y₀ Y₁ m j δ:ℕ):=
 let out:=bhh (a-b) (w-u) Y₁ (m-j)
 let aaP:=bhh a w Y₀ m+δ
 decide (out≤aaP) && bhb b u a w m j (aaP-out)
theorem step_sound(h:aEk a w w w Y₀ m)
  (h':aEk (a-b) (w-u) (w-u) (w-u) Y₁ (m-j))
  (he:step b u a w Y₀ Y₁ m j δ=true):
  aav a w w w (a+w-Y₀) m ≤
  δ+aav (a-b) (w-u) (w-u) (w-u) (a-b+(w-u)-Y₁) (m-j):=by
 simp only[step,Bool.and_eq_true,decide_eq_true_eq] at he
 have hb:=bhc he.2
 rw[h.exact,h'.exact] at hb
 omega
/-- The global slope cutoff can be tightened beyond the range of the
closed local formula. At each contact order use the smallest enlarged frame
allowed by the two local estimates. The quotient map for that order uses
the same enlargement in its space of multiples. -/
def bkf(b u a w y t:ℕ):=min y ((3*(a-b)+(w-u)-3*t)/5)
def jXL(b u a w y t:ℕ):=a+w-bkf b u a w y t
def bkk(b u a w y l t j δ:ℕ):=
 let z:=bkf b u a w y t
 let v:=z+l-(b+u)
 decide (b+u≤l+z∧nPC a w z t∧nPC (a-b) (w-u) v (t-j)) &&
  step b u a w z v t j δ
def ajs(b u a w y l m e δ:ℕ):=
 decide (b≤a∧u≤w∧l≤a+w-y) && biL (a-b) (w-u) m &&
 check (fun j=>bkk b u a w y l (m-e*j) j δ) (b+u+1)
theorem tMv[CharP k 2130706433](hH:H∈frame k b u u u l)
  (h:ajs b u a w Y₀ l m e δ=true)
  (hp:ajj α β H j)(hj:j≤b+u)(d n:ℕ):
  finrank k ((atj k a w w w (a+w-Y₀) d n).map
   (bmI H α β (a-b) (w-u) (w-u) (w-u)
    (jXL b u a w Y₀ (m-e*j)-l) (m-e*j)))≤δ:=by
 simp only[ajs,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,hl⟩,ht⟩,hs⟩:=h
 obtain⟨t,ht,hB⟩:=biM ht
 have he:=checked hs (Nat.lt_succ_of_le hj)
 simp only[bkk,Bool.and_eq_true,decide_eq_true_eq] at he
 obtain⟨⟨hz,hi,hv⟩,hs⟩:=he
 let z:=bkf b u a w Y₀ (m-e*j)
 have hc:a+w-Y₀≤jXL b u a w Y₀ (m-e*j):=
  Nat.sub_le_sub_left (min_le_left ..) _
 have hl':atj k a w w w (a+w-Y₀) d n ≤
   frame k a w w w (jXL b u a w Y₀ (m-e*j)):=by
  intro P hP
  obtain⟨h0,h1,h2,h3,h4⟩:=bgr.mp (bgv hP)
  exact bgr.mpr ⟨h0,h1,h2,h3,h4.trans hc⟩
 have hx:=bmJ hH hb hu hu hu (hl.trans hc) hp hB
  (show m-e*j-j≤t by omega) _ hl'
 apply Nat.le_of_add_le_add_right
 refine hx.trans ?_
 have ea:=bki hi
 have ev:=bki hv
 unfold jXL
 rw[show a+w-z-l=a-b+(w-u)-(z+l-(b+u)) by omega]
 exact step_sound ea ev hs
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀:ℕ}
variable{Y₁ δ:ℕ}
theorem rNR(ha:d*a≤n)(hb:nPC a w (a+w-L) m):
  volume a w w w L d n+d*bjE a w w w L =
  n*bjC a w w w L:=by
 have hf:=(bki hb).toFit
 have hm:Model a w w w:= .plain (by have:=hf.aTs;omega) (by omega) le_rfl
 rw[bjF hf hm,bjD hf hm,degree,count,volume,mul_sum,←sum_add_distrib]
 have he:=sum_congr (s₁:=tiles a w w w L) (s₂:=tiles a w w w L) rfl
  (f:=fun x:Shape=>n-d*x.degree+d*x.degree) (g:=fun _=>n)
  (fun x hx=>Nat.sub_add_cancel ((Nat.mul_le_mul_left d (afH.mp hx).1).trans ha))
 rw[he,sum_const,smul_eq_mul,mul_comm]
def dNp(b u a w y l d n i δ:ℕ):=
 let r:=a+w-y
 decide (d*a≤n∧d*(a-b)≤n-i ∧
  nPC a w (a+w-r) 0∧nPC (a-b) (w-u) (a-b+(w-u)-(r-l)) 0 ∧
  262144*δ+(n-i)*bjC (a-b) (w-u) (w-u) (w-u) (r-l)+d*bjE a w w w r <
  n*bjC a w w w r+d*bjE (a-b) (w-u) (w-u) (w-u) (r-l))
def aTh(b u a w y l d n i δ:ℕ):=
 262144*δ+volume (a-b) (w-u) (w-u) (w-u) (a+w-y-l) d (n-i)<volume a w w w (a+w-y) d n
theorem dNq(h:dNp b u a w Y₀ l d n i δ=true):
  aTh b u a w Y₀ l d n i δ:=by
 simp only[dNp,decide_eq_true_eq] at h
 obtain⟨ha,hb,hf,hg,h⟩:=h
 have h₁:=rNR ha hf
 have h₂:=rNR hb hg
 unfold aTh
 omega
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 [CharP k 2130706433]
theorem separate(hh:Raw.Atom R H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)
  (hm:ajs H.totalDegree (Raw.index H) a w Y₀ (aTw H) m e δ=true)
  (hg:aTh H.totalDegree (Raw.index H) a w Y₀ (aTw H) d n (altitude d H) δ):
  ∃F∈awu k a w w d n,¬H∣F∧aKr pin msg (fun i=>m-e*μ i) H F:=by
 have hf:H∈frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H) (aTw H):=
  bgr.mpr ⟨le_rfl,le_rfl,(bh5 H).1,(bh5 H).2,le_rfl⟩
 have h₀:volume a w w w (a+w-Y₀) d n≤262144*δ +
   finrank k (bmL pin msg (fun i=>m-e*μ i) H a w w w (a+w-Y₀) d n):=by
  let f (i:ι):=bmI H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (jXL H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-aTw H) (m-e*μ i)
  let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ bmO H (pin i) (msg i)
   (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (jXL H.totalDegree (Raw.index H) a w Y₀ (m-e*μ i)-aTw H) (m-e*μ i)
  let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
  let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
  have ht:=aHb (V:=atj k a w w w (a+w-Y₀) d n)
   (W:=bmL pin msg (fun i=>m-e*μ i) H a w w w (a+w-Y₀) d n) (P:=T) f (by
    intro F hF hh
    refine bmH.mpr ⟨hF,fun i=> ?_⟩
    obtain⟨G,_,hg⟩:=bmK.mp (hh i)
    exact⟨G,hg⟩)
  rw[bln] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _=>tMv hf hm (hp i) (aHV hh (hp i).divides) d n
 by_contra! h
 have he:bmL pin msg (fun i=>m-e*μ i) H a w w w (a+w-Y₀) d n ≤
   bmX H a w w w (a+w-Y₀) (Raw.index H) (Raw.index H) (aTw H) d n:=by
  intro F hF
  obtain⟨hs,hu⟩:=bmH.mp hF
  apply bmV (.inr le_rfl) (.inr le_rfl) (.inl rfl) hs
  by_contra hn
  exact h F (blp hs) hn hu
 have h₁:=(Submodule.finrank_mono (R:=k) (M:=ahI k) he).trans (bmY ..)
 exact hg.not_ge (h₀.trans (Nat.add_le_add_left h₁ _))
end
end aaa.adH.Flat
end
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
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
structure Source(ρ:K →+* k) (fam:Family) (R:ahI k) (E:Type)
  [Field E][Algebra (Polynomial k) E]:Prop where
 seed:Seed fam (ajD E ρ fam) R
 fits:accepts (aSW ρ) (word ρ fam) 73 R
 table:Nonempty (Concrete k fam (ajD E ρ fam))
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
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
theorem aTn(h:Rich fam jets R H n)(g:Setup fam jets)
  (hb:F∈box k a w w)(hn:¬ H∣F)
  (hz:∀z∈fam.aaR,eval (state ((fam.g z).map ρ)) H=0 →
   eval (state ((fam.g z).map ρ)) (pderiv 3 H)≠0 →
   eval (state ((fam.g z).map ρ)) F=0):
  (n:ℚ)<aeP.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 have hf:toE F∈flat.frame E a w:=by
  rw[aCi,ajn,ajo]
  exact aF7.mp hb
 have hH:toE H∈flat.frame E H.totalDegree (Raw.index H):=by
  rw[aCi,ajn,ajo]
  exact⟨le_rfl,le_rfl⟩
 have hd:=flat.azZ.mp hH
 have hp:pderiv 3 (toE H)∈flat.frame E H.totalDegree (Raw.index H):=
  flat.azZ.mpr ⟨(hd.1.pd 3).mono (Nat.sub_le ..),(hd.2.pd 3).mono (Nat.sub_le ..)⟩
 refine lt_of_lt_of_le (Nat.cast_lt.mpr h.aaS) (h.full.intersection g
  (flat.azS hf hp) ?_ ?_)
 · intro he
   rcases h.full.prime.dvd_or_dvd he with h₁|h₂
   · exact hn ((aEQ h.prime h.degree_pos).mp h₁)
   exact afh h.full.derivative (Ideal.mem_span_singleton.mpr h₂)
 intro z hz'
 obtain⟨hl,he⟩:=mem_filter.mp hz'
 rw[map_mul,mul_eq_zero,pderiv_map]
 exact or_iff_not_imp_right.mpr fun ht=>
  aK2.mpr (hz z hl (aK2.mp he) (mt aK2.mpr ht))
end
section
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
variable[CharP k 2130706433]
theorem aTo(hH:Atom R H)(hh:(H.totalDegree+Raw.index H)*178276≤altitude d H)
  (hf:F≠0)(ha:altitude d F< m*178276)(hp:accepts pin msg m F)
  (hb:F∈box k a w w):
  ∃G∈box k a w w,¬H∣G∧ ∃n,altitude d G<n*178276∧accepts pin msg n G:=by
 suffices ∀q,∀F∈box k a w w,F.totalDegree<q→F≠0 →
   ∀m,altitude d F< m*178276→accepts pin msg m F →
   ∃G∈box k a w w,¬H∣G∧ ∃n,altitude d G<n*178276∧accepts pin msg n G from
  this (F.totalDegree+1) F hb (Nat.lt_succ_self _) hf m ha hp
 intro q
 induction q with
 | zero=>exact fun _ _ h=>False.elim (Nat.not_lt_zero _ h)
 | succ q ih=>
  intro F hb hq hf m ha hp
  by_cases he:H∣F
  · obtain⟨G,rfl⟩:=he
    have hn:=right_ne_zero_of_mul hf
    have hr:=hH.prime.ne_zero
    rw[aF7,totalDegree_mul_of_isDomain hr hn,aaa.Raw.aGc hr hn] at hb
    rw[totalDegree_mul_of_isDomain hr hn] at hq
    rw[aFy hr hn] at ha
    have hd:=hH.degree_pos
    refine ih G (aF7.mpr ⟨by omega,by omega⟩) (by omega) hn
     (m-(H.totalDegree+Raw.index H)) ?_ ?_
    · rw[Nat.sub_mul]
      omega
    intro i
    obtain⟨j,hj⟩:=aIG hH.native (pin i) (msg i)
    exact(pow_dvd_pow _ (Nat.sub_le_sub_left (aHV hH.native hj.divides) _)).trans
     (hj.cancel.mp (hp i))
  exact⟨F,hb,he,m,ha,hp⟩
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
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
def ajh(fam:Family)(d:ℕ):=
 ∀z∈fam.aaR,(fam.g z).natDegree≤d
theorem aTj(ρ:K →+* k)(fam:Family)(hz:z∈fam.aaR):
  ∃s:Finset I,s.card=178276 ∧
   ∀i∈s,((fam.g z).map ρ).eval (aSW ρ i)=word ρ fam i:=by
 obtain⟨s,hs,hc⟩:=fam.aTi hz
 refine⟨s,hc,fun i hi=> ?_⟩
 rw[aSW,Polynomial.eval_map_apply,fam.am3.mp (hs hi)]
 rfl
theorem aTt(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hh:(H.totalDegree+Raw.index H)*178276≤altitude d H)
  (hd:d≤131071)(ht:ajh fam d):
  (n:ℚ)<aeP.slice H.totalDegree (Raw.index H)
   (99+H.totalDegree) (40+Raw.index H):=by
 obtain⟨G,hb,hn,t,hg,ha⟩:=aTo h.toAtom hh g.seed.ne
  ((aFx hd R).trans_lt g.seed.height) g.fits
  (aF7.mpr ⟨g.seed.degree,g.seed.order⟩)
 obtain⟨table⟩:=g.table
 apply aTn h table.toSetup hb hn
 intro z hz h₁ _
 obtain⟨s,hc,hs⟩:=aTj ρ fam hz
 apply aKY (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (ht z hz))
  hs (μ:=fun _=>t) (H:=H) _ h₁
 · rw[sum_const,smul_eq_mul,hc,mul_comm]
   exact hg
 exact fun i=>⟨0,by rw[mul_zero,sub_zero];exact ha i⟩
theorem aTk(h:Rich fam jets R H n)(g:Source ρ fam R E)
  (hd:ajh fam d)(hm:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hg:aKm d (altitude d H) H.totalDegree (Raw.index H) a w m e δ):
  (n:ℚ)<aeP.slice H.totalDegree (Raw.index H)
   (a+H.totalDegree) (w+Raw.index H):=by
 choose μ hμ using fun i=>aIG h.toAtom.native (aSW ρ i) (word ρ fam i)
 obtain⟨F,hF,hn,he⟩:=hm.pick h.toAtom.native hμ IRSProfile.card_index hg
 obtain⟨table⟩:=g.table
 have hf:F≠0:=fun h=>hn (h ▸ dvd_zero H)
 obtain⟨x,hx⟩:=support_nonempty.mpr hf
 have hp:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
 obtain⟨hb,hh⟩:=(aGA hp).mp hF
 apply aTn h table.toSetup hb hn
 intro z hz h₁ h₂
 obtain⟨s,hc,hs⟩:=aTj ρ fam hz
 exact aK4 (aTl ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
  hs hc hμ he h₁ h₂ hh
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
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
structure aTf(d b u n:ℕ):Prop where
 aTs:ce2.aaq.Below b u (99+b) (40+u) n
 abd:∀L:ℕ,d*b≤L→ L≤(b+u)*178276 →
  ∃a w m e δ,aKn b u a w m e δ∧aKm d L b u a w m e δ∧ce2.aaq.Below b u (a+b) (w+u) n
theorem aTm(g:Source ρ fam R E)(h:Rich fam jets R H n)
  (hh:aTf d H.totalDegree (Raw.index H) n)
  (hd:d≤131071)(hf:ajh fam d):False:=by
 by_cases he:(H.totalDegree+Raw.index H)*178276≤altitude d H
 · exact hh.aTs.sound.not_ge (aTt h g he hd hf).le
 obtain⟨a,w,m,e,δ,hm,hg,hc⟩:=
  hh.abd (altitude d H) (aFu d h.prime.ne_zero) (le_of_not_ge he)
 exact hc.sound.not_ge (aTk h g hf hm hg).le
end
end ce2.adI
end
open aaa (Family afd)
noncomputable section
namespace ce2.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{δ:ℕ}
def hot(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (aFL a w n≤n*aiJ a w-aFQ a w)
def aTF(b u a w m e δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) &&
  hot (a-b) (w-u) m &&
  aaq.check (fun j=>decide (aFL a w (m-e*j) ≤
   δ+aFL (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem aTE(ha:w≤a)(h:hot a w m=true):
  ∃n,m≤n∧adI.Balanced a w n:=by
 let n:=max m (a+2*w)
 refine⟨n,le_max_left ..,le_max_right ..,?_⟩
 have hd:1*a≤n:=by unfold n;omega
 rw[aFM ha,aGl ha hd,one_mul]
 exact of_decide_eq_true h
theorem aTG(h:aTF b u a w m e δ=true):
  adI.aKn b u a w m e δ:=by
 simp only[aTF,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,hw,ht⟩,hg⟩,hj⟩:=h
 refine⟨hb,hu,aTE ht hg,fun j h=> ?_⟩
 rw[aFM hw,aFM ht]
 exact of_decide_eq_true (aaq.checked hj (Nat.lt_succ_of_le h))
end ce2.Biv
end
