import ProximityPrize.SubmissionLower.Coupon18
import ProximityPrize.SubmissionLower.ThreeRoot18
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
section
/-! Exact counts for x₂ + p x₃ = t, simultaneously for p = 2 and p = 3. -/
namespace aaa.aab.aib
open Finset Module adI
open scoped Classical
variable{a b w p i j k t h:ℕ}
def grade(p:ℕ)(x:Shape):=x 2+p*x 3
noncomputable def slice(p a w t:ℕ):=(adI.entries a w w).filter (fun x=>grade p x=t)
def lo(p w t:ℕ):=(2*t+(2*p-3)-1-w)/(2*p-3)
def hi(p t:ℕ):=t/p+1
def span(p w t j:ℕ):=w+1+(2*p-3)*j-2*t
def height(p a t j k:ℕ):=a+1+(p-1)*j-t-k
abbrev hOd:=(Σ _:ℕ,Σ _:ℕ,ℕ)
def slots(p a w t:ℕ):Finset hOd:=
 (Ico (lo p w t) (hi p t)).sigma fun j=>
  (range (span p w t j)).sigma fun k=>range (height p a t j k)
theorem veQ(hp:p=2∨p=3)(x:Shape):
  x∈slice p a w t↔x 0+x 1+x 2+x 3≤a∧x 1+2*x 2+3*x 3≤w∧x 2+p*x 3=t:=by
 rw[slice,mem_filter,entry,adW,ad8,grade]
 omega
theorem sDc(q:hOd):
  q∈slots p a w t↔
   (lo p w t≤q.1∧q.1<hi p t)∧q.2.1<span p w t q.1 ∧
    q.2.2<height p a t q.1 q.2.1:=by
 rw[slots,mem_sigma,mem_Ico,mem_sigma,mem_range,mem_range]
private noncomputable def akM(p t:ℕ)(k:hOd):Shape:=
 Finsupp.equivFunOnFinite.symm ![k.2.2,k.2.1,t-p*k.1,k.1]
theorem szb(hp:p=2∨p=3)(a w t:ℕ):
  (slice p a w t).card= ∑j∈Ico (lo p w t) (hi p t),
   ∑k∈range (span p w t j),height p a t j k:=by
 have he:(slice p a w t).card=(slots p a w t).card:=by
  refine card_nbij' (fun x=>⟨x 3,x 1,x 0⟩) (akM p t) ?_ ?_ ?_ ?_
  · intro x hx
    have hx':=(veQ hp x).mp hx
    apply(sDc _).mpr
    dsimp only[lo,hi,span,height]
    rcases hp with rfl|rfl<;>omega
  · intro k hk
    have hk':=(sDc _).mp hk
    unfold lo hi span height at hk'
    apply(veQ hp _).mpr
    change k.2.2+k.2.1+(t-p*k.1)+k.1≤a ∧
     k.2.1+2*(t-p*k.1)+3*k.1≤w∧t-p*k.1+p*k.1=t
    rcases hp with rfl|rfl<;>omega
  · intro x hx
    have hv:=((veQ hp x).mp hx).2.2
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
def vdr(d a w t n:ℤ):=
 let u:=w+1-2*t
 let v:=2*a+2-w
 6*u*v*n+(3*(u+d*v)+d*(2*n-1))*n*(n-1)
theorem mIK(d a w t:ℤ)(n:ℕ):
  vdr d a w t n=6 * ∑j∈range n,line d a w t j:=by
 induction n with
 | zero=>simp[vdr]
 | succ n ih=>
  rw[sum_range_succ,mul_add,←ih]
  unfold vdr line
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
theorem aij(hp:p=2∨p=3)(ha:w≤a)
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
theorem vdU(hp:p=2∨p=3)(ha:w≤a)(ht:3*t≤p*w):
  12*((slice p a w t).card:ℤ) =
   vdr (2*p-3) a w t (hi p t)-vdr (2*p-3) a w t (lo p w t):=by
 have hl:lo p w t≤hi p t:=by
  unfold lo hi
  rcases hp with rfl|rfl<;>omega
 rw[szb hp,mIK,mIK,←mul_sub,←sum_Ico_eq_sub _ hl]
 push_cast
 rw[show(12:ℤ)=6*2 by decide,mul_assoc,Finset.mul_sum]
 exact congrArg (fun x:ℤ=>6*x)
  (sum_congr rfl (fun _ hj=>aij hp ha hj))
end aaa.aab.aib
end
section
/-! A constant-size exact sum for a cubic sampled on one residue class. -/
namespace aaa.aab.aib
open Finset
def sCM(f₀ f₁ f₂ f₃ m:ℤ):=
 m*(12*f₀+(m-1)*(6*f₁+2*(2*m-1)*f₂+3*m*(m-1)*f₃))
theorem sCN(f₀ f₁ f₂ f₃ m:ℤ):
  sCM f₀ f₁ f₂ f₃ (m+1)=sCM f₀ f₁ f₂ f₃ m +
    12*(f₀+m*(f₁+m*(f₂+m*f₃))):=by
 unfold sCM
 ring
def chunk(d a w t n h r m:ℤ):=
 let u:=w+1-2*t
 let v:=2*a+2-w
 let b:=3*(u+d*v)+d*(2*n-1)
 let c:=2*d*r-6*h
 sCM
  (6*u*v*n+b*n*(n-1))
  (6*u*v*r-12*h*v*n+b*r*(2*n-1)+c*n*(n-1))
  (-(12*h*v*r)+b*r*r+c*r*(2*n-1))
  (c*r*r) m
theorem vdq(d a w t n h r m:ℤ):
  chunk d a w t n h r (m+1)=chunk d a w t n h r m +
    12*vdr d a w (t+h*m) (n+r*m):=by
 unfold chunk
 dsimp only
 rw[sCN]
 unfold vdr
 ring
def arA(d a w s p r c m i:ℕ):ℤ:=
 chunk d a w (s+i:ℕ) ((r*i+c)/p:ℕ) p r ((m+p-1-i)/p:ℕ)
def batch(d a w s p r c m:ℕ):ℤ:=
 let f:=arA d a w s p r c m
 if p=1 then f 0 else if p=2 then f 0+f 1 else f 0+f 1+f 2
variable{p i m:ℕ}
theorem vdo(hp:p=1∨p=2∨p=3)(d a w s r c m:ℕ):
  batch d a w s p r c m= ∑i∈range p,arA d a w s p r c m i:=by
 rcases hp with rfl|rfl|rfl<;>simp[batch,sum_range_succ]
theorem vdp(hp:p=1∨p=2∨p=3)(d a w s r c:ℕ):
  batch d a w s p r c 0=0:=by
 rw[vdo hp]
 refine sum_eq_zero (fun i hi=> ?_)
 unfold arA
 rw[show(0+p-1-i)/p=0 by rcases hp with rfl|rfl|rfl<;>omega]
 simp[chunk,sCM]
theorem vds(hp:p=1∨p=2∨p=3)(d a w s r c m:ℕ)
  (hi:i∈range p):
  arA d a w s p r c (m+1) i=arA d a w s p r c m i +
    if i=m%p then 12*vdr d a w (s+m:ℕ) ((r*m+c)/p:ℕ) else 0:=by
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
   unfold arA
   rw[if_pos h,h0,h1,Nat.cast_succ,vdq,hc,he]
   push_cast<;>rfl
 · have h0:(m+1+p-1-i)/p=(m+p-1-i)/p:=by rcases hp with rfl|rfl|rfl<;>omega
   unfold arA
   rw[if_neg h,add_zero,h0]
theorem vdn(hp:p=1∨p=2∨p=3)(d a w s r c m:ℕ):
  batch d a w s p r c (m+1)=batch d a w s p r c m +
   12*vdr d a w (s+m:ℕ) ((r*m+c)/p:ℕ):=by
 have hq:m%p∈range p:=mem_range.mpr (Nat.mod_lt _ (by omega))
 rw[vdo hp,vdo hp,sum_congr rfl (fun _ hi=>vds hp d a w s r c m hi),
  sum_add_distrib]
 simp[hq]
end aaa.aab.aib
end
section
/-! Kernel-computable prefixes for the weights (1,2) and (1,3). -/
namespace aaa.aab.aib
open Finset adI
open scoped Classical
variable{p a w t h:ℕ}
def lower(p a w h:ℕ):ℤ:=
 let d:=2*p-3
 let s:=w/2+1
 batch d a w s d 2 (2*s+d-1-w) (h-s)
def raw(p a w h:ℕ):ℤ:=
 batch (2*p-3) a w 0 p 1 p h-lower p a w h
def aid(p a w h:ℕ):ℕ:=
 (raw p a w (min h (p*w/3+1))).toNat/144
noncomputable def aha(p a w h:ℕ):=
 (adI.entries a w w).filter (fun x=>grade p x<h)
theorem vdT(hp:p=2∨p=3)(a w h:ℕ):
  lower p a w (h+1)=lower p a w h +
   12*vdr (2*p-3) a w h (lo p w h):=by
 set s:=w/2+1
 set d:=2*p-3
 have hd:d=1∨d=2∨d=3:=by omega
 have he:(d:ℤ)=2*(p:ℤ)-3:=by omega
 change batch d a w s d 2 (2*s+d-1-w) (h+1-s) =
   batch d a w s d 2 (2*s+d-1-w) (h-s)+_
 by_cases h0:h<s
 · have hlo:lo p w h=0:=by unfold lo;rcases hp with rfl|rfl<;>omega
   rw[show h+1-s=0 by omega,show h-s=0 by omega,hlo]
   simp[vdr]
 · have hlo:(2*(h-s)+(2*s+d-1-w))/d=lo p w h:=by
    unfold lo
    rw[show 2*(h-s)+(2*s+d-1-w)=2*h+d-1-w by omega]
   rw[show h+1-s=h-s+1 by omega,vdn hd,show s+(h-s)=h by omega,hlo,he]
theorem aG0(hp:p=2∨p=3)(ha:w≤a)(ht:3*h≤p*w):
  raw p a w (h+1)=raw p a w h+144*((slice p a w h).card:ℤ):=by
 have hi':(1*h+p)/p=hi p h:=by unfold hi;rcases hp with rfl|rfl<;>omega
 have he:((2*p-3:ℕ):ℤ)=2*(p:ℤ)-3:=by omega
 unfold raw
 rw[vdn (Or.inr hp),zero_add,hi',he,vdT hp]
 have hsl:=vdU hp ha ht
 linarith
theorem vdW(p a w h:ℕ):
  (aha p a w (h+1)).card=(aha p a w h).card+(slice p a w h).card:=by
 have he:aha p a w (h+1)=aha p a w h ∪ slice p a w h:=by
  ext x
  by_cases hx:x∈adI.entries a w w<;>simp only[aha,slice,mem_union,mem_filter,hx,true_and,false_and,or_self]<;>try omega
 rw[he,card_union_of_disjoint]
 apply disjoint_left.mpr
 intro x hx hy
 have h0:=(mem_filter.mp hx).2
 have h1:=(mem_filter.mp hy).2
 omega
theorem aBP(hp:p=2∨p=3)(ha:w≤a)(hh:h≤p*w/3+1):
  raw p a w h=144*((aha p a w h).card:ℤ):=by
 induction h with
 | zero=>
  have hd:2*p-3=1∨2*p-3=2∨2*p-3=3:=by omega
  simp only[raw,lower,zero_tsub,vdp (Or.inr hp),vdp hd]
  simp[aha]
 | succ h ih=>
  rw[aG0 hp ha (by omega),ih (by omega),vdW,Nat.cast_add,mul_add]
theorem vdV(hp:p=2∨p=3)(a w h:ℕ):
  aha p a w h=aha p a w (min h (p*w/3+1)):=by
 ext x
 simp only[aha,mem_filter,entry,ad8,grade]
 rcases hp with rfl|rfl<;>omega
theorem aie(hp:p=2∨p=3)(ha:w≤a)(h:ℕ):
  (aha p a w h).card=aid p a w h:=by
 rw[vdV hp,aid,aBP hp ha (min_le_right _ _)]
 omega
end aaa.aab.aib
end
section
/-! Adapted from the Banner filtration of Arc024 and Arc025. -/
/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
noncomputable section
namespace aaa.aab.agP
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv MvPolynomial aae abk.Geometry abk.agR
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def scale(i:Coord):ℕ:=if i=2 then 1 else if i=3 then 2 else 0
def tail(x:Shape):=Finsupp.weight scale x
theorem aen(x:Shape):tail x=x 2+2*x 3:=by
 rw[tail,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,scale]
 omega
def width(F:MvPolynomial Coord E):=weightedTotalDegree scale F
theorem ahg(F:MvPolynomial Coord E):width F≤ idx F:=by
 refine agS.mpr fun x hx=> ?_
 have hh:ord x≤ idx F:=agZ Fin.val F _ hx
 change tail x≤_
 rw[aen]
 rw[ad8] at hh
 omega
def aha(a w r:ℕ):=(adI.entries a w w).filter (fun x=>tail x<r)
def ahb(E:Type)[Field E](a w r:ℕ):=
 restrictSupport E (↑(aha a w r):Set Shape)
theorem afA:x∈aha a w r↔x.degree≤a∧ord x≤w∧tail x<r:=by
 rw[aha,mem_filter,entry,ad8]
 omega
theorem afC:F∈ahb E a w r↔ ∀x∈F.support,x∈aha a w r:=
 mem_restrictSupport_iff E
theorem ah2(a w:ℕ):Monotone (ahb E a w):=by
 intro r s hrs F hF
 refine afC.mpr fun x hx=> ?_
 obtain⟨hx,hh,ht⟩:=afA.mp (afC.mp hF x hx)
 exact afA.mpr ⟨hx,hh,ht.trans_le hrs⟩
theorem ah0(hn:F≠0):F∈ahb E a w r↔
  F.totalDegree≤a∧idx F≤w∧width F<r:=by
 rw[afC]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight scale y)
   refine⟨Finset.sup_le fun x hx=>(afA.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(afA.mp (h x hx)).2.1,?_⟩
   rw[width,weightedTotalDegree,hg]
   exact(afA.mp (h x hx)).2.2
 rintro ⟨ha,hw,hr⟩ x hx
 exact afA.mpr ⟨(le_totalDegree hx).trans ha,(agZ Fin.val F _ hx).trans hw,
  (agZ scale F _ hx).trans_lt hr⟩
instance ahZ:Module.Finite E (ahb E a w r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem ah5(E:Type)[Field E](a w r:ℕ):
  finrank E (ahb E a w r)=(aha a w r).card:=by
 rw[ahb,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end aaa.aab.agP
end
end
/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
noncomputable section
namespace aaa.aab.agP
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv MvPolynomial aae abk.Geometry abk.agR
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def ahT(H:MvPolynomial Coord E)(a w r:ℕ):=
 ahb E (a-H.totalDegree) (w-idx H) (r-width H)
def ahc(φ:MvPolynomial Coord E →ₐ[E] L)(a w r:ℕ):=
 (ahb E a w r).map φ.toLinearMap
instance ah6:Module.Finite E (ahc φ a w r):=by
 unfold ahc
 infer_instance
theorem ah3(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w):
  H*F∈ahb E a w r↔F∈ahT H a w r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[ah0 (mul_ne_zero hh he),ahT,ah0 he,totalDegree_mul_of_isDomain hh he,
  idx,width,aia _ hh he,aia _ hh he]
 unfold idx width at *
 omega
theorem ah1(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):ahb E a w r⊓LinearMap.ker φ.toLinearMap =
   (ahT H a w r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈ahb E a w r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(ah3 hh hb hu).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(ah3 hh hb hu).mpr hG,dvd_mul_right _ G⟩
theorem ah4(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):finrank E (ahc φ a w r)+(aha (a-H.totalDegree) (w-idx H) (r-width H)).card =
   (aha a w r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (ahb E a w r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,ah1 hp hh hb hu,ahM _ hx,
  ahT,ah5,ah5] at hg
 exact hg
end aaa.aab.agP
end
end
/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
noncomputable section
namespace aaa.aab.agP
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv MvPolynomial aae abk.Geometry abk.agR
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def row(a w q t:ℕ):=(adI.entries a w w).filter (fun x=>tail x+q=t)
theorem ahY(a w q t:ℕ):
  (aha a w (t+1-q)).card=(aha a w (t-q)).card+(row a w q t).card:=by
 have he:aha a w (t+1-q)=aha a w (t-q) ∪ row a w q t:=by
  ext x
  by_cases hx:x∈adI.entries a w w<;>simp[row,aha,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem ah8(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  Monotone (ahc φ a w):=
 fun _ _ hrs=>Submodule.map_mono (ah2 a w hrs)
theorem ah9(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  ahc φ a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((ah0 he).mp hF).2.2
 rw[hz,map_zero]
 exact zero_mem _
def increment(a w b u q t:ℕ):=(row a w 0 t).card-(row (a-b) (w-u) q t).card
theorem ah7(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(t:ℕ):
  finrank E (ahc φ a w (t+1))=finrank E (ahc φ a w t)+
   increment a w H.totalDegree (idx H) (width H) t ∧
  (row (a-H.totalDegree) (w-idx H) (width H) t).card≤(row a w 0 t).card:=by
 have hm:=Submodule.finrank_mono (ah8 φ a w (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=ah4 hp hh hb hu t
 have h₂:=ah4 hp hh hb hu (t+1)
 have he:=ahY a w 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[ahY,he] at h₂
 unfold increment
 omega
def afq(φ:MvPolynomial Coord E →ₐ[E] L)(l a w t:ℕ):=
 ahN l (ahc φ a w t)
theorem ahW(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):
  Monotone (afq φ l a w):=fun _ _ ht=>afg le_rfl (ah8 φ a w ht)
theorem ahX(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):afq φ l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[afq,ah9] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(ag5.mp hP).2 i
instance ahU:Module.Finite E (afq φ l a w t):=ahP
theorem ahV(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(l t:ℕ):
  finrank E (afq φ l a w (t+1))=finrank E (afq φ l a w t)+
   (l+1)*increment a w H.totalDegree (idx H) (width H) t:=by
 rw[afq,afq,ahO,ahO,(ah7 hp hh hb hu t).1,mul_add]
end aaa.aab.agP
end
end
/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
noncomputable section
namespace aaa.aab.agP
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
theorem ahQ(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈ahS k l a w):
  project k φ P∈afq φ l a w (w+1):=by
 obtain⟨hd,hf⟩:=ahL.mp hP
 refine ag5.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[ahR]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply afC.mpr
 intro x hx
 rw[Raw.ahK] at hx
 obtain⟨ha,hw,_⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact afA.mpr ⟨ha,hw,by rw[aen];rw[ad8] at hw;omega⟩
end aaa.aab.agP
end
end
end
section
/-! Kernel-computable prefixes for the weight (1,2). -/
namespace aaa.aab.agP
open Finset adI
open scoped Classical
def «prefix» (a w h : ℕ) := aib.aid 2 a w h
theorem aic{a w:ℕ}(ha:w≤a)(h:ℕ):
  (aha a w h).card = «prefix» a w h := by
 rw [«prefix»,←aib.aie (Or.inl rfl) ha]
 congr 1
 ext x
 simp only[aha,mem_filter,aen,aib.aha,aib.grade]
end aaa.aab.agP
end
section
/-! Relate the new roof to the full space and the (1,2) guard. -/
noncomputable section
namespace aaa.aab.agP
open Finset Module aaf Gauge abm abk.Geometry abk.agR MvPolynomial
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {i k l a w n m p r:ℕ}{f h:Polynomial Φ}
theorem ahh(hn:pderiv 3 H≠0):2≤width H:=by
 have hi:=mem_vars_iff_degreeOf_ne_zero.mpr (Plane.acX hn)
 obtain⟨ν,hν,h⟩:=(mem_vars_iff_mem_support 3).mp hi
 have ht:tail ν≤width H:=agZ scale H _ hν
 rw[aen] at ht
 have:=Finsupp.mem_support_iff.mp h
 omega
theorem ag8(hr:h∈afq φ l a w n):h∈aab.afq φ l a w (w+1):=by
 obtain⟨hh,hp⟩:=ag5.mp hr
 refine ag5.mpr ⟨hh,fun i=> ?_⟩
 obtain⟨P,hP,he⟩:=hp i
 refine⟨P,aab.afC.mpr (fun x hx=> ?_),he⟩
 obtain⟨ha,hw,_⟩:=afA.mp (afC.mp hP x hx)
 exact aab.afA.mpr ⟨ha,hw,by rw[aab.aen];rw[adI.ad8] at hw;omega⟩
theorem ahf(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w n:ℕ):
  ahc φ a w n≤aab.ahc φ a w (w+1):=by
 apply Submodule.map_mono
 intro F hF
 refine aab.afC.mpr (fun x hx=> ?_)
 obtain⟨ha,hw,_⟩:=afA.mp (afC.mp hF x hx)
 exact aab.afA.mpr ⟨ha,hw,by rw[aab.aen];rw[adI.ad8] at hw;omega⟩
theorem ag3(hr:h∈afq φ l a w (n+1)):
  agT E h≤ag9 φ scale scale n n:=by
 refine agU.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(ag5.mp hr).2 i
 have hv:abo scale n P:=fun x hx=>
  Nat.le_of_lt_succ (afA.mp (afC.mp hP x hx)).2.2
 exact⟨P,hv,hv,he⟩
open Plane in
theorem agY(hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hh:h≠0)(hf:f∈parts h)
  (hr:h∈afq φ l a w (n+1))(hx:Transcendental (base φ 2) (f.coeff i))
  {u:Fin r→Φ}
  (hi:LinearIndependent (IntermediateField.adjoin (base φ 2) {f.coeff i}) u):
  r*agW h f*2≤width H*n:=by
 have hc:Cut φ 2 scale (width H):=
  ag4 (by decide) (by decide) (by decide) (agS.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 simpa only[show scale 2*scale 3=2 by decide] using hc.ahg hφ (ag6 hφ hh hf (ag3 hr) i) (ahd hx hi)
open Plane in
theorem ae8[CharP Φ p](hp:aab.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:aeO φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*a<p)
  (hm:Multiplicity φ δ r)(hu:width H*n<2*r*(k+1))
  (hh:h≠0)(hr:h∈afq φ l a w (n+1)):agQ E δ h k:=by
 intro f hf he hk i
 have hz:δ (f.coeff i)=0:=by rw[←ab2,he,Polynomial.coeff_zero]
 refine agV hp hφ hn hd hv (ag7 hφ hh hf (ag8 hr) i)
  (agX hf) ht ?_ hz
 by_contra hx
 obtain⟨u,hi⟩:=hm _ hz hx
 have hw:=agY hp hφ hn hh hf hr hx hi
 rw[show r*agW h f*2=2*r*agW h f by ring] at hw
 exact hu.not_ge ((Nat.mul_le_mul_left (2*r) hk).trans hw)
end aaa.aab.agP
end
end
section
/-! A layer with a fixed divisor.
To avoid a scalar extension, take N simultaneous input rows and compare
their first few diagonal Hasse derivatives. The extra width l in the
output is independent of N. -/
noncomputable section
namespace aaa.aab.ai7
open Polynomial Finset Module
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{N l k:ℕ}{f:Φ[X]}{U Q:Submodule E Φ}
variable{V:Submodule E Φ[X]}
def diagonal(P:Fin N→Φ[X])(i:ℕ):Φ[X]:=
 ∑j,hasseDeriv i (P j)*(Polynomial.X:Φ[X])^j.val
theorem ao5(P:Fin N→Φ[X])(h:∀j,(P j).natDegree≤l)(i:ℕ):
  (diagonal P i).natDegree≤N+l:=by
 apply natDegree_sum_le_of_forall_le
 intro j _
 apply(natDegree_mul_le ..).trans
 rw[natDegree_X_pow]
 have h₁:=natDegree_hasseDeriv_le (P j) i
 have h₂:=h j
 omega
theorem atW(P:Fin N→Φ[X])(h:∀j n,(P j).coeff n∈Q)(i n:ℕ):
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
theorem u8n(P:Fin N→Φ[X])(h:∀j,(P j).natDegree≤l)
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
  rw[eq_C_of_natDegree_le_zero (h j),u8n P h (hz 0),map_zero]
 | succ l ih=>
  refine ih fun j=>natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro r hr
  by_cases he:r=l+1
  · subst r;exact u8n P h (hz _) j
  exact coeff_eq_zero_of_natDegree_lt ((h j).trans_lt (by omega))
theorem u8m(F:Φ[X])(hf:k<F.natDegree)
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
   fun P=>atW (fun j=>(P j).val)
    (fun j=>hQ _ (P j).property) _ _)
theorem u8o(F:Φ[X])(hf:k<F.natDegree)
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
  rw[coeff_eq_zero_of_natDegree_lt ((ao5 A ht i).trans_lt (by omega))]
  exact U.zero_mem
 funext j
 exact Subtype.ext (u8m F hf hu A ht (fun j=>hd _ (P j).property) hz j)
theorem azE(x y l:ℕ)(h:∀N,N*x≤(N+l+1)*y):x≤y:=by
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
 refine(azE _ ((l-k)*finrank E (Q ⧸ S)) l ?_).trans (Nat.mul_le_mul_left _ hr)
 intro N
 have h:=LinearMap.finrank_le_finrank_of_injective (u8o F hf hu hl hd hQ N)
 simp only[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
  Fintype.card_fin,smul_eq_mul] at h
 apply h.trans_eq
 change (l-k)*finrank E (Fin (N+l+1)→(Q ⧸ S))=_
 letI hz:Module.Free E (Q ⧸ S):=Module.Free.of_divisionRing E (Q ⧸ S)
 rw[Module.finrank_pi_fintype]
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
 ring
end aaa.aab.ai7
end
end
section
/-! A uniform heavy factor for a linear space of polynomial rows. -/
noncomputable section
namespace aaa.aab.ai7
open Polynomial Finset Module abm UniqueFactorizationMonoid
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{p l k:ℕ}{f g h:Φ[X]}{U Q:Submodule E Φ}
variable{V:Submodule E Φ[X]}
theorem dS4(hh:h≠0)(hi:Irreducible f)(hm:f.Monic)(hd:f∣h):
  f∈parts h:=
 Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hh).mpr ⟨hi,hm,hd⟩)
theorem dS2(hh:h≠0)(hi:Irreducible f)(hm:f.Monic)(hd:f^k∣h):
  k≤agW h f:=by
 have hr:=(dvd_iff_normalizedFactors_le_normalizedFactors
  (pow_ne_zero k hi.ne_zero) hh).mp hd
 rw[normalizedFactors_pow,normalizedFactors_irreducible hi,hm.normalize_eq_self] at hr
 simpa[agW] using Multiset.count_le_of_le f hr
theorem dS3(hf:f∈parts h)(hk:k≤agW h f):f^k∣h:=
 (pow_dvd_pow f hk).trans ⟨adu h f,(abm.join hf).symm⟩
theorem dTb(f:Φ[X]):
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
theorem dPy[CharP Φ p](hg:g≠0)(hh:h≠0)
  (h₁:g.natDegree<p)(h₂:h.natDegree<p)
  (he:derivative g*h=g*derivative h):
  g.natDegree=h.natDegree:=by
 have hm:Polynomial.X*derivative g*h=g*(Polynomial.X*derivative h):=by
  rw[mul_assoc,he,mul_left_comm]
 have hz:=congrArg (fun t:Φ[X]=>t.coeff (g.natDegree+h.natDegree)) hm
 rw[coeff_mul_add_eq_of_natDegree_le (dTb g).1 le_rfl,
   coeff_mul_add_eq_of_natDegree_le le_rfl (dTb h).1,
   (dTb g).2,(dTb h).2,coeff_natDegree,coeff_natDegree] at hz
 exact CharP.natCast_injOn_Iio Φ p h₁ h₂
  (mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hg) (leadingCoeff_ne_zero.mpr hh))
   (by linear_combination hz))
theorem dS9[CharP Φ p](hg:g≠0)(hh:h≠0)
  (h₁:g.natDegree<p)(h₂:h.natDegree<p)
  (he:derivative g*h=g*derivative h):h∣g:=by
 have hd:=dPy hg hh h₁ h₂ he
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
 have:=dPy hz hh (hl'.trans h₁) h₂ hq
 omega
def minors(h g:Φ[X]):Φ[X]:=derivative h*g-h*derivative g
def a6w(h g:Φ[X])(a:E):=h+C (algebraMap E Φ a)*g
theorem dS6(h g:Φ[X])(a:E):minors (a6w h g a) g=minors h g:=by
 rw[minors,minors,a6w,map_add,derivative_mul,derivative_C]
 ring
theorem dS7(hn:minors h g≠0)(a:E):a6w h g a≠0:=by
 intro hz
 apply hn
 rw[←dS6 h g a,hz]
 simp[minors]
theorem dTa(F P G:Φ[X])(hf:F^2∣P):F∣minors P G:=by
 obtain⟨W,rfl⟩:=hf
 rw[minors,pow_two,derivative_mul,derivative_mul]
 exact dvd_sub
  (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left (dvd_add
   (dvd_mul_left ..) (dvd_mul_right ..)) _) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)) _)
  (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _)
def agl(h:Φ[X])(k:ℕ):=(parts h).filter (fun f=>f^(k+1)∣h)
theorem dS8{a b:E}(hne:a≠b)(ha:f∣a6w h g a)
  (hb:f∣a6w h g b):f∣g:=by
 have hu:IsUnit (C (algebraMap E Φ (a-b))):=isUnit_C.mpr
  (isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero (algebraMap E Φ)).mpr (sub_ne_zero.mpr hne)))
 apply hu.dvd_mul_left.mp
 rw[map_sub,map_sub,sub_mul]
 simpa only[a6w,add_sub_add_left_eq_sub] using dvd_sub ha hb
theorem dS5[Infinite E](hk:0<k)(hn:minors h g≠0):
  ∃a:E, ∀f∈agl (a6w h g a) k,f^(k+1)∣g:=by
 by_contra! hx
 choose u hu hv using hx
 have hmap:Set.MapsTo u Set.univ (parts (minors h g):Set Φ[X]):=by
  intro a _
  obtain⟨ha,hb⟩:=mem_filter.mp (hu a)
  obtain⟨hi,hm,_⟩:=good (dS7 hn a) ha
  apply dS4 hn hi hm
  rw[←dS6 h g a]
  exact dTa _ _ _ ((pow_dvd_pow _ (show 2≤k+1 by omega)).trans hb)
 obtain⟨a,_,b,_,hne,he⟩:=Set.infinite_univ.exists_ne_map_eq_of_mapsTo hmap
  (Finset.finite_toSet _)
 exact hv a (dS8 hne (mem_filter.mp (hu a)).2 (by rw[he];exact(mem_filter.mp (hu b)).2))
theorem common[Infinite E][CharP Φ p](hk:0<k)(hp:l<p)
  (hl:∀P∈V,Polynomial.natDegree P≤l)(hv:∃P∈V,P≠0):
  ∃P∈V,P≠0∧ ∀f∈parts P,k<agW P f→ ∀G∈V,f^(k+1)∣G:=by
 have ex:∃n, ∃P∈V,P≠0∧(agl P k).card=n:=by
  obtain⟨P,hP,hz⟩:=hv
  exact⟨_,P,hP,hz,rfl⟩
 obtain⟨P,hP,hz,hd⟩:=Nat.find_spec ex
 refine⟨P,hP,hz,?_⟩
 intro f hf hm G hG
 by_cases hg:G=0
 · rw[hg];exact dvd_zero _
 by_cases hn:minors P G=0
 · have hdiv:=dS9 hg hz ((hl G hG).trans_lt hp) ((hl P hP).trans_lt hp)
    (by rw[mul_comm,mul_comm G];exact(sub_eq_zero.mp hn).symm)
   exact(dS3 hf hm).trans hdiv
 obtain⟨a,ha⟩:=dS5 (E:=E) hk hn
 have hsub:agl (a6w P G a) k⊆agl P k:=by
  intro u hu
  obtain⟨hc,hd⟩:=mem_filter.mp hu
  obtain⟨hi,hm,_⟩:=good (dS7 hn a) hc
  have ht:u^(k+1)∣P:=by
   have hs:=dvd_sub hd (dvd_mul_of_dvd_right (ha u hu) (C (algebraMap E Φ a)))
   simpa only[a6w,add_sub_cancel_right] using hs
  exact mem_filter.mpr ⟨dS4 hz hi hm ((dvd_pow_self _ (by omega)).trans ht),ht⟩
 have hv':a6w P G a∈V:=by
  have hc:=V.smul_mem a hG
  rw[Algebra.smul_def,Polynomial.algebraMap_apply] at hc
  exact V.add_mem hP hc
 have he:=Finset.eq_of_subset_of_card_le hsub (hd.le.trans
  (Nat.find_min' ex ⟨_,hv',dS7 hn a,rfl⟩))
 exact ha _ (by rw[he];exact mem_filter.mpr ⟨hf,dS3 hf hm⟩)
theorem narrow[Infinite E][CharP Φ p][Module.Finite E Q][Module.Finite E V]
  (hU:U≤Q)(hk:0<k)(hp:l<p)
  (hl:∀P∈V,Polynomial.natDegree P≤l)
  (hQ:∀P:Φ[X],P∈V→ ∀n,P.coeff n∈Q)
  (he:∀P∈V,P≠0→ ∃f∈parts P,k<agW P f ∧
   ∀R:Φ[X],R≠0→(∀n,R.coeff n∈U)→f∈parts R→agW R f≤k):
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
   have hpart:=dS4 hn hi hmon ((dvd_pow_self _ (by omega)).trans hd)
   exact(hu R hn hr hpart).not_gt (dS2 hn hi hmon hd)
 push Not at hv
 have hv':V=⊥ := eq_bot_iff.mpr (fun P hP=>by rw[hv P hP];exact Submodule.zero_mem _)
 subst V
 simp
end aaa.aab.ai7
end
end
section
/-! Rank of a (1,2) slice and its contribution after removal of a common factor. -/
namespace aaa.aab.agP
open Finset Module aae Biv adI aap.aiH MvPolynomial aaf Gauge abm abk.Geometry abk.agR
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b u w i j t z n k q r l p:ℕ}{f h:Polynomial Φ}
def stop(q r k:ℕ):=(2*r*(k+1)-1)/q
def drop(a w b u q r k:ℕ):=
 let n:=stop q r k
 «prefix» a w (n+1) - «prefix» (a-b) (w-u) (n+1-q)
def left(a w b u q r l k:ℕ):=
 (l-k)*(aiJ a w-aiJ (a-b) (w-u)-drop a w b u q r k)
theorem aiN(hq:0<q)(hr:0<r)(k:ℕ):q*stop q r k<2*r*(k+1):=by
 have h:=Nat.mul_div_le (2*r*(k+1)-1) q
 unfold stop
 have h0:0<2*r*(k+1):=by positivity
 omega
theorem aiL(hp:aab.principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ha:w≤a)(hw:w-idx H≤a-H.totalDegree)(r k:ℕ):
  finrank E (ahc φ a w (stop (width H) r k+1)) =
    drop a w H.totalDegree (idx H) (width H) r k:=by
 have hc:=ah4 hp hh hb hu (stop (width H) r k+1)
 rw[aic hw,aic ha] at hc
 dsimp only[drop]
 omega
theorem aiM(hp:aab.principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ha:w≤a)(hw:w-idx H≤a-H.totalDegree):
  finrank E (aab.ahc φ a w (w+1)) =
    aiJ a w-aiJ (a-H.totalDegree) (w-idx H):=by
 have hs:aab.aha (a-H.totalDegree) (w-idx H) (w+1-aab.width H) =
   aab.aha (a-H.totalDegree) (w-idx H) (w-idx H+1):=by
  have hu':=aab.ahg H
  ext ν
  rw[aab.afA,aab.afA,aab.aen,adI.ad8]
  omega
 have hc:=aab.ah4 hp hh hb hu (w+1)
 rw[hs,aap.aiO hw,aap.aiO ha] at hc
 omega
theorem aiI(hp:aab.principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ha:w≤a)(hw:w-idx H≤a-H.totalDegree)(r l k:ℕ):
  (l-k)*(finrank E (aab.ahc φ a w (w+1)) -
   finrank E (ahc φ a w (stop (width H) r k+1))) =
   left a w H.totalDegree (idx H) (width H) r l k:=by
 rw[aiM hp hh hb hu ha hw,aiL hp hh hb hu ha hw,left]
open Plane in
theorem aiK(hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hh:h≠0)(hf:f∈parts h)(hr:0<r)
  (hroof:h∈afq φ l a w (stop (width H) r k+1))
  (hx:Transcendental (base φ 2) (f.coeff i))
  {v:Fin r→Φ}
  (hi:LinearIndependent (IntermediateField.adjoin (base φ 2) {f.coeff i}) v):
  agW h f≤k:=by
 have hq:=ahh (show pderiv 3 H≠0 by intro he;exact hn (by rw[he,map_zero]))
 have hlt:=aiN (q:=width H) (by omega) hr k
 have hc:=agY hp hφ hn hh hf hroof hx hi
 by_contra! hg
 rw[show r*agW h f*2=2*r*agW h f by ring] at hc
 exact hlt.not_ge ((Nat.mul_le_mul_left (2*r) hg).trans hc)
theorem aiP(hd:H.degreeOf 3=2):
  4≤width H∧2*width H≤aab.width H+2:=by
 have h3:∃ν∈H.support,ν 3=2:=by
  have hv:(3:Coord)∈H.vars:=mem_vars_iff_degreeOf_ne_zero.mpr (by omega)
  obtain⟨v,hv,_⟩:=(mem_vars_iff_mem_support 3).mp hv
  obtain⟨ν,hν,he⟩:=H.support.exists_mem_eq_sup ⟨v,hv⟩ (fun x=>x 3)
  refine⟨ν,hν,?_⟩
  rw[degreeOf_eq_sup,he] at hd;exact hd
 constructor
 · obtain⟨ν,hν,he⟩:=h3
   have ht:tail ν≤width H:=agZ scale H _ hν
   rw[aen] at ht
   omega
 · obtain⟨v,hv,_⟩:=h3
   obtain⟨ν,hν,he⟩:=H.support.exists_mem_eq_sup ⟨v,hv⟩ (fun x=>Finsupp.weight scale x)
   have hw:width H=tail ν:=he
   have ht:aab.tail ν≤aab.width H:=agZ aab.scale H _ hν
   have hu:ν 3≤H.degreeOf 3:=monomial_le_degreeOf 3 hν
   rw[hw,aen]
   rw[aab.aen] at ht
   omega
theorem aiQ(hd:H.degreeOf 3=2)(hn:∀ν∈H.support,ν 3=2→ν 2=0):
  4≤width H∧width H≤ max 4 ((aab.width H+1)/2):=by
 refine⟨(aiP hd).1,Finset.sup_le fun ν hν=> ?_⟩
 change tail ν≤_
 have ht:aab.tail ν≤aab.width H:=agZ aab.scale H _ hν
 have hu:ν 3≤H.degreeOf 3:=monomial_le_degreeOf 3 hν
 have hv:=hn ν hν
 rw[aen]
 rw[aab.aen] at ht
 omega
end aaa.aab.agP
end
section
/-! Turning either a heavy-factor witness or a failure of Guarded
into a rank bound for a polynomial layer. -/
noncomputable section
namespace aaa.aab.ai7
open Finset Module aae Plane abm Gauge aaf MvPolynomial abk.Geometry abk.agR
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a w n i p l k r:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
def Witness(φ:MvPolynomial Coord E →ₐ[E] Φ)(r k:ℕ)(h:Polynomial Φ):=
 ∃f∈parts h,k<agW h f ∧
  ∃i,Transcendental (base φ 2) (f.coeff i) ∧
   ∃v:Fin r→Φ,LinearIndependent (IntermediateField.adjoin (base φ 2) {f.coeff i}) v
theorem witness[CharP Φ p](hp:principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:aeO φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*a<p)
  (hm:Multiplicity φ δ r)(hh:h≠0)(hr:h∈afq φ l a w (w+1))
  (hb:¬agQ E δ h k):Witness φ r k h:=by
 unfold agQ at hb
 push Not at hb
 obtain⟨f,hf,he,hk,i,hi⟩:=hb
 have hz:δ (f.coeff i)=0:=by rw[←ab2,he,Polynomial.coeff_zero]
 have hx:Transcendental (base φ 2) (f.coeff i):=fun ha=>
  hi (agV hp hφ hn hd hv (ag7 hφ hh hf hr i) (agX hf) ht ha hz)
 exact⟨f,hf,hk,i,hx,hm _ hz hx⟩
theorem rows[CharP Φ p](hk:0<k)(hl:l<p)(hv:V≤afq φ l a w (w+1))
  (hw:∀P∈V,P≠0→ Witness φ r k P)
  {U:Submodule E Φ}(hu:U≤ahc φ a w (w+1))
  (hn:∀R:Polynomial Φ,R≠0→(∀n,R.coeff n∈U)→ ¬Witness φ r k R):
  finrank E V≤(l-k)*(finrank E (ahc φ a w (w+1))-finrank E U):=by
 letI:Module.Finite E V:=Submodule.finiteDimensional_of_le hv
 refine narrow hu hk hl (fun _ h=>(ag5.mp (hv h)).1)
  (fun _ h=>(ag5.mp (hv h)).2) ?_
 intro P hP hz
 obtain⟨f,hf,hd,hi⟩:=hw P hP hz
 refine⟨f,hf,hd,?_⟩
 intro R hR hR' hf'
 by_contra! he
 exact hn R hR hR' ⟨f,hf',he,hi⟩
theorem angle[CharP Φ p](hk:0<k)(hl:l<p)(hr:0<r)
  (hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ha:w≤a)
  (hw:w-idx H≤a-H.totalDegree)(hv:V≤afq φ l a w (w+1))
  (hwit:∀P∈V,P≠0→ Witness φ r k P):
  finrank E V≤agP.left a w H.totalDegree (idx H) (agP.width H) r l k:=by
 rw[←agP.aiI hp hh hb hu ha hw]
 refine rows hk hl hv hwit (agP.ahf ..) ?_
 rintro R hR hmem ⟨f,hf,hd,i,hx,v,hi⟩
 exact hd.not_ge (agP.aiK (a:=a) (w:=w) (l:=R.natDegree)
  hp hφ hn hR hf hr (ag5.mpr ⟨le_rfl,hmem⟩) hx hi)
theorem agv[CharP Φ p](hk:0<k)(hl:l<p)
  (hp:principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hnw:n≤w)(hnr:width H*n<6*r*(k+1))
  (hv:V≤afq φ l a w (w+1))
  (hwit:∀P∈V,P≠0→ Witness φ r k P):
  finrank E V≤(l-k)*(finrank E (ahc φ a w (w+1)) -
    finrank E (ahc φ a w (n+1))):=by
 refine rows hk hl hv hwit (ah8 _ _ _ (Nat.add_le_add_right hnw _)) ?_
 rintro R hR hmem ⟨f,hf,hd,i,hx,v,hi⟩
 have hr:R∈afq φ R.natDegree a w (n+1):=ag5.mpr ⟨le_rfl,hmem⟩
 have hc:Cut φ 2 aab.scale (aab.width H):=
  ag4 (by decide) (by decide) (by decide) (agS.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.ahg hφ (ag6 hφ hR hf (ag3 hr) i) (ahd hx hi)
 change r*agW R f*(2*3)≤_ at hw
 rw[show r*agW R f*(2*3)=6*r*agW R f by ring] at hw
 exact hnr.not_ge ((Nat.mul_le_mul_left (6*r) hd).trans hw)
end aaa.aab.ai7
end
end
section
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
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
def dfj(Q:Submodule E Φ)(f:Φ[X]):Submodule E Φ where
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
theorem dfk:dfj Q f≤Q:=by
 rintro x ⟨d,P,hP,hf,hp,rfl⟩
 exact hP _
theorem dfl(hm:∀u∈Q,∀v∈S,u*v∈U)
  {x y:Φ}(hx:x∈dfj Q f)(hy:y∈S):x*y∈dfj U f:=by
 obtain⟨d,P,hP,hf,hp,rfl⟩:=hx
 refine⟨d,P*C y,?_,dvd_mul_of_dvd_left hf _,natDegree_mul_le.trans ?_,?_⟩
 · intro n;rw[coeff_mul_C];exact hm _ (hP _) _ hy
 · simpa only[natDegree_C,add_zero] using hp
 rw[coeff_mul_C]
theorem separate(h:Disjoint (dfj Q f) S)
  (P:Φ[X])(hP:∀n,P.coeff n∈S)(hQ:S≤Q)(hd:f∣P):P=0:=by
 have hh:P.coeff P.natDegree∈dfj Q f:=
  ⟨P.natDegree,P,fun n=>hQ (hP n),hd,le_rfl,rfl⟩
 have he:=Submodule.disjoint_def.mp h _ hh (hP P.natDegree)
 rwa[coeff_natDegree,leadingCoeff_eq_zero] at he
end aaa.aab.bFZ
end
end
section
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open abk.Geometry abk.agR
open aaa.aae abk.Geometry abk.agR
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
abbrev face(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ) (a w:ℕ):=ahc φ a w (w+1)
theorem boxed(ha:H.totalDegree≤a)(hw:idx H≤w):
  φ H∈face φ a w:=by
 refine⟨H,?_,rfl⟩
 by_cases h:H=0
 · rw[h];exact Submodule.zero_mem _
 exact(ah0 h).mpr ⟨ha,hw,Nat.lt_succ_of_le ((ahg _).trans hw)⟩
theorem dfr{x:Φ}(hx:x∈face φ a w):
  ∃P,φ P=x∧P.totalDegree≤a∧idx P≤w:=by
 obtain⟨P,hP,hx⟩:=hx
 refine⟨P,hx,?_⟩
 by_cases h:P=0
 · rw[h];simp[idx,MvPolynomial.weightedTotalDegree]
 obtain⟨ha,hw,_⟩:=(ah0 h).mp hP
 exact⟨ha,hw⟩
theorem face_mono(ha:a≤a')(hw:w≤w'):face φ a w≤face φ a' w':=by
 intro x hx
 obtain⟨P,rfl,hP,hQ⟩:=dfr hx
 exact boxed (hP.trans ha) (hQ.trans hw)
theorem deU(x:Φ)(hx:x∈face φ a w)(y:Φ)(hy:y∈face φ a' w'):
  x*y∈face φ (a+a') (w+w'):=by
 obtain⟨P,rfl,hP,hQ⟩:=dfr hx
 obtain⟨R,rfl,hR,hS⟩:=dfr hy
 rw[←map_mul]
 by_cases hp:P=0
 · simp[hp]
 by_cases hr:R=0
 · simp[hr]
 apply boxed
 · rw[MvPolynomial.totalDegree_mul_of_isDomain hp hr]
   exact Nat.add_le_add hP hR
 rw[idx,aia _ hp hr]
 exact Nat.add_le_add hQ hS
theorem dfp:face φ a w≠ ⊥ := by
 have h:φ 1∈face φ a w:=boxed (by simp) (by simp[idx,MvPolynomial.weightedTotalDegree])
 intro hh
 simpa[hh] using h
end aaa.aab.bFZ
end
end
section
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
variable{ι κ:Type} [Fintype ι][Fintype κ]{P:ι→Φ[X]}{G:κ→Φ[X]}
def aAS(P:ι→Φ[X])(c:ι→Fin N→E):Φ[X]:=
 ∑i, ∑j,c i j•(P i*Polynomial.X^j.val)
def deW(E:Type)[Field E][Algebra E Φ](f:Φ[X])(P:ι→Φ[X]):=
 ∀N:ℕ, ∀c:ι→Fin N→E,f∣aAS P c→ ∀i j,c i j=0
theorem dfd(P:ι→Φ[X])(G:κ→Φ[X])(c:ι ⊕ κ→Fin N→E):
  aAS (Sum.elim P G) c =
  aAS P (fun i=>c (.inl i))+aAS G (fun i=>c (.inr i)):=by
 simp[aAS,Fintype.sum_sum_type]
theorem dfe{c:ι→Fin N→E}(h:∀i j,c i j=0):aAS P c=0:=by
 simp[aAS,h]
theorem dfa(hp:deW E f P)(hg:deW E 0 G)
  (hd:∀i,f∣G i):deW E 0 (Sum.elim P G):=by
 intro N c h
 rw[zero_dvd_iff,dfd] at h
 have hm:f∣aAS G (fun i=>c (.inr i)):=by
  apply Finset.dvd_sum
  intro i _
  apply Finset.dvd_sum
  intro j _
  rw[Algebra.smul_def]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hd i) _) _
 have h₁:=hp N (fun i=>c (.inl i)) (by rw[eq_neg_of_add_eq_zero_left h];exact dvd_neg.mpr hm)
 rw[dfe h₁,zero_add] at h
 rintro (i|i)
 · exact h₁ i
 exact hg N (fun i=>c (.inr i)) (zero_dvd_iff.mpr h) i
theorem dfc(g:Φ[X])(c:ι→Fin N→E):
  aAS (fun i=>g*P i) c=g*aAS P c:=by
 simp only[aAS,Finset.mul_sum,mul_assoc,mul_smul_comm]
theorem dfb{z:Φ}(hz:z≠0)(hf:f≠0)
  (hp:deW E f P)(hg:deW E (f^k) G):
  deW E (f^(k+1)) (Sum.elim P (fun i=>(f*C z)*G i)):=by
 intro N c h
 rw[dfd,dfc,pow_succ',mul_assoc f] at h
 have ht:=(dvd_mul_right f (f^k)).trans h
 have h₁:=hp N (fun i=>c (.inl i))
  (by simpa using dvd_sub ht (dvd_mul_right f (C z*aAS G (fun i=>c (.inr i)))))
 rw[dfe h₁,zero_add] at h
 have h₂:=(mul_dvd_mul_iff_left hf).mp h
 have h₃:f^k∣aAS G (fun i=>c (.inr i)):=by
  have hx:=dvd_mul_of_dvd_left h₂ (C z⁻¹)
  rwa[mul_comm _ (C z⁻¹),←mul_assoc,←map_mul,inv_mul_cancel₀ hz,map_one,one_mul] at hx
 rintro (i|i)
 · exact h₁ i
 exact hg N (fun i=>c (.inr i)) h₃ i
end aaa.aab.bFZ
end
end
section
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
variable{ι κ:Type} [Fintype ι][Fintype κ]{P:ι→Φ[X]}{G:κ→Φ[X]}
theorem deZ(hp:deW E 0 P)(N:ℕ):
  LinearIndependent E (fun i:ι×Fin N=>P i.1*Polynomial.X^i.2.val):=by
 apply Fintype.linearIndependent_iff.mpr
 intro c h
 rw[Fintype.sum_prod_type] at h
 have hh:=hp N (fun i j=>c (i,j)) (zero_dvd_iff.mpr h)
 exact fun i=>hh i.1 i.2
def aEe(Q:Submodule E Φ)(l:ℕ):Submodule E Φ[X] where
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
def record(Q:Submodule E Φ)(l:ℕ):aEe Q l →ₗ[E] (Fin (l+1)→Q) where
 toFun P j:=⟨P.val.coeff j.val,P.property.1 _⟩
 map_add' P H:=by funext i;apply Subtype.ext;exact coeff_add ..
 map_smul' a P:=by funext i;apply Subtype.ext;exact Polynomial.coeff_smul ..
theorem deY:Function.Injective (record Q l):=by
 rw[←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
 intro P hp
 apply Subtype.ext
 change P.val=0
 ext i
 rw[coeff_zero]
 by_cases hi:i<l+1
 · exact congrArg Subtype.val (congrFun hp ⟨i,hi⟩)
 exact coeff_eq_zero_of_natDegree_lt (P.property.2.trans_lt (by omega))
theorem deX[Module.Finite E Q](hp:deW E 0 P)
  (hq:∀i,Within Q (P i)):Fintype.card ι≤finrank E Q:=by
 let l:=Finset.univ.sup (fun i=>(P i).natDegree)
 refine azE _ _ l ?_
 intro N
 have hb:∀i:ι×Fin N,P i.1*Polynomial.X^i.2.val∈aEe Q (N+l):=by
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
 let v:ι×Fin N→aEe Q (N+l):=fun i=>⟨_,hb i⟩
 have hv:LinearIndependent E v:=
  LinearIndependent.of_comp (aEe Q (N+l)).subtype (deZ hp N)
 have hm:=(hv.map' (record Q (N+l)) (LinearMap.ker_eq_bot.mpr deY)).fintype_card_le_finrank
 rw[Fintype.card_prod,Fintype.card_fin,mul_comm] at hm
 simpa only[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
  Fintype.card_fin,smul_eq_mul] using hm
end aaa.aab.bFZ
end
end
section
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
variable{ι κ:Type} [Fintype ι][Fintype κ]{P:ι→Φ[X]}{G:κ→Φ[X]}
theorem dfm{v:ι→Φ}(h:LinearIndependent E v)
  (ht:∀i,(P i).natDegree≤d)(htop:∀i,(P i).coeff d=v i):
  deW E 0 P:=by
 intro N
 induction N with
 | zero=>intro c _ i j;exact Fin.elim0 j
 | succ N ih=>
  intro c hc
  rw[zero_dvd_iff] at hc
  let u:=fun i (j:Fin N)=>c i (Fin.castSucc j)
  have hs:aAS P u + ∑i,c i (Fin.last N)•(P i*Polynomial.X^N)=0:=by
   simpa only[aAS,Fin.sum_univ_castSucc,Finset.sum_add_distrib,Fin.val_last,
    Fin.val_castSucc,u] using hc
  have h0:(aAS P u).coeff (d+N)=0:=by
   simp only[aAS,Polynomial.finsetSum_coeff,Polynomial.coeff_smul]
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
theorem dfn[Module.Finite E Q](f:Φ[X]):
  ∃P:Fin (finrank E (dfj Q f))→Φ[X],
   deW E 0 P∧(∀i,Within Q (P i))∧ ∀i,f∣P i:=by
 letI:Module.Finite E (dfj Q f):=Submodule.finiteDimensional_of_le dfk
 let B:=Module.finBasis E (dfj Q f)
 let v:=(dfj Q f).subtype ∘ B
 have hb:LinearIndependent E v:=B.linearIndependent.map' _
  (LinearMap.ker_eq_bot.mpr (dfj Q f).subtype_injective)
 have hv:∀i,∃d,Flag Q f d (v i):=fun i=>(B i).property
 choose d hd using hv
 let A:=Finset.univ.sup d
 have hw:=fun i=>(hd i).extend (show d i≤A from Finset.le_sup (Finset.mem_univ i))
 unfold Flag at hw
 choose P hp hf ht hh using hw
 exact⟨P,dfm hb ht hh,hp,hf⟩
end aaa.aab.bFZ
end
end
section
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
variable{ι κ:Type} [Fintype ι][Fintype κ]{P:ι→Φ[X]}{G:κ→Φ[X]}
open Plane.bcB
theorem dfu[Fact (Irreducible f)]{v:ι→Φ}
  (ht:Transcendental E (AdjoinRoot.root f))
  (hi:LinearIndependent (bcD E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i))):
  deW E f (fun i=>C (v i)):=by
 intro N c hc
 let K:=bcD E f
 let x:K:=⟨AdjoinRoot.root f,IntermediateField.mem_adjoin_simple_self E _⟩
 let p:ι→ Polynomial E:=fun i=> ∑j,C (c i j)*Polynomial.X^j.val
 let t (i:ι):=aeval x (p i)
 have hval (i:ι):algebraMap K (AdjoinRoot f) (t i) =
   aeval (AdjoinRoot.root f) (p i):=by
  simp only[t,p,map_sum,map_mul,aeval_C,map_pow,aeval_X,←IsScalarTower.algebraMap_apply]
  rfl
 have hsum: ∑i,t i•algebraMap Φ (AdjoinRoot f) (v i)=0:=by
  have hh:=AdjoinRoot.mk_eq_zero.mpr hc
  rw[aAS,map_sum] at hh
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
end aaa.aab.bFZ
end
end
section
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open aae abk.Geometry abk.agR
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
def dfx(Q:Submodule E Φ)(f:Φ[X])(r:ℕ):Prop:=
 ∃(ι:Type) (_inst:Fintype ι) (P:ι→Φ[X]),Fintype.card ι=r ∧
  deW E f P∧ ∀i,Within Q (P i)
theorem dfx.bound[Module.Finite E Q](hs:dfx Q f r):
  finrank E (dfj Q f)+r≤finrank E Q:=by
 obtain⟨ι,hι,P,hc,hp,hq⟩:=hs
 obtain⟨G,hg,hG,hd⟩:=dfn (Q:=Q) f
 have hu:∀i,Within Q (Sum.elim P G i):=by
  rintro (i|i)
  · exact hq i
  exact hG i
 have hw:=deX (dfa hp hg hd) hu
 rwa[Fintype.card_sum,Fintype.card_fin,hc,add_comm] at hw
theorem dfz{z:Φ}(hz:z≠0)(hf:f≠0)(hB:Within (face φ d d) (f*C z))
  (hS:dfx (face φ a w) f r)(m:ℕ):
  dfx (face φ (d*m+a) (d*m+w)) (f^m) (m*r):=by
 induction m with
 | zero=>
  refine⟨Fin 0,inferInstance,fun _=>0,by simp,?_,?_⟩
  · intro N c h i;exact Fin.elim0 i
  intro i;exact Fin.elim0 i
 | succ m ih=>
  obtain⟨ι,hι,P,hc,hp,hq⟩:=hS
  obtain⟨κ,hκ,G,hn,hg,hv⟩:=ih
  refine⟨ι ⊕ κ,inferInstance,_,?_,dfb hz hf hp hg,?_⟩
  · rw[Fintype.card_sum,hc,hn,Nat.succ_mul,add_comm]
  rintro (i|i)
  · intro j
    exact face_mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (hq i j)
  · change Within (face φ (d*(m+1)+a) (d*(m+1)+w)) ((f*C z)*G i)
    rw[Nat.mul_succ,Nat.add_comm (d*m),Nat.add_assoc,Nat.add_assoc]
    exact hB.mult (hv i) deU
open Plane.bcB
theorem dfA[Fact (Irreducible f)]{v:Fin r→Φ}
  (ht:Transcendental E (AdjoinRoot.root f))
  (hi:LinearIndependent (bcD E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i)))
  (hv:∀i,v i∈face φ a w):dfx (face φ a w) f r:=by
 refine⟨Fin r,inferInstance,_,Fintype.card_fin r,dfu ht hi,?_⟩
 intro i n
 rw[coeff_C]
 split
 · exact hv _
 exact Submodule.zero_mem _
end aaa.aab.bFZ
end
end
section
/-! Exact leading terms for four-variable degree and weight boxes modulo one relation. -/
noncomputable section
namespace aaa.aab.bFZ
open MvPolynomial Finset Module abk.Geometry abk.agR aae adI aeP Biv
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
local notation "A₄" => MvPolynomial (Fin 4) E
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{x:Fin 4→E}
 {S T U:Submodule E Φ}
variable{a b u w A W m n r:ℕ}
def volume(b u A W:ℕ):=18*u*A*W^2+6*b*W^3-11*u*W^3
def slope(b u A W a w:ℕ):=
 6*u*W^2*a+(12*u*A*W+6*b*W^2-11*u*W^2)*w
def size(φ:A₄ →ₐ[E] Φ)(a w:ℕ):=finrank E (ahc φ a w (w+1))
theorem dGu(a w r:ℕ)(hr:w<r):(aha a w r).card=aHc a w:=by
 unfold aha aHc
 rw[filter_eq_self.mpr]
 intro x hx
 have hh:=(entry.mp hx).2.1
 rw[ad8] at hh
 rw[aen]
 omega
theorem size_add(hp:principal φ H)(hn:H≠0)
  (hb:H.totalDegree≤a)(hu:idx H≤w):
  size φ a w+aHc (a-H.totalDegree) (w-idx H)=aHc a w:=by
 have hw:=ahg H
 have he:=ah4 hp hn hb hu (w+1)
 rwa[dGu _ _ _ (by omega),dGu _ _ _ (by omega)] at he
private theorem dGj(n:ℕ):
  6*aqb 3 n=(n+1)*(n+2)*(n+3):=by
 have he:=Nat.descFactorial_eq_factorial_mul_choose (n+3) 3
 have hh:=ari 3 n
 unfold arh at hh
 rw[show aqb 3 n=(n+3).choose 3 from by exact_mod_cast hh,
  ←show Nat.factorial 3=6 by decide,←he]
 rw[Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
  Nat.descFactorial_zero,show n+3-2=n+1 by omega,show n+3-1=n+2 by omega,Nat.sub_zero]
 ring
private theorem dGk(n:ℕ):
  24*aqb 4 n=(n+1)*(n+2)*(n+3)*(n+4):=by
 have he:=Nat.descFactorial_eq_factorial_mul_choose (n+4) 4
 have hh:=ari 4 n
 unfold arh at hh
 rw[show aqb 4 n=(n+4).choose 4 from by exact_mod_cast hh,
  ←show Nat.factorial 4=24 by decide,←he]
 rw[Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
  Nat.descFactorial_succ,Nat.descFactorial_zero,show n+4-3=n+1 by omega,
  show n+4-2=n+2 by omega,show n+4-1=n+3 by omega,Nat.sub_zero]
 ring
def dGl(w:ℕ):=24*w^3+252*w^2+792*w
def dGm(w:ℕ):=11*w^4+118*w^3+384*w^2
private theorem dGh(q r s t:ℕ):
  atu (arv 3 [(r,0),(s,0),(t,0)] (q+4)) =
  aqb 3 (q+4)*r+(aqb 3 (q+3)*s+aqb 3 (q+2)*t):=by
 rw[arw]
 simp only[arY,show q+4-1=q+3 by omega,show q+3-1=q+2 by omega,
  ite_eq_right (show q+4≠0 by omega),ite_eq_right (show q+3≠0 by omega),
  ite_eq_right (show q+2≠0 by omega),quiet,atu,aax,ap2,add_zero,mul_zero,Nat.sub_zero]
private theorem dGi(q r s t u:ℕ):
  atu (arv 4 [(r,0),(s,0),(t,0),(u,0)] (q+4)) =
  aqb 4 (q+4)*r+(aqb 4 (q+3)*s+(aqb 4 (q+2)*t+aqb 4 (q+1)*u)):=by
 rw[arw]
 simp only[arY,show q+4-1=q+3 by omega,show q+3-1=q+2 by omega,show q+2-1=q+1 by omega,
  ite_eq_right (show q+4≠0 by omega),ite_eq_right (show q+3≠0 by omega),
  ite_eq_right (show q+2≠0 by omega),ite_eq_right (show q+1≠0 by omega),
  quiet,atu,aax,ap2,add_zero,mul_zero,Nat.sub_zero]
private theorem dGo(q:ℕ):
  864*asS 0 (6*(q+4)+0)=dGl (6*(q+4)+0)+864 ∧
  864*asS 1 (6*(q+4)+0)+27=dGm (6*(q+4)+0)+432*(6*(q+4)+0)+27:=by
 have hd:(6*(q+4)+0)/6=q+4:=by omega
 have hm:(6*(q+4)+0)%6=0:=by omega
 constructor
 · rw[asS,hd,hm]
   simp only[ata,arS,Nat.reduceAdd,dGh,dGi]
   unfold dGl
   linear_combination (norm:=ring) 144*dGj (q+4)+2736*dGj (q+3)+2304*dGj (q+2)
 · rw[asS,hd,hm]
   simp only[ata,arS,Nat.reduceAdd,dGh,dGi]
   unfold dGm
   linear_combination (norm:=ring) 0*dGk (q+4)+2340*dGk (q+3)+8820*dGk (q+2)+3096*dGk (q+1)
private theorem dGp(q:ℕ):
  864*asS 0 (6*(q+4)+1)=dGl (6*(q+4)+1)+660 ∧
  864*asS 1 (6*(q+4)+1)+27=dGm (6*(q+4)+1)+346*(6*(q+4)+1)+32:=by
 have hd:(6*(q+4)+1)/6=q+4:=by omega
 have hm:(6*(q+4)+1)%6=1:=by omega
 constructor
 · rw[asS,hd,hm]
   simp only[ata,arS,Nat.reduceAdd,dGh,dGi]
   unfold dGl
   linear_combination (norm:=ring) 288*dGj (q+4)+3312*dGj (q+3)+1584*dGj (q+2)
 · rw[asS,hd,hm]
   simp only[ata,arS,Nat.reduceAdd,dGh,dGi]
   unfold dGm
   linear_combination (norm:=ring) 36*dGk (q+4)+3492*dGk (q+3)+8784*dGk (q+2)+1944*dGk (q+1)
private theorem dGq(q:ℕ):
  864*asS 0 (6*(q+4)+2)=dGl (6*(q+4)+2)+672 ∧
  864*asS 1 (6*(q+4)+2)+27=dGm (6*(q+4)+2)+368*(6*(q+4)+2)+91:=by
 have hd:(6*(q+4)+2)/6=q+4:=by omega
 have hm:(6*(q+4)+2)%6=2:=by omega
 constructor
 · rw[asS,hd,hm]
   simp only[ata,arS,Nat.reduceAdd,dGh,dGi]
   unfold dGl
   linear_combination (norm:=ring) 576*dGj (q+4)+3600*dGj (q+3)+1008*dGj (q+2)
 · rw[asS,hd,hm]
   simp only[ata,arS,Nat.reduceAdd,dGh,dGi]
   unfold dGm
   linear_combination (norm:=ring) 144*dGk (q+4)+4824*dGk (q+3)+8172*dGk (q+2)+1116*dGk (q+1)
private theorem dGr(q:ℕ):
  864*asS 0 (6*(q+4)+3)=dGl (6*(q+4)+3)+756 ∧
  864*asS 1 (6*(q+4)+3)+27=dGm (6*(q+4)+3)+378*(6*(q+4)+3)+0:=by
 have hd:(6*(q+4)+3)/6=q+4:=by omega
 have hm:(6*(q+4)+3)%6=3:=by omega
 constructor
 · rw[asS,hd,hm]
   simp only[ata,arS,Nat.reduceAdd,dGh,dGi]
   unfold dGl
   linear_combination (norm:=ring) 1008*dGj (q+4)+3600*dGj (q+3)+576*dGj (q+2)
 · rw[asS,hd,hm]
   simp only[ata,arS,Nat.reduceAdd,dGh,dGi]
   unfold dGm
   linear_combination (norm:=ring) 360*dGk (q+4)+6228*dGk (q+3)+7092*dGk (q+2)+576*dGk (q+1)
private theorem dGs(q:ℕ):
  864*asS 0 (6*(q+4)+4)=dGl (6*(q+4)+4)+768 ∧
  864*asS 1 (6*(q+4)+4)+27=dGm (6*(q+4)+4)+400*(6*(q+4)+4)+59:=by
 have hd:(6*(q+4)+4)/6=q+4:=by omega
 have hm:(6*(q+4)+4)%6=4:=by omega
 constructor
 · rw[asS,hd,hm]
   simp only[ata,arS,Nat.reduceAdd,dGh,dGi]
   unfold dGl
   linear_combination (norm:=ring) 1584*dGj (q+4)+3312*dGj (q+3)+288*dGj (q+2)
 · rw[asS,hd,hm]
   simp only[ata,arS,Nat.reduceAdd,dGh,dGi]
   unfold dGm
   linear_combination (norm:=ring) 756*dGk (q+4)+7488*dGk (q+3)+5760*dGk (q+2)+252*dGk (q+1)
private theorem dGt(q:ℕ):
  864*asS 0 (6*(q+4)+5)=dGl (6*(q+4)+5)+564 ∧
  864*asS 1 (6*(q+4)+5)+27=dGm (6*(q+4)+5)+314*(6*(q+4)+5)+64:=by
 have hd:(6*(q+4)+5)/6=q+4:=by omega
 have hm:(6*(q+4)+5)%6=5:=by omega
 constructor
 · rw[asS,hd,hm]
   simp only[ata,arS,Nat.reduceAdd,dGh,dGi]
   unfold dGl
   linear_combination (norm:=ring) 2304*dGj (q+4)+2736*dGj (q+3)+144*dGj (q+2)
 · rw[asS,hd,hm]
   simp only[ata,arS,Nat.reduceAdd,dGh,dGi]
   unfold dGm
   linear_combination (norm:=ring) 1368*dGk (q+4)+8496*dGk (q+3)+4284*dGk (q+2)+108*dGk (q+1)
private theorem dGn(hw:24≤w):
  dGl w≤864*asS 0 w∧864*asS 0 w≤dGl w+864 ∧
  dGm w≤864*asS 1 w+27∧864*asS 1 w≤dGm w+432*w+100:=by
 obtain⟨q,r,hr,rfl⟩:∃q r:ℕ,r<6∧w=6*(q+4)+r:=
  ⟨w/6-4,w%6,by omega,by omega⟩
 interval_cases r
 · have h:=dGo q
   omega
 · have h:=dGp q
   omega
 · have h:=dGq q
   omega
 · have h:=dGr q
   omega
 · have h:=dGs q
   omega
 · have h:=dGt q
   omega
def whole(a w:ℤ):ℤ:=
 (a+1)*(24*w^3+252*w^2+792*w)-(11*w^4+118*w^3+384*w^2)
theorem dF8(ha:w≤a)(hw:24≤w):
  |864*(aHc a w:ℤ)-whole a w| ≤ 1000*((a:ℤ)+1):=by
 have he:aHc a w+asS 1 w=(a+1)*asS 0 w:=by
  rw[aHd,←asT (by decide),←asT (by decide),mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x hx=> ?_
  have:=(aGT hx).trans ha
  rw[pow_one,pow_zero,mul_one]
  omega
 obtain⟨h₀,h₁,h₂,h₃⟩:=dGn hw
 have h4:=Nat.mul_le_mul_left (a+1) h₀
 have h5:=Nat.mul_le_mul_left (a+1) h₁
 rw[Nat.mul_left_comm (a+1) 864,←he,Nat.mul_add] at h4 h5
 rw[Nat.mul_add (a+1) (dGl w)] at h5
 have h6:whole a w=((a:ℤ)+1)*dGl w-dGm w:=by simp[whole,dGl,dGm]
 rw[h6,abs_le]
 rw[←Nat.cast_one (R:=ℤ), ←Nat.cast_add, ←Nat.cast_mul]
 omega
end aaa.aab.bFZ
end
end
section
noncomputable section
namespace aaa.aab.bFZ
open MvPolynomial Finset Module abk.Geometry abk.agR aae adI aeP Biv
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
local notation "A₄" => MvPolynomial (Fin 4) E
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{x:Fin 4→E}
 {S T U:Submodule E Φ}
variable{a b u w A W m n r:ℕ}
private def lin(A W a w:ℤ):ℤ:=
 6*A*(24*w^3+252*w^2+792*w)+6*W*((a+1)*(72*w^2+504*w+792)-44*w^3-354*w^2-768*w)
private def aL6(A W a w:ℤ):ℤ:=
 36*A*W*(72*w^2+504*w+792)+36*W^2*((a+1)*(72*w+252)-66*w^2-354*w-384)
private def cub(A W a w:ℤ):ℤ:=
 216*A*W^2*(72*w+252)+216*W^3*(24*(a+1)-44*w-118)
private def dF7(b u A W:ℤ):ℤ:=aL6 A W 0 0-aL6 A W (-b) (-u)
private theorem expand(A W a w n:ℤ):
  whole (6*A*n+a) (6*W*n+w) =
   1296*W^3*(24*A-11*W)*n^4+cub A W a w*n^3+aL6 A W a w*n^2 +
    lin A W a w*n+whole a w:=by
 unfold whole cub aL6 lin
 ring
theorem dGg(b u:ℕ)(hA:W≤A):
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
theorem dGe(b u a w:ℕ)(hA:W≤A):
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
private theorem dGb(a b u w n:ℕ)(hA:W≤A):
  whole (6*(A:ℤ)*n+a) (6*W*n+w)-whole (6*A*n+a-b) (6*W*n+w-u) =
   864*volume b u A W*n^3 +
   (dF7 b u A W+432*slope b u A W a w)*n^2 +
   (lin A W a w-lin A W (a-b) (w-u))*n+(whole a w-whole (a-b) (w-u)):=by
 rw[add_sub_assoc (6*(A:ℤ)*n) a b,add_sub_assoc (6*(W:ℤ)*n) w u,
  expand,expand,dGg _ _ hA,dGe _ _ _ _ hA]
 have h1:cub A W a w-cub A W (a-b) (w-u) =
   864*(18*(u:ℤ)*A*W^2+6*b*W^3-11*u*W^3):=by
  unfold cub
  ring
 have h2:aL6 A W a w-aL6 A W (a-b) (w-u) =
   dF7 b u A W+432*(6*(u:ℤ)*W^2*a+(12*u*A*W+6*b*W^2-11*u*W^2)*w):=by
  unfold dF7 aL6
  ring
 rw[←h1,←h2]
 ring
private theorem dGa(hp:principal φ H)(hn:H≠0)(a w:ℕ)
  (ha:w+H.totalDegree≤a)(hw:24+idx H≤w):
  |864*(size φ a w:ℤ)-(whole a w-whole ((a:ℤ)-H.totalDegree) ((w:ℤ)-idx H))| ≤
   2000*((a:ℤ)+1):=by
 have h0:=abs_le.mp (dF8 (a:=a) (w:=w) (by omega) (by omega))
 have h1:=abs_le.mp (dF8 (a:=a-H.totalDegree) (w:=w-idx H) (by omega) (by omega))
 rw[Nat.cast_sub (show H.totalDegree≤a by omega),Nat.cast_sub (show idx H≤w by omega)] at h1
 have h2:=size_add hp hn (show H.totalDegree≤a by omega) (show idx H≤w by omega)
 rw[abs_le]
 omega
private theorem dGd(hp:principal φ H)(hn:H≠0)(a w:ℕ)
  (hW:0<W)(hA:W<A)(hN:24+idx H+w+H.totalDegree≤n):
  |864*(size φ (6*A*n+a) (6*W*n+w):ℤ)
   - 864*volume H.totalDegree (idx H) A W*n^3
   - (dF7 H.totalDegree (idx H) A W+432*slope H.totalDegree (idx H) A W a w)*n^2
   - (lin A W a w-lin A W (a-H.totalDegree) (w-idx H))*n
   - (whole a w-whole (a-H.totalDegree) (w-idx H))| ≤
    2000*(6*(A:ℤ)*n+a+1):=by
 have hw:n≤W*n:=Nat.le_mul_of_pos_left _ hW
 have ha:W*n+n≤A*n:=by
  rw[←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hA
 have h:=dGa hp hn (6*A*n+a) (6*W*n+w)
  (by simp only[mul_assoc];omega) (by simp only[mul_assoc];omega)
 push_cast at h
 rw[dGb _ _ _ _ _ hA.le] at h
 rwa[sub_add_eq_sub_sub,sub_add_eq_sub_sub,sub_add_eq_sub_sub] at h
private theorem dGc(F:ℕ→ℤ)(N:ℕ)(d e z y:ℤ)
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
private theorem dGf(hp:principal φ H)(hn:H≠0)(a w:ℕ)
  (hW:0<W)(hA:W<A):
  ∃C:ℕ, ∀n:ℕ, |864*(size φ (6*A*n+a) (6*W*n+w):ℤ)
   - 864*volume H.totalDegree (idx H) A W*n^3
   - (dF7 H.totalDegree (idx H) A W+432*slope H.totalDegree (idx H) A W a w)*n^2| ≤
    (C:ℤ)*(n+1):=by
 apply dGc _ (24+idx H+w+H.totalDegree) (12000*A) (2000*((a:ℤ)+1))
  (lin A W a w-lin A W (a-H.totalDegree) (w-idx H))
  (whole a w-whole (a-H.totalDegree) (w-idx H))
 intro n hN
 exact(dGd hp hn a w hW hA hN).trans_eq (by ring)
private theorem dF9(v s t r c d n:ℕ)(q:ℤ)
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
theorem ai0(hp:principal φ H)(hn:H≠0)(A W a w:ℕ)(hW:0<W)(hA:W<A):
  ∃C:ℕ, ∀n:ℕ,
   volume H.totalDegree (idx H) A W*n^3≤ size φ (6*A*n) (6*W*n)+C*(n+1)^2 ∧
   2*size φ (6*A*n+a) (6*W*n+w)≤2*size φ (6*A*n) (6*W*n) +
    slope H.totalDegree (idx H) A W a w*n^2+C*(n+1):=by
 obtain⟨c,hc⟩:=dGf hp hn 0 0 hW hA
 obtain⟨d,hd⟩:=dGf hp hn a w hW hA
 have hz:slope H.totalDegree (idx H) A W 0 0=0:=by simp[slope]
 simp only[Nat.add_zero,hz,Nat.cast_zero,mul_zero,add_zero] at hc
 exact⟨c+d+(dF7 H.totalDegree (idx H) A W).natAbs,
  fun n=>dF9 _ _ _ _ c d n _ (hc n) (hd n)⟩
end aaa.aab.bFZ
end
end
section
noncomputable section
namespace aaa.aab.bFZ
theorem dfo{X₀ Y₀ n C D T V z:ℕ}(hn:0<n)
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
theorem dff{X₀ Y₀ C D z:ℕ}
  (h:∀n:ℕ,0<n→ ∃T V:ℕ,
   X₀*n^3≤T+C*n^2∧V≤Y₀*n^2+D*n∧z*T^2≤V^3):
  z*X₀^2≤Y₀^3:=by
 let L:=z*(2*X₀*C)+3*Y₀^2*D+3*Y₀*D^2+D^3
 let n:=L+1
 have hn:0<n:=Nat.succ_pos _
 obtain⟨T,V,ht,hv,hh⟩:=h n hn
 have h₀:z*X₀^2*n^6≤Y₀^3*n^6+L*n^5:=dfo hn ht hv hh
 by_contra! hs
 have h₁:=(Nat.mul_le_mul_right (n^6) (show Y₀^3+1≤z*X₀^2 by omega)).trans h₀
 have h₂:=Nat.mul_lt_mul_of_pos_right (show L<n from Nat.lt_succ_self _) (pow_pos hn 5)
 nlinarith only[h₁,h₂]
end aaa.aab.bFZ
end
end
section
noncomputable section
namespace aaa.aab.bFZ
theorem dfv{T X₀ C n c:ℕ}(hn:0<n)
  (h:X₀*(n+c)^3≤T+C*(n+c+1)^2):
  X₀*n^3≤T+C*(c+2)^2*n^2:=by
 have hc:n+c+1≤(c+2)*n:=by nlinarith
 refine(Nat.mul_le_mul_left X₀ (Nat.pow_le_pow_left (Nat.le_add_right n c) 3)).trans (h.trans ?_)
 rw[Nat.mul_assoc C,←mul_pow]
 exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)) _
theorem dfw{Y₀ J U R T C D n c r m:ℕ}(hn:0<n)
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
theorem dfh{X₀ Y₀ U R T J C D m n c r z:ℕ}(hn:0<n)
  (hx:X₀*(n+c)^3≤T+C*(n+c+1)^2)
  (hy:2*U≤2*T+Y₀*(n+c)^2+C*(n+c+1))
  (hj:J*n^2≤2*r+D*(n+1))(hr:R+m*r≤U)
  (hz:27*z*T^2≤(R-T)^3):
  ∃P V:ℕ,X₀*n^3≤P+C*(c+2)^2*n^2 ∧
   V≤(Y₀-m*J)*n^2+(Y₀*(2*c+c^2)+C*(c+2)+m*D*2)*n∧216*z*P^2≤V^3:=
 ⟨T,2*(R-T),dfv hn hx,dfw hn hy hj hr,by
  rw[mul_pow];nlinarith only[hz]⟩
end aaa.aab.bFZ
end
end
section
/-! A three-dimensional product-rank inequality at a smooth chart point. -/
noncomputable section
namespace aaa.aab.bFZ
open MvPolynomial Finset Module abk.Geometry abk.agR aae aeP BM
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
 have hB:=(aAN hprime hx hs).product (D:=U.comap q.toLinearMap)
  (show 0<finrank E (T.comap q.toLinearMap) by rw[e₂];exact ht T hT)
  (show 0<finrank E (S.comap q.toLinearMap) by rw[e₁];exact ht S hS)
 have hF:∀u∈T.comap q.toLinearMap,∀v∈S.comap q.toLinearMap,∀a:aAv,
   Cube 3 2 a→u*v*aAF P x a∈U.comap q.toLinearMap:=by
  intro u hu v hv a ha
  have hp':=aCi.mp (aCj.aqf x ha)
  change q (u*v*aAF P x a)∈U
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
end aaa.aab.bFZ
end
end
section
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open aae abk.Geometry abk.agR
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
  refine⟨z*φ R,mul_ne_zero hz hR,d+c,deU _ hzd _ hs,?_⟩
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · rw[mul_left_comm,←hP];exact deU _ hzd _ ht
  rw[←mul_assoc]
  exact deU _ (hd i hi) _ hs
theorem deV(hφ:Fractions φ.toRingHom)(f:Φ[X]):
  ∃z:Φ,z≠0∧ ∃d:ℕ,Within (face φ d d) (f*C z):=by
 obtain⟨z,hz,d,_,h⟩:=denom hφ f f.support
 refine⟨z,hz,d,?_⟩
 intro n
 rw[coeff_mul_C]
 by_cases hn:n∈f.support
 · exact h n hn
 simp[notMem_support_iff.mp hn]
end aaa.aab.bFZ
end
end
section
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
theorem c6L[Module.Finite E Q][Module.Finite E V](hf:k<f.natDegree)
  (hl:∀P∈V,Polynomial.natDegree P≤l)
  (hd:∀P∈V,f∣P)
  (hQ:∀P:Φ[X],P∈V→ ∀n,P.coeff n∈Q):
  finrank E V≤(l-k)*finrank E (dfj Q f):=by
 let W:=dfj Q f
 have hw:W≤Q:=dfk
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
 have h:=ai7.bound huv f hf (fun P hp=>separate hu P hp huv) hl hd hQ
 rwa[he,Nat.add_sub_cancel] at h
end aaa.aab.bFZ
end
end
section
noncomputable section
namespace aaa.aab.bFZ
open Polynomial Finset Module ai7
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open aae abk.Geometry abk.agR
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
variable{x:Fin 4→E}{A W j n c:ℕ}
abbrev rows(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ) (f:Φ[X]) (a w:ℕ):=
 finrank E (dfj (face φ a w) f)
instance dfq [Module.Finite E Q]:Module.Finite E (dfj Q f):=
 Submodule.finiteDimensional_of_le dfk
theorem dfg(hp:principal φ H)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0):
  27*rows φ f a w*size φ b u^2 ≤
   (rows φ f (b+(a+3)) (u+(w+3))-size φ b u)^3:=by
 by_cases hz:dfj (face φ a w) f= ⊥
 · have hzero:rows φ f a w=0:=by unfold rows;rw[hz,finrank_bot]
   rw[hzero,mul_zero,zero_mul]
   exact Nat.zero_le _
 apply three hp hx hs hz dfp
 · intro y hy
   obtain⟨P,h,_⟩:=dfr (dfk hy)
   exact⟨P,h⟩
 · intro y hy
   obtain⟨P,h,_⟩:=dfr hy
   exact⟨P,h⟩
 · intro y hy
   obtain⟨P,h,_⟩:=dfr (dfk hy)
   exact⟨P,h⟩
 intro y hy z hz' P hd hw
 have h₁:=dfl deU hy hz'
 have h₂:=dfl deU h₁ (boxed (φ:=φ) hd hw)
 rwa[Nat.add_comm a b,Nat.add_assoc,Nat.add_comm w u,Nat.add_assoc u] at h₂
end aaa.aab.bFZ
end
end
