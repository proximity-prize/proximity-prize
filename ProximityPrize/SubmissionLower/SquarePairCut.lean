import ProximityPrize.SubmissionLower.Plain107
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.SquareMoment
import ProximityPrize.SubmissionLower.SquareReady
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Capped
section
open Finset Module
open scoped Classical
variable{K Φ:Type} [Field K][Field Φ][Algebra K Φ]
 {r s i j c d:ℕ}{x y z:Φ}
set_option maxHeartbeats 1200000
def cells(r s:ℕ):=
 (range (r+1) ×ˢ range (s+1)).filter fun p=>p.1*2+p.2*3≤r

theorem mem_cells:(i,j)∈cells r s↔i*2+j*3≤r∧j≤ s:=by
 simp only[cells,mem_filter,mem_product,mem_range]
 omega

def inner(r s:ℕ):=
 (cells r s).filter fun p=>p.1*2+p.2*3+8≤r∧p.2+2≤ s

theorem mem_inner:(i,j)∈inner r s↔i*2+j*3+8≤r∧j+2≤ s:=by
 simp only[inner,mem_filter,mem_cells]
 omega

def shift(r s c d:ℕ):=
 (inner r s).image fun p=>(p.1+c,p.2+d)

theorem shift_subset(ha:c*2+d*3≤8)(hb:d≤2):
  shift r s c d⊆cells r s:=by
 intro p hp
 obtain⟨⟨i,j⟩,hi,rfl⟩:=mem_image.mp hp
 rw[mem_inner] at hi
 rw[mem_cells]
 dsimp
 omega

theorem card_shift(r s c d:ℕ):
  (shift r s c d).card=(inner r s).card:=by
 apply card_image_of_injective
 rintro ⟨i,j⟩ ⟨u,v⟩ he
 simp only[Prod.mk.injEq,Nat.add_right_cancel_iff] at he ⊢
 exact he

/-- One translation counts the discarded monomials, regardless of the leading term. -/
theorem boundary(ha:c*2+d*3≤8)(hb:d≤2):
  (cells r s \ shift r s c d).card≤r+s+3:=by
 have hs:cells r s \ shift r s 1 2 ⊆
   (range 1 ×ˢ range (s+1)) ∪ (range (r/2+1) ×ˢ range 2):=by
  rintro ⟨i,j⟩ h
  obtain⟨hc,hn⟩:=mem_sdiff.mp h
  rw[mem_cells] at hc
  simp only[mem_union,mem_product,mem_range]
  by_contra bad
  apply hn
  refine mem_image.mpr ⟨(i-1,j-2),mem_inner.mpr (by omega),?_⟩
  simp only[Prod.mk.injEq]
  omega
 have he:=(card_le_card hs).trans (card_union_le _ _)
 rw[card_sdiff_of_subset (shift_subset (by decide) (by decide)),card_shift,
  card_product,card_product,card_range,card_range,card_range,card_range] at he
 rw[card_sdiff_of_subset (shift_subset ha hb),card_shift]
 omega

def prior(i j c d:ℕ):Prop:=
 i*2+j*3<c*2+d*3∨i*2+j*3=c*2+d*3∧i<c

def pair(x y:Φ)(p:ℕ×ℕ):Φ×Φ:=
 (x^p.1*y^p.2,x^p.1*(p.2*y^(p.2-1)))

def trace(K:Type)[Field K][Algebra K Φ](x y:Φ)(r s:ℕ):=
 Submodule.span K (Set.range fun p: ↥(cells r s)=>pair x y p)

def lower(K:Type)[Field K][Algebra K Φ](x y:Φ)(c d:ℕ):=
 Submodule.span K {v | ∃i j,(i,j)∈cells 8 2∧prior i j c d∧v=x^i*y^j}

theorem lead(hz:z≠0)(ht:(0,z)∈trace K x y 8 2):
  ∃c d,c*2+d*3≤8∧d≤2∧x^c*y^d∈lower K x y c d:=by
 obtain⟨v,hv⟩:=Finsupp.mem_span_range_iff_exists_finsupp.mp ht
 unfold Finsupp.sum at hv
 have hi:v.support.Nonempty:=by
  by_contra hn
  rw[Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty] at hv
  exact hz (congrArg Prod.snd hv.symm)
 have he: ∑p∈v.support,v p•(x^p.val.1*y^p.val.2)=0:=by
  simpa only[Prod.fst_sum,Prod.smul_fst,pair] using congrArg Prod.fst hv
 let score (p: ↥(cells 8 2)):=10*(p.val.1*2+p.val.2*3)+p.val.1
 obtain⟨p,hp,hh⟩:=exists_max_image _ score hi
 have hb (p: ↥(cells 8 2)):p.val.1*2+p.val.2*3≤8∧p.val.2≤2:=
  mem_cells.mp p.property
 refine⟨p.val.1,p.val.2,(hb p).1,(hb p).2,?_⟩
 rw[←Submodule.smul_mem_iff _ (Finsupp.mem_support_iff.mp hp)]
 rw[←sum_erase_add _ _ hp,add_eq_zero_iff_neg_eq] at he
 rw[←he]
 refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun t ht'=> ?_))
 obtain⟨hne,hmem⟩:=mem_erase.mp ht'
 refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨t.val.1,t.val.2,t.property,?_,rfl⟩)
 have hx:=hh t hmem
 have h₁:=hb t
 have h₂:=hb p
 have hne':t.val.1≠p.val.1∨t.val.2≠p.val.2:=
  or_iff_not_imp_left.mpr fun hn he=>hne (Subtype.ext (Prod.ext (not_not.mp hn) he))
 unfold score at hx
 unfold prior
 omega

def boundaryRows(K:Type)[Field K][Algebra K Φ](x y:Φ)(r s c d:ℕ):=
 Submodule.span K (Set.range fun p: ↥(cells r s \ shift r s c d)=>x^p.val.1*y^p.val.2)

instance:Module.Finite K (boundaryRows K x y r s c d):=
 Module.Finite.span_of_finite _ (Set.finite_range _)

theorem row(h:x^c*y^d∈lower K x y c d)
  (ha:c*2+d*3≤8)(hb:d≤2)(hr:(i,j)∈cells r s):
  x^i*y^j∈boundaryRows K x y r s c d:=by
 let V:=boundaryRows K x y r s c d
 suffices hh:∀n i j,(i,j)∈cells r s→i*2+j*3=n→x^i*y^j∈V from
  hh _ i j hr rfl
 intro n
 induction n using Nat.strong_induction_on with
 | ind n hn=>
  intro i
  induction i using Nat.strong_induction_on with
  | ind i hi=>
   intro j hij he
   by_cases ht:(i,j)∈shift r s c d
   · obtain⟨⟨a,b⟩,hab,hp⟩:=mem_image.mp ht
     rw[mem_inner] at hab
     simp only[Prod.mk.injEq] at hp
     obtain⟨rfl,rfl⟩:=hp
     let L:=LinearMap.mul K Φ (x^a*y^b)
     have hs:lower K x y c d≤V.comap L:=by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u,v,h₀,h₁,rfl⟩
      change x^a*y^b*(x^u*y^v)∈V
      rw[mul_mul_mul_comm,←pow_add,←pow_add]
      have hu:(a+u,b+v)∈cells r s:=by
       rw[mem_cells] at h₀ ⊢
       omega
      rcases h₁ with hlt|⟨he',hu'⟩
      · exact hn _ (by omega:(a+u)*2+(b+v)*3<n) _ _ hu rfl
      exact hi _ (by omega:a+u<a+c) _ hu (by omega)
     have hx:x^a*y^b*(x^c*y^d)∈V:=hs h
     rwa[mul_mul_mul_comm,←pow_add,←pow_add] at hx
   · exact Submodule.subset_span (Set.mem_range.mpr
      ⟨⟨(i,j),mem_sdiff.mpr ⟨hij,ht⟩⟩,rfl⟩)

theorem capacity{J:Type} [Fintype J]{u:J→Φ}
  (hz:z≠0)(ht:(0,z)∈trace K x y 8 2)
  (hi:LinearIndependent K u)
  (hu:∀j, ∃w,(u j,w)∈trace K x y r s):
  Fintype.card J≤r+s+3:=by
 obtain⟨c,d,hc,hd,h⟩:=lead hz ht
 have hsub:trace K x y r s ≤
   (boundaryRows K x y r s c d).comap (LinearMap.fst K Φ Φ):=by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p,rfl⟩
  exact row h hc hd p.property
 have hs:Submodule.span K (Set.range u)≤boundaryRows K x y r s c d:=by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  obtain⟨w,hw⟩:=hu j
  exact hsub hw
 have hh:=Submodule.finrank_mono hs
 rw[finrank_span_eq_card hi] at hh
 apply hh.trans
 unfold boundaryRows
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 refine(Fintype.card_range_le _).trans ?_
 rw[Fintype.card_coe]
 exact boundary hc hd

end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Deck Gauge Pool Finset Module MvPolynomial Koala73.Geometry
open Layers Koala73.Loom
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {h f:Polynomial Φ}{a b i k l n p r s t:ℕ}
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H P:MvPolynomial (Fin 4) E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {A:SlopeTrim.FrameBounds}
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
theorem into(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)
  (hp:WeightCap Banner.scale r P)(hq:WeightCap Clipped.tag s P):
  (φ P,φ (pderiv 3 P))∈trace (base φ 2) (axis φ 2) (axis φ 3) r s:=by
 have he:(φ P,φ (pderiv 3 P))= ∑ν∈P.support,
   (φ (monomial ν (P.coeff ν)),φ (pderiv 3 (monomial ν (P.coeff ν)))):=by
  conv_lhs=>rw[as_sum P,map_sum,map_sum,map_sum]
  ext<;>simp[Prod.fst_sum,Prod.snd_sum]
 rw[he]
 refine Submodule.sum_mem _ fun ν hν=> ?_
 obtain⟨c,hc⟩:=split_axis φ (by decide:(2:Fin 4)≠3) ν (P.coeff ν)
 rw[hc]
 have ha:Banner.tail ν≤r:=hp ν hν
 have hb:=hq ν hν
 rw[Banner.tail_eq] at ha
 rw[Clipped.tag_eq] at hb
 exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨(ν 2,ν 3),mem_cells.mpr ⟨by omega,hb⟩⟩,rfl⟩))

theorem cap(hp:h∈SlopeTrim.roof φ r A Banner.scale (n+1)):
  cloud E h≤sheet φ Banner.scale Clipped.tag n A.third:=by
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(Banner.mem_palette.mp hp).2 i
 refine⟨P,fun x hx=> ?_,fun x hx=> ?_,he⟩
 · obtain⟨_,_,_,_,_,ht⟩:=SlopeTrim.mem_strip.mp (SlopeTrim.mem_box.mp hP x hx)
   exact Nat.le_of_lt_succ ht
 · obtain⟨_,_,ht,_,_,_⟩:=SlopeTrim.mem_strip.mp (SlopeTrim.mem_box.mp hP x hx)
   exact ht

theorem length (hφ:Fractions φ.toRingHom) (hh:h≠0) (hf:f∈parts h)
  (hc:cloud E h≤sheet φ Banner.scale Clipped.tag r s)
  (hH:Banner.width H≤8) (ht:Clipped.endWeight H≤2)
  (he:φ H=0) (hn:φ (pderiv 3 H)≠0)
  {u:Fin l→Φ}
  (hi : ∀ j,LinearIndependent (base φ 2) (fun v:Fin l×Fin j => u v.1*f.coeff i^v.2.val)) :
  l*copies h f≤r+s:=by
 have hz:=into φ (cap_equiv.mp hH) (cap_equiv.mp ht)
 rw [he] at hz
 obtain ⟨x,c,hx,hc'⟩:=asymptotic_spread hφ hh hc
 obtain ⟨a,y,hy,_,hu⟩:=clears (w₁:=Banner.scale) (w₂:=Clipped.tag) hφ
  (S:=Submodule.span E (Set.range u)) (Submodule.fg_span (Set.finite_range _))
 apply natural_coeff (c:=2*a+2*c+3)
 intro m
 have hn':=pow_ne_zero m (Polynomial.leadingCoeff_ne_zero.mpr hh)
 have hp:=capacity (r:=a+(m*r+c)) (s:=a+(m*s+c)) hn hz
  (independent_times (hi (m*copies h f)) (mul_ne_zero hy (mul_ne_zero hx hn'))) (by
   intro v
   have hv:=hc' m _ (factor_member E hh hf i m _ v.2.isLt.le)
   have hcov:=combine (hu _ (Submodule.subset_span (Set.mem_range_self v.1))) hv
   obtain ⟨P,hP,hQ,hv'⟩:=hcov
   refine ⟨φ (pderiv 3 P),?_⟩
   change (y*(x*h.leadingCoeff^m)*(u v.1*f.coeff i^v.2.val),φ (pderiv 3 P))∈_
   rw [mul_mul_mul_comm y,mul_assoc x, ←hv']
   exact into φ hP hQ)
 rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hp
 convert hp using 1 <;> ring

theorem guarded[CharP Φ p](hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*A.degree<p)
  (hh:h≠0)(hr:h∈SlopeTrim.roof φ r A Banner.scale (n+1))
  (hm:Multiplicity φ δ l)(hw:Banner.width H≤8)(hz:Clipped.endWeight H≤2)
  (hu:min (Banner.width H*n) (6*(n+A.third))<6*l*(k+1)):Guarded E δ h k:=by
 have hr':=SlopeTrim.widen_plain hr
 rcases min_lt_iff.mp hu with h₁ | h₂
 · exact Plane.guarded hp hφ hn hd hv ht hm h₁ hh hr'
 intro f hf he hk i
 have hz':δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr' i) (copies_pos hf) ht ?_ hz'
 by_contra hx
 obtain⟨u,hi⟩:=hm _ hz' hx
 have hc:=length hφ hh hf (cap hr) hw hz ((hp H).mpr (dvd_refl _)) hn (trans_block hx hi)
 have hl:=(Nat.mul_le_mul_left l hk).trans hc
 rw[Nat.mul_assoc 6] at h₂
 exact h₂.not_ge (Nat.mul_le_mul_left 6 hl)

end
end Aster71.Plane.Capped
end
noncomputable section
namespace Aster71.Swell
set_option backward.isDefEq.respectTransparency false
open Deck Gauge Pool Finset Module MvPolynomial Koala73.Geometry
open Layers Census Contact Step14 SlopeTrim
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {a w z b u t q y g l c:ℕ}{xs:Nodes}
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
theorem squareOrdinary(ha:w≤a)(hy:y≤a-w)(hY:2*y≤w)(hz:y≤2*z)
  (ha':w-u≤a-b)(hy':y+g-u≤a-b-(w-u))(hY':2*(y+g-u)≤w-u)(hz':y+g-u≤2*(z-t))
  (hw:u≤w)(hd:b≤a)(hp:Banner.principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,z,w,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=u)
  (hZ:t=u∧z=w∧Clipped.endWeight H≤u∨Clipped.endWeight H=t)
  (hP:Bevel.topPair H≤u)(hS:Bevel.topSlope H=b+g)(hT:Banner.width H=q)
  (ht:u=5→ Clipped.endWeight H≤1∧pderiv 2 (pderiv 3 H)≠0)
  (hcheck:Fast.test xs (Fast.book a w z b u t q y g) w z u t q c=true)
  (hq:0<q)(hqu:q≤u):
  SquareReady φ H ⟨a,w,z,w,a+w-y⟩ l c xs:=by
 have hs:=OrdinaryOrder.direct_aux ha hy hY hz ha' hy' hY' hz' hw hd hp hh hf hdg hind
  (by rcases hZ with ⟨_,_,_⟩ | hZ<;>omega) hP hS hT
 refine⟨Banner.scale,w,OrdinaryOrder.ramp z u t q,?_,?_,?_,?_⟩
 · exact fun x h=>(SlopeTrim.plain_ord x).trans h
 · intro n hn
   change _≤ idx H*w/(6*radius (idx H))
   rw[hind]
   have he:q*n/(6*radius u)≤u*w/(6*radius u):=
    Nat.div_le_div_right (Nat.mul_le_mul hqu hn)
   refine le_trans ?_ he
   unfold OrdinaryOrder.ramp
   split
   · rename_i h
     rw[h.1]
     exact min_le_left _ _
   · exact le_rfl
 · rw[show weightedTotalDegree Banner.scale H=q from hT]
   exact Fast.bound (Fast.sound_book ha ha' hs) hq hcheck
 intro n hn h h₀ hr
 have hroof:=SlopeTrim.widen_plain hr
 refine⟨⟨n+1,hroof⟩,?_⟩
 intro char d₀ δ hprincipal hφ hnz hd' hv hm
 by_cases hx:u=8∧t=2
 · have hz2:Clipped.endWeight H≤2:=by rcases hZ with ⟨_,_,_⟩ | hZ<;>omega
   refine Plane.Capped.guarded hprincipal hφ hnz hd' hv hm h₀ hr (Plane.single φ δ)
    (by omega) hz2 ?_
   change min (Banner.width H*n) (6*(n+z))<6*1*(OrdinaryOrder.ramp z u t q n+1)
   rw[hT,OrdinaryOrder.ramp,if_pos hx]
   omega
 have hmultip:Plane.Multiplicity φ δ (radius u):=by
  unfold radius
  split
  · rename_i hu
    exact Plane.linear_multiplicity hprincipal hφ hnz hd' (ht hu).1 (ht hu).2
  exact Plane.single φ δ
 refine Plane.guarded hprincipal hφ hnz hd' hv hm hmultip ?_ h₀ hroof
 rw[hT,OrdinaryOrder.ramp,if_neg hx]
 have hpos:0<6*radius u:=by unfold radius;split<;>decide
 rw[Nat.mul_comm (6*radius u)]
 exact(Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self _)
end Aster71.Swell
end
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
open Finset
namespace Aster71.SlopeTrim.FastPair
open Fast Finset Swell
private def values(n:ℕ):ℤ×ℤ×ℤ×ℤ×ℤ×ℤ:=
 let m:ℤ:=n
 if n%2=0 then
  (m*(6480*m-12960),
   m*(m*(2160*m-3240)-2160),
   m*(m*(4320*m-9720)+2160),
   m^3*(1620*m-3240),
   m*(m*(m*(3240*m-8640)+3240)+2160),
   m*(m^2*(m*(1296*m-3240)+1080)+864))
 else
  (m*(6480*m-12960)+6480,
   m*(m*(2160*m-3240)-2160)+3240,
   m*(m*(4320*m-9720)+8640)-3240,
   m*(m^2*(1620*m-3240)+3240)-1620,
   m*(m*(m*(3240*m-8640)+9720)-4320),
   m*(m*(m*(m*(1296*m-3240)+1080)+3240)-2376))

def flatPair(χ₀ ω₀:ℤ)(n:ℕ):ℤ×ℤ:=
 let z:=values n
 let l:=χ₀*z.1+z.2.1
 let h:=χ₀*z.2.2.1+z.2.2.2.1
 let j:=χ₀*z.2.2.2.2.1+z.2.2.2.2.2
 (3*(ω₀*l-h),3*(ω₀*h-j))

theorem flatPair_step(χ₀ ω₀:ℤ)(n:ℕ):
  let d:=Fast.factor*(3*(ω₀-n)*(n/2:ℕ)*(χ₀+(n%2:ℕ)+(n/2:ℕ)))
  (flatPair χ₀ ω₀ (n+1)).1-(flatPair χ₀ ω₀ n).1=d ∧
   (flatPair χ₀ ω₀ (n+1)).2-(flatPair χ₀ ω₀ n).2=n*d:=by
 let k:=n/2
 have h:n%2=0∨n%2=1:=by omega
 rcases h with h|h
 · have hk:n=2*k+0:=by dsimp[k];omega
   have ht:(n+1)%2=1:=by omega
   simp only[flatPair,values,Fast.factor,h,ht]
   rw[show n/2=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring
 · have hk:n=2*k+1:=by dsimp[k];omega
   have ht:(n+1)%2=0:=by omega
   simp only[flatPair,values,Fast.factor,h,ht]
   rw[show n/2=k from rfl]
   norm_num
   rw[hk]
   push_cast
   constructor<;>ring


variable{a w p q n z b u t r y g:ℕ}

def extra(a w p q n:ℕ):ℤ:=
 if q≤n then
  let i:=n-q
  let m:=i/2-p
  ↑(3*((w+1-i)*m*(2*a+1+i%2+m-w)))
 else 0

def seam(a w p q:ℕ):Prefix:=
 Fast.postpone
  (fun i=>flatPair (2*(a:ℤ)+1-w) (↑(w-2*p:ℕ)+1) (min i (w-2*p+1)))
  (q+2*p)

theorem seam_exact(ha:w≤a)(hp:2*p≤w)(q:ℕ):
  Exact (seam a w p q) (extra a w p q):=by
 let h:ℕ→ℤ:=fun i=>
  3*((↑(w-2*p:ℕ)+1-(i:ℤ))*(i/2:ℕ)*(2*(a:ℤ)+1-w+(i%2:ℕ)+(i/2:ℕ)))
 have he:Exact (fun i=>flatPair (2*(a:ℤ)+1-w) (↑(w-2*p:ℕ)+1)
   (min i (w-2*p+1))) (fun i=>if i≤w-2*p then h i else 0):=by
  intro i
  by_cases h₀:i≤w-2*p
  · simp only[min_eq_left (by omega:i+1≤w-2*p+1),
     min_eq_left (by omega:i≤w-2*p+1),if_pos h₀,h]
    have hi:=flatPair_step (2*(a:ℤ)+1-w) (↑(w-2*p:ℕ)+1) i
    constructor
    · linear_combination hi.1
    · linear_combination hi.2
  simp[min_eq_right (by omega:w-2*p+1≤ i+1),
   min_eq_right (by omega:w-2*p+1≤ i),h₀]
 apply he.postpone
 intro n
 unfold extra
 by_cases hq:q≤n
 · rw[if_pos hq]
   by_cases hs:q+2*p≤n
   · rw[if_pos hs]
     by_cases hw:n-q≤w
     · dsimp only
       rw[if_pos (by omega:n-(q+2*p)≤w-2*p)]
       simp only[h,show(n-(q+2*p))/2=(n-q)/2-p by omega,
        show(n-(q+2*p))%2=(n-q)%2 by omega]
       rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega:n-q≤w+1),
        Nat.cast_sub (by omega:w≤2*a+1+(n-q)%2+((n-q)/2-p))]
       have hd:(↑(w-2*p:ℕ):ℤ)+1-↑(n-(q+2*p):ℕ)=(w:ℤ)+1-↑(n-q:ℕ):=by omega
       rw[hd]
       push_cast
       ring
     simp[show ¬n-(q+2*p)≤w-2*p by omega,Nat.sub_eq_zero_of_le (by omega:w+1≤n-q)]
   simp[hs,Nat.sub_eq_zero_of_le (by omega:(n-q)/2≤p)]
 simp[hq,show ¬q+2*p≤n by omega]

def book(a w z p b u t r q y g:ℕ):Prefix:=
 Fast.subtract (Fast.book a w z b u t q y g)
  (Fast.subtract (seam a w p 0) (seam (a-b) (w-u) (p-r) q))

end Aster71.SlopeTrim.FastPair
noncomputable section
namespace Aster71.SlopeTrim.FastPair
open Contact Bevel Banner MvPolynomial Finset Module Swell
open Layers Raw Census Koala73.Geometry Koala73.Loom Biv Koala73.Geometry.Halyard71
open scoped Classical
variable{a w z p b u t r y g q n i j:ℕ}
def beyondPair(w p t:ℕ):=(tails w t).filter (fun x=>p<x.2.1+x.2.2.1)

theorem slices_pair(a w p q n:ℕ):
  ((Banner.row a w q n).filter (fun x=>p<x 2+x 3)).card =
   if q≤n then ∑x∈beyondPair w p (n-q),(a+1-prefixDegree x) else 0:=by
 by_cases hq:q≤n
 · rw[ite_eq_left hq]
   let f (x:Shape):=if Banner.tail x+q=n∧p<x 2+x 3 then 1 else 0
   have he:((Banner.row a w q n).filter (fun x=>p<x 2+x 3)).card =
     ∑x∈Contact.entries a w w,f x:=by
    simp[f,Banner.row,filter_filter]
   rw[he,beyondPair,tails,filter_filter,sum_filter]
   refine sheet_transfer a w _ _ fun i c d s _=> ?_
   simp_rw [f,Banner.tail_eq]
   change ∑_∈range (a+1-(i+c+d)),(if 2*c+3*d+q=n∧p<c+d then 1 else 0) =
    (if 2*c+3*d=n-q∧p<c+d then a+1-(i+c+d) else 0)
   simp[show(2*c+3*d+q=n)=(2*c+3*d=n-q) from propext (by omega)]
 rw[ite_eq_right hq,card_eq_zero]
 refine eq_empty_of_forall_notMem fun x hx=> ?_
 have hn:=(mem_filter.mp (mem_filter.mp hx).1).2
 exact hq (by rw[←hn];exact Nat.le_add_left ..)

theorem over_sum(hw:w≤3*p)(a n:ℕ):
  ∑x∈beyondPair w p n,(a+1-prefixDegree x) =
   ∑i∈range (n/2-p),∑j∈range (w+1-n),(a+1-(j+Swell.second n i+Swell.third n i)):=by
 symm
 rw[←sum_product']
 refine sum_bij' (fun x _=>chart w n x) (fun x _=>(x.2.2.1/2,x.1))
  ?_ ?_ ?_ ?_ (fun _ _=>rfl)
 · rintro ⟨i,j⟩ hij
   simp only[mem_product,mem_range] at hij
   rw[chart,beyondPair,mem_filter,tails_mem]
   have hi:i<num n:=by unfold num;omega
   have he:=parameters hi
   have hd:Swell.third n i=n%2+2*i:=rfl
   simp only
   omega
 · rintro ⟨b,c,d,s⟩ h
   rw[beyondPair,mem_filter,tails_mem] at h
   simp only[mem_product,mem_range] at *
   omega
 · rintro ⟨i,j⟩ _
   simp only[chart,Swell.third,Prod.mk.injEq,and_true]
   omega
 · rintro ⟨b,c,d,s⟩ h
   rw[beyondPair,mem_filter,tails_mem] at h
   simp only[chart,Swell.second,Swell.third,Prod.mk.injEq,true_and]
   omega

theorem over_count(ha:w≤a)(hw:w≤3*p)(n:ℕ):
  2*(∑x∈beyondPair w p n,(a+1-prefixDegree x)) =
   (w+1-n)*(n/2-p)*(2*a+1+n%2+(n/2-p)-w):=by
 rw[over_sum hw]
 by_cases hn:n≤w
 · have he:∀i∈range (n/2-p),i<num n:=by
    intro i hi
    rw[mem_range] at hi
    unfold num
    omega
   rw[mul_sum,sum_congr rfl (fun i hi=>cross ha (he i hi)),←mul_sum,ascending,
    mul_assoc,show 2*a+1+n%2-w+(n/2-p)=2*a+1+n%2+(n/2-p)-w by omega]
 simp[Nat.sub_eq_zero_of_le (by omega:w+1≤n)]

theorem extra_eq(ha:w≤a)(hw:w≤3*p)(q n:ℕ):
  extra a w p q n =
   6*(((Banner.row a w q n).filter (fun x=>p<x 2+x 3)).card:ℤ):=by
 rw[slices_pair,extra]
 split
 · dsimp only
   rw[←over_count ha hw (n-q)]
   push_cast
   ring
 simp


/-- Besides the conditions for the ordinary cut, the omitted rows must
    fit under the third-coordinate cap and lie outside the slope cut. -/
def fits(a w z p y:ℕ):Prop:=
 w≤a∧y≤a-w∧2*y≤w∧y≤2*z∧2*p≤w∧w≤3*p∧w≤2*p+z∧y≤p

instance decFits (a w z p y:ℕ):Decidable (fits a w z p y):=by
 unfold fits
 infer_instance

theorem rate_card(h:fits a w z p y){L₀:ℕ}(hL:min L₀ (a+w)=a+w-y)
  (q n:ℕ):
  OrdinaryOrder.rate a w z y q n-extra a w p q n =
   6*((row ⟨a,w,z,p,L₀⟩ Banner.scale q n).card:ℤ):=by
 obtain⟨ha,hy,hY,hz,hp,hW,hw,hp'⟩:=h
 let full:=row ⟨a,w,z,w,L₀⟩ Banner.scale q n
 have h₁:full.filter (fun x=>x 2+x 3≤p)=row ⟨a,w,z,p,L₀⟩ Banner.scale q n:=by
  ext x
  simp only[full,row,FrameBounds.cells,mem_filter,Bevel.tile,ord_eq]
  omega
 have h₂:full.filter (fun x=> ¬ x 2+x 3≤p) =
   (Banner.row a w q n).filter fun x=>p<x 2+x 3:=by
  ext x
  simp only[full,row,FrameBounds.cells,mem_filter,Bevel.tile,Banner.row,Banner.tail,
   entry,ord_eq]
  omega
 have hc:=card_filter_add_card_filter_not (s:=full) (fun x=>x 2+x 3≤p)
 rw[h₁,h₂] at hc
 rw[OrdinaryOrder.rate_eq (v:=z) ha hy hY hz (le_refl w) rfl hL,extra_eq ha hW]
 unfold full at hc
 omega

theorem book_sound(h:fits a w z p y)(h':fits (a-b) (w-u) (z-t) (p-r) (y+g-u))
  {L₀:ℕ}(hL:min L₀ (a-b+(w-u))=a-b+(w-u)-(y+g-u))
  (hm:∀n,(row ⟨a-b,w-u,z-t,p-r,L₀⟩ Banner.scale q n).card ≤
   (row ⟨a,w,z,p,a+w-y⟩ Banner.scale 0 n).card):
  Fast.Sound (book a w z p b u t r q y g)
   (increment ⟨a,w,z,p,a+w-y⟩ ⟨a-b,w-u,z-t,p-r,L₀⟩ Banner.scale q):=by
 have he:=(Fast.book_exact h.1 h'.1 z t q y g).sub
  ((seam_exact h.1 h.2.2.2.2.1 0).sub (seam_exact h'.1 h'.2.2.2.2.1 q))
 unfold Fast.Sound book
 convert he using 1
 funext n
 rw[increment,Nat.cast_sub (hm n),mul_sub,
  ←rate_card h (L₀:=a+w-y) (min_eq_left (Nat.sub_le _ _)) 0 n,
  ←rate_card h' hL q n]
 change _= OrdinaryOrder.rate a w z y 0 n-OrdinaryOrder.rate (a-b) (w-u) (z-t) (y+g-u) q n-_
 ring

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {xs:Step14.Nodes}{c l:ℕ}

theorem payment(h:fits a w z p y)(h':fits (a-b) (w-u) (z-t) (p-r) (y+g-u))
  (hw:u≤w)(hd:b≤a)(hp:principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,z,p,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=u)(hZ:Clipped.endWeight H=t)
  (hP:Bevel.topPair H≤r)(hS:Bevel.topSlope H=b+g)
  (hT:Banner.width H=q)(hq:0<q)
  (hcheck:Fast.test xs (book a w z p b u t r q y g) w z u t q c=true):
  ∑n∈range (w+1),increment ⟨a,w,z,p,a+w-y⟩
   (FrameBounds.residual ⟨a,w,z,p,a+w-y⟩ H) Banner.scale q n *
   march (OrdinaryOrder.ramp z u t q n) 0 xs.origin xs.rest≤c:=by
 let L₀:=a+w-y-(b+g)
 have hm:=row_order (ω:=Banner.scale) hp hh hf
 change ∀n,(row _ _ (Banner.width H) n).card≤_ at hm
 simp only[FrameBounds.residual,hdg,hind,hZ,hS,hT] at hm ⊢
 have hsub (n:ℕ):
   (row ⟨a-b,w-u,z-t,p-r,L₀⟩ Banner.scale q n).card ≤
    (row ⟨a-b,w-u,z-t,p-Bevel.topPair H,L₀⟩ Banner.scale q n).card:=by
  apply card_le_card
  intro x hx
  simp only[row,FrameBounds.cells,mem_filter,Bevel.tile] at hx ⊢
  exact⟨⟨hx.1.1,hx.1.2.1,hx.1.2.2.1,hx.1.2.2.2.1.trans (Nat.sub_le_sub_left hP p),
   hx.1.2.2.2.2⟩,hx.2⟩
 have he:=book_sound h h' (L₀:=L₀) (by dsimp only[L₀];omega)
  (fun n=>(hsub n).trans (hm n))
 refine le_trans (Finset.sum_le_sum ?_) (Fast.bound he hq hcheck)
 intro n _
 exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (hsub n) _)
end Aster71.SlopeTrim.FastPair
end
noncomputable section
namespace Aster71.Swell
open Deck Gauge Pool Finset Module MvPolynomial Koala73.Geometry
open Layers Census Contact Step14 SlopeTrim
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {a w z p b u t r y g l c:ℕ}{xs:Nodes}
def pairCheck(a w z p b u t r y g c:ℕ)(xs:Nodes):Bool:=
 decide (u=8∧t=2∧u≤w∧b≤a∧FastPair.fits a w z p y ∧
  FastPair.fits (a-b) (w-u) (z-t) (p-r) (y+g-u)) &&
 (List.range (u-2)).all fun i=>
  Fast.test xs (FastPair.book a w z p b u t r (i+3) y g) w z u t (i+3) c

theorem pairReady[CharP E 2130706433]
  (hcheck:pairCheck a w z p b u t r y g c xs=true)
  (hp:Banner.principal φ H)(hh:H≠0)
  (hf:FrameBounds.allows ⟨a,w,z,p,a+w-y⟩ H)
  (hdg:H.totalDegree=b)(hind:idx H=u)
  (hP:Bevel.topPair H≤r)(hS:Bevel.topSlope H=b+g)
  (hp':pderiv 3 H≠0)(hli:3≤Banner.width H)(hhi:Banner.width H≤u)
  (hm:Clipped.endWeight H=t):
  SquareReady φ H ⟨a,w,z,p,a+w-y⟩ l c xs:=by
 rw[pairCheck,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨hu,ht,hw,hd,hb,hb'⟩,hc⟩:=hcheck
 have he:=List.all_eq_true.mp hc (Banner.width H-3) (List.mem_range.mpr (by omega))
 simp only[Nat.sub_add_cancel hli] at he
 refine⟨Banner.scale,w,OrdinaryOrder.ramp z u t (Banner.width H),?_,?_,?_,?_⟩
 · exact fun x h=>(SlopeTrim.plain_ord x).trans h
 · intro n hn
   change _≤ idx H*w/(6*radius (idx H))
   rw[hind,OrdinaryOrder.ramp,if_pos ⟨hu,ht⟩,hu]
   rw[hu] at hhi
   exact(min_le_left _ _).trans (Nat.div_le_div_right (Nat.mul_le_mul hhi hn))
 · exact FastPair.payment (q:=Banner.width H) hb hb' hw hd hp hh hf hdg hind hm hP hS rfl (by omega) he
 intro n hn h h₀ hr
 refine⟨⟨n+1,SlopeTrim.widen_plain hr⟩,?_⟩
 intro char d₀ δ hprincipal hφ hnz hd' hv hm'
 refine Plane.Capped.guarded hprincipal hφ hnz hd' hv hm' h₀ hr (Plane.single φ δ)
  (by omega) (by omega) ?_
 change min (Banner.width H*n) (6*(n+z)) <
  6*1*(OrdinaryOrder.ramp z u t (Banner.width H) n+1)
 rw[OrdinaryOrder.ramp,if_pos ⟨hu,ht⟩]
 omega
end Aster71.Swell
end
