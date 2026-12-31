import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.AffineQuick
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
/-! A dimension bound for three independent directions on a hypersurface. -/
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Plane
open Deck Finset Module MvPolynomial Koala73.Geometry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {x y z:Φ}{m t l:ℕ}{v:Fin l→Φ}
private def naY2(a:ℕ):=Contact.entries a (3*a) a
private theorem na6Q{a:ℕ}{e:Contact.Shape}:
  e∈naY2 a↔e.degree≤a:=by
 rw[naY2,Contact.entry,Contact.ord_eq,Contact.deg_eq]
 omega
private theorem nfi1(E:Type)[Field E](a:ℕ):
  finrank E (restrictTotalDegree Coord E a)=(naY2 a).card:=by
 have he:restrictTotalDegree Coord E a =
   restrictSupport E (↑(naY2 a):Set Contact.Shape):=by
  unfold restrictTotalDegree
  congr 1
  ext e
  exact na6Q.symm
 rw[he,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
/-- In a layer of fixed total degree the first three exponents determine the last. -/
private theorem nB1c(a b:ℕ):
  (naY2 (a+b)).card≤b*(a+b+1)^3+(naY2 a).card:=by
 have hs:naY2 a⊆naY2 (a+b):=fun _ he=>
  na6Q.mpr ((na6Q.mp he).trans (Nat.le_add_right ..))
 rw[←card_sdiff_add_card_eq_card hs]
 refine Nat.add_le_add_right ?_ _
 let T:=naY2 (a+b) \ naY2 a
 have hT (e:T):a<e.val.degree∧e.val.degree≤a+b:=by
  have he:=mem_sdiff.mp e.property
  exact⟨lt_of_not_ge (fun h=>he.2 (na6Q.mpr h)),na6Q.mp he.1⟩
 let code (e:T):Fin b×Fin (a+b+1)×Fin (a+b+1)×Fin (a+b+1):=
  ⟨⟨e.val.degree-(a+1),by have:=hT e;omega⟩,
   ⟨e.val 0,by have:=(hT e).2;rw[Contact.deg_eq] at this;omega⟩,
   ⟨e.val 1,by have:=(hT e).2;rw[Contact.deg_eq] at this;omega⟩,
   ⟨e.val 2,by have:=(hT e).2;rw[Contact.deg_eq] at this;omega⟩⟩
 have hinj:Function.Injective code:=by
  intro e f hef
  have he:=hT e
  have hf:=hT f
  simp only[code,Prod.mk.injEq,Fin.mk.injEq] at hef
  rw[Contact.deg_eq] at he hf
  simp only[Contact.deg_eq] at hef
  apply Subtype.ext
  ext i
  fin_cases i<;>simp only[Fin.zero_eta,Fin.reduceFinMk]<;>omega
 have h:=Fintype.card_le_of_injective code hinj
 simp only[Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at h
 convert h using 1
 ring
/-- Multiplication by the equation identifies the kernel in the truncated space. -/
private theorem nB1b(hp:Banner.principal φ H)(hh:H≠0)(a:ℕ):
  finrank E ((restrictTotalDegree Coord E (a+H.totalDegree)).map φ.toLinearMap) ≤
   H.totalDegree*(a+H.totalDegree+1)^3:=by
 have hk:restrictTotalDegree Coord E (a+H.totalDegree)⊓LinearMap.ker φ.toLinearMap =
   (restrictTotalDegree Coord E a).map (LinearMap.mulLeft E H):=by
  ext F
  rw[Submodule.mem_inf,LinearMap.mem_ker,mem_restrictTotalDegree]
  change F.totalDegree≤a+H.totalDegree∧φ F=0↔_
  rw[hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    refine⟨G,?_,rfl⟩
    by_cases hG:G=0
    · rw[hG];exact zero_mem _
    rw[totalDegree_mul_of_isDomain hh hG] at hF
    apply(mem_restrictTotalDegree Coord a G).mpr
    omega
  rintro ⟨G,hG,rfl⟩
  have hg:=(mem_restrictTotalDegree Coord a G).mp hG
  exact⟨(totalDegree_mul H G).trans (by omega),dvd_mul_right _ G⟩
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ h=>mul_left_cancel₀ hh h
 have hg:=(φ.toLinearMap.domRestrict
  (restrictTotalDegree Coord E (a+H.totalDegree))).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,hk,Banner.inj_map_dim _ hx,
  nfi1,nfi1] at hg
 exact Nat.le_of_add_le_add_right (hg.trans_le (nB1c a H.totalDegree))
private theorem nBZ0{J:Type} [Fintype J]{u:J→Φ}{a:ℕ}
  (hp:Banner.principal φ H)(hh:H≠0)(hi:LinearIndependent E u)
  (hu:∀j,u j∈sheet φ (fun _=>1) (fun _=>1) a a):
  Fintype.card J≤H.totalDegree*(a+H.totalDegree+1)^3:=by
 have hs:Submodule.span E (Set.range u) ≤
   (restrictTotalDegree Coord E (a+H.totalDegree)).map φ.toLinearMap:=by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  obtain⟨P,hP,_,he⟩:=hu j
  exact⟨P,(mem_restrictTotalDegree _ _ _).mpr
   ((total_of_cap hP).trans (Nat.le_add_right ..)),he⟩
 have ht:=(Submodule.finrank_mono hs).trans (nB1b hp hh a)
 rw[finrank_span_eq_card hi] at ht
 exact ht
/-- The four families have a common denominator at each scale. Take the scale large
enough to absorb the fixed costs into one more block of degree `n*t`. -/
theorem nxi7(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hm:0< m)(ht:0<t)
  (hx:Ribbon φ (fun _=>1) x m t)
  (hy:Ribbon φ (fun _=>1) y m t)
  (hz:Ribbon φ (fun _=>1) z 1 1)
  (hi:∀r s:ℕ,LinearIndependent E
   (fun i:Fin l×Fin r×Fin r×Fin s=>
    v i.1*x^i.2.1.val*y^i.2.2.1.val*z^i.2.2.2.val)):
  l*m*m≤100*H.totalDegree*t*t:=by
 have hh:H≠0:=by
  intro he
  rw[he,map_zero,map_zero] at hn
  exact hn rfl
 obtain⟨a,d,hd,_,hv⟩:=clears (w₁:=fun _=>1) (w₂:=fun _=>1) hφ
  (S:=Submodule.span E (Set.range v)) (Submodule.fg_span (Set.finite_range _))
 obtain⟨b,hb⟩:=hx
 obtain⟨c,hc⟩:=hy
 obtain⟨e,he⟩:=hz
 let n:=a+b+c+e+H.totalDegree+1
 have hn':0<n:=Nat.succ_pos _
 obtain⟨dx,hdx,hx⟩:=hb n
 obtain⟨dy,hdy,hy⟩:=hc n
 obtain⟨dz,hdz,hz⟩:=he (n*t)
 simp only[Nat.mul_one] at hz
 let A:=a+(n*t+b)+(n*t+c)+(n*t+e)
 have hs:=nBZ0 (a:=A) hp hh
  (independent_times (hi (n*m) (n*t)) (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hdx) hdy) hdz))
  (fun i=>by
   change d*dx*dy*dz*(v i.1*x^i.2.1.val*y^i.2.2.1.val*z^i.2.2.2.val)∈_
   rw[mul_mul_mul_comm,mul_mul_mul_comm (d*dx) dy,mul_mul_mul_comm d dx]
   exact combine (combine (combine
    (hv _ (Submodule.subset_span (Set.mem_range_self i.1))) (hx _ i.2.1.isLt.le))
    (hy _ i.2.2.1.isLt.le)) (hz _ i.2.2.2.isLt.le))
 simp only[Fintype.card_prod,Fintype.card_fin] at hs
 have hA:A+H.totalDegree+1≤4*(n*t):=by
  have hnt:=Nat.le_mul_of_pos_right n ht
  unfold A
  have hn'':a+b+c+e+H.totalDegree+1=n:=rfl
  omega
 apply Nat.le_of_mul_le_mul_right _ (show 0<n^3*t by positivity)
 calc
  _=l*(n*m*(n*m*(n*t))):=by ring
  _≤H.totalDegree*(A+H.totalDegree+1)^3:=hs
  _≤H.totalDegree*(4*(n*t))^3:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA _)
  _=64*H.totalDegree*t*t*(n^3*t):=by ring
  _≤_:=by gcongr<;>decide
end Aster71.Plane
end
end
section
/-! A pair of directions fixed by suitable derivations cannot be independent at low cost. -/
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Plane
open Deck Finset Module MvPolynomial Koala73.Geometry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {x y z w:Φ}{m t p:ℕ}{Δ:Derivation ℤ Φ Φ}
open AlgebraicIndependent in
private theorem nc5N{s:Set Φ}:
  z∉(matroid E Φ).closure s↔Transcendental (IntermediateField.adjoin E s) z:=by
 rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,
  Transcendental,IntermediateField.isAlgebraic_adjoin_iff]
/- Exchange first with x, then with y. At least one of the two axes is still free. -/
open AlgebraicIndependent in
private theorem nns0(hp:Banner.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (htrans:Transcendental (base φ 2) x)(y:Φ):
  ∃i:Coord,i<2 ∧
   Transcendental (IntermediateField.adjoin E {x,y}) (axis φ (1-i)):=by
 let M:=matroid E Φ
 let u:=axis φ 0
 let v:=axis φ 1
 have hi:=independent hp hn
 have hu:u∉M.closure ∅ := by
  unfold M
  rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,Algebra.adjoin_empty]
  exact fun h=>hi.transcendental 0 (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
 have hv:v∉M.closure {u}:=by
  have h:=hi.transcendental_adjoin (i:=1) (s:={0}) (by decide)
  rw[Set.image_singleton] at h
  unfold M
  rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]
  exact h
 have hx:x∉M.closure {v,u}:=by
  have hs:({v,u}:Set Φ)⊆axis φ '' outside 2:=by
   rw[Set.insert_subset_iff,Set.singleton_subset_iff]
   exact⟨⟨1,⟨by decide,by decide⟩,rfl⟩,⟨0,⟨by decide,by decide⟩,rfl⟩⟩
  exact fun h=>(nc5N.mpr htrans) (M.closure_subset_closure hs h)
 have hux:u∉M.closure {x}:=by
  intro h
  have ins (q:Φ):insert q (∅ : Set Φ)={q}:=by ext;simp
  have hxu:=Matroid.mem_closure_insert (f:=x) hu (by rw[ins];exact h)
  rw[ins] at hxu
  exact hx (M.closure_subset_closure (Set.subset_insert v {u}) hxu)
 have hvx:v∉M.closure {x,u}:=fun h=>hx (Matroid.mem_closure_insert hv h)
 rw[Set.pair_comm x y]
 by_cases h:u∈M.closure {y,x}
 · have he:M.closure {u,x}=M.closure {y,x}:=
    Matroid.closure_insert_congr ⟨h,hux⟩
   rw[Set.pair_comm u x] at he
   rw[he] at hvx
   exact⟨0,by decide,nc5N.mp hvx⟩
 exact⟨1,by decide,nc5N.mp h⟩
private theorem nB5o[CharP Φ p]
  (hx:Transcendental E x)(hy:Transcendental (IntermediateField.adjoin E {x}) y)
  (hz:Transcendental (IntermediateField.adjoin E {x,y}) z)
  (hd:Quiet E Δ)(hdx:Δ x=0)(hdy:Δ y=0)(hdz:Δ z=0)(hdw:Δ w≠0)
  (r s:ℕ):LinearIndependent E (fun i:Fin p×Fin r×Fin r×Fin s=>
   w^i.1.val*x^i.2.1.val*y^i.2.2.1.val*z^i.2.2.2.val):=by
 have hxy:LinearIndependent E (fun i:Fin r×Fin r=>x^i.1.val*y^i.2.val):=
  tensor_reverse (trans_powers hy r) (trans_powers hx r)
   (fun i=>pow_mem (IntermediateField.mem_adjoin_simple_self E x) i.val)
 have hxyz:LinearIndependent E (fun i:Fin r×Fin r×Fin s=>
   x^i.1.val*y^i.2.1.val*z^i.2.2.val):=by
  have h:=tensor_reverse (trans_powers hz s) hxy (fun i=>
   mul_mem (pow_mem (IntermediateField.mem_adjoin_pair_left E x y) _)
    (pow_mem (IntermediateField.mem_adjoin_pair_right E x y) _))
  exact h.comp (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm.injective
 let L:=IntermediateField.adjoin E {x,y,z}
 have hL:Quiet L Δ:=by
  refine hd.adjoin ?_
  simp only[Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro _ (rfl|rfl|rfl)<;>assumption
 have hxL:x∈L:=IntermediateField.subset_adjoin E _ (by simp)
 have hyL:y∈L:=IntermediateField.subset_adjoin E _ (by simp)
 have hzL:z∈L:=IntermediateField.subset_adjoin E _ (by simp)
 have hi:=tensor (hL.powers (n:=p) hdw le_rfl) hxyz (fun i=>
  mul_mem (mul_mem (pow_mem hxL _) (pow_mem hyL _)) (pow_mem hzL _))
 simpa only[mul_assoc] using hi
theorem nf9G[CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hm:0< m)(ht:0<t)
  (hx:Ribbon φ (fun _=>1) x m t)
  (hy:Ribbon φ (fun _=>1) y m t)
  (hcost:100*H.totalDegree*t*t<2130706433*m*m)
  (htrans:Transcendental (base φ 2) x)
  (hdel:∀i:Coord,i<2→ ∃Δ:Derivation ℤ Φ Φ,
   Quiet E Δ∧Δ x=0∧Δ y=0∧Δ (axis φ i)=1∧Δ (axis φ (1-i))=0):
  IsAlgebraic (IntermediateField.adjoin E {x}) y:=by
 by_contra h
 have tx:Transcendental E x:=htrans.restrictScalars (algebraMap E (base φ 2)).injective
 have ty:Transcendental (IntermediateField.adjoin E {x}) y:=h
 obtain⟨i,hi,tz⟩:=nns0 hp hn htrans y
 obtain⟨D,hd,hdx,hdy,hdw,hdz⟩:=hdel i hi
 exact hcost.not_ge (nxi7 hp hφ hn hm ht hx hy (ribbon_axis φ (fun _=>1) (1-i))
  (v:=fun j:Fin 2130706433=>axis φ i^j.val)
  (nB5o tx ty tz hd hdx hdy hdz (hdw.trans_ne one_ne_zero)))
end Aster71.Plane
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane
set_option backward.isDefEq.respectTransparency false
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {x z w:Φ}{δ D:Derivation ℤ Φ Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
section
open Polynomial
variable{K:IntermediateField E Φ}{u v:Φ}
/-- The two dimensional span used for derivatives of coefficients. -/
private def MobiusSpan(K:IntermediateField E Φ)(x u:Φ):Prop:=
 ∃a b:Φ,a∈K∧b∈K∧u=a+x*b
private theorem MobiusSpan.add(hu:MobiusSpan K x u)(hv:MobiusSpan K x v):
  MobiusSpan K x (u+v):=by
 obtain⟨a,b,ha,hb,rfl⟩:=hu
 obtain⟨c,d,hc,hd,rfl⟩:=hv
 exact⟨a+c,b+d,add_mem ha hc,add_mem hb hd,by ring⟩
private theorem MobiusSpan.sub(hu:MobiusSpan K x u)(hv:MobiusSpan K x v):
  MobiusSpan K x (u-v):=by
 obtain⟨a,b,ha,hb,rfl⟩:=hu
 obtain⟨c,d,hc,hd,rfl⟩:=hv
 exact⟨a-c,b-d,sub_mem ha hc,sub_mem hb hd,by ring⟩
private theorem MobiusSpan.mul(hu:MobiusSpan K x u)(hv:v∈K):
  MobiusSpan K x (u*v):=by
 obtain⟨a,b,ha,hb,rfl⟩:=hu
 exact⟨a*v,b*v,mul_mem ha hv,mul_mem hb hv,by ring⟩
private theorem mobius_span_quad(ht:Transcendental K z)
  (hnot:∀P Q:Polynomial K,P.natDegree≤2→Q.natDegree≤2 →
   aeval z Q≠0→x*aeval z Q≠aeval z P)
  {r s t:Φ}(hr:MobiusSpan K x r)(hs:MobiusSpan K x s)(ht':MobiusSpan K x t)
  (he:r*z^2+s*z+t=0):r=0∧s=0∧t=0:=by
 let f (a b c:K):=C a*Polynomial.X^2+C b*Polynomial.X+C c
 have hd (a b c:K):(f a b c).natDegree≤2:=by
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
   ((natDegree_C_mul_le ..).trans ?_) ((natDegree_C_mul_le ..).trans ?_)) ?_<;>simp
 have hev (a b c:K):aeval z (f a b c)=(a:Φ)*z^2+(b:Φ)*z+(c:Φ):=by
  simp only[f,map_add,map_mul,map_pow,aeval_C,aeval_X]
  rfl
 have hzero (a b c:K) (h:aeval z (f a b c)=0):
   (a:Φ)=0∧(b:Φ)=0∧(c:Φ)=0:=by
  have hp:f a b c=0:=transcendental_iff_injective.mp ht (by rw[h,map_zero])
  have h₂:a=0:=by simpa[f,coeff_C_mul,coeff_X_pow] using congrArg (fun p:Polynomial K=>p.coeff 2) hp
  have h₁:b=0:=by simpa[f,coeff_C_mul,coeff_X_pow] using congrArg (fun p:Polynomial K=>p.coeff 1) hp
  have h₀:c=0:=by simpa[f,coeff_C_mul,coeff_X_pow] using congrArg (fun p:Polynomial K=>p.coeff 0) hp
  exact⟨congrArg Subtype.val h₂,congrArg Subtype.val h₁,congrArg Subtype.val h₀⟩
 obtain⟨a,d,ha,hd',rfl⟩:=hr
 obtain⟨b,e,hb,he',rfl⟩:=hs
 obtain⟨c,g,hc,hg,rfl⟩:=ht'
 let P:=f ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
 let Q:=f ⟨d,hd'⟩ ⟨e,he'⟩ ⟨g,hg⟩
 have hi:aeval z P+x*aeval z Q=0:=by
  simp only[P,Q,hev]
  linear_combination he
 have hQ:aeval z Q=0:=by
  by_contra h
  exact hnot (-P) Q (by rw[natDegree_neg];exact hd ..) (hd ..) h
   (by rw[map_neg];exact eq_neg_of_add_eq_zero_right hi)
 rw[hQ,mul_zero,add_zero] at hi
 obtain⟨h₀,h₁,h₂⟩:=hzero _ _ _ hi
 obtain⟨h₃,h₄,h₅⟩:=hzero _ _ _ hQ
 dsimp only at h₀ h₁ h₂ h₃ h₄ h₅
 simp only[h₀,h₁,h₂,h₃,h₄,h₅,mul_zero,add_zero,and_self]
end
private theorem mobius_span_fixed{K:IntermediateField E Φ}
  (hD:∀a∈K,MobiusSpan K x (D a))
  (hz:D z=0)(hw:D w=0)
  (ht:Transcendental K z)(ht':Transcendental K w)
  (hx:w∈IntermediateField.adjoin K {z})(hy:z∈IntermediateField.adjoin K {w})
  (hnot:∀P Q:Polynomial K,P.natDegree≤2→Q.natDegree≤2 →
   Polynomial.aeval z Q≠0→x*Polynomial.aeval z Q≠Polynomial.aeval z P):
  ∃a b c d:Φ,a∈K∧b∈K∧c∈K∧d∈K ∧
   D a=0∧D b=0∧D c=0∧D d=0∧w*(c*z+d)=a*z+b∧c*z+d≠0:=by
 obtain⟨a,b,c,d,he,hn⟩:=mobius ht hx hy
 change w*((c:Φ)*z+(d:Φ))=(a:Φ)*z+(b:Φ) at he
 change (c:Φ)*z+(d:Φ)≠0 at hn
 by_cases hc:(c:Φ)=0
 · rw[hc,zero_mul,zero_add] at he hn
   let A:=(a:Φ)/(d:Φ)
   let B:=(b:Φ)/(d:Φ)
   have hA:A∈K:=div_mem a.property d.property
   have hB:B∈K:=div_mem b.property d.property
   have hi:w=A*z+B:=by
    unfold A B
    field_simp
    linear_combination he
   have h:=congrArg D hi
   simp only[map_add,D.leibniz,hz,hw,smul_zero,zero_add,smul_eq_mul] at h
   have h0:MobiusSpan K x 0:=⟨0,0,zero_mem _,zero_mem _,by simp⟩
   obtain⟨_,hu,hv⟩:=mobius_span_quad ht hnot h0 (hD A hA) (hD B hB)
    (by linear_combination -h)
   exact⟨A,B,0,1,hA,hB,zero_mem _,one_mem _,hu,hv,map_zero D,D.map_one_eq_zero,
    by simpa only[zero_mul,zero_add,mul_one] using hi,by simp⟩
 let A:=(a:Φ)/(c:Φ)
 let B:=(b:Φ)/(c:Φ)
 let T:=(d:Φ)/(c:Φ)
 have hA:A∈K:=div_mem a.property c.property
 have hB:B∈K:=div_mem b.property c.property
 have hT:T∈K:=div_mem d.property c.property
 have hi:w*(z+T)=A*z+B:=by
  unfold A B T
  field_simp
  linear_combination he
 have hne:z+T≠0:=by
  intro h
  apply hn
  unfold T at h
  field_simp at h
  linear_combination h
 have h:=congrArg D hi
 simp only[map_add,D.leibniz,hz,hw,smul_zero,zero_add,add_zero,smul_eq_mul] at h
 have ha:=hD A hA
 have hb:=hD B hB
 have ht₀:=hD T hT
 obtain⟨hu,hv,_⟩:=mobius_span_quad ht hnot ha (((ha.mul hT).add hb).sub (ht₀.mul hA))
  ((hb.mul hT).sub (ht₀.mul hB)) (by linear_combination D T*hi-(z+T)*h)
 have hwa:w-A≠0:=by
  intro h'
  rw[sub_eq_zero.mp h'] at ht'
  exact ht' (show IsAlgebraic K (algebraMap K Φ ⟨A,hA⟩) from isIntegral_algebraMap.isAlgebraic)
 have h':(w-A)*D T=0:=by
  linear_combination h+hv+(z-T)*hu
 have hv:=(mul_eq_zero.mp h').resolve_left hwa
 have hb':D B=0:=by simpa only[hu,hv,mul_zero,zero_add,add_zero] using h.symm
 exact⟨A,B,1,T,hA,hB,one_mem _,hT,hu,hb',D.map_one_eq_zero,hv,
  by rwa[one_mul],by rwa[one_mul]⟩
open Deck Gauge Pool MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}
local notation "K" => Plane.base φ 2
/-- Normalizing by the separant preserves the entire kernel of the derivation. -/
private theorem mobius_has_flow(hd:Follows φ H d₀ δ)(hn:φ (pderiv 3 H)≠0):
  ∃D₀,Flow φ d₀ D₀∧ ∀y,δ y=0↔D₀ y=0:=by
 let s:=φ (pderiv 3 H)
 have he (P:MvPolynomial Coord E):
   (s⁻¹•δ) (φ P)=s⁻¹*φ (Deck.shift d₀ H P):=congrArg (s⁻¹ * ·) (hd P)
 refine⟨s⁻¹•δ,⟨?_,?_⟩,?_⟩
 · intro c
   rw[←φ.commutes,←φ.commutes,he,Deck.shift,Implicit.delta]
   change s⁻¹*φ (dr d₀ _ _ (C c))=φ (C (d₀ c))
   rw[dr_C,map_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
 · intro i hi
   rw[axis,he,Deck.shift,Implicit.delta,dr_X,Implicit.W,ite_eq_right hi.ne,sub_zero,
    after,dite_eq_left hi,map_mul,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
   rfl
 intro y
 change δ y=0↔s⁻¹*δ y=0
 rw[mul_eq_zero,or_iff_right (inv_ne_zero hn)]
/-- When the third axis has no quadratic quotient in the invariant generator,
the transition to another invariant generator has invariant coefficients. -/
theorem mobius_fixed(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hz:δ z=0)(hw:δ w=0)
  (ht:Transcendental K z)(ht':Transcendental K w)
  (hx:w∈IntermediateField.adjoin K {z})(hy:z∈IntermediateField.adjoin K {w})
  (hnot:∀P Q:Polynomial K,P.natDegree≤2→Q.natDegree≤2 →
   Polynomial.aeval z Q≠0→axis φ 2*Polynomial.aeval z Q≠Polynomial.aeval z P):
  ∃a b c d:Φ,a∈K∧b∈K∧c∈K∧d∈K ∧
   δ a=0∧δ b=0∧δ c=0∧δ d=0∧w*(c*z+d)=a*z+b∧c*z+d≠0:=by
 obtain⟨D₀,hf,he⟩:=mobius_has_flow hd hn
 obtain⟨L,hL,_⟩:=first_partial hp hφ hn
 have hD (a:Φ) (ha:a∈K):MobiusSpan K (axis φ 2) (D₀ a):=
  ⟨removeAxis φ D₀ L a,L a,hf.removed hL ha,hL.keeps ha,
   by rw[remove_apply,sub_add_cancel]⟩
 obtain⟨a,b,c,d,ha,hb,hc,hd',h₁,h₂,h₃,h₄,hi,hne⟩:=
  mobius_span_fixed hD ((he z).mp hz) ((he w).mp hw) ht ht' hx hy hnot
 exact⟨a,b,c,d,ha,hb,hc,hd',(he a).mpr h₁,(he b).mpr h₂,(he c).mpr h₃,(he d).mpr h₄,hi,hne⟩
end Aster71.Plane
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane
set_option backward.isDefEq.respectTransparency false
open Deck Gauge Pool MvPolynomial Koala73.Geometry Module
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {z w:Φ}{δ:Derivation ℤ Φ Φ}
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{m t:ℕ}
local notation "K" => Plane.base φ 2
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
private theorem mobius_partial_agree{i:Coord}{D L:Derivation ℤ Φ Φ}
  (hD:Partial φ i D)(hL:Partial φ i L){a:Φ}(ha:a∈K):D a=L a:=by
 have h:Quiet E (D-L):=by
  intro k
  rw[sub_apply,hD.quiet,hL.quiet,sub_self]
 have h':Quiet K (D-L):=by
  apply h.adjoin
  rintro _ ⟨j,⟨_,hj⟩,rfl⟩
  rw[sub_apply]
  by_cases he:j=i
  · subst j
    rw[hD.own,hL.own,sub_self]
  rw[hD.rest j ⟨he,hj⟩,hL.rest j ⟨he,hj⟩,sub_self]
 exact sub_eq_zero.mp (h' ⟨a,ha⟩)
/-- Take the first two coordinate derivatives while keeping both invariant generators fixed. -/
theorem nqE0[CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hz:δ z=0)(hw:δ w=0)
  (ht:Transcendental K z)(ht':Transcendental K w)
  (hx:w∈IntermediateField.adjoin K {z})(hy:z∈IntermediateField.adjoin K {w})
  (hnot:∀P Q:Polynomial K,P.natDegree≤2→Q.natDegree≤2 →
   Polynomial.aeval z Q≠0→axis φ 2*Polynomial.aeval z Q≠Polynomial.aeval z P)
  (hv:H.totalDegree<2130706433)(hr:Ribbon φ (fun _=>1) z m t)
  (hm:0< m)(htot:H.totalDegree*t<2130706433):
  ∀i:Fin 4,i<2→ ∃Δ:Derivation ℤ Φ Φ,Quiet E Δ∧Δ z=0∧Δ w=0 ∧
   Δ (axis φ i)=1∧Δ (axis φ (if i=0 then 1 else 0))=0:=by
 obtain⟨a,b,c,d,ha,hb,hc,hd',h₁,h₂,h₃,h₄,he,hne⟩:=
  mobius_fixed hp hφ hn hd hz hw ht ht' hx hy hnot
 obtain⟨L,hL⟩:=last_partial hp hφ hn
 have hcut:Cut φ 2 (fun _=>1) H.totalDegree:=
  make_cut (by decide) (by decide) (by decide) (WeightCap.of_total le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hLz:L z≠0:=fun h=>
  ht (hcut.algebraic hφ hr hm htot hL.base h (hL.own.trans_ne one_ne_zero))
 intro i hi
 let j:Fin 3:=⟨i.val,by omega⟩
 have hj:j.castSucc=i:=rfl
 have hpartial (u:Φ) (hu:u∈K) (hu':δ u=0):
   ∃D,Partial φ i D∧D u=0:=by
  have hv':IsAlgebraic K u:=
   show IsAlgebraic K (algebraMap K Φ ⟨u,hu⟩) from isIntegral_algebraMap.isAlgebraic
  have h:=all_partials hp hφ hn hd hv hv' hu' j
  rwa[hj] at h
 obtain⟨D,hD,_⟩:=hpartial a ha h₁
 let Δ:=D-(D z/L z)•L
 have hΔ (u:Φ):Δ u=D u-(D z/L z)*L u:=rfl
 have hΔz:Δ z=0:=by rw[hΔ,div_mul_cancel₀ _ hLz,sub_self]
 have hfix (u:Φ) (hu:u∈K) (hu':δ u=0):Δ u=0:=by
  obtain⟨D',hD',hDu⟩:=hpartial u hu hu'
  have hLu:L u=0:=hL.base ⟨u,hu⟩
  rw[hΔ,mobius_partial_agree hD hD' hu,hDu,hLu,mul_zero,sub_zero]
 refine⟨Δ,?_,hΔz,?_,?_,?_⟩
 · intro k
   rw[hΔ,hD.quiet,hL.quiet,mul_zero,sub_zero]
 · have h:=congrArg Δ he
   simp only[map_add,Δ.leibniz,hΔz,hfix a ha h₁,hfix b hb h₂,hfix c hc h₃,
    hfix d hd' h₄,smul_zero,zero_add,smul_eq_mul,mul_zero,add_zero] at h
   exact(mul_eq_zero.mp h).resolve_left hne
 · rw[hΔ,hD.own,hL.rest i ⟨by omega,by omega⟩,mul_zero,sub_zero]
 split<;>rw[hΔ,hD.rest _ ⟨by omega,by omega⟩,hL.rest _ ⟨by omega,by omega⟩,
  mul_zero,sub_zero]
end Aster71.Plane
end
end
section
/-! Algebraic elements descend through the two independent rational coordinates. -/
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Plane
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {x y z:Φ}
open Polynomial in
private theorem nw0O(hz:Transcendental E z)
  (ha:y∈IntermediateField.adjoin E {z})(hy:IsAlgebraic E y):
  ∃c:E,y=algebraMap E Φ c:=by
 obtain⟨R,hR⟩:=transfer_rat hz
 obtain⟨r,s,he⟩:=(IntermediateField.mem_adjoin_simple_iff E y).mp ha
 let f:=aeval (RatFunc.X:RatFunc E) r/aeval (RatFunc.X:RatFunc E) s
 have hf:R f=y:=by
  rw[he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have hg:IsAlgebraic E f:=(isAlgebraic_algHom_iff R R.injective).mp (hf.symm ▸ hy)
 have hc:∃c,f=RatFunc.C c:=by
  by_contra h
  exact f.transcendental_of_ne_C h hg
 obtain⟨c,hc⟩:=hc
 refine⟨c,?_⟩
 rw[←hf,hc]
 exact R.commutes c
private theorem ne8b{s:Set Φ}
  (hz:Transcendental (IntermediateField.adjoin E s) z)
  (hy:IsAlgebraic (IntermediateField.adjoin E s) y)
  (ha:y∈IntermediateField.adjoin E (insert z s)):
  y∈IntermediateField.adjoin E s:=by
 rw[←Set.singleton_union,Set.union_comm,←IntermediateField.adjoin_adjoin_left] at ha
 obtain⟨c,hc⟩:=nw0O hz ha hy
 rw[hc]
 exact c.property
open AlgebraicIndependent in
private theorem na4C{s:Set Φ}:
  z∈(matroid E Φ).closure s↔IsAlgebraic (IntermediateField.adjoin E s) z:=by
 rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,
  IntermediateField.isAlgebraic_adjoin_iff]
open AlgebraicIndependent MvPolynomial in
/-- Over E(x) the first two axes are still algebraically independent.
Remove them successively from the field containing y. -/
theorem nw0P(hp:Banner.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (ht:Transcendental (base φ 2) x)
  (ha:y∈IntermediateField.adjoin (base φ 2) {x})
  (hy:IsAlgebraic (IntermediateField.adjoin E {x}) y):
  y∈IntermediateField.adjoin E {x}:=by
 let M:=matroid E Φ
 let u:=axis φ 0
 let v:=axis φ 1
 have hK:base φ 2=IntermediateField.adjoin E {v,u}:=by
  have he:outside 2=({1,0}:Set Coord):=by
   ext i
   change i≠2∧i≠3↔i=1∨i=0
   omega
  rw[base,he,Set.image_insert_eq,Set.image_singleton]
 have hi:=independent hp hn
 have hu:u∉M.closure ∅ := by
  unfold M
  rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,Algebra.adjoin_empty]
  exact fun h=>hi.transcendental 0 (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
 have hv:v∉M.closure {u}:=by
  have h:=hi.transcendental_adjoin (i:=1) (s:={0}) (by decide)
  rw[Set.image_singleton] at h
  unfold M
  rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure]
  exact h
 rw[hK] at ht
 have hx:x∉M.closure {v,u}:=fun h=>ht (na4C.mp h)
 have hux:u∉M.closure {x}:=by
  intro h
  have ins (q:Φ):insert q (∅ : Set Φ)={q}:=by ext;simp
  have hxu:=Matroid.mem_closure_insert (f:=x) hu (by rw[ins];exact h)
  rw[ins] at hxu
  exact hx (M.closure_subset_closure (Set.subset_insert v {u}) hxu)
 have hvx:v∉M.closure {x,u}:=fun h=>hx (Matroid.mem_closure_insert hv h)
 rw[Set.pair_comm x u] at hvx
 have hy':IsAlgebraic (IntermediateField.adjoin E {u,x}) y:=
  na4C.mp (M.closure_subset_closure (Set.subset_insert u {x})
   (na4C.mpr hy))
 change y∈(IntermediateField.adjoin (base φ 2) {x}).restrictScalars E at ha
 rw[hK,IntermediateField.adjoin_adjoin_left,Set.insert_union,Set.singleton_union] at ha
 exact ne8b (z:=u) (fun h=>hux (na4C.mpr h)) hy
  (ne8b (z:=v) (fun h=>hvx (na4C.mpr h)) hy' ha)
end Aster71.Plane
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane
open Polynomial
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]{x y:Φ}
local notation "ι" => algebraMap E Φ
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
private theorem nf9D(ht:Transcendental E x)(a b c d:E)
  (he:ι a*x^3+ι b*x^2+ι c*x+ι d=0):a=0:=by
 let P:=C a*Polynomial.X^3+C b*Polynomial.X^2+C c*Polynomial.X+C d
 have hp:P=0:=by
  apply transcendental_iff_injective.mp ht
  simp only[P,map_add,map_mul,map_pow,map_zero,aeval_C,aeval_X]
  exact he
 simpa[P,coeff_C_mul,coeff_X_pow] using congrArg (fun p:Polynomial E=>p.coeff 3) hp
/-- If each of y and x+y either generates E(x) or lies in E, then y is affine in x. -/
theorem nf9C(ht:Transcendental E x)
  (hy:y∈IntermediateField.adjoin E {x})
  (hp:x∈IntermediateField.adjoin E {y}∨ ∃c:E,y=ι c)
  (hq:x∈IntermediateField.adjoin E {x+y}∨ ∃c:E,x+y=ι c):
  ∃a b:E,y=ι a*x+ι b:=by
 rcases hp with hp | ⟨c,hc⟩
 case inr=>exact⟨0,c,by rw[map_zero,zero_mul,zero_add,hc]⟩
 rcases hq with hq | ⟨c,hc⟩
 case inr=>exact⟨-1,c,by rw[map_neg,map_one];linear_combination hc⟩
 obtain⟨a,b,c,d,h₁,hd⟩:=mobius ht hy hp
 obtain⟨e,f,g,h,h₂,hh⟩:=
  mobius ht (add_mem (IntermediateField.mem_adjoin_simple_self E x) hy) hq
  -- In the cross product, only the product of both denominators with x contributes to X³.
 have hm:c*g=0:=by
  refine nf9D ht (c*g) (c*h+d*g+a*g-e*c)
   (d*h+a*h+b*g-e*d-f*c) (b*h-f*d) ?_
  simp only[map_mul,map_add,map_sub]
  linear_combination (ι c*x+ι d)*h₂-(ι g*x+ι h)*h₁
 rcases mul_eq_zero.mp hm with hc | hg
 · rw[hc,map_zero,zero_mul,zero_add] at h₁ hd
   refine⟨a/d,b/d,?_⟩
   rw[map_div₀,map_div₀]
   field_simp
   linear_combination h₁
 rw[hg,map_zero,zero_mul,zero_add] at h₂ hh
 refine⟨e/h-1,f/h,?_⟩
 rw[map_sub,map_one,map_div₀,map_div₀]
 field_simp
 linear_combination h₂
end Aster71.Plane
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom Finset
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H P Q:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ D:Derivation ℤ Φ Φ}
 {x y z:Φ}{c n m:ℕ}{b:Bool}
namespace Gate18
open Module
variable{t a k l w:ℕ}{w₁:Coord→ℕ}{f h:Polynomial Φ}
local notation "K₂" => base φ 2
local notation "ι" => algebraMap E Φ
theorem cloud_member(E:Type)[Field E][Algebra E Φ](hh:h≠0)(hf:f∈parts h)
  (hx:x∈cloud E f)(n j:ℕ)(hj:j≤n*copies h f):
  h.leadingCoeff^n*x^j∈spread E h^n:=by
 unfold Pool.spread
 rw[mul_pow,←prod_pow]
 refine Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) _) ?_
 rw[←Finset.prod_erase_mul _ _ hf]
 have he:(1:Φ)∈ ∏g∈(parts h).erase f,(cloud E g^copies h g)^n:=by
  refine product_one fun g hg=> ?_
  have hm:=monic_cloud E (good hh (mem_of_mem_erase hg)).2.1
  simpa using Submodule.pow_mem_pow _ (Submodule.pow_mem_pow _ hm (copies h g)) n
 have ht:x^j∈ (cloud E f^copies h f)^n:=by
  rw[←pow_mul,mul_comm (copies h f)]
  exact one_up (monic_cloud E (good hh hf).2.1) hj
   (Submodule.pow_mem_pow _ hx j)
 simpa only[one_mul] using Submodule.mul_mem_mul he ht
theorem ribbon_cloud(hφ:Fractions φ.toRingHom)(hh:h≠0)(hf:f∈parts h)
  (hp:cloud E h≤sheet φ w₁ w₁ t t)(hx:x∈cloud E f):
  Ribbon φ w₁ x (copies h f) t:=by
 obtain⟨y,c,hy,hs⟩:=asymptotic_spread hφ hh hp
 refine⟨c,fun n=>⟨y*h.leadingCoeff^n,mul_ne_zero hy
  (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hh)),fun j hj=> ?_⟩⟩
 rw[mul_assoc]
 exact hs n _ (cloud_member E hh hf hx n j hj)
theorem total_cloud(hφ:Fractions φ.toRingHom)(hh:h≠0)(hf:f∈parts h)
  (hp:h∈Banner.roof φ l a w n)(hx:x∈cloud E f):
  Ribbon φ (fun _=>1) x (copies h f) a:=by
 apply ribbon_cloud hφ hh hf _ hx
 refine cloud_le.mpr fun j=> ?_
 obtain⟨P,hP,he⟩:=(Banner.mem_palette.mp hp).2 j
 have hv:WeightCap (fun _=>1) a P:=by
  intro x hx
  rw[←Finsupp.degree_eq_weight_one]
  exact(Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).1
 exact⟨P,hv,hv,he⟩
open Polynomial in
private theorem base_simple(hz:Transcendental E z)
  (ha:y∈IntermediateField.adjoin E {z})(hy:IsAlgebraic E y):
  ∃c:E,y=algebraMap E Φ c:=by
 obtain⟨R,hR⟩:=transfer_rat hz
 obtain⟨r,s,he⟩:=(IntermediateField.mem_adjoin_simple_iff E y).mp ha
 let f:=aeval (RatFunc.X:RatFunc E) r/aeval (RatFunc.X:RatFunc E) s
 have hf:R f=y:=by
  rw[he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have hg:IsAlgebraic E f:=(isAlgebraic_algHom_iff R R.injective).mp (hf.symm ▸ hy)
 have hc:∃c,f=RatFunc.C c:=by
  by_contra h
  exact f.transcendental_of_ne_C h hg
 obtain⟨c,hc⟩:=hc
 refine⟨c,?_⟩
 rw[←hf,hc]
 exact R.commutes c
structure Frame(φ:MvPolynomial Coord E →ₐ[E] Φ) (H:MvPolynomial Coord E)
  (d₀:Derivation ℤ E E)(δ:Derivation ℤ Φ Φ)(m a t:ℕ):Prop where
 hp:Banner.principal φ H
 hφ:Fractions φ.toRingHom
 hn:φ (pderiv 3 H)≠0
 hd:Follows φ H d₀ δ
 hlarge:3≤H.degreeOf 3
 hv:H.totalDegree<2130706433
 ht:H.totalDegree*a<2130706433
 hm:0< m
 ha:0<a
 hcost:100*H.totalDegree*a*a<2130706433*m*m
 hwidth:Banner.width H*t<12*m
structure Narrow(φ:MvPolynomial Coord E →ₐ[E] Φ) (δ:Derivation ℤ Φ Φ)
  (m a t:ℕ)(x:Φ):Prop where
 fixed:δ x=0
 total:Ribbon φ (fun _=>1) x m a
 width:Ribbon φ Banner.scale x m t
theorem narrow_of_cloud(hφ:Fractions φ.toRingHom)(hh:h≠0)(hf:f∈parts h)
  (hr:h∈Banner.roof φ l a w (t+1))(hx:x∈cloud E f)(hz:δ x=0):
  Narrow φ δ (copies h f) a t x:=
 ⟨hz,total_cloud hφ hh hf hr hx,ribbon_cloud hφ hh hf (last_cap hr) hx⟩
theorem Frame.generates(F:Frame φ H d₀ δ m a t)
  (hx:Narrow φ δ m a t x)(ht:Transcendental K₂ x)(y:Φ):
  y∈IntermediateField.adjoin K₂ {x}:=by
 obtain⟨D,hD,hfix⟩:=has_flow F.hd F.hn
 refine hD.generated F.hφ (hfix _ hx.fixed) ?_ y
 by_contra h
 have hi:LinearIndependent (IntermediateField.adjoin K₂ {x})
   (fun i:Fin 2=>if i=0 then axis φ 2 else 1):=by
  refine linearIndependent_fin2.mpr ?_
  simp only[one_ne_zero,↓reduceIte]
  refine⟨one_ne_zero,fun r hr=>h ?_⟩
  rw[←hr,Algebra.smul_def,mul_one]
  exact r.property
 have hc:Cut φ 2 Banner.scale (Banner.width H):=
  make_cut (by decide) (by decide) (by decide) (Koala73.Loom.cap_equiv.mp le_rfl)
   ((F.hp H).mpr (dvd_refl _)) F.hn
 have hw:=hc.width_bound F.hφ hx.width (trans_block ht hi)
 change 2*m*(2*3)≤_ at hw
 rw[show 2*m*(2*3)=12*m by ring] at hw
 exact F.hwidth.not_ge hw
variable[CharP Φ 2130706433]
theorem Frame.rational(F:Frame φ H d₀ δ m a t)
  (hx:Narrow φ δ m a t x)(ht:Transcendental K₂ x)
  (hy:Narrow φ δ m a t y):
  y∈IntermediateField.adjoin E {x}:=by
 apply nw0P F.hp F.hn ht (F.generates hx ht y)
 by_cases ht':IsAlgebraic K₂ y
 · exact(constant_of_fixed F.hp F.hφ F.hn F.hd F.hv hy.total F.hm F.ht ht' hy.fixed).tower_top (IntermediateField.adjoin E {x})
 have hg:=F.generates hx ht
 have hnot:=axis_large F.hp F.hn F.hlarge (hg (axis φ 3))
 have hd:=nqE0 F.hp F.hφ F.hn F.hd hx.fixed hy.fixed ht ht'
  (hg y) (F.generates hy ht' x) hnot F.hv hx.total F.hm F.ht
 apply nf9G F.hp F.hφ F.hn F.hm F.ha hx.total hy.total F.hcost ht
 intro i hi
 have he:1-i=if i=0 then 1 else 0:=(by decide:∀j:Coord,j<2→1-j=if j=0 then 1 else 0) i hi
 rw[he]
 exact hd i hi
theorem Frame.either(F:Frame φ H d₀ δ m a t)
  (hx:Narrow φ δ m a t x)(ht:Transcendental K₂ x)
  (hy:Narrow φ δ m a t y):
  x∈IntermediateField.adjoin E {y}∨ ∃c:E,y=ι c:=by
 by_cases ht':IsAlgebraic K₂ y
 · exact Or.inr (base_simple (ht.restrictScalars (algebraMap E K₂).injective)
    (F.rational hx ht hy)
    (constant_of_fixed F.hp F.hφ F.hn F.hd F.hv hy.total F.hm F.ht ht' hy.fixed))
 exact Or.inl (F.rational hy ht' hx)
theorem Frame.line(F:Frame φ H d₀ δ m a t)
  (hx:Narrow φ δ m a t x)(ht:Transcendental K₂ x)
  (hy:Narrow φ δ m a t y)(hs:Narrow φ δ m a t (x+y)):
  ∃a b:E,y=ι a*x+ι b:=
 nf9C (ht.restrictScalars (algebraMap E K₂).injective)
  (F.rational hx ht hy) (F.either hx ht hy) (F.either hx ht hs)
end Gate18
end Aster71.Plane
end
end
