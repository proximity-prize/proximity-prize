import ProximityPrize.SubmissionLower.Arc029
import Mathlib.RingTheory.Polynomial.IsIntegral
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace Aster71.Plane.BM18
open Polynomial
theorem root_transcendental{K Φ:Type} [Field K][Field Φ][Algebra K Φ]
  {f:Polynomial Φ}{i:ℕ}(hm:f.Monic)
  (hi:Transcendental K (f.coeff i)):
  Transcendental K (AdjoinRoot.root f):=by
 intro ha
 obtain⟨p,hp,hv⟩:=ha.isIntegral
 change Polynomial.aeval (AdjoinRoot.root f) p=0 at hv
 rw[AdjoinRoot.aeval_eq_of_algebra,AdjoinRoot.mk_eq_zero] at hv
 exact hi (Polynomial.isIntegral_coeff_of_dvd p f hp hm hv i).isAlgebraic
abbrev RootBase(E:Type) {Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  (f:Polynomial Φ)[Fact (Irreducible f)]:=
 IntermediateField.adjoin E ({AdjoinRoot.root f}:Set (AdjoinRoot f))
end Aster71.Plane.BM18
end
end
section
/-! Counting degrees on the first three coordinates in an independent coefficient field. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.BM18
open Finset Module MvPolynomial
open scoped Classical
variable{a w d j r s n A W:ℕ}
abbrev Shape3:=Fin 3 →₀ ℕ
abbrev Rows3:=Σ _i:ℕ,Σ _k:ℕ,ℕ
def rows3(a w:ℕ):Finset Rows3:=
 (range (w/2+1)).sigma fun i=>(range (w-2*i+1)).sigma fun k=>range (a-i-k+1)
def vector3(t:Rows3):Shape3:=Finsupp.equivFunOnFinite.symm ![t.2.2,t.2.1,t.1]
def slab3(a w:ℕ):Finset Shape3:=
 (rows3 a w).image vector3 |>.filter (fun x=>x.degree≤a)
theorem summary3(x:Shape3):
  x.degree=x 0+x 1+x 2∧Finsupp.weight Fin.val x=x 1+2*x 2:=by
 rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,add_assoc]
 omega
theorem slab3_iff{x:Shape3}:x∈slab3 a w↔
  x.degree≤a∧Finsupp.weight Fin.val x≤w:=by
 rw[slab3,mem_filter]
 constructor
 · rintro ⟨hx,he⟩
   obtain⟨t,ht,rfl⟩:=mem_image.mp hx
   refine⟨he,?_⟩
   simp only[rows3,mem_sigma,mem_range] at ht
   rw[(summary3 _).2]
   change t.2.1+2*t.1≤w
   omega
 rintro ⟨hd,hw⟩
 refine⟨mem_image.mpr ⟨⟨x 2,x 1,x 0⟩,?_,?_⟩,hd⟩
 · rw[(summary3 _).1] at hd
   rw[(summary3 _).2] at hw
   simp only[rows3,mem_sigma,mem_range]
   omega
 ext i
 fin_cases i<;>rfl
theorem slab3_rows(h:w≤a):(slab3 a w).card =
  ∑i∈range (w/2+1), ∑k∈range (w-2*i+1),(a-i-k+1):=by
 have hinj:Function.Injective vector3:=by
  rintro ⟨i,k,t⟩ ⟨j,l,u⟩ he
  have hi:i=j:=DFunLike.congr_fun he 2
  have hk:k=l:=DFunLike.congr_fun he 1
  have ht:t=u:=DFunLike.congr_fun he 0
  rw[hi,hk,ht]
 have hh:∀x∈(rows3 a w).image vector3,x.degree≤a:=by
  intro x hx
  obtain⟨t,ht,rfl⟩:=mem_image.mp hx
  simp only[rows3,mem_sigma,mem_range] at ht
  rw[(summary3 _).1]
  change t.2.2+t.2.1+t.1≤a
  omega
 rw[slab3,filter_eq_self.mpr hh,card_image_of_injective _ hinj,rows3]
 simp only[card_sigma,card_range]
theorem row3_eq(h:w≤a){i:ℕ}(hi:i∈range (w/2+1)):
  2*(∑k∈range (w-2*i+1),(a-i-k+1))=(w-2*i+1)*(2*a+2-w):=by
 rw[mem_range] at hi
 have he:(∑k∈range (w-2*i+1),(a-i-k+1))+(∑k∈range (w-2*i+1),k)
   =(w-2*i+1)*(a-i+1):=by
  rw[←sum_add_distrib]
  refine Eq.trans (sum_congr rfl (g:=fun _=>a-i+1) ?_) ?_
  · intro k hk
    rw[mem_range] at hk
    omega
  rw[sum_const,card_range,smul_eq_mul]
 have h₂:=sum_range_id_mul_two (w-2*i+1)
 rw[Nat.add_sub_cancel] at h₂
 have ht:=congrArg ((w-2*i+1)*·)
  (show 2*(a-i+1)=2*a+2-w+(w-2*i) by omega)
 nlinarith
theorem slab3_count(h:w≤a):
  2*(slab3 a w).card=(2*a+2-w)*(w/2+1)*(w+1-w/2):=by
 rw[slab3_rows h,mul_sum]
 refine Eq.trans (sum_congr rfl (g:=fun i=>(w-2*i+1)*(2*a+2-w))
  (fun i hi=>row3_eq h hi)) ?_
 rw[←sum_mul]
 have he:(∑i∈range (w/2+1),(w-2*i+1))+2*∑i∈range (w/2+1),i
   =(w/2+1)*(w+1):=by
  rw[mul_sum,←sum_add_distrib]
  refine Eq.trans (sum_congr rfl (g:=fun _=>w+1) ?_) ?_
  · intro i hi
    rw[mem_range] at hi
    omega
  rw[sum_const,card_range,smul_eq_mul]
 have h₂:=sum_range_id_mul_two (w/2+1)
 rw[Nat.add_sub_cancel] at h₂
 have ht:=congrArg ((w/2+1)*·) (show w+1=w+1-w/2+w/2 by omega)
 have hh:(∑i∈range (w/2+1),(w-2*i+1))=(w/2+1)*(w+1-w/2):=by nlinarith
 rw[hh]
 ring
theorem slab3_upper(h:w≤a):8*(slab3 a w).card≤(2*a+2-w)*(w+2)^2:=by
 have ht:4*(w/2+1)*(w+1-w/2)≤(w+2)^2:=by
  have hh:w/2+1+(w+1-w/2)=w+2:=by omega
  rw[←hh]
  have h₀:=Nat.div_add_mod w 2
  have h₁:=Nat.mod_lt w (by decide:0<2)
  rcases (show w+1-w/2=w/2+1∨w+1-w/2=w/2+2 by omega) with e|e<;>rw[e]<;>nlinarith
 rw[show(8:ℕ)=4*2 by decide,mul_assoc,slab3_count h]
 nlinarith [Nat.mul_le_mul_left (2*a+2-w) ht]
theorem slab3_even(h:w≤a):
  8*(slab3 (6*a) (6*w)).card=(2*(6*a)+2-6*w)*(6*w+2)^2:=by
 rw[show(8:ℕ)=4*2 by decide,mul_assoc,slab3_count (by omega:6*w≤6*a),
  show 6*w/2=3*w by omega,show 6*w+1-3*w=3*w+1 by omega]
 ring
private def cubic(A W:ℤ):=(2*A+2-W)*(W+2)^2
private theorem growth(A W d j:ℕ)(ha:W<A):
  ∃C:ℕ, ∀n:ℕ,
   36*↑(2*d*W^2+j*W*(4*A-3*W):ℕ)*(n:ℤ)^2 ≤
   cubic (6*A*n) (6*W*n)-cubic (6*A*n-d) (6*W*n-j)+C*((n:ℤ)+1):=by
 let L:ℤ:=(12*A-6*W)*(4-(2-(j:ℤ))^2)+
  12*W*(4-(2-2*(d:ℤ)+j)*(2-(j:ℤ)))
 let B:ℤ:=8-(2-2*(d:ℤ)+j)*(2-(j:ℤ))^2
 let C:=(-L).toNat+(-B).toNat
 have hL:0≤L+(C:ℤ):=by unfold C;omega
 have hB:0≤B+(C:ℤ):=by unfold C;omega
 refine⟨C,fun n=> ?_⟩
 have h:0≤(L+(C:ℤ))*n+(B+(C:ℤ)):=
  add_nonneg (mul_nonneg hL (Int.natCast_nonneg _)) hB
 push_cast [show 3*W≤4*A by omega]
 unfold cubic
 dsimp[L,B] at h
 linear_combination h
theorem slab3_estimate(A W d j:ℕ)(hw:0<W)(ha:W<A):
  ∃C:ℕ, ∀n r:ℕ,
   (slab3 (6*A*n) (6*W*n)).card≤r+(slab3 (6*A*n-d) (6*W*n-j)).card →
   9*(2*d*W^2+j*W*(4*A-3*W))*n^2≤2*r+C*(n+1):=by
 obtain⟨C,hC⟩:=growth A W d j ha
 let z:=9*(2*d*W^2+j*W*(4*A-3*W))
 refine⟨C+z*(d+j),?_⟩
 intro n r hr
 by_cases hn:d+j≤n
 · have h₁:d≤6*A*n:=by nlinarith
   have h₂:j≤6*W*n:=by nlinarith
   have h₃:6*W*n-j≤6*A*n-d:=by
    have:=Nat.mul_le_mul_right n (show 6*W+1≤6*A by omega)
    rw[add_mul,one_mul] at this
    omega
   have h₄:W*n≤A*n:=Nat.mul_le_mul_right _ ha.le
   have h₅:6*W*n≤6*A*n:=Nat.mul_le_mul_right _ (by omega)
   have hbig:=slab3_even h₄
   rw[←mul_assoc,←mul_assoc] at hbig
   have hsmall:=slab3_upper h₃
   have hu:=hC n
   unfold cubic at hu
   have hh₁:(↑(2*(6*A*n)+2-6*W*n:ℕ):ℤ)=
     2*(6*A*(n:ℤ))+2-6*W*n:=by
    rw[Int.natCast_sub (by omega)]
    push_cast
    rfl
   have hh₂:(↑(2*(6*A*n-d)+2-(6*W*n-j):ℕ):ℤ)=
     2*(6*A*(n:ℤ)-d)+2-(6*W*n-j):=by
    rw[Int.natCast_sub (by omega)]
    push_cast [h₁,h₂]
    rfl
   have hn':9*(2*d*W^2+j*W*(4*A-3*W))*n^2≤2*r+C*(n+1):=by
    let D:=2*d*W^2+j*W*(4*A-3*W)
    have hu':36*D*n^2+(2*(6*A*n-d)+2-(6*W*n-j))*(6*W*n-j+2)^2 ≤
      (2*(6*A*n)+2-6*W*n)*(6*W*n+2)^2+C*(n+1):=by
     zify
     rw[hh₁,hh₂,Int.natCast_add,Int.natCast_sub h₂]
     push_cast [D]
     dsimp[D] at *
     linarith
    change 9*D*n^2≤_
    have:D*n^2*36+8*(slab3 (6*A*n-d) (6*W*n-j)).card ≤
      8*(slab3 (6*A*n) (6*W*n)).card+C*(n+1):=by nlinarith
    nlinarith
   exact hn'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _)
 change z*n^2≤_
 calc
  z*n^2≤z*(d+j)*(n+1):=by
   rw[sq,←mul_assoc]
   exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  _≤_:=le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) (Nat.le_add_left ..)
end Aster71.Plane.BM18
end
end
section
/-! The image of the three-axis slab loses at most one translated copy by the principal relation. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.BM18
open Finset Module MvPolynomial
open scoped Classical
variable{a w d j r s n A W:ℕ}
variable{K L:Type} [Field K][Field L][Algebra K L]
 {ψ:MvPolynomial (Fin 3) K →ₐ[K] L}{F G:MvPolynomial (Fin 3) K}
def slabSpace(K:Type)[Field K](a w:ℕ):=
 restrictSupport K (↑(slab3 a w):Set Shape3)
def slabImage(ψ:MvPolynomial (Fin 3) K →ₐ[K] L)(a w:ℕ):=
 (slabSpace K a w).map ψ.toLinearMap
instance slabFinite:Module.Finite K (slabSpace K a w):=
 Module.Finite.of_basis (basisRestrictSupport K _)
instance slabImageFinite:Module.Finite K (slabImage ψ a w):=by
 unfold slabImage
 infer_instance
theorem slabSize(K:Type)[Field K](a w:ℕ):
  finrank K (slabSpace K a w)=(slab3 a w).card:=by
 rw[slabSpace,finrank_eq_card_basis (basisRestrictSupport K _)]
 exact Fintype.card_coe _
theorem slabSpace_iff:G∈slabSpace K a w↔
  G.totalDegree≤a∧G.weightedTotalDegree Fin.val ≤w:=by
 rw[slabSpace,mem_restrictSupport_iff]
 constructor
 · exact fun h=>⟨Finset.sup_le fun x hx=>(slab3_iff.mp (h hx)).1,
    Finset.sup_le fun x hx=>(slab3_iff.mp (h hx)).2⟩
 intro h x hx
 exact slab3_iff.mpr ⟨(le_totalDegree hx).trans h.1,
  (Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans h.2⟩
theorem slabKernel(hp:∀P,ψ P=0↔F∣P)(hF:F≠0)
  (hd:d≤F.totalDegree)(hj:j≤F.weightedTotalDegree Fin.val)(a w:ℕ):
  slabSpace K a w⊓LinearMap.ker ψ.toLinearMap ≤
   (slabSpace K (a-d) (w-j)).map (LinearMap.mulLeft K F):=by
 intro P hP
 obtain⟨h,h₀⟩:=Submodule.mem_inf.mp hP
 obtain⟨G,rfl⟩:=(hp _).mp (LinearMap.mem_ker.mp h₀)
 refine⟨G,?_,rfl⟩
 by_cases hz:G=0
 · rw[hz];exact zero_mem _
 rw[slabSpace_iff,totalDegree_mul_of_isDomain hF hz,
  weightedTotalDegree_mul _ _ _ hF hz] at h
 apply slabSpace_iff.mpr
 omega
theorem slabRank(hp:∀P,ψ P=0↔F∣P)(hF:F≠0)
  (hd:d≤F.totalDegree)(hj:j≤F.weightedTotalDegree Fin.val)(a w:ℕ):
  (slab3 a w).card≤finrank K (slabImage ψ a w)+(slab3 (a-d) (w-j)).card:=by
 have hg:=(ψ.toLinearMap.domRestrict (slabSpace K a w)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,slabSize] at hg
 have hl:=Submodule.finrank_mono (slabKernel hp hF hd hj a w)
 have h':=hl.trans (Submodule.finrank_map_le _ _)
 rw[slabSize] at h'
 rw[←hg]
 exact Nat.add_le_add_left h' _
theorem slabChoose(ψ:MvPolynomial (Fin 3) K →ₐ[K] L)(a w:ℕ):
  ∃(r:ℕ) (v:Fin r→ Shape3),(∀i,v i∈slab3 a w) ∧
   LinearIndependent K (fun i=>ψ (monomial (v i) 1)) ∧
   finrank K (slabImage ψ a w)=r:=by
 let g: ↥(slab3 a w)→ L:=fun x=>ψ (monomial x.1 1)
 have hg:slabImage ψ a w=Submodule.span K (Set.range g):=by
  rw[slabImage,slabSpace,restrictSupport_eq_span,Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact⟨⟨x,hx⟩,rfl⟩
  rintro ⟨⟨x,hx⟩,rfl⟩
  exact⟨_,⟨x,hx,rfl⟩,rfl⟩
 obtain⟨ι,h,hh,he,hi⟩:=exists_linearIndependent' K g
 letI:Fintype ι:=Fintype.ofInjective h hh
 let e:=(Fintype.equivFin ι).symm
 refine⟨_,fun i=>(h (e i)).1,fun i=>(h (e i)).2,hi.comp e e.injective,?_⟩
 rw[hg,←he,finrank_span_eq_card hi]
theorem slabGrowth(hp:∀P,ψ P=0↔F∣P)(hF:F≠0)
  (hd:d≤F.totalDegree)(hj:j≤F.weightedTotalDegree Fin.val)
  (hw:0<W)(ha:W<A):
  ∃C:ℕ, ∀n:ℕ, ∃(r:ℕ) (v:Fin r→ Shape3),
   (∀i,v i∈slab3 (6*A*n) (6*W*n)) ∧
   LinearIndependent K (fun i=>ψ (monomial (v i) 1)) ∧
   9*(2*d*W^2+j*W*(4*A-3*W))*n^2≤2*r+C*(n+1):=by
 obtain⟨C,hC⟩:=slab3_estimate A W d j hw ha
 refine⟨C,fun n=> ?_⟩
 obtain⟨r,v,hv,hi,hr⟩:=slabChoose ψ (6*A*n) (6*W*n)
 refine⟨r,v,hv,hi,hC n r ?_⟩
 rw[←hr]
 exact slabRank hp hF hd hj _ _
end Aster71.Plane.BM18
end
end
section
/-! Lift the independent three-axis columns into the original four-axis roof. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.BM18
open Finset Module MvPolynomial Banner Contact
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
 {f:Polynomial Φ} [Fact (Irreducible f)]
 {ψ:MvPolynomial (Fin 3) (RootBase E f) →ₐ[RootBase E f] AdjoinRoot f}
 {F:MvPolynomial (Fin 3) (RootBase E f)}
 {A W d j a w:ℕ}
private def inject3(x:Shape3):Shape:=Finsupp.equivFunOnFinite.symm ![x 0,x 1,x 2,0]
private theorem image3(hψ:∀i,ψ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))(x:Shape3):
  ψ (monomial x 1)=algebraMap Φ (AdjoinRoot f) (φ (monomial (inject3 x) 1)):=by
 rw[monomial_eq,monomial_eq,Finsupp.prod_fintype _ _ (fun i=>pow_zero _),
   Finsupp.prod_fintype _ _ (fun i=>pow_zero _)]
 simp only[map_one,one_mul,map_prod,map_pow,hψ]
 simp only[Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
 change _=_*(_*(_*(_^0)))
 rw[pow_zero,mul_one]
 rfl
private theorem member3{x:Shape3}(hx:x∈slab3 a w):
  φ (monomial (inject3 x) 1)∈tailView φ a w (w+1):=by
 refine⟨monomial (inject3 x) 1,?_,rfl⟩
 apply(monomial_mem_restrictSupport _).mpr
 left
 apply strip_mem.mpr
 rw[deg_eq,ord_eq,tail_eq]
 obtain⟨hd,hw⟩:=slab3_iff.mp hx
 rw[(summary3 x).1] at hd
 rw[(summary3 x).2] at hw
 change x 0+x 1+x 2+0≤a∧x 1+2*x 2+3*0≤w∧2*x 2+3*0<w+1
 omega
theorem three
  (hψ:∀i,ψ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (hF:F≠0)(hp:∀P,ψ P=0↔F∣P)
  (hd:d≤F.totalDegree)(hj:j≤weightedTotalDegree Fin.val F)
  (hw:0<W)(ha:W<A):
  ∃C:ℕ, ∀n:ℕ, ∃(r:ℕ) (v:Fin r→Φ),
   (∀i,v i∈Banner.tailView φ (6*A*n) (6*W*n) (6*W*n+1)) ∧
   LinearIndependent (RootBase E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i)) ∧
   9*(2*d*W^2+j*W*(4*A-3*W))*n^2≤2*r+C*(n+1):=by
 obtain⟨C,hC⟩:=slabGrowth hp hF hd hj hw ha
 refine⟨C,fun n=> ?_⟩
 obtain⟨r,v,hv,hi,hr⟩:=hC n
 refine⟨r,fun i=>φ (monomial (inject3 (v i)) 1),fun i=>member3 (hv i),?_,hr⟩
 simp only[image3 hψ] at hi
 exact hi
end Aster71.Plane.BM18
end
end
