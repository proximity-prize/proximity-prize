import ProximityPrize.SubmissionLower.BMRoot18
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
section
/-! Counting degrees on the first three coordinates in an independent coefficient field. -/
noncomputable section
namespace aaa.Plane.bcB
open Finset Module MvPolynomial
open scoped Classical
variable{a w d j r s n A W:ℕ}
abbrev u8Q:=Fin 3 →₀ ℕ
abbrev u8P:=Σ _i:ℕ,Σ _k:ℕ,ℕ
def u8S(a w:ℕ):Finset u8P:=
 (range (w/2+1)).sigma fun i=>(range (w-2*i+1)).sigma fun k=>range (a-i-k+1)
def u80(t:u8P):u8Q:=Finsupp.equivFunOnFinite.symm ![t.2.2,t.2.1,t.1]
def u8T(a w:ℕ):Finset u8Q:=
 (u8S a w).image u80 |>.filter (fun x=>x.degree≤a)
theorem dfB(x:u8Q):
  x.degree=x 0+x 1+x 2∧Finsupp.weight Fin.val x=x 1+2*x 2:=by
 rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,add_assoc]
 omega
theorem u8X{x:u8Q}:x∈u8T a w↔
  x.degree≤a∧Finsupp.weight Fin.val x≤w:=by
 rw[u8T,mem_filter]
 constructor
 · rintro ⟨hx,he⟩
   obtain⟨t,ht,rfl⟩:=mem_image.mp hx
   refine⟨he,?_⟩
   simp only[u8S,mem_sigma,mem_range] at ht
   rw[(dfB _).2]
   change t.2.1+2*t.1≤w
   omega
 rintro ⟨hd,hw⟩
 refine⟨mem_image.mpr ⟨⟨x 2,x 1,x 0⟩,?_,?_⟩,hd⟩
 · rw[(dfB _).1] at hd
   rw[(dfB _).2] at hw
   simp only[u8S,mem_sigma,mem_range]
   omega
 ext i
 fin_cases i<;>rfl
theorem u8Y(h:w≤a):(u8T a w).card =
  ∑i∈range (w/2+1), ∑k∈range (w-2*i+1),(a-i-k+1):=by
 have hinj:Function.Injective u80:=by
  rintro ⟨i,k,t⟩ ⟨j,l,u⟩ he
  have hi:i=j:=DFunLike.congr_fun he 2
  have hk:k=l:=DFunLike.congr_fun he 1
  have ht:t=u:=DFunLike.congr_fun he 0
  rw[hi,hk,ht]
 have hh:∀x∈(u8S a w).image u80,x.degree≤a:=by
  intro x hx
  obtain⟨t,ht,rfl⟩:=mem_image.mp hx
  simp only[u8S,mem_sigma,mem_range] at ht
  rw[(dfB _).1]
  change t.2.2+t.2.1+t.1≤a
  omega
 rw[u8T,filter_eq_self.mpr hh,card_image_of_injective _ hinj,u8S]
 simp only[card_sigma,card_range]
theorem u8R(h:w≤a){i:ℕ}(hi:i∈range (w/2+1)):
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
theorem u8U(h:w≤a):
  2*(u8T a w).card=(2*a+2-w)*(w/2+1)*(w+1-w/2):=by
 rw[u8Y h,mul_sum]
 refine Eq.trans (sum_congr rfl (g:=fun i=>(w-2*i+1)*(2*a+2-w))
  (fun i hi=>u8R h hi)) ?_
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
theorem u8Z(h:w≤a):8*(u8T a w).card≤(2*a+2-w)*(w+2)^2:=by
 have ht:4*(w/2+1)*(w+1-w/2)≤(w+2)^2:=by
  have hh:w/2+1+(w+1-w/2)=w+2:=by omega
  rw[←hh]
  have h₀:=Nat.div_add_mod w 2
  have h₁:=Nat.mod_lt w (by decide:0<2)
  rcases (show w+1-w/2=w/2+1∨w+1-w/2=w/2+2 by omega) with e|e<;>rw[e]<;>nlinarith
 rw[show(8:ℕ)=4*2 by decide,mul_assoc,u8U h]
 nlinarith [Nat.mul_le_mul_left (2*a+2-w) ht]
theorem u8W(h:w≤a):
  8*(u8T (6*a) (6*w)).card=(2*(6*a)+2-6*w)*(6*w+2)^2:=by
 rw[show(8:ℕ)=4*2 by decide,mul_assoc,u8U (by omega:6*w≤6*a),
  show 6*w/2=3*w by omega,show 6*w+1-3*w=3*w+1 by omega]
 ring
private def cubic(A W:ℤ):=(2*A+2-W)*(W+2)^2
private theorem ai0(A W d j:ℕ)(ha:W<A):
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
theorem u8V(A W d j:ℕ)(hw:0<W)(ha:W<A):
  ∃C:ℕ, ∀n r:ℕ,
   (u8T (6*A*n) (6*W*n)).card≤r+(u8T (6*A*n-d) (6*W*n-j)).card →
   9*(2*d*W^2+j*W*(4*A-3*W))*n^2≤2*r+C*(n+1):=by
 obtain⟨C,hC⟩:=ai0 A W d j ha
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
   have hbig:=u8W h₄
   rw[←mul_assoc,←mul_assoc] at hbig
   have hsmall:=u8Z h₃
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
    have:D*n^2*36+8*(u8T (6*A*n-d) (6*W*n-j)).card ≤
      8*(u8T (6*A*n) (6*W*n)).card+C*(n+1):=by nlinarith
    nlinarith
   exact hn'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _)
 change z*n^2≤_
 calc
  z*n^2≤z*(d+j)*(n+1):=by
   rw[sq,←mul_assoc]
   exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  _≤_:=le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) (Nat.le_add_left ..)
end aaa.Plane.bcB
end
end
section
/-! The image of the three-axis slab loses at most one translated copy by the principal relation. -/
noncomputable section
namespace aaa.Plane.bcB
open Finset Module MvPolynomial
open scoped Classical
variable{a w d j r s n A W:ℕ}
variable{K L:Type} [Field K][Field L][Algebra K L]
 {ψ:MvPolynomial (Fin 3) K →ₐ[K] L}{F G:MvPolynomial (Fin 3) K}
def u89(K:Type)[Field K](a w:ℕ):=
 restrictSupport K (↑(u8T a w):Set u8Q)
def u84(ψ:MvPolynomial (Fin 3) K →ₐ[K] L)(a w:ℕ):=
 (u89 K a w).map ψ.toLinearMap
instance u82:Module.Finite K (u89 K a w):=
 Module.Finite.of_basis (basisRestrictSupport K _)
instance u85:Module.Finite K (u84 ψ a w):=by
 unfold u84
 infer_instance
theorem u88(K:Type)[Field K](a w:ℕ):
  finrank K (u89 K a w)=(u8T a w).card:=by
 rw[u89,finrank_eq_card_basis (basisRestrictSupport K _)]
 exact Fintype.card_coe _
theorem u9a:G∈u89 K a w↔
  G.totalDegree≤a∧G.weightedTotalDegree Fin.val ≤w:=by
 rw[u89,mem_restrictSupport_iff]
 constructor
 · exact fun h=>⟨Finset.sup_le fun x hx=>(u8X.mp (h hx)).1,
    Finset.sup_le fun x hx=>(u8X.mp (h hx)).2⟩
 intro h x hx
 exact u8X.mpr ⟨(le_totalDegree hx).trans h.1,
  (Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans h.2⟩
theorem u86(hp:∀P,ψ P=0↔F∣P)(hF:F≠0)
  (hd:d≤F.totalDegree)(hj:j≤F.weightedTotalDegree Fin.val)(a w:ℕ):
  u89 K a w⊓LinearMap.ker ψ.toLinearMap ≤
   (u89 K (a-d) (w-j)).map (LinearMap.mulLeft K F):=by
 intro P hP
 obtain⟨h,h₀⟩:=Submodule.mem_inf.mp hP
 obtain⟨G,rfl⟩:=(hp _).mp (LinearMap.mem_ker.mp h₀)
 refine⟨G,?_,rfl⟩
 by_cases hz:G=0
 · rw[hz];exact zero_mem _
 rw[u9a,totalDegree_mul_of_isDomain hF hz,
  weightedTotalDegree_mul _ _ _ hF hz] at h
 apply u9a.mpr
 omega
theorem u87(hp:∀P,ψ P=0↔F∣P)(hF:F≠0)
  (hd:d≤F.totalDegree)(hj:j≤F.weightedTotalDegree Fin.val)(a w:ℕ):
  (u8T a w).card≤finrank K (u84 ψ a w)+(u8T (a-d) (w-j)).card:=by
 have hg:=(ψ.toLinearMap.domRestrict (u89 K a w)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,u88] at hg
 have hl:=Submodule.finrank_mono (u86 hp hF hd hj a w)
 have h':=hl.trans (Submodule.finrank_map_le _ _)
 rw[u88] at h'
 rw[←hg]
 exact Nat.add_le_add_left h' _
theorem u81(ψ:MvPolynomial (Fin 3) K →ₐ[K] L)(a w:ℕ):
  ∃(r:ℕ) (v:Fin r→u8Q),(∀i,v i∈u8T a w) ∧
   LinearIndependent K (fun i=>ψ (monomial (v i) 1)) ∧
   finrank K (u84 ψ a w)=r:=by
 let g: ↥(u8T a w)→ L:=fun x=>ψ (monomial x.1 1)
 have hg:u84 ψ a w=Submodule.span K (Set.range g):=by
  rw[u84,u89,restrictSupport_eq_span,Submodule.map_span]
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
theorem u83(hp:∀P,ψ P=0↔F∣P)(hF:F≠0)
  (hd:d≤F.totalDegree)(hj:j≤F.weightedTotalDegree Fin.val)
  (hw:0<W)(ha:W<A):
  ∃C:ℕ, ∀n:ℕ, ∃(r:ℕ) (v:Fin r→u8Q),
   (∀i,v i∈u8T (6*A*n) (6*W*n)) ∧
   LinearIndependent K (fun i=>ψ (monomial (v i) 1)) ∧
   9*(2*d*W^2+j*W*(4*A-3*W))*n^2≤2*r+C*(n+1):=by
 obtain⟨C,hC⟩:=u8V A W d j hw ha
 refine⟨C,fun n=> ?_⟩
 obtain⟨r,v,hv,hi,hr⟩:=u81 ψ (6*A*n) (6*W*n)
 refine⟨r,v,hv,hi,hC n r ?_⟩
 rw[←hr]
 exact u87 hp hF hd hj _ _
end aaa.Plane.bcB
end
end
section
/-! Lift the independent three-axis columns into the original four-axis roof. -/
noncomputable section
namespace aaa.Plane.bcB
open Finset Module MvPolynomial aab adI
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
 {f:Polynomial Φ} [Fact (Irreducible f)]
 {ψ:MvPolynomial (Fin 3) (bcD E f) →ₐ[bcD E f] AdjoinRoot f}
 {F:MvPolynomial (Fin 3) (bcD E f)}
 {A W d j a w:ℕ}
private def u9c(x:u8Q):Shape:=Finsupp.equivFunOnFinite.symm ![x 0,x 1,x 2,0]
private theorem u9b(hψ:∀i,ψ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))(x:u8Q):
  ψ (monomial x 1)=algebraMap Φ (AdjoinRoot f) (φ (monomial (u9c x) 1)):=by
 rw[monomial_eq,monomial_eq,Finsupp.prod_fintype _ _ (fun i=>pow_zero _),
   Finsupp.prod_fintype _ _ (fun i=>pow_zero _)]
 simp only[map_one,one_mul,map_prod,map_pow,hψ]
 simp only[Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
 change _=_*(_*(_*(_^0)))
 rw[pow_zero,mul_one]
 rfl
private theorem u9d{x:u8Q}(hx:x∈u8T a w):
  φ (monomial (u9c x) 1)∈ahc φ a w (w+1):=by
 refine⟨monomial (u9c x) 1,?_,rfl⟩
 apply(monomial_mem_restrictSupport _).mpr
 left
 apply afA.mpr
 rw[adW,ad8,aen]
 obtain⟨hd,hw⟩:=u8X.mp hx
 rw[(dfB x).1] at hd
 rw[(dfB x).2] at hw
 change x 0+x 1+x 2+0≤a∧x 1+2*x 2+3*0≤w∧2*x 2+3*0<w+1
 omega
theorem three
  (hψ:∀i,ψ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (hF:F≠0)(hp:∀P,ψ P=0↔F∣P)
  (hd:d≤F.totalDegree)(hj:j≤weightedTotalDegree Fin.val F)
  (hw:0<W)(ha:W<A):
  ∃C:ℕ, ∀n:ℕ, ∃(r:ℕ) (v:Fin r→Φ),
   (∀i,v i∈aab.ahc φ (6*A*n) (6*W*n) (6*W*n+1)) ∧
   LinearIndependent (bcD E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i)) ∧
   9*(2*d*W^2+j*W*(4*A-3*W))*n^2≤2*r+C*(n+1):=by
 obtain⟨C,hC⟩:=u83 hp hF hd hj hw ha
 refine⟨C,fun n=> ?_⟩
 obtain⟨r,v,hv,hi,hr⟩:=hC n
 refine⟨r,fun i=>φ (monomial (u9c (v i)) 1),fun i=>u9d (hv i),?_,hr⟩
 simp only[u9b hψ] at hi
 exact hi
end aaa.Plane.bcB
end
end
