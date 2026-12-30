import ProximityPrize.SubmissionBinaryLower.SeedCoordinates
import ProximityPrize.SubmissionBinaryLower.ScaledShearRank6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uf8
open Polynomial ubi ubw ucq
open ucK u3T uck uoH
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K]
abbrev Slots (wY W s q T:ℕ):=Indices (width (wY:=wY) (W:=W) (s:=s) q T)
local notation "CP" => ContactPoly (Polynomial K)
noncomputable def read (wY W s q T:ℕ)(p:CP)(j:Slots wY W s q T):K :=
 (coord p j.1).coeff j.2.val
lemma u5N {wY W s q T:ℕ}(a:0< wY)(u:Slots wY W s q T -> K) :
  read wY W s q T (source q T u)=u:=by
 funext j;unfold read source;rw[coord_sum a];exact uAAY _ _ _ _
private lemma read_add (wY W s q T:ℕ)(p g:CP) :
  read wY W s q T (p+g)=read wY W s q T p+read wY W s q T g:=by
 funext j;simp[read,coord]
private lemma read_smul (wY W s q T:ℕ)(a:K)(p:CP) :
  read wY W s q T (cC (C a)*p)=a • read wY W s q T p:=by
 funext j;simp[read,coord,cC,coeff_C_mul]
noncomputable def multiples (f:CP)(wY W s q T:ℕ) :
  (Slots wY (W-wdeg wY f) (s-f.natDegree) q (T-mixed q f) -> K) →ₗ[K] (Slots wY W s q T -> K) where
 toFun u:=read wY W s q T (f*source q (T-mixed q f) u)
 map_add' u v:=by rw[source_add,mul_add,read_add]
 map_smul' a u:=by
  rw[uACE,mul_left_comm f _ _,read_smul];rfl
lemma uDAY [CharP K 2](f:CP)(wY W s q T:ℕ)(a:0< wY)(i:Irreducible f)(e:0< f.natDegree)(k:contactDeriv f=0)(g:Irreducible (liftCRat f))(u:Slots wY W s q T -> K)(b:u ∉ LinearMap.range (multiples f wY W s q T)) :
  resultant f (source q T u) f.natDegree s≠0:=by
 classical
 let G:=source q T u;obtain ⟨gD,gs,gW,gT⟩:=unI a u;have eg:read wY W s q T G=u:=u5N a u
 have d:G≠0:=by
  intro h;have l:u=0:=by rw[<-eg,h];funext j;simp[read,coord]
  exact b (l ▸ Submodule.zero_mem _)
 apply uABr f G f.natDegree s g rfl e gs d;rintro ⟨c,h⟩;obtain ⟨p,hp,pD,ps,pW,pT⟩:=uAaA i e d k gD q T wY W s gs gW gT ⟨c,h⟩;obtain ⟨v,hv⟩:=uAXN a p pD ps pW pT;apply b;refine ⟨v,?_⟩;change read wY W s q T (f*source q (T-mixed q f) v)=u;rw[hv,<-hp,eg]
end ProximityPrize.SubmissionBinaryLower.uf8
namespace ProximityPrize.SubmissionBinaryLower.ucz
open Polynomial ubi ubw uck
open ukq urm uAYL uf8
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K]
def localWidth {m s:ℕ}(q T:ℕ)(j:LocalBasisIdx m s):=T+1-q*localWeight j.1
abbrev Seeds (m s q T:ℕ):=Indices (localWidth (m:=m) (s:=s) q T)
abbrev Global (K:Type*)(w W s q T:ℕ):=Slots w W s q T -> K
abbrev Aux (K:Type*) {ι:Type*}(m k:ι -> ℕ)(s d q T H:ℕ) :=
 (i:ι) -> Seeds (m i-k i) (s-d) q (T-H) -> K
abbrev Rows (K:Type*) {ι:Type*}(m:ι -> ℕ)(s q T:ℕ) :=
 (i:ι) -> Seeds (m i) s q T -> K
noncomputable def pairing {α:Type*} [Fintype α](l:α -> ℕ)(entry:α -> K[X]) :
  (Indices l -> K) →ₗ[K] K[X] where
 toFun u:=∑ j,decode l u j*entry j
 map_add' u v:=by simp only[decode_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by simp only[uASx,mul_assoc,<- Finset.mul_sum,Polynomial.smul_eq_C_mul];rfl
variable {ι:Type*} {w W WF s d q T H:ℕ}
variable (m k:ι -> ℕ)(x:ι -> K)(y:ι -> K[X])(fc:KerDIdx w WF d -> K[X])
noncomputable def primary :
  (Global K w W s q T × Aux K m k s d q T H) →ₗ[K] Rows K m s q T :=
 LinearMap.pi fun i=>LinearMap.pi fun r =>
  (lcoeff K r.2.val).comp
   (((pairing (width q T) (fun e:KerDIdx w W s=>ugP (m i) s (C (x i)) (y i) e.1 r.1)).comp
     (LinearMap.fst K _ _)) -
    ((pairing (localWidth q (T-H)) (fun a:LocalBasisIdx (m i-k i) (s-d) =>
     uhA (C (x i)) (y i) fc a.1 r.1)).comp
     ((LinearMap.proj i).comp (LinearMap.snd K _ _))))
noncomputable def localized {l t:ℕ}(x:K)(y:K[X])(p:KerDIdx w l t -> K[X]):LocalPoly (Polynomial K) :=
 ∑ e,locC (p e)*udF (C x) y e.1
noncomputable def multiplier {m s:ℕ}(p:LocalBasisIdx m s -> K[X]):LocalPoly (Polynomial K) :=
 ∑ j,locC (p j)*udE j.1
lemma uyy [CharP K 2](h:0< w)(c:d<= s)(b:H<= T)(l:∀ i,(y i).natDegree<= q)(f:ucK.mixed q (∑ e,cC (fc e)*ucS e.1)<=H)(u:Global K w W s q T × Aux K m k s d q T H)(g:primary m k x y fc u=0)(i:ι) :
  twOrdGE (localized (x i) (y i) (decode (width q T) u.1) -
   localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (u.2 i))) (m i):=by
 apply uBgs h c (x i) (y i) (l i) b fc _ _ f
 .exact fun e=>u0F (fun j:KerDIdx w W s=>q*grade j.1) T u.1 e
 .exact fun e=>u0F (fun j:LocalBasisIdx (m i-k i) (s-d)=>q*localWeight j.1) (T-H) (u.2 i) e
 .intro j n hn
  have a:n<localWidth q T j:=by unfold localWidth;omega
  exact congrFun (congrFun g i) ⟨j,n,a⟩
lemma uAEd {α:Type*}(l:α -> ℕ)(i:α):decode (K:=K) l 0 i=0:=by
 unfold decode;change ((degreeLTEquiv K (l i)).symm 0).val=0;simp
lemma zero_aux [CharP K 2](hw:0< w)(o:d<= s)(n:H<= T)(hy:∀ i,(y i).natDegree<= q)(t:ucK.mixed q (∑ e,cC (fc e)*ucS e.1)<=H)(l:∀ i,twOrdGE (localized (x i) (y i) fc) (k i))(g:∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)(u:Global K w W s q T × Aux K m k s d q T H)(z:primary m k x y fc u=0)(hz:u.1=0):u.2=0:=by
 funext i r;have c:=uyy m k x y fc hw o n hy t u z i;rw[hz] at c
 have v:localized (x i) (y i) (decode (width (wY:=w) (W:=W) (s:=s) q T) (0:Slots w W s q T -> K))=0:=by
  simp[localized,uAEd,locC]
 rw[v] at c;have f:=uxQ (u3K (A:=Polynomial K) (m i)) c;rw[sub_sub_cancel (G:=LocalPoly (Polynomial K))] at f;have h:=uCY6 (decode (localWidth q (T-H)) (u.2 i)) (l i) (g i) f r.1;have j:=congrArg (fun p:K[X]=>p.coeff r.2.val) h
 cases r
 simpa only [uAAY,coeff_zero,Pi.zero_apply] using j
end ProximityPrize.SubmissionBinaryLower.ucz
section
namespace ProximityPrize.SubmissionBinaryLower.uACr
open Polynomial ubi ubw ucq
open uck uf8 ucz uoH
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K ι β ε:Type*} [Field K] [CharP K 2] [Fintype ι] [Fintype β] [Fintype ε]
variable {w W WF s d q T H:ℕ}
lemma interpolate (f:0< w)(n:d<= s)(l:H<= T)(m k:ι -> ℕ)(x:ι -> K)(y:ι -> K[X])(o:∀ i,(y i).natDegree<= q)(c:KerDIdx w WF d -> K[X])(F:ContactPoly (Polynomial K))(hF:F=∑ e,cC (c e)*ucS e.1)(height:ucK.mixed q F<= H)(ac:Irreducible F)(hR:0< F.natDegree)(dF:contactDeriv F=0)(aa:Irreducible (liftCRat F))(ad:∀ i,twOrdGE (localized (x i) (y i) c) (k i))(r:∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) c) a b≠0)(extra : ((Global K w W s q T × Aux K m k s d q T H) × (β -> K)) →ₗ[K] (ε -> K))(p:∀ z,extra ((0,0),z)=0 -> z=0)(t:(∑ i,Fintype.card (Seeds (m i) s q T))+Fintype.card ε +
    Fintype.card (Slots w (W-wdeg w F) (s-F.natDegree) q (T-ucK.mixed q F)) <
    Fintype.card (Slots w W s q T) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-d) q (T-H)))+Fintype.card β) :
  ∃ (u:Global K w W s q T)(v:Aux K m k s d q T H)(z:β -> K),
   extra ((u,v),z)=0/\resultant F (source q T u) F.natDegree s≠0 /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u) -
     localized (x i) (y i) c*multiplier (decode (localWidth q (T-H)) (v i))) (m i)) /\
   contactDeriv (source q T u)=0/\(source q T u).natDegree<= s /\
    wdeg w (source q T u)<= W/\ucK.mixed q (source q T u)<= T:=by
 classical
 let rows:=((primary m k x y c).comp (LinearMap.fst K _ (β -> K))).prod extra;let j:=(LinearMap.fst K (Global K w W s q T) (Aux K m k s d q T H)).comp (LinearMap.fst K _ (β -> K));have h:=hF ▸ height
 have unique:∀ a,rows a=0 -> j a=0 -> a=0:=by
  rintro ⟨⟨u,v⟩,z⟩ hz hu;have g:primary m k x y c (u,v)=0:=congrArg Prod.fst hz;have he:extra ((u,v),z)=0:=congrArg Prod.snd hz;change u=0 at hu;have hv:v=0:=zero_aux m k x y c f n l o h ad r (u,v) g hu;subst u;subst v
  have hh:=p z he;subst z;rfl
 have ab:Module.finrank K (Rows K m s q T × (ε -> K)) +
   Module.finrank K (Global K w (W-wdeg w F) (s-F.natDegree) q (T-ucK.mixed q F)) <
   Module.finrank K ((Global K w W s q T × Aux K m k s d q T H) × (β -> K)):=by
  simpa only [Rows,Global,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype] using t
 obtain ⟨⟨⟨u,v⟩,z⟩,hz,hout⟩:=uAAh rows j (multiples F w W s q T) unique ab;have g:primary m k x y c (u,v)=0:=congrArg Prod.fst hz
 exact ⟨u,v,z,congrArg Prod.snd hz,uDAY F w W s q T f ac hR dF aa u hout,
  uyy m k x y c f n l o h (u,v) g,unI f u⟩
end ProximityPrize.SubmissionBinaryLower.uACr
end
section
namespace ProximityPrize.SubmissionBinaryLower.unw
open ubi ubw uck uf8
open ucz ukq
open scoped BigOperators
set_option maxHeartbeats 2200000
lemma widths {α:Type*} [Fintype α](v:α -> ℕ)(q T:ℕ)(cap:∀ a,q*v a<= T+1) :
  Fintype.card (Indices (fun a=>T+1-q*v a))+q*(∑ a,v a) =
   Fintype.card α*(T+1):=by
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 rw[Finset.mul_sum,<-Finset.sum_add_distrib]
 calc
  _ = ∑ _:α,(T+1) :=
     Finset.sum_congr rfl (fun i _=>Nat.sub_add_cancel (cap i))
  _=_:=by simp
def globalSlope (w W s:ℕ) :=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,
  if k+r<= s/\k*(w-1)+r*w<= W then
   let a:=W-(k*(w-1)+r*w);let n:=a/(2*w)
   k*((n+1)*(a/2+1)-w*n*(n+1)/2)
  else 0
lemma slope_sum (wY W s:ℕ)(d:0< wY) :
  (∑ e∈ulV wY W s,e.1)=globalSlope wY W s:=by
 unfold ulV globalSlope;rw[Finset.sum_biUnion]
 .apply Finset.sum_congr rfl;intro k _
  rw[Finset.sum_biUnion]
  .apply Finset.sum_congr rfl;intro r _
   by_cases c:k+r <= s
   .simp only[c,↓reduceIte,true_and]
    by_cases a:k*(wY-1)+r*wY<=W
    .simp only[a,↓reduceIte]
     rw[Finset.sum_biUnion]
     .trans ∑ b∈Finset.range ((W-(k*(wY-1)+r*wY))/(2*wY)+1),
        k*((W-(k*(wY-1)+r*wY)-2*b*wY)/2+1)
      .apply Finset.sum_congr rfl;intro b _
       rw[Finset.sum_image]
       .simp[Finset.sum_const,smul_eq_mul,mul_comm]
       .intro g _ a2 _ h;exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      .rw[<-Finset.mul_sum,uAXZ wY (W-(k*(wY-1)+r*wY)) d]
     .intro i _ b2 _ hne
      dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
      simp only[Finset.mem_image] at hx1 hx2;rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h⟩
      exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
    .simp[a]
   .simp[c]
  .intro f _ r2 _ hne
   dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
   split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
   split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
   simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2;rcases hx1 with ⟨_,_,_,_,rfl⟩;rcases hx2 with ⟨_,_,_,_,h⟩
   exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
 .intro j _ k2 _ hne
  dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
  simp only[Finset.mem_biUnion] at hx1 hx2;rcases hx1 with ⟨f,_,hx1⟩;rcases hx2 with ⟨r2,_,hx2⟩
  split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
  split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
  simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2;rcases hx1 with ⟨_,_,_,_,rfl⟩;rcases hx2 with ⟨_,_,_,_,h⟩
  exact hne (Prod.mk.inj h).1.symm
lemma uAg0 (w W s:ℕ)(a:0< w) :
  (∑ e:KerDIdx w W s,grade e.1)=uACk w W s+globalSlope w W s:=by
 rw[Finset.sum_coe_sort];simp only[grade,Finset.sum_add_distrib];rw[<-uD10 w W s a,<-slope_sum w W s a];simp only[yWeightSum,Finset.sum_add_distrib]
lemma u7P (w W s:ℕ)(c:1< w)(e:KerDIdx w W s) :
  grade e.1<=W/(w-1):=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩;have bound:=((uew w W s (by omega) k r b a).mp he).2.2
 apply (Nat.le_div_iff_mul_le (by omega:0< w-1)).mpr
 change (2*b+r+k)*(w-1)<= W;have h:=Nat.mul_le_mul_left (2*b+r) (Nat.sub_le w 1);nlinarith only[h,bound]
lemma uAUm (m s:ℕ)(e:LocalBasisIdx m s):localWeight e.1 <= s+2*m:=by
 rcases e with ⟨⟨u,j,a,b⟩,he⟩;have h:=(ujg m s u j a b).mp he;change u+j+2*b<= s+2*m;omega
lemma global_dim (w W s q T:ℕ)(b:1< w)(a:q*(W/(w-1))<= T+1) :
  Fintype.card (Slots w W s q T)+q*(∑ e:KerDIdx w W s,grade e.1) =
   udw w W s*(T+1):=by
 have h:=widths (fun e:KerDIdx w W s=>grade e.1) q T
  (fun e=>(Nat.mul_le_mul_left q (u7P w W s b e)).trans a)
 rwa [u3u _ _ _ (by omega)] at h
lemma local_dim (m s q T:ℕ)(a:q*(s+2*m)<= T+1) :
  Fintype.card (Seeds m s q T)+q*(∑ e:LocalBasisIdx m s,localWeight e.1)=rankKerD m s*(T+1):=by
 have h:=widths (fun e:LocalBasisIdx m s=>localWeight e.1) q T
  (fun e=>(Nat.mul_le_mul_left q (uAUm m s e)).trans a)
 rwa [u3v] at h
end ProximityPrize.SubmissionBinaryLower.unw
end
namespace ProximityPrize.SubmissionBinaryLower.ul7
open Polynomial ubi ucq
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type*}
local notation "B" => BiPoly K
section Parity
variable [CommRing K] [IsDomain K]
noncomputable def flow (a b v:B):B:=b*dXBi v+a*v.derivative
private lemma flow_add (a b p q:B) :
  flow a b (p+q)=flow a b p+flow a b q:=by
 simp only[flow,dXBi_add,derivative_add];ring
private lemma flow_mul (a b p q:B) :
  flow a b (p*q)=flow a b p*q+p*flow a b q:=by
 simp only[flow,dXBi_mul,derivative_mul];ring
private lemma flow_one (a b:B):flow a b 1=0:=by
 have h:dXBi (1:B)=0:=by ext j;simp[coeff_dXBi,coeff_one];split_ifs<;>simp
 simp[flow,h]
private lemma uAvI (a b v h:B)(c:flow a b v=h*v)(n:ℕ) :
  flow a b (v^n)=(n:B)*h*v^n:=by
 induction n with
 | zero=>simp[flow_one]
 | succ n ih=>rw[pow_succ,flow_mul,ih,c,Nat.cast_succ];ring
private lemma flow_sum (a b:B)(v:ℕ -> B)(n:ℕ) :
  flow a b (∑ j∈Finset.range n,v j) = ∑ j∈Finset.range n,flow a b (v j):=by
 induction n with
 | zero =>
  have h:dXBi (0:B)=0:=by ext j;simp[coeff_dXBi]
  simp[flow,h]
 | succ n ih=>rw[Finset.sum_range_succ,Finset.sum_range_succ,flow_add,ih]
private lemma uDLr (a b:ℕ -> B)(n:ℕ)(c:a 0=0)(d:b n=0)(h:∀ j< n,a (j+1) = -b j) :
  (∑ j∈Finset.range (n+1),(a j+b j))=0:=by
 rw[Finset.sum_add_distrib,Finset.sum_range_succ' a,Finset.sum_range_succ b,c,d,add_zero,add_zero];rw[Finset.sum_congr rfl (fun j hj=>h j (Finset.mem_range.mp hj)),Finset.sum_neg_distrib,neg_add_cancel]
variable [CharP K 2]
lemma uAWq (F G:ContactPoly K)(s:ℕ)(hF:F.natDegree<=1)(hG:G.natDegree<= s)(e:contactDeriv F=0)(f:contactDeriv G=0) :
  flow (F.coeff 0) (F.coeff 1) (resultant F G 1 s) =
   (s:B)*dXBi (F.coeff 1)*resultant F G 1 s:=by
 classical
 let a:=F.coeff 0;let b:=F.coeff 1;let h:=dXBi b
 have r:dXBi a=0:=by
  simpa [a,uhv] using congrArg (fun p:ContactPoly K=>p.coeff 0) e
 have w:a.derivative=h:=by
  have hx:h+a.derivative=0:=by
   simpa [h,b,a,uhv] using congrArg (fun p:ContactPoly K=>p.coeff 1) e
  have o:(2:B)=0:=CharP.cast_eq_zero _ 2;linear_combination hx-h*o
 have y:b.derivative=0:=by
  have c:=congrArg (fun p:ContactPoly K=>p.coeff 2) e
  have h2:=coeff_eq_zero_of_natDegree_lt (show F.natDegree<2 by omega)
  have g:dXBi (0:B)=0:=by ext j;simp[coeff_dXBi]
  simpa [b,uhv,h2,g] using c
 have ha:flow a b a=h*a:=by simp[flow,r,w];ring
 have z:flow a b b=h*b:=by simp[flow,y,h];ring
 let p (j:ℕ):=b*dXBi (G.coeff j)*a^j*b^(s-j);let t (j:ℕ):=a*(G.coeff j).derivative*a^j*b^(s-j)
 have k:dXBi (G.coeff 0)=0:=by
  simpa [uhv] using congrArg (fun v:ContactPoly K=>v.coeff 0) f
 have q:(G.coeff s).derivative=0:=by
  have c:=congrArg (fun v:ContactPoly K=>v.coeff (s+1)) f
  have d:=coeff_eq_zero_of_natDegree_lt (show G.natDegree< s+1 by omega)
  have g:dXBi (0:B)=0:=by ext j;simp[coeff_dXBi]
  simpa [uhv,d,g] using c
 have i:(∑ j∈Finset.range (s+1),(p j+t j))=0:=by
  apply uDLr _ _ _ (by simp[p,k]) (by simp[t,q])
  intro j hj
  have c:dXBi (G.coeff (j+1))+(G.coeff j).derivative=0:=by
   simpa [uhv] using congrArg (fun v:ContactPoly K=>v.coeff (j+1)) f
  have d:dXBi (G.coeff (j+1)) = -(G.coeff j).derivative:=eq_neg_of_add_eq_zero_left c;dsimp[p,t];rw[d,show s-j=(s-(j+1))+1 by omega,pow_succ,pow_succ];ring
 rw[unr]
 change flow a b (∑ j∈Finset.range (s+1),G.coeff j*a^j*b^(s-j)) =
  (s:B)*h*∑ j∈Finset.range (s+1),G.coeff j*a^j*b^(s-j)
 rw[flow_sum,Finset.mul_sum]
 have l (j:ℕ) (hj:j∈Finset.range (s+1)) :
   flow a b (G.coeff j*a^j*b^(s-j)) =
    (p j+t j)+(s:B)*h*(G.coeff j*a^j*b^(s-j)):=by
  have x:j<= s:=by simpa using hj
  rw[flow_mul,flow_mul,uAvI _ _ _ _ ha,uAvI _ _ _ _ z]
  have m:((s-j:ℕ):B)+(j:B)=(s:B):=by
   simpa only [Nat.cast_add] using congrArg (fun n:ℕ=>(n:B)) (Nat.sub_add_cancel x)
  dsimp[p,t,flow];linear_combination h*G.coeff j*a^j*b^(s-j)*m
 rw[Finset.sum_congr rfl l,Finset.sum_add_distrib,i,zero_add]
lemma next_layer {a b π φ eigen:B}(c:Prime π)(e:¬ π∣flow a b π)(d:flow a b φ=eigen*φ)(j:ℕ)(i:π^(2*j+1)∣φ) :
  π^(2*j+2)∣φ:=by
 obtain ⟨u,hu⟩:=i;have g:(2:B)=0:=CharP.cast_eq_zero _ 2
 have k:flow a b (π^(2*j))=0:=by
  rw[show 2*j=j+j by omega,pow_add,flow_mul]
  linear_combination flow a b (π^j)*π^j*g
 rw[hu,pow_succ,flow_mul,flow_mul,k,zero_mul,zero_add] at d
 have f:flow a b π*u=π*(eigen*u-flow a b u):=by
  apply mul_left_cancel₀ (pow_ne_zero (2*j) c.ne_zero);linear_combination d
 have h:π∣flow a b π*u:=⟨_,f⟩;obtain ⟨v,hv⟩:=(c.dvd_or_dvd h).resolve_left e;refine ⟨v,?_⟩;rw[hu,hv,show 2*j+2=(2*j+1)+1 by omega,pow_succ];ring
lemma uDG7 (F G:ContactPoly K)(x:K)(s j:ℕ)(g:F.natDegree<=1)(h:G.natDegree<= s)(e:contactDeriv F=0)(f:contactDeriv G=0)(c:¬ C ((Polynomial.X:Polynomial K)-C x)∣F.coeff 1)(i:C ((Polynomial.X:Polynomial K)-C x)^(2*j+1)∣resultant F G 1 s) :
  C ((Polynomial.X:Polynomial K)-C x)^(2*j+2)∣resultant F G 1 s:=by
 have m:Prime (C ((Polynomial.X:Polynomial K)-C x):B):=Polynomial.prime_C_iff.mpr (Polynomial.prime_X_sub_C x)
 have d:dXBi (C ((Polynomial.X:Polynomial K)-C x):B)=1:=by
  apply Polynomial.ext;intro k
  by_cases l:k=0
  .subst k;simp[coeff_dXBi]
  .simp[coeff_dXBi,coeff_C,coeff_one,l]
 apply next_layer m (a:=F.coeff 0) (b:=F.coeff 1) _ (uAWq F G s g h e f) j i;simpa only [flow,d,derivative_C,mul_one,mul_zero,add_zero] using c
end Parity
section WitnessRoots
variable [Field K]
end WitnessRoots
section RegularFibres
variable [CommRing K] [IsDomain K] [CharP K 2]
lemma uDHj (F G:ContactPoly K)(s J:ℕ)(b:(F.coeff 0).natDegree<=5)(c:(F.coeff 1).natDegree<=4)(d:∀ j≤ s,G.coeff j≠0 -> (G.coeff j).natDegree+j<=J) :
  (resultant F G 1 s).natDegree<=J+4*s:=by
 rw[unr];refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj=>?_)
 dsimp only[Function.comp_apply]
 by_cases h0:G.coeff j=0
 .simp[h0]
 .have a:j<= s:=by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
  have e:=d j a h0;have g:(F.coeff 0^j).natDegree<=j*5:=natDegree_pow_le.trans (Nat.mul_le_mul_left j b);have h:(F.coeff 1^(s-j)).natDegree<=(s-j)*4:=natDegree_pow_le.trans (Nat.mul_le_mul_left _ c);have f:=natDegree_mul_le (p:=G.coeff j) (q:=F.coeff 0^j);exact natDegree_mul_le.trans (by omega)
end RegularFibres
section WitnessEvaluation
variable [Field K] [CharP K 2]
omit [CharP K 2] in
private lemma uAuS (G:ContactPoly K)(P:Polynomial K)(s:ℕ)(a:G.natDegree<= s) :
  ubw.evalContact G P =
   ∑ j∈Finset.range (s+1),(G.coeff j).eval P*P.derivative^j:=by
 unfold ubw.evalContact;rw[Polynomial.eval_map];exact Polynomial.eval₂_eq_sum_range' (evalRingHom P) (Nat.lt_succ_of_le a) P.derivative
lemma uzM (F G:ContactPoly K)(P:Polynomial K)(s:ℕ)(c:F.natDegree<=1)(d:G.natDegree<= s)(a:ubw.evalContact F P=0) :
  (resultant F G 1 s).eval P =
   ((F.coeff 1).eval P)^s*ubw.evalContact G P:=by
 rw[uAuS F P 1 c] at a;simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one] at a
 have h0:(F.coeff 0).eval P=(F.coeff 1).eval P*P.derivative:=by
  have b:(2:Polynomial K)=0:=CharP.cast_eq_zero _ 2;linear_combination a-((F.coeff 1).eval P*P.derivative)*b
 rw[unr,uAuS G P s d,Finset.mul_sum];rw[<-coe_evalRingHom,map_sum];refine Finset.sum_congr rfl fun j hj=>?_
 simp only[map_mul,map_pow,coe_evalRingHom,h0,mul_pow]
 have h:((F.coeff 1).eval P)^j*((F.coeff 1).eval P)^(s-j)=((F.coeff 1).eval P)^s:=by
  rw[<-pow_add];congr 1;have:=Finset.mem_range.mp hj;omega
 linear_combination (G.coeff j).eval P*P.derivative^j*h
lemma uA88 (F G:ContactPoly K)(P:Polynomial K)(x:K)(s b:ℕ)(d:F.natDegree<=1)(e:G.natDegree<= s)(c:ubw.evalContact F P=0)(unit:IsCoprime ((Polynomial.X:Polynomial K)-C x) ((F.coeff 1).eval P))(g:C ((Polynomial.X:Polynomial K)-C x)^(2*b)∣resultant F G 1 s) :
  ((Polynomial.X:Polynomial K)-C x)^(2*b)∣ubw.evalContact G P:=by
 obtain ⟨Q,hQ⟩:=g;have h:=congrArg (fun f:B=>f.eval P) hQ
 simp only[eval_mul,eval_pow,eval_C,uzM F G P s d e c] at h;have a:IsCoprime (((Polynomial.X:Polynomial K)-C x)^(2*b)) (((F.coeff 1).eval P)^s):=unit.pow;exact a.dvd_of_dvd_mul_left ⟨_,h⟩
end WitnessEvaluation
end ProximityPrize.SubmissionBinaryLower.ul7
namespace ProximityPrize.SubmissionBinaryLower.ubo
open Polynomial ubi ubw ucq
open ucK uck ucz uf8
open ufW ucV
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K] [CharP K 2]
private lemma uAPb {F:ContactPoly (Polynomial K)} {q h:ℕ}(f:mixed q F<= h)(k:ℕ):WtLE 0 q 1 h (F.coeff k):=by
 intro a b l hc;let p:=((F.coeff k).coeff b).coeff a;have c:p.coeff l≠0:=hc;have g:p≠0:=fun e=>c (by simp[e])
 have i:=le_natDegree_of_ne_zero c;have d:=(ujW q h F).mp f k b a g;change p.natDegree+q*(b+k)<=_ at d;simp only[zero_mul,zero_add,one_mul];rw[Nat.mul_add] at d;omega
private lemma pow_weight {q h:ℕ} {p:BiPoly (Polynomial K)}(a:WtLE 0 q 1 h p)(b:ℕ) :
  WtLE 0 q 1 (b*h) (p^b):=by
 induction b with
 | zero =>
  intro i j l hn
  by_cases d:j=0<;>by_cases c:i=0<;>by_cases e:l=0 <;>
   simp_all [c3,coeff_one]
 | succ b ih =>
  simpa only [Nat.succ_mul,pow_succ] using ih.mul a
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial K))):=AddMonoidAlgebra.commRing
lemma uv9 (F G:ContactPoly (Polynomial K))(q H T s:ℕ)(c:mixed q F<=H)(d:mixed q G<=T) :
  WtLE (F:=K) 0 q 1 (T+s*H) (show BiPoly (Polynomial K) from Polynomial.resultant F G 1 s):=by
 rw[unr];intro a b l hn;rw[c3_sum] at hn;obtain ⟨j,hj,hc⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn;have e:=(uAPb d j).mul (pow_weight (uAPb c 0) j);have f:=(e.mul (pow_weight (uAPb c 1) (s-j))) a b l hc;have:j+(s-j)=s:=Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj));rw[<-this,Nat.add_mul];omega
def start (m s i:ℕ):=2*m+3*s-2*i
abbrev Slice (m s b J:ℕ):=Σ i:Fin b,Fin (J+4*s-start m s i+1)
abbrev Tests (m s b J cap:ℕ):=Slice m s b J × Fin (cap+1)
variable {w W s q T:ℕ}
noncomputable def phi (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(u:Global K w W s q T):BiPoly (Polynomial K) :=
 uiq x y (resultant F (source q T u) 1 s)
lemma phi_add (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(u v:Global K w W s q T) :
  phi F x y (u+v)=phi F x y u+phi F x y v:=by
 simp only[phi,source_add,unr,coeff_add,add_mul,Finset.sum_add_distrib,map_add]
lemma phi_smul (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(c:K)(u:Global K w W s q T) :
  phi F x y (c • u)=c • phi F x y u:=by
 unfold phi;rw[uACE];simp only[unr,cC,coeff_C_mul,mul_assoc,<- Finset.mul_sum,map_mul,u7h];rw[Algebra.smul_def];rfl
noncomputable def equations (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(m b J cap:ℕ) : Global K w W s q T →ₗ[K] (Tests m s b J cap -> K) where
 toFun u r:=c3 (phi F x y u) (2*r.1.1.val) (start m s r.1.1+r.1.2.val) r.2.val
 map_add' u v:=by funext r;simp only[phi_add,c3_add,Pi.add_apply]
 map_smul' c u:=by funext r;simp only[phi_smul,u92,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
lemma tests_zero (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(m b J H:ℕ)(n:0< w)(o:y.natDegree<= q)(e:mixed q F<= H)(u:Global K w W s q T)(k:equations F x y m b J (T+s*H) u=0)(i j:ℕ)(f:i< b)(r:2*m+3*s<=2*i+j)(p:j<= J+4*s) :
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 ext l;have c:start m s i<= j:=by unfold start;omega
 have g:j-start m s i<J+4*s-start m s i+1:=by omega
 by_cases hl:l< T+s*H+1
 .have a:=congrFun k (⟨⟨⟨i,f⟩,⟨j-start m s i,g⟩⟩,⟨l,hl⟩⟩:Tests m s b J (T+s*H))
  change (((phi F x y u).coeff (start m s i+(j-start m s i))).coeff (2*i)).coeff l=0 at a;simpa only [Nat.add_sub_of_le c,coeff_zero] using a
 .rw[coeff_zero]
  by_contra hn
  have h:=uv9 F (source q T u) q H T s e (unI n u).2.2.2;have d:=ut7.uw4 _ x y q (T+s*H) h o (2*i) j l hn;simp only[zero_mul,zero_add,one_mul] at d;omega
lemma card_tests (m s b J cap:ℕ)(c:2*m<= J+s)(a:b<= m) :
  Fintype.card (Tests m s b J cap)=(b*(J+s-2*m+1)+b*(b-1))*(cap+1):=by
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
 congr 1
 calc
  _ = ∑ i:Fin b,(J+4*s-start m s i+1):=Finset.sum_congr rfl (fun i _=>Fintype.card_fin _)
  _ = ∑ i∈Finset.range b,(J+4*s-start m s i+1):=Fin.sum_univ_eq_sum_range (fun i:ℕ=>J+4*s-start m s i+1) b
  _=_:=uoH.uBEh J s m b c a
abbrev TightTests (m s b J q cap:ℕ) :=
  Σ p:Slice m s b J,Fin (cap + 1 - q * (start m s p.1 + p.2))
noncomputable def uACT (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(m b J cap:ℕ) : Global K w W s q T →ₗ[K] (TightTests m s b J q cap -> K) where
 toFun u r:=c3 (phi F x y u) (2 * r.1.1.val) (start m s r.1.1 + r.1.2.val) r.2.val
 map_add' u v:=by funext r;simp only[phi_add,c3_add,Pi.add_apply]
 map_smul' c u:=by funext r;simp only[phi_smul,u92,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
lemma uAms (F:ContactPoly (Polynomial K))(x:K)(y:K[X])(m b J H:ℕ)(o : 0 < w)(p : y.natDegree <= q)(f : mixed q F <= H)(u:Global K w W s q T)(n : uACT F x y m b J (T + s * H) u = 0)(i j:ℕ)(g : i < b)(t : 2 * m + 3 * s <= 2 * i + j)(r : j <= J + 4 * s) :
  ((phi F x y u).coeff j).coeff (2 * i) = 0:=by
 ext l;have d : start m s i <= j:=by unfold start;omega
 have h : j - start m s i < J + 4 * s - start m s i + 1:=by omega
 by_cases hl : l < T + s * H + 1 - q * j
 . have a : start m s i + (j - start m s i) = j:=Nat.add_sub_of_le d
   have c:=congrFun n (⟨⟨⟨i,g⟩,⟨j - start m s i,h⟩⟩,⟨l,by simpa only [a] using hl⟩⟩ :
     TightTests m s b J q (T + s * H))
   change (((phi F x y u).coeff (start m s i + (j - start m s i))).coeff (2 * i)).coeff l = 0 at c;simpa only [a,coeff_zero] using c
 . rw [coeff_zero]
   by_contra hn
   have k:=uv9 F (source q T u) q H T s f (unI o u).2.2.2;have e:=ut7.uw4 _ x y q (T + s * H) k p (2 * i) j l hn;simp only[zero_mul,zero_add,one_mul] at e;omega
def usd (m s b J:ℕ) : ℕ :=
  let a:=J + s - 2 * m + 1
  3 * b * a * (J + 2 * m + 7 * s) + 3 * b * (b - 1) * (4 * m + 6 * s - 1) - 2 * b * (b - 1) * (2 * b - 1)
private lemma uDg7 (a L:ℕ) :
  2 * ∑ t ∈ Finset.range L,(a + t) = L * (2 * a + L - 1):=by
 induction L with
 | zero=>simp
 | succ k ih =>
   rw [Finset.sum_range_succ,Nat.mul_add,ih]
   cases k with
   | zero=>simp
   | succ k' =>
     have h1 : 2 * a + (k' + 1) - 1 = 2 * a + k':=by omega
     have h2 : 2 * a + (k' + 1 + 1) - 1 = 2 * a + k' + 1:=by omega
     rw [h1,h2];ring
private lemma uDhB (m s b J:ℕ)(r : 2 * m <= J + s)(y : b <= m) :
  6 * ∑ i ∈ Finset.range b,∑ t ∈ Finset.range (J + 4 * s - start m s i + 1),(start m s i + t) =
    usd m s b J:=by
 induction b with
 | zero=>simp [usd]
 | succ k ih =>
   have q : k <= m:=by omega
   rw [Finset.sum_range_succ,Nat.mul_add,ih q];have h1:=uDg7 (start m s k) (J + 4 * s - start m s k + 1);have x : start m s k = 2 * m + 3 * s - 2 * k:=rfl;have v : 2 * k <= 2 * m + 3 * s:=by omega
   have w : start m s k <= J + 4 * s:=by omega
   have l : 6 * ∑ t ∈ Finset.range (J + 4 * s - start m s k + 1),(start m s k + t) =
     3 * (J + 4 * s - start m s k + 1) * (start m s k + (J + 4 * s)):=by
    have : 2 * start m s k + (J + 4 * s - start m s k + 1) - 1 = start m s k + (J + 4 * s):=by omega
    rw [this] at h1;linarith
   rw [l];unfold usd;dsimp only;have f : (k + 1) - 1 = k:=by omega
   have c:J + s - 2 * m + 1 + 2 * k = J + 4 * s - start m s k + 1:=by omega
   have a:J + 2 * m + 7 * s - 2 * k = start m s k + (J + 4 * s):=by omega
   cases k with
   | zero =>
     simp only[Nat.zero_sub,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.sub_zero,
       Nat.zero_add,Nat.mul_one] at c a ⊢
     rw [<- c,<- a,Nat.sub_zero];ring
   | succ k' =>
     have e : 2 * (k' + 1) * ((k' + 1) - 1) * (2 * (k' + 1) - 1) <=
       3 * (k' + 1) * (J + s - 2 * m + 1) * (J + 2 * m + 7 * s) +
       3 * (k' + 1) * ((k' + 1) - 1) * (4 * m + 6 * s - 1):=by
      have p : 2 * (k' + 1) - 1 <= 4 * m + 6 * s - 1:=by omega
      have hle : 2 * (k' + 1) * ((k' + 1) - 1) * (2 * (k' + 1) - 1) <=
        3 * (k' + 1) * ((k' + 1) - 1) * (4 * m + 6 * s - 1):=by
       gcongr;norm_num
      omega
     have d : 2 * (k' + 1 + 1) * (k' + 1) * (2 * (k' + 1 + 1) - 1) <=
       3 * (k' + 1 + 1) * (J + s - 2 * m + 1) * (J + 2 * m + 7 * s) +
       3 * (k' + 1 + 1) * (k' + 1) * (4 * m + 6 * s - 1):=by
      have p : 2 * (k' + 1 + 1) - 1 <= 4 * m + 6 * s - 1:=by omega
      have hle : 2 * (k' + 1 + 1) * (k' + 1) * (2 * (k' + 1 + 1) - 1) <=
        3 * (k' + 1 + 1) * (k' + 1) * (4 * m + 6 * s - 1):=by
       gcongr;norm_num
      omega
     have n : 1 <= 4 * m + 6 * s:=by omega
     have o : 2 * (k' + 1) <= J + 2 * m + 7 * s:=by omega
     rw [<- c,<- a,f]
     zify [e,d,n,o,r]
     have g : ((k' + 1 - 1:ℕ) : ℤ) = k':=by omega
     have h : ((2 * (k' + 1) - 1:ℕ) : ℤ) = 2 * k' + 1:=by omega
     have j : ((2 * (k' + 1 + 1) - 1:ℕ) : ℤ) = 2 * k' + 3:=by omega
     rw [g,h,j];ring
lemma uvV (m s b J q cap:ℕ)(c : 2 * m <= J + s)(a : b <= m)(f : q * (J + 4 * s) <= cap + 1) :
  6 * Fintype.card (TightTests m s b J q cap) + q * usd m s b J =
    6 * ((b * (J + s - 2 * m + 1) + b * (b - 1)) * (cap + 1)):=by
 rw [Fintype.card_sigma]
 simp only[Fintype.card_fin]
 rw [Fintype.sum_sigma]
 have d :
   (∑ i:Fin b,∑ t:Fin (J + 4 * s - start m s i + 1),(cap + 1 - q * (start m s i + t))) +
   q * (∑ i:Fin b,∑ t:Fin (J + 4 * s - start m s i + 1),(start m s i + t)) =
   (∑ i:Fin b,∑ _t:Fin (J + 4 * s - start m s i + 1),(cap + 1)):=by
  rw [Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro t _
  have h : start m s i + t.val <= J + 4 * s:=by have:=t.isLt;unfold start at *;omega
  have j : q * (start m s i + t.val) <= cap + 1:=(Nat.mul_le_mul_left q h).trans f
  omega
 have g : (∑ i:Fin b,∑ _t:Fin (J + 4 * s - start m s i + 1),(cap + 1)) =
   (b * (J + s - 2 * m + 1) + b * (b - 1)) * (cap + 1):=by
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,<- Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>J + 4 * s - start m s i + 1) b]
  change (∑ i ∈ Finset.range b,(J + 4 * s - (2 * m + 3 * s - 2 * i) + 1)) * (cap + 1) = _
  rw [uoH.uBEh J s m b c a]
 have e : (∑ i:Fin b,∑ t:Fin (J + 4 * s - start m s i + 1),(start m s i + t)) =
   ∑ i ∈ Finset.range b,∑ t ∈ Finset.range (J + 4 * s - start m s i + 1),(start m s i + t):=by
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>∑ t:Fin (J + 4 * s - start m s i + 1),(start m s i + t)) b]
  apply Finset.sum_congr rfl;intro i _
  exact Fin.sum_univ_eq_sum_range (fun t:ℕ=>start m s i + t) _
 have h6:=congrArg (6 * ·) d
 rw [Nat.mul_add,g,e,<- Nat.mul_assoc,Nat.mul_comm 6 q,Nat.mul_assoc,
   uDhB m s b J c a] at h6
 exact h6
end ProximityPrize.SubmissionBinaryLower.ubo
section
namespace ProximityPrize.SubmissionBinaryLower.ug8
open Polynomial ufW ubi ubw uck uf8
open ucz udC ueF ukL
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Fibre K):=AddMonoidAlgebra.commRing
abbrev ACols (K:Type*)(s J T H d b:ℕ):=udC.Aux K b (auxBox s J T H d)
abbrev Eqs (K:Type*)(s J T H b:ℕ):=udC.Aux K b (testBox s J T H)
noncomputable def localSource {w W s q T:ℕ}(x:K)(y:K[X]) :
  Global K w W s q T →ₗ[K] (Fibre K)[X] where
 toFun u:=localized x y (decode (width q T) u)
 map_add' u v:=by simp only[localized,decode_add,locC,map_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by
  simp only[localized,uASx,locC,map_mul,mul_assoc,<-Finset.mul_sum];rw[Algebra.smul_def];rfl
variable {U:Type*} [AddCommGroup U] [Module K U]
variable {s J T H d b:ℕ}
noncomputable def quotient (i:ℕ) : (U × ACols K s J T H d b) →ₗ[K] Fibre K :=
 if hi:i< b then
  (comb3 (auxBox s J T H d i)).comp ((LinearMap.proj (⟨i,hi⟩:Fin b)).comp (LinearMap.snd K _ _))
 else 0
noncomputable def tests (F : (Fibre K)[X])(a L:Fibre K)(g:U →ₗ[K] (Fibre K)[X]) :
  (U × ACols K s J T H d b) →ₗ[K] Eqs K s J T H b :=
 equations F a L (g.comp (LinearMap.fst K _ _)) quotient b (testBox s J T H)
lemma uBCb (u:U × ACols K s J T H d b)(i:ℕ)(a:i< b) :
  Bounds (quotient i u) (s+3*i) (J+5*i-d) (T+i*H-H):=by
 apply (in_box _ _ _ _).mp;rw[quotient,dite_eq_left a];change comb3 (auxBox s J T H d i) (u.2 ⟨i,a⟩)∈supp (auxBox s J T H d i);exact u6f _ _
lemma detects (F : (Fibre K)[X])(a L:Fibre K)(g:U →ₗ[K] (Fibre K)[X])(v:U × ACols K s J T H d b)(l:H<= T)(o:d<= J)(i:∀ j,Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)(n:Bounds a 0 5 0)(m:Bounds L 0 d H)(k:∀ j,Bounds ((g v.1).coeff j) (s+3*j) J T)(f:tests F a L g v=0):remainderConditions F a L b (g v.1) :=
 by
  let c:=g.comp (LinearMap.fst K U (ACols K s J T H d b));let e:=quotient (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b);have h:=covered F a L c e v s J T H d b l o i n m k (uBCb v);exact uAhl F a L c e b (testBox s J T H) v h f
lemma unique_aux (F : (Fibre K)[X])(a L:Fibre K)(g:U →ₗ[K] (Fibre K)[X])(v:U × ACols K s J T H d b)(o:H<= T)(r:d<= J)(h:L≠0)(m:∀ j,Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)(q:Bounds a 0 5 0)(p:Bounds L 0 d H)(n:∀ j,Bounds ((g v.1).coeff j) (s+3*j) J T)(k:tests F a L g v=0)(t:g v.1=0):v.2=0:=by
 funext i c;let f:=g.comp (LinearMap.fst K U (ACols K s J T H d b));let e:=quotient (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b);have l:=covered F a L f e v s J T H d b o r m q p n (uBCb v);have x:=uBQc F a L h f e b (testBox s J T H) v l k t i.val i.isLt
 have w:comb3 (auxBox s J T H d i) (v.2 i)=0:=by
  simpa only [e,quotient,dite_eq_left i.isLt,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.snd_apply] using x
 have eq:=congrArg (extr3 (auxBox s J T H d i)) w;rw[uAeJ,map_zero] at eq;exact congrFun eq c
end ProximityPrize.SubmissionBinaryLower.ug8
end
section
namespace ProximityPrize.SubmissionBinaryLower.ukd
open Polynomial ufW ubi ubw uck ucz
open udC ueF ug8
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Fibre K):=AddMonoidAlgebra.commRing
private lemma boxed_sum {α:Type*}(B:Finset α) {r w z:ℕ}(p:α -> Fibre K)(h:∀ i∈B,Bounds (p i) r w z):Bounds (∑ i∈B,p i) r w z:=by
 apply (in_box _ _ _ _).mp;intro a b l ho;rw[c3_sum];exact Finset.sum_eq_zero (fun i hi=>(in_box _ _ _ _).mpr (h i hi) a b l ho)
def Series (p:(Fibre K)[X])(r w z:ℕ):Prop :=
  ∀ j,Bounds (p.coeff j) (r+2*j) w z
private lemma point {r w z:ℕ} {p:Fibre K}(h:∀ a b l,c3 p a b l≠0 -> a<= r/\b<= w/\l<= z):Bounds p r w z :=
 ⟨fun a b l hn=>by simpa using (h a b l hn).1,
  fun a b l hn=>by simpa using (h a b l hn).2.1,
  fun a b l hn=>by simpa using (h a b l hn).2.2⟩
lemma term (t w r:ℕ)(p:K[X])(c:ℕ)(g:r<= c+2*t) :
  Series (monomial t (monomial w (monomial r p))) c w p.natDegree:=by
 intro j;apply point
 intro a b l h
 by_cases e:t=j<;>by_cases f:w=b<;>by_cases d:r=a <;>
  simp[c3,coeff_monomial,Finsupp.single_apply,e,f,d] at h
 exact ⟨by omega,by omega,le_natDegree_of_ne_zero h⟩
lemma Series.mono {p:(Fibre K)[X]} {r w z a b c:ℕ}(h:Series p r w z)(f:r<= a)(d:w<= b)(e:z<= c):Series p a b c :=
 fun j=>(h j).mono (by omega) d e
lemma Series.add {p h:(Fibre K)[X]} {r w z:ℕ}(d:Series p r w z)(c:Series h r w z) :
  Series (p+h) r w z:=by
 intro j;rw[coeff_add];apply (in_box _ _ _ _).mp
 intro a b l ho;rw[c3_add,(in_box _ _ _ _).mpr (d j) a b l ho,(in_box _ _ _ _).mpr (c j) a b l ho,add_zero]
lemma Series.mul {p h:(Fibre K)[X]} {r w z a b c:ℕ}(e:Series p r w z)(d:Series h a b c) :
  Series (p*h) (r+a) (w+b) (z+c):=by
 intro j;rw[coeff_mul];apply boxed_sum
 intro u hu;have f:=Finset.HasAntidiagonal.mem_antidiagonal.mp hu;exact ((e u.1).mul (d u.2)).mono (by omega) le_rfl le_rfl
lemma const (p:K[X]):Series (locC p) 0 0 p.natDegree:=by simpa only [locC,monomial_zero_left] using term 0 0 0 p 0 (by omega)
lemma Series.pow {p:(Fibre K)[X]} {r w z:ℕ}(a:Series p r w z)(i:ℕ) :
  Series (p^i) (i*r) (i*w) (i*z):=by
 induction i with
 | zero=>simpa [locC] using const (1:K[X])
 | succ i ih=>simpa only [pow_succ,Nat.succ_mul] using ih.mul a
lemma linearSlope:Series (locR:LocalPoly (Polynomial K)) 1 0 0:=by simpa [locR,monomial_zero_left,monomial_one_one_eq_X] using term 0 0 1 (1:K[X]) 1 (by decide)
lemma ordinate:Series (locW:LocalPoly (Polynomial K)) 0 1 0:=by simpa [locW,monomial_zero_left,monomial_one_one_eq_X] using term 0 1 0 (1:K[X]) 0 (by decide)
lemma spatial:Series (locT:LocalPoly (Polynomial K)) 0 0 0:=by simpa [locT,monomial_zero_left,monomial_one_one_eq_X] using term 1 0 0 (1:K[X]) 0 (by decide)
lemma uA0J:Series (localU:LocalPoly (Polynomial K)) 0 2 0:=by
 unfold localU;apply Series.add (by simpa using (ordinate (K:=K)).pow 2)
 have a:=term 1 0 2 (1:K[X]) 0 (by decide)
 convert a.mono le_rfl (by decide:0<=2) (by simp) using 1
 simp only[locR,locT,<-C_mul_X_pow_eq_monomial,map_one,one_mul,pow_zero,pow_one,mul_one,map_pow];exact mul_comm _ _
lemma basis (x:K)(y:K[X])(q:ℕ)(c:y.natDegree<= q)(k r b a:ℕ) :
  Series (udF (C x) y (k,r,b,a)) (k+r) (2*b+r) (q*(2*b+r)):=by
 have x0:Series (locC (C x)) 0 0 0:=by simpa using const (C x)
 have x2:Series (locC ((C x)^2)) 0 0 0:=by simpa [<-map_pow] using const (C (x^2))
 have f:(y^2).natDegree<=2*q:=natDegree_pow_le.trans (Nat.mul_le_mul_left 2 c)
 have e:Series (locC y+locC (C x)*locR+locW) 1 1 q :=
  (((const y).mono (by decide) (by decide) c).add ((x0.mul linearSlope).mono (by decide) (by decide) (by omega))).add
   (ordinate.mono (by decide) le_rfl (by omega))
 have d:Series (locC (y^2)+localU) 0 2 (2*q) :=
  ((const _).mono le_rfl (by decide) f).add (uA0J.mono le_rfl le_rfl (by omega))
 have base:=((((linearSlope (K:=K)).pow k).mul (e.pow r)).mul ((x2.add spatial).pow a)).mul (d.pow b);unfold udF
 convert base using 1<;>simp<;>ring
lemma sum (x:K)(y:K[X])(q:ℕ)(j:y.natDegree<= q) {w W s J T:ℕ}(h:0< w)(c:KerDIdx w W s -> K[X])(g:∀ e,c e≠0 -> (c e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<= T)(f:∀ e,c e≠0 -> 2*e.1.2.2.1+e.1.2.1<= J) :
  Series (localized x y c) s J T:=by
 intro i;unfold localized;rw[finsetSum_coeff];apply boxed_sum;intro e _
 by_cases d:c e=0
 .rw[d];simp only[locC,map_zero,zero_mul,coeff_zero]
  exact point (fun a b l hn=>False.elim (hn (uAaB a b l)))
 rcases e with ⟨⟨k,r,b,a⟩,he⟩;have m:=((uew w W s h k r b a).mp he).2.1;exact (((const _).mul (basis x y q j k r b a) i).mono (by omega) (by simpa using f _ d) (g _ d))
end ProximityPrize.SubmissionBinaryLower.ukd
end
section
namespace ProximityPrize.SubmissionBinaryLower.umH
open Polynomial ubi ubw ucK uck uf8
open ucz udC ueF ug8 ukd
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K] [CharP K 2]
lemma uAW8 {w W s q T:ℕ}(c:1< w)(x:K)(y:K[X])(d:y.natDegree<= q)(u:Global K w W s q T)(j:ℕ) :
  Bounds ((localSource x y u).coeff j) (s+3*j) (W/(w-1)) T:=by
 have h:=ukd.sum (J:=W/(w-1)) (T:=T) x y q d (by omega:0< w) (decode (width q T) u)
 have f (e:KerDIdx w W s) (hn:decode (width q T) u e≠0) :
   (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<= T:=by
  have a:=u0F (fun e:KerDIdx w W s=>q*grade e.1) T u e hn
  change (decode (width q T) u e).natDegree+q*grade e.1<= T at a;have he:2*e.1.2.2.1+e.1.2.1<= grade e.1:=by unfold grade;omega
  have:=Nat.mul_le_mul_left q he;omega
 have g (e:KerDIdx w W s) (_:decode (width q T) u e≠0):2*e.1.2.2.1+e.1.2.1<= W/(w-1):=by
  have b:=unw.u7P w W s c e;unfold grade at b;omega
 exact (h f g j).mono (by omega) le_rfl le_rfl
lemma uAeL {w WF q H:ℕ}(b:0< w)(x:K)(y:K[X])(j:y.natDegree<= q)(a:KerDIdx w WF 1 -> K[X])(F:ContactPoly (Polynomial K))(c:F=∑ e,cC (a e)*ucS e.1)(height:mixed q F<= H)(d:∀ i,(F.coeff i).natDegree<=5) :
  Series (localized x y a) 1 5 H:=by
 have h:=ukd.sum (J:=5) (T:=H) x y q j b a
 have l (e:KerDIdx w WF 1) (hn:a e≠0):(a e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<= H:=by
  have n:=uASr b a (c ▸ height) e hn;have o:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1);omega
 have m (e:KerDIdx w WF 1) (hn:a e≠0):2*e.1.2.2.1+e.1.2.1<=5:=by
  have g:coord F e=a e:=c ▸ coord_sum b a e;have f:coord F e≠0:=g ▸ hn
  have h1:(F.coeff e.1.1).coeff (2*e.1.2.2.1+e.1.2.1)≠0:=by
   intro k;apply f;simp[coord,k]
  exact (le_natDegree_of_ne_zero h1).trans (d _)
 exact h l m
lemma uAHy {w WF q H:ℕ}(d:0< w)(x:K)(y:K[X])(f:y.natDegree<= q)(a:KerDIdx w WF 1 -> K[X])(F:ContactPoly (Polynomial K))(c:F=∑ e,cC (a e)*ucS e.1)(height:mixed q F<= H)(b:∀ i,(F.coeff i).natDegree<=5)(j:ℕ) :
  Bounds ((localized x y a).coeff (j+1)) (3*(j+1)) 5 H:=by
 exact (uAeL d x y f a F c height b (j+1)).mono (by omega) le_rfl le_rfl
end ProximityPrize.SubmissionBinaryLower.umH
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAYJ
open Polynomial ufW udC ueF ukd
set_option maxHeartbeats 1000000
variable {K:Type*} [Field K]
