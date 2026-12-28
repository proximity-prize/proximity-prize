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
abbrev YMX (wY W s q T:ℕ):=kGQ (width (wY:=wY) (W:=W) (s:=s) q T)
local notation "CP" => Jf9 (Polynomial K)
noncomputable def read (wY W s q T:ℕ) (p:CP) (j:YMX wY W s q T):K:=
 (coord p j.1).coeff j.2.val
theorem u5N {wY W s q T:ℕ} (hw:0< wY) (u:YMX wY W s q T->K) :
  read wY W s q T (source q T u)=u:=by
 funext j
 unfold read source
 rw[coord_sum hw]
 exact uAAY _ _ _ _
private theorem read_add (wY W s q T:ℕ) (p g:CP) :
  read wY W s q T (p+g)=read wY W s q T p+read wY W s q T g:=by
 funext j
 simp[read,coord]
private theorem read_smul (wY W s q T:ℕ) (a:K) (p:CP) :
  read wY W s q T (cC (C a)*p)=a • read wY W s q T p:=by
 funext j
 simp[read,coord,cC,coeff_C_mul]
noncomputable def multiples (f:CP) (wY W s q T:ℕ) :
  (YMX wY (W-wdeg wY f) (s-f.natDegree) q (T-mixed q f)->K) →ₗ[K] (YMX wY W s q T->K) where
 toFun u:=read wY W s q T (f*source q (T-mixed q f) u)
 map_add' u v:=by rw[source_add,mul_add,read_add]
 map_smul' a u:=by
  rw[kGV,mul_left_comm f _ _,read_smul];rfl
theorem zyk [CharP K 2] (f:CP) (wY W s q T:ℕ) (hw:0< wY)
  (al:Irreducible f) (hR:0< f.natDegree) (dF:JfU f=0)
  (ak:Irreducible (kd2 f))
  (u:YMX wY W s q T->K) (outside:u ∉ LinearMap.range (multiples f wY W s q T)) :
  resultant f (source q T u) f.natDegree s≠0:=by
 classical
 let G:=source q T u
 obtain ⟨gD,gs,gW,gT⟩:=unI hw u
 have eg:read wY W s q T G=u:=u5N hw u
 have gne:G≠0:=by
  intro h
  have hu:u=0:=by rw[←eg,h];funext j;simp[read,coord]
  exact outside (hu ▸ Submodule.zero_mem _)
 apply kd4 f G f.natDegree s ak rfl hR gs gne
 rintro ⟨c,h⟩
 obtain ⟨p,hp,pD,ps,pW,pT⟩:=kHc al hR gne dF gD q T wY W s gs gW gT ⟨c,h⟩
 obtain ⟨v,hv⟩:=kHa hw p pD ps pW pT
 apply outside
 refine ⟨v,?_⟩
 change read wY W s q T (f*source q (T-mixed q f) v)=u
 rw[hv,←hp,eg]
end ProximityPrize.SubmissionBinaryLower.uf8
namespace ProximityPrize.SubmissionBinaryLower.ucz
open Polynomial ubi ubw uck
open ukq urm uAYL uf8
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K]
def YML {m s:ℕ} (q T:ℕ) (j:Jsr m s):=T+1-q*localWeight j.1
abbrev YMB (m s q T:ℕ):=kGQ (YML (m:=m) (s:=s) q T)
abbrev YMW (K:Type*) (w W s q T:ℕ):=YMX w W s q T->K
abbrev Aux (K:Type*) {ι:Type*} (m k:ι -> ℕ) (s d q T H:ℕ):=
 (i:ι)->YMB (m i-k i) (s-d) q (T-H)->K
abbrev Rows (K:Type*) {ι:Type*} (m:ι -> ℕ) (s q T:ℕ):=
 (i:ι)->YMB (m i) s q T->K
noncomputable def pairing {α:Type*} [Fintype α] (l:α -> ℕ) (entry:α ->K[X]) :
  (kGQ l->K) →ₗ[K] K[X] where
 toFun u:= ∑ j,decode l u j*entry j
 map_add' u v:=by simp only[decode_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by simp only[kGZ,mul_assoc,← Finset.mul_sum,Polynomial.smul_eq_C_mul];rfl
variable {ι:Type*} {w W WF s d q T H:ℕ}
variable (m k:ι -> ℕ) (x:ι ->K) (y:ι ->K[X]) (fc:Jsx w WF d->K[X])
noncomputable def primary :
  (YMW K w W s q T × Aux K m k s d q T H) →ₗ[K] Rows K m s q T:=
 LinearMap.pi fun i => LinearMap.pi fun r =>
  (lcoeff K r.2.val).comp
   (((pairing (width q T) (fun e:Jsx w W s => ugP (m i) s (C (x i)) (y i) e.1 r.1)).comp
     (LinearMap.fst K _ _)) -
    ((pairing (YML q (T-H)) (fun a:Jsr (m i-k i) (s-d) =>
     uhA (C (x i)) (y i) fc a.1 r.1)).comp
     ((LinearMap.proj i).comp (LinearMap.snd K _ _))))
noncomputable def localized {l t:ℕ} (x:K) (y:K[X])
  (p:Jsx w l t->K[X]):JsD (Polynomial K):=
 ∑ e,JQF (p e)*udF (C x) y e.1
noncomputable def multiplier {m s:ℕ} (p:Jsr m s->K[X]):JsD (Polynomial K):=
 ∑ j,JQF (p j)*udE j.1
theorem uyy [CharP K 2] (hw:0< w) (hd:d<=s) (hH:H<=T)
  (hy:∀ i,(y i).natDegree<=q)
  (hf:ucK.mixed q (∑ e,cC (fc e)*ucS e.1)<=H)
  (u:YMW K w W s q T × Aux K m k s d q T H)
  (hu:primary m k x y fc u=0) (i:ι) :
  JsG (localized (x i) (y i) (decode (width q T) u.1) -
   localized (x i) (y i) fc*multiplier (decode (YML q (T-H)) (u.2 i))) (m i):=by
 apply kHh hw hd (x i) (y i) (hy i) hH fc _ _ hf
 ·exact fun e => u0F (fun j:Jsx w W s => q*grade j.1) T u.1 e
 ·exact fun e => u0F (fun j:Jsr (m i-k i) (s-d) => q*localWeight j.1) (T-H) (u.2 i) e
 ·intro j n hn
  have hn':n<YML q T j:=by unfold YML;omega
  exact congrFun (congrFun hu i) ⟨j,n,hn'⟩
theorem uAEd {α:Type*} (l:α -> ℕ) (i:α):decode (K:=K) l 0 i=0:=by
 unfold decode
 change ((degreeLTEquiv K (l i)).symm 0).val=0
 simp
theorem zero_aux [CharP K 2] (hw:0< w) (hd:d<=s) (hH:H<=T)
  (hy:∀ i,(y i).natDegree<=q)
  (hf:ucK.mixed q (∑ e,cC (fc e)*ucS e.1)<=H)
  (ord:∀ i,JsG (localized (x i) (y i) fc) (k i))
  (exactOrd:∀ i,∃ a b,a+b=k i/\JQK (localized (x i) (y i) fc) a b≠0)
  (u:YMW K w W s q T × Aux K m k s d q T H)
  (hu:primary m k x y fc u=0) (hz:u.1=0):u.2=0:=by
 funext i r
 have hc:=uyy m k x y fc hw hd hH hy hf u hu i
 rw[hz] at hc
 have hg:localized (x i) (y i) (decode (width (wY:=w) (W:=W) (s:=s) q T) (0:YMX w W s q T->K))=0:=by
  simp[localized,uAEd,JQF]
 rw[hg] at hc
 have ak:=uxQ (u3K (A:=Polynomial K) (m i)) hc
 rw[sub_sub_cancel (G:=JsD (Polynomial K))] at ak
 have h:=kHi (decode (YML q (T-H)) (u.2 i)) (ord i) (exactOrd i) ak r.1
 have hz':=congrArg (fun p:K[X] => p.coeff r.2.val) h
 cases r
 simpa only [uAAY,coeff_zero,Pi.zero_apply] using hz'
end ProximityPrize.SubmissionBinaryLower.ucz
section
namespace ProximityPrize.SubmissionBinaryLower.uACr
open Polynomial ubi ubw ucq
open uck uf8 ucz uoH
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K ι β ε:Type*} [Field K] [CharP K 2] [Fintype ι] [Fintype β] [Fintype ε]
variable {w W WF s d q T H:ℕ}
theorem interpolate (hw:0< w) (hd:d<=s) (hH:H<=T)
  (m k:ι -> ℕ) (x:ι ->K) (y:ι ->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (fc:Jsx w WF d->K[X]) (F:Jf9 (Polynomial K))
  (hF:F=∑ e,cC (fc e)*ucS e.1) (height:ucK.mixed q F<=H)
  (ao:Irreducible F) (hR:0< F.natDegree) (dF:JfU F=0)
  (ak:Irreducible (kd2 F))
  (ord:∀ i,JsG (localized (x i) (y i) fc) (k i))
  (exactOrd:∀ i,∃ a b,a+b=k i/\JQK (localized (x i) (y i) fc) a b≠0)
  (extra:((YMW K w W s q T × Aux K m k s d q T H) × (β ->K)) →ₗ[K] (ε ->K))
  (extra_unique:∀ z,extra ((0,0),z)=0->z=0)
  (surplus:(∑ i,Fintype.card (YMB (m i) s q T))+Fintype.card ε +
    Fintype.card (YMX w (W-wdeg w F) (s-F.natDegree) q (T-ucK.mixed q F)) <
    Fintype.card (YMX w W s q T) +
    (∑ i,Fintype.card (YMB (m i-k i) (s-d) q (T-H)))+Fintype.card β) :
  ∃ (u:YMW K w W s q T) (v:Aux K m k s d q T H) (z:β ->K),
   extra ((u,v),z)=0/\resultant F (source q T u) F.natDegree s≠0/\
   (∀ i,JsG (localized (x i) (y i) (decode (width q T) u) -
     localized (x i) (y i) fc*multiplier (decode (YML q (T-H)) (v i))) (m i))/\
   JfU (source q T u)=0/\(source q T u).natDegree<=s/\
    wdeg w (source q T u)<=W/\ucK.mixed q (source q T u)<=T:=by
 classical
 let rows:=((primary m k x y fc).comp (LinearMap.fst K _ (β ->K))).prod extra
 let out:=(LinearMap.fst K (YMW K w W s q T) (Aux K m k s d q T H)).comp (LinearMap.fst K _ (β ->K))
 have am:=hF ▸ height
 have unique:∀ a,rows a=0->out a=0->a=0:=by
  rintro ⟨⟨u,v⟩,z⟩ hz hu
  have hp:primary m k x y fc (u,v)=0:=congrArg Prod.fst hz
  have he:extra ((u,v),z)=0:=congrArg Prod.snd hz
  change u=0 at hu
  have hv:v=0:=zero_aux m k x y fc hw hd hH hy am ord exactOrd (u,v) hp hu
  subst u;subst v
  have hh:=extra_unique z he
  subst z;rfl
 have al:Module.finrank K (Rows K m s q T × (ε ->K)) +
   Module.finrank K (YMW K w (W-wdeg w F) (s-F.natDegree) q (T-ucK.mixed q F)) <
   Module.finrank K ((YMW K w W s q T × Aux K m k s d q T H) × (β ->K)):=by
  simpa only [Rows,YMW,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype] using surplus
 obtain ⟨⟨⟨u,v⟩,z⟩,hz,hout⟩:=K2s rows out (multiples F w W s q T) unique al
 have hp:primary m k x y fc (u,v)=0:=congrArg Prod.fst hz
 exact ⟨u,v,z,congrArg Prod.snd hz,zyk F w W s q T hw ao hR dF ak u hout,
  uyy m k x y fc hw hd hH hy am (u,v) hp,unI hw u⟩
end ProximityPrize.SubmissionBinaryLower.uACr
end
section
namespace ProximityPrize.SubmissionBinaryLower.unw
open ubi ubw uck uf8
open ucz ukq
open scoped BigOperators
set_option maxHeartbeats 2200000
theorem widths {α:Type*} [Fintype α] (v:α -> ℕ) (q T:ℕ)
  (cap:∀ a,q*v a<=T+1) :
  Fintype.card (kGQ (fun a => T+1-q*v a))+q*(∑ a,v a) =
   Fintype.card α*(T+1):=by
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 rw[Finset.mul_sum,←Finset.sum_add_distrib]
 calc
  _ = ∑ _:α,(T+1):=
    Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (cap i))
  _=_:=by simp
def YN2 (w W s:ℕ):=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,
  if k+r<=s/\k*(w-1)+r*w<=W then
   let rem:=W-(k*(w-1)+r*w)
   let n:=rem/(2*w)
   k*((n+1)*(rem/2+1)-w*n*(n+1)/2)
  else 0
theorem slope_sum (wY W s:ℕ) (ak:0< wY) :
  (∑ e∈ulV wY W s,e.1)=YN2 wY W s:=by
 unfold ulV YN2
 rw[Finset.sum_biUnion]
 ·apply Finset.sum_congr rfl;intro k _
  rw[Finset.sum_biUnion]
  ·apply Finset.sum_congr rfl;intro r _
   by_cases hkr:k+r<=s
   ·simp only[hkr,↓reduceIte,true_and]
    by_cases hcost:k*(wY-1)+r*wY<=W
    ·simp only[hcost,↓reduceIte]
     rw[Finset.sum_biUnion]
     ·trans ∑ b∈Finset.range ((W-(k*(wY-1)+r*wY))/(2*wY)+1),
        k*((W-(k*(wY-1)+r*wY)-2*b*wY)/2+1)
      ·apply Finset.sum_congr rfl;intro b _
       rw[Finset.sum_image]
       ·simp[Finset.sum_const,smul_eq_mul,mul_comm]
       ·intro a1 _ a2 _ h;exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      ·rw[←Finset.mul_sum,Jot wY (W-(k*(wY-1)+r*wY)) ak]
     ·intro b1 _ b2 _ hne
      dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
      simp only[Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_,_,rfl⟩;rcases hx2 with ⟨_,_,h⟩
      exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
    ·simp[hcost]
   ·simp[hkr]
  ·intro r1 _ r2 _ hne
   dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
   split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
   split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
   simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2
   rcases hx1 with ⟨_,_,_,_,rfl⟩;rcases hx2 with ⟨_,_,_,_,h⟩
   exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
 ·intro k1 _ k2 _ hne
  dsimp only[Function.onFun];rw[Finset.disjoint_left];intro x hx1 hx2
  simp only[Finset.mem_biUnion] at hx1 hx2
  rcases hx1 with ⟨r1,_,hx1⟩;rcases hx2 with ⟨r2,_,hx2⟩
  split_ifs at hx1<;>[skip;simp at hx1;simp at hx1]
  split_ifs at hx2<;>[skip;simp at hx2;simp at hx2]
  simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2
  rcases hx1 with ⟨_,_,_,_,rfl⟩;rcases hx2 with ⟨_,_,_,_,h⟩
  exact hne (Prod.mk.inj h).1.symm
theorem YNe (w W s:ℕ) (hw:0< w) :
  (∑ e:Jsx w W s,grade e.1)=JXT w W s+YN2 w W s:=by
 rw[Finset.sum_coe_sort]
 simp only[grade,Finset.sum_add_distrib]
 rw[←yQq w W s hw,←slope_sum w W s hw]
 simp only[JR0,Finset.sum_add_distrib]
theorem u7P (w W s:ℕ) (hw:1< w) (e:Jsx w W s) :
  grade e.1<=W/(w-1):=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have bound:=((uew w W s (by omega) k r b a).mp he).2.2
 apply (Nat.le_div_iff_mul_le (by omega:0< w-1)).mpr
 change (2*b+r+k)*(w-1)<=W
 have h:=Nat.mul_le_mul_left (2*b+r) (Nat.sub_le w 1)
 nlinarith only[h,bound]
theorem YNa (m s:ℕ) (e:Jsr m s):localWeight e.1<=s+2*m:=by
 rcases e with ⟨⟨u,j,a,b⟩,he⟩
 have h:=(ujg m s u j a b).mp he
 change u+j+2*b<=s+2*m;omega
theorem global_dim (w W s q T:ℕ) (hw:1< w) (hcap:q*(W/(w-1))<=T+1) :
  Fintype.card (YMX w W s q T)+q*(∑ e:Jsx w W s,grade e.1) =
   udw w W s*(T+1):=by
 have h:=widths (fun e:Jsx w W s => grade e.1) q T
  (fun e => (Nat.mul_le_mul_left q (u7P w W s hw e)).trans hcap)
 rwa [u3u _ _ _ (by omega)] at h
theorem local_dim (m s q T:ℕ) (hc:q*(s+2*m)<=T+1) :
  Fintype.card (YMB m s q T)+q*(∑ e:Jsr m s,localWeight e.1)=Jcl m s*(T+1):=by
 have h:=widths (fun e:Jsr m s => localWeight e.1) q T
  (fun e => (Nat.mul_le_mul_left q (YNa m s e)).trans hc)
 rwa [u3v] at h
end ProximityPrize.SubmissionBinaryLower.unw
end
namespace ProximityPrize.SubmissionBinaryLower.ul7
open Polynomial ubi ucq
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type*}
local notation "B" => Jas K
section Parity
variable [CommRing K] [IsDomain K]
noncomputable def flow (f₀ f₁ v:B):B:=f₁*dXBi v+f₀*v.derivative
private lemma flow_add (a b p q:B) :
  flow a b (p+q)=flow a b p+flow a b q:=by
 simp only[flow,Jg1,derivative_add];ring
private lemma flow_mul (a b p q:B) :
  flow a b (p*q)=flow a b p*q+p*flow a b q:=by
 simp only[flow,dXBi_mul,derivative_mul];ring
private lemma flow_one (a b:B):flow a b 1=0:=by
 have h:dXBi (1:B)=0:=by ext j;simp[coeff_dXBi,coeff_one];split_ifs<;>simp
 simp[flow,h]
private lemma a8 (a b v h:B) (hv:flow a b v=h*v) (n:ℕ) :
  flow a b (v^n)=(n:B)*h*v^n:=by
 induction n with
 | zero => simp[flow_one]
 | succ n ih => rw[pow_succ,flow_mul,ih,hv,Nat.cast_succ];ring
private lemma flow_sum (a b:B) (v:ℕ ->B) (n:ℕ) :
  flow a b (∑ j∈Finset.range n,v j) = ∑ j∈Finset.range n,flow a b (v j):=by
 induction n with
 | zero =>
  have h:dXBi (0:B)=0:=by ext j;simp[coeff_dXBi]
  simp[flow,h]
 | succ n ih => rw[Finset.sum_range_succ,Finset.sum_range_succ,flow_add,ih]
private lemma ab (a b:ℕ ->B) (n:ℕ) (h₀:a 0=0) (hn:b n=0)
  (h:∀ j< n,a (j+1) = -b j) :
  (∑ j∈Finset.range (n+1),(a j+b j))=0:=by
 rw[Finset.sum_add_distrib,Finset.sum_range_succ' a,Finset.sum_range_succ b,h₀,hn,add_zero,add_zero]
 rw[Finset.sum_congr rfl (fun j hj => h j (Finset.mem_range.mp hj)),Finset.sum_neg_distrib,neg_add_cancel]
variable [CharP K 2]
theorem YNb (F G:Jf9 K) (s:ℕ) (hF:F.natDegree<=1)
  (hG:G.natDegree<=s) (dF:JfU F=0) (dG:JfU G=0) :
  flow (F.coeff 0) (F.coeff 1) (resultant F G 1 s) =
   (s:B)*dXBi (F.coeff 1)*resultant F G 1 s:=by
 classical
 let a:=F.coeff 0
 let b:=F.coeff 1
 let h:=dXBi b
 have am:dXBi a=0:=by
  simpa [a,uhv] using congrArg (fun p:Jf9 K => p.coeff 0) dF
 have al:a.derivative=h:=by
  have hx:h+a.derivative=0:=by
   simpa [h,b,a,uhv] using congrArg (fun p:Jf9 K => p.coeff 1) dF
  have ak:(2:B)=0:=CharP.cast_eq_zero _ 2
  linear_combination hx-h*ak
 have bY:b.derivative=0:=by
  have hh:=congrArg (fun p:Jf9 K => p.coeff 2) dF
  have h2:=coeff_eq_zero_of_natDegree_lt (show F.natDegree<2 by omega)
  have hz:dXBi (0:B)=0:=by ext j;simp[coeff_dXBi]
  simpa [b,uhv,h2,hz] using hh
 have ha:flow a b a=h*a:=by simp[flow,am,al];ring
 have hb:flow a b b=h*b:=by simp[flow,bY,h];ring
 let p (j:ℕ):=b*dXBi (G.coeff j)*a^j*b^(s-j)
 let t (j:ℕ):=a*(G.coeff j).derivative*a^j*b^(s-j)
 have gX₀:dXBi (G.coeff 0)=0:=by
  simpa [uhv] using congrArg (fun v:Jf9 K => v.coeff 0) dG
 have gYs:(G.coeff s).derivative=0:=by
  have hh:=congrArg (fun v:Jf9 K => v.coeff (s+1)) dG
  have hh':=coeff_eq_zero_of_natDegree_lt (show G.natDegree< s+1 by omega)
  have hz:dXBi (0:B)=0:=by ext j;simp[coeff_dXBi]
  simpa [uhv,hh',hz] using hh
 have cancel:(∑ j∈Finset.range (s+1),(p j+t j))=0:=by
  apply ab _ _ _ (by simp[p,gX₀]) (by simp[t,gYs])
  intro j hj
  have hh:dXBi (G.coeff (j+1))+(G.coeff j).derivative=0:=by
   simpa [uhv] using congrArg (fun v:Jf9 K => v.coeff (j+1)) dG
  have hh':dXBi (G.coeff (j+1)) = -(G.coeff j).derivative:=eq_neg_of_add_eq_zero_left hh
  dsimp[p,t]
  rw[hh',show s-j=(s-(j+1))+1 by omega,pow_succ,pow_succ];ring
 rw[unr]
 change flow a b (∑ j∈Finset.range (s+1),G.coeff j*a^j*b^(s-j)) =
  (s:B)*h*∑ j∈Finset.range (s+1),G.coeff j*a^j*b^(s-j)
 rw[flow_sum,Finset.mul_sum]
 have hEach (j:ℕ) (hj:j∈Finset.range (s+1)) :
   flow a b (G.coeff j*a^j*b^(s-j)) =
    (p j+t j)+(s:B)*h*(G.coeff j*a^j*b^(s-j)):=by
  have hj':j<=s:=by simpa using hj
  rw[flow_mul,flow_mul,a8 _ _ _ _ ha,a8 _ _ _ _ hb]
  have hadd:((s-j:ℕ):B)+(j:B)=(s:B):=by
   simpa only [Nat.cast_add] using congrArg (fun n:ℕ => (n:B)) (Nat.sub_add_cancel hj')
  dsimp[p,t,flow]
  linear_combination h*G.coeff j*a^j*b^(s-j)*hadd
 rw[Finset.sum_congr rfl hEach,Finset.sum_add_distrib,cancel,zero_add]
theorem next_layer {a b π φ eigen:B} (hπ:Prime π) (ak:¬ π∣flow a b π)
  (hφ:flow a b φ=eigen*φ) (j:ℕ) (hd:π^(2*j+1)∣φ) :
  π^(2*j+2)∣φ:=by
 obtain ⟨u,hu⟩:=hd
 have al:(2:B)=0:=CharP.cast_eq_zero _ 2
 have hs:flow a b (π^(2*j))=0:=by
  rw[show 2*j=j+j by omega,pow_add,flow_mul]
  linear_combination flow a b (π^j)*π^j*al
 rw[hu,pow_succ,flow_mul,flow_mul,hs,zero_mul,zero_add] at hφ
 have cancel:flow a b π*u=π*(eigen*u-flow a b u):=by
  apply mul_left_cancel₀ (pow_ne_zero (2*j) hπ.ne_zero)
  linear_combination hφ
 have hd':π∣flow a b π*u:=⟨_,cancel⟩
 obtain ⟨v,hv⟩:=(hπ.dvd_or_dvd hd').resolve_left ak
 refine ⟨v,?_⟩
 rw[hu,hv,show 2*j+2=(2*j+1)+1 by omega,pow_succ];ring
theorem YNk (F G:Jf9 K) (x:K) (s j:ℕ)
  (hF:F.natDegree<=1) (hG:G.natDegree<=s)
  (dF:JfU F=0) (dG:JfU G=0)
  (ak:¬ C ((Polynomial.X:Polynomial K)-C x)∣F.coeff 1)
  (hd:C ((Polynomial.X:Polynomial K)-C x)^(2*j+1)∣resultant F G 1 s) :
  C ((Polynomial.X:Polynomial K)-C x)^(2*j+2)∣resultant F G 1 s:=by
 have hp:Prime (C ((Polynomial.X:Polynomial K)-C x):B):=Polynomial.prime_C_iff.mpr (Polynomial.prime_X_sub_C x)
 have al:dXBi (C ((Polynomial.X:Polynomial K)-C x):B)=1:=by
  apply Polynomial.ext
  intro k
  by_cases hk:k=0
  ·subst k;simp[coeff_dXBi]
  ·simp[coeff_dXBi,coeff_C,coeff_one,hk]
 apply next_layer hp (a:=F.coeff 0) (b:=F.coeff 1) _ (YNb F G s hF hG dF dG) j hd
 simpa only [flow,al,derivative_C,mul_one,mul_zero,add_zero] using ak
end Parity
section WitnessRoots
variable [Field K]
end WitnessRoots
section RegularFibres
variable [CommRing K] [IsDomain K] [CharP K 2]
theorem YNl (F G:Jf9 K) (s J:ℕ)
  (ha:(F.coeff 0).natDegree<=5) (hb:(F.coeff 1).natDegree<=4)
  (hg:∀ j≤ s,G.coeff j≠0->(G.coeff j).natDegree+j<=J) :
  (resultant F G 1 s).natDegree<=J+4*s:=by
 rw[unr]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
 dsimp only[Function.comp_apply]
 by_cases h0:G.coeff j=0
 ·simp[h0]
 ·have hj':j<=s:=by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
  have hg':=hg j hj' h0
  have hp:(F.coeff 0^j).natDegree<=j*5:=natDegree_pow_le.trans (Nat.mul_le_mul_left j ha)
  have hq:(F.coeff 1^(s-j)).natDegree<=(s-j)*4:=natDegree_pow_le.trans (Nat.mul_le_mul_left _ hb)
  have hm:=natDegree_mul_le (p:=G.coeff j) (q:=F.coeff 0^j)
  exact natDegree_mul_le.trans (by omega)
end RegularFibres
section WitnessEvaluation
variable [Field K] [CharP K 2]
omit [CharP K 2] in
private lemma a9 (G:Jf9 K) (P:Polynomial K) (s:ℕ) (hs:G.natDegree<=s) :
  ubw.Jsy G P =
   ∑ j∈Finset.range (s+1),(G.coeff j).eval P*P.derivative^j:=by
 unfold ubw.Jsy
 rw[Polynomial.eval_map]
 exact Polynomial.eval₂_eq_sum_range' (evalRingHom P) (Nat.lt_succ_of_le hs) P.derivative
theorem uzM (F G:Jf9 K) (P:Polynomial K) (s:ℕ)
  (hF:F.natDegree<=1) (hG:G.natDegree<=s)
  (onF:ubw.Jsy F P=0) :
  (resultant F G 1 s).eval P =
   ((F.coeff 1).eval P)^s*ubw.Jsy G P:=by
 rw[a9 F P 1 hF] at onF
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one] at onF
 have h0:(F.coeff 0).eval P=(F.coeff 1).eval P*P.derivative:=by
  have ak:(2:Polynomial K)=0:=CharP.cast_eq_zero _ 2
  linear_combination onF-((F.coeff 1).eval P*P.derivative)*ak
 rw[unr,a9 G P s hG,Finset.mul_sum]
 rw[←coe_evalRingHom,map_sum]
 refine Finset.sum_congr rfl fun j hj => ?_
 simp only[map_mul,map_pow,coe_evalRingHom,h0,mul_pow]
 have h:((F.coeff 1).eval P)^j*((F.coeff 1).eval P)^(s-j)=((F.coeff 1).eval P)^s:=by
  rw[←pow_add];congr 1;have:=Finset.mem_range.mp hj;omega
 linear_combination (G.coeff j).eval P*P.derivative^j*h
theorem YNi (F G:Jf9 K) (P:Polynomial K) (x:K) (s b:ℕ)
  (hF:F.natDegree<=1) (hG:G.natDegree<=s) (onF:ubw.Jsy F P=0)
  (unit:IsCoprime ((Polynomial.X:Polynomial K)-C x) ((F.coeff 1).eval P))
  (hd:C ((Polynomial.X:Polynomial K)-C x)^(2*b)∣resultant F G 1 s) :
  ((Polynomial.X:Polynomial K)-C x)^(2*b)∣ubw.Jsy G P:=by
 obtain ⟨Q,hQ⟩:=hd
 have h:=congrArg (fun f:B => f.eval P) hQ
 simp only[eval_mul,eval_pow,eval_C,uzM F G P s hF hG onF] at h
 have cop:IsCoprime (((Polynomial.X:Polynomial K)-C x)^(2*b)) (((F.coeff 1).eval P)^s):=unit.pow
 exact cop.dvd_of_dvd_mul_left ⟨_,h⟩
end WitnessEvaluation
end ProximityPrize.SubmissionBinaryLower.ul7
namespace ProximityPrize.SubmissionBinaryLower.ubo
open Polynomial ubi ubw ucq
open ucK uck ucz uf8
open ufW ucV
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K:Type*} [Field K] [CharP K 2]
private theorem a7 {F:Jf9 (Polynomial K)} {q h:ℕ}
  (hf:mixed q F<=h) (k:ℕ):WtLE 0 q 1 h (F.coeff k):=by
 intro a b l hc
 let p:=((F.coeff k).coeff b).coeff a
 have ak:p.coeff l≠0:=hc
 have hp:p≠0:=fun e => ak (by simp[e])
 have lo:=le_natDegree_of_ne_zero ak
 have hi:=(ujW q h F).mp hf k b a hp
 change p.natDegree+q*(b+k)<=_ at hi
 simp only[zero_mul,zero_add,one_mul];rw[Nat.mul_add] at hi;omega
private theorem pow_weight {q h:ℕ} {p:Jas (Polynomial K)} (hp:WtLE 0 q 1 h p) (b:ℕ) :
  WtLE 0 q 1 (b*h) (p^b):=by
 induction b with
 | zero =>
  intro i j l hn
  by_cases hj:j=0<;>by_cases hi:i=0<;>by_cases hl:l=0 <;>
   simp_all [c3,coeff_one]
 | succ b ih =>
  simpa only [Nat.succ_mul,pow_succ] using ih.mul hp
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial K))):=AddMonoidAlgebra.commRing
theorem uv9 (F G:Jf9 (Polynomial K)) (q H T s:ℕ)
  (hf:mixed q F<=H) (hg:mixed q G<=T) :
  WtLE (F:=K) 0 q 1 (T+s*H) (show Jas (Polynomial K) from Polynomial.resultant F G 1 s):=by
 rw[unr]
 intro a b l hn
 rw[YNz] at hn
 obtain ⟨j,hj,hc⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
 have hl:=(a7 hg j).mul (pow_weight (a7 hf 0) j)
 have hb:=(hl.mul (pow_weight (a7 hf 1) (s-j))) a b l hc
 have:j+(s-j)=s:=Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
 rw[←this,Nat.add_mul];omega
def start (m s i:ℕ):=2*m+3*s-2*i
abbrev Slice (m s b J:ℕ):=Σ i:Fin b,Fin (J+4*s-start m s i+1)
abbrev Tests (m s b J cap:ℕ):=Slice m s b J × Fin (cap+1)
variable {w W s q T:ℕ}
noncomputable def phi (F:Jf9 (Polynomial K)) (x:K) (y:K[X])
  (u:YMW K w W s q T):Jas (Polynomial K):=
 uiq x y (resultant F (source q T u) 1 s)
theorem phi_add (F:Jf9 (Polynomial K)) (x:K) (y:K[X]) (u v:YMW K w W s q T) :
  phi F x y (u+v)=phi F x y u+phi F x y v:=by
 simp only[phi,source_add,unr,coeff_add,add_mul,Finset.sum_add_distrib,map_add]
theorem phi_smul (F:Jf9 (Polynomial K)) (x:K) (y:K[X]) (c:K) (u:YMW K w W s q T) :
  phi F x y (c • u)=c • phi F x y u:=by
 unfold phi
 rw[kGV]
 simp only[unr,cC,coeff_C_mul,mul_assoc,← Finset.mul_sum,map_mul,u7h]
 rw[Algebra.smul_def];rfl
noncomputable def equations (F:Jf9 (Polynomial K)) (x:K) (y:K[X])
  (m b J cap:ℕ):YMW K w W s q T →ₗ[K] (Tests m s b J cap->K) where
 toFun u r:=c3 (phi F x y u) (2*r.1.1.val) (start m s r.1.1+r.1.2.val) r.2.val
 map_add' u v:=by funext r;simp only[phi_add,YNw,Pi.add_apply]
 map_smul' c u:=by funext r;simp only[phi_smul,u92,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
theorem tests_zero (F:Jf9 (Polynomial K)) (x:K) (y:K[X]) (m b J H:ℕ)
  (hw:0< w) (hy:y.natDegree<=q) (hf:mixed q F<=H) (u:YMW K w W s q T)
  (hu:equations F x y m b J (T+s*H) u=0)
  (i j:ℕ) (hi:i< b) (low:2*m+3*s<=2*i+j) (high:j<=J+4*s) :
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 ext l
 have ak:start m s i<=j:=by unfold start;omega
 have hj:j-start m s i<J+4*s-start m s i+1:=by omega
 by_cases hl:l< T+s*H+1
 ·have hz:=congrFun hu (⟨⟨⟨i,hi⟩,⟨j-start m s i,hj⟩⟩,⟨l,hl⟩⟩:Tests m s b J (T+s*H))
  change (((phi F x y u).coeff (start m s i+(j-start m s i))).coeff (2*i)).coeff l=0 at hz
  simpa only [Nat.add_sub_of_le ak,coeff_zero] using hz
 ·rw[coeff_zero]
  by_contra hn
  have hr:=uv9 F (source q T u) q H T s hf (unI hw u).2.2.2
  have al:=ut7.uw4 _ x y q (T+s*H) hr hy (2*i) j l hn
  simp only[zero_mul,zero_add,one_mul] at al
  omega
theorem card_tests (m s b J cap:ℕ) (hm:2*m<=J+s) (hb:b<=m) :
  Fintype.card (Tests m s b J cap)=(b*(J+s-2*m+1)+b*(b-1))*(cap+1):=by
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
 congr 1
 calc
  _ = ∑ i:Fin b,(J+4*s-start m s i+1):=Finset.sum_congr rfl (fun i _ => Fintype.card_fin _)
  _ = ∑ i∈Finset.range b,(J+4*s-start m s i+1):=Fin.sum_univ_eq_sum_range (fun i:ℕ => J+4*s-start m s i+1) b
  _=_:=uoH.K2u J s m b hm hb
abbrev YMH (m s b J q cap:ℕ):=
 Σ p:Slice m s b J,Fin (cap+1 - q*(start m s p.1+p.2))
noncomputable def YN6 (F:Jf9 (Polynomial K)) (x:K) (y:K[X])
  (m b J cap:ℕ):YMW K w W s q T →ₗ[K] (YMH m s b J q cap->K) where
 toFun u r:=c3 (phi F x y u) (2*r.1.1.val) (start m s r.1.1+r.1.2.val) r.2.val
 map_add' u v:=by funext r;simp only [phi_add,YNw,Pi.add_apply]
 map_smul' c u:=by funext r;simp only [phi_smul,u92,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
theorem YNg (F:Jf9 (Polynomial K)) (x:K) (y:K[X]) (m b J H:ℕ)
  (hw:0 < w) (hy:y.natDegree<=q) (hf:mixed q F<=H) (u:YMW K w W s q T)
  (hu:YN6 F x y m b J (T+s*H) u=0)
  (i j:ℕ) (hi:i < b) (low:2*m+3*s<=2*i+j) (high:j<=J+4*s) :
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 ext l
 have ak:start m s i<=j:=by unfold start;omega
 have hj:j - start m s i < J+4*s - start m s i+1:=by omega
 by_cases hl:l < T+s*H+1 - q*j
 · have am:start m s i+(j - start m s i)=j:=Nat.add_sub_of_le ak
   have hz:=congrFun hu (⟨⟨⟨i,hi⟩,⟨j - start m s i,hj⟩⟩,⟨l,by simpa only [am] using hl⟩⟩ :
     YMH m s b J q (T+s*H))
   change (((phi F x y u).coeff (start m s i+(j - start m s i))).coeff (2*i)).coeff l=0 at hz
   simpa only [am,coeff_zero] using hz
 · rw [coeff_zero]
   by_contra hn
   have hr:=uv9 F (source q T u) q H T s hf (unI hw u).2.2.2
   have al:=ut7.uw4 _ x y q (T+s*H) hr hy (2*i) j l hn
   simp only [zero_mul,zero_add,one_mul] at al
   omega
def usd (m s b J:ℕ):ℕ :=
 let L0:=J+s - 2*m+1
 3*b * L0*(J+2*m+7*s)+3*b * (b - 1)*(4*m+6*s - 1) - 2*b * (b - 1)*(2*b - 1)
private lemma ai (a L:ℕ) :
  2 * ∑ t ∈ Finset.range L,(a+t)=L*(2*a+L - 1):=by
 induction L with
 | zero => simp
 | succ k ih =>
   rw [Finset.sum_range_succ,Nat.mul_add,ih]
   cases k with
   | zero => simp
   | succ k' =>
     have h1:2*a+(k'+1) - 1=2*a+k':=by omega
     have h2:2*a+(k'+1 + 1) - 1=2*a+k'+1:=by omega
     rw [h1,h2]
     ring
private lemma aj (m s b J:ℕ) (hm:2*m<=J+s) (hb:b<=m) :
  6 * ∑ i ∈ Finset.range b,∑ t ∈ Finset.range (J+4*s - start m s i+1),(start m s i+t) =
    usd m s b J:=by
 induction b with
 | zero => simp [usd]
 | succ k ih =>
   have hk:k<=m:=by omega
   rw [Finset.sum_range_succ,Nat.mul_add,ih hk]
   have h1:=ai (start m s k) (J+4*s - start m s k+1)
   have hst:start m s k=2*m+3*s - 2*k:=rfl
   have hle1:2*k<=2*m+3*s:=by omega
   have hle2:start m s k<=J+4*s:=by omega
   have aq:6 * ∑ t ∈ Finset.range (J+4*s - start m s k+1),(start m s k+t) =
     3*(J+4*s - start m s k+1)*(start m s k+(J+4*s)):=by
    have:2*start m s k+(J+4*s - start m s k+1) - 1=start m s k+(J+4*s):=by omega
    rw [this] at h1
    linarith
   rw [aq]
   unfold usd
   dsimp only
   have ap:(k+1) - 1=k:=by omega
   have ao:J+s - 2*m+1 + 2*k=J+4*s - start m s k+1:=by omega
   have am:J+2*m+7*s - 2*k=start m s k+(J+4*s):=by omega
   cases k with
   | zero =>
     simp only [Nat.zero_sub,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.sub_zero,
       Nat.zero_add,Nat.mul_one] at ao am ⊢
     rw [← ao,← am,Nat.sub_zero]
     ring
   | succ k' =>
     have al:2*(k'+1)*((k'+1) - 1)*(2*(k'+1) - 1)<=
       3*(k'+1)*(J+s - 2*m+1)*(J+2*m+7*s) +
       3*(k'+1)*((k'+1) - 1)*(4*m+6*s - 1):=by
      have aD:2*(k'+1) - 1<=4*m+6*s - 1:=by omega
      have aB:2*(k'+1)*((k'+1) - 1)*(2*(k'+1) - 1)<=
        3*(k'+1)*((k'+1) - 1)*(4*m+6*s - 1):=by
       gcongr;norm_num
      omega
     have ak:2*(k'+1 + 1)*(k'+1)*(2*(k'+1 + 1) - 1)<=
       3*(k'+1 + 1)*(J+s - 2*m+1)*(J+2*m+7*s) +
       3*(k'+1 + 1)*(k'+1)*(4*m+6*s - 1):=by
      have aD:2*(k'+1 + 1) - 1<=4*m+6*s - 1:=by omega
      have aB:2*(k'+1 + 1)*(k'+1)*(2*(k'+1 + 1) - 1)<=
        3*(k'+1 + 1)*(k'+1)*(4*m+6*s - 1):=by
       gcongr;norm_num
      omega
     have aF:1<=4*m+6*s:=by omega
     have aC:2*(k'+1)<=J+2*m+7*s:=by omega
     rw [← ao,← am,ap]
     zify [al,ak,aF,aC,hm]
     have aA:((k'+1 - 1:ℕ):ℤ)=k':=by omega
     have aw:((2*(k'+1) - 1:ℕ):ℤ)=2*k'+1:=by omega
     have av:((2*(k'+1 + 1) - 1:ℕ):ℤ)=2*k'+3:=by omega
     rw [aA,aw,av]
     ring
theorem uvV (m s b J q cap:ℕ) (hm:2*m<=J+s) (hb:b<=m)
  (hcap:q*(J+4*s)<=cap+1) :
  6*Fintype.card (YMH m s b J q cap)+q*usd m s b J =
    6*((b*(J+s - 2*m+1)+b*(b - 1))*(cap+1)):=by
 rw [Fintype.card_sigma]
 simp only [Fintype.card_fin]
 rw [Fintype.sum_sigma]
 have ak :
   (∑ i:Fin b,∑ t:Fin (J+4*s - start m s i+1),(cap+1 - q*(start m s i+t))) +
   q*(∑ i:Fin b,∑ t:Fin (J+4*s - start m s i+1),(start m s i+t)) =
   (∑ i:Fin b,∑ _t:Fin (J+4*s - start m s i+1),(cap+1)):=by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro t _
  have ao:start m s i+t.val<=J+4*s:=by have:=t.isLt;unfold start at *;omega
  have hqle:q*(start m s i+t.val)<=cap+1:=(Nat.mul_le_mul_left q ao).trans hcap
  omega
 have am:(∑ i:Fin b,∑ _t:Fin (J+4*s - start m s i+1),(cap+1)) =
   (b*(J+s - 2*m+1)+b*(b - 1))*(cap+1):=by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ => J+4*s - start m s i+1) b]
  change (∑ i ∈ Finset.range b,(J+4*s - (2*m+3*s - 2*i)+1))*(cap+1)=_
  rw [uoH.K2u J s m b hm hb]
 have al:(∑ i:Fin b,∑ t:Fin (J+4*s - start m s i+1),(start m s i+t)) =
   ∑ i ∈ Finset.range b,∑ t ∈ Finset.range (J+4*s - start m s i+1),(start m s i+t):=by
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ => ∑ t:Fin (J+4*s - start m s i+1),(start m s i+t)) b]
  apply Finset.sum_congr rfl;intro i _
  exact Fin.sum_univ_eq_sum_range (fun t:ℕ => start m s i+t) _
 have h6:=congrArg (6 * ·) ak
 rw [Nat.mul_add,am,al,← Nat.mul_assoc,Nat.mul_comm 6 q,Nat.mul_assoc,
   aj m s b J hm hb] at h6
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
noncomputable local instance:CommRing (YN4 K):=AddMonoidAlgebra.commRing
abbrev YN3 (K:Type*) (s J T H d b:ℕ):=udC.Aux K b (YNf s J T H d)
abbrev Eqs (K:Type*) (s J T H b:ℕ):=udC.Aux K b (YNd s J T H)
noncomputable def YMI {w W s q T:ℕ} (x:K) (y:K[X]) :
  YMW K w W s q T →ₗ[K] (YN4 K)[X] where
 toFun u:=localized x y (decode (width q T) u)
 map_add' u v:=by simp only[localized,decode_add,JQF,map_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by
  simp only[localized,kGZ,JQF,map_mul,mul_assoc,←Finset.mul_sum]
  rw[Algebra.smul_def];rfl
variable {U:Type*} [AddCommGroup U] [Module K U]
variable {s J T H d b:ℕ}
noncomputable def quotient (i:ℕ):(U × YN3 K s J T H d b) →ₗ[K] YN4 K:=
 if hi:i< b then
  (YNo (YNf s J T H d i)).comp ((LinearMap.proj (⟨i,hi⟩:Fin b)).comp (LinearMap.snd K _ _))
 else 0
noncomputable def tests (F:(YN4 K)[X]) (a L:YN4 K) (g:U →ₗ[K] (YN4 K)[X]) :
  (U × YN3 K s J T H d b) →ₗ[K] Eqs K s J T H b:=
 equations F a L (g.comp (LinearMap.fst K _ _)) quotient b (YNd s J T H)
theorem zy1 (u:U × YN3 K s J T H d b) (i:ℕ) (hi:i< b) :
  Bounds (quotient i u) (s+3*i) (J+5*i-d) (T+i*H-H):=by
 apply (in_box _ _ _ _).mp
 rw[quotient,dite_eq_left hi]
 change YNo (YNf s J T H d i) (u.2 ⟨i,hi⟩)∈supp (YNf s J T H d i)
 exact u6f _ _
theorem detects (F:(YN4 K)[X]) (a L:YN4 K) (g:U →ₗ[K] (YN4 K)[X])
  (v:U × YN3 K s J T H d b) (hH:H<=T) (hd:d<=J)
  (hF:∀ j,Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG:∀ j,Bounds ((g v.1).coeff j) (s+3*j) J T)
  (zero:tests F a L g v=0):YN7 F a L b (g v.1):=
 by
  let gg:=g.comp (LinearMap.fst K U (YN3 K s J T H d b))
  let qq:=quotient (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
  have cov:=covered F a L gg qq v s J T H d b hH hd hF ha hL hG (zy1 v)
  exact YNK F a L gg qq b (YNd s J T H) v cov zero
theorem unique_aux (F:(YN4 K)[X]) (a L:YN4 K) (g:U →ₗ[K] (YN4 K)[X])
  (v:U × YN3 K s J T H d b) (hH:H<=T) (hd:d<=J) (ak:L≠0)
  (hF:∀ j,Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG:∀ j,Bounds ((g v.1).coeff j) (s+3*j) J T)
  (zero:tests F a L g v=0) (hg:g v.1=0):v.2=0:=by
 funext i c
 let gg:=g.comp (LinearMap.fst K U (YN3 K s J T H d b))
 let qq:=quotient (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
 have cov:=covered F a L gg qq v s J T H d b hH hd hF ha hL hG (zy1 v)
 have hz:=YNQ F a L ak gg qq b (YNd s J T H) v cov zero hg i.val i.isLt
 have hq:YNo (YNf s J T H d i) (v.2 i)=0:=by
  simpa only [qq,quotient,dite_eq_left i.isLt,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.snd_apply] using hz
 have eq:=congrArg (YNu (YNf s J T H d i)) hq
 rw[YNH,map_zero] at eq
 exact congrFun eq c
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
noncomputable local instance:CommRing (YN4 K):=AddMonoidAlgebra.commRing
private theorem boxed_sum {α:Type*} (B:Finset α) {r w z:ℕ} (p:α ->YN4 K)
  (h:∀ i∈B,Bounds (p i) r w z):Bounds (∑ i∈B,p i) r w z:=by
 apply (in_box _ _ _ _).mp
 intro a b l ho
 rw[YNz]
 exact Finset.sum_eq_zero (fun i hi => (in_box _ _ _ _).mpr (h i hi) a b l ho)
def Series (p:(YN4 K)[X]) (r w z:ℕ):Prop:=
 ∀ j,Bounds (p.coeff j) (r+2*j) w z
private theorem point {r w z:ℕ} {p:YN4 K}
  (h:∀ a b l,c3 p a b l≠0->a<=r/\b<=w/\l<=z):Bounds p r w z:=
 ⟨fun a b l hn => by simpa using (h a b l hn).1,
  fun a b l hn => by simpa using (h a b l hn).2.1,
  fun a b l hn => by simpa using (h a b l hn).2.2⟩
theorem term (t w r:ℕ) (p:K[X]) (r0:ℕ) (hr:r<=r0+2*t) :
  Series (monomial t (monomial w (monomial r p))) r0 w p.natDegree:=by
 intro j;apply point
 intro a b l h
 by_cases ht:t=j<;>by_cases hw:w=b<;>by_cases hR:r=a <;>
  simp[c3,coeff_monomial,Finsupp.single_apply,ht,hw,hR] at h
 exact ⟨by omega,by omega,le_natDegree_of_ne_zero h⟩
theorem Series.mono {p:(YN4 K)[X]} {r w z r' w' z':ℕ} (h:Series p r w z)
  (hr:r<=r') (hw:w<=w') (hz:z<=z'):Series p r' w' z':=
 fun j => (h j).mono (by omega) hw hz
theorem Series.add {p h:(YN4 K)[X]} {r w z:ℕ} (hp:Series p r w z) (hh:Series h r w z) :
  Series (p+h) r w z:=by
 intro j;rw[coeff_add];apply (in_box _ _ _ _).mp
 intro a b l ho
 rw[YNw,(in_box _ _ _ _).mpr (hp j) a b l ho,(in_box _ _ _ _).mpr (hh j) a b l ho,add_zero]
theorem Series.mul {p h:(YN4 K)[X]} {r w z r' w' z':ℕ} (hp:Series p r w z) (hh:Series h r' w' z') :
  Series (p*h) (r+r') (w+w') (z+z'):=by
 intro j;rw[coeff_mul];apply boxed_sum
 intro u hu
 have eq:=Finset.HasAntidiagonal.mem_antidiagonal.mp hu
 exact ((hp u.1).mul (hh u.2)).mono (by omega) le_rfl le_rfl
theorem const (p:K[X]):Series (JQF p) 0 0 p.natDegree:=by
 simpa only [JQF,monomial_zero_left] using term 0 0 0 p 0 (by omega)
theorem Series.pow {p:(YN4 K)[X]} {r w z:ℕ} (hp:Series p r w z) (i:ℕ) :
  Series (p^i) (i*r) (i*w) (i*z):=by
 induction i with
 | zero => simpa [JQF] using const (1:K[X])
 | succ i ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul hp
theorem linearSlope:Series (JQX:JsD (Polynomial K)) 1 0 0:=by
 simpa [JQX,monomial_zero_left,monomial_one_one_eq_X] using term 0 0 1 (1:K[X]) 1 (by decide)
theorem ordinate:Series (JQY:JsD (Polynomial K)) 0 1 0:=by
 simpa [JQY,monomial_zero_left,monomial_one_one_eq_X] using term 0 1 0 (1:K[X]) 0 (by decide)
theorem spatial:Series (JQZ:JsD (Polynomial K)) 0 0 0:=by
 simpa [JQZ,monomial_zero_left,monomial_one_one_eq_X] using term 1 0 0 (1:K[X]) 0 (by decide)
theorem uA0J:Series (JQT:JsD (Polynomial K)) 0 2 0:=by
 unfold JQT
 apply Series.add (by simpa using (ordinate (K:=K)).pow 2)
 have ht:=term 1 0 2 (1:K[X]) 0 (by decide)
 convert ht.mono le_rfl (by decide:0<=2) (by simp) using 1
 simp only[JQX,JQZ,←C_mul_X_pow_eq_monomial,map_one,one_mul,pow_zero,pow_one,mul_one,map_pow]
 exact mul_comm _ _
theorem basis (x:K) (y:K[X]) (q:ℕ) (hy:y.natDegree<=q) (k r b a:ℕ) :
  Series (udF (C x) y (k,r,b,a)) (k+r) (2*b+r) (q*(2*b+r)):=by
 have x0:Series (JQF (C x)) 0 0 0:=by simpa using const (C x)
 have x2:Series (JQF ((C x)^2)) 0 0 0:=by simpa [←map_pow] using const (C (x^2))
 have y2:(y^2).natDegree<=2*q:=natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hy)
 have sy:Series (JQF y+JQF (C x)*JQX+JQY) 1 1 q:=
  (((const y).mono (by decide) (by decide) hy).add ((x0.mul linearSlope).mono (by decide) (by decide) (by omega))).add
   (ordinate.mono (by decide) le_rfl (by omega))
 have sb:Series (JQF (y^2)+JQT) 0 2 (2*q):=
  ((const _).mono le_rfl (by decide) y2).add (uA0J.mono le_rfl le_rfl (by omega))
 have base:=((((linearSlope (K:=K)).pow k).mul (sy.pow r)).mul ((x2.add spatial).pow a)).mul (sb.pow b)
 unfold udF
 convert base using 1<;>simp<;>ring
theorem sum (x:K) (y:K[X]) (q:ℕ) (hy:y.natDegree<=q) {w W s J T:ℕ} (hw:0< w)
  (fc:Jsx w W s->K[X])
  (weight:∀ e,fc e≠0->(fc e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T)
  (ordinate_cap:∀ e,fc e≠0->2*e.1.2.2.1+e.1.2.1<=J) :
  Series (localized x y fc) s J T:=by
 intro i
 unfold localized
 rw[finsetSum_coeff]
 apply boxed_sum
 intro e _
 by_cases hz:fc e=0
 ·rw[hz];simp only[JQF,map_zero,zero_mul,coeff_zero]
  exact point (fun a b l hn => False.elim (hn (YNF a b l)))
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have hcap:=((uew w W s hw k r b a).mp he).2.1
 exact (((const _).mul (basis x y q hy k r b a) i).mono (by omega) (by simpa using ordinate_cap _ hz) (weight _ hz))
end ProximityPrize.SubmissionBinaryLower.ukd
end
section
namespace ProximityPrize.SubmissionBinaryLower.umH
open Polynomial ubi ubw ucK uck uf8
open ucz udC ueF ug8 ukd
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K] [CharP K 2]
theorem YNc {w W s q T:ℕ} (hw:1< w) (x:K) (y:K[X]) (hy:y.natDegree<=q)
  (u:YMW K w W s q T) (j:ℕ) :
  Bounds ((YMI x y u).coeff j) (s+3*j) (W/(w-1)) T:=by
 have h:=ukd.sum (J:=W/(w-1)) (T:=T) x y q hy (by omega:0< w) (decode (width q T) u)
 have wt (e:Jsx w W s) (hn:decode (width q T) u e≠0) :
   (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T:=by
  have hg:=u0F (fun e:Jsx w W s => q*grade e.1) T u e hn
  change (decode (width q T) u e).natDegree+q*grade e.1<=T at hg
  have he:2*e.1.2.2.1+e.1.2.1<=grade e.1:=by unfold grade;omega
  have:=Nat.mul_le_mul_left q he;omega
 have wy (e:Jsx w W s) (_:decode (width q T) u e≠0):2*e.1.2.2.1+e.1.2.1<=W/(w-1):=by
  have hh:=unw.u7P w W s hw e
  unfold grade at hh;omega
 exact (h wt wy j).mono (by omega) le_rfl le_rfl
theorem YNh {w WF q H:ℕ} (hw:0< w) (x:K) (y:K[X]) (hy:y.natDegree<=q)
  (fc:Jsx w WF 1->K[X]) (F:Jf9 (Polynomial K))
  (ak:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (ordeg:∀ i,(F.coeff i).natDegree<=5) :
  Series (localized x y fc) 1 5 H:=by
 have h:=ukd.sum (J:=5) (T:=H) x y q hy hw fc
 have wt (e:Jsx w WF 1) (hn:fc e≠0):(fc e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=H:=by
  have hi:=kGY hw fc (ak ▸ height) e hn
  have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  omega
 have wy (e:Jsx w WF 1) (hn:fc e≠0):2*e.1.2.2.1+e.1.2.1<=5:=by
  have hc:coord F e=fc e:=ak ▸ coord_sum hw fc e
  have hc':coord F e≠0:=hc ▸ hn
  have h1:(F.coeff e.1.1).coeff (2*e.1.2.2.1+e.1.2.1)≠0:=by
   intro hz;apply hc';simp[coord,hz]
  exact (le_natDegree_of_ne_zero h1).trans (ordeg _)
 exact h wt wy
theorem YN9 {w WF q H:ℕ} (hw:0< w) (x:K) (y:K[X]) (hy:y.natDegree<=q)
  (fc:Jsx w WF 1->K[X]) (F:Jf9 (Polynomial K))
  (ak:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
  (ordeg:∀ i,(F.coeff i).natDegree<=5) (j:ℕ) :
  Bounds ((localized x y fc).coeff (j+1)) (3*(j+1)) 5 H:=by
 exact (YNh hw x y hy fc F ak height ordeg (j+1)).mono (by omega) le_rfl le_rfl
end ProximityPrize.SubmissionBinaryLower.umH
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAYJ
open Polynomial ufW udC ueF ukd
set_option maxHeartbeats 1000000
variable {K:Type*} [Field K]
