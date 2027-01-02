import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucK
open Polynomial ubi ubw
variable {K:Type*} [Field K]
local notation "CP" => ContactPoly (Polynomial K)
noncomputable def dxZ (q:ℕ):BiPoly (Polynomial K):=
 C (C ((Polynomial.X:Polynomial K)^q))
noncomputable def ag3 (q:ℕ)(f:CP):CP:=
 f.comp (C (dxZ q)*Polynomial.X)
noncomputable def mixed (q:ℕ)(f:CP):ℕ:=wYZ q (ag3 q f)
lemma eo5(q:ℕ)(f:CP)(k j i:ℕ):
  ((((ag3 q f).coeff k).coeff j).coeff i)=
   (((f.coeff k).coeff j).coeff i)*(Polynomial.X:Polynomial K)^(q*k):=by
 unfold ag3 dxZ
 rw[comp_C_mul_X_coeff,<- C_pow,<- C_pow,coeff_mul_C,coeff_mul_C,<-pow_mul]
lemma hTP(q:ℕ){f:CP}(a:f≠0):ag3 q f≠0:=by
 have b:dxZ (K:=K) q≠0:=by
  unfold dxZ;exact C_ne_zero.mpr (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))
 intro h
 apply a
 exact(Polynomial.comp_C_mul_X_eq_zero_iff (p:=f) (mem_nonZeroDivisors_of_ne_zero b)).mp h
lemma bOI(q:ℕ){f g:CP}(a:f≠0)(b:g≠0):
  mixed q (f*g)=mixed q f+mixed q g:=by
 unfold mixed ag3
 rw[mul_comp]
 exact bPY q (hTP q a) (hTP q b)
lemma ujW(q bound:ℕ)(f:CP):
  mixed q f<=bound ↔
   ∀ k j i,((f.coeff k).coeff j).coeff i≠0 ->
    (((f.coeff k).coeff j).coeff i).natDegree+q*(j+k)<=bound:=by
 unfold mixed
 rw[aQ1]
 constructor
 ·intro h k j i a
  have b:(((ag3 q f).coeff k).coeff j).coeff i≠0:=by
   rw[eo5];exact mul_ne_zero a (pow_ne_zero _ X_ne_zero)
  specialize h k j i b
  rw[eo5,natDegree_mul a (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at h
  simpa only[Nat.mul_add,Nat.add_assoc,Nat.add_comm (q*j) (q*k)] using h
 ·intro h k j i a
  rw[eo5] at a ⊢
  have b:=left_ne_zero_of_mul a
  specialize h k j i b
  rw[natDegree_mul b (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
  simpa only[Nat.mul_add,Nat.add_assoc,Nat.add_comm (q*j) (q*k)] using h
lemma dhx(q:ℕ)(f:CP):
  mixed q f<=wYZ q f+q*f.natDegree:=by
 rw[ujW]
 intro k j i c
 have a:f.coeff k≠0:=by intro h;simp[h] at c
 have d:=le_natDegree_of_ne_zero a
 have b:=(aQ1 q _ f).mp le_rfl k j i c
 rw[Nat.mul_add]
 have e:=Nat.mul_le_mul_left q d
 omega
lemma u8I(q:ℕ)(f:CP)(b:(f.coeff 1).natDegree=4):
  5*q<=mixed q f:=by
 have c:f.coeff 1≠0:=by intro e;simp[e] at b
 have d:(f.coeff 1).coeff 4≠0:=by
  simpa only[<-b,coeff_natDegree] using leadingCoeff_ne_zero.mpr c
 let a:=(f.coeff 1).coeff 4
 have g:a.coeff a.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr d
 have h:=(ujW q _ f).mp le_rfl 1 4 a.natDegree g
 omega
lemma lqx(q T:ℕ){f g:CP}(a:f≠0)(b:g≠0)
  (h:mixed q (f*g)<=T):mixed q g<=T-mixed q f:=by
 rw[bOI q a b] at h;omega
lemma drR{F:Type*} [Field F] [CharP F 2]{wY W s dy D:ℕ}(g:0<wY)
  (c:KerDIdx wY W s->Polynomial F)
  (h:mixed dy (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)<=D):
  ∀ e:KerDIdx wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)<=D:=by
 intro⟨⟨k,r,b,a⟩,he⟩ hne
 have o:=((uew wY W s g k r b a).mp he).1
 rcases(show r=0\/r=1 by omega) with rfl | rfl
 ·have d:(((∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a)=
    c ⟨(k,0,b,a),he⟩:=by
   rw[uha g];simp[he]
  have f:=(ujW dy D _).mp h k (2*b) (2*a) (d.symm ▸ hne)
  rw[d] at f;simpa using f
 ·have d:(((∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b+1)).coeff (2*a)=
    c ⟨(k,1,b,a),he⟩:=by
   rw[uha g]
   have j:(2*b+1) % 2=1:=by omega
   have l:(2*a) % 2=0:=by omega
   have m:(2*b+1)/2=b:=by omega
   have n:(2*a)/2=a:=by omega
   simp[j,l,m,n,he]
  have f:=(ujW dy D _).mp h k (2*b+1) (2*a) (d.symm ▸ hne)
  rw[d] at f;simpa using f
lemma bmq{F:Type*} [Field F] [CharP F 2]{wY W s dy D:ℕ}(p:0<wY)
  (c:KerDIdx wY W s->Polynomial F)
  (l: ∀ e:KerDIdx wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)<=D):
  mixed dy (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)<=D:=by
 rw[ujW]
 intro k j i a
 rw[uha p] at a ⊢
 by_cases d:j % 2=0/\i % 2=0
 ·simp only[d,and_self, ↓reduceIte] at a ⊢
  split_ifs at a ⊢ with m
  ·have b:=l ⟨(k,0,j/2,i/2),m⟩ a
   dsimp only at b
   have h:2*(j/2)+0=j:=by omega
   rw[h] at b;exact b
  ·exact absurd rfl a
 ·simp only[d, ↓reduceIte] at a ⊢
  by_cases g:j % 2=1/\i % 2=0
  ·simp only[g,and_self, ↓reduceIte] at a ⊢
   split_ifs at a ⊢ with n
   ·have b:=l ⟨(k,1,j/2,i/2),n⟩ a
    dsimp only at b
    have h:2*(j/2)+1=j:=by omega
    rw[h] at b;exact b
   ·exact absurd rfl a
  ·simp only[g, ↓reduceIte] at a ⊢
   by_cases f:j % 2=0/\i % 2=1/\0<k
   ·simp only[f,and_self, ↓reduceIte] at a ⊢
    split_ifs at a ⊢ with o
    ·have b:=l ⟨(k-1,1,j/2,i/2),o⟩ a
     dsimp only at b
     have h:2*(j/2)+1+(k-1)=j+k:=by omega
     rw[h] at b;exact b
    ·exact absurd rfl a
   ·simp only[f, ↓reduceIte] at a;exact absurd rfl a
end ProximityPrize.SubmissionBinaryLower.ucK
section
namespace ProximityPrize.SubmissionBinaryLower.ukq
open Polynomial ubi ubw
open scoped BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
def akE(e:ℕ×ℕ×ℕ×ℕ):ℕ:=e.1+e.2.1+2*e.2.2.2
lemma fvm(m s q j a b:ℕ)(d:IL m s)
  (c:ufB m s q j a b d≠0):
  akE d.1=q+j+2*b:=by
 induction a generalizing q j b with
 | zero=>
  simp only[ufB] at c
  split at c
  ·rename_i h;rw[h];rfl
  ·contradiction
 | succ a ih=>
  simp only[ufB] at c
  split at c
  ·contradiction
  ·split at c
   ·dsimp only at c
    split at c
    ·rename_i h;rw[h];rfl
    ·contradiction
   ·dsimp only at c
    by_cases h:ufB m s q (j-2) a (b+1) d=0
    ·rw[h,zero_add] at c
     have:=ih _ _ _ c
     omega
    ·have:=ih _ _ _ h
     omega
end ProximityPrize.SubmissionBinaryLower.ukq
end
section
namespace ProximityPrize.SubmissionBinaryLower.urm
open Polynomial ubi ubw ukq
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type*} [Field K]
def SL(p:K[X])(a cap:ℕ):Prop:=p≠0->p.natDegree+a<=cap
private lemma dzN{p r:K[X]}{c cap:ℕ}(d:SL p c cap)
  (e:SL r c cap):SL (p+r) c cap:=by
 intro g
 by_cases h:p=0
 ·subst p;simpa using e (by simpa using g)
 by_cases f:r=0
 ·subst r;simpa using d h
 have a:=d h;have b:=e f;have:=natDegree_add_le p r;omega
private lemma bsL{ι:Type*}(s:Finset ι)(f:ι->K[X]){o c:ℕ}
  (h: ∀ i∈s,SL (f i) o c):SL (∑ i∈s,f i) o c:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[SL]
 | insert a s ha ih=>
  rw[Finset.sum_insert ha]
  exact dzN (h a (Finset.mem_insert_self _ _))
   (ih (fun i b=>h i (Finset.mem_insert_of_mem b)))
private lemma dyE{p r:K[X]}{h k o c:ℕ}(e:SL p h k)
  (f:SL r o (h+c)):SL (p*r) o (k+c):=by
 intro d
 have a:=e (left_ne_zero_of_mul d);have b:=f (right_ne_zero_of_mul d)
 have:=natDegree_mul_le (p:=p) (q:=r);omega
private lemma eph{p r:K[X]}{o c a:ℕ}(b:p.natDegree<=a)
  (d:SL r o c):SL (p*r) o (a+c):=by
 apply dyE (h:=0) (k:=a)
 ·simpa [SL] using (fun _:p≠0=>b)
 ·simpa using d
private lemma iFT{p:K[X]}{o c d:ℕ}(h:SL p o c)(a:c<=d):
 SL p o d:=fun b=>(h b).trans a
private lemma reduced(m s q j a b dy:ℕ)(c:IL m s):
  SL ((ufB m s q j a b c:ℕ):K[X])
   (dy*akE c.1) (dy*(q+j+2*b)):=by
 intro d
 have e:ufB m s q j a b c≠0:=by intro h;simp[h] at d
 simp[fvm m s q j a b c e]
private lemma tail(m s q j a b dy r:ℕ)(c:IL m s)
  (x:K)(y:K[X])(d:y.natDegree<=dy)(e:r<2):
  SL (if r=0 then ((ufB m s q j a b c:ℕ):K[X])
     else y*((ufB m s q j a b c:ℕ):K[X]) +
      C x*((ufB m s q (j+1) a b c:ℕ):K[X]) +
      ((ufB m s (q+1) j a b c:ℕ):K[X]))
   (dy*akE c.1) (dy*(q+j+2*b+r)):=by
 rcases(show r=0\/r=1 by omega) with rfl|rfl
 ·simpa using reduced m s q j a b dy c
 ·simp only[one_ne_zero,↓reduceIte]
  apply dzN
  ·apply dzN
   ·convert eph d (reduced m s q j a b dy c) using 1;ring
   ·have h:=eph (p:=C x) (a:=0) (by simp) (reduced m s q (j+1) a b dy c)
    convert h using 1;ring
  ·convert reduced (K:=K) m s (q+1) j a b dy c using 1;ring
private lemma entry(m s dy k r b a u j v c:ℕ)(d:IL m s)
  (x:K)(y:K[X])(l:y.natDegree<=dy)(p:r<2):
  SL (∑ i∈Finset.range (a+1), ∑ h∈Finset.range (b+1),
   (Nat.choose a i:K[X])*(C x^2)^(a-i) *
    ((Nat.choose b h:K[X])*(y^2)^(b-h)) *
    (if r=0 then ((ufB m s u (k+j) (i+v) (h+c) d:ℕ):K[X])
     else y*((ufB m s u (k+j) (i+v) (h+c) d:ℕ):K[X]) +
      C x*((ufB m s u (k+1+j) (i+v) (h+c) d:ℕ):K[X]) +
      ((ufB m s (u+1) (k+j) (i+v) (h+c) d:ℕ):K[X])))
    (dy*akE d.1) (dy*(2*b+r+k)+dy*(u+j+2*c)):=by
 apply bsL;intro i _
 apply bsL;intro h o
 have n:h<=b:=Nat.lt_succ_iff.mp (Finset.mem_range.mp o)
 have w:((Nat.choose a i:K[X])*(C x^2)^(a-i)).natDegree=0:=by
  rw[show ((Nat.choose a i:K[X])*(C x^2)^(a-i))=C ((Nat.choose a i:K)*(x^2)^(a-i)) by simp,natDegree_C]
 have q:((Nat.choose b h:K[X])*(y^2)^(b-h)).natDegree<=2*(b-h)*dy:=by
  refine natDegree_mul_le.trans ?_
  simp only[natDegree_natCast,zero_add]
  refine natDegree_pow_le.trans ?_
  have f:(y^2).natDegree<=2*dy:=
   natDegree_pow_le.trans (Nat.mul_le_mul_left 2 l)
  calc
   (b-h)*(y^2).natDegree<=(b-h)*(2*dy):=Nat.mul_le_mul_left _ f
   _=_:=by ring
 have g:(((Nat.choose a i:K[X])*(C x^2)^(a-i))*
   ((Nat.choose b h:K[X])*(y^2)^(b-h))).natDegree<=2*(b-h)*dy:=
  natDegree_mul_le.trans (by omega)
 rw[show k+1+j=k+j+1 by omega]
 apply iFT (eph g (tail m s u (k+j) (i+v) (h+c) dy r d x y l p))
 have e:b-h+h=b:=Nat.sub_add_cancel n
 nlinarith only[congrArg (fun t:ℕ=>2*t*dy) e]
lemma mgF[CharP K 2]{wY W d m s dy H:ℕ}
  (l:0< wY)(x:K)(y:K[X])(q:y.natDegree<=dy)
  (f:KerDIdx wY W d->K[X])
  (o:ucK.mixed dy (∑ e:KerDIdx wY W d,cC (f e)*ucS e.1)<=H)
  (β:ℕ×ℕ×ℕ×ℕ)(g:IL m s):
  SL (uhA (C x) y f β g) (dy*akE g.1) (H+dy*akE β):=by
 rcases β with ⟨u,j,v,c⟩
 unfold uhA
 apply bsL;intro e _
 rcases e with ⟨⟨k,r,b,a⟩,n⟩
 have p:=((uew wY W d l k r b a).mp n).1
 apply dyE (h:=dy*(2*b+r+k)) (k:=H)
 ·exact ucK.drR l f o _
 ·exact entry m s dy k r b a u j v c g x y q p
lemma lV0{wY W s m dy:ℕ}(g:0< wY)(x:K)(y:K[X])
  (h:y.natDegree<=dy)(e:KerDIdx wY W s)(c:IL m s):
  SL (ugP m s (C x) y e.1 c) (dy*akE c.1)
   (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)):=by
 rcases e with ⟨⟨k,r,b,a⟩,d⟩
 have f:=((uew wY W s g k r b a).mp d).1
 simpa only[ugP,zero_add,add_zero,mul_zero] using
  entry m s dy k r b a 0 0 0 0 c x y h f
lemma hO0[CharP K 2]{wY W WF d m s k dy H T:ℕ}
  (j:0< wY)(x:K)(y:K[X])(l:y.natDegree<=dy)(t:H<=T)
  (f:KerDIdx wY WF d->K[X])(g:KerDIdx wY W s->K[X])
  (v:IL (m-k) (s-d)->K[X])
  (p:ucK.mixed dy (∑ e:KerDIdx wY WF d,cC (f e)*ucS e.1)<=H)
  (q: ∀ e:KerDIdx wY W s,SL (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)
  (u: ∀ i,SL (v i) (dy*akE i.1) (T-H))(h:IL m s):
  SL ((∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 h) -
     (∑ i:IL (m-k) (s-d),v i*uhA (C x) y f i.1 h))
   (dy*akE h.1) T:=by
 classical
 have a:SL (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 h) (dy*akE h.1) T:=by
  apply bsL;intro e _
  exact(by simpa using dyE (c:=0) (q e) (by simpa using lV0 j x y l e h))
 have b:SL (∑ i:IL (m-k) (s-d),v i*uhA (C x) y f i.1 h) (dy*akE h.1) T:=by
  apply bsL;intro i _
  have r:=mgF j x y l f p i.1 h
  have o:=dyE (c:=H) (u i) (by simpa only[Nat.add_comm H] using r)
  simpa only[Nat.sub_add_cancel t] using o
 have n:SL (-(∑ i:IL (m-k) (s-d),v i*uhA (C x) y f i.1 h)) (dy*akE h.1) T:=by
  simpa [SL] using b
 simpa only[sub_eq_add_neg] using dzN a n
end ProximityPrize.SubmissionBinaryLower.urm
end
section
namespace ProximityPrize.SubmissionBinaryLower.fl0
open Polynomial ubi ubw ukq urm
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type*} [Field K] [CharP K 2]
lemma lrk{wY W W_F d m s k dy H T:ℕ}
  (D:0< wY)(N:d<=s)(x:K)(y:K[X])(S:y.natDegree<=dy)(Q:H<=T)
  (f:KerDIdx wY W_F d->K[X])(g:KerDIdx wY W s->K[X])
  (v:IL (m-k) (s-d)->K[X])
  (O:ucK.mixed dy (∑ e:KerDIdx wY W_F d,cC (f e)*ucS e.1)<=H)
  (P: ∀ e:KerDIdx wY W s,SL (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)
  (R: ∀ i,SL (v i) (dy*akE i.1) (T-H))
  (q: ∀ h:IL m s,∀ n,n+dy*akE h.1<=T ->
    ((∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 h) -
     ∑ j:IL (m-k) (s-d),v j*uhA (C x) y f j.1 h).coeff n=0):
  twOrdGE ((∑ e:KerDIdx wY W s,locC (g e)*udF (C x) y e.1) -
    (∑ e:KerDIdx wY W_F d,locC (f e)*udF (C x) y e.1) *
    (∑ j:IL (m-k) (s-d),locC (v j)*SI j.1)) m:=by
 classical
 have l (h:IL m s):
   (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 h) -
    (∑ j:IL (m-k) (s-d),v j*uhA (C x) y f j.1 h)=0:=by
  by_contra E
  have z:=hO0 D x y S Q f g v O P R h E
  have I:=q h _ z
  rw[coeff_natDegree] at I
  exact(leadingCoeff_ne_zero.mpr E) I
 have J:twOrdGE ((∑ e:KerDIdx wY W s,locC (g e)*udF (C x) y e.1) -
   ∑ h:IL m s,locC (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 h) *
    SI h.1) m:=by
  have o:(∑ e:KerDIdx wY W s,locC (g e)*udF (C x) y e.1) -
    ∑ h:IL m s,locC (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 h) *
     SI h.1=
    ∑ e:KerDIdx wY W s,locC (g e) *
     (udF (C x) y e.1 -
      ∑ h:IL m s,locC (ugP m s (C x) y e.1 h)*SI h.1):=by
   simp_rw[locC,map_sum,Finset.sum_mul]
   rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial K))]
   apply Finset.sum_congr rfl;intro e _
   have u: ∀ a b c:LocalPoly (Polynomial K),a*(b-c)=a*b-a*c:=fun a b c=>
    eq_sub_of_add_eq (G:=LocalPoly (Polynomial K)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial K))])
   rw[u];congr 1
   refine(Finset.sum_congr rfl fun h _=> ?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul,mul_assoc]
  rw[o];apply upx;intro e _
  have r:=(uew wY W s (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  simpa using ulc (unY _)
   (u1I m s (C x) y e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 r.1 r.2.1)
 have L:twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
   (∑ b:IL (m-k) (s-d),locC (v b)*SI b.1) -
   ∑ h:IL m s,locC (∑ b:IL (m-k) (s-d),
    v b*uhA (C x) y f b.1 h)*SI h.1) m:=by
  have o:(∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
    (∑ b:IL (m-k) (s-d),locC (v b)*SI b.1) -
    ∑ h:IL m s,locC (∑ b:IL (m-k) (s-d),
     v b*uhA (C x) y f b.1 h)*SI h.1=
    ∑ b:IL (m-k) (s-d),locC (v b) *
     ((∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1)*SI b.1 -
      ∑ h:IL m s,locC (uhA (C x) y f b.1 h)*SI h.1):=by
   have A:(∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
     (∑ b:IL (m-k) (s-d),locC (v b)*SI b.1)=
     ∑ b:IL (m-k) (s-d),
      (∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
      (locC (v b)*SI b.1):=Finset.mul_sum _ _ _
   have B:(∑ h:IL m s,locC (∑ b:IL (m-k) (s-d),
      v b*uhA (C x) y f b.1 h)*SI h.1)=
     ∑ b:IL (m-k) (s-d), ∑ h:IL m s,
      locC (v b*uhA (C x) y f b.1 h)*SI h.1:=by
    trans∑h:IL m s, ∑ b:IL (m-k) (s-d),
      locC (v b*uhA (C x) y f b.1 h)*SI h.1
    ·apply Finset.sum_congr rfl;intro h _;unfold locC;simp only[map_sum,Finset.sum_mul]
    ·exact Finset.sum_comm
   rw[A,B,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial K))]
   apply Finset.sum_congr rfl;intro b _
   have u: ∀ a w c:LocalPoly (Polynomial K),a*(w-c)=a*w-a*c:=fun a w c=>
    eq_sub_of_add_eq (G:=LocalPoly (Polynomial K)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial K))])
   rw[u]
   refine congrArg₂ (· - ·) (by rw[<- mul_assoc,mul_comm _ (locC (v b)),mul_assoc]) ?_
   refine(Finset.sum_congr rfl fun h _=> ?_).trans (Finset.mul_sum _ _ _).symm
   unfold locC;simp only[map_mul,mul_assoc]
  rw[o];apply upx;intro b _
  have M:=((ujg (m-k) (s-d) _ _ _ _).mp b.2).1
  simpa using ulc (unY _)
   (cMv (by omega) N (C x) y f b.1 M)
 have p:(∑ h:IL m s,locC (∑ e:KerDIdx wY W s,
   g e*ugP m s (C x) y e.1 h)*SI h.1)=
   ∑ h:IL m s,locC (∑ b:IL (m-k) (s-d),
    v b*uhA (C x) y f b.1 h)*SI h.1:=by
  apply Finset.sum_congr rfl;intro h _;rw[sub_eq_zero.mp (l h)]
 have t:=uxQ J L
 rwa [p,sub_sub_sub_cancel_right] at t
lemma l3E{A:Type*} [CommRing A] [IsDomain A]{F:LocalPoly A}
  {m k s d:ℕ}(v:IL (m-k) (s-d)->A)
  (e:twOrdGE F k)(a: ∃ i j,i+j=k/\acO F i j≠0)
  (b:twOrdGE (F*(∑ j:IL (m-k) (s-d),locC (v j)*SI j.1)) m):
  ∀ j,v j=0:=by
 by_cases f:k< m
 ·apply u4l (m-k) (s-d) v
  by_contra g
  have c:=djk e a g
  rw[Nat.add_sub_cancel' f.le] at c
  exact c b
 ·intro j
  have l:m-k=0:=by omega
  have h:=((ujg (m-k) (s-d) _ _ _ _).mp j.2).2.1
  omega
end ProximityPrize.SubmissionBinaryLower.fl0
end
section
namespace ProximityPrize.SubmissionBinaryLower.u3T
open Polynomial ubi ubw ucq ucK
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {Fld:Type*} [Field Fld]
lemma lpN(R:ContactPoly (RatFunc Fld)):
  ∃ d:Polynomial Fld,∃ H:ContactPoly (Polynomial Fld),d≠0 /\
   cC (algebraMap (Polynomial Fld) (RatFunc Fld) d)*R=adY H:=by
 classical
 let e:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have b:Function.Injective e:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have f: ∀ R:ContactPoly (RatFunc Fld),
   ∃ (d:Polynomial Fld)(r:ContactPoly (Polynomial Fld)),d≠0/\cC (e d)*R=adY r:=by
  intro R
  let a:Finset (ℕ×ℕ×ℕ):=
   R.support.biUnion fun k=>(R.coeff k).support.biUnion fun j=>
    ((R.coeff k).coeff j).support.image fun i=>(k,j,i)
  have q: ∀ c:ℕ×ℕ×ℕ,∃ (n d:Polynomial Fld),d≠0 /\
    e d*(((R.coeff c.1).coeff c.2.1).coeff c.2.2)=e n:=fun c=>by
   obtain⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial Fld)) (((R.coeff c.1).coeff c.2.1).coeff c.2.2)
   exact⟨n,d,nonZeroDivisors.ne_zero d.2,by simpa [mul_comm] using hd⟩
  choose nC dC hdC_ne hndC using q
  let d:Polynomial Fld:= ∏ c∈a,dC c
  have o:d≠0:=Finset.prod_ne_zero_iff.mpr fun c _=>hdC_ne c
  have t: ∀ k j i,∃ p:Polynomial Fld,e d*(((R.coeff k).coeff j).coeff i)=e p:=by
   intro k j i
   by_cases l:((R.coeff k).coeff j).coeff i=0
   ·exact⟨0,by simp[l]⟩
   ·have s:(k,j,i)∈a:=by
     simp only[a,Finset.mem_biUnion,Finset.mem_image,Polynomial.mem_support_iff,Prod.mk.injEq]
     exact⟨k,fun h=>l (by simp[h]),j,fun h=>l (by simp[h]),i,l,rfl,rfl,rfl⟩
    refine⟨(∏ c∈a.erase (k,j,i),dC c)*nC (k,j,i), ?_⟩
    have m:d=(∏ c∈a.erase (k,j,i),dC c)*dC (k,j,i):=
     (Finset.mul_prod_erase a dC s).symm.trans (mul_comm _ _)
    rw[m,map_mul,map_mul,mul_assoc,hndC (k,j,i)]
  choose pC hpC using t
  let r:ContactPoly (Polynomial Fld):=
   ∑ k∈R.support,Polynomial.monomial k (∑ j∈(R.coeff k).support,
    Polynomial.monomial j (∑ i∈((R.coeff k).coeff j).support,Polynomial.monomial i (pC k j i)))
  refine⟨d,r,o, ?_⟩
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have D:(((cC (e d)*R).coeff k).coeff j).coeff i=e d*(((R.coeff k).coeff j).coeff i):=by
   unfold cC;simp[Polynomial.coeff_C_mul]
  rw[D,hpC k j i]
  have E:(((adY r).coeff k).coeff j).coeff i=e (((r.coeff k).coeff j).coeff i):=by
   dsimp only[e];simp[adY,aQ4]
  rw[E];congr 1
  dsimp only[r];rw[udi]
  by_cases y:k∈R.support
  ·rw[Finset.sum_eq_single k]
   ·rw[Polynomial.coeff_monomial_same,udi]
    by_cases w:j∈(R.coeff k).support
    ·rw[Finset.sum_eq_single j]
     ·rw[Polynomial.coeff_monomial_same,udi]
      by_cases u:i∈((R.coeff k).coeff j).support
      ·rw[Finset.sum_eq_single i]
       ·rw[Polynomial.coeff_monomial_same]
       ·intro A _ g;simp[Polynomial.coeff_monomial,g]
       ·intro h;exact absurd u h
      ·rw[Finset.sum_eq_zero]
       ·apply b;rw[<- hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp u),mul_zero]
       ·intro A v;simp[Polynomial.coeff_monomial,show A≠i from fun h=>u (h ▸ v)]
     ·intro B _ g;simp[Polynomial.coeff_monomial,g]
     ·intro h;exact absurd w h
    ·rw[Finset.sum_eq_zero]
     ·rw[Polynomial.coeff_zero];apply b
      rw[<- hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp w),Polynomial.coeff_zero,mul_zero]
     ·intro B x;simp[Polynomial.coeff_monomial,show B≠j from fun h=>w (h ▸ x)]
   ·intro C _ g;simp[Polynomial.coeff_monomial,g]
   ·intro h;exact absurd y h
  ·rw[Finset.sum_eq_zero]
   ·rw[Polynomial.coeff_zero,Polynomial.coeff_zero];apply b
    rw[<- hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp y),Polynomial.coeff_zero,Polynomial.coeff_zero,mul_zero]
   ·intro C z;simp[Polynomial.coeff_monomial,show C≠k from fun h=>y (h ▸ z)]
 exact f R
lemma hT9{F G:ContactPoly (Polynomial Fld)}(b:Irreducible F)
  (m:0< F.natDegree)(a:adY F∣adY G):F∣G:=by
 obtain⟨C,hC⟩:=a
 obtain⟨d,H,hd,h⟩:=lpN C
 have c:adY (cC d)=cC (algebraMap (Polynomial Fld) (RatFunc Fld) d):=by
  unfold adY aQ4 cC;simp[Polynomial.map_C]
 have e:cC d*G=F*H:=by
  apply lZ8
  rw[map_mul,map_mul,c,hC,<-h];ring
 have k:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp b
 have l: ¬F∣cC d:=by
  intro f
  have j:(cC d:ContactPoly (Polynomial Fld))≠0:=by
   unfold cC;exact C_ne_zero.mpr (C_ne_zero.mpr (C_ne_zero.mpr hd))
  have g:=natDegree_le_of_dvd f j
  simp[cC] at g
  omega
 exact(k.dvd_or_dvd (show F∣cC d*G from ⟨H,e⟩)).resolve_left l
lemma fnm{F G:ContactPoly (Polynomial Fld)}(a:Irreducible F)
  (f:0< F.natDegree)(h:G≠0)(e:contactDeriv F=0)(d:contactDeriv G=0)
  (q T w W s:ℕ)(j:G.natDegree<=s)(k:wdeg w G<=W)(g:mixed q G<=T)
  (b:adY F∣adY G):
  ∃ H,G=F*H/\contactDeriv H=0/\H.natDegree<=s-F.natDegree /\
   wdeg w H<=W-wdeg w F/\mixed q H<=T-mixed q F:=by
 obtain⟨H,rfl⟩:=hT9 a f b
 have c:H≠0:=right_ne_zero_of_mul h
 rw[urS,e,zero_mul,zero_add] at d
 rw[natDegree_mul a.ne_zero c] at j
 rw[wdeg_mul w a.ne_zero c] at k
 exact⟨H,rfl,(mul_eq_zero.mp d).resolve_left a.ne_zero,by omega,by omega,
  lqx q T a.ne_zero c g⟩
end ProximityPrize.SubmissionBinaryLower.u3T
end
namespace ProximityPrize.SubmissionBinaryLower.uck
open Polynomial ubi ubw ucK u3T
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K]
abbrev bh2{ι:Type*}(a:ι->ℕ):=Σ i,Fin (a i)
noncomputable def decode {ι:Type*}(a:ι->ℕ)(u:bh2 a->K)(i:ι):K[X]:=
 ((degreeLTEquiv K (a i)).symm (fun j=>u ⟨i,j⟩)).val
lemma cLk{ι:Type*}(a:ι->ℕ)(u:bh2 a->K)(i:ι)(j:Fin (a i)):
  (decode a u i).coeff j=u ⟨i,j⟩:=by
 exact congrFun ((degreeLTEquiv K (a i)).apply_symm_apply (fun j=>u ⟨i,j⟩)) j
lemma dxF{ι:Type*}(c:ι->ℕ)(a b:bh2 c->K)(i:ι):
  decode c (a+b) i=decode c a i+decode c b i:=by
 unfold decode
 let d:Fin (c i)->K:=fun j=>a ⟨i,j⟩
 let e:Fin (c i)->K:=fun j=>b ⟨i,j⟩
 change ((degreeLTEquiv K (c i)).symm (d+e)).val=_
 rw[map_add];rfl
lemma ees{ι:Type*}(b:ι->ℕ)(t:K)(a:bh2 b->K)(i:ι):
  decode b (t • a) i=C t*decode b a i:=by
 unfold decode
 let c:Fin (b i)->K:=fun j=>a ⟨i,j⟩
 change ((degreeLTEquiv K (b i)).symm (t • c)).val=_
 rw[map_smul];exact Polynomial.smul_eq_C_mul _
lemma lur{ι:Type*}(a:ι->ℕ)(f:ι->K[X])
  (h: ∀ i,(f i).degree<(a i:WithBot ℕ))(i:ι):
  decode a (fun j=>(f j.1).coeff j.2.val) i=f i:=by
 let p:degreeLT K (a i):=⟨f i,mem_degreeLT.mpr (h i)⟩
 exact congrArg Subtype.val ((degreeLTEquiv K (a i)).symm_apply_apply p)
def grade(e:ℕ×ℕ×ℕ×ℕ):=2*e.2.2.1+e.2.1+e.1
def width{wY W s:ℕ}(q T:ℕ)(e:KerDIdx wY W s):=T+1-q*grade e.1
noncomputable def source {wY W s:ℕ}(q T:ℕ)(u:bh2 (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  ContactPoly (Polynomial K):=
 ∑ e:KerDIdx wY W s,cC (decode (width q T) u e)*ucS e.1
lemma u0F{ι:Type*}(a:ι->ℕ)(T:ℕ)
  (u:bh2 (fun i=>T+1-a i)->K)(i:ι)
  (c:decode (fun i=>T+1-a i) u i≠0):
  (decode (fun i=>T+1-a i) u i).natDegree+a i<=T:=by
 let w (j:ι):=T+1-a j
 have h:(decode w u i).degree<(w i:WithBot ℕ):=
  mem_degreeLT.mp ((degreeLTEquiv K (w i)).symm (fun j=>u ⟨i,j⟩)).property
 rw[degree_eq_natDegree c] at h
 have b:=WithBot.coe_lt_coe.mp h
 dsimp[w] at b;omega
noncomputable def coord {wY W s:ℕ}(p:ContactPoly (Polynomial K))(e:KerDIdx wY W s):K[X]:=
 (((p.coeff e.1.1).coeff (2*e.1.2.2.1+e.1.2.1)).coeff (2*e.1.2.2.2))
lemma coord_sum{wY W s:ℕ}(d:0< wY)(f:KerDIdx wY W s->K[X])(e:KerDIdx wY W s):
  coord (∑ a:KerDIdx wY W s,cC (f a)*ucS a.1) e=f e:=by
 rcases e with ⟨⟨k,r,b,a⟩,c⟩
 have m:=((uew wY W s d k r b a).mp c).1
 unfold coord
 rcases(show r=0\/r=1 by omega) with rfl|rfl
 ·simpa only[Nat.add_zero] using (show (((∑ e:KerDIdx wY W s,cC (f e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a)=f ⟨(k,0,b,a),c⟩ by
   rw[uha d];simp[c])
 ·rw[uha d]
  have g:(2*b+1)%2=1:=by omega
  have h:(2*a)%2=0:=by omega
  have j:(2*b+1)/2=b:=by omega
  have l:2*a/2=a:=by omega
  simp[g,h,j,l,c]
lemma cbY{wY W s q T:ℕ}(a b:bh2 (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  source q T (a+b)=source q T a+source q T b:=by
 simp only[source,dxF,cC,map_add,add_mul,Finset.sum_add_distrib]
lemma cMh{wY W s q T:ℕ}(t:K)
  (a:bh2 (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  source q T (t • a)=cC (C t)*source q T a:=by
 simp only[source,ees,cC,map_mul,mul_assoc,Finset.mul_sum]
lemma unI[CharP K 2]{wY W s q T:ℕ}(c:0< wY)
  (a:bh2 (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  contactDeriv (source q T a)=0/\(source q T a).natDegree<=s/\wdeg wY (source q T a)<=W /\
  mixed q (source q T a)<=T:=by
 have b:contactDeriv (source q T a)=0/\(source q T a).natDegree<=s/\wdeg wY (source q T a)<=W:=by
  apply(upr c _).mpr
  refine⟨decode (width q T) a,rfl,?_⟩
  intro f g;funext i
  have d:=congrArg (fun t=>coord t i) g
  simpa only[source,coord_sum c] using d.symm
 refine⟨b.1,b.2.1,b.2.2,?_⟩
 apply bmq c
 intro e h
 exact u0F (fun v:KerDIdx wY W s=>q*grade v.1) T a e h
lemma eh2[CharP K 2]{wY W s q T:ℕ}(e:0< wY)(p:ContactPoly (Polynomial K))
  (h:contactDeriv p=0)(k:p.natDegree<=s)(g:wdeg wY p<=W)(j:mixed q p<=T):
  ∃ u:bh2 (width (wY:=wY) (W:=W) (s:=s) q T)->K,source q T u=p:=by
 obtain⟨f,he,_⟩:=(upr e p).mp ⟨h,k,g⟩
 have c:=drR e f (he ▸ j)
 have b (i:KerDIdx wY W s):(f i).degree<(width q T i:WithBot ℕ):=by
  by_cases d:f i=0
  ·simp[d]
  ·rw[degree_eq_natDegree d]
   have l:=c i d
   have a:(f i).natDegree<width q T i:=by unfold width grade;omega
   exact_mod_cast a
 refine⟨fun i=>(f i.1).coeff i.2.val,?_⟩
 unfold source
 simp_rw[lur (width q T) f b]
 exact he.symm
