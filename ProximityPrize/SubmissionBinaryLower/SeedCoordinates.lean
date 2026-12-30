import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucK
open Polynomial ubi ubw
variable {K:Type*} [Field K]
local notation "CP" => ContactPoly (Polynomial K)
noncomputable def slopeScale (q:ℕ):BiPoly (Polynomial K):=
 C (C ((Polynomial.X:Polynomial K)^q))
noncomputable def tilt (q:ℕ)(f:CP):CP:=
 f.comp (C (slopeScale q)*Polynomial.X)
noncomputable def mixed (q:ℕ)(f:CP):ℕ:=wYZ q (tilt q f)
lemma coeff_tilt (q:ℕ)(f:CP)(k j i:ℕ):
  ((((tilt q f).coeff k).coeff j).coeff i) =
   (((f.coeff k).coeff j).coeff i)*(Polynomial.X:Polynomial K)^(q*k):=by
 unfold tilt slopeScale;rw[comp_C_mul_X_coeff,<- C_pow,<- C_pow,coeff_mul_C,coeff_mul_C,<-pow_mul]
lemma uBPL (q:ℕ) {f:CP}(a:f≠0):tilt q f≠0:=by
 have b:slopeScale (K:=K) q≠0:=by
  unfold slopeScale;exact C_ne_zero.mpr (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))
 intro h;apply a;exact (Polynomial.comp_C_mul_X_eq_zero_iff (p:=f) (mem_nonZeroDivisors_of_ne_zero b)).mp h
lemma mixed_mul (q:ℕ) {f g:CP}(a:f≠0)(b:g≠0):
  mixed q (f*g)=mixed q f+mixed q g:=by
 unfold mixed tilt;rw[mul_comp];exact wYZ_mul q (uBPL q a) (uBPL q b)
lemma ujW (q bound:ℕ)(f:CP):
  mixed q f<=bound ↔
   ∀ k j i,((f.coeff k).coeff j).coeff i≠0 ->
    (((f.coeff k).coeff j).coeff i).natDegree+q*(j+k)<=bound:=by
 unfold mixed;rw[wYZ_le_iff];constructor
 .intro h k j i hn
  have a:(((tilt q f).coeff k).coeff j).coeff i≠0:=by
   rw[coeff_tilt];exact mul_ne_zero hn (pow_ne_zero _ X_ne_zero)
  specialize h k j i a;rw[coeff_tilt,natDegree_mul hn (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at h;simpa only [Nat.mul_add,Nat.add_assoc,Nat.add_comm (q*j) (q*k)] using h
 .intro h k j i hn
  rw[coeff_tilt] at hn ⊢;have a:=left_ne_zero_of_mul hn;specialize h k j i a;rw[natDegree_mul a (pow_ne_zero _ X_ne_zero),natDegree_X_pow];simpa only [Nat.mul_add,Nat.add_assoc,Nat.add_comm (q*j) (q*k)] using h
lemma uADo (q:ℕ)(f:CP):
  mixed q f<=wYZ q f+q*f.natDegree:=by
 rw[ujW];intro k j i hn;have a:f.coeff k≠0:=by intro h;simp[h] at hn
 have b:=le_natDegree_of_ne_zero a;have c:=(wYZ_le_iff q _ f).mp le_rfl k j i hn;rw[Nat.mul_add];have d:=Nat.mul_le_mul_left q b;omega
lemma u8I (q:ℕ)(f:CP)(b:(f.coeff 1).natDegree=4):
  5*q<=mixed q f:=by
 have c:f.coeff 1≠0:=by intro he;simp[he] at b
 have d:(f.coeff 1).coeff 4≠0:=by
  simpa only [<-b,coeff_natDegree] using leadingCoeff_ne_zero.mpr c
 let a:=(f.coeff 1).coeff 4;have e:a.coeff a.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr d
 have h:=(ujW q _ f).mp le_rfl 1 4 a.natDegree e;omega
lemma uBfm (q T:ℕ) {f g:CP}(a:f≠0)(b:g≠0)(h:mixed q (f*g)<=T):mixed q g<=T-mixed q f:=by rw[mixed_mul q a b] at h;omega
lemma uASr {F:Type*} [Field F] [CharP F 2] {wY W s dy D:ℕ}(g:0<wY)(c:KerDIdx wY W s->Polynomial F)(h:mixed dy (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)<=D):
  ∀ e:KerDIdx wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)<=D:=by
 intro ⟨⟨k,r,b,a⟩,he⟩ hne;have i:=((uew wY W s g k r b a).mp he).1;rcases (show r=0\/r=1 by omega) with rfl | rfl
 .have d:(((∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a) =
    c ⟨(k,0,b,a),he⟩:=by
   rw[uha g];simp[he]
  have f:=(ujW dy D _).mp h k (2*b) (2*a) (d.symm ▸ hne);rw[d] at f;simpa using f
 .have d:(((∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b+1)).coeff (2*a) =
    c ⟨(k,1,b,a),he⟩:=by
   rw[uha g];have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simp[h1,h2,h3,h4,he]
  have f:=(ujW dy D _).mp h k (2*b+1) (2*a) (d.symm ▸ hne);rw[d] at f;simpa using f
lemma sum_bound {F:Type*} [Field F] [CharP F 2] {wY W s dy D:ℕ}(h:0<wY)(c:KerDIdx wY W s->Polynomial F)(d: ∀ e:KerDIdx wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)<=D):
  mixed dy (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)<=D:=by
 rw[ujW];intro k j i hnz;rw[uha h] at hnz ⊢
 by_cases f:j % 2=0/\i % 2=0
 .simp only[f,and_self,↓reduceIte] at hnz ⊢
  split_ifs at hnz ⊢ with hm1
  .have a:=d ⟨(k,0,j/2,i/2),hm1⟩ hnz
   dsimp only at a;have b:2*(j/2)+0=j:=by omega
   rw[b] at a;exact a
  .exact absurd rfl hnz
 .simp only[f,↓reduceIte] at hnz ⊢
  by_cases h10:j % 2=1/\i % 2=0
  .simp only[h10,and_self,↓reduceIte] at hnz ⊢
   split_ifs at hnz ⊢ with hm2
   .have a:=d ⟨(k,1,j/2,i/2),hm2⟩ hnz
    dsimp only at a;have b:2*(j/2)+1=j:=by omega
    rw[b] at a;exact a
   .exact absurd rfl hnz
  .simp only[h10,↓reduceIte] at hnz ⊢
   by_cases g:j % 2=0/\i % 2=1/\0<k
   .simp only[g,and_self,↓reduceIte] at hnz ⊢
    split_ifs at hnz ⊢ with hm3
    .have a:=d ⟨(k-1,1,j/2,i/2),hm3⟩ hnz
     dsimp only at a;have b:2*(j/2)+1+(k-1)=j+k:=by omega
     rw[b] at a;exact a
    .exact absurd rfl hnz
   .simp only[g,↓reduceIte] at hnz;exact absurd rfl hnz
end ProximityPrize.SubmissionBinaryLower.ucK
section
namespace ProximityPrize.SubmissionBinaryLower.ukq
open Polynomial ubi ubw
open scoped BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
def localWeight (e:ℕ × ℕ × ℕ × ℕ):ℕ:=e.1+e.2.1+2*e.2.2.2
lemma uAlA (m s q j a b:ℕ)(d:LocalBasisIdx m s)(c:ufB m s q j a b d≠0):
  localWeight d.1=q+j+2*b:=by
 induction a generalizing q j b with
 | zero=>
  simp only[ufB] at c
  split at c
  .rename_i h;rw[h];rfl
  .contradiction
 | succ a ih=>
  simp only[ufB] at c
  split at c
  .contradiction
  .split at c
   .dsimp only at c
    split at c
    .rename_i h;rw[h];rfl
    .contradiction
   .dsimp only at c
    by_cases h:ufB m s q (j-2) a (b+1) d=0
    .rw[h,zero_add] at c
     have:=ih _ _ _ c;omega
    .have:=ih _ _ _ h
     omega
end ProximityPrize.SubmissionBinaryLower.ukq
end
section
namespace ProximityPrize.SubmissionBinaryLower.urm
open Polynomial ubi ubw ukq
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type*} [Field K]
def Fits (p:K[X])(a cap:ℕ):Prop:=p≠0→p.natDegree+a<= cap
private lemma fits_add {p r:K[X]} {c cap:ℕ}(d:Fits p c cap)(e:Fits r c cap):Fits (p+r) c cap:=by
 intro g
 by_cases h:p=0
 .subst p;simpa using e (by simpa using g)
 by_cases f:r=0
 .subst r;simpa using d h
 have a:=d h;have b:=e f;have:=natDegree_add_le p r;omega
private lemma fits_sum {ι:Type*}(s:Finset ι)(f:ι->K[X]) {o c:ℕ}(h: ∀ i∈s,Fits (f i) o c):Fits (∑ i∈s,f i) o c:=by
 classical
 induction s using Finset.induction_on with
 | empty=> simp[Fits]
 | insert a s ha ih=>
  rw[Finset.sum_insert ha]
  exact fits_add (h a (Finset.mem_insert_self _ _))
   (ih (fun i hi=> h i (Finset.mem_insert_of_mem hi)))
private lemma fits_comp {p r:K[X]} {h k o c:ℕ}(e:Fits p h k)(f:Fits r o (h+c)):Fits (p*r) o (k+c):=by
 intro d;have a:=e (left_ne_zero_of_mul d);have b:=f (right_ne_zero_of_mul d)
 have:=natDegree_mul_le (p:=p) (q:=r);omega
private lemma fits_shift {p r:K[X]} {o c a:ℕ}(b:p.natDegree<= a)(d:Fits r o c):Fits (p*r) o (a+c):=by
 apply fits_comp (h:=0) (k:=a)
 .simpa [Fits] using (fun _:p≠0=> b)
 .simpa using d
private lemma fits_mono {p:K[X]} {o c d:ℕ}(h:Fits p o c)(a:c<= d):
  Fits p o d:=fun hn=> (h hn).trans a
private lemma reduced (m s q j a b dy:ℕ)(c:LocalBasisIdx m s):
  Fits ((ufB m s q j a b c:ℕ):K[X])
   (dy*localWeight c.1) (dy*(q+j+2*b)):=by
 intro d;have e:ufB m s q j a b c≠0:=by intro h;simp[h] at d
 simp[uAlA m s q j a b c e]
private lemma tail (m s q j a b dy r:ℕ)(c:LocalBasisIdx m s)(x:K)(y:K[X])(d:y.natDegree<=dy)(e:r<2):
  Fits (if r=0 then ((ufB m s q j a b c:ℕ):K[X])
     else y*((ufB m s q j a b c:ℕ):K[X]) +
      C x*((ufB m s q (j+1) a b c:ℕ):K[X]) +
      ((ufB m s (q+1) j a b c:ℕ):K[X]))
   (dy*localWeight c.1) (dy*(q+j+2*b+r)):=by
 rcases (show r=0\/r=1 by omega) with rfl|rfl
 .simpa using reduced m s q j a b dy c
 .simp only[one_ne_zero,↓reduceIte]
  apply fits_add
  .apply fits_add
   .convert fits_shift d (reduced m s q j a b dy c) using 1;ring
   .have h:=fits_shift (p:=C x) (a:=0) (by simp) (reduced m s q (j+1) a b dy c)
    convert h using 1;ring
  .convert reduced (K:=K) m s (q+1) j a b dy c using 1;ring
private lemma entry (m s dy k r b a u j v c:ℕ)(d:LocalBasisIdx m s)(x:K)(y:K[X])(e:y.natDegree<= dy)(o:r<2):
  Fits (∑ i∈Finset.range (a+1),∑ h∈Finset.range (b+1),
   (Nat.choose a i:K[X])*(C x^2)^(a-i) *
    ((Nat.choose b h:K[X])*(y^2)^(b-h)) *
    (if r=0 then ((ufB m s u (k+j) (i+v) (h+c) d:ℕ):K[X])
     else y*((ufB m s u (k+j) (i+v) (h+c) d:ℕ):K[X]) +
      C x*((ufB m s u (k+1+j) (i+v) (h+c) d:ℕ):K[X]) +
      ((ufB m s (u+1) (k+j) (i+v) (h+c) d:ℕ):K[X])))
    (dy*localWeight d.1) (dy*(2*b+r+k)+dy*(u+j+2*c)):=by
 apply fits_sum;intro i _
 apply fits_sum;intro h hh
 have n:h<= b:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
 have q:((Nat.choose a i:K[X])*(C x^2)^(a-i)).natDegree=0:=by
  rw[show ((Nat.choose a i:K[X])*(C x^2)^(a-i))=C ((Nat.choose a i:K)*(x^2)^(a-i)) by simp,natDegree_C]
 have p:((Nat.choose b h:K[X])*(y^2)^(b-h)).natDegree<=2*(b-h)*dy:=by
  refine natDegree_mul_le.trans ?_
  simp only[natDegree_natCast,zero_add]
  refine natDegree_pow_le.trans ?_
  have g:(y^2).natDegree<=2*dy:=
   natDegree_pow_le.trans (Nat.mul_le_mul_left 2 e)
  calc
   (b-h)*(y^2).natDegree<=(b-h)*(2*dy):=Nat.mul_le_mul_left _ g
   _=_:=by ring
 have l:(((Nat.choose a i:K[X])*(C x^2)^(a-i))*
   ((Nat.choose b h:K[X])*(y^2)^(b-h))).natDegree<=2*(b-h)*dy:=
  natDegree_mul_le.trans (by omega)
 rw[show k+1+j=k+j+1 by omega]
 apply fits_mono (fits_shift l (tail m s u (k+j) (i+v) (h+c) dy r d x y e o))
 have f:b-h+h=b:=Nat.sub_add_cancel n
 nlinarith only[congrArg (fun t:ℕ=> 2*t*dy) f]
lemma uDAJ [CharP K 2] {wY W d m s dy H:ℕ}(i:0< wY)(x:K)(y:K[X])(o:y.natDegree<= dy)(f:KerDIdx wY W d->K[X])(l:ucK.mixed dy (∑ e:KerDIdx wY W d,cC (f e)*ucS e.1)<= H)(β:ℕ × ℕ × ℕ × ℕ)(g:LocalBasisIdx m s):
  Fits (uhA (C x) y f β g) (dy*localWeight g.1) (H+dy*localWeight β):=by
 rcases β with ⟨u,j,v,c⟩;unfold uhA;apply fits_sum;intro e _
 rcases e with ⟨⟨k,r,b,a⟩,he⟩;have n:=((uew wY W d i k r b a).mp he).1;apply fits_comp (h:=dy*(2*b+r+k)) (k:=H)
 .exact ucK.uASr i f l _
 .exact entry m s dy k r b a u j v c g x y o n
lemma uCMJ {wY W s m dy:ℕ}(f:0< wY)(x:K)(y:K[X])(g:y.natDegree<= dy)(e:KerDIdx wY W s)(c:LocalBasisIdx m s):
  Fits (ugP m s (C x) y e.1 c) (dy*localWeight c.1)
   (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)):=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩;have d:=((uew wY W s f k r b a).mp he).1
 simpa only [ugP,zero_add,add_zero,mul_zero] using
  entry m s dy k r b a 0 0 0 0 c x y g d
lemma uBCH [CharP K 2] {wY W WF d m s k dy H T:ℕ}(j:0< wY)(x:K)(y:K[X])(l:y.natDegree<= dy)(t:H<= T)(f:KerDIdx wY WF d->K[X])(g:KerDIdx wY W s->K[X])(v:LocalBasisIdx (m-k) (s-d)->K[X])(p:ucK.mixed dy (∑ e:KerDIdx wY WF d,cC (f e)*ucS e.1)<= H)(q: ∀ e:KerDIdx wY W s,Fits (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)(w: ∀ i,Fits (v i) (dy*localWeight i.1) (T-H))(h:LocalBasisIdx m s):
  Fits ((∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 h) -
     (∑ i:LocalBasisIdx (m-k) (s-d),v i*uhA (C x) y f i.1 h))
   (dy*localWeight h.1) T:=by
 classical
 have a:Fits (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 h) (dy*localWeight h.1) T:=by
  apply fits_sum;intro e _
  exact (by simpa using fits_comp (c:=0) (q e) (by simpa using uCMJ j x y l e h))
 have b:Fits (∑ i:LocalBasisIdx (m-k) (s-d),v i*uhA (C x) y f i.1 h) (dy*localWeight h.1) T:=by
  apply fits_sum;intro i _
  have r:=uDAJ j x y l f p i.1 h;have o:=fits_comp (c:=H) (w i) (by simpa only [Nat.add_comm H] using r)
  simpa only [Nat.sub_add_cancel t] using o
 have n:Fits (-(∑ i:LocalBasisIdx (m-k) (s-d),v i*uhA (C x) y f i.1 h)) (dy*localWeight h.1) T:=by
  simpa [Fits] using b
 simpa only [sub_eq_add_neg] using fits_add a n
end ProximityPrize.SubmissionBinaryLower.urm
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAYL
open Polynomial ubi ubw ukq urm
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type*} [Field K] [CharP K 2]
lemma uBgs {wY W W_F d m s k dy H T:ℕ}(ab:0< wY)(hd:d<= s)(x:K)(y:K[X])(hy:y.natDegree<= dy)(ht:H<= T)(f:KerDIdx wY W_F d->K[X])(g:KerDIdx wY W s->K[X])(v:LocalBasisIdx (m-k) (s-d)->K[X])(hf:ucK.mixed dy (∑ e:KerDIdx wY W_F d,cC (f e)*ucS e.1)<=H)(hg: ∀ e:KerDIdx wY W s,Fits (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)(hv: ∀ i,Fits (v i) (dy*localWeight i.1) (T-H))(t: ∀ idx:LocalBasisIdx m s,∀ n,n+dy*localWeight idx.1<=T ->
    ((∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 idx) -
     ∑ j:LocalBasisIdx (m-k) (s-d),v j*uhA (C x) y f j.1 idx).coeff n=0):
  twOrdGE ((∑ e:KerDIdx wY W s,locC (g e)*udF (C x) y e.1) -
    (∑ e:KerDIdx wY W_F d,locC (f e)*udF (C x) y e.1) *
    (∑ j:LocalBasisIdx (m-k) (s-d),locC (v j)*udE j.1)) m:=by
 classical
 have q (idx:LocalBasisIdx m s):
   (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 idx) -
    (∑ j:LocalBasisIdx (m-k) (s-d),v j*uhA (C x) y f j.1 idx)=0:=by
  by_contra hn
  have cap:=uBCH ab x y hy ht f g v hf hg hv idx hn
  have p:=t idx _ cap
  rw[coeff_natDegree] at p
  exact (leadingCoeff_ne_zero.mpr hn) p
 have h1:twOrdGE ((∑ e:KerDIdx wY W s,locC (g e)*udF (C x) y e.1) -
   ∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 idx) *
    udE idx.1) m:=by
  have h:(∑ e:KerDIdx wY W s,locC (g e)*udF (C x) y e.1) -
    ∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 idx) *
     udE idx.1 =
    ∑ e:KerDIdx wY W s,locC (g e) *
     (udF (C x) y e.1 -
      ∑ idx:LocalBasisIdx m s,locC (ugP m s (C x) y e.1 idx)*udE idx.1):=by
   simp_rw[locC,map_sum,Finset.sum_mul]
   rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial K))]
   apply Finset.sum_congr rfl;intro e _
   have l: ∀ a b c:LocalPoly (Polynomial K),a*(b-c)=a*b-a*c:=fun a b c=>
    eq_sub_of_add_eq (G:=LocalPoly (Polynomial K)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial K))])
   rw[l];congr 1
   refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul,mul_assoc]
  rw[h];apply upx;intro e _
  have o:=(uew wY W s (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  simpa using ulc (unY _)
   (u1I m s (C x) y e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 o.1 o.2.1)
 have h2:twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
   (∑ b:LocalBasisIdx (m-k) (s-d),locC (v b)*udE b.1) -
   ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-d),
    v b*uhA (C x) y f b.1 idx)*udE idx.1) m:=by
  have h:(∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
    (∑ b:LocalBasisIdx (m-k) (s-d),locC (v b)*udE b.1) -
    ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-d),
     v b*uhA (C x) y f b.1 idx)*udE idx.1 =
    ∑ b:LocalBasisIdx (m-k) (s-d),locC (v b) *
     ((∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1)*udE b.1 -
      ∑ idx:LocalBasisIdx m s,locC (uhA (C x) y f b.1 idx)*udE idx.1):=by
   have z:(∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
     (∑ b:LocalBasisIdx (m-k) (s-d),locC (v b)*udE b.1) =
     ∑ b:LocalBasisIdx (m-k) (s-d),
      (∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
      (locC (v b)*udE b.1):=Finset.mul_sum _ _ _
   have aa:(∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-d),
      v b*uhA (C x) y f b.1 idx)*udE idx.1) =
     ∑ b:LocalBasisIdx (m-k) (s-d),∑ idx:LocalBasisIdx m s,
      locC (v b*uhA (C x) y f b.1 idx)*udE idx.1:=by
    trans ∑ idx:LocalBasisIdx m s,∑ b:LocalBasisIdx (m-k) (s-d),
      locC (v b*uhA (C x) y f b.1 idx)*udE idx.1
    .apply Finset.sum_congr rfl;intro idx _;unfold locC;simp only[map_sum,Finset.sum_mul]
    .exact Finset.sum_comm
   rw[z,aa,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial K))]
   apply Finset.sum_congr rfl;intro b _
   have l: ∀ a b' c:LocalPoly (Polynomial K),a*(b' - c)=a*b' - a*c:=fun a b' c=>
    eq_sub_of_add_eq (G:=LocalPoly (Polynomial K)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial K))])
   rw[l]
   refine congrArg₂ (· - ·) (by rw[<- mul_assoc,mul_comm _ (locC (v b)),mul_assoc]) ?_
   refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
   unfold locC;simp only[map_mul,mul_assoc]
  rw[h];apply upx;intro b _
  have hb:=((ujg (m-k) (s-d) _ _ _ _).mp b.2).1
  simpa using ulc (unY _)
   (uACZ (by omega) hd (C x) y f b.1 hb)
 have r:(∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,
   g e*ugP m s (C x) y e.1 idx)*udE idx.1) =
   ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-d),
    v b*uhA (C x) y f b.1 idx)*udE idx.1:=by
  apply Finset.sum_congr rfl;intro idx _;rw[sub_eq_zero.mp (q idx)]
 have w:=uxQ h1 h2
 rwa [r,sub_sub_sub_cancel_right] at w
lemma uCY6 {A:Type*} [CommRing A] [IsDomain A] {F:LocalPoly A}
  {m k s d:ℕ}(v:LocalBasisIdx (m-k) (s-d)→A)(e:twOrdGE F k)(b: ∃ i j,i+j=k/\twCoeff F i j≠0)(c:twOrdGE (F*(∑ j:LocalBasisIdx (m-k) (s-d),locC (v j)*udE j.1)) m):
  ∀ j,v j=0:=by
 by_cases f:k< m
 .apply u4l (m-k) (s-d) v
  by_contra hn
  have a:=uAGt e b hn;rw[Nat.add_sub_cancel' f.le] at a;exact a c
 .intro j
  have g:m-k=0:=by omega
  have h:=((ujg (m-k) (s-d) _ _ _ _).mp j.2).2.1;omega
end ProximityPrize.SubmissionBinaryLower.uAYL
end
section
namespace ProximityPrize.SubmissionBinaryLower.u3T
open Polynomial ubi ubw ucq ucK
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {Fld:Type*} [Field Fld]
lemma uBdl (R:ContactPoly (RatFunc Fld)):
  ∃ d:Polynomial Fld,∃ H:ContactPoly (Polynomial Fld),d≠0 /\
   cC (algebraMap (Polynomial Fld) (RatFunc Fld) d)*R=liftCRat H:=by
 classical
 let alg:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld);have e:Function.Injective alg:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have r: ∀ R:ContactPoly (RatFunc Fld),
   ∃ (d:Polynomial Fld) (R':ContactPoly (Polynomial Fld)),d≠0/\cC (alg d)*R=liftCRat R':=by
  intro R
  let a:Finset (ℕ × ℕ × ℕ):=
   R.support.biUnion fun k=> (R.coeff k).support.biUnion fun j=>
    ((R.coeff k).coeff j).support.image fun i=> (k,j,i)
  have v: ∀ c:ℕ × ℕ × ℕ,∃ (n d:Polynomial Fld),d≠0 /\
    alg d*(((R.coeff c.1).coeff c.2.1).coeff c.2.2)=alg n:=fun c=> by
   obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial Fld)) (((R.coeff c.1).coeff c.2.1).coeff c.2.2);exact ⟨n,d,nonZeroDivisors.ne_zero d.2,by simpa [mul_comm] using hd⟩
  choose nC dC hdC_ne hndC using v
  let d:Polynomial Fld:=∏ c∈a,dC c;have t:d≠0:=Finset.prod_ne_zero_iff.mpr fun c _=> hdC_ne c
  have x: ∀ k j i,∃ p:Polynomial Fld,alg d*(((R.coeff k).coeff j).coeff i)=alg p:=by
   intro k j i
   by_cases b:((R.coeff k).coeff j).coeff i=0
   .exact ⟨0,by simp[b]⟩
   .have w:(k,j,i)∈a:=by
     simp only[a,Finset.mem_biUnion,Finset.mem_image,Polynomial.mem_support_iff,Prod.mk.injEq];exact ⟨k,fun h=> b (by simp[h]),j,fun h=> b (by simp[h]),i,b,rfl,rfl,rfl⟩
    refine ⟨(∏ c∈a.erase (k,j,i),dC c)*nC (k,j,i),?_⟩
    have s:d=(∏ c∈a.erase (k,j,i),dC c)*dC (k,j,i):=
     (Finset.mul_prod_erase a dC w).symm.trans (mul_comm _ _)
    rw[s,map_mul,map_mul,mul_assoc,hndC (k,j,i)]
  choose pC hpC using x
  let R':ContactPoly (Polynomial Fld):=
   ∑ k∈R.support,Polynomial.monomial k (∑ j∈(R.coeff k).support,
    Polynomial.monomial j (∑ i∈((R.coeff k).coeff j).support,Polynomial.monomial i (pC k j i)))
  refine ⟨d,R',t,?_⟩;apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have y:(((cC (alg d)*R).coeff k).coeff j).coeff i=alg d*(((R.coeff k).coeff j).coeff i):=by
   unfold cC;simp[Polynomial.coeff_C_mul]
  rw[y,hpC k j i]
  have z:(((liftCRat R').coeff k).coeff j).coeff i=alg (((R'.coeff k).coeff j).coeff i):=by
   dsimp only[alg];simp[liftCRat,liftBiRat]
  rw[z];congr 1
  dsimp only[R'];rw[udi]
  by_cases l:k∈R.support
  .rw[Finset.sum_eq_single k]
   .rw[Polynomial.coeff_monomial_same,udi]
    by_cases g:j∈(R.coeff k).support
    .rw[Finset.sum_eq_single j]
     .rw[Polynomial.coeff_monomial_same,udi]
      by_cases f:i∈((R.coeff k).coeff j).support
      .rw[Finset.sum_eq_single i]
       .rw[Polynomial.coeff_monomial_same]
       .intro m _ hne;simp[Polynomial.coeff_monomial,hne]
       .intro h;exact absurd f h
      .rw[Finset.sum_eq_zero]
       .apply e;rw[<- hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp f),mul_zero]
       .intro m hi';simp[Polynomial.coeff_monomial,show m≠i from fun h=> f (h ▸ hi')]
     .intro o _ hne;simp[Polynomial.coeff_monomial,hne]
     .intro h;exact absurd g h
    .rw[Finset.sum_eq_zero]
     .rw[Polynomial.coeff_zero];apply e
      rw[<- hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp g),Polynomial.coeff_zero,mul_zero]
     .intro o hj';simp[Polynomial.coeff_monomial,show o≠j from fun h=> g (h ▸ hj')]
   .intro q _ hne;simp[Polynomial.coeff_monomial,hne]
   .intro h;exact absurd l h
  .rw[Finset.sum_eq_zero]
   .rw[Polynomial.coeff_zero,Polynomial.coeff_zero];apply e
    rw[<- hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp l),Polynomial.coeff_zero,Polynomial.coeff_zero,mul_zero]
   .intro q hk';simp[Polynomial.coeff_monomial,show q≠k from fun h=> l (h ▸ hk')]
 exact r R
lemma uBPj {F G:ContactPoly (Polynomial Fld)}(b:Irreducible F)(j:0< F.natDegree)(a:liftCRat F∣liftCRat G):F∣G:=by
 obtain ⟨C,hC⟩:=a;obtain ⟨d,H,hd,h⟩:=uBdl C
 have c:liftCRat (cC d)=cC (algebraMap (Polynomial Fld) (RatFunc Fld) d):=by
  unfold liftCRat liftBiRat cC;simp[Polynomial.map_C]
 have he:cC d*G=F*H:=by
  apply uCSO;rw[map_mul,map_mul,c,hC,<-h];ring
 have i:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp b
 have no: ¬F∣cC d:=by
  intro e
  have g:(cC d:ContactPoly (Polynomial Fld))≠0:=by
   unfold cC;exact C_ne_zero.mpr (C_ne_zero.mpr (C_ne_zero.mpr hd))
  have f:=natDegree_le_of_dvd e g;simp[cC] at f;omega
 exact (i.dvd_or_dvd (show F∣cC d*G from ⟨H,he⟩)).resolve_left no
lemma uAaA {F G:ContactPoly (Polynomial Fld)}(a:Irreducible F)(f:0< F.natDegree)(h:G≠0)(e:contactDeriv F=0)(c:contactDeriv G=0)(q T w W s:ℕ)(i:G.natDegree<= s)(j:wdeg w G<= W)(g:mixed q G<= T)(d:liftCRat F∣liftCRat G):
  ∃ H,G=F*H/\contactDeriv H=0/\H.natDegree<= s-F.natDegree /\
   wdeg w H<= W-wdeg w F/\mixed q H<= T-mixed q F:=by
 obtain ⟨H,rfl⟩:=uBPj a f d;have b:H≠0:=right_ne_zero_of_mul h;rw[urS,e,zero_mul,zero_add] at c;rw[natDegree_mul a.ne_zero b] at i;rw[wdeg_mul w a.ne_zero b] at j
 exact ⟨H,rfl,(mul_eq_zero.mp c).resolve_left a.ne_zero,by omega,by omega,
  uBfm q T a.ne_zero b g⟩
end ProximityPrize.SubmissionBinaryLower.u3T
end
namespace ProximityPrize.SubmissionBinaryLower.uck
open Polynomial ubi ubw ucK u3T
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K]
abbrev Indices {ι:Type*}(width:ι->ℕ):=Σ i,Fin (width i)
noncomputable def decode {ι:Type*}(width:ι->ℕ)(u:Indices width->K)(i:ι):K[X]:=
 ((degreeLTEquiv K (width i)).symm (fun j=> u ⟨i,j⟩)).val
lemma uAAY {ι:Type*}(width:ι->ℕ)(u:Indices width->K)(i:ι)(j:Fin (width i)):
  (decode width u i).coeff j=u ⟨i,j⟩:=by
 exact congrFun ((degreeLTEquiv K (width i)).apply_symm_apply (fun j=> u ⟨i,j⟩)) j
lemma decode_add {ι:Type*}(width:ι->ℕ)(a b:Indices width->K)(i:ι):
  decode width (a+b) i=decode width a i+decode width b i:=by
 unfold decode;let c:Fin (width i)->K:=fun j=> a ⟨i,j⟩
 let d:Fin (width i)->K:=fun j=> b ⟨i,j⟩
 change ((degreeLTEquiv K (width i)).symm (c+d)).val=_;rw[map_add];rfl
lemma uASx {ι:Type*}(width:ι->ℕ)(t:K)(a:Indices width->K)(i:ι):
  decode width (t • a) i=C t*decode width a i:=by
 unfold decode;let b:Fin (width i)->K:=fun j=> a ⟨i,j⟩
 change ((degreeLTEquiv K (width i)).symm (t • b)).val=_;rw[map_smul];exact Polynomial.smul_eq_C_mul _
lemma uBkL {ι:Type*}(width:ι->ℕ)(f:ι->K[X])(h: ∀ i,(f i).degree<(width i:WithBot ℕ))(i:ι):
  decode width (fun j=> (f j.1).coeff j.2.val) i=f i:=by
 let p:degreeLT K (width i):=⟨f i,mem_degreeLT.mpr (h i)⟩;exact congrArg Subtype.val ((degreeLTEquiv K (width i)).symm_apply_apply p)
def grade (e:ℕ × ℕ × ℕ × ℕ):=2*e.2.2.1+e.2.1+e.1
def width {wY W s:ℕ}(q T:ℕ)(e:KerDIdx wY W s):=T+1-q*grade e.1
noncomputable def source {wY W s:ℕ}(q T:ℕ)(u:Indices (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  ContactPoly (Polynomial K):=
 ∑ e:KerDIdx wY W s,cC (decode (width q T) u e)*ucS e.1
lemma u0F {ι:Type*}(a:ι->ℕ)(T:ℕ)(u:Indices (fun i=> T+1-a i)->K)(i:ι)(c:decode (fun i=> T+1-a i) u i≠0):
  (decode (fun i=> T+1-a i) u i).natDegree+a i<=T:=by
 let w (j:ι):=T+1-a j
 have h:(decode w u i).degree<(w i:WithBot ℕ):=
  mem_degreeLT.mp ((degreeLTEquiv K (w i)).symm (fun j=> u ⟨i,j⟩)).property
 rw[degree_eq_natDegree c] at h;have b:=WithBot.coe_lt_coe.mp h;dsimp[w] at b;omega
noncomputable def coord {wY W s:ℕ}(p:ContactPoly (Polynomial K))(e:KerDIdx wY W s):K[X]:=
  (((p.coeff e.1.1).coeff (2*e.1.2.2.1+e.1.2.1)).coeff (2*e.1.2.2.2))
lemma coord_sum {wY W s:ℕ}(c:0< wY)(f:KerDIdx wY W s->K[X])(e:KerDIdx wY W s):
  coord (∑ a:KerDIdx wY W s,cC (f a)*ucS a.1) e=f e:=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩;have d:=((uew wY W s c k r b a).mp he).1;unfold coord;rcases (show r=0\/r=1 by omega) with rfl|rfl
 .simpa only [Nat.add_zero] using (show (((∑ e:KerDIdx wY W s,cC (f e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a)=f ⟨(k,0,b,a),he⟩ by
   rw[uha c];simp[he])
 .rw[uha c]
  have h1:(2*b+1)%2=1:=by omega
  have h2:(2*a)%2=0:=by omega
  have h3:(2*b+1)/2=b:=by omega
  have h4:2*a/2=a:=by omega
  simp[h1,h2,h3,h4,he]
lemma source_add {wY W s q T:ℕ}(a b:Indices (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  source q T (a+b)=source q T a+source q T b:=by
 simp only[source,decode_add,cC,map_add,add_mul,Finset.sum_add_distrib]
lemma uACE {wY W s q T:ℕ}(t:K)(a:Indices (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  source q T (t • a)=cC (C t)*source q T a:=by
 simp only[source,uASx,cC,map_mul,mul_assoc,Finset.mul_sum]
lemma unI [CharP K 2] {wY W s q T:ℕ}(b:0< wY)(a:Indices (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  contactDeriv (source q T a)=0/\(source q T a).natDegree<= s/\wdeg wY (source q T a)<= W /\
  mixed q (source q T a)<= T:=by
 have h1:contactDeriv (source q T a)=0/\(source q T a).natDegree<= s/\wdeg wY (source q T a)<= W:=by
  apply (upr b _).mpr;refine ⟨decode (width q T) a,rfl,?_⟩;intro f hf;funext i
  have he:=congrArg (fun t=> coord t i) hf
  simpa only [source,coord_sum b] using he.symm
 refine ⟨h1.1,h1.2.1,h1.2.2,?_⟩;apply sum_bound b;intro e hn;exact u0F (fun v:KerDIdx wY W s=> q*grade v.1) T a e hn
lemma uAXN [CharP K 2] {wY W s q T:ℕ}(b:0< wY)(p:ContactPoly (Polynomial K))(g:contactDeriv p=0)(j:p.natDegree<= s)(e:wdeg wY p<= W)(h:mixed q p<= T):
  ∃ u:Indices (width (wY:=wY) (W:=W) (s:=s) q T)->K,source q T u=p:=by
 obtain ⟨f,he,_⟩:=(upr b p).mp ⟨g,j,e⟩;have d:=uASr b f (he ▸ h)
 have c (i:KerDIdx wY W s):(f i).degree<(width q T i:WithBot ℕ):=by
  by_cases a:f i=0
  .simp[a]
  .rw[degree_eq_natDegree a]
   have k:=d i a;have bound:(f i).natDegree<width q T i:=by unfold width grade;omega
   exact_mod_cast bound
 refine ⟨fun i=> (f i.1).coeff i.2.val,?_⟩
 unfold source
 simp_rw[uBkL (width q T) f c]
 exact he.symm
