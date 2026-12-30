import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucK
open Polynomial ubi ubw
variable {K:Type*} [Field K]
local notation "CP" => Wa (Polynomial K)
noncomputable def HTG (q:ℕ):Nd (Polynomial K):=
 C (C ((Polynomial.X:Polynomial K)^q))
noncomputable def Aap (q:ℕ) (f:CP):CP:=
 f.comp (C (HTG q)*Polynomial.X)
noncomputable def UT (q:ℕ) (f:CP):ℕ:=wYZ q (Aap q f)
theorem Ibr (q:ℕ) (f:CP) (k j i:ℕ):
  ((((Aap q f).coeff k).coeff j).coeff i)=
   (((f.coeff k).coeff j).coeff i)*(Polynomial.X:Polynomial K)^(q*k):=by
 unfold Aap HTG
 rw[comp_C_mul_X_coeff,<-C_pow,<-C_pow,coeff_mul_C,coeff_mul_C,<-pow_mul]
theorem M6U (q:ℕ) {f:CP} (hf:f≠0):Aap q f≠0:=by
 have hs:HTG (K:=K) q≠0:=by
  unfold HTG;exact C_ne_zero.mpr (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))
 intro h
 apply hf
 exact (Polynomial.comp_C_mul_X_eq_zero_iff (p:=f) (mem_nonZeroDivisors_of_ne_zero hs)).mp h
theorem Ep9 (q:ℕ) {f g:CP} (hf:f≠0) (hg:g≠0):
  UT q (f*g)=UT q f+UT q g:=by
 unfold UT Aap
 rw[mul_comp]
 exact EXu q (M6U q hf) (M6U q hg)
theorem ujW (q bound:ℕ) (f:CP):
  UT q f<=bound↔
   ∀ k j i,((f.coeff k).coeff j).coeff i≠0 ->
    (((f.coeff k).coeff j).coeff i).natDegree+q*(j+k)<=bound:=by
 unfold UT
 rw[CLt]
 constructor
 .intro h k j i hn
  have hc:(((Aap q f).coeff k).coeff j).coeff i≠0:=by
   rw[Ibr];exact mul_ne_zero hn (pow_ne_zero _ X_ne_zero)
  specialize h k j i hc
  rw[Ibr,natDegree_mul hn (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at h
  simpa only [Nat.mul_add,Nat.add_assoc,Nat.add_comm (q*j) (q*k)] using h
 .intro h k j i hn
  rw[Ibr] at hn ⊢
  have hc:=left_ne_zero_of_mul hn
  specialize h k j i hc
  rw[natDegree_mul hc (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
  simpa only [Nat.mul_add,Nat.add_assoc,Nat.add_comm (q*j) (q*k)] using h
theorem G1Z (q:ℕ) (f:CP):
  UT q f<=wYZ q f+q*f.natDegree:=by
 rw[ujW]
 intro k j i hn
 have A2R:f.coeff k≠0:=by intro h;simp[h] at hn
 have hk:=le_natDegree_of_ne_zero A2R
 have AYG:=(CLt q _ f).mp le_rfl k j i hn
 rw[Nat.mul_add]
 have hkr:=Nat.mul_le_mul_left q hk
 omega
theorem u8I (q:ℕ) (f:CP) (hd:(f.coeff 1).natDegree=4):
  5*q<=UT q f:=by
 have ha:f.coeff 1≠0:=by intro he;simp[he] at hd
 have hc:(f.coeff 1).coeff 4≠0:=by
  simpa only [<-hd,coeff_natDegree] using leadingCoeff_ne_zero.mpr ha
 let a:=(f.coeff 1).coeff 4
 have hz:a.coeff a.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hc
 have h:=(ujW q _ f).mp le_rfl 1 4 a.natDegree hz
 omega
theorem RpT (q T:ℕ) {f g:CP} (hf:f≠0) (hg:g≠0)
  (h:UT q (f*g)<=T):UT q g<=T-UT q f:=by
 rw[Ep9 q hf hg] at h;omega
lemma IBB {F:Type*} [Field F] [CharP F 2] {wY W s dy D:ℕ} (hwY:0<wY)
  (c:UK wY W s->Polynomial F)
  (hw:UT dy (∑ e:UK wY W s,cC (c e)*ucS e.1)<=D):
  ∀ e:UK wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)<=D:=by
 intro ⟨⟨k,r,b,a⟩,he⟩ UA
 have hr:=((uew wY W s hwY k r b a).mp he).1
 rcases (show r=0\/r=1 by omega) with rfl | rfl
 .have A2R:(((∑ e:UK wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a)=
    c ⟨(k,0,b,a),he⟩:=by
   rw[uha hwY];simp[he]
  have hle:=(ujW dy D _).mp hw k (2*b) (2*a) (A2R.symm ▸ UA)
  rw[A2R] at hle;simpa using hle
 .have A2R:(((∑ e:UK wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b+1)).coeff (2*a)=
    c ⟨(k,1,b,a),he⟩:=by
   rw[uha hwY]
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simp[h1,h2,h3,h4,he]
  have hle:=(ujW dy D _).mp hw k (2*b+1) (2*a) (A2R.symm ▸ UA)
  rw[A2R] at hle;simpa using hle
lemma DEC {F:Type*} [Field F] [CharP F 2] {wY W s dy D:ℕ} (hwY:0<wY)
  (c:UK wY W s->Polynomial F)
  (hc:∀ e:UK wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)<=D):
  UT dy (∑ e:UK wY W s,cC (c e)*ucS e.1)<=D:=by
 rw[ujW]
 intro k j i hnz
 rw[uha hwY] at hnz ⊢
 by_cases h00:j % 2=0/\i % 2=0
 .simp only[h00,and_self,↓reduceIte] at hnz ⊢
  split_ifs at hnz ⊢ with hm1
  .have hle:=hc ⟨(k,0,j/2,i/2),hm1⟩ hnz
   dsimp only at hle
   have hj:2*(j/2)+0=j:=by omega
   rw[hj] at hle;exact hle
  .exact absurd rfl hnz
 .simp only[h00,↓reduceIte] at hnz ⊢
  by_cases TD:j % 2=1/\i % 2=0
  .simp only[TD,and_self,↓reduceIte] at hnz ⊢
   split_ifs at hnz ⊢ with hm2
   .have hle:=hc ⟨(k,1,j/2,i/2),hm2⟩ hnz
    dsimp only at hle
    have hj:2*(j/2)+1=j:=by omega
    rw[hj] at hle;exact hle
   .exact absurd rfl hnz
  .simp only[TD,↓reduceIte] at hnz ⊢
   by_cases h01:j % 2=0/\i % 2=1/\0<k
   .simp only[h01,and_self,↓reduceIte] at hnz ⊢
    split_ifs at hnz ⊢ with hm3
    .have hle:=hc ⟨(k-1,1,j/2,i/2),hm3⟩ hnz
     dsimp only at hle
     have hj:2*(j/2)+1+(k-1)=j+k:=by omega
     rw[hj] at hle;exact hle
    .exact absurd rfl hnz
   .simp only[h01,↓reduceIte] at hnz;exact absurd rfl hnz
end ProximityPrize.SubmissionBinaryLower.ucK
section
namespace ProximityPrize.SubmissionBinaryLower.ukq
open Polynomial ubi ubw
open scoped BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
def A1d (e:ℕ × ℕ × ℕ × ℕ):ℕ:=e.1+e.2.1+2*e.2.2.2
theorem JrJ (m s q j a b:ℕ) (idx:AAY m s)
  (hn:ufB m s q j a b idx≠0):
  A1d idx.1=q+j+2*b:=by
 induction a generalizing q j b with
 | zero=>
  simp only[ufB] at hn
  split at hn
  .rename_i h;rw[h];rfl
  .contradiction
 | succ a ih=>
  simp only[ufB] at hn
  split at hn
  .contradiction
  .split at hn
   .dsimp only at hn
    split at hn
    .rename_i h;rw[h];rfl
    .contradiction
   .dsimp only at hn
    by_cases h:ufB m s q (j-2) a (b+1) idx=0
    .rw[h,zero_add] at hn
     have:=ih _ _ _ hn
     omega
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
def ALE (p:K[X]) (out Kw:ℕ):Prop:=p≠0→p.natDegree+out<=Kw
private theorem K3 {p r:K[X]} {out Kw:ℕ} (hp:ALE p out Kw)
  (hr:ALE r out Kw):ALE (p+r) out Kw:=by
 intro hn
 by_cases h:p=0
 .subst p;simpa using hr (by simpa using hn)
 by_cases h':r=0
 .subst r;simpa using hp h
 have a:=hp h;have b:=hr h';have:=natDegree_add_le p r;omega
private theorem D0Q {ι:Type*} (s:Finset ι) (f:ι->K[X]) {o c:ℕ}
  (h:∀ i∈s,ALE (f i) o c):ALE (∑ i∈s,f i) o c:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[ALE]
 | insert a s ha ih=>
  rw[Finset.sum_insert ha]
  exact K3 (h a (Finset.mem_insert_self _ _))
   (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))
private theorem K2 {p r:K[X]} {h k o c:ℕ} (hp:ALE p h k)
  (hr:ALE r o (h+c)):ALE (p*r) o (k+c):=by
 intro hn
 have a:=hp (left_ne_zero_of_mul hn);have b:=hr (right_ne_zero_of_mul hn)
 have:=natDegree_mul_le (p:=p) (q:=r);omega
private theorem K4 {p r:K[X]} {o c a:ℕ} (hp:p.natDegree<=a)
  (hr:ALE r o c):ALE (p*r) o (a+c):=by
 apply K2 (h:=0) (k:=a)
 .simpa [ALE] using (fun _:p≠0=>hp)
 .simpa using hr
private theorem K5 {p:K[X]} {o c d:ℕ} (h:ALE p o c) (hcd:c<=d):
  ALE p o d:=fun hn=>(h hn).trans hcd
private theorem reduced (m s q j a b dy:ℕ) (idx:AAY m s):
  ALE ((ufB m s q j a b idx:ℕ):K[X])
   (dy*A1d idx.1) (dy*(q+j+2*b)):=by
 intro hn
 have hr:ufB m s q j a b idx≠0:=by intro h;simp[h] at hn
 simp[JrJ m s q j a b idx hr]
private theorem tail (m s q j a b dy r:ℕ) (idx:AAY m s)
  (x:K) (y:K[X]) (hy:y.natDegree<=dy) (hr:r<2):
  ALE (if r=0 then ((ufB m s q j a b idx:ℕ):K[X])
     else y*((ufB m s q j a b idx:ℕ):K[X])+
      C x*((ufB m s q (j+1) a b idx:ℕ):K[X])+
      ((ufB m s (q+1) j a b idx:ℕ):K[X]))
   (dy*A1d idx.1) (dy*(q+j+2*b+r)):=by
 rcases (show r=0\/r=1 by omega) with rfl|rfl
 .simpa using reduced m s q j a b dy idx
 .simp only[one_ne_zero,↓reduceIte]
  apply K3
  .apply K3
   .convert K4 hy (reduced m s q j a b dy idx) using 1;ring
   .have h:=K4 (p:=C x) (a:=0) (by simp) (reduced m s q (j+1) a b dy idx)
    convert h using 1;ring
  .convert reduced (K:=K) m s (q+1) j a b dy idx using 1;ring
private theorem entry (m s dy k r b a u j v c:ℕ) (idx:AAY m s)
  (x:K) (y:K[X]) (hy:y.natDegree<=dy) (hr:r<2):
  ALE (∑ i∈Finset.range (a+1),∑ h∈Finset.range (b+1),
   (Nat.choose a i:K[X])*(C x^2)^(a-i)*
    ((Nat.choose b h:K[X])*(y^2)^(b-h))*
    (if r=0 then ((ufB m s u (k+j) (i+v) (h+c) idx:ℕ):K[X])
     else y*((ufB m s u (k+j) (i+v) (h+c) idx:ℕ):K[X])+
      C x*((ufB m s u (k+1+j) (i+v) (h+c) idx:ℕ):K[X])+
      ((ufB m s (u+1) (k+j) (i+v) (h+c) idx:ℕ):K[X])))
    (dy*A1d idx.1) (dy*(2*b+r+k)+dy*(u+j+2*c)):=by
 apply D0Q;intro i _
 apply D0Q;intro h hh
 have hb:h<=b:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
 have hx:((Nat.choose a i:K[X])*(C x^2)^(a-i)).natDegree=0:=by
  rw[show ((Nat.choose a i:K[X])*(C x^2)^(a-i))=C ((Nat.choose a i:K)*(x^2)^(a-i)) by simp,natDegree_C]
 have hyy:((Nat.choose b h:K[X])*(y^2)^(b-h)).natDegree<=2*(b-h)*dy:=by
  refine natDegree_mul_le.trans ?_
  simp only[natDegree_natCast,zero_add]
  refine natDegree_pow_le.trans ?_
  have hh':(y^2).natDegree<=2*dy:=
   natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hy)
  calc
   (b-h)*(y^2).natDegree<=(b-h)*(2*dy):=Nat.mul_le_mul_left _ hh'
   _=_:=by ring
 have hxy:(((Nat.choose a i:K[X])*(C x^2)^(a-i))*
   ((Nat.choose b h:K[X])*(y^2)^(b-h))).natDegree<=2*(b-h)*dy:=
  natDegree_mul_le.trans (by omega)
 rw[show k+1+j=k+j+1 by omega]
 apply K5 (K4 hxy (tail m s u (k+j) (i+v) (h+c) dy r idx x y hy hr))
 have hb':b-h+h=b:=Nat.sub_add_cancel hb
 nlinarith only[congrArg (fun t:ℕ=>2*t*dy) hb']
theorem Sfe [CharP K 2] {wY W d m s dy H:ℕ}
  (hw:0<wY) (x:K) (y:K[X]) (hy:y.natDegree<=dy)
  (f:UK wY W d->K[X])
  (hf:ucK.UT dy (∑ e:UK wY W d,cC (f e)*ucS e.1)<=H)
  (β:ℕ × ℕ × ℕ × ℕ) (idx:AAY m s):
  ALE (uhA (C x) y f β idx) (dy*A1d idx.1) (H+dy*A1d β):=by
 rcases β with ⟨u,j,v,c⟩
 unfold uhA
 apply D0Q;intro e _
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have hr:=((uew wY W d hw k r b a).mp he).1
 apply K2 (h:=dy*(2*b+r+k)) (k:=H)
 .exact ucK.IBB hw f hf _
 .exact entry m s dy k r b a u j v c idx x y hy hr
theorem SKN {wY W s m dy:ℕ} (hw:0<wY) (x:K) (y:K[X])
  (hy:y.natDegree<=dy) (e:UK wY W s) (idx:AAY m s):
  ALE (ugP m s (C x) y e.1 idx) (dy*A1d idx.1)
   (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)):=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have hr:=((uew wY W s hw k r b a).mp he).1
 simpa only [ugP,zero_add,add_zero,mul_zero] using
  entry m s dy k r b a 0 0 0 0 idx x y hy hr
theorem M2W [CharP K 2] {wY W WF d m s k dy H T:ℕ}
  (hw:0<wY) (x:K) (y:K[X]) (hy:y.natDegree<=dy) (ht:H<=T)
  (f:UK wY WF d->K[X]) (g:UK wY W s->K[X])
  (v:AAY (m-k) (s-d)->K[X])
  (hf:ucK.UT dy (∑ e:UK wY WF d,cC (f e)*ucS e.1)<=H)
  (hg:∀ e:UK wY W s,ALE (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)
  (hv:∀ i,ALE (v i) (dy*A1d i.1) (T-H)) (idx:AAY m s):
  ALE ((∑ e:UK wY W s,g e*ugP m s (C x) y e.1 idx) -
     (∑ i:AAY (m-k) (s-d),v i*uhA (C x) y f i.1 idx))
   (dy*A1d idx.1) T:=by
 classical
 have a:ALE (∑ e:UK wY W s,g e*ugP m s (C x) y e.1 idx) (dy*A1d idx.1) T:=by
  apply D0Q;intro e _
  exact (by simpa using K2 (c:=0) (hg e) (by simpa using SKN hw x y hy e idx))
 have b:ALE (∑ i:AAY (m-k) (s-d),v i*uhA (C x) y f i.1 idx) (dy*A1d idx.1) T:=by
  apply D0Q;intro i _
  have hp:=Sfe hw x y hy f hf i.1 idx
  have hc:=K2 (c:=H) (hv i) (by simpa only [Nat.add_comm H] using hp)
  simpa only [Nat.sub_add_cancel ht] using hc
 have bn:ALE (-(∑ i:AAY (m-k) (s-d),v i*uhA (C x) y f i.1 idx)) (dy*A1d idx.1) T:=by
  simpa [ALE] using b
 simpa only [sub_eq_add_neg] using K3 a bn
end ProximityPrize.SubmissionBinaryLower.urm
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAYL
open Polynomial ubi ubw ukq urm
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type*} [Field K] [CharP K 2]
theorem RqA {wY W Mg d m s k dy H T:ℕ}
  (hwY:0<wY) (hd:d<=s) (x:K) (y:K[X]) (hy:y.natDegree<=dy) (ht:H<=T)
  (WZ:UK wY Mg d->K[X]) (g:UK wY W s->K[X])
  (v:AAY (m-k) (s-d)->K[X])
  (hf:ucK.UT dy (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1)<=H)
  (hg:∀ e:UK wY W s,ALE (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)
  (hv:∀ i,ALE (v i) (dy*A1d i.1) (T-H))
  (GZM:∀ idx:AAY m s,∀ n,n+dy*A1d idx.1<=T ->
    ((∑ e:UK wY W s,g e*ugP m s (C x) y e.1 idx) -
     ∑ j:AAY (m-k) (s-d),v j*uhA (C x) y WZ j.1 idx).coeff n=0):
  AHM ((∑ e:UK wY W s,YS (g e)*udF (C x) y e.1) -
    (∑ e:UK wY Mg d,YS (WZ e)*udF (C x) y e.1)*
    (∑ j:AAY (m-k) (s-d),YS (v j)*udE j.1)) m:=by
 classical
 have FFb (idx:AAY m s):
   (∑ e:UK wY W s,g e*ugP m s (C x) y e.1 idx) -
    (∑ j:AAY (m-k) (s-d),v j*uhA (C x) y WZ j.1 idx)=0:=by
  by_contra hn
  have Kw:=M2W hwY x y hy ht WZ g v hf hg hv idx hn
  have hz:=GZM idx _ Kw
  rw[coeff_natDegree] at hz
  exact (leadingCoeff_ne_zero.mpr hn) hz
 have h1:AHM ((∑ e:UK wY W s,YS (g e)*udF (C x) y e.1) -
   ∑ idx:AAY m s,YS (∑ e:UK wY W s,g e*ugP m s (C x) y e.1 idx)*
    udE idx.1) m:=by
  have Ahi:(∑ e:UK wY W s,YS (g e)*udF (C x) y e.1) -
    ∑ idx:AAY m s,YS (∑ e:UK wY W s,g e*ugP m s (C x) y e.1 idx)*
     udE idx.1=
    ∑ e:UK wY W s,YS (g e)*
     (udF (C x) y e.1 -
      ∑ idx:AAY m s,YS (ugP m s (C x) y e.1 idx)*udE idx.1):=by
   simp_rw[YS,map_sum,Finset.sum_mul]
   rw[Finset.sum_comm,<-Finset.sum_sub_distrib (G:=AHu (Polynomial K))]
   apply Finset.sum_congr rfl;intro e _
   have hms:∀ a b c:AHu (Polynomial K),a*(b-c)=a*b-a*c:=fun a b c=>
    eq_sub_of_add_eq (G:=AHu (Polynomial K)) (by rw[<-mul_add,sub_add_cancel (G:=AHu (Polynomial K))])
   rw[hms];congr 1
   refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul,mul_assoc]
  rw[Ahi];apply upx;intro e _
  have AEr:=(uew wY W s (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  simpa using ulc (unY _)
   (u1I m s (C x) y e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 AEr.1 AEr.2.1)
 have h2:AHM ((∑ e1:UK wY Mg d,YS (WZ e1)*udF (C x) y e1.1)*
   (∑ b:AAY (m-k) (s-d),YS (v b)*udE b.1) -
   ∑ idx:AAY m s,YS (∑ b:AAY (m-k) (s-d),
    v b*uhA (C x) y WZ b.1 idx)*udE idx.1) m:=by
  have Ahi:(∑ e1:UK wY Mg d,YS (WZ e1)*udF (C x) y e1.1)*
    (∑ b:AAY (m-k) (s-d),YS (v b)*udE b.1) -
    ∑ idx:AAY m s,YS (∑ b:AAY (m-k) (s-d),
     v b*uhA (C x) y WZ b.1 idx)*udE idx.1=
    ∑ b:AAY (m-k) (s-d),YS (v b)*
     ((∑ e1:UK wY Mg d,YS (WZ e1)*udF (C x) y e1.1)*udE b.1 -
      ∑ idx:AAY m s,YS (uhA (C x) y WZ b.1 idx)*udE idx.1):=by
   have h2a:(∑ e1:UK wY Mg d,YS (WZ e1)*udF (C x) y e1.1)*
     (∑ b:AAY (m-k) (s-d),YS (v b)*udE b.1)=
     ∑ b:AAY (m-k) (s-d),
      (∑ e1:UK wY Mg d,YS (WZ e1)*udF (C x) y e1.1)*
      (YS (v b)*udE b.1):=Finset.mul_sum _ _ _
   have h2b:(∑ idx:AAY m s,YS (∑ b:AAY (m-k) (s-d),
      v b*uhA (C x) y WZ b.1 idx)*udE idx.1)=
     ∑ b:AAY (m-k) (s-d),∑ idx:AAY m s,
      YS (v b*uhA (C x) y WZ b.1 idx)*udE idx.1:=by
    trans ∑ idx:AAY m s,∑ b:AAY (m-k) (s-d),
      YS (v b*uhA (C x) y WZ b.1 idx)*udE idx.1
    .apply Finset.sum_congr rfl;intro idx _;unfold YS;simp only[map_sum,Finset.sum_mul]
    .exact Finset.sum_comm
   rw[h2a,h2b,<-Finset.sum_sub_distrib (G:=AHu (Polynomial K))]
   apply Finset.sum_congr rfl;intro b _
   have hms:∀ a b' c:AHu (Polynomial K),a*(b' -c)=a*b' -a*c:=fun a b' c=>
    eq_sub_of_add_eq (G:=AHu (Polynomial K)) (by rw[<-mul_add,sub_add_cancel (G:=AHu (Polynomial K))])
   rw[hms]
   refine congrArg₂ (· -·) (by rw[<-mul_assoc,mul_comm _ (YS (v b)),mul_assoc]) ?_
   refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
   unfold YS;simp only[map_mul,mul_assoc]
  rw[Ahi];apply upx;intro b _
  have hb:=((ujg (m-k) (s-d) _ _ _ _).mp b.2).1
  simpa using ulc (unY _)
   (GAz (by omega) hd (C x) y WZ b.1 hb)
 have EYQ:(∑ idx:AAY m s,YS (∑ e:UK wY W s,
   g e*ugP m s (C x) y e.1 idx)*udE idx.1)=
   ∑ idx:AAY m s,YS (∑ b:AAY (m-k) (s-d),
    v b*uhA (C x) y WZ b.1 idx)*udE idx.1:=by
  apply Finset.sum_congr rfl;intro idx _;rw[sub_eq_zero.mp (FFb idx)]
 have AZ0:=uxQ h1 h2
 rwa [EYQ,sub_sub_sub_cancel_right] at AZ0
theorem SQl {A:Type*} [CommRing A] [IsDomain A] {F:AHu A}
  {m k s d:ℕ} (v:AAY (m-k) (s-d)→A)
  (hF:AHM F k) (Ilq:∃ i j,i+j=k/\AVm F i j≠0)
  (BCl:AHM (F*(∑ j:AAY (m-k) (s-d),YS (v j)*udE j.1)) m):
  ∀ j,v j=0:=by
 by_cases hk:k<m
 .apply u4l (m-k) (s-d) v
  by_contra hn
  have KG:=G3S hF Ilq hn
  rw[Nat.add_sub_cancel' hk.le] at KG
  exact KG BCl
 .intro j
  have hm:m-k=0:=by omega
  have h:=((ujg (m-k) (s-d) _ _ _ _).mp j.2).2.1
  omega
end ProximityPrize.SubmissionBinaryLower.uAYL
end
section
namespace ProximityPrize.SubmissionBinaryLower.u3T
open Polynomial ubi ubw ucq ucK
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {Fld:Type*} [Field Fld]
theorem RpB (R:Wa (RatFunc Fld)):
  ∃ d:Polynomial Fld,∃ H:Wa (Polynomial Fld),d≠0/\
   cC (algebraMap (Polynomial Fld) (RatFunc Fld) d)*R=AZy H:=by
 classical
 let alg:Polynomial Fld→+*RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have DPQ:Function.Injective alg:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have K6:∀ R:Wa (RatFunc Fld),
   ∃ (d:Polynomial Fld) (R':Wa (Polynomial Fld)),d≠0/\cC (alg d)*R=AZy R':=by
  intro R
  let coords:Finset (ℕ × ℕ × ℕ):=
   R.support.biUnion fun k=>(R.coeff k).support.biUnion fun j=>
    ((R.coeff k).coeff j).support.image fun i=>(k,j,i)
  have FKX:∀ c:ℕ × ℕ × ℕ,∃ (n d:Polynomial Fld),d≠0/\
    alg d*(((R.coeff c.1).coeff c.2.1).coeff c.2.2)=alg n:=fun c=>by
   obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial Fld)) (((R.coeff c.1).coeff c.2.1).coeff c.2.2)
   exact ⟨n,d,nonZeroDivisors.ne_zero d.2,by simpa [mul_comm] using hd⟩
  choose nC dC hdC_ne hndC using FKX
  let d:Polynomial Fld:=∏ c∈coords,dC c
  have GcG:d≠0:=Finset.prod_ne_zero_iff.mpr fun c _=>hdC_ne c
  have Drr:∀ k j i,∃ p:Polynomial Fld,alg d*(((R.coeff k).coeff j).coeff i)=alg p:=by
   intro k j i
   by_cases hnz:((R.coeff k).coeff j).coeff i=0
   .exact ⟨0,by simp[hnz]⟩
   .have AEr:(k,j,i)∈coords:=by
     simp only[coords,Finset.mem_biUnion,Finset.mem_image,Polynomial.mem_support_iff,Prod.mk.injEq]
     exact ⟨k,fun h=>hnz (by simp[h]),j,fun h=>hnz (by simp[h]),i,hnz,rfl,rfl,rfl⟩
    refine ⟨(∏ c∈coords.erase (k,j,i),dC c)*nC (k,j,i),?_⟩
    have D20:d=(∏ c∈coords.erase (k,j,i),dC c)*dC (k,j,i):=
     (Finset.mul_prod_erase coords dC AEr).symm.trans (mul_comm _ _)
    rw[D20,map_mul,map_mul,mul_assoc,hndC (k,j,i)]
  choose pC hpC using Drr
  let R':Wa (Polynomial Fld):=
   ∑ k∈R.support,Polynomial.monomial k (∑ j∈(R.coeff k).support,
    Polynomial.monomial j (∑ i∈((R.coeff k).coeff j).support,Polynomial.monomial i (pC k j i)))
  refine ⟨d,R',GcG,?_⟩
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have hL:(((cC (alg d)*R).coeff k).coeff j).coeff i=alg d*(((R.coeff k).coeff j).coeff i):=by
   unfold cC;simp[Polynomial.coeff_C_mul]
  rw[hL,hpC k j i]
  have hR:(((AZy R').coeff k).coeff j).coeff i=alg (((R'.coeff k).coeff j).coeff i):=by
   dsimp only[alg];simp[AZy,CLw]
  rw[hR];congr 1
  dsimp only[R'];rw[udi]
  by_cases hk:k∈R.support
  .rw[Finset.sum_eq_single k]
   .rw[Polynomial.coeff_monomial_same,udi]
    by_cases hj:j∈(R.coeff k).support
    .rw[Finset.sum_eq_single j]
     .rw[Polynomial.coeff_monomial_same,udi]
      by_cases hi:i∈((R.coeff k).coeff j).support
      .rw[Finset.sum_eq_single i]
       .rw[Polynomial.coeff_monomial_same]
       .intro i' _ UA;simp[Polynomial.coeff_monomial,UA]
       .intro h;exact absurd hi h
      .rw[Finset.sum_eq_zero]
       .apply DPQ;rw[<-hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hi),mul_zero]
       .intro i' hi';simp[Polynomial.coeff_monomial,show i'≠i from fun h=>hi (h ▸ hi')]
     .intro j' _ UA;simp[Polynomial.coeff_monomial,UA]
     .intro h;exact absurd hj h
    .rw[Finset.sum_eq_zero]
     .rw[Polynomial.coeff_zero];apply DPQ
      rw[<-hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hj),Polynomial.coeff_zero,mul_zero]
     .intro j' hj';simp[Polynomial.coeff_monomial,show j'≠j from fun h=>hj (h ▸ hj')]
   .intro k' _ UA;simp[Polynomial.coeff_monomial,UA]
   .intro h;exact absurd hk h
  .rw[Finset.sum_eq_zero]
   .rw[Polynomial.coeff_zero,Polynomial.coeff_zero];apply DPQ
    rw[<-hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hk),Polynomial.coeff_zero,Polynomial.coeff_zero,mul_zero]
   .intro k' hk';simp[Polynomial.coeff_monomial,show k'≠k from fun h=>hk (h ▸ hk')]
 exact K6 R
theorem M6j {F G:Wa (Polynomial Fld)} (ADE:Irreducible F)
  (hR:0<F.natDegree) (hdiv:AZy F∣AZy G):F∣G:=by
 obtain ⟨C,hC⟩:=hdiv
 obtain ⟨d,H,hd,h⟩:=RpB C
 have Clf:AZy (cC d)=cC (algebraMap (Polynomial Fld) (RatFunc Fld) d):=by
  unfold AZy CLw cC;simp[Polynomial.map_C]
 have he:cC d*G=F*H:=by
  apply SN8
  rw[map_mul,map_mul,Clf,hC,<-h];ring
 have hp:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp ADE
 have no:¬F∣cC d:=by
  intro hh
  have hn:(cC d:Wa (Polynomial Fld))≠0:=by
   unfold cC;exact C_ne_zero.mpr (C_ne_zero.mpr (C_ne_zero.mpr hd))
  have hl:=natDegree_le_of_dvd hh hn
  simp[cC] at hl
  omega
 exact (hp.dvd_or_dvd (show F∣cC d*G from ⟨H,he⟩)).resolve_left no
theorem JjN {F G:Wa (Polynomial Fld)} (ADE:Irreducible F)
  (hR:0<F.natDegree) (hn:G≠0) (dF:ADM F=0) (dG:ADM G=0)
  (q T w W s:ℕ) (hs:G.natDegree<=s) (hw:AAE w G<=W) (hm:UT q G<=T)
  (hdiv:AZy F∣AZy G):
  ∃ H,G=F*H/\ADM H=0/\H.natDegree<=s-F.natDegree/\
   AAE w H<=W-AAE w F/\UT q H<=T-UT q F:=by
 obtain ⟨H,rfl⟩:=M6j ADE hR hdiv
 have hH:H≠0:=right_ne_zero_of_mul hn
 rw[urS,dF,zero_mul,zero_add] at dG
 rw[natDegree_mul ADE.ne_zero hH] at hs
 rw[CCt w ADE.ne_zero hH] at hw
 exact ⟨H,rfl,(mul_eq_zero.mp dG).resolve_left ADE.ne_zero,by omega,by omega,
  RpT q T ADE.ne_zero hH hm⟩
end ProximityPrize.SubmissionBinaryLower.u3T
end
namespace ProximityPrize.SubmissionBinaryLower.uck
open Polynomial ubi ubw ucK u3T
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K]
abbrev DPX {ι:Type*} (width:ι->ℕ):=Σ i,Fin (width i)
noncomputable def decode {ι:Type*} (width:ι->ℕ) (u:DPX width->K) (i:ι):K[X]:=
 ((degreeLTEquiv K (width i)).symm (fun j=>u ⟨i,j⟩)).val
theorem F9e {ι:Type*} (width:ι->ℕ) (u:DPX width->K) (i:ι) (j:Fin (width i)):
  (decode width u i).coeff j=u ⟨i,j⟩:=by
 exact congrFun ((degreeLTEquiv K (width i)).apply_symm_apply (fun j=>u ⟨i,j⟩)) j
theorem HSw {ι:Type*} (width:ι->ℕ) (a b:DPX width->K) (i:ι):
  decode width (a+b) i=decode width a i+decode width b i:=by
 unfold decode
 let fa:Fin (width i)->K:=fun j=>a ⟨i,j⟩
 let fb:Fin (width i)->K:=fun j=>b ⟨i,j⟩
 change ((degreeLTEquiv K (width i)).symm (fa+fb)).val=_
 rw[map_add];rfl
theorem IBE {ι:Type*} (width:ι->ℕ) (t:K) (a:DPX width->K) (i:ι):
  decode width (t • a) i=C t*decode width a i:=by
 unfold decode
 let fa:Fin (width i)->K:=fun j=>a ⟨i,j⟩
 change ((degreeLTEquiv K (width i)).symm (t • fa)).val=_
 rw[map_smul];exact Polynomial.smul_eq_C_mul _
theorem Rst {ι:Type*} (width:ι->ℕ) (f:ι->K[X])
  (h:∀ i,(f i).degree<(width i:WithBot ℕ)) (i:ι):
  decode width (fun j=>(f j.1).coeff j.2.val) i=f i:=by
 let p:degreeLT K (width i):=⟨f i,mem_degreeLT.mpr (h i)⟩
 exact congrArg Subtype.val ((degreeLTEquiv K (width i)).symm_apply_apply p)
def ABY (e:ℕ × ℕ × ℕ × ℕ):=2*e.2.2.1+e.2.1+e.1
def width {wY W s:ℕ} (q T:ℕ) (e:UK wY W s):=T+1-q*ABY e.1
noncomputable def source {wY W s:ℕ} (q T:ℕ) (u:DPX (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  Wa (Polynomial K):=
 ∑ e:UK wY W s,cC (decode (width q T) u e)*ucS e.1
theorem u0F {ι:Type*} (weight:ι->ℕ) (T:ℕ)
  (u:DPX (fun i=>T+1-weight i)->K) (i:ι)
  (hn:decode (fun i=>T+1-weight i) u i≠0):
  (decode (fun i=>T+1-weight i) u i).natDegree+weight i<=T:=by
 let w (j:ι):=T+1-weight j
 have h:(decode w u i).degree<(w i:WithBot ℕ):=
  mem_degreeLT.mp ((degreeLTEquiv K (w i)).symm (fun j=>u ⟨i,j⟩)).property
 rw[degree_eq_natDegree hn] at h
 have hh:=WithBot.coe_lt_coe.mp h
 dsimp[w] at hh;omega
noncomputable def coord {wY W s:ℕ} (p:Wa (Polynomial K)) (e:UK wY W s):K[X]:=
  (((p.coeff e.1.1).coeff (2*e.1.2.2.1+e.1.2.1)).coeff (2*e.1.2.2.2))
theorem EGl {wY W s:ℕ} (hw:0<wY) (f:UK wY W s->K[X]) (e:UK wY W s):
  coord (∑ a:UK wY W s,cC (f a)*ucS a.1) e=f e:=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have hr:=((uew wY W s hw k r b a).mp he).1
 unfold coord
 rcases (show r=0\/r=1 by omega) with rfl|rfl
 .simpa only [Nat.add_zero] using (show (((∑ e:UK wY W s,cC (f e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a)=f ⟨(k,0,b,a),he⟩ by
   rw[uha hw];simp[he])
 .rw[uha hw]
  have h1:(2*b+1)%2=1:=by omega
  have h2:(2*a)%2=0:=by omega
  have h3:(2*b+1)/2=b:=by omega
  have h4:2*a/2=a:=by omega
  simp[h1,h2,h3,h4,he]
theorem FEP {wY W s q T:ℕ} (a b:DPX (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  source q T (a+b)=source q T a+source q T b:=by
 simp only[source,HSw,cC,map_add,add_mul,Finset.sum_add_distrib]
theorem GAj {wY W s q T:ℕ} (t:K)
  (a:DPX (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  source q T (t • a)=cC (C t)*source q T a:=by
 simp only[source,IBE,cC,map_mul,mul_assoc,Finset.mul_sum]
theorem unI [CharP K 2] {wY W s q T:ℕ} (hw:0<wY)
  (a:DPX (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  ADM (source q T a)=0/\(source q T a).natDegree<=s/\AAE wY (source q T a)<=W/\
  UT q (source q T a)<=T:=by
 have h1:ADM (source q T a)=0/\(source q T a).natDegree<=s/\AAE wY (source q T a)<=W:=by
  apply (upr hw _).mpr
  refine ⟨decode (width q T) a,rfl,?_⟩
  intro f hf;funext i
  have he:=congrArg (fun t=>coord t i) hf
  simpa only [source,EGl hw] using he.symm
 refine ⟨h1.1,h1.2.1,h1.2.2,?_⟩
 apply DEC hw
 intro e hn
 exact u0F (fun v:UK wY W s=>q*ABY v.1) T a e hn
theorem IDu [CharP K 2] {wY W s q T:ℕ} (hw:0<wY) (p:Wa (Polynomial K))
  (hf:ADM p=0) (hs:p.natDegree<=s) (hW:AAE wY p<=W) (hm:UT q p<=T):
  ∃ u:DPX (width (wY:=wY) (W:=W) (s:=s) q T)->K,source q T u=p:=by
 obtain ⟨f,he,_⟩:=(upr hw p).mp ⟨hf,hs,hW⟩
 have hfc:=IBB hw f (he ▸ hm)
 have AOH (i:UK wY W s):(f i).degree<(width q T i:WithBot ℕ):=by
  by_cases hz:f i=0
  .simp[hz]
  .rw[degree_eq_natDegree hz]
   have hi:=hfc i hz
   have bound:(f i).natDegree<width q T i:=by unfold width ABY;omega
   exact_mod_cast bound
 refine ⟨fun i=>(f i.1).coeff i.2.val,?_⟩
 unfold source
 simp_rw[Rst (width q T) f AOH]
 exact he.symm
