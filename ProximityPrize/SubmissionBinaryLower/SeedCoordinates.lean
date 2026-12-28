import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ucK
open Polynomial ubi ubw
variable {K:Type*} [Field K]
local notation "CP" => Jf9 (Polynomial K)
noncomputable def jE9 (q:ℕ):Jas (Polynomial K):=
 C (C ((Polynomial.X:Polynomial K)^q))
noncomputable def tilt (q:ℕ) (f:CP):CP:=
 f.comp (C (jE9 q)*Polynomial.X)
noncomputable def mixed (q:ℕ) (f:CP):ℕ:=wYZ q (tilt q f)
theorem coeff_tilt (q:ℕ) (f:CP) (k j i:ℕ):
  ((((tilt q f).coeff k).coeff j).coeff i) =
   (((f.coeff k).coeff j).coeff i)*(Polynomial.X:Polynomial K)^(q*k):=by
 unfold tilt jE9
 rw[comp_C_mul_X_coeff,← C_pow,← C_pow,coeff_mul_C,coeff_mul_C,←pow_mul]
theorem jEj (q:ℕ) {f:CP} (hf:f≠0):tilt q f≠0:=by
 have hs:jE9 (K:=K) q≠0:=by
  unfold jE9;exact C_ne_zero.mpr (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))
 intro h
 apply hf
 exact (Polynomial.comp_C_mul_X_eq_zero_iff (p:=f) (mem_nonZeroDivisors_of_ne_zero hs)).mp h
theorem mixed_mul (q:ℕ) {f g:CP} (hf:f≠0) (hg:g≠0):
  mixed q (f*g)=mixed q f+mixed q g:=by
 unfold mixed tilt
 rw[mul_comp]
 exact JXz q (jEj q hf) (jEj q hg)
theorem ujW (q bound:ℕ) (f:CP):
  mixed q f<=bound ↔
   ∀ k j i,((f.coeff k).coeff j).coeff i≠0 →
    (((f.coeff k).coeff j).coeff i).natDegree+q*(j+k)<=bound:=by
 unfold mixed
 rw[JR1]
 constructor
 ·intro h k j i hn
  have hc:(((tilt q f).coeff k).coeff j).coeff i≠0:=by
   rw[coeff_tilt];exact mul_ne_zero hn (pow_ne_zero _ X_ne_zero)
  specialize h k j i hc
  rw[coeff_tilt,natDegree_mul hn (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at h
  simpa only [Nat.mul_add,Nat.add_assoc,Nat.add_comm (q*j) (q*k)] using h
 ·intro h k j i hn
  rw[coeff_tilt] at hn ⊢
  have hc:=left_ne_zero_of_mul hn
  specialize h k j i hc
  rw[natDegree_mul hc (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
  simpa only [Nat.mul_add,Nat.add_assoc,Nat.add_comm (q*j) (q*k)] using h
theorem kGX (q:ℕ) (f:CP):
  mixed q f<=wYZ q f+q*f.natDegree:=by
 rw[ujW]
 intro k j i hn
 have a7:f.coeff k≠0:=by intro h;simp[h] at hn
 have hk:=le_natDegree_of_ne_zero a7
 have hseed:=(JR1 q _ f).mp le_rfl k j i hn
 rw[Nat.mul_add]
 have hkr:=Nat.mul_le_mul_left q hk
 omega
theorem u8I (q:ℕ) (f:CP) (hd:(f.coeff 1).natDegree=4):
  5*q<=mixed q f:=by
 have ha:f.coeff 1≠0:=by intro he;simp[he] at hd
 have hc:(f.coeff 1).coeff 4≠0:=by
  simpa only [←hd,coeff_natDegree] using leadingCoeff_ne_zero.mpr ha
 let a:=(f.coeff 1).coeff 4
 have hz:a.coeff a.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hc
 have h:=(ujW q _ f).mp le_rfl 1 4 a.natDegree hz
 omega
theorem jEk (q T:ℕ) {f g:CP} (hf:f≠0) (hg:g≠0)
  (h:mixed q (f*g)<=T):mixed q g<=T-mixed q f:=by
 rw[mixed_mul q hf hg] at h;omega
lemma kGY {F:Type*} [Field F] [CharP F 2] {wY W s dy D:ℕ} (a9:0<wY)
  (c:Jsx wY W s->Polynomial F)
  (hw:mixed dy (∑ e:Jsx wY W s,cC (c e)*ucS e.1)<=D):
  ∀ e:Jsx wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)<=D:=by
 intro ⟨⟨k,r,b,a⟩,he⟩ hne
 have hr:=((uew wY W s a9 k r b a).mp he).1
 rcases (show r=0\/r=1 by omega) with rfl|rfl
 ·have a7:(((∑ e:Jsx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a) =
    c ⟨(k,0,b,a),he⟩:=by
   rw[uha a9];simp[he]
  have a8:=(ujW dy D _).mp hw k (2*b) (2*a) (a7.symm ▸ hne)
  rw[a7] at a8;simpa using a8
 ·have a7:(((∑ e:Jsx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b+1)).coeff (2*a) =
    c ⟨(k,1,b,a),he⟩:=by
   rw[uha a9]
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simp[h1,h2,h3,h4,he]
  have a8:=(ujW dy D _).mp hw k (2*b+1) (2*a) (a7.symm ▸ hne)
  rw[a7] at a8;simpa using a8
lemma sum_bound {F:Type*} [Field F] [CharP F 2] {wY W s dy D:ℕ} (a8:0<wY)
  (c:Jsx wY W s->Polynomial F)
  (hc: ∀ e:Jsx wY W s,c e≠0->(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)<=D):
  mixed dy (∑ e:Jsx wY W s,cC (c e)*ucS e.1)<=D:=by
 rw[ujW]
 intro k j i hnz
 rw[uha a8] at hnz ⊢
 by_cases h00:j % 2=0/\i % 2=0
 ·simp only[h00,and_self,↓reduceIte] at hnz ⊢
  split_ifs at hnz ⊢ with hm1
  ·have a7:=hc ⟨(k,0,j/2,i/2),hm1⟩ hnz
   dsimp only at a7
   have hj:2*(j/2)+0=j:=by omega
   rw[hj] at a7;exact a7
  ·exact absurd rfl hnz
 ·simp only[h00,↓reduceIte] at hnz ⊢
  by_cases h10:j % 2=1/\i % 2=0
  ·simp only[h10,and_self,↓reduceIte] at hnz ⊢
   split_ifs at hnz ⊢ with hm2
   ·have a7:=hc ⟨(k,1,j/2,i/2),hm2⟩ hnz
    dsimp only at a7
    have hj:2*(j/2)+1=j:=by omega
    rw[hj] at a7;exact a7
   ·exact absurd rfl hnz
  ·simp only[h10,↓reduceIte] at hnz ⊢
   by_cases h01:j % 2=0/\i % 2=1/\0<k
   ·simp only[h01,and_self,↓reduceIte] at hnz ⊢
    split_ifs at hnz ⊢ with hm3
    ·have a7:=hc ⟨(k-1,1,j/2,i/2),hm3⟩ hnz
     dsimp only at a7
     have hj:2*(j/2)+1+(k-1)=j+k:=by omega
     rw[hj] at a7;exact a7
    ·exact absurd rfl hnz
   ·simp only[h01,↓reduceIte] at hnz;exact absurd rfl hnz
end ProximityPrize.SubmissionBinaryLower.ucK
section
namespace ProximityPrize.SubmissionBinaryLower.ukq
open Polynomial ubi ubw
open scoped BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
def localWeight (e:ℕ × ℕ × ℕ × ℕ):ℕ:=e.1+e.2.1+2*e.2.2.2
theorem kHb (m s q j a b:ℕ) (idx:Jsr m s)
  (hn:ufB m s q j a b idx≠0):
  localWeight idx.1=q+j+2*b:=by
 induction a generalizing q j b with
 | zero=>
  simp only[ufB] at hn
  split at hn
  ·rename_i h;rw[h];rfl
  ·contradiction
 | succ a ih=>
  simp only[ufB] at hn
  split at hn
  ·contradiction
  ·split at hn
   ·dsimp only at hn
    split at hn
    ·rename_i h;rw[h];rfl
    ·contradiction
   ·dsimp only at hn
    by_cases h:ufB m s q (j-2) a (b+1) idx=0
    ·rw[h,zero_add] at hn
     have:=ih _ _ _ hn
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
def Fits (p:K[X]) (out cap:ℕ):Prop:=p≠0->p.natDegree+out<=cap
private theorem fits_add {p r:K[X]} {out cap:ℕ} (hp:Fits p out cap)
  (hr:Fits r out cap):Fits (p+r) out cap:=by
 intro hn
 by_cases h:p=0
 ·subst p;simpa using hr (by simpa using hn)
 by_cases h':r=0
 ·subst r;simpa using hp h
 have a:=hp h;have b:=hr h';have:=natDegree_add_le p r;omega
private theorem fits_sum {ι:Type*} (s:Finset ι) (f:ι->K[X]) {o c:ℕ}
  (h: ∀ i∈s,Fits (f i) o c):Fits (∑ i∈s,f i) o c:=by
 classical
 induction s using Finset.induction_on with
 | empty=> simp[Fits]
 | insert a s ha ih=>
  rw[Finset.sum_insert ha]
  exact fits_add (h a (Finset.mem_insert_self _ _))
   (ih (fun i hi=> h i (Finset.mem_insert_of_mem hi)))
private theorem fits_comp {p r:K[X]} {h k o c:ℕ} (hp:Fits p h k)
  (hr:Fits r o (h+c)):Fits (p*r) o (k+c):=by
 intro hn
 have a:=hp (left_ne_zero_of_mul hn);have b:=hr (right_ne_zero_of_mul hn)
 have:=natDegree_mul_le (p:=p) (q:=r);omega
private theorem fits_shift {p r:K[X]} {o c a:ℕ} (hp:p.natDegree<=a)
  (hr:Fits r o c):Fits (p*r) o (a+c):=by
 apply fits_comp (h:=0) (k:=a)
 ·simpa [Fits] using (fun _:p≠0=> hp)
 ·simpa using hr
private theorem fits_mono {p:K[X]} {o c d:ℕ} (h:Fits p o c) (a7:c<=d):
 Fits p o d:=fun hn=> (h hn).trans a7
private theorem reduced (m s q j a b dy:ℕ) (idx:Jsr m s):
  Fits ((ufB m s q j a b idx:ℕ):K[X])
   (dy*localWeight idx.1) (dy*(q+j+2*b)):=by
 intro hn
 have hr:ufB m s q j a b idx≠0:=by intro h;simp[h] at hn
 simp[kHb m s q j a b idx hr]
private theorem tail (m s q j a b dy r:ℕ) (idx:Jsr m s)
  (x:K) (y:K[X]) (hy:y.natDegree<=dy) (hr:r<2):
  Fits (if r=0 then ((ufB m s q j a b idx:ℕ):K[X])
     else y*((ufB m s q j a b idx:ℕ):K[X]) +
      C x*((ufB m s q (j+1) a b idx:ℕ):K[X]) +
      ((ufB m s (q+1) j a b idx:ℕ):K[X]))
   (dy*localWeight idx.1) (dy*(q+j+2*b+r)):=by
 rcases (show r=0\/r=1 by omega) with rfl|rfl
 ·simpa using reduced m s q j a b dy idx
 ·simp only[one_ne_zero,↓reduceIte]
  apply fits_add
  ·apply fits_add
   ·convert fits_shift hy (reduced m s q j a b dy idx) using 1;ring
   ·have h:=fits_shift (p:=C x) (a:=0) (by simp) (reduced m s q (j+1) a b dy idx)
    convert h using 1;ring
  ·convert reduced (K:=K) m s (q+1) j a b dy idx using 1;ring
private theorem entry (m s dy k r b a u j v c:ℕ) (idx:Jsr m s)
  (x:K) (y:K[X]) (hy:y.natDegree<=dy) (hr:r<2):
  Fits (∑ i∈Finset.range (a+1),∑ h∈Finset.range (b+1),
   (Nat.choose a i:K[X])*(C x^2)^(a-i) *
    ((Nat.choose b h:K[X])*(y^2)^(b-h)) *
    (if r=0 then ((ufB m s u (k+j) (i+v) (h+c) idx:ℕ):K[X])
     else y*((ufB m s u (k+j) (i+v) (h+c) idx:ℕ):K[X]) +
      C x*((ufB m s u (k+1+j) (i+v) (h+c) idx:ℕ):K[X]) +
      ((ufB m s (u+1) (k+j) (i+v) (h+c) idx:ℕ):K[X])))
    (dy*localWeight idx.1) (dy*(2*b+r+k)+dy*(u+j+2*c)):=by
 apply fits_sum;intro i _
 apply fits_sum;intro h hh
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
 have a7:(((Nat.choose a i:K[X])*(C x^2)^(a-i))*
   ((Nat.choose b h:K[X])*(y^2)^(b-h))).natDegree<=2*(b-h)*dy:=
  natDegree_mul_le.trans (by omega)
 rw[show k+1+j=k+j+1 by omega]
 apply fits_mono (fits_shift a7 (tail m s u (k+j) (i+v) (h+c) dy r idx x y hy hr))
 have hb':b-h+h=b:=Nat.sub_add_cancel hb
 nlinarith only[congrArg (fun t:ℕ=> 2*t*dy) hb']
theorem jEl [CharP K 2] {wY W d m s dy H:ℕ}
  (hw:0< wY) (x:K) (y:K[X]) (hy:y.natDegree<=dy)
  (f:Jsx wY W d->K[X])
  (hf:ucK.mixed dy (∑ e:Jsx wY W d,cC (f e)*ucS e.1)<=H)
  (β:ℕ × ℕ × ℕ × ℕ) (idx:Jsr m s):
  Fits (uhA (C x) y f β idx) (dy*localWeight idx.1) (H+dy*localWeight β):=by
 rcases β with ⟨u,j,v,c⟩
 unfold uhA
 apply fits_sum;intro e _
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have hr:=((uew wY W d hw k r b a).mp he).1
 apply fits_comp (h:=dy*(2*b+r+k)) (k:=H)
 ·exact ucK.kGY hw f hf _
 ·exact entry m s dy k r b a u j v c idx x y hy hr
theorem jEs {wY W s m dy:ℕ} (hw:0< wY) (x:K) (y:K[X])
  (hy:y.natDegree<=dy) (e:Jsx wY W s) (idx:Jsr m s):
  Fits (ugP m s (C x) y e.1 idx) (dy*localWeight idx.1)
   (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)):=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have hr:=((uew wY W s hw k r b a).mp he).1
 simpa only [ugP,zero_add,add_zero,mul_zero] using
  entry m s dy k r b a 0 0 0 0 idx x y hy hr
theorem kHe [CharP K 2] {wY W WF d m s k dy H T:ℕ}
  (hw:0< wY) (x:K) (y:K[X]) (hy:y.natDegree<=dy) (ht:H<=T)
  (f:Jsx wY WF d->K[X]) (g:Jsx wY W s->K[X])
  (v:Jsr (m-k) (s-d)->K[X])
  (hf:ucK.mixed dy (∑ e:Jsx wY WF d,cC (f e)*ucS e.1)<=H)
  (hg: ∀ e:Jsx wY W s,Fits (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)
  (hv: ∀ i,Fits (v i) (dy*localWeight i.1) (T-H)) (idx:Jsr m s):
  Fits ((∑ e:Jsx wY W s,g e*ugP m s (C x) y e.1 idx) -
    (∑ i:Jsr (m-k) (s-d),v i*uhA (C x) y f i.1 idx))
   (dy*localWeight idx.1) T:=by
 classical
 have a:Fits (∑ e:Jsx wY W s,g e*ugP m s (C x) y e.1 idx) (dy*localWeight idx.1) T:=by
  apply fits_sum;intro e _
  exact (by simpa using fits_comp (c:=0) (hg e) (by simpa using jEs hw x y hy e idx))
 have b:Fits (∑ i:Jsr (m-k) (s-d),v i*uhA (C x) y f i.1 idx) (dy*localWeight idx.1) T:=by
  apply fits_sum;intro i _
  have hp:=jEl hw x y hy f hf i.1 idx
  have hc:=fits_comp (c:=H) (hv i) (by simpa only [Nat.add_comm H] using hp)
  simpa only [Nat.sub_add_cancel ht] using hc
 have bn:Fits (-(∑ i:Jsr (m-k) (s-d),v i*uhA (C x) y f i.1 idx)) (dy*localWeight idx.1) T:=by
  simpa [Fits] using b
 simpa only [sub_eq_add_neg] using fits_add a bn
end ProximityPrize.SubmissionBinaryLower.urm
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAYL
open Polynomial ubi ubw ukq urm
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type*} [Field K] [CharP K 2]
theorem kHh {wY W W_F d m s k dy H T:ℕ}
  (ak:0< wY) (hd:d<=s) (x:K) (y:K[X]) (hy:y.natDegree<=dy) (ht:H<=T)
  (f_coord:Jsx wY W_F d->K[X]) (g:Jsx wY W s->K[X])
  (v:Jsr (m-k) (s-d)->K[X])
  (hf:ucK.mixed dy (∑ e:Jsx wY W_F d,cC (f_coord e)*ucS e.1)<=H)
  (hg: ∀ e:Jsx wY W s,Fits (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)
  (hv: ∀ i,Fits (v i) (dy*localWeight i.1) (T-H))
  (tested: ∀ idx:Jsr m s,∀ n,n+dy*localWeight idx.1<=T →
    ((∑ e:Jsx wY W s,g e*ugP m s (C x) y e.1 idx) -
     ∑ j:Jsr (m-k) (s-d),v j*uhA (C x) y f_coord j.1 idx).coeff n=0):
  JsG ((∑ e:Jsx wY W s,JQF (g e)*udF (C x) y e.1) -
    (∑ e:Jsx wY W_F d,JQF (f_coord e)*udF (C x) y e.1) *
    (∑ j:Jsr (m-k) (s-d),JQF (v j)*udE j.1)) m:=by
 classical
 have hNF_zero (idx:Jsr m s):
   (∑ e:Jsx wY W s,g e*ugP m s (C x) y e.1 idx) -
    (∑ j:Jsr (m-k) (s-d),v j*uhA (C x) y f_coord j.1 idx)=0:=by
  by_contra hn
  have cap:=kHe ak x y hy ht f_coord g v hf hg hv idx hn
  have hz:=tested idx _ cap
  rw[coeff_natDegree] at hz
  exact (leadingCoeff_ne_zero.mpr hn) hz
 have h1:JsG ((∑ e:Jsx wY W s,JQF (g e)*udF (C x) y e.1) -
   ∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,g e*ugP m s (C x) y e.1 idx) *
    udE idx.1) m:=by
  have a7:(∑ e:Jsx wY W s,JQF (g e)*udF (C x) y e.1) -
    ∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,g e*ugP m s (C x) y e.1 idx) *
     udE idx.1 =
    ∑ e:Jsx wY W s,JQF (g e) *
     (udF (C x) y e.1 -
      ∑ idx:Jsr m s,JQF (ugP m s (C x) y e.1 idx)*udE idx.1):=by
   simp_rw[JQF,map_sum,Finset.sum_mul]
   rw[Finset.sum_comm,← Finset.sum_sub_distrib (G:=JsD (Polynomial K))]
   apply Finset.sum_congr rfl;intro e _
   have ai: ∀ a b c:JsD (Polynomial K),a*(b-c)=a*b-a*c:=fun a b c=>
    eq_sub_of_add_eq (G:=JsD (Polynomial K)) (by rw[← mul_add,sub_add_cancel (G:=JsD (Polynomial K))])
   rw[ai];congr 1
   refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul,mul_assoc]
  rw[a7];apply upx;intro e _
  have a9:=(uew wY W s (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  simpa using ulc (unY _)
   (u1I m s (C x) y e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 a9.1 a9.2.1)
 have h2:JsG ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C x) y e1.1) *
   (∑ b:Jsr (m-k) (s-d),JQF (v b)*udE b.1) -
   ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k) (s-d),
    v b*uhA (C x) y f_coord b.1 idx)*udE idx.1) m:=by
  have a7:(∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C x) y e1.1) *
    (∑ b:Jsr (m-k) (s-d),JQF (v b)*udE b.1) -
    ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k) (s-d),
     v b*uhA (C x) y f_coord b.1 idx)*udE idx.1 =
    ∑ b:Jsr (m-k) (s-d),JQF (v b) *
     ((∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C x) y e1.1)*udE b.1 -
      ∑ idx:Jsr m s,JQF (uhA (C x) y f_coord b.1 idx)*udE idx.1):=by
   have al:(∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C x) y e1.1) *
     (∑ b:Jsr (m-k) (s-d),JQF (v b)*udE b.1) =
     ∑ b:Jsr (m-k) (s-d),
      (∑ e1:Jsx wY W_F d,JQF (f_coord e1)*udF (C x) y e1.1) *
      (JQF (v b)*udE b.1):=Finset.mul_sum _ _ _
   have aj:(∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k) (s-d),
      v b*uhA (C x) y f_coord b.1 idx)*udE idx.1) =
     ∑ b:Jsr (m-k) (s-d),∑ idx:Jsr m s,
      JQF (v b*uhA (C x) y f_coord b.1 idx)*udE idx.1:=by
    trans ∑ idx:Jsr m s,∑ b:Jsr (m-k) (s-d),
      JQF (v b*uhA (C x) y f_coord b.1 idx)*udE idx.1
    ·apply Finset.sum_congr rfl;intro idx _;unfold JQF;simp only[map_sum,Finset.sum_mul]
    ·exact Finset.sum_comm
   rw[al,aj,← Finset.sum_sub_distrib (G:=JsD (Polynomial K))]
   apply Finset.sum_congr rfl;intro b _
   have ai: ∀ a b' c:JsD (Polynomial K),a*(b' - c)=a*b' - a*c:=fun a b' c=>
    eq_sub_of_add_eq (G:=JsD (Polynomial K)) (by rw[← mul_add,sub_add_cancel (G:=JsD (Polynomial K))])
   rw[ai]
   refine congrArg₂ (· - ·) (by rw[← mul_assoc,mul_comm _ (JQF (v b)),mul_assoc]) ?_
   refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
   unfold JQF;simp only[map_mul,mul_assoc]
  rw[a7];apply upx;intro b _
  have hb:=((ujg (m-k) (s-d) _ _ _ _).mp b.2).1
  simpa using ulc (unY _)
   (JXS (by omega) hd (C x) y f_coord b.1 hb)
 have a8:(∑ idx:Jsr m s,JQF (∑ e:Jsx wY W s,
   g e*ugP m s (C x) y e.1 idx)*udE idx.1) =
   ∑ idx:Jsr m s,JQF (∑ b:Jsr (m-k) (s-d),
    v b*uhA (C x) y f_coord b.1 idx)*udE idx.1:=by
  apply Finset.sum_congr rfl;intro idx _;rw[sub_eq_zero.mp (hNF_zero idx)]
 have ab:=uxQ h1 h2
 rwa [a8,sub_sub_sub_cancel_right] at ab
theorem kHi {A:Type*} [CommRing A] [IsDomain A] {F:JsD A}
  {m k s d:ℕ} (v:Jsr (m-k) (s-d)->A)
  (hF:JsG F k) (a7: ∃ i j,i+j=k/\JQK F i j≠0)
  (a8:JsG (F*(∑ j:Jsr (m-k) (s-d),JQF (v j)*udE j.1)) m):
  ∀ j,v j=0:=by
 by_cases hk:k< m
 ·apply u4l (m-k) (s-d) v
  by_contra hn
  have bad:=JXX hF a7 hn
  rw[Nat.add_sub_cancel' hk.le] at bad
  exact bad a8
 ·intro j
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
theorem jEt (R:Jf9 (RatFunc Fld)):
  ∃ d:Polynomial Fld,∃ H:Jf9 (Polynomial Fld),d≠0/\
   cC (algebraMap (Polynomial Fld) (RatFunc Fld) d)*R=kd2 H:=by
 classical
 let alg:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have a7:Function.Injective alg:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have clearAll: ∀ R:Jf9 (RatFunc Fld),
   ∃ (d:Polynomial Fld) (R':Jf9 (Polynomial Fld)),d≠0/\cC (alg d)*R=kd2 R':=by
  intro R
  let coords:Finset (ℕ × ℕ × ℕ):=
   R.support.biUnion fun k=> (R.coeff k).support.biUnion fun j=>
    ((R.coeff k).coeff j).support.image fun i=> (k,j,i)
  have a8: ∀ c:ℕ × ℕ × ℕ,∃ (n d:Polynomial Fld),d≠0/\
    alg d*(((R.coeff c.1).coeff c.2.1).coeff c.2.2)=alg n:=fun c=> by
   obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial Fld)) (((R.coeff c.1).coeff c.2.1).coeff c.2.2)
   exact ⟨n,d,nonZeroDivisors.ne_zero d.2,by simpa [mul_comm] using hd⟩
  choose nC dC hdC_ne hndC using a8
  let d:Polynomial Fld:= ∏ c∈coords,dC c
  have a9:d≠0:=Finset.prod_ne_zero_iff.mpr fun c _=> hdC_ne c
  have aj: ∀ k j i,∃ p:Polynomial Fld,alg d*(((R.coeff k).coeff j).coeff i)=alg p:=by
   intro k j i
   by_cases hnz:((R.coeff k).coeff j).coeff i=0
   ·exact ⟨0,by simp[hnz]⟩
   ·have ai:(k,j,i)∈coords:=by
     simp only[coords,Finset.mem_biUnion,Finset.mem_image,Polynomial.mem_support_iff,Prod.mk.injEq]
     exact ⟨k,fun h=> hnz (by simp[h]),j,fun h=> hnz (by simp[h]),i,hnz,rfl,rfl,rfl⟩
    refine ⟨(∏ c∈coords.erase (k,j,i),dC c)*nC (k,j,i),?_⟩
    have ab:d=(∏ c∈coords.erase (k,j,i),dC c)*dC (k,j,i):=
     (Finset.mul_prod_erase coords dC ai).symm.trans (mul_comm _ _)
    rw[ab,map_mul,map_mul,mul_assoc,hndC (k,j,i)]
  choose pC hpC using aj
  let R':Jf9 (Polynomial Fld):=
   ∑ k∈R.support,Polynomial.monomial k (∑ j∈(R.coeff k).support,
    Polynomial.monomial j (∑ i∈((R.coeff k).coeff j).support,Polynomial.monomial i (pC k j i)))
  refine ⟨d,R',a9,?_⟩
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have hL:(((cC (alg d)*R).coeff k).coeff j).coeff i=alg d*(((R.coeff k).coeff j).coeff i):=by
   unfold cC;simp[Polynomial.coeff_C_mul]
  rw[hL,hpC k j i]
  have hR:(((kd2 R').coeff k).coeff j).coeff i=alg (((R'.coeff k).coeff j).coeff i):=by
   dsimp only[alg];simp[kd2,kd3]
  rw[hR];congr 1
  dsimp only[R'];rw[udi]
  by_cases hk:k∈R.support
  ·rw[Finset.sum_eq_single k]
   ·rw[Polynomial.coeff_monomial_same,udi]
    by_cases hj:j∈(R.coeff k).support
    ·rw[Finset.sum_eq_single j]
     ·rw[Polynomial.coeff_monomial_same,udi]
      by_cases hi:i∈((R.coeff k).coeff j).support
      ·rw[Finset.sum_eq_single i]
       ·rw[Polynomial.coeff_monomial_same]
       ·intro i' _ hne;simp[Polynomial.coeff_monomial,hne]
       ·intro h;exact absurd hi h
      ·rw[Finset.sum_eq_zero]
       ·apply a7;rw[← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hi),mul_zero]
       ·intro i' hi';simp[Polynomial.coeff_monomial,show i'≠i from fun h=> hi (h ▸ hi')]
     ·intro j' _ hne;simp[Polynomial.coeff_monomial,hne]
     ·intro h;exact absurd hj h
    ·rw[Finset.sum_eq_zero]
     ·rw[Polynomial.coeff_zero];apply a7
      rw[← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hj),Polynomial.coeff_zero,mul_zero]
     ·intro j' hj';simp[Polynomial.coeff_monomial,show j'≠j from fun h=> hj (h ▸ hj')]
   ·intro k' _ hne;simp[Polynomial.coeff_monomial,hne]
   ·intro h;exact absurd hk h
  ·rw[Finset.sum_eq_zero]
   ·rw[Polynomial.coeff_zero,Polynomial.coeff_zero];apply a7
    rw[← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hk),Polynomial.coeff_zero,Polynomial.coeff_zero,mul_zero]
   ·intro k' hk';simp[Polynomial.coeff_monomial,show k'≠k from fun h=> hk (h ▸ hk')]
 exact clearAll R
theorem kHg {F G:Jf9 (Polynomial Fld)} (a8:Irreducible F)
  (hR:0< F.natDegree) (hdiv:kd2 F∣kd2 G):F∣G:=by
 obtain ⟨C,hC⟩:=hdiv
 obtain ⟨d,H,hd,h⟩:=jEt C
 have a7:kd2 (cC d)=cC (algebraMap (Polynomial Fld) (RatFunc Fld) d):=by
  unfold kd2 kd3 cC;simp[Polynomial.map_C]
 have he:cC d*G=F*H:=by
  apply kdh
  rw[map_mul,map_mul,a7,hC,←h];ring
 have hp:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp a8
 have no: ¬F∣cC d:=by
  intro hh
  have hn:(cC d:Jf9 (Polynomial Fld))≠0:=by
   unfold cC;exact C_ne_zero.mpr (C_ne_zero.mpr (C_ne_zero.mpr hd))
  have hl:=natDegree_le_of_dvd hh hn
  simp[cC] at hl
  omega
 exact (hp.dvd_or_dvd (show F∣cC d*G from ⟨H,he⟩)).resolve_left no
theorem kHc {F G:Jf9 (Polynomial Fld)} (a7:Irreducible F)
  (hR:0< F.natDegree) (hn:G≠0) (dF:JfU F=0) (dG:JfU G=0)
  (q T w W s:ℕ) (hs:G.natDegree<=s) (hw:wdeg w G<=W) (hm:mixed q G<=T)
  (hdiv:kd2 F∣kd2 G):
  ∃ H,G=F*H/\JfU H=0/\H.natDegree<=s-F.natDegree/\
   wdeg w H<=W-wdeg w F/\mixed q H<=T-mixed q F:=by
 obtain ⟨H,rfl⟩:=kHg a7 hR hdiv
 have hH:H≠0:=right_ne_zero_of_mul hn
 rw[urS,dF,zero_mul,zero_add] at dG
 rw[natDegree_mul a7.ne_zero hH] at hs
 rw[wdeg_mul w a7.ne_zero hH] at hw
 exact ⟨H,rfl,(mul_eq_zero.mp dG).resolve_left a7.ne_zero,by omega,by omega,
  jEk q T a7.ne_zero hH hm⟩
end ProximityPrize.SubmissionBinaryLower.u3T
end
namespace ProximityPrize.SubmissionBinaryLower.uck
open Polynomial ubi ubw ucK u3T
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K]
abbrev kGQ {ι:Type*} (width:ι->ℕ):=Σ i,Fin (width i)
noncomputable def decode {ι:Type*} (width:ι->ℕ) (u:kGQ width->K) (i:ι):K[X]:=
 ((degreeLTEquiv K (width i)).symm (fun j=> u ⟨i,j⟩)).val
theorem uAAY {ι:Type*} (width:ι->ℕ) (u:kGQ width->K) (i:ι) (j:Fin (width i)):
  (decode width u i).coeff j=u ⟨i,j⟩:=by
 exact congrFun ((degreeLTEquiv K (width i)).apply_symm_apply (fun j=> u ⟨i,j⟩)) j
theorem decode_add {ι:Type*} (width:ι->ℕ) (a b:kGQ width->K) (i:ι):
  decode width (a+b) i=decode width a i+decode width b i:=by
 unfold decode
 let fa:Fin (width i)->K:=fun j=> a ⟨i,j⟩
 let fb:Fin (width i)->K:=fun j=> b ⟨i,j⟩
 change ((degreeLTEquiv K (width i)).symm (fa+fb)).val=_
 rw[map_add];rfl
theorem kGZ {ι:Type*} (width:ι->ℕ) (t:K) (a:kGQ width->K) (i:ι):
  decode width (t • a) i=C t*decode width a i:=by
 unfold decode
 let fa:Fin (width i)->K:=fun j=> a ⟨i,j⟩
 change ((degreeLTEquiv K (width i)).symm (t • fa)).val=_
 rw[map_smul];exact Polynomial.smul_eq_C_mul _
theorem jEA {ι:Type*} (width:ι->ℕ) (f:ι->K[X])
  (h: ∀ i,(f i).degree<(width i:WithBot ℕ)) (i:ι):
  decode width (fun j=> (f j.1).coeff j.2.val) i=f i:=by
 let p:degreeLT K (width i):=⟨f i,mem_degreeLT.mpr (h i)⟩
 exact congrArg Subtype.val ((degreeLTEquiv K (width i)).symm_apply_apply p)
def grade (e:ℕ × ℕ × ℕ × ℕ):=2*e.2.2.1+e.2.1+e.1
def width {wY W s:ℕ} (q T:ℕ) (e:Jsx wY W s):=T+1-q*grade e.1
noncomputable def source {wY W s:ℕ} (q T:ℕ) (u:kGQ (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  Jf9 (Polynomial K):=
 ∑ e:Jsx wY W s,cC (decode (width q T) u e)*ucS e.1
theorem u0F {ι:Type*} (weight:ι->ℕ) (T:ℕ)
  (u:kGQ (fun i=> T+1-weight i)->K) (i:ι)
  (hn:decode (fun i=> T+1-weight i) u i≠0):
  (decode (fun i=> T+1-weight i) u i).natDegree+weight i<=T:=by
 let w (j:ι):=T+1-weight j
 have h:(decode w u i).degree<(w i:WithBot ℕ):=
  mem_degreeLT.mp ((degreeLTEquiv K (w i)).symm (fun j=> u ⟨i,j⟩)).property
 rw[degree_eq_natDegree hn] at h
 have hh:=WithBot.coe_lt_coe.mp h
 dsimp[w] at hh;omega
noncomputable def coord {wY W s:ℕ} (p:Jf9 (Polynomial K)) (e:Jsx wY W s):K[X]:=
 (((p.coeff e.1.1).coeff (2*e.1.2.2.1+e.1.2.1)).coeff (2*e.1.2.2.2))
theorem coord_sum {wY W s:ℕ} (hw:0< wY) (f:Jsx wY W s->K[X]) (e:Jsx wY W s):
  coord (∑ a:Jsx wY W s,cC (f a)*ucS a.1) e=f e:=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have hr:=((uew wY W s hw k r b a).mp he).1
 unfold coord
 rcases (show r=0\/r=1 by omega) with rfl|rfl
 ·simpa only [Nat.add_zero] using (show (((∑ e:Jsx wY W s,cC (f e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a)=f ⟨(k,0,b,a),he⟩ by
   rw[uha hw];simp[he])
 ·rw[uha hw]
  have h1:(2*b+1)%2=1:=by omega
  have h2:(2*a)%2=0:=by omega
  have h3:(2*b+1)/2=b:=by omega
  have h4:2*a/2=a:=by omega
  simp[h1,h2,h3,h4,he]
theorem source_add {wY W s q T:ℕ} (a b:kGQ (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  source q T (a+b)=source q T a+source q T b:=by
 simp only[source,decode_add,cC,map_add,add_mul,Finset.sum_add_distrib]
theorem kGV {wY W s q T:ℕ} (t:K)
  (a:kGQ (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  source q T (t • a)=cC (C t)*source q T a:=by
 simp only[source,kGZ,cC,map_mul,mul_assoc,Finset.mul_sum]
theorem unI [CharP K 2] {wY W s q T:ℕ} (hw:0< wY)
  (a:kGQ (width (wY:=wY) (W:=W) (s:=s) q T)->K):
  JfU (source q T a)=0/\(source q T a).natDegree<=s/\wdeg wY (source q T a)<=W/\
  mixed q (source q T a)<=T:=by
 have h1:JfU (source q T a)=0/\(source q T a).natDegree<=s/\wdeg wY (source q T a)<=W:=by
  apply (upr hw _).mpr
  refine ⟨decode (width q T) a,rfl,?_⟩
  intro f hf;funext i
  have he:=congrArg (fun t=> coord t i) hf
  simpa only [source,coord_sum hw] using he.symm
 refine ⟨h1.1,h1.2.1,h1.2.2,?_⟩
 apply sum_bound hw
 intro e hn
 exact u0F (fun v:Jsx wY W s=> q*grade v.1) T a e hn
theorem kHa [CharP K 2] {wY W s q T:ℕ} (hw:0< wY) (p:Jf9 (Polynomial K))
  (hf:JfU p=0) (hs:p.natDegree<=s) (hW:wdeg wY p<=W) (hm:mixed q p<=T):
  ∃ u:kGQ (width (wY:=wY) (W:=W) (s:=s) q T)->K,source q T u=p:=by
 obtain ⟨f,he,_⟩:=(upr hw p).mp ⟨hf,hs,hW⟩
 have a7:=kGY hw f (he ▸ hm)
 have hdeg (i:Jsx wY W s):(f i).degree<(width q T i:WithBot ℕ):=by
  by_cases hz:f i=0
  ·simp[hz]
  ·rw[degree_eq_natDegree hz]
   have hi:=a7 i hz
   have bound:(f i).natDegree<width q T i:=by unfold width grade;omega
   exact_mod_cast bound
 refine ⟨fun i=> (f i.1).coeff i.2.val,?_⟩
 unfold source
 simp_rw[jEA (width q T) f hdeg]
 exact he.symm
