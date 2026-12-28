import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
import ProximityPrize.SubmissionBinaryLower.ScaledShearRank6407
set_option linter.all false
set_option Elab.async false
section
section
namespace ProximityPrize.SubmissionBinaryLower.ucK
open Polynomial ubi ubw
variable {K:Type*} [Field K]
local notation "CP" => ContactPoly (Polynomial K)
noncomputable def slopeScale (q:ℕ):BiPoly (Polynomial K):=
 C (C ((Polynomial.X:Polynomial K)^q))
noncomputable def tilt (q:ℕ) (f:CP):CP:=
 f.comp (C (slopeScale q)*Polynomial.X)
noncomputable def mixed (q:ℕ) (f:CP):ℕ:=wYZ q (tilt q f)
theorem coeff_tilt (q:ℕ) (f:CP) (k j i:ℕ):
  ((((tilt q f).coeff k).coeff j).coeff i) =
   (((f.coeff k).coeff j).coeff i)*(Polynomial.X:Polynomial K)^(q*k):=by
 unfold tilt slopeScale
 rw[comp_C_mul_X_coeff,← C_pow,← C_pow,coeff_mul_C,coeff_mul_C,←pow_mul]
theorem uBPL (q:ℕ) {f:CP} (hf:f≠0):tilt q f≠0:=by
 have hs:slopeScale (K:=K) q≠0:=by
  unfold slopeScale;exact C_ne_zero.mpr (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))
 intro h
 apply hf
 exact (Polynomial.comp_C_mul_X_eq_zero_iff (p:=f) (mem_nonZeroDivisors_of_ne_zero hs)).mp h
theorem mixed_mul (q:ℕ) {f g:CP} (hf:f≠0) (hg:g≠0):
  mixed q (f*g)=mixed q f+mixed q g:=by
 unfold mixed tilt
 rw[mul_comp]
 exact wYZ_mul q (uBPL q hf) (uBPL q hg)
theorem ujW (q bound:ℕ) (f:CP):
  mixed q f≤bound ↔
   ∀ k j i,((f.coeff k).coeff j).coeff i≠0 →
    (((f.coeff k).coeff j).coeff i).natDegree+q*(j+k)≤bound:=by
 unfold mixed
 rw[wYZ_le_iff]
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
theorem uADo (q:ℕ) (f:CP):
  mixed q f≤wYZ q f+q*f.natDegree:=by
 rw[ujW]
 intro k j i hn
 have hcoeff:f.coeff k≠0:=by intro h;simp[h] at hn
 have hk:=le_natDegree_of_ne_zero hcoeff
 have hseed:=(wYZ_le_iff q _ f).mp le_rfl k j i hn
 rw[Nat.mul_add]
 have hkr:=Nat.mul_le_mul_left q hk
 omega
theorem u8I (q:ℕ) (f:CP) (hd:(f.coeff 1).natDegree=4):
  5*q≤mixed q f:=by
 have ha:f.coeff 1≠0:=by intro he;simp[he] at hd
 have hc:(f.coeff 1).coeff 4≠0:=by
  simpa only [←hd,coeff_natDegree] using leadingCoeff_ne_zero.mpr ha
 let a:=(f.coeff 1).coeff 4
 have hz:a.coeff a.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hc
 have h:=(ujW q _ f).mp le_rfl 1 4 a.natDegree hz
 omega
theorem uBfm (q T:ℕ) {f g:CP} (hf:f≠0) (hg:g≠0)
  (h:mixed q (f*g)≤T):mixed q g≤T-mixed q f:=by
 rw[mixed_mul q hf hg] at h;omega
lemma uASr {F:Type*} [Field F] [CharP F 2] {wY W s dy D:ℕ} (hwY:0<wY)
  (c:KerDIdx wY W s→Polynomial F)
  (hw:mixed dy (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)≤D):
  ∀ e:KerDIdx wY W s,c e≠0→(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)≤D:=by
 intro ⟨⟨k,r,b,a⟩,he⟩ hne
 have hr:=((uew wY W s hwY k r b a).mp he).1
 rcases (show r=0∨r=1 by omega) with rfl | rfl
 ·have hcoeff:(((∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a) =
    c ⟨(k,0,b,a),he⟩:=by
   rw[uha hwY];simp[he]
  have hle:=(ujW dy D _).mp hw k (2*b) (2*a) (hcoeff.symm ▸ hne)
  rw[hcoeff] at hle;simpa using hle
 ·have hcoeff:(((∑ e:KerDIdx wY W s,cC (c e)*ucS e.1).coeff k).coeff (2*b+1)).coeff (2*a) =
    c ⟨(k,1,b,a),he⟩:=by
   rw[uha hwY]
   have h1:(2*b+1) % 2=1:=by omega
   have h2:(2*a) % 2=0:=by omega
   have h3:(2*b+1)/2=b:=by omega
   have h4:(2*a)/2=a:=by omega
   simp[h1,h2,h3,h4,he]
  have hle:=(ujW dy D _).mp hw k (2*b+1) (2*a) (hcoeff.symm ▸ hne)
  rw[hcoeff] at hle;simpa using hle
lemma sum_bound {F:Type*} [Field F] [CharP F 2] {wY W s dy D:ℕ} (hwY:0<wY)
  (c:KerDIdx wY W s→Polynomial F)
  (hc: ∀ e:KerDIdx wY W s,c e≠0→(c e).natDegree+dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)≤D):
  mixed dy (∑ e:KerDIdx wY W s,cC (c e)*ucS e.1)≤D:=by
 rw[ujW]
 intro k j i hnz
 rw[uha hwY] at hnz ⊢
 by_cases h00:j % 2=0∧i % 2=0
 ·simp only[h00,and_self, ↓reduceIte] at hnz ⊢
  split_ifs at hnz ⊢ with hm1
  ·have hle:=hc ⟨(k,0,j/2,i/2),hm1⟩ hnz
   dsimp only at hle
   have hj:2*(j/2)+0=j:=by omega
   rw[hj] at hle;exact hle
  ·exact absurd rfl hnz
 ·simp only[h00, ↓reduceIte] at hnz ⊢
  by_cases h10:j % 2=1∧i % 2=0
  ·simp only[h10,and_self, ↓reduceIte] at hnz ⊢
   split_ifs at hnz ⊢ with hm2
   ·have hle:=hc ⟨(k,1,j/2,i/2),hm2⟩ hnz
    dsimp only at hle
    have hj:2*(j/2)+1=j:=by omega
    rw[hj] at hle;exact hle
   ·exact absurd rfl hnz
  ·simp only[h10, ↓reduceIte] at hnz ⊢
   by_cases h01:j % 2=0∧i % 2=1∧0<k
   ·simp only[h01,and_self, ↓reduceIte] at hnz ⊢
    split_ifs at hnz ⊢ with hm3
    ·have hle:=hc ⟨(k-1,1,j/2,i/2),hm3⟩ hnz
     dsimp only at hle
     have hj:2*(j/2)+1+(k-1)=j+k:=by omega
     rw[hj] at hle;exact hle
    ·exact absurd rfl hnz
   ·simp only[h01, ↓reduceIte] at hnz;exact absurd rfl hnz
end ProximityPrize.SubmissionBinaryLower.ucK
section
/-! Refine the global interpolation of PR 694 by retaining the seed degree of
each local normal-form coefficient. All polynomial spaces below are the ones
in the promoted binary submission,with its original Lean 4.36 toolchain. -/
namespace ProximityPrize.SubmissionBinaryLower.ukq
open Polynomial ubi ubw
open scoped BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
def localWeight (e:ℕ × ℕ × ℕ × ℕ):ℕ:=e.1+e.2.1+2*e.2.2.2
theorem uAlA (m s q j a b:ℕ) (idx:LocalBasisIdx m s)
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
def Fits (p:K[X]) (out cap:ℕ):Prop:=p≠0→p.natDegree+out≤ cap
private theorem fits_add {p r:K[X]} {out cap:ℕ} (hp:Fits p out cap)
  (hr:Fits r out cap):Fits (p+r) out cap:=by
 intro hn
 by_cases h:p=0
 ·subst p;simpa using hr (by simpa using hn)
 by_cases h':r=0
 ·subst r;simpa using hp h
 have a:=hp h;have b:=hr h';have:=natDegree_add_le p r;omega
private theorem fits_sum {ι:Type*} (s:Finset ι) (f:ι→K[X]) {o c:ℕ}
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
private theorem fits_shift {p r:K[X]} {o c a:ℕ} (hp:p.natDegree≤ a)
  (hr:Fits r o c):Fits (p*r) o (a+c):=by
 apply fits_comp (h:=0) (k:=a)
 ·simpa [Fits] using (fun _:p≠0=> hp)
 ·simpa using hr
private theorem fits_mono {p:K[X]} {o c d:ℕ} (h:Fits p o c) (hcd:c≤ d):
  Fits p o d:=fun hn=> (h hn).trans hcd
private theorem reduced (m s q j a b dy:ℕ) (idx:LocalBasisIdx m s):
  Fits ((ufB m s q j a b idx:ℕ):K[X])
   (dy*localWeight idx.1) (dy*(q+j+2*b)):=by
 intro hn
 have hr:ufB m s q j a b idx≠0:=by intro h;simp[h] at hn
 simp[uAlA m s q j a b idx hr]
private theorem tail (m s q j a b dy r:ℕ) (idx:LocalBasisIdx m s)
  (x:K) (y:K[X]) (hy:y.natDegree≤dy) (hr:r<2):
  Fits (if r=0 then ((ufB m s q j a b idx:ℕ):K[X])
     else y*((ufB m s q j a b idx:ℕ):K[X]) +
      C x*((ufB m s q (j+1) a b idx:ℕ):K[X]) +
      ((ufB m s (q+1) j a b idx:ℕ):K[X]))
   (dy*localWeight idx.1) (dy*(q+j+2*b+r)):=by
 rcases (show r=0∨r=1 by omega) with rfl|rfl
 ·simpa using reduced m s q j a b dy idx
 ·simp only[one_ne_zero,↓reduceIte]
  apply fits_add
  ·apply fits_add
   ·convert fits_shift hy (reduced m s q j a b dy idx) using 1;ring
   ·have h:=fits_shift (p:=C x) (a:=0) (by simp) (reduced m s q (j+1) a b dy idx)
    convert h using 1;ring
  ·convert reduced (K:=K) m s (q+1) j a b dy idx using 1;ring
private theorem entry (m s dy k r b a u j v c:ℕ) (idx:LocalBasisIdx m s)
  (x:K) (y:K[X]) (hy:y.natDegree≤ dy) (hr:r<2):
  Fits (∑ i∈Finset.range (a+1), ∑ h∈Finset.range (b+1),
   (Nat.choose a i:K[X])*(C x^2)^(a-i) *
    ((Nat.choose b h:K[X])*(y^2)^(b-h)) *
    (if r=0 then ((ufB m s u (k+j) (i+v) (h+c) idx:ℕ):K[X])
     else y*((ufB m s u (k+j) (i+v) (h+c) idx:ℕ):K[X]) +
      C x*((ufB m s u (k+1+j) (i+v) (h+c) idx:ℕ):K[X]) +
      ((ufB m s (u+1) (k+j) (i+v) (h+c) idx:ℕ):K[X])))
    (dy*localWeight idx.1) (dy*(2*b+r+k)+dy*(u+j+2*c)):=by
 apply fits_sum;intro i _
 apply fits_sum;intro h hh
 have hb:h≤ b:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
 have hx:((Nat.choose a i:K[X])*(C x^2)^(a-i)).natDegree=0:=by
  rw[show ((Nat.choose a i:K[X])*(C x^2)^(a-i))=C ((Nat.choose a i:K)*(x^2)^(a-i)) by simp,natDegree_C]
 have hyy:((Nat.choose b h:K[X])*(y^2)^(b-h)).natDegree≤2*(b-h)*dy:=by
  refine natDegree_mul_le.trans ?_
  simp only[natDegree_natCast,zero_add]
  refine natDegree_pow_le.trans ?_
  have hh':(y^2).natDegree≤2*dy:=
   natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hy)
  calc
   (b-h)*(y^2).natDegree≤(b-h)*(2*dy):=Nat.mul_le_mul_left _ hh'
   _=_:=by ring
 have hxy:(((Nat.choose a i:K[X])*(C x^2)^(a-i))*
   ((Nat.choose b h:K[X])*(y^2)^(b-h))).natDegree≤2*(b-h)*dy:=
  natDegree_mul_le.trans (by omega)
 rw[show k+1+j=k+j+1 by omega]
 apply fits_mono (fits_shift hxy (tail m s u (k+j) (i+v) (h+c) dy r idx x y hy hr))
 have hb':b-h+h=b:=Nat.sub_add_cancel hb
 nlinarith only[congrArg (fun t:ℕ=> 2*t*dy) hb']
theorem uDAJ [CharP K 2] {wY W d m s dy H:ℕ}
  (hw:0< wY) (x:K) (y:K[X]) (hy:y.natDegree≤ dy)
  (f:KerDIdx wY W d→K[X])
  (hf:ucK.mixed dy (∑ e:KerDIdx wY W d,cC (f e)*ucS e.1)≤ H)
  (β:ℕ × ℕ × ℕ × ℕ) (idx:LocalBasisIdx m s):
  Fits (uhA (C x) y f β idx) (dy*localWeight idx.1) (H+dy*localWeight β):=by
 rcases β with ⟨u,j,v,c⟩
 unfold uhA
 apply fits_sum;intro e _
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have hr:=((uew wY W d hw k r b a).mp he).1
 apply fits_comp (h:=dy*(2*b+r+k)) (k:=H)
 ·exact ucK.uASr hw f hf _
 ·exact entry m s dy k r b a u j v c idx x y hy hr
theorem uCMJ {wY W s m dy:ℕ} (hw:0< wY) (x:K) (y:K[X])
  (hy:y.natDegree≤ dy) (e:KerDIdx wY W s) (idx:LocalBasisIdx m s):
  Fits (ugP m s (C x) y e.1 idx) (dy*localWeight idx.1)
   (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)):=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have hr:=((uew wY W s hw k r b a).mp he).1
 simpa only [ugP,zero_add,add_zero,mul_zero] using
  entry m s dy k r b a 0 0 0 0 idx x y hy hr
theorem uBCH [CharP K 2] {wY W WF d m s k dy H T:ℕ}
  (hw:0< wY) (x:K) (y:K[X]) (hy:y.natDegree≤ dy) (ht:H≤ T)
  (f:KerDIdx wY WF d→K[X]) (g:KerDIdx wY W s→K[X])
  (v:LocalBasisIdx (m-k) (s-d)→K[X])
  (hf:ucK.mixed dy (∑ e:KerDIdx wY WF d,cC (f e)*ucS e.1)≤ H)
  (hg: ∀ e:KerDIdx wY W s,Fits (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)
  (hv: ∀ i,Fits (v i) (dy*localWeight i.1) (T-H)) (idx:LocalBasisIdx m s):
  Fits ((∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 idx) -
     (∑ i:LocalBasisIdx (m-k) (s-d),v i*uhA (C x) y f i.1 idx))
   (dy*localWeight idx.1) T:=by
 classical
 have a:Fits (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 idx) (dy*localWeight idx.1) T:=by
  apply fits_sum;intro e _
  exact (by simpa using fits_comp (c:=0) (hg e) (by simpa using uCMJ hw x y hy e idx))
 have b:Fits (∑ i:LocalBasisIdx (m-k) (s-d),v i*uhA (C x) y f i.1 idx) (dy*localWeight idx.1) T:=by
  apply fits_sum;intro i _
  have hp:=uDAJ hw x y hy f hf i.1 idx
  have hc:=fits_comp (c:=H) (hv i) (by simpa only [Nat.add_comm H] using hp)
  simpa only [Nat.sub_add_cancel ht] using hc
 have bn:Fits (-(∑ i:LocalBasisIdx (m-k) (s-d),v i*uhA (C x) y f i.1 idx)) (dy*localWeight idx.1) T:=by
  simpa [Fits] using b
 simpa only [sub_eq_add_neg] using fits_add a bn
end ProximityPrize.SubmissionBinaryLower.urm
end
section
/-! The refined number of seed coefficients suffices for the full primary
local congruence. Adapted from the normal-form argument in PR 694. -/
namespace ProximityPrize.SubmissionBinaryLower.uAYL
open Polynomial ubi ubw ukq urm
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {K:Type*} [Field K] [CharP K 2]
theorem uBgs {wY W W_F d m s k dy H T:ℕ}
  (hwY:0< wY) (hd:d≤ s) (x:K) (y:K[X]) (hy:y.natDegree≤ dy) (ht:H≤ T)
  (f_coord:KerDIdx wY W_F d→K[X]) (g:KerDIdx wY W s→K[X])
  (v:LocalBasisIdx (m-k) (s-d)→K[X])
  (hf:ucK.mixed dy (∑ e:KerDIdx wY W_F d,cC (f_coord e)*ucS e.1)≤H)
  (hg: ∀ e:KerDIdx wY W s,Fits (g e) (dy*(2*e.1.2.2.1+e.1.2.1+e.1.1)) T)
  (hv: ∀ i,Fits (v i) (dy*localWeight i.1) (T-H))
  (tested: ∀ idx:LocalBasisIdx m s,∀ n,n+dy*localWeight idx.1≤T →
    ((∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 idx) -
     ∑ j:LocalBasisIdx (m-k) (s-d),v j*uhA (C x) y f_coord j.1 idx).coeff n=0):
  twOrdGE ((∑ e:KerDIdx wY W s,locC (g e)*udF (C x) y e.1) -
    (∑ e:KerDIdx wY W_F d,locC (f_coord e)*udF (C x) y e.1) *
    (∑ j:LocalBasisIdx (m-k) (s-d),locC (v j)*udE j.1)) m:=by
 classical
 have hNF_zero (idx:LocalBasisIdx m s):
   (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 idx) -
    (∑ j:LocalBasisIdx (m-k) (s-d),v j*uhA (C x) y f_coord j.1 idx)=0:=by
  by_contra hn
  have cap:=uBCH hwY x y hy ht f_coord g v hf hg hv idx hn
  have hz:=tested idx _ cap
  rw[coeff_natDegree] at hz
  exact (leadingCoeff_ne_zero.mpr hn) hz
 have h1:twOrdGE ((∑ e:KerDIdx wY W s,locC (g e)*udF (C x) y e.1) -
   ∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 idx) *
    udE idx.1) m:=by
  have hrew:(∑ e:KerDIdx wY W s,locC (g e)*udF (C x) y e.1) -
    ∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 idx) *
     udE idx.1 =
    ∑ e:KerDIdx wY W s,locC (g e) *
     (udF (C x) y e.1 -
      ∑ idx:LocalBasisIdx m s,locC (ugP m s (C x) y e.1 idx)*udE idx.1):=by
   simp_rw[locC,map_sum,Finset.sum_mul]
   rw[Finset.sum_comm,← Finset.sum_sub_distrib (G:=LocalPoly (Polynomial K))]
   apply Finset.sum_congr rfl;intro e _
   have hms: ∀ a b c:LocalPoly (Polynomial K),a*(b-c)=a*b-a*c:=fun a b c=>
    eq_sub_of_add_eq (G:=LocalPoly (Polynomial K)) (by rw[← mul_add,sub_add_cancel (G:=LocalPoly (Polynomial K))])
   rw[hms];congr 1
   refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul,mul_assoc]
  rw[hrew];apply upx;intro e _
  have hmem:=(uew wY W s (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  simpa using ulc (unY _)
   (u1I m s (C x) y e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 hmem.1 hmem.2.1)
 have h2:twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C x) y e1.1) *
   (∑ b:LocalBasisIdx (m-k) (s-d),locC (v b)*udE b.1) -
   ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-d),
    v b*uhA (C x) y f_coord b.1 idx)*udE idx.1) m:=by
  have hrew:(∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C x) y e1.1) *
    (∑ b:LocalBasisIdx (m-k) (s-d),locC (v b)*udE b.1) -
    ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-d),
     v b*uhA (C x) y f_coord b.1 idx)*udE idx.1 =
    ∑ b:LocalBasisIdx (m-k) (s-d),locC (v b) *
     ((∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C x) y e1.1)*udE b.1 -
      ∑ idx:LocalBasisIdx m s,locC (uhA (C x) y f_coord b.1 idx)*udE idx.1):=by
   have h2a:(∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C x) y e1.1) *
     (∑ b:LocalBasisIdx (m-k) (s-d),locC (v b)*udE b.1) =
     ∑ b:LocalBasisIdx (m-k) (s-d),
      (∑ e1:KerDIdx wY W_F d,locC (f_coord e1)*udF (C x) y e1.1) *
      (locC (v b)*udE b.1):=Finset.mul_sum _ _ _
   have h2b:(∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-d),
      v b*uhA (C x) y f_coord b.1 idx)*udE idx.1) =
     ∑ b:LocalBasisIdx (m-k) (s-d), ∑ idx:LocalBasisIdx m s,
      locC (v b*uhA (C x) y f_coord b.1 idx)*udE idx.1:=by
    trans ∑ idx:LocalBasisIdx m s, ∑ b:LocalBasisIdx (m-k) (s-d),
      locC (v b*uhA (C x) y f_coord b.1 idx)*udE idx.1
    ·apply Finset.sum_congr rfl;intro idx _;unfold locC;simp only[map_sum,Finset.sum_mul]
    ·exact Finset.sum_comm
   rw[h2a,h2b,← Finset.sum_sub_distrib (G:=LocalPoly (Polynomial K))]
   apply Finset.sum_congr rfl;intro b _
   have hms: ∀ a b' c:LocalPoly (Polynomial K),a*(b' - c)=a*b' - a*c:=fun a b' c=>
    eq_sub_of_add_eq (G:=LocalPoly (Polynomial K)) (by rw[← mul_add,sub_add_cancel (G:=LocalPoly (Polynomial K))])
   rw[hms]
   refine congrArg₂ (· - ·) (by rw[← mul_assoc,mul_comm _ (locC (v b)),mul_assoc]) ?_
   refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
   unfold locC;simp only[map_mul,mul_assoc]
  rw[hrew];apply upx;intro b _
  have hb:=((ujg (m-k) (s-d) _ _ _ _).mp b.2).1
  simpa using ulc (unY _)
   (uACZ (by omega) hd (C x) y f_coord b.1 hb)
 have hNF_eq:(∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,
   g e*ugP m s (C x) y e.1 idx)*udE idx.1) =
   ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-d),
    v b*uhA (C x) y f_coord b.1 idx)*udE idx.1:=by
  apply Finset.sum_congr rfl;intro idx _;rw[sub_eq_zero.mp (hNF_zero idx)]
 have hcomb:=uxQ h1 h2
 rwa [hNF_eq,sub_sub_sub_cancel_right] at hcomb
theorem uCY6 {A:Type*} [CommRing A] [IsDomain A] {F:LocalPoly A}
  {m k s d:ℕ} (v:LocalBasisIdx (m-k) (s-d)→A)
  (hF:twOrdGE F k) (hexact: ∃ i j,i+j=k∧twCoeff F i j≠0)
  (hprod:twOrdGE (F*(∑ j:LocalBasisIdx (m-k) (s-d),locC (v j)*udE j.1)) m):
  ∀ j,v j=0:=by
 by_cases hk:k< m
 ·apply u4l (m-k) (s-d) v
  by_contra hn
  have bad:=uAGt hF hexact hn
  rw[Nat.add_sub_cancel' hk.le] at bad
  exact bad hprod
 ·intro j
  have hm:m-k=0:=by omega
  have h:=((ujg (m-k) (s-d) _ _ _ _).mp j.2).2.1
  omega
end ProximityPrize.SubmissionBinaryLower.uAYL
end
section
/-! Removing true polynomial multiples in the original seed.
The clearing-denominators construction follows PR 694's irreducibility proof. -/
namespace ProximityPrize.SubmissionBinaryLower.u3T
open Polynomial ubi ubw ucq ucK
open scoped BigOperators
set_option maxHeartbeats 1600000
variable {Fld:Type*} [Field Fld]
theorem uBdl (R:ContactPoly (RatFunc Fld)):
  ∃ d:Polynomial Fld,∃ H:ContactPoly (Polynomial Fld),d≠0 ∧
   cC (algebraMap (Polynomial Fld) (RatFunc Fld) d)*R=liftCRat H:=by
 classical
 let alg:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have halg_inj:Function.Injective alg:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have clearAll: ∀ R:ContactPoly (RatFunc Fld),
   ∃ (d:Polynomial Fld) (R':ContactPoly (Polynomial Fld)),d≠0∧cC (alg d)*R=liftCRat R':=by
  intro R
  let coords:Finset (ℕ × ℕ × ℕ):=
   R.support.biUnion fun k=> (R.coeff k).support.biUnion fun j=>
    ((R.coeff k).coeff j).support.image fun i=> (k,j,i)
  have hsurj: ∀ c:ℕ × ℕ × ℕ,∃ (n d:Polynomial Fld),d≠0 ∧
    alg d*(((R.coeff c.1).coeff c.2.1).coeff c.2.2)=alg n:=fun c=> by
   obtain ⟨⟨n,d⟩,hd⟩:=IsLocalization.surj (nonZeroDivisors (Polynomial Fld)) (((R.coeff c.1).coeff c.2.1).coeff c.2.2)
   exact ⟨n,d,nonZeroDivisors.ne_zero d.2,by simpa [mul_comm] using hd⟩
  choose nC dC hdC_ne hndC using hsurj
  let d:Polynomial Fld:= ∏ c∈coords,dC c
  have hd_ne:d≠0:=Finset.prod_ne_zero_iff.mpr fun c _=> hdC_ne c
  have hnum: ∀ k j i,∃ p:Polynomial Fld,alg d*(((R.coeff k).coeff j).coeff i)=alg p:=by
   intro k j i
   by_cases hnz:((R.coeff k).coeff j).coeff i=0
   ·exact ⟨0,by simp[hnz]⟩
   ·have hmem:(k,j,i)∈coords:=by
     simp only[coords,Finset.mem_biUnion,Finset.mem_image,Polynomial.mem_support_iff,Prod.mk.injEq]
     exact ⟨k,fun h=> hnz (by simp[h]),j,fun h=> hnz (by simp[h]),i,hnz,rfl,rfl,rfl⟩
    refine ⟨(∏ c∈coords.erase (k,j,i),dC c)*nC (k,j,i), ?_⟩
    have hd_eq:d=(∏ c∈coords.erase (k,j,i),dC c)*dC (k,j,i):=
     (Finset.mul_prod_erase coords dC hmem).symm.trans (mul_comm _ _)
    rw[hd_eq,map_mul,map_mul,mul_assoc,hndC (k,j,i)]
  choose pC hpC using hnum
  let R':ContactPoly (Polynomial Fld):=
   ∑ k∈R.support,Polynomial.monomial k (∑ j∈(R.coeff k).support,
    Polynomial.monomial j (∑ i∈((R.coeff k).coeff j).support,Polynomial.monomial i (pC k j i)))
  refine ⟨d,R',hd_ne, ?_⟩
  apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have hL:(((cC (alg d)*R).coeff k).coeff j).coeff i=alg d*(((R.coeff k).coeff j).coeff i):=by
   unfold cC;simp[Polynomial.coeff_C_mul]
  rw[hL,hpC k j i]
  have hR:(((liftCRat R').coeff k).coeff j).coeff i=alg (((R'.coeff k).coeff j).coeff i):=by
   dsimp only[alg];simp[liftCRat,liftBiRat]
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
       ·apply halg_inj;rw[← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hi),mul_zero]
       ·intro i' hi';simp[Polynomial.coeff_monomial,show i'≠i from fun h=> hi (h ▸ hi')]
     ·intro j' _ hne;simp[Polynomial.coeff_monomial,hne]
     ·intro h;exact absurd hj h
    ·rw[Finset.sum_eq_zero]
     ·rw[Polynomial.coeff_zero];apply halg_inj
      rw[← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hj),Polynomial.coeff_zero,mul_zero]
     ·intro j' hj';simp[Polynomial.coeff_monomial,show j'≠j from fun h=> hj (h ▸ hj')]
   ·intro k' _ hne;simp[Polynomial.coeff_monomial,hne]
   ·intro h;exact absurd hk h
  ·rw[Finset.sum_eq_zero]
   ·rw[Polynomial.coeff_zero,Polynomial.coeff_zero];apply halg_inj
    rw[← hpC,map_zero,not_not.mp (Polynomial.mem_support_iff.not.mp hk),Polynomial.coeff_zero,Polynomial.coeff_zero,mul_zero]
   ·intro k' hk';simp[Polynomial.coeff_monomial,show k'≠k from fun h=> hk (h ▸ hk')]
 exact clearAll R
theorem uBPj {F G:ContactPoly (Polynomial Fld)} (hirr:Irreducible F)
  (hR:0< F.natDegree) (hdiv:liftCRat F∣liftCRat G):F∣G:=by
 obtain ⟨C,hC⟩:=hdiv
 obtain ⟨d,H,hd,h⟩:=uBdl C
 have hmap:liftCRat (cC d)=cC (algebraMap (Polynomial Fld) (RatFunc Fld) d):=by
  unfold liftCRat liftBiRat cC;simp[Polynomial.map_C]
 have he:cC d*G=F*H:=by
  apply uCSO
  rw[map_mul,map_mul,hmap,hC,←h];ring
 have hp:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
 have no: ¬F∣cC d:=by
  intro hh
  have hn:(cC d:ContactPoly (Polynomial Fld))≠0:=by
   unfold cC;exact C_ne_zero.mpr (C_ne_zero.mpr (C_ne_zero.mpr hd))
  have hl:=natDegree_le_of_dvd hh hn
  simp[cC] at hl
  omega
 exact (hp.dvd_or_dvd (show F∣cC d*G from ⟨H,he⟩)).resolve_left no
theorem uAaA {F G:ContactPoly (Polynomial Fld)} (hirr:Irreducible F)
  (hR:0< F.natDegree) (hn:G≠0) (dF:contactDeriv F=0) (dG:contactDeriv G=0)
  (q T w W s:ℕ) (hs:G.natDegree≤ s) (hw:wdeg w G≤ W) (hm:mixed q G≤ T)
  (hdiv:liftCRat F∣liftCRat G):
  ∃ H,G=F*H∧contactDeriv H=0∧H.natDegree≤ s-F.natDegree ∧
   wdeg w H≤ W-wdeg w F∧mixed q H≤ T-mixed q F:=by
 obtain ⟨H,rfl⟩:=uBPj hirr hR hdiv
 have hH:H≠0:=right_ne_zero_of_mul hn
 rw[urS,dF,zero_mul,zero_add] at dG
 rw[natDegree_mul hirr.ne_zero hH] at hs
 rw[wdeg_mul w hirr.ne_zero hH] at hw
 exact ⟨H,rfl,(mul_eq_zero.mp dG).resolve_left hirr.ne_zero,by omega,by omega,
  uBfm q T hirr.ne_zero hH hm⟩
end ProximityPrize.SubmissionBinaryLower.u3T
end
namespace ProximityPrize.SubmissionBinaryLower.uck
open Polynomial ubi ubw ucK u3T
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K]
abbrev Indices {ι:Type*} (width:ι→ℕ):=Σ i,Fin (width i)
noncomputable def decode {ι:Type*} (width:ι→ℕ) (u:Indices width→K) (i:ι):K[X]:=
 ((degreeLTEquiv K (width i)).symm (fun j=> u ⟨i,j⟩)).val
theorem uAAY {ι:Type*} (width:ι→ℕ) (u:Indices width→K) (i:ι) (j:Fin (width i)):
  (decode width u i).coeff j=u ⟨i,j⟩:=by
 exact congrFun ((degreeLTEquiv K (width i)).apply_symm_apply (fun j=> u ⟨i,j⟩)) j
theorem decode_add {ι:Type*} (width:ι→ℕ) (a b:Indices width→K) (i:ι):
  decode width (a+b) i=decode width a i+decode width b i:=by
 unfold decode
 let fa:Fin (width i)→K:=fun j=> a ⟨i,j⟩
 let fb:Fin (width i)→K:=fun j=> b ⟨i,j⟩
 change ((degreeLTEquiv K (width i)).symm (fa+fb)).val=_
 rw[map_add];rfl
theorem uASx {ι:Type*} (width:ι→ℕ) (t:K) (a:Indices width→K) (i:ι):
  decode width (t • a) i=C t*decode width a i:=by
 unfold decode
 let fa:Fin (width i)→K:=fun j=> a ⟨i,j⟩
 change ((degreeLTEquiv K (width i)).symm (t • fa)).val=_
 rw[map_smul];exact Polynomial.smul_eq_C_mul _
theorem uBkL {ι:Type*} (width:ι→ℕ) (f:ι→K[X])
  (h: ∀ i,(f i).degree<(width i:WithBot ℕ)) (i:ι):
  decode width (fun j=> (f j.1).coeff j.2.val) i=f i:=by
 let p:degreeLT K (width i):=⟨f i,mem_degreeLT.mpr (h i)⟩
 exact congrArg Subtype.val ((degreeLTEquiv K (width i)).symm_apply_apply p)
def grade (e:ℕ × ℕ × ℕ × ℕ):=2*e.2.2.1+e.2.1+e.1
def width {wY W s:ℕ} (q T:ℕ) (e:KerDIdx wY W s):=T+1-q*grade e.1
noncomputable def source {wY W s:ℕ} (q T:ℕ) (u:Indices (width (wY:=wY) (W:=W) (s:=s) q T)→K):
  ContactPoly (Polynomial K):=
 ∑ e:KerDIdx wY W s,cC (decode (width q T) u e)*ucS e.1
theorem u0F {ι:Type*} (weight:ι→ℕ) (T:ℕ)
  (u:Indices (fun i=> T+1-weight i)→K) (i:ι)
  (hn:decode (fun i=> T+1-weight i) u i≠0):
  (decode (fun i=> T+1-weight i) u i).natDegree+weight i≤T:=by
 let w (j:ι):=T+1-weight j
 have h:(decode w u i).degree<(w i:WithBot ℕ):=
  mem_degreeLT.mp ((degreeLTEquiv K (w i)).symm (fun j=> u ⟨i,j⟩)).property
 rw[degree_eq_natDegree hn] at h
 have hh:=WithBot.coe_lt_coe.mp h
 dsimp[w] at hh;omega
noncomputable def coord {wY W s:ℕ} (p:ContactPoly (Polynomial K)) (e:KerDIdx wY W s):K[X]:=
  (((p.coeff e.1.1).coeff (2*e.1.2.2.1+e.1.2.1)).coeff (2*e.1.2.2.2))
theorem coord_sum {wY W s:ℕ} (hw:0< wY) (f:KerDIdx wY W s→K[X]) (e:KerDIdx wY W s):
  coord (∑ a:KerDIdx wY W s,cC (f a)*ucS a.1) e=f e:=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have hr:=((uew wY W s hw k r b a).mp he).1
 unfold coord
 rcases (show r=0∨r=1 by omega) with rfl|rfl
 ·simpa only [Nat.add_zero] using (show (((∑ e:KerDIdx wY W s,cC (f e)*ucS e.1).coeff k).coeff (2*b)).coeff (2*a)=f ⟨(k,0,b,a),he⟩ by
   rw[uha hw];simp[he])
 ·rw[uha hw]
  have h1:(2*b+1)%2=1:=by omega
  have h2:(2*a)%2=0:=by omega
  have h3:(2*b+1)/2=b:=by omega
  have h4:2*a/2=a:=by omega
  simp[h1,h2,h3,h4,he]
theorem source_add {wY W s q T:ℕ} (a b:Indices (width (wY:=wY) (W:=W) (s:=s) q T)→K):
  source q T (a+b)=source q T a+source q T b:=by
 simp only[source,decode_add,cC,map_add,add_mul,Finset.sum_add_distrib]
theorem uACE {wY W s q T:ℕ} (t:K)
  (a:Indices (width (wY:=wY) (W:=W) (s:=s) q T)→K):
  source q T (t • a)=cC (C t)*source q T a:=by
 simp only[source,uASx,cC,map_mul,mul_assoc,Finset.mul_sum]
theorem unI [CharP K 2] {wY W s q T:ℕ} (hw:0< wY)
  (a:Indices (width (wY:=wY) (W:=W) (s:=s) q T)→K):
  contactDeriv (source q T a)=0∧(source q T a).natDegree≤ s∧wdeg wY (source q T a)≤ W ∧
  mixed q (source q T a)≤ T:=by
 have h1:contactDeriv (source q T a)=0∧(source q T a).natDegree≤ s∧wdeg wY (source q T a)≤ W:=by
  apply (upr hw _).mpr
  refine ⟨decode (width q T) a,rfl,?_⟩
  intro f hf;funext i
  have he:=congrArg (fun t=> coord t i) hf
  simpa only [source,coord_sum hw] using he.symm
 refine ⟨h1.1,h1.2.1,h1.2.2,?_⟩
 apply sum_bound hw
 intro e hn
 exact u0F (fun v:KerDIdx wY W s=> q*grade v.1) T a e hn
theorem uAXN [CharP K 2] {wY W s q T:ℕ} (hw:0< wY) (p:ContactPoly (Polynomial K))
  (hf:contactDeriv p=0) (hs:p.natDegree≤ s) (hW:wdeg wY p≤ W) (hm:mixed q p≤ T):
  ∃ u:Indices (width (wY:=wY) (W:=W) (s:=s) q T)→K,source q T u=p:=by
 obtain ⟨f,he,_⟩:=(upr hw p).mp ⟨hf,hs,hW⟩
 have hfc:=uASr hw f (he ▸ hm)
 have hdeg (i:KerDIdx wY W s):(f i).degree<(width q T i:WithBot ℕ):=by
  by_cases hz:f i=0
  ·simp[hz]
  ·rw[degree_eq_natDegree hz]
   have hi:=hfc i hz
   have bound:(f i).natDegree<width q T i:=by unfold width grade;omega
   exact_mod_cast bound
 refine ⟨fun i=> (f i.1).coeff i.2.val,?_⟩
 unfold source
 simp_rw[uBkL (width q T) f hdeg]
 exact he.symm
end ProximityPrize.SubmissionBinaryLower.uck
end
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.uf8
open Polynomial ubi ubw ucq
open ucK u3T uck uoH
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K]
abbrev Slots (wY W s q T:ℕ):=Indices (width (wY:=wY) (W:=W) (s:=s) q T)
local notation "CP" => ContactPoly (Polynomial K)
noncomputable def read (wY W s q T:ℕ) (p:CP) (j:Slots wY W s q T):K :=
 (coord p j.1).coeff j.2.val
theorem u5N {wY W s q T:ℕ} (hw:0< wY) (u:Slots wY W s q T → K) :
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
  (Slots wY (W-wdeg wY f) (s-f.natDegree) q (T-mixed q f) → K) →ₗ[K] (Slots wY W s q T → K) where
 toFun u:=read wY W s q T (f*source q (T-mixed q f) u)
 map_add' u v:=by rw[source_add,mul_add,read_add]
 map_smul' a u:=by
  rw[uACE,mul_left_comm f _ _,read_smul]; rfl
theorem uDAY [CharP K 2] (f:CP) (wY W s q T:ℕ) (hw:0< wY)
  (hirr:Irreducible f) (hR:0< f.natDegree) (dF:contactDeriv f=0)
  (hirrK:Irreducible (liftCRat f))
  (u:Slots wY W s q T → K) (outside:u ∉ LinearMap.range (multiples f wY W s q T)) :
  resultant f (source q T u) f.natDegree s≠0:=by
 classical
 let G:=source q T u
 obtain ⟨gD,gs,gW,gT⟩:=unI hw u
 have eg:read wY W s q T G=u:=u5N hw u
 have gne:G≠0:=by
  intro h
  have hu:u=0:=by rw[←eg,h]; funext j; simp[read,coord]
  exact outside (hu ▸ Submodule.zero_mem _)
 apply uABr f G f.natDegree s hirrK rfl hR gs gne
 rintro ⟨c,h⟩
 obtain ⟨p,hp,pD,ps,pW,pT⟩:=uAaA hirr hR gne dF gD q T wY W s gs gW gT ⟨c,h⟩
 obtain ⟨v,hv⟩:=uAXN hw p pD ps pW pT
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
def localWidth {m s:ℕ} (q T:ℕ) (j:LocalBasisIdx m s):=T+1-q*localWeight j.1
abbrev Seeds (m s q T:ℕ):=Indices (localWidth (m:=m) (s:=s) q T)
abbrev Global (K:Type*) (w W s q T:ℕ):=Slots w W s q T → K
abbrev Aux (K:Type*) {ι:Type*} (m k:ι → ℕ) (s d q T H:ℕ) :=
 (i:ι) → Seeds (m i-k i) (s-d) q (T-H) → K
abbrev Rows (K:Type*) {ι:Type*} (m:ι → ℕ) (s q T:ℕ) :=
 (i:ι) → Seeds (m i) s q T → K
noncomputable def pairing {α:Type*} [Fintype α] (l:α → ℕ) (entry:α → K[X]) :
  (Indices l → K) →ₗ[K] K[X] where
 toFun u := ∑ j,decode l u j*entry j
 map_add' u v:=by simp only[decode_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by simp only[uASx,mul_assoc,← Finset.mul_sum,Polynomial.smul_eq_C_mul]; rfl
variable {ι:Type*} {w W WF s d q T H:ℕ}
variable (m k:ι → ℕ) (x:ι → K) (y:ι → K[X]) (fc:KerDIdx w WF d → K[X])
noncomputable def primary :
  (Global K w W s q T × Aux K m k s d q T H) →ₗ[K] Rows K m s q T :=
 LinearMap.pi fun i => LinearMap.pi fun r =>
  (lcoeff K r.2.val).comp
   (((pairing (width q T) (fun e:KerDIdx w W s => ugP (m i) s (C (x i)) (y i) e.1 r.1)).comp
     (LinearMap.fst K _ _)) -
    ((pairing (localWidth q (T-H)) (fun a:LocalBasisIdx (m i-k i) (s-d) =>
     uhA (C (x i)) (y i) fc a.1 r.1)).comp
     ((LinearMap.proj i).comp (LinearMap.snd K _ _))))
noncomputable def localized {l t:ℕ} (x:K) (y:K[X])
  (p:KerDIdx w l t → K[X]):LocalPoly (Polynomial K) :=
 ∑ e,locC (p e)*udF (C x) y e.1
noncomputable def multiplier {m s:ℕ} (p:LocalBasisIdx m s → K[X]):LocalPoly (Polynomial K) :=
 ∑ j,locC (p j)*udE j.1
theorem uyy [CharP K 2] (hw:0< w) (hd:d≤ s) (hH:H≤ T)
  (hy:∀ i,(y i).natDegree≤ q)
  (hf:ucK.mixed q (∑ e,cC (fc e)*ucS e.1)≤H)
  (u:Global K w W s q T × Aux K m k s d q T H)
  (hu:primary m k x y fc u=0) (i:ι) :
  twOrdGE (localized (x i) (y i) (decode (width q T) u.1) -
   localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (u.2 i))) (m i):=by
 apply uBgs hw hd (x i) (y i) (hy i) hH fc _ _ hf
 ·exact fun e => u0F (fun j:KerDIdx w W s => q*grade j.1) T u.1 e
 ·exact fun e => u0F (fun j:LocalBasisIdx (m i-k i) (s-d) => q*localWeight j.1) (T-H) (u.2 i) e
 ·intro j n hn
  have hn':n<localWidth q T j:=by unfold localWidth; omega
  exact congrFun (congrFun hu i) ⟨j,n,hn'⟩
theorem uAEd {α:Type*} (l:α → ℕ) (i:α):decode (K:=K) l 0 i=0:=by
 unfold decode
 change ((degreeLTEquiv K (l i)).symm 0).val=0
 simp
theorem zero_aux [CharP K 2] (hw:0< w) (hd:d≤ s) (hH:H≤ T)
  (hy:∀ i,(y i).natDegree≤ q)
  (hf:ucK.mixed q (∑ e,cC (fc e)*ucS e.1)≤H)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd:∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (u:Global K w W s q T × Aux K m k s d q T H)
  (hu:primary m k x y fc u=0) (hz:u.1=0):u.2=0:=by
 funext i r
 have hc:=uyy m k x y fc hw hd hH hy hf u hu i
 rw[hz] at hc
 have hg:localized (x i) (y i) (decode (width (wY:=w) (W:=W) (s:=s) q T) (0:Slots w W s q T → K))=0:=by
  simp[localized,uAEd,locC]
 rw[hg] at hc
 have hprod:=uxQ (u3K (A:=Polynomial K) (m i)) hc
 rw[sub_sub_cancel (G:=LocalPoly (Polynomial K))] at hprod
 have h:=uCY6 (decode (localWidth q (T-H)) (u.2 i)) (ord i) (exactOrd i) hprod r.1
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
theorem interpolate (hw:0< w) (hd:d≤ s) (hH:H≤ T)
  (m k:ι → ℕ) (x:ι → K) (y:ι → K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (fc:KerDIdx w WF d → K[X]) (F:ContactPoly (Polynomial K))
  (hF:F=∑ e,cC (fc e)*ucS e.1) (height:ucK.mixed q F≤ H)
  (hirr:Irreducible F) (hR:0< F.natDegree) (dF:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd:∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (extra : ((Global K w W s q T × Aux K m k s d q T H) × (β → K)) →ₗ[K] (ε → K))
  (extra_unique:∀ z,extra ((0,0),z)=0 → z=0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+Fintype.card ε +
    Fintype.card (Slots w (W-wdeg w F) (s-F.natDegree) q (T-ucK.mixed q F)) <
    Fintype.card (Slots w W s q T) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-d) q (T-H)))+Fintype.card β) :
  ∃ (u:Global K w W s q T) (v:Aux K m k s d q T H) (z:β → K),
   extra ((u,v),z)=0∧resultant F (source q T u) F.natDegree s≠0 ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u) -
     localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i)) ∧
   contactDeriv (source q T u)=0∧(source q T u).natDegree≤ s ∧
    wdeg w (source q T u)≤ W∧ucK.mixed q (source q T u)≤ T:=by
 classical
 let rows:=((primary m k x y fc).comp (LinearMap.fst K _ (β → K))).prod extra
 let out:=(LinearMap.fst K (Global K w W s q T) (Aux K m k s d q T H)).comp (LinearMap.fst K _ (β → K))
 have hfc:=hF ▸ height
 have unique:∀ a,rows a=0 → out a=0 → a=0:=by
  rintro ⟨⟨u,v⟩,z⟩ hz hu
  have hp:primary m k x y fc (u,v)=0:=congrArg Prod.fst hz
  have he:extra ((u,v),z)=0:=congrArg Prod.snd hz
  change u=0 at hu
  have hv:v=0:=zero_aux m k x y fc hw hd hH hy hfc ord exactOrd (u,v) hp hu
  subst u; subst v
  have hh:=extra_unique z he
  subst z; rfl
 have hdim:Module.finrank K (Rows K m s q T × (ε → K)) +
   Module.finrank K (Global K w (W-wdeg w F) (s-F.natDegree) q (T-ucK.mixed q F)) <
   Module.finrank K ((Global K w W s q T × Aux K m k s d q T H) × (β → K)):=by
  simpa only [Rows,Global,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype] using surplus
 obtain ⟨⟨⟨u,v⟩,z⟩,hz,hout⟩:=uAAh rows out (multiples F w W s q T) unique hdim
 have hp:primary m k x y fc (u,v)=0:=congrArg Prod.fst hz
 exact ⟨u,v,z,congrArg Prod.snd hz,uDAY F w W s q T hw hirr hR dF hirrK u hout,
  uyy m k x y fc hw hd hH hy hfc (u,v) hp,unI hw u⟩
end ProximityPrize.SubmissionBinaryLower.uACr
end
section
namespace ProximityPrize.SubmissionBinaryLower.unw
open ubi ubw uck uf8
open ucz ukq
open scoped BigOperators
set_option maxHeartbeats 2200000
theorem widths {α:Type*} [Fintype α] (v:α → ℕ) (q T:ℕ)
  (cap:∀ a,q*v a≤ T+1) :
  Fintype.card (Indices (fun a => T+1-q*v a))+q*(∑ a,v a) =
   Fintype.card α*(T+1):=by
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 rw[Finset.mul_sum,←Finset.sum_add_distrib]
 calc
  _ = ∑ _:α,(T+1) :=
     Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (cap i))
  _=_:=by simp
def globalSlope (w W s:ℕ) :=
 ∑ k∈Finset.range (s+1), ∑ r∈Finset.range 2,
  if k+r≤ s∧k*(w-1)+r*w≤ W then
   let rem:=W-(k*(w-1)+r*w)
   let n:=rem/(2*w)
   k*((n+1)*(rem/2+1)-w*n*(n+1)/2)
  else 0
/-  Group the slope exponent by its outer parity block as in PR 694. -/
theorem slope_sum (wY W s:ℕ) (hwY:0< wY) :
  (∑ e∈ulV wY W s,e.1)=globalSlope wY W s:=by
 unfold ulV globalSlope
 rw[Finset.sum_biUnion]
 ·apply Finset.sum_congr rfl; intro k _
  rw[Finset.sum_biUnion]
  ·apply Finset.sum_congr rfl; intro r _
   by_cases hkr:k+r ≤ s
   ·simp only[hkr, ↓reduceIte,true_and]
    by_cases hcost:k*(wY-1)+r*wY≤W
    ·simp only[hcost, ↓reduceIte]
     rw[Finset.sum_biUnion]
     ·trans ∑ b∈Finset.range ((W-(k*(wY-1)+r*wY))/(2*wY)+1),
        k*((W-(k*(wY-1)+r*wY)-2*b*wY)/2+1)
      ·apply Finset.sum_congr rfl; intro b _
       rw[Finset.sum_image]
       ·simp[Finset.sum_const,smul_eq_mul,mul_comm]
       ·intro a1 _ a2 _ h; exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
      ·rw[←Finset.mul_sum,uAXZ wY (W-(k*(wY-1)+r*wY)) hwY]
     ·intro b1 _ b2 _ hne
      dsimp only[Function.onFun]; rw[Finset.disjoint_left]; intro x hx1 hx2
      simp only[Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_,_,rfl⟩; rcases hx2 with ⟨_,_,h⟩
      exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
    ·simp[hcost]
   ·simp[hkr]
  ·intro r1 _ r2 _ hne
   dsimp only[Function.onFun]; rw[Finset.disjoint_left]; intro x hx1 hx2
   split_ifs at hx1<;>[skip; simp at hx1; simp at hx1]
   split_ifs at hx2<;>[skip; simp at hx2; simp at hx2]
   simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2
   rcases hx1 with ⟨_,_,_,_,rfl⟩; rcases hx2 with ⟨_,_,_,_,h⟩
   exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
 ·intro k1 _ k2 _ hne
  dsimp only[Function.onFun]; rw[Finset.disjoint_left]; intro x hx1 hx2
  simp only[Finset.mem_biUnion] at hx1 hx2
  rcases hx1 with ⟨r1,_,hx1⟩; rcases hx2 with ⟨r2,_,hx2⟩
  split_ifs at hx1<;>[skip; simp at hx1; simp at hx1]
  split_ifs at hx2<;>[skip; simp at hx2; simp at hx2]
  simp only[Finset.mem_biUnion,Finset.mem_image] at hx1 hx2
  rcases hx1 with ⟨_,_,_,_,rfl⟩; rcases hx2 with ⟨_,_,_,_,h⟩
  exact hne (Prod.mk.inj h).1.symm
theorem uAg0 (w W s:ℕ) (hw:0< w) :
  (∑ e:KerDIdx w W s,grade e.1)=uACk w W s+globalSlope w W s:=by
 rw[Finset.sum_coe_sort]
 simp only[grade,Finset.sum_add_distrib]
 rw[←uD10 w W s hw,←slope_sum w W s hw]
 simp only[yWeightSum,Finset.sum_add_distrib]
theorem u7P (w W s:ℕ) (hw:1< w) (e:KerDIdx w W s) :
  grade e.1≤W/(w-1):=by
 rcases e with ⟨⟨k,r,b,a⟩,he⟩
 have bound:=((uew w W s (by omega) k r b a).mp he).2.2
 apply (Nat.le_div_iff_mul_le (by omega:0< w-1)).mpr
 change (2*b+r+k)*(w-1)≤ W
 have h:=Nat.mul_le_mul_left (2*b+r) (Nat.sub_le w 1)
 nlinarith only[h,bound]
theorem uAUm (m s:ℕ) (e:LocalBasisIdx m s):localWeight e.1 ≤ s+2*m:=by
 rcases e with ⟨⟨u,j,a,b⟩,he⟩
 have h:=(ujg m s u j a b).mp he
 change u+j+2*b≤ s+2*m; omega
theorem global_dim (w W s q T:ℕ) (hw:1< w) (hcap:q*(W/(w-1))≤ T+1) :
  Fintype.card (Slots w W s q T)+q*(∑ e:KerDIdx w W s,grade e.1) =
   udw w W s*(T+1):=by
 have h:=widths (fun e:KerDIdx w W s => grade e.1) q T
  (fun e => (Nat.mul_le_mul_left q (u7P w W s hw e)).trans hcap)
 rwa [u3u _ _ _ (by omega)] at h
theorem local_dim (m s q T:ℕ) (hc:q*(s+2*m)≤ T+1) :
  Fintype.card (Seeds m s q T)+q*(∑ e:LocalBasisIdx m s,localWeight e.1)=rankKerD m s*(T+1):=by
 have h:=widths (fun e:LocalBasisIdx m s => localWeight e.1) q T
  (fun e => (Nat.mul_le_mul_left q (uAUm m s e)).trans hc)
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
noncomputable def flow (f₀ f₁ v:B):B:=f₁*dXBi v+f₀*v.derivative
private lemma flow_add (a b p q:B) :
  flow a b (p+q)=flow a b p+flow a b q:=by
 simp only[flow,dXBi_add,derivative_add]; ring
private lemma flow_mul (a b p q:B) :
  flow a b (p*q)=flow a b p*q+p*flow a b q:=by
 simp only[flow,dXBi_mul,derivative_mul]; ring
private lemma flow_one (a b:B):flow a b 1=0:=by
 have h:dXBi (1:B)=0:=by ext j; simp[coeff_dXBi,coeff_one]; split_ifs<;>simp
 simp[flow,h]
private lemma uAvI (a b v h:B) (hv:flow a b v=h*v) (n:ℕ) :
  flow a b (v^n)=(n:B)*h*v^n:=by
 induction n with
 | zero => simp[flow_one]
 | succ n ih => rw[pow_succ,flow_mul,ih,hv,Nat.cast_succ]; ring
private lemma flow_sum (a b:B) (v:ℕ → B) (n:ℕ) :
  flow a b (∑ j∈Finset.range n,v j) = ∑ j∈Finset.range n,flow a b (v j):=by
 induction n with
 | zero =>
  have h:dXBi (0:B)=0:=by ext j; simp[coeff_dXBi]
  simp[flow,h]
 | succ n ih => rw[Finset.sum_range_succ,Finset.sum_range_succ,flow_add,ih]
private lemma uDLr (a b:ℕ → B) (n:ℕ) (h₀:a 0=0) (hn:b n=0)
  (h:∀ j< n,a (j+1) = -b j) :
  (∑ j∈Finset.range (n+1),(a j+b j))=0:=by
 rw[Finset.sum_add_distrib,Finset.sum_range_succ' a,Finset.sum_range_succ b,h₀,hn,add_zero,add_zero]
 rw[Finset.sum_congr rfl (fun j hj => h j (Finset.mem_range.mp hj)),Finset.sum_neg_distrib,neg_add_cancel]
variable [CharP K 2]
theorem uAWq (F G:ContactPoly K) (s:ℕ) (hF:F.natDegree≤1)
  (hG:G.natDegree≤ s) (dF:contactDeriv F=0) (dG:contactDeriv G=0) :
  flow (F.coeff 0) (F.coeff 1) (resultant F G 1 s) =
   (s:B)*dXBi (F.coeff 1)*resultant F G 1 s:=by
 classical
 let a:=F.coeff 0
 let b:=F.coeff 1
 let h:=dXBi b
 have haX:dXBi a=0:=by
  simpa [a,uhv] using congrArg (fun p:ContactPoly K => p.coeff 0) dF
 have haY:a.derivative=h:=by
  have hx:h+a.derivative=0:=by
   simpa [h,b,a,uhv] using congrArg (fun p:ContactPoly K => p.coeff 1) dF
  have htwo:(2:B)=0:=CharP.cast_eq_zero _ 2
  linear_combination hx-h*htwo
 have bY:b.derivative=0:=by
  have hh:=congrArg (fun p:ContactPoly K => p.coeff 2) dF
  have h2:=coeff_eq_zero_of_natDegree_lt (show F.natDegree<2 by omega)
  have hz:dXBi (0:B)=0:=by ext j; simp[coeff_dXBi]
  simpa [b,uhv,h2,hz] using hh
 have ha:flow a b a=h*a:=by simp[flow,haX,haY]; ring
 have hb:flow a b b=h*b:=by simp[flow,bY,h]; ring
 let p (j:ℕ):=b*dXBi (G.coeff j)*a^j*b^(s-j)
 let t (j:ℕ):=a*(G.coeff j).derivative*a^j*b^(s-j)
 have gX₀:dXBi (G.coeff 0)=0:=by
  simpa [uhv] using congrArg (fun v:ContactPoly K => v.coeff 0) dG
 have gYs:(G.coeff s).derivative=0:=by
  have hh:=congrArg (fun v:ContactPoly K => v.coeff (s+1)) dG
  have hh':=coeff_eq_zero_of_natDegree_lt (show G.natDegree< s+1 by omega)
  have hz:dXBi (0:B)=0:=by ext j; simp[coeff_dXBi]
  simpa [uhv,hh',hz] using hh
 have cancel:(∑ j∈Finset.range (s+1),(p j+t j))=0:=by
  apply uDLr _ _ _ (by simp[p,gX₀]) (by simp[t,gYs])
  intro j hj
  have hh:dXBi (G.coeff (j+1))+(G.coeff j).derivative=0:=by
   simpa [uhv] using congrArg (fun v:ContactPoly K => v.coeff (j+1)) dG
  have hh':dXBi (G.coeff (j+1)) = -(G.coeff j).derivative:=eq_neg_of_add_eq_zero_left hh
  dsimp[p,t]
  rw[hh',show s-j=(s-(j+1))+1 by omega,pow_succ,pow_succ]; ring
 rw[unr]
 change flow a b (∑ j∈Finset.range (s+1),G.coeff j*a^j*b^(s-j)) =
  (s:B)*h*∑ j∈Finset.range (s+1),G.coeff j*a^j*b^(s-j)
 rw[flow_sum,Finset.mul_sum]
 have hEach (j:ℕ) (hj:j∈Finset.range (s+1)) :
   flow a b (G.coeff j*a^j*b^(s-j)) =
    (p j+t j)+(s:B)*h*(G.coeff j*a^j*b^(s-j)):=by
  have hj':j≤ s:=by simpa using hj
  rw[flow_mul,flow_mul,uAvI _ _ _ _ ha,uAvI _ _ _ _ hb]
  have hadd:((s-j:ℕ):B)+(j:B)=(s:B):=by
   simpa only [Nat.cast_add] using congrArg (fun n:ℕ => (n:B)) (Nat.sub_add_cancel hj')
  dsimp[p,t,flow]
  linear_combination h*G.coeff j*a^j*b^(s-j)*hadd
 rw[Finset.sum_congr rfl hEach,Finset.sum_add_distrib,cancel,zero_add]
theorem next_layer {a b π φ eigen:B} (hπ:Prime π) (hregular:¬ π∣flow a b π)
  (hφ:flow a b φ=eigen*φ) (j:ℕ) (hd:π^(2*j+1)∣φ) :
  π^(2*j+2)∣φ:=by
 obtain ⟨u,hu⟩:=hd
 have htwo:(2:B)=0:=CharP.cast_eq_zero _ 2
 have hs:flow a b (π^(2*j))=0:=by
  rw[show 2*j=j+j by omega,pow_add,flow_mul]
  linear_combination flow a b (π^j)*π^j*htwo
 rw[hu,pow_succ,flow_mul,flow_mul,hs,zero_mul,zero_add] at hφ
 have cancel:flow a b π*u=π*(eigen*u-flow a b u):=by
  apply mul_left_cancel₀ (pow_ne_zero (2*j) hπ.ne_zero)
  linear_combination hφ
 have hd':π∣flow a b π*u:=⟨_,cancel⟩
 obtain ⟨v,hv⟩:=(hπ.dvd_or_dvd hd').resolve_left hregular
 refine ⟨v,?_⟩
 rw[hu,hv,show 2*j+2=(2*j+1)+1 by omega,pow_succ]; ring
theorem uDG7 (F G:ContactPoly K) (x:K) (s j:ℕ)
  (hF:F.natDegree≤1) (hG:G.natDegree≤ s)
  (dF:contactDeriv F=0) (dG:contactDeriv G=0)
  (hreg:¬ C ((Polynomial.X:Polynomial K)-C x)∣F.coeff 1)
  (hd:C ((Polynomial.X:Polynomial K)-C x)^(2*j+1)∣resultant F G 1 s) :
  C ((Polynomial.X:Polynomial K)-C x)^(2*j+2)∣resultant F G 1 s:=by
 have hp:Prime (C ((Polynomial.X:Polynomial K)-C x):B):=Polynomial.prime_C_iff.mpr (Polynomial.prime_X_sub_C x)
 have hdx:dXBi (C ((Polynomial.X:Polynomial K)-C x):B)=1:=by
  apply Polynomial.ext
  intro k
  by_cases hk:k=0
  ·subst k; simp[coeff_dXBi]
  ·simp[coeff_dXBi,coeff_C,coeff_one,hk]
 apply next_layer hp (a:=F.coeff 0) (b:=F.coeff 1) _ (uAWq F G s hF hG dF dG) j hd
 simpa only [flow,hdx,derivative_C,mul_one,mul_zero,add_zero] using hreg
end Parity
section WitnessRoots
variable [Field K]
end WitnessRoots
section RegularFibres
variable [CommRing K] [IsDomain K] [CharP K 2]
theorem uDHj (F G:ContactPoly K) (s J:ℕ)
  (ha:(F.coeff 0).natDegree≤5) (hb:(F.coeff 1).natDegree≤4)
  (hg:∀ j≤ s,G.coeff j≠0 → (G.coeff j).natDegree+j≤J) :
  (resultant F G 1 s).natDegree≤J+4*s:=by
 rw[unr]
 refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
 dsimp only[Function.comp_apply]
 by_cases h0:G.coeff j=0
 ·simp[h0]
 ·have hj':j≤ s:=by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
  have hg':=hg j hj' h0
  have hp:(F.coeff 0^j).natDegree≤j*5:=natDegree_pow_le.trans (Nat.mul_le_mul_left j ha)
  have hq:(F.coeff 1^(s-j)).natDegree≤(s-j)*4:=natDegree_pow_le.trans (Nat.mul_le_mul_left _ hb)
  have hm:=natDegree_mul_le (p:=G.coeff j) (q:=F.coeff 0^j)
  exact natDegree_mul_le.trans (by omega)
end RegularFibres
section WitnessEvaluation
variable [Field K] [CharP K 2]
omit [CharP K 2] in
private lemma uAuS (G:ContactPoly K) (P:Polynomial K) (s:ℕ) (hs:G.natDegree≤ s) :
  ubw.evalContact G P =
   ∑ j∈Finset.range (s+1),(G.coeff j).eval P*P.derivative^j:=by
 unfold ubw.evalContact
 rw[Polynomial.eval_map]
 exact Polynomial.eval₂_eq_sum_range' (evalRingHom P) (Nat.lt_succ_of_le hs) P.derivative
theorem uzM (F G:ContactPoly K) (P:Polynomial K) (s:ℕ)
  (hF:F.natDegree≤1) (hG:G.natDegree≤ s)
  (onF:ubw.evalContact F P=0) :
  (resultant F G 1 s).eval P =
   ((F.coeff 1).eval P)^s*ubw.evalContact G P:=by
 rw[uAuS F P 1 hF] at onF
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one] at onF
 have h0:(F.coeff 0).eval P=(F.coeff 1).eval P*P.derivative:=by
  have htwo:(2:Polynomial K)=0:=CharP.cast_eq_zero _ 2
  linear_combination onF-((F.coeff 1).eval P*P.derivative)*htwo
 rw[unr,uAuS G P s hG,Finset.mul_sum]
 rw[←coe_evalRingHom,map_sum]
 refine Finset.sum_congr rfl fun j hj => ?_
 simp only[map_mul,map_pow,coe_evalRingHom,h0,mul_pow]
 have h:((F.coeff 1).eval P)^j*((F.coeff 1).eval P)^(s-j)=((F.coeff 1).eval P)^s:=by
  rw[←pow_add]; congr 1; have:=Finset.mem_range.mp hj; omega
 linear_combination (G.coeff j).eval P*P.derivative^j*h
theorem uA88 (F G:ContactPoly K) (P:Polynomial K) (x:K) (s b:ℕ)
  (hF:F.natDegree≤1) (hG:G.natDegree≤ s) (onF:ubw.evalContact F P=0)
  (unit:IsCoprime ((Polynomial.X:Polynomial K)-C x) ((F.coeff 1).eval P))
  (hd:C ((Polynomial.X:Polynomial K)-C x)^(2*b)∣resultant F G 1 s) :
  ((Polynomial.X:Polynomial K)-C x)^(2*b)∣ubw.evalContact G P:=by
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
private theorem uAPb {F:ContactPoly (Polynomial K)} {q h:ℕ}
  (hf:mixed q F≤ h) (k:ℕ):WtLE 0 q 1 h (F.coeff k):=by
 intro a b l hc
 let p:=((F.coeff k).coeff b).coeff a
 have hcoeff:p.coeff l≠0:=hc
 have hp:p≠0:=fun e => hcoeff (by simp[e])
 have lo:=le_natDegree_of_ne_zero hcoeff
 have hi:=(ujW q h F).mp hf k b a hp
 change p.natDegree+q*(b+k)≤_ at hi
 simp only[zero_mul,zero_add,one_mul]; rw[Nat.mul_add] at hi; omega
private theorem pow_weight {q h:ℕ} {p:BiPoly (Polynomial K)} (hp:WtLE 0 q 1 h p) (b:ℕ) :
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
theorem uv9 (F G:ContactPoly (Polynomial K)) (q H T s:ℕ)
  (hf:mixed q F≤H) (hg:mixed q G≤T) :
  WtLE (F:=K) 0 q 1 (T+s*H) (show BiPoly (Polynomial K) from Polynomial.resultant F G 1 s):=by
 rw[unr]
 intro a b l hn
 rw[c3_sum] at hn
 obtain ⟨j,hj,hc⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
 have hl:=(uAPb hg j).mul (pow_weight (uAPb hf 0) j)
 have hb:=(hl.mul (pow_weight (uAPb hf 1) (s-j))) a b l hc
 have:j+(s-j)=s:=Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
 rw[←this,Nat.add_mul]; omega
def start (m s i:ℕ):=2*m+3*s-2*i
abbrev Slice (m s b J:ℕ):=Σ i:Fin b,Fin (J+4*s-start m s i+1)
abbrev Tests (m s b J cap:ℕ):=Slice m s b J × Fin (cap+1)
variable {w W s q T:ℕ}
noncomputable def phi (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
  (u:Global K w W s q T):BiPoly (Polynomial K) :=
 uiq x y (resultant F (source q T u) 1 s)
theorem phi_add (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (u v:Global K w W s q T) :
  phi F x y (u+v)=phi F x y u+phi F x y v:=by
 simp only[phi,source_add,unr,coeff_add,add_mul,Finset.sum_add_distrib,map_add]
theorem phi_smul (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (c:K) (u:Global K w W s q T) :
  phi F x y (c • u)=c • phi F x y u:=by
 unfold phi
 rw[uACE]
 simp only[unr,cC,coeff_C_mul,mul_assoc,← Finset.mul_sum,map_mul,u7h]
 rw[Algebra.smul_def]; rfl
noncomputable def equations (F:ContactPoly (Polynomial K)) (x:K) (y:K[X])
  (m b J cap : ℕ) : Global K w W s q T →ₗ[K] (Tests m s b J cap → K) where
 toFun u r:=c3 (phi F x y u) (2*r.1.1.val) (start m s r.1.1+r.1.2.val) r.2.val
 map_add' u v:=by funext r; simp only[phi_add,c3_add,Pi.add_apply]
 map_smul' c u:=by funext r; simp only[phi_smul,u92,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
theorem tests_zero (F:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (m b J H:ℕ)
  (hw:0< w) (hy:y.natDegree≤ q) (hf:mixed q F≤ H) (u:Global K w W s q T)
  (hu:equations F x y m b J (T+s*H) u=0)
  (i j:ℕ) (hi:i< b) (low:2*m+3*s≤2*i+j) (high:j≤ J+4*s) :
  ((phi F x y u).coeff j).coeff (2*i)=0:=by
 ext l
 have hlow:start m s i≤ j:=by unfold start; omega
 have hj:j-start m s i<J+4*s-start m s i+1:=by omega
 by_cases hl:l< T+s*H+1
 ·have hz:=congrFun hu (⟨⟨⟨i,hi⟩,⟨j-start m s i,hj⟩⟩,⟨l,hl⟩⟩:Tests m s b J (T+s*H))
  change (((phi F x y u).coeff (start m s i+(j-start m s i))).coeff (2*i)).coeff l=0 at hz
  simpa only [Nat.add_sub_of_le hlow,coeff_zero] using hz
 ·rw[coeff_zero]
  by_contra hn
  have hr:=uv9 F (source q T u) q H T s hf (unI hw u).2.2.2
  have hwgt:=ut7.uw4 _ x y q (T+s*H) hr hy (2*i) j l hn
  simp only[zero_mul,zero_add,one_mul] at hwgt
  omega
theorem card_tests (m s b J cap:ℕ) (hm:2*m≤ J+s) (hb:b≤ m) :
  Fintype.card (Tests m s b J cap)=(b*(J+s-2*m+1)+b*(b-1))*(cap+1):=by
 rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
 congr 1
 calc
  _ = ∑ i:Fin b,(J+4*s-start m s i+1):=Finset.sum_congr rfl (fun i _ => Fintype.card_fin _)
  _ = ∑ i∈Finset.range b,(J+4*s-start m s i+1):=Fin.sum_univ_eq_sum_range (fun i:ℕ => J+4*s-start m s i+1) b
  _=_:=uoH.uBEh J s m b hm hb
abbrev TightTests (m s b J q cap : ℕ) :=
  Σ p : Slice m s b J, Fin (cap + 1 - q * (start m s p.1 + p.2))
noncomputable def uACT (F : ContactPoly (Polynomial K)) (x : K) (y : K[X])
  (m b J cap : ℕ) : Global K w W s q T →ₗ[K] (TightTests m s b J q cap → K) where
 toFun u r := c3 (phi F x y u) (2 * r.1.1.val) (start m s r.1.1 + r.1.2.val) r.2.val
 map_add' u v := by funext r; simp only [phi_add, c3_add, Pi.add_apply]
 map_smul' c u := by funext r; simp only [phi_smul, u92, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
theorem uAms (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (m b J H : ℕ)
  (hw : 0 < w) (hy : y.natDegree ≤ q) (hf : mixed q F ≤ H) (u : Global K w W s q T)
  (hu : uACT F x y m b J (T + s * H) u = 0)
  (i j : ℕ) (hi : i < b) (low : 2 * m + 3 * s ≤ 2 * i + j) (high : j ≤ J + 4 * s) :
  ((phi F x y u).coeff j).coeff (2 * i) = 0 := by
 ext l
 have hlow : start m s i ≤ j := by unfold start; omega
 have hj : j - start m s i < J + 4 * s - start m s i + 1 := by omega
 by_cases hl : l < T + s * H + 1 - q * j
 · have hst : start m s i + (j - start m s i) = j := Nat.add_sub_of_le hlow
   have hz := congrFun hu (⟨⟨⟨i, hi⟩, ⟨j - start m s i, hj⟩⟩, ⟨l, by simpa only [hst] using hl⟩⟩ :
     TightTests m s b J q (T + s * H))
   change (((phi F x y u).coeff (start m s i + (j - start m s i))).coeff (2 * i)).coeff l = 0 at hz
   simpa only [hst, coeff_zero] using hz
 · rw [coeff_zero]
   by_contra hn
   have hr := uv9 F (source q T u) q H T s hf (unI hw u).2.2.2
   have hwgt := ut7.uw4 _ x y q (T + s * H) hr hy (2 * i) j l hn
   simp only [zero_mul, zero_add, one_mul] at hwgt
   omega
def usd (m s b J : ℕ) : ℕ :=
  let L0 := J + s - 2 * m + 1
  3 * b * L0 * (J + 2 * m + 7 * s) + 3 * b * (b - 1) * (4 * m + 6 * s - 1) - 2 * b * (b - 1) * (2 * b - 1)
private lemma uDg7 (a L : ℕ) :
  2 * ∑ t ∈ Finset.range L, (a + t) = L * (2 * a + L - 1) := by
 induction L with
 | zero => simp
 | succ k ih =>
   rw [Finset.sum_range_succ, Nat.mul_add, ih]
   cases k with
   | zero => simp
   | succ k' =>
     have h1 : 2 * a + (k' + 1) - 1 = 2 * a + k' := by omega
     have h2 : 2 * a + (k' + 1 + 1) - 1 = 2 * a + k' + 1 := by omega
     rw [h1, h2]
     ring
private lemma uDhB (m s b J : ℕ) (hm : 2 * m ≤ J + s) (hb : b ≤ m) :
  6 * ∑ i ∈ Finset.range b, ∑ t ∈ Finset.range (J + 4 * s - start m s i + 1), (start m s i + t) =
    usd m s b J := by
 induction b with
 | zero => simp [usd]
 | succ k ih =>
   have hk : k ≤ m := by omega
   rw [Finset.sum_range_succ, Nat.mul_add, ih hk]
   have h1 := uDg7 (start m s k) (J + 4 * s - start m s k + 1)
   have hst : start m s k = 2 * m + 3 * s - 2 * k := rfl
   have hle1 : 2 * k ≤ 2 * m + 3 * s := by omega
   have hle2 : start m s k ≤ J + 4 * s := by omega
   have hrow : 6 * ∑ t ∈ Finset.range (J + 4 * s - start m s k + 1), (start m s k + t) =
     3 * (J + 4 * s - start m s k + 1) * (start m s k + (J + 4 * s)) := by
    have : 2 * start m s k + (J + 4 * s - start m s k + 1) - 1 = start m s k + (J + 4 * s) := by omega
    rw [this] at h1
    linarith
   rw [hrow]
   unfold usd
   dsimp only
   have hsub1 : (k + 1) - 1 = k := by omega
   have hL0 : J + s - 2 * m + 1 + 2 * k = J + 4 * s - start m s k + 1 := by omega
   have hsum : J + 2 * m + 7 * s - 2 * k = start m s k + (J + 4 * s) := by omega
   cases k with
   | zero =>
     simp only [Nat.zero_sub, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.sub_zero,
       Nat.zero_add, Nat.mul_one] at hL0 hsum ⊢
     rw [← hL0, ← hsum, Nat.sub_zero]
     ring
   | succ k' =>
     have hsub_ge : 2 * (k' + 1) * ((k' + 1) - 1) * (2 * (k' + 1) - 1) ≤
       3 * (k' + 1) * (J + s - 2 * m + 1) * (J + 2 * m + 7 * s) +
       3 * (k' + 1) * ((k' + 1) - 1) * (4 * m + 6 * s - 1) := by
      have h4m : 2 * (k' + 1) - 1 ≤ 4 * m + 6 * s - 1 := by omega
      have hle : 2 * (k' + 1) * ((k' + 1) - 1) * (2 * (k' + 1) - 1) ≤
        3 * (k' + 1) * ((k' + 1) - 1) * (4 * m + 6 * s - 1) := by
       gcongr; norm_num
      omega
     have hsub_ge2 : 2 * (k' + 1 + 1) * (k' + 1) * (2 * (k' + 1 + 1) - 1) ≤
       3 * (k' + 1 + 1) * (J + s - 2 * m + 1) * (J + 2 * m + 7 * s) +
       3 * (k' + 1 + 1) * (k' + 1) * (4 * m + 6 * s - 1) := by
      have h4m : 2 * (k' + 1 + 1) - 1 ≤ 4 * m + 6 * s - 1 := by omega
      have hle : 2 * (k' + 1 + 1) * (k' + 1) * (2 * (k' + 1 + 1) - 1) ≤
        3 * (k' + 1 + 1) * (k' + 1) * (4 * m + 6 * s - 1) := by
       gcongr; norm_num
      omega
     have h1m : 1 ≤ 4 * m + 6 * s := by omega
     have h2k : 2 * (k' + 1) ≤ J + 2 * m + 7 * s := by omega
     rw [← hL0, ← hsum, hsub1]
     zify [hsub_ge, hsub_ge2, h1m, h2k, hm]
     have hks1 : ((k' + 1 - 1 : ℕ) : ℤ) = k' := by omega
     have hks2 : ((2 * (k' + 1) - 1 : ℕ) : ℤ) = 2 * k' + 1 := by omega
     have hks3 : ((2 * (k' + 1 + 1) - 1 : ℕ) : ℤ) = 2 * k' + 3 := by omega
     rw [hks1, hks2, hks3]
     ring
theorem uvV (m s b J q cap : ℕ) (hm : 2 * m ≤ J + s) (hb : b ≤ m)
  (hcap : q * (J + 4 * s) ≤ cap + 1) :
  6 * Fintype.card (TightTests m s b J q cap) + q * usd m s b J =
    6 * ((b * (J + s - 2 * m + 1) + b * (b - 1)) * (cap + 1)) := by
 rw [Fintype.card_sigma]
 simp only [Fintype.card_fin]
 rw [Fintype.sum_sigma]
 have hsplit :
   (∑ i : Fin b, ∑ t : Fin (J + 4 * s - start m s i + 1), (cap + 1 - q * (start m s i + t))) +
   q * (∑ i : Fin b, ∑ t : Fin (J + 4 * s - start m s i + 1), (start m s i + t)) =
   (∑ i : Fin b, ∑ _t : Fin (J + 4 * s - start m s i + 1), (cap + 1)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro t _
  have hlt : start m s i + t.val ≤ J + 4 * s := by have := t.isLt; unfold start at *; omega
  have hqle : q * (start m s i + t.val) ≤ cap + 1 := (Nat.mul_le_mul_left q hlt).trans hcap
  omega
 have htot : (∑ i : Fin b, ∑ _t : Fin (J + 4 * s - start m s i + 1), (cap + 1)) =
   (b * (J + s - 2 * m + 1) + b * (b - 1)) * (cap + 1) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => J + 4 * s - start m s i + 1) b]
  change (∑ i ∈ Finset.range b, (J + 4 * s - (2 * m + 3 * s - 2 * i) + 1)) * (cap + 1) = _
  rw [uoH.uBEh J s m b hm hb]
 have hjsum : (∑ i : Fin b, ∑ t : Fin (J + 4 * s - start m s i + 1), (start m s i + t)) =
   ∑ i ∈ Finset.range b, ∑ t ∈ Finset.range (J + 4 * s - start m s i + 1), (start m s i + t) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ t : Fin (J + 4 * s - start m s i + 1), (start m s i + t)) b]
  apply Finset.sum_congr rfl; intro i _
  exact Fin.sum_univ_eq_sum_range (fun t : ℕ => start m s i + t) _
 have h6 := congrArg (6 * ·) hsplit
 rw [Nat.mul_add, htot, hjsum, ← Nat.mul_assoc, Nat.mul_comm 6 q, Nat.mul_assoc,
   uDhB m s b J hm hb] at h6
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
abbrev ACols (K:Type*) (s J T H d b:ℕ):=udC.Aux K b (auxBox s J T H d)
abbrev Eqs (K:Type*) (s J T H b:ℕ):=udC.Aux K b (testBox s J T H)
noncomputable def localSource {w W s q T:ℕ} (x:K) (y:K[X]) :
  Global K w W s q T →ₗ[K] (Fibre K)[X] where
 toFun u:=localized x y (decode (width q T) u)
 map_add' u v:=by simp only[localized,decode_add,locC,map_add,add_mul,Finset.sum_add_distrib]
 map_smul' c u:=by
  simp only[localized,uASx,locC,map_mul,mul_assoc,←Finset.mul_sum]
  rw[Algebra.smul_def]; rfl
variable {U:Type*} [AddCommGroup U] [Module K U]
variable {s J T H d b:ℕ}
noncomputable def quotient (i : ℕ) : (U × ACols K s J T H d b) →ₗ[K] Fibre K :=
 if hi:i< b then
  (comb3 (auxBox s J T H d i)).comp ((LinearMap.proj (⟨i,hi⟩:Fin b)).comp (LinearMap.snd K _ _))
 else 0
noncomputable def tests (F : (Fibre K)[X]) (a L : Fibre K) (g : U →ₗ[K] (Fibre K)[X]) :
  (U × ACols K s J T H d b) →ₗ[K] Eqs K s J T H b :=
 equations F a L (g.comp (LinearMap.fst K _ _)) quotient b (testBox s J T H)
theorem uBCb (u:U × ACols K s J T H d b) (i:ℕ) (hi:i< b) :
  Bounds (quotient i u) (s+3*i) (J+5*i-d) (T+i*H-H):=by
 apply (in_box _ _ _ _).mp
 rw[quotient,dite_eq_left hi]
 change comb3 (auxBox s J T H d i) (u.2 ⟨i,hi⟩)∈supp (auxBox s J T H d i)
 exact u6f _ _
theorem detects (F : (Fibre K)[X]) (a L : Fibre K) (g : U →ₗ[K] (Fibre K)[X])
  (v:U × ACols K s J T H d b) (hH:H≤ T) (hd:d≤ J)
  (hF:∀ j,Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG:∀ j,Bounds ((g v.1).coeff j) (s+3*j) J T)
  (zero:tests F a L g v=0):remainderConditions F a L b (g v.1) :=
 by
  let gg:=g.comp (LinearMap.fst K U (ACols K s J T H d b))
  let qq:=quotient (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
  have cov:=covered F a L gg qq v s J T H d b hH hd hF ha hL hG (uBCb v)
  exact uAhl F a L gg qq b (testBox s J T H) v cov zero
theorem unique_aux (F : (Fibre K)[X]) (a L : Fibre K) (g : U →ₗ[K] (Fibre K)[X])
  (v:U × ACols K s J T H d b) (hH:H≤ T) (hd:d≤ J) (hLne:L≠0)
  (hF:∀ j,Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG:∀ j,Bounds ((g v.1).coeff j) (s+3*j) J T)
  (zero:tests F a L g v=0) (hg:g v.1=0):v.2=0:=by
 funext i c
 let gg:=g.comp (LinearMap.fst K U (ACols K s J T H d b))
 let qq:=quotient (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
 have cov:=covered F a L gg qq v s J T H d b hH hd hF ha hL hG (uBCb v)
 have hz:=uBQc F a L hLne gg qq b (testBox s J T H) v cov zero hg i.val i.isLt
 have hq:comb3 (auxBox s J T H d i) (v.2 i)=0:=by
  simpa only [qq,quotient,dite_eq_left i.isLt,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.snd_apply] using hz
 have eq:=congrArg (extr3 (auxBox s J T H d i)) hq
 rw[uAeJ,map_zero] at eq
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
noncomputable local instance:CommRing (Fibre K):=AddMonoidAlgebra.commRing
private theorem boxed_sum {α:Type*} (B:Finset α) {r w z:ℕ} (p:α → Fibre K)
  (h:∀ i∈B,Bounds (p i) r w z):Bounds (∑ i∈B,p i) r w z:=by
 apply (in_box _ _ _ _).mp
 intro a b l ho
 rw[c3_sum]
 exact Finset.sum_eq_zero (fun i hi => (in_box _ _ _ _).mpr (h i hi) a b l ho)
def Series (p:(Fibre K)[X]) (r w z:ℕ):Prop :=
  ∀ j,Bounds (p.coeff j) (r+2*j) w z
private theorem point {r w z:ℕ} {p:Fibre K}
  (h:∀ a b l,c3 p a b l≠0 → a≤ r∧b≤ w∧l≤ z):Bounds p r w z :=
 ⟨fun a b l hn => by simpa using (h a b l hn).1,
  fun a b l hn => by simpa using (h a b l hn).2.1,
  fun a b l hn => by simpa using (h a b l hn).2.2⟩
theorem term (t w r:ℕ) (p:K[X]) (r0:ℕ) (hr:r≤ r0+2*t) :
  Series (monomial t (monomial w (monomial r p))) r0 w p.natDegree:=by
 intro j; apply point
 intro a b l h
 by_cases ht:t=j<;>by_cases hw:w=b<;>by_cases hR:r=a <;>
  simp[c3,coeff_monomial,Finsupp.single_apply,ht,hw,hR] at h
 exact ⟨by omega,by omega,le_natDegree_of_ne_zero h⟩
theorem Series.mono {p:(Fibre K)[X]} {r w z r' w' z':ℕ} (h:Series p r w z)
  (hr:r≤ r') (hw:w≤ w') (hz:z≤ z'):Series p r' w' z' :=
 fun j => (h j).mono (by omega) hw hz
theorem Series.add {p h:(Fibre K)[X]} {r w z:ℕ} (hp:Series p r w z) (hh:Series h r w z) :
  Series (p+h) r w z:=by
 intro j; rw[coeff_add]; apply (in_box _ _ _ _).mp
 intro a b l ho
 rw[c3_add,(in_box _ _ _ _).mpr (hp j) a b l ho,(in_box _ _ _ _).mpr (hh j) a b l ho,add_zero]
theorem Series.mul {p h:(Fibre K)[X]} {r w z r' w' z':ℕ} (hp:Series p r w z) (hh:Series h r' w' z') :
  Series (p*h) (r+r') (w+w') (z+z'):=by
 intro j; rw[coeff_mul]; apply boxed_sum
 intro u hu
 have eq:=Finset.HasAntidiagonal.mem_antidiagonal.mp hu
 exact ((hp u.1).mul (hh u.2)).mono (by omega) le_rfl le_rfl
theorem const (p:K[X]):Series (locC p) 0 0 p.natDegree:=by
 simpa only [locC,monomial_zero_left] using term 0 0 0 p 0 (by omega)
theorem Series.pow {p:(Fibre K)[X]} {r w z:ℕ} (hp:Series p r w z) (i:ℕ) :
  Series (p^i) (i*r) (i*w) (i*z):=by
 induction i with
 | zero => simpa [locC] using const (1:K[X])
 | succ i ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul hp
theorem linearSlope:Series (locR:LocalPoly (Polynomial K)) 1 0 0:=by
 simpa [locR,monomial_zero_left,monomial_one_one_eq_X] using term 0 0 1 (1:K[X]) 1 (by decide)
theorem ordinate:Series (locW:LocalPoly (Polynomial K)) 0 1 0:=by
 simpa [locW,monomial_zero_left,monomial_one_one_eq_X] using term 0 1 0 (1:K[X]) 0 (by decide)
theorem spatial:Series (locT:LocalPoly (Polynomial K)) 0 0 0:=by
 simpa [locT,monomial_zero_left,monomial_one_one_eq_X] using term 1 0 0 (1:K[X]) 0 (by decide)
theorem uA0J:Series (localU:LocalPoly (Polynomial K)) 0 2 0:=by
 unfold localU
 apply Series.add (by simpa using (ordinate (K:=K)).pow 2)
 have ht:=term 1 0 2 (1:K[X]) 0 (by decide)
 convert ht.mono le_rfl (by decide:0≤2) (by simp) using 1
 simp only[locR,locT,←C_mul_X_pow_eq_monomial,map_one,one_mul,pow_zero,pow_one,mul_one,map_pow]
 exact mul_comm _ _
theorem basis (x:K) (y:K[X]) (q:ℕ) (hy:y.natDegree≤ q) (k r b a:ℕ) :
  Series (udF (C x) y (k,r,b,a)) (k+r) (2*b+r) (q*(2*b+r)):=by
 have x0:Series (locC (C x)) 0 0 0:=by simpa using const (C x)
 have x2:Series (locC ((C x)^2)) 0 0 0:=by simpa [←map_pow] using const (C (x^2))
 have y2:(y^2).natDegree≤2*q:=natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hy)
 have sy:Series (locC y+locC (C x)*locR+locW) 1 1 q :=
  (((const y).mono (by decide) (by decide) hy).add ((x0.mul linearSlope).mono (by decide) (by decide) (by omega))).add
   (ordinate.mono (by decide) le_rfl (by omega))
 have sb:Series (locC (y^2)+localU) 0 2 (2*q) :=
  ((const _).mono le_rfl (by decide) y2).add (uA0J.mono le_rfl le_rfl (by omega))
 have base:=((((linearSlope (K:=K)).pow k).mul (sy.pow r)).mul ((x2.add spatial).pow a)).mul (sb.pow b)
 unfold udF
 convert base using 1<;>simp<;>ring
theorem sum (x:K) (y:K[X]) (q:ℕ) (hy:y.natDegree≤ q) {w W s J T:ℕ} (hw:0< w)
  (fc:KerDIdx w W s → K[X])
  (weight:∀ e,fc e≠0 → (fc e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T)
  (ordinate_cap:∀ e,fc e≠0 → 2*e.1.2.2.1+e.1.2.1≤ J) :
  Series (localized x y fc) s J T:=by
 intro i
 unfold localized
 rw[finsetSum_coeff]
 apply boxed_sum
 intro e _
 by_cases hz:fc e=0
 ·rw[hz]; simp only[locC,map_zero,zero_mul,coeff_zero]
  exact point (fun a b l hn => False.elim (hn (uAaB a b l)))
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
theorem uAW8 {w W s q T:ℕ} (hw:1< w) (x:K) (y:K[X]) (hy:y.natDegree≤ q)
  (u:Global K w W s q T) (j:ℕ) :
  Bounds ((localSource x y u).coeff j) (s+3*j) (W/(w-1)) T:=by
 have h:=ukd.sum (J:=W/(w-1)) (T:=T) x y q hy (by omega:0< w) (decode (width q T) u)
 have wt (e:KerDIdx w W s) (hn:decode (width q T) u e≠0) :
   (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T:=by
  have hg:=u0F (fun e:KerDIdx w W s => q*grade e.1) T u e hn
  change (decode (width q T) u e).natDegree+q*grade e.1≤ T at hg
  have he:2*e.1.2.2.1+e.1.2.1≤ grade e.1:=by unfold grade; omega
  have:=Nat.mul_le_mul_left q he; omega
 have wy (e:KerDIdx w W s) (_:decode (width q T) u e≠0):2*e.1.2.2.1+e.1.2.1≤ W/(w-1):=by
  have hh:=unw.u7P w W s hw e
  unfold grade at hh; omega
 exact (h wt wy j).mono (by omega) le_rfl le_rfl
theorem uAeL {w WF q H:ℕ} (hw:0< w) (x:K) (y:K[X]) (hy:y.natDegree≤ q)
  (fc:KerDIdx w WF 1 → K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (ordeg:∀ i,(F.coeff i).natDegree≤5) :
  Series (localized x y fc) 1 5 H:=by
 have h:=ukd.sum (J:=5) (T:=H) x y q hy hw fc
 have wt (e:KerDIdx w WF 1) (hn:fc e≠0):(fc e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ H:=by
  have hi:=uASr hw fc (heq ▸ height) e hn
  have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  omega
 have wy (e:KerDIdx w WF 1) (hn:fc e≠0):2*e.1.2.2.1+e.1.2.1≤5:=by
  have hc:coord F e=fc e:=heq ▸ coord_sum hw fc e
  have hc':coord F e≠0:=hc ▸ hn
  have h1:(F.coeff e.1.1).coeff (2*e.1.2.2.1+e.1.2.1)≠0:=by
   intro hz; apply hc'; simp[coord,hz]
  exact (le_natDegree_of_ne_zero h1).trans (ordeg _)
 exact h wt wy
theorem uAHy {w WF q H:ℕ} (hw:0< w) (x:K) (y:K[X]) (hy:y.natDegree≤ q)
  (fc:KerDIdx w WF 1 → K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (ordeg:∀ i,(F.coeff i).natDegree≤5) (j:ℕ) :
  Bounds ((localized x y fc).coeff (j+1)) (3*(j+1)) 5 H:=by
 exact (uAeL hw x y hy fc F heq height ordeg (j+1)).mono (by omega) le_rfl le_rfl
end ProximityPrize.SubmissionBinaryLower.umH
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAYJ
open Polynomial ufW udC ueF ukd
set_option maxHeartbeats 1000000
variable {K:Type*} [Field K]
end ProximityPrize.SubmissionBinaryLower.uAYJ
end
end
end
