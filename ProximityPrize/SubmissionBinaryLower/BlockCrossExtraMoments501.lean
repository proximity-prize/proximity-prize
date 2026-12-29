import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.HighFactor6410
import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.udC
def ugH (s J T H i:ℕ):=box (s+2*i) (J+5*i) (T+i*H)
def ugN (s J T H d i:ℕ):=box (s+2*i) (J+5*i-d) (T+i*H-H)
end ProximityPrize.SubmissionBinaryLower.udC
namespace ProximityPrize.SubmissionBinaryLower.ueF
open Polynomial ufW udC
set_option maxHeartbeats 1200000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
variable {U:Type*} [AddCommGroup U] [Module K U]
theorem uAsc (F:(Fibre K)[X]) (a L:Fibre K)
  (g:U →ₗ[K] (Fibre K)[X]) (Q:ℕ->U →ₗ[K] Fibre K) (u:U)
  (mR J T H d b:ℕ) (hT:H<= T) (hd:d<= J)
  (hF: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG: ∀ j,Bounds ((g u).coeff j) (mR+2*j) J T)
  (hQ: ∀ i< b,Bounds (Q i u) (mR+2*i) (J+5*i-d) (T+i*H-H)):
  ∀ i< b,errorTerm F a L g Q i u∈supp (ugH mR J T H i):=by
 have step (i:ℕ) (hi:i<= b) (j:ℕ):
   Bounds ((layer F a g Q i u).coeff j) (mR+2*(i+j)) (J+5*i) (T+i*H):=by
  induction i generalizing j with
  | zero=> simpa [layer] using hG j
  | succ i ih=>
   have ha':=ha.mul (ih (by omega) (j+1))
   have hf':=(hF j).mul (hQ i (by omega))
   change Bounds (((C a*(layer F a g Q i u)-F*C (Q i u)).divX).coeff j) _ _ _
   rw[coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C]
   apply (ha'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)).sub
   apply hf'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)
 intro i hi
 apply (in_box _ _ _ _).mpr
 have one:=step i hi.le 0
 have two:=hL.mul (hQ i hi)
 change Bounds (((layer F a g Q i u).coeff 0)-L*(Q i u)) _ _ _
 apply (one.mono (by omega) le_rfl le_rfl).sub
 exact two.mono (by omega) (by omega) (by omega)
end ProximityPrize.SubmissionBinaryLower.ueF
namespace ProximityPrize.SubmissionBinaryLower.ug8
open Polynomial ufW ubi ubw uck uf8
open ucz udC ueF ukL
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Fibre K):=AddMonoidAlgebra.commRing
abbrev ut0 (K:Type*) (s J T H d b:ℕ):=udC.Aux K b (ugN s J T H d)
abbrev Eqs49 (K:Type*) (s J T H b:ℕ):=udC.Aux K b (ugH s J T H)
variable {U:Type*} [AddCommGroup U] [Module K U]
variable {s J T H d b:ℕ}
noncomputable def u8J (i:ℕ):(U × ut0 K s J T H d b) →ₗ[K] Fibre K:=
 if hi:i< b then
  (comb3 (ugN s J T H d i)).comp ((LinearMap.proj (⟨i,hi⟩:Fin b)).comp (LinearMap.snd K _ _))
 else 0
noncomputable def urh (F:(Fibre K)[X]) (a L:Fibre K) (g:U →ₗ[K] (Fibre K)[X]):
  (U × ut0 K s J T H d b) →ₗ[K] Eqs49 K s J T H b:=
 equations F a L (g.comp (LinearMap.fst K _ _)) u8J b (ugH s J T H)
theorem uAkp (u:U × ut0 K s J T H d b) (i:ℕ) (hi:i< b):
  Bounds (u8J i u) (s+2*i) (J+5*i-d) (T+i*H-H):=by
 apply (in_box _ _ _ _).mp
 rw[u8J,dite_eq_left hi]
 change comb3 (ugN s J T H d i) (u.2 ⟨i,hi⟩)∈supp (ugN s J T H d i)
 exact u6f _ _
theorem uAS7 (F:(Fibre K)[X]) (a L:Fibre K) (g:U →ₗ[K] (Fibre K)[X])
  (v:U × ut0 K s J T H d b) (hH:H<= T) (hd:d<= J)
  (hF: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG: ∀ j,Bounds ((g v.1).coeff j) (s+2*j) J T)
  (zero:urh F a L g v=0):remainderConditions F a L b (g v.1):=
 by
  let gg:=g.comp (LinearMap.fst K U (ut0 K s J T H d b))
  let qq:=u8J (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
  have cov:=uAsc F a L gg qq v s J T H d b hH hd hF ha hL hG (uAkp v)
  exact uAhl F a L gg qq b (ugH s J T H) v cov zero
theorem uAP6 (F:(Fibre K)[X]) (a L:Fibre K) (g:U →ₗ[K] (Fibre K)[X])
  (v:U × ut0 K s J T H d b) (hH:H<= T) (hd:d<= J) (hLne:L≠0)
  (hF: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG: ∀ j,Bounds ((g v.1).coeff j) (s+2*j) J T)
  (zero:urh F a L g v=0) (hg:g v.1=0):v.2=0:=by
 funext i c
 let gg:=g.comp (LinearMap.fst K U (ut0 K s J T H d b))
 let qq:=u8J (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
 have cov:=uAsc F a L gg qq v s J T H d b hH hd hF ha hL hG (uAkp v)
 have hz:=uBQc F a L hLne gg qq b (ugH s J T H) v cov zero hg i.val i.isLt
 have hq:comb3 (ugN s J T H d i) (v.2 i)=0:=by
  simpa only [qq,u8J,dite_eq_left i.isLt,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.snd_apply] using hz
 have eq:=congrArg (extr3 (ugN s J T H d i)) hq
 rw[uAeJ,map_zero] at eq
 exact congrFun eq c
end ProximityPrize.SubmissionBinaryLower.ug8
namespace ProximityPrize.SubmissionBinaryLower.umH
open Polynomial ubi ubw ucK uck uf8
open ucz udC ueF ug8 ukd
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K] [CharP K 2]
theorem uAW9 {w W s q T:ℕ} (hw:1< w) (x:K) (y:K[X]) (hy:y.natDegree<= q)
  (u:Global K w W s q T) (j:ℕ):
  Bounds ((localSource x y u).coeff j) (s+2*j) (W/(w-1)) T:=by
 have h:=ukd.sum (J:=W/(w-1)) (T:=T) x y q hy (by omega:0< w) (decode (width q T) u)
 have wt (e:KerDIdx w W s) (hn:decode (width q T) u e≠0):
   (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<= T:=by
  have hg:=u0F (fun e:KerDIdx w W s=> q*grade e.1) T u e hn
  change (decode (width q T) u e).natDegree+q*grade e.1<= T at hg
  have he:2*e.1.2.2.1+e.1.2.1<= grade e.1:=by unfold grade;omega
  have:=Nat.mul_le_mul_left q he;omega
 have wy (e:KerDIdx w W s) (_:decode (width q T) u e≠0):2*e.1.2.2.1+e.1.2.1<= W/(w-1):=by
  have hh:=unw.u7P w W s hw e
  unfold grade at hh;omega
 exact (h wt wy j).mono (by omega) le_rfl le_rfl
end ProximityPrize.SubmissionBinaryLower.umH
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw uck uf8
open ucK ueF ug8 ucF
open udC
open scoped BigOperators
variable {K:Type} [Field K] [CharP K 2]
theorem uAlw {a:K[X][X]} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  {w W s q T J:ℕ} (hw:1< w) (x:K) (y:K[X]) (hy:y.natDegree<= q)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)-> K) (j:ℕ):
  Bounds ((localSource x y (gradedNative a w W s q T J u)).coeff j) (s+2*j) (J+s) T:=by
 let v:=gradedNative a w W s q T J u
 have hw0:0< w:=by omega
 have h:=ukd.sum (J:=J+s) (T:=T) x y q hy hw0 (decode (width q T) v)
 have wt (e:KerDIdx w W s) (hn:decode (width q T) v e≠0):
   (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<= T:=by
  have hg:=u0F (fun e:KerDIdx w W s=> q*uck.grade e.1) T v e hn
  change (decode (width q T) v e).natDegree+q*uck.grade e.1<= T at hg
  have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  unfold uck.grade at hg
  omega
 have wy (e:KerDIdx w W s) (hn:decode (width q T) v e≠0):
   2*e.1.2.2.1+e.1.2.1<= J+s:=by
  have identity:coord (gradedSource a w W s q T J u) e=decode (width q T) v e:=by
   rw[<-u8S an ab w W s q T J hw u]
   change coord (∑ e',cC (decode (width q T) v e')*ucS e'.1) e=_
   exact coord_sum hw0 _ _
  by_contra! he
  apply hn
  rw[<-identity]
  unfold coord
  rw[uAzc a w W s q T J hw0 u _ _ he,coeff_zero]
 exact (h wt wy j).mono (by omega) le_rfl le_rfl
end ProximityPrize.SubmissionBinaryLower.udR
section
set_option maxHeartbeats 650000
namespace ProximityPrize.SubmissionBinaryLower.umH.Sharp
open Polynomial ufW ucV ubi ubw ucq
open ucz udC ueF ucK
noncomputable section
variable {K:Type*} [Field K] [CharP K 2]
local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
local instance:CommRing (Fibre K):=AddMonoidAlgebra.commRing
local instance:CommRing ((Fibre K)[X]):=AddMonoidAlgebra.commRing
local notation (priority := high) "X" => Polynomial.X
local notation "A" => Polynomial K
local notation "U" => LocalPoly (Polynomial K)
def Paid (p:U):Prop:= ∀ j,WtLE 1 0 0 j (p.coeff j)
lemma Paid.add {p q:U} (a:Paid p) (b:Paid q):Paid (p+q):=by
 intro j u v l h
 rw[coeff_add,c3_add] at h
 by_cases z:c3 (p.coeff j) u v l=0
 ·rw[z,zero_add] at h;exact b j u v l h
 exact a j u v l z
lemma Paid.mul {p q:U} (a:Paid p) (b:Paid q):Paid (p*q):=by
 intro j u v l h
 rw[coeff_mul,c3_sum] at h
 by_contra ht
 apply h
 apply Finset.sum_eq_zero
 intro r hr
 have ht':=Finset.HasAntidiagonal.mem_antidiagonal.mp hr
 by_contra hn
 exact ht (((a r.1).mul (b r.2) u v l hn).trans ht'.le)
lemma paidC (a:A):Paid (locC a):=by
 intro j u v l h
 by_cases hz:u=0
 ·simp[hz]
 exfalso
 apply h
 by_cases hj:j=0<;>by_cases hv:v=0<;>simp[locC,c3,coeff_C,hj,hv,hz]
lemma paidW:Paid (locW:U):=by
 intro j u v l h
 by_cases hz:u=0
 ·simp[hz]
 exfalso
 apply h
 by_cases hj:j=0<;>by_cases hv:1=v<;>simp[locW,c3,coeff_C,coeff_X,coeff_one,hj,hv,hz]
lemma paidX:Paid (X:U):=by
 intro j u v l h
 by_cases hz:u=0
 ·simp[hz]
 exfalso
 apply h
 by_cases hj:1=j<;>by_cases hv:v=0<;>simp[c3,coeff_one,coeff_X,hj,hv,hz]
lemma paidXR:Paid (X*locR:U):=by
 intro j u v l h
 have eq:(X*locR:U).coeff j=if j=1 then C X else 0:=by
  rw[mul_comm];exact coeff_C_mul_X _ _
 rw[eq] at h
 split_ifs at h with hj
 ·by_cases hv:v=0
  ·by_cases hu:1=u
   ·simp[hj,<-hu]
   simp[c3,coeff_C,coeff_X,hv,hu] at h
  simp[c3,coeff_C,hv] at h
 simp[c3] at h
lemma Paid.pow {p:U} (a:Paid p) (n:ℕ):Paid (p^n):=by
 induction n with
 | zero=> simpa [locC] using paidC (1:A)
 | succ n ih=> rw[pow_succ];exact ih.mul a
lemma paid_poly {R:Type*} [CommRing R] (f:R →+* U) (x:U)
  (h: ∀u,Paid (f u)) (hx:Paid x) (g:R[X]):
  Paid (eval₂RingHom f x g):=by
 induction g using Polynomial.induction_on with
 | C a=> simpa using h a
 | add p q hp hq=> rw[map_add];exact hp.add hq
 | monomial n a _=>
  rw[map_mul,map_pow]
  simpa using (h a).mul (hx.pow (n+1))
def bi (x:K) (y:A):BiPoly A →+* U:=
 eval₂RingHom (eval₂RingHom ((C.comp C).comp C) (locC (C x)+X)) (locC y+locW+X*locR)
def contact (x:K) (y:A):ContactPoly A →+* U:=
 eval₂RingHom (bi x y) locR
lemma paid_bi (x:K) (y:A) (p:BiPoly A):Paid (bi x y p):=by
 unfold bi
 apply paid_poly
 ·intro u
  apply paid_poly
  ·intro v
   exact paidC v
  exact (paidC (C x)).add paidX
 exact ((paidC y).add paidW).add paidXR
lemma uCee (x:K) (y:A) (F:ContactPoly A)
  (slope:F.natDegree=1) (bad:evalXAt (F.coeff 1) x=0):
  Paid (contact x y F):=by
 have div:C (X-C (C x))∣F.coeff 1:=by
  rw[C_dvd_iff_dvd_coeff]
  intro k
  apply Polynomial.dvd_iff_isRoot.mpr
  have hh:=congrArg (fun p:Polynomial A=> p.coeff k) bad
  simpa [evalXAt,coeff_map,IsRoot.def] using hh
 obtain ⟨p,hp⟩:=div
 have cv:bi x y (C (X-C (C x)))=X:=by
  simp[bi,locC]
 have eq:contact x y F=bi x y (F.coeff 0)+bi x y p*(X*locR):=by
  unfold contact
  rw[coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range' _ (show F.natDegree<2 by omega)]
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
  rw[hp,map_mul,cv]
  ring
 rw[eq]
 exact (paid_bi _ _ _).add ((paid_bi _ _ _).mul paidXR)
lemma uCBw (x:K) (y:A) (e:ℕ×ℕ×ℕ×ℕ):
  expand (Fibre K) 2 (udF (C x) y e)=contact x y (ucS e):=by
 have xc:contact x y cX=locC (C x)+X:=by simp[contact,bi,cX]
 have yc:contact x y cY=locC y+locW+X*locR:=by simp[contact,bi,cY]
 have rc:contact x y cR=locR:=by simp[contact,cR]
 have twice:(2:U)=0:=CharP.cast_eq_zero _ 2
 have h1:contact x y (cY+cX*cR)=locC y+locC (C x)*locR+locW:=by
  rw[map_add,map_mul,yc,xc,rc,add_mul]
  calc
   _=locC y+locC (C x)*locR+locW+2*(X*locR):=by ring
   _=_:=by rw[twice,zero_mul,add_zero]
 have h2:contact x y (cX^2)=locC (C x^2)+X^2:=by
  rw[map_pow,xc,add_sq,twice,zero_mul,zero_mul,add_zero]
  simp[locC]
 have h3:contact x y (cY^2)=locC (y^2)+(locW^2+X^2*locR^2):=by
  rw[map_pow,yc,add_sq,twice,zero_mul,zero_mul,add_zero,add_sq,twice,
   zero_mul,zero_mul,add_zero,mul_pow,add_assoc]
  simp[locC]
 unfold ucS udF
 conv_rhs=> rw[map_mul,map_mul,map_mul,map_pow,rc,map_pow,h1,map_pow,h2,map_pow,h3]
 simp only[localU,locT,locR,locW,locC,map_add,map_mul,map_pow,expand_C,expand_X]
lemma expanded {w WF:ℕ} (x:K) (y:A) (fc:KerDIdx w WF 1-> A):
  expand (Fibre K) 2 (localized x y fc)=contact x y (∑ e,cC (fc e)*ucS e.1):=by
 unfold localized
 rw[map_sum,map_sum]
 apply Finset.sum_congr rfl
 intro e _
 rw[map_mul,map_mul,uCBw]
 simp[locC,cC,contact,bi]
theorem uAHz {w WF q H:ℕ} (hw:0< w) (x:K) (y:A) (hy:y.natDegree<= q)
  (fc:KerDIdx w WF 1->A) (F:ContactPoly A)
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (ordeg:∀i,(F.coeff i).natDegree<=5) (slope:F.natDegree=1)
  (bad:evalXAt (F.coeff 1) x=0) (j:ℕ):
  Bounds ((localized x y fc).coeff (j+1)) (2*(j+1)) 5 H:=by
 have h:=uAHy hw x y hy fc F heq height ordeg j
 refine ⟨?_,h.ordinate,h.seed⟩
 have hh:=uCee x y F slope bad (2*(j+1))
 rw[heq,<-expanded,coeff_expand_mul' (by decide:0<2)] at hh
 exact hh
end
end ProximityPrize.SubmissionBinaryLower.umH.Sharp
end
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
section
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
abbrev ud7 (B:Type*) (s JB T H:ℕ) (depth degree:B->ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(ugN s JB T H (degree i) j.val)
abbrev ud2 (B:Type*) (s JB T H:ℕ) (depth:B->ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(ugH s JB T H j.val)
theorem uCPN {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<= s) (hH:H<= T) (hJB:W/(w-1)<= JB\/J+s<= JB)
  (x:I-> K) (y:I-> K[X]) (hy:∀ i,(y i).natDegree<= q)
  (orders primaryOrder:I->ℕ) (reg:R-> I) (bad:B-> I) (regularDepth regularPrimary:R->ℕ) (exceptionalDepth:B->ℕ)
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B-> Fibre K) (db:B->ℕ)
  (hd:∀ i,db i<= JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)))+
    Fintype.card (ud2 B s JB T H exceptionalDepth)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) /\
   (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)-> K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ud7 B s JB T H exceptionalDepth db-> K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)-> ubo.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)-> K) :=
  LinearMap.pi (fun i =>
   (ubo.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ut0 K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs49 K s JB T H (exceptionalDepth i) :=
  (ug8.urh (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ud2 B s JB T H exceptionalDepth-> K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod BRows)
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  umH.Sharp.uAHz (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
 have unique:∀ u,rows u=0 -> out u=0 -> u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (gradedNative d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (gradedNative d w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.uAP6 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)-> ubo.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)-> K)×(ud2 B s JB T H exceptionalDepth-> K)))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)-> K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 obtain ⟨co,inj⟩:=uAFj dn dp w W s q T J hw F hirr.ne_zero slope inv cap
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAEv rows out _ co inj unique sz
 let U':=gradedNative d w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=uAFk dn dp w W s q T J hw F hirr hirrK slope inv u notBad
 have cap':=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
 ·exact uyy primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact ubo.tests_zero F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   ·exact (uAW9 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   ·exact (uAlw dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact ug8.uAS7 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem uCPR {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<= s) (hH:H<= T) (hJB:W/(w-1)<= JB\/J+s<= JB)
  (x:I-> K) (y:I-> K[X]) (hy:∀ i,(y i).natDegree<= q)
  (orders primaryOrder:I->ℕ) (reg:R-> I) (bad:B-> I) (regularDepth:R->ℕ) (exceptionalDepth:B->ℕ)
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B-> Fibre K) (db:B->ℕ)
  (hd:∀ i,db i<= JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
    Fintype.card (ud2 B s JB T H exceptionalDepth)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) /\
   (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)) :=
 uCPN hw hs hH hJB x y hy orders primaryOrder reg bad regularDepth
  (fun r => primaryOrder (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
  cap fdeg ord exactOrd a L db hd hLne ha hL bad0 surplus
end
section
open ucK uck ucz ubo ujb
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem uATn (n:ℕ) (h:n<=5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem uti {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1<= s) (hH:H<= T) (hJB:W/(w-1)<= JB\/J+s<= JB)
  (x:I↪K) (y:I-> K[X]) (reg:R-> I) (ex:E-> I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
  (mark: ∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:KerDIdx w WF 1-> K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F<= WF) (hwf:w-1<= WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (hirrK:Irreducible (liftCRat F))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree<= q)
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E-> Fibre K) (db:E->ℕ)
  (hd: ∀ i,db i<= JB) (hLne: ∀ i,L i≠0)
  (er5: ∀ i,er i<=5) (hL: ∀ i,Bounds (L i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (bad0: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (ud2 E s JB T H be)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E s JB T H be db)):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<= J+4*s /\
   excluded.card<= Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q' w+2*depth*regularSites.card<= W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) /\
   ∀ z∉excluded,∀ (P:K[X]) (fits:Finset I),P.natDegree<= w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=uCPR hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=> (X:Fibre K)^er i) L db hd hLne
  (fun i=> uATn (er i) (er5 i)) hL bad0 surplus
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<= J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 exact urR hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v proper bound primary rtests L exForm etests
end
end ProximityPrize.SubmissionBinaryLower.uda
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ubY
open ucZ ucK ucz umH ucV
open ubx (A linePow ufs)
open ukA (uep)
open ukB (usp u06)
open udD (G_val u8Y uxs
 uqg uvk)
open ueK (exceptional leading leading_ne usK ura uqz)
open uwP (pivot uAWC uAWB)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem uDcw {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
  (lo:5242874<= f.WF) (hi:f.WF<=5872020) (seed:wYZ q f.F<=1902)
  (height:mixed q f.F<=124*q)
  (S:Finset K) (P:K-> K[X]) (Az:K-> Finset I)
  (pd: ∀ z∈S,(P z).natDegree<= wY)
  (van: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (pa: ∀ z∈S,A<=(Az z).card)
  (agree: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i):
  S.card<=19020+2097152*(124*q)\/
   236160+2*(Finset.univ.filter fun i=>f.k i=3).card<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1:=by
 classical
 let f₀:=f.F.coeff 0
 let f₁:=f.F.coeff 1
 have ne:f₁≠0:=by
  change f.F.coeff 1≠0
  rw[<-f.slope,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 obtain ⟨_,_,rel⟩:=u06 f.F f.lifted f.slope (by rw[f.quartic];decide)
 rw[f.quartic] at rel
 let R:=resultant f₀ f₁ 5 4
 have Rn:R≠0:=u8Y (f.degree 0) f.quartic ne rel
 have h0: ∀ j a,((f₀.coeff j).coeff a).natDegree<=1902:=fun j a=> unG seed 0 j a
 have h1: ∀ j a,((f₁.coeff j).coeff a).natDegree<=1902:=fun j a=> unG seed 1 j a
 let B₂:=S.filter fun z=> (uep f₁ z).natDegree≠4
 let B₃:=S.filter fun z=> R.map (evalRingHom z)=0
 have c₂:B₂.card<=1902:=by
  simpa only [B₂,show f₁.natDegree=4 from f.quartic] using uxs f₁ ne h1 S
 have c₃:B₃.card<=9*1902:=uqg R Rn
  (uvk f₀ f₁ 5 4 1902 h0 h1) S
 let sites:=Finset.univ.filter fun i=>f.k i=3
 let B₄:=sites.biUnion fun i=>S.filter fun z=>(leading f i).eval z=0
 have c₄:B₄.card<=2097152*(124*q):=by
  have h:sites.card<=2097152:=by
   have h0:=Finset.card_le_univ sites
   rw[BinaryIRSProfile.card_index] at h0
   exact h0
  exact (ueK.uBFo f height sites
   (fun i hi=>uqz f i (Finset.mem_filter.mp hi).2) S).trans
    (Nat.mul_le_mul_right _ h)
 by_cases inside:S ⊆ B₂ ∪ B₃ ∪ B₄
 ·have card:=(Finset.card_le_card inside).trans (Finset.card_union_le _ _)
  have sum:=Finset.card_union_le B₂ B₃
  left
  omega
 right
 obtain ⟨z,mem,absent⟩:=Finset.not_subset.mp inside
 simp only [Finset.mem_union, not_or] at absent
 have out₂:z∉B₂:=absent.1.1
 have out₃:z∉B₃:=absent.1.2
 have out₄:z∉B₄:=absent.2
 simp only [B₄,Finset.mem_biUnion,Finset.mem_filter] at out₄
 have forced (i:I) (hi:i∈sites):i∈Az z:=by
  have good:(leading f i).eval z≠0:=fun h=>out₄ ⟨i,hi,mem,h⟩
  exact (agree z mem i).mpr (ura f i (Finset.mem_filter.mp hi).2 z good (P z) (van z mem))
 have quart:(uep f₁ z).natDegree=4:=by
  by_contra h
  exact out₂ (Finset.mem_filter.mpr ⟨mem,h⟩)
 have hzR:R.map (evalRingHom z)≠0:=fun e=> out₃ (Finset.mem_filter.mpr ⟨mem,e⟩)
 have r:resultant (uep f₀ z) (uep f₁ z) 5 4≠0:=by
  have e:=resultant_map_map f₀ f₁ 5 4 (Polynomial.mapRingHom (evalRingHom z))
  change (resultant f₀ f₁ 5 4).map (evalRingHom z)≠0 at hzR
  rw[<-Polynomial.coe_mapRingHom,<-e] at hzR
  simpa only [uep] using hzR
 let fit: ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=
  fun i hi=> (agree z mem i).mp hi
 let d:=ujV.uAHl f lo hi z (P z) (Az z)
  (pd z mem) (pa z mem) fit (van z mem) quart r
 let D:=d.val
 have wt:D.W_F=f.WF:=d.property.1
 have counts:D.n0=ucg.count f.k 0/\D.n1=ucg.count f.k 1:=by
  unfold ubN.n0 ubN.n1 ucg.count
  rw[show D.k=f.k from d.property.2.1]
  exact ⟨rfl,rfl⟩
 have a3:sites.card<=D.a3:=by
  unfold ubN.a3
  rw[show D.k=f.k from d.property.2.1,show D.Az=Az z from d.property.2.2.2.2]
  exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr
   ⟨forced i hi,le_of_eq (Finset.mem_filter.mp hi).2.symm⟩)
 change 236160+2*sites.card<=_
 have z0:=D.u9z
 have z1:=D.a_le_n
 have z2:=D.uAZT
 have z3:1476820<=D.Az.card:=by rw[show D.Az=Az z from d.property.2.2.2.2];exact pa z mem
 change D.a1+3*D.a2+5*D.a3<=D.W_F-1048575+1 at z2
 omega
end ProximityPrize.SubmissionBinaryLower.ucb
section
namespace ProximityPrize.SubmissionBinaryLower.usg
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucz ueS ubt
open udH udR
open ucF (cut)
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
def depth (k:ℕ):ℕ:=
 if k=0 then 1678 else if k=1 then 1464 else if k=2 then 1250 else 1468
def sourceWeight (t v profile:ℕ):ℕ:=3752004239+791*v-214*t-214*min 8300 (3*(profile-541200)/10)
noncomputable def orderCount (k:I->ℕ) (j:ℕ):ℕ:=
 (Finset.univ.filter fun i=> k i=j).card
theorem uoZ (t v profile:ℕ) (ht:t<=629145):
  (sourceWeight t v profile:ℤ)=3752004239-214*((min 8300 (3*(profile-541200)/10):ℕ):ℤ)-214*(t:ℤ)+791*(v:ℤ):=by
 unfold sourceWeight
 omega
private theorem uj1 (w s n:ℕ):
  moments w s n =
   (affineMoments w s n n 0,affineMoments w s n n 1,
    affineMoments w s n n 3,affineMoments w s n n 4):=by
 have hterm: ∀ d∈Finset.range n,
   momentsAt w s d =
    (ukP w s n d 0,ukP w s n d 1,
     ukP w s n d 3,ukP w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have hcut:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,hcut]
  have hch:uqr w s n d=gradeCharge w s d:=by
   simp[uqr,usn,gradeCharge,hcut,hdw,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,ukP,hdw,hch]
 have h1:(moments w s n).1=affineMoments w s n n 0:=by
  unfold moments affineMoments
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
  unfold moments affineMoments
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 ext<;>assumption
private theorem uut:
  rankKerD 1678 518=1258408978/\localMoment 1678 518=1636390727935:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuu:
  rankKerD 1464 518=938430935/\localMoment 1464 518=0xfd46abf3f3:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuv:
  rankKerD 1250 518=665943344/\localMoment 1250 518=678286115751:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuw:
  rankKerD 1468 518=943976293/\localMoment 1468 518=0xff5a0fbbcb:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuH:
  rankKerD 1678 517=1256326917/\localMoment 1678 517=1633217016699:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuI:
  rankKerD 1463 517=935529287/\localMoment 1463 517=0xfc446e1878:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuJ:
  rankKerD 1248 517=662574532/\localMoment 1248 517=673730884559:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem uuK:
  rankKerD 1465 517=938292996/\localMoment 1465 517=0xfd4ce3ac16:=
 ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private def localCost (q T H k:ℕ):ℤ:=
 (rankKerD (depth k) 518:ℤ)*((T:ℤ)+1)-q*localMoment (depth k) 518 -
  ((rankKerD (depth k-k) 517:ℤ)*((T:ℤ)-H+1) -
   q*localMoment (depth k-k) 517)
private def groupedCost (q T H:ℕ) (n₀ n₁ v:ℤ):ℤ:=
 let c:=localCost q T H 2
 2097152*c+n₀*(localCost q T H 0-c)+n₁*(localCost q T H 1-c) +
  v*(localCost q T H 3-c)
private theorem u2F (q T H:ℕ) (k:I->ℕ) (cap: ∀ i,k i<=3):
  (∑ i,localCost q T H (k i)) =
   groupedCost q T H (orderCount k 0) (orderCount k 1) (orderCount k 3):=by
 let c:=localCost q T H 2
 have term (i:I):
   localCost q T H (k i) =
   c+(if k i=0 then localCost q T H 0-c else 0) +
    (if k i=1 then localCost q T H 1-c else 0) +
    (if k i=3 then localCost q T H 3-c else 0):=by
  have hk:=cap i
  interval_cases k i<;>simp[c]
 simp only[term,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryIRSProfile.card_index,
  orderCount,groupedCost,c]
 rfl
namespace Low35
private theorem u3A:
  affineMoments 1048575 518 3448 519 =
   ![134940,46599280,0,48862816726360,0x437c3bdd99cb62,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem source_mid:
  affineMoments 1048575 518 3448 3447 =
   ![1653108,3056368072,0,0xb62c6cd85f220,0x66e05381a4e1408a,0,0,0]:=by
 apply udB 1048575 518 3448 519 1464 0 518 0 519 0 0 (by decide) _ _ u3A
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u3B:
  affineMoments 1048575 518 3448 3448 =
   ![1653626,3058153618,0,0xb647aba08a847,0x66f7412738e3e7ab,0,0,0]:=by
 rw[show (3448:ℕ)=3447+1 by decide,momentsNext,source_mid]
 decide +kernel
private theorem ufc:
  moments 1048575 518 3448 =
   (1653626,3058153618,0xb647aba08a847,0x66f7412738e3e7ab):=by
 rw[uj1,u3B];rfl
private theorem u1n:
  affineMoments 1048575 517 3443 518 =
   ![134421,46330438,0,48580915860631,0x42f76cda4d34dc,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uAEH:
  affineMoments 1048575 517 3443 3442 =
   ![1647591,3041651184,0,0xb54bdd107d627,0x663b54757c51ac60,0,0,0]:=by
 apply udB 1048575 517 3443 518 1462 0 517 0 518 0 0 (by decide) _ _ u1n
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u1o:
  affineMoments 1048575 517 3443 3443 =
   ![1648108,3043430698,0,0xb5670448aa5e3,0x665225ca911eba18,0,0,0]:=by
 rw[show (3443:ℕ)=3442+1 by decide,momentsNext,uAEH]
 decide +kernel
private theorem ufa:
  moments 1048575 517 3443 =
   (1648108,3043430698,0xb5670448aa5e3,0x665225ca911eba18):=by
 rw[uj1,u1o];rfl
private def sourceDimension (q T:ℕ) (W:ℤ):ℤ:=
 (W+1)*(((T:ℤ)+1)*1653626-q*3058153618) -
  (((T:ℤ)+1)*0xb647aba08a847-q*0x66f7412738e3e7ab)
private def cofactorDimension (q T H:ℕ) (W WF:ℤ):ℤ:=
 (W-WF+2)*(((T:ℤ)-H+1)*1648108-q*3043430698) -
  (((T:ℤ)-H+1)*0xb5670448aa5e3-q*0x665225ca911eba18)
private def margin (q H:ℕ) (W WF n₀ n₁ v:ℤ):ℤ:=
 let T:=2382019*q
 sourceDimension q T W-cofactorDimension q T H W WF-2*groupedCost q T H n₀ n₁ v
private theorem uuN (q:ℕ) (hq:q=1\/q=2) (upper:Bool)
  (t n₀ n₁ v:ℕ) (hvCap:v<=94168) (lower:0<=t) (gap:541200+0*v<=t+4*n₀+2*n₁):
  0 < margin q ((if upper then 42 else 0)*q)
   ((3752004239-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))-214*(t:ℤ)+791*(v:ℤ)) ((t:ℤ)+5242874) n₀ n₁ v:=by
 have hl:(0:ℤ)<=(t:ℤ):=by exact_mod_cast lower
 have hg:541200+0*(v:ℤ)<=(t:ℤ)+4*(n₀:ℤ)+2*(n₁:ℤ):=by
  exact_mod_cast gap
 have hn₀:0<=(n₀:ℤ):=by positivity
 have hn₁:0<=(n₁:ℤ):=by positivity
 have hv:0<=(v:ℤ):=by positivity
 have vhigh:(v:ℤ)<=94168:=by exact_mod_cast hvCap
 have band: 5*(3752004239-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))>=
   5*3752004239-321*((t:ℤ)+4*n₀+2*n₁-541200):=by omega
 have minBand: (3750228039:ℤ)<=3752004239-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ):=by omega
 generalize (3752004239-214*((min 8300 (3*((t+4*n₀+2*n₁)-541200)/10):ℕ):ℤ))=W at band minBand ⊢
 rcases hq with rfl | rfl<;>cases upper <;>
  norm_num[margin,sourceDimension,cofactorDimension,groupedCost,localCost,depth,
   uut.1,uut.2,uuu.1,uuu.2,uuv.1,
   uuv.2,uuw.1,uuw.2,uuH.1,uuH.2,
   uuI.1,uuI.2,uuJ.1,uuJ.2,
   uuK.1,uuK.2] <;>
  linarith only[hl,hg,hn₀,hn₁,hv,vhigh,band,minBand]
private theorem u2O (q H:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (t n₀ n₁ v:ℕ) (ht:t<=629145) (hvCap:v<=94168) (lower:0<=t) (gap:541200+0*v<=t+4*n₀+2*n₁):
  0 < margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v:=by
 let M:=fun H=> margin q H (sourceWeight t v (t+4*n₀+2*n₁)) (t+5242874:ℕ) n₀ n₁ v
 have p0:0<M 0:=by
  simpa only [M,uoZ t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,Bool.false_eq_true,
   ite_false,zero_mul] using uuN q hq false t n₀ n₁ v hvCap lower gap
 have p1:0<M (42*q):=by
  simpa only [M,uoZ t v (t+4*n₀+2*n₁) ht,Nat.cast_add,Nat.cast_ofNat,ite_true] using
   uuN q hq true t n₀ n₁ v hvCap lower gap
 have eq:(42*(q:ℤ))*M H =
   (42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  unfold M margin sourceDimension cofactorDimension groupedCost localCost
  push_cast
  ring
 have h₀:0<=42*(q:ℤ)-H:=by omega
 have h₁:0<=(H:ℤ):=by positivity
 have hp:0<42*(q:ℤ):=by omega
 have hR:0<(42*(q:ℤ)-H)*M 0+(H:ℤ)*M (42*q):=by
  rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with h | h
  ·exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ p0.le) (mul_pos h p1)
  ·exact add_pos_of_pos_of_nonneg (mul_pos h p0) (mul_nonneg h₁ p1.le)
 have hpM:0<(42*(q:ℤ))*M H:=by rw[eq];exact hR
 exact pos_of_mul_pos_right hpM hp.le
private theorem upv (W q T:ℕ) (hW:1048575*3447<=W) (r:q*3447<=T+1):
  (linearDimension 1048575 W 518 q T 3447 1:ℤ)=sourceDimension q T W:=by
 have h:=ulF 1048575 W 518 q T 3447 1 (by decide) (by decide) hW r
 dsimp only at h
 rw[ufc] at h
 dsimp only at h
 zify at h
 unfold sourceDimension
 linear_combination h
private theorem upn (W WF q T H:ℕ) (hWF:WF<=W) (hT:H<=T)
  (hW:1048575*3442<=W-WF) (r:q*3442<=T-H+1):
  (linearDimension 1048575 (W-WF) 517 q (T-H) 3442 2:ℤ) =
   cofactorDimension q T H W WF:=by
 have h:=ulF 1048575 (W-WF) 517 q (T-H) 3442 2
  (by decide) (by decide) hW r
 dsimp only at h
 rw[ufa] at h
 dsimp only at h
 zify [hWF,hT] at h
 unfold cofactorDimension
 linear_combination h
theorem u24 (q H WF:ℕ) (hq:q=1\/q=2) (height:H<=42*q)
  (lo:5242874<=WF) (hl:5242874<=WF) (hi:WF<5872020) (k:I->ℕ) (cap: ∀ i,k i<=3)
  (hvCap:orderCount k 3<=94168)
  (gap:541200+0*orderCount k 3<=WF-5242874+4*orderCount k 0+2*orderCount k 1):
  let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
  let T:=2382019*q
  (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
    Fintype.card (TotalSlots wY (W-WF) 517 q (T-H) 3442) <
   Fintype.card (TotalSlots wY W 518 q T 3447) +
    ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H)):=by
 dsimp only
 let W:=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)
 let T:=2382019*q
 change (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
   Fintype.card (TotalSlots wY (W-WF) 517 q (T-H) 3442) <
  Fintype.card (TotalSlots wY W 518 q T 3447) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H))
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have hsW:1048575*3447<=W:=by dsimp[W,sourceWeight];omega
 have hcW:1048575*3442<=W-WF:=by dsimp[W,sourceWeight];omega
 have hWF:WF<=W:=by omega
 have hsT:q*3447<=T+1:=by unfold T;rcases hq with rfl | rfl<;>decide
 have hcT:q*3442<=T-H+1:=by unfold T;rcases hq with rfl | rfl<;>omega
 have hloc (i:I):
   localCost q T H (k i) =
    (Fintype.card (Seeds (depth (k i)) 518 q T):ℤ) -
     Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H)):=by
  have hd:depth (k i)<=1678:=by unfold depth;split_ifs<;>decide
  have hc:=Nat.sub_le (depth (k i)) (k i)
  have hrs:q*(518+2*depth (k i))<=T+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have hrc:q*(517+2*(depth (k i)-k i))<=T-H+1:=by
   unfold T;rcases hq with rfl | rfl<;>omega
  have a:=udb _ _ _ _ hrs
  have b:=udb _ _ _ _ hrc
  unfold localCost
  zify [hT] at a b
  linarith only[a,b]
 have low:=(uki 1048575 W 518 q T 3447 (by decide) hsW).1
 have high:=(uki 1048575 (W-WF) 517 q (T-H) 3442 (by decide) hcW).2
 have hp:=u2O q H hq height (WF-5242874) (orderCount k 0) (orderCount k 1)
  (orderCount k 3) (by omega) hvCap (by omega) gap
 rw[Nat.sub_add_cancel lo] at hp
 change 0 < margin q H W WF (orderCount k 0) (orderCount k 1) (orderCount k 3) at hp
 have hlin:(linearDimension 1048575 (W-WF) 517 q (T-H) 3442 2:ℤ) +
   2*(∑ i,localCost q T H (k i))<(linearDimension 1048575 W 518 q T 3447 1:ℤ):=by
  rw[upv W q T hsW hsT,upn W WF q T H hWF hT hcW hcT,
   u2F q T H k cap]
  unfold margin at hp
  dsimp only[T]
  linarith only[hp]
 simp only[hloc,Finset.sum_sub_distrib,<- Nat.cast_sum] at hlin
 change (∑ i,Fintype.card (Seeds (depth (k i)) 518 q T)) +
   Fintype.card (TotalSlots 1048575 (W-WF) 517 q (T-H) 3442) <
  Fintype.card (TotalSlots 1048575 W 518 q T 3447) +
   ∑ i,Fintype.card (Seeds (depth (k i)-k i) 517 q (T-H))
 omega
end Low35
end ProximityPrize.SubmissionBinaryLower.usg
end
namespace ProximityPrize.SubmissionBinaryLower.usg
section
open ubl (wY)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open udD (G_val)
open ucU (charge)
open uda (resultantOrder)
open scoped BigOperators Classical
set_option maxRecDepth 6500
local notation "I" => BinaryIRSProfile.Index
private theorem uqT (k:I->ℕ) (Az:Finset I) (j:ℕ) (c:ℤ):
  (∑ i∈Az,if k i=j then c else 0)=((Az.filter fun i=> k i=j).card:ℤ)*c:=by
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
private theorem urF (k:I->ℕ) (Az:Finset I) (forced: ∀ i,k i=3->i∈Az):
  Az.filter (fun i=> k i=3)=Finset.univ.filter (fun i=> k i=3):=by
 ext i
 simp only[Finset.mem_filter,Finset.mem_univ,true_and]
 exact ⟨And.right,fun h=> ⟨forced i h,h⟩⟩
theorem upq (WF:ℕ) (k:I->ℕ) (Az:Finset I):
  G_val WF k Az=(WF:ℤ)-1048574 - ∑ i∈Az,charge (k i):=by
 have hsum:(∑ i∈Az,charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0)-(if k i=0 then 1 else 0):=by
   unfold charge
   split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast
  ring
 unfold G_val
 rw[hsum,show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
theorem fit_load (WF:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (cap: ∀ i,k i<=3)
  (Az:Finset I) (many:1476820<=Az.card) (forced: ∀ i,k i=3->i∈Az)
  (gap:((44000-((min 8300 (3*(((WF-5242874+4*orderCount k 0+2*orderCount k 1))-541200)/10):ℕ):ℤ)-(orderCount k 3:ℤ)/204)-(orderCount k 3:ℤ)/3)<=G_val WF k Az+((Az.card-1476820:ℕ):ℤ)):
  sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) < ∑ i∈Az,2*depth (k i):=by
 have term (i:I):((2*depth (k i):ℕ):ℤ) =
   3142-214*charge (k i)+(if k i=3 then 864 else 0):=by
  have h:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth]
 have hsum:((∑ i∈Az,2*depth (k i):ℕ):ℤ) =
   3142*(Az.card:ℤ)-214*(∑ i∈Az,charge (k i))+864*(orderCount k 3:ℤ):=by
  rw[Nat.cast_sum]
  simp only[term,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,uqT,urF k Az forced,orderCount]
  ring
 have hW:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 rw[upq] at gap
 omega
private theorem gap_le (WF:ℕ) (hi:WF<5872020) (k:I->ℕ) (Az:Finset I):
  G_val WF k Az<=5872020-1048574+2097152:=by
 have h:=Finset.sum_le_sum (s:=Az) (fun i (_:i∈Az)=> show -1<=charge (k i) by
  unfold charge;omega)
 simp only[Finset.sum_const,nsmul_eq_mul] at h
 have hc:=Finset.card_le_card (Finset.subset_univ Az)
 rw[Finset.card_univ,BinaryIRSProfile.card_index] at hc
 rw[upq]
 omega
theorem fit_order (k:I->ℕ) (cap: ∀ i,k i<=3)
  (Az:Finset I) (forced: ∀ i,k i=3->i∈Az) (ord:I->ℕ)
  (hord: ∀ i,resultantOrder (depth (k i)) (k i) 518<=ord i):
  3142*(Az.card:ℤ)+304*(∑ i∈Az,charge (k i))+864*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(ord i:ℤ):=by
 have term (i:I):3142+304*charge (k i)+(if k i=3 then 864 else 0) <=
   (ord i:ℤ):=by
  have h:(resultantOrder (depth (k i)) (k i) 518:ℤ)<=(ord i:ℤ):=by
   exact_mod_cast hord i
  have hk:=cap i
  interval_cases hki:k i<;>norm_num[charge,depth,resultantOrder] at h ⊢<;>exact h
 have h:=Finset.sum_le_sum (s:=Az) (fun i _=> term i)
 simp only[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,<- Finset.mul_sum,
  uqT,urF k Az forced] at h
 rw[orderCount,mul_comm 3142 (Az.card:ℤ),mul_comm 864]
 exact h
theorem weight_cap (WF v W:ℕ) {profile:ℕ} (hi:WF<5872020) (hv:v<=94168)
  (hW:W<=sourceWeight (WF-5242874) v profile+518*(WF-(wY-1))):
  W<=6190398607:=by
 change W<=sourceWeight (WF-5242874) v profile+518*(WF-1048574) at hW
 unfold sourceWeight at hW
 omega
theorem deficit (WF W:ℕ) (lo:5242874<=WF) (hi:WF<5872020)
  (k:I->ℕ) (Az:Finset I) (ord:I->ℕ)
  (hW:W<=sourceWeight (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1)+518*(WF-(wY-1)))
  (hord:3142*(Az.card:ℤ)+304*(∑ i∈Az,charge (k i))+864*(orderCount k 3:ℤ) <=
   ∑ i∈Az,(ord i:ℤ)):
  (W:ℤ)-(∑ i∈Az,(ord i:ℤ))+2*(1571:ℤ)*((Az.card:ℤ)-1476820) <=
   2113277791:=by
 have hg:=gap_le WF hi k Az
 rw[upq] at hg
 have hWs:=uoZ (WF-5242874) (orderCount k 3) (WF-5242874+4*orderCount k 0+2*orderCount k 1) (by omega)
 change W<=_+518*(WF-1048574) at hW
 omega
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucK ucz uck udC
open udD (G_val)
open ubx (linePow)
open udH uda
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem uo3 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  f.k i<=3:=
 BinaryOrderCap.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
structure Capture {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (Q:BiPoly (Polynomial K)):Prop where
 nonzero:Q≠0
 degree:Q.natDegree<=5519
 seed: ∀ j a,((Q.coeff j).coeff a).natDegree<=2403775*q
 spatial:ubm Q wY <=
  sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)+518*(f.WF-(wY-1))
 order: ∀ i,resultantOrder (depth (f.k i)) (f.k i) 518 <=
  lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
 roots: ∀ (z:K) (P:K[X]) (Az:Finset I),P.natDegree<=wY ->
  evalContact (ubu f.F z) P=0 ->
  (∀ i,i∈Az↔P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) ->
  1476820<=Az.card->(∀ i,f.k i=3->i∈Az) ->
  ((44000-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-541200)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k Az+((Az.card-1476820:ℕ):ℤ)->triEval Q z P=0
theorem capture {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020) (hl:5242874<=f.WF) (band:f.WF<5872020)
  (height:mixed q f.F<=42*q) (hvCap:orderCount f.k 3<=94168)
  (profile:541200+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1):
  ∃ Q,Capture f Q:=by
 let H:=mixed q f.F
 let T:=2382019*q
 let W:=sourceWeight (f.WF-5242874) (orderCount f.k 3) (f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
 let m:=fun i=> depth (f.k i)
 let JB:=W/(wY-1)
 have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
 have excess:=Low35.u24 q H f.WF hq height lo hl band f.k (uo3 f) hvCap profile
 change (∑ i,Fintype.card (Seeds (m i) 518 q T)) +
   Fintype.card (TotalSlots wY (W-f.WF) 517 q (T-H) 3442) <
  Fintype.card (TotalSlots wY W 518 q T 3447) +
   ∑ i,Fintype.card (Seeds (m i-f.k i) 517 q (T-H)) at excess
 have exRows:Fintype.card (ExceptionalRows Empty 518 JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:
   Fintype.card (ExceptionalColumns Empty 518 JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have surplus:
   (∑ i,Fintype.card (Seeds (m i) 518 q T)) +
    (∑ r:Empty,Fintype.card (ubo.Tests (m (r.elim:I))
     518 (r.elim:ℕ) 3447 (T+518*H))) +
    Fintype.card (ExceptionalRows Empty 518 JB T H Empty.elim) +
    Fintype.card (TotalSlots wY (W-wdeg wY f.F) 517 q (T-mixed q f.F) 3442) <
   Fintype.card (TotalSlots wY W 518 q T 3447) +
    (∑ i,Fintype.card (Seeds (m i-f.k i) 517 q (T-H))) +
    Fintype.card (ExceptionalColumns Empty 518 JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,f.fw]
  simpa only [Finset.sum_empty,Finset.univ_eq_empty,add_zero] using excess
 obtain ⟨u,v,proper,total,primary,regular,_⟩:=
  udj.interpolate (w:=wY) (W:=W) (WF:=f.WF)
   (s:=518) (q:=q) (T:=T) (H:=H) (J:=3447) (JB:=JB)
   (by decide) (by decide) hT (le_refl JB)
   BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
   f.k m (Empty.elim:Empty->I) (Empty.elim:Empty->I) Empty.elim Empty.elim
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
   Empty.elim Empty.elim Empty.elim (fun r=> r.elim) (fun r=> r.elim)
   (fun r=> r.elim) (fun r=> r.elim) surplus
 have resultDegree:=udj.uq4 f.F (source q T u) 518 3447
  (f.degree 0) f.quartic.le total
 obtain ⟨Q,E,nonzero,degree,ecard,seed,spatial,order,root⟩:=
  urR
   (w:=wY) (W:=W) (WF:=f.WF) (s:=518) (q:=q) (T:=T) (H:=H)
   (J:=3447) (by decide) (by decide)
   BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (Empty.elim:Empty->I) (Empty.elim:Empty->I)
   ∅ 0 f.k m (fun _=> 0) Empty.elim Empty.elim Empty.elim
   (fun _ h=> (Finset.notMem_empty _ h).elim) (fun _ h=> (h rfl).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
   (fun r=> r.elim) (fun r=> r.elim) u v proper resultDegree primary regular
   Empty.elim (fun r=> r.elim) (fun r=> r.elim)
 have he:E = ∅ :=by
  apply Finset.card_eq_zero.mp
  simpa only [Fintype.card_empty,zero_mul,nonpos_iff_eq_zero] using ecard
 have hseed:T+518*H<=2403775*q:=by
  calc
   T+518*H<=T+518*(42*q):=Nat.add_le_add_left (Nat.mul_le_mul_left 518 height) _
   _=_:=by unfold T;ring
 refine ⟨Q, ?_⟩
 constructor
 ·exact nonzero
 ·exact degree.trans (by decide)
 ·exact fun j a=> (seed j a).trans hseed
 ·simpa only [Nat.mul_zero,zero_mul,Nat.add_zero] using spatial
 ·intro i
  simpa only [Finset.notMem_empty,ite_false,Nat.add_zero] using order i
 ·intro z P Az pd van agree many forced gap
  have load:=fit_load f.WF lo hi f.k (uo3 f) Az many forced gap
  apply root z (by simp[he]) P Az pd van agree
  simp only[Nat.mul_zero]
  rw[<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact load
end
section
open udo (CapWitness)
def priceWitness (q:ℕ):CapWitness:=⟨true,8049,2031677840,195,38,428207,82817447761,(if q=1 then 84847028449 else 128286393401),0,0⟩
theorem u1f (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 1571 5519 6190398607 2113277791 q
   (2403775*q) (0x2c68af0bb140000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (G_val)
open ubx (A ufs linePow udz)
open ucb
open ucV BCHKSSubstitutionVanish
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem labels {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (lo:5242874<=f.WF) (hi:f.WF<5872020)
  (height:mixed q f.F<=42*q) (charge:uc1.charge f<282504)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (bad: ∀ z∈S,ufs u₀ u₁ (Az z))
  (hl:5242874<=f.WF) (hu:f.WF<5872020)
  (profile:541200+0*orderCount f.k 3 <=
   f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1)
  (gap: ∀ z∈S,((44000-((min 8300 (3*(((f.WF-5242874+4*orderCount f.k 0+2*orderCount f.k 1))-541200)/10):ℕ):ℤ)-(orderCount f.k 3:ℤ)/204)-(orderCount f.k 3:ℤ)/3)<=G_val f.WF f.k (Az z)+(((Az z).card-1476820:ℕ):ℤ)):
  S.card<=0x2c68af0bb140000*q:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨z₀,hz₀⟩:=nonempty
  let d (z:K) (hz:z∈S):NativeAt f z (P z) (Az z):=Classical.choice (native z hz)
  have deg (z:K) (hz:z∈S):(P z).natDegree<=wY:=
   (d z hz).message ▸ (d z hz).D.hPdeg
  have onF (z:K) (hz:z∈S):evalContact (ubu f.F z) (P z)=0:=by
   rw[<- (d z hz).message,<- (d z hz).contact]
   unfold ubY.ubN.F
   exact (d z hz).D.hFvan
  have many (z:K) (hz:z∈S):A<=(Az z).card:=
   (d z hz).fitSet ▸ (d z hz).D.hAz_card
  have agree (z:K) (hz:z∈S) (i:I):
    i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i:=by
   rw[<- (d z hz).fitSet,(d z hz).fullFits,(d z hz).message,(d z hz).received]
  have forced (z:K) (hz:z∈S) (i:I) (h:f.k i=3):i∈Az z:=by
   rw[<- (d z hz).fitSet]
   exact (d z hz).forcedFits i ((d z hz).orders ▸ h)
  have hv:orderCount f.k 3<=94168:=by
   change (uc1.exceptions f).card+3*orderCount f.k 3<282504 at charge
   omega
  have cap:=uo3 f
  obtain ⟨Q,cert⟩:=capture hq f lo hi hl hu height hv profile
  have van (z:K) (hz:z∈S):triEval Q z (P z)=0:=
   cert.roots z (P z) (Az z) (deg z hz) (onF z hz)
    (fun i=> by rw[udz];exact agree z hz i) (many z hz) (forced z hz) (gap z hz)
  have defBound (z:K) (hz:z∈S):
    (ubm Q wY:ℤ) -
     (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
     2*(1571:ℤ)*((Az z).card-(A:ℤ))<=2113277791:=
   deficit f.WF _ lo hi f.k (Az z) _ cert.spatial (fit_order f.k cap (Az z) (forced z hz) _ cert.order)
  have ticket:SliceTicket u₀ u₁ q S P Az (0x2c68af0bb140000*q):=
   .lineOrder Q 1571 5519 (2403775*q) 6190398607 2113277791 (priceWitness q)
    (u1f q hq) cert.nonzero cert.degree cert.seed
    (weight_cap f.WF _ _ hi hv cert.spatial) van defBound
  exact ticket.card_le hq deg many agree bad
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end
end ProximityPrize.SubmissionBinaryLower.usg
end
end
section
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.u9S
variable {o g a h y m k Q l R T θ G j d «Z» π₀ zd i e P:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d «Z» π₀ zd i e
section
theorem uC8Q (gp:0<= G) (g0:0<= g)
  (hm:0<= m) (mt:m<=2*θ) (wk:θ=o+2*g)
  (hi:0<= i/\i<= e/\e<=1) (ha:0<= a) (hh: -i<= h) (hj:j=0\/j=1)
  (ho:o=2*d+j) (hk:2*((m+1)/2)-2*i<= k)
  (hZ:«Z»≤-G-T) (ht:T+k+3*i>=0)
  (cl:l<=2*m-θ+2*i)
  (ps:0<= P+d) (pd:d<= P)
  (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P)
  (fct:2*o<= a+h/\a+h<=2*o+1) (pq:(P+d)%2=0) (par:l%2=j)
  (polar:θ-m-i-a=2*R)
  (pa:o+g-a-R-(max 0 (θ-(m+1)/2-a)+1)/2<=d+2*G)
  (sharp:0< g->m+i-e<= a+2*(d+2*G))
  (fact:a+h=2*o+y) (nd:e=1->y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))
  (active:θ-m<(m+1)/2):
  0<=4*k-l-4*«Z»+a+d-a%2+14*i+P:=by
 by_contra! loss
 have force:4*G+P+d+a-a%2<2*m-θ:=by clear * - loss hZ ht cl;omega
 have apr:a%2<= a:=by clear * - ha;omega
 let δ:=θ-(m+1)/2
 let L:=(max 0 (δ-a)+1)/2
 let M:=(max 0 (δ-h-i)+1)/2
 have d0:0<=δ:=by unfold δ;clear * - mt;omega
 have base:m+i+j-a-2*L<=4*G:=by
  unfold L δ;clear * - pa wk ho polar;omega
 have alt:m+a-i-j-2*M<=2*P+2*d:=by
  unfold M δ;clear * - pp wk ho polar;omega
 have lim:2*M<=δ+1/\2*M<=2*δ:=by unfold M;clear * - hh d0;omega
 have bal:4*d<=a+h-2*j:=by clear * - fct ho;omega
 have ev:(m+i+j-a)%2=0:=by clear * - polar wk ho;omega
 have div:θ=(m+1)/2+δ:=by unfold δ;omega
 have tighten:m+i-e<=a+2*d+4*G\/g=0:=by
  by_cases zero:g=0
  ·exact .inr zero
  ·have h:=sharp (by omega)
   left;clear * - h;omega
 clear pa pp sharp
 by_cases big:δ<= a
 ·have l0:L=0:=by unfold L;clear * - big;omega
  clear * - l0 div force ev hi hj base alt d0 lim apr pq ha
  grind (liaSteps:=1800) -ring
 ·have l0:2*L<=δ-a+1:=by unfold L;clear * - big;omega
  by_cases zero:g=0
  ·clear * - big wk ho zero force g0 base l0 pd apr div hi ha
   omega
  have ndg:0< g:=by clear * - g0 zero;omega
  have f1:m+i-e<= a+2*d+4*G:=tighten.resolve_right zero
  have mh:2*M<=δ-h-i+1\/M=0:=by unfold M;clear * - δ h i;omega
  rcases mh with pos|none
  ·have td:m+2*δ<=2*θ:=by clear * - div;omega
   have h1:e=1:=by
    have gap:2*i+j+δ+1<=2*e+2*(a%2):=by
     linarith only[f1,force,alt,pos,bal,td]
    clear * - gap hi big ha hj;omega
   obtain ⟨y1,j1⟩:=nd h1
   rw[if_pos ndg] at y1
   have bal1:4*d+1=a+h-2*j:=by clear * - ho y1 fact;omega
   have v:j=0/\a=1/\δ=2/\m%2=0/\i=0:=by
    have gap:2*i+j+2*θ-m-δ+2<=2*e+2*(a%2):=by
     linarith only[f1,force,alt,pos,bal1]
    clear * - gap hi big div ha hj h1;omega
   have z0:G=0:=by clear * - v j1 gp;split at j1<;>omega
   clear * - v l0 base z0 active div
   omega
  ·have ce:a=0/\i=0/\j=0/\m%2=0/\2*L=δ+1/\2*(P+d)=m:=by
    clear * - l0 div force hi hj base alt d0 apr pq ha none
    omega
   clear * - ce ho wk div pq
   omega
end
section
theorem uC8R (lo:a<=2*o+1+i) (ha:0<= a) (hm:0<= m) (hi:0<= i/\i<= e/\e<=1)
  (tq:m<=2*θ) (wk:θ=o+2*g) (g0:0<= g) (hd:o=2*d+j)
  (hj:j=0\/j=1) (hk:2*((m+1)/2)-2*i<= k)
  (pl:min ((m+1)/2) (θ-m)-i<=a+2*R)
  (ps:d<= P) (cl:l<=max 0 (2*m-θ)+2*i)
  (cap:4*«Z»<=4*m+4*i\/4*«Z»<=2*m+a+3*i+1-j) (ps0:0<= P+d)
  (nr:«Z»≤-R) (hh: -i<= h) (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P) (pq:(P+d)%2=0) (par:l%2=j) (pos:0< «Z»):
  0<=4*k-l-4*«Z»+a+d-a%2+14*i+P:=by
 by_contra! loss
 have apr:a%2<= a:=by clear * - ha;omega
 have z:a+2*R<= a-2*«Z»:=by clear * - nr;omega
 have nr0:=nr
 have w:(m+1)/2-i<= a-2*«Z»\/θ-m-i<= a-2*«Z»:=by clear * - pl z;omega
 clear pl z
 have weak:0<=2*m-θ\/l<=2*i:=by clear * - cl;omega
 have act:0<=2*m-θ/\l<=2*m-θ+2*i:=by
  rcases weak with sc|sc
  ·clear * - sc cl;omega
  ·by_cases s:0<=2*m-θ
   ·clear * - s cl;omega
   exfalso
   clear * - loss cap tq apr ps0 hk hm cl hi hj hd lo ps par pos sc s wk g0
   rcases cap with q|q<;>omega
 clear cl weak
 rcases cap with cap|cap
 ·have gain:a+d+P-a%2<2*m-θ:=by clear * - loss act hk cap;omega
  rcases w with w|w
  ·clear * - loss act hk gain w hm tq hi ps0 apr;omega
  ·have dd:θ=1/\i=0/\P+d=0/\a=3/\g=0:=by
    clear * - loss act hk w lo hd hj hi wk g0 ps0 hm tq gain apr
    omega
   have root:P<=0/\2<= «Z»:=by
    clear * - dd hm tq wk hd hj loss act hk;omega
   clear * - root pp dd hh hm w tq gain nr0
   omega
 ·clear * - loss cap tq apr ps0 hk hm act hi hj hd lo ps par pos wk g0
  omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.u9S
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.u9S
variable {o g a h y m k Q l R T θ G j d «Z» π₀ zd i e P:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d «Z» π₀ zd i e
theorem uCTn (p:Rows) (g0:0<= g) (gp:0<= G)
  (te:T+k+3*i>=0) (pd:d<= P) (ps:0<= P+d) (pq:(P+d)%2=0)
  (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P)
  (par:l%2=j) (nd:e=1->y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0)) (sharp:0< g->m+i-e<= a+2*Q):
  0<=4*k-l-4*«Z»+a+d-a%2+14*i+P:=by
 have hk:=p.determinant
 have cl:=p.companion
 have hm:=p.plane
 have mt:=p.plane_upper
 have hj:=p.second_source
 have hh:=p.middle
 have hi:0<= i/\i<= e/\e<=1:=by have:=p.site;omega
 have wk:=p.wronskian
 have hd:=p.second_factor
 have lo:a<=2*o+1+i:=by have:=p.factor;have hy:=p.source;omega
 have ha:=p.leading
 have apr:a%2<= a:=by clear * - ha;omega
 by_cases z:«Z»<=0
 ·clear * - hk cl hm mt hi z ps apr;omega
 have cap:4*«Z»<=4*m+4*i\/4*«Z»<=2*m+a+3*i+1-j:=by
  have q:=(p.second_companion (by omega)).2
  have qt:=p.quartic
  have den:=p.denominator
  have tt:=p.fourth
  have hs:=p.site
  clear * - q qt den tt hs hj hm hh
  omega
 by_cases nr:«Z»≤-R
 ·exact uC8R lo ha hm hi mt wk g0 hd hj hk p.polar_lower pd cl cap ps nr hh pp pq par (by omega)
 have far0:«Z»≤-G-T:=by
  have q:=(p.second_companion (by omega)).1
  have den:=p.denominator
  clear * - q nr den
  omega
 by_cases sm:l<=2*i
 ·clear * - far0 gp ps sm te apr;omega
 have act:l<=2*m-θ+2*i:=by clear * - sm cl;omega
 have pa:=p.leading_odd
 rw[p.second_wronskian] at pa sharp
 by_cases active:θ-m<(m+1)/2
 swap
 ·by_contra! loss
  have force:4*G+P+d+a-a%2<2*m-θ:=by clear * - loss far0 te act;omega
  have pos:0< g:=by clear * - force wk hd hj active g0 pd gp apr hm sm act;omega
  have r:=sharp pos
  have hit:e=1/\i=0/\j=1/\G=0:=by
   clear * - force r wk hd hj active ha pos pd gp apr hm sm act hi ps pq
   omega
  have n:=(nd hit.1).2
  clear * - hit n;split at n<;>omega
 exact uC8Q gp g0 hm mt wk hi ha hh hj hd hk far0 te (by omega)
  ps pd pp (by have:=p.factor;have hy:=p.source;omega) pq par (p.polar active) pa sharp p.factor nd active
end ProximityPrize.SubmissionBinaryLower.ubQ.u9S
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.u9S
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
def score (_route:Case) (k l pole₀ a d _o z i _b P _V:ℤ):ℤ:=
 6*k-2*l-6*pole₀+a+3*d-z+22*i+3*P
def scoreB (route:Case) (k l pole₀ a d o z i b P V:ℤ):ℤ:=
 4*k-l-4*pole₀+a+3*d-o-z+14*i+P
private theorem add54 {o g a h y m k Q l R T θ g₁ j d z₀ π₀ zd i e P:ℤ}
  (p:AlphaCompanionOrderRows o g a h y m k Q l R T θ g₁ j d z₀ π₀ zd i e)
  (g0:0<= g) (gp:0<= g₁)
  (te:T+k+3*i>=0) (pd:d<= P) (ps:0<= P+d)
  (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P)
  (par:l%2=j) (sharp:0< g->m+i-e<= a+2*Q):
  0<=2*k-l-2*z₀+o+8*i+2*P:=by
 have hk:=p.determinant
 have cl:=p.companion
 have hm:=p.plane
 have mt:=p.plane_upper
 have hj:=p.second_source
 have hh:=p.middle
 have hi:0<= i/\i<= e/\e<=1:=by have:=p.site;omega
 have wk:=p.wronskian
 have hd:=p.second_factor
 have ha:=p.leading
 have hy:=p.source
 have hf:=p.factor
 by_cases z:z₀<=0
 ·clear * - hk cl hm mt hi z ps hd hj;omega
 by_cases nr:z₀≤-R
 ·by_cases sm:l<=2*i
  ·have b:=p.polar_lower
   clear * - hh hf hm mt hk hy hd b par pd nr sm hi;omega
  clear * - hk cl hm mt hy hj hd ha hh hf wk pp ps pd hi nr sm
  omega
 have far:z₀≤-g₁-T:=by
  have q:=(p.second_companion (by omega)).1
  have den:=p.denominator
  clear * - q nr den;omega
 by_cases sm:l<=2*i
 ·clear * - far gp ps sm te hd hj;omega
 have act:l<=2*m-θ+2*i:=by clear * - sm cl;omega
 have sh:g<=0\/m+i-e<=a+2*Q:=or_iff_not_imp_left.mpr fun h=>sharp (lt_of_not_ge h)
 have hp:=p.second_wronskian
 by_cases active:θ-m<(m+1)/2
 ·have rr:=p.polar active
  have odd:=p.leading_odd
  clear * - far hi ha hh hf wk mt act hy hj hd hp rr odd te sh pp active
  omega
 clear * - far hi hh hf wk act hy hp gp te sh pd ps active g0 ha hi
 omega
private theorem uDbX {k l r a d i P j o:ℤ}
  (gain:0<=4*k-l-4*r+a+d-a%2+14*i+P)
  (pe:(P+d)%2=0) (par:l%2=j) (fact:o=2*d+j):
  0<=4*k-l-4*r+a+3*d-o-a%2+14*i+P:=by
 omega
theorem site {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182)
  (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (Pn:A.P≠0) (x:L):
  let k:=ord x (ext (udG p q r))-4*udQ D x
  let l:= -ord x (ext (ud5 s q r))
  let pole₀:=max 0 (-ord x (ext (A.secondPhi B)))
  let i:=ucY D x
  let a:=ord x (ext (planeMap (D.gj 2)))
  let d:=ord x (ext B.next)
  let o:=ord x (ext A.layer.next)
  let b:=uem D x
  let g:=ord x (ext (planeMap A.G))
  let θ:=ord x (ext (planeMap q))
  ∀ (t:Case) (v:ℤ),k%2=0 ->
   t.point k θ a g (ord x (ext R)) (ord x (ext T)) v ->
   0<=score t k l pole₀ a d o (a%2) i b (ord x (ext A.P)) v /\
   0<=scoreB t k l pole₀ a d o (a%2) i b (ord x (ext A.P)) v:=by
 obtain ⟨e,m,piBound,data,_,_,sharp41,_,pay,node,boost⟩:=uAij A B p0 bn qn r p2 q2 r2
  Rn Tn Φn norm width cap primitive x
 have phin:=(_root_.map_ne_zero ext).mpr (A.phi_ne r p0 p2 q2 r2 norm)
 have ueq:=congrArg ext (A.shifted_eq r p2 q2 r2 norm)
 rw[map_mul,map_pow] at ueq
 have uord:=congrArg (ord x) ueq
 rw[ord_mul x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) (pow_ne_zero 2 phin),ord_pow x phin] at uord
 have bs:=u0v D x
 have fact:=data.second_factor
 have src:=data.second_source
 have g0:0<=ord x (ext (planeMap A.G)):=by rw[ucj];positivity
 have par:(-ord x (ext (ud5 s q r)))%2 =
   ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
  clear * - fact src uord
  omega
 have cross:=A.cross_eq B
 have Wn:ext (planeMap (A.cross B))≠0:=by
  intro z
  have aux:=congrArg ext cross
  simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
  exact (_root_.map_ne_zero ext).mpr Pn aux
 have order:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))):=by
  have h:=congrArg ext cross
  simp only[map_mul,map_pow] at h
  rw[h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
  rfl
 have pos:0<=ord x (ext (planeMap (A.cross B))):=by rw[ucj];positivity
 have g1:0<=ord x (ext (planeMap (A.secondG B))):=by
  rw[ucj];positivity
 have nn:=A.uAEa bn x Pn
 have f0:=(A.u15 bn x).1
 have te:ord x (ext T)+(ord x (ext (udG p q r))-4*udQ D x)+
   3*ucY D x>=0:=by
  have low:=u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  change max 0 (-ord x (ext T))+4*udQ D x <=
   ord x (ext (udG p q r))+3*ucY D x at low
  clear * - low
  omega
 dsimp only
 intro t v ke pt
 have pe:(ord x (ext A.P)+ord x (ext B.next))%2=0:=by clear * - order;omega
 have ps:0<=ord x (ext A.P)+ord x (ext B.next):=by
  have low:0<=ucY D x/\ucY D x<=1:=by
   unfold ucY;split<;>omega
  clear * - fact f0 nn src pe low
  omega
 have pd:ord x (ext B.next)<=ord x (ext A.P):=by clear * - order pos;omega
 have gain:=uCTn data g0 g1 te pd ps pe (pay Pn) par node sharp41
 have gB:=uDbX gain pe par fact
 have up:=add54 data g0 g1 te pd ps (pay Pn) par sharp41
 refine ⟨?_,gB⟩
 unfold score
 linarith only[gB,up]
end
section
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0 :=
 fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
attribute [local irreducible] Ndom
private noncomputable def support (u:G):Finset L :=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s) :
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem total {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182)
  (cap:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (Pn:A.P≠0) :
  let k:=spatialDegree (udG p q r)-4*(D.n3:ℤ)
  let l := -spatialDegree (ud5 s q r)
  let pole:ℤ:=A.secondPhiPoleDegree B
  let i:ℤ:=(D.n0+D.n1:ℕ)
  let a:ℤ:=(D.gj 2).natDegree
  let d:=spatialDegree B.next
  let o:=spatialDegree A.layer.next
  let b:ℤ:=D.n1
  let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
  ∃ t:Case,(t=.logarithm -> rationalDerivative (ext R*ext T)=0)/\0 <= score t k l pole a d o z i b (spatialDegree A.P)
   (t.cap (NativeAlphaData.bound4 D s-2097152)) /\
   0 <= scoreB t k l pole a d o z i b (spatialDegree A.P)
   (t.cap (NativeAlphaData.bound4 D s-2097152)):=by
 obtain ⟨t,v,vn,prod,bound,vpoint⟩:=uCbv A p0 qn r p2 q2 r2 Rn Tn norm
 let k:=udG p q r
 let u:=ud5 s q r
 let a:=planeMap (D.gj 2)
 let Φ:=ext (A.secondPhi B)
 let pΦ:=(ratModel Φ).denom.roots.toFinset
 let S₁:=support (ext k)∪support (ext u)
 let S₂:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let lead:=((D.gj 2).map jK).roots.toFinset
 let S₃:=(pΦ∪uil D)∪((ui8 D∪lead)∪support (ext A.layer.next))
 let S₄:=support v
 let set:=(S₁∪S₂)∪(S₃∪S₄)
 have ck:support (ext k)⊆set :=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cu:support (ext u)⊆set :=
  Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cf:support (ext B.next)⊆set :=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
 have cp:support (ext A.P)⊆set:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have ca:support (ext a)⊆set:=Finset.subset_union_right.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have cv:support v⊆set:=c₄
 have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
 have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃)
 have co:ui8 D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃)
 have cl:support (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃)
 have ks:=ujZ k (ukF s p q r p2 q2 r2) set ck
 have us:=ujZ u (ukT s p0 q r q2 r2) set cu
 have fs:=ujZ B.next B.next_ne set cf
 have ts:=uxK Φ set ct
 have three:=uo9 D cap set cc
 have slots:=umP D set
 have point (x:L):=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive Pn x
 have asum:=ujZ a (nz _ D.ucc) set ca
 have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at asum
  rw[spatialDegree_algebraMap] at asum
  exact asum
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   (Finset.subset_union_right.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[ucj]; omega
 let b:=uem D
 have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co)
 have ls:=ujZ A.layer.next A.layer.next_ne _ cl
 let pole (x:L):=((-ord x Φ).toNat:ℤ)
 have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
  dsimp only[pole]
  rw[<- Nat.cast_sum,ts]
  rfl
 have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only[pole]; omega
 let val (x:L):=ord x (ext k)-4*udQ D x
 have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
  dsimp only[val]
  rw[Finset.sum_sub_distrib,<- Finset.mul_sum,ks,three]
 refine ⟨t,prod,?_⟩
 have ps:=ujZ A.P Pn _ cp
 have dv:(∑ x∈set,ord x v)=spatialDegree v :=
  ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
 have row (x:L) (_:x∈set) :
   0 <= score t (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
    (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x)
    (ord x (ext A.P)) (ord x v) /\
   0 <= scoreB t (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
    (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x)
    (ord x (ext A.P)) (ord x v):=by
  obtain ⟨ke,pt⟩:=vpoint x
  rw[pn]
  exact point x t _ ke pt
 have total:=Finset.sum_nonneg (fun x hx => (row x hx).1)
 have totalB:=Finset.sum_nonneg (fun x hx => (row x hx).2)
 change 0 <= score t (spatialDegree k-4*(D.n3:ℤ)) (-spatialDegree u) (A.secondPhiPoleDegree B)
  (D.gj 2).natDegree (spatialDegree B.next) (spatialDegree A.layer.next) z
  ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (spatialDegree A.P)
  (t.cap (NativeAlphaData.bound4 D s-2097152)) /\
   0 <= scoreB t (spatialDegree k-4*(D.n3:ℤ)) (-spatialDegree u) (A.secondPhiPoleDegree B)
  (D.gj 2).natDegree (spatialDegree B.next) (spatialDegree A.layer.next) z
  ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (spatialDegree A.P)
  (t.cap (NativeAlphaData.bound4 D s-2097152))
 cases t <;>
  simp only[score,scoreB,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
   <- Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ps,dv] at total totalB ⊢ <;>
  constructor<;>linarith only[total,totalB,slots,bound]
end
end ProximityPrize.SubmissionBinaryLower.ubQ.u9S
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.uAYX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
section
private theorem u8s:affineMoments 1048575 2800 14159 2801 = ![3924201,7325175200,0,7680991922752400,0xdfe063847333dc24,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDbh:affineMoments 1048575 2800 14159 14159 = ![35732280,277041783920,0,0x4080f568deaa5c0,0x9650f6c0648beaf16c,0,0,0]:=by
 apply udB 1048575 2800 14159 2801 5679 0 2800 0 2801 0 0 (by decide) _ _ u8s
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDbi:affineMoments 1048575 2800 14159 14160 = ![35735080,277081429120,0,0x40835258c51eaa8,0x965921e3ed3d970d04,0,0,0]:=by
 rw[show (14160:ℕ)=14159+1 by decide,momentsNext,uDbh]
 decide +kernel
theorem ufc:affineMoments 1048575 2800 14159 16960 = ![39655080,336245335320,3660626200,0x4e49c2f1b3ab2e8,0xc9341c5f2ca84064d0,0x33cd3a1984dcdcc0c,56956597712000,5125791346200]:=by
 apply udB 1048575 2800 14159 14160 1400 1 2800 2 2798 2 (-2) (by decide) _ _ uDbi
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem u6V:affineMoments 1048575 2799 14155 2800 = ![3921400,7317332400,0,7672768162663800,0xdf8e95030e90b5a4,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeS:affineMoments 1048575 2799 14155 14156 = ![35712522,276826571994,0,0x4074218a3f71460,0x962acf047ab9ae2b2a,0,0,0]:=by
 apply udB 1048575 2799 14155 2800 5678 0 2799 0 2800 0 0 (by decide) _ _ u6V
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBec:affineMoments 1048575 2799 14155 16954 = ![39629722,335931244194,3656706200,0x4e370a4c9df4ef8,0xc8f503e1b9e470750e,0x33bb31e0b2b22775c,56879150274800,5118474013800]:=by
 apply udB 1048575 2799 14155 14156 1399 1 2798 2 2798 2 (-2) (by decide) _ _ uBeS
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 2799 14155 16955 = ![39629722,335931244194,3656706200,0x4e370a4c9df4ef8,0xc8f503e1b9e470750e,0x33bb31e0b2b22775c,56879150274800,5118474013800]:=by
 rw[show (16955:ℕ)=16954+1 by decide,momentsNext,uBec]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,873,11214816073,156,145,428100,8962326255,(if q=1 then 20175045176 else 35870027939),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 4800 25359 27336269603 228205006 q (662258333*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA41:rankKerD 4800 2800=49372908600/\localMoment 4800 2800=0xbe220490d1f4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA40:rankKerD 4800 2799=49359385200/\localMoment 4800 2799=0xbe0fff64c4a4:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA44:rankKerD 4801 2800=49395877601/\localMoment 4801 2800=0xbe40123472ac:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA4y:rankKerD 4799 2799=49336428600/\localMoment 4799 2799=0xbdf1f7b49edc:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6B:rankKerD 6080 2800=83357984440/\localMoment 6080 2800=422201982071540:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6A:rankKerD 6078 2799=83273876319/\localMoment 6078 2799=421634651734742:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA56:rankKerD 6000 2800=80965069200/\localMoment 6000 2800=405854754204900:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA54:rankKerD 5997 2799=80852935197/\localMoment 5997 2799=405102681206708:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end
section
private theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3<=k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2/\exceptional f i
private theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 1,((2800:ℤ)+3*i+1))=2801:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 1,((2800:ℤ)+3*i+1)*(2*(i:ℤ)+16959+5*i+1))=47504960:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H<=T):
  (Fintype.card (ExceptionalRows (Fin n) 2800 16959 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 2800 16959 T H (fun _=> 1) (fun _=> 2)) <=
   n*(5602*((T:ℤ)+1)+47504960*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 2800 16959 T H i.val).card:ℤ)-(auxBox 2800 16959 T H 2 i.val).card)) <=
    5602*((T:ℤ)+1)+47504960*H:=by
  have hsum:(∑ i∈Finset.range 1,((2800:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(16959+5*(i:ℤ)+1)*H)) =
    5602*((T:ℤ)+1)+47504960*H:=by
   have hsplit:(∑ i∈Finset.range 1,((2800:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(16959+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((2800:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((2800:ℤ)+3*i+1)*(2*(i:ℤ)+16959+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[<- hsum,<- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=16959+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((2800:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 2800 16959 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 2800 16959 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 2800 16959 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 2800 16959 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(4800*A+1280*(regular f).card+1200*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 4800+(if i∈regular f then 1280 else 0)+(if i∈three f then 1200 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1280 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (19546181119:ℤ)-2560*(n₀+n₁)-160*n₃-2558*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 2800:ℤ)*(T+1)-q*(localMoment m 2800) -
  ((rankKerD (m-k) 2799:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 2799))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=662140733*q
 (W+1)*((T+1)*39655080-q*336245335320-h*3660626200) -
  (T+1)*0x4e49c2f1b3ab2e8+q*0xc9341c5f2ca84064d0+h*0x33cd3a1984dcdcc0c -
  tau*((T+1)*3660626200-q*56956597712000-h*5125791346200)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=662140733*q
 (W-WF+2)*((T-H+1)*39629722-q*335931244194-h*3656706200) -
  (T-H+1)*0x4e370a4c9df4ef8+q*0xc8f503e1b9e470750e+h*0x33bb31e0b2b22775c -
  tau*((T-H+1)*3656706200-q*56879150274800-h*5118474013800)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=662140733*q
 n₀*localCost q T H 4800 0 +
 n₁*localCost q T H 4800 1 +
 nₑ*localCost q T H 4801 2 +
 nᵣ*localCost q T H 6080 2 +
 n₃*localCost q T H 6000 3 +
 nᵣ*(feeRows 6080 2800 1280 14159)*((T:ℤ)+2800*H+1) +
 nₑ*(5602*((T:ℤ)+1)+47504960*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(14159+2800)+2800*tau<=affineWeight n₀ n₁ n₃ E /\
 1048575*(14159+2800-5)+2799*tau<=affineWeight n₀ n₁ n₃ E-(t+5242874) /\
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau /\
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau /\
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
  (plane:t+2*(n₀+n₁)<=527181) (ec:E+3*n₃<=282503)
  (tight42:1000*t+1317*(n₀+n₁)<=321267000+1145*n₃) (upper:t<=424556) (ht:tau<=t)
  (row:286085*1000000<=1000000*t+2316888*n₀+1158323*n₁-1124016*n₃-98910*tau+129*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    uA41.1,uA41.2,
    uA40.1,uA40.2,
    uA44.1,uA44.2,
    uA4y.1,uA4y.2,
    uA6B.1,uA6B.2,
    uA6A.1,uA6A.2,
    uA56.1,uA56.2,
    uA54.1,uA54.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
  (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
  (t n₀ n₁ n₃ E tau:ℤ) (pass:udx q t n₀ n₁ n₃ E tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(4800*1476820+1280*nr+1200*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1<=2*(4800*1476820+1280*nr+1200*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*4800 else 0) +
    (if i∈regular f then 2*1280 else 0) +
    (if i∈three f then 2*1200 else 0) +
    (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476820:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476820<=a)=>
  (by omega:2*(4800*1476820+1280*r+1200*t+1*e)-1 <
   a*(2*4800)+r*(2*1280)+t*(2*1200)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
  (eq:resultantOrder (4800+r+t+e) k 2800<=l+2*r):
  (2*4800:ℤ)+2*(t:ℤ)+2*(e:ℤ)+2800*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf<=5667430) (h2:ne+3*nt<=282503)
  (h3:w+2*1280*nr<=2*(4800*1476820+1280*nr+1200*nt+1*ne)-1+2800*(wf-1048574)):
  w<=27336269603:=by
 omega
private theorem ufw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF<=5667430) (charge:(excTwo f).card+3*(three f).card<=282503)
  (wt:ubm Q wY+2*1280*(regular f).card<=weight f+2800*(f.WF-(wY-1))):
  ubm Q wY<=27336269603:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476820:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(excTwo f).card<=282503)
  (wt:ubm Q wY+2*1280*(regular f).card<=weight f+2800*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 2800<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2560 else 0))
  (gapHi:G_val f.WF f.k Az<81301):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(4800:ℤ)*((Az.card:ℤ)-(A:ℤ))<=228205006:=by
 classical
 have site (i:I):
   (9600:ℤ)+(if i∈three f then (2400:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+2800*(2*(f.k i:ℤ)-1) <=
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1280 else 0) (if i∈three f then 1200 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+2560*((regular f).card:ℤ) <=
   2*(4800*1476820+1280*((regular f).card:ℤ)+1200*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+2800*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1<=2*(4800*1476820+1280*(regular f).card+1200*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1<=2*(4800*1476820+1280*r+1200*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(4800*1476820+1280*((regular f).card:ℤ)+1200*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476820:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=81300:=by omega
 have hEC:((excTwo f).card:ℤ)<=282503:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)<=((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(4800:ℤ)*((Az.card:ℤ)-(1476820:ℕ))<=(228205006:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 4800 0 +
   (count f.k 1:ℤ)*localCost q T H 4800 1 +
   (exceptionalCount f:ℤ)*localCost q T H 4801 2 +
   ((regular f).card:ℤ)*localCost q T H 6080 2 +
   (count f.k 3:ℤ)*localCost q T H 6000 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 4800 0 else 0) +
   (if i∈s1 then localCost q T H 4800 1 else 0) +
   (if i∈s2e then localCost q T H 4801 2 else 0) +
   (if i∈s2r then localCost q T H 6080 2 else 0) +
   (if i∈s3 then localCost q T H 6000 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 /\
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\primaryDepth f i=6080/\missDepth f i=1280:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F<=H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0/\Bounds L 0 2 H /\
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i<=7281:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 /\
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1\/q=2) (hH:H<=42*q):H<=662140733*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf<=5667430):
  wf<=2*(4800*1476820+1280*r+1200*t+1*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(14159+2800)+h*2800<=662140733*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hseed:h+5*q<=H):
  q*(14159+2800-5)+h*2799<=662140733*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1\/q=2) (hd:pd<=7281):
  q*(2800+2*pd)<=662140733*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1\/q=2) (hH:H<=42*q) (hd:pd<=7281):
  q*(2799+2*(pd-k))<=662140733*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1\/q=2) (hH:H<=42*q)
  (h1:d<=662140733*q+2800*H):d<=662258333*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.Tests (a j) s v J T)) =
  n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5667430) (n3:(three f).card<=94168)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<81301)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (0x52619e72dbac8000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=662140733*q
 have height:H<=42*q:=window.height
 have hT:H<=T:=hT_aux hq height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card<=282503:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476820:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(14159+2800)+2800*d.natDegree<=weight f:=by
  have:=pass.1;rw[<- hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF<=weight f:=by
  unfold weight;have hA:A=1476820:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(14159+2800-5)+2799*d.natDegree<=weight f-f.WF:=by
  have:=pass.2.1;rw[<- hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(14159+2800)+h*2800<=T+1:=ugw hq height hseed
 have cr:q*(14159+2800-5)+h*2799<=T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 2800 q T 14159 d.natDegree h 1 <=
   2*(Fintype.card (GradedSlots wY (weight f) 2800 q T 14159 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 2800 q T 14159 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h):ℤ) <=
   rectangleDimension 1048575 (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 2800 q T 14159 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 2800 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 2799 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(2800+2*primaryDepth f i)<=T+1:=ugp hq hd
  have r2:q*(2799+2*(primaryDepth f i-f.k i))<=T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 2800 q T r1
  have b:=udb (primaryDepth f i-f.k i) 2799 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 6080 2800 1280 14159)*((T:ℤ)+2800*H+1) +
    (exceptionalCount f:ℤ)*(5602*((T:ℤ)+1)+47504960*H)) <
   rectangleDimension 1048575 (weight f) 2800 q T 14159 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 6080 2800 1280 14159 (T+2800*H)):ℤ) =
   (feeRows 6080 2800 1280 14159:ℤ)*((T:ℤ)+2800*H+1):=by
  rw[ubo.card_tests 6080 2800 1280 14159 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2800 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 6080 2800 1280 14159 (T+2800*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2800 16959 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2800 q T 14159 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2799 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2800 16959 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 2800 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2800 1280 14159 (T+2800*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2800 16959 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2799 q (T-mixed q f.F) 14155 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 2800 q T 14159 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 2799 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2800 16959 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 2800 1280 14159 (T+2800*H))) =
    (regular f).card*Fintype.card (ubo.Tests 6080 2800 1280 14159 (T+2800*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 2799 q (T-mixed q f.F) 14155 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 2799 q (T-H) 14155 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(1280:ℕ)=1280:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i/\1280=missDepth f i)\/(∃ j,e j=i/\1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=upP
  (J:=14159) (JB:=16959) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1280 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1280) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=662258333*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card<=282503:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=27336269603:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(4800:ℤ)*((Az z).card-(A:ℤ))<=228205006:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=0x52619e72dbac8000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 4800 25359 (662258333*q) 27336269603 228205006
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end
end ProximityPrize.SubmissionBinaryLower.uAYX
namespace ProximityPrize.SubmissionBinaryLower.uAC1
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem uDcZ:affineMoments 1048575 3140 20857 3141 = ![4934511,10329576360,0,0x267b099ef6c284,0x162077843bfbd14ed,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uDb8:affineMoments 1048575 3140 20857 20857 = ![60571609,677891301142,0,0x9dd56d292687976,0x21b667bb4818ad0d41d,0,0,0]:=by
 apply udB 1048575 3140 20857 3141 8858 0 3140 0 3141 0 0 (by decide) _ _ uDcZ
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uDb9:affineMoments 1048575 3140 20857 20858 = ![60574749,677956792122,0,0x9dd95479075f66c,0x21b7a5c3e2fe3baba63,0,0,0]:=by
 rw[show (20858:ℕ)=20857+1 by decide,momentsNext,uDb8]
 decide +kernel
theorem ufc:affineMoments 1048575 3140 20857 23998 = ![65504549,785939952432,5162321710,0xb6fd9f0446f5700,0x2a214fd5bac50e908c2,0x694c548cd74c0d46b,0x694c5bd283fc,8106135048510]:=by
 apply udB 1048575 3140 20857 20858 1570 1 3140 2 3138 2 (-2) (by decide) _ _ uDb9
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBfL:affineMoments 1048575 3139 20853 3140 = ![4931370,10319713620,0,0x2671a1ba988002,0x1619419f6ab955265,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem uBeq:affineMoments 1048575 3139 20853 20854 = ![60544473,677482308188,0,0x9dbd0c6e35b7e19,0x21aff040a69b4b9a7ef,0,0,0]:=by
 apply udB 1048575 3139 20853 3140 8857 0 3139 0 3140 0 0 (by decide) _ _ uBfL
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem uBez:affineMoments 1048575 3139 20853 23992 = ![65471133,785375341078,5157391910,0xb6dbf7bd98a86d7,0x2a1761058d2a3518d80,0x692d2f3cf8954c8bb,0x692d36807948,8095815334890]:=by
 apply udB 1048575 3139 20853 20854 1569 1 3138 2 3138 2 (-2) (by decide) _ _ uBeq
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3139 20853 23993 = ![65471133,785375341078,5157391910,0xb6dbf7bd98a86d7,0x2a1761058d2a3518d80,0x692d2f3cf8954c8bb,0x692d36807948,8095815334890]:=by
 rw[show (23993:ℕ)=23992+1 by decide,momentsNext,uBez]
 decide +kernel
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,978,11110227338,208,138,428107,10045483992,(if q=1 then 21153614178 else 37285603807),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
  uhe.allowance 7200 33417 36108417043 255847006 q (590818351*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem uA7V:rankKerD 7200 3140=132480124410/\localMoment 7200 3140=785540294457045:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7U:rankKerD 7200 3139=132445956980/\localMoment 7200 3139=785286284925265:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7X:rankKerD 7201 3140=132520422521/\localMoment 7201 3140=785865951651615:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7T:rankKerD 7199 3139=132405676410/\localMoment 7199 3139=784960821845835:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8F:rankKerD 8640 3140=197017022730/\localMoment 8640 3140=0x4cfdd00ad0235:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8E:rankKerD 8638 3139=196865927479/\localMoment 8638 3139=0x4ce9d76e2e417:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8J:rankKerD 9000 3140=215186291310/\localMoment 9000 3140=0x56fde4269030d:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA8I:rankKerD 8997 3139=214973884607/\localMoment 8997 3139=0x56e08c2741ac7:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uAC1
end
end
