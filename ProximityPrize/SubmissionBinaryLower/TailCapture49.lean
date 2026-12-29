import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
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
 .rw[z,zero_add] at h;exact b j u v l h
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
 .simp[hz]
 exfalso
 apply h
 by_cases hj:j=0<;>by_cases hv:v=0<;>simp[locC,c3,coeff_C,hj,hv,hz]
lemma paidW:Paid (locW:U):=by
 intro j u v l h
 by_cases hz:u=0
 .simp[hz]
 exfalso
 apply h
 by_cases hj:j=0<;>by_cases hv:1=v<;>simp[locW,c3,coeff_C,coeff_X,coeff_one,hj,hv,hz]
lemma paidX:Paid (X:U):=by
 intro j u v l h
 by_cases hz:u=0
 .simp[hz]
 exfalso
 apply h
 by_cases hj:1=j<;>by_cases hv:v=0<;>simp[c3,coeff_one,coeff_X,hj,hv,hz]
lemma paidXR:Paid (X*locR:U):=by
 intro j u v l h
 have eq:(X*locR:U).coeff j=if j=1 then C X else 0:=by
  rw[mul_comm];exact coeff_C_mul_X _ _
 rw[eq] at h
 split_ifs at h with hj
 .by_cases hv:v=0
  .by_cases hu:1=u
   .simp[hj,<-hu]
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
 .intro u
  apply paid_poly
  .intro v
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
  (fc:KerDIdx w WF 1→A) (F:ContactPoly A)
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
 .exact uyy primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 .have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact ubo.tests_zero F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 .have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   .exact (uAW9 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   .exact (uAlw dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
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
namespace ProximityPrize.SubmissionBinaryLower.UgZUtiCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK uck ucz udC ueF ueS ucb udR ucF uby uda ubY udo
open udH (udb feeRows)
open udj (regular three)
open ucg (count)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount)
open UgZCore
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem tail_debt_uti (c : Cfg) (hstep : c.excStep = 2) (hJs : 2 <= c.J + c.s) (n T H : ℕ) (ht : H <= T) :
    (Fintype.card (ud2 (Fin n) c.s (c.J + c.s) T H (fun _ => c.e)) : ℤ) -
     Fintype.card (ud7 (Fin n) c.s (c.J + c.s) T H (fun _ => c.e) (fun _ => 2)) <=
     n * (2 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) := by
  have single :
      (∑ i : Fin c.e, (((ugH c.s (c.J + c.s) T H i.val).card : ℤ) - (ugN c.s (c.J + c.s) T H 2 i.val).card)) <=
      2 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H := by
    have hsum : (∑ i ∈ Finset.range c.e, ((c.s : ℤ) + 2 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * (i : ℤ) + 1) * H)) =
        2 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H := by
      have hsplit : (∑ i ∈ Finset.range c.e, ((c.s : ℤ) + 2 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * (i : ℤ) + 1) * H)) =
          (2 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range c.e, ((c.s : ℤ) + 2 * i + 1)) +
          (H : ℤ) * (∑ i ∈ Finset.range c.e, ((c.s : ℤ) + 2 * i + 1) * (2 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, <- Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      have hu1 := sum_ufr c; have hu2 := sum_uf7 c; rw [hstep] at hu1 hu2
      push_cast at hu1 hu2; rw [hsplit, hu1, hu2]; ring
    rw [<- hsum, <- Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum; intro i _
    unfold ugH ugN; rw [card_box, card_box]
    have h1 : H <= T + i.val * H := ht.trans (Nat.le_add_right ..)
    have h2 : 2 <= c.J + c.s + 5 * i.val := hJs.trans (Nat.le_add_right ..)
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    have nn : 0 <= ((c.s : ℤ) + 3 * (i : ℕ) + 1) * (2 * (H : ℤ)) := by positivity
    nlinarith only [nn]
  have hr : (Fintype.card (ud2 (Fin n) c.s (c.J + c.s) T H (fun _ => c.e)) : ℤ) =
      (n : ℤ) * (∑ i : Fin c.e, ((ugH c.s (c.J + c.s) T H i.val).card : ℤ)) := by
    simp only [ud2, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  have hc : (Fintype.card (ud7 (Fin n) c.s (c.J + c.s) T H (fun _ => c.e) (fun _ => 2)) : ℤ) =
      (n : ℤ) * (∑ i : Fin c.e, ((ugN c.s (c.J + c.s) T H 2 i.val).card : ℤ)) := by
    simp only [ud7, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  rw [hr, hc, <- mul_sub, <- Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
theorem ugZ {c : Cfg} (cert : Cert c) (htight : c.isTight = false) (hstep : c.excStep = 2)
    {u₀ u₁ : I -> K} {q : ℕ} (hq : q = 1 \/ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i <= 3) (hi : f.WF <= 5669469) (_n3 : (three f).card <= 95315)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K -> K[X]) (Az : K -> Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 82131)
    (pass : c.udx q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1 * q + 2097152 * (42 * q)) := by
  classical
  have ok := of_decide_eq_true cert.hok
  have hs1 : 1 <= c.s := by omega
  have hJs2 : 2 <= c.J + c.s := by omega
  let H := mixed q f.F; let h := seedDegree d; let T := c.aux1 * q
  obtain ⟨hT, hbud⟩ := setup_budget cert hq f window kcap hi d red pass
  simp only [htight, Bool.false_eq_true, ↓reduceIte, sub_zero] at hbud
  have rr := rr_tests cert T H
  have td := (tail_debt_uti c hstep hJs2 (excTwo f).card T H hT).trans_eq (by rw [ud4])
  have num_surp :
      (∑ i, Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (regular f).card * Fintype.card (ubo.Tests (c.b + c.r) c.s c.r c.J (T + c.s * H)) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i, Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e) (fun _ => 2)) := by
    apply Int.ofNat_lt.mp; push_cast; rw [rr]; dsimp only [T, H, h] at hbud td ⊢; push_cast at hbud td ⊢; linarith only [hbud, td]
  obtain ⟨r, rmem, ronto⟩ := uex (regular f)
  obtain ⟨e, emem, eonto⟩ := uex (excTwo f)
  choose L Ln Lb Lf using fun i => exc_tail c f le_rfl (e i) (emem i)
  have facts (j : Fin (regular f).card) := ueH c f (r j) (rmem j)
  have num_full :
      (∑ i, Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (∑ j, Fintype.card (ubo.Tests (c.primaryDepth f (r j)) c.s c.r c.J (T + c.s * H))) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - wdeg wY f.F) (c.s - 1) q (T - mixed q f.F) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i, Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _ => c.e) (fun _ => 2)) := by
    have tc := ugx (fun j => c.primaryDepth f (r j)) c.s c.r c.J (T + c.s * H) (fun j => (facts j).2.2.1)
    have gc := ugk (congrArg (c.weight f - ·) f.fw) wY (c.s - 1) q (T - H) (c.J - 4) d.natDegree h
    rw [tc, gc]; exact num_surp
  have cover (i : I) (hi' : i ∈ regular f) : ∃ j, r j = i /\ c.r = c.r := by
    obtain ⟨j, hj⟩ := ronto i hi'; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : c.missDepth f i ≠ 0) :
      (∃ j, r j = i /\ c.r = c.missDepth f i) \/ (∃ j, e j = i /\ c.e = c.missDepth f i) := by
    by_cases hr : i ∈ regular f
    . obtain ⟨j, hj⟩ := ronto i hr; exact Or.inl ⟨j, hj, (ueH c f i hr).2.2.2.symm⟩
    by_cases he : i ∈ excTwo f
    . obtain ⟨j, hj⟩ := eonto i he; exact Or.inr ⟨j, hj, (exc_site c f i he).2.2.symm⟩
    . simp [Cfg.missDepth, hr, he] at non
  have cd := (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := uti
    (J := c.J) (JB := c.J + c.s) (by decide : 1 < wY) hs1 hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (c.primaryDepth f) (c.missDepth f)
    (fun _ => c.r) (fun _ => c.e) (fun _ => 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d red.1 red.2.1 cd (fun j => (facts j).1) (fun j => (facts j).2.1)
    L (fun _ => 2) (fun _ => hJs2) Ln (fun _ => by decide) Lb Lf (fun j => (exc_site c f (e j) (emem j)).2.1) num_full
  exact finish_ugZ cert hq f window kcap hi S P Az native gap Q E proper qcap ec sc wt ordQ capQ
end ProximityPrize.SubmissionBinaryLower.UgZUtiCore
