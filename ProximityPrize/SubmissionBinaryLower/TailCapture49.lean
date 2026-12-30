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
  (g:U →ₗ[K] (Fibre K)[X]) (Q:ℕ→U →ₗ[K] Fibre K) (u:U)
  (mR J T H d b:ℕ) (hT:H≤ T) (hd:d≤ J)
  (hF: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG: ∀ j,Bounds ((g u).coeff j) (mR+2*j) J T)
  (hQ: ∀ i< b,Bounds (Q i u) (mR+2*i) (J+5*i-d) (T+i*H-H)):
  ∀ i< b,errorTerm F a L g Q i u∈supp (ugH mR J T H i):=by
 have step (i:ℕ) (hi:i≤ b) (j:ℕ):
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
  (v:U × ut0 K s J T H d b) (hH:H≤ T) (hd:d≤ J)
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
  (v:U × ut0 K s J T H d b) (hH:H≤ T) (hd:d≤ J) (hLne:L≠0)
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
theorem uAW9 {w W s q T:ℕ} (hw:1< w) (x:K) (y:K[X]) (hy:y.natDegree≤ q)
  (u:Global K w W s q T) (j:ℕ):
  Bounds ((localSource x y u).coeff j) (s+2*j) (W/(w-1)) T:=by
 have h:=ukd.sum (J:=W/(w-1)) (T:=T) x y q hy (by omega:0< w) (decode (width q T) u)
 have wt (e:KerDIdx w W s) (hn:decode (width q T) u e≠0):
   (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T:=by
  have hg:=u0F (fun e:KerDIdx w W s=> q*grade e.1) T u e hn
  change (decode (width q T) u e).natDegree+q*grade e.1≤ T at hg
  have he:2*e.1.2.2.1+e.1.2.1≤ grade e.1:=by unfold grade;omega
  have:=Nat.mul_le_mul_left q he;omega
 have wy (e:KerDIdx w W s) (_:decode (width q T) u e≠0):2*e.1.2.2.1+e.1.2.1≤ W/(w-1):=by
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
  {w W s q T J:ℕ} (hw:1< w) (x:K) (y:K[X]) (hy:y.natDegree≤ q)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) (j:ℕ):
  Bounds ((localSource x y (gradedNative a w W s q T J u)).coeff j) (s+2*j) (J+s) T:=by
 let v:=gradedNative a w W s q T J u
 have hw0:0< w:=by omega
 have h:=ukd.sum (J:=J+s) (T:=T) x y q hy hw0 (decode (width q T) v)
 have wt (e:KerDIdx w W s) (hn:decode (width q T) v e≠0):
   (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T:=by
  have hg:=u0F (fun e:KerDIdx w W s=> q*uck.grade e.1) T v e hn
  change (decode (width q T) v e).natDegree+q*uck.grade e.1≤ T at hg
  have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  unfold uck.grade at hg
  omega
 have wy (e:KerDIdx w W s) (hn:decode (width q T) v e≠0):
   2*e.1.2.2.1+e.1.2.1≤ J+s:=by
  have identity:coord (gradedSource a w W s q T J u) e=decode (width q T) v e:=by
   rw[←u8S an ab w W s q T J hw u]
   change coord (∑ e',cC (decode (width q T) v e')*ucS e'.1) e=_
   exact coord_sum hw0 _ _
  by_contra! he
  apply hn
  rw[←identity]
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
   ·simp[hj,←hu]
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
lemma expanded {w WF:ℕ} (x:K) (y:A) (fc:KerDIdx w WF 1→ A):
  expand (Fibre K) 2 (localized x y fc)=contact x y (∑ e,cC (fc e)*ucS e.1):=by
 unfold localized
 rw[map_sum,map_sum]
 apply Finset.sum_congr rfl
 intro e _
 rw[map_mul,map_mul,uCBw]
 simp[locC,cC,contact,bi]
theorem uAHz {w WF q H:ℕ} (hw:0< w) (x:K) (y:A) (hy:y.natDegree≤ q)
  (fc:KerDIdx w WF 1→A) (F:ContactPoly A)
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (ordeg:∀i,(F.coeff i).natDegree≤5) (slope:F.natDegree=1)
  (bad:evalXAt (F.coeff 1) x=0) (j:ℕ):
  Bounds ((localized x y fc).coeff (j+1)) (2*(j+1)) 5 H:=by
 have h:=uAHy hw x y hy fc F heq height ordeg j
 refine ⟨?_,h.ordinate,h.seed⟩
 have hh:=uCee x y F slope bad (2*(j+1))
 rw[heq,←expanded,coeff_expand_mul' (by decide:0<2)] at hh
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
abbrev ud7 (B:Type*) (s JB T H:ℕ) (depth degree:B→ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(ugN s JB T H (degree i) j.val)
abbrev ud2 (B:Type*) (s JB T H:ℕ) (depth:B→ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(ugH s JB T H j.val)
theorem uCPN {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth regularPrimary:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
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
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s≤2*l+j → j≤ J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)→ K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ud7 B s JB T H exceptionalDepth db→ K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ ubo.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→ K) :=
  LinearMap.pi (fun i =>
   (ubo.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ut0 K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs49 K s JB T H (exceptionalDepth i) :=
  (ug8.urh (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ud2 B s JB T H exceptionalDepth→ K) :=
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
 have unique:∀ u,rows u=0 → out u=0 → u=0:=by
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
    (((r:R)→ ubo.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→ K)×(ud2 B s JB T H exceptionalDepth→ K)))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)→ K)<Module.finrank K ((U×V)×C):=by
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
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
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
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤ J+4*s →
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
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
private theorem uATn (n:ℕ) (h:n≤5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[←map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem uti {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (hirrK:Irreducible (liftCRat F))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree≤ q)
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E→ Fibre K) (db:E→ℕ)
  (hd: ∀ i,db i≤ JB) (hLne: ∀ i,L i≠0)
  (er5: ∀ i,er i≤5) (hL: ∀ i,Bounds (L i) 0 (db i) H)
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
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   ubm Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z∉excluded,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ w→evalContact (ubu F z) P=0 →
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈fits then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=uCPR hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=> (X:Fibre K)^er i) L db hd hLne
  (fun i=> uATn (er i) (er5 i)) hL bad0 surplus
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree≤ J+4*s:=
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

theorem tail_debt_uti (c : Cfg) (hstep : c.excStep = 2) (hJs : 2 ≤ c.J + c.s) (n T H : ℕ) (ht : H ≤ T) :
    (Fintype.card (ud2 (Fin n) c.s (c.J + c.s) T H (fun _ => c.e)) : ℤ) -
     Fintype.card (ud7 (Fin n) c.s (c.J + c.s) T H (fun _ => c.e) (fun _ => 2)) ≤
     n * (2 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H) := by
  have single :
      (∑ i : Fin c.e, (((ugH c.s (c.J + c.s) T H i.val).card : ℤ) - (ugN c.s (c.J + c.s) T H 2 i.val).card)) ≤
      2 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H := by
    have hsum : (∑ i ∈ Finset.range c.e, ((c.s : ℤ) + 2 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * (i : ℤ) + 1) * H)) =
        2 * c.ufrV * ((T : ℤ) + 1) + c.uf7V * H := by
      have hsplit : (∑ i ∈ Finset.range c.e, ((c.s : ℤ) + 2 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + ((c.J : ℤ) + c.s + 5 * (i : ℤ) + 1) * H)) =
          (2 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range c.e, ((c.s : ℤ) + 2 * i + 1)) +
          (H : ℤ) * (∑ i ∈ Finset.range c.e, ((c.s : ℤ) + 2 * i + 1) * (2 * (i : ℤ) + ((c.J : ℤ) + c.s) + 5 * i + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      have hu1 := sum_ufr c; have hu2 := sum_uf7 c; rw [hstep] at hu1 hu2
      push_cast at hu1 hu2; rw [hsplit, hu1, hu2]; ring
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum; intro i _
    unfold ugH ugN; rw [card_box, card_box]
    have h1 : H ≤ T + i.val * H := ht.trans (Nat.le_add_right ..)
    have h2 : 2 ≤ c.J + c.s + 5 * i.val := hJs.trans (Nat.le_add_right ..)
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    have nn : 0 ≤ ((c.s : ℤ) + 3 * (i : ℕ) + 1) * (2 * (H : ℤ)) := by positivity
    nlinarith only [nn]
  have hr : (Fintype.card (ud2 (Fin n) c.s (c.J + c.s) T H (fun _ => c.e)) : ℤ) =
      (n : ℤ) * (∑ i : Fin c.e, ((ugH c.s (c.J + c.s) T H i.val).card : ℤ)) := by
    simp only [ud2, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  have hc : (Fintype.card (ud7 (Fin n) c.s (c.J + c.s) T H (fun _ => c.e) (fun _ => 2)) : ℤ) =
      (n : ℤ) * (∑ i : Fin c.e, ((ugN c.s (c.J + c.s) T H 2 i.val).card : ℤ)) := by
    simp only [ud7, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  rw [hr, hc, ← mul_sub, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)

theorem ugZ {c : Cfg} (cert : Cert c) (htight : c.isTight = false) (hstep : c.excStep = 2)
    {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5671495) (_n3 : (three f).card ≤ 96465)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 83001)
    (pass : c.udx q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1 * q + 2097152 * (42 * q)) := by
  classical
  have ok := of_decide_eq_true cert.hok
  have hs1 : 1 ≤ c.s := by omega
  have hJs2 : 2 ≤ c.J + c.s := by omega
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
  have cover (i : I) (hi' : i ∈ regular f) : ∃ j, r j = i ∧ c.r = c.r := by
    obtain ⟨j, hj⟩ := ronto i hi'; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : c.missDepth f i ≠ 0) :
      (∃ j, r j = i ∧ c.r = c.missDepth f i) ∨ (∃ j, e j = i ∧ c.e = c.missDepth f i) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr; exact Or.inl ⟨j, hj, (ueH c f i hr).2.2.2.symm⟩
    by_cases he : i ∈ excTwo f
    · obtain ⟨j, hj⟩ := eonto i he; exact Or.inr ⟨j, hj, (exc_site c f i he).2.2.symm⟩
    · simp [Cfg.missDepth, hr, he] at non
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


namespace ProximityPrize.SubmissionBinaryLower.JetTail78
open Polynomial ubi ubw ucK uck uf8
open ucz udC ueF ug8 ukd ufW ukL
open scoped BigOperators Classical
set_option maxHeartbeats 670000
set_option maxRecDepth 4500
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "D" => Fibre K
local notation "U" => LocalPoly (Polynomial K)
local notation (priority := high) "X" => Polynomial.X
/-- Replace T by X² and W by W+XR. The combination W²+TR² then loses
its R dependence. The first two coefficients record a remainder and its
formal derivative in W. -/
def shear : D →+* U :=
 eval₂RingHom (C.comp C) (locW+X*locR)
def shift : U →+* U := eval₂RingHom (R:=D) (S:=U) (shear (K:=K)) ((X:U)^2)

theorem shear_jet (q:D):
 (shear q).coeff 0=q ∧ (shear q).coeff 1=C X*q.derivative:=by
 induction q using Polynomial.induction_on' with
 | add p q hp hq =>
   simp only [map_add,coeff_add,hp.1,hq.1,hp.2,hq.2,mul_add, and_self]
 | monomial n a =>
   rw[← C_mul_X_pow_eq_monomial]
   have h (m:ℕ) : (shear ((X:D)^m)).coeff 0=(X:D)^m ∧
       (shear ((X:D)^m)).coeff 1=C X*derivative ((X:D)^m):=by
    induction m with
    | zero=>simp only[pow_zero,map_one,Polynomial.coeff_one,derivative_one,mul_zero];simp
    | succ m ih=>
     have x:shear (X:D)=locW+X*locR:=by simp[shear]
     rw[pow_succ,derivative_mul,map_mul,x,mul_coeff_zero,mul_coeff_one,ih.1,ih.2]
     simp[locW,locR,coeff_X_mul,derivative_X]
     <;>ring
   have v:shear (C a)=C (C a):=by simp[shear]
   rw[map_mul,v,coeff_C_mul,coeff_C_mul,(h n).1,(h n).2,derivative_mul,derivative_C]
   simp;ring

theorem shift_C (q:D): shift (C q)=shear q:=by simp[shift]
theorem shift_X: shift (X:U)=X^2:=by simp[shift]
theorem shift_jet (p:U):
 (shift p).coeff 0=p.coeff 0 ∧ (shift p).coeff 1=C X*(p.coeff 0).derivative:=by
 have e:shift p=shift p.divX*X^2+shear (p.coeff 0):=by
  rw[←shift_C,←shift_X,←map_mul,←map_add,p.divX_mul_X_add]
 rw[e]
 simpa only[coeff_add,coeff_mul_X_pow',show ¬2≤0 by decide,show ¬2≤1 by decide,if_false,zero_add] using shear_jet (p.coeff 0)

theorem shift_W: shift (locW:U)=locW+X*locR:=by simp[shift,shear,locW]
theorem shift_R: shift (locR:U)=locR:=by simp[shift,shear,locR]
theorem shift_U: shift (localU:U)=locW^2:=by
 change shift ((locW:U)^2+X*locR^2)=_
 rw[map_add,map_pow,shift_W,map_mul,shift_X,map_pow,shift_R]
 linear_combination ((X:U)*locR*locW+(X:U)^2*locR^2)*CharTwo.two_eq_zero (R:=U)

def liftTerm (n:ℕ): B →ₗ[K] U where
 toFun c:= C (C c)*locW^(n%2)*localU^(n/2)
 map_add' a b:=by simp only[map_add,add_mul]
 map_smul' c a:=by
  rw[RingHom.id_apply,←Polynomial.smul_C,←Polynomial.smul_C,smul_mul_assoc,smul_mul_assoc]
def liftQ : D →ₗ[K] U := Polynomial.lsum liftTerm

theorem shift_lift (q:D):
 shift (liftQ q)=C q+X*C (C X*q.derivative):=by
 induction q using Polynomial.induction_on' with
 | add p q hp hq=>
   rw[map_add,map_add,hp,hq,map_add,map_add,mul_add,map_add];ring
 | monomial n a =>
   have mon:liftQ (monomial n a)=C (C a)*locW^(n%2)*localU^(n/2):=by
    change (monomial n a).sum (fun j v=>(liftTerm j) v)=_
    rw[sum_monomial_index a _ (by exact map_zero (liftTerm n))]
    rfl
   have v:shift (C (C a))=C (C a):=by simp[shift,shear]
   rw[mon,map_mul,map_mul,v,map_pow,shift_W,map_pow,shift_U,←C_mul_X_pow_eq_monomial]
   have h (m:ℕ) : derivative ((X:D)^(2*m))=0:=by
    rw[mul_comm,pow_mul,pow_two,derivative_mul]
    linear_combination (derivative ((X:D)^m)*(X:D)^m)*CharTwo.two_eq_zero (R:=D)
   have t:n=2*(n/2) ∨ n=2*(n/2)+1:=by omega
   rcases t with e|e
   ·rw[show n%2=0 by omega,pow_zero,mul_one,←pow_mul,derivative_mul,derivative_C,
      show derivative ((X:D)^n)=0 by rw[e];exact h _]
    simp only[zero_mul,mul_zero,add_zero,map_zero,map_mul,map_pow]
    rw[←e];rfl
   ·rw[show n%2=1 by omega,pow_one,←pow_mul]
    generalize n/2=m at *
    rw[e,pow_succ,derivative_mul,derivative_C,derivative_mul,h,derivative_X]
    simp only[zero_mul,mul_zero,zero_add,add_zero,mul_one,map_mul,map_pow,locW,locR]
    ring
theorem lift_zero (q:D):(liftQ q).coeff 0=q:=by
 rw[←(shift_jet (liftQ q)).1,shift_lift,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
def Limit (P:U) (r j z:ℕ):Prop:=∀ i,Bounds (P.coeff i) r j z
theorem Limit.mono {P:U} {r j z r' j' z':ℕ} (h:Limit P r j z)
 (hr:r≤r') (hj:j≤j') (hz:z≤z'):Limit P r' j' z':=
 fun i=>(h i).mono hr hj hz
theorem limit_sum {ι:Type*} (s:Finset ι) (g:ι→U) {r j z:ℕ}
 (h:∀ a∈s,Limit (g a) r j z):Limit (∑ a∈s,g a) r j z:=by
 intro i
 rw[finsetSum_coeff]
 apply (in_box _ _ _ _).mp
 exact Submodule.sum_mem _ fun a ha=>(in_box _ _ _ _).mpr (h a ha i)
theorem Limit.mul {P Q:U} {r j z r' j' z':ℕ} (h:Limit P r j z) (q:Limit Q r' j' z'):
 Limit (P*Q) (r+r') (j+j') (z+z'):=by
 intro i
 rw[coeff_mul]
 apply (in_box _ _ _ _).mp
 exact Submodule.sum_mem _ fun a _=>(in_box _ _ _ _).mpr ((h a.1).mul (q a.2))
theorem Limit.add {P Q:U} {r j z:ℕ} (h:Limit P r j z) (q:Limit Q r j z):
 Limit (P+Q) r j z:=by
 intro i
 rw[coeff_add]
 apply (in_box _ _ _ _).mp
 exact Submodule.add_mem _ ((in_box _ _ _ _).mpr (h i)) ((in_box _ _ _ _).mpr (q i))
theorem Limit.sub {P Q:U} {r j z:ℕ} (h:Limit P r j z) (q:Limit Q r j z):
 Limit (P-Q) r j z:=by
 intro i
 rw[coeff_sub]
 exact (h i).sub (q i)
theorem limit_C {p:D} {r j z:ℕ} (hp:Bounds p r j z):Limit (C p) r j z:=by
 intro i; cases i with
 | zero=>simpa only[coeff_C_zero] using hp
 | succ i=>rw[coeff_C_of_ne_zero (by omega)];exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
theorem limit_zero (r j z:ℕ):Limit (0:U) r j z:=by
 intro i;rw[coeff_zero];exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
theorem limit_X:Limit (X:U) 0 0 0:=by
 intro i;cases i with
 | zero=>simpa only[locT,zero_mul,mul_zero,add_zero] using (ukd.spatial (K:=K)) 0
 | succ i=>cases i with
  | zero=>
   rw[coeff_X_one]
   have hh:=(ukd.const (1:A)) 0
   unfold locC at hh
   rw[coeff_C_zero,map_one,map_one,natDegree_one] at hh
   simpa using hh
  | succ i=>rw[coeff_X,if_neg (by omega)];exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
theorem limit_R:Limit (locR:U) 1 0 0:=by
 apply limit_C
 simpa only[locR,coeff_C_zero,mul_zero,add_zero] using (ukd.linearSlope (K:=K)) 0
theorem limit_W:Limit (locW:U) 0 1 0:=by
 apply limit_C
 simpa only[locW,coeff_C_zero,mul_zero,add_zero] using (ukd.ordinate (K:=K)) 0
theorem limit_scalar (q:A):Limit (locC q) 0 0 q.natDegree:=by
 apply limit_C
 simpa only[locC,coeff_C_zero,mul_zero,add_zero] using (ukd.const q) 0
theorem Limit.pow {P:U} {r j z:ℕ} (h:Limit P r j z) (k:ℕ):
 Limit (P^k) (k*r) (k*j) (k*z):=by
 induction k with
 | zero=>simpa [locC] using (limit_scalar (1:A))
 | succ k ih=>simpa only[pow_succ,Nat.succ_mul] using ih.mul h
theorem Limit.lower {P:U} {r j z:ℕ} (h:Limit (shift P) r j z) (hp:P.coeff 0=0):
 Limit (shift P.divX) r j z:=by
 have e:shift P=shift P.divX*X^2:=by
  rw[←shift_X,←map_mul]
  have f:=P.divX_mul_X_add
  rw[hp,map_zero,add_zero] at f
  rw[f]
 intro i
 specialize h (i+2)
 rw[e,coeff_mul_X_pow] at h
 exact h
theorem limit_basis (x:K) (y:A) (q:ℕ) (hy:y.natDegree≤q) (k r b a:ℕ):
 Limit (shift (udF (C x) y (k,r,b,a))) (k+r) (2*b+r) (q*(2*b+r)):=by
 have hh (p:A):shift (locC p)=locC p:=by simp[locC,shift,shear]
 have e:Limit (locC (C x)*locR:U) 1 1 q:=
  ((limit_scalar (C x)).mul limit_R).mono (by simp) (by simp) (by simp)
 have g:Limit (locC y+locC (C x)*locR+(locW+X*locR)) 1 1 q:=
  (((limit_scalar y).mono (by decide) (by decide) hy).add e).add
   ((limit_W.mono (by decide) le_rfl (by omega)).add
    ((limit_X.mul limit_R).mono (by decide) (by decide) (by omega)))
 have t:Limit (locC ((C x:A)^2)+X^2) 0 0 0:=
  ((limit_scalar _).mono le_rfl le_rfl (by rw[←map_pow,natDegree_C])).add
   ((limit_X.pow 2).mono (by decide) (by decide) (by decide))
 have b0:Limit (locC (y^2)+locW^2) 0 2 (2*q):=
  ((limit_scalar _).mono le_rfl (by decide) (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hy))).add
   ((limit_W.pow 2).mono (by decide) (by decide) (by omega))
 unfold udF locT
 simp only[map_mul,map_add,map_pow,hh,shift_X,shift_U,shift_R,shift_W]
 convert (((limit_R.pow k).mul (g.pow r)).mul (t.pow a)).mul (b0.pow b) using 1 <;>ring
theorem native {w W s J T:ℕ} (x:K) (y:A) (q:ℕ) (hy:y.natDegree≤q) (hw:0<w)
 (fc:KerDIdx w W s→A)
 (wt:∀ e,fc e≠0→ (fc e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤T)
 (cap:∀ e,fc e≠0→2*e.1.2.2.1+e.1.2.1≤J):
 Limit (shift (localized x y fc)) s J T:=by
 unfold localized
 rw[map_sum]
 apply limit_sum
 intro e _
 by_cases nz:fc e=0
 ·simp only[nz,locC,map_zero,zero_mul];exact limit_zero _ _ _
 have a:=wt e nz
 have b:=cap e nz
 have h (p:A):shift (locC p)=locC p:=by simp[locC,shift,shear]
 rw[map_mul,h]
 rcases e with ⟨⟨k,r,u,v⟩,he⟩
 exact ((limit_scalar _).mul (limit_basis x y q hy k r u v)).mono
  (by have h0:=((uew w W s hw k r u v).mp he).2.1;omega) (by simpa using b) a
theorem thin {p:D} {r:ℕ} (h:WtLE 1 0 0 r p) (b a:ℕ) (hr:r<a):
 (p.coeff b).coeff a=0:=by
 apply Polynomial.ext
 intro l
 rw[coeff_zero]
 by_contra ne
 have u:=h a b l ne
 omega
theorem thin_C {p:D} (h:WtLE 1 0 0 0 p) (b:ℕ):
 p.coeff b=C ((p.coeff b).coeff 0):=by
 apply Polynomial.ext
 rintro (_|a)
 ·rw[coeff_C_zero]
 ·rw[coeff_C_of_ne_zero (by omega),thin h b _ (by omega)]
theorem thin_mul {p q:D} (h:WtLE 1 0 0 0 p) (b a:ℕ):
 ((p*q).coeff b).coeff a=∑ ij∈Finset.antidiagonal b,
   (p.coeff ij.1).coeff 0*(q.coeff ij.2).coeff a:=by
 rw[coeff_mul,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro ij _
 rw[thin_C h ij.1,coeff_C_mul,coeff_C_zero]
theorem cancel {L q:D} {r:ℕ} (h:WtLE 1 0 0 0 L) (nz:L.coeff 0≠0)
 (hq:WtLE 1 0 0 r (L*q)):WtLE 1 0 0 r q:=by
 have nz0:(L.coeff 0).coeff 0≠0:=by
  intro e;apply nz;rw[thin_C h 0,e,map_zero]
 intro a b l ne
 by_contra! bad
 have hr:r<a:=by omega
 suffices u:∀m, (q.coeff m).coeff a=0 by exact ne (by rw[c3,u,coeff_zero])
 intro m
 induction m using Nat.strong_induction_on with
 | ind m ih=>
  have ui:=thin hq m a hr
  rw[thin_mul h,Finset.sum_eq_single_of_mem (0,m) (by simp)] at ui
  ·exact (mul_eq_zero.mp ui).resolve_left nz0
  ·intro ij mem nn
   have:=Finset.HasAntidiagonal.mem_antidiagonal.mp mem
   have lt:ij.2<m:=by
    by_contra! le;apply nn;ext<;>simp<;>omega
   rw[ih ij.2 lt,mul_zero]

theorem derBound {p:D} {r j z:ℕ} (h:Bounds p r j z):Bounds p.derivative r j z:=by
 have sub (a b l:ℕ) (hn:c3 p.derivative a b l≠0):c3 p a (b+1) l≠0:=by
  intro he
  apply hn
  have eq:p.derivative.coeff b=(b+1) • p.coeff (b+1):=by
   rw[coeff_derivative,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm]
  unfold c3 at *
  rw[eq,Polynomial.coeff_smul,Polynomial.coeff_smul,he,smul_zero]
 refine ⟨fun a b l hn=>?_,fun a b l hn=>?_,fun a b l hn=>?_⟩
 ·have:=h.slope _ _ _ (sub a b l hn);omega
 ·have:=h.ordinate _ _ _ (sub a b l hn);omega
 ·have:=h.seed _ _ _ (sub a b l hn);omega

theorem raised {p q:D} {P:U} {r j z w h:ℕ}
 (hp:Limit (shift P) r w h) (he:P.coeff 0=p*q) (hb:Bounds q r j z)
 (ht:WtLE 1 0 0 0 p) (nz:p.coeff 0≠0) (ev:p.derivative=0):
 Limit (shift (liftQ q)) r j z:=by
 have h:=hp 1
 rw[(shift_jet P).2,he,derivative_mul,ev,zero_mul,zero_add,mul_left_comm] at h
 have y:Bounds (C X:D) 1 0 0:=by
  simpa only[locR,coeff_C_zero] using (limit_R (K:=K) 0)
 have v:=y.mul (derBound hb)
 have d:Bounds ((C X:D)*q.derivative) r j z:=
  ⟨cancel ht nz h.slope,by simpa using v.ordinate,by simpa using v.seed⟩
 rw[shift_lift]
 exact (limit_C hb).add ((limit_X.mul (limit_C d)).mono (by omega) (by omega) (by omega))

def fac:D[X]:=locW*localU
theorem fac_zero:(fac:U).coeff 0=(X:D)^3:=by
 simp[fac,localU,locW,locT,pow_two];ring
theorem facLimit:Limit (shift (fac:U)) 1 5 0:=by
 rw[fac,map_mul,shift_W,shift_U]
 have g:Limit (locW+X*locR:U) 1 1 0:=(limit_W.mono (by decide) le_rfl le_rfl).add
  ((limit_X.mul limit_R).mono (by decide) (by decide) (by decide))
 exact (g.mul (limit_W.pow 2)).mono (by decide) (by decide) (by decide)
section
variable {S:Type*} [CommRing S] {F G P:S[X]} {a l:S} {n:ℕ}
local notation "Row" => remainderConditions F a l
private theorem dropX (g:S[X]):(g*X).divX=g:=by ext;rw[coeff_divX,coeff_mul_X]
private theorem step_sub (p q:S[X]): (p-q).divX=p.divX-q.divX:=by
 ext; simp only[coeff_divX,coeff_sub]
private theorem rowSub (g:Row n G) (h:Row n P):Row n (G-P):=by
 induction n generalizing G P with
 | zero=>trivial
 | succ n ih=>
  obtain ⟨q,e,u⟩:=g
  obtain ⟨r,d,v⟩:=h
  refine ⟨q-r,by rw[coeff_sub,e,d,mul_sub],?_⟩
  rw[map_sub,show C a*(G-P)-F*(C q-C r)=C a*G-F*C q-(C a*P-F*C r) by ring,step_sub]
  exact ih u v
private theorem rowZero (F:S[X]) (a l:S) (n:ℕ):remainderConditions F a l n 0:=by
 induction n with
 | zero=>trivial
 | succ n ih=> exact ⟨0,by simp,by simpa using ih⟩
private theorem rowF (h:F.coeff 0=a*l) (n:ℕ):Row n F:=by
 cases n with
 | zero=>trivial
 | succ n=>exact ⟨a,by rw[h,mul_comm],by rw[mul_comm,sub_self,divX_zero];exact rowZero _ _ _ _⟩
private theorem stepMul (p q:S[X]):
 (p*q).divX = p.divX*q+C (p.coeff 0)*q.divX:=by
 apply (show Function.Injective (fun x:S[X]=>x*X) from Function.LeftInverse.injective (g:=Polynomial.divX) dropX)
 dsimp only
 have eq (r:S[X]):r.divX*X=r-C (r.coeff 0):=eq_sub_of_add_eq r.divX_mul_X_add
 rw[eq,mul_coeff_zero,map_mul]
 linear_combination -q*(eq p) - C (p.coeff 0)*(eq q)
private theorem rowMul (h:F.coeff 0=a*l) (g:Row n G) (p:S[X]):Row n (G*p):=by
 induction n generalizing G p with
 | zero=>trivial
 | succ n ih=>
  obtain ⟨q,e,u⟩:=g
  refine ⟨q*p.coeff 0,by rw[mul_coeff_zero,e,mul_assoc],?_⟩
  have eq:C a*(G*p)-F*C (q*p.coeff 0)=
    (C a*G-F*C q)*p-F*(-C q*(p.divX*X)):=by
   rw[map_mul,eq_sub_of_add_eq p.divX_mul_X_add];ring
  have z:(C a*G-F*C q).coeff 0=0:=by rw[coeff_sub,coeff_C_mul,mul_coeff_zero,h,e,coeff_C_zero];ring
  rw[eq,step_sub,stepMul,z,map_zero,zero_mul,add_zero,
   show F*(-C q*(p.divX*X))=F*(-C q*p.divX)*X by ring,dropX]
  exact rowSub (ih u _) (ih (rowF h n) _)

private theorem adapt (h:F.coeff 0=a*l) (g:Row n G) (p q:S[X])
 (hp:p.coeff 0=a)
 (v:Row n ((p*G-F*q).divX)):
 Row n ((C a*G-F*C (q.coeff 0)).divX):=by
 have e:C a*G-F*C (q.coeff 0) = (p*G-F*q)-(G*p.divX)*X-(F*(-q.divX))*X:=by
  rw[←hp]
  linear_combination G*p.divX_mul_X_add - F*q.divX_mul_X_add
 rw[e,step_sub,step_sub,dropX,dropX]
 exact rowSub (rowSub v (rowMul h g _)) (rowMul h (rowF h n) _)
end
def special (L:D) (t:ℕ):Prop:=
 t=2 ∨ (t=1 ∧ L.coeff 0≠0 ∧ L.derivative=0)
def multFac (er:ℕ):U:=if er=3 then fac else localU^2

theorem multFac_zero {er:ℕ} (he:er=3∨er=4):
 (multFac er:U).coeff 0=(X:D)^er:=by
 rcases he with rfl|rfl
 ·exact fac_zero
 ·simp[multFac,localU,locW,locT,pow_succ];ring

theorem multFac_limit (er:ℕ):
 Limit (shift (multFac er:U)) 1 5 0:=by
 unfold multFac
 split
 ·exact facLimit
 ·rw[map_pow,shift_U]
  exact ((limit_W.pow 2).pow 2).mono (by decide) (by decide) (by decide)

theorem raiseT {p q:D} {P:U} {r j z w h t:ℕ}
 (hp:Limit (shift P) r w h) (he:P.coeff 0=p*q) (hb:Bounds q r j z)
 (ht:WtLE 1 0 0 0 p) (sp:special p t):
 Limit (shift (liftQ q)) (r+t-1) j z:=by
 rcases sp with rfl|⟨rfl,nz,ev⟩
 ·have y:Bounds (C X:D) 1 0 0:=by simpa only[locR,coeff_C_zero] using (limit_R (K:=K) 0)
  have v:=y.mul (derBound hb)
  rw[shift_lift]
  exact ((limit_C hb).mono (by omega) le_rfl le_rfl).add
   ((limit_X.mul (limit_C v)).mono (by omega) (by omega) (by omega))
 ·exact (raised hp he hb ht nz ev).mono (by omega) le_rfl le_rfl

def inp (s j T H d t i:ℕ):=box (s+t*i) (j+5*i-d) (T+i*H-H)
def out (s j T H t i:ℕ):=box (s+t*i) (j+5*i) (T+i*H)
abbrev Vars (K:Type) [Field K] (s j T H d t b:ℕ):=udC.Aux K b (inp s j T H d t)
abbrev Eqs (K:Type) [Field K] (s j T H t b:ℕ):=udC.Aux K b (out s j T H t)
variable {V:Type*} [AddCommGroup V] [Module K V]
variable {s j T H d t b:ℕ}
local notation "Y" => (V × Vars K s j T H d t b)

def slot (i:ℕ):Y →ₗ[K] D:=
 if h:i<b then
  (comb3 (inp s j T H d t i)).comp ((LinearMap.proj (⟨i,h⟩:Fin b)).comp (LinearMap.snd K _ _))
 else 0

theorem slotBound (u:Y) (i:ℕ) (hi:i<b):
 Bounds (slot i u) (s+t*i) (j+5*i-d) (T+i*H-H):=by
 apply (in_box _ _ _ _).mp
 rw[slot,dif_pos hi]
 exact u6f _ _

def minus {W:Type*} [AddCommGroup W] [Module K W] (P Q:V →ₗ[K] W):V →ₗ[K] W:=P-Q
def advance (F:U) (er:ℕ) (P:V →ₗ[K] U) (Q:V →ₗ[K] D):V →ₗ[K] U:=
 divMap.comp (minus (K:=K) (V:=V) (W:=U) ((LinearMap.mulLeft K (multFac er)).comp P)
    ((LinearMap.mulLeft K F).comp (liftQ.comp Q)))
def diff (L:D) (P:V →ₗ[K] U) (Q:V →ₗ[K] D):V →ₗ[K] D:=
 minus (K:=K) (V:=V) (W:=D) (constantTerm.comp P) ((LinearMap.mulLeft K L).comp Q)
def layer (F:U) (er:ℕ) (g:V →ₗ[K] U):ℕ→Y →ₗ[K] U
 | 0=>g.comp (LinearMap.fst K _ _)
 | i+1=>advance (V:=Y) F er (layer F er g i) (slot i)
def tests (F:U) (er:ℕ) (L:D) (g:V →ₗ[K] U):
 Y →ₗ[K] Eqs K s j T H t b:=
 LinearMap.pi fun i=>(extr3 (out s j T H t i.val)).comp
  (diff (V:=Y) L (layer F er g i.val) (slot i.val))

theorem initL (F:U) (er:ℕ) (g:V →ₗ[K] U) (v:Y):
 layer F er g 0 v=g v.1:=by rw[layer];rfl
theorem nextL (F:U) (er:ℕ) (g:V →ₗ[K] U) (i:ℕ) (v:Y):
 layer F er g (i+1) v=(multFac er * layer F er g i v - F * liftQ (slot i v)).divX:=by
 rw[layer];rfl

theorem unpack {F:U} {er:ℕ} {L:D} {g:V →ₗ[K] U} (v:Y)
 (z:tests F er L g v=0) (i:ℕ) (hi:i<b)
 (bound:Bounds ((layer F er g i v).coeff 0-L*(slot i v)) (s+t*i) (j+5*i) (T+i*H)):
 (layer F er g i v).coeff 0=L*(slot i v):=by
 have h:extr3 (out s j T H t i) ((layer F er g i v).coeff 0-L*slot i v)=0:=
  congrFun z ⟨i,hi⟩
 have e:=uAr8 ((in_box _ _ _ _).mpr bound)
 unfold out at h
 rw[h,map_zero] at e
 exact sub_eq_zero.mp e.symm

theorem advanceLimit {P F:U} {q L:D} {er i:ℕ}
 (pt:1≤t) (he:er=3∨er=4) (u:Limit (shift P) (s+t*i) (j+5*i) (T+i*H))
 (hF:Limit (shift F) 1 5 H) (eF:F.coeff 0=(X:D)^er*L)
 (y:P.coeff 0=L*q)
 (k:Limit (shift (liftQ q)) (s+t*i+t-1) (j+5*i-d) (T+i*H-H)):
 Limit (shift (multFac er * P - F * liftQ q).divX) (s+t*(i+1)) (j+5*(i+1)) (T+(i+1)*H):=by
 apply Limit.lower (P:=multFac er * P - F * liftQ q)
 ·rw[map_sub,map_mul,map_mul,Nat.mul_succ t i,Nat.mul_succ 5 i,Nat.succ_mul i H]
  exact (((multFac_limit er).mul u).mono (by omega) (by omega) (by omega)).sub
    ((hF.mul k).mono (by omega) (by omega) (by omega))
 ·rw[coeff_sub,mul_coeff_zero,mul_coeff_zero,multFac_zero he,eF,lift_zero,y,mul_assoc,sub_self]

theorem passes (F:U) (er:ℕ) (L:D) (g:V →ₗ[K] U) (v:Y)
 (hT:H≤T) (hd:d≤j) (he:er=3∨er=4)
 (hF:Limit (shift F) 1 5 H) (eF:F.coeff 0=(X:D)^er*L)
 (sp:special L t) (hL:Bounds L 0 d H)
 (hG:Limit (shift (g v.1)) s j T)
 (z:tests F er L g v=0):
 remainderConditions F ((X:D)^er) L b (g v.1):=by
 have pt:1≤t:=by rcases sp with rfl|⟨rfl,_⟩<;>decide
 have step (i:ℕ) (hi:i≤b):
   Limit (shift (layer F er g i v)) (s+t*i) (j+5*i) (T+i*H) ∧
   (i<b → (layer F er g i v).coeff 0=L*slot i v):=by
  induction i with
  | zero=>
   have u:Limit (shift (layer F er g 0 v)) (s+t*0) (j+5*0) (T+0*H):=by
    rw[initL,mul_zero,mul_zero,zero_mul,add_zero,add_zero,add_zero];exact hG
   refine ⟨u,fun h=>unpack v z 0 h ?_⟩
   have p:=u 0
   rw[(shift_jet _).1] at p
   exact p.sub ((hL.mul (slotBound v 0 h)).mono (by omega) (by omega) (by omega))
  | succ i ih=>
   have h:i<b:=by omega
   have ⟨u,ui⟩:=ih h.le
   have y:=ui h
   have k:=raiseT u y (slotBound v i h) hL.slope sp
   have val:Limit (shift (layer F er g (i+1) v)) (s+t*(i+1)) (j+5*(i+1)) (T+(i+1)*H):=by
    rw[nextL]
    exact advanceLimit pt he u hF eF y k
   refine ⟨val,fun hn=>unpack v z _ hn ?_⟩
   have p:=val 0
   rw[(shift_jet _).1] at p
   have q:=hL.mul (slotBound v _ hn)
   simp only[Nat.succ_mul,Nat.mul_succ] at p q ⊢
   exact p.sub (q.mono (by omega) (by omega) (by omega))
 have ok (n i:ℕ) (h:i+n≤b):remainderConditions F ((X:D)^er) L n (layer F er g i v):=by
  induction n generalizing i with
  | zero=>trivial
  | succ n ih=>
   refine ⟨slot i v,(step i (by omega)).2 (by omega),?_⟩
   have vs:=ih (i+1) (by omega)
   rw[nextL] at vs
   have y:=adapt eF (ih i (by omega)) (multFac er) (liftQ (slot i v))
    (multFac_zero he) vs
   rw[lift_zero] at y
   exact y
 simpa only[initL] using ok b 0 (by omega)

theorem unique (F:U) (er:ℕ) (L:D) (g:V →ₗ[K] U) (v:Y)
 (hT:H≤T) (hd:d≤j) (hn:L≠0) (hL:Bounds L 0 d H)
 (z:tests F er L g v=0) (hg:g v.1=0):v.2=0:=by
 have go (i:ℕ) (hi:i≤b):layer F er g i v=0 ∧ (i<b→slot i v=0):=by
  induction i with
  | zero=>
   have p:layer F er g 0 v=0:=by rw[initL];exact hg
   refine ⟨p,fun h=>?_⟩
   have e:=unpack v z 0 h (by
    apply Bounds.sub
    ·rw[p,coeff_zero];exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
    exact (hL.mul (slotBound v 0 h)).mono (by omega) (by omega) (by omega))
   rw[p,coeff_zero] at e
   exact (mul_eq_zero.mp e.symm).resolve_left hn
  | succ i ih=>
   have h:i<b:=by omega
   have p:layer F er g (i+1) v=0:=by
    rw[nextL]
    rw[(ih h.le).1,(ih h.le).2 h,map_zero,mul_zero,mul_zero,sub_self,divX_zero]
   refine ⟨p,fun hi'=>?_⟩
   have e:=unpack v z (i+1) hi' (by
    apply Bounds.sub
    ·rw[p,coeff_zero];exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
    have q:=hL.mul (slotBound v _ hi')
    simp only[Nat.succ_mul,Nat.mul_succ] at q ⊢
    exact q.mono (by omega) (by omega) (by omega))
   rw[p,coeff_zero] at e
   exact (mul_eq_zero.mp e.symm).resolve_left hn
 funext i
 have e:comb3 (inp s j T H d t i) (v.2 i)=0:=by
  have q:=(go i.val i.isLt.le).2 i.isLt
  rw[slot,dif_pos i.isLt] at q
  exact q
 exact (uAbB _ ) (e.trans (map_zero _).symm)
end
end ProximityPrize.SubmissionBinaryLower.JetTail78
