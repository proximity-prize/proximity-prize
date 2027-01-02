import ProximityPrize.SubmissionBinaryLower.FourthCostLemmas52
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.LA
def ugH(s J T H i:ℕ):=box (s+2*i) (J+5*i) (T+i*H)
def ugN(s J T H d i:ℕ):=box (s+2*i) (J+5*i-d) (T+i*H-H)
end ProximityPrize.SubmissionBinaryLower.LA
namespace ProximityPrize.SubmissionBinaryLower.Sc
open Polynomial ufW LA
set_option maxHeartbeats 1200000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
variable {U:Type*} [AddCommGroup U] [Module K U]
theorem hHV(F:(Nu K)[X])(a L:Nu K)
  (g:U→ₗ[K] (Nu K)[X])(Q:ℕ->U→ₗ[K] Nu K)(u:U)
  (mR J T H d b:ℕ)(hT:H<=T)(hd:d<=J)
  (hF: ∀ j,Pl (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Pl a 0 5 0)(hL:Pl L 0 d H)
  (hG: ∀ j,Pl ((g u).coeff j) (mR+2*j) J T)
  (hQ: ∀ i< b,Pl (Q i u) (mR+2*i) (J+5*i-d) (T+i*H-H)):
  ∀ i< b,bY8 F a L g Q i u∈supp (ugH mR J T H i):=by
 have step (i:ℕ)(hi:i<=b)(j:ℕ):
   Pl ((lU F a g Q i u).coeff j) (mR+2*(i+j)) (J+5*i) (T+i*H):=by
  induction i generalizing j with
  | zero=>simpa [lU] using hG j
  | succ i ih=>
   have ha':=ha.mul (ih (by omega) (j+1))
   have hf':=(hF j).mul (hQ i (by omega))
   change Pl (((C a*(lU F a g Q i u)-F*C (Q i u)).divX).coeff j) _ _ _
   rw[coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C]
   apply(ha'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)).sub
   apply hf'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)
 intro i hi
 apply(awo _ _ _ _).mpr
 have one:=step i hi.le 0
 have two:=hL.mul (hQ i hi)
 change Pl (((lU F a g Q i u).coeff 0)-L*(Q i u)) _ _ _
 apply(one.mono (by omega) le_rfl le_rfl).sub
 exact two.mono (by omega) (by omega) (by omega)
end ProximityPrize.SubmissionBinaryLower.Sc
namespace ProximityPrize.SubmissionBinaryLower.ug8
open Polynomial ufW ubi ubw uck uf8
open ucz LA Sc ukL
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Nu K):=AddMonoidAlgebra.commRing
abbrev ut0(K:Type*)(s J T H d b:ℕ):=LA.Aux K b (ugN s J T H d)
abbrev bWL(K:Type*)(s J T H b:ℕ):=LA.Aux K b (ugH s J T H)
variable {U:Type*} [AddCommGroup U] [Module K U]
variable {s J T H d b:ℕ}
noncomputable def u8J (i:ℕ):(U×ut0 K s J T H d b)→ₗ[K] Nu K:=
 if hi:i< b then
  (aHy (ugN s J T H d i)).comp ((LinearMap.proj (⟨i,hi⟩:Fin b)).comp (LinearMap.snd K _ _))
 else 0
noncomputable def urh (F:(Nu K)[X])(a L:Nu K)(g:U→ₗ[K] (Nu K)[X]):
  (U×ut0 K s J T H d b)→ₗ[K] bWL K s J T H b:=
 equations F a L (g.comp (LinearMap.fst K _ _)) u8J b (ugH s J T H)
theorem fu5(u:U×ut0 K s J T H d b)(i:ℕ)(hi:i< b):
  Pl (u8J i u) (s+2*i) (J+5*i-d) (T+i*H-H):=by
 apply(awo _ _ _ _).mp
 rw[u8J,dite_eq_left hi]
 change aHy (ugN s J T H d i) (u.2 ⟨i,hi⟩)∈supp (ugN s J T H d i)
 exact u6f _ _
theorem cqL(F:(Nu K)[X])(a L:Nu K)(g:U→ₗ[K] (Nu K)[X])
  (v:U×ut0 K s J T H d b)(hH:H<=T)(hd:d<=J)
  (hF: ∀ j,Pl (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Pl a 0 5 0)(hL:Pl L 0 d H)
  (hG: ∀ j,Pl ((g v.1).coeff j) (s+2*j) J T)
  (zero:urh F a L g v=0):ato F a L b (g v.1):=
 by
  let gg:=g.comp (LinearMap.fst K U (ut0 K s J T H d b))
  let qq:=u8J (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
  have cov:=hHV F a L gg qq v s J T H d b hH hd hF ha hL hG (fu5 v)
  exact ftv F a L gg qq b (ugH s J T H) v cov zero
theorem caH(F:(Nu K)[X])(a L:Nu K)(g:U→ₗ[K] (Nu K)[X])
  (v:U×ut0 K s J T H d b)(hH:H<=T)(hd:d<=J)(hLne:L≠0)
  (hF: ∀ j,Pl (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Pl a 0 5 0)(hL:Pl L 0 d H)
  (hG: ∀ j,Pl ((g v.1).coeff j) (s+2*j) J T)
  (zero:urh F a L g v=0)(hg:g v.1=0):v.2=0:=by
 funext i c
 let gg:=g.comp (LinearMap.fst K U (ut0 K s J T H d b))
 let qq:=u8J (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
 have cov:=hHV F a L gg qq v s J T H d b hH hd hF ha hL hG (fu5 v)
 have hz:=hUN F a L hLne gg qq b (ugH s J T H) v cov zero hg i.val i.isLt
 have hq:aHy (ugN s J T H d i) (v.2 i)=0:=by
  simpa only [qq,u8J,dite_eq_left i.isLt,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.snd_apply] using hz
 have eq:=congrArg (a6r (ugN s J T H d i)) hq
 rw[fqZ,map_zero] at eq
 exact congrFun eq c
end ProximityPrize.SubmissionBinaryLower.ug8
namespace ProximityPrize.SubmissionBinaryLower.umH
open Polynomial ubi ubw ucK uck uf8
open ucz LA Sc ug8 ukd
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K] [CharP K 2]
theorem cqM{w W s q T:ℕ}(hw:1< w)(x:K)(y:K[X])(hy:y.natDegree<=q)
  (u:afD K w W s q T)(j:ℕ):
  Pl ((alc x y u).coeff j) (s+2*j) (W/(w-1)) T:=by
 have h:=ukd.sum (J:=W/(w-1)) (T:=T) x y q hy (by omega:0< w) (decode (width q T) u)
 have wt (e:KerDIdx w W s)(hn:decode (width q T) u e≠0):
   (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T:=by
  have hg:=u0F (fun e:KerDIdx w W s=>q*grade e.1) T u e hn
  change (decode (width q T) u e).natDegree+q*grade e.1<=T at hg
  have he:2*e.1.2.2.1+e.1.2.1<=grade e.1:=by unfold grade;omega
  have:=Nat.mul_le_mul_left q he;omega
 have wy (e:KerDIdx w W s)(_:decode (width q T) u e≠0):2*e.1.2.2.1+e.1.2.1<=W/(w-1):=by
  have hh:=unw.u7P w W s hw e
  unfold grade at hh;omega
 exact(h wt wy j).mono (by omega) le_rfl le_rfl
end ProximityPrize.SubmissionBinaryLower.umH
namespace ProximityPrize.SubmissionBinaryLower.LG
open Polynomial ubi ubw uck uf8
open ucK Sc ug8 BE
open LA
open scoped BigOperators
variable {K:Type} [Field K] [CharP K 2]
theorem cN2{a:K[X][X]}(an:a≠0)(ab:(line a a.derivative).IsPrimitive)
  {w W s q T J:ℕ}(hw:1< w)(x:K)(y:K[X])(hy:y.natDegree<=q)
  (u:SU w W s q T J a.natDegree (TS a)->K)(j:ℕ):
  Pl ((alc x y (aon a w W s q T J u)).coeff j) (s+2*j) (J+s) T:=by
 let v:=aon a w W s q T J u
 have hw0:0< w:=by omega
 have h:=ukd.sum (J:=J+s) (T:=T) x y q hy hw0 (decode (width q T) v)
 have wt (e:KerDIdx w W s)(hn:decode (width q T) v e≠0):
   (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T:=by
  have hg:=u0F (fun e:KerDIdx w W s=>q*uck.grade e.1) T v e hn
  change (decode (width q T) v e).natDegree+q*uck.grade e.1<=T at hg
  have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  unfold uck.grade at hg
  omega
 have wy (e:KerDIdx w W s)(hn:decode (width q T) v e≠0):
   2*e.1.2.2.1+e.1.2.1<=J+s:=by
  have identity:coord (aLk a w W s q T J u) e=decode (width q T) v e:=by
   rw[<-u8S an ab w W s q T J hw u]
   change coord (∑ e',cC (decode (width q T) v e')*ucS e'.1) e=_
   exact coord_sum hw0 _ _
  by_contra! he
  apply hn
  rw[<-identity]
  unfold coord
  rw[fxD a w W s q T J hw0 u _ _ he,coeff_zero]
 exact(h wt wy j).mono (by omega) le_rfl le_rfl
end ProximityPrize.SubmissionBinaryLower.LG
section
set_option maxHeartbeats 650000
namespace ProximityPrize.SubmissionBinaryLower.umH.bWM
open Polynomial ufW Fa ubi ubw ucq
open ucz LA Sc ucK
noncomputable section
variable {K:Type*} [Field K] [CharP K 2]
local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
local instance:CommRing (Nu K):=AddMonoidAlgebra.commRing
local instance:CommRing ((Nu K)[X]):=AddMonoidAlgebra.commRing
local notation (priority:=high) "X" => Polynomial.X
local notation "A" => Polynomial K
local notation "U" => LocalPoly (Polynomial K)
def aI3(p:U):Prop:= ∀ j,ah1 1 0 0 j (p.coeff j)
lemma aI3.add{p q:U}(a:aI3 p)(b:aI3 q):aI3 (p+q):=by
 intro j u v l h
 rw[coeff_add,bQr] at h
 by_cases z:c3 (p.coeff j) u v l=0
 ·rw[z,zero_add] at h;exact b j u v l h
 exact a j u v l z
lemma aI3.mul{p q:U}(a:aI3 p)(b:aI3 q):aI3 (p*q):=by
 intro j u v l h
 rw[coeff_mul,cxj] at h
 by_contra ht
 apply h
 apply Finset.sum_eq_zero
 intro r hr
 have ht':=Finset.HasAntidiagonal.mem_antidiagonal.mp hr
 by_contra hn
 exact ht (((a r.1).mul (b r.2) u v l hn).trans ht'.le)
lemma dNG(a:A):aI3 (locC a):=by
 intro j u v l h
 by_cases hz:u=0
 ·simp[hz]
 exfalso
 apply h
 by_cases hj:j=0<;>by_cases hv:v=0<;>simp[locC,c3,coeff_C,hj,hv,hz]
lemma jRY:aI3 (aee:U):=by
 intro j u v l h
 by_cases hz:u=0
 ·simp[hz]
 exfalso
 apply h
 by_cases hj:j=0<;>by_cases hv:1=v<;>simp[aee,c3,coeff_C,coeff_X,coeff_one,hj,hv,hz]
lemma jRZ:aI3 (X:U):=by
 intro j u v l h
 by_cases hz:u=0
 ·simp[hz]
 exfalso
 apply h
 by_cases hj:1=j<;>by_cases hv:v=0<;>simp[c3,coeff_one,coeff_X,hj,hv,hz]
lemma gay:aI3 (X*adW:U):=by
 intro j u v l h
 have eq:(X*adW:U).coeff j=if j=1 then C X else 0:=by
  rw[mul_comm];exact coeff_C_mul_X _ _
 rw[eq] at h
 split_ifs at h with hj
 ·by_cases hv:v=0
  ·by_cases hu:1=u
   ·simp[hj,<-hu]
   simp[c3,coeff_C,coeff_X,hv,hu] at h
  simp[c3,coeff_C,hv] at h
 simp[c3] at h
lemma aI3.pow{p:U}(a:aI3 p)(n:ℕ):aI3 (p^n):=by
 induction n with
 | zero=>simpa [locC] using dNG (1:A)
 | succ n ih=>rw[pow_succ];exact ih.mul a
lemma fQR{R:Type*} [CommRing R](f:R →+* U)(x:U)
  (h: ∀u,aI3 (f u))(hx:aI3 x)(g:R[X]):
  aI3 (eval₂RingHom f x g):=by
 induction g using Polynomial.induction_on with
 | C a=>simpa using h a
 | add p q hp hq=>rw[map_add];exact hp.add hq
 | monomial n a _=>
  rw[map_mul,map_pow]
  simpa using (h a).mul (hx.pow (n+1))
def bi(x:K)(y:A):BiPoly A →+* U:=
 eval₂RingHom (eval₂RingHom ((C.comp C).comp C) (locC (C x)+X)) (locC y+aee+X*adW)
def aed(x:K)(y:A):ContactPoly A →+* U:=
 eval₂RingHom (bi x y) adW
lemma f2w(x:K)(y:A)(p:BiPoly A):aI3 (bi x y p):=by
 unfold bi
 apply fQR
 ·intro u
  apply fQR
  ·intro v
   exact dNG v
  exact(dNG (C x)).add jRZ
 exact((dNG y).add jRY).add gay
lemma l9v(x:K)(y:A)(F:ContactPoly A)
  (slope:F.natDegree=1)(jR:GU (F.coeff 1) x=0):
  aI3 (aed x y F):=by
 have div:C (X-C (C x))∣F.coeff 1:=by
  rw[C_dvd_iff_dvd_coeff]
  intro k
  apply Polynomial.dvd_iff_isRoot.mpr
  have hh:=congrArg (fun p:Polynomial A=>p.coeff k) jR
  simpa [GU,coeff_map,IsRoot.def] using hh
 obtain⟨p,hp⟩:=div
 have cv:bi x y (C (X-C (C x)))=X:=by
  simp[bi,locC]
 have eq:aed x y F=bi x y (F.coeff 0)+bi x y p*(X*adW):=by
  unfold aed
  rw[coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range' _ (show F.natDegree<2 by omega)]
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
  rw[hp,map_mul,cv]
  ring
 rw[eq]
 exact(f2w _ _ _).add ((f2w _ _ _).mul gay)
lemma lND(x:K)(y:A)(e:ℕ×ℕ×ℕ×ℕ):
  expand (Nu K) 2 (udF (C x) y e)=aed x y (ucS e):=by
 have xc:aed x y cX=locC (C x)+X:=by simp[aed,bi,cX]
 have yc:aed x y cY=locC y+aee+X*adW:=by simp[aed,bi,cY]
 have rc:aed x y cR=adW:=by simp[aed,cR]
 have bow:(2:U)=0:=CharP.cast_eq_zero _ 2
 have h1:aed x y (cY+cX*cR)=locC y+locC (C x)*adW+aee:=by
  rw[map_add,map_mul,yc,xc,rc,add_mul]
  calc
   _=locC y+locC (C x)*adW+aee+2*(X*adW):=by ring
   _=_:=by rw[bow,zero_mul,add_zero]
 have h2:aed x y (cX^2)=locC (C x^2)+X^2:=by
  rw[map_pow,xc,add_sq,bow,zero_mul,zero_mul,add_zero]
  simp[locC]
 have h3:aed x y (cY^2)=locC (y^2)+(aee^2+X^2*adW^2):=by
  rw[map_pow,yc,add_sq,bow,zero_mul,zero_mul,add_zero,add_sq,bow,
   zero_mul,zero_mul,add_zero,mul_pow,add_assoc]
  simp[locC]
 unfold ucS udF
 conv_rhs=>rw[map_mul,map_mul,map_mul,map_pow,rc,map_pow,h1,map_pow,h2,map_pow,h3]
 simp only[localU,ags,adW,aee,locC,map_add,map_mul,map_pow,expand_C,expand_X]
lemma ccL{w WF:ℕ}(x:K)(y:A)(fc:KerDIdx w WF 1->A):
  expand (Nu K) 2 (localized x y fc)=aed x y (∑ e,cC (fc e)*ucS e.1):=by
 unfold localized
 rw[map_sum,map_sum]
 apply Finset.sum_congr rfl
 intro e _
 rw[map_mul,map_mul,lND]
 simp[locC,cC,aed,bi]
theorem caG{w WF q H:ℕ}(hw:0< w)(x:K)(y:A)(hy:y.natDegree<=q)
  (fc:KerDIdx w WF 1->A)(F:ContactPoly A)
  (heq:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (ordeg:∀i,(F.coeff i).natDegree<=5)(slope:F.natDegree=1)
  (jR:GU (F.coeff 1) x=0)(j:ℕ):
  Pl ((localized x y fc).coeff (j+1)) (2*(j+1)) 5 H:=by
 have h:=dtN hw x y hy fc F heq height ordeg j
 refine⟨?_,h.aOD,h.seed⟩
 have hh:=l9v x y F slope jR (2*(j+1))
 rw[heq,<-ccL,coeff_expand_mul' (by decide:0<2)] at hh
 exact hh
end
end ProximityPrize.SubmissionBinaryLower.umH.bWM
end
namespace ProximityPrize.SubmissionBinaryLower.MX
open Polynomial ubi ubw ucq
section
open uck uf8 ucK ucz
open uoH Sc
open LA hiding Aux
open ug8 ukL umH urJ
open Fa uf4 LG BE sY
open KW (bGG)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2]{I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
abbrev ud7(B:Type*)(s JB T H:ℕ)(depth degree:B→ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(ugN s JB T H (degree i) j.val)
abbrev ud2(B:Type*)(s JB T H:ℕ)(depth:B→ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(ugH s JB T H j.val)
theorem lYy{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (orders ntn:I→ℕ)(reg:R->I)(jR:B->I)(ae2 regularPrimary:R→ℕ)(exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (hirr:Irreducible F)(slope:F.natDegree=1)(inv:contactDeriv F=0)
  (hirrK:Irreducible (adY F))
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (gOj:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\acO (localized (x i) (y i) fc) a b≠0)
  (a L:B->Nu K)(db:B→ℕ)
  (hd:∀ i,db i<=JB)(hLne:∀ i,L i≠0)
  (ha:∀ i,Pl (a i) 0 5 0)(hL:∀ i,Pl (L i) 0 (db i) H)
  (bad0:∀j,GU (F.coeff 1) (x (jR j))=0)
  (fy8:(∑ i,Fintype.card (FC (ntn i) s q T))+
    (∑ r,Fintype.card (DG.acV (regularPrimary r) s (ae2 r) J (T+s*H)))+
    Fintype.card (ud2 B s JB T H exceptionalDepth)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (ntn i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H exceptionalDepth db)) :
  ∃ (u:afD K w W s q T)(v:Aux K ntn orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (ntn i)) /\
   (∀ r:R,∀ l< ae2 r,∀ j,2*regularPrimary r+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (jR r)) (y (jR r)) fc) (a r) (L r) (exceptionalDepth r)
    (alc (x (jR r)) (y (jR r)) u)):=by
 classical
 let U:=SU w W s q T J d.natDegree (TS d)->K
 let V:=Aux K ntn orders s 1 q T H
 let C:=ud7 B s JB T H exceptionalDepth db->K
 let bx:=x∘jR
 let byv:=y∘jR
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁:(U×V)→ₗ[K](afD K w W s q T×V) :=
  ((aon d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(aon d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary ntn orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows:((U×V)×C)→ₗ[K]((r:R)->DG.acV (regularPrimary r) s (ae2 r) J (T+s*H)->K) :=
  LinearMap.pi (fun i =>
   (DG.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (ae2 i) J (T+s*H)).comp sourceRead)
 let zread (i:B):C→ₗ[K] ut0 K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] bWL K s JB T H (exceptionalDepth i) :=
  (ug8.urh (bf i) (a i) (L i) (alc (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows:((U×V)×C)→ₗ[K](ud2 B s JB T H exceptionalDepth->K) :=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod BRows)
 have bz (uvz:(U×V)×C)(h:BRows uvz=0)(i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Pl ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  umH.bWM.caG (by omega) _ _ (hy (jR r)) fc F heq height gOj slope (bad0 r) j
 have unique:∀ u,rows u=0->out u=0->u=0:=by
  rintro⟨⟨u,v⟩,z⟩ eq eu
  have p:primary ntn orders x y fc (aon d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:aon d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=brp ntn orders x y fc hw0 hs hH hy hfc ord exactOrd
   (aon d w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Pl ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact(awo _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.caH (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K ntn s q T ×
    (((r:R)->DG.acV (regularPrimary r) s (ae2 r) J (T+s*H)->K)×(ud2 B s JB T H exceptionalDepth->K)))+
    Module.finrank K (SU w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (TS d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using fy8
 obtain⟨co,inj⟩:=bWS dn dp w W s q T J hw F hirr.ne_zero slope inv cap
 obtain⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=caF rows out _ co inj unique sz
 let U':=aon d w W s q T J u
 have hp:primary ntn orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=bWT dn dp w W s q T J hw F hirr hirrK slope inv u notBad
 have cap':=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine⟨U',v,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
 ·exact uyy ntn orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:DG.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (ae2 i) J (T+s*H) U'=0 :=
   congrFun er i
  exact DG.dti F (x (reg i)) (y (reg i)) (regularPrimary i) (ae2 i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=alc (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Pl ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   ·exact(cqM hw (bx i) (byv i) (hy (jR i)) U' j).mono le_rfl h le_rfl
   ·exact(cN2 dn dp hw (bx i) (byv i) (hy (jR i)) u j).mono le_rfl h le_rfl
  exact ug8.cqL (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem lYB{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K)(y:I->K[X])(hy:∀ i,(y i).natDegree<=q)
  (orders ntn:I→ℕ)(reg:R->I)(jR:B->I)(ae2:R→ℕ)(exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (hirr:Irreducible F)(slope:F.natDegree=1)(inv:contactDeriv F=0)
  (hirrK:Irreducible (adY F))
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (gOj:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i/\acO (localized (x i) (y i) fc) a b≠0)
  (a L:B->Nu K)(db:B→ℕ)
  (hd:∀ i,db i<=JB)(hLne:∀ i,L i≠0)
  (ha:∀ i,Pl (a i) 0 5 0)(hL:∀ i,Pl (L i) 0 (db i) H)
  (bad0:∀j,GU (F.coeff 1) (x (jR j))=0)
  (fy8:(∑ i,Fintype.card (FC (ntn i) s q T))+
    (∑ r,Fintype.card (DG.acV (ntn (reg r)) s (ae2 r) J (T+s*H)))+
    Fintype.card (ud2 B s JB T H exceptionalDepth)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (ntn i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H exceptionalDepth db)) :
  ∃ (u:afD K w W s q T)(v:Aux K ntn orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(alI (ajt d) (source q T u)).natDegree<=J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*akf (decode (alw q (T-H)) (v i))) (ntn i)) /\
   (∀ r:R,∀ l< ae2 r,∀ j,2*ntn (reg r)+3*s<=2*l+j->j<=J+4*s ->
    ((DG.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,ato (localized (x (jR r)) (y (jR r)) fc) (a r) (L r) (exceptionalDepth r)
    (alc (x (jR r)) (y (jR r)) u)) :=
 lYy hw hs hH hJB x y hy orders ntn reg jR ae2
  (fun r=>ntn (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
  cap gOj ord exactOrd a L db hd hLne ha hL bad0 fy8
end
section
open ucK uck ucz DG ujb
open LA ukL Sc Fa BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
open LG BE sY
open Fe.Gl umc up3
variable {K:Type} [Field K] [CharP K 2]{I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem fzP(n:ℕ)(h:n<=5):
  Pl ((X:Nu K)^n) 0 5 0:=by
 have o:ukd.auG (aee:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.aOD
 have b:=(o.pow n) 0
 change Pl (((Polynomial.C (X:Nu K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem uti{w W WF s q T H J JB:ℕ}
  (hw:1< w)(hs:1<=s)(hH:H<=T)(hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I↪K)(y:I->K[X])(reg:R->I)(ex:E->I)
  (bhi:Finset I)(depth:ℕ)
  (k m b:I→ℕ)(br:R→ℕ)(be er:E→ℕ)
  (cover: ∀ i∈bhi,∃ r,reg r=i/\br r=depth)
  (HO: ∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:KerDIdx w WF 1->K[X])(F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1)(height:mixed q F<=H)
  (irr:Irreducible F)(slope:F.natDegree=1)(inv:contactDeriv F=0)
  (fweight:wdeg w F<=WF)(hwf:w-1<=WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (gOj: ∀ j,(F.coeff j).natDegree<=5)
  (hirrK:Irreducible (adY F))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree<=q)
  (d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)
  (cap:(alI (ajt d) F).natDegree=4)
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,GU (F.coeff 1) (x (reg r))≠0)
  (L:E->Nu K)(db:E→ℕ)
  (hd: ∀ i,db i<=JB)(hLne: ∀ i,L i≠0)
  (er5: ∀ i,er i<=5)(hL: ∀ i,Pl (L i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Nu K)^(er r)*L r)
  (bad0: ∀j,GU (F.coeff 1) (x (ex j))=0)
  (fy8:(∑ i,Fintype.card (FC (m i) s q T))+
    (∑ r:R,Fintype.card (DG.acV (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (ud2 E s JB T H be)+
    Fintype.card (SU w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (TS d)) <
   Fintype.card (SU w W s q T J d.natDegree (TS d))+
    (∑ i,Fintype.card (FC (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E s JB T H be db)):
  ∃ (Q':BiPoly (Polynomial K))(afx:Finset K),Q'≠0/\Q'.natDegree<=J+4*s /\
   afx.card<=Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H) /\
   tG Q' w+2*depth*bhi.card<=W+s*(WF-(w-1)) /\
   (∀ i,UL (m i) (k i) s<=
    Da Q' (x i) (y i)+(if i∈bhi then 2*depth else 0)) /\
   ∀ z∉afx,∀ (P:K[X])(fits:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain⟨u,v,proper,capG,primary,rtests,etests⟩:=lYB hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap gOj ord exactOrd (fun i=>(X:Nu K)^er i) L db hd hLne
  (fun i=>fzP (er i) (er5 i)) hL bad0 fy8
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  LG.bWU (R:=K[X][X]) (F:=FractionRing K[X][X])
   (ajt d) F (source q T u) s J slope gs cap.le capG
 exact urR hw hs x y reg ex bhi depth k m b br be er cover HO
  fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v proper bound primary rtests L exForm etests
end
end ProximityPrize.SubmissionBinaryLower.MX
namespace ProximityPrize.SubmissionBinaryLower.ctB
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK uck ucz LA Sc Sf ucb LG BE sY MX lY Og
open KW (TB MY)
open udj (regular three)
open ucg (count)
open ubx (A linePow)
open udD (G_val)
open Ef (tM)
open sN
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem ejX(c:qZ)(hstep:c.excStep=2)(hJs:2<=c.J+c.s)(n T H:ℕ)(ht:H<=T) :
  (Fintype.card (ud2 (Fin n) c.s (c.J+c.s) T H (fun _=>c.e)):ℤ) -
   Fintype.card (ud7 (Fin n) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)) <=
   n*(2*c.aec*((T:ℤ)+1)+c.aiZ*H):=by
 have single :
    (∑ i:Fin c.e,(((ugH c.s (c.J+c.s) T H i.val).card:ℤ)-(ugN c.s (c.J+c.s) T H 2 i.val).card)) <=
    2*c.aec*((T:ℤ)+1)+c.aiZ*H:=by
  have hsum:(∑ i∈Finset.range c.e,((c.s:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*(i:ℤ)+1)*H)) =
     2*c.aec*((T:ℤ)+1)+c.aiZ*H:=by
    have hsplit:(∑ i∈Finset.range c.e,((c.s:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*(i:ℤ)+1)*H)) =
      (2*((T:ℤ)+1))*(∑ i∈Finset.range c.e,((c.s:ℤ)+2*i+1)) +
      (H:ℤ)*(∑ i∈Finset.range c.e,((c.s:ℤ)+2*i+1)*(2*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1)):=by
     rw [Finset.mul_sum,Finset.mul_sum, <- Finset.sum_add_distrib]
     apply Finset.sum_congr rfl;intro i _;ring
    have hu1:=cau c;have hu2:=car c;rw [hstep] at hu1 hu2
    push_cast at hu1 hu2;rw [hsplit,hu1,hu2];ring
  rw [<- hsum, <- Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold ugH ugN;rw [ar8,ar8]
  have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2<=c.J+c.s+5*i.val:=hJs.trans (Nat.le_add_right ..)
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0<=((c.s:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ud2 (Fin n) c.s (c.J+c.s) T H (fun _=>c.e)):ℤ) =
    (n:ℤ)*(∑ i:Fin c.e,((ugH c.s (c.J+c.s) T H i.val).card:ℤ)):=by
  simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ud7 (Fin n) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):ℤ) =
    (n:ℤ)*(∑ i:Fin c.e,((ugN c.s (c.J+c.s) T H 2 i.val).card:ℤ)):=by
  simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw [hr,hc, <- mul_sub, <- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
theorem Tr{c:qZ}(cert:Cert c)(htight:c.isTight=false)(hstep:c.excStep=2)
  {u₀ u₁:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model u₀ u₁ q)(window:Xo f)
  (kcap : ∀ i,f.k i<=3)(hi:f.WF<=5677590)(_n3:(three f).card<=99880)
  (d:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (native : ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap : ∀ z∈S,G_val f.WF f.k (Az z) < 86001)
  (pass:c.MC q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (tM f) d.natDegree) :
  PC u₀ u₁ q S P Az (c.pBud1*q+2097152*(42*q)):=by
 classical
 have ok:=of_decide_eq_true cert.hok
 have hs1:1<=c.s:=by omega
 have hJs2:2<=c.J+c.s:=by omega
 let H:=mixed q f.F;let h:=TS d;let T:=c.aux1*q
 obtain⟨hT,hbud⟩ := dwQ cert hq f window kcap hi d red pass
 simp only[htight,Bool.false_eq_true, ↓reduceIte,sub_zero] at hbud
 have rr:=iOS cert T H
 have td:=(ejX c hstep hJs2 (OL f).card T H hT).trans_eq (by rw [ud4])
 have num_surp :
   (∑ i,Fintype.card (FC (c.Ie f i) c.s q T)) +
    (regular f).card*Fintype.card (DG.acV (c.b+c.r) c.s c.r c.J (T+c.s*H)) +
    Fintype.card (ud2 (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e)) +
    Fintype.card (SU wY (c.weight f-f.WF) (c.s-1) q (T-H) (c.J-4) d.natDegree h) <
   Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (ud7 (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw [rr];dsimp only[T,H,h] at hbud td ⊢;push_cast at hbud td ⊢;linarith only[hbud,td]
 obtain⟨r,rmem,ronto⟩ := uex (regular f)
 obtain⟨e,emem,eonto⟩ := uex (OL f)
 choose L Ln Lb Lf using fun i=>b0n c f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
 have num_full :
   (∑ i,Fintype.card (FC (c.Ie f i) c.s q T)) +
    (∑ j,Fintype.card (DG.acV (c.Ie f (r j)) c.s c.r c.J (T+c.s*H))) +
    Fintype.card (ud2 (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e)) +
    Fintype.card (SU wY (c.weight f-wdeg wY f.F) (c.s-1) q (T-mixed q f.F) (c.J-4) d.natDegree h) <
   Fintype.card (SU wY (c.weight f) c.s q T c.J d.natDegree h) +
    (∑ i,Fintype.card (FC (c.Ie f i-f.k i) (c.s-1) q (T-H))) +
    Fintype.card (ud7 (Fin (OL f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
  have tc:=ugx (fun j=>c.Ie f (r j)) c.s c.r c.J (T+c.s*H) (fun j=>(facts j).2.2.1)
  have gc:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s-1) q (T-H) (c.J-4) d.natDegree h
  rw [tc,gc];exact num_surp
 have cover (i:I)(hi':i∈regular f) : ∃ j,r j=i/\c.r=c.r:=by
  obtain⟨j,hj⟩ := ronto i hi';exact⟨j,hj,rfl⟩
 have HO (i:I)(non:c.abZ f i≠0) :
   (∃ j,r j=i/\c.r=c.abZ f i)\/(∃ j,e j=i/\c.e=c.abZ f i):=by
  by_cases hr:i∈regular f
  ·obtain⟨j,hj⟩ := ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
  by_cases he:i∈OL f
  ·obtain⟨j,hj⟩ := eonto i he;exact Or.inr ⟨j,hj,(ax4 c f i he).2.2.symm⟩
  ·simp [qZ.abZ,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩ := uti
  (J:=c.J) (JB:=c.J+c.s) (by decide:1 < wY) hs1 hT (Or.inr le_rfl)
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (c.Ie f) (c.abZ f)
  (fun _=>c.r) (fun _=>c.e) (fun _=>3) cover HO f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  L (fun _=>2) (fun _=>hJs2) Ln (fun _=>by decide) Lb Lf (fun j=>(ax4 c f (e j) (emem j)).2.1) num_full
 exact dxI cert hq f window kcap hi S P Az native gap Q E proper qcap ec sc wt ordQ capQ
end ProximityPrize.SubmissionBinaryLower.ctB
namespace ProximityPrize.SubmissionBinaryLower.a8i
open Polynomial ubi ubw ucK uck uf8
open ucz LA Sc ug8 ukd ufW ukL
open scoped BigOperators Classical
set_option maxHeartbeats 670000
set_option maxRecDepth 4500
noncomputable section
variable {K:Type} [Field K] [CharP K 2]
local notation "A" => Polynomial K
local notation "B" => Polynomial (Polynomial K)
local notation "D" => Nu K
local notation "U" => LocalPoly (Polynomial K)
local notation (priority:=high) "X" => Polynomial.X
def amE:D →+* U :=
 eval₂RingHom (C.comp C) (aee+X*adW)
def shift:U →+* U:=eval₂RingHom (R:=D) (S:=U) (amE (K:=K)) ((X:U)^2)
theorem iH3(q:D):
 (amE q).coeff 0=q/\(amE q).coeff 1=C X*q.derivative:=by
 induction q using Polynomial.induction_on' with
 | add p q hp hq =>
  simp only[map_add,coeff_add,hp.1,hq.1,hp.2,hq.2,mul_add,and_self]
 | monomial n a =>
  rw[<- C_mul_X_pow_eq_monomial]
  have h (m:ℕ):(amE ((X:D)^m)).coeff 0=(X:D)^m /\
     (amE ((X:D)^m)).coeff 1=C X*derivative ((X:D)^m):=by
   induction m with
   | zero=>simp only[pow_zero,map_one,Polynomial.coeff_one,derivative_one,mul_zero];simp
   | succ m ih=>
    have x:amE (X:D)=aee+X*adW:=by simp[amE]
    rw[pow_succ,derivative_mul,map_mul,x,mul_coeff_zero,mul_coeff_one,ih.1,ih.2]
    simp[aee,adW,coeff_X_mul,derivative_X]
<;>ring
  have v:amE (C a)=C (C a):=by simp[amE]
  rw[map_mul,v,coeff_C_mul,coeff_C_mul,(h n).1,(h n).2,derivative_mul,derivative_C]
  simp;ring
theorem iYK(q:D):shift (C q)=amE q:=by simp[shift]
theorem dDK:shift (X:U)=X^2:=by simp[shift]
theorem dyV(p:U):
 (shift p).coeff 0=p.coeff 0/\(shift p).coeff 1=C X*(p.coeff 0).derivative:=by
 have e:shift p=shift p.divX*X^2+amE (p.coeff 0):=by
  rw[<-iYK,<-dDK,<-map_mul,<-map_add,p.divX_mul_X_add]
 rw[e]
 simpa only[coeff_add,coeff_mul_X_pow',show ¬2<=0 by decide,show ¬2<=1 by decide,if_false,zero_add] using iH3 (p.coeff 0)
theorem dDJ:shift (aee:U)=aee+X*adW:=by simp[shift,amE,aee]
theorem f3p:shift (adW:U)=adW:=by simp[shift,amE,adW]
theorem dDI:shift (localU:U)=aee^2:=by
 change shift ((aee:U)^2+X*adW^2)=_
 rw[map_add,map_pow,dDJ,map_mul,dDK,map_pow,f3p]
 linear_combination ((X:U)*adW*aee+(X:U)^2*adW^2)*CharTwo.two_eq_zero (R:=U)
def esp(n:ℕ):B→ₗ[K] U where
 toFun c:=C (C c)*aee^(n%2)*localU^(n/2)
 map_add' a b:=by simp only[map_add,add_mul]
 map_smul' c a:=by
  rw[RingHom.id_apply,<-Polynomial.smul_C,<-Polynomial.smul_C,smul_mul_assoc,smul_mul_assoc]
def liftQ:D→ₗ[K] U:=Polynomial.lsum esp
theorem epR(q:D):
 shift (liftQ q)=C q+X*C (C X*q.derivative):=by
 induction q using Polynomial.induction_on' with
 | add p q hp hq=>
   rw[map_add,map_add,hp,hq,map_add,map_add,mul_add,map_add];ring
 | monomial n a =>
   have mon:liftQ (monomial n a)=C (C a)*aee^(n%2)*localU^(n/2):=by
    change (monomial n a).sum (fun j v=>(esp j) v)=_
    rw[sum_monomial_index a _ (by exact map_zero (esp n))]
    rfl
   have v:shift (C (C a))=C (C a):=by simp[shift,amE]
   rw[mon,map_mul,map_mul,v,map_pow,dDJ,map_pow,dDI,<-C_mul_X_pow_eq_monomial]
   have h (m:ℕ):derivative ((X:D)^(2*m))=0:=by
    rw[mul_comm,pow_mul,pow_two,derivative_mul]
    linear_combination (derivative ((X:D)^m)*(X:D)^m)*CharTwo.two_eq_zero (R:=D)
   have t:n=2*(n/2)\/n=2*(n/2)+1:=by omega
   rcases t with e|e
   ·rw[show n%2=0 by omega,pow_zero,mul_one,<-pow_mul,derivative_mul,derivative_C,
      show derivative ((X:D)^n)=0 by rw[e];exact h _]
    simp only[zero_mul,mul_zero,add_zero,map_zero,map_mul,map_pow]
    rw[<-e];rfl
   ·rw[show n%2=1 by omega,pow_one,<-pow_mul]
    generalize n/2=m at *
    rw[e,pow_succ,derivative_mul,derivative_C,derivative_mul,h,derivative_X]
    simp only[zero_mul,mul_zero,zero_add,add_zero,mul_one,map_mul,map_pow,aee,adW]
    ring
theorem lift_zero(q:D):(liftQ q).coeff 0=q:=by
 rw[<-(dyV (liftQ q)).1,epR,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
def ao2(P:U)(r j z:ℕ):Prop:=∀ i,Pl (P.coeff i) r j z
theorem ao2.mono{P:U}{r j z r' j' z':ℕ}(h:ao2 P r j z)
 (hr:r<=r')(hj:j<=j')(hz:z<=z'):ao2 P r' j' z':=
 fun i=>(h i).mono hr hj hz
theorem iGu{ι:Type*}(s:Finset ι)(g:ι->U){r j z:ℕ}
 (h:∀ a∈s,ao2 (g a) r j z):ao2 (∑ a∈s,g a) r j z:=by
 intro i
 rw[finsetSum_coeff]
 apply(awo _ _ _ _).mp
 exact Submodule.sum_mem _ fun a ha=>(awo _ _ _ _).mpr (h a ha i)
theorem ao2.mul{P Q:U}{r j z r' j' z':ℕ}(h:ao2 P r j z)(q:ao2 Q r' j' z'):
 ao2 (P*Q) (r+r') (j+j') (z+z'):=by
 intro i
 rw[coeff_mul]
 apply(awo _ _ _ _).mp
 exact Submodule.sum_mem _ fun a _=>(awo _ _ _ _).mpr ((h a.1).mul (q a.2))
theorem ao2.add{P Q:U}{r j z:ℕ}(h:ao2 P r j z)(q:ao2 Q r j z):
 ao2 (P+Q) r j z:=by
 intro i
 rw[coeff_add]
 apply(awo _ _ _ _).mp
 exact Submodule.add_mem _ ((awo _ _ _ _).mpr (h i)) ((awo _ _ _ _).mpr (q i))
theorem ao2.sub{P Q:U}{r j z:ℕ}(h:ao2 P r j z)(q:ao2 Q r j z):
 ao2 (P-Q) r j z:=by
 intro i
 rw[coeff_sub]
 exact(h i).sub (q i)
theorem cdI{p:D}{r j z:ℕ}(hp:Pl p r j z):ao2 (C p) r j z:=by
 intro i;cases i with
 | zero=>simpa only[coeff_C_zero] using hp
 | succ i=>rw[coeff_C_of_ne_zero (by omega)];exact(awo _ _ _ _).mp (Submodule.zero_mem _)
theorem izN(r j z:ℕ):ao2 (0:U) r j z:=by
 intro i;rw[coeff_zero];exact(awo _ _ _ _).mp (Submodule.zero_mem _)
theorem cTK:ao2 (X:U) 0 0 0:=by
 intro i;cases i with
 | zero=>simpa only[ags,zero_mul,mul_zero,add_zero] using (ukd.aBS (K:=K)) 0
 | succ i=>cases i with
  | zero=>
   rw[coeff_X_one]
   have hh:=(ukd.const (1:A)) 0
   unfold locC at hh
   rw[coeff_C_zero,map_one,map_one,natDegree_one] at hh
   simpa using hh
  | succ i=>rw[coeff_X,if_neg (by omega)];exact(awo _ _ _ _).mp (Submodule.zero_mem _)
theorem cvH:ao2 (adW:U) 1 0 0:=by
 apply cdI
 simpa only[adW,coeff_C_zero,mul_zero,add_zero] using (ukd.dw7 (K:=K)) 0
theorem cTJ:ao2 (aee:U) 0 1 0:=by
 apply cdI
 simpa only[aee,coeff_C_zero,mul_zero,add_zero] using (ukd.aOD (K:=K)) 0
theorem csB(q:A):ao2 (locC q) 0 0 q.natDegree:=by
 apply cdI
 simpa only[locC,coeff_C_zero,mul_zero,add_zero] using (ukd.const q) 0
theorem ao2.pow{P:U}{r j z:ℕ}(h:ao2 P r j z)(k:ℕ):
 ao2 (P^k) (k*r) (k*j) (k*z):=by
 induction k with
 | zero=>simpa [locC] using (csB (1:A))
 | succ k ih=>simpa only[pow_succ,Nat.succ_mul] using ih.mul h
theorem ao2.lower{P:U}{r j z:ℕ}(h:ao2 (shift P) r j z)(hp:P.coeff 0=0):
 ao2 (shift P.divX) r j z:=by
 have e:shift P=shift P.divX*X^2:=by
  rw[<-dDK,<-map_mul]
  have f:=P.divX_mul_X_add
  rw[hp,map_zero,add_zero] at f
  rw[f]
 intro i
 specialize h (i+2)
 rw[e,coeff_mul_X_pow] at h
 exact h
theorem isP(x:K)(y:A)(q:ℕ)(hy:y.natDegree<=q)(k r b a:ℕ):
 ao2 (shift (udF (C x) y (k,r,b,a))) (k+r) (2*b+r) (q*(2*b+r)):=by
 have hh (p:A):shift (locC p)=locC p:=by simp[locC,shift,amE]
 have e:ao2 (locC (C x)*adW:U) 1 1 q:=
  ((csB (C x)).mul cvH).mono (by simp) (by simp) (by simp)
 have g:ao2 (locC y+locC (C x)*adW+(aee+X*adW)) 1 1 q:=
  (((csB y).mono (by decide) (by decide) hy).add e).add
   ((cTJ.mono (by decide) le_rfl (by omega)).add
    ((cTK.mul cvH).mono (by decide) (by decide) (by omega)))
 have t:ao2 (locC ((C x:A)^2)+X^2) 0 0 0:=
  ((csB _).mono le_rfl le_rfl (by rw[<-map_pow,natDegree_C])).add
   ((cTK.pow 2).mono (by decide) (by decide) (by decide))
 have b0:ao2 (locC (y^2)+aee^2) 0 2 (2*q):=
  ((csB _).mono le_rfl (by decide) (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hy))).add
   ((cTJ.pow 2).mono (by decide) (by decide) (by omega))
 unfold udF ags
 simp only[map_mul,map_add,map_pow,hh,dDK,dDI,f3p,dDJ]
 convert (((cvH.pow k).mul (g.pow r)).mul (t.pow a)).mul (b0.pow b) using 1<;>ring
theorem native{w W s J T:ℕ}(x:K)(y:A)(q:ℕ)(hy:y.natDegree<=q)(hw:0<w)
 (fc:KerDIdx w W s->A)
 (wt:∀ e,fc e≠0->(fc e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T)
 (cap:∀ e,fc e≠0->2*e.1.2.2.1+e.1.2.1<=J):
 ao2 (shift (localized x y fc)) s J T:=by
 unfold localized
 rw[map_sum]
 apply iGu
 intro e _
 by_cases nz:fc e=0
 ·simp only[nz,locC,map_zero,zero_mul];exact izN _ _ _
 have a:=wt e nz
 have b:=cap e nz
 have h (p:A):shift (locC p)=locC p:=by simp[locC,shift,amE]
 rw[map_mul,h]
 rcases e with ⟨⟨k,r,u,v⟩,he⟩
 exact((csB _).mul (isP x y q hy k r u v)).mono
  (by have h0:=((uew w W s hw k r u v).mp he).2.1;omega) (by simpa using b) a
theorem thin{p:D}{r:ℕ}(h:ah1 1 0 0 r p)(b a:ℕ)(hr:r<a):
 (p.coeff b).coeff a=0:=by
 apply Polynomial.ext
 intro l
 rw[coeff_zero]
 by_contra ne
 have u:=h a b l ne
 omega
theorem gbT{p:D}(h:ah1 1 0 0 0 p)(b:ℕ):
 p.coeff b=C ((p.coeff b).coeff 0):=by
 apply Polynomial.ext
 rintro(_|a)
 ·rw[coeff_C_zero]
 ·rw[coeff_C_of_ne_zero (by omega),thin h b _ (by omega)]
theorem iPn{p q:D}(h:ah1 1 0 0 0 p)(b a:ℕ):
 ((p*q).coeff b).coeff a=∑ ij∈Finset.antidiagonal b,
  (p.coeff ij.1).coeff 0*(q.coeff ij.2).coeff a:=by
 rw[coeff_mul,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro ij _
 rw[gbT h ij.1,coeff_C_mul,coeff_C_zero]
theorem cancel{L q:D}{r:ℕ}(h:ah1 1 0 0 0 L)(nz:L.coeff 0≠0)
 (hq:ah1 1 0 0 r (L*q)):ah1 1 0 0 r q:=by
 have nz0:(L.coeff 0).coeff 0≠0:=by
  intro e;apply nz;rw[gbT h 0,e,map_zero]
 intro a b l ne
 by_contra! jR
 have hr:r<a:=by omega
 suffices u:∀m,(q.coeff m).coeff a=0 by exact ne (by rw[c3,u,coeff_zero])
 intro m
 induction m using Nat.strong_induction_on with
 | ind m ih=>
  have ui:=thin hq m a hr
  rw[iPn h,Finset.sum_eq_single_of_mem (0,m) (by simp)] at ui
  ·exact(mul_eq_zero.mp ui).resolve_left nz0
  ·intro ij mem nn
   have:=Finset.HasAntidiagonal.mem_antidiagonal.mp mem
   have lt:ij.2<m:=by
    by_contra! le;apply nn;ext<;>simp<;>omega
   rw[ih ij.2 lt,mul_zero]
theorem fS2{p:D}{r j z:ℕ}(h:Pl p r j z):Pl p.derivative r j z:=by
 have sub (a b l:ℕ)(hn:c3 p.derivative a b l≠0):c3 p a (b+1) l≠0:=by
  intro he
  apply hn
  have eq:p.derivative.coeff b=(b+1) • p.coeff (b+1):=by
   rw[coeff_derivative,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm]
  unfold c3 at *
  rw[eq,Polynomial.coeff_smul,Polynomial.coeff_smul,he,smul_zero]
 refine⟨fun a b l hn=>?_,fun a b l hn=>?_,fun a b l hn=>?_⟩
 ·have:=h.slope _ _ _ (sub a b l hn);omega
 ·have:=h.aOD _ _ _ (sub a b l hn);omega
 ·have:=h.seed _ _ _ (sub a b l hn);omega
theorem jbu{p q:D}{P:U}{r j z w h:ℕ}
 (hp:ao2 (shift P) r w h)(he:P.coeff 0=p*q)(hb:Pl q r j z)
 (ht:ah1 1 0 0 0 p)(nz:p.coeff 0≠0)(ev:p.derivative=0):
 ao2 (shift (liftQ q)) r j z:=by
 have h:=hp 1
 rw[(dyV P).2,he,derivative_mul,ev,zero_mul,zero_add,mul_left_comm] at h
 have y:Pl (C X:D) 1 0 0:=by
  simpa only[adW,coeff_C_zero] using (cvH (K:=K) 0)
 have v:=y.mul (fS2 hb)
 have d:Pl ((C X:D)*q.derivative) r j z:=
  ⟨cancel ht nz h.slope,by simpa using v.aOD,by simpa using v.seed⟩
 rw[epR]
 exact(cdI hb).add ((cTK.mul (cdI d)).mono (by omega) (by omega) (by omega))
def fac:D[X]:=aee*localU
theorem iMK:(fac:U).coeff 0=(X:D)^3:=by
 simp[fac,localU,aee,ags,pow_two];ring
theorem iMJ:ao2 (shift (fac:U)) 1 5 0:=by
 rw[fac,map_mul,dDJ,dDI]
 have g:ao2 (aee+X*adW:U) 1 1 0:=(cTJ.mono (by decide) le_rfl le_rfl).add
  ((cTK.mul cvH).mono (by decide) (by decide) (by decide))
 exact(g.mul (cTJ.pow 2)).mono (by decide) (by decide) (by decide)
section
variable {S:Type*} [CommRing S]{F G P:S[X]}{a l:S}{n:ℕ}
local notation "Row" => ato F a l
private theorem dLO(g:S[X]):(g*X).divX=g:=by ext;rw[coeff_divX,coeff_mul_X]
private theorem dz5(p q:S[X]):(p-q).divX=p.divX-q.divX:=by
 ext;simp only[coeff_divX,coeff_sub]
private theorem eC4(g:Row n G)(h:Row n P):Row n (G-P):=by
 induction n generalizing G P with
 | zero=>trivial
 | succ n ih=>
  obtain⟨q,e,u⟩:=g
  obtain⟨r,d,v⟩:=h
  refine⟨q-r,by rw[coeff_sub,e,d,mul_sub],?_⟩
  rw[map_sub,show C a*(G-P)-F*(C q-C r)=C a*G-F*C q-(C a*P-F*C r) by ring,dz5]
  exact ih u v
private theorem iYB(F:S[X])(a l:S)(n:ℕ):ato F a l n 0:=by
 induction n with
 | zero=>trivial
 | succ n ih=>exact⟨0,by simp,by simpa using ih⟩
private theorem blu(h:F.coeff 0=a*l)(n:ℕ):Row n F:=by
 cases n with
 | zero=>trivial
 | succ n=>exact⟨a,by rw[h,mul_comm],by rw[mul_comm,sub_self,divX_zero];exact iYB _ _ _ _⟩
private theorem iYY(p q:S[X]):
 (p*q).divX=p.divX*q+C (p.coeff 0)*q.divX:=by
 apply(show Function.Injective (fun x:S[X]=>x*X) from Function.LeftInverse.injective (g:=Polynomial.divX) dLO)
 dsimp only
 have eq (r:S[X]):r.divX*X=r-C (r.coeff 0):=eq_sub_of_add_eq r.divX_mul_X_add
 rw[eq,mul_coeff_zero,map_mul]
 linear_combination -q*(eq p)-C (p.coeff 0)*(eq q)
private theorem gbA(h:F.coeff 0=a*l)(g:Row n G)(p:S[X]):Row n (G*p):=by
 induction n generalizing G p with
 | zero=>trivial
 | succ n ih=>
  obtain⟨q,e,u⟩:=g
  refine⟨q*p.coeff 0,by rw[mul_coeff_zero,e,mul_assoc],?_⟩
  have eq:C a*(G*p)-F*C (q*p.coeff 0)=
    (C a*G-F*C q)*p-F*(-C q*(p.divX*X)):=by
   rw[map_mul,eq_sub_of_add_eq p.divX_mul_X_add];ring
  have z:(C a*G-F*C q).coeff 0=0:=by rw[coeff_sub,coeff_C_mul,mul_coeff_zero,h,e,coeff_C_zero];ring
  rw[eq,dz5,iYY,z,map_zero,zero_mul,add_zero,
   show F*(-C q*(p.divX*X))=F*(-C q*p.divX)*X by ring,dLO]
  exact eC4 (ih u _) (ih (blu h n) _)
private theorem adapt(h:F.coeff 0=a*l)(g:Row n G)(p q:S[X])
 (hp:p.coeff 0=a)
 (v:Row n ((p*G-F*q).divX)):
 Row n ((C a*G-F*C (q.coeff 0)).divX):=by
 have e:C a*G-F*C (q.coeff 0)=(p*G-F*q)-(G*p.divX)*X-(F*(-q.divX))*X:=by
  rw[<-hp]
  linear_combination G*p.divX_mul_X_add-F*q.divX_mul_X_add
 rw[e,dz5,dz5,dLO,dLO]
 exact eC4 (eC4 v (gbA h g _)) (gbA h (blu h n) _)
end
def aYZ(L:D)(t:ℕ):Prop:=
 t=2\/(t=1/\L.coeff 0≠0/\L.derivative=0)
def bPN(er:ℕ):U:=if er=3 then fac else localU^2
theorem fIn{er:ℕ}(he:er=3\/er=4):
 (bPN er:U).coeff 0=(X:D)^er:=by
 rcases he with rfl|rfl
 ·exact iMK
 ·simp[bPN,localU,aee,ags,pow_succ];ring
theorem il1(er:ℕ):
 ao2 (shift (bPN er:U)) 1 5 0:=by
 unfold bPN
 split
 ·exact iMJ
 ·rw[map_pow,dDI]
  exact((cTJ.pow 2).pow 2).mono (by decide) (by decide) (by decide)
theorem jbt{p q:D}{P:U}{r j z w h t:ℕ}
 (hp:ao2 (shift P) r w h)(he:P.coeff 0=p*q)(hb:Pl q r j z)
 (ht:ah1 1 0 0 0 p)(sp:aYZ p t):
 ao2 (shift (liftQ q)) (r+t-1) j z:=by
 rcases sp with rfl|⟨rfl,nz,ev⟩
 ·have y:Pl (C X:D) 1 0 0:=by simpa only[adW,coeff_C_zero] using (cvH (K:=K) 0)
  have v:=y.mul (fS2 hb)
  rw[epR]
  exact((cdI hb).mono (by omega) le_rfl le_rfl).add
   ((cTK.mul (cdI v)).mono (by omega) (by omega) (by omega))
 ·exact(jbu hp he hb ht nz ev).mono (by omega) le_rfl le_rfl
def inp(s j T H d t i:ℕ):=box (s+t*i) (j+5*i-d) (T+i*H-H)
def out(s j T H t i:ℕ):=box (s+t*i) (j+5*i) (T+i*H)
abbrev Vars(K:Type) [Field K](s j T H d t b:ℕ):=LA.Aux K b (inp s j T H d t)
abbrev Eqs(K:Type) [Field K](s j T H t b:ℕ):=LA.Aux K b (out s j T H t)
variable {V:Type*} [AddCommGroup V] [Module K V]
variable {s j T H d t b:ℕ}
local notation "Y" => (V × Vars K s j T H d t b)
def agh(i:ℕ):Y→ₗ[K] D:=
 if h:i<b then
  (aHy (inp s j T H d t i)).comp ((LinearMap.proj (⟨i,h⟩:Fin b)).comp (LinearMap.snd K _ _))
 else 0
theorem cQS(u:Y)(i:ℕ)(hi:i<b):
 Pl (agh i u) (s+t*i) (j+5*i-d) (T+i*H-H):=by
 apply(awo _ _ _ _).mp
 rw[agh,dif_pos hi]
 exact u6f _ _
def minus{W:Type*} [AddCommGroup W] [Module K W](P Q:V→ₗ[K] W):V→ₗ[K] W:=P-Q
def advance(F:U)(er:ℕ)(P:V→ₗ[K] U)(Q:V→ₗ[K] D):V→ₗ[K] U:=
 f9d.comp (minus (K:=K) (V:=V) (W:=U) ((LinearMap.mulLeft K (bPN er)).comp P)
    ((LinearMap.mulLeft K F).comp (liftQ.comp Q)))
def diff(L:D)(P:V→ₗ[K] U)(Q:V→ₗ[K] D):V→ₗ[K] D:=
 minus (K:=K) (V:=V) (W:=D) (fH6.comp P) ((LinearMap.mulLeft K L).comp Q)
def lU(F:U)(er:ℕ)(g:V→ₗ[K] U):ℕ->Y→ₗ[K] U
 | 0=>g.comp (LinearMap.fst K _ _)
 | i+1=>advance (V:=Y) F er (lU F er g i) (agh i)
def aiJ(F:U)(er:ℕ)(L:D)(g:V→ₗ[K] U):
 Y→ₗ[K] Eqs K s j T H t b:=
 LinearMap.pi fun i=>(a6r (out s j T H t i.val)).comp
  (diff (V:=Y) L (lU F er g i.val) (agh i.val))
theorem eKV(F:U)(er:ℕ)(g:V→ₗ[K] U)(v:Y):
 lU F er g 0 v=g v.1:=by rw[lU];rfl
theorem eLy(F:U)(er:ℕ)(g:V→ₗ[K] U)(i:ℕ)(v:Y):
 lU F er g (i+1) v=(bPN er*lU F er g i v-F*liftQ (agh i v)).divX:=by
 rw[lU];rfl
theorem unpack{F:U}{er:ℕ}{L:D}{g:V→ₗ[K] U}(v:Y)
 (z:aiJ F er L g v=0)(i:ℕ)(hi:i<b)
 (bound:Pl ((lU F er g i v).coeff 0-L*(agh i v)) (s+t*i) (j+5*i) (T+i*H)):
 (lU F er g i v).coeff 0=L*(agh i v):=by
 have h:a6r (out s j T H t i) ((lU F er g i v).coeff 0-L*agh i v)=0:=
  congrFun z ⟨i,hi⟩
 have e:=fw7 ((awo _ _ _ _).mpr bound)
 unfold out at h
 rw[h,map_zero] at e
 exact sub_eq_zero.mp e.symm
theorem inP{P F:U}{q L:D}{er i:ℕ}
 (pt:1<=t)(he:er=3\/er=4)(u:ao2 (shift P) (s+t*i) (j+5*i) (T+i*H))
 (hF:ao2 (shift F) 1 5 H)(eF:F.coeff 0=(X:D)^er*L)
 (y:P.coeff 0=L*q)
 (k:ao2 (shift (liftQ q)) (s+t*i+t-1) (j+5*i-d) (T+i*H-H)):
 ao2 (shift (bPN er*P-F*liftQ q).divX) (s+t*(i+1)) (j+5*(i+1)) (T+(i+1)*H):=by
 apply ao2.lower (P:=bPN er*P-F*liftQ q)
 ·rw[map_sub,map_mul,map_mul,Nat.mul_succ t i,Nat.mul_succ 5 i,Nat.succ_mul i H]
  exact(((il1 er).mul u).mono (by omega) (by omega) (by omega)).sub
    ((hF.mul k).mono (by omega) (by omega) (by omega))
 ·rw[coeff_sub,mul_coeff_zero,mul_coeff_zero,fIn he,eF,lift_zero,y,mul_assoc,sub_self]
theorem hYB(F:U)(er:ℕ)(L:D)(g:V→ₗ[K] U)(v:Y)
 (hT:H<=T)(hd:d<=j)(he:er=3\/er=4)
 (hF:ao2 (shift F) 1 5 H)(eF:F.coeff 0=(X:D)^er*L)
 (sp:aYZ L t)(hL:Pl L 0 d H)
 (hG:ao2 (shift (g v.1)) s j T)
 (z:aiJ F er L g v=0):
 ato F ((X:D)^er) L b (g v.1):=by
 have pt:1<=t:=by rcases sp with rfl|⟨rfl,_⟩<;>decide
 have step (i:ℕ)(hi:i<=b):
   ao2 (shift (lU F er g i v)) (s+t*i) (j+5*i) (T+i*H) /\
   (i<b->(lU F er g i v).coeff 0=L*agh i v):=by
  induction i with
  | zero=>
   have u:ao2 (shift (lU F er g 0 v)) (s+t*0) (j+5*0) (T+0*H):=by
    rw[eKV,mul_zero,mul_zero,zero_mul,add_zero,add_zero,add_zero];exact hG
   refine⟨u,fun h=>unpack v z 0 h ?_⟩
   have p:=u 0
   rw[(dyV _).1] at p
   exact p.sub ((hL.mul (cQS v 0 h)).mono (by omega) (by omega) (by omega))
  | succ i ih=>
   have h:i<b:=by omega
   have⟨u,ui⟩:=ih h.le
   have y:=ui h
   have k:=jbt u y (cQS v i h) hL.slope sp
   have val:ao2 (shift (lU F er g (i+1) v)) (s+t*(i+1)) (j+5*(i+1)) (T+(i+1)*H):=by
    rw[eLy]
    exact inP pt he u hF eF y k
   refine⟨val,fun hn=>unpack v z _ hn ?_⟩
   have p:=val 0
   rw[(dyV _).1] at p
   have q:=hL.mul (cQS v _ hn)
   simp only[Nat.succ_mul,Nat.mul_succ] at p q ⊢
   exact p.sub (q.mono (by omega) (by omega) (by omega))
 have ok (n i:ℕ)(h:i+n<=b):ato F ((X:D)^er) L n (lU F er g i v):=by
  induction n generalizing i with
  | zero=>trivial
  | succ n ih=>
   refine⟨agh i v,(step i (by omega)).2 (by omega),?_⟩
   have vs:=ih (i+1) (by omega)
   rw[eLy] at vs
   have y:=adapt eF (ih i (by omega)) (bPN er) (liftQ (agh i v))
    (fIn he) vs
   rw[lift_zero] at y
   exact y
 simpa only[eKV] using ok b 0 (by omega)
theorem unique(F:U)(er:ℕ)(L:D)(g:V→ₗ[K] U)(v:Y)
 (hT:H<=T)(hd:d<=j)(hn:L≠0)(hL:Pl L 0 d H)
 (z:aiJ F er L g v=0)(hg:g v.1=0):v.2=0:=by
 have go (i:ℕ)(hi:i<=b):lU F er g i v=0/\(i<b->agh i v=0):=by
  induction i with
  | zero=>
   have p:lU F er g 0 v=0:=by rw[eKV];exact hg
   refine⟨p,fun h=>?_⟩
   have e:=unpack v z 0 h (by
    apply Pl.sub
    ·rw[p,coeff_zero];exact(awo _ _ _ _).mp (Submodule.zero_mem _)
    exact(hL.mul (cQS v 0 h)).mono (by omega) (by omega) (by omega))
   rw[p,coeff_zero] at e
   exact(mul_eq_zero.mp e.symm).resolve_left hn
  | succ i ih=>
   have h:i<b:=by omega
   have p:lU F er g (i+1) v=0:=by
    rw[eLy]
    rw[(ih h.le).1,(ih h.le).2 h,map_zero,mul_zero,mul_zero,sub_self,divX_zero]
   refine⟨p,fun hi'=>?_⟩
   have e:=unpack v z (i+1) hi' (by
    apply Pl.sub
    ·rw[p,coeff_zero];exact(awo _ _ _ _).mp (Submodule.zero_mem _)
    have q:=hL.mul (cQS v _ hi')
    simp only[Nat.succ_mul,Nat.mul_succ] at q ⊢
    exact q.mono (by omega) (by omega) (by omega))
   rw[p,coeff_zero] at e
   exact(mul_eq_zero.mp e.symm).resolve_left hn
 funext i
 have e:aHy (inp s j T H d t i) (v.2 i)=0:=by
  have q:=(go i.val i.isLt.le).2 i.isLt
  rw[agh,dif_pos i.isLt] at q
  exact q
 exact(eiz _) (e.trans (map_zero _).symm)
end
end ProximityPrize.SubmissionBinaryLower.a8i
