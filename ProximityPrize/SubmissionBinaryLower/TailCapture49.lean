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
theorem MwP (F:(AEG K)[X]) (a L:AEG K)
  (g:U→ₗ[K] (AEG K)[X]) (Q:ℕ->U→ₗ[K] AEG K) (u:U)
  (mR J T H d b:ℕ) (hT:H<=T) (hd:d<=J)
  (hF:∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG:∀ j,Bounds ((g u).coeff j) (mR+2*j) J T)
  (hQ:∀ i<b,Bounds (Q i u) (mR+2*i) (J+5*i-d) (T+i*H-H)):
  ∀ i<b,Ep0 F a L g Q i u∈supp (ugH mR J T H i):=by
 have step (i:ℕ) (hi:i<=b) (j:ℕ):
   Bounds ((Ow F a g Q i u).coeff j) (mR+2*(i+j)) (J+5*i) (T+i*H):=by
  induction i generalizing j with
  | zero=>simpa [Ow] using hG j
  | succ i ih=>
   have ha':=ha.mul (ih (by omega) (j+1))
   have hf':=(hF j).mul (hQ i (by omega))
   change Bounds (((C a*(Ow F a g Q i u)-F*C (Q i u)).divX).coeff j) _ _ _
   rw[coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C]
   apply (ha'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)).sub
   apply hf'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)
 intro i hi
 apply (B5D _ _ _ _).mpr
 have one:=step i hi.le 0
 have two:=hL.mul (hQ i hi)
 change Bounds (((Ow F a g Q i u).coeff 0)-L*(Q i u)) _ _ _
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
noncomputable local instance:CommRing (AEG K):=AddMonoidAlgebra.commRing
abbrev ut0 (K:Type*) (s J T H d b:ℕ):=udC.Aux K b (ugN s J T H d)
abbrev EsU (K:Type*) (s J T H b:ℕ):=udC.Aux K b (ugH s J T H)
variable {U:Type*} [AddCommGroup U] [Module K U]
variable {s J T H d b:ℕ}
noncomputable def u8J (i:ℕ):(U × ut0 K s J T H d b)→ₗ[K] AEG K:=
 if hi:i<b then
  (B5O (ugN s J T H d i)).comp ((LinearMap.proj (⟨i,hi⟩:Fin b)).comp (LinearMap.snd K _ _))
 else 0
noncomputable def urh (F:(AEG K)[X]) (a L:AEG K) (g:U→ₗ[K] (AEG K)[X]):
  (U × ut0 K s J T H d b)→ₗ[K] EsU K s J T H b:=
 equations F a L (g.comp (LinearMap.fst K _ _)) u8J b (ugH s J T H)
theorem Jq3 (u:U × ut0 K s J T H d b) (i:ℕ) (hi:i<b):
  Bounds (u8J i u) (s+2*i) (J+5*i-d) (T+i*H-H):=by
 apply (B5D _ _ _ _).mp
 rw[u8J,dite_eq_left hi]
 change B5O (ugN s J T H d i) (u.2 ⟨i,hi⟩)∈supp (ugN s J T H d i)
 exact u6f _ _
theorem GBQ (F:(AEG K)[X]) (a L:AEG K) (g:U→ₗ[K] (AEG K)[X])
  (v:U × ut0 K s J T H d b) (hH:H<=T) (hd:d<=J)
  (hF:∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG:∀ j,Bounds ((g v.1).coeff j) (s+2*j) J T)
  (zero:urh F a L g v=0):BW5 F a L b (g v.1):=
 by
  let gg:=g.comp (LinearMap.fst K U (ut0 K s J T H d b))
  let qq:=u8J (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
  have cov:=MwP F a L gg qq v s J T H d b hH hd hF ha hL hG (Jq3 v)
  exact JpC F a L gg qq b (ugH s J T H) v cov zero
theorem FW4 (F:(AEG K)[X]) (a L:AEG K) (g:U→ₗ[K] (AEG K)[X])
  (v:U × ut0 K s J T H d b) (hH:H<=T) (hd:d<=J) (A6n:L≠0)
  (hF:∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG:∀ j,Bounds ((g v.1).coeff j) (s+2*j) J T)
  (zero:urh F a L g v=0) (hg:g v.1=0):v.2=0:=by
 funext i c
 let gg:=g.comp (LinearMap.fst K U (ut0 K s J T H d b))
 let qq:=u8J (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
 have cov:=MwP F a L gg qq v s J T H d b hH hd hF ha hL hG (Jq3 v)
 have hz:=M7J F a L A6n gg qq b (ugH s J T H) v cov zero hg i.val i.isLt
 have hq:B5O (ugN s J T H d i) (v.2 i)=0:=by
  simpa only [qq,u8J,dite_eq_left i.isLt,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.snd_apply] using hz
 have eq:=congrArg (DFe (ugN s J T H d i)) hq
 rw[Jmx,map_zero] at eq
 exact congrFun eq c
end ProximityPrize.SubmissionBinaryLower.ug8
namespace ProximityPrize.SubmissionBinaryLower.umH
open Polynomial ubi ubw ucK uck uf8
open ucz udC ueF ug8 ukd
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K] [CharP K 2]
theorem GBc {w W s q T:ℕ} (hw:1<w) (x:K) (y:K[X]) (hy:y.natDegree<=q)
  (u:Ajn K w W s q T) (j:ℕ):
  Bounds ((A4t x y u).coeff j) (s+2*j) (W/(w-1)) T:=by
 have h:=ukd.sum (J:=W/(w-1)) (T:=T) x y q hy (by omega:0<w) (decode (width q T) u)
 have wt (e:UK w W s) (hn:decode (width q T) u e≠0):
   (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T:=by
  have hg:=u0F (fun e:UK w W s=>q*ABY e.1) T u e hn
  change (decode (width q T) u e).natDegree+q*ABY e.1<=T at hg
  have he:2*e.1.2.2.1+e.1.2.1<=ABY e.1:=by unfold ABY;omega
  have:=Nat.mul_le_mul_left q he;omega
 have wy (e:UK w W s) (_:decode (width q T) u e≠0):2*e.1.2.2.1+e.1.2.1<=W/(w-1):=by
  have hh:=unw.u7P w W s hw e
  unfold ABY at hh;omega
 exact (h wt wy j).mono (by omega) le_rfl le_rfl
end ProximityPrize.SubmissionBinaryLower.umH
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw uck uf8
open ucK ueF ug8 ucF
open udC
open scoped BigOperators
variable {K:Type} [Field K] [CharP K 2]
theorem HDN {a:K[X][X]} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  {w W s q T J:ℕ} (hw:1<w) (x:K) (y:K[X]) (hy:y.natDegree<=q)
  (u:AJh w W s q T J a.natDegree (AND a)->K) (j:ℕ):
  Bounds ((A4t x y (BJn a w W s q T J u)).coeff j) (s+2*j) (J+s) T:=by
 let v:=BJn a w W s q T J u
 have hw0:0<w:=by omega
 have h:=ukd.sum (J:=J+s) (T:=T) x y q hy hw0 (decode (width q T) v)
 have wt (e:UK w W s) (hn:decode (width q T) v e≠0):
   (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<=T:=by
  have hg:=u0F (fun e:UK w W s=>q*uck.ABY e.1) T v e hn
  change (decode (width q T) v e).natDegree+q*uck.ABY e.1<=T at hg
  have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  unfold uck.ABY at hg
  omega
 have wy (e:UK w W s) (hn:decode (width q T) v e≠0):
   2*e.1.2.2.1+e.1.2.1<=J+s:=by
  have identity:coord (CcY a w W s q T J u) e=decode (width q T) v e:=by
   rw[<-u8S an ab w W s q T J hw u]
   change coord (∑ e',cC (decode (width q T) v e')*ucS e'.1) e=_
   exact EGl hw0 _ _
  by_contra! he
  apply hn
  rw[<-identity]
  unfold coord
  rw[M1P a w W s q T J hw0 u _ _ he,coeff_zero]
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
local instance:CommRing (AEG K):=AddMonoidAlgebra.commRing
local instance:CommRing ((AEG K)[X]):=AddMonoidAlgebra.commRing
local notation (priority := high) "X" => Polynomial.X
local notation "A" => Polynomial K
local notation "U" => AHu (Polynomial K)
def B1n (p:U):Prop:=∀ j,At9 1 0 0 j (p.coeff j)
lemma B1n.add {p q:U} (a:B1n p) (b:B1n q):B1n (p+q):=by
 intro j u v l h
 rw[coeff_add,EYG] at h
 by_cases z:c3 (p.coeff j) u v l=0
 .rw[z,zero_add] at h;exact b j u v l h
 exact a j u v l z
lemma B1n.mul {p q:U} (a:B1n p) (b:B1n q):B1n (p*q):=by
 intro j u v l h
 rw[coeff_mul,Foj] at h
 by_contra ht
 apply h
 apply Finset.sum_eq_zero
 intro r hr
 have ht':=Finset.HasAntidiagonal.mem_antidiagonal.mp hr
 by_contra hn
 exact ht (((a r.1).mul (b r.2) u v l hn).trans ht'.le)
lemma Hgd (a:A):B1n (YS a):=by
 intro j u v l h
 by_cases hz:u=0
 .simp[hz]
 exfalso
 apply h
 by_cases hj:j=0<;>by_cases hv:v=0<;>simp[YS,c3,coeff_C,hj,hv,hz]
lemma PdC:B1n (Ahq:U):=by
 intro j u v l h
 by_cases hz:u=0
 .simp[hz]
 exfalso
 apply h
 by_cases hj:j=0<;>by_cases hv:1=v<;>simp[Ahq,c3,coeff_C,coeff_X,coeff_one,hj,hv,hz]
lemma PdD:B1n (X:U):=by
 intro j u v l h
 by_cases hz:u=0
 .simp[hz]
 exfalso
 apply h
 by_cases hj:1=j<;>by_cases hv:v=0<;>simp[c3,coeff_one,coeff_X,hj,hv,hz]
lemma LXt:B1n (X*Afd:U):=by
 intro j u v l h
 have eq:(X*Afd:U).coeff j=if j=1 then C X else 0:=by
  rw[mul_comm];exact coeff_C_mul_X _ _
 rw[eq] at h
 split_ifs at h with hj
 .by_cases hv:v=0
  .by_cases hu:1=u
   .simp[hj,<-hu]
   simp[c3,coeff_C,coeff_X,hv,hu] at h
  simp[c3,coeff_C,hv] at h
 simp[c3] at h
lemma B1n.pow {p:U} (a:B1n p) (n:ℕ):B1n (p^n):=by
 induction n with
 | zero=>simpa [YS] using Hgd (1:A)
 | succ n ih=>rw[pow_succ];exact ih.mul a
lemma LI0 {R:Type*} [CommRing R] (f:R→+*U) (x:U)
  (h:∀u,B1n (f u)) (hx:B1n x) (g:R[X]):
  B1n (eval₂RingHom f x g):=by
 induction g using Polynomial.induction_on with
 | C a=>simpa using h a
 | add p q hp hq=>rw[map_add];exact hp.add hq
 | monomial n a _=>
  rw[map_mul,map_pow]
  simpa using (h a).mul (hx.pow (n+1))
def bi (x:K) (y:A):Nd A→+*U:=
 eval₂RingHom (eval₂RingHom ((C.comp C).comp C) (YS (C x)+X)) (YS y+Ahq+X*Afd)
def AV0 (x:K) (y:A):Wa A→+*U:=
 eval₂RingHom (bi x y) Afd
lemma LR0 (x:K) (y:A) (p:Nd A):B1n (bi x y p):=by
 unfold bi
 apply LI0
 .intro u
  apply LI0
  .intro v
   exact Hgd v
  exact (Hgd (C x)).add PdD
 exact ((Hgd y).add PdC).add LXt
lemma SVn (x:K) (y:A) (F:Wa A)
  (slope:F.natDegree=1) (KG:yN (F.coeff 1) x=0):
  B1n (AV0 x y F):=by
 have div:C (X-C (C x))∣F.coeff 1:=by
  rw[C_dvd_iff_dvd_coeff]
  intro k
  apply Polynomial.dvd_iff_isRoot.mpr
  have hh:=congrArg (fun p:Polynomial A=>p.coeff k) KG
  simpa [yN,coeff_map,IsRoot.def] using hh
 obtain ⟨p,hp⟩:=div
 have cv:bi x y (C (X-C (C x)))=X:=by
  simp[bi,YS]
 have eq:AV0 x y F=bi x y (F.coeff 0)+bi x y p*(X*Afd):=by
  unfold AV0
  rw[coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range' _ (show F.natDegree<2 by omega)]
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
  rw[hp,map_mul,cv]
  ring
 rw[eq]
 exact (LR0 _ _ _).add ((LR0 _ _ _).mul LXt)
lemma SCd (x:K) (y:A) (e:ℕ×ℕ×ℕ×ℕ):
  expand (AEG K) 2 (udF (C x) y e)=AV0 x y (ucS e):=by
 have xc:AV0 x y cX=YS (C x)+X:=by simp[AV0,bi,cX]
 have yc:AV0 x y cY=YS y+Ahq+X*Afd:=by simp[AV0,bi,cY]
 have rc:AV0 x y cR=Afd:=by simp[AV0,cR]
 have Bms:(2:U)=0:=CharP.cast_eq_zero _ 2
 have h1:AV0 x y (cY+cX*cR)=YS y+YS (C x)*Afd+Ahq:=by
  rw[map_add,map_mul,yc,xc,rc,add_mul]
  calc
   _=YS y+YS (C x)*Afd+Ahq+2*(X*Afd):=by ring
   _=_:=by rw[Bms,zero_mul,add_zero]
 have h2:AV0 x y (cX^2)=YS (C x^2)+X^2:=by
  rw[map_pow,xc,add_sq,Bms,zero_mul,zero_mul,add_zero]
  simp[YS]
 have h3:AV0 x y (cY^2)=YS (y^2)+(Ahq^2+X^2*Afd^2):=by
  rw[map_pow,yc,add_sq,Bms,zero_mul,zero_mul,add_zero,add_sq,Bms,
   zero_mul,zero_mul,add_zero,mul_pow,add_assoc]
  simp[YS]
 unfold ucS udF
 conv_rhs=>rw[map_mul,map_mul,map_mul,map_pow,rc,map_pow,h1,map_pow,h2,map_pow,h3]
 simp only[localU,AkW,Afd,Ahq,YS,map_add,map_mul,map_pow,expand_C,expand_X]
lemma EqP {w WF:ℕ} (x:K) (y:A) (fc:UK w WF 1->A):
  expand (AEG K) 2 (localized x y fc)=AV0 x y (∑ e,cC (fc e)*ucS e.1):=by
 unfold localized
 rw[map_sum,map_sum]
 apply Finset.sum_congr rfl
 intro e _
 rw[map_mul,map_mul,SCd]
 simp[YS,cC,AV0,bi]
theorem FW3 {w WF q H:ℕ} (hw:0<w) (x:K) (y:A) (hy:y.natDegree<=q)
  (fc:UK w WF 1→A) (F:Wa A)
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (GeR:∀i,(F.coeff i).natDegree<=5) (slope:F.natDegree=1)
  (KG:yN (F.coeff 1) x=0) (j:ℕ):
  Bounds ((localized x y fc).coeff (j+1)) (2*(j+1)) 5 H:=by
 have h:=G4N hw x y hy fc F heq height GeR j
 refine ⟨?_,h.Cck,h.AAq⟩
 have hh:=SVn x y F slope KG (2*(j+1))
 rw[heq,<-EqP,coeff_expand_mul' (by decide:0<2)] at hh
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
open udH (Eqd)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
abbrev ud7 (B:Type*) (s JB T H:ℕ) (depth degree:B->ℕ):=
 Σ i:B,Σ j:Fin (depth i),↥(ugN s JB T H (degree i) j.val)
abbrev ud2 (B:Type*) (s JB T H:ℕ) (depth:B->ℕ):=
 Σ i:B,Σ j:Fin (depth i),↥(ugH s JB T H j.val)
theorem SMh {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv regularPrimary:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (lY:∀j,yN (F.coeff 1) (x (KG j))=0)
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (regularPrimary r) s (AJv r) J (T+s*H)))+
    Fintype.card (ud2 B s JB T H AWH)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(BAr (A3Q d) (source q T u)).natDegree<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*regularPrimary r+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u)):=by
 classical
 let U:=AJh w W s q T J d.natDegree (AND d)->K
 let V:=Aux K AJg orders s 1 q T H
 let C:=ud7 B s JB T H AWH db->K
 let bx:=x ∘ KG
 let byv:=y ∘ KG
 let bf (r:B):=localized (bx r) (byv r) fc
 let At7:(U×V)→ₗ[K](Ajn K w W s q T×V):=
  ((BJn d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let BAt:=(BJn d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let CWS:=(ABd AJg orders x y fc).comp
  (At7.comp (LinearMap.fst K (U×V) C))
 let Boy:((U×V)×C)→ₗ[K]((r:R)->ubo.ATL (regularPrimary r) s (AJv r) J (T+s*H)->K):=
  LinearMap.pi (fun i=>
   (ubo.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J (T+s*H)).comp BAt)
 let zread (i:B):C→ₗ[K] ut0 K s JB T H (db i) (AWH i):=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] EsU K s JB T H (AWH i):=
  (ug8.urh (bf i) (a i) (L i) (A4t (bx i) (byv i))).comp
   (BAt.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BDt:((U×V)×C)→ₗ[K](ud2 B s JB T H AWH->K):=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=CWS.prod (Boy.prod BDt)
 have bz (uvz:(U×V)×C) (h:BDt uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0<w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H:=
  umH.Sharp.FW3 (by omega) _ _ (hy (KG r)) fc F heq height AY6 slope (lY r) j
 have unique:∀ u,rows u=0 ->out u=0 ->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:ABd AJg orders x y fc (BJn d w W s q T J u,v)=0:=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:BJn d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=D0n AJg orders x y fc hw0 hs hH hy hfc ord ATb
   (BJn d w W s q T J u,v) p uu
  have ez:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:BAt ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (BAt ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (B5D _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.FW4 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (A6n i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz:
   Module.finrank K (Rows K AJg s q T ×
    (((r:R)->ubo.ATL (regularPrimary r) s (AJv r) J (T+s*H)->K)×(ud2 B s JB T H AWH->K)))+
    Module.finrank K (AJh w (W-AAE w F) (s-1) q (T-UT q F)
     (J-4) d.natDegree (AND d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using AN3
 obtain ⟨co,inj⟩:=FWx dn dp w W s q T J hw F ADE.ne_zero slope inv Kw
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=FWt rows out _ co inj unique sz
 let U':=BJn d w W s q T J u
 have hp:ABd AJg orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=FWy dn dp w W s q T J hw F ADE Ai0 slope inv u notBad
 have Bbg:=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ Bbg,?_,?_,?_⟩
 .exact uyy AJg orders x y fc hw0 hs hH hy hfc (U',v) hp
 .have er:Boy ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.GTI F (x (reg i)) (y (reg i)) (regularPrimary i) (AJv i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 .have eb:BDt ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=A4t (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.urh (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   .exact (GBc hw (bx i) (byv i) (hy (KG i)) U' j).mono le_rfl h le_rfl
   .exact (HDN dn dp hw (bx i) (byv i) (hy (KG i)) u j).mono le_rfl h le_rfl
  exact ug8.GBQ (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem SMl {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
  (orders AJg:I->ℕ) (reg:R->I) (KG:B->I) (AJv:R->ℕ) (AWH:B->ℕ)
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (ADE:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (Ai0:Irreducible (AZy F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (orders i))
  (ATb:∀ i,∃ a b,a+b=orders i/\AVm (localized (x i) (y i) fc) a b≠0)
  (a L:B->AEG K) (db:B->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (lY:∀j,yN (F.coeff 1) (x (KG j))=0)
  (AN3:(∑ i,Fintype.card (sS (AJg i) s q T))+
    (∑ r,Fintype.card (ubo.ATL (AJg (reg r)) s (AJv r) J (T+s*H)))+
    Fintype.card (ud2 B s JB T H AWH)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (AJg i-orders i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H AWH db)):
  ∃ (u:Ajn K w W s q T) (v:Aux K AJg orders s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(BAr (A3Q d) (source q T u)).natDegree<=J/\
   (∀ i,AHM (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*Ayv (decode (A4u q (T-H)) (v i))) (AJg i))/\
   (∀ r:R,∀ l<AJv r,∀ j,2*AJg (reg r)+3*s<=2*l+j ->j<=J+4*s ->
    ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
   (∀ r:B,BW5 (localized (x (KG r)) (y (KG r)) fc) (a r) (L r) (AWH r)
    (A4t (x (KG r)) (y (KG r)) u)):=
 SMh hw hs hH hJB x y hy orders AJg reg KG AJv
  (fun r=>AJg (reg r)) AWH fc F heq height ADE slope inv Ai0 d dn dp
  Kw AY6 ord ATb a L db hd A6n ha hL lY AN3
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
private theorem IBf (n:ℕ) (h:n<=5):
  Bounds ((X:AEG K)^n) 0 5 0:=by
 have o:ukd.BQl (Ahq:AHu (Polynomial K)) 0 1 0:=
  ukd.Cck
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:AEG K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem uti {w W WF s q T H J JB:ℕ}
  (hw:1<w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
  (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
  (AZg:Finset I) (depth:ℕ)
  (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
  (cover:∀ i∈AZg,∃ r,reg r=i/\br r=depth)
  (Ya:∀ i,b i≠0 ->
   (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
  (fc:UK w WF 1->K[X]) (F:Wa (Polynomial K))
  (heq:F=∑ e,cC (fc e)*ucS e.1) (height:UT q F<=H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:ADM F=0)
  (A5d:AAE w F<=WF) (hwf:w-1<=WF)
  (Uu:(F.coeff 1).natDegree=4)
  (ord:∀ i,AHM (localized (x i) (y i) fc) (k i))
  (AY6:∀ j,(F.coeff j).natDegree<=5)
  (Ai0:Irreducible (AZy F))
  (ATb:∀ i,∃ a b,a+b=k i/\AVm (localized (x i) (y i) fc) a b≠0)
  (hy:∀ i,(y i).natDegree<=q)
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (Kw:(BAr (A3Q d) F).natDegree=4)
  (AsU:∀ r,k (reg r)=2)
  (AsA:∀ r,yN (F.coeff 1) (x (reg r))≠0)
  (L:E->AEG K) (db:E->ℕ)
  (hd:∀ i,db i<=JB) (A6n:∀ i,L i≠0)
  (er5:∀ i,er i<=5) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (BTn:∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:AEG K)^(er r)*L r)
  (lY:∀j,yN (F.coeff 1) (x (ex j))=0)
  (AN3:(∑ i,Fintype.card (sS (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.ATL (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (ud2 E s JB T H be)+
    Fintype.card (AJh w (W-AAE w F) (s-1) q (T-UT q F) (J-4) d.natDegree (AND d))<
   Fintype.card (AJh w W s q T J d.natDegree (AND d))+
    (∑ i,Fintype.card (sS (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E s JB T H be db)):
  ∃ (Q':Nd (Polynomial K)) (AkO:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
   AkO.card<=Fintype.card R*H/\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
   Vi Q' w+2*depth*AZg.card<=W+s*(WF-(w-1))/\
   (∀ i,ALw (m i) (k i) s<=
    YJ Q' (x i) (y i)+(if i∈AZg then 2*depth else 0))/\
   ∀ z∉AkO,∀ (P:K[X]) (AGy:Finset I),P.natDegree<=w->ABm (ZG F z) P=0 ->
    (∀ i,i∈AGy↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈AGy then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,Bkh,ABd,rtests,etests⟩:=SMl hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv Ai0 d dn dp Kw AY6 ord ATb (fun i=>(X:AEG K)^er i) L db hd A6n
  (fun i=>IBf (er i) (er5 i)) hL lY AN3
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  udR.FW0 (R:=K[X][X]) (F:=FractionRing K[X][X])
   (A3Q d) F (source q T u) s J slope gs Kw.le Bkh
 exact urR hw hs x y reg ex AZg depth k m b br be er cover Ya
  fc F heq height irr slope inv A5d hwf Uu ord AsU AsA u v proper bound ABd rtests L BTn etests
end
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.UgZUtiCore
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK uck ucz udC ueF ueS ucb udR ucF uby uda ubY udo
open udH (udb AEF)
open udj (regular three)
open ucg (count)
open ubx (A Tg)
open udD (VJ)
open ucu (VF)
open UgZCore
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem Iai (c:SG) (A96:c.C6T=2) (hJs:2<=c.J+c.s) (n T H:ℕ) (ht:H<=T):
    (Fintype.card (ud2 (Fin n) c.s (c.J+c.s) T H (fun _=>c.e)):ℤ) -
     Fintype.card (ud7 (Fin n) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2))<=
     n*(2*c.ufrV*((T:ℤ)+1)+c.uf7V*H):=by
  have single:
      (∑ i:Fin c.e,(((ugH c.s (c.J+c.s) T H i.val).card:ℤ) -(ugN c.s (c.J+c.s) T H 2 i.val).card))<=
      2*c.ufrV*((T:ℤ)+1)+c.uf7V*H:=by
    have ACa:(∑ i∈Finset.range c.e,((c.s:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*(i:ℤ)+1)*H))=
        2*c.ufrV*((T:ℤ)+1)+c.uf7V*H:=by
      have A4x:(∑ i∈Finset.range c.e,((c.s:ℤ)+2*i+1)*(2*((T:ℤ)+i*H+1)+((c.J:ℤ)+c.s+5*(i:ℤ)+1)*H))=
          (2*((T:ℤ)+1))*(∑ i∈Finset.range c.e,((c.s:ℤ)+2*i+1))+
          (H:ℤ)*(∑ i∈Finset.range c.e,((c.s:ℤ)+2*i+1)*(2*(i:ℤ)+((c.J:ℤ)+c.s)+5*i+1)):=by
        rw [Finset.mul_sum,Finset.mul_sum, <-Finset.sum_add_distrib]
        apply Finset.sum_congr rfl;intro i _;ring
      have hu1:=ErC c;have hu2:=ErB c;rw [A96] at hu1 hu2
      push_cast at hu1 hu2;rw [A4x,hu1,hu2];ring
    rw [<-ACa, <-Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum;intro i _
    unfold ugH ugN;rw [BMC,BMC]
    have h1:H<=T+i.val*H:=ht.trans (Nat.le_add_right ..)
    have h2:2<=c.J+c.s+5*i.val:=hJs.trans (Nat.le_add_right ..)
    push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
    have nn:0<=((c.s:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
    nlinarith only [nn]
  have hr:(Fintype.card (ud2 (Fin n) c.s (c.J+c.s) T H (fun _=>c.e)):ℤ)=
      (n:ℤ)*(∑ i:Fin c.e,((ugH c.s (c.J+c.s) T H i.val).card:ℤ)):=by
    simp only [ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
  have hc:(Fintype.card (ud7 (Fin n) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):ℤ)=
      (n:ℤ)*(∑ i:Fin c.e,((ugN c.s (c.J+c.s) T H 2 i.val).card:ℤ)):=by
    simp only [ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
  rw [hr,hc, <-mul_sub, <-Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
theorem ugZ {c:SG} (cert:Cert c) (Bo9:c.DEl=false) (A96:c.C6T=2)
    {Kc Kl:I ->K} {q:ℕ} (hq:q=1 \/q=2)
    (f:Model Kc Kl q) (Wv:ANY f)
    (US:∀ i,f.k i<=3) (hi:f.WF<=5671550) (_n3:(three f).card<=96471)
    (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
    (S:Finset K) (P:K ->K[X]) (Az:K ->Finset I)
    (native:∀ z∈S,Nonempty (yK f z (P z) (Az z)))
    (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995)
    (pass:c.udx q ((f.WF:ℤ) -5242874) (count f.k 0) (count f.k 1) (count f.k 3) (VF f) d.natDegree):
    AFe Kc Kl q S P Az (c.CHX*q+2097152*(42*q)):=by
  classical
  have ok:=of_decide_eq_true cert.RI
  have hs1:1<=c.s:=by omega
  have DSv:2<=c.J+c.s:=by omega
  let H:=UT q f.F;let h:=AND d;let T:=c.aux1*q
  obtain ⟨hT,Bsu⟩:=GSG cert hq f Wv US hi d red pass
  simp only [Bo9,Bool.false_eq_true,↓reduceIte,sub_zero] at Bsu
  have rr:=LKq cert T H
  have td:=(Iai c A96 DSv (AH6 f).card T H hT).trans_eq (by rw [ud4])
  have Bco:
      (∑ i,Fintype.card (sS (c.lH f i) c.s q T))+
       (regular f).card*Fintype.card (ubo.ATL (c.b+c.r) c.s c.r c.J (T+c.s*H))+
       Fintype.card (ud2 (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e))+
       Fintype.card (AJh wY (c.weight f -f.WF) (c.s -1) q (T -H) (c.J -4) d.natDegree h)<
      Fintype.card (AJh wY (c.weight f) c.s q T c.J d.natDegree h)+
       (∑ i,Fintype.card (sS (c.lH f i -f.k i) (c.s -1) q (T -H)))+
       Fintype.card (ud7 (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;push_cast;rw [rr];dsimp only [T,H,h] at Bsu td ⊢;push_cast at Bsu td ⊢;linarith only [Bsu,td]
  obtain ⟨r,rmem,ronto⟩:=uex (regular f)
  obtain ⟨e,emem,eonto⟩:=uex (AH6 f)
  choose L Ln Lb Lf using fun i=>EWg c f le_rfl (e i) (emem i)
  have facts (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have Bcn:
      (∑ i,Fintype.card (sS (c.lH f i) c.s q T))+
       (∑ j,Fintype.card (ubo.ATL (c.lH f (r j)) c.s c.r c.J (T+c.s*H)))+
       Fintype.card (ud2 (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e))+
       Fintype.card (AJh wY (c.weight f -AAE wY f.F) (c.s -1) q (T -UT q f.F) (c.J -4) d.natDegree h)<
      Fintype.card (AJh wY (c.weight f) c.s q T c.J d.natDegree h)+
       (∑ i,Fintype.card (sS (c.lH f i -f.k i) (c.s -1) q (T -H)))+
       Fintype.card (ud7 (Fin (AH6 f).card) c.s (c.J+c.s) T H (fun _=>c.e) (fun _=>2)):=by
    have tc:=ugx (fun j=>c.lH f (r j)) c.s c.r c.J (T+c.s*H) (fun j=>(facts j).2.2.1)
    have gc:=ugk (congrArg (c.weight f -·) f.fw) wY (c.s -1) q (T -H) (c.J -4) d.natDegree h
    rw [tc,gc];exact Bco
  have cover (i:I) (hi':i∈regular f):∃ j,r j=i/\ c.r=c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
  have Ya (i:I) (non:c.AOV f i ≠ 0):
      (∃ j,r j=i/\ c.r=c.AOV f i) \/(∃ j,e j=i/\ c.e=c.AOV f i):=by
    by_cases hr:i∈regular f
    . obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
    by_cases he:i∈AH6 f
    . obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(BK2 c f i he).2.2.symm⟩
    . simp [SG.AOV,hr,he] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.Uu d red).1
  obtain ⟨Q,E,proper,AjB,ec,sc,wt,A0b,BRB⟩:=uti
    (J:=c.J) (JB:=c.J+c.s) (by decide:1<wY) hs1 hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (Tg Kc Kl q) r e (regular f) c.r f.k (c.lH f) (c.AOV f)
    (fun _=>c.r) (fun _=>c.e) (fun _=>3) cover Ya f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.Uu f.ord f.degree f.BCh f.ATb (ubx.ugF Kc Kl q)
    d red.1 red.2.1 cd (fun j=>(facts j).1) (fun j=>(facts j).2.1)
    L (fun _=>2) (fun _=>DSv) Ln (fun _=>by decide) Lb Lf (fun j=>(BK2 c f (e j) (emem j)).2.1) Bcn
  exact GSv cert hq f Wv US hi S P Az native O1 Q E proper AjB ec sc wt A0b BRB
end ProximityPrize.SubmissionBinaryLower.UgZUtiCore
