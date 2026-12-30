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
lemma uAsc (F:(Fibre K)[X])(a L:Fibre K)(g:U →ₗ[K] (Fibre K)[X])(Q:ℕ->U →ₗ[K] Fibre K)(u:U)(c J T H d b:ℕ)(r:H<= T)(s:d<= J)(n: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)(q:Bounds a 0 5 0)(p:Bounds L 0 d H)(o: ∀ j,Bounds ((g u).coeff j) (c+2*j) J T)(e: ∀ i< b,Bounds (Q i u) (c+2*i) (J+5*i-d) (T+i*H-H)):
  ∀ i< b,errorTerm F a L g Q i u∈supp (ugH c J T H i):=by
 have f (i:ℕ) (hi:i<= b) (j:ℕ):
   Bounds ((layer F a g Q i u).coeff j) (c+2*(i+j)) (J+5*i) (T+i*H):=by
  induction i generalizing j with
  | zero=> simpa [layer] using o j
  | succ i ih=>
   have h:=q.mul (ih (by omega) (j+1))
   have k:=(n j).mul (e i (by omega))
   change Bounds (((C a*(layer F a g Q i u)-F*C (Q i u)).divX).coeff j) _ _ _;rw[coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C];apply (h.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)).sub
   apply k.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)
 intro i hi;apply (in_box _ _ _ _).mpr;have l:=f i hi.le 0;have m:=p.mul (e i hi);change Bounds (((layer F a g Q i u).coeff 0)-L*(Q i u)) _ _ _;apply (l.mono (by omega) le_rfl le_rfl).sub
 exact m.mono (by omega) (by omega) (by omega)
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
abbrev ut0 (K:Type*)(s J T H d b:ℕ):=udC.Aux K b (ugN s J T H d)
abbrev Eqs49 (K:Type*)(s J T H b:ℕ):=udC.Aux K b (ugH s J T H)
variable {U:Type*} [AddCommGroup U] [Module K U]
variable {s J T H d b:ℕ}
noncomputable def u8J (i:ℕ):(U × ut0 K s J T H d b) →ₗ[K] Fibre K:=
 if hi:i< b then
  (comb3 (ugN s J T H d i)).comp ((LinearMap.proj (⟨i,hi⟩:Fin b)).comp (LinearMap.snd K _ _))
 else 0
noncomputable def urh (F:(Fibre K)[X])(a L:Fibre K)(g:U →ₗ[K] (Fibre K)[X]):
  (U × ut0 K s J T H d b) →ₗ[K] Eqs49 K s J T H b:=
 equations F a L (g.comp (LinearMap.fst K _ _)) u8J b (ugH s J T H)
lemma uAkp (u:U × ut0 K s J T H d b)(i:ℕ)(a:i< b):
  Bounds (u8J i u) (s+2*i) (J+5*i-d) (T+i*H-H):=by apply (in_box _ _ _ _).mp;rw[u8J,dite_eq_left a];change comb3 (ugN s J T H d i) (u.2 ⟨i,a⟩)∈supp (ugN s J T H d i);exact u6f _ _
lemma uAS7 (F:(Fibre K)[X])(a L:Fibre K)(g:U →ₗ[K] (Fibre K)[X])(v:U × ut0 K s J T H d b)(l:H<= T)(o:d<= J)(i: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)(n:Bounds a 0 5 0)(m:Bounds L 0 d H)(k: ∀ j,Bounds ((g v.1).coeff j) (s+2*j) J T)(f:urh F a L g v=0):remainderConditions F a L b (g v.1):=
 by
  let c:=g.comp (LinearMap.fst K U (ut0 K s J T H d b));let e:=u8J (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b);have h:=uAsc F a L c e v s J T H d b l o i n m k (uAkp v);exact uAhl F a L c e b (ugH s J T H) v h f
lemma uAP6 (F:(Fibre K)[X])(a L:Fibre K)(g:U →ₗ[K] (Fibre K)[X])(v:U × ut0 K s J T H d b)(o:H<= T)(r:d<= J)(h:L≠0)(m: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)(q:Bounds a 0 5 0)(p:Bounds L 0 d H)(n: ∀ j,Bounds ((g v.1).coeff j) (s+2*j) J T)(k:urh F a L g v=0)(t:g v.1=0):v.2=0:=by
 funext i c;let f:=g.comp (LinearMap.fst K U (ut0 K s J T H d b));let e:=u8J (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b);have l:=uAsc F a L f e v s J T H d b o r m q p n (uAkp v);have x:=uBQc F a L h f e b (ugH s J T H) v l k t i.val i.isLt
 have w:comb3 (ugN s J T H d i) (v.2 i)=0:=by
  simpa only[e,u8J,dite_eq_left i.isLt,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.snd_apply] using x
 have eq:=congrArg (extr3 (ugN s J T H d i)) w;rw[uAeJ,map_zero] at eq;exact congrFun eq c
end ProximityPrize.SubmissionBinaryLower.ug8
namespace ProximityPrize.SubmissionBinaryLower.umH
open Polynomial ubi ubw ucK uck uf8
open ucz udC ueF ug8 ukd
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K] [CharP K 2]
lemma uAW9 {w W s q T:ℕ}(d:1< w)(x:K)(y:K[X])(f:y.natDegree<= q)(u:Global K w W s q T)(j:ℕ):
  Bounds ((localSource x y u).coeff j) (s+2*j) (W/(w-1)) T:=by
 have h:=ukd.sum (J:=W/(w-1)) (T:=T) x y q f (by omega:0< w) (decode (width q T) u)
 have g (e:KerDIdx w W s) (hn:decode (width q T) u e≠0):
   (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<= T:=by
  have b:=u0F (fun e:KerDIdx w W s=> q*grade e.1) T u e hn
  change (decode (width q T) u e).natDegree+q*grade e.1<= T at b;have a:2*e.1.2.2.1+e.1.2.1<= grade e.1:=by unfold grade;omega
  have:=Nat.mul_le_mul_left q a;omega
 have i (e:KerDIdx w W s) (_:decode (width q T) u e≠0):2*e.1.2.2.1+e.1.2.1<= W/(w-1):=by
  have c:=unw.u7P w W s d e;unfold grade at c;omega
 exact (h g i j).mono (by omega) le_rfl le_rfl
end ProximityPrize.SubmissionBinaryLower.umH
namespace ProximityPrize.SubmissionBinaryLower.udR
open Polynomial ubi ubw uck uf8
open ucK ueF ug8 ucF
open udC
open scoped BigOperators
variable {K:Type} [Field K] [CharP K 2]
lemma uAlw {a:K[X][X]}(g:a≠0)(f:(line a a.derivative).IsPrimitive)
  {w W s q T J:ℕ}(i:1< w)(x:K)(y:K[X])(k:y.natDegree<= q)(u:GradedSlots w W s q T J a.natDegree (seedDegree a)-> K)(j:ℕ):
  Bounds ((localSource x y (gradedNative a w W s q T J u)).coeff j) (s+2*j) (J+s) T:=by
 let v:=gradedNative a w W s q T J u;have b:0< w:=by omega
 have h:=ukd.sum (J:=J+s) (T:=T) x y q k b (decode (width q T) v)
 have l (e:KerDIdx w W s) (hn:decode (width q T) v e≠0):
   (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)<= T:=by
  have c:=u0F (fun e:KerDIdx w W s=> q*uck.grade e.1) T v e hn
  change (decode (width q T) v e).natDegree+q*uck.grade e.1<= T at c;have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1);unfold uck.grade at c;omega
 have m (e:KerDIdx w W s) (hn:decode (width q T) v e≠0):
   2*e.1.2.2.1+e.1.2.1<= J+s:=by
  have d:coord (gradedSource a w W s q T J u) e=decode (width q T) v e:=by
   rw[<-u8S g f w W s q T J i u];change coord (∑ e',cC (decode (width q T) v e')*ucS e'.1) e=_;exact coord_sum b _ _
  by_contra! he
  apply hn;rw[<-d];unfold coord;rw[uAzc a w W s q T J b u _ _ he,coeff_zero]
 exact (h l m j).mono (by omega) le_rfl le_rfl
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
def Paid (p:U):Prop:=∀ j,WtLE 1 0 0 j (p.coeff j)
lemma Paid.add {p q:U}(a:Paid p)(b:Paid q):Paid (p+q):=by intro j u v l h;rw[coeff_add,c3_add] at h;by_cases z:c3 (p.coeff j) u v l=0;{rw[z,zero_add] at h;exact b j u v l h};exact a j u v l z
lemma Paid.mul {p q:U}(a:Paid p)(b:Paid q):Paid (p*q):=by
 intro j u v l h;rw[coeff_mul,c3_sum] at h
 by_contra ht
 apply h;apply Finset.sum_eq_zero;intro r hr;have c:=Finset.HasAntidiagonal.mem_antidiagonal.mp hr
 by_contra hn
 exact ht (((a r.1).mul (b r.2) u v l hn).trans c.le)
lemma paidC (a:A):Paid (locC a):=by intro j u v l h;by_cases b:u=0;{simp[b]};exfalso;apply h;by_cases c:j=0<;>by_cases d:v=0<;>simp[locC,c3,coeff_C,c,d,b]
lemma paidW:Paid (locW:U):=by intro j u v l h;by_cases a:u=0;{simp[a]};exfalso;apply h;by_cases b:j=0<;>by_cases c:1=v<;>simp[locW,c3,coeff_C,coeff_X,coeff_one,b,c,a]
lemma paidX:Paid (X:U):=by intro j u v l h;by_cases a:u=0;{simp[a]};exfalso;apply h;by_cases b:1=j<;>by_cases c:v=0<;>simp[c3,coeff_one,coeff_X,b,c,a]
lemma paidXR:Paid (X*locR:U):=by
 intro j u v l h
 have c:(X*locR:U).coeff j=if j=1 then C X else 0:=by
  rw[mul_comm];exact coeff_C_mul_X _ _
 rw[c] at h;split_ifs at h with hj
 .by_cases b:v=0
  .by_cases a:1=u
   .simp[hj,<-a]
   simp[c3,coeff_C,coeff_X,b,a] at h
  simp[c3,coeff_C,b] at h
 simp[c3] at h
lemma Paid.pow {p:U}(a:Paid p)(n:ℕ):Paid (p^n):=by
 induction n with
 | zero=> simpa [locC] using paidC (1:A)
 | succ n ih=> rw[pow_succ];exact ih.mul a
lemma paid_poly {R:Type*} [CommRing R](f:R →+* U)(x:U)(h: ∀u,Paid (f u))(b:Paid x)(g:R[X]):
  Paid (eval₂RingHom f x g):=by
 induction g using Polynomial.induction_on with
 | C a=> simpa using h a
 | add p q hp hq=> rw[map_add];exact hp.add hq
 | monomial n a _=>
  rw[map_mul,map_pow];simpa using (h a).mul (b.pow (n+1))
def bi (x:K)(y:A):BiPoly A →+* U:=
 eval₂RingHom (eval₂RingHom ((C.comp C).comp C) (locC (C x)+X)) (locC y+locW+X*locR)
def contact (x:K)(y:A):ContactPoly A →+* U:=
 eval₂RingHom (bi x y) locR
lemma paid_bi (x:K)(y:A)(p:BiPoly A):Paid (bi x y p):=by unfold bi;apply paid_poly;{intro u;apply paid_poly;{intro v;exact paidC v};exact (paidC (C x)).add paidX};exact ((paidC y).add paidW).add paidXR
lemma uCee (x:K)(y:A)(F:ContactPoly A)(f:F.natDegree=1)(a:evalXAt (F.coeff 1) x=0):
  Paid (contact x y F):=by
 have b:C (X-C (C x))∣F.coeff 1:=by
  rw[C_dvd_iff_dvd_coeff];intro k;apply Polynomial.dvd_iff_isRoot.mpr;have e:=congrArg (fun p:Polynomial A=> p.coeff k) a
  simpa [evalXAt,coeff_map,IsRoot.def] using e
 obtain ⟨p,hp⟩:=b
 have c:bi x y (C (X-C (C x)))=X:=by
  simp[bi,locC]
 have d:contact x y F=bi x y (F.coeff 0)+bi x y p*(X*locR):=by
  unfold contact;rw[coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range' _ (show F.natDegree<2 by omega)]
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one];rw[hp,map_mul,c];ring
 rw[d];exact (paid_bi _ _ _).add ((paid_bi _ _ _).mul paidXR)
lemma uCBw (x:K)(y:A)(e:ℕ×ℕ×ℕ×ℕ):
  expand (Fibre K) 2 (udF (C x) y e)=contact x y (ucS e):=by
 have c:contact x y cX=locC (C x)+X:=by simp[contact,bi,cX]
 have d:contact x y cY=locC y+locW+X*locR:=by simp[contact,bi,cY]
 have b:contact x y cR=locR:=by simp[contact,cR]
 have a:(2:U)=0:=CharP.cast_eq_zero _ 2
 have h1:contact x y (cY+cX*cR)=locC y+locC (C x)*locR+locW:=by
  rw[map_add,map_mul,d,c,b,add_mul]
  calc
   _=locC y+locC (C x)*locR+locW+2*(X*locR):=by ring
   _=_:=by rw[a,zero_mul,add_zero]
 have h2:contact x y (cX^2)=locC (C x^2)+X^2:=by
  rw[map_pow,c,add_sq,a,zero_mul,zero_mul,add_zero]
  simp[locC]
 have h3:contact x y (cY^2)=locC (y^2)+(locW^2+X^2*locR^2):=by
  rw[map_pow,d,add_sq,a,zero_mul,zero_mul,add_zero,add_sq,a,
   zero_mul,zero_mul,add_zero,mul_pow,add_assoc]
  simp[locC]
 unfold ucS udF
 conv_rhs=> rw[map_mul,map_mul,map_mul,map_pow,b,map_pow,h1,map_pow,h2,map_pow,h3]
 simp only[localU,locT,locR,locW,locC,map_add,map_mul,map_pow,expand_C,expand_X]
lemma expanded {w WF:ℕ}(x:K)(y:A)(a:KerDIdx w WF 1-> A):
  expand (Fibre K) 2 (localized x y a)=contact x y (∑ e,cC (a e)*ucS e.1):=by unfold localized;rw[map_sum,map_sum];apply Finset.sum_congr rfl;intro e _;rw[map_mul,map_mul,uCBw];simp[locC,cC,contact,bi]
lemma uAHz {w WF q H:ℕ}(k:0< w)(x:K)(y:A)(l:y.natDegree<= q)(a:KerDIdx w WF 1→A)(F:ContactPoly A)(b:F=∑ e,cC (a e)*ucS e.1)(height:mixed q F<= H)(d:∀i,(F.coeff i).natDegree<=5)(f:F.natDegree=1)(g:evalXAt (F.coeff 1) x=0)(j:ℕ):
  Bounds ((localized x y a).coeff (j+1)) (2*(j+1)) 5 H:=by have h:=uAHy k x y l a F b height d j;refine ⟨?_,h.ordinate,h.seed⟩;have c:=uCee x y F f g (2*(j+1));rw[b,<-expanded,coeff_expand_mul' (by decide:0<2)] at c;exact c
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
abbrev ud7 (B:Type*)(s JB T H:ℕ)(depth a:B->ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(ugN s JB T H (a i) j.val)
abbrev ud2 (B:Type*)(s JB T H:ℕ)(depth:B->ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(ugH s JB T H j.val)
lemma uCPN {w W WF s q T H J JB:ℕ}(hw:1< w)(hs:1<= s)(hH:H<= T)(aC:W/(w-1)<= JB\/J+s<= JB)(x:I-> K)(y:I-> K[X])(hy:∀ i,(y i).natDegree<= q)(k f:I->ℕ)(n:R-> I)(m:B-> I)(ac ab:R->ℕ)(aa:B->ℕ)(c:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(am:F=∑ e,cC (c e)*ucS e.1)(height:mixed q F<= H)(al:Irreducible F)(ah:F.natDegree=1)(ao:contactDeriv F=0)(aw:Irreducible (liftCRat F))(d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(aA:∀ j,(F.coeff j).natDegree<=5)(aD:∀ i,twOrdGE (localized (x i) (y i) c) (k i))(ar:∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) c) a b≠0)(a L:B-> Fibre K)(db:B->ℕ)(hd:∀ i,db i<= JB)(aB:∀ i,L i≠0)(ha:∀ i,Bounds (a i) 0 5 0)(hL:∀ i,Bounds (L i) 0 (db i) H)(ay:∀j,evalXAt (F.coeff 1) (x (m j))=0)(au:(∑ i,Fintype.card (Seeds (f i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (ab r) s (ac r) J (T+s*H)))+
    Fintype.card (ud2 B s JB T H aa)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (f i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H aa db)) :
  ∃ (u:Global K w W s q T)(v:Aux K f k s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) c*multiplier (decode (localWidth q (T-H)) (v i))) (f i)) /\
   (∀ r:R,∀ l< ac r,∀ j,2*ab r+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (n r)) (y (n r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (m r)) (y (m r)) c) (a r) (L r) (aa r)
    (localSource (x (m r)) (y (m r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)-> K;let V:=Aux K f k s 1 q T H;let C:=ud7 B s JB T H aa db-> K;let bx:=x ∘ m;let ad:=y ∘ m;let bf (r:B):=localized (bx r) (ad r) c
 let ax : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let af:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let aq:=(primary f k x y c).comp
  (ax.comp (LinearMap.fst K (U×V) C))
 let aj : ((U×V)×C)→ₗ[K]((r:R)-> ubo.Tests (ab r) s (ac r) J (T+s*H)-> K) :=
  LinearMap.pi (fun i =>
   (ubo.equations F (x (n i)) (y (n i)) (ab i) (ac i) J (T+s*H)).comp af)
 let ae (i:B) : C→ₗ[K] ut0 K s JB T H (db i) (aa i) :=
  LinearMap.pi fun j=>LinearMap.pi fun t=>LinearMap.proj ⟨i,j,t⟩
 let ak (i:B) : ((U×V)×C)→ₗ[K] Eqs49 K s JB T H (aa i) :=
  (ug8.urh (bf i) (a i) (L i) (localSource (bx i) (ad i))).comp
   (af.prod ((ae i).comp (LinearMap.snd K (U×V) C)))
 let ag : ((U×V)×C)→ₗ[K](ud2 B s JB T H aa-> K) :=
  LinearMap.pi fun r=>(LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (ak r.1))
 let rows:=aq.prod (aj.prod ag)
 have bz (uvz:(U×V)×C) (h:ag uvz=0) (i:B):ak i uvz=0:=by
  funext j t;exact congrFun h ⟨i,j,t⟩
 let ap:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C);have ai:0< w:=by omega
 have an:=am ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  umH.Sharp.uAHz (by omega) _ _ (hy (m r)) c F am height aA ah (ay r) j
 have unique:∀ u,rows u=0 -> ap u=0 -> u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary f k x y c (gradedNative d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu;have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux f k x y c ai hs hH hy an aD ar
   (gradedNative d w W s q T J u,v) p uu
  have ez:ag ((u,v),z)=0:=congrArg (fun p=>p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩;let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (ad i);have e:af ((u,v),z)=0:=uu;have et:=bz ((u,v),z) ez i
   change ug8.urh (bf i) (a i) (L i) g
    (af ((u,v),z),ae i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero];exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.uAP6 (bf i) (a i) (L i) g (0,ae i z)
    hH (hd i) (aB i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K f s q T ×
    (((r:R)-> ubo.Tests (ab r) s (ac r) J (T+s*H)-> K)×(ud2 B s JB T H aa-> K)))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)-> K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only[Nat.add_assoc,Nat.cast_id] using au
 obtain ⟨co,inj⟩:=uAFj dn dp w W s q T J hw F al.ne_zero ah ao cap;obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAEv rows ap _ co inj unique sz;let o:=gradedNative d w W s q T J u;have hp:primary f k x y c (o,v)=0:=congrArg Prod.fst zero;have av:=uAFk dn dp w W s q T J hw F al aw ah ao u notBad;have az:=(u4c dn dp w W s q T J hw u).2.2.2.2;have r:=u8S dn dp w W s q T J hw u;refine ⟨o,v,r.symm ▸ av,r.symm ▸ az,?_,?_,?_⟩
 .exact uyy f k x y c ai hs hH hy an (o,v) hp
 .have er:aj ((u,v),z)=0:=congrArg (fun p=>p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.equations F (x (n i)) (y (n i)) (ab i) (ac i) J (T+s*H) o=0 :=
   congrFun er i
  exact ubo.tests_zero F (x (n i)) (y (n i)) (ab i) (ac i) J H ai
   (hy (n i)) height o eo l j hl lo hi
 .have eb:ag ((u,v),z)=0:=congrArg (fun p=>p.2.2) zero
  intro i;have e:=bz ((u,v),z) eb i;let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (ad i);change ug8.urh (bf i) (a i) (L i) g (o,ae i z)=0 at e
  have gr j:Bounds ((g o).coeff j) (s+2*j) JB T:=by
   rcases aC with h | h
   .exact (uAW9 hw (bx i) (ad i) (hy (m i)) o j).mono le_rfl h le_rfl
   .exact (uAlw dn dp hw (bx i) (ad i) (hy (m i)) u j).mono le_rfl h le_rfl
  exact ug8.uAS7 (bf i) (a i) (L i) g (o,ae i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
lemma uCPR {w W WF s q T H J JB:ℕ}(hw:1< w)(hs:1<= s)(hH:H<= T)(ae:W/(w-1)<= JB\/J+s<= JB)(x:I-> K)(y:I-> K[X])(hy:∀ i,(y i).natDegree<= q)(k c:I->ℕ)(g:R-> I)(f:B-> I)(n:R->ℕ)(m:B->ℕ)(h:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(af:F=∑ e,cC (h e)*ucS e.1)(height:mixed q F<= H)(ad:Irreducible F)(z:F.natDegree=1)(ag:contactDeriv F=0)(t:Irreducible (liftCRat F))(d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(ab:∀ j,(F.coeff j).natDegree<=5)(ah:∀ i,twOrdGE (localized (x i) (y i) h) (k i))(o:∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) h) a b≠0)(a L:B-> Fibre K)(db:B->ℕ)(hd:∀ i,db i<= JB)(ac:∀ i,L i≠0)(ha:∀ i,Bounds (a i) 0 5 0)(hL:∀ i,Bounds (L i) 0 (db i) H)(aa:∀j,evalXAt (F.coeff 1) (x (f j))=0)(p:(∑ i,Fintype.card (Seeds (c i) s q T))+
    (∑ r,Fintype.card (ubo.Tests (c (g r)) s (n r) J (T+s*H)))+
    Fintype.card (ud2 B s JB T H m)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (c i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 B s JB T H m db)) :
  ∃ (u:Global K w W s q T)(v:Aux K c k s 1 q T H),
   resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<= J /\
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) h*multiplier (decode (localWidth q (T-H)) (v i))) (c i)) /\
   (∀ r:R,∀ l< n r,∀ j,2*c (g r)+3*s<=2*l+j -> j<= J+4*s ->
    ((ubo.phi F (x (g r)) (y (g r)) u).coeff j).coeff (2*l)=0) /\
   (∀ r:B,remainderConditions (localized (x (f r)) (y (f r)) h) (a r) (L r) (m r)
    (localSource (x (f r)) (y (f r)) u)) :=
 uCPN hw hs hH ae x y hy k c g f n
  (fun r=>c (g r)) m h F af height ad z ag t d dn dp
  cap ab ah o a L db hd ac ha hL aa p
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
private lemma uATn (n:ℕ)(h:n<=5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0;change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b;rw[<-map_pow,coeff_C_zero] at b;exact b.mono (by simp) (by simpa using h) (by simp)
lemma uti {w W WF s q T H J JB:ℕ}(p:1< w)(hs:1<= s)(hH:H<= T)(ar:W/(w-1)<= JB\/J+s<= JB)(x:I↪K)(y:I-> K[X])(c:R-> I)(ex:E-> I)(n:Finset I)(depth:ℕ)(k m b:I->ℕ)(h:R->ℕ)(g l:E->ℕ)(ai: ∀ i∈n,∃ r,c r=i/\h r=depth)(ao: ∀ i,b i≠0 ->
   (∃ r:R,c r=i/\h r=b i)\/(∃ r:E,ex r=i/\g r=b i))(f:KerDIdx w WF 1-> K[X])(F:ContactPoly (Polynomial K))(t:F=∑ e,cC (f e)*ucS e.1)(height:mixed q F<= H)(ab:Irreducible F)(o:F.natDegree=1)(aa:contactDeriv F=0)(ae:wdeg w F<= WF)(au:w-1<= WF)(af:(F.coeff 1).natDegree=4)(ac: ∀ i,twOrdGE (localized (x i) (y i) f) (k i))(al: ∀ j,(F.coeff j).natDegree<=5)(aj:Irreducible (liftCRat F))(ad: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) f) a b≠0)(hy: ∀ i,(y i).natDegree<= q)(d:K[X][X])(dn:d≠0)(dp:(line d d.derivative).IsPrimitive)(cap:(changedOrdinate (shearRatio d) F).natDegree=4)(an: ∀ r,k (c r)=2)(ap: ∀ r,evalXAt (F.coeff 1) (x (c r))≠0)(L:E-> Fibre K)(db:E->ℕ)(hd: ∀ i,db i<= JB)(am: ∀ i,L i≠0)(aq: ∀ i,l i<=5)(hL: ∀ i,Bounds (L i) 0 (db i) H)(ah: ∀ r,(localized (x (ex r)) (y (ex r)) f).coeff 0=
   (X:Fibre K)^(l r)*L r)(ak: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)(ag:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r:R,Fintype.card (ubo.Tests (m (c r)) s (h r) J (T+s*H)))+
    Fintype.card (ud2 E s JB T H g)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ud7 E s JB T H g db)):
  ∃ (Q':BiPoly (Polynomial K))(excluded:Finset K),Q'≠0/\Q'.natDegree<= J+4*s /\
   excluded.card<= Fintype.card R*H /\
   (∀ j a,((Q'.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q' w+2*depth*n.card<= W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=
    lineOrd Q' (x i) (y i)+(if i∈n then 2*depth else 0)) /\
   ∀ z∉excluded,∀ (P:K[X])(fits:Finset I),P.natDegree<= w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈fits then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=uCPR p hs hH ar x y hy k m c ex h g
  f F t height ab o aa aj d dn dp cap al ac ad (fun i=> (X:Fibre K)^l i) L db hd am
  (fun i=> uATn (l i) (aq i)) hL ak ag
 have gs:=(unI ((by decide:0<1).trans p) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<= J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J o gs cap.le capG
 exact urR p hs x y c ex n depth k m b h g l ai ao
  f F t height ab o aa ae au af ac an ap u v proper bound primary rtests L ah etests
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
lemma tail_debt_uti (c:Cfg)(g:c.excStep = 2)(j : 2 <= c.J + c.s)(n T H:ℕ)(m:H <= T) :
    (Fintype.card (ud2 (Fin n) c.s (c.J + c.s) T H (fun _=>c.e)) : ℤ) -
     Fintype.card (ud7 (Fin n) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)) <=
     n * (2 * c.ufrV * ((T:ℤ) + 1) + c.uf7V * H):=by
  have f :
      (∑ i:Fin c.e,(((ugH c.s (c.J + c.s) T H i.val).card:ℤ) - (ugN c.s (c.J + c.s) T H 2 i.val).card)) <=
      2 * c.ufrV * ((T:ℤ) + 1) + c.uf7V * H:=by
    have h : (∑ i ∈ Finset.range c.e,((c.s:ℤ) + 2 * i + 1) * (2 * ((T:ℤ) + i * H + 1) + ((c.J:ℤ) + c.s + 5 * (i:ℤ) + 1) * H)) =
        2 * c.ufrV * ((T:ℤ) + 1) + c.uf7V * H:=by
      have d : (∑ i ∈ Finset.range c.e,((c.s:ℤ) + 2 * i + 1) * (2 * ((T:ℤ) + i * H + 1) + ((c.J:ℤ) + c.s + 5 * (i:ℤ) + 1) * H)) =
          (2 * ((T:ℤ) + 1)) * (∑ i ∈ Finset.range c.e,((c.s:ℤ) + 2 * i + 1)) +
          (H:ℤ) * (∑ i ∈ Finset.range c.e,((c.s:ℤ) + 2 * i + 1) * (2 * (i:ℤ) + ((c.J:ℤ) + c.s) + 5 * i + 1)):=by
        rw[Finset.mul_sum,Finset.mul_sum,<- Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _;ring
      have a:=sum_ufr c;have b:=sum_uf7 c;rw[g] at a b
      push_cast at a b;rw[d,a,b];ring
    rw[<- h,<- Fin.sum_univ_eq_sum_range];apply Finset.sum_le_sum;intro i _
    unfold ugH ugN;rw[card_box,card_box]
    have h1:H <= T + i.val * H:=m.trans (Nat.le_add_right ..);have h2 : 2 <= c.J + c.s + 5 * i.val:=j.trans (Nat.le_add_right ..)
    push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
    have o : 0 <= ((c.s:ℤ) + 3 * (i:ℕ) + 1) * (2 * (H:ℤ)):=by positivity
    nlinarith only[o]
  have l : (Fintype.card (ud2 (Fin n) c.s (c.J + c.s) T H (fun _=>c.e)) : ℤ) =
      (n:ℤ) * (∑ i:Fin c.e,((ugH c.s (c.J + c.s) T H i.val).card:ℤ)):=by
    simp only[ud2,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
  have k : (Fintype.card (ud7 (Fin n) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)) : ℤ) =
      (n:ℤ) * (∑ i:Fin c.e,((ugN c.s (c.J + c.s) T H 2 i.val).card:ℤ)):=by
    simp only[ud7,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
  rw[l,k,<- mul_sub,<- Finset.sum_sub_distrib];exact mul_le_mul_of_nonneg_left f (Nat.cast_nonneg n)
lemma ugZ {c:Cfg}(a:Cert c)(aa:c.isTight = false)(ad:c.excStep = 2)
    {u₀ u₁:I -> K} {q:ℕ}(w:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(o:ResidualWindow f)(t : ∀ i,f.k i <= 3)(v:f.WF <= 5671510)(_n3 : (three f).card <= 96471)(d:K[X][X])(g:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(ab : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(ag : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(af:c.udx q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (c.pBud1 * q + 2097152 * (42 * q)):=by
  classical
  have ok:=of_decide_eq_true a.hok
  have ah : 1 <= c.s:=by omega
  have p : 2 <= c.J + c.s:=by omega
  let H:=mixed q f.F;let h:=seedDegree d;let T:=c.aux1 * q
  obtain ⟨hT,hbud⟩:=setup_budget a w f o t v d g af
  simp only[aa,Bool.false_eq_true,↓reduceIte,sub_zero] at hbud
  have rr:=rr_tests a T H
  have n:=(tail_debt_uti c ad p (excTwo f).card T H hT).trans_eq (by rw[ud4])
  have y :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (regular f).card * Fintype.card (ubo.Tests (c.b + c.r) c.s c.r c.J (T + c.s * H)) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;push_cast;rw[rr];dsimp only[T,H,h] at hbud n ⊢;push_cast at hbud n ⊢;linarith only[hbud,n]
  obtain ⟨r,rmem,ronto⟩:=uex (regular f)
  obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
  choose L Ln Lb Lf using fun i=>exc_tail c f le_rfl (e i) (emem i)
  have l (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have x :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (∑ j,Fintype.card (ubo.Tests (c.primaryDepth f (r j)) c.s c.r c.J (T + c.s * H))) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - wdeg wY f.F) (c.s - 1) q (T - mixed q f.F) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)):=by
    have tc:=ugx (fun j=>c.primaryDepth f (r j)) c.s c.r c.J (T + c.s * H) (fun j=>(l j).2.2.1)
    have gc:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s - 1) q (T - H) (c.J - 4) d.natDegree h
    rw[tc,gc];exact y
  have ac (i:I) (hi' : i ∈ regular f) : ∃ j,r j = i /\ c.r = c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
  have ae (i:I) (non:c.missDepth f i ≠ 0) :
      (∃ j,r j = i /\ c.r = c.missDepth f i) \/ (∃ j,e j = i /\ c.e = c.missDepth f i):=by
    by_cases hr:i ∈ regular f
    . obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
    by_cases m:i ∈ excTwo f
    . obtain ⟨j,hj⟩:=eonto i m;exact Or.inr ⟨j,hj,(exc_site c f i m).2.2.symm⟩
    . simp[Cfg.missDepth,hr,m] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d g).1
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uti
    (J:=c.J) (JB:=c.J + c.s) (by decide : 1 < wY) ah hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (c.primaryDepth f) (c.missDepth f)
    (fun _=>c.r) (fun _=>c.e) (fun _=>3) ac ae f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d g.1 g.2.1 cd (fun j=>(l j).1) (fun j=>(l j).2.1)
    L (fun _=>2) (fun _=>p) Ln (fun _=>by decide) Lb Lf (fun j=>(exc_site c f (e j) (emem j)).2.1) x
  exact finish_ugZ a w f o t v S P Az ab ag Q E proper qcap ec sc wt ordQ capQ
private lemma ugZ78WithGap {c:Cfg}(a:Cert c)(ad:c.isTight = false)(ah:c.excStep = 2)
    {u₀ u₁:I -> K} {q:ℕ}(y:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(o:ResidualWindow f)(w : ∀ i,f.k i <= 3)(x:f.WF <= 5671510)(_n3 : (three f).card <= 96471)(d:K[X][X])(g:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(ae : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(al : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(W D l:ℕ)(p:CapWitness)(aj:uhe.allowance c.b c.pDeg W D q (c.pSeed1 * q) (l * q) p = true)(ac : 2 * ((c.b:ℤ) * 1476660 + c.t * (count f.k 3:ℤ) + c.e * (exceptionalCount f:ℤ)) - 1 +
      c.s * ((f.WF:ℤ) - 1048574) <= W)(ag : (2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * ((f.WF:ℤ) - 5242874 +
      4 * (count f.k 0:ℤ) + 2 * (count f.k 1:ℤ) - 2 * (count f.k 3:ℤ) - 235680) <= (D:ℤ) + 1) ∨
      (2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * 83300 <= (D:ℤ) + 1))(ak:c.udx q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (l * q + 2097152 * (42 * q)):=by
  classical
  have ok:=of_decide_eq_true a.hok
  have am : 1 <= c.s:=by omega
  have v : 2 <= c.J + c.s:=by omega
  let H:=mixed q f.F;let h:=seedDegree d;let T:=c.aux1 * q
  obtain ⟨hT,hbud⟩:=setup_budget a y f o w x d g ak
  simp only[ad,Bool.false_eq_true,↓reduceIte,sub_zero] at hbud
  have rr:=rr_tests a T H
  have n:=(tail_debt_uti c ah v (excTwo f).card T H hT).trans_eq (by rw[ud4])
  have ab :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (regular f).card * Fintype.card (ubo.Tests (c.b + c.r) c.s c.r c.J (T + c.s * H)) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - f.WF) (c.s - 1) q (T - H) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)):=by
    apply Int.ofNat_lt.mp;push_cast;rw[rr];dsimp only[T,H,h] at hbud n ⊢;push_cast at hbud n ⊢;linarith only[hbud,n]
  obtain ⟨r,rmem,ronto⟩:=uex (regular f)
  obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
  choose L Ln Lb Lf using fun i=>exc_tail c f le_rfl (e i) (emem i)
  have m (j:Fin (regular f).card):=ueH c f (r j) (rmem j)
  have aa :
      (∑ i,Fintype.card (Seeds (c.primaryDepth f i) c.s q T)) +
       (∑ j,Fintype.card (ubo.Tests (c.primaryDepth f (r j)) c.s c.r c.J (T + c.s * H))) +
       Fintype.card (ud2 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e)) +
       Fintype.card (GradedSlots wY (c.weight f - wdeg wY f.F) (c.s - 1) q (T - mixed q f.F) (c.J - 4) d.natDegree h) <
      Fintype.card (GradedSlots wY (c.weight f) c.s q T c.J d.natDegree h) +
       (∑ i,Fintype.card (Seeds (c.primaryDepth f i - f.k i) (c.s - 1) q (T - H))) +
       Fintype.card (ud7 (Fin (excTwo f).card) c.s (c.J + c.s) T H (fun _=>c.e) (fun _=>2)):=by
    have tc:=ugx (fun j=>c.primaryDepth f (r j)) c.s c.r c.J (T + c.s * H) (fun j=>(m j).2.2.1)
    have gc:=ugk (congrArg (c.weight f - ·) f.fw) wY (c.s - 1) q (T - H) (c.J - 4) d.natDegree h
    rw[tc,gc];exact ab
  have af (i:I) (hi' : i ∈ regular f) : ∃ j,r j = i /\ c.r = c.r:=by
    obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
  have ai (i:I) (non:c.missDepth f i ≠ 0) :
      (∃ j,r j = i /\ c.r = c.missDepth f i) \/ (∃ j,e j = i /\ c.e = c.missDepth f i):=by
    by_cases hr:i ∈ regular f
    . obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH c f i hr).2.2.2.symm⟩
    by_cases he:i ∈ excTwo f
    . obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site c f i he).2.2.symm⟩
    . simp[Cfg.missDepth,hr,he] at non
  have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d g).1
  obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uti
    (J:=c.J) (JB:=c.J + c.s) (by decide : 1 < wY) am hT (Or.inr le_rfl)
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) c.r f.k (c.primaryDepth f) (c.missDepth f)
    (fun _=>c.r) (fun _=>c.e) (fun _=>3) af ai f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
    d g.1 g.2.1 cd (fun j=>(m j).1) (fun j=>(m j).2.1)
    L (fun _=>2) (fun _=>v) Ln (fun _=>by decide) Lb Lf (fun j=>(exc_site c f (e j) (emem j)).2.1) aa
  exact finish78WithGap a y f o w x S P Az ae al W D l p aj ac ag Q E proper qcap ec sc wt ordQ capQ

lemma ugZ78 {c:Cfg}(p:Cert c)(j:c.isTight = false)(o:c.excStep = 2)
    {u₀ u₁:I -> K} {q:ℕ}(hq:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(m:ResidualWindow f)(r : ∀ i,f.k i <= 3)(hi:f.WF <= 5671510)(_n3 : (three f).card <= 96471)(d:K[X][X])(y:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(l : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(x : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(W D a:ℕ)(g:CapWitness)(v:uhe.allowance c.b c.pDeg W D q (c.pSeed1 * q) (a * q) g = true)(h : 2 * ((c.b:ℤ) * 1476660 + c.t * (count f.k 3:ℤ) + c.e * (exceptionalCount f:ℤ)) - 1 +
      c.s * ((f.WF:ℤ) - 1048574) <= W)(n : 2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * ((f.WF:ℤ) - 5242874 +
      4 * ((count f.k 0:ℤ) + count f.k 1) - 2 * (count f.k 3:ℤ) - 235680) <= (D:ℤ) + 1)(w:c.udx q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (a * q + 2097152 * (42 * q)) :=
  ugZ78WithGap p j o hq f m r hi _n3 d y S P Az l x W D a g v h (.inl (sharpGapOfCoarse78 c f D n)) w


lemma ugZ78P {c:Cfg}(p:Cert c)(j:c.isTight = false)(o:c.excStep = 2)
    {u₀ u₁:I -> K} {q:ℕ}(hq:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(m:ResidualWindow f)(r : ∀ i,f.k i <= 3)(hi:f.WF <= 5671510)(_n3 : (three f).card <= 96471)(d:K[X][X])(y:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(l : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(x : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(W D a:ℕ)(g:CapWitness)(v:uhe.allowance c.b c.pDeg W D q (c.pSeed1 * q) (a * q) g = true)(h : 2 * ((c.b:ℤ) * 1476660 + c.t * (count f.k 3:ℤ) + c.e * (exceptionalCount f:ℤ)) - 1 +
      c.s * ((f.WF:ℤ) - 1048574) <= W)(n : 2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * ((f.WF:ℤ) - 5242874 +
      4 * (count f.k 0:ℤ) + 2 * (count f.k 1:ℤ) - 2 * (count f.k 3:ℤ) - 235680) <= (D:ℤ) + 1)(w:c.udx q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (a * q + 2097152 * (42 * q)) :=
  ugZ78WithGap p j o hq f m r hi _n3 d y S P Az l x W D a g v h (.inl n) w


lemma ugZ78G {c:Cfg}(p:Cert c)(j:c.isTight = false)(o:c.excStep = 2)
    {u₀ u₁:I -> K} {q:ℕ}(hq:q = 1 \/ q = 2)(f:Model u₀ u₁ q)(m:ResidualWindow f)(r : ∀ i,f.k i <= 3)(hi:f.WF <= 5671510)(_n3 : (three f).card <= 96471)(d:K[X][X])(y:IsReduced ((f.F.coeff 1).coeff 4) d)(S:Finset K)(P:K -> K[X])(Az:K -> Finset I)(l : ∀ z ∈ S,Nonempty (NativeAt f z (P z) (Az z)))(x : ∀ z ∈ S,G_val f.WF f.k (Az z) < 83301)(W D a:ℕ)(g:CapWitness)(v:uhe.allowance c.b c.pDeg W D q (c.pSeed1 * q) (a * q) g = true)(h : 2 * ((c.b:ℤ) * 1476660 + c.t * (count f.k 3:ℤ) + c.e * (exceptionalCount f:ℤ)) - 1 +
      c.s * ((f.WF:ℤ) - 1048574) <= W)(n : 2 * (c.e:ℤ) * (exceptionalCount f:ℤ) + c.s * 83300 <= (D:ℤ) + 1)(w:c.udx q ((f.WF:ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (a * q + 2097152 * (42 * q)) :=
  ugZ78WithGap p j o hq f m r hi _n3 d y S P Az l x W D a g v h (.inr n) w

