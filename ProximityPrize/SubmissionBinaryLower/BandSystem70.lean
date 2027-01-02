import ProximityPrize.SubmissionBinaryLower.TailCapture49
import ProximityPrize.SubmissionBinaryLower.BandContact70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd Sc LA ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance tailOne:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance tailTwo:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance tailThree:CommRing (Nu K):=AddMonoidAlgebra.commRing
open ug8 ukL
variable {U:Type*} [AddCommGroup U] [Module K U]
lemma lso(F:(Nu K)[X])(a L:Nu K)
  (g:U→ₗ[K] (Nu K)[X])(Q:ℕ->U→ₗ[K] Nu K)(u:U)
  (e J T H d b:ℕ)(s:H<=T)(t:d<=J)
  (o: ∀ j,Pl (F.coeff (j+1)) (2*(j+1)) 5 H)
  (r:Pl a 0 5 0)(q:Pl L 0 d H)
  (p: ∀ j,j<b->Pl ((g u).coeff j) (e+2*j) J T)
  (n: ∀ i< b,Pl (Q i u) (e+2*i) (J+5*i-d) (T+i*H-H)):
  ∀ i< b,bY8 F a L g Q i u∈supp (ugH e J T H i):=by
 have c (i:ℕ)(k:i<=b)(j:ℕ)(hj:i+j<b):
   Pl ((lU F a g Q i u).coeff j) (e+2*(i+j)) (J+5*i) (T+i*H):=by
  induction i generalizing j with
  | zero=>simpa [lU] using p j (by omega)
  | succ i ih=>
   have f:=r.mul (ih (by omega) (j+1) (by omega))
   have h:=(o j).mul (n i (by omega))
   change Pl (((Polynomial.C a*(lU F a g Q i u)-F*Polynomial.C (Q i u)).divX).coeff j) _ _ _
   rw[coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C]
   apply(f.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)).sub
   apply h.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)
 intro i k
 apply(awo _ _ _ _).mpr
 have l:=c i k.le 0 (by omega)
 have m:=q.mul (n i k)
 change Pl (((lU F a g Q i u).coeff 0)-L*(Q i u)) _ _ _
 apply(l.mono (by omega) le_rfl le_rfl).sub
 exact m.mono (by omega) (by omega) (by omega)
variable {s J T H d b:ℕ}
lemma lvx(F:(Nu K)[X])(a L:Nu K)(g:U→ₗ[K] (Nu K)[X])
  (v:U×ut0 K s J T H d b)(l:H<=T)(o:d<=J)
  (h: ∀ j,Pl (F.coeff (j+1)) (2*(j+1)) 5 H)
  (n:Pl a 0 5 0)(m:Pl L 0 d H)
  (k: ∀ j,j<b->Pl ((g v.1).coeff j) (s+2*j) J T)
  (zero:urh F a L g v=0):ato F a L b (g v.1):=
 by
  let e:=g.comp (LinearMap.fst K U (ut0 K s J T H d b))
  let f:=u8J (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
  have c:=lso F a L e f v s J T H d b l o h n m k (fu5 v)
  exact ftv F a L e f b (ugH s J T H) v c zero
lemma restore{A:Type*} [CommRing A](F:A[X])(a L:A)(c:F.coeff 0=a*L)
    (n:ℕ)(G V:A[X])(h:ato F a L n G):
    ato F a L n (G+F*V):=by
  induction n generalizing G V with
  | zero=>exact True.intro
  | succ n ih=>
    obtain⟨q,hq,hs⟩:=h
    refine⟨q+a*V.coeff 0,?_,?_⟩
    · rw[coeff_add,mul_coeff_zero,c,hq]
      ring
    have b:Polynomial.C a*(G+F*V)-F*Polynomial.C (q+a*V.coeff 0)=
        Polynomial.C a*G-F*Polynomial.C q+(F*(Polynomial.C a*V.divX))*Polynomial.X:=by
      have e:=V.divX_mul_X_add
      rw[map_add,map_mul]
      linear_combination -F*Polynomial.C a*e
    have d (Q:A[X]):(Q*Polynomial.X).divX=Q:=by ext j;rw[coeff_divX,coeff_mul_X]
    rw[b,divX_add,d]
    exact ih _ _ hs
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd Sc LA ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Nu K):=AddMonoidAlgebra.commRing
open scoped Classical
open ucK ug8
def pad(J:ℕ):ℕ:=2*J+1
abbrev aod(m M s r J q T:ℕ):=
 {a:FC m s q T // aW8 M r J a.1.1}
def uo0(J s r:ℕ):ℕ:=if r<s then J else J+s
abbrev RV(K:Type*){I:Type*}(M r:I->ℕ)(J s q T:ℕ):=
 (i:I)->aod (pad J) (M i) s (r i) (uo0 J s (r i)) q T->K
abbrev AV(K:Type*){I:Type*}(M k r:I->ℕ)(J s q T H:ℕ):=
 (i:I)->aod (pad J-k i) (M i-k i) (s-1) (r i) (uo0 J s (r i)-5) q (T-H)->K
def bhW{m M s r J q T:ℕ}:
  (aod m M s r J q T->K)→ₗ[K] (FC m s q T->K):=
 LinearMap.pi fun a=>if h:aW8 M r J a.1.1 then LinearMap.proj ⟨a,h⟩ else 0
lemma fth{m M s r J q T:ℕ}(v:aod m M s r J q T->K)
  (i:IL m s)(b:decode (alw q T) (bhW v) i≠0):
  aW8 M r J i.1:=by
 by_contra a
 apply b
 have e:(fun j=>bhW v ⟨i,j⟩)=(0:Fin (alw q T i)->K):=by
  funext j
  simp[bhW,a]
 unfold decode
 rw[e,map_zero]
 rfl
lemma lXC{m M s r J q T:ℕ}(v:aod m M s r J q T->K)
  (z:∀i,decode (alw q T) (bhW v) i=0):v=0:=by
 funext a
 rcases a with ⟨⟨i,j⟩,h⟩
 have e:=congrArg (fun p:K[X]=>p.coeff j.val) (z i)
 simp only[cLk,coeff_zero] at e
 simpa [bhW,h] using e
variable {I:Type*}{w W WF J s q T H:ℕ}
variable (M k r:I->ℕ)(x:I->K)(y:I->K[X])(fc:KerDIdx w WF 1->K[X])
def injectAll:
  AV K M k r J s q T H→ₗ[K] ucz.Aux K (fun _=>pad J) k s 1 q T H:=
 LinearMap.pi fun i=>bhW.comp (LinearMap.proj i)
def b2E:
    (afD K w W s q T×AV K M k r J s q T H)→ₗ[K] RV K M r J s q T:=
  LinearMap.pi fun i=>LinearMap.pi fun a=>
   (LinearMap.proj a.1).comp ((LinearMap.proj i).comp
    ((primary (fun _=>pad J) k x y fc).comp
     ((LinearMap.fst K _ _).prod ((injectAll M k r).comp (LinearMap.snd K _ _)))))
def biW{m s q T:ℕ}:(FC m s q T->K)→ₗ[K] (Nu K)[X] where
 toFun v:=akf (decode (alw q T) v)
 map_add' a b:=by simp only[akf,dxF,locC,map_add,add_mul,Finset.sum_add_distrib]
 map_smul' a b:=by
  simp only[akf,ees,locC,map_mul,mul_assoc,<-Finset.mul_sum]
  rw[Algebra.smul_def];rfl
def residual(i:I):
  (afD K w W s q T×AV K M k r J s q T H)→ₗ[K] (Nu K)[X]:=
 (alc (x i) (y i)).comp (LinearMap.fst K _ _) -
  (LinearMap.mulLeft K (localized (x i) (y i) fc)).comp
   (biW.comp ((LinearMap.proj i).comp ((injectAll M k r).comp (LinearMap.snd K _ _))))
variable [CharP K 2]
lemma mkx(C:0<w)(z:1<=s)(l:5<=J)(A:H<=T)
    (m:∀i,M i<=pad J)
    (D:∀i,(y i).natDegree<=q)
    (f:∀e,fc e≠0->uck.grade e.1<=5)
    (t:mixed q (∑ e,cC (fc e)*ucS e.1)<=H)
    (u:afD K w W s q T×AV K M k r J s q T H)
    (g:∀e,decode (width q T) u.1 e≠0->uck.grade e.1<=J)
    (B:b2E M k r x y fc u=0)(i:I):
    twOrdGE (residual M k r x y fc i u) (M i) /\
    ∀ _:r i<s, ∀a,a<=uo0 J s (r i)->Pl ((residual M k r x y fc i u).coeff a) (r i+2*a) (uo0 J s (r i)) T:=by
  have d:J<=uo0 J s (r i):=by unfold uo0;split<;>omega
  have c:=liy (k:=k i) (r:=r i) C z (l.trans d) A (m i) (x i) (y i) (D i) fc
     (decode (width q T) u.1) (decode (alw q (T-H)) (bhW (u.2 i)))
     f (fun e p=>(g e p).trans d) (fun j h=>(fth _ _ h).2) t
     (u0F (fun e:KerDIdx w W s=>q*uck.grade e.1) T u.1)
     (u0F (fun e:IL (pad J-k i) (s-1)=>q*akE e.1)
      (T-H) (bhW (u.2 i)))
  have b:=(c (by
    intro j d n E
    have v:n<alw q T j:=by unfold alw;omega
    exact congrFun (congrFun B i) ⟨⟨j,n,v⟩,d⟩))
  exact⟨b.1,fun h a o=>b.2 a (by unfold pad;rw[uo0,if_pos h] at o ⊢;omega)⟩
