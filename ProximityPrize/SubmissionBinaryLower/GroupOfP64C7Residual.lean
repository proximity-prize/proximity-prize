import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Polynomial.Basic
import ProximityPrize.SubmissionBinaryLower.P64Charging
import ArkLib.Data.Polynomial.ResultantDegree
set_option Elab.async false
set_option linter.all false
section UnitP64C6Res
namespace ProximityPrize.SubmissionBinaryLower.ukL
open Polynomial
variable {S:Type*} [CommRing S]
def ato (F:S[X]) (d L:S):ℕ->S[X]->Prop
 | 0,_=> True
 | n+1,G=> ∃ q:S,G.coeff 0=L*q ∧
   ato F d L n ((C d*G-F*C q).divX)
lemma lpQ (F:S[X]) (d L:S) (f:F.coeff 0=d*L)
  (n:ℕ) (G:S[X]) (h:ato F d L n G):
  ∃ U V:S[X],C d^n*G=F*U+X^n*V:=by
 induction n generalizing G with
 | zero=> exact⟨0,G,by simp⟩
 | succ n ih=>
  obtain⟨q,g,a⟩:=h
  let B:=C d*G-F*C q
  have e:B.coeff 0=0:=by simp[B,f,g];ring
  have b:B=X*B.divX:=by
   simpa [e,mul_comm] using (B.divX_mul_X_add).symm
  obtain⟨U,V,c⟩:=ih B.divX a
  refine⟨C d^n*C q+X*U,V,?_⟩
  calc
   C d^(n+1)*G=C d^n*(F*C q+B):=by dsimp[B];rw[pow_succ];ring
   _=C d^n*(F*C q)+X*(C d^n*B.divX):=by linear_combination C d^n*b
   _=_:=by rw[c,pow_succ];ring
lemma iNw {T:Type*} [CommRing T] (a:S[X] →+* T) (π:T)
  (F G:S[X]) (d L:S) (e:F.coeff 0=d*L) (n:ℕ)
  (rows:ato F d L n G)
  (f:a F=0) (g:a X=π^2) (j:IsCoprime π (a (C d))):
  π^(2*n)∣a G:=by
 obtain⟨U,V,h⟩:=lpQ F d L e n G rows
 have c:=congrArg a h
 simp only[map_mul,map_pow,map_add,f,zero_mul,zero_add,g,←pow_mul] at c
 have b:IsCoprime (π^(2*n)) (a (C d)^n):=j.pow
 exact b.dvd_of_dvd_mul_left ⟨_,c⟩
end ProximityPrize.SubmissionBinaryLower.ukL
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ufW
open Polynomial Module
section agc
variable {F:Type*} [CommSemiring F]
noncomputable def c3 (f:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ):F:=
 ((f.coeff b).coeff a).coeff l
noncomputable def eLu (a b l:ℕ):Polynomial (Polynomial (Polynomial F)):=
 monomial b (monomial a (monomial l 1))
lemma ljW (a b l c d g:ℕ):
  c3 (eLu (F:=F) a b l) c d g=if a=c/\b=d/\l=g then 1 else 0:=by
 unfold c3 eLu
 rw[coeff_monomial,Finsupp.single_apply]
 by_cases f:b=d
 ·rw[if_pos f,coeff_monomial,Finsupp.single_apply]
  by_cases e:a=c
  ·rw[if_pos e,coeff_monomial,Finsupp.single_apply]
   by_cases h:l=g
   ·simp[e,f,h]
   ·simp[h]
  ·simp[e]
 ·simp[f]
lemma bQr (f g:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ):
  c3 (f+g) a b l=c3 f a b l+c3 g a b l:=by simp[c3]
lemma fnn (a b l:ℕ):c3 (0:Polynomial (Polynomial (Polynomial F))) a b l=0:=by
 simp[c3]
lemma u92 (c:F) (f:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ):
  c3 (c • f) a b l=c*c3 f a b l:=by simp[c3,Polynomial.coeff_smul]
lemma cxj {ι:Type*} (s:Finset ι) (f:ι->Polynomial (Polynomial (Polynomial F)))
  (a b l:ℕ):c3 (∑ i∈s,f i) a b l= ∑ i∈s,c3 (f i) a b l:=by
 simp[c3,finsetSum_coeff]
lemma i8b {f g:Polynomial (Polynomial (Polynomial F))} (h:∀ a b l,c3 f a b l=c3 g a b l):
  f=g:=by
 ext b a l
 exact h a b l
lemma f8A (f g:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ):
  c3 (f*g) a b l= ∑ bb∈Finset.HasAntidiagonal.antidiagonal b,
   ∑ aa∈Finset.HasAntidiagonal.antidiagonal a, ∑ ll∈Finset.HasAntidiagonal.antidiagonal l,c3 f aa.1 bb.1 ll.1*c3 g aa.2 bb.2 ll.2:=by
 simp only[c3,coeff_mul,finsetSum_coeff]
end agc
section Weight
variable {F:Type*} [CommSemiring F]
def ah1 (α β γ k:ℕ) (f:Polynomial (Polynomial (Polynomial F))):Prop:=
 ∀ a b l,c3 f a b l≠0 → α*a+β*b+γ*l≤k
lemma ah1.mul {α β γ k k':ℕ} {f g:Polynomial (Polynomial (Polynomial F))}
  (r:ah1 α β γ k f) (s:ah1 α β γ k' g):ah1 α β γ (k+k') (f*g):=by
 intro a b l j
 by_contra h
 apply j
 rw[f8A]
 refine Finset.sum_eq_zero fun n d=> Finset.sum_eq_zero fun m c=>
  Finset.sum_eq_zero fun q e=> ?_
 simp only[Finset.HasAntidiagonal.mem_antidiagonal] at d c e
 by_cases o:c3 f m.1 n.1 q.1=0
 ·rw[o,zero_mul]
 by_cases p:c3 g m.2 n.2 q.2=0
 ·rw[p,mul_zero]
 exfalso
 have t:=r _ _ _ o
 have u:=s _ _ _ p
 apply h
 rw[← d,← c,← e]
 nlinarith
lemma ah1.mono {α β γ k k':ℕ} {f:Polynomial (Polynomial (Polynomial F))}
  (c:ah1 α β γ k f) (d:k≤k'):ah1 α β γ k' f:=
 fun a b l h=> (c a b l h).trans d
end Weight
section Supp
variable {F:Type*} [Field F]
def supp (T:Finset (ℕ × ℕ × ℕ)):Submodule F (Polynomial (Polynomial (Polynomial F))) where
 carrier:={f | ∀ a b l,(a,b,l) ∉ T->c3 f a b l=0}
 add_mem' hf hg a b l h:=by rw[bQr,hf a b l h,hg a b l h,add_zero]
 zero_mem' a b l _:=fnn a b l
 smul_mem' c f hf a b l h:=by rw[u92,hf a b l h,mul_zero]
@[instance_reducible] noncomputable instance (T:Finset (ℕ × ℕ × ℕ)):
  AddCommGroup (supp (F:=F) T):=
 @Submodule.addCommGroup F (Polynomial (Polynomial (Polynomial F))) _ _ _ (supp T)
lemma iIp {T c:Finset (ℕ × ℕ × ℕ)} (h:T ⊆ c):supp (F:=F) T ≤ supp c:=
 fun _ d a b l f=> d a b l (fun e=> f (h e))
noncomputable def aHy (T:Finset (ℕ × ℕ × ℕ)):
  (T->F) →ₗ[F] Polynomial (Polynomial (Polynomial F)):=
 Fintype.linearCombination F (fun q:T=> eLu (F:=F) q.1.1 q.1.2.1 q.1.2.2)
noncomputable def a6r (T:Finset (ℕ × ℕ × ℕ)):
  Polynomial (Polynomial (Polynomial F)) →ₗ[F] (T->F) where
 toFun f q:=c3 f q.1.1 q.1.2.1 q.1.2.2
 map_add' f g:=by ext q;simp[bQr]
 map_smul' c f:=by ext q;simp[u92]
lemma dhE (T:Finset (ℕ × ℕ × ℕ)) (c:T->F) (a b l:ℕ):
  c3 (aHy T c) a b l=if h:(a,b,l)∈T then c ⟨(a,b,l),h⟩ else 0:=by
 rw[aHy,Fintype.linearCombination_apply,cxj]
 simp only[u92,ljW]
 split_ifs with h
 ·rw[Fintype.sum_eq_single ⟨(a,b,l),h⟩]
  ·simp
  ·intro q g
   have:¬(q.1.1=a/\q.1.2.1=b/\q.1.2.2=l):=by
    rintro⟨d,e,f⟩
    apply g
    ext<;>simp[d,e,f]
   simp[this]
 ·refine Finset.sum_eq_zero fun q _=> ?_
  have:¬(q.1.1=a/\q.1.2.1=b/\q.1.2.2=l):=by
   rintro⟨d,e,f⟩
   apply h
   have:q.1=(a,b,l):=by ext<;>simp[d,e,f]
   exact this ▸ q.2
  simp[this]
lemma u6f (T:Finset (ℕ × ℕ × ℕ)) (c:T->F):aHy T c∈supp T:=by
 intro a b l h
 rw[dhE,dif_neg h]
lemma fw7 {T:Finset (ℕ × ℕ × ℕ)} {f:Polynomial (Polynomial (Polynomial F))}
  (c:f∈supp T):aHy T (a6r T f)=f:=by
 refine i8b fun a b l=> ?_
 rw[dhE]
 split_ifs with h
 ·rfl
 ·exact(c a b l h).symm
lemma fqZ (T:Finset (ℕ × ℕ × ℕ)) (c:T->F):a6r T (aHy T c)=c:=by
 ext q
 change c3 (aHy T c) q.1.1 q.1.2.1 q.1.2.2=c q
 rw[dhE,dif_pos q.2]
lemma eiz (T:Finset (ℕ × ℕ × ℕ)):Function.Injective (aHy (F:=F) T):=
 Function.LeftInverse.injective (fqZ T)
lemma hPy (T:Finset (ℕ × ℕ × ℕ)):LinearMap.range (aHy (F:=F) T)=supp T:=by
 ext f
 constructor
 ·rintro⟨c,rfl⟩
  exact u6f T c
 ·intro a
  exact⟨_,fw7 a⟩
lemma frc (T:Finset (ℕ × ℕ × ℕ)):finrank F (supp (F:=F) T)=T.card:=by
 rw[← hPy,LinearMap.finrank_range_of_inj (eiz T),
  Module.finrank_fintype_fun_eq_card,Fintype.card_coe]
instance (T:Finset (ℕ × ℕ × ℕ)):Module.Finite F (supp (F:=F) T):=by
 rw[← hPy]
 infer_instance
end Supp
end ufW
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower.LA
open Polynomial ufW ukL
open scoped BigOperators
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K]
abbrev Nu (K:Type*) [Field K]:=Polynomial (Polynomial (Polynomial K))
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Nu K):=AddMonoidAlgebra.commRing
def box (r w z:ℕ):Finset (ℕ × ℕ × ℕ):=
 Finset.range (r+1) ×ˢ (Finset.range (w+1) ×ˢ Finset.range (z+1))
def bHm (s J T H i:ℕ):=box (s+3*i) (J+5*i) (T+i*H)
def bHG (s J T H d i:ℕ):=box (s+3*i) (J+5*i-d) (T+i*H-H)
lemma ar8 (r w z:ℕ):(box r w z).card=(r+1)*((w+1)*(z+1)):=by
 simp[box]
abbrev Aux (K:Type*) (b:ℕ) (B:ℕ->Finset (ℕ×ℕ×ℕ)):=
 (i:Fin b)->(B i.val->K)
variable {U:Type*} [AddCommGroup U] [Module K U]
noncomputable def f9d:(Nu K)[X] →ₗ[K] (Nu K)[X] where
 toFun p:=p.divX
 map_add' _ _:=divX_add
 map_smul' c p:=by apply Polynomial.ext;intro n;simp only[coeff_divX,Polynomial.coeff_smul,RingHom.id_apply]
noncomputable def iMh:Nu K →ₗ[K] (Nu K)[X] where
 toFun p:=C p
 map_add' _ _:=map_add _ _ _
 map_smul' c p:=by exact(Polynomial.smul_C c p).symm
noncomputable def fH6:(Nu K)[X] →ₗ[K] Nu K where
 toFun p:=p.coeff 0
 map_add' _ _:=coeff_add _ _ _
 map_smul' _ _:=Polynomial.coeff_smul _ _ _
noncomputable def lU (F:(Nu K)[X]) (a:Nu K)
  (g:U →ₗ[K] (Nu K)[X]) (Q:ℕ->U →ₗ[K] Nu K):ℕ->U →ₗ[K] (Nu K)[X]
 | 0=> g
 | i+1=> f9d.comp
   (((LinearMap.mulLeft K (C a)).comp (lU F a g Q i)) -
    ((LinearMap.mulLeft K F).comp (iMh.comp (Q i))))
noncomputable def bY8 (F:(Nu K)[X]) (a L:Nu K)
  (g:U →ₗ[K] (Nu K)[X]) (Q:ℕ->U →ₗ[K] Nu K) (i:ℕ):U →ₗ[K] Nu K:=
 fH6.comp (lU F a g Q i)-(LinearMap.mulLeft K L).comp (Q i)
noncomputable def equations (F:(Nu K)[X]) (a L:Nu K)
  (g:U →ₗ[K] (Nu K)[X]) (Q:ℕ->U →ₗ[K] Nu K)
  (b:ℕ) (rows:ℕ->Finset (ℕ×ℕ×ℕ)):U →ₗ[K] ((i:Fin b)->rows i.val->K):=
 LinearMap.pi fun i=> (a6r (rows i.val)).comp (bY8 F a L g Q i.val)
lemma ftu (F:(Nu K)[X]) (a L:Nu K)
  (g:U →ₗ[K] (Nu K)[X]) (Q:ℕ->U →ₗ[K] Nu K)
  (b:ℕ) (rows:ℕ->Finset (ℕ×ℕ×ℕ)) (u:U)
  (c:∀ i< b,bY8 F a L g Q i u∈supp (rows i))
  (zero:equations F a L g Q b rows u=0) (i:ℕ) (d:i< b):
  ((lU F a g Q i) u).coeff 0=L*(Q i u):=by
 have h:a6r (rows i) (bY8 F a L g Q i u)=0:=congrFun zero ⟨i,d⟩
 have e:=fw7 (c i d)
 rw[h,map_zero] at e
 exact sub_eq_zero.mp e.symm
lemma ftv (F:(Nu K)[X]) (a L:Nu K)
  (g:U →ₗ[K] (Nu K)[X]) (Q:ℕ->U →ₗ[K] Nu K)
  (b:ℕ) (rows:ℕ->Finset (ℕ×ℕ×ℕ)) (u:U)
  (c:∀ i< b,bY8 F a L g Q i u∈supp (rows i))
  (zero:equations F a L g Q b rows u=0):
  ato F a L b (g u):=by
 have d (n i:ℕ) (bound:i+n≤ b):ato F a L n (lU F a g Q i u):=by
  induction n generalizing i with
  | zero=> trivial
  | succ n ih=>
   refine⟨Q i u,ftu F a L g Q b rows u c zero i (by omega),?_⟩
   exact ih (i+1) (by omega)
 exact d b 0 (by omega)
lemma hUN (F:(Nu K)[X]) (a L:Nu K) (j:L≠0)
  (g:U →ₗ[K] (Nu K)[X]) (Q:ℕ->U →ₗ[K] Nu K)
  (b:ℕ) (rows:ℕ->Finset (ℕ×ℕ×ℕ)) (u:U)
  (c:∀ i< b,bY8 F a L g Q i u∈supp (rows i))
  (zero:equations F a L g Q b rows u=0) (l:g u=0):
  ∀ i< b,Q i u=0:=by
 have k (i:ℕ) (f:i≤ b):lU F a g Q i u=0:=by
  induction i with
  | zero=> exact l
  | succ i ih=>
   have d:=ih (by omega)
   have e:=ftu F a L g Q b rows u c zero i (by omega)
   rw[d,coeff_zero] at e
   have h:=(mul_eq_zero.mp e.symm).resolve_left j
   change (C a*(lU F a g Q i u)-F*C (Q i u)).divX=0
   simp[d,h]
 intro i f
 have e:=ftu F a L g Q b rows u c zero i f
 rw[k i f.le,coeff_zero] at e
 exact(mul_eq_zero.mp e.symm).resolve_left j
end ProximityPrize.SubmissionBinaryLower.LA
end
section
namespace ProximityPrize.SubmissionBinaryLower.Sc
open Polynomial ufW LA
set_option maxHeartbeats 1200000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
structure Pl (p:Nu K) (r w z:ℕ):Prop where
 slope:ah1 1 0 0 r p
 aOD:ah1 0 1 0 w p
 seed:ah1 0 0 1 z p
lemma awo (p:Nu K) (r w z:ℕ):p∈supp (box r w z)↔Pl p r w z:=by
 constructor
 ·intro h
  have c (a b l:ℕ) (d:c3 p a b l≠0):a≤ r/\b≤ w/\l≤ z:=by
   have k:(a,b,l)∈box r w z:=by
    by_contra e
    exact d (h a b l e)
   simpa [box] using k
  exact⟨fun a b l h=> by simpa using (c a b l h).1,
   fun a b l h=> by simpa using (c a b l h).2.1,
   fun a b l h=> by simpa using (c a b l h).2.2⟩
 ·intro h a b l e
  by_contra d
  apply e
  have f:=h.slope a b l d
  have g:=h.aOD a b l d
  have j:=h.seed a b l d
  simpa [box] using (show a≤ r/\b≤ w/\l≤ z by simp at f g j;exact⟨f,g,j⟩)
lemma Pl.mul {p q:Nu K} {r w z b c d:ℕ} (h:Pl p r w z)
  (a:Pl q b c d):Pl (p*q) (r+b) (w+c) (z+d):=
 ⟨h.slope.mul a.slope,h.aOD.mul a.aOD,h.seed.mul a.seed⟩
lemma Pl.mono {p:Nu K} {r w z a b c:ℕ} (h:Pl p r w z)
  (d:r≤ a) (e:w≤ b) (f:z≤ c):Pl p a b c:=
 ⟨h.slope.mono d,h.aOD.mono e,h.seed.mono f⟩
lemma Pl.sub {p q:Nu K} {r w z:ℕ} (h:Pl p r w z) (f:Pl q r w z):
  Pl (p-q) r w z:=by
 apply(awo _ _ _ _).mp
 intro a b l c
 have d:=(awo _ _ _ _).mpr h a b l c
 have e:=(awo _ _ _ _).mpr f a b l c
 change ((p.coeff b).coeff a).coeff l=0 at d
 change ((q.coeff b).coeff a).coeff l=0 at e
 simp only[c3,coeff_sub,d,e,sub_self]
variable {U:Type*} [AddCommGroup U] [Module K U]
lemma covered (F:(Nu K)[X]) (a L:Nu K)
  (g:U →ₗ[K] (Nu K)[X]) (Q:ℕ->U →ₗ[K] Nu K) (u:U)
  (e J T H d b:ℕ) (s:H≤ T) (t:d≤ J)
  (o:∀ j,Pl (F.coeff (j+1)) (3*(j+1)) 5 H)
  (r:Pl a 0 5 0) (q:Pl L 0 d H)
  (p:∀ j,Pl ((g u).coeff j) (e+3*j) J T)
  (n:∀ i< b,Pl (Q i u) (e+3*i) (J+5*i-d) (T+i*H-H)):
  ∀ i< b,bY8 F a L g Q i u∈supp (bHm e J T H i):=by
 have c (i:ℕ) (k:i≤ b) (j:ℕ):
   Pl ((lU F a g Q i u).coeff j) (e+3*(i+j)) (J+5*i) (T+i*H):=by
  induction i generalizing j with
  | zero=> simpa [lU] using p j
  | succ i ih=>
   have f:=r.mul (ih (by omega) (j+1))
   have h:=(o j).mul (n i (by omega))
   change Pl (((C a*(lU F a g Q i u)-F*C (Q i u)).divX).coeff j) _ _ _
   rw[coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C]
   apply(f.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)).sub
   apply h.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)
 intro i k
 apply(awo _ _ _ _).mpr
 have l:=c i k.le 0
 have m:=q.mul (n i k)
 change Pl (((lU F a g Q i u).coeff 0)-L*(Q i u)) _ _ _
 apply(l.mono (by omega) le_rfl le_rfl).sub
 exact m.mono (by omega) (by omega) (by omega)
end ProximityPrize.SubmissionBinaryLower.Sc
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ufW
open Polynomial
section Order
variable {K:Type*} [CommSemiring K]
def ctA (k:ℕ) (f:Polynomial (Polynomial K)):Prop:=
 ∀ a b,a+b<k->(f.coeff b).coeff a=0
lemma l7Q {k l:ℕ} {f g:Polynomial (Polynomial K)} (m:ctA k f)
  (n:ctA l g):ctA (k+l) (f*g):=by
 intro a b j
 rw[coeff_mul,finsetSum_coeff]
 refine Finset.sum_eq_zero fun o d=> ?_
 rw[coeff_mul]
 refine Finset.sum_eq_zero fun e c=> ?_
 simp only[Finset.HasAntidiagonal.mem_antidiagonal] at d c
 by_cases h:e.1+o.1<k
 ·rw[m _ _ h,zero_mul]
 ·rw[n _ _ (by omega),mul_zero]
end Order
section Inverse
variable {K:Type*} [CommRing K]
end Inverse
section Split
variable {K:Type*} [CommRing K]
end Split
end ufW
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace cfU
open Polynomial ufW
variable {K:Type*} [CommRing K]
end cfU
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace cfU
open Polynomial ufW Module
variable {K:Type*} [Field K]
section Quot
variable (s μ:ℕ) (S:Polynomial (Polynomial K))
end Quot
end cfU
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace u9n
open Polynomial ufW
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def U:Tri:=Polynomial.C (Polynomial.X:Polynomial (Polynomial F))
noncomputable def jS (T:Finset (ℕ × ℕ × ℕ)):Tri →ₗ[F] Tri:=
 (aHy T).comp (a6r T)
lemma i4M (T:Finset (ℕ × ℕ × ℕ)) (R:Tri) (a b l:ℕ):
  c3 (jS T R) a b l=if (a,b,l)∈T then c3 R a b l else 0:=by
 classical
 rw[jS,LinearMap.comp_apply,dhE]
 split_ifs<;>rfl
lemma f1M (T:Finset (ℕ × ℕ × ℕ)) (R:Tri):jS T R∈supp T:=
 u6f T (a6r T R)
lemma fFS (s:ℕ) (R:Tri):
  U^s∣R↔∀ a b,a<s->(R.coeff b).coeff a=0:=by
 rw[U,← Polynomial.C_pow,Polynomial.C_dvd_iff_dvd_coeff]
 constructor
 ·intro h a b c
  exact Polynomial.X_pow_dvd_iff.mp (h b) a c
 ·intro h b
  exact Polynomial.X_pow_dvd_iff.mpr (fun a c=> h a b c)
lemma lMt (s:ℕ) (T:Finset (ℕ × ℕ × ℕ)) (R:Tri)
  (e: ∀ p∈T,p.1<s) (d:R∈supp T) (f:U^s∣R):R=0:=by
 ext b a l
 by_cases c:a<s
 ·have h:=(fFS s R).mp f a b c
  simp[h]
 ·exact d a b l (fun g=> c (e _ g))
lemma elu (s:ℕ) (T:Finset (ℕ × ℕ × ℕ)) (R:Tri)
  (c: ∀ a b l,a<s->c3 R a b l≠0->(a,b,l)∈T):
  U^s∣R-jS T R:=by
 classical
 apply(fFS s _).mpr
 intro a b e
 ext l
 change c3 (R-jS T R) a b l=0
 have f:c3 (R-jS T R) a b l=c3 R a b l-c3 (jS T R) a b l:=by
  simp[c3]
 rw[f,i4M]
 by_cases d:(a,b,l)∈T
 ·simp[d]
 ·have h:c3 R a b l=0:=by
   by_contra g
   exact d (c a b l e g)
  simp[d,h]
lemma iX1:Prime (U:Tri):=
 Polynomial.prime_C_iff.mpr Polynomial.prime_X
lemma iG2 (S:Tri)
  (a:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0): ¬ U∣S:=by
 intro d
 apply a
 refine Polynomial.ext_iff.2 fun b=> ?_
 have c:=(Polynomial.C_dvd_iff_dvd_coeff _ S).mp d b
 have e:=Polynomial.X_dvd_iff.mp c
 simpa using e
noncomputable def cPI (S:Tri) (a b:Finset (ℕ × ℕ × ℕ)):
  supp (F:=F) b →ₗ[F] supp (F:=F) a:=
 LinearMap.codRestrict (supp a)
  ((jS a).comp ((LinearMap.mulLeft F S).comp (supp b).subtype))
  (fun G=> f1M a (S*G.1))
lemma l3C (S:Tri) (a b:Finset (ℕ × ℕ × ℕ)) (G:supp (F:=F) b):
  (cPI S a b G).1=jS a (S*G.1):=rfl
lemma l3A (S:Tri) (s:ℕ) (d e:Finset (ℕ × ℕ × ℕ))
  (k:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0)
  (g: ∀ p∈e,p.1<s)
  (c: ∀ G∈supp (F:=F) e,∀ a b l,
   a<s->c3 (S*G) a b l≠0->(a,b,l)∈d):
  Function.Injective (cPI S d e):=by
 apply(injective_iff_map_eq_zero (cPI S d e)).mpr
 intro G j
 apply Subtype.ext
 have m:jS d (S*G.1)=0:=congrArg Subtype.val j
 have h:=elu s d (S*G.1) (c G.1 G.2)
 rw[m,sub_zero] at h
 have f:U^s∣G.1:=iX1.pow_dvd_of_dvd_mul_left s (iG2 S k) h
 exact lMt s e G.1 g G.2 f
noncomputable def brL (s:ℕ) (S:Tri):Ideal Tri:=
 Ideal.span {U^s,S}
lemma hRe (s:ℕ) (S:Tri):U^s∈brL s S:=
 Ideal.subset_span (by simp)
lemma mkv (s:ℕ) (S:Tri):S∈brL s S:=
 Ideal.subset_span (by simp)
lemma l3B (S:Tri) (s:ℕ) (d e:Finset (ℕ × ℕ × ℕ))
  (c: ∀ G∈supp (F:=F) e,∀ a b l,
   a<s->c3 (S*G) a b l≠0->(a,b,l)∈d) (G:supp (F:=F) e):
  (cPI S d e G).1∈brL s S:=by
 have j:S*G.1∈brL s S:=Ideal.mul_mem_right _ _ (mkv s S)
 obtain⟨Q,f⟩:=elu s d (S*G.1) (c G.1 G.2)
 have g:S*G.1-jS d (S*G.1)∈brL s S:=by
  rw[f]
  exact Ideal.mul_mem_right _ _ (hRe s S)
 have h:=sub_mem j g
 simpa only[l3C,sub_sub_cancel] using h
end u9n
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uwZ
open PowerSeries
structure arB (B:Type*) [CommRing B] where
 mem:ℤ->B->Prop
 zero_mem: ∀ n,mem n 0
 add_mem: ∀ {n:ℤ} {x y:B},mem n x->mem n y->mem n (x+y)
 neg_mem: ∀ {n:ℤ} {x:B},mem n x->mem n (-x)
 mul_mem: ∀ {n m:ℤ} {x y:B},mem n x->mem m y->mem (n+m) (x*y)
 one_mem:mem 0 1
variable {B:Type*} [CommRing B]
namespace arB
variable (G:arB B)
lemma ct8 {n m:ℤ} {x:B} (h:n=m) (a:G.mem n x):G.mem m x:=h ▸ a
lemma sum_mem {ι:Type*} (s:Finset ι) {n:ℤ} (f:ι->B) (h: ∀ i∈s,G.mem n (f i)):
  G.mem n (∑ i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=> simpa using G.zero_mem n
 | insert a s ha ih=>
   rw[Finset.sum_insert ha]
   exact G.add_mem (h a (Finset.mem_insert_self _ _))
    (ih fun i b=> h i (Finset.mem_insert_of_mem b))
lemma pow_mem {n:ℤ} {x:B} (a:G.mem n x) (k:ℕ):G.mem (k*n) (x^k):=by
 induction k with
 | zero=> simpa using G.one_mem
 | succ k ih=>
   rw[pow_succ]
   exact G.ct8 (by push_cast;ring) (G.mul_mem ih a)
def ord (π:B):arB B where
 mem n x:=π^n.toNat∣x
 zero_mem _:=dvd_zero _
 add_mem h h':=dvd_add h h'
 neg_mem h:=(dvd_neg).mpr h
 mul_mem {n m x y} h h':=by
  refine dvd_trans ?_ (mul_dvd_mul h h')
  rw[← pow_add]
  exact pow_dvd_pow _ (by omega)
 one_mem:=by simp
end arB
def bY0 (K:Type*) [Field K]:arB (Polynomial K) where
 mem n p:=p=0\/(p.natDegree:ℤ)≤n
 zero_mem _:=Or.inl rfl
 add_mem {n x y} hx hy:=by
  by_cases hxy:x+y=0
  ·exact Or.inl hxy
  right
  rcases hx with rfl | hx
  ·rcases hy with rfl | hy
   ·simp at hxy
   ·simpa using hy
  rcases hy with rfl | hy
  ·simpa using hx
  have:=Polynomial.natDegree_add_le x y
  omega
 neg_mem {n x} hx:=by
  rcases hx with rfl | hx
  ·simp
  ·right;simpa using hx
 mul_mem {n m x y} hx hy:=by
  rcases hx with rfl | hx
  ·simp
  rcases hy with rfl | hy
  ·simp
  right
  have:=Polynomial.natDegree_mul_le (p:=x) (q:=y)
  push_cast
  omega
 one_mem:=Or.inr (by simp)
def aD8 (G:arB B) (α β:ℤ) (g:B⟦X⟧):Prop:= ∀ k:ℕ,G.mem (α+β*k) (coeff k g)
namespace aD8
variable {G:arB B} {α α' β:ℤ} {g g':B⟦X⟧}
lemma congr (h:α=α') (a:aD8 G α β g):aD8 G α' β g:=h ▸ a
lemma zero:aD8 G α β 0:=fun k=> by simpa using G.zero_mem _
lemma neg (a:aD8 G α β g):aD8 G α β (-g):=fun k=> by
 simpa using G.neg_mem (a k)
lemma sum {ι:Type*} (s:Finset ι) (f:ι->B⟦X⟧) (h: ∀ i∈s,aD8 G α β (f i)):
  aD8 G α β (∑ i∈s,f i):=fun k=> by
 rw[map_sum]
 exact G.sum_mem s _ fun i a=> h i a k
lemma mul (c:aD8 G α β g) (a:aD8 G α' β g'):aD8 G (α+α') β (g*g'):=fun k=> by
 rw[coeff_mul]
 refine G.sum_mem _ _ fun p d=> ?_
 have b:=Finset.HasAntidiagonal.mem_antidiagonal.mp d
 refine G.ct8 ?_ (G.mul_mem (c p.1) (a p.2))
 rw[← b]
 push_cast
 ring
lemma pow (a:aD8 G α β g) (n:ℕ):aD8 G (n*α) β (g^n):=by
 induction n with
 | zero=>
   intro k
   rw[pow_zero,coeff_one]
   split_ifs with b
   ·subst b;simpa using G.one_mem
   ·exact G.zero_mem _
 | succ n ih=>
   rw[pow_succ]
   exact(ih.mul a).congr (by push_cast;ring)
lemma eDA {c:B} {γ:ℤ} (a:G.mem γ c):aD8 G γ β (C c):=fun k=> by
 rw[coeff_C]
 split_ifs with b
 ·subst b;simpa using a
 ·exact G.zero_mem _
lemma gkD:aD8 G (-β) β (X:B⟦X⟧):=fun k=> by
 rw[coeff_X]
 split_ifs with a
 ·subst a;simpa using G.one_mem
 ·exact G.zero_mem _
end aD8
noncomputable def Ev (x y:B⟦X⟧):Polynomial (Polynomial B) →+* B⟦X⟧ :=
 Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C y) x
lemma cun (x y:B⟦X⟧) (g:Polynomial (Polynomial B)):
  Ev x y g=g.eval₂ (Polynomial.eval₂RingHom C y) x:=rfl
lemma ep9 (x y:B⟦X⟧) (g:Polynomial (Polynomial B)) (N:ℕ) (c:g.natDegree<N):
  Ev x y g= ∑ a∈Finset.range N, ∑ b∈Finset.range ((g.coeff a).natDegree+1),
   C ((g.coeff a).coeff b)*y^b*x^a:=by
 rw[cun,Polynomial.eval₂_eq_sum_range' _ c]
 refine Finset.sum_congr rfl fun a _=> ?_
 rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range,Finset.sum_mul]
lemma iq0 (x y:B⟦X⟧) (a b:ℕ) (c:B):
  Ev x y (Polynomial.monomial a (Polynomial.monomial b c))=C c*y^b*x^a:=by
 simp[cun,Polynomial.eval₂_monomial]
lemma f2E {G:arB B} {αx αy β γ:ℤ} {x y:B⟦X⟧} (d:aD8 G αx β x)
  (e:aD8 G αy β y) (g:Polynomial (Polynomial B))
  (c: ∀ a b:ℕ,G.mem (γ-a*αx-b*αy) ((g.coeff a).coeff b)):
  aD8 G γ β (Ev x y g):=by
 rw[ep9 x y g (g.natDegree+1) (Nat.lt_succ_self _)]
 refine aD8.sum _ _ fun a _=> aD8.sum _ _ fun b _=> ?_
 exact(((aD8.eDA (c a b)).mul (e.pow b)).mul (d.pow a)).congr (by ring)
lemma fpD (x y:B⟦X⟧) (g:Polynomial (Polynomial B)) (e:constantCoeff x=0)
  (f:constantCoeff y=0):constantCoeff (Ev x y g)=(g.coeff 0).coeff 0:=by
 rw[ep9 x y g (g.natDegree+1) (Nat.lt_succ_self _),map_sum]
 rw[Finset.sum_eq_single 0]
 ·rw[map_sum,Finset.sum_eq_single 0]
  ·simp
  ·intro b _ d
   simp[map_mul,map_pow,f,zero_pow d]
  ·intro h;simp at h
 ·intro a _ c
  rw[map_sum]
  refine Finset.sum_eq_zero fun b _=> ?_
  simp[map_mul,map_pow,e,zero_pow c]
 ·intro h;simp at h
lemma lrE (q:Polynomial B) (y:B⟦X⟧) (c:constantCoeff y=0):
  constantCoeff (q.eval₂ C y)=q.coeff 0:=by
 rw[Polynomial.eval₂_eq_sum_range,map_sum,Finset.sum_eq_single 0]
 ·simp
 ·intro b _ a
  simp[map_mul,map_pow,c,zero_pow a]
 ·intro h;simp at h
noncomputable def bzl (f:Polynomial (Polynomial B)) (s:B) (a b:ℕ):B:=
 if 2≤a+2*b then (f.coeff a).coeff b*s^(a+2*b-2) else 0
noncomputable def red (f:Polynomial (Polynomial B)) (s:B):Polynomial (Polynomial B):=
 ∑ a∈Finset.range (f.natDegree+2), ∑ b∈Finset.range ((f.coeff a).natDegree+1),
  Polynomial.monomial a (Polynomial.monomial b (bzl f s a b))
lemma eqq (f:Polynomial (Polynomial B)) (s:B) (a b:ℕ):
  ((red f s).coeff a).coeff b=bzl f s a b:=by
 classical
 simp only[red,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 simp only[apply_ite (fun p:Polynomial B=> p.coeff b),Polynomial.coeff_monomial,Finsupp.single_apply,
  Polynomial.coeff_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
  Finset.mem_range]
 split_ifs with c d
 ·rfl
 ·have:(f.coeff a).coeff b=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp[bzl,this]
 ·have:f.coeff a=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp[bzl,this]
lemma djD (f:Polynomial (Polynomial B)) (s:B):
  ((red f s).coeff 0).coeff 0=0:=by
 simp[eqq,bzl]
lemma fuG (f:Polynomial (Polynomial B)) (s:B):
  ((red f s).coeff 1).coeff 0=0:=by
 simp[eqq,bzl]
lemma fTR (f:Polynomial (Polynomial B)) (s:B) (e:(f.coeff 0).coeff 0=0)
  (rR:(f.coeff 1).coeff 0=s) (x y:B⟦X⟧):
  Ev (C s*x) (C (s^2)*y) f=C (s^2)*(x+Ev x y (red f s)):=by
 classical
 rw[ep9 _ _ f (f.natDegree+2) (by omega)]
 have d:Ev x y (red f s)= ∑ a∈Finset.range (f.natDegree+2),
   ∑ b∈Finset.range ((f.coeff a).natDegree+1),C (bzl f s a b)*y^b*x^a:=by
  simp only[red,map_sum,iq0]
 rw[d]
 have c: ∀ a b,C ((f.coeff a).coeff b)*(C (s^2)*y)^b*(C s*x)^a=
   C (s^2)*(C (bzl f s a b)*y^b*x^a) +
    (if a=1/\b=0 then C (s^2)*x else 0):=by
  intro a b
  by_cases j:2≤a+2*b
  ·have g: ¬ (a=1/\b=0):=by omega
   rw[if_neg g,add_zero,bzl,if_pos j,mul_pow,mul_pow,← map_pow,← map_pow,
    ← pow_mul]
   have:s^(2*b)*s^a=s^2*s^(a+2*b-2):=by
    rw[← pow_add,← pow_add];congr 1;omega
   calc
    C ((f.coeff a).coeff b)*(C (s^(2*b))*y^b)*(C (s^a)*x^a)
     = C ((f.coeff a).coeff b*(s^(2*b)*s^a))*y^b*x^a:=by
      simp only[map_mul];ring
    _=_:=by rw[this];simp only[map_mul];ring
  ·rw[bzl,if_neg j]
   rcases(by omega:(a=0/\b=0)\/(a=1/\b=0)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·simp[e]
   ·simp only[rR,pow_two,map_mul,map_zero,mul_zero,zero_add,true_and,if_true,
     pow_zero,pow_one,mul_one]
    ring
 simp_rw[c,Finset.sum_add_distrib,← Finset.mul_sum]
 rw[mul_add,add_comm]
 congr 1
 rw[Finset.sum_eq_single 1]
 ·simp
 ·intro a _ k
  exact Finset.sum_eq_zero fun b _=> by simp[k]
 ·intro h;simp at h
lemma contract (g:Polynomial (Polynomial B)) (q:((g.coeff 1).coeff 0)=0) (y:B⟦X⟧)
  (r:constantCoeff y=0) {k:ℕ} (s:1≤k) {x a:B⟦X⟧} (l:constantCoeff a=0)
  (m:(X:B⟦X⟧)^k∣x-a):(X:B⟦X⟧)^(k+1)∣Ev x y g-Ev a y g:=by
 set b:Polynomial B⟦X⟧ :=g.map (Polynomial.eval₂RingHom C y) with f
 have h: ∀ u,Ev u y g=b.eval u:=fun u=> by
  rw[cun,f,Polynomial.eval_map]
 obtain⟨c,o⟩:=Polynomial.binomExpansion b a (x-a)
 rw[h,h,show x=a+(x-a) by ring,o]
 have j:(X:B⟦X⟧)∣b.derivative.eval a:=by
  rw[X_dvd_iff]
  have n:constantCoeff (b.derivative.eval a)=
    (b.derivative.map constantCoeff).eval (constantCoeff a):=by
   rw[Polynomial.eval_map,Polynomial.eval₂_hom]
  rw[n,l,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map,
   Polynomial.coeff_derivative]
  simp only[f,Polynomial.coeff_map,Polynomial.coe_eval₂RingHom]
  rw[map_mul,lrE _ _ r,q,zero_mul]
 obtain⟨d,j⟩:=j
 obtain⟨e,p⟩:=m
 refine⟨d*e+c*e^2*X^(k-1), ?_⟩
 rw[j,p]
 have:(X:B⟦X⟧)^(2*k)=X^(k+1)*X^(k-1):=by
  rw[← pow_add];congr 1;omega
 calc
  b.eval a+X*d*(X^k*e)+c*(X^k*e)^2-b.eval a
   = X^(k+1)*(d*e)+c*e^2*X^(2*k):=by ring
  _=_:=by rw[this];ring
noncomputable def iter (g:Polynomial (Polynomial B)):ℕ->B⟦X⟧
 | 0=> 0
 | m+1=> -Ev (iter g m) X g
variable (g:Polynomial (Polynomial B)) (h00:(g.coeff 0).coeff 0=0)
 (rR:(g.coeff 1).coeff 0=0)
include h00
lemma dhM (m:ℕ):constantCoeff (iter g m)=0:=by
 cases m with
 | zero=> simp[iter]
 | succ m=>
   rw[iter,map_neg,fpD (iter g m) X g (dhM m) (by simp),h00,neg_zero]
include rR
lemma lYO (m:ℕ):(X:B⟦X⟧)^(m+1)∣iter g (m+1)-iter g m:=by
 induction m with
 | zero=>
   rw[zero_add,pow_one,X_dvd_iff,iter,iter,sub_zero,map_neg,
    fpD (iter g 0) X g (by simp[iter]) (by simp),h00,neg_zero]
 | succ m ih=>
   have:=contract g rR X (by simp) (by omega) (dhM g h00 m) ih
   rw[show iter g (m+1+1)-iter g (m+1)=
    -(Ev (iter g (m+1)) X g-Ev (iter g m) X g) by simp only[iter];ring]
   exact(dvd_neg).mpr this
lemma hyP (m:ℕ):(X:B⟦X⟧)^(m+1)∣iter g m+Ev (iter g m) X g:=by
 have:=lYO g h00 rR m
 rw[show iter g m+Ev (iter g m) X g= -(iter g (m+1)-iter g m) by simp only[iter];ring]
 exact(dvd_neg).mpr this
omit h00 in
lemma lMs (m:ℕ) {x a:B⟦X⟧} (p:constantCoeff x=0)
  (c:constantCoeff a=0) (o:(X:B⟦X⟧)^(m+1)∣x+Ev x X g)
  (d:(X:B⟦X⟧)^(m+1)∣a+Ev a X g):(X:B⟦X⟧)^(m+1)∣x-a:=by
 have e: ∀ k,1≤k->k≤m+1->(X:B⟦X⟧)^k∣x-a:=by
  intro k n b
  induction k with
  | zero=> omega
  | succ k ih=>
    rcases Nat.eq_zero_or_pos k with rfl | f
    ·rw[zero_add,pow_one,X_dvd_iff,map_sub,p,c,sub_zero]
    have l:=contract g rR X (by simp) f c (ih f (by omega))
    have h:(X:B⟦X⟧)^(k+1)∣x+Ev x X g:=
     dvd_trans (pow_dvd_pow _ b) o
    have j:(X:B⟦X⟧)^(k+1)∣a+Ev a X g:=
     dvd_trans (pow_dvd_pow _ b) d
    have:=dvd_sub (dvd_sub h j) l
    rwa [show x+Ev x X g-(a+Ev a X g)-(Ev x X g-Ev a X g)=x-a by ring]
     at this
 exact e (m+1) (by omega) le_rfl
omit h00 rR in
lemma iHp {G:arB B} {α β:ℤ}
  (c: ∀ a b:ℕ,G.mem (α-a*α+b*β) ((g.coeff a).coeff b)) (m:ℕ):
  aD8 G α β (iter g m):=by
 induction m with
 | zero=> exact aD8.zero
 | succ m ih=>
   refine(f2E ih aD8.gkD g fun a b=> ?_).neg
   exact G.ct8 (by ring) (c a b)
end uwZ
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace dhh
open PowerSeries uwZ
variable {B:Type*} [CommRing B]
noncomputable def als (f:Polynomial (Polynomial B)) (s:B) (m:ℕ):B⟦X⟧ :=
 C s*iter (red f s) m
noncomputable def parameter (s:B):B⟦X⟧ :=C (s^2)*X
noncomputable def LS (f:Polynomial (Polynomial B)) (s:B) (m:ℕ):
  Polynomial (Polynomial B) →+* B⟦X⟧ :=Ev (als f s m) (parameter s)
lemma lrF (f:Polynomial (Polynomial B)) (s:B) (m:ℕ):
  constantCoeff (als f s m)=0:=by
 simp[als,dhM _ (djD f s)]
lemma lrH (s:B):constantCoeff (parameter s)=0:=by
 simp[parameter]
lemma lrG (f H:Polynomial (Polynomial B)) (s:B) (m:ℕ):
  constantCoeff (LS f s m H)=(H.coeff 0).coeff 0:=
 fpD _ _ H (lrF f s m) (lrH s)
lemma fAl (f:Polynomial (Polynomial B)) (s:B) (m:ℕ)
  (a:(f.coeff 0).coeff 0=0) (rR:(f.coeff 1).coeff 0=s):
  (X:B⟦X⟧)^(m+1)∣LS f s m f:=by
 change X^(m+1)∣Ev (C s*iter (red f s) m) (C (s^2)*X) f
 rw[fTR f s a rR]
 exact dvd_mul_of_dvd_right
  (hyP _ (djD f s) (fuG f s) m) _
lemma mjS {G:arB B} {u v:ℤ} {f:Polynomial (Polynomial B)} {s:B}
  (d:G.mem v s)
  (c: ∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b)) (a b:ℕ):
  G.mem ((u-v)-a*(u-v)+b*(2*v)) (((red f s).coeff a).coeff b):=by
 rw[eqq,bzl]
 split_ifs with h
 ·refine G.ct8 ?_ (G.mul_mem (c a b) (G.pow_mem d (a+2*b-2)))
  rw[Nat.cast_sub h]
  push_cast
  ring
 ·exact G.zero_mem _
lemma iHo {G:arB B} {u v:ℤ} {f:Polynomial (Polynomial B)} {s:B}
  (c:G.mem v s)
  (d: ∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b)) (m:ℕ):
  aD8 G u (2*v) (als f s m):=by
 exact((aD8.eDA c).mul (iHp (red f s) (mjS c d) m)).congr (by ring)
lemma mgH {G:arB B} {v:ℤ} {s:B} (a:G.mem v s):
  aD8 G 0 (2*v) (parameter s):=by
 exact((aD8.eDA (G.pow_mem a 2)).mul aD8.gkD).congr (by ring)
lemma fTH {G:arB B} {u v W:ℤ} {f H:Polynomial (Polynomial B)} {s:B}
  (c:G.mem v s)
  (e: ∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b))
  (d: ∀ a b:ℕ,G.mem (W-a*u) ((H.coeff a).coeff b)) (m:ℕ):
  aD8 G W (2*v) (LS f s m H):=by
 refine f2E (iHo c e m) (mgH c) H fun a b=> ?_
 simpa using d a b
end dhh
end ProximityPrize.SubmissionBinaryLower
end
end
namespace ProximityPrize.SubmissionBinaryLower
namespace uwZ.arB
variable {B:Type*} [CommRing B]
open Polynomial
def poly (G:arB B) (w:ℤ):arB (Polynomial B) where
 mem n p:= ∀ a:ℕ,G.mem (n-a*w) (p.coeff a)
 zero_mem _ a:=by simpa using G.zero_mem _
 add_mem hp hq a:=by simpa using G.add_mem (hp a) (hq a)
 neg_mem hp a:=by simpa using G.neg_mem (hp a)
 mul_mem {n m p q} hp hq a:=by
  rw[Polynomial.coeff_mul]
  refine G.sum_mem _ _ fun ij hij=> ?_
  have heq:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine G.ct8 ?_ (G.mul_mem (hp ij.1) (hq ij.2))
  rw[← heq]
  push_cast
  ring
 one_mem a:=by
  rw[Polynomial.coeff_one]
  split_ifs with ha
  ·subst a;simpa using G.one_mem
  ·exact G.zero_mem _
lemma b2m {G:arB B} {w n:ℤ} {c:B} (b:G.mem n c):
  (G.poly w).mem n (Polynomial.C c):=by
 intro a
 rw[Polynomial.coeff_C]
 split_ifs with d
 ·subst a;simpa using b
 ·exact G.zero_mem _
lemma gaO (G:arB B) (w:ℤ):(G.poly w).mem w Polynomial.X:=by
 intro a
 rw[Polynomial.coeff_X]
 split_ifs with b
 ·subst a;simpa using G.one_mem
 ·exact G.zero_mem _
lemma eval₂_mem {A:Type*} [CommRing A] (G:arB B) (f:A →+* B)
  (p:Polynomial A) {w n:ℤ} {x:B} (c:G.mem w x)
  (b: ∀ a:ℕ,G.mem (n-a*w) (f (p.coeff a))):
  G.mem n (Polynomial.eval₂ f x p):=by
 rw[Polynomial.eval₂_eq_sum_range]
 refine G.sum_mem _ _ fun a _=> ?_
 exact G.ct8 (by ring) (G.mul_mem (b a) (G.pow_mem c a))
lemma comp_mem {G:arB B} {w n:ℤ} {p q:Polynomial B}
  (b:(G.poly w).mem n p) (c:(G.poly w).mem w q):
  (G.poly w).mem n (p.comp q):=by
 exact eval₂_mem (G.poly w) Polynomial.C p c (fun a=> b2m (b a))
lemma fO7 {G:arB B} {w n:ℤ} {p:Polynomial B} {c:B}
  (b:(G.poly w).mem n p) (a:G.mem w c):
  (G.poly w).mem n (Polynomial.taylor c p):=
 comp_mem b ((G.poly w).add_mem (gaO G w) (b2m a))
lemma map_mem {A:Type*} [CommRing A] {G:arB A} {H:arB B}
  (f:A →+* B) (b: ∀ n x,G.mem n x->H.mem n (f x)) {w n:ℤ}
  {p:Polynomial A} (c:(G.poly w).mem n p):
  (H.poly w).mem n (p.map f):=by
 intro a
 rw[Polynomial.coeff_map]
 exact b _ _ (c a)
end uwZ.arB
namespace u9j
open Polynomial
section Scaling
variable {B:Type*} [CommRing B]
lemma lph (p:B[X]) (a:B) (k:ℕ):
  PowerSeries.coeff k (p.eval₂ PowerSeries.C (PowerSeries.C a*PowerSeries.X))=
   p.coeff k*a^k:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=> simp[hp,hq,add_mul]
 | monomial n c=>
   simp only[eval₂_monomial,mul_pow,← map_pow,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,coeff_monomial,Finsupp.single_apply]
   by_cases h:n=k
   ·subst k;simp
   ·simp[h,Ne.symm h]
lemma lLX (p:B[X]) (z a:B):
  (taylor z p).eval₂ PowerSeries.C (PowerSeries.C a*PowerSeries.X)=
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X):=by
 rw[taylor_apply,eval₂_comp]
 congr 1
 simp[add_comm]
variable [IsDomain B]
lemma lKL (p:B[X]) (z a:B) (d:a≠0) (r:ℕ)
  (h:(PowerSeries.X:PowerSeries B)^r ∣
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X)):
  (Polynomial.X-C z)^r∣p:=by
 have g:Polynomial.X^r∣taylor z p:=by
  rw[Polynomial.X_pow_dvd_iff]
  intro k e
  have c:=PowerSeries.X_pow_dvd_iff.mp h k e
  rw[← lLX,lph] at c
  exact(mul_eq_zero.mp c).resolve_right (pow_ne_zero _ d)
 obtain⟨q,f⟩:=g
 refine⟨taylor (-z) q, ?_⟩
 have b:=congrArg (taylor (-z)) f
 simpa [taylor_taylor,taylor_X,sub_eq_add_neg] using b
end Scaling
section Resultant
variable {B:Type*} [CommRing B] [IsDomain B]
noncomputable def bOD (y:PowerSeries B) (z a:B):
  Polynomial (Polynomial B) →+* PowerSeries B:=
 uwZ.Ev y (PowerSeries.C z+PowerSeries.C a*PowerSeries.X)
omit [IsDomain B] in
lemma ltk (p:B[X]) (y:PowerSeries B) (z a:B):
  bOD y z a (C p)=
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X):=by
 simp[bOD,uwZ.Ev,coe_eval₂RingHom]
lemma lKM (R H:Polynomial (Polynomial B))
  (m n:ℕ) (g:R.natDegree≤m) (f:H.natDegree≤n) (d:m≠0\/n≠0)
  (y:PowerSeries B) (z a:B) (h:a≠0) (r:ℕ)
  (c:(PowerSeries.X:PowerSeries B)^r∣bOD y z a R)
  (b:(PowerSeries.X:PowerSeries B)^r∣bOD y z a H):
  (Polynomial.X-C z)^r∣Polynomial.resultant R H m n:=by
 obtain⟨p,q,_,_,e⟩:=exists_mul_add_mul_eq_C_resultant R H g f d
 apply lKL _ z a h r
 rw[← ltk _ y z a,← e,map_add,map_mul,map_mul]
 exact dvd_add (dvd_mul_of_dvd_left c _) (dvd_mul_of_dvd_left b _)
variable [UniqueFactorizationMonoid B]
lemma hRj (R H:Polynomial (Polynomial B))
  (c:Irreducible R) (k:0<R.natDegree) (e: ¬ R∣H):
  Polynomial.resultant R H R.natDegree H.natDegree≠0:=by
 let A:=Polynomial B
 let K:=FractionRing A
 have b:Function.Injective (algebraMap A K):=IsFractionRing.injective A K
 have a:R.IsPrimitive:=c.isPrimitive (by omega)
 have d:Irreducible (R.map (algebraMap A K)):=
  a.irreducible_iff_irreducible_map_fraction_map.mp c
 have f: ¬ R.map (algebraMap A K)∣H.map (algebraMap A K):=
  fun h=> e (a.dvd_of_fraction_map_dvd_fraction_map h)
 have g:IsCoprime (R.map (algebraMap A K)) (H.map (algebraMap A K)):=by
  by_contra m
  exact f (d.dvd_iff_not_isCoprime.mpr m)
 have j:=Polynomial.resultant_ne_zero _ _ g
 intro n
 have l:=Polynomial.resultant_map_map R H R.natDegree H.natDegree (algebraMap A K)
 rw[n,map_zero] at l
 apply j
 rwa [Polynomial.natDegree_map_eq_of_injective b,
  Polynomial.natDegree_map_eq_of_injective b]
lemma mJq {ι:Type*} (R H:Polynomial (Polynomial B))
  (k:Irreducible R) (l:0<R.natDegree) (h: ¬ R∣H)
  (o n:ℕ) (g: ∀ j,(R.coeff j).natDegree≤o)
  (e: ∀ j,(H.coeff j).natDegree≤n)
  (zs:ι ↪ B) (S:Finset ι) (r:ι->ℕ) (y:ι->PowerSeries B) (a:ι->B)
  (v: ∀ i∈S,a i≠0)
  (q: ∀ i∈S,(PowerSeries.X:PowerSeries B)^r i∣bOD (y i) (zs i) (a i) R)
  (p: ∀ i∈S,(PowerSeries.X:PowerSeries B)^r i∣bOD (y i) (zs i) (a i) H):
  ∑ i∈S,r i≤H.natDegree*o+R.natDegree*n:=by
 classical
 let b:=Polynomial.resultant R H R.natDegree H.natDegree
 have m:b≠0:=hRj R H k l h
 let K:=FractionRing B
 let f:B →+* K:=algebraMap B K
 have s:Function.Injective f:=IsFractionRing.injective B K
 let d:ι ↪ K:=zs.trans ⟨f,s⟩
 have u:b.map f≠0:=(Polynomial.map_ne_zero_iff s).mpr m
 have c: ∀ i∈S,r i≤(b.map f).rootMultiplicity (d i):=by
  intro i t
  rw[Polynomial.le_rootMultiplicity_iff u]
  have w:=lKM R H R.natDegree H.natDegree le_rfl le_rfl
   (Or.inl (by omega)) (y i) (zs i) (a i) (v i t) (r i) (q i t) (p i t)
  simpa [b,d] using Polynomial.map_dvd f w
 calc
  ∑ i∈S,r i ≤ ∑ i∈S,(b.map f).rootMultiplicity (d i):=
    Finset.sum_le_sum c
  _≤(b.map f).natDegree:=uiw.uzU _ d S
  _=b.natDegree:=Polynomial.natDegree_map_eq_of_injective s b
  _≤H.natDegree*o+R.natDegree*n:=
   Polynomial.natDegree_resultant_le_of_coeff_natDegree_le R H _ _ o n g e
end Resultant
end u9j
end ProximityPrize.SubmissionBinaryLower
end UnitP64C6Res

section UnitGroupOfP64C7Residual
section
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ukO
open Polynomial uwZ dhh BCHKSSubstitutionVanish
section auR
variable {B:Type*} [CommRing B]
noncomputable def aLz (u v:B):
  Polynomial (Polynomial B) →+* Polynomial (Polynomial B):=
 (Polynomial.mapRingHom (Polynomial.taylorAlgHom u).toRingHom).comp
  (Polynomial.taylorAlgHom (Polynomial.C v)).toRingHom
lemma iJd (x y:PowerSeries B) (u v:B) (f:Polynomial (Polynomial B)):
  Ev x y (aLz u v f)=Ev (x+PowerSeries.C v) (y+PowerSeries.C u) f:=by
 induction f using Polynomial.induction_on' with
 | add p q hp hq=> simp[hp,hq]
 | monomial a p=>
   simp[aLz,taylor_apply,cun,eval₂_comp,eval₂_pow,eval₂_add,
    eval₂_C,eval₂_X]
lemma fRc {G:arB B} {u v W:ℤ} {p:Polynomial (Polynomial B)} {x y:B}
  (a:((G.poly u).poly v).mem W p) (b:G.mem u x) (c:G.mem v y):
  ((G.poly u).poly v).mem W (aLz x y p):=by
 apply arB.map_mem (Polynomial.taylorAlgHom x).toRingHom
  (fun _ _ h=> arB.fO7 h b)
 exact arB.fO7 a (arB.b2m c)
end auR
section Coordinates
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def reorder:Tri →+* Tri:=
 Polynomial.mapRingHom Polynomial.Bivariate.swap.toRingHom
noncomputable def center (P:F[X]) (z:F):Tri →+* Tri:=
 (aLz (Polynomial.C z) P).comp reorder
lemma cP3 (p:Polynomial (Polynomial F)) (a b:ℕ):
  ((Polynomial.Bivariate.swap p).coeff b).coeff a=(p.coeff a).coeff b:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=> simp[hp,hq]
 | monomial n p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=> simp_all
   | monomial m c=>
     rw[Polynomial.Bivariate.swap_monomial_monomial]
     simp only[coeff_monomial,Finsupp.single_apply]
     split_ifs<;>simp_all [coeff_monomial,Finsupp.single_apply]
lemma iFK (p:Polynomial (Polynomial F)) (z:F):
  (Polynomial.Bivariate.swap p).eval (Polynomial.C z)=
   p.map (Polynomial.evalRingHom z):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=> simp[hp,hq]
 | monomial n p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=> simp_all
   | monomial m c=>
     rw[Polynomial.Bivariate.swap_monomial_monomial]
     simp[← C_mul_X_pow_eq_monomial]
     ring
lemma lLV (R:Tri) (P:F[X]) (z:F):
  (reorder R).eval₂ (Polynomial.evalRingHom (Polynomial.C z)) P=triEval R z P:=by
 induction R using Polynomial.induction_on' with
 | add R S hR hS=> simp[hR,hS,triEval,aqI]
 | monomial a p=>
   simp[reorder,iFK,triEval,aqI,coe_evalRingHom]
lemma ed7 (R:Tri) (P:F[X]) (z:F):
  (((center P z R).coeff 0).coeff 0)=triEval R z P:=by
 simp only[center,aLz,RingHom.comp_apply,Polynomial.coe_mapRingHom,coeff_map]
 change ((Polynomial.taylor (Polynomial.C z)
  ((Polynomial.taylor (Polynomial.C P) (reorder R)).coeff 0)).coeff 0)=_
 rw[taylor_coeff_zero,taylor_coeff_zero]
 calc
  _=(reorder R).eval₂ (Polynomial.evalRingHom (Polynomial.C z)) P:=by
    simpa only[coe_evalRingHom,eval_C] using
     (Polynomial.eval₂_at_apply (p:=reorder R)
      (Polynomial.evalRingHom (Polynomial.C z)) (Polynomial.C P)).symm
  _=_:=lLV R P z
lemma llq (R:Tri) (P:F[X]) (z:F):
  center P z (Polynomial.derivative R)=Polynomial.derivative (center P z R):=by
 simp[center,aLz,reorder,taylor_apply,derivative_map,derivative_comp]
lemma ed6 (R:Tri) (P:F[X]) (z:F):
  (((center P z R).coeff 1).coeff 0)=triEval (Polynomial.derivative R) z P:=by
 rw[← ed7,llq,coeff_derivative]
 simp
noncomputable def axs (R:Tri) (P:F[X]) (z:F):F[X]:=
 triEval (Polynomial.derivative R) z P
noncomputable def aGH (R:Tri) (P:F[X]) (z:F) (m:ℕ):
  Tri →+* PowerSeries (F[X]):=
 (LS (center P z R) (axs R P z) m).comp (center P z)
lemma fws (R H:Tri) (P:F[X]) (z:F) (m:ℕ):
  aGH R P z m H=u9j.bOD
   (PowerSeries.C P+als (center P z R) (axs R P z) m)
   (Polynomial.C z) ((axs R P z)^2) (reorder H):=by
 rw[aGH,RingHom.comp_apply,center,RingHom.comp_apply,LS,RingHom.comp_apply,iJd]
 simp only[u9j.bOD,parameter,add_comm]
lemma epZ (R:Tri) (P:F[X]) (z:F) (m:ℕ) (a:triEval R z P=0):
  (PowerSeries.X:PowerSeries (F[X]))^(m+1)∣aGH R P z m R:=by
 rw[aGH,RingHom.comp_apply]
 apply fAl
 ·rwa [ed7]
 ·exact ed6 R P z
lemma lrI (R H:Tri) (P:F[X]) (z:F) (m:ℕ):
  PowerSeries.constantCoeff (aGH R P z m H)=triEval H z P:=by
 rw[aGH,RingHom.comp_apply,lrG,ed7]
end Coordinates
end ukO
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace flN
open Polynomial uwZ dhh ukO
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
lemma l4U (p:Polynomial (Polynomial F)) (b:ℕ):
  ((Polynomial.Bivariate.swap p).coeff b).natDegree≤p.natDegree:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro a c
 rw[cP3,Polynomial.coeff_eq_zero_of_natDegree_lt c,Polynomial.coeff_zero]
lemma mki (R:Tri) (D W:ℕ) (j:wd R D≤W):
  (((bY0 F).poly 0).poly D).mem W (reorder R):=by
 intro a b
 simp only[reorder,Polynomial.coe_mapRingHom,coeff_map]
 change (bY0 F).mem ((W:ℤ)-a*D-b*0)
  (((Polynomial.Bivariate.swap (R.coeff a)).coeff b))
 rw[mul_zero,sub_zero]
 by_cases c:(Polynomial.Bivariate.swap (R.coeff a)).coeff b=0
 ·exact Or.inl c
 right
 have k:R.coeff a≠0:=by
  intro h
  simp[h] at c
 have d:=l4U (R.coeff a) b
 have f:=(Fe.Gl.ukg R D a k).trans j
 have e:(((Polynomial.Bivariate.swap (R.coeff a)).coeff b).natDegree:ℤ) ≤
   (R.coeff a).natDegree:=by exact_mod_cast d
 have g:((R.coeff a).natDegree:ℤ)+D*a≤W:=by exact_mod_cast f
 nlinarith
lemma fnq (R:Tri) (P:F[X]) (z:F) (D W:ℕ)
  (d:wd R D≤W) (c:P.natDegree≤D) (a b:ℕ):
  (bY0 F).mem ((W:ℤ)-a*D) (((center P z R).coeff a).coeff b):=by
 have e:(((bY0 F).poly 0).poly D).mem W (center P z R):=by
  rw[center,RingHom.comp_apply]
  apply fRc (mki R D W d)
  ·exact Or.inr (by simp)
  ·exact Or.inr (by exact_mod_cast c)
 have h:=e a b
 simpa [arB.poly] using h
lemma hIs (R:Tri) (P:F[X]) (z:F) (D w:ℕ)
  (b:wd R D≤w) (a:P.natDegree≤D):
  (bY0 F).mem ((w:ℤ)-D) (axs R P z):=by
 rw[axs,← ed6]
 simpa using fnq R P z D w b a 1 0
lemma mLC (R H:Tri) (P:F[X]) (z:F) (D w W m:ℕ)
  (d:wd R D≤w) (e:wd H D≤W) (c:P.natDegree≤D):
  aD8 (bY0 F) W (2*((w:ℤ)-D)) (aGH R P z m H):=by
 rw[aGH,RingHom.comp_apply]
 apply fTH (u:=D) (v:=(w:ℤ)-D)
  (hIs R P z D w d c)
 ·intro a b
  convert fnq R P z D w d c a b using 1
  congr 1
  ring
 ·exact fnq H P z D W e c
lemma lp8 (R H:Tri) (P:F[X]) (z:F) (D w W m ρ:ℕ)
  (d:wd R D≤w) (b:wd H D≤W) (c:P.natDegree≤D)
  (a:PowerSeries.coeff ρ (aGH R P z m H)≠0):
  ((PowerSeries.coeff ρ (aGH R P z m H)).natDegree:ℤ) ≤
   W+2*((w:ℤ)-D)*ρ:=
 (mLC R H P z D w W m d b c ρ).resolve_left a
end flN
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ecy
open Polynomial ukO flN BCHKSSubstitutionVanish
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
lemma ehz (R:Tri):(reorder R).natDegree=R.natDegree:=
 Polynomial.natDegree_map_eq_of_injective Polynomial.Bivariate.swap.injective R
lemma mkk {R:Tri} (a:R≠0):reorder R≠0:=
 (Polynomial.map_ne_zero_iff Polynomial.Bivariate.swap.injective).mpr a
lemma mkj {R:Tri} (a:Irreducible R):Irreducible (reorder R):=
 (MulEquiv.irreducible_iff
  (f:=(Polynomial.mapEquiv Polynomial.Bivariate.swap.toRingEquiv).toMulEquiv)).mpr a
lemma hQZ (R:Tri) (d:ℕ)
  (c: ∀ j a,((R.coeff j).coeff a).natDegree≤d) (j:ℕ):
  ((reorder R).coeff j).natDegree≤d:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro b e
 ext a
 simp only[reorder,Polynomial.coe_mapRingHom,coeff_map,coeff_zero]
 change ((Polynomial.Bivariate.swap (R.coeff j)).coeff b).coeff a=0
 rw[cP3]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt ((c j a).trans_lt e)
lemma hGq {ι:Type*} (R H:Tri) (P:F[X]) (z:F)
  (D w W m ρ:ℕ) (f:wd R D≤w) (d:wd H D≤W) (e:P.natDegree≤D)
  (ω:ι ↪ F) (A:Finset ι) (a:ι->ℕ)
  (l: ∀ i∈A,(Polynomial.X-Polynomial.C (ω i))^a i ∣
   PowerSeries.coeff ρ (aGH R P z m H))
  (j:(W:ℤ)+2*((w:ℤ)-D)*ρ < ∑ i∈A,(a i:ℤ)):
  PowerSeries.coeff ρ (aGH R P z m H)=0:=by
 classical
 by_contra b
 have c:=lp8 R H P z D w W m ρ f d e b
 have g: ∑ i∈A,a i≤(PowerSeries.coeff ρ (aGH R P z m H)).natDegree:=by
  calc
   ∑ i∈A,a i ≤
     ∑ i∈A,(PowerSeries.coeff ρ (aGH R P z m H)).rootMultiplicity (ω i):=
    Finset.sum_le_sum fun i k=> (Polynomial.le_rootMultiplicity_iff b).mpr (l i k)
   _≤_:=uiw.uzU _ ω A
 have h: ∑ i∈A,(a i:ℤ) ≤
   ((PowerSeries.coeff ρ (aGH R P z m H)).natDegree:ℤ):=by exact_mod_cast g
 omega
lemma hTo (R H:Tri) (g:Irreducible R)
  (q:H≠0) (o:H.natDegree<R.natDegree)
  (n l:ℕ) (e: ∀ j a,((R.coeff j).coeff a).natDegree≤n)
  (d: ∀ j a,((H.coeff j).coeff a).natDegree≤l)
  (S:Finset F) (P:F->F[X]) (r:F->ℕ) (m:ℕ)
  (b: ∀ z∈S,triEval R z (P z)=0)
  (c: ∀ z∈S,axs R (P z) z≠0)
  (w: ∀ z∈S,r z≤m+1)
  (k: ∀ z∈S,∀ ρ < r z,PowerSeries.coeff ρ (aGH R (P z) z m H)=0):
  ∑ z∈S,r z≤H.natDegree*n+R.natDegree*l:=by
 have v: ¬ reorder R∣reorder H:=by
  intro t
  have u:=Polynomial.natDegree_le_of_dvd t (mkk q)
  rw[ehz,ehz] at u
  omega
 have h:0<(reorder R).natDegree:=by rw[ehz];omega
 let p:F ↪ F[X]:=⟨Polynomial.C,Polynomial.C_injective⟩
 let y:F->PowerSeries (F[X]):=fun z=> PowerSeries.C (P z) +
  dhh.als (center (P z) z R) (axs R (P z) z) m
 have s:=u9j.mJq (reorder R) (reorder H)
  (mkj g) h v n l
  (hQZ R n e) (hQZ H l d)
  p S r y (fun z=> (axs R (P z) z)^2)
  (fun z f=> pow_ne_zero _ (c z f))
  (fun z f=> ?_) (fun z f=> ?_)
 ·simpa only[ehz] using s
 ·dsimp only[y,p,Function.Embedding.coeFn_mk]
  rw[← fws]
  exact dvd_trans (pow_dvd_pow _ (w z f)) (epZ R (P z) z m (b z f))
 ·dsimp only[y,p,Function.Embedding.coeFn_mk]
  rw[← fws]
  exact PowerSeries.X_pow_dvd_iff.mpr (k z f)
end ecy
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace hD8
open Polynomial uwZ dhh
variable {B:Type*} [CommRing B]
noncomputable def amE (η:Polynomial B):
  Polynomial (Polynomial B) →+* Polynomial (Polynomial B):=
 Polynomial.compRingHom (Polynomial.X+Polynomial.C η)
lemma iJc (x y:PowerSeries B) (η:Polynomial B) (f:Polynomial (Polynomial B)):
  Ev x y (amE η f)=Ev (x+η.eval₂ PowerSeries.C y) y f:=by
 simp[amE,cun,eval₂_comp,eval₂_add,eval₂_C,eval₂_X]
lemma hRr (η:Polynomial B) (c:η.coeff 0=0)
  (f:Polynomial (Polynomial B)):
  ((amE η f).coeff 0).coeff 0=(f.coeff 0).coeff 0:=by
 induction f using Polynomial.induction_on' with
 | add f g hf hg=> simp[hf,hg]
 | monomial a p=>
   have b:η.eval 0=0:=by simpa only[coeff_zero_eq_eval_zero] using c
   simp[amE,coeff_zero_eq_eval_zero,eval_comp,b,eval_pow,Finsupp.single_apply]
   split_ifs<;>simp[*]
lemma mlR (η:Polynomial B) (f:Polynomial (Polynomial B)):
  amE η (Polynomial.derivative f)=Polynomial.derivative (amE η f):=by
 simp[amE,derivative_comp]
lemma hSj (η:Polynomial B) (a:η.coeff 0=0)
  (f:Polynomial (Polynomial B)):
  ((amE η f).coeff 1).coeff 0=(f.coeff 1).coeff 0:=by
 have h:=hRr η a (Polynomial.derivative f)
 rw[mlR,coeff_derivative,coeff_derivative] at h
 simpa using h
noncomputable def correction (η:Polynomial B) (s:B):PowerSeries B:=
 PowerSeries.C s*PowerSeries.X*η.divX.eval₂ PowerSeries.C (parameter s)
lemma lrD (η:Polynomial B) (s:B):
  PowerSeries.constantCoeff (correction η s)=0:=by
 simp[correction]
lemma lrt (η:Polynomial B) (b:η.coeff 0=0) (s:B):
  PowerSeries.C s*correction η s=η.eval₂ PowerSeries.C (parameter s):=by
 have a:Polynomial.X*η.divX=η:=by
  simpa [b] using Polynomial.X_mul_divX_add η
 conv_rhs=> rw[← a,eval₂_mul,eval₂_X]
 simp only[correction,parameter,pow_two,map_mul]
 ring
lemma iuD (f:Polynomial (Polynomial B)) (y x a:PowerSeries B):
  x-a∣Ev x y f-Ev a y f:=by
 have h:=Polynomial.sub_dvd_eval_sub x a
  (f.map (Polynomial.eval₂RingHom PowerSeries.C y))
 simpa [Polynomial.eval_map,cun] using h
lemma fFM (f:Polynomial (Polynomial B)) (η:Polynomial B)
  (a:η.coeff 0=0) (s:B) (x:PowerSeries B):
  Ev (PowerSeries.C s*(x-correction η s)) (parameter s) (amE η f)=
   Ev (PowerSeries.C s*x) (parameter s) f:=by
 rw[iJc,← lrt η a s]
 rw[mul_sub,sub_add_cancel]
variable [IsDomain B]
lemma ibD {c:B} (b:c≠0) {x:PowerSeries B} {n:ℕ}
  (h:(PowerSeries.X:PowerSeries B)^n∣PowerSeries.C c*x):
  (PowerSeries.X:PowerSeries B)^n∣x:=by
 rw[PowerSeries.X_pow_dvd_iff] at h ⊢
 intro k d
 have a:=h k d
 rw[PowerSeries.coeff_C_mul] at a
 exact(mul_eq_zero.mp a).resolve_left b
lemma lrs (f:Polynomial (Polynomial B)) (η:Polynomial B)
  (a:η.coeff 0=0) (s:B) (c:s≠0) (m:ℕ)
  (b:(f.coeff 0).coeff 0=0) (rR:(f.coeff 1).coeff 0=s):
  let x:=iter (red f s) m-correction η s
  (PowerSeries.X:PowerSeries B)^(m+1) ∣
   x+Ev x PowerSeries.X (red (amE η f) s):=by
 dsimp only
 apply ibD (pow_ne_zero 2 c)
 rw[← fTR (amE η f) s
  (by rw[hRr η a,b]) (by rw[hSj η a,rR])]
 change PowerSeries.X^(m+1) ∣
  Ev (PowerSeries.C s*(iter (red f s) m-correction η s)) (parameter s) (amE η f)
 rw[fFM f η a s]
 exact fAl f s m b rR
lemma lsh (f:Polynomial (Polynomial B)) (η:Polynomial B)
  (b:η.coeff 0=0) (s:B) (c:s≠0) (m:ℕ)
  (a:(f.coeff 0).coeff 0=0) (rR:(f.coeff 1).coeff 0=s):
  (PowerSeries.X:PowerSeries B)^(m+1) ∣
   (iter (red f s) m-correction η s)-iter (red (amE η f) s) m:=by
 apply lMs (red (amE η f) s) (fuG _ _) m
 ·simp[dhM _ (djD f s),lrD]
 ·exact dhM _ (djD _ _) m
 ·exact lrs f η b s c m a rR
 ·exact hyP _ (djD _ _) (fuG _ _) m
lemma lZc (f H:Polynomial (Polynomial B)) (η:Polynomial B)
  (a:η.coeff 0=0) (s:B) (e:s≠0) (m:ℕ)
  (b:(f.coeff 0).coeff 0=0) (rR:(f.coeff 1).coeff 0=s):
  (PowerSeries.X:PowerSeries B)^(m+1) ∣
   LS f s m H-LS (amE η f) s m (amE η H):=by
 have c:=dvd_mul_of_dvd_right (lsh f η a s e m b rR)
  (PowerSeries.C s)
 rw[mul_sub] at c
 have d:=dvd_trans c (iuD (amE η H) (parameter s) _ _)
 rw[fFM H η a s] at d
 exact d
lemma lp5 (f H:Polynomial (Polynomial B)) (η:Polynomial B)
  (b:η.coeff 0=0) (s:B) (c:s≠0) (m ρ:ℕ) (d:ρ≤m)
  (a:(f.coeff 0).coeff 0=0) (rR:(f.coeff 1).coeff 0=s):
  PowerSeries.coeff ρ (LS f s m H)=
   PowerSeries.coeff ρ (LS (amE η f) s m (amE η H)):=by
 have h:=PowerSeries.X_pow_dvd_iff.mp (lZc f H η b s c m a rR) ρ (by omega)
 simpa only[map_sub,sub_eq_zero] using h
lemma lYY {G:arB B} {L N:ℤ}
  (f H:Polynomial (Polynomial B)) (η:Polynomial B) (e:η.coeff 0=0)
  (s:B) (k:s≠0) (m ρ:ℕ) (g:ρ≤m)
  (c:(f.coeff 0).coeff 0=0) (rR:(f.coeff 1).coeff 0=s)
  (d:G.mem L s)
  (j: ∀ a b:ℕ,G.mem (1+L-a) (((amE η f).coeff a).coeff b))
  (h: ∀ a b:ℕ,G.mem (N-a) (((amE η H).coeff a).coeff b)):
  G.mem (N+2*L*ρ) (PowerSeries.coeff ρ (LS f s m H)):=by
 rw[lp5 f H η e s k m ρ g c rR]
 exact fTH (u:=1) d (by simpa using j) (by simpa using h) m ρ
end hD8
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ecz
open Polynomial uwZ ukO hD8
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def dzW (z:F):F[X] →+* Polynomial (Polynomial F):=
 Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
  (Polynomial.X+Polynomial.C (Polynomial.C z))
noncomputable def epq (x:F) (Δ:F[X]) (z:F):Tri →+* Tri:=
 Polynomial.eval₂RingHom (R:=Polynomial (Polynomial F)) (S:=Tri)
  (Polynomial.eval₂RingHom (R:=Polynomial F) (S:=Tri)
   (Polynomial.C.comp (dzW z))
   (Polynomial.C (Polynomial.C ((Polynomial.X:F[X])-Polynomial.C x))))
  (Polynomial.X+Polynomial.C (Polynomial.C Δ))
lemma l7T (π:F[X]) (n:ℤ) (a:n≤0) (p:Polynomial (Polynomial F)):
  ((arB.ord π).poly 0).mem n p:=by
 intro b
 change π^(n-b*0).toNat∣p.coeff b
 simp[Int.toNat_eq_zero.mpr a]
lemma l0r (S:Tri) (x z:F) (Δ:F[X]) (μ:ℕ)
  (g: ∀ a b,a+b<μ->(S.coeff b).coeff a=0)
  (e:Polynomial.X-Polynomial.C x∣Δ):
  (((arB.ord (Polynomial.X-Polynomial.C x)).poly 0).poly 1).mem μ
   (epq x Δ z S):=by
 let π:F[X]:=Polynomial.X-Polynomial.C x
 let G:=((arB.ord π).poly 0).poly 1
 have f:(arB.ord π).mem 1 π:=by simp[arB.ord]
 have c:(arB.ord π).mem 1 Δ:=by simpa [arB.ord,π] using e
 apply arB.eval₂_mem G _ S
  (G.add_mem (arB.gaO _ _) (arB.b2m (arB.b2m c)))
 intro b
 apply arB.eval₂_mem G _ (S.coeff b)
  (arB.b2m (arB.b2m f))
 intro a
 by_cases d:a+b<μ
 ·rw[g a b d,map_zero]
  exact G.zero_mem _
 ·apply arB.b2m
  apply l7T
  push_cast
  omega
noncomputable def cbu (y:F[X]) (z:F):Polynomial (Polynomial F):=
 dzW z y-Polynomial.C (Polynomial.C (y.eval z))
lemma hIN (y:F[X]) (z:F):(cbu y z).coeff 0=0:=by
 induction y using Polynomial.induction_on' with
 | add p q hp hq=> simp[cbu,map_add] at hp hq ⊢;linear_combination hp+hq
 | monomial a c=>
   simp[cbu,dzW,coeff_zero_eq_eval_zero,eval₂_monomial,
    eval_pow,eval_mul]
lemma l0s (R:Tri) (x z:F) (P y:F[X]):
  epq x (P-Polynomial.C (y.eval z)) z (Fa.ad8 R x y)=
   amE (cbu y z) (center P z R):=by
 induction R using Polynomial.induction_on' with
 | add R S hR hS=>
   simpa [Fa.ad8,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (· + ·) hR hS
 | monomial j p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=>
     simpa [Fa.ad8,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (· + ·) hp hq
   | monomial a p=>
     induction p using Polynomial.induction_on' with
     | add p q hp hq=>
       simpa [Fa.ad8,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (· + ·) hp hq
     | monomial b c=>
       simp[epq,Fa.ad8,Polynomial.Bivariate.shift,
        amE,center,aLz,reorder,dzW,cbu,
        Polynomial.Bivariate.swap_monomial_monomial,Polynomial.taylor_apply,
        Polynomial.eval₂_pow,Polynomial.eval₂_add,
        Polynomial.eval₂_mul,Polynomial.eval₂_monomial]
       simp only[← C_mul_X_pow_eq_monomial,map_mul,map_pow]
       ring
lemma fvI (R:Tri) (x z:F) (P y:F[X]) (μ:ℕ)
  (e:Fa.ahY R x y μ) (c:P.eval x=y.eval z) (a b:ℕ):
  (arB.ord (Polynomial.X-Polynomial.C x)).mem ((μ:ℤ)-a)
   (((amE (cbu y z) (center P z R)).coeff a).coeff b):=by
 have d:Polynomial.X-Polynomial.C x∣P-Polynomial.C (y.eval z):=by
  rw[Polynomial.dvd_iff_isRoot]
  simp[Polynomial.IsRoot,c]
 have h:=l0r (Fa.ad8 R x y) x z
  (P-Polynomial.C (y.eval z)) μ e d
 rw[l0s] at h
 simpa [arB.poly] using h a b
lemma hTK (R H:Tri) (x z:F) (P y:F[X]) (μ ν m ρ:ℕ)
  (n:1≤μ) (o:ρ≤m)
  (p:Fa.ahY R x y μ) (q:Fa.ahY H x y ν)
  (c:P.eval x=y.eval z) (d:BCHKSSubstitutionVanish.triEval R z P=0)
  (t:axs R P z≠0):
  (Polynomial.X-Polynomial.C x)^(ν+2*ρ*(μ-1)) ∣
   PowerSeries.coeff ρ (aGH R P z m H):=by
 let π:F[X]:=Polynomial.X-Polynomial.C x
 let f:=center P z R
 let η:=cbu y z
 have l:η.coeff 0=0:=hIN y z
 have e:(f.coeff 0).coeff 0=0:=by
  rw[ed7];exact d
 have g:(f.coeff 1).coeff 0=axs R P z:=ed6 R P z
 have k:(arB.ord π).mem ((μ:ℤ)-1) (axs R P z):=by
  have h:=fvI R x z P y μ p c 1 0
  rw[hSj _ (hIN y z),ed6] at h
  exact h
 have j:=lYY (G:=arB.ord π) (L:=(μ:ℤ)-1) (N:=ν)
  f (center P z H) η l (axs R P z) t m ρ o e g k
  (fun a b=> by
   rw[show (1:ℤ)+((μ:ℤ)-1)-a=μ-a by ring]
   exact fvI R x z P y μ p c a b)
  (fvI H x z P y ν q c)
 change π^((ν:ℤ)+2*((μ:ℤ)-1)*ρ).toNat∣_ at j
 have r:((ν:ℤ)+2*((μ:ℤ)-1)*ρ).toNat=ν+2*ρ*(μ-1):=by
  have s:(ν:ℤ)+2*((μ:ℤ)-1)*ρ=(ν+2*ρ*(μ-1):ℕ):=by
   rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub n]
   push_cast
   ring
  rw[s,Int.toNat_natCast]
 rw[r] at j
 exact j
lemma mLD (R H G:Tri) (x z:F) (P y:F[X]) (μ ν m ρ:ℕ)
  (g:1≤μ) (h:ρ≤m)
  (k:Fa.ahY R x y μ)
  (d:Fa.ahY (H+R*G) x y ν)
  (c:P.eval x=y.eval z) (a:BCHKSSubstitutionVanish.triEval R z P=0)
  (l:axs R P z≠0):
  (Polynomial.X-Polynomial.C x)^(ν+2*ρ*(μ-1)) ∣
   PowerSeries.coeff ρ (aGH R P z m H):=by
 have j:=hTK R (H+R*G) x z P y μ ν m ρ g h k d c a l
 have e:(PowerSeries.X:PowerSeries (F[X]))^(m+1)∣aGH R P z m (R*G):=by
  rw[map_mul]
  exact dvd_mul_of_dvd_left (epZ R P z m a) _
 have b:=PowerSeries.X_pow_dvd_iff.mp e ρ (by omega)
 have f:aGH R P z m (H+R*G)=aGH R P z m H+aGH R P z m (R*G):=
  (aGH R P z m).map_add H (R*G)
 rw[f,map_add,b,add_zero] at j
 exact j
end ecz
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace hD9
open Polynomial ukO ecy ecz BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => Fe.Gl.tG
lemma lP0 (A:Finset ι) (ν μ:ι->ℕ) (W w D ρ:ℕ)
  (a:2*(ρ:ℤ)*((w:ℤ)-D - ∑ i∈A,((μ i-1:ℕ):ℤ)) <
   (∑ i∈A,(ν i:ℤ))-W):
  (W:ℤ)+2*((w:ℤ)-D)*ρ <
   ∑ i∈A,((ν i+2*ρ*(μ i-1):ℕ):ℤ):=by
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,
  ← Finset.mul_sum]
 nlinarith
lemma fwg (R H:Tri) (o:Irreducible R)
  (C:H≠0) (f:H.natDegree<R.natDegree)
  (D w W s e m:ℕ) (u:wd R D≤w) (t:wd H D≤W)
  (k: ∀ j a,((R.coeff j).coeff a).natDegree≤s)
  (h: ∀ j a,((H.coeff j).coeff a).natDegree≤e)
  (ω:ι ↪ F) (y:ι->F[X]) (μ ν:ι->ℕ) (G:ι->Tri)
  (S:Finset F) (P:F->F[X]) (A:F->Finset ι) (r:F->ℕ)
  (E: ∀ z∈S,(P z).natDegree≤D)
  (b: ∀ z∈S,triEval R z (P z)=0)
  (c: ∀ z∈S,axs R (P z) z≠0)
  (B: ∀ z∈S,r z≤m+1)
  (v: ∀ z∈S,∀ i∈A z,1≤μ i)
  (l: ∀ z∈S,∀ i∈A z,Fa.ahY R (ω i) (y i) (μ i))
  (n: ∀ z∈S,∀ i∈A z,Fa.ahY (H+R*G i) (ω i) (y i) (ν i))
  (d: ∀ z∈S,∀ i∈A z,(P z).eval (ω i)=(y i).eval z)
  (I: ∀ z∈S,∀ ρ < r z,
   2*(ρ:ℤ)*((w:ℤ)-D - ∑ i∈A z,((μ i-1:ℕ):ℤ)) <
    (∑ i∈A z,(ν i:ℤ))-W):
  ∑ z∈S,r z≤H.natDegree*s+R.natDegree*e:=by
 apply hTo R H o C f s e k h S P r m b c B
 intro z g ρ x
 have p:ρ≤m:=by have:=B z g;omega
 apply hGq R H (P z) z D w W m ρ u t (E z g)
  ω (A z) (fun i=> ν i+2*ρ*(μ i-1))
 ·intro i q
  exact mLD R H (G i) (ω i) z (P z) (y i) (μ i) (ν i) m ρ
   (v z g i q) p (l z g i q) (n z g i q)
   (d z g i q) (b z g) (c z g)
 ·exact lP0 (A z) ν μ W w D ρ (I z g ρ x)
end hD9
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u9i
open Polynomial ufW Fa Module
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def dih (x:F) (y:F[X]):Tri →ₗ[F] Tri where
 toFun R:=ad8 R x y
 map_add' R H:=by simp[ad8,Polynomial.Bivariate.shift]
 map_smul' a R:=by simp[ad8,Polynomial.Bivariate.shift,Algebra.smul_def]
section Kernel
variable {ι:Type*} [Fintype ι]
noncomputable def constraints (R:Tri) (B:Finset (ℕ × ℕ × ℕ))
  (C T:ι->Finset (ℕ × ℕ × ℕ)) (x:ι->F) (y:ι->F[X]):
  ((B->F) × (∀ i,C i->F)) →ₗ[F] (∀ i,T i->F):=
 LinearMap.pi fun i=>
  let first:((B->F) × (∀ i,C i->F)) →ₗ[F] Tri:=
   (dih (x i) (y i)).comp
    ((aHy B).comp (LinearMap.fst F (B->F) (∀ i,C i->F)))
  let a:((B->F) × (∀ i,C i->F)) →ₗ[F] Tri:=
   (LinearMap.mulLeft F (ad8 R (x i) (y i))).comp
    ((aHy (C i)).comp
     ((LinearMap.proj i:(∀ i,C i->F) →ₗ[F] (C i->F)).comp
      (LinearMap.snd F (B->F) (∀ i,C i->F))))
  (a6r (T i)).comp
   ((first+a):((B->F) × (∀ i,C i->F)) →ₗ[F] Tri)
lemma lNp (R:Tri) (B:Finset (ℕ × ℕ × ℕ))
  (C T:ι->Finset (ℕ × ℕ × ℕ)) (x:ι->F) (y:ι->F[X])
  (b:(∑ i,(T i).card)<B.card + ∑ i,(C i).card)
  (d: ∀ i (c:C i->F),
   a6r (T i) (ad8 R (x i) (y i)*aHy (C i) c)=0->c=0):
  ∃ (c:B->F) (g: ∀ i,C i->F),c≠0 ∧
   ∀ i,a6r (T i) (ad8 (aHy B c) (x i) (y i) +
    ad8 R (x i) (y i)*aHy (C i) (g i))=0:=by
 classical
 have e:finrank F (∀ i,T i->F)<finrank F ((B->F) × (∀ i,C i->F)):=by
  simpa [Module.finrank_prod,Module.finrank_pi_fintype] using b
 have n:=LinearMap.ker_ne_bot_of_finrank_lt
  (f:=constraints R B C T x y) e
 obtain⟨v,l,j⟩:=Submodule.exists_mem_ne_zero_of_ne_bot n
 change constraints R B C T x y v=0 at l
 have h: ∀ i,a6r (T i) (ad8 (aHy B v.1) (x i) (y i) +
   ad8 R (x i) (y i)*aHy (C i) (v.2 i))=0:=
  fun i=> congrFun l i
 refine⟨v.1,v.2, ?_,h⟩
 intro a
 have m:v.2=0:=by
  funext i
  apply d i
  have k:=h i
  rw[a,map_zero,show ad8 0 (x i) (y i)=0 by
   simp[ad8,Polynomial.Bivariate.shift],zero_add] at k
  exact k
 exact j (Prod.ext a m)
end Kernel
lemma lqz (S:Tri) (z:S≠0) (s q d g:ℕ)
  (w:ah1 0 q 1 d S) (C T:Finset (ℕ × ℕ × ℕ))
  (o: ∀ p∈C,p.1+p.2.1<s-api S)
  (r: ∀ p∈C,q*p.2.1+p.2.2≤g)
  (A: ∀ a b l,a+b<s->q*b+l≤d+g->(a,b,l)∈T)
  (c:C->F) (B:a6r T (S*aHy C c)=0):c=0:=by
 classical
 let G:=aHy C c
 have f:G∈supp C:=u6f C c
 by_cases m:G=0
 ·apply eiz C
  simpa [G] using m
 have u:ah1 0 q 1 g G:=by
  intro a b l y
  have n:(a,b,l)∈C:=by
   by_contra k
   exact y (f a b l k)
  simpa using r _ n
 have j:=w.mul u
 have v:S*G≠0:=mul_ne_zero z m
 have D:s≤api (S*G):=by
  apply(u7c v).mpr
  intro a b x
  ext l
  change c3 (S*G) a b l=0
  by_cases n:(a,b,l)∈T
  ·exact congrFun B ⟨(a,b,l),n⟩
  ·by_contra y
   apply n
   apply A a b l x
   simpa using j a b l y
 rw[fUr z m] at D
 have t:=(u7c m).mp (show s-api S≤api G by omega)
 funext p
 have h:=t p.1.1 p.1.2.1 (o p.1 p.2)
 have e:=dhE C c p.1.1 p.1.2.1 p.1.2.2
 rw[dite_eq_left p.2] at e
 have E:c3 G p.1.1 p.1.2.1 p.1.2.2=0:=by simp[c3,h]
 exact e.symm.trans E
end u9i
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uwY
private def tag (b:ℕ):ℕ × ℕ ↪ ℕ × ℕ × ℕ where
 toFun p:=(p.1,b,p.2)
 inj' p r h:=Prod.ext
  (congrArg (fun t:ℕ × ℕ × ℕ=> t.1) h)
  (congrArg (fun t:ℕ × ℕ × ℕ=> t.2.2) h)
def slice (b A L:ℕ):Finset (ℕ × ℕ × ℕ):=
 (Finset.range A ×ˢ Finset.range L).map (tag b)
lemma eqT (b A L a e l:ℕ):
  (a,e,l)∈slice b A L↔e=b/\a<A/\l<L:=by
 simp only[slice,Finset.mem_map,Finset.mem_product,Finset.mem_range]
 constructor
 ·rintro⟨⟨j,k⟩,⟨c,d⟩,g⟩
  have h:=Prod.mk.inj g
  have f:=Prod.mk.inj h.2
  exact⟨f.1.symm,h.1 ▸ c,f.2 ▸ d⟩
 ·rintro⟨rfl,c,d⟩
  exact⟨(a,l),⟨c,d⟩,rfl⟩
lemma ixa (b A L:ℕ):(slice b A L).card=A*L:=by
 simp[slice]
def box (h:ℕ) (A L:ℕ->ℕ):Finset (ℕ × ℕ × ℕ):=
 (Finset.range h).biUnion fun b=> slice b (A b) (L b)
lemma cdL (h:ℕ) (A L:ℕ->ℕ) (a b l:ℕ):
  (a,b,l)∈box h A L↔b<h/\a<A b/\l<L b:=by
 simp only[box,Finset.mem_biUnion,Finset.mem_range,eqT]
 constructor
 ·rintro⟨f,d,g,c,e⟩
  subst f
  exact⟨d,c,e⟩
 ·rintro⟨d,c,e⟩
  exact⟨b,d,rfl,c,e⟩
lemma ar8 (h:ℕ) (A L:ℕ->ℕ):
  (box h A L).card= ∑ b∈Finset.range h,A b*L b:=by
 rw[box,Finset.card_biUnion]
 ·exact Finset.sum_congr rfl fun b _=> ixa b (A b) (L b)
 ·intro b _ d _ g
  apply Finset.disjoint_left.mpr
  rintro⟨a,c,l⟩ j k
  have e:=(eqT b (A b) (L b) a c l).mp j
  have f:=(eqT d (A d) (L d) a c l).mp k
  exact g (e.1.symm.trans f.1)
def aF8 (D W q e h:ℕ):Finset (ℕ × ℕ × ℕ):=
 box h (fun b=> W+1-D*b) (fun b=> e+1-q*b)
lemma ftT (D W q e h a b l:ℕ):
  (a,b,l)∈aF8 D W q e h ↔
   b<h/\a+D*b≤W/\q*b+l≤e:=by
 rw[aF8,cdL]
 omega
lemma lkv (D W q e h:ℕ):
  (aF8 D W q e h).card=
   ∑ b∈Finset.range h,(W+1-D*b)*(e+1-q*b):=ar8 _ _ _
def aM1 (s q e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box s (fun b=> s-b) (fun b=> e+1-q*b)
lemma di2 (s q e a b l:ℕ):
  (a,b,l)∈aM1 s q e↔a+b<s/\q*b+l≤e:=by
 rw[aM1,cdL]
 omega
lemma lkA (s q e:ℕ):
  (aM1 s q e).card= ∑ b∈Finset.range s,(s-b)*(e+1-q*b):=
 ar8 _ _ _
lemma hE8 (D W q e h:ℕ):
  h*(W-h*D)*(e-q*h)≤(aF8 D W q e h).card:=by
 rw[lkv]
 calc
  h*(W-h*D)*(e-q*h)=
    ∑ b∈Finset.range h,(W-h*D)*(e-q*h):=by simp[Nat.mul_assoc]
  _≤_:=by
   apply Finset.sum_le_sum
   intro b c
   have a:b≤h:=Nat.le_of_lt (Finset.mem_range.mp c)
   have d:=Nat.mul_le_mul_left D a
   have f:=Nat.mul_le_mul_left q a
   apply Nat.mul_le_mul
   ·rw[Nat.mul_comm h D]
    omega
   ·omega
end uwY
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ut7
open Polynomial ufW uwZ ukO uwY
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma fwO {T:Finset (ℕ × ℕ × ℕ)} {R:Tri} {α β γ k:ℕ}
  (c:R∈supp T) (d: ∀ p∈T,α*p.1+β*p.2.1+γ*p.2.2≤k):
  ah1 α β γ k R:=by
 intro a b l e
 apply d (a,b,l)
 by_contra f
 exact e (c a b l f)
lemma iCL {R H:Tri} {α β γ k:ℕ}
  (e:ah1 α β γ k R) (d:ah1 α β γ k H):ah1 α β γ k (R+H):=by
 intro a b l f
 by_cases c:c3 R a b l=0
 ·apply d a b l
  simpa [bQr,c] using f
 ·exact e a b l c
lemma hOC (R:Tri) (q e:ℕ):
  ah1 0 q 1 e R↔(((bY0 F).poly 0).poly q).mem e R:=by
 constructor
 ·intro h b a
  by_cases c:(R.coeff b).coeff a=0
  ·exact Or.inl c
  right
  have f:c3 R a b ((R.coeff b).coeff a).natDegree≠0:=by
   simpa [c3] using Polynomial.leadingCoeff_ne_zero.mpr c
  have d:=h a b _ f
  have j:(q:ℤ)*b+((R.coeff b).coeff a).natDegree≤e:=by
   exact_mod_cast (by simpa using d:q*b+((R.coeff b).coeff a).natDegree≤e)
  change (((R.coeff b).coeff a).natDegree:ℤ)≤(e:ℤ)-b*q-a*0
  nlinarith
 ·intro h a b l g
  have c:(R.coeff b).coeff a≠0:=by
   intro c
   simp[c3,c] at g
  have d:=(h b a).resolve_left c
  have f:l≤((R.coeff b).coeff a).natDegree:=Polynomial.le_natDegree_of_ne_zero g
  have m:(l:ℤ)≤((R.coeff b).coeff a).natDegree:=by exact_mod_cast f
  have k:(q:ℤ)*b+l≤e:=by
   change (((R.coeff b).coeff a).natDegree:ℤ)≤(e:ℤ)-b*q-a*0 at d
   nlinarith
  simpa using (show q*b+l≤e by exact_mod_cast k)
lemma uw4 (R:Tri) (x:F) (y:F[X]) (q e:ℕ)
  (a:ah1 0 q 1 e R) (b:y.natDegree≤q):
  ah1 0 q 1 e (Fa.ad8 R x y):=by
 apply(hOC _ q e).mpr
 change (((bY0 F).poly 0).poly q).mem e (aLz (Polynomial.C x) y R)
 apply fRc ((hOC R q e).mp a)
 ·exact Or.inr (by simp)
 ·exact Or.inr (by exact_mod_cast b)
lemma hSF (R:Tri) (D W:ℕ) (d:ah1 1 D 0 W R):
  Fe.Gl.tG R D≤W:=by
 classical
 unfold Fe.Gl.tG
 apply Finset.sup_le
 intro b e
 have c:R.coeff b≠0:=Polynomial.mem_support_iff.mp e
 have a:(R.coeff b).coeff (R.coeff b).natDegree≠0:=by
  simpa using Polynomial.leadingCoeff_ne_zero.mpr c
 obtain⟨l,f⟩:=Polynomial.nonempty_support_iff.mpr a
 have h:=d (R.coeff b).natDegree b l (Polynomial.mem_support_iff.mp f)
 simpa using h
lemma l8r {T:Finset (ℕ × ℕ × ℕ)} {R:Tri} {h:ℕ}
  (c:R≠0) (d:R∈supp T) (e: ∀ p∈T,p.2.1<h):R.natDegree<h:=by
 have b:R.coeff R.natDegree≠0:=by simpa using Polynomial.leadingCoeff_ne_zero.mpr c
 obtain⟨a,f⟩:=Polynomial.nonempty_support_iff.mpr b
 obtain⟨l,g⟩:=Polynomial.nonempty_support_iff.mpr (Polynomial.mem_support_iff.mp f)
 apply e (a,R.natDegree,l)
 by_contra j
 exact(Polynomial.mem_support_iff.mp g) (d a R.natDegree l j)
lemma fng {R:Tri} (D W q e h:ℕ) (f:R≠0)
  (d:R∈supp (aF8 D W q e h)):
  Fe.Gl.tG R D≤W/\R.natDegree<h/\ah1 0 q 1 e R:=by
 refine⟨hSF R D W (fwO d ?_),l8r f d ?_,
  fwO d ?_⟩
 ·rintro⟨a,b,l⟩ c
  simpa using ((ftT D W q e h a b l).mp c).2.1
 ·rintro⟨a,b,l⟩ c
  exact((ftT D W q e h a b l).mp c).1
 ·rintro⟨a,b,l⟩ c
  simpa using ((ftT D W q e h a b l).mp c).2.2
lemma l7d (R:Tri) (s q e:ℕ) (g:ah1 0 q 1 e R)
  (h:a6r (aM1 s q e) R=0):
  ∀ a b,a+b<s->(R.coeff b).coeff a=0:=by
 intro a b c
 ext l
 change c3 R a b l=0
 by_contra f
 have d:=g a b l f
 have j:(a,b,l)∈aM1 s q e:=
  (di2 s q e a b l).mpr ⟨c,by simpa using d⟩
 exact f (congrFun h ⟨(a,b,l),j⟩)
section Inverse
variable {B:Type*} [CommRing B]
lemma fvL (u v:B) (R:Polynomial (Polynomial B)):
  aLz u v (aLz (-u) (-v) R)=R:=by
 have a:(aLz u v).comp (aLz (-u) (-v))=RingHom.id _:=by
  apply Polynomial.ringHom_ext
  ·intro p
   simp[aLz,Polynomial.taylor_taylor]
  ·simp[aLz,Polynomial.taylor_apply]
 exact RingHom.congr_fun a R
end Inverse
end ut7
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u3d
open uwY ufW
def a5A (s h q e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box h (fun _=> s) (fun b=> e+1-q*b)
def cRw (s h q e:ℕ):Finset (ℕ × ℕ × ℕ):=a5A s (h+s) q (e+q*s)
def csD (s q d e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box s (fun _=> s) (fun b=> e+q*s+1-(d+q*b))
lemma mem_input (s h q e a b l:ℕ):
  (a,b,l)∈a5A s h q e↔a<s/\b<h/\q*b+l≤e:=by
 rw[a5A,cdL]
 omega
lemma mem_broad (s h q e a b l:ℕ):
  (a,b,l)∈cRw s h q e↔a<s/\b<h+s/\q*b+l≤e+q*s:=
 mem_input s (h+s) q (e+q*s) a b l
lemma ftU (s q d e a b l:ℕ):
  (a,b,l)∈csD s q d e↔a<s/\b<s/\d+q*b+l≤e+q*s:=by
 rw[csD,cdL]
 omega
lemma fNL (s h q e:ℕ):
  (a5A s h q e).card= ∑ b∈Finset.range h,s*(e+1-q*b):=ar8 _ _ _
variable {F:Type*} [Field F]
end u3d
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace hEb
open Polynomial ufW cfU u3d
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "Frac" => FractionRing (Polynomial F)
end hEb
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace flO
open Polynomial ufW u3d u9n Module
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma mgD (S G:Tri) (s h q d e:ℕ) (y:S.natDegree≤h)
  (x:ah1 0 q 1 d S) (u:G∈supp (csD s q d e))
  (a b l:ℕ) (z:a<s) (o:c3 (S*G) a b l≠0):
  (a,b,l)∈cRw s h q e:=by
 classical
 by_contra j
 apply o
 rw[f8A]
 refine Finset.sum_eq_zero fun c m=> Finset.sum_eq_zero fun f A=>
  Finset.sum_eq_zero fun g n=> ?_
 by_cases r:c3 S f.1 c.1 g.1=0
 ·simp[r]
 by_cases t:c3 G f.2 c.2 g.2=0
 ·simp[t]
 have k:S.coeff c.1≠0:=by
  intro H
  simp[c3,H] at r
 have C:c.1≤h:=(Polynomial.le_natDegree_of_ne_zero k).trans y
 have p:(f.2,c.2,g.2)∈csD s q d e:=by
  by_contra p
  exact t (u f.2 c.2 g.2 p)
 have v:=(ftU s q d e f.2 c.2 g.2).mp p
 have w:=x f.1 c.1 g.1 r
 have B:=Finset.HasAntidiagonal.mem_antidiagonal.mp m
 have D:=Finset.HasAntidiagonal.mem_antidiagonal.mp n
 have E:(a,b,l)∈cRw s h q e:=by
  apply(mem_broad s h q e a b l).mpr
  refine⟨z,by omega, ?_⟩
  rw[← B,← D]
  nlinarith only[w,v.2.2]
 exact False.elim (j E)
noncomputable def quotientMap (s:ℕ) (S:Tri) (a:Finset (ℕ × ℕ × ℕ)):
  supp (F:=F) a →ₗ[F] (Tri ⧸ brL s S):=
 (Ideal.Quotient.mkₐ F (brL s S)).toLinearMap.domRestrict (supp a)
end flO
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower
namespace dhi
open Polynomial ufW cfU u3d u9n flO hEb Module
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma inO (G:Tri) (s h q e:ℕ) (d:G∈supp (a5A s h q e)):
  (Polynomial.X:Tri)^s*G∈supp (cRw s h q e):=by
 intro a b l c
 unfold c3
 rw[Polynomial.coeff_X_pow_mul']
 split_ifs with f
 ·apply d a (b-s) l
  intro k
  have j:=(mem_input s h q e a (b-s) l).mp k
  apply c
  apply(mem_broad s h q e a b l).mpr
  refine⟨j.1,by omega, ?_⟩
  have g:q*b=q*(b-s)+q*s:=by
   rw[← Nat.mul_add,Nat.sub_add_cancel f]
  omega
 ·simp
noncomputable def phi (S:Tri) (s h q e:ℕ):
  supp (F:=F) (a5A s h q e) →ₗ[F] (Tri ⧸ brL s S):=
 (Ideal.Quotient.mkₐ F (brL s S)).toLinearMap.comp
  ((LinearMap.mulLeft F ((Polynomial.X:Tri)^s)).comp (supp (a5A s h q e)).subtype)
end dhi
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace hEa
open ufW cfU u3d dhi Module
lemma lXV (s h q e:ℕ):(a5A s h q e).card≤s*h*(e+1):=by
 rw[fNL]
 calc
  _ ≤ ∑ _∈Finset.range h,s*(e+1):=
    Finset.sum_le_sum fun _ _=> Nat.mul_le_mul_left s (Nat.sub_le _ _)
  _=_:=by simp[Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
end hEa
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u9l
open Polynomial ufW Fa ukO ut7 uwY
 u9n u3d dhi Module
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def c1t (x:F):Tri:=
 Polynomial.C (Polynomial.X-Polynomial.C (Polynomial.C x))
noncomputable def cB0 (y:F[X]):Tri:=
 Polynomial.X-Polynomial.C (Polynomial.C y)
def dy8 (R H:Tri) (x:F) (y:F[X]) (s:ℕ):Prop:=
 ∃ A B:Tri,cB0 y^s*H=c1t x^s*A+R*B
lemma egk (R:Tri) (x:F) (y:F[X]):
  (ad8 R x y).natDegree≤R.natDegree:=by
 change (Polynomial.map _ (Polynomial.taylor _ R)).natDegree≤R.natDegree
 exact Polynomial.natDegree_map_le.trans_eq (Polynomial.natDegree_taylor R _)
noncomputable def restriction (x:F) (y:F[X]) (D W q e h s:ℕ):
  supp (F:=F) (aF8 D W q e h) →ₗ[F] supp (F:=F) (a5A s h q e):=
 LinearMap.codRestrict (supp (a5A s h q e))
  ((jS (a5A s h q e)).comp
   ((u9i.dih x y).comp (supp (aF8 D W q e h)).subtype))
  (fun H=> f1M _ _)
lemma mmQ (x:F) (y:F[X]) (D W q e h s:ℕ)
  (p:y.natDegree≤q) (H:Tri) (k:H∈supp (aF8 D W q e h)):
  ∀ a b l,a<s->c3 (ad8 H x y) a b l≠0 →
   (a,b,l)∈a5A s h q e:=by
 intro a b l m d
 have f:H≠0:=by
  intro g
  simp[g,ad8,Polynomial.Bivariate.shift,c3] at d
 have j:=fng D W q e h f k
 have o:=uw4 H x y q e j.2.2 p a b l d
 have c:(ad8 H x y).coeff b≠0:=by
  intro g
  simp[c3,g] at d
 have n:=(Polynomial.le_natDegree_of_ne_zero c).trans (egk H x y)
 exact(mem_input s h q e a b l).mpr ⟨m,n.trans_lt j.2.1,by simpa using o⟩
lemma mky (R H:Tri) (x:F) (y:F[X]) (s:ℕ)
  (e:(Polynomial.X:Tri)^s*ad8 H x y∈brL s (ad8 R x y)):
  dy8 R H x y s:=by
 obtain⟨A,B,c⟩:=Ideal.mem_span_pair.mp e
 let a:=aLz (-(Polynomial.C x)) (-y)
 have d (G:Tri):a (ad8 G x y)=G:=by
  change aLz (-(Polynomial.C x)) (-y) (aLz (Polynomial.C x) y G)=G
  simpa [a] using fvL (-(Polynomial.C x)) (-y) G
 have g:a (U:Tri)=c1t x:=by
  simp[a,U,c1t,aLz,Polynomial.taylor_apply,sub_eq_add_neg]
 have f:a (Polynomial.X:Tri)=cB0 y:=by
  simp[a,cB0,aLz,Polynomial.taylor_apply,sub_eq_add_neg]
 have b:=congrArg a c
 simp only[map_add,map_mul,map_pow,d,g,f] at b
 exact⟨a A,a B,by simpa only[mul_comm] using b.symm⟩
end u9l
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace hCK
open Polynomial ukO u9l BCHKSSubstitutionVanish
section Cancellation
variable {B:Type*} [CommRing B] [IsDomain B]
lemma ljr (π:B) (k:Prime π) (s m:ℕ)
  (g h:PowerSeries B) (b: ¬ π∣PowerSeries.constantCoeff g)
  (a: ∀ ρ≤m,π^s∣PowerSeries.coeff ρ (g*h)):
  ∀ ρ≤m,π^s∣PowerSeries.coeff ρ h:=by
 classical
 intro ρ
 induction ρ using Nat.strong_induction_on with
 | ind ρ ih=>
  intro e
  have d:π^s ∣ ∑ p∈(Finset.antidiagonal ρ).erase (0,ρ),
    PowerSeries.coeff p.1 g*PowerSeries.coeff p.2 h:=by
   apply Finset.dvd_sum
   intro p j
   obtain⟨f,j⟩:=Finset.mem_erase.mp j
   have o:=Finset.mem_antidiagonal.mp j
   have c:p.2<ρ:=by
    by_contra q
    apply f
    apply Prod.ext<;>omega
   exact dvd_mul_of_dvd_right (ih p.2 c (c.le.trans e)) _
  have l:=a ρ e
  rw[PowerSeries.coeff_mul,
   ← Finset.sum_erase_add _ _ (show (0,ρ)∈Finset.antidiagonal ρ by simp)] at l
  have n:π^s∣PowerSeries.coeff 0 g*PowerSeries.coeff ρ h:=by
   simpa only[add_sub_cancel_left] using dvd_sub l d
  exact k.pow_dvd_of_dvd_mul_left s
   (by simpa only[PowerSeries.coeff_zero_eq_constantCoeff_apply] using b) n
end Cancellation
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma mLF (R:Tri) (P:F[X]) (x z:F) (m:ℕ):
  aGH R P z m (c1t x)=PowerSeries.C (Polynomial.X-Polynomial.C x):=by
 rw[fws]
 simp[c1t,reorder,u9j.bOD,uwZ.Ev,
  Polynomial.Bivariate.swap_Y,Polynomial.Bivariate.swap_C_C]
lemma m0S (P y:F[X]) (z:F):
  triEval (cB0 y) z P=P-Polynomial.C (y.eval z):=by
 simp[cB0,triEval,aqI]
lemma mLE (R H:Tri) (x z:F) (P y:F[X]) (s m ρ:ℕ)
  (b:dy8 R H x y s) (c:P.eval x≠y.eval z)
  (a:triEval R z P=0) (h:ρ≤m):
  (Polynomial.X-Polynomial.C x)^s∣PowerSeries.coeff ρ (aGH R P z m H):=by
 obtain⟨A,B,j⟩:=b
 let π:F[X]:=Polynomial.X-Polynomial.C x
 let g:=aGH R P z m (cB0 y)^s
 have d: ¬ π∣PowerSeries.constantCoeff g:=by
  rw[Polynomial.dvd_iff_isRoot]
  change ¬ Polynomial.eval x (PowerSeries.constantCoeff g)=0
  dsimp[g]
  rw[map_pow,lrI,m0S]
  simpa using pow_ne_zero s (sub_ne_zero.mpr c)
 apply ljr π (Polynomial.prime_X_sub_C x) s m g (aGH R P z m H) d
  (fun k n=> ?_) ρ h
 have e:(PowerSeries.X:PowerSeries (F[X]))^(m+1)∣aGH R P z m (R*B):=by
  rw[map_mul]
  exact dvd_mul_of_dvd_left (epZ R P z m a) _
 have l:=PowerSeries.X_pow_dvd_iff.mp e k (by omega)
 have f:=congrArg (aGH R P z m) j
 rw[map_mul,map_pow,map_add,map_mul,map_pow,mLF] at f
 change g*aGH R P z m H=_ at f
 rw[f,map_add,l,add_zero,← map_pow,PowerSeries.coeff_C_mul]
 exact dvd_mul_right _ _
