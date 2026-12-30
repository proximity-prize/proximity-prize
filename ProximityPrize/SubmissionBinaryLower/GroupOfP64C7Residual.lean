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
def remainderConditions (F:S[X])(d L:S):ℕ->S[X]->Prop
 | 0,_=> True
 | n+1,G=> ∃ q:S,G.coeff 0=L*q /\
   remainderConditions F d L n ((C d*G-F*C q).divX)
lemma uBdq (F:S[X])(d L:S)(b:F.coeff 0=d*L)(n:ℕ)(G:S[X])(h:remainderConditions F d L n G):
  ∃ U V:S[X],C d^n*G=F*U+X^n*V:=by
 induction n generalizing G with
 | zero=> exact ⟨0,G,by simp⟩
 | succ n ih=>
  obtain ⟨q,hq,hrest⟩:=h
  let B:=C d*G-F*C q
  have h0:B.coeff 0=0:=by simp[B,b,hq];ring
  have a:B=X*B.divX:=by
   simpa [h0,mul_comm] using (B.divX_mul_X_add).symm
  obtain ⟨U,V,hUV⟩:=ih B.divX hrest
  refine ⟨C d^n*C q+X*U,V,?_⟩
  calc
   C d^(n+1)*G=C d^n*(F*C q+B):=by dsimp[B];rw[pow_succ];ring
   _=C d^n*(F*C q)+X*(C d^n*B.divX):=by linear_combination C d^n*a
   _=_:=by rw[hUV,pow_succ];ring
lemma miss_dvd {T:Type*} [CommRing T](a:S[X] →+* T)(π:T)(F G:S[X])(d L:S)(e:F.coeff 0=d*L)(n:ℕ)(rows:remainderConditions F d L n G)(f:a F=0)(g:a X=π^2)(i:IsCoprime π (a (C d))):
  π^(2*n)∣a G:=by
 obtain ⟨U,V,h⟩:=uBdq F d L e n G rows;have b:=congrArg a h;simp only[map_mul,map_pow,map_add,f,zero_mul,zero_add,g,<-pow_mul] at b;have c:IsCoprime (π^(2*n)) (a (C d)^n):=i.pow;exact c.dvd_of_dvd_mul_left ⟨_,b⟩
end ProximityPrize.SubmissionBinaryLower.ukL
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ufW
open Polynomial Module
section Coeff
variable {F:Type*} [CommSemiring F]
noncomputable def c3 (f:Polynomial (Polynomial (Polynomial F)))(a b l:ℕ):F :=
 ((f.coeff b).coeff a).coeff l
noncomputable def mono3 (a b l:ℕ):Polynomial (Polynomial (Polynomial F)) :=
 monomial b (monomial a (monomial l 1))
lemma uBWZ (a b l c d g:ℕ) :
  c3 (mono3 (F:=F) a b l) c d g=if a=c/\b=d/\l=g then 1 else 0:=by
 unfold c3 mono3;rw[coeff_monomial,Finsupp.single_apply]
 by_cases f:b=d
 .rw[if_pos f,coeff_monomial,Finsupp.single_apply]
  by_cases e:a=c
  .rw[if_pos e,coeff_monomial,Finsupp.single_apply]
   by_cases h:l=g
   .simp[e,f,h]
   .simp[h]
  .simp[e]
 .simp[f]
lemma c3_add (f g:Polynomial (Polynomial (Polynomial F)))(a b l:ℕ) :
  c3 (f+g) a b l=c3 f a b l+c3 g a b l:=by simp[c3]
lemma uAaB (a b l:ℕ):c3 (0:Polynomial (Polynomial (Polynomial F))) a b l=0:=by simp[c3]
lemma u92 (c:F)(f:Polynomial (Polynomial (Polynomial F)))(a b l:ℕ) :
  c3 (c • f) a b l=c*c3 f a b l:=by simp[c3,Polynomial.coeff_smul]
lemma c3_sum {ι:Type*}(s:Finset ι)(f:ι -> Polynomial (Polynomial (Polynomial F)))(a b l:ℕ):c3 (∑ i∈s,f i) a b l = ∑ i∈s,c3 (f i) a b l:=by simp[c3,finsetSum_coeff]
lemma ext_c3 {f g:Polynomial (Polynomial (Polynomial F))}(h:∀ a b l,c3 f a b l=c3 g a b l) :
  f=g:=by
 ext b a l;exact h a b l
lemma c3_mul (f g:Polynomial (Polynomial (Polynomial F)))(a b l:ℕ) :
  c3 (f*g) a b l = ∑ bb∈Finset.HasAntidiagonal.antidiagonal b,
   ∑ aa∈Finset.HasAntidiagonal.antidiagonal a,∑ ll∈Finset.HasAntidiagonal.antidiagonal l,c3 f aa.1 bb.1 ll.1*c3 g aa.2 bb.2 ll.2:=by
 simp only[c3,coeff_mul,finsetSum_coeff]
end Coeff
section Weight
variable {F:Type*} [CommSemiring F]
def WtLE (α β γ k:ℕ)(f:Polynomial (Polynomial (Polynomial F))):Prop :=
 ∀ a b l,c3 f a b l≠0 -> α*a+β*b+γ*l<=k
lemma WtLE.mul {α β γ k k':ℕ} {f g:Polynomial (Polynomial (Polynomial F))}(c:WtLE α β γ k f)(d:WtLE α β γ k' g):WtLE α β γ (k+k') (f*g):=by
 intro a b l hne
 by_contra hlt
 apply hne;rw[c3_mul]
 refine Finset.sum_eq_zero fun bb hbb=>Finset.sum_eq_zero fun aa haa =>
  Finset.sum_eq_zero fun ll hll=>?_
 simp only[Finset.HasAntidiagonal.mem_antidiagonal] at hbb haa hll
 by_cases h1:c3 f aa.1 bb.1 ll.1=0
 .rw[h1,zero_mul]
 by_cases h2:c3 g aa.2 bb.2 ll.2=0
 .rw[h2,mul_zero]
 exfalso
 have e:=c _ _ _ h1;have h:=d _ _ _ h2;apply hlt;rw[<- hbb,<- haa,<- hll];nlinarith
lemma WtLE.mono {α β γ k k':ℕ} {f:Polynomial (Polynomial (Polynomial F))}(c:WtLE α β γ k f)(d:k<=k'):WtLE α β γ k' f :=
 fun a b l h=>(c a b l h).trans d
end Weight
section Supp
variable {F:Type*} [Field F]
def supp (T:Finset (ℕ × ℕ × ℕ)):Submodule F (Polynomial (Polynomial (Polynomial F))) where
 carrier:={f | ∀ a b l,(a,b,l) ∉ T -> c3 f a b l=0}
 add_mem' hf hg a b l h:=by rw[c3_add,hf a b l h,hg a b l h,add_zero]
 zero_mem' a b l _:=uAaB a b l
 smul_mem' c f hf a b l h:=by rw[u92,hf a b l h,mul_zero]
@[instance_reducible] noncomputable instance (T:Finset (ℕ × ℕ × ℕ)) :
  AddCommGroup (supp (F:=F) T) :=
 @Submodule.addCommGroup F (Polynomial (Polynomial (Polynomial F))) _ _ _ (supp T)
lemma supp_mono {T c:Finset (ℕ × ℕ × ℕ)}(h:T ⊆ c):supp (F:=F) T <= supp c :=
 fun _ hf a b l hn=>hf a b l (fun hm=>hn (h hm))
noncomputable def comb3 (T:Finset (ℕ × ℕ × ℕ)) :
  (T -> F) →ₗ[F] Polynomial (Polynomial (Polynomial F)) :=
 Fintype.linearCombination F (fun q:T=>mono3 (F:=F) q.1.1 q.1.2.1 q.1.2.2)
noncomputable def extr3 (T:Finset (ℕ × ℕ × ℕ)) :
  Polynomial (Polynomial (Polynomial F)) →ₗ[F] (T -> F) where
 toFun f q:=c3 f q.1.1 q.1.2.1 q.1.2.2
 map_add' f g:=by ext q;simp[c3_add]
 map_smul' c f:=by ext q;simp[u92]
lemma uADx (T:Finset (ℕ × ℕ × ℕ))(c:T -> F)(a b l:ℕ) :
  c3 (comb3 T c) a b l=if h:(a,b,l)∈T then c ⟨(a,b,l),h⟩ else 0:=by
 rw[comb3,Fintype.linearCombination_apply,c3_sum];simp only[u92,uBWZ];split_ifs with h
 .rw[Fintype.sum_eq_single ⟨(a,b,l),h⟩]
  .simp
  .intro q hq
   have:¬(q.1.1=a/\q.1.2.1=b/\q.1.2.2=l):=by
    rintro ⟨h1,h2,h3⟩;apply hq;ext<;>simp[h1,h2,h3]
   simp[this]
 .refine Finset.sum_eq_zero fun q _=>?_
  have:¬(q.1.1=a/\q.1.2.1=b/\q.1.2.2=l):=by
   rintro ⟨h1,h2,h3⟩;apply h;have:q.1=(a,b,l):=by ext<;>simp[h1,h2,h3]
   exact this ▸ q.2
  simp[this]
lemma u6f (T:Finset (ℕ × ℕ × ℕ))(c:T -> F):comb3 T c∈supp T:=by
 intro a b l h;rw[uADx,dif_neg h]
lemma uAr8 {T:Finset (ℕ × ℕ × ℕ)} {f:Polynomial (Polynomial (Polynomial F))}(c:f∈supp T):comb3 T (extr3 T f)=f:=by
 refine ext_c3 fun a b l=>?_
 rw[uADx];split_ifs with h
 .rfl
 .exact (c a b l h).symm
lemma uAeJ (T:Finset (ℕ × ℕ × ℕ))(c:T -> F):extr3 T (comb3 T c)=c:=by
 ext q;change c3 (comb3 T c) q.1.1 q.1.2.1 q.1.2.2=c q;rw[uADx,dif_pos q.2]
lemma uAbB (T:Finset (ℕ × ℕ × ℕ)):Function.Injective (comb3 (F:=F) T) :=
 Function.LeftInverse.injective (uAeJ T)
lemma uBCv (T:Finset (ℕ × ℕ × ℕ)):LinearMap.range (comb3 (F:=F) T)=supp T:=by
 ext f;constructor
 .rintro ⟨c,rfl⟩
  exact u6f T c
 .intro a
  exact ⟨_,uAr8 a⟩
lemma uAeY (T:Finset (ℕ × ℕ × ℕ)):finrank F (supp (F:=F) T)=T.card:=by
 rw[<- uBCv,LinearMap.finrank_range_of_inj (uAbB T),
  Module.finrank_fintype_fun_eq_card,Fintype.card_coe]
instance (T:Finset (ℕ × ℕ × ℕ)):Module.Finite F (supp (F:=F) T):=by
 rw[<- uBCv]
 infer_instance
end Supp
end ufW
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower.udC
open Polynomial ufW ukL
open scoped BigOperators
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K]
abbrev Fibre (K:Type*) [Field K]:=Polynomial (Polynomial (Polynomial K))
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Fibre K):=AddMonoidAlgebra.commRing
def box (r w z:ℕ):Finset (ℕ × ℕ × ℕ) :=
 Finset.range (r+1) ×ˢ (Finset.range (w+1) ×ˢ Finset.range (z+1))
def testBox (s J T H i:ℕ):=box (s+3*i) (J+5*i) (T+i*H)
def auxBox (s J T H d i:ℕ):=box (s+3*i) (J+5*i-d) (T+i*H-H)
lemma card_box (r w z:ℕ):(box r w z).card=(r+1)*((w+1)*(z+1)):=by simp[box]
abbrev Aux (K:Type*)(b:ℕ)(B:ℕ -> Finset (ℕ×ℕ×ℕ)) :=
 (i:Fin b) -> (B i.val -> K)
variable {U:Type*} [AddCommGroup U] [Module K U]
noncomputable def divMap : (Fibre K)[X] →ₗ[K] (Fibre K)[X] where
 toFun p:=p.divX
 map_add' _ _:=divX_add
 map_smul' c p:=by apply Polynomial.ext;intro n;simp only[coeff_divX,Polynomial.coeff_smul,RingHom.id_apply]
noncomputable def constMap:Fibre K →ₗ[K] (Fibre K)[X] where
 toFun p:=C p
 map_add' _ _:=map_add _ _ _
 map_smul' c p:=by exact (Polynomial.smul_C c p).symm
noncomputable def constantTerm : (Fibre K)[X] →ₗ[K] Fibre K where
 toFun p:=p.coeff 0
 map_add' _ _:=coeff_add _ _ _
 map_smul' _ _:=Polynomial.coeff_smul _ _ _
noncomputable def layer (F:(Fibre K)[X])(a:Fibre K)(g:U →ₗ[K] (Fibre K)[X])(Q:ℕ -> U →ₗ[K] Fibre K) : ℕ -> U →ₗ[K] (Fibre K)[X]
 | 0=>g
 | i+1=>divMap.comp
   (((LinearMap.mulLeft K (C a)).comp (layer F a g Q i)) -
    ((LinearMap.mulLeft K F).comp (constMap.comp (Q i))))
noncomputable def errorTerm (F:(Fibre K)[X])(a L:Fibre K)(g:U →ₗ[K] (Fibre K)[X])(Q:ℕ -> U →ₗ[K] Fibre K)(i:ℕ) : U →ₗ[K] Fibre K :=
 constantTerm.comp (layer F a g Q i)-(LinearMap.mulLeft K L).comp (Q i)
noncomputable def equations (F:(Fibre K)[X])(a L:Fibre K)(g:U →ₗ[K] (Fibre K)[X])(Q:ℕ -> U →ₗ[K] Fibre K)(b:ℕ)(rows:ℕ -> Finset (ℕ×ℕ×ℕ)) : U →ₗ[K] ((i:Fin b) -> rows i.val -> K) :=
 LinearMap.pi fun i=>(extr3 (rows i.val)).comp (errorTerm F a L g Q i.val)
lemma uAhk (F:(Fibre K)[X])(a L:Fibre K)(g:U →ₗ[K] (Fibre K)[X])(Q:ℕ -> U →ₗ[K] Fibre K)(b:ℕ)(rows:ℕ -> Finset (ℕ×ℕ×ℕ))(u:U)(d:∀ i< b,errorTerm F a L g Q i u∈supp (rows i))(f:equations F a L g Q b rows u=0)(i:ℕ)(c:i< b) :
  ((layer F a g Q i) u).coeff 0=L*(Q i u):=by
 have h:extr3 (rows i) (errorTerm F a L g Q i u)=0:=congrFun f ⟨i,c⟩;have e:=uAr8 (d i c);rw[h,map_zero] at e;exact sub_eq_zero.mp e.symm
lemma uAhl (F:(Fibre K)[X])(a L:Fibre K)(g:U →ₗ[K] (Fibre K)[X])(Q:ℕ -> U →ₗ[K] Fibre K)(b:ℕ)(rows:ℕ -> Finset (ℕ×ℕ×ℕ))(u:U)(c:∀ i< b,errorTerm F a L g Q i u∈supp (rows i))(zero:equations F a L g Q b rows u=0) :
  remainderConditions F a L b (g u):=by
 have go (n i:ℕ) (bound:i+n<= b):remainderConditions F a L n (layer F a g Q i u):=by
  induction n generalizing i with
  | zero=>trivial
  | succ n ih =>
   refine ⟨Q i u,uAhk F a L g Q b rows u c zero i (by omega),?_⟩
   exact ih (i+1) (by omega)
 exact go b 0 (by omega)
lemma uBQc (F:(Fibre K)[X])(a L:Fibre K)(f:L≠0)(g:U →ₗ[K] (Fibre K)[X])(Q:ℕ -> U →ₗ[K] Fibre K)(b:ℕ)(rows:ℕ -> Finset (ℕ×ℕ×ℕ))(u:U)(d:∀ i< b,errorTerm F a L g Q i u∈supp (rows i))(zero:equations F a L g Q b rows u=0)(j:g u=0) :
  ∀ i< b,Q i u=0:=by
 have go (i:ℕ) (hi:i<= b):layer F a g Q i u=0:=by
  induction i with
  | zero=>exact j
  | succ i ih =>
   have e:=ih (by omega)
   have c:=uAhk F a L g Q b rows u d zero i (by omega)
   rw[e,coeff_zero] at c;have h:=(mul_eq_zero.mp c.symm).resolve_left f;change (C a*(layer F a g Q i u)-F*C (Q i u)).divX=0;simp[e,h]
 intro i hi;have c:=uAhk F a L g Q b rows u d zero i hi;rw[go i hi.le,coeff_zero] at c;exact (mul_eq_zero.mp c.symm).resolve_left f
end ProximityPrize.SubmissionBinaryLower.udC
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueF
open Polynomial ufW udC
set_option maxHeartbeats 1200000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
structure Bounds (p:Fibre K)(r w z:ℕ):Prop where
 slope:WtLE 1 0 0 r p
 ordinate:WtLE 0 1 0 w p
 seed:WtLE 0 0 1 z p
lemma in_box (p:Fibre K)(r w z:ℕ):p∈supp (box r w z)↔Bounds p r w z:=by
 constructor
 .intro h
  have c (a b l:ℕ) (hn:c3 p a b l≠0):a<= r/\b<= w/\l<= z:=by
   have g:(a,b,l)∈box r w z:=by
    by_contra ha
    exact hn (h a b l ha)
   simpa [box] using g
  exact ⟨fun a b l h=>by simpa using (c a b l h).1,
   fun a b l h=>by simpa using (c a b l h).2.1,
   fun a b l h=>by simpa using (c a b l h).2.2⟩
 .intro h a b l ha
  by_contra hn
  apply ha;have d:=h.slope a b l hn;have e:=h.ordinate a b l hn;have f:=h.seed a b l hn;simpa [box] using (show a<= r/\b<= w/\l<= z by simp at d e f;exact ⟨d,e,f⟩)
lemma Bounds.mul {p q:Fibre K} {r w z b c d:ℕ}(h:Bounds p r w z)(a:Bounds q b c d):Bounds (p*q) (r+b) (w+c) (z+d) :=
 ⟨h.slope.mul a.slope,h.ordinate.mul a.ordinate,h.seed.mul a.seed⟩
lemma Bounds.mono {p:Fibre K} {r w z a b c:ℕ}(h:Bounds p r w z)(d:r<= a)(e:w<= b)(f:z<= c):Bounds p a b c :=
 ⟨h.slope.mono d,h.ordinate.mono e,h.seed.mono f⟩
lemma Bounds.sub {p q:Fibre K} {r w z:ℕ}(h:Bounds p r w z)(e:Bounds q r w z) :
  Bounds (p-q) r w z:=by
 apply (in_box _ _ _ _).mp;intro a b l ho;have c:=(in_box _ _ _ _).mpr h a b l ho;have d:=(in_box _ _ _ _).mpr e a b l ho;change ((p.coeff b).coeff a).coeff l=0 at c;change ((q.coeff b).coeff a).coeff l=0 at d;simp only[c3,coeff_sub,c,d,sub_self]
variable {U:Type*} [AddCommGroup U] [Module K U]
lemma covered (F:(Fibre K)[X])(a L:Fibre K)(g:U →ₗ[K] (Fibre K)[X])(Q:ℕ -> U →ₗ[K] Fibre K)(u:U)(c J T H d b:ℕ)(r:H<= T)(s:d<= J)(n:∀ j,Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)(q:Bounds a 0 5 0)(p:Bounds L 0 d H)(o:∀ j,Bounds ((g u).coeff j) (c+3*j) J T)(e:∀ i< b,Bounds (Q i u) (c+3*i) (J+5*i-d) (T+i*H-H)) :
  ∀ i< b,errorTerm F a L g Q i u∈supp (testBox c J T H i):=by
 have f (i:ℕ) (hi:i<= b) (j:ℕ) :
   Bounds ((layer F a g Q i u).coeff j) (c+3*(i+j)) (J+5*i) (T+i*H):=by
  induction i generalizing j with
  | zero=>simpa [layer] using o j
  | succ i ih =>
   have h:=q.mul (ih (by omega) (j+1))
   have k:=(n j).mul (e i (by omega))
   change Bounds (((C a*(layer F a g Q i u)-F*C (Q i u)).divX).coeff j) _ _ _;rw[coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C];apply (h.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)).sub
   apply k.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)
 intro i hi;apply (in_box _ _ _ _).mpr;have l:=f i hi.le 0;have m:=p.mul (e i hi);change Bounds (((layer F a g Q i u).coeff 0)-L*(Q i u)) _ _ _;apply (l.mono (by omega) le_rfl le_rfl).sub
 exact m.mono (by omega) (by omega) (by omega)
end ProximityPrize.SubmissionBinaryLower.ueF
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ufW
open Polynomial
section Order
variable {K:Type*} [CommSemiring K]
def OrdAtLeast (k:ℕ)(f:Polynomial (Polynomial K)):Prop:=
 ∀ a b,a+b<k->(f.coeff b).coeff a=0
lemma uCcq {k l:ℕ} {f g:Polynomial (Polynomial K)}(c:OrdAtLeast k f)(d:OrdAtLeast l g):OrdAtLeast (k+l) (f*g):=by
 intro a b hab;rw[coeff_mul,finsetSum_coeff];refine Finset.sum_eq_zero fun ij hij=> ?_
 rw[coeff_mul];refine Finset.sum_eq_zero fun aa haa=> ?_
 simp only[Finset.HasAntidiagonal.mem_antidiagonal] at hij haa
 by_cases h1:aa.1+ij.1<k
 .rw[c _ _ h1,zero_mul]
 .rw[d _ _ (by omega),mul_zero]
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
namespace P64C7
open Polynomial ufW
variable {K:Type*} [CommRing K]
end P64C7
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7
open Polynomial ufW Module
variable {K:Type*} [Field K]
section Quot
variable (s μ:ℕ)(S:Polynomial (Polynomial K))
end Quot
end P64C7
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
noncomputable def cut (T:Finset (ℕ × ℕ × ℕ)):Tri →ₗ[F] Tri:=
 (comb3 T).comp (extr3 T)
lemma c3_cut (T:Finset (ℕ × ℕ × ℕ))(R:Tri)(a b l:ℕ):
  c3 (cut T R) a b l=if (a,b,l)∈T then c3 R a b l else 0:=by
 classical
 rw[cut,LinearMap.comp_apply,uADx];split_ifs<;>rfl
lemma cut_mem (T:Finset (ℕ × ℕ × ℕ))(R:Tri):cut T R∈supp T:=
 u6f T (extr3 T R)
lemma U_pow_dvd_iff (s:ℕ)(R:Tri):
  U^s∣R↔∀ a b,a<s->(R.coeff b).coeff a=0:=by
 rw[U,<- Polynomial.C_pow,Polynomial.C_dvd_iff_dvd_coeff];constructor
 .intro h a b ha
  exact Polynomial.X_pow_dvd_iff.mp (h b) a ha
 .intro h b
  exact Polynomial.X_pow_dvd_iff.mpr (fun a ha=> h a b ha)
lemma uCAc (s:ℕ)(T:Finset (ℕ × ℕ × ℕ))(R:Tri)(e: ∀ p∈T,p.1<s)(d:R∈supp T)(f:U^s∣R):R=0:=by
 ext b a l
 by_cases c:a<s
 .have g:=(U_pow_dvd_iff s R).mp f a b c
  simp[g]
 .exact d a b l (fun hp=> c (e _ hp))
lemma U_pow_dvd_sub_cut (s:ℕ)(T:Finset (ℕ × ℕ × ℕ))(R:Tri)(d: ∀ a b l,a<s->c3 R a b l≠0->(a,b,l)∈T):
  U^s∣R-cut T R:=by
 classical
 apply (U_pow_dvd_iff s _).mpr;intro a b ha;ext l;change c3 (R-cut T R) a b l=0
 have hc:c3 (R-cut T R) a b l=c3 R a b l-c3 (cut T R) a b l:=by
  simp[c3]
 rw[hc,c3_cut]
 by_cases c:(a,b,l)∈T
 .simp[c]
 .have e:c3 R a b l=0:=by
   by_contra hn
   exact c (d a b l ha hn)
  simp[c,e]
lemma prime_U:Prime (U:Tri):=
 Polynomial.prime_C_iff.mpr Polynomial.prime_X
lemma not_U_dvd (S:Tri)(a:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0): ¬ U∣S:=by
 intro d;apply a;refine Polynomial.ext_iff.2 fun b=> ?_
 have c:=(Polynomial.C_dvd_iff_dvd_coeff _ S).mp d b;have e:=Polynomial.X_dvd_iff.mp c;simpa using e
noncomputable def multipleMap (S:Tri)(a b:Finset (ℕ × ℕ × ℕ)):
  supp (F:=F) b →ₗ[F] supp (F:=F) a:=
 LinearMap.codRestrict (supp a)
  ((cut a).comp ((LinearMap.mulLeft F S).comp (supp b).subtype))
  (fun G=> cut_mem a (S*G.1))
lemma uCY4 (S:Tri)(a b:Finset (ℕ × ℕ × ℕ))(G:supp (F:=F) b):
  (multipleMap S a b G).1=cut a (S*G.1):=rfl
lemma uCY2 (S:Tri)(s:ℕ)(c d:Finset (ℕ × ℕ × ℕ))(g:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0)
  (hMT: ∀ p∈d,p.1<s)
  (hcover: ∀ G∈supp (F:=F) d,∀ a b l,
   a<s->c3 (S*G) a b l≠0->(a,b,l)∈c):
  Function.Injective (multipleMap S c d):=by
 apply (injective_iff_map_eq_zero (multipleMap S c d)).mpr;intro G hG;apply Subtype.ext;have hc:cut c (S*G.1)=0:=congrArg Subtype.val hG;have e:=U_pow_dvd_sub_cut s c (S*G.1) (hcover G.1 G.2);rw[hc,sub_zero] at e;have f:U^s∣G.1:=prime_U.pow_dvd_of_dvd_mul_left s (not_U_dvd S g) e;exact uCAc s d G.1 hMT G.2 f
noncomputable def residualIdeal (s:ℕ)(S:Tri):Ideal Tri:=
 Ideal.span {U^s,S}
lemma uBEn (s:ℕ)(S:Tri):U^s∈residualIdeal s S:=
 Ideal.subset_span (by simp)
lemma uDHc (s:ℕ)(S:Tri):S∈residualIdeal s S:=
 Ideal.subset_span (by simp)
lemma uCY3 (S:Tri)(s:ℕ)(c d:Finset (ℕ × ℕ × ℕ))(e: ∀ G∈supp (F:=F) d,∀ a b l,
   a<s->c3 (S*G) a b l≠0->(a,b,l)∈c) (G:supp (F:=F) d):
  (multipleMap S c d G).1∈residualIdeal s S:=by
 have g:S*G.1∈residualIdeal s S:=Ideal.mul_mem_right _ _ (uDHc s S);obtain ⟨Q,hQ⟩:=U_pow_dvd_sub_cut s c (S*G.1) (e G.1 G.2)
 have f:S*G.1-cut c (S*G.1)∈residualIdeal s S:=by
  rw[hQ];exact Ideal.mul_mem_right _ _ (uBEn s S)
 have h:=sub_mem g f;simpa only [uCY4,sub_sub_cancel] using h
end u9n
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uwZ
open PowerSeries
structure Grading (B:Type*) [CommRing B] where
 mem:ℤ->B->Prop
 zero_mem: ∀ n,mem n 0
 add_mem: ∀ {n:ℤ} {x y:B},mem n x->mem n y->mem n (x+y)
 neg_mem: ∀ {n:ℤ} {x:B},mem n x->mem n (-x)
 mul_mem: ∀ {n m:ℤ} {x y:B},mem n x->mem m y->mem (n+m) (x*y)
 one_mem:mem 0 1
variable {B:Type*} [CommRing B]
namespace Grading
variable (G:Grading B)
lemma congr_mem {n m:ℤ} {x:B}(h:n=m)(a:G.mem n x):G.mem m x:=h ▸ a
lemma sum_mem {ι:Type*}(s:Finset ι) {n:ℤ}(f:ι->B)(h: ∀ i∈s,G.mem n (f i)):
  G.mem n (∑ i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=> simpa using G.zero_mem n
 | insert a s ha ih=>
   rw[Finset.sum_insert ha]
   exact G.add_mem (h a (Finset.mem_insert_self _ _))
    (ih fun i hi=> h i (Finset.mem_insert_of_mem hi))
lemma pow_mem {n:ℤ} {x:B}(a:G.mem n x)(k:ℕ):G.mem (k*n) (x^k):=by
 induction k with
 | zero=> simpa using G.one_mem
 | succ k ih=>
   rw[pow_succ];exact G.congr_mem (by push_cast;ring) (G.mul_mem ih a)
def ord (π:B):Grading B where
 mem n x:=π^n.toNat∣x
 zero_mem _:=dvd_zero _
 add_mem h h':=dvd_add h h'
 neg_mem h:=(dvd_neg).mpr h
 mul_mem {n m x y} h h':=by
  refine dvd_trans ?_ (mul_dvd_mul h h');rw[<- pow_add];exact pow_dvd_pow _ (by omega)
 one_mem:=by simp
end Grading
def degGrading (K:Type*) [Field K]:Grading (Polynomial K) where
 mem n p:=p=0\/(p.natDegree:ℤ)<=n
 zero_mem _:=Or.inl rfl
 add_mem {n x y} hx hy:=by
  by_cases hxy:x+y=0
  .exact Or.inl hxy
  right
  rcases hx with rfl | hx
  .rcases hy with rfl | hy
   .simp at hxy
   .simpa using hy
  rcases hy with rfl | hy
  .simpa using hx
  have:=Polynomial.natDegree_add_le x y;omega
 neg_mem {n x} hx:=by
  rcases hx with rfl | hx
  .simp
  .right;simpa using hx
 mul_mem {n m x y} hx hy:=by
  rcases hx with rfl | hx
  .simp
  rcases hy with rfl | hy
  .simp
  right
  have:=Polynomial.natDegree_mul_le (p:=x) (q:=y)
  push_cast
  omega
 one_mem:=Or.inr (by simp)
def Prof (G:Grading B)(α β:ℤ)(g:B⟦X⟧):Prop:=∀ k:ℕ,G.mem (α+β*k) (coeff k g)
namespace Prof
variable {G:Grading B} {α α' β:ℤ} {g g':B⟦X⟧}
lemma congr (h:α=α')(a:Prof G α β g):Prof G α' β g:=h ▸ a
lemma zero:Prof G α β 0:=fun k=> by simpa using G.zero_mem _
lemma neg (a:Prof G α β g):Prof G α β (-g):=fun k=> by
 simpa using G.neg_mem (a k)
lemma sum {ι:Type*}(s:Finset ι)(f:ι->B⟦X⟧)(h: ∀ i∈s,Prof G α β (f i)):
  Prof G α β (∑ i∈s,f i):=fun k=> by
 rw[map_sum];exact G.sum_mem s _ fun i hi=> h i hi k
lemma mul (c:Prof G α β g)(a:Prof G α' β g'):Prof G (α+α') β (g*g'):=fun k=> by
 rw[coeff_mul];refine G.sum_mem _ _ fun p hp=> ?_
 have b:=Finset.HasAntidiagonal.mem_antidiagonal.mp hp;refine G.congr_mem ?_ (G.mul_mem (c p.1) (a p.2));rw[<- b]
 push_cast
 ring
lemma pow (a:Prof G α β g)(n:ℕ):Prof G (n*α) β (g^n):=by
 induction n with
 | zero=>
   intro k;rw[pow_zero,coeff_one];split_ifs with hk
   .subst hk;simpa using G.one_mem
   .exact G.zero_mem _
 | succ n ih=>
   rw[pow_succ];exact (ih.mul a).congr (by push_cast;ring)
lemma C_mem {c:B} {γ:ℤ}(a:G.mem γ c):Prof G γ β (C c):=fun k=> by
 rw[coeff_C];split_ifs with hk
 .subst hk;simpa using a
 .exact G.zero_mem _
lemma X_mem:Prof G (-β) β (X:B⟦X⟧):=fun k=> by
 rw[coeff_X];split_ifs with hk
 .subst hk;simpa using G.one_mem
 .exact G.zero_mem _
end Prof
noncomputable def Ev (x y:B⟦X⟧):Polynomial (Polynomial B) →+* B⟦X⟧ :=
 Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C y) x
lemma Ev_apply (x y:B⟦X⟧)(g:Polynomial (Polynomial B)):
  Ev x y g=g.eval₂ (Polynomial.eval₂RingHom C y) x:=rfl
lemma Ev_eq_sum (x y:B⟦X⟧)(g:Polynomial (Polynomial B))(N:ℕ)(c:g.natDegree<N):
  Ev x y g = ∑ a∈Finset.range N,∑ b∈Finset.range ((g.coeff a).natDegree+1),
   C ((g.coeff a).coeff b)*y^b*x^a:=by
 rw[Ev_apply,Polynomial.eval₂_eq_sum_range' _ c];refine Finset.sum_congr rfl fun a _=> ?_
 rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range,Finset.sum_mul]
lemma Ev_monomial (x y:B⟦X⟧)(a b:ℕ)(c:B):
  Ev x y (Polynomial.monomial a (Polynomial.monomial b c))=C c*y^b*x^a:=by
 simp[Ev_apply,Polynomial.eval₂_monomial]
lemma prof_Ev {G:Grading B} {αx αy β γ:ℤ} {x y:B⟦X⟧}(d:Prof G αx β x)(e:Prof G αy β y)(g:Polynomial (Polynomial B))(c: ∀ a b:ℕ,G.mem (γ-a*αx-b*αy) ((g.coeff a).coeff b)):
  Prof G γ β (Ev x y g):=by
 rw[Ev_eq_sum x y g (g.natDegree+1) (Nat.lt_succ_self _)];refine Prof.sum _ _ fun a _=> Prof.sum _ _ fun b _=> ?_
 exact (((Prof.C_mem (c a b)).mul (e.pow b)).mul (d.pow a)).congr (by ring)
lemma uAcg (x y:B⟦X⟧)(g:Polynomial (Polynomial B))(c:constantCoeff x=0)(d:constantCoeff y=0):constantCoeff (Ev x y g)=(g.coeff 0).coeff 0:=by
 rw[Ev_eq_sum x y g (g.natDegree+1) (Nat.lt_succ_self _),map_sum];rw[Finset.sum_eq_single 0]
 .rw[map_sum,Finset.sum_eq_single 0]
  .simp
  .intro b _ hb
   simp[map_mul,map_pow,d,zero_pow hb]
  .intro h;simp at h
 .intro a _ ha
  rw[map_sum];refine Finset.sum_eq_zero fun b _=> ?_
  simp[map_mul,map_pow,c,zero_pow ha]
 .intro h;simp at h
lemma uBhG (q:Polynomial B)(y:B⟦X⟧)(a:constantCoeff y=0):
  constantCoeff (q.eval₂ C y)=q.coeff 0:=by
 rw[Polynomial.eval₂_eq_sum_range,map_sum,Finset.sum_eq_single 0]
 .simp
 .intro b _ hb
  simp[map_mul,map_pow,a,zero_pow hb]
 .intro h;simp at h
noncomputable def redCoeff (f:Polynomial (Polynomial B))(s:B)(a b:ℕ):B:=
 if 2<=a+2*b then (f.coeff a).coeff b*s^(a+2*b-2) else 0
noncomputable def red (f:Polynomial (Polynomial B))(s:B):Polynomial (Polynomial B):=
 ∑ a∈Finset.range (f.natDegree+2),∑ b∈Finset.range ((f.coeff a).natDegree+1),
  Polynomial.monomial a (Polynomial.monomial b (redCoeff f s a b))
lemma coeff_red (f:Polynomial (Polynomial B))(s:B)(a b:ℕ):
  ((red f s).coeff a).coeff b=redCoeff f s a b:=by
 classical
 simp only[red,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 simp only[apply_ite (fun p:Polynomial B=> p.coeff b),Polynomial.coeff_monomial,Finsupp.single_apply,
  Polynomial.coeff_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
  Finset.mem_range]
 split_ifs with ha hb
 .rfl
 .have:(f.coeff a).coeff b=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp[redCoeff,this]
 .have:f.coeff a=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp[redCoeff,this]
lemma uAHc (f:Polynomial (Polynomial B))(s:B):
  ((red f s).coeff 0).coeff 0=0:=by
 simp[coeff_red,redCoeff]
lemma uAk6 (f:Polynomial (Polynomial B))(s:B):
  ((red f s).coeff 1).coeff 0=0:=by
 simp[coeff_red,redCoeff]
lemma red_spec (f:Polynomial (Polynomial B))(s:B)(e:(f.coeff 0).coeff 0=0)(h10:(f.coeff 1).coeff 0=s)(x y:B⟦X⟧):
  Ev (C s*x) (C (s^2)*y) f=C (s^2)*(x+Ev x y (red f s)):=by
 classical
 rw[Ev_eq_sum _ _ f (f.natDegree+2) (by omega)]
 have d:Ev x y (red f s) = ∑ a∈Finset.range (f.natDegree+2),
   ∑ b∈Finset.range ((f.coeff a).natDegree+1),C (redCoeff f s a b)*y^b*x^a:=by
  simp only[red,map_sum,Ev_monomial]
 rw[d]
 have c: ∀ a b,C ((f.coeff a).coeff b)*(C (s^2)*y)^b*(C s*x)^a =
   C (s^2)*(C (redCoeff f s a b)*y^b*x^a) +
    (if a=1/\b=0 then C (s^2)*x else 0):=by
  intro a b
  by_cases h2:2<=a+2*b
  .have g: ¬ (a=1/\b=0):=by omega
   rw[if_neg g,add_zero,redCoeff,if_pos h2,mul_pow,mul_pow,<- map_pow,<- map_pow,
    <- pow_mul]
   have:s^(2*b)*s^a=s^2*s^(a+2*b-2):=by
    rw[<- pow_add,<- pow_add];congr 1;omega
   calc
    C ((f.coeff a).coeff b)*(C (s^(2*b))*y^b)*(C (s^a)*x^a)
     = C ((f.coeff a).coeff b*(s^(2*b)*s^a))*y^b*x^a:=by
      simp only[map_mul];ring
    _=_:=by rw[this];simp only[map_mul];ring
  .rw[redCoeff,if_neg h2]
   rcases (by omega:(a=0/\b=0)\/(a=1/\b=0)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   .simp[e]
   .simp only[h10,pow_two,map_mul,map_zero,mul_zero,zero_add,true_and,if_true,
     pow_zero,pow_one,mul_one]
    ring
 simp_rw[c,Finset.sum_add_distrib,<- Finset.mul_sum]
 rw[mul_add,add_comm]
 congr 1
 rw[Finset.sum_eq_single 1]
 .simp
 .intro a _ ha
  exact Finset.sum_eq_zero fun b _=> by simp[ha]
 .intro h;simp at h
lemma contract (g:Polynomial (Polynomial B))(j:((g.coeff 1).coeff 0)=0)(y:B⟦X⟧)(l:constantCoeff y=0) {k:ℕ}(m:1<=k) {x a:B⟦X⟧}(h:constantCoeff a=0)(i:(X:B⟦X⟧)^k∣x-a):(X:B⟦X⟧)^(k+1)∣Ev x y g-Ev a y g:=by
 set Gp:Polynomial B⟦X⟧ :=g.map (Polynomial.eval₂RingHom C y) with hGp
 have f: ∀ u,Ev u y g=Gp.eval u:=fun u=> by
  rw[Ev_apply,hGp,Polynomial.eval_map]
 obtain ⟨c,hc⟩:=Polynomial.binomExpansion Gp a (x-a)
 rw[f,f,show x=a+(x-a) by ring,hc]
 have b:(X:B⟦X⟧)∣Gp.derivative.eval a:=by
  rw[X_dvd_iff]
  have h1:constantCoeff (Gp.derivative.eval a) =
    (Gp.derivative.map constantCoeff).eval (constantCoeff a):=by
   rw[Polynomial.eval_map,Polynomial.eval₂_hom]
  rw[h1,h,<- Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map,
   Polynomial.coeff_derivative]
  simp only[hGp,Polynomial.coeff_map,Polynomial.coe_eval₂RingHom]
  rw[map_mul,uBhG _ _ l,j,zero_mul]
 obtain ⟨d,b⟩:=b
 obtain ⟨e,he⟩:=i
 refine ⟨d*e+c*e^2*X^(k-1),?_⟩
 rw[b,he]
 have:(X:B⟦X⟧)^(2*k)=X^(k+1)*X^(k-1):=by
  rw[<- pow_add];congr 1;omega
 calc
  Gp.eval a+X*d*(X^k*e)+c*(X^k*e)^2-Gp.eval a
   = X^(k+1)*(d*e)+c*e^2*X^(2*k):=by ring
  _=_:=by rw[this];ring
noncomputable def iter (g:Polynomial (Polynomial B)):ℕ->B⟦X⟧
 | 0=> 0
 | m+1=> -Ev (iter g m) X g
variable (g:Polynomial (Polynomial B))(h00:(g.coeff 0).coeff 0=0)(h10:(g.coeff 1).coeff 0=0)
include h00
lemma uAET (m:ℕ):constantCoeff (iter g m)=0:=by
 cases m with
 | zero=> simp[iter]
 | succ m=>
   rw[iter,map_neg,uAcg (iter g m) X g (uAET m) (by simp),h00,neg_zero]
include h10
lemma uCPf (m:ℕ):(X:B⟦X⟧)^(m+1)∣iter g (m+1)-iter g m:=by
 induction m with
 | zero=>
   rw[zero_add,pow_one,X_dvd_iff,iter,iter,sub_zero,map_neg,
    uAcg (iter g 0) X g (by simp[iter]) (by simp),h00,neg_zero]
 | succ m ih=>
   have:=contract g h10 X (by simp) (by omega) (uAET g h00 m) ih
   rw[show iter g (m+1+1)-iter g (m+1) =
    -(Ev (iter g (m+1)) X g-Ev (iter g m) X g) by simp only[iter];ring]
   exact (dvd_neg).mpr this
lemma uA0M (m:ℕ):(X:B⟦X⟧)^(m+1)∣iter g m+Ev (iter g m) X g:=by
 have:=uCPf g h00 h10 m;rw[show iter g m+Ev (iter g m) X g = -(iter g (m+1)-iter g m) by simp only[iter];ring]
 exact (dvd_neg).mpr this
omit h00 in
lemma uCAb (m:ℕ) {x a:B⟦X⟧}(h:constantCoeff x=0)(b:constantCoeff a=0)(f:(X:B⟦X⟧)^(m+1)∣x+Ev x X g)(c:(X:B⟦X⟧)^(m+1)∣a+Ev a X g):(X:B⟦X⟧)^(m+1)∣x-a:=by
 have d: ∀ k,1<=k->k<=m+1->(X:B⟦X⟧)^k∣x-a:=by
  intro k hk1 hkm
  induction k with
  | zero=> omega
  | succ k ih=>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    .rw[zero_add,pow_one,X_dvd_iff,map_sub,h,b,sub_zero]
    have e:=contract g h10 X (by simp) hk b (ih hk (by omega))
    have h1:(X:B⟦X⟧)^(k+1)∣x+Ev x X g:=
     dvd_trans (pow_dvd_pow _ hkm) f
    have h2:(X:B⟦X⟧)^(k+1)∣a+Ev a X g:=
     dvd_trans (pow_dvd_pow _ hkm) c
    have:=dvd_sub (dvd_sub h1 h2) e
    rwa [show x+Ev x X g-(a+Ev a X g)-(Ev x X g-Ev a X g)=x-a by ring]
     at this
 exact d (m+1) (by omega) le_rfl
omit h00 h10 in
lemma prof_iter {G:Grading B} {α β:ℤ}(c: ∀ a b:ℕ,G.mem (α-a*α+b*β) ((g.coeff a).coeff b))(m:ℕ):
  Prof G α β (iter g m):=by
 induction m with
 | zero=> exact Prof.zero
 | succ m ih=>
   refine (prof_Ev ih Prof.X_mem g fun a b=> ?_).neg
   exact G.congr_mem (by ring) (c a b)
end uwZ
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uADU
open PowerSeries uwZ
variable {B:Type*} [CommRing B]
noncomputable def flow (f:Polynomial (Polynomial B))(s:B)(m:ℕ):B⟦X⟧ :=
 C s*iter (red f s) m
noncomputable def parameter (s:B):B⟦X⟧ :=C (s^2)*X
noncomputable def jet (f:Polynomial (Polynomial B))(s:B)(m:ℕ):
  Polynomial (Polynomial B) →+* B⟦X⟧ :=Ev (flow f s m) (parameter s)
lemma uBhH (f:Polynomial (Polynomial B))(s:B)(m:ℕ):
  constantCoeff (flow f s m)=0:=by
 simp[flow,uAET _ (uAHc f s)]
lemma uBhJ (s:B):constantCoeff (parameter s)=0:=by simp[parameter]
lemma uBhI (f H:Polynomial (Polynomial B))(s:B)(m:ℕ):
  constantCoeff (jet f s m H)=(H.coeff 0).coeff 0:=
 uAcg _ _ H (uBhH f s m) (uBhJ s)
lemma X_pow_dvd_jet_self (f:Polynomial (Polynomial B))(s:B)(m:ℕ)(a:(f.coeff 0).coeff 0=0)(h10:(f.coeff 1).coeff 0=s):
  (X:B⟦X⟧)^(m+1)∣jet f s m f:=by
 change X^(m+1)∣Ev (C s*iter (red f s) m) (C (s^2)*X) f;rw[red_spec f s a h10]
 exact dvd_mul_of_dvd_right
  (uA0M _ (uAHc f s) (uAk6 f s) m) _
lemma uDGq {G:Grading B} {u v:ℤ} {f:Polynomial (Polynomial B)} {s:B}(d:G.mem v s)(c: ∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b))(a b:ℕ):
  G.mem ((u-v)-a*(u-v)+b*(2*v)) (((red f s).coeff a).coeff b):=by
 rw[coeff_red,redCoeff];split_ifs with h
 .refine G.congr_mem ?_ (G.mul_mem (c a b) (G.pow_mem d (a+2*b-2)))
  rw[Nat.cast_sub h]
  push_cast
  ring
 .exact G.zero_mem _
lemma prof_flow {G:Grading B} {u v:ℤ} {f:Polynomial (Polynomial B)} {s:B}(c:G.mem v s)(d: ∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b))(m:ℕ):
  Prof G u (2*v) (flow f s m):=by
 exact ((Prof.C_mem c).mul (prof_iter (red f s) (uDGq c d) m)).congr (by ring)
lemma uDAL {G:Grading B} {v:ℤ} {s:B}(a:G.mem v s):
  Prof G 0 (2*v) (parameter s):=by
 exact ((Prof.C_mem (G.pow_mem a 2)).mul Prof.X_mem).congr (by ring)
lemma prof_jet {G:Grading B} {u v W:ℤ} {f H:Polynomial (Polynomial B)} {s:B}(c:G.mem v s)(e: ∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b))(d: ∀ a b:ℕ,G.mem (W-a*u) ((H.coeff a).coeff b))(m:ℕ):
  Prof G W (2*v) (jet f s m H):=by
 refine prof_Ev (prof_flow c e m) (uDAL c) H fun a b=> ?_
 simpa using d a b
end uADU
end ProximityPrize.SubmissionBinaryLower
end
end
namespace ProximityPrize.SubmissionBinaryLower
namespace uwZ.Grading
variable {B:Type*} [CommRing B]
open Polynomial
def poly (G:Grading B)(w:ℤ):Grading (Polynomial B) where
 mem n p:=∀ a:ℕ,G.mem (n-a*w) (p.coeff a)
 zero_mem _ a:=by simpa using G.zero_mem _
 add_mem hp hq a:=by simpa using G.add_mem (hp a) (hq a)
 neg_mem hp a:=by simpa using G.neg_mem (hp a)
 mul_mem {n m p q} hp hq a:=by
  rw[Polynomial.coeff_mul];refine G.sum_mem _ _ fun ij hij=> ?_
  have heq:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij;refine G.congr_mem ?_ (G.mul_mem (hp ij.1) (hq ij.2));rw[<- heq]
  push_cast
  ring
 one_mem a:=by
  rw[Polynomial.coeff_one];split_ifs with ha
  .subst a;simpa using G.one_mem
  .exact G.zero_mem _
lemma poly_C {G:Grading B} {w n:ℤ} {c:B}(b:G.mem n c):
  (G.poly w).mem n (Polynomial.C c):=by
 intro a;rw[Polynomial.coeff_C];split_ifs with ha
 .subst a;simpa using b
 .exact G.zero_mem _
lemma poly_X (G:Grading B)(w:ℤ):(G.poly w).mem w Polynomial.X:=by
 intro a;rw[Polynomial.coeff_X];split_ifs with ha
 .subst a;simpa using G.one_mem
 .exact G.zero_mem _
lemma eval₂_mem {A:Type*} [CommRing A](G:Grading B)(f:A →+* B)(p:Polynomial A) {w n:ℤ} {x:B}(c:G.mem w x)(b: ∀ a:ℕ,G.mem (n-a*w) (f (p.coeff a))):
  G.mem n (Polynomial.eval₂ f x p):=by
 rw[Polynomial.eval₂_eq_sum_range];refine G.sum_mem _ _ fun a _=> ?_
 exact G.congr_mem (by ring) (G.mul_mem (b a) (G.pow_mem c a))
lemma comp_mem {G:Grading B} {w n:ℤ} {p q:Polynomial B}(b:(G.poly w).mem n p)(c:(G.poly w).mem w q):
  (G.poly w).mem n (p.comp q):=by
 exact eval₂_mem (G.poly w) Polynomial.C p c (fun a=> poly_C (b a))
lemma taylor_mem {G:Grading B} {w n:ℤ} {p:Polynomial B} {c:B}(b:(G.poly w).mem n p)(a:G.mem w c):
  (G.poly w).mem n (Polynomial.taylor c p):=
 comp_mem b ((G.poly w).add_mem (poly_X G w) (poly_C a))
lemma map_mem {A:Type*} [CommRing A] {G:Grading A} {H:Grading B}(f:A →+* B)(b: ∀ n x,G.mem n x->H.mem n (f x)) {w n:ℤ}
  {p:Polynomial A}(c:(G.poly w).mem n p):
  (H.poly w).mem n (p.map f):=by
 intro a;rw[Polynomial.coeff_map];exact b _ _ (c a)
end uwZ.Grading
namespace u9j
open Polynomial
section Scaling
variable {B:Type*} [CommRing B]
lemma uBd9 (p:B[X])(a:B)(k:ℕ):
  PowerSeries.coeff k (p.eval₂ PowerSeries.C (PowerSeries.C a*PowerSeries.X)) =
   p.coeff k*a^k:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=> simp[hp,hq,add_mul]
 | monomial n c=>
   simp only[eval₂_monomial,mul_pow,<- map_pow,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,coeff_monomial,Finsupp.single_apply]
   by_cases h:n=k
   .subst k;simp
   .simp[h,Ne.symm h]
lemma uCA4 (p:B[X])(z a:B):
  (taylor z p).eval₂ PowerSeries.C (PowerSeries.C a*PowerSeries.X) =
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X):=by
 rw[taylor_apply,eval₂_comp];congr 1;simp[add_comm]
variable [IsDomain B]
lemma uC8k (p:B[X])(z a:B)(d:a≠0)(r:ℕ)(f:(PowerSeries.X:PowerSeries B)^r ∣
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X)):
  (Polynomial.X-C z)^r∣p:=by
 have e:Polynomial.X^r∣taylor z p:=by
  rw[Polynomial.X_pow_dvd_iff];intro k hk;have b:=PowerSeries.X_pow_dvd_iff.mp f k hk;rw[<- uCA4,uBd9] at b;exact (mul_eq_zero.mp b).resolve_right (pow_ne_zero _ d)
 obtain ⟨q,hq⟩:=e;refine ⟨taylor (-z) q,?_⟩;have c:=congrArg (taylor (-z)) hq;simpa [taylor_taylor,taylor_X,sub_eq_add_neg] using c
end Scaling
section Resultant
variable {B:Type*} [CommRing B] [IsDomain B]
noncomputable def curveEval (y:PowerSeries B)(z a:B):
  Polynomial (Polynomial B) →+* PowerSeries B:=
 uwZ.Ev y (PowerSeries.C z+PowerSeries.C a*PowerSeries.X)
omit [IsDomain B] in
lemma uBj3 (p:B[X])(y:PowerSeries B)(z a:B):
  curveEval y z a (C p) =
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X):=by
 simp[curveEval,uwZ.Ev,coe_eval₂RingHom]
lemma uC8l (R H:Polynomial (Polynomial B))(m n:ℕ)(f:R.natDegree<=m)(e:H.natDegree<=n)(d:m≠0\/n≠0)(y:PowerSeries B)(z a:B)(g:a≠0)(r:ℕ)(c:(PowerSeries.X:PowerSeries B)^r∣curveEval y z a R)(b:(PowerSeries.X:PowerSeries B)^r∣curveEval y z a H):
  (Polynomial.X-C z)^r∣Polynomial.resultant R H m n:=by
 obtain ⟨p,q,_,_,hpq⟩:=exists_mul_add_mul_eq_C_resultant R H f e d;apply uC8k _ z a g r;rw[<- uBj3 _ y z a,<- hpq,map_add,map_mul,map_mul];exact dvd_add (dvd_mul_of_dvd_left c _) (dvd_mul_of_dvd_left b _)
variable [UniqueFactorizationMonoid B]
lemma uBEt (R H:Polynomial (Polynomial B))(c:Irreducible R)(l:0<R.natDegree)(e: ¬ R∣H):
  Polynomial.resultant R H R.natDegree H.natDegree≠0:=by
 let A:=Polynomial B;let K:=FractionRing A;have b:Function.Injective (algebraMap A K):=IsFractionRing.injective A K;have a:R.IsPrimitive:=c.isPrimitive (by omega)
 have d:Irreducible (R.map (algebraMap A K)):=
  a.irreducible_iff_irreducible_map_fraction_map.mp c
 have f: ¬ R.map (algebraMap A K)∣H.map (algebraMap A K):=
  fun h=> e (a.dvd_of_fraction_map_dvd_fraction_map h)
 have g:IsCoprime (R.map (algebraMap A K)) (H.map (algebraMap A K)):=by
  by_contra hn
  exact f (d.dvd_iff_not_isCoprime.mpr hn)
 have i:=Polynomial.resultant_ne_zero _ _ g;intro k;have j:=Polynomial.resultant_map_map R H R.natDegree H.natDegree (algebraMap A K);rw[k,map_zero] at j;apply i
 rwa [Polynomial.natDegree_map_eq_of_injective b,
  Polynomial.natDegree_map_eq_of_injective b]
lemma uDg4 {ι:Type*}(R H:Polynomial (Polynomial B))(n:Irreducible R)(o:0<R.natDegree)(m: ¬ R∣H)(e d:ℕ)(l: ∀ j,(R.coeff j).natDegree<=e)(k: ∀ j,(H.coeff j).natDegree<=d)(zs:ι ↪ B)(S:Finset ι)(r:ι->ℕ)(y:ι->PowerSeries B)(a:ι->B)(v: ∀ i∈S,a i≠0)(s: ∀ i∈S,(PowerSeries.X:PowerSeries B)^r i∣curveEval (y i) (zs i) (a i) R)(q: ∀ i∈S,(PowerSeries.X:PowerSeries B)^r i∣curveEval (y i) (zs i) (a i) H):
  ∑ i∈S,r i<=H.natDegree*e+R.natDegree*d:=by
 classical
 let b:=Polynomial.resultant R H R.natDegree H.natDegree
 have p:b≠0:=uBEt R H n o m
 let K:=FractionRing B
 let f:B →+* K:=algebraMap B K
 have g:Function.Injective f:=IsFractionRing.injective B K
 let c:ι ↪ K:=zs.trans ⟨f,g⟩
 have t:b.map f≠0:=(Polynomial.map_ne_zero_iff g).mpr p
 have h: ∀ i∈S,r i<=(b.map f).rootMultiplicity (c i):=by
  intro i hi
  rw[Polynomial.le_rootMultiplicity_iff t]
  have w:=uC8l R H R.natDegree H.natDegree le_rfl le_rfl
   (Or.inl (by omega)) (y i) (zs i) (a i) (v i hi) (r i) (s i hi) (q i hi)
  simpa [b,c] using Polynomial.map_dvd f w
 calc
  ∑ i∈S,r i <= ∑ i∈S,(b.map f).rootMultiplicity (c i):=
    Finset.sum_le_sum h
  _<=(b.map f).natDegree:=uiw.uzU _ c S
  _=b.natDegree:=Polynomial.natDegree_map_eq_of_injective g b
  _<=H.natDegree*e+R.natDegree*d:=
   Polynomial.natDegree_resultant_le_of_coeff_natDegree_le R H _ _ e d l k
end Resultant
end u9j
end ProximityPrize.SubmissionBinaryLower
end UnitP64C6Res
section UnitGroupOfP64C7Residual
section
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ukO
open Polynomial uwZ uADU BCHKSSubstitutionVanish
section Shift
variable {B:Type*} [CommRing B]
noncomputable def shiftHom (u v:B):
  Polynomial (Polynomial B) →+* Polynomial (Polynomial B):=
 (Polynomial.mapRingHom (Polynomial.taylorAlgHom u).toRingHom).comp
  (Polynomial.taylorAlgHom (Polynomial.C v)).toRingHom
lemma Ev_shift (x y:PowerSeries B)(u v:B)(f:Polynomial (Polynomial B)):
  Ev x y (shiftHom u v f)=Ev (x+PowerSeries.C v) (y+PowerSeries.C u) f:=by
 induction f using Polynomial.induction_on' with
 | add p q hp hq=> simp[hp,hq]
 | monomial a p=>
   simp[shiftHom,taylor_apply,Ev_apply,eval₂_comp,eval₂_pow,eval₂_add,
    eval₂_C,eval₂_X]
lemma shift_mem {G:Grading B} {u v W:ℤ} {p:Polynomial (Polynomial B)} {x y:B}(a:((G.poly u).poly v).mem W p)(b:G.mem u x)(c:G.mem v y):
  ((G.poly u).poly v).mem W (shiftHom x y p):=by
 apply Grading.map_mem (Polynomial.taylorAlgHom x).toRingHom
  (fun _ _ h=> Grading.taylor_mem h b)
 exact Grading.taylor_mem a (Grading.poly_C c)
end Shift
section Coordinates
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def reorder:Tri →+* Tri:=
 Polynomial.mapRingHom Polynomial.Bivariate.swap.toRingHom
noncomputable def center (P:F[X])(z:F):Tri →+* Tri:=
 (shiftHom (Polynomial.C z) P).comp reorder
lemma coeff_swap (p:Polynomial (Polynomial F))(a b:ℕ):
  ((Polynomial.Bivariate.swap p).coeff b).coeff a=(p.coeff a).coeff b:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=> simp[hp,hq]
 | monomial n p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=> simp_all
   | monomial m c=>
     rw[Polynomial.Bivariate.swap_monomial_monomial];simp only[coeff_monomial,Finsupp.single_apply];split_ifs<;>simp_all [coeff_monomial,Finsupp.single_apply]
lemma eval_swap (p:Polynomial (Polynomial F))(z:F):
  (Polynomial.Bivariate.swap p).eval (Polynomial.C z) =
   p.map (Polynomial.evalRingHom z):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=> simp[hp,hq]
 | monomial n p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=> simp_all
   | monomial m c=>
     rw[Polynomial.Bivariate.swap_monomial_monomial];simp[<- C_mul_X_pow_eq_monomial];ring
lemma uCA2 (R:Tri)(P:F[X])(z:F):
  (reorder R).eval₂ (Polynomial.evalRingHom (Polynomial.C z)) P=triEval R z P:=by
 induction R using Polynomial.induction_on' with
 | add R S hR hS=> simp[hR,hS,triEval,specializeZ]
 | monomial a p=>
   simp[reorder,eval_swap,triEval,specializeZ,coe_evalRingHom]
lemma uASQ (R:Tri)(P:F[X])(z:F):
  (((center P z R).coeff 0).coeff 0)=triEval R z P:=by
 simp only[center,shiftHom,RingHom.comp_apply,Polynomial.coe_mapRingHom,coeff_map]
 change ((Polynomial.taylor (Polynomial.C z)
  ((Polynomial.taylor (Polynomial.C P) (reorder R)).coeff 0)).coeff 0)=_
 rw[taylor_coeff_zero,taylor_coeff_zero]
 calc
  _=(reorder R).eval₂ (Polynomial.evalRingHom (Polynomial.C z)) P:=by
    simpa only [coe_evalRingHom,eval_C] using
     (Polynomial.eval₂_at_apply (p:=reorder R)
      (Polynomial.evalRingHom (Polynomial.C z)) (Polynomial.C P)).symm
  _=_:=uCA2 R P z
lemma uBYO (R:Tri)(P:F[X])(z:F):
  center P z (Polynomial.derivative R)=Polynomial.derivative (center P z R):=by
 simp[center,shiftHom,reorder,taylor_apply,derivative_map,derivative_comp]
lemma uASP (R:Tri)(P:F[X])(z:F):
  (((center P z R).coeff 1).coeff 0)=triEval (Polynomial.derivative R) z P:=by
 rw[<- uASQ,uBYO,coeff_derivative];simp
noncomputable def derivativeAlong (R:Tri)(P:F[X])(z:F):F[X]:=
 triEval (Polynomial.derivative R) z P
noncomputable def theta (R:Tri)(P:F[X])(z:F)(m:ℕ):
  Tri →+* PowerSeries (F[X]):=
 (jet (center P z R) (derivativeAlong R P z) m).comp (center P z)
lemma uAmn (R H:Tri)(P:F[X])(z:F)(m:ℕ):
  theta R P z m H=u9j.curveEval
   (PowerSeries.C P+flow (center P z R) (derivativeAlong R P z) m)
   (Polynomial.C z) ((derivativeAlong R P z)^2) (reorder H):=by
 rw[theta,RingHom.comp_apply,center,RingHom.comp_apply,jet,RingHom.comp_apply,Ev_shift];simp only[u9j.curveEval,parameter,add_comm]
lemma theta_self (R:Tri)(P:F[X])(z:F)(m:ℕ)(a:triEval R z P=0):
  (PowerSeries.X:PowerSeries (F[X]))^(m+1)∣theta R P z m R:=by
 rw[theta,RingHom.comp_apply];apply X_pow_dvd_jet_self
 .rwa [uASQ]
 .exact uASP R P z
lemma uBhK (R H:Tri)(P:F[X])(z:F)(m:ℕ):
  PowerSeries.constantCoeff (theta R P z m H)=triEval H z P:=by
 rw[theta,RingHom.comp_apply,uBhI,uASQ]
end Coordinates
end ukO
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAY3
open Polynomial uwZ uADU ukO
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
lemma uCZP (p:Polynomial (Polynomial F))(b:ℕ):
  ((Polynomial.Bivariate.swap p).coeff b).natDegree<=p.natDegree:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr;intro a ha;rw[coeff_swap,Polynomial.coeff_eq_zero_of_natDegree_lt ha,Polynomial.coeff_zero]
lemma uDHO (R:Tri)(D W:ℕ)(d:wd R D<=W):
  (((degGrading F).poly 0).poly D).mem W (reorder R):=by
 intro a b;simp only[reorder,Polynomial.coe_mapRingHom,coeff_map]
 change (degGrading F).mem ((W:ℤ)-a*D-b*0)
  (((Polynomial.Bivariate.swap (R.coeff a)).coeff b))
 rw[mul_zero,sub_zero]
 by_cases c:(Polynomial.Bivariate.swap (R.coeff a)).coeff b=0
 .exact Or.inl c
 right
 have ha:R.coeff a≠0:=by
  intro h;simp[h] at c
 have h1:=uCZP (R.coeff a) b;have h2:=(ucT.Weighted.ukg R D a ha).trans d
 have e:(((Polynomial.Bivariate.swap (R.coeff a)).coeff b).natDegree:ℤ) <=
   (R.coeff a).natDegree:=by exact_mod_cast h1
 have f:((R.coeff a).natDegree:ℤ)+D*a<=W:=by exact_mod_cast h2
 nlinarith
lemma uAaI (R:Tri)(P:F[X])(z:F)(D W:ℕ)(d:wd R D<=W)(c:P.natDegree<=D)(a b:ℕ):
  (degGrading F).mem ((W:ℤ)-a*D) (((center P z R).coeff a).coeff b):=by
 have e:(((degGrading F).poly 0).poly D).mem W (center P z R):=by
  rw[center,RingHom.comp_apply];apply shift_mem (uDHO R D W d)
  .exact Or.inr (by simp)
  .exact Or.inr (by exact_mod_cast c)
 have h:=e a b;simpa [Grading.poly] using h
lemma uAtB (R:Tri)(P:F[X])(z:F)(D w:ℕ)(b:wd R D<=w)(a:P.natDegree<=D):
  (degGrading F).mem ((w:ℤ)-D) (derivativeAlong R P z):=by
 rw[derivativeAlong,<- uASP];simpa using uAaI R P z D w b a 1 0
lemma uDiR (R H:Tri)(P:F[X])(z:F)(D w W m:ℕ)(d:wd R D<=w)(e:wd H D<=W)(c:P.natDegree<=D):
  Prof (degGrading F) W (2*((w:ℤ)-D)) (theta R P z m H):=by
 rw[theta,RingHom.comp_apply]
 apply prof_jet (u:=D) (v:=(w:ℤ)-D)
  (uAtB R P z D w d c)
 .intro a b
  convert uAaI R P z D w d c a b using 1
  congr 1;ring
 .exact uAaI H P z D W e c
lemma uBeG (R H:Tri)(P:F[X])(z:F)(D w W m ρ:ℕ)(d:wd R D<=w)(b:wd H D<=W)(c:P.natDegree<=D)(a:PowerSeries.coeff ρ (theta R P z m H)≠0):
  ((PowerSeries.coeff ρ (theta R P z m H)).natDegree:ℤ) <=
   W+2*((w:ℤ)-D)*ρ:=
 (uDiR R H P z D w W m d b c ρ).resolve_left a
end uAY3
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAQ2
open Polynomial ukO uAY3 BCHKSSubstitutionVanish
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
lemma uAWn (R:Tri):(reorder R).natDegree=R.natDegree:=
 Polynomial.natDegree_map_eq_of_injective Polynomial.Bivariate.swap.injective R
lemma uDHQ {R:Tri}(a:R≠0):reorder R≠0:=
 (Polynomial.map_ne_zero_iff Polynomial.Bivariate.swap.injective).mpr a
lemma uDHP {R:Tri}(a:Irreducible R):Irreducible (reorder R):=
 (MulEquiv.irreducible_iff
  (f:=(Polynomial.mapEquiv Polynomial.Bivariate.swap.toRingEquiv).toMulEquiv)).mpr a
lemma uBEi (R:Tri)(d:ℕ)(c: ∀ j a,((R.coeff j).coeff a).natDegree<=d)(j:ℕ):
  ((reorder R).coeff j).natDegree<=d:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr;intro b hb;ext a;simp only[reorder,Polynomial.coe_mapRingHom,coeff_map,coeff_zero];change ((Polynomial.Bivariate.swap (R.coeff j)).coeff b).coeff a=0;rw[coeff_swap];exact Polynomial.coeff_eq_zero_of_natDegree_lt ((c j a).trans_lt hb)
lemma uAr0 {ι:Type*}(R H:Tri)(P:F[X])(z:F)(D w W m ρ:ℕ)(d:wd R D<=w)(b:wd H D<=W)(c:P.natDegree<=D)(ω:ι ↪ F)(A:Finset ι)(a:ι->ℕ)(f: ∀ i∈A,(Polynomial.X-Polynomial.C (ω i))^a i ∣
   PowerSeries.coeff ρ (theta R P z m H))(j:(W:ℤ)+2*((w:ℤ)-D)*ρ < ∑ i∈A,(a i:ℤ)):
  PowerSeries.coeff ρ (theta R P z m H)=0:=by
 classical
 by_contra hne
 have g:=uBeG R H P z D w W m ρ d b c hne
 have e: ∑ i∈A,a i<=(PowerSeries.coeff ρ (theta R P z m H)).natDegree:=by
  calc
   ∑ i∈A,a i <=
     ∑ i∈A,(PowerSeries.coeff ρ (theta R P z m H)).rootMultiplicity (ω i):=
    Finset.sum_le_sum fun i hi=> (Polynomial.le_rootMultiplicity_iff hne).mpr (f i hi)
   _<=_:=uiw.uzU _ ω A
 have h: ∑ i∈A,(a i:ℤ) <=
   ((PowerSeries.coeff ρ (theta R P z m H)).natDegree:ℤ):=by exact_mod_cast e
 omega
lemma uBOo (R H:Tri)(h:Irreducible R)(l:H≠0)(q:H.natDegree<R.natDegree)(c b:ℕ)(g: ∀ j a,((R.coeff j).coeff a).natDegree<=c)(f: ∀ j a,((H.coeff j).coeff a).natDegree<=b)(S:Finset F)(P:F->F[X])(r:F->ℕ)(m:ℕ)(d: ∀ z∈S,triEval R z (P z)=0)(e: ∀ z∈S,derivativeAlong R (P z) z≠0)(p: ∀ z∈S,r z<=m+1)(k: ∀ z∈S,∀ ρ < r z,PowerSeries.coeff ρ (theta R (P z) z m H)=0):
  ∑ z∈S,r z<=H.natDegree*c+R.natDegree*b:=by
 have o: ¬ reorder R∣reorder H:=by
  intro hd;have n:=Polynomial.natDegree_le_of_dvd hd (uDHQ l);rw[uAWn,uAWn] at n;omega
 have i:0<(reorder R).natDegree:=by rw[uAWn];omega
 let zs:F ↪ F[X]:=⟨Polynomial.C,Polynomial.C_injective⟩
 let y:F->PowerSeries (F[X]):=fun z=> PowerSeries.C (P z) +
  uADU.flow (center (P z) z R) (derivativeAlong R (P z) z) m
 have hc:=u9j.uDg4 (reorder R) (reorder H)
  (uDHP h) i o c b
  (uBEi R c g) (uBEi H b f)
  zs S r y (fun z=> (derivativeAlong R (P z) z)^2)
  (fun z hz=> pow_ne_zero _ (e z hz))
  (fun z hz=> ?_) (fun z hz=> ?_)
 .simpa only [uAWn] using hc
 .dsimp only[y,zs,Function.Embedding.coeFn_mk]
  rw[<- uAmn];exact dvd_trans (pow_dvd_pow _ (p z hz)) (theta_self R (P z) z m (d z hz))
 .dsimp only[y,zs,Function.Embedding.coeFn_mk]
  rw[<- uAmn];exact PowerSeries.X_pow_dvd_iff.mpr (k z hz)
end uAQ2
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoJ
open Polynomial uwZ uADU
variable {B:Type*} [CommRing B]
noncomputable def shear (η:Polynomial B):
  Polynomial (Polynomial B) →+* Polynomial (Polynomial B):=
 Polynomial.compRingHom (Polynomial.X+Polynomial.C η)
lemma Ev_shear (x y:PowerSeries B)(η:Polynomial B)(f:Polynomial (Polynomial B)):
  Ev x y (shear η f)=Ev (x+η.eval₂ PowerSeries.C y) y f:=by
 simp[shear,Ev_apply,eval₂_comp,eval₂_add,eval₂_C,eval₂_X]
lemma uBF0 (η:Polynomial B)(c:η.coeff 0=0)(f:Polynomial (Polynomial B)):
  ((shear η f).coeff 0).coeff 0=(f.coeff 0).coeff 0:=by
 induction f using Polynomial.induction_on' with
 | add f g hf hg=> simp[hf,hg]
 | monomial a p=>
   have b:η.eval 0=0:=by simpa only [coeff_zero_eq_eval_zero] using c
   simp[shear,coeff_zero_eq_eval_zero,eval_comp,b,eval_pow,Finsupp.single_apply];split_ifs<;>simp[*]
lemma uDK9 (η:Polynomial B)(f:Polynomial (Polynomial B)):
  shear η (Polynomial.derivative f)=Polynomial.derivative (shear η f):=by
 simp[shear,derivative_comp]
lemma uBFz (η:Polynomial B)(a:η.coeff 0=0)(f:Polynomial (Polynomial B)):
  ((shear η f).coeff 1).coeff 0=(f.coeff 1).coeff 0:=by
 have h:=uBF0 η a (Polynomial.derivative f);rw[uDK9,coeff_derivative,coeff_derivative] at h;simpa using h
noncomputable def correction (η:Polynomial B)(s:B):PowerSeries B:=
 PowerSeries.C s*PowerSeries.X*η.divX.eval₂ PowerSeries.C (parameter s)
lemma uBhF (η:Polynomial B)(s:B):
  PowerSeries.constantCoeff (correction η s)=0:=by
 simp[correction]
lemma uBh1 (η:Polynomial B)(b:η.coeff 0=0)(s:B):
  PowerSeries.C s*correction η s=η.eval₂ PowerSeries.C (parameter s):=by
 have a:Polynomial.X*η.divX=η:=by
  simpa [b] using Polynomial.X_mul_divX_add η
 conv_rhs=> rw[<- a,eval₂_mul,eval₂_X]
 simp only[correction,parameter,pow_two,map_mul];ring
lemma Ev_sub_dvd (f:Polynomial (Polynomial B))(y x a:PowerSeries B):
  x-a∣Ev x y f-Ev a y f:=by
 have h:=Polynomial.sub_dvd_eval_sub x a
  (f.map (Polynomial.eval₂RingHom PowerSeries.C y))
 simpa [Polynomial.eval_map,Ev_apply] using h
lemma Ev_correction (f:Polynomial (Polynomial B))(η:Polynomial B)(a:η.coeff 0=0)(s:B)(x:PowerSeries B):
  Ev (PowerSeries.C s*(x-correction η s)) (parameter s) (shear η f) =
   Ev (PowerSeries.C s*x) (parameter s) f:=by
 rw[Ev_shear,<- uBh1 η a s];rw[mul_sub,sub_add_cancel]
variable [IsDomain B]
lemma X_pow_dvd_of_C_mul {c:B}(b:c≠0) {x:PowerSeries B} {n:ℕ}(h:(PowerSeries.X:PowerSeries B)^n∣PowerSeries.C c*x):
  (PowerSeries.X:PowerSeries B)^n∣x:=by
 rw[PowerSeries.X_pow_dvd_iff] at h ⊢;intro k hk;have a:=h k hk;rw[PowerSeries.coeff_C_mul] at a;exact (mul_eq_zero.mp a).resolve_left b
lemma uBh0 (f:Polynomial (Polynomial B))(η:Polynomial B)(a:η.coeff 0=0)(s:B)(c:s≠0)(m:ℕ)(b:(f.coeff 0).coeff 0=0)(h10:(f.coeff 1).coeff 0=s):
  let x:=iter (red f s) m-correction η s
  (PowerSeries.X:PowerSeries B)^(m+1) ∣
   x+Ev x PowerSeries.X (red (shear η f) s):=by
 dsimp only;apply X_pow_dvd_of_C_mul (pow_ne_zero 2 c)
 rw[<- red_spec (shear η f) s
  (by rw[uBF0 η a,b]) (by rw[uBFz η a,h10])]
 change PowerSeries.X^(m+1) ∣
  Ev (PowerSeries.C s*(iter (red f s) m-correction η s)) (parameter s) (shear η f)
 rw[Ev_correction f η a s];exact X_pow_dvd_jet_self f s m b h10
lemma uBhy (f:Polynomial (Polynomial B))(η:Polynomial B)(b:η.coeff 0=0)(s:B)(c:s≠0)(m:ℕ)(a:(f.coeff 0).coeff 0=0)(h10:(f.coeff 1).coeff 0=s):
  (PowerSeries.X:PowerSeries B)^(m+1) ∣
   (iter (red f s) m-correction η s)-iter (red (shear η f) s) m:=by
 apply uCAb (red (shear η f) s) (uAk6 _ _) m
 .simp[uAET _ (uAHc f s),uBhF]
 .exact uAET _ (uAHc _ _) m
 .exact uBh0 f η b s c m a h10
 .exact uA0M _ (uAHc _ _) (uAk6 _ _) m
lemma uCRA (f H:Polynomial (Polynomial B))(η:Polynomial B)(a:η.coeff 0=0)(s:B)(d:s≠0)(m:ℕ)(c:(f.coeff 0).coeff 0=0)(h10:(f.coeff 1).coeff 0=s):
  (PowerSeries.X:PowerSeries B)^(m+1) ∣
   jet f s m H-jet (shear η f) s m (shear η H):=by
 have b:=dvd_mul_of_dvd_right (uBhy f η a s d m c h10)
  (PowerSeries.C s)
 rw[mul_sub] at b;have he:=dvd_trans b (Ev_sub_dvd (shear η H) (parameter s) _ _);rw[Ev_correction H η a s] at he;exact he
lemma uBeC (f H:Polynomial (Polynomial B))(η:Polynomial B)(b:η.coeff 0=0)(s:B)(c:s≠0)(m ρ:ℕ)(d:ρ<=m)(a:(f.coeff 0).coeff 0=0)(h10:(f.coeff 1).coeff 0=s):
  PowerSeries.coeff ρ (jet f s m H) =
   PowerSeries.coeff ρ (jet (shear η f) s m (shear η H)):=by
 have h:=PowerSeries.X_pow_dvd_iff.mp (uCRA f H η b s c m a h10) ρ (by omega)
 simpa only [map_sub,sub_eq_zero] using h
lemma uCQ8 {G:Grading B} {L N:ℤ}(f H:Polynomial (Polynomial B))(η:Polynomial B)(e:η.coeff 0=0)(s:B)(j:s≠0)(m ρ:ℕ)(g:ρ<=m)(c:(f.coeff 0).coeff 0=0)(h10:(f.coeff 1).coeff 0=s)(d:G.mem L s)(i: ∀ a b:ℕ,G.mem (1+L-a) (((shear η f).coeff a).coeff b))(h: ∀ a b:ℕ,G.mem (N-a) (((shear η H).coeff a).coeff b)):
  G.mem (N+2*L*ρ) (PowerSeries.coeff ρ (jet f s m H)):=by
 rw[uBeC f H η e s j m ρ g c h10];exact prof_jet (u:=1) d (by simpa using i) (by simpa using h) m ρ
end uAoJ
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAQ3
open Polynomial uwZ ukO uAoJ
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def paramHom (z:F):F[X] →+* Polynomial (Polynomial F):=
 Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
  (Polynomial.X+Polynomial.C (Polynomial.C z))
noncomputable def lineExpand (x:F)(Δ:F[X])(z:F):Tri →+* Tri:=
 Polynomial.eval₂RingHom (R:=Polynomial (Polynomial F)) (S:=Tri)
  (Polynomial.eval₂RingHom (R:=Polynomial F) (S:=Tri)
   (Polynomial.C.comp (paramHom z))
   (Polynomial.C (Polynomial.C ((Polynomial.X:F[X])-Polynomial.C x))))
  (Polynomial.X+Polynomial.C (Polynomial.C Δ))
lemma uCct (π:F[X])(n:ℤ)(a:n<=0)(p:Polynomial (Polynomial F)):
  ((Grading.ord π).poly 0).mem n p:=by
 intro b;change π^(n-b*0).toNat∣p.coeff b;simp[Int.toNat_eq_zero.mpr a]
lemma uCSo (S:Tri)(x z:F)(Δ:F[X])(μ:ℕ)(g: ∀ a b,a+b<μ->(S.coeff b).coeff a=0)(e:Polynomial.X-Polynomial.C x∣Δ):
  (((Grading.ord (Polynomial.X-Polynomial.C x)).poly 0).poly 1).mem μ
   (lineExpand x Δ z S):=by
 let π:F[X]:=Polynomial.X-Polynomial.C x;let G:=((Grading.ord π).poly 0).poly 1;have f:(Grading.ord π).mem 1 π:=by simp[Grading.ord]
 have c:(Grading.ord π).mem 1 Δ:=by simpa [Grading.ord,π] using e
 apply Grading.eval₂_mem G _ S
  (G.add_mem (Grading.poly_X _ _) (Grading.poly_C (Grading.poly_C c)))
 intro b
 apply Grading.eval₂_mem G _ (S.coeff b)
  (Grading.poly_C (Grading.poly_C f))
 intro a
 by_cases d:a+b<μ
 .rw[g a b d,map_zero]
  exact G.zero_mem _
 .apply Grading.poly_C
  apply uCct
  push_cast
  omega
noncomputable def displacement (y:F[X])(z:F):Polynomial (Polynomial F):=
 paramHom z y-Polynomial.C (Polynomial.C (y.eval z))
lemma uAtX (y:F[X])(z:F):(displacement y z).coeff 0=0:=by
 induction y using Polynomial.induction_on' with
 | add p q hp hq=> simp[displacement,map_add] at hp hq ⊢;linear_combination hp+hq
 | monomial a c=>
   simp[displacement,paramHom,coeff_zero_eq_eval_zero,eval₂_monomial,
    eval_pow,eval_mul]
lemma uCSp (R:Tri)(x z:F)(P y:F[X]):
  lineExpand x (P-Polynomial.C (y.eval z)) z (ucV.lineShift R x y) =
   shear (displacement y z) (center P z R):=by
 induction R using Polynomial.induction_on' with
 | add R S hR hS=>
   simpa [ucV.lineShift,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (· + ·) hR hS
 | monomial j p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=>
     simpa [ucV.lineShift,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (· + ·) hp hq
   | monomial a p=>
     induction p using Polynomial.induction_on' with
     | add p q hp hq=>
       simpa [ucV.lineShift,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (· + ·) hp hq
     | monomial b c=>
       simp[lineExpand,ucV.lineShift,Polynomial.Bivariate.shift,
        shear,center,shiftHom,reorder,paramHom,displacement,
        Polynomial.Bivariate.swap_monomial_monomial,Polynomial.taylor_apply,
        Polynomial.eval₂_pow,Polynomial.eval₂_add,
        Polynomial.eval₂_mul,Polynomial.eval₂_monomial]
       simp only[<- C_mul_X_pow_eq_monomial,map_mul,map_pow]
       ring
lemma uAlk (R:Tri)(x z:F)(P y:F[X])(μ:ℕ)(e:ucV.OrdGE R x y μ)(c:P.eval x=y.eval z)(a b:ℕ):
  (Grading.ord (Polynomial.X-Polynomial.C x)).mem ((μ:ℤ)-a)
   (((shear (displacement y z) (center P z R)).coeff a).coeff b):=by
 have d:Polynomial.X-Polynomial.C x∣P-Polynomial.C (y.eval z):=by
  rw[Polynomial.dvd_iff_isRoot];simp[Polynomial.IsRoot,c]
 have h:=uCSo (ucV.lineShift R x y) x z
  (P-Polynomial.C (y.eval z)) μ e d
 rw[uCSp] at h;simpa [Grading.poly] using h a b
lemma uBPE (R H:Tri)(x z:F)(P y:F[X])(μ ν m ρ:ℕ)(l:1<=μ)(n:ρ<=m)(e:ucV.OrdGE R x y μ)(o:ucV.OrdGE H x y ν)(c:P.eval x=y.eval z)(g:BCHKSSubstitutionVanish.triEval R z P=0)(q:derivativeAlong R P z≠0):
  (Polynomial.X-Polynomial.C x)^(ν+2*ρ*(μ-1)) ∣
   PowerSeries.coeff ρ (theta R P z m H):=by
 let π:F[X]:=Polynomial.X-Polynomial.C x;let f:=center P z R;let η:=displacement y z;have k:η.coeff 0=0:=uAtX y z
 have i:(f.coeff 0).coeff 0=0:=by
  rw[uASQ];exact g
 have h10:(f.coeff 1).coeff 0=derivativeAlong R P z:=uASP R P z
 have j:(Grading.ord π).mem ((μ:ℤ)-1) (derivativeAlong R P z):=by
  have h:=uAlk R x z P y μ e c 1 0;rw[uBFz _ (uAtX y z),uASP] at h;exact h
 have d:=uCQ8 (G:=Grading.ord π) (L:=(μ:ℤ)-1) (N:=ν)
  f (center P z H) η k (derivativeAlong R P z) q m ρ n i h10 j
  (fun a b=> by
   rw[show (1:ℤ)+((μ:ℤ)-1)-a=μ-a by ring]
   exact uAlk R x z P y μ e c a b)
  (uAlk H x z P y ν o c)
 change π^((ν:ℤ)+2*((μ:ℤ)-1)*ρ).toNat∣_ at d
 have he:((ν:ℤ)+2*((μ:ℤ)-1)*ρ).toNat=ν+2*ρ*(μ-1):=by
  have p:(ν:ℤ)+2*((μ:ℤ)-1)*ρ=(ν+2*ρ*(μ-1):ℕ):=by
   rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub l]
   push_cast
   ring
  rw[p,Int.toNat_natCast]
 rw[he] at d;exact d
lemma uDiS (R H G:Tri)(x z:F)(P y:F[X])(μ ν m ρ:ℕ)(h:1<=μ)(i:ρ<=m)(j:ucV.OrdGE R x y μ)(e:ucV.OrdGE (H+R*G) x y ν)(d:P.eval x=y.eval z)(a:BCHKSSubstitutionVanish.triEval R z P=0)(k:derivativeAlong R P z≠0):
  (Polynomial.X-Polynomial.C x)^(ν+2*ρ*(μ-1)) ∣
   PowerSeries.coeff ρ (theta R P z m H):=by
 have b:=uBPE R (H+R*G) x z P y μ ν m ρ h i j e d a k
 have f:(PowerSeries.X:PowerSeries (F[X]))^(m+1)∣theta R P z m (R*G):=by
  rw[map_mul];exact dvd_mul_of_dvd_left (theta_self R P z m a) _
 have c:=PowerSeries.X_pow_dvd_iff.mp f ρ (by omega)
 have g:theta R P z m (H+R*G)=theta R P z m H+theta R P z m (R*G):=
  (theta R P z m).map_add H (R*G)
 rw[g,map_add,c,add_zero] at b;exact b
end uAQ3
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoK
open Polynomial ukO uAQ2 uAQ3 BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.ubm
lemma uCEc (A:Finset ι)(ν μ:ι->ℕ)(W w D ρ:ℕ)(a:2*(ρ:ℤ)*((w:ℤ)-D - ∑ i∈A,((μ i-1:ℕ):ℤ)) <
   (∑ i∈A,(ν i:ℤ))-W):
  (W:ℤ)+2*((w:ℤ)-D)*ρ <
   ∑ i∈A,((ν i+2*ρ*(μ i-1):ℕ):ℤ):=by
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,
  <- Finset.mul_sum]
 nlinarith
lemma uAmZ (R H:Tri)(p:Irreducible R)(x:H≠0)(h:H.natDegree<R.natDegree)(D w W b e m:ℕ)(t:wd R D<=w)(s:wd H D<=W)(l: ∀ j a,((R.coeff j).coeff a).natDegree<=b)(k: ∀ j a,((H.coeff j).coeff a).natDegree<=e)(ω:ι ↪ F)(y:ι->F[X])(μ ν:ι->ℕ)(G:ι->Tri)(S:Finset F)(P:F->F[X])(A:F->Finset ι)(r:F->ℕ)(hP: ∀ z∈S,(P z).natDegree<=D)(c: ∀ z∈S,triEval R z (P z)=0)(d: ∀ z∈S,derivativeAlong R (P z) z≠0)(f: ∀ z∈S,r z<=m+1)(v: ∀ z∈S,∀ i∈A z,1<=μ i)(n: ∀ z∈S,∀ i∈A z,ucV.OrdGE R (ω i) (y i) (μ i))(o: ∀ z∈S,∀ i∈A z,ucV.OrdGE (H+R*G i) (ω i) (y i) (ν i))(g: ∀ z∈S,∀ i∈A z,(P z).eval (ω i)=(y i).eval z)(hb: ∀ z∈S,∀ ρ < r z,
   2*(ρ:ℤ)*((w:ℤ)-D - ∑ i∈A z,((μ i-1:ℕ):ℤ)) <
    (∑ i∈A z,(ν i:ℤ))-W):
  ∑ z∈S,r z<=H.natDegree*b+R.natDegree*e:=by
 apply uBOo R H p x h b e l k S P r m c d f;intro z hz ρ hρ;have q:ρ<=m:=by have:=f z hz;omega
 apply uAr0 R H (P z) z D w W m ρ t s (hP z hz)
  ω (A z) (fun i=> ν i+2*ρ*(μ i-1))
 .intro i hi
  exact uDiS R H (G i) (ω i) z (P z) (y i) (μ i) (ν i) m ρ
   (v z hz i hi) q (n z hz i hi) (o z hz i hi)
   (g z hz i hi) (c z hz) (d z hz)
 .exact uCEc (A z) ν μ W w D ρ (hb z hz ρ hρ)
end uAoK
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u9i
open Polynomial ufW ucV Module
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def uAF8 (x:F)(y:F[X]):Tri →ₗ[F] Tri where
 toFun R:=lineShift R x y
 map_add' R H:=by simp[lineShift,Polynomial.Bivariate.shift]
 map_smul' a R:=by simp[lineShift,Polynomial.Bivariate.shift,Algebra.smul_def]
section Kernel
variable {ι:Type*} [Fintype ι]
noncomputable def constraints (R:Tri)(B:Finset (ℕ × ℕ × ℕ))(C T:ι->Finset (ℕ × ℕ × ℕ))(x:ι->F)(y:ι->F[X]):
  ((B->F) × (∀ i,C i->F)) →ₗ[F] (∀ i,T i->F):=
 LinearMap.pi fun i=>
  let b:((B->F) × (∀ i,C i->F)) →ₗ[F] Tri:=
   (uAF8 (x i) (y i)).comp
    ((comb3 B).comp (LinearMap.fst F (B->F) (∀ i,C i->F)))
  let a:((B->F) × (∀ i,C i->F)) →ₗ[F] Tri:=
   (LinearMap.mulLeft F (lineShift R (x i) (y i))).comp
    ((comb3 (C i)).comp
     ((LinearMap.proj i:(∀ i,C i->F) →ₗ[F] (C i->F)).comp
      (LinearMap.snd F (B->F) (∀ i,C i->F))))
  (extr3 (T i)).comp
   ((b+a):((B->F) × (∀ i,C i->F)) →ₗ[F] Tri)
lemma uCBf (R:Tri)(B:Finset (ℕ × ℕ × ℕ))(C T:ι->Finset (ℕ × ℕ × ℕ))(x:ι->F)(y:ι->F[X])(d:(∑ i,(T i).card)<B.card + ∑ i,(C i).card)(e: ∀ i (c:C i->F),
   extr3 (T i) (lineShift R (x i) (y i)*comb3 (C i) c)=0→c=0):
  ∃ (c:B->F)(g: ∀ i,C i->F),c≠0 /\
   ∀ i,extr3 (T i) (lineShift (comb3 B c) (x i) (y i) +
    lineShift R (x i) (y i)*comb3 (C i) (g i))=0:=by
 classical
 have h:finrank F (∀ i,T i->F)<finrank F ((B->F) × (∀ i,C i->F)):=by
  simpa [Module.finrank_prod,Module.finrank_pi_fintype] using d
 have k:=LinearMap.ker_ne_bot_of_finrank_lt
  (f:=constraints R B C T x y) h
 obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot k;change constraints R B C T x y v=0 at hv
 have b: ∀ i,extr3 (T i) (lineShift (comb3 B v.1) (x i) (y i) +
   lineShift R (x i) (y i)*comb3 (C i) (v.2 i))=0:=
  fun i=> congrFun hv i
 refine ⟨v.1,v.2,?_,b⟩;intro a
 have j:v.2=0:=by
  funext i;apply e i;have hi:=b i
  rw[a,map_zero,show lineShift 0 (x i) (y i)=0 by
   simp[lineShift,Polynomial.Bivariate.shift],zero_add] at hi
  exact hi
 exact hv0 (Prod.ext a j)
end Kernel
lemma uBfo (S:Tri)(h:S≠0)(s q d g:ℕ)(t:WtLE 0 q 1 d S)(C T:Finset (ℕ × ℕ × ℕ))(m: ∀ p∈C,p.1+p.2.1<s-tord S)(n: ∀ p∈C,q*p.2.1+p.2.2<=g)(v: ∀ a b l,a+b<s→q*b+l<=d+g->(a,b,l)∈T)(c:C->F)(w:extr3 T (S*comb3 C c)=0):c=0:=by
 classical
 let G:=comb3 C c;have i:G∈supp C:=u6f C c
 by_cases hG:G=0
 .apply uAbB C
  simpa [G] using hG
 have r:WtLE 0 q 1 g G:=by
  intro a b l hn
  have e:(a,b,l)∈C:=by
   by_contra hnot
   exact hn (i a b l hnot)
  simpa using n _ e
 have k:=t.mul r;have hSG:S*G≠0:=mul_ne_zero h hG
 have x:s<=tord (S*G):=by
  apply (u7c hSG).mpr;intro a b hab;ext l;change c3 (S*G) a b l=0
  by_cases e:(a,b,l)∈T
  .exact congrFun w ⟨(a,b,l),e⟩
  .by_contra hn
   apply e;apply v a b l hab;simpa using k a b l hn
 rw[tord_mul h hG] at x;have o:=(u7c hG).mp (show s-tord S<=tord G by omega)
 funext p;have j:=o p.1.1 p.1.2.1 (m p.1 p.2);have f:=uADx C c p.1.1 p.1.2.1 p.1.2.2;rw[dite_eq_left p.2] at f;have y:c3 G p.1.1 p.1.2.1 p.1.2.2=0:=by simp[c3,j]
 exact f.symm.trans y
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
lemma mem_slice (b A L a c l:ℕ):
  (a,c,l)∈slice b A L↔c=b/\a<A/\l<L:=by
 simp only[slice,Finset.mem_map,Finset.mem_product,Finset.mem_range];constructor
 .rintro ⟨⟨a',l'⟩,⟨ha,hl⟩,he⟩
  have h:=Prod.mk.inj he;have d:=Prod.mk.inj h.2;exact ⟨d.1.symm,h.1 ▸ ha,d.2 ▸ hl⟩
 .rintro ⟨rfl,ha,hl⟩
  exact ⟨(a,l),⟨ha,hl⟩,rfl⟩
lemma card_slice (b A L:ℕ):(slice b A L).card=A*L:=by simp[slice]
def box (h:ℕ)(A L:ℕ->ℕ):Finset (ℕ × ℕ × ℕ):=
 (Finset.range h).biUnion fun b=> slice b (A b) (L b)
lemma mem_box (h:ℕ)(A L:ℕ->ℕ)(a b l:ℕ):
  (a,b,l)∈box h A L↔b<h/\a<A b/\l<L b:=by
 simp only[box,Finset.mem_biUnion,Finset.mem_range,mem_slice];constructor
 .rintro ⟨b',hb,he,ha,hl⟩
  subst b';exact ⟨hb,ha,hl⟩
 .rintro ⟨hb,ha,hl⟩
  exact ⟨b,hb,rfl,ha,hl⟩
lemma card_box (h:ℕ)(A L:ℕ->ℕ):
  (box h A L).card = ∑ b∈Finset.range h,A b*L b:=by
 rw[box,Finset.card_biUnion]
 .exact Finset.sum_congr rfl fun b _=> card_slice b (A b) (L b)
 .intro b _ b' _ hne
  apply Finset.disjoint_left.mpr;rintro ⟨a,c,l⟩ h1 h2;have d:=(mem_slice b (A b) (L b) a c l).mp h1;have e:=(mem_slice b' (A b') (L b') a c l).mp h2;exact hne (d.1.symm.trans e.1)
def auxiliary (D W q e h:ℕ):Finset (ℕ × ℕ × ℕ):=
 box h (fun b=> W+1-D*b) (fun b=> e+1-q*b)
lemma uAiP (D W q e h a b l:ℕ):
  (a,b,l)∈auxiliary D W q e h ↔
   b<h/\a+D*b<=W/\q*b+l<=e:=by
 rw[auxiliary,mem_box];omega
lemma uBXN (D W q e h:ℕ):
  (auxiliary D W q e h).card =
   ∑ b∈Finset.range h,(W+1-D*b)*(e+1-q*b):=card_box _ _ _
def conditions (s q e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box s (fun b=> s-b) (fun b=> e+1-q*b)
lemma uAGV (s q e a b l:ℕ):
  (a,b,l)∈conditions s q e↔a+b<s/\q*b+l<=e:=by
 rw[conditions,mem_box];omega
lemma uBXS (s q e:ℕ):
  (conditions s q e).card = ∑ b∈Finset.range s,(s-b)*(e+1-q*b):=
 card_box _ _ _
lemma uAph (D W q e h:ℕ):
  h*(W-h*D)*(e-q*h)<=(auxiliary D W q e h).card:=by
 rw[uBXN]
 calc
  h*(W-h*D)*(e-q*h) =
    ∑ b∈Finset.range h,(W-h*D)*(e-q*h):=by simp[Nat.mul_assoc]
  _<=_:=by
   apply Finset.sum_le_sum
   intro b hb
   have a:b<=h:=Nat.le_of_lt (Finset.mem_range.mp hb)
   have c:=Nat.mul_le_mul_left D a
   have d:=Nat.mul_le_mul_left q a
   apply Nat.mul_le_mul
   .rw[Nat.mul_comm h D]
    omega
   .omega
end uwY
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ut7
open Polynomial ufW uwZ ukO uwY
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma uAnU {T:Finset (ℕ × ℕ × ℕ)} {R:Tri} {α β γ k:ℕ}(c:R∈supp T)(d: ∀ p∈T,α*p.1+β*p.2.1+γ*p.2.2<=k):
  WtLE α β γ k R:=by
 intro a b l hn;apply d (a,b,l)
 by_contra ht
 exact hn (c a b l ht)
lemma weight_add {R H:Tri} {α β γ k:ℕ}(e:WtLE α β γ k R)(d:WtLE α β γ k H):WtLE α β γ k (R+H):=by
 intro a b l hn
 by_cases c:c3 R a b l=0
 .apply d a b l
  simpa [c3_add,c] using hn
 .exact e a b l c
lemma uBAs (R:Tri)(q e:ℕ):
  WtLE 0 q 1 e R↔(((degGrading F).poly 0).poly q).mem e R:=by
 constructor
 .intro h b a
  by_cases c:(R.coeff b).coeff a=0
  .exact Or.inl c
  right
  have f:c3 R a b ((R.coeff b).coeff a).natDegree≠0:=by
   simpa [c3] using Polynomial.leadingCoeff_ne_zero.mpr c
  have d:=h a b _ f
  have i:(q:ℤ)*b+((R.coeff b).coeff a).natDegree<=e:=by
   exact_mod_cast (by simpa using d:q*b+((R.coeff b).coeff a).natDegree<=e)
  change (((R.coeff b).coeff a).natDegree:ℤ)<=(e:ℤ)-b*q-a*0;nlinarith
 .intro h a b l hn
  have c:(R.coeff b).coeff a≠0:=by
   intro c;simp[c3,c] at hn
  have d:=(h b a).resolve_left c;have f:l<=((R.coeff b).coeff a).natDegree:=Polynomial.le_natDegree_of_ne_zero hn;have j:(l:ℤ)<=((R.coeff b).coeff a).natDegree:=by exact_mod_cast f
  have g:(q:ℤ)*b+l<=e:=by
   change (((R.coeff b).coeff a).natDegree:ℤ)<=(e:ℤ)-b*q-a*0 at d;nlinarith
  simpa using (show q*b+l<=e by exact_mod_cast g)
lemma uw4 (R:Tri)(x:F)(y:F[X])(q e:ℕ)(a:WtLE 0 q 1 e R)(b:y.natDegree<=q):
  WtLE 0 q 1 e (ucV.lineShift R x y):=by
 apply (uBAs _ q e).mpr;change (((degGrading F).poly 0).poly q).mem e (shiftHom (Polynomial.C x) y R);apply shift_mem ((uBAs R q e).mp a)
 .exact Or.inr (by simp)
 .exact Or.inr (by exact_mod_cast b)
lemma uBN9 (R:Tri)(D W:ℕ)(d:WtLE 1 D 0 W R):
  ucT.Weighted.ubm R D<=W:=by
 classical
 unfold ucT.Weighted.ubm;apply Finset.sup_le;intro b hb;have c:R.coeff b≠0:=Polynomial.mem_support_iff.mp hb
 have a:(R.coeff b).coeff (R.coeff b).natDegree≠0:=by
  simpa using Polynomial.leadingCoeff_ne_zero.mpr c
 obtain ⟨l,hl⟩:=Polynomial.nonempty_support_iff.mpr a;have h:=d (R.coeff b).natDegree b l (Polynomial.mem_support_iff.mp hl);simpa using h
lemma uCdR {T:Finset (ℕ × ℕ × ℕ)} {R:Tri} {h:ℕ}(c:R≠0)(d:R∈supp T)(e: ∀ p∈T,p.2.1<h):R.natDegree<h:=by
 have b:R.coeff R.natDegree≠0:=by simpa using Polynomial.leadingCoeff_ne_zero.mpr c
 obtain ⟨a,ha⟩:=Polynomial.nonempty_support_iff.mpr b;obtain ⟨l,hl⟩:=Polynomial.nonempty_support_iff.mpr (Polynomial.mem_support_iff.mp ha);apply e (a,R.natDegree,l)
 by_contra ht
 exact (Polynomial.mem_support_iff.mp hl) (d a R.natDegree l ht)
lemma uAZr {R:Tri}(D W q e h:ℕ)(d:R≠0)(c:R∈supp (auxiliary D W q e h)):
  ucT.Weighted.ubm R D<=W/\R.natDegree<h/\WtLE 0 q 1 e R:=by
 refine ⟨uBN9 R D W (uAnU c ?_),uCdR d c ?_,
  uAnU c ?_⟩
 .rintro ⟨a,b,l⟩ hp
  simpa using ((uAiP D W q e h a b l).mp hp).2.1
 .rintro ⟨a,b,l⟩ hp
  exact ((uAiP D W q e h a b l).mp hp).1
 .rintro ⟨a,b,l⟩ hp
  simpa using ((uAiP D W q e h a b l).mp hp).2.2
lemma uCc9 (R:Tri)(s q e:ℕ)(d:WtLE 0 q 1 e R)(f:extr3 (conditions s q e) R=0):
  ∀ a b,a+b<s->(R.coeff b).coeff a=0:=by
 intro a b hab;ext l;change c3 R a b l=0
 by_contra hn
 have c:=d a b l hn
 have g:(a,b,l)∈conditions s q e:=
  (uAGV s q e a b l).mpr ⟨hab,by simpa using c⟩
 exact hn (congrFun f ⟨(a,b,l),g⟩)
section Inverse
variable {B:Type*} [CommRing B]
lemma uAlo (u v:B)(R:Polynomial (Polynomial B)):
  shiftHom u v (shiftHom (-u) (-v) R)=R:=by
 have a:(shiftHom u v).comp (shiftHom (-u) (-v))=RingHom.id _:=by
  apply Polynomial.ringHom_ext
  .intro p
   simp[shiftHom,Polynomial.taylor_taylor]
  .simp[shiftHom,Polynomial.taylor_apply]
 exact RingHom.congr_fun a R
end Inverse
end ut7
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u3d
open uwY ufW
def inputBox (s h q e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box h (fun _=> s) (fun b=> e+1-q*b)
def broadBox (s h q e:ℕ):Finset (ℕ × ℕ × ℕ):=inputBox s (h+s) q (e+q*s)
def multiplesBox (s q d e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box s (fun _=> s) (fun b=> e+q*s+1-(d+q*b))
lemma mem_input (s h q e a b l:ℕ):
  (a,b,l)∈inputBox s h q e↔a<s/\b<h/\q*b+l<=e:=by
 rw[inputBox,mem_box];omega
lemma mem_broad (s h q e a b l:ℕ):
  (a,b,l)∈broadBox s h q e↔a<s/\b<h+s/\q*b+l<=e+q*s:=
 mem_input s (h+s) q (e+q*s) a b l
lemma uAiQ (s q d e a b l:ℕ):
  (a,b,l)∈multiplesBox s q d e↔a<s/\b<s/\d+q*b+l<=e+q*s:=by
 rw[multiplesBox,mem_box];omega
lemma card_input (s h q e:ℕ):
  (inputBox s h q e).card = ∑ b∈Finset.range h,s*(e+1-q*b):=card_box _ _ _
variable {F:Type*} [Field F]
end u3d
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoN
open Polynomial ufW P64C7 u3d
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "Frac" => FractionRing (Polynomial F)
end uAoN
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace uAY4
open Polynomial ufW u3d u9n Module
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma uDAH (S G:Tri)(s h q d e:ℕ)(o:S.natDegree<=h)(n:WtLE 0 q 1 d S)(k:G∈supp (multiplesBox s q d e))(a b l:ℕ)(p:a<s)(j:c3 (S*G) a b l≠0):
  (a,b,l)∈broadBox s h q e:=by
 classical
 by_contra hnot
 apply j;rw[c3_mul]
 refine Finset.sum_eq_zero fun bb hbb=> Finset.sum_eq_zero fun aa haa=>
  Finset.sum_eq_zero fun ll hll=> ?_
 by_cases f:c3 S aa.1 bb.1 ll.1=0
 .simp[f]
 by_cases g:c3 G aa.2 bb.2 ll.2=0
 .simp[g]
 have i:S.coeff bb.1≠0:=by
  intro t;simp[c3,t] at f
 have v:bb.1<=h:=(Polynomial.le_natDegree_of_ne_zero i).trans o
 have c:(aa.2,bb.2,ll.2)∈multiplesBox s q d e:=by
  by_contra c
  exact g (k aa.2 bb.2 ll.2 c)
 have m:=(uAiQ s q d e aa.2 bb.2 ll.2).mp c;have hS:=n aa.1 bb.1 ll.1 f;have hb:=Finset.HasAntidiagonal.mem_antidiagonal.mp hbb;have hl:=Finset.HasAntidiagonal.mem_antidiagonal.mp hll
 have r:(a,b,l)∈broadBox s h q e:=by
  apply (mem_broad s h q e a b l).mpr;refine ⟨p,by omega,?_⟩
  rw[<- hb,<- hl];nlinarith only[hS,m.2.2]
 exact False.elim (hnot r)
noncomputable def quotientMap (s:ℕ)(S:Tri)(a:Finset (ℕ × ℕ × ℕ)):
  supp (F:=F) a →ₗ[F] (Tri ⧸ residualIdeal s S):=
 (Ideal.Quotient.mkₐ F (residualIdeal s S)).toLinearMap.domRestrict (supp a)
end uAY4
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uADV
open Polynomial ufW P64C7 u3d u9n uAY4 uAoN Module
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma Vpow_support (G:Tri)(s h q e:ℕ)(c:G∈supp (inputBox s h q e)):
  (Polynomial.X:Tri)^s*G∈supp (broadBox s h q e):=by
 intro a b l hnot;unfold c3;rw[Polynomial.coeff_X_pow_mul'];split_ifs with hb
 .apply c a (b-s) l
  intro f;have d:=(mem_input s h q e a (b-s) l).mp f;apply hnot;apply (mem_broad s h q e a b l).mpr;refine ⟨d.1,by omega,?_⟩
  have g:q*b=q*(b-s)+q*s:=by
   rw[<- Nat.mul_add,Nat.sub_add_cancel hb]
  omega
 .simp
noncomputable def phi (S:Tri)(s h q e:ℕ):
  supp (F:=F) (inputBox s h q e) →ₗ[F] (Tri ⧸ residualIdeal s S):=
 (Ideal.Quotient.mkₐ F (residualIdeal s S)).toLinearMap.comp
  ((LinearMap.mulLeft F ((Polynomial.X:Tri)^s)).comp (supp (inputBox s h q e)).subtype)
end uADV
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoM
open ufW P64C7 u3d uADV Module
lemma uCOX (s h q e:ℕ):(inputBox s h q e).card<=s*h*(e+1):=by
 rw[card_input]
 calc
  _ <= ∑ _∈Finset.range h,s*(e+1):=
    Finset.sum_le_sum fun _ _=> Nat.mul_le_mul_left s (Nat.sub_le _ _)
  _=_:=by simp[Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
end uAoM
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u9l
open Polynomial ufW ucV ukO ut7 uwY
 u9n u3d uADV Module
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def xLine (x:F):Tri:=
 Polynomial.C (Polynomial.X-Polynomial.C (Polynomial.C x))
noncomputable def yLine (y:F[X]):Tri:=
 Polynomial.X-Polynomial.C (Polynomial.C y)
def Residual (R H:Tri)(x:F)(y:F[X])(s:ℕ):Prop:=
 ∃ A B:Tri,yLine y^s*H=xLine x^s*A+R*B
lemma uAUj (R:Tri)(x:F)(y:F[X]):
  (lineShift R x y).natDegree<=R.natDegree:=by
 change (Polynomial.map _ (Polynomial.taylor _ R)).natDegree<=R.natDegree;exact Polynomial.natDegree_map_le.trans_eq (Polynomial.natDegree_taylor R _)
noncomputable def restriction (x:F)(y:F[X])(D W q e h s:ℕ):
  supp (F:=F) (auxiliary D W q e h) →ₗ[F] supp (F:=F) (inputBox s h q e):=
 LinearMap.codRestrict (supp (inputBox s h q e))
  ((cut (inputBox s h q e)).comp
   ((u9i.uAF8 x y).comp (supp (auxiliary D W q e h)).subtype))
  (fun H=> cut_mem _ _)
lemma uDLU (x:F)(y:F[X])(D W q e h s:ℕ)(k:y.natDegree<=q)(H:Tri)(i:H∈supp (auxiliary D W q e h)):
  ∀ a b l,a<s->c3 (lineShift H x y) a b l≠0 ->
   (a,b,l)∈inputBox s h q e:=by
 intro a b l ha hn
 have g:H≠0:=by
  intro c;simp[c,lineShift,Polynomial.Bivariate.shift,c3] at hn
 have d:=uAZr D W q e h g i;have j:=uw4 H x y q e d.2.2 k a b l hn
 have f:(lineShift H x y).coeff b≠0:=by
  intro c;simp[c3,c] at hn
 have hb:=(Polynomial.le_natDegree_of_ne_zero f).trans (uAUj H x y);exact (mem_input s h q e a b l).mpr ⟨ha,hb.trans_lt d.2.1,by simpa using j⟩
lemma uDHf (R H:Tri)(x:F)(y:F[X])(s:ℕ)(c:(Polynomial.X:Tri)^s*lineShift H x y∈residualIdeal s (lineShift R x y)):
  Residual R H x y s:=by
 obtain ⟨A,B,he⟩:=Ideal.mem_span_pair.mp c;let a:=shiftHom (-(Polynomial.C x)) (-y)
 have hi (G:Tri):a (lineShift G x y)=G:=by
  change shiftHom (-(Polynomial.C x)) (-y) (shiftHom (Polynomial.C x) y G)=G;simpa [a] using uAlo (-(Polynomial.C x)) (-y) G
 have e:a (U:Tri)=xLine x:=by
  simp[a,U,xLine,shiftHom,Polynomial.taylor_apply,sub_eq_add_neg]
 have d:a (Polynomial.X:Tri)=yLine y:=by
  simp[a,yLine,shiftHom,Polynomial.taylor_apply,sub_eq_add_neg]
 have b:=congrArg a he;simp only[map_add,map_mul,map_pow,hi,e,d] at b;exact ⟨a A,a B,by simpa only [mul_comm] using b.symm⟩
end u9l
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAY6
open Polynomial ukO u9l BCHKSSubstitutionVanish
section Cancellation
variable {B:Type*} [CommRing B] [IsDomain B]
lemma uBW0 (π:B)(i:Prime π)(s m:ℕ)(g h:PowerSeries B)(e: ¬ π∣PowerSeries.constantCoeff g)(d: ∀ ρ≤m,π^s∣PowerSeries.coeff ρ (g*h)):
  ∀ ρ≤m,π^s∣PowerSeries.coeff ρ h:=by
 classical
 intro ρ
 induction ρ using Nat.strong_induction_on with
 | ind ρ ih=>
  intro b
  have f:π^s ∣ ∑ p∈(Finset.antidiagonal ρ).erase (0,ρ),
    PowerSeries.coeff p.1 g*PowerSeries.coeff p.2 h:=by
   apply Finset.dvd_sum;intro p hp;obtain ⟨hne,hp⟩:=Finset.mem_erase.mp hp;have he:=Finset.mem_antidiagonal.mp hp
   have a:p.2<ρ:=by
    by_contra hn
    apply hne;apply Prod.ext<;>omega
   exact dvd_mul_of_dvd_right (ih p.2 a (a.le.trans b)) _
  have c:=d ρ b
  rw[PowerSeries.coeff_mul,
   <- Finset.sum_erase_add _ _ (show (0,ρ)∈Finset.antidiagonal ρ by simp)] at c
  have j:π^s∣PowerSeries.coeff 0 g*PowerSeries.coeff ρ h:=by
   simpa only [add_sub_cancel_left] using dvd_sub c f
  exact i.pow_dvd_of_dvd_mul_left s
   (by simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using e) j
end Cancellation
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma uDiU (R:Tri)(P:F[X])(x z:F)(m:ℕ):
  theta R P z m (xLine x)=PowerSeries.C (Polynomial.X-Polynomial.C x):=by
 rw[uAmn]
 simp[xLine,reorder,u9j.curveEval,uwZ.Ev,
  Polynomial.Bivariate.swap_Y,Polynomial.Bivariate.swap_C_C]
lemma uDyi (P y:F[X])(z:F):
  triEval (yLine y) z P=P-Polynomial.C (y.eval z):=by
 simp[yLine,triEval,specializeZ]
lemma uDiT (R H:Tri)(x z:F)(P y:F[X])(s m ρ:ℕ)(c:Residual R H x y s)(d:P.eval x≠y.eval z)(b:triEval R z P=0)(h:ρ<=m):
  (Polynomial.X-Polynomial.C x)^s∣PowerSeries.coeff ρ (theta R P z m H):=by
 obtain ⟨A,B,he⟩:=c;let π:F[X]:=Polynomial.X-Polynomial.C x;let g:=theta R P z m (yLine y)^s
 have e: ¬ π∣PowerSeries.constantCoeff g:=by
  rw[Polynomial.dvd_iff_isRoot];change ¬ Polynomial.eval x (PowerSeries.constantCoeff g)=0;dsimp[g];rw[map_pow,uBhK,uDyi];simpa using pow_ne_zero s (sub_ne_zero.mpr d)
 apply uBW0 π (Polynomial.prime_X_sub_C x) s m g (theta R P z m H) e
  (fun k hk=> ?_) ρ h
 have f:(PowerSeries.X:PowerSeries (F[X]))^(m+1)∣theta R P z m (R*B):=by
  rw[map_mul];exact dvd_mul_of_dvd_left (theta_self R P z m b) _
 have i:=PowerSeries.X_pow_dvd_iff.mp f k (by omega)
 have a:=congrArg (theta R P z m) he;rw[map_mul,map_pow,map_add,map_mul,map_pow,uDiU] at a;change g*theta R P z m H=_ at a;rw[a,map_add,i,add_zero,<- map_pow,PowerSeries.coeff_C_mul];exact dvd_mul_right _ _
end uAY6
end ProximityPrize.SubmissionBinaryLower
end
end
end UnitGroupOfP64C7Residual
