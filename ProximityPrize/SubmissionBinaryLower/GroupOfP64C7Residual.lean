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
def BW5 (F:S[X]) (d L:S):ℕ->S[X]->Prop
 | 0,_=>True
 | n+1,G=>∃ q:S,G.coeff 0=L*q/\
   BW5 F d L n ((C d*G-F*C q).divX)
theorem RpD (F:S[X]) (d L:S) (hF:F.coeff 0=d*L)
  (n:ℕ) (G:S[X]) (h:BW5 F d L n G):
  ∃ U V:S[X],C d^n*G=F*U+X^n*V:=by
 induction n generalizing G with
 | zero=>exact ⟨0,G,by simp⟩
 | succ n ih=>
  obtain ⟨q,hq,CMk⟩:=h
  let B:=C d*G-F*C q
  have h0:B.coeff 0=0:=by simp[B,hF,hq];ring
  have hdiv:B=X*B.divX:=by
   simpa [h0,mul_comm] using (B.divX_mul_X_add).symm
  obtain ⟨U,V,hUV⟩:=ih B.divX CMk
  refine ⟨C d^n*C q+X*U,V,?_⟩
  calc
   C d^(n+1)*G=C d^n*(F*C q+B):=by dsimp[B];rw[pow_succ];ring
   _=C d^n*(F*C q)+X*(C d^n*B.divX):=by linear_combination C d^n*hdiv
   _=_:=by rw[hUV,pow_succ];ring
theorem On3 {T:Type*} [CommRing T] (ev:S[X]→+*T) (π:T)
  (F G:S[X]) (d L:S) (hF:F.coeff 0=d*L) (n:ℕ)
  (rows:BW5 F d L n G)
  (hf:ev F=0) (ht:ev X=π^2) (hu:IsCoprime π (ev (C d))):
  π^(2*n)∣ev G:=by
 obtain ⟨U,V,h⟩:=RpD F d L hF n G rows
 have hv:=congrArg ev h
 simp only[map_mul,map_pow,map_add,hf,zero_mul,zero_add,ht,<-pow_mul] at hv
 have BHW:IsCoprime (π^(2*n)) (ev (C d)^n):=hu.pow
 exact BHW.dvd_of_dvd_mul_left ⟨_,hv⟩
end ProximityPrize.SubmissionBinaryLower.ukL
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ufW
open Polynomial Module
section Coeff
variable {F:Type*} [CommSemiring F]
noncomputable def c3 (f:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ):F:=
 ((f.coeff b).coeff a).coeff l
noncomputable def IvR (a b l:ℕ):Polynomial (Polynomial (Polynomial F)):=
 monomial b (monomial a (monomial l 1))
lemma RkI (a b l a' b' l':ℕ):
  c3 (IvR (F:=F) a b l) a' b' l'=if a=a'/\b=b'/\l=l' then 1 else 0:=by
 unfold c3 IvR
 rw[coeff_monomial,Finsupp.single_apply]
 by_cases hb:b=b'
 .rw[if_pos hb,coeff_monomial,Finsupp.single_apply]
  by_cases ha:a=a'
  .rw[if_pos ha,coeff_monomial,Finsupp.single_apply]
   by_cases hl:l=l'
   .simp[ha,hb,hl]
   .simp[hl]
  .simp[ha]
 .simp[hb]
lemma EYG (f g:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ):
  c3 (f+g) a b l=c3 f a b l+c3 g a b l:=by simp[c3]
lemma JjO (a b l:ℕ):c3 (0:Polynomial (Polynomial (Polynomial F))) a b l=0:=by
 simp[c3]
lemma u92 (c:F) (f:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ):
  c3 (c • f) a b l=c*c3 f a b l:=by simp[c3,Polynomial.coeff_smul]
lemma Foj {ι:Type*} (s:Finset ι) (f:ι ->Polynomial (Polynomial (Polynomial F)))
  (a b l:ℕ):c3 (∑ i∈s,f i) a b l=∑ i∈s,c3 (f i) a b l:=by
 simp[c3,finsetSum_coeff]
lemma O0m {f g:Polynomial (Polynomial (Polynomial F))} (h:∀ a b l,c3 f a b l=c3 g a b l):
  f=g:=by
 ext b a l
 exact h a b l
lemma LWC (f g:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ):
  c3 (f*g) a b l=∑ bb∈Finset.HasAntidiagonal.antidiagonal b,
   ∑ aa∈Finset.HasAntidiagonal.antidiagonal a,∑ ll∈Finset.HasAntidiagonal.antidiagonal l,c3 f aa.1 bb.1 ll.1*c3 g aa.2 bb.2 ll.2:=by
 simp only[c3,coeff_mul,finsetSum_coeff]
end Coeff
section Weight
variable {F:Type*} [CommSemiring F]
def At9 (α β γ k:ℕ) (f:Polynomial (Polynomial (Polynomial F))):Prop:=
 ∀ a b l,c3 f a b l≠0 ->α*a+β*b+γ*l<=k
theorem At9.mul {α β γ k k':ℕ} {f g:Polynomial (Polynomial (Polynomial F))}
  (hf:At9 α β γ k f) (hg:At9 α β γ k' g):At9 α β γ (k+k') (f*g):=by
 intro a b l UA
 by_contra hlt
 apply UA
 rw[LWC]
 refine Finset.sum_eq_zero fun bb hbb=>Finset.sum_eq_zero fun aa haa=>
  Finset.sum_eq_zero fun ll hll=>?_
 simp only[Finset.HasAntidiagonal.mem_antidiagonal] at hbb haa hll
 by_cases h1:c3 f aa.1 bb.1 ll.1=0
 .rw[h1,zero_mul]
 by_cases h2:c3 g aa.2 bb.2 ll.2=0
 .rw[h2,mul_zero]
 exfalso
 have e1:=hf _ _ _ h1
 have e2:=hg _ _ _ h2
 apply hlt
 rw[<-hbb,<-haa,<-hll]
 nlinarith
lemma At9.mono {α β γ k k':ℕ} {f:Polynomial (Polynomial (Polynomial F))}
  (hf:At9 α β γ k f) (hk:k<=k'):At9 α β γ k' f:=
 fun a b l h=>(hf a b l h).trans hk
end Weight
section Supp
variable {F:Type*} [Field F]
def supp (T:Finset (ℕ × ℕ × ℕ)):Submodule F (Polynomial (Polynomial (Polynomial F))) where
 carrier:={f | ∀ a b l,(a,b,l) ∉ T ->c3 f a b l=0}
 add_mem' hf hg a b l h:=by rw[EYG,hf a b l h,hg a b l h,add_zero]
 zero_mem' a b l _:=JjO a b l
 smul_mem' c f hf a b l h:=by rw[u92,hf a b l h,mul_zero]
@[instance_reducible] noncomputable instance (T:Finset (ℕ × ℕ × ℕ)):
  AddCommGroup (supp (F:=F) T):=
 @Submodule.addCommGroup F (Polynomial (Polynomial (Polynomial F))) _ _ _ (supp T)
lemma OkL {T T':Finset (ℕ × ℕ × ℕ)} (h:T ⊆ T'):supp (F:=F) T<=supp T':=
 fun _ hf a b l hn=>hf a b l (fun hm=>hn (h hm))
noncomputable def B5O (T:Finset (ℕ × ℕ × ℕ)):
  (T ->F)→ₗ[F] Polynomial (Polynomial (Polynomial F)):=
 Fintype.linearCombination F (fun q:T=>IvR (F:=F) q.1.1 q.1.2.1 q.1.2.2)
noncomputable def DFe (T:Finset (ℕ × ℕ × ℕ)):
  Polynomial (Polynomial (Polynomial F))→ₗ[F] (T ->F) where
 toFun f q:=c3 f q.1.1 q.1.2.1 q.1.2.2
 map_add' f g:=by ext q;simp[EYG]
 map_smul' c f:=by ext q;simp[u92]
lemma G1h (T:Finset (ℕ × ℕ × ℕ)) (c:T ->F) (a b l:ℕ):
  c3 (B5O T c) a b l=if h:(a,b,l)∈T then c ⟨(a,b,l),h⟩ else 0:=by
 rw[B5O,Fintype.linearCombination_apply,Foj]
 simp only[u92,RkI]
 split_ifs with h
 .rw[Fintype.sum_eq_single ⟨(a,b,l),h⟩]
  .simp
  .intro q hq
   have:¬(q.1.1=a/\q.1.2.1=b/\q.1.2.2=l):=by
    rintro ⟨h1,h2,h3⟩
    apply hq
    ext<;>simp[h1,h2,h3]
   simp[this]
 .refine Finset.sum_eq_zero fun q _=>?_
  have:¬(q.1.1=a/\q.1.2.1=b/\q.1.2.2=l):=by
   rintro ⟨h1,h2,h3⟩
   apply h
   have:q.1=(a,b,l):=by ext<;>simp[h1,h2,h3]
   exact this ▸ q.2
  simp[this]
lemma u6f (T:Finset (ℕ × ℕ × ℕ)) (c:T ->F):B5O T c∈supp T:=by
 intro a b l h
 rw[G1h,dif_neg h]
lemma MvC {T:Finset (ℕ × ℕ × ℕ)} {f:Polynomial (Polynomial (Polynomial F))}
  (hf:f∈supp T):B5O T (DFe T f)=f:=by
 refine O0m fun a b l=>?_
 rw[G1h]
 split_ifs with h
 .rfl
 .exact (hf a b l h).symm
lemma Jmx (T:Finset (ℕ × ℕ × ℕ)) (c:T ->F):DFe T (B5O T c)=c:=by
 ext q
 change c3 (B5O T c) q.1.1 q.1.2.1 q.1.2.2=c q
 rw[G1h,dif_pos q.2]
lemma Jj8 (T:Finset (ℕ × ℕ × ℕ)):Function.Injective (B5O (F:=F) T):=
 Function.LeftInverse.injective (Jmx T)
lemma M2y (T:Finset (ℕ × ℕ × ℕ)):LinearMap.range (B5O (F:=F) T)=supp T:=by
 ext f
 constructor
 .rintro ⟨c,rfl⟩
  exact u6f T c
 .intro hf
  exact ⟨_,MvC hf⟩
theorem JnB (T:Finset (ℕ × ℕ × ℕ)):finrank F (supp (F:=F) T)=T.card:=by
 rw[<-M2y,LinearMap.finrank_range_of_inj (Jj8 T),
  Module.finrank_fintype_fun_eq_card,Fintype.card_coe]
instance (T:Finset (ℕ × ℕ × ℕ)):Module.Finite F (supp (F:=F) T):=by
 rw[<-M2y]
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
abbrev AEG (K:Type*) [Field K]:=Polynomial (Polynomial (Polynomial K))
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (AEG K):=AddMonoidAlgebra.commRing
def box (r w z:ℕ):Finset (ℕ × ℕ × ℕ):=
 Finset.range (r+1) ×ˢ (Finset.range (w+1) ×ˢ Finset.range (z+1))
def EHW (s J T H i:ℕ):=box (s+3*i) (J+5*i) (T+i*H)
def EHp (s J T H d i:ℕ):=box (s+3*i) (J+5*i-d) (T+i*H-H)
theorem BMC (r w z:ℕ):(box r w z).card=(r+1)*((w+1)*(z+1)):=by
 simp[box]
abbrev Aux (K:Type*) (b:ℕ) (B:ℕ ->Finset (ℕ×ℕ×ℕ)):=
 (i:Fin b) ->(B i.val ->K)
variable {U:Type*} [AddCommGroup U] [Module K U]
noncomputable def Oy7:(AEG K)[X] →ₗ[K] (AEG K)[X] where
 toFun p:=p.divX
 map_add' _ _:=divX_add
 map_smul' c p:=by apply Polynomial.ext;intro n;simp only[coeff_divX,Polynomial.coeff_smul,RingHom.id_apply]
noncomputable def Omv:AEG K→ₗ[K] (AEG K)[X] where
 toFun p:=C p
 map_add' _ _:=map_add _ _ _
 map_smul' c p:=by exact (Polynomial.smul_C c p).symm
noncomputable def OTQ:(AEG K)[X] →ₗ[K] AEG K where
 toFun p:=p.coeff 0
 map_add' _ _:=coeff_add _ _ _
 map_smul' _ _:=Polynomial.coeff_smul _ _ _
noncomputable def Ow (F:(AEG K)[X]) (a:AEG K)
  (g:U→ₗ[K] (AEG K)[X]) (Q:ℕ ->U→ₗ[K] AEG K):ℕ ->U→ₗ[K] (AEG K)[X]
 | 0=>g
 | i+1=>Oy7.comp
   (((LinearMap.mulLeft K (C a)).comp (Ow F a g Q i)) -
    ((LinearMap.mulLeft K F).comp (Omv.comp (Q i))))
noncomputable def Ep0 (F:(AEG K)[X]) (a L:AEG K)
  (g:U→ₗ[K] (AEG K)[X]) (Q:ℕ ->U→ₗ[K] AEG K) (i:ℕ):U→ₗ[K] AEG K:=
 OTQ.comp (Ow F a g Q i)-(LinearMap.mulLeft K L).comp (Q i)
noncomputable def equations (F:(AEG K)[X]) (a L:AEG K)
  (g:U→ₗ[K] (AEG K)[X]) (Q:ℕ ->U→ₗ[K] AEG K)
  (b:ℕ) (rows:ℕ ->Finset (ℕ×ℕ×ℕ)):U→ₗ[K] ((i:Fin b) ->rows i.val ->K):=
 LinearMap.pi fun i=>(DFe (rows i.val)).comp (Ep0 F a L g Q i.val)
theorem JpB (F:(AEG K)[X]) (a L:AEG K)
  (g:U→ₗ[K] (AEG K)[X]) (Q:ℕ ->U→ₗ[K] AEG K)
  (b:ℕ) (rows:ℕ ->Finset (ℕ×ℕ×ℕ)) (u:U)
  (cover:∀ i<b,Ep0 F a L g Q i u∈supp (rows i))
  (zero:equations F a L g Q b rows u=0) (i:ℕ) (hi:i<b):
  ((Ow F a g Q i) u).coeff 0=L*(Q i u):=by
 have h:DFe (rows i) (Ep0 F a L g Q i u)=0:=congrFun zero ⟨i,hi⟩
 have e:=MvC (cover i hi)
 rw[h,map_zero] at e
 exact sub_eq_zero.mp e.symm
theorem JpC (F:(AEG K)[X]) (a L:AEG K)
  (g:U→ₗ[K] (AEG K)[X]) (Q:ℕ ->U→ₗ[K] AEG K)
  (b:ℕ) (rows:ℕ ->Finset (ℕ×ℕ×ℕ)) (u:U)
  (cover:∀ i<b,Ep0 F a L g Q i u∈supp (rows i))
  (zero:equations F a L g Q b rows u=0):
  BW5 F a L b (g u):=by
 have go (n i:ℕ) (bound:i+n<=b):BW5 F a L n (Ow F a g Q i u):=by
  induction n generalizing i with
  | zero=>trivial
  | succ n ih=>
   refine ⟨Q i u,JpB F a L g Q b rows u cover zero i (by omega),?_⟩
   exact ih (i+1) (by omega)
 exact go b 0 (by omega)
theorem M7J (F:(AEG K)[X]) (a L:AEG K) (hn:L≠0)
  (g:U→ₗ[K] (AEG K)[X]) (Q:ℕ ->U→ₗ[K] AEG K)
  (b:ℕ) (rows:ℕ ->Finset (ℕ×ℕ×ℕ)) (u:U)
  (cover:∀ i<b,Ep0 F a L g Q i u∈supp (rows i))
  (zero:equations F a L g Q b rows u=0) (hg:g u=0):
  ∀ i<b,Q i u=0:=by
 have go (i:ℕ) (hi:i<=b):Ow F a g Q i u=0:=by
  induction i with
  | zero=>exact hg
  | succ i ih=>
   have FKU:=ih (by omega)
   have hq:=JpB F a L g Q b rows u cover zero i (by omega)
   rw[FKU,coeff_zero] at hq
   have hq':=(mul_eq_zero.mp hq.symm).resolve_left hn
   change (C a*(Ow F a g Q i u)-F*C (Q i u)).divX=0
   simp[FKU,hq']
 intro i hi
 have hq:=JpB F a L g Q b rows u cover zero i hi
 rw[go i hi.le,coeff_zero] at hq
 exact (mul_eq_zero.mp hq.symm).resolve_left hn
end ProximityPrize.SubmissionBinaryLower.udC
end
section
namespace ProximityPrize.SubmissionBinaryLower.ueF
open Polynomial ufW udC
set_option maxHeartbeats 1200000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
structure Bounds (p:AEG K) (r w z:ℕ):Prop where
 slope:At9 1 0 0 r p
 Cck:At9 0 1 0 w p
 AAq:At9 0 0 1 z p
theorem B5D (p:AEG K) (r w z:ℕ):p∈supp (box r w z)↔Bounds p r w z:=by
 constructor
 .intro h
  have Dn1 (a b l:ℕ) (hn:c3 p a b l≠0):a<=r/\b<=w/\l<=z:=by
   have hp:(a,b,l)∈box r w z:=by
    by_contra ha
    exact hn (h a b l ha)
   simpa [box] using hp
  exact ⟨fun a b l h=>by simpa using (Dn1 a b l h).1,
   fun a b l h=>by simpa using (Dn1 a b l h).2.1,
   fun a b l h=>by simpa using (Dn1 a b l h).2.2⟩
 .intro h a b l ha
  by_contra hn
  apply ha
  have a1:=h.slope a b l hn
  have a2:=h.Cck a b l hn
  have a3:=h.AAq a b l hn
  simpa [box] using (show a<=r/\b<=w/\l<=z by simp at a1 a2 a3;exact ⟨a1,a2,a3⟩)
theorem Bounds.mul {p q:AEG K} {r w z r' w' z':ℕ} (h:Bounds p r w z)
  (h':Bounds q r' w' z'):Bounds (p*q) (r+r') (w+w') (z+z'):=
 ⟨h.slope.mul h'.slope,h.Cck.mul h'.Cck,h.AAq.mul h'.AAq⟩
theorem Bounds.mono {p:AEG K} {r w z r' w' z':ℕ} (h:Bounds p r w z)
  (hr:r<=r') (hw:w<=w') (hz:z<=z'):Bounds p r' w' z':=
 ⟨h.slope.mono hr,h.Cck.mono hw,h.AAq.mono hz⟩
theorem Bounds.sub {p q:AEG K} {r w z:ℕ} (h:Bounds p r w z) (h':Bounds q r w z):
  Bounds (p-q) r w z:=by
 apply (B5D _ _ _ _).mp
 intro a b l ho
 have hp:=(B5D _ _ _ _).mpr h a b l ho
 have hq:=(B5D _ _ _ _).mpr h' a b l ho
 change ((p.coeff b).coeff a).coeff l=0 at hp
 change ((q.coeff b).coeff a).coeff l=0 at hq
 simp only[c3,coeff_sub,hp,hq,sub_self]
variable {U:Type*} [AddCommGroup U] [Module K U]
theorem covered (F:(AEG K)[X]) (a L:AEG K)
  (g:U→ₗ[K] (AEG K)[X]) (Q:ℕ ->U→ₗ[K] AEG K) (u:U)
  (mR J T H d b:ℕ) (hT:H<=T) (hd:d<=J)
  (hF:∀ j,Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG:∀ j,Bounds ((g u).coeff j) (mR+3*j) J T)
  (hQ:∀ i<b,Bounds (Q i u) (mR+3*i) (J+5*i-d) (T+i*H-H)):
  ∀ i<b,Ep0 F a L g Q i u∈supp (EHW mR J T H i):=by
 have step (i:ℕ) (hi:i<=b) (j:ℕ):
   Bounds ((Ow F a g Q i u).coeff j) (mR+3*(i+j)) (J+5*i) (T+i*H):=by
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
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ufW
open Polynomial
section Order
variable {K:Type*} [CommSemiring K]
def Fk3 (k:ℕ) (f:Polynomial (Polynomial K)):Prop:=
 ∀ a b,a+b<k->(f.coeff b).coeff a=0
theorem SUN {k l:ℕ} {f g:Polynomial (Polynomial K)} (hf:Fk3 k f)
  (hg:Fk3 l g):Fk3 (k+l) (f*g):=by
 intro a b hab
 rw[coeff_mul,finsetSum_coeff]
 refine Finset.sum_eq_zero fun ij hij=>?_
 rw[coeff_mul]
 refine Finset.sum_eq_zero fun aa haa=>?_
 simp only[Finset.HasAntidiagonal.mem_antidiagonal] at hij haa
 by_cases h1:aa.1+ij.1<k
 .rw[hf _ _ h1,zero_mul]
 .rw[hg _ _ (by omega),mul_zero]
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
variable (s μ:ℕ) (S:Polynomial (Polynomial K))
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
noncomputable def MG (T:Finset (ℕ × ℕ × ℕ)):Tri→ₗ[F] Tri:=
 (B5O T).comp (DFe T)
lemma OyR (T:Finset (ℕ × ℕ × ℕ)) (R:Tri) (a b l:ℕ):
  c3 (MG T R) a b l=if (a,b,l)∈T then c3 R a b l else 0:=by
 classical
 rw[MG,LinearMap.comp_apply,G1h]
 split_ifs<;>rfl
lemma LRV (T:Finset (ℕ × ℕ × ℕ)) (R:Tri):MG T R∈supp T:=
 u6f T (DFe T R)
lemma LE2 (s:ℕ) (R:Tri):
  U^s∣R↔∀ a b,a<s->(R.coeff b).coeff a=0:=by
 rw[U,<-Polynomial.C_pow,Polynomial.C_dvd_iff_dvd_coeff]
 constructor
 .intro h a b ha
  exact Polynomial.X_pow_dvd_iff.mp (h b) a ha
 .intro h b
  exact Polynomial.X_pow_dvd_iff.mpr (fun a ha=>h a b ha)
lemma SBh (s:ℕ) (T:Finset (ℕ × ℕ × ℕ)) (R:Tri)
  (hT:∀ p∈T,p.1<s) (hR:R∈supp T) (hd:U^s∣R):R=0:=by
 ext b a l
 by_cases ha:a<s
 .have hz:=(LE2 s R).mp hd a b ha
  simp[hz]
 .exact hR a b l (fun hp=>ha (hT _ hp))
lemma IZV (s:ℕ) (T:Finset (ℕ × ℕ × ℕ)) (R:Tri)
  (Da5:∀ a b l,a<s->c3 R a b l≠0->(a,b,l)∈T):
  U^s∣R-MG T R:=by
 classical
 apply (LE2 s _).mpr
 intro a b ha
 ext l
 change c3 (R-MG T R) a b l=0
 have hc:c3 (R-MG T R) a b l=c3 R a b l-c3 (MG T R) a b l:=by
  simp[c3]
 rw[hc,OyR]
 by_cases hp:(a,b,l)∈T
 .simp[hp]
 .have hz:c3 R a b l=0:=by
   by_contra hn
   exact hp (Da5 a b l ha hn)
  simp[hp,hz]
lemma Otp:Prime (U:Tri):=
 Polynomial.prime_C_iff.mpr Polynomial.prime_X
lemma OjT (S:Tri)
  (hS:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0):¬ U∣S:=by
 intro hd
 apply hS
 refine Polynomial.ext_iff.2 fun b=>?_
 have hb:=(Polynomial.C_dvd_iff_dvd_coeff _ S).mp hd b
 have hz:=Polynomial.X_dvd_iff.mp hb
 simpa using hz
noncomputable def GSc (S:Tri) (BT MT:Finset (ℕ × ℕ × ℕ)):
  supp (F:=F) MT→ₗ[F] supp (F:=F) BT:=
 LinearMap.codRestrict (supp BT)
  ((MG BT).comp ((LinearMap.mulLeft F S).comp (supp MT).subtype))
  (fun G=>LRV BT (S*G.1))
lemma SQj (S:Tri) (BT MT:Finset (ℕ × ℕ × ℕ)) (G:supp (F:=F) MT):
  (GSc S BT MT G).1=MG BT (S*G.1):=rfl
theorem SQh (S:Tri) (s:ℕ) (BT MT:Finset (ℕ × ℕ × ℕ))
  (hS:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0)
  (hMT:∀ p∈MT,p.1<s)
  (Da5:∀ G∈supp (F:=F) MT,∀ a b l,
   a<s->c3 (S*G) a b l≠0->(a,b,l)∈BT):
  Function.Injective (GSc S BT MT):=by
 apply (injective_iff_map_eq_zero (GSc S BT MT)).mpr
 intro G hG
 apply Subtype.ext
 have hc:MG BT (S*G.1)=0:=congrArg Subtype.val hG
 have hd:=IZV s BT (S*G.1) (Da5 G.1 G.2)
 rw[hc,sub_zero] at hd
 have hdiv:U^s∣G.1:=Otp.pow_dvd_of_dvd_mul_left s (OjT S hS) hd
 exact SBh s MT G.1 hMT G.2 hdiv
noncomputable def DmP (s:ℕ) (S:Tri):Ideal Tri:=
 Ideal.span {U^s,S}
lemma M4N (s:ℕ) (S:Tri):U^s∈DmP s S:=
 Ideal.subset_span (by simp)
lemma Sjd (s:ℕ) (S:Tri):S∈DmP s S:=
 Ideal.subset_span (by simp)
theorem SQi (S:Tri) (s:ℕ) (BT MT:Finset (ℕ × ℕ × ℕ))
  (Da5:∀ G∈supp (F:=F) MT,∀ a b l,
   a<s->c3 (S*G) a b l≠0->(a,b,l)∈BT) (G:supp (F:=F) MT):
  (GSc S BT MT G).1∈DmP s S:=by
 have hs:S*G.1∈DmP s S:=Ideal.mul_mem_right _ _ (Sjd s S)
 obtain ⟨Q,hQ⟩:=IZV s BT (S*G.1) (Da5 G.1 G.2)
 have hd:S*G.1-MG BT (S*G.1)∈DmP s S:=by
  rw[hQ]
  exact Ideal.mul_mem_right _ _ (M4N s S)
 have h:=sub_mem hs hd
 simpa only [SQj,sub_sub_cancel] using h
end u9n
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uwZ
open PowerSeries
structure BId (B:Type*) [CommRing B] where
 mem:ℤ->B->Prop
 zero_mem:∀ n,mem n 0
 add_mem:∀ {n:ℤ} {x y:B},mem n x->mem n y->mem n (x+y)
 neg_mem:∀ {n:ℤ} {x:B},mem n x->mem n (-x)
 mul_mem:∀ {n m:ℤ} {x y:B},mem n x->mem m y->mem (n+m) (x*y)
 one_mem:mem 0 1
variable {B:Type*} [CommRing B]
namespace BId
variable (G:BId B)
lemma FlO {n m:ℤ} {x:B} (h:n=m) (hx:G.mem n x):G.mem m x:=h ▸ hx
lemma sum_mem {ι:Type*} (s:Finset ι) {n:ℤ} (f:ι->B) (h:∀ i∈s,G.mem n (f i)):
  G.mem n (∑ i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using G.zero_mem n
 | insert a s ha ih=>
   rw[Finset.sum_insert ha]
   exact G.add_mem (h a (Finset.mem_insert_self _ _))
    (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
lemma pow_mem {n:ℤ} {x:B} (hx:G.mem n x) (k:ℕ):G.mem (k*n) (x^k):=by
 induction k with
 | zero=>simpa using G.one_mem
 | succ k ih=>
   rw[pow_succ]
   exact G.FlO (by push_cast;ring) (G.mul_mem ih hx)
def ord (π:B):BId B where
 mem n x:=π^n.toNat∣x
 zero_mem _:=dvd_zero _
 add_mem h h':=dvd_add h h'
 neg_mem h:=(dvd_neg).mpr h
 mul_mem {n m x y} h h':=by
  refine dvd_trans ?_ (mul_dvd_mul h h')
  rw[<-pow_add]
  exact pow_dvd_pow _ (by omega)
 one_mem:=by simp
end BId
def Epp (K:Type*) [Field K]:BId (Polynomial K) where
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
  have:=Polynomial.natDegree_add_le x y
  omega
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
def BpL (G:BId B) (α β:ℤ) (g:B⟦X⟧):Prop:=∀ k:ℕ,G.mem (α+β*k) (coeff k g)
namespace BpL
variable {G:BId B} {α α' β:ℤ} {g g':B⟦X⟧}
lemma congr (h:α=α') (hg:BpL G α β g):BpL G α' β g:=h ▸ hg
lemma zero:BpL G α β 0:=fun k=>by simpa using G.zero_mem _
lemma neg (hg:BpL G α β g):BpL G α β (-g):=fun k=>by
 simpa using G.neg_mem (hg k)
lemma sum {ι:Type*} (s:Finset ι) (f:ι->B⟦X⟧) (h:∀ i∈s,BpL G α β (f i)):
  BpL G α β (∑ i∈s,f i):=fun k=>by
 rw[map_sum]
 exact G.sum_mem s _ fun i hi=>h i hi k
lemma mul (hg:BpL G α β g) (hg':BpL G α' β g'):BpL G (α+α') β (g*g'):=fun k=>by
 rw[coeff_mul]
 refine G.sum_mem _ _ fun p hp=>?_
 have hp':=Finset.HasAntidiagonal.mem_antidiagonal.mp hp
 refine G.FlO ?_ (G.mul_mem (hg p.1) (hg' p.2))
 rw[<-hp']
 push_cast
 ring
lemma pow (hg:BpL G α β g) (n:ℕ):BpL G (n*α) β (g^n):=by
 induction n with
 | zero=>
   intro k
   rw[pow_zero,coeff_one]
   split_ifs with hk
   .subst hk;simpa using G.one_mem
   .exact G.zero_mem _
 | succ n ih=>
   rw[pow_succ]
   exact (ih.mul hg).congr (by push_cast;ring)
lemma Ino {c:B} {γ:ℤ} (hc:G.mem γ c):BpL G γ β (C c):=fun k=>by
 rw[coeff_C]
 split_ifs with hk
 .subst hk;simpa using hc
 .exact G.zero_mem _
lemma Lcv:BpL G (-β) β (X:B⟦X⟧):=fun k=>by
 rw[coeff_X]
 split_ifs with hk
 .subst hk;simpa using G.one_mem
 .exact G.zero_mem _
end BpL
noncomputable def Ev (x y:B⟦X⟧):Polynomial (Polynomial B)→+*B⟦X⟧:=
 Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C y) x
lemma Flh (x y:B⟦X⟧) (g:Polynomial (Polynomial B)):
  Ev x y g=g.eval₂ (Polynomial.eval₂RingHom C y) x:=rfl
lemma Ich (x y:B⟦X⟧) (g:Polynomial (Polynomial B)) (N:ℕ) (hN:g.natDegree<N):
  Ev x y g=∑ a∈Finset.range N,∑ b∈Finset.range ((g.coeff a).natDegree+1),
   C ((g.coeff a).coeff b)*y^b*x^a:=by
 rw[Flh,Polynomial.eval₂_eq_sum_range' _ hN]
 refine Finset.sum_congr rfl fun a _=>?_
 rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range,Finset.sum_mul]
lemma OUs (x y:B⟦X⟧) (a b:ℕ) (c:B):
  Ev x y (Polynomial.monomial a (Polynomial.monomial b c))=C c*y^b*x^a:=by
 simp[Flh,Polynomial.eval₂_monomial]
theorem LR7 {G:BId B} {αx αy β γ:ℤ} {x y:B⟦X⟧} (hx:BpL G αx β x)
  (hy:BpL G αy β y) (g:Polynomial (Polynomial B))
  (hg:∀ a b:ℕ,G.mem (γ-a*αx-b*αy) ((g.coeff a).coeff b)):
  BpL G γ β (Ev x y g):=by
 rw[Ich x y g (g.natDegree+1) (Nat.lt_succ_self _)]
 refine BpL.sum _ _ fun a _=>BpL.sum _ _ fun b _=>?_
 exact (((BpL.Ino (hg a b)).mul (hy.pow b)).mul (hx.pow a)).congr (by ring)
lemma JlY (x y:B⟦X⟧) (g:Polynomial (Polynomial B)) (hx:constantCoeff x=0)
  (hy:constantCoeff y=0):constantCoeff (Ev x y g)=(g.coeff 0).coeff 0:=by
 rw[Ich x y g (g.natDegree+1) (Nat.lt_succ_self _),map_sum]
 rw[Finset.sum_eq_single 0]
 .rw[map_sum,Finset.sum_eq_single 0]
  .simp
  .intro b _ hb
   simp[map_mul,map_pow,hy,zero_pow hb]
  .intro h;simp at h
 .intro a _ ha
  rw[map_sum]
  refine Finset.sum_eq_zero fun b _=>?_
  simp[map_mul,map_pow,hx,zero_pow ha]
 .intro h;simp at h
lemma RqV (q:Polynomial B) (y:B⟦X⟧) (hy:constantCoeff y=0):
  constantCoeff (q.eval₂ C y)=q.coeff 0:=by
 rw[Polynomial.eval₂_eq_sum_range,map_sum,Finset.sum_eq_single 0]
 .simp
 .intro b _ hb
  simp[map_mul,map_pow,hy,zero_pow hb]
 .intro h;simp at h
noncomputable def D0k (f:Polynomial (Polynomial B)) (s:B) (a b:ℕ):B:=
 if 2<=a+2*b then (f.coeff a).coeff b*s^(a+2*b-2) else 0
noncomputable def red (f:Polynomial (Polynomial B)) (s:B):Polynomial (Polynomial B):=
 ∑ a∈Finset.range (f.natDegree+2),∑ b∈Finset.range ((f.coeff a).natDegree+1),
  Polynomial.monomial a (Polynomial.monomial b (D0k f s a b))
lemma Ic1 (f:Polynomial (Polynomial B)) (s:B) (a b:ℕ):
  ((red f s).coeff a).coeff b=D0k f s a b:=by
 classical
 simp only[red,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 simp only[apply_ite (fun p:Polynomial B=>p.coeff b),Polynomial.coeff_monomial,Finsupp.single_apply,
  Polynomial.coeff_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
  Finset.mem_range]
 split_ifs with ha hb
 .rfl
 .have:(f.coeff a).coeff b=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp[D0k,this]
 .have:f.coeff a=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp[D0k,this]
lemma G3x (f:Polynomial (Polynomial B)) (s:B):
  ((red f s).coeff 0).coeff 0=0:=by
 simp[Ic1,D0k]
lemma JqV (f:Polynomial (Polynomial B)) (s:B):
  ((red f s).coeff 1).coeff 0=0:=by
 simp[Ic1,D0k]
theorem LKj (f:Polynomial (Polynomial B)) (s:B) (h00:(f.coeff 0).coeff 0=0)
  (TD:(f.coeff 1).coeff 0=s) (x y:B⟦X⟧):
  Ev (C s*x) (C (s^2)*y) f=C (s^2)*(x+Ev x y (red f s)):=by
 classical
 rw[Ich _ _ f (f.natDegree+2) (by omega)]
 have I8W:Ev x y (red f s)=∑ a∈Finset.range (f.natDegree+2),
   ∑ b∈Finset.range ((f.coeff a).natDegree+1),C (D0k f s a b)*y^b*x^a:=by
  simp only[red,map_sum,OUs]
 rw[I8W]
 have Axc:∀ a b,C ((f.coeff a).coeff b)*(C (s^2)*y)^b*(C s*x)^a=
   C (s^2)*(C (D0k f s a b)*y^b*x^a)+
    (if a=1/\b=0 then C (s^2)*x else 0):=by
  intro a b
  by_cases h2:2<=a+2*b
  .have UA:¬ (a=1/\b=0):=by omega
   rw[if_neg UA,add_zero,D0k,if_pos h2,mul_pow,mul_pow,<-map_pow,<-map_pow,
    <-pow_mul]
   have:s^(2*b)*s^a=s^2*s^(a+2*b-2):=by
    rw[<-pow_add,<-pow_add];congr 1;omega
   calc
    C ((f.coeff a).coeff b)*(C (s^(2*b))*y^b)*(C (s^a)*x^a)
     =C ((f.coeff a).coeff b*(s^(2*b)*s^a))*y^b*x^a:=by
      simp only[map_mul];ring
    _=_:=by rw[this];simp only[map_mul];ring
  .rw[D0k,if_neg h2]
   rcases (by omega:(a=0/\b=0)\/(a=1/\b=0)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   .simp[h00]
   .simp only[TD,pow_two,map_mul,map_zero,mul_zero,zero_add,true_and,if_true,
     pow_zero,pow_one,mul_one]
    ring
 simp_rw[Axc,Finset.sum_add_distrib,<-Finset.mul_sum]
 rw[mul_add,add_comm]
 congr 1
 rw[Finset.sum_eq_single 1]
 .simp
 .intro a _ ha
  exact Finset.sum_eq_zero fun b _=>by simp[ha]
 .intro h;simp at h
theorem contract (g:Polynomial (Polynomial B)) (hg:((g.coeff 1).coeff 0)=0) (y:B⟦X⟧)
  (hy:constantCoeff y=0) {k:ℕ} (hk:1<=k) {x x':B⟦X⟧} (hx':constantCoeff x'=0)
  (hxx:(X:B⟦X⟧)^k∣x-x'):(X:B⟦X⟧)^(k+1)∣Ev x y g-Ev x' y g:=by
 set Gp:Polynomial B⟦X⟧:=g.map (Polynomial.eval₂RingHom C y) with hGp
 have hev:∀ u,Ev u y g=Gp.eval u:=fun u=>by
  rw[Flh,hGp,Polynomial.eval_map]
 obtain ⟨c,hc⟩:=Polynomial.binomExpansion Gp x' (x-x')
 rw[hev,hev,show x=x'+(x-x') by ring,hc]
 have hd:(X:B⟦X⟧)∣Gp.derivative.eval x':=by
  rw[X_dvd_iff]
  have h1:constantCoeff (Gp.derivative.eval x')=
    (Gp.derivative.map constantCoeff).eval (constantCoeff x'):=by
   rw[Polynomial.eval_map,Polynomial.eval₂_hom]
  rw[h1,hx',<-Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map,
   Polynomial.coeff_derivative]
  simp only[hGp,Polynomial.coeff_map,Polynomial.coe_eval₂RingHom]
  rw[map_mul,RqV _ _ hy,hg,zero_mul]
 obtain ⟨d,hd⟩:=hd
 obtain ⟨e,he⟩:=hxx
 refine ⟨d*e+c*e^2*X^(k-1),?_⟩
 rw[hd,he]
 have:(X:B⟦X⟧)^(2*k)=X^(k+1)*X^(k-1):=by
  rw[<-pow_add];congr 1;omega
 calc
  Gp.eval x'+X*d*(X^k*e)+c*(X^k*e)^2-Gp.eval x'
   =X^(k+1)*(d*e)+c*e^2*X^(2*k):=by ring
  _=_:=by rw[this];ring
noncomputable def iter (g:Polynomial (Polynomial B)):ℕ->B⟦X⟧
 | 0=>0
 | m+1=> -Ev (iter g m) X g
variable (g:Polynomial (Polynomial B)) (h00:(g.coeff 0).coeff 0=0)
 (TD:(g.coeff 1).coeff 0=0)
include h00
lemma G1r (m:ℕ):constantCoeff (iter g m)=0:=by
 cases m with
 | zero=>simp[iter]
 | succ m=>
   rw[iter,map_neg,JlY (iter g m) X g (G1r m) (by simp),h00,neg_zero]
include TD
lemma SMx (m:ℕ):(X:B⟦X⟧)^(m+1)∣iter g (m+1)-iter g m:=by
 induction m with
 | zero=>
   rw[zero_add,pow_one,X_dvd_iff,iter,iter,sub_zero,map_neg,
    JlY (iter g 0) X g (by simp[iter]) (by simp),h00,neg_zero]
 | succ m ih=>
   have:=contract g TD X (by simp) (by omega) (G1r g h00 m) ih
   rw[show iter g (m+1+1)-iter g (m+1)=
    -(Ev (iter g (m+1)) X g-Ev (iter g m) X g) by simp only[iter];ring]
   exact (dvd_neg).mpr this
lemma MpU (m:ℕ):(X:B⟦X⟧)^(m+1)∣iter g m+Ev (iter g m) X g:=by
 have:=SMx g h00 TD m
 rw[show iter g m+Ev (iter g m) X g= -(iter g (m+1)-iter g m) by simp only[iter];ring]
 exact (dvd_neg).mpr this
omit h00 in
theorem SBg (m:ℕ) {x x':B⟦X⟧} (hx:constantCoeff x=0)
  (hx':constantCoeff x'=0) (hr:(X:B⟦X⟧)^(m+1)∣x+Ev x X g)
  (hr':(X:B⟦X⟧)^(m+1)∣x'+Ev x' X g):(X:B⟦X⟧)^(m+1)∣x-x':=by
 have key:∀ k,1<=k->k<=m+1->(X:B⟦X⟧)^k∣x-x':=by
  intro k hk1 hkm
  induction k with
  | zero=>omega
  | succ k ih=>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    .rw[zero_add,pow_one,X_dvd_iff,map_sub,hx,hx',sub_zero]
    have hc:=contract g TD X (by simp) hk hx' (ih hk (by omega))
    have h1:(X:B⟦X⟧)^(k+1)∣x+Ev x X g:=
     dvd_trans (pow_dvd_pow _ hkm) hr
    have h2:(X:B⟦X⟧)^(k+1)∣x'+Ev x' X g:=
     dvd_trans (pow_dvd_pow _ hkm) hr'
    have:=dvd_sub (dvd_sub h1 h2) hc
    rwa [show x+Ev x X g-(x'+Ev x' X g)-(Ev x X g-Ev x' X g)=x-x' by ring]
     at this
 exact key (m+1) (by omega) le_rfl
omit h00 TD in
theorem Ojs {G:BId B} {α β:ℤ}
  (hg:∀ a b:ℕ,G.mem (α-a*α+b*β) ((g.coeff a).coeff b)) (m:ℕ):
  BpL G α β (iter g m):=by
 induction m with
 | zero=>exact BpL.zero
 | succ m ih=>
   refine (LR7 ih BpL.Lcv g fun a b=>?_).neg
   exact G.FlO (by ring) (hg a b)
end uwZ
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uADU
open PowerSeries uwZ
variable {B:Type*} [CommRing B]
noncomputable def A1y (f:Polynomial (Polynomial B)) (s:B) (m:ℕ):B⟦X⟧:=
 C s*iter (red f s) m
noncomputable def parameter (s:B):B⟦X⟧:=C (s^2)*X
noncomputable def oI (f:Polynomial (Polynomial B)) (s:B) (m:ℕ):
  Polynomial (Polynomial B)→+*B⟦X⟧:=Ev (A1y f s m) (parameter s)
lemma RqW (f:Polynomial (Polynomial B)) (s:B) (m:ℕ):
  constantCoeff (A1y f s m)=0:=by
 simp[A1y,G1r _ (G3x f s)]
lemma RqY (s:B):constantCoeff (parameter s)=0:=by
 simp[parameter]
lemma RqX (f H:Polynomial (Polynomial B)) (s:B) (m:ℕ):
  constantCoeff (oI f s m H)=(H.coeff 0).coeff 0:=
 JlY _ _ H (RqW f s m) (RqY s)
theorem LD9 (f:Polynomial (Polynomial B)) (s:B) (m:ℕ)
  (h00:(f.coeff 0).coeff 0=0) (TD:(f.coeff 1).coeff 0=s):
  (X:B⟦X⟧)^(m+1)∣oI f s m f:=by
 change X^(m+1)∣Ev (C s*iter (red f s) m) (C (s^2)*X) f
 rw[LKj f s h00 TD]
 exact dvd_mul_of_dvd_right
  (MpU _ (G3x f s) (JqV f s) m) _
lemma SjB {G:BId B} {u v:ℤ} {f:Polynomial (Polynomial B)} {s:B}
  (hs:G.mem v s)
  (hf:∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b)) (a b:ℕ):
  G.mem ((u-v)-a*(u-v)+b*(2*v)) (((red f s).coeff a).coeff b):=by
 rw[Ic1,D0k]
 split_ifs with h
 .refine G.FlO ?_ (G.mul_mem (hf a b) (G.pow_mem hs (a+2*b-2)))
  rw[Nat.cast_sub h]
  push_cast
  ring
 .exact G.zero_mem _
lemma Ojr {G:BId B} {u v:ℤ} {f:Polynomial (Polynomial B)} {s:B}
  (hs:G.mem v s)
  (hf:∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b)) (m:ℕ):
  BpL G u (2*v) (A1y f s m):=by
 exact ((BpL.Ino hs).mul (Ojs (red f s) (SjB hs hf) m)).congr (by ring)
lemma Sfg {G:BId B} {v:ℤ} {s:B} (hs:G.mem v s):
  BpL G 0 (2*v) (parameter s):=by
 exact ((BpL.Ino (G.pow_mem hs 2)).mul BpL.Lcv).congr (by ring)
theorem LKZ {G:BId B} {u v W:ℤ} {f H:Polynomial (Polynomial B)} {s:B}
  (hs:G.mem v s)
  (hf:∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b))
  (hH:∀ a b:ℕ,G.mem (W-a*u) ((H.coeff a).coeff b)) (m:ℕ):
  BpL G W (2*v) (oI f s m H):=by
 refine LR7 (Ojr hs hf m) (Sfg hs) H fun a b=>?_
 simpa using hH a b
end uADU
end ProximityPrize.SubmissionBinaryLower
end
end
namespace ProximityPrize.SubmissionBinaryLower
namespace uwZ.BId
variable {B:Type*} [CommRing B]
open Polynomial
def poly (G:BId B) (w:ℤ):BId (Polynomial B) where
 mem n p:=∀ a:ℕ,G.mem (n-a*w) (p.coeff a)
 zero_mem _ a:=by simpa using G.zero_mem _
 add_mem hp hq a:=by simpa using G.add_mem (hp a) (hq a)
 neg_mem hp a:=by simpa using G.neg_mem (hp a)
 mul_mem {n m p q} hp hq a:=by
  rw[Polynomial.coeff_mul]
  refine G.sum_mem _ _ fun ij hij=>?_
  have heq:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine G.FlO ?_ (G.mul_mem (hp ij.1) (hq ij.2))
  rw[<-heq]
  push_cast
  ring
 one_mem a:=by
  rw[Polynomial.coeff_one]
  split_ifs with ha
  .subst a;simpa using G.one_mem
  .exact G.zero_mem _
lemma Er9 {G:BId B} {w n:ℤ} {c:B} (hc:G.mem n c):
  (G.poly w).mem n (Polynomial.C c):=by
 intro a
 rw[Polynomial.coeff_C]
 split_ifs with ha
 .subst a;simpa using hc
 .exact G.zero_mem _
lemma LX3 (G:BId B) (w:ℤ):(G.poly w).mem w Polynomial.X:=by
 intro a
 rw[Polynomial.coeff_X]
 split_ifs with ha
 .subst a;simpa using G.one_mem
 .exact G.zero_mem _
lemma eval₂_mem {A:Type*} [CommRing A] (G:BId B) (f:A→+*B)
  (p:Polynomial A) {w n:ℤ} {x:B} (hx:G.mem w x)
  (hp:∀ a:ℕ,G.mem (n-a*w) (f (p.coeff a))):
  G.mem n (Polynomial.eval₂ f x p):=by
 rw[Polynomial.eval₂_eq_sum_range]
 refine G.sum_mem _ _ fun a _=>?_
 exact G.FlO (by ring) (G.mul_mem (hp a) (G.pow_mem hx a))
lemma comp_mem {G:BId B} {w n:ℤ} {p q:Polynomial B}
  (hp:(G.poly w).mem n p) (hq:(G.poly w).mem w q):
  (G.poly w).mem n (p.comp q):=by
 exact eval₂_mem (G.poly w) Polynomial.C p hq (fun a=>Er9 (hp a))
lemma LHv {G:BId B} {w n:ℤ} {p:Polynomial B} {c:B}
  (hp:(G.poly w).mem n p) (hc:G.mem w c):
  (G.poly w).mem n (Polynomial.taylor c p):=
 comp_mem hp ((G.poly w).add_mem (LX3 G w) (Er9 hc))
lemma map_mem {A:Type*} [CommRing A] {G:BId A} {H:BId B}
  (f:A→+*B) (hf:∀ n x,G.mem n x->H.mem n (f x)) {w n:ℤ}
  {p:Polynomial A} (hp:(G.poly w).mem n p):
  (H.poly w).mem n (p.map f):=by
 intro a
 rw[Polynomial.coeff_map]
 exact hf _ _ (hp a)
end uwZ.BId
namespace u9j
open Polynomial
section Scaling
variable {B:Type*} [CommRing B]
lemma Roj (p:B[X]) (a:B) (k:ℕ):
  PowerSeries.coeff k (p.eval₂ PowerSeries.C (PowerSeries.C a*PowerSeries.X))=
   p.coeff k*a^k:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp[hp,hq,add_mul]
 | monomial n c=>
   simp only[eval₂_monomial,mul_pow,<-map_pow,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,coeff_monomial,Finsupp.single_apply]
   by_cases h:n=k
   .subst k;simp
   .simp[h,Ne.symm h]
lemma SBK (p:B[X]) (z a:B):
  (taylor z p).eval₂ PowerSeries.C (PowerSeries.C a*PowerSeries.X)=
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X):=by
 rw[taylor_apply,eval₂_comp]
 congr 1
 simp[add_comm]
variable [IsDomain B]
theorem SAE (p:B[X]) (z a:B) (ha:a≠0) (r:ℕ)
  (hv:(PowerSeries.X:PowerSeries B)^r∣
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X)):
  (Polynomial.X-C z)^r∣p:=by
 have ht:Polynomial.X^r∣taylor z p:=by
  rw[Polynomial.X_pow_dvd_iff]
  intro k hk
  have hc:=PowerSeries.X_pow_dvd_iff.mp hv k hk
  rw[<-SBK,Roj] at hc
  exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ ha)
 obtain ⟨q,hq⟩:=ht
 refine ⟨taylor (-z) q,?_⟩
 have heq:=congrArg (taylor (-z)) hq
 simpa [taylor_taylor,taylor_X,sub_eq_add_neg] using heq
end Scaling
section Resultant
variable {B:Type*} [CommRing B] [IsDomain B]
noncomputable def EWF (y:PowerSeries B) (z a:B):
  Polynomial (Polynomial B)→+*PowerSeries B:=
 uwZ.Ev y (PowerSeries.C z+PowerSeries.C a*PowerSeries.X)
omit [IsDomain B] in
lemma Rrw (p:B[X]) (y:PowerSeries B) (z a:B):
  EWF y z a (C p)=
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X):=by
 simp[EWF,uwZ.Ev,coe_eval₂RingHom]
theorem SAF (R H:Polynomial (Polynomial B))
  (m n:ℕ) (hR:R.natDegree<=m) (hH:H.natDegree<=n) (hmn:m≠0\/n≠0)
  (y:PowerSeries B) (z a:B) (ha:a≠0) (r:ℕ)
  (K3:(PowerSeries.X:PowerSeries B)^r∣EWF y z a R)
  (K2:(PowerSeries.X:PowerSeries B)^r∣EWF y z a H):
  (Polynomial.X-C z)^r∣Polynomial.resultant R H m n:=by
 obtain ⟨p,q,_,_,hpq⟩:=exists_mul_add_mul_eq_C_resultant R H hR hH hmn
 apply SAE _ z a ha r
 rw[<-Rrw _ y z a,<-hpq,map_add,map_mul,map_mul]
 exact dvd_add (dvd_mul_of_dvd_left K3 _) (dvd_mul_of_dvd_left K2 _)
variable [UniqueFactorizationMonoid B]
lemma M4R (R H:Polynomial (Polynomial B))
  (ADE:Irreducible R) (AGG:0<R.natDegree) (CDI:¬ R∣H):
  Polynomial.resultant R H R.natDegree H.natDegree≠0:=by
 let A:=Polynomial B
 let K:=FractionRing A
 have hinj:Function.Injective (algebraMap A K):=IsFractionRing.injective A K
 have CMj:R.IsPrimitive:=ADE.isPrimitive (by omega)
 have Ai0:Irreducible (R.map (algebraMap A K)):=
  CMj.irreducible_iff_irreducible_map_fraction_map.mp ADE
 have IuV:¬ R.map (algebraMap A K)∣H.map (algebraMap A K):=
  fun h=>CDI (CMj.dvd_of_fraction_map_dvd_fraction_map h)
 have BHW:IsCoprime (R.map (algebraMap A K)) (H.map (algebraMap A K)):=by
  by_contra hn
  exact IuV (Ai0.dvd_iff_not_isCoprime.mpr hn)
 have UA:=Polynomial.resultant_ne_zero _ _ BHW
 intro hz
 have hm:=Polynomial.resultant_map_map R H R.natDegree H.natDegree (algebraMap A K)
 rw[hz,map_zero] at hm
 apply UA
 rwa [Polynomial.natDegree_map_eq_of_injective hinj,
  Polynomial.natDegree_map_eq_of_injective hinj]
theorem S0f {ι:Type*} (R H:Polynomial (Polynomial B))
  (ADE:Irreducible R) (AGG:0<R.natDegree) (CDI:¬ R∣H)
  (dR dH:ℕ) (Etu:∀ j,(R.coeff j).natDegree<=dR)
  (DFg:∀ j,(H.coeff j).natDegree<=dH)
  (zs:ι ↪ B) (S:Finset ι) (r:ι->ℕ) (y:ι->PowerSeries B) (a:ι->B)
  (ha:∀ i∈S,a i≠0)
  (K3:∀ i∈S,(PowerSeries.X:PowerSeries B)^r i∣EWF (y i) (zs i) (a i) R)
  (K2:∀ i∈S,(PowerSeries.X:PowerSeries B)^r i∣EWF (y i) (zs i) (a i) H):
  ∑ i∈S,r i<=H.natDegree*dR+R.natDegree*dH:=by
 classical
 let res:=Polynomial.resultant R H R.natDegree H.natDegree
 have Bv9:res≠0:=M4R R H ADE AGG CDI
 let K:=FractionRing B
 let f:B→+*K:=algebraMap B K
 have hf:Function.Injective f:=IsFractionRing.injective B K
 let pts:ι ↪ K:=zs.trans ⟨f,hf⟩
 have UA:res.map f≠0:=(Polynomial.map_ne_zero_iff hf).mpr Bv9
 have K6:∀ i∈S,r i<=(res.map f).rootMultiplicity (pts i):=by
  intro i hi
  rw[Polynomial.le_rootMultiplicity_iff UA]
  have hd:=SAF R H R.natDegree H.natDegree le_rfl le_rfl
   (Or.inl (by omega)) (y i) (zs i) (a i) (ha i hi) (r i) (K3 i hi) (K2 i hi)
  simpa [res,pts] using Polynomial.map_dvd f hd
 calc
  ∑ i∈S,r i<=∑ i∈S,(res.map f).rootMultiplicity (pts i):=
    Finset.sum_le_sum K6
  _<=(res.map f).natDegree:=uiw.uzU _ pts S
  _=res.natDegree:=Polynomial.natDegree_map_eq_of_injective hf res
  _<=H.natDegree*dR+R.natDegree*dH:=
   Polynomial.natDegree_resultant_le_of_coeff_natDegree_le R H _ _ dR dH Etu DFg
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
noncomputable def CCr (u v:B):
  Polynomial (Polynomial B)→+*Polynomial (Polynomial B):=
 (Polynomial.mapRingHom (Polynomial.taylorAlgHom u).toRingHom).comp
  (Polynomial.taylorAlgHom (Polynomial.C v)).toRingHom
lemma Oks (x y:PowerSeries B) (u v:B) (f:Polynomial (Polynomial B)):
  Ev x y (CCr u v f)=Ev (x+PowerSeries.C v) (y+PowerSeries.C u) f:=by
 induction f using Polynomial.induction_on' with
 | add p q hp hq=>simp[hp,hq]
 | monomial a p=>
   simp[CCr,taylor_apply,Flh,eval₂_comp,eval₂_pow,eval₂_add,
    eval₂_C,eval₂_X]
lemma LJJ {G:BId B} {u v W:ℤ} {p:Polynomial (Polynomial B)} {x y:B}
  (hp:((G.poly u).poly v).mem W p) (hx:G.mem u x) (hy:G.mem v y):
  ((G.poly u).poly v).mem W (CCr x y p):=by
 apply BId.map_mem (Polynomial.taylorAlgHom x).toRingHom
  (fun _ _ h=>BId.LHv h hx)
 exact BId.LHv hp (BId.Er9 hy)
end Shift
section Coordinates
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def reorder:Tri→+*Tri:=
 Polynomial.mapRingHom Polynomial.Bivariate.swap.toRingHom
noncomputable def center (P:F[X]) (z:F):Tri→+*Tri:=
 (CCr (Polynomial.C z) P).comp reorder
lemma GSt (p:Polynomial (Polynomial F)) (a b:ℕ):
  ((Polynomial.Bivariate.swap p).coeff b).coeff a=(p.coeff a).coeff b:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp[hp,hq]
 | monomial n p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=>simp_all
   | monomial m c=>
     rw[Polynomial.Bivariate.swap_monomial_monomial]
     simp only[coeff_monomial,Finsupp.single_apply]
     split_ifs<;>simp_all [coeff_monomial,Finsupp.single_apply]
lemma OiJ (p:Polynomial (Polynomial F)) (z:F):
  (Polynomial.Bivariate.swap p).eval (Polynomial.C z)=
   p.map (Polynomial.evalRingHom z):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp[hp,hq]
 | monomial n p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=>simp_all
   | monomial m c=>
     rw[Polynomial.Bivariate.swap_monomial_monomial]
     simp[<-C_mul_X_pow_eq_monomial]
     ring
lemma SBJ (R:Tri) (P:F[X]) (z:F):
  (reorder R).eval₂ (Polynomial.evalRingHom (Polynomial.C z)) P=triEval R z P:=by
 induction R using Polynomial.induction_on' with
 | add R S hR hS=>simp[hR,hS,triEval,BFx]
 | monomial a p=>
   simp[reorder,OiJ,triEval,BFx,coe_evalRingHom]
lemma IAn (R:Tri) (P:F[X]) (z:F):
  (((center P z R).coeff 0).coeff 0)=triEval R z P:=by
 simp only[center,CCr,RingHom.comp_apply,Polynomial.coe_mapRingHom,coeff_map]
 change ((Polynomial.taylor (Polynomial.C z)
  ((Polynomial.taylor (Polynomial.C P) (reorder R)).coeff 0)).coeff 0)=_
 rw[taylor_coeff_zero,taylor_coeff_zero]
 calc
  _=(reorder R).eval₂ (Polynomial.evalRingHom (Polynomial.C z)) P:=by
    simpa only [coe_evalRingHom,eval_C] using
     (Polynomial.eval₂_at_apply (p:=reorder R)
      (Polynomial.evalRingHom (Polynomial.C z)) (Polynomial.C P)).symm
  _=_:=SBJ R P z
lemma Rlr (R:Tri) (P:F[X]) (z:F):
  center P z (Polynomial.derivative R)=Polynomial.derivative (center P z R):=by
 simp[center,CCr,reorder,taylor_apply,derivative_map,derivative_comp]
lemma IAm (R:Tri) (P:F[X]) (z:F):
  (((center P z R).coeff 1).coeff 0)=triEval (Polynomial.derivative R) z P:=by
 rw[<-IAn,Rlr,coeff_derivative]
 simp
noncomputable def Bas (R:Tri) (P:F[X]) (z:F):F[X]:=
 triEval (Polynomial.derivative R) z P
noncomputable def BY1 (R:Tri) (P:F[X]) (z:F) (m:ℕ):
  Tri→+*PowerSeries (F[X]):=
 (oI (center P z R) (Bas R P z) m).comp (center P z)
lemma JsE (R H:Tri) (P:F[X]) (z:F) (m:ℕ):
  BY1 R P z m H=u9j.EWF
   (PowerSeries.C P+A1y (center P z R) (Bas R P z) m)
   (Polynomial.C z) ((Bas R P z)^2) (reorder H):=by
 rw[BY1,RingHom.comp_apply,center,RingHom.comp_apply,oI,RingHom.comp_apply,Oks]
 simp only[u9j.EWF,parameter,add_comm]
lemma IcX (R:Tri) (P:F[X]) (z:F) (m:ℕ) (hR:triEval R z P=0):
  (PowerSeries.X:PowerSeries (F[X]))^(m+1)∣BY1 R P z m R:=by
 rw[BY1,RingHom.comp_apply]
 apply LD9
 .rwa [IAn]
 .exact IAm R P z
lemma RqZ (R H:Tri) (P:F[X]) (z:F) (m:ℕ):
  PowerSeries.constantCoeff (BY1 R P z m H)=triEval H z P:=by
 rw[BY1,RingHom.comp_apply,RqX,IAn]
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
local notation "wd" => ucT.Weighted.Vi
lemma SRy (p:Polynomial (Polynomial F)) (b:ℕ):
  ((Polynomial.Bivariate.swap p).coeff b).natDegree<=p.natDegree:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro a ha
 rw[GSt,Polynomial.coeff_eq_zero_of_natDegree_lt ha,Polynomial.coeff_zero]
lemma SjS (R:Tri) (D W:ℕ) (hR:wd R D<=W):
  (((Epp F).poly 0).poly D).mem W (reorder R):=by
 intro a b
 simp only[reorder,Polynomial.coe_mapRingHom,coeff_map]
 change (Epp F).mem ((W:ℤ)-a*D-b*0)
  (((Polynomial.Bivariate.swap (R.coeff a)).coeff b))
 rw[mul_zero,sub_zero]
 by_cases hz:(Polynomial.Bivariate.swap (R.coeff a)).coeff b=0
 .exact Or.inl hz
 right
 have ha:R.coeff a≠0:=by
  intro h
  simp[h] at hz
 have h1:=SRy (R.coeff a) b
 have h2:=(ucT.Weighted.ukg R D a ha).trans hR
 have h1':(((Polynomial.Bivariate.swap (R.coeff a)).coeff b).natDegree:ℤ)<=
   (R.coeff a).natDegree:=by exact_mod_cast h1
 have h2':((R.coeff a).natDegree:ℤ)+D*a<=W:=by exact_mod_cast h2
 nlinarith
lemma JjR (R:Tri) (P:F[X]) (z:F) (D W:ℕ)
  (hR:wd R D<=W) (hP:P.natDegree<=D) (a b:ℕ):
  (Epp F).mem ((W:ℤ)-a*D) (((center P z R).coeff a).coeff b):=by
 have hc:(((Epp F).poly 0).poly D).mem W (center P z R):=by
  rw[center,RingHom.comp_apply]
  apply LJJ (SjS R D W hR)
  .exact Or.inr (by simp)
  .exact Or.inr (by exact_mod_cast hP)
 have h:=hc a b
 simpa [BId.poly] using h
lemma Mwl (R:Tri) (P:F[X]) (z:F) (D w:ℕ)
  (hR:wd R D<=w) (hP:P.natDegree<=D):
  (Epp F).mem ((w:ℤ)-D) (Bas R P z):=by
 rw[Bas,<-IAm]
 simpa using JjR R P z D w hR hP 1 0
theorem S2X (R H:Tri) (P:F[X]) (z:F) (D w W m:ℕ)
  (hR:wd R D<=w) (hH:wd H D<=W) (hP:P.natDegree<=D):
  BpL (Epp F) W (2*((w:ℤ)-D)) (BY1 R P z m H):=by
 rw[BY1,RingHom.comp_apply]
 apply LKZ (u:=D) (v:=(w:ℤ)-D)
  (Mwl R P z D w hR hP)
 .intro a b
  convert JjR R P z D w hR hP a b using 1
  congr 1
  ring
 .exact JjR H P z D W hH hP
theorem RpR (R H:Tri) (P:F[X]) (z:F) (D w W m ρ:ℕ)
  (hR:wd R D<=w) (hH:wd H D<=W) (hP:P.natDegree<=D)
  (UA:PowerSeries.coeff ρ (BY1 R P z m H)≠0):
  ((PowerSeries.coeff ρ (BY1 R P z m H)).natDegree:ℤ)<=
   W+2*((w:ℤ)-D)*ρ:=
 (S2X R H P z D w W m hR hH hP ρ).resolve_left UA
end uAY3
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAQ2
open Polynomial ukO uAY3 BCHKSSubstitutionVanish
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
lemma IDT (R:Tri):(reorder R).natDegree=R.natDegree:=
 Polynomial.natDegree_map_eq_of_injective Polynomial.Bivariate.swap.injective R
lemma SjU {R:Tri} (hR:R≠0):reorder R≠0:=
 (Polynomial.map_ne_zero_iff Polynomial.Bivariate.swap.injective).mpr hR
lemma SjT {R:Tri} (hR:Irreducible R):Irreducible (reorder R):=
 (MulEquiv.irreducible_iff
  (f:=(Polynomial.mapEquiv Polynomial.Bivariate.swap.toRingEquiv).toMulEquiv)).mpr hR
lemma M4I (R:Tri) (d:ℕ)
  (hR:∀ j a,((R.coeff j).coeff a).natDegree<=d) (j:ℕ):
  ((reorder R).coeff j).natDegree<=d:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro b hb
 ext a
 simp only[reorder,Polynomial.coe_mapRingHom,coeff_map,coeff_zero]
 change ((Polynomial.Bivariate.swap (R.coeff j)).coeff b).coeff a=0
 rw[GSt]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hR j a).trans_lt hb)
theorem Mu6 {ι:Type*} (R H:Tri) (P:F[X]) (z:F)
  (D w W m ρ:ℕ) (hR:wd R D<=w) (hH:wd H D<=W) (hP:P.natDegree<=D)
  (ω:ι ↪ F) (A:Finset ι) (orders:ι->ℕ)
  (ho:∀ i∈A,(Polynomial.X-Polynomial.C (ω i))^orders i∣
   PowerSeries.coeff ρ (BY1 R P z m H))
  (hgt:(W:ℤ)+2*((w:ℤ)-D)*ρ<∑ i∈A,(orders i:ℤ)):
  PowerSeries.coeff ρ (BY1 R P z m H)=0:=by
 classical
 by_contra UA
 have AOH:=RpR R H P z D w W m ρ hR hH hP UA
 have hc:∑ i∈A,orders i<=(PowerSeries.coeff ρ (BY1 R P z m H)).natDegree:=by
  calc
   ∑ i∈A,orders i<=
     ∑ i∈A,(PowerSeries.coeff ρ (BY1 R P z m H)).rootMultiplicity (ω i):=
    Finset.sum_le_sum fun i hi=>(Polynomial.le_rootMultiplicity_iff UA).mpr (ho i hi)
   _<=_:=uiw.uzU _ ω A
 have hc':∑ i∈A,(orders i:ℤ)<=
   ((PowerSeries.coeff ρ (BY1 R P z m H)).natDegree:ℤ):=by exact_mod_cast hc
 omega
theorem M57 (R H:Tri) (ADE:Irreducible R)
  (hH:H≠0) (BVC:H.natDegree<R.natDegree)
  (dR dH:ℕ) (Etu:∀ j a,((R.coeff j).coeff a).natDegree<=dR)
  (DFg:∀ j a,((H.coeff j).coeff a).natDegree<=dH)
  (S:Finset F) (P:F->F[X]) (r:F->ℕ) (m:ℕ)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (BIj:∀ z∈S,Bas R (P z) z≠0)
  (hr:∀ z∈S,r z<=m+1)
  (Amv:∀ z∈S,∀ ρ<r z,PowerSeries.coeff ρ (BY1 R (P z) z m H)=0):
  ∑ z∈S,r z<=H.natDegree*dR+R.natDegree*dH:=by
 have hn:¬ reorder R∣reorder H:=by
  intro hd
  have hh:=Polynomial.natDegree_le_of_dvd hd (SjU hH)
  rw[IDT,IDT] at hh
  omega
 have AGG:0<(reorder R).natDegree:=by rw[IDT];omega
 let zs:F ↪ F[X]:=⟨Polynomial.C,Polynomial.C_injective⟩
 let y:F->PowerSeries (F[X]):=fun z=>PowerSeries.C (P z)+
  uADU.A1y (center (P z) z R) (Bas R (P z) z) m
 have hc:=u9j.S0f (reorder R) (reorder H)
  (SjT ADE) AGG hn dR dH
  (M4I R dR Etu) (M4I H dH DFg)
  zs S r y (fun z=>(Bas R (P z) z)^2)
  (fun z hz=>pow_ne_zero _ (BIj z hz))
  (fun z hz=>?_) (fun z hz=>?_)
 .simpa only [IDT] using hc
 .dsimp only[y,zs,Function.Embedding.coeFn_mk]
  rw[<-JsE]
  exact dvd_trans (pow_dvd_pow _ (hr z hz)) (IcX R (P z) z m (Asl z hz))
 .dsimp only[y,zs,Function.Embedding.coeFn_mk]
  rw[<-JsE]
  exact PowerSeries.X_pow_dvd_iff.mpr (Amv z hz)
end uAQ2
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoJ
open Polynomial uwZ uADU
variable {B:Type*} [CommRing B]
noncomputable def BBx (η:Polynomial B):
  Polynomial (Polynomial B)→+*Polynomial (Polynomial B):=
 Polynomial.compRingHom (Polynomial.X+Polynomial.C η)
lemma Okr (x y:PowerSeries B) (η:Polynomial B) (f:Polynomial (Polynomial B)):
  Ev x y (BBx η f)=Ev (x+η.eval₂ PowerSeries.C y) y f:=by
 simp[BBx,Flh,eval₂_comp,eval₂_add,eval₂_C,eval₂_X]
lemma M4W (η:Polynomial B) (hη:η.coeff 0=0)
  (f:Polynomial (Polynomial B)):
  ((BBx η f).coeff 0).coeff 0=(f.coeff 0).coeff 0:=by
 induction f using Polynomial.induction_on' with
 | add f g hf hg=>simp[hf,hg]
 | monomial a p=>
   have K9:η.eval 0=0:=by simpa only [coeff_zero_eq_eval_zero] using hη
   simp[BBx,coeff_zero_eq_eval_zero,eval_comp,K9,eval_pow,Finsupp.single_apply]
   split_ifs<;>simp[*]
lemma SkQ (η:Polynomial B) (f:Polynomial (Polynomial B)):
  BBx η (Polynomial.derivative f)=Polynomial.derivative (BBx η f):=by
 simp[BBx,derivative_comp]
lemma M5B (η:Polynomial B) (hη:η.coeff 0=0)
  (f:Polynomial (Polynomial B)):
  ((BBx η f).coeff 1).coeff 0=(f.coeff 1).coeff 0:=by
 have h:=M4W η hη (Polynomial.derivative f)
 rw[SkQ,coeff_derivative,coeff_derivative] at h
 simpa using h
noncomputable def correction (η:Polynomial B) (s:B):PowerSeries B:=
 PowerSeries.C s*PowerSeries.X*η.divX.eval₂ PowerSeries.C (parameter s)
lemma RqU (η:Polynomial B) (s:B):
  PowerSeries.constantCoeff (correction η s)=0:=by
 simp[correction]
lemma RqJ (η:Polynomial B) (hη:η.coeff 0=0) (s:B):
  PowerSeries.C s*correction η s=η.eval₂ PowerSeries.C (parameter s):=by
 have heq:Polynomial.X*η.divX=η:=by
  simpa [hη] using Polynomial.X_mul_divX_add η
 conv_rhs=>rw[<-heq,eval₂_mul,eval₂_X]
 simp only[correction,parameter,pow_two,map_mul]
 ring
lemma OZs (f:Polynomial (Polynomial B)) (y x x':PowerSeries B):
  x-x'∣Ev x y f-Ev x' y f:=by
 have h:=Polynomial.sub_dvd_eval_sub x x'
  (f.map (Polynomial.eval₂RingHom PowerSeries.C y))
 simpa [Polynomial.eval_map,Flh] using h
lemma LEy (f:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (x:PowerSeries B):
  Ev (PowerSeries.C s*(x-correction η s)) (parameter s) (BBx η f)=
   Ev (PowerSeries.C s*x) (parameter s) f:=by
 rw[Okr,<-RqJ η hη s]
 rw[mul_sub,sub_add_cancel]
variable [IsDomain B]
lemma OJN {c:B} (hc:c≠0) {x:PowerSeries B} {n:ℕ}
  (h:(PowerSeries.X:PowerSeries B)^n∣PowerSeries.C c*x):
  (PowerSeries.X:PowerSeries B)^n∣x:=by
 rw[PowerSeries.X_pow_dvd_iff] at h ⊢
 intro k hk
 have heq:=h k hk
 rw[PowerSeries.coeff_C_mul] at heq
 exact (mul_eq_zero.mp heq).resolve_left hc
lemma RqI (f:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (hs:s≠0) (m:ℕ)
  (h00:(f.coeff 0).coeff 0=0) (TD:(f.coeff 1).coeff 0=s):
  let x:=iter (red f s) m-correction η s
  (PowerSeries.X:PowerSeries B)^(m+1)∣
   x+Ev x PowerSeries.X (red (BBx η f) s):=by
 dsimp only
 apply OJN (pow_ne_zero 2 hs)
 rw[<-LKj (BBx η f) s
  (by rw[M4W η hη,h00]) (by rw[M5B η hη,TD])]
 change PowerSeries.X^(m+1)∣
  Ev (PowerSeries.C s*(iter (red f s) m-correction η s)) (parameter s) (BBx η f)
 rw[LEy f η hη s]
 exact LD9 f s m h00 TD
lemma Rq0 (f:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (hs:s≠0) (m:ℕ)
  (h00:(f.coeff 0).coeff 0=0) (TD:(f.coeff 1).coeff 0=s):
  (PowerSeries.X:PowerSeries B)^(m+1)∣
   (iter (red f s) m-correction η s)-iter (red (BBx η f) s) m:=by
 apply SBg (red (BBx η f) s) (JqV _ _) m
 .simp[G1r _ (G3x f s),RqU]
 .exact G1r _ (G3x _ _) m
 .exact RqI f η hη s hs m h00 TD
 .exact MpU _ (G3x _ _) (JqV _ _) m
theorem SNH (f H:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (hs:s≠0) (m:ℕ)
  (h00:(f.coeff 0).coeff 0=0) (TD:(f.coeff 1).coeff 0=s):
  (PowerSeries.X:PowerSeries B)^(m+1)∣
   oI f s m H-oI (BBx η f) s m (BBx η H):=by
 have hc:=dvd_mul_of_dvd_right (Rq0 f η hη s hs m h00 TD)
  (PowerSeries.C s)
 rw[mul_sub] at hc
 have he:=dvd_trans hc (OZs (BBx η H) (parameter s) _ _)
 rw[LEy H η hη s] at he
 exact he
theorem RpO (f H:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (hs:s≠0) (m ρ:ℕ) (hρ:ρ<=m)
  (h00:(f.coeff 0).coeff 0=0) (TD:(f.coeff 1).coeff 0=s):
  PowerSeries.coeff ρ (oI f s m H)=
   PowerSeries.coeff ρ (oI (BBx η f) s m (BBx η H)):=by
 have h:=PowerSeries.X_pow_dvd_iff.mp (SNH f H η hη s hs m h00 TD) ρ (by omega)
 simpa only [map_sub,sub_eq_zero] using h
theorem SM7 {G:BId B} {L N:ℤ}
  (f H:Polynomial (Polynomial B)) (η:Polynomial B) (hη:η.coeff 0=0)
  (s:B) (hs:s≠0) (m ρ:ℕ) (hρ:ρ<=m)
  (h00:(f.coeff 0).coeff 0=0) (TD:(f.coeff 1).coeff 0=s)
  (hsg:G.mem L s)
  (hf:∀ a b:ℕ,G.mem (1+L-a) (((BBx η f).coeff a).coeff b))
  (hH:∀ a b:ℕ,G.mem (N-a) (((BBx η H).coeff a).coeff b)):
  G.mem (N+2*L*ρ) (PowerSeries.coeff ρ (oI f s m H)):=by
 rw[RpO f H η hη s hs m ρ hρ h00 TD]
 exact LKZ (u:=1) hsg (by simpa using hf) (by simpa using hH) m ρ
end uAoJ
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAQ3
open Polynomial uwZ ukO uAoJ
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def HUq (z:F):F[X]→+*Polynomial (Polynomial F):=
 Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
  (Polynomial.X+Polynomial.C (Polynomial.C z))
noncomputable def IcD (x:F) (Δ:F[X]) (z:F):Tri→+*Tri:=
 Polynomial.eval₂RingHom (R:=Polynomial (Polynomial F)) (S:=Tri)
  (Polynomial.eval₂RingHom (R:=Polynomial F) (S:=Tri)
   (Polynomial.C.comp (HUq z))
   (Polynomial.C (Polynomial.C ((Polynomial.X:F[X])-Polynomial.C x))))
  (Polynomial.X+Polynomial.C (Polynomial.C Δ))
lemma SUQ (π:F[X]) (n:ℤ) (hn:n<=0) (p:Polynomial (Polynomial F)):
  ((BId.ord π).poly 0).mem n p:=by
 intro b
 change π^(n-b*0).toNat∣p.coeff b
 simp[Int.toNat_eq_zero.mpr hn]
theorem SOO (S:Tri) (x z:F) (Δ:F[X]) (μ:ℕ)
  (hS:∀ a b,a+b<μ->(S.coeff b).coeff a=0)
  (hΔ:Polynomial.X-Polynomial.C x∣Δ):
  (((BId.ord (Polynomial.X-Polynomial.C x)).poly 0).poly 1).mem μ
   (IcD x Δ z S):=by
 let π:F[X]:=Polynomial.X-Polynomial.C x
 let G:=((BId.ord π).poly 0).poly 1
 have hπ:(BId.ord π).mem 1 π:=by simp[BId.ord]
 have K8:(BId.ord π).mem 1 Δ:=by simpa [BId.ord,π] using hΔ
 apply BId.eval₂_mem G _ S
  (G.add_mem (BId.LX3 _ _) (BId.Er9 (BId.Er9 K8)))
 intro b
 apply BId.eval₂_mem G _ (S.coeff b)
  (BId.Er9 (BId.Er9 hπ))
 intro a
 by_cases hlt:a+b<μ
 .rw[hS a b hlt,map_zero]
  exact G.zero_mem _
 .apply BId.Er9
  apply SUQ
  push_cast
  omega
noncomputable def FDN (y:F[X]) (z:F):Polynomial (Polynomial F):=
 HUq z y-Polynomial.C (Polynomial.C (y.eval z))
lemma Mw1 (y:F[X]) (z:F):(FDN y z).coeff 0=0:=by
 induction y using Polynomial.induction_on' with
 | add p q hp hq=>simp[FDN,map_add] at hp hq ⊢;linear_combination hp+hq
 | monomial a c=>
   simp[FDN,HUq,coeff_zero_eq_eval_zero,eval₂_monomial,
    eval_pow,eval_mul]
lemma SOQ (R:Tri) (x z:F) (P y:F[X]):
  IcD x (P-Polynomial.C (y.eval z)) z (ucV.AaO R x y)=
   BBx (FDN y z) (center P z R):=by
 induction R using Polynomial.induction_on' with
 | add R S hR hS=>
   simpa [ucV.AaO,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (·+·) hR hS
 | monomial j p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=>
     simpa [ucV.AaO,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (·+·) hp hq
   | monomial a p=>
     induction p using Polynomial.induction_on' with
     | add p q hp hq=>
       simpa [ucV.AaO,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (·+·) hp hq
     | monomial b c=>
       simp[IcD,ucV.AaO,Polynomial.Bivariate.shift,
        BBx,center,CCr,reorder,HUq,FDN,
        Polynomial.Bivariate.swap_monomial_monomial,Polynomial.taylor_apply,
        Polynomial.eval₂_pow,Polynomial.eval₂_add,
        Polynomial.eval₂_mul,Polynomial.eval₂_monomial]
       simp only[<-C_mul_X_pow_eq_monomial,map_mul,map_pow]
       ring
lemma Jrf (R:Tri) (x z:F) (P y:F[X]) (μ:ℕ)
  (hR:ucV.Asn R x y μ) (AV1:P.eval x=y.eval z) (a b:ℕ):
  (BId.ord (Polynomial.X-Polynomial.C x)).mem ((μ:ℤ)-a)
   (((BBx (FDN y z) (center P z R)).coeff a).coeff b):=by
 have hΔ:Polynomial.X-Polynomial.C x∣P-Polynomial.C (y.eval z):=by
  rw[Polynomial.dvd_iff_isRoot]
  simp[Polynomial.IsRoot,AV1]
 have h:=SOO (ucV.AaO R x y) x z
  (P-Polynomial.C (y.eval z)) μ hR hΔ
 rw[SOQ] at h
 simpa [BId.poly] using h a b
theorem M6Q (R H:Tri) (x z:F) (P y:F[X]) (μ ν m ρ:ℕ)
  (hμ:1<=μ) (hρ:ρ<=m)
  (hR:ucV.Asn R x y μ) (hH:ucV.Asn H x y ν)
  (AV1:P.eval x=y.eval z) (Asl:BCHKSSubstitutionVanish.triEval R z P=0)
  (hs:Bas R P z≠0):
  (Polynomial.X-Polynomial.C x)^(ν+2*ρ*(μ-1))∣
   PowerSeries.coeff ρ (BY1 R P z m H):=by
 let π:F[X]:=Polynomial.X-Polynomial.C x
 let f:=center P z R
 let η:=FDN y z
 have hη:η.coeff 0=0:=Mw1 y z
 have h00:(f.coeff 0).coeff 0=0:=by
  rw[IAn];exact Asl
 have TD:(f.coeff 1).coeff 0=Bas R P z:=IAm R P z
 have hsg:(BId.ord π).mem ((μ:ℤ)-1) (Bas R P z):=by
  have h:=Jrf R x z P y μ hR AV1 1 0
  rw[M5B _ (Mw1 y z),IAm] at h
  exact h
 have ho:=SM7 (G:=BId.ord π) (L:=(μ:ℤ)-1) (N:=ν)
  f (center P z H) η hη (Bas R P z) hs m ρ hρ h00 TD hsg
  (fun a b=>by
   rw[show (1:ℤ)+((μ:ℤ)-1)-a=μ-a by ring]
   exact Jrf R x z P y μ hR AV1 a b)
  (Jrf H x z P y ν hH AV1)
 change π^((ν:ℤ)+2*((μ:ℤ)-1)*ρ).toNat∣_ at ho
 have he:((ν:ℤ)+2*((μ:ℤ)-1)*ρ).toNat=ν+2*ρ*(μ-1):=by
  have hi:(ν:ℤ)+2*((μ:ℤ)-1)*ρ=(ν+2*ρ*(μ-1):ℕ):=by
   rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hμ]
   push_cast
   ring
  rw[hi,Int.toNat_natCast]
 rw[he] at ho
 exact ho
theorem S2Y (R H G:Tri) (x z:F) (P y:F[X]) (μ ν m ρ:ℕ)
  (hμ:1<=μ) (hρ:ρ<=m)
  (hR:ucV.Asn R x y μ)
  (Dbo:ucV.Asn (H+R*G) x y ν)
  (AV1:P.eval x=y.eval z) (Asl:BCHKSSubstitutionVanish.triEval R z P=0)
  (hs:Bas R P z≠0):
  (Polynomial.X-Polynomial.C x)^(ν+2*ρ*(μ-1))∣
   PowerSeries.coeff ρ (BY1 R P z m H):=by
 have ho:=M6Q R (H+R*G) x z P y μ ν m ρ hμ hρ hR Dbo AV1 Asl hs
 have hmul:(PowerSeries.X:PowerSeries (F[X]))^(m+1)∣BY1 R P z m (R*G):=by
  rw[map_mul]
  exact dvd_mul_of_dvd_left (IcX R P z m Asl) _
 have A2R:=PowerSeries.X_pow_dvd_iff.mp hmul ρ (by omega)
 have hev:BY1 R P z m (H+R*G)=BY1 R P z m H+BY1 R P z m (R*G):=
  (BY1 R P z m).map_add H (R*G)
 rw[hev,map_add,A2R,add_zero] at ho
 exact ho
end uAQ3
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoK
open Polynomial ukO uAQ2 uAQ3 BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
lemma SEY (A:Finset ι) (ν μ:ι->ℕ) (W w D ρ:ℕ)
  (hb:2*(ρ:ℤ)*((w:ℤ)-D -∑ i∈A,((μ i-1:ℕ):ℤ))<
   (∑ i∈A,(ν i:ℤ))-W):
  (W:ℤ)+2*((w:ℤ)-D)*ρ<
   ∑ i∈A,((ν i+2*ρ*(μ i-1):ℕ):ℤ):=by
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,
  <-Finset.mul_sum]
 nlinarith
theorem Jr7 (R H:Tri) (ADE:Irreducible R)
  (hH:H≠0) (BVC:H.natDegree<R.natDegree)
  (D w W dR e m:ℕ) (hRw:wd R D<=w) (hHw:wd H D<=W)
  (Etu:∀ j a,((R.coeff j).coeff a).natDegree<=dR)
  (DFg:∀ j a,((H.coeff j).coeff a).natDegree<=e)
  (ω:ι ↪ F) (y:ι->F[X]) (μ ν:ι->ℕ) (G:ι->Tri)
  (S:Finset F) (P:F->F[X]) (A:F->Finset ι) (r:F->ℕ)
  (hP:∀ z∈S,(P z).natDegree<=D)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (BIj:∀ z∈S,Bas R (P z) z≠0)
  (hr:∀ z∈S,r z<=m+1)
  (hμ:∀ z∈S,∀ i∈A z,1<=μ i)
  (IuC:∀ z∈S,∀ i∈A z,ucV.Asn R (ω i) (y i) (μ i))
  (Dbo:∀ z∈S,∀ i∈A z,ucV.Asn (H+R*G i) (ω i) (y i) (ν i))
  (AV1:∀ z∈S,∀ i∈A z,(P z).eval (ω i)=(y i).eval z)
  (hb:∀ z∈S,∀ ρ<r z,
   2*(ρ:ℤ)*((w:ℤ)-D -∑ i∈A z,((μ i-1:ℕ):ℤ))<
    (∑ i∈A z,(ν i:ℤ))-W):
  ∑ z∈S,r z<=H.natDegree*dR+R.natDegree*e:=by
 apply M57 R H ADE hH BVC dR e Etu DFg S P r m Asl BIj hr
 intro z hz ρ hρ
 have HsD:ρ<=m:=by have:=hr z hz;omega
 apply Mu6 R H (P z) z D w W m ρ hRw hHw (hP z hz)
  ω (A z) (fun i=>ν i+2*ρ*(μ i-1))
 .intro i hi
  exact S2Y R H (G i) (ω i) z (P z) (y i) (μ i) (ν i) m ρ
   (hμ z hz i hi) HsD (IuC z hz i hi) (Dbo z hz i hi)
   (AV1 z hz i hi) (Asl z hz) (BIj z hz)
 .exact SEY (A z) ν μ W w D ρ (hb z hz ρ hρ)
end uAoK
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u9i
open Polynomial ufW ucV Module
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def G2Z (x:F) (y:F[X]):Tri→ₗ[F] Tri where
 toFun R:=AaO R x y
 map_add' R H:=by simp[AaO,Polynomial.Bivariate.shift]
 map_smul' a R:=by simp[AaO,Polynomial.Bivariate.shift,Algebra.smul_def]
section Kernel
variable {ι:Type*} [Fintype ι]
noncomputable def constraints (R:Tri) (B:Finset (ℕ × ℕ × ℕ))
  (C T:ι->Finset (ℕ × ℕ × ℕ)) (x:ι->F) (y:ι->F[X]):
  ((B->F) × (∀ i,C i->F))→ₗ[F] (∀ i,T i->F):=
 LinearMap.pi fun i=>
  let first:((B->F) × (∀ i,C i->F))→ₗ[F] Tri:=
   (G2Z (x i) (y i)).comp
    ((B5O B).comp (LinearMap.fst F (B->F) (∀ i,C i->F)))
  let second:((B->F) × (∀ i,C i->F))→ₗ[F] Tri:=
   (LinearMap.mulLeft F (AaO R (x i) (y i))).comp
    ((B5O (C i)).comp
     ((LinearMap.proj i:(∀ i,C i->F)→ₗ[F] (C i->F)).comp
      (LinearMap.snd F (B->F) (∀ i,C i->F))))
  (DFe (T i)).comp
   ((first+second):((B->F) × (∀ i,C i->F))→ₗ[F] Tri)
theorem SCO (R:Tri) (B:Finset (ℕ × ℕ × ℕ))
  (C T:ι->Finset (ℕ × ℕ × ℕ)) (x:ι->F) (y:ι->F[X])
  (AeP:(∑ i,(T i).card)<B.card+∑ i,(C i).card)
  (DQY:∀ i (c:C i->F),
   DFe (T i) (AaO R (x i) (y i)*B5O (C i) c)=0→c=0):
  ∃ (c:B->F) (g:∀ i,C i->F),c≠0/\
   ∀ i,DFe (T i) (AaO (B5O B c) (x i) (y i)+
    AaO R (x i) (y i)*B5O (C i) (g i))=0:=by
 classical
 have Csz:finrank F (∀ i,T i->F)<finrank F ((B->F) × (∀ i,C i->F)):=by
  simpa [Module.finrank_prod,Module.finrank_pi_fintype] using AeP
 have hk:=LinearMap.ker_ne_bot_of_finrank_lt
  (f:=constraints R B C T x y) Csz
 obtain ⟨v,hv,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk
 change constraints R B C T x y v=0 at hv
 have hvi:∀ i,DFe (T i) (AaO (B5O B v.1) (x i) (y i)+
   AaO R (x i) (y i)*B5O (C i) (v.2 i))=0:=
  fun i=>congrFun hv i
 refine ⟨v.1,v.2,?_,hvi⟩
 intro hzero
 have hg:v.2=0:=by
  funext i
  apply DQY i
  have hi:=hvi i
  rw[hzero,map_zero,show AaO 0 (x i) (y i)=0 by
   simp[AaO,Polynomial.Bivariate.shift],zero_add] at hi
  exact hi
 exact hv0 (Prod.ext hzero hg)
end Kernel
theorem RpV (S:Tri) (hS:S≠0) (s q d g:ℕ)
  (L9:At9 0 q 1 d S) (C T:Finset (ℕ × ℕ × ℕ))
  (Kj:∀ p∈C,p.1+p.2.1<s-A51 S)
  (L5:∀ p∈C,q*p.2.1+p.2.2<=g)
  (hT:∀ a b l,a+b<s→q*b+l<=d+g->(a,b,l)∈T)
  (c:C->F) (hc:DFe T (S*B5O C c)=0):c=0:=by
 classical
 let G:=B5O C c
 have C7O:G∈supp C:=u6f C c
 by_cases hG:G=0
 .apply Jj8 C
  simpa [G] using hG
 have hGw:At9 0 q 1 g G:=by
  intro a b l hn
  have hp:(a,b,l)∈C:=by
   by_contra hnot
   exact hn (C7O a b l hnot)
  simpa using L5 _ hp
 have K7:=L9.mul hGw
 have L7:S*G≠0:=mul_ne_zero hS hG
 have ho:s<=A51 (S*G):=by
  apply (u7c L7).mpr
  intro a b hab
  ext l
  change c3 (S*G) a b l=0
  by_cases hp:(a,b,l)∈T
  .exact congrFun hc ⟨(a,b,l),hp⟩
  .by_contra hn
   apply hp
   apply hT a b l hab
   simpa using K7 a b l hn
 rw[LK4 hS hG] at ho
 have L6:=(u7c hG).mp (show s-A51 S<=A51 G by omega)
 funext p
 have D24:=L6 p.1.1 p.1.2.1 (Kj p.1 p.2)
 have K4:=G1h C c p.1.1 p.1.2.1 p.1.2.2
 rw[dite_eq_left p.2] at K4
 have hz:c3 G p.1.1 p.1.2.1 p.1.2.2=0:=by simp[c3,D24]
 exact K4.symm.trans hz
end u9i
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uwY
private def tag (b:ℕ):ℕ × ℕ ↪ ℕ × ℕ × ℕ where
 toFun p:=(p.1,b,p.2)
 inj' p r h:=Prod.ext
  (congrArg (fun t:ℕ × ℕ × ℕ=>t.1) h)
  (congrArg (fun t:ℕ × ℕ × ℕ=>t.2.2) h)
def slice (b A L:ℕ):Finset (ℕ × ℕ × ℕ):=
 (Finset.range A ×ˢ Finset.range L).map (tag b)
lemma IdT (b A L a b' l:ℕ):
  (a,b',l)∈slice b A L↔b'=b/\a<A/\l<L:=by
 simp only[slice,Finset.mem_map,Finset.mem_product,Finset.mem_range]
 constructor
 .rintro ⟨⟨a',l'⟩,⟨ha,hl⟩,he⟩
  have h:=Prod.mk.inj he
  have h':=Prod.mk.inj h.2
  exact ⟨h'.1.symm,h.1 ▸ ha,h'.2 ▸ hl⟩
 .rintro ⟨rfl,ha,hl⟩
  exact ⟨(a,l),⟨ha,hl⟩,rfl⟩
lemma OcG (b A L:ℕ):(slice b A L).card=A*L:=by
 simp[slice]
def box (h:ℕ) (A L:ℕ->ℕ):Finset (ℕ × ℕ × ℕ):=
 (Finset.range h).biUnion fun b=>slice b (A b) (L b)
lemma FGv (h:ℕ) (A L:ℕ->ℕ) (a b l:ℕ):
  (a,b,l)∈box h A L↔b<h/\a<A b/\l<L b:=by
 simp only[box,Finset.mem_biUnion,Finset.mem_range,IdT]
 constructor
 .rintro ⟨b',hb,he,ha,hl⟩
  subst b'
  exact ⟨hb,ha,hl⟩
 .rintro ⟨hb,ha,hl⟩
  exact ⟨b,hb,rfl,ha,hl⟩
theorem BMC (h:ℕ) (A L:ℕ->ℕ):
  (box h A L).card=∑ b∈Finset.range h,A b*L b:=by
 rw[box,Finset.card_biUnion]
 .exact Finset.sum_congr rfl fun b _=>OcG b (A b) (L b)
 .intro b _ b' _ UA
  apply Finset.disjoint_left.mpr
  rintro ⟨a,c,l⟩ h1 h2
  have he1:=(IdT b (A b) (L b) a c l).mp h1
  have he2:=(IdT b' (A b') (L b') a c l).mp h2
  exact UA (he1.1.symm.trans he2.1)
def Buc (D W q e h:ℕ):Finset (ℕ × ℕ × ℕ):=
 box h (fun b=>W+1-D*b) (fun b=>e+1-q*b)
lemma JpR (D W q e h a b l:ℕ):
  (a,b,l)∈Buc D W q e h↔
   b<h/\a+D*b<=W/\q*b+l<=e:=by
 rw[Buc,FGv]
 omega
theorem Rk4 (D W q e h:ℕ):
  (Buc D W q e h).card=
   ∑ b∈Finset.range h,(W+1-D*b)*(e+1-q*b):=BMC _ _ _
def CG0 (s q e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box s (fun b=>s-b) (fun b=>e+1-q*b)
lemma G3D (s q e a b l:ℕ):
  (a,b,l)∈CG0 s q e↔a+b<s/\q*b+l<=e:=by
 rw[CG0,FGv]
 omega
theorem Rk9 (s q e:ℕ):
  (CG0 s q e).card=∑ b∈Finset.range s,(s-b)*(e+1-q*b):=
 BMC _ _ _
theorem Mts (D W q e h:ℕ):
  h*(W-h*D)*(e-q*h)<=(Buc D W q e h).card:=by
 rw[Rk4]
 calc
  h*(W-h*D)*(e-q*h)=
    ∑ b∈Finset.range h,(W-h*D)*(e-q*h):=by simp[Nat.mul_assoc]
  _<=_:=by
   apply Finset.sum_le_sum
   intro b hb
   have K5:b<=h:=Nat.le_of_lt (Finset.mem_range.mp hb)
   have hD:=Nat.mul_le_mul_left D K5
   have hq:=Nat.mul_le_mul_left q K5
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
lemma Jsf {T:Finset (ℕ × ℕ × ℕ)} {R:Tri} {α β γ k:ℕ}
  (hR:R∈supp T) (hT:∀ p∈T,α*p.1+β*p.2.1+γ*p.2.2<=k):
  At9 α β γ k R:=by
 intro a b l hn
 apply hT (a,b,l)
 by_contra ht
 exact hn (hR a b l ht)
lemma OgU {R H:Tri} {α β γ k:ℕ}
  (hR:At9 α β γ k R) (hH:At9 α β γ k H):At9 α β γ k (R+H):=by
 intro a b l hn
 by_cases hr:c3 R a b l=0
 .apply hH a b l
  simpa [EYG,hr] using hn
 .exact hR a b l hr
lemma M2C (R:Tri) (q e:ℕ):
  At9 0 q 1 e R↔(((Epp F).poly 0).poly q).mem e R:=by
 constructor
 .intro h b a
  by_cases hz:(R.coeff b).coeff a=0
  .exact Or.inl hz
  right
  have hl:c3 R a b ((R.coeff b).coeff a).natDegree≠0:=by
   simpa [c3] using Polynomial.leadingCoeff_ne_zero.mpr hz
  have hb:=h a b _ hl
  have hbi:(q:ℤ)*b+((R.coeff b).coeff a).natDegree<=e:=by
   exact_mod_cast (by simpa using hb:q*b+((R.coeff b).coeff a).natDegree<=e)
  change (((R.coeff b).coeff a).natDegree:ℤ)<=(e:ℤ)-b*q-a*0
  nlinarith
 .intro h a b l hn
  have hz:(R.coeff b).coeff a≠0:=by
   intro hz
   simp[c3,hz] at hn
  have hb:=(h b a).resolve_left hz
  have hl:l<=((R.coeff b).coeff a).natDegree:=Polynomial.le_natDegree_of_ne_zero hn
  have hli:(l:ℤ)<=((R.coeff b).coeff a).natDegree:=by exact_mod_cast hl
  have he:(q:ℤ)*b+l<=e:=by
   change (((R.coeff b).coeff a).natDegree:ℤ)<=(e:ℤ)-b*q-a*0 at hb
   nlinarith
  simpa using (show q*b+l<=e by exact_mod_cast he)
lemma uw4 (R:Tri) (x:F) (y:F[X]) (q e:ℕ)
  (hR:At9 0 q 1 e R) (hy:y.natDegree<=q):
  At9 0 q 1 e (ucV.AaO R x y):=by
 apply (M2C _ q e).mpr
 change (((Epp F).poly 0).poly q).mem e (CCr (Polynomial.C x) y R)
 apply LJJ ((M2C R q e).mp hR)
 .exact Or.inr (by simp)
 .exact Or.inr (by exact_mod_cast hy)
lemma M5V (R:Tri) (D W:ℕ) (hR:At9 1 D 0 W R):
  ucT.Weighted.Vi R D<=W:=by
 classical
 unfold ucT.Weighted.Vi
 apply Finset.sup_le
 intro b hb
 have hb0:R.coeff b≠0:=Polynomial.mem_support_iff.mp hb
 have ha0:(R.coeff b).coeff (R.coeff b).natDegree≠0:=by
  simpa using Polynomial.leadingCoeff_ne_zero.mpr hb0
 obtain ⟨l,hl⟩:=Polynomial.nonempty_support_iff.mpr ha0
 have h:=hR (R.coeff b).natDegree b l (Polynomial.mem_support_iff.mp hl)
 simpa using h
lemma SUn {T:Finset (ℕ × ℕ × ℕ)} {R:Tri} {h:ℕ}
  (UA:R≠0) (hR:R∈supp T) (hT:∀ p∈T,p.2.1<h):R.natDegree<h:=by
 have hb0:R.coeff R.natDegree≠0:=by simpa using Polynomial.leadingCoeff_ne_zero.mpr UA
 obtain ⟨a,ha⟩:=Polynomial.nonempty_support_iff.mpr hb0
 obtain ⟨l,hl⟩:=Polynomial.nonempty_support_iff.mpr (Polynomial.mem_support_iff.mp ha)
 apply hT (a,R.natDegree,l)
 by_contra ht
 exact (Polynomial.mem_support_iff.mp hl) (hR a R.natDegree l ht)
lemma JjA {R:Tri} (D W q e h:ℕ) (UA:R≠0)
  (hR:R∈supp (Buc D W q e h)):
  ucT.Weighted.Vi R D<=W/\R.natDegree<h/\At9 0 q 1 e R:=by
 refine ⟨M5V R D W (Jsf hR ?_),SUn UA hR ?_,
  Jsf hR ?_⟩
 .rintro ⟨a,b,l⟩ hp
  simpa using ((JpR D W q e h a b l).mp hp).2.1
 .rintro ⟨a,b,l⟩ hp
  exact ((JpR D W q e h a b l).mp hp).1
 .rintro ⟨a,b,l⟩ hp
  simpa using ((JpR D W q e h a b l).mp hp).2.2
lemma STu (R:Tri) (s q e:ℕ) (hR:At9 0 q 1 e R)
  (hc:DFe (CG0 s q e) R=0):
  ∀ a b,a+b<s->(R.coeff b).coeff a=0:=by
 intro a b hab
 ext l
 change c3 R a b l=0
 by_contra hn
 have hwt:=hR a b l hn
 have hp:(a,b,l)∈CG0 s q e:=
  (G3D s q e a b l).mpr ⟨hab,by simpa using hwt⟩
 exact hn (congrFun hc ⟨(a,b,l),hp⟩)
section Inverse
variable {B:Type*} [CommRing B]
lemma Jri (u v:B) (R:Polynomial (Polynomial B)):
  CCr u v (CCr (-u) (-v) R)=R:=by
 have hh:(CCr u v).comp (CCr (-u) (-v))=RingHom.id _:=by
  apply Polynomial.ringHom_ext
  .intro p
   simp[CCr,Polynomial.taylor_taylor]
  .simp[CCr,Polynomial.taylor_apply]
 exact RingHom.congr_fun hh R
end Inverse
end ut7
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u3d
open uwY ufW
def CxE (s h q e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box h (fun _=>s) (fun b=>e+1-q*b)
def GUG (s h q e:ℕ):Finset (ℕ × ℕ × ℕ):=CxE s (h+s) q (e+q*s)
def FkZ (s q d e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box s (fun _=>s) (fun b=>e+q*s+1-(d+q*b))
lemma IdS (s h q e a b l:ℕ):
  (a,b,l)∈CxE s h q e↔a<s/\b<h/\q*b+l<=e:=by
 rw[CxE,FGv]
 omega
lemma IdR (s h q e a b l:ℕ):
  (a,b,l)∈GUG s h q e↔a<s/\b<h+s/\q*b+l<=e+q*s:=
 IdS s (h+s) q (e+q*s) a b l
lemma JpS (s q d e a b l:ℕ):
  (a,b,l)∈FkZ s q d e↔a<s/\b<s/\d+q*b+l<=e+q*s:=by
 rw[FkZ,FGv]
 omega
lemma LHA (s h q e:ℕ):
  (CxE s h q e).card=∑ b∈Finset.range h,s*(e+1-q*b):=BMC _ _ _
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
lemma Sfc (S G:Tri) (s h q d e:ℕ) (hY:S.natDegree<=h)
  (hW:At9 0 q 1 d S) (hG:G∈supp (FkZ s q d e))
  (a b l:ℕ) (ha:a<s) (UA:c3 (S*G) a b l≠0):
  (a,b,l)∈GUG s h q e:=by
 classical
 by_contra hnot
 apply UA
 rw[LWC]
 refine Finset.sum_eq_zero fun bb hbb=>Finset.sum_eq_zero fun aa haa=>
  Finset.sum_eq_zero fun ll hll=>?_
 by_cases hs:c3 S aa.1 bb.1 ll.1=0
 .simp[hs]
 by_cases hg:c3 G aa.2 bb.2 ll.2=0
 .simp[hg]
 have L8:S.coeff bb.1≠0:=by
  intro hz
  simp[c3,hz] at hs
 have hb1:bb.1<=h:=(Polynomial.le_natDegree_of_ne_zero L8).trans hY
 have hp:(aa.2,bb.2,ll.2)∈FkZ s q d e:=by
  by_contra hp
  exact hg (hG aa.2 bb.2 ll.2 hp)
 have hM:=(JpS s q d e aa.2 bb.2 ll.2).mp hp
 have hS:=hW aa.1 bb.1 ll.1 hs
 have hb:=Finset.HasAntidiagonal.mem_antidiagonal.mp hbb
 have hl:=Finset.HasAntidiagonal.mem_antidiagonal.mp hll
 have ht:(a,b,l)∈GUG s h q e:=by
  apply (IdR s h q e a b l).mpr
  refine ⟨ha,by omega,?_⟩
  rw[<-hb,<-hl]
  nlinarith only[hS,hM.2.2]
 exact False.elim (hnot ht)
noncomputable def quotientMap (s:ℕ) (S:Tri) (BT:Finset (ℕ × ℕ × ℕ)):
  supp (F:=F) BT→ₗ[F] (Tri ⧸ DmP s S):=
 (Ideal.Quotient.mkₐ F (DmP s S)).toLinearMap.domRestrict (supp BT)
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
lemma OSn (G:Tri) (s h q e:ℕ) (hG:G∈supp (CxE s h q e)):
  (Polynomial.X:Tri)^s*G∈supp (GUG s h q e):=by
 intro a b l hnot
 unfold c3
 rw[Polynomial.coeff_X_pow_mul']
 split_ifs with hb
 .apply hG a (b-s) l
  intro hp
  have hm:=(IdS s h q e a (b-s) l).mp hp
  apply hnot
  apply (IdR s h q e a b l).mpr
  refine ⟨hm.1,by omega,?_⟩
  have heq:q*b=q*(b-s)+q*s:=by
   rw[<-Nat.mul_add,Nat.sub_add_cancel hb]
  omega
 .simp
noncomputable def phi (S:Tri) (s h q e:ℕ):
  supp (F:=F) (CxE s h q e)→ₗ[F] (Tri ⧸ DmP s S):=
 (Ideal.Quotient.mkₐ F (DmP s S)).toLinearMap.comp
  ((LinearMap.mulLeft F ((Polynomial.X:Tri)^s)).comp (supp (CxE s h q e)).subtype)
end uADV
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoM
open ufW P64C7 u3d uADV Module
lemma SL4 (s h q e:ℕ):(CxE s h q e).card<=s*h*(e+1):=by
 rw[LHA]
 calc
  _<=∑ _∈Finset.range h,s*(e+1):=
    Finset.sum_le_sum fun _ _=>Nat.mul_le_mul_left s (Nat.sub_le _ _)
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
noncomputable def Gfg (x:F):Tri:=
 Polynomial.C (Polynomial.X-Polynomial.C (Polynomial.C x))
noncomputable def Ftm (y:F[X]):Tri:=
 Polynomial.X-Polynomial.C (Polynomial.C y)
def HT4 (R H:Tri) (x:F) (y:F[X]) (s:ℕ):Prop:=
 ∃ A B:Tri,Ftm y^s*H=Gfg x^s*A+R*B
lemma ICD (R:Tri) (x:F) (y:F[X]):
  (AaO R x y).natDegree<=R.natDegree:=by
 change (Polynomial.map _ (Polynomial.taylor _ R)).natDegree<=R.natDegree
 exact Polynomial.natDegree_map_le.trans_eq (Polynomial.natDegree_taylor R _)
noncomputable def restriction (x:F) (y:F[X]) (D W q e h s:ℕ):
  supp (F:=F) (Buc D W q e h)→ₗ[F] supp (F:=F) (CxE s h q e):=
 LinearMap.codRestrict (supp (CxE s h q e))
  ((MG (CxE s h q e)).comp
   ((u9i.G2Z x y).comp (supp (Buc D W q e h)).subtype))
  (fun H=>LRV _ _)
lemma SlC (x:F) (y:F[X]) (D W q e h s:ℕ)
  (hy:y.natDegree<=q) (H:Tri) (hH:H∈supp (Buc D W q e h)):
  ∀ a b l,a<s->c3 (AaO H x y) a b l≠0 ->
   (a,b,l)∈CxE s h q e:=by
 intro a b l ha hn
 have UA:H≠0:=by
  intro hz
  simp[hz,AaO,Polynomial.Bivariate.shift,c3] at hn
 have hc:=JjA D W q e h UA hH
 have hw:=uw4 H x y q e hc.2.2 hy a b l hn
 have hb0:(AaO H x y).coeff b≠0:=by
  intro hz
  simp[c3,hz] at hn
 have hb:=(Polynomial.le_natDegree_of_ne_zero hb0).trans (ICD H x y)
 exact (IdS s h q e a b l).mpr ⟨ha,hb.trans_lt hc.2.1,by simpa using hw⟩
lemma Sjg (R H:Tri) (x:F) (y:F[X]) (s:ℕ)
  (hm:(Polynomial.X:Tri)^s*AaO H x y∈DmP s (AaO R x y)):
  HT4 R H x y s:=by
 obtain ⟨A,B,he⟩:=Ideal.mem_span_pair.mp hm
 let inv:=CCr (-(Polynomial.C x)) (-y)
 have hi (G:Tri):inv (AaO G x y)=G:=by
  change CCr (-(Polynomial.C x)) (-y) (CCr (Polynomial.C x) y G)=G
  simpa [inv] using Jri (-(Polynomial.C x)) (-y) G
 have hx:inv (U:Tri)=Gfg x:=by
  simp[inv,U,Gfg,CCr,Polynomial.taylor_apply,sub_eq_add_neg]
 have hv:inv (Polynomial.X:Tri)=Ftm y:=by
  simp[inv,Ftm,CCr,Polynomial.taylor_apply,sub_eq_add_neg]
 have he':=congrArg inv he
 simp only[map_add,map_mul,map_pow,hi,hx,hv] at he'
 exact ⟨inv A,inv B,by simpa only [mul_comm] using he'.symm⟩
end u9l
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAY6
open Polynomial ukO u9l BCHKSSubstitutionVanish
section Cancellation
variable {B:Type*} [CommRing B] [IsDomain B]
theorem Rjn (π:B) (hπ:Prime π) (s m:ℕ)
  (g h:PowerSeries B) (CRy:¬ π∣PowerSeries.constantCoeff g)
  (BCl:∀ ρ≤m,π^s∣PowerSeries.coeff ρ (g*h)):
  ∀ ρ≤m,π^s∣PowerSeries.coeff ρ h:=by
 classical
 intro ρ
 induction ρ using Nat.strong_induction_on with
 | ind ρ ih=>
  intro hρ
  have ACa:π^s∣∑ p∈(Finset.antidiagonal ρ).erase (0,ρ),
    PowerSeries.coeff p.1 g*PowerSeries.coeff p.2 h:=by
   apply Finset.dvd_sum
   intro p hp
   obtain ⟨UA,hp⟩:=Finset.mem_erase.mp hp
   have he:=Finset.mem_antidiagonal.mp hp
   have hlt:p.2<ρ:=by
    by_contra hn
    apply UA
    apply Prod.ext<;>omega
   exact dvd_mul_of_dvd_right (ih p.2 hlt (hlt.le.trans hρ)) _
  have hh:=BCl ρ hρ
  rw[PowerSeries.coeff_mul,
   <-Finset.sum_erase_add _ _ (show (0,ρ)∈Finset.antidiagonal ρ by simp)] at hh
  have hc:π^s∣PowerSeries.coeff 0 g*PowerSeries.coeff ρ h:=by
   simpa only [add_sub_cancel_left] using dvd_sub hh ACa
  exact hπ.pow_dvd_of_dvd_mul_left s
   (by simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using CRy) hc
end Cancellation
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma S2a (R:Tri) (P:F[X]) (x z:F) (m:ℕ):
  BY1 R P z m (Gfg x)=PowerSeries.C (Polynomial.X-Polynomial.C x):=by
 rw[JsE]
 simp[Gfg,reorder,u9j.EWF,uwZ.Ev,
  Polynomial.Bivariate.swap_Y,Polynomial.Bivariate.swap_C_C]
lemma S7c (P y:F[X]) (z:F):
  triEval (Ftm y) z P=P-Polynomial.C (y.eval z):=by
 simp[Ftm,triEval,BFx]
theorem S2Z (R H:Tri) (x z:F) (P y:F[X]) (s m ρ:ℕ)
  (Dbo:HT4 R H x y s) (Bfi:P.eval x≠y.eval z)
  (Asl:triEval R z P=0) (hρ:ρ<=m):
  (Polynomial.X-Polynomial.C x)^s∣PowerSeries.coeff ρ (BY1 R P z m H):=by
 obtain ⟨A,B,he⟩:=Dbo
 let π:F[X]:=Polynomial.X-Polynomial.C x
 let g:=BY1 R P z m (Ftm y)^s
 have CRy:¬ π∣PowerSeries.constantCoeff g:=by
  rw[Polynomial.dvd_iff_isRoot]
  change ¬ Polynomial.eval x (PowerSeries.constantCoeff g)=0
  dsimp[g]
  rw[map_pow,RqZ,S7c]
  simpa using pow_ne_zero s (sub_ne_zero.mpr Bfi)
 apply Rjn π (Polynomial.prime_X_sub_C x) s m g (BY1 R P z m H) CRy
  (fun k hk=>?_) ρ hρ
 have hmul:(PowerSeries.X:PowerSeries (F[X]))^(m+1)∣BY1 R P z m (R*B):=by
  rw[map_mul]
  exact dvd_mul_of_dvd_left (IcX R P z m Asl) _
 have hz:=PowerSeries.X_pow_dvd_iff.mp hmul k (by omega)
 have ht:=congrArg (BY1 R P z m) he
 rw[map_mul,map_pow,map_add,map_mul,map_pow,S2a] at ht
 change g*BY1 R P z m H=_ at ht
 rw[ht,map_add,hz,add_zero,<-map_pow,PowerSeries.coeff_C_mul]
 exact dvd_mul_right _ _
end uAY6
end ProximityPrize.SubmissionBinaryLower
end
end
end UnitGroupOfP64C7Residual
