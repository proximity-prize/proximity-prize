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
def YN7 (F:S[X]) (d L:S):ℕ->S[X]->Prop
 | 0,_=> True
 | n+1,G=> ∃ q:S,G.coeff 0=L*q/\
   YN7 F d L n ((C d*G-F*C q).divX)
theorem zwN (F:S[X]) (d L:S) (hF:F.coeff 0=d*L)
  (n:ℕ) (G:S[X]) (h:YN7 F d L n G):
  ∃ U V:S[X],C d^n*G=F*U+X^n*V:=by
 induction n generalizing G with
 | zero=> exact ⟨0,G,by simp⟩
 | succ n ih=>
  obtain ⟨q,hq,a7⟩:=h
  let B:=C d*G-F*C q
  have h0:B.coeff 0=0:=by simp[B,hF,hq];ring
  have hdiv:B=X*B.divX:=by
   simpa [h0,mul_comm] using (B.divX_mul_X_add).symm
  obtain ⟨U,V,a8⟩:=ih B.divX a7
  refine ⟨C d^n*C q+X*U,V,?_⟩
  calc
   C d^(n+1)*G=C d^n*(F*C q+B):=by dsimp[B];rw[pow_succ];ring
   _=C d^n*(F*C q)+X*(C d^n*B.divX):=by linear_combination C d^n*hdiv
   _=_:=by rw[a8,pow_succ];ring
theorem miss_dvd {T:Type*} [CommRing T] (ev:S[X] →+* T) (π:T)
  (F G:S[X]) (d L:S) (hF:F.coeff 0=d*L) (n:ℕ)
  (rows:YN7 F d L n G)
  (hf:ev F=0) (ht:ev X=π^2) (hu:IsCoprime π (ev (C d))):
  π^(2*n)∣ev G:=by
 obtain ⟨U,V,h⟩:=zwN F d L hF n G rows
 have hv:=congrArg ev h
 simp only[map_mul,map_pow,map_add,hf,zero_mul,zero_add,ht,←pow_mul] at hv
 have hcop:IsCoprime (π^(2*n)) (ev (C d)^n):=hu.pow
 exact hcop.dvd_of_dvd_mul_left ⟨_,hv⟩
end ProximityPrize.SubmissionBinaryLower.ukL
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ufW
open Polynomial Module
section Coeff
variable {F:Type*} [CommSemiring F]
noncomputable def c3 (f:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ):F:=
 ((f.coeff b).coeff a).coeff l
noncomputable def zwj (a b l:ℕ):Polynomial (Polynomial (Polynomial F)):=
 monomial b (monomial a (monomial l 1))
lemma zwO (a b l a' b' l':ℕ) :
  c3 (zwj (F:=F) a b l) a' b' l'=if a=a'/\b=b'/\l=l' then 1 else 0:=by
 unfold c3 zwj
 rw[coeff_monomial,Finsupp.single_apply]
 by_cases hb:b=b'
 ·rw[if_pos hb,coeff_monomial,Finsupp.single_apply]
  by_cases ha:a=a'
  ·rw[if_pos ha,coeff_monomial,Finsupp.single_apply]
   by_cases hl:l=l'
   ·simp[ha,hb,hl]
   ·simp[hl]
  ·simp[ha]
 ·simp[hb]
lemma YNw (f g:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ) :
 c3 (f+g) a b l=c3 f a b l+c3 g a b l:=by simp[c3]
lemma YNF (a b l:ℕ):c3 (0:Polynomial (Polynomial (Polynomial F))) a b l=0:=by
 simp[c3]
lemma u92 (c:F) (f:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ) :
 c3 (c • f) a b l=c*c3 f a b l:=by simp[c3,Polynomial.coeff_smul]
lemma YNz {ι:Type*} (s:Finset ι) (f:ι ->Polynomial (Polynomial (Polynomial F)))
  (a b l:ℕ):c3 (∑ i∈s,f i) a b l = ∑ i∈s,c3 (f i) a b l:=by
 simp[c3,finsetSum_coeff]
lemma zww {f g:Polynomial (Polynomial (Polynomial F))} (h:∀ a b l,c3 f a b l=c3 g a b l) :
  f=g:=by
 ext b a l
 exact h a b l
lemma zwk (f g:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ) :
  c3 (f*g) a b l = ∑ bb∈Finset.HasAntidiagonal.antidiagonal b,
   ∑ aa∈Finset.HasAntidiagonal.antidiagonal a,∑ ll∈Finset.HasAntidiagonal.antidiagonal l,c3 f aa.1 bb.1 ll.1*c3 g aa.2 bb.2 ll.2:=by
 simp only[c3,coeff_mul,finsetSum_coeff]
end Coeff
section Weight
variable {F:Type*} [CommSemiring F]
def WtLE (α β γ k:ℕ) (f:Polynomial (Polynomial (Polynomial F))):Prop:=
 ∀ a b l,c3 f a b l≠0-> α*a+β*b+γ*l<=k
theorem WtLE.mul {α β γ k k':ℕ} {f g:Polynomial (Polynomial (Polynomial F))}
  (hf:WtLE α β γ k f) (hg:WtLE α β γ k' g):WtLE α β γ (k+k') (f*g):=by
 intro a b l hne
 by_contra hlt
 apply hne
 rw[zwk]
 refine Finset.sum_eq_zero fun bb hbb => Finset.sum_eq_zero fun aa haa =>
  Finset.sum_eq_zero fun ll hll => ?_
 simp only[Finset.HasAntidiagonal.mem_antidiagonal] at hbb haa hll
 by_cases h1:c3 f aa.1 bb.1 ll.1=0
 ·rw[h1,zero_mul]
 by_cases h2:c3 g aa.2 bb.2 ll.2=0
 ·rw[h2,mul_zero]
 exfalso
 have e1:=hf _ _ _ h1
 have e2:=hg _ _ _ h2
 apply hlt
 rw[← hbb,← haa,← hll]
 nlinarith
lemma WtLE.mono {α β γ k k':ℕ} {f:Polynomial (Polynomial (Polynomial F))}
  (hf:WtLE α β γ k f) (hk:k<=k'):WtLE α β γ k' f:=
 fun a b l h => (hf a b l h).trans hk
end Weight
section Supp
variable {F:Type*} [Field F]
def supp (T:Finset (ℕ × ℕ × ℕ)):Submodule F (Polynomial (Polynomial (Polynomial F))) where
 carrier:={f | ∀ a b l,(a,b,l) ∉ T->c3 f a b l=0}
 add_mem' hf hg a b l h:=by rw[YNw,hf a b l h,hg a b l h,add_zero]
 zero_mem' a b l _:=YNF a b l
 smul_mem' c f hf a b l h:=by rw[u92,hf a b l h,mul_zero]
@[instance_reducible] noncomputable instance (T:Finset (ℕ × ℕ × ℕ)) :
  AddCommGroup (supp (F:=F) T):=
 @Submodule.addCommGroup F (Polynomial (Polynomial (Polynomial F))) _ _ _ (supp T)
lemma supp_mono {T T':Finset (ℕ × ℕ × ℕ)} (h:T ⊆ T'):supp (F:=F) T<=supp T':=
 fun _ hf a b l hn => hf a b l (fun hm => hn (h hm))
noncomputable def YNo (T:Finset (ℕ × ℕ × ℕ)) :
  (T->F) →ₗ[F] Polynomial (Polynomial (Polynomial F)):=
 Fintype.linearCombination F (fun q:T => zwj (F:=F) q.1.1 q.1.2.1 q.1.2.2)
noncomputable def YNu (T:Finset (ℕ × ℕ × ℕ)) :
  Polynomial (Polynomial (Polynomial F)) →ₗ[F] (T->F) where
 toFun f q:=c3 f q.1.1 q.1.2.1 q.1.2.2
 map_add' f g:=by ext q;simp[YNw]
 map_smul' c f:=by ext q;simp[u92]
lemma zwl (T:Finset (ℕ × ℕ × ℕ)) (c:T->F) (a b l:ℕ) :
  c3 (YNo T c) a b l=if h:(a,b,l)∈T then c ⟨(a,b,l),h⟩ else 0:=by
 rw[YNo,Fintype.linearCombination_apply,YNz]
 simp only[u92,zwO]
 split_ifs with h
 ·rw[Fintype.sum_eq_single ⟨(a,b,l),h⟩]
  ·simp
  ·intro q hq
   have:¬(q.1.1=a/\q.1.2.1=b/\q.1.2.2=l):=by
    rintro ⟨h1,h2,h3⟩
    apply hq
    ext<;>simp[h1,h2,h3]
   simp[this]
 ·refine Finset.sum_eq_zero fun q _ => ?_
  have:¬(q.1.1=a/\q.1.2.1=b/\q.1.2.2=l):=by
   rintro ⟨h1,h2,h3⟩
   apply h
   have:q.1=(a,b,l):=by ext<;>simp[h1,h2,h3]
   exact this ▸ q.2
  simp[this]
lemma u6f (T:Finset (ℕ × ℕ × ℕ)) (c:T->F):YNo T c∈supp T:=by
 intro a b l h
 rw[zwl,dif_neg h]
lemma zwF {T:Finset (ℕ × ℕ × ℕ)} {f:Polynomial (Polynomial (Polynomial F))}
  (hf:f∈supp T):YNo T (YNu T f)=f:=by
 refine zww fun a b l => ?_
 rw[zwl]
 split_ifs with h
 ·rfl
 ·exact (hf a b l h).symm
lemma YNH (T:Finset (ℕ × ℕ × ℕ)) (c:T->F):YNu T (YNo T c)=c:=by
 ext q
 change c3 (YNo T c) q.1.1 q.1.2.1 q.1.2.2=c q
 rw[zwl,dif_pos q.2]
lemma YNI (T:Finset (ℕ × ℕ × ℕ)):Function.Injective (YNo (F:=F) T):=
 Function.LeftInverse.injective (YNH T)
lemma zwG (T:Finset (ℕ × ℕ × ℕ)):LinearMap.range (YNo (F:=F) T)=supp T:=by
 ext f
 constructor
 ·rintro ⟨c,rfl⟩
  exact u6f T c
 ·intro hf
  exact ⟨_,zwF hf⟩
theorem YNJ (T:Finset (ℕ × ℕ × ℕ)):finrank F (supp (F:=F) T)=T.card:=by
 rw[← zwG,LinearMap.finrank_range_of_inj (YNI T),
  Module.finrank_fintype_fun_eq_card,Fintype.card_coe]
instance (T:Finset (ℕ × ℕ × ℕ)):Module.Finite F (supp (F:=F) T):=by
 rw[← zwG]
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
abbrev YN4 (K:Type*) [Field K]:=Polynomial (Polynomial (Polynomial K))
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (YN4 K):=AddMonoidAlgebra.commRing
def box (r w z:ℕ):Finset (ℕ × ℕ × ℕ):=
 Finset.range (r+1) ×ˢ (Finset.range (w+1) ×ˢ Finset.range (z+1))
def YNd (s J T H i:ℕ):=box (s+3*i) (J+5*i) (T+i*H)
def YNf (s J T H d i:ℕ):=box (s+3*i) (J+5*i-d) (T+i*H-H)
theorem card_box (r w z:ℕ):(box r w z).card=(r+1)*((w+1)*(z+1)):=by
 simp[box]
abbrev Aux (K:Type*) (b:ℕ) (B:ℕ ->Finset (ℕ×ℕ×ℕ)):=
 (i:Fin b)->(B i.val->K)
variable {U:Type*} [AddCommGroup U] [Module K U]
noncomputable def divMap:(YN4 K)[X] →ₗ[K] (YN4 K)[X] where
 toFun p:=p.divX
 map_add' _ _:=divX_add
 map_smul' c p:=by apply Polynomial.ext;intro n;simp only[coeff_divX,Polynomial.coeff_smul,RingHom.id_apply]
noncomputable def constMap:YN4 K →ₗ[K] (YN4 K)[X] where
 toFun p:=C p
 map_add' _ _:=map_add _ _ _
 map_smul' c p:=by exact (Polynomial.smul_C c p).symm
noncomputable def constantTerm:(YN4 K)[X] →ₗ[K] YN4 K where
 toFun p:=p.coeff 0
 map_add' _ _:=coeff_add _ _ _
 map_smul' _ _:=Polynomial.coeff_smul _ _ _
noncomputable def layer (F:(YN4 K)[X]) (a:YN4 K)
  (g:U →ₗ[K] (YN4 K)[X]) (Q:ℕ ->U →ₗ[K] YN4 K):ℕ ->U →ₗ[K] (YN4 K)[X]
 | 0 => g
 | i+1 => divMap.comp
   (((LinearMap.mulLeft K (C a)).comp (layer F a g Q i)) -
    ((LinearMap.mulLeft K F).comp (constMap.comp (Q i))))
noncomputable def YNq (F:(YN4 K)[X]) (a L:YN4 K)
  (g:U →ₗ[K] (YN4 K)[X]) (Q:ℕ ->U →ₗ[K] YN4 K) (i:ℕ):U →ₗ[K] YN4 K:=
 constantTerm.comp (layer F a g Q i)-(LinearMap.mulLeft K L).comp (Q i)
noncomputable def equations (F:(YN4 K)[X]) (a L:YN4 K)
  (g:U →ₗ[K] (YN4 K)[X]) (Q:ℕ ->U →ₗ[K] YN4 K)
  (b:ℕ) (rows:ℕ ->Finset (ℕ×ℕ×ℕ)):U →ₗ[K] ((i:Fin b)->rows i.val->K):=
 LinearMap.pi fun i => (YNu (rows i.val)).comp (YNq F a L g Q i.val)
theorem zwx (F:(YN4 K)[X]) (a L:YN4 K)
  (g:U →ₗ[K] (YN4 K)[X]) (Q:ℕ ->U →ₗ[K] YN4 K)
  (b:ℕ) (rows:ℕ ->Finset (ℕ×ℕ×ℕ)) (u:U)
  (cover:∀ i< b,YNq F a L g Q i u∈supp (rows i))
  (zero:equations F a L g Q b rows u=0) (i:ℕ) (hi:i< b) :
  ((layer F a g Q i) u).coeff 0=L*(Q i u):=by
 have h:YNu (rows i) (YNq F a L g Q i u)=0:=congrFun zero ⟨i,hi⟩
 have e:=zwF (cover i hi)
 rw[h,map_zero] at e
 exact sub_eq_zero.mp e.symm
theorem YNK (F:(YN4 K)[X]) (a L:YN4 K)
  (g:U →ₗ[K] (YN4 K)[X]) (Q:ℕ ->U →ₗ[K] YN4 K)
  (b:ℕ) (rows:ℕ ->Finset (ℕ×ℕ×ℕ)) (u:U)
  (cover:∀ i< b,YNq F a L g Q i u∈supp (rows i))
  (zero:equations F a L g Q b rows u=0) :
  YN7 F a L b (g u):=by
 have go (n i:ℕ) (bound:i+n<=b):YN7 F a L n (layer F a g Q i u):=by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
   refine ⟨Q i u,zwx F a L g Q b rows u cover zero i (by omega),?_⟩
   exact ih (i+1) (by omega)
 exact go b 0 (by omega)
theorem YNQ (F:(YN4 K)[X]) (a L:YN4 K) (hn:L≠0)
  (g:U →ₗ[K] (YN4 K)[X]) (Q:ℕ ->U →ₗ[K] YN4 K)
  (b:ℕ) (rows:ℕ ->Finset (ℕ×ℕ×ℕ)) (u:U)
  (cover:∀ i< b,YNq F a L g Q i u∈supp (rows i))
  (zero:equations F a L g Q b rows u=0) (hg:g u=0) :
  ∀ i< b,Q i u=0:=by
 have go (i:ℕ) (hi:i<=b):layer F a g Q i u=0:=by
  induction i with
  | zero => exact hg
  | succ i ih =>
   have a7:=ih (by omega)
   have hq:=zwx F a L g Q b rows u cover zero i (by omega)
   rw[a7,coeff_zero] at hq
   have hq':=(mul_eq_zero.mp hq.symm).resolve_left hn
   change (C a*(layer F a g Q i u)-F*C (Q i u)).divX=0
   simp[a7,hq']
 intro i hi
 have hq:=zwx F a L g Q b rows u cover zero i hi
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
structure Bounds (p:YN4 K) (r w z:ℕ):Prop where
 slope:WtLE 1 0 0 r p
 ordinate:WtLE 0 1 0 w p
 seed:WtLE 0 0 1 z p
theorem in_box (p:YN4 K) (r w z:ℕ):p∈supp (box r w z)↔Bounds p r w z:=by
 constructor
 ·intro h
  have limits (a b l:ℕ) (hn:c3 p a b l≠0):a<=r/\b<=w/\l<=z:=by
   have hp:(a,b,l)∈box r w z:=by
    by_contra ha
    exact hn (h a b l ha)
   simpa [box] using hp
  exact ⟨fun a b l h => by simpa using (limits a b l h).1,
   fun a b l h => by simpa using (limits a b l h).2.1,
   fun a b l h => by simpa using (limits a b l h).2.2⟩
 ·intro h a b l ha
  by_contra hn
  apply ha
  have a1:=h.slope a b l hn
  have a2:=h.ordinate a b l hn
  have a3:=h.seed a b l hn
  simpa [box] using (show a<=r/\b<=w/\l<=z by simp at a1 a2 a3;exact ⟨a1,a2,a3⟩)
theorem Bounds.mul {p q:YN4 K} {r w z r' w' z':ℕ} (h:Bounds p r w z)
  (h':Bounds q r' w' z'):Bounds (p*q) (r+r') (w+w') (z+z'):=
 ⟨h.slope.mul h'.slope,h.ordinate.mul h'.ordinate,h.seed.mul h'.seed⟩
theorem Bounds.mono {p:YN4 K} {r w z r' w' z':ℕ} (h:Bounds p r w z)
  (hr:r<=r') (hw:w<=w') (hz:z<=z'):Bounds p r' w' z':=
 ⟨h.slope.mono hr,h.ordinate.mono hw,h.seed.mono hz⟩
theorem Bounds.sub {p q:YN4 K} {r w z:ℕ} (h:Bounds p r w z) (h':Bounds q r w z) :
  Bounds (p-q) r w z:=by
 apply (in_box _ _ _ _).mp
 intro a b l ho
 have hp:=(in_box _ _ _ _).mpr h a b l ho
 have hq:=(in_box _ _ _ _).mpr h' a b l ho
 change ((p.coeff b).coeff a).coeff l=0 at hp
 change ((q.coeff b).coeff a).coeff l=0 at hq
 simp only[c3,coeff_sub,hp,hq,sub_self]
variable {U:Type*} [AddCommGroup U] [Module K U]
theorem covered (F:(YN4 K)[X]) (a L:YN4 K)
  (g:U →ₗ[K] (YN4 K)[X]) (Q:ℕ ->U →ₗ[K] YN4 K) (u:U)
  (mR J T H d b:ℕ) (hT:H<=T) (hd:d<=J)
  (hF:∀ j,Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG:∀ j,Bounds ((g u).coeff j) (mR+3*j) J T)
  (hQ:∀ i< b,Bounds (Q i u) (mR+3*i) (J+5*i-d) (T+i*H-H)) :
  ∀ i< b,YNq F a L g Q i u∈supp (YNd mR J T H i):=by
 have step (i:ℕ) (hi:i<=b) (j:ℕ) :
   Bounds ((layer F a g Q i u).coeff j) (mR+3*(i+j)) (J+5*i) (T+i*H):=by
  induction i generalizing j with
  | zero => simpa [layer] using hG j
  | succ i ih =>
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
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace ufW
open Polynomial
section Order
variable {K:Type*} [CommSemiring K]
def YNs (k:ℕ) (f:Polynomial (Polynomial K)):Prop:=
 ∀ a b,a+b<k->(f.coeff b).coeff a=0
theorem YNZ {k l:ℕ} {f g:Polynomial (Polynomial K)} (hf:YNs k f)
  (hg:YNs l g):YNs (k+l) (f*g):=by
 intro a b hab
 rw[coeff_mul,finsetSum_coeff]
 refine Finset.sum_eq_zero fun ij hij=> ?_
 rw[coeff_mul]
 refine Finset.sum_eq_zero fun aa haa=> ?_
 simp only[Finset.HasAntidiagonal.mem_antidiagonal] at hij haa
 by_cases h1:aa.1+ij.1<k
 ·rw[hf _ _ h1,zero_mul]
 ·rw[hg _ _ (by omega),mul_zero]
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
noncomputable def cut (T:Finset (ℕ × ℕ × ℕ)):Tri →ₗ[F] Tri:=
 (YNo T).comp (YNu T)
lemma zwy (T:Finset (ℕ × ℕ × ℕ)) (R:Tri) (a b l:ℕ):
  c3 (cut T R) a b l=if (a,b,l)∈T then c3 R a b l else 0:=by
 classical
 rw[cut,LinearMap.comp_apply,zwl]
 split_ifs<;>rfl
lemma cut_mem (T:Finset (ℕ × ℕ × ℕ)) (R:Tri):cut T R∈supp T:=
 u6f T (YNu T R)
lemma zw7 (s:ℕ) (R:Tri):
  U^s∣R↔∀ a b,a<s->(R.coeff b).coeff a=0:=by
 rw[U,← Polynomial.C_pow,Polynomial.C_dvd_iff_dvd_coeff]
 constructor
 ·intro h a b ha
  exact Polynomial.X_pow_dvd_iff.mp (h b) a ha
 ·intro h b
  exact Polynomial.X_pow_dvd_iff.mpr (fun a ha=> h a b ha)
lemma zwP (s:ℕ) (T:Finset (ℕ × ℕ × ℕ)) (R:Tri)
  (hT: ∀ p∈T,p.1<s) (hR:R∈supp T) (hd:U^s∣R):R=0:=by
 ext b a l
 by_cases ha:a<s
 ·have hz:=(zw7 s R).mp hd a b ha
  simp[hz]
 ·exact hR a b l (fun hp=> ha (hT _ hp))
lemma YNr (s:ℕ) (T:Finset (ℕ × ℕ × ℕ)) (R:Tri)
  (a7: ∀ a b l,a<s->c3 R a b l≠0->(a,b,l)∈T):
  U^s∣R-cut T R:=by
 classical
 apply (zw7 s _).mpr
 intro a b ha
 ext l
 change c3 (R-cut T R) a b l=0
 have hc:c3 (R-cut T R) a b l=c3 R a b l-c3 (cut T R) a b l:=by
  simp[c3]
 rw[hc,zwy]
 by_cases hp:(a,b,l)∈T
 ·simp[hp]
 ·have hz:c3 R a b l=0:=by
   by_contra hn
   exact hp (a7 a b l ha hn)
  simp[hp,hz]
lemma prime_U:Prime (U:Tri):=
 Polynomial.prime_C_iff.mpr Polynomial.prime_X
lemma zwi (S:Tri)
  (hS:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0): ¬ U∣S:=by
 intro hd
 apply hS
 refine Polynomial.ext_iff.2 fun b=> ?_
 have hb:=(Polynomial.C_dvd_iff_dvd_coeff _ S).mp hd b
 have hz:=Polynomial.X_dvd_iff.mp hb
 simpa using hz
noncomputable def YNt (S:Tri) (BT MT:Finset (ℕ × ℕ × ℕ)):
  supp (F:=F) MT →ₗ[F] supp (F:=F) BT:=
 LinearMap.codRestrict (supp BT)
  ((cut BT).comp ((LinearMap.mulLeft F S).comp (supp MT).subtype))
  (fun G=> cut_mem BT (S*G.1))
lemma zwQ (S:Tri) (BT MT:Finset (ℕ × ℕ × ℕ)) (G:supp (F:=F) MT):
 (YNt S BT MT G).1=cut BT (S*G.1):=rfl
theorem YO0 (S:Tri) (s:ℕ) (BT MT:Finset (ℕ × ℕ × ℕ))
  (hS:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0)
  (a8: ∀ p∈MT,p.1<s)
  (a7: ∀ G∈supp (F:=F) MT,∀ a b l,
   a<s->c3 (S*G) a b l≠0->(a,b,l)∈BT):
  Function.Injective (YNt S BT MT):=by
 apply (injective_iff_map_eq_zero (YNt S BT MT)).mpr
 intro G hG
 apply Subtype.ext
 have hc:cut BT (S*G.1)=0:=congrArg Subtype.val hG
 have hd:=YNr s BT (S*G.1) (a7 G.1 G.2)
 rw[hc,sub_zero] at hd
 have hdiv:U^s∣G.1:=prime_U.pow_dvd_of_dvd_mul_left s (zwi S hS) hd
 exact zwP s MT G.1 a8 G.2 hdiv
noncomputable def YNm (s:ℕ) (S:Tri):Ideal Tri:=
 Ideal.span {U^s,S}
lemma YNR (s:ℕ) (S:Tri):U^s∈YNm s S:=
 Ideal.subset_span (by simp)
lemma zwR (s:ℕ) (S:Tri):S∈YNm s S:=
 Ideal.subset_span (by simp)
theorem YO1 (S:Tri) (s:ℕ) (BT MT:Finset (ℕ × ℕ × ℕ))
  (a7: ∀ G∈supp (F:=F) MT,∀ a b l,
   a<s->c3 (S*G) a b l≠0->(a,b,l)∈BT) (G:supp (F:=F) MT):
  (YNt S BT MT G).1∈YNm s S:=by
 have hs:S*G.1∈YNm s S:=Ideal.mul_mem_right _ _ (zwR s S)
 obtain ⟨Q,hQ⟩:=YNr s BT (S*G.1) (a7 G.1 G.2)
 have hd:S*G.1-cut BT (S*G.1)∈YNm s S:=by
  rw[hQ]
  exact Ideal.mul_mem_right _ _ (YNR s S)
 have h:=sub_mem hs hd
 simpa only [zwQ,sub_sub_cancel] using h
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
lemma congr_mem {n m:ℤ} {x:B} (h:n=m) (hx:G.mem n x):G.mem m x:=h ▸ hx
lemma sum_mem {ι:Type*} (s:Finset ι) {n:ℤ} (f:ι->B) (h: ∀ i∈s,G.mem n (f i)):
  G.mem n (∑ i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=> simpa using G.zero_mem n
 | insert a s ha ih=>
   rw[Finset.sum_insert ha]
   exact G.add_mem (h a (Finset.mem_insert_self _ _))
    (ih fun i hi=> h i (Finset.mem_insert_of_mem hi))
lemma pow_mem {n:ℤ} {x:B} (hx:G.mem n x) (k:ℕ):G.mem (k*n) (x^k):=by
 induction k with
 | zero=> simpa using G.one_mem
 | succ k ih=>
   rw[pow_succ]
   exact G.congr_mem (by push_cast;ring) (G.mul_mem ih hx)
def ord (π:B):Grading B where
 mem n x:=π^n.toNat∣x
 zero_mem _:=dvd_zero _
 add_mem h h':=dvd_add h h'
 neg_mem h:=(dvd_neg).mpr h
 mul_mem {n m x y} h h':=by
  refine dvd_trans ?_ (mul_dvd_mul h h')
  rw[← pow_add]
  exact pow_dvd_pow _ (by omega)
 one_mem:=by simp
end Grading
def zvO (K:Type*) [Field K]:Grading (Polynomial K) where
 mem n p:=p=0\/(p.natDegree:ℤ)<=n
 zero_mem _:=Or.inl rfl
 add_mem {n x y} hx hy:=by
  by_cases hxy:x+y=0
  ·exact Or.inl hxy
  right
  rcases hx with rfl|hx
  ·rcases hy with rfl|hy
   ·simp at hxy
   ·simpa using hy
  rcases hy with rfl|hy
  ·simpa using hx
  have:=Polynomial.natDegree_add_le x y
  omega
 neg_mem {n x} hx:=by
  rcases hx with rfl|hx
  ·simp
  ·right;simpa using hx
 mul_mem {n m x y} hx hy:=by
  rcases hx with rfl|hx
  ·simp
  rcases hy with rfl|hy
  ·simp
  right
  have:=Polynomial.natDegree_mul_le (p:=x) (q:=y)
  push_cast
  omega
 one_mem:=Or.inr (by simp)
def Prof (G:Grading B) (α β:ℤ) (g:B⟦X⟧):Prop:= ∀ k:ℕ,G.mem (α+β*k) (coeff k g)
namespace Prof
variable {G:Grading B} {α α' β:ℤ} {g g':B⟦X⟧}
lemma congr (h:α=α') (hg:Prof G α β g):Prof G α' β g:=h ▸ hg
lemma zero:Prof G α β 0:=fun k=> by simpa using G.zero_mem _
lemma neg (hg:Prof G α β g):Prof G α β (-g):=fun k=> by
 simpa using G.neg_mem (hg k)
lemma sum {ι:Type*} (s:Finset ι) (f:ι->B⟦X⟧) (h: ∀ i∈s,Prof G α β (f i)):
  Prof G α β (∑ i∈s,f i):=fun k=> by
 rw[map_sum]
 exact G.sum_mem s _ fun i hi=> h i hi k
lemma mul (hg:Prof G α β g) (hg':Prof G α' β g'):Prof G (α+α') β (g*g'):=fun k=> by
 rw[coeff_mul]
 refine G.sum_mem _ _ fun p hp=> ?_
 have hp':=Finset.HasAntidiagonal.mem_antidiagonal.mp hp
 refine G.congr_mem ?_ (G.mul_mem (hg p.1) (hg' p.2))
 rw[← hp']
 push_cast
 ring
lemma pow (hg:Prof G α β g) (n:ℕ):Prof G (n*α) β (g^n):=by
 induction n with
 | zero=>
   intro k
   rw[pow_zero,coeff_one]
   split_ifs with hk
   ·subst hk;simpa using G.one_mem
   ·exact G.zero_mem _
 | succ n ih=>
   rw[pow_succ]
   exact (ih.mul hg).congr (by push_cast;ring)
lemma zwm {c:B} {γ:ℤ} (hc:G.mem γ c):Prof G γ β (C c):=fun k=> by
 rw[coeff_C]
 split_ifs with hk
 ·subst hk;simpa using hc
 ·exact G.zero_mem _
lemma zwv:Prof G (-β) β (X:B⟦X⟧):=fun k=> by
 rw[coeff_X]
 split_ifs with hk
 ·subst hk;simpa using G.one_mem
 ·exact G.zero_mem _
end Prof
noncomputable def Ev (x y:B⟦X⟧):Polynomial (Polynomial B) →+* B⟦X⟧ :=
 Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C y) x
lemma zw5 (x y:B⟦X⟧) (g:Polynomial (Polynomial B)):
 Ev x y g=g.eval₂ (Polynomial.eval₂RingHom C y) x:=rfl
lemma zwc (x y:B⟦X⟧) (g:Polynomial (Polynomial B)) (N:ℕ) (hN:g.natDegree<N):
  Ev x y g = ∑ a∈Finset.range N,∑ b∈Finset.range ((g.coeff a).natDegree+1),
   C ((g.coeff a).coeff b)*y^b*x^a:=by
 rw[zw5,Polynomial.eval₂_eq_sum_range' _ hN]
 refine Finset.sum_congr rfl fun a _=> ?_
 rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range,Finset.sum_mul]
lemma zwe (x y:B⟦X⟧) (a b:ℕ) (c:B):
  Ev x y (Polynomial.monomial a (Polynomial.monomial b c))=C c*y^b*x^a:=by
 simp[zw5,Polynomial.eval₂_monomial]
theorem zwh {G:Grading B} {αx αy β γ:ℤ} {x y:B⟦X⟧} (hx:Prof G αx β x)
  (hy:Prof G αy β y) (g:Polynomial (Polynomial B))
  (hg: ∀ a b:ℕ,G.mem (γ-a*αx-b*αy) ((g.coeff a).coeff b)):
  Prof G γ β (Ev x y g):=by
 rw[zwc x y g (g.natDegree+1) (Nat.lt_succ_self _)]
 refine Prof.sum _ _ fun a _=> Prof.sum _ _ fun b _=> ?_
 exact (((Prof.zwm (hg a b)).mul (hy.pow b)).mul (hx.pow a)).congr (by ring)
lemma zwz (x y:B⟦X⟧) (g:Polynomial (Polynomial B)) (hx:constantCoeff x=0)
  (hy:constantCoeff y=0):constantCoeff (Ev x y g)=(g.coeff 0).coeff 0:=by
 rw[zwc x y g (g.natDegree+1) (Nat.lt_succ_self _),map_sum]
 rw[Finset.sum_eq_single 0]
 ·rw[map_sum,Finset.sum_eq_single 0]
  ·simp
  ·intro b _ hb
   simp[map_mul,map_pow,hy,zero_pow hb]
  ·intro h;simp at h
 ·intro a _ ha
  rw[map_sum]
  refine Finset.sum_eq_zero fun b _=> ?_
  simp[map_mul,map_pow,hx,zero_pow ha]
 ·intro h;simp at h
lemma zwS (q:Polynomial B) (y:B⟦X⟧) (hy:constantCoeff y=0):
  constantCoeff (q.eval₂ C y)=q.coeff 0:=by
 rw[Polynomial.eval₂_eq_sum_range,map_sum,Finset.sum_eq_single 0]
 ·simp
 ·intro b _ hb
  simp[map_mul,map_pow,hy,zero_pow hb]
 ·intro h;simp at h
noncomputable def zw2 (f:Polynomial (Polynomial B)) (s:B) (a b:ℕ):B:=
 if 2<=a+2*b then (f.coeff a).coeff b*s^(a+2*b-2) else 0
noncomputable def red (f:Polynomial (Polynomial B)) (s:B):Polynomial (Polynomial B):=
 ∑ a∈Finset.range (f.natDegree+2),∑ b∈Finset.range ((f.coeff a).natDegree+1),
  Polynomial.monomial a (Polynomial.monomial b (zw2 f s a b))
lemma coeff_red (f:Polynomial (Polynomial B)) (s:B) (a b:ℕ):
  ((red f s).coeff a).coeff b=zw2 f s a b:=by
 classical
 simp only[red,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 simp only[apply_ite (fun p:Polynomial B=> p.coeff b),Polynomial.coeff_monomial,Finsupp.single_apply,
  Polynomial.coeff_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
  Finset.mem_range]
 split_ifs with ha hb
 ·rfl
 ·have:(f.coeff a).coeff b=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp[zw2,this]
 ·have:f.coeff a=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp[zw2,this]
lemma zwn (f:Polynomial (Polynomial B)) (s:B):
  ((red f s).coeff 0).coeff 0=0:=by
 simp[coeff_red,zw2]
lemma zwA (f:Polynomial (Polynomial B)) (s:B):
  ((red f s).coeff 1).coeff 0=0:=by
 simp[coeff_red,zw2]
theorem red_spec (f:Polynomial (Polynomial B)) (s:B) (ab:(f.coeff 0).coeff 0=0)
  (h10:(f.coeff 1).coeff 0=s) (x y:B⟦X⟧):
  Ev (C s*x) (C (s^2)*y) f=C (s^2)*(x+Ev x y (red f s)):=by
 classical
 rw[zwc _ _ f (f.natDegree+2) (by omega)]
 have a8:Ev x y (red f s) = ∑ a∈Finset.range (f.natDegree+2),
   ∑ b∈Finset.range ((f.coeff a).natDegree+1),C (zw2 f s a b)*y^b*x^a:=by
  simp only[red,map_sum,zwe]
 rw[a8]
 have a7: ∀ a b,C ((f.coeff a).coeff b)*(C (s^2)*y)^b*(C s*x)^a =
   C (s^2)*(C (zw2 f s a b)*y^b*x^a) +
    (if a=1/\b=0 then C (s^2)*x else 0):=by
  intro a b
  by_cases h2:2<=a+2*b
  ·have a9: ¬ (a=1/\b=0):=by omega
   rw[if_neg a9,add_zero,zw2,if_pos h2,mul_pow,mul_pow,← map_pow,← map_pow,
    ← pow_mul]
   have:s^(2*b)*s^a=s^2*s^(a+2*b-2):=by
    rw[← pow_add,← pow_add];congr 1;omega
   calc
    C ((f.coeff a).coeff b)*(C (s^(2*b))*y^b)*(C (s^a)*x^a)
     = C ((f.coeff a).coeff b*(s^(2*b)*s^a))*y^b*x^a:=by
      simp only[map_mul];ring
    _=_:=by rw[this];simp only[map_mul];ring
  ·rw[zw2,if_neg h2]
   rcases (by omega:(a=0/\b=0)\/(a=1/\b=0)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   ·simp[ab]
   ·simp only[h10,pow_two,map_mul,map_zero,mul_zero,zero_add,true_and,if_true,
     pow_zero,pow_one,mul_one]
    ring
 simp_rw[a7,Finset.sum_add_distrib,← Finset.mul_sum]
 rw[mul_add,add_comm]
 congr 1
 rw[Finset.sum_eq_single 1]
 ·simp
 ·intro a _ ha
  exact Finset.sum_eq_zero fun b _=> by simp[ha]
 ·intro h;simp at h
theorem contract (g:Polynomial (Polynomial B)) (hg:((g.coeff 1).coeff 0)=0) (y:B⟦X⟧)
  (hy:constantCoeff y=0) {k:ℕ} (hk:1<=k) {x x':B⟦X⟧} (hx':constantCoeff x'=0)
  (a8:(X:B⟦X⟧)^k∣x-x'):(X:B⟦X⟧)^(k+1)∣Ev x y g-Ev x' y g:=by
 set Gp:Polynomial B⟦X⟧ :=g.map (Polynomial.eval₂RingHom C y) with hGp
 have a7: ∀ u,Ev u y g=Gp.eval u:=fun u=> by
  rw[zw5,hGp,Polynomial.eval_map]
 obtain ⟨c,hc⟩:=Polynomial.binomExpansion Gp x' (x-x')
 rw[a7,a7,show x=x'+(x-x') by ring,hc]
 have hd:(X:B⟦X⟧)∣Gp.derivative.eval x':=by
  rw[X_dvd_iff]
  have h1:constantCoeff (Gp.derivative.eval x') =
    (Gp.derivative.map constantCoeff).eval (constantCoeff x'):=by
   rw[Polynomial.eval_map,Polynomial.eval₂_hom]
  rw[h1,hx',← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map,
   Polynomial.coeff_derivative]
  simp only[hGp,Polynomial.coeff_map,Polynomial.coe_eval₂RingHom]
  rw[map_mul,zwS _ _ hy,hg,zero_mul]
 obtain ⟨d,hd⟩:=hd
 obtain ⟨e,he⟩:=a8
 refine ⟨d*e+c*e^2*X^(k-1),?_⟩
 rw[hd,he]
 have:(X:B⟦X⟧)^(2*k)=X^(k+1)*X^(k-1):=by
  rw[← pow_add];congr 1;omega
 calc
  Gp.eval x'+X*d*(X^k*e)+c*(X^k*e)^2-Gp.eval x'
   = X^(k+1)*(d*e)+c*e^2*X^(2*k):=by ring
  _=_:=by rw[this];ring
noncomputable def iter (g:Polynomial (Polynomial B)):ℕ->B⟦X⟧
 | 0=> 0
 | m+1=> -Ev (iter g m) X g
variable (g:Polynomial (Polynomial B)) (h00:(g.coeff 0).coeff 0=0)
 (h10:(g.coeff 1).coeff 0=0)
include h00
lemma zwo (m:ℕ):constantCoeff (iter g m)=0:=by
 cases m with
 | zero=> simp[iter]
 | succ m=>
   rw[iter,map_neg,zwz (iter g m) X g (zwo m) (by simp),h00,neg_zero]
include h10
lemma zwT (m:ℕ):(X:B⟦X⟧)^(m+1)∣iter g (m+1)-iter g m:=by
 induction m with
 | zero=>
   rw[zero_add,pow_one,X_dvd_iff,iter,iter,sub_zero,map_neg,
    zwz (iter g 0) X g (by simp[iter]) (by simp),h00,neg_zero]
 | succ m ih=>
   have:=contract g h10 X (by simp) (by omega) (zwo g h00 m) ih
   rw[show iter g (m+1+1)-iter g (m+1) =
    -(Ev (iter g (m+1)) X g-Ev (iter g m) X g) by simp only[iter];ring]
   exact (dvd_neg).mpr this
lemma zwH (m:ℕ):(X:B⟦X⟧)^(m+1)∣iter g m+Ev (iter g m) X g:=by
 have:=zwT g h00 h10 m
 rw[show iter g m+Ev (iter g m) X g = -(iter g (m+1)-iter g m) by simp only[iter];ring]
 exact (dvd_neg).mpr this
omit h00 in
theorem zwU (m:ℕ) {x x':B⟦X⟧} (hx:constantCoeff x=0)
  (hx':constantCoeff x'=0) (hr:(X:B⟦X⟧)^(m+1)∣x+Ev x X g)
  (hr':(X:B⟦X⟧)^(m+1)∣x'+Ev x' X g):(X:B⟦X⟧)^(m+1)∣x-x':=by
 have key: ∀ k,1<=k->k<=m+1->(X:B⟦X⟧)^k∣x-x':=by
  intro k hk1 hkm
  induction k with
  | zero=> omega
  | succ k ih=>
    rcases Nat.eq_zero_or_pos k with rfl|hk
    ·rw[zero_add,pow_one,X_dvd_iff,map_sub,hx,hx',sub_zero]
    have hc:=contract g h10 X (by simp) hk hx' (ih hk (by omega))
    have h1:(X:B⟦X⟧)^(k+1)∣x+Ev x X g:=
     dvd_trans (pow_dvd_pow _ hkm) hr
    have h2:(X:B⟦X⟧)^(k+1)∣x'+Ev x' X g:=
     dvd_trans (pow_dvd_pow _ hkm) hr'
    have:=dvd_sub (dvd_sub h1 h2) hc
    rwa [show x+Ev x X g-(x'+Ev x' X g)-(Ev x X g-Ev x' X g)=x-x' by ring]
     at this
 exact key (m+1) (by omega) le_rfl
omit h00 h10 in
theorem prof_iter {G:Grading B} {α β:ℤ}
  (hg: ∀ a b:ℕ,G.mem (α-a*α+b*β) ((g.coeff a).coeff b)) (m:ℕ):
  Prof G α β (iter g m):=by
 induction m with
 | zero=> exact Prof.zero
 | succ m ih=>
   refine (zwh ih Prof.zwv g fun a b=> ?_).neg
   exact G.congr_mem (by ring) (hg a b)
end uwZ
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uADU
open PowerSeries uwZ
variable {B:Type*} [CommRing B]
noncomputable def flow (f:Polynomial (Polynomial B)) (s:B) (m:ℕ):B⟦X⟧ :=
 C s*iter (red f s) m
noncomputable def parameter (s:B):B⟦X⟧ :=C (s^2)*X
noncomputable def jet (f:Polynomial (Polynomial B)) (s:B) (m:ℕ):
 Polynomial (Polynomial B) →+* B⟦X⟧ :=Ev (flow f s m) (parameter s)
lemma zwV (f:Polynomial (Polynomial B)) (s:B) (m:ℕ):
  constantCoeff (flow f s m)=0:=by
 simp[flow,zwo _ (zwn f s)]
lemma zwW (s:B):constantCoeff (parameter s)=0:=by
 simp[parameter]
lemma zwX (f H:Polynomial (Polynomial B)) (s:B) (m:ℕ):
  constantCoeff (jet f s m H)=(H.coeff 0).coeff 0:=
 zwz _ _ H (zwV f s m) (zwW s)
theorem zw4 (f:Polynomial (Polynomial B)) (s:B) (m:ℕ)
  (a7:(f.coeff 0).coeff 0=0) (h10:(f.coeff 1).coeff 0=s):
  (X:B⟦X⟧)^(m+1)∣jet f s m f:=by
 change X^(m+1)∣Ev (C s*iter (red f s) m) (C (s^2)*X) f
 rw[red_spec f s a7 h10]
 exact dvd_mul_of_dvd_right
  (zwH _ (zwn f s) (zwA f s) m) _
lemma zwY {G:Grading B} {u v:ℤ} {f:Polynomial (Polynomial B)} {s:B}
  (hs:G.mem v s)
  (hf: ∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b)) (a b:ℕ):
  G.mem ((u-v)-a*(u-v)+b*(2*v)) (((red f s).coeff a).coeff b):=by
 rw[coeff_red,zw2]
 split_ifs with h
 ·refine G.congr_mem ?_ (G.mul_mem (hf a b) (G.pow_mem hs (a+2*b-2)))
  rw[Nat.cast_sub h]
  push_cast
  ring
 ·exact G.zero_mem _
lemma prof_flow {G:Grading B} {u v:ℤ} {f:Polynomial (Polynomial B)} {s:B}
  (hs:G.mem v s)
  (hf: ∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b)) (m:ℕ):
  Prof G u (2*v) (flow f s m):=by
 exact ((Prof.zwm hs).mul (prof_iter (red f s) (zwY hs hf) m)).congr (by ring)
lemma zwZ {G:Grading B} {v:ℤ} {s:B} (hs:G.mem v s):
  Prof G 0 (2*v) (parameter s):=by
 exact ((Prof.zwm (G.pow_mem hs 2)).mul Prof.zwv).congr (by ring)
theorem prof_jet {G:Grading B} {u v W:ℤ} {f H:Polynomial (Polynomial B)} {s:B}
  (hs:G.mem v s)
  (hf: ∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b))
  (hH: ∀ a b:ℕ,G.mem (W-a*u) ((H.coeff a).coeff b)) (m:ℕ):
  Prof G W (2*v) (jet f s m H):=by
 refine zwh (prof_flow hs hf m) (zwZ hs) H fun a b=> ?_
 simpa using hH a b
end uADU
end ProximityPrize.SubmissionBinaryLower
end
end
namespace ProximityPrize.SubmissionBinaryLower
namespace uwZ.Grading
variable {B:Type*} [CommRing B]
open Polynomial
def poly (G:Grading B) (w:ℤ):Grading (Polynomial B) where
 mem n p:= ∀ a:ℕ,G.mem (n-a*w) (p.coeff a)
 zero_mem _ a:=by simpa using G.zero_mem _
 add_mem hp hq a:=by simpa using G.add_mem (hp a) (hq a)
 neg_mem hp a:=by simpa using G.neg_mem (hp a)
 mul_mem {n m p q} hp hq a:=by
  rw[Polynomial.coeff_mul]
  refine G.sum_mem _ _ fun ij hij=> ?_
  have heq:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine G.congr_mem ?_ (G.mul_mem (hp ij.1) (hq ij.2))
  rw[← heq]
  push_cast
  ring
 one_mem a:=by
  rw[Polynomial.coeff_one]
  split_ifs with ha
  ·subst a;simpa using G.one_mem
  ·exact G.zero_mem _
lemma zw6 {G:Grading B} {w n:ℤ} {c:B} (hc:G.mem n c):
  (G.poly w).mem n (Polynomial.C c):=by
 intro a
 rw[Polynomial.coeff_C]
 split_ifs with ha
 ·subst a;simpa using hc
 ·exact G.zero_mem _
lemma zwp (G:Grading B) (w:ℤ):(G.poly w).mem w Polynomial.X:=by
 intro a
 rw[Polynomial.coeff_X]
 split_ifs with ha
 ·subst a;simpa using G.one_mem
 ·exact G.zero_mem _
lemma eval₂_mem {A:Type*} [CommRing A] (G:Grading B) (f:A →+* B)
  (p:Polynomial A) {w n:ℤ} {x:B} (hx:G.mem w x)
  (hp: ∀ a:ℕ,G.mem (n-a*w) (f (p.coeff a))):
  G.mem n (Polynomial.eval₂ f x p):=by
 rw[Polynomial.eval₂_eq_sum_range]
 refine G.sum_mem _ _ fun a _=> ?_
 exact G.congr_mem (by ring) (G.mul_mem (hp a) (G.pow_mem hx a))
lemma comp_mem {G:Grading B} {w n:ℤ} {p q:Polynomial B}
  (hp:(G.poly w).mem n p) (hq:(G.poly w).mem w q):
  (G.poly w).mem n (p.comp q):=by
 exact eval₂_mem (G.poly w) Polynomial.C p hq (fun a=> zw6 (hp a))
lemma taylor_mem {G:Grading B} {w n:ℤ} {p:Polynomial B} {c:B}
  (hp:(G.poly w).mem n p) (hc:G.mem w c):
  (G.poly w).mem n (Polynomial.taylor c p):=
 comp_mem hp ((G.poly w).add_mem (zwp G w) (zw6 hc))
lemma map_mem {A:Type*} [CommRing A] {G:Grading A} {H:Grading B}
  (f:A →+* B) (hf: ∀ n x,G.mem n x->H.mem n (f x)) {w n:ℤ}
  {p:Polynomial A} (hp:(G.poly w).mem n p):
  (H.poly w).mem n (p.map f):=by
 intro a
 rw[Polynomial.coeff_map]
 exact hf _ _ (hp a)
end uwZ.Grading
namespace u9j
open Polynomial
section Scaling
variable {B:Type*} [CommRing B]
lemma zx0 (p:B[X]) (a:B) (k:ℕ):
  PowerSeries.coeff k (p.eval₂ PowerSeries.C (PowerSeries.C a*PowerSeries.X)) =
   p.coeff k*a^k:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=> simp[hp,hq,add_mul]
 | monomial n c=>
   simp only[eval₂_monomial,mul_pow,← map_pow,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow,coeff_monomial,Finsupp.single_apply]
   by_cases h:n=k
   ·subst k;simp
   ·simp[h,Ne.symm h]
lemma zx1 (p:B[X]) (z a:B):
  (taylor z p).eval₂ PowerSeries.C (PowerSeries.C a*PowerSeries.X) =
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X):=by
 rw[taylor_apply,eval₂_comp]
 congr 1
 simp[add_comm]
variable [IsDomain B]
theorem zx2 (p:B[X]) (z a:B) (ha:a≠0) (r:ℕ)
  (hv:(PowerSeries.X:PowerSeries B)^r ∣
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X)):
  (Polynomial.X-C z)^r∣p:=by
 have ht:Polynomial.X^r∣taylor z p:=by
  rw[Polynomial.X_pow_dvd_iff]
  intro k hk
  have hc:=PowerSeries.X_pow_dvd_iff.mp hv k hk
  rw[← zx1,zx0] at hc
  exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ ha)
 obtain ⟨q,hq⟩:=ht
 refine ⟨taylor (-z) q,?_⟩
 have a7:=congrArg (taylor (-z)) hq
 simpa [taylor_taylor,taylor_X,sub_eq_add_neg] using a7
end Scaling
section Resultant
variable {B:Type*} [CommRing B] [IsDomain B]
noncomputable def zw3 (y:PowerSeries B) (z a:B):
  Polynomial (Polynomial B) →+* PowerSeries B:=
 uwZ.Ev y (PowerSeries.C z+PowerSeries.C a*PowerSeries.X)
omit [IsDomain B] in
lemma zx3 (p:B[X]) (y:PowerSeries B) (z a:B):
  zw3 y z a (C p) =
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X):=by
 simp[zw3,uwZ.Ev,coe_eval₂RingHom]
theorem zx4 (R H:Polynomial (Polynomial B))
  (m n:ℕ) (hR:R.natDegree<=m) (hH:H.natDegree<=n) (a9:m≠0\/n≠0)
  (y:PowerSeries B) (z a:B) (ha:a≠0) (r:ℕ)
  (ab:(PowerSeries.X:PowerSeries B)^r∣zw3 y z a R)
  (a8:(PowerSeries.X:PowerSeries B)^r∣zw3 y z a H):
  (Polynomial.X-C z)^r∣Polynomial.resultant R H m n:=by
 obtain ⟨p,q,_,_,a7⟩:=exists_mul_add_mul_eq_C_resultant R H hR hH a9
 apply zx2 _ z a ha r
 rw[← zx3 _ y z a,← a7,map_add,map_mul,map_mul]
 exact dvd_add (dvd_mul_of_dvd_left ab _) (dvd_mul_of_dvd_left a8 _)
variable [UniqueFactorizationMonoid B]
lemma YNS (R H:Polynomial (Polynomial B))
  (a9:Irreducible R) (hpos:0<R.natDegree) (aj: ¬ R∣H):
  Polynomial.resultant R H R.natDegree H.natDegree≠0:=by
 let A:=Polynomial B
 let K:=FractionRing A
 have a8:Function.Injective (algebraMap A K):=IsFractionRing.injective A K
 have a7:R.IsPrimitive:=a9.isPrimitive (by omega)
 have ai:Irreducible (R.map (algebraMap A K)):=
  a7.irreducible_iff_irreducible_map_fraction_map.mp a9
 have ab: ¬ R.map (algebraMap A K)∣H.map (algebraMap A K):=
  fun h=> aj (a7.dvd_of_fraction_map_dvd_fraction_map h)
 have hcop:IsCoprime (R.map (algebraMap A K)) (H.map (algebraMap A K)):=by
  by_contra hn
  exact ab (ai.dvd_iff_not_isCoprime.mpr hn)
 have ak:=Polynomial.resultant_ne_zero _ _ hcop
 intro hz
 have hm:=Polynomial.resultant_map_map R H R.natDegree H.natDegree (algebraMap A K)
 rw[hz,map_zero] at hm
 apply ak
 rwa [Polynomial.natDegree_map_eq_of_injective a8,
  Polynomial.natDegree_map_eq_of_injective a8]
theorem zx5 {ι:Type*} (R H:Polynomial (Polynomial B))
  (aj:Irreducible R) (ai:0<R.natDegree) (ab: ¬ R∣H)
  (dR dH:ℕ) (a9: ∀ j,(R.coeff j).natDegree<=dR)
  (a8: ∀ j,(H.coeff j).natDegree<=dH)
  (zs:ι ↪ B) (S:Finset ι) (r:ι->ℕ) (y:ι->PowerSeries B) (a:ι->B)
  (ha: ∀ i∈S,a i≠0)
  (am: ∀ i∈S,(PowerSeries.X:PowerSeries B)^r i∣zw3 (y i) (zs i) (a i) R)
  (ao: ∀ i∈S,(PowerSeries.X:PowerSeries B)^r i∣zw3 (y i) (zs i) (a i) H):
  ∑ i∈S,r i<=H.natDegree*dR+R.natDegree*dH:=by
 classical
 let res:=Polynomial.resultant R H R.natDegree H.natDegree
 have ak:res≠0:=YNS R H aj ai ab
 let K:=FractionRing B
 let f:B →+* K:=algebraMap B K
 have hf:Function.Injective f:=IsFractionRing.injective B K
 let pts:ι ↪ K:=zs.trans ⟨f,hf⟩
 have al:res.map f≠0:=(Polynomial.map_ne_zero_iff hf).mpr ak
 have a7: ∀ i∈S,r i<=(res.map f).rootMultiplicity (pts i):=by
  intro i hi
  rw[Polynomial.le_rootMultiplicity_iff al]
  have hd:=zx4 R H R.natDegree H.natDegree le_rfl le_rfl
   (Or.inl (by omega)) (y i) (zs i) (a i) (ha i hi) (r i) (am i hi) (ao i hi)
  simpa [res,pts] using Polynomial.map_dvd f hd
 calc
  ∑ i∈S,r i<= ∑ i∈S,(res.map f).rootMultiplicity (pts i):=
    Finset.sum_le_sum a7
  _<=(res.map f).natDegree:=uiw.uzU _ pts S
  _=res.natDegree:=Polynomial.natDegree_map_eq_of_injective hf res
  _<=H.natDegree*dR+R.natDegree*dH:=
   Polynomial.natDegree_resultant_le_of_coeff_natDegree_le R H _ _ dR dH a9 a8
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
noncomputable def YNj (u v:B):
  Polynomial (Polynomial B) →+* Polynomial (Polynomial B):=
 (Polynomial.mapRingHom (Polynomial.taylorAlgHom u).toRingHom).comp
  (Polynomial.taylorAlgHom (Polynomial.C v)).toRingHom
lemma zwq (x y:PowerSeries B) (u v:B) (f:Polynomial (Polynomial B)):
  Ev x y (YNj u v f)=Ev (x+PowerSeries.C v) (y+PowerSeries.C u) f:=by
 induction f using Polynomial.induction_on' with
 | add p q hp hq=> simp[hp,hq]
 | monomial a p=>
   simp[YNj,taylor_apply,zw5,eval₂_comp,eval₂_pow,eval₂_add,
    eval₂_C,eval₂_X]
lemma shift_mem {G:Grading B} {u v W:ℤ} {p:Polynomial (Polynomial B)} {x y:B}
  (hp:((G.poly u).poly v).mem W p) (hx:G.mem u x) (hy:G.mem v y):
  ((G.poly u).poly v).mem W (YNj x y p):=by
 apply Grading.map_mem (Polynomial.taylorAlgHom x).toRingHom
  (fun _ _ h=> Grading.taylor_mem h hx)
 exact Grading.taylor_mem hp (Grading.zw6 hy)
end Shift
section Coordinates
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def reorder:Tri →+* Tri:=
 Polynomial.mapRingHom Polynomial.Bivariate.swap.toRingHom
noncomputable def center (P:F[X]) (z:F):Tri →+* Tri:=
 (YNj (Polynomial.C z) P).comp reorder
lemma coeff_swap (p:Polynomial (Polynomial F)) (a b:ℕ):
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
lemma eval_swap (p:Polynomial (Polynomial F)) (z:F):
  (Polynomial.Bivariate.swap p).eval (Polynomial.C z) =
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
lemma zx6 (R:Tri) (P:F[X]) (z:F):
  (reorder R).eval₂ (Polynomial.evalRingHom (Polynomial.C z)) P=triEval R z P:=by
 induction R using Polynomial.induction_on' with
 | add R S hR hS=> simp[hR,hS,triEval,YQA]
 | monomial a p=>
   simp[reorder,eval_swap,triEval,YQA,coe_evalRingHom]
lemma zws (R:Tri) (P:F[X]) (z:F):
  (((center P z R).coeff 0).coeff 0)=triEval R z P:=by
 simp only[center,YNj,RingHom.comp_apply,Polynomial.coe_mapRingHom,coeff_map]
 change ((Polynomial.taylor (Polynomial.C z)
  ((Polynomial.taylor (Polynomial.C P) (reorder R)).coeff 0)).coeff 0)=_
 rw[taylor_coeff_zero,taylor_coeff_zero]
 calc
  _=(reorder R).eval₂ (Polynomial.evalRingHom (Polynomial.C z)) P:=by
   simpa only [coe_evalRingHom,eval_C] using
    (Polynomial.eval₂_at_apply (p:=reorder R)
     (Polynomial.evalRingHom (Polynomial.C z)) (Polynomial.C P)).symm
  _=_:=zx6 R P z
lemma zx7 (R:Tri) (P:F[X]) (z:F):
  center P z (Polynomial.derivative R)=Polynomial.derivative (center P z R):=by
 simp[center,YNj,reorder,taylor_apply,derivative_map,derivative_comp]
lemma zwt (R:Tri) (P:F[X]) (z:F):
  (((center P z R).coeff 1).coeff 0)=triEval (Polynomial.derivative R) z P:=by
 rw[← zws,zx7,coeff_derivative]
 simp
noncomputable def YN8 (R:Tri) (P:F[X]) (z:F):F[X]:=
 triEval (Polynomial.derivative R) z P
noncomputable def theta (R:Tri) (P:F[X]) (z:F) (m:ℕ):
  Tri →+* PowerSeries (F[X]):=
 (jet (center P z R) (YN8 R P z) m).comp (center P z)
lemma zwB (R H:Tri) (P:F[X]) (z:F) (m:ℕ):
  theta R P z m H=u9j.zw3
   (PowerSeries.C P+flow (center P z R) (YN8 R P z) m)
   (Polynomial.C z) ((YN8 R P z)^2) (reorder H):=by
 rw[theta,RingHom.comp_apply,center,RingHom.comp_apply,jet,RingHom.comp_apply,zwq]
 simp only[u9j.zw3,parameter,add_comm]
lemma theta_self (R:Tri) (P:F[X]) (z:F) (m:ℕ) (hR:triEval R z P=0):
  (PowerSeries.X:PowerSeries (F[X]))^(m+1)∣theta R P z m R:=by
 rw[theta,RingHom.comp_apply]
 apply zw4
 ·rwa [zws]
 ·exact zwt R P z
lemma zx8 (R H:Tri) (P:F[X]) (z:F) (m:ℕ):
  PowerSeries.constantCoeff (theta R P z m H)=triEval H z P:=by
 rw[theta,RingHom.comp_apply,zwX,zws]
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
lemma zx9 (p:Polynomial (Polynomial F)) (b:ℕ):
  ((Polynomial.Bivariate.swap p).coeff b).natDegree<=p.natDegree:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro a ha
 rw[coeff_swap,Polynomial.coeff_eq_zero_of_natDegree_lt ha,Polynomial.coeff_zero]
lemma zxa (R:Tri) (D W:ℕ) (hR:wd R D<=W):
  (((zvO F).poly 0).poly D).mem W (reorder R):=by
 intro a b
 simp only[reorder,Polynomial.coe_mapRingHom,coeff_map]
 change (zvO F).mem ((W:ℤ)-a*D-b*0)
  (((Polynomial.Bivariate.swap (R.coeff a)).coeff b))
 rw[mul_zero,sub_zero]
 by_cases hz:(Polynomial.Bivariate.swap (R.coeff a)).coeff b=0
 ·exact Or.inl hz
 right
 have ha:R.coeff a≠0:=by
  intro h
  simp[h] at hz
 have h1:=zx9 (R.coeff a) b
 have h2:=(ucT.Weighted.ukg R D a ha).trans hR
 have h1':(((Polynomial.Bivariate.swap (R.coeff a)).coeff b).natDegree:ℤ)<=
   (R.coeff a).natDegree:=by exact_mod_cast h1
 have h2':((R.coeff a).natDegree:ℤ)+D*a<=W:=by exact_mod_cast h2
 nlinarith
lemma zwC (R:Tri) (P:F[X]) (z:F) (D W:ℕ)
  (hR:wd R D<=W) (hP:P.natDegree<=D) (a b:ℕ):
  (zvO F).mem ((W:ℤ)-a*D) (((center P z R).coeff a).coeff b):=by
 have hc:(((zvO F).poly 0).poly D).mem W (center P z R):=by
  rw[center,RingHom.comp_apply]
  apply shift_mem (zxa R D W hR)
  ·exact Or.inr (by simp)
  ·exact Or.inr (by exact_mod_cast hP)
 have h:=hc a b
 simpa [Grading.poly] using h
lemma YNT (R:Tri) (P:F[X]) (z:F) (D w:ℕ)
  (hR:wd R D<=w) (hP:P.natDegree<=D):
  (zvO F).mem ((w:ℤ)-D) (YN8 R P z):=by
 rw[YN8,← zwt]
 simpa using zwC R P z D w hR hP 1 0
theorem zxb (R H:Tri) (P:F[X]) (z:F) (D w W m:ℕ)
  (hR:wd R D<=w) (hH:wd H D<=W) (hP:P.natDegree<=D):
  Prof (zvO F) W (2*((w:ℤ)-D)) (theta R P z m H):=by
 rw[theta,RingHom.comp_apply]
 apply prof_jet (u:=D) (v:=(w:ℤ)-D)
  (YNT R P z D w hR hP)
 ·intro a b
  convert zwC R P z D w hR hP a b using 1
  congr 1
  ring
 ·exact zwC H P z D W hH hP
theorem zxc (R H:Tri) (P:F[X]) (z:F) (D w W m ρ:ℕ)
  (hR:wd R D<=w) (hH:wd H D<=W) (hP:P.natDegree<=D)
  (a7:PowerSeries.coeff ρ (theta R P z m H)≠0):
  ((PowerSeries.coeff ρ (theta R P z m H)).natDegree:ℤ)<=
   W+2*((w:ℤ)-D)*ρ:=
 (zxb R H P z D w W m hR hH hP ρ).resolve_left a7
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
lemma zwu (R:Tri):(reorder R).natDegree=R.natDegree:=
 Polynomial.natDegree_map_eq_of_injective Polynomial.Bivariate.swap.injective R
lemma zxd {R:Tri} (hR:R≠0):reorder R≠0:=
 (Polynomial.map_ne_zero_iff Polynomial.Bivariate.swap.injective).mpr hR
lemma zxe {R:Tri} (hR:Irreducible R):Irreducible (reorder R):=
 (MulEquiv.irreducible_iff
  (f:=(Polynomial.mapEquiv Polynomial.Bivariate.swap.toRingEquiv).toMulEquiv)).mpr hR
lemma zwI (R:Tri) (d:ℕ)
  (hR: ∀ j a,((R.coeff j).coeff a).natDegree<=d) (j:ℕ):
  ((reorder R).coeff j).natDegree<=d:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro b hb
 ext a
 simp only[reorder,Polynomial.coe_mapRingHom,coeff_map,coeff_zero]
 change ((Polynomial.Bivariate.swap (R.coeff j)).coeff b).coeff a=0
 rw[coeff_swap]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hR j a).trans_lt hb)
theorem YNU {ι:Type*} (R H:Tri) (P:F[X]) (z:F)
  (D w W m ρ:ℕ) (hR:wd R D<=w) (hH:wd H D<=W) (hP:P.natDegree<=D)
  (ω:ι ↪ F) (A:Finset ι) (orders:ι->ℕ)
  (ho: ∀ i∈A,(Polynomial.X-Polynomial.C (ω i))^orders i ∣
   PowerSeries.coeff ρ (theta R P z m H))
  (hgt:(W:ℤ)+2*((w:ℤ)-D)*ρ < ∑ i∈A,(orders i:ℤ)):
  PowerSeries.coeff ρ (theta R P z m H)=0:=by
 classical
 by_contra hne
 have hdeg:=zxc R H P z D w W m ρ hR hH hP hne
 have hc: ∑ i∈A,orders i<=(PowerSeries.coeff ρ (theta R P z m H)).natDegree:=by
  calc
   ∑ i∈A,orders i<=
     ∑ i∈A,(PowerSeries.coeff ρ (theta R P z m H)).rootMultiplicity (ω i):=
    Finset.sum_le_sum fun i hi=> (Polynomial.le_rootMultiplicity_iff hne).mpr (ho i hi)
   _<=_:=uiw.uzU _ ω A
 have hc': ∑ i∈A,(orders i:ℤ)<=
   ((PowerSeries.coeff ρ (theta R P z m H)).natDegree:ℤ):=by exact_mod_cast hc
 omega
theorem YNV (R H:Tri) (aj:Irreducible R)
  (hH:H≠0) (hsmall:H.natDegree<R.natDegree)
  (dR dH:ℕ) (ab: ∀ j a,((R.coeff j).coeff a).natDegree<=dR)
  (a9: ∀ j a,((H.coeff j).coeff a).natDegree<=dH)
  (S:Finset F) (P:F->F[X]) (r:F->ℕ) (m:ℕ)
  (a7: ∀ z∈S,triEval R z (P z)=0)
  (a8: ∀ z∈S,YN8 R (P z) z≠0)
  (hr: ∀ z∈S,r z<=m+1)
  (hvan: ∀ z∈S,∀ ρ < r z,PowerSeries.coeff ρ (theta R (P z) z m H)=0):
  ∑ z∈S,r z<=H.natDegree*dR+R.natDegree*dH:=by
 have hn: ¬ reorder R∣reorder H:=by
  intro hd
  have hh:=Polynomial.natDegree_le_of_dvd hd (zxd hH)
  rw[zwu,zwu] at hh
  omega
 have ai:0<(reorder R).natDegree:=by rw[zwu];omega
 let zs:F ↪ F[X]:=⟨Polynomial.C,Polynomial.C_injective⟩
 let y:F->PowerSeries (F[X]):=fun z=> PowerSeries.C (P z) +
  uADU.flow (center (P z) z R) (YN8 R (P z) z) m
 have hc:=u9j.zx5 (reorder R) (reorder H)
  (zxe aj) ai hn dR dH
  (zwI R dR ab) (zwI H dH a9)
  zs S r y (fun z=> (YN8 R (P z) z)^2)
  (fun z hz=> pow_ne_zero _ (a8 z hz))
  (fun z hz=> ?_) (fun z hz=> ?_)
 ·simpa only [zwu] using hc
 ·dsimp only[y,zs,Function.Embedding.coeFn_mk]
  rw[← zwB]
  exact dvd_trans (pow_dvd_pow _ (hr z hz)) (theta_self R (P z) z m (a7 z hz))
 ·dsimp only[y,zs,Function.Embedding.coeFn_mk]
  rw[← zwB]
  exact PowerSeries.X_pow_dvd_iff.mpr (hvan z hz)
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
lemma zwr (x y:PowerSeries B) (η:Polynomial B) (f:Polynomial (Polynomial B)):
  Ev x y (shear η f)=Ev (x+η.eval₂ PowerSeries.C y) y f:=by
 simp[shear,zw5,eval₂_comp,eval₂_add,eval₂_C,eval₂_X]
lemma zwJ (η:Polynomial B) (hη:η.coeff 0=0)
  (f:Polynomial (Polynomial B)):
  ((shear η f).coeff 0).coeff 0=(f.coeff 0).coeff 0:=by
 induction f using Polynomial.induction_on' with
 | add f g hf hg=> simp[hf,hg]
 | monomial a p=>
   have hη':η.eval 0=0:=by simpa only [coeff_zero_eq_eval_zero] using hη
   simp[shear,coeff_zero_eq_eval_zero,eval_comp,hη',eval_pow,Finsupp.single_apply]
   split_ifs<;>simp[*]
lemma zxf (η:Polynomial B) (f:Polynomial (Polynomial B)):
  shear η (Polynomial.derivative f)=Polynomial.derivative (shear η f):=by
 simp[shear,derivative_comp]
lemma zwK (η:Polynomial B) (hη:η.coeff 0=0)
  (f:Polynomial (Polynomial B)):
  ((shear η f).coeff 1).coeff 0=(f.coeff 1).coeff 0:=by
 have h:=zwJ η hη (Polynomial.derivative f)
 rw[zxf,coeff_derivative,coeff_derivative] at h
 simpa using h
noncomputable def correction (η:Polynomial B) (s:B):PowerSeries B:=
 PowerSeries.C s*PowerSeries.X*η.divX.eval₂ PowerSeries.C (parameter s)
lemma zxg (η:Polynomial B) (s:B):
  PowerSeries.constantCoeff (correction η s)=0:=by
 simp[correction]
lemma zxh (η:Polynomial B) (hη:η.coeff 0=0) (s:B):
  PowerSeries.C s*correction η s=η.eval₂ PowerSeries.C (parameter s):=by
 have a7:Polynomial.X*η.divX=η:=by
  simpa [hη] using Polynomial.X_mul_divX_add η
 conv_rhs=> rw[← a7,eval₂_mul,eval₂_X]
 simp only[correction,parameter,pow_two,map_mul]
 ring
lemma zwg (f:Polynomial (Polynomial B)) (y x x':PowerSeries B):
  x-x'∣Ev x y f-Ev x' y f:=by
 have h:=Polynomial.sub_dvd_eval_sub x x'
  (f.map (Polynomial.eval₂RingHom PowerSeries.C y))
 simpa [Polynomial.eval_map,zw5] using h
lemma zw8 (f:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (x:PowerSeries B):
  Ev (PowerSeries.C s*(x-correction η s)) (parameter s) (shear η f) =
   Ev (PowerSeries.C s*x) (parameter s) f:=by
 rw[zwr,← zxh η hη s]
 rw[mul_sub,sub_add_cancel]
variable [IsDomain B]
lemma zw9 {c:B} (hc:c≠0) {x:PowerSeries B} {n:ℕ}
  (h:(PowerSeries.X:PowerSeries B)^n∣PowerSeries.C c*x):
  (PowerSeries.X:PowerSeries B)^n∣x:=by
 rw[PowerSeries.X_pow_dvd_iff] at h ⊢
 intro k hk
 have a7:=h k hk
 rw[PowerSeries.coeff_C_mul] at a7
 exact (mul_eq_zero.mp a7).resolve_left hc
lemma zxi (f:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (hs:s≠0) (m:ℕ)
  (a7:(f.coeff 0).coeff 0=0) (h10:(f.coeff 1).coeff 0=s):
  let x:=iter (red f s) m-correction η s
  (PowerSeries.X:PowerSeries B)^(m+1) ∣
   x+Ev x PowerSeries.X (red (shear η f) s):=by
 dsimp only
 apply zw9 (pow_ne_zero 2 hs)
 rw[← red_spec (shear η f) s
  (by rw[zwJ η hη,a7]) (by rw[zwK η hη,h10])]
 change PowerSeries.X^(m+1) ∣
  Ev (PowerSeries.C s*(iter (red f s) m-correction η s)) (parameter s) (shear η f)
 rw[zw8 f η hη s]
 exact zw4 f s m a7 h10
lemma zxj (f:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (hs:s≠0) (m:ℕ)
  (a7:(f.coeff 0).coeff 0=0) (h10:(f.coeff 1).coeff 0=s):
  (PowerSeries.X:PowerSeries B)^(m+1) ∣
   (iter (red f s) m-correction η s)-iter (red (shear η f) s) m:=by
 apply zwU (red (shear η f) s) (zwA _ _) m
 ·simp[zwo _ (zwn f s),zxg]
 ·exact zwo _ (zwn _ _) m
 ·exact zxi f η hη s hs m a7 h10
 ·exact zwH _ (zwn _ _) (zwA _ _) m
theorem zxk (f H:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (hs:s≠0) (m:ℕ)
  (a7:(f.coeff 0).coeff 0=0) (h10:(f.coeff 1).coeff 0=s):
  (PowerSeries.X:PowerSeries B)^(m+1) ∣
   jet f s m H-jet (shear η f) s m (shear η H):=by
 have hc:=dvd_mul_of_dvd_right (zxj f η hη s hs m a7 h10)
  (PowerSeries.C s)
 rw[mul_sub] at hc
 have he:=dvd_trans hc (zwg (shear η H) (parameter s) _ _)
 rw[zw8 H η hη s] at he
 exact he
theorem zxl (f H:Polynomial (Polynomial B)) (η:Polynomial B)
  (hη:η.coeff 0=0) (s:B) (hs:s≠0) (m ρ:ℕ) (hρ:ρ<=m)
  (a7:(f.coeff 0).coeff 0=0) (h10:(f.coeff 1).coeff 0=s):
  PowerSeries.coeff ρ (jet f s m H) =
   PowerSeries.coeff ρ (jet (shear η f) s m (shear η H)):=by
 have h:=PowerSeries.X_pow_dvd_iff.mp (zxk f H η hη s hs m a7 h10) ρ (by omega)
 simpa only [map_sub,sub_eq_zero] using h
theorem zxm {G:Grading B} {L N:ℤ}
  (f H:Polynomial (Polynomial B)) (η:Polynomial B) (hη:η.coeff 0=0)
  (s:B) (hs:s≠0) (m ρ:ℕ) (hρ:ρ<=m)
  (a7:(f.coeff 0).coeff 0=0) (h10:(f.coeff 1).coeff 0=s)
  (a8:G.mem L s)
  (hf: ∀ a b:ℕ,G.mem (1+L-a) (((shear η f).coeff a).coeff b))
  (hH: ∀ a b:ℕ,G.mem (N-a) (((shear η H).coeff a).coeff b)):
  G.mem (N+2*L*ρ) (PowerSeries.coeff ρ (jet f s m H)):=by
 rw[zxl f H η hη s hs m ρ hρ a7 h10]
 exact prof_jet (u:=1) a8 (by simpa using hf) (by simpa using hH) m ρ
end uAoJ
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAQ3
open Polynomial uwZ ukO uAoJ
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def zwb (z:F):F[X] →+* Polynomial (Polynomial F):=
 Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
  (Polynomial.X+Polynomial.C (Polynomial.C z))
noncomputable def zwa (x:F) (Δ:F[X]) (z:F):Tri →+* Tri:=
 Polynomial.eval₂RingHom (R:=Polynomial (Polynomial F)) (S:=Tri)
  (Polynomial.eval₂RingHom (R:=Polynomial F) (S:=Tri)
   (Polynomial.C.comp (zwb z))
   (Polynomial.C (Polynomial.C ((Polynomial.X:F[X])-Polynomial.C x))))
  (Polynomial.X+Polynomial.C (Polynomial.C Δ))
lemma zxn (π:F[X]) (n:ℤ) (hn:n<=0) (p:Polynomial (Polynomial F)):
  ((Grading.ord π).poly 0).mem n p:=by
 intro b
 change π^(n-b*0).toNat∣p.coeff b
 simp[Int.toNat_eq_zero.mpr hn]
theorem zxo (S:Tri) (x z:F) (Δ:F[X]) (μ:ℕ)
  (hS: ∀ a b,a+b<μ->(S.coeff b).coeff a=0)
  (hΔ:Polynomial.X-Polynomial.C x∣Δ):
  (((Grading.ord (Polynomial.X-Polynomial.C x)).poly 0).poly 1).mem μ
   (zwa x Δ z S):=by
 let π:F[X]:=Polynomial.X-Polynomial.C x
 let G:=((Grading.ord π).poly 0).poly 1
 have hπ:(Grading.ord π).mem 1 π:=by simp[Grading.ord]
 have hΔ':(Grading.ord π).mem 1 Δ:=by simpa [Grading.ord,π] using hΔ
 apply Grading.eval₂_mem G _ S
  (G.add_mem (Grading.zwp _ _) (Grading.zw6 (Grading.zw6 hΔ')))
 intro b
 apply Grading.eval₂_mem G _ (S.coeff b)
  (Grading.zw6 (Grading.zw6 hπ))
 intro a
 by_cases hlt:a+b<μ
 ·rw[hS a b hlt,map_zero]
  exact G.zero_mem _
 ·apply Grading.zw6
  apply zxn
  push_cast
  omega
noncomputable def displacement (y:F[X]) (z:F):Polynomial (Polynomial F):=
 zwb z y-Polynomial.C (Polynomial.C (y.eval z))
lemma zwL (y:F[X]) (z:F):(displacement y z).coeff 0=0:=by
 induction y using Polynomial.induction_on' with
 | add p q hp hq=> simp[displacement,map_add] at hp hq ⊢;linear_combination hp+hq
 | monomial a c=>
   simp[displacement,zwb,coeff_zero_eq_eval_zero,eval₂_monomial,
    eval_pow,eval_mul]
lemma zxp (R:Tri) (x z:F) (P y:F[X]):
  zwa x (P-Polynomial.C (y.eval z)) z (ucV.YQz R x y) =
   shear (displacement y z) (center P z R):=by
 induction R using Polynomial.induction_on' with
 | add R S hR hS=>
   simpa [ucV.YQz,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (· + ·) hR hS
 | monomial j p=>
   induction p using Polynomial.induction_on' with
   | add p q hp hq=>
     simpa [ucV.YQz,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (· + ·) hp hq
   | monomial a p=>
     induction p using Polynomial.induction_on' with
     | add p q hp hq=>
       simpa [ucV.YQz,Polynomial.Bivariate.shift,add_comp] using congrArg₂ (· + ·) hp hq
     | monomial b c=>
       simp[zwa,ucV.YQz,Polynomial.Bivariate.shift,
        shear,center,YNj,reorder,zwb,displacement,
        Polynomial.Bivariate.swap_monomial_monomial,Polynomial.taylor_apply,
        Polynomial.eval₂_pow,Polynomial.eval₂_add,
        Polynomial.eval₂_mul,Polynomial.eval₂_monomial]
       simp only[← C_mul_X_pow_eq_monomial,map_mul,map_pow]
       ring
lemma zwD (R:Tri) (x z:F) (P y:F[X]) (μ:ℕ)
  (hR:ucV.YQB R x y μ) (a7:P.eval x=y.eval z) (a b:ℕ):
  (Grading.ord (Polynomial.X-Polynomial.C x)).mem ((μ:ℤ)-a)
   (((shear (displacement y z) (center P z R)).coeff a).coeff b):=by
 have hΔ:Polynomial.X-Polynomial.C x∣P-Polynomial.C (y.eval z):=by
  rw[Polynomial.dvd_iff_isRoot]
  simp[Polynomial.IsRoot,a7]
 have h:=zxo (ucV.YQz R x y) x z
  (P-Polynomial.C (y.eval z)) μ hR hΔ
 rw[zxp] at h
 simpa [Grading.poly] using h a b
theorem YNW (R H:Tri) (x z:F) (P y:F[X]) (μ ν m ρ:ℕ)
  (hμ:1<=μ) (hρ:ρ<=m)
  (hR:ucV.YQB R x y μ) (hH:ucV.YQB H x y ν)
  (a7:P.eval x=y.eval z) (a8:BCHKSSubstitutionVanish.triEval R z P=0)
  (hs:YN8 R P z≠0):
  (Polynomial.X-Polynomial.C x)^(ν+2*ρ*(μ-1)) ∣
   PowerSeries.coeff ρ (theta R P z m H):=by
 let π:F[X]:=Polynomial.X-Polynomial.C x
 let f:=center P z R
 let η:=displacement y z
 have hη:η.coeff 0=0:=zwL y z
 have a9:(f.coeff 0).coeff 0=0:=by
  rw[zws];exact a8
 have h10:(f.coeff 1).coeff 0=YN8 R P z:=zwt R P z
 have ab:(Grading.ord π).mem ((μ:ℤ)-1) (YN8 R P z):=by
  have h:=zwD R x z P y μ hR a7 1 0
  rw[zwK _ (zwL y z),zwt] at h
  exact h
 have ho:=zxm (G:=Grading.ord π) (L:=(μ:ℤ)-1) (N:=ν)
  f (center P z H) η hη (YN8 R P z) hs m ρ hρ a9 h10 ab
  (fun a b=> by
   rw[show (1:ℤ)+((μ:ℤ)-1)-a=μ-a by ring]
   exact zwD R x z P y μ hR a7 a b)
  (zwD H x z P y ν hH a7)
 change π^((ν:ℤ)+2*((μ:ℤ)-1)*ρ).toNat∣_ at ho
 have he:((ν:ℤ)+2*((μ:ℤ)-1)*ρ).toNat=ν+2*ρ*(μ-1):=by
  have hi:(ν:ℤ)+2*((μ:ℤ)-1)*ρ=(ν+2*ρ*(μ-1):ℕ):=by
   rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hμ]
   push_cast
   ring
  rw[hi,Int.toNat_natCast]
 rw[he] at ho
 exact ho
theorem zxq (R H G:Tri) (x z:F) (P y:F[X]) (μ ν m ρ:ℕ)
  (hμ:1<=μ) (hρ:ρ<=m)
  (hR:ucV.YQB R x y μ)
  (hflat:ucV.YQB (H+R*G) x y ν)
  (a8:P.eval x=y.eval z) (a7:BCHKSSubstitutionVanish.triEval R z P=0)
  (hs:YN8 R P z≠0):
  (Polynomial.X-Polynomial.C x)^(ν+2*ρ*(μ-1)) ∣
   PowerSeries.coeff ρ (theta R P z m H):=by
 have ho:=YNW R (H+R*G) x z P y μ ν m ρ hμ hρ hR hflat a8 a7 hs
 have hmul:(PowerSeries.X:PowerSeries (F[X]))^(m+1)∣theta R P z m (R*G):=by
  rw[map_mul]
  exact dvd_mul_of_dvd_left (theta_self R P z m a7) _
 have a9:=PowerSeries.X_pow_dvd_iff.mp hmul ρ (by omega)
 have ab:theta R P z m (H+R*G)=theta R P z m H+theta R P z m (R*G):=
  (theta R P z m).map_add H (R*G)
 rw[ab,map_add,a9,add_zero] at ho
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
local notation "wd" => ucT.Weighted.ubm
lemma zxr (A:Finset ι) (ν μ:ι->ℕ) (W w D ρ:ℕ)
  (hb:2*(ρ:ℤ)*((w:ℤ)-D - ∑ i∈A,((μ i-1:ℕ):ℤ)) <
   (∑ i∈A,(ν i:ℤ))-W):
  (W:ℤ)+2*((w:ℤ)-D)*ρ <
   ∑ i∈A,((ν i+2*ρ*(μ i-1):ℕ):ℤ):=by
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,
  ← Finset.mul_sum]
 nlinarith
theorem uAmZ (R H:Tri) (al:Irreducible R)
  (hH:H≠0) (ab:H.natDegree<R.natDegree)
  (D w W dR e m:ℕ) (ao:wd R D<=w) (am:wd H D<=W)
  (ak: ∀ j a,((R.coeff j).coeff a).natDegree<=dR)
  (aj: ∀ j a,((H.coeff j).coeff a).natDegree<=e)
  (ω:ι ↪ F) (y:ι->F[X]) (μ ν:ι->ℕ) (G:ι->Tri)
  (S:Finset F) (P:F->F[X]) (A:F->Finset ι) (r:F->ℕ)
  (hP: ∀ z∈S,(P z).natDegree<=D)
  (a7: ∀ z∈S,triEval R z (P z)=0)
  (a8: ∀ z∈S,YN8 R (P z) z≠0)
  (hr: ∀ z∈S,r z<=m+1)
  (hμ: ∀ z∈S,∀ i∈A z,1<=μ i)
  (ai: ∀ z∈S,∀ i∈A z,ucV.YQB R (ω i) (y i) (μ i))
  (hflat: ∀ z∈S,∀ i∈A z,ucV.YQB (H+R*G i) (ω i) (y i) (ν i))
  (a9: ∀ z∈S,∀ i∈A z,(P z).eval (ω i)=(y i).eval z)
  (hb: ∀ z∈S,∀ ρ < r z,
   2*(ρ:ℤ)*((w:ℤ)-D - ∑ i∈A z,((μ i-1:ℕ):ℤ)) <
    (∑ i∈A z,(ν i:ℤ))-W):
  ∑ z∈S,r z<=H.natDegree*dR+R.natDegree*e:=by
 apply YNV R H al hH ab dR e ak aj S P r m a7 a8 hr
 intro z hz ρ hρ
 have hρm:ρ<=m:=by have:=hr z hz;omega
 apply YNU R H (P z) z D w W m ρ ao am (hP z hz)
  ω (A z) (fun i=> ν i+2*ρ*(μ i-1))
 ·intro i hi
  exact zxq R H (G i) (ω i) z (P z) (y i) (μ i) (ν i) m ρ
   (hμ z hz i hi) hρm (ai z hz i hi) (hflat z hz i hi)
   (a9 z hz i hi) (a7 z hz) (a8 z hz)
 ·exact zxr (A z) ν μ W w D ρ (hb z hz ρ hρ)
end uAoK
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u9i
open Polynomial ufW ucV Module
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def YNC (x:F) (y:F[X]):Tri →ₗ[F] Tri where
 toFun R:=YQz R x y
 map_add' R H:=by simp[YQz,Polynomial.Bivariate.shift]
 map_smul' a R:=by simp[YQz,Polynomial.Bivariate.shift,Algebra.smul_def]
section Kernel
variable {ι:Type*} [Fintype ι]
noncomputable def constraints (R:Tri) (B:Finset (ℕ × ℕ × ℕ))
  (C T:ι->Finset (ℕ × ℕ × ℕ)) (x:ι->F) (y:ι->F[X]):
  ((B->F) × (∀ i,C i->F)) →ₗ[F] (∀ i,T i->F):=
 LinearMap.pi fun i=>
  let first:((B->F) × (∀ i,C i->F)) →ₗ[F] Tri:=
   (YNC (x i) (y i)).comp
    ((YNo B).comp (LinearMap.fst F (B->F) (∀ i,C i->F)))
  let second:((B->F) × (∀ i,C i->F)) →ₗ[F] Tri:=
   (LinearMap.mulLeft F (YQz R (x i) (y i))).comp
    ((YNo (C i)).comp
     ((LinearMap.proj i:(∀ i,C i->F) →ₗ[F] (C i->F)).comp
      (LinearMap.snd F (B->F) (∀ i,C i->F))))
  (YNu (T i)).comp
   ((first+second):((B->F) × (∀ i,C i->F)) →ₗ[F] Tri)
theorem YO2 (R:Tri) (B:Finset (ℕ × ℕ × ℕ))
  (C T:ι->Finset (ℕ × ℕ × ℕ)) (x:ι->F) (y:ι->F[X])
  (a7:(∑ i,(T i).card)<B.card + ∑ i,(C i).card)
  (a8: ∀ i (c:C i->F),
   YNu (T i) (YQz R (x i) (y i)*YNo (C i) c)=0->c=0):
  ∃ (c:B->F) (g: ∀ i,C i->F),c≠0/\
   ∀ i,YNu (T i) (YQz (YNo B c) (x i) (y i) +
    YQz R (x i) (y i)*YNo (C i) (g i))=0:=by
 classical
 have a9:finrank F (∀ i,T i->F)<finrank F ((B->F) × (∀ i,C i->F)):=by
  simpa [Module.finrank_prod,Module.finrank_pi_fintype] using a7
 have hk:=LinearMap.ker_ne_bot_of_finrank_lt
  (f:=constraints R B C T x y) a9
 obtain ⟨v,hv,ai⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk
 change constraints R B C T x y v=0 at hv
 have ab: ∀ i,YNu (T i) (YQz (YNo B v.1) (x i) (y i) +
   YQz R (x i) (y i)*YNo (C i) (v.2 i))=0:=
  fun i=> congrFun hv i
 refine ⟨v.1,v.2,?_,ab⟩
 intro hzero
 have hg:v.2=0:=by
  funext i
  apply a8 i
  have hi:=ab i
  rw[hzero,map_zero,show YQz 0 (x i) (y i)=0 by
   simp[YQz,Polynomial.Bivariate.shift],zero_add] at hi
  exact hi
 exact ai (Prod.ext hzero hg)
end Kernel
theorem YO3 (S:Tri) (hS:S≠0) (s q d g:ℕ)
  (am:WtLE 0 q 1 d S) (C T:Finset (ℕ × ℕ × ℕ))
  (aj: ∀ p∈C,p.1+p.2.1<s-tord S)
  (ak: ∀ p∈C,q*p.2.1+p.2.2<=g)
  (hT: ∀ a b l,a+b<s->q*b+l<=d+g->(a,b,l)∈T)
  (c:C->F) (hc:YNu T (S*YNo C c)=0):c=0:=by
 classical
 let G:=YNo C c
 have a8:G∈supp C:=u6f C c
 by_cases hG:G=0
 ·apply YNI C
  simpa [G] using hG
 have ai:WtLE 0 q 1 g G:=by
  intro a b l hn
  have hp:(a,b,l)∈C:=by
   by_contra hnot
   exact hn (a8 a b l hnot)
  simpa using ak _ hp
 have ab:=am.mul ai
 have ao:S*G≠0:=mul_ne_zero hS hG
 have ho:s<=tord (S*G):=by
  apply (u7c ao).mpr
  intro a b hab
  ext l
  change c3 (S*G) a b l=0
  by_cases hp:(a,b,l)∈T
  ·exact congrFun hc ⟨(a,b,l),hp⟩
  ·by_contra hn
   apply hp
   apply hT a b l hab
   simpa using ab a b l hn
 rw[tord_mul hS hG] at ho
 have al:=(u7c hG).mp (show s-tord S<=tord G by omega)
 funext p
 have a9:=al p.1.1 p.1.2.1 (aj p.1 p.2)
 have a7:=zwl C c p.1.1 p.1.2.1 p.1.2.2
 rw[dite_eq_left p.2] at a7
 have hz:c3 G p.1.1 p.1.2.1 p.1.2.2=0:=by simp[c3,a9]
 exact a7.symm.trans hz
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
lemma mem_slice (b A L a b' l:ℕ):
  (a,b',l)∈slice b A L↔b'=b/\a<A/\l<L:=by
 simp only[slice,Finset.mem_map,Finset.mem_product,Finset.mem_range]
 constructor
 ·rintro ⟨⟨a',l'⟩,⟨ha,hl⟩,he⟩
  have h:=Prod.mk.inj he
  have h':=Prod.mk.inj h.2
  exact ⟨h'.1.symm,h.1 ▸ ha,h'.2 ▸ hl⟩
 ·rintro ⟨rfl,ha,hl⟩
  exact ⟨(a,l),⟨ha,hl⟩,rfl⟩
lemma card_slice (b A L:ℕ):(slice b A L).card=A*L:=by
 simp[slice]
def box (h:ℕ) (A L:ℕ->ℕ):Finset (ℕ × ℕ × ℕ):=
 (Finset.range h).biUnion fun b=> slice b (A b) (L b)
lemma mem_box (h:ℕ) (A L:ℕ->ℕ) (a b l:ℕ):
  (a,b,l)∈box h A L↔b<h/\a<A b/\l<L b:=by
 simp only[box,Finset.mem_biUnion,Finset.mem_range,mem_slice]
 constructor
 ·rintro ⟨b',hb,he,ha,hl⟩
  subst b'
  exact ⟨hb,ha,hl⟩
 ·rintro ⟨hb,ha,hl⟩
  exact ⟨b,hb,rfl,ha,hl⟩
theorem card_box (h:ℕ) (A L:ℕ->ℕ):
  (box h A L).card = ∑ b∈Finset.range h,A b*L b:=by
 rw[box,Finset.card_biUnion]
 ·exact Finset.sum_congr rfl fun b _=> card_slice b (A b) (L b)
 ·intro b _ b' _ hne
  apply Finset.disjoint_left.mpr
  rintro ⟨a,c,l⟩ h1 h2
  have a8:=(mem_slice b (A b) (L b) a c l).mp h1
  have a7:=(mem_slice b' (A b') (L b') a c l).mp h2
  exact hne (a8.1.symm.trans a7.1)
def auxiliary (D W q e h:ℕ):Finset (ℕ × ℕ × ℕ):=
 box h (fun b=> W+1-D*b) (fun b=> e+1-q*b)
lemma zwE (D W q e h a b l:ℕ):
  (a,b,l)∈auxiliary D W q e h ↔
   b<h/\a+D*b<=W/\q*b+l<=e:=by
 rw[auxiliary,mem_box]
 omega
theorem zxs (D W q e h:ℕ):
 (auxiliary D W q e h).card =
  ∑ b∈Finset.range h,(W+1-D*b)*(e+1-q*b):=card_box _ _ _
def conditions (s q e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box s (fun b=> s-b) (fun b=> e+1-q*b)
lemma YND (s q e a b l:ℕ):
  (a,b,l)∈conditions s q e↔a+b<s/\q*b+l<=e:=by
 rw[conditions,mem_box]
 omega
theorem YO4 (s q e:ℕ):
  (conditions s q e).card = ∑ b∈Finset.range s,(s-b)*(e+1-q*b):=
 card_box _ _ _
theorem YNX (D W q e h:ℕ):
  h*(W-h*D)*(e-q*h)<=(auxiliary D W q e h).card:=by
 rw[zxs]
 calc
  h*(W-h*D)*(e-q*h) =
    ∑ b∈Finset.range h,(W-h*D)*(e-q*h):=by simp[Nat.mul_assoc]
  _<=_:=by
   apply Finset.sum_le_sum
   intro b hb
   have a7:b<=h:=Nat.le_of_lt (Finset.mem_range.mp hb)
   have hD:=Nat.mul_le_mul_left D a7
   have hq:=Nat.mul_le_mul_left q a7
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
lemma YNL {T:Finset (ℕ × ℕ × ℕ)} {R:Tri} {α β γ k:ℕ}
  (hR:R∈supp T) (hT: ∀ p∈T,α*p.1+β*p.2.1+γ*p.2.2<=k):
  WtLE α β γ k R:=by
 intro a b l hn
 apply hT (a,b,l)
 by_contra ht
 exact hn (hR a b l ht)
lemma weight_add {R H:Tri} {α β γ k:ℕ}
  (hR:WtLE α β γ k R) (hH:WtLE α β γ k H):WtLE α β γ k (R+H):=by
 intro a b l hn
 by_cases hr:c3 R a b l=0
 ·apply hH a b l
  simpa [YNw,hr] using hn
 ·exact hR a b l hr
lemma zwM (R:Tri) (q e:ℕ):
  WtLE 0 q 1 e R↔(((zvO F).poly 0).poly q).mem e R:=by
 constructor
 ·intro h b a
  by_cases hz:(R.coeff b).coeff a=0
  ·exact Or.inl hz
  right
  have hl:c3 R a b ((R.coeff b).coeff a).natDegree≠0:=by
   simpa [c3] using Polynomial.leadingCoeff_ne_zero.mpr hz
  have hb:=h a b _ hl
  have hbi:(q:ℤ)*b+((R.coeff b).coeff a).natDegree<=e:=by
   exact_mod_cast (by simpa using hb:q*b+((R.coeff b).coeff a).natDegree<=e)
  change (((R.coeff b).coeff a).natDegree:ℤ)<=(e:ℤ)-b*q-a*0
  nlinarith
 ·intro h a b l hn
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
  (hR:WtLE 0 q 1 e R) (hy:y.natDegree<=q):
  WtLE 0 q 1 e (ucV.YQz R x y):=by
 apply (zwM _ q e).mpr
 change (((zvO F).poly 0).poly q).mem e (YNj (Polynomial.C x) y R)
 apply shift_mem ((zwM R q e).mp hR)
 ·exact Or.inr (by simp)
 ·exact Or.inr (by exact_mod_cast hy)
lemma YNY (R:Tri) (D W:ℕ) (hR:WtLE 1 D 0 W R):
  ucT.Weighted.ubm R D<=W:=by
 classical
 unfold ucT.Weighted.ubm
 apply Finset.sup_le
 intro b hb
 have a8:R.coeff b≠0:=Polynomial.mem_support_iff.mp hb
 have a7:(R.coeff b).coeff (R.coeff b).natDegree≠0:=by
  simpa using Polynomial.leadingCoeff_ne_zero.mpr a8
 obtain ⟨l,hl⟩:=Polynomial.nonempty_support_iff.mpr a7
 have h:=hR (R.coeff b).natDegree b l (Polynomial.mem_support_iff.mp hl)
 simpa using h
lemma zxt {T:Finset (ℕ × ℕ × ℕ)} {R:Tri} {h:ℕ}
  (a7:R≠0) (hR:R∈supp T) (hT: ∀ p∈T,p.2.1<h):R.natDegree<h:=by
 have a8:R.coeff R.natDegree≠0:=by simpa using Polynomial.leadingCoeff_ne_zero.mpr a7
 obtain ⟨a,ha⟩:=Polynomial.nonempty_support_iff.mpr a8
 obtain ⟨l,hl⟩:=Polynomial.nonempty_support_iff.mpr (Polynomial.mem_support_iff.mp ha)
 apply hT (a,R.natDegree,l)
 by_contra ht
 exact (Polynomial.mem_support_iff.mp hl) (hR a R.natDegree l ht)
lemma YNM {R:Tri} (D W q e h:ℕ) (a7:R≠0)
  (hR:R∈supp (auxiliary D W q e h)):
  ucT.Weighted.ubm R D<=W/\R.natDegree<h/\WtLE 0 q 1 e R:=by
 refine ⟨YNY R D W (YNL hR ?_),zxt a7 hR ?_,
  YNL hR ?_⟩
 ·rintro ⟨a,b,l⟩ hp
  simpa using ((zwE D W q e h a b l).mp hp).2.1
 ·rintro ⟨a,b,l⟩ hp
  exact ((zwE D W q e h a b l).mp hp).1
 ·rintro ⟨a,b,l⟩ hp
  simpa using ((zwE D W q e h a b l).mp hp).2.2
lemma YO5 (R:Tri) (s q e:ℕ) (hR:WtLE 0 q 1 e R)
  (hc:YNu (conditions s q e) R=0):
  ∀ a b,a+b<s->(R.coeff b).coeff a=0:=by
 intro a b hab
 ext l
 change c3 R a b l=0
 by_contra hn
 have a7:=hR a b l hn
 have hp:(a,b,l)∈conditions s q e:=
  (YND s q e a b l).mpr ⟨hab,by simpa using a7⟩
 exact hn (congrFun hc ⟨(a,b,l),hp⟩)
section Inverse
variable {B:Type*} [CommRing B]
lemma YNN (u v:B) (R:Polynomial (Polynomial B)):
  YNj u v (YNj (-u) (-v) R)=R:=by
 have hh:(YNj u v).comp (YNj (-u) (-v))=RingHom.id _:=by
  apply Polynomial.ringHom_ext
  ·intro p
   simp[YNj,Polynomial.taylor_taylor]
  ·simp[YNj,Polynomial.taylor_apply]
 exact RingHom.congr_fun hh R
end Inverse
end ut7
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u3d
open uwY ufW
def YNn (s h q e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box h (fun _=> s) (fun b=> e+1-q*b)
def YNx (s h q e:ℕ):Finset (ℕ × ℕ × ℕ):=YNn s (h+s) q (e+q*s)
def YNp (s q d e:ℕ):Finset (ℕ × ℕ × ℕ):=
 box s (fun _=> s) (fun b=> e+q*s+1-(d+q*b))
lemma mem_input (s h q e a b l:ℕ):
  (a,b,l)∈YNn s h q e↔a<s/\b<h/\q*b+l<=e:=by
 rw[YNn,mem_box]
 omega
lemma mem_broad (s h q e a b l:ℕ):
  (a,b,l)∈YNx s h q e↔a<s/\b<h+s/\q*b+l<=e+q*s:=
 mem_input s (h+s) q (e+q*s) a b l
lemma YNO (s q d e a b l:ℕ):
  (a,b,l)∈YNp s q d e↔a<s/\b<s/\d+q*b+l<=e+q*s:=by
 rw[YNp,mem_box]
 omega
lemma card_input (s h q e:ℕ):
 (YNn s h q e).card = ∑ b∈Finset.range h,s*(e+1-q*b):=card_box _ _ _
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
lemma YO6 (S G:Tri) (s h q d e:ℕ) (hY:S.natDegree<=h)
  (hW:WtLE 0 q 1 d S) (hG:G∈supp (YNp s q d e))
  (a b l:ℕ) (ha:a<s) (a8:c3 (S*G) a b l≠0):
  (a,b,l)∈YNx s h q e:=by
 classical
 by_contra hnot
 apply a8
 rw[zwk]
 refine Finset.sum_eq_zero fun bb hbb=> Finset.sum_eq_zero fun aa haa=>
  Finset.sum_eq_zero fun ll hll=> ?_
 by_cases hs:c3 S aa.1 bb.1 ll.1=0
 ·simp[hs]
 by_cases hg:c3 G aa.2 bb.2 ll.2=0
 ·simp[hg]
 have a7:S.coeff bb.1≠0:=by
  intro hz
  simp[c3,hz] at hs
 have hb1:bb.1<=h:=(Polynomial.le_natDegree_of_ne_zero a7).trans hY
 have hp:(aa.2,bb.2,ll.2)∈YNp s q d e:=by
  by_contra hp
  exact hg (hG aa.2 bb.2 ll.2 hp)
 have hM:=(YNO s q d e aa.2 bb.2 ll.2).mp hp
 have hS:=hW aa.1 bb.1 ll.1 hs
 have hb:=Finset.HasAntidiagonal.mem_antidiagonal.mp hbb
 have hl:=Finset.HasAntidiagonal.mem_antidiagonal.mp hll
 have ht:(a,b,l)∈YNx s h q e:=by
  apply (mem_broad s h q e a b l).mpr
  refine ⟨ha,by omega,?_⟩
  rw[← hb,← hl]
  nlinarith only[hS,hM.2.2]
 exact False.elim (hnot ht)
noncomputable def YNv (s:ℕ) (S:Tri) (BT:Finset (ℕ × ℕ × ℕ)):
  supp (F:=F) BT →ₗ[F] (Tri ⧸ YNm s S):=
 (Ideal.Quotient.mkₐ F (YNm s S)).toLinearMap.domRestrict (supp BT)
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
lemma YNA (G:Tri) (s h q e:ℕ) (hG:G∈supp (YNn s h q e)):
  (Polynomial.X:Tri)^s*G∈supp (YNx s h q e):=by
 intro a b l hnot
 unfold c3
 rw[Polynomial.coeff_X_pow_mul']
 split_ifs with hb
 ·apply hG a (b-s) l
  intro hp
  have hm:=(mem_input s h q e a (b-s) l).mp hp
  apply hnot
  apply (mem_broad s h q e a b l).mpr
  refine ⟨hm.1,by omega,?_⟩
  have heq:q*b=q*(b-s)+q*s:=by
   rw[← Nat.mul_add,Nat.sub_add_cancel hb]
  omega
 ·simp
noncomputable def phi (S:Tri) (s h q e:ℕ):
  supp (F:=F) (YNn s h q e) →ₗ[F] (Tri ⧸ YNm s S):=
 (Ideal.Quotient.mkₐ F (YNm s S)).toLinearMap.comp
  ((LinearMap.mulLeft F ((Polynomial.X:Tri)^s)).comp (supp (YNn s h q e)).subtype)
end uADV
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoM
open ufW P64C7 u3d uADV Module
lemma YO7 (s h q e:ℕ):(YNn s h q e).card<=s*h*(e+1):=by
 rw[card_input]
 calc
  _<= ∑ _∈Finset.range h,s*(e+1):=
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
noncomputable def zwf (x:F):Tri:=
 Polynomial.C (Polynomial.X-Polynomial.C (Polynomial.C x))
noncomputable def zwd (y:F[X]):Tri:=
 Polynomial.X-Polynomial.C (Polynomial.C y)
def YNy (R H:Tri) (x:F) (y:F[X]) (s:ℕ):Prop:=
 ∃ A B:Tri,zwd y^s*H=zwf x^s*A+R*B
lemma YNE (R:Tri) (x:F) (y:F[X]):
  (YQz R x y).natDegree<=R.natDegree:=by
 change (Polynomial.map _ (Polynomial.taylor _ R)).natDegree<=R.natDegree
 exact Polynomial.natDegree_map_le.trans_eq (Polynomial.natDegree_taylor R _)
noncomputable def restriction (x:F) (y:F[X]) (D W q e h s:ℕ):
  supp (F:=F) (auxiliary D W q e h) →ₗ[F] supp (F:=F) (YNn s h q e):=
 LinearMap.codRestrict (supp (YNn s h q e))
  ((cut (YNn s h q e)).comp
   ((u9i.YNC x y).comp (supp (auxiliary D W q e h)).subtype))
  (fun H=> cut_mem _ _)
lemma YO8 (x:F) (y:F[X]) (D W q e h s:ℕ)
  (hy:y.natDegree<=q) (H:Tri) (hH:H∈supp (auxiliary D W q e h)):
  ∀ a b l,a<s->c3 (YQz H x y) a b l≠0 →
   (a,b,l)∈YNn s h q e:=by
 intro a b l ha hn
 have a7:H≠0:=by
  intro hz
  simp[hz,YQz,Polynomial.Bivariate.shift,c3] at hn
 have hc:=YNM D W q e h a7 hH
 have hw:=uw4 H x y q e hc.2.2 hy a b l hn
 have a8:(YQz H x y).coeff b≠0:=by
  intro hz
  simp[c3,hz] at hn
 have hb:=(Polynomial.le_natDegree_of_ne_zero a8).trans (YNE H x y)
 exact (mem_input s h q e a b l).mpr ⟨ha,hb.trans_lt hc.2.1,by simpa using hw⟩
lemma YO9 (R H:Tri) (x:F) (y:F[X]) (s:ℕ)
  (hm:(Polynomial.X:Tri)^s*YQz H x y∈YNm s (YQz R x y)):
  YNy R H x y s:=by
 obtain ⟨A,B,he⟩:=Ideal.mem_span_pair.mp hm
 let inv:=YNj (-(Polynomial.C x)) (-y)
 have hi (G:Tri):inv (YQz G x y)=G:=by
  change YNj (-(Polynomial.C x)) (-y) (YNj (Polynomial.C x) y G)=G
  simpa [inv] using YNN (-(Polynomial.C x)) (-y) G
 have hx:inv (U:Tri)=zwf x:=by
  simp[inv,U,zwf,YNj,Polynomial.taylor_apply,sub_eq_add_neg]
 have hv:inv (Polynomial.X:Tri)=zwd y:=by
  simp[inv,zwd,YNj,Polynomial.taylor_apply,sub_eq_add_neg]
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
theorem zxu (π:B) (hπ:Prime π) (s m:ℕ)
  (g h:PowerSeries B) (a7: ¬ π∣PowerSeries.constantCoeff g)
  (a8: ∀ ρ≤m,π^s∣PowerSeries.coeff ρ (g*h)):
  ∀ ρ≤m,π^s∣PowerSeries.coeff ρ h:=by
 classical
 intro ρ
 induction ρ using Nat.strong_induction_on with
 | ind ρ ih=>
  intro hρ
  have a9:π^s ∣ ∑ p∈(Finset.antidiagonal ρ).erase (0,ρ),
    PowerSeries.coeff p.1 g*PowerSeries.coeff p.2 h:=by
   apply Finset.dvd_sum
   intro p hp
   obtain ⟨ai,hp⟩:=Finset.mem_erase.mp hp
   have he:=Finset.mem_antidiagonal.mp hp
   have ab:p.2<ρ:=by
    by_contra hn
    apply ai
    apply Prod.ext<;>omega
   exact dvd_mul_of_dvd_right (ih p.2 ab (ab.le.trans hρ)) _
  have hh:=a8 ρ hρ
  rw[PowerSeries.coeff_mul,
   ← Finset.sum_erase_add _ _ (show (0,ρ)∈Finset.antidiagonal ρ by simp)] at hh
  have hc:π^s∣PowerSeries.coeff 0 g*PowerSeries.coeff ρ h:=by
   simpa only [add_sub_cancel_left] using dvd_sub hh a9
  exact hπ.pow_dvd_of_dvd_mul_left s
   (by simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using a7) hc
end Cancellation
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma zxv (R:Tri) (P:F[X]) (x z:F) (m:ℕ):
  theta R P z m (zwf x)=PowerSeries.C (Polynomial.X-Polynomial.C x):=by
 rw[zwB]
 simp[zwf,reorder,u9j.zw3,uwZ.Ev,
  Polynomial.Bivariate.swap_Y,Polynomial.Bivariate.swap_C_C]
lemma zxw (P y:F[X]) (z:F):
  triEval (zwd y) z P=P-Polynomial.C (y.eval z):=by
 simp[zwd,triEval,YQA]
theorem YOa (R H:Tri) (x z:F) (P y:F[X]) (s m ρ:ℕ)
  (hflat:YNy R H x y s) (a9:P.eval x≠y.eval z)
  (a7:triEval R z P=0) (hρ:ρ<=m):
  (Polynomial.X-Polynomial.C x)^s∣PowerSeries.coeff ρ (theta R P z m H):=by
 obtain ⟨A,B,he⟩:=hflat
 let π:F[X]:=Polynomial.X-Polynomial.C x
 let g:=theta R P z m (zwd y)^s
 have a8: ¬ π∣PowerSeries.constantCoeff g:=by
  rw[Polynomial.dvd_iff_isRoot]
  change ¬ Polynomial.eval x (PowerSeries.constantCoeff g)=0
  dsimp[g]
  rw[map_pow,zx8,zxw]
  simpa using pow_ne_zero s (sub_ne_zero.mpr a9)
 apply zxu π (Polynomial.prime_X_sub_C x) s m g (theta R P z m H) a8
  (fun k hk=> ?_) ρ hρ
 have hmul:(PowerSeries.X:PowerSeries (F[X]))^(m+1)∣theta R P z m (R*B):=by
  rw[map_mul]
  exact dvd_mul_of_dvd_left (theta_self R P z m a7) _
 have hz:=PowerSeries.X_pow_dvd_iff.mp hmul k (by omega)
 have ht:=congrArg (theta R P z m) he
 rw[map_mul,map_pow,map_add,map_mul,map_pow,zxv] at ht
 change g*theta R P z m H=_ at ht
 rw[ht,map_add,hz,add_zero,← map_pow,PowerSeries.coeff_C_mul]
 exact dvd_mul_right _ _
end uAY6
end ProximityPrize.SubmissionBinaryLower
end
end
end UnitGroupOfP64C7Residual
