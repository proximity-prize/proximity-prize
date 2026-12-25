import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Polynomial.Basic
import ProximityPrize.SubmissionBinaryLower.P64Charging
import ArkLib.Data.Polynomial.ResultantDegree
set_option linter.all false

















set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalFibres
open Polynomial
variable {S:Type*} [CommRing S]
def remainderConditions (F:S[X]) (d L:S):ℕ→S[X]→Prop
 | 0,_=> True
 | n+1,G=> ∃ q:S,G.coeff 0=L*q ∧
   remainderConditions F d L n ((C d*G-F*C q).divX)
theorem cleared_identity (F:S[X]) (d L:S) (hF:F.coeff 0=d*L)
  (n:ℕ) (G:S[X]) (h:remainderConditions F d L n G):
  ∃ U V:S[X],C d^n*G=F*U+X^n*V:=by
 induction n generalizing G with
 | zero=> exact ⟨0,G,by simp⟩
 | succ n ih=>
  obtain ⟨q,hq,hrest⟩:=h
  let B:=C d*G-F*C q
  have h0:B.coeff 0=0:=by simp[B,hF,hq];ring
  have hdiv:B=X*B.divX:=by
   simpa [h0,mul_comm] using (B.divX_mul_X_add).symm
  obtain ⟨U,V,hUV⟩:=ih B.divX hrest
  refine ⟨C d^n*C q+X*U,V,?_⟩
  calc
   C d^(n+1)*G=C d^n*(F*C q+B):=by dsimp[B];rw[pow_succ];ring
   _=C d^n*(F*C q)+X*(C d^n*B.divX):=by linear_combination C d^n*hdiv
   _=_:=by rw[hUV,pow_succ];ring
theorem miss_dvd {T:Type*} [CommRing T] (ev:S[X] →+* T) (π:T)
  (F G:S[X]) (d L:S) (hF:F.coeff 0=d*L) (n:ℕ)
  (rows:remainderConditions F d L n G)
  (hf:ev F=0) (ht:ev X=π^2) (hu:IsCoprime π (ev (C d))):
  π^(2*n)∣ev G:=by
 obtain ⟨U,V,h⟩:=cleared_identity F d L hF n G rows
 have hv:=congrArg ev h
 simp only[map_mul,map_pow,map_add,hf,zero_mul,zero_add,ht,←pow_mul] at hv
 have hcop:IsCoprime (π^(2*n)) (ev (C d)^n):=hu.pow
 exact hcop.dvd_of_dvd_mul_left ⟨_,hv⟩
end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalFibres
section
namespace ProximityPrize.SubmissionBinaryLower
namespace P64Found
open Polynomial Module
section Coeff
variable {F:Type*} [CommSemiring F]
noncomputable def c3 (f:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ):F :=
 ((f.coeff b).coeff a).coeff l
noncomputable def mono3 (a b l:ℕ):Polynomial (Polynomial (Polynomial F)) :=
 monomial b (monomial a (monomial l 1))
lemma c3_mono3 (a b l a' b' l':ℕ) :
  c3 (mono3 (F:=F) a b l) a' b' l'=if a=a'∧b=b'∧l=l' then 1 else 0:=by
 unfold c3 mono3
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
lemma c3_add (f g:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ) :
  c3 (f+g) a b l=c3 f a b l+c3 g a b l:=by simp[c3]
lemma c3_zero (a b l:ℕ):c3 (0:Polynomial (Polynomial (Polynomial F))) a b l=0:=by
 simp[c3]
lemma c3_smul (c:F) (f:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ) :
  c3 (c • f) a b l=c*c3 f a b l:=by simp[c3,Polynomial.coeff_smul]
lemma c3_sum {ι:Type*} (s:Finset ι) (f:ι → Polynomial (Polynomial (Polynomial F)))
  (a b l:ℕ):c3 (∑ i∈s,f i) a b l = ∑ i∈s,c3 (f i) a b l:=by
 simp[c3,finsetSum_coeff]
lemma ext_c3 {f g:Polynomial (Polynomial (Polynomial F))} (h:∀ a b l,c3 f a b l=c3 g a b l) :
  f=g:=by
 ext b a l
 exact h a b l
lemma c3_mul (f g:Polynomial (Polynomial (Polynomial F))) (a b l:ℕ) :
  c3 (f*g) a b l = ∑ bb∈Finset.HasAntidiagonal.antidiagonal b,
   ∑ aa∈Finset.HasAntidiagonal.antidiagonal a, ∑ ll∈Finset.HasAntidiagonal.antidiagonal l,c3 f aa.1 bb.1 ll.1*c3 g aa.2 bb.2 ll.2:=by
 simp only[c3,coeff_mul,finsetSum_coeff]
end Coeff
section Weight
variable {F:Type*} [CommSemiring F]
def WtLE (α β γ k:ℕ) (f:Polynomial (Polynomial (Polynomial F))):Prop :=
 ∀ a b l,c3 f a b l≠0 → α*a+β*b+γ*l≤k
theorem WtLE.mul {α β γ k k':ℕ} {f g:Polynomial (Polynomial (Polynomial F))}
  (hf:WtLE α β γ k f) (hg:WtLE α β γ k' g):WtLE α β γ (k+k') (f*g):=by
 intro a b l hne
 by_contra hlt
 apply hne
 rw[c3_mul]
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
  (hf:WtLE α β γ k f) (hk:k≤k'):WtLE α β γ k' f :=
 fun a b l h => (hf a b l h).trans hk
end Weight
section Supp
variable {F:Type*} [Field F]
def supp (T:Finset (ℕ × ℕ × ℕ)):Submodule F (Polynomial (Polynomial (Polynomial F))) where
 carrier:={f | ∀ a b l,(a,b,l) ∉ T → c3 f a b l=0}
 add_mem' hf hg a b l h:=by rw[c3_add,hf a b l h,hg a b l h,add_zero]
 zero_mem' a b l _:=c3_zero a b l
 smul_mem' c f hf a b l h:=by rw[c3_smul,hf a b l h,mul_zero]
@[instance_reducible] noncomputable instance (T:Finset (ℕ × ℕ × ℕ)) :
  AddCommGroup (supp (F:=F) T) :=
 @Submodule.addCommGroup F (Polynomial (Polynomial (Polynomial F))) _ _ _ (supp T)
lemma supp_mono {T T':Finset (ℕ × ℕ × ℕ)} (h:T ⊆ T'):supp (F:=F) T ≤ supp T' :=
 fun _ hf a b l hn => hf a b l (fun hm => hn (h hm))
noncomputable def comb3 (T:Finset (ℕ × ℕ × ℕ)) :
  (T → F) →ₗ[F] Polynomial (Polynomial (Polynomial F)) :=
 Fintype.linearCombination F (fun q:T => mono3 (F:=F) q.1.1 q.1.2.1 q.1.2.2)
noncomputable def extr3 (T:Finset (ℕ × ℕ × ℕ)) :
  Polynomial (Polynomial (Polynomial F)) →ₗ[F] (T → F) where
 toFun f q:=c3 f q.1.1 q.1.2.1 q.1.2.2
 map_add' f g:=by ext q; simp[c3_add]
 map_smul' c f:=by ext q; simp[c3_smul]
lemma c3_comb3 (T:Finset (ℕ × ℕ × ℕ)) (c:T → F) (a b l:ℕ) :
  c3 (comb3 T c) a b l=if h:(a,b,l)∈T then c ⟨(a,b,l),h⟩ else 0:=by
 rw[comb3,Fintype.linearCombination_apply,c3_sum]
 simp only[c3_smul,c3_mono3]
 split_ifs with h
 ·rw[Fintype.sum_eq_single ⟨(a,b,l),h⟩]
  ·simp
  ·intro q hq
   have:¬(q.1.1=a∧q.1.2.1=b∧q.1.2.2=l):=by
    rintro ⟨h1,h2,h3⟩
    apply hq
    ext<;>simp[h1,h2,h3]
   simp[this]
 ·refine Finset.sum_eq_zero fun q _ => ?_
  have:¬(q.1.1=a∧q.1.2.1=b∧q.1.2.2=l):=by
   rintro ⟨h1,h2,h3⟩
   apply h
   have:q.1=(a,b,l):=by ext<;>simp[h1,h2,h3]
   exact this ▸ q.2
  simp[this]
lemma comb3_mem_supp (T:Finset (ℕ × ℕ × ℕ)) (c:T → F):comb3 T c∈supp T:=by
 intro a b l h
 rw[c3_comb3,dif_neg h]
lemma comb3_extr3 {T:Finset (ℕ × ℕ × ℕ)} {f:Polynomial (Polynomial (Polynomial F))}
  (hf:f∈supp T):comb3 T (extr3 T f)=f:=by
 refine ext_c3 fun a b l => ?_
 rw[c3_comb3]
 split_ifs with h
 ·rfl
 ·exact (hf a b l h).symm
lemma extr3_comb3 (T:Finset (ℕ × ℕ × ℕ)) (c:T → F):extr3 T (comb3 T c)=c:=by
 ext q
 change c3 (comb3 T c) q.1.1 q.1.2.1 q.1.2.2=c q
 rw[c3_comb3,dif_pos q.2]
lemma comb3_injective (T:Finset (ℕ × ℕ × ℕ)):Function.Injective (comb3 (F:=F) T) :=
 Function.LeftInverse.injective (extr3_comb3 T)
lemma range_comb3 (T:Finset (ℕ × ℕ × ℕ)):LinearMap.range (comb3 (F:=F) T)=supp T:=by
 ext f
 constructor
 ·rintro ⟨c,rfl⟩
  exact comb3_mem_supp T c
 ·intro hf
  exact ⟨_,comb3_extr3 hf⟩
theorem finrank_supp (T:Finset (ℕ × ℕ × ℕ)):finrank F (supp (F:=F) T)=T.card:=by
 rw[← range_comb3,LinearMap.finrank_range_of_inj (comb3_injective T),
  Module.finrank_fintype_fun_eq_card,Fintype.card_coe]
instance (T:Finset (ℕ × ℕ × ℕ)):Module.Finite F (supp (F:=F) T):=by
 rw[← range_comb3]
 infer_instance
end Supp
end P64Found
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSystem
open Polynomial P64Found B6402ExceptionalFibres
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
theorem card_box (r w z:ℕ):(box r w z).card=(r+1)*((w+1)*(z+1)):=by
 simp[box]
abbrev Aux (K:Type*) (b:ℕ) (B:ℕ → Finset (ℕ×ℕ×ℕ)) :=
 (i:Fin b) → (B i.val → K)
variable {U:Type*} [AddCommGroup U] [Module K U]
noncomputable def divMap : (Fibre K)[X] →ₗ[K] (Fibre K)[X] where
 toFun p:=p.divX
 map_add' _ _:=divX_add
 map_smul' c p:=by apply Polynomial.ext; intro n; simp only[coeff_divX,Polynomial.coeff_smul,RingHom.id_apply]
noncomputable def constMap : Fibre K →ₗ[K] (Fibre K)[X] where
 toFun p:=C p
 map_add' _ _:=map_add _ _ _
 map_smul' c p:=by exact (Polynomial.smul_C c p).symm
noncomputable def constantTerm : (Fibre K)[X] →ₗ[K] Fibre K where
 toFun p:=p.coeff 0
 map_add' _ _:=coeff_add _ _ _
 map_smul' _ _:=Polynomial.coeff_smul _ _ _
noncomputable def layer (F:(Fibre K)[X]) (a:Fibre K)
  (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K) : ℕ → U →ₗ[K] (Fibre K)[X]
 | 0 => g
 | i+1 => divMap.comp
   (((LinearMap.mulLeft K (C a)).comp (layer F a g Q i)) -
    ((LinearMap.mulLeft K F).comp (constMap.comp (Q i))))
noncomputable def errorTerm (F:(Fibre K)[X]) (a L:Fibre K)
  (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K) (i : ℕ) : U →ₗ[K] Fibre K :=
 constantTerm.comp (layer F a g Q i)-(LinearMap.mulLeft K L).comp (Q i)
noncomputable def equations (F:(Fibre K)[X]) (a L:Fibre K)
  (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K)
  (b : ℕ) (rows : ℕ → Finset (ℕ×ℕ×ℕ)) : U →ₗ[K] ((i : Fin b) → rows i.val → K) :=
 LinearMap.pi fun i => (extr3 (rows i.val)).comp (errorTerm F a L g Q i.val)
theorem kernel_error (F:(Fibre K)[X]) (a L:Fibre K)
  (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K)
  (b:ℕ) (rows:ℕ → Finset (ℕ×ℕ×ℕ)) (u:U)
  (cover:∀ i< b,errorTerm F a L g Q i u∈supp (rows i))
  (zero:equations F a L g Q b rows u=0) (i:ℕ) (hi:i< b) :
  ((layer F a g Q i) u).coeff 0=L*(Q i u):=by
 have h:extr3 (rows i) (errorTerm F a L g Q i u)=0:=congrFun zero ⟨i,hi⟩
 have e:=comb3_extr3 (cover i hi)
 rw[h,map_zero] at e
 exact sub_eq_zero.mp e.symm
theorem kernel_remainder (F:(Fibre K)[X]) (a L:Fibre K)
  (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K)
  (b:ℕ) (rows:ℕ → Finset (ℕ×ℕ×ℕ)) (u:U)
  (cover:∀ i< b,errorTerm F a L g Q i u∈supp (rows i))
  (zero:equations F a L g Q b rows u=0) :
  remainderConditions F a L b (g u):=by
 have go (n i:ℕ) (bound:i+n≤ b):remainderConditions F a L n (layer F a g Q i u):=by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
   refine ⟨Q i u,kernel_error F a L g Q b rows u cover zero i (by omega),?_⟩
   exact ih (i+1) (by omega)
 exact go b 0 (by omega)
theorem zero_quotients (F:(Fibre K)[X]) (a L:Fibre K) (hn:L≠0)
  (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K)
  (b:ℕ) (rows:ℕ → Finset (ℕ×ℕ×ℕ)) (u:U)
  (cover:∀ i< b,errorTerm F a L g Q i u∈supp (rows i))
  (zero:equations F a L g Q b rows u=0) (hg:g u=0) :
  ∀ i< b,Q i u=0:=by
 have go (i:ℕ) (hi:i≤ b):layer F a g Q i u=0:=by
  induction i with
  | zero => exact hg
  | succ i ih =>
   have hprev:=ih (by omega)
   have hq:=kernel_error F a L g Q b rows u cover zero i (by omega)
   rw[hprev,coeff_zero] at hq
   have hq':=(mul_eq_zero.mp hq.symm).resolve_left hn
   change (C a*(layer F a g Q i u)-F*C (Q i u)).divX=0
   simp[hprev,hq']
 intro i hi
 have hq:=kernel_error F a L g Q b rows u cover zero i hi
 rw[go i hi.le,coeff_zero] at hq
 exact (mul_eq_zero.mp hq.symm).resolve_left hn
end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSystem
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSupport
open Polynomial P64Found B6402ExceptionalSystem
set_option maxHeartbeats 1200000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
structure Bounds (p:Fibre K) (r w z:ℕ):Prop where
 slope:WtLE 1 0 0 r p
 ordinate:WtLE 0 1 0 w p
 seed:WtLE 0 0 1 z p
theorem in_box (p:Fibre K) (r w z:ℕ):p∈supp (box r w z)↔Bounds p r w z:=by
 constructor
 ·intro h
  have limits (a b l:ℕ) (hn:c3 p a b l≠0):a≤ r∧b≤ w∧l≤ z:=by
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
  simpa [box] using (show a≤ r∧b≤ w∧l≤ z by simp at a1 a2 a3; exact ⟨a1,a2,a3⟩)
theorem Bounds.mul {p q:Fibre K} {r w z r' w' z':ℕ} (h:Bounds p r w z)
  (h':Bounds q r' w' z'):Bounds (p*q) (r+r') (w+w') (z+z') :=
 ⟨h.slope.mul h'.slope,h.ordinate.mul h'.ordinate,h.seed.mul h'.seed⟩
theorem Bounds.mono {p:Fibre K} {r w z r' w' z':ℕ} (h:Bounds p r w z)
  (hr:r≤ r') (hw:w≤ w') (hz:z≤ z'):Bounds p r' w' z' :=
 ⟨h.slope.mono hr,h.ordinate.mono hw,h.seed.mono hz⟩
theorem Bounds.sub {p q:Fibre K} {r w z:ℕ} (h:Bounds p r w z) (h':Bounds q r w z) :
  Bounds (p-q) r w z:=by
 apply (in_box _ _ _ _).mp
 intro a b l ho
 have hp:=(in_box _ _ _ _).mpr h a b l ho
 have hq:=(in_box _ _ _ _).mpr h' a b l ho
 change ((p.coeff b).coeff a).coeff l=0 at hp
 change ((q.coeff b).coeff a).coeff l=0 at hq
 simp only[c3,coeff_sub,hp,hq,sub_self]
variable {U:Type*} [AddCommGroup U] [Module K U]
theorem covered (F:(Fibre K)[X]) (a L:Fibre K)
  (g : U →ₗ[K] (Fibre K)[X]) (Q : ℕ → U →ₗ[K] Fibre K) (u : U)
  (mR J T H d b:ℕ) (hT:H≤ T) (hd:d≤ J)
  (hF:∀ j,Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG:∀ j,Bounds ((g u).coeff j) (mR+3*j) J T)
  (hQ:∀ i< b,Bounds (Q i u) (mR+3*i) (J+5*i-d) (T+i*H-H)) :
  ∀ i< b,errorTerm F a L g Q i u∈supp (testBox mR J T H i):=by
 have step (i:ℕ) (hi:i≤ b) (j:ℕ) :
   Bounds ((layer F a g Q i u).coeff j) (mR+3*(i+j)) (J+5*i) (T+i*H):=by
  induction i generalizing j with
  | zero => simpa [layer] using hG j
  | succ i ih =>
   have ha':=ha.mul (ih (by omega) (j+1))
   have hf':=(hF j).mul (hQ i (by omega))
   change Bounds (((C a*(layer F a g Q i u)-F*C (Q i u)).divX).coeff j) _ _ _
   rw[coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C]
   apply (ha'.mono (by omega) (by omega) (by rw[Nat.succ_mul]; omega)).sub
   apply hf'.mono (by omega) (by omega) (by rw[Nat.succ_mul]; omega)
 intro i hi
 apply (in_box _ _ _ _).mpr
 have one:=step i hi.le 0
 have two:=hL.mul (hQ i hi)
 change Bounds (((layer F a g Q i u).coeff 0)-L*(Q i u)) _ _ _
 apply (one.mono (by omega) le_rfl le_rfl).sub
 exact two.mono (by omega) (by omega) (by omega)
end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSupport
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace P64Found
open Polynomial
section Order
variable {K:Type*} [CommSemiring K]
def OrdAtLeast (k:ℕ) (f:Polynomial (Polynomial K)):Prop:=
 ∀ a b,a+b<k→(f.coeff b).coeff a=0
theorem ordAtLeast_mul {k l:ℕ} {f g:Polynomial (Polynomial K)} (hf:OrdAtLeast k f)
  (hg:OrdAtLeast l g):OrdAtLeast (k+l) (f*g):=by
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
end P64Found
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7
open Polynomial P64Found
variable {K:Type*} [CommRing K]
end P64C7
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7
open Polynomial P64Found Module
variable {K:Type*} [Field K]
section Quot
variable (s μ:ℕ) (S:Polynomial (Polynomial K))
end Quot
end P64C7
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C7Truncation
open Polynomial P64Found
variable {F:Type*} [Field F]
noncomputable local instance:CommRing (Polynomial F):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial F)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial (Polynomial F))):=AddMonoidAlgebra.commRing
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def U:Tri:=Polynomial.C (Polynomial.X:Polynomial (Polynomial F))
noncomputable def cut (T:Finset (ℕ × ℕ × ℕ)):Tri →ₗ[F] Tri:=
 (comb3 T).comp (extr3 T)
lemma c3_cut (T:Finset (ℕ × ℕ × ℕ)) (R:Tri) (a b l:ℕ):
  c3 (cut T R) a b l=if (a,b,l)∈T then c3 R a b l else 0:=by
 classical
 rw[cut,LinearMap.comp_apply,c3_comb3]
 split_ifs<;>rfl
lemma cut_mem (T:Finset (ℕ × ℕ × ℕ)) (R:Tri):cut T R∈supp T:=
 comb3_mem_supp T (extr3 T R)
lemma U_pow_dvd_iff (s:ℕ) (R:Tri):
  U^s∣R↔∀ a b,a<s→(R.coeff b).coeff a=0:=by
 rw[U,← Polynomial.C_pow,Polynomial.C_dvd_iff_dvd_coeff]
 constructor
 ·intro h a b ha
  exact Polynomial.X_pow_dvd_iff.mp (h b) a ha
 ·intro h b
  exact Polynomial.X_pow_dvd_iff.mpr (fun a ha=> h a b ha)
lemma eq_zero_of_U_pow_dvd (s:ℕ) (T:Finset (ℕ × ℕ × ℕ)) (R:Tri)
  (hT: ∀ p∈T,p.1<s) (hR:R∈supp T) (hd:U^s∣R):R=0:=by
 ext b a l
 by_cases ha:a<s
 ·have hz:=(U_pow_dvd_iff s R).mp hd a b ha
  simp[hz]
 ·exact hR a b l (fun hp=> ha (hT _ hp))
lemma U_pow_dvd_sub_cut (s:ℕ) (T:Finset (ℕ × ℕ × ℕ)) (R:Tri)
  (hcover: ∀ a b l,a<s→c3 R a b l≠0→(a,b,l)∈T):
  U^s∣R-cut T R:=by
 classical
 apply (U_pow_dvd_iff s _).mpr
 intro a b ha
 ext l
 change c3 (R-cut T R) a b l=0
 have hc:c3 (R-cut T R) a b l=c3 R a b l-c3 (cut T R) a b l:=by
  simp[c3]
 rw[hc,c3_cut]
 by_cases hp:(a,b,l)∈T
 ·simp[hp]
 ·have hz:c3 R a b l=0:=by
   by_contra hn
   exact hp (hcover a b l ha hn)
  simp[hp,hz]
lemma prime_U:Prime (U:Tri):=
 Polynomial.prime_C_iff.mpr Polynomial.prime_X
lemma not_U_dvd (S:Tri)
  (hS:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0): ¬ U∣S:=by
 intro hd
 apply hS
 refine Polynomial.ext_iff.2 fun b=> ?_
 have hb:=(Polynomial.C_dvd_iff_dvd_coeff _ S).mp hd b
 have hz:=Polynomial.X_dvd_iff.mp hb
 simpa using hz
noncomputable def multipleMap (S:Tri) (BT MT:Finset (ℕ × ℕ × ℕ)):
  supp (F:=F) MT →ₗ[F] supp (F:=F) BT:=
 LinearMap.codRestrict (supp BT)
  ((cut BT).comp ((LinearMap.mulLeft F S).comp (supp MT).subtype))
  (fun G=> cut_mem BT (S*G.1))
lemma multipleMap_val (S:Tri) (BT MT:Finset (ℕ × ℕ × ℕ)) (G:supp (F:=F) MT):
  (multipleMap S BT MT G).1=cut BT (S*G.1):=rfl
theorem multipleMap_injective (S:Tri) (s:ℕ) (BT MT:Finset (ℕ × ℕ × ℕ))
  (hS:S.map (Polynomial.constantCoeff (R:=Polynomial F))≠0)
  (hMT: ∀ p∈MT,p.1<s)
  (hcover: ∀ G∈supp (F:=F) MT,∀ a b l,
   a<s→c3 (S*G) a b l≠0→(a,b,l)∈BT):
  Function.Injective (multipleMap S BT MT):=by
 apply (injective_iff_map_eq_zero (multipleMap S BT MT)).mpr
 intro G hG
 apply Subtype.ext
 have hc:cut BT (S*G.1)=0:=congrArg Subtype.val hG
 have hd:=U_pow_dvd_sub_cut s BT (S*G.1) (hcover G.1 G.2)
 rw[hc,sub_zero] at hd
 have hdiv:U^s∣G.1:=prime_U.pow_dvd_of_dvd_mul_left s (not_U_dvd S hS) hd
 exact eq_zero_of_U_pow_dvd s MT G.1 hMT G.2 hdiv
noncomputable def residualIdeal (s:ℕ) (S:Tri):Ideal Tri:=
 Ideal.span {U^s,S}
lemma residual_U_mem (s:ℕ) (S:Tri):U^s∈residualIdeal s S:=
 Ideal.subset_span (by simp)
lemma residual_S_mem (s:ℕ) (S:Tri):S∈residualIdeal s S:=
 Ideal.subset_span (by simp)
theorem multipleMap_mem (S:Tri) (s:ℕ) (BT MT:Finset (ℕ × ℕ × ℕ))
  (hcover: ∀ G∈supp (F:=F) MT,∀ a b l,
   a<s→c3 (S*G) a b l≠0→(a,b,l)∈BT) (G:supp (F:=F) MT):
  (multipleMap S BT MT G).1∈residualIdeal s S:=by
 have hs:S*G.1∈residualIdeal s S:=Ideal.mul_mem_right _ _ (residual_S_mem s S)
 obtain ⟨Q,hQ⟩:=U_pow_dvd_sub_cut s BT (S*G.1) (hcover G.1 G.2)
 have hd:S*G.1-cut BT (S*G.1)∈residualIdeal s S:=by
  rw[hQ]
  exact Ideal.mul_mem_right _ _ (residual_U_mem s S)
 have h:=sub_mem hs hd
 simpa only [multipleMap_val,sub_sub_cancel] using h
end P64C7Truncation
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Flow
open PowerSeries
structure Grading (B:Type*) [CommRing B] where
 mem:ℤ→B→Prop
 zero_mem: ∀ n,mem n 0
 add_mem: ∀ {n:ℤ} {x y:B},mem n x→mem n y→mem n (x+y)
 neg_mem: ∀ {n:ℤ} {x:B},mem n x→mem n (-x)
 mul_mem: ∀ {n m:ℤ} {x y:B},mem n x→mem m y→mem (n+m) (x*y)
 one_mem:mem 0 1
variable {B:Type*} [CommRing B]
namespace Grading
variable (G:Grading B)
lemma congr_mem {n m:ℤ} {x:B} (h:n=m) (hx:G.mem n x):G.mem m x:=h ▸ hx
lemma sum_mem {ι:Type*} (s:Finset ι) {n:ℤ} (f:ι→B) (h: ∀ i∈s,G.mem n (f i)):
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
def degGrading (K:Type*) [Field K]:Grading (Polynomial K) where
 mem n p:=p=0∨(p.natDegree:ℤ)≤n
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
def Prof (G:Grading B) (α β:ℤ) (g:B⟦X⟧):Prop:= ∀ k:ℕ,G.mem (α+β*k) (coeff k g)
namespace Prof
variable {G:Grading B} {α α' β:ℤ} {g g':B⟦X⟧}
lemma congr (h:α=α') (hg:Prof G α β g):Prof G α' β g:=h ▸ hg
lemma zero:Prof G α β 0:=fun k=> by simpa using G.zero_mem _
lemma neg (hg:Prof G α β g):Prof G α β (-g):=fun k=> by
 simpa using G.neg_mem (hg k)
lemma sum {ι:Type*} (s:Finset ι) (f:ι→B⟦X⟧) (h: ∀ i∈s,Prof G α β (f i)):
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
lemma C_mem {c:B} {γ:ℤ} (hc:G.mem γ c):Prof G γ β (C c):=fun k=> by
 rw[coeff_C]
 split_ifs with hk
 ·subst hk;simpa using hc
 ·exact G.zero_mem _
lemma X_mem:Prof G (-β) β (X:B⟦X⟧):=fun k=> by
 rw[coeff_X]
 split_ifs with hk
 ·subst hk;simpa using G.one_mem
 ·exact G.zero_mem _
end Prof
noncomputable def Ev (x y:B⟦X⟧):Polynomial (Polynomial B) →+* B⟦X⟧ :=
 Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C y) x
lemma Ev_apply (x y:B⟦X⟧) (g:Polynomial (Polynomial B)):
  Ev x y g=g.eval₂ (Polynomial.eval₂RingHom C y) x:=rfl
lemma Ev_eq_sum (x y:B⟦X⟧) (g:Polynomial (Polynomial B)) (N:ℕ) (hN:g.natDegree<N):
  Ev x y g = ∑ a∈Finset.range N, ∑ b∈Finset.range ((g.coeff a).natDegree+1),
   C ((g.coeff a).coeff b)*y^b*x^a:=by
 rw[Ev_apply,Polynomial.eval₂_eq_sum_range' _ hN]
 refine Finset.sum_congr rfl fun a _=> ?_
 rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range,Finset.sum_mul]
lemma Ev_monomial (x y:B⟦X⟧) (a b:ℕ) (c:B):
  Ev x y (Polynomial.monomial a (Polynomial.monomial b c))=C c*y^b*x^a:=by
 simp[Ev_apply,Polynomial.eval₂_monomial]
theorem prof_Ev {G:Grading B} {αx αy β γ:ℤ} {x y:B⟦X⟧} (hx:Prof G αx β x)
  (hy:Prof G αy β y) (g:Polynomial (Polynomial B))
  (hg: ∀ a b:ℕ,G.mem (γ-a*αx-b*αy) ((g.coeff a).coeff b)):
  Prof G γ β (Ev x y g):=by
 rw[Ev_eq_sum x y g (g.natDegree+1) (Nat.lt_succ_self _)]
 refine Prof.sum _ _ fun a _=> Prof.sum _ _ fun b _=> ?_
 exact (((Prof.C_mem (hg a b)).mul (hy.pow b)).mul (hx.pow a)).congr (by ring)
lemma constantCoeff_Ev (x y:B⟦X⟧) (g:Polynomial (Polynomial B)) (hx:constantCoeff x=0)
  (hy:constantCoeff y=0):constantCoeff (Ev x y g)=(g.coeff 0).coeff 0:=by
 rw[Ev_eq_sum x y g (g.natDegree+1) (Nat.lt_succ_self _),map_sum]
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
lemma constantCoeff_eval₂_C (q:Polynomial B) (y:B⟦X⟧) (hy:constantCoeff y=0):
  constantCoeff (q.eval₂ C y)=q.coeff 0:=by
 rw[Polynomial.eval₂_eq_sum_range,map_sum,Finset.sum_eq_single 0]
 ·simp
 ·intro b _ hb
  simp[map_mul,map_pow,hy,zero_pow hb]
 ·intro h;simp at h
noncomputable def redCoeff (f:Polynomial (Polynomial B)) (s:B) (a b:ℕ):B:=
 if 2≤a+2*b then (f.coeff a).coeff b*s^(a+2*b-2) else 0
noncomputable def red (f:Polynomial (Polynomial B)) (s:B):Polynomial (Polynomial B):=
 ∑ a∈Finset.range (f.natDegree+2), ∑ b∈Finset.range ((f.coeff a).natDegree+1),
  Polynomial.monomial a (Polynomial.monomial b (redCoeff f s a b))
lemma coeff_red (f:Polynomial (Polynomial B)) (s:B) (a b:ℕ):
  ((red f s).coeff a).coeff b=redCoeff f s a b:=by
 classical
 simp only[red,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
 simp only[apply_ite (fun p:Polynomial B=> p.coeff b),Polynomial.coeff_monomial,Finsupp.single_apply,
  Polynomial.coeff_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
  Finset.mem_range]
 split_ifs with ha hb
 ·rfl
 ·have:(f.coeff a).coeff b=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp[redCoeff,this]
 ·have:f.coeff a=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp[redCoeff,this]
lemma red_coeff_zero_zero (f:Polynomial (Polynomial B)) (s:B):
  ((red f s).coeff 0).coeff 0=0:=by
 simp[coeff_red,redCoeff]
lemma red_coeff_one_zero (f:Polynomial (Polynomial B)) (s:B):
  ((red f s).coeff 1).coeff 0=0:=by
 simp[coeff_red,redCoeff]
theorem red_spec (f:Polynomial (Polynomial B)) (s:B) (h00:(f.coeff 0).coeff 0=0)
  (h10:(f.coeff 1).coeff 0=s) (x y:B⟦X⟧):
  Ev (C s*x) (C (s^2)*y) f=C (s^2)*(x+Ev x y (red f s)):=by
 classical
 rw[Ev_eq_sum _ _ f (f.natDegree+2) (by omega)]
 have hred:Ev x y (red f s) = ∑ a∈Finset.range (f.natDegree+2),
   ∑ b∈Finset.range ((f.coeff a).natDegree+1),C (redCoeff f s a b)*y^b*x^a:=by
  simp only[red,map_sum,Ev_monomial]
 rw[hred]
 have hterm: ∀ a b,C ((f.coeff a).coeff b)*(C (s^2)*y)^b*(C s*x)^a =
   C (s^2)*(C (redCoeff f s a b)*y^b*x^a) +
    (if a=1∧b=0 then C (s^2)*x else 0):=by
  intro a b
  by_cases h2:2≤a+2*b
  ·have hne: ¬ (a=1∧b=0):=by omega
   rw[if_neg hne,add_zero,redCoeff,if_pos h2,mul_pow,mul_pow,← map_pow,← map_pow,
    ← pow_mul]
   have:s^(2*b)*s^a=s^2*s^(a+2*b-2):=by
    rw[← pow_add,← pow_add];congr 1;omega
   calc
    C ((f.coeff a).coeff b)*(C (s^(2*b))*y^b)*(C (s^a)*x^a)
     = C ((f.coeff a).coeff b*(s^(2*b)*s^a))*y^b*x^a:=by
      simp only[map_mul];ring
    _=_:=by rw[this];simp only[map_mul];ring
  ·rw[redCoeff,if_neg h2]
   rcases (by omega:(a=0∧b=0)∨(a=1∧b=0)) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·simp[h00]
   ·simp only[h10,pow_two,map_mul,map_zero,mul_zero,zero_add,true_and,if_true,
     pow_zero,pow_one,mul_one]
    ring
 simp_rw[hterm,Finset.sum_add_distrib,← Finset.mul_sum]
 rw[mul_add,add_comm]
 congr 1
 rw[Finset.sum_eq_single 1]
 ·simp
 ·intro a _ ha
  exact Finset.sum_eq_zero fun b _=> by simp[ha]
 ·intro h;simp at h
theorem contract (g:Polynomial (Polynomial B)) (hg:((g.coeff 1).coeff 0)=0) (y:B⟦X⟧)
  (hy:constantCoeff y=0) {k:ℕ} (hk:1≤k) {x x':B⟦X⟧} (hx':constantCoeff x'=0)
  (hxx:(X:B⟦X⟧)^k∣x-x'):(X:B⟦X⟧)^(k+1)∣Ev x y g-Ev x' y g:=by
 set Gp:Polynomial B⟦X⟧ :=g.map (Polynomial.eval₂RingHom C y) with hGp
 have hev: ∀ u,Ev u y g=Gp.eval u:=fun u=> by
  rw[Ev_apply,hGp,Polynomial.eval_map]
 obtain ⟨c,hc⟩:=Polynomial.binomExpansion Gp x' (x-x')
 rw[hev,hev,show x=x'+(x-x') by ring,hc]
 have hd:(X:B⟦X⟧)∣Gp.derivative.eval x':=by
  rw[X_dvd_iff]
  have h1:constantCoeff (Gp.derivative.eval x') =
    (Gp.derivative.map constantCoeff).eval (constantCoeff x'):=by
   rw[Polynomial.eval_map,Polynomial.eval₂_hom]
  rw[h1,hx',← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map,
   Polynomial.coeff_derivative]
  simp only[hGp,Polynomial.coeff_map,Polynomial.coe_eval₂RingHom]
  rw[map_mul,constantCoeff_eval₂_C _ _ hy,hg,zero_mul]
 obtain ⟨d,hd⟩:=hd
 obtain ⟨e,he⟩:=hxx
 refine ⟨d*e+c*e^2*X^(k-1), ?_⟩
 rw[hd,he]
 have:(X:B⟦X⟧)^(2*k)=X^(k+1)*X^(k-1):=by
  rw[← pow_add];congr 1;omega
 calc
  Gp.eval x'+X*d*(X^k*e)+c*(X^k*e)^2-Gp.eval x'
   = X^(k+1)*(d*e)+c*e^2*X^(2*k):=by ring
  _=_:=by rw[this];ring
noncomputable def iter (g:Polynomial (Polynomial B)):ℕ→B⟦X⟧
 | 0=> 0
 | m+1=> -Ev (iter g m) X g
variable (g:Polynomial (Polynomial B)) (h00:(g.coeff 0).coeff 0=0)
 (h10:(g.coeff 1).coeff 0=0)
include h00
lemma constantCoeff_iter (m:ℕ):constantCoeff (iter g m)=0:=by
 cases m with
 | zero=> simp[iter]
 | succ m=>
   rw[iter,map_neg,constantCoeff_Ev (iter g m) X g (constantCoeff_iter m) (by simp),h00,neg_zero]
include h10
lemma iter_succ_sub (m:ℕ):(X:B⟦X⟧)^(m+1)∣iter g (m+1)-iter g m:=by
 induction m with
 | zero=>
   rw[zero_add,pow_one,X_dvd_iff,iter,iter,sub_zero,map_neg,
    constantCoeff_Ev (iter g 0) X g (by simp[iter]) (by simp),h00,neg_zero]
 | succ m ih=>
   have:=contract g h10 X (by simp) (by omega) (constantCoeff_iter g h00 m) ih
   rw[show iter g (m+1+1)-iter g (m+1) =
    -(Ev (iter g (m+1)) X g-Ev (iter g m) X g) by simp only[iter];ring]
   exact (dvd_neg).mpr this
lemma iter_residual (m:ℕ):(X:B⟦X⟧)^(m+1)∣iter g m+Ev (iter g m) X g:=by
 have:=iter_succ_sub g h00 h10 m
 rw[show iter g m+Ev (iter g m) X g = -(iter g (m+1)-iter g m) by simp only[iter];ring]
 exact (dvd_neg).mpr this
omit h00 in
theorem eq_mod_of_residual (m:ℕ) {x x':B⟦X⟧} (hx:constantCoeff x=0)
  (hx':constantCoeff x'=0) (hr:(X:B⟦X⟧)^(m+1)∣x+Ev x X g)
  (hr':(X:B⟦X⟧)^(m+1)∣x'+Ev x' X g):(X:B⟦X⟧)^(m+1)∣x-x':=by
 have key: ∀ k,1≤k→k≤m+1→(X:B⟦X⟧)^k∣x-x':=by
  intro k hk1 hkm
  induction k with
  | zero=> omega
  | succ k ih=>
    rcases Nat.eq_zero_or_pos k with rfl | hk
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
   refine (prof_Ev ih Prof.X_mem g fun a b=> ?_).neg
   exact G.congr_mem (by ring) (hg a b)
end P64C6Flow
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Theta
open PowerSeries P64C6Flow
variable {B:Type*} [CommRing B]
noncomputable def flow (f:Polynomial (Polynomial B)) (s:B) (m:ℕ):B⟦X⟧ :=
 C s*iter (red f s) m
noncomputable def parameter (s:B):B⟦X⟧ :=C (s^2)*X
noncomputable def jet (f:Polynomial (Polynomial B)) (s:B) (m:ℕ):
  Polynomial (Polynomial B) →+* B⟦X⟧ :=Ev (flow f s m) (parameter s)
lemma constantCoeff_flow (f:Polynomial (Polynomial B)) (s:B) (m:ℕ):
  constantCoeff (flow f s m)=0:=by
 simp[flow,constantCoeff_iter _ (red_coeff_zero_zero f s)]
lemma constantCoeff_parameter (s:B):constantCoeff (parameter s)=0:=by
 simp[parameter]
lemma constantCoeff_jet (f H:Polynomial (Polynomial B)) (s:B) (m:ℕ):
  constantCoeff (jet f s m H)=(H.coeff 0).coeff 0:=
 constantCoeff_Ev _ _ H (constantCoeff_flow f s m) (constantCoeff_parameter s)
theorem X_pow_dvd_jet_self (f:Polynomial (Polynomial B)) (s:B) (m:ℕ)
  (h00:(f.coeff 0).coeff 0=0) (h10:(f.coeff 1).coeff 0=s):
  (X:B⟦X⟧)^(m+1)∣jet f s m f:=by
 change X^(m+1)∣Ev (C s*iter (red f s) m) (C (s^2)*X) f
 rw[red_spec f s h00 h10]
 exact dvd_mul_of_dvd_right
  (iter_residual _ (red_coeff_zero_zero f s) (red_coeff_one_zero f s) m) _
lemma red_profile {G:Grading B} {u v:ℤ} {f:Polynomial (Polynomial B)} {s:B}
  (hs:G.mem v s)
  (hf: ∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b)) (a b:ℕ):
  G.mem ((u-v)-a*(u-v)+b*(2*v)) (((red f s).coeff a).coeff b):=by
 rw[coeff_red,redCoeff]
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
 exact ((Prof.C_mem hs).mul (prof_iter (red f s) (red_profile hs hf) m)).congr (by ring)
lemma prof_parameter {G:Grading B} {v:ℤ} {s:B} (hs:G.mem v s):
  Prof G 0 (2*v) (parameter s):=by
 exact ((Prof.C_mem (G.pow_mem hs 2)).mul Prof.X_mem).congr (by ring)
theorem prof_jet {G:Grading B} {u v W:ℤ} {f H:Polynomial (Polynomial B)} {s:B}
  (hs:G.mem v s)
  (hf: ∀ a b:ℕ,G.mem (u+v-a*u) ((f.coeff a).coeff b))
  (hH: ∀ a b:ℕ,G.mem (W-a*u) ((H.coeff a).coeff b)) (m:ℕ):
  Prof G W (2*v) (jet f s m H):=by
 refine prof_Ev (prof_flow hs hf m) (prof_parameter hs) H fun a b=> ?_
 simpa using hH a b
end P64C6Theta
end ProximityPrize.SubmissionBinaryLower
end
end
namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Flow.Grading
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
lemma poly_C {G:Grading B} {w n:ℤ} {c:B} (hc:G.mem n c):
  (G.poly w).mem n (Polynomial.C c):=by
 intro a
 rw[Polynomial.coeff_C]
 split_ifs with ha
 ·subst a;simpa using hc
 ·exact G.zero_mem _
lemma poly_X (G:Grading B) (w:ℤ):(G.poly w).mem w Polynomial.X:=by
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
 exact eval₂_mem (G.poly w) Polynomial.C p hq (fun a=> poly_C (hp a))
lemma taylor_mem {G:Grading B} {w n:ℤ} {p:Polynomial B} {c:B}
  (hp:(G.poly w).mem n p) (hc:G.mem w c):
  (G.poly w).mem n (Polynomial.taylor c p):=
 comp_mem hp ((G.poly w).add_mem (poly_X G w) (poly_C hc))
lemma map_mem {A:Type*} [CommRing A] {G:Grading A} {H:Grading B}
  (f:A →+* B) (hf: ∀ n x,G.mem n x→H.mem n (f x)) {w n:ℤ}
  {p:Polynomial A} (hp:(G.poly w).mem n p):
  (H.poly w).mem n (p.map f):=by
 intro a
 rw[Polynomial.coeff_map]
 exact hf _ _ (hp a)
end P64C6Flow.Grading
namespace P64C6Res
open Polynomial
section Scaling
variable {B:Type*} [CommRing B]
lemma coeff_eval_scaled (p:B[X]) (a:B) (k:ℕ):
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
lemma eval_shift_scaled (p:B[X]) (z a:B):
  (taylor z p).eval₂ PowerSeries.C (PowerSeries.C a*PowerSeries.X) =
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X):=by
 rw[taylor_apply,eval₂_comp]
 congr 1
 simp[add_comm]
variable [IsDomain B]
theorem pow_sub_dvd_of_scaled (p:B[X]) (z a:B) (ha:a≠0) (r:ℕ)
  (hv:(PowerSeries.X:PowerSeries B)^r ∣
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X)):
  (Polynomial.X-C z)^r∣p:=by
 have ht:Polynomial.X^r∣taylor z p:=by
  rw[Polynomial.X_pow_dvd_iff]
  intro k hk
  have hc:=PowerSeries.X_pow_dvd_iff.mp hv k hk
  rw[← eval_shift_scaled,coeff_eval_scaled] at hc
  exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ ha)
 obtain ⟨q,hq⟩:=ht
 refine ⟨taylor (-z) q, ?_⟩
 have heq:=congrArg (taylor (-z)) hq
 simpa [taylor_taylor,taylor_X,sub_eq_add_neg] using heq
end Scaling
section Resultant
variable {B:Type*} [CommRing B] [IsDomain B]
noncomputable def curveEval (y:PowerSeries B) (z a:B):
  Polynomial (Polynomial B) →+* PowerSeries B:=
 P64C6Flow.Ev y (PowerSeries.C z+PowerSeries.C a*PowerSeries.X)
omit [IsDomain B] in
lemma curveEval_C (p:B[X]) (y:PowerSeries B) (z a:B):
  curveEval y z a (C p) =
   p.eval₂ PowerSeries.C (PowerSeries.C z+PowerSeries.C a*PowerSeries.X):=by
 simp[curveEval,P64C6Flow.Ev,coe_eval₂RingHom]
theorem pow_sub_dvd_resultant (R H:Polynomial (Polynomial B))
  (m n:ℕ) (hR:R.natDegree≤m) (hH:H.natDegree≤n) (hmn:m≠0∨n≠0)
  (y:PowerSeries B) (z a:B) (ha:a≠0) (r:ℕ)
  (hRv:(PowerSeries.X:PowerSeries B)^r∣curveEval y z a R)
  (hHv:(PowerSeries.X:PowerSeries B)^r∣curveEval y z a H):
  (Polynomial.X-C z)^r∣Polynomial.resultant R H m n:=by
 obtain ⟨p,q,_,_,hpq⟩:=exists_mul_add_mul_eq_C_resultant R H hR hH hmn
 apply pow_sub_dvd_of_scaled _ z a ha r
 rw[← curveEval_C _ y z a,← hpq,map_add,map_mul,map_mul]
 exact dvd_add (dvd_mul_of_dvd_left hRv _) (dvd_mul_of_dvd_left hHv _)
variable [UniqueFactorizationMonoid B]
lemma resultant_ne_zero_of_irreducible (R H:Polynomial (Polynomial B))
  (hirr:Irreducible R) (hpos:0<R.natDegree) (hndvd: ¬ R∣H):
  Polynomial.resultant R H R.natDegree H.natDegree≠0:=by
 let A:=Polynomial B
 let K:=FractionRing A
 have hinj:Function.Injective (algebraMap A K):=IsFractionRing.injective A K
 have hprim:R.IsPrimitive:=hirr.isPrimitive (by omega)
 have hirrK:Irreducible (R.map (algebraMap A K)):=
  hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
 have hnotK: ¬ R.map (algebraMap A K)∣H.map (algebraMap A K):=
  fun h=> hndvd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
 have hcop:IsCoprime (R.map (algebraMap A K)) (H.map (algebraMap A K)):=by
  by_contra hn
  exact hnotK (hirrK.dvd_iff_not_isCoprime.mpr hn)
 have hne:=Polynomial.resultant_ne_zero _ _ hcop
 intro hz
 have hm:=Polynomial.resultant_map_map R H R.natDegree H.natDegree (algebraMap A K)
 rw[hz,map_zero] at hm
 apply hne
 rwa [Polynomial.natDegree_map_eq_of_injective hinj,
  Polynomial.natDegree_map_eq_of_injective hinj]
theorem sum_orders_le {ι:Type*} (R H:Polynomial (Polynomial B))
  (hirr:Irreducible R) (hpos:0<R.natDegree) (hndvd: ¬ R∣H)
  (dR dH:ℕ) (hRdeg: ∀ j,(R.coeff j).natDegree≤dR)
  (hHdeg: ∀ j,(H.coeff j).natDegree≤dH)
  (zs:ι ↪ B) (S:Finset ι) (r:ι→ℕ) (y:ι→PowerSeries B) (a:ι→B)
  (ha: ∀ i∈S,a i≠0)
  (hRv: ∀ i∈S,(PowerSeries.X:PowerSeries B)^r i∣curveEval (y i) (zs i) (a i) R)
  (hHv: ∀ i∈S,(PowerSeries.X:PowerSeries B)^r i∣curveEval (y i) (zs i) (a i) H):
  ∑ i∈S,r i≤H.natDegree*dR+R.natDegree*dH:=by
 classical
 let res:=Polynomial.resultant R H R.natDegree H.natDegree
 have hres:res≠0:=resultant_ne_zero_of_irreducible R H hirr hpos hndvd
 let K:=FractionRing B
 let f:B →+* K:=algebraMap B K
 have hf:Function.Injective f:=IsFractionRing.injective B K
 let pts:ι ↪ K:=zs.trans ⟨f,hf⟩
 have hne:res.map f≠0:=(Polynomial.map_ne_zero_iff hf).mpr hres
 have horders: ∀ i∈S,r i≤(res.map f).rootMultiplicity (pts i):=by
  intro i hi
  rw[Polynomial.le_rootMultiplicity_iff hne]
  have hd:=pow_sub_dvd_resultant R H R.natDegree H.natDegree le_rfl le_rfl
   (Or.inl (by omega)) (y i) (zs i) (a i) (ha i hi) (r i) (hRv i hi) (hHv i hi)
  simpa [res,pts] using Polynomial.map_dvd f hd
 calc
  ∑ i∈S,r i ≤ ∑ i∈S,(res.map f).rootMultiplicity (pts i):=
    Finset.sum_le_sum horders
  _≤(res.map f).natDegree:=P64Cofactor.sum_rootMultiplicity_le_natDegree _ pts S
  _=res.natDegree:=Polynomial.natDegree_map_eq_of_injective hf res
  _≤H.natDegree*dR+R.natDegree*dH:=
   Polynomial.natDegree_resultant_le_of_coeff_natDegree_le R H _ _ dR dH hRdeg hHdeg
