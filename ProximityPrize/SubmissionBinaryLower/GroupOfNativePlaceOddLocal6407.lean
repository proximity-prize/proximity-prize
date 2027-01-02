import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Order.Ring.Int
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
open scoped BigOperators
variable {F:Type*} [Field F]
noncomputable section
abbrev ratModel:FractionRing F[X] ≃ₐ[F[X]] RatFunc F:=
 FractionRing.algEquiv F[X] (RatFunc F)
private lemma u8N {v:FractionRing F[X]} (a:v≠0):ratModel v≠0:=
 (_root_.map_ne_zero ratModel).mpr a
private lemma fTy (x:F):(1:F[X]).rootMultiplicity x=0:=by
 rw[← C_1,rootMultiplicity_C]
def ord (x:F) (v:FractionRing F[X]):ℤ:=
 ((ratModel v).num.rootMultiplicity x:ℤ)-(ratModel v).denom.rootMultiplicity x
lemma egy {x:F} {v:FractionRing F[X]} {p q:F[X]}
  (b:p≠0) (a:q≠0)
  (c:v=algebraMap F[X] _ p/algebraMap F[X] _ q):
  ord x v=(p.rootMultiplicity x:ℤ)-q.rootMultiplicity x:=by
 let R:=ratModel v
 have e:R=algebraMap F[X] _ p/algebraMap F[X] _ q:=by
  rw[show R=ratModel v from rfl,c,map_div₀]
  simp
 have d:R≠0:=by
  rw[e]
  exact div_ne_zero (RatFunc.algebraMap_ne_zero b) (RatFunc.algebraMap_ne_zero a)
 have h:=congrArg (Polynomial.rootMultiplicity x)
  ((RatFunc.num_mul_eq_mul_denom_iff a).mpr e)
 rw[rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero d) a),
  rootMultiplicity_mul (mul_ne_zero b R.denom_ne_zero)] at h
 change (R.num.rootMultiplicity x:ℤ)-R.denom.rootMultiplicity x=_
 omega
lemma uo4 (x:F) {p q:F[X]} (a:p≠0) (b:q≠0):
  ord x (algebraMap F[X] _ p/algebraMap F[X] _ q) =
   (p.rootMultiplicity x:ℤ)-q.rootMultiplicity x:=
 egy a b rfl
@[simp] theorem ord_algebraMap (x:F) (p:F[X]):
  ord x (algebraMap F[X] _ p)=p.rootMultiplicity x:=by
 unfold ord
 rw[AlgEquiv.commutes,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,fTy]
 simp
@[simp] theorem ord_one (x:F):ord x (1:FractionRing F[X])=0:=by
 rw[← map_one (algebraMap F[X] (FractionRing F[X])),ord_algebraMap]
 rw[fTy,Nat.cast_zero]
lemma sC (x:F) {v w:FractionRing F[X]} (c:v≠0) (d:w≠0):
  ord x (v*w)=ord x v+ord x w:=by
 let V:=ratModel v
 let W:=ratModel w
 have f:=RatFunc.num_ne_zero (u8N c)
 have g:=RatFunc.num_ne_zero (u8N d)
 have b:=RatFunc.num_ne_zero (u8N (mul_ne_zero c d))
 have e:=congrArg (Polynomial.rootMultiplicity x) (RatFunc.num_denom_mul V W)
 have a:ratModel (v*w)=V*W:=map_mul ratModel v w
 rw[a] at b
 rw[rootMultiplicity_mul (mul_ne_zero b (mul_ne_zero V.denom_ne_zero W.denom_ne_zero)),
  rootMultiplicity_mul (mul_ne_zero V.denom_ne_zero W.denom_ne_zero),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero f g) (V*W).denom_ne_zero),
  rootMultiplicity_mul (mul_ne_zero f g)] at e
 unfold ord
 rw[a]
 change ((V*W).num.rootMultiplicity x:ℤ)-(V*W).denom.rootMultiplicity x =
  ((V.num.rootMultiplicity x:ℤ)-V.denom.rootMultiplicity x) +
  ((W.num.rootMultiplicity x:ℤ)-W.denom.rootMultiplicity x)
 dsimp only[V,W] at e ⊢
 omega
lemma tI (x:F) {v:FractionRing F[X]} (a:v≠0) (n:ℕ):
  ord x (v^n)=n*ord x v:=by
 induction n with
 | zero=> simp
 | succ n ih=>
   rw[pow_succ,sC x (pow_ne_zero n a) a,ih,Nat.cast_succ,add_mul,one_mul]
lemma Xq (x:F) {v w:FractionRing F[X]} (b:v≠0) (a:w≠0):
  ord x (v/w)=ord x v-ord x w:=by
 have e:=sC x (div_ne_zero b a) a
 rw[div_mul_cancel₀ v a] at e
 omega
lemma ulG (x:F) {v w:FractionRing F[X]}
  (g:v≠0) (j:w≠0) (f:v+w≠0):
  min (ord x v) (ord x w)≤ord x (v+w):=by
 let V:=ratModel v
 let W:=ratModel w
 have k:=RatFunc.num_ne_zero (u8N g)
 have l:=RatFunc.num_ne_zero (u8N j)
 have b:ratModel (v+w)=V+W:=map_add ratModel v w
 have a:V+W≠0:=b ▸ u8N f
 let p:=V.num*W.denom
 let q:=V.denom*W.num
 have c:p≠0:=mul_ne_zero k W.denom_ne_zero
 have d:q≠0:=mul_ne_zero V.denom_ne_zero l
 have h:=rootMultiplicity_add x (RatFunc.num_mul_denom_add_denom_mul_num_ne_zero a)
 have e:=congrArg (Polynomial.rootMultiplicity x) (RatFunc.num_denom_add V W)
 rw[rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero a)
   (mul_ne_zero V.denom_ne_zero W.denom_ne_zero)),
  rootMultiplicity_mul (mul_ne_zero V.denom_ne_zero W.denom_ne_zero),
  rootMultiplicity_mul (mul_ne_zero (RatFunc.num_mul_denom_add_denom_mul_num_ne_zero a)
   (V+W).denom_ne_zero)] at e
 rw[rootMultiplicity_mul c,rootMultiplicity_mul d] at h
 unfold ord
 rw[b]
 change min ((V.num.rootMultiplicity x:ℤ)-V.denom.rootMultiplicity x)
  ((W.num.rootMultiplicity x:ℤ)-W.denom.rootMultiplicity x) ≤
  ((V+W).num.rootMultiplicity x:ℤ)-(V+W).denom.rootMultiplicity x
 omega
lemma cdO (x:F) {v:FractionRing F[X]} (f:v≠0):
  ord x (-v)=ord x v:=by
 obtain⟨p,q,d,a⟩:=IsFractionRing.div_surjective F[X] v
 have b:p≠0:=fun z=> f (by rw[← a,z,map_zero,zero_div])
 have c:=nonZeroDivisors.ne_zero d
 have e: -v=algebraMap F[X] (FractionRing F[X]) (-p)/algebraMap F[X] _ q:=by
  rw[← a,map_neg,neg_div]
 have g:C (-1:F)≠0:=C_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)
 rw[egy (neg_ne_zero.mpr b) c e,egy b c a.symm,
  show -p=C (-1:F)*p by simp,rootMultiplicity_mul (mul_ne_zero g b),
  rootMultiplicity_C,zero_add]
lemma uiJ (x:F) {v w:FractionRing F[X]}
  (c:v≠0) (a:w≠0) (h:ord x v<ord x w):
  v+w≠0/\ord x (v+w)=ord x v:=by
 have b:v+w≠0:=by
  intro d
  have e:=eq_neg_of_add_eq_zero_left d
  rw[e,cdO x a] at h
  exact(lt_irrefl _ h)
 refine⟨b,le_antisymm ?_ (by simpa [min_eq_left h.le] using ulG x c a b)⟩
 have e:=ulG x b (neg_ne_zero.mpr a)
  (show v+w + -w≠0 by simpa using c)
 rw[cdO x a,add_neg_cancel_right] at e
 omega
lemma u44 (x:F) {u v w:FractionRing F[X]}
  (c:u≠0) (d:v≠0) (f:w≠0) (e:u+v=w):
  min (ord x u) (ord x v)≤ord x w/\min (ord x u) (ord x w)≤ord x v ∧
   min (ord x v) (ord x w)≤ord x u:=by
 have a:w + -u=v:=by rw[← e];ring
 have b:w + -v=u:=by rw[← e];ring
 refine⟨?_, ?_, ?_⟩
 ·simpa only[e] using ulG x c d (e.symm ▸ f)
 ·simpa only[a,cdO x c,min_comm] using
   ulG x f (neg_ne_zero.mpr c) (a.symm ▸ d)
 ·simpa only[b,cdO x d,min_comm] using
   ulG x f (neg_ne_zero.mpr d) (b.symm ▸ c)
section Extension
variable {L:Type*} [Field L] (f:F →+* L)
def extend:FractionRing F[X] →+* FractionRing L[X]:=
 IsFractionRing.lift (g:=(algebraMap L[X] (FractionRing L[X])).comp (mapRingHom f))
  ((IsFractionRing.injective L[X] (FractionRing L[X])).comp
  (Polynomial.map_injective f f.injective))
@[simp] theorem extend_algebraMap (p:F[X]):
  extend f (algebraMap F[X] _ p)=algebraMap L[X] _ (p.map f):=by
 unfold extend
 rw[IsFractionRing.lift_algebraMap]
 rfl
lemma aWQ (x:F) (v:FractionRing F[X]) (e:v≠0):
  ord (f x) (extend f v)=ord x v:=by
 obtain⟨p,q,d,a⟩:=IsFractionRing.div_surjective F[X] v
 have c:p≠0:=fun z=> e (by rw[← a,z,map_zero,zero_div])
 have b:=nonZeroDivisors.ne_zero d
 have g:p.map f≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr c
 have h:q.map f≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr b
 rw[← a,map_div₀,extend_algebraMap,extend_algebraMap,uo4 _ g h,
  uo4 _ c b,← eq_rootMultiplicity_map f.injective,← eq_rootMultiplicity_map f.injective]
end Extension
open scoped Classical in
lemma uj9 (p:F[X]) (s:Finset F):
  (∑ x∈s,p.rootMultiplicity x)≤p.natDegree:=by
 calc
  (∑ x∈s,p.rootMultiplicity x) ≤ ∑ x∈s ∪ p.roots.toFinset,p.rootMultiplicity x:=
   Finset.sum_le_sum_of_subset Finset.subset_union_left
  _=p.roots.card:=by
   simp only[← count_roots]
   exact Multiset.sum_count_eq_card (fun x a=>
    Finset.mem_union_right _ (Multiset.mem_toFinset.mpr a))
  _≤p.natDegree:=card_roots' p
open scoped Classical in
lemma ujo [IsAlgClosed F] (p:F[X]) (s:Finset F)
  (a:p.roots.toFinset ⊆ s):(∑ x∈s,p.rootMultiplicity x)=p.natDegree:=by
 simp only[← count_roots]
 rw[Multiset.sum_count_eq_card (fun x b=> a (Multiset.mem_toFinset.mpr b)),
  IsAlgClosed.card_roots_eq_natDegree]
open scoped Classical in
lemma ujp [IsAlgClosed F] (v:FractionRing F[X]) (s:Finset F)
  (b:(ratModel v).num.roots.toFinset ⊆ s)
  (a:(ratModel v).denom.roots.toFinset ⊆ s):
  (∑ x∈s,ord x v)=(ratModel v).intDegree:=by
 simp only[ord,Finset.sum_sub_distrib,← Nat.cast_sum,
  ujo _ _ b,ujo _ _ a,RatFunc.intDegree]
lemma mJr (v:FractionRing F[X]) (s:Finset F):
  (∑ x∈s,(ord x v).toNat)≤(ratModel v).num.natDegree:=by
 refine(Finset.sum_le_sum ?_).trans (uj9 _ _)
 intro x _
 unfold ord
 omega
private lemma mj0 (x:F) (v:FractionRing F[X]):
  (ratModel v).num.rootMultiplicity x=0\/(ratModel v).denom.rootMultiplicity x=0:=by
 by_cases h:v=0
 ·left
  simp[h]
 let R:=ratModel v
 by_contra! a
 have c:X-C x∣R.num:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff (RatFunc.num_ne_zero (u8N h))]
  exact Nat.pos_of_ne_zero a.1
 have b:X-C x∣R.denom:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff R.denom_ne_zero]
  exact Nat.pos_of_ne_zero a.2
 exact(irreducible_X_sub_C x).not_isUnit (R.isCoprime_num_denom.isUnit_of_dvd' c b)
lemma l5C (x:F) (v:FractionRing F[X]):
  (-ord x v).toNat=(ratModel v).denom.rootMultiplicity x:=by
 have h:=mj0 x v
 unfold ord
 omega
open scoped Classical in
lemma uxK [IsAlgClosed F] (v:FractionRing F[X]) (s:Finset F)
  (a:(ratModel v).denom.roots.toFinset ⊆ s):
  (∑ x∈s,(-ord x v).toNat)=(ratModel v).denom.natDegree:=by
 simpa only[l5C] using ujo (ratModel v).denom s a
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
open scoped BigOperators
variable {F:Type*} [Field F]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
noncomputable abbrev jO (v:E):ℤ:=(ratModel v).intDegree
@[simp] theorem spatialDegree_algebraMap (p:F[X]):jO (ι p)=p.natDegree:=by
 rw[jO,AlgEquiv.commutes,RatFunc.intDegree_polynomial]
lemma EU {u v:E} (a:u≠0) (b:v≠0):
  jO (u*v)=jO u+jO v:=by
 rw[jO,map_mul,RatFunc.intDegree_mul ((_root_.map_ne_zero ratModel).mpr a)
  ((_root_.map_ne_zero ratModel).mpr b)]
lemma ufz {u v:E} (a:u≠0) (b:v≠0):
  jO (u/v)=jO u-jO v:=by
 rw[jO,map_div₀,RatFunc.intDegree_div ((_root_.map_ne_zero ratModel).mpr a)
  ((_root_.map_ne_zero ratModel).mpr b)]
lemma El {u:E} (a:u≠0) (n:ℕ):
  jO (u^n)=n*jO u:=by
 induction n with
 | zero=> simp[jO]
 | succ n ih=>
   rw[pow_succ,EU (pow_ne_zero n a) a,ih,Nat.cast_succ,add_mul,one_mul]
lemma ukm {u v:E} (a:u+v≠0):
  jO (u+v)≤ max (jO u) (jO v):=by
 have h:=(_root_.map_ne_zero ratModel).mpr a
 rw[map_add] at h
 simpa only[jO,map_add] using RatFunc.intDegree_add_le h
lemma usV {u v:E} (_un:u≠0) (c:v≠0)
  (h:jO u<jO v):
  u+v≠0/\jO (u+v)=jO v:=by
 have a (z:E):jO (-z)=jO z:=by simp[jO]
 have b:u+v≠0:=by
  intro e
  rw[eq_neg_of_add_eq_zero_left e,a] at h
  exact(lt_irrefl _ h)
 refine⟨b,le_antisymm ?_ ?_⟩
 ·simpa only[max_eq_right h.le] using ukm b
 ·have e:u+v+-u=v:=by ring
  have m:=ukm (e.symm ▸ c)
  rw[e,a] at m
  omega
lemma uec {L:Type*} [Field L] (f:F →+* L) (u:E) (k:u≠0):
  jO (extend f u)=jO u:=by
 obtain⟨p,q,j,c⟩:=IsFractionRing.div_surjective F[X] u
 have e:=nonZeroDivisors.ne_zero j
 have d:p≠0:=fun z=> k (by rw[←c,z,map_zero,zero_div])
 have g:=(Polynomial.map_ne_zero_iff f.injective).mpr d
 have h:=(Polynomial.map_ne_zero_iff f.injective).mpr e
 have a (p:F[X]) (pn:p≠0):ι p≠0:=
  fun z=> pn ((IsFractionRing.injective F[X] E) (by simpa using z))
 have b (p:L[X]) (pn:p≠0):(algebraMap L[X] (FractionRing L[X])) p≠0:=
  fun z=> pn ((IsFractionRing.injective L[X] (FractionRing L[X])) (by simpa using z))
 rw[←c,map_div₀,extend_algebraMap,extend_algebraMap,
  ufz (b _ g) (b _ h),ufz (a _ d) (a _ e),
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  natDegree_map_eq_of_injective f.injective,natDegree_map_eq_of_injective f.injective]
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
section
set_option maxHeartbeats 1200000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "Xf" => (ι (X:F[X]))
lemma fuO (P:F[X]): ∃ A B:F[X],P=A^2+X*B^2:=by
 induction P using Polynomial.induction_on' with
 | add P Q hp hq=>
  obtain⟨a,b,h⟩:=hp
  obtain⟨c,d,g⟩:=hq
  refine⟨a+c,b+d,?_⟩
  rw[h,g,add_pow_char _ _ 2,add_pow_char _ _ 2]
  ring
 | monomial n c=>
  let α:=(frobeniusEquiv F 2).symm c
  have e:α^2=c:=frobeniusEquiv_symm_pow_p _ _ c
  by_cases h:n%2=0
  ·refine⟨monomial (n/2) α,0,?_⟩
   rw[zero_pow (by decide:2≠0),mul_zero,add_zero,monomial_pow,e]
   exact congrArg (fun k=> monomial k c) (by omega:n=n/2*2)
  ·refine⟨0,monomial (n/2) α,?_⟩
   rw[zero_pow (by decide:2≠0),zero_add,monomial_pow,e,← monomial_one_one_eq_X,monomial_mul_monomial,one_mul]
   exact congrArg (fun k=> monomial k c) (by omega:n=1+n/2*2)
lemma ukv (u:E): ∃ A B:E,u=A^2+Xf*B^2:=by
 obtain⟨p,q,f,e⟩:=IsFractionRing.div_surjective F[X] u
 obtain⟨a,b,d⟩:=fuO (p*q)
 have g:ι q≠0:=fun z=> nonZeroDivisors.ne_zero f
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 refine⟨ι a/ι q,ι b/ι q,?_⟩
 have c:=congrArg ι d
 simp only[map_mul,map_add,map_pow] at c
 rw[←e]
 field_simp
 linear_combination c
private lemma jad:ord (0:F) Xf=1:=by
 rw[ord_algebraMap]
 have e:=rootMultiplicity_X_sub_C_self (x:=(0:F))
 simpa only[map_zero,sub_zero,Nat.cast_one] using congrArg (fun n:ℕ=> (n:ℤ)) e
lemma mjw {a b c d:E} (h:a^2+Xf*b^2=c^2+Xf*d^2):
  a=c/\b=d:=by
 have g:(2:E)=0:=CharTwo.two_eq_zero
 have e:(a+c)^2=Xf*(b+d)^2:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination h+g*(c^2-Xf*b^2)
 have j:Xf≠0:=fun z=> X_ne_zero ((IsFractionRing.injective F[X] E) (by simpa using z))
 by_cases f:b+d=0
 ·rw[f,zero_pow (by decide:2≠0),mul_zero] at e
  exact⟨(eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp e)).trans (CharTwo.neg_eq _),
   (eq_neg_of_add_eq_zero_left f).trans (CharTwo.neg_eq _)⟩
 have l:a+c≠0:=fun z=> mul_ne_zero j (pow_ne_zero 2 f) (by rw[←e,z,zero_pow (by decide)])
 have k:=congrArg (ord (0:F)) e
 rw[tI _ l,sC _ j (pow_ne_zero 2 f),tI _ f,jad] at k
 omega
noncomputable def awj (u:E):E:=(ukv u).choose
noncomputable def Hj (u:E):E:=(ukv u).choose_spec.choose
lemma utC (u:E):u=(awj u)^2+Xf*(Hj u)^2:=
 (ukv u).choose_spec.choose_spec
lemma u2o {u a b:E} (c:u=a^2+Xf*b^2):
  awj u=a/\Hj u=b:=
 mjw ((utC u).symm.trans c)
noncomputable def rationalDerivative (u:E):E:=(Hj u)^2
lemma uh9 (u:E):
  rationalDerivative u=0↔∃ v:E,u=v^2:=by
 constructor
 ·intro c
  have h:=utC u
  change (Hj u)^2=0 at c
  exact⟨awj u,by simpa only[c,mul_zero,add_zero] using h⟩
 ·rintro⟨v,e⟩
  have d:=u2o (a:=v) (b:=0) (by simpa using e)
  simp[rationalDerivative,d.2]
lemma ufU (P:F[X]):rationalDerivative (ι P)=ι P.derivative:=by
 obtain⟨a,b,e⟩:=fuO P
 have c:=congrArg ι e
 simp only[map_add,map_mul,map_pow] at c
 have d:=u2o c
 have h:=congrArg derivative e
 rw[derivative_add,derivative_mul,derivative_X] at h
 have f (Q:F[X]):(Q^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative Q) Q]
  exact CharTwo.add_self_eq_zero _
 rw[f,f,mul_zero,one_mul,add_zero,zero_add] at h
 rw[rationalDerivative,d.2,h,map_pow]
lemma ufR (u v:E):
  rationalDerivative (u+v)=rationalDerivative u+rationalDerivative v:=by
 have a:u+v=(awj u+awj v)^2+Xf*(Hj u+Hj v)^2:=by
  conv_lhs=> rw[utC u,utC v]
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  ring
 unfold rationalDerivative
 rw[(u2o a).2,add_pow_char _ _ 2]
lemma TA (u v:E):
  rationalDerivative (u*v)=rationalDerivative u*v+u*rationalDerivative v:=by
 let a:=awj u
 let b:=Hj u
 let c:=awj v
 let d:=Hj v
 have e:u*v=(a*c+Xf*b*d)^2+Xf*(a*d+b*c)^2:=by
  have f:u=a^2+Xf*b^2:=utC u
  have g:v=c^2+Xf*d^2:=utC v
  conv_lhs=> rw[f,g]
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  ring
 change (Hj (u*v))^2=b^2*v+u*d^2
 rw[(u2o e).2,add_pow_char _ _ 2]
 have f:u=a^2+Xf*b^2:=utC u
 have g:v=c^2+Xf*d^2:=utC v
 rw[f,g]
 linear_combination -CharTwo.two_eq_zero (R:=E)*Xf*b^2*d^2
lemma uv7 (u v:E) (a:v≠0):
  rationalDerivative (u/v)=(rationalDerivative u*v+u*rationalDerivative v)/v^2:=by
 have h:=TA (u/v) v
 rw[div_mul_cancel₀ u a] at h
 have b:rationalDerivative u*v=rationalDerivative (u/v)*v^2+u*rationalDerivative v:=by
  calc
   _=(rationalDerivative (u/v)*v+(u/v)*rationalDerivative v)*v:=congrArg (· * v) h
   _=_:=by field_simp
 apply(eq_div_iff (pow_ne_zero 2 a)).mpr
 linear_combination -b-CharTwo.two_eq_zero (R:=E)*u*rationalDerivative v
end
section
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
lemma fuF (q O:E) (b:O≠0)
  (a:rationalDerivative (q*O)=0): ∃ L:E,L^2=q/O:=by
 obtain⟨Z,h⟩:=(uh9 (q*O)).mp a
 refine⟨Z/O,?_⟩
 rw[div_pow,← h]
 field_simp
lemma eep (v:E):
  ∃ d e:F[X],e≠0/\IsCoprime d e/\v=ι d/ι e:=by
 refine⟨(ratModel v).num,(ratModel v).denom,(ratModel v).denom_ne_zero,
  (ratModel v).isCoprime_num_denom,?_⟩
 apply ratModel.injective
 rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes,RatFunc.num_div_denom]
lemma lh4 (M:F[X]) (lam:F) (g:lam≠0)
  (q O f L:E) (I:O≠0) (y:q≠0)
  (D:M.derivative=C lam)
  (N:rationalDerivative f=O^2)
  (P:rationalDerivative (ι M*f)=q^2)
  (c:L^2=q/O) (o:rationalDerivative L=0):
  ∃ d e Mn:F[X],d≠0/\e≠0/\IsCoprime d e/\L=(ι d/ι e)^2 ∧
   Mn=M*e^8+d^8/\Mn.derivative=C lam*e^8/\Squarefree Mn ∧
   let b:=O/(ι e)^4
   q=b*(ι d)^4∧ι (C lam)*f=b^2*ι Mn:=by
 obtain⟨s,K⟩:=(uh9 L).mp o
 obtain⟨d,e,B,l,j⟩:=eep s
 let Mn:=M*e^8+d^8
 let b:=O/(ι e)^4
 have t:ι e≠0:=fun h=> B ((IsFractionRing.injective F[X] E) (by simpa using h))
 have w:L=(ι d/ι e)^2:=K.trans (by rw[j])
 have J:d≠0:=by
  intro h
  have e:=c
  rw[w,h,map_zero,zero_div,zero_pow (by decide:2≠0),zero_pow (by decide:2≠0)] at e
  exact div_ne_zero y I e.symm
 have A:q=b*(ι d)^4:=by
  rw[w,← pow_mul] at c
  unfold b
  rw[div_pow] at c
  field_simp at c ⊢
  linear_combination -c
 have k (p:F[X]):(p^8).derivative=0:=by
  rw[show (8:ℕ)=4*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^4)) (p^4)]
  exact CharTwo.add_self_eq_zero _
 have a:Mn.derivative=C lam*e^8:=by
  unfold Mn
  rw[derivative_add,derivative_mul,k,k,D,mul_zero,add_zero,add_zero]
 have m:IsCoprime Mn e:=by
  obtain⟨u,v,h⟩:IsCoprime (d^8) e:=l.pow_left
  refine⟨u,v-u*M*e^7,?_⟩
  unfold Mn
  linear_combination h
 have n:IsCoprime Mn (C lam):=by
  refine⟨0,C lam⁻¹,?_⟩
  rw[zero_mul,zero_add,← map_mul,inv_mul_cancel₀ g,map_one]
 have squarefree:Squarefree Mn:=by
  apply Separable.squarefree
  rw[separable_def,a]
  exact n.mul_right m.pow_right
 have G:ι (C lam)*f+ι M*O^2=q^2:=by
  rw[← P,TA,ufU,D,N]
 have z:ι (C lam)*f=b^2*ι Mn:=by
  rw[A,mul_pow] at G
  have r:b*(ι e)^4=O:=div_mul_cancel₀ _ (pow_ne_zero 4 t)
  have H:b^2*(ι e)^8=O^2:=by
   have h:=congrArg (fun x:E=> x^2) r
   simpa only[mul_pow,← pow_mul] using h
  simp only[Mn,map_add,map_mul,map_pow]
  rw[add_comm (ι M*(ι e)^8)]
  linear_combination G+ι M*H-CharTwo.two_eq_zero (R:=E)*ι M*b^2*(ι e)^8
 exact⟨d,e,Mn,J,B,l,w,rfl,a,squarefree,A,z⟩
lemma lh3 (M d e m:F[X]) (lam:F) (a:lam≠0)
  (q O f:E) (A:q≠0) (on:O≠0) (x:f≠0) (w:d≠0) (n:e≠0) (s:M≠0)
  (t:q^2=ι (C lam)*f+ι M*O^2) (g:q/O=(ι d/ι e)^4)
  (j:M.natDegree=2097152) (u:m.derivative=C lam*e^8)
  (r:jO f<(M.natDegree:ℤ)+2*jO O):
  d.natDegree=262144+e.natDegree/\8*e.natDegree+1≤ m.natDegree ∧
   jO q=1048576+jO O:=by
 have b (p:F[X]) (pn:p≠0):ι p≠0:=fun z=> pn
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 have y:=b _ (C_ne_zero.mpr a)
 have k:jO (ι (C lam)*f)<jO (ι M*O^2):=by
  rw[EU y x,EU (b _ s) (pow_ne_zero 2 on),
   spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add,El on]
  exact r
 have c:=(usV (mul_ne_zero y x) (mul_ne_zero (b _ s) (pow_ne_zero 2 on)) k).2
 rw[← t,El A 2,EU (b _ s) (pow_ne_zero 2 on),
  spatialDegree_algebraMap,El on 2,j] at c
 have v:=congrArg jO g
 rw[ufz A on,El (div_ne_zero (b _ w) (b _ n)) 4,
  ufz (b _ w) (b _ n),spatialDegree_algebraMap,spatialDegree_algebraMap] at v
 have o:m.derivative≠0:=by rw[u];exact mul_ne_zero (C_ne_zero.mpr a) (pow_ne_zero 8 n)
 have l:0< m.natDegree:=Nat.pos_of_ne_zero (fun h=> o (derivative_of_natDegree_zero h))
 have B:=natDegree_derivative_lt (ne_of_gt l)
 rw[u,natDegree_mul (C_ne_zero.mpr a) (pow_ne_zero 8 n),natDegree_C,natDegree_pow,zero_add] at B
 norm_num at c v ⊢
 omega
theorem hPh (p M:F[X]) (Mn:M≠0)
  (g:E) (gn:g≠0) (der:rationalDerivative (ι p/ι M)=g^2):
  ∃ b:F[X],b≠0∧(p*M).derivative=b^2∧g=ι b/ι M:=by
 obtain ⟨a,b,form⟩:=fuO (p*M)
 have square_derivative (P:F[X]):(P^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative P) P]
  exact CharTwo.add_self_eq_zero _
 have sd:=congrArg derivative form
 rw[derivative_add,derivative_mul (f:=(X:F[X])),derivative_X,square_derivative a,square_derivative b,
  mul_zero,one_mul,add_zero,zero_add] at sd
 have mn:ι M≠0:=fun e=> Mn ((IsFractionRing.injective F[X] E) (by simpa using e))
 have sdMap:ι (p*M).derivative=(ι b)^2:=by rw[sd,map_pow]
 have e:g^2=(ι b/ι M)^2:=by
  rw[← der,uv7 _ _ mn,ufU,ufU,
   div_pow,← sdMap,derivative_mul,map_add,map_mul,map_mul]
 have id:g=ι b/ι M:=(sq_eq_sq_iff_eq_or_eq_neg.mp e).elim id (fun h=> h.trans (CharTwo.neg_eq _))
 have bn:b≠0:=fun e=> gn (by rw[id,e,map_zero,zero_div])
 exact ⟨b,bn,sd,id⟩
lemma fpN (p M:F[X]) (f:M≠0)
  (g:E) (k:g≠0) (d:rationalDerivative (ι p/ι M)=g^2)
  (s:Finset F) (m: ∀ x∈s,p.eval x=0) (l: ∀ x∈s,M.eval x=0):
  (s.card:ℤ)≤(M.natDegree:ℤ)+jO g:=by
 obtain⟨b,h,q,n⟩:=hPh p M f g k d
 have o:ι M≠0:=fun e=> f ((IsFractionRing.injective F[X] E) (by simpa using e))
 have c:ι b≠0:=fun e=> h ((IsFractionRing.injective F[X] E) (by simpa using e))
 have a (x:F) (hx:x∈s):1≤ b.rootMultiplicity x:=by
  have j:=congrArg (eval x) q
  rw[derivative_mul,eval_add,eval_mul,eval_mul,eval_pow,m x hx,l x hx,mul_zero,zero_mul,add_zero] at j
  exact(rootMultiplicity_pos h).mpr (sq_eq_zero_iff.mp j.symm)
 have r:s.card≤b.natDegree:=by
  have e:=Finset.sum_le_sum a
  simp only[Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at e
  exact e.trans (uj9 b s)
 rw[n,ufz c o,spatialDegree_algebraMap,spatialDegree_algebraMap]
 omega
omit [CharP F 2] [PerfectRing F 2] in
lemma dhA (M d e a:F[X]) (lam:F) (o:lam≠0)
  (f:IsCoprime d e) (b:a=M*e^8+d^8) (g:a.derivative=C lam*e^8) (x:F):
  (d.eval x=0->e.eval x≠0/\a.eval x=M.eval x*(e.eval x)^8 ∧
   (M.eval x=0->a.rootMultiplicity x=1)) ∧
  (e.eval x=0->a.eval x≠0):=by
 obtain⟨u,v,h⟩:=f
 have c: ¬(d.eval x=0/\e.eval x=0):=by
  rintro⟨hd,he⟩
  have w:=congrArg (eval x) h
  rw[eval_add,eval_mul,eval_mul,eval_one,hd,he,mul_zero,mul_zero,add_zero] at w
  exact zero_ne_one w
 constructor
 ·intro hd
  have he:e.eval x≠0:=fun e=> c ⟨hd,e⟩
  have l:a.eval x=M.eval x*(e.eval x)^8:=by
   rw[b,eval_add,eval_mul,eval_pow,eval_pow,hd,zero_pow (by decide:8≠0),add_zero]
  refine⟨he,l,?_⟩
  intro n
  have k:a.derivative.eval x≠0:=by
   rw[g,eval_mul,eval_C,eval_pow]
   exact mul_ne_zero o (pow_ne_zero 8 he)
  have j:a.derivative≠0:=fun z=> k (by simp[z])
  have mp:a≠0:=fun z=> j (by rw[z,derivative_zero])
  have p:=(rootMultiplicity_pos mp).mpr (show a.eval x=0 by rw[l,n,zero_mul])
  have m:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero a x j
  rw[rootMultiplicity_eq_zero k] at m
  omega
 ·intro he
  have hd:d.eval x≠0:=fun d=> c ⟨d,he⟩
  rw[b,eval_add,eval_mul,eval_pow,eval_pow,he,zero_pow (by decide:8≠0),mul_zero,zero_add]
  exact pow_ne_zero 8 hd
end
section
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
lemma u4G (x:F) (P:F[X]) (q:P≠0):
  let m:=P.rootMultiplicity x
  (m % 2=1->P.derivative≠0/\P.derivative.rootMultiplicity x=m-1) ∧
  (m % 2=0->(X-C x)^m∣P.derivative):=by
 let z:=X-C x
 let m:=P.rootMultiplicity x
 obtain⟨U,n,f⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P q x
 change P=z^m*U at n
 have s: ¬ z∣U:=f
 have t:U.eval x≠0:=fun h=> s (dvd_iff_isRoot.mpr h)
 have v:z.derivative=1:=by simp[z,derivative_sub]
 have b:P.derivative=(m:F[X])*z^(m-1)*U+z^m*U.derivative:=by
  rw[n,derivative_mul,derivative_pow,v,mul_one,map_natCast]
 refine⟨?_, ?_⟩
 ·intro j
  have g:m%2=1:=j
  have o:0 < m:=by omega
  have cast:(m:F[X])=1:=by rw[CharP.cast_eq_mod (F[X]) 2,g,Nat.cast_one]
  let T:=U+z*U.derivative
  have p:T.eval x≠0:=by simpa [T,z] using t
  have r:T≠0:=fun h=> p (by simp[h])
  have a:P.derivative=z^(m-1)*T:=by
   rw[b,cast,one_mul,show z^m=z^(m-1)*z by rw[← pow_succ];congr 1;omega]
   dsimp only[T]
   ring
  have k:=mul_ne_zero (pow_ne_zero (m-1) (X_sub_C_ne_zero x)) r
  refine⟨a ▸ k, ?_⟩
  have e:=(le_rootMultiplicity_iff (a ▸ k)).mpr (show z^(m-1)∣P.derivative from
   ⟨T,a⟩)
  have c: ¬ z^m∣P.derivative:=by
   intro l
   rw[a,show z^m=z^(m-1)*z by rw[← pow_succ];congr 1;omega] at l
   exact(fun h=> p (dvd_iff_isRoot.mp h))
    ((mul_dvd_mul_iff_left (pow_ne_zero (m-1) (X_sub_C_ne_zero x))).mp l)
  have u: ¬ m≤P.derivative.rootMultiplicity x:=
   fun h=> c ((le_rootMultiplicity_iff (a ▸ k)).mp h)
  change m-1≤P.derivative.rootMultiplicity x at e
  change P.derivative.rootMultiplicity x=m-1
  omega
 ·intro d
  have cast:(m:F[X])=0:=by rw[CharP.cast_eq_mod (F[X]) 2,d,Nat.cast_zero]
  rw[b,cast,zero_mul,zero_mul,zero_add]
  exact dvd_mul_right _ _
lemma eiA (x:F) (P:F[X]) (f:P≠0) (g:P.derivative≠0):
  let m:=(P.rootMultiplicity x:ℤ)
  let d:=(P.derivative.rootMultiplicity x:ℤ)
  m-m%2≤d/\(m%2=1->d=m-1):=by
 obtain⟨c,a⟩:=u4G x P f
 dsimp only at c a ⊢
 by_cases h:P.rootMultiplicity x % 2=1
 ·have e:=(c h).2
  omega
 ·have e:P.rootMultiplicity x % 2=0:=by omega
  have b:=(le_rootMultiplicity_iff g).mpr (a e)
  omega
lemma lNq (x y:F) (B:E[X]) (l:B≠0):
  ∃ Y:F[X],Y.derivative=0/\(X-C x)^8∣Y-C y/\B.eval (ι Y)≠0:=by
 let z:=X-C x
 let Y (j:ℕ):=C y+z^(8*(j+1))
 have f:Function.Injective (fun j=> ι (Y j)):=by
  intro j k m
  have e:=(IsFractionRing.injective F[X] E) m
  change C y+z^(8*(j+1))=C y+z^(8*(k+1)) at e
  have c:=congrArg natDegree (add_left_cancel e)
  rw[natDegree_pow,natDegree_pow,show z.natDegree=1 from natDegree_X_sub_C x] at c
  omega
 have b: ∃ j,B.eval (ι (Y j))≠0:=by
  by_contra! h
  have d:Set.Finite {x:E | B.IsRoot x}:=finite_setOfPred_isRoot l
  have a:Set.range (fun j=> ι (Y j)) ⊆ {x:E | B.IsRoot x}:=by
   rintro _ ⟨j,rfl⟩
   exact h j
  exact(Set.infinite_range_of_injective f) (d.subset a)
 obtain⟨j,n⟩:=b
 refine⟨Y j, ?_, ?_,n⟩
 ·have e:z^(8*(j+1))=(z^(4*(j+1)))^2:=by rw[← pow_mul];congr 1;omega
  change (C y+z^(8*(j+1))).derivative=0
  rw[e,derivative_add,derivative_C,derivative_pow]
  have g:((2:ℕ):F)=0:=CharP.cast_eq_zero _ 2
  rw[g,map_zero,zero_mul,zero_mul,zero_add]
 ·change z^8∣C y+z^(8*(j+1))-C y
  rw[add_sub_cancel_left]
  exact pow_dvd_pow _ (by omega)
lemma uw6 (x:F) (A C U δ P:F[X]) (f g:ℕ)
  (j:U≠0) (δn:δ≠0) (e:P≠0)
  (s:P^2=(A*C).derivative)
  (p:(X-Polynomial.C x)^f*δ∣(A*U).derivative)
  (q:(X-Polynomial.C x)^g*δ∣(C*U).derivative):
  min ((A.rootMultiplicity x:ℤ)+g) ((C.rootMultiplicity x:ℤ)+f) ≤
   2*(P.rootMultiplicity x:ℤ)+ord x (ι U/ι δ):=by
 let z:=X-Polynomial.C x
 let m:=min (A.rootMultiplicity x+g) (C.rootMultiplicity x+f)
 have t:P^2*U=A*(C*U).derivative+C*(A*U).derivative:=by
  rw[s,derivative_mul,derivative_mul,derivative_mul]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*A*C*U.derivative
 have a:z^(A.rootMultiplicity x+g)*δ∣A*(C*U).derivative:=by
  simpa only[pow_add,mul_assoc] using mul_dvd_mul (pow_rootMultiplicity_dvd A x) q
 have b:z^(C.rootMultiplicity x+f)*δ∣C*(A*U).derivative:=by
  simpa only[pow_add,mul_assoc] using mul_dvd_mul (pow_rootMultiplicity_dvd C x) p
 have c:z^m*δ∣A*(C*U).derivative:=
  (mul_dvd_mul_right (pow_dvd_pow z (min_le_left _ _)) δ).trans a
 have d:z^m*δ∣C*(A*U).derivative:=
  (mul_dvd_mul_right (pow_dvd_pow z (min_le_right _ _)) δ).trans b
 obtain⟨J,l⟩:z^m*δ∣P^2*U:=by rw[t];exact dvd_add c d
 have o:=right_ne_zero_of_mul (l ▸ mul_ne_zero (pow_ne_zero 2 e) j)
 have n:z≠0:=X_sub_C_ne_zero _
 have h:=congrArg (Polynomial.rootMultiplicity x) l
 have r:(P^2).rootMultiplicity x=2*P.rootMultiplicity x:=by
  rw[pow_two,rootMultiplicity_mul (mul_ne_zero e e),two_mul]
 have k:(z^m).rootMultiplicity x=m:=rootMultiplicity_X_sub_C_pow x m
 rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 e) j),r,
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n) δn) o),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ n) δn),k] at h
 rw[uo4 x j δn]
 dsimp only[m] at h
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
inductive fFO
 | exterior | zero | cdT | finite | regularTwo | exceptionalTwo | three
namespace fFO
end fFO
end
section
open Polynomial
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
lemma mnd (a b c p q r y:F[X])
  (p2:p^2=(a*c).derivative) (j:q^2=(a*b).derivative) (k:r^2=(b*c).derivative):
  let h:=a*y^4+b*y^2+c
  (p+q*y)^2=(a*h).derivative/\(r+q*y^2)^2=(b*h).derivative:=by
 dsimp only
 have d (P:F[X]):(P^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative P) P]
  exact CharTwo.add_self_eq_zero _
 have g (P:F[X]):(P^4).derivative=0:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,d]
 constructor
 ·rw[add_pow_char _ _ 2,mul_pow,p2,j]
  have e:a*(a*y^4+b*y^2+c)=(a*y^2)^2+(a*b)*y^2+a*c:=by ring
  rw[e,derivative_add,derivative_add,d,derivative_mul (f:=a*b),
   d,mul_zero,add_zero,zero_add]
  ring
 ·rw[add_pow_char _ _ 2,mul_pow,k,j]
  have e:b*(a*y^4+b*y^2+c)=(a*b)*y^4+(b*y)^2+b*c:=by ring
  rw[e,derivative_add,derivative_add,d,derivative_mul (f:=a*b),
   g,mul_zero,add_zero,add_zero,← pow_mul y]
  ring
lemma eeH (x y:F) (a b c p q r v:E) (k:a≠0) (j:q≠0):
  ∃ Y:F[X],Y.derivative=0/\(X-C x)^8∣Y-C y ∧
   v+ι Y≠0/\a*(ι Y)^4+b*(ι Y)^2+c≠0/\p+q*ι Y≠0/\r+q*(ι Y)^2≠0:=by
 let U:E[X]:=X+C v
 let H:E[X]:=C a*X^4+C b*X^2+C c
 let P:E[X]:=C q*X^1+C p
 let R:E[X]:=C q*X^2+C r
 have s:U≠0:=by
  intro h
  have e:=congrArg (fun f:E[X]=> f.coeff 1) h
  simpa [U] using e
 have m:H≠0:=by
  intro h
  have e:=congrArg (fun f:E[X]=> f.coeff 4) h
  exact k (by simpa [H,coeff_C_mul_X_pow] using e)
 have n:P≠0:=by
  intro h
  have e:=congrArg (fun f:E[X]=> f.coeff 1) h
  exact j (by
   simpa only[P,coeff_add,coeff_C_mul_X_pow,if_pos rfl,coeff_C,if_neg (by decide:(1:ℕ)≠0),
    ite_true,add_zero,coeff_zero] using e)
 have o:R≠0:=by
  intro h
  have e:=congrArg (fun f:E[X]=> f.coeff 2) h
  exact j (by simpa [R,coeff_C_mul_X_pow] using e)
 obtain⟨Y,l,d,g⟩:=lNq x y (U*H*P*R)
  (mul_ne_zero (mul_ne_zero (mul_ne_zero s m) n) o)
 refine⟨Y,l,d, ?_⟩
 simp only[U,H,P,R,eval_mul,eval_add,eval_pow,eval_X,eval_C] at g
 exact⟨by simpa only[add_comm] using left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul g)),
  right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul g)),
  by simpa only[add_comm,pow_one] using right_ne_zero_of_mul (left_ne_zero_of_mul g),
  by simpa only[add_comm] using right_ne_zero_of_mul g⟩
lemma uAWM (a b c p q r:F[X])
  (p2:p^2=(a*c).derivative) (d:q^2=(a*b).derivative) (e:r^2=(b*c).derivative):
  a*r^2+b*p^2+c*q^2=0:=by
 rw[p2,d,e,derivative_mul,derivative_mul,derivative_mul]
 linear_combination CharTwo.two_eq_zero (R:=F[X]) *
  (a*derivative b*c+a*b*derivative c+b*derivative a*c)
