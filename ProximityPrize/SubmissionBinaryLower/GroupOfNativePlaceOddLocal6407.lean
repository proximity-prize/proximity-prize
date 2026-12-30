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
private lemma u8N {v:FractionRing F[X]}(a:v≠0):ratModel v≠0:=
 (_root_.map_ne_zero ratModel).mpr a
private lemma one_mult (x:F):(1:F[X]).rootMultiplicity x=0:=by rw[← C_1,rootMultiplicity_C]
def ord (x:F)(v:FractionRing F[X]):ℤ:=
 ((ratModel v).num.rootMultiplicity x:ℤ)-(ratModel v).denom.rootMultiplicity x
lemma uAV0 {x:F} {v:FractionRing F[X]} {p q:F[X]}(b:p≠0)(a:q≠0)(c:v=algebraMap F[X] _ p/algebraMap F[X] _ q):
  ord x v=(p.rootMultiplicity x:ℤ)-q.rootMultiplicity x:=by
 let R:=ratModel v
 have e:R=algebraMap F[X] _ p/algebraMap F[X] _ q:=by
  rw[show R=ratModel v from rfl,c,map_div₀];simp
 have d:R≠0:=by
  rw[e];exact div_ne_zero (RatFunc.algebraMap_ne_zero b) (RatFunc.algebraMap_ne_zero a)
 have h:=congrArg (Polynomial.rootMultiplicity x)
  ((RatFunc.num_mul_eq_mul_denom_iff a).mpr e)
 rw[rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero d) a),
  rootMultiplicity_mul (mul_ne_zero b R.denom_ne_zero)] at h
 change (R.num.rootMultiplicity x:ℤ)-R.denom.rootMultiplicity x=_;omega
lemma uo4 (x:F) {p q:F[X]}(a:p≠0)(b:q≠0):
  ord x (algebraMap F[X] _ p/algebraMap F[X] _ q) =
   (p.rootMultiplicity x:ℤ)-q.rootMultiplicity x:=
 uAV0 a b rfl
@[simp] theorem ord_algebraMap (x:F)(p:F[X]):
  ord x (algebraMap F[X] _ p)=p.rootMultiplicity x:=by
 unfold ord;rw[AlgEquiv.commutes,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,one_mult];simp
@[simp] theorem ord_one (x:F):ord x (1:FractionRing F[X])=0:=by
 rw[← map_one (algebraMap F[X] (FractionRing F[X])),ord_algebraMap];rw[one_mult,Nat.cast_zero]
lemma ord_mul (x:F) {v w:FractionRing F[X]}(c:v≠0)(d:w≠0):
  ord x (v*w)=ord x v+ord x w:=by
 let V:=ratModel v;let W:=ratModel w;have f:=RatFunc.num_ne_zero (u8N c);have g:=RatFunc.num_ne_zero (u8N d);have b:=RatFunc.num_ne_zero (u8N (mul_ne_zero c d));have e:=congrArg (Polynomial.rootMultiplicity x) (RatFunc.num_denom_mul V W);have a:ratModel (v*w)=V*W:=map_mul ratModel v w;rw[a] at b
 rw[rootMultiplicity_mul (mul_ne_zero b (mul_ne_zero V.denom_ne_zero W.denom_ne_zero)),
  rootMultiplicity_mul (mul_ne_zero V.denom_ne_zero W.denom_ne_zero),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero f g) (V*W).denom_ne_zero),
  rootMultiplicity_mul (mul_ne_zero f g)] at e
 unfold ord;rw[a]
 change ((V*W).num.rootMultiplicity x:ℤ)-(V*W).denom.rootMultiplicity x =
  ((V.num.rootMultiplicity x:ℤ)-V.denom.rootMultiplicity x) +
  ((W.num.rootMultiplicity x:ℤ)-W.denom.rootMultiplicity x)
 dsimp only[V,W] at e ⊢;omega
lemma ord_pow (x:F) {v:FractionRing F[X]}(a:v≠0)(n:ℕ):
  ord x (v^n)=n*ord x v:=by
 induction n with
 | zero=> simp
 | succ n ih=>
   rw[pow_succ,ord_mul x (pow_ne_zero n a) a,ih,Nat.cast_succ,add_mul,one_mul]
lemma ord_div (x:F) {v w:FractionRing F[X]}(b:v≠0)(a:w≠0):
  ord x (v/w)=ord x v-ord x w:=by
 have e:=ord_mul x (div_ne_zero b a) a;rw[div_mul_cancel₀ v a] at e;omega
lemma ulG (x:F) {v w:FractionRing F[X]}(g:v≠0)(i:w≠0)(f:v+w≠0):
  min (ord x v) (ord x w)≤ord x (v+w):=by
 let V:=ratModel v;let W:=ratModel w;have j:=RatFunc.num_ne_zero (u8N g);have k:=RatFunc.num_ne_zero (u8N i);have b:ratModel (v+w)=V+W:=map_add ratModel v w;have a:V+W≠0:=b ▸ u8N f;let p:=V.num*W.denom;let q:=V.denom*W.num;have c:p≠0:=mul_ne_zero j W.denom_ne_zero;have d:q≠0:=mul_ne_zero V.denom_ne_zero k;have h:=rootMultiplicity_add x (RatFunc.num_mul_denom_add_denom_mul_num_ne_zero a);have e:=congrArg (Polynomial.rootMultiplicity x) (RatFunc.num_denom_add V W)
 rw[rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero a)
   (mul_ne_zero V.denom_ne_zero W.denom_ne_zero)),
  rootMultiplicity_mul (mul_ne_zero V.denom_ne_zero W.denom_ne_zero),
  rootMultiplicity_mul (mul_ne_zero (RatFunc.num_mul_denom_add_denom_mul_num_ne_zero a)
   (V+W).denom_ne_zero)] at e
 rw[rootMultiplicity_mul c,rootMultiplicity_mul d] at h;unfold ord;rw[b]
 change min ((V.num.rootMultiplicity x:ℤ)-V.denom.rootMultiplicity x)
  ((W.num.rootMultiplicity x:ℤ)-W.denom.rootMultiplicity x) ≤
  ((V+W).num.rootMultiplicity x:ℤ)-(V+W).denom.rootMultiplicity x
 omega
lemma ord_neg (x:F) {v:FractionRing F[X]}(c:v≠0):
  ord x (-v)=ord x v:=by
 obtain ⟨p,q,hq,hvq⟩:=IsFractionRing.div_surjective F[X] v;have a:p≠0:=fun z=> c (by rw[← hvq,z,map_zero,zero_div])
 have b:=nonZeroDivisors.ne_zero hq
 have e: -v=algebraMap F[X] (FractionRing F[X]) (-p)/algebraMap F[X] _ q:=by
  rw[← hvq,map_neg,neg_div]
 have un:C (-1:F)≠0:=C_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)
 rw[uAV0 (neg_ne_zero.mpr a) b e,uAV0 a b hvq.symm,
  show -p=C (-1:F)*p by simp,rootMultiplicity_mul (mul_ne_zero un a),
  rootMultiplicity_C,zero_add]
lemma uiJ (x:F) {v w:FractionRing F[X]}(c:v≠0)(a:w≠0)(h:ord x v<ord x w):
  v+w≠0∧ord x (v+w)=ord x v:=by
 have b:v+w≠0:=by
  intro d;have e:=eq_neg_of_add_eq_zero_left d;rw[e,ord_neg x a] at h;exact (lt_irrefl _ h)
 refine ⟨b,le_antisymm ?_ (by simpa [min_eq_left h.le] using ulG x c a b)⟩
 have e:=ulG x b (neg_ne_zero.mpr a)
  (show v+w + -w≠0 by simpa using c)
 rw[ord_neg x a,add_neg_cancel_right] at e;omega
lemma u44 (x:F) {u v w:FractionRing F[X]}(a:u≠0)(b:v≠0)(c:w≠0)(e:u+v=w):
  min (ord x u) (ord x v)≤ord x w∧min (ord x u) (ord x w)≤ord x v ∧
   min (ord x v) (ord x w)≤ord x u:=by
 have d:w + -u=v:=by rw[← e];ring
 have f:w + -v=u:=by rw[← e];ring
 refine ⟨?_,?_,?_⟩
 ·simpa only [e] using ulG x a b (e.symm ▸ c)
 ·simpa only [d,ord_neg x a,min_comm] using
   ulG x c (neg_ne_zero.mpr a) (d.symm ▸ b)
 ·simpa only [f,ord_neg x b,min_comm] using
   ulG x c (neg_ne_zero.mpr b) (f.symm ▸ a)
section Extension
variable {L:Type*} [Field L](f:F →+* L)
def extend:FractionRing F[X] →+* FractionRing L[X]:=
 IsFractionRing.lift (g:=(algebraMap L[X] (FractionRing L[X])).comp (mapRingHom f))
  ((IsFractionRing.injective L[X] (FractionRing L[X])).comp
  (Polynomial.map_injective f f.injective))
@[simp] theorem extend_algebraMap (p:F[X]):
  extend f (algebraMap F[X] _ p)=algebraMap L[X] _ (p.map f):=by
 unfold extend;rw[IsFractionRing.lift_algebraMap]
 rfl
lemma ord_extend (x:F)(v:FractionRing F[X])(c:v≠0):
  ord (f x) (extend f v)=ord x v:=by
 obtain ⟨p,q,hq,hvq⟩:=IsFractionRing.div_surjective F[X] v;have b:p≠0:=fun z=> c (by rw[← hvq,z,map_zero,zero_div])
 have a:=nonZeroDivisors.ne_zero hq;have d:p.map f≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr b;have e:q.map f≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr a
 rw[← hvq,map_div₀,extend_algebraMap,extend_algebraMap,uo4 _ d e,
  uo4 _ b a,← eq_rootMultiplicity_map f.injective,← eq_rootMultiplicity_map f.injective]
end Extension
open scoped Classical in
lemma uj9 (p:F[X])(s:Finset F):
  (∑ x∈s,p.rootMultiplicity x)≤p.natDegree:=by
 calc
  (∑ x∈s,p.rootMultiplicity x) ≤ ∑ x∈s ∪ p.roots.toFinset,p.rootMultiplicity x:=
   Finset.sum_le_sum_of_subset Finset.subset_union_left
  _=p.roots.card:=by
   simp only[← count_roots]
   exact Multiset.sum_count_eq_card (fun x hx=>
    Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx))
  _≤p.natDegree:=card_roots' p
open scoped Classical in
lemma ujo [IsAlgClosed F](p:F[X])(s:Finset F)(a:p.roots.toFinset ⊆ s):(∑ x∈s,p.rootMultiplicity x)=p.natDegree:=by
 simp only[← count_roots]
 rw[Multiset.sum_count_eq_card (fun x hx=> a (Multiset.mem_toFinset.mpr hx)),
  IsAlgClosed.card_roots_eq_natDegree]
open scoped Classical in
lemma ujp [IsAlgClosed F](v:FractionRing F[X])(s:Finset F)(b:(ratModel v).num.roots.toFinset ⊆ s)(a:(ratModel v).denom.roots.toFinset ⊆ s):
  (∑ x∈s,ord x v)=(ratModel v).intDegree:=by
 simp only[ord,Finset.sum_sub_distrib,← Nat.cast_sum,
  ujo _ _ b,ujo _ _ a,RatFunc.intDegree]
lemma uDg5 (v:FractionRing F[X])(s:Finset F):
  (∑ x∈s,(ord x v).toNat)≤(ratModel v).num.natDegree:=by
 refine (Finset.sum_le_sum ?_).trans (uj9 _ _);intro x _;unfold ord;omega
private lemma uDGy (x:F)(v:FractionRing F[X]):
  (ratModel v).num.rootMultiplicity x=0∨(ratModel v).denom.rootMultiplicity x=0:=by
 by_cases h:v=0
 ·left
  simp[h]
 let R:=ratModel v
 by_contra! pos
 have b:X-C x∣R.num:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff (RatFunc.num_ne_zero (u8N h))]
  exact Nat.pos_of_ne_zero pos.1
 have a:X-C x∣R.denom:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff R.denom_ne_zero]
  exact Nat.pos_of_ne_zero pos.2
 exact (irreducible_X_sub_C x).not_isUnit (R.isCoprime_num_denom.isUnit_of_dvd' b a)
lemma uCa9 (x:F)(v:FractionRing F[X]):
  (-ord x v).toNat=(ratModel v).denom.rootMultiplicity x:=by
 have h:=uDGy x v;unfold ord;omega
open scoped Classical in
lemma uxK [IsAlgClosed F](v:FractionRing F[X])(s:Finset F)(a:(ratModel v).denom.roots.toFinset ⊆ s):
  (∑ x∈s,(-ord x v).toNat)=(ratModel v).denom.natDegree:=by
 simpa only [uCa9] using ujo (ratModel v).denom s a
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
noncomputable abbrev spatialDegree (v:E):ℤ:=(ratModel v).intDegree
@[simp] theorem spatialDegree_algebraMap (p:F[X]):spatialDegree (ι p)=p.natDegree:=by
 rw[spatialDegree,AlgEquiv.commutes,RatFunc.intDegree_polynomial]
lemma uc8 {u v:E}(un:u≠0)(a:v≠0):
  spatialDegree (u*v)=spatialDegree u+spatialDegree v:=by
 rw[spatialDegree,map_mul,RatFunc.intDegree_mul ((_root_.map_ne_zero ratModel).mpr un)
  ((_root_.map_ne_zero ratModel).mpr a)]
lemma ufz {u v:E}(un:u≠0)(a:v≠0):
  spatialDegree (u/v)=spatialDegree u-spatialDegree v:=by
 rw[spatialDegree,map_div₀,RatFunc.intDegree_div ((_root_.map_ne_zero ratModel).mpr un)
  ((_root_.map_ne_zero ratModel).mpr a)]
lemma udA {u:E}(un:u≠0)(n:ℕ):
  spatialDegree (u^n)=n*spatialDegree u:=by
 induction n with
 | zero=> simp[spatialDegree]
 | succ n ih=>
   rw[pow_succ,uc8 (pow_ne_zero n un) un,ih,Nat.cast_succ,add_mul,one_mul]
lemma ukm {u v:E}(a:u+v≠0):
  spatialDegree (u+v)≤ max (spatialDegree u) (spatialDegree v):=by
 have h:=(_root_.map_ne_zero ratModel).mpr a;rw[map_add] at h;simpa only [spatialDegree,map_add] using RatFunc.intDegree_add_le h
lemma usV {u v:E}(_un:u≠0)(c:v≠0)(h:spatialDegree u<spatialDegree v):
  u+v≠0∧spatialDegree (u+v)=spatialDegree v:=by
 have a (z:E):spatialDegree (-z)=spatialDegree z:=by simp[spatialDegree]
 have b:u+v≠0:=by
  intro e
  rw[eq_neg_of_add_eq_zero_left e,a] at h
  exact (lt_irrefl _ h)
 refine ⟨b,le_antisymm ?_ ?_⟩
 ·simpa only [max_eq_right h.le] using ukm b
 ·have e:u+v+-u=v:=by ring
  have m:=ukm (e.symm ▸ c)
  rw[e,a] at m
  omega
lemma uec {L:Type*} [Field L](f:F →+* L)(u:E)(un:u≠0):
  spatialDegree (extend f u)=spatialDegree u:=by
 obtain ⟨p,q,qn,repr⟩:=IsFractionRing.div_surjective F[X] u;have d:=nonZeroDivisors.ne_zero qn;have c:p≠0:=fun z=> un (by rw[←repr,z,map_zero,zero_div])
 have e:=(Polynomial.map_ne_zero_iff f.injective).mpr c;have g:=(Polynomial.map_ne_zero_iff f.injective).mpr d
 have a (p:F[X]) (pn:p≠0):ι p≠0:=
  fun z=> pn ((IsFractionRing.injective F[X] E) (by simpa using z))
 have b (p:L[X]) (pn:p≠0):(algebraMap L[X] (FractionRing L[X])) p≠0:=
  fun z=> pn ((IsFractionRing.injective L[X] (FractionRing L[X])) (by simpa using z))
 rw[←repr,map_div₀,extend_algebraMap,extend_algebraMap,
  ufz (b _ e) (b _ g),ufz (a _ c) (a _ d),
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
local notation "Xf" => (ι (X : F[X]))
lemma uAkP (P:F[X]): ∃ A B:F[X],P=A^2+X*B^2:=by
 induction P using Polynomial.induction_on' with
 | add P Q hp hq=>
  obtain ⟨a,b,h⟩:=hp
  obtain ⟨c,d,g⟩:=hq
  refine ⟨a+c,b+d,?_⟩
  rw[h,g,add_pow_char _ _ 2,add_pow_char _ _ 2]
  ring
 | monomial n c=>
  let α:=(frobeniusEquiv F 2).symm c
  have e:α^2=c:=frobeniusEquiv_symm_pow_p _ _ c
  by_cases h:n%2=0
  ·refine ⟨monomial (n/2) α,0,?_⟩
   rw[zero_pow (by decide:2≠0),mul_zero,add_zero,monomial_pow,e]
   exact congrArg (fun k=> monomial k c) (by omega:n=n/2*2)
  ·refine ⟨0,monomial (n/2) α,?_⟩
   rw[zero_pow (by decide:2≠0),zero_add,monomial_pow,e,← monomial_one_one_eq_X,monomial_mul_monomial,one_mul]
   exact congrArg (fun k=> monomial k c) (by omega:n=1+n/2*2)
lemma ukv (u:E): ∃ A B:E,u=A^2+Xf*B^2:=by
 obtain ⟨p,q,hq,repr⟩:=IsFractionRing.div_surjective F[X] u;obtain ⟨a,b,form⟩:=uAkP (p*q)
 have d:ι q≠0:=fun z=> nonZeroDivisors.ne_zero hq
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 refine ⟨ι a/ι q,ι b/ι q,?_⟩;have c:=congrArg ι form;simp only[map_mul,map_add,map_pow] at c;rw[←repr];field_simp;linear_combination c
private lemma ord_Xf:ord (0:F) Xf=1:=by
 rw[ord_algebraMap];have e:=rootMultiplicity_X_sub_C_self (x:=(0:F));simpa only [map_zero,sub_zero,Nat.cast_one] using congrArg (fun n:ℕ=> (n:ℤ)) e
lemma uDGC {a b c d:E}(h:a^2+Xf*b^2=c^2+Xf*d^2):
  a=c∧b=d:=by
 have i:(2:E)=0:=CharTwo.two_eq_zero
 have e:(a+c)^2=Xf*(b+d)^2:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination h+i*(c^2-Xf*b^2)
 have g:Xf≠0:=fun z=> X_ne_zero ((IsFractionRing.injective F[X] E) (by simpa using z))
 by_cases f:b+d=0
 ·rw[f,zero_pow (by decide:2≠0),mul_zero] at e
  exact ⟨(eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp e)).trans (CharTwo.neg_eq _),
   (eq_neg_of_add_eq_zero_left f).trans (CharTwo.neg_eq _)⟩
 have j:a+c≠0:=fun z=> mul_ne_zero g (pow_ne_zero 2 f) (by rw[←e,z,zero_pow (by decide)])
 have eo:=congrArg (ord (0:F)) e
 rw[ord_pow _ j,ord_mul _ g (pow_ne_zero 2 f),ord_pow _ f,ord_Xf] at eo
 omega
noncomputable def rationalEven (u:E):E:=(ukv u).choose
noncomputable def rationalOdd (u:E):E:=(ukv u).choose_spec.choose
lemma utC (u:E):u=(rationalEven u)^2+Xf*(rationalOdd u)^2:=
 (ukv u).choose_spec.choose_spec
lemma u2o {u a b:E}(c:u=a^2+Xf*b^2):
  rationalEven u=a∧rationalOdd u=b:=
 uDGC ((utC u).symm.trans c)
noncomputable def rationalDerivative (u:E):E:=(rationalOdd u)^2
lemma uh9 (u:E):
  rationalDerivative u=0↔∃ v:E,u=v^2:=by
 constructor
 ·intro c
  have h:=utC u
  change (rationalOdd u)^2=0 at c
  exact ⟨rationalEven u,by simpa only [c,mul_zero,add_zero] using h⟩
 ·rintro ⟨v,e⟩
  have d:=u2o (a:=v) (b:=0) (by simpa using e)
  simp[rationalDerivative,d.2]
lemma ufU (P:F[X]):rationalDerivative (ι P)=ι P.derivative:=by
 obtain ⟨a,b,e⟩:=uAkP P;have c:=congrArg ι e;simp only[map_add,map_mul,map_pow] at c;have f:=u2o c;have h:=congrArg derivative e;rw[derivative_add,derivative_mul,derivative_X] at h
 have d (Q:F[X]):(Q^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative Q) Q];exact CharTwo.add_self_eq_zero _
 rw[d,d,mul_zero,one_mul,add_zero,zero_add] at h;rw[rationalDerivative,f.2,h,map_pow]
lemma ufR (u v:E):
  rationalDerivative (u+v)=rationalDerivative u+rationalDerivative v:=by
 have a:u+v=(rationalEven u+rationalEven v)^2+Xf*(rationalOdd u+rationalOdd v)^2:=by
  conv_lhs=> rw[utC u,utC v]
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2];ring
 unfold rationalDerivative;rw[(u2o a).2,add_pow_char _ _ 2]
lemma ugO (u v:E):
  rationalDerivative (u*v)=rationalDerivative u*v+u*rationalDerivative v:=by
 let a:=rationalEven u;let b:=rationalOdd u;let c:=rationalEven v;let d:=rationalOdd v
 have g:u*v=(a*c+Xf*b*d)^2+Xf*(a*d+b*c)^2:=by
  have e:u=a^2+Xf*b^2:=utC u;have f:v=c^2+Xf*d^2:=utC v
  conv_lhs=> rw[e,f]
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2];ring
 change (rationalOdd (u*v))^2=b^2*v+u*d^2;rw[(u2o g).2,add_pow_char _ _ 2];have e:u=a^2+Xf*b^2:=utC u;have f:v=c^2+Xf*d^2:=utC v;rw[e,f];linear_combination -CharTwo.two_eq_zero (R:=E)*Xf*b^2*d^2
lemma uv7 (u v:E)(a:v≠0):
  rationalDerivative (u/v)=(rationalDerivative u*v+u*rationalDerivative v)/v^2:=by
 have h:=ugO (u/v) v
 rw[div_mul_cancel₀ u a] at h
 have b:rationalDerivative u*v=rationalDerivative (u/v)*v^2+u*rationalDerivative v:=by
  calc
   _=(rationalDerivative (u/v)*v+(u/v)*rationalDerivative v)*v:=congrArg (· * v) h
   _=_:=by field_simp
 apply (eq_div_iff (pow_ne_zero 2 a)).mpr
 linear_combination -b-CharTwo.two_eq_zero (R:=E)*u*rationalDerivative v
end
section
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
lemma uAk4 (q O:E)(b:O≠0)(a:rationalDerivative (q*O)=0): ∃ L:E,L^2=q/O:=by
 obtain ⟨Z,h⟩:=(uh9 (q*O)).mp a;refine ⟨Z/O,?_⟩;rw[div_pow,← h];field_simp
lemma uASm (v:E):
  ∃ d e:F[X],e≠0∧IsCoprime d e∧v=ι d/ι e:=by
 refine ⟨(ratModel v).num,(ratModel v).denom,(ratModel v).denom_ne_zero,
  (ratModel v).isCoprime_num_denom,?_⟩
 apply ratModel.injective;rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes,RatFunc.num_div_denom]
lemma uBU9 (M:F[X])(lam:F)(l:lam≠0)(q O f L:E)(z:O≠0)(t:q≠0)(j:M.derivative=C lam)(od:rationalDerivative f=O^2)(qd:rationalDerivative (ι M*f)=q^2)(b:L^2=q/O)(o:rationalDerivative L=0):
  ∃ d e Mn:F[X],d≠0∧e≠0∧IsCoprime d e∧L=(ι d/ι e)^2 ∧
   Mn=M*e^8+d^8∧Mn.derivative=C lam*e^8∧Squarefree Mn ∧
   let a:=O/(ι e)^4
   q=a*(ι d)^4∧ι (C lam)*f=a^2*ι Mn:=by
 obtain ⟨root,eq⟩:=(uh9 L).mp o;obtain ⟨d,e,en,cop,rootEq⟩:=uASm root;let Mn:=M*e^8+d^8;let a:=O/(ι e)^4;have s:ι e≠0:=fun h=> en ((IsFractionRing.injective F[X] E) (by simpa using h))
 have le:L=(ι d/ι e)^2:=eq.trans (by rw[rootEq])
 have dn:d≠0:=by
  intro h;have e:=b;rw[le,h,map_zero,zero_div,zero_pow (by decide:2≠0),zero_pow (by decide:2≠0)] at e
  exact div_ne_zero t z e.symm
 have i:q=a*(ι d)^4:=by
  rw[le,← pow_mul] at b;unfold a;rw[div_pow] at b;field_simp at b ⊢;linear_combination -b
 have g (p:F[X]):(p^8).derivative=0:=by
  rw[show (8:ℕ)=4*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^4)) (p^4)]
  exact CharTwo.add_self_eq_zero _
 have c:Mn.derivative=C lam*e^8:=by
  unfold Mn;rw[derivative_add,derivative_mul,g,g,j,mul_zero,add_zero,add_zero]
 have m:IsCoprime Mn e:=by
  obtain ⟨u,v,h⟩:IsCoprime (d^8) e:=cop.pow_left;refine ⟨u,v-u*M*e^7,?_⟩;unfold Mn;linear_combination h
 have n:IsCoprime Mn (C lam):=by
  refine ⟨0,C lam⁻¹,?_⟩;rw[zero_mul,zero_add,← map_mul,inv_mul_cancel₀ l,map_one]
 have squarefree:Squarefree Mn:=by
  apply Separable.squarefree;rw[separable_def,c];exact n.mul_right m.pow_right
 have k:ι (C lam)*f+ι M*O^2=q^2:=by
  rw[← qd,ugO,ufU,j,od]
 have w:ι (C lam)*f=a^2*ι Mn:=by
  rw[i,mul_pow] at k;have r:a*(ι e)^4=O:=div_mul_cancel₀ _ (pow_ne_zero 4 s)
  have y:a^2*(ι e)^8=O^2:=by
   have h:=congrArg (fun x:E=> x^2) r
   simpa only [mul_pow,← pow_mul] using h
  simp only[Mn,map_add,map_mul,map_pow];rw[add_comm (ι M*(ι e)^8)];linear_combination k+ι M*y-CharTwo.two_eq_zero (R:=E)*ι M*a^2*(ι e)^8
 exact ⟨d,e,Mn,dn,en,cop,le,rfl,c,squarefree,i,w⟩
lemma uBU8 (M d e b:F[X])(lam:F)(g:lam≠0)(q O f:E)(n:q≠0)(on:O≠0)(m:f≠0)(l:d≠0)(c:e≠0)(i:M≠0)(x:q^2=ι (C lam)*f+ι M*O^2)(o:q/O=(ι d/ι e)^4)(r:M.natDegree=2097152)(k:b.derivative=C lam*e^8)(w:spatialDegree f<(M.natDegree:ℤ)+2*spatialDegree O):
  d.natDegree=262144+e.natDegree∧8*e.natDegree+1≤ b.natDegree ∧
   spatialDegree q=1048576+spatialDegree O:=by
 have a (p:F[X]) (pn:p≠0):ι p≠0:=fun z=> pn
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 have lc:=a _ (C_ne_zero.mpr g)
 have s:spatialDegree (ι (C lam)*f)<spatialDegree (ι M*O^2):=by
  rw[uc8 lc m,uc8 (a _ i) (pow_ne_zero 2 on),
   spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add,udA on]
  exact w
 have j:=(usV (mul_ne_zero lc m) (mul_ne_zero (a _ i) (pow_ne_zero 2 on)) s).2
 rw[← x,udA n 2,uc8 (a _ i) (pow_ne_zero 2 on),
  spatialDegree_algebraMap,udA on 2,r] at j
 have de:=congrArg spatialDegree o
 rw[ufz n on,udA (div_ne_zero (a _ l) (a _ c)) 4,
  ufz (a _ l) (a _ c),spatialDegree_algebraMap,spatialDegree_algebraMap] at de
 have v:b.derivative≠0:=by rw[k];exact mul_ne_zero (C_ne_zero.mpr g) (pow_ne_zero 8 c)
 have t:0< b.natDegree:=Nat.pos_of_ne_zero (fun h=> v (derivative_of_natDegree_zero h))
 have y:=natDegree_derivative_lt (ne_of_gt t);rw[k,natDegree_mul (C_ne_zero.mpr g) (pow_ne_zero 8 c),natDegree_C,natDegree_pow,zero_add] at y;norm_num at j de ⊢;omega
lemma uBCd (p M:F[X])(k:M≠0)(g:E)(m:g≠0)(j:rationalDerivative (ι p/ι M)=g^2):
  ∃ b:F[X],b≠0∧(p*M).derivative=b^2∧g=ι b/ι M:=by
 obtain ⟨a,b,form⟩:=uAkP (p*M)
 have d (P:F[X]):(P^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative P) P];exact CharTwo.add_self_eq_zero _
 have c:=congrArg derivative form
 rw[derivative_add,derivative_mul (f:=(X:F[X])),derivative_X,d a,d b,
  mul_zero,one_mul,add_zero,zero_add] at c
 have n:ι M≠0:=fun e=> k ((IsFractionRing.injective F[X] E) (by simpa using e))
 have i:ι (p*M).derivative=(ι b)^2:=by rw[c,map_pow]
 have e:g^2=(ι b/ι M)^2:=by
  rw[← j,uv7 _ _ n,ufU,ufU,
   div_pow,← i,derivative_mul,map_add,map_mul,map_mul]
 have id:g=ι b/ι M:=(sq_eq_sq_iff_eq_or_eq_neg.mp e).elim id (fun h=> h.trans (CharTwo.neg_eq _))
 have l:b≠0:=fun e=> m (by rw[id,e,map_zero,zero_div])
 exact ⟨b,l,c,id⟩
lemma uAcv (p M:F[X])(a:M≠0)(g:E)(h:g≠0)(f:rationalDerivative (ι p/ι M)=g^2)(s:Finset F)(j: ∀ x∈s,p.eval x=0)(i: ∀ x∈s,M.eval x=0):
  (s.card:ℤ)≤(M.natDegree:ℤ)+spatialDegree g:=by
 obtain ⟨b,bn,sd,id⟩:=uBCd p M a g h f;have k:ι M≠0:=fun e=> a ((IsFractionRing.injective F[X] E) (by simpa using e))
 have d:ι b≠0:=fun e=> bn ((IsFractionRing.injective F[X] E) (by simpa using e))
 have c (x:F) (hx:x∈s):1≤ b.rootMultiplicity x:=by
  have ev:=congrArg (eval x) sd;rw[derivative_mul,eval_add,eval_mul,eval_mul,eval_pow,j x hx,i x hx,mul_zero,zero_mul,add_zero] at ev;exact (rootMultiplicity_pos bn).mpr (sq_eq_zero_iff.mp ev.symm)
 have l:s.card≤b.natDegree:=by
  have e:=Finset.sum_le_sum c;simp only[Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at e;exact e.trans (uj9 b s)
 rw[id,ufz d k,spatialDegree_algebraMap,spatialDegree_algebraMap];omega
omit [CharP F 2] [PerfectRing F 2] in
lemma uADt (M d e a:F[X])(lam:F)(m:lam≠0)(i:IsCoprime d e)(b:a=M*e^8+d^8)(j:a.derivative=C lam*e^8)(x:F):
  (d.eval x=0→e.eval x≠0∧a.eval x=M.eval x*(e.eval x)^8 ∧
   (M.eval x=0→a.rootMultiplicity x=1)) ∧
  (e.eval x=0→a.eval x≠0):=by
 obtain ⟨u,v,h⟩:=i
 have c: ¬(d.eval x=0∧e.eval x=0):=by
  rintro ⟨hd,he⟩
  have w:=congrArg (eval x) h
  rw[eval_add,eval_mul,eval_mul,eval_one,hd,he,mul_zero,mul_zero,add_zero] at w
  exact zero_ne_one w
 constructor
 ·intro hd
  have he:e.eval x≠0:=fun e=> c ⟨hd,e⟩
  have ev:a.eval x=M.eval x*(e.eval x)^8:=by
   rw[b,eval_add,eval_mul,eval_pow,eval_pow,hd,zero_pow (by decide:8≠0),add_zero]
  refine ⟨he,ev,?_⟩
  intro l
  have g:a.derivative.eval x≠0:=by
   rw[j,eval_mul,eval_C,eval_pow]
   exact mul_ne_zero m (pow_ne_zero 8 he)
  have f:a.derivative≠0:=fun z=> g (by simp[z])
  have mp:a≠0:=fun z=> f (by rw[z,derivative_zero])
  have n:=(rootMultiplicity_pos mp).mpr (show a.eval x=0 by rw[ev,l,zero_mul])
  have k:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero a x f
  rw[rootMultiplicity_eq_zero g] at k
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
lemma u4G (x:F)(P:F[X])(l:P≠0):
  let m:=P.rootMultiplicity x
  (m % 2=1→P.derivative≠0∧P.derivative.rootMultiplicity x=m-1) ∧
  (m % 2=0→(X-C x)^m∣P.derivative):=by
 let z:=X-C x
 let m:=P.rootMultiplicity x
 obtain ⟨U,hU,hnot⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P l x
 change P=z^m*U at hU
 have o: ¬ z∣U:=hnot
 have p:U.eval x≠0:=fun h=> o (dvd_iff_isRoot.mpr h)
 have zd:z.derivative=1:=by simp[z,derivative_sub]
 have d:P.derivative=(m:F[X])*z^(m-1)*U+z^m*U.derivative:=by
  rw[hU,derivative_mul,derivative_pow,zd,mul_one,map_natCast]
 refine ⟨?_,?_⟩
 ·intro k
  have j:m%2=1:=k
  have q:0 < m:=by omega
  have b:(m:F[X])=1:=by rw[CharP.cast_eq_mod (F[X]) 2,j,Nat.cast_one]
  let T:=U+z*U.derivative
  have f:T.eval x≠0:=by simpa [T,z] using p
  have n:T≠0:=fun h=> f (by simp[h])
  have a:P.derivative=z^(m-1)*T:=by
   rw[d,b,one_mul,show z^m=z^(m-1)*z by rw[← pow_succ];congr 1;omega]
   dsimp only[T]
   ring
  have c:=mul_ne_zero (pow_ne_zero (m-1) (X_sub_C_ne_zero x)) n
  refine ⟨a ▸ c,?_⟩
  have e:=(le_rootMultiplicity_iff (a ▸ c)).mpr (show z^(m-1)∣P.derivative from
   ⟨T,a⟩)
  have g: ¬ z^m∣P.derivative:=by
   intro dv
   rw[a,show z^m=z^(m-1)*z by rw[← pow_succ];congr 1;omega] at dv
   exact (fun h=> f (dvd_iff_isRoot.mp h))
    ((mul_dvd_mul_iff_left (pow_ne_zero (m-1) (X_sub_C_ne_zero x))).mp dv)
  have top: ¬ m≤P.derivative.rootMultiplicity x:=
   fun h=> g ((le_rootMultiplicity_iff (a ▸ c)).mp h)
  change m-1≤P.derivative.rootMultiplicity x at e
  change P.derivative.rootMultiplicity x=m-1
  omega
 ·intro i
  have b:(m:F[X])=0:=by rw[CharP.cast_eq_mod (F[X]) 2,i,Nat.cast_zero]
  rw[d,b,zero_mul,zero_mul,zero_add]
  exact dvd_mul_right _ _
lemma uAc0 (x:F)(P:F[X])(a:P≠0)(c:P.derivative≠0):
  let m:=(P.rootMultiplicity x:ℤ)
  let d:=(P.derivative.rootMultiplicity x:ℤ)
  m-m%2≤d∧(m%2=1→d=m-1):=by
 obtain ⟨odd,even⟩:=u4G x P a
 dsimp only at odd even ⊢
 by_cases h:P.rootMultiplicity x % 2=1
 ·have e:=(odd h).2
  omega
 ·have e:P.rootMultiplicity x % 2=0:=by omega
  have b:=(le_rootMultiplicity_iff c).mpr (even e)
  omega
lemma uCBg (x y:F)(B:E[X])(g:B≠0):
  ∃ Y:F[X],Y.derivative=0∧(X-C x)^8∣Y-C y∧B.eval (ι Y)≠0:=by
 let z:=X-C x
 let Y (j:ℕ):=C y+z^(8*(j+1))
 have d:Function.Injective (fun j=> ι (Y j)):=by
  intro j k he
  have e:=(IsFractionRing.injective F[X] E) he
  change C y+z^(8*(j+1))=C y+z^(8*(k+1)) at e
  have deg:=congrArg natDegree (add_left_cancel e)
  rw[natDegree_pow,natDegree_pow,show z.natDegree=1 from natDegree_X_sub_C x] at deg
  omega
 have b: ∃ j,B.eval (ι (Y j))≠0:=by
  by_contra! h
  have c:Set.Finite {x:E | B.IsRoot x}:=finite_setOfPred_isRoot g
  have a:Set.range (fun j=> ι (Y j)) ⊆ {x:E | B.IsRoot x}:=by
   rintro _ ⟨j,rfl⟩
   exact h j
  exact (Set.infinite_range_of_injective d) (c.subset a)
 obtain ⟨j,hj⟩:=b
 refine ⟨Y j,?_,?_,hj⟩
 ·have e:z^(8*(j+1))=(z^(4*(j+1)))^2:=by rw[← pow_mul];congr 1;omega
  change (C y+z^(8*(j+1))).derivative=0
  rw[e,derivative_add,derivative_C,derivative_pow]
  have f:((2:ℕ):F)=0:=CharP.cast_eq_zero _ 2
  rw[f,map_zero,zero_mul,zero_mul,zero_add]
 ·change z^8∣C y+z^(8*(j+1))-C y
  rw[add_sub_cancel_left]
  exact pow_dvd_pow _ (by omega)
lemma uw6 (x:F)(A C U δ P:F[X])(b c:ℕ)(d:U≠0)(δn:δ≠0)(a:P≠0)(n:P^2=(A*C).derivative)(k:(X-Polynomial.C x)^b*δ∣(A*U).derivative)(l:(X-Polynomial.C x)^c*δ∣(C*U).derivative):
  min ((A.rootMultiplicity x:ℤ)+c) ((C.rootMultiplicity x:ℤ)+b) ≤
   2*(P.rootMultiplicity x:ℤ)+ord x (ι U/ι δ):=by
 let z:=X-Polynomial.C x;let m:=min (A.rootMultiplicity x+c) (C.rootMultiplicity x+b)
 have wr:P^2*U=A*(C*U).derivative+C*(A*U).derivative:=by
  rw[n,derivative_mul,derivative_mul,derivative_mul];linear_combination -CharTwo.two_eq_zero (R:=F[X])*A*C*U.derivative
 have d₁:z^(A.rootMultiplicity x+c)*δ∣A*(C*U).derivative:=by
  simpa only [pow_add,mul_assoc] using mul_dvd_mul (pow_rootMultiplicity_dvd A x) l
 have d₂:z^(C.rootMultiplicity x+b)*δ∣C*(A*U).derivative:=by
  simpa only [pow_add,mul_assoc] using mul_dvd_mul (pow_rootMultiplicity_dvd C x) k
 have f:z^m*δ∣A*(C*U).derivative:=
  (mul_dvd_mul_right (pow_dvd_pow z (min_le_left _ _)) δ).trans d₁
 have g:z^m*δ∣C*(A*U).derivative:=
  (mul_dvd_mul_right (pow_dvd_pow z (min_le_right _ _)) δ).trans d₂
 obtain ⟨J,eq⟩:z^m*δ∣P^2*U:=by rw[wr];exact dvd_add f g
 have j:=right_ne_zero_of_mul (eq ▸ mul_ne_zero (pow_ne_zero 2 a) d);have e:z≠0:=X_sub_C_ne_zero _;have h:=congrArg (Polynomial.rootMultiplicity x) eq
 have p2:(P^2).rootMultiplicity x=2*P.rootMultiplicity x:=by
  rw[pow_two,rootMultiplicity_mul (mul_ne_zero a a),two_mul]
 have i:(z^m).rootMultiplicity x=m:=rootMultiplicity_X_sub_C_pow x m
 rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 a) d),p2,
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ e) δn) j),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ e) δn),i] at h
 rw[uo4 x d δn];dsimp only[m] at h;omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
inductive OddChargeSite
 | exterior | zero | tangent | finite | regularTwo | exceptionalTwo | three
namespace OddChargeSite
end OddChargeSite
end
section
open Polynomial
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
lemma uDLt (a b c p q r y:F[X])(p2:p^2=(a*c).derivative)(g:q^2=(a*b).derivative)(j:r^2=(b*c).derivative):
  let h:=a*y^4+b*y^2+c
  (p+q*y)^2=(a*h).derivative∧(r+q*y^2)^2=(b*h).derivative:=by
 dsimp only
 have d (P:F[X]):(P^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative P) P]
  exact CharTwo.add_self_eq_zero _
 have i (P:F[X]):(P^4).derivative=0:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,d]
 constructor
 ·rw[add_pow_char _ _ 2,mul_pow,p2,g]
  have e:a*(a*y^4+b*y^2+c)=(a*y^2)^2+(a*b)*y^2+a*c:=by ring
  rw[e,derivative_add,derivative_add,d,derivative_mul (f:=a*b),
   d,mul_zero,add_zero,zero_add]
  ring
 ·rw[add_pow_char _ _ 2,mul_pow,j,g]
  have e:b*(a*y^4+b*y^2+c)=(a*b)*y^4+(b*y)^2+b*c:=by ring
  rw[e,derivative_add,derivative_add,d,derivative_mul (f:=a*b),
   i,mul_zero,add_zero,add_zero,← pow_mul y]
  ring
lemma uATL (x y:F)(a b c p q r v:E)(g:a≠0)(d:q≠0):
  ∃ Y:F[X],Y.derivative=0∧(X-C x)^8∣Y-C y ∧
   v+ι Y≠0∧a*(ι Y)^4+b*(ι Y)^2+c≠0∧p+q*ι Y≠0∧r+q*(ι Y)^2≠0:=by
 let U:E[X]:=X+C v;let H:E[X]:=C a*X^4+C b*X^2+C c;let P:E[X]:=C q*X^1+C p;let R:E[X]:=C q*X^2+C r
 have un:U≠0:=by
  intro h;have e:=congrArg (fun f:E[X]=> f.coeff 1) h
  simpa [U] using e
 have i:H≠0:=by
  intro h;have e:=congrArg (fun f:E[X]=> f.coeff 4) h
  exact g (by simpa [H,coeff_C_mul_X_pow] using e)
 have j:P≠0:=by
  intro h;have e:=congrArg (fun f:E[X]=> f.coeff 1) h
  exact d (by
   simpa only [P,coeff_add,coeff_C_mul_X_pow,if_pos rfl,coeff_C,if_neg (by decide:(1:ℕ)≠0),
    ite_true,add_zero,coeff_zero] using e)
 have k:R≠0:=by
  intro h;have e:=congrArg (fun f:E[X]=> f.coeff 2) h
  exact d (by simpa [R,coeff_C_mul_X_pow] using e)
 obtain ⟨Y,dy,jets,ne⟩:=uCBg x y (U*H*P*R)
  (mul_ne_zero (mul_ne_zero (mul_ne_zero un i) j) k)
 refine ⟨Y,dy,jets,?_⟩;simp only[U,H,P,R,eval_mul,eval_add,eval_pow,eval_X,eval_C] at ne
 exact ⟨by simpa only [add_comm] using left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ne)),
  right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ne)),
  by simpa only [add_comm,pow_one] using right_ne_zero_of_mul (left_ne_zero_of_mul ne),
  by simpa only [add_comm] using right_ne_zero_of_mul ne⟩
lemma uAWM (a b c p q r:F[X])(p2:p^2=(a*c).derivative)(d:q^2=(a*b).derivative)(e:r^2=(b*c).derivative):
  a*r^2+b*p^2+c*q^2=0:=by
 rw[p2,d,e,derivative_mul,derivative_mul,derivative_mul]
 linear_combination CharTwo.two_eq_zero (R:=F[X]) *
  (a*derivative b*c+a*b*derivative c+b*derivative a*c)
