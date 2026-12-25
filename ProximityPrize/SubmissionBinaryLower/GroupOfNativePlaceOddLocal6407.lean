import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Order.Ring.Int
set_option linter.all false




set_option Elab.async false
section
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial
open scoped BigOperators
variable {F:Type*} [Field F]
noncomputable section
abbrev ratModel:FractionRing F[X] ≃ₐ[F[X]] RatFunc F:=
 FractionRing.algEquiv F[X] (RatFunc F)
private theorem ratModel_ne_zero {v:FractionRing F[X]} (hv:v≠0):ratModel v≠0:=
 (_root_.map_ne_zero ratModel).mpr hv
private theorem one_mult (x:F):(1:F[X]).rootMultiplicity x=0:=by
 rw[← C_1,rootMultiplicity_C]
def ord (x:F) (v:FractionRing F[X]):ℤ:=
 ((ratModel v).num.rootMultiplicity x:ℤ)-(ratModel v).denom.rootMultiplicity x
theorem ord_eq_of_fraction {x:F} {v:FractionRing F[X]} {p q:F[X]}
  (hp:p≠0) (hq:q≠0)
  (hv:v=algebraMap F[X] _ p/algebraMap F[X] _ q):
  ord x v=(p.rootMultiplicity x:ℤ)-q.rootMultiplicity x:=by
 let R:=ratModel v
 have e:R=algebraMap F[X] _ p/algebraMap F[X] _ q:=by
  rw[show R=ratModel v from rfl,hv,map_div₀]
  simp
 have rn:R≠0:=by
  rw[e]
  exact div_ne_zero (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)
 have h:=congrArg (Polynomial.rootMultiplicity x)
  ((RatFunc.num_mul_eq_mul_denom_iff hq).mpr e)
 rw[rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero rn) hq),
  rootMultiplicity_mul (mul_ne_zero hp R.denom_ne_zero)] at h
 change (R.num.rootMultiplicity x:ℤ)-R.denom.rootMultiplicity x=_
 omega
theorem ord_fraction (x:F) {p q:F[X]} (hp:p≠0) (hq:q≠0):
  ord x (algebraMap F[X] _ p/algebraMap F[X] _ q) =
   (p.rootMultiplicity x:ℤ)-q.rootMultiplicity x:=
 ord_eq_of_fraction hp hq rfl
@[simp] theorem ord_algebraMap (x:F) (p:F[X]):
  ord x (algebraMap F[X] _ p)=p.rootMultiplicity x:=by
 unfold ord
 rw[AlgEquiv.commutes,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,one_mult]
 simp
@[simp] theorem ord_one (x:F):ord x (1:FractionRing F[X])=0:=by
 rw[← map_one (algebraMap F[X] (FractionRing F[X])),ord_algebraMap]
 rw[one_mult,Nat.cast_zero]
theorem ord_mul (x:F) {v w:FractionRing F[X]} (hv:v≠0) (hw:w≠0):
  ord x (v*w)=ord x v+ord x w:=by
 let V:=ratModel v
 let W:=ratModel w
 have vn:=RatFunc.num_ne_zero (ratModel_ne_zero hv)
 have wn:=RatFunc.num_ne_zero (ratModel_ne_zero hw)
 have vwn:=RatFunc.num_ne_zero (ratModel_ne_zero (mul_ne_zero hv hw))
 have e:=congrArg (Polynomial.rootMultiplicity x) (RatFunc.num_denom_mul V W)
 have evw:ratModel (v*w)=V*W:=map_mul ratModel v w
 rw[evw] at vwn
 rw[rootMultiplicity_mul (mul_ne_zero vwn (mul_ne_zero V.denom_ne_zero W.denom_ne_zero)),
  rootMultiplicity_mul (mul_ne_zero V.denom_ne_zero W.denom_ne_zero),
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero vn wn) (V*W).denom_ne_zero),
  rootMultiplicity_mul (mul_ne_zero vn wn)] at e
 unfold ord
 rw[evw]
 change ((V*W).num.rootMultiplicity x:ℤ)-(V*W).denom.rootMultiplicity x =
  ((V.num.rootMultiplicity x:ℤ)-V.denom.rootMultiplicity x) +
  ((W.num.rootMultiplicity x:ℤ)-W.denom.rootMultiplicity x)
 dsimp only[V,W] at e ⊢
 omega
theorem ord_pow (x:F) {v:FractionRing F[X]} (hv:v≠0) (n:ℕ):
  ord x (v^n)=n*ord x v:=by
 induction n with
 | zero=> simp
 | succ n ih=>
   rw[pow_succ,ord_mul x (pow_ne_zero n hv) hv,ih,Nat.cast_succ,add_mul,one_mul]
theorem ord_div (x:F) {v w:FractionRing F[X]} (hv:v≠0) (hw:w≠0):
  ord x (v/w)=ord x v-ord x w:=by
 have e:=ord_mul x (div_ne_zero hv hw) hw
 rw[div_mul_cancel₀ v hw] at e
 omega
theorem min_le_ord_add (x:F) {v w:FractionRing F[X]}
  (hv:v≠0) (hw:w≠0) (hs:v+w≠0):
  min (ord x v) (ord x w)≤ord x (v+w):=by
 let V:=ratModel v
 let W:=ratModel w
 have vn:=RatFunc.num_ne_zero (ratModel_ne_zero hv)
 have wn:=RatFunc.num_ne_zero (ratModel_ne_zero hw)
 have evw:ratModel (v+w)=V+W:=map_add ratModel v w
 have vsn:V+W≠0:=evw ▸ ratModel_ne_zero hs
 let p:=V.num*W.denom
 let q:=V.denom*W.num
 have hp:p≠0:=mul_ne_zero vn W.denom_ne_zero
 have hq:q≠0:=mul_ne_zero V.denom_ne_zero wn
 have h:=rootMultiplicity_add x (RatFunc.num_mul_denom_add_denom_mul_num_ne_zero vsn)
 have e:=congrArg (Polynomial.rootMultiplicity x) (RatFunc.num_denom_add V W)
 rw[rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero vsn)
   (mul_ne_zero V.denom_ne_zero W.denom_ne_zero)),
  rootMultiplicity_mul (mul_ne_zero V.denom_ne_zero W.denom_ne_zero),
  rootMultiplicity_mul (mul_ne_zero (RatFunc.num_mul_denom_add_denom_mul_num_ne_zero vsn)
   (V+W).denom_ne_zero)] at e
 rw[rootMultiplicity_mul hp,rootMultiplicity_mul hq] at h
 unfold ord
 rw[evw]
 change min ((V.num.rootMultiplicity x:ℤ)-V.denom.rootMultiplicity x)
  ((W.num.rootMultiplicity x:ℤ)-W.denom.rootMultiplicity x) ≤
  ((V+W).num.rootMultiplicity x:ℤ)-(V+W).denom.rootMultiplicity x
 omega
theorem ord_neg (x:F) {v:FractionRing F[X]} (hv:v≠0):
  ord x (-v)=ord x v:=by
 obtain ⟨p,q,hq,hvq⟩:=IsFractionRing.div_surjective F[X] v
 have hp:p≠0:=fun z=> hv (by rw[← hvq,z,map_zero,zero_div])
 have hn:=nonZeroDivisors.ne_zero hq
 have e: -v=algebraMap F[X] (FractionRing F[X]) (-p)/algebraMap F[X] _ q:=by
  rw[← hvq,map_neg,neg_div]
 have un:C (-1:F)≠0:=C_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)
 rw[ord_eq_of_fraction (neg_ne_zero.mpr hp) hn e,ord_eq_of_fraction hp hn hvq.symm,
  show -p=C (-1:F)*p by simp,rootMultiplicity_mul (mul_ne_zero un hp),
  rootMultiplicity_C,zero_add]
theorem ord_add_of_lt (x:F) {v w:FractionRing F[X]}
  (hv:v≠0) (hw:w≠0) (h:ord x v<ord x w):
  v+w≠0∧ord x (v+w)=ord x v:=by
 have hn:v+w≠0:=by
  intro hz
  have e:=eq_neg_of_add_eq_zero_left hz
  rw[e,ord_neg x hw] at h
  exact (lt_irrefl _ h)
 refine ⟨hn,le_antisymm ?_ (by simpa [min_eq_left h.le] using min_le_ord_add x hv hw hn)⟩
 have e:=min_le_ord_add x hn (neg_ne_zero.mpr hw)
  (show v+w + -w≠0 by simpa using hv)
 rw[ord_neg x hw,add_neg_cancel_right] at e
 omega
theorem ord_triangle_of_add (x:F) {u v w:FractionRing F[X]}
  (hu:u≠0) (hv:v≠0) (hw:w≠0) (e:u+v=w):
  min (ord x u) (ord x v)≤ord x w∧min (ord x u) (ord x w)≤ord x v ∧
   min (ord x v) (ord x w)≤ord x u:=by
 have e₁:w + -u=v:=by rw[← e];ring
 have e₂:w + -v=u:=by rw[← e];ring
 refine ⟨?_, ?_, ?_⟩
 ·simpa only [e] using min_le_ord_add x hu hv (e.symm ▸ hw)
 ·simpa only [e₁,ord_neg x hu,min_comm] using
   min_le_ord_add x hw (neg_ne_zero.mpr hu) (e₁.symm ▸ hv)
 ·simpa only [e₂,ord_neg x hv,min_comm] using
   min_le_ord_add x hw (neg_ne_zero.mpr hv) (e₂.symm ▸ hu)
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
theorem ord_extend (x:F) (v:FractionRing F[X]) (hv:v≠0):
  ord (f x) (extend f v)=ord x v:=by
 obtain ⟨p,q,hq,hvq⟩:=IsFractionRing.div_surjective F[X] v
 have hp:p≠0:=fun z=> hv (by rw[← hvq,z,map_zero,zero_div])
 have hn:=nonZeroDivisors.ne_zero hq
 have pL:p.map f≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr hp
 have qL:q.map f≠0:=(Polynomial.map_ne_zero_iff f.injective).mpr hn
 rw[← hvq,map_div₀,extend_algebraMap,extend_algebraMap,ord_fraction _ pL qL,
  ord_fraction _ hp hn,← eq_rootMultiplicity_map f.injective,← eq_rootMultiplicity_map f.injective]
end Extension
open scoped Classical in
theorem sum_multiplicities_le_degree (p:F[X]) (s:Finset F):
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
theorem sum_multiplicities_eq_degree [IsAlgClosed F] (p:F[X]) (s:Finset F)
  (hs:p.roots.toFinset ⊆ s):(∑ x∈s,p.rootMultiplicity x)=p.natDegree:=by
 simp only[← count_roots]
 rw[Multiset.sum_count_eq_card (fun x hx=> hs (Multiset.mem_toFinset.mpr hx)),
  IsAlgClosed.card_roots_eq_natDegree]
open scoped Classical in
theorem sum_ord_eq_intDegree [IsAlgClosed F] (v:FractionRing F[X]) (s:Finset F)
  (hn:(ratModel v).num.roots.toFinset ⊆ s)
  (hd:(ratModel v).denom.roots.toFinset ⊆ s):
  (∑ x∈s,ord x v)=(ratModel v).intDegree:=by
 simp only[ord,Finset.sum_sub_distrib,← Nat.cast_sum,
  sum_multiplicities_eq_degree _ _ hn,sum_multiplicities_eq_degree _ _ hd,RatFunc.intDegree]
theorem sum_pos_ord_le_num_degree (v:FractionRing F[X]) (s:Finset F):
  (∑ x∈s,(ord x v).toNat)≤(ratModel v).num.natDegree:=by
 refine (Finset.sum_le_sum ?_).trans (sum_multiplicities_le_degree _ _)
 intro x _
 unfold ord
 omega
private theorem reduced_orders (x:F) (v:FractionRing F[X]):
  (ratModel v).num.rootMultiplicity x=0∨(ratModel v).denom.rootMultiplicity x=0:=by
 by_cases h:v=0
 ·left
  simp[h]
 let R:=ratModel v
 by_contra! pos
 have hn:X-C x∣R.num:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff (RatFunc.num_ne_zero (ratModel_ne_zero h))]
  exact Nat.pos_of_ne_zero pos.1
 have hd:X-C x∣R.denom:=by
  rw[← pow_one (X-C x),← le_rootMultiplicity_iff R.denom_ne_zero]
  exact Nat.pos_of_ne_zero pos.2
 exact (irreducible_X_sub_C x).not_isUnit (R.isCoprime_num_denom.isUnit_of_dvd' hn hd)
theorem neg_ord_eq_denom_mult (x:F) (v:FractionRing F[X]):
  (-ord x v).toNat=(ratModel v).denom.rootMultiplicity x:=by
 have h:=reduced_orders x v
 unfold ord
 omega
open scoped Classical in
theorem sum_neg_ord_eq_denom_degree [IsAlgClosed F] (v:FractionRing F[X]) (s:Finset F)
  (hd:(ratModel v).denom.roots.toFinset ⊆ s):
  (∑ x∈s,(-ord x v).toNat)=(ratModel v).denom.natDegree:=by
 simpa only [neg_ord_eq_denom_mult] using sum_multiplicities_eq_degree (ratModel v).denom s hd
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial
open scoped BigOperators
variable {F:Type*} [Field F]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
noncomputable abbrev spatialDegree (v:E):ℤ:=(ratModel v).intDegree
@[simp] theorem spatialDegree_algebraMap (p:F[X]):spatialDegree (ι p)=p.natDegree:=by
 rw[spatialDegree,AlgEquiv.commutes,RatFunc.intDegree_polynomial]
theorem spatialDegree_mul {u v:E} (un:u≠0) (vn:v≠0):
  spatialDegree (u*v)=spatialDegree u+spatialDegree v:=by
 rw[spatialDegree,map_mul,RatFunc.intDegree_mul ((_root_.map_ne_zero ratModel).mpr un)
  ((_root_.map_ne_zero ratModel).mpr vn)]
theorem spatialDegree_div {u v:E} (un:u≠0) (vn:v≠0):
  spatialDegree (u/v)=spatialDegree u-spatialDegree v:=by
 rw[spatialDegree,map_div₀,RatFunc.intDegree_div ((_root_.map_ne_zero ratModel).mpr un)
  ((_root_.map_ne_zero ratModel).mpr vn)]
theorem spatialDegree_pow {u:E} (un:u≠0) (n:ℕ):
  spatialDegree (u^n)=n*spatialDegree u:=by
 induction n with
 | zero=> simp[spatialDegree]
 | succ n ih=>
   rw[pow_succ,spatialDegree_mul (pow_ne_zero n un) un,ih,Nat.cast_succ,add_mul,one_mul]
theorem spatialDegree_add_le {u v:E} (hn:u+v≠0):
  spatialDegree (u+v)≤ max (spatialDegree u) (spatialDegree v):=by
 have h:=(_root_.map_ne_zero ratModel).mpr hn
 rw[map_add] at h
 simpa only [spatialDegree,map_add] using RatFunc.intDegree_add_le h
theorem spatialDegree_add_of_lt {u v:E} (_un:u≠0) (vn:v≠0)
  (h:spatialDegree u<spatialDegree v):
  u+v≠0∧spatialDegree (u+v)=spatialDegree v:=by
 have neg (z:E):spatialDegree (-z)=spatialDegree z:=by simp[spatialDegree]
 have hn:u+v≠0:=by
  intro e
  rw[eq_neg_of_add_eq_zero_left e,neg] at h
  exact (lt_irrefl _ h)
 refine ⟨hn,le_antisymm ?_ ?_⟩
 ·simpa only [max_eq_right h.le] using spatialDegree_add_le hn
 ·have e:u+v+-u=v:=by ring
  have m:=spatialDegree_add_le (e.symm ▸ vn)
  rw[e,neg] at m
  omega
theorem spatialDegree_extend {L:Type*} [Field L] (f:F →+* L) (u:E) (un:u≠0):
  spatialDegree (extend f u)=spatialDegree u:=by
 obtain ⟨p,q,qn,repr⟩:=IsFractionRing.div_surjective F[X] u
 have qne:=nonZeroDivisors.ne_zero qn
 have pne:p≠0:=fun z=> un (by rw[←repr,z,map_zero,zero_div])
 have pn':=(Polynomial.map_ne_zero_iff f.injective).mpr pne
 have qn':=(Polynomial.map_ne_zero_iff f.injective).mpr qne
 have nz₁ (p:F[X]) (pn:p≠0):ι p≠0:=
  fun z=> pn ((IsFractionRing.injective F[X] E) (by simpa using z))
 have nz₂ (p:L[X]) (pn:p≠0):(algebraMap L[X] (FractionRing L[X])) p≠0:=
  fun z=> pn ((IsFractionRing.injective L[X] (FractionRing L[X])) (by simpa using z))
 rw[←repr,map_div₀,extend_algebraMap,extend_algebraMap,
  spatialDegree_div (nz₂ _ pn') (nz₂ _ qn'),spatialDegree_div (nz₁ _ pne) (nz₁ _ qne),
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  natDegree_map_eq_of_injective f.injective,natDegree_map_eq_of_injective f.injective]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial
section
set_option maxHeartbeats 1200000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "Xf" => (ι (X : F[X]))
theorem polynomial_square_parity (P:F[X]): ∃ A B:F[X],P=A^2+X*B^2:=by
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
theorem rational_square_parity (u:E): ∃ A B:E,u=A^2+Xf*B^2:=by
 obtain ⟨p,q,hq,repr⟩:=IsFractionRing.div_surjective F[X] u
 obtain ⟨a,b,form⟩:=polynomial_square_parity (p*q)
 have qn:ι q≠0:=fun z=> nonZeroDivisors.ne_zero hq
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 refine ⟨ι a/ι q,ι b/ι q,?_⟩
 have fieldForm:=congrArg ι form
 simp only[map_mul,map_add,map_pow] at fieldForm
 rw[←repr]
 field_simp
 linear_combination fieldForm
private theorem ord_Xf:ord (0:F) Xf=1:=by
 rw[ord_algebraMap]
 have e:=rootMultiplicity_X_sub_C_self (x:=(0:F))
 simpa only [map_zero,sub_zero,Nat.cast_one] using congrArg (fun n:ℕ=> (n:ℤ)) e
theorem rational_square_parity_unique {a b c d:E} (h:a^2+Xf*b^2=c^2+Xf*d^2):
  a=c∧b=d:=by
 have two:(2:E)=0:=CharTwo.two_eq_zero
 have e:(a+c)^2=Xf*(b+d)^2:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination h+two*(c^2-Xf*b^2)
 have hx:Xf≠0:=fun z=> X_ne_zero ((IsFractionRing.injective F[X] E) (by simpa using z))
 by_cases hd:b+d=0
 ·rw[hd,zero_pow (by decide:2≠0),mul_zero] at e
  exact ⟨(eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp e)).trans (CharTwo.neg_eq _),
   (eq_neg_of_add_eq_zero_left hd).trans (CharTwo.neg_eq _)⟩
 have hn:a+c≠0:=fun z=> mul_ne_zero hx (pow_ne_zero 2 hd) (by rw[←e,z,zero_pow (by decide)])
 have eo:=congrArg (ord (0:F)) e
 rw[ord_pow _ hn,ord_mul _ hx (pow_ne_zero 2 hd),ord_pow _ hd,ord_Xf] at eo
 omega
noncomputable def rationalEven (u:E):E:=(rational_square_parity u).choose
noncomputable def rationalOdd (u:E):E:=(rational_square_parity u).choose_spec.choose
theorem rational_even_add_odd (u:E):u=(rationalEven u)^2+Xf*(rationalOdd u)^2:=
 (rational_square_parity u).choose_spec.choose_spec
theorem rational_parts_of_form {u a b:E} (form:u=a^2+Xf*b^2):
  rationalEven u=a∧rationalOdd u=b:=
 rational_square_parity_unique ((rational_even_add_odd u).symm.trans form)
noncomputable def rationalDerivative (u:E):E:=(rationalOdd u)^2
theorem rational_derivative_eq_zero_iff_square (u:E):
  rationalDerivative u=0↔∃ v:E,u=v^2:=by
 constructor
 ·intro flat
  have h:=rational_even_add_odd u
  change (rationalOdd u)^2=0 at flat
  exact ⟨rationalEven u,by simpa only [flat,mul_zero,add_zero] using h⟩
 ·rintro ⟨v,e⟩
  have parts:=rational_parts_of_form (a:=v) (b:=0) (by simpa using e)
  simp[rationalDerivative,parts.2]
theorem rationalDerivative_algebraMap (P:F[X]):rationalDerivative (ι P)=ι P.derivative:=by
 obtain ⟨a,b,e⟩:=polynomial_square_parity P
 have form:=congrArg ι e
 simp only[map_add,map_mul,map_pow] at form
 have parts:=rational_parts_of_form form
 have h:=congrArg derivative e
 rw[derivative_add,derivative_mul,derivative_X] at h
 have sq (Q:F[X]):(Q^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative Q) Q]
  exact CharTwo.add_self_eq_zero _
 rw[sq,sq,mul_zero,one_mul,add_zero,zero_add] at h
 rw[rationalDerivative,parts.2,h,map_pow]
theorem rationalDerivative_add (u v:E):
  rationalDerivative (u+v)=rationalDerivative u+rationalDerivative v:=by
 have form:u+v=(rationalEven u+rationalEven v)^2+Xf*(rationalOdd u+rationalOdd v)^2:=by
  conv_lhs=> rw[rational_even_add_odd u,rational_even_add_odd v]
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  ring
 unfold rationalDerivative
 rw[(rational_parts_of_form form).2,add_pow_char _ _ 2]
theorem rationalDerivative_mul (u v:E):
  rationalDerivative (u*v)=rationalDerivative u*v+u*rationalDerivative v:=by
 let a:=rationalEven u
 let b:=rationalOdd u
 let c:=rationalEven v
 let d:=rationalOdd v
 have form:u*v=(a*c+Xf*b*d)^2+Xf*(a*d+b*c)^2:=by
  have eu:u=a^2+Xf*b^2:=rational_even_add_odd u
  have ev:v=c^2+Xf*d^2:=rational_even_add_odd v
  conv_lhs=> rw[eu,ev]
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  ring
 change (rationalOdd (u*v))^2=b^2*v+u*d^2
 rw[(rational_parts_of_form form).2,add_pow_char _ _ 2]
 have eu:u=a^2+Xf*b^2:=rational_even_add_odd u
 have ev:v=c^2+Xf*d^2:=rational_even_add_odd v
 rw[eu,ev]
 linear_combination -CharTwo.two_eq_zero (R:=E)*Xf*b^2*d^2
theorem rationalDerivative_div (u v:E) (vn:v≠0):
  rationalDerivative (u/v)=(rationalDerivative u*v+u*rationalDerivative v)/v^2:=by
 have h:=rationalDerivative_mul (u/v) v
 rw[div_mul_cancel₀ u vn] at h
 have eq:rationalDerivative u*v=rationalDerivative (u/v)*v^2+u*rationalDerivative v:=by
  calc
   _=(rationalDerivative (u/v)*v+(u/v)*rationalDerivative v)*v:=congrArg (· * v) h
   _=_:=by field_simp
 apply (eq_div_iff (pow_ne_zero 2 vn)).mpr
 linear_combination -eq-CharTwo.two_eq_zero (R:=E)*u*rationalDerivative v
end
section
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
theorem ratio_square_of_flat_product (q O:E) (On:O≠0)
  (flat:rationalDerivative (q*O)=0): ∃ L:E,L^2=q/O:=by
 obtain ⟨Z,h⟩:=(rational_derivative_eq_zero_iff_square (q*O)).mp flat
 refine ⟨Z/O,?_⟩
 rw[div_pow,← h]
 field_simp
theorem common_fraction_representation (v:E):
  ∃ d e:F[X],e≠0∧IsCoprime d e∧v=ι d/ι e:=by
 refine ⟨(ratModel v).num,(ratModel v).denom,(ratModel v).denom_ne_zero,
  (ratModel v).isCoprime_num_denom,?_⟩
 apply ratModel.injective
 rw[map_div₀,AlgEquiv.commutes,AlgEquiv.commutes,RatFunc.num_div_denom]
theorem beta_denominator_normal_form (M:F[X]) (lam:F) (lam_ne:lam≠0)
  (q O f L:E) (On:O≠0) (qne:q≠0)
  (md:M.derivative=C lam)
  (od:rationalDerivative f=O^2)
  (qd:rationalDerivative (ι M*f)=q^2)
  (ratio:L^2=q/O) (flat:rationalDerivative L=0):
  ∃ d e Mn:F[X],d≠0∧e≠0∧IsCoprime d e∧L=(ι d/ι e)^2 ∧
   Mn=M*e^8+d^8∧Mn.derivative=C lam*e^8∧Squarefree Mn ∧
   let f₁:=O/(ι e)^4
   q=f₁*(ι d)^4∧ι (C lam)*f=f₁^2*ι Mn:=by
 obtain ⟨root,eq⟩:=(rational_derivative_eq_zero_iff_square L).mp flat
 obtain ⟨d,e,en,cop,rootEq⟩:=common_fraction_representation root
 let Mn:=M*e^8+d^8
 let f₁:=O/(ι e)^4
 have en':ι e≠0:=fun h=> en ((IsFractionRing.injective F[X] E) (by simpa using h))
 have le:L=(ι d/ι e)^2:=eq.trans (by rw[rootEq])
 have dn:d≠0:=by
  intro h
  have e:=ratio
  rw[le,h,map_zero,zero_div,zero_pow (by decide:2≠0),zero_pow (by decide:2≠0)] at e
  exact div_ne_zero qne On e.symm
 have d1:q=f₁*(ι d)^4:=by
  rw[le,← pow_mul] at ratio
  unfold f₁
  rw[div_pow] at ratio
  field_simp at ratio ⊢
  linear_combination -ratio
 have der8 (p:F[X]):(p^8).derivative=0:=by
  rw[show (8:ℕ)=4*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^4)) (p^4)]
  exact CharTwo.add_self_eq_zero _
 have derivative_Mn:Mn.derivative=C lam*e^8:=by
  unfold Mn
  rw[derivative_add,derivative_mul,der8,der8,md,mul_zero,add_zero,add_zero]
 have cop':IsCoprime Mn e:=by
  obtain ⟨u,v,h⟩:IsCoprime (d^8) e:=cop.pow_left
  refine ⟨u,v-u*M*e^7,?_⟩
  unfold Mn
  linear_combination h
 have copC:IsCoprime Mn (C lam):=by
  refine ⟨0,C lam⁻¹,?_⟩
  rw[zero_mul,zero_add,← map_mul,inv_mul_cancel₀ lam_ne,map_one]
 have squarefree:Squarefree Mn:=by
  apply Separable.squarefree
  rw[separable_def,derivative_Mn]
  exact copC.mul_right cop'.pow_right
 have qF:ι (C lam)*f+ι M*O^2=q^2:=by
  rw[← qd,rationalDerivative_mul,rationalDerivative_algebraMap,md,od]
 have src:ι (C lam)*f=f₁^2*ι Mn:=by
  rw[d1,mul_pow] at qF
  have mulO:f₁*(ι e)^4=O:=div_mul_cancel₀ _ (pow_ne_zero 4 en')
  have O2:f₁^2*(ι e)^8=O^2:=by
   have h:=congrArg (fun x:E=> x^2) mulO
   simpa only [mul_pow,← pow_mul] using h
  simp only[Mn,map_add,map_mul,map_pow]
  rw[add_comm (ι M*(ι e)^8)]
  linear_combination qF+ι M*O2-CharTwo.two_eq_zero (R:=E)*ι M*f₁^2*(ι e)^8
 exact ⟨d,e,Mn,dn,en,cop,le,rfl,derivative_Mn,squarefree,d1,src⟩
theorem beta_denominator_degree_links (M d e Mn:F[X]) (lam:F) (lam_ne:lam≠0)
  (q O f:E) (qn:q≠0) (on:O≠0) (fn:f≠0) (dn:d≠0) (en:e≠0) (mn:M≠0)
  (qId:q^2=ι (C lam)*f+ι M*O^2) (ratio:q/O=(ι d/ι e)^4)
  (Mdeg:M.natDegree=2097152) (Md:Mn.derivative=C lam*e^8)
  (dom:spatialDegree f<(M.natDegree:ℤ)+2*spatialDegree O):
  d.natDegree=262144+e.natDegree∧8*e.natDegree+1≤ Mn.natDegree ∧
   spatialDegree q=1048576+spatialDegree O:=by
 have nz (p:F[X]) (pn:p≠0):ι p≠0:=fun z=> pn
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 have lc:=nz _ (C_ne_zero.mpr lam_ne)
 have dom':spatialDegree (ι (C lam)*f)<spatialDegree (ι M*O^2):=by
  rw[spatialDegree_mul lc fn,spatialDegree_mul (nz _ mn) (pow_ne_zero 2 on),
   spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add,spatialDegree_pow on]
  exact dom
 have qDeg:=(spatialDegree_add_of_lt (mul_ne_zero lc fn) (mul_ne_zero (nz _ mn) (pow_ne_zero 2 on)) dom').2
 rw[← qId,spatialDegree_pow qn 2,spatialDegree_mul (nz _ mn) (pow_ne_zero 2 on),
  spatialDegree_algebraMap,spatialDegree_pow on 2,Mdeg] at qDeg
 have de:=congrArg spatialDegree ratio
 rw[spatialDegree_div qn on,spatialDegree_pow (div_ne_zero (nz _ dn) (nz _ en)) 4,
  spatialDegree_div (nz _ dn) (nz _ en),spatialDegree_algebraMap,spatialDegree_algebraMap] at de
 have dMn:Mn.derivative≠0:=by rw[Md];exact mul_ne_zero (C_ne_zero.mpr lam_ne) (pow_ne_zero 8 en)
 have mpos:0< Mn.natDegree:=Nat.pos_of_ne_zero (fun h=> dMn (derivative_of_natDegree_zero h))
 have dv:=natDegree_derivative_lt (ne_of_gt mpos)
 rw[Md,natDegree_mul (C_ne_zero.mpr lam_ne) (pow_ne_zero 8 en),natDegree_C,natDegree_pow,zero_add] at dv
 norm_num at qDeg de ⊢
 omega
theorem quotient_derivative_square_root_polynomial (p M:F[X]) (Mn:M≠0)
  (g:E) (gn:g≠0) (der:rationalDerivative (ι p/ι M)=g^2):
  ∃ b:F[X],b≠0∧(p*M).derivative=b^2∧g=ι b/ι M:=by
 obtain ⟨a,b,form⟩:=polynomial_square_parity (p*M)
 have square_derivative (P:F[X]):(P^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative P) P]
  exact CharTwo.add_self_eq_zero _
 have sd:=congrArg derivative form
 rw[derivative_add,derivative_mul (f:=(X:F[X])),derivative_X,square_derivative a,square_derivative b,
  mul_zero,one_mul,add_zero,zero_add] at sd
 have mn:ι M≠0:=fun e=> Mn ((IsFractionRing.injective F[X] E) (by simpa using e))
 have sdMap:ι (p*M).derivative=(ι b)^2:=by rw[sd,map_pow]
 have e:g^2=(ι b/ι M)^2:=by
  rw[← der,rationalDerivative_div _ _ mn,rationalDerivative_algebraMap,rationalDerivative_algebraMap,
   div_pow,← sdMap,derivative_mul,map_add,map_mul,map_mul]
 have id:g=ι b/ι M:=(sq_eq_sq_iff_eq_or_eq_neg.mp e).elim id (fun h=> h.trans (CharTwo.neg_eq _))
 have bn:b≠0:=fun e=> gn (by rw[id,e,map_zero,zero_div])
 exact ⟨b,bn,sd,id⟩
theorem degree_of_quotient_derivative_square_root (p M:F[X]) (Mn:M≠0)
  (g:E) (gn:g≠0) (der:rationalDerivative (ι p/ι M)=g^2)
  (s:Finset F) (hp: ∀ x∈s,p.eval x=0) (hm: ∀ x∈s,M.eval x=0):
  (s.card:ℤ)≤(M.natDegree:ℤ)+spatialDegree g:=by
 obtain ⟨b,bn,sd,id⟩:=quotient_derivative_square_root_polynomial p M Mn g gn der
 have mn:ι M≠0:=fun e=> Mn ((IsFractionRing.injective F[X] E) (by simpa using e))
 have bn':ι b≠0:=fun e=> bn ((IsFractionRing.injective F[X] E) (by simpa using e))
 have root (x:F) (hx:x∈s):1≤ b.rootMultiplicity x:=by
  have ev:=congrArg (eval x) sd
  rw[derivative_mul,eval_add,eval_mul,eval_mul,eval_pow,hp x hx,hm x hx,mul_zero,zero_mul,add_zero] at ev
  exact (rootMultiplicity_pos bn).mpr (sq_eq_zero_iff.mp ev.symm)
 have lo:s.card≤b.natDegree:=by
  have e:=Finset.sum_le_sum root
  simp only[Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at e
  exact e.trans (sum_multiplicities_le_degree b s)
 rw[id,spatialDegree_div bn' mn,spatialDegree_algebraMap,spatialDegree_algebraMap]
 omega
omit [CharP F 2] [PerfectRing F 2] in
theorem beta_source_root_classification (M d e Mn:F[X]) (lam:F) (ln:lam≠0)
  (cop:IsCoprime d e) (form:Mn=M*e^8+d^8) (der:Mn.derivative=C lam*e^8) (x:F):
  (d.eval x=0→e.eval x≠0∧Mn.eval x=M.eval x*(e.eval x)^8 ∧
   (M.eval x=0→Mn.rootMultiplicity x=1)) ∧
  (e.eval x=0→Mn.eval x≠0):=by
 obtain ⟨u,v,h⟩:=cop
 have sep: ¬(d.eval x=0∧e.eval x=0):=by
  rintro ⟨hd,he⟩
  have w:=congrArg (eval x) h
  rw[eval_add,eval_mul,eval_mul,eval_one,hd,he,mul_zero,mul_zero,add_zero] at w
  exact zero_ne_one w
 constructor
 ·intro hd
  have he:e.eval x≠0:=fun e=> sep ⟨hd,e⟩
  have ev:Mn.eval x=M.eval x*(e.eval x)^8:=by
   rw[form,eval_add,eval_mul,eval_pow,eval_pow,hd,zero_pow (by decide:8≠0),add_zero]
  refine ⟨he,ev,?_⟩
  intro hm
  have ed:Mn.derivative.eval x≠0:=by
   rw[der,eval_mul,eval_C,eval_pow]
   exact mul_ne_zero ln (pow_ne_zero 8 he)
  have dn:Mn.derivative≠0:=fun z=> ed (by simp[z])
  have mp:Mn≠0:=fun z=> dn (by rw[z,derivative_zero])
  have lo:=(rootMultiplicity_pos mp).mpr (show Mn.eval x=0 by rw[ev,hm,zero_mul])
  have hi:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Mn x dn
  rw[rootMultiplicity_eq_zero ed] at hi
  omega
 ·intro he
  have hd:d.eval x≠0:=fun d=> sep ⟨d,he⟩
  rw[form,eval_add,eval_mul,eval_pow,eval_pow,he,zero_pow (by decide:8≠0),mul_zero,zero_add]
  exact pow_ne_zero 8 hd
end
section
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
theorem derivative_local_orders (x:F) (P:F[X]) (Pn:P≠0):
  let m:=P.rootMultiplicity x
  (m % 2=1→P.derivative≠0∧P.derivative.rootMultiplicity x=m-1) ∧
  (m % 2=0→(X-C x)^m∣P.derivative):=by
 let z:=X-C x
 let m:=P.rootMultiplicity x
 obtain ⟨U,hU,hnot⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P Pn x
 change P=z^m*U at hU
 have Un: ¬ z∣U:=hnot
 have eu:U.eval x≠0:=fun h=> Un (dvd_iff_isRoot.mpr h)
 have zd:z.derivative=1:=by simp[z,derivative_sub]
 have form:P.derivative=(m:F[X])*z^(m-1)*U+z^m*U.derivative:=by
  rw[hU,derivative_mul,derivative_pow,zd,mul_one,map_natCast]
 refine ⟨?_, ?_⟩
 ·intro odd
  have odd':m%2=1:=odd
  have mpos:0 < m:=by omega
  have cast:(m:F[X])=1:=by rw[CharP.cast_eq_mod (F[X]) 2,odd',Nat.cast_one]
  let T:=U+z*U.derivative
  have tn:T.eval x≠0:=by simpa [T,z] using eu
  have Te:T≠0:=fun h=> tn (by simp[h])
  have pde:P.derivative=z^(m-1)*T:=by
   rw[form,cast,one_mul,show z^m=z^(m-1)*z by rw[← pow_succ];congr 1;omega]
   dsimp only[T]
   ring
  have pn:=mul_ne_zero (pow_ne_zero (m-1) (X_sub_C_ne_zero x)) Te
  refine ⟨pde ▸ pn, ?_⟩
  have e:=(le_rootMultiplicity_iff (pde ▸ pn)).mpr (show z^(m-1)∣P.derivative from
   ⟨T,pde⟩)
  have hnot': ¬ z^m∣P.derivative:=by
   intro dv
   rw[pde,show z^m=z^(m-1)*z by rw[← pow_succ];congr 1;omega] at dv
   exact (fun h=> tn (dvd_iff_isRoot.mp h))
    ((mul_dvd_mul_iff_left (pow_ne_zero (m-1) (X_sub_C_ne_zero x))).mp dv)
  have top: ¬ m≤P.derivative.rootMultiplicity x:=
   fun h=> hnot' ((le_rootMultiplicity_iff (pde ▸ pn)).mp h)
  change m-1≤P.derivative.rootMultiplicity x at e
  change P.derivative.rootMultiplicity x=m-1
  omega
 ·intro even
  have cast:(m:F[X])=0:=by rw[CharP.cast_eq_mod (F[X]) 2,even,Nat.cast_zero]
  rw[form,cast,zero_mul,zero_mul,zero_add]
  exact dvd_mul_right _ _
theorem derivative_order_at_place (x:F) (P:F[X]) (Pn:P≠0) (dn:P.derivative≠0):
  let m:=(P.rootMultiplicity x:ℤ)
  let d:=(P.derivative.rootMultiplicity x:ℤ)
  m-m%2≤d∧(m%2=1→d=m-1):=by
 obtain ⟨odd,even⟩:=derivative_local_orders x P Pn
 dsimp only at odd even ⊢
 by_cases h:P.rootMultiplicity x % 2=1
 ·have e:=(odd h).2
  omega
 ·have e:P.rootMultiplicity x % 2=0:=by omega
  have b:=(le_rootMultiplicity_iff dn).mpr (even e)
  omega
theorem exists_flat_lift_avoiding_polynomial (x y:F) (B:E[X]) (Bn:B≠0):
  ∃ Y:F[X],Y.derivative=0∧(X-C x)^8∣Y-C y∧B.eval (ι Y)≠0:=by
 let z:=X-C x
 let Y (j:ℕ):=C y+z^(8*(j+1))
 have inj:Function.Injective (fun j=> ι (Y j)):=by
  intro j k he
  have e:=(IsFractionRing.injective F[X] E) he
  change C y+z^(8*(j+1))=C y+z^(8*(k+1)) at e
  have deg:=congrArg natDegree (add_left_cancel e)
  rw[natDegree_pow,natDegree_pow,show z.natDegree=1 from natDegree_X_sub_C x] at deg
  omega
 have exist: ∃ j,B.eval (ι (Y j))≠0:=by
  by_contra! h
  have fin:Set.Finite {x:E | B.IsRoot x}:=finite_setOfPred_isRoot Bn
  have included:Set.range (fun j=> ι (Y j)) ⊆ {x:E | B.IsRoot x}:=by
   rintro _ ⟨j,rfl⟩
   exact h j
  exact (Set.infinite_range_of_injective inj) (fin.subset included)
 obtain ⟨j,hj⟩:=exist
 refine ⟨Y j, ?_, ?_,hj⟩
 ·have e:z^(8*(j+1))=(z^(4*(j+1)))^2:=by rw[← pow_mul];congr 1;omega
  change (C y+z^(8*(j+1))).derivative=0
  rw[e,derivative_add,derivative_C,derivative_pow]
  have two:((2:ℕ):F)=0:=CharP.cast_eq_zero _ 2
  rw[two,map_zero,zero_mul,zero_mul,zero_add]
 ·change z^8∣C y+z^(8*(j+1))-C y
  rw[add_sub_cancel_left]
  exact pow_dvd_pow _ (by omega)
theorem mixed_wronskian_contact (x:F) (A C U δ P:F[X]) (da dc:ℕ)
  (Un:U≠0) (δn:δ≠0) (Pn:P≠0)
  (sq:P^2=(A*C).derivative)
  (hA:(X-Polynomial.C x)^da*δ∣(A*U).derivative)
  (hC:(X-Polynomial.C x)^dc*δ∣(C*U).derivative):
  min ((A.rootMultiplicity x:ℤ)+dc) ((C.rootMultiplicity x:ℤ)+da) ≤
   2*(P.rootMultiplicity x:ℤ)+ord x (ι U/ι δ):=by
 let z:=X-Polynomial.C x
 let m:=min (A.rootMultiplicity x+dc) (C.rootMultiplicity x+da)
 have wr:P^2*U=A*(C*U).derivative+C*(A*U).derivative:=by
  rw[sq,derivative_mul,derivative_mul,derivative_mul]
  linear_combination -CharTwo.two_eq_zero (R:=F[X])*A*C*U.derivative
 have d₁:z^(A.rootMultiplicity x+dc)*δ∣A*(C*U).derivative:=by
  simpa only [pow_add,mul_assoc] using mul_dvd_mul (pow_rootMultiplicity_dvd A x) hC
 have d₂:z^(C.rootMultiplicity x+da)*δ∣C*(A*U).derivative:=by
  simpa only [pow_add,mul_assoc] using mul_dvd_mul (pow_rootMultiplicity_dvd C x) hA
 have e₁:z^m*δ∣A*(C*U).derivative:=
  (mul_dvd_mul_right (pow_dvd_pow z (min_le_left _ _)) δ).trans d₁
 have e₂:z^m*δ∣C*(A*U).derivative:=
  (mul_dvd_mul_right (pow_dvd_pow z (min_le_right _ _)) δ).trans d₂
 obtain ⟨J,eq⟩:z^m*δ∣P^2*U:=by rw[wr];exact dvd_add e₁ e₂
 have Jn:=right_ne_zero_of_mul (eq ▸ mul_ne_zero (pow_ne_zero 2 Pn) Un)
 have zn:z≠0:=X_sub_C_ne_zero _
 have h:=congrArg (Polynomial.rootMultiplicity x) eq
 have p2:(P^2).rootMultiplicity x=2*P.rootMultiplicity x:=by
  rw[pow_two,rootMultiplicity_mul (mul_ne_zero Pn Pn),two_mul]
 have zm':(z^m).rootMultiplicity x=m:=rootMultiplicity_X_sub_C_pow x m
 rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 Pn) Un),p2,
  rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ zn) δn) Jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ zn) δn),zm'] at h
 rw[ord_fraction x Un δn]
 dsimp only[m] at h
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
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
theorem shifted_wronskian_squares (a b c p q r y:F[X])
  (p2:p^2=(a*c).derivative) (q2:q^2=(a*b).derivative) (r2:r^2=(b*c).derivative):
  let h:=a*y^4+b*y^2+c
  (p+q*y)^2=(a*h).derivative∧(r+q*y^2)^2=(b*h).derivative:=by
 dsimp only
 have deriv_square (P:F[X]):(P^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative P) P]
  exact CharTwo.add_self_eq_zero _
 have deriv_fourth (P:F[X]):(P^4).derivative=0:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,deriv_square]
 constructor
 ·rw[add_pow_char _ _ 2,mul_pow,p2,q2]
  have e:a*(a*y^4+b*y^2+c)=(a*y^2)^2+(a*b)*y^2+a*c:=by ring
  rw[e,derivative_add,derivative_add,deriv_square,derivative_mul (f:=a*b),
   deriv_square,mul_zero,add_zero,zero_add]
  ring
 ·rw[add_pow_char _ _ 2,mul_pow,r2,q2]
  have e:b*(a*y^4+b*y^2+c)=(a*b)*y^4+(b*y)^2+b*c:=by ring
  rw[e,derivative_add,derivative_add,deriv_square,derivative_mul (f:=a*b),
   deriv_fourth,mul_zero,add_zero,add_zero,← pow_mul y]
  ring
theorem exists_flat_quartic_lift (x y:F) (a b c p q r v:E) (an:a≠0) (qn:q≠0):
  ∃ Y:F[X],Y.derivative=0∧(X-C x)^8∣Y-C y ∧
   v+ι Y≠0∧a*(ι Y)^4+b*(ι Y)^2+c≠0∧p+q*ι Y≠0∧r+q*(ι Y)^2≠0:=by
 let U:E[X]:=X+C v
 let H:E[X]:=C a*X^4+C b*X^2+C c
 let P:E[X]:=C q*X^1+C p
 let R:E[X]:=C q*X^2+C r
 have un:U≠0:=by
  intro h
  have e:=congrArg (fun f:E[X]=> f.coeff 1) h
  simpa [U] using e
 have hn:H≠0:=by
  intro h
  have e:=congrArg (fun f:E[X]=> f.coeff 4) h
  exact an (by simpa [H,coeff_C_mul_X_pow] using e)
 have pn:P≠0:=by
  intro h
  have e:=congrArg (fun f:E[X]=> f.coeff 1) h
  exact qn (by
   simpa only [P,coeff_add,coeff_C_mul_X_pow,if_pos rfl,coeff_C,if_neg (by decide:(1:ℕ)≠0),
    ite_true,add_zero,coeff_zero] using e)
 have rn:R≠0:=by
  intro h
  have e:=congrArg (fun f:E[X]=> f.coeff 2) h
  exact qn (by simpa [R,coeff_C_mul_X_pow] using e)
 obtain ⟨Y,dy,jets,ne⟩:=exists_flat_lift_avoiding_polynomial x y (U*H*P*R)
  (mul_ne_zero (mul_ne_zero (mul_ne_zero un hn) pn) rn)
 refine ⟨Y,dy,jets, ?_⟩
 simp only[U,H,P,R,eval_mul,eval_add,eval_pow,eval_X,eval_C] at ne
 exact ⟨by simpa only [add_comm] using left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ne)),
  right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ne)),
  by simpa only [add_comm,pow_one] using right_ne_zero_of_mul (left_ne_zero_of_mul ne),
  by simpa only [add_comm] using right_ne_zero_of_mul ne⟩
theorem polynomial_wronskian_relation (a b c p q r:F[X])
  (p2:p^2=(a*c).derivative) (q2:q^2=(a*b).derivative) (r2:r^2=(b*c).derivative):
  a*r^2+b*p^2+c*q^2=0:=by
 rw[p2,q2,r2,derivative_mul,derivative_mul,derivative_mul]
 linear_combination CharTwo.two_eq_zero (R:=F[X]) *
  (a*derivative b*c+a*b*derivative c+b*derivative a*c)
