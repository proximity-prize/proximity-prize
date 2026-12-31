import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import ProximityPrize.SubmissionLower.ContactSites
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Koala29.Contact
open Polynomial Module
set_option maxHeartbeats 2100000
set_option maxRecDepth 17000
private theorem det_ne_of_zero_kernel{S:Type*} [CommRing S][IsDomain S]
  {V W:Type*} [AddCommGroup V][AddCommGroup W][Module S V][Module S W]
  {ι:Type*} [Fintype ι][DecidableEq ι]
  (b:Basis ι S V)(c:Basis ι S W)(L:V →ₗ[S] W)
  (hk:∀x,L x=0→x=0):
  (L.toMatrix b c).det≠0:=by
 intro h
 obtain⟨v,hv0,hv⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr h
 let x:=b.equivFun.symm v
 have he:b.equivFun x=v:=b.equivFun.apply_symm_apply v
 have hy:L x=0:=by
  apply c.equivFun.injective
  rw[map_zero]
  change (c.repr (L x):ι→ S)=0
  rw[←LinearMap.toMatrix_mulVec_repr b c]
  rw[←he] at hv
  exact hv
 exact hv0 (he.symm.trans ((congrArg b.equivFun (hk x hy)).trans (map_zero b.equivFun)))

theorem resultant_ne_of_relPrime{S:Type*} [CommRing S][IsDomain S]
  [DecompositionMonoid S[X]]{f g:S[X]}{q:ℕ}
  (hf:f≠0)(hr:IsRelPrime f g)(hg:g.natDegree≤q):
  resultant f g f.natDegree q≠0:=by
 unfold resultant
 rw[←toMatrix_sylvesterMap' f g le_rfl hg]
 apply det_ne_of_zero_kernel
 rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ h
 have he:f*y+g*x=0:=congrArg Subtype.val h
 have hd:f∣g*x:=by
  rw[eq_neg_of_add_eq_zero_right he]
  exact dvd_neg.mpr (dvd_mul_right _ _)
 have hzero:x=0:=eq_zero_of_dvd_of_degree_lt (hr.dvd_of_dvd_mul_left hd) (by
  rw[degree_eq_natDegree hf]
  exact mem_degreeLT.mp hx)
 rw[hzero,mul_zero,add_zero] at he
 exact Prod.ext (Subtype.ext hzero) (Subtype.ext ((mul_eq_zero.mp he).resolve_left hf))

theorem resultant_ne_of_isRelPrime{K:Type*} [Field K]{R P:K[X][X]}{q:ℕ}
  (hR:0<R.natDegree)(hP:P.natDegree≤q)(hp:IsRelPrime R P):
  resultant R P R.natDegree q≠0:=
 resultant_ne_of_relPrime (ne_zero_of_natDegree_gt hR) hp hP

theorem resultant_ne_of_factor{K:Type*} [Field K]{R P Q:K[X][X]}{q:ℕ}
  (hR:0<R.natDegree)(hP:P.natDegree≤q)(hp:IsRelPrime P Q)(hd:R∣Q):
  resultant R P R.natDegree q≠0:=
 resultant_ne_of_isRelPrime hR hP (hp.symm.of_dvd_left hd)
end Koala29.Contact
end
namespace Koala29.Contact
open Polynomial
set_option maxHeartbeats 2100000
set_option maxRecDepth 17000
theorem coprime_map{K E:Type*} [Field K][Field E]{P Q:K[X][X]}{ρ:K[X] →+* E}
  (hρ:Function.Injective ρ)(hq:0<Q.natDegree)(hp:IsRelPrime Q P):
  IsCoprime (Q.map ρ) (P.map ρ):=by
 have hq':0<(Q.map ρ).natDegree:=by
  rw[natDegree_map_eq_of_injective hρ]
  exact hq
 by_contra bad
 have hz:=resultant_eq_zero_iff.mpr ⟨Or.inl (ne_zero_of_natDegree_gt hq'),bad⟩
 rw[natDegree_map_eq_of_injective hρ,natDegree_map_eq_of_injective hρ,
  resultant_map_map] at hz
 exact resultant_ne_of_isRelPrime hq le_rfl hp (hρ (hz.trans (map_zero ρ).symm))

theorem cancel_numerator{K E:Type*} [Field K][Field E]{P Q:K[X][X]}{ρ:K[X] →+* E}
  {δ:E[X]}(hρ:Function.Injective ρ)(hq:0<Q.natDegree)(hp:IsRelPrime Q P)
  (hd:Q.map ρ∣δ*(P.map ρ)^2*derivative (Q.map ρ)):
  Q.map ρ∣δ*derivative (Q.map ρ):=by
 have hc:IsCoprime (Q.map ρ) ((P.map ρ)^2):=(coprime_map hρ hq hp).pow_right
 rw[mul_comm δ,mul_assoc] at hd
 exact hc.dvd_of_dvd_mul_left hd

end Koala29.Contact
noncomputable section
namespace Koala29.Contact.Rational
set_option backward.isDefEq.respectTransparency false
section
open Polynomial Finset
open scoped Classical Polynomial
variable{K E:Type} [Field K][Field E]
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
def mapSeed(φ:K[X] →+* E):Seeds K →+* Param E:=
 (ι E).comp (MvPolynomial.map (φ.comp Polynomial.C))

theorem mapSeed_inj(φ:K[X] →+* E):Function.Injective (mapSeed φ):=
 (IsFractionRing.injective (Seeds E) (Param E)).comp
  (MvPolynomial.map_injective _ (φ.comp Polynomial.C).injective)

def scalarExtend(φ:K[X] →+* E):Param K →+* Param E:=
 IsFractionRing.lift (mapSeed_inj φ)

theorem scalarExtend_seed(φ:K[X] →+* E)(s:Seeds K):
  scalarExtend φ (ι K s)=mapSeed φ s:=IsFractionRing.lift_algebraMap _ _

def coeffEmbed(φ:K[X] →+* E):(Param K)[X] →+* Param E:=
 Polynomial.eval₂RingHom (scalarExtend φ) (ι E (MvPolynomial.C (φ X)))

def exchange(K:Type)[Field K]:
  (Seeds K)[X] →+* MvPolynomial (Fin 2) K[X]:=
 Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)

def unexchange(K:Type)[Field K]:
  MvPolynomial (Fin 2) K[X] →+* (Seeds K)[X]:=
 MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
  (fun i=>Polynomial.C (MvPolynomial.X i))

theorem exchange_inj(K:Type)[Field K]:Function.Injective (exchange K):=by
 have h:(unexchange K).comp (exchange K)=RingHom.id ((Seeds K)[X]):=by
  apply Polynomial.ringHom_ext
  · have hc:(unexchange K).comp (MvPolynomial.map Polynomial.C) =
      Polynomial.C (R:=Seeds K):=by
     apply MvPolynomial.ringHom_ext
     · intro a
       simp[unexchange]
     intro i
     simp[unexchange]
    intro a
    rw[RingHom.comp_apply,RingHom.id_apply]
    rw[exchange,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
    exact DFunLike.congr_fun hc a
  simp[unexchange,exchange]
 have hi:Function.LeftInverse (unexchange K) (exchange K):=fun p=>DFunLike.congr_fun h p
 exact hi.injective

theorem coeffEmbed_exchange(φ:K[X] →+* E):
  (coeffEmbed φ).comp (Polynomial.mapRingHom (ι K)) =
   ((ι E).comp (MvPolynomial.map φ)).comp (exchange K):=by
 apply Polynomial.ringHom_ext
 · intro s
   simp[coeffEmbed,exchange,scalarExtend_seed,mapSeed,MvPolynomial.map_map]
 simp[coeffEmbed,exchange]

theorem over_seed(f:(Param K)[X]):
  ∃(g:(Seeds K)[X]) (v:Seeds K),ι K v≠0 ∧
   g.map (ι K)=C (ι K v)*f:=by
 obtain⟨v,hv⟩:=IsLocalization.exist_integer_multiples
  (nonZeroDivisors (Seeds K)) f.support f.coeff
 choose! d hd using hv
 let g:= ∑i∈f.support,Polynomial.monomial i (d i)
 have hn:ι K v.val≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors v.property
 refine⟨g,v.val,hn,?_⟩
 have he (i:ℕ) (hi:i∈f.support):ι K (d i)=ι K v.val*f.coeff i:=by
  simpa only[ι,Algebra.smul_def] using hd i hi
 ext n
 unfold g
 rw[coeff_map,coeff_C_mul,finsetSum_coeff]
 by_cases h:n∈f.support
 · rw[Finset.sum_eq_single_of_mem n h,coeff_monomial,Finsupp.single_eq_same,he n h]
   intro i _ hn'
   simp[coeff_monomial,hn',Ne.symm hn']
 rw[notMem_support_iff.mp h,mul_zero,Finset.sum_eq_zero,map_zero]
 intro i hi
 have hne:i≠n:=fun h'=>h (h' ▸ hi)
 simp[coeff_monomial,hne,Ne.symm hne]

theorem coeffEmbed_inj(φ:K[X] →+* E)(hφ:Function.Injective φ):
  Function.Injective (coeffEmbed φ):=by
 have hi:Function.Injective ((coeffEmbed φ).comp (Polynomial.mapRingHom (ι K))):=by
  rw[coeffEmbed_exchange]
  exact((IsFractionRing.injective (Seeds E) (Param E)).comp
   (MvPolynomial.map_injective _ hφ)).comp (exchange_inj K)
 apply(injective_iff_map_eq_zero _).mpr
 intro f hf
 obtain⟨g,v,hv,hg⟩:=over_seed f
 have h₀:g=0:=by
  apply hi
  rw[RingHom.comp_apply,Polynomial.coe_mapRingHom,hg,_root_.map_mul,hf,mul_zero,map_zero]
 rw[h₀,Polynomial.map_zero] at hg
 exact(mul_eq_zero.mp hg.symm).resolve_left (C_ne_zero.mpr hv)

@[simp] theorem bi_X (i:Fin 5):bi E (MvPolynomial.X i)=T E i:=
 MvPolynomial.eval₂Hom_X' .. 
@[simp] theorem bi_C (a:E):bi E (MvPolynomial.C a)=C (C (ι E (MvPolynomial.C a))):=
 MvPolynomial.eval₂Hom_C ..

theorem commute_bi(φ:K[X] →+* E):
  (bi E).comp (transfer φ) =
   (mapRingHom (mapRingHom (coeffEmbed φ))).comp (rationalize K):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[transfer,place,rationalize,put,coeffEmbed,scalarExtend_seed,mapSeed]
 intro i
 fin_cases i<;>simp[transfer,place,rationalize,put,T,coeffEmbed,scalarExtend_seed,mapSeed]

theorem bi_transfer(φ:K[X] →+* E){f:Global K}(hz:MvPolynomial.degreeOf 2 f=1):
  bi E (transfer φ f)=C ((bi K (layer 1 f)).map (coeffEmbed φ))*X +
   C ((bi K (layer 0 f)).map (coeffEmbed φ)):=by
 have h:=DFunLike.congr_fun (commute_bi φ) f
 rw[RingHom.comp_apply,RingHom.comp_apply,convert_layer hz] at h
 simpa only[coe_mapRingHom,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
  Polynomial.map_X] using h

end
section
open Polynomial
open scoped Polynomial Classical
variable{K:Type} [Field K]
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
def base(K:Type)[Field K]:MvPolynomial (Fin 3) K →+* (Polynomial (Param K)):=
 (Polynomial.mapRingHom (ι K)).comp (MvPolynomial.finSuccEquiv K 2).toRingEquiv.toRingHom

theorem base_apply(A:MvPolynomial (Fin 3) K):
  base K A=(MvPolynomial.finSuccEquiv K 2 A).map (ι K):=rfl

theorem base_injective(K:Type)[Field K]:Function.Injective (base K):=by
 intro A B h
 exact(MvPolynomial.finSuccEquiv K 2).injective
  (Polynomial.map_injective (ι K) (IsFractionRing.injective ..) h)

theorem base_degree(A:MvPolynomial (Fin 3) K):
  (base K A).natDegree=MvPolynomial.degreeOf 0 A:=by
 rw[base_apply,natDegree_map_eq_of_injective (IsFractionRing.injective ..),
  MvPolynomial.natDegree_finSuccEquiv]

@[simp] theorem base_C (x:K):
  base K (MvPolynomial.C x)=C (ι K (MvPolynomial.C x)):=by
 rw[base_apply,MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.map_C]

@[simp] theorem base_X_zero:base K (MvPolynomial.X 0)=Polynomial.X:=by
 rw[base_apply,MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_X]

@[simp] theorem base_X_succ (j:Fin 2):
  base K (MvPolynomial.X j.succ)=C (ι K (MvPolynomial.X j)):=by
 rw[base_apply,MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C]

theorem base_derivative(A:MvPolynomial (Fin 3) K):
  derivative (base K A)=base K (MvPolynomial.pderiv 0 A):=by
 induction A using MvPolynomial.induction_on with
 | C c=>rw[base_C,derivative_C,MvPolynomial.pderiv_C,map_zero]
 | add a b ha hb=>rw[map_add,map_add,ha,hb,map_add,map_add]
 | mul_X a i ha=>
  rw[map_mul,derivative_mul,ha,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
  cases i using Fin.cases with
  | zero=>rw[base_X_zero,derivative_X,MvPolynomial.pderiv_X_self,map_one]
  | succ j=>
   rw[base_X_succ,derivative_C,MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero j),map_zero]

end
end Koala29.Contact.Rational
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open MvPolynomial
variable{K:Type} [Field K]
local notation "VV" => MvPolynomial (Fin 3) K
set_option maxHeartbeats 1500000
/-- Clearing the reduced representation retains the derivative factor. -/
theorem cleared_derivative(L T U W g den num:VV)
  (hden:g*den=2*L)
  (hnum:g*num =
   T*L*U+T*L*pderiv 0 T-W*L^2-T^2*pderiv 0 L):
  L∣den*(-T)^2*pderiv 0 L:=by
 refine⟨den*(T*U+T*pderiv 0 T-W*L)-2*num,?_⟩
 linear_combination den*hnum-num*hden

end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Koala29.Contact.Rational
set_option backward.isDefEq.respectTransparency false
section
open Polynomial
open scoped Polynomial Classical
section
variable{K E:Type} [Field K][Field E]{P Q:(Polynomial (Polynomial K))}{ρ:(Polynomial K) →+* E}{δ:(Polynomial E)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
def SmallFactors(Q:(Polynomial (Polynomial K))):Prop:=
 (∀R,Prime R→R∣Q→R.natDegree≤1) ∨
 ∃(u:(Polynomial K)) (R:(Polynomial (Polynomial K))) (e:ℕ),Q=C u*R^e∧Prime R ∧
  R.natDegree=2∧(e=1∨e=2)

private theorem small_derivative{A:(Polynomial E)}
  (hchar:∀n:ℕ,0<n→n≤4→(n:E)≠0)
  (ha:0<A.natDegree)(hb:A.natDegree≤4):derivative A≠0:=by
 intro h
 have h₀:=congrArg (fun p:(Polynomial E)=>p.coeff (A.natDegree-1)) h
 change (derivative A).coeff _=(0:(Polynomial E)).coeff _ at h₀
 rw[coeff_derivative,coeff_zero,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ha] at h₀
 have hh:A.coeff A.natDegree≠0:=leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt ha)
 exact(mul_ne_zero hh (hchar _ ha hb)) h₀

private theorem partial_derivative{A B:(Polynomial E)}(hc:IsCoprime A B)
  (hd:A*B∣δ*derivative (A*B)):A∣δ*derivative A:=by
 have hd':=(dvd_mul_right A B).trans hd
 rw[derivative_mul,mul_add,←mul_assoc] at hd'
 have hu:A∣δ*(A*derivative B):=dvd_mul_of_dvd_right (dvd_mul_right ..) _
 exact hc.dvd_of_dvd_mul_right ((dvd_add_left hu).mp hd')

/-- A nonlinear prime either occurs twice and uses the whole width, or is
coprime to the quotient and accounts for the whole reduced denominator. -/
theorem small_factors(hρ:Function.Injective ρ)
  (hchar:∀n:ℕ,0<n→n≤4→(n:E)≠0)
  (hq:Q≠0)(hq₄:Q.natDegree≤4)
  (hd:δ≠0)(hd₂:δ.natDegree≤2)
  (hdiv:Q.map ρ∣δ*derivative (Q.map ρ)):
  SmallFactors Q:=by
 unfold SmallFactors
 by_cases h:∀R,Prime R→R∣Q→R.natDegree≤1
 · exact .inl h
 right
 push Not at h
 obtain⟨R,hr,hRQ,h₂⟩:=h
 obtain⟨A,rfl⟩:=hRQ
 have ha:=right_ne_zero_of_mul hq
 rw[natDegree_mul hr.ne_zero ha] at hq₄
 by_cases hrA:R∣A
 · obtain⟨B,rfl⟩:=hrA
   rw[natDegree_mul hr.ne_zero (right_ne_zero_of_mul ha)] at hq₄
   refine⟨B.coeff 0,R,2,?_,hr,by omega,Or.inr rfl⟩
   rw[←eq_C_of_natDegree_eq_zero (show B.natDegree=0 by omega)]
   ring
 have hr₀:0<R.natDegree:=by omega
 have hs:=coprime_map hρ hr₀ (hr.irreducible.isRelPrime_iff_not_dvd.mpr hrA)
 have hnr:(R.map ρ).natDegree=R.natDegree:=natDegree_map_eq_of_injective hρ R
 have hna:(A.map ρ).natDegree=A.natDegree:=natDegree_map_eq_of_injective hρ A
 have hrr:IsCoprime (R.map ρ) (derivative (R.map ρ)):=by
  rw[derivative_map]
  refine coprime_map hρ hr₀ (hr.irreducible.isRelPrime_iff_not_dvd.mpr ?_)
  intro hrd
  have hne:derivative R≠0:=by
   intro he
   have hh:=small_derivative (A:=R.map ρ) hchar (by omega) (by omega)
   exact hh (by rw[derivative_map,he,Polynomial.map_zero])
  exact(natDegree_derivative_lt hr₀.ne').not_ge (natDegree_le_of_dvd hrd hne)
 rw[Polynomial.map_mul] at hdiv
 have hdr:=hrr.dvd_of_dvd_mul_right (partial_derivative hs hdiv)
 have hle:=natDegree_le_of_dvd hdr hd
 have hdeg:R.natDegree=2:=by omega
 refine⟨A.coeff 0,R,1,?_,hr,hdeg,Or.inl rfl⟩
 have ha₀:A.natDegree=0:=by
  by_contra hpos
  have hne:=small_derivative (A:=A.map ρ) hchar (by omega) (by omega)
  rw[mul_comm (R.map ρ) (A.map ρ)] at hdiv
  have haa:=partial_derivative hs.symm hdiv
  obtain⟨B,hB⟩:=hdr
  rw[hB,mul_assoc] at haa
  rw[hB] at hd hd₂
  have hn:=right_ne_zero_of_mul hd
  rw[natDegree_mul (left_ne_zero_of_mul hd) hn] at hd₂
  have ht:=natDegree_le_of_dvd (hs.symm.dvd_of_dvd_mul_left haa) (mul_ne_zero hn hne)
  rw[natDegree_mul hn hne] at ht
  have:=natDegree_derivative_lt (p:=A.map ρ) (by omega)
  omega
 rw[pow_one,←eq_C_of_natDegree_eq_zero ha₀,mul_comm]

end
section
variable{K E:Type} [Field K][Field E]
local notation "V₃" => MvPolynomial (Fin 3) E
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
theorem bi_base(v:V₃):
  bi E (MvPolynomial.rename (![0,3,4]:Fin 3→Fin 5) v)=C (base E v):=by
 let b:Fin 3→Fin 5:= ![0,3,4]
 have h:(bi E).comp (MvPolynomial.rename b).toRingHom=C.comp (base E):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    change bi E (MvPolynomial.rename b (MvPolynomial.C c))=C (base E (MvPolynomial.C c))
    rw[MvPolynomial.rename_C,bi_C,base_C]
  intro i
  change bi E (MvPolynomial.rename b (MvPolynomial.X i))=C (base E (MvPolynomial.X i))
  rw[MvPolynomial.rename_X,bi_X]
  cases i using Fin.cases with
  | zero=>rw[base_X_zero];rfl
  | succ j=>rw[base_X_succ];fin_cases j<;>rfl
 exact DFunLike.congr_fun h v

theorem bi_base_linear{Q P:(Polynomial (Param E))}{w:E}{L J:V₃}
  (h:bi E (MvPolynomial.C w *
    (MvPolynomial.rename (![0,3,4]:Fin 3→Fin 5) L*MvPolynomial.X 1 +
     MvPolynomial.rename (![0,3,4]:Fin 3→Fin 5) J))=C Q*Polynomial.X+C P):
  Q=C (ι E (MvPolynomial.C w))*base E L ∧
  P=C (ι E (MvPolynomial.C w))*base E J:=by
 rw[_root_.map_mul,bi_C,_root_.map_add,_root_.map_mul,bi_base,bi_base,bi_X] at h
 change C (C (ι E (MvPolynomial.C w)))*(C (base E L)*Polynomial.X+C (base E J)) =
  C Q*Polynomial.X+C P at h
 constructor
 · have hc:=congrArg (fun f:(Polynomial (Polynomial (Param E)))=>f.coeff 1) h.symm
   simpa[coeff_C_mul,coeff_add,coeff_C_mul_X,coeff_C] using hc
 have hc:=congrArg (fun f:(Polynomial (Polynomial (Param E)))=>f.coeff 0) h.symm
 simpa[coeff_C_mul,coeff_add,coeff_C_mul_X,coeff_C] using hc

theorem descend{P Q:(Polynomial (Polynomial K))}{ρ:(Polynomial K) →+* Param E}{w:Param E}{L J den:V₃}
  (hρ:Function.Injective ρ)(hw:w≠0)
  (hchar:∀n:ℕ,0<n→n≤4→(n:E)≠0)
  (hQ:Q.map ρ=C w*base E L)(hP:P.map ρ=C w*base E J)
  (hne:Q≠0)(hc:IsRelPrime P Q)
  (hL:L≠0)(hd:den≠0)
  (hdiv:L∣den*J^2*MvPolynomial.pderiv 0 L)
  (h₄:MvPolynomial.degreeOf 0 L≤4)(h₂:MvPolynomial.degreeOf 0 den≤2):
  SmallFactors Q:=by
 have h₀:base E L≠0:=(map_ne_zero_iff _ (base_injective E)).mpr hL
 have hδ:base E den≠0:=(map_ne_zero_iff _ (base_injective E)).mpr hd
 have hq₄:Q.natDegree≤4:=by
  rw[←natDegree_map_eq_of_injective hρ,hQ,natDegree_mul (C_ne_zero.mpr hw) h₀,
   natDegree_C,zero_add,base_degree]
  exact h₄
 have hc' (n:ℕ) (hn:0<n) (hn':n≤4):(n:Param E)≠0:=by
  have hi:=(ι E).comp (MvPolynomial.C (σ:=Fin 2))
  simpa only[map_natCast] using (map_ne_zero_iff hi hi.injective).mpr (hchar n hn hn')
 by_cases pos:0<Q.natDegree
 case neg=>
  exact Or.inl fun R _ h=>(natDegree_le_of_dvd h hne).trans (by omega)
 refine small_factors hρ hc' hne hq₄ hδ (by rw[base_degree];exact h₂) ?_
 apply cancel_numerator hρ pos hc.symm
 have h:=map_dvd (base E) hdiv
 rw[_root_.map_mul,_root_.map_mul,_root_.map_pow,←base_derivative] at h
 rw[hQ,hP,derivative_mul,derivative_C,zero_mul,zero_add]
 obtain⟨a,ha⟩:=h
 refine⟨(C w)^2*a,?_⟩
 linear_combination (C w)^3*ha

end
end
section
open MvPolynomial
open scoped Polynomial Classical
variable{k E:Type} [Field k][Field E]
local notation "V₃" => MvPolynomial (Fin 3) E
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
theorem classify_linear{P Q:(Polynomial (Polynomial (Param k)))}{ρ:(Polynomial (Param k)) →+* Param E}
  {A H F:Global E}{u w:E}{L J den:V₃}
  (hρ:Function.Injective ρ)
  (hchar:∀n:ℕ,0<n→n≤4→(n:E)≠0)
  (hw:w≠0)(hu:u≠0)
  (htr:A=MvPolynomial.C w*F)(he:H=MvPolynomial.C u*F)
  (hlin:H=rename (![0,3,4]:Fin 3→Fin 5) L*MvPolynomial.X 1 +
   rename (![0,3,4]:Fin 3→Fin 5) (-J))
  (hb:bi E A=Polynomial.C (Q.map ρ)*Polynomial.X+Polynomial.C (P.map ρ))
  (hrel:Q≠0∧IsRelPrime P Q)
  (hL:L≠0)(hd:den≠0)
  (hdv:L∣den*J^2*pderiv 0 L)
  (hd₄:degreeOf 0 L≤4)
  (hsmall:degreeOf 0 den≤2):
  SmallFactors Q:=by
 have htr':A=MvPolynomial.C (w/u)*H:=by
  rw[htr,he,←mul_assoc,←map_mul,div_mul_cancel₀ w hu]
 rw[htr',hlin] at hb
 obtain⟨hQ,hP⟩:=bi_base_linear (L:=L) (J:=-J) hb
 have hn:ι E (MvPolynomial.C (w/u))≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
   ((map_ne_zero_iff _ (MvPolynomial.C_injective ..)).mpr (div_ne_zero hw hu))
 exact descend hρ hn hchar hQ hP hrel.1 hrel.2 hL hd (by rw[neg_sq];exact hdv) hd₄ hsmall

end
end Koala29.Contact.Rational
end
noncomputable section
namespace Koala29.Contact.Quadratic
section
open Polynomial Finset
variable{K:Type*} [Field K]{R:K[X][X]}{k h r v:ℕ}
set_option maxHeartbeats 900000
def disc(R:K[X][X]):K[X]:=
 R.coeff 1^2-4*R.coeff 2*R.coeff 0

theorem disc_dvd(hr:r≤2)(hv:v≤1)
  (hh:v=1→ r=1∧(R.coeff 1).coeff 0=0)
  (hc:∀j,X^(r-j)∣R.coeff j):
  X^(r*(r-1)+v)∣disc R:=by
 unfold disc
 have h₀:X^r∣R.coeff 0:=by simpa using hc 0
 by_cases h:v=1
 · obtain⟨rfl,h₁⟩:=hh h
   subst v
   have hx:=X_dvd_iff.mpr h₁
   have ha:X∣R.coeff 0:=by simpa using h₀
   simpa using dvd_sub (dvd_pow hx (by decide:2≠0)) (dvd_mul_of_dvd_right ha (4*R.coeff 2))
 have hv₀:v=0:=by omega
 subst v
 by_cases h:r=2
 · subst r
   have h₁:X∣R.coeff 1:=by simpa using hc 1
   exact dvd_sub (pow_dvd_pow_of_dvd h₁ 2) (dvd_mul_of_dvd_right h₀ _)
 rw[show r-1=0 by omega,mul_zero,zero_add,pow_zero]
 exact one_dvd _

theorem disc_degree(hc:∀j,R.coeff j≠0→(R.coeff j).natDegree+j*k≤2*k+h):
  (disc R).natDegree≤2*k+2*h:=by
 have hw (j:ℕ) (hj:j≤2):(R.coeff j).natDegree+j*k≤2*k+h:=by
  by_cases hn:R.coeff j=0
  · rw[hn,natDegree_zero,zero_add]
    exact(Nat.mul_le_mul_right k hj).trans (Nat.le_add_right ..)
  exact hc _ hn
 have h₀:=hw 0 (by decide)
 have h₁:=hw 1 (by decide)
 have h₂:=hw 2 (by decide)
 simp only[zero_mul,one_mul] at h₀ h₁
 refine(natDegree_sub_le ..).trans (max_le (natDegree_pow_le.trans ?_) ?_)
 · omega
 rw[mul_assoc,show(4:K[X])=C (4:K) by rw[map_ofNat]]
 refine(natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
 omega

theorem shift_form(hR:R.natDegree≤2)(b:K[X]):
  taylor b R =
   C (R.coeff 2)*X^2+C (2*b*R.coeff 2+R.coeff 1)*X +
   C (b^2*R.coeff 2+b*R.coeff 1+R.coeff 0):=by
 have he:=eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.mp hR)
 conv_lhs=>rw[he]
 simp only[map_add,taylor_mul,taylor_pow,taylor_C,taylor_X,map_mul,map_pow,map_ofNat]
 ring

theorem disc_taylor(hR:R.natDegree≤2)(b:K[X]):disc (taylor b R)=disc R:=by
 rw[shift_form hR b]
 simp[disc,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,-map_pow,-map_add,-map_mul]
<;>ring

end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
open Polynomial Finset
variable{K:Type*} [Field K]{R:K[X][X]}{k h r v:ℕ}
set_option maxHeartbeats 900000
theorem disc_ne(ht:(2:K)≠0)(hP:Prime R)(hR:R.natDegree=2):disc R≠0:=by
 intro hzero
 let A:=R.coeff 2
 let B:=R.coeff 1
 let D:=R.coeff 0
 have hA:A≠0:=by
  unfold A
  rw[←hR,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hP.ne_zero
 have h2:(2:K[X])≠0:=by
  rw[show(2:K[X])=C (2:K) by rw[map_ofNat]]
  exact C_ne_zero.mpr ht
 let L:=C (2*A)*X+C B
 have hL:L.natDegree=1:=natDegree_linear (mul_ne_zero h2 hA)
 have h:L^2=R*C (4*A):=by
  have he:R=C A*X^2+C B*X+C D:=
   eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.mp hR.le)
  have hd:=congrArg (C:K[X] →+* K[X][X]) hzero
  change C (B^2-4*A*D)=_ at hd
  rw[map_sub,map_pow,map_mul,map_mul,map_ofNat,map_zero] at hd
  unfold L
  rw[he,map_mul,map_ofNat,map_mul,map_ofNat]
  linear_combination hd
 have hh:=natDegree_le_of_dvd (hP.dvd_of_dvd_pow (show R∣L^2 from ⟨_,h⟩))
  (show L≠0 from fun he=>by rw[he,natDegree_zero] at hL;omega)
 omega

theorem disc_map(a:K):
  disc (R.map (taylorAlgHom a).toRingHom)=taylor a (disc R):=by
 change _=(taylorAlgHom a).toRingHom (disc R)
 simp only[disc,coeff_map,map_sub,map_pow,map_mul,map_ofNat]

end
end Koala29.Contact.Quadratic
end
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Classical Polynomial
variable{K I J R:Type} [Field K][Fintype I][Fintype J][Fintype R]
variable{F:Global K}{h H q:ℕ}{s:I→ℕ}{z:Sites K I J R h}
set_option maxHeartbeats 1450000
set_option maxRecDepth 15000
theorem Chart.ordinary_center(β r:K):
  (Chart.ordinary β r).center=Rational.ordinaryCenter β r:=by
 simp[Chart.ordinary,Chart.center,Chart.bind,Chart.lift,Rational.ordinaryCenter,taylor_X]

theorem Sites.atOrder.rows(ho:z.atOrder F H s)
  (hz:MvPolynomial.degreeOf 2 F=1)(i:I)(v:Polar.R (Rational.Param K)):
  Polar.t _^(s i)∣Polar.sample 1
   (Rational.shift (z.x i) (z.r i) (Rational.bi K (layer 0 F)))
   (Rational.shift (z.x i) (z.r i) (Rational.bi K (layer 1 F))) v:=by
 have hd:=(ho i).1
 rw[Chart.ordinary_center] at hd
 simpa only[Polar.sample,Polar.t,Polar.dilate,Nat.sub_self,pow_zero,one_mul,pow_one,
  Rational.dilate_apply] using Rational.local_divides hz hd v

theorem Sites.atOrder.upper[Infinite K](ho:z.atOrder F (q+1) s)
  (hz:MvPolynomial.degreeOf 2 F=1)(hF:Prime F)
  (hq:F.support.sup jet=q)(i:I):s i≤q+1:=by
 have hjet:∀j∈F.support,j 1+j 2≤q:=
  fun _ hj=>(le_sup (f:=jet) hj).trans hq.le
 have hpos:0<q:=by
  have h:MvPolynomial.degreeOf 2 F≤q:=MvPolynomial.degreeOf_le_iff.mpr <|
   fun j hj=>(Nat.le_add_left _ _).trans (hjet j hj)
  omega
 have hwhole:Within (q+1) 1 (MvPolynomial.degreeOf 3 F) (MvPolynomial.degreeOf 4 F) F:=by
  intro j hj
  have hz':=(MvPolynomial.monomial_le_degreeOf 2 hj).trans hz.le
  have:=hjet j hj
  exact⟨by omega,hz',MvPolynomial.monomial_le_degreeOf 3 hj,
   MvPolynomial.monomial_le_degreeOf 4 hj⟩
 have d:Window F q (q+1) 1 (q+1) 0 (MvPolynomial.degreeOf 3 F) (MvPolynomial.degreeOf 4 F)
   (MvPolynomial.degreeOf 3 F) (MvPolynomial.degreeOf 4 F):=
  ⟨horizontal hF hz,hpos,by simp,le_rfl,le_rfl,hwhole,hjet⟩
 have e:=z.data d i
 simpa only[one_mul] using e.ready.order e.prim (ho i).1

end Koala29.Contact
end
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
noncomputable section
namespace Koala29.Contact.Syl
section
open Polynomial Finset
variable{K:Type*} [Field K]
variable{R P:K[X][X]}{e q r d s:ℕ}
def cone(m n:ℕ):ℕ:= ∑i:Fin m,(n-i.val)

theorem cone_form(m n:ℕ):
  2*cone m n+(n-m)*(n-m+1)=n*(n+1):=by
 induction m with
 | zero=>simp[cone]
 | succ m ih=>
  have h:cone (m+1) n=cone m n+(n-m):=by
   simp[cone,Fin.sum_univ_castSucc]
  rw[h]
  by_cases hm:m<n
  · rw[show n-m=n-(m+1)+1 by omega] at ih ⊢
    rw[←ih]
    ring
  · simp only[show n-m=0 by omega,show n-(m+1)=0 by omega] at ih ⊢
    omega

theorem cone_le(hr:r≤e):
  r*d+(cone e r+cone q d)≤cone (e+q) (r+d):=by
 have h₁:=cone_form e r
 have h₂:=cone_form q d
 have h₃:=cone_form (e+q) (r+d)
 rw[show r-e=0 by omega] at h₁
 have h₄:(r+d-(e+q))*(r+d-(e+q)+1)≤(d-q)*(d-q+1):=
  Nat.mul_le_mul (by omega) (by omega)
 nlinarith

def ordinary(A:K[X][X])(m:ℕ):Prop:=
 ∀j:ℕ,(X:K[X])^(m-j)∣A.coeff j

def credit(e q r d:ℕ)(i:Fin (e+q)):ℕ:=
 i.addCases (fun j=>r-j.val) (fun j=>d-j.val)
theorem credit_sum:
  ∑i:Fin (e+q),credit e q r d i=cone e r+cone q d:=by
 rw[Fin.sum_univ_add]
 simp only[credit,Fin.addCases_left,Fin.addCases_right,cone]

theorem entry(hR:ordinary R r)(hP:ordinary P d)(i j:Fin (e+q)):
  (X:K[X])^(r+d-i.val-credit e q r d j)∣sylvester R P e q i j:=by
 induction j using Fin.addCases with
 | left j=>
  simp only[sylvester,Matrix.of_apply,credit,Fin.addCases_left]
  split
  · rename_i h
    have hji:j.val≤ i.val:=h.1
    exact dvd_trans (pow_dvd_pow _ (by omega)) (hP _)
  · exact dvd_zero _
 | right j=>
  simp only[sylvester,Matrix.of_apply,credit,Fin.addCases_right]
  split
  · rename_i h
    have hji:j.val≤ i.val:=h.1
    exact dvd_trans (pow_dvd_pow _ (by omega)) (hR _)
  · exact dvd_zero _

theorem order_resultant(hr:r≤e)(hR:ordinary R r)(hP:ordinary P d):
  (X:K[X])^(r*d)∣resultant R P e q:=by
 rw[resultant,Matrix.det_apply']
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 let a (i:Fin (e+q)):=r+d-(σ i).val-credit e q r d i
 have h:cone (e+q) (r+d)≤(∑i:Fin (e+q),a i)+cone e r+cone q d:=by
  rw[add_assoc,←credit_sum,←Finset.sum_add_distrib]
  unfold cone
  rw[←Equiv.sum_comp σ]
  apply Finset.sum_le_sum
  intro i hi
  dsimp only[a]
  omega
 have hd:r*d≤ ∑i:Fin (e+q),a i:=by
  have hh:=(cone_le (q:=q) (d:=d) hr).trans h
  omega
 refine dvd_trans (pow_dvd_pow _ hd) ?_
 rw[←Finset.prod_pow_eq_pow_sum]
 exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _=>entry hR hP (σ i) i)


def weighted(A:K[X][X])(k B:ℕ):Prop:=
 ∀j:ℕ,A.coeff j≠0→(A.coeff j).natDegree+j*k≤B

def allowance(e q k x H:ℕ)(j:Fin (e+q)):ℕ:=
 j.val*k+j.addCases (fun _=>q*k+x) (fun _=>H)

theorem allowance_sum(k x H:ℕ):
  ∑i:Fin (e+q),allowance e q k x H i =
   (∑i:Fin (e+q),i.val*k)+(e*(q*k+x)+q*H):=by
 unfold allowance
 rw[Finset.sum_add_distrib]
 congr 1
 rw[Fin.sum_univ_add]
 simp[Fin.addCases_left,Fin.addCases_right]

theorem entry_degree{k x H:ℕ}
  (hR:weighted R k (e*k+H))(hP:weighted P k (q*k+x))(i j:Fin (e+q))
  (hn:sylvester R P e q i j≠0):
  (sylvester R P e q i j).natDegree+i.val*k≤allowance e q k x H j:=by
 induction j using Fin.addCases with
 | left j=>
  simp only[sylvester,Matrix.of_apply,allowance,Fin.addCases_left,Fin.val_castAdd] at *
  split at hn
  · rename_i h
    have hji:j.val≤ i.val:=h.1
    rw[if_pos h]
    have hd:=hP _ hn
    rw[Nat.sub_mul] at hd
    have hm:=Nat.mul_le_mul_right k hji
    omega
  · contradiction
 | right j=>
  simp only[sylvester,Matrix.of_apply,allowance,Fin.addCases_right,Fin.val_natAdd] at *
  split at hn
  · rename_i h
    have hji:j.val≤ i.val:=h.1
    rw[if_pos h,Nat.add_mul]
    have hd:=hR _ hn
    rw[Nat.sub_mul] at hd
    have hm:=Nat.mul_le_mul_right k hji
    omega
  · contradiction

theorem degree_resultant{k x H:ℕ}
  (hR:weighted R k (e*k+H))(hP:weighted P k (q*k+x)):
  (resultant R P e q).natDegree≤e*(q*k+x)+q*H:=by
 rw[resultant,Matrix.det_apply]
 apply natDegree_sum_le_of_forall_le
 intro σ _
 apply(natDegree_smul_le _ _).trans
 by_cases hv:∃i,sylvester R P e q (σ i) i=0
 · obtain⟨i,hi⟩:=hv
   rw[Finset.prod_eq_zero (f:=fun j=>sylvester R P e q (σ j) j) (Finset.mem_univ i) hi,natDegree_zero]
   omega
 push Not at hv
 apply(natDegree_prod_le _ _).trans
 have h:=Finset.sum_le_sum (s:=Finset.univ)
  (fun i _=>entry_degree hR hP (σ i) i (hv i))
 rw[Finset.sum_add_distrib,allowance_sum,Equiv.sum_comp σ (fun i=>i.val*k)] at h
 omega

theorem ordinary_of_dilate
  (hd:(C X)^d∣P.comp (C X*X)):ordinary P d:=by
 rw[←map_pow,C_dvd_iff_dvd_coeff] at hd
 intro j
 rw[X_pow_dvd_iff]
 intro i hi
 have hc:=hd j
 rw[comp_C_mul_X_coeff] at hc
 have ha:=X_pow_dvd_iff.mp hc (i+j) (by omega)
 rwa[coeff_mul_X_pow] at ha


theorem order_regular(hr:r≤e)(hR:ordinary R r)
  {Q:K[X][X]}(hQ:(C X)^d∣Q.comp (C X*X))
  (hs:(C X)^d∣P.comp (C X*X)+X*Q.comp (C X*X)):
  (X:K[X])^(r*d)∣resultant R P e q:=by
 have hp:(C X)^d∣P.comp (C X*X):=by
  have hx:=dvd_sub hs (dvd_mul_of_dvd_right hQ X)
  simpa using hx
 exact order_resultant hr hR (ordinary_of_dilate hp)

theorem resultant_shift(hq:P.natDegree≤q)(a:K[X]):
  resultant (R.taylor a) (P.taylor a) R.natDegree q =
   resultant R P R.natDegree q:=by
 obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le hq
 rw[resultant_add_right_deg _ _ _ _ _ (by simp:(P.taylor a).natDegree≤P.natDegree),
  resultant_add_right_deg R P _ _ _ le_rfl,coeff_taylor_natDegree]
 have ht:=resultant_taylor R P a
 rw[natDegree_taylor,natDegree_taylor] at ht
 rw[ht,leadingCoeff]

end
section
open Polynomial
open scoped Polynomial
section
variable{K:Type*} [Field K]{R S:K[X][X]}{c d r s e:ℕ}
section
def zoom(F:K[X][X]):K[X][X]:=F.comp (C X*X)

def fiber(F:K[X][X]):K[X]:=F.map (evalRingHom 0)

theorem fiber_mul:fiber (R*S)=fiber R*fiber S:=Polynomial.map_mul _
theorem zoom_mul:zoom (R*S)=zoom R*zoom S:=mul_comp _ _ _
theorem fiber_coeff(i:ℕ):(fiber R).coeff i=(R.coeff i).coeff 0:=by
 simp[fiber,coeff_map,coeff_zero_eq_eval_zero]

theorem ordinary_iff:ordinary R r↔(C X)^r∣zoom R:=by
 refine⟨?_,ordinary_of_dilate⟩
 intro h
 rw[zoom,←map_pow,C_dvd_iff_dvd_coeff]
 intro i
 rw[comp_C_mul_X_coeff]
 have hh:=mul_dvd_mul (h i) (dvd_refl (X^i))
 rw[←pow_add] at hh
 exact dvd_trans (pow_dvd_pow X (by omega)) hh

theorem ordinary_zero(R:K[X][X]):ordinary R 0:=
 fun j=>by simp

theorem ordinary_mul(a:ordinary R r)(b:ordinary S s):ordinary (R*S) (r+s):=by
 rw[ordinary_iff,zoom_mul,pow_add]
 exact mul_dvd_mul (ordinary_iff.mp a) (ordinary_iff.mp b)

theorem ordinary_pow(a:ordinary R r)(e:ℕ):ordinary (R^e) (e*r):=by
 induction e with
 | zero=>simpa using ordinary_zero (1:K[X][X])
 | succ e hi=>rw[pow_succ,Nat.succ_mul];exact ordinary_mul hi a

theorem ordinary_fiber(a:ordinary R r):X^r∣fiber R:=by
 rw[X_pow_dvd_iff]
 intro i hi
 rw[fiber_coeff]
 exact X_pow_dvd_iff.mp (a i) 0 (by omega)

structure Sharp(R:K[X][X]) (r:ℕ):Prop where
 low:ordinary R r
 top:(R.coeff r).coeff 0≠0

theorem Sharp.mul(a:Sharp R r)(b:Sharp S s):Sharp (R*S) (r+s):=by
 refine⟨ordinary_mul a.low b.low,?_⟩
 rw[←fiber_coeff,fiber_mul]
 obtain⟨U,hu⟩:=ordinary_fiber a.low
 obtain⟨V,hv⟩:=ordinary_fiber b.low
 have A:=a.top
 have B:=b.top
 rw[←fiber_coeff,hu,coeff_X_pow_mul',if_pos le_rfl,tsub_self] at A
 rw[←fiber_coeff,hv,coeff_X_pow_mul',if_pos le_rfl,tsub_self] at B
 rw[hu,hv,mul_mul_mul_comm,←pow_add,coeff_X_pow_mul',if_pos le_rfl,tsub_self,coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero]
 exact mul_ne_zero A B

theorem Sharp.pow(a:Sharp R r)(e:ℕ):Sharp (R^e) (e*r):=by
 induction e with
 | zero=>rw[pow_zero,zero_mul];exact⟨ordinary_zero _,by simp⟩
 | succ e hi=>rw[pow_succ,Nat.succ_mul];exact hi.mul a

theorem sharp_linear(hf:fiber R≠0)(he:R.natDegree≤1):∃r,Sharp R r:=by
 by_cases hc:(R.coeff 0).coeff 0=0
 · refine⟨1,?_,?_⟩
   · intro i
     rcases Nat.eq_zero_or_pos i with hi|hi
     · subst i;simpa[X_dvd_iff] using hc
     · simp[show 1-i=0 by omega]
   · intro h
     apply hf
     ext i
     rw[fiber_coeff,coeff_zero]
     by_cases hi:i≤1
     · interval_cases i<;>assumption
     · rw[coeff_eq_zero_of_natDegree_lt (by omega:R.natDegree< i),coeff_zero]
 exact⟨0,ordinary_zero _,hc⟩

theorem Sharp.bound(h:Sharp R r):r≤R.natDegree:=by
 by_contra! hlt
 exact h.top (by rw[coeff_eq_zero_of_natDegree_lt hlt,coeff_zero])


end
section
structure ExactAt(R:K[X][X]) (r:ℕ):Prop where
 low:ordinary R r
 high:¬ordinary R (r+1)

theorem Sharp.exactAt(h:Sharp R r):ExactAt R r:=by
 refine⟨h.low,?_⟩
 intro ho
 exact h.top (X_pow_dvd_iff.mp (ho r) 0 (by omega))

lemma exact_product{G:Type*} [CommRing G][IsDomain G]{p a b:G}
  (hp:Prime p)(ha:p^r∣a)(hb:p^s∣b)
  (ha':¬p^(r+1)∣a)(hb':¬p^(s+1)∣b):
  ¬p^(r+s+1)∣a*b:=by
 obtain⟨u,rfl⟩:=ha
 obtain⟨v,rfl⟩:=hb
 rw[pow_succ] at ha' hb'
 rw[pow_succ,pow_add,mul_mul_mul_comm (p^r) u (p^s)]
 have hu:=pow_ne_zero r hp.ne_zero
 have hv:=pow_ne_zero s hp.ne_zero
 rw[mul_dvd_mul_iff_left hu] at ha'
 rw[mul_dvd_mul_iff_left hv] at hb'
 rw[mul_dvd_mul_iff_left (mul_ne_zero hu hv)]
 exact fun h=>(hp.dvd_or_dvd h).elim ha' hb'

theorem ExactAt.mul(a:ExactAt R r)(b:ExactAt S s):ExactAt (R*S) (r+s):=by
 refine⟨ordinary_mul a.low b.low,?_⟩
 rw[ordinary_iff,zoom_mul]
 exact exact_product (prime_C_iff.mpr prime_X) (ordinary_iff.mp a.low) (ordinary_iff.mp b.low)
  (mt ordinary_iff.mpr a.high) (mt ordinary_iff.mpr b.high)

theorem ExactAt.pow(a:ExactAt R r)(e:ℕ):ExactAt (R^e) (e*r):=by
 induction e with
 | zero=>
  have h:Sharp (1:K[X][X]) 0:=⟨ordinary_zero _,by simp⟩
  simpa using h.exactAt
 | succ e hi=>rw[pow_succ,Nat.succ_mul];exact hi.mul a

theorem ExactAt.cast{u:K[X]}(hu:X^c∣u)(hu':¬X^(c+1)∣u):
  ExactAt (C u) c:=by
 constructor
 · intro i
   by_cases hi:i=0
   · simpa[hi] using hu
   simp[coeff_C,hi]
 · intro h
   exact hu' (by simpa using h 0)

theorem exact_quad(hf:fiber R≠0)(he:R.natDegree≤2):
  ∃r≤2,ExactAt R r∧(Sharp R r∨(r=1∧(R.coeff 1).coeff 0=0)):=by
 by_cases h₀:(R.coeff 0).coeff 0=0
 · have h₁:ordinary R 1:=by
    intro i
    rcases Nat.eq_zero_or_pos i with hi|hi
    · subst i;simpa[X_dvd_iff] using h₀
    simp[show 1-i=0 by omega]
   by_cases h₂:ordinary R 2
   · have h:Sharp R 2:=by
      refine⟨h₂,?_⟩
      intro bad
      apply hf
      ext i
      rw[fiber_coeff,coeff_zero]
      rcases lt_trichotomy i 2 with hi|hi|hi
      · exact X_pow_dvd_iff.mp (h₂ i) 0 (by omega)
      · rwa[hi]
      rw[coeff_eq_zero_of_natDegree_lt (by omega:R.natDegree< i),coeff_zero]
     exact⟨2,le_rfl,h.exactAt,.inl h⟩
   refine⟨1,by decide,⟨h₁,h₂⟩,?_⟩
   by_cases h:(R.coeff 1).coeff 0=0
   · exact .inr ⟨rfl,h⟩
   exact .inl ⟨h₁,h⟩
 have h:Sharp R 0:=⟨ordinary_zero _,h₀⟩
 exact⟨0,Nat.zero_le _,h.exactAt,.inl h⟩

lemma exact_witness(h:ExactAt R r):
  ∃i j,i+j=r∧(R.coeff i).coeff j≠0:=by
 have he:¬∀i:ℕ,(X:K[X])^(r+1-i)∣R.coeff i:=h.high
 simp only[X_pow_dvd_iff] at he
 push Not at he
 obtain⟨i,j,hj,hij⟩:=he
 have:¬ j<r-i:=fun ht=>hij (X_pow_dvd_iff.mp (h.low i) j ht)
 exact⟨i,j,by omega,hij⟩

end
end
section
variable{K:Type} [Field K]
variable{R P Q:K[X][X]}{u:K[X]}{c r s e n q:ℕ}
theorem order_pole_power
  (hr:r≤e)(hR:ordinary R r)(hdeg:R.natDegree≤e)
  (hn:0<n)(he:n*e+1≤q)(hu:X∣u)
  (hs:(C X)^s∣P.comp (C X*X)+X*(C u*R^n).comp (C X*X)):
  (X:K[X])^(r*s)∣resultant R P e q:=by
 obtain⟨v,rfl⟩:=hu
 obtain⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
 have hd:(C v*X*R^m).natDegree+e≤q:=by
  have h0:=natDegree_mul_le (p:=C v) (q:=X)
  have h1:=natDegree_mul_le (p:=C v*X) (q:=R^m)
  rw[natDegree_C,natDegree_X] at h0
  rw[natDegree_pow] at h1
  rw[Nat.succ_mul] at he
  have:=Nat.mul_le_mul_left m hdeg
  omega
 have hp:ordinary (P+R*(C v*X*R^m)) s:=by
  apply ordinary_of_dilate
  rw[add_comp,mul_comp,mul_comp,mul_comp,C_comp,X_comp,pow_comp]
  rw[mul_comp,C_comp,pow_succ,mul_comp,pow_comp,map_mul] at hs
  convert hs using 1
  ring
 rw[←resultant_add_mul_right R P (C v*X*R^m) e q hd hdeg]
 exact order_resultant hr hR hp

def exception(c n r s:ℕ):=if c=0∧n*r<s then 1 else 0

theorem exact_charge(hu:X^c∣u)(hu':¬ X^(c+1)∣u)
  (hR:ExactAt R r)(hr:r≤e)(hdeg:R.natDegree≤e)
  (hn:0<n)(he:n*e+1≤q)
  (h0:Polar.t K^s∣Polar.sample 1 P (C u*R^n) 0)
  (h1:Polar.t K^s∣Polar.sample 1 P (C u*R^n) 1):
  let v:=exception c n r s
  s≤n*r+c+(if c+v=0 then 0 else 1) ∧
   (v=0∨(v=1∧c=0∧ ¬Sharp R r)) ∧
   (X:K[X])^(r*(s-v))∣resultant R P e q:=by
 intro v
 have hQ:=(ExactAt.cast hu hu').mul (hR.pow n)
 obtain⟨i,j,hij,hw⟩:=exact_witness hQ
 have hb:=Polar.physical h0 h1 hw
 have hz:=Polar.radial h0
 by_cases hc:c=0
 · subst c
   by_cases hs:n*r<s
   · have hv:v=1:=if_pos ⟨rfl,hs⟩
     refine⟨by rw[hv];norm_num;omega,.inr ⟨hv,rfl,?_⟩,?_⟩
     · intro hsharp
       have hu0:Sharp (C u) 0:=by
        refine⟨ordinary_zero _,?_⟩
        simpa[X_dvd_iff] using hu'
       have hx:=Polar.physical h0 h1 (hu0.mul (hsharp.pow n)).top
       omega
     exact order_regular hr hR.low
      (dvd_trans (pow_dvd_pow _ (by omega)) (ordinary_iff.mp hQ.low))
      (dvd_trans (pow_dvd_pow _ (by omega)) hz)
   have hv:v=0:=if_neg (fun h=>hs h.2)
   refine⟨by omega,.inl hv,?_⟩
   exact order_regular hr hR.low
    (dvd_trans (pow_dvd_pow _ (by omega)) (ordinary_iff.mp hQ.low))
    (dvd_trans (pow_dvd_pow _ (by omega)) hz)
 have hv:v=0:=if_neg (fun h=>hc h.1)
 refine⟨by split<;>omega,.inl hv,?_⟩
 rw[hv,Nat.sub_zero]
 exact order_pole_power hr hR.low hdeg hn he
  (dvd_trans (dvd_pow_self _ hc) hu) hz

end
end
section
open Polynomial Finset
open scoped Polynomial
variable{K:Type} [Field K]{P R:K[X][X]}{k x c e q:ℕ}
def moved(a b:K):K[X][X] →+* K[X][X]:=
 (taylorAlgHom (C b)).toRingHom.comp (Polynomial.mapRingHom (taylorAlgHom a).toRingHom)

theorem moved_def(a b:K)(T:K[X][X]):
  moved a b T=taylor (C b) (T.map (taylorAlgHom a).toRingHom):=rfl

theorem moved_natDegree(a b:K)(T:K[X][X]):(moved a b T).natDegree=T.natDegree:=by
 rw[moved_def,natDegree_taylor,natDegree_map_eq_of_injective]
 exact taylor_injective a

theorem moved_cast(a b:K)(u:K[X]):moved a b (C u)=C (taylor a u):=by
 rw[moved_def,map_C,taylor_C];rfl

theorem moved_full(a b:K)(h:R.IsPrimitive):fiber (moved a b R)≠0:=by
 intro hx
 rw[fiber,moved_def,map_taylor,taylor_eq_zero] at hx
 have hn:C (X-C a)∣R:=by
  rw[C_dvd_iff_dvd_coeff]
  intro i
  have ht:=congrArg (fun B:K[X]=>B.coeff i) hx
  simp only[coeff_map,coeff_zero] at ht
  rw[dvd_iff_isRoot,IsRoot.def,←taylor_coeff_zero,coeff_zero_eq_eval_zero]
  exact ht
 exact(prime_X_sub_C a).not_unit ((isPrimitive_iff_isUnit_of_C_dvd.mp h) _ hn)

theorem moved_resultant(a b:K)(hp:P.natDegree≤q):
  resultant (moved a b R) (moved a b P) R.natDegree q =
   taylor a (resultant R P R.natDegree q):=by
 have he:(R.map (taylorAlgHom a).toRingHom).natDegree=R.natDegree:=by
  simpa only[moved_def,natDegree_taylor] using moved_natDegree a b R
 have hq:(P.map (taylorAlgHom a).toRingHom).natDegree≤q:=natDegree_map_le.trans hp
 rw[moved_def,moved_def,←he,resultant_shift hq,he,resultant_map_map]
 rfl

theorem linear_moved(a b:K)(hf:fiber (moved a b R)≠0)
  (hl:∀T,Prime T→T∣R→T.natDegree≤1):∃r,Sharp (moved a b R) r:=by
 revert hf hl
 induction R using UniqueFactorizationMonoid.induction_on_prime with
 | h₁=>simp[fiber]
 | h₂ x hx=>
  intro hf _
  exact sharp_linear hf (by rw[moved_natDegree,natDegree_eq_zero_of_isUnit hx];omega)
 | h₃ z p _ hp ih=>
  intro hf hl
  rw[map_mul,fiber_mul] at hf
  obtain⟨r,hr⟩:=sharp_linear (left_ne_zero_of_mul hf)
   (by rw[moved_natDegree];exact hl p hp (dvd_mul_right p z))
  obtain⟨s,hs⟩:=ih (right_ne_zero_of_mul hf) (fun T ht hd=>
   hl T ht (dvd_mul_of_dvd_right hd p))
  rw[map_mul]
  exact⟨_,hr.mul hs⟩

theorem xd_taylor(u:K[X])(a:K)(m:ℕ):
  X^m∣taylor a u↔(X-C a)^m∣u:=by
 constructor
 · rintro ⟨v,hv⟩
   refine⟨taylor (-a) v,taylor_injective a ?_⟩
   rw[hv,taylor_mul,taylor_pow,taylor_X_sub_C,taylor_taylor,add_neg_cancel,taylor_zero]
 rintro ⟨v,rfl⟩
 rw[taylor_mul,taylor_pow,taylor_X_sub_C]
 exact dvd_mul_right _ _

theorem xd_exact{u:K[X]}(hu:u≠0)(a:K):
  X^(rootMultiplicity a u)∣taylor a u∧ ¬ X^(rootMultiplicity a u +1)∣taylor a u:=by
 rw[xd_taylor,xd_taylor]
 exact⟨pow_rootMultiplicity_dvd u a,pow_rootMultiplicity_not_dvd hu a⟩

theorem sum_multiplicities{ι:Type} [Fintype ι]{a:ι→K}(ha:Function.Injective a)
  (u:K[X]): ∑i,rootMultiplicity (a i) u≤u.natDegree:=by
 classical
 let B:=univ.image a ∪ u.roots.toFinset
 have hb: ∑z∈u.roots.toFinset,u.roots.count z= ∑z∈B,u.roots.count z:=by
  apply sum_subset (subset_union_right)
  intro z _ hz
  exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hz)
 have h:=(Multiset.toFinset_sum_count_eq u.roots).trans_le (card_roots' u)
 rw[hb] at h
 refine le_trans ?_ h
 have ht:(∑i,rootMultiplicity (a i) u)= ∑z∈univ.image a,u.roots.count z:=by
  rw[sum_image ha.injOn]
  simp only[count_roots]
 rw[ht]
 exact sum_le_sum_of_subset subset_union_left

end
end Koala29.Contact.Syl
end

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
namespace Koala29.Contact.Syl
open Polynomial
variable{K:Type*} [Field K]{R:K[X][X]}{u:K[X]}{n e k x:ℕ}
theorem weighted_factor(hu:u≠0)(hR:R≠0)(hdeg:R.natDegree=e)
  (hn:n=1∨(n=2∧e=2))(he:n*e≤4)
  (hQ:weighted (C u*R^n) k (4*k+x)):
  ∃H:ℕ,weighted R k (e*k+H)∧u.natDegree+n*H≤(4-n*e)*k+x:=by
 have hp (j:ℕ) (hj:(R^n).coeff j≠0):
   u.natDegree+((R^n).coeff j).natDegree+j*k≤4*k+x:=by
  have hh:=hQ j (by rw[coeff_C_mul];exact mul_ne_zero hu hj)
  rw[coeff_C_mul,natDegree_mul hu hj] at hh
  exact hh
 have ht:R.coeff e≠0:=by
  rw[←hdeg]
  exact leadingCoeff_ne_zero.mpr hR
 rcases hn with rfl | ⟨rfl,rfl⟩
 · simp only[one_mul,pow_one] at he hp ⊢
   have hl:=hp e ht
   have hd:=Nat.mul_le_mul_right k he
   refine⟨(4-e)*k+x-u.natDegree,?_,?_⟩
   · intro j hj
     have:=hp j hj
     rw[Nat.sub_mul]
     omega
   · rw[Nat.sub_mul]
     omega
 have htop:(R^2).coeff 4=R.coeff 2^2:=by
  have h:=leadingCoeff_pow R 2
  unfold leadingCoeff at h
  rw[natDegree_pow,hdeg] at h
  exact h
 have h4:=hp 4 (by rw[htop];exact pow_ne_zero 2 ht)
 rw[htop,natDegree_pow] at h4
 have h0:u.natDegree+2*(R.coeff 0).natDegree≤4*k+x:=by
  by_cases hz:R.coeff 0=0
  · rw[hz,natDegree_zero]
    omega
  have hbot:(R^2).coeff 0=R.coeff 0^2:=by simp[pow_two]
  have hh:=hp 0 (by rw[hbot];exact pow_ne_zero 2 hz)
  rw[hbot,natDegree_pow] at hh
  omega
 have h2:u.natDegree+((R^2).coeff 2).natDegree+2*k≤4*k+x:=by
  by_cases hz:(R^2).coeff 2=0
  · rw[hz,natDegree_zero]
    omega
  exact hp 2 hz
 have mid:R.coeff 1^2 =
   (R^2).coeff 2-(R.coeff 0*R.coeff 2+R.coeff 2*R.coeff 0):=by
  rw[pow_two R,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num[Finset.sum_range_succ]
 <;>ring
 have hm:=natDegree_sub_le ((R^2).coeff 2)
  (R.coeff 0*R.coeff 2+R.coeff 2*R.coeff 0)
 rw[←mid,natDegree_pow] at hm
 have ha:=natDegree_add_le (R.coeff 0*R.coeff 2) (R.coeff 2*R.coeff 0)
 have hb:=natDegree_mul_le (p:=R.coeff 0) (q:=R.coeff 2)
 have hc:=natDegree_mul_le (p:=R.coeff 2) (q:=R.coeff 0)
 have h1:u.natDegree+2*(R.coeff 1).natDegree+2*k≤4*k+x:=by omega
 clear hm ha hb hc
 refine⟨(x-u.natDegree)/2,?_,by omega⟩
 intro j hj
 have hj':=le_of_not_gt (fun hh=>hj (coeff_eq_zero_of_natDegree_lt hh))
 have hcases:j=0∨j=1∨j=2:=by omega
 rcases hcases with rfl | rfl | rfl<;>omega

end Koala29.Contact.Syl
end

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace Koala29.Contact
open Finset
section
def verticalLimit(q e:ℕ):ℕ:=
 match q,e with
 | 5,0=>262144
 | 5,1=>262144
 | 5,2=>54000
 | 5,3=>23900
 | 5,4=>18000
 | 6,0=>262144
 | 6,1=>262144
 | 6,2=>262144
 | 6,3=>45200
 | 6,4=>30000
 | 6,5=>37100
 | _,_=>0

theorem contactDual5{ι:Type*}(J:Finset ι)
  (s r c v w:ι→ℕ)(e K x E H:ℕ)
  (hj:J.card=262144)(he:e≤4)
  (hk:132039≤K)(hk':K≤132282)(hE:E≤2422)
  (hR:∀i∈J,r i≤e)
  (hV:∀i∈J,v i=0∨(v i=1∧0<r i∧r i<e))
  (hs:∀i∈J,s i≤6)
  (hs':∀i∈J,s i≤r i+c i+if c i+v i=0 then 0 else 1)
  (hw:∀i∈J,s i*r i≤w i+v i*r i)
  (hC:(∑i∈J,c i)+H≤(4-e)*K+x)
  (hW:(∑i∈J,w i)≤e*(5*K+x)+5*H)
  (hL:(∑i∈J,v i)≤verticalLimit 5 e):
  50*(∑i∈J,s i)+71*E≤50*(2*262144+3*K+800)+71*x:=by
 interval_cases e
 · have loc (i:ι) (hi:i∈J):
     1*s i≤1+1*c i+0*w i+0*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤262144 at hL
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     5*s i≤7+5*c i+1*w i+0*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤262144 at hL
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     5*s i≤7+5*c i+1*w i+2*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤54000 at hL
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     70*s i≤131+69*c i+10*w i+39*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤23900 at hL
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     50*s i≤102+43*c i+7*w i+35*v i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    generalize hr:r i=u at hc hv hs1 hw0
    interval_cases u<;>split at hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   change (∑i∈J,v i)≤18000 at hL
   norm_num at hC hW hsum
   omega


end
section
theorem contactQuadratic5{ι:Type*}(J:Finset ι)
  (s r c v w z:ι→ℕ)(n K x E H:ℕ)
  (hj:J.card=262144)(hn:1≤n)(hn':n≤2)
  (hk:132039≤K)(hk':K≤132282)(hE:E≤2422)
  (hR:∀i∈J,r i≤2)
  (hV:∀i∈J,v i=0∨(v i=1∧r i=1∧c i=0))
  (hs:∀i∈J,s i≤6)
  (hs':∀i∈J,s i≤n*r i+c i+if c i+v i=0 then 0 else 1)
  (hw:∀i∈J,s i*r i≤w i+v i*r i)
  (hz:∀i∈J,r i*(r i-1)+v i≤z i)
  (hC:(∑i∈J,c i)+n*H≤(4-2*n)*K+x)
  (hW:(∑i∈J,w i)≤2*(5*K+x)+5*H)
  (hZ:(∑i∈J,z i)≤2*K+2*H):
  50*(∑i∈J,s i)+71*E≤50*(2*262144+3*K+800)+71*x:=by
 interval_cases n
 · have loc (i:ι) (hi:i∈J):
     9*s i≤15+9*c i+1*w i+2*z i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    have hz0:=hz i hi
    generalize hr:r i=u at hc hv hs1 hw0 hz0
    interval_cases u<;>split at hs1<;>norm_num at hw0 hz0 hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   norm_num at hC hW hsum
   omega
 · have loc (i:ι) (hi:i∈J):
     13*s i≤30+14*c i+2*w i+5*z i:=by
    have hc:=hR i hi
    have hv:=hV i hi
    have hs0:=hs i hi
    have hs1:=hs' i hi
    have hw0:=hw i hi
    have hz0:=hz i hi
    generalize hr:r i=u at hc hv hs1 hw0 hz0
    interval_cases u<;>split at hs1<;>norm_num at hw0 hz0 hs1<;>omega
   have hsum:=Finset.sum_le_sum loc
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Nat.nsmul_eq_mul,hj, ←Finset.mul_sum, ←Finset.mul_sum,
    ←Finset.mul_sum, ←Finset.mul_sum] at hsum
   norm_num at hC hW hsum
   omega
end
end Koala29.Contact
noncomputable section
namespace Koala29.Contact.Syl
open Polynomial Finset
open scoped Polynomial Classical
variable{K I:Type} [Field K][Fintype I]{P Q R:K[X][X]}
variable{u:K[X]}{a b:I→K}{k x E n e:ℕ}{s:I→ℕ}
def smallRows(P Q:K[X][X])(a b:I→K)(s:I→ℕ):=
 ∀i:I, ∀v,Polar.t K^s i∣Polar.sample 1
   (moved (a i) (b i) P) (moved (a i) (b i) Q) v

theorem centered(hp:P.natDegree≤5)
  (hR:R≠0)(hdeg:R.natDegree=e)
  (hn:0<n)(he:n*e≤4)
  (hu:u≠0)(heq:Q=C u*R^n)(hrel:IsRelPrime P Q)
  (hrow:smallRows P Q a b s)(i:I)
  {r:ℕ}(hr:r≤e)(hord:ExactAt (moved (a i) (b i) R) r):
  let c:=rootMultiplicity (a i) u
  let v:=exception c n r (s i)
  let w:=rootMultiplicity (a i) (resultant R P e 5)
  s i≤n*r+c+(if c+v=0 then 0 else 1) ∧
  (v=0∨(v=1∧c=0∧ ¬Sharp (moved (a i) (b i) R) r)) ∧
  s i*r≤w+v*r:=by
 subst e
 intro c v w
 have hd:R∣Q:=by rw[heq];exact dvd_mul_of_dvd_right (dvd_pow_self R hn.ne') _
 have hne:=resultant_ne_of_relPrime hR (hrel.symm.of_dvd_left hd) hp
 have hs:=hrow i
 rw[heq,map_mul,map_pow,moved_cast] at hs
 obtain⟨hu₁,hu₂⟩:=xd_exact hu (a i)
 have deg:(moved (a i) (b i) R).natDegree≤R.natDegree:=(moved_natDegree ..).le
 obtain⟨hlim,hcase,hdiv⟩:=exact_charge hu₁ hu₂ hord hr deg hn
   (by omega:n*R.natDegree+1≤5) (hs 0) (hs 1)
 refine⟨hlim,hcase,?_⟩
 rw[moved_resultant _ _ hp,xd_taylor] at hdiv
 have hw:r*(s i-v)≤w:=(le_rootMultiplicity_iff hne).mpr hdiv
 rw[mul_comm,Nat.sub_mul] at hw
 exact Nat.sub_le_iff_le_add.mp hw

theorem sum_linear(hI:Fintype.card I=262144)(ha:Function.Injective a)
  (hk:132039≤k)(hk':k≤132282)(hE:E≤2422)
  (hp:P.natDegree≤5)(wp:weighted P k (5*k+x))
  (hq:Q.natDegree≤4)(wq:weighted Q k (4*k+x))
  (hQ:Q≠0)(hrel:IsRelPrime P Q)
  (hs:∀i,s i≤6)(hrow:smallRows P Q a b s)
  (hlin:∀T,Prime T→T∣Q→T.natDegree≤1):
  50*(∑i,s i)+71*E≤50*(2*262144+3*k+800)+71*x:=by
 let R:=Q.primPart
 let u:=Q.content
 let e:=R.natDegree
 have hR:R≠0:=primPart_ne_zero Q
 have heq:Q=C u*R^1:=by rw[pow_one];exact eq_C_content_mul_primPart Q
 have hu:u≠0:=by intro h;rw[h,map_zero,zero_mul] at heq;exact hQ heq
 have hd:R∣Q:=primPart_dvd Q
 have he:e≤4:=(natDegree_le_of_dvd hd hQ).trans hq
 have h1e:1*e≤4:=by omega
 obtain⟨H,hwR,hH⟩:=weighted_factor hu hR (show R.natDegree=e by rfl)
  (.inl rfl) h1e (show weighted (C u*R^1) k (4*k+x) by rw[←heq];exact wq)
 simp only[one_mul] at hH
 have hlocal (i:I):∃r:ℕ,Sharp (moved (a i) (b i) R) r:=
  linear_moved _ _ (moved_full _ _ (isPrimitive_primPart Q))
   (fun T hT hi=>hlin T hT (hi.trans hd))
 choose r hr using hlocal
 let c (i:I):=rootMultiplicity (a i) u
 let w (i:I):=rootMultiplicity (a i) (resultant R P e 5)
 have br (i:I):r i≤e:=by
  have hh:=(hr i).bound
  rw[moved_natDegree] at hh
  exact hh
 have eqs (i:I):s i≤r i+c i+(if c i+0=0 then 0 else 1) ∧
   s i*r i≤w i+0*r i:=by
  have h:=centered hp hR (show R.natDegree=e by rfl) (by decide:0<1) h1e hu heq
   hrel hrow i (br i) (hr i).exactAt
  have hv:exception (c i) 1 (r i) (s i)=0:=
   h.2.1.resolve_right (fun hn=>hn.2.2 (hr i))
  exact⟨by simpa only[hv,one_mul] using (show
    s i≤1*r i+c i+(if c i+exception (c i) 1 (r i) (s i)=0 then 0 else 1)
    from h.1),by rw[←hv];exact h.2.2⟩
 refine contactDual5 univ s r c (fun _=>0) w e k x E H
  (by simpa using hI) he hk hk' hE (fun i _=>br i)
  (fun _ _=> .inl rfl) (fun i _=>hs i) (fun i _=>(eqs i).1)
  (fun i _=>(eqs i).2) ?_ ?_ (by simp)
 · exact le_trans (Nat.add_le_add_right (sum_multiplicities ha u) H) hH
 exact le_trans (sum_multiplicities ha _) (degree_resultant hwR wp)

theorem sum_quad(hI:Fintype.card I=262144)(ha:Function.Injective a)
  (hk:132039≤k)(hk':k≤132282)(hE:E≤2422)
  (hp:P.natDegree≤5)(wp:weighted P k (5*k+x))
  (wq:weighted Q k (4*k+x))(hQ:Q≠0)(hrel:IsRelPrime P Q)
  (hs:∀i,s i≤6)(hrow:smallRows P Q a b s)
  (ht:(2:K)≠0)(heq:Q=C u*R^n)
  (hR:Prime R)(hr₂:R.natDegree=2)(hn:n=1∨n=2):
  50*(∑i,s i)+71*E≤50*(2*262144+3*k+800)+71*x:=by
 have hu:u≠0:=by intro h;rw[h,map_zero,zero_mul] at heq;exact hQ heq
 have he:n*2≤4:=by omega
 obtain⟨H,hwR,hH⟩:=weighted_factor hu hR.ne_zero hr₂
  (by omega:n=1∨(n=2∧2=2)) he (show weighted (C u*R^n) k (4*k+x) by rw[←heq];exact wq)
 rw[mul_comm n 2] at hH
 have hprim:=hR.irreducible.isPrimitive (by omega)
 have hlocal (i:I):=exact_quad (moved_full (a i) (b i) hprim)
  (by rw[moved_natDegree,hr₂])
 choose r br hh hcase using hlocal
 let c (i:I):=rootMultiplicity (a i) u
 let v (i:I):=exception (c i) n (r i) (s i)
 let w (i:I):=rootMultiplicity (a i) (resultant R P 2 5)
 let z (i:I):=rootMultiplicity (a i) (Quadratic.disc R)
 have hmain (i:I):=centered hp hR.ne_zero hr₂ (by omega:0<n) he hu heq
  hrel hrow i (br i) (hh i)
 have hv (i:I):v i=0∨(v i=1∧r i=1∧c i=0 ∧
   ((moved (a i) (b i) R).coeff 1).coeff 0=0):=by
  rcases (hmain i).2.1 with h|⟨h,h₀,ha⟩
  · exact .inl h
  have hb:=(hcase i).resolve_left ha
  exact .inr ⟨h,hb.1,h₀,hb.2⟩
 have hd (i:I):r i*(r i-1)+v i≤z i:=by
  have hv':=hv i
  have hdiv:=Quadratic.disc_dvd (br i) (by omega:v i≤1)
   (R:=moved (a i) (b i) R) (fun ht=>by
    rcases hv' with h|⟨_,h,_,hs⟩
    · omega
    exact⟨h,hs⟩) (hh i).low
  have hdeg:(R.map (taylorAlgHom (a i)).toRingHom).natDegree≤2:=
   natDegree_map_le.trans hr₂.le
  rw[moved_def,Quadratic.disc_taylor hdeg,Quadratic.disc_map,xd_taylor] at hdiv
  exact(le_rootMultiplicity_iff (Quadratic.disc_ne ht hR hr₂)).mpr hdiv
 refine contactQuadratic5 univ s r c v w z n k x E H
  (by simpa using hI) (by omega) (by omega) hk hk' hE (fun i _=>br i)
  (fun i _=>by have:=hv i;omega) (fun i _=>hs i)
  (fun i _=>(hmain i).1) (fun i _=>(hmain i).2.2) (fun i _=>hd i) ?_ ?_ ?_
 · exact le_trans (Nat.add_le_add_right (sum_multiplicities ha u) _) hH
 · exact le_trans (sum_multiplicities ha _) (degree_resultant hwR wp)
 exact le_trans (sum_multiplicities ha _) (Quadratic.disc_degree hwR)

end Koala29.Contact.Syl
end
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Polynomial Classical
variable{K I J R:Type} [Field K][Fintype I][Fintype J][Fintype R]
variable[Infinite K][NeZero (2:K)]{F:Global K}{h x:ℕ}
theorem Sites.quintic(z:Sites K I J R h)(hl:968≤h)(hu:h≤1211)
  (hF:Prime F)(hz:MvPolynomial.degreeOf 2 F=1)(hq:F.support.sup jet=5)
  (hx:altitude (131071+h) F=5*(131071+h)-1+x)
  (hc:Rational.SmallFactors (Rational.bi K (layer 1 F))):
  ∀s:I→ℕ,z.atOrder F 6 s →
   50*(∑i,s i)+71*z.faults F≤50*(2*262144+3*(131071+h)+800)+71*x:=by
 intro s hs
 obtain⟨hQ,hrel⟩:=Rational.relation hF hz
 obtain⟨hp,wp,hd,wq⟩:=Rational.quintic_layers (by omega:0<131071+h) hq hx
 let a:=fun i=>Rational.includeK K (z.x i)
 let b:=fun i=>Rational.includeK K (z.r i)
 have ha:Function.Injective a:=by
  intro i j hij
  have h:=(Rational.includeK K).injective hij
  have he:Sum.inl (β:=J ⊕ R) i=Sum.inl j:=z.separate h
  exact Sum.inl.inj he
 have hrow:Syl.smallRows (Rational.bi K (layer 0 F)) (Rational.bi K (layer 1 F)) a b s:=
  fun i v=>hs.rows hz i v
 have hs₀:∀i,s i≤6:=hs.upper hz hF hq
 have hk:132039≤131071+h:=by omega
 have hk':131071+h≤132282:=by omega
 have hE:z.faults F≤2422:=(z.faults_le F).trans (by omega)
 rcases hc with hc|⟨u,A,n,heq,hA,hd,hn⟩
 · have:=Syl.sum_linear z.size ha hk hk' hE hp wp hd wq hQ hrel hs₀ hrow hc
   omega
 have ht:(2:Rational.Param K)≠0:=by
  intro ht
  apply NeZero.ne (2:K)
  apply(Rational.includeK K).injective
  simpa only[map_ofNat,map_zero] using ht
 have:=Syl.sum_quad z.size ha hk hk' hE hp wp wq hQ hrel hs₀ hrow ht heq hA hd hn
 omega

end Koala29.Contact
end
