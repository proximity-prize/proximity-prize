import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import ProximityPrize.SubmissionLower.Iris7112
import ProximityPrize.SubmissionLower.ContactSites
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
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
import ProximityPrize.SubmissionLower.QuinticBooks2
import Mathlib.Algebra.BigOperators.Intervals
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace Koala29.Vertical
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
open Polynomial
open scoped Polynomial Classical
variable{K:Type*} [Field K]{L T den:(Polynomial K)}{d w j:ℕ}
set_option maxHeartbeats 1100000
/-- Divide in one variable and use the exact top degree on the first factor. -/
private lemma tight_split{u v N:ℕ}{A B P:(Polynomial K)}(ha:A≠0)
  (hc:IsCoprime A B)(hu:A.natDegree=u)(hv:B.natDegree≤v)
  (hm:u+v≤N)(hp:P.natDegree≤N):
  ∃U V:(Polynomial K),U.natDegree+u≤N∧V.natDegree+v≤N∧P=A*U+B*V:=by
 obtain⟨a,b,hab⟩:=hc
 let V:=(P*b)%A
 let U:=P*a+B*((P*b)/A)
 have heq:P=A*U+B*V:=by
  dsimp only[U,V]
  linear_combination -P*hab-B*(EuclideanDomain.mod_add_div (P*b) A)
 have hV:V.natDegree≤u:=by
  rw[←hu]
  exact natDegree_le_natDegree (Polynomial.degree_mod_lt (P*b) ha).le
 refine⟨U,V,?_,by omega,heq⟩
 by_cases hU:U=0
 · rw[hU,natDegree_zero];omega
 have hprod:(B*V).natDegree≤N:=
  natDegree_mul_le.trans ((Nat.add_le_add hv hV).trans (by omega))
 have hA:(A*U).natDegree≤N:=by
  rw[show A*U=P-B*V by linear_combination -heq]
  exact natDegree_sub_le _ _ |>.trans (max_le hp hprod)
 rw[natDegree_mul ha hU,hu] at hA
 omega
private lemma projection_split(hl:L≠0)(ht:T≠0)(hc:IsCoprime L T)
  (hl4:L.natDegree≤4)(ht5:T.natDegree≤5)
  (hu:L.natDegree=4∨T.natDegree=5)(hd:w+1+4≤d)
  {P:(Polynomial K)}(hp:P.natDegree≤d+4*(w+1)):
  ∃U V:(Polynomial K),U.natDegree≤d+4*w∧V.natDegree≤d-1+4*w∧P=L*U+T*V:=by
 rcases hu with h|h
 · obtain⟨U,V,h₁,h₂,h₃⟩:=tight_split hl hc h ht5 (by omega) hp
   exact⟨U,V,by omega,by omega,h₃⟩
 obtain⟨V,U,h₁,h₂,h₃⟩:=tight_split ht hc.symm h hl4 (by omega) hp
 exact⟨U,V,by omega,by omega,h₃.trans (add_comm ..)⟩
/-- The Y-polynomials at any fixed vertical level include the whole degree
interval. The statement permits applying a linear map before taking the span. -/
theorem projection_mem{V:Type*} [AddCommGroup V][Module K V]
  (hl:L≠0)(ht:T≠0)(hc:IsCoprime L T)
  (hl4:L.natDegree≤4)(ht5:T.natDegree≤5)
  (hu:L.natDegree=4∨T.natDegree=5)(hd:w+4≤d)
  (q:(Polynomial K) →ₗ[K] V)(S:Submodule K V)
  (hgen:∀m n:ℕ,n≤w→m+n≤d→ q (Polynomial.X^m*T^n*L^(w-n))∈S)
  (P:(Polynomial K))(hp:P.natDegree≤d+4*w):q P∈S:=by
 induction w generalizing d q P with
 | zero=>
  rw[P.as_sum_range_C_mul_X_pow]
  rw[map_sum]
  refine Submodule.sum_mem _ fun i hi=> ?_
  have hi':=Finset.mem_range.mp hi
  have hx:q (Polynomial.X^i)∈S:=by simpa using hgen i 0 le_rfl (by omega)
  rw[C_mul',map_smul]
  exact S.smul_mem _ hx
 | succ w ih=>
  obtain⟨U,V,hU,hV,rfl⟩:=projection_split hl ht hc hl4 ht5 hu hd hp
  rw[map_add]
  apply S.add_mem
  · apply ih (d:=d) (by omega) (q.comp (Algebra.lmul K (Polynomial K) L)) _ U hU
    intro m n hn hmn
    change q (L*(Polynomial.X^m*T^n*L^(w-n)))∈S
    have h:=hgen m n (by omega) hmn
    rwa[show w+1-n=w-n+1 by omega,pow_succ,←mul_assoc,
     mul_comm _ L] at h
  · apply ih (d:=d-1) (by omega) (q.comp (Algebra.lmul K (Polynomial K) T)) _ V hV
    intro m n hn hmn
    change q (T*(Polynomial.X^m*T^n*L^(w-n)))∈S
    have h:=hgen m (n+1) (by omega) (by omega)
    rw[show w+1-(n+1)=w-n by omega,pow_succ] at h
    convert h using 2
    ring
/-- At vertical level w we attain the entire degree bound. -/
theorem projection_span(hl:L≠0)(ht:T≠0)(hc:IsCoprime L T)
  (hl4:L.natDegree≤4)(ht5:T.natDegree≤5)
  (hu:L.natDegree=4∨T.natDegree=5)(hd:w+4≤d):
  Submodule.span K {P:(Polynomial K) | ∃m n:ℕ,n≤w∧m+n≤d∧P=Polynomial.X^m*T^n*L^(w-n)} =
   degreeLE K (↑(d+4*w):WithBot ℕ):=by
 refine le_antisymm (Submodule.span_le.mpr ?_) ?_
 · rintro _ ⟨m,n,hn,hmn,rfl⟩
   apply mem_degreeLE.mpr
   apply natDegree_le_iff_degree_le.mp
   refine natDegree_mul_le.trans ?_
   have h₁:=natDegree_mul_le (p:=(Polynomial.X:(Polynomial K))^m) (q:=T^n)
   rw[natDegree_pow,natDegree_pow,natDegree_X,mul_one] at h₁
   rw[natDegree_pow]
   have h₂:=Nat.mul_le_mul_left n ht5
   have h₃:=Nat.mul_le_mul_left (w-n) hl4
   omega
 · intro P hp
   apply projection_mem hl ht hc hl4 ht5 hu hd (LinearMap.id:(Polynomial K) →ₗ[K] (Polynomial K)) _ _ P
   · exact natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp hp)
   · exact fun m n hn hmn=>Submodule.subset_span ⟨m,n,hn,hmn,rfl⟩
/-- Select exactly the desired number of original indices. -/
private lemma select_indices{ι V:Type*} [AddCommGroup V][Module K V]
  (A:Finset ι)(f:ι→V){n:ℕ}
  (hr:n≤Module.finrank K (Submodule.span K (Set.range fun z:A=>f z.val))):
  ∃I:Finset ι,I.card=n∧I⊆A∧LinearIndependent K (fun z:I=>f z.val):=by
 obtain⟨κ,a,ha,he,hli⟩:=exists_linearIndependent' K (fun z:A=>f z.val)
 letI:Finite κ:=Finite.of_injective _ ha
 letI:Fintype κ:=Fintype.ofFinite _
 rw[←he,finrank_span_eq_card hli] at hr
 obtain⟨e⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin n)≤Fintype.card κ by simpa using hr)
 let g:Fin n ↪ ι:=
  ⟨fun i=>(a (e i)).val,Subtype.val_injective.comp (ha.comp e.injective)⟩
 let I:=Finset.univ.map g
 have hx:∀z:I, ∃i:Fin n,g i=z.val:=by
  intro z
  obtain⟨i,_,hi⟩:=Finset.mem_map.mp z.property
  exact⟨i,hi⟩
 choose b hb using hx
 have hinj:Function.Injective b:=by
  intro i j hij
  exact Subtype.ext ((hb i).symm.trans ((congrArg g hij).trans (hb j)))
 refine⟨I,by simp[I],?_,?_⟩
 · intro z hz
   obtain⟨i,_,rfl⟩:=Finset.mem_map.mp hz
   exact(a (e i)).property
 · have h:=(hli.comp e e.injective).comp b hinj
   change LinearIndependent K (fun z:I=>f (g (b z))) at h
   simpa only[hb] using h
theorem projection_independent(hl:L≠0)(ht:T≠0)(hc:IsCoprime L T)
  (hl4:L.natDegree≤4)(ht5:T.natDegree≤5)
  (hu:L.natDegree=4∨T.natDegree=5)(hd:w+4≤d)
  (hden:4≤den.natDegree):
  ∃I:Finset (ℕ×ℕ),I.card=min (4*j) (d+4*w+1) ∧
   (∀z∈I,z.2≤w∧z.1+z.2≤d) ∧
   LinearIndependent K (fun z:I=>Ideal.Quotient.mk (Ideal.span {den^j})
    (Polynomial.X^z.val.1*T^z.val.2*L^(w-z.val.2))):=by
 let n:=min (4*j) (d+4*w+1)
 let J:=Ideal.span ({den^j}:Set (Polynomial K))
 let q:(Polynomial K) →ₗ[K] ((Polynomial K) ⧸ J):=(Ideal.Quotient.mkₐ K J).toLinearMap
 let f:=fun z:ℕ×ℕ=>q (Polynomial.X^z.1*T^z.2*L^(w-z.2))
 let A:=((Finset.range (d+1)).product (Finset.range (w+1))).filter
  (fun z=>z.1+z.2≤d)
 have hA (z:ℕ×ℕ):z∈A↔z.2≤w∧z.1+z.2≤d:=by
  constructor
  · intro hz
    obtain⟨hzl,hzg⟩:=Finset.mem_filter.mp hz
    have hzr:=Finset.mem_range.mp (Finset.mem_product.mp hzl).2
    exact⟨Nat.le_of_lt_succ hzr,hzg⟩
  · rintro ⟨ht,h⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
     ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,h⟩
 let S:=Submodule.span K (Set.range fun z:A=>f z.val)
 have hgen:∀m t:ℕ,t≤w→m+t≤d→ q (Polynomial.X^m*T^t*L^(w-t))∈S:=by
  intro m t ht hm
  exact Submodule.subset_span ⟨⟨(m,t),(hA _).mpr ⟨ht,hm⟩⟩,rfl⟩
 have hmem:∀p:degreeLT K n,q p.val∈S:=by
  intro p
  apply projection_mem hl ht hc hl4 ht5 hu hd q S hgen
  by_cases hp:p.val=0
  · rw[hp,natDegree_zero];omega
  have hu:=(natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)
  unfold n at hu
  omega
 let φ:degreeLT K n →ₗ[K] S:=(q.comp (degreeLT K n).subtype).codRestrict S hmem
 have hinj:Function.Injective φ:=by
  rw[injective_iff_map_eq_zero]
  intro P hP
  apply Subtype.ext
  change P.val=0
  by_contra hne
  have hv:Ideal.Quotient.mk J P.val=0:=congrArg Subtype.val hP
  have hdvd:den^j∣P.val:=Ideal.mem_span_singleton.mp
   ((Ideal.Quotient.eq_zero_iff_mem).mp hv)
  have he:=natDegree_le_of_dvd hdvd hne
  rw[natDegree_pow] at he
  have hm:=Nat.mul_le_mul_left j hden
  rw[Nat.mul_comm j 4] at hm
  have hp:=(natDegree_lt_iff_degree_lt hne).mpr (mem_degreeLT.mp P.property)
  unfold n at hp
  omega
 haveI:FiniteDimensional K S:=Module.Finite.span_of_finite K (Set.finite_range _)
 have hr:=LinearMap.finrank_le_finrank_of_injective hinj
 rw[(degreeLTEquiv K n).finrank_eq,Module.finrank_pi_fintype] at hr
 have hn:n≤Module.finrank K S:=by simpa using hr
 obtain⟨I,hI,hsub,hind⟩:=select_indices A f hn
 exact⟨I,hI,fun z hz=>(hA z).mp (hsub hz),hind⟩
end Koala29.Vertical
noncomputable section
namespace Koala29.Vertical
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1200000
section
open Polynomial IsLocalization
open scoped nonZeroDivisors Polynomial
private theorem coprime_of_common_degree_zero{R K:Type*} [CommRing R][IsDomain R]
  [NormalizedGCDMonoid R][Field K][Algebra R K][IsFractionRing R K]{L T:(Polynomial R)}
  (hl:L≠0)(hcop:∀D,D∣L→D∣T→D.natDegree=0):
  IsCoprime (L.map (algebraMap R K)) (T.map (algebraMap R K)):=by
 have inj:=IsFractionRing.injective R K
 apply IsRelPrime.isCoprime
 intro p hp hq
 have hp₀:p≠0:=by
  intro hz
  rw[hz,zero_dvd_iff] at hp
  apply hl
  apply Polynomial.map_injective _ inj
  rw[Polynomial.map_zero]
  exact hp
 let q:=integerNormalization R⁰ p
 obtain⟨c,hc,(he:q.map _=_)⟩:=integerNormalization_spec R⁰ p
 rw[Algebra.smul_def,Polynomial.algebraMap_apply] at he
 have hc₀:algebraMap R K c≠0:=by
  intro h
  exact nonZeroDivisors.ne_zero hc (inj (h.trans (map_zero _).symm))
 have hc₁:IsUnit (C (algebraMap R K c)):=(isUnit_iff_ne_zero.mpr hc₀).map _
 have hd:q.primPart.map (algebraMap R K)∣p:=by
  apply hc₁.dvd_mul_left.mp
  rw[←he]
  conv_rhs=>rw[q.eq_C_content_mul_primPart,Polynomial.map_mul]
  exact dvd_mul_left _ _
 have hq₀:=hcop _ ((q.isPrimitive_primPart.dvd_iff_fraction_map_dvd_fraction_map K).mpr
   (hd.trans hp)) ((q.isPrimitive_primPart.dvd_iff_fraction_map_dvd_fraction_map K).mpr
   (hd.trans hq))
 rw[natDegree_primPart] at hq₀
 apply Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R:=R) hp₀
 change IsUnit q.primPart
 rw[eq_C_of_natDegree_eq_zero hq₀]
 exact isUnit_primPart_C _
end
open MvPolynomial
private def seedSum{Ω:Type*} [Field Ω]{A B:ℕ}(f:Fin A→Fin B→Ω):
  MvPolynomial (Fin 2) Ω:=
 ∑a, ∑b,C (f a b)*(MvPolynomial.X 0^a.val*MvPolynomial.X 1^b.val)
private theorem seedSum_zero{Ω:Type*} [Field Ω]{A B:ℕ}(f:Fin A→Fin B→Ω)
  (h:seedSum f=0):∀a b,f a b=0:=by
 classical
 let M (a:Fin A) (b:Fin B):Fin 2 →₀ ℕ:=
  Finsupp.single 0 a.val+Finsupp.single 1 b.val
 intro a b
 have hi (u:Fin A) (v:Fin B):M u v=M a b↔u=a∧v=b:=by
  constructor
  · intro he
    have h₀:=DFunLike.congr_fun he 0
    have h₁:=DFunLike.congr_fun he 1
    simp[M,Finsupp.single_apply] at h₀ h₁
    exact⟨Fin.ext h₀,Fin.ext h₁⟩
  · rintro ⟨rfl,rfl⟩
    rfl
 have hc:=congrArg (fun (P:MvPolynomial (Fin 2) Ω)=>P.coeff (M a b)) h
 simp only[seedSum,coeff_sum,coeff_C_mul,X_pow_eq_monomial,monomial_mul,one_mul,
  coeff_monomial] at hc
 change (∑u, ∑v,f u v*if M u v=M a b then 1 else 0)=0 at hc
 simpa[hi,ite_and] using hc
private theorem image_seedSum{Ω K:Type*} [Field Ω][Field K]{A B:ℕ}
  (κ:MvPolynomial (Fin 2) Ω →+* K)
  (L T:MvPolynomial (Fin 3) Ω)(f:Fin A→Fin B→Ω)(m n w:ℕ):
  let ρ:=(Polynomial.mapRingHom κ).comp (MvPolynomial.finSuccEquiv Ω 2).toRingHom
  ρ (∑a, ∑b,C (f a b) *
   (MvPolynomial.X 0^m*T^n*MvPolynomial.X 1^a.val*MvPolynomial.X 2^b.val*L^(w-n))) =
   κ (seedSum f)•(Polynomial.X^m*ρ T^n*ρ L^(w-n)):=by
 intro ρ
 have h₀:ρ (MvPolynomial.X 0)=Polynomial.X:=by
  change ((MvPolynomial.finSuccEquiv Ω 2 (MvPolynomial.X 0)).map κ)=_
  rw[finSuccEquiv_X_zero,Polynomial.map_X]
 have h₁ (i:Fin 2):ρ (MvPolynomial.X i.succ)=Polynomial.C (κ (MvPolynomial.X i)):=by
  change ((MvPolynomial.finSuccEquiv Ω 2 (MvPolynomial.X i.succ)).map κ)=_
  rw[finSuccEquiv_X_succ,Polynomial.map_C]
 have hc (c:Ω):ρ (C c)=Polynomial.C (κ (C c)):=by
  change ((MvPolynomial.finSuccEquiv Ω 2 (C c)).map κ)=_
  rw[finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply,Polynomial.map_C]
 rw[Polynomial.smul_eq_C_mul]
 simp only[seedSum,map_sum,Finset.sum_mul,map_mul,map_pow,hc,h₀]
 refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=> ?_
 rw[show(1:Fin 3)=(0:Fin 2).succ from rfl,
   show(2:Fin 3)=(1:Fin 2).succ from rfl,h₁,h₁]
 ring
section
open scoped Polynomial
private theorem quotient_coefficients{K ι:Type*} [Field K][Fintype ι]
  {M:ι→(Polynomial K)}{q:(Polynomial K)}
  (hi:LinearIndependent K (fun i=>Ideal.Quotient.mk (Ideal.span {q}) (M i)))
  (f:ι→K)(hd:q∣ ∑i,f i•M i):∀i,f i=0:=by
 apply Fintype.linearIndependent_iff.mp hi
 have hz:Ideal.Quotient.mkₐ K (Ideal.span {q}) (∑i,f i•M i)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
 simpa only[map_sum,map_smul,Ideal.Quotient.mkₐ_eq_mk] using hz
end
theorem lift_independent{Ω:Type*} [Field Ω]{L T den:MvPolynomial (Fin 3) Ω}
  {d w j:ℕ}(hl:L≠0)(ht:T≠0)
  (hcop:∀D,D∣L→D∣T→degreeOf 0 D=0)
  (hl4:degreeOf 0 L≤4)(ht5:degreeOf 0 T≤5)
  (hu:degreeOf 0 L=4∨degreeOf 0 T=5)(hd:w+4≤d)
  (hden:4≤degreeOf 0 den):
  ∃I:Fin (min (4*j) (d+4*w+1))→ℕ×ℕ,
   (∀i,(I i).2≤w∧(I i).1+(I i).2≤d) ∧
   ∀A B:ℕ, ∀f:Fin (min (4*j) (d+4*w+1))→Fin A→Fin B→Ω,
    den^j∣ ∑i, ∑a, ∑b,C (f i a b) *
     (MvPolynomial.X 0^(I i).1*T^(I i).2*MvPolynomial.X 1^a.val*MvPolynomial.X 2^b.val*L^(w-(I i).2)) →
    ∀i a b,f i a b=0:=by
 classical
 let R:=MvPolynomial (Fin 2) Ω
 let K:=FractionRing R
 let κ:=algebraMap R K
 have inj:Function.Injective κ:=IsFractionRing.injective _ _
 let E:=MvPolynomial.finSuccEquiv Ω 2
 let ρ:=(Polynomial.mapRingHom κ).comp E.toRingHom
 have deg (P:MvPolynomial (Fin 3) Ω):(ρ P).natDegree=degreeOf 0 P:=by
  change ((E P).map κ).natDegree=_
  rw[Polynomial.natDegree_map_eq_of_injective inj]
  exact MvPolynomial.natDegree_finSuccEquiv P
 have nonzero (P:MvPolynomial (Fin 3) Ω) (hp:P≠0):ρ P≠0:=by
  intro h
  apply hp
  apply E.injective
  apply Polynomial.map_injective κ inj
  change ρ P=ρ 0
  rw[map_zero,h]
 have hc:IsCoprime (ρ L) (ρ T):=by
  letI:NormalizedGCDMonoid R:=Classical.choice inferInstance
  apply coprime_of_common_degree_zero (show E L≠0 from (map_ne_zero_iff _ E.injective).mpr hl)
  intro D hL hT
  have hd (P:MvPolynomial (Fin 3) Ω) (h:D∣E P):E.symm D∣P:=by
   simpa using map_dvd E.symm h
  have h:=hcop _ (hd L hL) (hd T hT)
  rw[←MvPolynomial.natDegree_finSuccEquiv] at h
  exact(congrArg Polynomial.natDegree (E.apply_symm_apply D)).symm.trans h
 obtain⟨S,hS,hb,hi⟩:=
  projection_independent (K:=K) (L:=ρ L) (T:=ρ T) (d:=d) (w:=w) (j:=j) (den:=ρ den)
   (nonzero L hl) (nonzero T ht) hc
   (by rw[deg];exact hl4) (by rw[deg];exact ht5)
   (by rw[deg,deg];exact hu) hd (by rw[deg];exact hden)
 let e:=(Finset.equivFinOfCardEq hS).symm
 let I:=fun i=>(e i).val
 refine⟨I,fun i=>hb _ (e i).property,?_⟩
 intro A B f hf
 have hf':=map_dvd ρ hf
 rw[map_pow,map_sum] at hf'
 have hrel:ρ den^j∣ ∑i,κ (seedSum (f i)) •
   (Polynomial.X^(I i).1*ρ T^(I i).2*ρ L^(w-(I i).2)):=by
  convert hf' using 1
  refine Finset.sum_congr rfl fun i _=> ?_
  exact(image_seedSum κ L T (f i) _ _ _).symm
 have hzero:=quotient_coefficients (hi.comp e e.injective) _ hrel
 intro i
 exact seedSum_zero _ (inj ((hzero i).trans (map_zero κ).symm))
end Koala29.Vertical
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
section
open MvPolynomial
open scoped Classical
/-- A rational presentation over the three base coordinates must retain the full
plane width. Cancelling a common divisor cannot decrease that width. -/
private theorem free_core_of_width{k E:Type} [Field k][Field E]
  (b:Fin 3→Fin 5)(hb:Function.Injective b)(hzero:b 0=0)
  (hskip:∀i,b i≠1∧b i≠2)
  (p:MvPolynomial (Fin 5) k →+* E)
  (hbase:∀A:MvPolynomial (Fin 3) k,A≠0→p (rename b A)≠0)
  (hwidth:∀Q,degreeOf 2 Q=0→Q≠0→p Q=0 →
   5≤Q.support.sup (fun m=>m 0+m 1+m 2))
  {L T:MvPolynomial (Fin 3) k}
  (hL:L≠0)
  (hr:p (rename b L)*p (MvPolynomial.X 1)=p (rename b T))
  (hl:degreeOf 0 L≤4)(ht:degreeOf 0 T≤5):
  T≠0∧(∀D,D∣L→D∣T→degreeOf 0 D=0) ∧
   (degreeOf 0 L=4∨degreeOf 0 T=5):=by
 have missing (A:MvPolynomial (Fin 3) k) (j:Fin 5) (hj:j=1∨j=2):
   degreeOf j (rename b A)=0:=by
  by_contra hn
  obtain⟨i,_,hi⟩:=mem_vars_rename b A (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  rcases hj with rfl | rfl
  · exact(hskip i).1 hi
  exact(hskip i).2 hi
 have d₀ (A:MvPolynomial (Fin 3) k):
   degreeOf 0 (rename b A)=degreeOf 0 A:=
  hzero ▸ degreeOf_rename_of_injective (p:=A) hb 0
 have d₁ (A:MvPolynomial (Fin 3) k):=missing A 1 (Or.inl rfl)
 have d₂ (A:MvPolynomial (Fin 3) k):=missing A 2 (Or.inr rfl)
 have lower (A B:MvPolynomial (Fin 3) k) (ha:A≠0)
   (he:p (rename b A)*p (MvPolynomial.X 1)=p (rename b B)):
   5≤ max (degreeOf 0 A+1) (degreeOf 0 B):=by
  let U:=rename b A*MvPolynomial.X 1
  have hA:rename b A≠0:=(map_ne_zero_iff _ (rename_injective _ hb)).mpr ha
  have degree (j:Fin 5):
    degreeOf j U=degreeOf j (rename b A)+(if j=1 then 1 else 0):=by
   unfold U
   rw[degreeOf_mul_eq hA (X_ne_zero _),degreeOf_X]
  have hu₀:degreeOf 0 U=degreeOf 0 A:=by rw[degree,d₀,if_neg (by decide),add_zero]
  have hu₁:degreeOf 1 U=1:=by rw[degree,d₁,if_pos rfl,zero_add]
  have hu₂:degreeOf 2 U=0:=by rw[degree,d₂,if_neg (by decide)]
  have hn:U-rename b B≠0:=by
   intro h
   rw[sub_eq_zero.mp h,d₁] at hu₁
   contradiction
  have hfree:degreeOf 2 (U-rename b B)=0:=by
   apply Nat.eq_zero_of_le_zero
   exact(degreeOf_sub_le _ _ _).trans (max_le hu₂.le (d₂ B).le)
  have hz:p (U-rename b B)=0:=by
   change p (rename b A*MvPolynomial.X 1-rename b B)=0
   rw[map_sub,map_mul,he,sub_self]
  refine(hwidth _ hfree hn hz).trans (Finset.sup_le ?_)
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hm) with hm | hm
  · have h₀:=(monomial_le_degreeOf 0 hm).trans hu₀.le
    have h₁:=(monomial_le_degreeOf 1 hm).trans hu₁.le
    have h₂:=(monomial_le_degreeOf 2 hm).trans hu₂.le
    exact le_max_of_le_left (by omega)
  have h₀:=(monomial_le_degreeOf 0 hm).trans (d₀ B).le
  have h₁:=(monomial_le_degreeOf 1 hm).trans (d₁ B).le
  have h₂:=(monomial_le_degreeOf 2 hm).trans (d₂ B).le
  exact le_max_of_le_right (by omega)
 have hT:T≠0:=by
  intro h
  rw[h,map_zero,map_zero] at hr
  have hu:=(mul_eq_zero.mp hr).resolve_left (hbase L hL)
  have hw:=lower 1 0 one_ne_zero (by rw[hu,mul_zero,map_zero,map_zero])
  rw[degreeOf_one,degreeOf_zero] at hw
  omega
 refine⟨hT,?_,?_⟩
 · rintro D ⟨A,rfl⟩ ⟨B,rfl⟩
   have hd:=left_ne_zero_of_mul hL
   have ha:=right_ne_zero_of_mul hL
   have hb':=right_ne_zero_of_mul hT
   simp only[map_mul,mul_assoc] at hr
   have hw:=lower A B ha (mul_left_cancel₀ (hbase D hd) hr)
   rw[degreeOf_mul_eq hd ha] at hl
   rw[degreeOf_mul_eq hd hb'] at ht
   omega
 have hw:=lower L T hL hr
 omega
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{P:Ideal R}{F:R}{H:Flow.Raw}{G:Root F}
 [Fact (Irreducible (plane F))]{L T den num:V₃}{d:ℕ}
/-- The two coefficients are coprime in the horizontal variable, and one
of them attains its full degree. Seed-only common factors are allowed. -/
theorem Data.free_core(g:Data F H G (planeA F) (planeB F) L T den num)
  (l:PlaneLaw P F d)(hx:planeX F=5)(hy:planeY F=1):
  T≠0∧(∀D,D∣L→D∣T→degreeOf 0 D=0) ∧
   (degreeOf 0 L=4∨degreeOf 0 T=5):=by
 refine free_core_of_width baseSlots base_inj rfl (by decide) (residue F) ?_ ?_
  g.lead ?_ (g.lead_bound 0) (g.top_bound 0)
 · intro A ha
   rw[residue_base]
   exact inject_ne ha
 · intro Q hfree hn hz
   change 5≤planeX Q
   have hf:=residue_dvd l.prime l.free (by omega:0<planeY F) hfree hz
   exact hx.ge.trans (Flow.width_dvd hf hn)
 · have he:residue F (MvPolynomial.X 1)=AdjoinRoot.root (plane F):=by
    change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1))=_
    rw[plane_X]
    rfl
   rw[residue_base,residue_base,he]
   exact g.root
end
end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace JetVolume7111.Graph
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option synthInstance.maxHeartbeats 180000
open Polynomial Module Finset
open scoped Polynomial
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
section Filtration
variable{k R V:Type} [Field k][CommRing R][IsDomain R][IsGCDMonoid R][Algebra k R]
variable[AddCommGroup V][Module k V][Module.Finite k V]
local notation "F" => FractionRing R
local notation "ι" => algebraMap R F
theorem finish_partial_jet{h:ℕ}{P:R[X]}{D N:R}
  (hd:P.natDegree≤h)(hz:∀i<h+1,jet D N i P=0):P=0:=by
 have hzero:taylor (ι N/ι D) (P.map ι)=0:=by
  ext i
  rw[coeff_zero]
  by_cases hi:i<h+1
  · exact hz i hi
  apply coeff_eq_zero_of_natDegree_lt
  rw[natDegree_taylor]
  exact(natDegree_map_le.trans hd).trans_lt (by omega)
 exact(Polynomial.map_eq_zero_iff (IsFractionRing.injective R F)).mp
  ((taylor_eq_zero _ _).mp hzero)
/-- Summing the bounds for the successive kernels does not charge the
ambient system again. Only the dimension of its polynomial image enters. -/
theorem filtered_prefix{D N:R}(hD:D≠0)(hc:IsRelPrime D N)
  (P:V →ₗ[k] R[X]){h H:ℕ}(hh:h≤H)(hd:∀z,(P z).natDegree≤H)
  (hend:∀z,(∀i<h+1,jet D N i (P z)=0)→ P z=0)
  (L:ℕ→ℚ)(step:∀j≤h, ∀(U:Type)[AddCommGroup U][Module k U][Module.Finite k U]
   (G:U →ₗ[k] R[X]),(∀z,G z∈LinearMap.range P) →
   (∀z, ∀i<j,jet D N i (G z)=0) →
   ∀(W:Submodule k U),(∀z,z∈W↔ ∀i<j+1,jet D N i (G z)=0) →
   (finrank k U:ℚ)≤finrank k W+L j):
  (finrank k (LinearMap.range P):ℚ)≤ ∑j∈range (h+1),L j:=by
 have go (a:ℕ):∀j,j+a=h+1 →
   ∀(U:Type) [AddCommGroup U] [Module k U] [Module.Finite k U]
    (G:U →ₗ[k] R[X]),Function.Injective G →
    (∀z,G z∈LinearMap.range P)→(∀z, ∀i<j,jet D N i (G z)=0) →
    (finrank k U:ℚ)≤ ∑i∈range a,L (h-i):=by
  induction a with
  | zero=>
   intro j hj U _ _ _ G hi hp hz
   have he (z:U):G z=0:=by
    obtain⟨y,hy⟩:=hp z
    rw[←hy]
    apply hend
    intro i hi
    rw[hy]
    exact hz z i (by omega)
   letI:Subsingleton U:=⟨fun z w=>hi ((he z).trans (he w).symm)⟩
   simp[Module.finrank_zero_of_subsingleton]
  | succ a ih=>
   intro j hj U _ _ _ G hi hp hz
   have he (z:U):(G z).natDegree≤j+(H-j):=by
    obtain⟨y,hy⟩:=hp z
    rw[←hy]
    exact(hd y).trans (by omega)
   obtain⟨Q,_,hk⟩:=project hD hc G he hz
   let W:=LinearMap.ker Q
   have hw:∀z,z∈W↔ ∀i<j+1,jet D N i (G z)=0:=hk
   have ht:=step j (by omega) U G hp hz W hw
   rw[sum_range_succ,show h-a=j by omega]
   refine ht.trans (add_le_add_left ?_ _)
   exact ih (j+1) (by omega) W (G.comp W.subtype) (hi.comp W.subtype_injective)
    (fun z=>hp z.val) (fun z=>(hw _).mp z.property)
 rw[←Finset.sum_range_reflect]
 simp only[Nat.add_sub_cancel]
 exact go (h+1) 0 (by omega) _ (LinearMap.range P).subtype
  (LinearMap.range P).subtype_injective (fun z=>z.property) (fun _ _ h=>by omega)
end Filtration
end JetVolume7111.Graph
end
noncomputable section
namespace Iris71.Geo.Radial
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option synthInstance.maxHeartbeats 180000
open MvPolynomial Koala73.Geometry Module JetVolume7111.Graph
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
theorem joint_slice_prefix{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {D N:V₃}{k K₀ p:ℕ}{μ:ℚ}{m:ℕ→ℕ}{u s:ℕ→ℚ}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (hD:D≠0)(hc:IsRelPrime D N)
  (P:V →ₗ[Ω] Polynomial V₃)(hp:∀z,(P z).natDegree≤K₀)
  (hh:k≤K₀)(hend:∀z,(∀i<k+1,JetVolume7111.Graph.jet D N i (P z)=0)→ P z=0)
  (a b w:Fin 3→ℕ)(r:ℕ→Fin 3→ℕ)
  (hd:∀x,degreeOf x D≤w x)
  (hn:∀x,degreeOf x N≤degreeOf x D+a x)
  (hb:∀z x i,(P z).coeff i≠0→degreeOf x ((P z).coeff i)+i*a x≤b x)
  (hr:∀j≤k, ∀x,b x-j*a x+(K₀-j-j)*w x≤r j x)
  (ha:∀j≤k,r j 1<p)
  (he:∀t∈Δ,Z₅ t 4=Z₅ t 3^p)(hy:∀t∈Δ,Y₂ t= ![Z₅ t 3,Z₅ t 0])
  (hreg:∀t∈Δ,aeval (basePoint (Z₅ t)) D≠0)
  (hvan:∀j≤k, ∀z,(∀i<j,JetVolume7111.Graph.jet D N i (P z)=0)→ ∀t∈Δ,
   JetVolume7111.Graph.clear D N (K₀-j) (Polynomial.hasseDeriv j (P z)) ∈
    thick (basePoint (Z₅ t)) (m j))
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:PointPrice Y₂ Δ μ)
  (hm:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*r j 0)≤u j*m j)
  (hcut:∀j≤k,JetVolume7111.Enhanced (r j 0) ↑(r j 1+p*r j 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  (finrank Ω (LinearMap.range P):ℚ)≤ ∑j∈Finset.range (k+1),
   ticket (r j 0) (r j 1+p*r j 2) (s j):=by
 refine JetVolume7111.Graph.filtered_prefix hD hc P hh hp hend _ ?_
 intro j hj U _ _ _ G hG hz W hW
 refine joint_layer (δ:=K₀-j) (p:=p) (m:=m j) (s:=s j) (u:=u j) hD hc G W ?_ hz hW a b w (r j) hd hn ?_
  (hr j hj) (ha j hj) he hy hreg ?_ hi hprice hm (hm' j hj) (hu j hj) (hl j hj)
  (hs j hj) (hcut j hj)
 · intro y
   obtain⟨z,he'⟩:=hG y
   rw[←he',Nat.add_sub_of_le (hj.trans hh)]
   exact hp z
 · intro y x i _
   obtain⟨z,he'⟩:=hG y
   rw[←he']
   exact hb _ _ _
 · intro y t ht
   obtain⟨z,he'⟩:=hG y
   rw[←he']
   exact hvan j hj z (by rw[he'];exact hz y) t ht
end Iris71.Geo.Radial
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option synthInstance.maxHeartbeats 180000
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
section
def wideCharge(d w A B a b K₀ k p:ℕ)(s:ℕ→ℚ):=
 ∑j∈Finset.range (k+1),let r:=dims d w A B a b K₀ j;
               ticket (r 0) (r 1+p*r 2) (s j)
theorem Data.slice_prefix{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {den num L T:V₃}{p i τ t c n k K₀ d w A B a b:ℕ}{μ:ℚ}
  {m:ℕ→ℕ}{u s:ℕ→ℚ}{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (g:Data F H G a b L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)
  (reg:∀z∈Δ,Regular F (jetH H) (botH H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(hm:∀j≤k,t*i+c*j+τ*(m j-1)<n)
  (hcap:k≤K₀)(hd:K₀≤d)(hw:2*K₀≤w)
  (hfact:∀j≤k,(j.factorial:Ω)≠0)
  (Q:V →ₗ[Ω] R)(hq:∀v,Dims (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤K₀)
  (hon:∀v, ∃q,vertical F q=vertical F (Q v) ∧
   ∀z∈Δ,WOrd (jetWeights τ t c) (Z₅ z) (F^i*q) n)
  (ha:∀j≤k,A+a*width d w j (K₀-j)<p)
  (he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:PointPrice Y₂ Δ μ)
  (hμ:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*(dims d w A B a b K₀ j 0))≤u j*m j)
  (hend:∀v,(∀i<k+1,JetVolume7111.Graph.jet den num i (project L T (min w (d+K₀)) (Q v))=0)→project L T (min w (d+K₀)) (Q v)=0)
  (hcut:∀j≤k,let r:=dims d w A B a b K₀ j;
           JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  let P:=(project L T (min w (d+K₀))).comp Q
  (finrank Ω (LinearMap.range P):ℚ)≤wideCharge d w A B a b K₀ k p s:=by
 let P:=(project L T (min w (d+K₀))).comp Q
 have hp (v):(P v).natDegree≤K₀:=(project_degree _ _ _ (Q v)).trans (hk v)
 refine joint_slice_prefix (p:=p) (s:=s) (u:=u) (m:=m) g.live g.cop P hp hcap hend (increment a b)
  (ceiling d (min w (d+K₀)) A B a b) (divisor a b) (dims d w A B a b K₀)
  g.den_bound g.num_bound ?_ ?_ ha he hy (fun z hz=>g.regular _ (reg z hz)) ?_
  hi hprice hμ hm' hu hl hs hcut
 · intro v x l
   simpa only[P,LinearMap.comp_apply,clearing,Nat.add_zero,Nat.zero_add] using
    project_bound (j:=0) (δ:=K₀) (hq v) (by simpa using hk v) g.lead_bound g.top_bound x l
 · intro j hj x
   have h:=size (δ:=K₀-j) ((hj.trans hcap).trans hd) (by omega:2*j≤w) A B a b x
   rw[clearing,add_assoc d j _,Nat.add_sub_of_le (hj.trans hcap)] at h
   exact h
 intro j hj v hjets z hz
 have hk':degreeOf 2 (Q v)≤0+K₀:=by simpa using hk v
 obtain⟨M,hM⟩:=g.divides (j:=0) (δ:=K₀) (k:=j) (hq v) hk'
  (by simpa only[P,LinearMap.comp_apply,clearing,Nat.add_zero] using hjets)
 have hscale:=project_eq (j:=0) (δ:=K₀) (hq v) hk' g.lead g.root
 simp only[clearing,Nat.add_zero] at hscale
 obtain⟨q,heq,hwq⟩:=hon v
 rw[←heq] at hscale hM
 exact law.scaled_order (reg z hz) (tag z hz) ht hc (hwq z hz) (hm j hj)
  (le_max_left (degreeOf 2 q) K₀) hM ((hj.trans hcap).trans (le_max_right _ _))
  (hfact j hj) g.live g.lead ((hp v).trans (Nat.add_sub_of_le (hj.trans hcap)).symm.le)
  (le_min (by omega) (by omega):2*j≤ min w (d+K₀)) g.graph hscale
end
section
structure WideRow(q:Tray) (i τ t c n p M:ℕ) (μ:ℚ) where
 k:ℕ
 m:ℕ→ℕ
 u:ℕ→ℚ
 s:ℕ→ℚ
 hd:k≤q.depth i
 hw:2*k≤q.room i
 hx:∀j≤k,(j.factorial:Ω)≠0
 ht:∀j≤k,t*i+c*j+τ*(m j-1)<n
 ha:∀j≤k,q.sizes i (limit q i) j 1<p
 hm:∀j≤k,0< m j
 hu:∀j≤k,0≤u j
 hl:∀j≤k,u j<1
 hs:∀j≤k,μ*((1-(s j)^2)*(q.sizes i (limit q i) j 0))≤u j*m j
 cut:∀j≤k,let r:=q.sizes i (limit q i) j;
  JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k:ℕ}
variable{μ:ℚ}{q:Tray}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def WideRow.pay(r:WideRow q i τ t c n p M μ):=
 wideCharge (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b (limit q i) r.k p r.s
end
section
structure WidePricing(q:Tray) (i τ t c cut p M R₀:ℕ) (μ:ℚ) (B:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤B j m
 rows:∀n,start i τ t cut≤n→ ∃r:WideRow q i τ t c (n+1) p M μ,
  r.k=min (limit q i) ((n-start i τ t cut)/c)∧r.pay≤residual q i τ t c cut R₀ n B
end
section
def cutWeight(q:Tray)(i j k:ℕ):ℕ:=
 if j≤k∧q.room i-2*k+4≤q.depth i-k then
  min (4*j) (q.depth i-k+4*(q.room i-2*k)+1)*(q.A-q.a*i)*(q.B-q.b*i)
 else 0
def discount(q:Tray)(i j:ℕ):ℕ:=
 ∑k∈range (limit q i+1),cutWeight q i j k
def saving(q:Tray)(I₀:ℕ):ℕ:=
 ∑i∈range I₀, ∑j∈range (limit q 0),discount q i (j+1)
def Pivots(L T den:V₃):Prop:=
 ∀{d w j:ℕ},w+4≤d →
  ∃I:Fin (min (4*j) (d+4*w+1))→ℕ×ℕ,
   (∀i,(I i).2≤w∧(I i).1+(I i).2≤d) ∧
   ∀A B:ℕ, ∀f:Fin (min (4*j) (d+4*w+1))→Fin A→Fin B→Ω,
    den^j∣ ∑i, ∑a, ∑b,C (f i a b) *
     (MvPolynomial.X 0^(I i).1*T^(I i).2*MvPolynomial.X 1^a.val*MvPolynomial.X 2^b.val*L^(w-(I i).2)) →
    ∀i a b,f i a b=0
variable{q:Tray}{i j k m A B:ℕ}{L T den num:V₃}
def sizeCap(q:Tray)(i:ℕ):=min (q.room i) (q.depth i+limit q i)
def powers(I:Fin m→ℕ×ℕ)(k:ℕ)(z:Fin m)(a:Fin A)(b:Fin B):Vector5:=
 Finsupp.equivFunOnFinite.symm ![(I z).1,(I z).2,k,a.val,b.val]
def block(I:Fin m→ℕ×ℕ)(k A B:ℕ):
  (Fin m→Fin A→Fin B→Ω) →ₗ[Ω] R where
 toFun f:= ∑z, ∑a, ∑b,monomial (powers I k z a b) (f z a b)
 map_add':=by
  intro f g
  simp only[Pi.add_apply,map_add,sum_add_distrib]
 map_smul':=by
  intro c f
  simp only[RingHom.id_apply,Pi.smul_apply,smul_sum,smul_monomial]
theorem block_coeff(L T:V₃)(I:Fin m→ℕ×ℕ)(k U:ℕ)
  (f:Fin m→Fin A→Fin B→Ω):
  (project L T U (block I k A B f)).coeff k =
   ∑z, ∑a, ∑b,C (f z a b)*(MvPolynomial.X 0^(I z).1*T^(I z).2*MvPolynomial.X 1^a.val *
    MvPolynomial.X 2^b.val*L^(U-2*k-(I z).2)):=by
 change (project L T U (∑z, ∑a, ∑b,monomial (powers I k z a b) (f z a b))).coeff k=_
 simp only[map_sum,Polynomial.finsetSum_coeff]
 refine sum_congr rfl fun z _=>sum_congr rfl fun a _=>sum_congr rfl fun b _=> ?_
 rw[monomial_project]
 change (Polynomial.C (C (f z a b)*(MvPolynomial.X 0^(I z).1*T^(I z).2*MvPolynomial.X 1^a.val *
    MvPolynomial.X 2^b.val*L^(U-((I z).2+2*k))))*Polynomial.X^k).coeff k=_
 rw[Polynomial.coeff_C_mul_X_pow,if_pos rfl,add_comm (I z).2, ←Nat.sub_sub]
theorem block_mem(I:Fin m→ℕ×ℕ)(k:ℕ)
  (hI:∀z,(I z).2+2*k+q.y*i≤q.capW∧(I z).1+(I z).2+k+q.x*i≤q.capD)
  (f:Fin m→Fin (q.A-q.a*i)→Fin (q.B-q.b*i)→Ω):
  block I k _ _ f∈fringe q i (k+1):=by
 change (∑z, ∑a, ∑b,monomial (powers I k z a b) (f z a b))∈fringe q i (k+1)
 apply Submodule.sum_mem
 intro z _
 apply Submodule.sum_mem
 intro a _
 apply Submodule.sum_mem
 intro b _
 constructor
 · apply mono_bin
   change (I z).1+(I z).2+k+q.x*i+0≤q.capD ∧
    (I z).2+2*k+q.y*i+2*0≤q.capW∧a.val+q.a*i<q.A∧b.val+q.b*i<q.B
   have:=hI z
   omega
 apply(mem_restrictSupport_iff Ω).mpr
 intro e he
 rw[mem_singleton.mp (support_monomial_subset he)]
 exact Nat.lt_succ_self k
theorem block_exists(hp:Pivots L T den)(q:Tray)(i j k:ℕ)(hj:0<j)(hk:k≤limit q i):
  ∃V:System,V≤fringe q i (k+1)∧cutWeight q i j k≤finrank Ω V ∧
   (∀v∈V,den^j∣(project L T (sizeCap q i) v).coeff k→v=0):=by
 by_cases h:j≤k∧q.room i-2*k+4≤q.depth i-k
 · obtain⟨I,hI,hf⟩:=hp (j:=j) h.2
   let Φ:=block I k (q.A-q.a*i) (q.B-q.b*i)
   have hsize:sizeCap q i=q.room i:=by unfold sizeCap;omega
   have elim:∀f,den^j∣(project L T (sizeCap q i) (Φ f)).coeff k→f=0:=by
    intro f hdiv
    rw[hsize,show Φ f=block I k _ _ f from rfl,block_coeff] at hdiv
    funext z a b
    exact hf _ _ f hdiv z a b
   have hinj:Function.Injective Φ:=by
    apply(injective_iff_map_eq_zero Φ).mpr
    intro f he
    exact elim f (by rw[he,map_zero,Polynomial.coeff_zero];exact dvd_zero _)
   refine⟨LinearMap.range Φ,?_,?_,?_⟩
   · rintro _ ⟨f,rfl⟩
     apply block_mem
     intro z
     have:=hI z
     unfold limit Tray.depth Tray.room at *
     omega
   · rw[cutWeight,if_pos h,LinearMap.finrank_range_of_inj hinj]
     rw[Module.finrank_pi_fintype,Module.finrank_pi_fintype,Module.finrank_pi]
     simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
     exact le_of_eq (by ring)
   · rintro _ ⟨f,rfl⟩ hd
     rw[elim f hd,map_zero]
 refine⟨⊥,bot_le,by simp[cutWeight,h],?_⟩
 intro v hv _
 simpa only[Submodule.mem_bot] using hv
theorem project_below{v:R}(hv:v∈fringe q i k)(L T:V₃)(U:ℕ):
  (project L T U v).coeff k=0:=by
 by_cases h:v=0
 · rw[h,map_zero,Polynomial.coeff_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt
  ((project_degree ..).trans_lt (low_degree h hv))
theorem fringe_mono(q:Tray)(i:ℕ)(h:j≤k):fringe q i j≤fringe q i k:=by
 intro v hv
 refine⟨hv.1,(mem_restrictSupport_iff Ω).mpr ?_⟩
 intro e he
 exact lt_of_lt_of_le ((mem_restrictSupport_iff Ω).mp hv.2 he) h
abbrev divisorLine(den num:V₃):=
 Polynomial.C den*Polynomial.X-Polynomial.C num
theorem top_divisible{P:Polynomial V₃}(hn:den≠0)
  (hp:P.natDegree≤k)(hv:divisorLine den num^j∣P):
  den^j∣P.coeff k:=by
 rcases lt_or_eq_of_le hp with h|h
 · rw[Polynomial.coeff_eq_zero_of_natDegree_lt h]
   exact dvd_zero _
 rw[←h]
 change den^j∣P.leadingCoeff
 obtain⟨Q,rfl⟩:=hv
 rw[Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_pow,
  divisorLine,Polynomial.leadingCoeff_sub_of_degree_lt
   (Polynomial.degree_C_lt_degree_C_mul_X hn),Polynomial.leadingCoeff_C_mul_X]
 exact dvd_mul_right _ _
lemma full_space(v:R)(hv:v∈bin q i 0):v∈fringe q i (limit q i+1):=by
 refine⟨hv,(mem_restrictSupport_iff Ω).mpr ?_⟩
 intro e he
 have ha:=mem_bin.mp hv e he
 change e 2<limit q i+1
 unfold limit Tray.depth Tray.room
 unfold allowed at ha
 omega
lemma selected_space_partial(hp:Pivots L T den)(hn:den≠0)
  (num:V₃)(q:Tray)(i j:ℕ)(hj:0<j)
  (N:ℕ)(hN:N≤limit q i+1):
  ∃E:System,E≤fringe q i (max j N)∧fringe q i j≤E ∧
   finrank Ω (fringe q i j) + ∑k∈range N,cutWeight q i j k≤finrank Ω E ∧
   (∀v∈E,divisorLine den num^j∣project L T (sizeCap q i) v→v∈fringe q i j):=by
 induction N with
 | zero=>
  refine⟨fringe q i j,fringe_mono q i (le_max_left ..),le_rfl, ?_,fun v hv _=>hv⟩
  simp
 | succ k ih=>
  obtain⟨E,hE,hsmall,hsize,hh⟩:=ih (by omega)
  rw[sum_range_succ]
  by_cases h:k<j
  · refine⟨E,hE.trans (fringe_mono q i (by omega)),hsmall, ?_,hh⟩
    simpa[cutWeight,not_le.mpr h] using hsize
  have hlow:E≤fringe q i k:=by rwa[max_eq_right (by omega:j≤k)] at hE
  obtain⟨V,hV,hgain,helim⟩:=block_exists hp q i j k hj (by omega)
  have hEV:E⊔V≤fringe q i (k+1):=
   sup_le (hlow.trans (fringe_mono q i (Nat.le_succ k))) hV
  have finE:=Submodule.finiteDimensional_of_le hlow
  have finV:=Submodule.finiteDimensional_of_le hV
  have hd:E⊓V= ⊥ := by
   apply le_bot_iff.mp
   intro v hv
   rw[Submodule.mem_bot]
   exact helim v hv.2 (by rw[project_below (hlow hv.1)];exact dvd_zero _)
  refine⟨E⊔V,hEV.trans (fringe_mono q i (le_max_right ..)),hsmall.trans le_sup_left,?_,?_⟩
  · have hr:=Submodule.finrank_sup_add_finrank_inf_eq E V
    rw[hd,finrank_bot,add_zero] at hr
    omega
  intro v hv hdiv
  have hdeg:degreeOf 2 v≤k:=(fringe_size (hEV hv)).2
  have ht:=top_divisible hn ((project_degree ..).trans hdeg) hdiv
  obtain⟨u,hu,w,hw,rfl⟩:=Submodule.mem_sup.mp hv
  rw[map_add,Polynomial.coeff_add,project_below (hlow hu),zero_add] at ht
  have hz:=helim w hw ht
  rw[hz,add_zero] at hdiv ⊢
  exact hh u hu hdiv
lemma selected_space(hp:Pivots L T den)(hn:den≠0)
  (num:V₃)(q:Tray)(i j:ℕ)(hj:0<j):
  ∃E:System,E≤bin q i 0∧fringe q i j≤E ∧
   finrank Ω (fringe q i j)+discount q i j≤finrank Ω E ∧
   (∀v∈E,divisorLine den num^j∣project L T (sizeCap q i) v→v∈fringe q i j):=by
 obtain⟨E,hE,hsmall,hsize,hh⟩:=selected_space_partial hp hn num q i j hj (limit q i+1) le_rfl
 exact⟨E,hE.trans inf_le_left,hsmall,hsize,hh⟩
end
end
section
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
section
variable{P:Ideal R}{L T den num:V₃}{A B d₀ w₀ d:ℕ}{U:System}
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
def netStrip(q:Tray)(i j:ℕ):ℚ:=strip q i j-discount q i j
theorem Data.project_ann(g:Data F H G (planeA F) (planeB F) L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)
  {q:Tray}{i:ℕ}{v:R}(hv:v∈bin q i 0)(hf:F∣v):
  project L T (sizeCap q i) v=0:=by
 have hq:=fringe_size (full_space _ hv)
 have eq:=project_eq (j:=0) (δ:=limit q i) hq.1 (by simpa using hq.2) g.lead g.root
 have hz:vertical F v=0:=by
  obtain⟨u,rfl⟩:=hf
  have hzero:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  rw[map_mul,vertical_free _ law.free,hzero,map_zero,zero_mul]
 rw[hz,Polynomial.zero_comp,mul_zero] at eq
 simp only[clearing,Nat.add_zero] at eq
 exact(Polynomial.map_eq_zero_iff (IsFractionRing.injective V₃ Scalar)).mp
  ((Polynomial.map_eq_zero_iff (AdjoinRoot.of (plane F)).injective).mp eq)
theorem Data.room(g:Data F H G (planeA F) (planeB F) L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)
  (hp:Pivots L T den)(A B d₀ w₀ i j:ℕ)(hj:0<j):
  let q:=tray F A B d₀ w₀
  let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
  ∃E:System,E≤bin q i 0 ∧
   (∀v∈E,divisorLine den num^j∣project L T (sizeCap q i) v→v∈fringe q i j) ∧
   E⊓times F V= ⊥ ∧ E⊔times F V≤bin q i 0 ∧
   (finrank Ω (bin q i 0):ℚ)≤finrank Ω ↥(E⊔times F V)+netStrip q i j:=by
 let q:=tray F A B d₀ w₀
 let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
 obtain⟨E,hE,_,hsize,hh⟩:=selected_space hp g.live num q i j hj
 have finE:=Submodule.finiteDimensional_of_le hE
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin q i j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
 have h₁:E⊔times F V≤bin q i 0:=
  sup_le hE (h₀.trans (le_sup_right.trans_eq (split_jet q i j)))
 have h₇:E⊓times F V= ⊥ := by
  apply le_bot_iff.mp
  intro v hv
  have hF:F∣v:=by
   obtain⟨w,_,hw⟩:=hv.2
   exact⟨w,hw.symm⟩
  have hlow:=hh v hv.1 (by rw[g.project_ann law (hE hv.1) hF];exact dvd_zero _)
  exact(le_of_eq (cut_disjoint q i j (bin q i j))) (show v∈_ from ⟨hlow,h₀ hv.2⟩)
 refine⟨E,hE,hh,h₇,h₁,?_⟩
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq E (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
  (times (MvPolynomial.X 2^j) (bin q i j))
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[h₇,finrank_bot,add_zero,rank_times law.prime.ne_zero] at h₅
 rw[cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
 have h₈:finrank Ω V=finrank Ω (bin q (i+1) j):=rank_times hw _
 have hdim:finrank Ω (bin q i 0)+finrank Ω (bin q (i+1) j)+discount q i j ≤
   finrank Ω ↥(E⊔times F V)+finrank Ω (bin q i j):=by omega
 have hr:=Nat.cast_le (α:=ℚ) |>.mpr hdim
 simp only[Nat.cast_add] at hr
 change (finrank Ω (bin q i 0):ℚ)≤finrank Ω ↥(E⊔times F V)+netStrip q i j
 unfold netStrip strip
 linarith only[hr]
theorem Data.net_nonneg(g:Data F H G (planeA F) (planeB F) L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)
  (hp:Pivots L T den)(A B d₀ w₀ i k:ℕ):
  0≤netStrip (tray F A B d₀ w₀) i (k+1):=by
 obtain⟨E,_,_,_,h₁,hr⟩:=g.room law l hp A B d₀ w₀ i (k+1) (by omega)
 have hf:=Submodule.finiteDimensional_of_le h₁
 have h₂:=Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono h₁)
 exact nonneg_of_le_add_right (h₂.trans hr)
theorem Data.wide_bound(g:Data F H G (planeA F) (planeB F) L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)
  (hp:Pivots L T den)
  (hu:U≤bin (tray F A B d₀ w₀) 0 0)(i k:ℕ)(M:ℚ)
  (hcost:∀(S:System)[Module.Finite Ω S],S≤ successive U F i →
   ∀Q:S →ₗ[Ω] R,(∀v,Q v∈fringe (tray F A B d₀ w₀) i (limit (tray F A B d₀ w₀) i+1)) →
   (∀v:S,vertical F (v:R)=vertical F (Q v)) →
   (∀v:S,(∀j<k+1,JetVolume7111.Graph.jet den num j
     (project L T (sizeCap (tray F A B d₀ w₀) i) (Q v))=0) →
    project L T (sizeCap (tray F A B d₀ w₀) i) (Q v)=0) →
   (finrank Ω S:ℚ)≤finrank Ω (successive U F (i+1))+M):
  (finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1)) ≤
   netStrip (tray F A B d₀ w₀) i (k+1)+M:=by
 let q:=tray F A B d₀ w₀
 let V:=times (MvPolynomial.X 2^(k+1)) (bin q (i+1) (k+1))
 obtain⟨E,hE,hred,hd,hsub,hr⟩:=g.room law l hp A B d₀ w₀ i (k+1) (by omega)
 let S:=(E⊔times F V)⊓successive U F i
 have hi:=success_le l hu i
 have hu₀:=Submodule.finiteDimensional_of_le hi
 have hu₁:=Submodule.finiteDimensional_of_le (success_le l hu (i+1))
 have finE:=Submodule.finiteDimensional_of_le hE
 have h₁:(E⊔times F V)⊔successive U F i≤bin q i 0:=sup_le hsub hi
 have h₂:=Submodule.finrank_mono h₁
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq (E⊔times F V) (successive U F i)
 obtain⟨Q,hQ⟩:=take_left _ _ S hd inf_le_left
 have h₃:=hcost S inf_le_right Q (fun v=>full_space _ (hE (hQ v).1))
  (fun v=>vertical_sub law (hQ v).2) (by
   intro v hz
   have hdiv:=JetVolume7111.Graph.factor (P:=project L T (sizeCap q i) (Q v))
    (j:=k+1) g.live g.cop hz
   have hsmall:=hred _ (hQ v).1 hdiv
   exact JetVolume7111.Graph.finish_partial_jet
    ((project_degree ..).trans (fringe_size hsmall).2) hz)
 have hdim:finrank Ω ↥(E⊔times F V)+finrank Ω (successive U F i) ≤
   finrank Ω (bin q i 0)+finrank Ω S:=by
  dsimp only[S]
  omega
 have hc:=Nat.cast_le (α:=ℚ) |>.mpr hdim
 simp only[Nat.cast_add] at hc
 change (finrank Ω (bin q i 0):ℚ)≤finrank Ω ↥(E⊔times F V)+netStrip q i (k+1) at hr
 change (finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1)) ≤
   netStrip q i (k+1)+M
 linarith only[hr,hc,h₃]
end
section
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k:ℕ}
variable{μ:ℚ}{q:Tray}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
theorem Data.wide_step(g:Data F H G (planeA F) (planeB F) L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)
  (hp:Pivots L T den)(reg:∀z∈Δ,Regular F (jetH H) (botH H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:PointPrice Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,WOrd (jetWeights τ t c) (Z₅ z) v n)
  (r:WideRow (tray F A B d₀ w₀) i τ t c n p Δ.card μ):
  (finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1)) ≤
   netStrip (tray F A B d₀ w₀) i (r.k+1)+r.pay:=by
 have hfin:=Submodule.finiteDimensional_of_le (success_le l hU (i+1))
 refine g.wide_bound law l hp hU i r.k r.pay ?_
 intro S inst hs Q hq hv hdone
 have hd:=fun v=>(fringe_size (hq v)).1
 have hk:=fun v=>(fringe_size (hq v)).2
 let q:=tray F A B d₀ w₀
 have hlim:r.k≤limit q i:=le_min r.hd (by have:=r.hw;change 2*r.k≤q.room i at this;omega)
 have hcap:2*limit q i≤q.room i:=by unfold limit;omega
 have hproj:=g.slice_prefix law reg tag ht hc r.ht hlim (min_le_left ..) hcap r.hx Q hd hk
  (fun v=>⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs hdone r.cut
 have hker:=Nat.cast_le (α:=ℚ) |>.mpr (g.kernel_bound law S hs Q hd hk hv)
 rw[Nat.cast_add] at hker
 exact hker.trans (add_le_add (le_refl _) hproj)
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
def netUpfront(q:Tray)(i a c n:ℕ):=
 pulse 0 a n 0 (strip q i 0)+course a c (limit q i) n (fun j=>netStrip q i (j+1))
lemma net_early{q:Tray}{i a c n:ℕ}(hpos:∀j,0≤netStrip q i (j+1))(h:n<a):
  strip q i 0≤netUpfront q i a c n:=by
 unfold netUpfront
 have h₁:=course_nn (N:=limit q i) (x:=fun j=>netStrip q i (j+1))
  (fun j _=>hpos j) a c n
 exact le_add_of_le_of_nonneg (by simp[pulse,h]) h₁
lemma net_late{q:Tray}{i a c n:ℕ}(hpos:∀j,0≤netStrip q i (j+1))(hc:0<c)(h:a≤n):
  netStrip q i (min (limit q i) ((n-a)/c)+1)≤netUpfront q i a c n:=by
 unfold netUpfront
 refine le_add_of_nonneg_of_le (pulse_nn (strip_nn ..) ..) ?_
 by_cases h₀:limit q i≤(n-a)/c
 · rw[min_eq_left h₀,netStrip,strip_end q i _ le_rfl]
   refine le_trans (sub_le_self _ (Nat.cast_nonneg _)) ?_
   exact course_nn (fun j _=>hpos j) _ _ _
 rw[min_eq_right (le_of_not_ge h₀)]
 refine course_le (fun j _=>hpos j) (lt_of_not_ge h₀) ?_ ?_
 · have:=Nat.mul_div_le (n-a) c
   omega
 have ha:=Nat.mod_add_div (n-a) c
 have hb:=Nat.mod_lt (n-a) hc
 rw[Nat.mul_succ]
 omega
end
section
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k cut R₀ I₀:ℕ}
variable{μ:ℚ}{q:Tray}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
def netAmount(q:Tray)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 netUpfront q i (start i τ t cut) c n+residual q i τ t c cut R₀ n B
theorem Data.wide_level(g:Data F H G (planeA F) (planeB F) L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)
  (hp:Pivots L T den)(reg:∀z∈Δ,Regular F (jetH H) (botH H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:PointPrice Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
  (hend:bin (tray F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,WidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)):
  (finrank Ω U:ℚ)≤ ∑i∈range I₀,netAmount (tray F A B d₀ w₀) i τ t c cut R₀ n (b i):=by
 have hs:=le_bot_iff.mp ((success_le l hU I₀).trans_eq hend)
 let rank:=fun i=>(finrank Ω (successive U F i):ℚ)
 have ht₀:(finrank Ω U:ℚ)= ∑i∈range I₀,(rank i-rank (i+1)):=by
  rw[sum_range_sub']
  unfold rank
  rw[success_zero,hs,finrank_bot,Nat.cast_zero,sub_zero]
 rw[ht₀]
 apply sum_le_sum
 intro i hi'
 have pr:=hpay i (mem_range.mp hi')
 unfold netAmount
 by_cases h:n<start i τ t cut
 · refine(empty_step law l hU i).trans (le_add_of_le_of_nonneg (net_early (g.net_nonneg law l hp A B d₀ w₀ i) h) ?_)
   exact sum_nonneg fun j hj=>
    course_nn (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
 obtain⟨r,hk',hr⟩:=pr.rows n (le_of_not_gt h)
 refine(g.wide_step law l hp reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
 rw[hk']
 exact net_late (g.net_nonneg law l hp A B d₀ w₀ i) hc₀ (le_of_not_gt h)
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
section
lemma net_amount_sum{q:Tray}{i τ t c cut p M R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℚ}
  (hpos:∀j,0≤netStrip q i (j+1))
  (pr:WidePricing q i τ t c cut p M R₀ μ b)(H₀:ℕ):
  (∑n∈range H₀,netAmount q i τ t c cut R₀ n b) ≤
   (start i τ t cut:ℚ)*strip q i 0 +
   c*(∑j∈range (limit q 0),netStrip q i (j+1))+τ*volume q i R₀ b:=by
 have hlim:limit q i≤limit q 0:=by unfold limit Tray.depth Tray.room;omega
 unfold netAmount netUpfront residual volume
 rw[sum_add_distrib,sum_add_distrib]
 refine add_le_add (add_le_add (pulse_sum (strip_nn ..) ..) ?_) ?_
 · refine(course_sum (x:=fun j=>netStrip q i (j+1)) (N:=limit q i)
    (fun j _=>hpos j) _ _ _).trans ?_
   exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono hlim) (fun j _ _=>hpos j)) (Nat.cast_nonneg _)
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>
  course_sum (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
end
section
lemma net_charges_sum{q:Tray}{τ t c cut p M I₀ R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℕ→ℚ}
  (hpos:∀i j,0≤netStrip q i (j+1))
  (pr:∀i<I₀,WidePricing q i τ t c cut p M R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀, ∑i∈range I₀,netAmount q i τ t c cut R₀ n (b i)) ≤
   bill q τ t c cut I₀ R₀ b-(c:ℚ)*saving q I₀:=by
 rw[sum_comm]
 refine(sum_le_sum (fun i hi=>net_amount_sum (hpos i) (pr i (mem_range.mp hi)) H₀)).trans ?_
 unfold bill start saving
 simp only[netStrip,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,add_mul,sum_sub_distrib,
  sum_add_distrib,mul_assoc,←mul_sum]
 rw[mul_sub, ←add_sub_assoc,sub_add_eq_add_sub]
 apply sub_le_sub_right
 refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
 · exact mul_le_mul_of_nonneg_left (weighted_tail ..) (Nat.cast_nonneg _)
 · exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
 rw[sum_comm]
 exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _=>tail_sum ..) (Nat.cast_nonneg _)
theorem total_pivots{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {d A B τ t c p d₀ w₀ cut R₀ I₀:ℕ}{μ:ℚ}{P:Ideal R}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d){L T den num:V₃}
  (g:Data F H G (planeA F) (planeB F) L T den num)(hp:Pivots L T den)
  (reg:∀z∈Δ,Regular F (jetH H) (botH H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hY:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:PointPrice Y₂ Δ μ)(hμ:0≤μ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Δ,WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
  (hend:bin (tray F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,WidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀,(finrank Ω (U n):ℚ))≤bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b-(c:ℚ)*saving (tray F A B d₀ w₀) I₀:=by
 refine le_trans (sum_le_sum ?_) (net_charges_sum (g.net_nonneg law l hp A B d₀ w₀) hpay H₀)
 intro n _
 exact g.wide_level law l hp reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay
end
section
theorem total_orthogonal{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {d A B τ t c p d₀ w₀ cut R₀ I₀:ℕ}{μ:ℚ}{P:Ideal R}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d){L T den num:V₃}
  (g:Data F H G (planeA F) (planeB F) L T den num)(hx:planeX F=5)(hy:planeY F=1)(hden:4≤degreeOf 0 den)
  (reg:∀z∈Δ,Regular F (jetH H) (botH H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hY:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:PointPrice Y₂ Δ μ)(hμ:0≤μ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Δ,WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
  (hend:bin (tray F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,WidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀,(finrank Ω (U n):ℚ))≤bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b-(c:ℚ)*saving (tray F A B d₀ w₀) I₀:=by
 obtain⟨htop,hcop,hfull⟩:=g.free_core l hx hy
 have hp:Pivots L T den:=by
  intro d w j hd
  exact Koala29.Vertical.lift_independent (d:=d) (w:=w) (j:=j) (den:=den) g.lead htop hcop
   (g.lead_bound 0) (g.top_bound 0) hfull hd hden
 exact total_pivots law l g hp reg tag hc₀ ht hc he hY hi hprice hμ U hU hon hend b hpay H₀
end
end
end Iris71.Geo.Radial.Quintic
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical

section
variable {A D : Type} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
  {F : A} {ψ : A →+* D} {a b : D}

def comes (ψ : A →+* D) (F : A) (a : D) : Prop :=
  ∃ u v : A, ¬F ∣ v ∧ IsUnit (ψ v) ∧ ψ u = ψ v * a

theorem comes.self (hF : Prime F) (ψ : A →+* D) (u : A) : comes ψ F (ψ u) :=
  ⟨u,1,hF.not_dvd_one,by simp,by simp⟩

theorem comes.add (hF : Prime F) (ha : comes ψ F a) (hb : comes ψ F b) :
    comes ψ F (a+b) := by
  obtain ⟨u,v,hv,hu,he⟩ := ha
  obtain ⟨u',v',hv',hu',he'⟩ := hb
  refine ⟨u*v'+u'*v,v*v',fun h => (hF.dvd_or_dvd h).elim hv hv',?_,?_⟩
  · rw [map_mul]; exact hu.mul hu'
  rw [map_add,map_mul,map_mul,map_mul,he,he']
  ring

theorem comes.mul (hF : Prime F) (ha : comes ψ F a) (hb : comes ψ F b) :
    comes ψ F (a*b) := by
  obtain ⟨u,v,hv,hu,he⟩ := ha
  obtain ⟨u',v',hv',hu',he'⟩ := hb
  refine ⟨u*u',v*v',fun h => (hF.dvd_or_dvd h).elim hv hv',?_,?_⟩
  · rw [map_mul]; exact hu.mul hu'
  rw [map_mul,map_mul,he,he']
  ring

theorem comes.poly {R : Type} [CommRing R]
    (hF : Prime F) (ρ : R[X] →+* D)
    (hc : ∀ r, comes ψ F (ρ (C r))) (hx : comes ψ F (ρ Polynomial.X)) (p : R[X]) :
    comes ψ F (ρ p) := by
  induction p using Polynomial.induction_on with
  | C c => exact hc c
  | add p q hp hq => rw [map_add];exact comes.add hF hp hq
  | monomial n c ih => rw [pow_succ,←mul_assoc,map_mul]; exact comes.mul hF ih hx

theorem comes.of_dvd {u v : A} (h : F ∣ u) (hv : IsUnit (ψ v)) (he : ψ u = ψ v * a) :
    ψ F ∣ a := by
  have h' : ψ F ∣ ψ v * a := he ▸ _root_.map_dvd ψ h
  exact (IsUnit.dvd_mul_left hv).mp h'

theorem map_mem (hF : Prime F) (hψ : Function.Injective ψ) (hall : ∀ d, comes ψ F d)
    {u : A} (h : ψ F ∣ ψ u) : F ∣ u := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨c,v,hv,_,hc⟩ := hall d
  have he : v*u=F*c := by
    apply hψ
    rw [map_mul,map_mul,hd,hc]
    ring
  exact (hF.dvd_or_dvd (show F ∣ v*u from ⟨_,he⟩)).resolve_left hv

theorem map_prime (hF : Prime F) (hψ : Function.Injective ψ) (hall : ∀ d, comes ψ F d) :
    Prime (ψ F) := by
  refine ⟨fun h => hF.ne_zero (hψ (h.trans (map_zero ψ).symm)),?_,?_⟩
  · intro h
    exact hF.not_dvd_one (map_mem hF hψ hall (by rw [map_one]; exact h.dvd))
  intro a b hab
  obtain ⟨u,v,_,hv,ha⟩ := hall a
  obtain ⟨u',v',_,hv',hb⟩ := hall b
  have h : ψ F ∣ ψ (u*u') := by
    rw [map_mul,ha,hb,mul_mul_mul_comm]
    exact dvd_mul_of_dvd_right hab _
  exact (hF.dvd_or_dvd (map_mem hF hψ hall h)).imp
    (fun hu => comes.of_dvd hu hv ha) (fun hu => comes.of_dvd hu hv' hb)

end

abbrev Seeds (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev Param (K : Type) [Field K] := FractionRing (Seeds K)
abbrev Tris (D : Type) [CommRing D] := D[X][X][X]
abbrev Bis (D : Type) [CommRing D] := D[X][X]

variable {K : Type} [Field K] {D : Type} [CommRing D]

def put (D : Type) [CommRing D] : D →+* Tris D :=
  C.comp (C.comp C)

def place (ι : Seeds K →+* D) : Global K →+* Tris D :=
  MvPolynomial.eval₂Hom ((put D).comp (ι.comp MvPolynomial.C))
    ![C (C Polynomial.X), C Polynomial.X, Polynomial.X, put D (ι (MvPolynomial.X 0)), put D (ι (MvPolynomial.X 1))]

def seedMap (K : Type) [Field K] : Seeds K →+* Global K :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 3,MvPolynomial.X 4]

def back (K : Type) [Field K] : Tris (Seeds K) →+* Global K :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (seedMap K) (MvPolynomial.X 0))
      (MvPolynomial.X 1)) (MvPolynomial.X 2)

theorem place_seed (ι : Seeds K →+* D) (f : Seeds K) :
    place ι (seedMap K f) = put D (ι f) := by
  have hh : (place ι).comp (seedMap K) = (put D).comp ι := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [seedMap,place]
    intro i
    fin_cases i <;> simp [seedMap,place]
  exact DFunLike.congr_fun hh f

theorem back_place (K : Type) [Field K] :
    Function.LeftInverse (back K) (place (RingHom.id (Seeds K))) := by
  have hh : (back K).comp (place (RingHom.id (Seeds K))) = RingHom.id (Global K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [place,put,back,seedMap]
    intro i
    fin_cases i <;> simp [place,put,back,seedMap]
  exact fun f => DFunLike.congr_fun hh f

def extend (ι : Seeds K →+* D) : Tris (Seeds K) →+* Tris D :=
  mapRingHom (mapRingHom (mapRingHom ι))

theorem extend_place (ι : Seeds K →+* D) :
    place ι = (extend ι).comp (place (RingHom.id (Seeds K))) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [place,put,extend]
  intro i
  fin_cases i <;> simp [place,put,extend]

theorem place_injective (ι : Seeds K →+* D) (hι : Function.Injective ι) :
    Function.Injective (place ι) := by
  rw [extend_place]
  have h₁ : Function.Injective (mapRingHom ι) := Polynomial.map_injective _ hι
  have h₂ : Function.Injective (mapRingHom (mapRingHom ι)) := Polynomial.map_injective _ h₁
  have h₃ : Function.Injective (extend ι) := Polynomial.map_injective _ h₂
  exact h₃.comp (back_place K).injective

abbrev ι (K : Type) [Field K] := algebraMap (Seeds K) (Param K)
abbrev rationalize (K : Type) [Field K] := place (ι K)

theorem convert_inj (K : Type) [Field K] : Function.Injective (rationalize K) :=
  place_injective _ (IsFractionRing.injective ..)

theorem all_fractions {F : Global K} (hF : Prime F)
    (hz : (rationalize K F).natDegree = 1) (r : Param K) :
    comes (rationalize K) F (put (Param K) r) := by
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective (Seeds K) r
  have hn : ι K y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have hu : IsUnit (rationalize K (seedMap K y)) := by
    rw [rationalize,place_seed]
    exact hn.isUnit.map _
  refine ⟨seedMap K x,seedMap K y,?_,hu,?_⟩
  · intro hd
    have h := natDegree_le_of_dvd (_root_.map_dvd (rationalize K) hd) hu.ne_zero
    rw [hz] at h
    simp [rationalize,place_seed,put] at h
  have hx : ι K x = ι K y * r := by
    rw [←he,mul_div_cancel₀ _ hn]
  rw [rationalize,place_seed,place_seed,←map_mul,hx]

theorem all_three {A D : Type} [CommRing A] [IsDomain A] [CommRing D] [IsDomain D]
    {ψ : A →+* Tris D} {F : A} (hF : Prime F)
    (h₀ : ∀ r : D, comes (D:=Tris D) ψ F (put D r))
    (hx : comes (D:=Tris D) ψ F (C (C (Polynomial.X:D[X])))) (hy : comes (D:=Tris D) ψ F (C (Polynomial.X:Bis D))) (hz : comes (D:=Tris D) ψ F (Polynomial.X:Tris D))
    (p : Tris D) : comes (D:=Tris D) ψ F p := by
  have h₁ (f : D[X]) : comes (D:=Tris D) ψ F (C (C f)) := by
    refine comes.poly (D:=Tris D) (R:=D) (ψ:=ψ) hF (C.comp C) ?_ hx f
    intro r
    exact h₀ r
  have h₂ (g : Bis D) : comes (D:=Tris D) ψ F (C g) := by
    exact comes.poly (D:=Tris D) (R:=D[X]) (ψ:=ψ) hF C h₁ hy g
  exact comes.poly (D:=Tris D) (R:=Bis D) (ψ:=ψ) hF (RingHom.id _) h₂ hz p

theorem all_polynomials {F : Global K} (hF : Prime F)
    (hz : (rationalize K F).natDegree = 1) (p : Tris (Param K)) :
    comes (rationalize K) F p := by
  refine all_three (D:=Param K) (ψ:=rationalize K) hF (all_fractions hF hz) ?_ ?_ ?_ p
  · simpa [rationalize,place] using comes.self (D:=Tris (Param K)) hF (rationalize K) (MvPolynomial.X 0)
  · simpa [rationalize,place] using comes.self (D:=Tris (Param K)) hF (rationalize K) (MvPolynomial.X 1)
  · simpa [rationalize,place] using comes.self (D:=Tris (Param K)) hF (rationalize K) (MvPolynomial.X 2)

theorem rational_prime {F : Global K} (hF : Prime F)
    (hz : (rationalize K F).natDegree = 1) :
    Prime (rationalize K F) :=
  map_prime hF (convert_inj K) (all_polynomials hF hz)

end Koala29.Contact.Rational
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial
open scoped Polynomial Classical

variable {K : Type} [Field K] {F : Global K}
def biseed (K : Type) [Field K] : K →+* Bis (Param K) :=
  (C.comp C).comp ((ι K).comp MvPolynomial.C)

def T (K : Type) [Field K] : Fin 5 → Bis (Param K) :=
  ![C Polynomial.X,Polynomial.X,0,C (C (ι K (MvPolynomial.X 0))),C (C (ι K (MvPolynomial.X 1)))]

def bi (K : Type) [Field K] : Global K →+* Bis (Param K) :=
  MvPolynomial.eval₂Hom (biseed K) (T K)

def erase (K : Type) [Field K] : Global K →+* Global K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if j=2 then MvPolynomial.C 0 else MvPolynomial.X j)

theorem erase_spec (F : Global K) :
    rationalize K (erase K F) = C (bi K F) := by
  have he : (rationalize K).comp (erase K) = C.comp (bi K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [rationalize,place,put,erase,biseed,bi]
    intro i
    fin_cases i <;> simp [rationalize,place,put,erase,T,bi]
  exact DFunLike.congr_fun he F

theorem erase_free (hz : MvPolynomial.degreeOf 2 F = 0) :
    erase K F = F := by
  refine MvPolynomial.hom_congr_vars (f₁:=erase K) (f₂:=RingHom.id (Global K)) ?_ ?_ (rfl : F=F)
  · ext a
    simp [erase]
  intro i hi _
  have h : i ≠ 2 := fun he => MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi (he.symm ▸ hz)
  simp [erase,h]

theorem convert_free (hz : MvPolynomial.degreeOf 2 F = 0) :
    rationalize K F = C (bi K F) := by
  rw [←erase_spec,erase_free hz]

theorem bi_ne (hz : MvPolynomial.degreeOf 2 F = 0) (hn : F ≠ 0) : bi K F ≠ 0 := by
  intro he
  apply hn
  apply convert_inj K
  rw [convert_free hz,he,map_zero,map_zero]

theorem layer_zero (F : Global K) (r : ℕ) :
    MvPolynomial.degreeOf 2 (layer r F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro i hi
  obtain ⟨j,hj,h₂,rfl⟩ := layer_support hi
  simp [Finsupp.tsub_apply,h₂]

theorem convert_layer (hz : MvPolynomial.degreeOf 2 F=1) :
    rationalize K F = C (bi K (layer 1 F))*Polynomial.X+C (bi K (layer 0 F)) := by
  have he := layer_eq hz
  rw [sub_neg_eq_add] at he
  have he' := congrArg (rationalize K) he
  rw [map_add,map_mul,convert_free (layer_zero ..),convert_free (layer_zero ..)] at he'
  have hx : rationalize K (MvPolynomial.X 2) = Polynomial.X := by simp [rationalize,place]
  rw [he',hx]
  exact congrArg (fun t : Tris (Param K) => t + C (bi K (layer 0 F)))
    (mul_comm (Polynomial.X:Tris (Param K)) (C (bi K (layer 1 F))))

theorem linear_relprime {D : Type} [CommRing D] [IsDomain D] (P Q : D) (hQ : Q ≠ 0)
    (hF : Prime (C Q*Polynomial.X+C P)) : IsRelPrime P Q := by
  intro r hp hq
  have hd : C r ∣ C Q*Polynomial.X+C P :=
    dvd_add (dvd_mul_of_dvd_left (map_dvd C hq) _) (map_dvd C hp)
  obtain ⟨t,ht⟩ := hd
  rcases hF.irreducible.isUnit_or_isUnit ht with hu|hu
  · simpa using hu.map (Polynomial.evalRingHom 0)
  have hdiv : C Q*Polynomial.X+C P ∣ C r := by
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hu
    exact ⟨u,by rw [ht,mul_assoc,hu,mul_one]⟩
  have hr : r ≠ 0 := ne_zero_of_dvd_ne_zero hQ hq
  have h := natDegree_le_of_dvd hdiv (C_ne_zero.mpr hr)
  rw [natDegree_linear hQ,natDegree_C] at h
  omega

theorem relation (hF : Prime F) (hz : MvPolynomial.degreeOf 2 F=1) :
    bi K (layer 1 F) ≠ 0 ∧ IsRelPrime (bi K (layer 0 F)) (bi K (layer 1 F)) := by
  have hQ : layer 1 F ≠ 0 := by
    intro h
    have he := layer_eq hz
    rw [h,mul_zero,sub_neg_eq_add,zero_add] at he
    have h₀ := layer_zero F 0
    rw [←he,hz] at h₀
    omega
  have h₁ := bi_ne (layer_zero ..) hQ
  refine ⟨h₁,linear_relprime _ _ h₁ ?_⟩
  rw [←convert_layer hz]
  exact rational_prime hF (by rw [convert_layer hz,natDegree_linear h₁])

end Koala29.Contact.Rational
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {F : Global K} {k q H r : ℕ}

def weighted {D : Type} [Field D] (P : Bis D) (k H : ℕ) :=
  ∀ j : ℕ, P.coeff j ≠ 0 → (P.coeff j).natDegree+j*k ≤ H

theorem weighted_sum {D I : Type} [Field D] (s : Finset I) (g : I → Bis D)
    (hg : ∀ i ∈ s, weighted (g i) k H) : weighted (∑ i ∈ s, g i) k H := by
  intro j hj
  rw [finsetSum_coeff] at hj ⊢
  obtain ⟨i,hi,hni⟩ := exists_ne_zero_of_sum_ne_zero hj
  have ha : j*k ≤ H := (Nat.le_add_left ..).trans (hg i hi j hni)
  rw [←Nat.le_sub_iff_add_le ha]
  apply natDegree_sum_le_of_forall_le
  intro l hl
  by_cases hn : (g l).coeff j = 0
  · rw [hn,natDegree_zero]; exact Nat.zero_le _
  exact (Nat.le_sub_iff_add_le ha).mpr (hg l hl j hn)

def tag (u : K) (i : Exp) : Param K :=
  ι K (MvPolynomial.C u) * ι K (MvPolynomial.X 0) ^ i 3 * ι K (MvPolynomial.X 1) ^ i 4

theorem bi_monomial (u : K) (i : Exp) (hi : i 2=0) :
    bi K (MvPolynomial.monomial i u) = C (C (tag u i)*Polynomial.X^(i 0))*Polynomial.X^(i 1) := by
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  rw [show (∏ k, (MvPolynomial.X k : Global K)^i k) =
      MvPolynomial.X 0^(i 0)*(MvPolynomial.X 1^(i 1)*(MvPolynomial.X 2^(i 2)*
       (MvPolynomial.X 3^(i 3)*(MvPolynomial.X 4^(i 4)*1)))) by
    simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty];rfl]
  simp only [bi,biseed,T,tag,hi,pow_zero,_root_.map_mul,_root_.map_pow,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.comp_apply]
  simp
  <;> ring

theorem bi_weight (h2 : MvPolynomial.degreeOf 2 F = 0)
    (h : ∀ i ∈ F.support, i 0+i 1*k ≤ H) : weighted (bi K F) k H := by
  conv => arg 1; rw [congrArg (bi K) F.as_sum,_root_.map_sum]
  apply weighted_sum
  intro i hi
  rw [bi_monomial _ _ (Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans h2.le))]
  intro j hj
  rw [coeff_C_mul_X_pow] at hj ⊢
  split_ifs at hj ⊢ with he
  · subst j
    exact (Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
      ((Nat.add_le_add_right (natDegree_X_pow _).le _).trans (h i hi))
  exact (hj rfl).elim

theorem bi_depth (h2 : MvPolynomial.degreeOf 2 F = 0)
    (h : ∀ i ∈ F.support, i 1 ≤ q) : (bi K F).natDegree ≤ q := by
  rw [congrArg (bi K) F.as_sum,_root_.map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [bi_monomial _ _ (Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans h2.le))]
  exact (natDegree_C_mul_le ..).trans ((natDegree_X_pow _).le.trans (h i hi))

theorem layer_degrees (F : Global K) (r k : ℕ) :
    (bi K (layer r F)).natDegree ≤ F.support.sup jet - r ∧
    weighted (bi K (layer r F)) k (altitude k F-(k-1)*r) := by
  constructor
  · apply bi_depth (layer_zero ..)
    intro i hi
    obtain ⟨j,hj,he,rfl⟩ := layer_support hi
    have hv := Finset.le_sup (f:=jet) hj
    change j 1+j 2 ≤ F.support.sup jet at hv
    simp [Finsupp.tsub_apply,Finsupp.single_apply]
    <;> omega
  apply bi_weight (layer_zero ..)
  intro i hi
  obtain ⟨j,hj,he,rfl⟩ := layer_support hi
  have hv := Finset.le_sup (f:=load k) hj
  change load k j ≤ altitude k F at hv
  unfold load at hv
  rw [he,mul_comm k (j 1)] at hv
  simp [Finsupp.tsub_apply,Finsupp.single_apply]
  <;> omega


theorem quintic_layers {x : ℕ} (hk : 0 < k) (hq : F.support.sup jet = 5)
    (hx : altitude k F = 5*k-1+x) :
    (bi K (layer 0 F)).natDegree ≤ 5 ∧ weighted (bi K (layer 0 F)) k (5*k+x) ∧
    (bi K (layer 1 F)).natDegree ≤ 4 ∧ weighted (bi K (layer 1 F)) k (4*k+x) := by
  obtain ⟨h₀,w₀⟩ := layer_degrees F 0 k
  obtain ⟨h₁,w₁⟩ := layer_degrees F 1 k
  rw [hq] at h₀ h₁
  refine ⟨h₀,?_,h₁,?_⟩
  · intro j hj
    exact (w₀ j hj).trans (by omega)
  intro j hj
  exact (w₁ j hj).trans (by omega)

theorem sextic_layers {x : ℕ} (hk : 0 < k) (hq : F.support.sup jet = 6)
    (hx : altitude k F = 6*k-1+x) :
    (bi K (layer 0 F)).natDegree ≤ 6 ∧ weighted (bi K (layer 0 F)) k (6*k+x) ∧
    (bi K (layer 1 F)).natDegree ≤ 5 ∧ weighted (bi K (layer 1 F)) k (5*k+x) := by
  obtain ⟨h₀,w₀⟩ := layer_degrees F 0 k
  obtain ⟨h₁,w₁⟩ := layer_degrees F 1 k
  rw [hq] at h₀ h₁
  refine ⟨h₀,?_,h₁,?_⟩
  · intro j hj
    exact (w₀ j hj).trans (by omega)
  intro j hj
  exact (w₁ j hj).trans (by omega)

end Koala29.Contact.Rational
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type} [Field K] {F : Global K} {k q H r s : ℕ}

def includeK (K : Type) [Field K] := (ι K).comp MvPolynomial.C

def project (v : Bis (Param K)) : Space K →+* Bis (Param K) :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom (biseed K) ![Polynomial.X,v,T K 3,T K 4]) (C Polynomial.X)

@[simp] theorem project_X (v : Bis (Param K)) : project v Polynomial.X = C Polynomial.X := by
  simp [project]

@[simp] theorem project_C (v : Bis (Param K)) (a : K) :
    project v (C (MvPolynomial.C a)) = biseed K a := by simp [project]

@[simp] theorem project_var (v : Bis (Param K)) (i : Fin 4) :
    project v (C (var K i)) = (![Polynomial.X,v,T K 3,T K 4] : Fin 4 → Bis (Param K)) i := by
  simp [project,var]

theorem project_smul (v : Bis (Param K)) (a : K) (G : Space K) :
    project v (a • G) = biseed K a * project v G := by
  rw [Algebra.smul_def,_root_.map_mul]
  have ha : algebraMap K (Space K) a = C (MvPolynomial.C a) := rfl
  rw [ha,project_C]

def ordinaryCenter (α b : K) : Center K :=
  ⟨Polynomial.X + C (MvPolynomial.C α), C (MvPolynomial.C b),1,0⟩

def fiberValues (α b : K) (v : Bis (Param K)) : Fin 5 → Bis (Param K) :=
  ![C Polynomial.X+biseed K α,biseed K b+C Polynomial.X*Polynomial.X,Polynomial.X+C Polynomial.X*v,T K 3,T K 4]

def fiber (α b : K) (v : Bis (Param K)) : Global K →+* Bis (Param K) :=
  MvPolynomial.eval₂Hom (biseed K) (fiberValues α b v)

theorem project_pull (α b : K) (v : Bis (Param K)) (H : ℕ) (F : Global K) :
    project v ((ordinaryCenter α b).pull 1 H F) = fiber α b v F := by
  change _ = MvPolynomial.eval₂ (biseed K) (fiberValues α b v) F
  rw [Center.pull_apply,_root_.map_sum,MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro i hi
  rw [project_smul,Center.column]
  simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty]
  simp [Center.first,Center.second,ordinaryCenter,seed,y,z,fiberValues]
  <;> ring_nf <;> simp

def shift (α b : K) : Bis (Param K) →+* Bis (Param K) :=
  (taylorAlgHom (C (includeK K b))).toRingHom.comp
    (Polynomial.mapRingHom (taylorAlgHom (includeK K α)).toRingHom)

def dilate (α b : K) : Bis (Param K) →+* Bis (Param K) :=
  (compRingHom (C Polynomial.X*Polynomial.X)).comp (shift α b)

theorem dilate_apply (α b : K) (P : Bis (Param K)) :
    dilate α b P = (shift α b P).comp (C Polynomial.X*Polynomial.X) := rfl

theorem fiber_free (α b : K) (v : Bis (Param K)) (hz : MvPolynomial.degreeOf 2 F = 0) :
    fiber α b v F = dilate α b (bi K F) := by
  refine MvPolynomial.hom_congr_vars (f₁:=fiber α b v)
    (f₂:=(dilate α b).comp (bi K)) ?_ ?_ (rfl : F=F)
  · apply RingHom.ext
    intro c
    simp [fiber,bi,biseed,dilate_apply,shift]
  intro i hi _
  have h : i ≠ 2 := fun he => MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi (he.symm ▸ hz)
  fin_cases i <;> simp [fiber,bi,h,fiberValues,T,dilate_apply,shift,biseed,includeK,add_comm] at *

theorem local_divides {α b : K} (hz : MvPolynomial.degreeOf 2 F = 1)
    (hd : Polynomial.X^s ∣ (ordinaryCenter α b).pull 1 H F) (v : Bis (Param K)) :
    (C Polynomial.X)^s ∣ dilate α b (bi K (layer 0 F)) + (Polynomial.X+C Polynomial.X*v)*dilate α b (bi K (layer 1 F)) := by
  have hh := _root_.map_dvd (project v) hd
  rw [_root_.map_pow,project_X,project_pull] at hh
  have he := layer_eq hz
  rw [sub_neg_eq_add] at he
  have he' := congrArg (fiber α b v) he
  rw [_root_.map_add,_root_.map_mul,fiber_free α b v (layer_zero ..),fiber_free α b v (layer_zero ..)] at he'
  have hx : fiber α b v (MvPolynomial.X 2) = Polynomial.X+C Polynomial.X*v := by simp [fiber,fiberValues]
  rw [hx,add_comm] at he'
  rw [he'] at hh
  exact hh

theorem ordinary_rows {α b : K} (hz : MvPolynomial.degreeOf 2 F = 1)
    (hd : Polynomial.X^s ∣ (ordinaryCenter α b).pull 1 H F) :
    (C Polynomial.X)^s ∣ (shift α b (bi K (layer 0 F))).comp (C Polynomial.X*Polynomial.X) +
      Polynomial.X*(shift α b (bi K (layer 1 F))).comp (C Polynomial.X*Polynomial.X) ∧
    (C Polynomial.X)^s ∣ C Polynomial.X * (shift α b (bi K (layer 1 F))).comp (C Polynomial.X*Polynomial.X) := by
  have h₀ := local_divides hz hd 0
  have h₁ := local_divides hz hd 1
  rw [mul_zero,add_zero] at h₀
  rw [mul_one,add_mul,←add_assoc] at h₁
  have h := dvd_sub h₁ h₀
  rw [add_sub_cancel_left] at h
  exact ⟨h₀,h⟩

theorem pole_divides {β : K} (hz : MvPolynomial.degreeOf 2 F=1)
    (hd : MvPolynomial.X 0 - MvPolynomial.C β ∣ F - erase K F) :
    C (Polynomial.X - C (includeK K β)) ∣ bi K (layer 1 F) := by
  have hx : rationalize K (MvPolynomial.X 0 - MvPolynomial.C β) =
      C (C (Polynomial.X - C (includeK K β))) := by
    rw [_root_.map_sub]
    simp [rationalize,place,put,includeK]
  have hh := _root_.map_dvd (rationalize K) hd
  rw [hx,_root_.map_sub (rationalize K),convert_layer hz,erase_spec,C_dvd_iff_dvd_coeff] at hh
  simpa [coeff_sub,coeff_add,coeff_C_mul_X,coeff_C] using hh 1

end Koala29.Contact.Rational
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 17000
noncomputable section
namespace Koala29.Contact
open Polynomial Module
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
end Koala29.Contact
end
namespace Koala29.Contact
open Polynomial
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
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala29.Contact.Rational
open Polynomial Finset
open scoped Classical Polynomial
variable {K E : Type} [Field K] [Field E]

def mapSeed (φ : K[X] →+* E) : Seeds K →+* Param E :=
  (ι E).comp (MvPolynomial.map (φ.comp Polynomial.C))

theorem mapSeed_inj (φ : K[X] →+* E) : Function.Injective (mapSeed φ) :=
  (IsFractionRing.injective (Seeds E) (Param E)).comp
    (MvPolynomial.map_injective _ (φ.comp Polynomial.C).injective)

def scalarExtend (φ : K[X] →+* E) : Param K →+* Param E :=
  IsFractionRing.lift (mapSeed_inj φ)

theorem scalarExtend_seed (φ : K[X] →+* E) (s : Seeds K) :
    scalarExtend φ (ι K s) = mapSeed φ s := IsFractionRing.lift_algebraMap _ _

def coeffEmbed (φ : K[X] →+* E) : (Param K)[X] →+* Param E :=
  Polynomial.eval₂RingHom (scalarExtend φ) (ι E (MvPolynomial.C (φ Polynomial.X)))

def exchange (K : Type) [Field K] :
    (Seeds K)[X] →+* MvPolynomial (Fin 2) K[X] :=
  Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)

def unexchange (K : Type) [Field K] :
    MvPolynomial (Fin 2) K[X] →+* (Seeds K)[X] :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i))

theorem exchange_inj (K : Type) [Field K] : Function.Injective (exchange K) := by
  have h : (unexchange K).comp (exchange K) = RingHom.id ((Seeds K)[X]) := by
    apply Polynomial.ringHom_ext
    · have hc : (unexchange K).comp (MvPolynomial.map Polynomial.C) =
          Polynomial.C (R:=Seeds K) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp [unexchange]
        intro i
        simp [unexchange]
      intro a
      rw [RingHom.comp_apply,RingHom.id_apply]
      rw [exchange,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
      exact DFunLike.congr_fun hc a
    simp [unexchange,exchange]
  have hi : Function.LeftInverse (unexchange K) (exchange K) := fun p => DFunLike.congr_fun h p
  exact hi.injective

theorem coeffEmbed_exchange (φ : K[X] →+* E) :
    (coeffEmbed φ).comp (Polynomial.mapRingHom (ι K)) =
      ((ι E).comp (MvPolynomial.map φ)).comp (exchange K) := by
  apply Polynomial.ringHom_ext
  · intro s
    simp [coeffEmbed,exchange,scalarExtend_seed,mapSeed,MvPolynomial.map_map]
  simp [coeffEmbed,exchange]

theorem over_seed (f : (Param K)[X]) :
    ∃ (g : (Seeds K)[X]) (v : Seeds K), ι K v ≠ 0 ∧
      g.map (ι K) = C (ι K v)*f := by
  obtain ⟨v,hv⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Seeds K)) f.support f.coeff
  choose! d hd using hv
  let g := ∑ i ∈ f.support, Polynomial.monomial i (d i)
  have hn : ι K v.val ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors v.property
  refine ⟨g,v.val,hn,?_⟩
  have he (i : ℕ) (hi : i ∈ f.support) : ι K (d i) = ι K v.val * f.coeff i := by
    simpa only [ι,Algebra.smul_def] using hd i hi
  ext n
  unfold g
  rw [coeff_map,coeff_C_mul,finsetSum_coeff]
  by_cases h : n ∈ f.support
  · rw [Finset.sum_eq_single_of_mem n h,coeff_monomial,Finsupp.single_eq_same,he n h]
    intro i _ hn'
    simp [coeff_monomial,hn',Ne.symm hn']
  rw [notMem_support_iff.mp h,mul_zero,Finset.sum_eq_zero,map_zero]
  intro i hi
  have hne : i ≠ n := fun h' => h (h' ▸ hi)
  simp [coeff_monomial,hne,Ne.symm hne]

theorem coeffEmbed_inj (φ : K[X] →+* E) (hφ : Function.Injective φ) :
    Function.Injective (coeffEmbed φ) := by
  have hi : Function.Injective ((coeffEmbed φ).comp (Polynomial.mapRingHom (ι K))) := by
    rw [coeffEmbed_exchange]
    exact ((IsFractionRing.injective (Seeds E) (Param E)).comp
      (MvPolynomial.map_injective _ hφ)).comp (exchange_inj K)
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨g,v,hv,hg⟩ := over_seed f
  have h₀ : g=0 := by
    apply hi
    rw [RingHom.comp_apply,Polynomial.coe_mapRingHom,hg,_root_.map_mul,hf,mul_zero,map_zero]
  rw [h₀,Polynomial.map_zero] at hg
  exact (mul_eq_zero.mp hg.symm).resolve_left (C_ne_zero.mpr hv)

@[simp] theorem bi_X (i : Fin 5) : bi E (MvPolynomial.X i) = T E i :=
  MvPolynomial.eval₂Hom_X' .. 
@[simp] theorem bi_C (a : E) : bi E (MvPolynomial.C a) = C (C (ι E (MvPolynomial.C a))) :=
  MvPolynomial.eval₂Hom_C ..

theorem commute_bi (φ : K[X] →+* E) :
    (bi E).comp (transfer φ) =
      (mapRingHom (mapRingHom (coeffEmbed φ))).comp (rationalize K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [transfer,place,rationalize,put,coeffEmbed,scalarExtend_seed,mapSeed]
  intro i
  fin_cases i <;> simp [transfer,place,rationalize,put,T,coeffEmbed,scalarExtend_seed,mapSeed]

theorem bi_transfer (φ : K[X] →+* E) {f : Global K} (hz : MvPolynomial.degreeOf 2 f = 1) :
    bi E (transfer φ f) = C ((bi K (layer 1 f)).map (coeffEmbed φ))*Polynomial.X +
      C ((bi K (layer 0 f)).map (coeffEmbed φ)) := by
  have h := DFunLike.congr_fun (commute_bi φ) f
  rw [RingHom.comp_apply,RingHom.comp_apply,convert_layer hz] at h
  simpa only [coe_mapRingHom,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X] using h

end Koala29.Contact.Rational
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Koala29.Contact.Rational
set_option backward.isDefEq.respectTransparency false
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
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
namespace Koala29.Contact.Quadratic
open Polynomial Finset
variable {K : Type*} [Field K] {R : K[X][X]} {k h r v : ℕ}

def disc (R : K[X][X]) : K[X] :=
  R.coeff 1 ^ 2 - 4 * R.coeff 2 * R.coeff 0

theorem disc_dvd (hr : r≤2) (hv : v≤1)
    (hh : v=1 → r=1 ∧ (R.coeff 1).coeff 0 = 0)
    (hc : ∀ j, Polynomial.X^(r-j) ∣ R.coeff j) :
    Polynomial.X^(r*(r-1)+v) ∣ disc R := by
  unfold disc
  have h₀ : Polynomial.X^r ∣ R.coeff 0 := by simpa using hc 0
  by_cases h : v = 1
  · obtain ⟨rfl,h₁⟩ := hh h
    subst v
    have hx := X_dvd_iff.mpr h₁
    have ha : Polynomial.X ∣ R.coeff 0 := by simpa using h₀
    simpa using dvd_sub (dvd_pow hx (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_right ha (4 * R.coeff 2))
  have hv₀ : v=0 := by omega
  subst v
  by_cases h : r=2
  · subst r
    have h₁ : Polynomial.X ∣ R.coeff 1 := by simpa using hc 1
    exact dvd_sub (pow_dvd_pow_of_dvd h₁ 2) (dvd_mul_of_dvd_right h₀ _)
  rw [show r-1=0 by omega,mul_zero,zero_add,pow_zero]
  exact one_dvd _

theorem disc_degree (hc : ∀ j, R.coeff j ≠ 0 → (R.coeff j).natDegree + j*k ≤ 2*k+h) :
    (disc R).natDegree ≤ 2*k+2*h := by
  have hw (j : ℕ) (hj : j ≤ 2) : (R.coeff j).natDegree + j*k ≤ 2*k+h := by
    by_cases hn : R.coeff j=0
    · rw [hn,natDegree_zero,zero_add]
      exact (Nat.mul_le_mul_right k hj).trans (Nat.le_add_right ..)
    exact hc _ hn
  have h₀ := hw 0 (by decide)
  have h₁ := hw 1 (by decide)
  have h₂ := hw 2 (by decide)
  simp only [zero_mul,one_mul] at h₀ h₁
  refine (natDegree_sub_le ..).trans (max_le (natDegree_pow_le.trans ?_) ?_)
  · omega
  rw [mul_assoc,show (4:K[X]) = C (4:K) by rw [map_ofNat]]
  refine (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
  omega

theorem shift_form (hR : R.natDegree ≤ 2) (b : K[X]) :
    taylor b R =
      C (R.coeff 2)*Polynomial.X^2 + C (2*b*R.coeff 2+R.coeff 1)*Polynomial.X +
      C (b^2*R.coeff 2+b*R.coeff 1+R.coeff 0) := by
  have he := eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.mp hR)
  conv_lhs => rw [he]
  simp only [map_add,taylor_mul,taylor_pow,taylor_C,taylor_X,map_mul,map_pow,map_ofNat]
  ring

theorem disc_taylor (hR : R.natDegree ≤ 2) (b : K[X]) : disc (taylor b R)=disc R := by
  rw [shift_form hR b]
  simp [disc,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,-map_pow,-map_add,-map_mul]
  <;> ring

end Koala29.Contact.Quadratic
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
namespace Koala29.Contact.Quadratic
open Polynomial Finset
variable {K : Type*} [Field K] {R : K[X][X]} {k h r v : ℕ}

theorem disc_ne (ht : (2:K) ≠ 0) (hP : Prime R) (hR : R.natDegree=2) : disc R ≠ 0 := by
  intro hzero
  let A := R.coeff 2
  let B := R.coeff 1
  let D := R.coeff 0
  have hA : A ≠ 0 := by
    unfold A
    rw [←hR,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP.ne_zero
  have h2 : (2:K[X]) ≠ 0 := by
    rw [show (2:K[X]) = C (2:K) by rw [map_ofNat]]
    exact C_ne_zero.mpr ht
  let L := C (2*A)*Polynomial.X + C B
  have hL : L.natDegree = 1 := natDegree_linear (mul_ne_zero h2 hA)
  have h : L^2 = R * C (4*A) := by
    have he : R = C A * Polynomial.X^2 + C B*Polynomial.X + C D :=
      eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.mp hR.le)
    have hd := congrArg (C : K[X] →+* K[X][X]) hzero
    change C (B^2 - 4*A*D) = _ at hd
    rw [map_sub,map_pow,map_mul,map_mul,map_ofNat,map_zero] at hd
    unfold L
    rw [he,map_mul,map_ofNat,map_mul,map_ofNat]
    linear_combination hd
  have hh := natDegree_le_of_dvd (hP.dvd_of_dvd_pow (show R ∣ L^2 from ⟨_,h⟩))
    (show L ≠ 0 from fun he => by rw [he,natDegree_zero] at hL;omega)
  omega

theorem disc_map (a : K) :
    disc (R.map (taylorAlgHom a).toRingHom) = taylor a (disc R) := by
  change _ = (taylorAlgHom a).toRingHom (disc R)
  simp only [disc,coeff_map,map_sub,map_pow,map_mul,map_ofNat]

end Koala29.Contact.Quadratic
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1450000
set_option maxRecDepth 15000
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Classical Polynomial
variable{K I J R:Type} [Field K][Fintype I][Fintype J][Fintype R]
variable{F:Global K}{h H q:ℕ}{s:I→ℕ}{z:Sites K I J R h}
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
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
noncomputable section
namespace Koala29.Contact.Syl
open Polynomial Finset
variable {K : Type*} [Field K]
variable {R P : K[X][X]} {e q r d s : ℕ}

def cone (m n : ℕ) : ℕ := ∑ i : Fin m, (n - i.val)

theorem cone_form (m n : ℕ) :
    2 * cone m n + (n-m) * (n-m+1) = n*(n+1) := by
  induction m with
  | zero => simp [cone]
  | succ m ih =>
    have h : cone (m+1) n = cone m n + (n-m) := by
      simp [cone, Fin.sum_univ_castSucc]
    rw [h]
    by_cases hm : m < n
    · rw [show n-m = n-(m+1)+1 by omega] at ih ⊢
      rw [← ih]
      ring
    · simp only [show n-m=0 by omega,show n-(m+1)=0 by omega] at ih ⊢
      omega

theorem cone_le (hr : r ≤ e) :
    r*d + (cone e r + cone q d) ≤ cone (e+q) (r+d) := by
  have h₁ := cone_form e r
  have h₂ := cone_form q d
  have h₃ := cone_form (e+q) (r+d)
  rw [show r-e=0 by omega] at h₁
  have h₄ : (r+d-(e+q)) * (r+d-(e+q)+1) ≤ (d-q) * (d-q+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

def ordinary (A : K[X][X]) (m : ℕ) : Prop :=
  ∀ j : ℕ, (Polynomial.X : K[X])^(m-j) ∣ A.coeff j

def credit (e q r d : ℕ) (i : Fin (e+q)) : ℕ :=
  i.addCases (fun j => r-j.val) (fun j => d-j.val)
theorem credit_sum :
    ∑ i : Fin (e+q), credit e q r d i = cone e r + cone q d := by
  rw [Fin.sum_univ_add]
  simp only [credit,Fin.addCases_left,Fin.addCases_right,cone]

theorem entry (hR : ordinary R r) (hP : ordinary P d) (i j : Fin (e+q)) :
    (Polynomial.X : K[X])^(r+d-i.val-credit e q r d j) ∣ sylvester R P e q i j := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,credit,Fin.addCases_left]
    split
    · rename_i h
      have hji : j.val ≤ i.val := h.1
      exact dvd_trans (pow_dvd_pow _ (by omega)) (hP _)
    · exact dvd_zero _
  | right j =>
    simp only [sylvester,Matrix.of_apply,credit,Fin.addCases_right]
    split
    · rename_i h
      have hji : j.val ≤ i.val := h.1
      exact dvd_trans (pow_dvd_pow _ (by omega)) (hR _)
    · exact dvd_zero _

theorem order_resultant (hr : r ≤ e) (hR : ordinary R r) (hP : ordinary P d) :
    (Polynomial.X : K[X])^(r*d) ∣ resultant R P e q := by
  rw [resultant,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let a (i : Fin (e+q)) := r+d-(σ i).val-credit e q r d i
  have h : cone (e+q) (r+d) ≤ (∑ i : Fin (e+q), a i) + cone e r + cone q d := by
    rw [add_assoc,← credit_sum,← Finset.sum_add_distrib]
    unfold cone
    rw [← Equiv.sum_comp σ]
    apply Finset.sum_le_sum
    intro i hi
    dsimp only [a]
    omega
  have hd : r*d ≤ ∑ i : Fin (e+q), a i := by
    have hh := (cone_le (q:=q) (d:=d) hr).trans h
    omega
  refine dvd_trans (pow_dvd_pow _ hd) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => entry hR hP (σ i) i)


def weighted (A : K[X][X]) (k B : ℕ) : Prop :=
  ∀ j : ℕ, A.coeff j ≠ 0 → (A.coeff j).natDegree + j*k ≤ B

def allowance (e q k x H : ℕ) (j : Fin (e+q)) : ℕ :=
  j.val*k + j.addCases (fun _ => q*k+x) (fun _ => H)

theorem allowance_sum (k x H : ℕ) :
    ∑ i : Fin (e+q), allowance e q k x H i =
      (∑ i : Fin (e+q), i.val*k) + (e*(q*k+x)+q*H) := by
  unfold allowance
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_add]
  simp [Fin.addCases_left,Fin.addCases_right]

theorem entry_degree {k x H : ℕ}
    (hR : weighted R k (e*k+H)) (hP : weighted P k (q*k+x)) (i j : Fin (e+q))
    (hn : sylvester R P e q i j ≠ 0) :
    (sylvester R P e q i j).natDegree + i.val*k ≤ allowance e q k x H j := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,allowance,Fin.addCases_left,Fin.val_castAdd] at *
    split at hn
    · rename_i h
      have hji : j.val ≤ i.val := h.1
      rw [if_pos h]
      have hd := hP _ hn
      rw [Nat.sub_mul] at hd
      have hm := Nat.mul_le_mul_right k hji
      omega
    · contradiction
  | right j =>
    simp only [sylvester,Matrix.of_apply,allowance,Fin.addCases_right,Fin.val_natAdd] at *
    split at hn
    · rename_i h
      have hji : j.val ≤ i.val := h.1
      rw [if_pos h,Nat.add_mul]
      have hd := hR _ hn
      rw [Nat.sub_mul] at hd
      have hm := Nat.mul_le_mul_right k hji
      omega
    · contradiction

theorem degree_resultant {k x H : ℕ}
    (hR : weighted R k (e*k+H)) (hP : weighted P k (q*k+x)) :
    (resultant R P e q).natDegree ≤ e*(q*k+x)+q*H := by
  rw [resultant,Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le _ _).trans
  by_cases hv : ∃ i, sylvester R P e q (σ i) i = 0
  · obtain ⟨i,hi⟩ := hv
    rw [Finset.prod_eq_zero (f := fun j => sylvester R P e q (σ j) j) (Finset.mem_univ i) hi, natDegree_zero]
    omega
  push Not at hv
  apply (natDegree_prod_le _ _).trans
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => entry_degree hR hP (σ i) i (hv i))
  rw [Finset.sum_add_distrib, allowance_sum, Equiv.sum_comp σ (fun i => i.val*k)] at h
  omega

theorem ordinary_of_dilate
    (hd : (C Polynomial.X)^d ∣ P.comp (C Polynomial.X * Polynomial.X)) : ordinary P d := by
  rw [← map_pow, C_dvd_iff_dvd_coeff] at hd
  intro j
  rw [X_pow_dvd_iff]
  intro i hi
  have hc := hd j
  rw [comp_C_mul_X_coeff] at hc
  have ha := X_pow_dvd_iff.mp hc (i+j) (by omega)
  rwa [coeff_mul_X_pow] at ha

theorem order_of_pole {A : K[X]} (hr : r ≤ e) (he : e+1 ≤ q)
    (hdeg : R.natDegree ≤ e) (hR : ordinary R r)
    (hs : (C Polynomial.X)^s ∣ P.comp (C Polynomial.X * Polynomial.X) + Polynomial.X * (C (Polynomial.X*A)*R).comp (C Polynomial.X * Polynomial.X)) :
    (Polynomial.X : K[X])^(r*s) ∣ resultant R P e q := by
  have hd : (C A * Polynomial.X).natDegree + e ≤ q := by
    have h0 := natDegree_mul_le (p := C A) (q := Polynomial.X)
    rw [natDegree_C, natDegree_X] at h0
    omega
  have hp : ordinary (P + R * (C A * Polynomial.X)) s := by
    apply ordinary_of_dilate
    rw [add_comp,mul_comp,mul_comp,C_comp,X_comp]
    rw [mul_comp,C_comp,map_mul] at hs
    convert hs using 1
    ring
  rw [← resultant_add_mul_right R P (C A * Polynomial.X) e q hd hdeg]
  exact order_resultant hr hR hp

theorem order_regular (hr : r ≤ e) (hR : ordinary R r)
    {Q : K[X][X]} (hQ : (C Polynomial.X)^d ∣ Q.comp (C Polynomial.X * Polynomial.X))
    (hs : (C Polynomial.X)^d ∣ P.comp (C Polynomial.X * Polynomial.X) + Polynomial.X * Q.comp (C Polynomial.X * Polynomial.X)) :
    (Polynomial.X : K[X])^(r*d) ∣ resultant R P e q := by
  have hp : (C Polynomial.X)^d ∣ P.comp (C Polynomial.X * Polynomial.X) := by
    have hx := dvd_sub hs (dvd_mul_of_dvd_right hQ Polynomial.X)
    simpa using hx
  exact order_resultant hr hR (ordinary_of_dilate hp)

theorem resultant_shift (hq : P.natDegree ≤ q) (a : K[X]) :
    resultant (R.taylor a) (P.taylor a) R.natDegree q =
      resultant R P R.natDegree q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [resultant_add_right_deg _ _ _ _ _ (by simp : (P.taylor a).natDegree ≤ P.natDegree),
    resultant_add_right_deg R P _ _ _ le_rfl, coeff_taylor_natDegree]
  have ht := resultant_taylor R P a
  rw [natDegree_taylor,natDegree_taylor] at ht
  rw [ht,leadingCoeff]

end Koala29.Contact.Syl
end

noncomputable section
namespace Koala29.Contact.Syl
open Polynomial
open scoped Polynomial
variable {K : Type*} [Field K] {R S : K[X][X]} {c d r s e : ℕ}

def zoom (F : K[X][X]) : K[X][X] := F.comp (C Polynomial.X*Polynomial.X)

def fiber (F : K[X][X]) : K[X] := F.map (evalRingHom 0)

theorem fiber_mul : fiber (R*S) = fiber R * fiber S := Polynomial.map_mul _
theorem zoom_mul : zoom (R*S) = zoom R * zoom S := mul_comp _ _ _
theorem fiber_coeff (i : ℕ) : (fiber R).coeff i = (R.coeff i).coeff 0 := by
  simp [fiber,coeff_map,coeff_zero_eq_eval_zero]

theorem ordinary_iff : ordinary R r ↔ (C Polynomial.X)^r ∣ zoom R := by
  refine ⟨?_,ordinary_of_dilate⟩
  intro h
  rw [zoom,← map_pow,C_dvd_iff_dvd_coeff]
  intro i
  rw [comp_C_mul_X_coeff]
  have hh := mul_dvd_mul (h i) (dvd_refl (Polynomial.X^i))
  rw [← pow_add] at hh
  exact dvd_trans (pow_dvd_pow Polynomial.X (by omega)) hh

theorem ordinary_zero (R : K[X][X]) : ordinary R 0 :=
  fun j => by simp

theorem ordinary_mul (a : ordinary R r) (b : ordinary S s) : ordinary (R*S) (r+s) := by
  rw [ordinary_iff,zoom_mul,pow_add]
  exact mul_dvd_mul (ordinary_iff.mp a) (ordinary_iff.mp b)

theorem ordinary_pow (a : ordinary R r) (e : ℕ) : ordinary (R^e) (e*r) := by
  induction e with
  | zero => simpa using ordinary_zero (1 : K[X][X])
  | succ e hi => rw [pow_succ,Nat.succ_mul];exact ordinary_mul hi a

theorem ordinary_fiber (a : ordinary R r) : Polynomial.X^r ∣ fiber R := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [fiber_coeff]
  exact X_pow_dvd_iff.mp (a i) 0 (by omega)

structure Sharp (R : K[X][X]) (r : ℕ) : Prop where
  low : ordinary R r
  top : (R.coeff r).coeff 0 ≠ 0

theorem Sharp.mul (a : Sharp R r) (b : Sharp S s) : Sharp (R*S) (r+s) := by
  refine ⟨ordinary_mul a.low b.low,?_⟩
  rw [← fiber_coeff,fiber_mul]
  obtain ⟨U,hu⟩ := ordinary_fiber a.low
  obtain ⟨V,hv⟩ := ordinary_fiber b.low
  have A := a.top
  have B := b.top
  rw [← fiber_coeff,hu,coeff_X_pow_mul',if_pos le_rfl,tsub_self] at A
  rw [← fiber_coeff,hv,coeff_X_pow_mul',if_pos le_rfl,tsub_self] at B
  rw [hu,hv,mul_mul_mul_comm,← pow_add,coeff_X_pow_mul',if_pos le_rfl,tsub_self,coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero]
  exact mul_ne_zero A B

theorem Sharp.pow (a : Sharp R r) (e : ℕ) : Sharp (R^e) (e*r) := by
  induction e with
  | zero => rw [pow_zero,zero_mul];exact ⟨ordinary_zero _,by simp⟩
  | succ e hi => rw [pow_succ,Nat.succ_mul];exact hi.mul a

theorem sharp_linear (hf : fiber R ≠ 0) (he : R.natDegree ≤ 1) : ∃ r, Sharp R r := by
  by_cases hc : (R.coeff 0).coeff 0 = 0
  · refine ⟨1,?_,?_⟩
    · intro i
      rcases Nat.eq_zero_or_pos i with hi|hi
      · subst i; simpa [X_dvd_iff] using hc
      · simp [show 1-i=0 by omega]
    · intro h
      apply hf
      ext i
      rw [fiber_coeff,coeff_zero]
      by_cases hi : i ≤ 1
      · interval_cases i <;> assumption
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < i),coeff_zero]
  exact ⟨0,ordinary_zero _,hc⟩

theorem Sharp.bound (h : Sharp R r) : r ≤ R.natDegree := by
  by_contra! hlt
  exact h.top (by rw [coeff_eq_zero_of_natDegree_lt hlt,coeff_zero])

theorem sharp_factors (hf : fiber R ≠ 0)
    (hl : ∀ T, Prime T → T ∣ R → T.natDegree ≤ 1) : ∃ r, Sharp R r := by
  revert hf hl
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp [fiber]
  | h₂ x hx =>
    intro hf _
    exact sharp_linear hf (by rw [natDegree_eq_zero_of_isUnit hx];omega)
  | h₃ a p _ hp ih =>
    intro hf hl
    rw [fiber_mul] at hf
    obtain ⟨r,hr⟩ := sharp_linear (left_ne_zero_of_mul hf) (hl p hp (dvd_mul_right p a))
    obtain ⟨s,hs⟩ := ih (right_ne_zero_of_mul hf) (fun T ht hd =>
      hl T ht (dvd_mul_of_dvd_right hd p))
    exact ⟨_,hr.mul hs⟩

end Koala29.Contact.Syl
end

noncomputable section
namespace Koala29.Contact.Syl
open Polynomial
open scoped Polynomial
variable {K : Type*} [Field K] {R S : K[X][X]} {c d r s e : ℕ}

structure ExactAt (R : K[X][X]) (r : ℕ) : Prop where
  low : ordinary R r
  high : ¬ordinary R (r+1)

theorem Sharp.exactAt (h : Sharp R r) : ExactAt R r := by
  refine ⟨h.low,?_⟩
  intro ho
  exact h.top (X_pow_dvd_iff.mp (ho r) 0 (by omega))

lemma exact_product {G : Type*} [CommRing G] [IsDomain G] {p a b : G}
    (hp : Prime p) (ha : p^r ∣ a) (hb : p^s ∣ b)
    (ha' : ¬p^(r+1) ∣ a) (hb' : ¬p^(s+1) ∣ b) :
    ¬p^(r+s+1) ∣ a*b := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  rw [pow_succ] at ha' hb'
  rw [pow_succ,pow_add,mul_mul_mul_comm (p^r) u (p^s)]
  have hu := pow_ne_zero r hp.ne_zero
  have hv := pow_ne_zero s hp.ne_zero
  rw [mul_dvd_mul_iff_left hu] at ha'
  rw [mul_dvd_mul_iff_left hv] at hb'
  rw [mul_dvd_mul_iff_left (mul_ne_zero hu hv)]
  exact fun h => (hp.dvd_or_dvd h).elim ha' hb'

theorem ExactAt.mul (a : ExactAt R r) (b : ExactAt S s) : ExactAt (R*S) (r+s) := by
  refine ⟨ordinary_mul a.low b.low,?_⟩
  rw [ordinary_iff,zoom_mul]
  exact exact_product (prime_C_iff.mpr prime_X) (ordinary_iff.mp a.low) (ordinary_iff.mp b.low)
    (mt ordinary_iff.mpr a.high) (mt ordinary_iff.mpr b.high)

theorem ExactAt.pow (a : ExactAt R r) (e : ℕ) : ExactAt (R^e) (e*r) := by
  induction e with
  | zero =>
    have h : Sharp (1 : K[X][X]) 0 := ⟨ordinary_zero _,by simp⟩
    simpa using h.exactAt
  | succ e hi => rw [pow_succ,Nat.succ_mul];exact hi.mul a

theorem ExactAt.cast {u : K[X]} (hu : Polynomial.X^c ∣ u) (hu' : ¬Polynomial.X^(c+1) ∣ u) :
    ExactAt (C u) c := by
  constructor
  · intro i
    by_cases hi : i = 0
    · simpa [hi] using hu
    simp [coeff_C,hi]
  · intro h
    exact hu' (by simpa using h 0)

theorem exact_quad (hf : fiber R ≠ 0) (he : R.natDegree ≤ 2) :
    ∃ r ≤ 2, ExactAt R r ∧ (Sharp R r ∨ (r=1 ∧ (R.coeff 1).coeff 0=0)) := by
  by_cases h₀ : (R.coeff 0).coeff 0 = 0
  · have h₁ : ordinary R 1 := by
      intro i
      rcases Nat.eq_zero_or_pos i with hi|hi
      · subst i;simpa [X_dvd_iff] using h₀
      simp [show 1-i=0 by omega]
    by_cases h₂ : ordinary R 2
    · have h : Sharp R 2 := by
        refine ⟨h₂,?_⟩
        intro bad
        apply hf
        ext i
        rw [fiber_coeff,coeff_zero]
        rcases lt_trichotomy i 2 with hi|hi|hi
        · exact X_pow_dvd_iff.mp (h₂ i) 0 (by omega)
        · rwa [hi]
        rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < i),coeff_zero]
      exact ⟨2,le_rfl,h.exactAt,.inl h⟩
    refine ⟨1,by decide,⟨h₁,h₂⟩,?_⟩
    by_cases h : (R.coeff 1).coeff 0=0
    · exact .inr ⟨rfl,h⟩
    exact .inl ⟨h₁,h⟩
  have h : Sharp R 0 := ⟨ordinary_zero _,h₀⟩
  exact ⟨0,Nat.zero_le _,h.exactAt,.inl h⟩

lemma exact_witness (h : ExactAt R r) :
    ∃ i j, i+j=r ∧ (R.coeff i).coeff j ≠ 0 := by
  have he : ¬∀ i : ℕ, (Polynomial.X:K[X])^(r+1-i) ∣ R.coeff i := h.high
  simp only [X_pow_dvd_iff] at he
  push Not at he
  obtain ⟨i,j,hj,hij⟩ := he
  have : ¬ j < r-i := fun ht => hij (X_pow_dvd_iff.mp (h.low i) j ht)
  exact ⟨i,j,by omega,hij⟩

end Koala29.Contact.Syl
end

noncomputable section
namespace Koala29.Contact.Syl
open Polynomial
open scoped Polynomial
variable {K : Type} [Field K]
variable {R P Q : K[X][X]} {u : K[X]} {c r s e n q : ℕ}

theorem order_pole_power
    (hr : r ≤ e) (hR : ordinary R r) (hdeg : R.natDegree ≤ e)
    (hn : 0 < n) (he : n*e+1 ≤ q) (hu : Polynomial.X ∣ u)
    (hs : (C Polynomial.X)^s ∣ P.comp (C Polynomial.X*Polynomial.X) + Polynomial.X * (C u*R^n).comp (C Polynomial.X*Polynomial.X)) :
    (Polynomial.X : K[X])^(r*s) ∣ resultant R P e q := by
  obtain ⟨v,rfl⟩ := hu
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hd : (C v * Polynomial.X * R^m).natDegree + e ≤ q := by
    have h0 := natDegree_mul_le (p:=C v) (q:=Polynomial.X)
    have h1 := natDegree_mul_le (p:=C v*Polynomial.X) (q:=R^m)
    rw [natDegree_C, natDegree_X] at h0
    rw [natDegree_pow] at h1
    rw [Nat.succ_mul] at he
    have := Nat.mul_le_mul_left m hdeg
    omega
  have hp : ordinary (P + R * (C v * Polynomial.X * R^m)) s := by
    apply ordinary_of_dilate
    rw [add_comp,mul_comp,mul_comp,mul_comp,C_comp,X_comp,pow_comp]
    rw [mul_comp,C_comp,pow_succ,mul_comp,pow_comp,map_mul] at hs
    convert hs using 1
    ring
  rw [← resultant_add_mul_right R P (C v * Polynomial.X * R^m) e q hd hdeg]
  exact order_resultant hr hR hp

def exception (c n r s : ℕ) := if c=0 ∧ n*r < s then 1 else 0

theorem exact_charge (hu : Polynomial.X^c ∣ u) (hu' : ¬ Polynomial.X^(c+1) ∣ u)
    (hR : ExactAt R r) (hr : r ≤ e) (hdeg : R.natDegree ≤ e)
    (hn : 0 < n) (he : n*e+1 ≤ q)
    (h0 : Polar.t K ^ s ∣ Polar.sample 1 P (C u*R^n) 0)
    (h1 : Polar.t K ^ s ∣ Polar.sample 1 P (C u*R^n) 1) :
    let v := exception c n r s
    s ≤ n*r+c+(if c+v=0 then 0 else 1) ∧
      (v=0 ∨ (v=1 ∧ c=0 ∧ ¬Sharp R r)) ∧
      (Polynomial.X:K[X])^(r*(s-v)) ∣ resultant R P e q := by
  intro v
  have hQ := (ExactAt.cast hu hu').mul (hR.pow n)
  obtain ⟨i,j,hij,hw⟩ := exact_witness hQ
  have hb := Polar.physical h0 h1 hw
  have hz := Polar.radial h0
  by_cases hc : c=0
  · subst c
    by_cases hs : n*r<s
    · have hv : v=1 := if_pos ⟨rfl,hs⟩
      refine ⟨by rw [hv];norm_num;omega,.inr ⟨hv,rfl,?_⟩,?_⟩
      · intro hsharp
        have hu0 : Sharp (C u) 0 := by
          refine ⟨ordinary_zero _,?_⟩
          simpa [X_dvd_iff] using hu'
        have hx := Polar.physical h0 h1 (hu0.mul (hsharp.pow n)).top
        omega
      exact order_regular hr hR.low
        (dvd_trans (pow_dvd_pow _ (by omega)) (ordinary_iff.mp hQ.low))
        (dvd_trans (pow_dvd_pow _ (by omega)) hz)
    have hv : v=0 := if_neg (fun h => hs h.2)
    refine ⟨by omega,.inl hv,?_⟩
    exact order_regular hr hR.low
      (dvd_trans (pow_dvd_pow _ (by omega)) (ordinary_iff.mp hQ.low))
      (dvd_trans (pow_dvd_pow _ (by omega)) hz)
  have hv : v=0 := if_neg (fun h => hc h.1)
  refine ⟨by split <;> omega,.inl hv,?_⟩
  rw [hv,Nat.sub_zero]
  exact order_pole_power hr hR.low hdeg hn he
    (dvd_trans (dvd_pow_self _ hc) hu) hz

end Koala29.Contact.Syl
end

noncomputable section
namespace Koala29.Contact.Syl
open Polynomial Finset
open scoped Polynomial
variable {K : Type} [Field K] {P R : K[X][X]} {k x c e q : ℕ}

def moved (a b : K) : K[X][X] →+* K[X][X] :=
  (taylorAlgHom (C b)).toRingHom.comp (Polynomial.mapRingHom (taylorAlgHom a).toRingHom)

theorem moved_def (a b : K) (T : K[X][X]) :
    moved a b T = taylor (C b) (T.map (taylorAlgHom a).toRingHom) := rfl

theorem moved_natDegree (a b : K) (T : K[X][X]) : (moved a b T).natDegree = T.natDegree := by
  rw [moved_def,natDegree_taylor,natDegree_map_eq_of_injective]
  exact taylor_injective a

theorem moved_cast (a b : K) (u : K[X]) : moved a b (C u) = C (taylor a u) := by
  rw [moved_def,map_C,taylor_C];rfl

theorem moved_full (a b : K) (h : R.IsPrimitive) : fiber (moved a b R) ≠ 0 := by
  intro hx
  rw [fiber,moved_def,map_taylor,taylor_eq_zero] at hx
  have hn : C (Polynomial.X-C a) ∣ R := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have ht := congrArg (fun B : K[X] => B.coeff i) hx
    simp only [coeff_map,coeff_zero] at ht
    rw [dvd_iff_isRoot,IsRoot.def,← taylor_coeff_zero,coeff_zero_eq_eval_zero]
    exact ht
  exact (prime_X_sub_C a).not_unit ((isPrimitive_iff_isUnit_of_C_dvd.mp h) _ hn)

theorem moved_resultant (a b : K) (hp : P.natDegree ≤ q) :
    resultant (moved a b R) (moved a b P) R.natDegree q =
      taylor a (resultant R P R.natDegree q) := by
  have he : (R.map (taylorAlgHom a).toRingHom).natDegree = R.natDegree := by
    simpa only [moved_def,natDegree_taylor] using moved_natDegree a b R
  have hq : (P.map (taylorAlgHom a).toRingHom).natDegree ≤ q := natDegree_map_le.trans hp
  rw [moved_def,moved_def,← he,resultant_shift hq,he,resultant_map_map]
  rfl

theorem linear_moved (a b : K) (hf : fiber (moved a b R) ≠ 0)
    (hl : ∀ T, Prime T → T ∣ R → T.natDegree ≤ 1) : ∃ r, Sharp (moved a b R) r := by
  revert hf hl
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp [fiber]
  | h₂ x hx =>
    intro hf _
    exact sharp_linear hf (by rw [moved_natDegree,natDegree_eq_zero_of_isUnit hx];omega)
  | h₃ z p _ hp ih =>
    intro hf hl
    rw [map_mul,fiber_mul] at hf
    obtain ⟨r,hr⟩ := sharp_linear (left_ne_zero_of_mul hf)
      (by rw [moved_natDegree];exact hl p hp (dvd_mul_right p z))
    obtain ⟨s,hs⟩ := ih (right_ne_zero_of_mul hf) (fun T ht hd =>
      hl T ht (dvd_mul_of_dvd_right hd p))
    rw [map_mul]
    exact ⟨_,hr.mul hs⟩

theorem xd_taylor (u : K[X]) (a : K) (m : ℕ) :
    Polynomial.X^m ∣ taylor a u ↔ (Polynomial.X-C a)^m ∣ u := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨taylor (-a) v,taylor_injective a ?_⟩
    rw [hv,taylor_mul,taylor_pow,taylor_X_sub_C,taylor_taylor,add_neg_cancel,taylor_zero]
  rintro ⟨v,rfl⟩
  rw [taylor_mul,taylor_pow,taylor_X_sub_C]
  exact dvd_mul_right _ _

theorem xd_exact {u : K[X]} (hu : u ≠ 0) (a : K) :
    Polynomial.X^(rootMultiplicity a u) ∣ taylor a u ∧ ¬ Polynomial.X^(rootMultiplicity a u +1) ∣ taylor a u := by
  rw [xd_taylor,xd_taylor]
  exact ⟨pow_rootMultiplicity_dvd u a,pow_rootMultiplicity_not_dvd hu a⟩

theorem sum_multiplicities {ι : Type} [Fintype ι] {a : ι → K} (ha : Function.Injective a)
    (u : K[X]) : ∑ i, rootMultiplicity (a i) u ≤ u.natDegree := by
  classical
  let B := univ.image a ∪ u.roots.toFinset
  have hb : ∑ z ∈ u.roots.toFinset, u.roots.count z = ∑ z ∈ B, u.roots.count z := by
    apply sum_subset (subset_union_right)
    intro z _ hz
    exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hz)
  have h := (Multiset.toFinset_sum_count_eq u.roots).trans_le (card_roots' u)
  rw [hb] at h
  refine le_trans ?_ h
  have ht : (∑ i, rootMultiplicity (a i) u) = ∑ z ∈ univ.image a, u.roots.count z := by
    rw [sum_image ha.injOn]
    simp only [count_roots]
  rw [ht]
  exact sum_le_sum_of_subset subset_union_left

end Koala29.Contact.Syl
end

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
namespace Koala29.Contact.Syl
open Polynomial
variable {K : Type*} [Field K] {R : K[X][X]} {u : K[X]} {n e k x : ℕ}

theorem weighted_factor (hu : u ≠ 0) (hR : R ≠ 0) (hdeg : R.natDegree = e)
    (hn : n = 1 ∨ (n = 2 ∧ e = 2)) (he : n*e ≤ 4)
    (hQ : weighted (C u * R^n) k (4*k+x)) :
    ∃ H : ℕ, weighted R k (e*k+H) ∧ u.natDegree+n*H ≤ (4-n*e)*k+x := by
  have hp (j : ℕ) (hj : (R^n).coeff j ≠ 0) :
      u.natDegree + ((R^n).coeff j).natDegree + j*k ≤ 4*k+x := by
    have hh := hQ j (by rw [coeff_C_mul]; exact mul_ne_zero hu hj)
    rw [coeff_C_mul,natDegree_mul hu hj] at hh
    exact hh
  have ht : R.coeff e ≠ 0 := by
    rw [← hdeg]
    exact leadingCoeff_ne_zero.mpr hR
  rcases hn with rfl | ⟨rfl,rfl⟩
  · simp only [one_mul,pow_one] at he hp ⊢
    have hl := hp e ht
    have hd := Nat.mul_le_mul_right k he
    refine ⟨(4-e)*k+x-u.natDegree,?_,?_⟩
    · intro j hj
      have := hp j hj
      rw [Nat.sub_mul]
      omega
    · rw [Nat.sub_mul]
      omega
  have htop : (R^2).coeff 4 = R.coeff 2 ^ 2 := by
    have h := leadingCoeff_pow R 2
    unfold leadingCoeff at h
    rw [natDegree_pow,hdeg] at h
    exact h
  have h4 := hp 4 (by rw [htop]; exact pow_ne_zero 2 ht)
  rw [htop,natDegree_pow] at h4
  have h0 : u.natDegree + 2*(R.coeff 0).natDegree ≤ 4*k+x := by
    by_cases hz : R.coeff 0 = 0
    · rw [hz,natDegree_zero]
      omega
    have hbot : (R^2).coeff 0 = R.coeff 0 ^ 2 := by simp [pow_two]
    have hh := hp 0 (by rw [hbot]; exact pow_ne_zero 2 hz)
    rw [hbot,natDegree_pow] at hh
    omega
  have h2 : u.natDegree + ((R^2).coeff 2).natDegree + 2*k ≤ 4*k+x := by
    by_cases hz : (R^2).coeff 2 = 0
    · rw [hz,natDegree_zero]
      omega
    exact hp 2 hz
  have mid : R.coeff 1 ^ 2 =
      (R^2).coeff 2 - (R.coeff 0 * R.coeff 2 + R.coeff 2 * R.coeff 0) := by
    rw [pow_two R,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [Finset.sum_range_succ]
    <;> ring
  have hm := natDegree_sub_le ((R^2).coeff 2)
    (R.coeff 0 * R.coeff 2 + R.coeff 2 * R.coeff 0)
  rw [← mid,natDegree_pow] at hm
  have ha := natDegree_add_le (R.coeff 0 * R.coeff 2) (R.coeff 2 * R.coeff 0)
  have hb := natDegree_mul_le (p:=R.coeff 0) (q:=R.coeff 2)
  have hc := natDegree_mul_le (p:=R.coeff 2) (q:=R.coeff 0)
  have h1 : u.natDegree + 2*(R.coeff 1).natDegree + 2*k ≤ 4*k+x := by omega
  clear hm ha hb hc
  refine ⟨(x-u.natDegree)/2,?_,by omega⟩
  intro j hj
  have hj' := le_of_not_gt (fun hh => hj (coeff_eq_zero_of_natDegree_lt hh))
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> omega

end Koala29.Contact.Syl
end

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace Koala29.Contact
open Finset

def verticalLimit (q e : ℕ) : ℕ :=
  match q, e with
  | 5, 0 => 262144
  | 5, 1 => 262144
  | 5, 2 => 54000
  | 5, 3 => 23900
  | 5, 4 => 18000
  | 6, 0 => 262144
  | 6, 1 => 262144
  | 6, 2 => 262144
  | 6, 3 => 45200
  | 6, 4 => 30000
  | 6, 5 => 37100
  | _, _ => 0

theorem contactDual5 {ι : Type*} (J : Finset ι)
    (s r c v w : ι → ℕ) (e K x E H : ℕ)
    (hj : J.card = 262144) (he : e ≤ 4)
    (hk : 132039 ≤ K) (hk' : K ≤ 132364) (hE : E ≤ 2586)
    (hR : ∀ i ∈ J, r i ≤ e)
    (hV : ∀ i ∈ J, v i = 0 ∨ (v i = 1 ∧ 0 < r i ∧ r i < e))
    (hs : ∀ i ∈ J, s i ≤ 6)
    (hs' : ∀ i ∈ J, s i ≤ r i + c i + if c i + v i = 0 then 0 else 1)
    (hw : ∀ i ∈ J, s i * r i ≤ w i + v i * r i)
    (hC : (∑ i ∈ J, c i) + H ≤ (4-e)*K + x)
    (hW : (∑ i ∈ J, w i) ≤ e*(5*K+x) + 5*H)
    (hL : (∑ i ∈ J, v i) ≤ verticalLimit 5 e) :
    50 * (∑ i ∈ J, s i) + 71*E ≤ 50 * (2*262144 + 3*K + 800) + 71*x := by
  interval_cases e
  · have loc (i : ι) (hi : i ∈ J) :
        1 * s i ≤ 1 + 1 * c i + 0 * w i + 0 * v i := by
      have hc := hR i hi
      have hv := hV i hi
      have hs0 := hs i hi
      have hs1 := hs' i hi
      have hw0 := hw i hi
      generalize hr : r i = u at hc hv hs1 hw0
      interval_cases u <;> split at hs1 <;> omega
    have hsum := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, hj, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change (∑ i ∈ J, v i) ≤ 262144 at hL
    norm_num at hC hW hsum
    omega
  · have loc (i : ι) (hi : i ∈ J) :
        5 * s i ≤ 7 + 5 * c i + 1 * w i + 0 * v i := by
      have hc := hR i hi
      have hv := hV i hi
      have hs0 := hs i hi
      have hs1 := hs' i hi
      have hw0 := hw i hi
      generalize hr : r i = u at hc hv hs1 hw0
      interval_cases u <;> split at hs1 <;> omega
    have hsum := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, hj, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change (∑ i ∈ J, v i) ≤ 262144 at hL
    norm_num at hC hW hsum
    omega
  · have loc (i : ι) (hi : i ∈ J) :
        5 * s i ≤ 7 + 5 * c i + 1 * w i + 2 * v i := by
      have hc := hR i hi
      have hv := hV i hi
      have hs0 := hs i hi
      have hs1 := hs' i hi
      have hw0 := hw i hi
      generalize hr : r i = u at hc hv hs1 hw0
      interval_cases u <;> split at hs1 <;> omega
    have hsum := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, hj, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change (∑ i ∈ J, v i) ≤ 54000 at hL
    norm_num at hC hW hsum
    omega
  · have loc (i : ι) (hi : i ∈ J) :
        70 * s i ≤ 131 + 69 * c i + 10 * w i + 39 * v i := by
      have hc := hR i hi
      have hv := hV i hi
      have hs0 := hs i hi
      have hs1 := hs' i hi
      have hw0 := hw i hi
      generalize hr : r i = u at hc hv hs1 hw0
      interval_cases u <;> split at hs1 <;> omega
    have hsum := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, hj, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change (∑ i ∈ J, v i) ≤ 23900 at hL
    norm_num at hC hW hsum
    omega
  · have loc (i : ι) (hi : i ∈ J) :
        50 * s i ≤ 102 + 43 * c i + 7 * w i + 35 * v i := by
      have hc := hR i hi
      have hv := hV i hi
      have hs0 := hs i hi
      have hs1 := hs' i hi
      have hw0 := hw i hi
      generalize hr : r i = u at hc hv hs1 hw0
      interval_cases u <;> split at hs1 <;> omega
    have hsum := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, hj, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change (∑ i ∈ J, v i) ≤ 18000 at hL
    norm_num at hC hW hsum
    omega

theorem contactDual6 {ι : Type*} (J : Finset ι)
    (s r c v w : ι → ℕ) (e K x E H : ℕ)
    (hj : J.card = 262144) (he : e ≤ 5)
    (hk : 132039 ≤ K) (hk' : K ≤ 132282) (hE : E ≤ 2422)
    (hR : ∀ i ∈ J, r i ≤ e)
    (hV : ∀ i ∈ J, v i = 0 ∨ (v i = 1 ∧ 0 < r i ∧ r i < e))
    (hs : ∀ i ∈ J, s i ≤ 7)
    (hs' : ∀ i ∈ J, s i ≤ r i + c i + if c i + v i = 0 then 0 else 1)
    (hw : ∀ i ∈ J, s i * r i ≤ w i + v i * r i)
    (hC : (∑ i ∈ J, c i) + H ≤ (5-e)*K + x)
    (hW : (∑ i ∈ J, w i) ≤ e*(6*K+x) + 6*H)
    (hL : (∑ i ∈ J, v i) ≤ verticalLimit 6 e) :
    20 * (∑ i ∈ J, s i) + 29*E ≤ 20 * (3*262144 + 327700) + 29*x := by
  interval_cases e
  · have loc (i : ι) (hi : i ∈ J) :
        1 * s i ≤ 1 + 1 * c i + 0 * w i + 0 * v i := by
      have hc := hR i hi
      have hv := hV i hi
      have hs0 := hs i hi
      have hs1 := hs' i hi
      have hw0 := hw i hi
      generalize hr : r i = u at hc hv hs1 hw0
      interval_cases u <;> split at hs1 <;> omega
    have hsum := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, hj, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change (∑ i ∈ J, v i) ≤ 262144 at hL
    norm_num at hC hW hsum
    omega
  · have loc (i : ι) (hi : i ∈ J) :
        1 * s i ≤ 2 + 1 * c i + 0 * w i + 0 * v i := by
      have hc := hR i hi
      have hv := hV i hi
      have hs0 := hs i hi
      have hs1 := hs' i hi
      have hw0 := hw i hi
      generalize hr : r i = u at hc hv hs1 hw0
      interval_cases u <;> split at hs1 <;> omega
    have hsum := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, hj, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change (∑ i ∈ J, v i) ≤ 262144 at hL
    norm_num at hC hW hsum
    omega
  · have loc (i : ι) (hi : i ∈ J) :
        71 * s i ≤ 144 + 60 * c i + 10 * w i + 0 * v i := by
      have hc := hR i hi
      have hv := hV i hi
      have hs0 := hs i hi
      have hs1 := hs' i hi
      have hw0 := hw i hi
      generalize hr : r i = u at hc hv hs1 hw0
      interval_cases u <;> split at hs1 <;> omega
    have hsum := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, hj, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change (∑ i ∈ J, v i) ≤ 262144 at hL
    norm_num at hC hW hsum
    omega
  · have loc (i : ι) (hi : i ∈ J) :
        7 * s i ≤ 14 + 6 * c i + 1 * w i + 3 * v i := by
      have hc := hR i hi
      have hv := hV i hi
      have hs0 := hs i hi
      have hs1 := hs' i hi
      have hw0 := hw i hi
      generalize hr : r i = u at hc hv hs1 hw0
      interval_cases u <;> split at hs1 <;> omega
    have hsum := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, hj, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change (∑ i ∈ J, v i) ≤ 45200 at hL
    norm_num at hC hW hsum
    omega
  · have loc (i : ι) (hi : i ∈ J) :
        49 * s i ≤ 97 + 43 * c i + 7 * w i + 36 * v i := by
      have hc := hR i hi
      have hv := hV i hi
      have hs0 := hs i hi
      have hs1 := hs' i hi
      have hw0 := hw i hi
      generalize hr : r i = u at hc hv hs1 hw0
      interval_cases u <;> split at hs1 <;> omega
    have hsum := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, hj, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change (∑ i ∈ J, v i) ≤ 30000 at hL
    norm_num at hC hW hsum
    omega
  · have loc (i : ι) (hi : i ∈ J) :
        9 * s i ≤ 22 + 8 * c i + 1 * w i + 7 * v i := by
      have hc := hR i hi
      have hv := hV i hi
      have hs0 := hs i hi
      have hs1 := hs' i hi
      have hw0 := hw i hi
      generalize hr : r i = u at hc hv hs1 hw0
      interval_cases u <;> split at hs1 <;> omega
    have hsum := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, hj, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change (∑ i ∈ J, v i) ≤ 37100 at hL
    norm_num at hC hW hsum
    omega

end Koala29.Contact


namespace Koala29.Contact
open Finset
theorem contactQuadratic5 {ι : Type*} (J : Finset ι)
    (s r c v w z : ι → ℕ) (n K x E H : ℕ)
    (hj : J.card = 262144) (hn : 1 ≤ n) (hn' : n ≤ 2)
    (hk : 132039 ≤ K) (hk' : K ≤ 132364) (hE : E ≤ 2586)
    (hR : ∀ i ∈ J, r i ≤ 2)
    (hV : ∀ i ∈ J, v i = 0 ∨ (v i = 1 ∧ r i = 1 ∧ c i = 0))
    (hs : ∀ i ∈ J, s i ≤ 6)
    (hs' : ∀ i ∈ J, s i ≤ n * r i + c i + if c i + v i = 0 then 0 else 1)
    (hw : ∀ i ∈ J, s i * r i ≤ w i + v i * r i)
    (hz : ∀ i ∈ J, r i * (r i - 1) + v i ≤ z i)
    (hC : (∑ i ∈ J, c i) + n*H ≤ (4-2*n)*K + x)
    (hW : (∑ i ∈ J, w i) ≤ 2*(5*K+x) + 5*H)
    (hZ : (∑ i ∈ J, z i) ≤ 2*K + 2*H) :
    50 * (∑ i ∈ J, s i) + 71*E ≤ 50 * (2*262144 + 3*K + 800) + 71*x := by
  interval_cases n
  · have loc (i : ι) (hi : i ∈ J) :
        9 * s i ≤ 15 + 9 * c i + 1 * w i + 2 * z i := by
      have hc := hR i hi
      have hv := hV i hi
      have hs0 := hs i hi
      have hs1 := hs' i hi
      have hw0 := hw i hi
      have hz0 := hz i hi
      generalize hr : r i = u at hc hv hs1 hw0 hz0
      interval_cases u <;> split at hs1 <;> norm_num at hw0 hz0 hs1 <;> omega
    have hsum := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, hj, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    norm_num at hC hW hsum
    omega
  · have loc (i : ι) (hi : i ∈ J) :
        13 * s i ≤ 30 + 14 * c i + 2 * w i + 5 * z i := by
      have hc := hR i hi
      have hv := hV i hi
      have hs0 := hs i hi
      have hs1 := hs' i hi
      have hw0 := hw i hi
      have hz0 := hz i hi
      generalize hr : r i = u at hc hv hs1 hw0 hz0
      interval_cases u <;> split at hs1 <;> norm_num at hw0 hz0 hs1 <;> omega
    have hsum := Finset.sum_le_sum loc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.nsmul_eq_mul, hj, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    norm_num at hC hW hsum
    omega
end Koala29.Contact

noncomputable section
namespace Koala29.Contact.Syl
open Polynomial Finset
open scoped Polynomial Classical
variable {K I : Type} [Field K] [Fintype I] {P Q R : K[X][X]}
variable {u : K[X]} {a b : I → K} {k x E n e : ℕ} {s : I → ℕ}

def smallRows (P Q : K[X][X]) (a b : I → K) (s : I → ℕ) :=
  ∀ i : I, ∀ v, Polar.t K ^ s i ∣ Polar.sample 1
      (moved (a i) (b i) P) (moved (a i) (b i) Q) v

theorem centered (hp : P.natDegree ≤ 5)
    (hR : R ≠ 0) (hdeg : R.natDegree=e)
    (hn : 0 < n) (he : n*e ≤ 4)
    (hu : u ≠ 0) (heq : Q=C u * R^n) (hrel : IsRelPrime P Q)
    (hrow : smallRows P Q a b s) (i : I)
    {r : ℕ} (hr : r ≤ e) (hord : ExactAt (moved (a i) (b i) R) r) :
    let c := rootMultiplicity (a i) u
    let v := exception c n r (s i)
    let w := rootMultiplicity (a i) (resultant R P e 5)
    s i ≤ n*r+c+(if c+v=0 then 0 else 1) ∧
    (v=0 ∨ (v=1 ∧ c=0 ∧ ¬Sharp (moved (a i) (b i) R) r)) ∧
    s i*r ≤ w+v*r := by
  subst e
  intro c v w
  have hd : R ∣ Q := by rw [heq];exact dvd_mul_of_dvd_right (dvd_pow_self R hn.ne') _
  have hne := resultant_ne_of_relPrime hR (hrel.symm.of_dvd_left hd) hp
  have hs := hrow i
  rw [heq,map_mul,map_pow,moved_cast] at hs
  obtain ⟨hu₁,hu₂⟩ := xd_exact hu (a i)
  have deg : (moved (a i) (b i) R).natDegree ≤ R.natDegree := (moved_natDegree ..).le
  obtain ⟨hlim,hcase,hdiv⟩ := exact_charge hu₁ hu₂ hord hr deg hn
      (by omega : n * R.natDegree+1 ≤ 5) (hs 0) (hs 1)
  refine ⟨hlim,hcase,?_⟩
  rw [moved_resultant _ _ hp,xd_taylor] at hdiv
  have hw : r*(s i-v) ≤ w := (le_rootMultiplicity_iff hne).mpr hdiv
  rw [mul_comm,Nat.sub_mul] at hw
  exact Nat.sub_le_iff_le_add.mp hw

theorem sum_linear (hI : Fintype.card I = 262144) (ha : Function.Injective a)
    (hk : 132039 ≤ k) (hk' : k ≤ 132364) (hE : E ≤ 2586)
    (hp : P.natDegree ≤ 5) (wp : weighted P k (5*k+x))
    (hq : Q.natDegree ≤ 4) (wq : weighted Q k (4*k+x))
    (hQ : Q ≠ 0) (hrel : IsRelPrime P Q)
    (hs : ∀ i, s i ≤ 6) (hrow : smallRows P Q a b s)
    (hlin : ∀ T, Prime T → T ∣ Q → T.natDegree ≤ 1) :
    50 * (∑ i, s i) + 71*E ≤ 50 * (2*262144 + 3*k + 800) + 71*x := by
  let R := Q.primPart
  let u := Q.content
  let e := R.natDegree
  have hR : R ≠ 0 := primPart_ne_zero Q
  have heq : Q = C u * R^1 := by rw [pow_one];exact eq_C_content_mul_primPart Q
  have hu : u ≠ 0 := by intro h;rw [h,map_zero,zero_mul] at heq;exact hQ heq
  have hd : R ∣ Q := primPart_dvd Q
  have he : e ≤ 4 := (natDegree_le_of_dvd hd hQ).trans hq
  have h1e : 1*e ≤ 4 := by omega
  obtain ⟨H,hwR,hH⟩ := weighted_factor hu hR (show R.natDegree=e by rfl)
    (.inl rfl) h1e (show weighted (C u * R^1) k (4*k+x) by rw [← heq];exact wq)
  simp only [one_mul] at hH
  have hlocal (i : I) : ∃ r : ℕ, Sharp (moved (a i) (b i) R) r :=
    linear_moved _ _ (moved_full _ _ (isPrimitive_primPart Q))
      (fun T hT hi => hlin T hT (hi.trans hd))
  choose r hr using hlocal
  let c (i : I) := rootMultiplicity (a i) u
  let w (i : I) := rootMultiplicity (a i) (resultant R P e 5)
  have br (i : I) : r i ≤ e := by
    have hh := (hr i).bound
    rw [moved_natDegree] at hh
    exact hh
  have eqs (i : I) : s i ≤ r i + c i + (if c i + 0 = 0 then 0 else 1) ∧
      s i * r i ≤ w i + 0 * r i := by
    have h := centered hp hR (show R.natDegree=e by rfl) (by decide : 0 < 1) h1e hu heq
      hrel hrow i (br i) (hr i).exactAt
    have hv : exception (c i) 1 (r i) (s i) = 0 :=
      h.2.1.resolve_right (fun hn => hn.2.2 (hr i))
    exact ⟨by simpa only [hv,one_mul] using (show
        s i ≤ 1*r i + c i + (if c i + exception (c i) 1 (r i) (s i) = 0 then 0 else 1)
        from h.1),by rw [← hv];exact h.2.2⟩
  refine contactDual5 univ s r c (fun _ => 0) w e k x E H
    (by simpa using hI) he hk hk' hE (fun i _ => br i)
    (fun _ _ => .inl rfl) (fun i _ => hs i) (fun i _ => (eqs i).1)
    (fun i _ => (eqs i).2) ?_ ?_ (by simp)
  · exact le_trans (Nat.add_le_add_right (sum_multiplicities ha u) H) hH
  exact le_trans (sum_multiplicities ha _) (degree_resultant hwR wp)

theorem sum_quad (hI : Fintype.card I = 262144) (ha : Function.Injective a)
    (hk : 132039 ≤ k) (hk' : k ≤ 132364) (hE : E ≤ 2586)
    (hp : P.natDegree ≤ 5) (wp : weighted P k (5*k+x))
    (wq : weighted Q k (4*k+x)) (hQ : Q ≠ 0) (hrel : IsRelPrime P Q)
    (hs : ∀ i, s i ≤ 6) (hrow : smallRows P Q a b s)
    (ht : (2:K) ≠ 0) (heq : Q=C u * R^n)
    (hR : Prime R) (hr₂ : R.natDegree=2) (hn : n=1 ∨ n=2) :
    50 * (∑ i, s i) + 71*E ≤ 50 * (2*262144 + 3*k + 800) + 71*x := by
  have hu : u ≠ 0 := by intro h;rw [h,map_zero,zero_mul] at heq;exact hQ heq
  have he : n*2 ≤ 4 := by omega
  obtain ⟨H,hwR,hH⟩ := weighted_factor hu hR.ne_zero hr₂
    (by omega : n=1 ∨ (n=2 ∧ 2=2)) he (show weighted (C u * R^n) k (4*k+x) by rw [← heq];exact wq)
  rw [mul_comm n 2] at hH
  have hprim := hR.irreducible.isPrimitive (by omega)
  have hlocal (i : I) := exact_quad (moved_full (a i) (b i) hprim)
    (by rw [moved_natDegree,hr₂])
  choose r br hh hcase using hlocal
  let c (i : I) := rootMultiplicity (a i) u
  let v (i : I) := exception (c i) n (r i) (s i)
  let w (i : I) := rootMultiplicity (a i) (resultant R P 2 5)
  let z (i : I) := rootMultiplicity (a i) (Quadratic.disc R)
  have hmain (i : I) := centered hp hR.ne_zero hr₂ (by omega : 0 < n) he hu heq
    hrel hrow i (br i) (hh i)
  have hv (i : I) : v i=0 ∨ (v i=1 ∧ r i=1 ∧ c i=0 ∧
      ((moved (a i) (b i) R).coeff 1).coeff 0=0) := by
    rcases (hmain i).2.1 with h|⟨h,h₀,ha⟩
    · exact .inl h
    have hb := (hcase i).resolve_left ha
    exact .inr ⟨h,hb.1,h₀,hb.2⟩
  have hd (i : I) : r i*(r i-1)+v i ≤ z i := by
    have hv' := hv i
    have hdiv := Quadratic.disc_dvd (br i) (by omega : v i ≤ 1)
      (R:=moved (a i) (b i) R) (fun ht => by
        rcases hv' with h|⟨_,h,_,hs⟩
        · omega
        exact ⟨h,hs⟩) (hh i).low
    have hdeg : (R.map (taylorAlgHom (a i)).toRingHom).natDegree ≤ 2 :=
      natDegree_map_le.trans hr₂.le
    rw [moved_def,Quadratic.disc_taylor hdeg,Quadratic.disc_map,xd_taylor] at hdiv
    exact (le_rootMultiplicity_iff (Quadratic.disc_ne ht hR hr₂)).mpr hdiv
  refine contactQuadratic5 univ s r c v w z n k x E H
    (by simpa using hI) (by omega) (by omega) hk hk' hE (fun i _ => br i)
    (fun i _ => by have := hv i;omega) (fun i _ => hs i)
    (fun i _ => (hmain i).1) (fun i _ => (hmain i).2.2) (fun i _ => hd i) ?_ ?_ ?_
  · exact le_trans (Nat.add_le_add_right (sum_multiplicities ha u) _) hH
  · exact le_trans (sum_multiplicities ha _) (degree_resultant hwR wp)
  exact le_trans (sum_multiplicities ha _) (Quadratic.disc_degree hwR)

end Koala29.Contact.Syl
end

noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Polynomial Classical
variable {K I J R : Type} [Field K] [Fintype I] [Fintype J] [Fintype R]
variable [Infinite K] [NeZero (2:K)] {F : Global K} {h x : ℕ}

theorem Sites.quintic (z : Sites K I J R h) (hl : 968 ≤ h) (hu : h ≤ 1293)
    (hF : Prime F) (hz : MvPolynomial.degreeOf 2 F=1) (hq : F.support.sup jet=5)
    (hx : altitude (131071+h) F = 5*(131071+h)-1+x)
    (hc : Rational.SmallFactors (Rational.bi K (layer 1 F))) :
    ∀ s : I → ℕ, z.atOrder F 6 s →
      50*(∑ i, s i)+71*z.faults F ≤ 50*(2*262144+3*(131071+h)+800)+71*x := by
  intro s hs
  obtain ⟨hQ,hrel⟩ := Rational.relation hF hz
  obtain ⟨hp,wp,hd,wq⟩ := Rational.quintic_layers (by omega : 0 < 131071+h) hq hx
  let a := fun i => Rational.includeK K (z.x i)
  let b := fun i => Rational.includeK K (z.r i)
  have ha : Function.Injective a := by
    intro i j hij
    have h := (Rational.includeK K).injective hij
    have he : Sum.inl (β:=J ⊕ R) i = Sum.inl j := z.separate h
    exact Sum.inl.inj he
  have hrow : Syl.smallRows (Rational.bi K (layer 0 F)) (Rational.bi K (layer 1 F)) a b s :=
    fun i v => hs.rows hz i v
  have hs₀ : ∀ i, s i ≤ 6 := hs.upper hz hF hq
  have hk : 132039 ≤ 131071+h := by omega
  have hk' : 131071+h ≤ 132364 := by omega
  have hE : z.faults F ≤ 2586 := (z.faults_le F).trans (by omega)
  rcases hc with hc|⟨u,A,n,heq,hA,hd,hn⟩
  · have := Syl.sum_linear z.size ha hk hk' hE hp wp hd wq hQ hrel hs₀ hrow hc
    omega
  have ht : (2:Rational.Param K) ≠ 0 := by
    intro ht
    apply NeZero.ne (2:K)
    apply (Rational.includeK K).injective
    simpa only [map_ofNat,map_zero] using ht
  have := Syl.sum_quad z.size ha hk hk' hE hp wp wq hQ hrel hs₀ hrow ht heq hA hd hn
  omega

end Koala29.Contact
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Interp
open Atlas71 Atlas71.Multi Finset Koala29.Contact
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial (aeval eval degreeOf)
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}{g:Decoders}{w:K}{Δ:Finset K}
def includePoly:Polynomial L →+* Ω:=
 (algebraMap BaseField Ω).comp (algebraMap (Polynomial L) BaseField)
theorem includePoly_injective:Function.Injective includePoly:=
 (algebraMap BaseField Ω).injective.comp (IsFractionRing.injective (Polynomial L) BaseField)
def centered(w z:K):=algebraMap K L (z-w)
theorem pair_eq(g:Decoders)(w z:K):
  pair g w z= ![includePoly (Polynomial.C (centered w z)),includePoly (liftPoly (g z))]:=rfl
theorem cap_weight{j:ℕ}(hi:j≤1293):naC8 j*256≤1/50:=by
 have hq:nam6 j≤1293:=by
  unfold nam6
  split_ifs<;>omega
 have hq':(nam6 j:ℚ)≤1293:=by exact_mod_cast hq
 norm_num[naC8,p7000]
 linarith
def parametrized(n:ℕ)(g:Decoders)(w z:K):Fin 5→Ω:=
 let ι:=algebraMap (Polynomial L) BaseField
 let U:=liftPoly (g z)
 let s:=ι (Polynomial.C (algebraMap K L (z-w)))
 fun i=>algebraMap BaseField Ω
  (![ι U,ι U.derivative,ι (Polynomial.hasseDeriv 2 U),s,s^n] i)
theorem eval_transfer_aux(n:ℕ)(g:Decoders)(w z:K)(f:Global L):
  aeval (parametrized n g w z) (transfer includePoly f) =
   includePoly (sample (liftPoly (g z)) (centered w z) (centered w z^n) f):=by
 rw[MvPolynomial.aeval_eq_eval,←transfer_eval _ _ _ _ (parametrized n g w z 2)]
 have h:parametrized n g w z =
   ![includePoly (liftPoly (g z)),includePoly (liftPoly (g z)).derivative,
   parametrized n g w z 2,includePoly (Polynomial.C (centered w z)),
   includePoly (Polynomial.C (centered w z^n))]:=by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  let c:=Polynomial.C (centered w z)
  have hc:=map_pow (algebraMap BaseField Ω) (algebraMap (Polynomial L) BaseField c) n
  have hd:=map_pow includePoly c n
  have he:=congrArg includePoly (map_pow (Polynomial.C (R:=L)) (centered w z) n)
  exact hc.trans (hd.symm.trans he.symm)
 exact congrArg (fun x=>eval x (transfer includePoly f)) h
theorem eval_transfer(g:Decoders)(w z:K)(f:Global L):
  aeval (point g w z) (transfer includePoly f) =
   includePoly (sample (liftPoly (g z)) (centered w z) (centered w z^p7000) f):=
 eval_transfer_aux p7000 g w z f
theorem descend(law:PlaneLaw P F d)(hy:planeY F=1)
  (on₀:On g w P Δ){H:MvPolynomial (Fin 5) BaseField}{u:Ω}
  (hu:u≠0)(he:MvPolynomial.map (algebraMap BaseField Ω) H=MvPolynomial.C u*F):
  ∃f:Global L,Prime f∧(∃c:Ω,c≠0∧transfer includePoly f=MvPolynomial.C c*F) ∧
   degreeOf 2 f=1∧degreeOf 3 f=planeA F ∧
   degreeOf 4 f=planeB F∧f.support.sup Koala29.Contact.jet=planeX F ∧
   ∀z∈Δ,sample (liftPoly (g z)) (centered w z) (centered w z^p7000) f=0:=by
 obtain⟨f,hf,hdiv,hprop,hz,ha,hb,hq⟩:=
  primitive (K:=L) (algebraMap BaseField Ω) hu he law.prime law.free
 refine⟨f,hf,hprop,hz.trans hy,ha,hb,hq.trans ?_,?_⟩
 · refine Finset.sup_congr rfl ?_
   intro i hi
   have h₂:=Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans law.free.le)
   change i 0+i 1=i 0+i 1+i 2
   rw[h₂,add_zero]
 intro z hz
 apply includePoly_injective
 rw[map_zero,←eval_transfer]
 obtain⟨D,hD⟩:=hdiv
 change transfer includePoly f=F*D at hD
 rw[hD,map_mul,on₀ z hz F law.mem,zero_mul]
theorem quote_from_chord{r:I→K}{Γ:Finset K}
  {B V:Polynomial K}{G₀:Decoders}{a j:ℕ}
  (h:Chord r g Γ B V G₀ a w)
  (hits:∀z∈Γ,178286≤(marks r (g z)).card)
  (hsize:B.natDegree≤a+j)(hlower:a+924≤B.natDegree∧1108≤B.natDegree+a)(hup:j≤B.natDegree+a)(lo:970≤j)(hi:j≤1293)(hs:Δ⊆Γ):
  Quote Δ (fun z=> ![includePoly (Polynomial.C (centered w z)),
   includePoly (liftPoly (g z))]) (naC8 j):=by
 intro f hf hw hv
 refine neo7 (h:=j) h hits (by omega) (by omega) (by omega) hs hf hw ?_
 intro z hz
 rw[MvPolynomial.aeval_eq_eval,pair_eq]
 exact hv z hz
end Iris71.Geo.Radial.Interp
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Interp
open Atlas71 Atlas71.Multi Finset Koala29.Contact
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open K1_14_1 (PoleData nodeL MarkResidues)
open scoped Classical
variable{h:ℕ}{r:K1.I→K}{g:Decoders}{t:Finset K}{w:K}
def poleSide(D:PoleData h)(hh:h<K1.p)(i:Fin 2):
  Side L (RootsOf (D.block i)) h:=
 Side.fromRoots (D.block i) (D.constant i) (D.slope i) (D.offset i)
  (IsAlgClosed.splits _) (D.degree i) (D.determinant i)
  (fun n hn he hz=>(not_le_of_gt (he.trans_lt hh))
   (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff L K1.p n).mp hz)))
def poleSites(D:PoleData h)(hh:h<K1.p)
  (hn:∀j i,(D.block j).eval (nodeL i)≠0)(r:K1.I→K):
  Sites L K1.I (RootsOf (D.block 0)) (RootsOf (D.block 1)) h:=
 Sites.fromSides nodeL (fun i=>algebraMap K L (r i)) (poleSide D hh 0) (poleSide D hh 1)
  (Fintype.card_fin _) ((algebraMap K L).injective.comp K1.node.injective)
  Subtype.val_injective Subtype.val_injective D.coprime (hn 0) (hn 1)
theorem poleSites_marked(D:PoleData h)(hh:h<K1.p)
  (hn:∀j i,(D.block j).eval (nodeL i)≠0)
  {T:ℕ}{z:K}(hr:MarkResidues D (z-w) (g z))
  (hc:T≤(marks r (g z)).card):
  (poleSites D hh hn r).marked T (centered w z) ((centered w z)^2130706433) (liftPoly (g z)):=by
 refine⟨⟨marks r (g z),hc,?_⟩,hr 0,hr 1⟩
 intro i hi
 change (liftPoly (g z)).eval (nodeL i)=algebraMap K L (r i)
 have h:=(Finset.mem_filter.mp hi).2
 dsimp only[liftPoly,nodeL]
 rw[Polynomial.eval_map_apply,h]
theorem sites_available{B V:Polynomial K}{F:Decoders}{a T:ℕ}
  (ch:Chord r g t B V F a w)(agree:∀z∈t,T≤(marks r (g z)).card)
  (hh:h<K1.p)(lo:h≤B.natDegree)(hi:B.natDegree≤a+h):
  ∃(D:PoleData h) (hn:∀j i,(D.block j).eval (nodeL i)≠0),
   (∀z∈t,(liftPoly (g z)).natDegree≤131071+h) ∧
   ∀z∈t,(poleSites D hh hn r).marked T (centered w z) ((centered w z)^2130706433)
    (liftPoly (g z)):=by
 obtain⟨D,_,hn,hr,_⟩:=Atlas71.Lift.Mixed7112.lift_charts ch lo
 refine⟨D,hn,?_,fun z hz=>poleSites_marked D hh hn (hr z hz) (agree z hz)⟩
 intro z hz
 rw[liftPoly,Polynomial.natDegree_map]
 have:=ch.degree z hz
 omega
end Iris71.Geo.Radial.Interp
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
section
open Finset
namespace SecantCost
open Finset
def quad(a b n:ℕ):=
 n*(6*a*(a+1)+3*b*(2*a+1)*(n-1)+b*b*(n-1)*(2*n-1))
theorem quad_eq(a b n:ℕ):
  quad a b n=6*∑k∈range n,(a+b*k)*(a+b*k+1):=by
 induction n with
 | zero=>simp[quad,mul_assoc]
 | succ n ih=>
  rw[sum_range_succ,mul_add,←ih]
  cases n with
  | zero=>simp[quad,mul_assoc]
  | succ n=>
   unfold quad
   rw[show n+1+1-1=n+1 by omega,show n+1-1=n by omega,
    show 2*(n+1)-1=2*n+1 by omega,show 2*(n+1+1)-1=2*(n+1)+1 by omega]
   ring
theorem sum_min(k v:ℕ):
  2*(∑j∈range k,min (j+1) v)+(k-v)*((k-v)+1)=k*(k+1):=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[sum_range_succ,mul_add]
  by_cases hv:k<v
  · rw[min_eq_left (by omega:k+1≤v),show k+1-v=0 by omega]
    rw[show k-v=0 by omega] at ih
    nlinarith
  · rw[min_eq_right (by omega:v≤k+1),show k+1-v=k-v+1 by omega]
    have hm:k-v+v=k:=by omega
    nlinarith
def unit(d w j k:ℕ):ℕ:=
 if j≤k∧w-2*k+4≤d-k then min (4*j) (d-k+4*(w-2*k)+1) else 0
theorem one(d w L k:ℕ)(hl:k≤L)(hd:k≤d)(hw:2*k≤w)
  (ha:w+4-d≤k):
  4*(k*(k+1))≤2*(∑j∈range L,unit d w (j+1) k) +
   4*((4*k-(d+4*w+1)/4)*((4*k-(d+4*w+1)/4)+1)):=by
 let v:=(d+4*w+1)/4-3*k
 have h:4*(∑j∈range k,min (j+1) v)≤ ∑j∈range L,unit d w (j+1) k:=by
  rw[mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset (range_mono hl))
  apply sum_le_sum
  intro j hj
  rw[mem_range] at hj
  unfold unit v
  rw[if_pos (by omega)]
  omega
 have hv:k-v≤4*k-(d+4*w+1)/4:=by unfold v;omega
 have hp:=Nat.mul_le_mul hv (Nat.add_le_add_right hv 1)
 have hs:=sum_min k v
 omega
def lower(d w:ℕ):ℕ:=
 let a:=w+4-d
 let T:=(d+4*w+1)/4
 let b:=max a (T/4+1)
 let U:=min d (w/2)+1
 quad a 1 (U-a)-quad (4*b-T) 4 (U-b)
theorem lower_le(d w L:ℕ)(hl:min d (w/2)≤L):
  lower d w≤3*(∑k∈range (min d (w/2)+1), ∑j∈range L,unit d w (j+1) k):=by
 let a:=w+4-d
 let T:=(d+4*w+1)/4
 let b:=max a (T/4+1)
 let U:=min d (w/2)+1
 let g (k:ℕ):= ∑j∈range L,unit d w (j+1) k
 have hq:quad a 1 (U-a)=6*(∑k∈Ico a U,k*(k+1)):=by
  simp[quad_eq,sum_Ico_eq_sum_range]
 have hb:quad (4*b-T) 4 (U-b)=6*(∑k∈Ico a U,(4*k-T)*((4*k-T)+1)):=by
  have he: ∑k∈Ico b U,(4*k-T)*((4*k-T)+1) =
    ∑k∈Ico a U,(4*k-T)*((4*k-T)+1):=by
   apply sum_subset
   · intro k hk
     simp only[mem_Ico] at *
     unfold b at *
     omega
   · intro k hk hn
     have h:4*k-T=0:=by
      simp only[mem_Ico] at hk hn
      unfold b at hn
      omega
     rw[h,zero_mul]
  rw[←he,quad_eq,sum_Ico_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro k _
  rw[show 4*(b+k)-T=4*b-T+4*k by unfold b;omega]
 have hSum:4*(∑k∈Ico a U,k*(k+1))≤2*(∑k∈Ico a U,g k)
   + 4*(∑k∈Ico a U,(4*k-T)*((4*k-T)+1)):=by
  rw[mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro k hk
  rw[mem_Ico] at hk
  unfold U at hk
  exact one d w L k (by omega) (by omega) (by omega) hk.1
 have ht: ∑k∈Ico a U,g k≤ ∑k∈range U,g k:=by
  apply sum_le_sum_of_subset
  exact fun i hi=>mem_range.mpr (mem_Ico.mp hi).2
 change quad a 1 (U-a)-quad (4*b-T) 4 (U-b)≤3*(∑k∈range U,g k)
 rw[hq,hb]
 omega
theorem lower_discount(q:Tray)(i:ℕ):
  lower (q.depth i) (q.room i)*(q.A-q.a*i)*(q.B-q.b*i) ≤
   3*(∑j∈range (limit q 0),discount q i (j+1)):=by
 have hL:min (q.depth i) (q.room i/2)≤limit q 0:=by
  unfold limit Tray.depth Tray.room
  omega
 have h:=lower_le (q.depth i) (q.room i) (limit q 0) hL
 have he (j k:ℕ):cutWeight q i j k =
   unit (q.depth i) (q.room i) j k*(q.A-q.a*i)*(q.B-q.b*i):=by
  unfold cutWeight unit
  split<;>simp
 simp_rw [discount,he,←Finset.sum_mul]
 rw[Finset.sum_comm,←mul_assoc,←mul_assoc]
 exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
end SecantCost
namespace SecantCost
def tally(D W A B a b n:ℕ):ℕ:=
 blocks (fun i=>lower (D-5*i) (W-i)*(A-a*i)*(B-b*i)) n
theorem tally_le{D W A B a b ahi bhi n:ℕ}(ha:a≤ahi)(hb:b≤bhi)(hb₀:0<b):
  tally D W A B ahi bhi n ≤
   3*saving ⟨5,1,a,b,A,B,D,W⟩ (min n ((B-1)/b+1)):=by
 let f (i:ℕ):=lower (D-5*i) (W-i)*(A-ahi*i)*(B-bhi*i)
 have he: ∑i∈range (min n ((B-1)/b+1)),f i= ∑i∈range n,f i:=by
  apply sum_subset (range_mono (min_le_left _ _))
  intro i hi hno
  simp only[mem_range] at hi hno
  have hlt:B-1< i*b:=(Nat.div_lt_iff_lt_mul hb₀).mp (by omega)
  have:=Nat.mul_le_mul_right i hb
  rw[mul_comm i b] at hlt
  simp only[f,show B-bhi*i=0 by omega,mul_zero]
 rw[tally,blocks_eq,←he,saving,mul_sum]
 apply sum_le_sum
 intro i _
 refine le_trans ?_ (lower_discount ⟨5,1,a,b,A,B,D,W⟩ i)
 simp only[f,Tray.depth,Tray.room,one_mul]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _
   (Nat.sub_le_sub_left (Nat.mul_le_mul_right i ha) A))
   (Nat.sub_le_sub_left (Nat.mul_le_mul_right i hb) B)
end SecantCost
end
section
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{i j k τ t c cut p M m n R₀ d e:ℕ}{μ:ℚ}{q:Tray}
set_option maxHeartbeats 1350000
set_option maxRecDepth 17000
theorem Table.wide{τ₀:ℕ}{b:ℕ→ℕ→ℚ}(tab:Table q i τ₀ 1 cut p7000 M R₀ μ b)(hlarge:q.capW<τ₀)
  (hc:0<c)(hu:0<τ)(hw:q.capW<p7000)(t:ℕ):
  WidePricing q i τ t c cut p7000 M R₀ μ b:=by
 refine⟨tab.nonneg,?_⟩
 intro n hn
 let k:=min (limit q i) ((n-start i τ t cut)/c)
 let m:=fun j=>(n-(start i τ t cut+c*j))/τ
 have hk:k≤limit q i:=min_le_left _ _
 have hh (j:ℕ) (hj:j≤k):=pricing_time (q:=q) hc hu hn hj
 have hp (j:ℕ) (hj:j≤k):=tab.price j (limit q i) (m j)
  (hj.trans hk) le_rfl (by
   have hlim:limit q i≤q.capW:=by unfold limit Tray.room;omega
   rw[one_mul,Nat.mul_succ]
   omega)
 have hprice (j:ℕ) (hj:j≤k):=(hp j hj).2
 unfold PriceAt at hprice
 choose! u s hs using hprice
 have hkd:k≤q.depth i:=hk.trans (min_le_left _ _)
 have hkw:2*k≤q.room i:=by unfold limit at hk;omega
 let row:WideRow q i τ t c (n+1) p7000 M μ:=
  ⟨k,fun j=>cut+m j+1,u,s,hkd,hkw,fun j hj=>factorial_ne
   (by unfold Tray.room at hkw;omega),fun j hj=>(hh j hj).2.2.2,
   fun j hj=>(hp j hj).1,fun _ _=>Nat.succ_pos _,fun j hj=>(hs j hj).1,
   fun j hj=>(hs j hj).2.1,fun j hj=>(hs j hj).2.2.1,fun j hj=>(hs j hj).2.2.2.1⟩
 refine⟨row,rfl,?_⟩
 unfold WideRow.pay wideCharge residual
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
  (fun j hj _=>course_nn (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
 apply sum_le_sum
 intro j hj
 have hj':j≤k:=Nat.le_of_lt_succ (mem_range.mp hj)
 refine(hs j hj').2.2.2.2.trans ?_
 have hn':=tab.nonneg j (hj'.trans hk)
 split
 next h=>exact course_le hn' h (hh j hj').1 (hh j hj').2.1
 exact course_nn hn' _ _ _
end
end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
section
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ:Finset K}
variable{d A B τ t c d₀ w₀ cut R₀ I₀ M:ℕ}{μ:ℚ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
def Orthogonal(F:R)(H:Raw):Prop:=
 ∃G:Root F, ∃law:Law F (jetH H) (topH H) (botH H) G,
  letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
  ∃L T den num:MvPolynomial (Fin 3) Ω,Data F H G (planeA F) (planeB F) L T den num ∧
   3≤degreeOf 0 den
def Orthogonal4(F:R)(H:Raw):Prop:=
 ∃G:Root F, ∃law:Law F (jetH H) (topH H) (botH H) G,
  letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
  ∃L T den num:MvPolynomial (Fin 3) Ω,Data F H G (planeA F) (planeB F) L T den num ∧
   4≤degreeOf 0 den
/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem bound(hor:Orthogonal4 F H)(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Γ,WOrd (jetWeights τ t c) (point g s z) v (n+1))
  (hend:bin (tray F A B d₀ w₀) I₀ 0= ⊥)(b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,WidePricing (tray F A B d₀ w₀) i τ t c cut p7000 M R₀ μ (b i))(H₀:ℕ)
  (hsurplus:bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b-(c:ℚ)*saving (tray F A B d₀ w₀) I₀ < ∑n∈range H₀,(finrank Ω (U n):ℚ)):
  Γ.card<M+2900*p7000*planeB F:=by
 obtain⟨G,law,Hg⟩:=hor
 letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
 let ok (z:K):=Smooth F (jetH H) (botH H) (point g s z)
 let good:=Γ.filter ok
 let bad:=Γ.filter fun z=> ¬ok z
 have hbad':=nonsmooth_price hprice hμ hr (show bad⊆Γ from filter_subset _ _) l graph
  law light (fun z hz=>on₀ z (mem_filter.mp hz).1) (fun z hz=>(mem_filter.mp hz).2) hx hy ha ha' hb
 have hbad:bad.card≤2900*p7000*planeB F:=by exact_mod_cast hbad'
 have hcount:good.card+bad.card=Γ.card:=card_filter_add_card_filter_not ok
 by_contra! hh
 obtain⟨Δ,hsub,hcard⟩:=exists_subset_card_eq (show M≤good.card by omega)
 have hΓ:Δ⊆Γ:=hsub.trans (filter_subset _ _)
 have hok (z:K) (hz:z∈Δ):Smooth F (jetH H) (botH H) (point g s z):=
  (mem_filter.mp (hsub hz)).2
 apply hsurplus.not_ge
 obtain⟨L,T,den,num,gdata,hden⟩:=Hg
 exact total_orthogonal (Z₅:=point g s) (Y₂:=pair g s) (p:=p7000) law l gdata hx hy hden
  (fun z hz=>(hok z hz).1) (fun z hz=>(hok z hz).2) hc₀ ht hc (fun z _=>seeds_eq g s z)
  (fun z _=>rfl) (pair_injective g s).injOn (restrict_price hprice hΓ) hμ U hU
  (fun n v hv z hz=>hon n v hv z (hΓ hz)) hend b (by rw[hcard];exact hpay) H₀
end
section
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset(hor:Orthogonal4 F H)(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178286≤(marks r (g z)).card)
  (he:(a+924≤B₀.natDegree∧1108≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<5*I₀∨w₀<I₀∨A≤planeA F*I₀∨B≤planeB F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,WidePricing (tray F A B d₀ w₀) i τ (2*h) c cut p7000 M R₀ μ (b i))
  (hsurplus:36*(bill (tray F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b-(c:ℚ)*saving (tray F A B d₀ w₀) I₀) <
   (income S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+2900*p7000*planeB F:=by
 obtain⟨nh,U,u⟩:=obtain_mixed (A-1) (B-1) ch agree he hlift fit ht
 have hh:=fit.low
 refine bound hor l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
  (bundle g s U₀ A B d₀ w₀ τ (2*h) c) (fun _=>bundle_box F hA hB)
  (fun _ _ hv _ hz=>bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply bin_empty
   simpa only[tray,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end
end Iris71.Geo.Radial.Quintic.Wide
end
namespace Iris71.Geo.Radial.Quintic.Wide
variable{q:Tray}{τ t c cut p I₀ R₀:ℕ}
lemma surplus{R:ℤ}{b:ℕ→ℕ→ℕ→ℕ}
  (h:36*(spending q τ t c cut p I₀ R₀ b:ℤ) <
   6*1024^2*R+36*6*1024^2*c*saving q I₀):
  36*(bill q τ t c cut I₀ R₀ (fun i j m=>quoteUnits p (b i j m)) -
   (c:ℚ)*saving q I₀)<(R:ℚ):=by
 have hh:36*(spending q τ t c cut p I₀ R₀ b:ℚ) <
   6*1024^2*(R:ℚ)+36*6*1024^2*c*saving q I₀:=by exact_mod_cast h
 rw[spending_eq] at hh
 linarith only[hh]
end Iris71.Geo.Radial.Quintic.Wide
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
variable{τ₀ c₀ lo hi top fee:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
structure Receipt(q:Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.capW<p7000
 budget:q.A+q.a*(q.capW+q.capW/2)≤p7000
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 endBox:q.capD<5*I₀∨q.capW<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 motion:0<c
 ceiling:τ*c₀≤τ₀*c
 cost:p7000*M+2900*p7000*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p7000 M top i j m
  (if m<R₀ then b i j m else 0)
 surplus:36*(spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
  6*1024^2*income S q.capD q.capW J (q.A-1) (q.B-1) h+36*6*1024^2*c*saving q I₀
 fringe:c₀=1∧q.capW<τ₀
theorem subset_of_receipt(hor:Orthogonal4 F H)(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178286≤(marks r (g z)).card)
  (he:(a+924≤B₀.natDegree∧1108≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate p7000 top)
  (rc:Receipt (tray F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.motion
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine count_subset hor l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.endBox (fun i j m=>quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
 intro i hi'
 have w:=rc.fringe
 have tab:=of_cells (τ:=τ₀) (c:=1) rc.low rc.high rc.tag rc.budget (rc.active i hi')
   rc.steps (by decide) (by rw[w.1]) hμ hprice' (b i) (rc.cover i hi')
 exact tab.wide w.2 hc hτ rc.char (2*h)
end Iris71.Geo.Radial.Quintic.Wide
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped Classical
variable{a:Page}{q:Tray}{i j k u v I₀:ℕ}
open Atlas71.Physical.Mixed Atlas71.Physical ProximityPrize.Benchmark
variable{h J S τ c fee:ℕ}
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
theorem Audit.wideReceipt(ok:a.Audit 0 a.stop v)(hv:v<reject)(fit:a.Within q τ c I₀ fee)
  (hwide:a.c=1∧a.W<a.τ)
  (hs:36*(a.totalSix q τ (2*h) c I₀ v:ℤ) <
   6*1024^2*Atlas71.Physical.Mixed.income S q.capD q.capW J (q.A-1) (q.B-1) h+36*6*1024^2*c*saving q I₀):
  ∃b,Wide.Receipt q τ (2*h) c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.afford hv fit.matchesTray fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
  fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_,hwide.1,?_⟩
 swap
 · rw[fit.matchesTray.room];exact hwide.2
 have hh:spending q τ (2*h) c a.cut p7000 I₀ a.length b≤a.totalSix q τ (2*h) c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end Iris71.Geo.Radial.Quintic.Page
end
namespace Iris71.Geo.Radial.Quintic.Wide
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
structure Book where
 p:Page
 x:Stock
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 tailCount:ℕ
 V:ℕ
 base:ℕ
 rebate:ℕ
namespace Book
def rail(r:Book)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def panel(r:Book)(a b:ℕ):Tray:=⟨5,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47226+h-2*m
def breadth(r:Book)(h:ℕ):=3*(h-r.save)
def full(r:Book):=jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:Book):=r.tailCount*r.A*r.p.B
def margin(r:Book)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.base+3*(h-r.lo)
 6*1024^2*r.x.bank r.J r.A r.p.B h -
  36*(1024^2*(2*h*r.F+y*r.p.cut*r.full+z*r.tail-6*z*r.rebate)+6*y*p7000*r.V)
def Ready(r:Book):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<p7000∧r.A+r.ah*(r.p.W+r.p.W/2)≤p7000 ∧
 (r.p.D<5*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.base=3*(r.lo-r.save)∧r.p.τ=47226+r.lo-2*r.simple ∧
 0<r.base∧r.base≤3*r.p.τ∧2*r.lo≤r.base ∧
 p7000*r.p.M+2900*p7000*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5566∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178286+r.p.W ∧
 r.V<Page.reject∧0<r.margin (max r.lo (1108:ℕ):ℕ)∧0<r.margin r.p.top∧(1108:ℕ)<r.p.top
instance (r:Book):Decidable r.Ready:=by unfold Ready;infer_instance
structure Checked(r:Book):Prop where
 stock:r.x.Verified
 audit:r.p.Audit 0 r.p.stop r.V
 drift:Quintic.drift r.p.D r.p.W r.A r.p.B 5 r.al r.p.lo r.p.stop=r.F
 tails:depthTail r.p.D r.p.W=r.tailCount
 ready:r.Ready
 wide:r.p.c=1∧r.p.W<r.p.τ
 paid:3*r.rebate≤SecantCost.tally r.p.D r.p.W r.A r.p.B r.ah r.p.hi r.p.stop
variable{r:Book}{a b h m:ℕ}
theorem interpolate(r:Book)(l t h:ℤ):
  (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t:=by
 unfold margin Stock.bank
 ring
theorem profit(ok:r.Checked)(low:r.lo≤h)(cut:(1108:ℕ)≤h)(high:h≤r.p.top):0<r.margin h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo (1108:ℕ):ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo (1108:ℕ):ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo (1108:ℕ):ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo (1108:ℕ):ℕ):ℤ))*r.margin h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)
theorem drift_le(ok:r.Checked)(ha:r.al≤a)(hb:r.p.lo≤b):
  driftSix (r.panel a b) (r.rail b)≤r.F:=by
 rw[←ok.drift,drift,blocks_eq]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold driftSix
 apply sum_le_sum
 intro i _
 simp only[boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)
theorem tail_eq(ok:r.Checked)(a b:ℕ):
  tailSix (r.panel a b)=r.tail:=by
 rw[tail,←ok.tails,depthTail,blocks_eq]
 simp only[tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]
end Book
end Iris71.Geo.Radial.Quintic.Wide
namespace Iris71.Geo.Radial.Quintic.Wide.Book
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable{r:Book}{a b h m:ℕ}
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
structure Window(r:Book) (a b h m:ℕ):Prop where
 low:r.lo≤h
 cutoff:(1108:ℕ)≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem fits(ok:r.Checked)(w:r.Window a b h m):Mixed.Fits r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase
theorem height(ok:r.Checked)(w:r.Window a b h m):
  2*h≤r.breadth h∧tangent h m≤r.p.τ+(h-r.lo)∧r.breadth h=r.base+3*(h-r.lo) ∧
  tangent h m*r.base≤r.p.τ*r.breadth h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.breadth h=r.base+3*(h-r.lo):=by unfold breadth;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.base hy,Nat.mul_le_mul_right (h-r.lo) hs]
theorem within(ok:r.Checked)(w:r.Window a b h m):
  r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,by rw[ok.wide.1];decide,
  (by omega),le_trans (Nat.mul_le_mul_left _ (show r.p.c≤r.base from by rw[ok.wide.1];omega)) hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold rail at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[panel]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold rail
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2900*p7000) hb') (p7000*r.p.M)) hfee
end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
theorem cash(ok:r.Checked)(w:r.Window a b h m):
  36*(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V:ℤ) <
   6*1024^2*Mixed.income r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h +
    36*6*1024^2*r.breadth h*saving (r.panel a b) (r.rail b):=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=profit ok w.low w.cutoff w.high
 have hs:=Stock.bank_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V:ℤ) ≤
   1024^2*(2*(h:ℤ)*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.base+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.breadth h:ℤ)=r.base+3*((h:ℤ)-r.lo):=by omega
  have h₃:=drift_le ok w.tags.1 w.tags.2.2.1
  have h₄:boxSix (r.panel a b) 0 0=r.full:=by simp[panel,boxSix,full]
  rw[Page.totalSix,h₄,tail_eq ok]
  push_cast
  rw[h₂]
  gcongr
 unfold margin at hx
 dsimp only at hx
 have hb:0<b:=lt_of_lt_of_le ok.ready.2.2.2.2.1 w.tags.2.2.1
 have hsav:3*r.rebate≤3*saving (r.panel a b) (r.rail b):=
  ok.paid.trans (SecantCost.tally_le w.tags.2.1 w.tags.2.2.2 hb)
 have hsav':(r.rebate:ℤ)≤ saving (r.panel a b) (r.rail b):=by omega
 have hsav'':=mul_le_mul_of_nonneg_left hsav' (show(0:ℤ)≤r.breadth h by omega)
 have h₂:(r.breadth h:ℤ)=r.base+3*((h:ℤ)-r.lo):=by omega
 rw[h₂] at hsav'' ⊢
 linarith only[hh,hx,hs,hsav'']
theorem produce(ok:r.Checked)(w:r.Window a b h m):
  ∃f,Receipt (r.panel a b) (tangent h m) (2*h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact ok.audit.wideReceipt hv (within ok w) ok.wide (cash ok w)
end
end Iris71.Geo.Radial.Quintic.Wide.Book
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
/-- A row of the price table, on an inclusive range of tags. -/
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem Row.single{r:Book}(ok:r.Checked):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩
variable{l t s k f A B x y:ℕ}
theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'
def Column(l t s k f g A B:ℕ):Prop:=
 Row l t s k f A B 1 16
def Lane(l t s k:ℕ)(peak:Bool):Prop:=
 Column l t s k (if peak then 730 else 785) (if peak then 980 else 1050) 1 900 ∧
 Column l t s k (if peak then 770 else 830) (if peak then 980 else 1050) 901 3000 ∧
 Column l t s k (if peak then 830 else 870) (if peak then 980 else 1050) 3001 6000 ∧
 Column l t s k (if peak then 919 else 960) (if peak then 980 else 1050) 6001 11000
theorem Column.find{g:ℕ}(c:Column l t s k f g A B){a b:ℕ}(ha:A≤a)(ha':a≤B)
  (hb:0<b)(hb':b≤16):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=(if 80<b then g else f)∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 rw[if_neg (show ¬ 80<b by omega)]
 exact c a b ha ha' hb hb'
theorem Lane.find{peak:Bool}(u:Lane l t s k peak){a b:ℕ}
  (ha:0<a)(ha':a≤11000)(hb:0<b)(hb':b≤16):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=Quintic.Catalog.charge peak a b∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold Quintic.Catalog.charge
 by_cases h:a≤900
 · simp only[if_pos h]
   exact Column.find u.1 ha h hb hb'
 simp only[if_neg h]
 by_cases j:a≤3000
 · simp only[if_pos j]
   exact Column.find u.2.1 (by omega) j hb hb'
 simp only[if_neg j]
 by_cases k':a≤6000
 · simp only[if_pos k']
   exact Column.find u.2.2.1 (by omega) k' hb hb'
 simp only[if_neg k']
 exact Column.find u.2.2.2 (by omega) ha' hb hb'
end Iris71.Geo.Radial.Quintic.Wide.Catalog
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
variable{book:Book}{m:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound(hor:Orthogonal4 F H)(ok:book.Checked)(win:book.Window (planeA F) (planeB F) h m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178286≤(marks r (g z)).card)
  (he:(a+924≤B₀.natDegree∧1108≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
  (l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hprice':μ≤rate p7000 book.p.top):
  Γ.card<book.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=Book.produce ok win
 have hf:tray F book.A book.p.B book.p.D book.p.W=book.panel (planeA F) (planeB F):=by
  simp only[tray,hx,hy,Book.panel]
 rw[←hf] at hb'
 exact subset_of_receipt hor l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end Iris71.Geo.Radial.Quintic.Wide
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h m l t j k:ℕ}{μ:ℚ}{peak:Bool}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
theorem Lane.price(hor:Orthogonal4 F H)(u:Lane l t j k peak)(cutoff:(1108:ℕ)≤h)
  (hl:l≤h)(hu:h≤t)(hm:j≤ m)(hm':m≤h)(hk:3*k+m≤h)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤16)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178286≤(marks r (g z)).card)
  (he:(a+924≤B₀.natDegree∧1108≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge peak (planeA F) (planeB F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u.find ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,cutoff,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hor hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=na1l hi
 unfold rate
 gcongr
end Iris71.Geo.Radial.Quintic.Wide.Catalog
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Iris71.Geo.Radial
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow Ruling
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace Quintic
variable{F:R}{H:Raw}{G:Root F}{a b:ℕ}
theorem rational_graph_witness[Fact (Irreducible (plane F))]
  (law:Law F (jetH H) (topH H) (botH H) G)(hf:F∣includeRaw H)(hh:Flow.Fits H 5 1 a b):
  ∃L T den num:V₃,Data F H G a b L T den num ∧
   includeRaw H=rename baseSlots L*MvPolynomial.X 1+rename baseSlots (-T) ∧
   L∣den*T^2*pderiv 0 L:=by
 obtain⟨L,T,h,hl,ht⟩:=split_linear (dims_raw hh)
 have h':Flow.Fits (pderivX H) 5 1 a b:=fun e he=>hh e (support_pderivX_subset _ he)
 obtain⟨U,W,hs,hu,hw⟩:=split_linear (dims_raw h')
 have hr:=eq_root hf h
 have hn:=numerator_eval h hs hr
 have hb:=bottom_eq h
 have hd:=law.bottom_ne
 rw[hb,residue_base] at hd
 have hm:(2:V₃)*L≠0:=by intro hz;rw[hz,map_zero] at hd;contradiction
 have hL:=right_ne_zero_of_mul hm
 have hnum:=numerator_bound hl ht hu hw
 obtain⟨den,num,g,hcop,hden,hN⟩:=
  UniqueFactorizationMonoid.exists_reduced_factors _ hm (numerator L T U W)
 have hgd:g*den≠0:=by rwa[hden]
 have hg:=left_ne_zero_of_mul hgd
 have hde:=right_ne_zero_of_mul hgd
 have hhg (x:Fin 3):degreeOf x g+degreeOf x den=degreeOf x L:=by
  rw[←degreeOf_mul_eq hg hde,hden,degreeOf_mul_eq (left_ne_zero_of_mul hm) hL,
   show(2:V₃)=C (2:Ω) by rw[map_ofNat],degreeOf_C,zero_add]
 refine⟨L,-T,den,num,?_,by rw[neg_neg];exact h,cleared_derivative L T U W g den num hden hN⟩
 refine⟨hL,hde,hcop,hr,?_,?_,hl,fun x=>by rw[degreeOf_neg];exact ht x,?_,?_⟩
 · have hbal:=law.balance.equation
   rw[hb,residue_base] at hbal
   have h₀:inject F L≠0:=inject_ne hL
   have h₁:inject F den≠0:=inject_ne hde
   have h₂:inject F g≠0:=inject_ne hg
   rw[map_div₀]
   change (inject F L^2)⁻¹*(inject F num/inject F den)=G
   apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ h₀),div_eq_iff h₁]
   apply mul_left_cancel₀ h₂
   rw[←map_mul,hN,hn,neg_mul_eq_mul_neg,←hbal,←hden,map_mul]
   ring
 · intro z hz
   have hactive:=hz.active
   rw[hb,eval_base,←hden,map_mul] at hactive
   exact right_ne_zero_of_mul hactive
 · intro x
   have:=hhg x
   have:=hl x
   omega
 intro x
 by_cases he:num=0
 · simp[he]
 have hh':=hnum x
 rw[←hN,degreeOf_mul_eq hg he] at hh'
 have:=hhg x
 omega
end Quintic
end Iris71.Geo.Radial
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow
open Koala29.Contact Koala29.Contact.Rational
section
open scoped Polynomial Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{P:Ideal R}{F:R}{H:Flow.Raw}{G:Root F}
 [Fact (Irreducible (plane F))]
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
theorem Data.classify{L T den num:V₃}{a b:ℕ}{k:Type} [Field k]{φ:Polynomial k →+* Ω}
  {f:Koala29.Contact.Global k}{w:Ω}
  (g:Data F H G a b L T den num)
  (hlin:includeRaw H=rename baseSlots L*MvPolynomial.X 1+rename baseSlots (-T))
  (hdv:L∣den*T^2*pderiv 0 L)
  (hsmall:degreeOf 0 den≤2)
  (graph:InGraph P F H)
  (hφ:Function.Injective φ)
  (hprime:Prime f)(hz:degreeOf 2 f=1)
  (hw:w≠0)(htr:transfer φ f=MvPolynomial.C w*F):
  SmallFactors (bi k (Koala29.Contact.layer 1 f)):=by
 obtain⟨u,hu,he⟩:=graph.lift.proportional graph.proportional
 exact classify_linear (coeffEmbed_inj φ hφ)
  (fun n hn hn'=>Flow.nat_ne hn (by unfold p7000;omega))
  hw hu htr he hlin (bi_transfer φ hz) (relation hprime hz)
  g.lead g.live hdv (g.lead_bound 0) hsmall
end
section
open scoped Classical
variable{P:Ideal R}{F:R}{H:Flow.Raw}{d:ℕ}
set_option maxHeartbeats 1700000
theorem factors_of_narrow{k:Type} [Field k]{φ:Polynomial k →+* Ω}
  {f:Koala29.Contact.Global k}{w:Ω}
  (hor:¬ Wide.Orthogonal F H)(l:PlaneLaw P F d)(graph:InGraph P F H)
  (hx:planeX F=5)(hy:planeY F=1)
  (hφ:Function.Injective φ)(hprime:Prime f)(hz:degreeOf 2 f=1)
  (hw:w≠0)(htr:transfer φ f=MvPolynomial.C w*F):
  SmallFactors (bi k (Koala29.Contact.layer 1 f)):=by
 obtain⟨G,law⟩:=make_law l graph (by omega)
 letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
 have h:=graph.lift.fits law.free
 rw[hx,hy] at h
 obtain⟨L,T,den,num,g,hlin,hdv⟩:=rational_graph_witness law graph.proportional h
 have hsmall:degreeOf 0 den≤2:=by
  by_contra! hbad
  exact hor ⟨G,law,L,T,den,num,g,hbad⟩
 exact g.classify hlin hdv hsmall graph hφ hprime hz hw htr
end
end Iris71.Geo.Radial.Quintic
end
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open Iris71.Geo.Radial.Interp Koala29.Contact
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h:ℕ}{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
theorem small_price(hor:¬ Orthogonal F H)(cutoff:981≤h)(hu:h≤1293)
  (hx:planeX F=5)(hy:planeY F=1)
  (ha':planeA F≤11000)(hb':planeB F≤16)(on₀:On g s P Γ)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)
  (agree:∀z∈U₀,178286≤(marks r (g z)).card)
  (he:(a+924≤B₀.natDegree∧1108≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P):
  Γ.card<730*100000000000000:=by
 obtain⟨c,hc,hprop⟩:=graph.lift.proportional graph.proportional
 obtain⟨f₀,hprime,⟨w,hw,htr⟩,hz,h₃,h₄,hq,hon⟩:=
  Interp.descend (H:=H) law hy on₀ hc hprop
 have hsmall:=factors_of_narrow hor law graph hx hy includePoly_injective hprime hz hw htr
 rw[hx] at hq
 let m:=max 970 (B₀.natDegree-a)
 have hl:968≤ m:=by unfold m;omega
 have hu':m≤1293:=by unfold m;omega
 have heq:B₀.natDegree≤a+m:=by unfold m;omega
 have hm:m<K1.p:=hu'.trans_lt (show 1293<K1.p by decide)
 obtain⟨D,hn,hg,hh⟩:=sites_available (h:=m) ch agree hm (by omega) heq
 let z:=poleSites D hm hn r
 let k:=131071+m
 have hf:=altitude_floor hz hq k (by unfold k;omega)
 let x:=altitude k f₀-(5*k-1)
 have hX:altitude (131071+m) f₀=5*(131071+m)-1+x:=(Nat.add_sub_of_le hf).symm
 letI:NeZero (2:K1_14.L):=⟨by
  intro h2
  have h2':=(CharP.cast_eq_zero_iff K1_14.L K1.p 2).mp (by simpa using h2)
  exact(show ¬ K1.p∣2 by decide) h2'⟩
 have order:=z.quintic hl hu' hprime hz hq hX hsmall
 have bound:=Q5.nnb1 z hl hu' hprime hz hq (h₃.trans_le ha') (h₄.trans_le hb')
  hX.ge order includePoly includePoly_injective Γ (fun t=>K1_14.liftPoly (g t))
  (centered s) (fun t ht=>hg t (hs ht)) hon (fun t ht=>hh t (hs ht))
  (quote_from_chord ch agree heq he.1 (by unfold m;omega) (by unfold m;omega) hu' hs) (na5J m) (cap_weight hu')
 exact lt_of_le_of_lt (Nat.le_add_right _ _) bound
end Iris71.Geo.Radial.Quintic.Wide.Catalog
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable{K I J R E τ:Type} [Field K][Infinite K][Field E][Fintype I][Fintype J][Fintype R]
variable{F:Global K}{h x:ℕ}
namespace Q5
theorem bill1{a b:ℕ}(ha:a≤11000)(hb:b≤2):
  1065353215+33*a<2130706433 ∧
  2305*(1065353215+33*a+2130706433*(12122+33*b))+256+2130706433*2900*b <
   600*100000000000000:=by omega
theorem graph_reserve_1(z:Sites K I J R h)
  (hl:968≤h)(hu:h≤1293)(hF:Prime F)
  (hz:degreeOf 2 F=1)(hq:F.support.sup jet=5)
  (ha:degreeOf 3 F≤11000)(hb:degreeOf 4 F≤2)
  (hx:5*(131071+h)-1+x≤altitude (131071+h) F)
  (hs:∀r:I→ℕ,z.atOrder F 6 r→50*(∑i,r i)+71*z.faults F≤50*(2*262144+3*(131071+h)+800)+71*x)
  (φ:Polynomial K →+* E)(hφ:Function.Injective φ)
  (Δ:Finset τ)(g:τ→ Polynomial K)(s:τ→K)
  (hg:∀t∈Δ,(g t).natDegree≤(131071+h))
  (hon:∀t∈Δ,sample (g t) (s t) (s t^2130706433) F=0)
  (hits:∀t∈Δ,z.marked 178286 (s t) (s t^2130706433) (g t))
  {w:ℚ}(hquote:Quote Δ (fun t=> ![φ (Polynomial.C (s t)),φ (g t)]) w)
  (hw:0≤w)(hmax:w*256≤1/50):
  Δ.card+2130706433*2900*degreeOf 4 F<600*100000000000000:=by
 have hh:=floorreserve hl hu
 have u:=Window.of_prime (q:=4) (A:=1065353216) (B:=12123)
  (k:=(131071+h)) (U:=(16224025+244*h)) (m:=33) hF hz hq (by omega) (by omega) (by omega)
 have hcost:=nh0z z u hl hu ha (hb.trans (by decide)) hx (hs _ (z.hasOrder u))
 obtain⟨hwide,hfee⟩:=bill1 ha hb
 have hh':(16224025+244*h)/(131071+h)+33*4=256:=by omega
 have hc:=z.price_graph (q:=4) u hF hz hq hcost (by omega) (by decide)
  (by decide) (by decide) hwide φ hφ Δ g s hg hon hits (by omega)
  hquote hw (by rw[hh'];norm_num;exact hmax)
 rw[hh'] at hc
 omega
end Q5
end Koala29.Contact
end
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open Iris71.Geo.Radial.Interp Koala29.Contact
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h:ℕ}{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
theorem unit_price(hor:¬ Orthogonal F H)(cutoff:981≤h)(hu:h≤1293)
  (hx:planeX F=5)(hy:planeY F=1)
  (ha':planeA F≤11000)(hb':planeB F≤2)(on₀:On g s P Γ)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)
  (agree:∀z∈U₀,178286≤(marks r (g z)).card)
  (he:(a+924≤B₀.natDegree∧1108≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P):
  Γ.card<600*100000000000000:=by
 obtain⟨c,hc,hprop⟩:=graph.lift.proportional graph.proportional
 obtain⟨f₀,hprime,⟨w,hw,htr⟩,hz,h₃,h₄,hq,hon⟩:=
  Interp.descend (H:=H) law hy on₀ hc hprop
 have hsmall:=factors_of_narrow hor law graph hx hy includePoly_injective hprime hz hw htr
 rw[hx] at hq
 let m:=max 970 (B₀.natDegree-a)
 have hl:968≤ m:=by unfold m;omega
 have hu':m≤1293:=by unfold m;omega
 have heq:B₀.natDegree≤a+m:=by unfold m;omega
 have hm:m<K1.p:=hu'.trans_lt (show 1293<K1.p by decide)
 obtain⟨D,hn,hg,hh⟩:=sites_available (h:=m) ch agree hm (by omega) heq
 let z:=poleSites D hm hn r
 let k:=131071+m
 have hf:=altitude_floor hz hq k (by unfold k;omega)
 let x:=altitude k f₀-(5*k-1)
 have hX:altitude (131071+m) f₀=5*(131071+m)-1+x:=(Nat.add_sub_of_le hf).symm
 letI:NeZero (2:K1_14.L):=⟨by
  intro h2
  have h2':=(CharP.cast_eq_zero_iff K1_14.L K1.p 2).mp (by simpa using h2)
  exact(show ¬ K1.p∣2 by decide) h2'⟩
 have order:=z.quintic hl hu' hprime hz hq hX hsmall
 have bound:=Q5.graph_reserve_1 z hl hu' hprime hz hq (h₃.trans_le ha') (h₄.trans_le hb')
  hX.ge order includePoly includePoly_injective Γ (fun t=>K1_14.liftPoly (g t))
  (centered s) (fun t ht=>hg t (hs ht)) hon (fun t ht=>hh t (hs ht))
  (quote_from_chord ch agree heq he.1 (by unfold m;omega) (by unfold m;omega) hu' hs) (na5J m) (cap_weight hu')
 exact lt_of_le_of_lt (Nat.le_add_right _ _) bound
end Iris71.Geo.Radial.Quintic.Wide.Catalog
end
end
end
