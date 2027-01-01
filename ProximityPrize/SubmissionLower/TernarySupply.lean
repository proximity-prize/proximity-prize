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
import ProximityPrize.SubmissionLower.QuinticVertical
import ProximityPrize.SubmissionLower.PricePages7114
import ProximityPrize.SubmissionLower.QuinticSupply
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
namespace Koala29.Vertical.Ternary
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
open Polynomial
open scoped Polynomial Classical
variable{K:Type*} [Field K]{L T den:(Polynomial K)}{d w j:ℕ}
set_option maxHeartbeats 1100000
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
  (hden:3≤den.natDegree):
  ∃I:Finset (ℕ×ℕ),I.card=min (3*j) (d+4*w+1) ∧
   (∀z∈I,z.2≤w∧z.1+z.2≤d) ∧
   LinearIndependent K (fun z:I=>Ideal.Quotient.mk (Ideal.span {den^j})
    (Polynomial.X^z.val.1*T^z.val.2*L^(w-z.val.2))):=by
 let n:=min (3*j) (d+4*w+1)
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
  rw[Nat.mul_comm j 3] at hm
  have hp:=(natDegree_lt_iff_degree_lt hne).mpr (mem_degreeLT.mp P.property)
  unfold n at hp
  omega
 haveI:FiniteDimensional K S:=Module.Finite.span_of_finite K (Set.finite_range _)
 have hr:=LinearMap.finrank_le_finrank_of_injective hinj
 rw[(degreeLTEquiv K n).finrank_eq,Module.finrank_pi_fintype] at hr
 have hn:n≤Module.finrank K S:=by simpa using hr
 obtain⟨I,hI,hsub,hind⟩:=select_indices A f hn
 exact⟨I,hI,fun z hz=>(hA z).mp (hsub hz),hind⟩
end Koala29.Vertical.Ternary
noncomputable section
namespace Koala29.Vertical.Ternary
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
  (hden:3≤degreeOf 0 den):
  ∃I:Fin (min (3*j) (d+4*w+1))→ℕ×ℕ,
   (∀i,(I i).2≤w∧(I i).1+(I i).2≤d) ∧
   ∀A B:ℕ, ∀f:Fin (min (3*j) (d+4*w+1))→Fin A→Fin B→Ω,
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
end Koala29.Vertical.Ternary
end
noncomputable section
open Finset Module
open scoped Classical
namespace JetVolume7111.Graph
open Polynomial
section Degrees
open MvPolynomial (degreeOf degreeOf_pow_le degreeOf_mul_le degreeOf_sum_le)
variable{σ k:Type} [Field k]
local notation "A" => MvPolynomial σ k
variable{D N Q:MvPolynomial σ k}{P:Polynomial (MvPolynomial σ k)}{j δ:ℕ}
private theorem degree_clear_three(x:σ){u B:ℕ}
  (hN:degreeOf x N≤degreeOf x D+u)
  (hp:∀i≤δ,P.coeff (i+j)≠0→degreeOf x (P.coeff (i+j))+(i+j)*u≤B):
  degreeOf x (clear D N δ (hasseDeriv j P))≤B-j*u+δ*degreeOf x D:=by
 refine(degreeOf_sum_le x _ _).trans (Finset.sup_le ?_)
 intro i hi
 have hi':i≤δ:=Nat.le_of_lt_succ (mem_range.mp hi)
 rw[hasseDeriv_coeff]
 by_cases h:P.coeff (i+j)=0
 · simp[h]
 have ha:degreeOf x (((i+j).choose j):A)=0:=by
  rw[←map_natCast (MvPolynomial.C:k →+* A),MvPolynomial.degreeOf_C]
 refine(degreeOf_mul_le x _ _).trans ((Nat.add_le_add
  ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
   (degreeOf_mul_le x _ _) ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left i hN))))
  (degreeOf_pow_le _ _ _)).trans ?_)
 have hm:=hp i hi' h
 rw[Nat.add_mul] at hm
 rw[ha,Nat.mul_add,Nat.sub_mul]
 have he:=Nat.mul_le_mul_right (degreeOf x D) hi'
 omega
end Degrees
section Dimension
open MvPolynomial (degreeOf)
variable{k V:Type} [Field k][AddCommGroup V][Module k V][Module.Finite k V]
local notation "A" => MvPolynomial (Fin 3) k
local notation "B" => MvPolynomial (Fin 2) k
theorem layer_three{D N:MvPolynomial (Fin 3) k}{j δ p:ℕ}
  (hD:D≠0)(hc:IsRelPrime D N)
  (P:V →ₗ[k] Polynomial A)(W:Submodule k V)
  (hp:∀z,(P z).natDegree≤j+δ)(hj:∀z, ∀i<j,jet D N i (P z)=0)
  (hW:∀z,z∈W↔ ∀i<j+1,jet D N i (P z)=0)
  (u b w r:Fin 3→ℕ)(hd:∀x,degreeOf x D≤w x)
  (hn:∀x,degreeOf x N≤degreeOf x D+u x)
  (hb:∀z x, ∀i≤δ,(P z).coeff (i+j)≠0 →
   degreeOf x ((P z).coeff (i+j))+(i+j)*u x≤b x)
  (hr:∀x,b x-j*u x+δ*degreeOf x D≤r x+j*degreeOf x D)(ha:r 1<p)
  (φ:A →ₐ[k] B)(hφ:∀f:A,f≠0→degreeOf 1 f<p →
   φ f≠0∧degreeOf 0 (φ f)≤degreeOf 1 f+p*degreeOf 2 f ∧
    degreeOf 1 (φ f)≤degreeOf 0 f)
  (Valid:B→ Prop)(hval:∀z f,clear D N δ (hasseDeriv j (P z))=D^j*f→Valid (φ f))
  {L:ℚ}(hprice:∀(U:Submodule k B)[Module.Finite k U],
    (∀f∈U,degreeOf 0 f≤r 1+p*r 2∧degreeOf 1 f≤r 0) →
    (∀f∈U,Valid f)→(finrank k U:ℚ)≤L):
  (finrank k V:ℚ)≤finrank k W+L:=by
 obtain⟨Q,hQ,hker⟩:=project hD hc P hp hj
 let ψ:=φ.toLinearMap.comp Q
 have hdeg (z:V) (x:Fin 3):degreeOf x (Q z)≤r x:=
  by
   by_cases h:Q z=0
   · simp[h]
   have hh:=(degree_clear_three x (hn x) (hb z x)).trans (hr x)
   rw[hQ,MvPolynomial.degreeOf_mul_eq (pow_ne_zero _ hD) h,
    MvPolynomial.degreeOf_pow_eq _ _ _ hD] at hh
   omega
 have hnull:LinearMap.ker ψ=W:=by
  ext z
  rw[hW,←hker]
  change φ (Q z)=0↔Q z=0
  refine⟨fun h=>by_contra fun hn'=>(hφ _ hn' ((hdeg z 1).trans_lt ha)).1 h,?_⟩
  intro h
  rw[h,map_zero]
 have hb':(finrank k (LinearMap.range ψ):ℚ)≤L:=by
  apply hprice
  · rintro _ ⟨z,rfl⟩
    change degreeOf 0 (φ (Q z))≤_∧degreeOf 1 (φ (Q z))≤_
    by_cases h:Q z=0
    · simp[h]
    obtain⟨_,he,hf⟩:=hφ _ h ((hdeg z 1).trans_lt ha)
    exact⟨he.trans (Nat.add_le_add (hdeg z 1) (Nat.mul_le_mul_left _ (hdeg z 2))),
     hf.trans (hdeg z 0)⟩
  · rintro _ ⟨z,rfl⟩
    exact hval z _ (hQ z)
 have he:=ψ.finrank_range_add_finrank_ker
 rw[hnull] at he
 rw[←he,Nat.cast_add,add_comm]
 exact add_le_add_right hb' _
end Dimension
end JetVolume7111.Graph
end
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Koala73.Geometry Module JetVolume7111.Graph
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "V₂" => MvPolynomial (Fin 2) Ω
private theorem cancel_order_three{x:Fin 2→Ω}{m j:ℕ}{f g:V₂}
  (hf:aeval x f≠0)(h:f^j*g∈thick x m):g∈thick x m:=by
 by_cases hg:g=0
 · simp[hg]
 have hn:f≠0:=fun he=>hf (by rw[he,map_zero])
 have ho:=Nat.eq_zero_of_not_pos (mt (ord_pos hn).mp hf)
 rw[thick_ord (mul_ne_zero (pow_ne_zero _ hn) hg),ord_prod (pow_ne_zero _ hn) hg,
  ord_pow hn,ho,mul_zero,zero_add] at h
 exact(thick_ord hg).mpr h
theorem joint_layer_three{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {D N:V₃}{j δ p m:ℕ}{μ u s:ℚ}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (hD:D≠0)(hc:IsRelPrime D N)
  (P:V →ₗ[Ω] Polynomial V₃)(W:Submodule Ω V)
  (hp:∀z,(P z).natDegree≤j+δ)(hj:∀z, ∀i<j,JetVolume7111.Graph.jet D N i (P z)=0)
  (hW:∀z,z∈W↔ ∀i<j+1,JetVolume7111.Graph.jet D N i (P z)=0)
  (a b w r:Fin 3→ℕ)(hd:∀x,degreeOf x D≤w x)
  (hn:∀x,degreeOf x N≤degreeOf x D+a x)
  (hb:∀z x, ∀i≤δ,(P z).coeff (i+j)≠0 →
   degreeOf x ((P z).coeff (i+j))+(i+j)*a x≤b x)
  (hr:∀x,b x-j*a x+δ*degreeOf x D≤r x+j*degreeOf x D)(ha:r 1<p)
  (he:∀t∈Δ,Z₅ t 4=Z₅ t 3^p)(hy:∀t∈Δ,Y₂ t= ![Z₅ t 3,Z₅ t 0])
  (hreg:∀t∈Δ,aeval (basePoint (Z₅ t)) D≠0)
  (hvan:∀z t,t∈Δ→JetVolume7111.Graph.clear D N δ (Polynomial.hasseDeriv j (P z))∈thick (basePoint (Z₅ t)) m)
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:PointPrice Y₂ Δ μ)
  (hm:0≤μ)(hm':0< m)(hu:0≤u)(hl:u<1)
  (hs:μ*((1-s^2)*r 0)≤u*m)
  (hcut:JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) m s (cost u) Δ.card u):
  (finrank Ω V:ℚ)≤finrank Ω W+ticket (r 0) (r 1+p*r 2) s:=by
 refine JetVolume7111.Graph.layer_three hD hc P W hp hj hW a b w r hd hn hb hr ha
  (collapse p) (fun _ hf ht=>collapse_bounds hf ht)
  (fun f=> ∀t∈Δ,f∈thick (Y₂ t) m) ?_ ?_
 · intro z f hf t ht
   have ht':=hvan z t ht
   rw[hf] at ht'
   have ho:=collapse_order (he t ht) ht'
   rw[map_mul,map_pow] at ho
   rw[hy t ht]
   apply cancel_order_three _ ho
   rw[collapse_eval (he t ht)]
   exact hreg t ht
 · intro U inst
   exact ticket_bound (d:=r 0) (e:=r 1+p*r 2) hi hprice hm hm' hu hl hs hcut U
end Iris71.Geo.Radial
end
namespace Iris71.Geo.Radial.Quintic
namespace Ternary
def range3(d w k j:ℕ):=min w (d+k)-2*j+(k-2*j)
def dims3(d w A B a b k j:ℕ):Fin 3→ℕ:=
 ![d+4*min w (d+k)+3*k-15*j,A+a*range3 d w k j,B+b*range3 d w k j]
end Ternary
def Tray.sizes3(q:Tray)(i k j:ℕ):=
 Ternary.dims3 (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b k j
namespace Ternary
private theorem tag_side{d w k j:ℕ}(hj:j≤k)(hd:k≤d)(hw:2*k≤w)
  (A a e:ℕ)(he:e≤a):
  A+a*min w (d+k)-j*(2*a)+(k-j)*e≤A+a*range3 d w k j+j*e:=by
 have h:=Nat.mul_le_mul_left (k-2*j) he
 have h':=Nat.mul_le_mul_left a (show 2*j≤ min w (d+k) by omega)
 have h'':=Nat.mul_le_mul_right e hj
 rw[show a*(2*j)=j*(2*a) by ring] at h'
 unfold range3
 rw[Nat.mul_add a,Nat.mul_sub,show a*(2*j)=j*(2*a) by ring,
  Nat.sub_mul,show a*(k-2*j)=(k-2*j)*a by ring]
 rw[Nat.sub_mul] at h
 rw[show 2*j*e=j*e+j*e by ring] at h
 omega
open MvPolynomial
private theorem size3{d w k j:ℕ}(hj:j≤k)(hd:k≤d)(hw:2*k≤w)
  (A B a b:ℕ)(den:Fin 3→ℕ)(he:3=den 0)
  (hb:∀x,den x≤divisor a b x)(x:Fin 3):
  ceiling d (min w (d+k)) A B a b x-j*increment a b x+(k-j)*den x ≤
   dims3 d w A B a b k j x+j*den x:=by
 fin_cases x
 · change d+4*min w (d+k)-j*9+(k-j)*den 0≤d+4*min w (d+k)+3*k-15*j+j*den 0
   rw[←he]
   omega
 · exact tag_side hj hd hw A a _ (hb 1)
 · exact tag_side hj hd hw B b _ (hb 2)
end Ternary
end Iris71.Geo.Radial.Quintic
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Koala73.Geometry Module JetVolume7111.Graph
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
theorem joint_slice_prefix_three{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {D N:V₃}{k K₀ p:ℕ}{μ:ℚ}{m:ℕ→ℕ}{u s:ℕ→ℚ}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (hD:D≠0)(hc:IsRelPrime D N)
  (P:V →ₗ[Ω] Polynomial V₃)(hp:∀z,(P z).natDegree≤K₀)
  (hh:k≤K₀)(hend:∀z,(∀i<k+1,JetVolume7111.Graph.jet D N i (P z)=0)→ P z=0)
  (a b w:Fin 3→ℕ)(r:ℕ→Fin 3→ℕ)
  (hd:∀x,degreeOf x D≤w x)
  (hn:∀x,degreeOf x N≤degreeOf x D+a x)
  (hb:∀z x i,(P z).coeff i≠0→degreeOf x ((P z).coeff i)+i*a x≤b x)
  (hr:∀j≤k, ∀x,b x-j*a x+(K₀-j)*degreeOf x D≤r j x+j*degreeOf x D)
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
 refine joint_layer_three (δ:=K₀-j) (p:=p) (m:=m j) (s:=s j) (u:=u j) hD hc G W ?_ hz hW a b w (r j) hd hn ?_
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
namespace Iris71.Geo.Radial.Quintic.Ternary
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
def wideCharge(d w A B a b K₀ k p:ℕ)(s:ℕ→ℚ):=
 ∑j∈Finset.range (k+1),let r:=dims3 d w A B a b K₀ j;
               ticket (r 0) (r 1+p*r 2) (s j)
theorem Data.slice_prefix{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {den num L T:V₃}{p i τ t c n k K₀ d w A B a b:ℕ}{μ:ℚ}
  {m:ℕ→ℕ}{u s:ℕ→ℚ}{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (g:Data F H G a b L T den num)(hd3:3=degreeOf 0 den)
  (law:Law F (jetH H) (topH H) (botH H) G)
  (reg:∀z∈Δ,Regular F (jetH H) (botH H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(hm:∀j≤k,t*i+c*j+τ*(m j-1)<n)
  (hcap:k≤K₀)(hd:K₀≤d)(hw:2*K₀≤w)
  (hfact:∀j≤k,(j.factorial:Ω)≠0)
  (Q:V →ₗ[Ω] R)(hq:∀v,Dims (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤K₀)
  (hon:∀v, ∃q,vertical F q=vertical F (Q v) ∧
   ∀z∈Δ,WOrd (jetWeights τ t c) (Z₅ z) (F^i*q) n)
  (ha:∀j≤k,A+a*range3 d w K₀ j<p)
  (he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:PointPrice Y₂ Δ μ)
  (hμ:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*(dims3 d w A B a b K₀ j 0))≤u j*m j)
  (hend:∀v,(∀i<k+1,JetVolume7111.Graph.jet den num i (project L T (min w (d+K₀)) (Q v))=0)→project L T (min w (d+K₀)) (Q v)=0)
  (hcut:∀j≤k,let r:=dims3 d w A B a b K₀ j;
           JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  let P:=(project L T (min w (d+K₀))).comp Q
  (finrank Ω (LinearMap.range P):ℚ)≤wideCharge d w A B a b K₀ k p s:=by
 let P:=(project L T (min w (d+K₀))).comp Q
 have hp (v):(P v).natDegree≤K₀:=(project_degree _ _ _ (Q v)).trans (hk v)
 refine joint_slice_prefix_three (p:=p) (s:=s) (u:=u) (m:=m) g.live g.cop P hp hcap hend (increment a b)
  (ceiling d (min w (d+K₀)) A B a b) (divisor a b) (dims3 d w A B a b K₀)
  g.den_bound g.num_bound ?_ ?_ ha he hy (fun z hz=>g.regular _ (reg z hz)) ?_
  hi hprice hμ hm' hu hl hs hcut
 · intro v x l
   simpa only[P,LinearMap.comp_apply,clearing,Nat.add_zero,Nat.zero_add] using
    project_bound (j:=0) (δ:=K₀) (hq v) (by simpa using hk v) g.lead_bound g.top_bound x l
 · intro j hj x
   exact size3 (hj.trans hcap) hd hw A B a b (fun y=>degreeOf y den) hd3 g.den_bound x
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
 ha:∀j≤k,q.sizes3 i (limit q i) j 1<p
 hm:∀j≤k,0< m j
 hu:∀j≤k,0≤u j
 hl:∀j≤k,u j<1
 hs:∀j≤k,μ*((1-(s j)^2)*(q.sizes3 i (limit q i) j 0))≤u j*m j
 cut:∀j≤k,let r:=q.sizes3 i (limit q i) j;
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
  min (3*j) (q.depth i-k+4*(q.room i-2*k)+1)*(q.A-q.a*i)*(q.B-q.b*i)
 else 0
def discount(q:Tray)(i j:ℕ):ℕ:=
 ∑k∈range (limit q i+1),cutWeight q i j k
def saving(q:Tray)(I₀:ℕ):ℕ:=
 ∑i∈range I₀, ∑j∈range (limit q 0),discount q i (j+1)
def Pivots(L T den:V₃):Prop:=
 3=degreeOf 0 den ∧
 ∀{d w j:ℕ},w+4≤d →
  ∃I:Fin (min (3*j) (d+4*w+1))→ℕ×ℕ,
   (∀i,(I i).2≤w∧(I i).1+(I i).2≤d) ∧
   ∀A B:ℕ, ∀f:Fin (min (3*j) (d+4*w+1))→Fin A→Fin B→Ω,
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
 · obtain⟨I,hI,hf⟩:=hp.2 (j:=j) h.2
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
section
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
section
variable{P:Ideal R}{L T den num:V₃}{A B d₀ w₀ d:ℕ}{U:System}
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
  have hlow:=hh v hv.1 (by rw[Data.project_ann g law (hE hv.1) hF];exact dvd_zero _)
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
 obtain⟨E,_,_,_,h₁,hr⟩:=Data.room g law l hp A B d₀ w₀ i (k+1) (by omega)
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
 obtain⟨E,hE,hred,hd,hsub,hr⟩:=Data.room g law l hp A B d₀ w₀ i (k+1) (by omega)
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
 refine Data.wide_bound g law l hp hU i r.k r.pay ?_
 intro S inst hs Q hq hv hdone
 have hd:=fun v=>(fringe_size (hq v)).1
 have hk:=fun v=>(fringe_size (hq v)).2
 let q:=tray F A B d₀ w₀
 have hlim:r.k≤limit q i:=le_min r.hd (by have:=r.hw;change 2*r.k≤q.room i at this;omega)
 have hcap:2*limit q i≤q.room i:=by unfold limit;omega
 have hproj:=Data.slice_prefix g hp.1 law reg tag ht hc r.ht hlim (min_le_left ..) hcap r.hx Q hd hk
  (fun v=>⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs hdone r.cut
 have hker:=Nat.cast_le (α:=ℚ) |>.mpr (g.kernel_bound law S hs Q hd hk hv)
 rw[Nat.cast_add] at hker
 exact hker.trans (add_le_add (le_refl _) hproj)
end
end
section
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
 · refine(empty_step law l hU i).trans (le_add_of_le_of_nonneg (net_early (Data.net_nonneg g law l hp A B d₀ w₀ i) h) ?_)
   exact sum_nonneg fun j hj=>
    course_nn (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
 obtain⟨r,hk',hr⟩:=pr.rows n (le_of_not_gt h)
 refine(Data.wide_step g law l hp reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
 rw[hk']
 exact net_late (Data.net_nonneg g law l hp A B d₀ w₀ i) hc₀ (le_of_not_gt h)
end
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
 refine le_trans (sum_le_sum ?_) (net_charges_sum (Data.net_nonneg g law l hp A B d₀ w₀) hpay H₀)
 intro n _
 exact Data.wide_level g law l hp reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay
end
section
theorem total_orthogonal{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {d A B τ t c p d₀ w₀ cut R₀ I₀:ℕ}{μ:ℚ}{P:Ideal R}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d){L T den num:V₃}
  (g:Data F H G (planeA F) (planeB F) L T den num)(hx:planeX F=5)(hy:planeY F=1)(hden:3=degreeOf 0 den)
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
  refine⟨hden,?_⟩
  intro d w j hd
  exact Koala29.Vertical.Ternary.lift_independent (d:=d) (w:=w) (j:=j) (den:=den) g.lead htop hcop
   (g.lead_bound 0) (g.top_bound 0) hfull hd hden.le
 exact total_pivots law l g hp reg tag hc₀ ht hc he hY hi hprice hμ U hU hon hend b hpay H₀
end
end Iris71.Geo.Radial.Quintic.Ternary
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
namespace Iris71.Geo.Radial.Quintic.Ternary
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark
open scoped Classical
variable{i j i₀ j₀ m p lo hi cut M R₀ h:ℕ}{q:Tray}{μ:ℚ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def cornerReach(q:Tray)(i j:ℕ):=range3 (q.depth i) (q.room i) (limit q i) j
def cornerJet(q:Tray)(i j:ℕ):=
 q.depth i+4*min (q.room i) (q.depth i+limit q i)+3*limit q i-15*j
theorem corner_mono(hi₀:i₀≤ i)(hj₀:j₀≤j):
  cornerReach q i j≤cornerReach q i₀ j₀∧cornerJet q i j≤cornerJet q i₀ j₀:=by
 have hw:q.room i≤q.room i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.capW
 have hd:q.depth i≤q.depth i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.capD
 have hk:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
 have hs:=min_le_min hw (Nat.add_le_add hd hk)
 unfold cornerReach range3 cornerJet
 omega
theorem corner_le(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.capW+q.capW/2)≤p)(hb:q.b*i<q.B)
  (hi₀:i₀≤ i)(hj₀:j₀≤j):
  let r:=q.sizes3 i (limit q i) j
  r 1<p∧r 0≤cornerJet q i₀ j₀∧r 1+p*r 2≤p*tagCap q.B lo hi i₀ (cornerReach q i₀ j₀):=by
 have⟨hg,hj⟩:=corner_mono (q:=q) hi₀ hj₀
 let g:=cornerReach q i j
 have hw:q.room i≤q.capW:=Nat.sub_le _ _
 have hk:limit q i≤q.capW/2:=(min_le_right _ _).trans (Nat.div_le_div_right hw)
 have hg':g≤q.capW+q.capW/2:=by
  have hc:=min_le_left (q.room i) (q.depth i+limit q i)
  unfold g cornerReach range3
  omega
 have hc:=Nat.mul_le_mul_left q.a hg'
 have ht:=tag_le hl hu hi₀ hb hg
 change q.B-q.b*i-1+q.b*g+1≤_ at ht
 have hr:q.left i+q.a*g<p:=by unfold Tray.left;omega
 change q.left i+q.a*g<p∧cornerJet q i j≤cornerJet q i₀ j₀ ∧
  q.left i+q.a*g+p*(q.right i+q.b*g)≤_
 refine⟨hr,hj,le_trans ?_ (Nat.mul_le_mul_left p ht)⟩
 rw[Nat.mul_succ]
 unfold Tray.right
 omega
def Covers(q:Tray)(lo hi cut p M h i j m v:ℕ):Prop:=
 ∃i₀ j₀ m₀ l u K:ℕ,i₀≤ i∧j₀≤j∧m₀≤ m ∧
  let d:=cornerJet q i₀ j₀
  let e:=tagCap q.B lo hi i₀ (cornerReach q i₀ j₀)
  Stamp d e (cut+m₀+1) M p h l u K∧units d e l≤v
structure Table(q:Tray) (i cut p M R₀:ℕ) (μ:ℚ) (b:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤b j m
 price:∀j m:ℕ,j≤limit q i →
  let r:=q.sizes3 i (limit q i) j
  r 1<p∧PriceAt μ (r 0) (r 1+p*r 2) (cut+m+1) M (if m<R₀ then b j m else 0)
theorem of_cells(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.capW+q.capW/2)≤p)(hb:q.b*i<q.B)
  (hm:0≤μ)(hr:μ≤rate p h)(b:ℕ→ℕ→ℕ)
  (hcell:∀j≤limit q i, ∀m,Covers q lo hi cut p M h i j m
   (if m<R₀ then b j m else 0)):
  Table q i cut p (p*M) R₀ μ (fun j m=>quoteUnits p (b j m)):=by
 refine⟨fun _ _ _ _=>by unfold quoteUnits;positivity,?_⟩
 intro j m hj
 obtain⟨i₀,j₀,m₀,l,u,K,hi₀,hj₀,hm₀,a,hv⟩:=hcell j hj m
 obtain⟨hA,hD,hE⟩:=corner_le hl hu ha ha' hb hi₀ hj₀
 refine⟨hA,?_⟩
 obtain⟨u',s',hu',hl',ha'',hc',hpay⟩:=
  a.voucher.apply (Nat.succ_le_succ (Nat.add_le_add_left hm₀ cut)) hD hE hm hr
 refine⟨u',s',hu',hl',ha'',hc',hpay.trans ?_⟩
 have h₁:=Nat.cast_le (α:=ℚ) |>.mpr hv
 have h₂:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p))
  (by norm_num:(0:ℚ)≤1024^2)
 by_cases hh:m<R₀
 · simpa[hh,quoteUnits] using h₂
 simpa[hh] using h₂
end Iris71.Geo.Radial.Quintic.Ternary
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Ternary.Page
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1650000
set_option maxRecDepth 16000
section
open Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry ProximityPrize.Benchmark
open scoped Classical
variable{a:Page}{q:Tray}{D T m l i j i₀ j₀ n δ:ℕ}
theorem divUp_mul(x y:ℕ)(hy:0<y):x≤divUp x y*y:=by
 unfold divUp
 have h:=(Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self ((x+y-1)/y))
 rw[Nat.succ_mul] at h
 omega
theorem stamp_ok(hm:0< m)(ht:a.stampTest D T m l=true):
  ∃q K:ℕ,Stamp D T m a.M p7000 a.top l q K:=by
 let q:=divUp ((10002+nai4 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 simp only[stampTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨hd,hl⟩,hq⟩,ht⟩:=ht
 refine⟨q,K,hm,hd,hl,hq,le_max_left _ _,?_,?_,?_⟩
 · have hy:0<y:=Nat.sub_pos_of_lt hq
   exact le_trans (divUp_mul _ (y^2) (by positivity)) (Nat.mul_le_mul_right _ (le_max_right _ _))
 · have hx:=divUp_mul ((10002+nai4 a.top)*1000*D*(1024^2-l^2)*10000)
    (129*2130706433*m*1024^2) (by positivity)
   change _≤q*129*2130706433*m*1024^2
   simpa only[q,mul_assoc] using hx
 · rcases ht with (h|h)|h
   · exact Or.inl (Or.inl h)
   · left
     right
     change D*T*(1024-l)*(K*1024+1127*l)+3*((T+1)*m*1000*1024^2)<a.M*m*m*1000*1024^2 at h
     linarith only[h]
   · exact Or.inr h
structure Matches(a:Page) (q:Tray):Prop where
 five:q.x=5
 linear:q.y=1
 total:q.capD=a.D
 room:q.capW=a.W
 tags:q.B=a.B
theorem Matches.max(h:a.Matches q)(i:ℕ):limit q i=a.cap i:=by
 simp only[limit,cap,Tray.depth,Tray.room,h.five,h.linear,h.total,h.room,one_mul]
def paysAt(a:Page)(q:Tray)(i j n v:ℕ):=
 Covers q a.lo a.hi a.cut p7000 a.M a.top i j n v
theorem slot_ok(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(hm:m≤n)
  (ht:a.slot i₀ j₀ m l<reject):a.paysAt q i j n (a.slot i₀ j₀ m l):=by
 have hD:cornerJet q i₀ j₀=a.jetAt i₀ j₀:=by
  simp only[cornerJet,jetAt,h.max,Tray.depth,Tray.room,h.total,h.room,h.five,h.linear,one_mul]
 have hg:cornerReach q i₀ j₀=a.widthAt i₀ j₀:=by
  simp only[cornerReach,widthAt,range3,h.max,Tray.depth,Tray.room,h.total,h.room,h.five,h.linear,one_mul]
 have hT:tagCap q.B a.lo a.hi i₀ (cornerReach q i₀ j₀)=a.tagAt i₀ j₀:=by
  rw[hg,h.tags]
  rfl
 have hv:a.stampTest (a.jetAt i₀ j₀) (a.tagAt i₀ j₀) (a.cut+m+1) l=true:=by
  change (if a.stampTest _ _ _ _ then units _ _ _ else reject)<reject at ht
  split at ht
  · assumption
  exact False.elim ((lt_irrefl reject) ht)
 obtain⟨u,K,hs⟩:=stamp_ok (Nat.succ_pos _) hv
 refine⟨i₀,j₀,m,l,u,K,hi,hj,hm,?_⟩
 dsimp only
 rw[hD,hT]
 refine⟨hs,?_⟩
 change units _ _ _≤ if a.stampTest _ _ _ _ then units _ _ _ else reject
 rw[ite_eq_left hv]
end
section
open Finset
open scoped Classical
variable{a:Page}{q:Tray}{i j i₀ j₀ m n u v:ℕ}
def length(a:Page):=144*a.step
def Paid(a:Page)(q:Tray)(i j m v:ℕ):Prop:=
 ∃b:ℕ→ℕ,(∑k∈range a.length,b k)≤v ∧
  ∀k,m≤k→a.paysAt q i j k (if k<a.length then b k else 0)
theorem paysAt.mono(h:a.paysAt q i j n u)(hu:u≤v):a.paysAt q i j n v:=by
 obtain⟨x,y,r,l,z,K,hx,hy,hr,hz,hv⟩:=h
 exact⟨x,y,r,l,z,K,hx,hy,hr,hz,hv.trans hu⟩
theorem Paid.extend(h:a.Paid q i j (m+a.step) v)(hm:m+a.step≤a.length)
  (hs:∀k,m≤k→k< m+a.step→a.paysAt q i j k u):
  a.Paid q i j m (a.step*u+v):=by
 obtain⟨b,hb,hd⟩:=h
 let r:=fun k=>if k∈Ico m (m+a.step) then u else 0
 refine⟨fun k=>r k+b k,?_,?_⟩
 · rw[sum_add_distrib]
   refine Nat.add_le_add ?_ hb
   unfold r
   rw[←sum_filter]
   have hx:(range a.length).filter (fun k=>k∈Ico m (m+a.step))=Ico m (m+a.step):=by
    ext k
    simp only[mem_filter,mem_range,mem_Ico]
    omega
   rw[hx,sum_const,Nat.card_Ico,smul_eq_mul,Nat.add_sub_cancel_left]
 intro k hk
 by_cases h:k< m+a.step
 · rw[ite_eq_left (h.trans_le hm)]
   apply(hs k hk h).mono
   dsimp only[r]
   rw[ite_eq_left (mem_Ico.mpr ⟨hk,h⟩)]
   omega
 refine(hd k (by omega)).mono ?_
 split
 · exact Nat.le_add_left _ _
 · exact le_rfl
theorem scan_ok(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(ha:0<a.step)
  (f m z prior:ℕ)(hm:m+f*a.step≤a.length)
  (ht:a.scan i₀ j₀ f m z prior<reject):
  a.Paid q i j m (a.scan i₀ j₀ f m z prior):=by
 induction f generalizing m z prior with
 | zero=>rw[scan] at ht;exact False.elim ((lt_irrefl _) ht)
 | succ f ih=>
  rw[scan] at ht ⊢
  by_cases hz:z=1
  · simp only[hz,ite_true] at ht ⊢
    refine⟨fun _=>0,by simp,?_⟩
    intro k hk
    simp only[ite_self]
    have hy:=slot_ok h hi hj hk ht
    have he:a.slot i₀ j₀ m 0=0:=by
     change a.slot i₀ j₀ m 0<reject at ht
     simp only[slot,ite_true] at ht ⊢
     split at ht
     next hx=>simp only[hx,ite_true]
     exact False.elim ((lt_irrefl _) ht)
    rwa[he] at hy
  · simp only[hz,ite_false] at ht ⊢
    rw[Nat.succ_mul] at hm
    have hs:a.slot i₀ j₀ m (z%2048)<reject:=
     lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
    refine Paid.extend (ih (m+a.step) (advance z prior) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
     (by omega) ?_
    exact fun k hk _=>slot_ok h hi hj hk hs
end
end
section
open Finset
open scoped Classical
section
variable{a:Page}{q:Tray}{i j x m v:ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
def least(a:Page)(q:Tray)(i j:ℕ):=
 sInf {v | a.Paid q i j 0 v∨reject≤v}
theorem least_paid(h:a.least q i j<reject):a.Paid q i j 0 (a.least q i j):=by
 have hne:{v | a.Paid q i j 0 v∨reject≤v}.Nonempty:=⟨reject,Or.inr le_rfl⟩
 exact(show a.Paid q i j 0 (a.least q i j)∨reject≤a.least q i j from
  Nat.sInf_mem hne).resolve_right h.not_ge
theorem least_le(h:a.Matches q)(ha:0<a.step)(hi:i≤x){y:ℕ}(hj:j≤y)(z:ℕ):
  a.least q x y≤a.scan i j 144 0 z 0:=by
 apply Nat.sInf_le
 by_cases hn:a.scan i j 144 0 z 0<reject
 · exact Or.inl (scan_ok h hi hj ha 144 0 z 0 (by unfold length;omega) hn)
 exact Or.inr (le_of_not_gt hn)
theorem take_part{n j r w u:ℕ}(f:ℕ→ℕ)(hn:n≤u)
  (h:∀y,j≤y→f y≤w):
  ∑y∈Ico j n,f y≤w*min r (u-j) + ∑y∈Ico (j+r) n,f y:=by
 by_cases hj:j≤n
 · let b:=min (j+r) n
   have hb:j≤b:=le_min (Nat.le_add_right _ _) hj
   have hc:b≤n:=min_le_right _ _
   rw[←sum_Ico_consecutive _ hb hc]
   apply Nat.add_le_add
   · calc
      _≤ ∑_∈Ico j b,w:=sum_le_sum fun _ hy=>h _ (mem_Ico.mp hy).1
      _=w*(b-j):=by rw[sum_const,Nat.card_Ico,smul_eq_mul,mul_comm]
      _≤_:=Nat.mul_le_mul_left w (by unfold b;omega)
   · by_cases ht:j+r≤n
     · simp[b,min_eq_left ht]
     simp[b,min_eq_right (le_of_not_ge ht)]
 · rw[Ico_eq_empty_of_le (by omega:n≤j),sum_empty]
   exact Nat.zero_le _
theorem cap_le(a:Page)(hi:i≤x):a.cap x≤a.cap i:=by
 unfold cap;omega
theorem row_ok(h:a.Matches q)(ha:0<a.step)(hi:i≤x)(w:List ℕ)(j:ℕ)
  (hr:a.row i j w<reject):
  (∑y∈Ico j (a.cap x+1),a.least q x y)*min a.di (a.stop-i)≤a.row i j w:=by
 induction w generalizing j with
 | nil=>
  rw[row] at hr ⊢
  split at hr
  next hh=>
   have hx:a.cap i<j:=hh
   rw[Ico_eq_empty_of_le (Nat.succ_le_of_lt ((cap_le a hi).trans_lt hx)),sum_empty,zero_mul]
   exact Nat.zero_le _
  exact False.elim ((lt_irrefl _) hr)
 | cons z zs ih=>
  rw[row] at hr ⊢
  have hh:=take_part (r:=a.dj) (a.least q x) (Nat.succ_le_succ (cap_le a hi))
   (fun y hy=>least_le h ha hi (j:=j) hy z)
  refine le_trans (Nat.mul_le_mul_right _ hh) ?_
  rw[Nat.add_mul]
  exact Nat.add_le_add (by unfold cap;apply le_of_eq;ring)
   (ih _ ((Nat.le_add_left _ _).trans_lt hr))
end
section
variable{a:Page}{q:Tray}{i j k u v:ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
def line(a:Page)(q:Tray)(i:ℕ):= ∑y∈range (a.cap i+1),a.least q i y
theorem line_ok(h:a.Matches q)(ha:0<a.step)(w:List ℕ)(i:ℕ)
  (hr:a.row i 0 w<reject):
  ∑x∈Ico i (min a.stop (i+a.di)),a.line q x≤a.row i 0 w:=by
 let n:=min a.di (a.stop-i)
 have hn: #(Ico i (min a.stop (i+a.di)))=n:=by rw[Nat.card_Ico];unfold n;omega
 by_cases h₀:n=0
 · rw[card_eq_zero.mp (hn.trans h₀),sum_empty];exact Nat.zero_le _
 apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h₀)
 rw[Finset.sum_mul]
 calc
  _≤ ∑_∈Ico i (min a.stop (i+a.di)),a.row i 0 w:=by
   apply sum_le_sum
   intro x hx
   have hh:=row_ok h ha (mem_Ico.mp hx).1 w 0 hr
   have he:Ico 0 (a.cap x+1)=range (a.cap x+1):=by ext;simp
   rw[he] at hh
   exact hh
  _=_:=by rw[sum_const,hn,smul_eq_mul,mul_comm]
theorem rows_ok(h:a.Matches q)(ha:0<a.step)(w:List (List ℕ))(i:ℕ)
  (hr:a.rows i w<reject):
  ∑x∈Ico i (min a.stop (i+a.di*w.length)),a.line q x≤a.rows i w:=by
 induction w generalizing i with
 | nil=>
  rw[List.length_nil,mul_zero,add_zero,Ico_eq_empty_of_le (min_le_right _ _),sum_empty]
  exact Nat.zero_le _
 | cons w ws ih=>
  rw[rows] at hr ⊢
  have h₁:=line_ok h ha w i ((Nat.le_add_right _ _).trans_lt hr)
  have h₂:=ih (i+a.di) ((Nat.le_add_left _ _).trans_lt hr)
  rw[List.length_cons,Nat.mul_succ,show i+(a.di*ws.length+a.di)=i+a.di+a.di*ws.length by omega]
  by_cases ht:i+a.di≤a.stop
  · rw[min_eq_right ht] at h₁
    rw[←sum_Ico_consecutive _ (Nat.le_add_right i a.di) (le_min ht (Nat.le_add_right _ _))]
    exact Nat.add_le_add h₁ h₂
  · rw[min_eq_left (by omega:a.stop≤ i+a.di+a.di*ws.length)]
    rw[min_eq_left (by omega:a.stop≤ i+a.di)] at h₁
    exact h₁.trans (Nat.le_add_right _ _)
def Audit(a:Page)(i j v:ℕ):Prop:=
 i≤j∧ ∀q,a.Matches q→ ∑x∈Ico i j,a.line q x≤v
theorem gather(w:List (List ℕ))
  (ht:a.rows i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
  a.Audit i j v:=by
 obtain⟨h,hv,ha,hij,hj,hk⟩:=ht
 refine⟨hij,fun q hq=>le_trans ?_ ((rows_ok hq ha w i (h.trans_lt hv)).trans h)⟩
 apply sum_le_sum_of_subset
 intro x hx
 simp only[mem_Ico,lt_min_iff] at hx ⊢
 omega
theorem Audit.append(h:a.Audit i j u)(h':a.Audit j k v):a.Audit i k (u+v):=by
 refine⟨h.1.trans h'.1,fun q hq=> ?_⟩
 rw[←sum_Ico_consecutive _ h.1 h'.1]
 exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)
theorem Stamped.audit(h:a.Stamped i j v):a.Audit i j v:=by
 induction h with
 | gather w ht=>exact Page.gather w ht
 | append _ _ hl hr=>exact hl.append hr
end
section
variable{a:Page}{q:Tray}{i j k u v I₀:ℕ}
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
theorem Audit.afford(h:a.Audit 0 a.stop v)(hv:v<reject)
  (hq:a.Matches q)(hi:I₀≤a.stop):
  ∃b:ℕ→ℕ→ℕ→ℕ,sumUnits q I₀ a.length b≤v ∧
   ∀i<I₀, ∀j≤limit q i, ∀m,a.paysAt q i j m (if m<a.length then b i j m else 0):=by
 have hh: ∑x∈range I₀,a.line q x≤v:=by
  refine le_trans ?_ (h.2 q hq)
  apply sum_le_sum_of_subset
  intro x hx
  exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_range.mp hx).trans_le hi⟩
 have paid (i:ℕ) (hi:i<I₀) (j:ℕ) (hj:j≤limit q i):
   a.Paid q i j 0 (a.least q i j):=by
  rw[hq.max] at hj
  have hx:a.line q i≤ ∑x∈range I₀,a.line q x:=
   single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr hi)
  have hy:a.least q i j≤a.line q i:=
   single_le_sum (f:=a.least q i) (fun _ _=>Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
  exact least_paid (hy.trans_lt (hx.trans_lt (hh.trans_lt hv)))
 unfold Paid at paid
 choose! b hb hc using paid
 refine⟨b,?_,fun i hi j hj m=>hc i hi j hj m (Nat.zero_le _)⟩
 apply le_trans _ hh
 apply sum_le_sum
 intro i hi
 unfold line
 rw[←hq.max]
 exact sum_le_sum fun j hj=>hb i (mem_range.mp hi) j (Nat.le_of_lt_succ (mem_range.mp hj))
open Atlas71.Physical.Mixed Atlas71.Physical ProximityPrize.Benchmark
variable{h J S τ c fee:ℕ}
structure Within(a:Page) (q:Tray) (τ c I₀ fee:ℕ):Prop where
 matchesTray:a.Matches q
 positive:0<q.A
 span:0<q.B
 char:q.capW<p7000
 budget:q.A+q.a*(q.capW+q.capW/2)≤p7000
 low:a.lo≤q.b
 high:q.b≤a.hi
 bound:I₀≤a.stop
 active:∀i<I₀,q.b*i<q.B
 endBox:q.capD<5*I₀∨q.capW<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<a.c
 motion:0<c
 ceiling:τ*a.c≤a.τ*c
 cost:p7000*a.M+2900*p7000*q.b≤fee*0x5af3107a4000
def totalSix(a:Page)(q:Tray)(τ t c I₀ v:ℕ):=
 1024^2*(t*driftSix q I₀+τ*a.cut*boxSix q 0 0+c*tailSix q)+6*τ*p7000*v
end
end
end Iris71.Geo.Radial.Quintic.Ternary.Page
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Ternary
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
 if j≤k∧w-2*k+4≤d-k then min (3*j) (d-k+4*(w-2*k)+1) else 0
theorem one(d w L k:ℕ)(hl:k≤L)(hd:k≤d)(hw:2*k≤w)
  (ha:w+4-d≤k):
  3*(k*(k+1))≤2*(∑j∈range L,unit d w (j+1) k) +
   3*((4*k-(d+4*w+1)/3)*((4*k-(d+4*w+1)/3)+1)):=by
 let v:=(d-k+4*(w-2*k)+1)/3
 have h:3*(∑j∈range k,min (j+1) v)≤ ∑j∈range L,unit d w (j+1) k:=by
  rw[mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset (range_mono hl))
  apply sum_le_sum
  intro j hj
  rw[mem_range] at hj
  unfold unit v
  rw[if_pos (by omega)]
  omega
 rw[show 4*k-(d+4*w+1)/3=k-v by unfold v;omega]
 have h₁:=sum_min k v
 omega
def lower(d w:ℕ):ℕ:=
 let a:=w+4-d
 let T:=(d+4*w+1)/3
 let b:=max a (T/4+1)
 let U:=min d (w/2)+1
 quad a 1 (U-a)-quad (4*b-T) 4 (U-b)
theorem lower_le(d w L:ℕ)(hl:min d (w/2)≤L):
  lower d w≤4*(∑k∈range (min d (w/2)+1), ∑j∈range L,unit d w (j+1) k):=by
 let a:=w+4-d
 let T:=(d+4*w+1)/3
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
 have hSum:3*(∑k∈Ico a U,k*(k+1))≤2*(∑k∈Ico a U,g k)
   + 3*(∑k∈Ico a U,(4*k-T)*((4*k-T)+1)):=by
  rw[mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro k hk
  rw[mem_Ico] at hk
  unfold U at hk
  exact one d w L k (by omega) (by omega) (by omega) hk.1
 have ht: ∑k∈Ico a U,g k≤ ∑k∈range U,g k:=by
  apply sum_le_sum_of_subset
  exact fun i hi=>mem_range.mpr (mem_Ico.mp hi).2
 change quad a 1 (U-a)-quad (4*b-T) 4 (U-b)≤4*(∑k∈range U,g k)
 rw[hq,hb]
 omega
theorem lower_discount(q:Tray)(i:ℕ):
  lower (q.depth i) (q.room i)*(q.A-q.a*i)*(q.B-q.b*i) ≤
   4*(∑j∈range (limit q 0),discount q i (j+1)):=by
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
section FastTally
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
private def diff (f : ℕ → ℤ) (k : ℕ) : ℤ := f (k + 1) - f k

private theorem sum_choose (m j : ℕ) : ∑ k ∈ range m, (Nat.choose k j : ℤ) = Nat.choose m (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]; ring

private theorem telescope (f : ℕ → ℤ) (k : ℕ) : f k = f 0 + ∑ t ∈ range k, diff f t := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ← add_assoc, ← ih, diff]; ring

private theorem sum_newton (d : ℕ) : ∀ (f : ℕ → ℤ) (m : ℕ),
    (∀ k, k + d < m → (diff^[d] f) k = 0) →
    ∑ k ∈ range m, f k = ∑ j ∈ range d, (diff^[j] f) 0 * (Nat.choose m (j + 1) : ℤ) := by
  induction d with
  | zero =>
    intro f m h
    simp only [range_zero, sum_empty]
    exact sum_eq_zero fun k hk => h k (by rw [mem_range] at hk; omega)
  | succ d ih =>
    intro f m h
    have hstep : ∀ k ∈ range m,
        f k = f 0 + ∑ j ∈ range d, (diff^[j + 1] f) 0 * (Nat.choose k (j + 1) : ℤ) := by
      intro k hk
      rw [mem_range] at hk
      rw [telescope f k, ih (diff f) k (fun t ht => by rw [← Function.iterate_succ_apply]; exact h t (by omega))]
      simp only [← Function.iterate_succ_apply]
    rw [sum_congr rfl hstep, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm]
    have hswap : ∑ j ∈ range d, ∑ k ∈ range m, (diff^[j + 1] f) 0 * (Nat.choose k (j + 1) : ℤ) =
        ∑ j ∈ range d, (diff^[j + 1] f) 0 * (Nat.choose m (j + 2) : ℤ) := by
      apply sum_congr rfl; intro j _
      rw [← mul_sum, sum_choose]
    rw [hswap, sum_range_succ', Function.iterate_zero_apply, Nat.choose_one_right, mul_comm (m : ℤ)]
    rw [add_comm]

private def strictZ {α : Type} (x : ℤ) (f : ℤ → α) : α :=
  Int.casesOn x (fun n => Nat.casesOn (Nat.add n 1) (f 0) (fun n => f (Int.ofNat n)))
    (fun n => Nat.casesOn (Nat.add n 1) (f (-1)) (fun n => f (Int.negSucc n)))
private theorem strictZ_eq {α : Type} (x : ℤ) (f : ℤ → α) : strictZ x f = f x := by cases x <;> rfl

private def strictN {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn (Nat.add x 1) (f 0) f
private theorem strictN_eq {α : Type} (x : ℕ) (f : ℕ → α) : strictN x f = f x := rfl

private def newton6 (f : ℕ → ℤ) (m : ℕ) : ℤ :=
  strictZ (f 0) fun v0 => strictZ (f 1) fun v1 => strictZ (f 2) fun v2 =>
  strictZ (f 3) fun v3 => strictZ (f 4) fun v4 => strictZ (f 5) fun v5 =>
  strictN (m * (m - 1) / 2) fun c2 => strictN (c2 * (m - 2) / 3) fun c3 =>
  strictN (c3 * (m - 3) / 4) fun c4 => strictN (c4 * (m - 4) / 5) fun c5 =>
  strictN (c5 * (m - 5) / 6) fun c6 =>
  v0 * m + (v1 - v0) * c2 + (v2 - 2 * v1 + v0) * c3 +
  (v3 - 3 * v2 + 3 * v1 - v0) * c4 + (v4 - 4 * v3 + 6 * v2 - 4 * v1 + v0) * c5 +
  (v5 - 5 * v4 + 10 * v3 - 10 * v2 + 5 * v1 - v0) * c6

private theorem choose_step (m k : ℕ) : Nat.choose m k * (m - k) / (k + 1) = Nat.choose m (k + 1) := by
  have h := Nat.choose_succ_right_eq m k
  rw [← h, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private theorem newton6_eq (f : ℕ → ℤ) (m : ℕ) :
    newton6 f m = ∑ j ∈ range 6, (diff^[j] f) 0 * (Nat.choose m (j + 1) : ℤ) := by
  have hc1 : Nat.choose m 1 = m := Nat.choose_one_right m
  have hc2 : m * (m - 1) / 2 = Nat.choose m 2 := by
    have := choose_step m 1; rw [hc1] at this; exact this
  have hc3 : Nat.choose m 2 * (m - 2) / 3 = Nat.choose m 3 := choose_step m 2
  have hc4 : Nat.choose m 3 * (m - 3) / 4 = Nat.choose m 4 := choose_step m 3
  have hc5 : Nat.choose m 4 * (m - 4) / 5 = Nat.choose m 5 := choose_step m 4
  have hc6 : Nat.choose m 5 * (m - 5) / 6 = Nat.choose m 6 := choose_step m 5
  unfold newton6
  simp only [strictZ_eq, strictN_eq, hc2, hc3, hc4, hc5, hc6]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Function.iterate_succ_apply', Function.iterate_zero_apply, diff, hc1]
  ring

private def quadZ (a b n : ℤ) : ℤ :=
  n * (6 * a * (a + 1) + 3 * b * (2 * a + 1) * (n - 1) + b * b * (n - 1) * (2 * n - 1))

private theorem quad_coe (a b n : ℕ) : (quad a b n : ℤ) = quadZ a b n := by
  cases n with
  | zero => simp [quad, quadZ]
  | succ n =>
    unfold quad quadZ
    have h1 : ((n + 1 - 1 : ℕ) : ℤ) = (n : ℤ) := by omega
    have h2 : ((2 * (n + 1) - 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 := by omega
    push_cast [h1, h2]; ring

private theorem diff_iter_add (d : ℕ) (f g : ℕ → ℤ) (k : ℕ) :
    (diff^[d] (fun t => f t + g t)) k = (diff^[d] f) k + (diff^[d] g) k := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : diff (fun t => f t + g t) = fun t => diff f t + diff g t := by funext t; unfold diff; ring
    rw [this, ih]
private theorem diff_iter_const_mul (d : ℕ) (c : ℤ) (f : ℕ → ℤ) (k : ℕ) :
    (diff^[d] (fun t => c * f t)) k = c * (diff^[d] f) k := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : diff (fun t => c * f t) = fun t => c * diff f t := by funext t; unfold diff; ring
    rw [this, ih]
private theorem diff6_deg5 (c0 c1 c2 c3 c4 c5 : ℤ) (k : ℕ) :
    (diff^[6] (fun t : ℕ => c0 + c1 * (t:ℤ) + c2 * (t:ℤ)^2 + c3 * (t:ℤ)^3 + c4 * (t:ℤ)^4 + c5 * (t:ℤ)^5)) k = 0 := by
  have h0 : ∀ t, (diff^[6] (fun _ : ℕ => (1 : ℤ))) t = 0 := fun t => by simp [Function.iterate_succ_apply', diff]
  have h1 : ∀ t, (diff^[6] (fun s : ℕ => (s : ℤ))) t = 0 := fun t => by simp [Function.iterate_succ_apply', diff]
  have h2 : ∀ t, (diff^[6] (fun s : ℕ => (s : ℤ)^2)) t = 0 := fun t => by simp [Function.iterate_succ_apply', diff]; ring
  have h3 : ∀ t, (diff^[6] (fun s : ℕ => (s : ℤ)^3)) t = 0 := fun t => by simp [Function.iterate_succ_apply', diff]; ring
  have h4 : ∀ t, (diff^[6] (fun s : ℕ => (s : ℤ)^4)) t = 0 := fun t => by simp [Function.iterate_succ_apply', diff]; ring
  have h5 : ∀ t, (diff^[6] (fun s : ℕ => (s : ℤ)^5)) t = 0 := fun t => by simp [Function.iterate_succ_apply', diff]; ring
  have hlin : (fun t : ℕ => c0 + c1 * (t:ℤ) + c2 * (t:ℤ)^2 + c3 * (t:ℤ)^3 + c4 * (t:ℤ)^4 + c5 * (t:ℤ)^5) =
      (fun t : ℕ => (((((c0 * 1 + c1 * (t:ℤ)) + c2 * (t:ℤ)^2) + c3 * (t:ℤ)^3) + c4 * (t:ℤ)^4) + c5 * (t:ℤ)^5)) := by
    funext t; ring
  rw [hlin]
  simp only [diff_iter_add, diff_iter_const_mul, h0, h1, h2, h3, h4, h5, mul_zero, add_zero]
private theorem diff6_poly (a0 a1 u0 u1 b0 b1 v0 v1 A0 a4 B0 b4 : ℤ) (k : ℕ) :
    (diff^[6] (fun t : ℕ =>
      (quadZ (a0 + a1 * t) 1 (u0 + u1 * t) - quadZ (b0 + b1 * t) 4 (v0 + v1 * t)) *
      (A0 - a4 * t) * (B0 - b4 * t))) k = 0 := by
  have hex : ∃ c0 c1 c2 c3 c4 c5 : ℤ, ∀ x : ℤ,
      (quadZ (a0 + a1 * x) 1 (u0 + u1 * x) - quadZ (b0 + b1 * x) 4 (v0 + v1 * x)) * (A0 - a4 * x) * (B0 - b4 * x) =
      c0 + c1 * x + c2 * x^2 + c3 * x^3 + c4 * x^4 + c5 * x^5 := by
    -- Express quadZ(p0 + p1*x, s, q0 + q1*x) as cubic in x
    have hq : ∀ p0 p1 s q0 q1 : ℤ, ∃ d0 d1 d2 d3 : ℤ, ∀ x : ℤ,
        quadZ (p0 + p1 * x) s (q0 + q1 * x) = d0 + d1 * x + d2 * x^2 + d3 * x^3 := by
      intro p0 p1 s q0 q1
      refine ⟨q0 * (6 * p0 * (p0 + 1) + 3 * s * (2 * p0 + 1) * (q0 - 1) + s * s * (q0 - 1) * (2 * q0 - 1)),
              q1 * (6 * p0 * (p0 + 1) + 3 * s * (2 * p0 + 1) * (q0 - 1) + s * s * (q0 - 1) * (2 * q0 - 1)) +
              q0 * (6 * p1 * (2 * p0 + 1) + 3 * s * (2 * p1 * (q0 - 1) + (2 * p0 + 1) * q1) + s * s * (4 * q0 - 3) * q1),
              q1 * (6 * p1 * (2 * p0 + 1) + 3 * s * (2 * p1 * (q0 - 1) + (2 * p0 + 1) * q1) + s * s * (4 * q0 - 3) * q1) +
              q0 * (6 * p1 * p1 + 6 * s * p1 * q1 + 2 * s * s * q1 * q1),
              q1 * (6 * p1 * p1 + 6 * s * p1 * q1 + 2 * s * s * q1 * q1), fun x => ?_⟩
      unfold quadZ; ring
    obtain ⟨d0, d1, d2, d3, hd⟩ := hq a0 a1 1 u0 u1
    obtain ⟨e0, e1, e2, e3, he⟩ := hq b0 b1 4 v0 v1
    let f0 := d0 - e0; let f1 := d1 - e1; let f2 := d2 - e2; let f3 := d3 - e3
    let g0 := A0 * B0; let g1 := -(A0 * b4 + a4 * B0); let g2 := a4 * b4
    refine ⟨f0 * g0, f0 * g1 + f1 * g0, f0 * g2 + f1 * g1 + f2 * g0,
            f1 * g2 + f2 * g1 + f3 * g0, f2 * g2 + f3 * g1, f3 * g2, fun x => ?_⟩
    rw [hd x, he x]; dsimp only [f0, f1, f2, f3, g0, g1, g2]; ring
  obtain ⟨c0, c1, c2, c3, c4, c5, hc⟩ := hex
  have hfn : (fun t : ℕ => (quadZ (a0 + a1 * t) 1 (u0 + u1 * t) - quadZ (b0 + b1 * t) 4 (v0 + v1 * t)) * (A0 - a4 * t) * (B0 - b4 * t)) =
      (fun t : ℕ => c0 + c1 * (t:ℤ) + c2 * (t:ℤ)^2 + c3 * (t:ℤ)^3 + c4 * (t:ℤ)^4 + c5 * (t:ℤ)^5) := by
    funext t; exact hc t
  rw [hfn]; exact diff6_deg5 c0 c1 c2 c3 c4 c5 k

private theorem quad_sub_le (d w : ℕ) :
    let a := w + 4 - d
    let T := (d + 4 * w + 1) / 3
    let b := max a (T / 4 + 1)
    let U := min d (w / 2) + 1
    quad (4 * b - T) 4 (U - b) ≤ quad a 1 (U - a) := by
  intro a T b U
  change quad (4 * b - T) 4 (U - b) ≤ quad a 1 (U - a)
  rw [quad_eq a 1 (U - a), quad_eq (4 * b - T) 4 (U - b)]
  apply Nat.mul_le_mul_left 6
  have hL : ∑ k ∈ range (U - b), (4 * b - T + 4 * k) * (4 * b - T + 4 * k + 1) =
      ∑ k ∈ Ico b U, (4 * k - T) * (4 * k - T + 1) := by
    rw [sum_Ico_eq_sum_range]; apply sum_congr rfl; intro k _
    have : 4 * (b + k) - T = 4 * b - T + 4 * k := by unfold b; omega
    rw [this]
  have hR : ∑ k ∈ range (U - a), (a + 1 * k) * (a + 1 * k + 1) = ∑ k ∈ Ico a U, k * (k + 1) := by
    rw [sum_Ico_eq_sum_range]; apply sum_congr rfl; intro k _; simp
  rw [hL, hR]
  have hsub : Ico b U ⊆ Ico a U := fun k hk => by
    simp only [mem_Ico] at hk ⊢; unfold b at hk; omega
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  apply sum_le_sum; intro k hk; simp only [mem_Ico] at hk
  have hle : 4 * k - T ≤ k := by dsimp only [U, T] at hk ⊢; omega
  exact Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)

private def segTerm (D W A B a b r q : ℕ) : ℕ :=
  let i := 4 * q + r
  lower (D - 5 * i) (W - i) * (A - a * i) * (B - b * i)

private def segOk (D W A B a b r q0 len : ℕ) : Bool :=
  let i1 := 4 * (q0 + len - 1) + r
  let i0 := 4 * q0 + r
  let d0 := D - 5 * i0; let w0 := W - i0
  let d1 := D - 5 * i1; let w1 := W - i1
  let a0 := w0 + 4 - d0; let a1 := w1 + 4 - d1
  let t0 := (d0 + 4 * w0 + 1) / 3 / 4 + 1; let t1 := (d1 + 4 * w1 + 1) / 3 / 4 + 1
  let u0 := min d0 (w0 / 2) + 1; let u1 := min d1 (w1 / 2) + 1
  let b0 := max a0 t0; let b1 := max a1 t1
  Nat.ble 6 len &&
  Nat.ble (5 * i1) D && Nat.ble i1 W && Nat.ble (a * i1) A && Nat.ble (b * i1) B &&
  ((Nat.ble (w0 + 4) d0 && Nat.ble (w1 + 4) d1) || (Nat.ble d0 (w0 + 4) && Nat.ble d1 (w1 + 4))) &&
  ((Nat.ble a0 t0 && Nat.ble a1 t1) || (Nat.ble t0 a0 && Nat.ble t1 a1)) &&
  ((Nat.ble d0 (w0 / 2) && Nat.ble d1 (w1 / 2)) || (Nat.ble (w0 / 2) d0 && Nat.ble (w1 / 2) d1)) &&
  ((Nat.ble a0 u0 && Nat.ble a1 u1) || (Nat.ble u0 a0 && Nat.ble u1 a1)) &&
  ((Nat.ble b0 u0 && Nat.ble b1 u1) || (Nat.ble u0 b0 && Nat.ble u1 b1))

private def sumRangeDirect (f : ℕ → ℕ) (q0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRangeDirect f q0 n + f (q0 + n)

private theorem sumRangeDirect_eq (f : ℕ → ℕ) (q0 n : ℕ) :
    sumRangeDirect f q0 n = ∑ k ∈ range n, f (q0 + k) := by
  induction n with
  | zero => simp [sumRangeDirect]
  | succ n ih => rw [sumRangeDirect, ih, sum_range_succ]

private theorem affine_le {c0 c1 d0 d1 : ℤ} {len k : ℕ} (hk : k < len)
    (h0 : c0 ≤ d0) (h1 : c0 + c1 * (len - 1 : ℕ) ≤ d0 + d1 * (len - 1 : ℕ)) :
    c0 + c1 * k ≤ d0 + d1 * k := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
  · simpa using h0
  · have hpos : (0 : ℤ) < (len - 1 : ℕ) := by omega
    have hrem : (0 : ℤ) ≤ ((len - 1 : ℕ) : ℤ) - (k : ℤ) := by omega
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := by omega
    nlinarith

private theorem affine_max {f g : ℕ → ℕ} {f0 f1 g0 g1 : ℤ} {len : ℕ} (hlen : 1 ≤ len)
    (hf : ∀ k < len, (f k : ℤ) = f0 + f1 * k) (hg : ∀ k < len, (g k : ℤ) = g0 + g1 * k)
    (hbr : (f 0 ≤ g 0 ∧ f (len - 1) ≤ g (len - 1)) ∨ (g 0 ≤ f 0 ∧ g (len - 1) ≤ f (len - 1))) :
    ∃ c0 c1 : ℤ, ∀ k < len, ((max (f k) (g k) : ℕ) : ℤ) = c0 + c1 * k := by
  have hf0 := hf 0 (by omega); have hf1 := hf (len - 1) (by omega)
  have hg0 := hg 0 (by omega); have hg1 := hg (len - 1) (by omega)
  simp only [Nat.cast_zero, mul_zero, add_zero] at hf0 hg0
  rcases hbr with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨g0, g1, fun k hk => ?_⟩
    have hle := affine_le hk (show f0 ≤ g0 by omega) (show f0 + f1 * (len - 1 : ℕ) ≤ g0 + g1 * (len - 1 : ℕ) by omega)
    have hfk := hf k hk; have hgk := hg k hk
    rw [max_eq_right (by omega : f k ≤ g k)]; exact hgk
  · refine ⟨f0, f1, fun k hk => ?_⟩
    have hle := affine_le hk (show g0 ≤ f0 by omega) (show g0 + g1 * (len - 1 : ℕ) ≤ f0 + f1 * (len - 1 : ℕ) by omega)
    have hfk := hf k hk; have hgk := hg k hk
    rw [max_eq_left (by omega : g k ≤ f k)]; exact hfk

private theorem affine_sub {f g : ℕ → ℕ} {f0 f1 g0 g1 : ℤ} {len : ℕ} (hlen : 1 ≤ len)
    (hf : ∀ k < len, (f k : ℤ) = f0 + f1 * k) (hg : ∀ k < len, (g k : ℤ) = g0 + g1 * k)
    (hbr : (g 0 ≤ f 0 ∧ g (len - 1) ≤ f (len - 1)) ∨ (f 0 ≤ g 0 ∧ f (len - 1) ≤ g (len - 1))) :
    ∃ c0 c1 : ℤ, ∀ k < len, ((f k - g k : ℕ) : ℤ) = c0 + c1 * k := by
  have hf0 := hf 0 (by omega); have hf1 := hf (len - 1) (by omega)
  have hg0 := hg 0 (by omega); have hg1 := hg (len - 1) (by omega)
  simp only [Nat.cast_zero, mul_zero, add_zero] at hf0 hg0
  rcases hbr with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨f0 - g0, f1 - g1, fun k hk => ?_⟩
    have hle := affine_le hk (show g0 ≤ f0 by omega) (show g0 + g1 * (len - 1 : ℕ) ≤ f0 + f1 * (len - 1 : ℕ) by omega)
    have hfk := hf k hk; have hgk := hg k hk
    rw [Nat.cast_sub (by omega : g k ≤ f k), hfk, hgk]; ring
  · refine ⟨0, 0, fun k hk => ?_⟩
    have hle := affine_le hk (show f0 ≤ g0 by omega) (show f0 + f1 * (len - 1 : ℕ) ≤ g0 + g1 * (len - 1 : ℕ) by omega)
    have hfk := hf k hk; have hgk := hg k hk
    rw [Nat.sub_eq_zero_of_le (by omega : f k ≤ g k)]; simp

private theorem segOk_poly {D W A B a b r q0 len : ℕ} (hok : segOk D W A B a b r q0 len = true) :
    ∃ a0 a1 u0 u1 b0 b1 v0 v1 A0 a4 B0 b4 : ℤ,
      ∀ k < len, (segTerm D W A B a b r (q0 + k) : ℤ) =
        (quadZ (a0 + a1 * k) 1 (u0 + u1 * k) - quadZ (b0 + b1 * k) 4 (v0 + v1 * k)) *
        (A0 - a4 * k) * (B0 - b4 * k) := by
  unfold segOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, hD1⟩, hW1⟩, hA1⟩, hB1⟩, hf1⟩, hf2⟩, hf3⟩, hf4⟩, hf5⟩ := hok
  have hlen1 : 1 ≤ len := by omega
  have hq1 : q0 + (len - 1) = q0 + len - 1 := by omega
  let dF (k : ℕ) := D - 5 * (4 * (q0 + k) + r)
  let wF (k : ℕ) := W - (4 * (q0 + k) + r)
  let aF (k : ℕ) := wF k + 4 - dF k
  let TF (k : ℕ) := (dF k + 4 * wF k + 1) / 3
  let tF (k : ℕ) := TF k / 4 + 1
  let bF (k : ℕ) := max (aF k) (tF k)
  let UF (k : ℕ) := min (dF k) (wF k / 2) + 1
  have hd : ∀ k < len, dF k = dF 0 - 20 * k ∧ 20 * k ≤ dF 0 := fun k hk => by
    dsimp only [dF]; clear hf1 hf2 hf3 hf4 hf5 hW1 hA1 hB1; omega
  have hw : ∀ k < len, wF k = wF 0 - 4 * k ∧ 4 * k ≤ wF 0 := fun k hk => by
    dsimp only [wF]; clear hf1 hf2 hf3 hf4 hf5 hD1 hA1 hB1; omega
  have hT : ∀ k < len, TF k = TF 0 - 12 * k ∧ 12 * k ≤ TF 0 := fun k hk => by
    have := hd k hk; have := hw k hk; dsimp only [TF]; clear hf1 hf2 hf3 hf4 hf5 hD1 hW1 hA1 hB1; omega
  have hA : ∀ k < len, ((A - a * (4 * (q0 + k) + r) : ℕ) : ℤ) = ((A - a * (4 * q0 + r) : ℕ) : ℤ) - (4 * a : ℤ) * k := by
    intro k hk; clear hf1 hf2 hf3 hf4 hf5 hD1 hW1 hB1
    have hle : a * (4 * (q0 + k) + r) ≤ A := le_trans (Nat.mul_le_mul_left a (by omega)) hA1
    have hle0 : a * (4 * q0 + r) ≤ A := le_trans (Nat.mul_le_mul_left a (by omega)) hA1
    have hsub : a * (4 * (q0 + k) + r) = a * (4 * q0 + r) + 4 * a * k := by ring
    rw [hsub, Nat.cast_sub (hsub ▸ hle), Nat.cast_sub hle0]; push_cast; ring
  have hB : ∀ k < len, ((B - b * (4 * (q0 + k) + r) : ℕ) : ℤ) = ((B - b * (4 * q0 + r) : ℕ) : ℤ) - (4 * b : ℤ) * k := by
    intro k hk; clear hf1 hf2 hf3 hf4 hf5 hD1 hW1 hA1
    have hle : b * (4 * (q0 + k) + r) ≤ B := le_trans (Nat.mul_le_mul_left b (by omega)) hB1
    have hle0 : b * (4 * q0 + r) ≤ B := le_trans (Nat.mul_le_mul_left b (by omega)) hB1
    have hsub : b * (4 * (q0 + k) + r) = b * (4 * q0 + r) + 4 * b * k := by ring
    rw [hsub, Nat.cast_sub (hsub ▸ hle), Nat.cast_sub hle0]; push_cast; ring
  have ha_aff : ∃ a0' a1' : ℤ, ∀ k < len, (aF k : ℤ) = a0' + a1' * k := by
    clear hf2 hf3 hf4 hf5 hA1 hB1
    rcases hf1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨0, 0, fun k hk => ?_⟩; have := hd k hk; have := hw k hk; dsimp only [aF, dF, wF] at *; omega
    · refine ⟨((wF 0 + 4 - dF 0 : ℕ) : ℤ), 16, fun k hk => ?_⟩; have := hd k hk; have := hw k hk; dsimp only [aF, dF, wF] at *; omega
  obtain ⟨a0', a1', ha_aff⟩ := ha_aff
  have ht_aff : ∀ k < len, (tF k : ℤ) = (tF 0 : ℤ) + (-3) * k := fun k hk => by
    have := hT k hk; dsimp only [tF]; clear hf1 hf2 hf3 hf4 hf5 hD1 hW1 hA1 hB1; omega
  have hb_br : (aF 0 ≤ tF 0 ∧ aF (len - 1) ≤ tF (len - 1)) ∨ (tF 0 ≤ aF 0 ∧ tF (len - 1) ≤ aF (len - 1)) := by
    dsimp only [aF, tF, TF, dF, wF]; simpa only [Nat.add_zero, hq1] using hf2
  obtain ⟨b0', b1', hb_aff⟩ := affine_max hlen1 ha_aff ht_aff hb_br
  have hU_aff : ∃ U0' U1' : ℤ, ∀ k < len, (UF k : ℤ) = U0' + U1' * k := by
    clear hf1 hf2 hf4 hf5 hA1 hB1
    rcases hf3 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨((dF 0 + 1 : ℕ) : ℤ), -20, fun k hk => ?_⟩; have := hd k hk; have := hw k hk; dsimp only [UF, dF, wF] at *; omega
    · refine ⟨((wF 0 / 2 + 1 : ℕ) : ℤ), -2, fun k hk => ?_⟩; have := hd k hk; have := hw k hk; dsimp only [UF, dF, wF] at *; omega
  obtain ⟨U0', U1', hU_aff⟩ := hU_aff
  have hUa_br : (aF 0 ≤ UF 0 ∧ aF (len - 1) ≤ UF (len - 1)) ∨ (UF 0 ≤ aF 0 ∧ UF (len - 1) ≤ aF (len - 1)) := by
    dsimp only [aF, UF, dF, wF]; simpa only [Nat.add_zero, hq1] using hf4
  obtain ⟨u0', u1', hUa_aff⟩ := affine_sub hlen1 hU_aff ha_aff hUa_br
  have hUb_br : (bF 0 ≤ UF 0 ∧ bF (len - 1) ≤ UF (len - 1)) ∨ (UF 0 ≤ bF 0 ∧ UF (len - 1) ≤ bF (len - 1)) := by
    dsimp only [bF, aF, tF, TF, UF, dF, wF]; simpa only [Nat.add_zero, hq1] using hf5
  obtain ⟨v0', v1', hUb_aff⟩ := affine_sub hlen1 hU_aff hb_aff hUb_br
  refine ⟨a0', a1', u0', u1', 4 * b0' - (TF 0 : ℤ), 4 * b1' + 12, v0', v1',
    ((A - a * (4 * q0 + r) : ℕ) : ℤ), 4 * a, ((B - b * (4 * q0 + r) : ℕ) : ℤ), 4 * b, fun k hk => ?_⟩
  unfold segTerm lower
  have hsub : quad (4 * bF k - TF k) 4 (UF k - bF k) ≤ quad (aF k) 1 (UF k - aF k) := quad_sub_le (dF k) (wF k)
  change (((quad (aF k) 1 (UF k - aF k) - quad (4 * bF k - TF k) 4 (UF k - bF k)) *
      (A - a * (4 * (q0 + k) + r)) * (B - b * (4 * (q0 + k) + r)) : ℕ) : ℤ) = _
  simp only [Nat.cast_mul, Nat.cast_sub hsub, quad_coe]
  rw [ha_aff k hk, hUa_aff k hk, hUb_aff k hk, hA k hk, hB k hk]
  have h4b : ((4 * bF k - TF k : ℕ) : ℤ) = 4 * b0' - (TF 0 : ℤ) + (4 * b1' + 12) * k := by
    have hbk := hb_aff k hk; have hTk := hT k hk
    have hge : TF k ≤ 4 * bF k := by dsimp only [bF, tF]; omega
    rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_ofNat, hbk, hTk.1, Nat.cast_sub hTk.2]
    push_cast; ring
  rw [h4b]; push_cast; ring

private def sumSeg (D W A B a b r q0 len : ℕ) : ℕ :=
  if segOk D W A B a b r q0 len then
    (newton6 (fun k => (segTerm D W A B a b r (q0 + k) : ℤ)) len).toNat
  else sumRangeDirect (segTerm D W A B a b r) q0 len

private theorem sumSeg_eq (D W A B a b r q0 len : ℕ) :
    sumSeg D W A B a b r q0 len = ∑ k ∈ range len, segTerm D W A B a b r (q0 + k) := by
  unfold sumSeg
  split
  · rename_i hok
    obtain ⟨a0, a1, u0, u1, b0, b1, v0, v1, A0, a4, B0, b4, hpoly⟩ := segOk_poly hok
    let g : ℕ → ℤ := fun t =>
      (quadZ (a0 + a1 * t) 1 (u0 + u1 * t) - quadZ (b0 + b1 * t) 4 (v0 + v1 * t)) *
      (A0 - a4 * t) * (B0 - b4 * t)
    have hlen : 6 ≤ len := by
      unfold segOk at hok; dsimp only at hok; simp only [Bool.and_eq_true, Nat.ble_eq] at hok; exact hok.1.1.1.1.1.1.1.1.1
    have hfn : newton6 (fun k => (segTerm D W A B a b r (q0 + k) : ℤ)) len = newton6 g len := by
      unfold newton6
      simp only [strictZ_eq, strictN_eq, hpoly 0 (by omega), hpoly 1 (by omega),
        hpoly 2 (by omega), hpoly 3 (by omega), hpoly 4 (by omega), hpoly 5 (by omega), g]
    have hsum : (∑ k ∈ range len, (segTerm D W A B a b r (q0 + k) : ℤ)) = ∑ k ∈ range len, g k :=
      sum_congr rfl fun k hk => hpoly k (mem_range.mp hk)
    rw [hfn, newton6_eq, ← sum_newton 6 g len (fun k _ => diff6_poly a0 a1 u0 u1 b0 b1 v0 v1 A0 a4 B0 b4 k), ← hsum]
    rw [← Nat.cast_sum, Int.toNat_natCast]
  · exact sumRangeDirect_eq _ _ _

private def insBp (m x : ℕ) : List ℕ → List ℕ
  | [] => [min x m]
  | y :: ys =>
    let x' := min x m
    if x' < y then x' :: y :: ys
    else if x' == y then y :: ys
    else y :: insBp m x' ys

private def walkBps (D W A B a b r m : ℕ) : ℕ → List ℕ → ℕ
  | cur, [] => if cur < m then sumSeg D W A B a b r cur (m - cur) else 0
  | cur, bp :: rest =>
    if cur < bp ∧ bp ≤ m then
      sumSeg D W A B a b r cur (bp - cur) + walkBps D W A B a b r m bp rest
    else walkBps D W A B a b r m cur rest

private theorem walkBps_eq (D W A B a b r m : ℕ) :
    ∀ (bps : List ℕ) (cur : ℕ), cur ≤ m →
      walkBps D W A B a b r m cur bps = ∑ q ∈ Ico cur m, segTerm D W A B a b r q
  | [], cur, hcur => by
    unfold walkBps
    split
    · rename_i hlt; rw [sumSeg_eq, ← sum_Ico_eq_sum_range]
    · have : cur = m := by omega
      subst this; simp
  | bp :: rest, cur, hcur => by
    unfold walkBps
    split
    · rename_i hbp
      rw [sumSeg_eq, walkBps_eq D W A B a b r m rest bp hbp.2, ← sum_Ico_eq_sum_range,
        sum_Ico_consecutive _ (by omega) hbp.2]
    · exact walkBps_eq D W A B a b r m rest cur hcur

private def makeBps (D W A B a b m r : ℕ) : List ℕ :=
  let d0 := D - 5 * r
  let w0 := W - r
  let A0 := A - a * r
  let B0 := B - b * r
  let T0 := (d0 + 4 * w0 + 1) / 3
  let bps := [m]
  let bps := insBp m (d0 / 20 + 1) bps
  let bps := insBp m (w0 / 4 + 1) bps
  let bps := if a = 0 then bps else insBp m (A0 / (4 * a) + 1) bps
  let bps := if b = 0 then bps else insBp m (B0 / (4 * b) + 1) bps
  let bps := if w0 + 4 ≤ d0 then insBp m ((d0 - (w0 + 4)) / 16 + 1) bps else bps
  let bps := if w0 / 2 ≤ d0 then insBp m ((d0 - w0 / 2) / 18 + 1) bps else bps
  let bps := if w0 + 3 ≤ d0 + T0 / 4 then insBp m ((d0 + T0 / 4 - (w0 + 3)) / 19 + 1) bps else bps
  let bps := if w0 + 3 ≤ 2 * d0 then insBp m ((2 * d0 - (w0 + 3)) / 36 + 1) bps else bps
  let bps := if w0 + 3 ≤ d0 + w0 / 2 then insBp m ((d0 + w0 / 2 - (w0 + 3)) / 18 + 1) bps else bps
  let bps := if T0 / 4 ≤ d0 then insBp m ((d0 - T0 / 4) / 17 + 1) bps else bps
  if w0 / 2 ≤ T0 / 4 then insBp m (T0 / 4 - w0 / 2 + 1) bps else bps

private def sumRes (D W A B a b n r : ℕ) : ℕ :=
  if (n + 3 - r) / 4 = 0 then 0
  else walkBps D W A B a b r ((n + 3 - r) / 4) 0 (makeBps D W A B a b ((n + 3 - r) / 4) r)

private theorem sumRes_eq (D W A B a b n r : ℕ) :
    sumRes D W A B a b n r = ∑ q ∈ range ((n + 3 - r) / 4), segTerm D W A B a b r q := by
  unfold sumRes
  by_cases hm : (n + 3 - r) / 4 = 0
  · rw [if_pos hm, hm]; simp
  · rw [if_neg hm, walkBps_eq _ _ _ _ _ _ _ _ _ 0 (Nat.zero_le _), Nat.Ico_zero_eq_range]

private theorem sum_mod4 (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, f i =
      ∑ q ∈ range ((n + 3) / 4), f (4 * q) +
      ∑ q ∈ range ((n + 2) / 4), f (4 * q + 1) +
      ∑ q ∈ range ((n + 1) / 4), f (4 * q + 2) +
      ∑ q ∈ range (n / 4), f (4 * q + 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    generalize hk : n / 4 = k
    have hm : n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 := by omega
    clear hk
    rcases hm with h | h | h | h <;> subst h
    · simp only [show (4 * k + 3) / 4 = k by omega, show (4 * k + 2) / 4 = k by omega,
          show (4 * k + 1) / 4 = k by omega, show 4 * k / 4 = k by omega,
          show (4 * k + 1 + 3) / 4 = k + 1 by omega, show (4 * k + 1 + 2) / 4 = k by omega,
          show (4 * k + 1 + 1) / 4 = k by omega,
          sum_range_succ (f := fun q => f (4 * q))]; omega
    · simp only [show (4 * k + 1 + 3) / 4 = k + 1 by omega, show (4 * k + 1 + 2) / 4 = k by omega,
          show (4 * k + 1 + 1) / 4 = k by omega, show (4 * k + 1) / 4 = k by omega,
          show (4 * k + 1 + 1 + 3) / 4 = k + 1 by omega, show (4 * k + 1 + 1 + 2) / 4 = k + 1 by omega,
          show (4 * k + 1 + 1 + 1) / 4 = k by omega,
          sum_range_succ (f := fun q => f (4 * q + 1))]; omega
    · simp only [show (4 * k + 2 + 3) / 4 = k + 1 by omega, show (4 * k + 2 + 2) / 4 = k + 1 by omega,
          show (4 * k + 2 + 1) / 4 = k by omega, show (4 * k + 2) / 4 = k by omega,
          show (4 * k + 2 + 1 + 3) / 4 = k + 1 by omega, show (4 * k + 2 + 1 + 2) / 4 = k + 1 by omega,
          show (4 * k + 2 + 1 + 1) / 4 = k + 1 by omega,
          sum_range_succ (f := fun q => f (4 * q + 2))]; omega
    · simp only [show (4 * k + 3 + 3) / 4 = k + 1 by omega, show (4 * k + 3 + 2) / 4 = k + 1 by omega,
          show (4 * k + 3 + 1) / 4 = k + 1 by omega, show (4 * k + 3) / 4 = k by omega,
          show (4 * k + 3 + 1 + 3) / 4 = k + 1 by omega, show (4 * k + 3 + 1 + 2) / 4 = k + 1 by omega,
          show (4 * k + 3 + 1 + 1) / 4 = k + 1 by omega,
          sum_range_succ (f := fun q => f (4 * q + 3))]; omega

def fastTally (D W A B a b n : ℕ) : ℕ :=
  sumRes D W A B a b n 0 + sumRes D W A B a b n 1 +
  sumRes D W A B a b n 2 + sumRes D W A B a b n 3

theorem fastTally_eq (D W A B a b n : ℕ) :
    fastTally D W A B a b n = ∑ i ∈ range n, lower (D - 5 * i) (W - i) * (A - a * i) * (B - b * i) := by
  unfold fastTally
  rw [sum_mod4 (fun i => lower (D - 5 * i) (W - i) * (A - a * i) * (B - b * i)) n, sumRes_eq, sumRes_eq, sumRes_eq, sumRes_eq]
  have h0 : n + 3 - 0 = n + 3 := by omega
  have h1 : n + 3 - 1 = n + 2 := by omega
  have h2 : n + 3 - 2 = n + 1 := by omega
  have h3 : n + 3 - 3 = n := by omega
  simp only [segTerm, Nat.add_zero, h0, h1, h2, h3]


end FastTally
def tally(D W A B a b n:ℕ):ℕ:=
 fastTally D W A B a b n
theorem tally_le{D W A B a b ahi bhi n:ℕ}(ha:a≤ahi)(hb:b≤bhi)(hb₀:0<b):
  tally D W A B ahi bhi n ≤
   4*saving ⟨5,1,a,b,A,B,D,W⟩ (min n ((B-1)/b+1)):=by
 let f (i:ℕ):=lower (D-5*i) (W-i)*(A-ahi*i)*(B-bhi*i)
 have he: ∑i∈range (min n ((B-1)/b+1)),f i= ∑i∈range n,f i:=by
  apply sum_subset (range_mono (min_le_left _ _))
  intro i hi hno
  simp only[mem_range] at hi hno
  have hlt:B-1< i*b:=(Nat.div_lt_iff_lt_mul hb₀).mp (by omega)
  have:=Nat.mul_le_mul_right i hb
  rw[mul_comm i b] at hlt
  simp only[f,show B-bhi*i=0 by omega,mul_zero]
 rw[tally,fastTally_eq,←he,saving,mul_sum]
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
theorem Table.wide{τ₀:ℕ}{b:ℕ→ℕ→ℚ}(tab:Table q i cut p7000 M R₀ μ b)(hlarge:q.capW<τ₀)
  (hc:0<c)(hu:0<τ)(hw:q.capW<p7000)(t:ℕ):
  WidePricing q i τ t c cut p7000 M R₀ μ b:=by
 refine⟨tab.nonneg,?_⟩
 intro n hn
 let k:=min (limit q i) ((n-start i τ t cut)/c)
 let m:=fun j=>(n-(start i τ t cut+c*j))/τ
 have hk:k≤limit q i:=min_le_left _ _
 have hh (j:ℕ) (hj:j≤k):=pricing_time (q:=q) hc hu hn hj
 have hp (j:ℕ) (hj:j≤k):=tab.price j (m j) (hj.trans hk)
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
end Iris71.Geo.Radial.Quintic.Ternary
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Ternary.Wide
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
   3=degreeOf 0 den
theorem bound(hor:Orthogonal F H)(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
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
theorem count_subset(hor:Orthogonal F H)(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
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
end Iris71.Geo.Radial.Quintic.Ternary.Wide
end
namespace Iris71.Geo.Radial.Quintic.Ternary.Wide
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
end Iris71.Geo.Radial.Quintic.Ternary.Wide
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Ternary.Wide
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
 cost:p7000*M+2900*p7000*q.b≤fee*0x5af3107a4000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi cut p7000 M top i j m
  (if m<R₀ then b i j m else 0)
 surplus:36*(spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
  6*1024^2*income S q.capD q.capW J (q.A-1) (q.B-1) h+36*6*1024^2*c*saving q I₀
 fringe:c₀=1∧q.capW<τ₀
theorem subset_of_receipt(hor:Orthogonal F H)(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate p7000 top)
  (rc:Receipt (tray F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*0x5af3107a4000:=by
 have hc:=rc.motion
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine count_subset hor l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.endBox (fun i j m=>quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
 intro i hi'
 have w:=rc.fringe
 have tab:=of_cells rc.low rc.high rc.tag rc.budget (rc.active i hi')
   hμ hprice' (b i) (rc.cover i hi')
 exact tab.wide w.2 hc hτ rc.char (2*h)
end Iris71.Geo.Radial.Quintic.Ternary.Wide
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Ternary.Page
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
end Iris71.Geo.Radial.Quintic.Ternary.Page
end
namespace Iris71.Geo.Radial.Quintic.Ternary.Wide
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
 p7000*r.p.M+2900*p7000*r.p.hi≤r.fee*0x5af3107a4000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5547∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178295+r.p.W ∧
 r.V<Page.reject∧0<r.margin (max r.lo (981:ℕ):ℕ)∧0<r.margin r.p.top∧(981:ℕ)<r.p.top
instance (r:Book):Decidable r.Ready:=by unfold Ready;infer_instance
structure Checked(r:Book):Prop where
 stock:r.x.Verified
 audit:r.p.Audit 0 r.p.stop r.V
 drift:Quintic.drift r.p.D r.p.W r.A r.p.B 5 r.al r.p.lo r.p.stop=r.F
 tails:depthTail r.p.D r.p.W=r.tailCount
 ready:r.Ready
 wide:r.p.c=1∧r.p.W<r.p.τ
 paid:4*r.rebate≤SecantCost.tally r.p.D r.p.W r.A r.p.B r.ah r.p.hi r.p.stop
variable{r:Book}{a b h m:ℕ}
theorem interpolate(r:Book)(l t h:ℤ):
  (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t:=by
 unfold margin Stock.bank
 ring
theorem profit(ok:r.Checked)(low:r.lo≤h)(cut:(981:ℕ)≤h)(high:h≤r.p.top):0<r.margin h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo (981:ℕ):ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo (981:ℕ):ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo (981:ℕ):ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo (981:ℕ):ℕ):ℤ))*r.margin h:=by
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
end Iris71.Geo.Radial.Quintic.Ternary.Wide
namespace Iris71.Geo.Radial.Quintic.Ternary.Wide.Book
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
 cutoff:(981:ℕ)≤h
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
 have hsav:4*r.rebate≤4*saving (r.panel a b) (r.rail b):=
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
end Iris71.Geo.Radial.Quintic.Ternary.Wide.Book
namespace Iris71.Geo.Radial.Quintic.Ternary.Wide.Catalog
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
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
end Iris71.Geo.Radial.Quintic.Ternary.Wide.Catalog
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Ternary.Wide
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
theorem Book.label_bound(hor:Orthogonal F H)(ok:book.Checked)(win:book.Window (planeA F) (planeB F) h m)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
  (l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hprice':μ≤rate p7000 book.p.top):
  Γ.card<book.fee*0x5af3107a4000:=by
 obtain⟨b,hb'⟩:=Book.produce ok win
 have hf:tray F book.A book.p.B book.p.D book.p.W=book.panel (planeA F) (planeB F):=by
  simp only[tray,hx,hy,Book.panel]
 rw[←hf] at hb'
 exact subset_of_receipt hor l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end Iris71.Geo.Radial.Quintic.Ternary.Wide
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Ternary.Wide.Catalog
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
theorem Lane.price(hor:Orthogonal F H)(u:Lane l t j k peak)(cutoff:(981:ℕ)≤h)
  (hl:l≤h)(hu:h≤t)(hm:j≤ m)(hm':m≤h)(hk:3*k+m≤h)
  (hx:planeX F=5)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤16)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<Quintic.Catalog.charge peak (planeA F) (planeB F)*0x5af3107a4000:=by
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
 have hprice:=naR0 hi
 unfold rate
 gcongr
end Iris71.Geo.Radial.Quintic.Ternary.Wide.Catalog
end
end
