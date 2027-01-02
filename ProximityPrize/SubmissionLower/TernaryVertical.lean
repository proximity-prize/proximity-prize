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
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace a6D.d4Q.d32
set_option Elab.async false
set_option linter.all false
open Polynomial
open scoped Polynomial Classical
variable{K:Type*} [Field K]{L T den:(Polynomial K)}{d w j:ℕ}
set_option maxHeartbeats 1100000
/-- Divide in one variable and use the exact top degree on the first factor. -/
private lemma rGH{u v N:ℕ}{A B P:(Polynomial K)}(ha:A≠0)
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
private lemma rGC(hl:L≠0)(ht:T≠0)(hc:IsCoprime L T)
  (hl4:L.natDegree≤4)(ht5:T.natDegree≤5)
  (hu:L.natDegree=4∨T.natDegree=5)(hd:w+1+4≤d)
  {P:(Polynomial K)}(hp:P.natDegree≤d+4*(w+1)):
  ∃U V:(Polynomial K),U.natDegree≤d+4*w∧V.natDegree≤d-1+4*w∧P=L*U+T*V:=by
 rcases hu with h|h
 · obtain⟨U,V,h₁,h₂,h₃⟩:=rGH hl hc h ht5 (by omega) hp
   exact⟨U,V,by omega,by omega,h₃⟩
 obtain⟨V,U,h₁,h₂,h₃⟩:=rGH ht hc.symm h hl4 (by omega) hp
 exact⟨U,V,by omega,by omega,h₃.trans (add_comm ..)⟩
/-- The Y-polynomials at any fixed vertical level include the whole degree
interval. The statement permits applying a linear map before taking the span. -/
theorem rGA{V:Type*} [AddCommGroup V][Module K V]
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
  obtain⟨U,V,hU,hV,rfl⟩:=rGC hl ht hc hl4 ht5 hu hd hp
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
theorem rGB(hl:L≠0)(ht:T≠0)(hc:IsCoprime L T)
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
   apply rGA hl ht hc hl4 ht5 hu hd (LinearMap.id:(Polynomial K) →ₗ[K] (Polynomial K)) _ _ P
   · exact natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp hp)
   · exact fun m n hn hmn=>Submodule.subset_span ⟨m,n,hn,hmn,rfl⟩
/-- Select exactly the desired number of original indices. -/
private lemma rGG{ι V:Type*} [AddCommGroup V][Module K V]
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
theorem rGz(hl:L≠0)(ht:T≠0)(hc:IsCoprime L T)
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
  apply rGA hl ht hc hl4 ht5 hu hd q S hgen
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
 obtain⟨I,hI,hsub,k5r⟩:=rGG A f hn
 exact⟨I,hI,fun z hz=>(hA z).mp (hsub hz),k5r⟩
end a6D.d4Q.d32
noncomputable section
namespace a6D.d4Q.d32
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1200000
section
open Polynomial IsLocalization
open scoped nonZeroDivisors Polynomial
private theorem rGq{R K:Type*} [CommRing R][IsDomain R]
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
private def rGE{Ω:Type*} [Field Ω]{A B:ℕ}(f:Fin A→Fin B→Ω):
  MvPolynomial (Fin 2) Ω:=
 ∑a, ∑b,C (f a b)*(MvPolynomial.X 0^a.val*MvPolynomial.X 1^b.val)
private theorem rGF{Ω:Type*} [Field Ω]{A B:ℕ}(f:Fin A→Fin B→Ω)
  (h:rGE f=0):∀a b,f a b=0:=by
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
 simp only[rGE,coeff_sum,coeff_C_mul,X_pow_eq_monomial,monomial_mul,one_mul,
  coeff_monomial] at hc
 change (∑u, ∑v,f u v*if M u v=M a b then 1 else 0)=0 at hc
 simpa[hi,ite_and] using hc
private theorem rGs{Ω K:Type*} [Field Ω][Field K]{A B:ℕ}
  (κ:MvPolynomial (Fin 2) Ω →+* K)
  (L T:MvPolynomial (Fin 3) Ω)(f:Fin A→Fin B→Ω)(m n w:ℕ):
  let ρ:=(Polynomial.mapRingHom κ).comp (MvPolynomial.finSuccEquiv Ω 2).toRingHom
  ρ (∑a, ∑b,C (f a b) *
   (MvPolynomial.X 0^m*T^n*MvPolynomial.X 1^a.val*MvPolynomial.X 2^b.val*L^(w-n))) =
   κ (rGE f)•(Polynomial.X^m*ρ T^n*ρ L^(w-n)):=by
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
 simp only[rGE,map_sum,Finset.sum_mul,map_mul,map_pow,hc,h₀]
 refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=> ?_
 rw[show(1:Fin 3)=(0:Fin 2).succ from rfl,
   show(2:Fin 3)=(1:Fin 2).succ from rfl,h₁,h₁]
 ring
section
open scoped Polynomial
private theorem rGD{K ι:Type*} [Field K][Fintype ι]
  {M:ι→(Polynomial K)}{q:(Polynomial K)}
  (hi:LinearIndependent K (fun i=>Ideal.Quotient.mk (Ideal.span {q}) (M i)))
  (f:ι→K)(hd:q∣ ∑i,f i•M i):∀i,f i=0:=by
 apply Fintype.linearIndependent_iff.mp hi
 have hz:Ideal.Quotient.mkₐ K (Ideal.span {q}) (∑i,f i•M i)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
 simpa only[map_sum,map_smul,Ideal.Quotient.mkₐ_eq_mk] using hz
end
theorem d4U{Ω:Type*} [Field Ω]{L T den:MvPolynomial (Fin 3) Ω}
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
  apply rGq (show E L≠0 from (map_ne_zero_iff _ E.injective).mpr hl)
  intro D hL hT
  have hd (P:MvPolynomial (Fin 3) Ω) (h:D∣E P):E.symm D∣P:=by
   simpa using map_dvd E.symm h
  have h:=hcop _ (hd L hL) (hd T hT)
  rw[←MvPolynomial.natDegree_finSuccEquiv] at h
  exact(congrArg Polynomial.natDegree (E.apply_symm_apply D)).symm.trans h
 obtain⟨S,hS,hb,hi⟩:=
  rGz (K:=K) (L:=ρ L) (T:=ρ T) (d:=d) (w:=w) (j:=j) (den:=ρ den)
   (nonzero L hl) (nonzero T ht) hc
   (by rw[deg];exact hl4) (by rw[deg];exact ht5)
   (by rw[deg,deg];exact hu) hd (by rw[deg];exact hden)
 let e:=(Finset.equivFinOfCardEq hS).symm
 let I:=fun i=>(e i).val
 refine⟨I,fun i=>hb _ (e i).property,?_⟩
 intro A B f hf
 have hf':=map_dvd ρ hf
 rw[map_pow,map_sum] at hf'
 have hrel:ρ den^j∣ ∑i,κ (rGE (f i)) •
   (Polynomial.X^(I i).1*ρ T^(I i).2*ρ L^(w-(I i).2)):=by
  convert hf' using 1
  refine Finset.sum_congr rfl fun i _=> ?_
  exact(rGs κ L T (f i) _ _ _).symm
 have hzero:=rGD (hi.comp e e.injective) _ hrel
 intro i
 exact rGF _ (inj ((hzero i).trans (map_zero κ).symm))
end a6D.d4Q.d32
end
noncomputable section
open Finset Module
open scoped Classical
namespace aiS.Graph
open Polynomial
section Degrees
open MvPolynomial (degreeOf degreeOf_pow_le degreeOf_mul_le degreeOf_sum_le)
variable{σ k:Type} [Field k]
local notation "A" => MvPolynomial σ k
variable{D N Q:MvPolynomial σ k}{P:Polynomial (MvPolynomial σ k)}{j δ:ℕ}
private theorem u8F(x:σ){u B:ℕ}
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
/-- After restricting to a rational graph, project the j-th jet to its
cleared coefficient and then substitute the second tag. The lost dimension
is bounded by the price for a single *simultaneous* bivariate system. -/
theorem u8I{D N:MvPolynomial (Fin 3) k}{j δ p:ℕ}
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
   have hh:=(u8F x (hn x) (hb z x)).trans (hr x)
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
end aiS.Graph
end
noncomputable section
namespace ahk.Geo.ahm
open MvPolynomial abk.Geometry Module aiS.Graph
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "V₂" => MvPolynomial (Fin 2) Ω
private theorem u8E{x:Fin 2→Ω}{m j:ℕ}{f g:V₂}
  (hf:aeval x f≠0)(h:f^j*g∈afE x m):g∈afE x m:=by
 by_cases hg:g=0
 · simp[hg]
 have hn:f≠0:=fun he=>hf (by rw[he,map_zero])
 have ho:=Nat.eq_zero_of_not_pos (mt (ord_pos hn).mp hf)
 rw[kgJ (mul_ne_zero (pow_ne_zero _ hn) hg),ord_prod (pow_ne_zero _ hn) hg,
  ord_pow hn,ho,mul_zero,zero_add] at h
 exact(kgJ hg).mpr h
/-- The restriction to an entire jet layer is priced jointly. The order
assumption is on the uncleared numerator before cancelling the common factor. -/
theorem d4t{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {D N:V₃}{j δ p m:ℕ}{μ u s:ℚ}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (hD:D≠0)(hc:IsRelPrime D N)
  (P:V →ₗ[Ω] Polynomial V₃)(W:Submodule Ω V)
  (hp:∀z,(P z).natDegree≤j+δ)(hj:∀z, ∀i<j,aiS.Graph.jet D N i (P z)=0)
  (hW:∀z,z∈W↔ ∀i<j+1,aiS.Graph.jet D N i (P z)=0)
  (a b w r:Fin 3→ℕ)(hd:∀x,degreeOf x D≤w x)
  (hn:∀x,degreeOf x N≤degreeOf x D+a x)
  (hb:∀z x, ∀i≤δ,(P z).coeff (i+j)≠0 →
   degreeOf x ((P z).coeff (i+j))+(i+j)*a x≤b x)
  (hr:∀x,b x-j*a x+δ*degreeOf x D≤r x+j*degreeOf x D)(ha:r 1<p)
  (he:∀t∈Δ,Z₅ t 4=Z₅ t 3^p)(hy:∀t∈Δ,Y₂ t= ![Z₅ t 3,Z₅ t 0])
  (hreg:∀t∈Δ,aeval (d4o (Z₅ t)) D≠0)
  (hvan:∀z t,t∈Δ→aiS.Graph.clear D N δ (Polynomial.hasseDeriv j (P z))∈afE (d4o (Z₅ t)) m)
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:dQF Y₂ Δ μ)
  (hm:0≤μ)(hm':0< m)(hu:0≤u)(hl:u<1)
  (hs:μ*((1-s^2)*r 0)≤u*m)
  (hcut:aiS.aiR (r 0) ↑(r 1+p*r 2) m s (cost u) Δ.card u):
  (finrank Ω V:ℚ)≤finrank Ω W+ticket (r 0) (r 1+p*r 2) s:=by
 refine aiS.Graph.u8I hD hc P W hp hj hW a b w r hd hn hb hr ha
  (collapse p) (fun _ hf ht=>kcx hf ht)
  (fun f=> ∀t∈Δ,f∈afE (Y₂ t) m) ?_ ?_
 · intro z f hf t ht
   have ht':=hvan z t ht
   rw[hf] at ht'
   have ho:=kcz (he t ht) ht'
   rw[map_mul,map_pow] at ho
   rw[hy t ht]
   apply u8E _ ho
   rw[kcy (he t ht)]
   exact hreg t ht
 · intro U inst
   exact kg6 (d:=r 0) (e:=r 1+p*r 2) hi hprice hm hm' hu hl hs hcut U
end ahk.Geo.ahm
end
namespace ahk.Geo.ahm.ahl
namespace d32
def u8B(d w k j:ℕ):=min w (d+k)-2*j+(k-2*j)
def u8G(d w A B a b k j:ℕ):Fin 3→ℕ:=
 ![d+4*min w (d+k)+3*k-15*j,A+a*u8B d w k j,B+b*u8B d w k j]
end d32
def baG.u8C(q:baG)(i k j:ℕ):=
 d32.u8G (q.depth i) (q.agE i) (q.left i) (q.right i) q.a q.b k j
namespace d32
private theorem d4E{d w k j:ℕ}(hj:j≤k)(hd:k≤d)(hw:2*k≤w)
  (A a e:ℕ)(he:e≤a):
  A+a*min w (d+k)-j*(2*a)+(k-j)*e≤A+a*u8B d w k j+j*e:=by
 have h:=Nat.mul_le_mul_left (k-2*j) he
 have h':=Nat.mul_le_mul_left a (show 2*j≤ min w (d+k) by omega)
 have h'':=Nat.mul_le_mul_right e hj
 rw[show a*(2*j)=j*(2*a) by ring] at h'
 unfold u8B
 rw[Nat.mul_add a,Nat.mul_sub,show a*(2*j)=j*(2*a) by ring,
  Nat.sub_mul,show a*(k-2*j)=(k-2*j)*a by ring]
 rw[Nat.sub_mul] at h
 rw[show 2*j*e=j*e+j*e by ring] at h
 omega
open MvPolynomial
private theorem uEm{d w k j:ℕ}(hj:j≤k)(hd:k≤d)(hw:2*k≤w)
  (A B a b:ℕ)(den:Fin 3→ℕ)(he:3=den 0)
  (hb:∀x,den x≤divisor a b x)(x:Fin 3):
  af6 d (min w (d+k)) A B a b x-j*increment a b x+(k-j)*den x ≤
   u8G d w A B a b k j x+j*den x:=by
 fin_cases x
 · change d+4*min w (d+k)-j*9+(k-j)*den 0≤d+4*min w (d+k)+3*k-15*j+j*den 0
   rw[←he]
   omega
 · exact d4E hj hd hw A a _ (hb 1)
 · exact d4E hj hd hw B b _ (hb 2)
end d32
end ahk.Geo.ahm.ahl
noncomputable section
namespace ahk.Geo.ahm
open MvPolynomial abk.Geometry Module aiS.Graph
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
theorem u8H{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {D N:V₃}{k K₀ p:ℕ}{μ:ℚ}{m:ℕ→ℕ}{u s:ℕ→ℚ}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (hD:D≠0)(hc:IsRelPrime D N)
  (P:V →ₗ[Ω] Polynomial V₃)(hp:∀z,(P z).natDegree≤K₀)
  (hh:k≤K₀)(hend:∀z,(∀i<k+1,aiS.Graph.jet D N i (P z)=0)→ P z=0)
  (a b w:Fin 3→ℕ)(r:ℕ→Fin 3→ℕ)
  (hd:∀x,degreeOf x D≤w x)
  (hn:∀x,degreeOf x N≤degreeOf x D+a x)
  (hb:∀z x i,(P z).coeff i≠0→degreeOf x ((P z).coeff i)+i*a x≤b x)
  (hr:∀j≤k, ∀x,b x-j*a x+(K₀-j)*degreeOf x D≤r j x+j*degreeOf x D)
  (ha:∀j≤k,r j 1<p)
  (he:∀t∈Δ,Z₅ t 4=Z₅ t 3^p)(hy:∀t∈Δ,Y₂ t= ![Z₅ t 3,Z₅ t 0])
  (hreg:∀t∈Δ,aeval (d4o (Z₅ t)) D≠0)
  (hvan:∀j≤k, ∀z,(∀i<j,aiS.Graph.jet D N i (P z)=0)→ ∀t∈Δ,
   aiS.Graph.clear D N (K₀-j) (Polynomial.hasseDeriv j (P z)) ∈
    afE (d4o (Z₅ t)) (m j))
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:dQF Y₂ Δ μ)
  (hm:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*r j 0)≤u j*m j)
  (hcut:∀j≤k,aiS.aiR (r j 0) ↑(r j 1+p*r j 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  (finrank Ω (LinearMap.range P):ℚ)≤ ∑j∈Finset.range (k+1),
   ticket (r j 0) (r j 1+p*r j 2) (s j):=by
 refine aiS.Graph.d4s hD hc P hh hp hend _ ?_
 intro j hj U _ _ _ G hG hz W hW
 refine d4t (δ:=K₀-j) (p:=p) (m:=m j) (s:=s j) (u:=u j) hD hc G W ?_ hz hW a b w (r j) hd hn ?_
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
end ahk.Geo.ahm
end
noncomputable section
namespace ahk.Geo.ahm.ahl.d32
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
def rGJ(d w A B a b K₀ k p:ℕ)(s:ℕ→ℚ):=
 ∑j∈Finset.range (k+1),let r:=u8G d w A B a b K₀ j;
               ticket (r 0) (r 1+p*r 2) (s j)
theorem Data.d4B{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {den num L T:V₃}{p i τ t c n k K₀ d w A B a b:ℕ}{μ:ℚ}
  {m:ℕ→ℕ}{u s:ℕ→ℚ}{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (g:Data F H G a b L T den num)(hd3:3=degreeOf 0 den)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(hm:∀j≤k,t*i+c*j+τ*(m j-1)<n)
  (hcap:k≤K₀)(hd:K₀≤d)(hw:2*K₀≤w)
  (hfact:∀j≤k,(j.factorial:Ω)≠0)
  (Q:V →ₗ[Ω] R)(hq:∀v,d4n (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤K₀)
  (hon:∀v, ∃q,vertical F q=vertical F (Q v) ∧
   ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) (F^i*q) n)
  (ha:∀j≤k,A+a*u8B d w K₀ j<p)
  (he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:dQF Y₂ Δ μ)
  (hμ:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*(u8G d w A B a b K₀ j 0))≤u j*m j)
  (hend:∀v,(∀i<k+1,aiS.Graph.jet den num i (project L T (min w (d+K₀)) (Q v))=0)→project L T (min w (d+K₀)) (Q v)=0)
  (hcut:∀j≤k,let r:=u8G d w A B a b K₀ j;
           aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  let P:=(project L T (min w (d+K₀))).comp Q
  (finrank Ω (LinearMap.range P):ℚ)≤rGJ d w A B a b K₀ k p s:=by
 let P:=(project L T (min w (d+K₀))).comp Q
 have hp (v):(P v).natDegree≤K₀:=(d4y _ _ _ (Q v)).trans (hk v)
 refine u8H (p:=p) (s:=s) (u:=u) (m:=m) g.akE g.cop P hp hcap hend (increment a b)
  (af6 d (min w (d+K₀)) A B a b) (divisor a b) (u8G d w A B a b K₀)
  g.d4q g.d4w ?_ ?_ ha he hy (fun z hz=>g.regular _ (reg z hz)) ?_
  hi hprice hμ hm' hu hl hs hcut
 · intro v x l
   simpa only[P,LinearMap.comp_apply,d4p,Nat.add_zero,Nat.zero_add] using
    d4x (j:=0) (δ:=K₀) (hq v) (by simpa using hk v) g.d4v g.d4F x l
 · intro j hj x
   exact uEm (hj.trans hcap) hd hw A B a b (fun y=>degreeOf y den) hd3 g.d4q x
 intro j hj v hjets z hz
 have hk':degreeOf 2 (Q v)≤0+K₀:=by simpa using hk v
 obtain⟨M,hM⟩:=g.divides (j:=0) (δ:=K₀) (k:=j) (hq v) hk'
  (by simpa only[P,LinearMap.comp_apply,d4p,Nat.add_zero] using hjets)
 have hscale:=d4z (j:=0) (δ:=K₀) (hq v) hk' g.aGe g.root
 simp only[d4p,Nat.add_zero] at hscale
 obtain⟨q,heq,hwq⟩:=hon v
 rw[←heq] at hscale hM
 exact law.d4A (reg z hz) (tag z hz) ht hc (hwq z hz) (hm j hj)
  (le_max_left (degreeOf 2 q) K₀) hM ((hj.trans hcap).trans (le_max_right _ _))
  (hfact j hj) g.akE g.aGe ((hp v).trans (Nat.add_sub_of_le (hj.trans hcap)).symm.le)
  (le_min (by omega) (by omega):2*j≤ min w (d+K₀)) g.graph hscale
end
section
structure d4R(q:baG) (i τ t c n p M:ℕ) (μ:ℚ) where
 k:ℕ
 m:ℕ→ℕ
 u:ℕ→ℚ
 s:ℕ→ℚ
 hd:k≤q.depth i
 hw:2*k≤q.agE i
 hx:∀j≤k,(j.factorial:Ω)≠0
 ht:∀j≤k,t*i+c*j+τ*(m j-1)<n
 ha:∀j≤k,q.u8C i (limit q i) j 1<p
 hm:∀j≤k,0< m j
 hu:∀j≤k,0≤u j
 hl:∀j≤k,u j<1
 hs:∀j≤k,μ*((1-(s j)^2)*(q.u8C i (limit q i) j 0))≤u j*m j
 cut:∀j≤k,let r:=q.u8C i (limit q i) j;
  aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k:ℕ}
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def d4R.pay(r:d4R q i τ t c n p M μ):=
 rGJ (q.depth i) (q.agE i) (q.left i) (q.right i) q.a q.b (limit q i) r.k p r.s
end
section
structure nm8(q:baG) (i τ t c cut p M R₀:ℕ) (μ:ℚ) (B:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤B j m
 rows:∀n,start i τ t cut≤n→ ∃r:d4R q i τ t c (n+1) p M μ,
  r.k=min (limit q i) ((n-start i τ t cut)/c)∧r.pay≤residual q i τ t c cut R₀ n B
end
section
def d49(q:baG)(i j k:ℕ):ℕ:=
 if j≤k∧q.agE i-2*k+4≤q.depth i-k then
  min (3*j) (q.depth i-k+4*(q.agE i-2*k)+1)*(q.A-q.a*i)*(q.B-q.b*i)
 else 0
def aqm(q:baG)(i j:ℕ):ℕ:=
 ∑k∈range (limit q i+1),d49 q i j k
def aln(q:baG)(I₀:ℕ):ℕ:=
 ∑i∈range I₀, ∑j∈range (limit q 0),aqm q i (j+1)
def d4P(L T den:V₃):Prop:=
 3=degreeOf 0 den ∧
 ∀{d w j:ℕ},w+4≤d →
  ∃I:Fin (min (3*j) (d+4*w+1))→ℕ×ℕ,
   (∀i,(I i).2≤w∧(I i).1+(I i).2≤d) ∧
   ∀A B:ℕ, ∀f:Fin (min (3*j) (d+4*w+1))→Fin A→Fin B→Ω,
    den^j∣ ∑i, ∑a, ∑b,C (f i a b) *
     (MvPolynomial.X 0^(I i).1*T^(I i).2*MvPolynomial.X 1^a.val*MvPolynomial.X 2^b.val*L^(w-(I i).2)) →
    ∀i a b,f i a b=0
variable{q:baG}{i j k m A B:ℕ}{L T den num:V₃}
def d35(q:baG)(i:ℕ):=min (q.agE i) (q.depth i+limit q i)
def powers(I:Fin m→ℕ×ℕ)(k:ℕ)(z:Fin m)(a:Fin A)(b:Fin B):kbU:=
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
theorem d74(L T:V₃)(I:Fin m→ℕ×ℕ)(k U:ℕ)
  (f:Fin m→Fin A→Fin B→Ω):
  (project L T U (block I k A B f)).coeff k =
   ∑z, ∑a, ∑b,C (f z a b)*(MvPolynomial.X 0^(I z).1*T^(I z).2*MvPolynomial.X 1^a.val *
    MvPolynomial.X 2^b.val*L^(U-2*k-(I z).2)):=by
 change (project L T U (∑z, ∑a, ∑b,monomial (powers I k z a b) (f z a b))).coeff k=_
 simp only[map_sum,Polynomial.finsetSum_coeff]
 refine sum_congr rfl fun z _=>sum_congr rfl fun a _=>sum_congr rfl fun b _=> ?_
 rw[keP]
 change (Polynomial.C (C (f z a b)*(MvPolynomial.X 0^(I z).1*T^(I z).2*MvPolynomial.X 1^a.val *
    MvPolynomial.X 2^b.val*L^(U-((I z).2+2*k))))*Polynomial.X^k).coeff k=_
 rw[Polynomial.coeff_C_mul_X_pow,if_pos rfl,add_comm (I z).2, ←Nat.sub_sub]
theorem d76(I:Fin m→ℕ×ℕ)(k:ℕ)
  (hI:∀z,(I z).2+2*k+q.y*i≤q.dQT∧(I z).1+(I z).2+k+q.x*i≤q.dQS)
  (f:Fin m→Fin (q.A-q.a*i)→Fin (q.B-q.b*i)→Ω):
  block I k _ _ f∈bcq q i (k+1):=by
 change (∑z, ∑a, ∑b,monomial (powers I k z a b) (f z a b))∈bcq q i (k+1)
 apply Submodule.sum_mem
 intro z _
 apply Submodule.sum_mem
 intro a _
 apply Submodule.sum_mem
 intro b _
 constructor
 · apply keO
   change (I z).1+(I z).2+k+q.x*i+0≤q.dQS ∧
    (I z).2+2*k+q.y*i+2*0≤q.dQT∧a.val+q.a*i<q.A∧b.val+q.b*i<q.B
   have:=hI z
   omega
 apply(mem_restrictSupport_iff Ω).mpr
 intro e he
 rw[mem_singleton.mp (support_monomial_subset he)]
 exact Nat.lt_succ_self k
theorem d75(hp:d4P L T den)(q:baG)(i j k:ℕ)(hj:0<j)(hk:k≤limit q i):
  ∃V:System,V≤bcq q i (k+1)∧d49 q i j k≤finrank Ω V ∧
   (∀v∈V,den^j∣(project L T (d35 q i) v).coeff k→v=0):=by
 by_cases h:j≤k∧q.agE i-2*k+4≤q.depth i-k
 · obtain⟨I,hI,hf⟩:=hp.2 (j:=j) h.2
   let Φ:=block I k (q.A-q.a*i) (q.B-q.b*i)
   have hsize:d35 q i=q.agE i:=by unfold d35;omega
   have elim:∀f,den^j∣(project L T (d35 q i) (Φ f)).coeff k→f=0:=by
    intro f hdiv
    rw[hsize,show Φ f=block I k _ _ f from rfl,d74] at hdiv
    funext z a b
    exact hf _ _ f hdiv z a b
   have hinj:Function.Injective Φ:=by
    apply(injective_iff_map_eq_zero Φ).mpr
    intro f he
    exact elim f (by rw[he,map_zero,Polynomial.coeff_zero];exact dvd_zero _)
   refine⟨LinearMap.range Φ,?_,?_,?_⟩
   · rintro _ ⟨f,rfl⟩
     apply d76
     intro z
     have:=hI z
     unfold limit baG.depth baG.agE at *
     omega
   · rw[d49,if_pos h,LinearMap.finrank_range_of_inj hinj]
     rw[Module.finrank_pi_fintype,Module.finrank_pi_fintype,Module.finrank_pi]
     simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
     exact le_of_eq (by ring)
   · rintro _ ⟨f,rfl⟩ hd
     rw[elim f hd,map_zero]
 refine⟨⊥,bot_le,by simp[d49,h],?_⟩
 intro v hv _
 simpa only[Submodule.mem_bot] using hv
theorem d8e{v:R}(hv:v∈bcq q i k)(L T:V₃)(U:ℕ):
  (project L T U v).coeff k=0:=by
 by_cases h:v=0
 · rw[h,map_zero,Polynomial.coeff_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt
  ((d4y ..).trans_lt (bct h hv))
theorem d79(q:baG)(i:ℕ)(h:j≤k):bcq q i j≤bcq q i k:=by
 intro v hv
 refine⟨hv.1,(mem_restrictSupport_iff Ω).mpr ?_⟩
 intro e he
 exact lt_of_lt_of_le ((mem_restrictSupport_iff Ω).mp hv.2 he) h
abbrev d77(den num:V₃):=
 Polynomial.C den*Polynomial.X-Polynomial.C num
theorem d8i{P:Polynomial V₃}(hn:den≠0)
  (hp:P.natDegree≤k)(hv:d77 den num^j∣P):
  den^j∣P.coeff k:=by
 rcases lt_or_eq_of_le hp with h|h
 · rw[Polynomial.coeff_eq_zero_of_natDegree_lt h]
   exact dvd_zero _
 rw[←h]
 change den^j∣P.leadingCoeff
 obtain⟨Q,rfl⟩:=hv
 rw[Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_pow,
  d77,Polynomial.leadingCoeff_sub_of_degree_lt
   (Polynomial.degree_C_lt_degree_C_mul_X hn),Polynomial.leadingCoeff_C_mul_X]
 exact dvd_mul_right _ _
lemma d8b(v:R)(hv:v∈bin q i 0):v∈bcq q i (limit q i+1):=by
 refine⟨hv,(mem_restrictSupport_iff Ω).mpr ?_⟩
 intro e he
 have ha:=bbc.mp hv e he
 change e 2<limit q i+1
 unfold limit baG.depth baG.agE
 unfold allowed at ha
 omega
lemma d8g(hp:d4P L T den)(hn:den≠0)
  (num:V₃)(q:baG)(i j:ℕ)(hj:0<j)
  (N:ℕ)(hN:N≤limit q i+1):
  ∃E:System,E≤bcq q i (max j N)∧bcq q i j≤E ∧
   finrank Ω (bcq q i j) + ∑k∈range N,d49 q i j k≤finrank Ω E ∧
   (∀v∈E,d77 den num^j∣project L T (d35 q i) v→v∈bcq q i j):=by
 induction N with
 | zero=>
  refine⟨bcq q i j,d79 q i (le_max_left ..),le_rfl, ?_,fun v hv _=>hv⟩
  simp
 | succ k ih=>
  obtain⟨E,hE,hsmall,hsize,hh⟩:=ih (by omega)
  rw[sum_range_succ]
  by_cases h:k<j
  · refine⟨E,hE.trans (d79 q i (by omega)),hsmall, ?_,hh⟩
    simpa[d49,not_le.mpr h] using hsize
  have hlow:E≤bcq q i k:=by rwa[max_eq_right (by omega:j≤k)] at hE
  obtain⟨V,hV,hgain,helim⟩:=d75 hp q i j k hj (by omega)
  have hEV:E⊔V≤bcq q i (k+1):=
   sup_le (hlow.trans (d79 q i (Nat.le_succ k))) hV
  have finE:=Submodule.finiteDimensional_of_le hlow
  have finV:=Submodule.finiteDimensional_of_le hV
  have hd:E⊓V= ⊥ := by
   apply le_bot_iff.mp
   intro v hv
   rw[Submodule.mem_bot]
   exact helim v hv.2 (by rw[d8e (hlow hv.1)];exact dvd_zero _)
  refine⟨E⊔V,hEV.trans (d79 q i (le_max_right ..)),hsmall.trans le_sup_left,?_,?_⟩
  · have hr:=Submodule.finrank_sup_add_finrank_inf_eq E V
    rw[hd,finrank_bot,add_zero] at hr
    omega
  intro v hv hdiv
  have hdeg:degreeOf 2 v≤k:=(d8a (hEV hv)).2
  have ht:=d8i hn ((d4y ..).trans hdeg) hdiv
  obtain⟨u,hu,w,hw,rfl⟩:=Submodule.mem_sup.mp hv
  rw[map_add,Polynomial.coeff_add,d8e (hlow hu),zero_add] at ht
  have hz:=helim w hw ht
  rw[hz,add_zero] at hdiv ⊢
  exact hh u hu hdiv
lemma d8f(hp:d4P L T den)(hn:den≠0)
  (num:V₃)(q:baG)(i j:ℕ)(hj:0<j):
  ∃E:System,E≤bin q i 0∧bcq q i j≤E ∧
   finrank Ω (bcq q i j)+aqm q i j≤finrank Ω E ∧
   (∀v∈E,d77 den num^j∣project L T (d35 q i) v→v∈bcq q i j):=by
 obtain⟨E,hE,hsmall,hsize,hh⟩:=d8g hp hn num q i j hj (limit q i+1) le_rfl
 exact⟨E,hE.trans inf_le_left,hsmall,hsize,hh⟩
end
section
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
section
variable{P:Ideal R}{L T den num:V₃}{A B d₀ w₀ d:ℕ}{U:System}
def dZE(q:baG)(i j:ℕ):ℚ:=aha q i j-aqm q i j
theorem Data.d8d(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  {q:baG}{i:ℕ}{v:R}(hv:v∈bin q i 0)(hf:F∣v):
  project L T (d35 q i) v=0:=by
 have hq:=d8a (d8b _ hv)
 have eq:=d4z (j:=0) (δ:=limit q i) hq.1 (by simpa using hq.2) g.aGe g.root
 have hz:vertical F v=0:=by
  obtain⟨u,rfl⟩:=hf
  have hzero:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  rw[map_mul,bcm _ law.free,hzero,map_zero,zero_mul]
 rw[hz,Polynomial.zero_comp,mul_zero] at eq
 simp only[d4p,Nat.add_zero] at eq
 exact(Polynomial.map_eq_zero_iff (IsFractionRing.injective V₃ Scalar)).mp
  ((Polynomial.map_eq_zero_iff (AdjoinRoot.of (plane F)).injective).mp eq)
theorem Data.agE(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hp:d4P L T den)(A B d₀ w₀ i j:ℕ)(hj:0<j):
  let q:=dRf F A B d₀ w₀
  let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
  ∃E:System,E≤bin q i 0 ∧
   (∀v∈E,d77 den num^j∣project L T (d35 q i) v→v∈bcq q i j) ∧
   E⊓times F V= ⊥ ∧ E⊔times F V≤bin q i 0 ∧
   (finrank Ω (bin q i 0):ℚ)≤finrank Ω ↥(E⊔times F V)+dZE q i j:=by
 let q:=dRf F A B d₀ w₀
 let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
 obtain⟨E,hE,_,hsize,hh⟩:=d8f hp g.akE num q i j hj
 have finE:=Submodule.finiteDimensional_of_le hE
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin q i j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(d8c l).mpr hQ,mul_left_comm ..⟩
 have h₁:E⊔times F V≤bin q i 0:=
  sup_le hE (h₀.trans (le_sup_right.trans_eq (anw q i j)))
 have h₇:E⊓times F V= ⊥ := by
  apply le_bot_iff.mp
  intro v hv
  have hF:F∣v:=by
   obtain⟨w,_,hw⟩:=hv.2
   exact⟨w,hw.symm⟩
  have hlow:=hh v hv.1 (by rw[Data.d8d g law (hE hv.1) hF];exact dvd_zero _)
  exact(le_of_eq (bcp q i j (bin q i j))) (show v∈_ from ⟨hlow,h₀ hv.2⟩)
 refine⟨E,hE,hh,h₇,h₁,?_⟩
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq E (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (bcq q i j)
  (times (MvPolynomial.X 2^j) (bin q i j))
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[h₇,finrank_bot,add_zero,bcx law.prime.ne_zero] at h₅
 rw[bcp,finrank_bot,add_zero,anw,bcx hw] at h₆
 have h₈:finrank Ω V=finrank Ω (bin q (i+1) j):=bcx hw _
 have hdim:finrank Ω (bin q i 0)+finrank Ω (bin q (i+1) j)+aqm q i j ≤
   finrank Ω ↥(E⊔times F V)+finrank Ω (bin q i j):=by omega
 have hr:=Nat.cast_le (α:=ℚ) |>.mpr hdim
 simp only[Nat.cast_add] at hr
 change (finrank Ω (bin q i 0):ℚ)≤finrank Ω ↥(E⊔times F V)+dZE q i j
 unfold dZE aha
 linarith only[hr]
theorem Data.rGy(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hp:d4P L T den)(A B d₀ w₀ i k:ℕ):
  0≤dZE (dRf F A B d₀ w₀) i (k+1):=by
 obtain⟨E,_,_,_,h₁,hr⟩:=Data.agE g law l hp A B d₀ w₀ i (k+1) (by omega)
 have hf:=Submodule.finiteDimensional_of_le h₁
 have h₂:=Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono h₁)
 exact nonneg_of_le_add_right (h₂.trans hr)
theorem Data.d8k(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hp:d4P L T den)
  (hu:U≤bin (dRf F A B d₀ w₀) 0 0)(i k:ℕ)(M:ℚ)
  (ad3:∀(S:System)[Module.Finite Ω S],S≤bbj U F i →
   ∀Q:S →ₗ[Ω] R,(∀v,Q v∈bcq (dRf F A B d₀ w₀) i (limit (dRf F A B d₀ w₀) i+1)) →
   (∀v:S,vertical F (v:R)=vertical F (Q v)) →
   (∀v:S,(∀j<k+1,aiS.Graph.jet den num j
     (project L T (d35 (dRf F A B d₀ w₀) i) (Q v))=0) →
    project L T (d35 (dRf F A B d₀ w₀) i) (Q v)=0) →
   (finrank Ω S:ℚ)≤finrank Ω (bbj U F (i+1))+M):
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   dZE (dRf F A B d₀ w₀) i (k+1)+M:=by
 let q:=dRf F A B d₀ w₀
 let V:=times (MvPolynomial.X 2^(k+1)) (bin q (i+1) (k+1))
 obtain⟨E,hE,hred,hd,hsub,hr⟩:=Data.agE g law l hp A B d₀ w₀ i (k+1) (by omega)
 let S:=(E⊔times F V)⊓bbj U F i
 have hi:=d4V l hu i
 have hu₀:=Submodule.finiteDimensional_of_le hi
 have hu₁:=Submodule.finiteDimensional_of_le (d4V l hu (i+1))
 have finE:=Submodule.finiteDimensional_of_le hE
 have h₁:(E⊔times F V)⊔bbj U F i≤bin q i 0:=sup_le hsub hi
 have h₂:=Submodule.finrank_mono h₁
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq (E⊔times F V) (bbj U F i)
 obtain⟨Q,hQ⟩:=take_left _ _ S hd inf_le_left
 have h₃:=ad3 S inf_le_right Q (fun v=>d8b _ (hE (hQ v).1))
  (fun v=>d8j law (hQ v).2) (by
   intro v hz
   have hdiv:=aiS.Graph.factor (P:=project L T (d35 q i) (Q v))
    (j:=k+1) g.akE g.cop hz
   have hsmall:=hred _ (hQ v).1 hdiv
   exact aiS.Graph.d78
    ((d4y ..).trans (d8a hsmall).2) hz)
 have hdim:finrank Ω ↥(E⊔times F V)+finrank Ω (bbj U F i) ≤
   finrank Ω (bin q i 0)+finrank Ω S:=by
  dsimp only[S]
  omega
 have hc:=Nat.cast_le (α:=ℚ) |>.mpr hdim
 simp only[Nat.cast_add] at hc
 change (finrank Ω (bin q i 0):ℚ)≤finrank Ω ↥(E⊔times F V)+dZE q i (k+1) at hr
 change (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   dZE q i (k+1)+M
 linarith only[hr,hc,h₃]
end
section
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k:ℕ}
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
theorem Data.d4Y(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hp:d4P L T den)(reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v n)
  (r:d4R (dRf F A B d₀ w₀) i τ t c n p Δ.card μ):
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   dZE (dRf F A B d₀ w₀) i (r.k+1)+r.pay:=by
 have hfin:=Submodule.finiteDimensional_of_le (d4V l hU (i+1))
 refine Data.d8k g law l hp hU i r.k r.pay ?_
 intro S inst hs Q hq hv hdone
 have hd:=fun v=>(d8a (hq v)).1
 have hk:=fun v=>(d8a (hq v)).2
 let q:=dRf F A B d₀ w₀
 have hlim:r.k≤limit q i:=le_min r.hd (by have:=r.hw;change 2*r.k≤q.agE i at this;omega)
 have hcap:2*limit q i≤q.agE i:=by unfold limit;omega
 have hproj:=Data.d4B g hp.1 law reg tag ht hc r.ht hlim (min_le_left ..) hcap r.hx Q hd hk
  (fun v=>⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs hdone r.cut
 have hker:=Nat.cast_le (α:=ℚ) |>.mpr (g.d8v law S hs Q hd hk hv)
 rw[Nat.cast_add] at hker
 exact hker.trans (add_le_add (le_refl _) hproj)
end
end
section
def rGv(q:baG)(i a c n:ℕ):=
 aNd 0 a n 0 (aha q i 0)+dZz a c (limit q i) n (fun j=>dZE q i (j+1))
lemma dZF{q:baG}{i a c n:ℕ}(hpos:∀j,0≤dZE q i (j+1))(h:n<a):
  aha q i 0≤rGv q i a c n:=by
 unfold rGv
 have h₁:=dZB (N:=limit q i) (x:=fun j=>dZE q i (j+1))
  (fun j _=>hpos j) a c n
 exact le_add_of_le_of_nonneg (by simp[aNd,h]) h₁
lemma dZG{q:baG}{i a c n:ℕ}(hpos:∀j,0≤dZE q i (j+1))(hc:0<c)(h:a≤n):
  dZE q i (min (limit q i) ((n-a)/c)+1)≤rGv q i a c n:=by
 unfold rGv
 refine le_add_of_nonneg_of_le (dZH (dZM ..) ..) ?_
 by_cases h₀:limit q i≤(n-a)/c
 · rw[min_eq_left h₀,dZE,dZL q i _ le_rfl]
   refine le_trans (sub_le_self _ (Nat.cast_nonneg _)) ?_
   exact dZB (fun j _=>hpos j) _ _ _
 rw[min_eq_right (le_of_not_ge h₀)]
 refine dZA (fun j _=>hpos j) (lt_of_not_ge h₀) ?_ ?_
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
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def rGu(q:baG)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 rGv q i (start i τ t cut) c n+residual q i τ t c cut R₀ n B
theorem Data.d4X(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hp:d4P L T den)(reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,nm8 (dRf F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)):
  (finrank Ω U:ℚ)≤ ∑i∈range I₀,rGu (dRf F A B d₀ w₀) i τ t c cut R₀ n (b i):=by
 have hs:=le_bot_iff.mp ((d4V l hU I₀).trans_eq hend)
 let rank:=fun i=>(finrank Ω (bbj U F i):ℚ)
 have ht₀:(finrank Ω U:ℚ)= ∑i∈range I₀,(rank i-rank (i+1)):=by
  rw[sum_range_sub']
  unfold rank
  rw[d4W,hs,finrank_bot,Nat.cast_zero,sub_zero]
 rw[ht₀]
 apply sum_le_sum
 intro i hi'
 have pr:=hpay i (mem_range.mp hi')
 unfold rGu
 by_cases h:n<start i τ t cut
 · refine(d4S law l hU i).trans (le_add_of_le_of_nonneg (dZF (Data.rGy g law l hp A B d₀ w₀ i) h) ?_)
   exact sum_nonneg fun j hj=>
    dZB (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
 obtain⟨r,hk',hr⟩:=pr.rows n (le_of_not_gt h)
 refine(Data.d4Y g law l hp reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
 rw[hk']
 exact dZG (Data.rGy g law l hp A B d₀ w₀ i) hc₀ (le_of_not_gt h)
end
section
lemma rGw{q:baG}{i τ t c cut p M R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℚ}
  (hpos:∀j,0≤dZE q i (j+1))
  (pr:nm8 q i τ t c cut p M R₀ μ b)(H₀:ℕ):
  (∑n∈range H₀,rGu q i τ t c cut R₀ n b) ≤
   (start i τ t cut:ℚ)*aha q i 0 +
   c*(∑j∈range (limit q 0),dZE q i (j+1))+τ*volume q i R₀ b:=by
 have hlim:limit q i≤limit q 0:=by unfold limit baG.depth baG.agE;omega
 unfold rGu rGv residual volume
 rw[sum_add_distrib,sum_add_distrib]
 refine add_le_add (add_le_add (dZI (dZM ..) ..) ?_) ?_
 · refine(dZC (x:=fun j=>dZE q i (j+1)) (N:=limit q i)
    (fun j _=>hpos j) _ _ _).trans ?_
   exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono hlim) (fun j _ _=>hpos j)) (Nat.cast_nonneg _)
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>
  dZC (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
end
section
lemma rGx{q:baG}{τ t c cut p M I₀ R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℕ→ℚ}
  (hpos:∀i j,0≤dZE q i (j+1))
  (pr:∀i<I₀,nm8 q i τ t c cut p M R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀, ∑i∈range I₀,rGu q i τ t c cut R₀ n (b i)) ≤
   aav q τ t c cut I₀ R₀ b-(c:ℚ)*aln q I₀:=by
 rw[sum_comm]
 refine(sum_le_sum (fun i hi=>rGw (hpos i) (pr i (mem_range.mp hi)) H₀)).trans ?_
 unfold aav start aln
 simp only[dZE,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,add_mul,sum_sub_distrib,
  sum_add_distrib,mul_assoc,←mul_sum]
 rw[mul_sub, ←add_sub_assoc,sub_add_eq_add_sub]
 apply sub_le_sub_right
 refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
 · exact mul_le_mul_of_nonneg_left (dZO ..) (Nat.cast_nonneg _)
 · exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
 rw[sum_comm]
 exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _=>tail_sum ..) (Nat.cast_nonneg _)
theorem rGI{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {d A B τ t c p d₀ w₀ cut R₀ I₀:ℕ}{μ:ℚ}{P:Ideal R}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d){L T den num:V₃}
  (g:Data F H G (bbf F) (bbg F) L T den num)(hp:d4P L T den)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hY:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,nm8 (dRf F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀,(finrank Ω (U n):ℚ))≤aav (dRf F A B d₀ w₀) τ t c cut I₀ R₀ b-(c:ℚ)*aln (dRf F A B d₀ w₀) I₀:=by
 refine le_trans (sum_le_sum ?_) (rGx (Data.rGy g law l hp A B d₀ w₀) hpay H₀)
 intro n _
 exact Data.d4X g law l hp reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay
end
section
theorem nnc{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {d A B τ t c p d₀ w₀ cut R₀ I₀:ℕ}{μ:ℚ}{P:Ideal R}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d){L T den num:V₃}
  (g:Data F H G (bbf F) (bbg F) L T den num)(hx:bbh F=5)(hy:bbi F=1)(hden:3=degreeOf 0 den)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hY:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,nm8 (dRf F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀,(finrank Ω (U n):ℚ))≤aav (dRf F A B d₀ w₀) τ t c cut I₀ R₀ b-(c:ℚ)*aln (dRf F A B d₀ w₀) I₀:=by
 obtain⟨htop,hcop,hfull⟩:=g.d4T l hx hy
 have hp:d4P L T den:=by
  refine⟨hden,?_⟩
  intro d w j hd
  exact a6D.d4Q.d32.d4U (d:=d) (w:=w) (j:=j) (den:=den) g.aGe htop hcop
   (g.d4v 0) (g.d4F 0) hfull hd hden.le
 exact rGI law l g hp reg tag hc₀ ht hc he hY hi hprice hμ U hU hon hend b hpay H₀
end
end ahk.Geo.ahm.ahl.d32
end
