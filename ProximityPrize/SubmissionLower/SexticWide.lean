-- Restored from the verified 71.17 sextic pivot geometry.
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
import ProximityPrize.SubmissionLower.SparseRootLane
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
namespace a6D.t4q
open Polynomial
open scoped Polynomial Classical
variable{K:Type*} [Field K]{L T den:(Polynomial K)}{d w j:ℕ}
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
  (hl4:L.natDegree≤5)(ht5:T.natDegree≤6)
  (hu:L.natDegree=5∨T.natDegree=6)(hd:w+1+5≤d)
  {P:(Polynomial K)}(hp:P.natDegree≤d+5*(w+1)):
  ∃U V:(Polynomial K),U.natDegree≤d+5*w∧V.natDegree≤d-1+5*w∧P=L*U+T*V:=by
 rcases hu with h|h
 · obtain⟨U,V,h₁,h₂,h₃⟩:=rGH hl hc h ht5 (by omega) hp
   exact⟨U,V,by omega,by omega,h₃⟩
 obtain⟨V,U,h₁,h₂,h₃⟩:=rGH ht hc.symm h hl4 (by omega) hp
 exact⟨U,V,by omega,by omega,h₃.trans (add_comm ..)⟩
/-- The Y-polynomials at any fixed vertical level include the whole degree
interval. The statement permits applying a linear map before taking the span. -/
theorem rGA{V:Type*} [AddCommGroup V][Module K V]
  (hl:L≠0)(ht:T≠0)(hc:IsCoprime L T)
  (hl4:L.natDegree≤5)(ht5:T.natDegree≤6)
  (hu:L.natDegree=5∨T.natDegree=6)(hd:w+5≤d)
  (q:(Polynomial K) →ₗ[K] V)(S:Submodule K V)
  (hgen:∀m n:ℕ,n≤w→m+n≤d→ q (Polynomial.X^m*T^n*L^(w-n))∈S)
  (P:(Polynomial K))(hp:P.natDegree≤d+5*w):q P∈S:=by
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
  (hl4:L.natDegree≤5)(ht5:T.natDegree≤6)
  (hu:L.natDegree=5∨T.natDegree=6)(hd:w+5≤d):
  Submodule.span K {P:(Polynomial K) | ∃m n:ℕ,n≤w∧m+n≤d∧P=Polynomial.X^m*T^n*L^(w-n)} =
   degreeLE K (↑(d+5*w):WithBot ℕ):=by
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
  (hl4:L.natDegree≤5)(ht5:T.natDegree≤6)
  (hu:L.natDegree=5∨T.natDegree=6)(hd:w+5≤d)
  (hden:3≤den.natDegree):
  ∃I:Finset (ℕ×ℕ),I.card=min (3*j) (d+5*w+1) ∧
   (∀z∈I,z.2≤w∧z.1+z.2≤d) ∧
   LinearIndependent K (fun z:I=>Ideal.Quotient.mk (Ideal.span {den^j})
    (Polynomial.X^z.val.1*T^z.val.2*L^(w-z.val.2))):=by
 let n:=min (3*j) (d+5*w+1)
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
end a6D.t4q
noncomputable section
namespace a6D.t4q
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
  (hl4:degreeOf 0 L≤5)(ht5:degreeOf 0 T≤6)
  (hu:degreeOf 0 L=5∨degreeOf 0 T=6)(hd:w+5≤d)
  (hden:3≤degreeOf 0 den):
  ∃I:Fin (min (3*j) (d+5*w+1))→ℕ×ℕ,
   (∀i,(I i).2≤w∧(I i).1+(I i).2≤d) ∧
   ∀A B:ℕ, ∀f:Fin (min (3*j) (d+5*w+1))→Fin A→Fin B→Ω,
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
end a6D.t4q
end
noncomputable section
namespace ahk.Geo.ahm.dRh
set_option backward.isDefEq.respectTransparency false
section
open MvPolynomial
open scoped Classical
/-- A rational presentation over the three base coordinates must retain the full
plane width. Cancelling a common divisor cannot decrease that width. -/
private theorem rGr{k E:Type} [Field k][Field E]
  (b:Fin 3→Fin 5)(hb:Function.Injective b)(hzero:b 0=0)
  (hskip:∀i,b i≠1∧b i≠2)
  (p:MvPolynomial (Fin 5) k →+* E)
  (hbase:∀A:MvPolynomial (Fin 3) k,A≠0→p (rename b A)≠0)
  (amP:∀Q,degreeOf 2 Q=0→Q≠0→p Q=0 →
   6≤Q.support.sup (fun m=>m 0+m 1+m 2))
  {L T:MvPolynomial (Fin 3) k}
  (hL:L≠0)
  (hr:p (rename b L)*p (MvPolynomial.X 1)=p (rename b T))
  (hl:degreeOf 0 L≤5)(ht:degreeOf 0 T≤6):
  T≠0∧(∀D,D∣L→D∣T→degreeOf 0 D=0) ∧
   (degreeOf 0 L=5∨degreeOf 0 T=6):=by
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
   6≤ max (degreeOf 0 A+1) (degreeOf 0 B):=by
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
  refine(amP _ hfree hn hz).trans (Finset.sup_le ?_)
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
open Gauss MvPolynomial abk.Geometry baw.baA
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{P:Ideal R}{F:R}{H:Flow.Raw}{G:Root F}
 [Fact (Irreducible (plane F))]{L T den num:V₃}{d:ℕ}
/-- The two coefficients are coprime in the horizontal variable, and one
of them attains its full degree. Seed-only common factors are allowed. -/
theorem Data.d4T(g:Data F H G (bbf F) (bbg F) L T den num)
  (l:baC P F d)(hx:bbh F=6)(hy:bbi F=1):
  T≠0∧(∀D,D∣L→D∣T→degreeOf 0 D=0) ∧
   (degreeOf 0 L=5∨degreeOf 0 T=6):=by
 refine rGr kb3 aEo rfl (by decide) (residue F) ?_ ?_
  g.aGe ?_ (g.d4v 0) (g.d4F 0)
 · intro A ha
   rw[kfM]
   exact kdQ ha
 · intro Q hfree hn hz
   change 6≤bbh Q
   have hf:=aJ2 l.prime l.free (by omega:0<bbi F) hfree hz
   exact hx.ge.trans (Flow.rGK hf hn)
 · have he:residue F (MvPolynomial.X 1)=AdjoinRoot.root (plane F):=by
    change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1))=_
    rw[kfh]
    rfl
   rw[kfM,kfM,he]
   exact g.root
end
end ahk.Geo.ahm.dRh
end
noncomputable section
namespace aiS.Graph
open Polynomial Module Finset
open scoped Polynomial
section Filtration
variable{k R V:Type} [Field k][CommRing R][IsDomain R][IsGCDMonoid R][Algebra k R]
variable[AddCommGroup V][Module k V][Module.Finite k V]
local notation "F" => FractionRing R
local notation "ι" => algebraMap R F
theorem finish_partial_jet₆{h:ℕ}{P:R[X]}{D N:R}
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
theorem filtered_prefix₆{D N:R}(hD:D≠0)(hc:IsRelPrime D N)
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
end aiS.Graph
end
noncomputable section
namespace ahk.Geo.ahm
open MvPolynomial abk.Geometry Module aiS.Graph
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
theorem joint_slice_prefix₆{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {D N:V₃}{k K₀ p:ℕ}{μ:ℚ}{m:ℕ→ℕ}{u s:ℕ→ℚ}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (hD:D≠0)(hc:IsRelPrime D N)
  (P:V →ₗ[Ω] Polynomial V₃)(hp:∀z,(P z).natDegree≤K₀)
  (hh:k≤K₀)(hend:∀z,(∀i<k+1,aiS.Graph.jet D N i (P z)=0)→ P z=0)
  (a b w:Fin 3→ℕ)(r:ℕ→Fin 3→ℕ)
  (hd:∀x,degreeOf x D≤w x)
  (hn:∀x,degreeOf x N≤degreeOf x D+a x)
  (hb:∀z x i,(P z).coeff i≠0→degreeOf x ((P z).coeff i)+i*a x≤b x)
  (hr:∀j≤k, ∀x,b x-j*a x+(K₀-j-j)*w x≤r j x)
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
 refine aiS.Graph.filtered_prefix₆ hD hc P hh hp hend _ ?_
 intro j hj U _ _ _ G hG hz W hW
 refine kd0 (δ:=K₀-j) (p:=p) (m:=m j) (s:=s j) (u:=u j) hD hc G W ?_ hz hW a b w (r j) hd hn ?_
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
namespace ahk.Geo.ahm.dRh
open Gauss MvPolynomial abk.Geometry baw baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
def rGJ(d w A B a b K₀ k p:ℕ)(s:ℕ→ℚ):=
 ∑j∈Finset.range (k+1),let r:=d4r d w A B a b K₀ j;
               ticket (r 0) (r 1+p*r 2) (s j)
theorem Data.d4B{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {den num L T:V₃}{p i τ t c n k K₀ d w A B a b:ℕ}{μ:ℚ}
  {m:ℕ→ℕ}{u s:ℕ→ℚ}{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (g:Data F H G a b L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(hm:∀j≤k,t*i+c*j+τ*(m j-1)<n)
  (hcap:k≤K₀)(hd:K₀≤d)(hw:2*K₀≤w)
  (hfact:∀j≤k,(j.factorial:Ω)≠0)
  (Q:V →ₗ[Ω] R)(hq:∀v,d4n (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤K₀)
  (hon:∀v, ∃q,vertical F q=vertical F (Q v) ∧
   ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) (F^i*q) n)
  (ha:∀j≤k,A+a*width d w j (K₀-j)<p)
  (he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:dQF Y₂ Δ μ)
  (hμ:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*(d4r d w A B a b K₀ j 0))≤u j*m j)
  (hend:∀v,(∀i<k+1,aiS.Graph.jet den num i (project L T (min w (d+K₀)) (Q v))=0)→project L T (min w (d+K₀)) (Q v)=0)
  (hcut:∀j≤k,let r:=d4r d w A B a b K₀ j;
           aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  let P:=(project L T (min w (d+K₀))).comp Q
  (finrank Ω (LinearMap.range P):ℚ)≤rGJ d w A B a b K₀ k p s:=by
 let P:=(project L T (min w (d+K₀))).comp Q
 have hp (v):(P v).natDegree≤K₀:=(d4y _ _ _ (Q v)).trans (hk v)
 refine joint_slice_prefix₆ (p:=p) (s:=s) (u:=u) (m:=m) g.akE g.cop P hp hcap hend (increment a b)
  (af6 d (min w (d+K₀)) A B a b) (divisor a b) (d4r d w A B a b K₀)
  g.d4q g.d4w ?_ ?_ ha he hy (fun z hz=>g.regular _ (reg z hz)) ?_
  hi hprice hμ hm' hu hl hs hcut
 · intro v x l
   simpa only[P,LinearMap.comp_apply,d4p,Nat.add_zero,Nat.zero_add] using
    d4x (j:=0) (δ:=K₀) (hq v) (by simpa using hk v) g.d4v g.d4F x l
 · intro j hj x
   have h:=size (δ:=K₀-j) ((hj.trans hcap).trans hd) (by omega:2*j≤w) A B a b x
   rw[d4p,add_assoc d j _,Nat.add_sub_of_le (hj.trans hcap)] at h
   exact h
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
 ha:∀j≤k,q.sizes i (min (limit q i) (2*k)) j 1<p
 hm:∀j≤k,0< m j
 hu:∀j≤k,0≤u j
 hl:∀j≤k,u j<1
 hs:∀j≤k,μ*((1-(s j)^2)*(q.sizes i (min (limit q i) (2*k)) j 0))≤u j*m j
 cut:∀j≤k,let r:=q.sizes i (min (limit q i) (2*k)) j;
  aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k:ℕ}
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def d4R.pay(r:d4R q i τ t c n p M μ):=
 rGJ (q.depth i) (q.agE i) (q.left i) (q.right i) q.a q.b (min (limit q i) (2*r.k)) r.k p r.s
end
section
structure nm8(q:baG) (i τ t c cut p M R₀:ℕ) (μ:ℚ) (B:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤B j m
 rows:∀n,start i τ t cut≤n→ ∃r:d4R q i τ t c (n+1) p M μ,
  r.k=min (limit q i) ((n-start i τ t cut)/c)∧r.pay≤residual q i τ t c cut R₀ n B
end
section
def d49(q:baG)(i j k:ℕ):ℕ:=
 if j≤k∧k+2≤2*j∧q.agE i-2*k+5≤q.depth i-k then
  min (3*j) (q.depth i-k+5*(q.agE i-2*k)+1)*(q.A-q.a*i)*(q.B-q.b*i)
 else 0
def aqm(q:baG)(i j:ℕ):ℕ:=
 ∑k∈range (limit q i+1),d49 q i j k
def aln(q:baG)(I₀:ℕ):ℕ:=
 ∑i∈range I₀, ∑j∈range (limit q 0),aqm q i (j+1)
def d4P(L T den:V₃):Prop:=
 ∀{d w j:ℕ},w+5≤d →
  ∃I:Fin (min (3*j) (d+5*w+1))→ℕ×ℕ,
   (∀i,(I i).2≤w∧(I i).1+(I i).2≤d) ∧
   ∀A B:ℕ, ∀f:Fin (min (3*j) (d+5*w+1))→Fin A→Fin B→Ω,
    den^j∣ ∑i, ∑a, ∑b,C (f i a b) *
     (MvPolynomial.X 0^(I i).1*T^(I i).2*MvPolynomial.X 1^a.val*MvPolynomial.X 2^b.val*L^(w-(I i).2)) →
    ∀i a b,f i a b=0
variable{q:baG}{i j k m A B:ℕ}{L T den num:V₃}
def d35(q:baG)(i j:ℕ):=min (q.agE i) (q.depth i+min (limit q i) (2*(j-1)))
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
   (∀v∈V,den^j∣(project L T (d35 q i j) v).coeff k→v=0):=by
 by_cases h:j≤k∧k+2≤2*j∧q.agE i-2*k+5≤q.depth i-k
 · obtain⟨I,hI,hf⟩:=hp (j:=j) h.2.2
   let Φ:=block I k (q.A-q.a*i) (q.B-q.b*i)
   have hsize:d35 q i j=q.agE i:=by unfold d35;omega
   have elim:∀f,den^j∣(project L T (d35 q i j) (Φ f)).coeff k→f=0:=by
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
   (∀v∈E,d77 den num^j∣project L T (d35 q i j) v→v∈bcq q i j):=by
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
  ∃E:System,E≤bcq q i (min (limit q i) (2*(j-1))+1)∧bcq q i j≤E ∧
   finrank Ω (bcq q i j)+aqm q i j≤finrank Ω E ∧
   (∀v∈E,d77 den num^j∣project L T (d35 q i j) v→v∈bcq q i j):=by
 let N:=min (limit q i) (2*(j-1))+1
 obtain⟨E,hE,hsmall,hsize,hh⟩:=d8g hp hn num q i j hj N (by unfold N;omega)
 have hcut:(∑k∈range N,d49 q i j k)=aqm q i j:=by
  apply Finset.sum_subset (Finset.range_mono (show N≤limit q i+1 by unfold N;omega))
  intro k hk hnot
  rw[Finset.mem_range] at hk hnot
  unfold N at hnot
  unfold d49
  split
  · omega
  · rfl
 rw[hcut] at hsize
 refine⟨E,?_,hsmall,hsize,hh⟩
 intro v hv
 have hv₀:=hE hv
 have hv₁:=d8b v hv₀.1
 by_cases h:j≤N
 · rw[max_eq_right h] at hv₀
   exact hv₀
 have:limit q i+1≤N:=by unfold N at *;omega
 exact d79 q i this hv₁
end
section
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
section
variable{P:Ideal R}{L T den num:V₃}{A B d₀ w₀ d:ℕ}{U:System}
def dZE(q:baG)(i j:ℕ):ℚ:=aha q i j-aqm q i j
theorem Data.d8d(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  {q:baG}{i:ℕ}{j:ℕ}{v:R}(hv:v∈bcq q i (min (limit q i) (2*(j-1))+1))(hf:F∣v):
  project L T (d35 q i j) v=0:=by
 have hq:=d8a hv
 have eq:=d4z (j:=0) (δ:=min (limit q i) (2*(j-1))) hq.1 (by simpa using hq.2) g.aGe g.root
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
  ∃E:System,E≤bcq q i (min (limit q i) (2*(j-1))+1) ∧
   (∀v∈E,d77 den num^j∣project L T (d35 q i j) v→v∈bcq q i j) ∧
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
  sup_le (hE.trans inf_le_left) (h₀.trans (le_sup_right.trans_eq (anw q i j)))
 have h₇:E⊓times F V= ⊥ := by
  apply le_bot_iff.mp
  intro v hv
  have hF:F∣v:=by
   obtain⟨w,_,hw⟩:=hv.2
   exact⟨w,hw.symm⟩
  have hlow:=hh v hv.1 (by rw[g.d8d law (j:=j) (hE hv.1) hF];exact dvd_zero _)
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
 obtain⟨E,_,_,_,h₁,hr⟩:=g.agE law l hp A B d₀ w₀ i (k+1) (by omega)
 have hf:=Submodule.finiteDimensional_of_le h₁
 have h₂:=Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono h₁)
 exact nonneg_of_le_add_right (h₂.trans hr)
theorem Data.d8k(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hp:d4P L T den)
  (hu:U≤bin (dRf F A B d₀ w₀) 0 0)(i k:ℕ)(M:ℚ)
  (ad3:∀(S:System)[Module.Finite Ω S],S≤bbj U F i →
   ∀Q:S →ₗ[Ω] R,(∀v,Q v∈bcq (dRf F A B d₀ w₀) i (min (limit (dRf F A B d₀ w₀) i) (2*k)+1)) →
   (∀v:S,vertical F (v:R)=vertical F (Q v)) →
   (∀v:S,(∀j<k+1,aiS.Graph.jet den num j
     (project L T (d35 (dRf F A B d₀ w₀) i (k+1)) (Q v))=0) →
    project L T (d35 (dRf F A B d₀ w₀) i (k+1)) (Q v)=0) →
   (finrank Ω S:ℚ)≤finrank Ω (bbj U F (i+1))+M):
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   dZE (dRf F A B d₀ w₀) i (k+1)+M:=by
 let q:=dRf F A B d₀ w₀
 let V:=times (MvPolynomial.X 2^(k+1)) (bin q (i+1) (k+1))
 obtain⟨E,hE,hred,hd,hsub,hr⟩:=g.agE law l hp A B d₀ w₀ i (k+1) (by omega)
 let S:=(E⊔times F V)⊓bbj U F i
 have hi:=d4V l hu i
 have hu₀:=Submodule.finiteDimensional_of_le hi
 have hu₁:=Submodule.finiteDimensional_of_le (d4V l hu (i+1))
 have finE:=Submodule.finiteDimensional_of_le hE
 have h₁:(E⊔times F V)⊔bbj U F i≤bin q i 0:=sup_le hsub hi
 have h₂:=Submodule.finrank_mono h₁
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq (E⊔times F V) (bbj U F i)
 obtain⟨Q,hQ⟩:=take_left _ _ S hd inf_le_left
 have h₃:=ad3 S inf_le_right Q (fun v=>hE (hQ v).1)
  (fun v=>d8j law (hQ v).2) (by
   intro v hz
   have hdiv:=aiS.Graph.factor (P:=project L T (d35 q i (k+1)) (Q v))
    (j:=k+1) g.akE g.cop hz
   have hsmall:=hred _ (hQ v).1 hdiv
   exact aiS.Graph.finish_partial_jet₆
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
 refine g.d8k law l hp hU i r.k r.pay ?_
 intro S inst hs Q hq hv hdone
 have hd:=fun v=>(d8a (hq v)).1
 have hk:=fun v=>(d8a (hq v)).2
 let q:=dRf F A B d₀ w₀
 have hlim:r.k≤limit q i:=le_min r.hd (by have:=r.hw;change 2*r.k≤q.agE i at this;omega)
 have hcap:2*min (limit q i) (2*r.k)≤q.agE i:=by unfold limit;omega
 have hdeg:min (limit q i) (2*r.k)≤q.depth i:=(min_le_left ..).trans (min_le_left ..)
 have hkeep:r.k≤ min (limit q i) (2*r.k):=le_min hlim (by omega)
 have hproj:=g.d4B law reg tag ht hc r.ht hkeep hdeg hcap r.hx Q hd hk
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
 · refine(d4S law l hU i).trans (le_add_of_le_of_nonneg (dZF (g.rGy law l hp A B d₀ w₀ i) h) ?_)
   exact sum_nonneg fun j hj=>
    dZB (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
 obtain⟨r,hk',hr⟩:=pr.rows n (le_of_not_gt h)
 refine(g.d4Y law l hp reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
 rw[hk']
 exact dZG (g.rGy law l hp A B d₀ w₀ i) hc₀ (le_of_not_gt h)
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
 refine le_trans (sum_le_sum ?_) (rGx (g.rGy law l hp A B d₀ w₀) hpay H₀)
 intro n _
 exact g.d4X law l hp reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay
end
section
theorem nnc{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {d A B τ t c p d₀ w₀ cut R₀ I₀:ℕ}{μ:ℚ}{P:Ideal R}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d){L T den num:V₃}
  (g:Data F H G (bbf F) (bbg F) L T den num)(hx:bbh F=6)(hy:bbi F=1)(hden:3≤degreeOf 0 den)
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
  intro d w j hd
  exact a6D.t4q.d4U (d:=d) (w:=w) (j:=j) (den:=den) g.aGe htop hcop
   (g.d4v 0) (g.d4F 0) hfull hd hden
 exact rGI law l g hp reg tag hc₀ ht hc he hY hi hprice hμ U hU hon hend b hpay H₀
end
end ahk.Geo.ahm.dRh
end
