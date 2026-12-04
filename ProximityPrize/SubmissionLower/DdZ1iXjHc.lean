import ProximityPrize.SubmissionLower.DdZeLOjNb
import ProximityPrize.SubmissionLower.DdB6
import ProximityPrize.SubmissionLower.DdBG
import ArkLib.ToMathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Data.ENat.BigOperators
import Mathlib.GroupTheory.CosetCover
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.RingTheory.Valuation.AlgebraInstances
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.LocalSubring
import ProximityPrize.SubmissionLower.DdCP
import ProximityPrize.SubmissionLower.DdAA
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
import ArkLib.Data.Finset.PairwiseIntersection
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Visible
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Sym.NatCard
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
import Mathlib.RingTheory.KrullDimension.LocalRing
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.Topology.Algebra.MvPolynomial
import ProximityPrize.SubmissionLower.DdZ3EWiUc
import ProximityPrize.SubmissionLower.RingHomShortcuts
import ProximityPrize.SubmissionLower.DdA3
import ProximityPrize.SubmissionLower.DdZqZuDUb
set_option Elab.async false

-- merged module DdZRlaVZc
section Merged_DdZRlaVZc
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
section
open _root_ renaming DFunLike.congr_fun→lJ,Fin.sum_univ_three→ ox,Finsupp.add_apply→ oz,Finsupp.degree_eq_sum→nI,Function.Injective→cy,KoalaBear.is_prime→ ov,LinearMap.ker→mD,LinearMap.mem_ker→ oD,Module.finrank_pi→nX,Module.finrank_prod→ oy,MvPolynomial.X→nq,Nat.add_comm→ oj,Nat.card_eq_fintype_card→n5,P5_8_1.contactChange→lI,P5_8_1.sourceOrders→lV,Prod.fst→lz,Prod.snd→c9,Subtype.ext→ oq,congrArg→aU
section
set_option autoImplicit true
namespace q1EkR5c
open i4 (Jet)
open P5_8_1 MvPolynomial
open scoped BigOperators Pointwise
noncomputable section
local instance :Fact (Nat.Prime i4.p) :=⟨ov⟩
private abbrev Block (q u:ℕ) :=flagSpace (iO q) (blockFlags q u)
private def jetExp (s :Jet) :Exp:=exponent s.a s.b s.c
private def Ac (q u:ℕ) (s :qB q u) :Exp:=jetExp (bYa q u s)
private def restore (q:ℕ) (p:lK) :lK:=nq 0^(q-iO q)*p
private theorem colExp_injective (q u:ℕ) :cy (Ac q u) := by
 intro s t h
 obtain ⟨⟨b,hb⟩,⟨i,hi⟩⟩:=s
 obtain ⟨⟨b',hb'⟩,⟨i',hi'⟩⟩:=t
 have h1 :=lJ h 1
 have h2 :=lJ h 2
 simp only [Ac,jetExp,bYa,bny,Jet.b,Jet.c,bpQ,d5n] at h1 h2
 subst b'
 have :i=i' := by omega
 subst i'
 rfl
private theorem source_col {q u:ℕ} (p:Block q u) (hq:q<84) {e :Exp}
  (he :e∈(restore q p).support) : ∃ s :qB q u,Ac q u s=e := by
 classical
 rw [restore,X_pow_eq_monomial] at he
 obtain ⟨a,ha,z,hz,rfl⟩:=Finset.mem_add.mp (support_mul _ _ he)
 have ha' := Finset.mem_singleton.mp (support_monomial_subset ha)
 subst a
 have hp:=((mem_restrictSupport_iff F).mp (Submodule.mem_inf.mp p.property).1) hz
 change z.degree=iO q∧lV (blockFlags q u) z at hp
 have hd:z 0+z 1+z 2=iO q:= by
  simpa [nI,ox] using hp.1
 have hf :=hp.2
 change 0≤z 1+z 2∧25-u≤z 1+2*z 2 ∧
  iO q-11≤z 0+z 1∧2*iO q-25≤2*z 0+z 1 at hf
 have hq' := min_le_left q (25-(q-76)/2)
 have hd' := min_le_right q (25-(q-76)/2)
 change iO q≤q at hq'
 change iO q≤25-(q-76)/2 at hd'
 have hcut: (q-76)/2≤3:= by omega
 have hb:z 1< min q 25+1 := by omega
 have hlo:ayp u (z 1)≤z 2 := by unfold ayp; omega
 have hhi:z 2<bnz q (z 1) := by unfold bnz; omega
 let s :qB q u:=⟨⟨z 1,hb⟩,⟨z 2-ayp u (z 1),by
  change z 2-ayp u (z 1)<bC1 q u (z 1)
  unfold bC1
  omega⟩⟩
 refine ⟨s,?_⟩
 have hc:ayp u (z 1)+(z 2-ayp u (z 1))=z 2 := by omega
 change exponent (q-(z 1+(ayp u (z 1)+(z 2-ayp u (z 1))))) (z 1)
  (ayp u (z 1)+(z 2-ayp u (z 1)))=Finsupp.single 0 (q-iO q)+z
 rw [hc]
 ext i
 fin_cases i <;> simp [oz]
 omega
private def coords (q u:ℕ) :Block q u →ₗ[F] (qB q u→F) where
 toFun p s :=(restore q p).coeff (Ac q u s)
 map_add' := by intro p t; funext s; simp [restore,mul_add]
 map_smul' := by intro v p; funext s; simp [restore,Algebra.mul_smul_comm]
private theorem rebuild {q u:ℕ} (p:Block q u) (hq:q<84) :
   restore q p = ∑ s :qB q u,monomial (Ac q u s) (coords q u p s) := by
 classical
 ext e
 rw [coeff_sum]
 simp only [coeff_monomial,Finsupp.single_apply]
 by_cases he : ∃ s :qB q u,Ac q u s=e
 · obtain ⟨s,rfl⟩:=he
   rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _),ite_eq_left rfl]
   · rfl
   · intro t _ hne
     exact ite_eq_right (fun h=>hne (colExp_injective q u h))
 · rw [notMem_support_iff.mp (fun h=>he (source_col p hq h))]
   symm
   exact Finset.sum_eq_zero (fun s _=>ite_eq_right (fun h=>he ⟨s,h⟩))
private theorem coords_injective {q u:ℕ} (hq:q<84) :cy (coords q u) := by
 intro p t h
 have he :restore q p=restore q t:= by rw [rebuild p hq,rebuild t hq,h]
 exact oq (mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero 0)) he)
private theorem bvo (q u:ℕ) (r :af q u) :
  2*(rowJet q u r).a+(rowJet q u r).c<86-q-u:= by
 rcases r with ⟨⟨h,hh⟩,⟨i,hi⟩⟩
 let b:=aAa q u h+i
 have hlo:aAa q u h≤b:= by dsimp [b]; omega
 have hhi:b<bvg q u h:= by change i<bvg q u h-aAa q u h at hi; dsimp [b]; omega
 unfold aAa at hlo
 unfold bvg at hhi
 change 2*h+(q-(h+b))<86-q-u
 omega
private theorem target_zero {q u:ℕ} (p:Block q u) (r :af q u) :
  (lI (restore q p)).coeff (jetExp (rowJet q u r))=0:= by
 apply notMem_support_iff.mp
 intro h
 rw [restore,map_mul] at h
 obtain ⟨a,_,z,hz,he⟩:=Finset.mem_add.mp (support_mul _ _ h)
 have hp:=((mem_restrictSupport_iff F).mp (Submodule.mem_comap.mp (Submodule.mem_inf.mp p.property).2)) hz
 change 0≤z 0+z 2∧86-q-u≤2*z 0+z 2 at hp
 have he0:=lJ he 0
 have he2 :=lJ he 2
 simp only [oz ,jetExp,exponent_zero,d5n] at he0 he2
 have hw:=bvo q u r
 omega
private theorem kernel_mem {q u:ℕ} (p:Block q u) (hq:q<84) :
   coords q u p∈mD (Bs q u).mulVecLin:= by
 rw [oD]
 funext r
 have he : (lI (restore q p)).coeff (jetExp (rowJet q u r)) =
     ∑ s :qB q u,Bs q u r s*coords q u p s := by
   rw [rebuild p hq,map_sum,coeff_sum]
   exact Finset.sum_congr rfl fun s _=>contact_coeff _ _ _
 change (∑ s :qB q u,Bs q u r s*coords q u p s)=0
 exact he.symm.trans (target_zero p r)
theorem proof :P5_8_1.c1 := by
 intro q u hq _
 let M:=(Bs q u).mulVecLin
 let f :=(coords q u).codRestrict (mD M) (fun p=>kernel_mem p hq)
 have hf :cy f := fun p t h=>coords_injective hq (aU Subtype.val h)
 have h:=LinearMap.finrank_le_finrank_of_injective hf
 rw [← cEe q u,← Module.finrank_fintype_fun_eq_card F,
  ← LinearMap.finrank_range_add_finrank_ker M]
 exact Nat.add_le_add_left h _
end
end q1EkR5c
end
section
namespace qokZnNd
open P5_8_1 MvPolynomial
open scoped BigOperators
noncomputable section
local instance :Fact (Nat.Prime i4.p) :=⟨ov⟩
private abbrev Exponent:=Fin 3 →₀ ℕ
private abbrev asU (d:ℕ) := ↥({e :Exponent | e.degree=d} : Set Exponent)
private abbrev Triangle (n:ℕ) :=(s :Fin n)×Fin (s.val+1)
private theorem degree_three (e :Exponent) :e.degree=e 0+e 1+e 2 := by
 rw [nI,ox ,add_assoc]
private theorem exponents_ext {d:ℕ} {e e' : asU d} {i j:Fin 3} (hij:i≠j)
   (hi:e.val i=e'.val i) (hj:e.val j=e'.val j) :e=e' := by
 apply oq
 apply Finsupp.ext
 intro k
 by_cases hki:k=i
 · simpa only [hki] using hi
 by_cases hkj:k=j
 · simpa only [hkj] using hj
 have hin:i∉({j,k} : Finset (Fin 3)) := by simp [hij,Ne.symm hki]
 have hall: ({i,j,k} : Finset (Fin 3))=Finset.univ := by
   apply Finset.eq_univ_of_card
   rw [Finset.card_insert_of_notMem hin,Finset.card_pair_eq_two_iff.mpr (Ne.symm hkj),
     Fintype.card_fin]
 have total (p:asU d) :p.val i+(p.val j+p.val k)=d:= by
   have h:p.val.degree=d:=p.property
   rw [nI,← hall,Finset.sum_insert hin,Finset.sum_pair (Ne.symm hkj)] at h
   exact h
 have he :=total e
 have he' := total e'
 omega
private def trianglePair {n:ℕ} (t:Triangle n) :ℕ×ℕ :=
 (t.1.val,t.2.val)
private theorem trianglePair_injective (n:ℕ) :cy (@trianglePair n) := by
 rintro ⟨s,t⟩ ⟨s',t'⟩ h
 have hs :s=s' := Fin.ext (aU lz h)
 subst s'
 have ht:t=t' := Fin.ext (aU c9 h)
 subst t'
 rfl
private theorem dFB (n:ℕ) :Nat.card (Triangle n)=triangle n:= by
 rw [Nat.card_sigma]
 simp only [Nat.card_fin]
 rw [Fin.sum_univ_eq_sum_range (fun s=>s+1)]
 have h:=Finset.sum_range_id (n+1)
 rw [Finset.sum_range_succ' (fun x :ℕ=>x) n] at h
 simpa [triangle,Nat.mul_comm] using h
private def exponentsTriangle (d:ℕ) :asU d ≃ Triangle (d+1) := by
 let pack (e :asU d) :Triangle (d+1) := by
   have h:e.val.degree=d:=e.property
   rw [degree_three] at h
   exact ⟨⟨e.val 1+e.val 2,by omega⟩,⟨e.val 2,by change e.val 2<e.val 1+e.val 2+1; omega⟩⟩
 refine Equiv.ofBijective pack ⟨?_,?_⟩
 · intro e e' h
   have hs :=aU lz (aU trianglePair h)
   have ht:=aU c9 (aU trianglePair h)
   change e.val 1+e.val 2=e'.val 1+e'.val 2 at hs
   change e.val 2=e'.val 2 at ht
   exact exponents_ext (i:=1) (j:=2) (by decide) (by omega) ht
 · rintro ⟨s,t⟩
   have hs :=s.isLt
   have ht:=t.isLt
   let e :Exponent:=Finsupp.equivFunOnFinite.symm ![d - s.val,s.val - t.val,t.val]
   have he :e.degree=d:= by
     rw [degree_three]
     change (d - s.val)+(s.val - t.val)+t.val=d
     omega
   refine ⟨⟨e,he⟩,trianglePair_injective _ ?_⟩
   change (s.val - t.val+t.val,t.val)=(s.val,t.val)
   congr 1
   omega
private abbrev Bad (d:ℕ) (i j:Fin 3) (a :Orders) :=
 {e :asU d // ¬ (a.1≤e.val i+e.val j∧a.2≤e.val i+2*e.val j)}
private theorem card_bad (d:ℕ) {i j:Fin 3} (hij:i≠j) (a :Orders) :
    Nat.card (Bad d i j a)≤ cost a := by
  let b:=max a.1 ((a.2+1)/2)
  have hb:a.1≤b:=le_max_left _ _
  let s (e :Bad d i j a) :=e.val.val i+e.val.val j
  let y (e :Bad d i j a) :=e.val.val j
  have upper (e :Bad d i j a) (he : ¬s e<b) :s e+y e<a.2 := by
    have hs :a.1≤ s e :=hb.trans (Nat.le_of_not_gt he)
    have h:=e.property
    change ¬(a.1≤ s e∧a.2≤e.val.val i+2*y e) at h
    dsimp [s,y] at h hs ⊢
    omega
  let pack (e :Bad d i j a) :Triangle b ⊕ Triangle (a.2 - b) :=
    if h:s e<b then
      .inl ⟨⟨s e,h⟩,⟨y e,by change y e<s e+1; dsimp [s,y]; omega⟩⟩
    else
      have h' := upper e h
      .inr ⟨⟨a.2 - 1 - s e,by omega⟩,⟨y e,by change y e<a.2 - 1 - s e+1; omega⟩⟩
  have hpack :cy pack := by
    intro e e' h
    have hcoords :s e=s e' ∧ y e=y e' := by
      by_cases he :s e<b <;> by_cases he' : s e' < b
      · simp only [pack,dite_eq_left he,dite_eq_left he',Sum.inl.injEq] at h
        exact ⟨aU lz (aU trianglePair h),
          aU c9 (aU trianglePair h)⟩
      · simp [pack,he,he'] at h
      · simp [pack,he,he'] at h
      · simp only [pack,dite_eq_right he,dite_eq_right he',Sum.inr.injEq] at h
        have hs :a.2 - 1 - s e=a.2 - 1 - s e' := aU lz (aU trianglePair h)
        have hy :y e=y e' := aU c9 (aU trianglePair h)
        have hu:=upper e he
        have hu' := upper e' he'
        exact ⟨by omega,hy⟩
    obtain ⟨hs,hy⟩:=hcoords
    dsimp [s,y] at hs hy
    exact oq (exponents_ext hij (by omega) hy)
  have h:=Nat.card_le_card_of_injective pack hpack
  rw [Nat.card_sum,dFB,dFB] at h
  exact h
private abbrev Forms (d:ℕ) :Submodule F lK :=
 restrictSupport F {e | e.degree=d}
private instance exponentsFinite (d:ℕ) :Finite (asU d) :=
 Finite.of_injective _ (exponentsTriangle d).injective
private instance badFintype (d:ℕ) (i j:Fin 3) (a :Orders) :Fintype (Bad d i j a) :=
 Fintype.ofFinite _
private instance formsFinite (d:ℕ) :Module.Finite F (Forms d) := by
 let:Finite (asU d) :=exponentsFinite d
 exact Module.Finite.of_basis (basisRestrictSupport F {e | e.degree=d})
private theorem forms_rank (d:ℕ) :Module.finrank F (Forms d)=triangle (d+1) := by
 rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport F {e | e.degree=d})]
 exact (Nat.card_congr (exponentsTriangle d)).trans (dFB _)
private def badCoeffs (d:ℕ) (i j:Fin 3) (a :Orders) :
  lK →ₗ[F] (Bad d i j a→F) :=
 LinearMap.pi fun e=>lcoeff F e.val.val
private theorem coeffs_zero_iff (d:ℕ) (i j:Fin 3) (a :Orders) {P:lK}
   (hP:P∈Forms d) :badCoeffs d i j a P=0 ↔
     ∀ e∈P.support,a.1≤e i+e j∧a.2≤e i+2*e j:= by
 have hdeg : ∀ e∈P.support,e.degree=d:=hP
 constructor
 · intro hz e he
   by_contra hf
   exact (mem_support_iff.mp he) (congrFun hz ⟨⟨e,hdeg e he⟩,hf⟩)
 · intro h
   funext e
   change P.coeff e.val.val=0
   by_contra hn
   exact e.property (h _ (mem_support_iff.mpr hn))
private theorem contact_mem {d:ℕ} {P:lK} (hP:P∈Forms d) :
  lI P∈Forms d:= by
 have heq :homogeneousSubmodule (Fin 3) F d=Forms d :=
  homogeneousSubmodule_eq_finsupp_supported _ _ _
 rw [← heq] at hP ⊢
 have hx (i:Fin 3) : (nq i:lK).IsHomogeneous 1 :=isHomogeneous_X _ _
 have h:P.IsHomogeneous d:=hP
 let x :=(nq:Fin 3→lK)
 let g:Fin 3→lK := ![x 0 + x 1 - x 2,x 1,x 2]
 have hg (i:Fin 3) : (g i).IsHomogeneous 1 := by
  fin_cases i
  · exact ((hx 0).add (hx 1)).sub (hx 2)
  · exact hx 1
  · exact hx 2
 change (aeval g P).IsHomogeneous d
 simpa only [one_mul] using h.aeval g hg
theorem proof :P5_8_1.c2 := by
  intro d f
  let u:=badCoeffs d 1 2 f.1
  let v :=badCoeffs d 1 0 f.2.1
  let w:=(badCoeffs d 2 0 f.2.2).comp contactChange.toLinearMap
  let L:=(u.prod (v.prod w)).domRestrict (Forms d)
  have hle :flagSpace d f≤Forms d:= by
    intro P h
    change (∀ e∈P.support,e.degree=d∧lV f e)∧_ at h
    exact fun e he=>(h.1 e he).1
  have hker :mD L=(flagSpace d f).comap (Forms d).subtype := by
    ext P
    rw [oD]
    have hc:=contact_mem P.property
    change (u P.val,v P.val,w P.val)=(0,0,0)↔P.val∈flagSpace d f
    simp only [Prod.mk.injEq,u,v,w,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
      coeffs_zero_iff d 1 2 _ P.property,coeffs_zero_iff d 1 0 _ P.property,
      coeffs_zero_iff d 2 0 _ hc]
    change _ ↔
      (∀ e∈P.val.support,e.degree=d∧lV f e) ∧
      ∀ e∈(lI P.val).support,targetOrders f e
    have hd : ∀ e∈P.val.support,e.degree=d:=P.property
    simp only [lV,targetOrders]
    constructor
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨?_,fun e he=> by simpa [oj] using h₃ e he⟩
      intro e he
      obtain ⟨hp,hp'⟩:=h₁ e he
      obtain ⟨hq,hq'⟩:=h₂ e he
      exact ⟨hd e he,hp,hp',by simpa [Nat.add_comm] using hq,
        by simpa [oj ] using hq'⟩
    · rintro ⟨hs,ht⟩
      exact ⟨fun e he=>⟨(hs e he).2.1,(hs e he).2.2.1⟩,
        fun e he=> by simpa [oj] using (hs e he).2.2.2,
        fun e he=> by simpa [oj] using ht e he⟩
  have hdim:=L.finrank_range_add_finrank_ker
  rw [hker,(Submodule.comapSubtypeEquivOfLe hle).finrank_eq,forms_rank] at hdim
  have hrange :=(LinearMap.range L).finrank_le
  rw [oy ,oy ,nX ,nX ,
    nX ,← n5 ,← n5 ,
    ← n5] at hrange
  have h₁:=card_bad d (i:=1) (j:=2) (by decide) f.1
  have h₂:=card_bad d (i:=1) (j:=0) (by decide) f.2.1
  have h₃:=card_bad d (i:=2) (j:=0) (by decide) f.2.2
  unfold rawLower
  omega
end
end qokZnNd
end
end
section
set_option autoImplicit true
namespace P6_6_4
noncomputable section
open DdK1 aR
open scoped Polynomial BigOperators
end
end P6_6_4
end
section
set_option autoImplicit true
namespace P6_6_4
noncomputable section
open aR Polynomial
open scoped Polynomial
set_option maxRecDepth 4000
end
end P6_6_4
end
section
set_option autoImplicit true
set_option Elab.async false
namespace qzTRNDe
noncomputable section
open Polynomial aR
open DdK1 (K)
end
end qzTRNDe
end
section
set_option autoImplicit true
namespace P6_8
noncomputable section
open i4 PolynomialDifferential
open P5_8 (Equation small bo8 Moments small_shape donor_shape)


































end
end P6_8
end

end Merged_DdZRlaVZc

-- merged module DdZvFuy6d
section Merged_DdZvFuy6d
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit true
namespace P5_8_3
noncomputable section
open i4 P5_8 PolynomialDifferential MvPolynomial Finset ReedSolomon.HiddenDerivative
open scoped Polynomial BigOperators




def c3:Prop :=
  ∀ (F R:Equation) (l:ℕ),Irreducible F→0<jetTotalDegree F →
    jetTotalDegree F≤ smallCaps.B→R∈nativeBand donorCaps →
    (∀ (i:Fin 3) (r :ℕ),r<l→F∣jetDerivative R i r)→F^l∣R
def c4 :Prop :=
 ∀ (Q P:Equation),Q≠0→P≠0→Nonempty (CommonData Q P)
def c5:Prop :=
 ∀ (L R:Equation),IsRelPrime L R→ IsRelPrime (apQ.initial L) (apQ.initial R)
def c7:Prop :=
 ∀ s :Jn,Module.finrank K (symbolBand s)≤aMt s
set_option maxHeartbeats 400000
theorem mem_rows {w:Node→K} {T:ℕ} {R:Equation} :
  R∈rows w T↔R∈nativeBand donorCaps∧differentialWeightedDegree N R≤T ∧
    ∀ i,SatisfiesLocalConstraints bo8.m (node i) (w i) R:= by
 simp only [rows,Submodule.mem_inf,mem_restrictWeightedDegree_iff_weightedTotalDegree_le,
  Submodule.mem_iInf,LinearMap.mem_ker,differentialWeightedDegree,SatisfiesLocalConstraints,
  and_assoc]
theorem derivative_band {s :Jn} {R:Equation} (hR:R∈nativeBand s)
  (i:Fin 3) (r :ℕ) :jetDerivative R i r∈nativeBand s := by
 obtain ⟨hB,hJ,hC⟩:=mem_nativeBand.mp hR
 have hi (r :ℕ) : (jetDerivative R i r).weightedTotalDegree indexWeight≤R.weightedTotalDegree indexWeight:= by
  induction r with
  | zero=>rw [jetDerivative_zero]
  | succ r ih =>
    rw [jetDerivative_succ,separant]
    exact (weightedTotalDegree_pderiv_le _ _ _).trans ih
 exact mem_nativeBand.mpr
  ⟨(jetTotalDegree_jetDerivative_le_sub R i r).trans ((Nat.sub_le _ _).trans hB),
    (hi r).trans hJ,(jetDegree_jetDerivative_le R i _ r).trans hC⟩
theorem initial_mul (Q P:Equation) :
  apQ.initial (Q*P)=apQ.initial Q*apQ.initial P:= by
 simp only [apQ.b6h,map_mul]
end
end P5_8_3

end Merged_DdZvFuy6d

-- merged module DdZDBuLfd
section Merged_DdZDBuLfd
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming Function.iterate_succ_apply' → zLk, MvPolynomial.aeval_X → zTw, MvPolynomial.eval₂Hom → zOD, MvPolynomial.map → zDK, MvPolynomial.pderiv → zWe, MvPolynomial.pderiv_mul → zGW
section
set_option autoImplicit true
namespace qC8CERb
noncomputable section
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative gR
open aR (ao embed af jet cK Z8)
open i4 (K N)

open P5_8_3 (rows)

private abbrev weight (i:Fin 3) :ℕ:=N - i.val
abbrev coeffForm:=MvPolynomial.optionEquivRight ao (Fin 3)
theorem specialize (Q:DifferentialPolynomial ao 2) (S:(Polynomial ao)) :
  cK (coeffForm Q) S=differentialSpecialization Q S:= by
 let x :Option (Fin 3)→(Polynomial ao) := fun
  | none=>Polynomial.X
  | some i=>jet S i
 have h:=MvPolynomial.aeval_map_optionEquivRight (R:=ao) x Q
 rw [show x none=Polynomial.X from rfl,
  show (fun j=>x (some j))=jet S from rfl,Polynomial.aeval_X_left] at h
 rw [show (AlgHom.id ao (Polynomial ao)).toRingHom=RingHom.id ((Polynomial ao)) from rfl,
  MvPolynomial.map_id,MvPolynomial.aeval_eq_eval] at h
 refine h.trans (AlgHom.congr_fun ?_ Q)
 apply MvPolynomial.algHom_ext
 intro v
 rw [differentialSpecializationHom,zTw,zTw]
 cases v <;> rfl
theorem Yw {w T R} (hR:R∈rows w T) :
    ∀ e∈(coeffForm (zDK embed R)).support,
      ((coeffForm (zDK embed R)).coeff e).natDegree +
        e.sum (fun i k=>weight i*k)≤T:= by
  let P:=coeffForm (zDK embed R)
  intro e he
  have hw:R∈MvPolynomial.restrictWeightedDegree (differentialWeight N) T:=hR.1.2
  have h:=MvPolynomial.mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp hw
  let j:=(P.coeff e).natDegree
  have hc: (P.coeff e).coeff j≠0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp he)
  rw [MvPolynomial.optionEquivRight_coeff_coeff] at hc
  have hs :e.optionElim j∈R.support :=
    MvPolynomial.support_map_subset _ _ (MvPolynomial.mem_support_iff.mpr hc)
  have hb:=(Finset.sup_le_iff.mp h) _ hs
  change (e.optionElim j).weight (differentialWeight N)≤T at hb
  rw [show differentialWeight (d:=2) N=fun v=>v.elim 1 weight from by
    funext v; cases v <;> rfl,Finsupp.weight_optionElim,one_mul] at hb
  simpa only [Finsupp.weight_apply,smul_eq_mul,Nat.mul_comm] using hb
private theorem shift_partial (i:Fin 3) (P:af 3) (S:(Polynomial ao)) :
   Z8 (zWe i P) S=zWe i (Z8 P S) := by
 classical
 let g:=zOD MvPolynomial.C
   (fun j:Fin 3=>MvPolynomial.X j+MvPolynomial.C (jet S j))
 change g (zWe i P)=zWe i (g P)
 induction P using MvPolynomial.induction_on with
 | C c=>simp [g]
 | add P Q hP hQ=>simp [hP,hQ]
 | mul_X P j hP =>
   rw [zGW,map_add,map_mul,map_mul,hP,map_mul,zGW]
   by_cases hj:j=i
   · subst j
     simp [g]
   · simp [g,MvPolynomial.pderiv_X_of_ne hj]
theorem shift_jetDerivative (Q:DifferentialPolynomial K 2) (S:(Polynomial ao))
    (i:Fin 3) (r :ℕ) :
    Z8 (coeffForm (zDK embed (jetDerivative Q i r))) S =
      (zWe i)^[r] (Z8 (coeffForm (zDK embed Q)) S) := by
  induction r with
  | zero=>rfl
  | succ r ih =>
    rw [jetDerivative_succ,map_separant,zLk]
    have he (F:DifferentialPolynomial ao 2) :
        coeffForm (separant F i)=zWe i (coeffForm F) := by
      apply coeffForm.symm.injective
      rw [MvPolynomial.optionEquivRight_symm_pderiv,AlgEquiv.symm_apply_apply,
        AlgEquiv.symm_apply_apply]
      rfl
    rw [he,shift_partial,ih]
theorem coeff_iterate_zero (i:Fin 3) (P:af 3) {D:ℕ}
   (h : ∀ e :Fin 3 →₀ ℕ,e.degree<D→P.coeff e=0)
   (r :ℕ) (e :Fin 3 →₀ ℕ) (he :e.degree+r<D) :
   ((zWe i)^[r] P).coeff e=0:= by
 induction r generalizing e with
 | zero=>exact h e (by simpa using he)
 | succ r ih =>
   rw [zLk,MvPolynomial.coeff_pderiv,ih,zero_mul]
   rw [map_add,Finsupp.degree_single]
   omega
theorem atJet_eq_const (P:af 3) (S:(Polynomial ao)) :
  cK P S=(Z8 P S).coeff 0:= by
 let g:Fin 3→af 3:= fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i)
 change (MvPolynomial.eval (jet S)) P =
  (MvPolynomial.constantCoeff.comp (zOD MvPolynomial.C g)) P
 congr 1
 ext <;> simp [g]
end
end qC8CERb
end
section
set_option autoImplicit true
namespace qfaXGOd
noncomputable section
open i4 (Jet)

open P5_8_3 (symbolBand)
open Finset
open P5_8_6 (row box_formula)
private def S5:Jet ≃ (Fin 3 →₀ ℕ) where
 toFun j:=Finsupp.equivFunOnFinite.symm ![j.a,j.b,j.c]
 invFun u:=⟨u 2,u 1,u 0⟩
 left_inv := by rintro ⟨c,b,a⟩; rfl
 right_inv := by intro u; ext i; fin_cases i <;> rfl
private def tuples (B J C:ℕ) :Finset Jet :=
 (range (C+1)).sigma fun c =>
   (range (J+1-2*c)).sigma fun b=>range (B+1-(c+b))
private theorem exponent_set (B J C:ℕ) :
   (↑((tuples B J C).map S5.toEmbedding) :Set (Fin 3 →₀ ℕ)) =
     {u | u.degree≤B∧u.weight Fin.val≤J∧u (Fin.last 2)≤C} := by
 ext u
 obtain ⟨⟨c,b,a⟩,rfl⟩:=S5.surjective u
 rw [Finset.mem_coe,mem_map_equiv,Equiv.symm_apply_apply]
 simp only [tuples,mem_sigma,mem_range,Set.mem_ofPred_eq,Finsupp.degree_eq_sum,
   Finsupp.weight_eq_sum,Fin.sum_univ_three]
 change (c<C+1∧b<J+1-2*c∧a<B+1-(c+b)) ↔
   a+b+c≤B∧a*0+b*1+c*2≤J∧c≤C
 omega
theorem proof :P5_8_3.c7:= by
 rintro ⟨B,J,C⟩
 rw [symbolBand,← exponent_set,MvPolynomial.finrank_restrictSupport_finset,card_map,
  box_formula]
 simp only [tuples,card_sigma,card_range,row,le_refl]
end
end qfaXGOd
end

end Merged_DdZDBuLfd

-- merged module DdZYswgKc
section Merged_DdZYswgKc
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming Fin.sum_univ_eq_sum_range → zdx, Finset → zJe, Finset.card_univ → zDb, Finset.mem_insert_of_mem → zJN, Finset.mul_sum → zxw, Finset.prod_eq_zero → zue, Finset.prod_insert → zqX, Finset.prod_mul_distrib → zeY, Finset.range → z4x, Finset.sum_congr → zUo, Finset.sum_const → z7l, Finset.sum_le_sum → zQk, Finsupp.finite_of_degree_le → z31, Finsupp.sum_mapDomain_index → z2k, Fintype → z85, Fintype.card → zhP, Fintype.linearCombination → z3d, Fintype.ofFinite → zQs, Fintype.sum_sigma → zla, Function.Injective → zq4, IsFractionRing.injective → zxb, LinearIndependent → z14, Matrix → z30, Matrix.det_apply' → z00, Matrix.det_transpose → zgP, Matrix.submatrix_apply → z6T, MvPolynomial.X → z9v, Nat.add_sub_cancel → z2h, Nat.add_sub_of_le → zp3, Nat.cast_sub → zjK, Nat.mul_comm → z5A, Nat.mul_le_mul_left → zBI, Polynomial.X → z7y, Polynomial.natDegree_mul_le → zm2
set_option maxHeartbeats 2500000
section
set_option autoImplicit true
namespace qnnEPee
noncomputable section
open aR (ao)
open MvPolynomial
end
end qnnEPee
end
section
set_option autoImplicit true
namespace qqJLTVc
noncomputable section
end
end qqJLTVc
end
section
set_option autoImplicit true
namespace qqJLTVc
noncomputable section
end
end qqJLTVc
end
section
set_option autoImplicit true
set_option Elab.async false
namespace qs56oUd
noncomputable section
open Polynomial
end
end qs56oUd
end
section
set_option autoImplicit true
set_option Elab.async false
namespace qzTRNDe
noncomputable section
open Polynomial aR aKu
open scoped BigOperators
end
end qzTRNDe
end
section
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
namespace aeL
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix Polynomial
end
end aeL
end
end
section
set_option autoImplicit true
namespace ON
noncomputable section

open scoped BigOperators Polynomial
end
end ON
end
section
section
set_option autoImplicit true
namespace Y3
noncomputable section
open Polynomial

end
end Y3
end
end
section
set_option autoImplicit true
section
namespace aqp
open xE

end aqp
end
end
section
set_option autoImplicit true
section
namespace AJ

open scoped BigOperators
def CL (f :ℕ→ℕ) :ℕ→ℕ
 | 0=>0
 | n+1=>CL f n+f n
end AJ
end
section
namespace AJ
open scoped BigOperators
theorem bOw (f :ℕ→ℕ) (n:ℕ) :
   CL f n = ∑ i∈z4x n,f i:= by
 induction n with
 | zero=>simp [CL]
 | succ n ih=>rw [CL,Finset.sum_range_succ,ih]
end AJ
end
section
namespace AJ
end AJ
end
section
namespace ac5
noncomputable section

open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators
end
end ac5
end
end
section
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
namespace aSk
noncomputable section
open Polynomial Matrix
open scoped Polynomial BigOperators
variable {F ι κ:Type} [Field F] [z85 ι] [DecidableEq ι] [z85 κ]
end
end aSk
end
end

end Merged_DdZYswgKc

-- merged module DdZtKKe0d
section Merged_DdZtKKe0d
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
section
set_option autoImplicit true
namespace P5_8_6
open P5_8 Finset
open scoped BigOperators
theorem dNb {a b:Jn} (hp:0<a.B)
   (hB:a.B≤b.B) (hJ:a.J≤b.J) (hC:a.C≤b.C) :
   Gq b≤Gq a := by
 unfold Gq
 apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (range_mono (Nat.div_le_div_left hB hp)))
 intro i _
 dsimp only
 have hj:=Nat.mul_le_mul_left (i+1) hJ
 have hc:=Nat.mul_le_mul_left (i+1) hC
 by_cases hb: (i+1)*b.J≤donorCaps.J∧(i+1)*b.C≤donorCaps.C
 · rw [ite_eq_left hb,ite_eq_left ⟨hj.trans hb.1,hc.trans hb.2⟩]
   exact bmt (Nat.sub_le_sub_left (Nat.mul_le_mul_left (i+1) hB) _)
     (Nat.sub_le_sub_left hj _) (Nat.sub_le_sub_left hc _)
 · rw [ite_eq_right hb]
   exact Nat.zero_le _
def capRow (b j i:ℕ) :ℕ :=
 aMt ⟨6251-(i+1)*b,1959-(i+1)*j,979⟩
theorem cofactor_zero (b:ℕ) :
  Gq ⟨b,0,0⟩ = ∑ i∈range (6251/b),capRow b 0 i:= by
 unfold Gq
 simp only [donorCaps,Jn.wD,capRow,Nat.mul_zero,Nat.sub_zero,Nat.zero_le,and_self,ite_true]
theorem cofactor_index (b j:ℕ) (hj:0<j) :
    Gq ⟨b,j,0⟩ = ∑ i∈range (min (6251/b) (1959/j)),capRow b j i:= by
  unfold Gq
  change (∑ i∈range (6251/b),if (i+1)*j≤1959∧(i+1)*0≤979
    then capRow b j i else 0)= _
  symm
  calc
    _ = ∑ i∈range (min (6251/b) (1959/j)),(if (i+1)*j≤1959∧(i+1)*0≤979
        then capRow b j i else 0) := by
      apply sum_congr rfl
      intro i hi
      have hdiv :i+1≤1959/j:=((mem_range.mp hi).trans_le (min_le_right ..))
      rw [ite_eq_left ⟨(Nat.le_div_iff_mul_le hj).mp hdiv,by simp⟩]
    _ = _:= by
      refine sum_subset (range_mono (min_le_left ..)) ?_
      intro i hi hnot
      have hm : ¬ (i+1)*j≤1959:= by
        intro h
        have hdiv :=(Nat.le_div_iff_mul_le hj).mpr h
        exact hnot (mem_range.mpr (lt_min (mem_range.mp hi) hdiv))
      simp [hm]
theorem emptySum (f :ℕ→ℕ) : (∑ i∈range 0,f i)=0:= by simp
theorem extendSum {f :ℕ→ℕ} {m n x y :ℕ}
  (h: (∑ i∈range m,f i)=x) (v :AJ.CL (fun i=>f (m+i)) n=y) :
  (∑ i∈range (m+n),f i)=x+y := by
 rw [sum_range_add,h,← AJ.bOw,v]
local notation:65 s:65 " +[" len "," val "]" => extendSum (n:=len) (y :=val) s rfl
end P5_8_6
end

end Merged_DdZtKKe0d

-- merged module DdZ1iXjHc
section Merged_DdZ1iXjHc
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming Ideal.Quotient.mkₐ→ oj,Ideal.subset_span→nq,Int.card_Icc_of_le→n5,LinearMap.range→c9,Module.finrank→cy,Nat.add_sub_of_le→lV,Nat.cast_add→lz,Nat.cast_sub→lJ,Nat.mul_le_mul_left→lI,Nat.mul_left_comm→nX,Nat.succ_eq_add_one→nI,Nat.succ_le_of_lt→ oq,P5_8_5.jetCaps→aU,mul_left_cancel₀→mD
section
set_option autoImplicit true
namespace qxVnKgd
open Finset P5_8_2
theorem sum_Icc_shift (f :ℤ→ℤ) (a b:ℤ) :
  (∑ x∈Icc a b,f x) = ∑ i∈range (b+1-a).toNat,f (a+i) := by
 rw [Int.Icc_eq_finset_map,sum_map]
 rfl
theorem sum_poly_value (f :ℕ→ℤ) (a b c d value :ℤ) (n:ℕ)
  (h : ∀ x∈range n,f x=poly a b c d x) (hv :sumFormula a b c d n = 12*value) :
  (∑ x∈range n,f x)=value := by
 rw [sum_congr rfl h]
 have ht:=(gvl a b c d n).trans hv
 omega
theorem H_even {x :ℤ} (hx :0≤x) :H (2*x)=x*(x+1) := by
 unfold H
 rw [show (2*x+1)/2=x by omega,show 2*x/2=x by omega]
 apply mD (by decide : (2:ℤ)≠0)
 linear_combination 2*twice_T hx
theorem H_odd {x :ℤ} (hx :0≤x) :H (2*x+1)=(x+1)^2 := by
 unfold H
 rw [show (2*x+1+1)/2=x+1 by omega,show (2*x+1)/2=x by omega]
 apply mD (by decide : (2:ℤ)≠0)
 linear_combination twice_T (by omega :0≤x+1)+twice_T hx
theorem sum_pairs (f :ℕ→ℤ) (n:ℕ) :
   (∑ i∈range (2*n),f i) = ∑ i∈range n,(f (2*i)+f (2*i+1)) := by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [show 2*(n+1)=(2*n+1)+1 by omega,sum_range_succ,sum_range_succ,ih,
     sum_range_succ,add_assoc]
theorem total_left: (∑ x∈region 2,score 2 x)=0x22d583b73ba := by
 change (∑ x∈(Icc (1:ℤ) 1959).sigma (fun o=>Icc (o-2641) 0),
   (961380-H x.1))= _
 rw [sum_sigma]
 simp only [sum_const,nsmul_eq_mul]
 have hh (o:ℤ) (ho:o∈Icc (1:ℤ) 1959) : (#(Icc (o-2641) 0) :ℤ)=2642-o:= by
   have :=(mem_Icc.mp ho).2
   rw [n5 _ _ (by omega)]
   omega
 rw [sum_congr rfl (fun o ho=> by rw [hh o ho]),sum_Icc_shift]
 let f (i:ℕ) :ℤ:=(2642-(1+(i:ℤ)))*(961380-H (1+(i:ℤ)))
 change (∑ i∈range (2*979+1),f i)= _
 rw [sum_range_succ,sum_pairs]
 have hp:=sum_poly_value (fun i=>f (2*i)+f (2*i+1)) 0x12e9d7af3 (-3858716) (-5271) 4
   0x22d58313d1e 979 ?_ (by decide)
 · rw [hp]
   have ht:f (2*979)=0xa369c:= by decide
   rw [ht]
   decide
 · intro i hi
   simp only [f,lz ,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
   rw [show (1+2*(i:ℤ))=2*(i:ℤ)+1 by ring,H_odd (by omega),
     show (1+(2*(i:ℤ)+1))=2*((i:ℤ)+1) by ring,H_even (by omega)]
   unfold poly
   ring
theorem total_both: (∑ x∈region 6,score 6 x)=0xa9555ac4 := by
 change (∑ x∈(Icc (2614:ℤ) 2939).sigma (fun s=>Icc (3920-s) (2*s-3920)),
  (2939-x.1)*(2940-x.1))= _
 rw [sum_sigma]
 simp only [sum_const,nsmul_eq_mul]
 have hh (s :ℤ) (hs :s∈Icc (2614:ℤ) 2939) : (#(Icc (3920-s) (2*s-3920)) :ℤ)=3*s-7839:= by
  have :=(mem_Icc.mp hs).1
  rw [n5 _ _ (by omega)]
  omega
 rw [sum_congr rfl (fun s hs=> by rw [hh s hs]),sum_Icc_shift]
 apply sum_poly_value _ 317850 315897 (-1950) 3 _ 326 _ (by decide)
 intro i _
 unfold poly
 ring
end qxVnKgd
end
section
namespace qTS2oyd
noncomputable section
open i4 P5_8 P5_8_5 MvPolynomial Filter
open aFz (GS aIz bJy anJ)
private abbrev kA (s :Jn) :=GS s.B s.J s.C
private def scale (u:Jn) (m:ℕ) :Jn:=⟨m*u.B,m*u.J,m*u.C⟩
def addCaps (a b:Jn) :Jn:=⟨a.B+b.B,a.J+b.J,a.C+b.C⟩
private def dM (a s :Jn) :Prop :=a.B≤ s.B∧a.J≤ s.J∧a.C≤ s.C
private def bF (s :Jn) :Prop :=s.J≤ s.B∧2*s.C≤ s.J
theorem jetCaps_mul {p q:BL 2} (hp:p≠0) (hq:q≠0) :
  aU (p*q)=addCaps (aU p) (aU q) := by
 simp only [aU,addCaps,totalDegree_mul_of_isDomain hp hq,
  weightedTotalDegree_mul _ _ _ hp hq,degreeOf_mul_eq hp hq]
private def mulBand (p:BL 2) (s :Jn) (h:dM (aU p) s) :
    kA (s.wD (aU p)) →ₗ[nU] kA s :=
  ((LinearMap.mulLeft nU p).domRestrict (kA (s.wD (aU p)))).codRestrict (kA s)
    (by
      intro z
      obtain ⟨hB,hJ,hC⟩:=h
      have hp:p∈kA (aU p) :=aIz.mpr ⟨le_rfl,le_rfl,le_rfl⟩
      change p*z.val∈kA s
      simpa only [Jn.wD,lV hB,lV hJ,lV hC]
        using bJy hp z.property)
private theorem mem_mulBand_range {p:BL 2} (hp:p≠0) {s :Jn}
    (h:dM (aU p) s) (x :kA s) :
    x∈c9 (mulBand p s h)↔p∣x.val := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z.val,(congrArg Subtype.val hz).symm⟩
  · rintro ⟨z,hz⟩
    have hmem:z∈kA (s.wD (aU p)) := by
      by_cases hzero :z=0
      · rw [hzero]
        exact Submodule.zero_mem _
      have hx :=aIz.mp x.property
      rw [hz,totalDegree_mul_of_isDomain hp hzero,weightedTotalDegree_mul _ _ _ hp hzero,
        degreeOf_mul_eq hp hzero] at hx
      obtain ⟨hB,hJ,hC⟩:=hx
      apply aIz.mpr
      exact ⟨by change _≤ s.B - p.totalDegree; omega,
        by change _≤ s.J - p.weightedTotalDegree Fin.val; omega,
        by change _≤ s.C - p.degreeOf (Fin.last 2); omega⟩
    exact ⟨⟨z,hmem⟩,Subtype.ext hz.symm⟩
private theorem rank_mulBand {p:BL 2} (hp:p≠0) {s :Jn}
  (h:dM (aU p) s) :
  cy nU (c9 (mulBand p s h)) =
    cy nU (kA (s.wD (aU p))) := by
 apply LinearMap.finrank_range_of_inj
 intro y z hyz
 exact Subtype.ext (mD hp (congrArg Subtype.val hyz))
private theorem quotient_dim {L R:BL 2} (hL:L≠0) (hR:R≠0)
    (hc:IsRelPrime L R) (s :Jn) (hLs :dM (aU L) s) (hRs :dM (aU R) s)
    (hLRs :dM (aU (L*R)) s) :
    cy nU ((kA s).map (oj nU (ke L R)).toLinearMap) +
        cy nU (kA (s.wD (aU L))) +
        cy nU (kA (s.wD (aU R))) ≤
      cy nU (kA s)+Module.finrank nU (kA (s.wD (aU (L*R)))) := by
  let U:=c9 (mulBand L s hLs)
  let V:=c9 (mulBand R s hRs)
  let W:=c9 (mulBand (L*R) s hLRs)
  let q:=(oj nU (ke L R)).toLinearMap.domRestrict (kA s)
  have hLR:=mul_ne_zero hL hR
  have hInf :U ⊓ V=W:= by
    ext x
    change (x∈U∧x∈V)↔x∈W
    rw [mem_mulBand_range hL,mem_mulBand_range hR,mem_mulBand_range hLR]
    exact ⟨fun ⟨h₁,h₂⟩=>hc.mul_dvd h₁ h₂,
      fun h=>⟨(show L∣L*R from ⟨R,rfl⟩).trans h,
        (show R∣L*R from ⟨L,mul_comm _ _⟩).trans h⟩⟩
  have hker {p:BL 2} (hp:p≠0) (hs :dM (aU p) s)
      (hi:p∈ke L R) :c9 (mulBand p s hs)≤LinearMap.ker q:= by
    intro x hx
    obtain ⟨z,hz⟩:=(mem_mulBand_range hp hs x).mp hx
    apply LinearMap.mem_ker.mpr
    change Ideal.Quotient.mk (ke L R) x.val=0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hz,mul_comm]
    exact (ke L R).mul_mem_left z hi
  have hSup:U ⊔ V≤LinearMap.ker q:=sup_le
    (hker hL hLs (nq (by simp))) (hker hR hRs (nq (by simp)))
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hInf,rank_mulBand hL,rank_mulBand hR,rank_mulBand hLR] at hdim
  have hle :=Submodule.finrank_mono hSup
  have hq:=q.finrank_range_add_finrank_ker
  rw [show c9 q=(kA s).map _ from LinearMap.range_domRestrict _ _] at hq
  omega
private theorem shifted_chamber (u a :Jn) (hC:0< u.C) (hCJ:2*u.C< u.J)
  (hJB:u.J< u.B) :
  ∀ᶠ m:ℕ in atTop,dM a (scale u m)∧bF ((scale u m).wD a) := by
 filter_upwards [eventually_ge_atTop (a.B+a.J+a.C)] with m hm
 have h₁:=lI m (oq hJB)
 have h₂:=lI m (oq hCJ)
 rw [nI,Nat.mul_add,Nat.mul_one] at h₁
 rw [nI,Nat.mul_add,Nat.mul_one,nX m 2] at h₂
 have h₃:m≤ m*u.C:=Nat.le_mul_of_pos_right _ hC
 simp only [dM,bF,scale,Jn.wD]
 omega
private theorem spent_count {s a :Jn} (ha :dM a s) (h:bF (s.wD a)) :
  (cy nU (kA (s.wD a)) :ℚ) =
    anJ ((s.B:ℚ)-a.B) ((s.J:ℚ)-a.J) ((s.C:ℚ)-a.C) := by
 obtain ⟨hB,hJ,hC⟩:=ha
 simpa only [Jn.wD,lJ hB,lJ hJ,lJ hC] using
  cxd.proof (s.wD a).B (s.wD a).J (s.wD a).C h.1 h.2
theorem proof :P5_8_5.c2 := by
 intro L R hL hR hc u hC hCJ hJB
 let a :=aU L
 let b:=aU R
 have hLR:=jetCaps_mul hL hR
 filter_upwards [shifted_chamber u a hC hCJ hJB,shifted_chamber u b hC hCJ hJB,
   shifted_chamber u (addCaps a b) hC hCJ hJB] with m ha hb hab
 let s :=scale u m
 have h₀:bF s := by
   refine ⟨lI m hJB.le,?_⟩
   simpa only [s,scale,nX m 2] using lI m hCJ.le
 have hnat :=quotient_dim hL hR hc s ha.1 hb.1 (hLR.symm ▸ hab.1)
 have hq:=(Nat.cast_le (α:=ℚ)).mpr hnat
 change ((cy nU (aEl (ke L R) u m) +
     cy nU (kA (s.wD a))+Module.finrank nU (kA (s.wD b)) :ℕ) :ℚ) ≤
   ((cy nU (kA s)+Module.finrank nU (kA (s.wD (aU (L*R)))) :ℕ) :ℚ) at hq
 rw [lz ,lz ,lz ,spent_count ha.1 ha.2,spent_count hb.1 hb.2,
   cxd.proof s.B s.J s.C h₀.1 h₀.2,hLR,spent_count hab.1 hab.2] at hq
 simp only [s,scale,addCaps,Nat.cast_mul,lz ,← sub_sub] at hq
 change (cy nU (aEl (ke L R) u m) :ℚ)≤boxDifference u a b m
 unfold boxDifference
 linarith only [hq]
end
end qTS2oyd
end

end Merged_DdZ1iXjHc
