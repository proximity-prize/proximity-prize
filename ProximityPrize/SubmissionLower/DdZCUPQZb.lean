import ProximityPrize.SubmissionLower.DdA3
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
import ArkLib.ToMathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.Algebra.MvPolynomial.Coeff
import ProximityPrize.SubmissionLower.RingHomShortcuts
set_option Elab.async false

-- merge9 module DdB6
section Merged_DdB6
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 12000
open _root_ renaming CharP.cast_eq_zero_iff→v9,DFunLike.congr_fun→xu,Equiv.apply_symm_apply→vk,Equiv.optionCongr→qU,Fin.last→cy,Fin.lastCases→t8,Finset.card_le_card→uJ,Finset.single_le_sum→wR,Finset.sum_add_distrib→wY,Finset.sum_le_sum→t3,Function.Injective→qJ,Irreducible→ oz,Multiset.count_le_of_le→vj,Multiset.prod_eq_zero_iff→uh,Multiset.toFinset_prod_dvd_prod→t6,MvPolynomial.X→nX,MvPolynomial.aeval→n5,MvPolynomial.aeval_eq_eval→ oy,MvPolynomial.aeval_monomialPoint→t9,MvPolynomial.affineHilbertPolynomial→pL,MvPolynomial.cappedDegreeMixedVolume→sH,MvPolynomial.degreeOf_def→u9,MvPolynomial.degreeOf_le_totalDegree→vH,MvPolynomial.degrees_map_le→xW,MvPolynomial.eval→lI,MvPolynomial.map→ oq,MvPolynomial.map_injective→vG,MvPolynomial.mem_vanishingIdeal_iff→pC,MvPolynomial.monomialLift→p9,MvPolynomial.monomialPoint→ oD,MvPolynomial.optionEquivRight→x7,MvPolynomial.ringHom_ext→wA,MvPolynomial.sum_weightedTotalDegree_le_of_prod_dvd→qm,MvPolynomial.support_map_of_injective→xI,MvPolynomial.totalDegree_monomialLift_le_one→vw,MvPolynomial.vanishingIdeal→pz,MvPolynomial.weightedTotalDegree_le_of_dvd→vl,MvPolynomial.weightedTotalDegree_piSingle→u8,MvPolynomial.weightedTotalDegree_rename_of_injective→vh,Nat.add_le_add_left→u5,Nat.mul_le_mul_left→nI,Nat.mul_le_mul_right→qM,Nat.mul_one→th,Nat.pos_of_ne_zero→pU,Nat.sub_le_sub_right→sS,Pi.single→p7,Polynomial.coeff_map→uz,Polynomial.eval₂_eq_eval_map→wB
open _root_ renaming Polynomial.hasseDeriv→pG,Polynomial.map_zero→xm,Polynomial.taylor_coeff→v8,PolynomialDifferential.DifferentialPolynomial→aU,PolynomialDifferential.JetVariable→lV,PolynomialDifferential.differentialSpecialization→lz,PolynomialDifferential.differentialSpecializationHom→p6,PolynomialDifferential.jetDegree→mD,PolynomialDifferential.jetTotalDegree→ ov,PolynomialDifferential.rationalTaylorPolynomial→sI,PolynomialDifferential.separant→nq,StrongNormalizationMonoid→t7,UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors→qz,UniqueFactorizationMonoid.normalizedFactors→qx,UniqueFactorizationMonoid.prod_normalizedFactors→p5,UniqueFactorizationMonoid.strongNormalizationMonoid→t5,aeA.view→pQ,congrArg→ oK,finSuccEquivLast→qy,i4.center→c9,i4.embed→lJ,i4.indexWeight→qG,le_max_left→vi,le_max_right→xL,le_rfl→ oY,map_dvd→ oZ,map_mul→ oj,map_multiset_prod→uW,map_zero→ ox,ne_zero_of_dvd_ne_zero→vZ,zero_dvd_iff→t4
set_option autoImplicit true
section
namespace a9N
noncomputable section
open scoped BigOperators
private theorem beA {a b c C t d:ℕ} (hc:0<c) (hC:c≤C)
  (ht:a*t≤2*b) (hd:d+a*c^2≤(2*c - 1)*b) :
  d+a*c^2+a*((C - c)*t)≤(2*C - 1)*b:= by
 have hincr :=nI (C - c) ht
 have he :2*C - 1=(2*c - 1)+2*(C - c) := by omega
 rw [he,Nat.add_mul]
 rw [show a*((C - c)*t)=(C - c)*(a*t) by ring,
  show 2*(C - c)*b=(C - c)*(2*b) by ring]
 exact Nat.add_le_add hd hincr
theorem bAW {ι:Type*} (T:Finset ι) (b c d:ι→ℕ) (B a cap:ℕ)
    (hb : ∑ i∈T,b i≤B) (hc : ∑ i∈T,c i≤ cap) (hB:a*cap≤B)
    (hbase : ∀ i∈T,a*c i≤b i)
    (hzero : ∀ i∈T,c i=0→d i≤b i)
    (hpos : ∀ i∈T,0<c i→d i+a*(c i)^2≤(2*c i - 1)*b i) :
    ∑ i∈T,d i≤ max B ((2*cap - 1)*B-a*cap^2) := by
  let C := ∑ i∈T,c i
  have hci (i:ι) (hi:i∈T) :c i≤C:=wR (fun j _=>Nat.zero_le (c j)) hi
  by_cases hC:C=0
  · have h:=(Finset.sum_le_sum fun i hi=>hzero i hi (by have :=hci i hi; omega)).trans hb
    exact h.trans (vi  _ _)
  have hCpos :=pU hC
  have hterm (i:ι) (hi:i∈T) :d i+a*(C*c i)≤(2*C - 1)*b i:= by
    by_cases hi₀:c i=0
    · rw [hi₀,Nat.mul_zero,Nat.mul_zero,Nat.add_zero]
      exact (hzero i hi hi₀).trans (by
        simpa using qM (b i) (show 1≤2*C - 1 by omega))
    · have h:=beA (pU hi₀) (hci i hi)
        ((hbase i hi).trans (by omega :b i≤2*b i)) (hpos i hi (pU hi₀))
      have he :C=c i+(C - c i) := by have :=hci i hi; omega
      have hweight:a*(C*c i)=a*(c i)^2+a*((C - c i)*c i) := by
        calc
          _=a*((c i+(C - c i))*c i) :=oK (fun n=>a*(n*c i)) he
          _ = _:= by ring
      rw [hweight,← Nat.add_assoc]
      exact h
  have hs : (∑ i∈T,(d i+a*(C*c i)))≤(2*C - 1)*B :=
    (t3 hterm).trans (by
      rw [← Finset.mul_sum]
      exact nI _ hb)
  have hjoint: (∑ i∈T,d i)+a*C ^2≤(2*C - 1)*B:= by
    simp only [wY ,← Nat.mul_assoc,← Finset.mul_sum] at hs
    change (∑ i∈T,d i)+(a*C)*C≤_ at hs
    rwa [Nat.mul_assoc,← pow_two] at hs
  have ha :a*(cap+C)≤2*B:= by
    calc
      _≤a*(cap+cap) :=nI _ (u5 hc cap)
      _=2*(a*cap) := by ring
      _≤_:=nI 2 hB
  have hfinal:=beA hCpos hc ha hjoint
  have he :cap=C+(cap - C) := by omega
  have hsq:a*C ^2+a*((cap - C)*(cap+C))=a*cap^2 := by
    calc
      _=a*C ^2+a*((cap - C)*((C+(cap - C))+C)) := by
        exact oK (fun n=>a*C ^2+a*((cap - C)*(n+C))) he
      _=a*(C+(cap - C))^2 := by ring
      _ = _:= by rw [← he]
  exact (Nat.le_sub_of_add_le (by simpa only [Nat.add_assoc,hsq] using hfinal)).trans
    (xL  _ _)
end
end a9N
end
section
namespace byX
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open i4 Polynomial PolynomialDifferential
open scoped BigOperators
def Yb (G:aU K 1) :aU nU 1 :=
 oq lJ G
def initial :aU K 1 →+* BL 1 :=
  (n5 (R:=nU) (fun i:Option (Fin 2) =>
    i.elim (MvPolynomial.C c9) nX)).toRingHom.comp
    (oq lJ)
def sep (G:aU K 1) :BL 1 :=
 initialJetSeparant c9 (Yb G)
def denominator (G:aU K 1) :BL 1 :=
 sep G^t₁
private def RG:(Polynomial K) →+* nU :=
 (algebraMap FX nU).comp (algebraMap (Polynomial K) FX)
private theorem bch:qJ RG :=
 (algebraMap FX nU).injective.comp (IsFractionRing.injective (Polynomial K) FX)
theorem b6i:qJ initial := by
 have h:initial=(oq RG).comp
     (x7 K (Fin 2)).toRingHom:= by
   apply wA
   · intro a
     simp [initial,RG,lJ]
   · intro j
     cases j <;> simp [initial,RG,c9]
 rw [h]
 exact (vG _ bch).comp
   (x7 K (Fin 2)).injective
theorem eov (G:aU K 1) :
   (initial G).totalDegree≤ov G :=
 (totalDegree_initialJetEquation_le c9 (Yb G)).trans
   (jetTotalDegree_map_le lJ G)
theorem cVi (G:aU K 1) :
  (initial G).degreeOf (cy 1)≤ mD G (cy 1) := by
 apply (degreeOf_initialJetEquation_le c9 (Yb G)).trans
 simpa only [Yb,mD,u9] using
  vj (some (cy 1))
    (xW (p:=G) (f :=lJ))
private theorem ayP:TaylorExponentSufficient 1 k t₁ :=
 taylorExponentSufficient_firstOrder_tight N
private def cpv (z :nU) (l i:ℕ) :nU :=
 (l.choose i:nU)*z^(l-i)
private theorem cGn {m:ℕ} (z :nU) (a :Fin m→nU) (i:ℕ) :
   (taylor z (∑ l:Fin m,monomial l.val (a l))).coeff i =
     ∑ l:Fin m,cpv z l.val i*a l:= by
 rw [map_sum,Polynomial.finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro l _
 rw [v8 ,Polynomial.hasseDeriv_monomial,Polynomial.eval_monomial]
 unfold cpv
 ring
private theorem fUe {P:(Polynomial nU)} (hP:P.degree<k) (i:ℕ) :
  awb (fun j=>P.coeff j.val) i=(taylor c9 P).coeff i:= by
 have hnat :P.natDegree<k := by
  by_cases hz :P=0
  · simpa only [hz,Polynomial.natDegree_zero] using (by decide :0<k)
  · exact (Polynomial.natDegree_lt_iff_degree_lt hz).2 hP
 have hsum:P = ∑ l:Fin k,monomial l.val (P.coeff l.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun j=>monomial j (P.coeff j))]
  exact P.as_sum_range' _ hnat
 exact (cGn c9 (fun j:Fin k=>P.coeff j.val) i).symm.trans
  (oK (fun P:(Polynomial nU)=>(taylor c9 P).coeff i) hsum.symm)
private def CJ (G:aU K 1) (l:Fin k) :BL 1 :=
 commonTaylorNumerator c9 (Yb G) t₁ l.val
private def combine {m:ℕ} (P:Fin m→BL 1) (i:ℕ) :BL 1 :=
 ∑ l:Fin m,MvPolynomial.C (cpv (-center) l.val i)*P l
def bY (G:aU K 1) (g:BL 1) :Chart 1 :=
 ⟨g,denominator G,fun i=>combine (CJ G) i.val⟩
private theorem b0p (s :Source) (G:aU K 1)
  (hT:ov G≤H s) (hI:mD G (cy 1)≤I₁ s) :
  aOa s (denominator G) := by
 have ht: (sep G).totalDegree≤H s - 1 :=
  (totalDegree_initialJetSeparant_le c9 (Yb G)).trans
    (sS ((jetTotalDegree_map_le lJ G).trans hT) 1)
 have hi: (sep G).degreeOf (cy 1)≤I₁ s - 1 := by
  rw [sep,← pderiv_last_initialJetEquation]
  exact (MvPolynomial.degreeOf_pderiv_le_sub_one _ _).trans
    (sS ((cVi G).trans hI) 1)
 have hdt: (denominator G).totalDegree≤a₁ s :=
  (MvPolynomial.totalDegree_pow _ _).trans
    ((nI _ ht).trans (Nat.le_add_left _ _))
 refine ⟨hdt,le_min ((vH _ _).trans hdt) ?_⟩
 exact (MvPolynomial.degreeOf_pow_le _ _ _).trans
  ((nI _ hi).trans (by unfold k; omega))
private theorem eJn (s :Source) (G:aU K 1)
    (hIpos :0<I₁ s) (hT:ov G≤H s)
    (hI:mD G (cy 1)≤I₁ s) (l:Fin k) :
    aOa s (CJ G l) := by
  have htd: (CJ G l).totalDegree≤a₁ s :=
    (totalDegree_commonTaylorNumerator_le c9 (Yb G) (ayP l)).trans
      (u5 (nI t₁
        (sS ((jetTotalDegree_map_le lJ G).trans hT) 1)) 1)
  refine ⟨htd,le_min ((vH _ _).trans htd) ?_⟩
  have hm: (Yb G).degreeOf (some (1 :Fin 2))≤I₁ s := by
    rw [show (1 :Fin 2)=cy 1 from rfl]
    apply le_trans _ hI
    simpa only [Yb,mD,u9] using
      (vj (some (cy 1))
        (xW (p:=G) (f :=lJ)))
  exact (degreeOf_commonTaylorNumerator_firstOrder_le c9 (Yb G)
    (I₁ s) k t₁ ayP hm l).trans (by
      have hl:=l.isLt
      omega)
private theorem dNV (s :Source) {m:ℕ} (P:Fin m→BL 1)
   (h : ∀ l,aOa s (P l)) (i:ℕ) :aOa s (combine P i) := by
 unfold aOa combine
 constructor
 · apply MvPolynomial.totalDegree_finsetSum_le
   intro l _
   exact (MvPolynomial.totalDegree_mul _ _).trans (by
     simpa only [MvPolynomial.totalDegree_C,zero_add] using (h l).1)
 · apply (MvPolynomial.degreeOf_sum_le _ _ _).trans
   apply Finset.sup_le
   intro l _
   exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (by
     simpa only [MvPolynomial.degreeOf_C,zero_add] using (h l).2)
theorem dIk (s :Source) (G:aU K 1)
  (hIpos :0<I₁ s) (hT:ov G≤H s)
  (hI:mD G (cy 1)≤I₁ s) (g:BL 1) :
  aOa s (bY G g).denominator ∧ ∀ i,aOa s ((bY G g).numerator i) := by
 simp only [bY]
 exact ⟨b0p s G hT hI,fun i:Fin k =>
  dNV s (m:=k) (CJ G) (eJn s G hIpos hT hI) i.val⟩
private theorem d2a {m:ℕ} (u:Fin 2→nU) (P:Fin m→BL 1)
   (d:nU) (hd:d≠0) (a :Fin m→nU) (h : ∀ l,lI u (P l)=d*a l)
   (i:ℕ) :lI u (combine P i)/d =
     (taylor (-center) (∑ l:Fin m,monomial l.val (a l))).coeff i:= by
 rw [cGn,combine,map_sum,div_eq_mul_inv,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro l _
 rw [oj,MvPolynomial.eval_C,h]
 field_simp
set_option maxRecDepth 200000 in
private theorem c2Z (G:aU K 1) (g:BL 1)
    (u:Fin 2→nU) (hu:lI u (denominator G)≠0) (i:Fin k) :
    (bY G g).output u i =
      (sI c9 (Yb G) k u).coeff i.val := by
  have hS:n5 u (sep G)≠0:= by
    intro hz
    apply hu
    change lI u (sep G^t₁)=0
    rw [map_pow,← oy ,hz,zero_pow (by decide :t₁≠0)]
  have he (l:Fin k) :lI u (CJ G l) =
      lI u (denominator G) *
        rationalTaylorCoefficient c9 (Yb G) u l.val := by
    simpa only [CJ,denominator,sep,map_pow,oy] using
      aeval_commonTaylorNumerator c9 (Yb G) u (ayP l) hS
  simp only [Chart.output,bY,sI,Polynomial.centeredCoefficientPrefix]
  exact d2a (m:=k) u (CJ G) (lI u (denominator G)) hu
    (fun l:Fin k=>rationalTaylorCoefficient c9 (Yb G) u l.val) he i.val
set_option maxRecDepth 200000 in
theorem bct (G:aU K 1) {g:BL 1}
  (hg:oz g) (hS : ¬ g∣denominator G) :aAQ (bY G g) := by
 refine ⟨hg,hS,?_⟩
 intro u hu j
 have hd:lI u (denominator G)≠0:=hu.2
 let P:=sI c9 (Yb G) k u
 have hout: (bY G g).output u=fun i=>P.coeff i.val := by
  funext i
  exact c2Z G g u hd i
 have hP:P.degree<k :=Polynomial.degree_centeredCoefficientPrefix_lt _ _ _
 rw [hout,fUe hP]
 have h:=congrFun (polynomialJet_rationalTaylorPolynomial c9 (Yb G)
  (show 1<k by decide) u) j
 change Polynomial.hasseCoeffAt c9 j.val P=u j at h
 rw [Polynomial.hasseCoeffAt_apply,← v8] at h
 exact h
def mark (f :(Polynomial K)) :Fin 2→nU :=
 polynomialJet c9 (f.map lJ)
private theorem d2z (f :(Polynomial K)) : (f.map lJ).eval c9=RG f := by
 rw [Polynomial.eval_map]
 change Polynomial.eval₂RingHom lJ c9 f=RG f
 congr 1
 apply Polynomial.ringHom_ext
 · intro a
   simp [RG,lJ]
 · simp [RG,c9]
private theorem cM6 (G:aU K 1) (f :(Polynomial K)) :
   jetEvaluation (Yb G) c9 (mark f) =
     RG (lz G f) := by
 rw [mark,← eval_differentialSpecialization,Yb,
   ← map_differentialSpecialization,d2z]
theorem eos (G:aU K 1) (f :(Polynomial K))
  (h:lz G f=0) :lI (mark f) (initial G)=0:= by
 change lI (mark f) (initialJetEquation c9 (Yb G))=0
 rw [← oy ,aeval_initialJetEquation,cM6,h,ox]
private theorem ddu (G:aU K 1) (f :(Polynomial K))
  (h:lz (nq G (cy 1)) f≠0) :
  lI (mark f) (sep G)≠0:= by
 rw [← oy ,sep,aeval_initialJetSeparant,Yb,← map_separant]
 exact fun hz=>h (bch ((cM6 _ _).symm.trans (hz.trans (ox _).symm)))
theorem b0r (G:aU K 1) (f :(Polynomial K))
  (h:lz (nq G (cy 1)) f≠0) :
  lI (mark f) (denominator G)≠0:= by
 rw [denominator,map_pow]
 exact pow_ne_zero _ (ddu G f h)
theorem dIp (G:aU K 1) (g:BL 1) (f :(Polynomial K))
  (hf :f.degree<k) (h:lz G f=0)
  (hs :lz (nq G (cy 1)) f≠0)
  (hg:lI (mark f) g=0) :Gp f∈(bY G g).aN8:= by
 let _:CharP nU p:=charP_of_injective_ringHom embed.injective p
 have hpiv : ∀ i:ℕ,1< i→i<k→(i.choose 1 :nU)≠0:= by
  intro i hlo hhi hz
  rw [Nat.choose_one_right] at hz
  have hdiv :=(v9 nU p i).mp hz
  exact (Nat.not_dvd_of_pos_of_lt (by omega) (hhi.trans (by decide :k<p))) hdiv
 have hsol:lz (Yb G) (f.map lJ)=0:= by
  rw [Yb,← map_differentialSpecialization,h,xm]
 have hsep:jetEvaluation (nq (Yb G) (cy 1)) c9 (mark f)≠0:= by
  rw [← aeval_initialJetSeparant,oy]
  exact ddu G f hs
 have hdeg: (f.map lJ).degree<k :=Polynomial.degree_map_le.trans_lt hf
 have hr :=rationalTaylorPolynomial_polynomialJet c9 (Yb G) (f.map lJ)
  hsol hsep hdeg hpiv
 refine ⟨mark f,⟨hg,b0r G f hs⟩,?_⟩
 funext i
 rw [c2Z G g (mark f) (b0r G f hs),mark,hr,uz]
 rfl
end
end byX
end
section
namespace a9N
noncomputable section
open i4 Polynomial PolynomialDifferential MvPolynomial yP.Xf
def FT (G:aU K 2) :aU K 1 :=
 let P:=Wz 1 G
 let c:=P.natDegree
 if c=0 then P.coeff 0 else P.resultant P.derivative c (c - 1)
def aoj (a :ℕ) (w:lV 1→ℕ) (v :lV 2) :ℕ :=
 (aks 1 v).elim a w
private def ajm:K →+* (Polynomial aR.ao) :=
 Polynomial.C.comp aR.embed
private theorem bXD:qJ ajm :=
 Polynomial.C_injective.comp (RingHom.injective aR.embed)
private def azy :lV 1 ≃ Fin 3:=(finSuccEquiv 2).symm
private def a4F:lV 2 ≃ Fin 4 :=
 ((aks 1).trans (qU azy)).trans finSuccEquivLast.symm
private def aOF:aU K 1 →+* aR.af 3 :=
 (oq ajm).comp (rename (R:=K) azy).toRingHom
private theorem eyB:qJ aOF :=
 (vG ajm bXD).comp (rename_injective _ azy.injective)
private def row (G:aU K 2) :aR.af 4 :=
 oq ajm (rename a4F G)
private def rowWeight (a :ℕ) (w:lV 1→ℕ) (j:Fin 4) :ℕ :=
 (qy j).elim a (w ∘ azy.symm)
private theorem c86 (a :ℕ) (w:lV 1→ℕ) :
 rowWeight a w (cy 3)=a := by simp only [rowWeight,finSuccEquivLast_last,Option.elim_none]
private theorem bvo (a :ℕ) (w:lV 1→ℕ) (G:aU K 2) :
   (row G).weightedTotalDegree (rowWeight a w)=G.weightedTotalDegree (aoj a w) := by
 have hm: (row G).weightedTotalDegree (rowWeight a w) =
     (rename a4F G).weightedTotalDegree (rowWeight a w) := by
   rw [row]; simp only [weightedTotalDegree,xI _ bXD]
 rw [hm,vh a4F.injective]
 congr 1
 funext v
 change (qy (finSuccEquivLast.symm
   (qU azy (aks 1 v)))).elim a (w ∘ azy.symm)= _
 rw [vk]
 unfold aoj
 cases aks 1 v <;> simp
private theorem cY9 (a :ℕ) (w:lV 1→ℕ) (R:aU K 1) :
   (aOF R).weightedTotalDegree (fun j=>rowWeight a w j.castSucc)=R.weightedTotalDegree w:= by
 have hm: (aOF R).weightedTotalDegree (fun j=>rowWeight a w j.castSucc) =
     (rename azy R).weightedTotalDegree (fun j=>rowWeight a w j.castSucc) := by
   change (oq ajm (rename azy R)).weightedTotalDegree _ = _
   simp only [weightedTotalDegree,xI _ bXD]
 rw [hm,vh azy.injective]
 congr 1
 funext v
 simp [rowWeight,finSuccEquivLast_castSucc]
private theorem cvi (G:aU K 2) :
    pQ (row G)=(Wz 1 G).map aOF:= by
  have he :aeA.view.toRingHom.comp ((oq ajm).comp (rename (R:=K) a4F).toRingHom) =
      (Polynomial.mapRingHom aOF).comp (Wz 1).toRingHom:= by
    apply wA
    · intro x
      simp [pQ,Wz,HC,aOF]
    · intro v
      change pQ (row (nX v)) =
        (Wz 1 (nX v)).map aOF
      have hX:row (nX v)=nX (a4F v) := by simp [row]
      rw [hX]
      change optionEquivLeft (Polynomial aR.ao) (Fin 3)
          (rename qy (nX (a4F v))) =
        (optionEquivLeft K (lV 1) (rename (aks 1) (nX v))).map
          aOF
      simp only [rename_X]
      rw [show qy (a4F v)=qU azy
        (aks 1 v) from vk _ _]
      cases aks 1 v with
      | none=>simp
      | some j =>
        simp only [Equiv.optionCongr_apply,Option.map_some,optionEquivLeft_X_some,Polynomial.map_C]
        congr 1
        change nX (azy j)=oq ajm
          (rename azy (nX j))
        simp
  exact xu he G
private theorem a8c (G:aU K 2) :
  (pQ (row G)).natDegree=(Wz 1 G).natDegree := by
 rw [cvi,natDegree_map_eq_of_injective eyB]
private theorem c9d (G:aU K 2) :
   aeA.elimination (row G)=aOF (FT G) := by
 unfold aeA.elimination FT
 simp only [a8c]
 split_ifs
 · rw [cvi,uz]
 · rw [cvi,derivative_map,resultant_map_map]
theorem b1q (a :ℕ) (w:lV 1→ℕ) (G:aU K 2) :
   let c:=mD G (cy 2)
   a*c≤G.weightedTotalDegree (aoj a w) ∧
   (c=0→(FT G).weightedTotalDegree w≤G.weightedTotalDegree (aoj a w)) ∧
   (0<c→(FT G).weightedTotalDegree w+a*c^2 ≤
     (2*c-1)*G.weightedTotalDegree (aoj a w)) := by
 have hc:=a8c G
 rw [ctL] at hc
 have hb:=aeA.biB (rowWeight a w) (row G)
   (pQ (row G)).natDegree oY
 rw [c86,hc,bvo] at hb
 refine ⟨(Nat.le_add_left _ _).trans hb,?_,?_⟩
 · intro hz
   have h:=aeA.cLA (rowWeight a w) (row G) (hc.trans hz)
   rwa [c9d,cY9,bvo] at h
 · intro hp
   have h:=aeA.cLz (rowWeight a w) (row G) (hc.symm ▸ hp)
   dsimp only at h
   rwa [c9d,cY9,c86,hc,bvo] at h
end
end a9N
end
section
namespace a9N
noncomputable section
open i4 Polynomial PolynomialDifferential MvPolynomial yP.Xf UniqueFactorizationMonoid
open scoped BigOperators
private theorem d0W {G:aU K 2} (hG:oz G)
    (hchar :mD G (cy 2)<p) :FT G≠0:= by
  let P:=Wz 1 G
  let c:=P.natDegree
  have hi:oz P:=(MulEquiv.irreducible_iff (Wz 1).toMulEquiv).mpr hG
  change (if c=0 then P.coeff 0 else P.resultant P.derivative c (c-1))≠0
  by_cases h:c=0
  · have hn:=leadingCoeff_ne_zero.mpr hi.ne_zero
    change P.coeff c≠0 at hn
    simpa only [h,ite_true] using hn
  · have hlt:c<p:=(ctL 1 G).trans_lt hchar
    have hcast: (c:K)≠0:= by
      intro hz
      exact (not_le_of_gt hlt) (Nat.le_of_dvd (pU h)
        ((v9 K p c).mp hz))
    have hc: (c:aU K 1)≠0:= by
      simpa only [map_natCast,ox] using (MvPolynomial.C_injective _ K).ne hcast
    have hder :P.derivative≠0:= by
      intro hz
      have hindex :c - 1+1=c:= by omega
      have hz' := oK (fun R:Polynomial (aU K 1)=>R.coeff (c-1)) hz
      rw [coeff_derivative,← Nat.cast_succ,Nat.succ_eq_add_one,hindex,coeff_zero] at hz'
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero) hc hz'
    simpa only [ite_eq_right h] using resultant_derivative_ne_zero_of_irreducible P hi hder
private theorem d0Y (G:aU K 2) (f :(Polynomial K))
   (hG:lz G f=0)
   (hsep:lz (nq G (cy 2)) f=0) :
   lz (FT G) f=0:= by
 let P:=Wz 1 G
 let ψ:=(p6 (d:=1) f).toRingHom
 have he :P.eval₂ ψ (pG 2 f)=0:=(bxT 1 G f).trans hG
 change ψ (if P.natDegree=0 then P.coeff 0 else
   P.resultant P.derivative P.natDegree (P.natDegree - 1))=0
 by_cases hc:P.natDegree=0
 · rw [ite_eq_left hc]
   have h:=oK (fun R:Polynomial (aU K 1) =>
     R.eval₂ ψ (pG 2 f)) (eq_C_of_natDegree_eq_zero hc)
   change P.eval₂ ψ (pG 2 f)= _ at h
   rw [Polynomial.eval₂_C] at h
   exact h.symm.trans he
 · rw [ite_eq_right hc]
   have hd:P.derivative.eval₂ ψ (pG 2 f)=0:= by
     change (Wz 1 G).derivative.eval₂ ψ _=0
     rw [dhw,bxT]
     exact hsep
   exact map_resultant_eq_zero_of_common_root ψ P P.derivative oY
     (natDegree_derivative_le P) (Or.inl hc) (pG 2 f)
     ((wB ψ).symm.trans he) ((wB ψ).symm.trans hd)
private theorem eoz :aoj 1 jetDegreeWeight=jetDegreeWeight:= by
 funext v
 rcases v with _ | j
 · simp [aoj]
 · induction j using t8 with
   | last=>simp only [aoj,bO5,Option.elim_none,jetDegreeWeight_some]
   | cast j=>simp [aoj]
private theorem eoy :aoj 2 qG=i4.indexWeight:= by
 funext v
 rcases v with _ | j
 · simp [aoj,qG]
 · induction j using t8 with
   | last =>
     rw [aoj,bO5]
     rfl
   | cast j=>simp [aoj,i4.indexWeight]
private theorem eIq:qG=(p7 (some (cy 1)) 1 :lV 1→ℕ) := by
  funext v
  rcases v with _ | j
  · simp [qG]
  · induction j using t8 with
    | last =>
      change 1=(p7 (some (cy 1)) 1 :lV 1→ℕ) (some (cy 1))
      simp only [Pi.single_eq_same]
    | cast j =>
      have hne :some j.castSucc≠some (cy 1) :=
        (Option.some_injective _).ne (Fin.castSucc_ne_last j)
      rw [Pi.single_eq_of_ne hne]
      change j.val=0
      omega
theorem proof :i4.c5:= by
  classical
  intro s hs Q hQ
  obtain ⟨hq,hb,hj,hc⟩:=hQ
  let _:t7 (aU K 2) :=
    t5
  let A:=qx Q
  let T:=A.toFinset
  let c (G:aU K 2) :=mD G (cy 2)
  let Q₁:aU K 1 := ∏ G∈T,FT G
  have hmem (G) (hG:G∈T) :G∈A:=Multiset.mem_toFinset.mp hG
  have hirr (G) (hG:G∈T) :oz G :=
    irreducible_of_normalized_factor G (hmem G hG)
  have hdvd: (∏ G∈T,G)∣Q :=
    (t6 A).trans (p5 hq).dvd
  have hcSum : ∑ G∈T,c G≤ s.C:= by
    let w:lV 2→ℕ:=p7 (some (cy 2)) 1
    have hh:=qm w T id hq hdvd
    exact (by simpa only [w,id_eq,weightedTotalDegree_piSingle,jetDegree,c] using hh :
      (∑ G∈T,c G)≤jetDegree Q (Fin.last 2)).trans hc
  have h2 :2≤ s.B:= by have :=hs.top_pos; have :=hs.index_top; have :=hs.aQV; omega
  have hC:s.C<p:= calc
    s.C≤ s.B:= by have :=hs.index_top; have :=hs.aQV; omega
    _=s.B*1 :=(th _).symm
    _≤ s.B*(s.B - 1) :=nI _ (by omega)
    _≤ max N (s.B*(s.B-1)) :=xL _ _
    _<p:=hs.characteristic
  have he (G) (hG:G∈T) :FT G≠0 :=
    d0W (hirr G hG)
      (((wR (fun i _=>Nat.zero_le (c i)) hG).trans hcSum).trans_lt hC)
  have hweight (a B:ℕ) (w:lV 1→ℕ)
      (hB:a*s.C≤B) (hQw:Q.weightedTotalDegree (aoj a w)≤B) :
      Q₁.weightedTotalDegree w≤ max B ((2*s.C-1)*B-a*s.C^2) := by
    rw [show Q₁ = ∏ G∈T,FT G from rfl,weightedTotalDegree_prod w T _ he]
    apply bAW T (fun G=>G.weightedTotalDegree (aoj a w)) c
      (fun G=>(FT G).weightedTotalDegree w) B a s.C
      ((qm _ T id hq hdvd).trans hQw) hcSum hB
    · exact fun G _=>(b1q a w G).1
    · exact fun G _=>(b1q a w G).2.1
    · exact fun G _=>(b1q a w G).2.2
  refine ⟨Q₁,⟨Finset.prod_ne_zero_iff.mpr he,?_,?_⟩,?_⟩
  · simpa only [ov,H,one_mul] using
      hweight 1 s.B jetDegreeWeight (by have :=hs.index_top; have :=hs.aQV; omega)
        (by simpa only [eoz,ov ] using hb)
  · have hh:=hweight 2 s.J i4.indexWeight hs.index_top (by rwa [eoy])
    simpa only [eIq,u8 ,mD ,I₁] using hh
  · intro f _ hf hsing
    let ψ:=(p6 (d:=2) f).toRingHom
    change ψ Q=0 at hf
    have hz :=oZ ψ (p5 hq).symm.dvd
    change ψ Q∣ψ A.prod at hz
    rw [hf,t4 ,uW,uh,Multiset.mem_map] at hz
    obtain ⟨G,hG,hg⟩:=hz
    have hgT:G∈T:=Multiset.mem_toFinset.mpr hG
    have hsep:lz (nq G (cy 2)) f=0:= by
      by_contra hne
      exact hsing ⟨G,hirr G hgT,qz hG,hg,hne⟩
    have hroot :=d0Y G f hg hsep
    change (p6 (d:=1) f).toRingHom (∏ G∈T,FT G)=0
    rw [map_prod]
    exact Finset.prod_eq_zero hgT hroot
end
end a9N
end
section
namespace byX
noncomputable section
open i4 Polynomial PolynomialDifferential UniqueFactorizationMonoid
open scoped BigOperators
local instance :t7 (aU K 1) :=
 t5
local instance :t7 (BL 1) :=
 t5
private theorem cfE {G G' : aU K 1} {f :(Polynomial K)}
   (ha :Associated G G') (hG:lz G f=0)
   (hS:lz (nq G (cy 1)) f≠0) :
   lz G' f=0 ∧
     lz (nq G' (cy 1)) f≠0:= by
 obtain ⟨u,rfl⟩:=ha
 let ev :=p6 f (d:=1)
 have hu:ev (u:aU K 1)≠0 :=
   (u.isUnit.map ev).ne_zero
 change ev G=0 at hG
 change ev (nq G (cy 1))≠0 at hS
 change ev (G*u)=0∧ev (nq (G*u) (cy 1))≠0
 refine ⟨by rw [oj,hG,zero_mul],?_⟩
 rw [nq,MvPolynomial.pderiv_mul,map_add,oj,oj,hG,zero_mul,add_zero]
 exact mul_ne_zero hS hu
private theorem cfC {P:BL 1} (hP:P≠0) (u:Fin 2→nU)
  (h:lI u P=0) :
  ∃ g∈qx P,lI u g=0:= by
 have hd:=oZ (lI u) (p5 hP).symm.dvd
 rw [h,t4 ,uW,uh,Multiset.mem_map] at hd
 exact hd
private theorem eNe {g:BL 1} (hg:oz g) :
  1≤g.totalDegree := by
 by_contra! h
 have hc:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp h)
 have hcoef :g.coeff 0≠0:= fun hz=>hg.ne_zero (by rw [hc,hz,ox])
 exact hg.not_isUnit (MvPolynomial.isUnit_iff_eq_C_of_isReduced.mpr
  ⟨g.coeff 0,isUnit_iff_ne_zero.mpr hcoef,hc⟩)
theorem proof :i4.c6:= by
  classical
  intro s hs Q hQ
  have hIpos :0<I₁ s := by
    have hC:=hs.top_pos
    have hJ:=hs.index_top
    exact (show 0<s.J by omega).trans_le (vi _ _)
  let A:=(qx Q).toFinset
  let B (G:aU K 1) :=
    (qx (initial G)).toFinset.filter fun g => ¬ g∣denominator G
  let T:=A.sigma B
  let n:=T.card
  let e :Fin n ≃ ↥T:=(Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let entry (i:Fin n) :=(e i).val
  let F:Family 1 :=⟨n,fun i=>bY (entry i).1 (entry i).2⟩
  have hmember (i:Fin n) : (entry i).1∈A∧(entry i).2∈B (entry i).1 :=
    Finset.mem_sigma.mp (e i).property
  have hG (i:Fin n) : (entry i).1∣Q :=
    qz (Multiset.mem_toFinset.mp (hmember i).1)
  have hg (i:Fin n) :oz (entry i).2 ∧ ¬ (entry i).2∣denominator (entry i).1 := by
    obtain ⟨hm,hd⟩:=Finset.mem_filter.mp (hmember i).2
    exact ⟨irreducible_of_normalized_factor _ (Multiset.mem_toFinset.mp hm),hd⟩
  have hQ' : initial Q≠0 :=
    fun hz=>hQ.1 (b6i (hz.trans (ox initial).symm))
  have hd: (∏ a∈T,a.2)∣initial Q:= by
    have hA: (∏ G∈A,G)∣Q :=
      (t6 _).trans (p5 hQ.1).dvd
    have hm:=oZ initial hA
    rw [map_prod] at hm
    change (∏ a∈A.sigma B,a.2)∣initial Q
    rw [Finset.prod_sigma]
    refine (Finset.prod_dvd_prod_of_dvd _ _ (fun G hGA => ?_)).trans hm
    have hne :initial G≠0:=vZ hQ'
      (oZ initial (qz (Multiset.mem_toFinset.mp hGA)))
    exact (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      ((t6 _).trans (p5 hne).dvd)
  have heq (d:BL 1→ℕ) :
      (∑ i:Fin n,d (entry i).2) = ∑ a∈T,d a.2 := by
    calc
      _ = ∑ a : ↥T,d a.val.2 :=e.sum_comp (fun a : ↥T=>d a.val.2)
      _ = _:=Finset.sum_coe_sort T (fun a=>d a.2)
  have ht: (∑ i:Fin n,(entry i).2.totalDegree)≤H s := by
    rw [heq]
    have h:=qm
      (1 :Fin 2→ℕ) T (fun a=>a.2) hQ' hd
    simp only [MvPolynomial.weightedTotalDegree_one] at h
    exact h.trans ((eov Q).trans hQ.2.1)
  have hi: (∑ i:Fin n,(entry i).2.degreeOf (cy 1))≤I₁ s := by
    rw [heq]
    have h:=qm
      (p7 (cy 1) 1) T (fun a=>a.2) hQ' hd
    simp only [u8] at h
    exact h.trans ((cVi Q).trans hQ.2.2)
  have hn:n≤H s := by
    calc
      n = ∑ _:Fin n,1 := by simp
      _ ≤ ∑ i:Fin n,(entry i).2.totalDegree :=
        t3 fun i _=>eNe (hg i).1
      _≤H s :=ht
  refine ⟨F,⟨hn,fun i=>bct _ (hg i).1 (hg i).2,ht,hi,?_⟩,?_⟩
  · intro i
    have hT:ov (entry i).1≤H s :=
      (vl jetDegreeWeight (hG i) hQ.1).trans hQ.2.1
    have hI:mD (entry i).1 (cy 1)≤I₁ s := by
      have hb:=vl
        (p7 (some (cy 1)) 1) (hG i) hQ.1
      simp only [u8] at hb
      exact hb.trans hQ.2.2
    exact dIk s _ hIpos hT hI _
  · intro f hf hreg
    obtain ⟨G,hGir,hGdvd,hGroot,hGsep⟩:=hreg
    obtain ⟨G',hGA,hGassoc⟩:=exists_mem_normalizedFactors_of_dvd hQ.1 hGir hGdvd
    obtain ⟨hroot,hsep⟩:=cfE hGassoc hGroot hGsep
    have hne :initial G' ≠ 0:=vZ hQ'
      (oZ initial (qz hGA))
    obtain ⟨g,hgM,hgroot⟩:=cfC hne (mark f) (eos G' f hroot)
    have hgden : ¬ g∣denominator G' := by
      intro hdvd
      have hm:=oZ (lI (mark f)) hdvd
      rw [hgroot,t4] at hm
      exact b0r G' f hsep hm
    have ht: (⟨G',g⟩:Sigma fun _:aU K 1=>BL 1)∈T :=
      Finset.mem_sigma.mpr ⟨Multiset.mem_toFinset.mpr hGA,
        Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hgM,hgden⟩⟩
    let a : ↥T:=⟨⟨G',g⟩,ht⟩
    refine ⟨e.symm a,?_⟩
    change Gp f∈(bY (e (e.symm a)).val.1 (e (e.symm a)).val.2).aN8
    rw [e.apply_symm_apply]
    exact dIp G' g f hf hroot hsep hgroot
end
end byX
end
section
namespace cxf
open Polynomial PolynomialDifferential MvPolynomial
open i4 yP.Xf
private theorem fVx (Q:aU K 1) (f :(Polynomial K)) :
    lz Q f=0 →
    lz (nq Q (cy 1)) f≠0 →
    ae8 Q f := by
  let φ:=p6 (d:=1) f
  induction Q using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro _ hsep
    change φ (pderiv (some (cy 1)) 0)≠0 at hsep
    exact (hsep (by simp only [ox])).elim
  | unit u hu =>
    intro hroot _
    change φ u=0 at hroot
    exact ((hu.map φ.toRingHom).ne_zero hroot).elim
  | mul a i _ hi ih =>
    intro hroot hsep
    change φ (i*a)=0 at hroot
    change φ (pderiv (some (cy 1)) (i*a))≠0 at hsep
    rw [oj,mul_eq_zero] at hroot
    rw [pderiv_mul,map_add,oj,oj] at hsep
    rcases hroot with h_i | h_a
    · have hiSep:φ (pderiv (some (cy 1)) i)≠0:= by
        intro hz
        exact hsep (by rw [hz,h_i,zero_mul,zero_mul,add_zero])
      exact ⟨i,hi,dvd_mul_right i a,h_i,hiSep⟩
    · have haSep:φ (pderiv (some (cy 1)) a)≠0:= by
        intro hz
        exact hsep (by rw [hz,h_a,mul_zero,mul_zero,add_zero])
      obtain ⟨g,hg,hdvd,hzero,hnonzero⟩:=ih h_a haSep
      exact ⟨g,hg,hdvd.trans (dvd_mul_left a i),hzero,hnonzero⟩
private theorem emz {s :Source} (hs :Rz s) :
  2≤H s∧H s<p:= by
 have hB:2≤ s.B:= by
  have :=hs.top_pos
  have :=hs.index_top
  have :=hs.aQV
  omega
 have hC:2*s.C - 1≤ s.B - 1 := by
  have :=hs.index_top
  have :=hs.aQV
  omega
 have hBprod:s.B≤ s.B*(s.B - 1) := by
  calc
    s.B=s.B*1 :=(th _).symm
    _≤ s.B*(s.B - 1) :=nI _ (by omega)
 have hc:=(xL N (s.B*(s.B - 1))).trans_lt hs.characteristic
 have hmax :H s≤ s.B*(s.B - 1) := by
  unfold H
  apply max_le hBprod
  exact (Nat.sub_le _ _).trans
    ((qM s.B hC).trans_eq (Nat.mul_comm _ _))
 exact ⟨hB.trans (vi _ _),hmax.trans_lt hc⟩
theorem proof :i4.c8:= by
  classical
  intro s hs Q hQ
  obtain ⟨hQ,hweight,_⟩:=hQ
  obtain ⟨hH,hHp⟩:=emz hs
  suffices ∃ R:aU K 0,R≠0∧ov R≤H s*(H s - 1) ∧
      ∀ f :(Polynomial K),lz Q f=0 → ¬ae8 Q f →
        lz R f=0 by
    obtain ⟨R,hR,hRdeg,hRroot⟩:=this
    refine ⟨orderZeroAsPolynomial R,?_,?_,?_⟩
    · intro hz
      apply hR
      apply c2A
      simpa only [orderZeroAsPolynomial,ox ,xm] using hz
    · exact (eHs R).trans_le hRdeg
    · intro f _ hroot hnreg
      exact (orderZeroAsPolynomial_eval R f).trans (hRroot f hroot hnreg)
  by_cases hb:mD (Pe 0 Q) (cy 1)=0
  · have hGone :=fVD 0 Q hb
    have hsplit :=(dfk 0 Q).trans hweight
    have hlow:ov (avu 0 Q)≤H s := by omega
    have hbudget:H s≤H s*(H s - 1) :=
      (th _).symm.le.trans (nI _ (by omega))
    refine ⟨avu 0 Q,cY6 0 Q,hlow.trans hbudget,?_⟩
    intro f hroot _
    rcases c8V 0 Q hQ f hroot with hc | hr
    · exact hc
    · rw [hGone] at hr
      exact (one_ne_zero (by simpa only [lz ,map_one] using hr)).elim
  · have hbpos :0< mD (Pe 0 Q) (cy 1) :=pU hb
    have hchar :ringChar K=0∨mD Q (cy 1)< ringChar K:= by
      right
      rw [ringChar.eq K p]
      exact (jetDegree_le_total Q (cy 1)).trans_lt (hweight.trans_lt hHp)
    refine ⟨a3N 0 Q,d3N 0 Q hchar,
      d3P 0 Q (H s) hweight
        (hbpos.trans_le (jetDegree_le_total (Pe 0 Q) (cy 1))),?_⟩
    intro f hroot hnreg
    rcases fX4 0 Q hQ f hroot hbpos with hreg | hex
    · have hdvd:Pe 0 Q∣Q:= by
        obtain ⟨R,hR⟩:=radicalPrimPart_dvd_self none (HC 0 Q)
        refine ⟨(HC 0).symm R,?_⟩
        simpa [Pe] using oK (HC 0).symm hR
      obtain ⟨g,hg,hgdvd,hzero,hsep⟩ :=
        fVx (Pe 0 Q) f hreg.1 hreg.2
      exact (hnreg ⟨g,hg,hgdvd.trans hdvd,hzero,hsep⟩).elim
    · exact hex
end cxf
end
section
namespace cxe
noncomputable section
open i4 MvPolynomial
open scoped BigOperators
open yz (bK6)
open MN (aM6)
def DX {r :ℕ} (T:Chart r) :Ideal (BL r) :=
 Ideal.span {T.equation}
theorem bFh {r :ℕ} {T:Chart r} (hT:aAQ T) :
   (DX T).IsPrime :=
 (Ideal.span_singleton_prime hT.irreducible.ne_zero).mpr hT.irreducible.prime
private theorem cZ9 {r :ℕ} (T:Chart r) (u:Fin (r+1)→nU) :
  u∈T.aa0↔u∈zeroLocus nU (DX T)∧n5 u T.denominator≠0:= by
 rw [DX,zeroLocus_span]
 simp only [Chart.aa0,Set.mem_ofPred_eq,Set.mem_singleton_iff,forall_eq,oy]
theorem cYM {r :ℕ} {T:Chart r} (hT:aAQ T) :
   pz nU T.aa0=DX T:= by
 have hp:=bFh hT
 ext g
 rw [pC]
 constructor
 · intro hg
   have hmul :T.denominator*g∈pz nU (zeroLocus nU (DX T)) := by
     apply mem_vanishingIdeal_iff.mpr
     intro u hu
     rw [oj]
     by_cases hd:n5 u T.denominator=0
     · rw [hd,zero_mul]
     · rw [hg u ((cZ9 T u).2 ⟨hu,hd⟩),mul_zero]
   rw [vanishingIdeal_zeroLocus_eq_radical,hp.isRadical.radical] at hmul
   exact (hp.mem_or_mem hmul).resolve_left
     (fun hd=>hT.nonvanishing (Ideal.mem_span_singleton.mp hd))
 · intro hg u hu
   exact ((cZ9 T u).1 hu).1 g hg
private def KT {r :ℕ} (j:Fin (r+1)) :jo :=
 ∑ i:Fin i4.k,C ((i.val.choose j.val :nU)*c9^(i.val-j.val))*nX i
private def JH (r :ℕ) :BL r →ₐ[nU] jo :=
 n5 KT
private theorem cAS {r :ℕ} (y :Fin i4.k→nU) (g:BL r) :
  n5 y (JH r g)=n5 (fun j=>awb y j.val) g:= by
 have h: (n5 y).comp (JH r)=n5 (fun j=>awb y j.val) := by
  apply algHom_ext
  intro j
  simp only [AlgHom.comp_apply,JH,aeval_X,KT,map_sum,oj,aeval_C,
   Algebra.algebraMap_self,RingHom.id_apply,awb]
 exact xu h g
theorem enI {r :ℕ} {T:Chart r} (hT:aAQ T) :
    r≤(pL T.ideal).natDegree := by
  have heq :T.ideal.comap (JH r)=DX T:= by
    rw [← cYM hT]
    ext g
    change JH r g∈pz nU T.aN8↔g∈pz nU T.aa0
    simp only [pC]
    constructor
    · intro h u hu
      have hjet: (fun j:Fin (r+1)=>awb (T.output u) j.val)=u :=
        funext (hT.recover u hu)
      simpa only [cAS,hjet] using h (T.output u) ⟨u,hu,rfl⟩
    · rintro h _ ⟨u,hu,rfl⟩
      rw [cAS,funext (hT.recover u hu)]
      exact h u hu
  have hdim:=natDegree_affineHilbertPolynomial_span_singleton_add_one
    hT.irreducible.ne_zero (bFh hT).ne_top
  rw [Nat.card_fin] at hdim
  have h:=natDegree_affineHilbertPolynomial_le_of_injective
    (Ideal.quotientMapₐ T.ideal (JH r) oY) Ideal.quotientMap_injective
  rw [heq] at h
  change (pL (DX T)).natDegree+1=r+1 at hdim
  omega
private theorem dR1 {T:Chart 1} (hT:aAQ T) {a d:ℕ}
    (ha :0<a) (hd:0<d)
    (hD:T.denominator∈restrictCappedDegree (Fin 2) nU 1 a d)
    (hN : ∀ j,T.numerator j∈restrictCappedDegree (Fin 2) nU 1 a d) :
    T.ideal.IsPrime∧(pL T.ideal).natDegree=1 ∧
      affineDegree T.ideal≤(sH T.equation.totalDegree
        (T.equation.degreeOf (cy 1)) a d:ℕ) := by
  let E :=cappedDegreeExponents (Fin 2) 1 a d
  let φ:=monomialMap nU E
  let P:=(DX T).comap φ
  let A:=oD E '' T.aa0
  have hA:P=pz nU A:= by
    ext g
    change φ g∈DX T↔g∈pz nU A
    rw [← cYM hT,pC,pC]
    constructor
    · rintro h _ ⟨u,hu,rfl⟩
      rw [t9]
      exact h u hu
    · intro h u hu
      simpa only [t9] using h (oD E u) ⟨u,hu,rfl⟩
  have hp:P.IsPrime :=(bFh hT).comap φ.toRingHom
  have hdim: (pL P).natDegree=1 := by
    have h:=natDegree_affineHilbertPolynomial_comap_span_singleton_add_one_of_surjective
      φ (monomialMap_cappedDegreeExponents_surjective ha hd) hT.irreducible.ne_zero
      (bFh hT).ne_top
    rw [Nat.card_fin] at h
    change (pL P).natDegree+1=2 at h
    omega
  obtain ⟨δ,hδ,hdeg⟩:=aM6 P hp hdim
  have hone :1≤affineDegree P:= by
    rw [hdeg]
    exact_mod_cast hδ
  let D:=p9 T.denominator hD
  let N (j:Fin i4.k) :=p9 (T.numerator j) (hN j)
  have eval_lift (u:Fin 2→nU) (g:BL 1) (hg:g∈restrictSupport nU E) :
      eval (oD E u) (p9 g hg)=eval u g:= by
    simpa only [oy ,monomialMap_monomialLift] using
      t9 u (p9 g hg)
  have eval_D (u:Fin 2→nU) :
      eval (oD E u) D =eval u T.denominator :=
    eval_lift u T.denominator hD
  have eval_N (u:Fin 2→nU) (j:Fin i4.k) :
      eval (oD E u) (N j)=eval u (T.numerator j) :=
    eval_lift u (T.numerator j) (hN j)
  have hden (z) (hz :z∈A) :eval z D ≠0:= by
    obtain ⟨u,hu,rfl⟩:=hz
    rw [eval_D]
    exact hu.2
  obtain ⟨Q,hQ,hdQ,hbQ,hcover⟩ :=
    bK6 A P hA hp hdim hone D N
      (vw _ _) (fun j=>vw _ _) hden
  have hle :Q≤T.ideal:= by
    intro g hg
    rw [Chart.ideal,pC]
    rintro _ ⟨u,hu,rfl⟩
    have hz :=hcover (oD E u) ⟨u,hu,rfl⟩ g hg
    change n5 (fun i=>eval u (T.numerator i)/eval u T.denominator) g=0
    simpa only [eval_D,eval_N] using hz
  have hlower :=enI hT
  have heq :Q=T.ideal:= by
    refine le_antisymm hle fun g hg => ?_
    by_contra hn
    have hdrop:=(principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hQ hn oY).1
    have hsub:Q ⊔ Ideal.span {g} ≤ T.ideal :=
      sup_le hle ((Ideal.span_singleton_le_iff_mem T.ideal).mpr hg)
    have h:=natDegree_affineHilbertPolynomial_le_of_le hsub
    omega
  subst Q
  refine ⟨hQ,le_antisymm hdQ hlower,hbQ.trans ?_⟩
  exact affineDegree_comap_cappedDegree_span_singleton_le ha hd hT.irreducible.ne_zero
    (ana.aVQ T.equation oY oY)
private theorem dIm (s :Source) :
  0<a₁ s∧0<d₁ s∧d₁ s≤a₁ s := by
 have ha :0<a₁ s := by unfold a₁; omega
 have hk :1< i4.k := by decide
 have h:0<t₁*(I₁ s - 1)+i4.k - 1 := by omega
 exact ⟨ha,by rw [d₁]; exact lt_min ha h,min_le_left _ _⟩
theorem proof :i4.c7:= by
 intro s _ F hF
 obtain ⟨ha,hd,hda⟩:=dIm s
 have hlocal (i:Fin F.count) :=dR1 (hF.bct i) ha hd
   (ana.aVQ _ (hF.bands i).1.1 (hF.bands i).1.2)
   (fun j=>ana.aVQ _ ((hF.bands i).2 j).1 ((hF.bands i).2 j).2)
 refine ⟨fun i=>(hlocal i).1,fun i=>(hlocal i).2.1,?_⟩
 let cap (i:Fin F.count) :=sH (F.bY i).equation.totalDegree
   ((F.bY i).equation.degreeOf (cy 1)) (a₁ s) (d₁ s)
 have hsum : ∑ i,cap i≤R₁ s := by
   simp only [cap,sH,wY ,← Finset.sum_mul]
   rw [R₁,Nat.add_sub_assoc (nI _ hda),← Nat.mul_sub_left_distrib]
   exact Nat.add_le_add (qM _ hF.total) (qM _ hF.index)
 calc
   (∑ i,affineDegree (F.bY i).ideal) ≤ ∑ i,(cap i:ℚ) :=
     t3 fun i _=>(hlocal i).2.2
   _=((∑ i,cap i:ℕ) :ℚ) := by rw [Nat.cast_sum]
   _≤(R₁ s :ℚ) :=Nat.cast_le.mpr hsum
end
end cxe
end
section
namespace DdP1
noncomputable section
open Finset

open scoped BigOperators
end
end DdP1
end
section
set_option backward.isDefEq.respectTransparency false
namespace DdP1
noncomputable section
open Polynomial gR ProximityPrize.Benchmark
end
end DdP1
end

end Merged_DdB6

-- merge9 module DdZqZuDUb
section Merged_DdZqZuDUb
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
section
set_option autoImplicit true
namespace P1_6_4_1

open scoped BigOperators
end P1_6_4_1
end
section
open _root_ renaming Finset.sum_congr→cy,Nat.cast_sum→lJ,P5_8.bo8→lI
section
set_option autoImplicit true
namespace P5_8
noncomputable section
open i4 PolynomialDifferential Finset
open scoped Polynomial
def c1 :Prop :=
 aWw legacySmall 84≤232369∧Moments legacySmall 12850 610160 205216
def c2 :Prop :=
  aWw bo8 6252≤0x62703852f02 ∧
    Moments bo8 0x12e20e912 0x1098bf757c00 0x5e143ee4d6c
end
end P5_8
end
section
set_option autoImplicit true
namespace P5_8_2
open i4 Finset
def bbW (c:ℕ) :=range (1959 - 2*c+1)
def len (b c:ℕ) :=6251-(b+c)+1
theorem cast_len {b c:ℕ} (hc:c∈range 980) (hb:b∈bbW c) :
  (len b c:ℤ)=6252 - b - c:= by
 have hc' := mem_range.mp hc
 have hb' := mem_range.mp hb
 change b<1959 - 2*c+1 at hb'
 unfold len
 omega
private def boxSum (f :ℤ→ℤ→ℤ) :ℤ :=
 ∑ c∈range 980,∑ b∈bbW c,f b c
private theorem card_box : (P5_8.bo8.E.card:ℤ)=boxSum (fun b c=>6252-b-c) := by
 simp only [lI,aH1,card_sigma,card_range,lJ,boxSum]
 exact cy rfl fun c hc=>cy rfl fun b hb=>cast_len hc hb
private theorem twice_grade {b c:ℕ} (hc:c∈range 980) (hb:b∈bbW c) :
  2*(∑ a∈range (len b c),(a+b+c))=len b c*(6251+b+c) := by
 have hc' := mem_range.mp hc
 have hb' : b<1959 - 2*c+1 :=mem_range.mp hb
 have hl:len b c - 1+(b+c)=6251 := by
  unfold len
  omega
 calc
  _=(∑ a∈range (len b c),a)*2+len b c*(2*(b+c)) := by
    simp only [add_assoc,sum_add_distrib,sum_const,card_range,smul_eq_mul]
    ring
  _=len b c*(len b c - 1+(b+c))+len b c*(b+c) := by
    rw [sum_range_id_mul_two]
    ring
  _ = _:= by rw [hl]; ring
private theorem grade_box :
  (2 :ℤ) * ↑(∑ j∈P5_8.bo8.E,j.q)=boxSum (fun b c=>(6252-b-c)*(6251+b+c)) := by
 simp only [lI,aH1,sum_sigma,Jet.q,Jet.a,Jet.b,Jet.c,lJ,boxSum]
 rw [mul_sum]
 refine cy rfl fun c hc => ?_
 rw [mul_sum]
 refine cy rfl fun b hb => ?_
 have h:=congrArg (fun n:ℕ=>(n:ℤ)) (twice_grade hc hb)
 push_cast at h
 rw [cast_len hc hb] at h
 simpa only [Nat.cast_add,len] using h
private theorem index_box :
  (↑(∑ j∈P5_8.bo8.E,j.v) :ℤ)=boxSum (fun b c=>(6252-b-c)*(b+2*c)) := by
 simp only [lI,aH1,sum_sigma,Jet.v,Jet.b,Jet.c,sum_const,card_range,
  smul_eq_mul,lJ,Nat.cast_mul,boxSum]
 refine cy rfl fun c hc=>cy rfl fun b hb => ?_
 rw [show (↑(6251-(b+c)+1) :ℤ)=6252-b-c from cast_len hc hb]
 push_cast
 rfl
def poly (a b c d x :ℤ) :=a+b*x+c*x^2+d*x^3
def sumFormula (a b c d n:ℤ) :=
 12*a*n+6*b*n*(n-1)+2*c*n*(n-1)*(2*n-1)+3*d*n^2*(n-1)^2
theorem gvl (a b c d:ℤ) (n:ℕ) :
   12*(∑ i∈range n,poly a b c d i)=sumFormula a b c d n:= by
 induction n with
 | zero=>simp [sumFormula]
 | succ n ih =>
   rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
   unfold poly sumFormula
   ring
private theorem box_value (f :ℤ→ℤ→ℤ) (a b c:ℤ→ℤ)
   (r s t u value :ℤ)
   (hcoeff : ∀ x y,f x y=poly (a y) (b y) (c y) 0 x)
   (hrow : ∀ y,sumFormula (a y) (b y) (c y) 0 (1960-2*y)=poly r s t u y)
   (hend:sumFormula r s t u 980=144*value) :boxSum f=value := by
 have hs :12*boxSum f = ∑ y∈range 980,poly r s t u y := by
   unfold boxSum
   rw [mul_sum]
   refine cy rfl fun y hy => ?_
   have hn: (↑(1959-2*y+1) :ℤ)=1960-2*y := by
     have :=mem_range.mp hy
     omega
   simp only [bbW,hcoeff]
   rw [gvl,hn]
   exact hrow _
 have h:=gvl r s t u 980
 change 12*(∑ y∈range 980,poly r s t u y)=sumFormula r s t u 980 at h
 rw [← hs,hend] at h
 omega
private theorem card_value :boxSum (fun b c=>6252-b-c)=0x12e20e912 := by
 apply box_value _ (fun y=>6252-y) (fun _ => -1) (fun _=>0)
   0x7643af0 (-126540) 0 0
 · intros; unfold poly; ring
 · intro; unfold poly sumFormula; ring
 · decide
private theorem grade_value :
   boxSum (fun b c=>(6252-b-c)*(6251+b+c))=0x21317eeaf800:= by
 apply box_value _ (fun y=>6252*6251+y-y^2) (fun y=>1-2*y) (fun _ => -1)
   0xcf039f1140 (-0x35294810) (-23520) 8
 · intros; unfold poly; ring
 · intro; unfold poly sumFormula; ring
 · decide
private theorem index_value :
   boxSum (fun b c=>(6252-b-c)*(b+2*c))=0x5e143ee4d6c:= by
 apply box_value _ (fun y=>(6252-y)*2*y) (fun y=>6252-3*y) (fun _ => -1)
   0x1a8733eef0 23112868 (-150060) 8
 · intros; unfold poly; ring
 · intro; unfold poly sumFormula; ring
 · decide
theorem bsK:P5_8.Moments lI 0x12e20e912 0x1098bf757c00 0x5e143ee4d6c:= by
 have ht:=card_box.trans card_value
 have hs :=grade_box.trans grade_value
 have hv :=index_box.trans index_value
 exact ⟨by omega,by omega,by omega⟩
end P5_8_2
end
section
set_option autoImplicit true
namespace qxVnKgd
open P5_8_2 Finset
def T (n:ℤ) :ℤ:=(tri n.toNat :ℤ)
def H (w:ℤ) :ℤ:=T ((w+1)/2)+T (w/2)
def P (u:ℕ) :ℤ:=1959-(u:ℤ)
def O (q u:ℕ) :ℤ:=6559-(q:ℤ)-u
def A (p o:ℤ) :ℤ:=max 0 (2*p+o-3919)
def low (q d o:ℤ) :ℤ:=T (d+1)-(max 0 (q-979))^2 - H o
def high (p o a c:ℤ) :ℤ :=
 let n:=980-a-c
 n*(n+1) - H (p-2*a-c) - H (o-a-2*c)
def line (e :ℕ) :Multiplicities := ![0,0,0,0,e,0]
def pair (a c:ℕ) :Multiplicities := ![a,0,0,a,0,c]
def pick (q u:ℕ) :Multiplicities :=
 if q<1959 then line (O q u - q).toNat
 else pair (A (P u) (O q u)).toNat (A (O q u) (P u)).toNat
abbrev Cell:=Σ _:ℤ,ℤ
def region (i:Fin 7) :Finset Cell :=
 match i.val with
 | 0=>(Icc 0 1958).sigma fun q=>Icc 1 q
 | 1=>(Icc 0 1958).sigma fun q=>Icc (max 0 (2*q-1959)) (q-1)
 | 2=>(Icc 1 1959).sigma fun o=>Icc (o-2641) 0
 | 3=>(Icc 1 1856).sigma fun p=>Icc (max 1 (p-1651)) (min (3919-2*p) ((3919-p)/2))
 | 4=>(Icc 1307 1959).sigma fun p=>Icc (max (3920-2*p) (p-1651)) ((3919-p)/2)
 | 5=>(Icc 1307 1959).sigma fun p=>Icc (3920-2*p) ((3919-p)/2)
 | _=>(Icc 2614 2939).sigma fun s=>Icc (3920-s) (2*s-3920)
def score (i:Fin 7) (x :Cell) :ℤ :=
 let p:=x.1
 let o:=x.2
 match i.val with
 | 0=>low p p o
 | 1=>low p o o
 | 2=>961380 - H p
 | 3=>high p o 0 0
 | 4 | 5=>high p o (2*p+o-3919) 0
 | _=>(2939-p)*(2940-p)
end qxVnKgd
end
end
section
set_option autoImplicit true
namespace P6_8
noncomputable section
open i4 PolynomialDifferential MvPolynomial
open P5_8 (Jn Equation caps bo8 smallCaps donorCaps Gq tariffShape properDegree componentCap)
open scoped Polynomial BigOperators
































structure FactorCharts (L R:BL 2) where
  count:ℕ
  factor :Fin count→Equation
  bKQ: (∏ i,apQ.initial (factor i))∣L
  charts : ∀ i,P5_8.ProperCharts (apQ.initial (factor i)) R





end
end P6_8
end

end Merged_DdZqZuDUb

-- merge9 module DdZCUPQZb
section Merged_DdZCUPQZb
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming AddMonoidAlgebra.supported→p7,AlgHom.comp_apply→qJ,Fin.sum_univ_three→pG,FiniteDimensional→qx,Finset.range→aU,Finset.sum_add_distrib→pQ,Finset.sum_congr→lJ,Finset.sum_filter→ ov,Finset.sum_range_succ→qU,Finsupp.add_apply→n5,Finsupp.degree_eq_sum→qm,Finsupp.single→nI,Finsupp.single_apply→ oj,Function.Injective→ oz,Function.LeftInverse→p9,Int.natCast_nonneg→qz,KoalaBear.is_prime→p6,LinearMap.finrank_le_finrank_of_injective→qG,LinearMap.ker→ oZ,LinearMap.mulLeft→sS,Module.Finite.of_fg→sH,Module.finrank→mD,MvPolynomial.algHom_ext→pU,MvPolynomial.homogeneousSubmodule→ ox,MvPolynomial.support_mul→pL,Nat.add_sub_cancel→ oK,Nat.cast_add→ oY,Nat.le_add_left→qM,Nat.lt_succ_of_le→pC,P5_8.bo8→nX,P5_8_2.Multiplicities→ oq,P5_8_2.Orders→c9,P5_8_2.factorFlags→lz,P5_8_2.initialFlags→lV,P5_8_2.offset→lI,P5_8_2.planeSpace→cy,Submodule.inclusion→sI,Submodule.inclusion_injective→qy,Submodule.mem_iInf→ oD,Subtype.ext→ oy,congrArg→nq,le_max_left→pz,mul_left_cancel₀→p5
section
set_option autoImplicit true
namespace P5_8_2
open i4 Finset
set_option maxHeartbeats 10000
set_option maxRecDepth 100
private theorem sum_poly_value (f :ℤ→ℤ) (a b c d value :ℤ) (n:ℕ)
  (h : ∀ x,f x=poly a b c d x) (hn:sumFormula a b c d n = 12*value) :
  (∑ i∈aU n,f i)=value := by
 simp_rw [h]
 have he :=(gvl a b c d n).trans hn
 omega
private theorem count_offsets (m J q v :ℕ) (hv :v≤J) :
  (∑ u∈aU (m+J-q),if J≤u+v then 1 else 0)=m+v-q:= by
 rw [← ov,← card_eq_sum_ones]
 have hf : ((aU (m+J-q)).filter fun u=>J≤u+v)=Ico (J-v) (m+J-q) := by
  ext u
  simp only [mem_filter,mem_range,mem_Ico]
  omega
 rw [hf,Nat.card_Ico]
 omega
private theorem column_grade (s :Source) (hv : ∀ j∈s.E,j.v≤ s.J) (q:ℕ) :
   (∑ u∈aU (s.m+s.J-q),(aTf s q ((u:ℤ) - s.J)).card) =
     ∑ j∈s.E,if j.q=q then s.m+j.v-q else 0:= by
 simp only [aTf,card_eq_sum_ones,ov]
 rw [sum_comm]
 refine lJ rfl fun j hj => ?_
 by_cases hq:j.q=q
 · simp only [hq,true_and,ite_true]
   rw [← count_offsets s.m s.J q j.v (hv j hj)]
   exact lJ rfl fun u _=> by
     have he : (0:ℤ)≤u-(s.J:ℤ)+j.v↔s.J≤u+j.v := by omega
     simp only [he]
 · simp only [hq,false_and,ite_false,sum_const_zero]
private theorem columns_of_shape (s :Source) (h:Rz s) :
  (∑ q∈aU (s.B+1),∑ u∈aU (s.m+s.J-q),(aTf s q ((u:ℤ) - s.J)).card) =
    ∑ j∈s.E,(s.m+j.v-j.q) := by
 calc
  _ = ∑ q∈aU (s.B+1),∑ j∈s.E,if j.q=q then s.m+j.v-q else 0 :=
    lJ rfl fun q _=>column_grade s (fun j hj=>(h.support j hj).2.1) q
  _ = _:= by
    rw [sum_comm]
    refine lJ rfl fun j hj => ?_
    have hq:=mem_range.mpr (pC (h.support j hj).1)
    rw [sum_eq_single_of_mem j.q hq (fun q _ hne=>ite_eq_right (Ne.symm hne)),ite_eq_left rfl]
private theorem tri_eq_sum (n:ℕ) :tri n = ∑ i∈aU (n+1),i:= by
 rw [sum_range_id,tri,oK,mul_comm]
private theorem tri_twice (n:ℕ) :tri n*2=n*(n+1) := by
 rw [tri_eq_sum,sum_range_id_mul_two,oK,mul_comm]
private theorem tri_succ (n:ℕ) :tri (n+1)=tri n+n+1 := by
 rw [tri_eq_sum,qU,← tri_eq_sum,add_assoc]
private theorem partial_triangle (n l:ℕ) :
   (∑ a∈aU l,(n-a))+tri (n-l)=tri n:= by
 induction l with
 | zero=>simp
 | succ l ih =>
   rw [qU]
   by_cases hl:l<n
   · have he :n-l=(n-(l+1))+1 := by omega
     rw [he,tri_succ] at ih
     omega
   · have he :n-(l+1)=n-l:= by omega
     simp only [he]
     omega
private theorem jets_plus_tail (m B J C delta :ℕ)
    (hBJ:J≤B) (hJC:2*C≤J) (hm:m+delta=B+1) :
    (∑ j∈aH1 B J C,(m+j.v-j.q)) +
      (∑ c∈aU (C+1),∑ b∈aU (J-2*c+1),tri (b+2*c-delta)) =
        ∑ c∈aU (C+1),∑ _b∈aU (J-2*c+1),tri (m+c) := by
  simp only [aH1,sum_sigma,Jet.q,Jet.v,Jet.a,Jet.b,Jet.c]
  rw [← pQ]
  refine lJ rfl fun c hc => ?_
  rw [← pQ]
  refine lJ rfl fun b hb => ?_
  have ha (a :ℕ) :m+(b+2*c)-(a+b+c)=m+c-a := by omega
  have ht:b+2*c-delta=m+c-(B-(b+c)+1) := by
    have :=mem_range.mp hb
    have :=mem_range.mp hc
    omega
  simp only [ha,ht]
  exact partial_triangle (m+c) (B-(b+c)+1)
private theorem columns_plus_tail_of_shape (s :Source) (hs :Rz s)
    (delta cut cap height mult:ℕ) (balance :ℕ→ℤ) (fiber :ℕ→Finset ℕ)
    (hE :s.E=aH1 s.B s.J s.C) (hm:s.m+delta=s.B+1)
    (hcut:cut=s.B+1) (hcap:cap=s.m+s.J) (hheight:height=s.C+1)
    (hmult:mult=s.m) (hb:balance=fun (u:ℕ)=>(u:ℤ)-s.J)
    (hf :fiber=fun c=>aU (s.J-2*c+1)) :
    (∑ q∈aU cut,∑ u∈aU (cap-q),(aTf s q (balance u)).card) +
      (∑ c∈aU height,∑ b∈fiber c,tri (b+2*c-delta)) =
        ∑ c∈aU height,∑ _b∈fiber c,tri (mult+c) := by
  rw [hcut,hcap,hheight,hmult,hb,hf,columns_of_shape s hs,hE]
  exact jets_plus_tail s.m s.B s.J s.C delta hs.aQV hs.index_top hm
private theorem columns_plus_tail :
    (∑ q∈aU 6252,∑ u∈aU (6559-q),(aTf nX q (lI u)).card) +
      (∑ c∈aU 980,∑ b∈bbW c,tri (b+2*c-1652)) =
        ∑ c∈aU 980,∑ _b∈bbW c,tri (4600+c) :=
  columns_plus_tail_of_shape nX P5_8.donor_shape 1652 6252 6559 980 4600 lI bbW
    rfl rfl rfl rfl rfl rfl rfl rfl
private theorem tail_reindex (f :ℕ→ℕ) :
    (∑ c∈aU 980,∑ b∈bbW c,f (b+2*c)) =
      ∑ v∈aU 1960,((v/2+1)*f v) := by
  calc
    _ = ∑ c∈aU 980,∑ v∈Ico (2*c) 1960,f v := by
      refine lJ rfl fun c hc => ?_
      rw [sum_Ico_eq_sum_range]
      have he :1960 - 2*c=1959 - 2*c+1 := by
        have :=mem_range.mp hc
        omega
      rw [bbW,he]
      exact lJ rfl fun b _=> by rw [add_comm]
    _ = ∑ c∈aU 980,∑ v∈aU 1960,if 2*c≤v then f v else 0:= by
      refine lJ rfl fun c _ => ?_
      have hf :Ico (2*c) 1960=(aU 1960).filter (fun v=>2*c≤v) := by
        ext v
        simp only [mem_Ico,mem_filter,mem_range,and_comm]
      rw [hf,ov]
    _ = _:= by
      rw [sum_comm]
      refine lJ rfl fun v hv => ?_
      have hf : ((aU 980).filter fun c=>2*c≤v)=aU (v/2+1) := by
        ext c
        simp only [mem_filter,mem_range]
        have :=mem_range.mp hv
        omega
      rw [← ov,hf,sum_const,card_range,smul_eq_mul]
private theorem sum_pairs (f :ℕ→ℕ) (n:ℕ) :
   (∑ i∈aU (2*n),f i) = ∑ i∈aU n,(f (2*i)+f (2*i+1)) := by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [show 2*(n+1)=(2*n+1)+1 by omega,sum_range_succ,sum_range_succ,ih,
     qU ,add_assoc]
private theorem tail_value :
   (∑ c∈aU 980,∑ b∈bbW c,tri (b+2*c-1652))=0x1116af433:= by
 rw [tail_reindex (fun v=>tri (v-1652))]
 let f := fun v :ℕ=>(v/2+1)*tri (v-1652)
 change (∑ v∈aU (1652+308),f v)= _
 rw [sum_range_add f 1652 308]
 have hzero : (∑ v∈aU 1652,f v)=0:= by
   apply sum_eq_zero
   intro v hv
   have h:v-1652=0:= by have :=mem_range.mp hv; omega
   simp [f,h,tri]
 rw [hzero,zero_add]
 change (∑ w∈aU (2*154),f (1652+w))= _
 rw [sum_pairs (fun w=>f (1652+w)) 154]
 have hpair (i:ℕ) :f (1652+2*i)+f (1652+(2*i+1))=(827+i)*(2*i+1)^2 := by
   have h0:=tri_twice (2*i)
   have h1 :=tri_twice (2*i+1)
   have ht:tri (2*i)+tri (2*i+1)=(2*i+1)^2 := by
     have he : (2*i)*(2*i+1)+(2*i+1)*(2*i+1+1)=(2*i+1)^2*2 := by ring
     omega
   simp only [f,show (1652+2*i)/2+1=827+i by omega,
     show (1652+(2*i+1))/2+1=827+i by omega,Nat.add_sub_cancel_left,
     ← mul_add,ht]
 simp_rw [hpair]
 have hv :=sum_poly_value (fun x=>(827+x)*(2*x+1)^2) 827 3309 3312 4
   0x1116af433 154 (by intro; unfold poly; ring) (by decide)
 exact_mod_cast hv
private theorem main_value :
    (∑ c∈aU 980,∑ _b∈bbW c,tri (4600+c))=0xaa2ac507fd6:= by
  have hm :
      2*(↑(∑ c∈aU 980,∑ _b∈bbW c,tri (4600+c)) :ℤ) =
        ∑ c∈aU 980,((1960-(2:ℤ)*c)*(4600+c)*(4601+c)) := by
    simp only [bbW,sum_const,card_range,smul_eq_mul,Nat.cast_sum,mul_sum]
    refine lJ rfl fun c hc => ?_
    have hn: (↑(1959-2*c+1) :ℤ)=1960-2*c:= by have :=mem_range.mp hc; omega
    have ht:=nq (fun n:ℕ=>(n:ℤ)) (tri_twice (4600+c))
    push_cast at ht
    rw [Nat.cast_mul,hn,show (4601 :ℤ)+c=4600+c+1 by ring]
    linear_combination (1960-2*(c:ℤ))*ht
  rw [sum_poly_value (fun x=>(1960-2*x)*(4600+x)*(4601+x))
    0x9a88e7cc0 (-24295240) (-16442) (-2) 0x154558a0ffac 980
    (by intro; unfold poly; ring) (by decide)] at hm
  have ht: (2:ℤ)*0xaa2ac507fd6=0x154558a0ffac:= by decide
  exact Int.ofNat_inj.mp (p5 (by decide : (2:ℤ)≠0) (hm.trans ht.symm))
theorem column_count :
   (∑ q∈aU 6252,∑ u∈aU (6559-q),(aTf nX q (lI u)).card) =
     0xaa19ae58ba3:= by
 have h:=columns_plus_tail
 rw [tail_value,main_value] at h
 exact Nat.add_right_cancel (h.trans (by decide :0xaa2ac507fd6=0xaa19ae58ba3+0x1116af433))
end P5_8_2
end
section
set_option autoImplicit true
namespace P5_8_2
open i4 Finset
def c1 :Prop :=
  ∀ q<6252,∀ u<6559 - q,
    (GU nX q (lI u)).rank +
      mD F (cy (deg q) (lV q u)) ≤
      (aTf nX q (lI u)).card
def c2 :Prop :=
 ∀ d a,expected d a≤ mD F (cy d a)
def c3:Prop :=
  ∀ d a m,cost m≤d →
    mD F (cy (d - cost m) (wD a m)) ≤
      mD F (cy d a)
def c4 :Prop :=
  ∃ pick :ℕ→ℕ→ oq,
    0x47a97605ca1 ≤ ∑ q∈aU 6252,∑ u∈aU (6559 - q),m5 q u (pick q u)
private theorem cY5 (h2 :c2) (h3:c3) (q u:ℕ) (m:oq) :
   m5 q u m≤ mD F (cy (deg q) (lV q u)) := by
 unfold m5
 split
 · rename_i h
   exact (h2 _ _).trans (h3 _ _ _ h)
 · exact Nat.zero_le _
theorem of_children (h1 :c1) (h2 :c2) (h3:c3) (h4 :c4) :P5_8.c2 := by
 refine ⟨?_,bsK⟩
 obtain ⟨pick,hp⟩:=h4
 have hb (q:ℕ) (hq:q∈aU 6252) (u:ℕ) (hu:u∈aU (6559-q)) :
    (GU nX q (lI u)).rank+m5 q u (pick q u) ≤
    (aTf nX q (lI u)).card :=
  (Nat.add_le_add_left (cY5 h2 h3 q u (pick q u)) _).trans
    (h1 q (mem_range.mp hq) u (mem_range.mp hu))
 have hs :=(sum_le_sum fun q hq=>sum_le_sum (hb q hq)).trans column_count.le
 simp only [pQ] at hs
 change aWw nX 6252 +
  (∑ q∈aU 6252,∑ u∈aU (6559-q),m5 q u (pick q u))≤0xaa19ae58ba3 at hs
 omega
end P5_8_2
end
section
set_option autoImplicit true
namespace qHvCGFa
open i4 P5_8_2 Finset MvPolynomial
open scoped Pointwise
noncomputable section
local notation "V" => (MvPolynomial.X (R:=F) :Fin 3→lK)
abbrev Exp:=Fin 3 →₀ ℕ
def ex (a b c:ℕ) :Exp:=Finsupp.equivFunOnFinite.symm ![a,b,c]
@[simp] theorem ex_zero (a b c:ℕ) :ex a b c 0=a :=rfl
@[simp] theorem ex_one (a b c:ℕ) :ex a b c 1=b:=rfl
@[simp] theorem ex_two (a b c:ℕ) :ex a b c 2=c:=rfl
theorem ex_eta (e :Exp) :ex (e 0) (e 1) (e 2)=e := by
 ext i
 fin_cases i <;> rfl
def Ac (j:Jet) :Exp:=ex j.a j.b j.c
def rowExp (j:Jet) :Exp:=ex j.b j.c j.a
def bYa (e :Exp) :Jet:=⟨e 2,e 1,e 0⟩
theorem colExp_injective :oz Ac:= by
 intro i j h
 have hl:p9 bYa Ac:= by rintro ⟨c,b,a⟩; rfl
 exact hl.injective h
def target :lK →ₐ[F] lK:=aeval ![V 2+V 0-V 1,V 0,V 1]
def source (q:ℕ) :lK →ₗ[F] lK :=
 (sS F (V 0^(q - deg q))).comp (bqh 0).toLinearMap
private def b6v :lK →ₐ[F] lK:=aeval ![V 0+V 1,V 1,V 2]
private theorem inverseP_comp:b6v.comp (bqh 0)=AlgHom.id F lK:= by
 apply pU
 intro i
 fin_cases i <;> simp [b6v,bqh]
theorem source_injective (q:ℕ) :oz (source q) := by
 have hP:oz (bqh 0) :=
  (show p9 b6v (bqh 0) from
    fun f=>AlgHom.congr_fun inverseP_comp f).injective
 intro f g h
 apply hP
 exact p5 (pow_ne_zero _ (X_ne_zero (R:=F) (0:Fin 3))) h
private def swapEnds :Equiv.Perm (Fin 3) :=Equiv.swap 0 2
private theorem flagQ: (rename (R:=F) swapEnds).comp (bqh 0)=bqh 1 := by
 have h0:swapEnds 0=2 := by decide
 have h1 :swapEnds 1=1 := by decide
 have h2 :swapEnds 2=0:= by decide
 apply pU
 intro i
 fin_cases i <;> simp [bqh,h0,h1,h2]
private theorem flagO:target.comp (bqh 0)=bqh 2 := by
 apply pU
 intro i
 fin_cases i <;> simp [target,bqh]
 ring
private theorem flag_test {q u:ℕ} (f :cy (deg q) (lV q u))
  (i:Fin 3) {e :Exp} (he :e∈(bqh i f.val).support) :
  ((lV q u i).1≤(e 1 :ℤ)+e 2) ∧
    ((lV q u i).2≤(e 1 :ℤ)+2*e 2) := by
 have hh:f.val∈flagSpace i (lV q u i) :=
  ((oD _).mp f.property.2) i
 exact (AddMonoidAlgebra.mem_supported.mp hh) he
private theorem P_support {q u:ℕ} (f :cy (deg q) (lV q u))
   {e :Exp} (he :e∈(bqh 0 f.val).support) :
   e 0+e 1+e 2=deg q∧e 2≤979∧e 1+2*e 2≤1959 ∧
     0≤lI u+(e 1 :ℤ)+2*e 2 := by
 have hf :f.val.IsHomogeneous (deg q) :=f.property.1
 have hX (i:Fin 3) :=isHomogeneous_X F i
 have hP: (bqh 0 f.val).IsHomogeneous (deg q) := by
   have h:=hf.aeval (![V 0-V 1,V 1,V 2] :Fin 3→lK)
     (fun i=> by fin_cases i <;> first | exact (hX 0).sub (hX 1) | exact hX _)
   simpa [bqh] using h
 have hd:=hP (MvPolynomial.mem_support_iff.mp he)
 change e.weight (fun _:Fin 3=>1)=deg q at hd
 rw [← Finsupp.degree_eq_weight_one,qm,pG] at hd
 have hp:=(flag_test f 0 he).2
 change -offset u≤(e 1 :ℤ)+2*e 2 at hp
 have hswap:e.mapDomain swapEnds=ex (e 2) (e 1) (e 0) := by
   have hw (i:Fin 3) :=Finsupp.mapDomain_apply_of_injective swapEnds.injective e i
   have h0:swapEnds 0=2 := by decide
   have h1 :swapEnds 1=1 := by decide
   have h2 :swapEnds 2=0:= by decide
   ext i
   fin_cases i
   · change (e.mapDomain swapEnds) 0=e 2
     simpa only [h2] using hw 2
   · change (e.mapDomain swapEnds) 1=e 1
     simpa only [h1] using hw 1
   · change (e.mapDomain swapEnds) 2=e 0
     simpa only [h0] using hw 0
 have heQ:e.mapDomain swapEnds∈(bqh 1 f.val).support := by
   rw [MvPolynomial.mem_support_iff,← flagQ,qJ,coeff_rename_mapDomain _ swapEnds.injective]
   exact MvPolynomial.mem_support_iff.mp he
 have hq:=flag_test f 1 heQ
 rw [hswap] at hq
 change (deg q:ℤ)-979≤(e 1 :ℤ)+e 0 ∧
   2*(deg q:ℤ) - 1959≤(e 1 :ℤ)+2*e 0 at hq
 exact ⟨hd,by omega,by omega,by omega⟩
private theorem source_indices {q u:ℕ}
   (f :cy (deg q) (lV q u)) {e :Exp}
   (he :e∈(source q f.val).support) :
   (bYa e).q=q∧(bYa e).c≤979∧(bYa e).v≤1959 ∧
     0≤lI u+((bYa e).v :ℤ) := by
 classical
 change e∈(V 0^(q - deg q)*bqh 0 f.val).support at he
 let a0:=nI (0:Fin 3) (q - deg q)
 have hn:=MvPolynomial.mem_support_iff.mp he
 rw [MvPolynomial.X_pow_eq_monomial,coeff_monomial_mul',one_mul] at hn
 change (if a0≤e then (bqh 0 f.val).coeff (e-a0) else 0)≠0 at hn
 have ha :a0≤e := by
   by_contra hnle
   exact hn (ite_eq_right hnle)
 have hb:e-a0∈(bqh 0 f.val).support :=
   MvPolynomial.mem_support_iff.mpr (by simpa only [ite_eq_left ha] using hn)
 obtain ⟨hd,ht,hi,hl⟩:=P_support f hb
 have hdeg:deg q≤q:=min_le_left _ _
 have heq :a0+(e-a0)=e :=add_tsub_cancel_of_le ha
 rw [← heq]
 have h0:a0 0=q - deg q:= by simp [a0]
 have h1 :a0 1=0:= by simp [a0]
 have h2 :a0 2=0:= by simp [a0]
 simp only [Jet.q,Jet.v,Jet.a,Jet.b,Jet.c,bYa,n5 ,
   h0,h1,h2,zero_add,oY ,Nat.cast_mul,Nat.cast_ofNat]
 exact ⟨by omega,ht,hi,by omega⟩
theorem apx (s :Source) {B J C q u:ℕ} (hE :s.E=aH1 B J C)
  (hB:J≤B) (hJC:2*C≤J) (hJ:1959≤J) (hC:979≤C) (hq:q≤B)
  (f :cy (deg q) (lV q u)) {e :Exp}
  (he :e∈(source q f.val).support) :
  bYa e∈aTf s q (lI u) := by
 have hs :=source_indices f he
 refine mem_filter.mpr ⟨?_,hs.1,hs.2.2.2⟩
 rw [hE]
 exact (b8U hB hJC _).mpr ⟨hs.1.trans_le hq,hs.2.2.1.trans hJ,hs.2.1.trans hC⟩
theorem target_order {q u:ℕ} (f :cy (deg q) (lV q u))
  {e :Exp} (he :e∈(target (source q f.val)).support) :
  4600-(q:ℤ) - lI u≤(e 1 :ℤ)+2*e 2 := by
 classical
 change e∈(target (V 0^(q - deg q)*bqh 0 f.val)).support at he
 rw [map_mul,← qJ,flagO] at he
 have hs :=pL (target (V 0^(q - deg q))) (bqh 2 f.val) he
 obtain ⟨a,_,b,hb,rfl⟩:=Finset.mem_add.mp hs
 have h:=(flag_test f 2 hb).2
 change 4600-(q:ℤ) - lI u≤(b 1 :ℤ)+2*b 2 at h
 simp only [n5 ,oY]
 omega
end
end qHvCGFa
end
section
namespace qNtJgmd
open P5_8_2 MvPolynomial
noncomputable section
local instance :Fact (Nat.Prime i4.p) :=⟨p6⟩
private abbrev Exponent:=Fin 3 →₀ ℕ
private abbrev Forms (d:ℕ) :=ox (Fin 3) F d
private abbrev Triangle (n:ℕ) :=Σ k :Fin n,Fin (k.val+1)
private theorem cuc (n:ℕ) :Nat.card (Triangle n)=tri n:= by
 rw [Nat.card_sigma]
 simp only [Nat.card_fin]
 rw [Fin.sum_univ_eq_sum_range (fun k=>k+1),← show
   (∑ k∈aU (n+1),k) = ∑ k∈aU n,(k+1) by
     rw [Finset.sum_range_succ',add_zero],Finset.sum_range_id,tri,oK,
   Nat.mul_comm]
private theorem degree_eq (e :Exponent) :e.degree=e 0+e 1+e 2 := by
 rw [qm,pG,add_assoc]
private def exponent (d k c:ℕ) :Exponent :=
 Finsupp.equivFunOnFinite.symm ![d - k,k - c,c]
private theorem bdB (d k c:ℕ) (hk :k≤d) (hc:c≤k) :
  (exponent d k c).degree=d:= by
 rw [degree_eq]
 change d - k+(k - c)+c=d
 omega
private theorem exponent_recover (d:ℕ) (e :Exponent) (he :e.degree=d) :
   exponent d (e 1+e 2) (e 2)=e := by
 rw [degree_eq] at he
 ext i
 fin_cases i
 · change d-(e 1+e 2)=e 0
   omega
 · change e 1+e 2 - e 2=e 1
   omega
 · rfl
private def cJL (d:ℕ) : {e :Exponent // e.degree=d} ≃ Triangle (d+1) where
  toFun e :=⟨⟨e.1 1+e.1 2,by
    have he :=e.property
    rw [degree_eq] at he
    omega⟩,⟨e.1 2,pC (qM _ _)⟩⟩
  invFun p:=⟨exponent d p.1 p.2,bdB d p.1 p.2
    (Nat.lt_succ_iff.mp p.1.isLt) (Nat.lt_succ_iff.mp p.2.isLt)⟩
  left_inv e :=oy (exponent_recover d e.1 e.2)
  right_inv p:= by
    have h:=p.2.isLt
    apply Sigma.ext
    · apply Fin.ext
      change p.1.val - p.2.val+p.2.val=p.1.val
      omega
    · apply (Fin.heq_ext_iff (by
        change p.1.val - p.2.val+p.2.val+1=p.1.val+1
        omega)).2
      rfl
private theorem forms_finrank (d:ℕ) :mD F (Forms d)=tri (d+1) := by
 change mD F (ox (Fin 3) F d)= _
 rw [homogeneousSubmodule_eq_finsupp_supported]
 change mD F (restrictSupport F _)= _
 rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport F _)]
 exact (Nat.card_congr (cJL d)).trans (cuc _)
private abbrev iy (a :c9) :=(normalize a).1.toNat
private abbrev extra (a :c9) :=((normalize a).2 - (normalize a).1).toNat
private abbrev FlagRows (a :c9) :=Triangle (iy a) ⊕ Triangle (extra a)
private theorem c9a (a :c9) :Nat.card (FlagRows a)=yC a := by
 rw [Nat.card_sum,cuc,cuc]
 rfl
private def rowExponent (d:ℕ) (a :c9) :FlagRows a→Exponent
 | .inl p=>exponent d p.1 p.2
 | .inr p=>exponent d (p.1.val+iy a - p.2.val) p.2
private theorem extra_lt (a :c9) (b c:ℕ) (h:iy a≤b+c)
  (hbad : ¬ (a.1≤(b:ℤ)+c∧a.2≤(b:ℤ)+2*c)) :
  b+c - iy a+c<extra a := by
 let u:ℤ:=(normalize a).1
 have h₀:0≤u:=pz _ _
 have h₁:a.1≤u:=(pz _ _).trans (le_max_right _ _)
 have h₂:a.2≤ max u a.2 :=le_max_right _ _
 have hw:0≤ max u a.2 - u:=sub_nonneg.mpr (pz _ _)
 change u.toNat≤b+c at h
 change b+c - u.toNat+c<(max u a.2 - u).toNat
 omega
private theorem has_row (d:ℕ) (a :c9) (e :Exponent) (he :e.degree=d)
   (hbad : ¬ (a.1≤(e 1 :ℤ)+e 2∧a.2≤(e 1 :ℤ)+2*e 2)) :
   ∃ r,rowExponent d a r=e := by
 by_cases h:e 1+e 2< iy a
 · exact ⟨.inl ⟨⟨e 1+e 2,h⟩,⟨e 2,pC (qM _ _)⟩⟩,
     exponent_recover d e he⟩
 · have hr :=extra_lt a (e 1) (e 2) (by omega) hbad
   refine ⟨.inr ⟨⟨e 1+e 2 - iy a+e 2,hr⟩,
     ⟨e 2,pC  (qM  _ _)⟩⟩,?_⟩
   change exponent d (e 1+e 2 - iy a+e 2+iy a-e 2) (e 2)=e
   rw [show e 1+e 2 - iy a+e 2+iy a-e 2=e 1+e 2 by omega]
   exact exponent_recover d e he
private theorem flag_homogeneous (i:Fin 3) (d:ℕ) (p:Forms d) :
  (bqh i p.val).IsHomogeneous d:= by
 have hx (j:Fin 3) : (MvPolynomial.X j:lK).IsHomogeneous 1 :=isHomogeneous_X F j
 have hp:p.val.IsHomogeneous d:=p.property
 have hy (y :Fin 3→lK) (h : ∀ j,(y j).IsHomogeneous 1) :
    (MvPolynomial.aeval y p.val).IsHomogeneous d:= by
  simpa only [one_mul] using hp.aeval y h
 unfold bqh
 split_ifs <;> apply hy <;> intro j <;> fin_cases j <;>
  first | exact (hx _).sub (hx _) | exact hx _
private def Bu (d:ℕ) (a :Flags) :Forms d →ₗ[F] ((Σ i:Fin 3,FlagRows (a i))→F) :=
 LinearMap.pi fun r =>
  ((lcoeff F (rowExponent d (a r.1) r.2)).comp (bqh r.1).toLinearMap).domRestrict (Forms d)
private theorem ker_mem (d:ℕ) (a :Flags) (f :oZ (Bu d a)) :
   f.val.val∈cy d a := by
 refine ⟨f.val.property,(oD _).mpr fun i => ?_⟩
 change bqh i f.val.val∈p7 F F _
 rw [AddMonoidAlgebra.mem_supported']
 intro e hbad
 by_cases he :e.degree=d
 · obtain ⟨r,hr⟩:=has_row d (a i) e he hbad
   have hz :=congrFun (LinearMap.mem_ker.mp f.property) ⟨i,r⟩
   change (bqh i f.val.val).coeff (rowExponent d (a i) r)=0 at hz
   rwa [hr] at hz
 · exact (flag_homogeneous i d f.val).coeff_eq_zero he
theorem proof :P5_8_2.c2 := by
 intro d a
 let:qx F (Forms d) :=
   sH (homogeneousSubmodule_fg (Fin 3) F d)
 have hs :cy d a≤Forms d:=inf_le_left
 let:qx F (cy d a) :=
   FiniteDimensional.of_injective (sI hs) (qy hs)
 let L:=Bu d a
 let g:oZ L →ₗ[F] cy d a :=
   ((Forms d).subtype.domRestrict (oZ L)).codRestrict _ (ker_mem d a)
 have hg:oz g:= by
   intro x y h
   have h' := nq (fun z :cy d a=>(z :lK)) h
   exact oy (oy (show x.val.val=y.val.val from h'))
 have hk :=qG hg
 have hd:=L.finrank_range_add_finrank_ker
 rw [forms_finrank] at hd
 have hr :mD F (LinearMap.range L) ≤
     mD F ((Σ i:Fin 3,FlagRows (a i))→F) :=(LinearMap.range L).finrank_le
 rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_sigma,pG] at hr
 simp only [c9a] at hr
 unfold expected
 omega
end
end qNtJgmd
end
section
set_option autoImplicit true
namespace qZtSHva
open P5_8_2 MvPolynomial Finset
open scoped BigOperators
noncomputable section
local instance :Fact (Nat.Prime i4.p) :=⟨p6⟩
local notation "Xₚ" => MvPolynomial.X (R:=F) (σ:=Fin 3)
local notation "h" => Xₚ 0
local notation "u" => Xₚ 1
local notation "v" => Xₚ 2
private def factor (j:Fin 6) :lK :=
 ![v,u,h,h+u,h+v,h*u+h*v+u*v] j
private def orderSpace (a :c9) :Submodule F lK :=
 p7 F F {e :Fin 3 →₀ ℕ |
  a.1≤(e 1 :ℤ)+e 2∧a.2≤(e 1 :ℤ)+2*e 2}
private theorem mem_orderSpace {a :c9} {P:lK} :
  P∈orderSpace a ↔ ∀ e∈P.support,
    a.1≤(e 1 :ℤ)+e 2∧a.2≤(e 1 :ℤ)+2*e 2 :=
 Iff.rfl
private theorem mem_mul {a b:c9} {P Q:lK}
  (hP:P∈orderSpace a) (hQ:Q∈orderSpace b) :
  P*Q∈orderSpace (a.1+b.1,a.2+b.2) := by
 apply mem_orderSpace.mpr
 intro e he
 obtain ⟨s,hs,t,ht,rfl⟩:=Finset.mem_add.mp (pL P Q he)
 obtain ⟨hs₁,hs₂⟩:=mem_orderSpace.mp hP s hs
 obtain ⟨ht₁,ht₂⟩:=mem_orderSpace.mp hQ t ht
 simp only [n5 ,oY]
 omega
private theorem mem_zero_orders (P:lK) :P∈orderSpace (0,0) := by
 apply mem_orderSpace.mpr
 intro e _
 have h₁:0≤(e 1 :ℤ) :=qz _
 have h₂:0≤(e 2 :ℤ) :=qz _
 constructor <;> omega
private theorem mem_pow {a :c9} {P:lK} (hP:P∈orderSpace a) (k :ℕ) :
   P^k∈orderSpace ((k :ℤ)*a.1,(k :ℤ)*a.2) := by
 induction k with
 | zero=>simpa using mem_zero_orders 1
 | succ k ih =>
   simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using mem_mul ih hP
private theorem mem_prod {ι:Type} (s :Finset ι) (P:ι→lK) (a :ι→c9)
   (ha : ∀ j∈s,P j∈orderSpace (a j)) :
   (∏ j∈s,P j)∈orderSpace (∑ j∈s,(a j).1,∑ j∈s,(a j).2) := by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using mem_zero_orders 1
 | insert j s hj ih =>
   rw [prod_insert hj,sum_insert hj,sum_insert hj]
   have hj' : P j∈orderSpace (a j) :=ha j (mem_insert_self _ _)
   have hs : (∏ k∈s,P k)∈orderSpace (∑ k∈s,(a k).1,∑ k∈s,(a k).2) :=
     ih fun k hk=>ha k (mem_insert_of_mem hk)
   exact mem_mul (a :=a j) (b:=(∑ k∈s,(a k).1,∑ k∈s,(a k).2)) hj' hs
private theorem mem_X {a :c9} (i:Fin 3)
  (ha :a.1≤((nI i (1 :ℕ)) 1 :ℤ)+(nI i (1 :ℕ)) 2)
  (hb:a.2≤((nI i (1 :ℕ)) 1 :ℤ)+2*(nI i (1 :ℕ)) 2) :
  Xₚ i∈orderSpace a := by
 apply mem_orderSpace.mpr
 intro e he
 rw [support_X,mem_singleton] at he
 subst e
 exact ⟨ha,hb⟩
private theorem mem_XX {a :c9} (i j:Fin 3)
   (ha :a.1≤((nI i 1+Finsupp.single j 1 :Fin 3 →₀ ℕ) 1 :ℤ) +
     (nI i 1+Finsupp.single j 1 :Fin 3 →₀ ℕ) 2)
   (hb:a.2≤((nI i 1+Finsupp.single j 1 :Fin 3 →₀ ℕ) 1 :ℤ) +
     2*(nI i 1+Finsupp.single j 1 :Fin 3 →₀ ℕ) 2) :
   Xₚ i*Xₚ j∈orderSpace a := by
 apply mem_orderSpace.mpr
 intro e he
 obtain ⟨s,hs,t,ht,rfl⟩:=Finset.mem_add.mp (pL _ _ he)
 rw [support_X,mem_singleton] at hs ht
 subst s t
 exact ⟨ha,hb⟩
private theorem conic_P:bqh 0 (factor 5)=h*u+h*v - u*u:= by
 simp [bqh,factor]
 ring
private theorem conic_Q:bqh 1 (factor 5)=v*u+v*h - u*u:= by
 simp [bqh,factor]
 ring
private theorem conic_O:bqh 2 (factor 5)=v*u+v*h - u*u:= by
 simp [bqh,factor]
 ring
private theorem mem_u:u∈orderSpace (1,1) := by
 apply mem_X
 all_goals norm_num [oj]
private theorem mem_v :v∈orderSpace (1, 2) := by
 apply mem_X
 all_goals norm_num [oj]
private theorem mem_v_sub_u:v - u∈orderSpace (1,1) := by
 refine (orderSpace (1,1)).sub_mem ?_ mem_u
 apply mem_X
 all_goals norm_num [oj]
private theorem mem_conic_P:h*u+h*v - u*u∈orderSpace (1,1) := by
 refine (orderSpace (1,1)).sub_mem ((orderSpace (1,1)).add_mem ?_ ?_) ?_
 all_goals apply mem_XX
 all_goals norm_num [n5 ,oj]
private theorem mem_conic_QO:v*u+v*h - u*u∈orderSpace (1, 2) := by
 refine (orderSpace (1, 2)).sub_mem ((orderSpace (1, 2)).add_mem ?_ ?_) ?_
 all_goals apply mem_XX
 all_goals norm_num [n5 ,oj]
private theorem cN8 (j:Fin 6) (i:Fin 3) :
   bqh i (factor j)∈orderSpace (lz j i) := by
 fin_cases i
 · fin_cases j
   · simpa [bqh,factor,lz] using mem_v
   · simpa [bqh,factor,lz] using mem_u
   · exact mem_zero_orders _
   · exact mem_zero_orders _
   · exact mem_zero_orders _
   · change bqh 0 (factor 5)∈orderSpace (1,1)
     rw [conic_P]
     exact mem_conic_P
 · fin_cases j
   · exact mem_zero_orders _
   · simpa [bqh,factor,lz] using mem_u
   · simpa [bqh,factor,lz] using mem_v_sub_u
   · simpa [bqh,factor,lz] using mem_v
   · exact mem_zero_orders _
   · change bqh 1 (factor 5)∈orderSpace (1, 2)
     rw [conic_Q]
     exact mem_conic_QO
 · fin_cases j
   · simpa [bqh,factor,lz] using mem_u
   · exact mem_zero_orders _
   · simpa [bqh,factor,lz] using mem_v_sub_u
   · exact mem_zero_orders _
   · simpa [bqh,factor,lz] using mem_v
   · change bqh 2 (factor 5)∈orderSpace (1, 2)
     rw [conic_O]
     exact mem_conic_QO
private theorem d5V (j:Fin 6) : (factor j).IsHomogeneous (yE j) := by
 have hx (i:Fin 3) :=isHomogeneous_X F i
 fin_cases j <;> simp [factor,yE]
 · exact hx _
 · exact hx _
 · exact hx _
 · exact (hx _).add (hx _)
 · exact (hx _).add (hx _)
 · exact (((hx _).mul (hx _)).add ((hx _).mul (hx _))).add ((hx _).mul (hx _))
private theorem b2K (j:Fin 6) :factor j≠0:= by
 intro hz
 fin_cases j
 · simpa [factor] using nq (eval (![0,0,1] :Fin 3→F)) hz
 · simpa [factor] using nq (eval (![0,1,0] :Fin 3→F)) hz
 · simpa [factor] using nq (eval (![1,0,0] :Fin 3→F)) hz
 · simpa [factor] using nq (eval (![1,0,0] :Fin 3→F)) hz
 · simpa [factor] using nq (eval (![1,0,0] :Fin 3→F)) hz
 · simpa [factor] using nq (eval (![1,1,0] :Fin 3→F)) hz
private def product (m:oq) :lK := ∏ j,factor j^m j
private theorem product_mem {d:ℕ} {a :Flags} {m:oq}
    (hd:cost m≤d) {P:lK} (hP:P∈cy (d - cost m) (wD a m)) :
    product m*P∈cy d a := by
  obtain ⟨hdeg,hflag⟩:=Submodule.mem_inf.mp hP
  refine Submodule.mem_inf.mpr ⟨?_,(oD _).mpr fun i => ?_⟩
  · have hp: (product m).IsHomogeneous (cost m) := by
      unfold product cost
      apply IsHomogeneous.prod
      intro j _
      simpa only [Nat.mul_comm] using (d5V j).pow (m j)
    have hdegree :=hdeg
    rw [mem_homogeneousSubmodule] at hdegree ⊢
    simpa only [Nat.add_sub_of_le hd] using hp.mul hdegree
  · have hi:bqh i P∈orderSpace (wD a m i) :=(oD _).mp hflag i
    let spent:Orders :=
      (∑ j,(m j:ℤ)*(lz j i).1,∑ j,(m j:ℤ)*(lz j i).2)
    have hp:bqh i (product m)∈orderSpace spent:= by
      rw [product,map_prod]
      simp only [map_pow]
      exact mem_prod univ _ (fun j=>((m j:ℤ)*(lz j i).1,
        (m j:ℤ)*(lz j i).2)) fun j _=>mem_pow (cN8 j i) (m j)
    have he : (spent.1+(wD a m i).1,spent.2+(wD a m i).2)=a i:= by
      apply Prod.ext <;> dsimp [spent,wD] <;> omega
    change bqh i (product m*P)∈orderSpace (a i)
    rw [map_mul,← he]
    exact mem_mul hp hi
theorem proof :P5_8_2.c3:= by
 intro d a m hd
 have :Module.Finite F (ox (Fin 3) F d) :=
  sH (homogeneousSubmodule_fg (Fin 3) F d)
 have hle :cy d a≤ox (Fin 3) F d:=inf_le_left
 have :Module.Finite F (cy d a) :=
  Module.Finite.of_injective (sI hle) (qy hle)
 let f :=(sS F (product m)).domRestrict (cy (d-cost m) (wD a m))
 let g:=f.codRestrict (cy d a) (fun P=>product_mem hd P.property)
 have hn:product m≠0 :=
  Finset.prod_ne_zero_iff.mpr fun j _=>pow_ne_zero _ (b2K j)
 apply qG (f :=g)
 intro P Q hpq
 exact oy (p5 hn (nq Subtype.val hpq))
end
end qZtSHva
end

end Merged_DdZCUPQZb
