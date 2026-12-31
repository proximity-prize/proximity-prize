import ProximityPrize.SubmissionLower.LegacyPart030
import ProximityPrize.SubmissionLower.LegacyPart114
import Mathlib.RingTheory.Valuation.LocalSubring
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
import ArkLib.ToMathlib.LinearAlgebra.FiniteDimensional
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace K1_14_2_4
set_option autoImplicit true
noncomputable section
open K1 K1_14 Polynomial
open scoped BigOperators
abbrev ParameterRing(n:ℕ):=MvPolynomial (Fin n) L
abbrev FamilyEquation(n:ℕ):=Polynomial (Polynomial (ParameterRing n))
abbrev SourceRing(n:ℕ):=MvPolynomial (Option (Fin n)) FX
def specialize{n:ℕ}(f:FamilyEquation n)(t:Fin n→ L):
  Polynomial (Polynomial L):=
 f.map (Polynomial.mapRingHom (MvPolynomial.eval t))
def FamilyDegree{n:ℕ}(f:FamilyEquation n)(g:ℕ):Prop:=
 f.natDegree≤g∧ ∀i j,((f.coeff i).coeff j).totalDegree≤1
def markedPoint{n:ℕ}(t:Fin n→ L)(S:(Polynomial K)):Option (Fin n)→FX
 | none=>atX S
 | some j=>algebraMap L FX (t j)
def taylorPower(d:ℕ):ℕ:=2*d-1
def ordinateBound(d g:ℕ):ℕ:=1+taylorPower d*(g-1)
abbrev SliceField(n:ℕ):=FractionRing (SourceRing n)
abbrev SliceAmbient(n:ℕ):=MvPolynomial (Option (Fin n)) (SliceField n)
def sliceVariable{n:ℕ}(i:Option (Fin n)):SliceField n:=
 algebraMap (SourceRing n) (SliceField n) (MvPolynomial.X i)
def parameterCut(n:ℕ):SliceAmbient n:=
 (∑j:Fin n,MvPolynomial.C (sliceVariable (some j))*MvPolynomial.X (some j)) -
  MvPolynomial.C (sliceVariable (n:=n) none)
def ordinateCut(n:ℕ):SliceAmbient n:=
 MvPolynomial.X none-MvPolynomial.C (sliceVariable (n:=n) none)
abbrev SectionRing{n:ℕ} (J:Ideal (SourceRing n)) (q:SliceAmbient n):=
 SliceAmbient n ⧸
  (J.map (MvPolynomial.map (algebraMap FX (SliceField n)))⊔Ideal.span {q})
structure SliceBounds{n:ℕ} (J:Ideal (SourceRing n)) (Dparam Dy:ℕ):Prop where
 parameter_finite:Module.Finite (SliceField n) (SectionRing J (parameterCut n))
 parameter_length:Module.finrank (SliceField n) (SectionRing J (parameterCut n))≤Dparam
 ordinate_finite:Module.Finite (SliceField n) (SectionRing J (ordinateCut n))
 ordinate_length:Module.finrank (SliceField n) (SectionRing J (ordinateCut n))≤Dy
structure RegularChart(U:Finset K) (s:K→(Polynomial K)) (g H n:ℕ) where
 equation:FamilyEquation n
 equation_degree:FamilyDegree equation g
 parameter:K→Fin n→ L
 source:Ideal (SourceRing n)
 source_prime:source.IsPrime
 source_dim:(MvPolynomial.affineHilbertPolynomial source).natDegree≤1
 slices:SliceBounds source (g*H) H
 lies_on:∀γ∈U,markedPoint (parameter γ) (s γ)∈MvPolynomial.zeroLocus FX source
 root:∀γ∈U,(specialize equation (parameter γ)).eval (liftPoly (s γ))=0
 simple:∀γ∈U,(specialize equation (parameter γ)).derivative.eval (liftPoly (s γ))≠0
structure TaylorForms(n a b:ℕ) where
 denominator:SourceRing n
 numerator:K→ SourceRing n
 denominator_bound:denominator∈MvPolynomial.restrictBidegree (Fin n) FX a b
 numerator_bound:∀x,numerator x∈MvPolynomial.restrictBidegree (Fin n) FX a b
def TaylorForms.Recovers{n a b:ℕ}(C:TaylorForms n a b)
  (t:Fin n→ L)(S:(Polynomial K)):Prop:=
 let ev:=MvPolynomial.aeval (markedPoint t S)
 ev C.denominator≠0 ∧
  ∀x,ev (C.numerator x)=ev C.denominator*seedEmbedding (S.eval x)
abbrev LinearRing(n a b:ℕ):=
 MvPolynomial (MvPolynomial.bidegreeExponents (Fin n) a b) FX
def linearIdeal{n:ℕ}(a b:ℕ)(J:Ideal (SourceRing n)):
  Ideal (LinearRing n a b):=
 J.comap (MvPolynomial.bidegreeMap (Fin n) FX a b)
end
end K1_14_2_4
namespace K1_14_2_4_1
set_option autoImplicit true
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4
open scoped Polynomial BigOperators
abbrev ConstantSeeds:=MvPolynomial (Fin 2) L
abbrev constantIdeal(C₀:ConstantSeeds):Ideal ConstantSeeds:=Ideal.span {C₀}
instance (C₀:ConstantSeeds) [h:Fact (Irreducible C₀)]:(constantIdeal C₀).IsPrime:=
 (Ideal.span_singleton_prime h.out.ne_zero).mpr
  (UniqueFactorizationMonoid.irreducible_iff_prime.mp h.out)
abbrev ConstantSeedRing(C₀:ConstantSeeds):=ConstantSeeds ⧸ constantIdeal C₀
abbrev ConstantSeedField(C₀:ConstantSeeds):=FractionRing (ConstantSeedRing C₀)
abbrev ConstantSeedX(C₀:ConstantSeeds):=FractionRing (Polynomial (ConstantSeedField C₀))
def constToSeed(C₀:ConstantSeeds):L →+* ConstantSeedField C₀:=
 (algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀)).comp
  ((Ideal.Quotient.mk (constantIdeal C₀)).comp MvPolynomial.C)
def seedCoordinate(C₀:ConstantSeeds)(i:Fin 2):ConstantSeedField C₀:=
 algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀)
  (Ideal.Quotient.mk (constantIdeal C₀) (MvPolynomial.X i))
def insertX(C₀:ConstantSeeds):(Polynomial (ConstantSeedField C₀)) →+* ConstantSeedX C₀:=
 algebraMap _ _
def insertConstant(C₀:ConstantSeeds):ConstantSeedField C₀ →+* ConstantSeedX C₀:=
 (insertX C₀).comp Polynomial.C
def extendX(C₀:ConstantSeeds)[Fact (Irreducible C₀)]:FX →+* ConstantSeedX C₀:=
 IsFractionRing.map (j:=Polynomial.mapRingHom (constToSeed C₀))
  (Polynomial.map_injective (constToSeed C₀) (constToSeed C₀).injective)
def seedEquation(C₀:ConstantSeeds):Ideal Seeds:=
 Ideal.span {MvPolynomial.map ((algebraMap (Polynomial L) FX).comp (Polynomial.C:L →+* (Polynomial L))) C₀}
def genericRootMap(C₀:ConstantSeeds)[Fact (Irreducible C₀)]:
  RootAmbient →+* (Polynomial (ConstantSeedX C₀)):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp (extendX C₀))
  ![Polynomial.C (insertConstant C₀ (seedCoordinate C₀ 0)),
   Polynomial.C (insertConstant C₀ (seedCoordinate C₀ 1)),Polynomial.X]
structure PrimitiveRoot(C₀:ConstantSeeds) [Fact (Irreducible C₀)]
  (J:Ideal RootAmbient)(g:ℕ) where
 equation:(Polynomial ((Polynomial (ConstantSeedField C₀))))
 primitive:equation.IsPrimitive
 degree:equation.natDegree=g
 irreducible:Irreducible (equation.map (insertX C₀))
 contraction:J=(Ideal.span {equation.map (insertX C₀)}).comap (genericRootMap C₀)
structure CoefficientChart{C₀:ConstantSeeds} [Fact (Irreducible C₀)]
  {J:Ideal RootAmbient}{g:ℕ}(R:PrimitiveRoot C₀ J g)(n:ℕ) where
 coordinate:Fin n→ ConstantSeedField C₀
 scale:(ConstantSeedField C₀)ˣ
 equation:FamilyEquation n
 degree:FamilyDegree equation g
 generic_eq:equation.map
   (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (constToSeed C₀) coordinate)) =
  Polynomial.C (Polynomial.C (scale:ConstantSeedField C₀))*R.equation
 coordinates_are_coefficients:∀i, ∃j k,
  coordinate i=((Polynomial.C (Polynomial.C (scale:ConstantSeedField C₀)) *
   R.equation).coeff j).coeff k
 normalized:∃ℓ:Fin n→ L,(∑i,constToSeed C₀ (ℓ i)*coordinate i)=1
abbrev ChartBaseRing(n:ℕ):=MvPolynomial (Fin 2 ⊕ Fin n) FX
abbrev ParameterGeometry(n:ℕ):=MvPolynomial (Fin n) FX
def parameterInclusion(n:ℕ):ParameterGeometry n →+* ChartBaseRing n:=
 (MvPolynomial.rename Sum.inr).toRingHom
def chartBaseMap{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  ChartBaseRing n →+* ConstantSeedX C₀:=
 MvPolynomial.eval₂Hom (extendX C₀)
  (Sum.elim (insertConstant C₀ ∘ seedCoordinate C₀) (insertConstant C₀ ∘ A.coordinate))
def chartBase{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):Ideal (ChartBaseRing n):=
 RingHom.ker (chartBaseMap A)
def chartRootMap{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  SourceRing n →+* (Polynomial (ConstantSeedX C₀)):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp (extendX C₀))
  (fun i=>i.elim Polynomial.X (Polynomial.C ∘ insertConstant C₀ ∘ A.coordinate))
def chartSource{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):Ideal (SourceRing n):=
 (Ideal.span {R.equation.map (insertX C₀)}).comap (chartRootMap A)
def baseMark{n:ℕ}(z:K)(t:Fin n→ L):Fin 2 ⊕ Fin n→FX:=
 Sum.elim ![seedEmbedding z,(seedEmbedding z)^p] (fun i=>algebraMap L FX (t i))
def baseCut(n:ℕ):MvPolynomial (Fin 2 ⊕ Fin n) (SliceField n):=
 (∑i:Fin n,MvPolynomial.C (sliceVariable (some i))*MvPolynomial.X (Sum.inr i)) -
  MvPolynomial.C (sliceVariable (n:=n) none)
abbrev BaseSection{n:ℕ} (B:Ideal (ChartBaseRing n)):=
 MvPolynomial (Fin 2 ⊕ Fin n) (SliceField n) ⧸
  (B.map (MvPolynomial.map (algebraMap FX (SliceField n)))⊔Ideal.span {baseCut n})
structure BaseHeight{n:ℕ} (B:Ideal (ChartBaseRing n)) (H:ℕ):Prop where
 dimension:(MvPolynomial.affineHilbertPolynomial B).natDegree≤1
 finite:Module.Finite (SliceField n) (BaseSection B)
 length:Module.finrank (SliceField n) (BaseSection B)≤H
end
end K1_14_2_4_1
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
namespace K1_14_2_4_1
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4
open scoped Polynomial
def c1:Prop:=
 ∀(C₀:ConstantSeeds) [Fact (Irreducible C₀)] (J:Ideal RootAmbient) (g:ℕ),
  J.IsPrime→J.comap rootSeeds=seedEquation C₀ →
  Module.Finite SeedField (RootSeedSection J) →
  Module.finrank SeedField (RootSeedSection J)=C₀.totalDegree*g→0<g →
  Nonempty (PrimitiveRoot C₀ J g)
def c2:Prop:=
 ∀(C₀:ConstantSeeds) [Fact (Irreducible C₀)] (J:Ideal RootAmbient) (g:ℕ)
  (R:PrimitiveRoot C₀ J g)(T:Finset K)(z:K→K)(s:K→(Polynomial K)),
  (∀γ∈T,OnRoot J (z γ) (s γ)) →
  ∃(n:ℕ) (A:CoefficientChart R n) (t:K→Fin n→ L),
   (∀γ∈T,baseMark (z γ) (t γ)∈MvPolynomial.zeroLocus FX (chartBase (C₀:=C₀) A)) ∧
   (∀γ∈T,markedPoint (t γ) (s γ)∈MvPolynomial.zeroLocus FX (chartSource (C₀:=C₀) A)) ∧
   (∀γ∈T,(specialize A.equation (t γ)).eval (liftPoly (s γ))=0)
def c3:Prop:=
 ∀(C₀:ConstantSeeds) [Fact (Irreducible C₀)] (J:Ideal RootAmbient) (g H n:ℕ)
  (R:PrimitiveRoot C₀ J g)(A:CoefficientChart R n),
  0<g→Module.Finite SeedField (RootYSection J) →
  Module.finrank SeedField (RootYSection J)≤H→BaseHeight (chartBase (C₀:=C₀) A) H
def c4:Prop:=
 ∀(C₀:ConstantSeeds) [Fact (Irreducible C₀)] (J:Ideal RootAmbient) (g H n:ℕ)
  (R:PrimitiveRoot C₀ J g)(A:CoefficientChart R n),
  BaseHeight (chartBase (C₀:=C₀) A) H→Module.Finite SeedField (RootYSection J) →
  Module.finrank SeedField (RootYSection J)≤H →
  (MvPolynomial.affineHilbertPolynomial (chartSource (C₀:=C₀) A)).natDegree≤1 ∧
  SliceBounds (chartSource (C₀:=C₀) A) (g*H) H
def c5:Prop:=
 ∀(n H:ℕ) (B:Ideal (ChartBaseRing n)),B.IsPrime→BaseHeight B H →
  ∀(q:ParameterGeometry n),parameterInclusion n q∉B →
  ∀(V:Finset K) (pt:K→Fin 2 ⊕ Fin n→FX),Set.InjOn pt (V:Set K) →
   (∀γ∈V,pt γ∈MvPolynomial.zeroLocus FX B ∧
    MvPolynomial.aeval (pt γ) (parameterInclusion n q)=0) →
   V.card≤q.totalDegree*H
end
end K1_14_2_4_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace K1_14_2_4_1_4
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped Polynomial
variable{C₀:ConstantSeeds} [Fact (Irreducible C₀)]{J:Ideal RootAmbient}{g n:ℕ}
abbrev rootPolynomial(R:PrimitiveRoot C₀ J g):=R.equation.map (insertX C₀)
abbrev RootField(R:PrimitiveRoot C₀ J g):=AdjoinRoot (rootPolynomial (C₀:=C₀) R)
instance (R:PrimitiveRoot C₀ J g):Fact (Irreducible (rootPolynomial (C₀:=C₀) R)):=
 ⟨R.irreducible⟩
scoped instance seedXAlgebra (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] :
  Algebra FX (ConstantSeedX C₀):=(extendX C₀).toAlgebra
abbrev BaseRing{R:PrimitiveRoot C₀ J g} (A:CoefficientChart R n):=
 ChartBaseRing n ⧸ chartBase (C₀:=C₀) A
def baseEmbedding{R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  BaseRing (C₀:=C₀) A →ₐ[FX] ConstantSeedX C₀:=
 Ideal.kerLiftAlg {
  toRingHom:=chartBaseMap (C₀:=C₀) A
  commutes' a:=MvPolynomial.eval₂Hom_C _ _ a }
def originalEmbedding(R:PrimitiveRoot C₀ J g):
  (RootAmbient ⧸ J) →ₐ[FX] RootField (C₀:=C₀) R:=
 Ideal.Quotient.liftₐ J
  { toRingHom:=(AdjoinRoot.mk (rootPolynomial (C₀:=C₀) R)).comp (genericRootMap C₀)
    commutes' a:=by
     change ((AdjoinRoot.mk (rootPolynomial (C₀:=C₀) R)).comp (genericRootMap C₀)) (MvPolynomial.C a) =
      algebraMap FX (RootField (C₀:=C₀) R) a
     rw[RingHom.comp_apply,genericRootMap,MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply,AdjoinRoot.mk_C]
     exact DFunLike.congr_fun (AdjoinRoot.algebraMap_eq' FX (f:=rootPolynomial (C₀:=C₀) R)).symm a }
  (fun f hf=>by
   rw[R.contraction] at hf
   exact(Ideal.Quotient.eq_zero_iff_mem (I:=Ideal.span {rootPolynomial (C₀:=C₀) R})).mpr hf)
def imageEmbedding{R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  (SourceRing n ⧸ chartSource (C₀:=C₀) A) →ₐ[FX] RootField (C₀:=C₀) R:=
 Ideal.Quotient.liftₐ (chartSource (C₀:=C₀) A)
  { toRingHom:=(AdjoinRoot.mk (rootPolynomial (C₀:=C₀) R)).comp (chartRootMap (C₀:=C₀) A)
    commutes' a:=by
     change ((AdjoinRoot.mk (rootPolynomial (C₀:=C₀) R)).comp (chartRootMap (C₀:=C₀) A)) (MvPolynomial.C a) =
      algebraMap FX (RootField (C₀:=C₀) R) a
     rw[RingHom.comp_apply,chartRootMap,MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply,AdjoinRoot.mk_C]
     exact DFunLike.congr_fun (AdjoinRoot.algebraMap_eq' FX (f:=rootPolynomial (C₀:=C₀) R)).symm a }
  (fun _ hf=>(Ideal.Quotient.eq_zero_iff_mem (I:=Ideal.span {rootPolynomial (C₀:=C₀) R})).mpr hf)
open scoped TensorProduct
abbrev Other{ι:Type} (offset:ι):={i:ι // i≠offset}
abbrev CutField(k ι:Type) [Field k]:=FractionRing (MvPolynomial ι k)
def genericVariable{k ι:Type} [Field k](i:ι):CutField k ι:=
 algebraMap (MvPolynomial ι k) (CutField k ι) (MvPolynomial.X i)
def offsetMap{k ι A:Type} [Field k][CommRing A][Algebra k A]
  (offset:ι)(u:MvPolynomial (Other offset) A):
  MvPolynomial ι k →+* MvPolynomial (Other offset) A:=by
 classical
 exact MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k A))
  (fun i=>if hi:i= offset then u else MvPolynomial.X ⟨i,hi⟩)
abbrev offsetAlgebra{k ι A:Type} [Field k] [CommRing A] [Algebra k A]
  (offset:ι)(u:MvPolynomial (Other offset) A):
  Algebra (MvPolynomial ι k) (MvPolynomial (Other offset) A):=
 (offsetMap (k:=k) offset u).toAlgebra
abbrev GenericFibre(k:Type) [Field k] {ι A:Type} [CommRing A] [Algebra k A]
  (offset:ι)(u:MvPolynomial (Other offset) A):=
 letI:=offsetAlgebra (k:=k) offset u
 CutField k ι ⊗[MvPolynomial ι k] MvPolynomial (Other offset) A
def cutAtOffset{k ι σ:Type} [Field k](offset:ι)
  (u:MvPolynomial (Other offset) (MvPolynomial σ k)):
  MvPolynomial σ (CutField k ι):=
 MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap k (CutField k ι)))
   (fun i=>MvPolynomial.C (genericVariable i.val)) u -
  MvPolynomial.C (genericVariable offset)
abbrev PresentedSection{k ι σ:Type} [Field k] (offset:ι)
  (I:Ideal (MvPolynomial σ k))(u:MvPolynomial (Other offset) (MvPolynomial σ k)):=
 MvPolynomial σ (CutField k ι) ⧸
  (I.map (MvPolynomial.map (algebraMap k (CutField k ι)))⊔Ideal.span {cutAtOffset offset u})
def parameterForm{n:ℕ}{A:Type} [CommRing A](x:Fin n→ A):
  MvPolynomial (Other (none:Option (Fin n))) A:=
 ∑i,MvPolynomial.X ⟨some i,Option.some_ne_none i⟩*MvPolynomial.C (x i)
def LengthBound(F M:Type)[Field F][AddCommGroup M][Module F M](d:ℕ):Prop:=
 Module.Finite F M∧Module.finrank F M≤d
end
end K1_14_2_4_1_4
end
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
namespace K1_14_2_4_1_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped Polynomial
variable{C₀:ConstantSeeds} [Fact (Irreducible C₀)]{J:Ideal RootAmbient}{g:ℕ}
abbrev rootEquation(R:PrimitiveRoot C₀ J g):=R.equation.map (insertX C₀)
instance (R:PrimitiveRoot C₀ J g):Fact (Irreducible (rootEquation (C₀:=C₀) R)):=⟨R.irreducible⟩
abbrev RootField(R:PrimitiveRoot C₀ J g):=AdjoinRoot (rootEquation (C₀:=C₀) R)
def generic(R:PrimitiveRoot C₀ J g):RootAmbient →+* RootField (C₀:=C₀) R:=
 (AdjoinRoot.mk (rootEquation (C₀:=C₀) R)).comp (genericRootMap C₀)
def seedInRoot(R:PrimitiveRoot C₀ J g):ConstantSeedField C₀ →+* RootField (C₀:=C₀) R:=
 (AdjoinRoot.of (rootEquation (C₀:=C₀) R)).comp (insertConstant C₀)
structure MarkLift(R:PrimitiveRoot C₀ J g) (z:K) (S:(Polynomial K)) where
 V:ValuationSubring (RootField (C₀:=C₀) R)
 ambient:RootAmbient →+* V
 generic_eq:V.toSubring.subtype.comp ambient=generic (C₀:=C₀) R
 marked_eq:(IsLocalRing.residue V).comp ambient =
  ((IsLocalRing.residue V).comp (ambient.comp MvPolynomial.C)).comp (rootMarkHom z S)
def MarkLift.fx{R:PrimitiveRoot C₀ J g}{z:K}{S:(Polynomial K)}(M:MarkLift (C₀:=C₀) R z S):
  FX →+* M.V:=
 M.ambient.comp MvPolynomial.C
def MarkLift.constant{R:PrimitiveRoot C₀ J g}{z:K}{S:(Polynomial K)}(M:MarkLift (C₀:=C₀) R z S):
  L →+* M.V:=
 M.fx.comp (algebraMap L FX)
def MarkLift.ConstantResidues{R:PrimitiveRoot C₀ J g}{z:K}{S:(Polynomial K)}
  (M:MarkLift (C₀:=C₀) R z S):Prop:=
 ∀(a:ConstantSeedField C₀) (ha:seedInRoot (C₀:=C₀) R a∈M.V),
  ∃c:L,IsLocalRing.residue M.V ⟨seedInRoot (C₀:=C₀) R a,ha⟩ =
   IsLocalRing.residue M.V (M.constant c)
end
end K1_14_2_4_1_2
end
section
set_option autoImplicit false
namespace K1_14_2_4_1_5
noncomputable section
open K1_14 K1_14_2_4_1 MvPolynomial
open scoped TensorProduct
abbrev Base{n:ℕ} (B:Ideal (ChartBaseRing n)):=ChartBaseRing n ⧸ B
abbrev SlopeField(n:ℕ):=FractionRing (ParameterGeometry n)
abbrev ExtendedBase{n:ℕ} (B:Ideal (ChartBaseRing n)):=
 SlopeField n ⊗[FX] Base B
scoped instance extendedBaseCommRing {n : ℕ} (B : Ideal (ChartBaseRing n)) :
  CommRing (ExtendedBase B):=
 Algebra.TensorProduct.instCommRing (R:=FX) (A:=SlopeField n) (B:=Base B)
scoped instance extendedBaseCommSemiring {n : ℕ} (B : Ideal (ChartBaseRing n)) :
  CommSemiring (ExtendedBase B):=
 Algebra.TensorProduct.instCommSemiring (R:=FX) (A:=SlopeField n) (B:=Base B)
def extendBase{n:ℕ}(B:Ideal (ChartBaseRing n)):Base B →ₐ[FX] ExtendedBase B:=
 Algebra.TensorProduct.includeRight
def parameterEval{n:ℕ}(B:Ideal (ChartBaseRing n)):
  MvPolynomial (Fin n) (SlopeField n) →ₐ[SlopeField n] ExtendedBase B:=
 MvPolynomial.aeval (R:=SlopeField n) (S₁:=ExtendedBase B)
  (fun i:Fin n=>extendBase B (Ideal.Quotient.mk B (MvPolynomial.X (Sum.inr i))))
def parameterDegreeLE{n:ℕ}(B:Ideal (ChartBaseRing n))(d:ℕ):
  Submodule (SlopeField n) (ExtendedBase B):=
 (restrictTotalDegree (Fin n) (SlopeField n) d).map (parameterEval B).toLinearMap
def genericLinear{n:ℕ}(B:Ideal (ChartBaseRing n)):ExtendedBase B:=
 ∑i:Fin n,(algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.X i)) •
  extendBase B (Ideal.Quotient.mk B (MvPolynomial.X (Sum.inr i)))
variable{F A:Type} [Field F][CommRing A][Algebra F A]
def powerSpan(a:A)(W:Submodule F A):ℕ→ Submodule F A
 | 0=>W
 | k+1=>W⊔(powerSpan a W k).map (LinearMap.mulLeft F a)
instance (a:A) (W:Submodule F A) [Module.Finite F W] (k:ℕ):
  Module.Finite F (powerSpan a W k):=by
 induction k with
 | zero=>exact ‹Module.Finite F W›
 | succ k ih=>
  let:=ih
  change Module.Finite F ↥(W⊔(powerSpan a W k).map (LinearMap.mulLeft F a))
  infer_instance
instance {n:ℕ} (B:Ideal (ChartBaseRing n)) (d:ℕ):
  Module.Finite (SlopeField n) (parameterDegreeLE B d):=by
 unfold parameterDegreeLE
 infer_instance
end
end K1_14_2_4_1_5
end
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace K1_14_2_4_3
set_option autoImplicit false
noncomputable section
open K1_14 K1_14_2_4 MvPolynomial
abbrev extendedIdeal{n:ℕ} (J:Ideal (SourceRing n)):Ideal (SliceAmbient n):=
 J.map (MvPolynomial.map (algebraMap FX (SliceField n)))
abbrev ExtendedRing{n:ℕ} (J:Ideal (SourceRing n)):=
 SliceAmbient n ⧸ extendedIdeal J
abbrev box{n:ℕ} (J:Ideal (SourceRing n)) (u v:ℕ):
  Submodule (SliceField n) (ExtendedRing J):=
 quotientBidegreeLE (extendedIdeal J) u v
abbrev cutClass{n:ℕ} (J:Ideal (SourceRing n)) (q:SliceAmbient n):
  ExtendedRing J:=
 Ideal.Quotient.mk (extendedIdeal J) q
def BoundaryRegular{n:ℕ}(J:Ideal (SourceRing n))(q:SliceAmbient n)
  (du dv:ℕ):Prop:=
 ∃N:ℕ, ∀u v:ℕ,N≤u→N≤v →
  (∀x∈box J (u+1) v,cutClass J q*x∈box J (u+du) (v+dv)→x∈box J u v) ∧
  (∀x∈box J u (v+1),cutClass J q*x∈box J (u+du) (v+dv)→x∈box J u v)
end
end K1_14_2_4_3
namespace K1_14_2_4
set_option autoImplicit true
noncomputable section
open K1 K1_14 K1_14_2 Polynomial MvPolynomial Finset
open scoped BigOperators
def c3:Prop:=
 ∀(n a b Dparam Dy:ℕ),0<a→0<b →
  ∀J:Ideal (SourceRing n),J.IsPrime →
   (affineHilbertPolynomial J).natDegree=1→ SliceBounds J Dparam Dy →
   affineDegree (linearIdeal a b J)≤((b*Dparam+a*Dy:ℕ):ℚ)
theorem proper_section_card{σ:Type} [Finite σ]
  {P:Ideal (MvPolynomial σ FX)} [P.IsPrime]
  (B:Finset K)(point:K→σ→FX)(hinj:Set.InjOn point (B:Set K))
  {q:MvPolynomial σ FX}(hq:q∉P)(hlinear:q.totalDegree≤1)
  (hpoints:∀γ∈B,point γ∈zeroLocus FX (P⊔Ideal.span {q}))
  {D:ℕ}(hdim:(affineHilbertPolynomial P).natDegree≤1)
  (hdeg:(affineHilbertPolynomial P).natDegree=1→affineDegree P≤(D:ℚ)):
  B.card≤D:=by
 classical
 let comps:=(P⊔Ideal.span {q}).minimalPrimesFinset
 let slice (Q:Ideal (MvPolynomial σ FX)):=B.filter fun γ=>point γ∈zeroLocus FX Q
 have cover (γ:K) (hγ:γ∈B):∃Q∈comps,γ∈slice Q:=by
  obtain⟨Q,hQ,hγQ⟩:=
   exists_retainedMinimalPrime_of_mem_zeroLocus _ 1 _ (hpoints γ hγ) (by simp)
  exact⟨Q,Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,
   mem_filter.mpr ⟨hγ,hγQ⟩⟩
 have dim (Q:Ideal (MvPolynomial σ FX)) (hQ:Q∈comps):
   (affineHilbertPolynomial Q).natDegree+1=(affineHilbertPolynomial P).natDegree:=
  principalCut_natDegree_affineHilbertPolynomial_add_one hq (Ideal.mem_minimalPrimesFinset.mp hQ)
 by_cases hcurve:(affineHilbertPolynomial P).natDegree=1
 · have local_count (Q:Ideal (MvPolynomial σ FX)) (hQ:Q∈comps):
     ((slice Q).card:ℚ)≤affineDegree Q:=by
    obtain⟨hfinite,hn⟩:=finite_zeroLocus_and_ncard_le_affineDegree (K:=FX) Q
     (by have:=dim Q hQ;omega)
    let im:=(slice Q).image point
    have hsub:(im:Set _)⊆zeroLocus FX Q:=by
     intro x hx
     obtain⟨γ,hγ,rfl⟩:=mem_image.mp hx
     exact(mem_filter.mp hγ).2
    have h:=Set.ncard_le_ncard hsub hfinite
    rw[Set.ncard_coe_finset,card_image_of_injOn (hinj.mono (filter_subset _ _))] at h
    exact(Nat.cast_le.mpr h).trans hn
   have hsum:B.card≤ ∑Q∈comps,(slice Q).card:=
    (card_le_card fun γ hγ=>mem_biUnion.mpr (cover γ hγ)).trans card_biUnion_le
   have hsumQ:(B.card:ℚ)≤ ∑Q∈comps,((slice Q).card:ℚ):=by exact_mod_cast hsum
   have hbudget:(∑Q∈comps,affineDegree Q)≤affineDegree P:=by
    simpa only[comps,Nat.cast_one,one_mul] using
     principalCut_sum_affineDegree_minimalPrimes_le hq hlinear
   exact_mod_cast hsumQ.trans ((sum_le_sum local_count).trans (hbudget.trans (hdeg hcurve)))
 · have hB:B= ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro γ hγ
    obtain⟨Q,hQ,_⟩:=cover γ hγ
    have:=dim Q hQ
    omega
   simp[hB]
end
end K1_14_2_4
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
end
