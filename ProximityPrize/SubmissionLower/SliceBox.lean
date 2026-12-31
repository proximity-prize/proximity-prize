import ProximityPrize.SubmissionLower.LegacyPart030
import ProximityPrize.SubmissionLower.LegacyPart115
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

section
set_option autoImplicit true
section
namespace K1_14_2_4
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
end
section
namespace K1_14_2_4_1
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
set_option autoImplicit false
namespace K1_14_2_4_3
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
end
section
namespace K1_14_2_4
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
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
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
open scoped Polynomial BigOperators
private def abscissa:FX:=algebraMap (Polynomial L) FX Polynomial.X
private def coefficientsAtX(n:ℕ):(Polynomial (ParameterRing n)) →+* ParameterGeometry n:=
 Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX)) (MvPolynomial.C abscissa)
def equationAtX{n:ℕ}(f:FamilyEquation n):(Polynomial (ParameterGeometry n)):=
 f.map (coefficientsAtX n)
def chartResultant{n:ℕ}(f:FamilyEquation n)(g:ℕ):ParameterGeometry n:=
 (equationAtX f).resultant (equationAtX f).derivative g (g-1)
private theorem coefficient_degree{n:ℕ}{f:FamilyEquation n}{g:ℕ}
  (hf:FamilyDegree f g)(j:ℕ):((equationAtX f).coeff j).totalDegree≤1:=by
 rw[equationAtX,Polynomial.coeff_map,(f.coeff j).as_sum_range_C_mul_X_pow,map_sum]
 apply MvPolynomial.totalDegree_finsetSum_le
 intro i _
 rw[map_mul,map_pow]
 simp only[coefficientsAtX,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
  Polynomial.eval₂_X]
 rw[←map_pow MvPolynomial.C]
 have hm:(MvPolynomial.map (algebraMap L FX) ((f.coeff j).coeff i)).totalDegree ≤
   ((f.coeff j).coeff i).totalDegree:=by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap L FX) ((f.coeff j).coeff i))
 exact(MvPolynomial.totalDegree_mul _ _).trans (by
  rw[MvPolynomial.totalDegree_C,add_zero]
  exact hm.trans (hf.2 j i))
theorem chartResultant_degree{n:ℕ}{f:FamilyEquation n}{g:ℕ}
  (hf:FamilyDegree f g)(hg:0<g):(chartResultant f g).totalDegree≤taylorPower g:=by
 classical
 let F:=equationAtX f
 have hd (i:ℕ):(F.derivative.coeff i).totalDegree≤1:=by
  have hcast:((i:ParameterGeometry n)+1)=MvPolynomial.C ((i:FX)+1):=by simp
  rw[Polynomial.coeff_derivative,hcast]
  exact(MvPolynomial.totalDegree_mul _ _).trans (by
   simpa only[MvPolynomial.totalDegree_C,add_zero] using coefficient_degree hf (i+1))
 let M:=Polynomial.sylvester F F.derivative g (g-1)
 have hentry (i j:Fin (g+(g-1))):(M i j).totalDegree≤1:=by
  cases j using Fin.addCases with
  | left j=>
   simp only[M,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left]
   split_ifs
   · exact hd _
   · simp
  | right j=>
   simp only[M,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right]
   split_ifs
   · exact coefficient_degree hf _
   · simp
 change M.det.totalDegree≤_
 rw[Matrix.det_apply']
 apply MvPolynomial.totalDegree_finsetSum_le
 intro σ _
 have hsign:((Equiv.Perm.sign σ:ℤ):ParameterGeometry n) =
   MvPolynomial.C ((Equiv.Perm.sign σ:ℤ):FX):=by simp
 rw[hsign]
 refine(MvPolynomial.totalDegree_mul _ _).trans ?_
 rw[MvPolynomial.totalDegree_C,zero_add]
 refine(MvPolynomial.totalDegree_finsetProd _ _).trans ?_
 calc
  _≤ ∑_:Fin (g+(g-1)),1:=Finset.sum_le_sum (fun i _=>hentry (σ i) i)
  _=taylorPower g:=by simp[taylorPower];omega
private theorem embed_abscissa(C₀:ConstantSeeds)[Fact (Irreducible C₀)]:
  extendX C₀ abscissa=insertX C₀ Polynomial.X:=by
 unfold extendX abscissa IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[insertX]
private theorem embed_constant(C₀:ConstantSeeds)[Fact (Irreducible C₀)](a:L):
  extendX C₀ (algebraMap L FX a)=insertConstant C₀ (constToSeed C₀ a):=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 unfold extendX IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[insertConstant,insertX]
theorem chartEvaluation{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  ((chartBaseMap A).comp (parameterInclusion n)).comp (coefficientsAtX n) =
   (insertX C₀).comp
    (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate)):=by
 apply Polynomial.ringHom_ext
 · have hc:((chartBaseMap A).comp (parameterInclusion n)).comp
     (MvPolynomial.map (algebraMap L FX)) =
     (insertConstant C₀).comp (MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate):=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp[chartBaseMap,parameterInclusion,embed_constant]
    · intro i
      simp[chartBaseMap,parameterInclusion]
   intro a
   simpa only[RingHom.comp_apply,coefficientsAtX,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C,Polynomial.coe_mapRingHom,Polynomial.map_C,insertConstant] using
    DFunLike.congr_fun hc a
 · simpa[coefficientsAtX,chartBaseMap,parameterInclusion] using embed_abscissa C₀
private def parameterEval{n:ℕ}(t:Fin n→ L):ParameterGeometry n →+* FX:=
 MvPolynomial.eval (algebraMap L FX ∘ t)
private theorem liftEvaluation{n:ℕ}(t:Fin n→ L):
  (parameterEval t).comp (coefficientsAtX n) =
   (algebraMap (Polynomial L) FX).comp (Polynomial.mapRingHom (MvPolynomial.eval t)):=by
 apply Polynomial.ringHom_ext
 · have hc:(parameterEval t).comp (MvPolynomial.map (algebraMap L FX)) =
     (algebraMap L FX).comp (MvPolynomial.eval t):=by
    apply MvPolynomial.ringHom_ext<;>simp[parameterEval]
   intro a
   simp only[RingHom.comp_apply,coefficientsAtX,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C,Polynomial.coe_mapRingHom,Polynomial.map_C]
   calc
    _=algebraMap L FX (MvPolynomial.eval t a):=DFunLike.congr_fun hc a
    _=_:=by rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX];rfl
 · simp[parameterEval,coefficientsAtX,abscissa]
theorem resultant_at_mark{n:ℕ}(f:FamilyEquation n)(g:ℕ)(z:K)(t:Fin n→ L):
  MvPolynomial.aeval (baseMark z t) (parameterInclusion n (chartResultant f g)) =
   parameterEval t (chartResultant f g):=by
 change MvPolynomial.eval (baseMark z t) (MvPolynomial.rename Sum.inr (chartResultant f g))=_
 rw[MvPolynomial.eval_rename]
 rfl
theorem simple_of_resultant{n:ℕ}{f:FamilyEquation n}{g:ℕ}
  (hf:FamilyDegree f g)(hg:0<g){z:K}{t:Fin n→ L}{S:(Polynomial K)}
  (hr:(specialize f t).eval (liftPoly S)=0)
  (hres:MvPolynomial.aeval (baseMark z t) (parameterInclusion n (chartResultant f g))≠0):
  (specialize f t).derivative.eval (liftPoly S)≠0:=by
 rw[resultant_at_mark] at hres
 have hmap:(equationAtX f).map (parameterEval t) =
   (specialize f t).map (algebraMap (Polynomial L) FX):=by
  rw[equationAtX,specialize,Polynomial.map_map,Polynomial.map_map,liftEvaluation]
 have hdeg:(equationAtX f).natDegree≤g:=Polynomial.natDegree_map_le.trans hf.1
 have hroot:((equationAtX f).map (parameterEval t)).eval (atX S)=0:=by
  rw[hmap,atX,Polynomial.eval_map_apply,hr,map_zero]
 have hsimple:=Polynomial.eval_derivative_map_ne_zero_of_resultant_derivative_padded_ne_zero
  (parameterEval t) (equationAtX f) hdeg hg hres _ hroot
 intro h
 apply hsimple
 rw[hmap,Polynomial.derivative_map,atX,Polynomial.eval_map_apply,h,map_zero]
end
end K1_14_2_4_1
end
namespace K1_14_2_4_1_3
noncomputable section
section
open K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped BigOperators Polynomial
def coefficientIdeal{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):Ideal (ParameterRing n):=
 RingHom.ker (MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate)
def seedDegree{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):ℕ:=
 letI:Algebra L (ConstantSeedField C₀):=(constToSeed C₀).toAlgebra
 let F:=IntermediateField.adjoin L (Set.range A.coordinate)
 Module.finrank F (ConstantSeedField C₀)
abbrev extendedIdeal{k σ:Type*} [Field k] (E:Type*) [Field E] [Algebra k E]
  (I:Ideal (MvPolynomial σ k)):Ideal (MvPolynomial σ E):=
 I.map (MvPolynomial.map (algebraMap k E))
abbrev cutQuotient{k σ:Type*} [Field k] (I:Ideal (MvPolynomial σ k))
  (f:MvPolynomial σ k):=
 MvPolynomial σ k ⧸ (I⊔Ideal.span {f})
def coefficientCut(n:ℕ):MvPolynomial (Fin n) (SliceField n):=
 (∑i:Fin n,MvPolynomial.C (sliceVariable (some i))*MvPolynomial.X i) -
  MvPolynomial.C (sliceVariable (n:=n) none)
def ordinateForm{n:ℕ}(f:FamilyEquation n):MvPolynomial (Fin n) SeedField:=
 (equationAtX f).eval₂ (MvPolynomial.map (algebraMap FX SeedField))
  (MvPolynomial.C (generic 1))
abbrev CoefficientSection{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):=
 cutQuotient (extendedIdeal (SliceField n) (coefficientIdeal A)) (coefficientCut n)
abbrev OrdinateSection{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):=
 cutQuotient (extendedIdeal SeedField (coefficientIdeal A)) (ordinateForm A.equation)
structure RegularLinearCut{k σ:Type*} [Field k] (I:Ideal (MvPolynomial σ k))
  (f:MvPolynomial σ k):Prop where
 degree:f.totalDegree≤1
 regular:IsLeftRegular (Ideal.Quotient.mk I f)
 boundary:∃N:ℕ, ∀d:ℕ,N≤d →
  ∀x∈MvPolynomial.quotientDegreeLE I (d+1),
   Ideal.Quotient.mk I f*x∈MvPolynomial.quotientDegreeLE I (d+1) →
    x∈MvPolynomial.quotientDegreeLE I d
theorem coefficient_representation{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n)(i:Fin n):
  ∃j k,(A.equation.coeff j).coeff k-MvPolynomial.X i∈coefficientIdeal A:=by
 obtain⟨j,k,hi⟩:=A.coordinates_are_coefficients i
 refine⟨j,k, ?_⟩
 have h:=congrArg (fun F:(Polynomial ((Polynomial (ConstantSeedField C₀))))=>(F.coeff j).coeff k)
  A.generic_eq
 simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom] at h
 change MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate
  ((A.equation.coeff j).coeff k-MvPolynomial.X i)=0
 rw[map_sub,MvPolynomial.eval₂Hom_X']
 exact sub_eq_zero.mpr (h.trans hi.symm)
theorem coefficient_normalization{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  ∃ℓ:Fin n→ L,
   (∑i,MvPolynomial.C (ℓ i)*MvPolynomial.X i)-1∈coefficientIdeal A:=by
 obtain⟨ℓ,hℓ⟩:=A.normalized
 refine⟨ℓ, ?_⟩
 change MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate
  ((∑i,MvPolynomial.C (ℓ i)*MvPolynomial.X i)-1)=0
 simp only[map_sub,map_sum,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
  map_one,sub_eq_zero]
 exact hℓ
end
section
open Algebra MvPolynomial K1_14 K1_14_2_4 K1_14_2_4_1
open scoped Polynomial
private theorem dim_of_field{k σ E:Type} [Field k][Finite σ][Field E][Algebra k E]
  (f:MvPolynomial σ k →ₐ[k] E)(hE:trdeg k E≤1):
  (affineHilbertPolynomial (RingHom.ker f.toRingHom)).natDegree≤1:=by
 let I:=RingHom.ker f.toRingHom
 let:I.IsPrime:=RingHom.ker_isPrime f.toRingHom
 let ι:(MvPolynomial σ k ⧸ I) →ₐ[k] E:=
  ⟨RingHom.kerLift f.toRingHom,fun r=>f.commutes r⟩
 have hi:Function.Injective ι:=RingHom.kerLift_injective f.toRingHom
 obtain⟨d,u,hu,hfin⟩:=exists_finite_inj_algHom_of_fg k (MvPolynomial σ k ⧸ I)
 have h:=(trdeg_le_of_injective (ι.comp u) (hi.comp hu)).trans hE
 rw[MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fin] at h
 rw[natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective u hfin hu,Nat.card_fin]
 exact_mod_cast h
private theorem trdeg_fraction(k B:Type)[Field k][CommRing B][IsDomain B]
  [Algebra k B]:trdeg k (FractionRing B)=trdeg k B:=by
 let:Algebra.IsAlgebraic B (FractionRing B):=
  (IsFractionRing.comap_isAlgebraic_iff (K:=FractionRing B)).mpr inferInstance
 rw[←trdeg_add_eq k B,trdeg_eq_zero (R:=B),add_zero]
private theorem trdeg_of_normalization{k B:Type} [Field k][CommRing B][IsDomain B]
  [Algebra k B]{d:ℕ}(u:MvPolynomial (Fin d) k →ₐ[k] B)
  (hu:Function.Injective u)(hfin:u.Finite):trdeg k B=d:=by
 let P:=MvPolynomial (Fin d) k
 let:Algebra P B:=u.toRingHom.toAlgebra
 let:IsScalarTower k P B:=IsScalarTower.of_algHom u
 let:FaithfulSMul P B:=(faithfulSMul_iff_algebraMap_injective P B).mpr hu
 let:Module.Finite P B:=hfin
 rw[←trdeg_add_eq k P,trdeg_eq_zero (R:=P),add_zero,
  MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fin]
private theorem seed_trdeg(C₀:ConstantSeeds) [hC:Fact (Irreducible C₀)]:
  trdeg L (ConstantSeedField C₀)≤1:=by
 let B:=ConstantSeedRing C₀
 obtain⟨d,u,hu,hfin⟩:=exists_finite_inj_algHom_of_fg L B
 have hdim:(affineHilbertPolynomial (constantIdeal C₀)).natDegree≤1:=by
  simpa using natDegree_affineHilbertPolynomial_le_of_mem (I:=constantIdeal C₀)
   hC.out.ne_zero (Ideal.mem_span_singleton_self C₀)
 rw[natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective u hfin hu,
  Nat.card_fin] at hdim
 rw[trdeg_fraction L B,trdeg_of_normalization u hu hfin]
 exact_mod_cast hdim
private theorem extend_constant(C₀:ConstantSeeds)[Fact (Irreducible C₀)](a:L):
  extendX C₀ (algebraMap L FX a)=algebraMap L (ConstantSeedX C₀) a:=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 unfold extendX IsFractionRing.map
 rw[IsLocalization.map_eq]
 rw[IsScalarTower.algebraMap_apply L (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)]
 simp only[Polynomial.coe_mapRingHom,Polynomial.algebraMap_apply,Polynomial.map_C]
 rfl
private theorem graph_dim{k F E Q σ:Type} [Field k][Field F][Field E][Field Q]
  [Finite σ][Algebra k F][Algebra k E][Algebra k Q][Algebra E Q]
  [IsScalarTower k E Q](i:F →ₐ[k] Q)(f:MvPolynomial σ F →+* Q)
  (hf:∀a,f (MvPolynomial.C a)=i a)
  (hF:trdeg k F=1)(hQ:trdeg E Q=1)(hE:trdeg k E≤1):
  (affineHilbertPolynomial (RingHom.ker f)).natDegree≤1:=by
 let:Algebra F Q:=i.toRingHom.toAlgebra
 let:IsScalarTower k F Q:=IsScalarTower.of_algHom i
 let φ:MvPolynomial σ F →ₐ[F] Q:=⟨f,hf⟩
 apply dim_of_field φ
 apply(Cardinal.add_le_add_iff_of_lt_aleph0 (γ:=1) (by simp)).mp
 calc
  trdeg F Q+1=trdeg k Q:=by rw[add_comm, ←hF,trdeg_add_eq k F]
  _=trdeg k E+1:=by rw[←trdeg_add_eq k E,hQ]
  _≤1+1:=add_le_add_left hE 1
theorem chart_dimension{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n):
  (affineHilbertPolynomial (chartBase A)).natDegree≤1 ∧
   (affineHilbertPolynomial (coefficientIdeal A)).natDegree≤1:=by
 let E:=ConstantSeedField C₀
 let Q:=ConstantSeedX C₀
 have hFX:trdeg L FX=1:=(trdeg_fraction L (Polynomial L)).trans Polynomial.trdeg_of_isDomain
 have hX:trdeg E Q=1:=(trdeg_fraction E (Polynomial E)).trans Polynomial.trdeg_of_isDomain
 let i:FX →ₐ[L] Q:=⟨extendX C₀,extend_constant C₀⟩
 let u:ParameterRing n →ₐ[L] E:=
  ⟨MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate,MvPolynomial.eval₂Hom_C _ _⟩
 exact⟨graph_dim i (chartBaseMap A) (MvPolynomial.eval₂Hom_C _ _) hFX hX (seed_trdeg C₀),
  dim_of_field u (seed_trdeg C₀)⟩
end
section
open MvPolynomial
variable{k σ:Type*} [Field k]
private theorem strict_mul{I:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}
  (h:RegularLinearCut I f):
  ∃N:ℕ, ∀d:ℕ,N≤d→ ∀x:MvPolynomial σ k ⧸ I,
   Ideal.Quotient.mk I f*x∈quotientDegreeLE I (d+1) →
    x∈quotientDegreeLE I d:=by
 obtain⟨N,hN⟩:=h.boundary
 refine⟨N, ?_⟩
 intro d hd x hfx
 have shrink:∀r,x∈quotientDegreeLE I (d+r)→x∈quotientDegreeLE I d:=by
  intro r
  induction r with
  | zero=>exact id
  | succ r ih=>
    intro hx
    apply ih
    exact hN (d+r) (by omega) x hx
     (quotientDegreeLE_mono I (by omega) hfx)
 obtain⟨r,hr⟩:=exists_mem_quotientDegreeLE I x
 exact shrink r (quotientDegreeLE_mono I (by omega) hr)
variable[Finite σ]
private theorem hilbertFunction_cut{I:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}
  (h:RegularLinearCut I f){d:ℕ}
  (hs:∀x:MvPolynomial σ k ⧸ I,
   Ideal.Quotient.mk I f*x∈quotientDegreeLE I (d+1) →
    x∈quotientDegreeLE I d):
  affineHilbertFunction (I⊔Ideal.span {f}) (d+1)+affineHilbertFunction I d =
   affineHilbertFunction I (d+1):=by
 let J:=I⊔Ideal.span {f}
 have hIJ:I≤J:=le_sup_left
 let U:=quotientDegreeLE I d
 let V:=quotientDegreeLE I (d+1)
 let W:=quotientDegreeLE J (d+1)
 let π:V →ₗ[k] W:=
  ((Ideal.Quotient.factorₐ k hIJ).toLinearMap.domRestrict V).codRestrict W (fun z=>by
   obtain⟨p,hp,hz⟩:=mem_quotientDegreeLE.mp z.property
   change Ideal.Quotient.factor hIJ z.val∈W
   rw[←hz,Ideal.Quotient.factor_mk]
   exact mk_mem_quotientDegreeLE hp)
 let μ:U →ₗ[k] V:=
  ((LinearMap.mulLeft k (Ideal.Quotient.mk I f)).domRestrict U).codRestrict V (fun x=>by
   change Ideal.Quotient.mk I f*x.val∈V
   have hm:=mul_mem_quotientDegreeLE (mk_mem_quotientDegreeLE (I:=I) h.degree) x.property
   simpa only[V,Nat.add_comm 1 d] using hm)
 have hπ:Function.Surjective π:=by
  intro z
  obtain⟨p,hp,hz⟩:=mem_quotientDegreeLE.mp z.property
  exact⟨⟨Ideal.Quotient.mk I p,mk_mem_quotientDegreeLE hp⟩,Subtype.ext hz⟩
 have hμ:Function.Injective μ:=by
  intro x y hxy
  exact Subtype.ext (h.regular (congrArg (fun z:V=>z.val) hxy))
 have hexact:LinearMap.range μ=LinearMap.ker π:=by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    rw[LinearMap.mem_ker]
    apply Subtype.ext
    change Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I f*x.val)=0
    rw[map_mul,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem.mpr
     (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)),zero_mul]
  · intro hz
    obtain⟨p,hp,hpz⟩:=mem_quotientDegreeLE.mp z.property
    have hz':=congrArg (fun w:W=>w.val) (LinearMap.mem_ker.mp hz)
    change Ideal.Quotient.factor hIJ z.val=0 at hz'
    rw[←hpz,Ideal.Quotient.factor_mk] at hz'
    have hm:p∈Ideal.span {f}⊔I:=sup_comm I (Ideal.span {f}) ▸
     (Ideal.Quotient.eq_zero_iff_mem.mp hz':p∈J)
    obtain⟨a,b,hb,he⟩:=Ideal.mem_span_singleton_sup.mp hm
    have he':Ideal.Quotient.mk I f*Ideal.Quotient.mk I a=z.val:=by
     rw[←hpz, ←he,map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero,
      mul_comm]
    have ha:Ideal.Quotient.mk I a∈U:=hs _ (he'.symm ▸ z.property)
    exact⟨⟨Ideal.Quotient.mk I a,ha⟩,Subtype.ext he'⟩
 have hrank:=π.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr hπ,finrank_top, ←hexact,
  LinearMap.finrank_range_of_inj hμ] at hrank
 exact hrank
theorem length_of_regularLinearCut{I:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}
  (hdim:(affineHilbertPolynomial I).natDegree≤1)(h:RegularLinearCut I f):
  Module.Finite k (cutQuotient I f) ∧
   (Module.finrank k (cutQuotient I f):ℚ)=(affineHilbertPolynomial I).coeff 1:=by
 let J:=I⊔Ideal.span {f}
 have hJdim:(affineHilbertPolynomial J).natDegree ≤
   (affineHilbertPolynomial I).natDegree-1:=
  (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le h.regular h.degree).1
 have hfinite:Module.Finite k (cutQuotient I f):=
  (natDegree_affineHilbertPolynomial_eq_zero_iff (I:=J)).mp (by omega)
 let:Module.Finite k (MvPolynomial σ k ⧸ J):=hfinite
 refine⟨hfinite, ?_⟩
 obtain⟨N,hN⟩:=strict_mul h
 obtain⟨N₁,hN₁⟩:=exists_eval_affineHilbertPolynomial I
 obtain⟨N₂,hN₂⟩:=exists_affineHilbertFunction_eq_finrank J
 let d:=N+N₁+N₂
 have hd:N≤d:=by dsimp[d];omega
 have hd₁:N₁≤d:=by dsimp[d];omega
 have hd₂:N₂≤d+1:=by dsimp[d];omega
 have hsum:=hilbertFunction_cut h (hN d hd)
 rw[show I⊔Ideal.span {f}=J from rfl,hN₂ _ hd₂] at hsum
 have hsumQ:(Module.finrank k (cutQuotient I f):ℚ) +
   (affineHilbertPolynomial I).eval (d:ℚ) =
   (affineHilbertPolynomial I).eval ((d+1:ℕ):ℚ):=by
  rw[hN₁ d hd₁,hN₁ (d+1) (by omega)]
  exact_mod_cast hsum
 have he (x:ℚ):(affineHilbertPolynomial I).eval x =
   (affineHilbertPolynomial I).coeff 1*x+(affineHilbertPolynomial I).coeff 0:=by
  nth_rw 1 [Polynomial.eq_X_add_C_of_natDegree_le_one hdim]
  simp
 simp only[he,Nat.cast_add,Nat.cast_one,mul_add,mul_one] at hsumQ
 linarith
end
end
end K1_14_2_4_1_3
section
set_option autoImplicit false
namespace K1_14_2_4_1_5
noncomputable section
open K1 K1_14 K1_14_2_4_1 MvPolynomial
section
open scoped TensorProduct
private theorem interpolate{F A ι:Type} [Field F][CommRing A][Algebra F A]
  [Fintype ι][DecidableEq ι](f:ι→ A →ₐ[F] F)(hf:Function.Injective f):
  ∃r:ι→ A, ∀i j,f j (r i)=if i=j then 1 else 0:=by
 classical
 have hsep (i j:ι):∃x:A,f i x=1∧(i≠j→f j x=0):=by
  by_cases h:i=j
  · exact⟨1,map_one _,fun hn=>(hn h).elim⟩
  · have hd:∃y:A,f i y≠f j y:=by
     by_contra! hn
     exact h (hf (AlgHom.ext hn))
    obtain⟨y,hy⟩:=hd
    let d:=f i y-f j y
    have hd₀:d≠0:=sub_ne_zero.mpr hy
    refine⟨algebraMap F A d⁻¹*(y-algebraMap F A (f j y)), ?_, ?_⟩
    · simpa only[map_mul,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply] using
       inv_mul_cancel₀ hd₀
    · intro _
      simp
 choose s hs using hsep
 refine⟨fun i=> ∏k∈Finset.univ.erase i,s i k, ?_⟩
 intro i j
 rw[map_prod]
 split_ifs with hij
 · subst j
   exact Finset.prod_eq_one fun k _=>(hs i k).1
 · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩)
    ((hs i j).2 hij)
private theorem independent_powers{F A ι:Type} [Field F][CommRing A][Algebra F A]
  [IsDomain A][Fintype ι][DecidableEq ι](f:ι→ A →ₐ[F] F)(r:ι→ A)
  (hr:∀i j,f j (r i)=if i=j then 1 else 0)
  (a:A)(ha:a≠0)(hf:∀i,f i a=0)(k:ℕ):
  LinearIndependent F (fun ij:Fin (k+1)×ι=>a^(ij.1:ℕ)*r ij.2):=by
 induction k with
 | zero=>
  refine Fintype.linearIndependent_iff.mpr fun c hc ⟨i,j⟩=> ?_
  have hi:i=0:=Fin.eq_zero _
  subst i
  have hh:=congrArg (f j) hc
  simpa[Fintype.sum_prod_type,hr,eq_comm] using hh
 | succ k ih=>
  refine Fintype.linearIndependent_iff.mpr fun c hc ⟨i,j⟩=> ?_
  have hsplit:
    (∑u:ι,c (0,u)•r u) +
      a*(∑ij:Fin (k+1)×ι,c (ij.1.succ,ij.2)•(a^(ij.1:ℕ)*r ij.2))=0:=by
   rw[Fintype.sum_prod_type,Fin.sum_univ_succ] at hc
   simpa only[Fintype.sum_prod_type,Fin.val_zero,Fin.val_succ,pow_zero,one_mul,
    pow_succ',Finset.mul_sum,mul_smul_comm,mul_assoc] using hc
  have hc₀ (u:ι):c (0,u)=0:=by
   have hh:=congrArg (f u) hsplit
   simpa[hf,hr,eq_comm] using hh
  have htail:(∑ij:Fin (k+1)×ι,
    c (ij.1.succ,ij.2)•(a^(ij.1:ℕ)*r ij.2))=0:=by
   have hz:=hsplit
   simp only[hc₀,zero_smul,Finset.sum_const_zero,zero_add] at hz
   exact(mul_eq_zero.mp hz).resolve_left ha
  refine Fin.cases (hc₀ j) (fun i=> ?_) i
  exact Fintype.linearIndependent_iff.mp ih (fun ij=>c (ij.1.succ,ij.2)) htail (i,j)
theorem exists_independent_mark_powers{n:ℕ}(B:Ideal (ChartBaseRing n))[B.IsPrime]
  (q:ParameterGeometry n)(hq:parameterInclusion n q∉B)
  (V:Finset K)(pt:K→Fin 2 ⊕ Fin n→FX)(hinj:Set.InjOn pt (V:Set K))
  (hpt:∀γ∈V,pt γ∈zeroLocus FX B∧aeval (pt γ) (parameterInclusion n q)=0):
  ∃r:(↥V)→Base B, ∀k,
   LinearIndependent (SlopeField n) (fun ij:Fin (k+1)×(↥V)=>
    extendBase B ((Ideal.Quotient.mk B (parameterInclusion n q))^(ij.1:ℕ)*r ij.2)):=by
 classical
 let pts:(↥V)→zeroLocus FX B:=fun i=>⟨pt i.1,(hpt i.1 i.2).1⟩
 let e:=zeroLocusPointHom B ∘ pts
 have he:Function.Injective e:=(zeroLocusPointHom_injective B).comp (fun i j h=>
  Subtype.ext (hinj i.2 j.2 (congrArg Subtype.val h)))
 obtain⟨r,hr⟩:=interpolate e he
 refine⟨r,fun k=> ?_⟩
 let a:=Ideal.Quotient.mk B (parameterInclusion n q)
 have ha:a≠0:=mt Ideal.Quotient.eq_zero_iff_mem.mp hq
 have hz (i:(↥V)):e i a=0:=(hpt i.1 i.2).2
 exact Module.Flat.linearIndependent_one_tmul (S:=SlopeField n)
  (independent_powers e r hr a ha hz k)
theorem parameterEval_map{n:ℕ}(B:Ideal (ChartBaseRing n))(q:ParameterGeometry n):
  parameterEval B (MvPolynomial.map (algebraMap FX (SlopeField n)) q) =
   extendBase B (Ideal.Quotient.mk B (parameterInclusion n q)):=by
 let f:ParameterGeometry n →+* ExtendedBase B:=
  (parameterEval B).toRingHom.comp (MvPolynomial.map (algebraMap FX (SlopeField n)))
 let g:ParameterGeometry n →+* ExtendedBase B:=
  (extendBase B).toRingHom.comp ((Ideal.Quotient.mk B).comp (parameterInclusion n))
 have h:f=g:=by
  apply MvPolynomial.ringHom_ext
  · intro x
    change parameterEval B (MvPolynomial.map (algebraMap FX (SlopeField n)) (MvPolynomial.C x)) =
     extendBase B (Ideal.Quotient.mk B (MvPolynomial.rename Sum.inr (MvPolynomial.C x)))
    rw[MvPolynomial.map_C,MvPolynomial.rename_C,parameterEval,MvPolynomial.aeval_C]
    change algebraMap (SlopeField n) (ExtendedBase B) (algebraMap FX (SlopeField n) x) =
     extendBase B (algebraMap FX (Base B) x)
    rw[AlgHom.commutes]
    rfl
  · intro i
    change parameterEval B (MvPolynomial.map (algebraMap FX (SlopeField n))
     (MvPolynomial.X i)) =
     extendBase B (Ideal.Quotient.mk B (MvPolynomial.rename Sum.inr (MvPolynomial.X i)))
    rw[MvPolynomial.map_X,MvPolynomial.rename_X,parameterEval,MvPolynomial.aeval_X]
 exact DFunLike.congr_fun h q
theorem parameterClass_mem{n d:ℕ}(B:Ideal (ChartBaseRing n))(q:ParameterGeometry n)
  (h:q.totalDegree≤d):
  extendBase B (Ideal.Quotient.mk B (parameterInclusion n q))∈parameterDegreeLE B d:=by
 refine⟨MvPolynomial.map (algebraMap FX (SlopeField n)) q, ?_,parameterEval_map B q⟩
 exact(mem_restrictTotalDegree _ _ _).2 (le_trans (by
  rw[totalDegree_eq,totalDegree_eq]
  exact Finset.sup_mono (support_map_subset _ _)) h)
theorem map_powerSpan_le{F A:Type} [Field F][CommRing A][Algebra F A]
  (a b:A){W U:Submodule F A}(h:W.map (LinearMap.mulLeft F b)≤U)(k:ℕ):
  (powerSpan a W k).map (LinearMap.mulLeft F b)≤powerSpan a U k:=by
 induction k with
 | zero=>exact h
 | succ k ih=>
  change (W⊔(powerSpan a W k).map (LinearMap.mulLeft F a)).map (LinearMap.mulLeft F b) ≤
   U⊔(powerSpan a U k).map (LinearMap.mulLeft F a)
  rw[Submodule.map_sup, ←Submodule.map_comp]
  refine sup_le (h.trans le_sup_left) ?_
  rw[show(LinearMap.mulLeft F b).comp (LinearMap.mulLeft F a) =
    (LinearMap.mulLeft F a).comp (LinearMap.mulLeft F b) by
   ext y
   exact mul_left_comm b a y,Submodule.map_comp]
  exact(Submodule.map_mono ih).trans le_sup_right
end
section
def c1:Prop:=
 ∀(n:ℕ) (B:Ideal (ChartBaseRing n)),B.IsPrime →
  (affineHilbertPolynomial B).natDegree≤1 →
  ∃D:ℕ, ∀k:ℕ,parameterDegreeLE B (D+k) ≤
   powerSpan (F:=SlopeField n) (genericLinear B) (parameterDegreeLE B D) k
def c2:Prop:=
 ∀(n H:ℕ) (B:Ideal (ChartBaseRing n)),B.IsPrime→BaseHeight B H →
  ∀W:Submodule (SlopeField n) (ExtendedBase B),Module.Finite (SlopeField n) W →
  ∃C:ℕ, ∀k:ℕ,
   Module.finrank (SlopeField n) (powerSpan (F:=SlopeField n) (genericLinear B) W k)≤C+k*H
set_option maxHeartbeats 1000000 in
theorem of_children(h₁:c1)(h₂:c2):K1_14_2_4_1.c5:=by
 classical
 intro n H B hB hH q hq V pt hinj hpt
 let:B.IsPrime:=hB
 obtain⟨D,hD⟩:=h₁ n B hB hH.dimension
 obtain⟨r,hr⟩:=exists_independent_mark_powers B q hq V pt hinj hpt
 let mulMark (j: ↥V):ExtendedBase B →ₗ[SlopeField n] ExtendedBase B:=
  LinearMap.mulLeft (SlopeField n) (extendBase B (r j))
 let pieces (j: ↥V):Submodule (SlopeField n) (ExtendedBase B):=
  (parameterDegreeLE B D).map (mulMark j)
 let W:=iSup pieces
 have piece_finite (j: ↥V):Module.Finite (SlopeField n) (pieces j):=by
  dsimp only[pieces]
  infer_instance
 let:∀j,Module.Finite (SlopeField n) (pieces j):=piece_finite
 let:Module.Finite (SlopeField n) W:=Submodule.finite_iSup pieces
 obtain⟨C,hC⟩:=h₂ n H B hB hH W inferInstance
 have hcount (k:ℕ):(k+1)*V.card≤C+(k*q.totalDegree)*H:=by
  let S:=powerSpan (F:=SlopeField n) (genericLinear B) W (k*q.totalDegree)
  let v (ij:Fin (k+1)×(↥V)):=
   extendBase B ((Ideal.Quotient.mk B (parameterInclusion n q))^(ij.1:ℕ)*r ij.2)
  have hmem (ij:Fin (k+1)×(↥V)):v ij∈S:=by
   obtain⟨i,j⟩:=ij
   have hdeg:(q^(i:ℕ)).totalDegree≤D+k*q.totalDegree:=
    ((totalDegree_pow q (i:ℕ)).trans
     (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt))).trans (Nat.le_add_left _ _)
   have hp:=hD (k*q.totalDegree) (parameterClass_mem B _ hdeg)
   have hj:pieces j≤W:=le_iSup pieces j
   have hm:(powerSpan (F:=SlopeField n) (genericLinear B) (parameterDegreeLE B D)
     (k*q.totalDegree)).map (mulMark j)≤S:=
    map_powerSpan_le (F:=SlopeField n) (A:=ExtendedBase B) (genericLinear B)
     (extendBase B (r j)) (W:=parameterDegreeLE B D) (U:=W) hj (k*q.totalDegree)
   apply hm
   refine Submodule.mem_map.mpr ⟨_,hp, ?_⟩
   simp only[mulMark,v,LinearMap.mulLeft_apply,map_mul,map_pow]
   exact mul_comm _ _
  let w:Fin (k+1)×(↥V)→ S:=fun ij=>⟨v ij,hmem ij⟩
  have hw:LinearIndependent (SlopeField n) w:=
   LinearIndependent.of_comp S.subtype (hr k)
  have h:=hw.fintype_card_le_finrank
  exact(by simpa[S,Fintype.card_prod] using h.trans (hC (k*q.totalDegree)))
 by_contra! hn
 have hbad:=Nat.mul_le_mul_left (C+1) (Nat.succ_le_of_lt hn)
 have ht:=hbad.trans (hcount C)
 rw[Nat.mul_succ,Nat.mul_assoc,Nat.succ_mul C (q.totalDegree*H)] at ht
 omega
end
end
end K1_14_2_4_1_5
section
namespace K1_14_2_4_1_5_2
open scoped Polynomial
noncomputable abbrev polynomialAction{F A:Type} [Field F][CommRing A][Algebra F A]
  (a:A):Algebra (Polynomial F) A:=(Polynomial.aeval (R:=F) a).toRingHom.toAlgebra
end K1_14_2_4_1_5_2
end
section
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
namespace K1_14_2_4_1_5_2
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_5
open scoped Polynomial TensorProduct
private def slopeInclusion(n:ℕ):ParameterGeometry n →+* SourceRing n:=
 (MvPolynomial.rename some).toRingHom
private def slopeToSlice(n:ℕ):SlopeField n →+* SliceField n:=
 IsFractionRing.lift (K:=SlopeField n) (g:=(algebraMap (SourceRing n) (SliceField n)).comp (slopeInclusion n))
  ((IsFractionRing.injective (SourceRing n) (SliceField n)).comp (MvPolynomial.rename_injective _ (Option.some_injective (Fin n))))
def offsetEval(n:ℕ):(Polynomial (SlopeField n)) →+* SliceField n:=
 Polynomial.eval₂RingHom (slopeToSlice n) (sliceVariable (n:=n) none)
abbrev offsetAlgebra(n:ℕ):Algebra (Polynomial (SlopeField n)) (SliceField n):=
 (offsetEval n).toAlgebra
attribute [local instance] offsetAlgebra
local instance (priority:=2000) offsetModule (n:ℕ):
  Module (Polynomial (SlopeField n)) (SliceField n):=
 @Algebra.toModule _ _ _ _ (offsetAlgebra n)
private def sourceToPolynomial(n:ℕ):SourceRing n →+* (Polynomial (SlopeField n)):=
 (Polynomial.mapRingHom (algebraMap (ParameterGeometry n) (SlopeField n))).comp
  (MvPolynomial.optionEquivLeft FX (Fin n)).toRingEquiv.toRingHom
private theorem sourceToPolynomial_injective(n:ℕ):
  Function.Injective (sourceToPolynomial n):=
 (Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp
  (MvPolynomial.optionEquivLeft FX (Fin n)).injective
private theorem offset_source(n:ℕ):
  (offsetEval n).comp (sourceToPolynomial n)=algebraMap (SourceRing n) (SliceField n):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[sourceToPolynomial,offsetEval,slopeToSlice,slopeInclusion,
    RingHom.comp_apply,IsFractionRing.lift_algebraMap]
 · intro i
   cases i<;>simp[sourceToPolynomial,offsetEval,slopeToSlice,slopeInclusion,
    RingHom.comp_apply,IsFractionRing.lift_algebraMap,sliceVariable]
private def sliceToFraction(n:ℕ):SliceField n →+* FractionRing (Polynomial (SlopeField n)):=
 IsFractionRing.lift (K:=SliceField n)
  (g:=(algebraMap (Polynomial (SlopeField n)) (FractionRing (Polynomial (SlopeField n)))).comp
   (sourceToPolynomial n))
  ((IsFractionRing.injective (Polynomial (SlopeField n)) (FractionRing (Polynomial (SlopeField n)))).comp
   (sourceToPolynomial_injective n))
private theorem offset_injective(n:ℕ):Function.Injective (offsetEval n):=by
 let m:=algebraMap (Polynomial (SlopeField n)) (FractionRing (Polynomial (SlopeField n)))
 have he:(sliceToFraction n).comp (offsetEval n)=m:=by
  apply Polynomial.ringHom_ext
  · have hc:(sliceToFraction n).comp (slopeToSlice n)=m.comp Polynomial.C:=by
     apply IsFractionRing.ringHom_ext (A:=ParameterGeometry n)
     intro c
     simp only[RingHom.comp_apply,slopeToSlice,IsFractionRing.lift_algebraMap,
      sliceToFraction]
     change m (sourceToPolynomial n (MvPolynomial.rename some c)) =
      m (Polynomial.C (algebraMap (ParameterGeometry n) (SlopeField n) c))
     have h:(MvPolynomial.optionEquivLeft FX (Fin n)) (MvPolynomial.rename some c) =
       Polynomial.C c:=by
      have hcomp:(MvPolynomial.optionEquivLeft FX (Fin n)).toAlgHom.comp
        (MvPolynomial.rename some)=Polynomial.CAlgHom (R:=FX):=by
       apply MvPolynomial.algHom_ext
       intro i
       simp
      exact DFunLike.congr_fun hcomp c
     change m (Polynomial.map (algebraMap (ParameterGeometry n) (SlopeField n))
      (MvPolynomial.optionEquivLeft FX (Fin n) (MvPolynomial.rename some c)))=_
     rw[h,Polynomial.map_C]
    intro c
    simpa[offsetEval,RingHom.comp_apply] using DFunLike.congr_fun hc c
  · simp only[RingHom.comp_apply,offsetEval,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
     sliceVariable,sliceToFraction,IsFractionRing.lift_algebraMap]
    change m (Polynomial.map (algebraMap (ParameterGeometry n) (SlopeField n))
     (MvPolynomial.optionEquivLeft FX (Fin n) (MvPolynomial.X none)))=m Polynomial.X
    rw[MvPolynomial.optionEquivLeft_X_none,Polynomial.map_X]
 intro x y h
 have h':=congrArg (sliceToFraction n) h
 change ((sliceToFraction n).comp (offsetEval n)) x =
  ((sliceToFraction n).comp (offsetEval n)) y at h'
 rw[he] at h'
 exact IsFractionRing.injective (Polynomial (SlopeField n)) (FractionRing (Polynomial (SlopeField n))) h'
private theorem fractionField_of_fractions{R E:Type} [CommRing R][Field E]
  (f:R →+* E)(hf:Function.Injective f)
  (h:∀z:E, ∃x y:R,z=f x/f y):
  @IsFractionRing R _ E _ f.toAlgebra:=by
 let:Algebra R E:=f.toAlgebra
 let:FaithfulSMul R E:=(faithfulSMul_iff_algebraMap_injective R E).mpr hf
 exact IsFractionRing.of_field R E h
theorem offset_isFractionRing(n:ℕ):
  @IsFractionRing (Polynomial (SlopeField n)) _ (SliceField n) _ (offsetAlgebra n):=by
 apply fractionField_of_fractions (offsetEval n) (offset_injective n)
 intro x
 obtain⟨r,s,_,rfl⟩:=IsFractionRing.div_surjective (SourceRing n) x
 use sourceToPolynomial n r,sourceToPolynomial n s
 change _=((offsetEval n).comp (sourceToPolynomial n)) r /
  ((offsetEval n).comp (sourceToPolynomial n)) s
 rw[offset_source]
theorem offsetEval_X(n:ℕ):offsetEval n Polynomial.X=sliceVariable (n:=n) none:=
 Polynomial.eval₂_X _ _
private theorem slopeToSlice_some{n:ℕ}(i:Fin n):
  slopeToSlice n (algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.X i)) =
   sliceVariable (some i):=by
 simp[slopeToSlice,slopeInclusion,IsFractionRing.lift_algebraMap,sliceVariable]
private theorem slopeToSlice_commutes(n:ℕ)(x:FX):
  slopeToSlice n (algebraMap FX (SlopeField n) x)=algebraMap FX (SliceField n) x:=by
 change slopeToSlice n (algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.C x)) =
  algebraMap (SourceRing n) (SliceField n) (MvPolynomial.C x)
 simp[slopeToSlice,slopeInclusion,IsFractionRing.lift_algebraMap]
local instance {n:ℕ} (B:Ideal (ChartBaseRing n)):
  Algebra (Polynomial (SlopeField n)) (ExtendedBase B):=
 polynomialAction (genericLinear B)
local instance (priority:=2000) graphModule {n:ℕ} (B:Ideal (ChartBaseRing n)):
  Module (Polynomial (SlopeField n)) (ExtendedBase B):=
 @Algebra.toModule _ _ _ _
  (show Algebra (Polynomial (SlopeField n)) (ExtendedBase B) from polynomialAction (genericLinear B))
abbrev LocalizedBase{n:ℕ} (B:Ideal (ChartBaseRing n)):=
 SliceField n ⊗[(Polynomial (SlopeField n))] ExtendedBase B
private abbrev coordInto{n:ℕ}(B:Ideal (ChartBaseRing n)):
  Base B →+* LocalizedBase B:=
 (Algebra.TensorProduct.includeRight (A:=SliceField n)).toRingHom.comp
  (extendBase B).toRingHom
private theorem scalarInto{n:ℕ}(B:Ideal (ChartBaseRing n))(c:SlopeField n):
  (1:SliceField n) ⊗ₜ[(Polynomial (SlopeField n))] algebraMap (SlopeField n) (ExtendedBase B) c =
   algebraMap (SliceField n) (LocalizedBase B) (slopeToSlice n c):=by
 have h:=Algebra.TensorProduct.tmul_one_eq_one_tmul
  (A:=SliceField n) (B:=ExtendedBase B) (Polynomial.C c)
 change offsetEval n (Polynomial.C c) ⊗ₜ[(Polynomial (SlopeField n))] (1:ExtendedBase B) =
  1 ⊗ₜ[(Polynomial (SlopeField n))] Polynomial.aeval (genericLinear B) (Polynomial.C c) at h
 rw[offsetEval,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.aeval_C] at h
 exact h.symm
private abbrev sectionIdeal{n:ℕ}(B:Ideal (ChartBaseRing n)):
  Ideal (MvPolynomial (Fin 2 ⊕ Fin n) (SliceField n)):=
 B.map (MvPolynomial.map (algebraMap FX (SliceField n)))⊔Ideal.span {baseCut n}
private def sectionEval{n:ℕ}(B:Ideal (ChartBaseRing n)):
  MvPolynomial (Fin 2 ⊕ Fin n) (SliceField n) →ₐ[SliceField n] LocalizedBase B:=
 MvPolynomial.aeval (fun i=>coordInto B (Ideal.Quotient.mk B (MvPolynomial.X i)))
private theorem sectionEval_map{n:ℕ}(B:Ideal (ChartBaseRing n)):
  (sectionEval B).toRingHom.comp (MvPolynomial.map (algebraMap FX (SliceField n))) =
   (coordInto B).comp (Ideal.Quotient.mk B):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   change sectionEval B (MvPolynomial.map (algebraMap FX (SliceField n)) (MvPolynomial.C c)) =
    coordInto B (Ideal.Quotient.mk B (MvPolynomial.C c))
   have hc:Ideal.Quotient.mk B (MvPolynomial.C c)=algebraMap FX (Base B) c:=rfl
   rw[MvPolynomial.map_C,hc]
   change sectionEval B (MvPolynomial.C (algebraMap FX (SliceField n) c)) =
    (1:SliceField n) ⊗ₜ[(Polynomial (SlopeField n))] extendBase B (algebraMap FX (Base B) c)
   have hscalar:extendBase B (algebraMap FX (Base B) c) =
     algebraMap (SlopeField n) (ExtendedBase B) (algebraMap FX (SlopeField n) c):=by
    exact(Algebra.TensorProduct.tmul_one_eq_one_tmul
     (A:=SlopeField n) (B:=Base B) c).symm
   rw[sectionEval,MvPolynomial.aeval_C,hscalar,scalarInto,slopeToSlice_commutes]
 · intro i
   change sectionEval B (MvPolynomial.map (algebraMap FX (SliceField n)) (MvPolynomial.X i)) =
    coordInto B (Ideal.Quotient.mk B (MvPolynomial.X i))
   rw[MvPolynomial.map_X]
   exact MvPolynomial.aeval_X _ _
private theorem sectionEval_cut{n:ℕ}(B:Ideal (ChartBaseRing n)):
  sectionEval B (baseCut n)=0:=by
 let incl:ExtendedBase B →ₐ[(Polynomial (SlopeField n))] LocalizedBase B:=
  Algebra.TensorProduct.includeRight
 have h₀:incl (genericLinear B) =
   algebraMap (SliceField n) (LocalizedBase B) (sliceVariable (n:=n) none):=by
  have h:=Algebra.TensorProduct.tmul_one_eq_one_tmul
   (A:=SliceField n) (B:=ExtendedBase B) (Polynomial.X:(Polynomial (SlopeField n)))
  change (offsetEval n Polynomial.X) ⊗ₜ[(Polynomial (SlopeField n))] (1:ExtendedBase B) =
   1 ⊗ₜ[(Polynomial (SlopeField n))] Polynomial.aeval (genericLinear B) Polynomial.X at h
  rw[offsetEval_X,Polynomial.aeval_X] at h
  exact h.symm
 have hi (i:Fin n):
   incl (algebraMap (SlopeField n) (ExtendedBase B)
    (algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.X i))) =
   algebraMap (SliceField n) (LocalizedBase B) (sliceVariable (some i)):=by
  rw[←slopeToSlice_some i]
  exact scalarInto B _
 simp only[baseCut,sectionEval,map_sub,map_sum,map_mul,
  MvPolynomial.aeval_C,MvPolynomial.aeval_X]
 apply sub_eq_zero.mpr
 rw[←h₀]
 change _=incl (∑i:Fin n,
  (algebraMap (ParameterGeometry n) (SlopeField n) (MvPolynomial.X i)) •
   extendBase B (Ideal.Quotient.mk B (MvPolynomial.X (Sum.inr i))))
 rw[map_sum]
 simp only[Algebra.smul_def,map_mul,hi]
 rfl
def sectionToLocalized{n:ℕ}(B:Ideal (ChartBaseRing n)):
  BaseSection B →ₐ[SliceField n] LocalizedBase B:=
 Ideal.Quotient.liftₐ (sectionIdeal B) (sectionEval B) <| by
  change sectionIdeal B≤RingHom.ker (sectionEval B).toRingHom
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro p hp
    change ((sectionEval B).toRingHom.comp (MvPolynomial.map
     (algebraMap FX (SliceField n)))) p=0
    rw[sectionEval_map]
    simp[Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  · intro p hp
    obtain rfl:=Set.mem_singleton_iff.mp hp
    exact sectionEval_cut B
theorem sectionToLocalized_surjective{n:ℕ}(B:Ideal (ChartBaseRing n)):
  Function.Surjective (sectionToLocalized B):=by
 let f:=sectionToLocalized B
 let incl:ExtendedBase B →ₐ[(Polynomial (SlopeField n))] LocalizedBase B:=
  Algebra.TensorProduct.includeRight
 have hcoord (b:Base B):coordInto B b∈f.range:=by
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective b
  refine⟨Ideal.Quotient.mk (sectionIdeal B)
   (MvPolynomial.map (algebraMap FX (SliceField n)) p), ?_⟩
  exact DFunLike.congr_fun (sectionEval_map B) p
 have hincl (x:ExtendedBase B):incl x∈f.range:=by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy=>rw[map_add];exact f.range.add_mem hx hy
  | tmul c b=>
   have h:(c ⊗ₜ[FX] b:ExtendedBase B) =
     algebraMap (SlopeField n) (ExtendedBase B) c*extendBase B b:=by
    change _=(c ⊗ₜ[FX] (1:Base B))*(1 ⊗ₜ[FX] b)
    simp only[Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
   rw[h,map_mul]
   apply f.range.mul_mem _ (hcoord b)
   rw[show incl (algebraMap (SlopeField n) (ExtendedBase B) c)=_ from scalarInto B c]
   exact f.range.algebraMap_mem _
 intro z
 change z∈f.range
 induction z using TensorProduct.inductionOn with
 | add x y hx hy=>exact f.range.add_mem hx hy
 | tmul s x=>
  have h:(s ⊗ₜ[(Polynomial (SlopeField n))] x:LocalizedBase B) =
    algebraMap (SliceField n) (LocalizedBase B) s*incl x:=by
   change _=(s ⊗ₜ[(Polynomial (SlopeField n))] (1:ExtendedBase B)) *
    (1 ⊗ₜ[(Polynomial (SlopeField n))] x)
   simp only[Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw[h]
  exact f.range.mul_mem (f.range.algebraMap_mem _) (hincl x)
end
end K1_14_2_4_1_5_2
end
section
namespace K1_14_6_1
noncomputable section
open K1 K1_14
open scoped Polynomial
private abbrev Dual:=TrivSqZeroExt FX FX
private abbrev incl:=algebraMap (Polynomial L) FX
private def polyJet:(Polynomial L) →+* Dual where
 toFun g:=(incl g,incl g.derivative)
 map_zero':=by apply TrivSqZeroExt.ext<;>simp
 map_one':=by apply TrivSqZeroExt.ext<;>simp
 map_add' g h:=by
  apply TrivSqZeroExt.ext
  · change incl (g+h)=incl g+incl h
    exact map_add _ _ _
  · change incl ((g+h).derivative)=incl g.derivative+incl h.derivative
    rw[map_add,map_add]
 map_mul' g h:=by
  apply TrivSqZeroExt.ext
  · change incl (g*h)=incl g*incl h
    exact map_mul _ _ _
  · change incl ((g*h).derivative) =
     incl g*incl h.derivative+incl g.derivative*incl h
    rw[Polynomial.derivative_mul,map_add,map_mul,map_mul,add_comm]
private theorem polyJet_fst(g:(Polynomial L)):(polyJet g).fst=incl g:=rfl
def rationalJet:FX →+* Dual:=
 IsLocalization.lift (M:=nonZeroDivisors (Polynomial L)) (g:=polyJet)
  (fun g=>TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
   (isUnit_iff_ne_zero.mpr (by
    rw[polyJet_fst]
    simpa only[map_zero] using (IsFractionRing.injective (Polynomial L) FX).ne (mem_nonZeroDivisors_iff_ne_zero.mp g.2))))
theorem rationalJet_incl(g:(Polynomial L)):rationalJet (incl g)=polyJet g:=by
 exact IsLocalization.lift_eq _ _
private theorem rationalJet_fst(a:FX):(rationalJet a).fst=a:=by
 have h:(TrivSqZeroExt.fstHom FX FX FX).toRingHom.comp rationalJet=RingHom.id FX:=by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial L))
  apply RingHom.ext
  intro g
  exact congrArg TrivSqZeroExt.fst (rationalJet_incl g)
 exact RingHom.congr_fun h a
def Dx:FX →+ FX:=
 (TrivSqZeroExt.sndHom (R:=FX) (M:=FX)).toAddMonoidHom.comp rationalJet.toAddMonoidHom
theorem Dx_mul(a b:FX):Dx (a*b)=a*Dx b+Dx a*b:=by
 change (rationalJet (a*b)).snd=_
 rw[map_mul]
 change (rationalJet a).fst*Dx b+Dx a*(rationalJet b).fst=_
 rw[rationalJet_fst,rationalJet_fst]
theorem Dx_atX(g:(Polynomial K)):Dx (atX g)=atX g.derivative:=by
 change (rationalJet (incl (liftPoly g))).snd=_
 rw[rationalJet_incl]
 change incl (liftPoly g).derivative=incl (liftPoly g.derivative)
 rw[liftPoly,Polynomial.derivative_map,liftPoly]
theorem Dx_pow(a:FX)(n:ℕ):Dx (a^n)=(n:FX)*a^(n-1)*Dx a:=by
 cases n with
 | zero=>
  change (rationalJet (a^0)).snd=_
  simp
 | succ n=>
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[pow_succ a (n+1),Dx_mul,ih]
   push_cast
   simp only[pow_succ a n]
   ring
open MvPolynomial
end
end K1_14_6_1
end
section
namespace K1_14_2_4_1_5_2
noncomputable section
open K1_14_2_4_1_5
open scoped Polynomial TensorProduct
variable{F A:Type} [Field F][CommRing A][Algebra F A]
private def boundedProducts{ι:Type}(a:A)(w:ι→ A)(d:ℕ):
  Submodule F A:=
 Submodule.span F (Set.range fun ij:Fin d×ι=>a^(ij.1:ℕ)*w ij.2)
private instance {ι:Type} [Finite ι](a:A)(w:ι→ A)(d:ℕ):
  Module.Finite F (boundedProducts (F:=F) a w d):=
 Module.Finite.span_of_finite F (Set.finite_range _)
private theorem eval_mem_bounded{ι:Type}(a:A)(w:ι→ A)
  {d:ℕ}(i:ι)(p:(Polynomial F))(hp:p.degree<d):
  Polynomial.aeval a p*w i∈boundedProducts (F:=F) a w d:=by
 let L:Polynomial.degreeLT F d →ₗ[F] A:=
  (LinearMap.mulRight F (w i)).comp
   ((Polynomial.aeval a).toLinearMap.comp (Polynomial.degreeLT F d).subtype)
 let x:Polynomial.degreeLT F d:=⟨p,Polynomial.mem_degreeLT.mpr hp⟩
 change L x∈boundedProducts (F:=F) a w d
 rw[←(Polynomial.degreeLT.basis F d).sum_repr x,map_sum]
 apply Submodule.sum_mem
 intro j _
 rw[map_smul]
 apply Submodule.smul_mem
 apply Submodule.subset_span
 refine⟨⟨j,i⟩, ?_⟩
 simp[L]
private theorem powerSpan_le_bounded{ι:Type}(a:A)(w:ι→ A)
  (W:Submodule F A)(hW:W=Submodule.span F (Set.range w))(k:ℕ):
  powerSpan a W k≤boundedProducts a w (k+1):=by
 have hbase (d:ℕ) (hd:0<d):W≤boundedProducts a w d:=by
  rw[hW]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  exact⟨⟨⟨0,hd⟩,i⟩,by simp⟩
 induction k with
 | zero=>exact hbase 1 (by decide)
 | succ k ih=>
  change W⊔(powerSpan a W k).map (LinearMap.mulLeft F a)≤boundedProducts a w (k+1+1)
  refine sup_le (hbase _ (by omega)) ((Submodule.map_mono ih).trans ?_)
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j,i⟩,rfl⟩
  change a*(a^(j:ℕ)*w i)∈boundedProducts (F:=F) a w (k+1+1)
  rw[←mul_assoc, ←pow_succ']
  apply Submodule.subset_span
  exact⟨⟨j.succ,i⟩,rfl⟩
private theorem growth_of_relations(a:A)(W:Submodule F A)
  {m r:ℕ}(w:Fin m→ A)(v:Fin r→ A)
  (hW:W=Submodule.span F (Set.range w))
  (b:(Polynomial F))(hb:b≠0)(q:Fin m→Fin r→(Polynomial F))
  (hrel:∀i,Polynomial.aeval a b*w i= ∑j,Polynomial.aeval a (q i j)*v j):
  ∃C:ℕ, ∀k:ℕ,Module.finrank F (powerSpan a W k)≤C+k*r:=by
 classical
 let D:=Finset.univ.sup (fun ij:Fin m×Fin r=>(q ij.1 ij.2).natDegree)
 have hD (i:Fin m) (j:Fin r):(q i j).natDegree≤D:=
  Finset.le_sup (s:=Finset.univ) (f:=fun ij:Fin m×Fin r=>(q ij.1 ij.2).natDegree)
   (Finset.mem_univ (i,j))
 refine⟨(b.natDegree+1)*m+(D+1)*r,fun k=> ?_⟩
 let U:=boundedProducts (F:=F) a w (b.natDegree+1)
 let V:=boundedProducts (F:=F) a v (k+D+1)
 have hUV:boundedProducts a w (k+1)≤U⊔V:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨l,i⟩,rfl⟩
  let p:(Polynomial F):=Polynomial.X^(l:ℕ)
  have hrem:(p%b).degree<b.natDegree+1:=
   (Polynomial.degree_mod_lt p hb).trans (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
  have hl:(p/b).natDegree≤k:=Polynomial.natDegree_le_of_degree_le
   ((Polynomial.degree_div_le p b).trans
    (Polynomial.degree_X_pow_le _ |>.trans (by exact_mod_cast Nat.le_of_lt_succ l.isLt)))
  have hquot (j:Fin r):(p/b*q i j).degree<k+D+1:=by
   have h:=(Polynomial.natDegree_mul_le (p:=p/b) (q:=q i j)).trans
    (Nat.add_le_add hl (hD i j))
   exact(Polynomial.degree_le_of_natDegree_le h).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  have hsplit:a^(l:ℕ)*w i =
    (∑j,Polynomial.aeval a (p/b*q i j)*v j) +
     Polynomial.aeval a (p%b)*w i:=by
   have h:=congrArg (fun x:(Polynomial F)=>Polynomial.aeval a x*w i)
    (EuclideanDomain.div_add_mod p b).symm
   change Polynomial.aeval a p*w i=_ at h
   rw[Polynomial.aeval_X_pow] at h
   simp only[map_add,map_mul,add_mul] at h ⊢
   rw[h,mul_comm (Polynomial.aeval a b) (Polynomial.aeval a (p/b)),
    mul_assoc,hrel i,Finset.mul_sum]
   simp only[mul_assoc]
  change a^(l:ℕ)*w i∈U⊔V
  rw[hsplit]
  exact(U⊔V).add_mem
   ((show V≤U⊔V from le_sup_right) (V.sum_mem fun j _=>eval_mem_bounded a v j _ (hquot j)))
   ((show U≤U⊔V from le_sup_left) (eval_mem_bounded a w i _ hrem))
 have bound (d e:ℕ) (u:Fin e→ A):
   Module.finrank F (boundedProducts (F:=F) a u d)≤d*e:=by
  let gen:Fin d×Fin e→ A:=fun ij=>a^(ij.1:ℕ)*u ij.2
  change (Set.range gen).finrank F≤d*e
  have hc:Fintype.card (Fin d×Fin e)=d*e:=by simp[Fintype.card_prod]
  exact hc ▸ finrank_range_le_card (R:=F) gen
 have h:=(Submodule.finrank_mono ((powerSpan_le_bounded a w W hW k).trans hUV)).trans
  ((Submodule.finrank_add_le_finrank_add_finrank U V).trans (Nat.add_le_add (bound _ _ w) (bound _ _ v)))
 simpa only[Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
theorem growth_of_localized(a:A)(W:Submodule F A)[Module.Finite F W]
  (E:Type)[Field E][Algebra (Polynomial F) E][IsFractionRing (Polynomial F) E]
  (hfinite:letI:Algebra (Polynomial F) A:=polynomialAction a;Module.Finite E (E ⊗[(Polynomial F)] A)):
  letI:Algebra (Polynomial F) A:=polynomialAction a
  ∃C:ℕ, ∀k:ℕ,Module.finrank F (powerSpan a W k) ≤
   C+k*Module.finrank E (E ⊗[(Polynomial F)] A):=by
 classical
 let:Algebra (Polynomial F) A:=polynomialAction a
 let:Module.Finite E (E ⊗[(Polynomial F)] A):=hfinite
 let R:=(Polynomial F)
 let S:=nonZeroDivisors R
 let T:=E ⊗[R] A
 let f:A →ₗ[R] T:=TensorProduct.mk R E A 1
 let:IsLocalizedModule S f:=IsLocalization.tensorProduct_isLocalizedModule S E
 let bW:=Module.finBasis F W
 let w:=W.subtype ∘ bW
 have hW:W=Submodule.span F (Set.range w):=by
  rw[show Set.range w=W.subtype '' Set.range bW from Set.range_comp _ _,
   ←Submodule.map_span,bW.span_eq,Submodule.map_subtype_top]
 let bT:=Module.finBasis E T
 obtain⟨s,hs⟩:=IsLocalizedModule.exist_integer_multiples_of_finite S f bT
 choose v hv using hs
 let c (ij:Fin (Module.finrank F W)×Fin (Module.finrank E T)):=
  bT.repr (f (w ij.1)) ij.2
 obtain⟨d,hd⟩:=IsLocalization.exist_integer_multiples_of_finite S c
 choose g hg using hd
 have hlift (i:Fin (Module.finrank F W)):
   f ((s.val*d.val)•w i)=f (∑j,g (i,j)•v j):=by
  calc
   _=s.val•(d.val•f (w i)):=by rw[map_smul,mul_smul]
   _=s.val•(d.val • ∑j,c (i,j)•bT j):=by rw[←bT.sum_repr (f (w i))]
   _= ∑j,g (i,j)•f (v j):=by
    rw[Finset.smul_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw[←smul_assoc d.val (c (i,j)) (bT j), ←hg (i,j),algebraMap_smul E,
     smul_comm s.val (g (i,j)), ←hv j]
   _=_:=by simp
 choose t ht using fun i=>IsLocalizedModule.exists_of_eq (S:=S) (f:=f) (hlift i)
 let e:= ∏i,t i
 let b:=e.val*(s.val*d.val)
 have hb:b≠0:=mem_nonZeroDivisors_iff_ne_zero.mp
  (show b∈S from mul_mem e.property (mul_mem s.property d.property))
 refine growth_of_relations a W w v hW b hb (fun i j=>e.val*g (i,j)) ?_
 intro i
 change b•w i= ∑j,(e.val*g (i,j))•v j
 have he (x:A):e.val•x=(∏j∈Finset.univ.erase i,t j).val•(t i).val•x:=by
  rw[←mul_smul]
  congr 1
  exact congrArg Subtype.val (Finset.prod_erase_mul Finset.univ t (Finset.mem_univ i)).symm
 rw[show b=e.val*(s.val*d.val) from rfl,mul_smul]
 simp only[mul_smul, ←Finset.smul_sum]
 rw[he,he]
 exact congrArg _ (by simpa only[Submonoid.smul_def,mul_smul] using ht i)
end
end K1_14_2_4_1_5_2
end
section
namespace K1_14_6_1
noncomputable section
open K1 K1_14 MvPolynomial
open scoped Polynomial BigOperators
local notation "Y" => MvPolynomial.X (R := FX) (none : Option (Fin 2))
local notation "Pdy" => pderiv (R := FX) (none : Option (Fin 2))
abbrev derivativeAt(S:(Polynomial K)) (n:ℕ):FX:=
 atX (((Polynomial.derivative (R:=K))^[n]) S)
end
end K1_14_6_1
end
namespace K1_14_2_4_2
noncomputable section
section
open K1 K1_14 K1_14_2_4 K1_14_6_1 MvPolynomial
open scoped Polynomial
variable{n:ℕ}
abbrev markEval(t:Fin n→ L) (S:(Polynomial K)):SourceRing n →+* FX:=
 MvPolynomial.eval (markedPoint t S)
abbrev ordinate:SourceRing n:=MvPolynomial.X none
abbrev separant(P:SourceRing n):SourceRing n:=pderiv none P
private theorem Dx_constant(a:L):Dx (algebraMap L FX a)=0:=by
 let:CharP FX p:=charP_of_injective_ringHom seedEmbedding.injective p
 obtain⟨b,rfl⟩:=IsAlgClosed.exists_pow_nat_eq a (n:=p) (by decide)
 rw[map_pow,Dx_pow,CharP.cast_eq_zero FX p,zero_mul,zero_mul]
def partialX:SourceRing n →+ SourceRing n:=
 AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
  ((Finsupp.mapRange.addMonoidHom Dx).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)
theorem coeff_partialX(P:SourceRing n)(m:Option (Fin n) →₀ ℕ):
  (partialX P).coeff m=Dx (P.coeff m):=rfl
private theorem partialX_C(a:FX):partialX (C a:SourceRing n)=C (Dx a):=by
 classical
 ext m
 by_cases h:(0:Option (Fin n) →₀ ℕ)=m<;>simp[coeff_partialX,coeff_C,h]
private theorem partialX_mul_X(Q:SourceRing n)(i:Option (Fin n)):
  partialX (Q*MvPolynomial.X i)=partialX Q*MvPolynomial.X i:=by
 classical
 ext m
 simp only[coeff_partialX,coeff_mul_X']
 split<;>simp
private theorem Dx_eval(t:Fin n→ L)(S:(Polynomial K))(P:SourceRing n):
  Dx (markEval t S P)=markEval t S (partialX P) +
   atX S.derivative*markEval t S (separant P):=by
 classical
 let ev:=markEval t S
 change Dx (ev P)=ev (partialX P)+atX S.derivative*ev (pderiv none P)
 induction P using MvPolynomial.induction_on with
 | C a=>simp[ev,partialX_C]
 | add P Q hP hQ=>
  simp only[map_add,hP,hQ,mul_add]
  ring
 | mul_X P i hP=>
  have hi:Dx (markedPoint t S i) =
    atX S.derivative*ev (pderiv none (MvPolynomial.X i)):=by
   cases i with
   | none=>simp[markedPoint,ev,Dx_atX]
   | some j=>simp[markedPoint,ev,pderiv_X,Dx_constant]
  simp only[map_mul,Dx_mul,hP,partialX_mul_X,pderiv_mul,map_add]
  rw[show ev (MvPolynomial.X i)=markedPoint t S i by simp[ev],hi]
  ring
def tangent(f P:SourceRing n):SourceRing n:=
 separant f*partialX P-partialX f*separant P
def cleared(f:SourceRing n):ℕ→ SourceRing n
 | 0=> -partialX f
 | i+1=>separant f*tangent f (cleared f i) -
   C ((2*i+1:ℕ):FX)*tangent f (separant f)*cleared f i
private theorem eval_tangent(f P:SourceRing n)(t:Fin n→ L)(S:(Polynomial K))
  (hf:markEval t S f=0):
  markEval t S (tangent f P)=markEval t S (separant f)*Dx (markEval t S P):=by
 have h:=Dx_eval t S f
 rw[hf,map_zero] at h
 rw[Dx_eval,tangent,map_sub,map_mul,map_mul]
 linear_combination -markEval t S (separant P)*(Eq.symm h)
private theorem cleared_product_rule(m:ℕ)(a v:FX):
  a*(a*Dx (a^m*v))-(m:FX)*(a*Dx a)*(a^m*v) =
   a^(m+2)*Dx v:=by
 cases m with
 | zero=>simp[pow_two,mul_assoc]
 | succ m=>
  rw[Dx_mul,Dx_pow,Nat.succ_sub_one,pow_add a (m+1) 2,pow_succ' a m]
  ring
theorem eval_cleared(f:SourceRing n)(t:Fin n→ L)(S:(Polynomial K))
  (hf:markEval t S f=0)(i:ℕ):
  markEval t S (cleared f i)=markEval t S (separant f)^(2*i+1)*derivativeAt S (i+1):=by
 induction i with
 | zero=>
  have h:=Dx_eval t S f
  rw[hf,map_zero] at h
  simp only[cleared,map_neg,Nat.mul_zero,Nat.zero_add,pow_one]
  change -markEval t S (partialX f)=markEval t S (separant f)*atX S.derivative
  linear_combination -(Eq.symm h)
 | succ i ih=>
  rw[cleared,map_sub,map_mul,map_mul,map_mul,eval_C,eval_tangent _ _ _ _ hf,
   eval_tangent _ _ _ _ hf,ih,cleared_product_rule,
   show 2*(i+1)+1=2*i+1+2 by omega,Dx_atX]
  congr 1
  exact congrArg atX (Function.iterate_succ_apply' _ _ _).symm
end
section
open K1 K1_14 K1_14_2_4 MvPolynomial
open scoped Polynomial BigOperators
variable{n:ℕ}
private abbrev incl:=algebraMap (Polynomial L) FX
abbrev center:FX:=incl Polynomial.X
private def atCenter(n:ℕ):Polynomial (ParameterRing n) →+* MvPolynomial (Fin n) FX:=
 Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX)) (C center)
abbrev flatten(f:FamilyEquation n):SourceRing n:=
 (optionEquivLeft FX (Fin n)).symm (f.map (atCenter n))
private theorem eval_atCenter(t:Fin n→ L):
  (MvPolynomial.eval (fun j=>algebraMap L FX (t j))).comp (atCenter n) =
   incl.comp (Polynomial.mapRingHom (MvPolynomial.eval t)):=by
 apply Polynomial.ringHom_ext
 · intro q
   change MvPolynomial.eval (fun j=>algebraMap L FX (t j))
    ((Polynomial.C q).eval₂ (MvPolynomial.map (algebraMap L FX)) (C center)) =
     incl ((Polynomial.C q).map (MvPolynomial.eval t))
   rw[Polynomial.eval₂_C,Polynomial.map_C,MvPolynomial.eval_map]
   exact(MvPolynomial.eval₂_comp (algebraMap L FX) t q).symm.trans
    (IsScalarTower.algebraMap_apply L (Polynomial L) FX _)
 · change MvPolynomial.eval (fun j=>algebraMap L FX (t j))
    (Polynomial.X.eval₂ (MvPolynomial.map (algebraMap L FX)) (C center)) =
     incl (Polynomial.X.map (MvPolynomial.eval t))
   rw[Polynomial.eval₂_X,eval_C,Polynomial.map_X]
theorem eval_flatten(t:Fin n→ L)(S:(Polynomial K))(f:FamilyEquation n):
  markEval t S (flatten f)=incl ((specialize f t).eval (liftPoly S)):=by
 change MvPolynomial.eval (markedPoint t S) (flatten f)=_
 rw[show markedPoint t S=fun i=>i.elim (atX S) (fun j=>algebraMap L FX (t j)) by
  funext i
  cases i<;>rfl]
 rw[optionEquivLeft_elim_eval,AlgEquiv.apply_symm_apply,Polynomial.eval_map,
  Polynomial.eval₂_map,eval_atCenter,specialize,Polynomial.eval_map,Polynomial.hom_eval₂]
 rfl
theorem eval_separant(t:Fin n→ L)(S:(Polynomial K))(f:FamilyEquation n):
  markEval t S (separant (flatten f)) =
   incl ((specialize f t).derivative.eval (liftPoly S)):=by
 have h:separant (flatten f)=flatten f.derivative:=by
  apply(optionEquivLeft FX (Fin n)).injective
  rw[optionEquivLeft_pderiv_none,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply,
   Polynomial.derivative_map]
 rw[h,eval_flatten,specialize,specialize,Polynomial.derivative_map]
abbrev box(n a b:ℕ):=restrictBidegree (Fin n) FX a b
private theorem atCenter_degree(P:Polynomial (ParameterRing n))
  (hP:∀j,(P.coeff j).totalDegree≤1):(atCenter n P).totalDegree≤1:=by
 change (P.eval₂ (MvPolynomial.map (algebraMap L FX)) (C center)).totalDegree≤1
 rw[Polynomial.eval₂_eq_sum_range]
 refine(totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _=> ?_)
 refine(totalDegree_mul _ _).trans ?_
 rw[←map_pow (C:FX →+* MvPolynomial (Fin n) FX),totalDegree_C,add_zero]
 refine le_trans ?_ (hP j)
 exact Finset.sup_mono (support_map_subset (algebraMap L FX) (P.coeff j))
theorem flatten_bound{f:FamilyEquation n}{g:ℕ}(hf:FamilyDegree f g):
  flatten f∈box n g 1:=by
 rw[mem_restrictBidegree]
 intro m hm
 have hc:m.some∈((f.map (atCenter n)).coeff (m none)).support:=by
  rw[MvPolynomial.mem_support_iff] at hm ⊢
  have h:=optionEquivLeft_coeff_coeff FX (flatten f) (m none) m.some
  simp only[AlgEquiv.apply_symm_apply,Finsupp.optionElim_some] at h
  exact h.trans_ne hm
 have hc':(f.map (atCenter n)).coeff (m none)≠0:=by
  intro h
  simp[h] at hc
 refine⟨(Polynomial.le_natDegree_of_ne_zero hc').trans (Polynomial.natDegree_map_le.trans hf.1),
  (le_totalDegree hc).trans ?_⟩
 rw[Polynomial.coeff_map]
 exact atCenter_degree _ (hf.2 (m none))
private theorem partialX_bound{P:SourceRing n}{a b:ℕ}
  (hP:P∈box n a b):partialX P∈box n a b:=by
 rw[mem_restrictBidegree] at hP ⊢
 intro m hm
 apply hP m
 contrapose! hm
 rw[notMem_support_iff] at hm ⊢
 rw[coeff_partialX,hm,map_zero]
theorem separant_bound{P:SourceRing n}{a b:ℕ}
  (hP:P∈box n a b):separant P∈box n (a-1) b:=by
 rw[mem_restrictBidegree_iff_weightedTotalDegree_le] at hP ⊢
 exact⟨(weightedTotalDegree_pderiv_le_sub _ _ _).trans (Nat.sub_le_sub_right hP.1 1),
  (weightedTotalDegree_pderiv_le _ _ _).trans hP.2⟩
private theorem tangent_bound{f P:SourceRing n}{g b a c:ℕ}
  (hf:f∈box n g b)(hP:P∈box n a c)(hg:0<g):
  tangent f P∈box n (a+(g-1)) (c+b):=by
 have h1:=mul_mem_restrictBidegree (separant_bound hf) (partialX_bound hP)
 unfold tangent
 apply(box _ _ _).sub_mem
 · simpa only[Nat.add_comm] using h1
 · by_cases ha:a=0
   · have hzero:P.degreeOf none=0:=by
      apply Nat.eq_zero_of_le_zero
      apply degreeOf_le_iff.mpr
      intro m hm
      simpa only[ha] using ((mem_restrictBidegree.mp hP) m hm).1
     rw[show separant P=0 from pderiv_eq_zero_of_degreeOf_eq_zero hzero,mul_zero]
     exact(box _ _ _).zero_mem
   · have h2:=mul_mem_restrictBidegree (partialX_bound hf) (separant_bound hP)
     rwa[show g+(a-1)=a+(g-1) by omega,Nat.add_comm b c] at h2
theorem cleared_bound{f:SourceRing n}{g b:ℕ}(hg:0<g)
  (hf:f∈box n g b)(i:ℕ):
  cleared f i∈box n (1+(2*i+1)*(g-1)) ((2*i+1)*b):=by
 induction i with
 | zero=>
  have h:=(box _ _ _).neg_mem (partialX_bound hf)
  simpa only[cleared,Nat.mul_zero,Nat.zero_add,Nat.one_mul,show 1+(g-1)=g by omega]
   using h
 | succ i ih=>
  have ha:=separant_bound hf
  have h1:=mul_mem_restrictBidegree ha (tangent_bound hf ih hg)
  have h2:=mul_mem_restrictBidegree (tangent_bound hf ha hg) ih
  have h2':=(box _ _ _).smul_mem (((2*i+1:ℕ):FX)) h2
  rw[cleared]
  apply(box _ _ _).sub_mem
  · convert h1 using 2<;>ring
  · rw[mul_assoc, ←MvPolynomial.smul_eq_C_mul]
    convert h2' using 2<;>ring
theorem box_pow{P:SourceRing n}{a b:ℕ}(hP:P∈box n a b)(i:ℕ):
  P^i∈box n (i*a) (i*b):=by
 induction i with
 | zero=>
  simp only[pow_zero,Nat.zero_mul,mem_restrictBidegree]
  simp[support_one]
 | succ i ih=>
  simpa only[pow_succ,Nat.succ_mul] using mul_mem_restrictBidegree ih hP
theorem ordinate_mem:ordinate (n:=n)∈box n 1 0:=by
 classical
 rw[mem_restrictBidegree,MvPolynomial.support_X]
 intro m hm
 rw[Finset.mem_singleton] at hm
 subst m
 simp
end
end
end K1_14_2_4_2
section
namespace K1_14_2_4_1_5_2
open K1_14_2_4 K1_14_2_4_1 K1_14_2_4_1_5
open scoped Polynomial
theorem proof:K1_14_2_4_1_5.c2:=by
 intro n H B _ hH W hW
 let:Algebra (Polynomial (SlopeField n)) (ExtendedBase B):=polynomialAction (genericLinear B)
 let:Algebra (Polynomial (SlopeField n)) (SliceField n):=offsetAlgebra n
 let:=offset_isFractionRing n
 let:=hH.finite
 let:=hW
 let f:=(sectionToLocalized B).toLinearMap
 have hf:Function.Surjective f:=sectionToLocalized_surjective B
 have hfinite:Module.Finite (SliceField n) (LocalizedBase B):=Module.Finite.of_surjective f hf
 have hlen:Module.finrank (SliceField n) (LocalizedBase B)≤H:=
  (LinearMap.finrank_le_finrank_of_surjective hf).trans hH.length
 obtain⟨C,hC⟩:=growth_of_localized (genericLinear B) W (SliceField n) hfinite
 exact⟨C,fun k=>(hC k).trans (Nat.add_le_add_left (Nat.mul_le_mul_left k hlen) C)⟩
end K1_14_2_4_1_5_2
end
section
namespace K1_14_2_3
noncomputable section
open K1 K1_14 K1_14_2 Polynomial
def rootImage(I:Ideal Ambient):Ideal RootAmbient:=I.comap rootIncl
def seedImage(I:Ideal Ambient):Ideal Seeds:=(rootImage I).comap rootSeeds
def constantCoefficients:L →+* FX:=
 (algebraMap (Polynomial L) FX).comp (Polynomial.C:L →+* (Polynomial L))
def DefinedOverConstants(P:Ideal Seeds):Prop:=
 ∃C:MvPolynomial (Fin 2) L,Irreducible C ∧
  P=Ideal.span {MvPolynomial.map constantCoefficients C}
def SeedSlice(I:Ideal Ambient):Prop:=
 I.IsPrime∧ringKrullDim (CoordinateRing I)=1 ∧
 Module.Finite SeedField (JetSeedSection I) ∧
 0<Module.finrank SeedField (JetSeedSection I)
def seedLength(I:Ideal Ambient):ℕ:=Module.finrank SeedField (JetSeedSection I)
def yLength(I:Ideal Ambient):ℕ:=Module.finrank SeedField (JetYSection I)
end
end K1_14_2_3
end
end
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
set_option autoImplicit false
section
namespace K1_14_2_4_3
noncomputable section
open K1_14 K1_14_2_4 MvPolynomial
open scoped TensorProduct
theorem finrank_box_le_extended{n:ℕ}(J:Ideal (SourceRing n))(u v:ℕ):
  Module.finrank FX (quotientBidegreeLE J u v) ≤
   Module.finrank (SliceField n) (box J u v):=by
 classical
 let E:=SliceField n
 let R:=SourceRing n
 let e₀:E ⊗[FX] R ≃ₐ[E] SliceAmbient n:=
  MvPolynomial.algebraTensorAlgEquiv FX E
 let i:R →+* E ⊗[FX] R:=
  (Algebra.TensorProduct.includeRight (A:=E) (R:=FX)).toRingHom
 have hmap:e₀.toAlgHom.toRingHom.comp i=MvPolynomial.map (algebraMap FX E):=by
  apply RingHom.ext
  intro p
  change e₀ (1 ⊗ₜ[FX] p)=MvPolynomial.map (algebraMap FX E) p
  simpa only[e₀,one_smul] using MvPolynomial.algebraTensorAlgEquiv_tmul FX E 1 p
 let I:=J.map i
 have hI:extendedIdeal J=I.map e₀.toAlgHom.toRingHom:=by
  change extendedIdeal J=(J.map i).map e₀.toAlgHom.toRingHom
  rw[Ideal.map_map i e₀.toAlgHom.toRingHom,hmap]
 let e₁:((E ⊗[FX] R) ⧸ I) ≃ₐ[E] ExtendedRing J:=
  Ideal.quotientEquivAlg I (extendedIdeal J) e₀ hI
 let e:E ⊗[FX] (R ⧸ J) ≃ₐ[E] ExtendedRing J:=
  (Algebra.TensorProduct.tensorQuotientEquiv E R E J).trans e₁
 have he₁ (c:E) (p:R):
   e₁ (Ideal.Quotient.mk I (c ⊗ₜ[FX] p)) =
    c•Ideal.Quotient.mk (extendedIdeal J) (MvPolynomial.map (algebraMap FX E) p):=by
  change Ideal.Quotient.mk (extendedIdeal J) (e₀ (c ⊗ₜ[FX] p))=_
  rw[show e₀ (c ⊗ₜ[FX] p)=c•MvPolynomial.map (algebraMap FX E) p from
   MvPolynomial.algebraTensorAlgEquiv_tmul FX E c p]
  exact(Ideal.Quotient.mkₐ E (extendedIdeal J)).toLinearMap.map_smul c _
 let T:=quotientBidegreeLE J u v
 let f:E ⊗[FX] T →ₗ[E] ExtendedRing J:=
  e.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor E E T.subtype)
 have hf:Function.Injective f:=e.injective.comp
  (Module.Flat.lTensor_preserves_injective_linearMap (M:=E) T.subtype Subtype.val_injective)
 have hbox (z:E ⊗[FX] T):f z∈box J u v:=by
  induction z using TensorProduct.inductionOn with
  | tmul c x=>
    obtain⟨p,hp,hp'⟩:=mem_quotientBidegreeLE.mp x.property
    have hm:MvPolynomial.map (algebraMap FX E) p∈restrictBidegree (Fin n) E u v:=
     mem_restrictBidegree.mpr fun m hm=>
      mem_restrictBidegree.mp hp m (MvPolynomial.support_map_subset _ _ hm)
    change e (c ⊗ₜ[FX] (x:R ⧸ J))∈box J u v
    rw[←hp']
    change e₁ (Ideal.Quotient.mk I (c ⊗ₜ[FX] p))∈box J u v
    rw[he₁ c p]
    exact(box J u v).smul_mem c (mem_quotientBidegreeLE.mpr ⟨_,hm,rfl⟩)
  | add x y hx hy=>
    rw[map_add]
    exact(box J u v).add_mem hx hy
 rw[←Module.finrank_baseChange (R:=E) (S:=FX) (M':=T)]
 exact LinearMap.finrank_le_finrank_of_injective
  (f:=f.codRestrict (box J u v) hbox) (fun x y h=>hf (congrArg Subtype.val h))
private theorem box_mono{n:ℕ}{J:Ideal (SourceRing n)}{x:ExtendedRing J}
  {u v u' v':ℕ}(hu:u≤u')(hv:v≤v')(hx:x∈box J u v):
  x∈box J u' v':=by
 obtain⟨p,hp,rfl⟩:=mem_quotientBidegreeLE.mp hx
 exact mem_quotientBidegreeLE.mpr ⟨p,mem_restrictBidegree_mono hp hu hv,rfl⟩
theorem strict_of_boundaryRegular{n:ℕ}{J:Ideal (SourceRing n)}{q:SliceAmbient n}
  {du dv:ℕ}(h:BoundaryRegular J q du dv):
  ∃N:ℕ, ∀u v:ℕ,N≤u→N≤v →
   ∀x:ExtendedRing J,cutClass J q*x∈box J (u+du) (v+dv)→x∈box J u v:=by
 obtain⟨N,hN⟩:=h
 refine⟨N, ?_⟩
 intro u v hu hv x hqx
 have shrink_u (s r:ℕ) (hx:x∈box J (u+r) (v+s)):
   x∈box J u (v+s):=by
  induction r with
  | zero=>exact hx
  | succ r ih=>
    apply ih
    apply(hN (u+r) (v+s) (by omega) (by omega)).1 x hx
    exact box_mono (by omega) (by omega) hqx
 have shrink_v (s:ℕ) (hx:x∈box J u (v+s)):x∈box J u v:=by
  induction s with
  | zero=>exact hx
  | succ s ih=>
    apply ih
    apply(hN u (v+s) hu (by omega)).2 x hx
    exact box_mono le_rfl (by omega) hqx
 obtain⟨p,hp⟩:=Ideal.Quotient.mk_surjective (I:=extendedIdeal J) x
 let r:=p.support.sup (fun m=>m none)
 let s:=p.support.sup (fun m=>m.some.degree)
 have hpbox:p∈restrictBidegree (Fin n) (SliceField n) (u+r) (v+s):=by
  refine mem_restrictBidegree.mpr fun m hm=>⟨?_, ?_⟩
  · exact(Finset.le_sup (f:=fun m=>m none) hm).trans (Nat.le_add_left _ _)
  · exact(Finset.le_sup (f:=fun m=>m.some.degree) hm).trans (Nat.le_add_left _ _)
 exact shrink_v s (shrink_u s r (mem_quotientBidegreeLE.mpr ⟨p,hpbox,hp⟩))
theorem finrank_box_step{n:ℕ}(J:Ideal (SourceRing n))(q:SliceAmbient n)
  (u v u' v':ℕ)[Module.Finite (SliceField n) (SectionRing J q)]
  (h:∀x:ExtendedRing J,cutClass J q*x∈box J u' v'→x∈box J u v):
  Module.finrank (SliceField n) (box J u' v') ≤
   Module.finrank (SliceField n) (box J u v) +
    Module.finrank (SliceField n) (SectionRing J q):=by
 let T:=box J u' v'
 let π:T →ₗ[SliceField n] SectionRing J q:=
  (Ideal.Quotient.factorₐ (SliceField n)
   (le_sup_left:extendedIdeal J≤extendedIdeal J⊔Ideal.span {q})).toLinearMap.domRestrict T
 let ι:LinearMap.ker π →ₗ[SliceField n] ExtendedRing J:=
  T.subtype.comp (LinearMap.ker π).subtype
 let μ:box J u v →ₗ[SliceField n] ExtendedRing J:=
  (LinearMap.mulLeft (SliceField n) (cutClass J q)).domRestrict _
 have hk:LinearMap.range ι≤LinearMap.range μ:=by
  rintro _ ⟨z,rfl⟩
  obtain⟨p,hp⟩:=Ideal.Quotient.mk_surjective (I:=extendedIdeal J) z.1.1
  have hz:=LinearMap.mem_ker.mp z.2
  change Ideal.Quotient.factor (le_sup_left:
   extendedIdeal J≤extendedIdeal J⊔Ideal.span {q}) z.1.1=0 at hz
  rw[←hp] at hz
  have hm:p∈extendedIdeal J⊔Ideal.span {q}:=
   Ideal.Quotient.eq_zero_iff_mem.mp hz
  obtain⟨s,hs,t,ht,hst⟩:=Submodule.mem_sup.mp hm
  obtain⟨r,rfl⟩:=Ideal.mem_span_singleton.mp ht
  have he:cutClass J q*cutClass J r=z.1.1:=by
   rw[←hp, ←hst,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hs,zero_add,map_mul]
  have hr:cutClass J r∈box J u v:=h _ (he.symm ▸ z.1.2)
  exact⟨⟨cutClass J r,hr⟩,he⟩
 have hi:Function.Injective ι:=Subtype.val_injective.comp Subtype.val_injective
 have hker:Module.finrank (SliceField n) (LinearMap.ker π) ≤
   Module.finrank (SliceField n) (box J u v):=
  (LinearMap.finrank_range_of_inj hi).symm.le.trans
   ((Submodule.finrank_mono hk).trans μ.finrank_range_le)
 have hrange:=Submodule.finrank_le (LinearMap.range π)
 have hrank:=π.finrank_range_add_finrank_ker
 change _+_=Module.finrank (SliceField n) (box J u' v') at hrank
 omega
end
end K1_14_2_4_3
end
namespace K1_14_2_4_3_1
noncomputable section
section
open K1_14 K1_14_2_4 MvPolynomial
abbrev HomVar(n:ℕ):=Option (Fin n) ⊕ Bool
abbrev HomRing(n:ℕ) (k:Type) [CommRing k]:=MvPolynomial (HomVar n) k
def pad{n:ℕ}(side:Bool):HomVar n:= .inr side
def group{n:ℕ}:HomVar n→Bool
 | .inl none=>false
 | .inl (some _)=>true
 | .inr side=>side
def unitDegree(side:Bool):ℕ×ℕ:=if side then (0,1) else (1,0)
def biWeight(n:ℕ)(i:HomVar n):ℕ×ℕ:=unitDegree (group i)
def paramWeight(n:ℕ)(i:HomVar n):ℕ:=(biWeight n i).2
def paramVar{n:ℕ}:Option (Fin n)→HomVar n
 | none=>pad true
 | some j=> .inl (some j)
abbrev Bihomogeneous{n:ℕ} {k:Type} [CommRing k]
  (p:HomRing n k)(d:ℕ×ℕ):Prop:=
 p.IsWeightedHomogeneous (biWeight n) d
def dehom{n:ℕ}{k:Type} [CommRing k]:
  HomRing n k →ₐ[k] MvPolynomial (Option (Fin n)) k:=
 aeval (Sum.elim MvPolynomial.X fun _=>1)
def dehomClass{n:ℕ}{k:Type} [CommRing k]
  (I:Ideal (MvPolynomial (Option (Fin n)) k)):
  HomRing n k →ₐ[k] (MvPolynomial (Option (Fin n)) k ⧸ I):=
 (Ideal.Quotient.mkₐ k I).comp dehom
def gradedEval{n:ℕ}{k:Type} [CommRing k]
  (I:Ideal (MvPolynomial (Option (Fin n)) k)):
  HomRing n k →ₐ[k] MvPolynomial Bool (MvPolynomial (Option (Fin n)) k ⧸ I):=
 aeval fun i=>MvPolynomial.C (dehomClass I (MvPolynomial.X i))*MvPolynomial.X (group i)
def homIdeal{n:ℕ}{k:Type} [CommRing k]
  (I:Ideal (MvPolynomial (Option (Fin n)) k)):Ideal (HomRing n k):=
 RingHom.ker (gradedEval I).toRingHom
def boundaryIdeal{n:ℕ}{k:Type} [CommRing k]
  (I:Ideal (MvPolynomial (Option (Fin n)) k))(side:Bool):Ideal (HomRing n k):=
 homIdeal I⊔Ideal.span {MvPolynomial.X (pad side)}
def extendHomIdeal{n:ℕ}(I:Ideal (HomRing n FX)):Ideal (HomRing n (SliceField n)):=
 I.map (MvPolynomial.map (algebraMap FX (SliceField n)))
def homCut(n:ℕ):HomRing n (SliceField n):=
 (∑j:Fin n,MvPolynomial.C (sliceVariable (some j))*MvPolynomial.X (paramVar (some j))) -
  MvPolynomial.C (sliceVariable (n:=n) none)*MvPolynomial.X (paramVar none)
def ParamGraded{n:ℕ}{k:Type} [CommRing k](I:Ideal (HomRing n k)):Prop:=
 ∀p∈I, ∀v:ℕ,weightedHomogeneousComponent (paramWeight n) v p∈I
end
section
open K1_14 K1_14_2_4 K1_14_2_4_3 MvPolynomial
open scoped TensorProduct
set_option maxHeartbeats 600000 in
private theorem homIdeal_map{n:ℕ}{k E:Type} [Field k][Field E]
  [Algebra k E][Module.Flat k E]
  (J:Ideal (MvPolynomial (Option (Fin n)) k)):
  homIdeal (J.map (MvPolynomial.map (algebraMap k E))) =
   (homIdeal J).map (MvPolynomial.map (algebraMap k E)):=by
 classical
 let R:=MvPolynomial (Option (Fin n)) k
 let R':=MvPolynomial (Option (Fin n)) E
 let h:R →+* R':=MvPolynomial.map (algebraMap k E)
 let J':=J.map h
 let A:=R ⧸ J
 let B:=R' ⧸ J'
 let er:E ⊗[k] R ≃ₐ[E] R':=MvPolynomial.algebraTensorAlgEquiv k E
 let ir:R →+* E ⊗[k] R:=
  (Algebra.TensorProduct.includeRight (A:=E) (R:=k)).toRingHom
 have hir:er.toAlgHom.toRingHom.comp ir=h:=by
  apply RingHom.ext
  intro p
  change er (1 ⊗ₜ[k] p)=h p
  simpa only[er,h,one_smul] using MvPolynomial.algebraTensorAlgEquiv_tmul k E 1 p
 have hI:J'=(J.map ir).map er.toAlgHom.toRingHom:=by
  rw[Ideal.map_map,hir]
 let e₁:((E ⊗[k] R) ⧸ J.map ir) ≃ₐ[E] B:=
  Ideal.quotientEquivAlg (J.map ir) J' er hI
 let ec:E ⊗[k] A ≃ₐ[E] B:=
  (Algebra.TensorProduct.tensorQuotientEquiv E R E J).trans e₁
 have hec (p:R):
   ec (1 ⊗ₜ[k] Ideal.Quotient.mk J p)=Ideal.Quotient.mk J' (h p):=by
  change Ideal.Quotient.mk J' (er (1 ⊗ₜ[k] p))=_
  exact congrArg (Ideal.Quotient.mk J') (DFunLike.congr_fun hir p)
 let j:A →ₐ[k] B:=
  (ec.toAlgHom.restrictScalars k).comp (Algebra.TensorProduct.includeRight (A:=E))
 let hₐ:HomRing n k →ₐ[k] HomRing n E:=
  MvPolynomial.mapAlgHom (Algebra.ofId k E)
 let f:HomRing n k →ₐ[k] MvPolynomial Bool A:=gradedEval J
 let f':HomRing n E →ₐ[E] MvPolynomial Bool B:=gradedEval J'
 have hj:(MvPolynomial.mapAlgHom (σ:=Bool) j).comp f =
   (f'.restrictScalars k).comp hₐ:=by
  apply MvPolynomial.algHom_ext
  intro i
  cases i with
  | inl i=>
    simp only[AlgHom.comp_apply,f,f',gradedEval,aeval_X,dehomClass,dehom,
     Sum.elim_inl,Ideal.Quotient.mkₐ_eq_mk,mapAlgHom_apply,hₐ,Algebra.toRingHom_ofId,
     MvPolynomial.map_X,map_mul,MvPolynomial.map_C,AlgHom.restrictScalars_apply]
    change MvPolynomial.C (ec (1 ⊗ₜ[k] Ideal.Quotient.mk J (MvPolynomial.X i)))*_=_
    have hX:h (MvPolynomial.X i)=(MvPolynomial.X i:R'):=
     MvPolynomial.map_X (algebraMap k E) i
    rw[hec,hX]
  | inr side=>
    simp[f,f',gradedEval,dehomClass,dehom,hₐ,mapAlgHom_apply]
 let es:E ⊗[k] HomRing n k ≃ₐ[E] HomRing n E:=
  MvPolynomial.algebraTensorAlgEquiv k E
 have hes_tmul (a:E) (p:HomRing n k):
   es (a ⊗ₜ[k] p)=a•hₐ p:=by
  change MvPolynomial.algebraTensorAlgEquiv k E (a ⊗ₜ[k] p) =
   a•MvPolynomial.map (algebraMap k E) p
  exact MvPolynomial.algebraTensorAlgEquiv_tmul k E a p
 let et:E ⊗[k] MvPolynomial Bool A ≃ₐ[E] MvPolynomial Bool B:=
  MvPolynomial.rTensorAlgEquiv.trans (MvPolynomial.mapAlgEquiv Bool ec)
 have het (a:E) (p:MvPolynomial Bool A):
   et (a ⊗ₜ[k] p)=a•MvPolynomial.map j.toRingHom p:=by
  ext d
  simp only[et,AlgEquiv.trans_apply,mapAlgEquiv_apply,coeff_map,
   coeff_rTensorAlgEquiv_tmul,Polynomial.coeff_smul]
  change ec (a ⊗ₜ[k] p.coeff d)=a•ec (1 ⊗ₜ[k] p.coeff d)
  rw[TensorProduct.tmul_eq_smul_one_tmul,map_smul]
 let tf:=Algebra.TensorProduct.map (AlgHom.id k E) f
 have hcomp:f'.toRingHom.comp es.toAlgHom.toRingHom =
   et.toAlgHom.toRingHom.comp tf.toRingHom:=by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a p=>
    change f' (es (a ⊗ₜ[k] p))=et (a ⊗ₜ[k] f p)
    rw[hes_tmul,map_smul,het]
    exact congrArg (a • ·) (DFunLike.congr_fun hj p).symm
  | add x y hx hy=>
    rw[map_add,map_add,hx,hy]
 have hker:(homIdeal J').comap es.toAlgHom.toRingHom =
   (homIdeal J).map (Algebra.TensorProduct.includeRight (A:=E) (R:=k)).toRingHom:=by
  rw[homIdeal,RingHom.comap_ker,hcomp]
  change RingHom.ker (et.toRingEquiv.toRingHom.comp tf.toRingHom)=_
  rw[RingHom.ker_equiv_comp]
  rw[←Submodule.restrictScalars_inj k]
  change LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor k E f.toLinearMap)=_
  have hk:=Module.Flat.ker_lTensor_eq (R:=k) k E
   (N:=HomRing n k) (P:=MvPolynomial Bool A) f.toLinearMap
  rw[hk]
  exact TensorProduct.AlgebraTensorModule.range_lTensor_idealMap (R:=k) E k
   (RingHom.ker f.toRingHom)
 have hes:es.toAlgHom.toRingHom.comp
   (Algebra.TensorProduct.includeRight (A:=E) (R:=k)).toRingHom=hₐ.toRingHom:=by
  apply RingHom.ext
  intro p
  change es (1 ⊗ₜ[k] p)=hₐ p
  simpa only[one_smul] using hes_tmul 1 p
 calc
  homIdeal J' =
    ((homIdeal J').comap es.toAlgHom.toRingHom).map es.toAlgHom.toRingHom:=
   (Ideal.map_comap_of_surjective es.toAlgHom.toRingHom es.surjective _).symm
  _=(homIdeal J).map hₐ.toRingHom:=by
   rw[hker,Ideal.map_map,hes]
theorem homIdeal_extend{n:ℕ}(J:Ideal (SourceRing n)):
  homIdeal (extendedIdeal J)=extendHomIdeal (homIdeal J):=by
 have:Module.Free FX (SliceField n):=Module.Free.of_divisionRing FX (SliceField n)
 have:Module.Flat FX (SliceField n):=Module.Flat.of_free
 exact homIdeal_map (k:=FX) (E:=SliceField n) J
end
section
open MvPolynomial
private theorem weight_param{n:ℕ}(d:HomVar n →₀ ℕ):
  Finsupp.weight (paramWeight n) d= ∑i:Option (Fin n),d (paramVar i):=by
 simp[Finsupp.weight_eq_sum,Fintype.sum_sum_type,Fintype.sum_option,
  paramWeight,biWeight,unitDegree,group,paramVar,pad,Nat.add_comm]
private theorem bound_one_generator{n:ℕ}{k:Type} [Field k]
  (I:Ideal (HomRing n k))(hI:ParamGraded I)(g:HomRing n k)
  (hg:∀i:Option (Fin n), ∃e:ℕ,MvPolynomial.X (paramVar i)^e*g∈I):
  ∃B:ℕ, ∀(v:ℕ) (a:HomRing n k),B≤v →
   weightedHomogeneousComponent (paramWeight n) v (a*g)∈I:=by
 classical
 choose e he using hg
 refine⟨(∑i,e i)+weightedTotalDegree (paramWeight n) g+1, ?_⟩
 intro v a hv
 induction a using MvPolynomial.induction_on' with
 | monomial d c=>
   by_cases hd:∃i,e i≤d (paramVar i)
   · obtain⟨i,hi⟩:=hd
     have hsingle:Finsupp.single (paramVar i) (e i)≤d:=
      Finsupp.single_le_iff.mpr hi
     have hfactor:monomial d c =
       monomial (d-Finsupp.single (paramVar i) (e i)) c *
        MvPolynomial.X (paramVar i)^e i:=by
      rw[←monomial_add_single,tsub_add_cancel_of_le hsingle]
     apply hI
     rw[hfactor,mul_assoc]
     exact I.mul_mem_left _ (he i)
   · by_cases hc:c=0
     · simp[hc]
     have hw:Finsupp.weight (paramWeight n) d≤ ∑i,e i:=by
      rw[weight_param]
      exact Finset.sum_le_sum fun i _=>Nat.le_of_lt (Nat.lt_of_not_ge (fun hi=>hd ⟨i,hi⟩))
     have hdeg:weightedTotalDegree (paramWeight n) (monomial d c*g)<v:=by
      apply(weightedTotalDegree_mul_le _ _ _).trans_lt
      rw[weightedTotalDegree_monomial _ _ _ hc]
      omega
     rw[weightedHomogeneousComponent_eq_zero v _ hdeg]
     exact I.zero_mem
 | add a b ha hb=>
   rw[add_mul,map_add]
   exact I.add_mem ha hb
theorem large_parameter_degree{n:ℕ}{k:Type} [Field k]
  (I:Ideal (HomRing n k))(q:HomRing n k)(hI:ParamGraded I)
  (hlocal:∀p:HomRing n k,q*p∈I →
   ∀i:Option (Fin n), ∃e:ℕ,MvPolynomial.X (paramVar i)^e*p∈I):
  ∃N:ℕ, ∀(v:ℕ) (p:HomRing n k),N≤v →
   p.IsWeightedHomogeneous (paramWeight n) v→ q*p∈I→p∈I:=by
 classical
 let T:=I.colon (Ideal.span {q})
 obtain⟨s,hs⟩:=T.fg_of_isNoetherianRing
 have hgen (g:s):
   ∃B:ℕ, ∀(v:ℕ) (a:HomRing n k),B≤v →
    weightedHomogeneousComponent (paramWeight n) v (a*(g:HomRing n k))∈I:=by
  apply bound_one_generator I hI
  apply hlocal
  rw[mul_comm, ←Ideal.mem_colon_span_singleton]
  change (g:HomRing n k)∈T
  rw[←hs]
  exact Submodule.subset_span g.property
 choose B hB using hgen
 refine⟨s.attach.sup B, ?_⟩
 intro v p hv hhom hqp
 have hp:p∈Submodule.span (HomRing n k) (s:Set (HomRing n k)):=by
  change p∈Ideal.span (s:Set (HomRing n k))
  rw[hs]
  apply Ideal.mem_colon_span_singleton.mpr
  simpa only[mul_comm] using hqp
 have H:∀a:HomRing n k,weightedHomogeneousComponent (paramWeight n) v (a*p)∈I:=by
  refine Submodule.span_induction (p:=fun y _=> ∀a:HomRing n k,
   weightedHomogeneousComponent (paramWeight n) v (a*y)∈I) ?_ ?_ ?_ ?_ hp
  · intro g hg a
    let i:s:=⟨g,hg⟩
    exact hB i v a ((Finset.le_sup (f:=B) (s.mem_attach i)).trans hv)
  · intro a
    simp
  · intro x y _ _ hx hy a
    rw[mul_add,map_add]
    exact I.add_mem (hx a) (hy a)
  · intro r x _ hx a
    simpa only[smul_eq_mul,mul_assoc] using hx (a*r)
 rw[←weightedHomogeneousComponent_eq_self hhom]
 simpa only[one_mul] using H 1
end
end
end K1_14_2_4_3_1
section
namespace K1_14_2_4_3
noncomputable section
open K1_14 K1_14_2_4 MvPolynomial
open scoped Polynomial
def c1:Prop:=
 ∀(n:ℕ) (J:Ideal (SourceRing n)),J.IsPrime →
  (affineHilbertPolynomial J).natDegree=1 →
  BoundaryRegular J (parameterCut n) 0 1
def c2:Prop:=
 ∀(n:ℕ) (J:Ideal (SourceRing n)),J.IsPrime →
  (affineHilbertPolynomial J).natDegree=1 →
  BoundaryRegular J (ordinateCut n) 1 0
private theorem iterate_le(f:ℕ→ℕ)(d N m:ℕ)
  (h:∀i:ℕ,N≤ i→f (i+1)≤f i+d):
  f (N+m)≤f N+m*d:=by
 induction m with
 | zero=>simp
 | succ m ih=>
   rw[←Nat.add_assoc,Nat.succ_mul]
   exact(h (N+m) (Nat.le_add_right _ _)).trans (by omega)
set_option maxHeartbeats 600000 in
theorem of_children(h1:c1)(h2:c2):K1_14_2_4.c3:=by
 intro n a b Dparam Dy ha hb J hJ hdim hslice
 obtain⟨N₁,h₁⟩:=strict_of_boundaryRegular (h1 n J hJ hdim)
 obtain⟨N₂,h₂⟩:=strict_of_boundaryRegular (h2 n J hJ hdim)
 let N₀:=max N₁ N₂
 let F (u v:ℕ):=Module.finrank (SliceField n) (box J u v)
 let H (N:ℕ):=F (a*N) (b*N)
 let d:=b*Dparam+a*Dy
 let _:Module.Finite (SliceField n) (SectionRing J (parameterCut n)):=hslice.parameter_finite
 let _:Module.Finite (SliceField n) (SectionRing J (ordinateCut n)):=hslice.ordinate_finite
 have hstep (N:ℕ) (hN:N₀≤N):H (N+1)≤H N+d:=by
  have hu:N₀≤a*N:=hN.trans (Nat.le_mul_of_pos_left N ha)
  have hv:N₀≤b*N:=hN.trans (Nat.le_mul_of_pos_left N hb)
  have hp (v:ℕ) (hv':b*N≤v):F (a*N) (v+1)≤F (a*N) v+Dparam:=
   (finrank_box_step J (parameterCut n) (a*N) v (a*N) (v+1)
    (h₁ _ _ ((le_max_left _ _).trans hu) ((le_max_left _ _).trans (hv.trans hv')))).trans
    (Nat.add_le_add_left hslice.parameter_length _)
  have hy (u:ℕ) (hu':a*N≤u):
    F (u+1) (b*N+b)≤F u (b*N+b)+Dy:=
   (finrank_box_step J (ordinateCut n) u (b*N+b) (u+1) (b*N+b)
    (h₂ _ _ ((le_max_right _ _).trans (hu.trans hu'))
     ((le_max_right _ _).trans (hv.trans (Nat.le_add_right _ _))))).trans
    (Nat.add_le_add_left hslice.ordinate_length _)
  have hp':=iterate_le (F (a*N)) Dparam (b*N) b hp
  have hy':=iterate_le (fun u=>F u (b*N+b)) Dy (a*N) a hy
  dsimp only[H,d]
  rw[Nat.mul_succ,Nat.mul_succ]
  omega
 have hlin (N:ℕ) (hN:N₀≤N):H N≤H N₀+N*d:=by
  have h:=iterate_le H d N₀ (N-N₀) hstep
  rw[Nat.add_sub_of_le hN] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le _ _)) _)
 let R:(Polynomial ℚ):=Polynomial.C (d:ℚ)*Polynomial.X+Polynomial.C (H N₀:ℚ)
 have hR:R.natDegree≤1:=Polynomial.natDegree_linear_le
 have hRcoeff:R.coeff 1=(d:ℚ):=by
  simp[R]
 have hdim':(affineHilbertPolynomial (linearIdeal a b J)).natDegree=1:=
  (natDegree_affineHilbertPolynomial_comap_bidegreeMap ha hb J).trans hdim
 have hdeg:=affineDegree_le_of_eventually_affineHilbertFunction_le hdim' hR (by
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  have h:=(affineHilbertFunction_comap_bidegreeMap_le J a b N).trans
   ((finrank_box_le_extended J (a*N) (b*N)).trans (hlin N hN))
  change affineHilbertFunction (linearIdeal a b J) N≤H N₀+N*d at h
  calc
   _≤(H N₀:ℚ)+(N:ℚ)*(d:ℚ):=by exact_mod_cast h
   _=R.eval (N:ℚ):=by
    simp only[R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    rw[add_comm (H N₀:ℚ),mul_comm (N:ℚ)])
 simpa only[Nat.factorial_one,Nat.cast_one,one_mul,hRcoeff,d] using hdeg
end
end K1_14_2_4_3
end
section
namespace K1_14_2_4_3_2
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_3 MvPolynomial
abbrev Affine{k σ:Type*} [Field k] (J:Ideal (MvPolynomial (Option σ) k)):=
 MvPolynomial (Option σ) k ⧸ J
abbrev filteredBox{k σ:Type*} [Field k] (J:Ideal (MvPolynomial (Option σ) k))
  (d:ℕ×ℕ):=quotientBidegreeLE J d.1 d.2
abbrev ordinate{k σ:Type*} [Field k] (J:Ideal (MvPolynomial (Option σ) k)):Affine J:=
 Ideal.Quotient.mk J (MvPolynomial.X none)
variable{n:ℕ}(J:Ideal (SourceRing n))
abbrev CoeffPoly:=MvPolynomial (Option (Fin n)) (Affine J)
def polynomialBox(d:ℕ×ℕ):Submodule FX (CoeffPoly J) where
 carrier:={p | ∀m,p.coeff m∈filteredBox J d}
 zero_mem' m:=(filteredBox J d).zero_mem
 add_mem' hp hq m:=(filteredBox J d).add_mem (hp m) (hq m)
 smul_mem' c p hp:=by
  change ∀m,(c•p).coeff m∈filteredBox J d
  intro m
  rw[MvPolynomial.coeff_smul]
  exact(filteredBox J d).smul_mem c (hp m)
def polynomialCut:CoeffPoly J:=MvPolynomial.C (ordinate J)-MvPolynomial.X none
structure CoefficientTransport where
 toSlice:CoeffPoly J →ₐ[FX] ExtendedRing J
 injective_toSlice:Function.Injective toSlice
 cut_eq:toSlice (polynomialCut J)=cutClass J (ordinateCut n)
 map_box:∀(d:ℕ×ℕ) (p:CoeffPoly J),
  p∈polynomialBox J d→toSlice p∈box J d.1 d.2
 clear_boxes:∀(d e:ℕ×ℕ) (x t:ExtendedRing J),
  x∈box J d.1 d.2→t∈box J e.1 e.2 →
   ∃(s:SliceField n) (_:s≠0) (p q:CoeffPoly J),
    p∈polynomialBox J d∧q∈polynomialBox J e ∧
     toSlice p=s•x∧toSlice q=s•t
end
end K1_14_2_4_3_2
end
section
set_option maxHeartbeats 500000
namespace K1_14_2_4_3_2
noncomputable section
open MvPolynomial
variable{k σ:Type*} [Field k]
theorem box_one(J:Ideal (MvPolynomial (Option σ) k))(d:ℕ×ℕ):
  (1:Affine J)∈filteredBox J d:=by
 refine mem_quotientBidegreeLE.mpr ⟨1, ?_,map_one _⟩
 rw[mem_restrictBidegree]
 intro m hm
 obtain rfl:m=0:=by simpa[support_one] using hm
 simp
private theorem box_mul{J:Ideal (MvPolynomial (Option σ) k)}{d e:ℕ×ℕ}
  {x y:Affine J}(hx:x∈filteredBox J d)(hy:y∈filteredBox J e):
  x*y∈filteredBox J (d+e):=by
 obtain⟨p,hp,rfl⟩:=mem_quotientBidegreeLE.mp hx
 obtain⟨q,hq,rfl⟩:=mem_quotientBidegreeLE.mp hy
 exact mem_quotientBidegreeLE.mpr ⟨p*q,mul_mem_restrictBidegree hp hq,map_mul ..⟩
def rees(J:Ideal (MvPolynomial (Option σ) k)):
  Subalgebra k (AddMonoidAlgebra (Affine J) (ℕ×ℕ)) where
 carrier:={p | ∀d,p.coeff d∈filteredBox J d}
 zero_mem' d:=(filteredBox J d).zero_mem
 add_mem' hx hy d:=(filteredBox J d).add_mem (hx d) (hy d)
 one_mem':=by
  classical
  intro d
  change (AddMonoidAlgebra.single 0 1:AddMonoidAlgebra (Affine J) (ℕ×ℕ)).coeff d∈_
  rw[AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · exact box_one J d
  · exact(filteredBox J d).zero_mem
 mul_mem' {p q} hp hq:=by
  classical
  intro d
  simp only[AddMonoidAlgebra.coeff_mul,Finsupp.sum]
  refine(filteredBox J d).sum_mem fun i _=>(filteredBox J d).sum_mem fun j _=> ?_
  split
  · rename_i h
    rw[←h]
    exact box_mul (hp i) (hq j)
  · exact(filteredBox J d).zero_mem
 algebraMap_mem' c:=by
  classical
  intro d
  change (AddMonoidAlgebra.single 0 (algebraMap k (Affine J) c)).coeff d∈_
  rw[AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · change Ideal.Quotient.mk J (MvPolynomial.C c)∈filteredBox J d
    refine mem_quotientBidegreeLE.mpr ⟨_,mem_restrictBidegree.mpr fun m hm=> ?_,rfl⟩
    obtain rfl:=Finset.mem_singleton.mp (support_C_subset hm)
    simp
  · exact(filteredBox J d).zero_mem
def piece{J:Ideal (MvPolynomial (Option σ) k)}(d:ℕ×ℕ)
  (x:Affine J)(hx:x∈filteredBox J d):rees J:=
 ⟨AddMonoidAlgebra.single d x,by
  classical
  intro e
  change (AddMonoidAlgebra.single d x).coeff e∈filteredBox J e
  rw[AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · rename_i h
    subst e
    exact hx
  · exact(filteredBox J e).zero_mem⟩
variable(J:Ideal (MvPolynomial (Option σ) k))
def U:rees J:=piece (1,0) 1 (box_one J _)
def V:rees J:=piece (0,1) 1 (box_one J _)
private def variableDegree:Option σ→ℕ×ℕ
 | none=>(1,0)
 | some _=>(0,1)
private theorem box_X(i:Option σ):Ideal.Quotient.mk J (MvPolynomial.X i) ∈
  filteredBox J (variableDegree i):=by
 refine mem_quotientBidegreeLE.mpr ⟨MvPolynomial.X i, ?_,rfl⟩
 rw[mem_restrictBidegree]
 intro m hm
 obtain rfl:m=Finsupp.single i 1:=by simpa only[support_X,Finset.mem_singleton] using hm
 cases i<;>simp[variableDegree,Finsupp.some_single_none,Finsupp.some_single_some]
def coordinate(i:Option σ):rees J:=
 piece (variableDegree i) (Ideal.Quotient.mk J (MvPolynomial.X i)) (box_X J i)
abbrev yGen:rees J:=coordinate J none
def degreeIdeal:Ideal (rees J):=Ideal.span {U J,yGen J}
@[simp] theorem val_piece {d:ℕ×ℕ} {x:Affine J} (hx:x∈filteredBox J d):
  (rees J).val (piece d x hx)=AddMonoidAlgebra.single d x:=rfl
private theorem val_coord(i:Option σ):(rees J).val (coordinate J i) =
  AddMonoidAlgebra.single (variableDegree i) (Ideal.Quotient.mk J (MvPolynomial.X i)):=rfl
private theorem val_scalar(c:k):(rees J).val (algebraMap k (rees J) c) =
  AddMonoidAlgebra.single 0 (Ideal.Quotient.mk J (MvPolynomial.C c)):=rfl
private theorem single_pow(d:ℕ×ℕ)(x:Affine J)(a:ℕ):
  (AddMonoidAlgebra.single d x:AddMonoidAlgebra (Affine J) (ℕ×ℕ))^a =
   AddMonoidAlgebra.single (a•d) (x^a):=by
 induction a with
 | zero=>simp[AddMonoidAlgebra.one_def]
 | succ a ih=>rw[pow_succ,ih,AddMonoidAlgebra.single_mul_single,succ_nsmul,
   pow_succ]
private theorem piece_monomial(u v:ℕ)(m:Option σ →₀ ℕ)(c:k)
  (hu:m none≤u)(hv:m.some.degree≤v):
  ∃(h:Ideal.Quotient.mk J (monomial m c)∈filteredBox J (u,v)),
   piece (u,v) (Ideal.Quotient.mk J (monomial m c)) h =
    (U J^(u-m none)*yGen J^m none) *
     (algebraMap k (rees J) c*V J^(v-m.some.degree) *
      m.some.prod (fun i a=>coordinate J (some i)^a)):=by
 classical
 have hm:monomial m c∈restrictBidegree σ k u v:=by
  exact mem_restrictBidegree.mpr fun e he=>by
   obtain rfl:=Finset.mem_singleton.mp (support_monomial_subset he)
   exact⟨hu,hv⟩
 have hinj:Function.Injective (rees J).val:=Subtype.val_injective
 refine⟨mem_quotientBidegreeLE.mpr ⟨_,hm,rfl⟩,hinj ?_⟩
 simp only[Finsupp.prod,map_mul,map_pow,map_prod,val_scalar,U,V,yGen,val_coord,
  val_piece,variableDegree,single_pow,AddMonoidAlgebra.prod_single,
  AddMonoidAlgebra.single_mul_single,one_pow,Prod.smul_mk,nsmul_eq_mul,mul_one,mul_zero,
  one_mul]
 congr 1
 · have hv':(∑i∈m.some.support,m (some i))≤v:=by
    simpa[Finsupp.degree_apply] using hv
   ext<;>simp[Finsupp.degree_apply,Prod.fst_sum,Prod.snd_sum,Nat.sub_add_cancel hu,
    Nat.sub_add_cancel hv']
 · rw[monomial_eq,Finsupp.prod_option_index _ _ (by simp) (by intros;rw[pow_add]),
    map_mul,map_mul,map_pow,Finsupp.prod,map_prod]
   simp only[map_pow]
   ac_rfl
private theorem piece_sum_support(u v:ℕ)(p:MvPolynomial (Option σ) k)
  (hp:p∈restrictBidegree σ k u v)(m:p.support):
  Ideal.Quotient.mk J (monomial m.val (p.coeff m.val))∈filteredBox J (u,v):=
 (piece_monomial J u v m.val _ (mem_restrictBidegree.mp hp _ m.property).1 (mem_restrictBidegree.mp hp _ m.property).2).choose
private theorem piece_sum(u v:ℕ)(p:MvPolynomial (Option σ) k)
  (hp:p∈restrictBidegree σ k u v):
  piece (u,v) (Ideal.Quotient.mk J p) (mem_quotientBidegreeLE.mpr ⟨p,hp,rfl⟩) =
   ∑m:p.support,piece (u,v) _ (piece_sum_support J u v p hp m):=by
 classical
 apply Subtype.ext
 change (rees J).val (piece (u,v) (Ideal.Quotient.mk J p) (mem_quotientBidegreeLE.mpr ⟨p,hp,rfl⟩)) =
  (rees J).val (∑m:p.support,piece (u,v) _ (piece_sum_support J u v p hp m))
 rw[map_sum]
 change AddMonoidAlgebra.single (u,v) (Ideal.Quotient.mk J p) =
  ∑m:p.support,AddMonoidAlgebra.single (u,v)
   (Ideal.Quotient.mk J (monomial m.val (p.coeff m.val)))
 rw[Finset.sum_coe_sort p.support (fun m=>AddMonoidAlgebra.single (u,v)
  (Ideal.Quotient.mk J (monomial m (p.coeff m))))]
 simp only[←AddMonoidAlgebra.singleAddHom_apply, ←map_sum,support_sum_monomial_coeff]
theorem piece_mem_pow(u v:ℕ){x:Affine J}(hx:x∈filteredBox J (u,v)):
  piece (u,v) x hx∈degreeIdeal J^u:=by
 classical
 obtain⟨p,hp,rfl⟩:=mem_quotientBidegreeLE.mp hx
 rw[piece_sum J u v p hp]
 refine(degreeIdeal J^u).sum_mem fun m _=> ?_
 rw[(piece_monomial J u v m.val _ (mem_restrictBidegree.mp hp _ m.property).1 (mem_restrictBidegree.mp hp _ m.property).2).choose_spec]
 rw[mul_comm (U J^(u-m.val none)*yGen J^m.val none)]
 apply Ideal.mul_mem_left
 have hdeg:u-m.val none+m.val none=u:=Nat.sub_add_cancel
  (mem_restrictBidegree.mp hp _ m.property).1
 have htwo:(degreeIdeal J).IsTwoSided:=by
  constructor
  intro a b ha
  rw[mul_comm a b]
  exact(degreeIdeal J).mul_mem_left b ha
 have hpow:degreeIdeal J^(u-m.val none)*degreeIdeal J^m.val none =
   degreeIdeal J^u:=(@Ideal.IsTwoSided.pow_add _ _ (degreeIdeal J) htwo _ _).symm.trans
    (congrArg (fun i:ℕ=>degreeIdeal J^i) hdeg)
 rw[←hpow]
 apply Ideal.mul_mem_mul
 · exact Ideal.pow_mem_pow (Ideal.subset_span (by simp:U J∈{U J,yGen J})) _
 · exact Ideal.pow_mem_pow (Ideal.subset_span (by simp:yGen J∈{U J,yGen J})) _
theorem piece_mem_span_padding(e d:ℕ×ℕ){x:Affine J}
  (hx:x∈filteredBox J (e+d)):
  piece (e+d) x hx∈Ideal.span {piece e 1 (box_one J e)}↔x∈filteredBox J d:=by
 constructor
 · intro h
   obtain⟨r,hr⟩:=Ideal.mem_span_singleton'.mp h
   rw[mul_comm r] at hr
   have hc:=congrArg (fun z:rees J=>((rees J).val z).coeff (e+d)) hr
   have he:((rees J).val r).coeff d=x:=by
    simpa only[map_mul,val_piece,AddMonoidAlgebra.coeff_single_mul_add,one_mul,
     AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same] using hc
   rw[←he]
   exact r.property d
 · intro h
   refine Ideal.mem_span_singleton'.mpr ⟨piece d x h, ?_⟩
   rw[mul_comm (piece d x h)]
   apply(show Function.Injective (rees J).val from Subtype.val_injective)
   simp only[map_mul,val_piece,AddMonoidAlgebra.single_mul_single,one_mul]
instance reesNoetherian [Finite σ]:IsNoetherianRing (rees J):=by
 classical
 let f:MvPolynomial (Bool ⊕ Option σ) k →ₐ[k] rees J:=
  aeval (Sum.elim (fun b=>if b then U J else V J) (coordinate J))
 have hU:U J∈f.range:=⟨MvPolynomial.X (.inl true),by simp[f]⟩
 have hV:V J∈f.range:=⟨MvPolynomial.X (.inl false),by simp[f]⟩
 have hcoord (i:Option σ):coordinate J i∈f.range:=⟨MvPolynomial.X (.inr i),by simp[f]⟩
 have hpiece (u v:ℕ) (x:Affine J) (hx:x∈filteredBox J (u,v)):
   piece (u,v) x hx∈f.range:=by
  obtain⟨p,hp,rfl⟩:=mem_quotientBidegreeLE.mp hx
  rw[piece_sum J u v p hp]
  refine f.range.sum_mem fun m _=> ?_
  rw[(piece_monomial J u v m.val _ (mem_restrictBidegree.mp hp _ m.property).1 (mem_restrictBidegree.mp hp _ m.property).2).choose_spec]
  refine f.range.mul_mem (f.range.mul_mem (f.range.pow_mem hU _)
   (f.range.pow_mem (hcoord none) _)) (f.range.mul_mem
   (f.range.mul_mem (f.range.algebraMap_mem _) (f.range.pow_mem hV _)) ?_)
  change (∏i∈m.val.some.support,coordinate J (some i)^m.val.some i)∈f.range
  exact f.range.prod_mem (f:=fun i:σ=>coordinate J (some i)^m.val.some i)
   (fun i _=>f.range.pow_mem (hcoord (some i)) _)
 apply isNoetherianRing_of_surjective _ _ f.toRingHom
 intro p
 change p∈f.range
 suffices p= ∑d:p.val.coeff.support,piece d.val (p.val.coeff d.val) (p.property d.val) by
  rw[this]
  exact f.range.sum_mem fun d _=>hpiece d.val.1 d.val.2 _ _
 apply Subtype.ext
 change (rees J).val p=(rees J).val (∑d:p.val.coeff.support,
  piece d.val (p.val.coeff d.val) (p.property d.val))
 rw[map_sum]
 change p.val= ∑d:p.val.coeff.support,AddMonoidAlgebra.single d.val (p.val.coeff d.val)
 rw[Finset.sum_coe_sort p.val.coeff.support
  (fun d=>AddMonoidAlgebra.single d (p.val.coeff d))]
 exact(AddMonoidAlgebra.sum_coeff_single p.val).symm
end
end K1_14_2_4_3_2
end
section
set_option maxHeartbeats 600000
namespace K1_14_2_4_3_2
noncomputable section
private theorem polynomial_pencil_regular{R:Type*} [CommRing R](a b:R)(p:Polynomial R)
  (h:IsUnit a∨IsUnit b)
  (hp:(Polynomial.C a-Polynomial.C b*Polynomial.X)*p=0):p=0:=by
 rcases h with ha | hb
 · apply Polynomial.ext
   intro n
   simp only[Polynomial.coeff_zero]
   induction n with
   | zero=>
     have he:=congrArg (fun f:Polynomial R=>f.coeff 0) hp
     apply ha.mul_left_inj.mp
     simpa[sub_mul,mul_assoc,mul_comm a] using he
   | succ n ih=>
     have he:=congrArg (fun f:Polynomial R=>f.coeff (n+1)) hp
     apply ha.mul_left_inj.mp
     simpa[sub_mul,mul_assoc,Polynomial.coeff_X_mul,ih,mul_comm a] using he
 · obtain⟨b',hb'⟩:=hb.exists_right_inv
   have he:Polynomial.C a-Polynomial.C b*Polynomial.X =
     Polynomial.C (-b)*(Polynomial.X-Polynomial.C (b'*a)):=by
    rw[mul_sub, ←Polynomial.C_mul,neg_mul, ←mul_assoc,hb',one_mul,Polynomial.C_neg]
    simp[sub_eq_add_neg,add_comm]
   rw[he,mul_assoc] at hp
   exact(Polynomial.monic_X_sub_C (b'*a)).mul_right_eq_zero_iff.mp
    ((IsUnit.mul_right_eq_zero (hb.neg.map Polynomial.C)).mp hp)
private theorem pencil_killed_by_power{R σ:Type*} [CommRing R](a b s:R)
  (hs:s=a∨s=b)(p:MvPolynomial (Option σ) R)
  (hp:(MvPolynomial.C a-MvPolynomial.C b*MvPolynomial.X none)*p=0):
  ∃j:ℕ,(MvPolynomial.C s)^j*p=0:=by
 let L:=Localization.Away s
 let g:=MvPolynomial.map (algebraMap R L) (σ:=Option σ)
 let e:=MvPolynomial.optionEquivLeft L σ
 have hu:IsUnit (algebraMap R L a)∨IsUnit (algebraMap R L b):=by
  rcases hs with rfl | rfl
  · exact Or.inl (IsLocalization.Away.algebraMap_isUnit _)
  · exact Or.inr (IsLocalization.Away.algebraMap_isUnit _)
 have hh:e (g p)=0:=by
  apply polynomial_pencil_regular _ _ _ (hu.imp (fun h=>h.map MvPolynomial.C)
   (fun h=>h.map MvPolynomial.C))
  simpa[g,e] using congrArg (fun z=>e (g z)) hp
 have hzero:g p=0:=e.injective (hh.trans (map_zero e).symm)
 let _:Algebra (MvPolynomial (Option σ) R) (MvPolynomial (Option σ) L):=
  MvPolynomial.algebraMvPolynomial (R:=R) (S:=L)
 have hz:algebraMap (MvPolynomial (Option σ) R) (MvPolynomial (Option σ) L) p=0:=hzero
 obtain⟨t,ht⟩:=(IsLocalization.map_eq_zero_iff
  ((Submonoid.powers s).map (MvPolynomial.C (σ:=Option σ)))
  (MvPolynomial (Option σ) L) p).mp hz
 obtain⟨r,hr,he⟩:=t.property
 obtain⟨j,rfl⟩:=hr
 refine⟨j, ?_⟩
 rw[←map_pow (MvPolynomial.C (σ:=Option σ)),he]
 exact ht
private theorem radical_annihilator{R:Type*} [CommRing R][IsNoetherianRing R]
  (T:Submodule R R)(s:R)(hs:∀t∈T, ∃j:ℕ,s^j*t=0):
  s∈T.annihilator.radical:=by
 let f:Module.End R R:=LinearMap.mulLeft R s
 obtain⟨n,hn⟩:=monotone_stabilizes_iff_noetherian.mpr inferInstance f.iterateKer
 refine Ideal.mem_radical_iff.mpr ⟨n,Submodule.mem_annihilator.mpr fun t ht=> ?_⟩
 obtain⟨j,hj⟩:=hs t ht
 have hm:t∈LinearMap.ker (f^(n+j)):=by
  simp[LinearMap.mem_ker,f,LinearMap.pow_mulLeft,pow_add,hj]
 have he:LinearMap.ker (f^n)=LinearMap.ker (f^(n+j)):=
  hn (n+j) (Nat.le_add_right n j)
 rw[←he] at hm
 simpa[f,LinearMap.pow_mulLeft,smul_eq_mul] using hm
theorem high_pencil{R σ:Type*} [CommRing R][IsNoetherianRing R][Finite σ](a b:R):
  ∃N:ℕ, ∀p∈(Ideal.span {MvPolynomial.C a,MvPolynomial.C b}:
   Ideal (MvPolynomial (Option σ) R))^N,
   (MvPolynomial.C a-MvPolynomial.C b*MvPolynomial.X none)*p=0→p=0:=by
 let Q:=MvPolynomial (Option σ) R
 let I:Ideal Q:=Ideal.span {MvPolynomial.C a,MvPolynomial.C b}
 let q:Q:=MvPolynomial.C a-MvPolynomial.C b*MvPolynomial.X none
 let T:Submodule Q Q:=LinearMap.ker (LinearMap.mulLeft Q q)
 have hi:I≤T.annihilator.radical:=by
  apply Ideal.span_le.mpr
  intro s hs
  rcases (show s=MvPolynomial.C a∨s=MvPolynomial.C b from by simpa using hs) with rfl | rfl
  · exact radical_annihilator T _ fun p hp=>pencil_killed_by_power a b a (Or.inl rfl) p hp
  · exact radical_annihilator T _ fun p hp=>pencil_killed_by_power a b b (Or.inr rfl) p hp
 obtain⟨l,hl⟩:=Ideal.exists_pow_le_of_le_radical_of_fg hi (IsNoetherian.noetherian I)
 obtain⟨k,hk⟩:=I.exists_pow_inf_eq_pow_smul T
 refine⟨k+l,fun p hp hqp=> ?_⟩
 have hsmul:p∈I^(k+l)•(⊤ : Submodule Q Q):=by
  simpa[Ideal.smul_eq_mul] using hp
 have hmem:p∈I^(k+l)•(⊤ : Submodule Q Q)⊓T:=⟨hsmul,hqp⟩
 rw[hk _ (Nat.le_add_right k l),Nat.add_sub_cancel_left] at hmem
 have hs:I^l•(I^k•(⊤ : Submodule Q Q)⊓T)≤(⊥ : Submodule Q Q):=
  Submodule.smul_le.mpr fun s hs x hx=>(Submodule.mem_bot Q).mpr
   (Submodule.mem_annihilator.mp (hl hs) x hx.2)
 exact(Submodule.mem_bot Q).mp (hs hmem)
end
end K1_14_2_4_3_2
end
section
namespace K1_14_2_4_3_2
noncomputable section
open K1_14_2_4 K1_14_2_4_3
def c1:Prop:=
 ∀(n:ℕ) (J:Ideal (SourceRing n)),J.IsPrime →
  (MvPolynomial.affineHilbertPolynomial J).natDegree=1→ ∃N:ℕ,
  ∀u v:ℕ,N≤u→N≤v →
   (∀p∈polynomialBox J (u+1,v),
    polynomialCut J*p∈polynomialBox J (u+1,v)→p∈polynomialBox J (u,v)) ∧
   (∀p∈polynomialBox J (u,v+1),
    polynomialCut J*p∈polynomialBox J (u+1,v)→p∈polynomialBox J (u,v))
def c2:Prop:=
 ∀(n:ℕ) (J:Ideal (SourceRing n)),Nonempty (CoefficientTransport J)
private theorem transfer{n:ℕ}{J:Ideal (SourceRing n)}(T:CoefficientTransport J)
  (d e f:ℕ×ℕ)
  (h:∀p∈polynomialBox J d,polynomialCut J*p∈polynomialBox J e →
   p∈polynomialBox J f)
  (x:ExtendedRing J)(hx:x∈box J d.1 d.2)
  (hq:cutClass J (ordinateCut n)*x∈box J e.1 e.2):x∈box J f.1 f.2:=by
 obtain⟨s,hs,p,q,hp,hq',hpe,hqe⟩:=T.clear_boxes d e x _ hx hq
 have he:polynomialCut J*p=q:=T.injective_toSlice (by
  rw[map_mul,T.cut_eq,hpe,hqe,mul_smul_comm])
 have hm:=T.map_box f p (h p hp (he.symm ▸ hq'))
 rw[hpe] at hm
 simpa[smul_smul,hs] using (box J f.1 f.2).smul_mem s⁻¹ hm
theorem of_children(h1:c1)(h2:c2):K1_14_2_4_3.c2:=by
 intro n J hJ hdim
 obtain⟨T⟩:=h2 n J
 obtain⟨N,hN⟩:=h1 n J hJ hdim
 refine⟨N,fun u v hu hv=>⟨?_, ?_⟩⟩
 · exact transfer T (u+1,v) (u+1,v) (u,v) (hN u v hu hv).1
 · exact transfer T (u,v+1) (u+1,v) (u,v) (hN u v hu hv).2
end
end K1_14_2_4_3_2
end
section
namespace K1_14_2_4_3_2_2
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_3 K1_14_2_4_3_2 MvPolynomial
open scoped BigOperators TensorProduct
variable{n:ℕ}(J:Ideal (SourceRing n))
private def baseChange:SliceField n ⊗[FX] Affine J ≃ₐ[SliceField n] ExtendedRing J:=by
 let E:=SliceField n
 let R:=SourceRing n
 let e₀:E ⊗[FX] R ≃ₐ[E] SliceAmbient n:=MvPolynomial.algebraTensorAlgEquiv FX E
 let i:R →+* E ⊗[FX] R:=
  (Algebra.TensorProduct.includeRight (A:=E) (R:=FX)).toRingHom
 have hmap:e₀.toAlgHom.toRingHom.comp i=MvPolynomial.map (algebraMap FX E):=by
  apply RingHom.ext
  intro p
  change e₀ (1 ⊗ₜ[FX] p)=MvPolynomial.map (algebraMap FX E) p
  simpa only[e₀,one_smul] using MvPolynomial.algebraTensorAlgEquiv_tmul FX E 1 p
 have hI:extendedIdeal J=(J.map i).map e₀.toAlgHom.toRingHom:=by
  rw[Ideal.map_map i e₀.toAlgHom.toRingHom,hmap]
 exact(Algebra.TensorProduct.tensorQuotientEquiv E R E J).trans
  (Ideal.quotientEquivAlg (J.map i) (extendedIdeal J) e₀ hI)
private theorem baseChange_tmul(c:SliceField n)(p:SourceRing n):
  baseChange J (c ⊗ₜ[FX] Ideal.Quotient.mk J p) =
   c•cutClass J (MvPolynomial.map (algebraMap FX (SliceField n)) p):=by
 change cutClass J (MvPolynomial.algebraTensorAlgEquiv FX (SliceField n) (c ⊗ₜ[FX] p))=_
 rw[MvPolynomial.algebraTensorAlgEquiv_tmul]
 exact(Ideal.Quotient.mkₐ (SliceField n) (extendedIdeal J)).toLinearMap.map_smul c _
private def toTensor:CoeffPoly J ≃ₐ[FX] SourceRing n ⊗[FX] Affine J:=by
 let e:Affine J ⊗[FX] SourceRing n ≃ₐ[Affine J] CoeffPoly J:=
  MvPolynomial.algebraTensorAlgEquiv FX (Affine J)
 exact(e.symm.restrictScalars FX).trans
  (Algebra.TensorProduct.comm FX (Affine J) (SourceRing n))
private def extend:SourceRing n ⊗[FX] Affine J →ₐ[FX] SliceField n ⊗[FX] Affine J:=
 Algebra.TensorProduct.map (IsScalarTower.toAlgHom FX (SourceRing n) (SliceField n))
  (AlgHom.id FX (Affine J))
private def toSlice:CoeffPoly J →ₐ[FX] ExtendedRing J:=
 ((baseChange J).toAlgHom.restrictScalars FX).comp ((extend J).comp (toTensor J).toAlgHom)
private theorem toSlice_injective:Function.Injective (toSlice J):=by
 have hext:Function.Injective (extend J):=by
  change Function.Injective (TensorProduct.map
   (IsScalarTower.toAlgHom FX (SourceRing n) (SliceField n)).toLinearMap
   (AlgHom.id FX (Affine J)).toLinearMap)
  exact TensorProduct.map_injective_of_flat_flat _ _
   (IsFractionRing.injective (SourceRing n) (SliceField n)) Function.injective_id
 exact(baseChange J).injective.comp (hext.comp (toTensor J).injective)
private theorem toSlice_term(p r:SourceRing n):
  toSlice J (C (Ideal.Quotient.mk J p)*MvPolynomial.map (algebraMap FX (Affine J)) r) =
   algebraMap (SourceRing n) (SliceField n) r •
    cutClass J (MvPolynomial.map (algebraMap FX (SliceField n)) p):=by
 have hC (a:Affine J):toTensor J (C a)=(1:SourceRing n) ⊗ₜ[FX] a:=by
  change Algebra.TensorProduct.comm FX (Affine J) (SourceRing n)
   ((MvPolynomial.algebraTensorAlgEquiv FX (Affine J)).symm (monomial 0 a))=_
  rw[algebraTensorAlgEquiv_symm_monomial,Algebra.TensorProduct.comm_tmul,
   monomial_zero',C_1]
 have hr:toTensor J (MvPolynomial.map (algebraMap FX (Affine J)) r) =
   r ⊗ₜ[FX] (1:Affine J):=by
  change Algebra.TensorProduct.comm FX (Affine J) (SourceRing n)
   ((MvPolynomial.algebraTensorAlgEquiv FX (Affine J)).symm
    (MvPolynomial.map (algebraMap FX (Affine J)) r))=_
  simp only[algebraTensorAlgEquiv_symm_map,Algebra.TensorProduct.comm_tmul]
 change baseChange J (extend J (toTensor J
  (C (Ideal.Quotient.mk J p)*MvPolynomial.map (algebraMap FX (Affine J)) r)))=_
 rw[map_mul,hC,hr,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
 change baseChange J (Algebra.TensorProduct.map
  (IsScalarTower.toAlgHom FX (SourceRing n) (SliceField n)) (AlgHom.id FX (Affine J))
  (r ⊗ₜ[FX] Ideal.Quotient.mk J p))=_
 rw[Algebra.TensorProduct.map_tmul]
 exact baseChange_tmul J _ p
private theorem toSlice_cut:toSlice J (polynomialCut J)=cutClass J (ordinateCut n):=by
 have hy:toSlice J (C (ordinate J))=cutClass J (MvPolynomial.X none):=by
  simpa only[map_one,mul_one,one_smul,map_X] using
   toSlice_term J (MvPolynomial.X none) 1
 have hb:toSlice J (MvPolynomial.X none)=cutClass J (C (sliceVariable (n:=n) none)):=by
  change _=algebraMap (SliceField n) (ExtendedRing J) (sliceVariable (n:=n) none)
  rw[Algebra.algebraMap_eq_smul_one]
  simpa only[sliceVariable,map_one,C_1,one_mul,map_X] using
   toSlice_term J 1 (MvPolynomial.X none)
 rw[polynomialCut,map_sub,hy,hb,ordinateCut]
 exact(map_sub (Ideal.Quotient.mk (extendedIdeal J)) _ _).symm
private theorem toSlice_map_box(d:ℕ×ℕ)(p:CoeffPoly J)
  (hp:p∈polynomialBox J d):toSlice J p∈box J d.1 d.2:=by
 classical
 have hp' (m:Option (Fin n) →₀ ℕ):p.coeff m∈filteredBox J d:=hp m
 have hexpand:toSlice J p =
   ∑m∈p.support,toSlice J (monomial m (p.coeff m)):=by
  rw[←map_sum, ←as_sum]
 rw[hexpand]
 apply(box J d.1 d.2).sum_mem
 intro m _
 obtain⟨f,hf,hf'⟩:=mem_quotientBidegreeLE.mp (hp' m)
 have hm:C (Ideal.Quotient.mk J f) *
   MvPolynomial.map (algebraMap FX (Affine J)) (monomial m 1) =
   monomial m (p.coeff m):=by
  rw[map_monomial,map_one,C_mul_monomial,mul_one,hf']
 rw[←hm,toSlice_term]
 apply(box J d.1 d.2).smul_mem
 exact mem_quotientBidegreeLE.mpr ⟨_,mem_restrictBidegree.mpr fun v hv=>
  mem_restrictBidegree.mp hf v (MvPolynomial.support_map_subset _ _ hv),rfl⟩
private theorem clearRepresentative(d:ℕ×ℕ)(P:SliceAmbient n)
  (hP:P∈restrictBidegree (Fin n) (SliceField n) d.1 d.2)(s:SliceField n)
  (hclear:∀m∈P.support, ∃r:SourceRing n,
   algebraMap (SourceRing n) (SliceField n) r=s*P.coeff m):
  ∃p∈polynomialBox J d,toSlice J p=s•cutClass J P:=by
 classical
 choose! r hr using hclear
 let term (m:Option (Fin n) →₀ ℕ):CoeffPoly J:=
  C (Ideal.Quotient.mk J (monomial m 1))*MvPolynomial.map (algebraMap FX (Affine J)) (r m)
 refine⟨∑m∈P.support,term m,(polynomialBox J d).sum_mem ?_, ?_⟩
 · intro m hm
   have hmon:monomial m (1:FX)∈restrictBidegree (Fin n) FX d.1 d.2:=
    mem_restrictBidegree.mpr fun v hv=>by
     have hvm:v=m:=Finset.mem_singleton.mp (support_monomial_subset hv)
     exact hvm ▸ mem_restrictBidegree.mp hP m hm
   have hclass:Ideal.Quotient.mk J (monomial m 1)∈filteredBox J d:=
    mem_quotientBidegreeLE.mpr ⟨_,hmon,rfl⟩
   intro v
   change (term m).coeff v∈filteredBox J d
   dsimp only[term]
   rw[coeff_C_mul,coeff_map,mul_comm, ←Algebra.smul_def]
   exact(filteredBox J d).smul_mem ((r m).coeff v) hclass
 · rw[map_sum]
   calc
    (∑m∈P.support,toSlice J (term m)) =
      ∑m∈P.support,s•cutClass J (monomial m (P.coeff m)):=by
     apply Finset.sum_congr rfl
     intro m hm
     dsimp only[term]
     rw[toSlice_term,hr m hm, ←smul_smul]
     congr 1
     let π:=(Ideal.Quotient.mkₐ (SliceField n) (extendedIdeal J)).toLinearMap
     change P.coeff m•π (MvPolynomial.map (algebraMap FX (SliceField n))
      (monomial m 1))=π (monomial m (P.coeff m))
     rw[←π.map_smul,map_monomial,map_one,smul_monomial,smul_eq_mul,mul_one]
    _=s•cutClass J P:=by
     rw[←Finset.smul_sum, ←map_sum, ←as_sum]
private theorem toSlice_clear_boxes(d e:ℕ×ℕ)(x t:ExtendedRing J)
  (hx:x∈box J d.1 d.2)(ht:t∈box J e.1 e.2):
  ∃(s:SliceField n) (_:s≠0) (p q:CoeffPoly J),
   p∈polynomialBox J d∧q∈polynomialBox J e ∧
    toSlice J p=s•x∧toSlice J q=s•t:=by
 classical
 obtain⟨P,hP,rfl⟩:=mem_quotientBidegreeLE.mp hx
 obtain⟨Q,hQ,rfl⟩:=mem_quotientBidegreeLE.mp ht
 let coeffs:=P.support.image P.coeff ∪ Q.support.image Q.coeff
 obtain⟨b,hb⟩:=IsLocalization.exist_integer_multiples
  (nonZeroDivisors (SourceRing n)) coeffs id
 let s:=algebraMap (SourceRing n) (SliceField n) (b:SourceRing n)
 have hs:s≠0:=by
  intro h
  apply mem_nonZeroDivisors_iff_ne_zero.mp b.property
  exact(IsFractionRing.injective (SourceRing n) (SliceField n)) (h.trans (map_zero _).symm)
 have hclear (c:SliceField n) (hc:c∈coeffs):
   ∃r:SourceRing n,algebraMap (SourceRing n) (SliceField n) r=s*c:=by
  simpa only[s,IsLocalization.IsInteger,RingHom.mem_rangeS,id_eq,Algebra.smul_def]
   using hb c hc
 obtain⟨p,hp,hpx⟩:=clearRepresentative J d P hP s fun m hm=>
  hclear _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
 obtain⟨q,hq,hqt⟩:=clearRepresentative J e Q hQ s fun m hm=>
  hclear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
 exact⟨s,hs,p,q,hp,hq,hpx,hqt⟩
theorem proof:K1_14_2_4_3_2.c2:=by
 intro n J
 exact⟨{
  toSlice:=toSlice J
  injective_toSlice:=toSlice_injective J
  cut_eq:=toSlice_cut J
  map_box:=toSlice_map_box J
  clear_boxes:=toSlice_clear_boxes J
 }⟩
end
end K1_14_2_4_3_2_2
end
section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace K1_14_2_4_3_2_1
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_3_2 MvPolynomial
variable{n:ℕ}(J:Ideal (SourceRing n))
local instance:CommRing (rees J):=
 Subalgebra.toCommRing (R:=FX) (A:=AddMonoidAlgebra (Affine J) (ℕ×ℕ)) (rees J)
private theorem piece_eq_zero(d:ℕ×ℕ){x:Affine J}(hx:x∈filteredBox J d)
  (h:x=0):piece d x hx=0:=by
 subst x
 apply Subtype.ext
 change AddMonoidAlgebra.single d 0=0
 exact AddMonoidAlgebra.single_zero _
private def liftBox(d:ℕ×ℕ)(p:CoeffPoly J)(hp:p∈polynomialBox J d):
  MvPolynomial (Option (Fin n)) (rees J):=
 AddMonoidAlgebra.ofCoeff (Finsupp.onFinset p.support
  (fun m=>piece d (p.coeff m) (hp m)) fun m hm=>by
   by_contra h
   have hz:=MvPolynomial.notMem_support_iff.mp h
   exact hm (piece_eq_zero J d (hp m) hz))
private theorem coeff_liftBox(d:ℕ×ℕ)(p:CoeffPoly J)(hp:p∈polynomialBox J d)
  (m:Option (Fin n) →₀ ℕ):
  (liftBox J d p hp).coeff m=piece d (p.coeff m) (hp m):=rfl
private def homogeneousCut:MvPolynomial (Option (Fin n)) (rees J):=
 C (yGen J)-C (U J)*MvPolynomial.X none
private theorem val_coeff_cut_mul_lift(d:ℕ×ℕ)(p:CoeffPoly J)
  (hp:p∈polynomialBox J d)(m:Option (Fin n) →₀ ℕ):
  (rees J).val ((homogeneousCut J*liftBox J d p hp).coeff m) =
   AddMonoidAlgebra.single ((1,0)+d) ((polynomialCut J*p).coeff m):=by
 classical
 have hy:(rees J).val (yGen J)=AddMonoidAlgebra.single (1,0) (ordinate J):=rfl
 have hu:(rees J).val (U J)=AddMonoidAlgebra.single (1,0) 1:=rfl
 have hc:polynomialCut J*p=C (ordinate J)*p-MvPolynomial.X none*p:=by
  unfold polynomialCut
  exact sub_mul (C (ordinate J)) (MvPolynomial.X none) p
 rw[homogeneousCut,sub_mul,mul_assoc,hc]
 simp only[coeff_sub,coeff_C_mul,coeff_X_mul',coeff_liftBox,map_sub,map_mul,val_piece,hy,hu]
 split_ifs<;>simp only[val_piece,map_zero,AddMonoidAlgebra.single_mul_single,
  AddMonoidAlgebra.single_sub,one_mul,mul_zero,sub_zero]
private theorem map_lift_mem_pow{R:Type*} [CommRing R](q:rees J →+* R)
  (d:ℕ×ℕ)(N:ℕ)(hN:N≤d.1)(p:CoeffPoly J)
  (hp:p∈polynomialBox J d):
  MvPolynomial.map q (liftBox J d p hp) ∈
   (Ideal.span {C (q (yGen J)),C (q (U J))}:
    Ideal (MvPolynomial (Option (Fin n)) R))^N:=by
 classical
 let f:rees J →+* MvPolynomial (Option (Fin n)) R:=C.comp q
 have hI:(degreeIdeal J).map f =
   (Ideal.span {C (q (yGen J)),C (q (U J))}:
    Ideal (MvPolynomial (Option (Fin n)) R)):=by
  rw[degreeIdeal,Ideal.map_span,Set.image_pair,Set.pair_comm]
  rfl
 rw[←hI, ←Ideal.map_pow f (degreeIdeal J) N,
  ←support_sum_monomial_coeff (MvPolynomial.map q (liftBox J d p hp))]
 refine Ideal.sum_mem _ fun m _=> ?_
 rw[coeff_map,coeff_liftBox,monomial_eq,mul_comm]
 apply Ideal.mul_mem_left
 exact Ideal.mem_map_of_mem f
  (Ideal.pow_le_pow_right hN (piece_mem_pow J d.1 d.2 (hp m)))
private theorem eventual_lower_box(e:ℕ×ℕ):
  ∃N:ℕ, ∀d:ℕ×ℕ,N≤(e+d).1 →
   ∀p∈polynomialBox J (e+d),
    polynomialCut J*p∈polynomialBox J ((1,0)+d) →
    p∈polynomialBox J d:=by
 classical
 let a:rees J:=piece e 1 (box_one J e)
 let I:Ideal (rees J):=Ideal.span {a}
 let q:=Ideal.Quotient.mk I
 obtain⟨N,hN⟩:=high_pencil (σ:=Fin n) (q (yGen J)) (q (U J))
 refine⟨N,fun d hd p hp hpq=> ?_⟩
 let r:=liftBox J (e+d) p hp
 have hkill:MvPolynomial.map q (homogeneousCut J*r)=0:=by
  apply MvPolynomial.eq_zero_iff.mpr
  intro m
  rw[coeff_map,Ideal.Quotient.eq_zero_iff_mem]
  have hm:(homogeneousCut J*r).coeff m =
    a*piece ((1,0)+d) ((polynomialCut J*p).coeff m) (hpq m):=by
   apply Subtype.ext
   change (rees J).val ((homogeneousCut J*r).coeff m) =
    (rees J).val (a*piece ((1,0)+d) ((polynomialCut J*p).coeff m) (hpq m))
   rw[val_coeff_cut_mul_lift,map_mul,show(rees J).val a=AddMonoidAlgebra.single e 1
    from rfl,val_piece,AddMonoidAlgebra.single_mul_single,one_mul,add_left_comm e]
  rw[hm,mul_comm]
  exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton a))
 have hz:=hN (MvPolynomial.map q r) (map_lift_mem_pow J q _ N hd p hp) (by
  have e:MvPolynomial.map q (homogeneousCut J) =
    C (q (yGen J))-C (q (U J))*MvPolynomial.X none:=by
   have h1:MvPolynomial.map q (homogeneousCut J) +
     MvPolynomial.map q (C (U J)*(MvPolynomial.X none:MvPolynomial (Option (Fin n)) (rees J))) =
     MvPolynomial.map q (C (yGen J)):=by
    rw[←RingHom.map_add]
    unfold homogeneousCut
    rw[sub_add_cancel]
   have h2:MvPolynomial.map q (homogeneousCut J)=MvPolynomial.map q (C (yGen J)) -
     MvPolynomial.map q (C (U J)*(MvPolynomial.X none:MvPolynomial (Option (Fin n)) (rees J))):=
    eq_sub_of_add_eq h1
   rw[h2,RingHom.map_mul,MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_X]
  rw[←e, ←RingHom.map_mul]
  exact hkill)
 intro m
 have hm:=MvPolynomial.eq_zero_iff.mp hz m
 rw[coeff_map] at hm
 exact(piece_mem_span_padding J e d (hp m)).mp
  (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only[r,coeff_liftBox] using hm))
theorem proof:K1_14_2_4_3_2.c1:=by
 intro n J _ _
 obtain⟨Nu,hu⟩:=eventual_lower_box J (1,0)
 obtain⟨Nv,hv⟩:=eventual_lower_box J (0,1)
 refine⟨max Nu Nv,fun u v hN _=>⟨?_, ?_⟩⟩
 · have hdeg:Nu≤((1,0)+(u,v):ℕ×ℕ).1:=by
    have h:=(le_max_left Nu Nv).trans hN
    change Nu≤1+u
    omega
   simpa only[Prod.mk_add_mk,Nat.zero_add,Nat.add_comm 1 u] using hu (u,v) hdeg
 · have hdeg:Nv≤((0,1)+(u,v):ℕ×ℕ).1:=by
    simpa only[Prod.mk_add_mk,Nat.zero_add] using (le_max_right Nu Nv).trans hN
   simpa only[Prod.mk_add_mk,Nat.zero_add,Nat.add_comm 1 u,Nat.add_comm 1 v] using
    hv (u,v) hdeg
end
end K1_14_2_4_3_2_1
end
section
namespace K1_14_2_4_3_1
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_3 MvPolynomial
def c1:Prop:=
 ∀(n:ℕ) (k:Type) [Field k] (I:Ideal (MvPolynomial (Option (Fin n)) k)),
  (∀(u v:ℕ)(x:MvPolynomial (Option (Fin n)) k ⧸ I),
   x∈quotientBidegreeLE I u v↔
    ∃p:HomRing n k,Bihomogeneous p (u,v)∧dehomClass I p=x) ∧
  (∀(side:Bool),ParamGraded (boundaryIdeal I side) ∧
   ∀(u v:ℕ) (p:HomRing n k),
    Bihomogeneous p ((u,v)+unitDegree side) →
     (p∈boundaryIdeal I side↔dehomClass I p∈quotientBidegreeLE I u v))
def c2:Prop:=
 ∀(n:ℕ) (I:Ideal (HomRing n FX))
  (p:HomRing n (SliceField n)),homCut n*p∈extendHomIdeal I →
  ∀i:Option (Fin n), ∃e:ℕ,MvPolynomial.X (paramVar i)^e*p∈extendHomIdeal I
private theorem dehom_homCut(n:ℕ):dehom (homCut n)=parameterCut n:=by
 simp[homCut,parameterCut,dehom,paramVar,pad]
private theorem bihomogeneous_homCut(n:ℕ):Bihomogeneous (homCut n) (0,1):=by
 unfold homCut
 apply IsWeightedHomogeneous.sub
 · apply IsWeightedHomogeneous.sum
   intro j _
   exact(isWeightedHomogeneous_X (SliceField n) (biWeight n) (paramVar (some j))).C_mul _
 · exact(isWeightedHomogeneous_X (SliceField n) (biWeight n) (paramVar none)).C_mul _
private theorem param_of_bihomogeneous{n:ℕ}{k:Type} [Field k]
  {p:HomRing n k}{a b:ℕ}(hp:Bihomogeneous p (a,b)):
  p.IsWeightedHomogeneous (paramWeight n) b:=by
 intro d hd
 have hweight:Finsupp.weight (paramWeight n) d=(Finsupp.weight (biWeight n) d).2:=by
  simp only[Finsupp.weight_apply,Finsupp.sum,Prod.snd_sum,Prod.smul_snd,paramWeight]
 exact hweight.trans (congrArg Prod.snd (hp hd))
private theorem boundary_extend{n:ℕ}(J:Ideal (SourceRing n))(side:Bool):
  boundaryIdeal (extendedIdeal J) side=extendHomIdeal (boundaryIdeal J side):=by
 simp only[boundaryIdeal,extendHomIdeal,Ideal.map_sup,Ideal.map_span,Set.image_singleton,
  MvPolynomial.map_X,homIdeal_extend J]
theorem of_children(h1:c1)(h2:c2):K1_14_2_4_3.c1:=by
 intro n J _ _
 obtain⟨hlift,hboundary⟩:=h1 n (SliceField n) (extendedIdeal J)
 have hlarge (side:Bool):
   ∃N:ℕ, ∀(v:ℕ) (p:HomRing n (SliceField n)),N≤v →
    p.IsWeightedHomogeneous (paramWeight n) v →
    homCut n*p∈boundaryIdeal (extendedIdeal J) side →
    p∈boundaryIdeal (extendedIdeal J) side:=by
  apply large_parameter_degree _ (homCut n) (hboundary side).1
  intro p hp i
  rw[boundary_extend J side] at hp ⊢
  exact h2 n (boundaryIdeal J side) p hp i
 obtain⟨Nu,hNu⟩:=hlarge false
 obtain⟨Nv,hNv⟩:=hlarge true
 have step (side:Bool) (u v:ℕ) (x:ExtendedRing J)
   (hx:x∈box J ((u,v)+unitDegree side).1 ((u,v)+unitDegree side).2)
   (hqx:cutClass J (parameterCut n)*x∈box J u (v+1))
   (hreg:∀(p:HomRing n (SliceField n)),
    p.IsWeightedHomogeneous (paramWeight n) ((u,v)+unitDegree side).2 →
    homCut n*p∈boundaryIdeal (extendedIdeal J) side →
    p∈boundaryIdeal (extendedIdeal J) side):
   x∈box J u v:=by
  obtain⟨p,hp,he⟩:=(hlift _ _ _).mp hx
  have hprod:Bihomogeneous (homCut n*p) ((u,v+1)+unitDegree side):=by
   have ht:=(bihomogeneous_homCut n).mul hp
   convert ht using 1
   cases side<;>simp[unitDegree,Nat.add_comm,Nat.add_left_comm]
  have hq:dehomClass (extendedIdeal J) (homCut n)=cutClass J (parameterCut n):=by
   change Ideal.Quotient.mk (extendedIdeal J) (dehom (homCut n))=_
   rw[dehom_homCut]
  have hmem:homCut n*p∈boundaryIdeal (extendedIdeal J) side:=by
   apply((hboundary side).2 u (v+1) _ hprod).mpr
   simpa only[map_mul,hq,he] using hqx
  rw[←he]
  exact((hboundary side).2 u v p hp).mp (hreg p (param_of_bihomogeneous hp) hmem)
 refine⟨max Nu Nv, ?_⟩
 intro u v _ hv
 have hu':Nu≤v:=(le_max_left _ _).trans hv
 have hv':Nv≤v+1:=(le_max_right _ _).trans (hv.trans (Nat.le_succ _))
 constructor
 · intro x hx hqx
   exact step false u v x hx hqx (fun p=>hNu v p hu')
 · intro x hx hqx
   exact step true u v x hx hqx (fun p=>hNv (v+1) p hv')
end
end K1_14_2_4_3_1
end
section
namespace K1_14_2_4_3_1_2
noncomputable section
open K1_14 K1_14_2_4 K1_14_2_4_3_1 MvPolynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial Polynomial.algebra
private theorem linear_torsion{R:Type*} [CommRing R](a b:R)(q:Polynomial R)
  (h:(Polynomial.C a*Polynomial.X+Polynomial.C b)*q=0):
  ∃e:ℕ,Polynomial.C a^e*q=0:=by
 let S:=Localization.Away a
 let M:Submonoid (Polynomial R):=(Submonoid.powers a).map Polynomial.C
 let:IsLocalization M (Polynomial S):=Polynomial.isLocalization _ _
 let f:=algebraMap (Polynomial R) (Polynomial S)
 have hz:f q=0:=by
  change Polynomial.map (algebraMap R S) q=0
  rcases subsingleton_or_nontrivial S with hS | hS
  · let:=hS
    exact Subsingleton.elim _ _
  · let:=hS
    have hu:IsUnit (algebraMap R S a):=
     IsLocalization.map_units S (⟨a,Submonoid.mem_powers a⟩:Submonoid.powers a)
    have hu':IsUnit
      (Polynomial.C (algebraMap R S a)*Polynomial.X +
       Polynomial.C (algebraMap R S b)).leadingCoeff:=by
     rwa[Polynomial.leadingCoeff_linear hu.ne_zero]
    apply(Polynomial.isUnit_leadingCoeff_mul_right_eq_zero_iff hu').mp
    have hm:=congrArg f h
    change Polynomial.map (algebraMap R S) _=Polynomial.map (algebraMap R S) 0 at hm
    simpa only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,
     Polynomial.map_zero] using hm
 obtain⟨m,hm⟩:=(IsLocalization.map_eq_zero_iff M (Polynomial S) q).mp hz
 have hmem:=m.property
 change (m:Polynomial R)∈(Submonoid.powers a).map Polynomial.C at hmem
 rw[Submonoid.map_powers] at hmem
 obtain⟨e,he⟩:=hmem
 change Polynomial.C a^e=(m:Polynomial R) at he
 exact⟨e,by simpa only[he] using hm⟩
private theorem generic_torsion{R σ:Type*} [CommRing R][Fintype σ]
  (a:σ→R)(q:MvPolynomial σ R)
  (h:(∑j,C (a j)*MvPolynomial.X j)*q=0)(i:σ):
  ∃e:ℕ,C (a i)^e*q=0:=by
 classical
 let E:=(renameEquiv R (Equiv.optionSubtypeNe i).symm).trans
  (optionEquivLeft R {j:σ // j≠i})
 have hC (r:R):E (C r)=Polynomial.C (C r):=by
  simp[E,renameEquiv_apply]
 have hi:E (MvPolynomial.X i)=Polynomial.X:=by
  simp[E,renameEquiv_apply]
 let s:Finset σ:=Finset.univ.erase i
 let b:MvPolynomial {j:σ // j≠i} R:=
  ∑j∈s.attach,C (a j.val)*MvPolynomial.X ⟨j.val,(Finset.mem_erase.mp j.property).1⟩
 have hb:E (∑j∈s,C (a j)*MvPolynomial.X j)=Polynomial.C b:=by
  rw[←Finset.sum_attach s]
  simp only[b,map_sum,map_mul,hC]
  apply Finset.sum_congr rfl
  intro j _
  rw[show E (MvPolynomial.X (j:σ))=Polynomial.C (MvPolynomial.X ⟨j.val,
   (Finset.mem_erase.mp j.property).1⟩) by
   simp[E,renameEquiv_apply,
    Equiv.optionSubtypeNe_symm_of_ne (Finset.mem_erase.mp j.property).1]]
 have hg:E (∑j,C (a j)*MvPolynomial.X j) =
   Polynomial.C (C (a i))*Polynomial.X+Polynomial.C b:=by
  rw[←Finset.sum_erase_add _ _ (Finset.mem_univ i),map_add,map_mul,hi,hC,hb,add_comm]
 have hz:(Polynomial.C (C (a i))*Polynomial.X+Polynomial.C b)*E q=0:=by
  simpa only[map_mul,map_zero,hg] using congrArg E h
 obtain⟨e,he⟩:=linear_torsion (C (a i)) b (E q) hz
 refine⟨e,E.injective ?_⟩
 simpa only[map_mul,map_pow,map_zero,hC] using he
private def signedCoordinate(n:ℕ):Option (Fin n)→HomRing n FX
 | none=> -MvPolynomial.X (paramVar none)
 | some i=>MvPolynomial.X (paramVar (some i))
theorem proof:K1_14_2_4_3_1.c2:=by
 classical
 intro n I p hp i
 let A:=HomRing n FX
 let R:=SourceRing n
 let B:=HomRing n R
 let L:=HomRing n (SliceField n)
 let M:Submonoid B:=(nonZeroDivisors R).map C
 let:IsLocalization M L:=MvPolynomial.isLocalization _ _
 let j:A →+* B:=MvPolynomial.map (C:FX →+* R)
 let J:Ideal B:=I.map j
 let g:B:= ∑k,j (signedCoordinate n k)*C (MvPolynomial.X k:R)
 let E:=(commAlgEquiv FX (HomVar n) (Option (Fin n))).toRingHom
 have hE:E.comp j=C:=by
  apply MvPolynomial.ringHom_ext
  · intro r
    change commAlgEquiv FX (HomVar n) (Option (Fin n)) (MvPolynomial.map C (C r))=C (C r)
    rw[map_C,commAlgEquiv_C,map_C]
  · intro k
    change commAlgEquiv FX (HomVar n) (Option (Fin n)) (MvPolynomial.map C (MvPolynomial.X k)) =
     C (MvPolynomial.X k)
    rw[map_X,commAlgEquiv_X]
 let Q:B →+* MvPolynomial (Option (Fin n)) (A ⧸ I):=
  (MvPolynomial.map (Ideal.Quotient.mk I)).comp E
 have hQ:RingHom.ker Q=J:=by
  change (RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk I))).comap E=J
  rw[MvPolynomial.ker_map,Ideal.mk_ker, ←hE, ←Ideal.map_map]
  exact Ideal.comap_map_of_bijective E (commAlgEquiv FX (HomVar n) (Option (Fin n))).bijective
 have hQj (x:A):Q (j x)=C (Ideal.Quotient.mk I x):=by
  have hx:=RingHom.congr_fun hE x
  change E (j x)=C x at hx
  simp[Q,hx]
 have hQX (k:Option (Fin n)):Q (C (MvPolynomial.X k:R))=MvPolynomial.X k:=by
  change MvPolynomial.map (Ideal.Quotient.mk I)
   (commAlgEquiv FX (HomVar n) (Option (Fin n)) (C (MvPolynomial.X k)))=MvPolynomial.X k
  rw[commAlgEquiv_C_X,map_X]
 have hQg:Q g= ∑k,C (Ideal.Quotient.mk I (signedCoordinate n k))*MvPolynomial.X k:=by
  simp only[g,map_sum,map_mul,hQj,hQX]
 have hj:(algebraMap B L).comp j=MvPolynomial.map (algebraMap FX (SliceField n)):=by
  apply RingHom.ext
  intro x
  change MvPolynomial.map (algebraMap R (SliceField n)) (MvPolynomial.map C x)=_
  rw[MvPolynomial.map_map]<;>rfl
 have hJ:J.map (algebraMap B L)=extendHomIdeal I:=by
  change (I.map j).map (algebraMap B L)=extendHomIdeal I
  rw[Ideal.map_map,hj,extendHomIdeal]
 have hg:algebraMap B L g=homCut n:=by
  have hj' (x:A):algebraMap B L (j x)=MvPolynomial.map (algebraMap FX (SliceField n)) x:=
   RingHom.congr_fun hj x
  have hCX (k:Option (Fin n)):
    algebraMap B L (C (MvPolynomial.X k:R))=C (sliceVariable k):=by
   change MvPolynomial.map (algebraMap R (SliceField n)) (C (MvPolynomial.X k))=_
   rw[map_C]<;>rfl
  have hterm (k:Option (Fin n)):
    algebraMap B L (j (signedCoordinate n k)*C (MvPolynomial.X k:R)) =
     C (sliceVariable k)*MvPolynomial.map (algebraMap FX (SliceField n))
      (signedCoordinate n k):=by
   rw[map_mul,hj',hCX,mul_comm]
  calc
   algebraMap B L g= ∑k,C (sliceVariable k) *
     MvPolynomial.map (algebraMap FX (SliceField n)) (signedCoordinate n k):=by
    simp only[g,map_sum,hterm]
   _=homCut n:=by
    rw[Fintype.sum_option]
    simp only[signedCoordinate,map_X,map_neg,homCut,sub_eq_add_neg]
    rw[add_comm]
    exact congrArg (fun z:L=>
     (∑k:Fin n,C (sliceVariable (some k))*MvPolynomial.X (paramVar (some k)))+z)
     (mul_neg (C (sliceVariable (n:=n) none):L) (MvPolynomial.X (paramVar none)))
 obtain⟨q,s,rfl⟩:=IsLocalization.exists_mk'_eq M p
 rw[←hg, ←hJ,IsLocalization.mul_mk'_eq_mk'_of_mul,
  IsLocalization.mk'_mem_map_algebraMap_iff] at hp
 obtain⟨d,hd,hmem⟩:=hp
 have hz:Q g*Q (d*q)=0:=by
  rw[←map_mul, ←RingHom.mem_ker,hQ, ←mul_left_comm]
  exact hmem
 rw[hQg] at hz
 obtain⟨e,he⟩:=generic_torsion (fun k=>Ideal.Quotient.mk I (signedCoordinate n k))
  (Q (d*q)) hz i
 have ht:d*(j (signedCoordinate n i)^e*q)∈J:=by
  rw[←hQ,RingHom.mem_ker,mul_left_comm,map_mul,map_pow,hQj]
  exact he
 have hpow:algebraMap B L (j (signedCoordinate n i))^e*IsLocalization.mk' L q s ∈
   extendHomIdeal I:=by
  rw[←hJ, ←map_pow,IsLocalization.mul_mk'_eq_mk'_of_mul,
   IsLocalization.mk'_mem_map_algebraMap_iff]
  exact⟨d,hd,ht⟩
 refine⟨e, ?_⟩
 have hji:algebraMap B L (j (signedCoordinate n i)) =
   MvPolynomial.map (algebraMap FX (SliceField n)) (signedCoordinate n i):=
  RingHom.congr_fun hj _
 rw[hji] at hpow
 cases i with
 | some k=>simpa[signedCoordinate] using hpow
 | none=>
  simp only[signedCoordinate,map_neg,map_X, ←neg_one_mul (MvPolynomial.X (paramVar none):L),
   mul_pow,mul_assoc] at hpow
  exact((extendHomIdeal I).unit_mul_mem_iff_mem (isUnit_one.neg.pow e)).mp hpow
end
end K1_14_2_4_3_1_2
end
section
namespace K1_14_2_4_3_1_1
noncomputable section
open K1_14_2_4_3_1 MvPolynomial
private def tag:(ℕ×ℕ) →+ (Bool →₀ ℕ) where
 toFun d:=Finsupp.single false d.1+Finsupp.single true d.2
 map_zero':=by simp
 map_add' d e:=by
  ext i
  cases i<;>simp
@[simp] private theorem tag_false (d:ℕ×ℕ):tag d false=d.1:=by
 simp[tag]
@[simp] private theorem tag_true (d:ℕ×ℕ):tag d true=d.2:=by
 simp[tag]
private theorem tag_injective:Function.Injective tag:=by
 intro d e h
 exact Prod.ext (by simpa using DFunLike.congr_fun h false)
  (by simpa using DFunLike.congr_fun h true)
private theorem tag_unit(side:Bool):tag (unitDegree side)=Finsupp.single side 1:=by
 ext i
 cases side<;>cases i<;>simp[unitDegree]
private theorem tag_recover(m:Bool →₀ ℕ):tag (m false,m true)=m:=by
 ext i
 cases i<;>simp
variable{n:ℕ}{k:Type} [Field k]
private theorem weight_sumElim(e:Option (Fin n) →₀ ℕ)(t:Bool →₀ ℕ):
  Finsupp.weight (biWeight n) (e.sumElim t)=(e none+t false,e.some.degree+t true):=by
 apply Prod.ext
 · simp[Finsupp.weight_eq_sum,Prod.fst_sum,Fintype.sum_sum_type,
    Fintype.sum_option,Fintype.univ_bool,biWeight,group,unitDegree]
 · simp[Finsupp.weight_eq_sum,Prod.snd_sum,Fintype.sum_sum_type,
    Fintype.sum_option,Fintype.univ_bool,biWeight,group,unitDegree,Finsupp.degree_eq_sum,
    Finsupp.some_apply]
private theorem dehom_monomial_sumElim(e:Option (Fin n) →₀ ℕ)(t:Bool →₀ ℕ)(c:k):
  dehom (monomial (e.sumElim t) c)=monomial e c:=by
 rw[dehom,aeval_monomial,Finsupp.prod_sumElim,algebraMap_eq,monomial_eq]
 simp[Finsupp.prod]
private theorem dehom_mem_box{p:HomRing n k}{u v:ℕ}
  (h:Bihomogeneous p (u,v)):
  dehom p∈restrictBidegree (Fin n) k u v:=by
 rw[p.as_sum,map_sum]
 apply Submodule.sum_mem
 intro d hd
 have hw:=h (mem_support_iff.mp hd)
 rw[←Finsupp.comapDomain_sumElim_comapDomain d,weight_sumElim] at hw
 rw[←Finsupp.comapDomain_sumElim_comapDomain d,dehom_monomial_sumElim]
 apply mem_restrictBidegree.mpr
 intro m hm
 have he:=Finset.mem_singleton.mp (support_monomial_subset hm)
 subst m
 have hu:=congrArg Prod.fst hw
 have hv:=congrArg Prod.snd hw
 exact⟨(Nat.le_add_right _ _).trans_eq hu,(Nat.le_add_right _ _).trans_eq hv⟩
private theorem homogeneous_lift(p:MvPolynomial (Option (Fin n)) k)(u v:ℕ)
  (h:p∈restrictBidegree (Fin n) k u v):
  ∃q:HomRing n k,Bihomogeneous q (u,v)∧dehom q=p:=by
 classical
 let lift (e:Option (Fin n) →₀ ℕ):HomRing n k:=
  monomial (e.sumElim (tag (u-e none,v-e.some.degree))) (p.coeff e)
 refine⟨∑e∈p.support,lift e, ?_, ?_⟩
 · apply IsWeightedHomogeneous.sum
   intro e he
   obtain⟨hu,hv⟩:=mem_restrictBidegree.mp h e he
   apply isWeightedHomogeneous_monomial
   rw[weight_sumElim,tag_false,tag_true,Nat.add_sub_of_le hu,Nat.add_sub_of_le hv]
 · rw[map_sum]
   conv_rhs=>rw[p.as_sum]
   exact Finset.sum_congr rfl fun e _=>dehom_monomial_sumElim _ _ _
variable(I:Ideal (MvPolynomial (Option (Fin n)) k))
private theorem lift_iff(u v:ℕ)(x:MvPolynomial (Option (Fin n)) k ⧸ I):
  x∈quotientBidegreeLE I u v↔
   ∃p:HomRing n k,Bihomogeneous p (u,v)∧dehomClass I p=x:=by
 rw[mem_quotientBidegreeLE]
 constructor
 · rintro ⟨p,hp,rfl⟩
   obtain⟨q,hq,he⟩:=homogeneous_lift p u v hp
   exact⟨q,hq,by simp[dehomClass,he]⟩
 · rintro ⟨p,hp,rfl⟩
   exact⟨dehom p,dehom_mem_box hp,rfl⟩
@[simp] private theorem dehomClass_pad (side:Bool):
  dehomClass I (MvPolynomial.X (pad side))=1:=by
 simp[dehomClass,dehom,pad]
private theorem gradedEval_X(i:HomVar n):
  gradedEval I (MvPolynomial.X i)=C (dehomClass I (MvPolynomial.X i))*MvPolynomial.X (group i):=by
 simp[gradedEval]
@[simp] private theorem gradedEval_pad (side:Bool):
  gradedEval I (MvPolynomial.X (pad side))=MvPolynomial.X side:=by
 rw[gradedEval_X,dehomClass_pad,map_one,one_mul]
 rfl
private theorem gradedEval_monomial(d:HomVar n →₀ ℕ)(c:k):
  gradedEval I (monomial d c) =
   monomial (tag (Finsupp.weight (biWeight n) d)) (dehomClass I (monomial d c)):=by
 classical
 induction d using Finsupp.induction with
 | zero=>
   simp only[map_zero,monomial_zero']
   rw[←MvPolynomial.algebraMap_eq,AlgHom.commutes,AlgHom.commutes,
    IsScalarTower.algebraMap_apply k (MvPolynomial (Option (Fin n)) k ⧸ I),
    MvPolynomial.algebraMap_eq]
 | single_add i e d _ _ ih=>
   rw[add_comm (Finsupp.single i e) d]
   simp only[monomial_add_single,map_mul,map_pow,map_add,Finsupp.weight_single,ih]
   rw[gradedEval_X,C_mul_X_eq_monomial,monomial_pow,monomial_mul_monomial,
    map_nsmul tag,show biWeight n i=unitDegree (group i) from rfl,tag_unit]
private theorem gradedEval_bihomogeneous{d:ℕ×ℕ}{p:HomRing n k}
  (hp:Bihomogeneous p d):
  gradedEval I p=monomial (tag d) (dehomClass I p):=by
 conv_lhs=>rw[p.as_sum,map_sum]
 conv_rhs=>rw[p.as_sum,map_sum,map_sum]
 exact Finset.sum_congr rfl fun e he=>by
  rw[gradedEval_monomial,hp (mem_support_iff.mp he)]
private theorem component_monomial{D:Type} [AddCommMonoid D][DecidableEq D]
  (w:HomVar n→D)(s:D)(d:HomVar n →₀ ℕ)(c:k):
  weightedHomogeneousComponent w s (monomial d c) =
   if Finsupp.weight w d=s then monomial d c else 0:=by
 classical
 ext e
 by_cases h:d=e
 · subst e
   by_cases hw:Finsupp.weight w d=s <;>
    simp[coeff_weightedHomogeneousComponent,hw]
 · by_cases hw:Finsupp.weight w d=s <;>
    simp[coeff_weightedHomogeneousComponent,h,hw]
private theorem coeff_gradedEval_component{D:Type} [AddCommMonoid D][DecidableEq D]
  (w:HomVar n→D)(f:ℕ×ℕ→D)
  (hf:∀d:HomVar n →₀ ℕ,Finsupp.weight w d=f (Finsupp.weight (biWeight n) d))
  (s:D)(p:HomRing n k)(b:ℕ×ℕ):
  (gradedEval I (weightedHomogeneousComponent w s p)).coeff (tag b) =
   if f b=s then (gradedEval I p).coeff (tag b) else 0:=by
 classical
 induction p using MvPolynomial.induction_on' with
 | monomial d c=>
   rw[component_monomial,hf]
   by_cases h:Finsupp.weight (biWeight n) d=b
   · rw[h]
     split<;>simp[gradedEval_monomial, *]
   · have ht:tag (Finsupp.weight (biWeight n) d)≠tag b:=fun ht=>
      h (tag_injective ht)
     split<;>simp[gradedEval_monomial,ht]
 | add a b ha hb=>
   simp only[map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ha,hb]
   split<;>simp
private theorem homIdeal_paramGraded:ParamGraded (homIdeal I):=by
 intro p hp v
 change gradedEval I p=0 at hp
 change gradedEval I (weightedHomogeneousComponent (paramWeight n) v p)=0
 have hw (d:HomVar n →₀ ℕ):
   Finsupp.weight (paramWeight n) d=(Finsupp.weight (biWeight n) d).2:=by
  simp only[Finsupp.weight_apply,Finsupp.sum,Prod.snd_sum,Prod.smul_snd,paramWeight]
 ext m
 rw[←tag_recover m,coeff_gradedEval_component I (paramWeight n) Prod.snd hw,hp]
 simp
private theorem span_pad_component(side:Bool)(a:HomRing n k)(v:ℕ):
  weightedHomogeneousComponent (paramWeight n) v (a*MvPolynomial.X (pad side)) ∈
   Ideal.span ({MvPolynomial.X (pad side)}:Set (HomRing n k)):=by
 classical
 induction a using MvPolynomial.induction_on' with
 | monomial d c=>
   rw[show monomial d c*MvPolynomial.X (pad side) =
     monomial (d+Finsupp.single (pad side) 1) c by rw[monomial_add_single,pow_one],
    component_monomial]
   split
   · rw[monomial_add_single,pow_one]
     exact Ideal.mem_span_singleton'.mpr ⟨monomial d c,rfl⟩
   · exact(Ideal.span _).zero_mem
 | add a b ha hb=>
   rw[add_mul,map_add]
   exact(Ideal.span _).add_mem ha hb
private theorem boundary_paramGraded(side:Bool):ParamGraded (boundaryIdeal I side):=by
 intro p hp v
 rw[boundaryIdeal,sup_comm,Ideal.mem_span_singleton_sup] at hp
 obtain⟨a,b,hb,rfl⟩:=hp
 rw[map_add]
 exact(boundaryIdeal I side).add_mem (Ideal.mem_sup_right (span_pad_component side a v))
  (Ideal.mem_sup_left (homIdeal_paramGraded I b hb v))
private theorem boundary_iff(side:Bool)(u v:ℕ)(p:HomRing n k)
  (hp:Bihomogeneous p ((u,v)+unitDegree side)):
  p∈boundaryIdeal I side↔dehomClass I p∈quotientBidegreeLE I u v:=by
 classical
 rw[lift_iff,boundaryIdeal,sup_comm,Ideal.mem_span_singleton_sup]
 constructor
 · rintro ⟨a,b,hb,he⟩
   change gradedEval I b=0 at hb
   have heval:gradedEval I a*MvPolynomial.X side=gradedEval I p:=by
    simpa only[map_add,map_mul,gradedEval_pad,hb,add_zero] using congrArg (gradedEval I) he
   let q:=weightedHomogeneousComponent (biWeight n) (u,v) a
   have hq:Bihomogeneous q (u,v):=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
   have hc:(gradedEval I a).coeff (tag (u,v))=dehomClass I p:=by
    have h:=congrArg (fun f:MvPolynomial Bool (MvPolynomial (Option (Fin n)) k ⧸ I)=>
     f.coeff (tag ((u,v)+unitDegree side))) heval
    rw[gradedEval_bihomogeneous I hp] at h
    simpa only[map_add,tag_unit,coeff_mul_X,coeff_monomial,Finsupp.single_apply,ite_true] using h
   refine⟨q,hq, ?_⟩
   have h:=coeff_gradedEval_component I (biWeight n) id (fun _=>rfl) (u,v) a (u,v)
   simp only[id_eq,ite_true] at h
   change (gradedEval I q).coeff (tag (u,v))=_ at h
   simpa only[gradedEval_bihomogeneous I hq,coeff_monomial,Finsupp.single_apply,ite_true,hc] using h
 · rintro ⟨q,hq,he⟩
   have hmul:Bihomogeneous (q*MvPolynomial.X (pad side)) ((u,v)+unitDegree side):=
    hq.mul (isWeightedHomogeneous_X k (biWeight n) (pad side))
   refine⟨q,p-q*MvPolynomial.X (pad side), ?_,by ring⟩
   change gradedEval I (p-q*MvPolynomial.X (pad side))=0
   rw[map_sub,gradedEval_bihomogeneous I hp,gradedEval_bihomogeneous I hmul]
   simp[he]
theorem proof:K1_14_2_4_3_1.c1:=by
 intro n k _ I
 exact⟨lift_iff I,fun side=>⟨boundary_paramGraded I side,boundary_iff I side⟩⟩
end
end K1_14_2_4_3_1_1
end
end
end
