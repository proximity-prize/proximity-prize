-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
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
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace dHt
set_option autoImplicit true
noncomputable section
open K1 a6C Polynomial
open scoped BigOperators
abbrev dJX(n:ℕ):=MvPolynomial (Fin n) L
abbrev dJL(n:ℕ):=Polynomial (Polynomial (dJX n))
abbrev SourceRing(n:ℕ):=MvPolynomial (Option (Fin n)) FX
def specialize{n:ℕ}(f:dJL n)(t:Fin n→ L):
  Polynomial (Polynomial L):=
 f.map (Polynomial.mapRingHom (MvPolynomial.eval t))
def dJK{n:ℕ}(f:dJL n)(g:ℕ):Prop:=
 f.natDegree≤g∧ ∀i j,((f.coeff i).coeff j).totalDegree≤1
def dKR{n:ℕ}(t:Fin n→ L)(S:(Polynomial K)):Option (Fin n)→FX
 | none=>atX S
 | some j=>algebraMap L FX (t j)
def dLJ(d:ℕ):ℕ:=2*d-1
def mnF(d g:ℕ):ℕ:=1+dLJ d*(g-1)
abbrev dHM(n:ℕ):=FractionRing (SourceRing n)
abbrev uF9(n:ℕ):=MvPolynomial (Option (Fin n)) (dHM n)
def dLA{n:ℕ}(i:Option (Fin n)):dHM n:=
 algebraMap (SourceRing n) (dHM n) (MvPolynomial.X i)
def dJc(n:ℕ):uF9 n:=
 (∑j:Fin n,MvPolynomial.C (dLA (some j))*MvPolynomial.X (some j)) -
  MvPolynomial.C (dLA (n:=n) none)
def dI4(n:ℕ):uF9 n:=
 MvPolynomial.X none-MvPolynomial.C (dLA (n:=n) none)
abbrev dHK{n:ℕ} (J:Ideal (SourceRing n)) (q:uF9 n):=
 uF9 n ⧸
  (J.map (MvPolynomial.map (algebraMap FX (dHM n)))⊔Ideal.span {q})
structure uHu{n:ℕ} (J:Ideal (SourceRing n)) (Dparam Dy:ℕ):Prop where
 uGX:Module.Finite (dHM n) (dHK J (dJc n))
 uGY:Module.finrank (dHM n) (dHK J (dJc n))≤Dparam
 lFY:Module.Finite (dHM n) (dHK J (dI4 n))
 uGT:Module.finrank (dHM n) (dHK J (dI4 n))≤Dy
structure mno(U:Finset K) (s:K→(Polynomial K)) (g H n:ℕ) where
 equation:dJL n
 mns:dJK equation g
 parameter:K→Fin n→ L
 source:Ideal (SourceRing n)
 mnO:source.IsPrime
 mnM:(MvPolynomial.affineHilbertPolynomial source).natDegree≤1
 a5f:uHu source (g*H) H
 mnA:∀γ∈U,dKR (parameter γ) (s γ)∈MvPolynomial.zeroLocus FX source
 root:∀γ∈U,(specialize equation (parameter γ)).eval (a7X (s γ))=0
 simple:∀γ∈U,(specialize equation (parameter γ)).derivative.eval (a7X (s γ))≠0
structure mnp(n a b:ℕ) where
 denominator:SourceRing n
 abE:K→ SourceRing n
 mnr:denominator∈MvPolynomial.restrictBidegree (Fin n) FX a b
 keY:∀x,abE x∈MvPolynomial.restrictBidegree (Fin n) FX a b
def mnp.mnn{n a b:ℕ}(C:mnp n a b)
  (t:Fin n→ L)(S:(Polynomial K)):Prop:=
 let ev:=MvPolynomial.aeval (dKR t S)
 ev C.denominator≠0 ∧
  ∀x,ev (C.abE x)=ev C.denominator*dLt (S.eval x)
abbrev mnk(n a b:ℕ):=
 MvPolynomial (MvPolynomial.bidegreeExponents (Fin n) a b) FX
def mnB{n:ℕ}(a b:ℕ)(J:Ideal (SourceRing n)):
  Ideal (mnk n a b):=
 J.comap (MvPolynomial.bidegreeMap (Fin n) FX a b)
end
end dHt
namespace dHu
set_option autoImplicit true
noncomputable section
open K1 a6C dHs dHt
open scoped Polynomial BigOperators
abbrev dHo:=MvPolynomial (Fin 2) L
abbrev dIa(C₀:dHo):Ideal dHo:=Ideal.span {C₀}
instance (C₀:dHo) [h:Fact (Irreducible C₀)]:(dIa C₀).IsPrime:=
 (Ideal.span_singleton_prime h.out.ne_zero).mpr
  (UniqueFactorizationMonoid.irreducible_iff_prime.mp h.out)
abbrev dHm(C₀:dHo):=dHo ⧸ dIa C₀
abbrev dHl(C₀:dHo):=FractionRing (dHm C₀)
abbrev dHn(C₀:dHo):=FractionRing (Polynomial (dHl C₀))
def dH9(C₀:dHo):L →+* dHl C₀:=
 (algebraMap (dHm C₀) (dHl C₀)).comp
  ((Ideal.Quotient.mk (dIa C₀)).comp MvPolynomial.C)
def dJq(C₀:dHo)(i:Fin 2):dHl C₀:=
 algebraMap (dHm C₀) (dHl C₀)
  (Ideal.Quotient.mk (dIa C₀) (MvPolynomial.X i))
def dIC(C₀:dHo):(Polynomial (dHl C₀)) →+* dHn C₀:=
 algebraMap _ _
def dIB(C₀:dHo):dHl C₀ →+* dHn C₀:=
 (dIC C₀).comp Polynomial.C
def dIi(C₀:dHo)[Fact (Irreducible C₀)]:FX →+* dHn C₀:=
 IsFractionRing.map (j:=Polynomial.mapRingHom (dH9 C₀))
  (Polynomial.map_injective (dH9 C₀) (dH9 C₀).injective)
def lPy(C₀:dHo):Ideal Seeds:=
 Ideal.span {MvPolynomial.map ((algebraMap (Polynomial L) FX).comp (Polynomial.C:L →+* (Polynomial L))) C₀}
def dIu(C₀:dHo)[Fact (Irreducible C₀)]:
  dHH →+* (Polynomial (dHn C₀)):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp (dIi C₀))
  ![Polynomial.C (dIB C₀ (dJq C₀ 0)),
   Polynomial.C (dIB C₀ (dJq C₀ 1)),Polynomial.X]
structure dHG(C₀:dHo) [Fact (Irreducible C₀)]
  (J:Ideal dHH)(g:ℕ) where
 equation:(Polynomial ((Polynomial (dHl C₀))))
 primitive:equation.IsPrimitive
 degree:equation.natDegree=g
 irreducible:Irreducible (equation.map (dIC C₀))
 contraction:J=(Ideal.span {equation.map (dIC C₀)}).comap (dIu C₀)
structure dHj{C₀:dHo} [Fact (Irreducible C₀)]
  {J:Ideal dHH}{g:ℕ}(R:dHG C₀ J g)(n:ℕ) where
 coordinate:Fin n→dHl C₀
 scale:(dHl C₀)ˣ
 equation:dJL n
 degree:dJK equation g
 dKG:equation.map
   (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (dH9 C₀) coordinate)) =
  Polynomial.C (Polynomial.C (scale:dHl C₀))*R.equation
 dKn:∀i, ∃j k,
  coordinate i=((Polynomial.C (Polynomial.C (scale:dHl C₀)) *
   R.equation).coeff j).coeff k
 normalized:∃ℓ:Fin n→ L,(∑i,dH9 C₀ (ℓ i)*coordinate i)=1
abbrev dHi(n:ℕ):=MvPolynomial (Fin 2 ⊕ Fin n) FX
abbrev dJW(n:ℕ):=MvPolynomial (Fin n) FX
def dK5(n:ℕ):dJW n →+* dHi n:=
 (MvPolynomial.rename Sum.inr).toRingHom
def dHX{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n):
  dHi n →+* dHn C₀:=
 MvPolynomial.eval₂Hom (dIi C₀)
  (Sum.elim (dIB C₀ ∘ dJq C₀) (dIB C₀ ∘ A.coordinate))
def dHW{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n):Ideal (dHi n):=
 RingHom.ker (dHX A)
def dHY{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n):
  SourceRing n →+* (Polynomial (dHn C₀)):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp (dIi C₀))
  (fun i=>i.elim Polynomial.X (Polynomial.C ∘ dIB C₀ ∘ A.coordinate))
def dHZ{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n):Ideal (SourceRing n):=
 (Ideal.span {R.equation.map (dIC C₀)}).comap (dHY A)
def dJ5{n:ℕ}(z:K)(t:Fin n→ L):Fin 2 ⊕ Fin n→FX:=
 Sum.elim ![dLt z,(dLt z)^p] (fun i=>algebraMap L FX (t i))
def dHP(n:ℕ):MvPolynomial (Fin 2 ⊕ Fin n) (dHM n):=
 (∑i:Fin n,MvPolynomial.C (dLA (some i))*MvPolynomial.X (Sum.inr i)) -
  MvPolynomial.C (dLA (n:=n) none)
abbrev dHh{n:ℕ} (B:Ideal (dHi n)):=
 MvPolynomial (Fin 2 ⊕ Fin n) (dHM n) ⧸
  (B.map (MvPolynomial.map (algebraMap FX (dHM n)))⊔Ideal.span {dHP n})
structure dHf{n:ℕ} (B:Ideal (dHi n)) (H:ℕ):Prop where
 dimension:(MvPolynomial.affineHilbertPolynomial B).natDegree≤1
 finite:Module.Finite (dHM n) (dHh B)
 length:Module.finrank (dHM n) (dHh B)≤H
end
end dHu
