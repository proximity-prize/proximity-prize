import ArkLib.Data.CodingTheory.ListDecodability.AgreementRadius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.DdBD
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Data.NNRat.Floor
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
import ArkLib.Data.Finset.PairwiseIntersection
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.TrivSqZeroExt.Ideal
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
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.LinearAlgebra.TensorProduct.Free
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Ideal.IsPrincipalPowQuotient
import Mathlib.RingTheory.KrullDimension.LocalRing
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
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
import ProximityPrize.SubmissionLower.RingHomShortcuts
set_option Elab.async false

-- merge9 module DdAD
section Merged_DdAD
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming AddHom.coe_mk→Ar,Algebra.algebraMap→vG,Classical.decEq→t9,Classical.propDecidable→zi,CompPoly.Extension.Ext.ofBase→z9,CompPoly.Extension.Ext.ofBaseRingHom→EK,Decidable→xm,DecidableEq→lz,EuclideanDomain.mul_div_cancel'→uW,ExpChar→ oy,Field→lI,Fin.castSucc→zS,Fin.sum_univ_castSucc→GB,Fin.sum_univ_three→Gr,Fin.sum_univ_two→zh,Finset→lJ,Finset.card_image_of_injective→Ea,Finset.card_sdiff_of_subset→ Il,Finset.card_univ→uh,Finset.mem_univ→qU,Finset.mul_sum→wB,Finset.subset_univ→zg,Finset.sum_add_distrib→Ef,Finset.sum_coe_sort→Av,Finset.sum_congr→pG,Finset.sum_subset→G2,Finset.univ→ oY,Fintype→c9,Fintype.card→aU,Fintype.card_coe→vl,Fintype.card_fin→sS,Fintype.card_prod→HZ,Fintype.card_subtype_compl→Gn,Fintype.sum_option→JK,Fintype.sum_prod_type→ IU,Function.Injective→cy,Function.Surjective→vh,GCDMonoid.gcd→ oj,GCDMonoid.gcd_dvd_left→v9,GCDMonoid.gcd_dvd_right→yB,IsCoprime→pz,KoalaBear.Field→FQ,KoalaBear.card_ext6→ Iw,KoalaBear.ext6Params→Aa,Lagrange.degree_interpolate_lt→GY,Lagrange.eval_interpolate_at_node→G8,Lagrange.interpolate→GR,LinearMap.coe_mk→Eg
open _root_ renaming LinearMap.comp_apply→ In,LinearMap.finrank_range_add_finrank_ker→t8,LinearMap.finrank_range_of_inj→FV,LinearMap.ker→n5,LinearMap.range→p7,LinearMap.range_comp_of_range_eq_top→Gi,Matrix→ oD,Matrix.cons_val_one→Gj,Matrix.cons_val_two→ IT,Matrix.cons_val_zero→G9,Matrix.det_diagonal→xI,Matrix.diagonal→yU,Matrix.map_apply→xu,Matrix.mulVec→p9,Matrix.mulVecLin_apply→G6,Matrix.mul_diagonal→Cy,Matrix.of→pL,Matrix.of_apply→Au,Matrix.rank_eq_finrank_span_row→zk,Matrix.rank_le_card_width→G4,Matrix.rank_mul_eq_left_of_det_ne_zero→G1,Matrix.rank_transpose→G5,Matrix.transpose_apply→wA,Module.finrank→nI,Module.finrank_fintype_fun_eq_card→t3,Multiset.le_iff_subset→Hw,Nat.add_le_add_left→JM,Pi.smul_apply→xL,Pi.zero_apply→zc,Polynomial→p6,Polynomial.C→lV,Polynomial.X→nq,Polynomial.card_le_degree_of_subset_roots→Ee,Polynomial.coe_evalRingHom→qz,Polynomial.coeff_map→wR,Polynomial.degreeLT→ ox,Polynomial.degreeLTEquiv→z8,Polynomial.degree_add_le→vZ,Polynomial.degree_sub_le→yJ,Polynomial.eq_C_of_natDegree_eq_zero→ II,Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero→GF,Polynomial.eval→EP,Polynomial.evalRingHom→nX,Polynomial.eval_C→pC,Polynomial.eval_X→qy,Polynomial.eval_add→qm,Polynomial.eval_finsetSum→qx,Polynomial.eval_map_apply→Dz
open _root_ renaming Polynomial.eval_mul→ oq,Polynomial.eval_pow→t7,Polynomial.eval_smul→C9,Polynomial.eval_sub→ze,Polynomial.map_map→Fa,Polynomial.map_mul→Bf,Polynomial.mem_roots→t5,Polynomial.natDegree_lt_iff_degree_lt→qJ,Polynomial.natDegree_map_eq_of_injective→FK,Polynomial.natDegree_mul→uz,Polynomial.natDegree_smul_le→G3,Polynomial.smul_eq_C_mul→C5,ProximityPrize.Benchmark.IRSProfile.Field→zm,ProximityPrize.Benchmark.IRSProfile.Index→vw,ProximityPrize.Benchmark.IRSProfile.domain→uJ,ProximityPrize.Benchmark.IRSProfile.interleaving→Dw,ReedSolomon.code→yo,RingHom.id_apply→z7,Set.range→t4,Submodule→th,Submodule.coe_add→Gk,Submodule.coe_smul→G7,Submodule.map_comp→F9,Submodule.span→qM,Subtype.ext→u8,Subtype.val→zE,Subtype.val_injective→FR,add_comm→y5,add_zero→wY,congrArg→ oz,congrFun→ ov,dotProduct→p5,frobenius→qG,gcd_ne_zero_of_right→Fz,isCoprime_div_gcd_div_gcd→G0
open _root_ renaming le_antisymm→Du,left_div_gcd_ne_zero→Df,map_add→vi,map_mul→pU,map_ne_zero→FU,map_zero→zf,max_lt→u9,mul_add→vH,mul_assoc→vk,mul_comm→xW,mul_inv_cancel₀→Dv,mul_ne_zero→pQ,one_mul→ oZ,one_ne_zero→C4,right_div_gcd_ne_zero→zR,smul_eq_mul→vj
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
namespace gR.Principal
noncomputable section
open Polynomial Finset CoreDefinitions Code LinearCode
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι] [lz ι]
end
end gR.Principal
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace gR.kL
noncomputable section
open Polynomial Finset
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι] [lz ι]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset
open scoped BigOperators
variable {F:Type} [lI F]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset
open scoped BigOperators
variable {F:Type} [lI F] [lz F]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset
open scoped BigOperators
variable {F:Type} [lI F] [lz F]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι β:Type} [lI F] [c9 ι] [c9 β]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [lz F] [c9 ι]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
namespace gR.kL
noncomputable section
open Matrix Polynomial Finset
open scoped BigOperators
variable {F row col:Type} [lI F] [c9 row] [c9 col]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [lz F] [c9 ι]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F V W:Type} [lI F] [AddCommGroup V] [Module F V]
 [AddCommGroup W] [Module F W] [FiniteDimensional F V]
section Coordinates
variable {ι:Type} [c9 ι] [lz ι]
end Coordinates
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [lz F] [c9 ι] [lz ι]
theorem agd (x :ι→F) (hx :cy x) (P:(Polynomial F)) (hP:P≠0)
  (S:lJ ι) (hS : ∀ i∈S,P.eval (x i)=0) :S.card≤P.natDegree := by
 have h: (S.image x).card≤P.natDegree :=Ee
  (fun a ha=>(t5 hP).mpr (by
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
    exact hS i hi))
 simpa only [Ea S hx] using h
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι] [lz ι]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι] [lz ι]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι β:Type} [lI F] [lz F] [c9 ι] [lz ι] [c9 β]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F β:Type} [lI F] [lz F]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F β:Type} [lI F] [lz F] [c9 β]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [lz F] [c9 ι] [lz ι]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι β:Type} [lI F] [lz F] [c9 ι] [lz ι] [c9 β]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι] [lz ι]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι] [lz ι]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 F] [c9 ι] [lz ι]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
namespace gR.Principal
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι] [lz ι]
end
end gR.Principal
end
section
set_option backward.isDefEq.respectTransparency false
namespace gR.Principal
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι] [lz ι]
end
end gR.Principal
end
section
set_option backward.isDefEq.respectTransparency false
namespace gR.Principal
noncomputable section
open Polynomial Finset
open scoped BigOperators
variable {F J:Type*} [lI F]
end
end gR.Principal
end
section
set_option backward.isDefEq.respectTransparency false
namespace gR.Principal
noncomputable section
open Polynomial Finset
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι] [lz ι]
end
end gR.Principal
end
section
set_option backward.isDefEq.respectTransparency false
namespace gR.Principal
noncomputable section
open Polynomial Finset CoreDefinitions Code LinearCode
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 F] [c9 ι] [lz ι]
end
end gR.Principal
end
section
namespace gR.kL
noncomputable section
open Polynomial Matrix
variable {F ι:Type} [lI F] [c9 ι] [lz ι]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
namespace bz4
noncomputable section
open Polynomial Matrix Finset gR
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι] [lz ι]
end
end bz4
end
section
set_option backward.isDefEq.respectTransparency false
namespace gR.Principal
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι K:Type} [lI F] [lI K] [c9 ι] [lz ι]
end
end gR.Principal
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.Principal
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F K ι:Type} [lI F] [lI K] [c9 ι] [lz ι]
end
end gR.Principal
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.Principal
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F K ι:Type} [lI F] [lI K] [c9 ι] [lz ι]
end
end gR.Principal
end
section
namespace gR.Principal
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F K ι:Type} [lI F] [lI K] [c9 ι] [lz ι]
end
end gR.Principal
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.Principal
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F K ι:Type} [lI F] [lI K] [c9 ι] [lz ι]
end
end gR.Principal
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι] [lz ι]
end
end gR.kL
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace gR.kL
noncomputable section
open Polynomial Finset Matrix
open scoped BigOperators
variable {F ι:Type} [lI F] [c9 ι] [lz ι]
end
end gR.kL
end
section
namespace yP.FM
open Polynomial Code LinearCode CoreDefinitions
open ProximityPrize.Benchmark
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
end
end yP.FM
end
section
namespace yP.C42
noncomputable section
open ProximityPrize.Benchmark
open scoped NNReal
end
end yP.C42
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false
namespace gR.Native
noncomputable section
open Polynomial Finset Matrix CoreDefinitions Code
open ProximityPrize.Benchmark
open scoped BigOperators
abbrev K:=zm
abbrev I:=vw
abbrev p:ℕ:=2130706433
instance gRe :CharP K p :=
 charP_of_injective_algebraMap
  (R:=FQ) (A:=K) (vG FQ K).injective p
end
end gR.Native
end
section
namespace amZ
universe u
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative MvPolynomial
open yP.C42
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable
theorem ef8 {R E κ:Type*} [CommSemiring R] [CommSemiring E] [c9 κ]
  {d:ℕ} (psi:R →+* E) (cols :κ→SourceColumn d) (v :κ→R)
  (u:JetVariable d →₀ ℕ)
  (hu:u∈(MvPolynomial.map psi (SourceColumn.interpolant cols v)).support) :
  ∃ j:κ,u=(cols j).exponent:= by
 classical
 have hs :=MvPolynomial.support_map_subset psi (SourceColumn.interpolant cols v) hu
 obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
 exact ⟨j,by simpa [SourceColumn.interpolant] using MvPolynomial.support_monomial_subset hj⟩
end
end amZ
end
section
namespace yP.aLT.Native
set_option maxRecDepth 10000
noncomputable section
open Polynomial Code LinearCode CoreDefinitions
open ProximityPrize.Benchmark
end
end yP.aLT.Native
end
section
namespace yP.baR
noncomputable section
open Polynomial Code LinearCode CoreDefinitions
open ProximityPrize.Benchmark
open yP.aLT yP.a92
end
end yP.baR
end
section
namespace yP.baR
noncomputable section
open Polynomial Code LinearCode CoreDefinitions
open ProximityPrize.Benchmark
open yP.a92
end
end yP.baR
end

end Merged_DdAD

-- merge9 module DdCP
section Merged_DdCP
set_option Elab.async false

-- merged module DdAE
section Merged_DdAE
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming Finset→cy,Finset.range→lI,IsCoprime→aU,MvPolynomial.eval₂→mD,MvPolynomial.restrictSupport→lV,MvPolynomial.restrictSupport_finite→lJ,Polynomial.Bivariate.swap→nq,Polynomial.C→c9,Polynomial.X→lz
set_option autoImplicit true
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace DdK1
noncomputable section
open Polynomial Matrix CoreDefinitions Code
open gR
open ProximityPrize.Benchmark
open scoped BigOperators
abbrev K:=Native.K
abbrev I:=Native.I
end
end DdK1
end
section
namespace aR
noncomputable section
open Polynomial DdK1
open scoped BigOperators
abbrev ao:=AlgebraicClosure K
abbrev embed:=algebraMap K ao
abbrev extend (S:(Polynomial K)) :=S.map embed
abbrev af (n:ℕ) :=MvPolynomial (Fin n) (Polynomial ao)
def jet (S:(Polynomial ao)) {n:ℕ} (i:Fin n) :(Polynomial ao) :=hasseDeriv i.val S
def cK {n:ℕ} (P:af n) (S:(Polynomial ao)) :(Polynomial ao) :=
 MvPolynomial.eval (jet S) P
def Z8 {n:ℕ} (P:af n) (S:(Polynomial ao)) :af n :=
 mD MvPolynomial.C (fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i)) P
def wU {n:ℕ} (P:af n) (S:(Polynomial ao)) (d:ℕ) :Prop :=
 ∀ m∈(Z8 P S).support,d≤ m.sum (fun _ a=>a)
end
end aR
end
section
namespace aR
noncomputable section
open Polynomial DdK1
open scoped BigOperators
end
end aR
end
section
namespace xE
noncomputable section
open aR PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators
end
end xE
end
section
namespace xE
noncomputable section
open DdK1 aR Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators

end
end xE
end

end Merged_DdAE

-- merged module DdCP
section Merged_DdCP
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 12000
open _root_ renaming Algebra.algebraMap→c9,Fin.last→lI,Finset→cy,Finset.range→lz,IsCoprime→lJ,MvPolynomial→aU,MvPolynomial.eval→mD,Polynomial.Bivariate.swap→ oj,Polynomial.C→nq,PolynomialDifferential.DifferentialPolynomial→lV,ProximityPrize.Benchmark.IRSProfile.domain→nI,ReedSolomon.closePolynomialSet→nX,add_sub_cancel_right→n5
set_option autoImplicit true
section
namespace bar
noncomputable section
open MvPolynomial
open scoped MonomialOrder BigOperators
variable {k σ:Type*} [Field k] [Finite σ]
end
end bar
end
section
namespace i4
noncomputable section
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators
abbrev K:=gR.Native.K
abbrev Node :=gR.Native.I
abbrev node :=nI
abbrev p:ℕ:=2130706433
abbrev n:ℕ:=262144
abbrev k :ℕ:=131072
abbrev N :ℕ:=131071
abbrev Jet:=Sigma fun _:ℕ=>Sigma fun _:ℕ=>ℕ
def Jet.a (j:Jet) :ℕ:=j.2.2
def Jet.b (j:Jet) :ℕ:=j.2.1
def Jet.c (j:Jet) :ℕ:=j.1
def Jet.q (j:Jet) :ℕ:=j.a+j.b+j.c
def Jet.v (j:Jet) :ℕ:=j.b+2*j.c
structure Source where
 m:ℕ
 B:ℕ
 J:ℕ
 C:ℕ
 E :cy Jet
def aH1 (B J C:ℕ) :cy Jet :=
  (lz (C+1)).sigma fun c =>
    (lz (J - 2*c+1)).sigma fun b=>lz (B-(b+c)+1)
structure Rz (s :Source) :Prop where
 multiplicity :0<s.m
 top_pos :0<s.C
 index_top:2*s.C≤ s.J
 aQV:s.J≤ s.B
 characteristic:max N (s.B*(s.B-1))<p
 support : ∀ j∈s.E,j.q≤ s.B∧j.v≤ s.J∧j.c≤ s.C
 lower : ∀ j∈s.E,0<j.a→(⟨j.c,j.b,j.a-1⟩:Jet)∈s.E
def errors (A:ℕ) :=n - A
def gap (A:ℕ) :=A-N
structure aRk (A:ℕ) :Prop where
 gt_degree :N<A
 lt_length:A<n
 one_le_beta :gap A≤errors A
 beta_lt_two:errors A<2*gap A
def width (A:ℕ) (s :Source) (j:Jet) :=s.m*A-N*j.q+j.v
abbrev apU (A:ℕ) (s :Source) :=(j:s.E)×Fin (width A s j.val)
def column (A:ℕ) (s :Source) (i:apU A s) :SourceColumn 2 :=
 ⟨i.2.val,i.1.val.a,![i.1.val.b,i.1.val.c]⟩
def aWf (A:ℕ) (s :Source) :ℕ :=
 (localConstraintMatrix s.m (fun _:Unit=>(0:ZMod p)) (fun _=>0) (column A s)).rank
def Vv (A:ℕ) (s :Source) (w:Node→K) :ℕ :=
 (localConstraintMatrix s.m (fun i=>node i) w (column A s)).rank
def aCq (m q:ℕ) (g:ℤ) :cy Jet :=
  ((lz (q+1)).sigma fun c =>
    (lz (q-c+1)).sigma fun b => {q-(b+c)}).filter fun j:Jet =>
      0≤g+(j.v :ℤ)+3*(j.a :ℤ)∧g+(j.v :ℤ)+3*(j.a :ℤ)<(m:ℤ)
def aTf (s :Source) (q:ℕ) (g:ℤ) :cy Jet :=
 s.E.filter fun j=>j.q=q∧0≤g+(j.v :ℤ)
def alu (row col:Jet) :ZMod p :=
 if col.b≤ row.b∧col.c≤ row.c∧row.a+(row.b-col.b)+(row.c-col.c)=col.a
 then (-1)^(row.c-col.c)*(col.a.choose row.a :ℕ)*((col.a-row.a).choose (row.b-col.b) :ℕ)
 else 0
def GU (s :Source) (q:ℕ) (g:ℤ) :
    Matrix (aCq s.m q g) (aTf s q g) (ZMod p) :=
  fun r c=>alu r.val c.val
def aWw (s :Source) (cut:ℕ) :ℕ :=
  ∑ q∈lz cut,∑ u∈lz (s.m+s.J-q),
    (GU s q ((u:ℤ) - s.J)).rank
def axY (s :Source) (cut:ℕ) :Prop :=
 ∀ j∈s.E,cut≤j.q→s.m≤j.a
def t:ℕ:=max (2*k-7) (k-2)
def t₁:ℕ:=2*k-5
def a₀ (s :Source) :=1+t*(s.B-1)
def D (s :Source) :=t*(s.J-2)+k-1
def e (s :Source) :=min (t*(s.C-1)+k-2) (D s/2)
def R₂ (s :Source) :=
  (s.C*D s+e s*s.J - 2*s.C*e s)*(2*a₀ s - D s) +
    e s*(D s-e s)*(2*s.B-s.J)
def H (s :Source) :=max s.B ((2*s.C-1)*s.B - s.C^2)
def I₁ (s :Source) :=max s.J ((2*s.C-1)*s.J - 2*s.C^2)
def a₁ (s :Source) :=1+t₁*(H s-1)
def d₁ (s :Source) :=min (a₁ s) (t₁*(I₁ s-1)+k-1)
def R₁ (s :Source) :=H s*d₁ s+I₁ s*a₁ s - I₁ s*d₁ s
abbrev close (A:ℕ) (w:Node→K) :=nX node w k A
def axW (A cap:ℕ) :Prop :=
 ∀ w:Node→K,(close A w).Finite∧(close A w).ncard≤ cap
def indexWeight {r :ℕ} : JetVariable r→ℕ:= fun j=>j.elim 0 Fin.val
def ato (s :Source) (Q:lV K 2) :Prop :=
  Q≠0∧jetTotalDegree Q≤ s.B∧Q.weightedTotalDegree indexWeight≤ s.J ∧
    jetDegree Q (lI 2)≤ s.C
def bRZ (s :Source) (Q:lV K 1) :Prop :=
 Q≠0∧jetTotalDegree Q≤H s∧jetDegree Q (lI 1)≤I₁ s
def ae8 {r :ℕ} (Q:lV K r) (f :(Polynomial K)) :Prop :=
  ∃ G:lV K r,Irreducible G∧G∣Q ∧
    differentialSpecialization G f=0∧differentialSpecialization (separant G (lI r)) f≠0
abbrev FX:=FractionRing (Polynomial K)
abbrev nU:=AlgebraicClosure FX
abbrev jo:=aU (Fin k) nU
abbrev BL (r :ℕ) :=aU (Fin (r+1)) nU
def embed:K →+* nU :=
 (c9 FX nU).comp ((c9 (Polynomial K) FX).comp nq)
def center :nU:=c9 FX nU (c9 (Polynomial K) FX Polynomial.X)
def Gp (f :(Polynomial K)) (i:Fin k) :nU:=embed (f.coeff i.val)
def awb (y :Fin k→nU) (j:ℕ) :nU :=
 ∑ i:Fin k,(i.val.choose j:nU)*center^(i.val-j)*y i
structure Chart (r :ℕ) where
 equation :BL r
 denominator :BL r
 numerator :Fin k→BL r
def Chart.aa0 {r} (T:Chart r) :Set (Fin (r+1)→nU) :=
 {u | mD u T.equation=0∧mD u T.denominator≠0}
def Chart.output {r} (T:Chart r) (u:Fin (r+1)→nU) (i:Fin k) :nU :=
 mD u (T.numerator i)/mD u T.denominator
def Chart.aN8 {r} (T:Chart r) :=T.output '' T.aa0
def Chart.ideal {r} (T:Chart r) :Ideal jo:=MvPolynomial.vanishingIdeal nU T.aN8
structure aAQ {r} (T:Chart r) :Prop where
 irreducible :Irreducible T.equation
 nonvanishing : ¬ T.equation∣T.denominator
 recover : ∀ u∈T.aa0,∀ j:Fin (r+1),awb (T.output u) j.val=u j
structure Family (r :ℕ) where
 count:ℕ
 bY:Fin count→Chart r
def bHP (s :Source) (P:BL 2) :Prop :=
 P.totalDegree≤a₀ s∧P.weightedTotalDegree Fin.val≤D s∧P.degreeOf (lI 2)≤e s
def aOa (s :Source) (P:BL 1) :Prop :=
 P.totalDegree≤a₁ s∧P.degreeOf (lI 1)≤d₁ s
structure bQQ (s :Source) (F:Family 2) :Prop where
 count:F.count≤ s.B
 bct : ∀ i,aAQ (F.bY i)
 total: (∑ i,(F.bY i).equation.totalDegree)≤ s.B
 index : (∑ i,(F.bY i).equation.weightedTotalDegree Fin.val)≤ s.J
 top: (∑ i,(F.bY i).equation.degreeOf (lI 2))≤ s.C
 bands : ∀ i,bHP s (F.bY i).denominator ∧ ∀ j,bHP s ((F.bY i).numerator j)
structure cxu (s :Source) (F:Family 1) :Prop where
 count:F.count≤H s
 bct : ∀ i,aAQ (F.bY i)
 total: (∑ i,(F.bY i).equation.totalDegree)≤H s
 index : (∑ i,(F.bY i).equation.degreeOf (lI 1))≤I₁ s
 bands : ∀ i,aOa s (F.bY i).denominator ∧ ∀ j,aOa s ((F.bY i).numerator j)
def cxn {r} (F:Family r) (Q:lV K r) :Prop :=
 ∀ f :(Polynomial K),f.degree<k→ae8 Q f → ∃ i,Gp f∈(F.bY i).aN8
structure bQ7 {r} (F:Family r) (budget:ℕ) :Prop where
 prime : ∀ i,(F.bY i).ideal.IsPrime
 dimension : ∀ i,(MvPolynomial.affineHilbertPolynomial (F.bY i).ideal).natDegree=r
 total: (∑ i,MvPolynomial.affineDegree (F.bY i).ideal)≤(budget:ℚ)
end
end i4
end
section
namespace i4
noncomputable section
open Finset
open scoped BigOperators
theorem b8U {B J C:ℕ} (hBJ:J≤B) (hJC:2*C≤J) (j:Jet) :
  j∈aH1 B J C↔j.q≤B∧j.v≤J∧j.c≤C:= by
 rcases j with ⟨c,b,a⟩
 simp only [aH1,mem_sigma,mem_range,Jet.q,Jet.v,Jet.c,Jet.b,Jet.a]
 omega
end
end i4
end
section
set_option backward.isDefEq.respectTransparency false
namespace DdP0
noncomputable section
open Polynomial Matrix CoreDefinitions Code
open gR
open ProximityPrize.Benchmark
open scoped BigOperators NNReal
end
end DdP0
end
section
set_option linter.constructorNameAsVariable false
set_option backward.isDefEq.respectTransparency false
namespace DdP0
noncomputable section
open Polynomial Code LinearCode CoreDefinitions ToyProblem
open gR ProximityPrize.Benchmark
open yP.baR yP.a92
open scoped NNReal
end
end DdP0
end

end Merged_DdCP

end Merged_DdCP

-- merge9 module DdAA
section Merged_DdAA
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming Code.closeCodewordsRel→ oq,Finset→mD,Finset.card_image_of_injective→ oj,Finset.range→lJ,Fintype.card→n5,IsCoprime→lV,Nat.add→cy,Nat.div→nI,Nat.land→nX,Nat.mul→lI,Nat.shiftRight→nq,Nat.sub→c9
set_option autoImplicit true
section
namespace acY.Compact
set_option maxHeartbeats 2000000
open xE
end acY.Compact
end
section
namespace ju
end ju
end
section
namespace ju
def total {α:Type*} [AddMonoid α] (f :ℕ→α) :ℕ→α
 | 0=>0
 | n+1=>total f n+f n
end ju
end
section
namespace ju
open scoped BigOperators

theorem abt {α:Type*} [AddCommMonoid α] (f :ℕ→α) (n:ℕ) :
   total f n = ∑ i∈lJ n,f i:= by
 induction n with
 | zero=>simp [total]
 | succ n ih=>rw [total,Finset.sum_range_succ,ih]
end ju
end
section
namespace i4
noncomputable section
open Polynomial Code LinearCode CoreDefinitions ToyProblem ProximityPrize.Benchmark
open yP.a92
open scoped NNReal
end
end i4
end
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace DdP1
noncomputable section
open Polynomial Matrix CoreDefinitions Code gR ProximityPrize.Benchmark
open scoped BigOperators NNReal
structure a08 where
 dw:ℕ
 numerator :ℕ
 denominator :ℕ
 aou:ℕ
 mcaBound:ℕ
 listBound:ℕ
end
end DdP1
end
section
namespace bzq
open xE Finset
open scoped BigOperators
end bzq
end

end Merged_DdAA

-- merge9 module DdBG
section Merged_DdBG
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
open _root_ renaming AlgEquiv.apply_symm_apply→zIH,AlgHom.pi→Kz,AlgHom.toLinearMap_apply→FV,Algebra→ oD,Algebra.EssFiniteType→Df,Algebra.FormallyEtale→Vq,Algebra.IsAlgebraic→MS,Algebra.IsSeparable→N0,Algebra.algebraMap→cy,Algebra.algebraMap_self_apply→zEi,Algebra.smul_def→TI,Algebra.trdeg→u5,Cardinal.mk→JK,CharP→u9,CharP.cast_eq_zero_iff→S1,CommRing→nq,DFunLike.congr_fun→Nr,ENNReal.ofReal→Au,Equiv.refl→Xu,Equiv.sumCongr→P7,EquivLike.apply_eq_iff_eq→zNr,Field→lV,Fin.castSucc→pU,Fin.castSucc_injective→xI,Fin.castSucc_ne_last→zm4,Fin.last→ II,Fin.lastCases→WK,Fin.snoc→yB,Fin.snoc_castSucc→FQ,Fin.snoc_comp_castSucc→ZK,Fin.snoc_last→Dz,Fin.sum_univ_eq_sum_range→Up,Fin.sum_univ_four→zmL,Fin.sum_univ_three→Kh,Finite→vj,Finset→aU,Finset.card_insert_of_notMem→Xo,Finset.filter_subset→zT0,Finset.induction_on→Cy,Finset.le_sup→zk,Finset.mem_insert→Y4,Finset.mem_univ→vi,Finset.mul_sum→ Iw,Finset.prod_eq_zero→zue,Finset.range→Pc,Finset.smul_sum→UP,Finset.sum_add_distrib→zm,Finset.sum_attach→zKB
open _root_ renaming Finset.sum_congr→sH,Finset.sum_eq_single→G3,Finset.sum_erase_add→zvm,Finset.sum_insert→yo,Finset.sum_ite_eq'→G0,Finset.sum_le_sum→KI,Finset.sum_mul→Nq,Finset.sum_powerset_insert→EK,Finset.univ→th,Finsupp.degree_eq_sum→Qx,Finsupp.induction_linear→Zh,Finsupp.mapDomain→JQ,Finsupp.mapDomain_apply_of_injective→Vz,Finsupp.single→t3,Finsupp.sum_fintype→Z0,Finsupp.weight→t4,Finsupp.weight_single→LP,Fintype.card→G1,FractionRing→vh,Function.Injective→qG,Function.Surjective→t8,Function.iterate_one→zS5,Function.iterate_succ_apply'→Rm,Function.update→GR,Function.update_of_ne→zBg,Ideal→c9,Ideal.Quotient.eq_zero_iff_mem→Ye,Ideal.Quotient.lift→R9,Ideal.Quotient.mk→nI,Ideal.Quotient.mk_eq_mk_iff_sub_mem→Mz,Ideal.Quotient.mk_surjective→vH,Ideal.Quotient.mkₐ→Ee,Ideal.kerLiftAlg→TZ,Ideal.kerLiftAlg_injective→zvo,Ideal.kerLiftAlg_mk→Kv,Ideal.map→zE,Ideal.map_le_iff_le_comap→zo0,Ideal.map_map→Oc,Ideal.map_span→zc,Ideal.mem_map_of_mem→EP,Ideal.mem_span_singleton_self→Pf,Ideal.mem_sup_left→zKg,Ideal.quotientEquivAlg→zpY,Ideal.quotientKerAlgEquivOfSurjective→Qw,Ideal.quotientMap→Yo,Ideal.quotientMap_injective→zmq,Ideal.quotientMapₐ→zwL,Ideal.span→n5
open _root_ renaming Ideal.span_insert→zf9,Ideal.span_mono→Pr,Ideal.span_singleton_le_iff_mem→ In,Ideal.subset_span→sI,Insert.insert→sS,IntermediateField.adjoin→NY,Irreducible→ze,IsAlgClosed→G8,IsDomain→HZ,IsFractionRing.injective→z7,IsLocalRing.ResidueField→G2,IsLocalRing.maximalIdeal→zR,IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing→ztC,IsLocalization→RD,IsLocalization.AtPrime.under_maximalIdeal→znW,IsLocalization.Away.algebraMap_isUnit→Ze,IsLocalization.Away.invSelf→Un,IsLocalization.Away.lift→ztx,IsLocalization.Away.lift_eq→Ts,IsLocalization.algebraMap_mem_map_algebraMap_iff→Te,IsLocalization.exists_mk'_eq→zcf,IsLocalization.isPrime_of_isPrime_disjoint→VH,IsLocalization.minimalPrimes_map→zMt,IsLocalization.mk'→zzm,IsLocalization.mk'_spec→zOg,IsLocalization.ringHom_ext→zuW,IsScalarTower→yl,IsScalarTower.algebraMap_apply→zg,IsScalarTower.algebraMap_eq→S2,IsScalarTower.of_algebraMap_eq→zsL,IsScalarTower.toAlgHom→zE2,IsUnit→qU,LinearIndependent→X8,LinearMap.congr_fun→Zg,LinearMap.finrank_range_of_inj→XJ,LinearMap.mulLeft→XB,Localization.AtPrime→C9,Localization.AtPrime.map_eq_maximalIdeal→zRt,Localization.Away→LQ,MeasurableSet→yJ,Module.Finite→qm,Module.Flat→G6,Module.finrank→pz,Module.length→u8,Module.length_eq_finrank→Yc,MulZeroClass.mul_zero→p9,MvPolynomial→lz,MvPolynomial.C→pQ
open _root_ renaming MvPolynomial.IsPrime.vanishingIdeal_zeroLocus→QL,MvPolynomial.X→lI,MvPolynomial.X_pow_eq_monomial→zp9,MvPolynomial.aeval→ oy,MvPolynomial.aeval_X→wY,MvPolynomial.aeval_eq_eval→x7,MvPolynomial.affineDegree→uJ,MvPolynomial.affineHilbertPolynomial→p7,MvPolynomial.algHom_ext→Dv,MvPolynomial.algebraMap_def→WX,MvPolynomial.algebraMap_eq→F9,MvPolynomial.algebraMvPolynomial→Zf,MvPolynomial.algebraTensorAlgEquiv→Wm,MvPolynomial.basisMonomials→FU,MvPolynomial.coeff_C→zG0,MvPolynomial.coeff_monomial→ IT,MvPolynomial.coeff_mul_X'→X4,MvPolynomial.coeff_sum→NX,MvPolynomial.degreeOf_def→Zi,MvPolynomial.eval→nX,MvPolynomial.eval_C→Fa,MvPolynomial.eval_X→xm,MvPolynomial.eval_map→NI,MvPolynomial.eval₂→SD,MvPolynomial.eventually_eval_affineHilbertPolynomial→zaL,MvPolynomial.ext→Kl,MvPolynomial.hom_eval₂→zUe,MvPolynomial.induction_on→JM,MvPolynomial.isLocalization→zEY,MvPolynomial.isWeightedHomogeneous_monomial→UZ,MvPolynomial.map→ ox,MvPolynomial.map_eval→WW,MvPolynomial.map_injective→RC,MvPolynomial.mem_vanishingIdeal_iff→Ok,MvPolynomial.mem_vanishingIdeal_singleton_iff→v9,MvPolynomial.monomial→ ov,MvPolynomial.monomial_mul_monomial→Kp,MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective→zGE,MvPolynomial.optionEquivLeft→G7,MvPolynomial.pderiv→ oZ,MvPolynomial.pderiv_mul→Qy,MvPolynomial.quotientDegreeLE→zf,MvPolynomial.rename→p6,MvPolynomial.renameEquiv_apply→Ob,MvPolynomial.ringHom_ext→Mw,MvPolynomial.totalDegree_C→UY,MvPolynomial.totalDegree_X→RJ,MvPolynomial.totalDegree_finsetSum_le→SM
open _root_ renaming MvPolynomial.totalDegree_mul→yU,MvPolynomial.totalDegree_sub_C_le→ZJ,MvPolynomial.trdeg_of_isDomain→zUx,MvPolynomial.vanishingIdeal→uh,MvPolynomial.weightedHomogeneousComponent→yQ,MvPolynomial.weightedHomogeneousComponent_eq_self→zfp,MvPolynomial.weightedHomogeneousComponent_mem→zbF,MvPolynomial.weightedHomogeneousComponent_of_mem→Zt,MvPolynomial.zeroLocus→qM,Nat.add_le_add→Aa,Nat.cast_add→Pk,Nat.cast_mul→ IU,Nat.cast_nonneg→NW,Nat.cast_sub→Vl,Nat.choose_one_right→zk4,Nat.le_add_right→JW,Nat.lt_succ_of_le→PD,Nat.mul_le_mul_left→Kc,Nat.mul_le_mul_right→Hw,Nat.sub_add_cancel→z8,Nat.zero_le→v8,Option→zi,Pi.add_apply→Av,Pi.single→vZ,Pi.single_apply→RP,Pi.single_eq_of_ne→C5,Pi.smul_apply→PM,Polynomial→ oz,Polynomial.C→ oY,Polynomial.C_eq_natCast→Np,Polynomial.C_injective→VC,Polynomial.X→pL,Polynomial.X_dvd_iff→zIa,Polynomial.as_sum_range'→Vs,Polynomial.coeff_map→Eg,Polynomial.coeff_zero→KH,Polynomial.coeff_zero_eq_eval_zero→zTt,Polynomial.derivative→mD,Polynomial.derivative_mul→Fz,Polynomial.evalRingHom→y5,Polynomial.eval_C→FR,Polynomial.eval_map→zhI,Polynomial.eval₂RingHom→WD,Polynomial.hasseDeriv→p5,Polynomial.hasseDeriv_map→NZ,Polynomial.mapRingHom→MO,Polynomial.map_monomial→zA0,Polynomial.map_sum→zWf
open _root_ renaming Polynomial.monomial→vl,Polynomial.natDegree_taylor→SC,Polynomial.ringHom_ext→Pv,Polynomial.taylor→xL,Polynomial.taylor_coeff→SW,Polynomial.taylor_taylor→Yi,Polynomial.taylor_zero→z9k,RingHom.comp_apply→Gn,RingHom.congr_fun→Gi,RingHom.ext→Ef,RingHom.injective→Xx,RingHom.ker→ oK,RingHom.ker_isPrime→zgL,RingHom.mem_ker→zS,Set.Subset.antisymm→G5,Set.add_subset_add→zgS,Set.eq_univ_of_forall→zps,Set.image_image→Sv,Set.mem_insert_iff→Sd,Set.mem_preimage→SU,Set.mem_range_self→zWL,Set.mem_singleton_iff→Ww,Set.range→qJ,Set.range_comp'→Xp,Set.univ→z9,Submodule→zd,Submodule.map_mono→zzl,Submodule.mem_top→PA,Submodule.span→Re,Submodule.sum_mem→Wl,Submonoid.powers→LO,Subtype.ext→vG,Subtype.val→XG,Transcendental→VO,TrivSqZeroExt.ext→Gk,add_comm→LR,add_neg_cancel→OJ,add_nonneg→SL,charP_of_injective_ringHom→vw,congrArg→ oj,congrFun→wR,convexHull→xW,convexHull_min→Mk,convexHull_mono→Ml,convex_convexHull→WY,div_mul_cancel₀→TH
open _root_ renaming faithfulSMul_iff_algebraMap_injective→zSO,finSuccEquivLast→wA,inferInstance→xu,le_antisymm→yL,le_rfl→t9,map_add→pG,map_mul→lJ,map_natCast→zh,map_ne_zero_iff→Xg,map_neg→ Il,map_ofNat→uW,map_one→vk,map_pow→t7,map_prod→Lf,map_smul→KA,map_sub→qx,map_sum→t5,map_zero→ oq,measurableSet_Icc→MK,measurableSet_le→C4,measurable_const→Gj,measurable_pi_apply→Nj,mul_add→GF,mul_assoc→qy,mul_comm→uz,mul_le_mul_of_nonneg_left→qz,mul_ne_zero→FK,mul_nonneg→Et,mul_one→Dw,nonZeroDivisors→GY,not_le_of_gt→G4,nsmul_eq_mul→Mj,one_mul→t6,pow_ne_zero→Du,pow_succ→GB,smul_eq_mul→G9,sub_eq_zero→Ar,sub_self→Ea,sub_zero→Gr,subset_convexHull→VS,subsingleton_iff_forall_eq→zAZ,succ_nsmul→J4,trdeg_add_eq→Pj,zero_add→wB
set_option autoImplicit true
section
namespace oR
noncomputable section
open DdK1 aR Polynomial
open scoped BigOperators
end
end oR
end
section
namespace we
noncomputable section
open DdK1 aR oR Polynomial
open scoped BigOperators
end
end we
end
section
namespace we
noncomputable section
open DdK1 aR oR Polynomial
open scoped BigOperators
end
end we
end
section
namespace yz
noncomputable section
open aR oR we MvPolynomial
open scoped BigOperators Pointwise
end
end yz
end
section
namespace yz
noncomputable section
open aR oR we MvPolynomial
open scoped BigOperators
end
end yz
end
section
namespace zP
noncomputable section
open aR oR we yz MvPolynomial
open scoped Pointwise
end
end zP
end
section
namespace zP
noncomputable section
open aR we yz MvPolynomial
end
end zP
end
section
namespace yz
noncomputable section
open aR oR we MvPolynomial
open scoped BigOperators Pointwise
private theorem dsq {k σ:Type} [lV k] [vj σ] (x :σ→k) :
  uJ (uh k {x})=1 := by
 have hker :uh k {x} = oK (oy x :lz σ k →ₐ[k] k) := by
  ext p
  rw [zS ,v9]
 rw [hker]
 have hs :t8 (oy x :lz σ k →ₐ[k] k) :=
  fun b=>⟨C b,by simp⟩
 let e := Qw hs
 let:=Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
 rw [affineDegree_eq_finrank,e.toLinearEquiv.finrank_eq,Module.finrank_self,Nat.cast_one]
theorem bK6 {k σ τ:Type} [lV k] [vj σ] [vj τ]
    (A:Set (σ→k)) (I:c9 (lz σ k)) (hI:I=uh k A)
    (hprime :I.IsPrime) (hdim: (p7 I).natDegree=1)
    (hone :1≤uJ I) (D:lz σ k) (N :τ→lz σ k)
    (hD:D.totalDegree≤1) (hN : ∀ i,(N i).totalDegree≤1)
    (hnonzero : ∀ x∈A,eval x D ≠0) :
    ∃ Q:c9 (lz τ k),Q.IsPrime∧(p7 Q).natDegree≤1 ∧
      uJ Q≤uJ I ∧
      ∀ x∈A,(fun i=>eval x (N i)/eval x D)∈qM k Q:= by
  have hA:A.Nonempty := by
    by_contra! h
    exact hprime.ne_top (by rw [hI,h,vanishingIdeal_empty])
  obtain ⟨x₀,hx₀⟩:=hA
  let e :lz σ k →ₐ[k] (A→k) :=Kz fun x=>oy x.val
  have he :I=oK e := by
    ext p
    rw [hI,Ok,zS ,_root_.funext_iff]
    exact ⟨fun h x=>h x.val x.property,fun h x hx=>h ⟨x,hx⟩⟩
  clear hI
  subst I
  let I:=oK e
  let:I.IsPrime :=hprime
  change (p7 I).natDegree=1 at hdim
  change 1≤uJ I at hone
  let R:=lz σ k ⧸ I
  let j:R →ₐ[k] (A→k) :=TZ e
  have hj:qG j:=zvo e
  let dr :R:=nI I D
  let d:A→k :=e D
  have hjd:j dr=d:=rfl
  have hd:qU d:=Pi.isUnit_iff.mpr fun x=>isUnit_iff_ne_zero.mpr (hnonzero _ x.property)
  let y (i:τ) (x :A) :k :=eval x.val (N i)/eval x.val D
  let φ:lz τ k →ₐ[k] (A→k) :=oy y
  let Q:=oK φ
  have hφ (p:lz τ k) (x :A) :
      φ p x=oy (fun i=>y i x) p:= by
    let π:=Pi.evalAlgHom k (fun _:A=>k) x
    have h:π.comp φ=oy (fun i=>y i x) := by
      apply Dv
      intro i
      simp [φ,π]
    exact Nr h p
  have hy (i:τ) :d*y i=e (N i) := by
    ext x
    change eval x.val D *(eval x.val (N i)/eval x.val D)=eval x.val (N i)
    rw [uz ,TH _ (hnonzero _ x.property)]
  let V (m:ℕ) :zd k (A→k) :=(zf I m).map j.toLinearMap
  let W (m:ℕ) :zd k (A→k) :=(V m).comap (XB k (d^m))
  have hW (m:ℕ) (z :A→k) :
      z∈W m ↔ ∃ r∈zf I m,j r=d^m*z := by
    simp only [W,V,Submodule.mem_comap,Submodule.mem_map,LinearMap.mulLeft_apply,
      FV]
    rfl
  have hdr_pow (n:ℕ) :dr^n∈zf I n:= by
    dsimp only [dr]
    rw [← t7]
    exact mk_mem_quotientDegreeLE ((totalDegree_pow _ _).trans (by simpa using Kc n hD))
  have hmono:Monotone W:= by
    intro m n hmn z hz
    obtain ⟨r,hr,heq⟩:=(hW _ _).mp hz
    refine (hW _ _).mpr ⟨dr^(n - m)*r,?_,?_⟩
    · simpa only [z8 hmn] using
        mul_mem_quotientDegreeLE (hdr_pow (n - m)) hr
    · rw [lJ,t7,hjd,heq,← qy ,← pow_add,z8 hmn]
  have hmul (i:τ) (m:ℕ) (z :A→k) (hz :z∈W m) :
      y i*z∈W (m+1) := by
    obtain ⟨r,hr,heq⟩:=(hW _ _).mp hz
    refine (hW _ _).mpr ⟨r* nI I (N i),
      mul_mem_quotientDegreeLE hr (mk_mem_quotientDegreeLE (hN i)),?_⟩
    rw [lJ,heq,Kv,GB,← hy]
    ring
  have hclear (p:lz τ k) (m:ℕ) (hp:p.totalDegree≤ m) :
      ∃ r∈zf I m,j r=d^m*φ p:= by
    have hz : (1 :A→k)∈W 0 :=
      (hW _ _).mpr ⟨1,one_mem_quotientDegreeLE I _,by simp⟩
    have h:=aeval_mem_of_forall_mul_mem y hmono hz hmul hp
    rw [t6] at h
    exact (hW _ _).mp h
  have hQ:Q.IsPrime := by
    apply Ideal.isPrime_iff.mpr
    constructor
    · intro htop
      have hz :φ 1=0:=RingHom.mem_ker.mp (show 1∈Q from htop ▸ PA)
      rw [vk] at hz
      exact one_ne_zero (wR hz ⟨x₀,hx₀⟩)
    · intro p q hpq
      have hz :=RingHom.mem_ker.mp hpq
      change φ (p*q)=0 at hz
      rw [lJ] at hz
      obtain ⟨r,_,hr⟩:=hclear p _ t9
      obtain ⟨s,_,hs⟩:=hclear q _ t9
      have hrs :r*s=0:=hj (by
        rw [lJ,hr,hs,oq]
        calc
          _=(d^p.totalDegree*d^q.totalDegree)*(φ p*φ q) := by ring
          _=0:= by rw [hz,p9])
      rcases mul_eq_zero.mp hrs with hr₀ | hs₀
      · left
        apply RingHom.mem_ker.mpr
        exact (hd.pow _).mul_left_cancel (by rw [← hr,hr₀,oq,p9])
      · right
        apply RingHom.mem_ker.mpr
        exact (hd.pow _).mul_left_cancel (by rw [← hs,hs₀,oq,p9])
  have hgrowth (m:ℕ) :affineHilbertFunction Q m≤affineHilbertFunction I m:= by
    let ι:=TZ φ
    have hm (a :zf Q m) :d^m*ι a.1∈V m:= by
      obtain ⟨p,hp,hp'⟩:=mem_quotientDegreeLE.mp a.2
      obtain ⟨r,hr,heq⟩:=hclear p m hp
      refine Submodule.mem_map.mpr ⟨r,hr,?_⟩
      rw [FV,← hp',Kv,heq]
    let l:zf Q m →ₗ[k] V m :=
      (((XB k (d^m)).comp ι.toLinearMap).domRestrict
        (zf Q m)).codRestrict (V m) hm
    have hl:qG l:= by
      intro a b hab
      have h:d^m*ι a.1=d^m*ι b.1 :=oj XG hab
      exact vG (zvo φ ((hd.pow _).mul_left_cancel h))
    exact (LinearMap.finrank_le_finrank_of_injective hl).trans (Submodule.finrank_map_le _ _)
  have hle : ∀ᶠ m:ℕ in Filter.atTop,
      (p7 Q).eval (m:ℚ)≤(p7 I).eval (m:ℚ) := by
    filter_upwards [zaL Q,
      zaL I] with m hq hi
    rw [hq,hi]
    exact_mod_cast hgrowth m
  obtain ⟨hdegree,hcoeff⟩:=Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg Q) hle
  have hcover (x :A) : (fun i=>y i x)∈qM k Q:= by
    intro p hp
    rw [← hφ p x,RingHom.mem_ker.mp hp]
    rfl
  refine ⟨Q,hQ,hdegree.trans_eq hdim,?_,fun x hx=>hcover ⟨x,hx⟩⟩
  by_cases heq : (p7 Q).natDegree=(p7 I).natDegree
  · rw [uJ,uJ,heq]
    exact qz (hcoeff heq) (NW _)
  · have hzero : (affineHilbertPolynomial Q).natDegree=0:= by omega
    let:=hQ
    let:=natDegree_affineHilbertPolynomial_eq_zero_iff.mp hzero
    have hmax :=Ideal.Quotient.maximal_of_isField Q (IsField.of_isDomain_of_finite k _)
    have hpoint :Q≤uh  k {(fun i=>y i ⟨x₀,hx₀⟩)} := by
      intro p hp
      exact (v9  _ _).mpr (hcover ⟨x₀,hx₀⟩ p hp)
    have hprime' : (uh  k {(fun i=>y i ⟨x₀,hx₀⟩)}).IsPrime :=xu
    rw [hmax.eq_of_le hprime'.ne_top hpoint,dsq]
    exact hone
end
end yz
end
section
namespace yz
noncomputable section
open aR oR we MvPolynomial
open scoped BigOperators
end
end yz
end
section
namespace zP
noncomputable section
open aR oR we yz MvPolynomial Filter MeasureTheory
open scoped BigOperators Pointwise Topology
end
end zP
end
section
namespace aaq
noncomputable section
open zP MvPolynomial
open scoped Pointwise
end
end aaq
end
section
namespace aaq
noncomputable section
open zP MvPolynomial
open scoped Pointwise
variable {A:Fin 4→aU Exponent}
end
end aaq
end
section
namespace aaq
noncomputable section
end
end aaq
end
section
namespace aeC
noncomputable section
open aR oR we Polynomial
open scoped BigOperators
end
end aeC
end
section
namespace aeC
noncomputable section
open aR oR we Polynomial
open scoped BigOperators
end
end aeC
end
section
namespace aaq
noncomputable section
open zP
variable {A:Fin 4→aU Exponent}
end
end aaq
end
section
namespace aA2
noncomputable section
open aR oR we
end
end aA2
end
section
namespace aeC
noncomputable section
open aR oR we Polynomial
open scoped BigOperators
end
end aeC
end
section
namespace aA2
noncomputable section
open aR oR we yz MvPolynomial
end
end aA2
end
section
namespace as3
noncomputable section
open zP aaq MvPolynomial
open scoped Pointwise
variable {A:Fin 4→aU Exponent}
end
end as3
end
section
namespace dm9
noncomputable section
open aR oR we yz MvPolynomial
open RingTheory.Sequence
open scoped Polynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial
end
end dm9
end
section
namespace Qp
open aR yz
end Qp
end
section
namespace Qp
noncomputable section
open aR yz MeasureTheory Set
end
end Qp
end
section
namespace as3
noncomputable section
open zP aaq MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {A:Fin 4→aU Exponent}
end
end as3
end
section
namespace abG
noncomputable section
open we yz zP MvPolynomial
end
end abG
end
section
namespace aA1
noncomputable section
open aR oR we Polynomial
open scoped BigOperators
end
end aA1
end
section
namespace aeC
noncomputable section
open aR oR we Polynomial
open scoped BigOperators
end
end aeC
end
section
namespace Qp
noncomputable section
open aR oR we yz MvPolynomial
open scoped BigOperators Pointwise
end
end Qp
end
section
namespace Qp
noncomputable section
open aR oR yz MeasureTheory
open scoped BigOperators Pointwise
end
end Qp
end
section
namespace aA1
noncomputable section
open aR oR Polynomial MvPolynomial
end
end aA1
end
section
namespace abG
noncomputable section
open MvPolynomial
open scoped nonZeroDivisors
section Branch
variable {L:Type} [lV L]
end Branch
section Rank
variable {L:Type} [lV L]
end Rank
section IsolatedPoints
open scoped Function
variable {L:Type} [lV L]
end IsolatedPoints
end
end abG
end
section
namespace bjy
noncomputable section
open aR oR we aeC Polynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial
end
end bjy
end
section
namespace aY0
noncomputable section
open aaq as3 MvPolynomial
end
end aY0
end
section
namespace ac0
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {k σ:Type} [lV k] [vj σ]
end
end ac0
end
section
namespace abG
noncomputable section
open we zP MvPolynomial
open scoped TensorProduct
end
end abG
end
section
namespace aA1
noncomputable section
open aR oR we Polynomial
open scoped BigOperators
end
end aA1
end
section
namespace ac0
noncomputable section
open MvPolynomial
open scoped BigOperators Function
variable {k σ:Type} [lV k] [vj σ]
end
end ac0
end
section
namespace ana
noncomputable section
open DdK1 aR oR Polynomial PolynomialDifferential
open scoped BigOperators nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
end
end ana
end
section
namespace aA2
noncomputable section
open aR oR we yz MvPolynomial
end
end aA2
end
section
namespace aeB
noncomputable section
open aR oR yz MeasureTheory
open scoped BigOperators Pointwise
end
end aeB
end
section
namespace ac0
noncomputable section
open aR oR we yz MvPolynomial
open scoped BigOperators Pointwise
end
end ac0
end
section
namespace aeB
noncomputable section
open yz MeasureTheory MvPolynomial
open scoped BigOperators Pointwise
end
end aeB
end
section
namespace aY0
noncomputable section
open as3 MvPolynomial
end
end aY0
end
section
namespace aA1
noncomputable section
open aR oR MvPolynomial
open scoped Polynomial
end
end aA1
end
section
set_option backward.isDefEq.respectTransparency false
namespace aA9
noncomputable section
open zP MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial
end
end aA9
end
section
namespace bRg
noncomputable section
open Algebra KaehlerDifferential MvPolynomial
open scoped BigOperators IntermediateField.algebraAdjoinAdjoin
end
end bRg
end
section
namespace aeB
noncomputable section
open aR oR yz Qp MeasureTheory Filter
open scoped BigOperators Pointwise Topology
end
end aeB
end
section
namespace bz3
noncomputable section
open aR oR MvPolynomial UniqueFactorizationMonoid
open scoped BigOperators Polynomial
end
end bz3
end
section
namespace abG
noncomputable section
open we yz zP MvPolynomial
end
end abG
end
section
namespace aFQ
noncomputable section
open aR oR we aeC Polynomial
end
end aFQ
end
section
namespace aF0
noncomputable section
open DdK1 aR cu Polynomial
open ana
end
end aF0
end
section
namespace cxS
noncomputable section
open we yz abG MvPolynomial IsLocalRing
open scoped TensorProduct
end
end cxS
end
section
namespace aFQ
noncomputable section
open aR oR we aeC Polynomial
open scoped BigOperators
end
end aFQ
end
section
namespace Mc
noncomputable section
open Polynomial Matrix
end
end Mc
end

end Merged_DdBG

-- merge9 module DdZ3EWiUc
section Merged_DdZ3EWiUc
set_option Elab.async false

-- merged module DdZgdIx1d
section Merged_DdZgdIx1d
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming AddCommGroup→vi,AdjoinRoot.algebraMap_eq'→zm,AdjoinRoot.mk→pQ,AdjoinRoot.mk_C→zi,AdjoinRoot.of→t7,Algebra→lI,Algebra.IsAlgebraic→v8,Algebra.TensorProduct.includeRight→t5,Algebra.TensorProduct.tensorQuotientEquiv→C9,Algebra.algebraMap→lz,Algebra.trdeg→ oy,CommRing→n5,DFunLike.congr_fun→pU,FaithfulSMul→wA,Field→c9,Finset→pz,Finset.le_sup→y5,Finset.sum_congr→uJ,Finset.sum_le_sum→th,FractionRing→ oD,Function.Injective→ oz,Function.Injective.isDomain→zc,Function.Surjective→Fa,Ideal→cy,Ideal.Quotient.eq_zero_iff_mem→vh,Ideal.Quotient.factor→vk,Ideal.Quotient.factor_mk→xI,Ideal.Quotient.factorₐ→z8,Ideal.Quotient.liftₐ→C5,Ideal.Quotient.mk→lJ,Ideal.Quotient.mk_surjective→u5,Ideal.Quotient.mkₐ→FQ,Ideal.map_map→xu,Ideal.mem_span_singleton_self→z9,Ideal.quotientEquivAlg→EP,Ideal.span→ oj,IntermediateField.adjoin→FR,Irreducible→nI,IsDomain→ oK,IsFractionRing→sI,IsFractionRing.lift_algebraMap→Et,IsFractionRing.map→pL,IsLocalRing.residue→vZ,IsLocalization.map_eq→qM,IsScalarTower→sH,IsScalarTower.algebraMap_apply→uh,IsScalarTower.of_algHom→Cy,IsScalarTower.of_algebraMap_eq→FK
open _root_ renaming LinearMap.finrank_range_of_inj→zR,LinearMap.ker→t8,LinearMap.mulLeft→zE,LinearMap.range→vG,Module.Finite→ ox,Module.Flat→zh,Module.Flat.lTensor_preserves_injective_linearMap→Dz,Module.finrank→ ov,MvPolynomial→aU,MvPolynomial.C→mD,MvPolynomial.X→nq,MvPolynomial.aeval→qy,MvPolynomial.affineDegree→uz,MvPolynomial.affineHilbertPolynomial→ oq,MvPolynomial.algebraTensorAlgEquiv→wB,MvPolynomial.algebraTensorAlgEquiv_tmul→vw,MvPolynomial.eval→qJ,MvPolynomial.eval₂Hom→ oZ,MvPolynomial.eval₂Hom_C→t3,MvPolynomial.eval₂Hom_X'→Fz,MvPolynomial.map→lV,MvPolynomial.mapAlgHom→Dw,MvPolynomial.map_C→wR,MvPolynomial.map_X→x7,MvPolynomial.mk_mem_quotientDegreeLE→zf,MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective→zk,MvPolynomial.quotientBidegreeLE→yJ,MvPolynomial.quotientDegreeLE→ oY,MvPolynomial.rename→Bf,MvPolynomial.restrictBidegree→t4,MvPolynomial.ringHom_ext→yU,MvPolynomial.support_map_subset→Ar,MvPolynomial.totalDegree_C→zg,MvPolynomial.totalDegree_finsetSum_le→Du,MvPolynomial.totalDegree_mul→ze,MvPolynomial.trdeg_of_isDomain→yQ,MvPolynomial.weightedHomogeneousComponent→uW,MvPolynomial.zeroLocus→qG,Nat.card_fin→yB,Option→nX,Option.some_ne_none→Ee,Polynomial→vj,Polynomial.C→pG,Polynomial.C_mul_X_pow_eq_monomial→Eg,Polynomial.X→qx,Polynomial.coe_eval₂RingHom→xW,Polynomial.coe_mapRingHom→sS,Polynomial.coeff_map→zS
open _root_ renaming Polynomial.eval_map_apply→Ea,Polynomial.eval₂_C→yo,Polynomial.induction_on'→Av,Polynomial.mapRingHom→t6,Polynomial.map_C→wY,Polynomial.map_injective→Df,Polynomial.map_map→EK,Polynomial.ringHom_ext→Aa,Polynomial.sylvester→zd,Polynomial.trdeg_of_isDomain→Au,RingHom.comp_apply→p6,RingHom.ext→xm,RingHom.ker→p7,RingHom.ker_isPrime→Ef,Submodule→u8,Subtype.ext→v9,Subtype.val_injective→FU,Sum.inr→p9,TensorProduct.AlgebraTensorModule.lTensor→yl,TensorProduct.inductionOn→z7,add_zero→p5,congrArg→qz,exists_finite_inj_algHom_of_fg→xL,faithfulSMul_iff_algebraMap_injective→vl,inferInstance→vH,injective_iff_map_eq_zero→C4,le_sup_left→yL,map_add→qU,map_mul→pC,smul_eq_mul→u9,trdeg_add_eq→qm,trdeg_eq_zero→t9,trdeg_le_of_injective→Dv
set_option autoImplicit true
section
namespace DQ
noncomputable section
open DdK1 cu Polynomial
open scoped BigOperators
end
end DQ
end
section
namespace Cu
noncomputable section
open DdK1 cu DQ
open scoped Polynomial BigOperators
end
end Cu
end
section
namespace Cu
noncomputable section
open DdK1 cu DQ
open scoped Polynomial BigOperators
end
end Cu
end
section
namespace ane
noncomputable section
open cu DQ MvPolynomial
end
end ane
end
section
namespace ane
noncomputable section
open cu DQ MvPolynomial
open scoped TensorProduct
end
end ane
end
section
namespace aqe
noncomputable section
open cu DQ MvPolynomial
end
end aqe
end
section
namespace aqe
noncomputable section
open cu DQ ane MvPolynomial
open scoped TensorProduct
end
end aqe
end
section
namespace aqe
noncomputable section
open MvPolynomial
end
end aqe
end
section
namespace MN
noncomputable section
open DdK1 cu Polynomial
open scoped BigOperators
end
end MN
end
section
namespace MN
noncomputable section
open Polynomial Finset DdK1 ProximityPrize.Benchmark
open scoped BigOperators
theorem aDW {α ι:Type*} [DecidableEq α] [DecidableEq ι]
    (marks :pz α) (nodes :pz ι) (B:α→pz ι) (x t cap:ℕ)
    (hB : ∀ a∈marks,B a⊆nodes∧(B a).card=x)
    (hpair : ∀ a∈marks,∀ b∈marks,a≠b→(B a∩B b).card≤t)
    (hocc : ∀ i∈nodes,(marks.filter fun a=>i∈B a).card≤ cap) :
    (marks.card*x)^2≤nodes.card*(marks.card*(x+(marks.card - 1)*t)) ∧
      marks.card*x≤nodes.card*cap:= by
  classical
  let occ (i:ι) :=(marks.filter fun a=>i∈B a).card
  have section_eq (V:pz ι) (hV:V⊆nodes) :
      (nodes.filter fun i=>i∈V)=V:= by
    ext i
    exact mem_filter.trans ⟨And.right,fun hi=>⟨hV hi,hi⟩⟩
  have first : ∑ i∈nodes,occ i=marks.card*x := by
    calc
      _ = ∑ a∈marks,(B a).card:= by
        simp only [occ,card_filter]
        rw [sum_comm]
        refine uJ rfl fun a ha => ?_
        rw [sum_boole,Nat.cast_id,section_eq _ (hB a ha).1]
      _ = _:= by rw [uJ rfl (fun a ha=>(hB a ha).2),sum_const,u9]
  have second : ∑ i∈nodes,occ i^2 =
      ∑ a∈marks,∑ b∈marks,(B a∩B b).card:= by
    simp only [occ,sq,card_filter]
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    refine uJ rfl fun a ha => ?_
    rw [sum_comm]
    refine uJ rfl fun b _ => ?_
    have identity (i:ι) :
        (if i∈B a then 1 else 0:ℕ)*(if i∈B b then 1 else 0) =
          if i∈B a∩B b then 1 else 0:= by
      by_cases h₁:i∈B a <;> by_cases h₂:i∈B b <;> simp [h₁,h₂]
    simp_rw [identity]
    rw [sum_boole,Nat.cast_id,section_eq _ (inter_subset_left.trans (hB a ha).1)]
  have row (a :α) (ha :a∈marks) :
      ∑ b∈marks,(B a∩B b).card≤x+(marks.card - 1)*t:= by
    rw [← add_sum_erase marks _ ha,inter_self,(hB a ha).2]
    refine Nat.add_le_add_left ?_ _
    calc
      _ ≤ ∑ b∈marks.erase a,t:=th fun b hb =>
        hpair a ha b (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm
      _ = _:= by rw [sum_const,card_erase_of_mem ha,u9]
  have second_le : ∑ i∈nodes,occ i^2≤ marks.card*(x+(marks.card - 1)*t) := by
    rw [second]
    exact (th row).trans_eq (by rw [sum_const,u9])
  have cs :=sq_sum_le_card_mul_sum_sq (s :=nodes) (f :=occ)
  rw [first] at cs
  refine ⟨cs.trans (Nat.mul_le_mul_left _ second_le),?_⟩
  rw [← first,← u9,← sum_const]
  exact th hocc
end
end MN
end
section
namespace DQ
noncomputable section
open DdK1 cu Polynomial MvPolynomial Finset
open scoped BigOperators
end
end DQ
end
section
namespace Cu
noncomputable section
open DdK1 cu DQ
open scoped Polynomial
end
end Cu
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace aiO
noncomputable section
open DdK1 cu DQ Cu
open scoped Polynomial
open scoped TensorProduct
end
end aiO
end
section
set_option maxHeartbeats 800000
namespace aiO
noncomputable section
open DdK1 cu DQ Cu
open scoped Polynomial
end
end aiO
end
section
namespace XW
noncomputable section
open cu DQ Cu
open scoped BigOperators Polynomial
end
end XW
end
section
namespace XW
noncomputable section
open Algebra MvPolynomial cu DQ Cu
open scoped Polynomial
end
end XW
end
section
namespace XW
noncomputable section
open MvPolynomial
variable {k σ:Type*} [c9 k]
variable [Finite σ]
end
end XW
end
section
namespace UI
noncomputable section
open DdK1 cu DQ Cu
open scoped Polynomial
end
end UI
end
section
namespace aiO
noncomputable section
open DdK1 cu DQ Cu
open scoped TensorProduct
end
end aiO
end
section
namespace aiN
noncomputable section
open cu DQ Cu UI
open scoped Polynomial
end
end aiN
end
section
namespace akS
noncomputable section
open cu Cu MvPolynomial
open scoped TensorProduct
variable {F A:Type} [c9 F] [n5 A] [lI F A]
end
end akS
end
section
set_option maxHeartbeats 2000000
namespace aiO
noncomputable section
open DdK1 cu DQ Cu
end
end aiO
end

end Merged_DdZgdIx1d

-- merged module DdZ3EWiUc
section Merged_DdZ3EWiUc
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open _root_ renaming AddCommGroup→vj,AddMonoidAlgebra.single→t9,AddMonoidAlgebra.single_mul_single→Av,AlgEquiv.apply_symm_apply→qy,AlgHom.coe_ringHom_injective→G7,AlgHom.commutes→yo,AlgHom.id→wB,Algebra→c9,Algebra.IsAlgebraic→GB,Algebra.TensorProduct.cancelBaseChange→GR,Algebra.TensorProduct.comm→yJ,Algebra.TensorProduct.comm_tmul→G5,Algebra.TensorProduct.includeRight→Gn,Algebra.TensorProduct.lift_tmul→Cy,Algebra.TensorProduct.map→zm,Algebra.TensorProduct.tmul_mul_tmul→zi,Algebra.algebraMap→aU,Algebra.ofId→yB,AlgebraicIndependent→zg,CommRing→n5,DFunLike.congr_fun→zh,Field→mD,Finset.mem_image_of_mem→Fz,Finset.mem_singleton→Et,Finset.mem_univ→yU,Finset.smul_sum→wA,Finset.sum_congr→uz,Finsupp.comapDomain_sumElim_comapDomain→G0,Finsupp.optionElim_some→FV,Finsupp.single→zf,Finsupp.weight→ oY,Finsupp.weight_apply→Du,Finsupp.weight_eq_sum→Aa,Fintype.sum_option→z7,Fintype.sum_sum_type→Gk,Fintype.univ_bool→Ef,Function.Injective→sS,Function.Surjective→G2,Function.iterate_succ_apply'→EK,Ideal→ oD,Ideal.Quotient.eq_zero_iff_mem→Ar,Ideal.Quotient.mk→ ox,Ideal.Quotient.mkₐ→G9,Ideal.map_map→wY,Ideal.mem_span_singleton_sup→Gr,Ideal.span→t3
open _root_ renaming IsAlgebraic→zS,IsDomain→th,IsFractionRing→t4,IsFractionRing.injective→wR,IsLocalization→uh,IsLocalization.mk'_mem_map_algebraMap_iff→Fa,IsLocalization.mul_mk'_eq_mk'_of_mul→FK,IsScalarTower→vh,IsScalarTower.algebraMap_apply→Dz,IsScalarTower.of_algebraMap_eq→u9,IsScalarTower.toAlgHom→vk,LinearMap.finrank_le_finrank_of_surjective→G6,Module.Finite→ oZ,Module.Finite.equiv→y5,Module.Finite.of_surjective→Ea,Module.finBasis→xL,Module.finrank→pG,MvPolynomial→lJ,MvPolynomial.C→nq,MvPolynomial.X→cy,MvPolynomial.affineHilbertPolynomial→vl,MvPolynomial.algebraMap_eq→t7,MvPolynomial.algebraMvPolynomial→Bf,MvPolynomial.algebraTensorAlgEquiv→u5,MvPolynomial.algebraTensorAlgEquiv_tmul→FR,MvPolynomial.coeff_weightedHomogeneousComponent→Eg,MvPolynomial.commAlgEquiv→t5,MvPolynomial.eval→qz,MvPolynomial.eval₂Hom_C→vH,MvPolynomial.eval₂Hom_X'→G4,MvPolynomial.induction_on'→EP,MvPolynomial.isLocalization→Dw,MvPolynomial.isWeightedHomogeneous_X→zk,MvPolynomial.map→lI,MvPolynomial.map_X→qm,MvPolynomial.map_map→C4,MvPolynomial.mem_restrictBidegree→qG,MvPolynomial.mem_restrictBidegree_iff_weightedTotalDegree_le→Au,MvPolynomial.mem_support_iff→G8,MvPolynomial.monomial→ oj,MvPolynomial.monomial_add_single→xu,MvPolynomial.mul_mem_restrictBidegree→pL,MvPolynomial.optionEquivLeft→u8,MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero→G3,MvPolynomial.quotientBidegreeLE→vG,MvPolynomial.renameEquiv_apply→z8,MvPolynomial.restrictBidegree→sH,MvPolynomial.ringHom_ext→v8
open _root_ renaming MvPolynomial.smul_eq_C_mul→GF,MvPolynomial.support_X→Dv,MvPolynomial.support_map_subset→C9,MvPolynomial.weightedHomogeneousComponent→uJ,MvPolynomial.weightedTotalDegree_pderiv_le_sub→F9,Nat.add_comm→p5,Nat.add_left_comm→FU,Nat.add_sub_of_le→G1,Nat.eq_zero_of_le_zero→Gj,Nat.mul_le_mul_left→Df,Nat.sub_le_sub_right→Ee,Nat.zero_add→uW,Option→lV,Polynomial→ oq,Polynomial.C→ ov,Polynomial.X→pQ,Polynomial.aeval→ oy,Polynomial.aeval_C→xI,Polynomial.aeval_X→zE,Polynomial.degreeLT→xm,Polynomial.derivative_map→FQ,Polynomial.eval_map→ze,Polynomial.le_natDegree_of_ne_zero→Gi,Polynomial.map→x7,Polynomial.ringHom_ext→C5,Prod.mk_add_mk→yL,Prod.snd_sum→zc,RingHom.congr_fun→t8,RingHom.ext→vi,Set.range→p9,Submodule.span→vw,Submodule.subset_span→xW,Submodule.sum_mem→GY,Submonoid→v9,Submonoid.powers→yQ,Subsingleton.elim→yl,congrArg→ oz,inferInstance→vZ,map_add→pC,map_mul→nI,map_ne_zero_iff→zR,map_one→pU,map_pow→sI,map_sub→p7,map_sum→pz,map_zero→ oK
open _root_ renaming mul_assoc→qJ,mul_comm→qx,mul_one→qM,nonZeroDivisors→zd,nonZeroDivisors.ne_zero→z9,one_mul→p6
set_option autoImplicit true
section
namespace aqf
noncomputable section
open DQ ane
end
end aqf
end
section
namespace aR1
noncomputable section
open akS
open scoped Polynomial TensorProduct
variable {F A:Type} [mD F] [n5 A] [c9 F A]
end
end aR1
end
section
namespace czC
noncomputable section
open cu DQ ane aqf MvPolynomial
open scoped BigOperators TensorProduct
end
end czC
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace czy
open aiO
open scoped TensorProduct
noncomputable section
end
end czy
end
section
namespace vq
noncomputable section
open DdK1 cu MN MvPolynomial
open scoped Polynomial BigOperators
end
end vq
end
section
namespace aZa
noncomputable section
open DdK1 cu DQ vq MvPolynomial
open scoped Polynomial
variable {n:ℕ}
end
end aZa
end
section
namespace czx
open aiO
open scoped TensorProduct nonZeroDivisors
noncomputable section
set_option backward.isDefEq.respectTransparency false
end
end czx
end
section
namespace czr
noncomputable section
open cu Cu
open MvPolynomial
variable (C₀:sQ)
end
end czr
end
section
namespace MN
noncomputable section
open Finset DdK1 MvPolynomial
open scoped BigOperators Polynomial
theorem aM6 {k σ:Type*} [mD k] [Finite σ]
  (P:oD (lJ σ k)) (hP:P.IsPrime)
  (hdim: (vl P).natDegree=1) :
  ∃ δ:ℕ,0<δ∧affineDegree P=(δ:ℚ) := by
 let H :=vl P
 have hlin:H=ov (H.coeff 0)+Polynomial.C (H.coeff 1)*Polynomial.X:= by
  have hH :H.natDegree<2 := by change (vl P).natDegree<2; omega
  simpa [Finset.sum_range_succ] using H.as_sum_range_C_mul_X_pow' hH
 have evalH (u:ℚ) :H.eval u=H.coeff 0+H.coeff 1*u:= by
  conv_lhs=>rw [hlin]
  simp
 obtain ⟨N,hN⟩:=exists_eval_affineHilbertPolynomial P
 let m:=affineHilbertFunction P (N+1)
 let n:=affineHilbertFunction P N
 have hdiff :affineDegree P=(m:ℚ)-(n:ℚ) := by
  rw [affineDegree,hdim,Nat.factorial_one,Nat.cast_one,p6,Polynomial.leadingCoeff,hdim]
  dsimp only [m,n]
  rw [← hN (N+1) (by omega),← hN N le_rfl]
  change H.coeff 1=H.eval ((N+1 :ℕ) :ℚ) - H.eval (N :ℚ)
  rw [evalH,evalH,Nat.cast_add,Nat.cast_one]
  ring
 have hmn:n< m:= by
  have hpos :=affineDegree_pos hP.ne_top
  rw [hdiff] at hpos
  exact_mod_cast sub_pos.mp hpos
 exact ⟨m-n,Nat.sub_pos_of_lt hmn,hdiff.trans (Nat.cast_sub hmn.le).symm⟩
end
end MN
end
section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace czB
noncomputable section
open cu DQ aqf MvPolynomial
end
end czB
end
section
namespace aZa
noncomputable section
open DdK1 cu DQ MvPolynomial
open scoped Polynomial BigOperators
variable {n:ℕ}
end
end aZa
end
section
namespace aqe
noncomputable section
open cu DQ ane MvPolynomial
end
end aqe
end
section
namespace vq
noncomputable section
open cu MN MvPolynomial
end
end vq
end
section
namespace czA
noncomputable section
open cu DQ aqe MvPolynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial Polynomial.algebra
end
end czA
end
section
namespace czz
noncomputable section
open aqe MvPolynomial
variable {n:ℕ} {k :Type} [mD k]
variable (I:oD (lJ (lV (Fin n)) k))
end
end czz
end
section
namespace baF
noncomputable section
open DdK1 cu MN MvPolynomial
open scoped Polynomial
end
end baF
end
section
namespace aR1
open DQ Cu akS
open scoped Polynomial
end aR1
end

end Merged_DdZ3EWiUc

end Merged_DdZ3EWiUc

-- merge9 module DdA3
section Merged_DdA3
set_option Elab.async false

-- merged module DdA2
section Merged_DdA2
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming AlgHom.coe_toRingHom→zlv,AlgHom.toRingHom_eq_coe→ziQ,Algebra→yU,Algebra.algebraMap→cy,Algebra.algebraMap_self_apply→zEi,Algebra.smul_def→Oc,CharP.cast_eq_zero_iff→zX2,CommRing→qJ,DFunLike.congr_fun→Ze,DecidableEq→t7,Disjoint→Mj,Field→zc,Filter→Df,Filter.atTop→pG,Filter.eventually_ge_atTop→ZJ,Fin.castSucc→uz,Fin.last→pC,Fin.lastCases→G0,Fin.range_fin_succ→Aa,Fin.sum_univ_eq_sum_range→Ok,Fin.sum_univ_four→zmM,Finite→qy,Finset→nI,Finset.add_sum_erase→zT2,Finset.card_univ→S1,Finset.finite_toSet→WD,Finset.induction_on→Kl,Finset.le_sup→WX,Finset.mem_filter→zO0,Finset.mem_insert_of_mem→ IU,Finset.mem_insert_self→Kc,Finset.mem_univ→vk,Finset.mul_sum→ze,Finset.prod_congr→Dz,Finset.prod_insert→zqX,Finset.range→p7,Finset.single_le_sum→Pc,Finset.sum_add_distrib→zfW,Finset.sum_apply→Zh,Finset.sum_attach→zKD,Finset.sum_congr→qx,Finset.sum_const→Mw,Finset.sum_filter→Np,Finset.sum_insert→Mk,Finset.sum_le_sum→uW
open _root_ renaming Finset.sum_nonneg→zlo,Finset.sum_subset→Wl,Finset.sup_le→X4,Finset.univ→Kv,Finsupp.add_apply→Dv,Finsupp.degree_eq_sum→zFi,Finsupp.filter_apply→zfF,Finsupp.finsetSum_apply→Xu,Finsupp.induction_linear→FK,Finsupp.single→Pk,Finsupp.single_apply→EK,Finsupp.smul_single_one→zrt,Finsupp.tsub_apply→VH,Finsupp.weight→ oy,Finsupp.weight_apply→SW,Finsupp.weight_eq_sum→Fz,Finsupp.weight_single→qG,Finsupp.weight_sub_single_add→Zg,Fintype→ oK,Fintype.card_fin→Pj,Fintype.equivFin→G8,Fintype.ofFinite→Gk,FractionRing→t5,Function.Injective→p9,Function.Surjective→vh,Function.comp_apply→Sd,Function.update→Wm,Ideal→aU,Ideal.IsPrime.comap→zm,Ideal.Quotient.eq_zero_iff_mem→G7,Ideal.Quotient.factorₐ→z5F,Ideal.Quotient.liftₐ→zTA,Ideal.Quotient.mk→mD,Ideal.Quotient.mk_surjective→Et,Ideal.Quotient.mkₐ→Fa,Ideal.comap_comap→Pf,Ideal.comap_isPrime→zG1,Ideal.comap_map_of_bijective→zFA,Ideal.comap_map_of_surjective→zEk,Ideal.comap_mono→Vl,Ideal.coprime_of_no_prime_ge→zQx,Ideal.height_add_one_le_of_lt_of_isPrime→zSK,Ideal.isPrime_map_of_isLocalizationAtPrime→zlD,Ideal.map_isPrime_of_surjective→TI,Ideal.map_map→zf,Ideal.map_span→y5,Ideal.mem_homogeneousCore_of_homogeneous_of_mem→zFp,Ideal.mem_map_of_mem→zh
open _root_ renaming Ideal.mem_span_singleton_self→vH,Ideal.mk_ker→Pr,Ideal.mul_mem_right→zx6,Ideal.mul_top→FU,Ideal.ofList→zE,Ideal.ofList_cons→z2L,Ideal.ofList_singleton→N0,Ideal.primesOver→TZ,Ideal.ringKrullDim_quotient_succ_le_of_lt→X8,Ideal.smul_eq_mul→FV,Ideal.span→lJ,Ideal.span_insert→OJ,Ideal.span_singleton_le_iff_mem→G3,Ideal.span_singleton_prime→zw5,Ideal.subset_span→ Il,Ideal.toIdeal_homogeneousCore_le→zFP,Insert.insert→t8,Irreducible→Sv,IsCoprime→xI,IsDomain→G2,IsFractionRing.injective→xL,IsLeftCancelMulZero.mul_left_cancel_of_ne_zero→zUH,IsLocalRing→PM,IsLocalRing.maximalIdeal→ oD,IsLocalRing.maximalIdeal.isMaximal→zHl,IsLocalization.AtPrime.isUnit_to_map_iff→z7L,IsLocalization.AtPrime.map_eq_maximalIdeal→zNE,IsLocalization.AtPrime.to_map_mem_maximal_iff→zRt,IsLocalization.algebraMap_mem_map_algebraMap_iff→zZS,IsLocalization.exists_mk'_eq→zcf,IsLocalization.isPrime_of_isPrime_disjoint→PD,IsLocalization.lift→QL,IsLocalization.lift_eq→NZ,IsLocalization.map_units→z0j,IsLocalization.mk'→zzm,IsLocalization.mk'_spec→zOg,IsLocalization.orderEmbedding→zRW,IsLocalization.ringHom_ext→zuW,IsLocalization.under_map_of_isPrime_disjoint→ztT,IsNoetherianRing→MS,IsSMulRegular→wY,IsScalarTower.algebraMap_eq→zYY,IsScalarTower.of_algebraMap_eq→zsL,IsUnit→vl,LinearEquiv.ofBijective→zD9,LinearMap.ker→uJ,LinearMap.mem_ker→Kz
open _root_ renaming LinearMap.range→Dw,LinearMap.range_domRestrict→zyK,LinearOrder.lift'→zEZ,Localization.AtPrime→Au,Localization.localRingHom_to_map→zMs,Module.Finite→Hw,Module.finrank→G1,Module.finrank_eq_nat_card_basis→zUF,Module.finrank_eq_zero_of_subsingleton→z6g,Module.length→qm,Module.length_eq_add_of_exact→ziu,Module.length_eq_finrank→z1C,Module.length_le_of_injective→zdt,Module.length_le_of_surjective→VS,ModuleCat.of→Kh,MonomialOrder→FR,MonomialOrder.degLex→zwf,MvPolynomial→nX,MvPolynomial.C→nq,MvPolynomial.IsWeightedHomogeneous.mul→JK,MvPolynomial.X→lV,MvPolynomial.affineHilbertFunction→Qy,MvPolynomial.affineHilbertPolynomial→yl,MvPolynomial.algHom_ext→Zf,MvPolynomial.basisRestrictSupport→zzc,MvPolynomial.coeff_eq_zero_of_totalDegree_lt→Xp,MvPolynomial.eval→p5,MvPolynomial.eval_C→FQ,MvPolynomial.eval_X→Gr,MvPolynomial.eval₂→z8,MvPolynomial.eval₂Hom→yB,MvPolynomial.eval₂Hom_C→NW,MvPolynomial.eval₂Hom_X'→Lf,MvPolynomial.eval₂_eq→zMm,MvPolynomial.eventually_eval_affineHilbertPolynomial→zaM,MvPolynomial.hom_eval₂→zUe,MvPolynomial.homogeneousComponent→zyc,MvPolynomial.isWeightedHomogeneous_X→Zi,MvPolynomial.le_weightedTotalDegree→z6P,MvPolynomial.map→t3,MvPolynomial.map_C→KI,MvPolynomial.map_X→G9,MvPolynomial.map_injective→zNV,MvPolynomial.mem_iff_weightedHomogeneousComponent_mem→z1h,MvPolynomial.mem_support_iff→zuk,MvPolynomial.mem_weightedHomogeneousSubmodule→Mz,MvPolynomial.monomial→qz,MvPolynomial.monomial_mul_monomial→zDU
open _root_ renaming MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective→zGE,MvPolynomial.optionEquivLeft→xu,MvPolynomial.optionEquivLeft_coeff_coeff→z9x,MvPolynomial.optionEquivRight→G4,MvPolynomial.pderiv→yQ,MvPolynomial.rename→ IT,MvPolynomial.renameEquiv_apply→zyl,MvPolynomial.rename_X→SC,MvPolynomial.restrictSupport→yJ,MvPolynomial.restrictSupport_eq_span→NI,MvPolynomial.ringHom_ext→Ea,MvPolynomial.support_weightedHomogeneousComponent→z66,MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt→ztH,MvPolynomial.weightedHomogeneousComponent→Ar,MvPolynomial.weightedHomogeneousComponent_eq_self→XG,MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous→zmP,MvPolynomial.weightedHomogeneousComponent_mem→zbF,MvPolynomial.weightedHomogeneousComponent_mem_of_mem→MK,MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported→zSq,MvPolynomial.weightedTotalDegree_mul_le→Eg,MvPolynomial.weightedTotalDegree_pderiv_le_sub→zYB,MvPolynomial.weightedTotalDegree_zero→z4a,MvPolynomial.zeroLocus→VO,Nat.add_le_add→zk,Nat.add_le_add_left→R9,Nat.add_mul→UY,Nat.add_sub_cancel_left→z7K,Nat.add_sub_of_le→GR,Nat.card_coe_set_eq→JM,Nat.card_congr→Nj,Nat.card_eq_fintype_card→XB,Nat.cast_mul→RD,Nat.cast_sum→SU,Nat.le_add_left→Pv,Nat.le_add_right→zi,Nat.le_of_lt_succ→Ef,Nat.lt_succ_of_le→SM,Nat.mul_le_mul_left→qU,Nat.mul_left_comm→WK,Nat.mul_pos→WY,Nat.multichoose_eq→z4m,Nat.multichoose_zero_succ→zGT,Nat.ne_of_gt→SD,Nat.nsmul_eq_mul→UZ,Nat.pos_of_ne_zero→Nq,Nat.sub_add_cancel→zxt,Nat.sub_le_sub_right→zIu,Nat.zero_le→ In
open _root_ renaming Or.inl→Gi,Pi.add_apply→Vq,Pi.single_eq_of_ne→Ye,Polynomial→zR,Polynomial.Bivariate.swap→zd,Polynomial.C→lI,Polynomial.X→ oj,Polynomial.X_pow_dvd_taylor_iff_X_sub_C_pow_dvd→zff,Polynomial.algebraMap_eq→Zt,Polynomial.coe_eval₂RingHom→x7,Polynomial.coe_mapRingHom→yo,Polynomial.coeff_C_mul_X_pow→zds,Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le→zKB,Polynomial.coeff_map→zg,Polynomial.evalRingHom→qM,Polynomial.eval_C→Te,Polynomial.eval_X→MO,Polynomial.eval_add→zvF,Polynomial.eval₂RingHom→GY,Polynomial.eval₂_C→F9,Polynomial.eval₂_X→zC9,Polynomial.eval₂_map→zem,Polynomial.eval₂_monomial→zFK,Polynomial.exists_mul_add_mul_eq_C_resultant→zKy,Polynomial.finsetSum_coeff→zaW,Polynomial.hasseDeriv→pQ,Polynomial.hasseDeriv_map→zvb,Polynomial.hasseDeriv_monomial→zKa,Polynomial.hom_eval₂→Y4,Polynomial.induction_on'→zCU,Polynomial.isUnit_resultant_iff_isCoprime→zgx,Polynomial.mapRingHom→u8,Polynomial.map_C→sS,Polynomial.map_add→z7,Polynomial.map_dvd→RP,Polynomial.map_id→Xx,Polynomial.map_map→sI,Polynomial.map_monomial→SL,Polynomial.map_mul→v8,Polynomial.map_sum→NY,Polynomial.map_taylor→zla,Polynomial.monomial→t9,Polynomial.natDegree_map_eq_of_injective→Z0,Polynomial.natDegree_map_le→RC,Polynomial.natDegree_modByMonic_lt→Yo,Polynomial.natDegree_sum_le_of_forall_le→UP,Polynomial.preHilbertPoly→zcb,Polynomial.preHilbertPoly_eq_choose_add_sub→zg1
open _root_ renaming Polynomial.ringHom_ext→C5,Polynomial.taylor→wR,PrimeSpectrum→Rm,QuotSMulTop→yL,Ring.ord→LR,RingHom.comap_ker→S2,RingHom.comp_apply→pU,RingHom.congr_fun→t4,RingHom.ext→xW,RingHom.id→LQ,RingHom.ker→sH,RingHom.ker_eq_comap_bot→Vz,RingHom.ker_isPrime→zgL,RingHom.mem_ker→ZK,RingTheory.Sequence.IsWeaklyRegular→P7,Set.disjoint_left→Up,Set.image_image→Vs,Set.image_insert_eq→z6c,Set.image_singleton→Cy,Set.mem_fintype_sum→RJ,Set.mem_insert_iff→zP8,Set.mem_ofPred_eq→Qx,Set.mem_zero→KH,Set.nsmul_mem_nsmul→zfk,Set.pair_comm→Yi,Set.range→Re,Set.range_eq_empty→zwy,Set.singleton_def→zrN,SetLike.exists_of_lt→zxV,Submodule→u9,Submodule.Quotient.mk_eq_zero→ziM,Submodule.add_mem→Ob,Submodule.factor_surjective→zSx,Submodule.ideal_span_singleton_smul→zQT,Submodule.inclusion→zwh,Submodule.inclusion_injective→zaX,Submodule.map_comp→z1U,Submodule.mem_colon_singleton→ztS,Submodule.mem_smul_pointwise_iff_exists→zeT,Submodule.mem_top→z8t,Submodule.quotEquivOfEq→Gn,Submodule.span_le→zKY,Submodule.sum_mem→zo3,Subsingleton→zS,Subtype.ext→pL,Subtype.val→C4,Transcendental→GF,UniqueFactorizationMonoid→LP
open _root_ renaming add_comm→NX,add_le_add→WW,add_right_comm→Kp,add_zero→G6,charP_of_injective_ringHom→XJ,congrArg→lz,finsum_eq_sum_of_fintype→zNX,inferInstance→z9,injective_iff_map_eq_zero→Un,inv_mul_cancel₀→Du,isSMulRegular_quotient_iff_mem_of_smul_mem→TH,ite_eq_right→C9,le_add_of_nonneg_right→zA2,le_antisymm→wA,le_min_iff→Xg,le_rfl→th,le_sup_left→Nr,lt_of_le_of_ne→GB,map_add→ oY,map_mul→ oz,map_natCast→Ts,map_ne_zero_iff→Bf,map_pow→vw,map_prod→JW,map_sub→Av,map_sum→u5,map_zero→p6,mem_of_isSMulRegular_quotient_of_smul_mem→Ww,min_le_left→Xo,mul_assoc→uh,mul_comm→ Iw,mul_one→Qw,nonZeroDivisors→Yc,nonZeroDivisors.ne_zero→G5
open _root_ renaming one_mul→xm,one_nsmul→Ml,one_pow→KA,one_smul→ II,ringKrullDim→EP,smul_eq_mul→LO,zero_add→Gj
set_option autoImplicit true
section
set_option maxRecDepth 12000
namespace bzr
noncomputable section
open Polynomial DdK1 aR gR ProximityPrize.Benchmark
open scoped BigOperators
private theorem bhI (Q:zR (Polynomial ao)) (i j:ℕ) :
   ((zd Q).coeff i).coeff j=(Q.coeff j).coeff i:= by
 induction Q using zCU with
 | add P Q hp hq=>simp [hp,hq]
 | monomial n P =>
   induction P using zCU with
   | add P Q hp hq=>simp only [map_add,Polynomial.coeff_add,hp,hq]
   | monomial m c =>
     rw [Bivariate.swap_monomial_monomial]
     by_cases hi:m=i <;> by_cases hj:n=j <;> simp [Polynomial.coeff_monomial,Finsupp.single_apply,hi,hj]
private theorem d2V (Q:zR (Polynomial ao)) (c:ao) :
  (zd Q).map (qM c)= Q.eval (lI c) := by
 simpa [Polynomial.aeval_def]
  using (Bivariate.aveal_eq_map_swap c Q).symm
private theorem bnl (Q:zR (Polynomial ao)) (x :ao) (r :ℕ)
   (h : ∀ c:ao,(oj - C x)^r∣Q.eval (C c)) (j:ℕ) :
   (oj - C x)^r∣Q.coeff j:= by
 let f :(Polynomial ao) →+* (Polynomial ao) :=(taylorAlgHom x).toRingHom
 let A:= Q.map f
 have heval (c:ao) :A.eval (C c)=wR x (Q.eval (C c)) := by
   change (Q.map f).eval (C c)=f (Q.eval (C c))
   have hC:f (C c)=C c:=taylor_C _ _
   rw [← hC,eval_map,eval₂_at_apply]
   rw [hC]
 have hzero (i:ℕ) (hi:i< r) : (zd A).coeff i=0:= by
   apply eq_zero_of_infinite_isRoot
   have hz (c:ao) : ((zd A).coeff i).eval c=0:= by
     change qM c ((zd A).coeff i)=0
     rw [← zg ,d2V,heval]
     exact X_pow_dvd_iff.mp ((zff _ _ _).mpr (h c)) i hi
   simpa [IsRoot,hz] using (Set.infinite_univ : (Set.univ :Set ao).Infinite)
 apply (zff _ _ _).mp
 apply X_pow_dvd_iff.mpr
 intro i hi
 change (f (Q.coeff j)).coeff i=0
 rw [← zg ,← bhI,hzero i hi,Polynomial.coeff_zero]
theorem cX8 (Q:zR (Polynomial ao)) (A:nI I)
  (x :I→ao) (hx :p9 x) (r :ℕ)
  (h : ∀ i∈A,∀ c:ao,(oj - C (x i))^r∣Q.eval (C c))
  (j:ℕ) (hdeg: (Q.coeff j).natDegree< r*A.card) :Q.coeff j=0:= by
 exact wT.aHG A x hx r (Q.coeff j)
  (fun i hi=>bnl Q (x i) r (h i hi) j) hdeg
end
end bzr
end
section
set_option maxRecDepth 12000
namespace bzr
noncomputable section
open Polynomial DdK1 aR gR
open scoped BigOperators
end
end bzr
end
section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
namespace aqb
noncomputable section
open DdK1 cu Polynomial
end
end aqb
end
section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace baz
noncomputable section
open cu aqb
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
end
end baz
end
section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
namespace cy1
noncomputable section
open cu aqb Polynomial
end
end cy1
end
section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace baz
noncomputable section
open DdK1 cu aqb
open MvPolynomial
open scoped Polynomial
end
end baz
end
section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace baz
noncomputable section
open cu aqb
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
end
end baz
end
section
namespace as7
noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end
end as7
end
section
namespace as7
noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end
end as7
end
section
namespace as7
noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {A:Fin 4→Set ov} {B:Set ov}
end
end as7
end
section
namespace as7
noncomputable section
open MvPolynomial Filter
open scoped BigOperators
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end
end as7
end
section
namespace bRB
noncomputable section
open as7 MvPolynomial
open scoped BigOperators Pointwise
variable {A:Fin 4→Set ov} {B:Set ov}
end
end bRB
end
section
namespace cys
open aR
open scoped BigOperators Pointwise
end cys
end
section
namespace cyt
open aR Finset
open scoped BigOperators
noncomputable section
end
end cyt
end
section
namespace cyM
noncomputable section
open aR MvPolynomial
open scoped Polynomial
end
end cyM
end
section
namespace cxQ
noncomputable section
open aR Polynomial
open scoped Polynomial
end
end cxQ
end
section
set_option maxHeartbeats 1000000
namespace cxX
noncomputable section
open aR oR we aeC MvPolynomial
open scoped BigOperators Polynomial
end
end cxX
end
section
namespace cxV
noncomputable section
open we zP aaq MvPolynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {A:Fin 4→nI vZ}
end
end cxV
end
section
namespace aKr
noncomputable section
open scoped BigOperators Function
variable {ι σ:Type} [t7 ι]
end
end aKr
end
section
namespace aKr
noncomputable section
open scoped BigOperators
variable {ι σ:Type} [t7 ι] [oK σ] {T:σ→ℕ}
end
end aKr
end
section
namespace aKr
noncomputable section
open Filter
open scoped BigOperators
variable {ι:Type} [oK ι] [t7 ι]
end
end aKr
end
section
namespace Jq
noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end
end Jq
end
section
namespace cyD
noncomputable section
open Jq as7
open MvPolynomial Filter
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end
end cyD
end
section
namespace bzL
open Ideal IsLocalRing MvPolynomial RingTheory.Sequence
open CategoryTheory Abelian
open scoped Pointwise
universe u
end bzL
end
section
namespace bzL
open Ideal IsLocalRing
open scoped Pointwise
section LocalRing
variable {R:Type*} [qJ R] [MS R] [PM R]
end LocalRing
end bzL
end
section
namespace bRu
open IsDedekindDomain WithZero
open scoped WithZero
noncomputable section
variable {k L:Type} [zc k] [zc L] [yU k L] {x :L}
end
end bRu
end
section
namespace aw8
open Finset
open scoped BigOperators
set_option maxHeartbeats 1500000
end aw8
end
section
namespace bjB
noncomputable section
variable {S ι:Type} [qJ S] (P:ι→ aU S) [∀ i,(P i).IsPrime]
end
end bjB
end
section
namespace bjB
noncomputable section
end
end bjB
end
section
namespace axa
noncomputable section
open Polynomial DdK1 aR
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
end
end axa
end
section
namespace vq
noncomputable section
open DdK1 cu MN MvPolynomial
open scoped Polynomial BigOperators
end
end vq
end
section
namespace dnc
noncomputable section
open aR oR we Polynomial
open RingTheory.Sequence
open scoped Pointwise
end
end dnc
end
section
set_option maxRecDepth 1500
namespace bRq
noncomputable section
open Polynomial aR
open scoped BigOperators
end
end bRq
end
section
namespace bav
open aR
open scoped BigOperators Pointwise
end bav
end
section
namespace bav
noncomputable section
open aR MvPolynomial Filter
open scoped BigOperators
variable {ι:Type} [oK ι]
end
end bav
end
section
namespace bRd
noncomputable section
open Polynomial aR
end
end bRd
end
section
namespace as5
open Jq MvPolynomial
open scoped BigOperators
end as5
end
section
namespace bjx
noncomputable section
open aR Polynomial
open scoped Polynomial
set_option maxRecDepth 4000
end
end bjx
end
section
namespace bjx
noncomputable section
open aR Polynomial
open scoped Polynomial BigOperators Pointwise
set_option maxRecDepth 4000
end
end bjx
end
section
namespace as5
open Jq
open scoped BigOperators
end as5
end
section
namespace as5
open Jq MvPolynomial
open scoped BigOperators
section
variable {σ:Type} [oK σ] {b:σ →₀ ℕ}
end
end as5
end
section
namespace bRA
noncomputable section
open scoped Pointwise
end
end bRA
end
section
set_option backward.isDefEq.respectTransparency false
namespace cy2
noncomputable section
open cu
open scoped BigOperators
end
end cy2
end
section
namespace cyo
noncomputable section
open aR MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end
end cyo
end
section
namespace dnf
noncomputable section
open Polynomial MvPolynomial aR
open scoped BigOperators
local notation "W" => MvPolynomial.weightedTotalDegree
end
end dnf
end

end Merged_DdA2

-- merged module DdB4
section Merged_DdB4
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option autoImplicit true
section
namespace aZw
noncomputable section
open Polynomial

open scoped BigOperators
end
end aZw
end
section
namespace aZw
noncomputable section
open Polynomial Finset ProximityPrize.Benchmark

theorem azg (errors m x gap cap:ℕ)
    (hm:0< m) (hg:0<gap) (hx :gap≤x) (he :0<errors)
    (hsecond: (m*x)^2≤(x+errors)*(m*(x+(m-1)*(x-gap))))
    (hfirst:m*x≤(x+errors)*cap) :
    gap*m≤errors*cap+gap:= by
  have hcancel:m*x^2≤(x+errors)*(x+(m-1)*(x-gap)) := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _=(m*x)^2 := by ring
      _≤_:=hsecond
      _ = _:= by ring
  have hM: ((m - 1 :ℕ) :ℤ)=(m:ℤ)-1 :=Int.ofNat_sub (by omega)
  have hX: ((x - gap:ℕ) :ℤ)=(x :ℤ)-gap:=Int.ofNat_sub hx
  have hcancelZ:=Int.ofNat_le.mpr hcancel
  push_cast [hM,hX] at hcancelZ
  have hfirstZ:=Int.ofNat_le.mpr hfirst
  push_cast at hfirstZ
  have secondZ: ((m:ℤ)*errors-((m:ℤ)-1)*gap)*x ≥
      ((m:ℤ)-1)*errors*gap:= by
    nlinarith only [hcancelZ]
  have firstZ: ((m:ℤ)-(cap:ℤ))*x≤(cap:ℤ)*errors := by
    nlinarith only [hfirstZ]
  by_contra! h
  have hbadZ: (errors :ℤ)*cap+gap<(gap:ℤ)*m:= by exact_mod_cast h
  have hbad: (cap:ℤ)*errors<((m:ℤ)-1)*gap:= by nlinarith only [hbadZ]
  have hxpos :0<(x :ℤ) := by omega
  have cmp: (m:ℤ)*errors-((m:ℤ)-1)*gap<((m:ℤ)-(cap:ℤ))*errors := by
    linarith only [hbad]
  have left:=mul_lt_mul_of_pos_right cmp hxpos
  have right:=mul_le_mul_of_nonneg_right firstZ (Int.natCast_nonneg errors)
  have impossible :=secondZ.trans_lt (left.trans_le (show
      ((m:ℤ)-(cap:ℤ))*errors*x≤(cap:ℤ)*errors*errors from by
        convert right using 1
        ring))
  have bigger :=mul_lt_mul_of_pos_right hbad (Int.ofNat_lt.mpr he)
  nlinarith only [impossible,bigger]
end
end aZw
end
section
set_option backward.isDefEq.respectTransparency false
namespace atp
noncomputable section

open Polynomial
open scoped Polynomial
end
end atp
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace atp
noncomputable section
open Polynomial
open scoped Polynomial BigOperators
end
end atp
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace atp
noncomputable section
open DdK1 (I)
open Polynomial
open scoped Polynomial BigOperators
end
end atp
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace atp
noncomputable section
open DdK1 (I)
open Polynomial
open scoped Polynomial BigOperators
end
end atp
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace dnG
noncomputable section
open cu Polynomial
open scoped BigOperators Polynomial
end
end dnG
end
section
namespace bjU

open Finset
open scoped BigOperators
end bjU
end
section
namespace bjU

open Finset
open scoped BigOperators
end bjU
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace dnk
noncomputable section
open cu
end
end dnk
end

end Merged_DdB4

-- merged module DdCS
section Merged_DdCS
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming Algebra.algebraMap→xL,CommRing→zc,DFunLike.congr_fun→vl,Fin.last→aU,Fin.sum_univ_eq_sum_range→KA,Fin.sum_univ_three→EK,Fin.sum_univ_two→zi,Fin.val→ oj,Finset→ oz,Finset.card_le_card→xW,Finset.filter_subset→FK,Finset.mem_univ→u9,Finset.mul_sum→sH,Finset.prod_mul_distrib→KH,Finset.prod_pow_eq_pow_sum→JW,Finset.range→t3,Finset.sum_add_distrib→vi,Finset.sum_congr→pQ,Finset.sum_const→Ef,Finset.sum_eq_single_of_mem→LR,Finset.sum_eq_zero→y5,Finset.sum_le_sum→yQ,Finset.sum_mul→vk,Finset.sup_le_iff→JM,Finsupp.degree_apply→Mk,Finsupp.degree_eq_sum→ In,Finsupp.single→uh,Finsupp.weight→qM,Finsupp.weight_single→FQ,Fintype.card→Bf,Function.Injective→sS,Ideal→uz,Ideal.Quotient.mk→pU,Ideal.Quotient.mkₐ→GF,Ideal.kerLiftAlg_injective→Mw,Ideal.span→G2,Ideal.span_singleton_prime→Mz,IsFractionRing.injective→GR,IsLocalization.Away.algebraMap_isUnit→G7,IsScalarTower.toAlgHom→HZ,KoalaBear.Field→C9,LinearMap.finrank_le_finrank_of_injective→FU,LinearMap.ker→Eg,LinearMap.mulLeft→G4,Matrix.blockDiagonal'→z7,Matrix.blockDiagonal'_apply_eq→KI,Matrix.blockDiagonal'_apply_ne→ Iw,Matrix.rank_eq_finrank_span_cols→G5
open _root_ renaming Matrix.rank_submatrix_le→G9,Module.finrank→qJ,MulZeroClass.mul_zero→zf,MulZeroClass.zero_mul→uW,Multiset.toFinset_prod_dvd_prod→Kv,MvPolynomial→u5,MvPolynomial.C→ ov,MvPolynomial.X→c9,MvPolynomial.aeval→qm,MvPolynomial.aeval_eq_eval→Gr,MvPolynomial.affineDegree→ ox,MvPolynomial.affineHilbertPolynomial→pL,MvPolynomial.algHom_ext→LQ,MvPolynomial.coeff_C_mul→Dw,MvPolynomial.coeff_homogeneousComponent→ IT,MvPolynomial.coeff_map→Aa,MvPolynomial.coeff_monomial→Dz,MvPolynomial.eval→cy,MvPolynomial.eval_map→LP,MvPolynomial.eval₂→t9,MvPolynomial.eval₂Hom→u8,MvPolynomial.eval₂Hom_monomial→ II,MvPolynomial.eval₂_comp→G8,MvPolynomial.hom_eval₂→JK,MvPolynomial.homogeneousComponent→Du,MvPolynomial.le_weightedTotalDegree→Ee,MvPolynomial.map→lV,MvPolynomial.mem_support_iff→GB,MvPolynomial.monomial→qU,MvPolynomial.optionEquivLeft→Gj,MvPolynomial.optionEquivRight→G1,MvPolynomial.pderiv→pC,MvPolynomial.pderiv_eq_zero_of_degreeOf_eq_zero→Mj,MvPolynomial.pderiv_mul→Fa,MvPolynomial.restrictWeightedDegree→zR,MvPolynomial.ringHom_ext→Ar,MvPolynomial.weightedTotalDegree→Au,MvPolynomial.weightedTotalDegree_le_of_dvd→Fz,MvPolynomial.weightedTotalDegree_one→zS,MvPolynomial.weightedTotalDegree_piSingle→t4,MvPolynomial.weightedTotalDegree_prod→J4,MvPolynomial.zeroLocus→qy,Nat.add_assoc→FR,Nat.add_comm→ze,Nat.add_le_add→v8,Nat.add_le_add_left→x7,Nat.add_le_add_right→C4,Nat.add_mul→z9
open _root_ renaming Nat.add_sub_cancel→G6,Nat.cast_nonneg→zh,Nat.cast_sub→wY,Nat.eq_zero_of_le_zero→Kl,Nat.exists_eq_add_of_le→JQ,Nat.le_add_right→yl,Nat.le_of_lt_succ→wR,Nat.mul_comm→zE,Nat.mul_le_mul_left→ oY,Nat.sub_add_cancel→G0,Nat.sub_le_sub_right→v9,Nat.sub_pos_of_lt→Ml,Option→t6,Pi.single→vw,Polynomial→yJ,Polynomial.Bivariate.swap→zk,Polynomial.C→lJ,Polynomial.X→nX,Polynomial.X_pow_dvd_taylor_iff_X_sub_C_pow_dvd→Lf,Polynomial.coeff_C_mul_X_pow→Kz,Polynomial.coeff_eq_zero_of_natDegree_lt→ IU,Polynomial.coeff_map→zm,Polynomial.derivative→pz,Polynomial.evalRingHom→qz,Polynomial.hasseDeriv→vZ,Polynomial.induction_on'→Hw,Polynomial.natDegree_lt_iff_degree_lt→Ea,PolynomialDifferential.DifferentialPolynomial→qx,PolynomialDifferential.TaylorExponentSufficient→Et,PolynomialDifferential.degreeOf_initialJetSeparant_le→Gn,PolynomialDifferential.differentialSpecialization→ oZ,PolynomialDifferential.rationalTaylorNumerator→F9,PolynomialDifferential.rationalTaylorPolynomial→yo,PolynomialDifferential.universalTaylorResidual→FV,ProximityPrize.Benchmark.IRSProfile.card_index→Kp,ReedSolomon.HiddenDerivative.LocalPolynomial→xu,ReedSolomon.HiddenDerivative.SourceColumn.polynomial_eq_sourceMonomial→Gk,ReedSolomon.HiddenDerivative.localConstraintMatrix→vh,ReedSolomon.HiddenDerivative.localT→nI,ReedSolomon.HiddenDerivative.localY→ oK,ReedSolomon.HiddenDerivative.sourceMonomial→wB,ReedSolomon.HiddenDerivative.unscaledLocalSubstitution→GY,RingHom.ext→Dv,RingHom.id→G3,Set.range→Df,Sigma→t5,StrongNormalizationMonoid→LO,Submodule→zg
open _root_ renaming Submodule.finrank_mono→ Il,Submodule.span→z8,Submodule.sum_mem→Gi,Subtype.ext→xm,Subtype.val→uJ,UniqueFactorizationMonoid.normalizedFactors→yB,UniqueFactorizationMonoid.strongNormalizationMonoid→Kh,add_le_add→Av,add_zero→xI,congrArg→ oD,congrFun→wA,i4.Chart→nq,i4.Family→vj,i4.Source→lz,i4.center→lI,i4.column→ oy,i4.embed→ oq,i4.errors→p7,i4.indexWeight→Cy,ite_eq_left→Kc,ite_eq_right→yL,le_rfl→th,map_add→qG,map_mul→mD,map_pow→pG,map_prod→yU,map_sum→zd,map_zero→p6,mul_assoc→vG,mul_comm→p9,mul_le_mul_of_nonneg_left→t8,mul_nonneg→vH,one_mul→sI,smul_eq_mul→C5,sub_eq_zero→EP,zero_add→t7
set_option autoImplicit true
section
namespace i4
noncomputable section
open Polynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators
theorem cqa (A:ℕ) (s :lz) (hs :Rz s)
   (hw:s.m≤ s.m*A-N*s.B) :
   Bf (apU A s)+N*(∑ j∈s.E,j.q) =
     s.m*A*s.E.card + ∑ j∈s.E,j.v := by
 classical
 have hbase :N*s.B≤ s.m*A:= by have :=hs.multiplicity; omega
 have hone (j:Jet) (hj:j∈s.E) :
     width A s j+N*j.q=s.m*A+j.v := by
   have h:=(oY N (hs.support j hj).1).trans hbase
   unfold width
   omega
 rw [Fintype.card_sigma]
 simp only [Fintype.card_fin,Finset.sum_coe_sort]
 rw [sH,← vi]
 calc
   _ = ∑ j∈s.E,(s.m*A+j.v) :=pQ rfl hone
   _ = _:= by rw [vi ,Ef ,C5 ,p9 s.E.card]
theorem bYf (A:ℕ) (s :lz) :sS (oy A s) := by
 rintro ⟨⟨⟨c,b,a⟩,hj⟩,x⟩ ⟨⟨⟨c',b',a'⟩,hj'⟩,x'⟩ he
 have hc:c=c' := oD (fun z :SourceColumn 2=>z.higher 1) he
 have hb:b=b' := oD (fun z :SourceColumn 2=>z.higher 0) he
 have ha :a=a' := oD SourceColumn.y₀ he
 subst c'; subst b'; subst a'
 have hx :x.val=x'.val :=oD SourceColumn.x he
 rw [Fin.ext hx]
theorem interpolant {A:ℕ} {s :lz} (hs :Rz s)
   (hw:s.m≤ s.m*A-N*s.B) (w:Node→K)
   (hr :Vv A s w<Bf (apU A s)) :
   ∃ Q:qx K 2,ato s Q ∧
     differentialWeightedDegree N Q<s.m*A ∧
     ∀ i,SatisfiesLocalConstraints s.m (node i) (w i) Q:= by
 classical
 let cols :=oy A s
 let M:=vh s.m (fun i=>node i) w cols
 have hdep : ¬ LinearIndependent K M.col:= by
   intro hi
   have he :M.rank=Bf (apU A s) :=
     M.rank_eq_finrank_span_cols.trans (finrank_span_eq_card hi)
   exact (Nat.ne_of_lt hr) he
 obtain ⟨v,hv,j,hj⟩:=Fintype.not_linearIndependent_iff.mp hdep
 let Q:=SourceColumn.interpolant cols v
 have hQ:Q≠0:= fun hz=>hj (wA ((SourceColumn.interpolant_eq_zero_iff
   (bYf A s)).mp hz) j)
 have hker :M.mulVec v=0:= by
   funext row
   have h:=wA hv row
   simpa only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,
     C5 ,Pi.zero_apply,p9,Matrix.col_apply] using h
 have hlocal:=(localConstraintMatrix_mulVec_eq_zero_iff _ _ _ _ _).mp hker
 have hbase :N*s.B≤ s.m*A:= by have :=hs.multiplicity; omega
 have hpos :0<s.m*A:= by have :=hs.multiplicity; omega
 have hsupp (u) (hu:u∈Q.support) : ∃ i,u=(cols i).exponent:= by
   apply amZ.ef8 (G3 K) cols v u
   simpa only [MvPolynomial.map_id] using hu
 have ht:jetTotalDegree Q≤ s.B:= by
   apply (jetTotalDegree_le_iff _ _).mpr
   intro u hu
   obtain ⟨i,rfl⟩:=hsupp u hu
   simpa [cols,oy ,Jet.q,zi ,FR] using (hs.support _ i.1.property).1
 have hi:Q.weightedTotalDegree Cy≤ s.J:= by
   apply Finset.sup_le
   intro u hu
   obtain ⟨i,rfl⟩:=hsupp u hu
   simpa [cols,oy ,Cy ,SourceColumn.weight_exponent,zi ,
     Jet.v,zE] using (hs.support _ i.1.property).2.1
 have hc:jetDegree Q (aU 2)≤ s.C:= by
   apply MvPolynomial.degreeOf_le_iff.mpr
   intro u hu
   obtain ⟨i,rfl⟩:=hsupp u hu
   change (cols i).exponent (some (1 :Fin 2).succ)≤ s.C
   rw [SourceColumn.exponent_succ]
   exact (hs.support _ i.1.property).2.2
 refine ⟨Q,⟨hQ,ht,hi,hc⟩,?_,hlocal⟩
 apply (Finset.sup_lt_iff hpos).mpr
 intro u hu
 obtain ⟨i,rfl⟩:=hsupp u hu
 have hx :=i.2.isLt
 have hq:=(oY N (hs.support _ i.1.property).1).trans hbase
 simp only [width,Jet.q,Jet.v,N] at hx hq
 rw [SourceColumn.weight_exponent]
 simp [cols,oy ,differentialWeight,zi ,N]
 omega
theorem specializes {A:ℕ} {s :lz} {w:Node→K} {Q:qx K 2}
   (hwt:differentialWeightedDegree N Q<s.m*A)
   (hlocal : ∀ i,SatisfiesLocalConstraints s.m (node i) (w i) Q) :
   ∀ f∈close A w,oZ Q f=0:= by
 intro f hf
 have hd:f.natDegree≤N := by
   by_cases hz :f=0
   · simp [hz]
   · have h:=(Ea hz).2 hf.1
     exact wR h
 let lg:=ReedSolomon.polynomialAgreementSet node w f
 apply differentialSpecialization_eq_zero_of_differentialWeightedDegree_lt
   node w lg hwt (fun i _=>hlocal i) f hd node.injective.injOn hf.2
 intro i hi
 exact (Finset.mem_filter.mp hi).2
end
end i4
end
section
namespace i4
noncomputable section
open Polynomial Finset ProximityPrize.Benchmark
open MN (aDW)
open aZw (azg)
theorem Wq {A:ℕ} {w:Node→K} {T:oz (Polynomial K)}
    (h: (T:Set (Polynomial K))⊆close A w) (hA:aRk A) (cap:ℕ)
    (hsection : ∀ i:Node,(∃ γ∈T,γ.eval (node i)≠w i) →
      (T.filter fun γ=>γ.eval (node i)=w i).card≤ cap) :
    (gap A)*T.card≤p7 A*cap+(gap A) := by
  classical
  have hd:=hA.gt_degree
  have hn:=hA.lt_length
  by_cases hm:T.card≤1
  · have hb:=oY (gap A) hm
    simp only [Nat.mul_one] at hb
    omega
  let lg (γ:(Polynomial K)) :oz Node :=univ.filter fun i=>γ.eval (node i)=w i
  let common :oz Node :=univ.filter fun i => ∀ γ∈T,γ.eval (node i)=w i
  let nodes :oz Node :=univ \ common
  have common_le (γ:(Polynomial K)) (hγ:γ∈T) :common⊆lg γ:= by
    intro i hi
    exact mem_filter.mpr ⟨u9 _,(mem_filter.mp hi).2 γ hγ⟩
  have hit_count (γ:(Polynomial K)) (hγ:γ∈T) :A≤(lg γ).card:= by
    exact (h hγ).2
  have degree (a :(Polynomial K)) (ha :a∈T) :a.natDegree≤N := by
    by_cases hz :a=0
    · simp [hz]
    · have hdeg:=(Ea hz).2 (h ha).1
      exact wR hdeg
  have pair_count (a :(Polynomial K)) (ha :a∈T) (b:(Polynomial K)) (hb:b∈T) (hab:a≠b) :
      (lg a∩lg b).card≤N := by
    refine (gR.kL.agd node node.injective
      (a-b) (sub_ne_zero.mpr hab) _ ?_).trans
      ((natDegree_sub_le _ _).trans (max_le (degree a ha) (degree b hb)))
    intro i hi
    change (a-b).eval (node i)=0
    rw [eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,(mem_filter.mp (mem_inter.mp hi).2).2,
      sub_self]
  obtain ⟨a,ha,b,hb,hab⟩:=one_lt_card.mp (by omega :1<T.card)
  have hcommon :common.card≤N :=
    (xW (subset_inter (common_le a ha) (common_le b hb))).trans
      (pair_count a ha b hb hab)
  let x :=A - common.card
  let t:=N - common.card
  have ht:t=x-(gap A) := by dsimp [t,x,gap]; omega
  have hx :gap A≤x := by dsimp [x,gap]; omega
  have hnodes :nodes.card=x + p7 A:= by
    rw [card_sdiff_of_subset (subset_univ common),card_univ,Kp]
    change n - common.card=(A-common.card)+(n-A)
    have hbound:=hcommon.trans hd.le
    omega
  have exists_trim (γ:(Polynomial K)) : ∃ B:oz Node,γ∈T→B⊆lg γ \ common∧B.card=x := by
    by_cases hγ:γ∈T
    · have hc:=hit_count γ hγ
      have hsize :x≤(lg γ \ common).card:= by
        rw [card_sdiff_of_subset (common_le γ hγ)]
        dsimp [x]
        omega
      obtain ⟨B,hB,hcard⟩:=exists_subset_card_eq hsize
      exact ⟨B,fun _=>⟨hB,hcard⟩⟩
    · exact ⟨∅,fun h=>(hγ h).elim⟩
  choose B hB using exists_trim
  have into_nodes (γ:(Polynomial K)) (hγ:γ∈T) :B γ⊆nodes := by
    intro i hi
    exact mem_sdiff.mpr ⟨u9 _,(mem_sdiff.mp ((hB γ hγ).1 hi)).2⟩
  have overlap (a :(Polynomial K)) (ha :a∈T) (b:(Polynomial K)) (hb:b∈T) (hab:a≠b) :
      (B a∩B b).card≤t:= by
    have cover : (B a∩B b)∪common⊆lg a∩lg b:= by
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact mem_inter.mpr ⟨(mem_sdiff.mp ((hB a ha).1 (mem_inter.mp hi).1)).1,
          (mem_sdiff.mp ((hB b hb).1 (mem_inter.mp hi).2)).1⟩
      · exact mem_inter.mpr ⟨common_le a ha hi,common_le b hb hi⟩
    have disj:Disjoint (B a∩B b) common :=disjoint_left.mpr fun i hi hi' =>
      (mem_sdiff.mp (into_nodes a ha (mem_inter.mp hi).1)).2 hi'
    have hc:=(xW cover).trans (pair_count a ha b hb hab)
    rw [card_union_of_disjoint disj] at hc
    dsimp [t]
    omega
  have occ_le (i:Node) (hi:i∈nodes) : (T.filter fun γ=>i∈B γ).card≤ cap:= by
    have proper : ∃ γ∈T,γ.eval (node i)≠w i:= by
      by_contra! hc
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨u9 _,hc⟩)
    refine (xW ?_).trans (hsection i proper)
    intro γ hγ
    obtain ⟨hγ,hi⟩:=mem_filter.mp hγ
    exact mem_filter.mpr ⟨hγ,(mem_filter.mp (mem_sdiff.mp ((hB γ hγ).1 hi)).1).2⟩
  obtain ⟨second,first⟩:=aDW T nodes B x t cap
    (fun γ hγ=>⟨into_nodes γ hγ,(hB γ hγ).2⟩) overlap occ_le
  rw [hnodes,ht] at second
  rw [hnodes] at first
  exact azg (p7 A) _ _ _ _ (by omega) (Ml hd) hx (Ml hn) second first
end
end i4
end
section
namespace i4
noncomputable section
open Finset MvPolynomial
open scoped Polynomial BigOperators
open MN (aM6)
private def VA (x a :K) :jo :=
 (∑ i:Fin k,C (oq x^i.val)*c9 i) - C (oq a)
private theorem aQ5 (x a :K) : (VA x a).totalDegree≤1 := by
 apply (totalDegree_sub_C_le _ _).trans
 apply totalDegree_finsetSum_le
 intro i _
 simpa only [totalDegree_C,totalDegree_X,t7] using
  (totalDegree_mul (C (oq x^i.val)) (c9 i))
private theorem b9D {f :(Polynomial K)} (h:f.degree<k) :f.natDegree<k := by
 by_cases hz :f=0
 · rw [hz,Polynomial.natDegree_zero]
   exact Nat.zero_lt_succ _
 · exact (Ea hz).2 h
private theorem aFp {f :(Polynomial K)} (h:f.degree<k) (x a :K) :
   qm (Gp f) (VA x a)=0↔f.eval x=a := by
 have heval :f.eval x = ∑ j:Fin k,f.coeff j.val*x^j.val := by
   rw [KA (fun j=>f.coeff j*x^j)]
   exact Polynomial.eval_eq_sum_range' (b9D h) x
 have hmap :oq (∑ j:Fin k,f.coeff j.val*x^j.val) =
     ∑ j:Fin k,oq x^j.val*oq (f.coeff j.val) := by
   rw [zd]
   exact pQ rfl fun _ _=> by rw [mD,pG,p9]
 simp only [VA,Gp,map_sub,zd ,mD,aeval_C,aeval_X,EP ,
   Algebra.algebraMap_self_apply]
 rw [heval,← hmap]
 exact embed.injective.eq_iff
private theorem bXE {A w} {Γ:oz (Polynomial K)} (h: (Γ:Set (Polynomial K))⊆close A w) :
   Set.InjOn Gp (Γ:Set (Polynomial K)) := by
 intro f hf g hg heq
 apply Polynomial.ext
 intro j
 by_cases hj:j<k
 · exact embed.injective (wA heq ⟨j,hj⟩)
 · have hfj:=(b9D (h hf).1).trans_le (Nat.le_of_not_gt hj)
   have hgj:=(b9D (h hg).1).trans_le (Nat.le_of_not_gt hj)
   rw [IU hfj,IU hgj]
private theorem cw2 {A w} {Γ:oz (Polynomial K)} (h: (Γ:Set (Polynomial K))⊆close A w) (P:uz jo)
  (hdim: (pL P).natDegree=0)
  (hpoints : ∀ γ∈Γ,Gp γ∈qy nU P) :
  (Γ.card:ℚ)≤ox P:= by
 classical
 let A:=Γ.image (Gp)
 have hA:A.card=Γ.card:=card_image_of_injOn (bXE h)
 have hsub: (A:Set _)⊆qy nU P:= by
  intro y hy
  obtain ⟨γ,hγ,rfl⟩:=mem_image.mp hy
  exact hpoints γ hγ
 obtain ⟨hfinite,hdegree⟩ :=
  finite_zeroLocus_and_ncard_le_affineDegree (K:=nU) P hdim
 have hn:=Set.ncard_le_ncard hsub hfinite
 rw [Set.ncard_coe_finset,hA] at hn
 exact (Nat.cast_le.mpr hn).trans hdegree
private theorem bv5 {A w} {Γ:oz (Polynomial K)} (h: (Γ:Set (Polynomial K))⊆close A w) {P:uz jo}
    (hP:P.IsPrime) (hpoints : ∀ γ∈Γ,Gp γ∈qy nU P)
    (x a :K) (hmiss : ∃ γ∈Γ,γ.eval x≠a)
    {c:ℚ} (hc:0≤ c)
    (bound : ∀ (V:oz (Polynomial K)),V⊆Γ → ∀ (Q:uz jo),Q.IsPrime →
      (pL Q).natDegree+1=(pL P).natDegree →
      (∀ γ∈V,Gp γ∈qy nU Q) →
      (V.card:ℚ)≤ c*ox Q) :
    ((Γ.filter fun γ=>γ.eval x=a).card:ℚ)≤ c*ox P:= by
  classical
  let prime :=hP
  let cut:=VA x a
  let Ps :=(P ⊔ G2 {cut}).minimalPrimesFinset
  let U:=Γ.filter fun γ=>γ.eval x=a
  let part (Q:uz jo) :=U.filter fun f=>Gp f∈qy nU Q
  have hproper :cut∉P:= by
    obtain ⟨γ,hγ,hv⟩:=hmiss
    intro hm
    exact hv ((aFp (h hγ).1 x a).mp (hpoints γ hγ _ hm))
  have hcover :U⊆Ps.biUnion part:= by
    intro γ hγ
    obtain ⟨hγΓ,hv⟩:=mem_filter.mp hγ
    have hp:Gp γ∈qy nU (P ⊔ G2 {cut}) :=
      mem_zeroLocus_sup_span_singleton_iff.mpr
        ⟨hpoints γ hγΓ,(aFp (h hγΓ).1 x a).mpr hv⟩
    obtain ⟨Q,hQ,hγQ⟩:=exists_retainedMinimalPrime_of_mem_zeroLocus _ 1 _ hp (by simp)
    exact mem_biUnion.mpr ⟨Q,Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,
      mem_filter.mpr ⟨hγ,hγQ⟩⟩
  have hsum:U.card ≤ ∑ Q∈Ps,(part Q).card :=
    (xW hcover).trans card_biUnion_le
  have hdeg: (∑ Q∈Ps,ox Q)≤ox P:= by
    simpa only [Ps,Nat.cast_one,sI] using
      principalCut_sum_affineDegree_minimalPrimes_le hproper (aQ5 x a)
  change (U.card:ℚ)≤ c*ox P
  calc
    _ ≤ ∑ Q∈Ps,((part Q).card:ℚ) := by exact_mod_cast hsum
    _ ≤ ∑ Q∈Ps,c*ox Q:= by
      apply yQ
      intro Q hQ
      have hmin:=Ideal.mem_minimalPrimesFinset.mp hQ
      exact bound _ ((FK _ _).trans (FK _ _)) Q hmin.isPrime
        (principalCut_natDegree_affineHilbertPolynomial_add_one hproper hmin)
        (fun _ hγ=>(mem_filter.mp hγ).2)
    _≤ c*ox P:= by rw [← sH]; exact t8 hdeg hc
theorem aTZ {A w} {T:oz (Polynomial K)} (hT: (T:Set (Polynomial K))⊆close A w)
    (hA:aRk A) {P:uz jo} (hp:P.IsPrime)
    (hd: (pL P).natDegree=1)
    (hpoints : ∀ f∈T,Gp f∈qy nU P) :
    ((gap A:ℕ) :ℚ)*T.card≤(p7 A:ℚ)*ox P+gap A ∧
    (T.card:ℚ)≤2*ox P:= by
  classical
  obtain ⟨δ,hδ,hdeg⟩:=aM6 P hp hd
  have hcap:=Wq hT hA δ fun i hi=> by
    have hc:=bv5 hT hp hpoints (node i) (w i) hi (c:=1) zero_le_one
      (fun _ hV Q _ hdim hpts=> by
        rw [sI]
        exact cw2 (fun _ hf=>hT (hV hf)) Q (by omega) hpts)
    rw [sI,hdeg] at hc
    exact_mod_cast hc
  rw [hdeg]
  refine ⟨by exact_mod_cast hcap,?_⟩
  suffices hn:T.card≤2*δ by exact_mod_cast hn
  by_contra! hbad
  have hstep:=oY (gap A) (show 2*δ+1≤T.card by omega)
  rw [Nat.mul_add,Nat.mul_one] at hstep
  have hstrict :=Nat.mul_lt_mul_of_pos_right hA.beta_lt_two hδ
  rw [p9 2 (gap A),vG] at hstrict
  omega
private theorem a8X {A w} {T:oz (Polynomial K)} (hT: (T:Set (Polynomial K))⊆close A w)
   (hA:aRk A) {P:uz jo} (hp:P.IsPrime)
   (hd: (pL P).natDegree=2)
   (hpoints : ∀ f∈T,Gp f∈qy nU P) :
   (gap A:ℚ)*T.card≤(p7 A:ℚ)*(2*ox P)+gap A:= by
 classical
 let cost:=2*ox P
 have hcost:0≤ cost:=vH (by decide) (affineDegree_nonneg P)
 have hn:=Wq hT hA ⌊cost⌋₊ fun i hi=> by
   apply (Nat.le_floor_iff hcost).mpr
   apply bv5 hT hp hpoints (node i) (w i) hi (c:=2) (by decide)
   exact fun _ hV _ hprime hdim hpts =>
     (aTZ (fun _ hf=>hT (hV hf)) hA hprime (by omega) hpts).2
 have hq: (gap A:ℚ)*T.card≤(p7 A:ℚ)*(⌊cost⌋₊ : ℚ)+gap A:= by exact_mod_cast hn
 exact hq.trans (Av (t8 (Nat.floor_le hcost)
   (zh (p7 A))) th)
theorem cOg {A w r budget} {T:oz (Polynomial K)} (hT: (T:Set (Polynomial K))⊆close A w)
    (hA:aRk A) (hr :r=1∨r=2) (F:vj r) (hg:bQ7 F budget)
    (hcover : ∀ f∈T,∃ i,Gp f∈(F.bY i).aN8) :
    (gap A:ℚ)*T.card≤(p7 A:ℚ)*(r*budget:ℕ)+(gap A:ℚ)*F.count:= by
  classical
  let part (i:Fin F.count) :=T.filter fun f=>Gp f∈(F.bY i).aN8
  have hc:T.card ≤ ∑ i,(part i).card:= by
    apply (xW (t:=univ.biUnion part) ?_).trans card_biUnion_le
    intro f hf
    obtain ⟨i,hi⟩:=hcover f hf
    exact mem_biUnion.mpr ⟨i,u9 _,mem_filter.mpr ⟨hf,hi⟩⟩
  have hone (i:Fin F.count) : (gap A:ℚ)*(part i).card ≤
      (p7 A:ℚ)*r*ox (F.bY i).ideal+gap A:= by
    have hsub: (part i:Set (Polynomial K))⊆close A w:= fun _ hf=>hT (mem_filter.mp hf).1
    have hp : ∀ f∈part i,Gp f∈qy nU (F.bY i).ideal :=
      fun _ hf=>zeroLocus_vanishingIdeal_le _ (mem_filter.mp hf).2
    rcases hr with h | h
    · have hh:=(aTZ hsub hA (hg.prime i) ((hg.dimension i).trans h) hp).1
      simpa only [h,Nat.cast_one,mul_one] using hh
    · have hh:=a8X hsub hA (hg.prime i) ((hg.dimension i).trans h) hp
      simpa only [h,Nat.cast_ofNat,vG] using hh
  have hq: (T.card:ℚ) ≤ ∑ i,((part i).card:ℚ) := by exact_mod_cast hc
  calc
    _≤(gap A:ℚ) * ∑ i,((part i).card:ℚ) :=t8 hq (zh _)
    _ = ∑ i,(gap A:ℚ)*(part i).card:=sH ..
    _≤_:=yQ fun i _=>hone i
    _=(p7 A:ℚ)*r*(∑ i,ox (F.bY i).ideal)+(gap A:ℚ)*F.count:= by
      rw [vi ,← sH,Ef ,nsmul_eq_mul,card_univ,Fintype.card_fin,p9 (F.count:ℚ)]
    _≤_:= by
      rw [Nat.cast_mul,← vG]
      exact Av (t8 hg.total
        (vH (zh _) (zh _))) th
end
end i4
end
section
namespace i4
noncomputable section
open Polynomial PolynomialDifferential Finset
open scoped BigOperators
def c1 :Prop :=
  ∀ A s cut,Rz s→s.m≤ s.m*A-N*s.B→cut≤ s.B+1→axY s cut →
    aWf A s≤aWw s cut
def c2 :Prop :=
  ∀ A s,Rz s→s.m≤ s.m*A-N*s.B → ∀ w:Node→K,
    Vv A s w≤n*aWf A s
def c3:Prop :=
  ∀ s,Rz s → ∀ Q,ato s Q →
    ∃ F:vj 2,bQQ s F∧cxn F Q
def c4 :Prop :=
 ∀ s,Rz s → ∀ F:vj 2,bQQ s F→bQ7 F (R₂ s)
def c5:Prop :=
  ∀ s,Rz s → ∀ Q,ato s Q →
    ∃ Q₁,bRZ s Q₁ ∧ ∀ f :(Polynomial K),f.degree<k →
      oZ Q f=0 → ¬ ae8 Q f →
      oZ Q₁ f=0
def c6:Prop :=
  ∀ s,Rz s → ∀ Q₁,bRZ s Q₁ →
    ∃ F:vj 1,cxu s F∧cxn F Q₁
def c7:Prop :=
 ∀ s,Rz s → ∀ F:vj 1,cxu s F→bQ7 F (R₁ s)
def c8:Prop :=
  ∀ s,Rz s → ∀ Q₁,bRZ s Q₁ →
    ∃ G:yJ (Polynomial K),G≠0∧G.natDegree≤H s*(H s-1) ∧
      ∀ f :(Polynomial K),f.degree<k→ oZ Q₁ f=0 →
        ¬ ae8 Q₁ f→G.eval f=0
end
end i4
end
section
namespace a9M
noncomputable section
open i4 (Jet alu)
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
abbrev LocalExponent:=LocalVariable 2 →₀ ℕ
def rowJet (e :LocalExponent) :Jet :=
 ⟨e (oK (1 :Fin 2)),e (oK (0:Fin 2)),e (localE 2)⟩
def aJn (e :LocalExponent) :ℤ :=
 (e (nI 2) :ℤ)-(rowJet e).a-(rowJet e).v
def aG9 (x :ℕ) (j:Jet) :ℤ:=(x :ℤ) - j.v
private def exponent (t h d l:ℕ) :LocalExponent :=
 uh (nI 2) t+Finsupp.single (localE 2) h +
  uh (oK (0:Fin 2)) d+Finsupp.single (oK (1 :Fin 2)) l
private theorem exponent_eq_iff (t h d l:ℕ) (e :LocalExponent) :
    exponent t h d l=e ↔
      t=e (nI 2)∧h=(rowJet e).a∧d=(rowJet e).b∧l=(rowJet e).c:= by
  classical
  constructor
  · intro he
    have atVar (v :LocalVariable 2) :=vl he v
    exact ⟨by simpa [exponent,localT,localE,localAux,localY] using atVar (localT 2),
      by simpa [exponent,rowJet,Jet.a,nI ,localE,localAux,oK ] using atVar (localE 2),
      by simpa [exponent,rowJet,Jet.b,localT,localE,localAux,localY] using
        atVar (oK  (0:Fin 2)),
      by simpa [exponent,rowJet,Jet.c,localT,localE,localAux,localY] using
        atVar (oK  (1 :Fin 2))⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    ext v
    rcases v with _ | (_ | j)
    · simp [exponent,nI,localE,localAux,oK]
    · simp [exponent,rowJet,Jet.a,nI,localE,localAux,oK]
    · fin_cases j <;> simp [exponent,rowJet,Jet.b,Jet.c,nI,localE,localAux,oK]
variable {F:Type*} [zc F]
private theorem eId (x a b c:ℕ) :
    GY 2 (0:F) 0 (wB x a ![b,c]) =
      ∑ h∈t3 (a+1),∑ j∈t3 (a-h+1),
        qU (exponent (x+h+j+2*(a-h-j)) h (b+j) (c+(a-h-j)))
          ((-1 :F)^(a-h-j)*(a.choose h:F)*((a-h).choose j:F)) := by
  classical
  let localX:xu F 2 :=c9 (nI 2)
  let hiddenTerm:xu F 2 :=localX*c9 (localE 2)
  let jetOne :xu F 2 :=c9 (oK (0:Fin 2))
  let jetTwo:xu F 2 :=c9 (oK (1 :Fin 2))
  let firstTerm:=localX*jetOne
  let secondTerm := -(localX^2*jetTwo)
  have h₀:GY 2 (0:F) 0 (c9 (some 0))=hiddenTerm+(firstTerm+secondTerm) := by
    simp [localCorrection,zi ,hiddenTerm,firstTerm,secondTerm,localX,jetOne,jetTwo]
    ac_rfl
  rw [wB,Fin.prod_univ_two,mD,mD,mD,
    pG,pG,pG,pG,h₀]
  simp only [unscaledLocalSubstitution_X,unscaledLocalSubstitution_Y_succ,C_0,t7,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  change localX^x*(hiddenTerm+(firstTerm+secondTerm))^a*(jetOne^b*jetTwo^c)= _
  rw [add_pow hiddenTerm (firstTerm+secondTerm),sH,vk]
  refine pQ rfl fun h _ => ?_
  rw [add_pow firstTerm secondTerm]
  simp only [sH,vk]
  refine pQ rfl fun j _ => ?_
  have hW:secondTerm=qU (uh (nI 2) 2 +
      uh (oK (1 :Fin 2)) 1) (-1) := by
    change -(c9 (nI 2)^2*c9 (oK (1 :Fin 2)))= _
    rw [ X_pow_eq_monomial]
    simp only [c9,monomial_mul_monomial,sI,map_neg]
  have hE :hiddenTerm=qU (uh (nI 2) 1 +
      uh (localE 2) 1) 1 := by simp [hiddenTerm,localX,c9]
  have hV:firstTerm=qU (uh (nI 2) 1 +
      uh (oK (0:Fin 2)) 1) 1 := by simp [firstTerm,localX,jetOne,c9]
  have hcast (n:ℕ) : (n:xu F 2)=qU 0 (n:F) := by
    rw [monomial_zero',map_natCast]
  rw [hE,hV,hW]
  simp only [localX,jetOne,jetTwo,X_pow_eq_monomial,monomial_pow,
    hcast,monomial_mul_monomial,sI,mul_one,one_pow]
  apply congrArg₂ (fun a b=>(qU a b:xu F 2))
  · apply Finsupp.ext
    intro v
    rcases v with _ | (_ | u)
    · simp [exponent,nI,localE,localAux,oK,zE,FR]
    · simp [exponent,nI,localE,localAux,oK]
    · fin_cases u <;>
        simp [exponent,nI,localE,localAux,oK,ze]
  · ring
theorem eH6 (x :ℕ) (j:Jet) (e :LocalExponent) :
    (GY 2 (0:ZMod i4.p) 0
       (wB x j.a ![j.b,j.c])).coeff e =
      if aJn e=aG9 x j then alu (rowJet e) j else 0:= by
  classical
  let r :=rowJet e
  let P:Prop :=aJn e=aG9 x j ∧
    (j.b≤ r.b∧j.c≤ r.c∧r.a+(r.b-j.b)+(r.c-j.c)=j.a)
  have hexp (h u:ℕ) (hh:h≤j.a) (hu:u≤j.a-h) :
      exponent (x+h+u+2*(j.a-h-u)) h (j.b+u) (j.c+(j.a-h-u))=e ↔
        P∧h=r.a∧u=r.b-j.b:= by
    rw [exponent_eq_iff]
    change (x+h+u+2*(j.a-h-u)=e (nI 2) ∧
      h=r.a∧j.b+u=r.b∧j.c+(j.a-h-u)=r.c) ↔
      ((e (nI 2) :ℤ) - r.a-(r.b+2*r.c:ℕ) =
       (x :ℤ)-(j.b+2*j.c:ℕ) ∧
         (j.b≤ r.b∧j.c≤ r.c∧r.a+(r.b-j.b)+(r.c-j.c)=j.a)) ∧
       h=r.a∧u=r.b-j.b
    omega
  rw [eId]
  simp_rw [coeff_sum,Dz]
  by_cases hp:P
  · obtain ⟨hg,hb,hc,ha⟩:=hp
    have hh:r.a≤j.a := by omega
    have hu:r.b-j.b≤j.a-r.a := by omega
    rw [LR r.a (Finset.mem_range.mpr (by omega))]
    · rw [Finset.sum_eq_single_of_mem (r.b-j.b) (Finset.mem_range.mpr (by omega))]
      · rw [Kc  ((hexp _ _ hh hu).2 ⟨⟨hg,hb,hc,ha⟩,rfl,rfl⟩),Kc  hg]
        change _=alu r j
        rw [alu,Kc  ⟨hb,hc,ha⟩,show j.a-r.a-(r.b-j.b)=r.c-j.c by omega]
      · intro u hmem hne
        rw [yL  (fun he=>hne ((hexp _ _ hh (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem))).1 he).2.2)]
    · intro h hmem hne
      apply y5
      intro u humem
      rw [yL (fun he=>hne ((hexp _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp humem))).1 he).2.1)]
  · have hz := fun h u (hh:h≤j.a) (hu:u≤j.a-h) he =>
      hp ((hexp h u hh hu).1 he).1
    have hzero : (if aJn e=aG9 x j then alu r j else 0)=0:= by
      split
      · rename_i hg
        exact yL (fun hb=>hp ⟨hg,hb⟩)
      · rfl
    rw [hzero]
    apply y5
    intro h hmem
    apply y5
    intro u humem
    rw [yL (hz h u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp humem)))]
end
end a9M
end
section
namespace a9M
noncomputable section
open scoped BigOperators Matrix
theorem fS3 {F I:Type*} [Field F] [Fintype I]
    {R C:I→Type*} [∀ i,Fintype (C i)] [DecidableEq I]
    (M : ∀ i,Matrix (R i) (C i) F) :
    (z7 M).rank ≤ ∑ i,(M i).rank := by
  let Φ:=(z7 M).mulVecLin
  let φ:= fun i=>(M i).mulVecLin
  let project :Φ.range →ₗ[F] ∀ i,(φ i).range :=
    { toFun y i:=⟨fun r=>y.val ⟨i,r⟩,by
        obtain ⟨v,hv⟩:=y.property
        refine ⟨fun c=>v ⟨i,c⟩,?_⟩
        rw [← hv]
        funext r
        change (∑ c:C i,M i r c*v ⟨i,c⟩) =
          ∑ j:t5 C,z7 M ⟨i,r⟩ j*v j
        rw [← Finset.univ_sigma_univ,Finset.sum_sigma,Finset.sum_eq_single i]
        · simp [KI]
        · intro j _ hji
          apply y5
          intro c _
          rw [Iw _ _ _ (Ne.symm hji),uW]
        · simp⟩
      map_add' x y := by ext i r; rfl
      map_smul' t x := by ext i r; rfl }
  have hinj:sS project := by
    intro x y h
    apply xm
    funext ⟨i,r⟩
    exact wA (oD uJ (wA h i)) r
  change qJ F Φ.range ≤ ∑ i,qJ F (φ i).range
  exact (FU hinj).trans_eq
    (Module.finrank_pi_fintype F)
end
end a9M
end
section
namespace apQ
noncomputable section
open i4 PolynomialDifferential
open scoped BigOperators Polynomial
abbrev Equation :=qx K 2
def RG:(Polynomial K) →+* nU :=
 (xL FX nU).comp (xL (Polynomial K) FX)
def dR (G:Equation) :qx nU 2 :=
 lV oq G
def initial (G:Equation) :BL 2 :=
 initialJetEquation lI (dR G)
def T4 (G:Equation) :BL 2 :=
 initialJetSeparant lI (dR G)
def ahT (f :(Polynomial K)) :Fin 3→nU :=
 polynomialJet lI (f.map oq)
def bmP (G:Equation) (τ l:ℕ) :BL 2 :=
 commonTaylorNumerator lI (dR G) τ l
abbrev bmO (G:Equation) (l:Fin k) :BL 2 :=
 bmP G t l.val
def bns (G:Equation) (τ:ℕ) {L:ℕ} (i:Fin L) :BL 2 :=
  ∑ l:Fin L,ov (((nX-Polynomial.C lI)^l.val).coeff i.val) *
    bmP G τ l.val
abbrev VT (G:Equation) (i:Fin k) :BL 2 :=
 bns G t i
def bY (G:Equation) (P:BL 2) :nq 2 :=
 ⟨P,T4 G^t,VT G⟩
structure bQP (Q:Equation) where
 count:ℕ
 source :Fin count→Equation
 equation :Fin count→BL 2
 source_irreducible : ∀ i,Irreducible (source i)
 source_dvd : ∀ i,source i∣Q
 irreducible : ∀ i,Irreducible (equation i)
 component : ∀ i,equation i∣initial (source i)
 regular : ∀ i,¬ equation i∣T4 (source i)
 bKQ: (∏ i,equation i)∣initial Q
 Eh : ∀ f :(Polynomial K),ae8 Q f →
  ∃ i,oZ (source i) f=0 ∧
    cy (ahT f) (equation i)=0 ∧
    cy (ahT f) (T4 (source i))≠0
end
end apQ
end
section
namespace apQ
noncomputable section
open i4 Polynomial PolynomialDifferential
open scoped BigOperators
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
theorem ayP:Et 2 k t:= by
 intro l
 have hl:=l.isLt
 unfold t
 omega
theorem bch:sS RG :=
 (xL FX nU).injective.comp (GR (Polynomial K) FX)
theorem b6h (G:Equation) :
    initial G=lV RG (G1 K (Fin 3) G) := by
  let a :Equation →+* BL 2 :=
    (qm (fun j:t6 (Fin 3)=>j.elim (ov lI)
      c9)).toRingHom.comp (lV oq)
  let b:Equation →+* BL 2 :=(lV RG).comp
    (G1 K (Fin 3)).toAlgHom.toRingHom
  have he :a=b:= by
    apply Ar
    · intro c
      change a (ov c)=b (ov c)
      simp [a,b]
      rfl
    · intro j
      cases j with
      | none =>
        simp [a,b]
        rfl
      | some j=>simp [a,b]
  exact vl he G
theorem b6i:sS initial := by
 intro P Q h
 rw [b6h,b6h] at h
 exact (G1 K (Fin 3)).injective
  (MvPolynomial.map_injective _ bch h)
theorem b6j {G:Equation} (hG:G≠0) :initial G≠0:= by
 intro h
 apply hG
 exact b6i (h.trans (by simp [initial,dR,initialJetEquation]))
private theorem auQ (P:(Polynomial K)) : (P.map oq).eval lI=RG P:= by
 rw [eval_map]
 change eval₂RingHom oq lI P=RG P
 have h:eval₂RingHom oq lI=RG:= by
   apply Polynomial.ringHom_ext
   · intro a
     change eval₂ oq lI (lJ a)=RG (lJ a)
     rw [eval₂_C]
     rfl
   · change eval₂ oq lI nX=RG nX
     rw [eval₂_X]
     rfl
 rw [h]
theorem bHS (G:Equation) (f :(Polynomial K)) :
   cy (ahT f) (initial G) =
     RG (oZ G f) := by
 rw [initial,← Gr,aeval_initialJetEquation,ahT,
   ← eval_differentialSpecialization,dR,← map_differentialSpecialization,auQ]
theorem eom (G:Equation) (f :(Polynomial K)) :
   cy (ahT f) (T4 G) =
     RG (oZ (separant G (aU 2)) f) := by
 have he :T4 G=initial (separant G (aU 2)) := by
   rw [T4,initialJetSeparant,initial,dR,dR,map_separant]
   rfl
 rw [he,bHS]
private theorem dMx (G:Equation) (u:Fin 3→nU) {L:ℕ} (i:Fin L) :
    (yo lI (dR G) L u).coeff i.val =
      ∑ l:Fin L,((nX-Polynomial.C lI)^l.val).coeff i.val *
        rationalTaylorCoefficient lI (dR G) u l.val := by
  rw [yo ,centeredCoefficientPrefix,zd ,finsetSum_coeff]
  apply pQ rfl
  intro l _
  rw [taylor_monomial,coeff_C_mul,map_neg,← sub_eq_add_neg,p9]
private theorem d1Z (G:Equation) (u:Fin 3→nU)
   (h:cy u (T4 G)≠0) {L τ:ℕ}
   (hτ:Et 2 L τ) (i:Fin L) :
   cy u (bns G τ i) /
     cy u (T4 G^τ) =
     (yo lI (dR G) L u).coeff i.val := by
 have hpow:cy u (T4 G)^τ≠0:=pow_ne_zero _ h
 rw [dMx,bns,zd ,pG,Finset.sum_div]
 apply pQ rfl
 intro l _
 rw [mD,MvPolynomial.eval_C,bmP]
 rw [← Gr (f :=u),
   aeval_commonTaylorNumerator lI (dR G) u (hτ l) h]
 change _ *(cy u (T4 G)^τ*_) /
   cy u (T4 G)^τ= _
 field_simp
theorem cFr (G:Equation) (P:BL 2) (u:Fin 3→nU)
  (h:cy u (T4 G)≠0) (i:Fin k) :
  (bY G P).output u i=(yo lI (dR G) k u).coeff i.val := by
 simp only [Chart.output,bY]
 exact d1Z G u h (L:=k) (τ:=t) ayP i
private theorem fUf {L:ℕ} (P:(Polynomial nU)) (hp:P.degree<L) (j:ℕ) :
   (∑ i:Fin L,(i.val.choose j:nU)*lI ^(i.val-j)*P.coeff i.val) =
     (vZ j P).eval center := by
 rw [hasseDeriv_apply,← Polynomial.sum_fin
   (fun i c=>monomial (i - j) ((i.choose j:nU)*c)) (by simp) hp,eval_finsetSum]
 apply pQ rfl
 intro i _
 rw [eval_monomial]
 ring
set_option maxRecDepth 200000 in
theorem a2o (G:Equation) (P:BL 2) (u:Fin 3→nU)
  (h:cy u (T4 G)≠0) (j:Fin 3) :
  awb ((bY G P).output u) j.val=u j:= by
 let U:=yo lI (dR G) k u
 have hout: (bY G P).output u=(fun i:Fin k=>U.coeff i.val) := by
  funext i
  exact cFr G P u h i
 have he :awb ((bY G P).output u) j.val=awb (fun i=>U.coeff i.val) j.val :=
  oD (fun y :Fin k→nU=>awb y j.val) hout
 have hd:U.degree<k :=degree_centeredCoefficientPrefix_lt _ _ _
 have hj:awb (fun i=>U.coeff i.val) j.val=(vZ j.val U).eval center :=
  fUf (L:=k) U hd j.val
 refine he.trans (hj.trans ?_)
 exact wA (polynomialJet_rationalTaylorPolynomial lI (dR G)
  (by decide :2<k) u) j
theorem dIj (G:Equation) (P:BL 2) (f :(Polynomial K))
  (hf :f.degree<k) (hg:oZ G f=0)
  (hsep:cy (ahT f) (T4 G)≠0) :
  (bY G P).output (ahT f)=Gp f := by
 have hsol:oZ (dR G) (f.map oq)=0:= by
  rw [dR,← map_differentialSpecialization,hg,Polynomial.map_zero]
 have hsep' : jetEvaluation (separant (dR G) (aU 2)) lI (ahT f)≠0:= by
  simpa only [T4,← Gr,aeval_initialJetSeparant] using hsep
 have hd: (f.map oq).degree<k :=(Polynomial.degree_map_eq_of_injective embed.injective f) ▸ hf
 let:CharP nU p:=charP_of_injective_ringHom embed.injective p
 have hbin (i:ℕ) (hlo:2< i) (hhi:i<k) : (i.choose 2 :nU)≠0 :=
  yP.bQq.c1j 2 th i hlo (Nat.lt_succ_of_lt hhi)
 have hrec:=rationalTaylorPolynomial_polynomialJet lI (dR G) (f.map oq)
  hsol hsep' hd hbin
 funext i
 rw [cFr G P (ahT f) hsep i,ahT,hrec,zm]
 rfl
end
end apQ
end
section
namespace apQ
noncomputable section
open i4 PolynomialDifferential MvPolynomial
open scoped BigOperators
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
private theorem dl3 {σ R S:Type*} [CommSemiring R] [CommSemiring S]
  (φ:R →+* S) (hφ:sS φ) (w:σ→ℕ) (P:u5 σ R) :
  (lV φ P).weightedTotalDegree w=P.weightedTotalDegree w:= by
 unfold Au
 rw [support_map_of_injective P hφ]
theorem b6k (w:Fin 3→ℕ) (G:Equation) :
  (initial G).weightedTotalDegree w=G.weightedTotalDegree (fun j=>j.elim 0 w) := by
 rw [b6h,dl3 _ bch,weightedTotalDegree_optionEquivRight]
private theorem b7J (w:t6 (Fin 3)→ℕ) (G:Equation) :
  (dR G).weightedTotalDegree w=G.weightedTotalDegree w :=
 dl3 oq embed.injective w G
private theorem cX0 (G:Equation) :jetTotalDegree (dR G)=jetTotalDegree G :=
 b7J jetDegreeWeight G
private theorem eww (G:Equation) :
  jetDegree (dR G) (aU 2)=jetDegree G (aU 2) := by
 simpa only [jetDegree,t4] using
  b7J (vw (some (aU 2)) 1) G
theorem eHq {s :lz} {G Q:Equation} (hQ:ato s Q) (h:G∣Q) :
  ato s G:= by
 refine ⟨ne_zero_of_dvd_ne_zero hQ.1 h,
  (Fz jetDegreeWeight h hQ.1).trans hQ.2.1,
  (Fz Cy h hQ.1).trans hQ.2.2.1,?_⟩
 have htop:=Fz (vw (some (aU 2)) 1) h hQ.1
 rw [t4 ,t4] at htop
 exact htop.trans hQ.2.2.2
private theorem gCt: (fun j:t6 (Fin 3)=>j.elim 0 (1 :Fin 3→ℕ)) =
  jetDegreeWeight:= by
 funext j
 cases j <;> rfl
private theorem gCe : (fun j:t6 (Fin 3) =>
  j.elim 0 (vw (aU 2) 1))=vw (some (aU 2)) (1 :ℕ) := by
 funext j
 cases j <;> simp [Pi.single_apply]
theorem d52 {s :lz} {Q:Equation} (hQ:ato s Q) (F:bQP Q) :
   (∑ i,(F.equation i).totalDegree)≤ s.B ∧
   (∑ i,(F.equation i).weightedTotalDegree oj)≤ s.J ∧
   (∑ i,(F.equation i).degreeOf (aU 2))≤ s.C:= by
 have hn:=b6j hQ.1
 have h (w:Fin 3→ℕ) :
     (∑ i,(F.equation i).weightedTotalDegree w)≤(initial Q).weightedTotalDegree w :=
   sum_weightedTotalDegree_le_of_prod_dvd w Finset.univ F.equation hn F.bKQ
 have ht:=h (1 :Fin 3→ℕ)
 have hi:=h oj
 have hc:=h (vw (aU 2) 1)
 rw [b6k,gCt] at ht
 rw [b6k] at hi
 rw [b6k,gCe,t4] at hc
 simp only [zS] at ht
 simp only [t4] at hc
 exact ⟨ht.trans hQ.2.1,hi.trans hQ.2.2.1,hc.trans hQ.2.2.2⟩
theorem d5P {Q:Equation} (F:bQP Q) :
  F.count ≤ ∑ i,(F.equation i).totalDegree := by
 classical
 have h (i:Fin F.count) :1≤(F.equation i).totalDegree := by
  by_contra! hh
  have hdeg: (F.equation i).totalDegree=0:= by omega
  have he :=totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hz : (F.equation i).coeff 0≠0:= fun hz =>
    (F.irreducible i).ne_zero (he.trans (by rw [hz,p6]))
  exact (F.irreducible i).not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hz).map ov)
 calc
  F.count = ∑ _:Fin F.count,(1 :ℕ) := by simp
  _≤_:=yQ fun i _=>h i
private theorem cJR {P:BL 2} {d:ℕ}
    (hP:P.weightedTotalDegree oj≤d) :P.degreeOf (aU 2)≤d/2 := by
  classical
  apply degreeOf_le_iff.mpr
  intro m hm
  have hweight:2*m (aU 2)≤qM oj m:= by
    rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
    have hsum:m (aU 2)•(aU 2).val ≤ ∑ i,m i•oj i :=
      Finset.single_le_sum (fun i _=>Nat.zero_le (m i•oj i))
        (u9 (aU 2))
    simpa only [Fin.val_last,C5 ,zE 2] using hsum
  have h:=hweight.trans ((Ee oj hm).trans hP)
  omega
private theorem bX2 (G:Equation) {L τ:ℕ} (i:Fin L) (w:Fin 3→ℕ) (d:ℕ)
  (h : ∀ l:Fin L,(bmP G τ l.val).weightedTotalDegree w≤d) :
  (bns G τ i).weightedTotalDegree w≤d:= by
 classical
 apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
 rw [bns]
 apply Gi
 intro l _
 apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
 apply (weightedTotalDegree_mul_le _ _ _).trans
 simpa only [weightedTotalDegree_C,t7] using h l
private theorem b6d:amZ.kO 0 1 3=i4.indexWeight:= by
 funext i
 cases i <;> simp [amZ.kO,Cy]
private theorem cF3:amZ.U6 0 1 (2+1)=Fin.val := by
 funext i
 simp [amZ.U6]
private theorem cXZ {s :lz} {G:Equation} (hG:ato s G) :
  (dR G).weightedTotalDegree (amZ.kO 0 1 3)≤ s.J:= by
 rw [b7J,b6d]
 exact hG.2.2.1
private theorem gpy {s :lz} {G:Equation} (hG:ato s G) :
  (T4 G).weightedTotalDegree oj≤ s.J - 2 := by
 simpa only [T4,cF3,t7,sI] using
  (amZ.b6g 0 1 lI (dR G)).trans
    (v9 (cXZ hG) (0+1*2))
private theorem dGD {s :lz} (hs :Rz s) {G:Equation}
  (hG:ato s G) (l:Fin k) :
  (bmO G l).weightedTotalDegree oj≤D s := by
 have hJ:=hs.index_top
 have hC:=hs.top_pos
 have hcap:0+1*2≤ s.J:= by omega
 have h:=amZ.dN8 0 1 s.J k t lI (dR G)
  ayP hcap (cXZ hG) l
 have hl:l.val≤k - 1 := by have :=l.isLt; omega
 have hi: (bmO G l).weightedTotalDegree oj≤t*(s.J - 2)+l.val := by
  simpa only [bmP,cF3,t7,xI,sI] using h
 exact hi.trans (x7 hl _)
private theorem dGF {s :lz} {G:Equation} (hG:ato s G) (l:Fin k) :
  (bmO G l).totalDegree≤a₀ s := by
 apply (totalDegree_commonTaylorNumerator_le lI (dR G) (ayP l)).trans
 rw [rationalTaylorCutDegreeBound,cX0]
 exact x7 (oY _ (v9 hG.2.1 1)) _
theorem b0p {s :lz} {G:Equation} (hG:ato s G) :
    bHP s (T4 G^t) := by
  have ht: (T4 G).totalDegree≤ s.B - 1 := by
    apply (totalDegree_initialJetSeparant_le lI (dR G)).trans
    rw [cX0]
    exact v9 hG.2.1 1
  have htop: (T4 G).degreeOf (aU 2)≤ s.C - 1 := by
    apply (Gn lI (dR G)).trans
    change jetDegree (dR G) (aU 2) - 1≤ s.C - 1
    rw [eww]
    exact v9 hG.2.2.2 1
  have hi: (T4 G^t).weightedTotalDegree oj≤D s :=
    ((weightedTotalDegree_pow_le oj _ _).trans
      (oY _ (gpy hG))).trans (yl _ _)
  refine ⟨(totalDegree_pow _ _).trans ((oY _ ht).trans ?_),hi,?_⟩
  · simpa only [a₀,ze] using yl (t*(s.B - 1)) 1
  · apply le_min
    · exact (degreeOf_pow_le _ _ _).trans
        ((oY _ htop).trans (yl _ _))
    · exact cJR hi
theorem eFC {s :lz} (hs :Rz s) {G:Equation} (hG:ato s G)
   (hTop : ∀ l,(bmO G l).degreeOf (aU 2)≤t*(s.C - 1)+k - 2)
   (i:Fin k) :bHP s (VT G i) := by
 have hi:=bX2 G (τ:=t) i oj (D s) (dGD hs hG)
 refine ⟨?_,hi,le_min ?_ (cJR hi)⟩
 · rw [← zS]
   apply bX2 (τ:=t)
   intro l
   simpa only [zS] using dGF hG l
 · rw [← t4]
   apply bX2 (τ:=t)
   intro l
   simpa only [t4] using hTop l
end
end apQ
end
section
namespace a9M
noncomputable section
open i4 (Rz axY Jet apU aCq aTf GU alu aWw p)
open PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators Matrix
local instance :Fact (Nat.Prime p) :=⟨KoalaBear.is_prime⟩
abbrev bjT (s :lz) :=Unit×LowContactIndex 2 s.m
abbrev bAg (A:ℕ) (s :lz) :=apU A s
private def origin (A:ℕ) (s :lz) :Matrix (bjT s) (bAg A s) (ZMod p) :=
 vh s.m (fun _:Unit=>0) (fun _=>0) (oy A s)
private theorem caO {A s} (r :bjT s) (j:bAg A s) :
    origin A s r j =
      if aJn r.2.val=aG9 j.2.val j.1.val then
        alu (rowJet r.2.val) j.1.val else 0:= by
  rw [origin,localConstraintMatrix_apply,Gk]
  exact eH6 j.2.val j.1.val r.2.val
abbrev sP (s :lz) (cut:ℕ) :=(q:Fin cut)×Fin (s.m+s.J-q.val)
private def balance {s cut} (i:sP s cut) :ℤ:=(i.2.val :ℤ) - s.J
private structure bjo (s :lz) (cut q:ℕ) (g:ℤ) :Prop where
 cV:q<cut
 lower : -(s.J:ℤ)≤g
 upper :g+q<(s.m:ℤ)
private def bml {s cut q g} (h:bjo s cut q g) :sP s cut :=
 ⟨⟨q,h.cV⟩,⟨(g+s.J).toNat,by
   change (g+s.J).toNat<s.m+s.J-q
   have :=h.lower
   have :=h.upper
   omega⟩⟩
private theorem bBs {s cut q g} (h:bjo s cut q g) :
  balance (bml h)=g:= by
 have :=h.lower
 simp only [balance,bml]
 omega
private theorem dzc {s cut} {i j:sP s cut}
  (hq:i.1.val=j.1.val) (hg:balance i=balance j) :i=j:= by
 rcases i with ⟨qi,ui⟩
 rcases j with ⟨qj,uj⟩
 have hgrade :qi=qj:=Fin.ext hq
 subst qj
 have hoffset :ui=uj:=Fin.ext (by simp only [balance] at hg; omega)
 subst uj
 rfl
private theorem cfQ {s :lz} (r :bjT s) :
   rowJet r.2.val∈aCq s.m (rowJet r.2.val).q (aJn r.2.val) := by
 let j:=rowJet r.2.val
 have hcontact :=r.2.property
 rw [localContactOrder_eq] at hcontact
 change r.2.val (nI 2)+2*j.a<s.m at hcontact
 have hweight:aJn r.2.val+(j.v :ℤ)+3*(j.a :ℤ) =
     (r.2.val (nI 2) :ℤ)+2*(j.a :ℤ) := by
   change (r.2.val (nI 2) :ℤ) - j.a - j.v+j.v+3*j.a= _
   omega
 refine Finset.mem_filter.mpr ⟨?_,by rw [hweight]; omega⟩
 change j∈(t3 (j.q+1)).sigma
   (fun c=>(t3 (j.q-c+1)).sigma fun b => {j.q-(b+c)})
 generalize j=i
 rcases i with ⟨c,b,a⟩
 simp only [Finset.mem_sigma,Finset.mem_range,Finset.mem_singleton,Jet.q,Jet.a,Jet.b,Jet.c]
 omega
private theorem caP {A s cut} (hs :Rz s) (htail:axY s cut)
   (r :bjT s) (j:bAg A s) (hn:origin A s r j≠0) :
   (rowJet r.2.val).q=j.1.val.q∧aJn r.2.val=aG9 j.2.val j.1.val ∧
     bjo s cut j.1.val.q (aG9 j.2.val j.1.val) := by
 let i:=rowJet r.2.val
 let c:=j.1.val
 have hg:aJn r.2.val=aG9 j.2.val c:= by
   by_contra hn'
   exact hn (by rw [caO,yL hn'])
 have hbc:c.b≤ i.b∧c.c≤ i.c∧i.a+(i.b-c.b)+(i.c-c.c)=c.a := by
   by_contra hn'
   exact hn (by rw [caO,Kc hg,alu,yL hn'])
 obtain ⟨hb,hc,ha⟩:=hbc
 have hq:i.q=c.q:= by simp only [Jet.q]; omega
 have hcontact :=r.2.property
 rw [localContactOrder_eq] at hcontact
 change r.2.val (nI 2)+2*i.a<s.m at hcontact
 have heq : (r.2.val (nI 2) :ℤ) - i.a-(i.b+2*i.c:ℕ) =
     (j.2.val :ℤ)-(c.b+2*c.c:ℕ) :=hg
 have hsmall:c.a<s.m:= by omega
 have hgrade :c.q<cut:= by
   by_contra! hbig
   exact (Nat.not_le_of_gt hsmall) (htail c j.1.property hbig)
 have hv :=(hs.support c j.1.property).2.1
 refine ⟨hq,hg,hgrade,?_,?_⟩
 · change -(s.J:ℤ)≤(j.2.val :ℤ) - c.v
   change c.v≤ s.J at hv
   omega
 · change (j.2.val :ℤ)-(c.b+2*c.c:ℕ)+(c.a+c.b+c.c:ℕ)<(s.m:ℤ)
   omega
private def bbE (A:ℕ) (s :lz) :oz (bjT s) :=
 localConstraintSupportedRows s.m (fun _:Unit=>(0:ZMod p)) (fun _=>0) (oy A s)
private def blj (A:ℕ) (s :lz) :oz (bAg A s) := by
 classical
 exact Finset.univ.filter fun j => ∃ r,origin A s r j≠0
private theorem cAD {A s cut} (hs :Rz s) (htail:axY s cut)
  (r :bbE A s) :
  bjo s cut (rowJet r.val.2.val).q (aJn r.val.2.val) := by
 obtain ⟨j,hj⟩:=(mem_localConstraintSupportedRows_iff _ _ _ _ _).mp r.property
 obtain ⟨hq,hg,h⟩:=caP hs htail r.val j hj
 rwa [hq,hg]
private theorem cAB {A s cut} (hs :Rz s) (htail:axY s cut)
  (j:blj A s) :
  bjo s cut j.val.1.val.q (aG9 j.val.2.val j.val.1.val) := by
 classical
 obtain ⟨r,hr⟩:=(Finset.mem_filter.mp j.property).2
 exact (caP hs htail r j.val hr).2.2
private abbrev bQn {s cut} (i:sP s cut) :Type := ↥(aCq s.m i.1.val (balance i))
private abbrev bQk {s cut} (i:sP s cut) :Type := ↥(aTf s i.1.val (balance i))
private def c83 {A s cut} (hs :Rz s) (htail:axY s cut) (r :bbE A s) :
   t5 (bQn (s :=s) (cut:=cut)) :=
 let h:=cAD hs htail r
 ⟨bml h,⟨rowJet r.val.2.val,by
   change rowJet r.val.2.val ∈
     aCq s.m (rowJet r.val.2.val).q (balance (bml h))
   rw [bBs]
   exact cfQ r.val⟩⟩
private def cGM {A s cut} (hs :Rz s) (htail:axY s cut) (j:blj A s) :
   t5 (bQk (s :=s) (cut:=cut)) :=
 let h:=cAB hs htail j
 ⟨bml h,⟨j.val.1.val,by
   apply Finset.mem_filter.mpr
   refine ⟨j.val.1.property,rfl,?_⟩
   rw [bBs]
   simp [aG9]⟩⟩
private def Bs (s :lz) (cut:ℕ) :
  Matrix (t5 (bQn (s :=s) (cut:=cut))) (t5 (bQk (s :=s) (cut:=cut)))
   (ZMod p) :=
 z7 fun i=>GU s i.1.val (balance i)
private theorem eJj {s cut} (r :t5 (bQn (s :=s) (cut:=cut)))
  (c:t5 (bQk (s :=s) (cut:=cut))) (h:r.1=c.1) :
  Bs s cut r c=alu r.2.val c.2.val := by
 rcases r with ⟨i,r⟩
 rcases c with ⟨j,c⟩
 change i=j at h
 subst j
 exact KI _ _ _ _
private theorem eIc {A s cut} (hs :Rz s) (htail:axY s cut) :
   (origin A s).submatrix (uJ :bbE A s→_) (uJ :blj A s→_) =
     (Bs s cut).submatrix (c83 hs htail) (cGM hs htail) := by
 ext r c
 let i:=c83 hs htail r
 let j:=cGM hs htail c
 change origin A s r.val c.val=Bs s cut i j
 have hr :balance i.1=aJn r.val.2.val :=
   bBs (cAD hs htail r)
 have hc:balance j.1=aG9 c.val.2.val c.val.1.val :=
   bBs (cAB hs htail c)
 by_cases hij:i.1=j.1
 · rw [eJj i j hij,caO,Kc (hr.symm.trans ((oD balance hij).trans hc))]
   rfl
 · have hz :origin A s r.val c.val=0:= by
     by_contra hn
     obtain ⟨hq,hg,_⟩:=caP hs htail r.val c.val hn
     exact hij (dzc hq (hr.trans (hg.trans hc.symm)))
   rw [hz]
   exact (Iw _ _ _ hij).symm
private theorem eIa (A:ℕ) (s :lz) :
  (origin A s).rank =
    ((origin A s).submatrix (uJ :bbE A s→_) id).rank := by
 symm
 apply Matrix.rank_submatrix_eq_of_ne_zero_mem_range
 exact localConstraintMatrix_ne_zero_mem_range _ _ _ _
private theorem gxA (A:ℕ) (s :lz) :
    ((origin A s).submatrix (uJ :bbE A s→_) id).rank ≤
      ((origin A s).submatrix (uJ :bbE A s→_)
        (uJ :blj A s→_)).rank := by
  classical
  apply yP.C52.fTe
  intro j
  by_cases hj:j∈blj A s
  · exact Or.inr ⟨⟨j,hj⟩,rfl⟩
  · left
    funext r
    change origin A s r.val j=0
    by_contra hn
    exact hj (Finset.mem_filter.mpr ⟨u9 _,r.val,hn⟩)
private theorem eJk (s :lz) (cut:ℕ) : (Bs s cut).rank≤aWw s cut:= by
 calc
  (Bs s cut).rank ≤ ∑ i:sP s cut,(GU s i.1.val (balance i)).rank :=
    fS3 (fun i:sP s cut=>GU s i.1.val (balance i))
  _=aWw s cut:= by
    rw [Fintype.sum_sigma]
    simp only [aWw,balance,Finset.sum_fin_eq_sum_range]
    refine pQ rfl fun q hq => ?_
    rw [dite_eq_left (Finset.mem_range.mp hq)]
    refine pQ rfl fun u hu => ?_
    rw [dite_eq_left (Finset.mem_range.mp hu)]
    rfl
theorem proof :i4.c1 := by
 intro A s cut hs _ _ htail
 change (origin A s).rank≤aWw s cut
 rw [eIa]
 apply (gxA A s).trans
 rw [eIc hs htail]
 exact (G9 _ _ _).trans (eJk s cut)
end
end a9M
end
section
namespace cw9
noncomputable section
open i4 MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators
private theorem eyF {s :lz} (hs :Rz s) {c b a :ℕ}
   (h: (⟨c,b,a⟩:Jet)∈s.E) {a' : ℕ} (ha :a' ≤ a) :
   (⟨c,b,a'⟩:Jet)∈s.E := by
 induction a with
 | zero =>
   rw [Kl ha]
   exact h
 | succ a ih =>
   rcases Nat.eq_or_lt_of_le ha with hEq | hlt
   · rw [hEq]
     exact h
   · exact ih (hs.lower _ h (Nat.succ_pos a)) (wR hlt)
private def bhv (F:Type*) [Field F] (A:ℕ) (s :lz) :
  zg F (qx F 2) :=
 z8 F (Df fun i:apU A s=>(oy A s i).polynomial)
private theorem dNL {F:Type*} [Field F] {A:ℕ} {s :lz}
  (i:apU A s) : (oy A s i).polynomial∈bhv F A s :=
 Submodule.subset_span (Set.mem_range_self i)
private theorem gDP {F:Type*} [Field F] {A:ℕ} {s :lz}
    (hs :Rz s) (center received :F) (i:apU A s) :
    globalPointTranslation center received (oy A s i).polynomial∈bhv F A s := by
  classical
  let col:=oy A s i
  change globalPointTranslation center received col.polynomial∈bhv F A s
  rw [Gk]
  simp only [wB,mD,pG,yU,globalPointTranslation_X,
    globalPointTranslation_Y_zero,globalPointTranslation_Y_succ]
  rw [add_comm (ov center),add_comm (ov received),add_pow,add_pow,
    vk,vk]
  apply Gi
  intro x hx
  rw [sH,vk]
  apply Gi
  intro a ha
  have hx' : x≤ i.2.val :=wR (Finset.mem_range.mp hx)
  have ha' : a≤ i.1.val.a :=wR (Finset.mem_range.mp ha)
  let j:Jet:=⟨i.1.val.c,i.1.val.b,a⟩
  have hj:j∈s.E := by
    rcases i with ⟨⟨⟨c,b,a₀⟩,hi⟩,i⟩
    exact eyF hs hi ha'
  have hq:j.q≤ i.1.val.q :=
    C4 (C4 ha' _) _
  have hwidth :width A s i.1.val≤width A s j :=
    C4 (Nat.sub_le_sub_left (oY N hq) _) _
  let l:apU A s :=⟨⟨j,hj⟩,⟨x,(hx'.trans_lt i.2.isLt).trans_le hwidth⟩⟩
  let coeff :F:=center^(col.x - x)*(col.x.choose x :F) *
    received^(col.y₀-a)*(col.y₀.choose a :F)
  have hterm :
      (c9 none^x*ov center^(col.x - x)*(col.x.choose x :qx F 2) *
        (c9 (some 0)^a*ov received^(col.y₀-a) *
          (col.y₀.choose a :qx F 2))) *
        (∏ j,c9 (some j.succ)^col.higher j) =
      coeff•(oy A s l).polynomial:= by
    rw [smul_eq_C_mul,Gk]
    change _=ov coeff*wB x a col.higher
    simp only [coeff,wB,mD,pG,map_natCast]
    ac_rfl
  rw [hterm]
  exact (bhv F A s).smul_mem coeff (dNL l)
private def aWq {F:Type*} [Field F] (A:ℕ) (s :lz)
  (center received :F) :Matrix (LowContactIndex 2 s.m) (apU A s) F :=
 fun row i=>localConstraintCoordinatesAt s.m center received (oy A s i).polynomial row
private theorem eMv {F:Type*} [Field F] {A:ℕ} {s :lz}
   (hs :Rz s) (center received :F) :
   (aWq A s center received).rank≤(aWq A s (0:F) 0).rank := by
 classical
 let L:=localConstraintCoordinatesAt (R:=F) (d:=2) s.m 0 0
 have hmap : (bhv F A s).map L =
     z8 F (Df (aWq A s (0:F) 0).col) := by
   rw [bhv,Submodule.map_span,← Set.range_comp]
   rfl
 have hspan:z8 F (Df (aWq A s center received).col) ≤
     z8 F (Df (aWq A s (0:F) 0).col) := by
   apply Submodule.span_le.mpr
   rintro _ ⟨i,rfl⟩
   rw [← hmap]
   exact ⟨globalPointTranslation center received (oy A s i).polynomial,
     gDP hs center received i,
     (yP.C42.dPU s.m center received (oy A s i).polynomial).symm⟩
 rw [G5 ,G5]
 have :=FiniteDimensional.span_of_finite (K:=F)
   (Set.finite_range (aWq A s (0:F) 0).col)
 exact Il hspan
private theorem dPe {R S ι κ:Type*} [zc R] [zc S]
   (φ:R →+* S) (m:ℕ) (centers received :ι→R) (cols :κ→SourceColumn 2) :
   (vh m centers received cols).map φ =
     vh m (fun i=>φ (centers i)) (fun i=>φ (received i)) cols := by
 ext row j
 simp only [Matrix.map_apply,localConstraintMatrix_apply]
 rw [← Aa ,map_unscaledLocalSubstitution]
 simp [SourceColumn.polynomial]
set_option maxHeartbeats 800000 in
private theorem eEu (A:ℕ) (s :lz) :
   (aWq A s (0:K) 0).rank≤aWf A s := by
 let φ:C9 →+* K:=xL C9 K
 let P:=vh s.m
   (fun _:Unit=>(0:C9)) (fun _=>0) (oy A s)
 let row:LowContactIndex 2 s.m→Unit×LowContactIndex 2 s.m:= fun r=>((),r)
 have hmap :P.map φ =
     vh s.m (fun _:Unit=>(0:K)) (fun _=>0) (oy A s) := by
   simpa only [p6] using
     dPe φ s.m (fun _:Unit=>(0:C9)) (fun _=>0) (oy A s)
 calc
   _=((P.map φ).submatrix row (id :apU A s→apU A s)).rank := by
     rw [hmap]
     rfl
   _≤(P.map φ).rank :=G9 _ _ _
   _≤P.rank :=Matrix.rank_map_le φ P
   _ = _:=rfl
private theorem gwH {ι:Type*} [Fintype ι] (r :ℕ) :
  (∑ _:ι,r)=Bf ι*r := by
 simp
theorem proof :i4.c2 := by
 intro A s hs _ w
 let M:=vh s.m (fun i=>node i) w (oy A s)
 change M.rank≤n*aWf A s
 apply (Matrix.rank_prod_rows_le_sum M).trans
 calc
   _ ≤ ∑ _:Node,aWf A s := by
     apply yQ
     intro i _
     change (aWq A s (node i) (w i)).rank≤aWf A s
     exact (eMv hs (node i) (w i)).trans (eEu A s)
   _ = _:= by rw [gwH,Kp]
end
end cw9
end
section
namespace apQ
noncomputable section
open i4 PolynomialDifferential
open scoped BigOperators
set_option maxRecDepth 4000
def c1 :Prop :=
 ∀ Q:Equation,Q≠0→Nonempty (bQP Q)
def c2 :Prop :=
  ∀ s,Rz s → ∀ G:Equation,ato s G → ∀ l:Fin k,
    (bmO G l).degreeOf (aU 2)≤t*(s.C - 1)+k - 2
theorem of_children (h1 :c1) (h2 :c2) :i4.c3:= by
 intro s hs Q hQ
 obtain ⟨F⟩:=h1 Q hQ.1
 let T:vj 2 :=⟨F.count,fun i=>bY (F.source i) (F.equation i)⟩
 have htotal:=d52 hQ F
 have hlocal (i:Fin F.count) :=eHq hQ (F.source_dvd i)
 refine ⟨T,⟨(d5P F).trans htotal.1,?_,htotal.1,htotal.2.1,htotal.2.2,?_⟩,?_⟩
 · intro i
   refine ⟨F.irreducible i,fun hd=>F.regular i ((F.irreducible i).prime.dvd_of_dvd_pow hd),?_⟩
   intro u hu j
   apply a2o
   intro hz
   exact hu.2 (by
     change cy u (T4 (F.source i)^t)=0
     rw [pG,hz,zero_pow (by decide :t≠0)])
 · intro i
   simp only [T,bY]
   refine ⟨b0p (hlocal i),?_⟩
   intro j
   exact eFC (G:=F.source i) hs (hlocal i) (h2 s hs (F.source i) (hlocal i)) j
 · intro f hf hr
   obtain ⟨i,hz,hp,hsep⟩:=F.Eh f hr
   refine ⟨i,?_⟩
   change Gp f∈(bY (F.source i) (F.equation i)).aN8
   refine ⟨ahT f,⟨hp,?_⟩,?_⟩
   · change cy (ahT f) (T4 (F.source i)^t)≠0
     rw [pG]
     exact pow_ne_zero _ hsep
   · exact dIj (F.source i) (F.equation i) f hf hz hsep
end
end apQ
end
section
namespace aFz
noncomputable section
open i4 MvPolynomial
def J8 {r :ℕ} (T:nq r) :uz (BL r) :=
 G2 {T.equation}
def GS (a d e :ℕ) :zg nU (BL 2) :=
  restrictSupport nU
    {u:Fin 3 →₀ ℕ | u.degree≤a∧u.weight oj≤d∧u (aU 2)≤e}
theorem aIz {a d e :ℕ} {P:BL 2} :
   P∈GS a d e ↔
     P.totalDegree≤a∧P.weightedTotalDegree oj≤d∧P.degreeOf (aU 2)≤e := by
 rw [GS,mem_restrictSupport_iff,totalDegree,Au,
   JM,JM,degreeOf_le_iff]
 exact ⟨fun h=>⟨fun _ hu=>(h hu).1,fun _ hu=>(h hu).2.1,fun _ hu=>(h hu).2.2⟩,
   fun ⟨ha,hd,he⟩ _ hu=>⟨ha _ hu,hd _ hu,he _ hu⟩⟩
theorem dyi {a d e a' d' e' : ℕ} (ha :a≤a') (hd:d≤d') (he :e≤e') :
  GS a d e≤GS a' d' e' := by
 intro P hP
 obtain ⟨h₁,h₂,h₃⟩:=aIz.mp hP
 exact aIz.mpr ⟨h₁.trans ha,h₂.trans hd,h₃.trans he⟩
instance (a d e :ℕ) :Module.Finite nU (GS a d e) :=
 Module.Finite.of_injective
  (Submodule.inclusion (show GS a d e≤ restrictTotalDegree (Fin 3) nU a from
    fun _ hP=>(mem_restrictTotalDegree _ _ _).mpr (aIz.mp hP).1))
  (Submodule.inclusion_injective _)
theorem bJy {a d e b j c:ℕ} {P Q:BL 2}
  (hP:P∈GS a d e) (hQ:Q∈GS b j c) :
  P*Q∈GS (a+b) (d+j) (e+c) := by
 obtain ⟨hP₁,hP₂,hP₃⟩:=aIz.mp hP
 obtain ⟨hQ₁,hQ₂,hQ₃⟩:=aIz.mp hQ
 exact aIz.mpr
  ⟨(totalDegree_mul _ _).trans (v8 hP₁ hQ₁),
   (weightedTotalDegree_mul_le _ _ _).trans (v8 hP₂ hQ₂),
   (degreeOf_mul_le _ _ _).trans (v8 hP₃ hQ₃)⟩
def aEl (T:nq 2) (a d e :ℕ) :
    zg nU (BL 2 ⧸ J8 T) :=
  (GS a d e).map (GF nU (J8 T)).toLinearMap
theorem eQt (T:nq 2) {a d e a' d' e' : ℕ}
  (ha :a≤a') (hd:d≤d') (he :e≤e') :
  aEl T a d e≤aEl T a' d' e' :=
 Submodule.map_mono (dyi ha hd he)
instance (T:nq 2) (a d e :ℕ) :Module.Finite nU (aEl T a d e) := by
 unfold aEl
 infer_instance
def anJ (a d e :ℚ) :ℚ :=
 (e+1)*(d+1-e)*(2*a+2 - d)/2
end
end aFz
end
section
namespace cxa
noncomputable section
open i4 apQ Polynomial PolynomialDifferential UniqueFactorizationMonoid
open scoped BigOperators
local instance :LO Equation :=
 Kh
local instance :LO (BL 2) :=
 Kh
def cVd:Equation →+* BL 2 :=
 (qm (fun j:t6 (Fin 3) =>
   j.elim (ov lI) c9)).toRingHom.comp (lV oq)
theorem cfE {G G' : Equation} {f :(Polynomial K)}
   (ha :Associated G G') (hG:oZ G f=0)
   (hS:oZ (separant G (aU 2)) f≠0) :
   oZ G' f=0 ∧
     oZ (separant G' (aU 2)) f≠0:= by
 obtain ⟨u,rfl⟩:=ha
 let ev :=differentialSpecializationHom f (d:=2)
 have hu:ev (u:Equation)≠0:=(u.isUnit.map ev).ne_zero
 change ev G=0 at hG
 change ev (separant G (aU 2))≠0 at hS
 change ev (G*u)=0∧ev (separant (G*u) (aU 2))≠0
 refine ⟨by rw [mD,hG,uW],?_⟩
 rw [separant,Fa ,qG,mD,mD,hG,uW,xI]
 exact mul_ne_zero hS hu
private theorem cfC {P:BL 2} (hP:P≠0) (u:Fin 3→nU)
  (h:cy u P=0) :
  ∃ g∈yB P,cy u g=0:= by
 have hd:=map_dvd (cy u) (prod_normalizedFactors hP).symm.dvd
 rw [h,zero_dvd_iff,map_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map] at hd
 exact hd
theorem proof :apQ.c1 := by
  classical
  intro Q hQ
  let native :=(yB Q).toFinset
  let geometric (G:Equation) :=
    (yB (initial G)).toFinset.filter fun g => ¬ g∣T4 G
  let pairs :=native.sigma geometric
  let n:=pairs.card
  let e :Fin n ≃ ↥pairs :=(Fintype.equivFinOfCardEq (Fintype.card_coe pairs)).symm
  let entry (i:Fin n) :=(e i).val
  have hmember (i:Fin n) : (entry i).1∈native∧(entry i).2∈geometric (entry i).1 :=
    Finset.mem_sigma.mp (e i).property
  have hnative (i:Fin n) : (entry i).1∈yB Q :=
    Multiset.mem_toFinset.mp (hmember i).1
  have hgeometric (i:Fin n) :
      (entry i).2∈yB (initial (entry i).1) ∧
        ¬ (entry i).2∣T4 (entry i).1 := by
    obtain ⟨hm,hd⟩:=Finset.mem_filter.mp (hmember i).2
    exact ⟨Multiset.mem_toFinset.mp hm,hd⟩
  have hprod: (∏ a∈pairs,a.2)∣initial Q:= by
    have hnativeProd: (∏ G∈native,G)∣Q :=
      (Kv _).trans (prod_normalizedFactors hQ).dvd
    have hm:=map_dvd cVd hnativeProd
    rw [yU] at hm
    change (∏ a∈native.sigma geometric,a.2)∣cVd Q
    rw [Finset.prod_sigma]
    refine (Finset.prod_dvd_prod_of_dvd _ _ (fun G hG => ?_)).trans hm
    have hGne :=b6j (ne_zero_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hG))
    change (∏ g∈geometric G,g)∣initial G
    exact (Finset.prod_dvd_prod_of_subset _ _ id (FK _ _)).trans
      ((Kv _).trans (prod_normalizedFactors hGne).dvd)
  refine ⟨⟨n,fun i=>(entry i).1,fun i=>(entry i).2,
    fun i=>irreducible_of_normalized_factor _ (hnative i),
    fun i=>dvd_of_mem_normalizedFactors (hnative i),
    fun i=>irreducible_of_normalized_factor _ (hgeometric i).1,
    fun i=>dvd_of_mem_normalizedFactors (hgeometric i).1,
    fun i=>(hgeometric i).2,?_,?_⟩⟩
  · have heq : (∏ i:Fin n,(entry i).2) = ∏ a∈pairs,a.2 := by
      calc
        _ = ∏ a : ↥pairs,a.val.2 :=e.prod_comp (fun a : ↥pairs=>a.val.2)
        _ = _:=Finset.prod_coe_sort pairs (fun a=>a.2)
    rw [heq]
    exact hprod
  · intro f hreg
    obtain ⟨G,hGir,hGdvd,hGroot,hGsep⟩:=hreg
    obtain ⟨G',hGnative,hGassoc⟩:=exists_mem_normalizedFactors_of_dvd hQ hGir hGdvd
    obtain ⟨hroot,hsep⟩:=cfE hGassoc hGroot hGsep
    have hinitial :cy (ahT f) (initial G')=0:= by
      rw [bHS,hroot,p6]
    have hinitialSep:cy (ahT f) (T4 G')≠0:= by
      rw [eom]
      exact map_ne_zero_iff RG bch |>.mpr hsep
    have hne :=b6j (ne_zero_of_mem_normalizedFactors hGnative)
    obtain ⟨g,hgmem,hgroot⟩:=cfC hne (ahT f) hinitial
    have hgreg : ¬ g∣T4 G' := by
      intro hdvd
      have hm:=map_dvd (cy (ahT f)) hdvd
      rw [hgroot,zero_dvd_iff] at hm
      exact hinitialSep hm
    have hpair : (⟨G',g⟩:t5 fun _:Equation=>BL 2)∈pairs :=
      Finset.mem_sigma.mpr ⟨Multiset.mem_toFinset.mpr hGnative,
        Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hgmem,hgreg⟩⟩
    let a : ↥pairs :=⟨⟨G',g⟩,hpair⟩
    refine ⟨e.symm a,?_⟩
    change oZ (e (e.symm a)).val.1 f=0 ∧
      cy (ahT f) (e (e.symm a)).val.2=0 ∧
      cy (ahT f) (T4 (e (e.symm a)).val.1)≠0
    rw [e.apply_symm_apply]
    exact ⟨hroot,hgroot,hinitialSep⟩
end
end cxa
end
section
namespace cxb
noncomputable section
open i4 PolynomialDifferential MvPolynomial
open scoped BigOperators
set_option maxRecDepth 4000
private def U6 {L:ℕ} (i:Fin L) :ℕ:=i.val - 1
private def kO (L:ℕ) :t6 (Fin L)→ℕ :=
 fun i=>i.elim 0 U6
private theorem ep3 :
   kO 3=vw (some (aU 2)) 1 := by
 funext i
 cases i with
 | none=>simp [kO]
 | some j=>fin_cases j <;> decide
section Field
variable {F:Type*} [Field F]
private theorem cuu (L j:ℕ) :
  SupportWeightOffset (qM (kO L))
   (qM (amZ.aUb 1 L)) (j - 1)
   (universalTaylorJet (F:=F) L j) := by
 classical
 apply SupportWeightOffset.sum
 intro i hi
 apply SupportWeightOffset.monomial
 have hj:=(Finset.mem_filter.mp hi).2
 simp only [qG,FQ,C5 ,kO,
  amZ.aUb,U6,Option.elim_some,Option.elim_none,
  zf ,t7,sI,xI,mul_one]
 omega
private theorem cfh (L h:ℕ) (x :F) (Q:qx F 2)
    {c:ℕ} (hQ:Q.degreeOf (some (aU 2))≤ c)
    {m:Fin L →₀ ℕ}
    (hm:m∈((Gj F (Fin L) (FV L x Q)).coeff h).support) :
    qM U6 m≤h+c:= by
  have hres :SupportWeightOffset (qM (kO L))
      (qM (amZ.aUb 1 L))
      (Q.weightedTotalDegree (kO 3)) (FV L x Q) := by
    apply supportWeightOffset_aeval
    intro i
    cases i with
    | none =>
      apply SupportWeightOffset.add
      · exact SupportWeightOffset.C x
      · apply SupportWeightOffset.monomial
        simp [kO,amZ.aUb,FQ]
    | some j=>exact cuu L j.val
  have hw:=hres (m.optionElim h) ((mem_support_coeff_optionEquivLeft F).mp hm)
  change qM (fun i:t6 (Fin L)=>i.elim 0 U6) (m.optionElim h) ≤
    qM (fun i:t6 (Fin L)=>i.elim 1 (fun _=>0)) (m.optionElim h) +
      Q.weightedTotalDegree (kO 3) at hw
  rw [Finsupp.weight_elim_one_zero,Finsupp.optionElim_apply_none,
    Finsupp.weight_optionElim,uW,t7,ep3,
    t4] at hw
  exact hw.trans (x7 hQ h)
private theorem eop (l:ℕ) (hl:l<3) :
   (c9 (⟨l,hl⟩:Fin 3) :u5 (Fin 3) F).degreeOf (aU 2)≤l - 1 := by
 rw [degreeOf_X]
 split
 · rename_i he
   have he' := oD oj he
   change 2=l at he'
   omega
 · exact Nat.zero_le _
private theorem fTF (x :F) (Q:qx F 2) {c:ℕ}
    (hc:0<c) (hQ:Q.degreeOf (some (aU 2))≤ c) (l:ℕ) :
    (F9 x Q l).degreeOf (aU 2) ≤
      (2*(l - 2) - 1)*(c - 1)+(l - 1) := by
  have hsep:=(Gn x Q).trans (v9 hQ 1)
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    rw [F9]
    split_ifs with hl
    · exact (eop (F:=F) l hl).trans (Nat.le_add_left _ _)
    · let R:=(Gj F (Fin l) (FV l x Q)).coeff (l - 2)
      have hden : ∀ m∈R.support,
          qM (fun i:Fin l=>2*(i.val - 2) - 1) m≤2*(l - 2) - 2 :=
        fun m hm=>denominator_weight_le_of_mem_universalTaylorResidual_coeff
          (r :=2) (K:=l) (h:=l - 2) (by omega) x Q m hm
      have hw : ∀ m∈R.support,qM U6 m≤(l - 2)+c :=
        fun _ hm=>cfh l (l - 2) x Q hQ hm
      have hd:=degreeOf_clearedSubstitution (aU 2) (initialJetSeparant x Q)
        (fun i:Fin l=>F9 x Q i.val)
        (fun i=>2*(i.val - 2) - 1) U6 (2*(l - 2) - 2) (c - 1)
        ((l - 2)+c) R hsep (fun i=>ih i.val i.isLt) hden hw
      have hstep:2*(l - 2) - 1=(2*(l - 2) - 2)+1 := by omega
      have hbudget: (l - 2)+c=(c - 1)+(l - 1) := by omega
      refine (degreeOf_mul_le _ _ _).trans ?_
      simp only [degreeOf_neg,degreeOf_C,t7]
      apply hd.trans
      rw [hstep,z9,sI,hbudget,FR]
private theorem dN7 (x :F) (Q:qx F 2) {c L τ:ℕ}
  (hc:0<c) (hQ:Q.degreeOf (some (aU 2))≤ c) (hτ:Et 2 L τ)
  (l:Fin L) :
  (commonTaylorNumerator x Q τ l.val).degreeOf (aU 2)≤τ*(c - 1)+(l.val - 1) := by
 have hsep:=(Gn x Q).trans (v9 hQ 1)
 let d:=2*(l.val - 2) - 1
 have he :τ - d+d=τ:=G0 (hτ l)
 unfold commonTaylorNumerator
 apply (degreeOf_mul_le _ _ _).trans
 apply (v8 (fTF x Q hc hQ l.val)
  ((degreeOf_pow_le _ _ _).trans (oY (τ - d) hsep))).trans
 change d*(c - 1)+(l.val - 1)+(τ - d)*(c - 1)≤_
 rw [Nat.add_right_comm,← z9,ze d (τ - d),he]
end Field
theorem proof :apQ.c2 := by
 intro s hs G hG l
 have htop: (apQ.dR G).degreeOf (some (aU 2))≤ s.C:= by
  change (lV oq G).degreeOf (some (aU 2))≤ s.C
  have hGtop:=hG.2.2.2
  simp only [jetDegree,degreeOf_def] at hGtop
  simp only [degreeOf_def]
  exact (Multiset.count_le_of_le _ (degrees_map_le (p:=G) (f :=oq))).trans hGtop
 have hb:=dN7 lI (apQ.dR G) hs.top_pos htop apQ.ayP l
 have hl:l.val - 1≤k - 2 := by have :=l.isLt; omega
 apply hb.trans
 rw [Nat.add_sub_assoc (by decide :2≤k)]
 exact x7 hl _
end
end cxb
end
section
namespace aFz
noncomputable section
open i4 MvPolynomial
section
variable {r :ℕ}
abbrev VF (T:nq r) :=
 Localization.Away (pU (J8 T) T.denominator)
def localize (T:nq r) :BL r →ₐ[nU] VF T :=
  (HZ nU (BL r ⧸ J8 T) (VF T)).comp
    (GF nU (J8 T))
def aOc (T:nq r) :VF T :=
 IsLocalization.Away.invSelf (pU (J8 T) T.denominator)
theorem cKm (T:nq r) :
  localize T T.denominator*aOc T=1 :=
 IsLocalization.Away.mul_invSelf (pU (J8 T) T.denominator)
def qR (T:nq r) :jo →ₐ[nU] VF T :=
 qm fun i=>localize T (T.numerator i)*aOc T
private theorem enS {T:nq r} {y :Fin (r+1)→nU}
  (hy :y∈T.aa0) :y∈qy nU (J8 T) := by
 apply mem_zeroLocus_iff_le_ker_aeval.mpr
 apply (Ideal.span_singleton_le_iff_mem _).mpr
 exact RingHom.mem_ker.mpr hy.1
private def Bt {T:nq r} {y :Fin (r+1)→nU} (hy :y∈T.aa0) :
  (BL r ⧸ J8 T) →ₐ[nU] nU :=
 Ideal.Quotient.liftₐ (J8 T) (qm y) fun q hq=>enS hy q hq
private def amk {T:nq r} {y :Fin (r+1)→nU} (hy :y∈T.aa0) :
  VF T →ₐ[nU] nU :=
 IsLocalization.Away.liftAlgHom (f :=Bt hy)
  (pU (J8 T) T.denominator) (isUnit_iff_ne_zero.mpr hy.2)
private theorem aII {T:nq r} {y :Fin (r+1)→nU} (hy :y∈T.aa0)
  (q:BL r) :amk hy (localize T q)=eval y q :=
 IsLocalization.Away.lift_eq (g:=(Bt hy).toRingHom)
  (pU (J8 T) T.denominator) (isUnit_iff_ne_zero.mpr hy.2)
  (pU (J8 T) q)
private theorem bfV {T:nq r} {y :Fin (r+1)→nU} (hy :y∈T.aa0)
  (q:jo) :amk hy (qR T q)=eval (T.output y) q:= by
 have hu:=oD (amk hy) (cKm T)
 rw [mD,aII,map_one] at hu
 have hi:amk hy (aOc T)=(eval y T.denominator)⁻¹:= by
  rw [← one_div]
  exact (eq_div_iff hy.2).mpr ((p9 _ _).trans hu)
 have h: (amk hy).comp (qR T)=qm (T.output y) := by
  apply LQ
  intro i
  change amk hy (qR T (c9 i))=qm (T.output y) (c9 i)
  rw [qR,aeval_X,mD,aII,hi,aeval_X,Chart.output,div_eq_mul_inv]
 exact vl h q
private theorem cMz {T:nq r} [(J8 T).IsPrime]
    (hD:T.denominator∉J8 T) {z :VF T}
    (hz : ∀ y (hy :y∈T.aa0),amk hy z=0) :z=0:= by
  obtain ⟨m,a,ha⟩:=IsLocalization.Away.surj
    (pU (J8 T) T.denominator) z
  obtain ⟨q,rfl⟩:=Ideal.Quotient.mk_surjective a
  change z*localize T T.denominator^m=localize T q at ha
  have hq:q∈J8 T:= by
    have hmul :T.denominator*q∈J8 T:= by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=nU) (J8 T)]
      intro y hy
      change eval y (T.denominator*q)=0
      by_cases hyD:eval y T.denominator=0
      · rw [mD,hyD,uW]
      · have hy' : y∈T.aa0:=⟨hy _ (Ideal.subset_span (by simp)),hyD⟩
        have he :=oD  (amk hy') ha
        rw [mD ,pG ,aII,aII,hz y hy',uW ] at he
        rw [mD ,← he,zf ]
    exact (‹(J8 T).IsPrime›.mem_or_mem hmul).resolve_left hD
  have hq0:localize T q=0:= by
    change xL (BL r ⧸ J8 T) (VF T)
      (pU (J8 T) q)=0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq,p6]
  rw [hq0] at ha
  exact ((G7 (S:=VF T)
    (pU (J8 T) T.denominator)).pow m).mul_right_cancel
      (ha.trans (uW _).symm)
theorem bHO (T:nq r) [(J8 T).IsPrime]
   (hD:T.denominator∉J8 T) :T.ideal=RingHom.ker (qR T).toRingHom:= by
 ext q
 change q∈vanishingIdeal nU T.aN8↔qR T q=0
 constructor
 · intro hq
   apply cMz hD
   intro y hy
   rw [bfV hy]
   exact hq _ ⟨y,hy,rfl⟩
 · intro hq
   rintro _ ⟨y,hy,rfl⟩
   change eval (T.output y) q=0
   rw [← bfV hy,hq,p6]
private def KT (j:ℕ) :jo :=
 ∑ i:Fin k,C ((i.val.choose j:nU)*lI ^(i.val-j))*c9 i
private theorem d2w (y :Fin k→nU) (j:ℕ) :
  eval y (KT j)=awb y j:= by
 simp [KT,awb]
private theorem dH7 (T:nq r) (hT:aAQ T) [(J8 T).IsPrime]
  (hD:T.denominator∉J8 T) :
  (qR T).comp (qm fun j:Fin (r+1)=>KT j.val)=localize T:= by
 apply LQ
 intro j
 change qR T (qm (fun j:Fin (r+1)=>KT j.val) (c9 j)) =
  localize T (c9 j)
 rw [aeval_X,← EP]
 apply cMz hD
 intro y hy
 rw [map_sub,bfV,aII,d2w,eval_X,hT.recover y hy j,sub_self]
theorem enK (T:nq r) (hT:aAQ T) :
   T.ideal.IsPrime∧(pL T.ideal).natDegree=r := by
 have hprime : (J8 T).IsPrime :=
   Mz hT.irreducible.ne_zero |>.mpr hT.irreducible.prime
 let:=hprime
 have hD:T.denominator∉J8 T :=
   fun h=>hT.nonvanishing (Ideal.mem_span_singleton.mp h)
 have hne :pU (J8 T) T.denominator≠0 :=
   mt Ideal.Quotient.eq_zero_iff_mem.mp hD
 let:IsDomain (VF T) :=Localization.Away.isDomain hne
 have hreg:=(IsRegular.of_ne_zero hne).1
 have hsource : (pL (J8 T)).natDegree=r := by
   have h:=natDegree_affineHilbertPolynomial_span_singleton_add_one
     hT.irreducible.ne_zero hprime.ne_top
   rw [Nat.card_fin] at h
   exact Nat.add_right_cancel h
 rw [bHO T hD]
 refine ⟨RingHom.ker_isPrime _,Eq.trans (le_antisymm ?_ ?_) hsource⟩
 · let E :=awayPresentationEquiv (J8 T) T.denominator
   exact (natDegree_affineHilbertPolynomial_le_of_injective
     (E.symm.toAlgHom.comp (Ideal.kerLiftAlg (qR T)))
     (E.symm.injective.comp (Mw (qR T)))).trans
     (natDegree_affineHilbertPolynomial_awayPresentationIdeal_le (J8 T) T.denominator)
 · exact natDegree_affineHilbertPolynomial_le_of_away_range (J8 T) T.denominator hreg
     (qR T)
     (fun q=>⟨_,vl (dH7 T hT hD) q⟩) th
end
end
end aFz
end
section
namespace aFz
noncomputable section
open i4 MvPolynomial Filter
open scoped BigOperators
def c1 :Prop :=
  ∀ (T:nq 2) (a d e :ℕ),aAQ T →
    T.denominator∈GS a d e →
    (∀ i,T.numerator i∈GS a d e) →
    ∀ m:ℕ,affineHilbertFunction T.ideal m ≤
      qJ nU (aEl T (m*a) (m*d) (m*e))
def c2 :Prop :=
  ∀ (a d e :ℕ),d≤a→2*e≤d →
    (qJ nU (GS a d e) :ℚ)=anJ a d e
private theorem eQs (T:nq 2) (a d e b j c:ℕ)
   (hn:T.equation≠0) (hf :T.equation∈GS b j c) :
   qJ nU (aEl T (a+b) (d+j) (e+c)) +
     qJ nU (GS a d e) ≤
     qJ nU (GS (a+b) (d+j) (e+c)) := by
 let W:=GS (a+b) (d+j) (e+c)
 let F:=(GF nU (J8 T)).toLinearMap.domRestrict W
 have hF:LinearMap.range F=aEl T (a+b) (d+j) (e+c) :=
   LinearMap.range_domRestrict W _
 let mul :=(G4 nU T.equation).domRestrict (GS a d e)
 have hmul (p:GS a d e) :mul p∈W:= by
   simpa only [mul,W,LinearMap.domRestrict_apply,LinearMap.mulLeft_apply,ze]
     using bJy hf p.property
 let g:GS a d e →ₗ[nU] W:=mul.codRestrict W hmul
 have hg (p:GS a d e) :g p∈Eg F:= by
   apply LinearMap.mem_ker.mpr
   change pU (J8 T) (T.equation*p.val)=0
   exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨p.val,rfl⟩)
 let G:=g.codRestrict (Eg F) hg
 have hG:sS G:= by
   intro p q hpq
   have he :T.equation*p.val=T.equation*q.val :=
     oD (fun x :Eg F=>x.val.val) hpq
   exact xm (mul_left_cancel₀ hn he)
 have hRank :=F.finrank_range_add_finrank_ker
 rw [hF] at hRank
 exact (x7 (FU hG) _).trans_eq hRank
private def aJJ (a d e b j c:ℚ) :ℚ :=
 2*e*(d-e)*b+e*(2*a-2*d+e)*j+(d-2*e)*(2*a-d)*c
private abbrev qE (P:BL 2) :ℕ :=
 P.weightedTotalDegree oj
private theorem dyj (a d e b j c:ℚ) :
    ∃ u v :ℚ,∀ x :ℚ,
      anJ (x*a+j+2*c+b) (x*d+2*c+j) (x*e+c) -
        anJ (x*a+j+2*c) (x*d+2*c) (x*e) =
      (aJJ a d e b j c/2)*x^2+u*x+v := by
  let f (x :ℚ) :=
    anJ (x*a+j+2*c+b) (x*d+2*c+j) (x*e+c) -
      anJ (x*a+j+2*c) (x*d+2*c) (x*e)
  refine ⟨f 1 - f 0-aJJ a d e b j c/2,f 0,fun x => ?_⟩
  dsimp [f,anJ,aJJ]
  ring
private theorem dVw
    (I:uz jo) (hdim: (pL I).natDegree=2)
    (q u v :ℚ) (hle : ∀ᶠ m:ℕ in atTop,
      (pL I).eval (m:ℚ)≤q*(m:ℚ)^2+u*(m:ℚ)+v) :
    ox I≤2*q:= by
  let P:yJ ℚ:=lJ q*nX ^2 +
    lJ u*nX+Polynomial.C v
  have hP : ∀ᶠ m:ℕ in atTop,(pL I).eval (m:ℚ)≤P.eval (m:ℚ) := by
    filter_upwards [hle] with m hm
    simpa [P] using hm
  obtain ⟨hnat,hlead⟩:=Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg I) hP
  have hdeg:P.natDegree=2 := by
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      have h₀:i≠0:= by omega
      have h₁:i≠1 := by omega
      have h₂:i≠2 := by omega
      simp only [P,Polynomial.coeff_add,Kz ,
        Polynomial.coeff_C_mul_X,Polynomial.coeff_C]
      simp [h₀,h₁,h₂]
    · simpa only [hdim] using hnat
  have hc:P.leadingCoeff=q:= by
    rw [Polynomial.leadingCoeff,hdeg]
    simp [P]
  have hcoeff :=hlead (hdim.trans hdeg.symm)
  rw [hc] at hcoeff
  rw [ox ,hdim]
  exact t8 hcoeff (by norm_num)
private theorem adr (h1 :c1) (h2 :c2)
    (T:nq 2) (hT:aAQ T) (hdim: (pL T.ideal).natDegree=2)
    (a d e :ℕ) (hda :d≤a) (hed:2*e≤d)
    (hD:T.denominator∈GS a d e) (hN : ∀ i,T.numerator i∈GS a d e) :
    ox T.ideal≤aJJ a d e T.equation.totalDegree
      (qE T.equation)
      (T.equation.degreeOf (aU 2)) := by
  let b:=T.equation.totalDegree
  let j:=qE T.equation
  let c:=T.equation.degreeOf (aU 2)
  have hf :T.equation∈GS b j c:=aIz.mpr ⟨th,th,th⟩
  obtain ⟨u,v,hexpand⟩:=dyj a d e b j c
  have hle : ∀ᶠ m:ℕ in atTop,(pL T.ideal).eval (m:ℚ) ≤
      (aJJ a d e b j c/2)*(m:ℚ)^2+u*(m:ℚ)+v := by
    filter_upwards [eventually_eval_affineHilbertPolynomial T.ideal] with m hm
    have hma :=oY m hda
    have hme :2*(m*e)≤ m*d:= by
      simpa only [Nat.mul_left_comm 2 m e] using oY m hed
    have hmono:qJ nU (aEl T (m*a) (m*d) (m*e)) ≤
        qJ nU (aEl T (m*a+j+2*c+b) (m*d+2*c+j) (m*e+c)) :=
      Il (eQt T (by omega) (by omega) (by omega))
    have hdimNat :=(C4 ((h1 T a d e hT hD hN m).trans hmono) _).trans
      (eQs T (m*a+j+2*c) (m*d+2*c) (m*e) b j c hT.irreducible.ne_zero hf)
    have hdimRat :=(Nat.cast_le (α:=ℚ)).mpr hdimNat
    rw [Nat.cast_add,
      h2 (m*a+j+2*c) (m*d+2*c) (m*e) (by omega) (by omega),
      h2 (m*a+j+2*c+b) (m*d+2*c+j) (m*e+c) (by omega) (by omega)] at hdimRat
    push_cast at hdimRat
    rw [hm,← hexpand (m:ℚ)]
    exact le_sub_iff_add_le.mpr hdimRat
  calc
    _≤2*(aJJ a d e b j c/2) :=
      dVw T.ideal hdim (aJJ a d e b j c/2) u v hle
    _ = _:= by ring
private theorem Tn (s :lz) (hs :Rz s) :
   D s≤a₀ s∧2*e s≤D s := by
 constructor
 · have hC:=hs.top_pos
   have hJ:=hs.index_top
   have hB:=hs.aQV
   change 262137*(s.J-2)+131072 - 1≤1+262137*(s.B-1)
   omega
 · have he :e s≤D s/2 :=min_le_right _ _
   omega
private theorem d6h (s :lz) (hs :Rz s) (F:vj 2) (hF:bQQ s F)
    (hdeg : ∀ i,ox (F.bY i).ideal ≤
      aJJ (a₀ s) (D s) (e s) (F.bY i).equation.totalDegree
        (qE (F.bY i).equation)
        ((F.bY i).equation.degreeOf (aU 2))) :
    (∑ i,ox (F.bY i).ideal)≤(R₂ s :ℚ) := by
  obtain ⟨hda,hde⟩:=Tn s hs
  let a :ℚ:=a₀ s
  let d:ℚ:=D s
  let e₀:ℚ:=e s
  have hdaQ:d≤a := by
    change (D s :ℚ)≤(a₀ s :ℚ)
    exact_mod_cast hda
  have hdeQ:2*e₀≤d:= by
    change 2*(e s :ℚ)≤(D s :ℚ)
    exact_mod_cast hde
  have heQ:0≤e₀:=zh _
  let u:=2*e₀*(d-e₀)
  let v :=e₀*(2*a-2*d+e₀)
  let w:=(d-2*e₀)*(2*a-d)
  have hu:0≤u:=vH (vH (by norm_num) heQ) (by linarith)
  have hv :0≤v :=vH heQ (by linarith)
  have hw:0≤w:=vH (by linarith) (by linarith)
  have hb: (∑ i,((F.bY i).equation.totalDegree :ℚ))≤(s.B:ℚ) := by
    exact_mod_cast hF.total
  have hj: (∑ i,(qE (F.bY i).equation :ℚ))≤(s.J:ℚ) := by
    exact_mod_cast hF.index
  have hc: (∑ i,((F.bY i).equation.degreeOf (aU 2) :ℚ))≤(s.C:ℚ) := by
    exact_mod_cast hF.top
  have hD' : D s≤2*a₀ s := by omega
  have hJ' : s.J≤2*s.B:= by have :=hs.aQV; omega
  have he' : e s≤D s := by omega
  have hC' : 2*s.C*e s≤ s.C*D s+e s*s.J:= by
    calc
      _=s.C*(2*e s) := by ring
      _≤ s.C*D s :=oY _ hde
      _≤_:=yl _ _
  calc
    _ ≤ ∑ i,aJJ a d e₀ (F.bY i).equation.totalDegree
        (qE (F.bY i).equation)
        ((F.bY i).equation.degreeOf (aU 2)) :=yQ fun i _=>hdeg i
    _=u*(∑ i,((F.bY i).equation.totalDegree :ℚ)) +
        v*(∑ i,(qE (F.bY i).equation :ℚ)) +
        w*(∑ i,((F.bY i).equation.degreeOf (aU 2) :ℚ)) := by
      simp only [aJJ,u,v,w,sH,vi]
    _≤u*s.B+v*s.J+w*s.C :=
      Av (Av (t8 hb hu) (t8 hj hv))
        (t8 hc hw)
    _=(R₂ s :ℚ) := by
      dsimp [u,v,w,a,d,e₀,R₂]
      push_cast [wY hD',wY hJ',wY he',wY hC']
      ring
theorem of_children (h1 :c1) (h2 :c2) :i4.c4 := by
 intro s hs F hF
 have hg:= fun i=>enK (F.bY i) (hF.bct i)
 refine ⟨fun i=>(hg i).1,fun i=>(hg i).2,d6h s hs F hF ?_⟩
 obtain ⟨hda,hde⟩:=Tn s hs
 intro i
 exact adr h1 h2 (F.bY i) (hF.bct i) (hg i).2 (a₀ s) (D s) (e s)
  hda hde (aIz.mpr (hF.bands i).1) (fun j=>aIz.mpr ((hF.bands i).2 j))
end
end aFz
end
section
namespace cxc
noncomputable section
open i4 aFz MvPolynomial
theorem proof :aFz.c1 := by
  intro T a d e hT hD hN m
  let: (J8 T).IsPrime :=
    (Mz hT.irreducible.ne_zero).mpr hT.irreducible.prime
  have hD' : T.denominator∉J8 T :=
    fun h=>hT.nonvanishing (Ideal.mem_span_singleton.mp h)
  rw [bHO T hD']
  let j:=HZ nU (BL 2 ⧸ J8 T) (VF T)
  let δ:=localize T T.denominator
  have hδ:IsUnit δ :=
    G7 (S:=VF T)
      (pU (J8 T) T.denominator)
  let y (i:Fin k) :=localize T (T.numerator i)*aOc T
  have hy (i:Fin k) :δ*y i=localize T (T.numerator i) := by
    change localize T T.denominator*(localize T (T.numerator i)*aOc T)= _
    rw [mul_left_comm _ (localize T (T.numerator i)),cKm,mul_one]
  let V (n:ℕ) :zg nU (VF T) :=
    (aEl T (n*a) (n*d) (n*e)).map j.toLinearMap
  let W (n:ℕ) :zg nU (VF T) :=
    (V n).comap (G4 nU (δ^n))
  have hW (n:ℕ) (z :VF T) :
      z∈W n ↔ ∃ P∈GS (n*a) (n*d) (n*e),localize T P=δ^n*z := by
    change δ^n*z∈V n↔_
    simp only [V,aEl,← Submodule.map_comp,← AlgHom.comp_toLinearMap,
      Submodule.mem_map,AlgHom.toLinearMap_apply,localize,j]
  have hOne : (1 :BL 2)∈GS 0 0 0:= by
    have hw:Au oj (1 :BL 2)=0:= by
      rw [← C_1,weightedTotalDegree_C]
    exact aIz.mpr ⟨totalDegree_one.le,hw.le,(degreeOf_one _).le⟩
  have hpow (n:ℕ) :
      T.denominator^n∈GS (n*a) (n*d) (n*e) := by
    induction n with
    | zero=>simpa only [pow_zero,Nat.zero_mul] using hOne
    | succ n ih=>simpa only [pow_succ,Nat.succ_mul] using bJy ih hD
  have hmono:Monotone W:= by
    intro n l hnl z hz
    obtain ⟨P,hP,heq⟩:=(hW _ _).mp hz
    refine (hW _ _).mpr ⟨T.denominator^(l - n)*P,?_,?_⟩
    · simpa only [← z9,G0 hnl] using
        bJy (hpow (l - n)) hP
    · rw [mD,pG,heq,← vG,← pow_add,G0 hnl]
  have hmul (i:Fin k) (n:ℕ) (z :VF T) (hz :z∈W n) :
      y i*z∈W (n+1) := by
    obtain ⟨P,hP,heq⟩:=(hW _ _).mp hz
    refine (hW _ _).mpr ⟨P*T.numerator i,?_,?_⟩
    · simpa only [z9,Nat.one_mul] using bJy hP (hN i)
    · rw [mD,heq,← hy i,pow_succ]
      ac_rfl
  have h0: (1 :VF T)∈W 0 :=
    (hW _ _).mpr ⟨1,by simpa only [Nat.zero_mul] using hOne,by simp⟩
  have hclear (P:jo) (hP:P.totalDegree≤ m) :qR T P∈W m:= by
    change qm y P∈W m
    simpa only [Nat.one_mul] using
      (aeval_mem_of_forall_mul_mem y hmono h0 hmul hP)
  let Q:=RingHom.ker (qR T).toRingHom
  let ι: (jo ⧸ Q) →ₐ[nU] VF T:=Ideal.kerLiftAlg (qR T)
  have hmem (x :quotientDegreeLE Q m) :δ^m*ι x.val∈V m:= by
    obtain ⟨P,hP,heq⟩:=mem_quotientDegreeLE.mp x.property
    change ι x.val∈W m
    rw [← heq]
    change qR T P∈W m
    exact hclear P hP
  let L:quotientDegreeLE Q m →ₗ[nU] V m :=
    (((G4 nU (δ^m)).comp ι.toLinearMap).domRestrict
      (quotientDegreeLE Q m)).codRestrict (V m) hmem
  have hL:sS L:= by
    intro x z hxz
    have h:δ^m*ι x.val=δ^m*ι z.val :=oD uJ hxz
    exact xm (Mw (qR T) ((hδ.pow m).mul_left_cancel h))
  exact (FU hL).trans (Submodule.finrank_map_le _ _)
end
end cxc
end
section
namespace cxd
noncomputable section
open i4 aFz MvPolynomial
open scoped BigOperators
private abbrev dmD (a d e :ℕ) :Set (Fin 3 →₀ ℕ) :=
 {u | u.degree≤a∧u.weight oj≤d∧u (aU 2)≤e}
private theorem boR (u:Fin 3 →₀ ℕ) :
  u.degree=u 0+u 1+u 2 := by
 rw [In,EK,add_assoc]
private theorem degree_fin_two (u:Fin 2 →₀ ℕ) :u.degree=u 0+u 1 := by
 rw [In,zi]
private theorem cU7 (u:Fin 3 →₀ ℕ) :
  u.weight oj=u 1+2*u 2 := by
 simp [Finsupp.weight_eq_sum,EK,zE]
private def dyh (a d e :ℕ) (hda :d≤a) (hed:2*e≤d) :
  dmD a d e ≃ Σ z :Fin (e+1),
   cappedDegreeExponents (Fin 2) 1 (a - z) (d - 2*z) where
 toFun u:= by
  have htotal:=u.property.1
  have hindex :=u.property.2.1
  have htop:=u.property.2.2
  rw [boR] at htotal
  rw [cU7] at hindex
  change u.val 2≤e at htop
  let z :Fin (e+1) :=⟨u.val 2,Nat.lt_succ_of_le htop⟩
  refine ⟨z,⟨Finsupp.equivFunOnFinite.symm ![u.val 0,u.val 1],?_⟩⟩
  rw [mem_cappedDegreeExponents,degree_fin_two]
  change u.val 0+u.val 1≤a - u.val 2∧u.val 1≤d - 2*u.val 2
  omega
 invFun p:= by
  obtain ⟨z,u⟩:=p
  have htotal:=u.property.1
  rw [degree_fin_two] at htotal
  have hindex :=u.property.2
  have hz :=z.isLt
  let v :Fin 3 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![u.val 0,u.val 1,z.val]
  refine ⟨v,?_⟩
  change v.degree≤a∧v.weight oj≤d∧v (aU 2)≤e
  rw [boR,cU7]
  change u.val 0+u.val 1+z.val≤a∧u.val 1+2*z.val≤d∧z.val≤e
  omega
 left_inv u:= by
  apply xm
  ext i
  fin_cases i <;> rfl
 right_inv p:= by
  rcases p with ⟨⟨z,hz⟩,u⟩
  refine Sigma.ext rfl ?_
  apply heq_of_eq
  apply xm
  ext i
  fin_cases i <;> rfl
private theorem bxb (d e :ℕ) (hed:2*e≤d) :
    (∑ z∈t3 (e+1),(d - 2*z+1))=(e+1)*(d+1-e) := by
  calc
    _ = ∑ z∈t3 (e+1),(d - 2*(e - z)+1) := by
      symm
      simpa only [G6] using
        Finset.sum_range_reflect (fun z=>d - 2*z+1) (e+1)
    _ = ∑ z∈t3 (e+1),((d - 2*e+1)+2*z) := by
      apply pQ rfl
      intro z hz
      have hz' := Finset.mem_range.mp hz
      omega
    _ = _:= by
      rw [vi ,Ef ,Finset.card_range,Nat.nsmul_eq_mul,
        ← sH,p9 2 (∑ z∈t3 (e+1),z),
        Finset.sum_range_id_mul_two,G6,← Nat.mul_add]
      congr 1
      omega
private theorem gEX (a d e :ℕ) (hda :d≤a) (hed:2*e≤d) :
    2*qJ nU (GS a d e)=(e+1)*(d+1-e)*(2*a+2 - d) := by
  rw [GS,Module.finrank_eq_nat_card_basis (basisRestrictSupport nU _),
    Nat.card_congr (dyh a d e hda hed),Nat.card_sigma,sH]
  calc
    _ = ∑ z :Fin (e+1),(d - 2*z.val+1)*(2*a+2 - d) := by
      apply pQ rfl
      intro z _
      have hz :=z.isLt
      have hcap:d - 2*z.val≤a - z.val := by omega
      rw [Nat.card_coe_set_eq,two_mul_ncard_cappedDegreeExponents_fin_two _ _ hcap]
      congr 1
      omega
    _ = _:= by
      rw [← vk,KA (fun z=>d - 2*z+1),
        bxb d e hed]
theorem proof :aFz.c2 := by
 intro a d e hda hed
 have he :e≤d+1 := by omega
 have hd:d≤2*a+2 := by omega
 have h:=oD (fun n:ℕ=>(n:ℚ)) (gEX a d e hda hed)
 push_cast [wY he,wY hd] at h
 unfold anJ
 apply (eq_div_iff (by norm_num : (2 :ℚ)≠0)).2
 rw [p9]
 exact h
end
end cxd
end
section
namespace anj
noncomputable section
open aR MvPolynomial
open scoped Polynomial BigOperators
end
end anj
end
section
namespace anj
noncomputable section
open DdK1 aR
open scoped Polynomial BigOperators
end
end anj
end
section
namespace anj
open Polynomial
open scoped Polynomial BigOperators
end anj
end
section
namespace anj
noncomputable section
open aR Polynomial
open scoped BigOperators
set_option maxRecDepth 4000
end
end anj
end
section
namespace anj
noncomputable section
open Polynomial DdK1 aR gR ProximityPrize.Benchmark
open scoped BigOperators
set_option maxRecDepth 12000
def line (Q:af 3) (T U:(Polynomial ao)) :yJ (Polynomial ao) :=
 t9 lJ
  (fun i=>lJ (jet T i)+Polynomial.C (jet U i)*nX) Q
theorem bdm (Q:af 3) (T U:(Polynomial ao)) (c:ao) :
   (line Q T U).eval (lJ c)=cK Q (T+c•U) := by
 change (qz (lJ c))
   (t9 lJ
     (fun i=>lJ (jet T i)+Polynomial.C (jet U i)*nX) Q)= _
 rw [JK]
 have hC: (qz (C c)).comp C=G3 (Polynomial ao) :=Dv fun p=> by simp
 rw [hC]
 change cy _ Q=cy (jet (T+c•U)) Q
 have heq : (fun i:Fin 3=>(qz (C c))
     (lJ (jet T i)+Polynomial.C (jet U i)*nX)) =
     jet (T+c•U) := by
   funext i
   simp only [coe_evalRingHom,eval_mul,eval_C,eval_X,jet,qG]
   rw [(vZ i.val).map_smul,Algebra.smul_def,algebraMap_eq,p9]
 rw [heq]
private theorem b2g (L:(Polynomial ao)) (x :ao) (hx :L.eval x≠0)
   (v :Fin 3→ao) :
   ∃ V:(Polynomial ao),V.natDegree≤2 ∧ ∀ i:Fin 3,(jet (L*V) i).eval x=v i:= by
 classical
 let B:=(nX - C x)^3
 have hB:B.Monic:=(monic_X_sub_C x).pow _
 have hdeg:B.natDegree=3:= by simp [B,natDegree_pow]
 have hcop:IsCoprime L B:= by
   apply (irreducible_X_sub_C x).coprime_pow_of_not_dvd
   simpa [dvd_iff_isRoot,IsRoot] using hx
 obtain ⟨a,b,hab⟩:=hcop
 let F:=taylor (-x) (ofFn 3 v)
 let V:=(a*F) %ₘ B
 have hdiv :B∣L*V-F:= by
   refine ⟨-(b*F+L*((a*F) /ₘ B)),?_⟩
   dsimp only [V]
   rw [modByMonic_eq_sub_mul_div]
   linear_combination F*hab
 have hjet:=(X_sub_C_pow_dvd_iff_hasseDeriv_eval_eq_zero (L*V-F) x 3).mp hdiv
 refine ⟨V,?_,fun i => ?_⟩
 · have hne :B≠1 := by
     intro h
     rw [h,natDegree_one] at hdeg
     omega
   have hsmall:=natDegree_modByMonic_lt (a*F) hB hne
   rw [hdeg] at hsmall
   exact wR hsmall
 · have h:=hjet i.val i.isLt
   rw [map_sub,eval_sub,EP] at h
   change (vZ i.val (L*V)).eval x=v i
   rw [h,← taylor_coeff,show F=taylor (-x) (ofFn 3 v) from rfl,taylor_taylor,
     add_neg_cancel,taylor_zero,ofFn_coeff_eq_val_of_lt v i.isLt]
private theorem bXP (P:u5 (Fin 3) ao) (v :Fin 3→ao) (j:ℕ) :
   (t9 lJ (fun i=>lJ (v i)*nX) P).coeff j =
     cy v (Du j P) := by
 classical
 rw [MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff,MvPolynomial.homogeneousComponent_apply]
 change _=u8 (G3 _) v _
 rw [zd ,Finset.sum_filter]
 apply pQ rfl
 intro m _
 rw [II]
 simp only [Finsupp.prod,mul_pow,KH,← pG (lJ (R:=ao)),
   ← yU (lJ (R:=ao)),← mD (lJ (R:=ao)),← vG,JW,
   Kz ,RingHom.id_apply,Mk]
 split_ifs <;> simp_all
private theorem b7M (P:af 3) (S U:(Polynomial ao)) (x :ao) :
    (line P S U).map (qz x) =
      t9 lJ (fun i:Fin 3=>lJ ((jet U i).eval x) *
        nX) (lV (qz x) (Z8 P S)) := by
  let f :=qz x
  let g (i:Fin 3) :(Polynomial ao) :=lJ (f (jet U i))*nX
  change (mapRingHom f) (t9 lJ
    (fun i:Fin 3=>lJ (jet S i)+Polynomial.C (jet U i)*nX) P) =
    u8 lJ g
      (lV f (t9 ov
        (fun i=>c9 i+MvPolynomial.C (jet S i)) P))
  rw [JK,MvPolynomial.eval₂Hom_map_hom]
  change _=u8 (Polynomial.C.comp f) g
    (u8 ov
      (fun i=>c9 i+MvPolynomial.C (jet S i)) P)
  rw [MvPolynomial.map_eval₂Hom]
  have hl: (mapRingHom f).comp lJ=Polynomial.C.comp f :=Dv fun p=> by simp
  have hr : (u8 (Polynomial.C.comp f) g).comp ov =
      Polynomial.C.comp f :=Dv fun p=> by simp
  rw [hl,hr]
  congr 1
  funext i
  simp [g,add_comm]
theorem bfX (P:af 3) (S L:(Polynomial ao)) (hL:L≠0) (d:ℕ)
    (h : ∀ (V:(Polynomial ao)),V.natDegree≤2 → ∀ j<d,(line P S (L*V)).coeff j=0) :
    wU P S d:= by
  intro m hm
  change d≤ m.degree
  by_contra! hlt
  have hz (x :ao) (hx :L.eval x≠0) : ((Z8 P S).coeff m).eval x=0:= by
    let A:=lV (qz x) (Z8 P S)
    let Q:=Du m.degree A
    have hQ:Q=0:= by
      apply (MvPolynomial.homogeneousComponent_isHomogeneous _ _).eq_zero_of_forall_eval_eq_zero
      intro v
      obtain ⟨V,hV,hv⟩:=b2g L x hx v
      have heval :=oD (qz x) (h V hV m.degree hlt)
      rw [p6,← zm,b7M] at heval
      let along (u:Fin 3→ao) :=
        (t9 lJ (fun i=>lJ (u i)*nX) A).coeff
          m.degree
      have hdir :=oD along (funext hv)
      have hvanish:along v=0:=hdir.symm.trans heval
      simpa only [along,bXP] using hvanish
    have hcoeff :=oD (fun F:u5 (Fin 3) ao=>F.coeff m) hQ
    simpa [Q,IT,A,Aa]
      using hcoeff
  have hzero : (Z8 P S).coeff m=0:= by
    apply eq_zero_of_infinite_isRoot
    refine (finite_setOfPred_isRoot hL).infinite_compl.mono ?_
    intro x hx
    exact hz x hx
  exact MvPolynomial.mem_support_iff.mp hm hzero
end
end anj
end
section
namespace anj
noncomputable section
open DdK1 aR
open scoped Polynomial BigOperators
end
end anj
end

end Merged_DdCS

-- merged module DdZZ0RELd
section Merged_DdZZ0RELd
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit true
namespace P5_8
noncomputable section
open i4 PolynomialDifferential MvPolynomial
open scoped BigOperators

abbrev Equation :=apQ.Equation
def legacySmall:Source :=
  ⟨61,83,25,11,(aH1 83 25 11).filter
    (fun j=>j.b+j.c≤25-(j.q - 76)/2)⟩
def small:Source := ⟨62,84,26,11,aH1 84 26 11⟩
def bo8:Source :=⟨4600,6251,1959,979,aH1 6251 1959 979⟩
def Moments (s :Source) (T S V:ℕ) :Prop :=
 s.E.card=T∧(∑ j∈s.E,j.q)=S∧(∑ j∈s.E,j.v)=V
structure Jn where
 B:ℕ
 J:ℕ
 C:ℕ
def caps (Q:Equation) :Jn :=
 ⟨jetTotalDegree Q,Q.weightedTotalDegree indexWeight,jetDegree Q (Fin.last 2)⟩
def Jn.repair (s :Jn) :Jn :=
 let c:=min s.C (min s.B (s.J/2))
 ⟨s.B,min s.J (s.B+c),c⟩
def Jn.wD (s a :Jn) :Jn :=
 ⟨s.B-a.B,s.J-a.J,s.C-a.C⟩
def tetra (n:ℕ) :ℕ:=n*(n - 1)*(n - 2)/6
def aMt (s :Jn) :ℕ :=
  let z :=min s.B (min (s.J/2) s.C)
  let d:=min (z+1) (s.J+1 - s.B)
  tetra (s.B+3) - tetra (s.B+3 - d) +
    (z+1 - d)*(s.J+1 - d - z)*(2*s.B+2 - s.J)/2
def donorCaps :Jn:=⟨6251,1959,979⟩
def smallCaps :Jn:=⟨84,26,11⟩
def chartCaps :Jn:=⟨a₀ small,D small,e small⟩
def Gq (a :Jn) :ℕ :=
  ∑ i∈Finset.range (donorCaps.B/a.B),
    let l:=i+1
    if l*a.J≤donorCaps.J∧l*a.C≤donorCaps.C then
      aMt (donorCaps.wD ⟨l*a.B,l*a.J,l*a.C⟩)
    else 0
def ke (L R:BL 2) :Ideal (BL 2) :=Ideal.span {L,R}
def chartOpen (P:Ideal (BL 2)) (T:Chart 2) :Set (Fin 3→nU) :=
 {x | x∈zeroLocus nU P∧MvPolynomial.eval x T.denominator≠0}
structure ProperCharts (L R:BL 2) where
 count:ℕ
 component:Fin count→ Ideal (BL 2)
 distinct :Function.Injective component
 minimal : ∀ i,component i∈(ke L R).minimalPrimes
 bY:Fin count→Chart 2
 den_reg : ∀ i,(bY i).denominator∉component i
 bands : ∀ i,bHP small (bY i).denominator ∧
   ∀ j,bHP small ((bY i).numerator j)
 recover : ∀ i x,x∈chartOpen (component i) (bY i) →
   ∀ j:Fin 3,awb ((bY i).output x) j.val=x j
def ProperCharts.image {L R:BL 2} (F:ProperCharts L R) (i:Fin F.count) :=
 (F.bY i).output '' chartOpen (F.component i) (F.bY i)
def ProperCharts.ideal {L R:BL 2} (F:ProperCharts L R) (i:Fin F.count) :
    Ideal jo:=vanishingIdeal nU (F.image i)
def mixedTerm (x y z :Jn) :ℕ:=x.C*(y.J - y.C)*(2*z.B - z.J)
def tW (a b u:Jn) :ℕ :=
  (mixedTerm a b u+mixedTerm a u b+mixedTerm b a u +
    mixedTerm b u a+mixedTerm u a b+mixedTerm u b a)/2
def properDegree (a :Jn) :ℕ :=
 tW (smallCaps.wD a).repair (donorCaps.wD a).repair chartCaps
def componentCap (a :Jn) :ℕ:=(84-a.B)*(6251-a.B)
def tariffShape (a :Jn) :Source :=
 ⟨1,max 2 (max a.B a.J),max 2 a.J,max 1 a.C,∅⟩
end
end P5_8

end Merged_DdZZ0RELd

-- merged module DdZENrqsd
section Merged_DdZENrqsd
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming Finset.range→aU,Finset.range_mono→mD,Finset.sum_congr→lz,MvPolynomial.X→c9,Nat.mul_le_mul_left→nI,Nat.sub_add_cancel→n5,Nat.sub_le_sub_right→nX,P5_8.Moments→lI,P5_8.legacySmall→cy,Submodule→nq,min_le_left→lV,min_le_right→lJ
section
set_option autoImplicit true
namespace P5_8
noncomputable section
open i4 Finset PolynomialDifferential
open scoped BigOperators
private theorem lower_q (j:Jet) :Jet.q ⟨j.c,j.b,j.a-1⟩≤j.q:= by
 change j.a - 1+j.b+j.c≤j.a+j.b+j.c
 omega
private theorem fullBox_shape (m B J C:ℕ) (hm:0< m) (hc:0<C)
  (hJC:2*C≤J) (hBJ:J≤B) (hp:max N (B*(B-1))<p) :
  Rz ⟨m,B,J,C,aH1 B J C⟩:= by
 have hmem:=b8U hBJ hJC
 refine ⟨hm,hc,hJC,hBJ,hp,fun j hj=>(hmem j).mp hj,?_⟩
 intro j hj _
 obtain ⟨hq,hv,ht⟩:=(hmem j).mp hj
 exact (hmem _).mpr ⟨(lower_q j).trans hq,hv,ht⟩
theorem small_shape : Rz small :=
 fullBox_shape 62 84 26 11 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem donor_shape :Rz bo8 :=
 fullBox_shape 4600 6251 1959 979 (by decide) (by decide) (by decide) (by decide) (by decide)
end
end P5_8
end
section
set_option autoImplicit true
namespace P5_8_1
open ju (total)
abbrev source :=cy
def aAa (q u h:ℕ) :=u+2*q+h+1-86
def bvg (q u h:ℕ) :=min (q+1 - h) (u+2*(q-h)+1 - 25)
def a8b (q u h:ℕ) :=bvg q u h-aAa q u h
def ayp (u b:ℕ) :=(26-(u+b))/2
def bnz (q b:ℕ) :=min 12 (min (q-b+1) (min ((25-b)/2+1) (26-(q-76)/2-b)))
def bC1 (q u b:ℕ) :=bnz q b-ayp u b
abbrev af (q u:ℕ) :=(h:Fin (q+1))×Fin (a8b q u h)
abbrev qB (q u:ℕ) :=(b:Fin (min q 25+1))×Fin (bC1 q u b)
def ee (q u h i:ℕ) :i4.Jet :=
 let d:=aAa q u h+i
 ⟨q-(h+d),d,h⟩
def rowJet (q u:ℕ) (r :af q u) :i4.Jet:=ee q u r.1 r.2
def bny (q u b i:ℕ) :i4.Jet :=
 let c:=ayp u b+i
 ⟨c,b,q-(b+c)⟩
def bYa (q u:ℕ) (s :qB q u) :i4.Jet:=bny q u s.1 s.2
def Bs (q u:ℕ) :Matrix (af q u) (qB q u) (ZMod i4.p) :=
 fun r s=>i4.alu (rowJet q u r) (bYa q u s)
def rows (q u:ℕ) :=total (a8b q u) (q+1)
def cols (q u:ℕ) :=total (bC1 q u) (min q 25+1)
def b9S (q u:ℕ) :=min (rows q u) (cols q u)
open i4 MvPolynomial
abbrev F:=ZMod p
abbrev lK:=MvPolynomial (Fin 3) F
abbrev Orders :=ℕ×ℕ
abbrev Flags :=Orders×Orders×Orders
def sourceOrders (f :Flags) (e :Fin 3 →₀ ℕ) :Prop :=
 f.1.1≤e 1+e 2∧f.1.2≤e 1+2*e 2 ∧
 f.2.1.1≤e 0+e 1∧f.2.1.2≤2*e 0+e 1
def targetOrders (f :Flags) (e :Fin 3 →₀ ℕ) :Prop :=
 f.2.2.1≤e 0+e 2∧f.2.2.2≤2*e 0+e 2
noncomputable def contactChange :lK →ₐ[F] lK :=
 aeval ![c9 0+MvPolynomial.X 1-MvPolynomial.X 2,c9 1,c9 2]
noncomputable def flagSpace (d:ℕ) (f :Flags) :nq F lK :=
 (restrictSupport F {e | e.degree=d∧sourceOrders f e}) ⊓
   (restrictSupport F {e | targetOrders f e}).comap contactChange.toLinearMap
def iO (q:ℕ) :=min q (25-(q-76)/2)
def blockFlags (q u:ℕ) :Flags :=
 let d:=iO q
 ((0,25-u),(d-11,2*d-25),(0,86-q-u))
def triangle (n:ℕ) :=n*(n+1)/2
def cost (a :Orders) :ℕ :=
 let b:=max a.1 ((a.2+1)/2)
 triangle b+triangle (a.2-b)
def rawLower (d:ℕ) (f :Flags) :ℕ :=
 triangle (d+1)-(cost f.1+cost f.2.1+cost f.2.2)
def factorOrders :Fin 6→Flags
 | 0=>((1,2),(0,0),(1,1))
 | 1=>((1,1),(1,1),(0,0))
 | 2=>((0,0),(1,1),(1,1))
 | 3=>((0,0),(1,2),(0,0))
 | 4=>((0,0),(0,0),(1,2))
 | 5=>((1,1),(1,2),(1,2))
def yE (i:Fin 6) :ℕ:=if i=5 then 2 else 1
noncomputable def factorForm:Fin 6→lK
 | 0=>MvPolynomial.X 2
 | 1=>MvPolynomial.X 1
 | 2=>MvPolynomial.X 0-MvPolynomial.X 1
 | 3=>MvPolynomial.X 0
 | 4=>MvPolynomial.X 0-MvPolynomial.X 1+MvPolynomial.X 2
 | 5=>(MvPolynomial.X 0-MvPolynomial.X 1)*MvPolynomial.X 1+MvPolynomial.X 0*MvPolynomial.X 2
def remove (f :Flags) (i:Fin 6) (k :ℕ) :Flags :=
 let a :=factorOrders i
 let sub (x y :Orders) :Orders :=(x.1-k*y.1,x.2-k*y.2)
 (sub f.1 a.1,sub f.2.1 a.2.1,sub f.2.2 a.2.2)
abbrev Steps :=List (Fin 6×ℕ)
def flagLower (d:ℕ) (f :Flags) :Steps→ℕ
  | []=>rawLower d f
  | (i,k)::xs=>if k*yE i≤d then
      max (rawLower d f) (flagLower (d-k*yE i) (remove f i k) xs)
    else rawLower d f
end P5_8_1
end
section
set_option autoImplicit true
namespace P5_8_1
open i4 Finset
open scoped BigOperators
private def bbW (c:ℕ) :=aU (25 - 2*c+1)
private def E0 (c b:ℕ) :=min 83 (127 - 2*(b+c))+1-(b+c)
private theorem support_eq :
  P5_8.legacySmall.E=(aU 12).sigma fun c=>(bbW c).sigma fun b=>aU (E0 c b) := by
 apply Finset.ext
 intro j
 rcases j with ⟨c,b,a⟩
 change (⟨c,b,a⟩:Jet)∈(aH1 83 25 11).filter
  (fun j=>j.b+j.c≤25-(j.q-76)/2)↔_
 rw [Finset.mem_filter,i4.b8U (by decide) (by decide)]
 simp only [bbW,E0,mem_sigma,mem_range,
  Jet.q,Jet.v,Jet.a,Jet.b,Jet.c]
 omega
private def po (c:ℕ) := ∑ b∈bbW c,E0 c b
private def awL (c:ℕ) := ∑ b∈bbW c,
 (E0 c b*(E0 c b - 1)/2+E0 c b*(b+c))
private def aoi (c:ℕ) := ∑ b∈bbW c,E0 c b*(b+2*c)
private theorem bVY:P5_8.legacySmall.E.card = ∑ c∈aU 12,po c:= by
 simp only [support_eq,card_sigma,card_range,po]
private theorem dAo: (∑ j∈P5_8.legacySmall.E,j.q) = ∑ c∈aU 12,awL c:= by
 simp only [support_eq,sum_sigma,awL,Jet.q,Jet.a,Jet.b,Jet.c]
 apply lz rfl
 intro c _
 apply lz rfl
 intro b _
 simp only [Nat.add_assoc,sum_add_distrib,sum_range_id,sum_const,card_range,smul_eq_mul,Nat.mul_add]
private theorem a1U: (∑ j∈P5_8.legacySmall.E,j.v) = ∑ c∈aU 12,aoi c:= by
 simp only [support_eq,sum_sigma,aoi,Jet.v,Jet.b,Jet.c,sum_const,card_range,smul_eq_mul]
private def Acc (c t s v :ℕ) :Prop :=
 (∑ i∈aU c,po i)=t ∧
 (∑ i∈aU c,awL i)=s∧(∑ i∈aU c,aoi i)=v
private theorem step {c t s v x y z :ℕ} (h:Acc c t s v)
  (ht:po c=x) (hs :awL c=y) (hv :aoi c=z) :
  Acc (c+1) (t+x) (s+y) (v+z) := by
 unfold Acc at h ⊢
 simp only [sum_range_succ,h.1,h.2.1,h.2.2,ht,hs,hv,and_self]
local notation "az" prev "," a "," b "," c=>step prev (x :=a) (y :=b) (z :=c) rfl rfl rfl
private theorem r0:Acc 0 0 0 0:=⟨rfl,rfl,rfl⟩
private theorem r1 :Acc 1 1847 87062 21483:=az r0,1847,87062,21483
private theorem r2 :Acc 2 3557 167935 43351 :=az r1,1710,80873,21868
private theorem r3:Acc 3 5128 242438 65224 :=az r2,1571,74503,21873
private theorem r4 :Acc 4 6558 310388 86724 :=az r3,1430,67950,21500
private theorem r5:Acc 5 7845 371600 107475:=az r4,1287,61212,20751
private theorem r6:Acc 6 8989 426056 127155:=az r5,1144,54456,19680
private theorem r7:Acc 7 9990 473740 145446:=az r6,1001,47684,18291
private theorem r8:Acc 8 10848 514638 162034 :=az r7,858,40898,16588
private theorem r9:Acc 9 11563 548738 176609:=az r8,715, 34100,14575
private theorem dz :Acc 10 12135 576030 188865:=az r9,572,27292,12256
private theorem dD:Acc 11 12564 596506 198500:=az dz,429,20476,9635
private theorem dK:Acc 12 12850 610160 205216:=az dD,286,13654,6716
theorem bsK:lI cy 12850 610160 205216:= by
 unfold lI
 rw [bVY,dAo,a1U]
 exact dK
end P5_8_1
end
section
set_option autoImplicit true
namespace P5_8_2
open i4 Finset MvPolynomial
abbrev F:=ZMod i4.p
abbrev lK:=MvPolynomial (Fin 3) F
abbrev Orders :=ℤ×ℤ
abbrev Flags :=Fin 3→Orders
noncomputable section
def bqh (i:Fin 3) :lK →ₐ[F] lK :=
  let h:lK:=c9 0
  let u:lK:=c9 1
  let v :lK:=c9 2
  aeval (if i=0 then ![h-u,u,v]
    else if i=1 then ![v-u,u,h] else ![v-u,h,u])
def flagSpace (i:Fin 3) (a :Orders) :nq F lK :=
  (AddMonoidAlgebra.supported F F {e :Fin 3 →₀ ℕ |
    a.1≤(e 1 :ℤ)+e 2∧a.2≤(e 1 :ℤ)+2*e 2}).comap
    (bqh i).toLinearMap
def planeSpace (d:ℕ) (a :Flags) :nq F lK :=
 homogeneousSubmodule (Fin 3) F d ⊓ ⨅ i,flagSpace i (a i)
end
def normalize (a :Orders) :Orders :=
 let u:=max 0 (max a.1 ((a.2+1)/2))
 (u,max u a.2)
def tri (n:ℕ) :ℕ:=n*(n+1)/2
def yC (a :Orders) :ℕ :=
 let a :=normalize a
 tri a.1.toNat+tri (a.2 - a.1).toNat
def expected (d:ℕ) (a :Flags) :ℕ :=
 tri (d+1)-(yC (a 0)+yC (a 1)+yC (a 2))
def yE (j:Fin 6) :ℕ:=if j=5 then 2 else 1
def factorFlags (j:Fin 6) :Flags :=
  ![![(1,2),(0,0),(1,1)],![(1,1),(1,1),(0,0)],![(0,0),(1,1),(1,1)],
    ![(0,0),(1,2),(0,0)],![(0,0),(0,0),(1,2)],![(1,1),(1,2),(1,2)]] j
abbrev Multiplicities :=Fin 6→ℕ
def cost (m:Multiplicities) :ℕ := ∑ j,m j*yE j
def wD (a :Flags) (m:Multiplicities) :Flags := fun i =>
 ((a i).1 - ∑ j,(m j:ℤ)*(factorFlags j i).1,
  (a i).2 - ∑ j,(m j:ℤ)*(factorFlags j i).2)
def deg (q:ℕ) :ℕ:=min q 1959
def offset (u:ℕ) :ℤ:=(u:ℤ)-(1959:ℕ)
def initialFlags (q u:ℕ) :Flags :=
  ![(0,-offset u),((deg q:ℤ)-979,2*(deg q:ℤ) - 1959),
    (0,4600-(q:ℤ) - offset u)]
def m5 (q u:ℕ) (m:Multiplicities) :ℕ :=
 if cost m≤deg q then expected (deg q - cost m) (wD (initialFlags q u) m) else 0
end P5_8_2
end
section
namespace P5_8_5
noncomputable section
open i4 aFz P5_8 MvPolynomial
def jetCaps (p:BL 2) :Jn :=
 ⟨p.totalDegree,p.weightedTotalDegree Fin.val,p.degreeOf (Fin.last 2)⟩
def aEl (I:Ideal (BL 2)) (u:Jn) (m:ℕ) :
    nq nU (BL 2 ⧸ I) :=
  (GS (m*u.B) (m*u.J) (m*u.C)).map (Ideal.Quotient.mkₐ nU I).toLinearMap
instance (I:Ideal (BL 2)) (u:Jn) (m:ℕ) :
  Module.Finite nU (aEl I u m) := by
 unfold aEl
 infer_instance
def boxDifference (u a b:Jn) (m:ℚ) :ℚ :=
  let B:=m*u.B
  let J:=m*u.J
  let C:=m*u.C
  anJ B J C-anJ (B-a.B) (J-a.J) (C-a.C) -
    anJ (B - b.B) (J - b.J) (C - b.C) +
    anJ (B-a.B - b.B) (J-a.J - b.J) (C-a.C - b.C)
end
end P5_8_5
end
section
set_option autoImplicit true
namespace P5_8_6
open P5_8 Finset
open scoped BigOperators
def row (B J c:ℕ) :ℕ :=
 ∑ b∈aU (J+1 - 2*c),(B+1-(c+b))
private theorem row_cut (B J c:ℕ) :
  row B J c = ∑ b∈aU (min (J+1-2*c) (B+1-c)),(B+1-c-b) := by
 unfold row
 simp only [Nat.sub_sub]
 symm
 refine sum_subset (mD (lV ..)) ?_
 intro b hb hm
 rw [mem_range] at hb hm
 omega
private theorem sum_desc (n x v :ℕ) (h:v*(n-1)≤x) :
    2*(∑ i∈aU n,(x-v*i))=n*(2*x-v*(n-1)) := by
  have hs : (∑ i∈aU n,(x-v*i))+v*(∑ i∈aU n,i)=n*x := by
    rw [mul_sum,← sum_add_distrib]
    calc
      _ = ∑ i∈aU n,x := by
        apply lz rfl
        intro i hi
        have hi' : i≤n-1 := by have :=mem_range.mp hi; omega
        exact n5 ((nI v hi').trans h)
      _ = _:= by simp
  have ht:=congrArg (fun a :ℕ=>2*a) hs
  rw [Nat.mul_add,show 2*(v*(∑ i∈range n,i))=v*((∑ i∈range n,i)*2) by ring,
    sum_range_id_mul_two] at ht
  have hsum:n*(2*x-v*(n-1))+v*(n*(n-1))=2*(n*x) := calc
    _=n*((2*x-v*(n-1))+v*(n-1)) := by ring
    _ = _:= by rw [n5 (h.trans (by omega))]; ring
  omega
private theorem row_total (B J c:ℕ) (h:B+c≤J) (hc:c≤B) :
  row B J c=(B+2-c).choose 2 := by
 rw [row_cut,min_eq_right (by omega),Nat.choose_two_right]
 have hd:=sum_desc (B+1-c) (B+1-c) 1 (by omega)
 rw [one_mul,show 2*(B+1-c)-(B+1-c-1)=B+2-c by omega] at hd
 simp only [one_mul] at hd
 rw [show B+2-c-1=B+1-c by omega,Nat.mul_comm (B+2-c)]
 omega
private theorem row_index (B J c:ℕ) (h:J≤B+c) (hc:2*c≤J) :
  2*row B J c=(J+1-2*c)*(2*B+2-J) := by
 rw [row_cut,min_eq_left (by omega)]
 have hd:=sum_desc (J+1-2*c) (B+1-c) 1 (by omega)
 simpa only [one_mul,show 2*(B+1-c)-(J+1-2*c-1)=2*B+2-J by omega] using hd
private theorem tetra_choose (n:ℕ) :tetra n=n.choose 3:= by
 rw [Nat.choose_eq_descFactorial_div_factorial]
 simp only [tetra,Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one]
 change n*(n-1)*(n-2)/6=((n-2)*((n-1)*(n-0)))/6
 rw [Nat.sub_zero]
 congr 1
 ring
private theorem sum_choose (x d:ℕ) (h:d≤x) :
   (∑ i∈aU d,(x-i).choose 2)=(x+1).choose 3-(x+1-d).choose 3:= by
 induction d with
 | zero=>simp
 | succ d ih =>
   rw [sum_range_succ,ih (by omega)]
   have he :x+1-d=(x-d)+1 := by omega
   have he' : x+1-(d+1)=x-d:= by omega
   have hs : (x+1-d).choose 3=(x-d).choose 2+(x+1-(d+1)).choose 3:= by
     rw [he,he',Nat.choose_succ_succ']
   have hm: (x+1-d).choose 3≤(x+1).choose 3:=Nat.choose_le_choose _ (Nat.sub_le ..)
   omega
private theorem sum_index (B J z d:ℕ) (hz :2*z≤J) (hd:d≤z+1)
   (hi : ∀ i,i<z+1-d→J≤B+(d+i)) :
   (∑ i∈aU (z+1-d),row B J (d+i)) =
     (z+1-d)*(J+1-d-z)*(2*B+2-J)/2 := by
 let r :=z+1-d
 change (∑ i∈aU r,row B J (d+i))=r*(J+1-d-z)*(2*B+2-J)/2
 have hs :2*(∑ i∈aU r,row B J (d+i)) =
     (∑ i∈aU r,(J+1-2*d-2*i))*(2*B+2-J) := by
   rw [mul_sum,sum_mul]
   apply lz rfl
   intro i hm
   have he :i<z+1-d:=mem_range.mp hm
   rw [row_index B J (d+i) (hi i he) (by omega),show J+1-2*(d+i)=J+1-2*d-2*i by omega]
 have hh: (∑ i∈aU r,(J+1-2*d-2*i))=r*(J+1-d-z) := by
   by_cases hd' : d≤z
   · have hs' := sum_desc r (J+1-2*d) 2 (by dsimp [r]; omega)
     rw [show 2*(J+1-2*d)-2*(r-1)=2*(J+1-d-z) by dsimp [r]; omega] at hs'
     rw [← Nat.mul_assoc,Nat.mul_comm r 2,Nat.mul_assoc] at hs'
     omega
   · have hr :r=0:= by dsimp [r]; omega
     simp [hr]
 rw [hh] at hs
 omega
theorem box_formula (B J C:ℕ) :
    aMt ⟨B,J,C⟩ = ∑ c∈aU (C+1),row B J c:= by
  let z :=min B (min (J/2) C)
  let d:=min (z+1) (J+1-B)
  have hzB:z≤B:=lV ..
  have hzJ:2*z≤J:= by
    have :z≤J/2 :=(lJ ..).trans (lV ..)
    omega
  have hzC:z≤C:=(lJ ..).trans (lJ ..)
  have hd:d≤z+1 :=lV ..
  have hdJ:d≤J+1-B:=lJ ..
  have hcut: (∑ c∈aU (z+1),row B J c) = ∑ c∈aU (C+1),row B J c:= by
    refine sum_subset (mD (by omega)) ?_
    intro c hc hcz
    have hzc:z<c:= by rw [mem_range] at hcz; omega
    by_cases hcB:B<c
    · simp only [row]
      exact sum_eq_zero fun b _=> by omega
    · have hcJ:J+1-2*c=0:= by
        have :=mem_range.mp hc
        dsimp [z] at hzc
        omega
      simp [row,hcJ]
  have hhead: (∑ c∈aU d,row B J c)=tetra (B+3) - tetra (B+3-d) := calc
    _ = ∑ c∈aU d,(B+2-c).choose 2 := by
      apply lz rfl
      intro c hc
      have :=mem_range.mp hc
      exact row_total B J c (by omega) (by omega)
    _ = _:= by rw [sum_choose _ _ (by omega),tetra_choose,tetra_choose]
  have htail:=sum_index B J z d hzJ hd (by
    intro i hi
    have hlt:d<z+1 := by omega
    have he :d=J+1-B:=min_eq_right (by dsimp [d] at hlt; omega)
    omega)
  change tetra (B+3) - tetra (B+3-d)+(z+1-d)*(J+1-d-z)*(2*B+2-J)/2= _
  rw [← hhead,← htail,← sum_range_add,show d+(z+1-d)=z+1 by omega]
  exact hcut
theorem bmt {B J C B' J' C' : ℕ} (hB:B≤B') (hJ:J≤J') (hC:C≤C') :
  aMt ⟨B,J,C⟩≤aMt ⟨B',J',C'⟩:= by
 rw [box_formula,box_formula]
 apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (mD (by omega)))
 intro c _
 unfold row
 apply le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (mD (by omega)))
 intro b _
 exact nX (Nat.add_le_add_right hB 1) _
end P5_8_6
end

end Merged_DdZENrqsd

-- merged module DdZ8H1fka
section Merged_DdZ8H1fka
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming Finset.mem_filter→n5,Finset.sum_congr→lJ,Finset.sum_eq_zero→ oq,Finset.sum_fin_eq_sum_range→ oz,Fintype.card_sigma→ oy,MvPolynomial.X→lI,MvPolynomial.monomial→cy,Nat.add_sub_of_le→ oK,Nat.cast_add→nI,Nat.cast_mul→nq,Nat.cast_ofNat→ oj,Or.inr→lz,P5_8_1.contactChange→c9,ite_eq_left→ oY,ite_eq_right→nX,ju.total→aU,min_eq_left→lV,min_eq_right→mD,min_le_left→ ov,not_false_eq_true→ ox,not_true_eq_false→ oD
section
set_option autoImplicit true
namespace P5_8_1
open scoped BigOperators
open i4 (Jet aCq aTf GU)
open ju (abt)
local instance :Fact (Nat.Prime i4.p) :=⟨KoalaBear.is_prime⟩
private abbrev xN (q u:ℕ) :=
 {r :aCq 61 q ((u:ℤ)-25) // 0≤(u:ℤ)-25+(r.val.v :ℤ)}
private theorem active_of_nonzero (q u:ℕ) (r :aCq 61 q ((u:ℤ)-25))
   (s :aTf source q ((u:ℤ)-25))
   (hn:GU source q ((u:ℤ)-25) r s≠0) :
   0≤(u:ℤ)-25+(r.val.v :ℤ) := by
 have hs :=(Finset.mem_filter.mp s.property).2.2
 change i4.alu r.val s.val≠0 at hn
 unfold i4.alu at hn
 split at hn
 · rename_i h
   have hb:=h.1
   have hc:=h.2.1
   simp only [Jet.v,nI,nq,oj] at *
   omega
 · exact (hn rfl).elim
private theorem bLI (q u c d h:ℕ)
  (hr : (⟨c,d,h⟩:Jet)∈aCq 61 q ((u:ℤ)-25))
  (ha :0≤(u:ℤ)-25+(Jet.v ⟨c,d,h⟩:ℤ)) :
  h<q+1∧aAa q u h≤d∧d<bvg q u h∧q-(h+d)=c:= by
 simp only [aCq,n5 ,Finset.mem_sigma,Finset.mem_range,
  Finset.mem_singleton,Jet.v,Jet.b,Jet.c,Jet.a,nI,nq,
  oj] at hr ha
 unfold aAa bvg
 omega
private theorem cGN (q u c b a :ℕ)
  (hs : (⟨c,b,a⟩:Jet)∈aTf source q ((u:ℤ)-25)) :
  b< min q 25+1∧ayp u b≤ c∧c<bnz q b∧q-(b+c)=a := by
 change (⟨c,b,a⟩:Jet)∈((i4.aH1 83 25 11).filter _).filter _ at hs
 rw [n5 ,n5 ,i4.b8U (by decide) (by decide)] at hs
 simp only [Jet.q,Jet.v,Jet.a,Jet.b,Jet.c,nI,nq,
  oj] at hs
 unfold ayp bnz
 omega
private def aJo (q u:ℕ) :
   xN q u→af q u
 | ⟨⟨⟨c,d,h⟩,hr⟩,ha⟩ =>
   let H :=bLI q u c d h hr ha
   ⟨⟨h,H.1⟩,⟨d-aAa q u h,by
     change d-aAa q u h<bvg q u h-aAa q u h
     obtain ⟨_,hlo,hhi,_⟩:=H
     omega⟩⟩
private def bX9 (q u:ℕ) :
   ↥(aTf source q ((u:ℤ)-25))→qB q u
 | ⟨⟨c,b,a⟩,hs⟩ =>
   let H :=cGN q u c b a hs
   ⟨⟨b,H.1⟩,⟨c-ayp u b,by
     change c-ayp u b<bnz q b-ayp u b
     obtain ⟨_,hlo,hhi,_⟩:=H
     omega⟩⟩
private theorem fY7 (q u:ℕ) (r :xN q u) :
  rowJet q u (aJo q u r)=r.val.val := by
 rcases r with ⟨⟨⟨c,d,h⟩,hr⟩,ha⟩
 obtain ⟨_,hlo,_,hc⟩:=bLI q u c d h hr ha
 change (⟨q-(h+(aAa q u h+(d-aAa q u h))),aAa q u h+(d-aAa q u h),h⟩:Jet)= _
 rw [oK hlo,hc]
private theorem dNi (q u:ℕ) (s : ↥(aTf source q ((u:ℤ)-25))) :
  bYa q u (bX9 q u s)=s.val := by
 rcases s with ⟨⟨c,b,a⟩,hs⟩
 obtain ⟨_,hlo,_,ha⟩:=cGN q u c b a hs
 change (⟨ayp u b+(c-ayp u b),b,q-(b+(ayp u b+(c-ayp u b)))⟩:Jet)= _
 rw [oK hlo,ha]
theorem cDg (q u:ℕ) :
   (GU source q ((u:ℤ)-25)).rank≤(Bs q u).rank := by
 let M:=GU source q ((u:ℤ)-25)
 have hs : (M.submatrix (Subtype.val :xN q u→_) id).rank=M.rank := by
   apply Matrix.rank_submatrix_eq_of_ne_zero_mem_range
   intro r s hn
   exact ⟨⟨r,active_of_nonzero q u r s hn⟩,rfl⟩
 have he :M.submatrix (Subtype.val :xN q u→_) id =
     (Bs q u).submatrix (aJo q u) (bX9 q u) := by
   ext r s
   exact congrArg₂ i4.alu (fY7 q u r).symm (dNi q u s).symm
 change M.rank≤_
 rw [← hs,he]
 exact Matrix.rank_submatrix_le _ _ _
theorem cEk (q u:ℕ) :Fintype.card (af q u)=rows q u:= by
 simp only [af,oy ,Fintype.card_fin,rows,abt,
  oz]
 exact lJ rfl fun i hi=> by simp [Finset.mem_range.mp hi]
theorem cEe (q u:ℕ) :Fintype.card (qB q u)=cols q u:= by
 simp only [qB,oy ,Fintype.card_fin,cols,abt,
  oz]
 exact lJ rfl fun i hi=> by simp [Finset.mem_range.mp hi]
theorem fTg (q u:ℕ) : (Bs q u).rank≤b9S q u:= by
 exact le_min ((Bs q u).rank_le_card_height.trans_eq (cEk q u))
  ((Bs q u).rank_le_card_width.trans_eq (cEe q u))
end P5_8_1
end
section
set_option autoImplicit true
namespace P5_8_1
open ju (total)
private def tri (n:ℕ) :=n*(n-1)/2
private theorem tri_succ (n:ℕ) :tri (n+1)=n+tri n:= by
 simp only [tri,← Nat.choose_two_right,Nat.choose_succ_succ' n 1,Nat.choose_one_right]
private def down (s a n:ℕ) :=
 let d:=min n ((a+s-1)/s)
 d*a - s*tri d
private theorem down_eq (s a n:ℕ) (hs :s=1∨s=2∨s=3) :
    aU (fun h=>a-s*h) n=down s a n:= by
  let t:=(a+s-1)/s
  have hp (i:ℕ) (hi:i<t) :s*i≤a := by
    dsimp [t] at hi
    rcases hs with rfl|rfl|rfl <;> omega
  have hz (i:ℕ) (hi:t≤ i) :a≤ s*i:= by
    dsimp [t] at hi
    rcases hs with rfl|rfl|rfl <;> omega
  have h (n:ℕ) :aU (fun h=>a-s*h) n+s*tri (min n t)=min n t*a := by
    induction n with
    | zero=>simp [total,tri]
    | succ n ih =>
      by_cases hn:n<t
      · have hmul :=hp n hn
        simp only [lV hn.le] at ih
        rw [min_eq_left (by omega :n+1≤t),total,tri_succ,Nat.mul_add,
          Nat.add_mul,one_mul]
        omega
      · simp only [min_eq_right (by omega :t≤n)] at ih
        rw [min_eq_right (by omega :t≤n+1),total,Nat.sub_eq_zero_of_le (hz n (by omega)),
          add_zero]
        exact ih
  change _=min n t*a - s*tri (min n t)
  have hn:=h n
  omega
private theorem bh5 (f g:ℕ→ℕ) (n:ℕ) :
   aU (fun i=>f i+g i) n=aU f n+total g n:= by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [total,ih]; omega
private theorem total_prefix (f :ℕ→ℕ) (n r :ℕ) :
    aU (fun i=>if i< r then f i else 0) n=aU f (min n r) := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    by_cases h:n< r
    · simp only [aU,ih,oY h,lV h.le,lV (by omega :n+1≤ r)]
    · simp only [total,ih,ite_eq_right h,add_zero,min_eq_right (by omega :r≤n),
        mD  (by omega :r≤n+1)]
private theorem vo (f :ℕ→ℕ) (n l r :ℕ) (hl:l≤n) (hr :r≤n) :
    aU (fun i=>if l≤ i∧i< r then f i else 0) n=aU f r - aU f l:= by
  have he (i:ℕ) :
      (if l≤ i∧i< r then f i else 0)+(if i<l then f i else 0) =
        if i< max l r then f i else 0:= by
    by_cases h₁:i<l <;> by_cases h₂:i< r <;> simp [h₁,h₂,lt_max_iff]
  have h:=congrArg (fun f=>aU f n) (funext he)
  rw [bh5,total_prefix,total_prefix,mD hl,mD (max_le hl hr)] at h
  have hm:Monotone (aU f) :=
    monotone_nat_of_le_succ fun n=> by rw [aU]; omega
  rw [hm.map_max] at h
  omega
private theorem row_pieces (a n j k l:ℕ) (hj:j<n)
    (hk :j<k↔n-j≤a-25-2*j) (hl:j<l↔a+j≤86) :
    min (n-j) (a-25-2*j)-(a+j-86) =
      (if j< min k l then n-j else 0) +
      (if l≤j∧j<k then 86+n-a-2*j else 0) +
      (if k≤j∧j<l then a-25-2*j else 0) +
      (if max k l≤j∧j<n then 61-3*j else 0) := by
  have hK' : k≤j ↔ ¬ j<k := by omega
  have hL' : l≤j ↔ ¬ j<l:= by omega
  simp only [lt_min_iff,max_le_iff,hK',hL']
  by_cases hK:j<k
  · rw [lV (hk.mp hK)]
    by_cases hL:j<l <;>
      simp only [hK,hL,hj,and_true,and_false,oD,
        ox ,ite_true,ite_false,zero_add,add_zero] <;> omega
  · have hmin:a-25-2*j≤n-j:= by
      have hh:=(not_congr hk).mp hK
      omega
    rw [mD hmin]
    by_cases hL:j<l <;>
      simp only [hK,hL,hj,and_true,and_false,oD,
        ox ,ite_true,ite_false,zero_add,add_zero] <;> omega
def c5X (q u:ℕ) :=
 let a :=u+2*q+1
 let n:=q+1
 let k :=min n (a+1-(25+n))
 let l:=min n (87-a)
 down 1 n (min k l) +
 (down 2 (86+n-a) k - down 2 (86+n-a) l) +
 (down 2 (a-25) l - down 2 (a-25) k) +
 (down 3 61 n - down 3 61 (max k l))
theorem eQo (q u:ℕ) :rows q u=c5X q u:= by
  let a :=u+2*q+1
  let n:=q+1
  let k :=min n (a+1-(25+n))
  let l:=min n (87-a)
  have hk :k≤n:=ov _ _
  have hl:l≤n:=ov _ _
  let f₁:= fun h:ℕ=>if h< min k l then n-h else 0
  let f₂:= fun h:ℕ=>if l≤h∧h<k then 86+n-a-2*h else 0
  let f₃:= fun h:ℕ=>if k≤h∧h<l then a-25-2*h else 0
  let f₄:= fun h:ℕ=>if max k l≤h∧h<n then 61-3*h else 0
  have he (j:ℕ) (hj:j≤n) :
      aU (a8b q u) j=aU (fun h=>f₁ h+f₂ h+f₃ h+f₄ h) j:= by
    induction j with
    | zero=>rfl
    | succ j ih =>
      have PN :a8b q u j=f₁ j+f₂ j+f₃ j+f₄ j:= by
        have hj' : j<n:= by omega
        have hkJ:j<k↔n-j≤a-25-2*j:= by dsimp [k]; omega
        have hlJ:j<l↔a+j≤86:= by dsimp [l]; omega
        have h₀:u+2*(q-j)+1-25=a-25-2*j:= by dsimp [a,n] at *; omega
        have h₁:u+2*q+j+1-86=a+j-86:= by dsimp [a]; omega
        unfold a8b bvg aAa
        rw [h₀,h₁]
        exact row_pieces a n j k l hj' hkJ hlJ
      exact congrArg₂ Nat.add (ih ((Nat.le_succ j).trans hj)) PN
  change aU (a8b q u) n= _
  rw [he n le_rfl]
  simp only [bh5]
  dsimp only [f₁,f₂,f₃,f₄]
  rw [total_prefix,mD ((ov k l).trans hk),vo _ _ _ _ hl hk,
    vo _ _ _ _ hk hl,vo _ _ _ _ (max_le hk hl) le_rfl]
  change _=down 1 n (min k l)+(down 2 (86+n-a) k - down 2 (86+n-a) l) +
    (down 2 (a-25) l - down 2 (a-25) k)+(down 3 61 n - down 3 61 (max k l))
  rw [down_eq 2 _ _ (lz (Or.inl rfl)),down_eq 2 _ _ (lz (Or.inl rfl)),
    down_eq 2 _ _ (lz (Or.inl rfl)),down_eq 2 _ _ (lz (Or.inl rfl)),
    down_eq 3 _ _ (lz (lz rfl)),down_eq 3 _ _ (lz (lz rfl)),
    ← down_eq 1 n (min k l) (Or.inl rfl)]
  simp only [Nat.one_mul]
end P5_8_1
end
section
set_option autoImplicit true
namespace q1EkR5c
open i4 (Jet alu)
open P5_8_1 MvPolynomial
open scoped BigOperators
noncomputable section
abbrev Exp:=Fin 3 →₀ ℕ
def exponent (a b c:ℕ) :Exp :=
 Finsupp.single 0 a+Finsupp.single 1 b+Finsupp.single 2 c
@[simp] theorem exponent_zero (a b c:ℕ) :exponent a b c 0=a := by simp [exponent]
@[simp] theorem bpQ (a b c:ℕ) :exponent a b c 1=b:= by simp [exponent]
@[simp] theorem d5n (a b c:ℕ) :exponent a b c 2=c:= by simp [exponent]
private theorem exponent_eq (a b c x y z :ℕ) :
   exponent a b c=exponent x y z↔a=x∧b=y∧c=z := by
 constructor
 · intro h
   exact ⟨by simpa using DFunLike.congr_fun h 0,by simpa using DFunLike.congr_fun h 1,
    by simpa using DFunLike.congr_fun h 2⟩
 · rintro ⟨rfl,rfl,rfl⟩
   rfl
private theorem expand (a b c:ℕ) :
    c9 (cy (exponent a b c) 1) =
      ∑ h∈Finset.range (a+1),∑ j∈Finset.range (a-h+1),
        cy (exponent h (b+j) (c+(a-h-j)))
          ((-1 :F)^(a-h-j)*(a.choose h:F)*((a-h).choose j:F)) := by
  classical
  let E :lK:=lI 0
  let V:lK:=lI 1
  let W:lK:=lI 2
  have hx :cy (exponent a b c) (1 :F)=E^a*(V^b*W^c) := by
    simp only [E,V,W,X_pow_eq_monomial,monomial_mul_monomial,one_mul,exponent,add_assoc]
  have hE :c9 E=E+(V + -W) := by
    simp [E,V,W,c9,sub_eq_add_neg]
    ac_rfl
  have hV:c9 V=V:= by simp [V,c9]
  have hW:c9 W=W:= by simp [W,c9]
  rw [hx,map_mul,map_mul,map_pow,map_pow,map_pow,hE,hV,hW,
    add_pow E (V + -W),Finset.sum_mul]
  refine lJ rfl fun h _ => ?_
  rw [add_pow V (-W)]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine lJ rfl fun j _ => ?_
  have hneg : -W=cy (Finsupp.single 2 1) (-1 :F) := by
    simp only [W,lI,map_neg]
  have hcast (n:ℕ) : (n:lK)=cy 0 (n:F) := by
    rw [monomial_zero',map_natCast]
  rw [hneg]
  simp only [E,V,W,X_pow_eq_monomial,monomial_pow,hcast,
    monomial_mul_monomial,one_mul,mul_one]
  apply congrArg₂ (fun e v=>(cy e v :lK))
  · ext i
    fin_cases i <;> simp [exponent,Nat.add_comm]
  · ring
theorem contact_coeff (r s :Jet) (v :F) :
    (c9 (cy (exponent s.a s.b s.c) v)).coeff (exponent r.a r.b r.c) =
      alu r s*v := by
  have hm: (cy (exponent s.a s.b s.c) v :lK)=v•cy (exponent s.a s.b s.c) 1 := by
    simp [smul_monomial]
  rw [hm,show c9 (v•cy (exponent s.a s.b s.c) 1) =
    v•c9 (cy (exponent s.a s.b s.c) 1) from contactChange.toLinearMap.map_smul _ _,
    coeff_smul,smul_eq_mul,mul_comm v]
  congr 1
  classical
  let P:=s.b≤ r.b∧s.c≤ r.c∧r.a+(r.b-s.b)+(r.c-s.c)=s.a
  have hex (h j:ℕ) (hh:h≤ s.a) (hj:j≤ s.a-h) :
      exponent h (s.b+j) (s.c+(s.a-h-j))=exponent r.a r.b r.c ↔
        P∧h=r.a∧j=r.b-s.b:= by
    rw [exponent_eq]
    dsimp [P]
    omega
  rw [expand]
  simp_rw [coeff_sum,coeff_monomial]
  by_cases hp:P
  · obtain ⟨hb,hc,ha⟩:=hp
    have hh:r.a≤ s.a := by omega
    have hj:r.b-s.b≤ s.a-r.a := by omega
    rw [Finset.sum_eq_single_of_mem r.a (Finset.mem_range.mpr (by omega))]
    · rw [Finset.sum_eq_single_of_mem (r.b-s.b) (Finset.mem_range.mpr (by omega))]
      · rw [oY  ((hex _ _ hh hj).2 ⟨⟨hb,hc,ha⟩,rfl,rfl⟩),alu,
          oY  ⟨hb,hc,ha⟩,show s.a-r.a-(r.b-s.b)=r.c-s.c by omega]
      · intro j hj' hne
        exact nX  fun he=>hne ((hex _ _ hh (by simpa using hj')).1 he).2.2
    · intro h hh' hne
      exact oq fun j hj' => nX fun he =>
        hne ((hex _ _ (by simpa using hh') (by simpa using hj')).1 he).2.1
  · rw [alu,nX hp]
    exact oq fun h hh=>oq fun j hj=>nX fun he =>
      hp ((hex _ _ (by simpa using hh) (by simpa using hj)).1 he).1
end
end q1EkR5c
end

end Merged_DdZ8H1fka

-- merged module DdA3
section Merged_DdA3
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
open _root_ renaming Algebra→t6,Algebra.IsAlgebraic→G1,Algebra.IsIntegral→XB,Algebra.algebraMap→cy,Algebra.algebraMapSubmonoid→Xp,Algebra.trdeg→pL,CharP.cast_eq_zero_iff→Ok,CommRing→ ox,CommSemiring→vZ,DFunLike.congr_fun→G4,DecidableEq→Nq,Disjoint→Ea,Field→sH,Fin.addCases_left→PD,Fin.addCases_right→JQ,Fin.castLE→Nj,Fin.ext→yU,Fin.last→qx,Fin.sum_univ_three→LO,Finset→ oz,Finset.card_image_of_injective→Yo,Finset.exists_mem_eq_sup→Wl,Finset.mem_coe→qy,Finset.mem_filter→zm,Finset.mem_product→FV,Finset.mem_univ→zS,Finset.mul_sum→Dz,Finset.sum_add_distrib→wR,Finset.sum_comm→N0,Finset.sum_congr→t4,Finset.sum_eq_single→Qw,Finset.sum_eq_zero→Pf,Finset.sum_erase_add→zvm,Finset.sum_le_sum→yo,Finset.sum_le_sum_of_subset_of_nonneg→Z0,Finset.sum_mul→Qx,Finset.sum_nonneg→ZK,Finset.sup_le→yL,Finsupp.add_apply→NI,Finsupp.degree_eq_sum→Up,Finsupp.single_eq_same→Mw,Finsupp.sumFinsuppAddEquivProdFinsupp→Kv,Finsupp.weight→Du,Finsupp.weight_apply→LQ,Finsupp.weight_eq_sum→ IU,Fintype.card_fin→PA
open _root_ renaming Function.Injective→qm,Function.Surjective→zpX,Function.comp_apply→SU,Ideal→lI,Ideal.Quotient.commRing→ IT,Ideal.Quotient.eq_zero_iff_mem→SL,Ideal.Quotient.factor→Ww,Ideal.Quotient.mk→n5,Ideal.Quotient.mk_algebraMap→Wm,Ideal.Quotient.mk_surjective→uW,Ideal.Quotient.mkₐ→Sd,Ideal.Quotient.mkₐ_eq_mk→Vs,Ideal.annihilator_quotient→Df,Ideal.comap_map_mk→Kl,Ideal.height_add_one_le_of_lt_of_isPrime→Nr,Ideal.isPrime_map_quotientMk_of_isPrime→ztf,Ideal.map_span→yQ,Ideal.mem_map_of_mem→Et,Ideal.mem_span_singleton→G9,Ideal.mem_span_singleton_self→xL,Ideal.mem_span_singleton_sup→Zt,Ideal.mem_sup_left→Vq,Ideal.mem_sup_right→C9,Ideal.mk_ker→Qy,Ideal.mul_mem_left→KA,Ideal.pow_mem_pow→SM,Ideal.quotientMap→JK,Ideal.quotientMap_injective→zmq,Ideal.quotientMapₐ→zwL,Ideal.quotient_map_mkₐ→Zi,Ideal.span→c9,Ideal.span_insert→Zg,Ideal.subset_span→t9,IntermediateField.adjoin→G7,Irreducible→JW,IsAlgebraic→Hw,IsDomain→vH,IsFractionRing.injective→ze,IsLocalRing.ResidueField→Zh,IsLocalRing.maximalIdeal→RP,IsLocalRing.residue→Ze,IsLocalization→MS,IsLocalization.AtPrime.map_eq_maximalIdeal→VH,IsLocalization.algebraMap_mem_map_algebraMap_iff→XJ,IsLocalization.injective→Ml,IsLocalization.isAlgebraic→Sv,IsLocalization.isPrime_of_isPrime_disjoint→QL
open _root_ renaming IsLocalization.lift→zvq,IsLocalization.lift_eq→XG,IsLocalization.map_units→ II,IsLocalization.minimalPrimes_map→VC,IsLocalization.mk'_mem_map_algebraMap_iff→VS,IsLocalization.mul_mk'_eq_mk'_of_mul→WY,IsLocalization.surj→Zf,IsLocalization.under_map_of_isPrime_disjoint→G6,IsSMulRegular→vi,IsScalarTower.algebraMap_apply→zi,LinearMap.ker→EK,LinearMap.mem_ker→Y4,Localization.AtPrime→p9,LocalizedModule.map→UP,LocalizedModule.map_injective→ZJ,LocalizedModule.map_surjective→S2,LocalizedModule.mkLinearMap→Yi,Module.Finite→v8,Module.annihilator→FU,Module.coe_length→Ts,Module.finrank→R9,Module.length_eq_of_surjective→TZ,MulEquiv.irreducible_iff→UY,MvPolynomial→nX,MvPolynomial.C→mD,MvPolynomial.C_dvd_iff_dvd_coeff→Gi,MvPolynomial.C_injective→X8,MvPolynomial.C_mul→S1,MvPolynomial.IsWeightedHomogeneous→Ar,MvPolynomial.X→lz,MvPolynomial.aeval→pz,MvPolynomial.algebraMap_def→zu8,MvPolynomial.algebraMap_eq→zk,MvPolynomial.coeff_C_mul→ In,MvPolynomial.coeff_map→F9,MvPolynomial.coeff_monomial→ Iw,MvPolynomial.coeff_mul→GF,MvPolynomial.coeff_pderiv→Ye,MvPolynomial.coeff_sum→RC,MvPolynomial.coeff_weightedHomogeneousComponent→Vl,MvPolynomial.degreeOf_X_pow_of_ne→PM,MvPolynomial.degreeOf_add_le→G2,MvPolynomial.degreeOf_eq_sup→Gk,MvPolynomial.degreeOf_mul_le→GB,MvPolynomial.degreeOf_rename_of_injective→Xo
open _root_ renaming MvPolynomial.eval→Pc,MvPolynomial.eval₂Hom→vl,MvPolynomial.eval₂Hom_C→z7,MvPolynomial.eval₂Hom_X'→y5,MvPolynomial.ext→LP,MvPolynomial.finSuccEquiv→Fa,MvPolynomial.finSuccEquiv_apply→zyf,MvPolynomial.induction_on→JM,MvPolynomial.induction_on'→VO,MvPolynomial.le_degreeOf_of_mem_support→NZ,MvPolynomial.le_weightedTotalDegree→zh,MvPolynomial.map→p7,MvPolynomial.map_C→C5,MvPolynomial.map_rename→zoD,MvPolynomial.mem_support_iff→Dv,MvPolynomial.monomial→xu,MvPolynomial.pderiv→ oD,MvPolynomial.pderiv_mul→LR,MvPolynomial.rename→ oy,MvPolynomial.renameEquiv→Mj,MvPolynomial.rename_C→zt1,MvPolynomial.ringHom_ext→pU,MvPolynomial.trdeg_of_isDomain→Xx,MvPolynomial.weightedHomogeneousComponent→yJ,MvPolynomial.weightedHomogeneousSubmodule→Kc,MvPolynomial.weightedTotalDegree→Gj,Nat.add_zero→OJ,Nat.cast_add→zg,Nat.cast_succ→G0,Nat.eq_zero_of_le_zero→uz,Nat.le_of_dvd→NY,Nat.lt_succ_of_le→Kz,Nat.lt_succ_of_lt→Lf,Nat.lt_succ_self→NX,Nat.mul_add→Dw,Nat.mul_le_mul_left→KH,Nat.pos_of_ne_zero→WD,Nat.sub_add_cancel→HZ,Nat.zero_add→Pj,Nontrivial→xI,Or.inl→v9,Polynomial→lJ,Polynomial.Bivariate.swap→zd,Polynomial.C→lV,Polynomial.X→nq,Polynomial.coe_eval₂RingHom→SW,Polynomial.coe_mapRingHom→xW,Polynomial.coeff_C_mul→Av
open _root_ renaming Polynomial.coeff_C_mul_X→TH,Polynomial.coeff_X_mul→Xu,Polynomial.coeff_add→Kp,Polynomial.coeff_derivative→MK,Polynomial.coeff_map→vj,Polynomial.coeff_monomial→Np,Polynomial.coeff_mul_X→zwB,Polynomial.coeff_sub→zsl,Polynomial.coeff_zero→wA,Polynomial.constantCoeff→Cy,Polynomial.evalRingHom→vh,Polynomial.eval₂RingHom→zqf,Polynomial.eval₂_C→UZ,Polynomial.finsetSum_coeff→Gr,Polynomial.hasseDeriv→qM,Polynomial.hasseDeriv_map→G8,Polynomial.hom_eval₂→Bf,Polynomial.induction_on'→FK,Polynomial.mapEquiv→MO,Polynomial.mapRingHom→t7,Polynomial.map_C→RJ,Polynomial.map_eq_zero_iff→X4,Polynomial.map_map→Rm,Polynomial.ringHom_ext→EP,Polynomial.smul_eq_C_mul→WX,Polynomial.sum→P7,Polynomial.sylvester→Pk,Polynomial.taylor→u8,Polynomial.taylorEquiv→G3,PrimeSpectrum→ oj,RingHom.comp_apply→pC,RingHom.congr_fun→ oZ,RingHom.ext→SD,RingHom.id→ Il,RingHom.ker→GY,RingHom.ker_eq_comap_bot→WK,RingHom.mem_ker→xm,Set.image_insert_eq→Kh,Set.image_singleton→zf,Set.insert_subset_iff→J4,Set.singleton_subset_iff→NW,Submodule.mem_bot→Vz,Submodule.mem_colon_singleton→ztS,Subtype.ext→wY,Sum.inl→zR,Sum.inr→C4
open _root_ renaming add_comm→vw,add_le_add→Gn,add_zero→u5,charP_of_injective_ringHom→z9,congrArg→ ov,faithfulSMul_iff_algebraMap_injective→Xg,finSuccEquivLast→x7,finSuccEquivLast_last→Eg,inferInstance→Oc,injective_iff_map_eq_zero→Mz,ite_eq_left→wB,ite_eq_right→vk,le_antisymm→Ob,le_min_iff→Pr,le_rfl→sI,le_sup_left→yl,le_sup_right→G5,left_ne_zero_of_mul→Te,map_add→ oK,map_dvd_iff→FR,map_mul→nI,map_natCast→Mk,map_ofNat→GR,map_pow→p6,map_sub→qG,map_sum→vG,map_zero→qz,mul_assoc→sS,mul_comm→t3,mul_le_mul_of_nonneg_left→WW,mul_left_cancel₀→SC,mul_left_comm→Pv,mul_ne_zero→Fz,mul_nonneg→Ee,nonZeroDivisors→u9,not_le_of_gt→Aa,one_mul→Au,pow_succ→yB,smul_eq_mul→zc,sup_le→uJ
open _root_ renaming trdeg_add_eq→Ef,trdeg_eq_zero→KI,zero_add→zE
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
namespace aez
noncomputable section
open MvPolynomial wT
variable {F:Type*} [sH F]
end
end aez
end
section
set_option backward.isDefEq.respectTransparency false
namespace aez
noncomputable section
open DdK1 BN wT MvPolynomial
end
end aez
end
section
set_option backward.isDefEq.respectTransparency false
namespace cxH
noncomputable section
open DdK1 BN aez wT MvPolynomial
end
end cxH
end
section
namespace cxI
noncomputable section
open DdK1 BN aez MvPolynomial
end
end cxI
end
section
namespace aKv
noncomputable section
open scoped BigOperators
end
end aKv
end
section
namespace bzQ
noncomputable section
open MvPolynomial
end
end bzQ
end
section
namespace aRX
noncomputable section
open aKv
open scoped Classical
end
end aRX
end
section
namespace bzQ
noncomputable section
open aKv
end
end bzQ
end
section
namespace aRX
noncomputable section
open aKv
open scoped BigOperators
end
end aRX
end
section
namespace aBb
end aBb
end
section
set_option backward.isDefEq.respectTransparency false
namespace czq
noncomputable section
open cu
open scoped Polynomial
end
end czq
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace bzX
noncomputable section
open cu
end
end bzX
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace bzX
noncomputable section
open cu
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
end
end bzX
end
section
namespace Sy
open aR
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
noncomputable section
end
end Sy
end
section
namespace cxR
noncomputable section
open aR Polynomial
open scoped Polynomial BigOperators
end
end cxR
end
section
namespace cxO
noncomputable section
open aR Finset MvPolynomial
open scoped BigOperators
end
end cxO
end
section
namespace bjA
noncomputable section
open aR MvPolynomial
end
end bjA
end
section
set_option maxSynthPendingDepth 8
namespace bjF
noncomputable section
open cu Polynomial
end
end bjF
end
section
set_option maxSynthPendingDepth 8
namespace bjF
noncomputable section
open DdK1 cu Polynomial
end
end bjF
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
namespace cxU
noncomputable section
open zP MvPolynomial Algebra
open scoped nonZeroDivisors
variable {A:Fin 4→ oz uh}
end
end cxU
end
section
namespace aeA
noncomputable section
open aR oR MvPolynomial
open scoped Polynomial BigOperators
def view {r :ℕ} : af (r+1) ≃ₐ[(Polynomial ao)] lJ (af r) :=
 (Mj (Polynomial ao) x7).trans (optionEquivLeft (Polynomial ao) (Fin r))
theorem biB {r :ℕ} (w:Fin (r+1)→ℕ)
    (f :af (r+1)) (k :ℕ)
    (hk :k≤(view f).natDegree) :
    ((view f).coeff k).weightedTotalDegree (fun i=>w i.castSucc) +
      w (qx r)*k≤f.weightedTotalDegree w:= by
  classical
  let w' : Option (Fin r)→ℕ:= fun i=>i.elim (w (qx r)) (fun j=>w j.castSucc)
  have hw : ∀ i:Fin (r+1),w' (x7 i)=w i:= by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [w',Eg]
  have hrename : (oy x7 f).weightedTotalDegree w' =
      f.weightedTotalDegree w:= by
    rw [Gj,Gj,support_rename_of_injective
      finSuccEquivLast.injective,Finset.sup_image]
    congr 1
    funext u
    simp only [SU,LQ,zc]
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; rw [Nat.add_mul])]
    simp only [hw]
  have hterm (k :ℕ) (m:Fin r →₀ ℕ) (hm:m∈((view f).coeff k).support) :
      m.weight (fun i=>w i.castSucc)+w (qx r)*k≤f.weightedTotalDegree w:= by
    have hs :=(mem_support_coeff_optionEquivLeft _).mp hm
    have hle :=zh w' hs
    change _≤(oy x7 f).weightedTotalDegree w' at hle
    rw [hrename,Finsupp.weight_optionElim] at hle
    simpa only [w',Nat.add_comm,Nat.mul_comm] using hle
  have hcoeff (j:ℕ) (hj: (view f).coeff j≠0) :
      ((view f).coeff j).weightedTotalDegree (fun i=>w i.castSucc) +
        w (qx r)*j≤f.weightedTotalDegree w:= by
    obtain ⟨m,hm,hmax⟩:=Wl
      _ (support_nonempty.mpr hj) (fun m=>m.weight (fun i:Fin r=>w i.castSucc))
    rw [Gj,hmax]
    exact hterm j m hm
  by_cases hzero : (view f).coeff k=0
  · rw [hzero,weightedTotalDegree_zero,bot_eq_zero,zE]
    by_cases hf :view f=0
    · simp_all
    have h:=hcoeff _ (Polynomial.leadingCoeff_ne_zero.mpr hf)
    exact (KH _ hk).trans ((Nat.le_add_left _ _).trans h)
  · exact hcoeff k hzero
def elimination {r :ℕ} (f :af (r+1)) :af r :=
 let F:=view f
 let c:=F.natDegree
 if c=0 then F.coeff 0 else F.resultant F.derivative c (c - 1)
end
end aeA
end
section
namespace aeA
noncomputable section
open aR MvPolynomial
open scoped Polynomial BigOperators
private theorem fXo {r :ℕ} (w:Fin r→ℕ) (a :ℕ)
    (P Q:lJ (af r)) (m n B D:ℕ)
    (hP : ∀ i≤ m,(P.coeff i).weightedTotalDegree w+a*i≤B)
    (hQ : ∀ i≤n,(Q.coeff i).weightedTotalDegree w+a*i≤D) :
    (P.resultant Q m n).weightedTotalDegree w+a*(m*n)≤n*B+m*D:= by
  classical
  let M:=Pk P Q m n
  let W:Fin (m+n)→ℕ :=
    Fin.addCases (fun j:Fin m=>D + a*j.val) (fun j:Fin n=>B+a*j.val)
  have hentry (σ:Equiv.Perm (Fin (m+n))) (i:Fin (m+n))
      (hne :M (σ i) i≠0) :
      (M (σ i) i).weightedTotalDegree w+a*(σ i).val≤W i:= by
    cases i using Fin.addCases with
    | left j =>
      simp only [M,Pk,Matrix.of_apply,PD] at hne ⊢
      split_ifs at hne ⊢ with h
      · have hj:j.val≤(σ (j.castAdd n)).val :=h.1
        have hh:=hQ ((σ (j.castAdd n)).val - j.val) (by have :=h.2; omega)
        simp only [W,PD]
        have hid :a*((σ (j.castAdd n)).val - j.val)+a*j.val =
            a*(σ (j.castAdd n)).val := by rw [← Dw ,HZ hj]
        omega
      · exact absurd rfl hne
    | right j =>
      simp only [M,Pk,Matrix.of_apply,JQ] at hne ⊢
      split_ifs at hne ⊢ with h
      · have hj:j.val≤(σ (j.natAdd m)).val :=h.1
        have hh:=hP ((σ (j.natAdd m)).val - j.val) (by have :=h.2; omega)
        simp only [W,JQ]
        have hid :a*((σ (j.natAdd m)).val - j.val)+a*j.val =
            a*(σ (j.natAdd m)).val := by rw [← Dw ,HZ hj]
        omega
      · exact absurd rfl hne
  let S:=(∑ j:Fin m,a*j.val) + ∑ j:Fin n,a*j.val
  have hW : ∑ i,W i=m*D + n*B+S:= by
    simp only [W,S,Fin.sum_univ_add,PD,JQ,
      wR,Finset.sum_const,Finset.card_univ,PA,zc]
    ring
  have hsum : ∑ i:Fin (m+n),a*i.val=a*(m*n)+S:= by
    simp only [S,Fin.sum_univ_add,Fin.val_castAdd,Fin.val_natAdd,Dw ,
      wR,Finset.sum_const,Finset.card_univ,PA,zc]
    ring
  have hbase :a*(m*n)≤n*B:= by
    rw [show a*(m*n)=n*(a*m) by ring]
    exact KH n ((Nat.le_add_left _ _).trans (hP m sI))
  have hterm (σ:Equiv.Perm (Fin (m+n))) :
      (∏ i,M (σ i) i).weightedTotalDegree w≤n*B+m*D - a*(m*n) := by
    by_cases hz : ∃ i,M (σ i) i=0
    · obtain ⟨i,hi⟩:=hz
      have hp: (∏ j,M (σ j) j)=0:=Finset.prod_eq_zero (zS i) hi
      rw [hp,weightedTotalDegree_zero]
      exact Nat.zero_le _
    · simp only [not_exists] at hz
      rw [weightedTotalDegree_prod _ _ _ (fun i _=>hz i)]
      have h:=yo (s :=Finset.univ) (fun i _=>hentry σ i (hz i))
      rw [wR,Equiv.sum_comp σ (fun i=>a*i.val),hW,hsum] at h
      omega
  have hdet:M.det.weightedTotalDegree w≤n*B+m*D - a*(m*n) := by
    rw [Matrix.det_apply]
    refine AddMonoidAlgebra.supDegree_sum_le.trans (yL fun σ _ => ?_)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs,one_smul]
      exact hterm σ
    · have hsign:Equiv.Perm.sign σ•(∏ i,M (σ i) i) = -(∏ i,M (σ i) i) := by
        simp [hs]
      rw [hsign,AddMonoidAlgebra.supDegree_neg]
      exact hterm σ
  change M.det.weightedTotalDegree w+a*(m*n)≤_
  omega
private theorem dMl {r :ℕ} (w:Fin r→ℕ) (P:lJ (af r))
  (i:ℕ) :
  (P.derivative.coeff i).weightedTotalDegree w≤(P.coeff (i+1)).weightedTotalDegree w:= by
 rw [MK,← G0 ,← Mk (mD:(Polynomial ao) →+* af r)]
 exact (weightedTotalDegree_mul_le _ _ _).trans (by rw [weightedTotalDegree_C,OJ])
theorem cLz {r :ℕ} (w:Fin (r+1)→ℕ)
   (f :af (r+1)) (hc:0<(view f).natDegree) :
   let c:=(view f).natDegree
   (elimination f).weightedTotalDegree (fun i=>w i.castSucc) +
     w (qx r)*c^2≤(2*c - 1)*f.weightedTotalDegree w:= by
 let A:=view f
 let a :=w (qx r)
 let v :Fin r→ℕ:= fun i=>w i.castSucc
 let B:=f.weightedTotalDegree w
 change 0<A.natDegree at hc
 obtain ⟨k,hk⟩ : ∃ k,A.natDegree=k+1 :=
   ⟨A.natDegree - 1,by omega⟩
 have hA : ∀ i≤k+1,(A.coeff i).weightedTotalDegree v+a*i≤B :=
   fun i hi=>biB w f i (by rwa [hk])
 have hab:a≤B:= by
   have htop:=hA (k+1) sI
   rw [Dw ,Nat.mul_one] at htop
   omega
 obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hab
 have hD : ∀ i≤k,(A.derivative.coeff i).weightedTotalDegree v+a*i≤d:= by
   intro i hi
   have h:=hA (i+1) (by omega)
   rw [Dw ,Nat.mul_one,hd] at h
   have h' := dMl v A i
   omega
 have h:=fXo v a A A.derivative (k+1) k B d hA hD
 have hEq:elimination f=A.resultant A.derivative (k+1) k := by
   change (if A.natDegree=0 then A.coeff 0
     else A.resultant A.derivative A.natDegree (A.natDegree - 1))= _
   simp [hk]
 have hR: (2*(k+1) - 1)*B=k*B+(k+1)*d+(k+1)*a := by
   rw [show 2*(k+1) - 1=2*k+1 by omega,hd]
   ring
 have hL:a*(k+1)^2=a*((k+1)*k)+(k+1)*a := by ring
 change (elimination f).weightedTotalDegree v+a*A.natDegree^2≤(2*A.natDegree - 1)*B
 rw [hk,hEq,hL,hR]
 omega
theorem cLA {r :ℕ} (w:Fin (r+1)→ℕ)
  (f :af (r+1)) (hc: (view f).natDegree=0) :
  (elimination f).weightedTotalDegree (fun i=>w i.castSucc)≤f.weightedTotalDegree w:= by
 simpa [elimination,hc] using biB w f 0 (Nat.zero_le _)
end
end aeA
end
section
namespace aeA
noncomputable section
open scoped BigOperators
end
end aeA
end
section
namespace dm8
noncomputable section
open aR oR we aA1
open MvPolynomial
open scoped Polynomial
end
end dm8
end
section
namespace dm6
noncomputable section
open DdK1 aR
open scoped Polynomial BigOperators
end
end dm6
end
section
namespace dnb
noncomputable section
open aR oR we yz aA2 MvPolynomial
end
end dnb
end
section
namespace cyA
open aR Polynomial
open scoped Polynomial WithZero
end cyA
end
section
set_option backward.isDefEq.respectTransparency false
namespace bju
noncomputable section
open MvPolynomial
variable {F:Type*} [sH F]
end
end bju
end
section
namespace baD
open Polynomial
end baD
end

end Merged_DdA3

end Merged_DdA3
