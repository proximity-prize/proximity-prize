import ProximityPrize.SubmissionBinaryLower.HomogeneousScalar6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearFast6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousScalar

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6402HardFactor
open B6401FactorBound (cLiftZ)
open B6407HybridP64 (A)
open B6407HardScalarResidual (fits)
open B6407ScaledShearPullback B6407HomogeneousShear
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def NumericTicket (w W WF s J t m b n : ℕ) : Prop :=
  n*(rankKerD m s+(b*(J+s-2*m+1)+b*(b-1)))+
    shearCount w (W-WF) (s-1) (J-4) t <
    shearCount w W s J t+n*rankKerD (m-2) (s-1)

theorem budget_of_numeric (a : K[X]) (w W s J t m b n : ℕ) (F : ContactPoly K)
    (hw : 1<w) (h : NumericTicket w W (wdeg w F) s J t m b n) :
    Budget a w W s J t m b n F := by
  unfold Budget
  rw [shearCount_card _ _ _ _ _ hw,shearCount_card _ _ _ _ _ hw]
  exact h

abbrev WideTicket (t : ℕ) : Prop :=
  NumericTicket 1048575 129679164155 5510000 5084 71294 t 38176 13418 2097152

theorem wide_list {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (wf : f.WF=5510000) (two : ∀ i,f.k i=2)
    (site : ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0)
    (numeric : WideTicket (denominator ((F₀.coeff 1).coeff 4)).natDegree)
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (pa : ∀ P∈S,A≤(fits u P).card) (root : ∀ P∈S,evalContact F₀ P=0) :
    S.card≤91630 := by
  let a := denominator ((F₀.coeff 1).coeff 4)
  have wF : wdeg wY F₀=5510000 := by rw [←lift_weight,←lift,f.fw,wf]
  have h : NumericTicket wY 129679164155 (wdeg wY F₀) 5084 71294 a.natDegree 38176 13418
      (Fintype.card I) := by
    rw [BinaryLargeGap.index_card,wF]
    exact numeric
  have load : 129679164155<2*((38176-13418)*A+13418*Fintype.card I) := by
    rw [BinaryLargeGap.index_card]
    decide +kernel
  have hz := list_of_ticket F₀ f lift two site 38176 5084 13418 71294 129679164155
    (by decide) (by decide) (by decide)
    (budget_of_numeric a wY _ _ _ _ _ _ _ F₀ (by decide) h) load S pd pa root
  exact hz

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousScalar
