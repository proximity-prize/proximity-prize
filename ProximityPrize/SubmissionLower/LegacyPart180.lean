-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart179
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.FieldTheory.Minpoly.Field
import ArkLib.ToMathlib.RingTheory.MvPolynomial.CoefficientEvaluation
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace dRo.mDE
set_option autoImplicit false
open Polynomial MvPolynomial Finset
open K1 (I K node)
open a6C (L a7X)
open dZW (dZ0 kbG d0b)
open lEO (lEJ)
open lYW (lYV)
open lYX (dLq)
open lYY (l0X l0Y)
open mtD (mtF mtW)
open dZX.dZY (dZ1 hasse2)
open dRo.dTh (bb9 dVZ bdH)
open dRo.mvx (toGeo5 mvP mvR mvT mvz mvy mvH mvI mvG mv3 mv4)
open bd8.dTf
open dRo.mCk
open scoped Polynomial BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
noncomputable section
def mDF:MvPolynomial (Fin 4) L →+* bdH:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L dVZ))
  ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,
   MvPolynomial.C (algebraMap (Polynomial L) dVZ Polynomial.X)]
lemma mDG(R0:MvPolynomial (Fin 4) L):mCj (mDF R0):=by
 induction R0 using MvPolynomial.induction_on with
 | C c=>simpa[mDF] using mC2 (algebraMap L dVZ c)
 | add p q hp hq=>rw[map_add];exact mC4 hp hq
 | mul_X p i hp=>
  rw[map_mul]
  refine mC7 hp ?_
  fin_cases i
  · intro m hm;rw[mDF,MvPolynomial.eval₂Hom_X'] at hm
    change m∈(MvPolynomial.X 0:bdH).support at hm
    rw[MvPolynomial.support_X,Finset.mem_singleton] at hm;subst hm;simp
  · intro m hm;rw[mDF,MvPolynomial.eval₂Hom_X'] at hm
    change m∈(MvPolynomial.X 1:bdH).support at hm
    rw[MvPolynomial.support_X,Finset.mem_singleton] at hm;subst hm;simp
  · intro m hm;rw[mDF,MvPolynomial.eval₂Hom_X'] at hm
    change m∈(MvPolynomial.X 2:bdH).support at hm
    rw[MvPolynomial.support_X,Finset.mem_singleton] at hm;subst hm;simp
  · rw[mDF,MvPolynomial.eval₂Hom_X'];exact mC2 _
def mDH(P:dZ1)(i j:ℕ):MvPolynomial (Fin 4) L:=
 ∑e∈P.support,
  ∑a∈(P.coeff e).support,
   MvPolynomial.monomial
    (Finsupp.single 0 (e 0)+Finsupp.single 1 (e 1)+Finsupp.single 2 (e 2)+Finsupp.single 3 a)
    (((P.coeff e).coeff a).coeff (Finsupp.single (0:Fin 2) i+Finsupp.single 1 j))
end
end dRo.mDE
