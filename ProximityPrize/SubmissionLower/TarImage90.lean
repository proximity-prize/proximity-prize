import ProximityPrize.SubmissionLower.TarSep90
import ProximityPrize.SubmissionLower.TarParam90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical

namespace TarDX
open K1_14 (L FX atX seedEmbedding liftPoly)
open K1_14_2_4 K1_14_2_4_2
open P1 (K I node p)
open MvPolynomial
variable {n g H : ℕ} {U:Finset K} {s:K→Polynomial K}

open K1_14_6_1 (derivativeAt Dx Dx_mul)
def den (f:SourceRing n) (d:ℕ) := separant f ^ (2*d+1)
def jetRow (f:SourceRing n) (d:ℕ) : ℕ→SourceRing n
  | 0 => den f d * ordinate
  | i+1 => separant f ^ (2*d+1-(2*i+1))*cleared f i
def imageNum (f:SourceRing n) (d:ℕ) (u:FX) :=
  ∑ i∈range (d+1), MvPolynomial.C ((i.factorial:FX)⁻¹*(-u)^i)*jetRow f d i
variable {W:Type*} [Field W] {D:Derivation ℕ W W}
  {ι:FX→+*W} {φ:SourceRing n →+*W}
theorem image_eq (h:Evaluates D ι φ) {f:SourceRing n} (hf:φ f=0) (d:ℕ) (u:FX) :
    φ (den f d) * (flow D (ι u) (φ ordinate) d).eval 0 = φ (imageNum f d u):=by
  rw [flow,imageNum,map_sum,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have eh : φ (jetRow f d i) = φ (den f d)*(D:W→W)^[i] (φ ordinate):=by
    cases i with
    | zero =>rw [jetRow,map_mul,Function.iterate_zero_apply]
    | succ i =>
      have de : 2*d+1-(2*i+1)+(2*i+1)=2*d+1:=by have:=mem_range.mp hi;omega
      rw [jetRow,map_mul,h.jet hf,den,map_pow,map_pow,←mul_assoc,←pow_add,de]
  rw [map_mul φ,h.coeff,eh,map_mul ι,map_inv₀,map_pow ι,map_neg,map_natCast,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_C]
  ring

attribute [local instance 5000] Semiring.toNatAlgebra
def dxK : Derivation ℕ FX FX :=
  Derivation.mk' Dx.toNatLinearMap (by
    intro a b
    change Dx (a*b)= a*Dx b+b*Dx a
    rw [Dx_mul,mul_comm b])
theorem mark_test (v:Fin n→ L) (S:Polynomial K) :
    Evaluates dxK (RingHom.id _) (markEval v S) where
  dx _:=rfl
  coeff a:=MvPolynomial.eval_C a
  zero i:=by
    rw [markEval,MvPolynomial.eval_X]
    have cc:CharP FX K1.p:=charP_of_injective_ringHom seedEmbedding.injective K1.p
    obtain ⟨b,hb⟩:=IsAlgClosed.exists_pow_nat_eq (v i) (n:=K1.p) (by decide)
    change dxK (algebraMap L FX (v i))=0
    rw [←hb,map_pow,dxK.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero FX K1.p,zero_mul]

theorem dxIter (S:Polynomial K) (j:ℕ) :
    (dxK:FX→FX)^[j] (atX S)=derivativeAt S j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [Function.iterate_succ_apply',ih]
    unfold derivativeAt
    rw [Function.iterate_succ_apply']
    exact K1_14_6_1.Dx_atX _

theorem flow_mark (S:Polynomial K) (z:K) (d:ℕ) (sm:d<K1.p) (sd:S.natDegree≤d) :
    (flow dxK (center-seedEmbedding z) (atX S) d).eval 0 = seedEmbedding (S.eval z) := by
  let : CharP FX K1.p := charP_of_injective_ringHom seedEmbedding.injective K1.p
  let T:=Polynomial.taylor center (S.map seedEmbedding)
  have st : T.natDegree < d+1:= by
    unfold T
    rw [Polynomial.natDegree_taylor]
    exact Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans sd)
  have e:T.eval (seedEmbedding z-center)=seedEmbedding (S.eval z):=by
    simp [T,Polynomial.taylor_eval]
  rw [←e,Polynomial.eval_eq_sum_range' st,flow,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  have ip: i<K1.p:=lt_of_le_of_lt (by have:=mem_range.mp hi;omega) sm
  have hfactor : derivativeAt S i =
      (i.factorial : FX) * T.coeff i := by
    unfold T
    rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, eval_center]
    have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := K) i) S
    dsimp only [derivativeAt]
    rw [← h, LinearMap.smul_apply]
    simp only [nsmul_eq_mul, atX, liftPoly, Polynomial.map_mul,
      Polynomial.map_natCast, map_mul, map_natCast]
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,dxIter,hfactor,
    inv_mul_cancel_left₀ (factorial_ok ip),zero_sub,neg_sub]
end TarDX


end Band78A1.Chart90
end

