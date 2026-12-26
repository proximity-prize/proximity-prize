/- Private Binary 64.70 development; Apache-2.0. Generic lemmas adapted from Proximity Prize Contributors (public #913 commit 4456876687b36f168dbb89ba3944d5de01f152f1), earlier #910 sources, and private 64.69 work. Preserves upstream attribution. -/
import ProximityPrize.SubmissionBinaryLower.TotalDegreeColumns6407
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadModel6470
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerD2 B6401KerDOrders
open B6401PointSurplus (twOrdGE_evalZLocal_sum evalZContact_sum_kerD)
open B6402PrimarySystem B6402QuotientSpace B6402SeedCoordinates B6402MixedDegree
open B6402DimensionBudget B6402WitnessRootLoad P64Caps.Weighted BCHKSSubstitutionVanish
open B6407HybridP64 (A linePow BadOn6407)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure Model (u₀ u₁:I→K) where
 WF:ℕ
 fc:KerDIdx wY WF 2→K[X]
 F:ContactPoly (Polynomial K)
 eq:F=∑ e,cC (fc e)*kerDBasisPoly e.1
 weight:wdeg wY F=WF
 slope:F.natDegree=2
 invariant:contactDeriv F=0
 irreducible:Irreducible F
 lifted:Irreducible (liftCRat F)
 k:I→ℕ
 ord: ∀ i,twOrdGE (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) fc) (k i)
 exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) fc) a b≠0
 lower:2*(wY-1)≤ WF
end ProximityPrize.SubmissionBinaryLower.BinaryQuadModel6470
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadMultipliers6470
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerD2 B6401KerDOrders
open B6401PointSurplus (twOrdGE_evalZLocal_sum evalZContact_sum_kerD)
open B6402PrimarySystem B6402QuotientSpace B6402SeedCoordinates B6402MixedDegree
open B6402DimensionBudget B6402WitnessRootLoad P64Caps.Weighted BCHKSSubstitutionVanish
open B6407HybridP64 (linePow BadOn6407)
open BinaryQuadModel6470 (Model)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
def mult (m d knee k:ℕ):ℕ:=
 if knee<2 then m else m-d+(knee-min k knee)*d
theorem mult_le (m d knee k:ℕ) (hd:d≤m):
  mult m d knee k≤m+(knee-1)*d:=by
 unfold mult
 split_ifs with h
 ·exact Nat.le_add_right _ _
 ·have he:knee*d=(knee-1)*d+d:=by
   calc
    knee*d=(knee-1+1)*d:=by rw[show knee-1+1=knee by omega]
    _=(knee-1)*d+d:=by rw[Nat.add_mul,one_mul]
  have hm:=Nat.mul_le_mul_right d (Nat.sub_le knee (min k knee))
  omega
theorem mult_load (m d knee k:ℕ) (hd:d≤m):
  2*m+(2*knee-3)*d≤2*mult m d knee k+d*(2*k-1):=by
 unfold mult
 split_ifs with h
 ·rw[show 2*knee-3=0 by omega,zero_mul,add_zero]
  exact Nat.le_add_right _ _
 ·by_cases hk:k≤knee
  ·rw[Nat.min_eq_left hk]
   by_cases hz:k=0
   ·subst k
    simp only[Nat.sub_zero,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (show 3≤2*knee by omega),Nat.cast_sub hd]
    nlinarith [Nat.cast_nonneg (α:=ℤ) d]
   ·apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub hk,Nat.cast_sub hd,Nat.cast_sub (show 1≤2*k by omega),
     Nat.cast_sub (show 3≤2*knee by omega)]
    ring_nf
    exact le_rfl
  ·rw[Nat.min_eq_right (by omega),Nat.sub_self,zero_mul,add_zero]
   have he:(2*knee-3)*d+2*d=(2*knee-1)*d:=by
    rw[← Nat.add_mul,show 2*knee-3+2=2*knee-1 by omega]
   have hm:=Nat.mul_le_mul_right d (show 2*knee-1≤2*k-1 by omega)
   rw[Nat.mul_comm d (2*k-1)]
   omega

end ProximityPrize.SubmissionBinaryLower.BinaryQuadMultipliers6470
