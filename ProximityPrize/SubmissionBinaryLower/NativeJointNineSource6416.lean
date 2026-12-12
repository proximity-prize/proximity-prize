import ProximityPrize.SubmissionBinaryLower.R3NineLocatorUnique6416
import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
namespace ProximityPrize.SubmissionBinaryLower.R3Locator6416
open Polynomial B6401Params ProximityPrize.Benchmark
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
attribute [local irreducible] Ndom

theorem nine_common_source_point (a y b : K[X]) (γ : K) (bn : b≠0)
    (bdeg : b.natDegree=0) (ydeg : y.natDegree=1024)
    (loc : Ndom*b^4=(C γ)^4*y+a^2048)
    (i j : I) (yi : y.eval (BinaryIRSProfile.domain i)=0) (yj : y.eval (BinaryIRSProfile.domain j)=0) :
    BinaryIRSProfile.domain i=BinaryIRSProfile.domain j := by
  let src := (C γ)^4*y
  let β := (b.coeff 0)^4
  have form : b^4=C β := by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero bdeg]
    rw [←C_pow]
  have non : β≠0 := pow_ne_zero 4 (fun z => bn (by
    have h := eq_C_of_natDegree_eq_zero bdeg
    rw [z,map_zero] at h
    exact h))
  have deg : src.natDegree<2048 := by
    have h := natDegree_mul_le (p:=(C γ)^4) (q:=y)
    rw [natDegree_pow,natDegree_C,mul_zero,zero_add,ydeg] at h
    exact h.trans_lt (by decide)
  have hn : Ndom=L tab21 := subDomPoly_21.symm.trans id21
  have zero (k : I) (vk : y.eval (BinaryIRSProfile.domain k)=0) : a.eval (BinaryIRSProfile.domain k)=0 := by
    have e := congrArg (Polynomial.eval (BinaryIRSProfile.domain k)) loc
    change (Ndom*b^4).eval _=((C γ)^4*y+a^2048).eval _ at e
    simp only [eval_mul,eval_add,eval_pow,B6407ExteriorNative.locator_root,zero_mul,vk,mul_zero,zero_add] at e
    by_contra nz
    exact pow_ne_zero 2048 nz e.symm
  have eq : (L tab21)*C β=src+a^(2^11) := by
    rw [←hn,←form]
    exact loc
  exact nine_unique_root src a β non eq deg _ _ (hn ▸ B6407ExteriorNative.locator_root i)
    (hn ▸ B6407ExteriorNative.locator_root j) (zero i yi) (zero j yj)
end ProximityPrize.SubmissionBinaryLower.R3Locator6416
