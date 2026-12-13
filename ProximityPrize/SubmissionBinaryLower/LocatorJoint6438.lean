import ProximityPrize.SubmissionBinaryLower.LocatorConstant6438
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSFinite6407

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

section GlobalBridge

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK

open LocatorData6438 B6422Locator B6407ExteriorNative
attribute [local irreducible] Ndom
theorem joint_poly35 (Y₂ J e lo up : K[X]) (γ : K)
    (gn : γ ≠ 0) (en : e ≠ 0) (ys : Y₂.Separable)
    (ld : lo.natDegree=512) (sp : Ndom=lo+up^(2^10))
    (src : Ndom*e^(2^10) = C γ * Y₂ + J^(2^10))
    (deg : Y₂.natDegree = max (512 + 1024*e.natDegree) (1024*(J+up*e).natDegree))
    (sm : Y₂.natDegree < 2048) :
    ∃ Q : K[X], J-Q*Y₂ ≠ 0 ∧ (J-Q*Y₂).natDegree+254 ≤ Y₂.natDegree := by
  have lin : IsLinearized Ndom := Eq.mp (congrArg IsLinearized subDomPoly_21)
    (subDomPoly_linearized_and_coeff1 21 le_rfl).1
  have yd : (C γ * Y₂).natDegree = Y₂.natDegree := by
    rw [natDegree_mul (C_ne_zero.mpr gn) ys.ne_zero,natDegree_C,zero_add]
  suffices ∃ Q : K[X], J-Q*(C γ*Y₂) ≠ 0 ∧ (J-Q*(C γ*Y₂)).natDegree+254 ≤ Y₂.natDegree by
    obtain ⟨Q,hn,hd⟩ := this
    exact ⟨Q*C γ,by rw [mul_assoc];exact hn,by rw [mul_assoc];exact hd⟩
  by_cases dz : e.natDegree=0
  · obtain ⟨b,hb⟩ := natDegree_eq_zero.mp dz
    have bn : b ≠ 0 := fun h => en (by rw [← hb,h,map_zero])
    rw [← hb,← map_pow C] at src
    have zd : (C γ * Y₂).natDegree = 512 ∨ (C γ * Y₂).natDegree = 1024 := by omega
    exact yd ▸ constant35 Ndom _ J _ (pow_ne_zero _ bn) lin locator_degree coeff_bridge zd src
  have de : e.natDegree=1 := by omega
  have df : (J+up*e).natDegree ≤ 1 := by omega
  have cop : ¬ e ∣ J := by
    intro h
    have d : e^(2^10) ∣ C γ*Y₂ := by
      rw [show C γ*Y₂=Ndom*e^(2^10)-J^(2^10) by rw [src,add_sub_cancel_right]]
      exact dvd_sub (dvd_mul_left _ _) (pow_dvd_pow_of_dvd h _)
    have dY : e^(2^10) ∣ Y₂ := by
      have t := dvd_mul_of_dvd_right d (C γ⁻¹)
      rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ gn,map_one,one_mul] at t
    have d2 : e*e ∣ Y₂ := by
      rw [← sq]
      exact (pow_dvd_pow e (by decide : 2 ≤ 2^10)).trans dY
    have unit : IsUnit e := ys.squarefree e d2
    have := natDegree_eq_zero_of_isUnit unit
    omega
  obtain ⟨sl,su,du⟩ := split35 Ndom lo up lin locator_degree ld sp
  have jf : J=J+up*e+up*e := by
    linear_combination -(up*e)*CharTwo.two_eq_zero (R := K[X])
  have zf : C γ * Y₂ = lo*e^(2^10)+(J+up*e)^(2^10) := by
    rw [sp] at src
    rw [add_pow_char_pow,mul_pow]
    linear_combination -src - J^(2^10)*CharTwo.two_eq_zero (R := K[X])
  obtain ⟨Q,hn,hd⟩ := linear35 lo up e _ J _ sl su ld du de df cop jf zf
  exact ⟨Q,hn,by omega⟩

theorem joint_sum35 (J Y₂ : K[X]) (j : ℕ) (Jn : J ≠ 0) (Ys : Y₂.Separable)
    (rem : ∃ Q : K[X], J-Q*Y₂ ≠ 0 ∧ (J-Q*Y₂).natDegree+254 ≤ Y₂.natDegree)
    (sites : Finset L) :
    (∑ x ∈ sites, if 0 < ord x (ext (planeMap (J ^ (2^j)))) then
      ord x (ext (planeMap Y₂)) else 0) ≤ (Y₂.natDegree:ℤ)-254 := by
  let f (x : L) : ℤ := if 0 < ord x (ext (planeMap (J ^ (2^j)))) then
      ord x (ext (planeMap Y₂)) else 0
  change (∑ x ∈ sites, f x) ≤ (Y₂.natDegree:ℤ)-254
  have roots (x : L) (hx : f x ≠ 0) :
      (Y₂.map jK).eval x = 0 ∧ (J.map jK).eval x = 0 := by
    unfold f at hx
    rw [extended_polynomial_order,extended_polynomial_order] at hx
    split at hx
    · next pos =>
        have pos' : 0 < ((J ^ (2^j)).map jK).rootMultiplicity x := by omega
        have hr : (((J ^ (2^j)).map jK).eval x) = 0 :=
          (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
            (pow_ne_zero _ Jn))).mp pos'
        rw [Polynomial.map_pow,eval_pow] at hr
        refine ⟨(rootMultiplicity_pos (Ys.map (f:=jK)).ne_zero).mp (by omega),?_⟩
        by_contra ne
        exact (pow_ne_zero _ ne) hr
    · contradiction
  obtain ⟨Q,hn,hd⟩ := rem
  let P := (J-Q*Y₂).map jK
  have pn : P ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr hn
  have bound := (sum_rootMultiplicity_le_natDegree (W := P) sites).trans natDegree_map_le
  have pt (x : L) (_ : x ∈ sites) : f x ≤ (P.rootMultiplicity x : ℤ) := by
    by_cases z : f x = 0
    · rw [z];omega
    obtain ⟨y,jx⟩ := roots x z
    have hp : 0 < P.rootMultiplicity x := (rootMultiplicity_pos pn).mpr (by
      unfold P Polynomial.IsRoot
      rw [Polynomial.map_sub,Polynomial.map_mul,eval_sub,eval_mul,jx,y,mul_zero,sub_zero])
    unfold f
    rw [extended_polynomial_order,extended_polynomial_order]
    have yp := rootMultiplicity_le_one_of_separable (Ys.map (f:=jK)) x
    split <;> omega
  apply (Finset.sum_le_sum pt).trans
  rw [← Nat.cast_sum]
  omega
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
