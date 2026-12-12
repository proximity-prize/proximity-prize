import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaZeroLevel6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200

private theorem locator_source_tail6416 {F : Type*} [Field F] [CharP F 2]
    (j : ℕ) (M low high d e source : F[X]) (en : e≠0)
    (small : 0<low.natDegree ∧ low.natDegree<2^j) (split : M=low+high^(2^j))
    (eq : source=M*e^(2^j)+d^(2^j)) :
    low.natDegree+2^j*e.natDegree≤source.natDegree := by
  let A := low*e^(2^j)
  let B := (d+high*e)^(2^j)
  have an : low≠0 := fun z => (Nat.ne_of_gt small.1) (by rw [z,natDegree_zero])
  have da : A.natDegree=low.natDegree+2^j*e.natDegree := by
    unfold A
    rw [natDegree_mul an (pow_ne_zero _ en),natDegree_pow]
  have db : B.natDegree=2^j*(d+high*e).natDegree := natDegree_pow _ _
  have form : source=A+B := by
    rw [eq,split]
    unfold A B
    rw [add_pow_char_pow _ _ 2 j,mul_pow]
    ring
  have diff : A.natDegree≠B.natDegree := by
    intro h
    have e := congrArg (fun n : ℕ => n%(2^j)) h
    rw [da,db,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small.2,Nat.mul_mod_right] at e
    exact (Nat.ne_of_gt small.1) e
  rw [form]
  rcases lt_or_gt_of_ne diff with h|h
  · rw [natDegree_add_eq_right_of_natDegree_lt h]
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt h]
    omega


private theorem locator_coeff_floor6416 {F : Type*} [Field F] [CharP F 2]
    (j : ℕ) (M low high d e src : F[X]) (en : e≠0)
    (small : 0<low.natDegree ∧ low.natDegree<2^(j+2))
    (split : M=low+high^(2^(j+2))) (eq : src=M*e^(2^(j+2))+d^(2^(j+2)))
    (coeff : M.coeff (2^(j+1))≠0) :
    2^(j+1)+2^(j+2)*e.natDegree≤src.natDegree := by
  have half : 2^(j+1)<2^(j+2) := pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) (by omega)
  have nz : ¬(2^(j+2) ∣ 2^(j+1)) := fun h => (not_le_of_gt half) (Nat.le_of_dvd (by positivity) h)
  have gone : (high^(2^(j+2))).coeff (2^(j+1))=0 := by
    rw [←Polynomial.map_iterateFrobenius_expand 2 high (j+2),Polynomial.coeff_map,
      Polynomial.coeff_expand (by positivity),if_neg nz,map_zero]
  have lc : low.coeff (2^(j+1))≠0 := by
    intro zero
    apply coeff
    rw [split,coeff_add,zero,gone,add_zero]
  exact (Nat.add_le_add_right (le_natDegree_of_ne_zero lc) _).trans
    (locator_source_tail6416 (j+2) M low high d e src en small split eq)
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem second_ratio_locator_floor6416 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (a e : K[X]) (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j))
    (coeff : Ndom.coeff (2^(j+1))≠0) :
    2^(j+1)+4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree := by
  let H := (2:ℕ)^j
  let Y₁ := alphaY (C A.eta) B.num B.den
  let source := (C A.gamma)^4*Y₁
  have en : e≠0 := fun z => B.den_ne (by rw [ed,z,zero_pow (by positivity)])
  have Y_ne : Y₁≠0 := (alphaY_separable (c:=C A.eta) B.coprime).ne_zero
  have sd : source.natDegree=Y₁.natDegree := by
    unfold source
    rw [natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
    omega
  have powEq : (2:ℕ)^(j+2)=H*4 := by
    unfold H
    rw [pow_add]
    rfl
  have eq : source=Ndom*e^(2^(j+2))+a^(2^(j+2)) := by
    have loc : Ndom*B.den^4=source+(A.secondG B)^4 := B.locator
    rw [gd,ed,←pow_mul,←pow_mul,←powEq] at loc
    linear_combination -loc-((a^(2^(j+2))))*CharTwo.two_eq_zero (R:=K[X])
  obtain ⟨low,high,lo,hi,lin,split⟩ := native_locator_power_split (j+2) (by omega)
  have bound := locator_coeff_floor6416 j Ndom low high a e source en ⟨lo,hi⟩ split eq coeff
  have pd : B.den.natDegree=2^j*e.natDegree := by rw [ed,natDegree_pow]
  rw [pd]
  calc
    2^(j+1)+4*(2^j*e.natDegree) = 2^(j+1)+2^(j+2)*e.natDegree := by
      have h : (2:ℕ)^(j+2)=2^j*4 := by rw [pow_add]; rfl
      rw [h]; ring
    _ ≤ source.natDegree := bound
    _ = Y₁.natDegree := sd

end NativeAlphaData
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
