import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlane6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaDerivativeCap6407
import Mathlib.Data.Nat.Find
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem second_G_reduced (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :
    IsCoprime (A.secondG B) B.den := by
  obtain ⟨u,v,h⟩ := B.coprime
  let inv := C A.gamma⁻¹
  have unit : inv*C A.gamma=1 := by
    unfold inv
    rw [←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine ⟨u*inv,v-u*inv*A.nu,?_⟩
  unfold secondG alphaG
  calc
    _ = u*(inv*C A.gamma)*B.num+v*B.den := by ring
    _ = _ := by rw [unit,mul_one,h]

/-- The maximal power of the actual second ratio. The degree difference
gives the finite bound on the exponent, and the terminal derivative is
nonzero by maximality. -/
theorem second_exact_level (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (bn : D.gj 1≠0) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774) :
    ∃ j : ℕ, ∃ a e : K[X], j≤19 ∧ a≠0 ∧ e≠0 ∧ IsCoprime a e ∧
      A.secondG B=a^(2^j) ∧ B.den=e^(2^j) ∧ (a*e).derivative≠0 := by
  obtain ⟨gn,gd⟩ := A.second_G_degree B bn width
  let Level (j : ℕ) : Prop := ∃ a e : K[X], A.secondG B=a^(2^j) ∧ B.den=e^(2^j)
  have base : Level 0 := ⟨A.secondG B,B.den,by simp⟩
  have bound (j : ℕ) (h : Level j) : j≤19 := by
    obtain ⟨a,e,h₁,h₂⟩ := h
    have deg := gd
    rw [h₁,h₂,natDegree_pow a (2^j),natDegree_pow e (2^j)] at deg
    have dvd := Nat.dvd_sub (dvd_mul_right (2^j) a.natDegree) (dvd_mul_right (2^j) e.natDegree)
    rw [show (2:ℕ)^j*a.natDegree-(2:ℕ)^j*e.natDegree=524288 by omega] at dvd
    have le : (2:ℕ)^j≤2^19 := Nat.le_of_dvd (by decide : 0<524288) dvd
    by_contra! late
    exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) late)) le
  let j := Nat.findGreatest Level 19
  have jh : j≤19 := Nat.findGreatest_le _
  obtain ⟨a,e,h₁,h₂⟩ : Level j := Nat.findGreatest_spec (by decide : 0≤19) base
  have hp : 0<(2:ℕ)^j := by positivity
  have an : a≠0 := fun z => gn (by rw [h₁,z,zero_pow (Nat.ne_of_gt hp)])
  have en : e≠0 := fun z => B.den_ne (by rw [h₂,z,zero_pow (Nat.ne_of_gt hp)])
  have ad : a∣A.secondG B := by rw [h₁]; simpa only [pow_one] using pow_dvd_pow a hp
  have ed : e∣B.den := by rw [h₂]; simpa only [pow_one] using pow_dvd_pow e hp
  have cop := ((A.second_G_reduced B).of_isCoprime_of_dvd_left ad).of_isCoprime_of_dvd_right ed
  refine ⟨j,a,e,jh,an,en,cop,h₁,h₂,?_⟩
  intro z
  obtain ⟨az,ez⟩ := (derivative_mul_zero_iff_coprime cop).mp z
  obtain ⟨a',aR⟩ := (derivative_eq_zero_iff_sq _).mp az
  obtain ⟨e',eR⟩ := (derivative_eq_zero_iff_sq _).mp ez
  have next : Level (j+1) := by
    refine ⟨a',e',?_,?_⟩
    · rw [h₁,aR,←pow_mul,pow_succ,Nat.mul_comm 2]
    · rw [h₂,eR,←pow_mul,pow_succ,Nat.mul_comm 2]
  have h := Nat.le_findGreatest (bound _ next) next
  change j+1≤j at h
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
