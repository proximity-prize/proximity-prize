import ProximityPrize.SubmissionBinaryLower.EvenSimpleA47
import ProximityPrize.SubmissionBinaryLower.EvenSimpleB47
import ProximityPrize.SubmissionBinaryLower.EvenSimpleC47
import ProximityPrize.SubmissionBinaryLower.EvenGlobal47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem fourth47 (data : A.TerminalData B r) (input : NativeInputs A r)
    (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J*e).derivative ≠ 0)
    (gPow : A.secondG B = J^(2^3)) (dPow : B.den = e^(2^3))
    (f : EL) (hf : rho data = f^4) :
    FourthRow47 (terminalCoordinates A B r)
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) := by
  have fn : f ≠ 0 := by
    intro z
    exact rho_ne data (by rw [hf,z,zero_pow (by decide)])
  have he : EvenPowers47 data 3 := by
    intro x m kind pr
    dsimp only
    have hr := rho_order data x m pr
    dsimp only at hr
    rw [← hr,hf,ord_pow x fn]
    exact ⟨ord x f, by norm_num; ring⟩
  apply even_global47 data input 3 (by decide) J e Jn en df gPow dPow he _ _ _ _ _ _ _ _ _ (by decide) (by decide)
  exact fun st => by rw [zero_mul,add_zero]; exact AstraLog6430.evenMiddle47 (by decide) st

theorem third47 (data : A.TerminalData B r) (input : NativeInputs A r)
    (j : ℕ) (level : 4≤j)
    (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J*e).derivative ≠ 0)
    (gPow : A.secondG B = J^(2^j)) (dPow : B.den = e^(2^j))
    (f : EL) (hf : rho data = f^(2^(j-2))) (hdr : rationalDerivative f = 0) :
    EvenRows47 (terminalCoordinates A B r)
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) := by
  have fn : f ≠ 0 := by
    intro z
    exact rho_ne data (by rw [hf,z,zero_pow (by positivity)])
  have he : EvenPowers47 data j := by
    have fe : ∀ x : L, ord x f % 2 = 0 :=
      (ratModel_root_relations f fn).2.2.2.2.2.1 hdr
    intro x m kind pr
    dsimp only
    have hr := rho_order data x m pr
    dsimp only at hr
    have pow : (2 : ℕ)^j = 2^(j-2)*4 := by
      rw [← show (2:ℕ)^2=4 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
    obtain ⟨v,hv⟩ := Int.dvd_iff_emod_eq_zero.mpr (fe x)
    rw [← hr,hf,ord_pow x fn,pow,hv]
    exact ⟨v, by push_cast; ring⟩
  have ge : 16 ≤ ((2^j:ℕ):ℤ) := by
    have h : (2:ℕ)^4 ≤ 2^j := Nat.pow_le_pow_right (by decide) level
    exact_mod_cast h
  have row := even_global47 data input j (Or.inr ge) J e Jn en df gPow dPow he
  have fl := even_floor47 input j J e gPow dPow
  dsimp only at fl
  by_cases sm : j≤6
  · have ps : ((2^j:ℕ):ℤ)=16 ∨ ((2^j:ℕ):ℤ)=32 ∨ ((2^j:ℕ):ℤ)=64 := by interval_cases j <;> decide
    left
    have hs : (16:ℚ)≤((2^j:ℕ):ℚ) := by interval_cases j <;> norm_num
    exact ⟨by linarith only [fl,hs], row 44 12 13 15 11 4 15 3 4
      (by decide) (by decide) (fun st => AstraLog6430.evenSmall47 ps st)⟩
  right
  have mid : 7≤j := by omega
  by_cases med : j≤8
  · have ps : ((2^j:ℕ):ℤ)=8 ∨ ((2^j:ℕ):ℤ)=128 ∨ ((2^j:ℕ):ℤ)=256 := by interval_cases j <;> decide
    have hs : (128:ℚ)≤((2^j:ℕ):ℚ) := by interval_cases j <;> norm_num
    left
    exact ⟨by linarith only [fl,hs], row 173 0 177 86 66 22 87 21 22
      (by decide) (by decide) (fun st => by rw [zero_mul,add_zero]; exact AstraLog6430.evenMiddle47 ps st)⟩
  right
  have big : 9≤j := by omega
  have hp : (512:ℕ) ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) big
  have hb : (512:ℚ)≤((2^j:ℕ):ℚ) := by exact_mod_cast hp
  have ps : ((2^j:ℕ):ℤ)=512 ∨ ((2^j:ℕ):ℤ)=1024 ∨ ((2^j:ℕ):ℤ)=2048 ∨ 4096≤((2^j:ℕ):ℤ) := by
    by_cases h : j≤11
    · interval_cases j <;> decide
    have hbig : 12≤j := by omega
    have h2 : (4096:ℕ) ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hbig
    exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h2)))
  have hd : (512:ℤ)∣((2^j:ℕ):ℤ) := by
    have h : (2:ℕ)^9 ∣ 2^j := pow_dvd_pow _ big
    exact_mod_cast h
  exact ⟨by linarith only [fl,hb], row 728 182 499 239 178 294 238 0 59
    (by decide) (by decide) (fun st => AstraLog6430.evenLarge47 ps hd st)⟩

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
